"""Replay UnitAudit from source with Python 3.10+ and Lean 4.37.1."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from time import monotonic

ROOT = Path(__file__).resolve().parent
ALLOWED = ["propext", "Classical.choice", "Quot.sound"]


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1048576), b""):
            h.update(block)
    return h.hexdigest()


def inspect_sources():
    files = {}
    for line in (ROOT / "SHA256SUMS").read_text("ascii").splitlines():
        sha, name = line.split("  ", 1)
        path = ROOT / name
        if name in files or not path.resolve().is_relative_to(ROOT) or digest(path) != sha:
            raise ValueError("Invalid manifest entry " + name)
        files[name] = sha
    spec = json.loads((ROOT / "proofs.json").read_bytes())
    names = spec["base"] + spec["supplements"] + [spec["entry"]]
    targets = spec["targets"]
    if (len(set(names)) != 295 or len(spec["base"]) != 286 or
            len(targets) != 27 or len(set(targets)) != 27):
        raise ValueError("Unexpected module or target list")
    paths = {n: ROOT / "Proofs" / (n + ".lean") for n in names}
    expected = {"README.md", "lean-toolchain", "proofs.json", "verify.py"}
    expected.update(p.relative_to(ROOT).as_posix() for p in paths.values())
    if set(files) != expected or set((ROOT / "Proofs").glob("*.lean")) != set(paths.values()):
        raise ValueError("Unexpected files or missing checksums")
    graph = {}
    for name, path in paths.items():
        source = path.read_text("utf-8")
        if re.search(r"\b(sorry|admit|sorryAx|axiom)\b", source):
            raise ValueError("Forbidden token in " + name)
        imports = set(re.findall(r"^import (\S+)", source, re.M))
        graph[name] = imports - {"Std"}
        if graph[name] - paths.keys():
            raise ValueError("Unexpected imports in " + name)
        if name == spec["entry"] and re.findall(r"^#print axioms (\S+)", source, re.M) != targets:
            raise ValueError("Entry and target list disagree")
    for start, required in [("Diagram", set(spec["base"])), (spec["entry"], set(names))]:
        seen = set()
        todo = [start]
        while todo:
            name = todo.pop()
            if name not in seen:
                seen.add(name)
                todo.extend(graph[name])
        if seen != required:
            raise ValueError("Dependency closure mismatch for " + start)
    print("Verified manifest and dependency graph", flush=True)
    return spec, paths, graph


def build(lean, jobs, work, env, spec, paths, graph):
    for path in paths.values():
        shutil.copyfile(path, work / path.name)

    def compile_module(name):
        cmd = [lean, "-j", "1", "-s", "65536", "-o", name + ".olean", name + ".lean"]
        run = subprocess.run(cmd, cwd=work, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        output = run.stdout.decode("utf-8", "replace")
        if run.returncode or re.search(r"\bsorry(Ax)?\b|\badmit\b", output):
            raise RuntimeError(name + " failed\n" + output[:3000])
        return output

    start = monotonic()
    built = set()
    pending = set(graph)
    running = {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while pending or running:
            ready = sorted((n for n in pending if graph[n] <= built),
                           key=lambda n: (-paths[n].stat().st_size, n))
            for name in ready[:jobs - len(running)]:
                pending.remove(name)
                running[pool.submit(compile_module, name)] = name
            if not running:
                raise ValueError("Import cycle")
            for future in wait(running, return_when=FIRST_COMPLETED)[0]:
                output = future.result()
                name = running.pop(future)
                built.add(name)
                if name == spec["entry"]:
                    entry = output
                if len(built) % 25 == 0 or len(built) == len(graph):
                    print(f"{len(built)}/{len(graph)} built in {monotonic()-start:.1f}s", flush=True)
    axioms = {}
    for target in spec["targets"]:
        match = re.findall(r"^'" + re.escape(target) +
                           r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$",
                           entry, re.M)
        if len(match) != 1:
            raise ValueError("Missing or repeated axiom list for " + target)
        used = [a.strip() for a in match[0].split(",") if a.strip()]
        if set(used) - set(ALLOWED):
            raise ValueError("Unexpected axiom for " + target)
        axioms[target] = used
    return axioms


def external(work, env, tools, jobs, spec, evidence):
    targets = spec["targets"]
    export = work / "export.ndjson"
    statements = work / "statements.txt"
    statements.write_bytes(b"")
    with export.open("wb") as stream:
        exporter = subprocess.run([tools["leanexport"], spec["entry"], "--", *targets],
                                  cwd=work, env=env, stdout=stream, check=True)
    sha = digest(export)
    print("Exported", export.stat().st_size, "bytes, SHA256", sha, flush=True)
    config = dict(export_file_path=export.name, pp_output_path=statements.name, pp_declars=targets,
                  num_threads=jobs, nat_extension=True, string_extension=True,
                  stack_size_bytes=67108864, print_success_message=True,
                  permitted_axioms=ALLOWED, unpermitted_axiom_hard_error=True)
    (work / "check.json").write_text(json.dumps(config), encoding="utf-8")
    checker = subprocess.run([tools["nanoda_bin"], "check.json"], cwd=work, env=env,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=True)
    success = re.search(rb"Checked (\d+) declarations with no errors", checker.stdout)
    if not success or digest(export) != sha:
        raise RuntimeError(checker.stdout.decode("utf-8", "replace")[:2000])
    names = re.findall(r"^theorem (\S+)", statements.read_text("utf-8"), re.M)
    if sorted(names) != sorted(targets):
        raise ValueError("Independent statement list mismatch: " + repr(names))
    shutil.copyfile(statements, evidence / statements.name)
    return dict(export_sha256=sha, export_bytes=export.stat().st_size,
                leanexport_exit=exporter.returncode, nanoda_exit=checker.returncode,
                checked_declarations=int(success[1]), external_theorems=names,
                statements_sha256=digest(statements), checker_config=config)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, choices=[1, 2], default=2)
    parser.add_argument("--hash-only", action="store_true")
    parser.add_argument("--external", action="store_true")
    parser.add_argument("--lean", default=os.environ.get("LEAN_CLI", "lean"))
    parser.add_argument("--evidence", type=Path, default=Path("evidence"))
    parser.add_argument("--out", type=Path, help="new directory for retaining intermediate files")
    args = parser.parse_args()
    start = monotonic()
    spec, paths, graph = inspect_sources()
    if args.hash_only:
        return
    args.evidence.mkdir(parents=True, exist_ok=False)
    with tempfile.TemporaryDirectory() as td:
        work = Path(td)
        if args.out:
            work = args.out.resolve()
            work.mkdir(parents=True, exist_ok=False)
        env = os.environ.copy()
        env["LEAN_PATH"] = str(work)
        shutil.copyfile(ROOT / "lean-toolchain", work / "lean-toolchain")
        version = subprocess.check_output([args.lean, "--version"], cwd=work, env=env).decode().strip()
        if not re.search(r"version 4\.37\.1\b", version):
            raise ValueError(version)
        print(version, flush=True)
        prefix = subprocess.check_output([args.lean, "--print-prefix"], cwd=work, env=env).decode().strip()
        env["PATH"] = str(Path(prefix) / "bin") + os.pathsep + env["PATH"]
        tools = {}
        for name in ["lean"] + (["leanexport", "nanoda_bin"] if args.external else []):
            tools[name] = shutil.which(name, path=env["PATH"])
            if not tools[name]:
                raise FileNotFoundError(name)
        axioms = build(args.lean, args.jobs, work, env, spec, paths, graph)
        report = dict(manifest_sha256=digest(ROOT / "SHA256SUMS"),
                      specification_sha256=digest(ROOT / "proofs.json"), lean_version=version,
                      tool_sha256={key: digest(Path(path)) for key, path in tools.items()},
                      jobs=args.jobs, library_modules=len(graph)-1, entry=spec["entry"],
                      lean_exit_codes={name: 0 for name in sorted(graph)}, targets=spec["targets"],
                      permitted_axioms=ALLOWED, lean_axioms=axioms, build_seconds=round(monotonic()-start, 2))
        if args.external:
            report.update(external(work, env, tools, args.jobs, spec, args.evidence))
        report["total_seconds"] = round(monotonic()-start, 2)
        (args.evidence / "report.json").write_bytes((json.dumps(report, indent=2) + "\n").encode())
        print("PASS", len(axioms), "targets in", report["total_seconds"], "seconds", flush=True)


if __name__ == "__main__":
    main()
