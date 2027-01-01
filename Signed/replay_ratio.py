"""Run python -B -S replay_ratio.py PATH_TO_02_RATIO in a fresh output directory.

Requires Python 3.11+ and GNU C++17 with __int128 (set CXX if necessary).
The source is copied before running. The output is audit.json in the current
directory. Only run trusted sources. No Lean build or TeX compilation is made.
"""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(source, root):
    shutil.copytree(source, root)
    manifest = root / "SHA256SUMS"
    entries = dict()
    for line in manifest.read_text(encoding="utf-8").splitlines():
        expected, name = line.split("  ", 1)
        path = (root / name).resolve()
        if not path.is_relative_to(root) or name in entries or digest(path) != expected:
            raise ValueError(f"Invalid manifest entry: {name}")
        entries[name] = expected
    commands = re.findall(r"^    (python -B .+)$", (root / "README.md").read_text(
        encoding="utf-8"), re.MULTILINE)
    if len(commands) != 31:
        raise ValueError("Expected 31 README commands for the signed eighth edition")
    commands.append("python -B -S three_tests.py")
    compiler = os.environ.get("CXX", "g++")
    version = subprocess.run([compiler, "-dumpfullversion"], capture_output=True, text=True)
    report = {
        "title": "The Steiner ratio of the regular octagonal plane and all equality networks",
        "scope": "Signed edition 8. README commands and the standalone three_tests.py check from SUPPORT.md. No Lean or TeX build. Finite checks do not certify the full article.",
        "inputs": {"SHA256SUMS": digest(manifest), "verified_entries": len(entries)},
        "python": ".".join(map(str, sys.version_info[:3])),
        "compiler_version": version.stdout.strip(),
        "checks": [],
    }
    if not entries:
        raise ValueError("Empty manifest")
    env = os.environ.copy()
    env.pop("PYTHONOPTIMIZE", None)
    for command in commands:
        args = command.split()[1:]
        cwd = root / "single" if "-s" in args else root
        name = next(arg for arg in args if arg.endswith(".py"))
        if (cwd / name).relative_to(root).as_posix() not in entries:
            raise ValueError(f"Unlisted input: {name}")
        print(cwd.name, command, flush=True)
        result = subprocess.run([sys.executable, *args], cwd=cwd, env=env,
                                capture_output=True, text=True, errors="replace")
        record = {"directory": cwd.relative_to(root).as_posix(), "command": command,
                  "exit_code": result.returncode, "stdout": result.stdout.splitlines()}
        if result.stderr:
            record["stderr"] = result.stderr.splitlines()
        report["checks"].append(record)
        report["passed"] = sum(item["exit_code"] == 0 for item in report["checks"])
        report["total"] = len(commands)
        target = Path("audit.json")
        pending = target.with_suffix(".tmp")
        pending.write_text(json.dumps(report, indent=2, ensure_ascii=True) + "\n",
                           encoding="utf-8", newline="\n")
        pending.replace(target)
        print("PASS" if result.returncode == 0 else "FAIL", flush=True)
    for name, expected in {"SHA256SUMS": report["inputs"]["SHA256SUMS"], **entries}.items():
        if digest(root / name) != expected:
            raise ValueError(f"Input changed: {name}")
    return report["passed"] == report["total"]


if __name__ == "__main__":
    if len(sys.argv) != 2 or sys.version_info < (3, 11) or not __debug__:
        raise SystemExit(__doc__)
    with tempfile.TemporaryDirectory(dir=Path.cwd()) as folder:
        success = run(Path(sys.argv[1]).resolve(), Path(folder).resolve() / "02-Ratio")
    sys.exit(0 if success else 1)
