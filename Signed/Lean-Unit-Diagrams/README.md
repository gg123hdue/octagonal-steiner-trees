# Unit diagrams and pressure certificates

This standalone Lean 4.37.1 package uses the bundled standard library. Its
286 base modules are the transitive local closure of `Diagram`. Eight further
modules lead to `Equilibrium`. The separate entry `Proofs/UnitAudit.lean`
requests axiom reports for all 27 named theorems listed in `proofs.json`.

The main bound `Disk.six_or_strict` assumes the specified diagram data.
Its hypotheses include the reduction to a diagram. See `Diagram.lean`
for the precise conditional conclusion and `Measured.lean` for the data.
The examples, pressure witnesses, contact conditions and sparse laws are
additional targets. In particular, `Disk.Laws.all_masks` checks agreement
for all 512 choices of nine Boolean edge flags. `Disk.Laws.fifty_five`
checks the length of the enumerated list. The two pressure theorems in
`Equilibrium.lean` state their equality and diagram hypotheses explicitly.

## Reproduction

Use Python 3.10 or later with its standard library. Install the version in
`lean-toolchain` and put `lean` on PATH or set `LEAN_CLI` to the executable.
For independent replay, install `leanexport` built for that Lean version
and `nanoda_bin` in the toolchain bin directory or on PATH. Run these
commands from this directory, choosing a fresh output directory for each run.

```sh
python verify.py --hash-only
python verify.py --external --jobs 2 --evidence replay
```

Omit `--external` for Lean alone. Use `--out build` to retain the fresh
build directory, including the export and checker configuration when enabled.
The default temporary build is removed after the run. Use `--jobs 1` to
serialize compilation. The script sets LEAN_PATH to the isolated build
directory, compiles each source with one Lean worker and checks every target's
axioms against `propext`, `Classical.choice` and `Quot.sound`. An empty axiom
list is valid. The manifest covers all source files, the module and theorem
lists, this document, the toolchain pin and the verification script.
Preserve file bytes, including line endings, when copying the package.

The external step exports all 27 targets together and requires nanoda to
reject unpermitted axioms and report a successful check. It matches the
theorem names in the independent pretty-printer output with the complete
target list. The evidence directory receives `report.json` with file hashes,
tool fingerprints, exit codes, axiom lists and timings, plus the independent
`statements.txt` when enabled. The report records the actual export digest
for that run. Execution times and platform-specific binary hashes can vary.
