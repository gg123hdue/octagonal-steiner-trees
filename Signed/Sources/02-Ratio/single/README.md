# The sharp constant for a single block

Run the following command in this directory with Python 3.10 or newer.

    python -B -E -S -s check_one.py

The verifier needs only the Python standard library. It checks all
eighteen directed closed-rod inclusions for the attaining example and
all 21 nonparallel orientation/site cases. The first eight forms give
twice the octagonal norm as their pointwise maximum. The next eight
are intermediate supporting directions of the same dual unit ball.

Each JSON key gh denotes orientation R^(g mod 4) H^(g div 4) and
source terminal h. Indices start at zero. The graph and the two
lists of linear forms are defined at the top of check_one.py. A far
node selects one of eight necessary supporting inequalities for a
target terminal. A hit node splits the candidate target rods for one
of the four source corners. In a hit node the labels 0..9 refer to
the first drawing and 10..19 to the second drawing. The code enforces
the restriction to corner sources when checking support rows.

Each terminal node lists positive multipliers a+b sqrt(2), followed
by a row descriptor. Row 0 records nonnegative scale, row 1 a support
on the entire drawing, row 2 a required lower bound at a terminal, and
row 3 a support on the current group of rods. The checker derives the
row coefficients directly from the coordinates. It requires a full
partition at every split, at least one strict row under the failure
hypothesis, and nonnegative residual cost after cancellation. The only
zero-cost leaf is checked for rank and agreement with the extremizer.

Expected counts are 73 far nodes, 75 hit nodes, 607 leaves, 2,482
terms and a single zero-cost leaf. Assertions must remain enabled.
No floating-point optimizer or certificate-generation code is required.

To regenerate the 24 Lean data modules from the two exact files, run

    python -B -S -s -E emit_lean.py data

The three additional keys 00, 01, 02 in parallel.json encode eight
leaves each. The main text gives a direct support-function argument
for these three cases. The Lean files are self-contained proof data.
The independent checks take the statements of the Lean modules as
input and do not rely on trusting this Python emitter.

## Ordered profile

Run the two additional exact checks in this same directory.

    python -B -E -S -s check_profile.py
    python -B -E -S -s check_corners.py

The ordered table uses one file for the 24 ordinary entries and
one file for the supplemental corner-only test at orientation 6,
source site 2. In the 24-entry proof the only permitted noncorner
test is site 2 of the first drawing at that entry. The 802 leaves
include six tight leaves at factors greater than one. The separate
51-leaf corner proof has one tight leaf. The programs also test the
ranks, solutions and all lower witnesses.

    python -B -E -S -s emit_profile.py data

This emits 25 additional Lean files. The label 102 uses orientation
code 10, the same reflection as 6, for the corner-only version of 62.
Coordinate columns are rescaled in the Lean data to avoid denominators.
The goals compare the same real distances in both implementations.
