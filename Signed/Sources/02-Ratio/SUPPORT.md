# Sparse pressure laws for the reflected two-block assembly

The support calculation in Section 9 uses the model, compatible-law theorem and affine balance calculation for the eleven-terminal example. The four files eleven.tex, seven-count.tex, seven-dimension.tex and seven-corners.tex cover the minimum, the complete list for seven trees, the dimensions of the pressure sets and the sharp full-region thresholds. The figure in pressure-region.tex uses rounded plotting coordinates. All tests use exact arithmetic.

## Reproduction

Run from this directory with Python 3.11 or later and GNU C++17.
The C++ programs require signed 128-bit integers. The driver uses
`g++` by default. To choose a compiler set `CXX` to its executable
path, without flags. No third-party Python packages or optimization
solvers are used. Keep assertions enabled.

The following shorter command suffices for the first result.

```text
python -B -S verify_support.py --minimum-only
```

To reproduce all four results, use a new output name for the
catalogue. Intermediate compiler outputs are kept in a temporary
directory under this folder. Each command must return success.

```text
python -B -S verify_support.py --catalog fresh.txt
python -B -S check_catalog.py fresh.txt
python -B -S pressure_dimension.py fresh.txt
python -B -S verify_corners.py
```

The first command reruns the search and reconstructs the catalogue.
The second audits every listed tree, its mass, the forces at the eleven
terminals, the arm bounds and the contact equations in independent
integer-pair arithmetic. The third repeats the row checks and performs
the support comparisons, rational rank tests and ten-tree construction.
The second and third commands also accept a gzip file with extension
`.gz`. Neither alone certifies completeness.

The fourth command checks both twelve-tree tables, rebuilds all
positive eight-tree laws at C and Y, verifies their incidence and
force equations, and performs the rank and fixed-list exclusions.
Run `python -B -S verify_corners.py --tables-only` for a short check
of the explicit constructions, with no compiler dependency. The
lower bounds use the preceding seven-tree enumeration.

The last exclusion has two implementations using the same corner data.
For the proof in the text, the 1,318 eligible supports at Y yield 892
different sets of compatible trees. Allowing any extra binary column
at O leaves 24 of the supports, each contradicted by the pressure
difference at C on the two local edges 34. For a second calculation
the driver also extends the supports in their 829 possible spaces
modulo 1009. There are 6,209 triples of the required types, counted
with their starting supports. Only seven pass the nonnegative mass
test at O and none passes at both O and C. In both calculations the
final mass tests use exact arithmetic.

## Catalogue format

Each ASCII line, terminated by LF, lists two external pressures, seven
atom masses and seven tree masks in the corresponding order. An entry
`a:b:d` represents `(a + b sqrt(2)) / d`. Masses sum to
`(7 + sqrt(2)) / 10`. Divide by this quantity for probabilities.

The 20 bits of a hexadecimal tree mask, from least significant upwards,
are the first and second blocks of nine contacts followed by the edges
47 and 06. The block labels are (0,1,2,3,4,5) and (2,6,7,8,9,10).
The local order is 01, 02, 12, 13, 23, 24, 34, 35, 45.

The uncompressed reference catalogue contains 16,116 lines. Its SHA-256
is `c5042e4893515a559569160f59f9f5a635be42037020be035e529196b21c5837`.
The count distinguishes labelled probability laws. Permutations of
atoms do not count again. The results concern the specified assembly.

## The last 811 lists

Run `python -B -S three_tests.py` for a short, standalone check on the supplied inputs. It verifies three inequalities and a matching lower bound in the class of single-point linear tests in the paper. A test fixes both the pressure and the functional. The claim concerns these 811 lists after the span tests. It places no lower bound on other proof methods.

Each line of survivors.txt gives twelve **decimal** tree masks, in increasing order. The lines are sorted as tuples of integers. In triplet.json, targets gives the 21 entries at O, H, C, Y as pairs (a,b) representing (a + b sqrt(2))/280. The entry lists gives three one-based line numbers. In weights, the order of the pairs is first with second, first with third, second with third. Within each pair the vertex order is O, H, C, Y. Each record gives a positive denominator d and triples (mask,a,b). A mass is (a + b sqrt(2))/(280d). The program multiplies out all 12 representations exactly.

The standalone check takes the table and targets as inputs. The full run of verify_corners.py calls polynomial_all.py, regenerates the span survivors and checks the exact equality of both inputs. The interpolation and the reduction to the span tests are in the proof of the analytic continuation theorem.
