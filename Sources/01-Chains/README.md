# Octagonal Steiner trees and the four-point conjecture

Manuscript and proof materials, 30 December 2026. The paper contains results in the octagonal norm
N(x,y) = max(|x|,|y|) + (sqrt(2)-1) min(|x|,|y|).

## Reading routes

- The short comparison uses the example in Section 1, the split argument in Lemma 3 and the four-point calculation of Theorem 8. A feasible six-point tree suffices. It gives an upper bound (7+sqrt(2))/10 for the unrestricted Steiner ratio. The best value on up to four points is (15+2 sqrt(2))/21, strictly larger.
- Sections 2 to 4 prove the fixed six-point optimum, the sharp radius for a topology change and the sharp two-sided local estimates. Sections 5 and 6 add a parameter family and a different fixed example.
- Section 8 proves the exact length for all complete strips P_{2k}, k >= 2, along with a scaled lower bound for arbitrary finite subsets of two rows. Its smooth approximation, ordered embedding argument and recovery of the geometry from tight walks require mathematical review independently of the executable checks.
- Section 9 treats every orientation of two rows spaced by unit equilateral triangles. The bound S >= alpha (n-1) holds for arbitrary finite subsets. It gives S/M >= alpha when the unit contacts are connected, including every set admitting an order with all first and second neighbors at the same distance after scaling. Equality in that class occurs only at the six-point example up to symmetry, translation and scale.
- The conclusions do not include a lower bound of (7+sqrt(2))/10 for arbitrary finite sets or a characterization of all global extremizers. This archive carries no claim of independent review or publication priority.

## Reproduction

Extract the complete ZIP. In its extracted folder use a normal CPython 3.10+ interpreter. Do not pass -O or -OO. No external modules, floating-point LP solvers, downloaded data or network access are needed.

```text
python -E -S -s -B validate_files.py
python -E -S -s -B checks/reproduce.py
```

The first command verifies SHA-256 checksums against SHA256SUMS. The second command runs the main exact calculations and deliberate rejection tests. Successful output ends with `All checks passed.` A reference transcript is in verification.txt. Ordering or formatting of diagnostics can differ with the Python version.

### The direct four-point argument

```text
python -E -S -s -B checks/four.py
python -E -S -s -B checks/four_replay.py
```

The first program checks a table with 32,768 integer indices, one per normalized word of five base-eight digits in lexicographic order. Each index is zero-based in the list of admissible weight permutations. Rows are concatenated in paper order. Within a row, the six pairs of integer coefficients of 28 times a weight are lexicographically sorted as tuples of pairs. The second program does not read any table. It normalizes the last pair and tests the forces against all eight primal unit directions. Expected row counts are 32394, 72, 152, 78, 48, 24.

### Six terminals and the local estimates

- six_exact.py verifies tree names, primal and dual data and dimensions in six_witness.json. The key ideal denotes the centre P and six denotes the integer example Q.
- short_proof.py, stability.py, whole_ball.py and modulus.py cover the local arguments.
- family_verify.py, family_rank.py and family_mst.py treat the parameter family using family.json and family_rank.json.
- notation.py independently checks five formula entries from the earlier six-point manuscript.

### The strip proof

```text
python -E -S -s -B checks/strip_formula.py
python -E -S -s -B checks/strips.py
```

The first program checks the algebraic identities and construction examples. The second regenerates every state, move, local length test and cost. Its five positive-parameter graphs contain 152 non-sink states and 241 arcs. The five zero-parameter graphs contain 104 non-sink states and 145 arcs. Exact values are triples [a,b,d] representing (a+b sqrt(2))/d, with d positive.

In strips.json each key gives a frame rotation and side mask. The prefix limit- means t = 0. A list of potentials follows, one per coefficient in the order used in Section 8, or one constant for the endpoint. In each vector the first three entries are starts and the last is the sink, with null for an unreachable sink. States are numbered in breadth-first insertion order. The acceptance test checks the potential inequalities on every regenerated arc, then the tight walks. Discovery of the potentials is unnecessary to verify the paper.

### The orientation argument

```text
python -E -S -s -B checks/chains.py
```

This extension uses 15 graphs, 557 non-sink states, 934 arcs and 12 separately tested short walks. It reuses the graph generator from strips.py with the changes stated in Section 9. In chains.json the first part of each key is M, H or A for the interval in the paper. After the rotation index and mask comes a list of potentials. The M vectors use the left and right endpoints. The H and A vectors use the left, middle and right Bernstein coefficients. Positive sink values exclude equality at the indicated endpoints. One endpoint also uses a change of frame checked in chains.py.

### Further checks

The two negative-control programs change copies in memory. Eight invalid records are rejected in each of negative_six.py and negative_extra.py. To regenerate four.json, strips.json and chains.json from scratch, run the corresponding program with --build in a disposable copy. These options write the three named JSON files.

The PDF uses pdfLaTeX and TeX Live packages including newtx and TikZ. Enter tex and run the following command twice.

```text
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

PDF metadata and font versions may change the byte digest of a local rebuild. SHA256SUMS authenticates the files as shipped against accidental edits. A digest by itself gives neither authorship nor an independent timestamp.

## Additional tests

Run the following after reproduce.py to check the order of the printed columns, the reflection J(x,y)=(y,x) and the strip recurrence.

    python -E -S -s -B checks/table_order.py
    python -E -S -s -B checks/reflection.py

The companion Lean-Four-Six.zip contains a separate formalization of the coordinate and finite comparisons. The Python checks here do not require Lean.
