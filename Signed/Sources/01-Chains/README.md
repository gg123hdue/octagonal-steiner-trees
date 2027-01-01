# Octagonal Steiner trees and the four-point conjecture

Manuscript and proof materials, 31 December 2026. The paper contains results in the octagonal norm
N(x,y) = max(|x|,|y|) + (sqrt(2)-1) min(|x|,|y|).

## Reading routes

- The short comparison uses the example in Section 1, the split argument in Lemma 3 and the four-point calculation of Theorem 8. A feasible six-point tree suffices. It gives an upper bound (7+sqrt(2))/10 for the unrestricted Steiner ratio. The best value on up to four points is (15+2 sqrt(2))/21, strictly larger.
- Sections 2 to 4 prove the fixed six-point optimum, the sharp radius for a topology change and the sharp two-sided local estimates through radius 1/2. Sections 5 and 6 add a parameter family and a different fixed example.
- Section 7.1 gives smooth counterexamples, including the explicit support norms F_m for m >= 78. This threshold is sufficient. It is the first index for the given distortion test, which need not detect every counterexample in that family.
- Sections 7.2 and 7.3 describe all labelled quadruples strictly below the three-site ratio B = (2+sqrt(2))/4. They give a closed formula for the optimum on each of 192 cones and an exact interval of distances to the equality model at each ratio. The count is before quotienting by relabellings or octagon symmetries. At each ratio strictly between the minimum and B, the further quotient of the level set is a single topological 4-sphere.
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
python -E -S -s -B checks/templates.py
python -E -S -s -B checks/growth_four.py
python -E -S -s -B checks/independent_four.py
```

The first program checks a table with 32,768 integer indices, one per normalized word of five base-eight digits in lexicographic order. Each index is zero-based in the list of admissible weight permutations. Rows are concatenated in paper order. Within a row, the six pairs of integer coefficients of 28 times a weight are lexicographically sorted as tuples of pairs. The second program does not read any table. It normalizes the last pair and tests the forces against all eight primal unit directions. Expected row counts are 32394, 72, 152, 78, 48, 24.

The remaining programs audit the refinements.

- templates.py shows why the weight test in Section 7 needs at least six distinct weight multisets. It checks six integer configurations with unique supporting words, then reconstructs 37 nonnegative combinations of linear inequalities. Each uses at most six rows. The final comparison tests all orderings of the six entries. The lower bound applies to the indicated test only.
- growth_four.py uses the exact field in quadratic.py. It verifies the smooth comparison, tight split columns for the two forms, decomposition of the 30 proper nonempty edge sets into seven generators, nine extremal rays, sixteen facet ranks, support sectors, placements, symmetry count and distance estimates. The profile in Proposition 11 uses the strict upper endpoint c < B. Its distance is the sum of the four displacements divided by M after minimizing the sum over copies of the equality model.
- independent_four.py checks the labelled cones with a separate arithmetic implementation. It reconstructs vertices, the two competing costs, their joint range and distance estimates. The resulting lower bounds separate all three topologies throughout the nonzero closed cone.
- The approach to reading these calculations is to start with the eight spanning trees of the five-edge contact graph and the two signs of the one remaining coordinate. The sixteen resulting linear inequalities define the cone. The proof in Theorem 10 explains why no other component can occur and why the algebraic tests recover the actual network costs.

### Six terminals and the local estimates

- six_exact.py verifies tree names, primal and dual data and dimensions in six_witness.json. The key ideal denotes the centre P and six denotes the integer example Q.
- short_proof.py, stability.py, whole_ball.py and modulus.py cover the local arguments.
- growth_six.py checks the additional four rows in Section 4.4. It tests all permitted changes of supporting sector, the row sums and rank conditions, and the strict margin 3/125 for the affected cases.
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

The companion Lean-Four-Six.zip contains a separate formalization of the coordinate and finite comparisons. The cone classification, its distance profile, the six-site local estimates and the strip results are outside that formalization. The Python checks here do not require Lean.
