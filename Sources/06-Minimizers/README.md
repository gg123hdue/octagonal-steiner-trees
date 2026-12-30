# Multiplicity and flexibility of octagonal Steiner minima with prescribed spanning lengths

Start with **Plane-Minimizers.pdf**. The integrated source is plane-minimizers.tex and the pm-*.tex files. The earlier geometric notes listed in the proof record are not included in this public code package. The verification programs, their data and the manuscript sources are included.

For eight sites in the regular octagonal norm prescribe a positive nondecreasing list of seven minimum spanning lengths. Write L for the marked disk price, Q for the plane price, and T for the least sum on a partition into two nonempty sublists. We always have L ≤ Q ≤ T. The split price T uses all 569 interleaved rows. It differs from the minimum over 96 single terms in the plane formula.

* Part I gives the complete classification for L = Q < T, including ties, sharp bounds 23 and 8, symmetry loci and examples indistinguishable by their sorted distance lists.
* Part II gives the complete classification for L < Q < T, sharp bounds 12 and 7, prescribed-order counts and a jump law for the least distance to below-price developments.
* Part III handles Q = T. It characterizes finiteness of the sets admitting a cut, gives the dimension in the single-triangle case and on the two-cut locus, and exhibits a change of full-component type at fixed terminals. A finite system of linear tests also covers full minima. The paper leaves open a sharp dimension bound on the entire split locus when two cuts can occur, and a separate count of all full minima at Q = T.

## Exact query

In a fresh extraction use Python 3.11 or later with assertions enabled. These commands need only the standard library.

    python -B -E -S -s verify.py
    python -B -E -S -s plane_query.py peak23
    python -B -E -S -s plane_query.py peak8
    python -B -E -S -s plane_query.py gap12 --full
    python -B -E -S -s plane_query.py gap7
    python -B -E -S -s plane_query.py finite
    python -B -E -S -s plane_query.py one --theta 3/4
    python -B -E -S -s plane_query.py two --theta 1/2 --phi 3/4
    python -B -E -S -s plane_query.py flex --deform 0 --full
    python -B -E -S -s plane_query.py flex --deform 1/2 --full
    python -B -E -S -s plane_query.py 11 12 15 16 40 41 42

Each length may be an integer, a fraction or a:b:d for (a+b*sqrt(2))/d. The program uses r for sqrt(2). Below T it returns all minimizing classes by the verified catalogues. Histories are indexed from zero in lexicographic pair order, with the first rank on each plateau. Names N01 through N75 refer to the larger gap catalogue. The compressed table of 21 rows has its own numbering. At Q = T the program prints active rank partitions indexed from one, a dimension statement, and one representative checked by Kruskal, connectivity and exact cost. The theta and phi options in [1/2,1] parameterize the constructed triangles when present. In the flex example --deform h in [0,1/2] selects the fixed illustrated terminals and overrides theta and phi.

## Replay and scope

The manifest binds the archived files to their SHA-256 values. Use a trusted external digest of the ZIP when authenticating it. For independent quick checks and the entire Part III finite verification run the following.

    python -B -E -S -s distance_twins.py
    python -B -E -S -s ordinary_examples.py
    python -B -E -S -s gap_table.py
    python -B -E -S -s gap_jump.py
    python -B -E -S -s query_test.py
    python -B -E -S -s split.py

The query test checks the peak lists, selected joins, the change of cut type and the 330 sorted seven-entry lists with entries in {1,2,3,4,5}. These are regression tests. The proof of the continuous statements uses the full enumerations, inequalities and geometric arguments. The last command solves the small diagrams directly, checks closed domains, verifies all 19 small models and performs the split tests. No optimizer is used.

For the large enumerations of Parts I and II additionally run the following.

    python -B -E -S -s ordinary.py
    python -B -E -S -s gap.py

Allow several minutes and use a writable extraction with GNU C++17, signed 128-bit integers and undefined-behavior traps. The scripts compile inventory.cpp and the two catalogue programs in temporary directories. Set CXX to the path of the compiler if needed. Compare the reference outputs ordinary.log, gap.log and split.log. Counter or set ordering can vary.

The release includes the price tables, stationary data and the final switch data. The main 151-drawing price theorem is an input, together with the geometric reductions. Its own consolidated paper is titled *A sharp disk-to-plane inequality for eight terminals in the regular octagonal norm*. The finite checks here do not establish those geometric lemmas or replace independent mathematical review.

## Rebuild

Run pdflatex twice on plane-minimizers.tex from the extraction root. The vector illustrations are included. The integrated article replaces the separate multiplicity drafts. Only the path read by gap_table.py changes to pm-gap.tex, so the test compares the printed table in the integrated source.
