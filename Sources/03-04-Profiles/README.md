# Eight-terminal profiles and the deficit of a developed pair

This is a research archive with two papers, exact certificates, a reader and a small evaluator. The verification entry point is in this directory. Nothing is submitted or published by running it.

* [The sharp disk-to-plane inequality](paper/main.pdf) proves the ordered profiles through eight sites. Section 2 states the formulas. Proposition 13 gives a variational formula involving a single chord. Sections 10–12 include the transfer and realization arguments. A positive list admits a plane minimizer lifted to a positive disk on exactly the eight marks. The lift concerns the plane cost, which can exceed the disk optimum. Section 13 gives the sharp gap. Section 14 proves minimality of the convex covers. Appendix A prints the rows for every order.
* [Two lists and a missing separation](trade/main.pdf) starts from the first paper. Its first section contains the two-list formula. Sections 4–7 treat exact losses, multiplicity and sharp suprema. Section 8 gives inverse tests for absolute-loss parameters, proves the sharp affine reconstruction counts (4, 1, 1) and characterizes all maximal sequences of interval durations for both losses.

## Run

Use Python 3.11 or later with its standard library. The full check also needs GNU g++ with C++17, signed 128-bit integers and undefined-behaviour traps. Set CXX to the path of the compiler if its command is not g++. Extract the zip into a writable directory. From its root run

    python -B -S verify.py

The runner checks SHA256SUMS first. It invokes the readers in separate processes and builds two temporary binaries in a temporary subdirectory. Leave assertions enabled. The full check ends with “PASS full finite checks”. For a smaller check that does not need a compiler run

    python -B -S verify.py --tables-only

This omits support_check.py and deficit.py. It still checks the upper witnesses, the paired envelope, the inverse projections and the independent algebraic replay. It does not certify the geometric reduction. The PDF arguments and the correspondence between the finite tests and those arguments require human mathematical review.

## Evaluate

The examples below all run from the same root with no compiler.

    python -B -S evaluate.py
    python -B -S evaluate.py --fraction 1/2 --plane --records absolute
    python -B -S evaluate.py --x 9 18 22 22 25 36 36
    python -B -S evaluate.py --x 207 503 567 742 840 841 870 --budget 4223:2553:2 --records relative
    python -B -S evaluate.py --x 1067 2536 3041 3045 3048 5151 5152 --y 1 2 3 4 5 434:2892:1 -46063:54965:7 --records joint

The default x is Y, the unique peak ray representative. Entries accept integers, finite decimals, fractions and a:b:d for (a+b sqrt(2))/d. The argument --fraction sets s=L+fraction*(Q-L). Use --budget for an actual s. The lists have seven nonnegative entries in nondecreasing order. For a joint problem, y <= x and both lists refer to one common merger history.

With --plane the evaluator returns one realizing plane tree and checks its MST by Kruskal. Vertices 0 through 7 are the terminals. Arm direction j is the unit vector at angle j*pi/4. Leading zeros allow coincident labels. With --records, at a strict saving over Q it prints all minimizing records for the chosen problem, identifying the recorded data up to the symmetries and order conventions in the second paper. In each record a realizing disk is the simple polygon with the eight displayed positions in order. Arm lengths use the interval table of Section 9 of the first paper. A record forgets any unmarked labels, refinements of equal levels, the tree drawing and its internal vertices. These counts do not classify the networks at the plane threshold.

## What the files do

* prices.low and rowsd5.dat give base coefficients. The letter r means sqrt(2). The reader regenerates the typeset tables and the coordinates of the figure in memory. Only illustrative coordinates and secondary decimal displays use approximations.
* source/ contains 151 plane drawings and the sparse exact inequalities supporting them. split.py compares the coefficients and checks decomposition and leading zeros. The added check_marked.py examines the boundary paths, joins and degeneracies for all 151 drawings. The row numbering starts at zero. The peak dual certificates are in source/upper.json.
* frames.py, inventory.cpp, catalog.cpp, weak_cases.py and support_check.py enumerate the necessary equilibrium systems and check all the ordinary comparisons. One step uses 1,206,595 frames for eight labels. The C++ arithmetic bounds intermediate values and checks identities. The Python readers use unbounded integers.
* history_check.py with transport.json filters the 1,587,600 possible histories for the exceptional graph to a sufficient set of 162. envelope.py compares 1,296 pairs via 16 minimal pairs and explicit positive averages. plane_equal.py and its imports check closed position sets and the nine-label fan exclusions. deficit.py runs these checks and the second paper's filtered histories, transport inequalities, limiting and equality witnesses.
* price_tables.py verifies the open-cell and switch witnesses in strict.json and folds.json. shapes.py checks the constraints and lifts in the two sourcefaces files. choices.py checks the inverse formulas and sharp affine counts directly from rowsd5.dat. independent.py has separate arithmetic and history enumeration and repeats substantial parts of the checks starting at the geometric input of the first paper. It is not a second derivation of that input.
* examples.py checks the evaluator, including exact constructions. SHA256SUMS covers every supplied file except itself. The accompanying zip digest covers the archive including the manifest.

## Typeset

Run pdflatex three times on main.tex inside each of paper/ and trade/. Distributed PDFs use SOURCE_DATE_EPOCH=1798588800 and FORCE_SOURCE_DATE=1. PDF byte identity also depends on the TeX installation. The checks use the original manifest, so use a second extraction for recompilation with other TeX versions.

These AI-assisted working manuscripts include mathematical arguments and finite computer-assisted checks. No claim of external certification, acceptance, novelty or priority is made.
