# What has been verified

The materials separate mathematical proofs, finite certificates and theorems checked in Lean. The programs verify explicit inputs or enumerations. A successful execution by itself does not show that an enumeration is exhaustive for the geometric problem. Each manuscript supplies the needed correspondence.

## 01. A short comparison with two conjectures

Let M denote minimum spanning length and S minimum Steiner length. The nine shortest pairs in the displayed six-site example all have length 2, with connected contact graph. Hence M = 10. The displayed feasible tree has length 7 + sqrt(2). This already excludes (2 + sqrt(2))/4. To exclude attainment on four or fewer sites use the lower bound (15 + 2 sqrt(2))/21. Its excess over the six-site upper bound is (3 - sqrt(2))/210. The short comparison needs neither the global classification nor the stability proof.

The primary source for the four-point statement is [Du, Gao, Graham, Liu and Wan, Conjecture 4](https://link.springer.com/content/pdf/10.1007/BF02189328.pdf#page=14). The attribution of the octolinear number follows [Cieślik, Section 4.8](https://math-inf.uni-greifswald.de/storages/uni-greifswald/fakultaet/mnf/mathinf/boldt/pdf-dateien/cieslik-steiner-ratio.pdf#page=53). This is a secondary attribution to Lee, Shen and Ding.

The finite checks include two readers for the 32,768 normalized words, the 105 labelled six-leaf topologies, rank and stability certificates and the strip and orientation arguments. The two negative-control suites reject deliberate corruptions. The printed order of the columns in the strip tables and the reflected boundary cases have separate tests. In Lean-Four-Six.zip, Four.four_site and Four.six_optimum are the key formal results. The reader must still check how arbitrary networks reduce to those coordinates and how the stated ratio follows.

## 02. All cardinalities and equality

The proposed global theorem is S ≥ (7 + sqrt(2)) M / 10. Its six-point equality construction makes the associated maximum relative saving (3 - sqrt(2))/10. For equality at arbitrary cardinality one needs the full assembly and separation conditions in Theorem 2. Merely gluing shortest components does not suffice.

The Python readers test the 398 unit-diagram rows, the two surviving modes and the extremal models. The network script tests shared terminals and the examples. The Lean-Unit-Diagrams.zip supplement proves Disk.six_or_strict and Disk.both_examples starting with its inductive definition of an admissible diagram. The regenerated sources were checked against the supplied manifest. In particular, independently examine the production of a marked disk, convergence under smoothing, the selected hierarchy, the passage from terminal forces to the diagram rules, the control of collapsed limits and the recovery of each equality network.

## 03. The eight-terminal gap

The quantity here is Q(x)/L(x) - 1 at a fixed ordered list, where Q is the plane optimum and L the intrinsic disk optimum. It differs from 1 - S(P)/M(P) at a fixed point set. The sharp relative gap is (87558 - 61904 sqrt(2))/78319, about 0.0159905449 percent. Equality is confined to one positive ray. For strictly increasing lists this is an unattained supremum.

The 151 plane drawings comprise 101 base drawings, 45 corrections and 5 further switches. The eight-mark lift check uses the full set, including ties. It verifies signs on 1,276 directed paths, 619 internal arms and 68 joins. Its geometric content is an existence statement for a disk with eight boundary labels at the plane cost. The cheaper disk optimum can occur on a different disk.

The larger computation includes 1,206,595 eight-label frames. An independent arithmetic reader uses all 1,587,600 histories from the geometric inputs. The Lean-Eight-Integral.zip supplement checks Four.sharp_estimate and Four.sharp_at_y for the specified comparisons. Its lattice theorems treat the first discrepancies of an earlier candidate formula, with last entries 9, 36 and 134 in their respective domains. They do not establish a geometrical reduction for arbitrary disks.

## 04. Two demand lists

The lists use the same merger history. The common refinement is part of the question. The formula requires 111 convex terms. The two loss curves can have four and five affine intervals, respectively. The inverse constructions require four, one and one affine maps on the three absolute parameter domains. The choice of map is unrestricted. The tests include an independent calculation from rowsd5.dat and an additional check of the lifts.

## 05. Counting equality networks

The linear recognition procedure and the counting statements about assemblies rely on the given block model. Interpreting them as a count of all equality networks uses Theorems 1, 2 and 14 of Paper 02. The lower exponential rate per site is at least 92^(1/65) in the stated regimes. The existence of a limit is proved for two single-scale classes. The general statement concerns a lower limit. The bounded-strip maxima do not apply to unrestricted sets.

## 06. Minima with prescribed spanning lengths

The sharp counts 23 and 12, or 8 and 7 for distinct lengths, apply below the split price T. The two cases correspond to equality and strict inequality of the disk and plane prices. At the split price, Part III gives a finiteness criterion for sets admitting a split, and studies dimensions and changes of type. The main manuscript leaves open a sharp dimension bound on the full split locus when two cuts can occur and a count of the remaining full minima there. This notation T denotes a partition price, not the two-list function of Paper 04.

The scripts reconstruct 939 ordinary templates and 75 gap templates and check the finite split tests. The query program checks its examples by direct geometry. The programs use the geometric inputs listed in the proof record. Older standalone companion manuscripts are excluded from this code release.

