# The Steiner ratio of the regular octagonal plane and all equality networks

The manuscript is Octagonal-Ratio.pdf and includes the interface to the Lean proof. Build main.tex with pdfLaTeX three times in this folder. The TeX output file is main.pdf. The two large-scale eight-site questions are treated separately and are not prerequisites here.

From the extracted folder run Python 3.11 or later with assertions enabled.

    python -B -S verify.py
    python -B -S proof.py
    python -B -S check.py
    python -B -S circle.py
    python -B -S network_check.py

The first command checks the manifest. The next three independently implement the same unit-diagram conditions. They report 398 rows, meeting the final conditions only in two ways, which recover the six-site model with equal arm sets. Row indices, orientation flags, interval representations and anchors differ. The final command tests finite parts of the multiplicity proof. The periodic argument in Section 7 handles arbitrary k.

Lean-Unit-Diagrams.zip is a separate source archive. Its theorem Disk.six_or_strict checks the unbounded closure conditional on the diagram model. The file circle.py here is byte-identical to that archive's alternative Python implementation. No peer review or priority is claimed. Neither the Python checks nor the Lean proof cover all of the geometry.
