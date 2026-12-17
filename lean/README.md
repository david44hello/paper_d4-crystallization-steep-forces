# Lean proofs: four-dimensional crystallization for steep forces

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_d4-crystallization-steep-forces).

This folder proves in Lean 4, with Lean's mathematical library, selected parts of the paper that do not rest on the computer-assisted geometry of the four-dimensional sphere packing theorem: the facts about the lattice H, Lemma 1.1, Lemmas 2.1, 2.2 and 4.3, the upper half of the unit-cube Riesz bound in Theorem 1.4 (1), the Lennard–Jones parameters and the upper half of the surface law in Theorem 1.5 (1), the four-dimensional Loomis–Whitney inequality, and further steps of the paper's own proofs. It also proves the deductions from Theorem 1.2 to Theorem 1.3 (1), to the lower half of the Riesz bound and to the value of the Riesz constant, each with the weak form of (1.10) as an explicit hypothesis. Theorem 1.2 itself is not formalized. No cited result is assumed.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 31 distinct declarations across 30 mapped rows (11 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
