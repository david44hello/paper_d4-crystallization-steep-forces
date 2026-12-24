# Four-Dimensional Crystallization Holds for Steep Forces, Settling Torquato–Stillinger's (2008) 4D Gaussian-Core Conjecture at Low Density

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-24)  
**Permanent record:** https://mathpreprints.org/LDQTD.SLWJO  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25582075  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25323816  
**Hexagon Math:** https://hexagonmath.org/2612.04528

## Abstract

Torquato and Stillinger conjectured in 2008 that the root lattice D4 is a ground state of the Gaussian core model in R^4 at every density, and Cohn, Kumar, and Schürmann supported this with simulations in 2009; we prove it at low density. More generally, we prove that scaled D4 minimizes pair energy globally among all locally finite configurations in R^4 of fixed (or greater) lower density for every sufficiently steep convex decreasing potential, including hypersingular Riesz potentials r^(-s) for large finite s ≥ s_0. Every minimizing periodic set at that density is isometric to scaled D4, and every minimizing simple stationary point process of that intensity is supported almost surely on its rigid motions.

Because the four-dimensional Cohn–Elkies linear programming bound has a strict gap even for hard spheres, we instead prove a finite-window coercive pressure inequality combining localized defect-interface bounds from the four-dimensional sphere packing theorem (hexagon:2612.02146) with equivariant W(F4) root-path averaging; our proofs add no new computer assistance while inheriting the stated verification contracts of that theorem. Consequences include C_{s,4} = 2^{s/4} ζ_{D4}(s) with unit-cube deficit −Θ_s(N^(-1/4)), strict finite-rearrangement stability, and, for four-dimensional Lennard–Jones potentials with large exponents, crystallization among periodic sets and the energy of free clusters up to a surface term of order N^(3/4).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_d4-crystallization-steep-forces/tree/main/lean (Lemma 1.1, Theorems 1.2–1.5, and Corollary 1.6, stated as nine theorems and checked with lake comparator using nanoda 0.4.32). Lemma 1.1 is proved using only Lean's three standard axioms. The others use in addition one theorem of another author, which is taken as a hypothesis: Proposition 2.1 of version 2 of [12], on the neighbors of a ball in a packing. No step of this paper is assumed. Not formalized are the value (6.18) for S^4, the remark that compact smooth manifolds are rectifiable, the order of the symmetry group of H, the general formula and the bound for the shell multiplicities n_l, and the numerical curves in the figures. Lemmas 2.3–2.5, 3.1, 3.2, 4.1, and 5.1 and Propositions 3.3 and 4.2 are not stated in Lean as printed. In several places the Lean proof takes another way than the text. In particular, it does not use Theorem 2 of [1] for Part 2 of Theorem 1.4. The file lean/CLAIM_MAP.tsv lists every compared theorem with its conditions. Names and numbers in square brackets are those of the paper's reference list.

Theorem numbers as in version 3 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000142&version=1

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_d4-crystallization-steep-forces/

## Contents

- `paper/d4_crystallization_steep_forces_v3.pdf`: the paper (v3, 31 pages).
- `paper/d4_crystallization_steep_forces_v3.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, and for the files of other public libraries in `lean/` their authors, see `NOTICE`. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_d4-crystallization-steep-forces/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_d4-crystallization-steep-forces/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 03:28:16 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981270** (`2026-12-23 03:56:44 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_d4-crystallization-steep-forces/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_d4-crystallization-steep-forces/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 04:06:18 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981388** (`2026-12-24 04:19:06 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
