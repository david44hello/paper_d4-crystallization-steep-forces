# Torquato and Stillinger's (2008) Gaussian-Core Conjecture Holds in Four Dimensions at Low Density

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v4` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/LDQTD.SLWJO  
**Preprint (Zenodo, v4):** https://doi.org/10.5281/zenodo.25770532  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25323816  
**Hexagon Math:** https://hexagonmath.org/2612.04528

## Abstract

In the Gaussian core model, particles repel each other with a Gaussian potential. Torquato and Stillinger conjectured in 2008 that in R^4 the root lattice D4 has the least energy per particle at every density. Until now, D4 was known to be the best lattice, but it was not known to be the best configuration. We prove the conjecture at all sufficiently low densities, and we show that a scaled copy of D4 is the only periodic ground state up to rigid motions. The proof covers a class of steep repulsive potentials, among them the power laws r^(-s) for all large s. For these s we also prove the conjecture of Brauchart, Hardin, and Saff on the leading constant in the asymptotic Riesz energy of N points on a four-dimensional set. For the Lennard–Jones potentials r^(-2s) - 2r^(-s) with large s, a scaled D4 is again the only periodic ground state. The proof combines K. Li's solution of the four-dimensional sphere packing problem with an average over paths in the lattice.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_d4-crystallization-steep-forces/tree/main/lean (Lemma 1.1, Theorems 1.2–1.5, and Corollary 1.6, stated as nine theorems and checked with lake comparator using nanoda 0.4.32). Lemma 1.1 is proved using only Lean's three standard axioms. The others use in addition one theorem of another author, which is taken as a hypothesis: Proposition 2.1 of version 2 of [20], on the neighbors of a ball in a packing. No step of this paper is assumed. Not formalized are the value (6.12) for S^4, the remark that compact smooth manifolds are rectifiable, the order of the symmetry group of H, the general formula and the bound for the shell multiplicities n_l, the remark on the exponential potential after Theorem 1.3, the statements of the Discussion, and the curves in the figures. Lemmas 2.3–2.5, 3.1, 3.2, 4.1, 5.1, C.1, and C.2 and Propositions 3.3 and 4.2 are not stated in Lean as printed. In several places the Lean proof takes another way than the text. In particular, it does not use Theorem 2 of [5] for Part 2 of Theorem 1.4. The file lean/CLAIM_MAP.tsv lists every compared theorem with its conditions. The numbers of theorems, lemmas, propositions, and tables are the same in versions 3 and 4 of the paper, but the formula numbers in the Lean files are those of version 3. Names and numbers in square brackets are those of the paper's reference list.

Theorem numbers as in version 4 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000142&version=1

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_d4-crystallization-steep-forces/

## Contents

- `paper/d4_crystallization_steep_forces_v4.pdf`: the paper (v4, 36 pages).
- `paper/d4_crystallization_steep_forces_v4.tex`: its LaTeX source.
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
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_d4-crystallization-steep-forces/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_d4-crystallization-steep-forces/blob/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 23:09:55 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982222** (`2026-12-29 23:27:59 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
