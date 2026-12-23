# Four-Dimensional Crystallization Holds for Steep Forces, Settling Cohn–Kumar–Schürmann's (2009) Low-Density Conjecture

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v2  
**Permanent record:** https://mathpreprints.org/LDQTD.SLWJO  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25550680  
**Preprint (Zenodo, all versions):** https://doi.org/10.5281/zenodo.25323816  
**Preprint (Hexagon):** https://hexagonmath.org/2612.04528

This repository contains the manuscript, its LaTeX source, and the Lean 4 formalization (`lean/`, `comparator/`).

## Summary

Cohn, Kumar, and Schürmann conjectured in 2009, from numerical evidence, that the root lattice `D_4` is a ground state of the Gaussian core model in `ℝ⁴` at every density; we prove this at low density. More generally, we prove that scaled `D_4` minimizes pair energy globally among all locally finite configurations in `ℝ⁴` of fixed (or greater) lower density for every sufficiently steep convex decreasing potential, including hypersingular Riesz potentials `r^(−s)` for large finite `s ≥ s_0`. Every minimizing periodic set at that density is isometric to scaled `D_4`, and every minimizing stationary point process of that intensity is supported almost surely on its rigid motions. Because the four-dimensional Cohn–Elkies linear programming bound has a strict gap even for hard spheres, we instead prove a finite-window coercive pressure inequality combining localized defect-interface bounds from the four-dimensional sphere packing theorem with equivariant `W(F_4)` root-path averaging; our proofs add no new computer assistance while inheriting the stated verification contracts of the four-dimensional sphere packing theorem. Consequences include `C_{s,4} = 2^(s/4) ζ_{D_4}(s)` with unit-cube deficit `−Θ_s(N^(−1/4))`, free-boundary four-dimensional Lennard–Jones crystallization with `N^(3/4)` surface scaling, and strict finite-rearrangement stability.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/d4_crystallization_steep_forces_v2.pdf` | Manuscript PDF (`v2`, 30 pages) |
| `paper/d4_crystallization_steep_forces_v2.tex` | LaTeX source (`v2`) |
| `lean/` | Lean 4 formalization, statement by statement in `lean/CLAIM_MAP.tsv` |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_d4-crystallization-steep-forces/tree/v1/lean (checked with `lake comparator` using `nanoda` 0.4.32). 26 of 31 checked statements are proved unconditionally (Lemmas 1.1, 2.1, 2.2, and 4.3, Table 2, some facts about H and P/D in Section 1.1, Equations 1.17, 3.19, 5.9, 6.12, 7.2, and 7.3, the upper bounds in Equations 1.14 and 1.18, the packing count and, given Equation 3.17, the pigeonhole step of Proposition 3.3, and the Loomis–Whitney inequality), and 5 (Part 1 of Theorem 1.3 except the density of the lattice, the lower bound in Equation 1.14, and the constant in Theorem 1.4) are proved from Theorem 1.2 without its coercive term, which this paper proves by hand using cited results, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Theorem 1.2, Corollary 1.6, and all other parts and results are not formalized as stated.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 03:28:16 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981270** (`2026-12-23 03:56:44 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
