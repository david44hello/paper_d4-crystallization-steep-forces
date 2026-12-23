# Notes on the audit

- `AUDIT.md` is written by `python3 scripts/audit.py --markdown` from Lean's own axiom reports. Every theorem of `CLAIM_MAP.tsv` depends on `propext`, `Classical.choice` and `Quot.sound` only.
- **The theorem of Li is a hypothesis.** An axiom report does not show it. `CLAIM_MAP.tsv` says for every theorem whether it has this hypothesis.
- **Values that Lean fills in.** In Lean a division by zero of real numbers is 0, a sum that does not converge is 0, and the infimum of an empty set of real numbers is 0. The table says for the main places why this does not change a meaning.

| Value | Where | Why it is a real value |
|---|---|---|
| `Estar`, `Ppress`, `Xi` | the class `SteepClass` | The class asks that the three series converge, and `D > 0` follows from `V' < 0`. |
| `Asum`, `ljScale`, `ljEnergy` | Theorem 1.5, Corollary 1.6 | The theorems have `s > 4`, where the sums converge and are positive (`sec7_lj_params`). |
| `zetaD4` | Theorem 1.4 | The theorems have `s > 4`, where the series converges (`eq_6_12_zeta_scale`). |
| `minRiesz`, `ljMin` | Theorems 1.4 (1) and 1.5 (1) | The cube and the space have sets of `N` points for every `N`. The energies are bounded from below. |
| `periodEnergy` | Theorem 1.5 (2) | The set of representatives is not empty, and the theorem says that the sums converge. |
| `energyChange` | Corollary 1.6 | `StrictlyStable` says that the sums converge absolutely. |
| `ballEnergy` | Theorem 1.3 | It is 0 for a ball without a point. A set of positive density has points in all large balls. |
| `palmEnergy` | Theorem 1.3 (3) | The intensity is a positive finite number there. |
| `cubicCount` | `LiLocalCount` | In a packing only finitely many terms are not zero. |

- **Not formalized:** the explicit value for the sphere `S⁴`, that smooth compact manifolds are rectifiable sets, the order 1152 of the symmetry group of the lattice, the formula for the numbers of vectors in all shells (the first twelve are proved), the sharper bound for the shells, that a probability space in `Type` is enough for every stationary point process, and the discussion of the literature.
