# What to read

This folder proves in Lean 4, with Lean's mathematical library (Mathlib), selected parts of the paper *Four-dimensional crystallization holds for steep forces* that do not rest on the computer-assisted geometry of the four-dimensional sphere packing theorem [Li26]. It proves the facts about the lattice H, Lemma 1.1 (all three parts), Lemmas 2.1, 2.2 and 4.3, the upper half of the unit-cube Riesz bound (1.14) in Theorem 1.4 (1) for every s > 4, the equilibrium parameters (1.17) and the upper half of the Lennard–Jones surface law (1.18) in Theorem 1.5 (1), the four-dimensional Loomis–Whitney inequality, and further steps of the paper's own proofs. It also proves the deductions of Section 6 from Theorem 1.2: Theorem 1.3 (1) with its Gaussian case, the lower half of (1.14) and the limit that gives C_{s,4}.

Theorem 1.2 itself, the finite-window coercive pressure inequality, is not formalized. Its proof combines [Li26, Theorem 1.1(a), Propositions 2.1, 3.1, 4.1, 5.1 and 8.1] with Sections 2–5 of the paper (Voronoi cells, solid-angle fractions, sector scores and the propagation of local lattice frames). The theorems that the paper deduces from Theorem 1.2 are stated here as implications: their hypothesis `WeakPressure V` is (1.10) with the coercive term `c D (m + b + Q) ≥ 0` dropped, which follows from Theorem 1.2.

No cited result is assumed. The Lean files contain no axioms of their own, and no computer check is taken as given: the twelve shell counts of Appendix A are computed by Lean's kernel.

The paper's claims are listed in [CLAIM_MAP.tsv](CLAIM_MAP.tsv), each with its Lean theorem or the reason it is outside the formalization. The statements are in [D4Crystallization/Paper/Statements.lean](D4Crystallization/Paper/Statements.lean), the definitions in [D4Crystallization/Defs.lean](D4Crystallization/Defs.lean) and [D4Crystallization/DefsStep2.lean](D4Crystallization/DefsStep2.lean). [AUDIT.md](AUDIT.md) lists the axioms Lean reports for each theorem: only `propext`, `Classical.choice` and `Quot.sound`.

## Proved

The lattice `H = 2ℤ⁴ ∪ ((1,1,1,1) + 2ℤ⁴)` (Section 1.1 and Appendix A):

- `eq_1_2_Q0_orthogonal_image` ((1.2)): Q₀ is orthogonal and Q₀(√2 D₄) = H.
- `sec1_1_H_lattice_covolume`: H is an additive subgroup containing 2ℤ⁴, and the cube [0,2)⁴, a fundamental cell of 2ℤ⁴ of volume 16, holds exactly two points of H. These facts give the covolume 8.
- `sec1_1_H_norms`: the shortest nonzero vectors have length 2, and the nonzero squared lengths are exactly the numbers 4k, k ≥ 1.
- `sec1_1_H_covering_radius`: the covering radius is √2.
- `eq_1_3_root_shell` ((1.3)): R = {±2eₖ} ∪ {(±1, ±1, ±1, ±1)} and |R| = 24.
- `app_A_shell_table` (Table 2): the twelve shell counts n_{2√k}, k = 1, …, 12, and the formula 24 Σ_{d ∣ k, d odd} d for these k.
- `sec1_1_shell_growth`: n_l ≤ C l³.

The steep class of potentials (Sections 1.1, 4.3 and 5.2):

- `lemma_1_1_gaussian_riesz`, `lemma_1_1_stretched_yukawa` (Lemma 1.1): Gaussian, Riesz, stretched exponential and Yukawa potentials with large enough parameter belong to the class 𝒱(η, u₀, K, δ₀), with convergence of every series in (1.4) and (1.7).
- `sec1_1_P_div_D`, `sec5_2_P_div_D_sharp`: D > 0, D ≤ P ≤ 2D, and 3/2 ≤ P/D ≤ 3/2 + Ξ(V)/32 for every V in the class.
- `lemma_4_3_quad_steep` (Lemma 4.3): the first-shell quadratic steepness (4.11), for Gaussians with a ≥ K + 1 and Riesz potentials with s ≥ 12K.
- `eq_5_9_linear_cancel` ((5.9)): the cancellation of the linear coefficient of T.

Steps of the proof of Theorem 1.2 that need no input from [Li26]:

- `lemma_2_1_pruning` (Lemma 2.1, (2.1)): the reduction to a separated configuration.
- `lemma_2_2_covering_cosine` (Lemma 2.2, (2.4)): every unit vector makes cosine at least 1/√2 with some root direction.
- `prop_3_3_packing_count`, `prop_3_3_pigeonhole`, `eq_3_19_homothety_return` (proof of Proposition 3.3): the packing count used to derive (3.17), the pigeonhole step that gives the quiet-layer inequality of (3.15), and the homothety return (3.19).

The Riesz constant (Theorem 1.4 (1), Section 6.4):

- `eq_6_12_zeta_scale` ((6.12)): for s > 4 the series converge, E_* = 2^{-s/2} ζ_{D₄}(s) and 8^{s/4} E_* = 2^{s/4} ζ_{D₄}(s).
- `theorem_1_4_1_upper` (upper half of (1.14)): ℰ_s([0,1]⁴; N)/N^{1+s/4} − 2^{s/4} ζ_{D₄}(s) ≤ −2^{−(s+3)/4} N^{−1/4} for every s > 4 and N ≥ 2. The paper states it for s ≥ s₀.

Lennard–Jones (Theorem 1.5 (1), Section 7.1):

- `sec7_lj_params` ((1.17)): for s > 4 and every λ > 0 the energy per particle of λH is at least e_s; among λ > 0, equality holds exactly at λ = λ_s.
- `eq_7_2_lj_virial`, `eq_7_2_lj_virial_summable` ((7.2)): the series Σ |v| W′(|v|) converges and equals 0.
- `eq_7_3_lj_contact` ((7.3)): for each δ ∈ (0, 1/10) there are c > 0 and s₁ with W(2 + u) ≥ W(2) + W′(2)u + cu² for |u| ≤ δ and s ≥ s₁. The proof takes c = 1 and s₁ = 5.
- `theorem_1_5_1_upper` (upper half of (1.18)): the minimal N-particle energy is at most N e_s + C_s N^{3/4} for every s > 5 and N ≥ 2. The paper states it for s ≥ s₁.
- `sec7_loomis_whitney`: the four-dimensional Loomis–Whitney inequality |U|³ ≤ ∏ᵢ |πᵢ(U)| for every compact U.

Deductions from Theorem 1.2 (each takes `WeakPressure V` as a hypothesis):

- `theorem_1_3_1_of_weakPressure` (Theorem 1.3 (1), (6.1)–(6.2)): for V in the steep class, every locally finite Λ with lower (or upper) density at least 1/8 has lower (or upper) limiting energy at least E_*. Densities and energies take values in [0, ∞].
- `theorem_1_3_1_H_attains`: for V in the steep class, every rigid motion of H has lower and upper limiting energy E_*. The theorem takes `WeakPressure V` as a hypothesis; its proof uses it only for the lower bound.
- `theorem_1_3_1_gaussian_of_weakPressure`: the Gaussian case. Suppose e^{−a r²} satisfies the hypotheses for every a ≥ a₀. Let ρ ∈ (0, (π/a₀)²/8] and t = (8ρ)^{−1/4}. Then, for e^{−π r²}, the lattice tH has lower limiting energy E_* of e^{−a r²} with a = πt², and every locally finite set of lower density at least ρ has lower limiting energy at least that of tH. (The lattice tH has density ρ; the Lean statement does not assert this.)
- `theorem_1_4_1_lower_of_weakPressure` (lower half of (1.14)): for s > 4, ℰ_s([0,1]⁴; N)/N^{1+s/4} − 2^{s/4} ζ_{D₄}(s) ≥ −C_s N^{−1/4}.
- `theorem_1_4_1_limit_of_weakPressure`: for s > 4, ℰ_s([0,1]⁴; N)/N^{1+s/4} → 2^{s/4} ζ_{D₄}(s), the value C_{s,4}.

## Not formalized

- Theorem 1.2, and Lemmas 2.3–2.5, 3.1, 3.2, 4.1, 5.1 and Propositions 3.3, 4.2 as wholes: they rest on [Li26] and on the Voronoi volume expansion, solid-angle fractions and sector scores, which are not built here (Voronoi cells themselves are defined, for (3.19)). Their steps listed above are proved.
- Theorem 1.3 (2) and (3): they rest on the coercive term of (1.10) and on [Li26, Proposition 8.1, Section 6.2].
- The lower half of (1.18) and Theorem 1.5 (2): they rest on the separate zero-pressure coercive estimate (7.7) of Section 7.1, which uses [Li26, Propositions 2.1 and 8.1, Section 6.2] and the root-path averaging of Section 5.
- Corollary 1.6: it rests on (1.10) and on (7.7), with [Li26, Section 6.2].
- Theorem 1.4 (2): it rests on [BHS08, Theorems 1–2] and on Hausdorff measure of rectifiable sets.
- The symmetry group W(F₄) of H, the shell formula of Appendix A for k > 12, and the sharper shell bound C l² log(l + 2).

## Where the Lean proofs take another route

- Upper half of (1.14): the proof counts the points of the two cosets of 2ℤ⁴ in the closed cube directly and counts the missing neighbours y + 2e₁ along forward edges, instead of the shift average (6.15) and the maximal point on each line.
- (7.3): the proof uses an exact identity for W(2 + u) − W(2) − W′(2)u, Bernoulli's inequality and α = A_s/A_{2s} ≥ 1, instead of the convexity split and the estimate α = 1 + O(2^{−s/2}). It gives the witnesses c = 1 and s₁ = 5.

## How this release was checked

On the Lean files of this folder:

- every proof was built from an empty project, with the prebuilt dependencies, by the command of [README.md](README.md), and Lean's `#print axioms` was run for each of the 31 theorems: each depends on `propext`, `Classical.choice` and `Quot.sound`, and on no other axiom;
- Lean's kernel replayed all 34 modules that contain declarations (the remaining module only imports other modules);
- the export of the whole library was rechecked by seven checker runs, and all seven checker runs passed: Lean's kernel checker in its default and `--paranoid` modes, `lean4lean`, `con-leche`, `con-ron`, and NanoDa (the copy bundled with the comparator and the standalone NanoDa 0.4.32);
- `lake comparator` passed in its standard and `--paranoid` modes, using NanoDa 0.4.32.

## Comparing the statements

The folder [comparator](../comparator) includes these two inputs:

- `Challenge.lean`, which states the 31 theorems of `D4Crystallization/Paper/Statements.lean` with their proofs left open;
- `comparator.json`, which lists those theorems and permits only the axioms `propext`, `Classical.choice` and `Quot.sound`.

`lake comparator` checks that each listed theorem is proved in the library with exactly the challenge's statement, using only those axioms. It does not check that these statements match the paper; [CLAIM_MAP.tsv](CLAIM_MAP.tsv) and this guide describe that correspondence. [comparator/README.md](../comparator/README.md) gives the commands.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
