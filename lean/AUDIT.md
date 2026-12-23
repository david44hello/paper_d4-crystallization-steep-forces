# Kernel axiom audit

Lean reported dependencies for 38 distinct declarations in 38 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 4.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `D4Crystallization.app_A_shell_table` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.corollary_1_6_lennard_jones` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.eq_1_2_Q0_orthogonal_image` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.eq_1_3_root_shell` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.eq_3_19_homothety_return` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.eq_5_9_linear_cancel` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.eq_6_12_zeta_scale` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.eq_7_2_lj_virial` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.eq_7_2_lj_virial_summable` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.eq_7_3_lj_contact` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.lemma_1_1_gaussian_riesz` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.lemma_1_1_stretched_yukawa` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.lemma_2_1_pruning` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.lemma_2_2_covering_cosine` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.lemma_4_3_quad_steep` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.prop_3_3_packing_count` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.prop_3_3_pigeonhole` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.sec1_1_H_covering_radius` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.sec1_1_H_lattice_covolume` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.sec1_1_H_norms` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.sec1_1_P_div_D` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.sec1_1_shell_growth` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.sec5_2_P_div_D_sharp` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.sec7_lj_params` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.sec7_loomis_whitney` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.theorem_1_3_1_H_attains` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.theorem_1_3_1_gaussian_of_weakPressure` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.theorem_1_3_1_of_weakPressure` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.theorem_1_3_gaussian` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.theorem_1_4_1_limit_of_weakPressure` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.theorem_1_4_1_lower_of_weakPressure` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.theorem_1_4_1_upper` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.theorem_1_4_cube` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.theorem_1_4_rectifiable` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.theorem_1_5_1_upper` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.theorem_1_5_periodic` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.theorem_1_5_surface` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.theorems_1_2_and_1_3` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
