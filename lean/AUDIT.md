# Kernel axiom audit

Lean reported dependencies for 31 distinct declarations in 30 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 11.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `D4Crystallization.app_A_shell_table` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.eq_1_2_Q0_orthogonal_image` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.eq_1_3_root_shell` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.eq_3_19_homothety_return` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.eq_5_9_linear_cancel` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.eq_6_12_zeta_scale` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.eq_7_2_lj_virial` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.eq_7_2_lj_virial_summable` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.eq_7_3_lj_contact` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.lemma_1_1_gaussian_riesz` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.lemma_1_1_stretched_yukawa` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.lemma_2_1_pruning` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.lemma_2_2_covering_cosine` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.lemma_4_3_quad_steep` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.prop_3_3_packing_count` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.prop_3_3_pigeonhole` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.sec1_1_H_covering_radius` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.sec1_1_H_lattice_covolume` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.sec1_1_H_norms` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.sec1_1_P_div_D` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.sec1_1_shell_growth` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.sec5_2_P_div_D_sharp` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.sec7_lj_params` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.sec7_loomis_whitney` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.theorem_1_3_1_H_attains` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.theorem_1_3_1_gaussian_of_weakPressure` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.theorem_1_3_1_of_weakPressure` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.theorem_1_4_1_limit_of_weakPressure` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.theorem_1_4_1_lower_of_weakPressure` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.theorem_1_4_1_upper` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `D4Crystallization.theorem_1_5_1_upper` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
