# Kernel axiom audit

Lean reported dependencies for 21 distinct declarations in 21 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 1.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `FoldSpaceDuality.autoregressive_proposal_isPMF` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `FoldSpaceDuality.beta_binomial_cdf_eq` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `FoldSpaceDuality.clopper_pearson_coverage` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `FoldSpaceDuality.cor_1_mismatch_arbitrary_sign` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `FoldSpaceDuality.cor_1_mismatch_identity` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `FoldSpaceDuality.maurer_pontil_empirical_bernstein` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `FoldSpaceDuality.prop_1_boltzmann_entropy_deriv` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `FoldSpaceDuality.prop_1_small_beta_expansion` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `FoldSpaceDuality.prop_1_trace_and_perron` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `FoldSpaceDuality.prop_1_variance_decomposition` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `FoldSpaceDuality.sec_4_logdet_empty` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `FoldSpaceDuality.sec_4_logdet_neg` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `FoldSpaceDuality.thm_1_gibbs_lower_bound` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `FoldSpaceDuality.thm_1_gibbs_supremum` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `FoldSpaceDuality.thm_1_nonempty` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `FoldSpaceDuality.thm_2_bonferroni_grid` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `FoldSpaceDuality.thm_2_hoeffding_lcb` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `FoldSpaceDuality.thm_2_maurer_pontil_lcb` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `FoldSpaceDuality.thm_3_high_temp_limit` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `FoldSpaceDuality.thm_3_kl_gap_identity` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `FoldSpaceDuality.thm_3_volume_identity` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
