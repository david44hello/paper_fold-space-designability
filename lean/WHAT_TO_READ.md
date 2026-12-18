# What to read

This folder contains a Lean 4 (`v4.35.0`) formalization of the mathematical framework in Section 2 and the regularized contact-matrix log-determinant sign results in Section 4 of *Nature's Favorite Protein Folds Are Not Just the Easiest to Design* (Concept DOI `10.5281/zenodo.25363757`).

## What is proved

Every theorem, corollary, and proposition in Section 2, together with the Section 4 regularized contact-matrix log-determinant sign results, is proved unconditionally from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) alone, with no custom axioms, no `sorry`, and no unproved external hypotheses:

1. **Random-order Gibbs capacity lower bound and temperature matching (`FoldSpaceDuality.Proofs.GibbsAndKL`):**
   - `autoregressive_proposal_isPMF`: any autoregressive factorized proposal built from normalized conditional step distributions defines a normalized PMF on sequence space.
   - `thm_1_nonempty`, `thm_1_gibbs_lower_bound`, `thm_1_gibbs_supremum`: Theorem 1 — positive marginal acceptance `f_T(X) > 0` constructively certifies `|V| ≥ 1`, the random-order Gibbs bound obeys `B(X; T) ≤ c_des(X) ∈ [0, log₂ |A|]` (permitting zero proposal probabilities and zero conditional acceptance on individual orders), and taking the supremum over any nonempty family of valid proposals preserves the bound.
   - `cor_1_mismatch_identity`, `cor_1_mismatch_arbitrary_sign`: Corollary 1 — for normalized `(p, q)` with `f_T(X) > 0` and `p₁ > 0` on the conditional support in `V`, evaluating untempered log-likelihoods `-log₂ p₁` on samples drawn from `q` shifts the bound by exactly `(1/L) E_{(s,π) | V}[log₂(q / p₁)]`; explicit 20-letter tempered softmax witnesses (`T ≠ 1`) produce both a strictly positive discrepancy where the mismatched expression exceeds `c_des(X)` and a strictly negative discrepancy.

2. **Distribution-free per-domain finite-sample lower confidence bounds (`FoldSpaceDuality.Proofs.ClopperPearsonAndHoeffding`, `FoldSpaceDuality.Proofs.MaurerPontil`):**
   - `beta_binomial_cdf_eq`, `clopper_pearson_coverage`: exact Beta–Binomial CDF integral identity `binomUpperTail N k p = I_p(k, N - k + 1)` and distribution-free Clopper–Pearson lower-confidence coverage `≥ 1 - δ` (proved directly from strict monotonicity and inversion of the binomial upper tail, with the Beta integral equivalence proved separately).
   - `maurer_pontil_empirical_bernstein`: self-contained proof from Mathlib of the Maurer–Pontil (2009) Empirical-Bernstein inequality (Theorem 4, with constant `7 / (3(k - 1))`) on finite i.i.d. product spaces via two direct finite-product exponential tail bounds.
   - `thm_2_hoeffding_lcb`, `thm_2_maurer_pontil_lcb`, `thm_2_bonferroni_grid`: Theorem 2 — unconditional `1 - α` coverage of `max(0, c_des(X))` (with `c_des(X) = -∞` on an empty basin), nonempty-basin `1 - α` coverage of `c_des(X)`, constructive non-emptiness from `K ≥ 1`, and family-wise `1 - α` coverage across a pre-specified grid of `m` temperatures at Bonferroni level `α / m`.

3. **Exact KL gap, inverse-probability volume identity, and high-temperature limit (`FoldSpaceDuality.Proofs.GibbsAndKL`):**
   - `thm_3_volume_identity`: Theorem 3(a) — unbiased inverse-probability counting identity `|V| = E_{(s,π)}[1[s ∈ V] / q(s | π)]` when `q(s | π) > 0` on `V` for every order `π` with `p(π) > 0`.
   - `thm_3_kl_gap_identity`: Theorem 3(b) — exact two-term base-2 KL gap decomposition of `c_des(X) - B(X; T)` whenever `f_T(X) > 0` (without requiring full support on `V`), with both KL terms proved non-negative.
   - `thm_3_high_temp_limit`: population `T → ∞` limit for full-support order-dependent step-wise tempered autoregressive proposals showing `q_T → Unif(A^L)`, `f_T(X) → |V| / |A|^L`, and `B(X; T) → c_des(X)` for any nonempty basin `V`.

4. **Pairwise-covariance variance decomposition and Boltzmann entropy scaling (`FoldSpaceDuality.Proofs.SpectralDuality`):**
   - `prop_1_boltzmann_entropy_deriv`, `prop_1_small_beta_expansion`: Proposition 1(1) — exact fixed-profile derivative `∂_β H_i(β) = -(β / ln 2) Var_{p_i(·; β)}(g) ≤ 0`, monotonicity on `[0, ∞)`, and asymptotic expansion `H_i(β) = log₂ |A| - (β² / (2 ln 2)) Var(g) + O(β³)` as `β → 0`.
   - `prop_1_variance_decomposition`, `prop_1_trace_and_perron`: Proposition 1(2) — exact single-mutant shift formula, orthogonal domain-averaged variance quadratic form, decorrelated-neighbor trace reduction `(σ² / L) Tr(C²)`, and Perron-aligned specialization.

5. **Regularized contact-matrix log-determinant (`FoldSpaceDuality.Proofs.SpectralDuality`):**
   - `sec_4_logdet_empty`, `sec_4_logdet_neg`: Section 4 (Methods) — the regularized log-determinant vanishes on the empty contact graph (`C = 0`) and is strictly negative on every non-empty symmetric zero-diagonal contact matrix satisfying `1 + 0.08 λ_r(C) ≥ 10⁻⁶`.

## What is outside the formalization

Empirical data analyses, structural censuses, wet-lab stability regressions, forward-folding predictor benchmarks, DNA language-model contrasts, and exploratory symbolic-law fits in Sections 3 and 4 are numerical/statistical evaluations on experimental and structural datasets rather than deductive mathematical theorems; they are reproduced by the paper's companion analysis archive and are recorded as `not formalized` in [CLAIM_MAP.tsv](CLAIM_MAP.tsv).

## Layout

- `FoldSpaceDuality/Defs/`: definitions (`Capacity.lean`, `FiniteSample.lean`, `Spectral.lean`).
- `FoldSpaceDuality/Paper/Statements.lean`: all 21 formalized theorem statements.
- `FoldSpaceDuality/Proofs/`: proofs split across `GibbsAndKL.lean`, `ClopperPearsonAndHoeffding.lean`, `MaurerPontil.lean`, and `SpectralDuality.lean`.
- `PrintAxioms.lean`: quick `#check` and `#print axioms` verification for all main theorems.
- `RegistryChallenge.lean`, `RegistrySolution.lean`, `comparator.json`: zero-custom-definition pure-Mathlib comparison target `FoldSpaceDualityTarget.fold_space_designability_theorems` (`definition_names: []`, `enable_nanoda: true`) and its complete proof from `FoldSpaceDuality`.
- `CLAIM_MAP.tsv`, `FROZEN_STATEMENTS_SHA256SUMS`, `formalization.yaml`: paper-to-Lean claim map, frozen statement hashes, and registry metadata.

## How the release was verified

All checks ran from a clean empty build directory on Lean `v4.35.0` (`eb6cafb7`) with pinned Mathlib `v4.35.0`:

- **Clean build and axiom audit:** `bash scripts/check.sh` passed from empty in `67.01` s (peak RSS `3.17` GiB) with zero build warnings and a clean working tree afterward. Both `scripts/audit.py` and `PrintAxioms.lean` verified all 21 mapped declarations depend strictly on `propext`, `Classical.choice`, and `Quot.sound` alone.
- **Native kernel replay and seven all-module export checker runs:** Native Lean replay accepted all 8 declaring modules plus 1 declaration-free parent module (zero skipped `unsafe`/`partial` exclusions). The full all-module declaration export (`45,002` declaration records including dependencies of `367` distinct project names across `368` inventory entries) passed all seven independent checker runs: Lean default (`leanchecker --from-export`), Lean paranoid (`leanchecker-paranoid --from-export`), `Lean4Lean` (`44,999`), `con-leche` (`45,002`), `con-ron` (`45,002`), bundled `nanoda` (`46,956`), and standalone `nanoda 0.4.32` (`46,956`). Bundled and standalone `nanoda` are two runs of one implementation family; both reported zero type-checking errors and one pretty-printer error (`Unable to print axioms`), with the three-axiom inventory verified directly by Lean probes and the export inventory.
- **Sandboxed statement comparison (`lake comparator`):** `lake comparator` (configured with `comparator.json` and standalone `nanoda 0.4.32`) verified `FoldSpaceDualityTarget.fold_space_designability_theorems` with zero custom definitions and standard axioms only.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
