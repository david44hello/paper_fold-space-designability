-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FoldSpaceDuality.Defs.Capacity
public import FoldSpaceDuality.Defs.FiniteSample
public import FoldSpaceDuality.Defs.Spectral
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import FoldSpaceDuality.Proofs.ClopperPearsonAndHoeffding
public import FoldSpaceDuality.Proofs.GibbsAndKL
public import FoldSpaceDuality.Proofs.MaurerPontil
public import FoldSpaceDuality.Proofs.SpectralDuality

/-!
# Formalized statements

Main mathematical theorems, corollaries, propositions, and spectral identities
for predictor-defined sequence-basin capacity bounds, finite-sample confidence
bounds, KL tightness, pairwise-covariance variance decomposition, and the
regularized contact-matrix log-determinant.
-/

@[expose] public section

namespace FoldSpaceDuality

open Filter Topology
open scoped BigOperators

/-! ## Section 2.1: Exact random-order Gibbs capacity bound and temperature matching -/

/-- Autoregressive factorized proposals built from normalized step distributions
are normalized probability mass functions on sequence space. -/
theorem autoregressive_proposal_isPMF {α : Type*} [Fintype α] [DecidableEq α] {L : ℕ}
    (step : (t : Fin L) → (Fin t.1 → α) → α → ℝ)
    (hstep : ∀ t pref, IsPMF (step t pref)) (π : Equiv.Perm (Fin L)) :
    IsPMF (autoregressiveProposal step π) :=
  autoregressive_proposal_isPMF_proof step hstep π

/-- Theorem 1 (constructive non-emptiness): positive marginal acceptance
`f_T(X) > 0` guarantees `|V| ≥ 1`. -/
theorem thm_1_nonempty {γ α : Type*} [Fintype γ] [Fintype α] {L : ℕ}
    (p : γ → ℝ) (q : γ → (Fin L → α) → ℝ) (V : Finset (Fin L → α))
    (hp : IsPMF p) (hq : IsCondPMF q) (hf : 0 < marginalAccept p q V) :
    V.Nonempty :=
  thm_1_nonempty_proof p q V hp hq hf

/-- Theorem 1 (Exact Random-Order Gibbs Capacity Lower Bound):
for any normalized proposal with `f_T(X) > 0`, `B(X; T) ≤ c_des(X)` and
`0 ≤ c_des(X) ≤ log₂ |A|`. -/
theorem thm_1_gibbs_lower_bound {γ α : Type*} [Fintype γ] [Fintype α] {L : ℕ}
    (hL : 0 < L) (p : γ → ℝ) (q : γ → (Fin L → α) → ℝ) (V : Finset (Fin L → α))
    (hp : IsPMF p) (hq : IsCondPMF q) (hf : 0 < marginalAccept p q V) :
    gibbsBound L p q V ≤ cDes L V ∧ 0 ≤ cDes L V ∧ cDes L V ≤ log2 (Fintype.card α : ℝ) :=
  thm_1_gibbs_lower_bound_proof hL p q V hp hq hf

/-- Theorem 1 (supremum preservation): taking the supremum over any nonempty
family of valid proposals with `f_T(X) > 0` preserves `≤ c_des(X)`. -/
theorem thm_1_gibbs_supremum {ι γ α : Type*} [Nonempty ι] [Fintype γ] [Fintype α] {L : ℕ}
    (hL : 0 < L) (V : Finset (Fin L → α))
    (p : ι → γ → ℝ) (q : ι → γ → (Fin L → α) → ℝ)
    (hp : ∀ i, IsPMF (p i)) (hq : ∀ i, IsCondPMF (q i))
    (hf : ∀ i, 0 < marginalAccept (p i) (q i) V) :
    (⨆ i : ι, gibbsBound L (p i) (q i) V) ≤ cDes L V :=
  thm_1_gibbs_supremum_proof hL V p q hp hq hf

/-- Corollary 1 (exact discrepancy identity): evaluating `-log₂ p₁` on samples
drawn from `q` shifts the Gibbs bound by `(1/L) E_{(s,π) | V}[log₂(q / p₁)]`. -/
theorem cor_1_mismatch_identity {γ α : Type*} [Fintype γ] [Fintype α] {L : ℕ}
    (hL : 0 < L) (p : γ → ℝ) (q p₁ : γ → (Fin L → α) → ℝ) (V : Finset (Fin L → α))
    (hp : IsPMF p) (hq : IsCondPMF q) (hf : 0 < marginalAccept p q V)
    (hpos : ∀ π s, s ∈ V → 0 < p π → 0 < q π s → 0 < p₁ π s) :
    gibbsBoundMismatched L p q p₁ V - gibbsBound L p q V =
      mismatchDiscrepancy L p q p₁ V :=
  cor_1_mismatch_identity_proof hL p q p₁ V hp hq hf hpos

/-- Corollary 1 (arbitrary sign and bound violation): for tempered proposals
`q_T ∝ p₁^(1/T)` on the 20-letter alphabet with `T ≠ 1`, the untempered
discrepancy can be strictly positive (so the mismatched expression exceeds
`c_des`) or strictly negative. -/
theorem cor_1_mismatch_arbitrary_sign :
    (∃ (p₁ : (Fin 1 → Fin 20) → ℝ) (V : Finset (Fin 1 → Fin 20)) (T : ℝ),
      IsPMF p₁ ∧ (∀ s, 0 < p₁ s) ∧ 0 < T ∧ T ≠ 1 ∧
      0 < marginalAccept (fun _ : Unit => (1 : ℝ)) (fun _ => temperedPMF p₁ T) V ∧
      0 < mismatchDiscrepancy 1 (fun _ : Unit => (1 : ℝ)) (fun _ => temperedPMF p₁ T) (fun _ => p₁) V ∧
      cDes 1 V < gibbsBoundMismatched 1 (fun _ : Unit => (1 : ℝ)) (fun _ => temperedPMF p₁ T) (fun _ => p₁) V) ∧
    (∃ (p₁ : (Fin 1 → Fin 20) → ℝ) (V : Finset (Fin 1 → Fin 20)) (T : ℝ),
      IsPMF p₁ ∧ (∀ s, 0 < p₁ s) ∧ 0 < T ∧ T ≠ 1 ∧
      0 < marginalAccept (fun _ : Unit => (1 : ℝ)) (fun _ => temperedPMF p₁ T) V ∧
      mismatchDiscrepancy 1 (fun _ : Unit => (1 : ℝ)) (fun _ => temperedPMF p₁ T) (fun _ => p₁) V < 0) :=
  cor_1_mismatch_arbitrary_sign_proof

/-! ## Section 2.1: Distribution-free finite-sample lower confidence bounds -/

/-- Beta–Binomial CDF identity: for `1 ≤ k ≤ N` and `p ∈ [0, 1]`, the Binomial
upper tail equals the regularized incomplete Beta CDF `I_p(k, N - k + 1)`. -/
theorem beta_binomial_cdf_eq (k N : ℕ) (hk : 1 ≤ k) (hkN : k ≤ N) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binomUpperTail N k p = betaCDF k N p :=
  beta_binomial_cdf_eq_proof k N hk hkN p hp0 hp1

/-- Clopper–Pearson lower confidence limit coverage: the probability that the
true Binomial parameter falls below `clopperPearsonLCB K N δ` is at most `δ`. -/
theorem clopper_pearson_coverage (N : ℕ) (hN : 0 < N) (p δ : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (∑ k : Fin (N + 1),
      if p < clopperPearsonLCB k.1 N δ then
        (Nat.choose N k.1 : ℝ) * p ^ k.1 * (1 - p) ^ (N - k.1)
      else 0) ≤ δ :=
  clopper_pearson_coverage_proof N hN p δ hp0 hp1 hδ0 hδ1

/-- Maurer–Pontil (2009) Empirical-Bernstein inequality on finite i.i.d. spaces
(proved internally from Mathlib): for `k ≥ 2` i.i.d. `[0, M]`-valued variables,
the empirical mean exceeds the population mean by more than the empirical
Bernstein radius with probability at most `δ`. -/
theorem maurer_pontil_empirical_bernstein {Ω : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (hμ : IsPMF μ) (Z : Ω → ℝ) (M δ : ℝ)
    (hM : 0 < M) (hZ : ∀ x, 0 ≤ Z x ∧ Z x ≤ M)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (k : ℕ) (hk : 2 ≤ k) :
    finProb (prodPMF μ k) (fun ω =>
      sampleMean (fun i => Z (ω i)) - finExpect μ Z >
        Real.sqrt (2 * sampleVar (fun i => Z (ω i)) * Real.log (2 / δ) / (k : ℝ)) +
          7 * M * Real.log (2 / δ) / (3 * ((k - 1 : ℕ) : ℝ))) ≤ δ :=
  maurer_pontil_empirical_bernstein_proof μ hμ Z M δ hM hZ hδ0 hδ1 k hk

/-- Theorem 2(2) (One-Sided Hoeffding LCB): unconditional `1 - α` coverage of
`max(0, c_des(X))`, nonempty-basin `1 - α` coverage of `c_des(X)`, and
constructive non-emptiness from any passing sample `K ≥ 1`. -/
theorem thm_2_hoeffding_lcb {γ α : Type*} [Fintype γ] [Fintype α] [DecidableEq α]
    {L N : ℕ} (hL : 0 < L) (hN : 0 < N)
    (p : γ → ℝ) (q : γ → (Fin L → α) → ℝ) (V : Finset (Fin L → α))
    (hp : IsPMF p) (hq : IsCondPMF q)
    (B cl : ℝ) (hB : 0 < B) (hcl0 : 0 < cl) (hcl1 : cl ≤ 1) :
    1 - cl ≤ finProb (prodPMF (jointPMF p q) N)
      (fun ω => ((cLCB_H L q V B cl ω : ℝ) : EReal) ≤ max 0 (cDesEReal L V)) ∧
    (V.Nonempty → 1 - cl ≤ finProb (prodPMF (jointPMF p q) N)
      (fun ω => cLCB_H L q V B cl ω ≤ cDes L V)) ∧
    (∀ ω : Fin N → γ × (Fin L → α), 1 ≤ passCount V ω → V.Nonempty) :=
  thm_2_hoeffding_lcb_proof hL hN p q V hp hq B cl hB hcl0 hcl1

/-- Theorem 2(1) (Empirical-Bernstein / Maurer–Pontil LCB): unconditional
`1 - α` coverage of `max(0, c_des(X))`, nonempty-basin `1 - α` coverage of
`c_des(X)`, and constructive non-emptiness from any passing sample `K ≥ 1`. -/
theorem thm_2_maurer_pontil_lcb {γ α : Type*} [Fintype γ] [Fintype α] [DecidableEq α]
    {L N : ℕ} (hL : 0 < L) (hN : 0 < N)
    (p : γ → ℝ) (q : γ → (Fin L → α) → ℝ) (V : Finset (Fin L → α))
    (hp : IsPMF p) (hq : IsCondPMF q)
    (M cl : ℝ) (hM : 0 < M) (hcl0 : 0 < cl) (hcl1 : cl ≤ 1) :
    1 - cl ≤ finProb (prodPMF (jointPMF p q) N)
      (fun ω => ((cLCB_MP L q V M cl ω : ℝ) : EReal) ≤ max 0 (cDesEReal L V)) ∧
    (V.Nonempty → 1 - cl ≤ finProb (prodPMF (jointPMF p q) N)
      (fun ω => cLCB_MP L q V M cl ω ≤ cDes L V)) ∧
    (∀ ω : Fin N → γ × (Fin L → α), 1 ≤ passCount V ω → V.Nonempty) :=
  thm_2_maurer_pontil_lcb_proof hL hN p q V hp hq M cl hM hcl0 hcl1

/-- Theorem 2 (Bonferroni multi-temperature grid coverage): maximizing either
`c_LCB^{H}` or `c_LCB^{MP}` at level `α / m` over a pre-specified grid of `m`
temperatures preserves family-wise coverage `≥ 1 - α` under any joint sampling
law whose `r`-th marginal is `N` i.i.d. draws at temperature `r`. -/
theorem thm_2_bonferroni_grid {γ α : Type*} [Fintype γ] [Fintype α] [DecidableEq α]
    {L N m : ℕ} (hL : 0 < L) (hN : 0 < N) (hm : 0 < m)
    (p : Fin m → γ → ℝ) (q : Fin m → γ → (Fin L → α) → ℝ) (V : Finset (Fin L → α))
    (hp : ∀ r, IsPMF (p r)) (hq : ∀ r, IsCondPMF (q r))
    (w : (Fin m → Fin N → γ × (Fin L → α)) → ℝ) (hw : IsPMF w)
    (hmarg : ∀ r (ω₀ : Fin N → γ × (Fin L → α)),
      finProb w (fun Ω => Ω r = ω₀) = prodPMF (jointPMF (p r) (q r)) N ω₀)
    (M cl : ℝ) (hM : 0 < M) (hcl0 : 0 < cl) (hcl1 : cl ≤ 1) :
    1 - cl ≤ finProb w (fun Ω => ∀ r : Fin m,
      ((cLCB_H L (q r) V M (cl / (m : ℝ)) (Ω r) : ℝ) : EReal) ≤ max 0 (cDesEReal L V)) ∧
    1 - cl ≤ finProb w (fun Ω => ∀ r : Fin m,
      ((cLCB_MP L (q r) V M (cl / (m : ℝ)) (Ω r) : ℝ) : EReal) ≤ max 0 (cDesEReal L V)) :=
  thm_2_bonferroni_grid_proof hL hN hm p q V hp hq w hw hmarg M cl hM hcl0 hcl1

/-! ## Section 2.1: Exact KL gap and inverse-probability volume identity -/

/-- Theorem 3(a) (unbiased inverse-probability volume identity): when `q(s | π) > 0`
on `V` for all `p`-positive orders `π`, `E_{(s,π)}[1[s ∈ V] / q(s | π)] = |V|`. -/
theorem thm_3_volume_identity {γ α : Type*} [Fintype γ] [Fintype α] [DecidableEq α] {L : ℕ}
    (p : γ → ℝ) (q : γ → (Fin L → α) → ℝ) (V : Finset (Fin L → α))
    (hp : IsPMF p) (hq : IsCondPMF q)
    (hpos : ∀ π, 0 < p π → ∀ s ∈ V, 0 < q π s) :
    (∑ π : γ, p π * ∑ s : Fin L → α, q π s * (if s ∈ V then (q π s)⁻¹ else 0)) =
      (V.card : ℝ) :=
  thm_3_volume_identity_proof p q V hp hq hpos

/-- Theorem 3(b) (exact two-term non-negative KL gap identity):
`c_des(X) - B(X; T)` decomposes into the conditional sequence KL divergence
against `Unif(V)` plus the permutation posterior KL divergence against `p`,
both non-negative. -/
theorem thm_3_kl_gap_identity {γ α : Type*} [Fintype γ] [Fintype α] [DecidableEq α] {L : ℕ}
    (hL : 0 < L) (p : γ → ℝ) (q : γ → (Fin L → α) → ℝ) (V : Finset (Fin L → α))
    (hp : IsPMF p) (hq : IsCondPMF q) (hf : 0 < marginalAccept p q V) :
    cDes L V - gibbsBound L p q V =
      ((∑ π : γ, postPermLaw p q V π * klDiv2Unif V (condSeqLaw q V π)) +
        klDiv2 (postPermLaw p q V) p) / (L : ℝ) ∧
    (∀ π : γ, 0 ≤ postPermLaw p q V π * klDiv2Unif V (condSeqLaw q V π)) ∧
    0 ≤ klDiv2 (postPermLaw p q V) p :=
  thm_3_kl_gap_identity_proof hL p q V hp hq hf

/-- Theorem 3 (population `T → ∞` limit): for full-support order-dependent
step-wise tempered autoregressive proposals and a nonempty basin `V`, as
`T → ∞`, `q_T → Unif(A^L)`, `f_T(X) → |V| / |A|^L`, and `B(X; T) → c_des(X)`. -/
theorem thm_3_high_temp_limit {α : Type*} [Fintype α] [Nonempty α]
    {L : ℕ} (hL : 0 < L) (p : Equiv.Perm (Fin L) → ℝ)
    (step₁ : Equiv.Perm (Fin L) → (t : Fin L) → (Fin t.1 → α) → α → ℝ)
    (V : Finset (Fin L → α)) (hp : IsPMF p) (hV : V.Nonempty)
    (hpos : ∀ π t pref a, 0 < step₁ π t pref a) :
    (∀ π s, Tendsto (fun T : ℝ => temperedAutoregressiveProposal (step₁ π) T π s) atTop
      (nhds (((Fintype.card α : ℝ) ^ L)⁻¹))) ∧
    Tendsto (fun T : ℝ => marginalAccept p (fun π => temperedAutoregressiveProposal (step₁ π) T π) V) atTop
      (nhds ((V.card : ℝ) / (Fintype.card α : ℝ) ^ L)) ∧
    Tendsto (fun T : ℝ => gibbsBound L p (fun π => temperedAutoregressiveProposal (step₁ π) T π) V) atTop
      (nhds (cDes L V)) :=
  thm_3_high_temp_limit_proof hL p step₁ V hp hV hpos

/-! ## Section 2.2: Pairwise-covariance decomposition and Boltzmann entropy scaling -/

/-- Proposition 1(1a) (exact fixed-profile Boltzmann entropy derivative):
`∂_β H_i(β) = -(β / ln 2) Var_{p_i(·; β)}(g) ≤ 0` for `β ≥ 0`, so `H_i` is
non-increasing on `[0, ∞)`. -/
theorem prop_1_boltzmann_entropy_deriv {α : Type*} [Fintype α] [Nonempty α]
    (g : α → ℝ) :
    (∀ β : ℝ, HasDerivAt (boltzmannEntropy g) (-(β / Real.log 2) * boltzmannVar g β) β) ∧
    (∀ β : ℝ, 0 ≤ β → -(β / Real.log 2) * boltzmannVar g β ≤ 0) ∧
    AntitoneOn (boltzmannEntropy g) (Set.Ici 0) :=
  prop_1_boltzmann_entropy_deriv_proof g

/-- Proposition 1(1b) (small-`β` entropy expansion):
`H_i(β) = log₂ |A| - (β² / (2 ln 2)) Var_{Unif(A)}(g) + O(β³)` as `β → 0`. -/
theorem prop_1_small_beta_expansion {α : Type*} [Fintype α] [Nonempty α]
    (g : α → ℝ) :
    (fun β : ℝ =>
      boltzmannEntropy g β - (log2 (Fintype.card α : ℝ) - β ^ 2 / (2 * Real.log 2) * unifVar g))
      =O[nhds (0 : ℝ)] (fun β : ℝ => β ^ 3) :=
  prop_1_small_beta_expansion_proof g

/-- Proposition 1(2) (exact single-mutant shift and domain-averaged variance
quadratic form): for a symmetric zero-diagonal contact matrix `C` and rank-1
plus orthogonal residual kernel `u = η ⊗ η + ũ`, the domain-averaged uniform
single-mutant variance decomposes orthogonally into the rank-1 norm squared
plus the residual neighbor-covariance quadratic form. -/
theorem prop_1_variance_decomposition {α : Type*} [Fintype α] [Nonempty α] {L : ℕ}
    (C : Matrix (Fin L) (Fin L) ℝ) (hC : IsContactMatrix C)
    (u : α → α → ℝ) (d : KernelDecomp α u) (s : Fin L → α) :
    (∀ i a, ddgShift C u s i a = -∑ j : Fin L, C i j * (u a (s j) - u (s i) (s j))) ∧
    (∑ i : Fin L, unifVar (ddgShift C u s i)) / (L : ℝ) =
      (unifVar d.eta / (L : ℝ)) * sqNorm (C.mulVec (fun j => d.eta (s j))) +
        (∑ i : Fin L, ∑ j : Fin L, ∑ k : Fin L,
          C i j * C i k * residualCov d.uTilde (s j) (s k)) / (L : ℝ) :=
  prop_1_variance_decomposition_proof C hC u d s

/-- Proposition 1(2) (decorrelated-neighbor trace reduction and Perron
alignment): under decorrelated-neighbor expectation `E[Σ̃_{s_j, s_k}] = σ² δ_{jk}`
the expected residual sum reduces to `(σ² / L) Tr(C²)`; when `η(s*)` aligns
with a unit eigenvector `v₁` of `C` with eigenvalue `lam1`, the rank-1 term
attains `(‖η(s*)‖₂² / L) Var(η) lam1²` with sitewise rank-1 variance
proportional to `v_{1,i}²`. -/
theorem prop_1_trace_and_perron {α : Type*} [Fintype α] [Nonempty α] {L : ℕ}
    (C : Matrix (Fin L) (Fin L) ℝ) (hC : IsContactMatrix C)
    (u : α → α → ℝ) (d : KernelDecomp α u) (s : Fin L → α) :
    (∀ (μ : (Fin L → α) → ℝ) (σSq : ℝ),
      (∀ j k : Fin L, finExpect μ (fun s' => residualCov d.uTilde (s' j) (s' k)) =
        if j = k then σSq else 0) →
      finExpect μ (fun s' => (∑ i : Fin L, ∑ j : Fin L, ∑ k : Fin L,
        C i j * C i k * residualCov d.uTilde (s' j) (s' k)) / (L : ℝ)) =
        (σSq / (L : ℝ)) * Matrix.trace (C * C)) ∧
    (∀ (v₁ : Fin L → ℝ) (lam1 c : ℝ),
      C.mulVec v₁ = lam1 • v₁ → sqNorm v₁ = 1 → (∀ j, d.eta (s j) = c * v₁ j) →
      (unifVar d.eta / (L : ℝ)) * sqNorm (C.mulVec (fun j => d.eta (s j))) =
        (sqNorm (fun j => d.eta (s j)) / (L : ℝ)) * unifVar d.eta * lam1 ^ 2 ∧
      ∀ i : Fin L, unifVar d.eta * (C.mulVec (fun j => d.eta (s j)) i) ^ 2 =
        sqNorm (fun j => d.eta (s j)) * unifVar d.eta * lam1 ^ 2 * (v₁ i) ^ 2) :=
  prop_1_trace_and_perron_proof C hC u d s

/-! ## Section 4: Regularized contact-matrix log-determinant -/

/-- Section 4 (Methods): the regularized contact-matrix log-determinant equals
`0` on an empty contact graph (`C = 0`). -/
theorem sec_4_logdet_empty {L : ℕ}
    (hC : (0 : Matrix (Fin L) (Fin L) ℝ).IsHermitian) :
    logdetStd (0 : Matrix (Fin L) (Fin L) ℝ) hC = 0 :=
  sec_4_logdet_empty_proof hC

/-- Section 4 (Methods): for any non-empty symmetric zero-diagonal contact
matrix `C` satisfying the threshold condition `1 + 0.08 λ_r(C) ≥ 10⁻⁶`, the
regularized contact-matrix log-determinant is strictly negative. -/
theorem sec_4_logdet_neg {L : ℕ} (hL : 0 < L)
    (C : Matrix (Fin L) (Fin L) ℝ) (hC : C.IsHermitian) (hdiag : ∀ i : Fin L, C i i = 0)
    (hne : C ≠ 0)
    (hthresh : ∀ r : Fin L, (1 / 1000000 : ℝ) ≤ 1 + (8 / 100 : ℝ) * hC.eigenvalues r) :
    logdetStd C hC < 0 :=
  sec_4_logdet_neg_proof hL C hC hdiag hne hthresh

end FoldSpaceDuality
