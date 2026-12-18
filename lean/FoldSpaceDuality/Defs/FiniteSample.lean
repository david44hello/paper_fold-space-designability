-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FoldSpaceDuality.Defs.Capacity
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Finite-sample probability, Clopper–Pearson, and per-domain LCBs

Core definitions for i.i.d. finite-sample draws, pass indicators, truncated
surprisals, Binomial upper-tail / Beta CDF correspondence, Clopper–Pearson
lower confidence limits, and the Maurer–Pontil Empirical-Bernstein and
one-sided Hoeffding per-domain capacity lower confidence bounds.
-/

@[expose] public section

namespace FoldSpaceDuality

open scoped BigOperators

/-- Joint single-draw PMF `p(π) q(s | π)` on `γ × σ`. -/
def jointPMF {γ σ : Type*} (p : γ → ℝ) (q : γ → σ → ℝ) (x : γ × σ) : ℝ :=
  p x.1 * q x.1 x.2

/-- Product PMF of `N` i.i.d. draws from `μ` on a finite sample space `Ω`. -/
def prodPMF {Ω : Type*} (μ : Ω → ℝ) (N : ℕ) (ω : Fin N → Ω) : ℝ :=
  ∏ i : Fin N, μ (ω i)

/-- Finite-space event probability `Pr_w[E] = ∑_x 1[E x] w(x)`. -/
noncomputable def finProb {ι : Type*} [Fintype ι] (w : ι → ℝ) (E : ι → Prop) : ℝ :=
  letI := Classical.decPred E
  ∑ x : ι, if E x then w x else 0

/-- Finite-space expectation `E_w[f] = ∑_x w(x) f(x)`. -/
def finExpect {ι : Type*} [Fintype ι] (w : ι → ℝ) (f : ι → ℝ) : ℝ :=
  ∑ x : ι, w x * f x

/-- Indices of passing samples `{i : s_i ∈ V}` in an `N`-draw sample `ω`. -/
def passIndices {γ σ : Type*} [DecidableEq σ] (V : Finset σ) {N : ℕ}
    (ω : Fin N → γ × σ) : Finset (Fin N) :=
  Finset.univ.filter (fun i => (ω i).2 ∈ V)

/-- Number of passing samples `K = ∑_{i=1}^N 1[s_i ∈ V]`. -/
def passCount {γ σ : Type*} [DecidableEq σ] (V : Finset σ) {N : ℕ}
    (ω : Fin N → γ × σ) : ℕ :=
  (passIndices V ω).card

/-- Truncated per-residue surprisal `h̃^{(M)}(π, s) = min(-(1/L) log₂ q(s | π), M)`. -/
noncomputable def truncSurprisal {γ σ : Type*}
    (L : ℕ) (q : γ → σ → ℝ) (M : ℝ) (x : γ × σ) : ℝ :=
  min ((-log2 (q x.1 x.2)) / (L : ℝ)) M

/-- Sample mean `μ̂_k` of `h` over passing draws in `ω`. -/
noncomputable def passingMean {γ σ : Type*} [DecidableEq σ]
    (V : Finset σ) (h : γ × σ → ℝ) {N : ℕ} (ω : Fin N → γ × σ) : ℝ :=
  let S := passIndices V ω
  (∑ i ∈ S, h (ω i)) / (S.card : ℝ)

/-- Unbiased sample variance `v̂_k` of `h` over passing draws in `ω`. -/
noncomputable def passingVar {γ σ : Type*} [DecidableEq σ]
    (V : Finset σ) (h : γ × σ → ℝ) {N : ℕ} (ω : Fin N → γ × σ) : ℝ :=
  let S := passIndices V ω
  let μ := passingMean V h ω
  (∑ i ∈ S, (h (ω i) - μ) ^ 2) / ((S.card - 1 : ℕ) : ℝ)

/-- Binomial upper-tail probability `∑_{j=k}^N C(N, j) p^j (1-p)^{N-j}`,
identically equal to the regularized incomplete Beta CDF `I_p(k, N - k + 1)`
for `1 ≤ k ≤ N`. -/
def binomUpperTail (N k : ℕ) (p : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc k N, (Nat.choose N j : ℝ) * p ^ j * (1 - p) ^ (N - j)

/-- Regularized incomplete Beta CDF `I_p(k, N - k + 1)` for `1 ≤ k ≤ N`. -/
noncomputable def betaCDF (k N : ℕ) (p : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..p, t ^ (k - 1) * (1 - t) ^ (N - k)) /
    (∫ t in (0 : ℝ)..(1 : ℝ), t ^ (k - 1) * (1 - t) ^ (N - k))

/-- Clopper–Pearson lower confidence limit `f_T^{LCB}(k, N; δ) = Beta⁻¹(δ; k, N - k + 1)`
for `1 ≤ k ≤ N`, with `0` for `k = 0`. -/
noncomputable def clopperPearsonLCB (k N : ℕ) (δ : ℝ) : ℝ :=
  if k = 0 ∨ N < k then 0
  else sSup {p : ℝ | 0 ≤ p ∧ p ≤ 1 ∧ binomUpperTail N k p ≤ δ}

/-- Empirical-Bernstein (Maurer–Pontil) per-domain capacity LCB `c_LCB^{MP}(X)`. -/
noncomputable def cLCB_MP {γ σ : Type*} [DecidableEq σ]
    (L : ℕ) (q : γ → σ → ℝ) (V : Finset σ) (M α : ℝ) {N : ℕ}
    (ω : Fin N → γ × σ) : ℝ :=
  let k := passCount V ω
  if k ≤ 1 then 0
  else
    let h := truncSurprisal L q M
    let μ := passingMean V h ω
    let v := passingVar V h ω
    max 0 (μ - Real.sqrt (2 * v * Real.log (4 / α) / (k : ℝ))
             - 7 * M * Real.log (4 / α) / (3 * ((k - 1 : ℕ) : ℝ))
             + log2 (clopperPearsonLCB k N (α / 2)) / (L : ℝ))

/-- One-sided Hoeffding per-domain capacity LCB `c_LCB^{H}(X)`. -/
noncomputable def cLCB_H {γ σ : Type*} [DecidableEq σ]
    (L : ℕ) (q : γ → σ → ℝ) (V : Finset σ) (B α : ℝ) {N : ℕ}
    (ω : Fin N → γ × σ) : ℝ :=
  let k := passCount V ω
  if k = 0 then 0
  else
    let h := truncSurprisal L q B
    let μ := passingMean V h ω
    max 0 (μ - B * Real.sqrt (Real.log (2 / α) / (2 * (k : ℝ)))
             + log2 (clopperPearsonLCB k N (α / 2)) / (L : ℝ))

/-- Empirical mean of `Z : Fin k → ℝ`. -/
noncomputable def sampleMean {k : ℕ} (Z : Fin k → ℝ) : ℝ :=
  (∑ i : Fin k, Z i) / (k : ℝ)

/-- Unbiased empirical variance `(1 / (k - 1)) ∑_i (Z_i - Z̄)^2`. -/
noncomputable def sampleVar {k : ℕ} (Z : Fin k → ℝ) : ℝ :=
  (∑ i : Fin k, (Z i - sampleMean Z) ^ 2) / ((k - 1 : ℕ) : ℝ)

end FoldSpaceDuality
