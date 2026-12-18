-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Sequence capacity, random-order proposals, and KL divergence

Core definitions for predictor-defined foldable sequence basins, per-residue
sequence capacity, normalized random-order autoregressive proposals, Gibbs
capacity lower bounds, tempered proposals, and base-2 Kullback–Leibler
divergences.
-/

@[expose] public section

namespace FoldSpaceDuality

open scoped BigOperators

/-- Base-2 logarithm `log₂ x = ln x / ln 2` (with `log₂ 0 = 0`). -/
noncomputable def log2 (x : ℝ) : ℝ :=
  Real.log x / Real.log 2

/-- Predictor-defined foldable sequence basin
`V_{τ,c}(X) = {s ∈ A^L : TM(X̂(s), X) ≥ τ ∧ pLDDT(s) ≥ c}`. -/
noncomputable def foldableBasin {α : Type*} [Fintype α] [DecidableEq α] {L : ℕ}
    (tmScore plddt : (Fin L → α) → ℝ) (τ c : ℝ) : Finset (Fin L → α) :=
  letI := Classical.decPred (fun s : Fin L → α => τ ≤ tmScore s ∧ c ≤ plddt s)
  Finset.univ.filter (fun s => τ ≤ tmScore s ∧ c ≤ plddt s)

/-- Per-residue sequence capacity `(1 / L) log₂ |V|` in bits per residue. -/
noncomputable def cDes {α : Type*} (L : ℕ) (V : Finset (Fin L → α)) : ℝ :=
  log2 (V.card : ℝ) / (L : ℝ)

/-- Extended-real per-residue sequence capacity equal to `(1 / L) log₂ |V|` when
`|V| ≥ 1` and `-∞` (`⊥`) when `V = ∅`. -/
noncomputable def cDesEReal {α : Type*} (L : ℕ) (V : Finset (Fin L → α)) : EReal :=
  if V.Nonempty then ((cDes L V : ℝ) : EReal) else ⊥

/-- A normalized discrete probability mass function on a finite type `ι`. -/
def IsPMF {ι : Type*} [Fintype ι] (p : ι → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x : ι, p x = 1

/-- A family of conditional discrete PMFs `q(· | π)` on a finite type `σ`. -/
def IsCondPMF {γ σ : Type*} [Fintype σ] (q : γ → σ → ℝ) : Prop :=
  ∀ π, IsPMF (q π)

/-- Autoregressive factorized proposal `∏_{t=1}^L step_t(s_{π_{<t}})(s_{π_t})`
along a decoding permutation `π`. -/
def autoregressiveProposal {α : Type*} {L : ℕ}
    (step : (t : Fin L) → (Fin t.1 → α) → α → ℝ) (π : Equiv.Perm (Fin L))
    (s : Fin L → α) : ℝ :=
  ∏ t : Fin L, step t (fun j => s (π ⟨j.1, lt_trans j.2 t.2⟩)) (s (π t))

/-- Conditional acceptance rate `f_T(π) = ∑_{s ∈ V} q(s | π)`. -/
def condAccept {γ σ : Type*} (q : γ → σ → ℝ) (V : Finset σ) (π : γ) : ℝ :=
  ∑ s ∈ V, q π s

/-- Marginal acceptance rate `f_T(X) = ∑_π p(π) f_T(π)`. -/
def marginalAccept {γ σ : Type*} [Fintype γ]
    (p : γ → ℝ) (q : γ → σ → ℝ) (V : Finset σ) : ℝ :=
  ∑ π : γ, p π * condAccept q V π

/-- Conditional sequence law `q_{T,V}(s | π) = q(s | π) · 1[s ∈ V] / f_T(π)`. -/
noncomputable def condSeqLaw {γ σ : Type*} [DecidableEq σ]
    (q : γ → σ → ℝ) (V : Finset σ) (π : γ) (s : σ) : ℝ :=
  if s ∈ V then q π s / condAccept q V π else 0

/-- Bayes posterior over decoding orders `p(π | S ∈ V) = p(π) f_T(π) / f_T(X)`. -/
noncomputable def postPermLaw {γ σ : Type*} [Fintype γ]
    (p : γ → ℝ) (q : γ → σ → ℝ) (V : Finset σ) (π : γ) : ℝ :=
  p π * condAccept q V π / marginalAccept p q V

/-- Conditional expected surprisal `E_{(s,π) | S ∈ V}[-log₂ q(s | π)]`. -/
noncomputable def condExpectedSurprisal {γ σ : Type*} [Fintype γ]
    (p : γ → ℝ) (q : γ → σ → ℝ) (V : Finset σ) : ℝ :=
  (∑ π : γ, p π * ∑ s ∈ V, q π s * (-log2 (q π s))) / marginalAccept p q V

/-- Exact random-order Gibbs capacity lower bound `B(X; T)` in bits per residue. -/
noncomputable def gibbsBound {γ α : Type*} [Fintype γ]
    (L : ℕ) (p : γ → ℝ) (q : γ → (Fin L → α) → ℝ) (V : Finset (Fin L → α)) : ℝ :=
  (condExpectedSurprisal p q V + log2 (marginalAccept p q V)) / (L : ℝ)

/-- Mismatched Gibbs evaluation using `-log₂ p₁(s | π)` on samples drawn from `q`. -/
noncomputable def gibbsBoundMismatched {γ α : Type*} [Fintype γ]
    (L : ℕ) (p : γ → ℝ) (q p₁ : γ → (Fin L → α) → ℝ) (V : Finset (Fin L → α)) : ℝ :=
  ((∑ π : γ, p π * ∑ s ∈ V, q π s * (-log2 (p₁ π s))) / marginalAccept p q V +
    log2 (marginalAccept p q V)) / (L : ℝ)

/-- Expected per-residue log-ratio discrepancy
`(1 / L) E_{(s,π) | S ∈ V}[log₂ (q(s | π) / p₁(s | π))]`. -/
noncomputable def mismatchDiscrepancy {γ α : Type*} [Fintype γ]
    (L : ℕ) (p : γ → ℝ) (q p₁ : γ → (Fin L → α) → ℝ) (V : Finset (Fin L → α)) : ℝ :=
  ((∑ π : γ, p π * ∑ s ∈ V, q π s * log2 (q π s / p₁ π s)) / marginalAccept p q V) / (L : ℝ)

/-- Temperature-scaled distribution `q_T(x) = p₁(x)^(1/T) / ∑_y p₁(y)^(1/T)`. -/
noncomputable def temperedPMF {σ : Type*} [Fintype σ] (p₁ : σ → ℝ) (T : ℝ) (s : σ) : ℝ :=
  (p₁ s) ^ (1 / T) / ∑ s' : σ, (p₁ s') ^ (1 / T)

/-- Step-wise tempered autoregressive proposal
`q_T(s | π) = ∏_{t=1}^L temperedPMF (step₁ t s_{π_{<t}}) T (s_{π_t})`. -/
noncomputable def temperedAutoregressiveProposal {α : Type*} [Fintype α] {L : ℕ}
    (step₁ : (t : Fin L) → (Fin t.1 → α) → α → ℝ) (T : ℝ)
    (π : Equiv.Perm (Fin L)) (s : Fin L → α) : ℝ :=
  autoregressiveProposal (fun t pref => temperedPMF (step₁ t pref) T) π s

/-- Base-2 Kullback–Leibler divergence `D_KL(P ‖ Q) = ∑_x P(x) log₂(P(x) / Q(x))`. -/
noncomputable def klDiv2 {ι : Type*} [Fintype ι] (P Q : ι → ℝ) : ℝ :=
  ∑ x : ι, P x * log2 (P x / Q x)

/-- Base-2 Kullback–Leibler divergence against the uniform distribution on `V`. -/
noncomputable def klDiv2Unif {σ : Type*} (V : Finset σ) (P : σ → ℝ) : ℝ :=
  ∑ s ∈ V, P s * log2 (P s * (V.card : ℝ))

end FoldSpaceDuality
