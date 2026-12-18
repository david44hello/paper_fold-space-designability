/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
import FoldSpaceDuality

/-!
# Solution Module for `FoldSpaceDualityTarget`

Complete proof of `FoldSpaceDualityTarget.fold_space_designability_theorems` from the
`FoldSpaceDuality` library (zero custom axioms, zero open proofs).
-/

@[expose] public section

namespace FoldSpaceDualityTarget

open Filter Topology
open scoped BigOperators

theorem fold_space_designability_theorems :
    let log2 : ℝ → ℝ := fun x => Real.log x / Real.log 2
    let cDes : ∀ {α : Type} (L : ℕ), Finset (Fin L → α) → ℝ := fun L V => log2 (V.card : ℝ) / (L : ℝ)
    let cDesEReal : ∀ {α : Type} (L : ℕ), Finset (Fin L → α) → EReal :=
      fun L V => if V.Nonempty then ((cDes L V : ℝ) : EReal) else ⊥
    let isPMF : ∀ {ι : Type} [Fintype ι], (ι → ℝ) → Prop := fun p => (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1
    let isCondPMF : ∀ {γ σ : Type} [Fintype σ], (γ → σ → ℝ) → Prop := fun q => ∀ π, isPMF (q π)
    let autProposal : ∀ {α : Type} {L : ℕ}, ((t : Fin L) → (Fin t.1 → α) → α → ℝ) →
        Equiv.Perm (Fin L) → (Fin L → α) → ℝ :=
      fun step π s => ∏ t : Fin _, step t (fun j => s (π ⟨j.1, lt_trans j.2 t.2⟩)) (s (π t))
    let condAcc : ∀ {γ σ : Type}, (γ → σ → ℝ) → Finset σ → γ → ℝ := fun q V π => ∑ s ∈ V, q π s
    let margAcc : ∀ {γ σ : Type} [Fintype γ], (γ → ℝ) → (γ → σ → ℝ) → Finset σ → ℝ :=
      fun p q V => ∑ π, p π * condAcc q V π
    let condSeqLaw : ∀ {γ σ : Type} [DecidableEq σ], (γ → σ → ℝ) → Finset σ → γ → σ → ℝ :=
      fun q V π s => if s ∈ V then q π s / condAcc q V π else 0
    let postPermLaw : ∀ {γ σ : Type} [Fintype γ], (γ → ℝ) → (γ → σ → ℝ) → Finset σ → γ → ℝ :=
      fun p q V π => p π * condAcc q V π / margAcc p q V
    let gibbsBound : ∀ {γ α : Type} [Fintype γ] (L : ℕ), (γ → ℝ) → (γ → (Fin L → α) → ℝ) →
        Finset (Fin L → α) → ℝ :=
      fun L p q V => ((∑ π, p π * ∑ s ∈ V, q π s * (-log2 (q π s))) / margAcc p q V + log2 (margAcc p q V)) / (L : ℝ)
    let gibbsMism : ∀ {γ α : Type} [Fintype γ] (L : ℕ), (γ → ℝ) → (γ → (Fin L → α) → ℝ) →
        (γ → (Fin L → α) → ℝ) → Finset (Fin L → α) → ℝ :=
      fun L p q p₁ V => ((∑ π, p π * ∑ s ∈ V, q π s * (-log2 (p₁ π s))) / margAcc p q V + log2 (margAcc p q V)) / (L : ℝ)
    let mismDisc : ∀ {γ α : Type} [Fintype γ] (L : ℕ), (γ → ℝ) → (γ → (Fin L → α) → ℝ) →
        (γ → (Fin L → α) → ℝ) → Finset (Fin L → α) → ℝ :=
      fun L p q p₁ V => ((∑ π, p π * ∑ s ∈ V, q π s * log2 (q π s / p₁ π s)) / margAcc p q V) / (L : ℝ)
    let tempPMF : ∀ {σ : Type} [Fintype σ], (σ → ℝ) → ℝ → σ → ℝ :=
      fun p₁ T s => (p₁ s) ^ (1 / T) / ∑ s', (p₁ s') ^ (1 / T)
    let klDiv2 : ∀ {ι : Type} [Fintype ι], (ι → ℝ) → (ι → ℝ) → ℝ := fun P Q => ∑ x, P x * log2 (P x / Q x)
    let klDiv2Unif : ∀ {σ : Type}, Finset σ → (σ → ℝ) → ℝ := fun V P => ∑ s ∈ V, P s * log2 (P s * (V.card : ℝ))
    let jointPMF : ∀ {γ σ : Type}, (γ → ℝ) → (γ → σ → ℝ) → γ × σ → ℝ := fun p q x => p x.1 * q x.1 x.2
    let prodPMF : ∀ {Ω : Type}, (Ω → ℝ) → ∀ (N : ℕ), (Fin N → Ω) → ℝ := fun μ N ω => ∏ i : Fin N, μ (ω i)
    let finProb : ∀ {ι : Type} [Fintype ι], (ι → ℝ) → (ι → Prop) → ℝ :=
      fun w E => letI := Classical.decPred E; ∑ x, if E x then w x else 0
    let finExpect : ∀ {ι : Type} [Fintype ι], (ι → ℝ) → (ι → ℝ) → ℝ := fun w f => ∑ x, w x * f x
    let passIdx : ∀ {γ σ : Type} [DecidableEq σ] {N : ℕ}, Finset σ → (Fin N → γ × σ) → Finset (Fin N) :=
      fun V ω => Finset.univ.filter (fun i => (ω i).2 ∈ V)
    let truncSurp : ∀ {γ σ : Type}, ℕ → (γ → σ → ℝ) → ℝ → γ × σ → ℝ :=
      fun L q M x => min ((-log2 (q x.1 x.2)) / (L : ℝ)) M
    let passMean : ∀ {γ σ : Type} [DecidableEq σ] {N : ℕ}, Finset σ → (γ × σ → ℝ) → (Fin N → γ × σ) → ℝ :=
      fun V h ω => let S := passIdx V ω; (∑ i ∈ S, h (ω i)) / (S.card : ℝ)
    let passVar : ∀ {γ σ : Type} [DecidableEq σ] {N : ℕ}, Finset σ → (γ × σ → ℝ) → (Fin N → γ × σ) → ℝ :=
      fun V h ω => let S := passIdx V ω; let μ := passMean V h ω; (∑ i ∈ S, (h (ω i) - μ) ^ 2) / ((S.card - 1 : ℕ) : ℝ)
    let binomTail : ℕ → ℕ → ℝ → ℝ :=
      fun N k p => ∑ j ∈ Finset.Icc k N, (Nat.choose N j : ℝ) * p ^ j * (1 - p) ^ (N - j)
    let cpLCB : ℕ → ℕ → ℝ → ℝ :=
      fun k N δ => if k = 0 ∨ N < k then 0 else sSup {p : ℝ | 0 ≤ p ∧ p ≤ 1 ∧ binomTail N k p ≤ δ}
    let cLCB_MP : ∀ {γ σ : Type} [DecidableEq σ] {N : ℕ}, ℕ → (γ → σ → ℝ) → Finset σ → ℝ → ℝ → (Fin N → γ × σ) → ℝ :=
      fun {_ _ _ N} L q V M α ω =>
        let k := (passIdx V ω).card
        if k ≤ 1 then 0 else
          let h := truncSurp L q M; let μ := passMean V h ω; let v := passVar V h ω
          max 0 (μ - Real.sqrt (2 * v * Real.log (4 / α) / (k : ℝ)) - 7 * M * Real.log (4 / α) / (3 * ((k - 1 : ℕ) : ℝ)) +
            log2 (cpLCB k N (α / 2)) / (L : ℝ))
    let cLCB_H : ∀ {γ σ : Type} [DecidableEq σ] {N : ℕ}, ℕ → (γ → σ → ℝ) → Finset σ → ℝ → ℝ → (Fin N → γ × σ) → ℝ :=
      fun {_ _ _ N} L q V B α ω =>
        let k := (passIdx V ω).card
        if k = 0 then 0 else
          let h := truncSurp L q B; let μ := passMean V h ω
          max 0 (μ - B * Real.sqrt (Real.log (2 / α) / (2 * (k : ℝ))) + log2 (cpLCB k N (α / 2)) / (L : ℝ))
    let sampMean : ∀ {k : ℕ}, (Fin k → ℝ) → ℝ := fun {k} Z => (∑ i : Fin k, Z i) / (k : ℝ)
    let sampVar : ∀ {k : ℕ}, (Fin k → ℝ) → ℝ := fun {k} Z => (∑ i : Fin k, (Z i - sampMean Z) ^ 2) / ((k - 1 : ℕ) : ℝ)
    let pwEnergy : ∀ {α : Type} {L : ℕ}, Matrix (Fin L) (Fin L) ℝ → (α → α → ℝ) → (Fin L → α) → ℝ :=
      fun C u s => -(1 / 2 : ℝ) * ∑ i, ∑ j, C i j * u (s i) (s j)
    let ddgShift : ∀ {α : Type} {L : ℕ}, Matrix (Fin L) (Fin L) ℝ → (α → α → ℝ) → (Fin L → α) → Fin L → α → ℝ :=
      fun C u s i a => pwEnergy C u (Function.update s i a) - pwEnergy C u s
    let unifMean : ∀ {α : Type} [Fintype α], (α → ℝ) → ℝ := fun {α} _ f => (∑ a : α, f a) / (Fintype.card α : ℝ)
    let unifCov : ∀ {α : Type} [Fintype α], (α → ℝ) → (α → ℝ) → ℝ :=
      fun f g => unifMean (fun a => (f a - unifMean f) * (g a - unifMean g))
    let unifVar : ∀ {α : Type} [Fintype α], (α → ℝ) → ℝ := fun f => unifCov f f
    let boltzProb : ∀ {α : Type} [Fintype α], (α → ℝ) → ℝ → α → ℝ :=
      fun g β a => Real.exp (β * g a) / ∑ a', Real.exp (β * g a')
    let boltzVar : ∀ {α : Type} [Fintype α], (α → ℝ) → ℝ → ℝ :=
      fun g β => let m := ∑ a, boltzProb g β a * g a; ∑ a, boltzProb g β a * (g a - m) ^ 2
    let boltzEnt : ∀ {α : Type} [Fintype α], (α → ℝ) → ℝ → ℝ :=
      fun g β => -∑ a, boltzProb g β a * log2 (boltzProb g β a)
    let sqNorm : ∀ {L : ℕ}, (Fin L → ℝ) → ℝ := fun v => ∑ i, (v i) ^ 2
    let logdetStd : ∀ {L : ℕ} (C : Matrix (Fin L) (Fin L) ℝ), C.IsHermitian → ℝ :=
      fun {L} _ hC => (∑ r : Fin L, Real.log (max (1 + (8 / 100 : ℝ) * hC.eigenvalues r) (1 / 1000000 : ℝ))) / (L : ℝ)
    -- (1) Section 2.1: Autoregressive factorization, Theorem 1, and Corollary 1
    (((∀ (α : Type) [Fintype α] [DecidableEq α] (L : ℕ) (step : (t : Fin L) → (Fin t.1 → α) → α → ℝ),
        (∀ t pref, isPMF (step t pref)) → ∀ π : Equiv.Perm (Fin L), isPMF (autProposal step π)) ∧
      (∀ (γ α : Type) [Fintype γ] [Fintype α] (L : ℕ) (p : γ → ℝ) (q : γ → (Fin L → α) → ℝ) (V : Finset (Fin L → α)),
        isPMF p → isCondPMF q → 0 < margAcc p q V →
        V.Nonempty ∧ (0 < L → gibbsBound L p q V ≤ cDes L V ∧ 0 ≤ cDes L V ∧ cDes L V ≤ log2 (Fintype.card α : ℝ))) ∧
      (∀ (ι γ α : Type) [Nonempty ι] [Fintype γ] [Fintype α] (L : ℕ), 0 < L →
        ∀ (V : Finset (Fin L → α)) (p : ι → γ → ℝ) (q : ι → γ → (Fin L → α) → ℝ),
        (∀ i, isPMF (p i)) → (∀ i, isCondPMF (q i)) → (∀ i, 0 < margAcc (p i) (q i) V) →
        (⨆ i : ι, gibbsBound L (p i) (q i) V) ≤ cDes L V) ∧
      (∀ (γ α : Type) [Fintype γ] [Fintype α] (L : ℕ), 0 < L →
        ∀ (p : γ → ℝ) (q p₁ : γ → (Fin L → α) → ℝ) (V : Finset (Fin L → α)),
        isPMF p → isCondPMF q → 0 < margAcc p q V →
        (∀ π s, s ∈ V → 0 < p π → 0 < q π s → 0 < p₁ π s) →
        gibbsMism L p q p₁ V - gibbsBound L p q V = mismDisc L p q p₁ V) ∧
      ((∃ (p₁ : (Fin 1 → Fin 20) → ℝ) (V : Finset (Fin 1 → Fin 20)) (T : ℝ),
        isPMF p₁ ∧ (∀ s, 0 < p₁ s) ∧ 0 < T ∧ T ≠ 1 ∧
        0 < margAcc (fun _ : Unit => (1 : ℝ)) (fun _ => tempPMF p₁ T) V ∧
        0 < mismDisc 1 (fun _ : Unit => (1 : ℝ)) (fun _ => tempPMF p₁ T) (fun _ => p₁) V ∧
        cDes 1 V < gibbsMism 1 (fun _ : Unit => (1 : ℝ)) (fun _ => tempPMF p₁ T) (fun _ => p₁) V) ∧
       (∃ (p₁ : (Fin 1 → Fin 20) → ℝ) (V : Finset (Fin 1 → Fin 20)) (T : ℝ),
        isPMF p₁ ∧ (∀ s, 0 < p₁ s) ∧ 0 < T ∧ T ≠ 1 ∧
        0 < margAcc (fun _ : Unit => (1 : ℝ)) (fun _ => tempPMF p₁ T) V ∧
        mismDisc 1 (fun _ : Unit => (1 : ℝ)) (fun _ => tempPMF p₁ T) (fun _ => p₁) V < 0))) ∧
     -- (2) Section 2.1: Beta–Binomial, Clopper–Pearson, Maurer–Pontil, Theorem 2 (Hoeffding, MP, Bonferroni)
     ((∀ (k N : ℕ), 1 ≤ k → k ≤ N → ∀ (p : ℝ), 0 ≤ p → p ≤ 1 →
        binomTail N k p = (∫ t in (0 : ℝ)..p, t ^ (k - 1) * (1 - t) ^ (N - k)) /
          (∫ t in (0 : ℝ)..(1 : ℝ), t ^ (k - 1) * (1 - t) ^ (N - k))) ∧
      (∀ (N : ℕ), 0 < N → ∀ (p δ : ℝ), 0 ≤ p → p ≤ 1 → 0 < δ → δ < 1 →
        (∑ k : Fin (N + 1), if p < cpLCB k.1 N δ then (Nat.choose N k.1 : ℝ) * p ^ k.1 * (1 - p) ^ (N - k.1) else 0) ≤ δ) ∧
      (∀ (Ω : Type) [Fintype Ω] (μ : Ω → ℝ), isPMF μ → ∀ (Z : Ω → ℝ) (M δ : ℝ),
        0 < M → (∀ x, 0 ≤ Z x ∧ Z x ≤ M) → 0 < δ → δ < 1 → ∀ (k : ℕ), 2 ≤ k →
        finProb (prodPMF μ k) (fun ω => sampMean (fun i => Z (ω i)) - finExpect μ Z >
          Real.sqrt (2 * sampVar (fun i => Z (ω i)) * Real.log (2 / δ) / (k : ℝ)) +
            7 * M * Real.log (2 / δ) / (3 * ((k - 1 : ℕ) : ℝ))) ≤ δ) ∧
      (∀ (γ α : Type) [Fintype γ] [Fintype α] [DecidableEq α] (L N : ℕ), 0 < L → 0 < N →
        ∀ (p : γ → ℝ) (q : γ → (Fin L → α) → ℝ) (V : Finset (Fin L → α)),
        isPMF p → isCondPMF q → ∀ (M cl : ℝ), 0 < M → 0 < cl → cl ≤ 1 →
        1 - cl ≤ finProb (prodPMF (jointPMF p q) N) (fun ω => ((cLCB_H L q V M cl ω : ℝ) : EReal) ≤ max 0 (cDesEReal L V)) ∧
        (V.Nonempty → 1 - cl ≤ finProb (prodPMF (jointPMF p q) N) (fun ω => cLCB_H L q V M cl ω ≤ cDes L V)) ∧
        1 - cl ≤ finProb (prodPMF (jointPMF p q) N) (fun ω => ((cLCB_MP L q V M cl ω : ℝ) : EReal) ≤ max 0 (cDesEReal L V)) ∧
        (V.Nonempty → 1 - cl ≤ finProb (prodPMF (jointPMF p q) N) (fun ω => cLCB_MP L q V M cl ω ≤ cDes L V)) ∧
        (∀ ω : Fin N → γ × (Fin L → α), 1 ≤ (passIdx V ω).card → V.Nonempty)) ∧
      (∀ (γ α : Type) [Fintype γ] [Fintype α] [DecidableEq α] (L N m : ℕ), 0 < L → 0 < N → 0 < m →
        ∀ (p : Fin m → γ → ℝ) (q : Fin m → γ → (Fin L → α) → ℝ) (V : Finset (Fin L → α)),
        (∀ r, isPMF (p r)) → (∀ r, isCondPMF (q r)) →
        ∀ (w : (Fin m → Fin N → γ × (Fin L → α)) → ℝ), isPMF w →
        (∀ r (ω₀ : Fin N → γ × (Fin L → α)), finProb w (fun Ω => Ω r = ω₀) = prodPMF (jointPMF (p r) (q r)) N ω₀) →
        ∀ (M cl : ℝ), 0 < M → 0 < cl → cl ≤ 1 →
        1 - cl ≤ finProb w (fun Ω => ∀ r : Fin m, ((cLCB_H L (q r) V M (cl / (m : ℝ)) (Ω r) : ℝ) : EReal) ≤ max 0 (cDesEReal L V)) ∧
        1 - cl ≤ finProb w (fun Ω => ∀ r : Fin m, ((cLCB_MP L (q r) V M (cl / (m : ℝ)) (Ω r) : ℝ) : EReal) ≤ max 0 (cDesEReal L V))))) ∧
    -- (3) Theorem 3 (volume identity, exact KL gap, high-T limit)
    (((∀ (γ α : Type) [Fintype γ] [Fintype α] [DecidableEq α] (L : ℕ) (p : γ → ℝ) (q : γ → (Fin L → α) → ℝ) (V : Finset (Fin L → α)),
        isPMF p → isCondPMF q → (∀ π, 0 < p π → ∀ s ∈ V, 0 < q π s) →
        (∑ π : γ, p π * ∑ s : Fin L → α, q π s * (if s ∈ V then (q π s)⁻¹ else 0)) = (V.card : ℝ)) ∧
      (∀ (γ α : Type) [Fintype γ] [Fintype α] [DecidableEq α] (L : ℕ), 0 < L →
        ∀ (p : γ → ℝ) (q : γ → (Fin L → α) → ℝ) (V : Finset (Fin L → α)),
        isPMF p → isCondPMF q → 0 < margAcc p q V →
        cDes L V - gibbsBound L p q V =
          ((∑ π : γ, postPermLaw p q V π * klDiv2Unif V (condSeqLaw q V π)) + klDiv2 (postPermLaw p q V) p) / (L : ℝ) ∧
        (∀ π : γ, 0 ≤ postPermLaw p q V π * klDiv2Unif V (condSeqLaw q V π)) ∧
        0 ≤ klDiv2 (postPermLaw p q V) p) ∧
      (∀ (α : Type) [Fintype α] [Nonempty α] (L : ℕ), 0 < L →
        ∀ (p : Equiv.Perm (Fin L) → ℝ) (step₁ : Equiv.Perm (Fin L) → (t : Fin L) → (Fin t.1 → α) → α → ℝ)
          (V : Finset (Fin L → α)), isPMF p → V.Nonempty → (∀ π t pref a, 0 < step₁ π t pref a) →
        (∀ π s, Tendsto (fun T : ℝ => autProposal (fun t pref => tempPMF (step₁ π t pref) T) π s) atTop
          (nhds (((Fintype.card α : ℝ) ^ L)⁻¹))) ∧
        Tendsto (fun T : ℝ => margAcc p (fun π => autProposal (fun t pref => tempPMF (step₁ π t pref) T) π) V) atTop
          (nhds ((V.card : ℝ) / (Fintype.card α : ℝ) ^ L)) ∧
        Tendsto (fun T : ℝ => gibbsBound L p (fun π => autProposal (fun t pref => tempPMF (step₁ π t pref) T) π) V) atTop
          (nhds (cDes L V)))) ∧
     -- (4) Proposition 1 (Boltzmann entropy, small-β expansion, pairwise variance decomposition, trace & Perron) and Section 4 log-det
     ((∀ (α : Type) [Fintype α] [Nonempty α] (g : α → ℝ),
        (∀ β : ℝ, HasDerivAt (boltzEnt g) (-(β / Real.log 2) * boltzVar g β) β) ∧
        (∀ β : ℝ, 0 ≤ β → -(β / Real.log 2) * boltzVar g β ≤ 0) ∧
        AntitoneOn (boltzEnt g) (Set.Ici 0) ∧
        (fun β : ℝ => boltzEnt g β - (log2 (Fintype.card α : ℝ) - β ^ 2 / (2 * Real.log 2) * unifVar g))
          =O[nhds (0 : ℝ)] (fun β : ℝ => β ^ 3)) ∧
      (∀ (α : Type) [Fintype α] [Nonempty α] (L : ℕ) (C : Matrix (Fin L) (Fin L) ℝ),
        C.IsSymm → (∀ i, C i i = 0) →
        ∀ (u : α → α → ℝ) (eta : α → ℝ) (uTilde : α → α → ℝ),
        (∀ a b, u a b = eta a * eta b + uTilde a b) → (∀ a b, uTilde a b = uTilde b a) →
        unifMean eta = 0 → (∀ b, unifMean (fun a => eta a * uTilde a b) = 0) →
        ∀ (s : Fin L → α),
        (∀ i a, ddgShift C u s i a = -∑ j : Fin L, C i j * (u a (s j) - u (s i) (s j))) ∧
        (∑ i : Fin L, unifVar (ddgShift C u s i)) / (L : ℝ) =
          (unifVar eta / (L : ℝ)) * sqNorm (C.mulVec (fun j => eta (s j))) +
            (∑ i : Fin L, ∑ j : Fin L, ∑ k : Fin L, C i j * C i k * unifCov (fun a => uTilde a (s j)) (fun a => uTilde a (s k))) / (L : ℝ) ∧
        (∀ (μ : (Fin L → α) → ℝ) (σSq : ℝ),
          (∀ j k : Fin L, finExpect μ (fun s' => unifCov (fun a => uTilde a (s' j)) (fun a => uTilde a (s' k))) = if j = k then σSq else 0) →
          finExpect μ (fun s' => (∑ i : Fin L, ∑ j : Fin L, ∑ k : Fin L,
            C i j * C i k * unifCov (fun a => uTilde a (s' j)) (fun a => uTilde a (s' k))) / (L : ℝ)) =
            (σSq / (L : ℝ)) * Matrix.trace (C * C)) ∧
        (∀ (v₁ : Fin L → ℝ) (lam1 c : ℝ), C.mulVec v₁ = lam1 • v₁ → sqNorm v₁ = 1 → (∀ j, eta (s j) = c * v₁ j) →
          (unifVar eta / (L : ℝ)) * sqNorm (C.mulVec (fun j => eta (s j))) =
            (sqNorm (fun j => eta (s j)) / (L : ℝ)) * unifVar eta * lam1 ^ 2 ∧
          ∀ i : Fin L, unifVar eta * (C.mulVec (fun j => eta (s j)) i) ^ 2 =
            sqNorm (fun j => eta (s j)) * unifVar eta * lam1 ^ 2 * (v₁ i) ^ 2)) ∧
      (∀ (L : ℕ) (h0 : (0 : Matrix (Fin L) (Fin L) ℝ).IsHermitian), logdetStd (0 : Matrix (Fin L) (Fin L) ℝ) h0 = 0) ∧
      (∀ (L : ℕ), 0 < L → ∀ (C : Matrix (Fin L) (Fin L) ℝ) (hC : C.IsHermitian),
        (∀ i : Fin L, C i i = 0) → C ≠ 0 →
        (∀ r : Fin L, (1 / 1000000 : ℝ) ≤ 1 + (8 / 100 : ℝ) * hC.eigenvalues r) →
        logdetStd C hC < 0))) := by
  intro log2 cDes cDesEReal isPMF isCondPMF autProposal condAcc margAcc condSeqLaw postPermLaw
    gibbsBound gibbsMism mismDisc tempPMF klDiv2 klDiv2Unif jointPMF prodPMF finProb finExpect
    passIdx truncSurp passMean passVar binomTail cpLCB cLCB_MP cLCB_H sampMean sampVar
    pwEnergy ddgShift unifMean unifCov unifVar boltzProb boltzVar boltzEnt sqNorm logdetStd
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩, ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩⟩
  · intro α _ _ L step hstep π
    exact FoldSpaceDuality.autoregressive_proposal_isPMF step hstep π
  · intro γ α _ _ L p q V hp hq hf
    exact ⟨FoldSpaceDuality.thm_1_nonempty p q V hp hq hf,
      fun hL => FoldSpaceDuality.thm_1_gibbs_lower_bound hL p q V hp hq hf⟩
  · intro ι γ α _ _ _ L hL V p q hp hq hf
    exact FoldSpaceDuality.thm_1_gibbs_supremum hL V p q hp hq hf
  · intro γ α _ _ L hL p q p₁ V hp hq hf hpos
    exact FoldSpaceDuality.cor_1_mismatch_identity hL p q p₁ V hp hq hf hpos
  · exact FoldSpaceDuality.cor_1_mismatch_arbitrary_sign
  · intro k N hk hkN p hp0 hp1
    exact FoldSpaceDuality.beta_binomial_cdf_eq k N hk hkN p hp0 hp1
  · intro N hN p δ hp0 hp1 hδ0 hδ1
    exact FoldSpaceDuality.clopper_pearson_coverage N hN p δ hp0 hp1 hδ0 hδ1
  · intro Ω _ μ hμ Z M δ hM hZ hδ0 hδ1 k hk
    exact FoldSpaceDuality.maurer_pontil_empirical_bernstein μ hμ Z M δ hM hZ hδ0 hδ1 k hk
  · intro γ α _ _ _ L N hL hN p q V hp hq M cl hM hcl0 hcl1
    have hH := FoldSpaceDuality.thm_2_hoeffding_lcb hL hN p q V hp hq M cl hM hcl0 hcl1
    have hMP := FoldSpaceDuality.thm_2_maurer_pontil_lcb hL hN p q V hp hq M cl hM hcl0 hcl1
    exact ⟨hH.1, hH.2.1, hMP.1, hMP.2.1, hH.2.2⟩
  · intro γ α _ _ _ L N m hL hN hm p q V hp hq w hw hmarg M cl hM hcl0 hcl1
    exact FoldSpaceDuality.thm_2_bonferroni_grid hL hN hm p q V hp hq w hw hmarg M cl hM hcl0 hcl1
  · intro γ α _ _ _ L p q V hp hq hpos
    exact FoldSpaceDuality.thm_3_volume_identity p q V hp hq hpos
  · intro γ α _ _ _ L hL p q V hp hq hf
    exact FoldSpaceDuality.thm_3_kl_gap_identity hL p q V hp hq hf
  · intro α _ _ L hL p step₁ V hp hV hpos
    exact FoldSpaceDuality.thm_3_high_temp_limit hL p step₁ V hp hV hpos
  · intro α _ _ g
    have h1 := FoldSpaceDuality.prop_1_boltzmann_entropy_deriv g
    exact ⟨h1.1, h1.2.1, h1.2.2, FoldSpaceDuality.prop_1_small_beta_expansion g⟩
  · intro α _ _ L C hCsym hCdiag u eta uTilde hdecomp hsymm hcent horth s
    have h1 := FoldSpaceDuality.prop_1_variance_decomposition C ⟨hCsym, hCdiag⟩ u ⟨eta, uTilde, hdecomp, hsymm, hcent, horth⟩ s
    have h2 := FoldSpaceDuality.prop_1_trace_and_perron C ⟨hCsym, hCdiag⟩ u ⟨eta, uTilde, hdecomp, hsymm, hcent, horth⟩ s
    exact ⟨h1.1, h1.2, h2.1, h2.2⟩
  · intro L h0
    exact FoldSpaceDuality.sec_4_logdet_empty h0
  · intro L hL C hC hdiag hne hthresh
    exact FoldSpaceDuality.sec_4_logdet_neg hL C hC hdiag hne hthresh

end FoldSpaceDualityTarget
