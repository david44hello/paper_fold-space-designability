-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FoldSpaceDuality.Defs.Capacity
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

open Filter Finset
open scoped Topology

namespace FoldSpaceDuality

/-- A point of zero mass contributes nothing, including at a common zero. -/
private lemma tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : 0 < x → 0 < y) : x - y ≤ x * Real.log (x / y) := by
  rcases hx.eq_or_lt with h | h
  · simp [← h, hy]
  have hlog := Real.one_sub_inv_le_log_of_pos (div_pos h (hs h))
  calc
    x - y = x * (1 - (x / y)⁻¹) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hlog hx

/-- Gibbs' inequality in bits on a finite set, with only support inclusion. -/
theorem divergence_nonneg {α : Type*} (v : Finset α) (x y : α → ℝ)
    (hx : ∀ i ∈ v, 0 ≤ x i) (hy : ∀ i ∈ v, 0 ≤ y i)
    (hs : ∀ i ∈ v, 0 < x i → 0 < y i)
    (sx : ∑ i ∈ v, x i = 1) (sy : ∑ i ∈ v, y i = 1) :
    0 ≤ ∑ i ∈ v, x i * (Real.log (x i / y i) / Real.log 2) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp_rw [← mul_div_assoc, ← Finset.sum_div]
  apply div_nonneg _ hl.le
  have h := sum_le_sum (s := v) fun i hi => tangent (hx i hi) (hy i hi) (hs i hi)
  rwa [sum_sub_distrib, sx, sy, sub_self] at h

variable {α : Type*}

/-- Splitting a joint log likelihood on an order of positive posterior mass. -/
private lemma splitLog {p f t n x : ℝ} (hp : 0 < p) (hf : 0 < f) (ht : 0 < t)
    (hn : 0 < n) (hx : 0 ≤ x) :
    p * x / t * (Real.log n / Real.log 2 + Real.log x / Real.log 2 -
      Real.log t / Real.log 2) =
    p * f / t * (x / f * (Real.log (x / f / (1 / n)) / Real.log 2)) +
      p * x / t * (Real.log (p * f / t / p) / Real.log 2) := by
  rcases hx.eq_or_lt with he | h
  · simp [← he]
  rw [Real.log_div (div_pos h hf).ne' (one_div_pos.mpr hn).ne',
    Real.log_div h.ne' hf.ne', one_div, Real.log_inv,
    Real.log_div (div_pos (mul_pos hp hf) ht).ne' hp.ne',
    Real.log_div (mul_pos hp hf).ne' ht.ne', Real.log_mul hp.ne' hf.ne']
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  field_simp
  ring

/-- Conditional and marginal contributions from one row, valid even if it has no mass. -/
private theorem splitRow (v : Finset α) (q : α → ℝ) (p f t n : ℝ)
    (hp : 0 ≤ p) (hq : ∀ i ∈ v, 0 ≤ q i) (hf : ∑ i ∈ v, q i = f)
    (ht : 0 < t) (hn : 0 < n) :
    (∑ i ∈ v, p * q i / t * (Real.log n / Real.log 2 + Real.log (q i) / Real.log 2 -
      Real.log t / Real.log 2)) =
    p * f / t * (∑ i ∈ v, q i / f * (Real.log (q i / f / (1 / n)) / Real.log 2)) +
      p * f / t * (Real.log (p * f / t / p) / Real.log 2) := by
  rcases hp.eq_or_lt with hp0 | hp'
  · simp [← hp0]
  have hf0 : 0 ≤ f := hf ▸ sum_nonneg hq
  rcases hf0.eq_or_lt with he | hf'
  · have hz : ∀ i ∈ v, q i = 0 := (sum_eq_zero_iff_of_nonneg hq).mp (hf.trans he.symm)
    rw [← he, sum_eq_zero]
    · simp
    · intro i hi
      simp [hz i hi]
  rw [sum_congr rfl (fun i hi => splitLog hp' hf' ht hn (hq i hi)), sum_add_distrib,
    ← mul_sum, ← sum_mul, ← Finset.sum_div, ← mul_sum, hf]

/-- Adding over all orders yields the two nonnegative terms of the gap. -/
theorem finiteGap {ι : Type*} [Fintype ι] (v : Finset α) (p : ι → ℝ)
    (q : ι → α → ℝ) (f : ι → ℝ) (t : ℝ)
    (hp : ∀ j, 0 ≤ p j) (sp : ∑ j, p j = 1) (hq : ∀ j, ∀ i ∈ v, 0 ≤ q j i)
    (hf : ∀ j, ∑ i ∈ v, q j i = f j)
    (st : ∑ j, p j * f j = t) (ht : 0 < t) :
    let w := fun j => p j * f j / t
    let d := fun j => w j * (∑ i ∈ v, q j i / f j *
      (Real.log (q j i / f j / (1 / (v.card : ℝ))) / Real.log 2))
    let e := ∑ j, w j * (Real.log (w j / p j) / Real.log 2)
    v.Nonempty ∧ (∀ j, 0 ≤ d j) ∧ 0 ≤ e ∧
    Real.log v.card / Real.log 2 -
      ((∑ j, ∑ i ∈ v, p j * q j i / t * (-(Real.log (q j i) / Real.log 2))) +
         Real.log t / Real.log 2) = (∑ j, d j) + e := by
  intro w d e
  have hv : v.Nonempty := by
    by_contra h
    have hz : ∀ j, f j = 0 := fun j => by rw [← hf j, not_nonempty_iff_eq_empty.mp h, sum_empty]
    simp [hz] at st
    exact ht.ne st
  have hn : 0 < (v.card : ℝ) := by exact_mod_cast card_pos.mpr hv
  have hf0 (j : ι) : 0 ≤ f j := (hf j) ▸ sum_nonneg (hq j)
  have hw (j : ι) : 0 ≤ w j := div_nonneg (mul_nonneg (hp j) (hf0 j)) ht.le
  have sw : ∑ j, w j = 1 := by
    dsimp [w]
    rw [← Finset.sum_div, st, div_self ht.ne']
  refine ⟨hv, ?_, ?_, ?_⟩
  · intro j
    dsimp [d]
    rcases (hf0 j).eq_or_lt with hj | hj
    · simp [w, ← hj]
    apply mul_nonneg (hw j)
    apply divergence_nonneg v (fun i => q j i / f j) (fun _ => 1 / (v.card : ℝ))
    · exact fun i hi => div_nonneg (hq j i hi) hj.le
    · exact fun _ _ => (one_div_pos.mpr hn).le
    · exact fun _ _ _ => one_div_pos.mpr hn
    · rw [← Finset.sum_div, hf, div_self hj.ne']
    · rw [sum_const, nsmul_eq_mul, mul_one_div, div_self hn.ne']
  · apply divergence_nonneg univ w p (fun j _ => hw j) (fun j _ => hp j) _ sw sp
    intro j _ hj
    rcases (hp j).eq_or_lt with h | h
    · simp [w, ← h] at hj
    exact h
  · have hsplit := sum_congr (s₁ := univ) rfl fun j _ =>
      splitRow v (q j) (p j) (f j) t v.card (hp j) (hq j) (hf j) ht hn
    rw [sum_add_distrib] at hsplit
    dsimp [d, e, w]
    rw [← hsplit]
    have sj : ∑ j, ∑ i ∈ v, p j * q j i / t = 1 := by
      simp_rw [← Finset.sum_div, ← mul_sum, hf]
      rw [st, div_self ht.ne']
    simp_rw [mul_sub, mul_add, mul_neg, sum_sub_distrib, sum_add_distrib,
      sum_neg_distrib]
    rw [show (∑ j, ∑ i ∈ v, p j * q j i / t * (Real.log v.card / Real.log 2)) =
      Real.log v.card / Real.log 2 by simp_rw [← sum_mul, sj, one_mul],
      show (∑ j, ∑ i ∈ v, p j * q j i / t * (Real.log t / Real.log 2)) =
      Real.log t / Real.log 2 by simp_rw [← sum_mul, sj, one_mul]]
    ring

end FoldSpaceDuality

namespace FoldSpaceDuality
open Finset

private theorem weighted_log {J σ : Type*} [Fintype J]
    (p : J → ℝ) (q : J → σ → ℝ) (V : Finset σ) :
    (∑ j, ∑ i ∈ V, p j * q j i / marginalAccept p q V * (-log2 (q j i))) =
      condExpectedSurprisal p q V := by
  unfold condExpectedSurprisal
  simp_rw [mul_sum, Finset.sum_div, div_mul_eq_mul_div, mul_assoc]

private theorem cond_kl {J σ : Type*} [DecidableEq σ]
    (q : J → σ → ℝ) (V : Finset σ) (j : J) :
    klDiv2Unif V (condSeqLaw q V j) =
      ∑ i ∈ V, q j i / condAccept q V j *
        log2 (q j i / condAccept q V j / (1 / (V.card : ℝ))) := by
  apply sum_congr rfl
  intro i hi
  simp [condSeqLaw, hi]

theorem thm_3_kl_gap_identity_proof {J α : Type*} [Fintype J] [Fintype α] [DecidableEq α] {L : ℕ}
    (_hL : 0 < L) (p : J → ℝ) (q : J → (Fin L → α) → ℝ) (V : Finset (Fin L → α))
    (hp : IsPMF p) (hq : IsCondPMF q) (hf : 0 < marginalAccept p q V) :
    cDes L V - gibbsBound L p q V =
      ((∑ π : J, postPermLaw p q V π * klDiv2Unif V (condSeqLaw q V π)) +
        klDiv2 (postPermLaw p q V) p) / (L : ℝ) ∧
    (∀ π : J, 0 ≤ postPermLaw p q V π * klDiv2Unif V (condSeqLaw q V π)) ∧
    0 ≤ klDiv2 (postPermLaw p q V) p := by
  obtain ⟨_, hd, he, hg⟩ := finiteGap V p q (condAccept q V) (marginalAccept p q V)
    hp.1 hp.2 (fun j i _ => (hq j).1 i) (fun _ => rfl) rfl hf
  simp_rw [cond_kl]
  refine ⟨?_, hd, he⟩
  rw [cDes, gibbsBound, ← sub_div, ← weighted_log]
  exact congrArg (fun r : ℝ => r / L) hg

theorem thm_1_nonempty_proof {J α : Type*} [Fintype J] [Fintype α] {L : ℕ}
    (p : J → ℝ) (q : J → (Fin L → α) → ℝ) (V : Finset (Fin L → α))
    (_hp : IsPMF p) (_hq : IsCondPMF q) (hf : 0 < marginalAccept p q V) :
    V.Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty.mp h] at hf
  simp [marginalAccept, condAccept] at hf

theorem capacity_range {α : Type*} [Fintype α] {L : ℕ} (hL : 0 < L)
    (V : Finset (Fin L → α)) (hv : V.Nonempty) :
    0 ≤ cDes L V ∧ cDes L V ≤ log2 (Fintype.card α : ℝ) := by
  have hn : 1 ≤ (V.card : ℝ) := by exact_mod_cast card_pos.mpr hv
  have hn' := lt_of_lt_of_le zero_lt_one hn
  have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have hu : (V.card : ℝ) ≤ (Fintype.card α : ℝ) ^ L := by
    have h := card_le_univ V
    rw [Fintype.card_fun, Fintype.card_fin] at h
    exact_mod_cast h
  unfold cDes log2
  refine ⟨div_nonneg (div_nonneg (Real.log_nonneg hn) ht.le) hL'.le, ?_⟩
  apply (div_le_iff₀ hL').mpr
  have hb := div_le_div_of_nonneg_right (Real.log_le_log hn' hu) ht.le
  rw [Real.log_pow] at hb
  exact hb.trans_eq (by ring)

theorem thm_1_gibbs_lower_bound_proof {J α : Type*} [Fintype J] [Fintype α] {L : ℕ}
    (hL : 0 < L) (p : J → ℝ) (q : J → (Fin L → α) → ℝ) (V : Finset (Fin L → α))
    (hp : IsPMF p) (hq : IsCondPMF q) (hf : 0 < marginalAccept p q V) :
    gibbsBound L p q V ≤ cDes L V ∧ 0 ≤ cDes L V ∧ cDes L V ≤ log2 (Fintype.card α : ℝ) := by
  classical
  obtain ⟨hg, hd, he⟩ := thm_3_kl_gap_identity_proof hL p q V hp hq hf
  refine ⟨sub_nonneg.mp ?_, capacity_range hL V (thm_1_nonempty_proof p q V hp hq hf)⟩
  rw [hg]
  exact div_nonneg (add_nonneg (sum_nonneg (fun j _ => hd j)) he) (Nat.cast_nonneg _)

theorem thm_1_gibbs_supremum_proof {ι J α : Type*} [Nonempty ι] [Fintype J] [Fintype α] {L : ℕ}
    (hL : 0 < L) (V : Finset (Fin L → α))
    (p : ι → J → ℝ) (q : ι → J → (Fin L → α) → ℝ)
    (hp : ∀ i, IsPMF (p i)) (hq : ∀ i, IsCondPMF (q i))
    (hf : ∀ i, 0 < marginalAccept (p i) (q i) V) :
    (⨆ i : ι, gibbsBound L (p i) (q i) V) ≤ cDes L V := by
  exact ciSup_le fun i => (thm_1_gibbs_lower_bound_proof hL (p i) (q i) V
    (hp i) (hq i) (hf i)).1

theorem thm_3_volume_identity_proof {J α : Type*} [Fintype J] [Fintype α] [DecidableEq α] {L : ℕ}
    (p : J → ℝ) (q : J → (Fin L → α) → ℝ) (V : Finset (Fin L → α))
    (hp : IsPMF p) (_hq : IsCondPMF q)
    (hpos : ∀ π, 0 < p π → ∀ s ∈ V, 0 < q π s) :
    (∑ π : J, p π * ∑ s : Fin L → α, q π s * (if s ∈ V then (q π s)⁻¹ else 0)) =
      (V.card : ℝ) := by
  calc
    _ = ∑ j, p j * (V.card : ℝ) := by
      apply sum_congr rfl
      intro j _
      rcases (hp.1 j).eq_or_lt with hj | hj
      · simp [← hj]
      congr 1
      simp_rw [mul_ite, mul_zero, ← sum_filter, filter_mem_eq_inter, univ_inter]
      rw [show (V.card : ℝ) = (∑ _a ∈ V, (1 : ℝ)) by simp]
      apply sum_congr rfl
      exact fun a ha => mul_inv_cancel₀ (hpos j hj a ha).ne'
    _ = _ := by rw [← sum_mul, hp.2, one_mul]

end FoldSpaceDuality

namespace FoldSpaceDuality
open Finset

variable {A : Type*} [Fintype A]

/-- Splitting off the last coordinate, with summation over it on the inside. -/
private lemma sumLast {n : ℕ} (f : (Fin (n+1) → A) → ℝ) :
    ∑ s, f s = ∑ r : Fin n → A, ∑ a : A, f (Fin.snoc r a) := by
  rw [← (Fin.snocEquiv (fun _ : Fin (n+1) => A)).sum_comp f,
    Fintype.sum_prod_type_right]
  rfl

/-- Summing over the last coordinate recovers the prefix product. -/
private lemma normalizePrefix {n : ℕ} (q : (k : Fin n) → (Fin k.val → A) → A → ℝ)
    (hq : ∀ k s, IsPMF (q k s)) :
    (∑ s : Fin n → A, ∏ k : Fin n,
      q k (fun i => s ⟨i.val, lt_trans i.isLt k.isLt⟩) (s k)) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sumLast, ← ih (fun k => q k.castSucc) (fun k => hq k.castSucc)]
    apply sum_congr rfl
    intro r _
    have hprod (a : A) :
        (∏ k : Fin (n+1), q k
          (fun i => Fin.snoc (α := fun _ => A) r a ⟨i.val, lt_trans i.isLt k.isLt⟩)
          (Fin.snoc (α := fun _ => A) r a k)) =
        (∏ k : Fin n, q k.castSucc (fun i => r ⟨i.val, lt_trans i.isLt k.isLt⟩) (r k)) *
          q (Fin.last n) r a := by
      rw [Fin.prod_univ_castSucc]
      congr 1
      · apply prod_congr rfl
        intro k _
        rw [Fin.snoc_castSucc]
        congr 1
        funext i
        exact Fin.snoc_castSucc (α := fun _ => A) a r ⟨i.val, lt_trans i.isLt k.isLt⟩
      · rw [Fin.snoc_last]
        congr 1
        funext i
        exact Fin.snoc_castSucc (α := fun _ => A) a r i
    simp_rw [hprod]
    rw [← mul_sum, (hq (Fin.last n) r).2, mul_one]
    rfl

theorem autoregressive_proposal_isPMF_proof {α : Type*} [Fintype α] [DecidableEq α] {L : ℕ}
    (step : (t : Fin L) → (Fin t.1 → α) → α → ℝ)
    (hstep : ∀ t pref, IsPMF (step t pref)) (π : Equiv.Perm (Fin L)) :
    IsPMF (autoregressiveProposal step π) := by
  refine ⟨fun s => prod_nonneg (fun t _ => (hstep t _).1 _), ?_⟩
  let perm : Equiv.Perm (Fin L → α) :=
    ⟨fun s => s ∘ π, fun s => s ∘ π.symm,
      fun s => by ext i; simp, fun s => by ext i; simp⟩
  exact (Equiv.sum_comp perm (fun s : Fin L → α => ∏ k : Fin L,
    step k (fun i => s ⟨i.val, lt_trans i.isLt k.isLt⟩) (s k))).trans (normalizePrefix step hstep)

end FoldSpaceDuality

namespace FoldSpaceDuality
open Finset

theorem cor_1_mismatch_identity_proof {J α : Type*} [Fintype J] [Fintype α] {L : ℕ}
    (_hL : 0 < L) (p : J → ℝ) (q p₁ : J → (Fin L → α) → ℝ) (V : Finset (Fin L → α))
    (hp : IsPMF p) (hq : IsCondPMF q) (_hf : 0 < marginalAccept p q V)
    (hpos : ∀ π s, s ∈ V → 0 < p π → 0 < q π s → 0 < p₁ π s) :
    gibbsBoundMismatched L p q p₁ V - gibbsBound L p q V =
      mismatchDiscrepancy L p q p₁ V := by
  unfold gibbsBoundMismatched gibbsBound mismatchDiscrepancy condExpectedSurprisal
  rw [← sub_div, add_sub_add_right_eq_sub, ← sub_div, ← sum_sub_distrib]
  refine congrArg (fun x : ℝ => x / marginalAccept p q V / L) (sum_congr rfl ?_)
  intro j _
  rcases (hp.1 j).eq_or_lt with hj | hj
  · simp [← hj]
  rw [← mul_sub, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro i hi
  rcases ((hq j).1 i).eq_or_lt with h | h
  · simp [← h]
  unfold log2
  rw [Real.log_div h.ne' (hpos j i hi hj h).ne']
  ring

private lemma mass_split {A : Type*} [Fintype A] [DecidableEq A] (a : A) (x y : ℝ) :
    (∑ i : A, if i = a then x else y) = x - y + Fintype.card A * y := by
  have split (i : A) : (if i = a then x else y) = (if i = a then x-y else 0) + y := by
    split <;> ring
  simp_rw [split, sum_add_distrib]
  simp

theorem cor_1_mismatch_arbitrary_sign_proof :
    (∃ (p₁ : (Fin 1 → Fin 20) → ℝ) (V : Finset (Fin 1 → Fin 20)) (T : ℝ),
      IsPMF p₁ ∧ (∀ s, 0 < p₁ s) ∧ 0 < T ∧ T ≠ 1 ∧
      0 < marginalAccept (fun _ : Unit => (1 : ℝ)) (fun _ => temperedPMF p₁ T) V ∧
      0 < mismatchDiscrepancy 1 (fun _ : Unit => (1 : ℝ)) (fun _ => temperedPMF p₁ T) (fun _ => p₁) V ∧
      cDes 1 V < gibbsBoundMismatched 1 (fun _ : Unit => (1 : ℝ)) (fun _ => temperedPMF p₁ T) (fun _ => p₁) V) ∧
    (∃ (p₁ : (Fin 1 → Fin 20) → ℝ) (V : Finset (Fin 1 → Fin 20)) (T : ℝ),
      IsPMF p₁ ∧ (∀ s, 0 < p₁ s) ∧ 0 < T ∧ T ≠ 1 ∧
      0 < marginalAccept (fun _ : Unit => (1 : ℝ)) (fun _ => temperedPMF p₁ T) V ∧
      mismatchDiscrepancy 1 (fun _ : Unit => (1 : ℝ)) (fun _ => temperedPMF p₁ T) (fun _ => p₁) V < 0) := by
  let z : Fin 1 → Fin 20 := fun _ => 0
  let u : Fin 1 → Fin 20 := fun _ => 1
  have huz : u ≠ z := fun h => one_ne_zero (congrFun h 0)
  let p₁ := fun x => if x = z then (1 / 2 : ℝ) else 1 / 38
  let q := temperedPMF p₁ (1/2)
  have hp (s) : 0 < p₁ s := by unfold p₁; split <;> norm_num
  have hn : IsPMF p₁ := by
    refine ⟨fun s => (hp s).le, ?_⟩
    unfold p₁
    rw [mass_split]
    norm_num [Fintype.card_fun]
  have hq (s) : q s = if s = z then (19 / 20 : ℝ) else 1 / 380 := by
    unfold q temperedPMF p₁
    simp_rw [show (1 : ℝ) / (1/2) = 2 by norm_num, Real.rpow_two, ite_pow, mass_split z]
    split <;> norm_num [Fintype.card_fun]
  have hqz : temperedPMF p₁ (1/2) z = 19 / 20 := by simpa [q] using hq z
  have hqu : temperedPMF p₁ (1/2) u = 1 / 380 := by simpa [q, huz] using hq u
  have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : 0 < log2 ((19 / 20 : ℝ) / (1 / 2)) :=
    div_pos (Real.log_pos (by norm_num)) ht
  have hneg : log2 ((1 / 380 : ℝ) / (1 / 38)) < 0 :=
    div_neg_of_neg_of_pos (Real.log_neg (by norm_num) (by norm_num)) ht
  have hv : 0 < -log2 (1 / 2) + log2 (19 / 20) := by
    rw [neg_add_eq_sub, sub_pos]
    exact div_lt_div_of_pos_right
      (Real.log_lt_log (by norm_num : 0 < (1 / 2 : ℝ)) (by norm_num : (1 / 2 : ℝ) < 19 / 20)) ht
  refine ⟨⟨p₁, {z}, 1/2, hn, hp, by norm_num, by norm_num, ?_, ?_, ?_⟩,
    ⟨p₁, {u}, 1/2, hn, hp, by norm_num, by norm_num, ?_, ?_⟩⟩
  · norm_num [marginalAccept, condAccept, hqz]
  · simp only [Fintype.sum_unique, sum_singleton, Nat.cast_one, one_mul, div_one, mismatchDiscrepancy, marginalAccept, condAccept, hqz, show p₁ z = 1 / 2 by simp [p₁],
      mul_div_cancel_left₀ _ (by norm_num : (19 / 20 : ℝ) ≠ 0), hpos]
  · have ho : log2 1 = 0 := by simp [log2]
    simp only [Fintype.sum_unique, sum_singleton, card_singleton, Nat.cast_one, one_mul, div_one, cDes, gibbsBoundMismatched, marginalAccept, condAccept, hqz, ho,
      show p₁ z = 1 / 2 by simp [p₁], mul_div_cancel_left₀ _ (by norm_num : (19 / 20 : ℝ) ≠ 0), hv]
  · norm_num [marginalAccept, condAccept, hqu]
  · simp only [Fintype.sum_unique, sum_singleton, Nat.cast_one, one_mul, div_one, mismatchDiscrepancy, marginalAccept, condAccept, hqu, show p₁ u = 1 / 38 by simp [p₁, huz],
      mul_div_cancel_left₀ _ (by norm_num : (1 / 380 : ℝ) ≠ 0), hneg]

end FoldSpaceDuality

namespace FoldSpaceDuality

variable {ι α : Type*} [Fintype ι] {L : ℕ}

/-- Positive weights raised to inverse temperature and renormalized converge
to the uniform law. -/
theorem tempered_limit {A : Type*} [Fintype A] (w : A → ℝ) (hw : ∀ i, 0 < w i) (a : A) :
    Tendsto (fun t : ℝ => temperedPMF w t a) atTop
      (𝓝 (1 / (Fintype.card A : ℝ))) := by
  have : Nonempty A := ⟨a⟩
  have hw' (i : A) : Tendsto (fun t : ℝ => w i ^ (1 / t)) atTop (𝓝 (1 : ℝ)) := by
    have hi : Tendsto (fun t : ℝ => 1 / t) atTop (𝓝 0) := by
      simpa only [one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ))
    have hc : Tendsto (fun _t : ℝ => w i) atTop (𝓝 (w i)) := tendsto_const_nhds
    simpa using hc.rpow hi (Or.inl (hw i).ne')
  have ht : Tendsto (fun t : ℝ => ∑ i, w i ^ (1 / t)) atTop (𝓝 (Fintype.card A : ℝ)) := by
    simpa using tendsto_finsetSum univ (fun i _ => hw' i)
  exact (hw' a).div ht (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')


private lemma constRate (v : Finset α) (p : ι → ℝ) (sp : IsPMF p) (u : ℝ) :
    marginalAccept p (fun _ _ => u) v = v.card * u := by
  simp only [marginalAccept, condAccept, sum_const, nsmul_eq_mul, ← sum_mul, sp.2, one_mul]

private lemma constBound (v : Finset (Fin L → α)) (p : ι → ℝ) (sp : IsPMF p)
    (hv : v.Nonempty) (u : ℝ) (hu : 0 < u) :
    gibbsBound L p (fun _ _ => u) v = cDes L v := by
  have hn : 0 < (v.card : ℝ) := by exact_mod_cast card_pos.mpr hv
  have hs : condExpectedSurprisal p (fun _ _ => u) v = -log2 u := by
    unfold condExpectedSurprisal
    rw [constRate v p sp u, ← sum_mul, sp.2, one_mul, sum_const, nsmul_eq_mul, ← mul_assoc,
      mul_div_cancel_left₀ _ (mul_pos hn hu).ne']
  rw [gibbsBound, hs, constRate v p sp, cDes]
  unfold log2
  rw [Real.log_mul hn.ne' hu.ne']
  ring

/-- Continuity at the uniform limit only needs convergence on accepted outcomes. -/
theorem uniform_limit (v : Finset (Fin L → α)) (p : ι → ℝ) (sp : IsPMF p)
    (hv : v.Nonempty) (u : ℝ) (hu : 0 < u)
    (q : ℝ → ι → (Fin L → α) → ℝ)
    (hq : ∀ j, ∀ i ∈ v, Tendsto (fun t => q t j i) atTop (𝓝 u)) :
    Tendsto (fun t => marginalAccept p (q t) v) atTop (𝓝 (v.card * u)) ∧
    Tendsto (fun t => gibbsBound L p (q t) v) atTop (𝓝 (cDes L v)) := by
  have hn : 0 < (v.card : ℝ) := by exact_mod_cast card_pos.mpr hv
  have hm : 0 < marginalAccept p (fun _ _ => u) v := by
    rw [constRate v p sp]; exact mul_pos hn hu
  have hr : Tendsto (fun t => marginalAccept p (q t) v) atTop
      (𝓝 (marginalAccept p (fun _ _ => u) v)) := by
    unfold marginalAccept condAccept
    exact tendsto_finsetSum univ fun j _ => (tendsto_finsetSum v (hq j)).const_mul (p j)
  refine ⟨by rwa [constRate v p sp] at hr, ?_⟩
  rw [← constBound v p sp hv u hu]
  unfold gibbsBound condExpectedSurprisal log2
  refine Tendsto.div_const (Tendsto.add (Tendsto.div ?_ hr hm.ne')
    ((hr.log hm.ne').div_const _)) _
  refine tendsto_finsetSum univ fun j _ => Tendsto.const_mul _ ?_
  refine tendsto_finsetSum v fun i hi => ?_
  exact (hq j i hi).mul (((hq j i hi).log hu.ne').div_const _).neg

/-- A separate denominator is used at each prefix. -/
theorem autoreg_limit [Fintype α] (step : (t : Fin L) → (Fin t.1 → α) → α → ℝ)
    (hpos : ∀ t x a, 0 < step t x a) (π : Equiv.Perm (Fin L)) (s : Fin L → α) :
    Tendsto (fun T : ℝ => autoregressiveProposal (fun t x => temperedPMF (step t x) T) π s)
      atTop (𝓝 (((Fintype.card α : ℝ) ^ L)⁻¹)) := by
  have hp (t : Fin L) := tempered_limit
    (step t (fun j => s (π ⟨j.1, lt_trans j.2 t.2⟩))) (hpos t _) (s (π t))
  simpa only [autoregressiveProposal, prod_const, card_univ, Fintype.card_fin,
    one_div, inv_pow] using tendsto_finsetProd univ (fun i _ => hp i)

theorem thm_3_high_temp_limit_proof {α : Type*} [Fintype α] [Nonempty α]
    {L : ℕ} (_hL : 0 < L) (p : Equiv.Perm (Fin L) → ℝ)
    (step₁ : Equiv.Perm (Fin L) → (t : Fin L) → (Fin t.1 → α) → α → ℝ)
    (V : Finset (Fin L → α)) (hp : IsPMF p) (hV : V.Nonempty)
    (hpos : ∀ π t pref a, 0 < step₁ π t pref a) :
    (∀ π s, Tendsto (fun T : ℝ => temperedAutoregressiveProposal (step₁ π) T π s) atTop
      (nhds (((Fintype.card α : ℝ) ^ L)⁻¹))) ∧
    Tendsto (fun T : ℝ => marginalAccept p (fun π => temperedAutoregressiveProposal (step₁ π) T π) V) atTop
      (nhds ((V.card : ℝ) / (Fintype.card α : ℝ) ^ L)) ∧
    Tendsto (fun T : ℝ => gibbsBound L p (fun π => temperedAutoregressiveProposal (step₁ π) T π) V) atTop
      (nhds (cDes L V)) := by
  have hu : 0 < ((Fintype.card α : ℝ) ^ L)⁻¹ :=
    inv_pos.mpr (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _)
  refine ⟨fun π => autoreg_limit (step₁ π) (hpos π) π, ?_⟩
  rw [div_eq_mul_inv]
  exact uniform_limit V p hp hV _ hu (fun T π => temperedAutoregressiveProposal (step₁ π) T π)
    (fun j i _ => autoreg_limit (step₁ j) (hpos j) j i)

end FoldSpaceDuality
