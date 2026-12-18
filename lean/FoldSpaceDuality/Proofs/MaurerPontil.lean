-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FoldSpaceDuality.Defs.FiniteSample
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Fin
public import FoldSpaceDuality.Proofs.GibbsAndKL

@[expose] public section

open Finset

namespace FoldSpaceDuality.Empirical
open Real

/-! The empirical variance need not be independent of the mean. We control
two additive statistics on the original product space. The first controls
the mean deviation by a deterministic threshold. The second controls the
mean squared distance to a deterministic shifted center. The variance
identity then gives the empirical radius on the complement of both events. -/


/-- On the negative half line the second Taylor polynomial is an upper bound. -/
private lemma exp_neg_quadratic {x : ℝ} (hx : x ≤ 0) :
    exp x ≤ 1 + x + x ^ 2 / 2 := by
  let f (t : ℝ) := 1 + t + t ^ 2 / 2 - exp t
  have hd (t : ℝ) : HasDerivAt f (1 + t - exp t) t := by
    convert (((hasDerivAt_id' t).const_add 1).add
      (((hasDerivAt_id' t).pow 2).div_const 2)).sub (Real.hasDerivAt_exp t) using 1
    ring
  have hm : Antitone f := antitone_of_hasDerivAt_nonpos hd (fun t => by
    change 1 + t - exp t ≤ 0
    linarith [Real.add_one_le_exp t])
  have h := hm hx
  simp [f] at h
  linarith

private lemma exp_positive_ratio {x : ℝ} (hx : 0 ≤ x) :
    (2 - x) * exp x ≤ 2 + x := by
  let f (t : ℝ) := 2 + t - (2 - t) * exp t
  have hd (t : ℝ) : HasDerivAt f (1 - (1 - t) * exp t) t := by
    convert ((hasDerivAt_id' t).const_add 2).sub
      (((hasDerivAt_id' t).const_sub 2).mul (Real.hasDerivAt_exp t)) using 1
    ring
  have hm : Monotone f := monotone_of_hasDerivAt_nonneg hd (fun t => by
    change 0 ≤ 1 - (1 - t) * exp t
    have h : 1 - t ≤ exp (-t) := by linarith [Real.add_one_le_exp (-t)]
    have h' := mul_le_mul_of_nonneg_right h (exp_pos t).le
    rw [← Real.exp_add, neg_add_cancel, exp_zero] at h'
    exact sub_nonneg.mpr h')
  have h := hm hx
  simp [f] at h
  linarith

lemma exp_quadratic {x l : ℝ} (hl : 0 ≤ l) (hl' : l < 2) (hx : x ≤ l) :
    exp x ≤ 1 + x + x ^ 2 / (2 - l) := by
  have hd := sub_pos.mpr hl'
  rcases le_total x 0 with h | h
  · exact (exp_neg_quadratic h).trans (by
      gcongr
      linarith)
  · have h' : exp x ≤ 1 + x + x ^ 2 / (2 - x) := by
      have hx2 := sub_pos.mpr (lt_of_le_of_lt hx hl')
      rw [← sub_le_iff_le_add', le_div_iff₀ hx2]
      nlinarith [exp_positive_ratio h]
    exact h'.trans (by gcongr)

/-- A chord bound on the exponential of a bounded loss. -/
lemma exp_loss {t y : ℝ} (ht : 0 ≤ t) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    exp (-(t * y)) ≤ 1 - t * y / (1 + t) := by
  have hp : 0 < 1 + t * y := by positivity
  rw [Real.exp_neg, inv_eq_one_div]
  calc
    _ ≤ 1 / (1 + t * y) := one_div_le_one_div_of_le hp
      (by linarith [Real.add_one_le_exp (t * y)])
    _ = 1 - t * y / (1 + t * y) := by field_simp; ring
    _ ≤ _ := sub_le_sub_left (div_le_div_of_nonneg_left (mul_nonneg ht hy) hp
      (by nlinarith)) _

variable {Ω : Type*} [Fintype Ω]

/-- A single finite-product Chernoff argument, with the event specified by
a pointwise lower bound on the empirical score. -/
lemma exp_tail (w : Ω → ℝ) (hw : IsPMF w) (k : ℕ) (E : (Fin k → Ω) → Prop)
    (F : Ω → ℝ) (c z : ℝ)
    (hmgf : finExpect w (fun x => exp (F x)) ≤ exp c)
    (he : ∀ ω, E ω → k * (c + z) ≤ ∑ i, F (ω i)) :
    finProb (prodPMF w k) E ≤ exp (-(k * z)) := by
  have hmgf0 : 0 ≤ finExpect w (fun x => exp (F x)) :=
    sum_nonneg fun i _ => mul_nonneg (hw.1 i) (exp_pos _).le
  have hk := pow_le_pow_left₀ hmgf0 hmgf k
  rw [finExpect, Fintype.sum_pow, ← Real.exp_nat_mul] at hk
  apply le_of_mul_le_mul_right _ (exp_pos (k * (c + z)))
  rw [← Real.exp_add, show -(k * z) + k * (c + z) = k * c by ring]
  refine le_trans ?_ hk
  unfold finProb
  rw [sum_mul]
  apply sum_le_sum
  intro ω _
  rw [Finset.prod_mul_distrib, ← Real.exp_sum]
  have hw0 : 0 ≤ ∏ i, w (ω i) := prod_nonneg fun _ _ => hw.1 _
  split
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (he ω ‹_›)) hw0
  · rw [zero_mul]
    exact mul_nonneg hw0 (exp_pos _).le

end FoldSpaceDuality.Empirical

namespace FoldSpaceDuality.Empirical
open Real


variable {Ω : Type*} [Fintype Ω] {w X : Ω → ℝ} {m σ : ℝ}

private lemma centered_sum (hw : IsPMF w) (hm : finExpect w X = m) :
    ∑ i, w i * (X i - m) = 0 := by
  unfold finExpect at hm
  simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hw.2, hm, one_mul, sub_self]

private lemma mean_moment (hw : IsPMF w) (hm : finExpect w X = m)
    (hu : ∀ x, X x - m ≤ 1)
    (hv : finExpect w (fun x => (X x - m)^2) = σ^2)
    {l : ℝ} (hl : 0 ≤ l) (hl2 : l < 2) :
    finExpect w (fun x => exp (l * (X x - m))) ≤ exp ((l * σ)^2 / (2 - l)) := by
  have h0 := centered_sum hw hm
  unfold finExpect at hv
  calc
    _ ≤ ∑ i, (w i + l * (w i * (X i - m)) +
        (l^2 / (2-l)) * (w i * (X i - m)^2)) := by
      apply sum_le_sum
      intro i _
      have h := exp_quadratic hl hl2 (mul_le_of_le_one_right hl (hu i))
      exact (mul_le_mul_of_nonneg_left h (hw.1 i)).trans_eq (by ring)
    _ = (l * σ)^2 / (2 - l) + 1 := by
      rw [sum_add_distrib, sum_add_distrib, hw.2, ← mul_sum, h0, ← mul_sum, hv]
      ring
    _ ≤ _ := add_one_le_exp _

private lemma variance_moment (hw : IsPMF w) (hm : finExpect w X = m)
    (hv : finExpect w (fun x => (X x - m)^2) = σ^2)
    {a t : ℝ} (ha : ∀ i, (X i - m - a)^2 ≤ 1) (ht : 0 ≤ t) :
    finExpect w (fun x => exp (-(t * (X x - m - a)^2))) ≤ exp (-(t * σ^2 / (1+t))) := by
  have h0 := centered_sum hw hm
  unfold finExpect at hv
  have hshift : ∑ i, w i * (X i - m - a)^2 = σ^2 + a^2 := by
    calc
      _ = ∑ i, (w i * (X i - m)^2 - 2*a * (w i * (X i - m)) + w i * a^2) :=
        sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hv, hw.2, h0]; ring
  calc
    _ ≤ ∑ i, (w i - t/(1+t) * (w i * (X i - m - a)^2)) := by
      apply sum_le_sum
      intro i _
      have h := exp_loss ht (sq_nonneg _) (ha i)
      exact (mul_le_mul_of_nonneg_left h (hw.1 i)).trans_eq (by ring)
    _ ≤ -(t * σ^2 / (1+t)) + 1 := by
      rw [sum_sub_distrib, hw.2, ← mul_sum, hshift]
      linarith only [show 0 ≤ t / (1 + t) * a^2 by positivity,
        show t / (1+t) * (σ^2 + a^2) = t * σ^2 / (1+t) + t / (1+t) * a^2 by ring]
    _ ≤ _ := add_one_le_exp _

private lemma tilt_cost {s z l : ℝ} (hs : s^2 = 2*z) (hz : 0 ≤ z)
    (hl : 0 ≤ l) (hr : 0 ≤ 1 - 2*l/3) (he : l*σ = s*(1-2*l/3)) :
    (l * σ)^2 / (2 - l) ≤ l * (s*σ + 2*z/3) - z := by
  rw [he, mul_pow, hs, div_le_iff₀ (by linarith : 0 < 2-l)]
  have hc : l * (s*σ + 2*z/3) - z = z*(1 - 2*l/3) := by
    calc
      _ = s * (l*σ) + 2*l*z/3 - z := by ring
      _ = _ := by rw [he, ← mul_assoc, ← sq, hs]; ring
  rw [hc]
  linarith only [mul_nonneg (mul_nonneg hz hr) hl]

lemma mean_tail (hw : IsPMF w) (hm : finExpect w X = m)
    (hu : ∀ x, X x - m ≤ 1)
    (hv : finExpect w (fun x => (X x - m)^2) = σ^2)
    (hσ : 0 ≤ σ) {s z : ℝ} (hs : s^2 = 2*z) (hs0 : 0 < s) (hz : 0 < z)
    {k : ℕ} (hk : 0 < (k : ℝ)) :
    finProb (prodPMF w k) (fun ω => s*σ + 2*z/3 < sampleMean (X ∘ ω) - m) ≤
      exp (-(k * z)) := by
  let l := s / (σ + 2*s/3)
  have hd : 0 < σ + 2*s/3 := by positivity
  have hl : 0 ≤ l := by unfold l; positivity
  have hl' : l ≤ 3/2 := (div_le_iff₀ hd).mpr (by linarith)
  have he : l * σ = s * (1 - 2*l/3) := by unfold l; field_simp; ring
  refine exp_tail w hw k _ (fun x => l * (X x - m)) (l*(s*σ + 2*z/3) - z) z ?_ ?_
  · refine (mean_moment hw hm hu hv hl (by linarith)).trans (Real.exp_le_exp.mpr ?_)
    exact tilt_cost hs hz.le hl (by linarith) he
  intro ω hω
  unfold sampleMean at hω
  have hsum := (lt_div_iff₀ hk).mp (lt_sub_iff_add_lt.mp hω)
  simp only [Function.comp_apply] at hsum
  rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
  linarith only [mul_le_mul_of_nonneg_left hsum.le hl]

lemma variance_tail (hw : IsPMF w) (hm : finExpect w X = m)
    (hv : finExpect w (fun x => (X x - m)^2) = σ^2)
    {a : ℝ} (ha : ∀ i, (X i - m - a)^2 ≤ 1)
    {r z : ℝ} (hr : r^2 = z) (hr0 : 0 < r) (hσ : r < σ)
    {k : ℕ} (hk : 0 < (k : ℝ)) :
    finProb (prodPMF w k) (fun ω => sampleMean (fun i => (X (ω i) - m - a)^2) ≤
      (σ - r)^2) ≤ exp (-(k * z)) := by
  let t := r / (σ-r)
  have ht : 0 < t := div_pos hr0 (sub_pos.mpr hσ)
  have he : t*(σ-r)^2 = t*σ^2/(1+t) - z := by
    have hd := sub_pos.mpr hσ
    have hs := hr0.trans hσ
    rw [← hr, show 1+t = σ/(σ-r) by unfold t; field_simp; ring]
    unfold t
    field_simp
  refine exp_tail w hw k _ (fun x => -(t * (X x - m - a)^2)) (-(t * σ^2 / (1+t))) z
    (variance_moment hw hm hv ha ht.le) ?_
  intro ω hω
  have hsum := (div_le_iff₀ hk).mp hω
  rw [sum_neg_distrib, ← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left hsum ht.le, congrArg (fun x : ℝ => k*x) he]

end FoldSpaceDuality.Empirical

namespace FoldSpaceDuality.Empirical
open Real


variable {k : ℕ}

lemma prob_cover {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}
    (hw : ∀ x, 0 ≤ w x) {E A B : Ω → Prop} (h : ∀ x, E x → A x ∨ B x) :
    finProb w E ≤ finProb w A + finProb w B := by
  unfold finProb
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  specialize h x
  specialize hw x
  split_ifs <;> first | linarith | tauto

lemma var_nonneg (X : Fin k → ℝ) : 0 ≤ sampleVar X := by
  unfold sampleVar
  exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

lemma unit_mean {X : Fin k → ℝ} (hX : ∀ i, X i ≤ 1) (hk : 0 < (k : ℝ)) :
    sampleMean X ≤ 1 := by
  apply (div_le_iff₀ hk).mpr
  simpa using sum_le_sum (s := univ) (fun i _ => hX i)

private lemma shift_sq (X : Fin k → ℝ) (m a : ℝ) (hk : 2 ≤ k) :
    sampleMean (fun i => (X i - m - a)^2) ≤
      sampleVar X + (sampleMean X - m - a)^2 := by
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkm : 0 < ((k-1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcenter : ∑ i, (X i - sampleMean X) = 0 := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      sampleMean, mul_div_cancel₀ _ hk'.ne', sub_self]
  let b := sampleMean X - m - a
  have h : (∑ i, (X i - m - a)^2) =
      (∑ i, (X i - sampleMean X)^2) + k*b^2 := by
    calc
      _ = ∑ i, ((X i - sampleMean X)^2 + 2*b*(X i - sampleMean X) + b^2) := by
        apply sum_congr rfl
        intro i _
        unfold b
        ring
      _ = _ := by rw [sum_add_distrib, sum_add_distrib, ← mul_sum, hcenter, mul_zero,
        add_zero, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
  rw [sampleMean, h, add_div, mul_div_cancel_left₀ _ hk'.ne']
  exact add_le_add_left (div_le_div_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)
    hkm (Nat.cast_le.mpr (Nat.sub_le _ _))) _

private lemma geometry {s z r σ a d V Q : ℝ} (hs : s^2 = 2*z) (hs0 : 0 < s)
    (hr : r^2 = z) (hz : 0 < z) (hV : 0 ≤ V) (hQ : Q ≤ V + (d-a)^2)
    (hd : s * √V + 7*z/3 < d) (hd' : d ≤ a) (ha : a ≤ s*σ + 2*z/3)
    (hd1 : d ≤ 1) : r < σ ∧ Q ≤ (σ-r)^2 := by
  have hd0 : 0 < d - 7*z/3 := by linarith [mul_nonneg hs0.le (sqrt_nonneg V)]
  have hs1 : s^2 ≤ 1 := by linarith
  have hsr : s*r ≤ 5*z/3 := by nlinarith [sq_nonneg (s-r)]
  have hpos : 0 < s * (σ-r) := by linarith
  have h1 : s^2 * V ≤ (d-7*z/3)^2 := by
    have hdv : s * √V ≤ d-7*z/3 := by linarith
    simpa only [mul_pow, Real.sq_sqrt hV] using
      pow_le_pow_left₀ (mul_nonneg hs0.le (sqrt_nonneg V)) hdv 2
  refine ⟨sub_pos.mp (pos_of_mul_pos_right hpos hs0.le), ?_⟩
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hs0)
  calc
    s^2 * Q ≤ s^2 * (V + (d-a)^2) := mul_le_mul_of_nonneg_left hQ (sq_nonneg _)
    _ ≤ (d-7*z/3)^2 + (d-a)^2 := by
      rw [mul_add]
      exact add_le_add h1 (mul_le_of_le_one_left (sq_nonneg _) hs1)
    _ ≤ (a-7*z/3)^2 := by nlinarith [mul_nonneg hd0.le (sub_nonneg.mpr hd')]
    _ ≤ (s * (σ-r))^2 := pow_le_pow_left₀ (by linarith) (by linarith) _
    _ = _ := mul_pow _ _ _

lemma inclusion (X : Fin k → ℝ) (hX : ∀ i, X i ≤ 1) (hk : 2 ≤ k)
    (m σ s z r : ℝ) (hs : s^2 = 2*z) (hs0 : 0 < s)
    (hr : r^2 = z) (hz : 0 < z) (hm : 0 ≤ m)
    (ht : s * √(sampleVar X) + 7*z/3 < sampleMean X - m) :
    let b := s*σ + 2*z/3
    let a := min b (1-m)
    b < sampleMean X - m ∨ r < σ ∧
      sampleMean (fun i => (X i - m - a)^2) ≤ (σ-r)^2 := by
  intro b a
  have hx := unit_mean hX (Nat.cast_pos.mpr (by omega))
  rcases lt_or_ge b (sampleMean X - m) with h | h
  · exact Or.inl h
  exact Or.inr (geometry hs hs0 hr hz (var_nonneg X) (shift_sq X m a hk)
    ht (le_min h (by linarith)) (min_le_left _ _) (by linarith))

end FoldSpaceDuality.Empirical

namespace FoldSpaceDuality.Empirical
open Real


variable {Ω : Type*} [Fintype Ω]

private lemma unit_bound (w : Ω → ℝ) (hw : IsPMF w) (X : Ω → ℝ)
    (hX : ∀ i, 0 ≤ X i ∧ X i ≤ 1) {z : ℝ} (hz : 0 < z) {k : ℕ} (hk : 2 ≤ k) :
    finProb (prodPMF w k) (fun ω => √(2*z) * √(sampleVar (X ∘ ω)) + 7*z/3 <
      sampleMean (X ∘ ω) - finExpect w X) ≤ exp (-(k*z)) + exp (-(k*z)) := by
  let m := finExpect w X
  let σ := √(finExpect w (fun x => (X x - m)^2))
  let s := √(2*z)
  let r := √z
  let b := s*σ + 2*z/3
  let a := min b (1-m)
  have hm : 0 ≤ m := sum_nonneg fun i _ => mul_nonneg (hw.1 i) (hX i).1
  have hm1 : m ≤ 1 := by
    rw [← hw.2]
    exact sum_le_sum fun i _ => mul_le_of_le_one_right (hw.1 i) (hX i).2
  have hv : finExpect w (fun x => (X x - m)^2) = σ^2 :=
    (Real.sq_sqrt (sum_nonneg fun i _ => mul_nonneg (hw.1 i) (sq_nonneg _))).symm
  have hs : s^2 = 2*z := Real.sq_sqrt (by positivity)
  have hr : r^2 = z := Real.sq_sqrt hz.le
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hr0 : 0 < r := Real.sqrt_pos.mpr hz
  have hσ : 0 ≤ σ := sqrt_nonneg _
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha : 0 ≤ a := le_min (by unfold b; positivity) (by linarith)
  have ha' : a ≤ 1 - m := min_le_right _ _
  have hc (ω : Fin k → Ω) := inclusion (X ∘ ω) (fun i => (hX _).2) hk
    m σ s z r hs hs0 hr hz hm
  apply le_trans (prob_cover (w := prodPMF w k) (fun ω => prod_nonneg fun i _ => hw.1 _)
    (A := fun ω => b < sampleMean (X ∘ ω) - m)
    (B := fun ω => r < σ ∧ sampleMean (fun i => (X (ω i) - m - a)^2) ≤ (σ-r)^2)
    (fun ω hω => hc ω hω))
  refine add_le_add (mean_tail hw rfl (fun i => by dsimp [m] at *; linarith [(hX i).2])
    hv hσ hs hs0 hz hk') ?_
  by_cases hrs : r < σ
  · simp only [hrs, true_and]
    refine variance_tail hw (show finExpect w X = m from rfl) hv ?_ hr hr0 hrs hk'
    intro i
    have ht : -1 ≤ X i - m - a := by linarith [(hX i).1]
    have hu : X i - m - a ≤ 1 := by linarith [(hX i).2]
    nlinarith
  · simp [hrs, finProb, (Real.exp_pos _).le]

private lemma rescale {k : ℕ} {M : ℝ} (X : Ω → ℝ) (w : Ω → ℝ)
    (ω : Fin k → Ω) :
    let Y := fun i => M * X i
    sampleMean (Y ∘ ω) = M * sampleMean (X ∘ ω) ∧
    finExpect w Y = M * finExpect w X ∧
    sampleVar (Y ∘ ω) = M^2 * sampleVar (X ∘ ω) := by
  intro Y
  have h : sampleMean (Y ∘ ω) = M * sampleMean (X ∘ ω) := by
    simp only [sampleMean, Function.comp_apply, Y, ← mul_sum, mul_div_assoc]
  refine ⟨h, ?_, ?_⟩
  · unfold finExpect
    rw [mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  · rw [sampleVar, h, sampleVar]
    simp only [Function.comp_apply, Y, ← mul_sub, mul_pow, ← mul_sum, mul_div_assoc]

lemma scaled_bound {k : ℕ} (hk : 2 ≤ k) (w : Ω → ℝ) (hw : IsPMF w)
    (X : Ω → ℝ) (hX : ∀ i, 0 ≤ X i ∧ X i ≤ 1) (M t : ℝ) (hM : 0 < M) (ht : 0 < t) :
    let Y := fun i => M * X i
    finProb (prodPMF w k) (fun ω => sampleMean (Y ∘ ω) - finExpect w Y >
      √(2 * sampleVar (Y ∘ ω) * t / (k : ℝ)) +
      7 * M * t / (3 * ((k - 1 : ℕ) : ℝ))) ≤ exp (-t) + exp (-t) := by
  intro Y
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkm : 0 < ((k-1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let z := t / k
  have hz := div_pos ht hk'
  have hc := unit_bound w hw X hX hz hk
  rw [mul_div_cancel₀ _ hk'.ne'] at hc
  apply le_trans _ hc
  unfold finProb
  apply sum_le_sum
  intro ω _
  have h0 : 0 ≤ prodPMF w k ω := prod_nonneg fun _ _ => hw.1 _
  suffices he : (sampleMean (Y ∘ ω) - finExpect w Y >
      √(2 * sampleVar (Y ∘ ω) * t / (k : ℝ)) + 7 * M * t / (3 * ((k - 1 : ℕ) : ℝ))) →
      √(2*z) * √(sampleVar (X ∘ ω)) + 7*z/3 < sampleMean (X ∘ ω) - finExpect w X by
    split_ifs <;> first | exact le_rfl | exact h0 | exact absurd (he ‹_›) ‹_›
  intro he
  obtain ⟨hm, hw', hv⟩ := rescale (M := M) X w ω
  change sampleMean (Y ∘ ω) = _ at hm
  change finExpect w Y = _ at hw'
  change sampleVar (Y ∘ ω) = _ at hv
  have heq : √(2 * sampleVar (Y ∘ ω) * t / (k : ℝ)) =
      M * (√(2*z) * √(sampleVar (X ∘ ω))) := by
    rw [hv, show 2 * (M^2 * sampleVar (X ∘ ω)) * t / (k : ℝ) =
      M^2 * ((2*z) * sampleVar (X ∘ ω)) by unfold z; ring,
      sqrt_mul (sq_nonneg _), sqrt_sq hM.le, sqrt_mul (by unfold z; positivity)]
  have hlin : M * (7*z/3) ≤ 7*M*t / (3 * ((k-1 : ℕ) : ℝ)) := by
    rw [show M * (7*z/3) = 7*M*t / (3 * (k : ℝ)) by unfold z; ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le _ _)) (by norm_num))
  rw [hm, hw', heq] at he
  apply lt_of_mul_lt_mul_left _ hM.le
  rw [mul_sub, mul_add]
  exact lt_of_le_of_lt (add_le_add_right hlin _) he

end FoldSpaceDuality.Empirical

namespace FoldSpaceDuality
open Empirical

open Real

theorem maurer_pontil_empirical_bernstein_proof {Ω : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (hμ : IsPMF μ) (Z : Ω → ℝ) (M δ : ℝ)
    (hM : 0 < M) (hZ : ∀ x, 0 ≤ Z x ∧ Z x ≤ M)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (k : ℕ) (hk : 2 ≤ k) :
    finProb (prodPMF μ k) (fun ω =>
      sampleMean (fun i => Z (ω i)) - finExpect μ Z >
        Real.sqrt (2 * sampleVar (fun i => Z (ω i)) * Real.log (2 / δ) / (k : ℝ)) +
          7 * M * Real.log (2 / δ) / (3 * ((k - 1 : ℕ) : ℝ))) ≤ δ := by
  have hd : 0 < 2/δ := by positivity
  have ht : 0 < log (2/δ) := log_pos ((one_lt_div hδ0).mpr (by linarith))
  let X := fun i => Z i / M
  have hX : ∀ i, 0 ≤ X i ∧ X i ≤ 1 := fun i =>
    ⟨div_nonneg (hZ i).1 hM.le, (div_le_one hM).mpr (hZ i).2⟩
  have h := scaled_bound hk μ hμ X hX M _ hM ht
  have hscale : (fun i => M * X i) = Z := by
    funext i
    exact mul_div_cancel₀ _ hM.ne'
  change finProb _ (fun ω => sampleMean ((fun i => M * X i) ∘ ω) -
    finExpect μ (fun i => M * X i) > √(2 * sampleVar ((fun i => M * X i) ∘ ω) *
    log (2 / δ) / (k : ℝ)) + 7 * M * log (2 / δ) / (3 * ((k - 1 : ℕ) : ℝ))) ≤ _ at h
  rw [hscale, exp_neg, exp_log hd, inv_div] at h
  exact h.trans_eq (by ring)

end FoldSpaceDuality

namespace FoldSpaceDuality.Sampling

noncomputable section
variable {ι σ Ω : Type*} {N : ℕ}


/-- Reindex the coordinates in a subset by a standard finite type. -/
def take (S : Finset (Fin N)) (ω : Fin N → Ω) : Fin S.card → Ω :=
  fun i => ω (S.equivFin.symm i)

private def partition (S : Finset (Fin N)) :
    (Fin N → Ω) ≃ (Fin S.card → Ω) × (Fin Sᶜ.card → Ω) :=
  (Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) (fun _ => Ω)).trans
    (Equiv.prodCongr (Equiv.arrowCongr S.equivFin (Equiv.refl Ω))
      (Equiv.arrowCongr
        ((Equiv.subtypeEquivRight (fun i => (mem_compl (s := S) (a := i)).symm)).trans
          Sᶜ.equivFin) (Equiv.refl Ω)))

private lemma prod_take (S : Finset (Fin N)) (w : Ω → ℝ) (ω : Fin N → Ω) :
    prodPMF w S.card (take S ω) = ∏ i ∈ S, w (ω i) := by
  rw [prod_subtype S (p := (· ∈ S)) (fun _ => Iff.rfl)]
  exact Equiv.prod_comp S.equivFin.symm (fun i => w (ω i))

lemma sum_take (S : Finset (Fin N)) (w : Ω → ℝ) (ω : Fin N → Ω) :
    ∑ i, w (take S ω i) = ∑ i ∈ S, w (ω i) := by
  rw [sum_subtype S (p := (· ∈ S)) (fun _ => Iff.rfl)]
  exact Equiv.sum_comp S.equivFin.symm (fun i => w (ω i))

variable [Fintype Ω]

lemma total_product (w : Ω → ℝ) (k : ℕ) :
    ∑ ω, prodPMF w k ω = (∑ x, w x)^k := (Fintype.sum_pow w k).symm

private lemma split_sum (S : Finset (Fin N)) (u v : Ω → ℝ) (E : (Fin S.card → Ω) → Prop) :
    finProb (fun ω => (∏ i ∈ S, u (ω i)) * ∏ i ∈ Sᶜ, v (ω i))
      (fun ω : Fin N → Ω => E (take S ω)) =
    finProb (prodPMF u S.card) E * (∑ x, v x)^(N-S.card) := by
  classical
  have hc : Sᶜ.card = N - S.card := by rw [Finset.card_compl, Fintype.card_fin]
  rw [← hc, ← total_product, finProb, finProb, sum_mul]
  simp_rw [mul_sum]
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (partition S)
  intro ω
  change (if E (take S ω) then _ else _) =
    (if E (take S ω) then prodPMF u _ (take S ω) else 0) * prodPMF v _ (take Sᶜ ω)
  rw [prod_take, prod_take, ite_mul, zero_mul]

variable [Fintype ι] [Fintype σ] [DecidableEq σ]

def yes (V : Finset σ) (w : ι × σ → ℝ) (x : ι × σ) : ℝ :=
  if x.2 ∈ V then w x else 0

def no (V : Finset σ) (w : ι × σ → ℝ) (x : ι × σ) : ℝ :=
  if x.2 ∈ V then 0 else w x

omit [Fintype ι] [Fintype σ] in
private lemma factor (S : Finset (Fin N)) (w : ι × σ → ℝ) (V : Finset σ)
    (ω : Fin N → ι × σ) :
    (∏ i ∈ S, yes V w (ω i)) * (∏ i ∈ Sᶜ, no V w (ω i)) =
      if passIndices V ω = S then prodPMF w N ω else 0 := by
  have hi (i) : i ∈ passIndices V ω ↔ (ω i).2 ∈ V := by simp [passIndices]
  split
  next hs =>
    simp_rw [yes, no, ← hi, hs]
    rw [prod_congr rfl (fun i h => ite_eq_left h), prod_congr (s₁ := Sᶜ) rfl
      (fun i h => ite_eq_right (mem_compl.mp h)), prod_mul_prod_compl]
    rfl
  next hs =>
    by_cases h : S ⊆ passIndices V ω
    · obtain ⟨i, h1, h2⟩ := not_subset.mp (show ¬passIndices V ω ⊆ S from
        fun h' => hs (Subset.antisymm h' h))
      rw [prod_eq_zero (s := Sᶜ) (mem_compl.mpr h2) (by simp [no, (hi i).mp h1]), mul_zero]
    · obtain ⟨i, h1, h2⟩ := not_subset.mp h
      rw [prod_eq_zero h1 (by simp [yes, ← hi, h2]), zero_mul]

/-- The probability for each pass pattern factors into the restricted product
on its passing indices and the total mass on the remaining coordinates. -/
lemma pass_law (w : ι × σ → ℝ) (V : Finset σ)
    (E : (S : Finset (Fin N)) → (Fin S.card → ι × σ) → Prop) :
    finProb (prodPMF w N) (fun ω => E (passIndices V ω) (take (passIndices V ω) ω)) =
    ∑ S : Finset (Fin N), finProb (prodPMF (yes V w) S.card) (E S) *
      (∑ x, no V w x)^(N-S.card) := by
  classical
  simp_rw [← split_sum, finProb, factor]
  rw [sum_comm (s := (univ : Finset (Finset (Fin N))))]
  apply sum_congr rfl
  intro ω _
  rw [sum_eq_single (passIndices V ω)]
  · simp
  · intro S _ hs
    simp [Ne.symm hs]
  · simp

end
end FoldSpaceDuality.Sampling

namespace FoldSpaceDuality.Sampling


variable {Ω : Type*} [Fintype Ω] {N : ℕ}

lemma prob_le {w : Ω → ℝ} (hw : ∀ i, 0 ≤ w i) {E F : Ω → Prop}
    (he : ∀ i, E i → F i) : finProb w E ≤ finProb w F := by
  unfold finProb
  apply sum_le_sum
  intro i _
  specialize he i
  split_ifs <;> first | exact le_rfl | exact hw i | tauto

lemma prob_total (w : Ω → ℝ) (hw : ∀ i, 0 ≤ w i) (k : ℕ)
    (P : (Fin k → Ω) → Prop) :
    finProb (prodPMF w k) P ≤ (∑ x, w x)^k := by
  rw [← total_product]
  apply sum_le_sum
  intro ω _
  split
  · exact le_rfl
  · exact prod_nonneg fun _ _ => hw _

lemma scaled_product (w : Ω → ℝ) (f : ℝ) (hf : f ≠ 0)
    (k : ℕ) (P : (Fin k → Ω) → Prop) :
    finProb (prodPMF w k) P = f^k * finProb (prodPMF (fun x => w x / f) k) P := by
  unfold finProb
  rw [mul_sum]
  apply sum_congr rfl
  intro ω _
  split
  · rw [prodPMF, prodPMF, prod_div_distrib, prod_const, card_univ, Fintype.card_fin,
      mul_div_cancel₀ _ (pow_ne_zero _ hf)]
  · rw [mul_zero]

private lemma total_patterns (N : ℕ) (f : ℝ) :
    ∑ S : Finset (Fin N), f^S.card * (1-f)^(N-S.card) = 1 := by
  simpa only [add_comm f (1-f),
    sub_add_cancel, prod_const, card_univ, Fintype.card_fin, one_pow, Finset.card_compl]
    using (Fintype.prod_add (fun _ : Fin N => f) (fun _ => 1-f)).symm

private lemma sum_patterns (N : ℕ) (g : ℕ → ℝ) :
    ∑ S : Finset (Fin N), g S.card =
      ∑ k : Fin (N+1), (Nat.choose N k.val : ℝ) * g k.val := by
  rw [← powerset_univ, sum_powerset, card_univ, Fintype.card_fin,
    Fin.sum_univ_eq_sum_range (fun k => (Nat.choose N k : ℝ) * g k)]
  apply sum_congr rfl
  intro k _
  rw [sum_powersetCard, nsmul_eq_mul, card_univ, Fintype.card_fin]

lemma weight_patterns (hN : 0 < N) (f δ : ℝ) (hf : 0 ≤ f) (hf' : f ≤ 1)
    (hδ : 0 < δ) (hδ' : δ < 1) (hclop : ∀ (N : ℕ), 0 < N → ∀ (p δ : ℝ), 0 ≤ p → p ≤ 1 → 0 < δ → δ < 1 →
      (∑ k : Fin (N + 1),
        if p < clopperPearsonLCB k.1 N δ then
          (Nat.choose N k.1 : ℝ) * p ^ k.1 * (1 - p) ^ (N - k.1)
        else 0) ≤ δ)
    (P : Finset (Fin N) → ℝ) (hP : ∀ S, P S ≤ f^S.card)
    (hgood : ∀ S, clopperPearsonLCB S.card N δ ≤ f → P S ≤ f^S.card * δ) :
    ∑ S : Finset (Fin N), P S * (1-f)^(N-S.card) ≤ δ + δ := by
  let g := fun k => if f < clopperPearsonLCB k N δ then f^k * (1-f)^(N-k) else 0
  have hbad : ∑ S : Finset (Fin N), g S.card ≤ δ := by
    rw [sum_patterns]
    refine le_trans (le_of_eq ?_) (hclop N hN f δ hf hf' hδ hδ')
    apply sum_congr rfl
    intro k _
    dsimp [g]
    split <;> ring
  calc
    _ ≤ ∑ S : Finset (Fin N), (g S.card + (f^S.card * (1-f)^(N-S.card)) * δ) := by
      apply sum_le_sum
      intro S _
      have h0 := pow_nonneg (sub_nonneg.mpr hf') (N-S.card)
      dsimp [g]
      split
      next h =>
        exact (mul_le_mul_of_nonneg_right (hP S) h0).trans
          (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (pow_nonneg hf _) h0) hδ.le))
      next h =>
        rw [zero_add, mul_right_comm (f^S.card)]
        exact mul_le_mul_of_nonneg_right (hgood S (le_of_not_gt h)) h0
    _ ≤ _ := by rw [sum_add_distrib, ← sum_mul, total_patterns, one_mul]; exact add_le_add_left hbad _

end FoldSpaceDuality.Sampling

namespace FoldSpaceDuality.Sampling


open Filter Topology

lemma positive_limit {k N : ℕ} (hk : 0 < k) (hk' : k ≤ N)
    {δ : ℝ} (hδ : 0 < δ) : 0 < clopperPearsonLCB k N δ := by
  have h0 : binomUpperTail N k 0 = 0 := by
    apply sum_eq_zero
    intro j hj
    simp [zero_pow (hk.trans_le (mem_Icc.mp hj).1).ne']
  have hc : Continuous (binomUpperTail N k) := by unfold binomUpperTail; fun_prop
  have htail : ∀ᶠ p in 𝓝[>] (0 : ℝ), binomUpperTail N k p < δ :=
    (hc.continuousWithinAt.eventually (gt_mem_nhds (show binomUpperTail N k 0 < δ by rwa [h0])))
  have hi : ∀ᶠ p in 𝓝[>] (0 : ℝ), p ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨p, hp, h⟩ := (hi.and htail).exists
  rw [clopperPearsonLCB, ite_eq_right (by omega : ¬ (k = 0 ∨ N < k))]
  exact lt_of_lt_of_le hp.1 (le_csSup ⟨1, fun _ hx => hx.2.1⟩ ⟨hp.1.le, hp.2.le, h.le⟩)

variable {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq σ] {N : ℕ}

lemma norm_yes (w : ι × σ → ℝ) (hw : IsPMF w) (V : Finset σ)
    (f : ℝ) (hf : ∑ i, yes V w i = f) (hf0 : 0 < f) :
    IsPMF (fun x => yes V w x / f) := by
  refine ⟨fun x => div_nonneg ?_ hf0.le, ?_⟩
  · unfold yes
    split
    · exact hw.1 x
    · exact le_rfl
  · rw [← Finset.sum_div, hf, div_self hf0.ne']

/-- Integrate a failure bound for the accepted observations against the
pass-pattern law. The count failure costs at most another δ. -/
lemma transfer (hN : 0 < N) (w : ι × σ → ℝ) (hw : IsPMF w) (V : Finset σ)
    (f δ : ℝ) (hf : ∑ i, yes V w i = f) (hδ : 0 < δ) (hδ' : δ < 1)
    (hclop : ∀ (N : ℕ), 0 < N → ∀ (p δ : ℝ), 0 ≤ p → p ≤ 1 → 0 < δ → δ < 1 →
      (∑ k : Fin (N + 1),
        if p < clopperPearsonLCB k.1 N δ then
          (Nat.choose N k.1 : ℝ) * p ^ k.1 * (1 - p) ^ (N - k.1)
        else 0) ≤ δ)
    (d : ℕ) (hd : 0 < d) (P : (k : ℕ) → (Fin k → ι × σ) → Prop)
    (hsmall : ∀ k, k < d → ∀ x, ¬P k x)
    (hpass : 0 < f → ∀ k, d ≤ k → k ≤ N → clopperPearsonLCB k N δ ≤ f →
      finProb (prodPMF (fun x => yes V w x / f) k) (P k) ≤ δ) :
    finProb (prodPMF w N) (fun ω => P (passIndices V ω).card (take (passIndices V ω) ω))
      ≤ δ + δ := by
  have hyes (i) : 0 ≤ yes V w i := by unfold yes; split; exact hw.1 _; exact le_rfl
  have hno (i) : 0 ≤ no V w i := by unfold no; split; exact le_rfl; exact hw.1 _
  have hn : ∑ i, no V w i = 1-f := by
    rw [eq_sub_iff_add_eq, ← hf, ← sum_add_distrib, ← hw.2]
    exact sum_congr rfl fun i _ => by simp [no, yes]; split <;> simp
  have hf0 : 0 ≤ f := hf ▸ sum_nonneg (fun i _ => hyes i)
  have hf1 : f ≤ 1 := sub_nonneg.mp (hn ▸ sum_nonneg (fun i _ => hno i))
  rw [pass_law w V (fun S => P S.card), hn]
  apply weight_patterns hN f δ hf0 hf1 hδ hδ' hclop
  · intro S
    rw [← hf]
    exact prob_total _ hyes _ _
  intro S hc
  by_cases hs : S.card < d
  · simp only [finProb, hsmall _ hs, ite_false, sum_const_zero]
    exact mul_nonneg (pow_nonneg hf0 _) hδ.le
  have hsd := le_of_not_gt hs
  have hnS : S.card ≤ N := by simpa using card_le_univ S
  have hfpos := lt_of_lt_of_le (positive_limit (hd.trans_le hsd) hnS hδ) hc
  rw [scaled_product _ f hfpos.ne']
  exact mul_le_mul_of_nonneg_left (hpass hfpos _ hsd hnS hc) (pow_nonneg hf0 _)

end FoldSpaceDuality.Sampling

namespace FoldSpaceDuality.Sampling


variable {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq σ] {N : ℕ}

omit [DecidableEq σ] in
lemma joint_pmf {p : ι → ℝ} {q : ι → σ → ℝ} (hp : IsPMF p) (hq : IsCondPMF q) :
    IsPMF (jointPMF p q) := by
  refine ⟨fun x => mul_nonneg (hp.1 _) ((hq x.1).1 _), ?_⟩
  rw [Fintype.sum_prod_type]
  simp_rw [jointPMF, ← mul_sum, fun i => (hq i).2, mul_one, hp.2]

lemma yes_mass (p : ι → ℝ) (q : ι → σ → ℝ) (V : Finset σ) :
    ∑ x, yes V (jointPMF p q) x = marginalAccept p q V := by
  rw [Fintype.sum_prod_type]
  simp_rw [yes, jointPMF, ← sum_filter, filter_mem_eq_inter, univ_inter, ← mul_sum]
  rfl

omit [Fintype ι] [DecidableEq σ] in
lemma truncated_range {q : ι → σ → ℝ} (hq : IsCondPMF q)
    (L : ℕ) {M : ℝ} (hM : 0 < M) (x : ι × σ) :
    0 ≤ truncSurprisal L q M x ∧ truncSurprisal L q M x ≤ M := by
  have h1 : q x.1 x.2 ≤ 1 := by
    rw [← (hq x.1).2]
    exact single_le_sum (fun i _ => (hq x.1).1 i) (mem_univ _)
  have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold truncSurprisal log2
  exact ⟨le_min (div_nonneg (neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
    (Real.log_nonpos ((hq x.1).1 x.2) h1) ht.le)) (Nat.cast_nonneg _)) hM.le,
    min_le_right _ _⟩

lemma truncated_expect {p : ι → ℝ} {q : ι → σ → ℝ} (V : Finset σ) (L : ℕ)
    (hp : IsPMF p) (hq : IsCondPMF q) (M : ℝ) (hf : 0 < marginalAccept p q V) :
    finExpect (fun x => yes V (jointPMF p q) x / marginalAccept p q V) (truncSurprisal L q M)
      ≤ condExpectedSurprisal p q V / L := by
  calc
    _ ≤ ∑ x, yes V (jointPMF p q) x / marginalAccept p q V *
        (-log2 (q x.1 x.2) / (L : ℝ)) := by
      apply sum_le_sum
      intro x _
      have h0 : 0 ≤ yes V (jointPMF p q) x := by
        unfold yes
        split
        · exact (joint_pmf hp hq).1 x
        · exact le_rfl
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) (div_nonneg h0 hf.le)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      unfold condExpectedSurprisal
      simp_rw [yes, jointPMF, ite_div, zero_div, ite_mul, zero_mul,
        ← sum_filter, filter_mem_eq_inter, univ_inter, mul_sum, Finset.sum_div]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro i _
      ring

omit [Fintype ι] [Fintype σ] in
lemma sample_mean_eq (V : Finset σ) (Z : ι × σ → ℝ) (ω : Fin N → ι × σ) :
    passingMean V Z ω = sampleMean (Z ∘ take (passIndices V ω) ω) := by
  simp only [passingMean, sampleMean, Function.comp_apply, sum_take]

omit [Fintype ι] [Fintype σ] in
lemma sample_var_eq (V : Finset σ) (Z : ι × σ → ℝ) (ω : Fin N → ι × σ) :
    passingVar V Z ω = sampleVar (Z ∘ take (passIndices V ω) ω) := by
  simp only [passingVar, sampleVar, Function.comp_apply, sample_mean_eq]
  rw [sum_take (passIndices V ω) (fun x => (Z x - sampleMean (Z ∘ take (passIndices V ω) ω))^2) ω]

variable {α : Type*} [Fintype α] {L : ℕ}

lemma cdes_nonneg (V : Finset (Fin L → α)) (hL : 0 < L) : 0 ≤ cDes L V := by
  rcases V.eq_empty_or_nonempty with h | h
  · simp [h, cDes, log2]
  exact (capacity_range hL V h).1

lemma cdes_floor (V : Finset (Fin L → α)) (hL : 0 < L) :
    max 0 (cDesEReal L V) = (cDes L V : EReal) := by
  rcases V.eq_empty_or_nonempty with h | h
  · simp [h, cDesEReal, cDes, log2]
  rw [cDesEReal, ite_eq_left h, max_eq_right]
  exact_mod_cast cdes_nonneg V hL

lemma combine [DecidableEq α] (hL : 0 < L) {p : ι → ℝ} {q : ι → (Fin L → α) → ℝ}
    {V : Finset (Fin L → α)} (hp : IsPMF p) (hq : IsCondPMF q)
    (M : ℝ) (hf : 0 < marginalAccept p q V) {c : ℝ} (hc : 0 < c)
    (hcf : c ≤ marginalAccept p q V) {x b : ℝ}
    (he : x - finExpect (fun i => yes V (jointPMF p q) i / marginalAccept p q V)
      (truncSurprisal L q M) ≤ b) :
    max 0 (x - b + log2 c / (L : ℝ)) ≤ cDes L V := by
  have h1 := truncated_expect V L hp hq M hf
  have h2 := (thm_1_gibbs_lower_bound_proof hL p q V hp hq hf).1
  rw [gibbsBound, add_div] at h2
  apply max_le (cdes_nonneg V hL)
  refine le_trans (add_le_add (le_trans (sub_le_comm.mp he) h1) ?_) h2
  exact div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (Real.log_le_log hc hcf) (Real.log_pos (by norm_num : (1:ℝ) < 2)).le)
    (Nat.cast_nonneg _)

end FoldSpaceDuality.Sampling

namespace FoldSpaceDuality


open Sampling

private lemma tail_to_confidence {Ω : Type*} [Fintype Ω] {N : ℕ}
    {w : Ω → ℝ} (hw : IsPMF w)
    {E : (Fin N → Ω) → Prop} {cl : ℝ}
    (h : finProb (prodPMF w N) (fun x => ¬ E x) ≤ cl/2 + cl/2) :
    1 - cl ≤ finProb (prodPMF w N) E := by
  have ht : finProb (prodPMF w N) E + finProb (prodPMF w N) (fun x => ¬ E x) = 1 := by
    rw [finProb, finProb, ← sum_add_distrib]
    calc
      _ = ∑ ω, prodPMF w N ω := by
        apply sum_congr rfl
        intro ω _
        split_ifs <;> simp_all only [zero_add, add_zero]
      _ = 1 := by rw [total_product, hw.2, one_pow]
  linarith

/-- Conditioning on all passing indices gives a product law, so the
fixed-size deviation bound costs only one half-level after integration. -/
theorem confidence_of_tail {γ α : Type*} [Fintype γ] [Fintype α] [DecidableEq α]
    {L N : ℕ} (hL : 0 < L) (hN : 0 < N)
    (p : γ → ℝ) (q : γ → (Fin L → α) → ℝ) (V : Finset (Fin L → α))
    (hp : IsPMF p) (hq : IsCondPMF q)
    (M cl : ℝ) (hM : 0 < M) (hcl0 : 0 < cl) (hcl1 : cl ≤ 1)
    (hclop : ∀ (N : ℕ), 0 < N → ∀ (p δ : ℝ), 0 ≤ p → p ≤ 1 → 0 < δ → δ < 1 →
      (∑ k : Fin (N + 1),
        if p < clopperPearsonLCB k.1 N δ then
          (Nat.choose N k.1 : ℝ) * p ^ k.1 * (1 - p) ^ (N - k.1)
        else 0) ≤ δ)
    (d : ℕ) (hd : 0 < d) (pen : ℕ → ℝ → ℝ)
    (score : (Fin N → γ × (Fin L → α)) → ℝ)
    (hscore : ∀ ω, score ω =
      if passCount V ω < d then 0 else
        max 0 (passingMean V (truncSurprisal L q M) ω -
          pen (passCount V ω) (passingVar V (truncSurprisal L q M) ω) +
          log2 (clopperPearsonLCB (passCount V ω) N (cl / 2)) / (L : ℝ)))
    (htail : ∀ (μ : γ × (Fin L → α) → ℝ), IsPMF μ →
      ∀ (Z : γ × (Fin L → α) → ℝ), (∀ x, 0 ≤ Z x ∧ Z x ≤ M) →
      ∀ k : ℕ, d ≤ k → finProb (prodPMF μ k) (fun ω =>
        sampleMean (fun i => Z (ω i)) - finExpect μ Z >
          pen k (sampleVar (fun i => Z (ω i)))) ≤ cl / 2) :
    1 - cl ≤ finProb (prodPMF (jointPMF p q) N)
      (fun ω => ((score ω : ℝ) : EReal) ≤ max 0 (cDesEReal L V)) ∧
    (V.Nonempty → 1 - cl ≤ finProb (prodPMF (jointPMF p q) N)
      (fun ω => score ω ≤ cDes L V)) ∧
    (∀ ω : Fin N → γ × (Fin L → α), 1 ≤ passCount V ω → V.Nonempty) := by
  let w := jointPMF p q
  let f := marginalAccept p q V
  let Z := truncSurprisal L q M
  let bad := fun (k : ℕ) (x : Fin k → γ × (Fin L → α)) =>
    ¬ (if k < d then (0 : ℝ) else
          max 0 (sampleMean (Z ∘ x) - pen k (sampleVar (Z ∘ x)) +
            log2 (clopperPearsonLCB k N (cl / 2)) / (L : ℝ))) ≤ cDes L V
  have hw : IsPMF w := joint_pmf hp hq
  have hf : ∑ i, yes V w i = f := yes_mass p q V
  have hδ : 0 < cl / 2 := by linarith
  have hsmall (k) (h : k < d) (x) : ¬ bad k x := by
    simp [bad, h, cdes_nonneg V hL]
  have hpass (hf0 : 0 < f) (k : ℕ) (hk : d ≤ k) (hk' : k ≤ N)
      (hc : clopperPearsonLCB k N (cl / 2) ≤ f) :
      finProb (prodPMF (fun i => yes V w i / f) k) (bad k) ≤ cl/2 := by
    have hu := norm_yes w hw V f hf hf0
    refine le_trans (prob_le (fun x => prod_nonneg fun i _ => hu.1 (x i)) ?_)
      (htail _ hu Z (truncated_range hq L hM) k hk)
    intro x hbad
    by_contra! h
    apply hbad
    rw [ite_eq_right (not_lt.mpr hk)]
    exact combine hL hp hq M hf0 (positive_limit (hd.trans_le hk) hk' hδ) hc h
  have hb := transfer hN w hw V f (cl/2) hf hδ (by linarith) hclop d hd bad hsmall hpass
  have hgood : 1 - cl ≤ finProb (prodPMF w N) (fun ω => score ω ≤ cDes L V) := by
    apply tail_to_confidence hw
    simp_rw [hscore, passCount, sample_mean_eq, sample_var_eq]
    exact hb
  refine ⟨?_, fun _ => hgood, ?_⟩
  · simpa only [cdes_floor V hL, EReal.coe_le_coe_iff] using hgood
  · intro ω hω
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < (passIndices V ω).card from hω)
    exact ⟨(ω i).2, (mem_filter.mp hi).2⟩

theorem thm_2_maurer_pontil_lcb_of {γ α : Type*} [Fintype γ] [Fintype α] [DecidableEq α]
    (hclop : ∀ (N : ℕ), 0 < N → ∀ (p δ : ℝ), 0 ≤ p → p ≤ 1 → 0 < δ → δ < 1 →
      (∑ k : Fin (N + 1),
        if p < clopperPearsonLCB k.1 N δ then
          (Nat.choose N k.1 : ℝ) * p ^ k.1 * (1 - p) ^ (N - k.1)
        else 0) ≤ δ)
    {L N : ℕ} (hL : 0 < L) (hN : 0 < N)
    (p : γ → ℝ) (q : γ → (Fin L → α) → ℝ) (V : Finset (Fin L → α))
    (hp : IsPMF p) (hq : IsCondPMF q)
    (M cl : ℝ) (hM : 0 < M) (hcl0 : 0 < cl) (hcl1 : cl ≤ 1) :
    1 - cl ≤ finProb (prodPMF (jointPMF p q) N)
      (fun ω => ((cLCB_MP L q V M cl ω : ℝ) : EReal) ≤ max 0 (cDesEReal L V)) ∧
    (V.Nonempty → 1 - cl ≤ finProb (prodPMF (jointPMF p q) N)
      (fun ω => cLCB_MP L q V M cl ω ≤ cDes L V)) ∧
    (∀ ω : Fin N → γ × (Fin L → α), 1 ≤ passCount V ω → V.Nonempty) := by
  let pen := fun (k : ℕ) (v : ℝ) => Real.sqrt (2 * v * Real.log (4 / cl) / (k : ℝ)) +
    7 * M * Real.log (4 / cl) / (3 * ((k - 1 : ℕ) : ℝ))
  apply confidence_of_tail hL hN p q V hp hq M cl hM hcl0 hcl1 hclop 2
    (by decide) pen (fun ω => cLCB_MP L q V M cl ω)
  · intro ω
    simp only [cLCB_MP, pen, Nat.lt_succ_iff, sub_add_eq_sub_sub]
  · intro μ hμ Z hZ k hk
    have h := maurer_pontil_empirical_bernstein_proof μ hμ Z M (cl/2) hM hZ
      (by linarith) (by linarith) k hk
    rw [show (2 : ℝ) / (cl/2) = 4 / cl by ring] at h
    exact h

end FoldSpaceDuality
