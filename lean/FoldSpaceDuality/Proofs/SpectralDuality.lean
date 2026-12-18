-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FoldSpaceDuality.Defs.Spectral
public import FoldSpaceDuality.Defs.FiniteSample
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proofs for Proposition 1 and the Section 4 contact-matrix log-determinant
-/

@[expose] public section

namespace FoldSpaceDuality

open Filter Topology
open scoped BigOperators

/-! ## Part 1: Boltzmann entropy derivative and small-β expansion -/

private lemma boltzmannZ_pos {α : Type*} [Fintype α] [Nonempty α] (g : α → ℝ) (β : ℝ) :
    0 < boltzmannZ g β := by
  unfold boltzmannZ
  obtain ⟨a₀⟩ := ‹Nonempty α›
  exact Finset.sum_pos (fun a _ => Real.exp_pos _) ⟨a₀, Finset.mem_univ a₀⟩

private lemma boltzmannProb_pos {α : Type*} [Fintype α] [Nonempty α]
    (g : α → ℝ) (β : ℝ) (a : α) : 0 < boltzmannProb g β a :=
  div_pos (Real.exp_pos _) (boltzmannZ_pos g β)

private lemma sum_boltzmannProb {α : Type*} [Fintype α] [Nonempty α] (g : α → ℝ) (β : ℝ) :
    ∑ a : α, boltzmannProb g β a = 1 := by
  unfold boltzmannProb
  rw [← Finset.sum_div, ← boltzmannZ, div_self (boltzmannZ_pos g β).ne']

private lemma boltzmannVar_nonneg {α : Type*} [Fintype α] [Nonempty α] (g : α → ℝ) (β : ℝ) :
    0 ≤ boltzmannVar g β := by
  unfold boltzmannVar
  exact Finset.sum_nonneg fun a _ => mul_nonneg (boltzmannProb_pos g β a).le (sq_nonneg _)

private lemma boltzmannEntropy_eq {α : Type*} [Fintype α] [Nonempty α] (g : α → ℝ) (β : ℝ) :
    boltzmannEntropy g β = (Real.log (boltzmannZ g β) - β * boltzmannMean g β) / Real.log 2 := by
  unfold boltzmannEntropy log2 boltzmannMean
  have hZ : boltzmannZ g β ≠ 0 := (boltzmannZ_pos g β).ne'
  have hsum : ∑ a : α, boltzmannProb g β a * (Real.log (boltzmannProb g β a) / Real.log 2) =
      (∑ a : α, boltzmannProb g β a * (β * g a - Real.log (boltzmannZ g β))) / Real.log 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold boltzmannProb
    rw [Real.log_div (Real.exp_pos _).ne' hZ, Real.log_exp]
    ring
  rw [hsum]
  have hsplit : ∑ a : α, boltzmannProb g β a * (β * g a - Real.log (boltzmannZ g β)) =
      β * (∑ a : α, boltzmannProb g β a * g a) - Real.log (boltzmannZ g β) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_boltzmannProb, one_mul]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [hsplit]
  ring

private lemma hasDerivAt_boltzmannZ {α : Type*} [Fintype α] (g : α → ℝ) (β : ℝ) :
    HasDerivAt (boltzmannZ g) (∑ a : α, g a * Real.exp (β * g a)) β := by
  unfold boltzmannZ
  have hterm : ∀ a ∈ (Finset.univ : Finset α),
      HasDerivAt (fun t => Real.exp (t * g a)) (g a * Real.exp (β * g a)) β := by
    intro a _
    have h1 : HasDerivAt (fun t : ℝ => t * g a) (1 * g a) β :=
      (hasDerivAt_id β).mul_const (g a)
    simpa [mul_comm] using h1.exp
  exact HasDerivAt.fun_sum hterm

private lemma hasDerivAt_boltzmannNum {α : Type*} [Fintype α] (g : α → ℝ) (β : ℝ) :
    HasDerivAt (fun t => ∑ a : α, Real.exp (t * g a) * g a)
      (∑ a : α, g a ^ 2 * Real.exp (β * g a)) β := by
  have hterm : ∀ a ∈ (Finset.univ : Finset α),
      HasDerivAt (fun t => Real.exp (t * g a) * g a) (g a ^ 2 * Real.exp (β * g a)) β := by
    intro a _
    have h1 : HasDerivAt (fun t : ℝ => t * g a) (1 * g a) β :=
      (hasDerivAt_id β).mul_const (g a)
    have h2 := (h1.exp).mul_const (g a)
    convert h2 using 1
    ring
  exact HasDerivAt.fun_sum hterm

private lemma boltzmannVar_eq_second_sub_sq {α : Type*} [Fintype α] [Nonempty α]
    (g : α → ℝ) (β : ℝ) :
    boltzmannVar g β = (∑ a : α, boltzmannProb g β a * g a ^ 2) - (boltzmannMean g β) ^ 2 := by
  unfold boltzmannVar
  have h : ∑ a : α, boltzmannProb g β a * (g a - boltzmannMean g β) ^ 2 =
      (∑ a : α, boltzmannProb g β a * g a ^ 2) -
      2 * boltzmannMean g β * (∑ a : α, boltzmannProb g β a * g a) +
      (boltzmannMean g β) ^ 2 * (∑ a : α, boltzmannProb g β a) := by
    have h1 : ∀ a : α, boltzmannProb g β a * (g a - boltzmannMean g β) ^ 2 =
        boltzmannProb g β a * g a ^ 2 -
        2 * boltzmannMean g β * (boltzmannProb g β a * g a) +
        (boltzmannMean g β) ^ 2 * boltzmannProb g β a := fun a => by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [h, sum_boltzmannProb]
  change (∑ a : α, boltzmannProb g β a * g a ^ 2) -
      2 * boltzmannMean g β * boltzmannMean g β + (boltzmannMean g β) ^ 2 * 1 = _
  ring

private lemma hasDerivAt_boltzmannMean {α : Type*} [Fintype α] [Nonempty α]
    (g : α → ℝ) (β : ℝ) :
    HasDerivAt (boltzmannMean g) (boltzmannVar g β) β := by
  have hfun : boltzmannMean g = fun t => (∑ a : α, Real.exp (t * g a) * g a) / boltzmannZ g t := by
    ext t
    unfold boltzmannMean boltzmannProb
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [hfun]
  have hZpos := boltzmannZ_pos g β
  have hq := (hasDerivAt_boltzmannNum g β).div (hasDerivAt_boltzmannZ g β) hZpos.ne'
  convert hq using 1
  rw [boltzmannVar_eq_second_sub_sq]
  unfold boltzmannMean boltzmannProb
  have h1 : ∑ a : α, Real.exp (β * g a) / boltzmannZ g β * g a ^ 2 =
      (∑ a : α, g a ^ 2 * Real.exp (β * g a)) / boltzmannZ g β := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => by ring
  have h2 : ∑ a : α, Real.exp (β * g a) / boltzmannZ g β * g a =
      (∑ a : α, g a * Real.exp (β * g a)) / boltzmannZ g β := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => by ring
  have h3 : ∑ a : α, Real.exp (β * g a) * g a = ∑ a : α, g a * Real.exp (β * g a) :=
    Finset.sum_congr rfl fun a _ => mul_comm _ _
  rw [h1, h2, h3]
  have hZne : boltzmannZ g β ≠ 0 := hZpos.ne'
  field_simp [hZne]
  have hcomm : ∑ x : α, g x ^ 2 * Real.exp (g x * β) = ∑ x : α, g x ^ 2 * Real.exp (β * g x) :=
    Finset.sum_congr rfl fun x _ => by rw [mul_comm (g x) β]
  rw [hcomm]
  ring

theorem prop_1_boltzmann_entropy_deriv_proof {α : Type*} [Fintype α] [Nonempty α]
    (g : α → ℝ) :
    (∀ β : ℝ, HasDerivAt (boltzmannEntropy g) (-(β / Real.log 2) * boltzmannVar g β) β) ∧
    (∀ β : ℝ, 0 ≤ β → -(β / Real.log 2) * boltzmannVar g β ≤ 0) ∧
    AntitoneOn (boltzmannEntropy g) (Set.Ici 0) := by
  have hderiv : ∀ β : ℝ,
      HasDerivAt (boltzmannEntropy g) (-(β / Real.log 2) * boltzmannVar g β) β := by
    intro β
    have hfun : boltzmannEntropy g =
        fun t => (Real.log (boltzmannZ g t) - t * boltzmannMean g t) / Real.log 2 := by
      ext t; exact boltzmannEntropy_eq g t
    rw [hfun]
    have hZpos := boltzmannZ_pos g β
    have hlog : HasDerivAt (fun t => Real.log (boltzmannZ g t))
        ((∑ a : α, g a * Real.exp (β * g a)) / boltzmannZ g β) β :=
      (hasDerivAt_boltzmannZ g β).log hZpos.ne'
    have hmul : HasDerivAt (fun t => t * boltzmannMean g t)
        (1 * boltzmannMean g β + β * boltzmannVar g β) β :=
      (hasDerivAt_id β).mul (hasDerivAt_boltzmannMean g β)
    have hsub := (hlog.sub hmul).div_const (Real.log 2)
    convert hsub using 1
    have hmean : boltzmannMean g β = (∑ a : α, g a * Real.exp (β * g a)) / boltzmannZ g β := by
      unfold boltzmannMean boltzmannProb
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hmean]
    ring
  have hnonpos : ∀ β : ℝ, 0 ≤ β → -(β / Real.log 2) * boltzmannVar g β ≤ 0 := by
    intro β hβ
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hv := boltzmannVar_nonneg g β
    have hpos : 0 ≤ (β / Real.log 2) * boltzmannVar g β :=
      mul_nonneg (div_nonneg hβ hlog2.le) hv
    linarith
  have hanti : AntitoneOn (boltzmannEntropy g) (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact (Differentiable.continuous (fun β => (hderiv β).differentiableAt)).continuousOn
    · exact fun β _ => (hderiv β).differentiableAt.differentiableWithinAt
    · intro β hβ
      rw [(hderiv β).deriv]
      exact hnonpos β (le_of_lt (by simpa [interior_Ici] using hβ))
  exact ⟨hderiv, hnonpos, hanti⟩

private lemma boltzmannZ_zero {α : Type*} [Fintype α] (g : α → ℝ) :
    boltzmannZ g 0 = (Fintype.card α : ℝ) := by
  simp [boltzmannZ]

private lemma boltzmannProb_zero {α : Type*} [Fintype α] (g : α → ℝ) (a : α) :
    boltzmannProb g 0 a = 1 / (Fintype.card α : ℝ) := by
  simp [boltzmannProb, boltzmannZ_zero]

private lemma boltzmannMean_zero {α : Type*} [Fintype α] (g : α → ℝ) :
    boltzmannMean g 0 = unifMean g := by
  unfold boltzmannMean unifMean
  simp_rw [boltzmannProb_zero, one_div_mul_eq_div, ← Finset.sum_div]

private lemma boltzmannVar_zero {α : Type*} [Fintype α] (g : α → ℝ) :
    boltzmannVar g 0 = unifVar g := by
  unfold boltzmannVar unifVar unifCov unifMean
  simp_rw [boltzmannProb_zero, boltzmannMean_zero, one_div_mul_eq_div, ← Finset.sum_div, sq]
  rfl

private lemma boltzmannEntropy_zero {α : Type*} [Fintype α] [Nonempty α] (g : α → ℝ) :
    boltzmannEntropy g 0 = log2 (Fintype.card α : ℝ) := by
  rw [boltzmannEntropy_eq, boltzmannZ_zero]
  simp [log2]

private lemma differentiable_boltzmannVar {α : Type*} [Fintype α] [Nonempty α] (g : α → ℝ) :
    Differentiable ℝ (boltzmannVar g) := by
  have hfun : boltzmannVar g = fun β =>
      (∑ a : α, Real.exp (β * g a) * g a ^ 2) / boltzmannZ g β - (boltzmannMean g β) ^ 2 := by
    ext β
    rw [boltzmannVar_eq_second_sub_sq]
    congr 1
    unfold boltzmannProb
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [hfun]
  have h1 : Differentiable ℝ (fun β => ∑ a : α, Real.exp (β * g a) * g a ^ 2) := by
    intro β
    exact DifferentiableAt.fun_sum fun a _ =>
      (((differentiableAt_id.mul_const (g a)).exp).mul_const (g a ^ 2))
  have hZ : Differentiable ℝ (boltzmannZ g) := fun β => (hasDerivAt_boltzmannZ g β).differentiableAt
  have hm : Differentiable ℝ (boltzmannMean g) :=
    fun β => (hasDerivAt_boltzmannMean g β).differentiableAt
  exact (h1.div hZ (fun β => (boltzmannZ_pos g β).ne')).sub (hm.pow 2)

theorem prop_1_small_beta_expansion_proof {α : Type*} [Fintype α] [Nonempty α]
    (g : α → ℝ) :
    (fun β : ℝ =>
      boltzmannEntropy g β - (log2 (Fintype.card α : ℝ) - β ^ 2 / (2 * Real.log 2) * unifVar g))
      =O[nhds (0 : ℝ)] (fun β : ℝ => β ^ 3) := by
  set R : ℝ → ℝ := fun β =>
    boltzmannEntropy g β - (log2 (Fintype.card α : ℝ) - β ^ 2 / (2 * Real.log 2) * unifVar g)
  have hR0 : R 0 = 0 := by simp [R, boltzmannEntropy_zero]
  have hHderiv := (prop_1_boltzmann_entropy_deriv_proof g).1
  have hRderiv : ∀ β : ℝ,
      HasDerivAt R (-(β / Real.log 2) * (boltzmannVar g β - unifVar g)) β := by
    intro β
    have hquad : HasDerivAt (fun t : ℝ => log2 (Fintype.card α : ℝ) -
        t ^ 2 / (2 * Real.log 2) * unifVar g) (-(β / Real.log 2) * unifVar g) β := by
      have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * β ^ (2 - 1)) β := hasDerivAt_pow 2 β
      have h2 := ((h1.div_const (2 * Real.log 2)).mul_const (unifVar g))
      have h3 := (hasDerivAt_const β (log2 (Fintype.card α : ℝ))).sub h2
      convert h3 using 1
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      field_simp [hlog2]
      ring
    have hsub := (hHderiv β).sub hquad
    convert hsub using 1
    ring
  have hv_diff : HasDerivAt (boltzmannVar g) (deriv (boltzmannVar g) 0) 0 :=
    (differentiable_boltzmannVar g 0).hasDerivAt
  have hv_bigO : (fun β => boltzmannVar g β - unifVar g) =O[nhds (0 : ℝ)] (fun β => β) := by
    simpa [boltzmannVar_zero, sub_zero] using hv_diff.isBigO_sub
  rw [Asymptotics.isBigO_iff] at hv_bigO ⊢
  obtain ⟨C, hC⟩ := hv_bigO
  obtain ⟨δ, hδpos, hδball⟩ := Metric.eventually_nhds_iff.mp hC
  refine ⟨max C 0 / Real.log 2, ?_⟩
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδpos, fun β hβ => ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC0 : 0 ≤ max C 0 := le_max_right C 0
  have hR'bound : ∀ t : ℝ, |t| ≤ |β| →
      |-(t / Real.log 2) * (boltzmannVar g t - unifVar g)| ≤ (max C 0 / Real.log 2) * β ^ 2 := by
    intro t ht
    have htδ : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero]
      exact lt_of_le_of_lt ht (by simpa [Real.dist_eq] using hβ)
    have hv_t : |boltzmannVar g t - unifVar g| ≤ max C 0 * |t| := by
      have h := hδball htδ
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
      exact le_trans h (mul_le_mul_of_nonneg_right (le_max_left C 0) (abs_nonneg t))
    rw [abs_mul, abs_neg, abs_div, abs_of_pos hlog2]
    have hstep1 : |t| / Real.log 2 * |boltzmannVar g t - unifVar g| ≤
        |t| / Real.log 2 * (max C 0 * |t|) :=
      mul_le_mul_of_nonneg_left hv_t (div_nonneg (abs_nonneg t) hlog2.le)
    have hstep2 : |t| / Real.log 2 * (max C 0 * |t|) = (max C 0 / Real.log 2) * t ^ 2 := by
      rw [← sq_abs t]; ring
    have ht2 : t ^ 2 ≤ β ^ 2 := by
      rw [← sq_abs t, ← sq_abs β]
      exact pow_le_pow_left₀ (abs_nonneg t) ht 2
    exact le_trans hstep1 (hstep2 ▸ mul_le_mul_of_nonneg_left ht2 (div_nonneg hC0 hlog2.le))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  rcases lt_trichotomy β 0 with hβlt | rfl | hβgt
  · have hmvt := exists_hasDerivAt_eq_slope R (fun t => -(t / Real.log 2) * (boltzmannVar g t - unifVar g))
      hβlt (fun t _ => (hRderiv t).continuousAt.continuousWithinAt) (fun t _ => hRderiv t)
    obtain ⟨c, ⟨hβc, hc0⟩, hslope⟩ := hmvt
    have hcabs : |c| ≤ |β| := by
      rw [abs_of_neg (lt_trans hβc hc0 |>.trans_le (le_refl 0) |>.trans_eq rfl |> fun _ => hc0),
          abs_of_neg hβlt]
      linarith
    have hRβ : |R β| = |-(c / Real.log 2) * (boltzmannVar g c - unifVar g)| * |β| := by
      have h1 : R β = -( -(c / Real.log 2) * (boltzmannVar g c - unifVar g) * (0 - β)) := by
        rw [hR0] at hslope
        have hne : (0 : ℝ) - β ≠ 0 := by linarith
        have := (eq_div_iff hne).mp hslope
        linarith
      rw [h1, abs_neg, abs_mul, abs_of_pos (by linarith : 0 < 0 - β)]
      rw [abs_of_neg hβlt]; ring_nf
    rw [hRβ]
    calc |-(c / Real.log 2) * (boltzmannVar g c - unifVar g)| * |β|
        ≤ (max C 0 / Real.log 2) * β ^ 2 * |β| :=
          mul_le_mul_of_nonneg_right (hR'bound c hcabs) (abs_nonneg β)
      _ = max C 0 / Real.log 2 * |β| ^ 3 := by rw [← sq_abs β]; ring
  · simp [hR0]
  · have hmvt := exists_hasDerivAt_eq_slope R (fun t => -(t / Real.log 2) * (boltzmannVar g t - unifVar g))
      hβgt (fun t _ => (hRderiv t).continuousAt.continuousWithinAt) (fun t _ => hRderiv t)
    obtain ⟨c, ⟨h0c, hcβ⟩, hslope⟩ := hmvt
    have hcabs : |c| ≤ |β| := by
      rw [abs_of_pos h0c, abs_of_pos hβgt]
      exact hcβ.le
    have hRβ : |R β| = |-(c / Real.log 2) * (boltzmannVar g c - unifVar g)| * |β| := by
      have h1 : R β = (-(c / Real.log 2) * (boltzmannVar g c - unifVar g)) * (β - 0) := by
        rw [hR0] at hslope
        have hne : β - 0 ≠ 0 := by linarith
        have := (eq_div_iff hne).mp hslope
        linarith
      rw [h1, abs_mul, sub_zero]
    rw [hRβ]
    calc |-(c / Real.log 2) * (boltzmannVar g c - unifVar g)| * |β|
        ≤ (max C 0 / Real.log 2) * β ^ 2 * |β| :=
          mul_le_mul_of_nonneg_right (hR'bound c hcabs) (abs_nonneg β)
      _ = max C 0 / Real.log 2 * |β| ^ 3 := by rw [← sq_abs β]; ring

/-! ## Part 2: Pairwise-covariance variance decomposition, trace reduction, Perron alignment -/

private lemma unifMean_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    unifMean (fun _ : α => c) = c := by
  unfold unifMean
  have hne : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [hne]

private lemma unifMean_add {α : Type*} [Fintype α] (f g : α → ℝ) :
    unifMean (fun a => f a + g a) = unifMean f + unifMean g := by
  unfold unifMean
  rw [Finset.sum_add_distrib, add_div]

private lemma unifMean_sub {α : Type*} [Fintype α] (f g : α → ℝ) :
    unifMean (fun a => f a - g a) = unifMean f - unifMean g := by
  unfold unifMean
  rw [Finset.sum_sub_distrib, sub_div]

private lemma unifMean_mul_left {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    unifMean (fun a => c * f a) = c * unifMean f := by
  unfold unifMean
  rw [← Finset.mul_sum, mul_div_assoc]

private lemma unifMean_sum {α ι : Type*} [Fintype α] (S : Finset ι) (f : ι → α → ℝ) :
    unifMean (fun a => ∑ j ∈ S, f j a) = ∑ j ∈ S, unifMean (f j) := by
  unfold unifMean
  rw [Finset.sum_comm, Finset.sum_div]

private lemma unifCov_const_add_left {α : Type*} [Fintype α] [Nonempty α]
    (c : ℝ) (f g : α → ℝ) :
    unifCov (fun a => c + f a) g = unifCov f g := by
  unfold unifCov
  have h : unifMean (fun a => c + f a) = c + unifMean f := by
    rw [unifMean_add, unifMean_const]
  simp_rw [h]
  congr 1; ext a; ring

private lemma unifCov_const_add_right {α : Type*} [Fintype α] [Nonempty α]
    (c : ℝ) (f g : α → ℝ) :
    unifCov f (fun a => c + g a) = unifCov f g := by
  unfold unifCov
  have h : unifMean (fun a => c + g a) = c + unifMean g := by
    rw [unifMean_add, unifMean_const]
  simp_rw [h]
  congr 1; ext a; ring

private lemma unifVar_const_sub {α : Type*} [Fintype α] [Nonempty α]
    (c : ℝ) (f : α → ℝ) :
    unifVar (fun a => c - f a) = unifVar f := by
  unfold unifVar unifCov
  have h : unifMean (fun a => c - f a) = c - unifMean f := by
    rw [unifMean_sub, unifMean_const]
  simp_rw [h]
  congr 1; ext a; ring

private lemma unifCov_add_left {α : Type*} [Fintype α] (f₁ f₂ g : α → ℝ) :
    unifCov (fun a => f₁ a + f₂ a) g = unifCov f₁ g + unifCov f₂ g := by
  unfold unifCov
  rw [← unifMean_add]
  congr 1; funext a; rw [unifMean_add f₁ f₂]; ring

private lemma unifCov_add_right {α : Type*} [Fintype α] (f g₁ g₂ : α → ℝ) :
    unifCov f (fun a => g₁ a + g₂ a) = unifCov f g₁ + unifCov f g₂ := by
  unfold unifCov
  rw [← unifMean_add]
  congr 1; funext a; rw [unifMean_add g₁ g₂]; ring

private lemma unifCov_mul_left {α : Type*} [Fintype α] (c : ℝ) (f g : α → ℝ) :
    unifCov (fun a => c * f a) g = c * unifCov f g := by
  unfold unifCov
  rw [← unifMean_mul_left]
  congr 1; funext a; rw [unifMean_mul_left c f]; ring

private lemma unifCov_mul_right {α : Type*} [Fintype α] (c : ℝ) (f g : α → ℝ) :
    unifCov f (fun a => c * g a) = c * unifCov f g := by
  unfold unifCov
  rw [← unifMean_mul_left]
  congr 1; funext a; rw [unifMean_mul_left c g]; ring

private lemma unifCov_sum_left {α ι : Type*} [Fintype α] (S : Finset ι)
    (f : ι → α → ℝ) (g : α → ℝ) :
    unifCov (fun a => ∑ j ∈ S, f j a) g = ∑ j ∈ S, unifCov (f j) g := by
  unfold unifCov
  rw [← unifMean_sum]
  congr 1; funext a
  rw [unifMean_sum S f, ← Finset.sum_sub_distrib, Finset.sum_mul]

private lemma unifCov_sum_right {α ι : Type*} [Fintype α] (S : Finset ι)
    (f : α → ℝ) (g : ι → α → ℝ) :
    unifCov f (fun a => ∑ j ∈ S, g j a) = ∑ j ∈ S, unifCov f (g j) := by
  unfold unifCov
  rw [← unifMean_sum]
  congr 1; funext a
  rw [unifMean_sum S g, ← Finset.sum_sub_distrib, Finset.mul_sum]

private lemma ddgShift_eq {α : Type*} {L : ℕ}
    (C : Matrix (Fin L) (Fin L) ℝ) (hC : IsContactMatrix C)
    (u : α → α → ℝ) (hu : ∀ a b, u a b = u b a)
    (s : Fin L → α) (i : Fin L) (a : α) :
    ddgShift C u s i a = -∑ j : Fin L, C i j * (u a (s j) - u (s i) (s j)) := by
  unfold ddgShift pairwiseEnergy
  have hsymm : ∀ p q, C p q = C q p := fun p q => by
    have := congr_fun (congr_fun hC.1 q) p
    simpa [Matrix.transpose_apply] using this
  have hdiag : ∀ p, C p p = 0 := hC.2
  have hdiff :
      (∑ p : Fin L, ∑ q : Fin L, C p q * u (Function.update s i a p) (Function.update s i a q)) -
      (∑ p : Fin L, ∑ q : Fin L, C p q * u (s p) (s q)) =
      2 * ∑ j : Fin L, C i j * (u a (s j) - u (s i) (s j)) := by
    rw [← Finset.sum_sub_distrib]
    have hsplit : ∀ p : Fin L,
        (∑ q : Fin L, C p q * u (Function.update s i a p) (Function.update s i a q)) -
        (∑ q : Fin L, C p q * u (s p) (s q)) =
        if p = i then ∑ j : Fin L, C i j * (u a (s j) - u (s i) (s j))
        else C p i * (u (s p) a - u (s p) (s i)) := by
      intro p
      rw [← Finset.sum_sub_distrib]
      by_cases hp : p = i
      · subst hp
        simp only [↓reduceIte]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j = p
        · subst hj; simp [hdiag j]
        · simp [Function.update_of_ne hj]
          ring
      · simp only [hp, ↓reduceIte]
        rw [Finset.sum_eq_single i]
        · simp [Function.update_of_ne hp]
          ring
        · intro q _ hqi
          simp [Function.update_of_ne hp, Function.update_of_ne hqi]
        · intro hi; exact absurd (Finset.mem_univ i) hi
    simp_rw [hsplit]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    have herase_eq :
        (∑ p ∈ Finset.univ.erase i,
          if p = i then ∑ j : Fin L, C i j * (u a (s j) - u (s i) (s j))
          else C p i * (u (s p) a - u (s p) (s i))) =
        ∑ j : Fin L, C i j * (u a (s j) - u (s i) (s j)) := by
      have h1 : (∑ p ∈ Finset.univ.erase i,
          if p = i then ∑ j : Fin L, C i j * (u a (s j) - u (s i) (s j))
          else C p i * (u (s p) a - u (s p) (s i))) =
          ∑ p ∈ Finset.univ.erase i, C p i * (u (s p) a - u (s p) (s i)) :=
        Finset.sum_congr rfl fun p hp => by simp [Finset.ne_of_mem_erase hp]
      rw [h1]
      have h2 := Finset.add_sum_erase Finset.univ
        (fun j : Fin L => C j i * (u (s j) a - u (s j) (s i))) (Finset.mem_univ i)
      simp only [hdiag i, zero_mul, zero_add] at h2
      rw [h2]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hsymm j i, hu (s j) a, hu (s j) (s i)]
    rw [herase_eq]
    ring
  linarith

theorem prop_1_variance_decomposition_proof {α : Type*} [Fintype α] [Nonempty α] {L : ℕ}
    (C : Matrix (Fin L) (Fin L) ℝ) (hC : IsContactMatrix C)
    (u : α → α → ℝ) (d : KernelDecomp α u) (s : Fin L → α) :
    (∀ i a, ddgShift C u s i a = -∑ j : Fin L, C i j * (u a (s j) - u (s i) (s j))) ∧
    (∑ i : Fin L, unifVar (ddgShift C u s i)) / (L : ℝ) =
      (unifVar d.eta / (L : ℝ)) * sqNorm (C.mulVec (fun j => d.eta (s j))) +
        (∑ i : Fin L, ∑ j : Fin L, ∑ k : Fin L,
          C i j * C i k * residualCov d.uTilde (s j) (s k)) / (L : ℝ) := by
  have hu : ∀ a b, u a b = u b a := fun a b => by
    rw [d.decomp a b, d.decomp b a, d.uTilde_symm a b, mul_comm (d.eta a)]
  have hshift : ∀ i a, ddgShift C u s i a = -∑ j : Fin L, C i j * (u a (s j) - u (s i) (s j)) :=
    fun i a => ddgShift_eq C hC u hu s i a
  refine ⟨hshift, ?_⟩
  have hsite : ∀ i : Fin L, unifVar (ddgShift C u s i) =
      unifVar d.eta * (C.mulVec (fun j => d.eta (s j)) i) ^ 2 +
      ∑ j : Fin L, ∑ k : Fin L, C i j * C i k * residualCov d.uTilde (s j) (s k) := by
    intro i
    set c₀ : ℝ := ∑ j : Fin L, C i j * u (s i) (s j)
    set w : ℝ := C.mulVec (fun j => d.eta (s j)) i
    have hfun : ddgShift C u s i =
        fun a => c₀ - (w * d.eta a + ∑ j : Fin L, C i j * d.uTilde a (s j)) := by
      ext a
      rw [hshift i a]
      have hdecomp : ∑ j : Fin L, C i j * (u a (s j) - u (s i) (s j)) =
          (w * d.eta a + ∑ j : Fin L, C i j * d.uTilde a (s j)) - c₀ := by
        have hw : w * d.eta a = ∑ j : Fin L, C i j * (d.eta a * d.eta (s j)) := by
          change (∑ j : Fin L, C i j * d.eta (s j)) * d.eta a = _
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hw, ← Finset.sum_add_distrib]
        dsimp [c₀]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [d.decomp a (s j)]
        ring
      rw [hdecomp]
      ring
    rw [hfun, unifVar_const_sub]
    have hcov0 : unifCov (fun a => w * d.eta a) (fun a => ∑ j : Fin L, C i j * d.uTilde a (s j)) = 0 := by
      rw [unifCov_mul_left, unifCov_sum_right]
      have hterm : ∀ j : Fin L, unifCov d.eta (fun a => C i j * d.uTilde a (s j)) = 0 := by
        intro j
        rw [unifCov_mul_right]
        have horth : unifCov d.eta (fun a => d.uTilde a (s j)) = 0 := by
          unfold unifCov
          rw [d.eta_centered]
          simp_rw [sub_zero, mul_sub]
          rw [unifMean_sub, d.orthog (s j)]
          have h2 : unifMean (fun a => d.eta a * unifMean (fun a' => d.uTilde a' (s j))) = 0 := by
            have := unifMean_mul_left (unifMean (fun a' => d.uTilde a' (s j))) d.eta
            rw [d.eta_centered, mul_zero] at this
            simpa [mul_comm] using this
          rw [h2, sub_self]
        rw [horth, mul_zero]
      rw [Finset.sum_eq_zero (fun r _ => hterm r), mul_zero]
    have hcov0' : unifCov (fun a => ∑ j : Fin L, C i j * d.uTilde a (s j)) (fun a => w * d.eta a) = 0 := by
      rw [show unifCov (fun a => ∑ j : Fin L, C i j * d.uTilde a (s j)) (fun a => w * d.eta a) =
          unifCov (fun a => w * d.eta a) (fun a => ∑ j : Fin L, C i j * d.uTilde a (s j)) by
            unfold unifCov; congr 1; ext a; ring]
      exact hcov0
    have hexpand : unifVar (fun a => w * d.eta a + ∑ j : Fin L, C i j * d.uTilde a (s j)) =
        unifVar (fun a => w * d.eta a) +
        unifVar (fun a => ∑ j : Fin L, C i j * d.uTilde a (s j)) := by
      unfold unifVar
      rw [unifCov_add_left, unifCov_add_right, unifCov_add_right, hcov0, hcov0']
      ring
    rw [hexpand]
    congr 1
    · unfold unifVar
      rw [unifCov_mul_left, unifCov_mul_right]
      ring
    · unfold unifVar
      rw [unifCov_sum_left]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [unifCov_sum_right]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [unifCov_mul_left, unifCov_mul_right]
      unfold residualCov
      ring
  simp_rw [hsite, Finset.sum_add_distrib, add_div]
  congr 1
  rw [← Finset.mul_sum]
  unfold sqNorm
  ring

theorem prop_1_trace_and_perron_proof {α : Type*} [Fintype α] [Nonempty α] {L : ℕ}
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
        sqNorm (fun j => d.eta (s j)) * unifVar d.eta * lam1 ^ 2 * (v₁ i) ^ 2) := by
  constructor
  · intro μ σSq hdec
    have hsymm : ∀ p q, C p q = C q p := fun p q => by
      have := congr_fun (congr_fun hC.1 q) p
      simpa [Matrix.transpose_apply] using this
    unfold finExpect at hdec ⊢
    simp_rw [mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ i : Fin L,
        (∑ s' : Fin L → α, ∑ j : Fin L, ∑ k : Fin L,
          μ s' * (C i j * C i k * residualCov d.uTilde (s' j) (s' k))) =
        σSq * ∑ j : Fin L, C i j * C j i := by
      intro i
      rw [Finset.sum_comm]
      have h1 : ∀ j : Fin L,
          (∑ s' : Fin L → α, ∑ k : Fin L,
            μ s' * (C i j * C i k * residualCov d.uTilde (s' j) (s' k))) =
          σSq * (C i j * C j i) := by
        intro j
        rw [Finset.sum_comm]
        have h2 : ∀ k : Fin L,
            (∑ s' : Fin L → α,
              μ s' * (C i j * C i k * residualCov d.uTilde (s' j) (s' k))) =
            C i j * C i k * (if j = k then σSq else 0) := by
          intro k
          rw [← hdec j k, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s' _ => by ring
        simp_rw [h2, mul_ite, mul_zero]
        rw [Finset.sum_ite_eq Finset.univ j]
        simp only [Finset.mem_univ, ↓reduceIte, hsymm j i]
        ring
      simp_rw [h1, ← Finset.mul_sum]
    simp_rw [hinner, ← Finset.mul_sum]
    have htr : Matrix.trace (C * C) = ∑ i : Fin L, ∑ j : Fin L, C i j * C j i := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [htr]
    ring
  · intro v₁ lam1 c heig hunit halign
    have hmv : C.mulVec (fun j => d.eta (s j)) = (c * lam1) • v₁ := by
      have hfun : (fun j => d.eta (s j)) = c • v₁ := funext halign
      rw [hfun, Matrix.mulVec_smul, heig, smul_smul]
    have hnorm : sqNorm (fun j => d.eta (s j)) = c ^ 2 := by
      unfold sqNorm
      simp_rw [halign, mul_pow, ← Finset.mul_sum]
      change c ^ 2 * sqNorm v₁ = c ^ 2
      rw [hunit, mul_one]
    have hnorm_mv : sqNorm (C.mulVec (fun j => d.eta (s j))) = c ^ 2 * lam1 ^ 2 := by
      rw [hmv]
      unfold sqNorm
      simp_rw [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
      change c ^ 2 * lam1 ^ 2 * sqNorm v₁ = c ^ 2 * lam1 ^ 2
      rw [hunit, mul_one]
    constructor
    · rw [hnorm, hnorm_mv]; ring
    · intro i
      rw [hnorm, hmv, Pi.smul_apply, smul_eq_mul]
      ring

/-! ## Section 4: Regularized contact-matrix log-determinant -/

private lemma eigenvalues_zero_matrix {L : ℕ}
    (hC : (0 : Matrix (Fin L) (Fin L) ℝ).IsHermitian) (r : Fin L) :
    hC.eigenvalues r = 0 := by
  have hspec := hC.mulVec_eigenvectorBasis r
  simp only [Matrix.zero_mulVec] at hspec
  have hnorm : ‖(hC.eigenvectorBasis r : EuclideanSpace ℝ (Fin L))‖ = 1 :=
    hC.eigenvectorBasis.orthonormal.1 r
  have hne : (hC.eigenvectorBasis r : Fin L → ℝ) ≠ 0 := by
    intro h0
    have : ‖(hC.eigenvectorBasis r : EuclideanSpace ℝ (Fin L))‖ = 0 := by
      have h1 : (hC.eigenvectorBasis r : EuclideanSpace ℝ (Fin L)) = 0 := by
        ext i; exact congr_fun h0 i
      rw [h1, norm_zero]
    linarith
  have hsmul : hC.eigenvalues r • (hC.eigenvectorBasis r : Fin L → ℝ) = 0 := by
    simpa using hspec.symm
  rcases smul_eq_zero.mp hsmul with h | h
  · exact h
  · exact absurd h hne

theorem sec_4_logdet_empty_proof {L : ℕ}
    (hC : (0 : Matrix (Fin L) (Fin L) ℝ).IsHermitian) :
    logdetStd (0 : Matrix (Fin L) (Fin L) ℝ) hC = 0 := by
  unfold logdetStd
  have hterm : ∀ r : Fin L,
      Real.log (max (1 + (8 / 100 : ℝ) * hC.eigenvalues r) (1 / 1000000 : ℝ)) = 0 := by
    intro r
    rw [eigenvalues_zero_matrix hC r]
    norm_num
  rw [Finset.sum_eq_zero (fun r _ => hterm r), zero_div]

theorem sec_4_logdet_neg_proof {L : ℕ} (hL : 0 < L)
    (C : Matrix (Fin L) (Fin L) ℝ) (hC : C.IsHermitian) (hdiag : ∀ i : Fin L, C i i = 0)
    (hne : C ≠ 0)
    (hthresh : ∀ r : Fin L, (1 / 1000000 : ℝ) ≤ 1 + (8 / 100 : ℝ) * hC.eigenvalues r) :
    logdetStd C hC < 0 := by
  unfold logdetStd
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  apply div_neg_of_neg_of_pos _ hLpos
  have hsum_eig : ∑ r : Fin L, hC.eigenvalues r = 0 := by
    have hspec := hC.spectral_theorem
    have htr : Matrix.trace C = ∑ r : Fin L, hC.eigenvalues r := by
      have h1 := congr_arg Matrix.trace hspec
      rw [Unitary.conjStarAlgAut_apply] at h1
      rw [Matrix.trace_mul_cycle] at h1
      have hu : (star (hC.eigenvectorUnitary : Matrix (Fin L) (Fin L) ℝ)) *
          (hC.eigenvectorUnitary : Matrix (Fin L) (Fin L) ℝ) = 1 :=
        Unitary.coe_star_mul_self hC.eigenvectorUnitary
      rw [hu, Matrix.one_mul, Matrix.trace_diagonal] at h1
      simpa using h1
    have htr0 : Matrix.trace C = 0 := by
      simp [Matrix.trace, Matrix.diag, hdiag]
    linarith
  have hex_nz : ∃ r₀ : Fin L, hC.eigenvalues r₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hdiag0 : Matrix.diagonal (RCLike.ofReal ∘ hC.eigenvalues) = (0 : Matrix (Fin L) (Fin L) ℝ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [hall i]
      · simp [Matrix.diagonal_apply_ne _ hij]
    have hspec := hC.spectral_theorem
    rw [hdiag0, map_zero] at hspec
    exact hne hspec
  obtain ⟨r₀, hr₀⟩ := hex_nz
  have hle : ∀ r ∈ (Finset.univ : Finset (Fin L)),
      Real.log (max (1 + (8 / 100 : ℝ) * hC.eigenvalues r) (1 / 1000000 : ℝ)) ≤
      (8 / 100 : ℝ) * hC.eigenvalues r := by
    intro r _
    rw [max_eq_left (hthresh r)]
    have hpos : 0 < 1 + (8 / 100 : ℝ) * hC.eigenvalues r := by linarith [hthresh r]
    linarith [Real.log_le_sub_one_of_pos hpos]
  have hlt : Real.log (max (1 + (8 / 100 : ℝ) * hC.eigenvalues r₀) (1 / 1000000 : ℝ)) <
      (8 / 100 : ℝ) * hC.eigenvalues r₀ := by
    rw [max_eq_left (hthresh r₀)]
    have hpos : 0 < 1 + (8 / 100 : ℝ) * hC.eigenvalues r₀ := by linarith [hthresh r₀]
    have hne1 : 1 + (8 / 100 : ℝ) * hC.eigenvalues r₀ ≠ 1 := by
      intro h; apply hr₀; linarith
    linarith [Real.log_lt_sub_one_of_pos hpos hne1]
  have hsum_lt := Finset.sum_lt_sum hle ⟨r₀, Finset.mem_univ r₀, hlt⟩
  have hsum_rhs : ∑ r : Fin L, (8 / 100 : ℝ) * hC.eigenvalues r = 0 := by
    rw [← Finset.mul_sum, hsum_eig, mul_zero]
  linarith

end FoldSpaceDuality
