-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FoldSpaceDuality.Defs.FiniteSample
import FoldSpaceDuality.Proofs.MaurerPontil
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proofs for Clopper–Pearson Beta–Binomial coverage, Hoeffding LCB, and Bonferroni grid
-/

@[expose] public section

namespace FoldSpaceDuality

open scoped BigOperators Classical

/-! ## Part 1: Beta–Binomial CDF identity and Clopper–Pearson coverage -/

private lemma nat_mul_choose_succ (n k : ℕ) :
    (k + 1) * Nat.choose (n + 1) (k + 1) = (n + 1) * Nat.choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ m =>
      rw [Nat.choose_eq_zero_of_lt (by omega : 1 < m + 1 + 1)]
      simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have h1 := ih k
      have h2 := ih (k + 1)
      have h3 := Nat.choose_succ_succ n k
      have h4 := Nat.choose_succ_succ (n + 1) (k + 1)
      simp only [Nat.succ_eq_add_one] at h3 h4
      nlinarith

private lemma binom_term_deriv (N j : ℕ) (hj1 : 1 ≤ j) (hjN : j ≤ N) (t : ℝ) :
    HasDerivAt (fun x : ℝ => (Nat.choose N j : ℝ) * x ^ j * (1 - x) ^ (N - j))
      ((N : ℝ) * (Nat.choose (N - 1) (j - 1) : ℝ) * t ^ (j - 1) * (1 - t) ^ (N - j) -
       if j < N then
         (N : ℝ) * (Nat.choose (N - 1) j : ℝ) * t ^ j * (1 - t) ^ (N - 1 - j)
       else 0) t := by
  have h1 : HasDerivAt (fun x : ℝ => (Nat.choose N j : ℝ) * x ^ j)
      ((Nat.choose N j : ℝ) * ((j : ℝ) * t ^ (j - 1))) t :=
    (hasDerivAt_pow j t).const_mul (Nat.choose N j : ℝ)
  have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
  have h2 : HasDerivAt (fun x : ℝ => (1 - x) ^ (N - j))
      (((N - j : ℕ) : ℝ) * (1 - t) ^ (N - j - 1) * (-1)) t :=
    (hasDerivAt_pow (N - j) (1 - t)).comp t hsub
  have hprod := h1.fun_mul h2
  convert hprod using 1
  have hchoose1 : (Nat.choose N j : ℝ) * (j : ℝ) = (N : ℝ) * (Nat.choose (N - 1) (j - 1) : ℝ) := by
    have hnat : j * Nat.choose N j = N * Nat.choose (N - 1) (j - 1) := by
      cases N with
      | zero => omega
      | succ n =>
        cases j with
        | zero => omega
        | succ m =>
          simpa [Nat.succ_eq_add_one] using nat_mul_choose_succ n m
    exact_mod_cast (by linarith : Nat.choose N j * j = N * Nat.choose (N - 1) (j - 1))
  by_cases hlt : j < N
  · simp only [hlt, ↓reduceIte]
    have hchoose2 : (Nat.choose N j : ℝ) * ((N - j : ℕ) : ℝ) =
        (N : ℝ) * (Nat.choose (N - 1) j : ℝ) := by
      have hnat : (N - j) * Nat.choose N j = N * Nat.choose (N - 1) j := by
        cases N with
        | zero => omega
        | succ n =>
          have hle : j ≤ n := Nat.lt_succ_iff.mp hlt
          have hm := nat_mul_choose_succ n (n - j)
          have hsub1 : n - j + 1 = n + 1 - j := by omega
          have hsym1 : Nat.choose (n + 1) (n - j + 1) = Nat.choose (n + 1) j := by
            rw [← Nat.choose_symm (by omega : n - j + 1 ≤ n + 1)]
            congr 1; omega
          have hsym2 : Nat.choose n (n - j) = Nat.choose n j := Nat.choose_symm hle
          rw [hsym1, hsym2, hsub1] at hm
          simpa [Nat.succ_eq_add_one] using hm
      exact_mod_cast (by linarith : Nat.choose N j * (N - j) = N * Nat.choose (N - 1) j)
    have hexp : N - j - 1 = N - 1 - j := by omega
    rw [hexp]
    calc (N : ℝ) * (Nat.choose (N - 1) (j - 1) : ℝ) * t ^ (j - 1) * (1 - t) ^ (N - j) -
          (N : ℝ) * (Nat.choose (N - 1) j : ℝ) * t ^ j * (1 - t) ^ (N - 1 - j)
        = (Nat.choose N j : ℝ) * (j : ℝ) * t ^ (j - 1) * (1 - t) ^ (N - j) -
          (Nat.choose N j : ℝ) * ((N - j : ℕ) : ℝ) * t ^ j * (1 - t) ^ (N - 1 - j) := by
            rw [hchoose1, hchoose2]
      _ = (Nat.choose N j : ℝ) * ((j : ℝ) * t ^ (j - 1)) * (1 - t) ^ (N - j) +
          (Nat.choose N j : ℝ) * t ^ j * (((N - j : ℕ) : ℝ) * (1 - t) ^ (N - 1 - j) * -1) := by
            ring
  · have heq : j = N := by omega
    subst heq
    simp only [lt_self_iff_false, ↓reduceIte, Nat.sub_self, pow_zero, Nat.cast_zero, zero_mul,
      mul_zero, add_zero, sub_zero]
    rw [← hchoose1]
    ring

private lemma hasDerivAt_binomUpperTail (k N : ℕ) (hk : 1 ≤ k) (hkN : k ≤ N) (t : ℝ) :
    HasDerivAt (binomUpperTail N k)
      ((N : ℝ) * (Nat.choose (N - 1) (k - 1) : ℝ) * t ^ (k - 1) * (1 - t) ^ (N - k)) t := by
  set T : ℕ → ℝ := fun j =>
    if j < N then (N : ℝ) * (Nat.choose (N - 1) j : ℝ) * t ^ j * (1 - t) ^ (N - 1 - j) else 0
  have hsum : HasDerivAt (binomUpperTail N k)
      (∑ j ∈ Finset.Icc k N, (T (j - 1) - T j)) t := by
    unfold binomUpperTail
    refine HasDerivAt.fun_sum fun j hj => ?_
    have hj1 : 1 ≤ j := le_trans hk (Finset.mem_Icc.mp hj).1
    have hjN : j ≤ N := (Finset.mem_Icc.mp hj).2
    have hlt1 : j - 1 < N := by omega
    have hsub1 : N - 1 - (j - 1) = N - j := by omega
    have hd := binom_term_deriv N j hj1 hjN t
    convert hd using 1
    simp [T, hlt1, hsub1]
  convert hsum using 1
  have htele : ∑ j ∈ Finset.Icc k N, (T (j - 1) - T j) = T (k - 1) - T N := by
    have hbij : ∑ j ∈ Finset.Icc k N, (T (j - 1) - T j) =
        ∑ r ∈ Finset.range (N + 1 - k), (T (k - 1 + r) - T (k - 1 + (r + 1))) := by
      refine Finset.sum_nbij (fun j => j - k) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Icc] at hj
        rw [Finset.mem_range]; omega
      · intro j₁ hj₁ j₂ hj₂ heq
        rw [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
        dsimp only at heq
        omega
      · intro r hr
        rw [Finset.mem_coe, Finset.mem_range] at hr
        exact ⟨k + r, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
      · intro j hj
        rw [Finset.mem_Icc] at hj
        have h1 : k - 1 + (j - k) = j - 1 := by omega
        have h2 : k - 1 + (j - k + 1) = j := by omega
        rw [h1, h2]
    rw [hbij, Finset.sum_range_sub' (fun r => T (k - 1 + r)) (N + 1 - k)]
    have h0 : k - 1 + 0 = k - 1 := by omega
    have h1 : k - 1 + (N + 1 - k) = N := by omega
    rw [h0, h1]
  rw [htele]
  have hklt : k - 1 < N := by omega
  have hsubk : N - 1 - (k - 1) = N - k := by omega
  simp [T, hklt, hsubk]

private lemma binomUpperTail_zero (k N : ℕ) (hk : 1 ≤ k) :
    binomUpperTail N k 0 = 0 := by
  unfold binomUpperTail
  apply Finset.sum_eq_zero
  intro j hj
  have hjpos : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
  simp [zero_pow hjpos]

private lemma binomUpperTail_one (k N : ℕ) (hkN : k ≤ N) :
    binomUpperTail N k 1 = 1 := by
  unfold binomUpperTail
  rw [Finset.sum_eq_single N]
  · simp
  · intro j hj hne
    have hjN : j ≤ N := (Finset.mem_Icc.mp hj).2
    have hpos : N - j ≠ 0 := by omega
    simp [zero_pow hpos]
  · intro hN; exact absurd (Finset.mem_Icc.mpr ⟨hkN, le_refl N⟩) hN

theorem beta_binomial_cdf_eq_proof (k N : ℕ) (hk : 1 ≤ k) (hkN : k ≤ N) (p : ℝ)
    (hp0 : 0 ≤ p) (_hp1 : p ≤ 1) :
    binomUpperTail N k p = betaCDF k N p := by
  set c : ℝ := (N : ℝ) * (Nat.choose (N - 1) (k - 1) : ℝ)
  have hcpos : 0 < c := by
    have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hch : 0 < (Nat.choose (N - 1) (k - 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    exact mul_pos hN hch
  have hint : ∀ x : ℝ, 0 ≤ x →
      c * (∫ t in (0 : ℝ)..x, t ^ (k - 1) * (1 - t) ^ (N - k)) = binomUpperTail N k x := by
    intro x _
    have hcont : Continuous (fun t : ℝ => c * (t ^ (k - 1) * (1 - t) ^ (N - k))) := by
      fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := binomUpperTail N k)
      (f' := fun t => c * (t ^ (k - 1) * (1 - t) ^ (N - k)))
      (fun t _ => by
        have hd := hasDerivAt_binomUpperTail k N hk hkN t
        convert hd using 1; ring)
      (hcont.intervalIntegrable 0 x)
    rw [intervalIntegral.integral_const_mul] at hftc
    rw [hftc, binomUpperTail_zero k N hk, sub_zero]
  have h1 := hint 1 (by norm_num)
  rw [binomUpperTail_one k N hkN] at h1
  have hp_eq := hint p hp0
  unfold betaCDF
  have hden : ∫ t in (0 : ℝ)..(1 : ℝ), t ^ (k - 1) * (1 - t) ^ (N - k) = c⁻¹ := by
    apply eq_inv_of_mul_eq_one_right h1
  have hnum : ∫ t in (0 : ℝ)..p, t ^ (k - 1) * (1 - t) ^ (N - k) = binomUpperTail N k p / c := by
    field_simp [hcpos.ne']
    linarith
  rw [hnum, hden]
  field_simp [hcpos.ne']

private lemma strictMonoOn_binomUpperTail (k N : ℕ) (hk : 1 ≤ k) (hkN : k ≤ N) :
    StrictMonoOn (binomUpperTail N k) (Set.Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1)
  · exact (Differentiable.continuous (fun t => (hasDerivAt_binomUpperTail k N hk hkN t).differentiableAt)).continuousOn
  · intro t ht
    rw [interior_Icc] at ht
    rw [(hasDerivAt_binomUpperTail k N hk hkN t).deriv]
    have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hch : 0 < (Nat.choose (N - 1) (k - 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have ht0 : 0 < t := ht.1
    have ht1 : 0 < 1 - t := by linarith [ht.2]
    positivity

private lemma clopperPearsonLCB_spec (k N : ℕ) (hk : 1 ≤ k) (hkN : k ≤ N) (δ : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < clopperPearsonLCB k N δ ∧ clopperPearsonLCB k N δ < 1 ∧
    binomUpperTail N k (clopperPearsonLCB k N δ) = δ := by
  have hcont : Continuous (binomUpperTail N k) :=
    Differentiable.continuous (fun t => (hasDerivAt_binomUpperTail k N hk hkN t).differentiableAt)
  have hmono := strictMonoOn_binomUpperTail k N hk hkN
  have hivt : δ ∈ Set.Icc (binomUpperTail N k 0) (binomUpperTail N k 1) := by
    rw [binomUpperTail_zero k N hk, binomUpperTail_one k N hkN]
    exact ⟨hδ0.le, hδ1.le⟩
  obtain ⟨pstar, hpstar_mem, hpstar_eq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1)
    hcont.continuousOn hivt
  have hpstar_pos : 0 < pstar := by
    rcases hpstar_mem.1.eq_or_lt with h | h
    · exfalso; rw [← h, binomUpperTail_zero k N hk] at hpstar_eq; linarith
    · exact h
  have hpstar_lt : pstar < 1 := by
    rcases hpstar_mem.2.eq_or_lt with h | h
    · exfalso; rw [h, binomUpperTail_one k N hkN] at hpstar_eq; linarith
    · exact h
  have hset : {p : ℝ | 0 ≤ p ∧ p ≤ 1 ∧ binomUpperTail N k p ≤ δ} = Set.Icc 0 pstar := by
    ext q
    constructor
    · rintro ⟨hq0, hq1, hqδ⟩
      refine ⟨hq0, ?_⟩
      by_contra hgt
      push Not at hgt
      have hlt := hmono hpstar_mem ⟨hq0, hq1⟩ hgt
      linarith
    · rintro ⟨hq0, hqp⟩
      refine ⟨hq0, le_trans hqp hpstar_mem.2, ?_⟩
      rw [← hpstar_eq]
      exact hmono.monotoneOn ⟨hq0, le_trans hqp hpstar_mem.2⟩ hpstar_mem hqp
  have hval : clopperPearsonLCB k N δ = pstar := by
    unfold clopperPearsonLCB
    have hnot : ¬(k = 0 ∨ N < k) := by omega
    simp only [hnot, ↓reduceIte]
    rw [hset, csSup_Icc hpstar_mem.1]
  rw [hval]
  exact ⟨hpstar_pos, hpstar_lt, hpstar_eq⟩

private lemma lt_clopperPearsonLCB_iff (k N : ℕ) (hk : 1 ≤ k) (hkN : k ≤ N)
    (p δ : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    p < clopperPearsonLCB k N δ ↔ binomUpperTail N k p < δ := by
  obtain ⟨hp0', hp1', heq⟩ := clopperPearsonLCB_spec k N hk hkN δ hδ0 hδ1
  have hmono := strictMonoOn_binomUpperTail k N hk hkN
  have hiff := (hmono.lt_iff_lt ⟨hp0, hp1⟩ ⟨hp0'.le, hp1'.le⟩).symm
  rwa [heq] at hiff

theorem clopper_pearson_coverage_proof (N : ℕ) (_hN : 0 < N) (p δ : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (∑ k : Fin (N + 1),
      if p < clopperPearsonLCB k.1 N δ then
        (Nat.choose N k.1 : ℝ) * p ^ k.1 * (1 - p) ^ (N - k.1)
      else 0) ≤ δ := by
  by_cases hex : ∃ k : Fin (N + 1), p < clopperPearsonLCB k.1 N δ
  · let S : Finset (Fin (N + 1)) :=
      Finset.univ.filter (fun k : Fin (N + 1) => p < clopperPearsonLCB k.1 N δ)
    have hSne : S.Nonempty := by
      obtain ⟨k, hk⟩ := hex
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
    let k₀ : Fin (N + 1) := S.min' hSne
    have hk₀_mem : p < clopperPearsonLCB k₀.1 N δ := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
    have hk₀_pos : 1 ≤ k₀.1 := by
      by_contra h0
      have heq0 : k₀.1 = 0 := by omega
      rw [heq0] at hk₀_mem
      simp [clopperPearsonLCB] at hk₀_mem
      linarith
    have hk₀_le : k₀.1 ≤ N := Nat.lt_succ_iff.mp k₀.2
    have hlt_tail : binomUpperTail N k₀.1 p < δ :=
      (lt_clopperPearsonLCB_iff k₀.1 N hk₀_pos hk₀_le p δ hp0 hp1 hδ0 hδ1).mp hk₀_mem
    have hsum_le :
        (∑ k : Fin (N + 1),
          if p < clopperPearsonLCB k.1 N δ then
            (Nat.choose N k.1 : ℝ) * p ^ k.1 * (1 - p) ^ (N - k.1)
          else 0) ≤ binomUpperTail N k₀.1 p := by
      rw [← Finset.sum_filter]
      unfold binomUpperTail
      have hterm_nn : ∀ j ∈ Finset.Icc k₀.1 N,
          0 ≤ (Nat.choose N j : ℝ) * p ^ j * (1 - p) ^ (N - j) := by
        intro j _
        have h1 : 0 ≤ 1 - p := by linarith
        positivity
      have hreidx : ∑ k ∈ S, (Nat.choose N k.1 : ℝ) * p ^ k.1 * (1 - p) ^ (N - k.1) =
          ∑ j ∈ S.image Fin.val, (Nat.choose N j : ℝ) * p ^ j * (1 - p) ^ (N - j) := by
        rw [Finset.sum_image]
        intro a _ b _ hab; exact Fin.ext hab
      rw [hreidx]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro j hj
        obtain ⟨k, hkS, rfl⟩ := Finset.mem_image.mp hj
        have hmin : k₀ ≤ k := Finset.min'_le S k hkS
        exact Finset.mem_Icc.mpr ⟨hmin, Nat.lt_succ_iff.mp k.2⟩
      · intro j hj _; exact hterm_nn j hj
    exact le_trans hsum_le hlt_tail.le
  · push Not at hex
    have hz : ∀ k : Fin (N + 1),
        (if p < clopperPearsonLCB k.1 N δ then
          (Nat.choose N k.1 : ℝ) * p ^ k.1 * (1 - p) ^ (N - k.1)
        else 0) = 0 := fun k => by simp [not_lt.mpr (hex k)]
    rw [Finset.sum_eq_zero (fun k _ => hz k)]
    exact hδ0.le

/-! ## Part 2: Finite-space probability utilities and Hoeffding's inequality -/

private lemma prodPMF_isPMF' {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ : IsPMF μ) (N : ℕ) :
    IsPMF (prodPMF μ N) := by
  constructor
  · intro ω
    exact Finset.prod_nonneg fun i _ => hμ.1 (ω i)
  · unfold prodPMF
    rw [← Fintype.prod_sum]
    simp [hμ.2]

private lemma finProb_eq_sum {ι : Type*} [Fintype ι] (w : ι → ℝ) (E : ι → Prop) [DecidablePred E] :
    finProb w E = ∑ x : ι, if E x then w x else 0 := by
  unfold finProb
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : E x <;> simp [h]

private lemma finProb_compl' {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : IsPMF w) (E : ι → Prop) :
    finProb w E = 1 - finProb w (fun x => ¬E x) := by
  rw [finProb_eq_sum, finProb_eq_sum]
  have hadd : (∑ x : ι, (if E x then w x else 0)) + (∑ x : ι, (if ¬E x then w x else 0)) = 1 := by
    rw [← Finset.sum_add_distrib, ← hw.2]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : E x <;> simp [h]
  linarith

private lemma finProb_iUnion_le' {ι κ : Type*} [Fintype ι] [Fintype κ] {w : ι → ℝ} (hw : ∀ x, 0 ≤ w x)
    (E : κ → ι → Prop) :
    finProb w (fun x => ∃ r : κ, E r x) ≤ ∑ r : κ, finProb w (E r) := by
  rw [finProb_eq_sum]
  simp_rw [finProb_eq_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  by_cases hex : ∃ r : κ, E r x
  · obtain ⟨r₀, hr₀⟩ := hex
    simp only [show ∃ r : κ, E r x from ⟨r₀, hr₀⟩, ↓reduceIte]
    have hle : (if E r₀ x then w x else 0) ≤ ∑ r : κ, if E r x then w x else 0 :=
      Finset.single_le_sum (f := fun r : κ => if E r x then w x else 0)
        (fun r _ => by by_cases hr : E r x <;> simp [hr, hw x])
        (Finset.mem_univ r₀)
    simpa [hr₀] using hle
  · simp only [hex, ↓reduceIte]
    exact Finset.sum_nonneg fun r _ => by by_cases hr : E r x <;> simp [hr, hw x]

private lemma finExpect_prodPMF_prod' {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (f : Ω → ℝ) (k : ℕ) :
    finExpect (prodPMF μ k) (fun ω => ∏ i : Fin k, f (ω i)) = (finExpect μ f) ^ k := by
  unfold finExpect prodPMF
  simp_rw [← Finset.prod_mul_distrib]
  have h := Fintype.prod_sum (fun (_ : Fin k) (x : Ω) => μ x * f x)
  rw [← h]
  simp [Finset.prod_const]

private lemma chernoff_finite' {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : ∀ x, 0 ≤ w x)
    (f : ι → ℝ) (a t : ℝ) (ht : 0 ≤ t) :
    finProb w (fun x => a < f x) ≤ Real.exp (-t * a) * finExpect w (fun x => Real.exp (t * f x)) := by
  rw [finProb_eq_sum]
  unfold finExpect
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : a < f x
  · simp only [hx, ↓reduceIte]
    have h1 : 1 ≤ Real.exp (-t * a) * Real.exp (t * f x) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    calc w x = w x * 1 := (mul_one _).symm
      _ ≤ w x * (Real.exp (-t * a) * Real.exp (t * f x)) := mul_le_mul_of_nonneg_left h1 (hw x)
      _ = Real.exp (-t * a) * (w x * Real.exp (t * f x)) := by ring
  · simp only [hx, ↓reduceIte]
    exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (hw x) (Real.exp_pos _).le)

private lemma hoeffding_psi_le (p u : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hu : 0 ≤ u) :
    -p * u + Real.log (1 - p + p * Real.exp u) ≤ u ^ 2 / 8 := by
  set ψ : ℝ → ℝ := fun x => -p * x + Real.log (1 - p + p * Real.exp x)
  have hden_pos : ∀ x : ℝ, 0 < 1 - p + p * Real.exp x := by
    intro x
    rcases hp0.eq_or_lt with rfl | hp'
    · simp
    · have : 0 < p * Real.exp x := mul_pos hp' (Real.exp_pos x)
      linarith
  have hd1 : ∀ x : ℝ, HasDerivAt ψ (-p + p * Real.exp x / (1 - p + p * Real.exp x)) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => -p * t) (-p) x := by
      simpa using (hasDerivAt_id x).const_mul (-p)
    have h2 : HasDerivAt (fun t : ℝ => 1 - p + p * Real.exp t) (p * Real.exp x) x := by
      simpa using (hasDerivAt_const x (1 - p)).fun_add ((Real.hasDerivAt_exp x).const_mul p)
    exact h1.fun_add (h2.log (hden_pos x).ne')
  set ψ' : ℝ → ℝ := fun x => -p + p * Real.exp x / (1 - p + p * Real.exp x)
  have hd2 : ∀ x : ℝ,
      HasDerivAt ψ' ((p * Real.exp x / (1 - p + p * Real.exp x)) *
        (1 - p * Real.exp x / (1 - p + p * Real.exp x))) x := by
    intro x
    have hnum : HasDerivAt (fun t : ℝ => p * Real.exp t) (p * Real.exp x) x :=
      (Real.hasDerivAt_exp x).const_mul p
    have hden : HasDerivAt (fun t : ℝ => 1 - p + p * Real.exp t) (p * Real.exp x) x := by
      simpa using (hasDerivAt_const x (1 - p)).fun_add ((Real.hasDerivAt_exp x).const_mul p)
    have hq := (hasDerivAt_const x (-p)).fun_add (hnum.fun_div hden (hden_pos x).ne')
    convert hq using 1
    have hne := (hden_pos x).ne'
    field_simp [hne]
    ring
  have hd2_le : ∀ x : ℝ,
      (p * Real.exp x / (1 - p + p * Real.exp x)) *
        (1 - p * Real.exp x / (1 - p + p * Real.exp x)) ≤ 1 / 4 := by
    intro x
    set q := p * Real.exp x / (1 - p + p * Real.exp x)
    nlinarith [sq_nonneg (q - 1 / 2)]
  have hstep1 : ∀ x : ℝ, 0 ≤ x → ψ' x ≤ x / 4 := by
    intro x hx
    have hder : ∀ t : ℝ, HasDerivAt (fun s => ψ' s - s / 4)
        ((p * Real.exp t / (1 - p + p * Real.exp t)) *
          (1 - p * Real.exp t / (1 - p + p * Real.exp t)) - 1 / 4) t := by
      intro t
      exact (hd2 t).fun_sub (by simpa using (hasDerivAt_id t).div_const 4)
    have hanti : AntitoneOn (fun t => ψ' t - t / 4) (Set.Ici 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
      · exact (Differentiable.continuous (fun t => (hder t).differentiableAt)).continuousOn
      · exact fun t _ => (hder t).differentiableAt.differentiableWithinAt
      · intro t _
        rw [(hder t).deriv]
        linarith [hd2_le t]
    have hle := hanti (Set.self_mem_Ici) hx hx
    have h0 : ψ' 0 - 0 / 4 = 0 := by simp [ψ']
    linarith
  have hder2 : ∀ t : ℝ, HasDerivAt (fun s => ψ s - s ^ 2 / 8) (ψ' t - t / 4) t := by
    intro t
    have h := (hd1 t).fun_sub ((hasDerivAt_pow 2 t).div_const 8)
    convert h using 1
    ring
  have hanti2 : AntitoneOn (fun t => ψ t - t ^ 2 / 8) (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact (Differentiable.continuous (fun t => (hder2 t).differentiableAt)).continuousOn
    · exact fun t _ => (hder2 t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hder2 t).deriv]
      have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
      linarith [hstep1 t ht0]
  have hle := hanti2 (Set.self_mem_Ici) hu hu
  have h0 : ψ 0 - 0 ^ 2 / 8 = 0 := by simp [ψ]
  linarith

private lemma hoeffding_mgf_bound {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ : IsPMF μ)
    (Z : Ω → ℝ) (B t : ℝ) (hB : 0 < B) (hZ : ∀ x, 0 ≤ Z x ∧ Z x ≤ B) (ht : 0 ≤ t) :
    finExpect μ (fun x => Real.exp (t * (Z x - finExpect μ Z))) ≤ Real.exp (t ^ 2 * B ^ 2 / 8) := by
  set m := finExpect μ Z
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun x _ => mul_nonneg (hμ.1 x) (hZ x).1
  have hmB : m ≤ B := by
    calc m = ∑ x, μ x * Z x := rfl
      _ ≤ ∑ x, μ x * B := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hZ x).2 (hμ.1 x)
      _ = B := by rw [← Finset.sum_mul, hμ.2, one_mul]
  have hconv : ∀ x : Ω, Real.exp (t * (Z x - m)) ≤
      ((B - Z x) / B) * Real.exp (-t * m) + (Z x / B) * Real.exp (t * (B - m)) := by
    intro x
    have h1 : 0 ≤ (B - Z x) / B := div_nonneg (by linarith [(hZ x).2]) hB.le
    have h2 : 0 ≤ Z x / B := div_nonneg (hZ x).1 hB.le
    have hsum : (B - Z x) / B + Z x / B = 1 := by field_simp [hB.ne']; ring
    have hpt : ((B - Z x) / B) * (-t * m) + (Z x / B) * (t * (B - m)) = t * (Z x - m) := by
      field_simp [hB.ne']; ring
    have hc := convexOn_exp.2 (Set.mem_univ (-t * m)) (Set.mem_univ (t * (B - m))) h1 h2 hsum
    simp only [smul_eq_mul] at hc
    rwa [hpt] at hc
  have hexp_le : finExpect μ (fun x => Real.exp (t * (Z x - m))) ≤
      ((B - m) / B) * Real.exp (-t * m) + (m / B) * Real.exp (t * (B - m)) := by
    unfold finExpect
    calc ∑ x, μ x * Real.exp (t * (Z x - m))
        ≤ ∑ x, μ x * (((B - Z x) / B) * Real.exp (-t * m) + (Z x / B) * Real.exp (t * (B - m))) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hconv x) (hμ.1 x)
      _ = ((B - m) / B) * Real.exp (-t * m) + (m / B) * Real.exp (t * (B - m)) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          have hA : ∑ x, μ x * ((B - Z x) / B * Real.exp (-t * m)) =
              ((B - m) / B) * Real.exp (-t * m) := by
            have h : ∀ x, μ x * ((B - Z x) / B * Real.exp (-t * m)) =
                (μ x * B - μ x * Z x) * (Real.exp (-t * m) / B) := fun x => by ring
            simp_rw [h, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, hμ.2, one_mul]
            change (B - m) * (Real.exp (-t * m) / B) = _
            ring
          have hB' : ∑ x, μ x * (Z x / B * Real.exp (t * (B - m))) =
              (m / B) * Real.exp (t * (B - m)) := by
            have h : ∀ x, μ x * (Z x / B * Real.exp (t * (B - m))) =
                (μ x * Z x) * (Real.exp (t * (B - m)) / B) := fun x => by ring
            simp_rw [h, ← Finset.sum_mul]
            change m * (Real.exp (t * (B - m)) / B) = _
            ring
          rw [hA, hB']
  set p := m / B
  have hp0 : 0 ≤ p := div_nonneg hm0 hB.le
  have hp1 : p ≤ 1 := (div_le_one hB).mpr hmB
  have hu : 0 ≤ t * B := mul_nonneg ht hB.le
  have hden_pos : 0 < 1 - p + p * Real.exp (t * B) := by
    rcases hp0.eq_or_lt with h | hp'
    · rw [← h]; norm_num
    · have : 0 < p * Real.exp (t * B) := mul_pos hp' (Real.exp_pos _)
      linarith
  have hrhs_eq : ((B - m) / B) * Real.exp (-t * m) + (m / B) * Real.exp (t * (B - m)) =
      Real.exp (-p * (t * B) + Real.log (1 - p + p * Real.exp (t * B))) := by
    rw [Real.exp_add, Real.exp_log hden_pos]
    have hpm : -p * (t * B) = -t * m := by simp only [p]; field_simp [hB.ne']
    have h1p : 1 - p = (B - m) / B := by simp only [p]; field_simp [hB.ne']
    have hexp_split : Real.exp (t * (B - m)) = Real.exp (-t * m) * Real.exp (t * B) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hpm, h1p, hexp_split]
    simp only [p]
    ring
  rw [hrhs_eq] at hexp_le
  refine le_trans hexp_le (Real.exp_le_exp.mpr ?_)
  have hpsi := hoeffding_psi_le p (t * B) hp0 hp1 hu
  linarith [show (t * B) ^ 2 / 8 = t ^ 2 * B ^ 2 / 8 by ring]

private lemma hoeffding_finite {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ : IsPMF μ)
    (Z : Ω → ℝ) (B δ : ℝ) (hB : 0 < B) (hZ : ∀ x, 0 ≤ Z x ∧ Z x ≤ B)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (k : ℕ) (hk : 1 ≤ k) :
    finProb (prodPMF μ k) (fun ω =>
      sampleMean (fun i => Z (ω i)) - finExpect μ Z >
        B * Real.sqrt (Real.log (1 / δ) / (2 * (k : ℝ)))) ≤ δ := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog : 0 < Real.log (1 / δ) :=
    Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ hδ0).mpr hδ1)
  set ε : ℝ := B * Real.sqrt (Real.log (1 / δ) / (2 * (k : ℝ)))
  have hεpos : 0 < ε := mul_pos hB (Real.sqrt_pos.mpr (div_pos hlog (by positivity)))
  set t : ℝ := 4 * (k : ℝ) * ε / B ^ 2
  have htpos : 0 < t := by positivity
  have hch := chernoff_finite' (prodPMF_isPMF' hμ k).1
    (fun ω => sampleMean (fun i => Z (ω i)) - finExpect μ Z) ε t htpos.le
  refine le_trans hch ?_
  have hsum_eq : ∀ ω : Fin k → Ω,
      Real.exp (t * (sampleMean (fun i => Z (ω i)) - finExpect μ Z)) =
      ∏ i : Fin k, Real.exp ((t / (k : ℝ)) * (Z (ω i) - finExpect μ Z)) := by
    intro ω
    rw [← Real.exp_sum]
    congr 1
    unfold sampleMean
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    field_simp [hkpos.ne']
  have hfun_eq : (fun ω : Fin k → Ω => Real.exp (t * (sampleMean (fun i => Z (ω i)) - finExpect μ Z))) =
      (fun ω => ∏ i : Fin k, Real.exp ((t / (k : ℝ)) * (Z (ω i) - finExpect μ Z))) :=
    funext hsum_eq
  rw [hfun_eq, finExpect_prodPMF_prod' μ (fun x => Real.exp (t / (k : ℝ) * (Z x - finExpect μ Z))) k]
  have hmgf := hoeffding_mgf_bound hμ Z B (t / (k : ℝ)) hB hZ (div_nonneg htpos.le hkpos.le)
  have hpow : (finExpect μ (fun x => Real.exp (t / (k : ℝ) * (Z x - finExpect μ Z)))) ^ k ≤
      (Real.exp ((t / (k : ℝ)) ^ 2 * B ^ 2 / 8)) ^ k := by
    refine pow_le_pow_left₀ ?_ hmgf k
    exact Finset.sum_nonneg fun x _ => mul_nonneg (hμ.1 x) (Real.exp_pos _).le
  calc Real.exp (-t * ε) * (finExpect μ (fun x => Real.exp (t / (k : ℝ) * (Z x - finExpect μ Z)))) ^ k
      ≤ Real.exp (-t * ε) * (Real.exp ((t / (k : ℝ)) ^ 2 * B ^ 2 / 8)) ^ k :=
        mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
    _ = Real.exp (-t * ε + (k : ℝ) * ((t / (k : ℝ)) ^ 2 * B ^ 2 / 8)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
    _ = Real.exp (-Real.log (1 / δ)) := by
        congr 1
        have hε2 : ε ^ 2 = B ^ 2 * (Real.log (1 / δ) / (2 * (k : ℝ))) := by
          dsimp [ε]
          rw [mul_pow, Real.sq_sqrt (div_nonneg hlog.le (by positivity))]
        have hcalc : -t * ε + (k : ℝ) * ((t / (k : ℝ)) ^ 2 * B ^ 2 / 8) =
            -2 * (k : ℝ) * ε ^ 2 / B ^ 2 := by
          dsimp [t]; field_simp [hkpos.ne', hB.ne']; ring
        rw [hcalc, hε2]
        field_simp [hkpos.ne', hB.ne']
    _ = δ := by
        rw [Real.exp_neg, Real.exp_log (div_pos one_pos hδ0), one_div, inv_inv]

/-! ## Part 3: Theorem 2(1), Theorem 2(2), and Bonferroni multi-temperature grid -/

theorem thm_2_hoeffding_lcb_proof {γ α : Type*} [Fintype γ] [Fintype α] [DecidableEq α]
    {L N : ℕ} (hL : 0 < L) (hN : 0 < N)
    (p : γ → ℝ) (q : γ → (Fin L → α) → ℝ) (V : Finset (Fin L → α))
    (hp : IsPMF p) (hq : IsCondPMF q)
    (B cl : ℝ) (hB : 0 < B) (hcl0 : 0 < cl) (hcl1 : cl ≤ 1) :
    1 - cl ≤ finProb (prodPMF (jointPMF p q) N)
      (fun ω => ((cLCB_H L q V B cl ω : ℝ) : EReal) ≤ max 0 (cDesEReal L V)) ∧
    (V.Nonempty → 1 - cl ≤ finProb (prodPMF (jointPMF p q) N)
      (fun ω => cLCB_H L q V B cl ω ≤ cDes L V)) ∧
    (∀ ω : Fin N → γ × (Fin L → α), 1 ≤ passCount V ω → V.Nonempty) := by
  apply confidence_of_tail hL hN p q V hp hq B cl hB hcl0 hcl1 clopper_pearson_coverage_proof
    1 (by decide) (fun k _ => B * Real.sqrt (Real.log (2 / cl) / (2 * (k : ℝ))))
    (fun ω => cLCB_H L q V B cl ω)
  · intro ω
    simp only [cLCB_H, Nat.lt_one_iff]
  · intro μ hμ Z hZ k hk
    have h := hoeffding_finite hμ Z B (cl / 2) hB hZ (by linarith) (by linarith) k hk
    rw [show (1 : ℝ) / (cl / 2) = 2 / cl by ring] at h
    exact h

theorem thm_2_maurer_pontil_lcb_proof {γ α : Type*} [Fintype γ] [Fintype α] [DecidableEq α]
    {L N : ℕ} (hL : 0 < L) (hN : 0 < N)
    (p : γ → ℝ) (q : γ → (Fin L → α) → ℝ) (V : Finset (Fin L → α))
    (hp : IsPMF p) (hq : IsCondPMF q)
    (M cl : ℝ) (hM : 0 < M) (hcl0 : 0 < cl) (hcl1 : cl ≤ 1) :
    1 - cl ≤ finProb (prodPMF (jointPMF p q) N)
      (fun ω => ((cLCB_MP L q V M cl ω : ℝ) : EReal) ≤ max 0 (cDesEReal L V)) ∧
    (V.Nonempty → 1 - cl ≤ finProb (prodPMF (jointPMF p q) N)
      (fun ω => cLCB_MP L q V M cl ω ≤ cDes L V)) ∧
    (∀ ω : Fin N → γ × (Fin L → α), 1 ≤ passCount V ω → V.Nonempty) :=
  thm_2_maurer_pontil_lcb_of clopper_pearson_coverage_proof hL hN p q V hp hq M cl hM hcl0 hcl1

private lemma bonferroni_union_of_marginals {γ α : Type*} [Fintype γ] [Fintype α]
    {L N m : ℕ} (hm : 0 < m)
    (p : Fin m → γ → ℝ) (q : Fin m → γ → (Fin L → α) → ℝ)
    (w : (Fin m → Fin N → γ × (Fin L → α)) → ℝ) (hw : IsPMF w)
    (hmarg : ∀ r (ω₀ : Fin N → γ × (Fin L → α)),
      finProb w (fun Ω => Ω r = ω₀) = prodPMF (jointPMF (p r) (q r)) N ω₀)
    (cl : ℝ)
    (Good : Fin m → (Fin N → γ × (Fin L → α)) → Prop)
    (hsingle : ∀ r : Fin m, 1 - cl / (m : ℝ) ≤
      finProb (prodPMF (jointPMF (p r) (q r)) N) (Good r)) :
    1 - cl ≤ finProb w (fun Ω => ∀ r : Fin m, Good r (Ω r)) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [finProb_compl' hw]
  have hcompl : finProb w (fun Ω => ¬∀ r : Fin m, Good r (Ω r)) =
      finProb w (fun Ω => ∃ r : Fin m, ¬Good r (Ω r)) := by
    rw [finProb_eq_sum, finProb_eq_sum]
    refine Finset.sum_congr rfl fun Ω _ => ?_
    by_cases h : ∀ r : Fin m, Good r (Ω r)
    · simp [h]
    · have hex : ∃ r : Fin m, ¬Good r (Ω r) := by push Not at h; exact h
      simp [h, hex]
  rw [hcompl]
  have hunion := finProb_iUnion_le' hw.1 (fun r Ω => ¬Good r (Ω r))
  have hterm : ∀ r : Fin m, finProb w (fun Ω => ¬Good r (Ω r)) ≤ cl / (m : ℝ) := by
    intro r
    have hpush : finProb w (fun Ω => ¬Good r (Ω r)) =
        finProb (prodPMF (jointPMF (p r) (q r)) N) (fun ω₀ => ¬Good r ω₀) := by
      rw [finProb_eq_sum, finProb_eq_sum]
      have h1 : (∑ Ω : Fin m → Fin N → γ × (Fin L → α), if ¬Good r (Ω r) then w Ω else 0) =
          ∑ ω₀ : Fin N → γ × (Fin L → α),
            if ¬Good r ω₀ then (∑ Ω, if Ω r = ω₀ then w Ω else 0) else 0 := by
        have hpush_ite : (∑ ω₀ : Fin N → γ × (Fin L → α),
            if ¬Good r ω₀ then (∑ Ω, if Ω r = ω₀ then w Ω else 0) else 0) =
            ∑ ω₀ : Fin N → γ × (Fin L → α), ∑ Ω,
              if ¬Good r ω₀ then (if Ω r = ω₀ then w Ω else 0) else 0 := by
          refine Finset.sum_congr rfl fun ω₀ _ => ?_
          by_cases hg : ¬Good r ω₀ <;> simp [hg]
        rw [hpush_ite, Finset.sum_comm]
        refine Finset.sum_congr rfl fun Ω _ => ?_
        rw [Finset.sum_eq_single (Ω r)]
        · simp
        · intro ω₀ _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ (Ω r)) h
      rw [h1]
      refine Finset.sum_congr rfl fun ω₀ _ => ?_
      have hm' := hmarg r ω₀
      rw [finProb_eq_sum] at hm'
      rw [hm']
    rw [hpush]
    have hpmf_r : ∑ ω₀ : Fin N → γ × (Fin L → α), prodPMF (jointPMF (p r) (q r)) N ω₀ = 1 := by
      have h1 : (∑ ω₀ : Fin N → γ × (Fin L → α), finProb w (fun Ω => Ω r = ω₀)) = 1 := by
        simp_rw [finProb_eq_sum]
        rw [Finset.sum_comm]
        have hinner : ∀ Ω : Fin m → Fin N → γ × (Fin L → α),
            (∑ ω₀ : Fin N → γ × (Fin L → α), if Ω r = ω₀ then w Ω else 0) = w Ω := by
          intro Ω
          rw [Finset.sum_eq_single (Ω r)]
          · simp
          · intro ω₀ _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ (Ω r)) h
        simp_rw [hinner, hw.2]
      simp_rw [hmarg r] at h1
      exact h1
    have hadd : finProb (prodPMF (jointPMF (p r) (q r)) N) (Good r) +
        finProb (prodPMF (jointPMF (p r) (q r)) N) (fun ω₀ => ¬Good r ω₀) = 1 := by
      rw [finProb_eq_sum, finProb_eq_sum, ← Finset.sum_add_distrib, ← hpmf_r]
      refine Finset.sum_congr rfl fun ω₀ _ => by by_cases h : Good r ω₀ <;> simp [h]
    linarith [hsingle r]
  have hsum : ∑ r : Fin m, finProb w (fun Ω => ¬Good r (Ω r)) ≤ cl := by
    calc ∑ r : Fin m, finProb w (fun Ω => ¬Good r (Ω r))
        ≤ ∑ _r : Fin m, (cl / (m : ℝ)) := Finset.sum_le_sum fun r _ => hterm r
      _ = (m : ℝ) * (cl / (m : ℝ)) := by simp
      _ = cl := mul_div_cancel₀ cl hmpos.ne'
  linarith

theorem thm_2_bonferroni_grid_proof {γ α : Type*} [Fintype γ] [Fintype α] [DecidableEq α]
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
      ((cLCB_MP L (q r) V M (cl / (m : ℝ)) (Ω r) : ℝ) : EReal) ≤ max 0 (cDesEReal L V)) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hmge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hclm0 : 0 < cl / (m : ℝ) := div_pos hcl0 hmpos
  have hclm1 : cl / (m : ℝ) ≤ 1 := (div_le_one hmpos).mpr (le_trans hcl1 hmge1)
  exact ⟨bonferroni_union_of_marginals hm p q w hw hmarg cl _
      (fun r => (thm_2_hoeffding_lcb_proof hL hN (p r) (q r) V (hp r) (hq r) M (cl / (m : ℝ)) hM hclm0 hclm1).1),
    bonferroni_union_of_marginals hm p q w hw hmarg cl _
      (fun r => (thm_2_maurer_pontil_lcb_proof hL hN (p r) (q r) V (hp r) (hq r) M (cl / (m : ℝ)) hM hclm0 hclm1).1)⟩

end FoldSpaceDuality
