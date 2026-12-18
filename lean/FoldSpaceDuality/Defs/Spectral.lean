-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FoldSpaceDuality.Defs.Capacity
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Contact matrices, pairwise-covariance variance, and Boltzmann site entropy

Core definitions for symmetric zero-diagonal residue contact matrices, pairwise
additive energies, single-mutant energy shifts, rank-1 plus orthogonal residual
interaction decompositions, Boltzmann sitewise Shannon entropies, and the
regularized contact-matrix log-determinant.
-/

@[expose] public section

namespace FoldSpaceDuality

open scoped BigOperators

/-- A symmetric, zero-diagonal real residue contact matrix of size `L × L`. -/
def IsContactMatrix {L : ℕ} (C : Matrix (Fin L) (Fin L) ℝ) : Prop :=
  C.IsSymm ∧ ∀ i : Fin L, C i i = 0

/-- Pairwise additive folding energy `ΔG(s; X) = -(1/2) ∑_{i,j} C_{ij} u(s_i, s_j)`. -/
noncomputable def pairwiseEnergy {α : Type*} {L : ℕ} (C : Matrix (Fin L) (Fin L) ℝ)
    (u : α → α → ℝ) (s : Fin L → α) : ℝ :=
  -(1 / 2 : ℝ) * ∑ i : Fin L, ∑ j : Fin L, C i j * u (s i) (s j)

/-- Single-mutant energy shift `ΔΔG_{i → a} = ΔG(s[i ↦ a]; X) - ΔG(s; X)`. -/
noncomputable def ddgShift {α : Type*} {L : ℕ} [DecidableEq (Fin L)] (C : Matrix (Fin L) (Fin L) ℝ)
    (u : α → α → ℝ) (s : Fin L → α) (i : Fin L) (a : α) : ℝ :=
  pairwiseEnergy C u (Function.update s i a) - pairwiseEnergy C u s

/-- Uniform expectation `E_{a ~ Unif(α)}[f(a)]`. -/
noncomputable def unifMean {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ a : α, f a) / (Fintype.card α : ℝ)

/-- Uniform covariance `Cov_{a ~ Unif(α)}(f(a), g(a))`. -/
noncomputable def unifCov {α : Type*} [Fintype α] (f g : α → ℝ) : ℝ :=
  unifMean (fun a => (f a - unifMean f) * (g a - unifMean g))

/-- Uniform variance `Var_{a ~ Unif(α)}(f(a))`. -/
noncomputable def unifVar {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  unifCov f f

/-- Boltzmann partition function `Z(β) = ∑_a exp(β g(a))`. -/
noncomputable def boltzmannZ {α : Type*} [Fintype α] (g : α → ℝ) (β : ℝ) : ℝ :=
  ∑ a : α, Real.exp (β * g a)

/-- Boltzmann site distribution `p(a; β) = exp(β g(a)) / Z(β)`. -/
noncomputable def boltzmannProb {α : Type*} [Fintype α] (g : α → ℝ) (β : ℝ) (a : α) : ℝ :=
  Real.exp (β * g a) / boltzmannZ g β

/-- Boltzmann expectation `E_{p(·; β)}[g]`. -/
noncomputable def boltzmannMean {α : Type*} [Fintype α] (g : α → ℝ) (β : ℝ) : ℝ :=
  ∑ a : α, boltzmannProb g β a * g a

/-- Boltzmann variance `Var_{p(·; β)}(g)`. -/
noncomputable def boltzmannVar {α : Type*} [Fintype α] (g : α → ℝ) (β : ℝ) : ℝ :=
  ∑ a : α, boltzmannProb g β a * (g a - boltzmannMean g β) ^ 2

/-- Sitewise base-2 Boltzmann Shannon entropy `H(β) = -∑_a p(a; β) log₂ p(a; β)`. -/
noncomputable def boltzmannEntropy {α : Type*} [Fintype α] (g : α → ℝ) (β : ℝ) : ℝ :=
  -∑ a : α, boltzmannProb g β a * log2 (boltzmannProb g β a)

/-- Rank-1 hydrophobic mode plus orthogonal symmetric residual decomposition of
a symmetric pairwise interaction kernel `u(a, b) = η(a) η(b) + ũ(a, b)`. -/
structure KernelDecomp (α : Type*) [Fintype α] (u : α → α → ℝ) where
  eta : α → ℝ
  uTilde : α → α → ℝ
  decomp : ∀ a b, u a b = eta a * eta b + uTilde a b
  uTilde_symm : ∀ a b, uTilde a b = uTilde b a
  eta_centered : unifMean eta = 0
  orthog : ∀ b, unifMean (fun a => eta a * uTilde a b) = 0

/-- Residual neighbor-covariance matrix `Σ̃_{bc} = Cov_{a ~ Unif(α)}(ũ(a, b), ũ(a, c))`. -/
noncomputable def residualCov {α : Type*} [Fintype α] (uTilde : α → α → ℝ) (b c : α) : ℝ :=
  unifCov (fun a => uTilde a b) (fun a => uTilde a c)

/-- Squared Euclidean norm `‖v‖₂² = ∑_i v_i²` on `Fin L → ℝ`. -/
def sqNorm {L : ℕ} (v : Fin L → ℝ) : ℝ :=
  ∑ i : Fin L, (v i) ^ 2

/-- Regularized contact-matrix log-determinant
`(1 / L) ∑_r ln(max(1 + 0.08 λ_r(C), 10⁻⁶))`. -/
noncomputable def logdetStd {L : ℕ} (C : Matrix (Fin L) (Fin L) ℝ)
    (hC : C.IsHermitian) : ℝ :=
  (∑ r : Fin L, Real.log (max (1 + (8 / 100 : ℝ) * hC.eigenvalues r) (1 / 1000000 : ℝ))) /
    (L : ℝ)

end FoldSpaceDuality
