module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Pazarci, Nadir Ghazanfari, Ilmar
   Gahramanov, "Generalized Hamiltonian formalism for spatially nonlocal nonlinear differential
   equations", arXiv:2609.22066 (v1), https://arxiv.org/abs/2609.22066. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2609_22066.JetSpaces

import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Nonlocal Variational Calculus and Generalized Euler–Lagrange Equations

This module formalizes the variational calculus and generalized Euler–Lagrange equations for
spatially nonlocal field theories developed in Section 2 (Part I) of Pazarci, Ghazanfari, and
Gahramanov (`arXiv:2609.22066v1`), where the Lagrangian density depends simultaneously on the
local space-time field jet at `(x, t)` and on its spatially reflected counterpart at `(-x, t)`.

## Main declarations

* `Papers.arxiv_2609_22066.velLocCLM`, `Papers.arxiv_2609_22066.jetLocCLM`,
  `Papers.arxiv_2609_22066.velReflCLM`, `Papers.arxiv_2609_22066.jetReflCLM`: continuous
  linear coordinate projections on `FieldJet N n × FieldJet N n`.
* `Papers.arxiv_2609_22066.partialVelLoc`, `Papers.arxiv_2609_22066.partialJetLoc`,
  `Papers.arxiv_2609_22066.partialVelRefl`, `Papers.arxiv_2609_22066.partialJetRefl`,
  `Papers.arxiv_2609_22066.fderiv_fieldJetPair_apply`: Fréchet partial derivatives of nonlocal
  Lagrangian densities on `FieldJet N n × FieldJet N n`.
* `Papers.arxiv_2609_22066.eulerLagrangeLocal`,
  `Papers.arxiv_2609_22066.eulerLagrangeReflected`,
  `Papers.arxiv_2609_22066.generalizedEulerLagrange`,
  `Papers.arxiv_2609_22066.generalizedEulerLagrangeRefl`: local, reflected, and generalized
  Euler–Lagrange operators.
* `Papers.arxiv_2609_22066.actionFunctional`, `Papers.arxiv_2609_22066.relativeActionDiff`,
  `Papers.arxiv_2609_22066.hasDerivAt_relativeActionDiff`,
  `Papers.arxiv_2609_22066.stationary_relativeActionDiff_iff_generalizedEulerLagrange`,
  `Papers.arxiv_2609_22066.forall_generalizedEulerLagrange_eq_zero_iff_refl`,
  `Papers.arxiv_2609_22066.generalizedEulerLagrange_of_local`: nonlocal action functional,
  first variation, generalized Euler–Lagrange characterization of stationary fields, reflected
  equivalence, and local limit reduction under standard Lean axioms.

## Source correspondence

Formalizes Section 2 (Part I, lines 92–166) of
`article_arxiv.tex` (`arXiv:2609.22066v1`):

* Eqs. (1)–(2): `actionFunctional`, `relativeActionDiff`.
* Eq. (3): `fderiv_fieldJetPair_apply`, `hasDerivAt_relativeActionDiff_fderiv`.
* Eqs. (8)–(10):
  `eulerLagrangeLocal`, `eulerLagrangeReflected`, `integral_fderiv_spaceTimeJetPair_eq_separated`.
* Eq. (12): `integral_separated_eq_generalizedEulerLagrange`,
  `hasDerivAt_relativeActionDiff`.
* Eq. (13): `generalizedEulerLagrange`,
  `stationary_relativeActionDiff_iff_generalizedEulerLagrange`, `generalizedEulerLagrange_of_local`.
* Eq. (14): `generalizedEulerLagrangeRefl`,
  `forall_generalizedEulerLagrange_eq_zero_iff_refl`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Interval SchwartzMap

namespace Papers.arxiv_2609_22066

/-! ### Continuous Linear Coordinate Projections and Partial Derivatives -/

/-- Continuous linear projection extracting the local velocity `u^α_t(x, t)` from a jet pair. -/
def velLocCLM {N n : ℕ} (α : Fin N) : (FieldJet N n × FieldJet N n) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj α).comp
    ((ContinuousLinearMap.fst ℝ (Fin N → ℝ) (SpatialJet N n)).comp
      (ContinuousLinearMap.fst ℝ (FieldJet N n) (FieldJet N n)))

/-- Continuous linear projection extracting the local spatial jet `u^α_{kx}(x, t)`. -/
def jetLocCLM {N n : ℕ} (α : Fin N) (k : Fin (n + 1)) : (FieldJet N n × FieldJet N n) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj k).comp ((ContinuousLinearMap.proj α).comp
    ((ContinuousLinearMap.snd ℝ (Fin N → ℝ) (SpatialJet N n)).comp
      (ContinuousLinearMap.fst ℝ (FieldJet N n) (FieldJet N n))))

/-- Continuous linear projection extracting the reflected velocity `u^α_t(-x, t)`. -/
def velReflCLM {N n : ℕ} (α : Fin N) : (FieldJet N n × FieldJet N n) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj α).comp
    ((ContinuousLinearMap.fst ℝ (Fin N → ℝ) (SpatialJet N n)).comp
      (ContinuousLinearMap.snd ℝ (FieldJet N n) (FieldJet N n)))

/-- Continuous linear projection extracting the reflected spatial jet `u^α_{kx}(-x, t)`. -/
def jetReflCLM {N n : ℕ} (α : Fin N) (k : Fin (n + 1)) : (FieldJet N n × FieldJet N n) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj k).comp ((ContinuousLinearMap.proj α).comp
    ((ContinuousLinearMap.snd ℝ (Fin N → ℝ) (SpatialJet N n)).comp
      (ContinuousLinearMap.snd ℝ (FieldJet N n) (FieldJet N n))))

@[simp] theorem velLocCLM_apply {N n : ℕ} (α : Fin N) (p : FieldJet N n × FieldJet N n) :
    velLocCLM α p = p.1.1 α := (rfl)
@[simp] theorem jetLocCLM_apply {N n : ℕ} (α : Fin N) (k : Fin (n + 1))
    (p : FieldJet N n × FieldJet N n) : jetLocCLM α k p = p.1.2 α k := (rfl)
@[simp] theorem velReflCLM_apply {N n : ℕ} (α : Fin N) (p : FieldJet N n × FieldJet N n) :
    velReflCLM α p = p.2.1 α := (rfl)
@[simp] theorem jetReflCLM_apply {N n : ℕ} (α : Fin N) (k : Fin (n + 1))
    (p : FieldJet N n × FieldJet N n) : jetReflCLM α k p = p.2.2 α k := (rfl)

/-- Partial derivative `∂L / ∂u^α_t(x, t)` of `L : FieldJet N n × FieldJet N n → ℝ` at `p`. -/
def partialVelLoc {N n : ℕ} (L : FieldJet N n × FieldJet N n → ℝ)
    (p : FieldJet N n × FieldJet N n) (α : Fin N) : ℝ :=
  fderiv ℝ L p ((Pi.single α 1, 0), 0)

/-- Partial derivative `∂L / ∂u^α_{kx}(x, t)` of `L : FieldJet N n × FieldJet N n → ℝ` at `p`. -/
def partialJetLoc {N n : ℕ} (L : FieldJet N n × FieldJet N n → ℝ)
    (p : FieldJet N n × FieldJet N n) (α : Fin N) (k : Fin (n + 1)) : ℝ :=
  fderiv ℝ L p ((0, Pi.single α (Pi.single k 1)), 0)

/-- Partial derivative `∂L / ∂u^α_t(-x, t)` of `L : FieldJet N n × FieldJet N n → ℝ` at `p`. -/
def partialVelRefl {N n : ℕ} (L : FieldJet N n × FieldJet N n → ℝ)
    (p : FieldJet N n × FieldJet N n) (α : Fin N) : ℝ :=
  fderiv ℝ L p (0, (Pi.single α 1, 0))

/-- Partial derivative `∂L / ∂u^α_{kx}(-x, t)` of `L : FieldJet N n × FieldJet N n → ℝ` at `p`. -/
def partialJetRefl {N n : ℕ} (L : FieldJet N n × FieldJet N n → ℝ)
    (p : FieldJet N n × FieldJet N n) (α : Fin N) (k : Fin (n + 1)) : ℝ :=
  fderiv ℝ L p (0, (0, Pi.single α (Pi.single k 1)))

theorem partialVelLoc_def {N n : ℕ} (L : FieldJet N n × FieldJet N n → ℝ)
    (p : FieldJet N n × FieldJet N n) (α : Fin N) :
    partialVelLoc L p α = fderiv ℝ L p ((Pi.single α 1, 0), 0) := (rfl)
theorem partialJetLoc_def {N n : ℕ} (L : FieldJet N n × FieldJet N n → ℝ)
    (p : FieldJet N n × FieldJet N n) (α : Fin N) (k : Fin (n + 1)) :
    partialJetLoc L p α k = fderiv ℝ L p ((0, Pi.single α (Pi.single k 1)), 0) := (rfl)
theorem partialVelRefl_def {N n : ℕ} (L : FieldJet N n × FieldJet N n → ℝ)
    (p : FieldJet N n × FieldJet N n) (α : Fin N) :
    partialVelRefl L p α = fderiv ℝ L p (0, (Pi.single α 1, 0)) := (rfl)
theorem partialJetRefl_def {N n : ℕ} (L : FieldJet N n × FieldJet N n → ℝ)
    (p : FieldJet N n × FieldJet N n) (α : Fin N) (k : Fin (n + 1)) :
    partialJetRefl L p α k = fderiv ℝ L p (0, (0, Pi.single α (Pi.single k 1))) := (rfl)

/-- Evaluate `partialVelLoc` from an explicit `HasFDerivAt` witness for `L`. -/
theorem partialVelLoc_eq_of_hasFDerivAt {N n : ℕ} {L : FieldJet N n × FieldJet N n → ℝ}
    {f : FieldJet N n × FieldJet N n →L[ℝ] ℝ} {p : FieldJet N n × FieldJet N n}
    (h : HasFDerivAt L f p) (α : Fin N) : partialVelLoc L p α = f ((Pi.single α 1, 0), 0) := by
  rw [partialVelLoc_def, h.fderiv]
/-- Evaluate `partialJetLoc` from an explicit `HasFDerivAt` witness for `L`. -/
theorem partialJetLoc_eq_of_hasFDerivAt {N n : ℕ} {L : FieldJet N n × FieldJet N n → ℝ}
    {f : FieldJet N n × FieldJet N n →L[ℝ] ℝ} {p : FieldJet N n × FieldJet N n}
    (h : HasFDerivAt L f p) (α : Fin N) (k : Fin (n + 1)) :
    partialJetLoc L p α k = f ((0, Pi.single α (Pi.single k 1)), 0) := by
  rw [partialJetLoc_def, h.fderiv]
/-- Evaluate `partialVelRefl` from an explicit `HasFDerivAt` witness for `L`. -/
theorem partialVelRefl_eq_of_hasFDerivAt {N n : ℕ} {L : FieldJet N n × FieldJet N n → ℝ}
    {f : FieldJet N n × FieldJet N n →L[ℝ] ℝ} {p : FieldJet N n × FieldJet N n}
    (h : HasFDerivAt L f p) (α : Fin N) : partialVelRefl L p α = f (0, (Pi.single α 1, 0)) := by
  rw [partialVelRefl_def, h.fderiv]
/-- Evaluate `partialJetRefl` from an explicit `HasFDerivAt` witness for `L`. -/
theorem partialJetRefl_eq_of_hasFDerivAt {N n : ℕ} {L : FieldJet N n × FieldJet N n → ℝ}
    {f : FieldJet N n × FieldJet N n →L[ℝ] ℝ} {p : FieldJet N n × FieldJet N n}
    (h : HasFDerivAt L f p) (α : Fin N) (k : Fin (n + 1)) :
    partialJetRefl L p α k = f (0, (0, Pi.single α (Pi.single k 1))) := by
  rw [partialJetRefl_def, h.fderiv]

private lemma vec_basis_decomp {N : ℕ} (v : Fin N → ℝ) :
    v = ∑ α : Fin N, v α • Pi.single α (1 : ℝ) := by
  classical
  ext β; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Fintype.sum_eq_single β (fun α hα ↦ by simp [Pi.single_eq_of_ne hα.symm]),
    Pi.single_eq_same, mul_one]

private lemma spatialJet_basis_decomp {N n : ℕ} (w : SpatialJet N n) :
    w = ∑ α : Fin N, ∑ k : Fin (n + 1), w α k • Pi.single α (Pi.single k (1 : ℝ)) := by
  classical
  ext β j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Fintype.sum_eq_single β (fun α hα ↦ by simp [Pi.single_eq_of_ne hα.symm])]
  simp only [Pi.single_eq_same]
  rw [Fintype.sum_eq_single j (fun k hk ↦ by simp [Pi.single_eq_of_ne hk.symm]),
    Pi.single_eq_same, mul_one]

private lemma fieldJetPair_basis_decomp {N n : ℕ} (v₁ v₂ : FieldJet N n) :
    (v₁, v₂) =
      (∑ α : Fin N, v₁.1 α • ((Pi.single α 1, 0), 0)) +
      (∑ α : Fin N, ∑ k : Fin (n + 1), v₁.2 α k • ((0, Pi.single α (Pi.single k 1)), 0)) +
      (∑ α : Fin N, v₂.1 α • (0, (Pi.single α 1, 0))) +
      (∑ α : Fin N, ∑ k : Fin (n + 1), v₂.2 α k • (0, (0, Pi.single α (Pi.single k 1)))) := by
  let inl₁ := ContinuousLinearMap.inl ℝ (Fin N → ℝ) (SpatialJet N n)
  let inr₁ := ContinuousLinearMap.inr ℝ (Fin N → ℝ) (SpatialJet N n)
  let inl₂ := ContinuousLinearMap.inl ℝ (FieldJet N n) (FieldJet N n)
  let inr₂ := ContinuousLinearMap.inr ℝ (FieldJet N n) (FieldJet N n)
  have hsplit : (v₁, v₂) = inl₂ (inl₁ v₁.1 + inr₁ v₁.2) + inr₂ (inl₁ v₂.1 + inr₁ v₂.2) := by
    ext <;> simp [inl₁, inr₁, inl₂, inr₂]
  rw [hsplit]
  conv_lhs =>
    rw [vec_basis_decomp v₁.1, spatialJet_basis_decomp v₁.2,
      vec_basis_decomp v₂.1, spatialJet_basis_decomp v₂.2]
  simp only [map_add, map_sum, map_smul, inl₁, inr₁, inl₂, inr₂,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, add_assoc]

/-- Coordinate expansion of `fderiv ℝ L p (v₁, v₂)` in terms of the four partial derivatives. -/
theorem fderiv_fieldJetPair_apply {N n : ℕ} (L : FieldJet N n × FieldJet N n → ℝ)
    (p : FieldJet N n × FieldJet N n) (v₁ v₂ : FieldJet N n) :
    fderiv ℝ L p (v₁, v₂) =
      (∑ α : Fin N, partialVelLoc L p α * v₁.1 α) +
      (∑ α : Fin N, ∑ k : Fin (n + 1), partialJetLoc L p α k * v₁.2 α k) +
      (∑ α : Fin N, partialVelRefl L p α * v₂.1 α) +
      (∑ α : Fin N, ∑ k : Fin (n + 1), partialJetRefl L p α k * v₂.2 α k) := by
  conv_lhs => rw [fieldJetPair_basis_decomp v₁ v₂]
  simp only [map_add, map_sum, map_smul, smul_eq_mul, mul_comm,
    partialVelLoc_def, partialJetLoc_def, partialVelRefl_def, partialJetRefl_def]

/-! ### Generalized Euler–Lagrange Operators and Nonlocal Variational Principle -/

/-- Local Euler–Lagrange expression `ℰ_x(u)^α` associated with variations at `x`. -/
def eulerLagrangeLocal {N n : ℕ} (L : FieldJet N n × FieldJet N n → ℝ)
    (u : ℝ → ℝ → Fin N → ℝ) (x t : ℝ) (α : Fin N) : ℝ :=
  (∑ k : Fin (n + 1),
    (-1 : ℝ) ^ (k : ℕ) *
      iteratedDeriv k (fun y ↦ partialJetLoc L (spaceTimeJetPair N n u y t) α k) x) -
  deriv (fun s ↦ partialVelLoc L (spaceTimeJetPair N n u x s) α) t

/-- Reflected Euler–Lagrange expression `ℰ_{-x}(u)^α` associated with variations at `-x`. -/
def eulerLagrangeReflected {N n : ℕ} (L : FieldJet N n × FieldJet N n → ℝ)
    (u : ℝ → ℝ → Fin N → ℝ) (x t : ℝ) (α : Fin N) : ℝ :=
  (∑ k : Fin (n + 1),
    iteratedDeriv k (fun y ↦ partialJetRefl L (spaceTimeJetPair N n u y t) α k) x) -
  deriv (fun s ↦ partialVelRefl L (spaceTimeJetPair N n u x s) α) t

/-- First form of the generalized Euler–Lagrange operator `ℰ_x(u)^α + [ℰ_{-x}(u)^α]_{x ↦ -x}`. -/
def generalizedEulerLagrange {N n : ℕ} (L : FieldJet N n × FieldJet N n → ℝ)
    (u : ℝ → ℝ → Fin N → ℝ) (x t : ℝ) (α : Fin N) : ℝ :=
  eulerLagrangeLocal L u x t α + eulerLagrangeReflected L u (-x) t α

/-- Reflected form of the generalized Euler–Lagrange operator
`ℰ_{-x}(u)^α + [ℰ_x(u)^α]_{x ↦ -x}`. -/
def generalizedEulerLagrangeRefl {N n : ℕ} (L : FieldJet N n × FieldJet N n → ℝ)
    (u : ℝ → ℝ → Fin N → ℝ) (x t : ℝ) (α : Fin N) : ℝ :=
  eulerLagrangeReflected L u x t α + eulerLagrangeLocal L u (-x) t α

theorem eulerLagrangeLocal_def {N n : ℕ} (L : FieldJet N n × FieldJet N n → ℝ)
    (u : ℝ → ℝ → Fin N → ℝ) (x t : ℝ) (α : Fin N) :
    eulerLagrangeLocal L u x t α =
      (∑ k : Fin (n + 1),
        (-1 : ℝ) ^ (k : ℕ) *
          iteratedDeriv k (fun y ↦ partialJetLoc L (spaceTimeJetPair N n u y t) α k) x) -
      deriv (fun s ↦ partialVelLoc L (spaceTimeJetPair N n u x s) α) t := (rfl)
theorem eulerLagrangeReflected_def {N n : ℕ} (L : FieldJet N n × FieldJet N n → ℝ)
    (u : ℝ → ℝ → Fin N → ℝ) (x t : ℝ) (α : Fin N) :
    eulerLagrangeReflected L u x t α =
      (∑ k : Fin (n + 1),
        iteratedDeriv k (fun y ↦ partialJetRefl L (spaceTimeJetPair N n u y t) α k) x) -
      deriv (fun s ↦ partialVelRefl L (spaceTimeJetPair N n u x s) α) t := (rfl)
theorem generalizedEulerLagrange_def {N n : ℕ} (L : FieldJet N n × FieldJet N n → ℝ)
    (u : ℝ → ℝ → Fin N → ℝ) (x t : ℝ) (α : Fin N) :
    generalizedEulerLagrange L u x t α =
      eulerLagrangeLocal L u x t α + eulerLagrangeReflected L u (-x) t α := (rfl)
theorem generalizedEulerLagrangeRefl_def {N n : ℕ} (L : FieldJet N n × FieldJet N n → ℝ)
    (u : ℝ → ℝ → Fin N → ℝ) (x t : ℝ) (α : Fin N) :
    generalizedEulerLagrangeRefl L u x t α =
      eulerLagrangeReflected L u x t α + eulerLagrangeLocal L u (-x) t α := (rfl)

/-- `generalizedEulerLagrangeRefl` at `(x, t)` equals `generalizedEulerLagrange` at `(-x, t)`. -/
@[simp] theorem generalizedEulerLagrangeRefl_eq_neg {N n : ℕ} (L : FieldJet N n × FieldJet N n → ℝ)
    (u : ℝ → ℝ → Fin N → ℝ) (x t : ℝ) (α : Fin N) :
    generalizedEulerLagrangeRefl L u x t α = generalizedEulerLagrange L u (-x) t α := by
  simp only [generalizedEulerLagrangeRefl_def, generalizedEulerLagrange_def, neg_neg, add_comm]

/-- Equivalence of the two forms of the generalized Euler–Lagrange equations across all `x : ℝ`. -/
theorem forall_generalizedEulerLagrange_eq_zero_iff_refl {N n : ℕ}
    (L : FieldJet N n × FieldJet N n → ℝ) (u : ℝ → ℝ → Fin N → ℝ) (t : ℝ) (α : Fin N) :
    (∀ x : ℝ, generalizedEulerLagrange L u x t α = 0) ↔
      (∀ x : ℝ, generalizedEulerLagrangeRefl L u x t α = 0) := by
  constructor
  · intro h x; rw [generalizedEulerLagrangeRefl_eq_neg]; exact h (-x)
  · intro h x; simpa only [generalizedEulerLagrangeRefl_eq_neg, neg_neg] using h (-x)

/-- Reduction to the classical local Euler–Lagrange equation when `L` is local. -/
theorem generalizedEulerLagrange_of_local {N n : ℕ} {L : FieldJet N n × FieldJet N n → ℝ}
    (hloc : ∀ p₁ p₂ : FieldJet N n, L (p₁, p₂) = L (p₁, 0)) (hL : Differentiable ℝ L)
    (u : ℝ → ℝ → Fin N → ℝ) (x t : ℝ) (α : Fin N) :
    generalizedEulerLagrange L u x t α = eulerLagrangeLocal L u x t α := by
  have hvanish : ∀ (p : FieldJet N n × FieldJet N n) (w : FieldJet N n),
      fderiv ℝ L p (0, w) = 0 := by
    intro p w
    have hg : HasFDerivAt (fun q : FieldJet N n ↦ (p.1, q))
        (ContinuousLinearMap.inr ℝ (FieldJet N n) (FieldJet N n)) p.2 :=
      (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
    have hcomp : HasFDerivAt (L ∘ fun q : FieldJet N n ↦ (p.1, q))
        ((fderiv ℝ L p).comp (ContinuousLinearMap.inr ℝ (FieldJet N n) (FieldJet N n))) p.2 :=
      (hL p).hasFDerivAt.comp p.2 hg
    have hconst : (L ∘ fun q : FieldJet N n ↦ (p.1, q)) = fun _ ↦ L (p.1, 0) :=
      funext fun q ↦ hloc p.1 q
    rw [hconst] at hcomp
    exact DFunLike.congr_fun (hcomp.unique (hasFDerivAt_const (L (p.1, 0)) p.2)) w
  have hrefl : eulerLagrangeReflected L u (-x) t α = 0 := by
    have hj : ∀ (k : Fin (n + 1)) (y : ℝ),
        partialJetRefl L (spaceTimeJetPair N n u y t) α k = 0 := fun k y ↦ hvanish _ _
    have hv : ∀ s : ℝ, partialVelRefl L (spaceTimeJetPair N n u (-x) s) α = 0 :=
      fun s ↦ hvanish _ _
    simp [eulerLagrangeReflected_def, hj, hv]
  rw [generalizedEulerLagrange_def, hrefl, add_zero]

/-- Space-time action functional
`S[u] = ∫_{t₁}^{t₂} ∫_{-∞}^∞ L(j^n u(x, t), j^n u(-x, t)) dx dt`. -/
def actionFunctional {N n : ℕ} (L : FieldJet N n × FieldJet N n → ℝ)
    (u : ℝ → ℝ → Fin N → ℝ) (t₁ t₂ : ℝ) : ℝ :=
  ∫ t in t₁..t₂, ∫ x : ℝ, L (spaceTimeJetPair N n u x t)

/-- Relative action difference `S[u + η] - S[u]`. -/
def relativeActionDiff {N n : ℕ} (L : FieldJet N n × FieldJet N n → ℝ)
    (u η : ℝ → ℝ → Fin N → ℝ) (t₁ t₂ : ℝ) : ℝ :=
  ∫ t in t₁..t₂, ∫ x : ℝ,
    (L (spaceTimeJetPair N n (u + η) x t) - L (spaceTimeJetPair N n u x t))

theorem actionFunctional_def {N n : ℕ} (L : FieldJet N n × FieldJet N n → ℝ)
    (u : ℝ → ℝ → Fin N → ℝ) (t₁ t₂ : ℝ) :
    actionFunctional L u t₁ t₂ =
      ∫ t in t₁..t₂, ∫ x : ℝ, L (spaceTimeJetPair N n u x t) := (rfl)
theorem relativeActionDiff_def {N n : ℕ} (L : FieldJet N n × FieldJet N n → ℝ)
    (u η : ℝ → ℝ → Fin N → ℝ) (t₁ t₂ : ℝ) :
    relativeActionDiff L u η t₁ t₂ =
      ∫ t in t₁..t₂, ∫ x : ℝ,
        (L (spaceTimeJetPair N n (u + η) x t) - L (spaceTimeJetPair N n u x t)) := (rfl)

/-- When `u` and `u + η` have integrable densities, `relativeActionDiff` equals
`S[u + η] - S[u]`. -/
theorem relativeActionDiff_eq_actionFunctional_sub {N n : ℕ}
    (L : FieldJet N n × FieldJet N n → ℝ) (u η : ℝ → ℝ → Fin N → ℝ) (t₁ t₂ : ℝ)
    (hint₁ : ∀ t ∈ Set.uIcc t₁ t₂, Integrable (fun x : ℝ ↦ L (spaceTimeJetPair N n (u + η) x t)))
    (hint₀ : ∀ t ∈ Set.uIcc t₁ t₂, Integrable (fun x : ℝ ↦ L (spaceTimeJetPair N n u x t)))
    (ht₁ : IntervalIntegrable (fun t : ℝ ↦ ∫ x : ℝ, L (spaceTimeJetPair N n (u + η) x t))
      volume t₁ t₂)
    (ht₀ : IntervalIntegrable (fun t : ℝ ↦ ∫ x : ℝ, L (spaceTimeJetPair N n u x t))
      volume t₁ t₂) :
    relativeActionDiff L u η t₁ t₂ =
      actionFunctional L (u + η) t₁ t₂ - actionFunctional L u t₁ t₂ := by
  rw [relativeActionDiff_def, actionFunctional_def, actionFunctional_def,
    ← intervalIntegral.integral_sub ht₁ ht₀]
  exact intervalIntegral.integral_congr fun t ht ↦ integral_sub (hint₁ t ht) (hint₀ t ht)

/-! ### First-Variation and Stationarity Proofs -/

private lemma max_one_add_one_le_max_two_mul (n : ℕ) :
    ((max 1 n : ℕ) : WithTop ℕ∞) + 1 ≤ max (2 : WithTop ℕ∞) (2 * (n : WithTop ℕ∞)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp; norm_num
  · exact le_max_of_le_right (by exact_mod_cast (by omega : max 1 n + 1 ≤ 2 * n))

private lemma add_max_one_le_max_two_mul (n : ℕ) :
    (n : WithTop ℕ∞) + ((max 1 n : ℕ) : WithTop ℕ∞) ≤
      max (2 : WithTop ℕ∞) (2 * (n : WithTop ℕ∞)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact le_max_of_le_right (by exact_mod_cast (by omega : n + max 1 n ≤ 2 * n))

private lemma max_one_add_one_le_max_succ (n : ℕ) :
    ((max 1 n : ℕ) : WithTop ℕ∞) + 1 ≤ max (2 : WithTop ℕ∞) ((n : WithTop ℕ∞) + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp; norm_num
  · exact le_max_of_le_right (by exact_mod_cast (by omega : max 1 n + 1 ≤ n + 1))

private lemma max_two_succ_le_infty (n : ℕ) :
    max (2 : WithTop ℕ∞) ((n : WithTop ℕ∞) + 1) ≤ ∞ :=
  max_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    (WithTop.coe_le_coe.mpr (le_top : (n + 1 : ℕ∞) ≤ ⊤))

private lemma contDiff_fderiv_L_jet {N n : ℕ} {L : FieldJet N n × FieldJet N n → ℝ}
    (hL : ContDiff ℝ (max 2 (n + 1)) L) {u : ℝ → ℝ → Fin N → ℝ}
    (hu : ContDiff ℝ (max 2 (2 * n)) (Function.uncurry u)) :
    ContDiff ℝ (max 1 n : ℕ) (fun p : ℝ × ℝ ↦ fderiv ℝ L (spaceTimeJetPair N n u p.1 p.2)) := by
  have hp : ContDiff ℝ (max 1 n : ℕ) (fun p : ℝ × ℝ ↦ spaceTimeJetPair N n u p.1 p.2) :=
    contDiff_spaceTimeJetPair
      (hu.of_le (max_one_add_one_le_max_two_mul n)) (hu.of_le (add_max_one_le_max_two_mul n))
  exact ((hL.of_le (max_one_add_one_le_max_succ n)).fderiv_right le_rfl).comp hp

private lemma continuous_eulerLagrange {N n : ℕ} {L : FieldJet N n × FieldJet N n → ℝ}
    (hL : ContDiff ℝ (max 2 (n + 1)) L) {u : ℝ → ℝ → Fin N → ℝ}
    (hu : ContDiff ℝ (max 2 (2 * n)) (Function.uncurry u)) (α : Fin N) :
    Continuous (fun p : ℝ × ℝ ↦ eulerLagrangeLocal L u p.1 p.2 α) ∧
      Continuous (fun p : ℝ × ℝ ↦ eulerLagrangeReflected L u p.1 p.2 α) := by
  have hdf := contDiff_fderiv_L_jet hL hu
  have hc_vel := fun v : FieldJet N n × FieldJet N n ↦ continuous_deriv_snd_of_contDiff
    ((hdf.clm_apply (contDiff_const (c := v))).of_le (by exact_mod_cast le_max_left 1 n))
  have hc_jet : ∀ (k : Fin (n + 1)) (v : FieldJet N n × FieldJet N n),
      Continuous (fun p : ℝ × ℝ ↦
        iteratedDeriv k (fun y ↦ fderiv ℝ L (spaceTimeJetPair N n u y p.2) v) p.1) := fun k v ↦
    continuous_iteratedDeriv_fst_of_contDiff
      ((hdf.clm_apply contDiff_const).of_le
        (by exact_mod_cast le_trans (Nat.lt_succ_iff.mp k.2) (le_max_right 1 n)))
  exact ⟨(continuous_finsetSum _ fun k _ ↦ continuous_const.mul (hc_jet k _)).sub (hc_vel _),
    (continuous_finsetSum _ fun k _ ↦ hc_jet k _).sub (hc_vel _)⟩

/-- First-variation derivative of `relativeActionDiff` at `ε = 0` in Fréchet form. -/
theorem hasDerivAt_relativeActionDiff_fderiv {N n : ℕ} {L : FieldJet N n × FieldJet N n → ℝ}
    (hL : ContDiff ℝ (max 2 (n + 1)) L) {u η : ℝ → ℝ → Fin N → ℝ}
    (hu : ContDiff ℝ (max 2 (2 * n)) (Function.uncurry u))
    (hη : ContDiff ℝ (max 2 (n + 1)) (Function.uncurry η))
    (hηsupp : HasCompactSupport (Function.uncurry η)) (t₁ t₂ : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ relativeActionDiff L u (ε • η) t₁ t₂)
      (∫ t in t₁..t₂, ∫ x : ℝ,
        fderiv ℝ L (spaceTimeJetPair N n u x t) (spaceTimeJetPair N n η x t)) 0 := by
  have hu_jet : ContDiff ℝ (max 1 n : ℕ) (fun p : ℝ × ℝ ↦ spaceTimeJetPair N n u p.1 p.2) :=
    contDiff_spaceTimeJetPair
      (hu.of_le (max_one_add_one_le_max_two_mul n)) (hu.of_le (add_max_one_le_max_two_mul n))
  have hη_jet : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ spaceTimeJetPair N n η p.1 p.2) :=
    contDiff_spaceTimeJetPair (hη.of_le (le_max_left _ _)) (hη.of_le (le_max_right _ _))
  have hη_le : ContDiff ℝ (max 1 n) (Function.uncurry η) :=
    hη.of_le (max_le ((one_le_two : (1 : WithTop ℕ∞) ≤ 2).trans (le_max_left _ _))
      ((le_self_add : (n : WithTop ℕ∞) ≤ n + 1).trans (le_max_right _ _)))
  have hu_le : ContDiff ℝ (max 1 n) (Function.uncurry u) :=
    hu.of_le ((le_add_right le_rfl).trans (max_one_add_one_le_max_two_mul n))
  have hL1 : ContDiff ℝ 1 L :=
    hL.of_le ((one_le_two : (1 : WithTop ℕ∞) ≤ 2).trans (le_max_left _ _))
  let Φ : ℝ × ℝ × ℝ → ℝ := fun q ↦
    L (spaceTimeJetPair N n u q.2.1 q.2.2 + q.1 • spaceTimeJetPair N n η q.2.1 q.2.2) -
      L (spaceTimeJetPair N n u q.2.1 q.2.2)
  have hΦ : ContDiff ℝ 1 Φ := by
    have hu1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ spaceTimeJetPair N n u p.1 p.2) :=
      hu_jet.of_le (by exact_mod_cast le_max_left 1 n)
    exact (hL1.comp ((hu1.comp contDiff_snd).add
      (contDiff_fst.smul (hη_jet.comp contDiff_snd)))).sub (hL1.comp (hu1.comp contDiff_snd))
  let DΦ : ℝ × ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ Φ q (1, (0 : ℝ × ℝ))
  have hDΦ_cont : Continuous DΦ := (hΦ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hΦ_deriv : ∀ ε x t : ℝ, HasDerivAt (fun ε' : ℝ ↦ Φ (ε', x, t)) (DΦ (ε, x, t)) ε := by
    intro ε x t
    dsimp only [DΦ]
    simpa only [Function.comp_def, ContinuousLinearMap.inl_apply] using
      (hΦ.differentiable one_ne_zero (ε, x, t)).hasFDerivAt.comp_hasDerivAt ε
        (hasFDerivAt_prodMk_left ε (x, t)).hasDerivAt
  obtain ⟨R, _, hRvan⟩ := compactSupport_jet_vanish (N := N) (n := n) hηsupp
  have hΦ_van : ∀ (ε x t : ℝ), x ∉ Set.Ioc (-R) R → Φ (ε, x, t) = 0 := fun ε x t hx ↦ by
    simp [Φ, hRvan x t hx]
  have hDΦ_van : ∀ (ε x t : ℝ), x ∉ Set.Ioc (-R) R → DΦ (ε, x, t) = 0 := fun ε x t hx ↦ by
    have hconst : (fun ε' : ℝ ↦ Φ (ε', x, t)) = fun _ ↦ 0 := funext fun ε' ↦ hΦ_van ε' x t hx
    have hd := hΦ_deriv ε x t; rw [hconst] at hd; exact hd.unique (hasDerivAt_const ε 0)
  have hDΦ_zero : ∀ x t : ℝ,
      DΦ (0, x, t) = fderiv ℝ L (spaceTimeJetPair N n u x t) (spaceTimeJetPair N n η x t) := by
    intro x t
    let p₀ := spaceTimeJetPair N n u x t; let v₀ := spaceTimeJetPair N n η x t
    have hline : HasDerivAt (fun ε : ℝ ↦ p₀ + ε • v₀) v₀ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v₀).const_add p₀
    have hdL : HasFDerivAt L (fderiv ℝ L (p₀ + (0 : ℝ) • v₀)) (p₀ + (0 : ℝ) • v₀) :=
      (hL1.differentiable one_ne_zero _).hasFDerivAt
    exact (hΦ_deriv 0 x t).unique (by
      simpa [Φ, p₀, v₀] using (hdL.comp_hasDerivAt 0 hline).sub_const (L p₀))
  let G : ℝ → ℝ → ℝ := fun ε t ↦ ∫ x : ℝ, Φ (ε, x, t)
  let G' : ℝ → ℝ → ℝ := fun ε t ↦ ∫ x : ℝ, DΦ (ε, x, t)
  have hG_cont : Continuous (fun q : ℝ × ℝ ↦ G q.1 q.2) :=
    continuous_integral_of_vanish_outside_Icc (R := R)
      (hΦ.continuous.comp (continuous_fst.fst.prodMk (continuous_snd.prodMk continuous_fst.snd)))
      (fun q x hx ↦ hΦ_van q.1 x q.2 fun hm ↦ hx (Ioc_subset_Icc_self hm))
  have hG'_cont : Continuous (fun q : ℝ × ℝ ↦ G' q.1 q.2) :=
    continuous_integral_of_vanish_outside_Icc (R := R)
      (hDΦ_cont.comp (continuous_fst.fst.prodMk (continuous_snd.prodMk continuous_fst.snd)))
      (fun q x hx ↦ hDΦ_van q.1 x q.2 fun hm ↦ hx (Ioc_subset_Icc_self hm))
  have hG_diff : ∀ ε t : ℝ, HasDerivAt (fun ε' : ℝ ↦ G ε' t) (G' ε t) ε := by
    intro ε t
    have hΦt : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ Φ (p.1, p.2, t)) :=
      hΦ.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
    have hinner := TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn
      isOpen_univ hΦt.contDiffOn (subset_univ _) (x₀ := ε) (a := -R) (b := R)
    have hGe : (fun ε' : ℝ ↦ G ε' t) = fun ε' : ℝ ↦ ∫ x in (-R)..R, Φ (ε', x, t) := by
      ext ε'; rw [intervalIntegral.integral_of_le (by linarith),
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ hΦ_van ε' x t hx)]
    have hpt : ∀ x : ℝ, fderiv ℝ (fun p : ℝ × ℝ ↦ Φ (p.1, p.2, t)) (ε, x) ((1 : ℝ), (0 : ℝ)) =
        DΦ (ε, x, t) := fun x ↦ by
      have hd : HasDerivAt (fun ε' : ℝ ↦ Φ (ε', x, t))
          (fderiv ℝ (fun p : ℝ × ℝ ↦ Φ (p.1, p.2, t)) (ε, x) ((1 : ℝ), (0 : ℝ))) ε := by
        simpa only [Function.comp_def, ContinuousLinearMap.inl_apply] using
          (hΦt.differentiable one_ne_zero (ε, x)).hasFDerivAt.comp_hasDerivAt ε
            (hasFDerivAt_prodMk_left ε x).hasDerivAt
      exact hd.unique (hΦ_deriv ε x t)
    rw [hGe]; refine hinner.2.congr_deriv ?_; simp_rw [hpt]
    rw [intervalIntegral.integral_of_le (by linarith),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ hDΦ_van ε x t hx)]
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℝ) 1).prod
    (isCompact_uIcc (a := t₁) (b := t₂))).exists_bound_of_continuousOn hG'_cont.continuousOn
  have houter := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one)
    (Filter.Eventually.of_forall fun ε ↦
      (hG_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hG_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
    ((hG'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t ht ε hε ↦ hC (ε, t) ⟨hε, Set.uIoc_subset_uIcc ht⟩)
    (intervalIntegrable_const (μ := volume))
    (Filter.Eventually.of_forall fun t _ ε _ ↦ hG_diff ε t)).2
  have hrel_eq : (fun ε : ℝ ↦ relativeActionDiff L u (ε • η) t₁ t₂) =
      fun ε : ℝ ↦ ∫ t in t₁..t₂, G ε t := by
    ext ε; rw [relativeActionDiff_def]
    refine intervalIntegral.integral_congr fun t _ ↦ integral_congr_ae (.of_forall fun x ↦ ?_)
    have hlin : spaceTimeJetPair N n (u + ε • η) x t =
        spaceTimeJetPair N n u x t + ε • spaceTimeJetPair N n η x t := by
      rw [spaceTimeJetPair_add N n hu_le
        (show ContDiff ℝ (max 1 n) (Function.uncurry (ε • η)) from hη_le.const_smul ε),
        spaceTimeJetPair_const_smul]
    simp [Φ, hlin]
  rw [hrel_eq]
  exact houter.congr_deriv (intervalIntegral.integral_congr fun t _ ↦
    integral_congr_ae (.of_forall fun x ↦ hDΦ_zero x t))

private lemma hasCompactSupport_of_vanish_outside {f : ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hSc : IsCompact S) (hvan : ∀ p : ℝ × ℝ, p ∉ S → f p.1 p.2 = 0) :
    HasCompactSupport (Function.uncurry f) :=
  IsCompact.of_isClosed_subset hSc (isClosed_tsupport (Function.uncurry f))
    (closure_minimal (fun p hp ↦ by
      simp only [Function.mem_support] at hp; by_contra hnot; exact hp (hvan p hnot)) hSc.isClosed)

private lemma hasCompactSupport_slice_x {E : Type*} [Zero E] {f : ℝ × ℝ → E}
    (hf : HasCompactSupport f) (t : ℝ) : HasCompactSupport (fun x : ℝ ↦ f (x, t)) :=
  IsCompact.of_isClosed_subset (hf.isCompact.image continuous_fst) (isClosed_tsupport _)
    (closure_minimal (fun x hx ↦ ⟨(x, t), subset_tsupport f hx, rfl⟩)
      (hf.isCompact.image continuous_fst).isClosed)

private lemma continuous_and_hasCompactSupport_mul_of_vanish {f g : ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hSc : IsCompact S) (hf : Continuous (Function.uncurry f))
    (hg : Continuous (Function.uncurry g)) (hvan : ∀ p : ℝ × ℝ, p ∉ S → g p.1 p.2 = 0) :
    Continuous (Function.uncurry fun x t ↦ f x t * g x t) ∧
      HasCompactSupport (Function.uncurry fun x t ↦ f x t * g x t) :=
  ⟨hf.mul hg, hasCompactSupport_of_vanish_outside hSc fun p hp ↦ by simp [hvan p hp]⟩

private lemma continuous_and_hasCompactSupport_sum {ι : Type*} (s : Finset ι) {g : ι → ℝ → ℝ → ℝ}
    (hgc : ∀ i ∈ s, Continuous (Function.uncurry (g i)))
    (hgs : ∀ i ∈ s, HasCompactSupport (Function.uncurry (g i))) :
    Continuous (Function.uncurry fun x t ↦ ∑ i ∈ s, g i x t) ∧
      HasCompactSupport (Function.uncurry fun x t ↦ ∑ i ∈ s, g i x t) := by
  refine ⟨?_, ?_⟩
  · have heq : Function.uncurry (fun x t ↦ ∑ i ∈ s, g i x t) =
        fun p : ℝ × ℝ ↦ ∑ i ∈ s, Function.uncurry (g i) p := rfl
    rw [heq]; exact continuous_finsetSum s hgc
  · refine hasCompactSupport_of_vanish_outside
      (s.isCompact_biUnion fun i hi ↦ (hgs i hi).isCompact)
      fun p hp ↦ Finset.sum_eq_zero fun i hi ↦ ?_
    exact image_eq_zero_of_notMem_tsupport (f := Function.uncurry (g i)) (x := p)
      fun hm ↦ hp (Set.mem_iUnion₂.mpr ⟨i, hi, hm⟩)

private lemma doubleIntegral_add {f g : ℝ → ℝ → ℝ} {t₁ t₂ : ℝ}
    (hfc : Continuous (Function.uncurry f)) (hfs : HasCompactSupport (Function.uncurry f))
    (hgc : Continuous (Function.uncurry g)) (hgs : HasCompactSupport (Function.uncurry g)) :
    (∫ t in t₁..t₂, ∫ x : ℝ, (f x t + g x t)) =
      (∫ t in t₁..t₂, ∫ x : ℝ, f x t) + (∫ t in t₁..t₂, ∫ x : ℝ, g x t) := by
  have hint : ∀ {h : ℝ → ℝ → ℝ}, Continuous (Function.uncurry h) →
      HasCompactSupport (Function.uncurry h) →
      (∀ t : ℝ, Integrable (fun x : ℝ ↦ h x t)) ∧
        IntervalIntegrable (fun t : ℝ ↦ ∫ x : ℝ, h x t) volume t₁ t₂ := by
    intro h hhc hhs
    refine ⟨fun t ↦
      (hhc.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
        (hasCompactSupport_slice_x hhs t), ?_⟩
    exact (continuousOn_integral_of_compact_support (f := fun t x ↦ h x t) (μ := volume)
      (hhs.isCompact.image continuous_fst) (hhc.comp continuous_swap).continuousOn fun t x _ hx ↦
        image_eq_zero_of_notMem_tsupport (f := Function.uncurry h) (x := (x, t))
          fun hm ↦ hx (mem_image_of_mem Prod.fst hm)).intervalIntegrable
  rw [← intervalIntegral.integral_add (hint hfc hfs).2 (hint hgc hgs).2]
  exact intervalIntegral.integral_congr fun t _ ↦
    integral_add ((hint hfc hfs).1 t) ((hint hgc hgs).1 t)

private lemma doubleIntegral_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ → ℝ} {t₁ t₂ : ℝ}
    (hc : ∀ i ∈ s, Continuous (Function.uncurry (f i)))
    (hs : ∀ i ∈ s, HasCompactSupport (Function.uncurry (f i))) :
    (∫ t in t₁..t₂, ∫ x : ℝ, ∑ i ∈ s, f i x t) =
      ∑ i ∈ s, ∫ t in t₁..t₂, ∫ x : ℝ, f i x t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsum := continuous_and_hasCompactSupport_sum s
      (fun i hi ↦ hc i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))
    simp_rw [Finset.sum_insert ha]
    rw [doubleIntegral_add (hc a (Finset.mem_insert_self a s))
      (hs a (Finset.mem_insert_self a s)) hsum.1 hsum.2,
      ih (fun i hi ↦ hc i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))]

private lemma swap_interval_integral_of_compactSupport {F : ℝ → ℝ → ℝ} {t₁ t₂ : ℝ} (ht₁₂ : t₁ < t₂)
    (hFc : Continuous (Function.uncurry F)) (hFsupp : HasCompactSupport (Function.uncurry F))
    (hFsub : tsupport (Function.uncurry F) ⊆ Set.univ ×ˢ Set.Ioo t₁ t₂) :
    (∫ t in t₁..t₂, ∫ x : ℝ, F x t) = ∫ x : ℝ, ∫ t in t₁..t₂, F x t := by
  have hvan : ∀ x t : ℝ, t ∉ Set.Ioc t₁ t₂ → F x t = 0 := fun x t ht ↦
    image_eq_zero_of_notMem_tsupport (f := Function.uncurry F) (x := (x, t))
      fun hm ↦ ht (Ioo_subset_Ioc_self (hFsub hm).2)
  have houter : ∀ x : ℝ, (∫ t in t₁..t₂, F x t) = ∫ t : ℝ, F x t := fun x ↦ by
    rw [intervalIntegral.integral_of_le ht₁₂.le,
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht ↦ hvan x t ht)]
  simp_rw [houter]
  rw [intervalIntegral.integral_of_le ht₁₂.le,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht ↦ by simp [hvan _ t ht])]
  exact MeasureTheory.integral_integral_swap_of_hasCompactSupport
    (f := fun t x ↦ F x t) (hFc.comp continuous_swap)
    (hFsupp.comp_homeomorph (Homeomorph.prodComm ℝ ℝ))

private lemma intervalIntegral_mul_deriv_eq_neg {a ζ : ℝ → ℝ} {t₁ t₂ : ℝ}
    (ha : ContDiff ℝ 1 a) (hζ : ContDiff ℝ 1 ζ) (ht1 : ζ t₁ = 0) (ht2 : ζ t₂ = 0) :
    (∫ t in t₁..t₂, a t * deriv ζ t) = ∫ t in t₁..t₂, (-deriv a t) * ζ t := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t _ ↦ (ha.differentiable one_ne_zero t).hasDerivAt)
    (fun t _ ↦ (hζ.differentiable one_ne_zero t).hasDerivAt)
    ((ha.continuous_deriv le_rfl).intervalIntegrable t₁ t₂)
    ((hζ.continuous_deriv le_rfl).intervalIntegrable t₁ t₂)
  rw [ht1, ht2, mul_zero, mul_zero, sub_self, zero_sub, ← intervalIntegral.integral_neg] at h
  simpa only [neg_mul] using h

/-- Separation of the first variation into local and reflected Euler–Lagrange integrals. -/
theorem integral_fderiv_spaceTimeJetPair_eq_separated {N n : ℕ}
    {L : FieldJet N n × FieldJet N n → ℝ} (hL : ContDiff ℝ (max 2 (n + 1)) L)
    {u η : ℝ → ℝ → Fin N → ℝ}
    (hu : ContDiff ℝ (max 2 (2 * n)) (Function.uncurry u))
    (hη : ContDiff ℝ (max 2 (n + 1)) (Function.uncurry η))
    (hηsupp : HasCompactSupport (Function.uncurry η)) {t₁ t₂ : ℝ}
    (hηsub : tsupport (Function.uncurry η) ⊆ Set.univ ×ˢ Set.Ioo t₁ t₂) :
    (∫ t in t₁..t₂, ∫ x : ℝ,
        fderiv ℝ L (spaceTimeJetPair N n u x t) (spaceTimeJetPair N n η x t)) =
      ∫ t in t₁..t₂, ∫ x : ℝ, ∑ α : Fin N,
        (eulerLagrangeLocal L u x t α * η x t α +
          eulerLagrangeReflected L u x t α * η (-x) t α) := by
  rcases le_or_gt t₂ t₁ with ht₁₂ | ht₁₂
  · have hη0 : η = 0 := by
      ext x t α
      have hmt : tsupport (Function.uncurry η) = ∅ := by
        rw [Ioo_eq_empty (not_lt.mpr ht₁₂), prod_empty, subset_empty_iff] at hηsub; exact hηsub
      exact congrFun (image_eq_zero_of_notMem_tsupport (f := Function.uncurry η)
        (x := (x, t)) (by simp [hmt])) α
    subst hη0; simp
  have hdf := contDiff_fderiv_L_jet hL hu
  have hdf1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ fderiv ℝ L (spaceTimeJetPair N n u p.1 p.2)) :=
    hdf.of_le (by exact_mod_cast le_max_left 1 n)
  have hη1 : ContDiff ℝ ((0 : ℕ) + 1) (Function.uncurry η) :=
    hη.of_le ((one_le_two : (1 : WithTop ℕ∞) ≤ 2).trans (le_max_left _ _))
  have hηn : ContDiff ℝ (n + 1) (Function.uncurry η) := hη.of_le (le_max_right _ _)
  let K_refl : Set (ℝ × ℝ) := (Homeomorph.prodCongr (Homeomorph.neg ℝ) (Homeomorph.refl ℝ)) ''
    tsupport (Function.uncurry η)
  have hK_refl_c : IsCompact K_refl :=
    hηsupp.isCompact.image (Homeomorph.prodCongr (Homeomorph.neg ℝ) (Homeomorph.refl ℝ)).continuous
  have hK_refl_sub : K_refl ⊆ Set.univ ×ˢ Set.Ioo t₁ t₂ := by
    rintro _ ⟨⟨x, t⟩, hm, rfl⟩; exact ⟨mem_univ _, (hηsub hm).2⟩
  have hopen : IsOpen {z : ℝ × ℝ | z ∉ tsupport (Function.uncurry η)} :=
    (isClosed_tsupport (Function.uncurry η)).isOpen_compl
  have hη_van : ∀ p : ℝ × ℝ, p ∉ tsupport (Function.uncurry η) →
      η p.1 p.2 = 0 ∧ ∀ α : Fin N, timeDeriv η α p.1 p.2 = 0 := by
    intro p hpK
    refine ⟨image_eq_zero_of_notMem_tsupport (f := Function.uncurry η) (x := p) hpK, fun α ↦ ?_⟩
    have hs_ev : (fun s : ℝ ↦ η p.1 s α) =ᶠ[𝓝 p.2] 0 := by
      filter_upwards [(hopen.preimage (continuous_const.prodMk continuous_id)).mem_nhds hpK]
        with s hs
      exact congrFun (image_eq_zero_of_notMem_tsupport (f := Function.uncurry η)
        (x := (p.1, s)) hs) α
    rw [timeDeriv_def, hs_ev.deriv_eq, deriv_zero, Pi.zero_apply]
  have hη_refl_van : ∀ p : ℝ × ℝ, p ∉ K_refl →
      η (-p.1) p.2 = 0 ∧ ∀ α : Fin N, timeDeriv η α (-p.1) p.2 = 0 := fun p hpK ↦
    hη_van (-p.1, p.2) fun hm ↦ hpK ⟨(-p.1, p.2), hm, by simp⟩
  have hη_jv : ∀ (p : ℝ × ℝ) (α : Fin N) (k : Fin (n + 1)),
      p ∉ tsupport (Function.uncurry η) → spaceIterDeriv k η α p.1 p.2 = 0 := by
    intro p α k hp
    have hy_ev : (fun y : ℝ ↦ η y p.2 α) =ᶠ[𝓝 p.1] 0 := by
      filter_upwards [(hopen.preimage (continuous_id.prodMk continuous_const)).mem_nhds hp]
        with y hy
      exact congrFun (image_eq_zero_of_notMem_tsupport (f := Function.uncurry η)
        (x := (y, p.2)) hy) α
    rw [spaceIterDeriv_def, _root_.Filter.EventuallyEq.iteratedDeriv_eq (k : ℕ) hy_ev,
      iteratedDeriv_const_zero]
  have hsub_of_van : ∀ {f : ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)}, IsCompact S →
      S ⊆ Set.univ ×ˢ Set.Ioo t₁ t₂ → (∀ p : ℝ × ℝ, p ∉ S → f p.1 p.2 = 0) →
      tsupport (Function.uncurry f) ⊆ Set.univ ×ˢ Set.Ioo t₁ t₂ := fun hSc hSsub hvan ↦
    (closure_minimal (fun p hp ↦ by
      simp only [Function.mem_support] at hp; by_contra hnot; exact hp (hvan p hnot))
      hSc.isClosed).trans hSsub
  have hη_c : ∀ α : Fin N, Continuous (fun p : ℝ × ℝ ↦ η p.1 p.2 α) := fun α ↦
    ((contDiff_pi.mp hη1) α).continuous
  have hη_t : ∀ α : Fin N, Continuous (fun p : ℝ × ℝ ↦ timeDeriv η α p.1 p.2) := fun α ↦
    (contDiff_timeDeriv hη1 α).continuous
  have hη_j : ∀ (α : Fin N) (k : Fin (n + 1)),
      Continuous (fun p : ℝ × ℝ ↦ spaceIterDeriv k η α p.1 p.2) := fun α k ↦
    (contDiff_spaceIterDeriv (k := k) (m := 1)
      (hηn.of_le (by
        rw [Nat.cast_one]
        exact add_le_add_left (Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.2)) 1))
      α).continuous
  have hη_slice_supp : ∀ (t : ℝ) (α : Fin N), HasCompactSupport (fun y : ℝ ↦ η y t α) := fun t α ↦
    (hasCompactSupport_slice_x hηsupp t).mono fun y hy ↦ by
      simp only [Function.mem_support] at hy ⊢; exact fun h0 ↦ hy (by simpa using congrFun h0 α)
  have hη_slice_cd : ∀ (t : ℝ) (α : Fin N) (k : Fin (n + 1)),
      ContDiff ℝ k (fun y : ℝ ↦ η y t α) := fun t α k ↦
    (((contDiff_pi.mp (hηn.of_le
      ((Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.2)).trans le_self_add))) α).comp
      (contDiff_id.prodMk contDiff_const))
  have hjet_cd : ∀ (k : Fin (n + 1)) (v : FieldJet N n × FieldJet N n) (t : ℝ),
      ContDiff ℝ k (fun y : ℝ ↦ fderiv ℝ L (spaceTimeJetPair N n u y t) v) := fun k v t ↦
    ((hdf.clm_apply (contDiff_const (c := v))).comp (contDiff_id.prodMk contDiff_const)).of_le
      (by exact_mod_cast le_trans (Nat.lt_succ_iff.mp k.2) (le_max_right 1 n))
  have hvel_ibp : ∀ (A : ℝ → ℝ → ℝ), ContDiff ℝ 1 (Function.uncurry A) →
      (∀ α : Fin N,
        (∫ t in t₁..t₂, ∫ x : ℝ, A x t * timeDeriv η α x t) =
          ∫ t in t₁..t₂, ∫ x : ℝ, (-deriv (fun s ↦ A x s) t) * η x t α) ∧
      (∀ α : Fin N,
        (∫ t in t₁..t₂, ∫ x : ℝ, A x t * timeDeriv η α (-x) t) =
          ∫ t in t₁..t₂, ∫ x : ℝ, (-deriv (fun s ↦ A x s) t) * η (-x) t α) := by
    intro A hA
    have hA_d := continuous_deriv_snd_of_contDiff hA
    have hA_t : ∀ x : ℝ, ContDiff ℝ 1 (fun t : ℝ ↦ A x t) :=
      fun x ↦ hA.comp (contDiff_const.prodMk contDiff_id)
    have hη_t_cd : ∀ (x : ℝ) (α : Fin N), ContDiff ℝ 1 (fun t : ℝ ↦ η x t α) :=
      fun x α ↦ ((contDiff_pi.mp hη1) α).comp (contDiff_const.prodMk contDiff_id)
    have hη_bd : ∀ (x : ℝ) (α : Fin N), η x t₁ α = 0 ∧ η x t₂ α = 0 := fun x α ↦
      ⟨congrFun (hη_van (x, t₁) (fun hm ↦ (hηsub hm).2.1.ne rfl)).1 α,
       congrFun (hη_van (x, t₂) (fun hm ↦ (hηsub hm).2.2.ne rfl)).1 α⟩
    have hswap : ∀ {ζ : ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)}, IsCompact S →
        S ⊆ Set.univ ×ˢ Set.Ioo t₁ t₂ → Continuous (Function.uncurry ζ) →
        Continuous (Function.uncurry fun x t ↦ deriv (fun s ↦ ζ x s) t) →
        (∀ p ∉ S, ζ p.1 p.2 = 0 ∧ deriv (fun s ↦ ζ p.1 s) p.2 = 0) →
        (∀ x : ℝ, ContDiff ℝ 1 (fun t : ℝ ↦ ζ x t) ∧ ζ x t₁ = 0 ∧ ζ x t₂ = 0) →
        (∫ t in t₁..t₂, ∫ x : ℝ, A x t * deriv (fun s ↦ ζ x s) t) =
          ∫ t in t₁..t₂, ∫ x : ℝ, (-deriv (fun s ↦ A x s) t) * ζ x t := by
      intro ζ S hSc hSsub hζc hζd hζv hζx
      have h1v : ∀ p ∉ S, A p.1 p.2 * deriv (fun s ↦ ζ p.1 s) p.2 = 0 :=
        fun p hp ↦ by simp [(hζv p hp).2]
      have h2v : ∀ p ∉ S, (-deriv (fun s ↦ A p.1 s) p.2) * ζ p.1 p.2 = 0 :=
        fun p hp ↦ by simp [(hζv p hp).1]
      rw [swap_interval_integral_of_compactSupport ht₁₂
            (show Continuous (Function.uncurry fun x t ↦ A x t * deriv (fun s ↦ ζ x s) t) from
              hA.continuous.mul hζd)
            (hasCompactSupport_of_vanish_outside hSc h1v) (hsub_of_van hSc hSsub h1v),
        swap_interval_integral_of_compactSupport ht₁₂
            (show Continuous (Function.uncurry fun x t ↦ (-deriv (fun s ↦ A x s) t) * ζ x t) from
              hA_d.neg.mul hζc)
            (hasCompactSupport_of_vanish_outside hSc h2v) (hsub_of_van hSc hSsub h2v)]
      exact integral_congr_ae (.of_forall fun x ↦
        intervalIntegral_mul_deriv_eq_neg (hA_t x) (hζx x).1 (hζx x).2.1 (hζx x).2.2)
    refine ⟨fun α ↦ by
        simp_rw [timeDeriv_def]
        exact hswap (ζ := fun x t ↦ η x t α) hηsupp.isCompact hηsub (hη_c α)
          (by simpa only [Function.uncurry_def, timeDeriv_def] using hη_t α)
          (fun p hp ↦ ⟨congrFun (hη_van p hp).1 α,
            by simpa [timeDeriv_def] using (hη_van p hp).2 α⟩)
          (fun x ↦ ⟨hη_t_cd x α, hη_bd x α⟩),
      fun α ↦ by
        simp_rw [timeDeriv_def]
        exact hswap (ζ := fun x t ↦ η (-x) t α) hK_refl_c hK_refl_sub
          (show Continuous (Function.uncurry fun x t ↦ η (-x) t α) from
            by simpa only [Function.uncurry_def, Function.comp_def, Pi.neg_apply] using
              (hη_c α).comp (continuous_fst.neg.prodMk continuous_snd))
          (show Continuous (Function.uncurry fun x t ↦ deriv (fun s ↦ η (-x) s α) t) from by
            simpa only [Function.uncurry_def, Function.comp_def, timeDeriv_def, Pi.neg_apply] using
              (hη_t α).comp (continuous_fst.neg.prodMk continuous_snd))
          (fun p hp ↦ ⟨congrFun (hη_refl_van p hp).1 α,
            by simpa [timeDeriv_def] using (hη_refl_van p hp).2 α⟩)
          (fun x ↦ ⟨hη_t_cd (-x) α, hη_bd (-x) α⟩)⟩
  let A1 : Fin N → ℝ → ℝ → ℝ := fun α x t ↦
    partialVelLoc L (spaceTimeJetPair N n u x t) α * timeDeriv η α x t
  let A2 : Fin N → Fin (n + 1) → ℝ → ℝ → ℝ := fun α k x t ↦
    partialJetLoc L (spaceTimeJetPair N n u x t) α k * spaceIterDeriv k η α x t
  let A3 : Fin N → ℝ → ℝ → ℝ := fun α x t ↦
    partialVelRefl L (spaceTimeJetPair N n u x t) α * timeDeriv η α (-x) t
  let A4 : Fin N → Fin (n + 1) → ℝ → ℝ → ℝ := fun α k x t ↦
    partialJetRefl L (spaceTimeJetPair N n u x t) α k * spaceIterDeriv k η α (-x) t
  let B1 : Fin N → ℝ → ℝ → ℝ := fun α x t ↦
    (-deriv (fun s ↦ partialVelLoc L (spaceTimeJetPair N n u x s) α) t) * η x t α
  let B2 : Fin N → Fin (n + 1) → ℝ → ℝ → ℝ := fun α k x t ↦
    (-1 : ℝ) ^ (k : ℕ) *
      iteratedDeriv k (fun y ↦ partialJetLoc L (spaceTimeJetPair N n u y t) α k) x * η x t α
  let B3 : Fin N → ℝ → ℝ → ℝ := fun α x t ↦
    (-deriv (fun s ↦ partialVelRefl L (spaceTimeJetPair N n u x s) α) t) * η (-x) t α
  let B4 : Fin N → Fin (n + 1) → ℝ → ℝ → ℝ := fun α k x t ↦
    iteratedDeriv k (fun y ↦ partialJetRefl L (spaceTimeJetPair N n u y t) α k) x * η (-x) t α
  have hc_jet : ∀ (k : Fin (n + 1)) (v : FieldJet N n × FieldJet N n),
      Continuous (fun p : ℝ × ℝ ↦
        iteratedDeriv k (fun y ↦ fderiv ℝ L (spaceTimeJetPair N n u y p.2) v) p.1) := fun k v ↦
    continuous_iteratedDeriv_fst_of_contDiff
      ((hdf.clm_apply (contDiff_const (c := v))).of_le
        (by exact_mod_cast le_trans (Nat.lt_succ_iff.mp k.2) (le_max_right 1 n)))
  have hc_vel := fun v : FieldJet N n × FieldJet N n ↦
    continuous_deriv_snd_of_contDiff (hdf1.clm_apply (contDiff_const (c := v)))
  let ContCS := fun (f : ℝ → ℝ → ℝ) ↦
    Continuous (Function.uncurry f) ∧ HasCompactSupport (Function.uncurry f)
  have hcsK := fun {f g : ℝ → ℝ → ℝ} hf hg hv ↦
    continuous_and_hasCompactSupport_mul_of_vanish hηsupp.isCompact (f := f) (g := g) hf hg hv
  have hcsKr := fun {f g : ℝ → ℝ → ℝ} hf hg hv ↦
    continuous_and_hasCompactSupport_mul_of_vanish hK_refl_c (f := f) (g := g) hf hg hv
  have hA1 : ∀ α, ContCS (A1 α) := fun α ↦
    hcsK (hdf.continuous.clm_apply continuous_const) (hη_t α) fun p hp ↦ (hη_van p hp).2 α
  have hA2 : ∀ α k, ContCS (A2 α k) := fun α k ↦
    hcsK (hdf.continuous.clm_apply continuous_const) (hη_j α k) fun p hp ↦ hη_jv p α k hp
  have hA3 : ∀ α, ContCS (A3 α) := fun α ↦ hcsKr (hdf.continuous.clm_apply continuous_const)
    ((hη_t α).comp (continuous_fst.neg.prodMk continuous_snd)) fun p hp ↦ (hη_refl_van p hp).2 α
  have hA4 : ∀ α k, ContCS (A4 α k) := fun α k ↦ hcsKr (hdf.continuous.clm_apply continuous_const)
    ((hη_j α k).comp (continuous_fst.neg.prodMk continuous_snd))
    fun p hp ↦ hη_jv (-p.1, p.2) α k (fun hm ↦ hp ⟨(-p.1, p.2), hm, by simp⟩)
  have hB1 : ∀ α, ContCS (B1 α) := fun α ↦
    hcsK (hc_vel _).neg (hη_c α) fun p hp ↦ congrFun (hη_van p hp).1 α
  have hB2 : ∀ α k, ContCS (B2 α k) := fun α k ↦
    hcsK (continuous_const.mul (hc_jet k _)) (hη_c α) fun p hp ↦ congrFun (hη_van p hp).1 α
  have hB3 : ∀ α, ContCS (B3 α) := fun α ↦ hcsKr (hc_vel _).neg
    ((hη_c α).comp (continuous_fst.neg.prodMk continuous_snd))
    fun p hp ↦ congrFun (hη_refl_van p hp).1 α
  have hB4 : ∀ α k, ContCS (B4 α k) := fun α k ↦ hcsKr (hc_jet k _)
    ((hη_c α).comp (continuous_fst.neg.prodMk continuous_snd))
    fun p hp ↦ congrFun (hη_refl_van p hp).1 α
  let sumCS := fun {g : Fin (n + 1) → ℝ → ℝ → ℝ} (hg : ∀ k, ContCS (g k)) ↦
    continuous_and_hasCompactSupport_sum Finset.univ (fun k _ ↦ (hg k).1) (fun k _ ↦ (hg k).2)
  let addCS := fun {f g : ℝ → ℝ → ℝ} (hf : ContCS f) (hg : ContCS g) ↦
    (⟨hf.1.add hg.1, hf.2.add hg.2⟩ : ContCS (fun x t ↦ f x t + g x t))
  have hA2_cs := fun α ↦ sumCS (hA2 α)
  have hA4_cs := fun α ↦ sumCS (hA4 α)
  have hB2_cs := fun α ↦ sumCS (hB2 α)
  have hB4_cs := fun α ↦ sumCS (hB4 α)
  have h_lhs_pt : ∀ x t : ℝ,
      fderiv ℝ L (spaceTimeJetPair N n u x t) (spaceTimeJetPair N n η x t) =
        ∑ α : Fin N, ((A1 α x t + ∑ k : Fin (n + 1), A2 α k x t) +
          (A3 α x t + ∑ k : Fin (n + 1), A4 α k x t)) := by
    intro x t; rw [fderiv_fieldJetPair_apply]
    simp only [spaceTimeJetPair_fst, spaceTimeJetPair_snd, spaceTimeJet_fst, spaceTimeJet_snd,
      A1, A2, A3, A4, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ ↦ by ring
  have h_rhs_pt : ∀ x t : ℝ,
      (∑ α : Fin N,
        (eulerLagrangeLocal L u x t α * η x t α +
          eulerLagrangeReflected L u x t α * η (-x) t α)) =
        ∑ α : Fin N, ((B1 α x t + ∑ k : Fin (n + 1), B2 α k x t) +
          (B3 α x t + ∑ k : Fin (n + 1), B4 α k x t)) := by
    intro x t; refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp only [eulerLagrangeLocal_def, eulerLagrangeReflected_def, B1, B2, B3, B4,
      sub_mul, Finset.sum_mul]; ring
  simp_rw [h_lhs_pt, h_rhs_pt]
  rw [doubleIntegral_sum Finset.univ
        (fun α _ ↦ (addCS (addCS (hA1 α) (hA2_cs α)) (addCS (hA3 α) (hA4_cs α))).1)
        (fun α _ ↦ (addCS (addCS (hA1 α) (hA2_cs α)) (addCS (hA3 α) (hA4_cs α))).2),
      doubleIntegral_sum Finset.univ
        (fun α _ ↦ (addCS (addCS (hB1 α) (hB2_cs α)) (addCS (hB3 α) (hB4_cs α))).1)
        (fun α _ ↦ (addCS (addCS (hB1 α) (hB2_cs α)) (addCS (hB3 α) (hB4_cs α))).2)]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [doubleIntegral_add (addCS (hA1 α) (hA2_cs α)).1 (addCS (hA1 α) (hA2_cs α)).2
        (addCS (hA3 α) (hA4_cs α)).1 (addCS (hA3 α) (hA4_cs α)).2,
      doubleIntegral_add (addCS (hB1 α) (hB2_cs α)).1 (addCS (hB1 α) (hB2_cs α)).2
        (addCS (hB3 α) (hB4_cs α)).1 (addCS (hB3 α) (hB4_cs α)).2,
      doubleIntegral_add (hA1 α).1 (hA1 α).2 (hA2_cs α).1 (hA2_cs α).2,
      doubleIntegral_add (hB1 α).1 (hB1 α).2 (hB2_cs α).1 (hB2_cs α).2,
      doubleIntegral_add (hA3 α).1 (hA3 α).2 (hA4_cs α).1 (hA4_cs α).2,
      doubleIntegral_add (hB3 α).1 (hB3 α).2 (hB4_cs α).1 (hB4_cs α).2,
      (hvel_ibp _ (hdf1.clm_apply contDiff_const)).1 α,
      (hvel_ibp _ (hdf1.clm_apply contDiff_const)).2 α,
      doubleIntegral_sum Finset.univ (fun k _ ↦ (hA2 α k).1) (fun k _ ↦ (hA2 α k).2),
      doubleIntegral_sum Finset.univ (fun k _ ↦ (hB2 α k).1) (fun k _ ↦ (hB2 α k).2),
      doubleIntegral_sum Finset.univ (fun k _ ↦ (hA4 α k).1) (fun k _ ↦ (hA4 α k).2),
      doubleIntegral_sum Finset.univ (fun k _ ↦ (hB4 α k).1) (fun k _ ↦ (hB4 α k).2)]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [A2, B2, spaceIterDeriv_def, partialJetLoc_def]
    rw [integral_mul_iteratedDeriv_eq_of_compactSupport (hjet_cd k _ t)
      (hη_slice_cd t α k) (hη_slice_supp t α), ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x ↦ by ring)
  · congr 1
    refine Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [A4, B4, spaceIterDeriv_def, partialJetRefl_def]
    exact integral_mul_iteratedDeriv_reflect_eq_of_compactSupport (hjet_cd k _ t)
      (hη_slice_cd t α k) (hη_slice_supp t α)

/-- Change of variables `x ↦ -x` combining the separated local and reflected Euler–Lagrange
integrals into the single generalized Euler–Lagrange variation integral. -/
theorem integral_separated_eq_generalizedEulerLagrange {N n : ℕ}
    {L : FieldJet N n × FieldJet N n → ℝ} (hL : ContDiff ℝ (max 2 (n + 1)) L)
    {u η : ℝ → ℝ → Fin N → ℝ}
    (hu : ContDiff ℝ (max 2 (2 * n)) (Function.uncurry u))
    (hη : ContDiff ℝ 1 (Function.uncurry η))
    (hηsupp : HasCompactSupport (Function.uncurry η)) (t₁ t₂ : ℝ) :
    (∫ t in t₁..t₂, ∫ x : ℝ, ∑ α : Fin N,
        (eulerLagrangeLocal L u x t α * η x t α +
          eulerLagrangeReflected L u x t α * η (-x) t α)) =
      ∫ t in t₁..t₂, ∫ x : ℝ, ∑ α : Fin N,
        generalizedEulerLagrange L u x t α * η x t α := by
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hη_slice : ∀ α : Fin N, HasCompactSupport (fun x : ℝ ↦ η x t α) := fun α ↦
    (hasCompactSupport_slice_x hηsupp t).mono fun x hx ↦ by
      simp only [Function.mem_support] at hx ⊢; exact fun h0 ↦ hx (by simpa using congrFun h0 α)
  have hη_cont : ∀ α : Fin N, Continuous (fun x : ℝ ↦ η x t α) := fun α ↦
    ((contDiff_pi.mp hη) α).continuous.comp (continuous_id.prodMk continuous_const)
  have hloc_int : ∀ α : Fin N,
      Integrable (fun x : ℝ ↦ eulerLagrangeLocal L u x t α * η x t α) := fun α ↦
    (((continuous_eulerLagrange hL hu α).1.comp (continuous_id.prodMk continuous_const)).mul
      (hη_cont α)).integrable_of_hasCompactSupport (hη_slice α).mul_left
  have hrefl_int : ∀ α : Fin N,
      Integrable (fun x : ℝ ↦ eulerLagrangeReflected L u x t α * η (-x) t α) := fun α ↦
    (((continuous_eulerLagrange hL hu α).2.comp (continuous_id.prodMk continuous_const)).mul
      ((hη_cont α).comp continuous_neg)).integrable_of_hasCompactSupport
      ((hη_slice α).comp_homeomorph (Homeomorph.neg ℝ)).mul_left
  have hrefl_neg_int : ∀ α : Fin N,
      Integrable (fun x : ℝ ↦ eulerLagrangeReflected L u (-x) t α * η x t α) := fun α ↦
    ((((continuous_eulerLagrange hL hu α).2.comp
      (continuous_fst.neg.prodMk continuous_snd)).comp (continuous_id.prodMk continuous_const)).mul
      (hη_cont α)).integrable_of_hasCompactSupport (hη_slice α).mul_left
  have hsum_lhs : ∀ α : Fin N, Integrable (fun x : ℝ ↦
      eulerLagrangeLocal L u x t α * η x t α +
        eulerLagrangeReflected L u x t α * η (-x) t α) := fun α ↦ (hloc_int α).add (hrefl_int α)
  have hsum_rhs : ∀ α : Fin N, Integrable (fun x : ℝ ↦
      generalizedEulerLagrange L u x t α * η x t α) := by
    intro α
    have heq : (fun x : ℝ ↦ generalizedEulerLagrange L u x t α * η x t α) =
        fun x : ℝ ↦ eulerLagrangeLocal L u x t α * η x t α +
          eulerLagrangeReflected L u (-x) t α * η x t α := by
      ext x; simp only [generalizedEulerLagrange_def]; ring
    rw [heq]; exact (hloc_int α).add (hrefl_neg_int α)
  rw [integral_finsetSum _ (fun α _ ↦ hsum_lhs α), integral_finsetSum _ (fun α _ ↦ hsum_rhs α)]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [integral_add (hloc_int α) (hrefl_int α),
    integral_mul_comp_neg_eq (fun x ↦ eulerLagrangeReflected L u x t α) (fun x ↦ η x t α),
    ← integral_add (hloc_int α) (hrefl_neg_int α)]
  exact integral_congr_ae (.of_forall fun x ↦ by simp only [generalizedEulerLagrange_def]; ring)

/-- First variation formula for the nonlocal action functional:
`d/dε |_{ε=0} S[u + ε η] = ∫_{t₁}^{t₂} ∫_{-∞}^∞ ∑_α (ℰ_x(u)^α + [ℰ_{-x}(u)^α]_{x ↦ -x}) η^α`. -/
theorem hasDerivAt_relativeActionDiff {N n : ℕ} {L : FieldJet N n × FieldJet N n → ℝ}
    (hL : ContDiff ℝ (max 2 (n + 1)) L) {u η : ℝ → ℝ → Fin N → ℝ}
    (hu : ContDiff ℝ (max 2 (2 * n)) (Function.uncurry u))
    (hη : ContDiff ℝ (max 2 (n + 1)) (Function.uncurry η))
    (hηsupp : HasCompactSupport (Function.uncurry η)) {t₁ t₂ : ℝ}
    (hηsub : tsupport (Function.uncurry η) ⊆ Set.univ ×ˢ Set.Ioo t₁ t₂) :
    HasDerivAt (fun ε : ℝ ↦ relativeActionDiff L u (ε • η) t₁ t₂)
      (∫ t in t₁..t₂, ∫ x : ℝ, ∑ α : Fin N,
        generalizedEulerLagrange L u x t α * η x t α) 0 := by
  have h1 := hasDerivAt_relativeActionDiff_fderiv hL hu hη hηsupp t₁ t₂
  have h2 := integral_fderiv_spaceTimeJetPair_eq_separated hL hu hη hηsupp hηsub
  have h3 := integral_separated_eq_generalizedEulerLagrange hL hu
    (hη.of_le ((one_le_two : (1 : WithTop ℕ∞) ≤ 2).trans (le_max_left _ _))) hηsupp t₁ t₂
  exact h1.congr_deriv (h2.trans h3)

/-- Stationarity of the nonlocal action under all smooth compactly supported variations on
`ℝ × (t₁, t₂)` is equivalent to the generalized Euler–Lagrange equations on `ℝ × (t₁, t₂)`. -/
theorem stationary_relativeActionDiff_iff_generalizedEulerLagrange {N n : ℕ}
    {L : FieldJet N n × FieldJet N n → ℝ} (hL : ContDiff ℝ (max 2 (n + 1)) L)
    {u : ℝ → ℝ → Fin N → ℝ}
    (hu : ContDiff ℝ (max 2 (2 * n)) (Function.uncurry u)) (t₁ t₂ : ℝ) :
    (∀ η : ℝ → ℝ → Fin N → ℝ, ContDiff ℝ ∞ (Function.uncurry η) →
        HasCompactSupport (Function.uncurry η) →
        tsupport (Function.uncurry η) ⊆ Set.univ ×ˢ Set.Ioo t₁ t₂ →
        HasDerivAt (fun ε : ℝ ↦ relativeActionDiff L u (ε • η) t₁ t₂) 0 0) ↔
      (∀ (x : ℝ) (t : ℝ), t ∈ Set.Ioo t₁ t₂ → ∀ α : Fin N,
        generalizedEulerLagrange L u x t α = 0) := by
  classical
  constructor
  · intro hstat x t ht α₀
    have hcont : ContinuousOn
        (Function.uncurry fun y s ↦ generalizedEulerLagrange L u y s α₀)
        (Set.univ ×ˢ Set.Ioo t₁ t₂) :=
      ((continuous_eulerLagrange hL hu α₀).1.add
        ((continuous_eulerLagrange hL hu α₀).2.comp
          (continuous_fst.neg.prodMk continuous_snd))).continuousOn
    refine eq_zero_on_Ioo_of_double_integral_compactSupport_eq_zero hcont
      (fun ζ hζ hζsupp hζsub ↦ ?_) x t ht
    let η : ℝ → ℝ → Fin N → ℝ := fun y s ↦ Pi.single α₀ (ζ y s)
    have hη_cd : ContDiff ℝ ∞ (Function.uncurry η) := by
      have heq : Function.uncurry η =
          fun p : ℝ × ℝ ↦ ContinuousLinearMap.single ℝ (fun _ : Fin N ↦ ℝ) α₀
            (Function.uncurry ζ p) := rfl
      rw [heq]; exact (ContinuousLinearMap.single ℝ (fun _ : Fin N ↦ ℝ) α₀).contDiff.comp hζ
    have hη_sub : tsupport (Function.uncurry η) ⊆ tsupport (Function.uncurry ζ) := by
      refine closure_minimal (fun p hp ↦ ?_) (isClosed_tsupport (Function.uncurry ζ))
      simp only [Function.mem_support, Function.uncurry_def, η, ne_eq] at hp
      exact subset_tsupport (Function.uncurry ζ) fun h0 ↦ by
        change ζ p.1 p.2 = 0 at h0; exact hp (by simp [h0])
    have hη_supp : HasCompactSupport (Function.uncurry η) :=
      IsCompact.of_isClosed_subset hζsupp.isCompact
        (isClosed_tsupport (Function.uncurry η)) hη_sub
    have hη_in : tsupport (Function.uncurry η) ⊆ Set.univ ×ˢ Set.Ioo t₁ t₂ :=
      hη_sub.trans hζsub
    have heq := (hasDerivAt_relativeActionDiff hL hu
      (hη_cd.of_le (max_two_succ_le_infty n)) hη_supp hη_in).unique
      (hstat η hη_cd hη_supp hη_in)
    have hsum : ∀ y s : ℝ,
        (∑ α : Fin N, generalizedEulerLagrange L u y s α * η y s α) =
          generalizedEulerLagrange L u y s α₀ * ζ y s := fun y s ↦ by
      simp [η, Pi.single_apply]
    simpa only [hsum] using heq
  · intro hel η hη hηsupp hηsub
    refine (hasDerivAt_relativeActionDiff hL hu
      (hη.of_le (max_two_succ_le_infty n)) hηsupp hηsub).congr_deriv ?_
    have hzero : ∀ (t : ℝ) (x : ℝ),
        (∑ α : Fin N, generalizedEulerLagrange L u x t α * η x t α) = 0 := by
      intro t x
      by_cases ht : t ∈ Set.Ioo t₁ t₂
      · exact Finset.sum_eq_zero fun α _ ↦ by rw [hel x t ht α, zero_mul]
      · have h0 : η x t = 0 :=
          image_eq_zero_of_notMem_tsupport (f := Function.uncurry η) (x := (x, t))
            fun hm ↦ ht (hηsub hm).2
        exact Finset.sum_eq_zero fun α _ ↦ by rw [h0]; simp
    simp [hzero]

end Papers.arxiv_2609_22066
