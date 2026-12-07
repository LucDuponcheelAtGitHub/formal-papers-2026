module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Behrooz Tahmasebi, Melanie Weber, "Sparse
   Data Augmentation for Optimization with Provable Guarantees", arXiv:2609.08133 (v2),
   https://arxiv.org/abs/2609.08133v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.Analysis.Calculus.Gradient

import PaperLib.Analysis.ReproducingKernel.InvariantKernel
import PaperLib.Optimization.SecondOrder.SecondOrderStationarity

/-!
# Empirical and Augmented Risks, One-Shot Sparse Gradient Descent, and Invariant Gradient RKHS

Foundational definitions, smoothness and gradient formulas, one-shot sparse gradient descent
iterates, and invariant gradient reproducing kernel Hilbert space (`RKHS`) structure for
Behrooz Tahmasebi and Melanie Weber, *"Sparse Data Augmentation for Optimization with Provable
Guarantees"*, `arXiv:2609.08133v2` (2026).

## Main declarations

* **Empirical and augmented risks**: `ermRisk`, `fullAugmentedRisk`, `fullAugmentedRisk_eq_avg`,
  `sparseAugmentedRisk`, `sparseAugmentedRisk_eq_avg`, `sparseAugmentedRiskFinset`,
  `sparseAugmentedRiskFinset_univ_eq`.
* **Augmented gradients, stationarity, and `L`-smoothness**: `fullAugmentedGrad`,
  `sparseAugmentedGrad`, `IsStationaryPoint`, `isStationaryPoint_iff`, `fullAugmentedGrad_eq`,
  `sparseAugmentedGrad_eq`, `hasLipschitzGrad_fullAugmentedRisk`,
  `hasLipschitzGrad_sparseAugmentedRisk`.
* **One-shot sparse gradient descent**: `oneShotSparseGD`, `oneShotSparseGD_zero`,
  `oneShotSparseGD_succ`, `argMinGradNormIdx`, `argMinGradNormIdx_spec`,
  `oneShotSparseGDOutput`, `norm_sparseGrad_oneShotSparseGDOutput_le`.
* **Invariant gradient RKHS assumption and kernel constructor**: `IsInvariantGradientRKHS`,
  `isInvariantGradientRKHS_iff`, `isInvariantGradientRKHS_of_invariantKernel`, and the
  non-vacuity witness `exists_nontrivial_isInvariantGradientRKHS`.

## Source correspondence

From `main.tex` (`arXiv:2609.08133v2`):
* Empirical, fully augmented, and sparsely augmented risks:
  `ermRisk`, `fullAugmentedRisk`, `sparseAugmentedRisk`, `sparseAugmentedRiskFinset`.
* Uniform `L`-smoothness and `ε`-stationarity: `hasLipschitzGrad_fullAugmentedRisk`,
  `hasLipschitzGrad_sparseAugmentedRisk`, `IsStationaryPoint`.
* One-shot sparse gradient descent: `oneShotSparseGD`, `argMinGradNormIdx`, `oneShotSparseGDOutput`,
  `norm_sparseGrad_oneShotSparseGDOutput_le`.
* Invariant gradient RKHS assumption: `IsInvariantGradientRKHS`,
  `isInvariantGradientRKHS_of_invariantKernel`, `exists_nontrivial_isInvariantGradientRKHS`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open InnerProductSpace
open scoped RealInnerProductSpace

namespace Papers.arxiv_2609_08133

/-! ### 1. Empirical and Augmented Risks -/

section Risks

/-- Unaugmented empirical risk `(n : ℝ)⁻¹ * ∑ i : Fin n, loss i (x i) θ` on `n` data samples
`x : Fin n → X` and parameter `θ : E`. -/
def ermRisk {X E : Type*} (n : ℕ) (loss : Fin n → X → E → ℝ) (x : Fin n → X) (θ : E) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, loss i (x i) θ

/-- Defining formula for `ermRisk`. -/
theorem ermRisk_def {X E : Type*} (n : ℕ) (loss : Fin n → X → E → ℝ) (x : Fin n → X) (θ : E) :
    ermRisk n loss x θ = (n : ℝ)⁻¹ * ∑ i : Fin n, loss i (x i) θ := rfl

/-- Evaluation formula for `ermRisk`. -/
@[simp, grind =]
theorem ermRisk_apply {X E : Type*} (n : ℕ) (loss : Fin n → X → E → ℝ) (x : Fin n → X) (θ : E) :
    ermRisk n loss x θ = (n : ℝ)⁻¹ * ∑ i : Fin n, loss i (x i) θ := rfl

/-- Fully group-augmented empirical risk averaging `loss i (g • x i) θ` over all `i : Fin n`
and all elements `g : G` of a finite group `G` acting on `X`. -/
def fullAugmentedRisk {X G E : Type*} [Group G] [Fintype G] [MulAction G X]
    (n : ℕ) (loss : Fin n → X → E → ℝ) (x : Fin n → X) (θ : E) : ℝ :=
  (n : ℝ)⁻¹ * (Fintype.card G : ℝ)⁻¹ * ∑ i : Fin n, ∑ g : G, loss i (g • x i) θ

/-- Defining formula for `fullAugmentedRisk`. -/
theorem fullAugmentedRisk_def {X G E : Type*} [Group G] [Fintype G] [MulAction G X]
    (n : ℕ) (loss : Fin n → X → E → ℝ) (x : Fin n → X) (θ : E) :
    fullAugmentedRisk (G := G) n loss x θ =
      (n : ℝ)⁻¹ * (Fintype.card G : ℝ)⁻¹ * ∑ i : Fin n, ∑ g : G, loss i (g • x i) θ := rfl

/-- Evaluation formula for `fullAugmentedRisk`. -/
@[simp, grind =]
theorem fullAugmentedRisk_apply {X G E : Type*} [Group G] [Fintype G] [MulAction G X]
    (n : ℕ) (loss : Fin n → X → E → ℝ) (x : Fin n → X) (θ : E) :
    fullAugmentedRisk (G := G) n loss x θ =
      (n : ℝ)⁻¹ * (Fintype.card G : ℝ)⁻¹ * ∑ i : Fin n, ∑ g : G, loss i (g • x i) θ := rfl

/-- Iterated average form of `fullAugmentedRisk`, averaging the group-orbit risk over
`i : Fin n`. -/
theorem fullAugmentedRisk_eq_avg {X G E : Type*} [Group G] [Fintype G] [MulAction G X]
    (n : ℕ) (loss : Fin n → X → E → ℝ) (x : Fin n → X) (θ : E) :
    fullAugmentedRisk (G := G) n loss x θ =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (Fintype.card G : ℝ)⁻¹ * ∑ g : G, loss i (g • x i) θ := by
  rw [fullAugmentedRisk_def, ← Finset.mul_sum, mul_assoc]

/-- Sparsely augmented empirical risk over a fixed indexed multiset `S : Fin m → G` of `m`
group transformations. -/
def sparseAugmentedRisk {X G E : Type*} [Monoid G] [MulAction G X]
    (n : ℕ) (loss : Fin n → X → E → ℝ) (x : Fin n → X) {m : ℕ} (S : Fin m → G) (θ : E) : ℝ :=
  (n : ℝ)⁻¹ * (m : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin m, loss i (S j • x i) θ

/-- Defining formula for `sparseAugmentedRisk`. -/
theorem sparseAugmentedRisk_def {X G E : Type*} [Monoid G] [MulAction G X]
    (n : ℕ) (loss : Fin n → X → E → ℝ) (x : Fin n → X) {m : ℕ} (S : Fin m → G) (θ : E) :
    sparseAugmentedRisk n loss x S θ =
      (n : ℝ)⁻¹ * (m : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin m, loss i (S j • x i) θ := rfl

/-- Evaluation formula for `sparseAugmentedRisk`. -/
@[simp, grind =]
theorem sparseAugmentedRisk_apply {X G E : Type*} [Monoid G] [MulAction G X]
    (n : ℕ) (loss : Fin n → X → E → ℝ) (x : Fin n → X) {m : ℕ} (S : Fin m → G) (θ : E) :
    sparseAugmentedRisk n loss x S θ =
      (n : ℝ)⁻¹ * (m : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin m, loss i (S j • x i) θ := rfl

/-- Iterated average form of `sparseAugmentedRisk`, averaging the sampled-orbit risk over
`i : Fin n`. -/
theorem sparseAugmentedRisk_eq_avg {X G E : Type*} [Monoid G] [MulAction G X]
    (n : ℕ) (loss : Fin n → X → E → ℝ) (x : Fin n → X) {m : ℕ} (S : Fin m → G) (θ : E) :
    sparseAugmentedRisk n loss x S θ =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (m : ℝ)⁻¹ * ∑ j : Fin m, loss i (S j • x i) θ := by
  rw [sparseAugmentedRisk_def, ← Finset.mul_sum, mul_assoc]

/-- Partially augmented empirical risk over a finite subset `S : Finset G` of transformations. -/
def sparseAugmentedRiskFinset {X G E : Type*} [Monoid G] [MulAction G X]
    (n : ℕ) (loss : Fin n → X → E → ℝ) (x : Fin n → X) (S : Finset G) (θ : E) : ℝ :=
  (n : ℝ)⁻¹ * (S.card : ℝ)⁻¹ * ∑ i : Fin n, ∑ g ∈ S, loss i (g • x i) θ

/-- Defining formula for `sparseAugmentedRiskFinset`. -/
theorem sparseAugmentedRiskFinset_def {X G E : Type*} [Monoid G] [MulAction G X]
    (n : ℕ) (loss : Fin n → X → E → ℝ) (x : Fin n → X) (S : Finset G) (θ : E) :
    sparseAugmentedRiskFinset n loss x S θ =
      (n : ℝ)⁻¹ * (S.card : ℝ)⁻¹ * ∑ i : Fin n, ∑ g ∈ S, loss i (g • x i) θ := rfl

/-- Evaluation formula for `sparseAugmentedRiskFinset`. -/
@[simp, grind =]
theorem sparseAugmentedRiskFinset_apply {X G E : Type*} [Monoid G] [MulAction G X]
    (n : ℕ) (loss : Fin n → X → E → ℝ) (x : Fin n → X) (S : Finset G) (θ : E) :
    sparseAugmentedRiskFinset n loss x S θ =
      (n : ℝ)⁻¹ * (S.card : ℝ)⁻¹ * ∑ i : Fin n, ∑ g ∈ S, loss i (g • x i) θ := rfl

/-- Evaluating `sparseAugmentedRiskFinset` on `Finset.univ` recovers `fullAugmentedRisk`. -/
theorem sparseAugmentedRiskFinset_univ_eq {X G E : Type*} [Group G] [Fintype G] [MulAction G X]
    (n : ℕ) (loss : Fin n → X → E → ℝ) (x : Fin n → X) (θ : E) :
    sparseAugmentedRiskFinset n loss x (Finset.univ : Finset G) θ =
      fullAugmentedRisk (G := G) n loss x θ := by
  rw [sparseAugmentedRiskFinset_def, fullAugmentedRisk_def, Finset.card_univ]

end Risks

/-! ### 2. Augmented Gradients, Stationarity, and Uniform `L`-Smoothness -/

section GradientsAndSmoothness

/-- Gradient field `θ ↦ gradient (fullAugmentedRisk (G := G) n loss x) θ` of the fully augmented
risk on a real Hilbert space `E`. -/
def fullAugmentedGrad {X G E : Type*} [Group G] [Fintype G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (n : ℕ) (loss : Fin n → X → E → ℝ) (x : Fin n → X) : E → E :=
  gradient (fullAugmentedRisk (G := G) n loss x)

/-- Defining formula for `fullAugmentedGrad`. -/
theorem fullAugmentedGrad_def {X G E : Type*} [Group G] [Fintype G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (n : ℕ) (loss : Fin n → X → E → ℝ) (x : Fin n → X) :
    fullAugmentedGrad (G := G) n loss x = gradient (fullAugmentedRisk (G := G) n loss x) := rfl

/-- Pointwise evaluation of `fullAugmentedGrad`. -/
@[simp, grind =]
theorem fullAugmentedGrad_apply {X G E : Type*} [Group G] [Fintype G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (n : ℕ) (loss : Fin n → X → E → ℝ) (x : Fin n → X) (θ : E) :
    fullAugmentedGrad (G := G) n loss x θ =
      gradient (fullAugmentedRisk (G := G) n loss x) θ := rfl

/-- Gradient field `θ ↦ gradient (sparseAugmentedRisk n loss x S) θ` of the sparsely augmented
risk on a real Hilbert space `E`. -/
def sparseAugmentedGrad {X G E : Type*} [Monoid G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (n : ℕ) (loss : Fin n → X → E → ℝ) (x : Fin n → X) {m : ℕ} (S : Fin m → G) : E → E :=
  gradient (sparseAugmentedRisk n loss x S)

/-- Defining formula for `sparseAugmentedGrad`. -/
theorem sparseAugmentedGrad_def {X G E : Type*} [Monoid G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (n : ℕ) (loss : Fin n → X → E → ℝ) (x : Fin n → X) {m : ℕ} (S : Fin m → G) :
    sparseAugmentedGrad n loss x S = gradient (sparseAugmentedRisk n loss x S) := rfl

/-- Pointwise evaluation of `sparseAugmentedGrad`. -/
@[simp, grind =]
theorem sparseAugmentedGrad_apply {X G E : Type*} [Monoid G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (n : ℕ) (loss : Fin n → X → E → ℝ) (x : Fin n → X) {m : ℕ} (S : Fin m → G) (θ : E) :
    sparseAugmentedGrad n loss x S θ = gradient (sparseAugmentedRisk n loss x S) θ := rfl

/-- Approximate `ε`-stationarity for the constrained fully augmented problem: `θ ∈ Θ` and
`‖fullAugmentedGrad (G := G) n loss x θ‖ ≤ ε`. -/
def IsStationaryPoint {X G E : Type*} [Group G] [Fintype G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (n : ℕ) (loss : Fin n → X → E → ℝ) (x : Fin n → X) (Θ : Set E) (ε : ℝ) (θ : E) : Prop :=
  θ ∈ Θ ∧ ‖fullAugmentedGrad (G := G) n loss x θ‖ ≤ ε

/-- Defining condition for `IsStationaryPoint`. -/
theorem isStationaryPoint_def {X G E : Type*} [Group G] [Fintype G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (n : ℕ) (loss : Fin n → X → E → ℝ) (x : Fin n → X) (Θ : Set E) (ε : ℝ) (θ : E) :
    IsStationaryPoint (G := G) n loss x Θ ε θ =
      (θ ∈ Θ ∧ ‖fullAugmentedGrad (G := G) n loss x θ‖ ≤ ε) := rfl

/-- Characterization of `IsStationaryPoint`. -/
@[simp, grind =]
theorem isStationaryPoint_iff {X G E : Type*} [Group G] [Fintype G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (n : ℕ) (loss : Fin n → X → E → ℝ) (x : Fin n → X) (Θ : Set E) (ε : ℝ) (θ : E) :
    IsStationaryPoint (G := G) n loss x Θ ε θ ↔
      θ ∈ Θ ∧ ‖fullAugmentedGrad (G := G) n loss x θ‖ ≤ ε := Iff.rfl

/-- Linearity of `fullAugmentedGrad`: when each transformed loss `loss i (g • x i)` is
differentiable at `θ`, `fullAugmentedGrad (G := G) n loss x θ` equals the double average of the
individual gradients. -/
theorem fullAugmentedGrad_eq {X G E : Type*} [Group G] [Fintype G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {n : ℕ} {loss : Fin n → X → E → ℝ} {x : Fin n → X} {θ : E}
    (hdiff : ∀ (i : Fin n) (g : G), DifferentiableAt ℝ (loss i (g • x i)) θ) :
    fullAugmentedGrad (G := G) n loss x θ =
      (n : ℝ)⁻¹ • (Fintype.card G : ℝ)⁻¹ •
        ∑ i : Fin n, ∑ g : G, gradient (loss i (g • x i)) θ := by
  have hfun : fullAugmentedRisk (G := G) n loss x =
      fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (Fintype.card G : ℝ)⁻¹ * ∑ g : G, loss i (g • x i) y :=
    funext fun y ↦ fullAugmentedRisk_eq_avg n loss x y
  have hinner_diff : ∀ i : Fin n,
      DifferentiableAt ℝ (fun y ↦ (Fintype.card G : ℝ)⁻¹ * ∑ g : G, loss i (g • x i) y) θ :=
    fun i ↦ (DifferentiableAt.fun_sum fun g _ ↦ hdiff i g).const_mul (Fintype.card G : ℝ)⁻¹
  rw [fullAugmentedGrad_def, hfun, PaperLib.Optimization.gradient_avg _ hinner_diff]
  congr 1
  calc ∑ i : Fin n, gradient (fun y ↦ (Fintype.card G : ℝ)⁻¹ * ∑ g : G, loss i (g • x i) y) θ
      = ∑ i : Fin n,
          gradient ((Fintype.card G : ℝ)⁻¹ • fun y ↦ ∑ g : G, loss i (g • x i) y) θ := rfl
    _ = ∑ i : Fin n, (Fintype.card G : ℝ)⁻¹ • ∑ g : G, gradient (loss i (g • x i)) θ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [TauCeti.gradient_const_smul, starRingEnd_apply, star_trivial,
            PaperLib.Optimization.gradient_sum Finset.univ (fun g : G ↦ loss i (g • x i))
              (fun g _ ↦ hdiff i g)]
    _ = (Fintype.card G : ℝ)⁻¹ • ∑ i : Fin n, ∑ g : G, gradient (loss i (g • x i)) θ :=
          (Finset.smul_sum).symm

/-- Linearity of `sparseAugmentedGrad`: when each sampled transformed loss `loss i (S j • x i)` is
differentiable at `θ`, `sparseAugmentedGrad n loss x S θ` equals the double average of the
individual gradients. -/
theorem sparseAugmentedGrad_eq {X G E : Type*} [Monoid G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {n : ℕ} {loss : Fin n → X → E → ℝ} {x : Fin n → X} {m : ℕ} {S : Fin m → G} {θ : E}
    (hdiff : ∀ (i : Fin n) (j : Fin m), DifferentiableAt ℝ (loss i (S j • x i)) θ) :
    sparseAugmentedGrad n loss x S θ =
      (n : ℝ)⁻¹ • (m : ℝ)⁻¹ • ∑ i : Fin n, ∑ j : Fin m, gradient (loss i (S j • x i)) θ := by
  have hfun : sparseAugmentedRisk n loss x S =
      fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (m : ℝ)⁻¹ * ∑ j : Fin m, loss i (S j • x i) y :=
    funext fun y ↦ sparseAugmentedRisk_eq_avg n loss x S y
  have hinner_diff : ∀ i : Fin n,
      DifferentiableAt ℝ (fun y ↦ (m : ℝ)⁻¹ * ∑ j : Fin m, loss i (S j • x i) y) θ :=
    fun i ↦ (DifferentiableAt.fun_sum fun j _ ↦ hdiff i j).const_mul (m : ℝ)⁻¹
  rw [sparseAugmentedGrad_def, hfun, PaperLib.Optimization.gradient_avg _ hinner_diff]
  congr 1
  calc ∑ i : Fin n, gradient (fun y ↦ (m : ℝ)⁻¹ * ∑ j : Fin m, loss i (S j • x i) y) θ
      = ∑ i : Fin n, (m : ℝ)⁻¹ • ∑ j : Fin m, gradient (loss i (S j • x i)) θ :=
          Finset.sum_congr rfl fun i _ ↦
            PaperLib.Optimization.gradient_avg (fun j ↦ loss i (S j • x i)) (fun j ↦ hdiff i j)
    _ = (m : ℝ)⁻¹ • ∑ i : Fin n, ∑ j : Fin m, gradient (loss i (S j • x i)) θ :=
          (Finset.smul_sum).symm

/-- Uniform `L`-smoothness of the transformed losses implies `L`-smoothness of
`fullAugmentedRisk (G := G) n loss x`. -/
theorem hasLipschitzGrad_fullAugmentedRisk {X G E : Type*} [Group G] [Fintype G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {L : ℝ} (hL : 0 ≤ L) {n : ℕ} {loss : Fin n → X → E → ℝ} {x : Fin n → X}
    (hsmooth : ∀ (i : Fin n) (g : G),
      TauCeti.HasLipschitzGrad L (loss i (g • x i)) (gradient (loss i (g • x i)))) :
    TauCeti.HasLipschitzGrad L
      (fullAugmentedRisk (G := G) n loss x) (fullAugmentedGrad (G := G) n loss x) := by
  let e : G ≃ Fin (Fintype.card G) := Fintype.equivFin G
  have hfun : fullAugmentedRisk (G := G) n loss x =
      fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
        (Fintype.card G : ℝ)⁻¹ * ∑ k : Fin (Fintype.card G), loss i (e.symm k • x i) y := by
    ext y
    rw [fullAugmentedRisk_eq_avg]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    exact (Equiv.sum_comp e.symm (fun g : G ↦ loss i (g • x i) y)).symm
  rw [fullAugmentedGrad_def, hfun]
  exact PaperLib.Optimization.hasLipschitzGrad_avg hL fun i ↦
    PaperLib.Optimization.hasLipschitzGrad_avg hL fun k ↦ hsmooth i (e.symm k)

/-- Uniform `L`-smoothness of the transformed losses implies `L`-smoothness of
`sparseAugmentedRisk n loss x S` for any fixed transformation tuple `S : Fin m → G`. -/
theorem hasLipschitzGrad_sparseAugmentedRisk {X G E : Type*} [Monoid G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {L : ℝ} (hL : 0 ≤ L) {n : ℕ} {loss : Fin n → X → E → ℝ} {x : Fin n → X}
    {m : ℕ} (S : Fin m → G)
    (hsmooth : ∀ (i : Fin n) (g : G),
      TauCeti.HasLipschitzGrad L (loss i (g • x i)) (gradient (loss i (g • x i)))) :
    TauCeti.HasLipschitzGrad L
      (sparseAugmentedRisk n loss x S) (sparseAugmentedGrad n loss x S) := by
  have hfun : sparseAugmentedRisk n loss x S =
      fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (m : ℝ)⁻¹ * ∑ j : Fin m, loss i (S j • x i) y :=
    funext fun y ↦ sparseAugmentedRisk_eq_avg n loss x S y
  rw [sparseAugmentedGrad_def, hfun]
  exact PaperLib.Optimization.hasLipschitzGrad_avg hL fun i ↦
    PaperLib.Optimization.hasLipschitzGrad_avg hL fun j ↦ hsmooth i (S j)

end GradientsAndSmoothness

/-! ### 3. One-Shot Sparse Gradient Descent Algorithm -/

section OneShotGD

/-- Iterate sequence of one-shot sparse gradient descent on the fixed sample `S : Fin m → G` with
step sizes `η : ℕ → ℝ` and initialization `θ₀ : E`:
`θ_{t+1} = θ_t - η t • sparseAugmentedGrad n loss x S θ_t`. -/
def oneShotSparseGD {X G E : Type*} [Monoid G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (n : ℕ) (loss : Fin n → X → E → ℝ) (x : Fin n → X) {m : ℕ} (S : Fin m → G)
    (η : ℕ → ℝ) (θ₀ : E) : ℕ → E :=
  Nat.rec θ₀ fun t θt ↦ θt - η t • sparseAugmentedGrad n loss x S θt

/-- Defining formula for `oneShotSparseGD`. -/
theorem oneShotSparseGD_def {X G E : Type*} [Monoid G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (n : ℕ) (loss : Fin n → X → E → ℝ) (x : Fin n → X) {m : ℕ} (S : Fin m → G)
    (η : ℕ → ℝ) (θ₀ : E) (t : ℕ) :
    oneShotSparseGD n loss x S η θ₀ t =
      Nat.rec θ₀ (fun k θk ↦ θk - η k • sparseAugmentedGrad n loss x S θk) t := rfl

/-- Initial iterate `oneShotSparseGD ... 0 = θ₀`. -/
@[simp, grind =]
theorem oneShotSparseGD_zero {X G E : Type*} [Monoid G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (n : ℕ) (loss : Fin n → X → E → ℝ) (x : Fin n → X) {m : ℕ} (S : Fin m → G)
    (η : ℕ → ℝ) (θ₀ : E) :
    oneShotSparseGD n loss x S η θ₀ 0 = θ₀ := rfl

/-- Recursive step `oneShotSparseGD ... (t + 1) = θ_t - η t • sparseAugmentedGrad ... θ_t`. -/
@[simp, grind =]
theorem oneShotSparseGD_succ {X G E : Type*} [Monoid G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (n : ℕ) (loss : Fin n → X → E → ℝ) (x : Fin n → X) {m : ℕ} (S : Fin m → G)
    (η : ℕ → ℝ) (θ₀ : E) (t : ℕ) :
    oneShotSparseGD n loss x S η θ₀ (t + 1) =
      oneShotSparseGD n loss x S η θ₀ t -
        η t • sparseAugmentedGrad n loss x S (oneShotSparseGD n loss x S η θ₀ t) := rfl

/-- Deterministic choice of an iteration index `t₀ : Fin T` minimizing `t ↦ ‖g (θ t)‖` over
`0 ≤ t < T`. -/
def argMinGradNormIdx {E : Type*} [SeminormedAddCommGroup E]
    (g : E → E) (θ : ℕ → E) {T : ℕ} (hT : 0 < T) : Fin T :=
  (Finset.exists_min_image Finset.univ (fun t : Fin T ↦ ‖g (θ t)‖)
    ⟨⟨0, hT⟩, Finset.mem_univ _⟩).choose

/-- Defining formula for `argMinGradNormIdx`. -/
theorem argMinGradNormIdx_def {E : Type*} [SeminormedAddCommGroup E]
    (g : E → E) (θ : ℕ → E) {T : ℕ} (hT : 0 < T) :
    argMinGradNormIdx g θ hT =
      (Finset.exists_min_image Finset.univ (fun t : Fin T ↦ ‖g (θ t)‖)
        ⟨⟨0, hT⟩, Finset.mem_univ _⟩).choose := rfl

/-- Minimality property of `argMinGradNormIdx`: `‖g (θ (argMinGradNormIdx g θ hT))‖ ≤ ‖g (θ t)‖`
for all `t : Fin T`. -/
theorem argMinGradNormIdx_spec {E : Type*} [SeminormedAddCommGroup E]
    (g : E → E) (θ : ℕ → E) {T : ℕ} (hT : 0 < T) (t : Fin T) :
    ‖g (θ (argMinGradNormIdx g θ hT))‖ ≤ ‖g (θ t)‖ :=
  (Finset.exists_min_image Finset.univ (fun t : Fin T ↦ ‖g (θ t)‖)
    ⟨⟨0, hT⟩, Finset.mem_univ _⟩).choose_spec.2 t (Finset.mem_univ t)

/-- Output iterate `θ_{t_hat}` of one-shot sparse gradient descent over `T` steps (`0 < T`),
selecting an iterate minimizing `‖sparseAugmentedGrad n loss x S (θ t)‖`. -/
def oneShotSparseGDOutput {X G E : Type*} [Monoid G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (n : ℕ) (loss : Fin n → X → E → ℝ) (x : Fin n → X) {m : ℕ} (S : Fin m → G)
    (η : ℕ → ℝ) (θ₀ : E) {T : ℕ} (hT : 0 < T) : E :=
  oneShotSparseGD n loss x S η θ₀
    (argMinGradNormIdx (sparseAugmentedGrad n loss x S) (oneShotSparseGD n loss x S η θ₀) hT)

/-- Defining formula for `oneShotSparseGDOutput`. -/
theorem oneShotSparseGDOutput_def {X G E : Type*} [Monoid G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (n : ℕ) (loss : Fin n → X → E → ℝ) (x : Fin n → X) {m : ℕ} (S : Fin m → G)
    (η : ℕ → ℝ) (θ₀ : E) {T : ℕ} (hT : 0 < T) :
    oneShotSparseGDOutput n loss x S η θ₀ hT =
      oneShotSparseGD n loss x S η θ₀
        (argMinGradNormIdx (sparseAugmentedGrad n loss x S)
          (oneShotSparseGD n loss x S η θ₀) hT) := rfl

/-- The output of one-shot sparse gradient descent achieves the minimum sparse gradient norm
among all iterates `t : Fin T`. -/
theorem norm_sparseGrad_oneShotSparseGDOutput_le {X G E : Type*} [Monoid G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (n : ℕ) (loss : Fin n → X → E → ℝ) (x : Fin n → X) {m : ℕ} (S : Fin m → G)
    (η : ℕ → ℝ) (θ₀ : E) {T : ℕ} (hT : 0 < T) (t : Fin T) :
    ‖sparseAugmentedGrad n loss x S (oneShotSparseGDOutput n loss x S η θ₀ hT)‖ ≤
      ‖sparseAugmentedGrad n loss x S (oneShotSparseGD n loss x S η θ₀ t)‖ := by
  rw [oneShotSparseGDOutput_def]
  exact argMinGradNormIdx_spec (sparseAugmentedGrad n loss x S)
    (oneShotSparseGD n loss x S η θ₀) hT t

end OneShotGD

/-! ### 4. Invariant Gradient RKHS Property and Kernel Constructor -/

section InvariantRKHS

/-- Structural assumption requiring the parameter-gradient fields `z ↦ gradient (loss i z) θ`
(`i : Fin n`, `θ ∈ Θ`) to belong to a vector-valued reproducing kernel Hilbert space `H` of
functions `X → E` carrying a unitary pullback representation of `G`, a uniform point-evaluation
bound `‖h z‖ ≤ C_H * ‖h‖`, and an average RKHS-norm bound `(n : ℝ)⁻¹ * ∑ i, ‖h i‖ ≤ B_H`. -/
structure IsInvariantGradientRKHS
    {X G E H : Type*} [Group G] [Fintype G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X E]
    (n : ℕ) (loss : Fin n → X → E → ℝ) (Θ : Set E) (C_H B_H : ℝ) : Prop where
  /-- Nonnegativity of the point-evaluation constant `C_H`. -/
  nonneg_C : 0 ≤ C_H
  /-- Nonnegativity of the average RKHS-norm bound `B_H`. -/
  nonneg_B : 0 ≤ B_H
  /-- Every parameter-gradient function `z ↦ gradient (loss i z) θ` (`θ ∈ Θ`) lies in `H`. -/
  grad_mem : ∀ (i : Fin n) (θ : E), θ ∈ Θ →
    ∃ h : H, ∀ z : X, h z = gradient (loss i z) θ
  /-- The group action induces a unitary representation `U` on `H` by pullback
  `(U g h) z = h (g⁻¹ • z)`. -/
  exists_unitary : ∃ U : Representation ℝ G H,
    (∀ (g : G) (h : H) (z : X), (U g h) z = h (g⁻¹ • z)) ∧
    (∀ (g : G) (h₁ h₂ : H), ⟪U g h₁, U g h₂⟫_ℝ = ⟪h₁, h₂⟫_ℝ)
  /-- Uniform point-evaluation bound `‖h z‖ ≤ C_H * ‖h‖` on `H`. -/
  eval_le : ∀ (h : H) (z : X), ‖h z‖ ≤ C_H * ‖h‖
  /-- Uniform bound `B_H` on the sample-averaged RKHS norm of the gradient functions over `Θ`. -/
  avg_norm_le : ∀ θ ∈ Θ, ∀ h : Fin n → H,
    (∀ i : Fin n, ∀ z : X, h i z = gradient (loss i z) θ) →
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖h i‖ ≤ B_H

/-- Unpacking characterization of `IsInvariantGradientRKHS`. -/
@[simp, grind =]
theorem isInvariantGradientRKHS_iff
    {X G E H : Type*} [Group G] [Fintype G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X E]
    (n : ℕ) (loss : Fin n → X → E → ℝ) (Θ : Set E) (C_H B_H : ℝ) :
    IsInvariantGradientRKHS (G := G) (H := H) n loss Θ C_H B_H ↔
      0 ≤ C_H ∧ 0 ≤ B_H ∧
      (∀ (i : Fin n) (θ : E), θ ∈ Θ →
        ∃ h : H, ∀ z : X, h z = gradient (loss i z) θ) ∧
      (∃ U : Representation ℝ G H,
        (∀ (g : G) (h : H) (z : X), (U g h) z = h (g⁻¹ • z)) ∧
        (∀ (g : G) (h₁ h₂ : H), ⟪U g h₁, U g h₂⟫_ℝ = ⟪h₁, h₂⟫_ℝ)) ∧
      (∀ (h : H) (z : X), ‖h z‖ ≤ C_H * ‖h‖) ∧
      (∀ θ ∈ Θ, ∀ h : Fin n → H,
        (∀ i : Fin n, ∀ z : X, h i z = gradient (loss i z) θ) →
        (n : ℝ)⁻¹ * ∑ i : Fin n, ‖h i‖ ≤ B_H) :=
  ⟨fun h ↦ ⟨h.nonneg_C, h.nonneg_B, h.grad_mem, h.exists_unitary, h.eval_le, h.avg_norm_le⟩,
    fun ⟨hC, hB, hgrad, hU, heval, havg⟩ ↦ ⟨hC, hB, hgrad, hU, heval, havg⟩⟩

/-- Defining propositional equality for `IsInvariantGradientRKHS`. -/
theorem isInvariantGradientRKHS_def
    {X G E H : Type*} [Group G] [Fintype G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X E]
    (n : ℕ) (loss : Fin n → X → E → ℝ) (Θ : Set E) (C_H B_H : ℝ) :
    IsInvariantGradientRKHS (G := G) (H := H) n loss Θ C_H B_H =
      (0 ≤ C_H ∧ 0 ≤ B_H ∧
      (∀ (i : Fin n) (θ : E), θ ∈ Θ →
        ∃ h : H, ∀ z : X, h z = gradient (loss i z) θ) ∧
      (∃ U : Representation ℝ G H,
        (∀ (g : G) (h : H) (z : X), (U g h) z = h (g⁻¹ • z)) ∧
        (∀ (g : G) (h₁ h₂ : H), ⟪U g h₁, U g h₂⟫_ℝ = ⟪h₁, h₂⟫_ℝ)) ∧
      (∀ (h : H) (z : X), ‖h z‖ ≤ C_H * ‖h‖) ∧
      (∀ θ ∈ Θ, ∀ h : Fin n → H,
        (∀ i : Fin n, ∀ z : X, h i z = gradient (loss i z) θ) →
        (n : ℝ)⁻¹ * ∑ i : Fin n, ‖h i‖ ≤ B_H)) :=
  propext (isInvariantGradientRKHS_iff n loss Θ C_H B_H)

/-- Canonical kernel constructor for `IsInvariantGradientRKHS`: any positive semidefinite
`G`-invariant operator-valued kernel `K : Matrix X X (E →L[ℝ] E)` with uniformly bounded diagonal
`√‖K z z‖ ≤ C_H` induces a unitary pullback representation and point-evaluation bound on
`RKHS.OfKernel K`. -/
theorem isInvariantGradientRKHS_of_invariantKernel
    {X G E : Type*} [Group G] [Fintype G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (K : Matrix X X (E →L[ℝ] E)) [Fact K.PosSemidef]
    (hK : ∀ (g : G) (z w : X), K (g • z) (g • w) = K z w)
    {n : ℕ} {loss : Fin n → X → E → ℝ} {Θ : Set E} {C_H B_H : ℝ}
    (hC0 : 0 ≤ C_H) (hC : ∀ z : X, √‖K z z‖ ≤ C_H) (hB0 : 0 ≤ B_H)
    (hmem : ∀ (i : Fin n) (θ : E), θ ∈ Θ →
      ∃ h : RKHS.OfKernel K, ∀ z : X, h z = gradient (loss i z) θ)
    (havg : ∀ θ ∈ Θ, ∀ h : Fin n → RKHS.OfKernel K,
      (∀ i : Fin n, ∀ z : X, h i z = gradient (loss i z) θ) →
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖h i‖ ≤ B_H) :
    IsInvariantGradientRKHS (G := G) (H := RKHS.OfKernel K) n loss Θ C_H B_H := by
  have hKer : ∀ (g : G) (z w : X),
      RKHS.kernel (RKHS.OfKernel K) (g • z) (g • w) =
        RKHS.kernel (RKHS.OfKernel K) z w := by
    intro g z w
    rw [RKHS.OfKernel.kernel_ofKernel]
    exact hK g z w
  refine ⟨hC0, hB0, hmem, ⟨RKHS.unitaryPullback (RKHS.OfKernel K) hKer, ?_, ?_⟩, ?_, havg⟩
  · intro g h z
    exact RKHS.unitaryPullback_apply g h z
  · intro g h₁ h₂
    exact RKHS.unitaryPullback_isUnitary g h₁ h₂
  · intro h z
    refine RKHS.norm_apply_le_of_sqrt_kernel_le (H := RKHS.OfKernel K) (fun w ↦ ?_) h z
    rw [RKHS.OfKernel.kernel_ofKernel]
    exact hC w

/-- Non-vacuity witness: `IsInvariantGradientRKHS` and uniform `L`-smoothness are jointly
inhabited on the infinite-dimensional RKHS `RKHS.OfKernel RKHS.swapInvariantSMKernel` over
`EuclideanSpace ℝ (Fin 2)` under the coordinate-permutation action of `Equiv.Perm (Fin 2)`. -/
theorem exists_nontrivial_isInvariantGradientRKHS :
    ∃ (X G E H : Type) (instG : Group G) (instFin : Fintype G) (instAct : MulAction G X)
      (instNE : NormedAddCommGroup E) (instIE : InnerProductSpace ℝ E) (instCE : CompleteSpace E)
      (instNH : NormedAddCommGroup H) (instIH : InnerProductSpace ℝ H) (instCH : CompleteSpace H)
      (instRKHS : RKHS ℝ H X E) (n : ℕ) (loss : Fin n → X → E → ℝ) (x : Fin n → X)
      (Θ : Set E) (C_H B_H : ℝ),
      0 < n ∧ 1 < Fintype.card G ∧ Nontrivial E ∧ Nontrivial H ∧ Θ.Nonempty ∧
      @IsInvariantGradientRKHS X G E H instG instFin instAct
        instNE instIE instCE instNH instIH instCH instRKHS n loss Θ C_H B_H ∧
      ∀ (i : Fin n) (g : G),
        TauCeti.HasLipschitzGrad 0 (loss i (g • x i)) (gradient (loss i (g • x i))) := by
  let _ : MulAction (Equiv.Perm (Fin 2)) (EuclideanSpace ℝ (Fin 2)) := RKHS.permEuclidAction 2
  let _ : Fact RKHS.swapInvariantSMKernel.PosSemidef := ⟨RKHS.posSemidef_swapInvariantSMKernel⟩
  obtain ⟨hinv, _, hntH⟩ := RKHS.swapInvariantSMKernel_invariant_and_bounded
  let H := RKHS.OfKernel RKHS.swapInvariantSMKernel
  let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let h₀ : H := RKHS.kerFun H e₀ e₀
  let loss : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun _ z θ ↦ ⟪h₀ z, θ⟫_ℝ
  have hgrad : ∀ (i : Fin 2) (z : EuclideanSpace ℝ (Fin 2)) (θ : EuclideanSpace ℝ (Fin 2)),
      gradient (loss i z) θ = h₀ z := by
    intro i z θ
    have hf : HasFDerivAt (loss i z) (toDual ℝ (EuclideanSpace ℝ (Fin 2)) (h₀ z)) θ :=
      (innerSL ℝ (h₀ z)).hasFDerivAt.congr_fderiv (by ext v; simp)
    exact (hasGradientAt_iff_hasFDerivAt.2 hf).gradient
  have he₀ : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [e₀]
    nlinarith [norm_nonneg e₀]
  have hnorm_h₀ : ‖h₀‖ ≤ 1 := by
    calc ‖h₀‖
        = ‖RKHS.kerFun H e₀ e₀‖ := rfl
      _ ≤ ‖RKHS.kerFun H e₀‖ * ‖e₀‖ := ContinuousLinearMap.le_opNorm _ _
      _ = √‖RKHS.kernel H e₀ e₀‖ * ‖e₀‖ := by rw [RKHS.norm_kerFun_eq_sqrt_norm_kernel]
      _ = √‖RKHS.swapInvariantSMKernel e₀ e₀‖ * ‖e₀‖ := by rw [RKHS.OfKernel.kernel_ofKernel]
      _ = 1 := by rw [RKHS.norm_swapInvariantSMKernel_diag e₀, Real.sqrt_one, he₀, mul_one]
  have hRKHS : IsInvariantGradientRKHS (G := Equiv.Perm (Fin 2)) (H := H)
      2 loss Set.univ 1 1 := by
    refine isInvariantGradientRKHS_of_invariantKernel RKHS.swapInvariantSMKernel hinv
      zero_le_one (fun z ↦ ?_) zero_le_one
      (fun i θ _ ↦ ⟨h₀, fun z ↦ (hgrad i z θ).symm⟩)
      (fun θ _ h hh ↦ ?_)
    · rw [RKHS.norm_swapInvariantSMKernel_diag z, Real.sqrt_one]
    · have hhi : ∀ i : Fin 2, h i = h₀ := fun i ↦ RKHS.ext fun z ↦ by
        rw [hh i z, hgrad i z θ]
      simp_rw [hhi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith
  refine ⟨EuclideanSpace ℝ (Fin 2), Equiv.Perm (Fin 2), EuclideanSpace ℝ (Fin 2), H,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, 2, loss, fun _ ↦ e₀,
    Set.univ, 1, 1, by norm_num, ?_, inferInstance, hntH, ⟨0, Set.mem_univ 0⟩, hRKHS, ?_⟩
  · simp [Fintype.card_perm]
  · intro i g
    refine ⟨le_rfl, fun θ ↦ ?_, fun θ₁ θ₂ ↦ ?_⟩
    · rw [hgrad i (g • e₀) θ]
      exact (innerSL ℝ (h₀ (g • e₀))).hasFDerivAt
    · rw [hgrad i (g • e₀) θ₁, hgrad i (g • e₀) θ₂, sub_self, norm_zero, zero_mul]

end InvariantRKHS

end Papers.arxiv_2609_08133

end
