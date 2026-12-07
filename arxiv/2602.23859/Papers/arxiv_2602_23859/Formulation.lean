module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Liverani and Enrique Zuazua,
   "HYCO: A Formalism for Hybrid-Cooperative PDE Modelling", arXiv:2602.23859 (2026-05-12),
   https://arxiv.org/abs/2602.23859. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   formalism, PDE models, and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import PaperLib.Optimization.GameTheory.NormalMap
public import PaperLib.Optimization.GameTheory.PotentialGame
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Convex.Strong

/-!
# Hybrid-Cooperative Learning (HYCO): Problem Formulation, Potential Game, and Space-Time Extension

This module formalizes the mathematical formulation of Hybrid-Cooperative Learning (HYCO) from
Sections 1 and 2.1 of Liverani and Zuazua (`arXiv:2602.23859`, `2026-05-12`):

1. **Loss functionals**: the physical-model empirical loss (`phyLoss`) and its mean-squared-error
   specialization (`phyLossMSE`), the synthetic-model empirical loss (`synLoss`) and its
   mean-squared-error specialization (`synLossMSE`), direct bridges to `NeuralNetwork.dataLoss`,
   the domain interaction discrepancy (`intLoss`), the weighted and unit-interaction joint
   objectives (`weightedTotalLoss`, `totalLoss`), and the two individual player objectives
   (`playerOneLoss`, `playerTwoLoss`), together with nonnegativity and exact zero-loss
   characterizations (a.e. equality on general measure spaces, pointwise equality on open domains
   under open-positive measures, and joint zero-loss equivalence under positive weights and nonempty
   observation grids).
2. **Two-player exact potential game and Nash equilibrium theory**: the two-player strategy family
   `HycoPlayers P S`, the canonical equivalence `hycoEquivProd` with `P × S`, the player cost
   profile `hycoPlayerCost`, exact potentiality of the negated player costs with potential
   `-totalLoss` (`isExactPotential_neg_hycoPlayerCost`), equivalence between cost-minimization Nash
   equilibria and unilateral minimization of `totalLoss` (`isCostNashEquilibrium_hyco_iff`), global
   minimizers as Nash equilibria (`isCostNashEquilibrium_hyco_of_isMinOn`), global optimality of
   HYCO Nash equilibria when `totalLoss` is jointly convex and Fréchet differentiable on real normed
   spaces (`isMinOn_totalLoss_of_isCostNashEquilibrium_convex`), gradient stationarity under
   `TauCeti.HasLipschitzGrad`, an explicit smooth non-convex witness on `ℝ` where a strict HYCO
   Nash equilibrium fails global minimality (`exists_nonconvex_hyco_nash_not_globalMin`), and
   extreme-weight / decoupled regimes (`playerOneLoss_zero_beta`, `playerTwoLoss_zero_alpha`,
   `isMinOn_weightedTotalLoss_zero_int_iff`).
3. **Space-time extension and non-vacuity witness**: the space-time interaction loss `timeIntLoss`
   on `Ω ×ˢ Set.Icc (0 : ℝ) T`, exact Fubini factorization (`timeIntLoss_eq_integral_time`), and a
   concrete non-degenerate intended-domain joint witness on `EuclideanSpace ℝ (Fin 1)` with open
   spatial domain `(0, 1)`, affine physical and synthetic models, and two-sensor MSE data loss.

## Main declarations

- **Loss functionals and zero-loss characterizations**: `Papers.arxiv_2602_23859.phyLoss`,
  `Papers.arxiv_2602_23859.synLoss`, `Papers.arxiv_2602_23859.phyLossMSE`,
  `Papers.arxiv_2602_23859.synLossMSE`, `Papers.arxiv_2602_23859.phyLossMSE_eq_dataLoss_add`,
  `Papers.arxiv_2602_23859.synLossMSE_eq_dataLoss_add`, `Papers.arxiv_2602_23859.intLoss`,
  `Papers.arxiv_2602_23859.weightedTotalLoss`, `Papers.arxiv_2602_23859.totalLoss`,
  `Papers.arxiv_2602_23859.playerOneLoss`, `Papers.arxiv_2602_23859.playerTwoLoss`,
  `Papers.arxiv_2602_23859.intLoss_eq_zero_iff_ae`,
  `Papers.arxiv_2602_23859.intLoss_eq_zero_iff_eqOn_of_continuousOn`,
  `Papers.arxiv_2602_23859.totalLoss_eq_zero_iff`.
- **Potential game, Nash equilibria, convexity, and decoupling**:
  `Papers.arxiv_2602_23859.HycoPlayers`, `Papers.arxiv_2602_23859.hycoEquivProd`,
  `Papers.arxiv_2602_23859.hycoPlayerCost`,
  `Papers.arxiv_2602_23859.isExactPotential_neg_hycoPlayerCost`,
  `Papers.arxiv_2602_23859.isCostNashEquilibrium_hyco_iff`,
  `Papers.arxiv_2602_23859.isCostNashEquilibrium_hyco_of_isMinOn`,
  `Papers.arxiv_2602_23859.isMinOn_totalLoss_of_isCostNashEquilibrium_convex`,
  `Papers.arxiv_2602_23859.grad_eq_zero_of_isCostNashEquilibrium_hasLipschitzGrad`,
  `Papers.arxiv_2602_23859.exists_nonconvex_hyco_nash_not_globalMin`,
  `Papers.arxiv_2602_23859.playerOneLoss_zero_beta`,
  `Papers.arxiv_2602_23859.playerTwoLoss_zero_alpha`,
  `Papers.arxiv_2602_23859.isMinOn_weightedTotalLoss_zero_int_iff`.
- **Space-time extension and concrete Euclidean witness**: `Papers.arxiv_2602_23859.timeIntLoss`,
  `Papers.arxiv_2602_23859.timeIntLoss_eq_integral_time`,
  `Papers.arxiv_2602_23859.timeIntLoss_eq_zero_iff_eqOn_of_continuousOn`,
  `Papers.arxiv_2602_23859.hyco_euclideanOne_affine_witness`.

## Source correspondence

From `MAIN.tex` (`arXiv:2602.23859`):

- Section 1: `weightedTotalLoss`, `playerOneLoss`, `playerTwoLoss`, `HycoPlayers`,
  `hycoEquivProd`, `hycoPlayerCost`, `isExactPotential_neg_hycoPlayerCost`,
  `isCostNashEquilibrium_hyco_iff`, `isCostNashEquilibrium_hyco_of_isMinOn`,
  `isMinOn_totalLoss_of_isCostNashEquilibrium_convex`,
  `exists_nonconvex_hyco_nash_not_globalMin`, `playerOneLoss_zero_beta`,
  `playerTwoLoss_zero_alpha`, `isMinOn_weightedTotalLoss_zero_int_iff`.
- Section 1, Eq. (1.1): `playerOneLoss`, `playerOneLoss_zero_beta`, `hycoPlayerCost_zero`.
- Section 1, Eq. (1.2): `playerTwoLoss`, `playerTwoLoss_zero_alpha`, `hycoPlayerCost_one`.
- Section 2: overall problem formulation and space-time extension.
- Section 2.1, Eq. (2.1): `phyLoss`, `phyLossMSE`, `phyLossMSE_eq_dataLoss_add`,
  `phyLoss_nonneg`, `phyLoss_eq_zero_iff`.
- Section 2.1, Eq. (2.2): `synLoss`, `synLossMSE`, `synLossMSE_eq_dataLoss_add`,
  `synLoss_nonneg`, `synLoss_eq_zero_iff`.
- Section 2.1, Eq. (2.3): `intLoss`, `intLoss_nonneg`, `intLoss_eq_zero_iff_ae`,
  `intLoss_eq_zero_iff_eqOn_of_continuousOn`, `timeIntLoss`, `timeIntLoss_eq_integral_time`,
  `timeIntLoss_eq_zero_iff_eqOn_of_continuousOn`.
- Section 2.1, Eq. (2.4): `weightedTotalLoss`, `totalLoss`, `totalLoss_nonneg`,
  `totalLoss_eq_zero_iff`, `isMinOn_totalLoss_of_isCostNashEquilibrium_convex`,
  `grad_eq_zero_of_isCostNashEquilibrium_hasLipschitzGrad`, `hyco_euclideanOne_affine_witness`.
-/

public section

namespace Papers.arxiv_2602_23859

/-! ### Loss Functionals and Zero-Loss Characterizations -/

section Losses

section EmpiricalLosses

variable {X Y P S ι : Type*} [Fintype ι]

/-- Physical-model empirical data loss with optional parameter regularization:
`(∑ i, ℓ (uPhy Λ (obsX i)) (obsU i)) / |ι| + regPhy Λ`. On an empty sensor set (`IsEmpty ι`),
real division totalizes the empirical mean term to `0`. -/
noncomputable def phyLoss (uPhy : P → X → Y) (obsX : ι → X) (obsU : ι → Y)
    (ℓ : Y → Y → ℝ) (regPhy : P → ℝ) (Λ : P) : ℝ :=
  (∑ i : ι, ℓ (uPhy Λ (obsX i)) (obsU i)) / (Fintype.card ι : ℝ) + regPhy Λ

/-- Definitional expansion of `Papers.arxiv_2602_23859.phyLoss`. -/
lemma phyLoss_def (uPhy : P → X → Y) (obsX : ι → X) (obsU : ι → Y)
    (ℓ : Y → Y → ℝ) (regPhy : P → ℝ) (Λ : P) :
    phyLoss uPhy obsX obsU ℓ regPhy Λ =
      (∑ i : ι, ℓ (uPhy Λ (obsX i)) (obsU i)) / (Fintype.card ι : ℝ) + regPhy Λ := by
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2602_23859.phyLoss`. -/
@[simp, grind =]
lemma phyLoss_apply (uPhy : P → X → Y) (obsX : ι → X) (obsU : ι → Y)
    (ℓ : Y → Y → ℝ) (regPhy : P → ℝ) (Λ : P) :
    phyLoss uPhy obsX obsU ℓ regPhy Λ =
      (∑ i : ι, ℓ (uPhy Λ (obsX i)) (obsU i)) / (Fintype.card ι : ℝ) + regPhy Λ := by
  rfl

/-- Synthetic-model empirical data loss with optional parameter regularization:
`(∑ i, ℓ (uSyn Θ (obsX i)) (obsU i)) / |ι| + regSyn Θ`. On an empty sensor set (`IsEmpty ι`),
real division totalizes the empirical mean term to `0`. -/
noncomputable def synLoss (uSyn : S → X → Y) (obsX : ι → X) (obsU : ι → Y)
    (ℓ : Y → Y → ℝ) (regSyn : S → ℝ) (Θ : S) : ℝ :=
  (∑ i : ι, ℓ (uSyn Θ (obsX i)) (obsU i)) / (Fintype.card ι : ℝ) + regSyn Θ

/-- Definitional expansion of `Papers.arxiv_2602_23859.synLoss`. -/
lemma synLoss_def (uSyn : S → X → Y) (obsX : ι → X) (obsU : ι → Y)
    (ℓ : Y → Y → ℝ) (regSyn : S → ℝ) (Θ : S) :
    synLoss uSyn obsX obsU ℓ regSyn Θ =
      (∑ i : ι, ℓ (uSyn Θ (obsX i)) (obsU i)) / (Fintype.card ι : ℝ) + regSyn Θ := by
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2602_23859.synLoss`. -/
@[simp, grind =]
lemma synLoss_apply (uSyn : S → X → Y) (obsX : ι → X) (obsU : ι → Y)
    (ℓ : Y → Y → ℝ) (regSyn : S → ℝ) (Θ : S) :
    synLoss uSyn obsX obsU ℓ regSyn Θ =
      (∑ i : ι, ℓ (uSyn Θ (obsX i)) (obsU i)) / (Fintype.card ι : ℝ) + regSyn Θ := by
  rfl

/-- Nonnegativity of `phyLoss` under a nonnegative pointwise loss and nonnegative regularizer. -/
theorem phyLoss_nonneg (uPhy : P → X → Y) (obsX : ι → X) (obsU : ι → Y) {ℓ : Y → Y → ℝ}
    (hℓ : ∀ y₁ y₂, 0 ≤ ℓ y₁ y₂) {regPhy : P → ℝ} {Λ : P} (hreg : 0 ≤ regPhy Λ) :
    0 ≤ phyLoss uPhy obsX obsU ℓ regPhy Λ :=
  add_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦ hℓ _ _) (Nat.cast_nonneg _)) hreg

/-- Nonnegativity of `synLoss` under a nonnegative pointwise loss and nonnegative regularizer. -/
theorem synLoss_nonneg (uSyn : S → X → Y) (obsX : ι → X) (obsU : ι → Y) {ℓ : Y → Y → ℝ}
    (hℓ : ∀ y₁ y₂, 0 ≤ ℓ y₁ y₂) {regSyn : S → ℝ} {Θ : S} (hreg : 0 ≤ regSyn Θ) :
    0 ≤ synLoss uSyn obsX obsU ℓ regSyn Θ :=
  add_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦ hℓ _ _) (Nat.cast_nonneg _)) hreg

/-- Exact zero-loss characterization for `phyLoss` on a nonempty observation grid. -/
theorem phyLoss_eq_zero_iff [Nonempty ι] (uPhy : P → X → Y) (obsX : ι → X) (obsU : ι → Y)
    {ℓ : Y → Y → ℝ} (hℓ_nonneg : ∀ y₁ y₂, 0 ≤ ℓ y₁ y₂)
    (hℓ_zero : ∀ y₁ y₂, ℓ y₁ y₂ = 0 ↔ y₁ = y₂) {regPhy : P → ℝ} {Λ : P}
    (hreg : 0 ≤ regPhy Λ) :
    phyLoss uPhy obsX obsU ℓ regPhy Λ = 0 ↔ (∀ i, uPhy Λ (obsX i) = obsU i) ∧ regPhy Λ = 0 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hmean : 0 ≤ (∑ i : ι, ℓ (uPhy Λ (obsX i)) (obsU i)) / (Fintype.card ι : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ hℓ_nonneg _ _) (Nat.cast_nonneg _)
  rw [phyLoss_apply, add_eq_zero_iff_of_nonneg hmean hreg, div_eq_zero_iff, or_iff_left hcard,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ hℓ_nonneg _ _]
  simp only [Finset.mem_univ, forall_const, hℓ_zero]

/-- Exact zero-loss characterization for `synLoss` on a nonempty observation grid. -/
theorem synLoss_eq_zero_iff [Nonempty ι] (uSyn : S → X → Y) (obsX : ι → X) (obsU : ι → Y)
    {ℓ : Y → Y → ℝ} (hℓ_nonneg : ∀ y₁ y₂, 0 ≤ ℓ y₁ y₂)
    (hℓ_zero : ∀ y₁ y₂, ℓ y₁ y₂ = 0 ↔ y₁ = y₂) {regSyn : S → ℝ} {Θ : S}
    (hreg : 0 ≤ regSyn Θ) :
    synLoss uSyn obsX obsU ℓ regSyn Θ = 0 ↔ (∀ i, uSyn Θ (obsX i) = obsU i) ∧ regSyn Θ = 0 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hmean : 0 ≤ (∑ i : ι, ℓ (uSyn Θ (obsX i)) (obsU i)) / (Fintype.card ι : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ hℓ_nonneg _ _) (Nat.cast_nonneg _)
  rw [synLoss_apply, add_eq_zero_iff_of_nonneg hmean hreg, div_eq_zero_iff, or_iff_left hcard,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ hℓ_nonneg _ _]
  simp only [Finset.mem_univ, forall_const, hℓ_zero]

section MSE

variable [SeminormedAddCommGroup Y]

/-- Mean-squared-error specialization of `phyLoss`. -/
noncomputable def phyLossMSE (uPhy : P → X → Y) (obsX : ι → X) (obsU : ι → Y)
    (regPhy : P → ℝ) (Λ : P) : ℝ :=
  phyLoss uPhy obsX obsU (fun y₁ y₂ ↦ ‖y₁ - y₂‖ ^ 2) regPhy Λ

/-- Definitional expansion of `Papers.arxiv_2602_23859.phyLossMSE`. -/
lemma phyLossMSE_def (uPhy : P → X → Y) (obsX : ι → X) (obsU : ι → Y)
    (regPhy : P → ℝ) (Λ : P) :
    phyLossMSE uPhy obsX obsU regPhy Λ =
      phyLoss uPhy obsX obsU (fun y₁ y₂ ↦ ‖y₁ - y₂‖ ^ 2) regPhy Λ := by
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2602_23859.phyLossMSE`. -/
@[simp, grind =]
lemma phyLossMSE_apply (uPhy : P → X → Y) (obsX : ι → X) (obsU : ι → Y)
    (regPhy : P → ℝ) (Λ : P) :
    phyLossMSE uPhy obsX obsU regPhy Λ =
      (∑ i : ι, ‖uPhy Λ (obsX i) - obsU i‖ ^ 2) / (Fintype.card ι : ℝ) + regPhy Λ := by
  rfl

/-- Mean-squared-error specialization of `synLoss`. -/
noncomputable def synLossMSE (uSyn : S → X → Y) (obsX : ι → X) (obsU : ι → Y)
    (regSyn : S → ℝ) (Θ : S) : ℝ :=
  synLoss uSyn obsX obsU (fun y₁ y₂ ↦ ‖y₁ - y₂‖ ^ 2) regSyn Θ

/-- Definitional expansion of `Papers.arxiv_2602_23859.synLossMSE`. -/
lemma synLossMSE_def (uSyn : S → X → Y) (obsX : ι → X) (obsU : ι → Y)
    (regSyn : S → ℝ) (Θ : S) :
    synLossMSE uSyn obsX obsU regSyn Θ =
      synLoss uSyn obsX obsU (fun y₁ y₂ ↦ ‖y₁ - y₂‖ ^ 2) regSyn Θ := by
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2602_23859.synLossMSE`. -/
@[simp, grind =]
lemma synLossMSE_apply (uSyn : S → X → Y) (obsX : ι → X) (obsU : ι → Y)
    (regSyn : S → ℝ) (Θ : S) :
    synLossMSE uSyn obsX obsU regSyn Θ =
      (∑ i : ι, ‖uSyn Θ (obsX i) - obsU i‖ ^ 2) / (Fintype.card ι : ℝ) + regSyn Θ := by
  rfl

/-- Bridge expressing `phyLossMSE` directly via `NeuralNetwork.dataLoss` plus regularization. -/
theorem phyLossMSE_eq_dataLoss_add (uPhy : P → X → Y) (obsX : ι → X) (obsU : ι → Y)
    (regPhy : P → ℝ) (Λ : P) :
    phyLossMSE uPhy obsX obsU regPhy Λ = NeuralNetwork.dataLoss obsX obsU (uPhy Λ) + regPhy Λ := by
  rw [phyLossMSE_apply, NeuralNetwork.dataLoss_def]

/-- Unregularized `phyLossMSE` coincides identically with `NeuralNetwork.dataLoss`. -/
theorem phyLossMSE_zero_reg (uPhy : P → X → Y) (obsX : ι → X) (obsU : ι → Y) (Λ : P) :
    phyLossMSE uPhy obsX obsU (fun _ ↦ 0) Λ = NeuralNetwork.dataLoss obsX obsU (uPhy Λ) := by
  rw [phyLossMSE_eq_dataLoss_add, add_zero]

/-- Bridge expressing `synLossMSE` directly via `NeuralNetwork.dataLoss` plus regularization. -/
theorem synLossMSE_eq_dataLoss_add (uSyn : S → X → Y) (obsX : ι → X) (obsU : ι → Y)
    (regSyn : S → ℝ) (Θ : S) :
    synLossMSE uSyn obsX obsU regSyn Θ = NeuralNetwork.dataLoss obsX obsU (uSyn Θ) + regSyn Θ := by
  rw [synLossMSE_apply, NeuralNetwork.dataLoss_def]

/-- Unregularized `synLossMSE` coincides identically with `NeuralNetwork.dataLoss`. -/
theorem synLossMSE_zero_reg (uSyn : S → X → Y) (obsX : ι → X) (obsU : ι → Y) (Θ : S) :
    synLossMSE uSyn obsX obsU (fun _ ↦ 0) Θ = NeuralNetwork.dataLoss obsX obsU (uSyn Θ) := by
  rw [synLossMSE_eq_dataLoss_add, add_zero]

/-- Nonnegativity of `phyLossMSE` when the regularizer is nonnegative. -/
theorem phyLossMSE_nonneg (uPhy : P → X → Y) (obsX : ι → X) (obsU : ι → Y)
    {regPhy : P → ℝ} {Λ : P} (hreg : 0 ≤ regPhy Λ) :
    0 ≤ phyLossMSE uPhy obsX obsU regPhy Λ :=
  phyLoss_nonneg uPhy obsX obsU (fun _ _ ↦ sq_nonneg _) hreg

/-- Nonnegativity of `synLossMSE` when the regularizer is nonnegative. -/
theorem synLossMSE_nonneg (uSyn : S → X → Y) (obsX : ι → X) (obsU : ι → Y)
    {regSyn : S → ℝ} {Θ : S} (hreg : 0 ≤ regSyn Θ) :
    0 ≤ synLossMSE uSyn obsX obsU regSyn Θ :=
  synLoss_nonneg uSyn obsX obsU (fun _ _ ↦ sq_nonneg _) hreg

/-- Exact zero-loss characterization for `phyLossMSE` on a nonempty observation grid in a normed
space. -/
theorem phyLossMSE_eq_zero_iff {Y' : Type*} [NormedAddCommGroup Y'] [Nonempty ι]
    (uPhy : P → X → Y') (obsX : ι → X) (obsU : ι → Y')
    {regPhy : P → ℝ} {Λ : P} (hreg : 0 ≤ regPhy Λ) :
    phyLossMSE uPhy obsX obsU regPhy Λ = 0 ↔
      (∀ i, uPhy Λ (obsX i) = obsU i) ∧ regPhy Λ = 0 :=
  phyLoss_eq_zero_iff uPhy obsX obsU (fun _ _ ↦ sq_nonneg _)
    (fun _ _ ↦ by simp only [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]) hreg

/-- Exact zero-loss characterization for `synLossMSE` on a nonempty observation grid in a normed
space. -/
theorem synLossMSE_eq_zero_iff {Y' : Type*} [NormedAddCommGroup Y'] [Nonempty ι]
    (uSyn : S → X → Y') (obsX : ι → X) (obsU : ι → Y')
    {regSyn : S → ℝ} {Θ : S} (hreg : 0 ≤ regSyn Θ) :
    synLossMSE uSyn obsX obsU regSyn Θ = 0 ↔
      (∀ i, uSyn Θ (obsX i) = obsU i) ∧ regSyn Θ = 0 :=
  synLoss_eq_zero_iff uSyn obsX obsU (fun _ _ ↦ sq_nonneg _)
    (fun _ _ ↦ by simp only [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]) hreg

end MSE

end EmpiricalLosses

section InteractionAndTotals

variable {X Y P S : Type*} [MeasurableSpace X] [SeminormedAddCommGroup Y]

/-- HYCO interaction loss measuring the squared $L^2(\Omega, \mu)$ discrepancy between the
synthetic and physical predictions: `∫ x in Ω, ‖uSyn Θ x - uPhy Λ x‖ ^ 2 ∂μ`. -/
noncomputable def intLoss (μ : MeasureTheory.Measure X) (Ω : Set X)
    (uPhy : P → X → Y) (uSyn : S → X → Y) (Θ : S) (Λ : P) : ℝ :=
  ∫ x in Ω, ‖uSyn Θ x - uPhy Λ x‖ ^ 2 ∂μ

/-- Definitional expansion of `Papers.arxiv_2602_23859.intLoss`. -/
lemma intLoss_def (μ : MeasureTheory.Measure X) (Ω : Set X)
    (uPhy : P → X → Y) (uSyn : S → X → Y) (Θ : S) (Λ : P) :
    intLoss μ Ω uPhy uSyn Θ Λ = ∫ x in Ω, ‖uSyn Θ x - uPhy Λ x‖ ^ 2 ∂μ := by
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2602_23859.intLoss`. -/
@[simp, grind =]
lemma intLoss_apply (μ : MeasureTheory.Measure X) (Ω : Set X)
    (uPhy : P → X → Y) (uSyn : S → X → Y) (Θ : S) (Λ : P) :
    intLoss μ Ω uPhy uSyn Θ Λ = ∫ x in Ω, ‖uSyn Θ x - uPhy Λ x‖ ^ 2 ∂μ := by
  rfl

/-- `intLoss` is always nonnegative. -/
theorem intLoss_nonneg (μ : MeasureTheory.Measure X) (Ω : Set X)
    (uPhy : P → X → Y) (uSyn : S → X → Y) (Θ : S) (Λ : P) :
    0 ≤ intLoss μ Ω uPhy uSyn Θ Λ :=
  MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _

/-- Almost-everywhere characterization of zero interaction loss: for an integrable squared
discrepancy in a normed space `Y'`, `intLoss = 0` if and only if `uSyn Θ` and `uPhy Λ` agree
`μ.restrict Ω`-almost everywhere. -/
theorem intLoss_eq_zero_iff_ae {Y' : Type*} [NormedAddCommGroup Y']
    {μ : MeasureTheory.Measure X} {Ω : Set X} {uPhy : P → X → Y'} {uSyn : S → X → Y'}
    {Θ : S} {Λ : P}
    (hint : MeasureTheory.IntegrableOn (fun x ↦ ‖uSyn Θ x - uPhy Λ x‖ ^ 2) Ω μ) :
    intLoss μ Ω uPhy uSyn Θ Λ = 0 ↔ uSyn Θ =ᵐ[μ.restrict Ω] uPhy Λ := by
  rw [intLoss_apply,
    MeasureTheory.setIntegral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hint]
  refine ⟨fun h ↦ h.mono fun x hx ↦ ?_, fun h ↦ h.mono fun x hx ↦ ?_⟩
  · simp only [Pi.zero_apply, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hx
    exact hx
  · simp only [Pi.zero_apply, hx, sub_self, norm_zero, sq, mul_zero]

/-- Continuous-function characterization of zero interaction loss on an open domain `Ω` under an
open-positive measure `μ`: `intLoss = 0` if and only if `uSyn Θ` and `uPhy Λ` agree pointwise on
`Ω`. -/
theorem intLoss_eq_zero_iff_eqOn_of_continuousOn [TopologicalSpace X]
    {Y' : Type*} [NormedAddCommGroup Y'] {μ : MeasureTheory.Measure X} [μ.IsOpenPosMeasure]
    {Ω : Set X} (hΩ : IsOpen Ω) {uPhy : P → X → Y'} {uSyn : S → X → Y'} {Θ : S} {Λ : P}
    (hint : MeasureTheory.IntegrableOn (fun x ↦ ‖uSyn Θ x - uPhy Λ x‖ ^ 2) Ω μ)
    (hPhy : ContinuousOn (uPhy Λ) Ω) (hSyn : ContinuousOn (uSyn Θ) Ω) :
    intLoss μ Ω uPhy uSyn Θ Λ = 0 ↔ Set.EqOn (uSyn Θ) (uPhy Λ) Ω := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact MeasureTheory.Measure.eqOn_open_of_ae_eq
      ((intLoss_eq_zero_iff_ae hint).mp h) hΩ hSyn hPhy
  · rw [intLoss_apply]
    exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [h hx]

section CombinedObjectives

variable {ι : Type*} [Fintype ι]

/-- Weighted HYCO joint objective with interaction weight `γ`:
`α * synLoss + β * phyLoss + γ * intLoss`, parameterized by `p = (Λ, Θ) : P × S`. -/
noncomputable def weightedTotalLoss (α β γ : ℝ) (μ : MeasureTheory.Measure X) (Ω : Set X)
    (uPhy : P → X → Y) (uSyn : S → X → Y) (obsX : ι → X) (obsU : ι → Y)
    (ℓ : Y → Y → ℝ) (regPhy : P → ℝ) (regSyn : S → ℝ) (p : P × S) : ℝ :=
  α * synLoss uSyn obsX obsU ℓ regSyn p.2 +
    β * phyLoss uPhy obsX obsU ℓ regPhy p.1 +
    γ * intLoss μ Ω uPhy uSyn p.2 p.1

/-- Definitional expansion of `Papers.arxiv_2602_23859.weightedTotalLoss`. -/
lemma weightedTotalLoss_def (α β γ : ℝ) (μ : MeasureTheory.Measure X) (Ω : Set X)
    (uPhy : P → X → Y) (uSyn : S → X → Y) (obsX : ι → X) (obsU : ι → Y)
    (ℓ : Y → Y → ℝ) (regPhy : P → ℝ) (regSyn : S → ℝ) (p : P × S) :
    weightedTotalLoss α β γ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p =
      α * synLoss uSyn obsX obsU ℓ regSyn p.2 +
        β * phyLoss uPhy obsX obsU ℓ regPhy p.1 +
        γ * intLoss μ Ω uPhy uSyn p.2 p.1 := by
  rfl

/-- Expanded pointwise evaluation of `Papers.arxiv_2602_23859.weightedTotalLoss`. -/
@[simp, grind =]
lemma weightedTotalLoss_apply (α β γ : ℝ) (μ : MeasureTheory.Measure X) (Ω : Set X)
    (uPhy : P → X → Y) (uSyn : S → X → Y) (obsX : ι → X) (obsU : ι → Y)
    (ℓ : Y → Y → ℝ) (regPhy : P → ℝ) (regSyn : S → ℝ) (p : P × S) :
    weightedTotalLoss α β γ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p =
      α * ((∑ i : ι, ℓ (uSyn p.2 (obsX i)) (obsU i)) / (Fintype.card ι : ℝ) + regSyn p.2) +
        β * ((∑ i : ι, ℓ (uPhy p.1 (obsX i)) (obsU i)) / (Fintype.card ι : ℝ) + regPhy p.1) +
        γ * ∫ x in Ω, ‖uSyn p.2 x - uPhy p.1 x‖ ^ 2 ∂μ := by
  rfl

/-- HYCO joint objective (`γ = 1`): `α * synLoss + β * phyLoss + intLoss`. -/
noncomputable def totalLoss (α β : ℝ) (μ : MeasureTheory.Measure X) (Ω : Set X)
    (uPhy : P → X → Y) (uSyn : S → X → Y) (obsX : ι → X) (obsU : ι → Y)
    (ℓ : Y → Y → ℝ) (regPhy : P → ℝ) (regSyn : S → ℝ) (p : P × S) : ℝ :=
  weightedTotalLoss α β 1 μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p

/-- Definitional expansion of `Papers.arxiv_2602_23859.totalLoss`. -/
lemma totalLoss_def (α β : ℝ) (μ : MeasureTheory.Measure X) (Ω : Set X)
    (uPhy : P → X → Y) (uSyn : S → X → Y) (obsX : ι → X) (obsU : ι → Y)
    (ℓ : Y → Y → ℝ) (regPhy : P → ℝ) (regSyn : S → ℝ) (p : P × S) :
    totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p =
      α * synLoss uSyn obsX obsU ℓ regSyn p.2 +
        β * phyLoss uPhy obsX obsU ℓ regPhy p.1 +
        intLoss μ Ω uPhy uSyn p.2 p.1 := by
  rw [totalLoss, weightedTotalLoss_def, one_mul]

/-- Expanded pointwise evaluation of `Papers.arxiv_2602_23859.totalLoss`. -/
@[simp, grind =]
lemma totalLoss_apply (α β : ℝ) (μ : MeasureTheory.Measure X) (Ω : Set X)
    (uPhy : P → X → Y) (uSyn : S → X → Y) (obsX : ι → X) (obsU : ι → Y)
    (ℓ : Y → Y → ℝ) (regPhy : P → ℝ) (regSyn : S → ℝ) (p : P × S) :
    totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p =
      α * ((∑ i : ι, ℓ (uSyn p.2 (obsX i)) (obsU i)) / (Fintype.card ι : ℝ) + regSyn p.2) +
        β * ((∑ i : ι, ℓ (uPhy p.1 (obsX i)) (obsU i)) / (Fintype.card ι : ℝ) + regPhy p.1) +
        ∫ x in Ω, ‖uSyn p.2 x - uPhy p.1 x‖ ^ 2 ∂μ := by
  simp only [totalLoss, weightedTotalLoss_apply, one_mul]

/-- Player 1 (physical model) objective: `β * phyLoss + intLoss`. -/
noncomputable def playerOneLoss (β : ℝ) (μ : MeasureTheory.Measure X) (Ω : Set X)
    (uPhy : P → X → Y) (uSyn : S → X → Y) (obsX : ι → X) (obsU : ι → Y)
    (ℓ : Y → Y → ℝ) (regPhy : P → ℝ) (Λ : P) (Θ : S) : ℝ :=
  β * phyLoss uPhy obsX obsU ℓ regPhy Λ + intLoss μ Ω uPhy uSyn Θ Λ

/-- Definitional expansion of `Papers.arxiv_2602_23859.playerOneLoss`. -/
lemma playerOneLoss_def (β : ℝ) (μ : MeasureTheory.Measure X) (Ω : Set X)
    (uPhy : P → X → Y) (uSyn : S → X → Y) (obsX : ι → X) (obsU : ι → Y)
    (ℓ : Y → Y → ℝ) (regPhy : P → ℝ) (Λ : P) (Θ : S) :
    playerOneLoss β μ Ω uPhy uSyn obsX obsU ℓ regPhy Λ Θ =
      β * phyLoss uPhy obsX obsU ℓ regPhy Λ + intLoss μ Ω uPhy uSyn Θ Λ := by
  rfl

/-- Expanded pointwise evaluation of `Papers.arxiv_2602_23859.playerOneLoss`. -/
@[simp, grind =]
lemma playerOneLoss_apply (β : ℝ) (μ : MeasureTheory.Measure X) (Ω : Set X)
    (uPhy : P → X → Y) (uSyn : S → X → Y) (obsX : ι → X) (obsU : ι → Y)
    (ℓ : Y → Y → ℝ) (regPhy : P → ℝ) (Λ : P) (Θ : S) :
    playerOneLoss β μ Ω uPhy uSyn obsX obsU ℓ regPhy Λ Θ =
      β * ((∑ i : ι, ℓ (uPhy Λ (obsX i)) (obsU i)) / (Fintype.card ι : ℝ) + regPhy Λ) +
        ∫ x in Ω, ‖uSyn Θ x - uPhy Λ x‖ ^ 2 ∂μ := by
  rfl

/-- Player 2 (synthetic model) objective: `α * synLoss + intLoss`. -/
noncomputable def playerTwoLoss (α : ℝ) (μ : MeasureTheory.Measure X) (Ω : Set X)
    (uPhy : P → X → Y) (uSyn : S → X → Y) (obsX : ι → X) (obsU : ι → Y)
    (ℓ : Y → Y → ℝ) (regSyn : S → ℝ) (Λ : P) (Θ : S) : ℝ :=
  α * synLoss uSyn obsX obsU ℓ regSyn Θ + intLoss μ Ω uPhy uSyn Θ Λ

/-- Definitional expansion of `Papers.arxiv_2602_23859.playerTwoLoss`. -/
lemma playerTwoLoss_def (α : ℝ) (μ : MeasureTheory.Measure X) (Ω : Set X)
    (uPhy : P → X → Y) (uSyn : S → X → Y) (obsX : ι → X) (obsU : ι → Y)
    (ℓ : Y → Y → ℝ) (regSyn : S → ℝ) (Λ : P) (Θ : S) :
    playerTwoLoss α μ Ω uPhy uSyn obsX obsU ℓ regSyn Λ Θ =
      α * synLoss uSyn obsX obsU ℓ regSyn Θ + intLoss μ Ω uPhy uSyn Θ Λ := by
  rfl

/-- Expanded pointwise evaluation of `Papers.arxiv_2602_23859.playerTwoLoss`. -/
@[simp, grind =]
lemma playerTwoLoss_apply (α : ℝ) (μ : MeasureTheory.Measure X) (Ω : Set X)
    (uPhy : P → X → Y) (uSyn : S → X → Y) (obsX : ι → X) (obsU : ι → Y)
    (ℓ : Y → Y → ℝ) (regSyn : S → ℝ) (Λ : P) (Θ : S) :
    playerTwoLoss α μ Ω uPhy uSyn obsX obsU ℓ regSyn Λ Θ =
      α * ((∑ i : ι, ℓ (uSyn Θ (obsX i)) (obsU i)) / (Fintype.card ι : ℝ) + regSyn Θ) +
        ∫ x in Ω, ‖uSyn Θ x - uPhy Λ x‖ ^ 2 ∂μ := by
  rfl

/-- Expressing `totalLoss` as the sum of `α * synLoss` and `playerOneLoss`. -/
theorem totalLoss_eq_add_playerOneLoss (α β : ℝ) (μ : MeasureTheory.Measure X) (Ω : Set X)
    (uPhy : P → X → Y) (uSyn : S → X → Y) (obsX : ι → X) (obsU : ι → Y)
    (ℓ : Y → Y → ℝ) (regPhy : P → ℝ) (regSyn : S → ℝ) (Λ : P) (Θ : S) :
    totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (Λ, Θ) =
      α * synLoss uSyn obsX obsU ℓ regSyn Θ +
        playerOneLoss β μ Ω uPhy uSyn obsX obsU ℓ regPhy Λ Θ := by
  rw [totalLoss_def, playerOneLoss_def]
  ring

/-- Expressing `totalLoss` as the sum of `β * phyLoss` and `playerTwoLoss`. -/
theorem totalLoss_eq_add_playerTwoLoss (α β : ℝ) (μ : MeasureTheory.Measure X) (Ω : Set X)
    (uPhy : P → X → Y) (uSyn : S → X → Y) (obsX : ι → X) (obsU : ι → Y)
    (ℓ : Y → Y → ℝ) (regPhy : P → ℝ) (regSyn : S → ℝ) (Λ : P) (Θ : S) :
    totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (Λ, Θ) =
      β * phyLoss uPhy obsX obsU ℓ regPhy Λ +
        playerTwoLoss α μ Ω uPhy uSyn obsX obsU ℓ regSyn Λ Θ := by
  rw [totalLoss_def, playerTwoLoss_def]
  ring

/-- Nonnegativity of `weightedTotalLoss` under nonnegative weights, loss, and regularizers. -/
theorem weightedTotalLoss_nonneg {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (μ : MeasureTheory.Measure X) (Ω : Set X) (uPhy : P → X → Y) (uSyn : S → X → Y)
    (obsX : ι → X) (obsU : ι → Y) {ℓ : Y → Y → ℝ} (hℓ : ∀ y₁ y₂, 0 ≤ ℓ y₁ y₂)
    {regPhy : P → ℝ} {regSyn : S → ℝ} {p : P × S}
    (hregPhy : 0 ≤ regPhy p.1) (hregSyn : 0 ≤ regSyn p.2) :
    0 ≤ weightedTotalLoss α β γ μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p := by
  rw [weightedTotalLoss_def]
  exact add_nonneg
    (add_nonneg (mul_nonneg hα (synLoss_nonneg uSyn obsX obsU hℓ hregSyn))
      (mul_nonneg hβ (phyLoss_nonneg uPhy obsX obsU hℓ hregPhy)))
    (mul_nonneg hγ (intLoss_nonneg μ Ω uPhy uSyn p.2 p.1))

/-- Nonnegativity of `totalLoss` under nonnegative weights, loss, and regularizers. -/
theorem totalLoss_nonneg {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (μ : MeasureTheory.Measure X) (Ω : Set X) (uPhy : P → X → Y) (uSyn : S → X → Y)
    (obsX : ι → X) (obsU : ι → Y) {ℓ : Y → Y → ℝ} (hℓ : ∀ y₁ y₂, 0 ≤ ℓ y₁ y₂)
    {regPhy : P → ℝ} {regSyn : S → ℝ} {p : P × S}
    (hregPhy : 0 ≤ regPhy p.1) (hregSyn : 0 ≤ regSyn p.2) :
    0 ≤ totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p :=
  weightedTotalLoss_nonneg hα hβ zero_le_one μ Ω uPhy uSyn obsX obsU hℓ hregPhy hregSyn

/-- Nonnegativity of `playerOneLoss` under nonnegative weight `β`, loss, and regularizer. -/
theorem playerOneLoss_nonneg {β : ℝ} (hβ : 0 ≤ β) (μ : MeasureTheory.Measure X) (Ω : Set X)
    (uPhy : P → X → Y) (uSyn : S → X → Y) (obsX : ι → X) (obsU : ι → Y) {ℓ : Y → Y → ℝ}
    (hℓ : ∀ y₁ y₂, 0 ≤ ℓ y₁ y₂) {regPhy : P → ℝ} {Λ : P} {Θ : S}
    (hregPhy : 0 ≤ regPhy Λ) :
    0 ≤ playerOneLoss β μ Ω uPhy uSyn obsX obsU ℓ regPhy Λ Θ :=
  add_nonneg (mul_nonneg hβ (phyLoss_nonneg uPhy obsX obsU hℓ hregPhy))
    (intLoss_nonneg μ Ω uPhy uSyn Θ Λ)

/-- Nonnegativity of `playerTwoLoss` under nonnegative weight `α`, loss, and regularizer. -/
theorem playerTwoLoss_nonneg {α : ℝ} (hα : 0 ≤ α) (μ : MeasureTheory.Measure X) (Ω : Set X)
    (uPhy : P → X → Y) (uSyn : S → X → Y) (obsX : ι → X) (obsU : ι → Y) {ℓ : Y → Y → ℝ}
    (hℓ : ∀ y₁ y₂, 0 ≤ ℓ y₁ y₂) {regSyn : S → ℝ} {Λ : P} {Θ : S}
    (hregSyn : 0 ≤ regSyn Θ) :
    0 ≤ playerTwoLoss α μ Ω uPhy uSyn obsX obsU ℓ regSyn Λ Θ :=
  add_nonneg (mul_nonneg hα (synLoss_nonneg uSyn obsX obsU hℓ hregSyn))
    (intLoss_nonneg μ Ω uPhy uSyn Θ Λ)

/-- Exact zero-loss characterization for `totalLoss`: under strictly positive weights `α, β > 0`,
a nonempty observation grid `ι`, and integrable squared discrepancy, `totalLoss` vanishes at
`(Λ, Θ)` if and only if both models interpolate all observations with zero regularization and
agree `μ.restrict Ω`-almost everywhere. -/
theorem totalLoss_eq_zero_iff {Y' : Type*} [NormedAddCommGroup Y'] [Nonempty ι]
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (μ : MeasureTheory.Measure X) (Ω : Set X)
    (uPhy : P → X → Y') (uSyn : S → X → Y') (obsX : ι → X) (obsU : ι → Y')
    {ℓ : Y' → Y' → ℝ} (hℓ_nonneg : ∀ y₁ y₂, 0 ≤ ℓ y₁ y₂)
    (hℓ_zero : ∀ y₁ y₂, ℓ y₁ y₂ = 0 ↔ y₁ = y₂) {regPhy : P → ℝ} {regSyn : S → ℝ}
    {Λ : P} {Θ : S} (hregPhy : 0 ≤ regPhy Λ) (hregSyn : 0 ≤ regSyn Θ)
    (hint : MeasureTheory.IntegrableOn (fun x ↦ ‖uSyn Θ x - uPhy Λ x‖ ^ 2) Ω μ) :
    totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (Λ, Θ) = 0 ↔
      (∀ i, uPhy Λ (obsX i) = obsU i) ∧ regPhy Λ = 0 ∧
        (∀ i, uSyn Θ (obsX i) = obsU i) ∧ regSyn Θ = 0 ∧ uSyn Θ =ᵐ[μ.restrict Ω] uPhy Λ := by
  have h1 : 0 ≤ α * synLoss uSyn obsX obsU ℓ regSyn Θ :=
    mul_nonneg hα.le (synLoss_nonneg uSyn obsX obsU hℓ_nonneg hregSyn)
  have h2 : 0 ≤ β * phyLoss uPhy obsX obsU ℓ regPhy Λ :=
    mul_nonneg hβ.le (phyLoss_nonneg uPhy obsX obsU hℓ_nonneg hregPhy)
  have h3 : 0 ≤ intLoss μ Ω uPhy uSyn Θ Λ := intLoss_nonneg μ Ω uPhy uSyn Θ Λ
  rw [totalLoss_def, add_eq_zero_iff_of_nonneg (add_nonneg h1 h2) h3,
    add_eq_zero_iff_of_nonneg h1 h2, mul_eq_zero, mul_eq_zero, or_iff_right hα.ne',
    or_iff_right hβ.ne', phyLoss_eq_zero_iff uPhy obsX obsU hℓ_nonneg hℓ_zero hregPhy,
    synLoss_eq_zero_iff uSyn obsX obsU hℓ_nonneg hℓ_zero hregSyn, intLoss_eq_zero_iff_ae hint]
  tauto

/-- Continuous-function variant of `totalLoss_eq_zero_iff` on an open domain `Ω` under an
open-positive measure `μ`. -/
theorem totalLoss_eq_zero_iff_eqOn_of_continuousOn [TopologicalSpace X]
    {Y' : Type*} [NormedAddCommGroup Y'] [Nonempty ι]
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (μ : MeasureTheory.Measure X) [μ.IsOpenPosMeasure]
    {Ω : Set X} (hΩ : IsOpen Ω) (uPhy : P → X → Y') (uSyn : S → X → Y')
    (obsX : ι → X) (obsU : ι → Y') {ℓ : Y' → Y' → ℝ} (hℓ_nonneg : ∀ y₁ y₂, 0 ≤ ℓ y₁ y₂)
    (hℓ_zero : ∀ y₁ y₂, ℓ y₁ y₂ = 0 ↔ y₁ = y₂) {regPhy : P → ℝ} {regSyn : S → ℝ}
    {Λ : P} {Θ : S} (hregPhy : 0 ≤ regPhy Λ) (hregSyn : 0 ≤ regSyn Θ)
    (hint : MeasureTheory.IntegrableOn (fun x ↦ ‖uSyn Θ x - uPhy Λ x‖ ^ 2) Ω μ)
    (hPhy : ContinuousOn (uPhy Λ) Ω) (hSyn : ContinuousOn (uSyn Θ) Ω) :
    totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (Λ, Θ) = 0 ↔
      (∀ i, uPhy Λ (obsX i) = obsU i) ∧ regPhy Λ = 0 ∧
        (∀ i, uSyn Θ (obsX i) = obsU i) ∧ regSyn Θ = 0 ∧ Set.EqOn (uSyn Θ) (uPhy Λ) Ω := by
  rw [totalLoss_eq_zero_iff hα hβ μ Ω uPhy uSyn obsX obsU hℓ_nonneg hℓ_zero hregPhy hregSyn hint]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ by
      rw [← intLoss_eq_zero_iff_ae hint, intLoss_eq_zero_iff_eqOn_of_continuousOn hΩ hint hPhy hSyn]

end CombinedObjectives

end InteractionAndTotals

end Losses

/-! ### Two-Player Exact Potential Game, Nash Equilibria, and Extreme-Weight Regimes -/

section GameTheory

section StrategySpace

universe u

/-- Two-player HYCO strategy family indexing physical parameters `P` at player `0` and synthetic
parameters `S` at player `1`. -/
@[expose] def HycoPlayers (P S : Type u) : Fin 2 → Type u :=
  fun i ↦ if i = 0 then P else S

/-- Definitional expansion of `Papers.arxiv_2602_23859.HycoPlayers`. -/
lemma HycoPlayers_def (P S : Type u) (i : Fin 2) :
    HycoPlayers P S i = if i = 0 then P else S := by
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2602_23859.HycoPlayers`. -/
@[grind =]
lemma HycoPlayers_apply (P S : Type u) (i : Fin 2) :
    HycoPlayers P S i = if i = 0 then P else S := by
  rfl

/-- Canonical equivalence between dependent two-player profiles `∀ i, HycoPlayers P S i` and
product pairs `P × S`. -/
@[expose] def hycoEquivProd (P S : Type u) : (∀ i, HycoPlayers P S i) ≃ P × S where
  toFun x := (x 0, x 1)
  invFun p := fun i ↦ if h : i = 0 then h ▸ p.1 else (Fin.eq_one_of_ne_zero i h) ▸ p.2
  left_inv x := by
    ext i
    fin_cases i <;> rfl
  right_inv p := by
    ext <;> rfl

/-- Definitional expansion of `Papers.arxiv_2602_23859.hycoEquivProd`. -/
lemma hycoEquivProd_def (P S : Type u) (x : ∀ i, HycoPlayers P S i) :
    hycoEquivProd P S x = (x 0, x 1) := by
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2602_23859.hycoEquivProd`. -/
@[simp, grind =]
lemma hycoEquivProd_apply (P S : Type u) (x : ∀ i, HycoPlayers P S i) :
    hycoEquivProd P S x = (x 0, x 1) := by
  rfl

/-- Player-0 component of `(hycoEquivProd P S).symm p`. -/
@[simp, grind =]
lemma hycoEquivProd_symm_zero (P S : Type u) (p : P × S) :
    (hycoEquivProd P S).symm p 0 = p.1 := by
  rfl

/-- Player-1 component of `(hycoEquivProd P S).symm p`. -/
@[simp, grind =]
lemma hycoEquivProd_symm_one (P S : Type u) (p : P × S) :
    (hycoEquivProd P S).symm p 1 = p.2 := by
  rfl

/-- Updating player `0` maps under `hycoEquivProd` to `(Λ', x 1)`. -/
lemma hycoEquivProd_update_zero {P S : Type u} (x : ∀ i, HycoPlayers P S i) (Λ' : P) :
    hycoEquivProd P S (Function.update x 0 Λ') = (Λ', x 1) := by
  rfl

/-- Updating player `1` maps under `hycoEquivProd` to `(x 0, Θ')`. -/
lemma hycoEquivProd_update_one {P S : Type u} (x : ∀ i, HycoPlayers P S i) (Θ' : S) :
    hycoEquivProd P S (Function.update x 1 Θ') = (x 0, Θ') := by
  rfl

/-- Updating player `0` on `(hycoEquivProd P S).symm (Λ, Θ)` yields the image of `(Λ', Θ)`. -/
@[simp]
lemma update_hycoEquivProd_symm_zero {P S : Type u} (Λ Λ' : P) (Θ : S) :
    Function.update ((hycoEquivProd P S).symm (Λ, Θ)) 0 Λ' =
      (hycoEquivProd P S).symm (Λ', Θ) := by
  ext i
  fin_cases i <;> rfl

/-- Updating player `1` on `(hycoEquivProd P S).symm (Λ, Θ)` yields the image of `(Λ, Θ')`. -/
@[simp]
lemma update_hycoEquivProd_symm_one {P S : Type u} (Λ : P) (Θ Θ' : S) :
    Function.update ((hycoEquivProd P S).symm (Λ, Θ)) 1 Θ' =
      (hycoEquivProd P S).symm (Λ, Θ') := by
  ext i
  fin_cases i <;> rfl

/-- Product-wise normed additive commutative group structure on `HycoPlayers P S`. -/
instance instNormedAddCommGroupHycoPlayers {P S : Type u}
    [NormedAddCommGroup P] [NormedAddCommGroup S] :
    ∀ i : Fin 2, NormedAddCommGroup (HycoPlayers P S i)
  | 0 => inferInstanceAs (NormedAddCommGroup P)
  | 1 => inferInstanceAs (NormedAddCommGroup S)

/-- Product-wise real inner product space structure on `HycoPlayers P S`. -/
instance instInnerProductSpaceHycoPlayers {P S : Type u}
    [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] :
    ∀ i : Fin 2, InnerProductSpace ℝ (HycoPlayers P S i)
  | 0 => inferInstanceAs (InnerProductSpace ℝ P)
  | 1 => inferInstanceAs (InnerProductSpace ℝ S)

end StrategySpace

section PotentialAndNash

universe u

variable {X Y ι : Type*} {P S : Type u} [Fintype ι] [MeasurableSpace X] [SeminormedAddCommGroup Y]

/-- Two-player HYCO cost profile over `HycoPlayers P S`, assigning `playerOneLoss` to player `0`
and `playerTwoLoss` to player `1`. -/
noncomputable def hycoPlayerCost (α β : ℝ) (μ : MeasureTheory.Measure X) (Ω : Set X)
    (uPhy : P → X → Y) (uSyn : S → X → Y) (obsX : ι → X) (obsU : ι → Y)
    (ℓ : Y → Y → ℝ) (regPhy : P → ℝ) (regSyn : S → ℝ)
    (i : Fin 2) (x : ∀ j, HycoPlayers P S j) : ℝ :=
  if i = 0 then
    playerOneLoss β μ Ω uPhy uSyn obsX obsU ℓ regPhy (x 0) (x 1)
  else
    playerTwoLoss α μ Ω uPhy uSyn obsX obsU ℓ regSyn (x 0) (x 1)

/-- Definitional expansion of `Papers.arxiv_2602_23859.hycoPlayerCost`. -/
lemma hycoPlayerCost_def (α β : ℝ) (μ : MeasureTheory.Measure X) (Ω : Set X)
    (uPhy : P → X → Y) (uSyn : S → X → Y) (obsX : ι → X) (obsU : ι → Y)
    (ℓ : Y → Y → ℝ) (regPhy : P → ℝ) (regSyn : S → ℝ)
    (i : Fin 2) (x : ∀ j, HycoPlayers P S j) :
    hycoPlayerCost α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn i x =
      if i = 0 then playerOneLoss β μ Ω uPhy uSyn obsX obsU ℓ regPhy (x 0) (x 1)
      else playerTwoLoss α μ Ω uPhy uSyn obsX obsU ℓ regSyn (x 0) (x 1) := by
  rfl

/-- Player-0 evaluation of `hycoPlayerCost` equals `playerOneLoss`. -/
lemma hycoPlayerCost_zero (α β : ℝ) (μ : MeasureTheory.Measure X) (Ω : Set X)
    (uPhy : P → X → Y) (uSyn : S → X → Y) (obsX : ι → X) (obsU : ι → Y)
    (ℓ : Y → Y → ℝ) (regPhy : P → ℝ) (regSyn : S → ℝ) (x : ∀ j, HycoPlayers P S j) :
    hycoPlayerCost α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn 0 x =
      playerOneLoss β μ Ω uPhy uSyn obsX obsU ℓ regPhy (x 0) (x 1) := by
  simp only [hycoPlayerCost_def, ↓reduceIte]

/-- Player-1 evaluation of `hycoPlayerCost` equals `playerTwoLoss`. -/
lemma hycoPlayerCost_one (α β : ℝ) (μ : MeasureTheory.Measure X) (Ω : Set X)
    (uPhy : P → X → Y) (uSyn : S → X → Y) (obsX : ι → X) (obsU : ι → Y)
    (ℓ : Y → Y → ℝ) (regPhy : P → ℝ) (regSyn : S → ℝ) (x : ∀ j, HycoPlayers P S j) :
    hycoPlayerCost α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn 1 x =
      playerTwoLoss α μ Ω uPhy uSyn obsX obsU ℓ regSyn (x 0) (x 1) := by
  simp only [hycoPlayerCost_def, one_ne_zero, ↓reduceIte]

/-- Pointwise evaluation of `Papers.arxiv_2602_23859.hycoPlayerCost`. -/
@[simp, grind =]
lemma hycoPlayerCost_apply (α β : ℝ) (μ : MeasureTheory.Measure X) (Ω : Set X)
    (uPhy : P → X → Y) (uSyn : S → X → Y) (obsX : ι → X) (obsU : ι → Y)
    (ℓ : Y → Y → ℝ) (regPhy : P → ℝ) (regSyn : S → ℝ)
    (i : Fin 2) (x : ∀ j, HycoPlayers P S j) :
    hycoPlayerCost α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn i x =
      if i = 0 then
        β * ((∑ k : ι, ℓ (uPhy (x 0) (obsX k)) (obsU k)) / (Fintype.card ι : ℝ) + regPhy (x 0)) +
          ∫ z in Ω, ‖uSyn (x 1) z - uPhy (x 0) z‖ ^ 2 ∂μ
      else
        α * ((∑ k : ι, ℓ (uSyn (x 1) (obsX k)) (obsU k)) / (Fintype.card ι : ℝ) + regSyn (x 1)) +
          ∫ z in Ω, ‖uSyn (x 1) z - uPhy (x 0) z‖ ^ 2 ∂μ := by
  rfl

private lemma update_hyco_zero_eq {x : ∀ j, HycoPlayers P S j} (Λ' : P) :
    (Function.update x 0 Λ' 0 : P) = Λ' ∧ (Function.update x 0 Λ' 1 : S) = x 1 :=
  ⟨rfl, rfl⟩

private lemma update_hyco_one_eq {x : ∀ j, HycoPlayers P S j} (Θ' : S) :
    (Function.update x 1 Θ' 0 : P) = x 0 ∧ (Function.update x 1 Θ' 1 : S) = Θ' :=
  ⟨rfl, rfl⟩

/-- Exact potential theorem for HYCO: the negated player costs `-hycoPlayerCost` form an exact
potential game (`GameTheory.IsExactPotential`) with potential `-totalLoss`. -/
theorem isExactPotential_neg_hycoPlayerCost (α β : ℝ) (μ : MeasureTheory.Measure X) (Ω : Set X)
    (uPhy : P → X → Y) (uSyn : S → X → Y) (obsX : ι → X) (obsU : ι → Y)
    (ℓ : Y → Y → ℝ) (regPhy : P → ℝ) (regSyn : S → ℝ) :
    GameTheory.IsExactPotential
      (fun i x ↦ -hycoPlayerCost α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn i x)
      (fun x ↦ -totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (hycoEquivProd P S x)) := by
  intro x i y
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · let y' : P := y
    let x₀ : P := x 0
    let x₁ : S := x 1
    obtain ⟨h0, h1⟩ := update_hyco_zero_eq (x := x) y'
    change -hycoPlayerCost α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn 0 (Function.update x 0 y') -
        (-hycoPlayerCost α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn 0 x) =
      -totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn
          (hycoEquivProd P S (Function.update x 0 y')) -
        (-totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (hycoEquivProd P S x))
    rw [hycoPlayerCost_zero, hycoPlayerCost_zero, hycoEquivProd_update_zero, hycoEquivProd_apply]
    change -playerOneLoss β μ Ω uPhy uSyn obsX obsU ℓ regPhy (Function.update x 0 y' 0)
          (Function.update x 0 y' 1) - (-playerOneLoss β μ Ω uPhy uSyn obsX obsU ℓ regPhy x₀ x₁) =
      -totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (y', x₁) -
        (-totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (x₀, x₁))
    rw [h0, h1, totalLoss_eq_add_playerOneLoss, totalLoss_eq_add_playerOneLoss]
    ring
  · let y' : S := y
    let x₀ : P := x 0
    let x₁ : S := x 1
    obtain ⟨h0, h1⟩ := update_hyco_one_eq (x := x) y'
    change -hycoPlayerCost α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn 1 (Function.update x 1 y') -
        (-hycoPlayerCost α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn 1 x) =
      -totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn
          (hycoEquivProd P S (Function.update x 1 y')) -
        (-totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (hycoEquivProd P S x))
    rw [hycoPlayerCost_one, hycoPlayerCost_one, hycoEquivProd_update_one, hycoEquivProd_apply]
    change -playerTwoLoss α μ Ω uPhy uSyn obsX obsU ℓ regSyn (Function.update x 1 y' 0)
          (Function.update x 1 y' 1) - (-playerTwoLoss α μ Ω uPhy uSyn obsX obsU ℓ regSyn x₀ x₁) =
      -totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (x₀, y') -
        (-totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (x₀, x₁))
    rw [h0, h1, totalLoss_eq_add_playerTwoLoss, totalLoss_eq_add_playerTwoLoss]
    ring

/-- Unilateral minimization characterization of HYCO Nash equilibria: `(ΛStar, ΘStar)` is a
cost-minimization Nash equilibrium if and only if `ΛStar` minimizes `totalLoss (·, ΘStar)` and
`ΘStar` minimizes `totalLoss (ΛStar, ·)`. -/
theorem isCostNashEquilibrium_hyco_iff (α β : ℝ) (μ : MeasureTheory.Measure X) (Ω : Set X)
    (uPhy : P → X → Y) (uSyn : S → X → Y) (obsX : ι → X) (obsU : ι → Y)
    (ℓ : Y → Y → ℝ) (regPhy : P → ℝ) (regSyn : S → ℝ) (ΛStar : P) (ΘStar : S) :
    GameTheory.IsCostNashEquilibriumOn (fun _ ↦ Set.univ)
        (hycoPlayerCost α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn)
        ((hycoEquivProd P S).symm (ΛStar, ΘStar)) ↔
      IsMinOn (fun Λ ↦ totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (Λ, ΘStar))
          Set.univ ΛStar ∧
        IsMinOn (fun Θ ↦ totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (ΛStar, Θ))
          Set.univ ΘStar := by
  rw [GameTheory.isCostNashEquilibriumOn_iff]
  simp only [Set.mem_univ, implies_true, true_and, Fin.forall_fin_two, isMinOn_iff, forall_const]
  have hdiff0 : ∀ Λ : P,
      (playerOneLoss β μ Ω uPhy uSyn obsX obsU ℓ regPhy ΛStar ΘStar ≤
          playerOneLoss β μ Ω uPhy uSyn obsX obsU ℓ regPhy Λ ΘStar ↔
        totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (ΛStar, ΘStar) ≤
          totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (Λ, ΘStar)) := fun Λ ↦ by
    rw [totalLoss_eq_add_playerOneLoss, totalLoss_eq_add_playerOneLoss]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hdiff1 : ∀ Θ : S,
      (playerTwoLoss α μ Ω uPhy uSyn obsX obsU ℓ regSyn ΛStar ΘStar ≤
          playerTwoLoss α μ Ω uPhy uSyn obsX obsU ℓ regSyn ΛStar Θ ↔
        totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (ΛStar, ΘStar) ≤
          totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (ΛStar, Θ)) := fun Θ ↦ by
    rw [totalLoss_eq_add_playerTwoLoss, totalLoss_eq_add_playerTwoLoss]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨fun Λ ↦ (hdiff0 Λ).mp ?_, fun Θ ↦ (hdiff1 Θ).mp ?_⟩
    · have hle := h0 Λ
      rw [hycoPlayerCost_zero, hycoPlayerCost_zero] at hle
      exact hle
    · have hle := h1 Θ
      rw [hycoPlayerCost_one, hycoPlayerCost_one] at hle
      exact hle
  · rintro ⟨h0, h1⟩
    refine ⟨fun Λ ↦ ?_, fun Θ ↦ ?_⟩
    · let Λ' : P := Λ
      rw [hycoPlayerCost_zero, hycoPlayerCost_zero]
      exact (hdiff0 Λ').mpr (h0 Λ')
    · let Θ' : S := Θ
      rw [hycoPlayerCost_one, hycoPlayerCost_one]
      exact (hdiff1 Θ').mpr (h1 Θ')

/-- Every global minimizer of `totalLoss` is a HYCO cost-minimization Nash equilibrium. -/
theorem isCostNashEquilibrium_hyco_of_isMinOn {α β : ℝ} {μ : MeasureTheory.Measure X} {Ω : Set X}
    {uPhy : P → X → Y} {uSyn : S → X → Y} {obsX : ι → X} {obsU : ι → Y}
    {ℓ : Y → Y → ℝ} {regPhy : P → ℝ} {regSyn : S → ℝ} {ΛStar : P} {ΘStar : S}
    (hmin : IsMinOn (totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn)
      Set.univ (ΛStar, ΘStar)) :
    GameTheory.IsCostNashEquilibriumOn (fun _ ↦ Set.univ)
      (hycoPlayerCost α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn)
      ((hycoEquivProd P S).symm (ΛStar, ΘStar)) := by
  have hpot := (isExactPotential_neg_hycoPlayerCost α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn
    ).isExactPotentialOn (fun _ ↦ Set.univ)
  have hmax : IsMaxOn
      (fun x ↦ -totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (hycoEquivProd P S x))
      (Set.pi Set.univ fun _ ↦ Set.univ) ((hycoEquivProd P S).symm (ΛStar, ΘStar)) := by
    intro x _
    simp only [Equiv.apply_symm_apply, neg_le_neg_iff]
    exact hmin (Set.mem_univ _)
  exact GameTheory.isCostNashEquilibriumOn_iff_isNashEquilibriumOn_neg.mpr
    (hpot.isNashEquilibriumOn_of_isMaxOn (fun _ _ ↦ Set.mem_univ _) hmax)

/-- Global optimality of HYCO Nash equilibria for jointly convex differentiable objectives on real
normed parameter spaces `P` and `S`: if `totalLoss` is `ConvexOn ℝ Set.univ` and Fréchet
differentiable at `(ΛStar, ΘStar)`, then any HYCO Nash equilibrium `(ΛStar, ΘStar)` is a global
minimizer of `totalLoss`. -/
theorem isMinOn_totalLoss_of_isCostNashEquilibrium_convex
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup S] [NormedSpace ℝ S]
    {α β : ℝ} {μ : MeasureTheory.Measure X} {Ω : Set X}
    {uPhy : P → X → Y} {uSyn : S → X → Y} {obsX : ι → X} {obsU : ι → Y}
    {ℓ : Y → Y → ℝ} {regPhy : P → ℝ} {regSyn : S → ℝ}
    {df : P × S →L[ℝ] ℝ} {ΛStar : P} {ΘStar : S}
    (hconv : ConvexOn ℝ Set.univ
      (totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn))
    (hdiff : HasFDerivAt
      (totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn) df (ΛStar, ΘStar))
    (hne : GameTheory.IsCostNashEquilibriumOn (fun _ ↦ Set.univ)
      (hycoPlayerCost α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn)
      ((hycoEquivProd P S).symm (ΛStar, ΘStar))) :
    IsMinOn (totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn) Set.univ (ΛStar, ΘStar) := by
  obtain ⟨hminPhy, hminSyn⟩ :=
    (isCostNashEquilibrium_hyco_iff α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn ΛStar ΘStar).mp
      hne
  have hlocPhy : IsLocalMin
      (fun Λ ↦ totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (Λ, ΘStar)) ΛStar :=
    Filter.Eventually.of_forall fun Λ ↦ hminPhy (Set.mem_univ Λ)
  have hlocSyn : IsLocalMin
      (fun Θ ↦ totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (ΛStar, Θ)) ΘStar :=
    Filter.Eventually.of_forall fun Θ ↦ hminSyn (Set.mem_univ Θ)
  have h0Phy : df.comp (ContinuousLinearMap.inl ℝ P S) = 0 :=
    hlocPhy.hasFDerivAt_eq_zero (hdiff.comp ΛStar (hasFDerivAt_prodMk_left ΛStar ΘStar))
  have h0Syn : df.comp (ContinuousLinearMap.inr ℝ P S) = 0 :=
    hlocSyn.hasFDerivAt_eq_zero (hdiff.comp ΘStar (hasFDerivAt_prodMk_right ΛStar ΘStar))
  have hdf0 : df = 0 := by
    ext v
    · simpa using DFunLike.congr_fun h0Phy v
    · simpa using DFunLike.congr_fun h0Syn v
  intro p _
  have hsc := (strongConvexOn_zero.2 hconv).add_add_le_of_hasFDerivWithinAt
    (Set.mem_univ (ΛStar, ΘStar)) (Set.mem_univ p) hdiff.hasFDerivWithinAt
  simp only [hdf0, zero_apply, add_zero, zero_div, zero_mul] at hsc
  exact hsc

private lemma inner_grad_eq_zero_of_min_line {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {J : E → ℝ} {g : E → E} {xStar dir : E}
    (hderiv : HasFDerivAt J (innerSL ℝ (g xStar)) xStar)
    (hmin : ∀ t : ℝ, J xStar ≤ J (xStar + t • dir)) :
    inner ℝ (g xStar) dir = 0 := by
  have hseg : HasDerivAt (fun t : ℝ ↦ xStar + t • dir) dir 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const dir).const_add xStar
  have hf0 : HasFDerivAt J (innerSL ℝ (g xStar)) (xStar + (0 : ℝ) • dir) := by
    simpa only [zero_smul, add_zero] using hderiv
  have hline : HasDerivAt (fun t : ℝ ↦ J (xStar + t • dir)) (inner ℝ (g xStar) dir) 0 := by
    simpa [Function.comp_def] using HasFDerivAt.comp_hasDerivAt (0 : ℝ) hf0 hseg
  have hloc : IsLocalMin (fun t : ℝ ↦ J (xStar + t • dir)) 0 :=
    Filter.Eventually.of_forall fun t ↦ by simpa using hmin t
  exact hloc.hasDerivAt_eq_zero hline

/-- First-order gradient stationarity of HYCO Nash equilibria under `TauCeti.HasLipschitzGrad`:
on real inner product parameter spaces `P` and `S`, if the lifted joint objective on
`PiLp 2 (HycoPlayers P S)` has `L`-Lipschitz gradient `g`, then `g` vanishes at every HYCO Nash
equilibrium. -/
theorem grad_eq_zero_of_isCostNashEquilibrium_hasLipschitzGrad
    [NormedAddCommGroup P] [InnerProductSpace ℝ P] [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {α β L : ℝ} {μ : MeasureTheory.Measure X} {Ω : Set X}
    {uPhy : P → X → Y} {uSyn : S → X → Y} {obsX : ι → X} {obsU : ι → Y}
    {ℓ : Y → Y → ℝ} {regPhy : P → ℝ} {regSyn : S → ℝ}
    {g : PiLp 2 (HycoPlayers P S) → PiLp 2 (HycoPlayers P S)} {ΛStar : P} {ΘStar : S}
    (hsmooth : TauCeti.HasLipschitzGrad L
      (fun x ↦ totalLoss α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn
        (hycoEquivProd P S (WithLp.ofLp x)))
      g)
    (hne : GameTheory.IsCostNashEquilibriumOn (fun _ ↦ Set.univ)
      (hycoPlayerCost α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn)
      ((hycoEquivProd P S).symm (ΛStar, ΘStar))) :
    g (WithLp.toLp 2 ((hycoEquivProd P S).symm (ΛStar, ΘStar))) = 0 := by
  let xStar : PiLp 2 (HycoPlayers P S) := WithLp.toLp 2 ((hycoEquivProd P S).symm (ΛStar, ΘStar))
  obtain ⟨hminPhy, hminSyn⟩ :=
    (isCostNashEquilibrium_hyco_iff α β μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn ΛStar ΘStar).mp
      hne
  have hderiv := hsmooth.hasFDerivAt xStar
  have hinner0 : ∀ v : P, inner ℝ (g xStar 0) v = 0 := by
    intro v
    let dir : PiLp 2 (HycoPlayers P S) := WithLp.toLp 2 ((hycoEquivProd P S).symm (v, 0))
    have hd0 := inner_grad_eq_zero_of_min_line hderiv (dir := dir) fun t ↦ by
      have heq1 : hycoEquivProd P S (WithLp.ofLp xStar) = (ΛStar, ΘStar) := rfl
      have heq2 : hycoEquivProd P S (WithLp.ofLp (xStar + t • dir)) = (ΛStar + t • v, ΘStar) := by
        rw [hycoEquivProd_apply]
        refine Prod.ext ?_ ?_
        · change (xStar + t • dir) 0 = ΛStar + t • v
          rw [PiLp.add_apply, PiLp.smul_apply]
          rfl
        · change (xStar + t • dir) 1 = ΘStar
          rw [PiLp.add_apply, PiLp.smul_apply]
          change ΘStar + t • (0 : S) = ΘStar
          rw [smul_zero, add_zero]
      rw [heq1, heq2]
      exact hminPhy (Set.mem_univ (ΛStar + t • v))
    have hinner_eq : inner ℝ (g xStar) dir = inner ℝ (g xStar 0) v := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      change inner ℝ (g xStar 0) v + inner ℝ (g xStar 1) (0 : HycoPlayers P S 1) =
        inner ℝ (g xStar 0) v
      rw [inner_zero_right, add_zero]
    exact hinner_eq ▸ hd0
  have hinner1 : ∀ w : S, inner ℝ (g xStar 1) w = 0 := by
    intro w
    let dir : PiLp 2 (HycoPlayers P S) := WithLp.toLp 2 ((hycoEquivProd P S).symm (0, w))
    have hd0 := inner_grad_eq_zero_of_min_line hderiv (dir := dir) fun t ↦ by
      have heq1 : hycoEquivProd P S (WithLp.ofLp xStar) = (ΛStar, ΘStar) := rfl
      have heq2 : hycoEquivProd P S (WithLp.ofLp (xStar + t • dir)) = (ΛStar, ΘStar + t • w) := by
        rw [hycoEquivProd_apply]
        refine Prod.ext ?_ ?_
        · change (xStar + t • dir) 0 = ΛStar
          rw [PiLp.add_apply, PiLp.smul_apply]
          change ΛStar + t • (0 : P) = ΛStar
          rw [smul_zero, add_zero]
        · change (xStar + t • dir) 1 = ΘStar + t • w
          rw [PiLp.add_apply, PiLp.smul_apply]
          rfl
      rw [heq1, heq2]
      exact hminSyn (Set.mem_univ (ΘStar + t • w))
    have hinner_eq : inner ℝ (g xStar) dir = inner ℝ (g xStar 1) w := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      change inner ℝ (g xStar 0) (0 : HycoPlayers P S 0) + inner ℝ (g xStar 1) w =
        inner ℝ (g xStar 1) w
      rw [inner_zero_right, zero_add]
    exact hinner_eq ▸ hd0
  ext i
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · exact inner_self_eq_zero.mp (hinner0 (g xStar 0))
  · exact inner_self_eq_zero.mp (hinner1 (g xStar 1))

end PotentialAndNash

section NonconvexCounterexample

private lemma quad_three_sub_two_pos (t : ℝ) : 0 < (3 * t - 2) ^ 2 + 4 * (t - 1) ^ 2 := by
  have hpos : 0 ≤ (3 * t - 2) ^ 2 + 4 * (t - 1) ^ 2 := by positivity
  refine lt_of_le_of_ne hpos fun heq ↦ ?_
  have h1 : (3 * t - 2) ^ 2 = 0 := by nlinarith [sq_nonneg (t - 1)]
  have h2 : (t - 1) ^ 2 = 0 := by nlinarith [sq_nonneg (3 * t - 2)]
  have h3 : 3 * t - 2 = 0 := sq_eq_zero_iff.mp h1
  have h4 : t - 1 = 0 := sq_eq_zero_iff.mp h2
  linarith

/-- Explicit smooth non-convex HYCO witness on `ℝ` showing sharpness of the convexity hypothesis:
`(ΛStar, ΘStar) = (0, 0)` is a strict HYCO Nash equilibrium, yet `totalLoss` is smooth and
strictly smaller at `(1, 1)` (`totalLoss (1, 1) = 0 < 1 = totalLoss (0, 0)`). -/
theorem exists_nonconvex_hyco_nash_not_globalMin :
    ∃ (α β : ℝ) (Ω : Set ℝ) (uPhy uSyn : ℝ → ℝ → ℝ) (obsX : Fin 1 → ℝ) (obsU : Fin 1 → ℝ)
      (regPhy regSyn : ℝ → ℝ) (ΛStar ΘStar ΛMin ΘMin : ℝ),
      0 < α ∧ 0 < β ∧ (∀ p, 0 ≤ regPhy p) ∧ (∀ q, 0 ≤ regSyn q) ∧
      Differentiable ℝ (totalLoss α β MeasureTheory.volume Ω uPhy uSyn obsX obsU
        (fun y₁ y₂ ↦ ‖y₁ - y₂‖ ^ 2) regPhy regSyn) ∧
      GameTheory.IsCostNashEquilibriumOn (fun _ ↦ Set.univ)
        (hycoPlayerCost α β MeasureTheory.volume Ω uPhy uSyn obsX obsU
          (fun y₁ y₂ ↦ ‖y₁ - y₂‖ ^ 2) regPhy regSyn)
        ((hycoEquivProd ℝ ℝ).symm (ΛStar, ΘStar)) ∧
      (∀ Λ ≠ ΛStar,
        playerOneLoss β MeasureTheory.volume Ω uPhy uSyn obsX obsU
          (fun y₁ y₂ ↦ ‖y₁ - y₂‖ ^ 2) regPhy ΛStar ΘStar <
        playerOneLoss β MeasureTheory.volume Ω uPhy uSyn obsX obsU
          (fun y₁ y₂ ↦ ‖y₁ - y₂‖ ^ 2) regPhy Λ ΘStar) ∧
      (∀ Θ ≠ ΘStar,
        playerTwoLoss α MeasureTheory.volume Ω uPhy uSyn obsX obsU
          (fun y₁ y₂ ↦ ‖y₁ - y₂‖ ^ 2) regSyn ΛStar ΘStar <
        playerTwoLoss α MeasureTheory.volume Ω uPhy uSyn obsX obsU
          (fun y₁ y₂ ↦ ‖y₁ - y₂‖ ^ 2) regSyn ΛStar Θ) ∧
      totalLoss α β MeasureTheory.volume Ω uPhy uSyn obsX obsU
          (fun y₁ y₂ ↦ ‖y₁ - y₂‖ ^ 2) regPhy regSyn (ΛMin, ΘMin) <
        totalLoss α β MeasureTheory.volume Ω uPhy uSyn obsX obsU
          (fun y₁ y₂ ↦ ‖y₁ - y₂‖ ^ 2) regPhy regSyn (ΛStar, ΘStar) ∧
      ¬ IsMinOn (totalLoss α β MeasureTheory.volume Ω uPhy uSyn obsX obsU
          (fun y₁ y₂ ↦ ‖y₁ - y₂‖ ^ 2) regPhy regSyn) Set.univ (ΛStar, ΘStar) := by
  let α : ℝ := 1 / 2
  let β : ℝ := 1 / 2
  let Ω : Set ℝ := Set.Ioo (0 : ℝ) 1
  let uPhy : ℝ → ℝ → ℝ := fun Λ _ ↦ Λ ^ 2
  let uSyn : ℝ → ℝ → ℝ := fun Θ _ ↦ Θ ^ 2
  let obsX : Fin 1 → ℝ := fun _ ↦ 0
  let obsU : Fin 1 → ℝ := fun _ ↦ 1
  let regPhy : ℝ → ℝ := fun Λ ↦ 10 * Λ ^ 2 * (Λ - 1) ^ 2
  let regSyn : ℝ → ℝ := fun Θ ↦ 10 * Θ ^ 2 * (Θ - 1) ^ 2
  let ℓ : ℝ → ℝ → ℝ := fun y₁ y₂ ↦ ‖y₁ - y₂‖ ^ 2
  have hvol : MeasureTheory.volume.real Ω = 1 := by
    simp [Ω, MeasureTheory.measureReal_def, Real.volume_Ioo]
  have hint_eq :
      ∀ Θ Λ : ℝ, intLoss MeasureTheory.volume Ω uPhy uSyn Θ Λ = (Θ ^ 2 - Λ ^ 2) ^ 2 := by
    intro Θ Λ
    simp only [intLoss_apply, uPhy, uSyn]
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, hvol, one_mul]
    simp [Real.norm_eq_abs, sq_abs]
  have htot_eq :
      totalLoss α β MeasureTheory.volume Ω uPhy uSyn obsX obsU ℓ regPhy regSyn =
        fun p : ℝ × ℝ ↦
          (1 / 2 : ℝ) * ((p.2 ^ 2 - 1) ^ 2 + 10 * p.2 ^ 2 * (p.2 - 1) ^ 2) +
            (1 / 2 : ℝ) * ((p.1 ^ 2 - 1) ^ 2 + 10 * p.1 ^ 2 * (p.1 - 1) ^ 2) +
            (p.2 ^ 2 - p.1 ^ 2) ^ 2 := by
    ext p
    rw [totalLoss_def, hint_eq]
    simp [α, β, uPhy, uSyn, obsX, obsU, regPhy, regSyn, ℓ, Real.norm_eq_abs, sq_abs]
  have hp1_eq : ∀ Λ : ℝ,
      playerOneLoss β MeasureTheory.volume Ω uPhy uSyn obsX obsU ℓ regPhy Λ 0 =
        1 / 2 + (1 / 2) * Λ ^ 2 * ((3 * Λ - 2) ^ 2 + 4 * (Λ - 1) ^ 2) := by
    intro Λ
    rw [playerOneLoss_def, hint_eq]
    simp only [β, phyLoss_apply, Fin.sum_univ_one, Fintype.card_fin, Nat.cast_one, div_one,
      uPhy, obsX, obsU, regPhy, ℓ, Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_sub, neg_sq]
    ring
  have hp2_eq : ∀ Θ : ℝ,
      playerTwoLoss α MeasureTheory.volume Ω uPhy uSyn obsX obsU ℓ regSyn 0 Θ =
        1 / 2 + (1 / 2) * Θ ^ 2 * ((3 * Θ - 2) ^ 2 + 4 * (Θ - 1) ^ 2) := by
    intro Θ
    rw [playerTwoLoss_def, hint_eq]
    simp only [α, synLoss_apply, Fin.sum_univ_one, Fintype.card_fin, Nat.cast_one, div_one,
      uSyn, obsX, obsU, regSyn, ℓ, Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sub_zero]
    ring
  have hstrict1 : ∀ Λ : ℝ, Λ ≠ 0 →
      playerOneLoss β MeasureTheory.volume Ω uPhy uSyn obsX obsU ℓ regPhy 0 0 <
        playerOneLoss β MeasureTheory.volume Ω uPhy uSyn obsX obsU ℓ regPhy Λ 0 := by
    intro Λ hΛ
    rw [hp1_eq 0, hp1_eq Λ]
    nlinarith [quad_three_sub_two_pos Λ, sq_pos_of_ne_zero hΛ]
  have hstrict2 : ∀ Θ : ℝ, Θ ≠ 0 →
      playerTwoLoss α MeasureTheory.volume Ω uPhy uSyn obsX obsU ℓ regSyn 0 0 <
        playerTwoLoss α MeasureTheory.volume Ω uPhy uSyn obsX obsU ℓ regSyn 0 Θ := by
    intro Θ hΘ
    rw [hp2_eq 0, hp2_eq Θ]
    nlinarith [quad_three_sub_two_pos Θ, sq_pos_of_ne_zero hΘ]
  have hdiff : Differentiable ℝ
      (totalLoss α β MeasureTheory.volume Ω uPhy uSyn obsX obsU ℓ regPhy regSyn) := by
    rw [htot_eq]
    fun_prop
  have hnash : GameTheory.IsCostNashEquilibriumOn (fun _ ↦ Set.univ)
      (hycoPlayerCost α β MeasureTheory.volume Ω uPhy uSyn obsX obsU ℓ regPhy regSyn)
      ((hycoEquivProd ℝ ℝ).symm (0, 0)) := by
    rw [GameTheory.isCostNashEquilibriumOn_iff]
    refine ⟨fun _ ↦ Set.mem_univ _, fun i y _ ↦ ?_⟩
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · let y' : ℝ := y
      rw [hycoPlayerCost_zero, hycoPlayerCost_zero]
      by_cases hy : y' = 0
      · subst hy; exact le_rfl
      · exact (hstrict1 y' hy).le
    · let y' : ℝ := y
      rw [hycoPlayerCost_one, hycoPlayerCost_one]
      by_cases hy : y' = 0
      · subst hy; exact le_rfl
      · exact (hstrict2 y' hy).le
  have hlt_global :
      totalLoss α β MeasureTheory.volume Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (1, 1) <
        totalLoss α β MeasureTheory.volume Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (0, 0) := by
    rw [htot_eq]
    norm_num
  refine ⟨α, β, Ω, uPhy, uSyn, obsX, obsU, regPhy, regSyn, 0, 0, 1, 1, by norm_num, by norm_num,
    fun p ↦ by dsimp [regPhy]; positivity, fun q ↦ by dsimp [regSyn]; positivity,
    hdiff, hnash, hstrict1, hstrict2, hlt_global, fun hmin ↦ ?_⟩
  exact not_lt_of_ge (hmin (Set.mem_univ (1, 1))) hlt_global

end NonconvexCounterexample

section ExtremeWeightsAndDecoupling

variable {X Y P S ι : Type*} [Fintype ι] [MeasurableSpace X] [SeminormedAddCommGroup Y]

/-- When `β = 0`, the physical model trains exclusively through the interaction loss `intLoss`
without direct access to observational data. -/
theorem playerOneLoss_zero_beta (μ : MeasureTheory.Measure X) (Ω : Set X)
    (uPhy : P → X → Y) (uSyn : S → X → Y) (obsX : ι → X) (obsU : ι → Y)
    (ℓ : Y → Y → ℝ) (regPhy : P → ℝ) (Λ : P) (Θ : S) :
    playerOneLoss 0 μ Ω uPhy uSyn obsX obsU ℓ regPhy Λ Θ = intLoss μ Ω uPhy uSyn Θ Λ := by
  rw [playerOneLoss_def, zero_mul, zero_add]

/-- When `α = 0`, the synthetic model trains exclusively through the interaction loss `intLoss`
without direct access to observational data. -/
theorem playerTwoLoss_zero_alpha (μ : MeasureTheory.Measure X) (Ω : Set X)
    (uPhy : P → X → Y) (uSyn : S → X → Y) (obsX : ι → X) (obsU : ι → Y)
    (ℓ : Y → Y → ℝ) (regSyn : S → ℝ) (Λ : P) (Θ : S) :
    playerTwoLoss 0 μ Ω uPhy uSyn obsX obsU ℓ regSyn Λ Θ = intLoss μ Ω uPhy uSyn Θ Λ := by
  rw [playerTwoLoss_def, zero_mul, zero_add]

/-- Setting the interaction weight `γ = 0` decouples `weightedTotalLoss` into the weighted sum of
the independent physical and synthetic losses. -/
theorem weightedTotalLoss_zero_int (α β : ℝ) (μ : MeasureTheory.Measure X) (Ω : Set X)
    (uPhy : P → X → Y) (uSyn : S → X → Y) (obsX : ι → X) (obsU : ι → Y)
    (ℓ : Y → Y → ℝ) (regPhy : P → ℝ) (regSyn : S → ℝ) (p : P × S) :
    weightedTotalLoss α β 0 μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn p =
      α * synLoss uSyn obsX obsU ℓ regSyn p.2 +
        β * phyLoss uPhy obsX obsU ℓ regPhy p.1 := by
  rw [weightedTotalLoss_def, zero_mul, add_zero]

/-- Decoupled diagnostic regime (`γ = 0`): for strictly positive weights `α, β > 0`,
`(ΛStar, ΘStar)` globally minimizes `weightedTotalLoss α β 0` if and only if `ΛStar` independently
minimizes `phyLoss` and `ΘStar` independently minimizes `synLoss`. -/
theorem isMinOn_weightedTotalLoss_zero_int_iff {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (μ : MeasureTheory.Measure X) (Ω : Set X) (uPhy : P → X → Y) (uSyn : S → X → Y)
    (obsX : ι → X) (obsU : ι → Y) (ℓ : Y → Y → ℝ) (regPhy : P → ℝ) (regSyn : S → ℝ)
    (ΛStar : P) (ΘStar : S) :
    IsMinOn (weightedTotalLoss α β 0 μ Ω uPhy uSyn obsX obsU ℓ regPhy regSyn)
        Set.univ (ΛStar, ΘStar) ↔
      IsMinOn (phyLoss uPhy obsX obsU ℓ regPhy) Set.univ ΛStar ∧
        IsMinOn (synLoss uSyn obsX obsU ℓ regSyn) Set.univ ΘStar := by
  simp only [isMinOn_iff, Set.mem_univ, forall_const, weightedTotalLoss_zero_int]
  constructor
  · intro h
    refine ⟨fun Λ ↦ ?_, fun Θ ↦ ?_⟩
    · have h1 := h (Λ, ΘStar)
      have hle : β * phyLoss uPhy obsX obsU ℓ regPhy ΛStar ≤
          β * phyLoss uPhy obsX obsU ℓ regPhy Λ := by linarith
      exact le_of_mul_le_mul_left hle hβ
    · have h1 := h (ΛStar, Θ)
      have hle : α * synLoss uSyn obsX obsU ℓ regSyn ΘStar ≤
          α * synLoss uSyn obsX obsU ℓ regSyn Θ := by linarith
      exact le_of_mul_le_mul_left hle hα
  · rintro ⟨h1, h2⟩ ⟨Λ, Θ⟩
    exact add_le_add (mul_le_mul_of_nonneg_left (h2 Θ) hα.le)
      (mul_le_mul_of_nonneg_left (h1 Λ) hβ.le)

end ExtremeWeightsAndDecoupling

end GameTheory

/-! ### Time-Dependent Space-Time Extension and Euclidean Witness -/

section SpaceTime

variable {X Y P S : Type*} [MeasurableSpace X] [SeminormedAddCommGroup Y]

/-- Space-time HYCO interaction loss on `Ω ×ˢ Set.Icc (0 : ℝ) T` with respect to the product
measure `μ.prod MeasureTheory.volume`. -/
noncomputable def timeIntLoss (μ : MeasureTheory.Measure X) (Ω : Set X) (T : ℝ)
    (uPhy : P → X × ℝ → Y) (uSyn : S → X × ℝ → Y) (Θ : S) (Λ : P) : ℝ :=
  intLoss (μ.prod MeasureTheory.volume) (Ω ×ˢ Set.Icc (0 : ℝ) T) uPhy uSyn Θ Λ

/-- Definitional expansion of `Papers.arxiv_2602_23859.timeIntLoss`. -/
lemma timeIntLoss_def (μ : MeasureTheory.Measure X) (Ω : Set X) (T : ℝ)
    (uPhy : P → X × ℝ → Y) (uSyn : S → X × ℝ → Y) (Θ : S) (Λ : P) :
    timeIntLoss μ Ω T uPhy uSyn Θ Λ =
      intLoss (μ.prod MeasureTheory.volume) (Ω ×ˢ Set.Icc (0 : ℝ) T) uPhy uSyn Θ Λ := by
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2602_23859.timeIntLoss`. -/
@[simp, grind =]
lemma timeIntLoss_apply (μ : MeasureTheory.Measure X) (Ω : Set X) (T : ℝ)
    (uPhy : P → X × ℝ → Y) (uSyn : S → X × ℝ → Y) (Θ : S) (Λ : P) :
    timeIntLoss μ Ω T uPhy uSyn Θ Λ =
      ∫ z in Ω ×ˢ Set.Icc (0 : ℝ) T, ‖uSyn Θ z - uPhy Λ z‖ ^ 2 ∂(μ.prod MeasureTheory.volume) := by
  rfl

/-- `timeIntLoss` is always nonnegative. -/
theorem timeIntLoss_nonneg (μ : MeasureTheory.Measure X) (Ω : Set X) (T : ℝ)
    (uPhy : P → X × ℝ → Y) (uSyn : S → X × ℝ → Y) (Θ : S) (Λ : P) :
    0 ≤ timeIntLoss μ Ω T uPhy uSyn Θ Λ :=
  intLoss_nonneg (μ.prod MeasureTheory.volume) (Ω ×ˢ Set.Icc (0 : ℝ) T) uPhy uSyn Θ Λ

/-- Degeneration of `timeIntLoss` when `T ≤ 0`: for `T < 0` the time interval is empty, and for
`T = 0` the singleton `{0}` has Lebesgue measure zero. -/
theorem timeIntLoss_eq_zero_of_nonpos (μ : MeasureTheory.Measure X) [MeasureTheory.SFinite μ]
    (Ω : Set X) {T : ℝ} (hT : T ≤ 0) (uPhy : P → X × ℝ → Y) (uSyn : S → X × ℝ → Y)
    (Θ : S) (Λ : P) :
    timeIntLoss μ Ω T uPhy uSyn Θ Λ = 0 := by
  rcases lt_or_eq_of_le hT with hlt | rfl
  · rw [timeIntLoss_apply, Set.Icc_eq_empty_of_lt hlt, Set.prod_empty,
      MeasureTheory.setIntegral_empty]
  · rw [timeIntLoss_apply, Set.Icc_self]
    simp only [← MeasureTheory.Measure.prod_restrict]
    have hzero : MeasureTheory.volume ({0} : Set ℝ) = 0 := MeasureTheory.measure_singleton 0
    have hnull : MeasureTheory.volume.restrict ({0} : Set ℝ) = 0 :=
      MeasureTheory.Measure.restrict_eq_zero.mpr hzero
    rw [hnull, MeasureTheory.Measure.prod_zero, MeasureTheory.integral_zero_measure]

/-- Exact Fubini factorization of `timeIntLoss` as the time integral over `[0, T]` of the spatial
interaction loss `intLoss` at each time slice `t`. -/
theorem timeIntLoss_eq_integral_time (μ : MeasureTheory.Measure X) [MeasureTheory.SFinite μ]
    (Ω : Set X) (T : ℝ) (uPhy : P → X × ℝ → Y) (uSyn : S → X × ℝ → Y) (Θ : S) (Λ : P)
    (hint : MeasureTheory.IntegrableOn (fun z : X × ℝ ↦ ‖uSyn Θ z - uPhy Λ z‖ ^ 2)
      (Ω ×ˢ Set.Icc (0 : ℝ) T) (μ.prod MeasureTheory.volume)) :
    timeIntLoss μ Ω T uPhy uSyn Θ Λ =
      ∫ t in Set.Icc (0 : ℝ) T,
        intLoss μ Ω (fun p x ↦ uPhy p (x, t)) (fun s x ↦ uSyn s (x, t)) Θ Λ
          ∂MeasureTheory.volume := by
  rw [timeIntLoss_apply]
  simp only [← MeasureTheory.Measure.prod_restrict, MeasureTheory.IntegrableOn] at hint ⊢
  simpa only [intLoss_apply] using
    MeasureTheory.integral_prod_symm (fun z : X × ℝ ↦ ‖uSyn Θ z - uPhy Λ z‖ ^ 2) hint

/-- Spatial-outer Fubini factorization of `timeIntLoss`. -/
theorem timeIntLoss_eq_integral_space (μ : MeasureTheory.Measure X) [MeasureTheory.SFinite μ]
    (Ω : Set X) (T : ℝ) (uPhy : P → X × ℝ → Y) (uSyn : S → X × ℝ → Y) (Θ : S) (Λ : P)
    (hint : MeasureTheory.IntegrableOn (fun z : X × ℝ ↦ ‖uSyn Θ z - uPhy Λ z‖ ^ 2)
      (Ω ×ˢ Set.Icc (0 : ℝ) T) (μ.prod MeasureTheory.volume)) :
    timeIntLoss μ Ω T uPhy uSyn Θ Λ =
      ∫ x in Ω, ∫ t in Set.Icc (0 : ℝ) T, ‖uSyn Θ (x, t) - uPhy Λ (x, t)‖ ^ 2
        ∂MeasureTheory.volume ∂μ := by
  rw [timeIntLoss_apply]
  exact MeasureTheory.setIntegral_prod _ hint

/-- Pointwise equality characterization of zero space-time interaction loss on `Ω ×ˢ Set.Icc 0 T`
when `Ω` is open, `0 < T`, `μ` is open-positive, and both models are continuous on `Ω ×ˢ Icc 0 T`.
-/
theorem timeIntLoss_eq_zero_iff_eqOn_of_continuousOn [TopologicalSpace X]
    {Y' : Type*} [NormedAddCommGroup Y'] {μ : MeasureTheory.Measure X} [μ.IsOpenPosMeasure]
    {Ω : Set X} (hΩ : IsOpen Ω) {T : ℝ} (hT : 0 < T)
    {uPhy : P → X × ℝ → Y'} {uSyn : S → X × ℝ → Y'} {Θ : S} {Λ : P}
    (hint : MeasureTheory.IntegrableOn (fun z : X × ℝ ↦ ‖uSyn Θ z - uPhy Λ z‖ ^ 2)
      (Ω ×ˢ Set.Icc (0 : ℝ) T) (μ.prod MeasureTheory.volume))
    (hPhy : ContinuousOn (uPhy Λ) (Ω ×ˢ Set.Icc (0 : ℝ) T))
    (hSyn : ContinuousOn (uSyn Θ) (Ω ×ˢ Set.Icc (0 : ℝ) T)) :
    timeIntLoss μ Ω T uPhy uSyn Θ Λ = 0 ↔
      Set.EqOn (uSyn Θ) (uPhy Λ) (Ω ×ˢ Set.Icc (0 : ℝ) T) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hae :
        uSyn Θ =ᵐ[(μ.prod MeasureTheory.volume).restrict (Ω ×ˢ Set.Icc (0 : ℝ) T)]
          uPhy Λ :=
      (intLoss_eq_zero_iff_ae hint).mp h
    have hcl : Ω ×ˢ Set.Icc (0 : ℝ) T ⊆ closure (interior (Ω ×ˢ Set.Icc (0 : ℝ) T)) := by
      rw [interior_prod_eq, hΩ.interior_eq, interior_Icc, closure_prod_eq]
      refine Set.prod_mono subset_closure ?_
      rw [closure_Ioo hT.ne]
    exact MeasureTheory.Measure.eqOn_of_ae_eq hae hSyn hPhy hcl
  · rw [timeIntLoss_apply]
    exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ by simp [h hz]

end SpaceTime

section Witness

/-- Concrete non-degenerate intended-domain joint witness on `EuclideanSpace ℝ (Fin 1)` with
open spatial domain `Ω = {x | x 0 ∈ Set.Ioo (0 : ℝ) 1}`, affine physical and synthetic models,
and MSE loss on two interior sensors: satisfies continuity, `IntegrableOn` across all parameters,
zero joint objective, Nash equilibrium, and unique global minimality. -/
theorem hyco_euclideanOne_affine_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Ioo (0 : ℝ) 1}
    let uPhy : (ℝ × ℝ) → EuclideanSpace ℝ (Fin 1) → ℝ := fun Λ x ↦ Λ.1 * x 0 + Λ.2
    let uSyn : (ℝ × ℝ) → EuclideanSpace ℝ (Fin 1) → ℝ := fun Θ x ↦ Θ.1 * x 0 + Θ.2
    let obsX : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      ![WithLp.toLp 2 ![1 / 4], WithLp.toLp 2 ![3 / 4]]
    let obsU : Fin 2 → ℝ := ![3 / 2, 5 / 2]
    let ℓ : ℝ → ℝ → ℝ := fun y₁ y₂ ↦ ‖y₁ - y₂‖ ^ 2
    let regPhy : ℝ × ℝ → ℝ := fun _ ↦ 0
    let regSyn : ℝ × ℝ → ℝ := fun _ ↦ 0
    let pStar : (ℝ × ℝ) × (ℝ × ℝ) := ((2, 1), (2, 1))
    IsOpen Ω ∧
    (obsX 0 ∈ Ω ∧ obsX 1 ∈ Ω ∧ obsX 0 ≠ obsX 1) ∧
    (∀ Λ Θ, Continuous (uPhy Λ) ∧ Continuous (uSyn Θ)) ∧
    (∀ Λ Θ, MeasureTheory.IntegrableOn
      (fun x ↦ ‖uSyn Θ x - uPhy Λ x‖ ^ 2) Ω MeasureTheory.volume) ∧
    totalLoss 1 1 MeasureTheory.volume Ω uPhy uSyn obsX obsU ℓ regPhy regSyn pStar = 0 ∧
    GameTheory.IsCostNashEquilibriumOn (fun _ ↦ Set.univ)
      (hycoPlayerCost 1 1 MeasureTheory.volume Ω uPhy uSyn obsX obsU ℓ regPhy regSyn)
      ((hycoEquivProd (ℝ × ℝ) (ℝ × ℝ)).symm pStar) ∧
    IsMinOn (totalLoss 1 1 MeasureTheory.volume Ω uPhy uSyn obsX obsU ℓ regPhy regSyn)
      Set.univ pStar ∧
    (∀ p, IsMinOn (totalLoss 1 1 MeasureTheory.volume Ω uPhy uSyn obsX obsU ℓ regPhy regSyn)
      Set.univ p → p = pStar) := by
  intro Ω uPhy uSyn obsX obsU ℓ regPhy regSyn pStar
  have hΩ_open : IsOpen Ω :=
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
  have hobs0 : obsX 0 ∈ Ω := by
    change (WithLp.toLp 2 (![1 / 4] : Fin 1 → ℝ)) 0 ∈ Set.Ioo (0 : ℝ) 1
    norm_num
  have hobs1 : obsX 1 ∈ Ω := by
    change (WithLp.toLp 2 (![3 / 4] : Fin 1 → ℝ)) 0 ∈ Set.Ioo (0 : ℝ) 1
    norm_num
  have hobs_ne : obsX 0 ≠ obsX 1 := by
    intro h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) h
    norm_num [obsX] at h0
  have hcont : ∀ Λ Θ, Continuous (uPhy Λ) ∧ Continuous (uSyn Θ) := by
    intro Λ Θ
    have hcoord : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
      PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
    exact ⟨(continuous_const.mul hcoord).add continuous_const,
      (continuous_const.mul hcoord).add continuous_const⟩
  have hint : ∀ Λ Θ, MeasureTheory.IntegrableOn
      (fun x ↦ ‖uSyn Θ x - uPhy Λ x‖ ^ 2) Ω MeasureTheory.volume := by
    intro Λ Θ
    let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
      (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
    have he_mp : MeasureTheory.MeasurePreserving e
        MeasureTheory.volume MeasureTheory.volume :=
      (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))
    have hpre : e ⁻¹' Set.Ioo (0 : ℝ) 1 = Ω := rfl
    have hfun : (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖uSyn Θ x - uPhy Λ x‖ ^ 2) =
        (fun t : ℝ ↦ ((Θ.1 - Λ.1) * t + (Θ.2 - Λ.2)) ^ 2) ∘ e := by
      ext x
      simp only [Function.comp_apply, Real.norm_eq_abs, sq_abs, uSyn, uPhy]
      have hx : e x = x 0 := rfl
      rw [hx]
      ring_nf
    have hIoo : MeasureTheory.IntegrableOn
        (fun t : ℝ ↦ ((Θ.1 - Λ.1) * t + (Θ.2 - Λ.2)) ^ 2)
        (Set.Ioo (0 : ℝ) 1) MeasureTheory.volume :=
      (by fun_prop : Continuous fun t : ℝ ↦
        ((Θ.1 - Λ.1) * t + (Θ.2 - Λ.2)) ^ 2).continuousOn.integrableOn_Icc.mono_set
          Set.Ioo_subset_Icc_self
    rw [hfun, ← hpre]
    exact (he_mp.integrableOn_comp_preimage e.measurableEmbedding).mpr hIoo
  have hℓ_nonneg : ∀ y₁ y₂ : ℝ, 0 ≤ ℓ y₁ y₂ := fun _ _ ↦ sq_nonneg _
  have hℓ_zero : ∀ y₁ y₂ : ℝ, ℓ y₁ y₂ = 0 ↔ y₁ = y₂ := fun y₁ y₂ ↦ by
    simp only [ℓ, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]
  have hzero_star :
      totalLoss 1 1 MeasureTheory.volume Ω uPhy uSyn obsX obsU ℓ regPhy regSyn pStar = 0 := by
    rw [totalLoss_eq_zero_iff_eqOn_of_continuousOn zero_lt_one zero_lt_one
      MeasureTheory.volume hΩ_open uPhy uSyn obsX obsU hℓ_nonneg hℓ_zero
      (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) (hint (2, 1) (2, 1))
      (hcont (2, 1) (2, 1)).1.continuousOn (hcont (2, 1) (2, 1)).2.continuousOn]
    refine ⟨fun i ↦ ?_, rfl, fun i ↦ ?_, rfl, fun x _ ↦ rfl⟩
    · fin_cases i <;> norm_num [uPhy, obsX, obsU]
    · fin_cases i <;> norm_num [uSyn, obsX, obsU]
  have hmin_star :
      IsMinOn (totalLoss 1 1 MeasureTheory.volume Ω uPhy uSyn obsX obsU ℓ regPhy regSyn)
        Set.univ pStar := by
    intro p _
    rw [hzero_star]
    exact totalLoss_nonneg zero_le_one zero_le_one MeasureTheory.volume Ω uPhy uSyn obsX obsU
      hℓ_nonneg (le_refl (0 : ℝ)) (le_refl (0 : ℝ))
  have huniq : ∀ p,
      IsMinOn (totalLoss 1 1 MeasureTheory.volume Ω uPhy uSyn obsX obsU ℓ regPhy regSyn)
        Set.univ p → p = pStar := by
    rintro ⟨Λ, Θ⟩ hp
    have hle : totalLoss 1 1 MeasureTheory.volume Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (Λ, Θ) ≤
        0 := hzero_star ▸ hp (Set.mem_univ pStar)
    have hge : 0 ≤
        totalLoss 1 1 MeasureTheory.volume Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (Λ, Θ) :=
      totalLoss_nonneg zero_le_one zero_le_one MeasureTheory.volume Ω uPhy uSyn obsX obsU
        hℓ_nonneg (le_refl (0 : ℝ)) (le_refl (0 : ℝ))
    have h0 : totalLoss 1 1 MeasureTheory.volume Ω uPhy uSyn obsX obsU ℓ regPhy regSyn (Λ, Θ) =
        0 := le_antisymm hle hge
    rw [totalLoss_eq_zero_iff zero_lt_one zero_lt_one MeasureTheory.volume Ω uPhy uSyn obsX obsU
      hℓ_nonneg hℓ_zero (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) (hint Λ Θ)] at h0
    rcases h0 with ⟨hphy, -, hsyn, -, -⟩
    have hp0 := hphy 0
    have hp1 := hphy 1
    have hs0 := hsyn 0
    have hs1 := hsyn 1
    norm_num [uPhy, uSyn, obsX, obsU] at hp0 hp1 hs0 hs1
    ext <;> linarith
  exact ⟨hΩ_open, ⟨hobs0, hobs1, hobs_ne⟩, hcont, hint, hzero_star,
    isCostNashEquilibrium_hyco_of_isMinOn hmin_star, hmin_star, huniq⟩

end Witness

end Papers.arxiv_2602_23859
