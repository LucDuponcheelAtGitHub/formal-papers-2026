module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junda Ying, Zhiwei Zeng, Peijie Zhou, Lei
   Zhang, "Dynamic Generalized Gromov-Wasserstein Optimal Transport", arXiv:2609.20008 (v2),
   https://arxiv.org/abs/2609.20008. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Data.Matrix.Scaling.Basic
public import TauCeti.Data.Matrix.Scaling.Support
public import TauCeti.Data.Matrix.Sinkhorn.Basic

import Mathlib.Tactic
import Mathlib.Topology.Sequences

/-!
# Discrete Static QOT Solver and Sparse KNN Feasibility Repair

This module formalizes Appendix B.8 (B.8.1–B.8.3, Eqs. (83)–(94)) of Junda Ying, Zhiwei Zeng,
Peijie Zhou, and Lei Zhang, *Dynamic Generalized Gromov-Wasserstein Optimal Transport*
(`arXiv:2609.20008v2`), under standard Lean axioms: discrete static QOT, Frank-Wolfe updates,
Monte Carlo gradients, bidirectional sparse KNN with greedy repair, `+∞`-masked OT equivalence,
and bridges to `TauCeti` Sinkhorn and matrix scaling.

## Main declarations

- **Static QOT, Frank-Wolfe & MC gradients**: `IsEmpiricalCoupling`, `uniformEmpiricalCoupling`,
  `discreteQOTObjective`, `discreteQOTGrad`, `discreteQOTObjective_add`,
  `hasFDerivAt_discreteQOTObjective`, `frankWolfeStep`, `isEmpiricalCoupling_frankWolfeStep`,
  `mcGradEstimator`, `sum_prod_mul_mcGradEstimator_eq_discreteQOTGrad`.
- **Sparse KNN & greedy repair**: `bidirectionalKNNEdges`, `card_bidirectionalKNNEdges_le`,
  `IsSparseDiscreteCoupling`, `IsSparseEmpiricalCoupling`, `infeasibleKNNEdges`,
  `not_exists_isSparseEmpiricalCoupling_infeasibleKNNEdges`, `greedyRepairEdges`,
  `greedyAugmentedEdges`, `greedyRepairedCoupling`, `card_greedyAugmentedEdges_le`,
  `isSparseEmpiricalCoupling_greedyRepairedCoupling`.
- **Masked OT & `TauCeti` Sinkhorn bridges**: `maskedOTCost`, `sparseOTObjective`,
  `maskedOTObjective`, `iInf_maskedOTObjective_eq_iInf_sparse`,
  `isMinOn_maskedOTObjective_iff_isSparseEmpiricalCoupling`,
  `isMinOn_maskedOTObjective_ofReal_sub_iff_sparseOTObjective`, `maskedGibbsKernel`,
  `diagonalScaledCoupling`, `sinkhornPlan_maskedGibbsKernel_of_notMem`,
  `sum_sinkhornPlan_maskedGibbsKernel`, `entropicOTObjective`,
  `exists_entropicOT_minOn_sparseEmpiricalCoupling`,
  `exists_pos_sinkhorn_scaling_maskedGibbsKernel_iff`,
  `exists_isEmpiricalCoupling_mem_closure_diagonalScaling_iff`.

## Source correspondence (`preprint_version.tex`)

- Appendix B.8 (`\label{app:static QOT solver}`, Eq. `\ref{eq:discrete static QOT}`, Eqs.
  (83)–(85), lines 1206–1224): `IsEmpiricalCoupling`, `uniformEmpiricalCoupling`,
  `discreteQOTObjective`, `discreteQOTGrad`.
- Appendix B.8.1–B.8.2 (`\label{eq:Frank-Wolfe}`, Eq. `\ref{eq:Frank-Wolfe QOT}`, Eqs. (86)–(89),
  lines 1225–1259): `discreteQOTObjective_add`, `hasFDerivAt_discreteQOTObjective`,
  `frankWolfeStep`, `isEmpiricalCoupling_frankWolfeStep`, `mcGradEstimator`,
  `sum_prod_mul_mcGradEstimator_eq_discreteQOTGrad`.
- Appendix B.8.3 (Eq. `\ref{eq:sparse gamma 0}`, Eq. `\ref{eq:sparse gamma}`, Eqs. (90)–(94),
  lines 1260–1329): `bidirectionalKNNEdges`, `IsSparseEmpiricalCoupling`,
  `not_exists_isSparseEmpiricalCoupling_infeasibleKNNEdges`, `greedyAugmentedEdges`,
  `greedyRepairedCoupling`, `maskedOTObjective`, `iInf_maskedOTObjective_eq_iInf_sparse`,
  `isMinOn_maskedOTObjective_ofReal_sub_iff_sparseOTObjective`, `maskedGibbsKernel`,
  `diagonalScaledCoupling`, `exists_entropicOT_minOn_sparseEmpiricalCoupling`,
  `exists_isEmpiricalCoupling_mem_closure_diagonalScaling_iff`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2609_20008

/-! ### 1. Discrete static QOT, Frank-Wolfe, and MC gradient estimation (App. B.8–B.8.2) -/

section StaticQOTAndFrankWolfe

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A real matrix `Γ : ι → κ → ℝ` is an **empirical coupling** if its entries are nonnegative,
each row sums to `1 / (Fintype.card ι : ℝ)`, and each column sums to `1 / (Fintype.card κ : ℝ)`. -/
def IsEmpiricalCoupling (Γ : ι → κ → ℝ) : Prop :=
  (∀ i j, 0 ≤ Γ i j) ∧ (∀ i, ∑ j, Γ i j = 1 / (Fintype.card ι : ℝ)) ∧
    (∀ j, ∑ i, Γ i j = 1 / (Fintype.card κ : ℝ))

/-- Definitional equation for `IsEmpiricalCoupling`. -/
theorem isEmpiricalCoupling_def (Γ : ι → κ → ℝ) :
    IsEmpiricalCoupling Γ = ((∀ i j, 0 ≤ Γ i j) ∧ (∀ i, ∑ j, Γ i j = 1 / (Fintype.card ι : ℝ)) ∧
      (∀ j, ∑ i, Γ i j = 1 / (Fintype.card κ : ℝ))) := rfl

/-- Characterization of `IsEmpiricalCoupling`. -/
@[simp, grind =]
theorem isEmpiricalCoupling_iff (Γ : ι → κ → ℝ) :
    IsEmpiricalCoupling Γ ↔ (∀ i j, 0 ≤ Γ i j) ∧ (∀ i, ∑ j, Γ i j = 1 / (Fintype.card ι : ℝ)) ∧
      (∀ j, ∑ i, Γ i j = 1 / (Fintype.card κ : ℝ)) := Iff.rfl

/-- Equivalence between `IsEmpiricalCoupling` and `MeasureTheory.IsDiscreteCoupling` with uniform
marginals. -/
theorem isEmpiricalCoupling_iff_isDiscreteCoupling (Γ : ι → κ → ℝ) :
    IsEmpiricalCoupling Γ ↔ MeasureTheory.IsDiscreteCoupling
      (fun _ : ι ↦ 1 / (Fintype.card ι : ℝ)) (fun _ : κ ↦ 1 / (Fintype.card κ : ℝ)) Γ := Iff.rfl

/-- Entrywise nonnegativity of an empirical coupling. -/
theorem IsEmpiricalCoupling.nonneg {Γ : ι → κ → ℝ} (hΓ : IsEmpiricalCoupling Γ) (i : ι) (j : κ) :
    0 ≤ Γ i j := hΓ.1 i j

/-- Row-sum identity for an empirical coupling. -/
theorem IsEmpiricalCoupling.sum_snd {Γ : ι → κ → ℝ} (hΓ : IsEmpiricalCoupling Γ) (i : ι) :
    ∑ j, Γ i j = 1 / (Fintype.card ι : ℝ) := hΓ.2.1 i

/-- Column-sum identity for an empirical coupling. -/
theorem IsEmpiricalCoupling.sum_fst {Γ : ι → κ → ℝ} (hΓ : IsEmpiricalCoupling Γ) (j : κ) :
    ∑ i, Γ i j = 1 / (Fintype.card κ : ℝ) := hΓ.2.2 j

/-- Views an `IsEmpiricalCoupling` as a `MeasureTheory.IsDiscreteCoupling`. -/
theorem IsEmpiricalCoupling.isDiscreteCoupling {Γ : ι → κ → ℝ} (hΓ : IsEmpiricalCoupling Γ) :
    MeasureTheory.IsDiscreteCoupling (fun _ : ι ↦ 1 / (Fintype.card ι : ℝ))
      (fun _ : κ ↦ 1 / (Fintype.card κ : ℝ)) Γ := hΓ

/-- Total mass of an empirical coupling over `ι` and `κ` equals `1` when `ι` is nonempty. -/
theorem IsEmpiricalCoupling.sum_sum_eq_one [Nonempty ι] {Γ : ι → κ → ℝ}
    (hΓ : IsEmpiricalCoupling Γ) : ∑ i, ∑ j, Γ i j = 1 := by
  have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp [hΓ.sum_snd, Finset.sum_const, nsmul_eq_mul, hne]

/-- Total mass of an empirical coupling over `ι × κ` equals `1` when `ι` is nonempty. -/
theorem IsEmpiricalCoupling.sum_prod_eq_one [Nonempty ι] {Γ : ι → κ → ℝ}
    (hΓ : IsEmpiricalCoupling Γ) : ∑ p : ι × κ, Γ p.1 p.2 = 1 := by
  rw [Fintype.sum_prod_type]; exact hΓ.sum_sum_eq_one

/-- The uniform product empirical coupling `1 / (card ι * card κ)`. -/
def uniformEmpiricalCoupling (_ : ι) (_ : κ) : ℝ :=
  1 / ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ))

/-- Definitional equation for `uniformEmpiricalCoupling`. -/
theorem uniformEmpiricalCoupling_def : (uniformEmpiricalCoupling : ι → κ → ℝ) =
    fun _ _ ↦ 1 / ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)) := rfl

/-- Pointwise evaluation of `uniformEmpiricalCoupling`. -/
@[simp, grind =]
theorem uniformEmpiricalCoupling_apply (i : ι) (j : κ) :
    uniformEmpiricalCoupling i j = 1 / ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)) := rfl

/-- On nonempty finite index types, `uniformEmpiricalCoupling` is a valid empirical coupling. -/
theorem isEmpiricalCoupling_uniformEmpiricalCoupling [Nonempty ι] [Nonempty κ] :
    IsEmpiricalCoupling (uniformEmpiricalCoupling : ι → κ → ℝ) := by
  have hι : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hκ : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨fun _ _ ↦ by rw [uniformEmpiricalCoupling_apply]; positivity, fun _ ↦ ?_, fun _ ↦ ?_⟩ <;>
    · simp only [uniformEmpiricalCoupling_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp

/-- The discrete static QOT quadratic objective
`Q(Γ) = ∑ p : ι × κ, ∑ q : ι × κ, A p q * Γ p.1 p.2 * Γ q.1 q.2`. -/
def discreteQOTObjective (A : (ι × κ) → (ι × κ) → ℝ) (Γ : ι → κ → ℝ) : ℝ :=
  ∑ p : ι × κ, ∑ q : ι × κ, A p q * Γ p.1 p.2 * Γ q.1 q.2

/-- Definitional equation for `discreteQOTObjective`. -/
theorem discreteQOTObjective_def (A : (ι × κ) → (ι × κ) → ℝ) (Γ : ι → κ → ℝ) :
    discreteQOTObjective A Γ = ∑ p : ι × κ, ∑ q : ι × κ, A p q * Γ p.1 p.2 * Γ q.1 q.2 := rfl

/-- The symmetric discrete static QOT gradient `G_{ij}(Γ) = 2 * ∑ q, A (i, j) q * Γ q.1 q.2`. -/
def discreteQOTGrad (A : (ι × κ) → (ι × κ) → ℝ) (Γ : ι → κ → ℝ) (i : ι) (j : κ) : ℝ :=
  2 * ∑ q : ι × κ, A (i, j) q * Γ q.1 q.2

/-- Definitional equation for `discreteQOTGrad`. -/
theorem discreteQOTGrad_def (A : (ι × κ) → (ι × κ) → ℝ) (Γ : ι → κ → ℝ) :
    discreteQOTGrad A Γ = fun i j ↦ 2 * ∑ q : ι × κ, A (i, j) q * Γ q.1 q.2 := rfl

/-- Pointwise evaluation of `discreteQOTGrad`. -/
@[simp, grind =]
theorem discreteQOTGrad_apply (A : (ι × κ) → (ι × κ) → ℝ) (Γ : ι → κ → ℝ) (i : ι) (j : κ) :
    discreteQOTGrad A Γ i j = 2 * ∑ q : ι × κ, A (i, j) q * Γ q.1 q.2 := rfl

/-- Inner product of `discreteQOTGrad A Γ` against `H` as a single sum over `ι × κ`. -/
theorem sum_discreteQOTGrad_mul (A : (ι × κ) → (ι × κ) → ℝ) (Γ H : ι → κ → ℝ) :
    (∑ i, ∑ j, discreteQOTGrad A Γ i j * H i j) =
      2 * ∑ p : ι × κ, ∑ q : ι × κ, A p q * Γ q.1 q.2 * H p.1 p.2 := by
  rw [← Fintype.sum_prod_type (fun p : ι × κ ↦ discreteQOTGrad A Γ p.1 p.2 * H p.1 p.2),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [discreteQOTGrad_apply, mul_assoc, Finset.sum_mul]

private lemma sum_prod_symm_swap {A : (ι × κ) → (ι × κ) → ℝ} (hA : ∀ p q, A p q = A q p)
    (Γ H : ι → κ → ℝ) :
    (∑ p : ι × κ, ∑ q : ι × κ, A p q * Γ p.1 p.2 * H q.1 q.2) =
      ∑ p : ι × κ, ∑ q : ι × κ, A p q * Γ q.1 q.2 * H p.1 p.2 := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by rw [hA q p]

/-- **Exact quadratic expansion of the discrete static QOT objective.** Under path-action symmetry
`∀ p q, A p q = A q p`, perturbing `Γ` by `H` expands `discreteQOTObjective A` into
`discreteQOTObjective A Γ + (∑ i, ∑ j, discreteQOTGrad A Γ i j * H i j) +
discreteQOTObjective A H`. -/
theorem discreteQOTObjective_add {A : (ι × κ) → (ι × κ) → ℝ} (hA : ∀ p q, A p q = A q p)
    (Γ H : ι → κ → ℝ) :
    discreteQOTObjective A (fun i j ↦ Γ i j + H i j) =
      discreteQOTObjective A Γ + (∑ i, ∑ j, discreteQOTGrad A Γ i j * H i j) +
        discreteQOTObjective A H := by
  have hexp : ∀ p q : ι × κ, A p q * (Γ p.1 p.2 + H p.1 p.2) * (Γ q.1 q.2 + H q.1 q.2) =
      A p q * Γ p.1 p.2 * Γ q.1 q.2 + A p q * Γ p.1 p.2 * H q.1 q.2 +
        A p q * H p.1 p.2 * Γ q.1 q.2 + A p q * H p.1 p.2 * H q.1 q.2 := fun _ _ ↦ by ring
  have h2 : (∑ p : ι × κ, ∑ q : ι × κ, A p q * H p.1 p.2 * Γ q.1 q.2) =
      ∑ p : ι × κ, ∑ q : ι × κ, A p q * Γ q.1 q.2 * H p.1 p.2 :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [discreteQOTObjective_def, hexp, Finset.sum_add_distrib]
  rw [sum_prod_symm_swap hA Γ H, h2, sum_discreteQOTGrad_mul]; ring

/-- Continuous linear map representing the Fréchet derivative of `discreteQOTObjective A` at `Γ`
under symmetry of `A`. -/
def discreteQOTFDerivCLM (A : (ι × κ) → (ι × κ) → ℝ) (Γ : ι → κ → ℝ) : (ι → κ → ℝ) →L[ℝ] ℝ :=
  ∑ i : ι, ∑ j : κ, discreteQOTGrad A Γ i j •
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ κ → ℝ) i))

/-- Evaluation of `discreteQOTFDerivCLM A Γ` on a direction `H`. -/
@[simp, grind =]
theorem discreteQOTFDerivCLM_apply (A : (ι × κ) → (ι × κ) → ℝ) (Γ H : ι → κ → ℝ) :
    discreteQOTFDerivCLM A Γ H = ∑ i, ∑ j, discreteQOTGrad A Γ i j * H i j := by
  simp [discreteQOTFDerivCLM, smul_eq_mul]

/-- **Fréchet derivative of the discrete static QOT objective.** Under symmetry
`∀ p q, A p q = A q p`, `discreteQOTObjective A` has Fréchet derivative `discreteQOTFDerivCLM A Γ`
at every `Γ`, whose action on `H` is `∑ i, ∑ j, discreteQOTGrad A Γ i j * H i j`. -/
theorem hasFDerivAt_discreteQOTObjective {A : (ι × κ) → (ι × κ) → ℝ} (hA : ∀ p q, A p q = A q p)
    (Γ : ι → κ → ℝ) : HasFDerivAt (discreteQOTObjective A) (discreteQOTFDerivCLM A Γ) Γ := by
  let evalCLM : ι × κ → (ι → κ → ℝ) →L[ℝ] ℝ := fun p ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) p.2).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ κ → ℝ) p.1)
  have heval : ∀ p : ι × κ, HasFDerivAt (fun M : ι → κ → ℝ ↦ M p.1 p.2) (evalCLM p) Γ :=
    fun p ↦ (evalCLM p).hasFDerivAt
  have hfun : discreteQOTObjective A = ∑ p : ι × κ, ∑ q : ι × κ,
      ((fun M : ι → κ → ℝ ↦ A p q * M p.1 p.2) * fun M : ι → κ → ℝ ↦ M q.1 q.2) := by
    ext M; simp [discreteQOTObjective]
  have hraw : HasFDerivAt (discreteQOTObjective A) (∑ p : ι × κ, ∑ q : ι × κ,
      ((A p q * Γ p.1 p.2) • evalCLM q + Γ q.1 q.2 • (A p q • evalCLM p))) Γ := by
    rw [hfun]
    exact HasFDerivAt.sum fun p _ ↦
      HasFDerivAt.sum fun q _ ↦ ((heval p).const_mul (A p q)).mul (heval q)
  refine hraw.congr_fderiv ?_; ext H
  simp only [sum_apply, add_apply, smul_apply, evalCLM, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, discreteQOTFDerivCLM_apply,
    Finset.sum_add_distrib, sum_discreteQOTGrad_mul]
  have h2 : (∑ p : ι × κ, ∑ q : ι × κ, Γ q.1 q.2 * (A p q * H p.1 p.2)) =
      ∑ p : ι × κ, ∑ q : ι × κ, A p q * Γ q.1 q.2 * H p.1 p.2 :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [sum_prod_symm_swap hA Γ H, h2, two_mul]

omit [Fintype ι] [Fintype κ] in
/-- The Frank-Wolfe update step `Γ^{n+1}_{ij} = Γ^n_{ij} + (2 / (n + 2)) * (Γ'_{ij} - Γ^n_{ij})`. -/
def frankWolfeStep (n : ℕ) (Γ Γ' : ι → κ → ℝ) (i : ι) (j : κ) : ℝ :=
  Γ i j + (2 / ((n : ℝ) + 2)) * (Γ' i j - Γ i j)

omit [Fintype ι] [Fintype κ] in
/-- Definitional equation for `frankWolfeStep`. -/
theorem frankWolfeStep_def (n : ℕ) (Γ Γ' : ι → κ → ℝ) :
    frankWolfeStep n Γ Γ' = fun i j ↦ Γ i j + (2 / ((n : ℝ) + 2)) * (Γ' i j - Γ i j) := rfl

omit [Fintype ι] [Fintype κ] in
/-- Pointwise evaluation of `frankWolfeStep`. -/
@[simp, grind =]
theorem frankWolfeStep_apply (n : ℕ) (Γ Γ' : ι → κ → ℝ) (i : ι) (j : κ) :
    frankWolfeStep n Γ Γ' i j = Γ i j + (2 / ((n : ℝ) + 2)) * (Γ' i j - Γ i j) := rfl

omit [Fintype ι] [Fintype κ] in
/-- Convex-combination rewrite of `frankWolfeStep`. -/
theorem frankWolfeStep_eq_convex_combo (n : ℕ) (Γ Γ' : ι → κ → ℝ) (i : ι) (j : κ) :
    frankWolfeStep n Γ Γ' i j =
      (1 - (2 : ℝ) / ((n : ℝ) + 2)) * Γ i j + ((2 : ℝ) / ((n : ℝ) + 2)) * Γ' i j := by
  rw [frankWolfeStep_apply]; ring

/-- The Frank-Wolfe update preserves `MeasureTheory.IsDiscreteCoupling r s`. -/
theorem isDiscreteCoupling_frankWolfeStep (n : ℕ) {r : ι → ℝ} {s : κ → ℝ}
    {Γ Γ' : ι → κ → ℝ} (hΓ : MeasureTheory.IsDiscreteCoupling r s Γ)
    (hΓ' : MeasureTheory.IsDiscreteCoupling r s Γ') :
    MeasureTheory.IsDiscreteCoupling r s (frankWolfeStep n Γ Γ') :=
  ⟨fun i j ↦ by
    have hle : (2 : ℝ) / ((n : ℝ) + 2) ≤ 1 :=
      (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
    rw [frankWolfeStep_eq_convex_combo]
    exact add_nonneg (mul_nonneg (sub_nonneg.2 hle) (hΓ.nonneg i j))
      (mul_nonneg (by positivity) (hΓ'.nonneg i j)),
   fun i ↦ by simp_rw [frankWolfeStep_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
     Finset.sum_sub_distrib, hΓ.sum_snd i, hΓ'.sum_snd i, sub_self, mul_zero, add_zero],
   fun j ↦ by simp_rw [frankWolfeStep_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
     Finset.sum_sub_distrib, hΓ.sum_fst j, hΓ'.sum_fst j, sub_self, mul_zero, add_zero]⟩

/-- The Frank-Wolfe update preserves `IsEmpiricalCoupling`. -/
theorem isEmpiricalCoupling_frankWolfeStep (n : ℕ) {Γ Γ' : ι → κ → ℝ}
    (hΓ : IsEmpiricalCoupling Γ) (hΓ' : IsEmpiricalCoupling Γ') :
    IsEmpiricalCoupling (frankWolfeStep n Γ Γ') :=
  isDiscreteCoupling_frankWolfeStep n hΓ hΓ'

omit [Fintype ι] [Fintype κ] in
/-- The Frank-Wolfe update preserves sparse support outside any edge set `E`. -/
theorem frankWolfeStep_eq_zero_of_notMem (n : ℕ) {E : Finset (ι × κ)} {Γ Γ' : ι → κ → ℝ}
    (hΓ : ∀ i j, (i, j) ∉ E → Γ i j = 0) (hΓ' : ∀ i j, (i, j) ∉ E → Γ' i j = 0)
    {i : ι} {j : κ} (hij : (i, j) ∉ E) : frankWolfeStep n Γ Γ' i j = 0 := by
  simp [frankWolfeStep_apply, hΓ i j hij, hΓ' i j hij]

omit [Fintype ι] [Fintype κ] in
/-- The Monte Carlo gradient estimator
`G_hat_{ij} = (2 / R) * ∑ h : Fin R, A (i, j) (samples h)` using `R` endpoint-pair samples. -/
def mcGradEstimator (A : (ι × κ) → (ι × κ) → ℝ) (R : ℕ) (samples : Fin R → ι × κ)
    (i : ι) (j : κ) : ℝ := (2 / (R : ℝ)) * ∑ h : Fin R, A (i, j) (samples h)

omit [Fintype ι] [Fintype κ] in
/-- Definitional equation for `mcGradEstimator`. -/
theorem mcGradEstimator_def (A : (ι × κ) → (ι × κ) → ℝ) (R : ℕ) (samples : Fin R → ι × κ) :
    mcGradEstimator A R samples =
      fun i j ↦ (2 / (R : ℝ)) * ∑ h : Fin R, A (i, j) (samples h) := rfl

omit [Fintype ι] [Fintype κ] in
/-- Pointwise evaluation of `mcGradEstimator`. -/
@[simp, grind =]
theorem mcGradEstimator_apply (A : (ι × κ) → (ι × κ) → ℝ) (R : ℕ) (samples : Fin R → ι × κ)
    (i : ι) (j : κ) :
    mcGradEstimator A R samples i j = (2 / (R : ℝ)) * ∑ h : Fin R, A (i, j) (samples h) := rfl

private lemma sum_prod_mul_single_sample (A : (ι × κ) → (ι × κ) → ℝ) (Γ : ι → κ → ℝ)
    (hΓ : ∑ p : ι × κ, Γ p.1 p.2 = 1) {R : ℕ} (h : Fin R) (i : ι) (j : κ) :
    (∑ samples : Fin R → ι × κ,
      (∏ h' : Fin R, Γ (samples h').1 (samples h').2) * A (i, j) (samples h)) =
      ∑ q : ι × κ, A (i, j) q * Γ q.1 q.2 := by
  classical
  let f : Fin R → ι × κ → ℝ := fun h' q ↦ if h' = h then A (i, j) q * Γ q.1 q.2 else Γ q.1 q.2
  have hprod : ∀ s : Fin R → ι × κ,
      (∏ h' : Fin R, Γ (s h').1 (s h').2) * A (i, j) (s h) = ∏ h' : Fin R, f h' (s h') := fun s ↦ by
    have h1 := Finset.mul_prod_erase Finset.univ
      (fun h' : Fin R ↦ Γ (s h').1 (s h').2) (Finset.mem_univ h)
    have h2 := Finset.mul_prod_erase Finset.univ (fun h' : Fin R ↦ f h' (s h')) (Finset.mem_univ h)
    have he : ∏ h' ∈ Finset.univ.erase h, f h' (s h') =
        ∏ h' ∈ Finset.univ.erase h, Γ (s h').1 (s h').2 :=
      Finset.prod_congr rfl fun h' hh' ↦ by simp [f, (Finset.mem_erase.1 hh').1]
    rw [← h2, he, show f h (s h) = A (i, j) (s h) * Γ (s h).1 (s h).2 by simp [f],
      mul_assoc, h1, mul_comm]
  simp_rw [hprod, ← Fintype.prod_sum]
  rw [← Finset.mul_prod_erase Finset.univ (fun h' ↦ ∑ q, f h' q) (Finset.mem_univ h),
    Finset.prod_eq_one fun h' hh' ↦ by simpa [f, (Finset.mem_erase.1 hh').1] using hΓ, mul_one]
  exact Finset.sum_congr rfl fun q _ ↦ by simp [f]

/-- **Unbiasedness of the Monte Carlo QOT gradient estimator.** For `0 < R` and any normalized
coupling `Γ` with `∑ p : ι × κ, Γ p.1 p.2 = 1`, the expectation of `mcGradEstimator A R samples i j`
under the `R`-fold product distribution `∏ h : Fin R, Γ (samples h).1 (samples h).2` equals
`discreteQOTGrad A Γ i j`. -/
theorem sum_prod_mul_mcGradEstimator_eq_discreteQOTGrad (A : (ι × κ) → (ι × κ) → ℝ)
    (Γ : ι → κ → ℝ) (hΓ : ∑ p : ι × κ, Γ p.1 p.2 = 1) {R : ℕ} (hR : 0 < R) (i : ι) (j : κ) :
    (∑ samples : Fin R → ι × κ,
      (∏ h : Fin R, Γ (samples h).1 (samples h).2) * mcGradEstimator A R samples i j) =
      discreteQOTGrad A Γ i j := by
  have hR_ne : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hR.ne'
  have hpull : (∑ samples : Fin R → ι × κ,
      (∏ h : Fin R, Γ (samples h).1 (samples h).2) * mcGradEstimator A R samples i j) =
      (2 / (R : ℝ)) * ∑ h : Fin R, ∑ samples : Fin R → ι × κ,
        (∏ h' : Fin R, Γ (samples h').1 (samples h').2) * A (i, j) (samples h) := by
    simp_rw [mcGradEstimator_apply, mul_left_comm _ (2 / (R : ℝ)) _, ← Finset.mul_sum,
      Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hpull, Finset.sum_congr rfl fun h _ ↦ sum_prod_mul_single_sample A Γ hΓ h i j,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, discreteQOTGrad_apply]
  field_simp

/-- **Unbiasedness of the Monte Carlo QOT gradient estimator for empirical couplings.** -/
theorem IsEmpiricalCoupling.sum_prod_mul_mcGradEstimator_eq_discreteQOTGrad [Nonempty ι]
    (A : (ι × κ) → (ι × κ) → ℝ) {Γ : ι → κ → ℝ} (hΓ : IsEmpiricalCoupling Γ)
    {R : ℕ} (hR : 0 < R) (i : ι) (j : κ) :
    (∑ samples : Fin R → ι × κ,
      (∏ h : Fin R, Γ (samples h).1 (samples h).2) * mcGradEstimator A R samples i j) =
      discreteQOTGrad A Γ i j :=
  Papers.arxiv_2609_20008.sum_prod_mul_mcGradEstimator_eq_discreteQOTGrad
    A Γ hΓ.sum_prod_eq_one hR i j

end StaticQOTAndFrankWolfe

/-! ### 2. Bidirectional sparse KNN, greedy repair, and masked Sinkhorn (App. B.8.3) -/

section SparseCouplingPredicates

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A matrix `Γ : ι → κ → ℝ` is a **sparse discrete coupling** supported on `E : Finset (ι × κ)`
with marginals `r` and `s` if it is a discrete coupling of `r` and `s` and vanishes outside `E`. -/
def IsSparseDiscreteCoupling (r : ι → ℝ) (s : κ → ℝ) (E : Finset (ι × κ)) (Γ : ι → κ → ℝ) :
    Prop := MeasureTheory.IsDiscreteCoupling r s Γ ∧ ∀ i j, (i, j) ∉ E → Γ i j = 0

/-- Definitional equation for `IsSparseDiscreteCoupling`. -/
theorem isSparseDiscreteCoupling_def (r : ι → ℝ) (s : κ → ℝ) (E : Finset (ι × κ))
    (Γ : ι → κ → ℝ) : IsSparseDiscreteCoupling r s E Γ =
      (MeasureTheory.IsDiscreteCoupling r s Γ ∧ ∀ i j, (i, j) ∉ E → Γ i j = 0) := rfl

/-- Characterization of `IsSparseDiscreteCoupling`. -/
@[simp, grind =]
theorem isSparseDiscreteCoupling_iff (r : ι → ℝ) (s : κ → ℝ) (E : Finset (ι × κ))
    (Γ : ι → κ → ℝ) : IsSparseDiscreteCoupling r s E Γ ↔
      MeasureTheory.IsDiscreteCoupling r s Γ ∧ ∀ i j, (i, j) ∉ E → Γ i j = 0 := Iff.rfl

/-- A matrix `Γ : ι → κ → ℝ` is a **sparse empirical coupling** supported on `E : Finset (ι × κ)`
if it is an empirical coupling and vanishes outside `E`. -/
def IsSparseEmpiricalCoupling (E : Finset (ι × κ)) (Γ : ι → κ → ℝ) : Prop :=
  IsEmpiricalCoupling Γ ∧ ∀ i j, (i, j) ∉ E → Γ i j = 0

/-- Definitional equation for `IsSparseEmpiricalCoupling`. -/
theorem isSparseEmpiricalCoupling_def (E : Finset (ι × κ)) (Γ : ι → κ → ℝ) :
    IsSparseEmpiricalCoupling E Γ = (IsEmpiricalCoupling Γ ∧ ∀ i j, (i, j) ∉ E → Γ i j = 0) := rfl

/-- Characterization of `IsSparseEmpiricalCoupling`. -/
@[simp, grind =]
theorem isSparseEmpiricalCoupling_iff (E : Finset (ι × κ)) (Γ : ι → κ → ℝ) :
    IsSparseEmpiricalCoupling E Γ ↔ IsEmpiricalCoupling Γ ∧ ∀ i j, (i, j) ∉ E → Γ i j = 0 :=
  Iff.rfl

/-- Equivalence between `IsSparseEmpiricalCoupling` and `IsSparseDiscreteCoupling` with uniform
marginals. -/
theorem isSparseEmpiricalCoupling_iff_isSparseDiscreteCoupling (E : Finset (ι × κ))
    (Γ : ι → κ → ℝ) : IsSparseEmpiricalCoupling E Γ ↔ IsSparseDiscreteCoupling
      (fun _ : ι ↦ 1 / (Fintype.card ι : ℝ)) (fun _ : κ ↦ 1 / (Fintype.card κ : ℝ)) E Γ := Iff.rfl

end SparseCouplingPredicates

section SparseKNNAndRepair

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The bidirectional KNN edge set `E₀`, formed by the union of outgoing row-KNN edges
`{(i, j) | j ∈ rowKNN i}` and incoming column-KNN edges `{(i, j) | i ∈ colKNN j}`. -/
def bidirectionalKNNEdges (rowKNN : ι → Finset κ) (colKNN : κ → Finset ι) : Finset (ι × κ) :=
  Finset.univ.biUnion (fun i ↦ (rowKNN i).map ⟨fun j ↦ (i, j), fun _ _ h ↦ by cases h; rfl⟩) ∪
    Finset.univ.biUnion (fun j ↦ (colKNN j).map ⟨fun i ↦ (i, j), fun _ _ h ↦ by cases h; rfl⟩)

/-- Definitional equation for `bidirectionalKNNEdges`. -/
theorem bidirectionalKNNEdges_def (rowKNN : ι → Finset κ) (colKNN : κ → Finset ι) :
    bidirectionalKNNEdges rowKNN colKNN =
      Finset.univ.biUnion
          (fun i ↦ (rowKNN i).map ⟨fun j ↦ (i, j), fun _ _ h ↦ by cases h; rfl⟩) ∪
        Finset.univ.biUnion
          (fun j ↦ (colKNN j).map ⟨fun i ↦ (i, j), fun _ _ h ↦ by cases h; rfl⟩) := rfl

/-- Membership characterization for `bidirectionalKNNEdges`. -/
@[simp, grind =]
theorem mem_bidirectionalKNNEdges (rowKNN : ι → Finset κ) (colKNN : κ → Finset ι)
    (i : ι) (j : κ) :
    (i, j) ∈ bidirectionalKNNEdges rowKNN colKNN ↔ j ∈ rowKNN i ∨ i ∈ colKNN j := by
  simp only [bidirectionalKNNEdges, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
    true_and, Finset.mem_map]
  change ((∃ a, ∃ b ∈ rowKNN a, (a, b) = (i, j)) ∨ ∃ b, ∃ a ∈ colKNN b, (a, b) = (i, j)) ↔
    j ∈ rowKNN i ∨ i ∈ colKNN j
  simp

/-- Every row `i` with nonempty `rowKNN i` has at least one incident edge in
`bidirectionalKNNEdges rowKNN colKNN`. -/
theorem exists_mem_bidirectionalKNNEdges_of_rowKNN_nonempty
    (rowKNN : ι → Finset κ) (colKNN : κ → Finset ι) {i : ι} (hi : (rowKNN i).Nonempty) :
    ∃ j : κ, (i, j) ∈ bidirectionalKNNEdges rowKNN colKNN :=
  let ⟨j, hj⟩ := hi; ⟨j, (mem_bidirectionalKNNEdges rowKNN colKNN i j).2 (Or.inl hj)⟩

/-- Every column `j` with nonempty `colKNN j` has at least one incident edge in
`bidirectionalKNNEdges rowKNN colKNN`. -/
theorem exists_mem_bidirectionalKNNEdges_of_colKNN_nonempty
    (rowKNN : ι → Finset κ) (colKNN : κ → Finset ι) {j : κ} (hj : (colKNN j).Nonempty) :
    ∃ i : ι, (i, j) ∈ bidirectionalKNNEdges rowKNN colKNN :=
  let ⟨i, hi⟩ := hj; ⟨i, (mem_bidirectionalKNNEdges rowKNN colKNN i j).2 (Or.inr hi)⟩

/-- **Cardinality bound for the bidirectional KNN graph.** If every point in `ι` has at most `K`
neighbors in `κ` and every point in `κ` has at most `K` neighbors in `ι`, then
`(bidirectionalKNNEdges rowKNN colKNN).card ≤ K * (Fintype.card ι + Fintype.card κ)`. -/
theorem card_bidirectionalKNNEdges_le (rowKNN : ι → Finset κ) (colKNN : κ → Finset ι)
    {K : ℕ} (hrow : ∀ i, (rowKNN i).card ≤ K) (hcol : ∀ j, (colKNN j).card ≤ K) :
    (bidirectionalKNNEdges rowKNN colKNN).card ≤ K * (Fintype.card ι + Fintype.card κ) := by
  let fR : ι → Finset (ι × κ) :=
    fun i ↦ (rowKNN i).map ⟨fun j ↦ (i, j), fun _ _ h ↦ by cases h; rfl⟩
  let fC : κ → Finset (ι × κ) :=
    fun j ↦ (colKNN j).map ⟨fun i ↦ (i, j), fun _ _ h ↦ by cases h; rfl⟩
  calc (bidirectionalKNNEdges rowKNN colKNN).card
      ≤ (Finset.univ.biUnion fR).card + (Finset.univ.biUnion fC).card :=
        Finset.card_union_le _ _
    _ ≤ (∑ i, (fR i).card) + (∑ j, (fC j).card) :=
        add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
    _ = (∑ i, (rowKNN i).card) + (∑ j, (colKNN j).card) := by simp [fR, fC]
    _ ≤ (∑ _ : ι, K) + (∑ _ : κ, K) :=
        add_le_add (Finset.sum_le_sum fun i _ ↦ hrow i) (Finset.sum_le_sum fun j _ ↦ hcol j)
    _ = K * (Fintype.card ι + Fintype.card κ) := by
        simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]; ring

/-- Row `1`-nearest-neighbor map on `Fin 3` sending rows `0, 1` to column `0` and row `2` to
column `1`. -/
def infeasibleRowKNN : Fin 3 → Finset (Fin 3) := ![{0}, {0}, {1}]

/-- Column `1`-nearest-neighbor map on `Fin 3` sending column `0` to row `0` and columns `1, 2`
to row `2`. -/
def infeasibleColKNN : Fin 3 → Finset (Fin 3) := ![{0}, {2}, {2}]

/-- Bidirectional `1`-NN edge set on `Fin 3 × Fin 3` in which every row and column has at least one
incident edge, yet no sparse empirical coupling exists. -/
def infeasibleKNNEdges : Finset (Fin 3 × Fin 3) :=
  bidirectionalKNNEdges infeasibleRowKNN infeasibleColKNN

/-- Every row in `infeasibleRowKNN` has cardinality `1` (hence is nonempty). -/
theorem card_infeasibleRowKNN (i : Fin 3) : (infeasibleRowKNN i).card = 1 := by fin_cases i <;> rfl

/-- Every column in `infeasibleColKNN` has cardinality `1` (hence is nonempty). -/
theorem card_infeasibleColKNN (j : Fin 3) : (infeasibleColKNN j).card = 1 := by fin_cases j <;> rfl

/-- Every row `i : Fin 3` has at least one incident edge in `infeasibleKNNEdges`. -/
theorem exists_mem_infeasibleKNNEdges_row (i : Fin 3) : ∃ j : Fin 3, (i, j) ∈ infeasibleKNNEdges :=
  exists_mem_bidirectionalKNNEdges_of_rowKNN_nonempty infeasibleRowKNN infeasibleColKNN
    (Finset.card_pos.1 (by rw [card_infeasibleRowKNN]; decide))

/-- Every column `j : Fin 3` has at least one incident edge in `infeasibleKNNEdges`. -/
theorem exists_mem_infeasibleKNNEdges_col (j : Fin 3) : ∃ i : Fin 3, (i, j) ∈ infeasibleKNNEdges :=
  exists_mem_bidirectionalKNNEdges_of_colKNN_nonempty infeasibleRowKNN infeasibleColKNN
    (Finset.card_pos.1 (by rw [card_infeasibleColKNN]; decide))

/-- **Infeasibility of unrepaired bidirectional KNN support.** Although `infeasibleKNNEdges` is a
bidirectional `1`-NN graph on `Fin 3 × Fin 3` in which every row and column has at least one
incident edge, no empirical coupling exists supported on `infeasibleKNNEdges`. -/
theorem not_exists_isSparseEmpiricalCoupling_infeasibleKNNEdges :
    ¬ ∃ Γ : Fin 3 → Fin 3 → ℝ, IsSparseEmpiricalCoupling infeasibleKNNEdges Γ := by
  rintro ⟨Γ, hΓ, hsupp⟩
  have h01 : Γ 0 1 = 0 := hsupp 0 1 (by decide)
  have h02 : Γ 0 2 = 0 := hsupp 0 2 (by decide)
  have h11 : Γ 1 1 = 0 := hsupp 1 1 (by decide)
  have h12 : Γ 1 2 = 0 := hsupp 1 2 (by decide)
  have hr0 := hΓ.sum_snd 0; have hr1 := hΓ.sum_snd 1; have hc0 := hΓ.sum_fst 0
  simp only [Fin.sum_univ_three, Fintype.card_fin, Nat.cast_ofNat] at hr0 hr1 hc0
  linarith [hΓ.nonneg 2 0]

/-- State of the greedy edge-scan and residual-repair algorithm, storing the current residual row
vector `r`, residual column vector `s`, and accumulated coupling matrix `Γ`. -/
@[ext]
structure GreedyRepairState (ι κ : Type*) where
  /-- Current residual row masses. -/
  r : ι → ℝ
  /-- Current residual column masses. -/
  s : κ → ℝ
  /-- Accumulated discrete coupling matrix. -/
  Γ : ι → κ → ℝ

omit [Fintype ι] [Fintype κ] in
/-- Single greedy edge-transfer step at `p = (i, j)`, transferring `δ = min (st.r i) (st.s j)`
from the residual vectors `st.r` and `st.s` into `st.Γ i j`. -/
def greedyEdgeStep (p : ι × κ) (st : GreedyRepairState ι κ) : GreedyRepairState ι κ where
  r i := if i = p.1 then st.r i - min (st.r p.1) (st.s p.2) else st.r i
  s j := if j = p.2 then st.s j - min (st.r p.1) (st.s p.2) else st.s j
  Γ i j := if i = p.1 ∧ j = p.2 then st.Γ i j + min (st.r p.1) (st.s p.2) else st.Γ i j

omit [Fintype ι] [Fintype κ] in
/-- Folds `greedyEdgeStep` across a list of candidate edges. -/
def greedyScanList (L : List (ι × κ)) (st : GreedyRepairState ι κ) : GreedyRepairState ι κ :=
  L.foldl (fun acc p ↦ greedyEdgeStep p acc) st

omit [DecidableEq ι] [DecidableEq κ] in
/-- Invariant maintained throughout the greedy scan and repair phases with respect to target
marginals `r₀` and `s₀` and active edge set `E`. -/
def GreedyStateInvariant (r₀ : ι → ℝ) (s₀ : κ → ℝ) (E : Finset (ι × κ))
    (st : GreedyRepairState ι κ) : Prop :=
  (∀ i, 0 ≤ st.r i) ∧ (∀ j, 0 ≤ st.s j) ∧ (∀ i j, 0 ≤ st.Γ i j) ∧
    (∀ i, (∑ j, st.Γ i j) + st.r i = r₀ i) ∧ (∀ j, (∑ i, st.Γ i j) + st.s j = s₀ j) ∧
    (∀ i j, (i, j) ∉ E → st.Γ i j = 0)

omit [DecidableEq ι] [DecidableEq κ] in
private lemma greedyStateInvariant_init {r₀ : ι → ℝ} {s₀ : κ → ℝ}
    (hr₀ : ∀ i, 0 ≤ r₀ i) (hs₀ : ∀ j, 0 ≤ s₀ j) (E : Finset (ι × κ)) :
    GreedyStateInvariant r₀ s₀ E ⟨r₀, s₀, fun _ _ ↦ 0⟩ :=
  ⟨hr₀, hs₀, fun _ _ ↦ le_rfl, fun _ ↦ by simp, fun _ ↦ by simp, fun _ _ _ ↦ rfl⟩

omit [DecidableEq ι] [DecidableEq κ] in
private lemma GreedyStateInvariant.mono {r₀ : ι → ℝ} {s₀ : κ → ℝ} {E E' : Finset (ι × κ)}
    {st : GreedyRepairState ι κ} (hst : GreedyStateInvariant r₀ s₀ E st) (hsub : E ⊆ E') :
    GreedyStateInvariant r₀ s₀ E' st :=
  ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1,
    fun i j hij ↦ hst.2.2.2.2.2 i j fun h ↦ hij (hsub h)⟩

omit [DecidableEq ι] [DecidableEq κ] in
private lemma GreedyStateInvariant.sum_r_eq_sum_s {r₀ : ι → ℝ} {s₀ : κ → ℝ}
    {E : Finset (ι × κ)} {st : GreedyRepairState ι κ}
    (hst : GreedyStateInvariant r₀ s₀ E st) (hsum₀ : ∑ i, r₀ i = ∑ j, s₀ j) :
    ∑ i, st.r i = ∑ j, st.s j := by
  have hr : (∑ i, ∑ j, st.Γ i j) + ∑ i, st.r i = ∑ i, r₀ i := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ hst.2.2.2.1 i
  have hs : (∑ i, ∑ j, st.Γ i j) + ∑ j, st.s j = ∑ j, s₀ j := by
    rw [Finset.sum_comm (f := fun i j ↦ st.Γ i j), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hst.2.2.2.2.1 j
  linarith

private lemma sum_update_ite {α : Type*} [Fintype α] [DecidableEq α] (f : α → ℝ) (a : α) (δ : ℝ) :
    (∑ x, if x = a then f x + δ else f x) = (∑ x, f x) + δ := by
  have h : (fun x ↦ if x = a then f x + δ else f x) = fun x ↦ f x + if x = a then δ else 0 := by
    ext x; split_ifs <;> ring
  rw [h, Finset.sum_add_distrib]; simp

private lemma GreedyStateInvariant.greedyEdgeStep {r₀ : ι → ℝ} {s₀ : κ → ℝ}
    {E : Finset (ι × κ)} {st : GreedyRepairState ι κ}
    (hst : GreedyStateInvariant r₀ s₀ E st) {p : ι × κ} (hp : p ∈ E) :
    GreedyStateInvariant r₀ s₀ E (greedyEdgeStep p st) := by
  have hδ : 0 ≤ min (st.r p.1) (st.s p.2) := le_min (hst.1 p.1) (hst.2.1 p.2)
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_, fun i j hij ↦ ?_⟩
  · dsimp [Papers.arxiv_2609_20008.greedyEdgeStep]; split_ifs with hi
    exacts [by subst hi; exact sub_nonneg.2 (min_le_left _ _), hst.1 i]
  · dsimp [Papers.arxiv_2609_20008.greedyEdgeStep]; split_ifs with hj
    exacts [by subst hj; exact sub_nonneg.2 (min_le_right _ _), hst.2.1 j]
  · dsimp [Papers.arxiv_2609_20008.greedyEdgeStep]; split_ifs
    exacts [add_nonneg (hst.2.2.1 i j) hδ, hst.2.2.1 i j]
  · dsimp [Papers.arxiv_2609_20008.greedyEdgeStep]; by_cases hi : i = p.1
    · subst hi; simp only [true_and, ↓reduceIte, sum_update_ite]; linarith [hst.2.2.2.1 p.1]
    · simp [hi, hst.2.2.2.1 i]
  · dsimp [Papers.arxiv_2609_20008.greedyEdgeStep]; by_cases hj : j = p.2
    · subst hj; simp only [and_true, ↓reduceIte, sum_update_ite]; linarith [hst.2.2.2.2.1 p.2]
    · simp [hj, hst.2.2.2.2.1 j]
  · dsimp [Papers.arxiv_2609_20008.greedyEdgeStep]
    have hne : ¬(i = p.1 ∧ j = p.2) := by rintro ⟨rfl, rfl⟩; exact hij hp
    simp [hne, hst.2.2.2.2.2 i j hij]

private lemma GreedyStateInvariant.greedyScanList {r₀ : ι → ℝ} {s₀ : κ → ℝ}
    {E : Finset (ι × κ)} (L : List (ι × κ)) (hL : ∀ p ∈ L, p ∈ E)
    {st : GreedyRepairState ι κ} (hst : GreedyStateInvariant r₀ s₀ E st) :
    GreedyStateInvariant r₀ s₀ E (greedyScanList L st) := by
  induction L generalizing st with
  | nil => exact hst
  | cons p ps ih =>
      exact ih (fun q hq ↦ hL q (List.mem_cons_of_mem p hq))
        (hst.greedyEdgeStep (hL p List.mem_cons_self))

omit [DecidableEq ι] [DecidableEq κ] in
/-- Number of strictly positive residual entries across rows and columns. -/
def posResidualCount (st : GreedyRepairState ι κ) : ℕ :=
  (Finset.univ.filter (fun i ↦ 0 < st.r i)).card +
    (Finset.univ.filter (fun j ↦ 0 < st.s j)).card

omit [DecidableEq ι] [DecidableEq κ] in
private lemma posResidualCount_le_card_add_card (st : GreedyRepairState ι κ) :
    posResidualCount st ≤ Fintype.card ι + Fintype.card κ :=
  add_le_add (Finset.card_filter_le _ _) (Finset.card_filter_le _ _)

omit [DecidableEq ι] [DecidableEq κ] in
private lemma two_le_posResidualCount_of_exists_pos {st : GreedyRepairState ι κ}
    (hr : ∃ i, 0 < st.r i) (hs : ∃ j, 0 < st.s j) : 2 ≤ posResidualCount st := by
  obtain ⟨i, hi⟩ := hr; obtain ⟨j, hj⟩ := hs
  exact add_le_add
    (Nat.succ_le_of_lt (Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩))
    (Nat.succ_le_of_lt (Finset.card_pos.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩⟩))

private lemma posResidualCount_greedyEdgeStep_lt {st : GreedyRepairState ι κ} {p : ι × κ}
    (hrp : 0 < st.r p.1) (hsp : 0 < st.s p.2) :
    posResidualCount (greedyEdgeStep p st) + 1 ≤ posResidualCount st := by
  let st' := greedyEdgeStep p st
  have hsub_r : Finset.univ.filter (fun i ↦ 0 < st'.r i) ⊆
      Finset.univ.filter (fun i ↦ 0 < st.r i) := fun i hi ↦ by
    rw [Finset.mem_filter] at hi ⊢; refine ⟨Finset.mem_univ i, ?_⟩
    dsimp [st', greedyEdgeStep] at hi; split_ifs at hi with h
    · subst h; linarith [hi.2, le_min hrp.le hsp.le]
    · exact hi.2
  have hsub_s : Finset.univ.filter (fun j ↦ 0 < st'.s j) ⊆
      Finset.univ.filter (fun j ↦ 0 < st.s j) := fun j hj ↦ by
    rw [Finset.mem_filter] at hj ⊢; refine ⟨Finset.mem_univ j, ?_⟩
    dsimp [st', greedyEdgeStep] at hj; split_ifs at hj with h
    · subst h; linarith [hj.2, le_min hrp.le hsp.le]
    · exact hj.2
  change posResidualCount st' + 1 ≤ posResidualCount st
  rcases le_total (st.r p.1) (st.s p.2) with hle | hle
  · have hr0 : st'.r p.1 = 0 := by simp [st', greedyEdgeStep, min_eq_left hle]
    have hlt := Finset.card_lt_card ⟨hsub_r, fun h ↦ by
      have hm := h (Finset.mem_filter.2 ⟨Finset.mem_univ p.1, hrp⟩); simp [hr0] at hm⟩
    have hle_s := Finset.card_le_card hsub_s; unfold posResidualCount; omega
  · have hs0 : st'.s p.2 = 0 := by simp [st', greedyEdgeStep, min_eq_right hle]
    have hlt := Finset.card_lt_card ⟨hsub_s, fun h ↦ by
      have hm := h (Finset.mem_filter.2 ⟨Finset.mem_univ p.2, hsp⟩); simp [hs0] at hm⟩
    have hle_r := Finset.card_le_card hsub_r; unfold posResidualCount; omega

/-- Fuel-bounded greedy repair loop: while both a positive row residual and a positive column
residual exist, chooses such a pair `(i, j)`, records `(i, j)` in the repair edge set, and applies
`greedyEdgeStep (i, j)`. -/
def greedyRepairLoop : ℕ → GreedyRepairState ι κ → GreedyRepairState ι κ × Finset (ι × κ)
  | 0, st => (st, ∅)
  | n + 1, st =>
      if h : (∃ i, 0 < st.r i) ∧ (∃ j, 0 < st.s j) then
        let p : ι × κ := (Classical.choose h.1, Classical.choose h.2)
        let res := greedyRepairLoop n (greedyEdgeStep p st)
        (res.1, insert p res.2)
      else (st, ∅)

private lemma card_greedyRepairLoop_snd_le (fuel : ℕ) (st : GreedyRepairState ι κ) :
    (greedyRepairLoop fuel st).2.card ≤ fuel := by
  induction fuel generalizing st with
  | zero => simp [greedyRepairLoop]
  | succ n ih =>
      unfold greedyRepairLoop; split_ifs with h
      · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (ih _))
      · simp

omit [DecidableEq ι] [DecidableEq κ] in
private lemma residuals_zero_of_not_exists_pos {r₀ : ι → ℝ} {s₀ : κ → ℝ}
    {E : Finset (ι × κ)} {st : GreedyRepairState ι κ}
    (hst : GreedyStateInvariant r₀ s₀ E st) (hsum₀ : ∑ i, r₀ i = ∑ j, s₀ j)
    (hnot : ¬((∃ i, 0 < st.r i) ∧ (∃ j, 0 < st.s j))) :
    (∀ i, st.r i = 0) ∧ (∀ j, st.s j = 0) := by
  have hsum := hst.sum_r_eq_sum_s hsum₀
  by_cases hr : ∃ i, 0 < st.r i
  · obtain ⟨i₀, hi₀⟩ := hr
    have hs0 : ∀ j, st.s j = 0 := fun j ↦
      le_antisymm (not_lt.1 fun hlt ↦ hnot ⟨⟨i₀, hi₀⟩, j, hlt⟩) (hst.2.1 j)
    have hr_pos : 0 < ∑ i, st.r i :=
      Finset.sum_pos' (fun i _ ↦ hst.1 i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩
    have hs_sum : ∑ j, st.s j = 0 := Finset.sum_eq_zero fun j _ ↦ hs0 j
    linarith
  · have hr0 : ∀ i, st.r i = 0 := fun i ↦
      le_antisymm (not_lt.1 fun hlt ↦ hr ⟨i, hlt⟩) (hst.1 i)
    have hs_sum : ∑ j, st.s j = 0 := hsum.symm.trans (Finset.sum_eq_zero fun i _ ↦ hr0 i)
    exact ⟨hr0, fun j ↦ (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hst.2.1 j').1
      hs_sum j (Finset.mem_univ j)⟩

private lemma greedyRepairLoop_correct (fuel : ℕ) {r₀ : ι → ℝ} {s₀ : κ → ℝ}
    {E : Finset (ι × κ)} {st : GreedyRepairState ι κ}
    (hst : GreedyStateInvariant r₀ s₀ E st) (hsum₀ : ∑ i, r₀ i = ∑ j, s₀ j)
    (hfuel : posResidualCount st ≤ fuel + 1) :
    GreedyStateInvariant r₀ s₀ (E ∪ (greedyRepairLoop fuel st).2) (greedyRepairLoop fuel st).1 ∧
      (∀ i, (greedyRepairLoop fuel st).1.r i = 0) ∧
      (∀ j, (greedyRepairLoop fuel st).1.s j = 0) := by
  induction fuel generalizing E st with
  | zero =>
      simp only [greedyRepairLoop, Finset.union_empty]
      have hnot : ¬((∃ i, 0 < st.r i) ∧ (∃ j, 0 < st.s j)) := by
        rintro ⟨hr, hs⟩; have := two_le_posResidualCount_of_exists_pos hr hs; omega
      exact ⟨hst, residuals_zero_of_not_exists_pos hst hsum₀ hnot⟩
  | succ n ih =>
      unfold greedyRepairLoop; split_ifs with h
      · let p : ι × κ := (Classical.choose h.1, Classical.choose h.2)
        have hrp : 0 < st.r p.1 := Classical.choose_spec h.1
        have hsp : 0 < st.s p.2 := Classical.choose_spec h.2
        have hst' : GreedyStateInvariant r₀ s₀ (insert p E) (greedyEdgeStep p st) :=
          (hst.mono (Finset.subset_insert p E)).greedyEdgeStep (Finset.mem_insert_self p E)
        obtain ⟨hinv, hr, hs⟩ := ih hst' (by
          have := posResidualCount_greedyEdgeStep_lt hrp hsp; omega)
        rw [show insert p E ∪ (greedyRepairLoop n (greedyEdgeStep p st)).2 =
          E ∪ insert p (greedyRepairLoop n (greedyEdgeStep p st)).2 by ext; simp [or_left_comm]]
          at hinv
        exact ⟨hinv, hr, hs⟩
      · simp only [Finset.union_empty]
        exact ⟨hst, residuals_zero_of_not_exists_pos hst hsum₀ h⟩

/-- Runs Phase 1 (`E₀` scan) and Phase 2 (greedy repair, fuel `card ι + card κ - 1`). -/
def greedyRepairRun (E₀ : Finset (ι × κ)) (r : ι → ℝ) (s : κ → ℝ) :
    GreedyRepairState ι κ × Finset (ι × κ) :=
  greedyRepairLoop (Fintype.card ι + Fintype.card κ - 1)
    (greedyScanList E₀.toList ⟨r, s, fun _ _ ↦ 0⟩)

/-- The set of repair edges `E_rep` added during the greedy feasibility repair algorithm. -/
def greedyRepairEdges (E₀ : Finset (ι × κ)) (r : ι → ℝ) (s : κ → ℝ) : Finset (ι × κ) :=
  (greedyRepairRun E₀ r s).2

/-- Definitional equation for `greedyRepairEdges`. -/
theorem greedyRepairEdges_def (E₀ : Finset (ι × κ)) (r : ι → ℝ) (s : κ → ℝ) :
    greedyRepairEdges E₀ r s = (greedyRepairRun E₀ r s).2 := rfl

/-- The augmented sparse edge set `E = E₀ ∪ E_rep` produced by greedy feasibility repair. -/
def greedyAugmentedEdges (E₀ : Finset (ι × κ)) (r : ι → ℝ) (s : κ → ℝ) : Finset (ι × κ) :=
  E₀ ∪ greedyRepairEdges E₀ r s

/-- Definitional equation for `greedyAugmentedEdges`. -/
theorem greedyAugmentedEdges_def (E₀ : Finset (ι × κ)) (r : ι → ℝ) (s : κ → ℝ) :
    greedyAugmentedEdges E₀ r s = E₀ ∪ greedyRepairEdges E₀ r s := rfl

/-- The initial edge set `E₀` is contained in `greedyAugmentedEdges E₀ r s`. -/
theorem subset_greedyAugmentedEdges_left (E₀ : Finset (ι × κ)) (r : ι → ℝ) (s : κ → ℝ) :
    E₀ ⊆ greedyAugmentedEdges E₀ r s := Finset.subset_union_left

/-- The repair edge set `greedyRepairEdges E₀ r s` is contained in `greedyAugmentedEdges E₀ r s`. -/
theorem subset_greedyAugmentedEdges_right (E₀ : Finset (ι × κ)) (r : ι → ℝ) (s : κ → ℝ) :
    greedyRepairEdges E₀ r s ⊆ greedyAugmentedEdges E₀ r s := Finset.subset_union_right

/-- Auxiliary feasible coupling `Γbar` constructed by greedy edge scan and repair. -/
def greedyRepairedCoupling (E₀ : Finset (ι × κ)) (r : ι → ℝ) (s : κ → ℝ) : ι → κ → ℝ :=
  (greedyRepairRun E₀ r s).1.Γ

/-- Definitional equation for `greedyRepairedCoupling`. -/
theorem greedyRepairedCoupling_def (E₀ : Finset (ι × κ)) (r : ι → ℝ) (s : κ → ℝ) :
    greedyRepairedCoupling E₀ r s = (greedyRepairRun E₀ r s).1.Γ := rfl

/-- **Cardinality bound for greedy repair edges**: `card ≤ card ι + card κ - 1`. -/
theorem card_greedyRepairEdges_le (E₀ : Finset (ι × κ)) (r : ι → ℝ) (s : κ → ℝ) :
    (greedyRepairEdges E₀ r s).card ≤ Fintype.card ι + Fintype.card κ - 1 :=
  card_greedyRepairLoop_snd_le _ _

/-- **Augmented sparse support cardinality bound** for degree-`≤ K` bidirectional KNN graphs. -/
theorem card_greedyAugmentedEdges_le (rowKNN : ι → Finset κ) (colKNN : κ → Finset ι)
    {K : ℕ} (hrow : ∀ i, (rowKNN i).card ≤ K) (hcol : ∀ j, (colKNN j).card ≤ K)
    (r : ι → ℝ) (s : κ → ℝ) :
    (greedyAugmentedEdges (bidirectionalKNNEdges rowKNN colKNN) r s).card ≤
      K * (Fintype.card ι + Fintype.card κ) + (Fintype.card ι + Fintype.card κ - 1) :=
  (Finset.card_union_le _ _).trans (add_le_add
    (card_bidirectionalKNNEdges_le rowKNN colKNN hrow hcol) (card_greedyRepairEdges_le _ r s))

/-- **Feasibility of greedy sparse coupling repair** for nonnegative equal-mass marginals. -/
theorem isSparseDiscreteCoupling_greedyRepairedCoupling [Nonempty ι] (E₀ : Finset (ι × κ))
    {r : ι → ℝ} {s : κ → ℝ} (hr : ∀ i, 0 ≤ r i) (hs : ∀ j, 0 ≤ s j) (hsum : ∑ i, r i = ∑ j, s j) :
    IsSparseDiscreteCoupling r s (greedyAugmentedEdges E₀ r s) (greedyRepairedCoupling E₀ r s) := by
  let st₁ := greedyScanList E₀.toList ⟨r, s, fun _ _ ↦ 0⟩
  have hst₁ : GreedyStateInvariant r s E₀ st₁ :=
    (greedyStateInvariant_init hr hs E₀).greedyScanList E₀.toList fun _ hp ↦ Finset.mem_toList.1 hp
  have hfuel : posResidualCount st₁ ≤ (Fintype.card ι + Fintype.card κ - 1) + 1 := by
    rw [Nat.sub_add_cancel (Nat.le_add_right_of_le Fintype.card_pos)]
    exact posResidualCount_le_card_add_card st₁
  obtain ⟨hinv, hr0, hs0⟩ := greedyRepairLoop_correct
    (Fintype.card ι + Fintype.card κ - 1) hst₁ hsum hfuel
  refine ⟨⟨hinv.2.2.1, fun i ↦ ?_, fun j ↦ ?_⟩, hinv.2.2.2.2.2⟩
  · have h := hinv.2.2.2.1 i; rwa [hr0 i, add_zero] at h
  · have h := hinv.2.2.2.2.1 j; rwa [hs0 j, add_zero] at h

/-- **Feasibility of greedy sparse empirical coupling repair** under uniform marginals. -/
theorem isSparseEmpiricalCoupling_greedyRepairedCoupling [Nonempty ι] [Nonempty κ]
    (E₀ : Finset (ι × κ)) :
    IsSparseEmpiricalCoupling
      (greedyAugmentedEdges E₀ (fun _ : ι ↦ 1 / (Fintype.card ι : ℝ))
        (fun _ : κ ↦ 1 / (Fintype.card κ : ℝ)))
      (greedyRepairedCoupling E₀ (fun _ : ι ↦ 1 / (Fintype.card ι : ℝ))
        (fun _ : κ ↦ 1 / (Fintype.card κ : ℝ))) := by
  rw [isSparseEmpiricalCoupling_iff_isSparseDiscreteCoupling]
  refine isSparseDiscreteCoupling_greedyRepairedCoupling E₀
    (fun _ ↦ by positivity) (fun _ ↦ by positivity) ?_
  simp [Nat.cast_ne_zero.2 Fintype.card_ne_zero]

/-- **Existence of a sparse empirical coupling on the greedy-repaired support.** -/
theorem exists_isSparseEmpiricalCoupling_greedyAugmentedEdges [Nonempty ι] [Nonempty κ]
    (E₀ : Finset (ι × κ)) :
    ∃ Γ : ι → κ → ℝ, IsSparseEmpiricalCoupling
      (greedyAugmentedEdges E₀ (fun _ : ι ↦ 1 / (Fintype.card ι : ℝ))
        (fun _ : κ ↦ 1 / (Fintype.card κ : ℝ))) Γ :=
  ⟨_, isSparseEmpiricalCoupling_greedyRepairedCoupling E₀⟩

end SparseKNNAndRepair

section MaskedOTEquivalence

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The `∞`-masked optimal transport cost matrix: equals `G i j` on `E` and `⊤` outside `E`. -/
def maskedOTCost (E : Finset (ι × κ)) (G : ι → κ → ℝ≥0∞) (i : ι) (j : κ) : ℝ≥0∞ :=
  if (i, j) ∈ E then G i j else ⊤

/-- Definitional equation for `maskedOTCost`. -/
theorem maskedOTCost_def (E : Finset (ι × κ)) (G : ι → κ → ℝ≥0∞) :
    maskedOTCost E G = fun i j ↦ if (i, j) ∈ E then G i j else ⊤ := rfl

/-- Pointwise evaluation of `maskedOTCost`. -/
@[simp, grind =]
theorem maskedOTCost_apply (E : Finset (ι × κ)) (G : ι → κ → ℝ≥0∞) (i : ι) (j : κ) :
    maskedOTCost E G i j = if (i, j) ∈ E then G i j else ⊤ := rfl

/-- Inside `E`, `maskedOTCost E G` agrees with `G`. -/
theorem maskedOTCost_of_mem {E : Finset (ι × κ)} (G : ι → κ → ℝ≥0∞) {i : ι} {j : κ}
    (h : (i, j) ∈ E) : maskedOTCost E G i j = G i j := by simp [h]

/-- Outside `E`, `maskedOTCost E G` equals `⊤`. -/
theorem maskedOTCost_of_notMem {E : Finset (ι × κ)} (G : ι → κ → ℝ≥0∞) {i : ι} {j : κ}
    (h : (i, j) ∉ E) : maskedOTCost E G i j = ⊤ := by simp [h]

section FiniteMaskedOT

variable [Fintype ι] [Fintype κ]

omit [DecidableEq ι] [DecidableEq κ] in
/-- The linear optimal transport inner-product objective `∑ i, ∑ j, Γ i j * G i j`. -/
def sparseOTObjective (G : ι → κ → ℝ) (Γ : ι → κ → ℝ) : ℝ := ∑ i, ∑ j, Γ i j * G i j

omit [DecidableEq ι] [DecidableEq κ] in
/-- Definitional equation for `sparseOTObjective`. -/
theorem sparseOTObjective_def (G : ι → κ → ℝ) (Γ : ι → κ → ℝ) :
    sparseOTObjective G Γ = ∑ i, ∑ j, Γ i j * G i j := rfl

/-- The `∞`-masked linear OT objective `∑ i, ∑ j, ENNReal.ofReal (Γ i j) * maskedOTCost E G i j`. -/
def maskedOTObjective (E : Finset (ι × κ)) (G : ι → κ → ℝ≥0∞) (Γ : ι → κ → ℝ) : ℝ≥0∞ :=
  ∑ i, ∑ j, ENNReal.ofReal (Γ i j) * maskedOTCost E G i j

/-- Definitional equation for `maskedOTObjective`. -/
theorem maskedOTObjective_def (E : Finset (ι × κ)) (G : ι → κ → ℝ≥0∞) (Γ : ι → κ → ℝ) :
    maskedOTObjective E G Γ = ∑ i, ∑ j, ENNReal.ofReal (Γ i j) * maskedOTCost E G i j := rfl

/-- On matrices `Γ` vanishing outside `E`, `maskedOTObjective` equals the unmasked objective. -/
theorem maskedOTObjective_eq_of_notMem {E : Finset (ι × κ)} (G : ι → κ → ℝ≥0∞)
    {Γ : ι → κ → ℝ} (hsupp : ∀ i j, (i, j) ∉ E → Γ i j = 0) :
    maskedOTObjective E G Γ = ∑ i, ∑ j, ENNReal.ofReal (Γ i j) * G i j :=
  Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    by_cases hij : (i, j) ∈ E
    · rw [maskedOTCost_of_mem G hij]
    · simp [hsupp i j hij]

/-- For a sparse empirical coupling `Γ` on `E` and `G₀ ≥ 0` on `E`, `maskedOTObjective` equals
`ENNReal.ofReal (sparseOTObjective G₀ Γ)`. -/
theorem maskedOTObjective_ofReal_eq_sparseOTObjective {E : Finset (ι × κ)} {G₀ : ι → κ → ℝ}
    (hG₀ : ∀ p ∈ E, 0 ≤ G₀ p.1 p.2) {Γ : ι → κ → ℝ} (hΓ : IsSparseEmpiricalCoupling E Γ) :
    maskedOTObjective E (fun i j ↦ ENNReal.ofReal (G₀ i j)) Γ =
      ENNReal.ofReal (sparseOTObjective G₀ Γ) := by
  have hnn : ∀ i j, 0 ≤ Γ i j * G₀ i j := fun i j ↦ by
    by_cases hij : (i, j) ∈ E
    · exact mul_nonneg (hΓ.1.nonneg i j) (hG₀ (i, j) hij)
    · simp [hΓ.2 i j hij]
  rw [maskedOTObjective_eq_of_notMem _ hΓ.2, sparseOTObjective_def,
    ENNReal.ofReal_sum_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hnn i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hnn i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : (i, j) ∈ E
  · exact (ENNReal.ofReal_mul (hΓ.1.nonneg i j)).symm
  · simp [hΓ.2 i j hij]

/-- An empirical coupling has finite `∞`-masked OT objective iff it is supported on `E`. -/
theorem maskedOTObjective_lt_top_iff_isSparseEmpiricalCoupling {E : Finset (ι × κ)}
    {G : ι → κ → ℝ≥0∞} (hG : ∀ p ∈ E, G p.1 p.2 < ⊤) {Γ : ι → κ → ℝ} (hΓ : IsEmpiricalCoupling Γ) :
    maskedOTObjective E G Γ < ⊤ ↔ IsSparseEmpiricalCoupling E Γ := by
  rw [isSparseEmpiricalCoupling_iff, and_iff_right hΓ, maskedOTObjective_def]
  simp only [ENNReal.sum_lt_top, Finset.mem_univ, true_implies]
  refine ⟨fun h i j hij ↦ ?_, fun hsupp i j ↦ ?_⟩
  · have hlt := h i j; rw [maskedOTCost_of_notMem G hij] at hlt; by_contra hne
    rw [ENNReal.mul_top (ENNReal.ofReal_pos.2 ((hΓ.nonneg i j).lt_of_ne' hne)).ne'] at hlt
    exact lt_irrefl ⊤ hlt
  · by_cases hij : (i, j) ∈ E
    · rw [maskedOTCost_of_mem G hij]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hG (i, j) hij)
    · simp [hsupp i j hij]

/-- **Unconstrained infimum equivalence between sparse OT and `∞`-masked OT**. -/
theorem iInf_maskedOTObjective_eq_iInf_sparse (E : Finset (ι × κ)) (G : ι → κ → ℝ≥0∞) :
    (⨅ (Γ : ι → κ → ℝ) (_ : IsEmpiricalCoupling Γ), maskedOTObjective E G Γ) =
      ⨅ (Γ : ι → κ → ℝ) (_ : IsSparseEmpiricalCoupling E Γ),
        ∑ i, ∑ j, ENNReal.ofReal (Γ i j) * G i j := by
  refine le_antisymm (le_iInf₂ fun Γ hΓ ↦ ?_) (le_iInf₂ fun Γ hΓ ↦ ?_)
  · rw [← maskedOTObjective_eq_of_notMem G hΓ.2]; exact iInf_le_of_le Γ (iInf_le _ hΓ.1)
  · by_cases hsupp : ∀ i j, (i, j) ∉ E → Γ i j = 0
    · rw [maskedOTObjective_eq_of_notMem G hsupp]; exact iInf_le_of_le Γ (iInf_le _ ⟨hΓ, hsupp⟩)
    · push Not at hsupp; obtain ⟨i, j, hij, hne⟩ := hsupp
      have hterm : ENNReal.ofReal (Γ i j) * maskedOTCost E G i j = ⊤ := by
        rw [maskedOTCost_of_notMem G hij]
        exact ENNReal.mul_top (ENNReal.ofReal_pos.2 ((hΓ.nonneg i j).lt_of_ne' hne)).ne'
      have hrow := Finset.single_le_sum
        (f := fun j' ↦ ENNReal.ofReal (Γ i j') * maskedOTCost E G i j')
        (fun _ _ ↦ zero_le) (Finset.mem_univ j)
      have htot := Finset.single_le_sum
        (f := fun i' ↦ ∑ j', ENNReal.ofReal (Γ i' j') * maskedOTCost E G i' j')
        (fun _ _ ↦ zero_le) (Finset.mem_univ i)
      exact le_top.trans (by rw [← hterm]; exact hrow.trans htot)

/-- **Minimizer equivalence between `∞`-masked OT and sparse OT**. -/
theorem isMinOn_maskedOTObjective_iff_isSparseEmpiricalCoupling {E : Finset (ι × κ)}
    {G : ι → κ → ℝ≥0∞} (hG : ∀ p ∈ E, G p.1 p.2 < ⊤)
    (hfeas : ∃ Γ₀ : ι → κ → ℝ, IsSparseEmpiricalCoupling E Γ₀) (Γ : ι → κ → ℝ) :
    (IsEmpiricalCoupling Γ ∧
        ∀ Γ', IsEmpiricalCoupling Γ' → maskedOTObjective E G Γ ≤ maskedOTObjective E G Γ') ↔
      (IsSparseEmpiricalCoupling E Γ ∧ ∀ Γ', IsSparseEmpiricalCoupling E Γ' →
        (∑ i, ∑ j, ENNReal.ofReal (Γ i j) * G i j) ≤
          ∑ i, ∑ j, ENNReal.ofReal (Γ' i j) * G i j) := by
  constructor
  · rintro ⟨hΓ, hmin⟩; obtain ⟨Γ₀, hΓ₀⟩ := hfeas
    have hΓs := (maskedOTObjective_lt_top_iff_isSparseEmpiricalCoupling hG hΓ).1
      ((hmin Γ₀ hΓ₀.1).trans_lt
        ((maskedOTObjective_lt_top_iff_isSparseEmpiricalCoupling hG hΓ₀.1).2 hΓ₀))
    refine ⟨hΓs, fun Γ' hΓ' ↦ ?_⟩
    have hle := hmin Γ' hΓ'.1
    rwa [maskedOTObjective_eq_of_notMem G hΓs.2, maskedOTObjective_eq_of_notMem G hΓ'.2] at hle
  · rintro ⟨hΓs, hmin⟩; refine ⟨hΓs.1, fun Γ' hΓ' ↦ ?_⟩
    by_cases hΓ's : IsSparseEmpiricalCoupling E Γ'
    · rw [maskedOTObjective_eq_of_notMem G hΓs.2, maskedOTObjective_eq_of_notMem G hΓ's.2]
      exact hmin Γ' hΓ's
    · rw [eq_top_iff.2 (not_lt.1 fun hlt ↦
        hΓ's ((maskedOTObjective_lt_top_iff_isSparseEmpiricalCoupling hG hΓ').1 hlt))]
      exact le_top

/-- **Real-valued sparse OT equivalence for arbitrary signed costs** bounded below on `E` by `c`. -/
theorem isMinOn_maskedOTObjective_ofReal_sub_iff_sparseOTObjective [Nonempty ι]
    {E : Finset (ι × κ)} {G₀ : ι → κ → ℝ} {c : ℝ} (hc : ∀ p ∈ E, c ≤ G₀ p.1 p.2)
    (hfeas : ∃ Γ₀ : ι → κ → ℝ, IsSparseEmpiricalCoupling E Γ₀) (Γ : ι → κ → ℝ) :
    (IsEmpiricalCoupling Γ ∧ ∀ Γ', IsEmpiricalCoupling Γ' →
        maskedOTObjective E (fun i j ↦ ENNReal.ofReal (G₀ i j - c)) Γ ≤
          maskedOTObjective E (fun i j ↦ ENNReal.ofReal (G₀ i j - c)) Γ') ↔
      (IsSparseEmpiricalCoupling E Γ ∧ ∀ Γ', IsSparseEmpiricalCoupling E Γ' →
        sparseOTObjective G₀ Γ ≤ sparseOTObjective G₀ Γ') := by
  rw [isMinOn_maskedOTObjective_iff_isSparseEmpiricalCoupling
    (fun _ _ ↦ ENNReal.ofReal_lt_top) hfeas Γ]
  have hshift : ∀ Γ', IsSparseEmpiricalCoupling E Γ' →
      (∑ i, ∑ j, ENNReal.ofReal (Γ' i j) * ENNReal.ofReal (G₀ i j - c)) =
        ENNReal.ofReal (sparseOTObjective G₀ Γ' - c) ∧ 0 ≤ sparseOTObjective G₀ Γ' - c := by
    intro Γ' hΓ'
    have hsub : sparseOTObjective G₀ Γ' - c = ∑ i, ∑ j, Γ' i j * (G₀ i j - c) := by
      simp_rw [sparseOTObjective_def, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        hΓ'.1.sum_sum_eq_one, one_mul]
    have hnn : 0 ≤ sparseOTObjective G₀ Γ' - c := by
      rw [hsub]; refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
      by_cases hij : (i, j) ∈ E
      · exact mul_nonneg (hΓ'.1.nonneg i j) (sub_nonneg.2 (hc (i, j) hij))
      · simp [hΓ'.2 i j hij]
    refine ⟨?_, hnn⟩
    rw [← maskedOTObjective_eq_of_notMem _ hΓ'.2, maskedOTObjective_ofReal_eq_sparseOTObjective
      (G₀ := fun i j ↦ G₀ i j - c) (fun p hp ↦ sub_nonneg.2 (hc p hp)) hΓ',
      hsub, sparseOTObjective_def]
  refine and_congr_right fun hΓs ↦ forall₂_congr fun Γ' hΓ' ↦ ?_
  rw [(hshift Γ hΓs).1, (hshift Γ' hΓ').1, ENNReal.ofReal_le_ofReal_iff (hshift Γ' hΓ').2]
  exact sub_le_sub_iff_right c

end FiniteMaskedOT
end MaskedOTEquivalence

/-! #### Masked Sinkhorn Gibbs kernel and TauCeti matrix-scaling bridges -/

section MaskedSinkhorn
open Filter
open scoped Topology
variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The masked Sinkhorn Gibbs kernel `if (i, j) ∈ E then Real.exp (-G i j / τ) else 0`. -/
def maskedGibbsKernel (E : Finset (ι × κ)) (G : ι → κ → ℝ) (τ : ℝ) (i : ι) (j : κ) : ℝ :=
  if (i, j) ∈ E then Real.exp (-G i j / τ) else 0

/-- Definitional equation for `maskedGibbsKernel`. -/
theorem maskedGibbsKernel_def (E : Finset (ι × κ)) (G : ι → κ → ℝ) (τ : ℝ) :
    maskedGibbsKernel E G τ = fun i j ↦ if (i, j) ∈ E then Real.exp (-G i j / τ) else 0 := rfl

/-- Pointwise evaluation of `maskedGibbsKernel`. -/
@[simp, grind =]
theorem maskedGibbsKernel_apply (E : Finset (ι × κ)) (G : ι → κ → ℝ) (τ : ℝ) (i : ι) (j : κ) :
    maskedGibbsKernel E G τ i j = if (i, j) ∈ E then Real.exp (-G i j / τ) else 0 := rfl

/-- Inside `E`, `maskedGibbsKernel` equals `Real.exp (-G i j / τ)`. -/
theorem maskedGibbsKernel_of_mem {E : Finset (ι × κ)} (G : ι → κ → ℝ) (τ : ℝ)
    {i : ι} {j : κ} (h : (i, j) ∈ E) :
    maskedGibbsKernel E G τ i j = Real.exp (-G i j / τ) := by simp [h]

/-- Outside `E`, `maskedGibbsKernel` vanishes identically. -/
theorem maskedGibbsKernel_of_notMem {E : Finset (ι × κ)} (G : ι → κ → ℝ) (τ : ℝ)
    {i : ι} {j : κ} (h : (i, j) ∉ E) : maskedGibbsKernel E G τ i j = 0 := by simp [h]

/-- Inside `E`, `maskedGibbsKernel` is strictly positive. -/
theorem maskedGibbsKernel_pos_of_mem {E : Finset (ι × κ)} (G : ι → κ → ℝ) (τ : ℝ)
    {i : ι} {j : κ} (h : (i, j) ∈ E) : 0 < maskedGibbsKernel E G τ i j := by
  rw [maskedGibbsKernel_of_mem G τ h]; exact Real.exp_pos _

/-- Every entry of `maskedGibbsKernel` is nonnegative. -/
theorem maskedGibbsKernel_nonneg (E : Finset (ι × κ)) (G : ι → κ → ℝ) (τ : ℝ) (i : ι) (j : κ) :
    0 ≤ maskedGibbsKernel E G τ i j := by
  rw [maskedGibbsKernel_apply]; split_ifs; exacts [(Real.exp_pos _).le, le_rfl]

/-- Zero-pattern characterization of `maskedGibbsKernel`. -/
theorem maskedGibbsKernel_eq_zero_iff (E : Finset (ι × κ)) (G : ι → κ → ℝ) (τ : ℝ) (i : ι) (j : κ) :
    maskedGibbsKernel E G τ i j = 0 ↔ (i, j) ∉ E := by
  by_cases h : (i, j) ∈ E <;> simp [h, (Real.exp_pos _).ne']

omit [DecidableEq ι] [DecidableEq κ] in
/-- The Sinkhorn dual-scaled coupling `u i * K i j * v j`. -/
def diagonalScaledCoupling (u : ι → ℝ) (v : κ → ℝ) (K : ι → κ → ℝ) (i : ι) (j : κ) : ℝ :=
  u i * K i j * v j

omit [DecidableEq ι] [DecidableEq κ] in
/-- Definitional equation for `diagonalScaledCoupling`. -/
theorem diagonalScaledCoupling_def (u : ι → ℝ) (v : κ → ℝ) (K : ι → κ → ℝ) :
    diagonalScaledCoupling u v K = fun i j ↦ u i * K i j * v j := rfl

omit [DecidableEq ι] [DecidableEq κ] in
/-- Pointwise evaluation of `diagonalScaledCoupling`. -/
@[simp, grind =]
theorem diagonalScaledCoupling_apply (u : ι → ℝ) (v : κ → ℝ) (K : ι → κ → ℝ) (i : ι) (j : κ) :
    diagonalScaledCoupling u v K i j = u i * K i j * v j := rfl

/-- **Sparse support invariance of masked diagonal scaling** outside `E`. -/
theorem diagonalScaledCoupling_maskedGibbsKernel_of_notMem (u : ι → ℝ) (v : κ → ℝ)
    {E : Finset (ι × κ)} (G : ι → κ → ℝ) (τ : ℝ) {i : ι} {j : κ} (h : (i, j) ∉ E) :
    diagonalScaledCoupling u v (maskedGibbsKernel E G τ) i j = 0 := by simp [h]

/-- Nonnegativity of `diagonalScaledCoupling u v (maskedGibbsKernel E G τ)` for `u, v ≥ 0`. -/
theorem diagonalScaledCoupling_maskedGibbsKernel_nonneg {u : ι → ℝ} {v : κ → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j) (E : Finset (ι × κ)) (G : ι → κ → ℝ) (τ : ℝ)
    (i : ι) (j : κ) : 0 ≤ diagonalScaledCoupling u v (maskedGibbsKernel E G τ) i j :=
  mul_nonneg (mul_nonneg (hu i) (maskedGibbsKernel_nonneg E G τ i j)) (hv j)

omit [DecidableEq ι] [DecidableEq κ] in
/-- `diagonalScaledCoupling u v K` satisfies `Matrix.IsDiagonalScaling` against `K`. -/
theorem isDiagonalScaling_diagonalScaledCoupling (u : ι → ℝ) (v : κ → ℝ) (K : Matrix ι κ ℝ) :
    Matrix.IsDiagonalScaling (Matrix.of (diagonalScaledCoupling u v K)) K u v := by
  rw [Matrix.isDiagonalScaling_def]; intro _ _; rfl

omit [DecidableEq ι] [DecidableEq κ] in
/-- Characterization of `Matrix.IsDiagonalScaling` via `diagonalScaledCoupling`. -/
theorem isDiagonalScaling_iff_eq_diagonalScaledCoupling (P K : Matrix ι κ ℝ)
    (u : ι → ℝ) (v : κ → ℝ) :
    Matrix.IsDiagonalScaling P K u v ↔ P = Matrix.of (diagonalScaledCoupling u v K) := by
  rw [Matrix.isDiagonalScaling_def]
  exact ⟨fun h ↦ by ext i j; exact h i j, fun h i j ↦ by rw [h]; rfl⟩

omit [DecidableEq ι] [DecidableEq κ] in
/-- Characterization of `IsEmpiricalCoupling` via `Matrix.HasMarginals` with uniform marginals. -/
theorem isEmpiricalCoupling_iff_nonneg_and_hasMarginals [Fintype ι] [Fintype κ] (Γ : ι → κ → ℝ) :
    IsEmpiricalCoupling Γ ↔ (∀ i j, 0 ≤ Γ i j) ∧ Matrix.HasMarginals (Matrix.of Γ)
      (fun _ ↦ 1 / (Fintype.card ι : ℝ)) (fun _ ↦ 1 / (Fintype.card κ : ℝ)) := by
  rw [isEmpiricalCoupling_iff, Matrix.hasMarginals_def]; rfl

section TauCetiSinkhornBridges
variable [Fintype ι] [Fintype κ]

/-- **Sparse support invariance of `Matrix.sinkhornPlan`** outside `E`. -/
theorem sinkhornPlan_maskedGibbsKernel_of_notMem {E : Finset (ι × κ)} (G : ι → κ → ℝ) (τ : ℝ)
    (a : ι → ℝ) (b : κ → ℝ) (u : ι → ℝ) {i : ι} {j : κ} (h : (i, j) ∉ E) :
    Matrix.sinkhornPlan (Matrix.of (maskedGibbsKernel E G τ)) a b u i j = 0 := by
  rw [Matrix.sinkhornPlan_apply, Matrix.of_apply, maskedGibbsKernel_of_notMem G τ h,
    mul_zero, zero_mul]

/-- Expresses `Matrix.sinkhornPlan` on `maskedGibbsKernel` via `diagonalScaledCoupling`. -/
theorem sinkhornPlan_maskedGibbsKernel_eq_diagonalScaledCoupling (E : Finset (ι × κ))
    (G : ι → κ → ℝ) (τ : ℝ) (a : ι → ℝ) (b : κ → ℝ) (u : ι → ℝ) :
    let K : Matrix ι κ ℝ := Matrix.of (maskedGibbsKernel E G τ)
    Matrix.sinkhornPlan K a b u = Matrix.of (diagonalScaledCoupling (K.sinkhornStep a b u)
      (K.transpose.sinkhornUpdate b u) (maskedGibbsKernel E G τ)) := by
  ext i j; rw [Matrix.sinkhornPlan_apply, Matrix.of_apply, Matrix.of_apply,
    diagonalScaledCoupling_apply]

omit [Fintype ι] in
/-- When every row has an edge in `E`, `Matrix.sinkhornUpdate` preserves strict positivity. -/
theorem sinkhornUpdate_maskedGibbsKernel_pos {E : Finset (ι × κ)} (G : ι → κ → ℝ) (τ : ℝ)
    (hrow : ∀ i, ∃ j, (i, j) ∈ E) {a : ι → ℝ} (ha : ∀ i, 0 < a i) {v : κ → ℝ} (hv : ∀ j, 0 < v j)
    (i : ι) : 0 < (Matrix.of (maskedGibbsKernel E G τ)).sinkhornUpdate a v i := by
  rw [Matrix.sinkhornUpdate_apply, Matrix.mulVec_apply_eq_sum]; obtain ⟨j₀, hj₀⟩ := hrow i
  exact div_pos (ha i) (Finset.sum_pos'
    (fun j _ ↦ mul_nonneg (maskedGibbsKernel_nonneg E G τ i j) (hv j).le)
    ⟨j₀, Finset.mem_univ j₀, mul_pos (maskedGibbsKernel_pos_of_mem G τ hj₀) (hv j₀)⟩)

omit [Fintype ι] in
/-- When every row has an edge in `E`, `Matrix.sinkhornUpdate` enforces row sums `a`. -/
theorem sum_sinkhornUpdate_maskedGibbsKernel {E : Finset (ι × κ)} (G : ι → κ → ℝ) (τ : ℝ)
    (hrow : ∀ i, ∃ j, (i, j) ∈ E) (a : ι → ℝ) {v : κ → ℝ} (hv : ∀ j, 0 < v j) (i : ι) :
    let K : Matrix ι κ ℝ := Matrix.of (maskedGibbsKernel E G τ)
    ∑ j, K.sinkhornUpdate a v i * K i j * v j = a i := by
  intro K; refine Matrix.sum_sinkhornUpdate_mul_mul K a v ?_
  rw [Matrix.mulVec_apply_eq_sum]; obtain ⟨j₀, hj₀⟩ := hrow i
  exact (Finset.sum_pos' (fun j _ ↦ mul_nonneg (maskedGibbsKernel_nonneg E G τ i j) (hv j).le)
    ⟨j₀, Finset.mem_univ j₀, mul_pos (maskedGibbsKernel_pos_of_mem G τ hj₀) (hv j₀)⟩).ne'

omit [Fintype κ] in
/-- When every column has an edge in `E`, the column update is strictly positive. -/
theorem sinkhornUpdate_transpose_maskedGibbsKernel_pos {E : Finset (ι × κ)} (G : ι → κ → ℝ) (τ : ℝ)
    (hcol : ∀ j, ∃ i, (i, j) ∈ E) {b : κ → ℝ} (hb : ∀ j, 0 < b j) {u : ι → ℝ} (hu : ∀ i, 0 < u i)
    (j : κ) : 0 < (Matrix.of (maskedGibbsKernel E G τ)).transpose.sinkhornUpdate b u j := by
  rw [Matrix.sinkhornUpdate_apply, Matrix.mulVec_apply_eq_sum]; obtain ⟨i₀, hi₀⟩ := hcol j
  exact div_pos (hb j) (Finset.sum_pos'
    (fun i _ ↦ mul_nonneg (by rw [Matrix.transpose_apply, Matrix.of_apply]
                              exact maskedGibbsKernel_nonneg E G τ i j) (hu i).le)
    ⟨i₀, Finset.mem_univ i₀, mul_pos (by rw [Matrix.transpose_apply, Matrix.of_apply]
                                         exact maskedGibbsKernel_pos_of_mem G τ hi₀) (hu i₀)⟩)

/-- When every row and column has an edge in `E`, `Matrix.sinkhornStep` preserves positivity. -/
theorem sinkhornStep_maskedGibbsKernel_pos {E : Finset (ι × κ)} (G : ι → κ → ℝ) (τ : ℝ)
    (hrow : ∀ i, ∃ j, (i, j) ∈ E) (hcol : ∀ j, ∃ i, (i, j) ∈ E) {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    {b : κ → ℝ} (hb : ∀ j, 0 < b j) {u : ι → ℝ} (hu : ∀ i, 0 < u i) (i : ι) :
    0 < (Matrix.of (maskedGibbsKernel E G τ)).sinkhornStep a b u i := by
  rw [Matrix.sinkhornStep_def]; exact sinkhornUpdate_maskedGibbsKernel_pos G τ hrow ha
    (sinkhornUpdate_transpose_maskedGibbsKernel_pos G τ hcol hb hu) i

/-- `Matrix.sinkhornPlan` on `maskedGibbsKernel` is nonnegative for nonnegative inputs. -/
theorem sinkhornPlan_maskedGibbsKernel_nonneg (E : Finset (ι × κ)) (G : ι → κ → ℝ) (τ : ℝ)
    {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) {b : κ → ℝ} (hb : ∀ j, 0 ≤ b j) {u : ι → ℝ}
    (hu : ∀ i, 0 ≤ u i) (i : ι) (j : κ) :
    0 ≤ Matrix.sinkhornPlan (Matrix.of (maskedGibbsKernel E G τ)) a b u i j := by
  let K : Matrix ι κ ℝ := Matrix.of (maskedGibbsKernel E G τ)
  have hK : ∀ i' j', 0 ≤ K i' j' := fun i' j' ↦ maskedGibbsKernel_nonneg E G τ i' j'
  have hv : ∀ j', 0 ≤ K.transpose.sinkhornUpdate b u j' := fun j' ↦ by
    rw [Matrix.sinkhornUpdate_apply, Matrix.mulVec_apply_eq_sum]
    exact div_nonneg (hb j') (Finset.sum_nonneg fun i' _ ↦
      mul_nonneg (by rw [Matrix.transpose_apply]; exact hK i' j') (hu i'))
  have hstep : 0 ≤ K.sinkhornStep a b u i := by
    rw [Matrix.sinkhornStep_def, Matrix.sinkhornUpdate_apply, Matrix.mulVec_apply_eq_sum]
    exact div_nonneg (ha i) (Finset.sum_nonneg fun j' _ ↦ mul_nonneg (hK i j') (hv j'))
  rw [Matrix.sinkhornPlan_apply]; exact mul_nonneg (mul_nonneg hstep (hK i j)) (hv j)

/-- When every row and column has an edge in `E`, `Matrix.sinkhornPlan` enforces row sums `a`. -/
theorem sum_sinkhornPlan_maskedGibbsKernel {E : Finset (ι × κ)} (G : ι → κ → ℝ) (τ : ℝ)
    (hrow : ∀ i, ∃ j, (i, j) ∈ E) (hcol : ∀ j, ∃ i, (i, j) ∈ E) (a : ι → ℝ) {b : κ → ℝ}
    (hb : ∀ j, 0 < b j) {u : ι → ℝ} (hu : ∀ i, 0 < u i) (i : ι) :
    ∑ j, Matrix.sinkhornPlan (Matrix.of (maskedGibbsKernel E G τ)) a b u i j = a i := by
  simp only [Matrix.sinkhornPlan_apply, Matrix.sinkhornStep_def]
  exact sum_sinkhornUpdate_maskedGibbsKernel G τ hrow a
    (sinkhornUpdate_transpose_maskedGibbsKernel_pos G τ hcol hb hu) i

/-- Every row and column has an incident edge in `greedyAugmentedEdges` under uniform marginals. -/
theorem exists_edge_greedyAugmentedEdges [Nonempty ι] [Nonempty κ] (E₀ : Finset (ι × κ)) :
    let E := greedyAugmentedEdges E₀ (fun _ : ι ↦ 1 / (Fintype.card ι : ℝ))
      (fun _ : κ ↦ 1 / (Fintype.card κ : ℝ))
    (∀ i, ∃ j, (i, j) ∈ E) ∧ (∀ j, ∃ i, (i, j) ∈ E) := by
  intro E; obtain ⟨Γ, hΓ⟩ := exists_isSparseEmpiricalCoupling_greedyAugmentedEdges E₀
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · by_contra hnone; push Not at hnone
    have hz : ∑ j, Γ i j = 0 := Finset.sum_eq_zero fun j _ ↦ hΓ.2 i j (hnone j)
    linarith [hΓ.1.sum_snd i, (by positivity : (0 : ℝ) < 1 / (Fintype.card ι : ℝ))]
  · by_contra hnone; push Not at hnone
    have hz : ∑ i, Γ i j = 0 := Finset.sum_eq_zero fun i _ ↦ hΓ.2 i j (hnone i)
    linarith [hΓ.1.sum_fst j, (by positivity : (0 : ℝ) < 1 / (Fintype.card κ : ℝ))]

omit [DecidableEq ι] [DecidableEq κ] in
/-- The entropic OT objective `∑ i, ∑ j, (Γ i j * G i j + τ * (Γ i j * Real.log (Γ i j)))`. -/
def entropicOTObjective (G : ι → κ → ℝ) (τ : ℝ) (Γ : ι → κ → ℝ) : ℝ :=
  ∑ i, ∑ j, (Γ i j * G i j + τ * (Γ i j * Real.log (Γ i j)))

omit [DecidableEq ι] [DecidableEq κ] in
/-- Definitional equation for `entropicOTObjective`. -/
theorem entropicOTObjective_def (G : ι → κ → ℝ) (τ : ℝ) (Γ : ι → κ → ℝ) :
    entropicOTObjective G τ Γ = ∑ i, ∑ j, (Γ i j * G i j + τ * (Γ i j * Real.log (Γ i j))) := rfl

/-- On `Γ` supported on `E` and `τ ≠ 0`, `entropicOTObjective` is `τ * Matrix.relEntropy`. -/
theorem entropicOTObjective_eq_mul_relEntropy_maskedGibbsKernel {E : Finset (ι × κ)}
    (G : ι → κ → ℝ) {τ : ℝ} (hτ : τ ≠ 0) {Γ : ι → κ → ℝ}
    (hsupp : ∀ i j, (i, j) ∉ E → Γ i j = 0) :
    entropicOTObjective G τ Γ =
      τ * Matrix.relEntropy (Matrix.of Γ) (Matrix.of (maskedGibbsKernel E G τ)) := by
  rw [entropicOTObjective_def, Matrix.relEntropy_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : (i, j) ∈ E
  · simp only [Matrix.of_apply, maskedGibbsKernel_of_mem G τ hij, Real.log_exp]; field_simp; ring
  · simp [hsupp i j hij]

/-- **Existence of a sparse entropic-OT minimizer** when `0 < τ` and `E` is feasible. -/
theorem exists_entropicOT_minOn_sparseEmpiricalCoupling {E : Finset (ι × κ)} (G : ι → κ → ℝ)
    {τ : ℝ} (hτ : 0 < τ) (hfeas : ∃ Γ₀ : ι → κ → ℝ, IsSparseEmpiricalCoupling E Γ₀) :
    ∃ Γ : ι → κ → ℝ, IsSparseEmpiricalCoupling E Γ ∧ ∀ Γ', IsSparseEmpiricalCoupling E Γ' →
      Matrix.relEntropy (Matrix.of Γ) (Matrix.of (maskedGibbsKernel E G τ)) ≤
          Matrix.relEntropy (Matrix.of Γ') (Matrix.of (maskedGibbsKernel E G τ)) ∧
        entropicOTObjective G τ Γ ≤ entropicOTObjective G τ Γ' := by
  obtain ⟨Γ₀, hΓ₀⟩ := hfeas; let K : Matrix ι κ ℝ := Matrix.of (maskedGibbsKernel E G τ)
  obtain ⟨P, hP0, hPa, hPK, hmin⟩ := Matrix.exists_relEntropy_minOn_support K
    (fun _ ↦ 1 / (Fintype.card ι : ℝ)) (fun _ ↦ 1 / (Fintype.card κ : ℝ))
    ⟨Matrix.of Γ₀, hΓ₀.1.nonneg, (Matrix.hasMarginals_def _ _ _).2 ⟨hΓ₀.1.sum_snd, hΓ₀.1.sum_fst⟩,
      fun i j hk ↦ hΓ₀.2 i j ((maskedGibbsKernel_eq_zero_iff E G τ i j).1 hk)⟩
  rw [Matrix.hasMarginals_def] at hPa
  have hPs : IsSparseEmpiricalCoupling E P :=
    ⟨⟨hP0, hPa⟩, fun i j hij ↦ hPK i j ((maskedGibbsKernel_eq_zero_iff E G τ i j).2 hij)⟩
  refine ⟨P, hPs, fun Γ' hΓ' ↦ ?_⟩
  have hrel := hmin (Matrix.of Γ') hΓ'.1.nonneg
    ((Matrix.hasMarginals_def _ _ _).2 ⟨hΓ'.1.sum_snd, hΓ'.1.sum_fst⟩)
    fun i j hk ↦ hΓ'.2 i j ((maskedGibbsKernel_eq_zero_iff E G τ i j).1 hk)
  refine ⟨hrel, ?_⟩; rw [entropicOTObjective_eq_mul_relEntropy_maskedGibbsKernel G hτ.ne' hPs.2,
    entropicOTObjective_eq_mul_relEntropy_maskedGibbsKernel G hτ.ne' hΓ'.2]
  exact mul_le_mul_of_nonneg_left hrel hτ.le

/-- **Existence of an entropic-OT minimizer on `greedyAugmentedEdges`** for `0 < τ`. -/
theorem exists_entropicOT_minOn_greedyAugmentedEdges [Nonempty ι] [Nonempty κ]
    (E₀ : Finset (ι × κ)) (G : ι → κ → ℝ) {τ : ℝ} (hτ : 0 < τ) :
    let E := greedyAugmentedEdges E₀ (fun _ : ι ↦ 1 / (Fintype.card ι : ℝ))
      (fun _ : κ ↦ 1 / (Fintype.card κ : ℝ))
    ∃ Γ : ι → κ → ℝ, IsSparseEmpiricalCoupling E Γ ∧ ∀ Γ', IsSparseEmpiricalCoupling E Γ' →
      Matrix.relEntropy (Matrix.of Γ) (Matrix.of (maskedGibbsKernel E G τ)) ≤
          Matrix.relEntropy (Matrix.of Γ') (Matrix.of (maskedGibbsKernel E G τ)) ∧
        entropicOTObjective G τ Γ ≤ entropicOTObjective G τ Γ' :=
  exists_entropicOT_minOn_sparseEmpiricalCoupling G hτ
    (exists_isSparseEmpiricalCoupling_greedyAugmentedEdges E₀)

/-- **Strict-positivity Sinkhorn scaling criterion for `maskedGibbsKernel`**. -/
theorem exists_pos_sinkhorn_scaling_maskedGibbsKernel_iff (E : Finset (ι × κ))
    (G : ι → κ → ℝ) (τ : ℝ) :
    (∃ (u : ι → ℝ) (v : κ → ℝ), (∀ i, 0 < u i) ∧ (∀ j, 0 < v j) ∧
      IsEmpiricalCoupling (diagonalScaledCoupling u v (maskedGibbsKernel E G τ))) ↔
      ∃ Γ : ι → κ → ℝ, IsSparseEmpiricalCoupling E Γ ∧ ∀ p ∈ E, 0 < Γ p.1 p.2 := by
  let K : Matrix ι κ ℝ := Matrix.of (maskedGibbsKernel E G τ)
  have h1 : (∃ (u : ι → ℝ) (v : κ → ℝ), (∀ i, 0 < u i) ∧ (∀ j, 0 < v j) ∧
        IsEmpiricalCoupling (diagonalScaledCoupling u v (maskedGibbsKernel E G τ))) ↔
      (∃ (u : ι → ℝ) (v : κ → ℝ), (∀ i, 0 < u i) ∧ (∀ j, 0 < v j) ∧
        (∀ i, ∑ j, u i * K i j * v j = 1 / (Fintype.card ι : ℝ)) ∧
        (∀ j, ∑ i, u i * K i j * v j = 1 / (Fintype.card κ : ℝ))) :=
    exists₂_congr fun _ _ ↦ and_congr_right fun hu ↦ and_congr_right fun hv ↦ by
      simp only [isEmpiricalCoupling_iff, diagonalScaledCoupling_apply]
      exact ⟨fun ⟨_, ha, hb⟩ ↦ ⟨ha, hb⟩, fun ⟨ha, hb⟩ ↦ ⟨fun i j ↦
        mul_nonneg (mul_nonneg (hu i).le (maskedGibbsKernel_nonneg E G τ i j)) (hv j).le, ha, hb⟩⟩
  rw [h1, Matrix.exists_sinkhorn_scaling_iff (K := K) (maskedGibbsKernel_nonneg E G τ)]
  refine ⟨fun ⟨Q, hQ0, hQK, hQm⟩ ↦ ?_, fun ⟨Γ, hΓs, hΓpos⟩ ↦ ?_⟩
  · rw [Matrix.hasMarginals_def] at hQm
    exact ⟨Q, ⟨⟨hQ0, hQm⟩, fun i j hij ↦
      (hQK i j).2 ((maskedGibbsKernel_eq_zero_iff E G τ i j).2 hij)⟩, fun ⟨i, j⟩ hij ↦
      (hQ0 i j).lt_of_ne' fun hz ↦
        (maskedGibbsKernel_eq_zero_iff E G τ i j).1 ((hQK i j).1 hz) hij⟩
  · refine ⟨Matrix.of Γ, hΓs.1.nonneg, fun i j ↦ ?_,
      (Matrix.hasMarginals_def _ _ _).2 ⟨hΓs.1.sum_snd, hΓs.1.sum_fst⟩⟩
    change Γ i j = 0 ↔ maskedGibbsKernel E G τ i j = 0; rw [maskedGibbsKernel_eq_zero_iff]
    exact ⟨fun hz hij ↦ (hΓpos (i, j) hij).ne' hz, hΓs.2 i j⟩

/-- **Closure Sinkhorn scaling criterion for `maskedGibbsKernel`** on nonempty finite types. -/
theorem exists_isEmpiricalCoupling_mem_closure_diagonalScaling_iff [Nonempty ι] [Nonempty κ]
    (E : Finset (ι × κ)) (G : ι → κ → ℝ) (τ : ℝ) :
    (∃ P : Matrix ι κ ℝ, IsEmpiricalCoupling P ∧
      P ∈ closure {Q : Matrix ι κ ℝ | ∃ (u : ι → ℝ) (v : κ → ℝ),
        (∀ i, 0 < u i) ∧ (∀ j, 0 < v j) ∧
          Matrix.IsDiagonalScaling Q (Matrix.of (maskedGibbsKernel E G τ)) u v}) ↔
      ∃ Γ : ι → κ → ℝ, IsSparseEmpiricalCoupling E Γ := by
  have : FirstCountableTopology (Matrix ι κ ℝ) :=
    inferInstanceAs (FirstCountableTopology (ι → κ → ℝ))
  let a : ι → ℝ := fun _ ↦ 1 / (Fintype.card ι : ℝ)
  let b : κ → ℝ := fun _ ↦ 1 / (Fintype.card κ : ℝ)
  let K : Matrix ι κ ℝ := Matrix.of (maskedGibbsKernel E G τ)
  let 𝒟 : Set (Matrix ι κ ℝ) := {Q | ∃ (u : ι → ℝ) (v : κ → ℝ),
    (∀ i, 0 < u i) ∧ (∀ j, 0 < v j) ∧ Matrix.IsDiagonalScaling Q K u v}
  refine ⟨fun ⟨P, hP, hPcl⟩ ↦ ?_, fun ⟨Γ, hΓ⟩ ↦ ?_⟩
  · have hcl : IsClosed {Q : Matrix ι κ ℝ | ∀ i j, (i, j) ∉ E → Q i j = 0} := by
      simp only [Set.ofPred_forall]; exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
        isClosed_iInter fun _ ↦ isClosed_eq (by fun_prop) continuous_const
    have hsub : 𝒟 ⊆ {Q : Matrix ι κ ℝ | ∀ i j, (i, j) ∉ E → Q i j = 0} := by
      rintro Q ⟨u, v, _, _, hQ⟩ i j hij; rw [Matrix.isDiagonalScaling_def] at hQ
      rw [hQ i j, show K i j = 0 from maskedGibbsKernel_of_notMem G τ hij, mul_zero, zero_mul]
    exact ⟨P, hP, closure_minimal hsub hcl hPcl⟩
  · have hmass : ∑ i, a i = ∑ j, b j := by simp [a, b, Nat.cast_ne_zero.2 Fintype.card_ne_zero]
    let Kn : ℕ → Matrix ι κ ℝ := fun n ↦
      Matrix.of fun i j ↦ if (i, j) ∈ E then Real.exp (-G i j / τ) else Real.exp (-(n : ℝ))
    have hKn_pos : ∀ n i j, 0 < Kn n i j := fun _ _ _ ↦ by
      dsimp [Kn]; split_ifs <;> exact Real.exp_pos _
    choose u v hu hv hrow hcol using fun n ↦ Matrix.exists_sinkhorn_scaling
      (hKn_pos n) (fun _ ↦ by positivity) (fun _ ↦ by positivity) hmass
    let Pn : ℕ → Matrix ι κ ℝ := fun n ↦ Matrix.of fun i j ↦ u n i * Kn n i j * v n j
    let S : Set (Matrix ι κ ℝ) := {P | (∀ i j, 0 ≤ P i j) ∧ Matrix.HasMarginals P a b}
    have hPnS : ∀ n, Pn n ∈ S := fun n ↦
      ⟨fun i j ↦ mul_nonneg (mul_nonneg (hu n i).le (hKn_pos n i j).le) (hv n j).le,
       (Matrix.hasMarginals_def _ _ _).2 ⟨hrow n, hcol n⟩⟩
    have hS : IsCompact S := Matrix.isCompact_setOf_nonneg_hasMarginals a b
    obtain ⟨P, hPS, φ, hφ_mono, hφ_lim⟩ := hS.tendsto_subseq hPnS
    let F : Matrix ι κ ℝ → ℝ := fun P' ↦
      ∑ i, ∑ j, (P' i j * Real.log (P' i j) - P' i j * (if (i, j) ∈ E then -G i j / τ else 0))
    let offMass : Matrix ι κ ℝ → ℝ := fun P' ↦
      ∑ i, ∑ j, (if (i, j) ∈ E then (0 : ℝ) else 1) * P' i j
    have hF_cont : Continuous F := by unfold F; fun_prop
    have hoff_cont : Continuous offMass := by unfold offMass; fun_prop
    have hrel_eq : ∀ n (P' : Matrix ι κ ℝ),
        Matrix.relEntropy P' (Kn n) = F P' + (n : ℝ) * offMass P' := fun n P' ↦ by
      simp only [Matrix.relEntropy_def, F, offMass, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [Kn]; split_ifs
      · simp [Real.log_exp]
      · simp [Real.log_exp]; ring
    have hΓS : Matrix.of Γ ∈ S :=
      ⟨hΓ.1.nonneg, (Matrix.hasMarginals_def _ _ _).2 ⟨hΓ.1.sum_snd, hΓ.1.sum_fst⟩⟩
    obtain ⟨Pmin, _, hPmin⟩ := hS.exists_isMinOn ⟨Matrix.of Γ, hΓS⟩ hF_cont.continuousOn
    have hoff_Γ : offMass (Matrix.of Γ) = 0 := Finset.sum_eq_zero fun i _ ↦
      Finset.sum_eq_zero fun j _ ↦ by
        by_cases hij : (i, j) ∈ E; · simp [hij]
        · simp [hij, hΓ.2 i j hij]
    have hbound : ∀ n : ℕ, (n : ℝ) * offMass (Pn n) ≤ F (Matrix.of Γ) - F Pmin := fun n ↦ by
      have hds : Matrix.IsDiagonalScaling (Pn n) (Kn n) (u n) (v n) :=
        (Matrix.isDiagonalScaling_def _ _ _ _).2 fun _ _ ↦ rfl
      have hle := hds.relEntropy_le (hKn_pos n) (hu n) (hv n) (hPnS n).2 hΓS.1 hΓS.2
      rw [hrel_eq n (Pn n), hrel_eq n (Matrix.of Γ), hoff_Γ, mul_zero, add_zero] at hle
      linarith [(isMinOn_iff.1 hPmin) (Pn n) (hPnS n)]
    have hoff_nn : ∀ n, 0 ≤ offMass (Pn n) := fun n ↦ Finset.sum_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (by split_ifs <;> norm_num) ((hPnS n).1 i j)
    have hlim_zero : Tendsto (fun k ↦ offMass (Pn (φ k))) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (h := fun k ↦ (F (Matrix.of Γ) - F Pmin) / (φ k : ℝ)) tendsto_const_nhds
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop))
        (Eventually.of_forall fun k ↦ hoff_nn (φ k)) ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      have : 1 ≤ φ k := hk.trans (hφ_mono.id_le k)
      exact (le_div_iff₀' (by positivity)).2 (hbound (φ k))
    have hoff_P : offMass P = 0 := tendsto_nhds_unique ((hoff_cont.tendsto P).comp hφ_lim) hlim_zero
    have hP_supp : ∀ i j, (i, j) ∉ E → P i j = 0 := fun i j hij ↦ by
      have hnn : ∀ i' j', 0 ≤ (if (i', j') ∈ E then (0 : ℝ) else 1) * P i' j' := fun _ _ ↦
        mul_nonneg (by split_ifs <;> norm_num) (hPS.1 _ _)
      have hr : (∑ j', (if (i, j') ∈ E then (0 : ℝ) else 1) * P i j') = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hnn _ _).1
          hoff_P i (Finset.mem_univ i)
      simpa [hij] using
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ hnn i _).1 hr j (Finset.mem_univ j)
    let Qn : ℕ → Matrix ι κ ℝ :=
      fun k ↦ Matrix.of fun i j ↦ u (φ k) i * maskedGibbsKernel E G τ i j * v (φ k) j
    have hQn_mem : ∀ k, Qn k ∈ 𝒟 := fun k ↦
      ⟨u (φ k), v (φ k), hu (φ k), hv (φ k), (Matrix.isDiagonalScaling_def _ _ _ _).2 fun _ _ ↦ rfl⟩
    have hQn_lim : Tendsto Qn atTop (𝓝 P) := tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ by
      by_cases hij : (i, j) ∈ E
      · have hent : (fun k ↦ Qn k i j) = fun k ↦ Pn (φ k) i j := by
          ext k; simp [Qn, Pn, Kn, maskedGibbsKernel_apply, hij]
        rw [hent]; exact ((by fun_prop : Continuous fun M : Matrix ι κ ℝ ↦ M i j).tendsto P).comp
          hφ_lim
      · have hent : (fun k ↦ Qn k i j) = fun _ ↦ P i j := by
          ext k; simp [Qn, hij, hP_supp i j hij]
        rw [hent]; exact tendsto_const_nhds
    exact ⟨P, ⟨hPS.1, (Matrix.hasMarginals_def _ _ _).1 hPS.2⟩,
      mem_closure_iff_seq_limit.2 ⟨Qn, hQn_mem, hQn_lim⟩⟩

/-- **Closure Sinkhorn scaling on `greedyAugmentedEdges`**. -/
theorem exists_isEmpiricalCoupling_mem_closure_diagonalScaling_greedyAugmentedEdges
    [Nonempty ι] [Nonempty κ] (E₀ : Finset (ι × κ)) (G : ι → κ → ℝ) (τ : ℝ) :
    let E := greedyAugmentedEdges E₀ (fun _ : ι ↦ 1 / (Fintype.card ι : ℝ))
      (fun _ : κ ↦ 1 / (Fintype.card κ : ℝ))
    ∃ P : Matrix ι κ ℝ, IsEmpiricalCoupling P ∧
      P ∈ closure {Q : Matrix ι κ ℝ | ∃ (u : ι → ℝ) (v : κ → ℝ),
        (∀ i, 0 < u i) ∧ (∀ j, 0 < v j) ∧
          Matrix.IsDiagonalScaling Q (Matrix.of (maskedGibbsKernel E G τ)) u v} :=
  (exists_isEmpiricalCoupling_mem_closure_diagonalScaling_iff _ G τ).2
    (exists_isSparseEmpiricalCoupling_greedyAugmentedEdges E₀)

end TauCetiSinkhornBridges
end MaskedSinkhorn
end Papers.arxiv_2609_20008
