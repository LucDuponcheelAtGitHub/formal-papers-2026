module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Martinelli, Lucia Pezzetti, Niklas
   Schmid, Florian Dorfler, John Lygeros, "Bounded Linear Programs for Data-Driven Optimal
   Control via Moment-Matching", arXiv:2608.24709 (v1), https://arxiv.org/abs/2608.24709, DOI:
   https://doi.org/10.1109/LCSYS.2026.3706924. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.FinitelyGenerated
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Data-Driven Approximate Linear Program and Conic Boundedness Characterization

This module formalizes Section III and Section IV.A of Martinelli et al. (`arXiv:2608.24709v1`),
including the linear feature space $\mathcal{S}^\phi$, the sampled data matrix $\mathbf{\Phi}$,
the feature moment vector $\int_{\mathbf{Z}} \phi(z)\,c(dz)$, the primal and dual approximate
linear programs, finite primal attainment under boundedness, and Theorem 1,
which characterizes boundedness of the data-driven LP by membership of the cost vector in the conic
hull of the columns of $\mathbf{\Phi}$.

## Main declarations

- `approxQ`, `dataMatrix`, `dataMatrixCols`, `featureMomentVec`, `IsDataLPPrimalFeasible`,
  `IsDataLPBounded`, `IsDataLPDualFeasible`.
- `isDataLPPrimalFeasible_zero`, `dataLP_weak_duality`, `exists_dataLP_optimal_of_bounded`,
  `dataLP_bounded_iff_mem_fgSpan`, `dataLP_bounded_iff_exists_nonneg_mulVec`,
  `dataLP_bounded_of_measure_moment`.

## Source correspondence

In `L-CSS_Final_Version.tex`:
- Section III.A (Eq. (5), Eq. (6), lines 220–245):
  `approxQ`, `dataMatrix`, `featureMomentVec`, `IsDataLPPrimalFeasible`, `IsDataLPBounded`.
- Section IV.A (Theorem 1, Eq. (7), Eq. (8), lines 268–288):
  `IsDataLPDualFeasible`, `dataLP_weak_duality`, `exists_dataLP_optimal_of_bounded`,
  `dataLP_bounded_iff_mem_fgSpan`, `dataLP_bounded_iff_exists_nonneg_mulVec`, and
  `dataLP_bounded_of_measure_moment`.
-/

public section

open MeasureTheory
open scoped Matrix

namespace Papers.arxiv_2608_24709

section Definitions

variable {Z : Type*}

/-- Linear $Q$-function approximation `q(z) = αᵀ φ(z)` in the finite feature span `𝒮^φ`
(Eq. (5)). -/
@[expose] def approxQ {r : ℕ} (φ : Z → (Fin r → ℝ)) (α : Fin r → ℝ) (z : Z) : ℝ :=
  α ⬝ᵥ φ z

/-- Definitional equation for `approxQ`. -/
lemma approxQ_def {r : ℕ} (φ : Z → (Fin r → ℝ)) (α : Fin r → ℝ) (z : Z) :
    approxQ φ α z = α ⬝ᵥ φ z := rfl

/-- Sampled data matrix `Φ ∈ ℝ^{r × N}` whose `i`-th column is `φ(z_i) - γ φ(z_i^+)`
(Eq. (6)). -/
@[expose] def dataMatrix {r N : ℕ} (φ : Z → (Fin r → ℝ)) (γ : ℝ)
    (z zPlus : Fin N → Z) : Matrix (Fin r) (Fin N) ℝ :=
  Matrix.of fun j i ↦ φ (z i) j - γ * φ (zPlus i) j

/-- Definitional entry formula for `dataMatrix`. -/
lemma dataMatrix_def {r N : ℕ} (φ : Z → (Fin r → ℝ)) (γ : ℝ)
    (z zPlus : Fin N → Z) :
    dataMatrix φ γ z zPlus = Matrix.of fun j i ↦ φ (z i) j - γ * φ (zPlus i) j := rfl

@[simp, grind =]
lemma dataMatrix_apply {r N : ℕ} (φ : Z → (Fin r → ℝ)) (γ : ℝ)
    (z zPlus : Fin N → Z) (j : Fin r) (i : Fin N) :
    dataMatrix φ γ z zPlus j i = φ (z i) j - γ * φ (zPlus i) j := rfl

/-- Columns of a matrix `Φ : Matrix (Fin r) (Fin N) ℝ` embedded in `EuclideanSpace ℝ (Fin r)`. -/
@[expose] noncomputable def dataMatrixCols {r N : ℕ} (Φ : Matrix (Fin r) (Fin N) ℝ) :
    Fin N → EuclideanSpace ℝ (Fin r) :=
  fun i ↦ WithLp.toLp 2 (fun j ↦ Φ j i)

/-- Definitional equation for `dataMatrixCols`. -/
lemma dataMatrixCols_def {r N : ℕ} (Φ : Matrix (Fin r) (Fin N) ℝ) (i : Fin N) :
    dataMatrixCols Φ i = WithLp.toLp 2 (fun j ↦ Φ j i) := rfl

/-- Cost vector `∫_Z φ(z) c(dz) ∈ ℝ^r` of the data-driven approximate LP (Eq. (6)),
defined coordinatewise as the Bochner integral of each feature function `z ↦ φ z j`. -/
@[expose] noncomputable def featureMomentVec [MeasurableSpace Z] {r : ℕ}
    (c : Measure Z) (φ : Z → (Fin r → ℝ)) : Fin r → ℝ :=
  fun j ↦ ∫ z, φ z j ∂c

/-- Definitional coordinate formula for `featureMomentVec`. -/
lemma featureMomentVec_def [MeasurableSpace Z] {r : ℕ}
    (c : Measure Z) (φ : Z → (Fin r → ℝ)) (j : Fin r) :
    featureMomentVec c φ j = ∫ z, φ z j ∂c := rfl

end Definitions

section LPDefinitions

variable {r N : ℕ}

/-- Primal feasibility `Φᵀ α ≤ ℓ` of a parameter vector `α : Fin r → ℝ` in the data-driven LP
(Eq. (6)). -/
@[expose] def IsDataLPPrimalFeasible (Φ : Matrix (Fin r) (Fin N) ℝ) (ℓVec : Fin N → ℝ)
    (α : Fin r → ℝ) : Prop :=
  ∀ i : Fin N, (Φᵀ *ᵥ α) i ≤ ℓVec i

/-- Definitional equation for `IsDataLPPrimalFeasible`. -/
lemma isDataLPPrimalFeasible_def (Φ : Matrix (Fin r) (Fin N) ℝ) (ℓVec : Fin N → ℝ)
    (α : Fin r → ℝ) :
    IsDataLPPrimalFeasible Φ ℓVec α = (∀ i : Fin N, (Φᵀ *ᵥ α) i ≤ ℓVec i) := rfl

@[simp, grind =]
lemma isDataLPPrimalFeasible_iff {Φ : Matrix (Fin r) (Fin N) ℝ} {ℓVec : Fin N → ℝ}
    {α : Fin r → ℝ} :
    IsDataLPPrimalFeasible Φ ℓVec α ↔ ∀ i : Fin N, (Φᵀ *ᵥ α) i ≤ ℓVec i := .rfl

/-- Boundedness (finite optimal value) of the data-driven maximization LP Eq. (6):
the objective `α ↦ α ⬝ᵥ cVec` is bounded above over the primal feasible set. -/
@[expose] def IsDataLPBounded (Φ : Matrix (Fin r) (Fin N) ℝ) (ℓVec : Fin N → ℝ)
    (cVec : Fin r → ℝ) : Prop :=
  BddAbove ((fun α : Fin r → ℝ ↦ α ⬝ᵥ cVec) '' {α | IsDataLPPrimalFeasible Φ ℓVec α})

/-- Definitional equation for `IsDataLPBounded`. -/
lemma isDataLPBounded_def (Φ : Matrix (Fin r) (Fin N) ℝ) (ℓVec : Fin N → ℝ)
    (cVec : Fin r → ℝ) :
    IsDataLPBounded Φ ℓVec cVec =
      BddAbove ((fun α : Fin r → ℝ ↦ α ⬝ᵥ cVec) '' {α | IsDataLPPrimalFeasible Φ ℓVec α}) := rfl

/-- Dual feasibility `Φ λ = cVec`, `λ ≥ 0` in the dual LP Eq. (8). -/
@[expose] def IsDataLPDualFeasible (Φ : Matrix (Fin r) (Fin N) ℝ) (cVec : Fin r → ℝ)
    (lam : Fin N → ℝ) : Prop :=
  (∀ i : Fin N, 0 ≤ lam i) ∧ Φ *ᵥ lam = cVec

/-- Definitional equation for `IsDataLPDualFeasible`. -/
lemma isDataLPDualFeasible_def (Φ : Matrix (Fin r) (Fin N) ℝ) (cVec : Fin r → ℝ)
    (lam : Fin N → ℝ) :
    IsDataLPDualFeasible Φ cVec lam = ((∀ i : Fin N, 0 ≤ lam i) ∧ Φ *ᵥ lam = cVec) := rfl

@[simp, grind =]
lemma isDataLPDualFeasible_iff {Φ : Matrix (Fin r) (Fin N) ℝ} {cVec : Fin r → ℝ}
    {lam : Fin N → ℝ} :
    IsDataLPDualFeasible Φ cVec lam ↔ (∀ i : Fin N, 0 ≤ lam i) ∧ Φ *ᵥ lam = cVec := .rfl

end LPDefinitions

section MainTheorem

variable {r N : ℕ}

/-- Zero vector `α = 0` is always primal feasible for Eq. (6) whenever the
sampled stage costs `ℓVec` are nonnegative (Section IV.A, line 287). -/
theorem isDataLPPrimalFeasible_zero {Φ : Matrix (Fin r) (Fin N) ℝ} {ℓVec : Fin N → ℝ}
    (hℓ : ∀ i : Fin N, 0 ≤ ℓVec i) :
    IsDataLPPrimalFeasible Φ ℓVec 0 := by
  intro i
  simp only [Matrix.mulVec_zero, Pi.zero_apply]
  exact hℓ i

/-- Weak duality for Eq. (6) and Eq. (8): for any primal feasible `α`
and dual feasible `λ`, `α ⬝ᵥ cVec ≤ lam ⬝ᵥ ℓVec`. -/
theorem dataLP_weak_duality {Φ : Matrix (Fin r) (Fin N) ℝ} {ℓVec : Fin N → ℝ}
    {cVec : Fin r → ℝ} {α : Fin r → ℝ} {lam : Fin N → ℝ}
    (hprimal : IsDataLPPrimalFeasible Φ ℓVec α)
    (hdual : IsDataLPDualFeasible Φ cVec lam) :
    α ⬝ᵥ cVec ≤ lam ⬝ᵥ ℓVec := by
  calc α ⬝ᵥ cVec = α ⬝ᵥ (Φ *ᵥ lam) := by rw [hdual.2]
    _ = (Φᵀ *ᵥ α) ⬝ᵥ lam := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
    _ = ∑ i : Fin N, (Φᵀ *ᵥ α) i * lam i := rfl
    _ ≤ ∑ i : Fin N, ℓVec i * lam i :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hprimal i) (hdual.1 i)
    _ = lam ⬝ᵥ ℓVec := by
      simp only [dotProduct, mul_comm]

/-- Dual feasibility `Φ *ᵥ lam = cVec` with `0 ≤ lam` is equivalent to membership of `cVec` in the
finitely generated proper cone `ProperCone.fgSpan (dataMatrixCols Φ)` spanned by the columns of
`Φ`. -/
theorem exists_isDataLPDualFeasible_iff_mem_fgSpan (Φ : Matrix (Fin r) (Fin N) ℝ)
    (cVec : Fin r → ℝ) :
    (∃ lam : Fin N → ℝ, IsDataLPDualFeasible Φ cVec lam) ↔
      WithLp.toLp 2 cVec ∈ ProperCone.fgSpan (dataMatrixCols Φ) := by
  rw [ProperCone.mem_fgSpan_iff]
  constructor
  · rintro ⟨lam, hlam, hmul⟩
    refine ⟨lam, hlam, ?_⟩
    ext j
    have hj := congrFun hmul j
    simpa [dataMatrixCols_def, Matrix.mulVec, dotProduct, mul_comm] using hj
  · rintro ⟨lam, hlam, hsum⟩
    refine ⟨lam, hlam, ?_⟩
    ext j
    have hj := congrArg (fun v : EuclideanSpace ℝ (Fin r) ↦ v.ofLp j) hsum
    simpa [dataMatrixCols_def, Matrix.mulVec, dotProduct, mul_comm] using hj

/-- Whenever `0 ≤ ℓVec` and the data-driven LP Eq. (6) is bounded above, it
attains a finite optimal solution `αOpt` (via closedness of polyhedral LP images in
`PaperLib.Optimization.Conic.FinitelyGenerated`). -/
theorem exists_dataLP_optimal_of_bounded {Φ : Matrix (Fin r) (Fin N) ℝ} {ℓVec : Fin N → ℝ}
    {cVec : Fin r → ℝ} (hℓ : ∀ i : Fin N, 0 ≤ ℓVec i)
    (hbdd : IsDataLPBounded Φ ℓVec cVec) :
    ∃ αOpt : Fin r → ℝ, IsDataLPPrimalFeasible Φ ℓVec αOpt ∧
      ∀ α : Fin r → ℝ, IsDataLPPrimalFeasible Φ ℓVec α → α ⬝ᵥ cVec ≤ αOpt ⬝ᵥ cVec := by
  let A : Matrix (Fin N) (Fin r ⊕ Fin r ⊕ Fin N) ℝ :=
    Matrix.of fun (i : Fin N) (col : Fin r ⊕ Fin r ⊕ Fin N) ↦
      match col with
      | .inl j => Φᵀ i j
      | .inr (.inl j) => -(Φᵀ i j)
      | .inr (.inr k) => if i = k then (1 : ℝ) else 0
  let cStd : Fin r ⊕ Fin r ⊕ Fin N → ℝ :=
    Sum.elim (-cVec) (Sum.elim cVec 0)
  have hfeasStd : ∃ x, LinearProgramming.IsPrimalFeasible A ℓVec x := by
    refine ⟨Sum.elim 0 (Sum.elim 0 ℓVec), ?_, ?_⟩
    · ext i
      simp [A, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    · rintro (j | j | i)
      · simp
      · simp
      · exact hℓ i
  have hbddStd : BddBelow ((cStd ⬝ᵥ ·) '' {x | LinearProgramming.IsPrimalFeasible A ℓVec x}) := by
    obtain ⟨M, hM⟩ := hbdd
    refine ⟨-M, ?_⟩
    rintro _ ⟨x, ⟨hAx, hx_nonneg⟩, rfl⟩
    let α : Fin r → ℝ := fun j ↦ x (.inl j) - x (.inr (.inl j))
    have hα_feas : IsDataLPPrimalFeasible Φ ℓVec α := by
      intro i
      have hrow := congrFun hAx i
      simp only [A, Matrix.of_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type] at hrow
      have hs_nonneg : 0 ≤ x (.inr (.inr i)) := hx_nonneg (.inr (.inr i))
      have h_id : ∑ k : Fin N, (if i = k then (1 : ℝ) else 0) * x (.inr (.inr k)) =
          x (.inr (.inr i)) := by simp
      have h_sub : (Φᵀ *ᵥ α) i =
          (∑ j : Fin r, Φᵀ i j * x (.inl j)) + ∑ j : Fin r, -(Φᵀ i j) * x (.inr (.inl j)) := by
        simp only [α, Matrix.mulVec, dotProduct, sub_eq_add_neg, mul_add, mul_neg, neg_mul,
          Finset.sum_add_distrib]
      linarith
    have hobj : cStd ⬝ᵥ x = -(α ⬝ᵥ cVec) := by
      simp only [cStd, α, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Pi.zero_apply, Pi.neg_apply, zero_mul, Finset.sum_const_zero, add_zero, sub_mul,
        ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hle : α ⬝ᵥ cVec ≤ M := hM ⟨α, hα_feas, rfl⟩
    linarith
  obtain ⟨xOpt, ⟨hAxOpt, hxOpt_nonneg⟩, hopt⟩ :=
    LinearProgramming.exists_isPrimalOptimal_of_bddBelow A ℓVec cStd hfeasStd hbddStd
  let αOpt : Fin r → ℝ := fun j ↦ xOpt (.inl j) - xOpt (.inr (.inl j))
  refine ⟨αOpt, ?_, ?_⟩
  · intro i
    have hrow := congrFun hAxOpt i
    simp only [A, Matrix.of_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type] at hrow
    have hs_nonneg : 0 ≤ xOpt (.inr (.inr i)) := hxOpt_nonneg (.inr (.inr i))
    have h_id : ∑ k : Fin N, (if i = k then (1 : ℝ) else 0) * xOpt (.inr (.inr k)) =
        xOpt (.inr (.inr i)) := by simp
    have h_sub : (Φᵀ *ᵥ αOpt) i =
        (∑ j : Fin r, Φᵀ i j * xOpt (.inl j)) +
          ∑ j : Fin r, -(Φᵀ i j) * xOpt (.inr (.inl j)) := by
      simp only [αOpt, Matrix.mulVec, dotProduct, sub_eq_add_neg, mul_add, mul_neg, neg_mul,
        Finset.sum_add_distrib]
    linarith
  · intro α hα
    let αPos : Fin r → ℝ := fun j ↦ max (α j) 0
    let αNeg : Fin r → ℝ := fun j ↦ max (-α j) 0
    let slack : Fin N → ℝ := fun i ↦ ℓVec i - (Φᵀ *ᵥ α) i
    let x : Fin r ⊕ Fin r ⊕ Fin N → ℝ := Sum.elim αPos (Sum.elim αNeg slack)
    have hx_feas : LinearProgramming.IsPrimalFeasible A ℓVec x := by
      refine ⟨?_, ?_⟩
      · ext i
        simp only [A, x, Matrix.of_apply, Matrix.mulVec, dotProduct,
          Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
        have h_id : ∑ k : Fin N, (if i = k then (1 : ℝ) else 0) * slack k = slack i := by simp
        have hdiff : ∀ j : Fin r, αPos j - αNeg j = α j := fun j ↦ by
          dsimp [αPos, αNeg]
          rcases le_total 0 (α j) with hj | hj
          · rw [max_eq_left hj, max_eq_right (neg_nonpos.mpr hj), sub_zero]
          · rw [max_eq_right hj, max_eq_left (neg_nonneg.mpr hj), zero_sub, neg_neg]
        have hsum : (∑ j : Fin r, Φᵀ i j * αPos j) + ∑ j : Fin r, -(Φᵀ i j) * αNeg j =
            (Φᵀ *ᵥ α) i := by
          simp only [Matrix.mulVec, dotProduct, ← hdiff, sub_eq_add_neg, mul_add, mul_neg, neg_mul,
            Finset.sum_add_distrib]
        linarith
      · rintro (j | j | i)
        · exact le_max_right _ _
        · exact le_max_right _ _
        · exact sub_nonneg.mpr (hα i)
    have hle := hopt x hx_feas
    have hobj1 : cStd ⬝ᵥ xOpt = -(αOpt ⬝ᵥ cVec) := by
      simp only [cStd, αOpt, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Pi.zero_apply, Pi.neg_apply, zero_mul, Finset.sum_const_zero, add_zero, sub_mul,
        ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hobj2 : cStd ⬝ᵥ x = -(α ⬝ᵥ cVec) := by
      have hdiff : ∀ j : Fin r, αPos j - αNeg j = α j := fun j ↦ by
        dsimp [αPos, αNeg]
        rcases le_total 0 (α j) with hj | hj
        · rw [max_eq_left hj, max_eq_right (neg_nonpos.mpr hj), sub_zero]
        · rw [max_eq_right hj, max_eq_left (neg_nonneg.mpr hj), zero_sub, neg_neg]
      simp only [cStd, x, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Pi.zero_apply, Pi.neg_apply, zero_mul, Finset.sum_const_zero, add_zero, ← hdiff, sub_mul,
        ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    linarith

/-- **Theorem 1** of Martinelli et al. (`arXiv:2608.24709v1`):
assuming nonnegative sampled costs `0 ≤ ℓVec`, the data-driven approximate LP
Eq. (6) has a finite optimal value if and only if there exists `λ ∈ ℝ^N_+`
such that `Φ λ = cVec` (Eq. (7)). -/
theorem dataLP_bounded_iff_exists_nonneg_mulVec {Φ : Matrix (Fin r) (Fin N) ℝ} {ℓVec : Fin N → ℝ}
    {cVec : Fin r → ℝ} (hℓ : ∀ i : Fin N, 0 ≤ ℓVec i) :
    IsDataLPBounded Φ ℓVec cVec ↔
      ∃ lam : Fin N → ℝ, (∀ i : Fin N, 0 ≤ lam i) ∧ Φ *ᵥ lam = cVec := by
  constructor
  · intro hbdd
    by_contra hnot_dual
    have hnot_mem : WithLp.toLp 2 cVec ∉ ProperCone.fgSpan (dataMatrixCols Φ) :=
      fun hmem ↦ hnot_dual ((exists_isDataLPDualFeasible_iff_mem_fgSpan Φ cVec).mpr hmem)
    let K : ProperCone ℝ (EuclideanSpace ℝ (Fin r)) := ProperCone.fgSpan (dataMatrixCols Φ)
    let cE : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 cVec
    obtain ⟨f₀, u₀, hcE_lt, hK_gt⟩ :=
      geometric_hahn_banach_point_closed K.convex K.isClosed hnot_mem
    let f : EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ := -f₀
    let u : ℝ := -u₀
    have hK_lt : ∀ w ∈ (K : Set (EuclideanSpace ℝ (Fin r))), f w < u := fun w hw ↦ by
      simp only [f, u, neg_apply, neg_lt_neg_iff]
      exact hK_gt w hw
    have hcE_gt : u < f cE := by
      simp only [f, u, neg_apply, neg_lt_neg_iff]
      exact hcE_lt
    have h0_lt : (0 : ℝ) < u := by
      simpa using hK_lt (0 : EuclideanSpace ℝ (Fin r)) K.zero_mem
    have hK_le_zero : ∀ w ∈ (K : Set (EuclideanSpace ℝ (Fin r))), f w ≤ 0 := by
      intro w hw
      by_contra hpos
      push Not at hpos
      let t : ℝ := (|u| + 1) / f w
      have ht_nonneg : 0 ≤ t := div_nonneg (by positivity) hpos.le
      have htw : t • w ∈ (K : Set (EuclideanSpace ℝ (Fin r))) := K.smul_mem hw ht_nonneg
      have hlt := hK_lt (t • w) htw
      rw [map_smul, smul_eq_mul] at hlt
      have heq : t * f w = |u| + 1 := div_mul_cancel₀ _ hpos.ne'
      linarith [le_abs_self u]
    have hfcE_pos : 0 < f cE := h0_lt.trans hcE_gt
    let d : Fin r → ℝ := fun j ↦ f (EuclideanSpace.single j (1 : ℝ))
    have hf_eq : ∀ v : EuclideanSpace ℝ (Fin r), f v = v.ofLp ⬝ᵥ d := by
      intro v
      have hv : v = ∑ j : Fin r, v.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
        ext j
        simp [Pi.single_apply]
      conv_lhs => rw [hv]
      simp [map_sum, map_smul, d, dotProduct]
    have hd_cols : ∀ i : Fin N, (Φᵀ *ᵥ d) i ≤ 0 := by
      intro i
      have hcol_mem : dataMatrixCols Φ i ∈ (K : Set (EuclideanSpace ℝ (Fin r))) :=
        ProperCone.gen_mem_fgSpan _ i
      have hle := hK_le_zero _ hcol_mem
      rw [hf_eq] at hle
      simpa [dataMatrixCols_def, Matrix.mulVec, dotProduct, mul_comm] using hle
    have hcd_pos : 0 < d ⬝ᵥ cVec := by
      rw [hf_eq] at hfcE_pos
      simpa [cE, dotProduct_comm] using hfcE_pos
    obtain ⟨M, hM⟩ := hbdd
    let t : ℝ := (|M| + 1) / (d ⬝ᵥ cVec)
    have ht_nonneg : 0 ≤ t := div_nonneg (by positivity) hcd_pos.le
    have ht_feas : IsDataLPPrimalFeasible Φ ℓVec (t • d) := by
      intro i
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      exact (mul_nonpos_of_nonneg_of_nonpos ht_nonneg (hd_cols i)).trans (hℓ i)
    have hle_M : (t • d) ⬝ᵥ cVec ≤ M := hM ⟨t • d, ht_feas, rfl⟩
    rw [smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ hcd_pos.ne'] at hle_M
    linarith [le_abs_self M]
  · rintro ⟨lam, hlam, hmul⟩
    refine ⟨lam ⬝ᵥ ℓVec, ?_⟩
    rintro _ ⟨α, hα, rfl⟩
    exact dataLP_weak_duality hα ⟨hlam, hmul⟩

/-- Conic hull formulation of Theorem 1 (line 290): the data-driven LP
Eq. (6) is bounded if and only if the cost vector `cVec` lies in the conic hull of
the columns of `Φ`. -/
theorem dataLP_bounded_iff_mem_fgSpan {Φ : Matrix (Fin r) (Fin N) ℝ} {ℓVec : Fin N → ℝ}
    {cVec : Fin r → ℝ} (hℓ : ∀ i : Fin N, 0 ≤ ℓVec i) :
    IsDataLPBounded Φ ℓVec cVec ↔
      WithLp.toLp 2 cVec ∈ ProperCone.fgSpan (dataMatrixCols Φ) :=
  (dataLP_bounded_iff_exists_nonneg_mulVec hℓ).trans
    (exists_isDataLPDualFeasible_iff_mem_fgSpan Φ cVec)

/-- Measure-integral specialization of Theorem 1 (Eq. (7)):
for a measure `c` on `Z`, the data-driven LP Eq. (6) with cost vector
`∫_Z φ(z) c(dz)` has a finite optimal value if and only if there exists `λ ∈ ℝ^N_+` such that
`∫_Z φ(z) c(dz) = Φ λ`. -/
theorem dataLP_bounded_of_measure_moment {Z : Type*} [MeasurableSpace Z]
    (c : Measure Z) (φ : Z → (Fin r → ℝ)) (γ : ℝ)
    (z zPlus : Fin N → Z) (ℓVec : Fin N → ℝ) (hℓ : ∀ i : Fin N, 0 ≤ ℓVec i) :
    IsDataLPBounded (dataMatrix φ γ z zPlus) ℓVec (featureMomentVec c φ) ↔
      ∃ lam : Fin N → ℝ, (∀ i : Fin N, 0 ≤ lam i) ∧
        dataMatrix φ γ z zPlus *ᵥ lam = featureMomentVec c φ :=
  dataLP_bounded_iff_exists_nonneg_mulVec hℓ

end MainTheorem

end Papers.arxiv_2608_24709
