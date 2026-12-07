module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirpasha Hedayat, Laura Balzano, Karthik
   Duraisamy, "In-context learning from self-generated trajectories for adaptive model
   reduction", arXiv:2607.02937 (v3), https://arxiv.org/abs/2607.02937. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02937.Diagnostics

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Alternative Fixed-Rank Updates and Slot-Angle Analysis

This module formalizes Appendix C (`\label{app:alternative_updates}` and
`\label{tab:supp_alternative_updates}`), analyzing three alternative fixed-rank update rules for
absorbing an out-of-span correction `q_corr` into a rank-`r` basis alongside the slot angle
`\theta_{\mathrm{slot}}`, using standard Lean axioms only.

## Main declarations

* `Papers.«arxiv-2607.02937».rankOneInterpUpdate`: rank-one interpolation update
  `Φ⁺_raw = Φ₀ + (r αᵀ) / (αᵀ α)`, with exact interpolation `Φ⁺_raw *ᵥ α = q_corr`, exact span
  inclusion (`e_corr = 0`), exact Gram matrix `I + (ρ² / (αᵀ α)²) α αᵀ`, and non-orthonormality
  obstruction whenever `α ≠ 0` and `ρ > 0`.
* `Papers.«arxiv-2607.02937».slotAngle`, `Papers.«arxiv-2607.02937».slotAngle_eq_vecAngle`:
  modal slot angle `\theta_{\mathrm{slot}} = \arccos |(\phi_j^{\mathrm{pre}})^\top
  \phi_j^{\mathrm{post}}|` and its equivalence with `Submodule.vecAngle`.
* `Papers.«arxiv-2607.02937».greedyReplaceUpdate`: greedy residual replacement update, with
  column orthonormality, unit residual capture `χ_res = 1`, unit retained alignment `1`,
  orthogonal slot and plane angles `π / 2`, and exact correction error `|α_last|`.
* `Papers.«arxiv-2607.02937».optimalSlotRotationUpdate`: optimal one-slot rotation update, with
  column orthonormality (when `α_last² + ρ² > 0`), exact span inclusion / zero correction error
  (`e_corr = 0`), exact residual alignment / capture `ρ / √(α_last² + ρ²)`, and exact slot and
  plane angles `arccos(|α_last| / √(α_last² + ρ²))`.
* `Papers.«arxiv-2607.02937».witnessPhi0_alternativeUpdates_comparison`: concrete `3 × 2`
  intended-domain witness verifying the tradeoff across all three alternative updates.

## Source correspondence

This module corresponds to `draft.tex` (`arXiv:2607.02937v3`):
* Appendix C (`\label{app:alternative_updates}`) and Table `\label{tab:supp_alternative_updates}`:
  `rankOneInterpUpdate`, `slotAngle`, `greedyReplaceUpdate`, `optimalSlotRotationUpdate`, and
  their closed-form diagnostic identities.
-/

public section

namespace Papers.arxiv_2607_02937

open scoped Matrix InnerProductSpace

/-! ### 1. Rank-One Interpolation Update -/

section RankOneInterpolation

private lemma dotProduct_self_eq_zero_iff {n : ℕ} (v : Fin n → ℝ) :
    v ⬝ᵥ v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_self_nonneg (v i))).mp h
    ext i
    exact mul_self_eq_zero.mp (hall i (Finset.mem_univ i))
  · rintro rfl
    exact dotProduct_zero 0

/-- Rank-one interpolation update `Φ⁺_raw := Φ₀ + (r αᵀ) / (αᵀ α)` where `α = Φ₀ᵀ q_corr`
and `r = q_corr - Φ₀ α`. -/
noncomputable def rankOneInterpUpdate {N r : ℕ} (Phi₀ : Matrix (Fin N) (Fin r) ℝ)
    (qCorr : Fin N → ℝ) : Matrix (Fin N) (Fin r) ℝ :=
  let α := projCoeff Phi₀ qCorr
  let res := orthoResidual Phi₀ qCorr
  Phi₀ + (1 / (α ⬝ᵥ α)) • Matrix.vecMulVec res α

theorem rankOneInterpUpdate_def {N r : ℕ} (Phi₀ : Matrix (Fin N) (Fin r) ℝ)
    (qCorr : Fin N → ℝ) :
    rankOneInterpUpdate Phi₀ qCorr =
      let α := projCoeff Phi₀ qCorr
      let res := orthoResidual Phi₀ qCorr
      Phi₀ + (1 / (α ⬝ᵥ α)) • Matrix.vecMulVec res α := by rfl

@[simp, grind =]
theorem rankOneInterpUpdate_apply {N r : ℕ} (Phi₀ : Matrix (Fin N) (Fin r) ℝ)
    (qCorr : Fin N → ℝ) (i : Fin N) (j : Fin r) :
    rankOneInterpUpdate Phi₀ qCorr i j =
      Phi₀ i j +
        (1 / (projCoeff Phi₀ qCorr ⬝ᵥ projCoeff Phi₀ qCorr)) *
          (orthoResidual Phi₀ qCorr i * projCoeff Phi₀ qCorr j) := by
  simp only [rankOneInterpUpdate_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply]

/-- Exact interpolation property `Φ⁺_raw *ᵥ α = q_corr` whenever `α ≠ 0`. -/
theorem rankOneInterpUpdate_mulVec_projCoeff {N r : ℕ} (Phi₀ : Matrix (Fin N) (Fin r) ℝ)
    {qCorr : Fin N → ℝ} (hα : projCoeff Phi₀ qCorr ≠ 0) :
    rankOneInterpUpdate Phi₀ qCorr *ᵥ projCoeff Phi₀ qCorr = qCorr := by
  have hdot : projCoeff Phi₀ qCorr ⬝ᵥ projCoeff Phi₀ qCorr ≠ 0 :=
    mt (dotProduct_self_eq_zero_iff _).mp hα
  have hvmv :
      Matrix.vecMulVec (orthoResidual Phi₀ qCorr) (projCoeff Phi₀ qCorr) *ᵥ
        projCoeff Phi₀ qCorr =
      (projCoeff Phi₀ qCorr ⬝ᵥ projCoeff Phi₀ qCorr) • orthoResidual Phi₀ qCorr := by
    ext i
    simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [rankOneInterpUpdate_def]
  dsimp only
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, hvmv, smul_smul, one_div_mul_cancel hdot, one_smul,
    orthoResidual_def, add_sub_cancel]

/-- Exact span inclusion: `q_corr ∈ range (rankOneInterpUpdate Φ₀ q_corr)` when `α ≠ 0`. -/
theorem mem_range_rankOneInterpUpdate {N r : ℕ} (Phi₀ : Matrix (Fin N) (Fin r) ℝ)
    {qCorr : Fin N → ℝ} (hα : projCoeff Phi₀ qCorr ≠ 0) :
    qCorr ∈ LinearMap.range (rankOneInterpUpdate Phi₀ qCorr).mulVecLin :=
  ⟨projCoeff Phi₀ qCorr, rankOneInterpUpdate_mulVec_projCoeff Phi₀ hα⟩

/-- Consequently, the orthogonal projection residual of `q_corr` onto `span(Φ⁺_raw)` is zero. -/
theorem starProjection_orthogonal_rankOneInterpUpdate_eq_zero {N r : ℕ}
    (Phi₀ : Matrix (Fin N) (Fin r) ℝ) {qCorr : Fin N → ℝ}
    (hα : projCoeff Phi₀ qCorr ≠ 0) :
    (LinearMap.range (rankOneInterpUpdate Phi₀ qCorr).toEuclideanLin)ᗮ.starProjection
      (WithLp.toLp 2 qCorr) = 0 := by
  rw [Submodule.starProjection_orthogonal_val, sub_eq_zero, eq_comm,
    Submodule.starProjection_eq_self_iff]
  refine ⟨WithLp.toLp 2 (projCoeff Phi₀ qCorr), ?_⟩
  ext i
  exact congrFun (rankOneInterpUpdate_mulVec_projCoeff Phi₀ hα) i

/-- Any orthonormal-column basis `Q` spanning `range(rankOneInterpUpdate Φ₀ q_corr)` has zero
correction error (`e_corr = 0`) for `q_corr`. -/
theorem correctionError_orthonormal_span_rankOneInterpUpdate_eq_zero {N r r' : ℕ}
    (Phi₀ : Matrix (Fin N) (Fin r) ℝ) {qCorr : Fin N → ℝ}
    (hα : projCoeff Phi₀ qCorr ≠ 0)
    {Q : Matrix (Fin N) (Fin r') ℝ} (hQ : Q.IsOrthonormalCols)
    (hspan : LinearMap.range Q.toEuclideanLin =
      LinearMap.range (rankOneInterpUpdate Phi₀ qCorr).toEuclideanLin) :
    correctionError Q qCorr = 0 := by
  rw [correctionError_eq_zero_iff_mem_range hQ]
  have hmem : WithLp.toLp 2 qCorr ∈ LinearMap.range Q.toEuclideanLin := by
    rw [hspan]
    refine ⟨WithLp.toLp 2 (projCoeff Phi₀ qCorr), ?_⟩
    ext i
    exact congrFun (rankOneInterpUpdate_mulVec_projCoeff Phi₀ hα) i
  rcases hmem with ⟨a, ha⟩
  exact ⟨a.ofLp, funext fun i ↦ congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v.ofLp i) ha⟩

/-- Exact Gram matrix of the raw rank-one interpolation update:
`(Φ⁺_raw)ᵀ * Φ⁺_raw = I + (ρ² / (αᵀ α)²) α αᵀ`. -/
theorem transpose_mul_self_rankOneInterpUpdate {N r : ℕ}
    {Phi₀ : Matrix (Fin N) (Fin r) ℝ} (hPhi : Phi₀.IsOrthonormalCols) (qCorr : Fin N → ℝ) :
    (rankOneInterpUpdate Phi₀ qCorr)ᵀ * rankOneInterpUpdate Phi₀ qCorr =
      1 + (orthoResidualNorm Phi₀ qCorr ^ 2 /
          (projCoeff Phi₀ qCorr ⬝ᵥ projCoeff Phi₀ qCorr) ^ 2) •
        Matrix.vecMulVec (projCoeff Phi₀ qCorr) (projCoeff Phi₀ qCorr) := by
  have hPhi_res : Phi₀ᵀ *ᵥ orthoResidual Phi₀ qCorr = 0 :=
    transpose_mulVec_orthoResidual hPhi qCorr
  have hcross1 :
      Phi₀ᵀ * Matrix.vecMulVec (orthoResidual Phi₀ qCorr) (projCoeff Phi₀ qCorr) = 0 := by
    ext i j
    have hi : (Phi₀ᵀ *ᵥ orthoResidual Phi₀ qCorr) i = 0 := congrFun hPhi_res i
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply, ← mul_assoc,
      ← Finset.sum_mul, Matrix.zero_apply]
    rw [show ∑ x : Fin N, Phi₀ x i * orthoResidual Phi₀ qCorr x =
      (Phi₀ᵀ *ᵥ orthoResidual Phi₀ qCorr) i from rfl, hi, zero_mul]
  have hcross2 :
      (Matrix.vecMulVec (orthoResidual Phi₀ qCorr) (projCoeff Phi₀ qCorr))ᵀ * Phi₀ = 0 := by
    ext i j
    have hij := congrFun (congrFun hcross1 j) i
    simpa [Matrix.mul_apply, Matrix.vecMulVec_apply, mul_comm] using hij
  have houter :
      (Matrix.vecMulVec (orthoResidual Phi₀ qCorr) (projCoeff Phi₀ qCorr))ᵀ *
        Matrix.vecMulVec (orthoResidual Phi₀ qCorr) (projCoeff Phi₀ qCorr) =
      (orthoResidual Phi₀ qCorr ⬝ᵥ orthoResidual Phi₀ qCorr) •
        Matrix.vecMulVec (projCoeff Phi₀ qCorr) (projCoeff Phi₀ qCorr) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply,
      Matrix.smul_apply, smul_eq_mul, dotProduct]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [rankOneInterpUpdate_def]
  dsimp only
  rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.isOrthonormalCols_iff.mp hPhi, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, hcross1, hcross2, houter]
  simp only [smul_zero, zero_add, add_zero, smul_smul, ← sq_orthoResidualNorm]
  congr 2
  ring

/-- Non-orthonormality obstruction: when `α ≠ 0` and `ρ > 0`, `rankOneInterpUpdate` fails
to preserve orthonormal columns. -/
theorem not_isOrthonormalCols_rankOneInterpUpdate {N r : ℕ}
    {Phi₀ : Matrix (Fin N) (Fin r) ℝ} (hPhi : Phi₀.IsOrthonormalCols) {qCorr : Fin N → ℝ}
    (hα : projCoeff Phi₀ qCorr ≠ 0) (hρ : 0 < orthoResidualNorm Phi₀ qCorr) :
    ¬ (rankOneInterpUpdate Phi₀ qCorr).IsOrthonormalCols := by
  intro hOrtho
  have hdot_ne : projCoeff Phi₀ qCorr ⬝ᵥ projCoeff Phi₀ qCorr ≠ 0 :=
    mt (dotProduct_self_eq_zero_iff _).mp hα
  have hgram := Matrix.isOrthonormalCols_iff.mp hOrtho
  rw [transpose_mul_self_rankOneInterpUpdate hPhi qCorr] at hgram
  have hzero : (orthoResidualNorm Phi₀ qCorr ^ 2 /
      (projCoeff Phi₀ qCorr ⬝ᵥ projCoeff Phi₀ qCorr) ^ 2) •
      Matrix.vecMulVec (projCoeff Phi₀ qCorr) (projCoeff Phi₀ qCorr) = 0 := by
    simpa using sub_eq_zero.mpr hgram
  have htr := congrArg Matrix.trace hzero
  simp only [Matrix.trace_smul, Matrix.trace_zero, smul_eq_mul, mul_eq_zero] at htr
  rcases htr with hdiv | hdot
  · exact (div_pos (sq_pos_of_pos hρ) (sq_pos_of_ne_zero hdot_ne)).ne' hdiv
  · have hsum : (Matrix.vecMulVec (projCoeff Phi₀ qCorr) (projCoeff Phi₀ qCorr)).trace =
        projCoeff Phi₀ qCorr ⬝ᵥ projCoeff Phi₀ qCorr := rfl
    exact hdot_ne (hsum ▸ hdot)

end RankOneInterpolation

/-! ### 2. Modal Slot Angle and Equivalence with `Submodule.vecAngle` -/

section SlotAngle

/-- Slot angle `θ_slot := arccos |(φ_j^{pre})ᵀ φ_j^{post}|` measuring reorientation of
slot `j`. -/
noncomputable def slotAngle {N r : ℕ} (PhiPre PhiPost : Matrix (Fin N) (Fin r) ℝ)
    (j : Fin r) : ℝ :=
  Real.arccos |((fun i ↦ PhiPre i j) ⬝ᵥ (fun i ↦ PhiPost i j))|

theorem slotAngle_def {N r : ℕ} (PhiPre PhiPost : Matrix (Fin N) (Fin r) ℝ) (j : Fin r) :
    slotAngle PhiPre PhiPost j =
      Real.arccos |((fun i ↦ PhiPre i j) ⬝ᵥ (fun i ↦ PhiPost i j))| := by rfl

theorem slotAngle_comm {N r : ℕ} (PhiPre PhiPost : Matrix (Fin N) (Fin r) ℝ) (j : Fin r) :
    slotAngle PhiPre PhiPost j = slotAngle PhiPost PhiPre j := by
  rw [slotAngle_def, slotAngle_def, dotProduct_comm]

theorem slotAngle_nonneg {N r : ℕ} (PhiPre PhiPost : Matrix (Fin N) (Fin r) ℝ) (j : Fin r) :
    0 ≤ slotAngle PhiPre PhiPost j :=
  Real.arccos_nonneg _

theorem slotAngle_le_pi_div_two {N r : ℕ} (PhiPre PhiPost : Matrix (Fin N) (Fin r) ℝ)
    (j : Fin r) : slotAngle PhiPre PhiPost j ≤ Real.pi / 2 := by
  rw [slotAngle_def]
  calc Real.arccos |((fun i ↦ PhiPre i j) ⬝ᵥ (fun i ↦ PhiPost i j))| ≤ Real.arccos 0 :=
        Real.arccos_le_arccos (abs_nonneg _)
    _ = Real.pi / 2 := Real.arccos_zero

theorem slotAngle_self {N r : ℕ} {Phi : Matrix (Fin N) (Fin r) ℝ} (hPhi : Phi.IsOrthonormalCols)
    (j : Fin r) : slotAngle Phi Phi j = 0 := by
  have hjj : (fun i ↦ Phi i j) ⬝ᵥ (fun i ↦ Phi i j) = 1 := by
    simpa [Matrix.mul_apply, dotProduct] using
      congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hPhi) j) j
  rw [slotAngle_def, hjj, abs_one, Real.arccos_one]

/-- For orthonormal-column `Φ_pre` and `Φ_post`, `slotAngle` coincides with `Submodule.vecAngle`
between the `j`-th columns of `Φ_pre` and `Φ_post`. -/
theorem slotAngle_eq_vecAngle {N r : ℕ} {PhiPre PhiPost : Matrix (Fin N) (Fin r) ℝ}
    (hPre : PhiPre.IsOrthonormalCols) (hPost : PhiPost.IsOrthonormalCols) (j : Fin r) :
    slotAngle PhiPre PhiPost j =
      Submodule.vecAngle ℝ (WithLp.toLp 2 (fun i ↦ PhiPre i j))
        (WithLp.toLp 2 (fun i ↦ PhiPost i j)) := by
  rw [← basisColVec_def PhiPre j, ← basisColVec_def PhiPost j]
  set u := basisColVec PhiPre j
  set v := basisColVec PhiPost j
  have hu : ‖u‖ = 1 := (orthonormal_basisColVec hPre).1 j
  have hv : ‖v‖ = 1 := (orthonormal_basisColVec hPost).1 j
  have hu0 : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu; exact zero_ne_one hu
  have hv0 : v ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv; exact zero_ne_one hv
  have huv_le : |⟪u, v⟫_ℝ| ≤ 1 := by
    calc |⟪u, v⟫_ℝ| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
      _ = 1 := by rw [hu, hv, mul_one]
  have hproj : (Submodule.span ℝ {v}).starProjection u = ⟪v, u⟫_ℝ • v := by
    let K := Submodule.span ℝ ({v} : Set (EuclideanSpace ℝ (Fin N)))
    have hmem1 : ⟪v, u⟫_ℝ • v ∈ K := Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have hmem2 : u - ⟪v, u⟫_ℝ • v ∈ Kᗮ := by
      rw [Submodule.mem_orthogonal]
      intro z hz
      rw [Submodule.mem_span_singleton] at hz
      rcases hz with ⟨c, rfl⟩
      rw [inner_sub_right, inner_smul_left, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, hv, real_inner_comm u v]
      simp only [conj_trivial]
      ring
    have hsum :=
      Submodule.starProjection_add_starProjection_orthogonal (K := K) (u - ⟪v, u⟫_ℝ • v)
    rw [Submodule.starProjection_eq_self_iff.mpr hmem2] at hsum
    have hz0 : K.starProjection (u - ⟪v, u⟫_ℝ • v) = 0 := by
      simpa using sub_eq_zero.mpr hsum
    have hsplit : u = ⟪v, u⟫_ℝ • v + (u - ⟪v, u⟫_ℝ • v) := by abel
    conv_lhs => rw [hsplit]
    rw [map_add, Submodule.starProjection_eq_self_iff.mpr hmem1, hz0, add_zero]
  have hsin_vec : Real.sin (Submodule.vecAngle ℝ u v) = Real.sqrt (1 - ⟪u, v⟫_ℝ ^ 2) := by
    rw [Submodule.sin_vecAngle_eq ℝ hu0 hv0, hu, div_one, hproj]
    refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1 ?_
    rw [Real.sq_sqrt (sub_nonneg.mpr (sq_le_one_iff_abs_le_one _ |>.mpr huv_le)),
      ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, hv, real_inner_comm v u]
    simp only [conj_trivial]
    ring
  have hsin_slot : Real.sin (slotAngle PhiPre PhiPost j) = Real.sqrt (1 - ⟪u, v⟫_ℝ ^ 2) := by
    have hdot : ⟪u, v⟫_ℝ = (fun i ↦ PhiPre i j) ⬝ᵥ (fun i ↦ PhiPost i j) := by
      rw [inner_basisColVec]
      rfl
    rw [slotAngle_def, Real.sin_arccos, sq_abs, hdot]
  have hslot_le := slotAngle_le_pi_div_two PhiPre PhiPost j
  have hslot_ge := slotAngle_nonneg PhiPre PhiPost j
  have hvec_le := Submodule.vecAngle_le_pi_div_two ℝ u v
  have hvec_ge := Submodule.vecAngle_nonneg ℝ u v
  have harc := congrArg Real.arcsin (hsin_slot.trans hsin_vec.symm)
  rwa [Real.arcsin_sin (by linarith [Real.pi_pos]) hslot_le,
    Real.arcsin_sin (by linarith [Real.pi_pos]) hvec_le] at harc

end SlotAngle

/-! ### 3. Greedy Residual Replacement Update -/

section GreedyResidualReplacement

/-- Greedy residual replacement update keeping columns `0..r-1` of `Φ₀` and replacing the weak
last slot `Fin.last r` with `r̂`. -/
def greedyReplaceUpdate {N r : ℕ} (Phi₀ : Matrix (Fin N) (Fin (r + 1)) ℝ)
    (rHat : Fin N → ℝ) : Matrix (Fin N) (Fin (r + 1)) ℝ :=
  Matrix.of fun i j ↦ if j = Fin.last r then rHat i else Phi₀ i j

theorem greedyReplaceUpdate_def {N r : ℕ} (Phi₀ : Matrix (Fin N) (Fin (r + 1)) ℝ)
    (rHat : Fin N → ℝ) :
    greedyReplaceUpdate Phi₀ rHat =
      Matrix.of fun i j ↦ if j = Fin.last r then rHat i else Phi₀ i j := by rfl

@[simp, grind =]
theorem greedyReplaceUpdate_apply_castSucc {N r : ℕ}
    (Phi₀ : Matrix (Fin N) (Fin (r + 1)) ℝ) (rHat : Fin N → ℝ) (i : Fin N) (j : Fin r) :
    greedyReplaceUpdate Phi₀ rHat i j.castSucc = Phi₀ i j.castSucc := by
  simp [greedyReplaceUpdate_def, Fin.castSucc_ne_last]

@[simp, grind =]
theorem greedyReplaceUpdate_apply_last {N r : ℕ}
    (Phi₀ : Matrix (Fin N) (Fin (r + 1)) ℝ) (rHat : Fin N → ℝ) (i : Fin N) :
    greedyReplaceUpdate Phi₀ rHat i (Fin.last r) = rHat i := by
  simp [greedyReplaceUpdate_def]

theorem greedyReplaceUpdate_eq_augmentedBasis {N r : ℕ}
    (Phi₀ : Matrix (Fin N) (Fin (r + 1)) ℝ) (rHat : Fin N → ℝ) :
    greedyReplaceUpdate Phi₀ rHat = augmentedBasis (leftTruncCols Phi₀) rHat := by
  ext i j
  induction j using Fin.lastCases with
  | last => simp
  | cast j => simp

/-- Greedy residual replacement preserves `IsOrthonormalCols` whenever `Φ₀` is orthonormal,
`Φ₀ᵀ *ᵥ r̂ = 0`, and `r̂ ⬝ᵥ r̂ = 1`. -/
theorem isOrthonormalCols_greedyReplaceUpdate {N r : ℕ}
    {Phi₀ : Matrix (Fin N) (Fin (r + 1)) ℝ} (hPhi : Phi₀.IsOrthonormalCols)
    {rHat : Fin N → ℝ} (hOrtho : Phi₀ᵀ *ᵥ rHat = 0) (hUnit : rHat ⬝ᵥ rHat = 1) :
    (greedyReplaceUpdate Phi₀ rHat).IsOrthonormalCols := by
  rw [greedyReplaceUpdate_eq_augmentedBasis]
  have hLeft : (leftTruncCols Phi₀).IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext i j
    have hij := congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hPhi) i.castSucc) j.castSucc
    simpa [Matrix.mul_apply, Matrix.one_apply, Fin.castSucc_inj] using hij
  have hLeftOrtho : (leftTruncCols Phi₀)ᵀ *ᵥ rHat = 0 := by
    ext j
    simpa [Matrix.mulVec, dotProduct, leftTruncCols_apply] using congrFun hOrtho j.castSucc
  exact isOrthonormalCols_augmentedBasis hLeft hLeftOrtho hUnit

/-- Greedy replacement achieves unit residual capture `χ_res = 1`. -/
theorem residualCapture_greedyReplaceUpdate {N r : ℕ}
    (Phi₀ : Matrix (Fin N) (Fin (r + 1)) ℝ)
    {rHat : Fin N → ℝ} (hOrtho : Phi₀ᵀ *ᵥ rHat = 0) (hUnit : rHat ⬝ᵥ rHat = 1) :
    residualCapture (greedyReplaceUpdate Phi₀ rHat) rHat = 1 := by
  rw [residualCapture_def]
  have hvec : (greedyReplaceUpdate Phi₀ rHat)ᵀ *ᵥ rHat = Pi.single (Fin.last r) (1 : ℝ) := by
    ext j
    induction j using Fin.lastCases with
    | last => simpa [Matrix.mulVec, dotProduct] using hUnit
    | cast j =>
      have hj := congrFun hOrtho j.castSucc
      simpa [Matrix.mulVec, dotProduct, Fin.castSucc_ne_last] using hj
  rw [hvec, dotProduct, Finset.sum_eq_single (Fin.last r)]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Greedy replacement achieves unit retained alignment `1`. -/
theorem retainedAlignment_greedyReplaceUpdate {N r : ℕ}
    (Phi₀ : Matrix (Fin N) (Fin (r + 1)) ℝ)
    {rHat : Fin N → ℝ} (hOrtho : Phi₀ᵀ *ᵥ rHat = 0) (hUnit : rHat ⬝ᵥ rHat = 1) :
    retainedAlignment (greedyReplaceUpdate Phi₀ rHat) rHat = 1 := by
  refine le_antisymm ?_ ?_
  · rw [retainedAlignment_le_iff zero_le_one]
    intro j
    induction j using Fin.lastCases with
    | last =>
      have hdot : (fun i ↦ greedyReplaceUpdate Phi₀ rHat i (Fin.last r)) ⬝ᵥ rHat = 1 := by
        simpa using hUnit
      rw [hdot, abs_one]
    | cast j =>
      have hj : (fun i ↦ greedyReplaceUpdate Phi₀ rHat i j.castSucc) ⬝ᵥ rHat = 0 := by
        simpa [Matrix.mulVec, dotProduct] using congrFun hOrtho j.castSucc
      rw [hj, abs_zero]
      exact zero_le_one
  · have hlast : |(fun i ↦ greedyReplaceUpdate Phi₀ rHat i (Fin.last r)) ⬝ᵥ rHat| = 1 := by
      simp [hUnit]
    rw [← hlast]
    exact abs_col_dotProduct_le_retainedAlignment (greedyReplaceUpdate Phi₀ rHat) rHat
      (Fin.last r)

/-- Kept modes `j.castSucc` have zero slot angle under greedy replacement. -/
theorem slotAngle_greedyReplaceUpdate_castSucc {N r : ℕ}
    {Phi₀ : Matrix (Fin N) (Fin (r + 1)) ℝ} (hPhi : Phi₀.IsOrthonormalCols)
    (rHat : Fin N → ℝ) (j : Fin r) :
    slotAngle Phi₀ (greedyReplaceUpdate Phi₀ rHat) j.castSucc = 0 := by
  have hjj : (fun i ↦ Phi₀ i j.castSucc) ⬝ᵥ (fun i ↦ Phi₀ i j.castSucc) = 1 := by
    simpa [Matrix.mul_apply, dotProduct] using
      congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hPhi) j.castSucc) j.castSucc
  simp [slotAngle_def, hjj]

/-- Replaced weak slot `Fin.last r` rotates by `π / 2` under greedy replacement. -/
theorem slotAngle_greedyReplaceUpdate {N r : ℕ} (Phi₀ : Matrix (Fin N) (Fin (r + 1)) ℝ)
    {rHat : Fin N → ℝ} (hOrtho : Phi₀ᵀ *ᵥ rHat = 0) :
    slotAngle Phi₀ (greedyReplaceUpdate Phi₀ rHat) (Fin.last r) = Real.pi / 2 := by
  have hlast : (fun i ↦ Phi₀ i (Fin.last r)) ⬝ᵥ
      (fun i ↦ greedyReplaceUpdate Phi₀ rHat i (Fin.last r)) = 0 := by
    simpa [Matrix.mulVec, dotProduct] using congrFun hOrtho (Fin.last r)
  rw [slotAngle_def, hlast, abs_zero, Real.arccos_zero]

/-- Greedy replacement produces maximum subspace motion `d_subspace = 1`. -/
theorem subspaceMotionDiag_greedyReplaceUpdate {N r : ℕ}
    {Phi₀ : Matrix (Fin N) (Fin (r + 1)) ℝ} (hPhi : Phi₀.IsOrthonormalCols)
    {rHat : Fin N → ℝ} (hOrtho : Phi₀ᵀ *ᵥ rHat = 0) :
    subspaceMotionDiag Phi₀ (greedyReplaceUpdate Phi₀ rHat) = 1 := by
  let u := basisColVec Phi₀ (Fin.last r)
  have hu_mem : u ∈ LinearMap.range Phi₀.toEuclideanLin := by
    rw [← span_basisColVec_eq_range]
    exact Submodule.subset_span ⟨_, rfl⟩
  have hu_norm : ‖u‖ = 1 := (orthonormal_basisColVec hPhi).1 (Fin.last r)
  have hu_orth : u ∈ (LinearMap.range (greedyReplaceUpdate Phi₀ rHat).toEuclideanLin)ᗮ := by
    rw [← span_basisColVec_eq_range, Submodule.mem_orthogonal]
    rintro w hw
    induction hw using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨j, rfl⟩
      rw [inner_basisColVec]
      induction j using Fin.lastCases with
      | last =>
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using
          congrFun hOrtho (Fin.last r)
      | cast j =>
        have hcol := congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hPhi) (Fin.last r))
          j.castSucc
        simpa [Matrix.mul_apply, Matrix.one_apply, (Fin.castSucc_ne_last (i := j)).symm,
          mul_comm] using hcol
    | zero => exact inner_zero_left _
    | add _ _ _ _ h1 h2 => rw [inner_add_left, h1, h2, add_zero]
    | smul _ _ _ h1 => rw [inner_smul_left, conj_trivial, h1, mul_zero]
  have hproj :
      (LinearMap.range (greedyReplaceUpdate Phi₀ rHat).toEuclideanLin)ᗮ.starProjection u = u :=
    Submodule.starProjection_eq_self_iff.mpr hu_orth
  have hge := (Submodule.directedProjectionGap_le_iff
    (LinearMap.range Phi₀.toEuclideanLin)
    (LinearMap.range (greedyReplaceUpdate Phi₀ rHat).toEuclideanLin)
    (Submodule.directedProjectionGap_nonneg _ _)).1 le_rfl u hu_mem
  rw [hproj, hu_norm, mul_one, ← subspaceMotionDiag_def] at hge
  exact le_antisymm (subspaceMotionDiag_le_one _ _) hge

/-- Greedy replacement produces orthogonal plane-change angle `θ_plane = π / 2`. -/
theorem planeChangeAngle_greedyReplaceUpdate {N r : ℕ}
    {Phi₀ : Matrix (Fin N) (Fin (r + 1)) ℝ} (hPhi : Phi₀.IsOrthonormalCols)
    {rHat : Fin N → ℝ} (hOrtho : Phi₀ᵀ *ᵥ rHat = 0) (hUnit : rHat ⬝ᵥ rHat = 1) :
    planeChangeAngle Phi₀ (greedyReplaceUpdate Phi₀ rHat) = Real.pi / 2 := by
  have hPost := isOrthonormalCols_greedyReplaceUpdate hPhi hOrtho hUnit
  rw [planeChangeAngle_eq_arcsin_directedProjectionGap hPhi hPost, ← subspaceMotionDiag_def,
    subspaceMotionDiag_greedyReplaceUpdate hPhi hOrtho, Real.arcsin_one]

/-- Exact correction error `|α_last|` for greedy residual replacement on an orthonormal-column
basis `Φ₀`. -/
theorem correctionError_greedyReplaceUpdate {N r : ℕ}
    {Phi₀ : Matrix (Fin N) (Fin (r + 1)) ℝ} (hPhi : Phi₀.IsOrthonormalCols)
    (qCorr : Fin N → ℝ) :
    correctionError (greedyReplaceUpdate Phi₀ (unitResidualDir Phi₀ qCorr)) qCorr =
      |projCoeff Phi₀ qCorr (Fin.last r)| := by
  set rHat := unitResidualDir Phi₀ qCorr
  set PhiPost := greedyReplaceUpdate Phi₀ rHat
  have hPhi_rHat : Phi₀ᵀ *ᵥ rHat = 0 := transpose_mulVec_unitResidualDir hPhi qCorr
  have hcast_coeff : ∀ j : Fin r,
      (PhiPostᵀ *ᵥ qCorr) j.castSucc = projCoeff Phi₀ qCorr j.castSucc := fun j ↦ by
    simp [PhiPost, Matrix.mulVec, dotProduct, projCoeff_apply]
  have hlast_smul : ((PhiPostᵀ *ᵥ qCorr) (Fin.last r)) • rHat = orthoResidual Phi₀ qCorr := by
    have hlast_dot : (PhiPostᵀ *ᵥ qCorr) (Fin.last r) = rHat ⬝ᵥ qCorr := by
      simp [PhiPost, Matrix.mulVec, dotProduct]
    rw [hlast_dot]
    by_cases hpos : 0 < orthoResidualNorm Phi₀ qCorr
    · have hrHat_unit : rHat ⬝ᵥ rHat = 1 := dotProduct_unitResidualDir_self hpos
      have hq : qCorr = Phi₀ *ᵥ projCoeff Phi₀ qCorr + orthoResidualNorm Phi₀ qCorr • rHat :=
        (mulVec_projCoeff_add_smul_unitResidualDir Phi₀ hpos).symm
      have horth_term : rHat ⬝ᵥ (Phi₀ *ᵥ projCoeff Phi₀ qCorr) = 0 := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPhi_rHat, zero_dotProduct]
      have hval : rHat ⬝ᵥ qCorr = orthoResidualNorm Phi₀ qCorr := by
        conv_lhs => rw [hq]
        rw [dotProduct_add, horth_term, zero_add, dotProduct_smul, hrHat_unit, smul_eq_mul,
          mul_one]
      rw [hval]
      dsimp only [rHat]
      rw [unitResidualDir_def, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    · have h0 : orthoResidualNorm Phi₀ qCorr = 0 :=
        le_antisymm (not_lt.mp hpos) (orthoResidualNorm_nonneg Phi₀ qCorr)
      have hres0 : orthoResidual Phi₀ qCorr = 0 := (orthoResidualNorm_eq_zero_iff Phi₀ qCorr).mp h0
      have hrHat0 : rHat = 0 := by simp [rHat, unitResidualDir_def, hres0]
      rw [hrHat0, hres0, smul_zero]
  have hres_eq : orthoResidual PhiPost qCorr =
      projCoeff Phi₀ qCorr (Fin.last r) • (fun i ↦ Phi₀ i (Fin.last r)) := by
    ext i
    rw [orthoResidual_apply, projCoeff_def]
    have hpost_i :
        (PhiPost *ᵥ (PhiPostᵀ *ᵥ qCorr)) i =
          (∑ j : Fin r, Phi₀ i j.castSucc * projCoeff Phi₀ qCorr j.castSucc) +
            orthoResidual Phi₀ qCorr i := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
      simp only [PhiPost, greedyReplaceUpdate_apply_castSucc, greedyReplaceUpdate_apply_last,
        hcast_coeff]
      have hli := congrFun hlast_smul i
      simp only [Pi.smul_apply, smul_eq_mul] at hli
      linarith
    have hphi_i :
        (Phi₀ *ᵥ projCoeff Phi₀ qCorr) i =
          (∑ j : Fin r, Phi₀ i j.castSucc * projCoeff Phi₀ qCorr j.castSucc) +
            Phi₀ i (Fin.last r) * projCoeff Phi₀ qCorr (Fin.last r) := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
    have hres_i : orthoResidual Phi₀ qCorr i = qCorr i - (Phi₀ *ᵥ projCoeff Phi₀ qCorr) i :=
      orthoResidual_apply Phi₀ qCorr i
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith
  have hcol_unit : (fun i ↦ Phi₀ i (Fin.last r)) ⬝ᵥ (fun i ↦ Phi₀ i (Fin.last r)) = 1 := by
    simpa [Matrix.mul_apply, dotProduct] using
      congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hPhi) (Fin.last r)) (Fin.last r)
  rw [correctionError_def, orthoResidualNorm_def, hres_eq, dotProduct_smul, smul_dotProduct,
    hcol_unit, smul_eq_mul, smul_eq_mul, mul_one, ← sq, Real.sqrt_sq_eq_abs]

end GreedyResidualReplacement

/-! ### 4. Optimal One-Slot Rotation Update -/

section OptimalSlotRotation

/-- Optimal one-slot rotation update keeping columns `0..r-1` of `Φ₀` and rotating slot
`Fin.last r` to `(α_last φ_last + r) / √(α_last² + ρ²)`. -/
noncomputable def optimalSlotRotationUpdate {N r : ℕ}
    (Phi₀ : Matrix (Fin N) (Fin (r + 1)) ℝ) (qCorr : Fin N → ℝ) :
    Matrix (Fin N) (Fin (r + 1)) ℝ :=
  let αLast := projCoeff Phi₀ qCorr (Fin.last r)
  let res := orthoResidual Phi₀ qCorr
  let ρ := orthoResidualNorm Phi₀ qCorr
  let denom := Real.sqrt (αLast ^ 2 + ρ ^ 2)
  let φOpt : Fin N → ℝ := denom⁻¹ • (αLast • (fun i ↦ Phi₀ i (Fin.last r)) + res)
  Matrix.of fun i j ↦ if j = Fin.last r then φOpt i else Phi₀ i j

theorem optimalSlotRotationUpdate_def {N r : ℕ}
    (Phi₀ : Matrix (Fin N) (Fin (r + 1)) ℝ) (qCorr : Fin N → ℝ) :
    optimalSlotRotationUpdate Phi₀ qCorr =
      let αLast := projCoeff Phi₀ qCorr (Fin.last r)
      let res := orthoResidual Phi₀ qCorr
      let ρ := orthoResidualNorm Phi₀ qCorr
      let denom := Real.sqrt (αLast ^ 2 + ρ ^ 2)
      let φOpt : Fin N → ℝ := denom⁻¹ • (αLast • (fun i ↦ Phi₀ i (Fin.last r)) + res)
      Matrix.of fun i j ↦ if j = Fin.last r then φOpt i else Phi₀ i j := by rfl

@[simp, grind =]
theorem optimalSlotRotationUpdate_apply_castSucc {N r : ℕ}
    (Phi₀ : Matrix (Fin N) (Fin (r + 1)) ℝ) (qCorr : Fin N → ℝ) (i : Fin N) (j : Fin r) :
    optimalSlotRotationUpdate Phi₀ qCorr i j.castSucc = Phi₀ i j.castSucc := by
  simp [optimalSlotRotationUpdate_def, Fin.castSucc_ne_last]

@[simp, grind =]
theorem optimalSlotRotationUpdate_apply_last {N r : ℕ}
    (Phi₀ : Matrix (Fin N) (Fin (r + 1)) ℝ) (qCorr : Fin N → ℝ) (i : Fin N) :
    optimalSlotRotationUpdate Phi₀ qCorr i (Fin.last r) =
      (Real.sqrt (projCoeff Phi₀ qCorr (Fin.last r) ^ 2 + orthoResidualNorm Phi₀ qCorr ^ 2))⁻¹ *
        (projCoeff Phi₀ qCorr (Fin.last r) * Phi₀ i (Fin.last r) +
          orthoResidual Phi₀ qCorr i) := by
  simp [optimalSlotRotationUpdate_def]

/-- Exact reduced coordinates reconstructing `q_corr` in
`optimalSlotRotationUpdate Φ₀ q_corr`. -/
noncomputable def optimalSlotCoord {N r : ℕ}
    (Phi₀ : Matrix (Fin N) (Fin (r + 1)) ℝ) (qCorr : Fin N → ℝ) : Fin (r + 1) → ℝ :=
  fun j ↦
    if j = Fin.last r then
      Real.sqrt (projCoeff Phi₀ qCorr (Fin.last r) ^ 2 + orthoResidualNorm Phi₀ qCorr ^ 2)
    else
      projCoeff Phi₀ qCorr j

theorem optimalSlotCoord_def {N r : ℕ}
    (Phi₀ : Matrix (Fin N) (Fin (r + 1)) ℝ) (qCorr : Fin N → ℝ) :
    optimalSlotCoord Phi₀ qCorr =
      fun j ↦
        if j = Fin.last r then
          Real.sqrt (projCoeff Phi₀ qCorr (Fin.last r) ^ 2 + orthoResidualNorm Phi₀ qCorr ^ 2)
        else
          projCoeff Phi₀ qCorr j := by rfl

@[simp, grind =]
theorem optimalSlotCoord_apply_castSucc {N r : ℕ}
    (Phi₀ : Matrix (Fin N) (Fin (r + 1)) ℝ) (qCorr : Fin N → ℝ) (j : Fin r) :
    optimalSlotCoord Phi₀ qCorr j.castSucc = projCoeff Phi₀ qCorr j.castSucc := by
  simp [optimalSlotCoord_def, Fin.castSucc_ne_last]

@[simp, grind =]
theorem optimalSlotCoord_apply_last {N r : ℕ}
    (Phi₀ : Matrix (Fin N) (Fin (r + 1)) ℝ) (qCorr : Fin N → ℝ) :
    optimalSlotCoord Phi₀ qCorr (Fin.last r) =
      Real.sqrt (projCoeff Phi₀ qCorr (Fin.last r) ^ 2 + orthoResidualNorm Phi₀ qCorr ^ 2) := by
  simp [optimalSlotCoord_def]

private lemma optimalSlotVec_eq_smul {N r : ℕ}
    (Phi₀ : Matrix (Fin N) (Fin (r + 1)) ℝ) (qCorr : Fin N → ℝ) :
    (fun i ↦ optimalSlotRotationUpdate Phi₀ qCorr i (Fin.last r)) =
      (Real.sqrt (projCoeff Phi₀ qCorr (Fin.last r) ^ 2 +
        orthoResidualNorm Phi₀ qCorr ^ 2))⁻¹ •
        (projCoeff Phi₀ qCorr (Fin.last r) • (fun i ↦ Phi₀ i (Fin.last r)) +
          orthoResidual Phi₀ qCorr) := by
  ext i
  simp [optimalSlotRotationUpdate_apply_last]

private lemma col_dot_orthoResidual {N r : ℕ}
    {Phi₀ : Matrix (Fin N) (Fin r) ℝ} (hPhi : Phi₀.IsOrthonormalCols)
    (qCorr : Fin N → ℝ) (k : Fin r) :
    (fun i ↦ Phi₀ i k) ⬝ᵥ orthoResidual Phi₀ qCorr = 0 := by
  change (Phi₀ᵀ *ᵥ orthoResidual Phi₀ qCorr) k = 0
  rw [transpose_mulVec_orthoResidual hPhi qCorr]
  rfl

private lemma col_castSucc_dot_optimalSlotVec {N r : ℕ}
    {Phi₀ : Matrix (Fin N) (Fin (r + 1)) ℝ} (hPhi : Phi₀.IsOrthonormalCols)
    (qCorr : Fin N → ℝ) (j : Fin r) :
    (fun i ↦ Phi₀ i j.castSucc) ⬝ᵥ
      (fun i ↦ optimalSlotRotationUpdate Phi₀ qCorr i (Fin.last r)) = 0 := by
  have hj_last : (fun i ↦ Phi₀ i j.castSucc) ⬝ᵥ (fun i ↦ Phi₀ i (Fin.last r)) = 0 := by
    simpa [Matrix.mul_apply, dotProduct, Fin.castSucc_ne_last] using
      congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hPhi) j.castSucc) (Fin.last r)
  have hj_res := col_dot_orthoResidual hPhi qCorr j.castSucc
  rw [optimalSlotVec_eq_smul, dotProduct_smul, dotProduct_add, dotProduct_smul, hj_last, hj_res,
    smul_zero, add_zero, smul_zero]

/-- Optimal one-slot rotation preserves `IsOrthonormalCols` whenever `α_last² + ρ² > 0`. -/
theorem isOrthonormalCols_optimalSlotRotationUpdate {N r : ℕ}
    {Phi₀ : Matrix (Fin N) (Fin (r + 1)) ℝ} (hPhi : Phi₀.IsOrthonormalCols)
    {qCorr : Fin N → ℝ}
    (hden : 0 < projCoeff Phi₀ qCorr (Fin.last r) ^ 2 + orthoResidualNorm Phi₀ qCorr ^ 2) :
    (optimalSlotRotationUpdate Phi₀ qCorr).IsOrthonormalCols := by
  have hlast_unit : (fun i ↦ Phi₀ i (Fin.last r)) ⬝ᵥ (fun i ↦ Phi₀ i (Fin.last r)) = 1 := by
    simpa [Matrix.mul_apply, dotProduct] using
      congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hPhi) (Fin.last r)) (Fin.last r)
  have hlast_res := col_dot_orthoResidual hPhi qCorr (Fin.last r)
  have hres_last : orthoResidual Phi₀ qCorr ⬝ᵥ (fun i ↦ Phi₀ i (Fin.last r)) = 0 := by
    rw [dotProduct_comm, hlast_res]
  have hunit :
      (fun i ↦ optimalSlotRotationUpdate Phi₀ qCorr i (Fin.last r)) ⬝ᵥ
        (fun i ↦ optimalSlotRotationUpdate Phi₀ qCorr i (Fin.last r)) = 1 := by
    rw [optimalSlotVec_eq_smul, smul_dotProduct, dotProduct_smul, add_dotProduct, dotProduct_add,
      dotProduct_add, smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
      hlast_unit, hlast_res, hres_last, ← sq_orthoResidualNorm]
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
    set s2 := projCoeff Phi₀ qCorr (Fin.last r) ^ 2 + orthoResidualNorm Phi₀ qCorr ^ 2
    have hsq : Real.sqrt s2 ^ 2 = s2 := Real.sq_sqrt hden.le
    have hne : Real.sqrt s2 ≠ 0 := (Real.sqrt_pos.mpr hden).ne'
    have hmul :
        projCoeff Phi₀ qCorr (Fin.last r) * projCoeff Phi₀ qCorr (Fin.last r) +
          orthoResidualNorm Phi₀ qCorr ^ 2 = Real.sqrt s2 ^ 2 := by
      rw [hsq, ← sq]
    rw [hmul]
    field_simp
  rw [Matrix.isOrthonormalCols_iff]
  ext a b
  induction a using Fin.lastCases with
  | last =>
    induction b using Fin.lastCases with
    | last => simpa [Matrix.mul_apply, dotProduct] using hunit
    | cast j =>
      have hj := col_castSucc_dot_optimalSlotVec hPhi qCorr j
      rw [dotProduct_comm] at hj
      simpa [Matrix.mul_apply, dotProduct, Matrix.one_apply,
        (Fin.castSucc_ne_last (i := j)).symm] using hj
  | cast i =>
    induction b using Fin.lastCases with
    | last =>
      have hi := col_castSucc_dot_optimalSlotVec hPhi qCorr i
      simpa [Matrix.mul_apply, dotProduct, Matrix.one_apply, Fin.castSucc_ne_last] using hi
    | cast j =>
      have hij :=
        congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hPhi) i.castSucc) j.castSucc
      simpa [Matrix.mul_apply, Matrix.one_apply, Fin.castSucc_inj] using hij

/-- Exact reconstruction `optimalSlotRotationUpdate Φ₀ q_corr *ᵥ optimalSlotCoord Φ₀ q_corr =
q_corr`. -/
theorem optimalSlotRotationUpdate_mulVec_optimalSlotCoord {N r : ℕ}
    (Phi₀ : Matrix (Fin N) (Fin (r + 1)) ℝ) (qCorr : Fin N → ℝ) :
    optimalSlotRotationUpdate Phi₀ qCorr *ᵥ optimalSlotCoord Phi₀ qCorr = qCorr := by
  have hlast_term : ∀ i : Fin N,
      optimalSlotRotationUpdate Phi₀ qCorr i (Fin.last r) *
        optimalSlotCoord Phi₀ qCorr (Fin.last r) =
      Phi₀ i (Fin.last r) * projCoeff Phi₀ qCorr (Fin.last r) + orthoResidual Phi₀ qCorr i := by
    intro i
    rw [optimalSlotRotationUpdate_apply_last, optimalSlotCoord_apply_last]
    set αLast := projCoeff Phi₀ qCorr (Fin.last r)
    set ρ := orthoResidualNorm Phi₀ qCorr
    by_cases hden : 0 < αLast ^ 2 + ρ ^ 2
    · have hne : Real.sqrt (αLast ^ 2 + ρ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hden).ne'
      field_simp
    · have hsum0 : αLast ^ 2 + ρ ^ 2 = 0 :=
        le_antisymm (not_lt.mp hden) (add_nonneg (sq_nonneg _) (sq_nonneg _))
      have hα0 : αLast = 0 := by nlinarith [sq_nonneg αLast, sq_nonneg ρ]
      have hρ0 : ρ = 0 := by nlinarith [sq_nonneg αLast, sq_nonneg ρ]
      have hres0 : orthoResidual Phi₀ qCorr = 0 :=
        (orthoResidualNorm_eq_zero_iff Phi₀ qCorr).mp hρ0
      have hres_i : orthoResidual Phi₀ qCorr i = 0 := congrFun hres0 i
      rw [hsum0, hα0, hres_i]
      simp
  ext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, hlast_term i]
  simp only [optimalSlotRotationUpdate_apply_castSucc, optimalSlotCoord_apply_castSucc]
  have hphi_i :
      (Phi₀ *ᵥ projCoeff Phi₀ qCorr) i =
        (∑ j : Fin r, Phi₀ i j.castSucc * projCoeff Phi₀ qCorr j.castSucc) +
          Phi₀ i (Fin.last r) * projCoeff Phi₀ qCorr (Fin.last r) := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
  have hres_i : orthoResidual Phi₀ qCorr i = qCorr i - (Phi₀ *ᵥ projCoeff Phi₀ qCorr) i :=
    orthoResidual_apply Phi₀ qCorr i
  linarith

/-- Exact span inclusion: `q_corr ∈ range (optimalSlotRotationUpdate Φ₀ q_corr)`. -/
theorem mem_range_optimalSlotRotationUpdate {N r : ℕ}
    (Phi₀ : Matrix (Fin N) (Fin (r + 1)) ℝ) (qCorr : Fin N → ℝ) :
    qCorr ∈ LinearMap.range (optimalSlotRotationUpdate Phi₀ qCorr).mulVecLin :=
  ⟨optimalSlotCoord Phi₀ qCorr, optimalSlotRotationUpdate_mulVec_optimalSlotCoord Phi₀ qCorr⟩

/-- Optimal one-slot rotation achieves zero correction error (`e_corr = 0`) whenever
`α_last² + ρ² > 0`. -/
theorem correctionError_optimalSlotRotationUpdate {N r : ℕ}
    {Phi₀ : Matrix (Fin N) (Fin (r + 1)) ℝ} (hPhi : Phi₀.IsOrthonormalCols)
    {qCorr : Fin N → ℝ}
    (hden : 0 < projCoeff Phi₀ qCorr (Fin.last r) ^ 2 + orthoResidualNorm Phi₀ qCorr ^ 2) :
    correctionError (optimalSlotRotationUpdate Phi₀ qCorr) qCorr = 0 :=
  (correctionError_eq_zero_iff_mem_range
    (isOrthonormalCols_optimalSlotRotationUpdate hPhi hden) qCorr).mpr
    (mem_range_optimalSlotRotationUpdate Phi₀ qCorr)

/-- Exact alignment `ρ / √(α_last² + ρ²)` of the rotated weak slot with `r̂` when `ρ > 0`. -/
theorem col_optimalSlotRotationUpdate_dot_unitResidualDir {N r : ℕ}
    {Phi₀ : Matrix (Fin N) (Fin (r + 1)) ℝ} (hPhi : Phi₀.IsOrthonormalCols)
    {qCorr : Fin N → ℝ} (hρ : 0 < orthoResidualNorm Phi₀ qCorr) :
    (fun i ↦ optimalSlotRotationUpdate Phi₀ qCorr i (Fin.last r)) ⬝ᵥ
      unitResidualDir Phi₀ qCorr =
      orthoResidualNorm Phi₀ qCorr /
        Real.sqrt (projCoeff Phi₀ qCorr (Fin.last r) ^ 2 +
          orthoResidualNorm Phi₀ qCorr ^ 2) := by
  have hlast_rHat : (fun i ↦ Phi₀ i (Fin.last r)) ⬝ᵥ unitResidualDir Phi₀ qCorr = 0 := by
    change (Phi₀ᵀ *ᵥ unitResidualDir Phi₀ qCorr) (Fin.last r) = 0
    rw [transpose_mulVec_unitResidualDir hPhi qCorr]
    rfl
  have hres_rHat : orthoResidual Phi₀ qCorr ⬝ᵥ unitResidualDir Phi₀ qCorr =
      orthoResidualNorm Phi₀ qCorr := by
    rw [unitResidualDir_def, dotProduct_smul, ← sq_orthoResidualNorm, smul_eq_mul]
    have hne : orthoResidualNorm Phi₀ qCorr ≠ 0 := hρ.ne'
    field_simp
  rw [optimalSlotVec_eq_smul, smul_dotProduct, add_dotProduct, smul_dotProduct, hlast_rHat,
    hres_rHat, smul_zero, zero_add, smul_eq_mul, inv_mul_eq_div]

/-- Exact residual capture `χ_res = ρ / √(α_last² + ρ²)` for `optimalSlotRotationUpdate`. -/
theorem residualCapture_optimalSlotRotationUpdate {N r : ℕ}
    {Phi₀ : Matrix (Fin N) (Fin (r + 1)) ℝ} (hPhi : Phi₀.IsOrthonormalCols)
    {qCorr : Fin N → ℝ} (hρ : 0 < orthoResidualNorm Phi₀ qCorr) :
    residualCapture (optimalSlotRotationUpdate Phi₀ qCorr) (unitResidualDir Phi₀ qCorr) =
      orthoResidualNorm Phi₀ qCorr /
        Real.sqrt (projCoeff Phi₀ qCorr (Fin.last r) ^ 2 +
          orthoResidualNorm Phi₀ qCorr ^ 2) := by
  have hc_nonneg : 0 ≤ orthoResidualNorm Phi₀ qCorr /
      Real.sqrt (projCoeff Phi₀ qCorr (Fin.last r) ^ 2 + orthoResidualNorm Phi₀ qCorr ^ 2) :=
    div_nonneg hρ.le (Real.sqrt_nonneg _)
  have hcast : ∀ j : Fin r,
      (fun i ↦ optimalSlotRotationUpdate Phi₀ qCorr i j.castSucc) ⬝ᵥ
        unitResidualDir Phi₀ qCorr = 0 := fun j ↦ by
    simp only [optimalSlotRotationUpdate_apply_castSucc]
    change (Phi₀ᵀ *ᵥ unitResidualDir Phi₀ qCorr) j.castSucc = 0
    rw [transpose_mulVec_unitResidualDir hPhi qCorr]
    rfl
  rw [residualCapture_eq_sqrt_sum_col_dotProduct, Fin.sum_univ_castSucc]
  simp only [hcast, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, zero_add,
    col_optimalSlotRotationUpdate_dot_unitResidualDir hPhi hρ]
  exact Real.sqrt_sq hc_nonneg

/-- Exact retained alignment `ρ / √(α_last² + ρ²)` for `optimalSlotRotationUpdate`. -/
theorem retainedAlignment_optimalSlotRotationUpdate {N r : ℕ}
    {Phi₀ : Matrix (Fin N) (Fin (r + 1)) ℝ} (hPhi : Phi₀.IsOrthonormalCols)
    {qCorr : Fin N → ℝ} (hρ : 0 < orthoResidualNorm Phi₀ qCorr) :
    retainedAlignment (optimalSlotRotationUpdate Phi₀ qCorr) (unitResidualDir Phi₀ qCorr) =
      orthoResidualNorm Phi₀ qCorr /
        Real.sqrt (projCoeff Phi₀ qCorr (Fin.last r) ^ 2 +
          orthoResidualNorm Phi₀ qCorr ^ 2) := by
  have hc_nonneg : 0 ≤ orthoResidualNorm Phi₀ qCorr /
      Real.sqrt (projCoeff Phi₀ qCorr (Fin.last r) ^ 2 + orthoResidualNorm Phi₀ qCorr ^ 2) :=
    div_nonneg hρ.le (Real.sqrt_nonneg _)
  refine le_antisymm ?_ ?_
  · exact (retainedAlignment_le_residualCapture _ _).trans_eq
      (residualCapture_optimalSlotRotationUpdate hPhi hρ)
  · have hlast :
        |(fun i ↦ optimalSlotRotationUpdate Phi₀ qCorr i (Fin.last r)) ⬝ᵥ
          unitResidualDir Phi₀ qCorr| =
        orthoResidualNorm Phi₀ qCorr /
          Real.sqrt (projCoeff Phi₀ qCorr (Fin.last r) ^ 2 +
            orthoResidualNorm Phi₀ qCorr ^ 2) := by
      rw [col_optimalSlotRotationUpdate_dot_unitResidualDir hPhi hρ, abs_of_nonneg hc_nonneg]
    rw [← hlast]
    exact abs_col_dotProduct_le_retainedAlignment
      (optimalSlotRotationUpdate Phi₀ qCorr) (unitResidualDir Phi₀ qCorr) (Fin.last r)

/-- Kept modes `j.castSucc` have zero slot angle under `optimalSlotRotationUpdate`. -/
theorem slotAngle_optimalSlotRotationUpdate_castSucc {N r : ℕ}
    {Phi₀ : Matrix (Fin N) (Fin (r + 1)) ℝ} (hPhi : Phi₀.IsOrthonormalCols)
    (qCorr : Fin N → ℝ) (j : Fin r) :
    slotAngle Phi₀ (optimalSlotRotationUpdate Phi₀ qCorr) j.castSucc = 0 := by
  have hjj : (fun i ↦ Phi₀ i j.castSucc) ⬝ᵥ (fun i ↦ Phi₀ i j.castSucc) = 1 := by
    simpa [Matrix.mul_apply, dotProduct] using
      congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hPhi) j.castSucc) j.castSucc
  simp [slotAngle_def, hjj]

private lemma col_last_dot_optimalSlotVec {N r : ℕ}
    {Phi₀ : Matrix (Fin N) (Fin (r + 1)) ℝ} (hPhi : Phi₀.IsOrthonormalCols)
    (qCorr : Fin N → ℝ) :
    (fun i ↦ Phi₀ i (Fin.last r)) ⬝ᵥ
      (fun i ↦ optimalSlotRotationUpdate Phi₀ qCorr i (Fin.last r)) =
    projCoeff Phi₀ qCorr (Fin.last r) /
      Real.sqrt (projCoeff Phi₀ qCorr (Fin.last r) ^ 2 + orthoResidualNorm Phi₀ qCorr ^ 2) := by
  have hlast_unit : (fun i ↦ Phi₀ i (Fin.last r)) ⬝ᵥ (fun i ↦ Phi₀ i (Fin.last r)) = 1 := by
    simpa [Matrix.mul_apply, dotProduct] using
      congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hPhi) (Fin.last r)) (Fin.last r)
  have hlast_res := col_dot_orthoResidual hPhi qCorr (Fin.last r)
  rw [optimalSlotVec_eq_smul, dotProduct_smul, dotProduct_add, dotProduct_smul, hlast_unit,
    hlast_res]
  simp [div_eq_inv_mul]

/-- Exact weak-slot angle `arccos(|α_last| / √(α_last² + ρ²))` for
`optimalSlotRotationUpdate`. -/
theorem slotAngle_optimalSlotRotationUpdate {N r : ℕ}
    {Phi₀ : Matrix (Fin N) (Fin (r + 1)) ℝ} (hPhi : Phi₀.IsOrthonormalCols)
    (qCorr : Fin N → ℝ) :
    slotAngle Phi₀ (optimalSlotRotationUpdate Phi₀ qCorr) (Fin.last r) =
      Real.arccos (|projCoeff Phi₀ qCorr (Fin.last r)| /
        Real.sqrt (projCoeff Phi₀ qCorr (Fin.last r) ^ 2 +
          orthoResidualNorm Phi₀ qCorr ^ 2)) := by
  rw [slotAngle_def, col_last_dot_optimalSlotVec hPhi qCorr, abs_div,
    abs_of_nonneg (Real.sqrt_nonneg _)]

/-- Diagonal overlap matrix `Φ₀ᵀ * Φ⁺_opt = diag(1, …, 1, α_last / √(α_last² + ρ²))`. -/
theorem transpose_mul_optimalSlotRotationUpdate {N r : ℕ}
    {Phi₀ : Matrix (Fin N) (Fin (r + 1)) ℝ} (hPhi : Phi₀.IsOrthonormalCols)
    (qCorr : Fin N → ℝ) :
    Phi₀ᵀ * optimalSlotRotationUpdate Phi₀ qCorr =
      Matrix.diagonal fun k : Fin (r + 1) ↦
        if k = Fin.last r then
          projCoeff Phi₀ qCorr (Fin.last r) /
            Real.sqrt (projCoeff Phi₀ qCorr (Fin.last r) ^ 2 +
              orthoResidualNorm Phi₀ qCorr ^ 2)
        else 1 := by
  ext a b
  induction a using Fin.lastCases with
  | last =>
    induction b using Fin.lastCases with
    | last =>
      simpa [Matrix.mul_apply, dotProduct] using col_last_dot_optimalSlotVec hPhi qCorr
    | cast j =>
      have hlj := congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hPhi) (Fin.last r))
        j.castSucc
      simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.diagonal_apply,
        (Fin.castSucc_ne_last (i := j)).symm] using hlj
  | cast i =>
    induction b using Fin.lastCases with
    | last =>
      have hil := col_castSucc_dot_optimalSlotVec hPhi qCorr i
      simpa [Matrix.mul_apply, dotProduct, Matrix.diagonal_apply, Fin.castSucc_ne_last] using hil
    | cast j =>
      have hij :=
        congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hPhi) i.castSucc) j.castSucc
      simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.diagonal_apply, Fin.castSucc_inj,
        Fin.castSucc_ne_last] using hij

/-- Exact subspace motion `d_subspace = ρ / √(α_last² + ρ²)` for `optimalSlotRotationUpdate`
whenever `α_last² + ρ² > 0`. -/
theorem subspaceMotionDiag_optimalSlotRotationUpdate {N r : ℕ}
    {Phi₀ : Matrix (Fin N) (Fin (r + 1)) ℝ} (hPhi : Phi₀.IsOrthonormalCols)
    {qCorr : Fin N → ℝ}
    (hden : 0 < projCoeff Phi₀ qCorr (Fin.last r) ^ 2 + orthoResidualNorm Phi₀ qCorr ^ 2) :
    subspaceMotionDiag Phi₀ (optimalSlotRotationUpdate Phi₀ qCorr) =
      orthoResidualNorm Phi₀ qCorr /
        Real.sqrt (projCoeff Phi₀ qCorr (Fin.last r) ^ 2 +
          orthoResidualNorm Phi₀ qCorr ^ 2) := by
  rw [subspaceMotionDiag_def]
  set PhiOpt := optimalSlotRotationUpdate Phi₀ qCorr
  set αLast := projCoeff Phi₀ qCorr (Fin.last r)
  set ρ := orthoResidualNorm Phi₀ qCorr
  set d := Real.sqrt (αLast ^ 2 + ρ ^ 2)
  set c := αLast / d
  set s := ρ / d
  have hOpt : PhiOpt.IsOrthonormalCols := isOrthonormalCols_optimalSlotRotationUpdate hPhi hden
  have hd_pos : 0 < d := Real.sqrt_pos.mpr hden
  have hs_nonneg : 0 ≤ s := div_nonneg (orthoResidualNorm_nonneg Phi₀ qCorr) hd_pos.le
  have hcs : 1 - c ^ 2 = s ^ 2 := by
    have hd_sq : d ^ 2 = αLast ^ 2 + ρ ^ 2 := Real.sq_sqrt hden.le
    have hne : αLast ^ 2 + ρ ^ 2 ≠ 0 := hden.ne'
    dsimp only [c, s]
    rw [div_pow, div_pow, hd_sq]
    field_simp
    ring
  have hoverlap : PhiOptᵀ * Phi₀ =
      Matrix.diagonal fun k : Fin (r + 1) ↦ if k = Fin.last r then c else 1 := by
    have htr := congrArg Matrix.transpose (transpose_mul_optimalSlotRotationUpdate hPhi qCorr)
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose] at htr
    exact htr
  have hproj_sq : ∀ x : EuclideanSpace ℝ (Fin (r + 1)),
      ‖(LinearMap.range PhiOpt.toEuclideanLin)ᗮ.starProjection (Phi₀.toEuclideanLin x)‖ ^ 2 =
        s ^ 2 * (x.ofLp (Fin.last r)) ^ 2 := by
    intro x
    rw [norm_toEuclideanLin_starProjection_sq hPhi hOpt x, hoverlap]
    have hx_norm : ‖x‖ ^ 2 =
        (∑ j : Fin r, (x.ofLp j.castSucc) ^ 2) + (x.ofLp (Fin.last r)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
      simp [Real.norm_eq_abs, sq_abs]
    have hDx_norm :
        ‖(Matrix.diagonal fun k : Fin (r + 1) ↦ if k = Fin.last r then c else 1).toEuclideanLin
            x‖ ^ 2 =
          (∑ j : Fin r, (x.ofLp j.castSucc) ^ 2) + c ^ 2 * (x.ofLp (Fin.last r)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
      have hcast : ∀ j : Fin r,
          ‖((Matrix.diagonal fun k : Fin (r + 1) ↦
              if k = Fin.last r then c else 1).toEuclideanLin x).ofLp j.castSucc‖ ^ 2 =
            (x.ofLp j.castSucc) ^ 2 := fun j ↦ by
        change ‖((Matrix.diagonal fun k : Fin (r + 1) ↦ if k = Fin.last r then c else 1) *ᵥ
            x.ofLp) j.castSucc‖ ^ 2 = _
        simp [Matrix.mulVec_diagonal, Fin.castSucc_ne_last, Real.norm_eq_abs, sq_abs]
      have hlast :
          ‖((Matrix.diagonal fun k : Fin (r + 1) ↦
              if k = Fin.last r then c else 1).toEuclideanLin x).ofLp (Fin.last r)‖ ^ 2 =
            c ^ 2 * (x.ofLp (Fin.last r)) ^ 2 := by
        change ‖((Matrix.diagonal fun k : Fin (r + 1) ↦ if k = Fin.last r then c else 1) *ᵥ
            x.ofLp) (Fin.last r)‖ ^ 2 = _
        simp [Matrix.mulVec_diagonal, Real.norm_eq_abs, mul_pow, sq_abs]
      simp only [hcast, hlast]
    rw [hx_norm, hDx_norm, ← hcs]
    ring
  refine le_antisymm ?_ ?_
  · refine (Submodule.directedProjectionGap_le_iff _ _ hs_nonneg).mpr ?_
    rintro _ ⟨x, rfl⟩
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hs_nonneg (norm_nonneg _))).1 ?_
    rw [hproj_sq x, mul_pow, hPhi.norm_toEuclideanLin]
    have hx_le : (x.ofLp (Fin.last r)) ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa [Real.norm_eq_abs, sq_abs] using
        Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖x.ofLp k‖) (Finset.mem_univ (Fin.last r))
    exact mul_le_mul_of_nonneg_left hx_le (sq_nonneg s)
  · let eLast : EuclideanSpace ℝ (Fin (r + 1)) := EuclideanSpace.single (Fin.last r) (1 : ℝ)
    have he_norm : ‖eLast‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [eLast]
    have hproj_e : ‖(LinearMap.range PhiOpt.toEuclideanLin)ᗮ.starProjection
        (Phi₀.toEuclideanLin eLast)‖ = s := by
      refine (sq_eq_sq₀ (norm_nonneg _) hs_nonneg).1 ?_
      rw [hproj_sq eLast]
      simp [eLast]
    have hbound := (Submodule.directedProjectionGap_le_iff
      (LinearMap.range Phi₀.toEuclideanLin) (LinearMap.range PhiOpt.toEuclideanLin)
      (Submodule.directedProjectionGap_nonneg _ _)).1 le_rfl
      (Phi₀.toEuclideanLin eLast) ⟨eLast, rfl⟩
    rw [hPhi.norm_toEuclideanLin, he_norm, mul_one, hproj_e] at hbound
    exact hbound

/-- Exact plane-change angle `θ_plane = arccos(|α_last| / √(α_last² + ρ²))` for
`optimalSlotRotationUpdate` whenever `α_last² + ρ² > 0`. -/
theorem planeChangeAngle_optimalSlotRotationUpdate {N r : ℕ}
    {Phi₀ : Matrix (Fin N) (Fin (r + 1)) ℝ} (hPhi : Phi₀.IsOrthonormalCols)
    {qCorr : Fin N → ℝ}
    (hden : 0 < projCoeff Phi₀ qCorr (Fin.last r) ^ 2 + orthoResidualNorm Phi₀ qCorr ^ 2) :
    planeChangeAngle Phi₀ (optimalSlotRotationUpdate Phi₀ qCorr) =
      Real.arccos (|projCoeff Phi₀ qCorr (Fin.last r)| /
        Real.sqrt (projCoeff Phi₀ qCorr (Fin.last r) ^ 2 +
          orthoResidualNorm Phi₀ qCorr ^ 2)) := by
  set αLast := projCoeff Phi₀ qCorr (Fin.last r)
  set ρ := orthoResidualNorm Phi₀ qCorr
  set d := Real.sqrt (αLast ^ 2 + ρ ^ 2)
  have hOpt := isOrthonormalCols_optimalSlotRotationUpdate hPhi hden
  have hd_pos : 0 < d := Real.sqrt_pos.mpr hden
  have hcs : ρ / d = Real.sqrt (1 - (|αLast| / d) ^ 2) := by
    refine (sq_eq_sq₀ (div_nonneg (orthoResidualNorm_nonneg Phi₀ qCorr) hd_pos.le)
      (Real.sqrt_nonneg _)).1 ?_
    have hd_sq : d ^ 2 = αLast ^ 2 + ρ ^ 2 := Real.sq_sqrt hden.le
    have hne : αLast ^ 2 + ρ ^ 2 ≠ 0 := hden.ne'
    have hle : (|αLast| / d) ^ 2 ≤ 1 := by
      rw [div_pow, sq_abs, hd_sq, div_le_one hden]
      linarith [sq_nonneg ρ]
    rw [Real.sq_sqrt (sub_nonneg.mpr hle), div_pow, div_pow, sq_abs, hd_sq]
    field_simp
    ring
  rw [planeChangeAngle_eq_arcsin_directedProjectionGap hPhi hOpt, ← subspaceMotionDiag_def,
    subspaceMotionDiag_optimalSlotRotationUpdate hPhi hden]
  change Real.arcsin (ρ / d) = Real.arccos (|αLast| / d)
  rw [hcs]
  have hs0 : 0 ≤ |αLast| / d := div_nonneg (abs_nonneg _) hd_pos.le
  have harccos_le : Real.arccos (|αLast| / d) ≤ Real.pi / 2 :=
    (Real.arccos_le_arccos hs0).trans_eq Real.arccos_zero
  rw [← Real.sin_arccos (|αLast| / d),
    Real.arcsin_sin (by linarith [Real.pi_pos, Real.arccos_nonneg (|αLast| / d)]) harccos_le]

/-- For `optimalSlotRotationUpdate` with `α_last² + ρ² > 0`, the plane-change angle equals the
weak-slot angle. -/
theorem planeChangeAngle_optimalSlotRotationUpdate_eq_slotAngle {N r : ℕ}
    {Phi₀ : Matrix (Fin N) (Fin (r + 1)) ℝ} (hPhi : Phi₀.IsOrthonormalCols)
    {qCorr : Fin N → ℝ}
    (hden : 0 < projCoeff Phi₀ qCorr (Fin.last r) ^ 2 + orthoResidualNorm Phi₀ qCorr ^ 2) :
    planeChangeAngle Phi₀ (optimalSlotRotationUpdate Phi₀ qCorr) =
      slotAngle Phi₀ (optimalSlotRotationUpdate Phi₀ qCorr) (Fin.last r) := by
  rw [planeChangeAngle_optimalSlotRotationUpdate hPhi hden,
    slotAngle_optimalSlotRotationUpdate hPhi qCorr]

end OptimalSlotRotation

/-! ### 5. Concrete `3 × 2` Intended-Domain Comparison Witness -/

section Witnesses

/-- Concrete out-of-span correction `q_corr = witnessPhi0 *ᵥ ![1, 3] + ![0, 0, 4]` with reduced
coordinates `α = ![1, 3]` and residual norm `ρ = 4` (`√(α_1² + ρ²) = 5`). -/
noncomputable def witnessCorrSnap : Fin 3 → ℝ :=
  witnessPhi0 *ᵥ ![1, 3] + ![0, 0, 4]

theorem witnessCorrSnap_def :
    witnessCorrSnap = witnessPhi0 *ᵥ ![1, 3] + ![0, 0, 4] := by rfl

private lemma transpose_witnessPhi0_mulVec_e2 :
    witnessPhi0ᵀ *ᵥ (![0, 0, 4] : Fin 3 → ℝ) = 0 := by
  ext j
  fin_cases j <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, witnessPhi0_def]

private lemma projCoeff_witnessCorrSnap :
    projCoeff witnessPhi0 witnessCorrSnap = ![1, 3] := by
  rw [witnessCorrSnap_def, projCoeff_def, Matrix.mulVec_add, ← projCoeff_def,
    projCoeff_mulVec isOrthonormalCols_witnessPhi0, transpose_witnessPhi0_mulVec_e2, add_zero]

private lemma orthoResidual_witnessCorrSnap :
    orthoResidual witnessPhi0 witnessCorrSnap = ![0, 0, 4] := by
  rw [orthoResidual_def, projCoeff_witnessCorrSnap, witnessCorrSnap_def, add_sub_cancel_left]

private lemma orthoResidualNorm_witnessCorrSnap :
    orthoResidualNorm witnessPhi0 witnessCorrSnap = 4 := by
  rw [orthoResidualNorm_def, orthoResidual_witnessCorrSnap]
  have hd : (![0, 0, 4] : Fin 3 → ℝ) ⬝ᵥ ![0, 0, 4] = 16 := by
    simp [dotProduct, Fin.sum_univ_three]
    norm_num
  rw [hd, show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]

/-- Concrete `3 × 2` comparison witness verifying all three Appendix C update rules on
`witnessPhi0` and `witnessCorrSnap`: rank-one interpolation interpolates `q_corr` while breaking
column orthonormality; greedy replacement achieves capture `1`, angles `π / 2`, and nonzero
correction error `3`; optimal one-slot rotation preserves orthonormality with zero correction
error, residual capture/alignment `4 / 5`, and equal plane and slot angles `arccos (3 / 5)`. -/
theorem witnessPhi0_alternativeUpdates_comparison :
    let rHat := unitResidualDir witnessPhi0 witnessCorrSnap
    let PhiGreedy := greedyReplaceUpdate witnessPhi0 rHat
    let PhiOpt := optimalSlotRotationUpdate witnessPhi0 witnessCorrSnap
    witnessCorrSnap ∈
        LinearMap.range (rankOneInterpUpdate witnessPhi0 witnessCorrSnap).mulVecLin ∧
      ¬ (rankOneInterpUpdate witnessPhi0 witnessCorrSnap).IsOrthonormalCols ∧
      PhiGreedy.IsOrthonormalCols ∧
      residualCapture PhiGreedy rHat = 1 ∧
      retainedAlignment PhiGreedy rHat = 1 ∧
      slotAngle witnessPhi0 PhiGreedy (Fin.last 1) = Real.pi / 2 ∧
      planeChangeAngle witnessPhi0 PhiGreedy = Real.pi / 2 ∧
      correctionError PhiGreedy witnessCorrSnap = 3 ∧
      PhiOpt.IsOrthonormalCols ∧
      correctionError PhiOpt witnessCorrSnap = 0 ∧
      residualCapture PhiOpt rHat = 4 / 5 ∧
      retainedAlignment PhiOpt rHat = 4 / 5 ∧
      slotAngle witnessPhi0 PhiOpt (Fin.last 1) = Real.arccos (3 / 5) ∧
      planeChangeAngle witnessPhi0 PhiOpt = Real.arccos (3 / 5) := by
  have hPhi := isOrthonormalCols_witnessPhi0
  have hα_eq := projCoeff_witnessCorrSnap
  have hρ_eq := orthoResidualNorm_witnessCorrSnap
  have hρ_pos : 0 < orthoResidualNorm witnessPhi0 witnessCorrSnap := by linarith [hρ_eq]
  have hα_ne : projCoeff witnessPhi0 witnessCorrSnap ≠ 0 := by
    intro h0
    have h1 := congrFun h0 0
    rw [hα_eq] at h1
    norm_num at h1
  have hα_last : projCoeff witnessPhi0 witnessCorrSnap (Fin.last 1) = 3 := by
    rw [hα_eq]; rfl
  have hden_pos :
      0 < projCoeff witnessPhi0 witnessCorrSnap (Fin.last 1) ^ 2 +
        orthoResidualNorm witnessPhi0 witnessCorrSnap ^ 2 := by
    rw [hα_last, hρ_eq]; norm_num
  have hsqrt :
      Real.sqrt (projCoeff witnessPhi0 witnessCorrSnap (Fin.last 1) ^ 2 +
        orthoResidualNorm witnessPhi0 witnessCorrSnap ^ 2) = 5 := by
    rw [hα_last, hρ_eq, show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num,
      Real.sqrt_sq (by positivity)]
  have hr_ortho := transpose_mulVec_unitResidualDir hPhi witnessCorrSnap
  have hr_unit := dotProduct_unitResidualDir_self hρ_pos
  refine ⟨mem_range_rankOneInterpUpdate witnessPhi0 hα_ne,
    not_isOrthonormalCols_rankOneInterpUpdate hPhi hα_ne hρ_pos,
    isOrthonormalCols_greedyReplaceUpdate hPhi hr_ortho hr_unit,
    residualCapture_greedyReplaceUpdate witnessPhi0 hr_ortho hr_unit,
    retainedAlignment_greedyReplaceUpdate witnessPhi0 hr_ortho hr_unit,
    slotAngle_greedyReplaceUpdate witnessPhi0 hr_ortho,
    planeChangeAngle_greedyReplaceUpdate hPhi hr_ortho hr_unit, ?_,
    isOrthonormalCols_optimalSlotRotationUpdate hPhi hden_pos,
    correctionError_optimalSlotRotationUpdate hPhi hden_pos, ?_, ?_, ?_, ?_⟩
  · rw [correctionError_greedyReplaceUpdate hPhi witnessCorrSnap, hα_last]
    norm_num
  · rw [residualCapture_optimalSlotRotationUpdate hPhi hρ_pos, hsqrt, hρ_eq]
  · rw [retainedAlignment_optimalSlotRotationUpdate hPhi hρ_pos, hsqrt, hρ_eq]
  · rw [slotAngle_optimalSlotRotationUpdate hPhi witnessCorrSnap, hsqrt, hα_last]
    norm_num
  · rw [planeChangeAngle_optimalSlotRotationUpdate hPhi hden_pos, hsqrt, hα_last]
    norm_num

end Witnesses

end Papers.arxiv_2607_02937
