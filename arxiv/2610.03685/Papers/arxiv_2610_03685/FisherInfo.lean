module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvio C. Patricio, "Boundary inference for
   the Makeham term in mortality models", arXiv:2610.03685 (v2),
   https://arxiv.org/abs/2610.03685v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_03685.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Fisher Information, Efficient Information Projection, and Half-Chi-Squared Test Calibration

Quadratic-form and Schur-complement properties of the normalized Fisher information matrix,
equivalence between the Schur-complement efficient information `j_eff` and the weighted
least-squares projection problem, positive definiteness criteria, and exact distributional and
size calibration properties of the limiting half-chi-squared law `(1/2) δ_0 + (1/2) χ²_1`.

## Main declarations

* `Papers.arxiv_2610_03685.fisherInfoMatrix_quadraticForm_sum`,
  `Papers.arxiv_2610_03685.fisherInfoMatrix_quadraticForm_block`: exact expansion of
  `⟪v, I v⟫` as `∑_i (e_bar_i / h_i) (v_0 + ⟪r_i, v_θ⟫)^2` and in block form
  `v_0^2 i_{κκ} + 2 v_0 ⟪i_{θκ}, v_θ⟫ + ⟪v_θ, I_{θθ} v_θ⟫`.
* `Papers.arxiv_2610_03685.fisherInfoMatrix_posDef_of_injective`: full column rank of the
  derivative vectors `(1, r_i^⊤)^⊤` at positive hazards implies `I.PosDef`.
* `Papers.arxiv_2610_03685.infoThetaTheta_posDef`,
  `Papers.arxiv_2610_03685.efficientInfo_pos`: positive definiteness of `I_{θθ}` and
  strict positivity `0 < j_eff` under `I.PosDef`.
* `Papers.arxiv_2610_03685.wlsProjectionObj_eq_efficientInfo_add`: exact completion of the
  square `∑_i (e_bar_i / h_i) (1 - r_i^⊤ q)^2 = j_eff + ⟪q - q*, I_{θθ} (q - q*)⟫` at
  `q* = I_{θθ}^{-1} i_{θκ}`, proving `j_eff = min_q wlsProjectionObj M q`.
* `Papers.arxiv_2610_03685.efficientInfo_pos_iff_not_mem_span`: when `I_{θθ}.PosDef` and
  `h_i > 0`, `j_eff > 0` iff no nuisance direction `q` satisfies `r_i^⊤ q = 1` for all `i`.
* `Papers.arxiv_2610_03685.map_max_zero_sq_gaussianReal_eq_halfChiSqOneMeasure`: pushforward of
  `N(0, 1)` under `z ↦ max(z, 0)^2` equals `(1/2) δ_0 + (1/2) χ²_1`.
* `Papers.arxiv_2610_03685.halfChiSqOneMeasure_real_Ioi`,
  `Papers.arxiv_2610_03685.half_chiSquared_Ioi_eq_gaussianReal_Ioi_sqrt`,
  `Papers.arxiv_2610_03685.halfChiSqOneMeasure_real_singleton_zero`: exact upper-tail and point
  mass properties of the half-chi-squared limit.

## Source correspondence

* Section 2.2 and Appendix A in `main.tex` (`arXiv:2610.03685v2`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2610_03685

section FisherInformationAlgebra

variable {m p : ℕ}

/-- Extract the nuisance subvector `v_θ ∈ ℝ^p` from `v ∈ ℝ^{p+1}`. -/
def tailVec (v : EuclideanSpace ℝ (Fin (p + 1))) : EuclideanSpace ℝ (Fin p) :=
  (WithLp.equiv 2 (Fin p → ℝ)).symm fun j : Fin p ↦ v j.succ

@[simp]
theorem tailVec_apply (v : EuclideanSpace ℝ (Fin (p + 1))) (j : Fin p) :
    tailVec v j = v j.succ := by
  dsimp only [tailVec]; rfl

/-- Construct `(u, t^⊤)^⊤ ∈ ℝ^{p+1}` from scalar `u` and nuisance vector `t ∈ ℝ^p`. -/
def consVec (u : ℝ) (t : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin (p + 1)) :=
  (WithLp.equiv 2 (Fin (p + 1) → ℝ)).symm (Fin.cons u fun j : Fin p ↦ t j)

@[simp]
theorem consVec_zero (u : ℝ) (t : EuclideanSpace ℝ (Fin p)) : consVec u t 0 = u := by
  dsimp only [consVec]; rfl

@[simp]
theorem consVec_succ (u : ℝ) (t : EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    consVec u t j.succ = t j := by
  dsimp only [consVec]; rfl

@[simp]
theorem tailVec_consVec (u : ℝ) (t : EuclideanSpace ℝ (Fin p)) : tailVec (consVec u t) = t := by
  ext j; simp

@[simp]
theorem consVec_zero_tailVec (v : EuclideanSpace ℝ (Fin (p + 1))) :
    consVec (v 0) (tailVec v) = v := by
  ext k
  refine Fin.cases ?_ ?_ k
  · simp
  · intro j; simp

theorem inner_scoreBasis_eq (M : MakehamModel m p) (i : Fin m)
    (v : EuclideanSpace ℝ (Fin (p + 1))) :
    ⟪scoreBasis M i, v⟫ = v 0 + ⟪gradH M i, tailVec v⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_succ,
    scoreBasis_zero, mul_one, scoreBasis_succ, tailVec_apply]

theorem inner_scoreBasis_consVec (M : MakehamModel m p) (i : Fin m) (u : ℝ)
    (t : EuclideanSpace ℝ (Fin p)) :
    ⟪scoreBasis M i, consVec u t⟫ = u + ⟪gradH M i, t⟫ := by
  rw [inner_scoreBasis_eq, consVec_zero, tailVec_consVec]

/-- Sum-of-squares quadratic form identity
`⟪v, I v⟫ = ∑_i (e_bar_i / h_i) (v_0 + ⟪r_i, v_θ⟫)^2`. -/
theorem fisherInfoMatrix_quadraticForm_sum (M : MakehamModel m p)
    (v : EuclideanSpace ℝ (Fin (p + 1))) :
    ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (fisherInfoMatrix M) v⟫ =
      ∑ i : Fin m, (M.eBar i / M.h i M.theta0) * (v 0 + ⟪gradH M i, tailVec v⟫) ^ 2 := by
  rw [fisherInfoMatrix_def]
  simp only [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Finset.sum_mul]
  calc ∑ x : Fin (p + 1), ∑ x_1 : Fin (p + 1), ∑ i : Fin m,
          (M.eBar i / M.h i M.theta0) * (scoreBasis M i x * scoreBasis M i x_1) * v x_1 * v x
      = ∑ x : Fin (p + 1), ∑ i : Fin m, ∑ x_1 : Fin (p + 1),
          (M.eBar i / M.h i M.theta0) * (scoreBasis M i x * scoreBasis M i x_1) * v x_1 * v x := by
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.sum_comm]
    _ = ∑ i : Fin m, ∑ x : Fin (p + 1), ∑ x_1 : Fin (p + 1),
          (M.eBar i / M.h i M.theta0) * (scoreBasis M i x * scoreBasis M i x_1) * v x_1 * v x := by
        rw [Finset.sum_comm]
    _ = ∑ i : Fin m, (M.eBar i / M.h i M.theta0) * (v 0 + ⟪gradH M i, tailVec v⟫) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hinner0 : ∑ j : Fin (p + 1), scoreBasis M i j * v j =
            v 0 + ⟪gradH M i, tailVec v⟫ := by
          have h := inner_scoreBasis_eq M i v
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at h ⊢
          simpa [mul_comm] using h
        calc ∑ j : Fin (p + 1), ∑ k : Fin (p + 1),
                (M.eBar i / M.h i M.theta0) * (scoreBasis M i j * scoreBasis M i k) * v k * v j
            = (M.eBar i / M.h i M.theta0) *
                (∑ j : Fin (p + 1), scoreBasis M i j * v j) *
                (∑ k : Fin (p + 1), scoreBasis M i k * v k) := by
              simp only [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
          _ = (M.eBar i / M.h i M.theta0) * (v 0 + ⟪gradH M i, tailVec v⟫) ^ 2 := by
              rw [hinner0]; ring

/-- Block quadratic form identity
`⟪consVec u t, I (consVec u t)⟫ = u^2 i_{κκ} + 2 u ⟪i_{θκ}, t⟫ + ⟪t, I_{θθ} t⟫`. -/
theorem fisherInfoMatrix_quadraticForm_block (M : MakehamModel m p) (u : ℝ)
    (t : EuclideanSpace ℝ (Fin p)) :
    ⟪consVec u t, Matrix.toEuclideanCLM (𝕜 := ℝ) (fisherInfoMatrix M) (consVec u t)⟫ =
      u ^ 2 * infoKappaKappa M + 2 * u * ⟪infoThetaKappa M, t⟫ +
        ⟪t, Matrix.toEuclideanCLM (𝕜 := ℝ) (infoThetaTheta M) t⟫ := by
  let v := consVec u t
  change ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (fisherInfoMatrix M) v⟫ = _
  have hsymm (j : Fin p) : fisherInfoMatrix M 0 j.succ = fisherInfoMatrix M j.succ 0 := by
    rw [fisherInfoMatrix_def]
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanCLM_apply,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
    v, consVec_zero, consVec_succ, infoKappaKappa_def, infoThetaKappa_apply, infoThetaTheta_apply,
    hsymm, Finset.mul_sum, Finset.sum_mul, add_mul, Finset.sum_add_distrib]
  have hcomm : ∑ x : Fin p, ∑ x_1 : Fin p,
      fisherInfoMatrix M x.succ x_1.succ * t.ofLp x_1 * t.ofLp x =
      ∑ x : Fin p, ∑ x_1 : Fin p,
        fisherInfoMatrix M x.succ x_1.succ * t.ofLp x * t.ofLp x_1 :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcross : (∑ x : Fin p, fisherInfoMatrix M x.succ 0 * u * t.ofLp x) +
      (∑ x : Fin p, fisherInfoMatrix M x.succ 0 * t.ofLp x * u) =
      ∑ i : Fin p, 2 * u * (t.ofLp i * fisherInfoMatrix M i.succ 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hcomm]
  linarith [hcross]

theorem fisherInfoMatrix_isSymm (M : MakehamModel m p) : (fisherInfoMatrix M).IsSymm := by
  ext j k
  rw [Matrix.transpose_apply, fisherInfoMatrix_def]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

theorem infoThetaTheta_isSymm (M : MakehamModel m p) : (infoThetaTheta M).IsSymm := by
  ext j k
  rw [Matrix.transpose_apply, infoThetaTheta_apply, infoThetaTheta_apply]
  exact congrFun (congrFun (fisherInfoMatrix_isSymm M).eq j.succ) k.succ

theorem fisherInfoMatrix_posSemidef (M : MakehamModel m p)
    (hh_pos : ∀ i : Fin m, 0 < M.h i M.theta0) :
    (fisherInfoMatrix M).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (fisherInfoMatrix_isSymm M).eq, fun x ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin (p + 1)) := (WithLp.equiv 2 (Fin (p + 1) → ℝ)).symm x
  have hq := fisherInfoMatrix_quadraticForm_sum M v
  have h_lhs : star x ⬝ᵥ (fisherInfoMatrix M).mulVec x =
      ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (fisherInfoMatrix M) v⟫ := by
    simp only [star_trivial, v, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [h_lhs, hq]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg
    (div_nonneg (M.eBar_pos i).le (hh_pos i).le) (sq_nonneg _)

/-- **Full-rank positive definiteness criterion**: if `h_i(θ_0) > 0` for all `i` and the
derivative vectors `b_i = (1, r_i^⊤)^⊤` span `ℝ^{p+1}` (no nonzero `v` is orthogonal to all `b_i`),
then the normalized Fisher information matrix `I` is positive definite. -/
theorem fisherInfoMatrix_posDef_of_injective (M : MakehamModel m p)
    (hh_pos : ∀ i : Fin m, 0 < M.h i M.theta0)
    (hinj : ∀ v : EuclideanSpace ℝ (Fin (p + 1)), (∀ i : Fin m, ⟪scoreBasis M i, v⟫ = 0) → v = 0) :
    (fisherInfoMatrix M).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (fisherInfoMatrix_isSymm M).eq, fun x hx ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin (p + 1)) := (WithLp.equiv 2 (Fin (p + 1) → ℝ)).symm x
  have hv_ne : v ≠ 0 := fun hv0 ↦ hx (congrArg WithLp.ofLp hv0)
  have hq := fisherInfoMatrix_quadraticForm_sum M v
  have h_lhs : star x ⬝ᵥ (fisherInfoMatrix M).mulVec x =
      ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (fisherInfoMatrix M) v⟫ := by
    simp only [star_trivial, v, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [h_lhs, hq]
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      0 ≤ (M.eBar i / M.h i M.theta0) * (v 0 + ⟪gradH M i, tailVec v⟫) ^ 2 :=
    fun i _ ↦ mul_nonneg (div_nonneg (M.eBar_pos i).le (hh_pos i).le) (sq_nonneg _)
  have hex : ∃ i ∈ (Finset.univ : Finset (Fin m)),
      0 < (M.eBar i / M.h i M.theta0) * (v 0 + ⟪gradH M i, tailVec v⟫) ^ 2 := by
    by_contra! hall
    apply hv_ne
    refine hinj v fun i ↦ ?_
    have hle := hall i (Finset.mem_univ i)
    have hge := hnonneg i (Finset.mem_univ i)
    have heq0 : (M.eBar i / M.h i M.theta0) * (v 0 + ⟪gradH M i, tailVec v⟫) ^ 2 = 0 :=
      le_antisymm hle hge
    have hw_pos : 0 < M.eBar i / M.h i M.theta0 := div_pos (M.eBar_pos i) (hh_pos i)
    have hsq0 : (v 0 + ⟪gradH M i, tailVec v⟫) ^ 2 = 0 :=
      (mul_eq_zero.mp heq0).resolve_left hw_pos.ne'
    rw [inner_scoreBasis_eq]
    exact sq_eq_zero_iff.mp hsq0
  exact Finset.sum_pos' hnonneg hex

/-- Positive definiteness of the total Fisher information matrix `I` implies positive definiteness
of its nuisance-parameter block `I_{θθ}`. -/
theorem infoThetaTheta_posDef (M : MakehamModel m p) (hI : (fisherInfoMatrix M).PosDef) :
    (infoThetaTheta M).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hI ⊢
  refine ⟨by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (infoThetaTheta_isSymm M).eq, fun t ht ↦ ?_⟩
  let tLp : EuclideanSpace ℝ (Fin p) := (WithLp.equiv 2 (Fin p → ℝ)).symm t
  let v : EuclideanSpace ℝ (Fin (p + 1)) := consVec 0 tLp
  have hv_ne : v.ofLp ≠ 0 := by
    intro hv0
    apply ht
    ext j
    have hj := congrFun hv0 j.succ
    simpa [v, tLp] using hj
  have hpos := hI.2 (x := v.ofLp) hv_ne
  have hblock := fisherInfoMatrix_quadraticForm_block M 0 tLp
  have hv_eq : star v.ofLp ⬝ᵥ (fisherInfoMatrix M).mulVec v.ofLp =
      ⟪consVec 0 tLp, Matrix.toEuclideanCLM (𝕜 := ℝ) (fisherInfoMatrix M) (consVec 0 tLp)⟫ := by
    simp only [star_trivial, v, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have ht_eq : star t ⬝ᵥ (infoThetaTheta M).mulVec t =
      ⟪tLp, Matrix.toEuclideanCLM (𝕜 := ℝ) (infoThetaTheta M) tLp⟫ := by
    simp only [star_trivial, tLp, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [hv_eq, hblock] at hpos
  rw [ht_eq]
  linarith

/-- Quadratic expansion of the weighted least-squares projection objective
`∑_i (e_bar_i / h_i) (1 - r_i^⊤ q)^2 = i_{κκ} - 2 ⟪i_{θκ}, q⟫ + ⟪q, I_{θθ} q⟫`. -/
theorem wlsProjectionObj_eq_quadratic (M : MakehamModel m p) (q : EuclideanSpace ℝ (Fin p)) :
    wlsProjectionObj M q =
      infoKappaKappa M - 2 * ⟪infoThetaKappa M, q⟫ +
        ⟪q, Matrix.toEuclideanCLM (𝕜 := ℝ) (infoThetaTheta M) q⟫ := by
  have hsum := fisherInfoMatrix_quadraticForm_sum M (consVec 1 (-q))
  have hblock := fisherInfoMatrix_quadraticForm_block M 1 (-q)
  rw [wlsProjectionObj_def]
  have hcongr : ∑ i : Fin m, (M.eBar i / M.h i M.theta0) * (1 - ⟪gradH M i, q⟫) ^ 2 =
      ∑ i : Fin m, (M.eBar i / M.h i M.theta0) *
        (consVec 1 (-q) 0 + ⟪gradH M i, tailVec (consVec 1 (-q))⟫) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [sub_eq_add_neg]
  rw [hcongr, ← hsum, hblock, inner_neg_right, map_neg, inner_neg_left, inner_neg_right, neg_neg]
  ring

/-- Completion of the square for the weighted least-squares projection objective around
`q* = I_{θθ}^{-1} i_{θκ}` when `I_{θθ}` is symmetric and nonsingular. -/
theorem wlsProjectionObj_eq_efficientInfo_add (M : MakehamModel m p)
    (hIθ : (infoThetaTheta M).PosDef) (q : EuclideanSpace ℝ (Fin p)) :
    let qStar := Matrix.toEuclideanCLM (𝕜 := ℝ) (infoThetaTheta M)⁻¹ (infoThetaKappa M)
    wlsProjectionObj M q =
      efficientInfo M +
        ⟪q - qStar, Matrix.toEuclideanCLM (𝕜 := ℝ) (infoThetaTheta M) (q - qStar)⟫ := by
  intro qStar
  have hu : IsUnit (infoThetaTheta M).det := isUnit_iff_ne_zero.mpr hIθ.det_pos.ne'
  have hsymm : (infoThetaTheta M).transpose = infoThetaTheta M := (infoThetaTheta_isSymm M).eq
  have hIθ_qStar : Matrix.toEuclideanCLM (𝕜 := ℝ) (infoThetaTheta M) qStar = infoThetaKappa M := by
    ext j
    simp [qStar, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hu]
  have hsymm_inner (a b : EuclideanSpace ℝ (Fin p)) :
      ⟪a, Matrix.toEuclideanCLM (𝕜 := ℝ) (infoThetaTheta M) b⟫ =
        ⟪b, Matrix.toEuclideanCLM (𝕜 := ℝ) (infoThetaTheta M) a⟫ := by
    simp only [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hjk : infoThetaTheta M k j = infoThetaTheta M j k := congrFun (congrFun hsymm j) k
    rw [hjk]; ring
  rw [wlsProjectionObj_eq_quadratic, efficientInfo_def]
  have hexp :
      ⟪q - qStar, Matrix.toEuclideanCLM (𝕜 := ℝ) (infoThetaTheta M) (q - qStar)⟫ =
        ⟪q, Matrix.toEuclideanCLM (𝕜 := ℝ) (infoThetaTheta M) q⟫ -
          2 * ⟪infoThetaKappa M, q⟫ + ⟪infoThetaKappa M, qStar⟫ := by
    rw [inner_sub_left, map_sub, inner_sub_right, inner_sub_right, hIθ_qStar,
      hsymm_inner qStar q, hIθ_qStar, real_inner_comm q (infoThetaKappa M),
      real_inner_comm qStar (infoThetaKappa M)]
    ring
  dsimp only [qStar] at hexp ⊢
  linarith

/-- The Schur-complement efficient information `j_eff` is the global minimum of the weighted
least-squares projection objective `wlsProjectionObj M q`. -/
theorem efficientInfo_le_wlsProjectionObj (M : MakehamModel m p)
    (hIθ : (infoThetaTheta M).PosDef) (q : EuclideanSpace ℝ (Fin p)) :
    efficientInfo M ≤ wlsProjectionObj M q := by
  rw [wlsProjectionObj_eq_efficientInfo_add M hIθ q]
  let d := q - Matrix.toEuclideanCLM (𝕜 := ℝ) (infoThetaTheta M)⁻¹ (infoThetaKappa M)
  have hnonneg : 0 ≤ ⟪d, Matrix.toEuclideanCLM (𝕜 := ℝ) (infoThetaTheta M) d⟫ := by
    have h1 := hIθ.posSemidef.dotProduct_mulVec_nonneg d.ofLp
    rw [star_trivial] at h1
    have heq : d.ofLp ⬝ᵥ (infoThetaTheta M).mulVec d.ofLp =
        ⟪d, Matrix.toEuclideanCLM (𝕜 := ℝ) (infoThetaTheta M) d⟫ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rwa [heq] at h1
  linarith

/-- Positive definiteness of the total Fisher information matrix implies strict positivity
`0 < j_eff` of the normalized efficient information. -/
theorem efficientInfo_pos (M : MakehamModel m p) (hI : (fisherInfoMatrix M).PosDef) :
    0 < efficientInfo M := by
  have hIθ := infoThetaTheta_posDef M hI
  let qStar := Matrix.toEuclideanCLM (𝕜 := ℝ) (infoThetaTheta M)⁻¹ (infoThetaKappa M)
  let vStar : EuclideanSpace ℝ (Fin (p + 1)) := consVec 1 (-qStar)
  have hv_ne : vStar.ofLp ≠ 0 := by
    intro h0
    have hzero := congrFun h0 0
    simp [vStar] at hzero
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hI
  have hpos := hI.2 (x := vStar.ofLp) hv_ne
  have hv_eq : star vStar.ofLp ⬝ᵥ (fisherInfoMatrix M).mulVec vStar.ofLp =
      ⟪vStar, Matrix.toEuclideanCLM (𝕜 := ℝ) (fisherInfoMatrix M) vStar⟫ := by
    simp only [star_trivial, vStar, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hwls : ⟪vStar, Matrix.toEuclideanCLM (𝕜 := ℝ) (fisherInfoMatrix M) vStar⟫ =
      wlsProjectionObj M qStar := by
    rw [wlsProjectionObj_eq_quadratic, fisherInfoMatrix_quadraticForm_block M 1 (-qStar),
      inner_neg_right, map_neg, inner_neg_left, inner_neg_right, neg_neg]
    ring
  have hmin := wlsProjectionObj_eq_efficientInfo_add M hIθ qStar
  simp only [qStar, sub_self, map_zero, inner_zero_left, add_zero] at hmin
  rw [hv_eq, hwls, hmin] at hpos
  exact hpos

/-- Characterization of positive efficient information: when `I_{θθ}` is positive definite and
`h_i(θ_0) > 0`, `j_eff > 0` if and only if no nuisance direction `q` satisfies `r_i^⊤ q = 1`
for all `i`. -/
theorem efficientInfo_pos_iff_not_mem_span (M : MakehamModel m p)
    (hh_pos : ∀ i : Fin m, 0 < M.h i M.theta0) (hIθ : (infoThetaTheta M).PosDef) :
    0 < efficientInfo M ↔ ¬ ∃ q : EuclideanSpace ℝ (Fin p), ∀ i : Fin m, ⟪gradH M i, q⟫ = 1 := by
  let qStar := Matrix.toEuclideanCLM (𝕜 := ℝ) (infoThetaTheta M)⁻¹ (infoThetaKappa M)
  have hmin : wlsProjectionObj M qStar = efficientInfo M := by
    have h1 := wlsProjectionObj_eq_efficientInfo_add M hIθ qStar
    simpa [qStar] using h1
  constructor
  · intro hpos ⟨q, hq⟩
    have hle := efficientInfo_le_wlsProjectionObj M hIθ q
    have hw0 : wlsProjectionObj M q = 0 := by
      rw [wlsProjectionObj_def]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [hq i]
    linarith
  · intro hno
    rw [← hmin, wlsProjectionObj_def]
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        0 ≤ (M.eBar i / M.h i M.theta0) * (1 - ⟪gradH M i, qStar⟫) ^ 2 :=
      fun i _ ↦ mul_nonneg (div_nonneg (M.eBar_pos i).le (hh_pos i).le) (sq_nonneg _)
    refine Finset.sum_pos' hnonneg ?_
    by_contra! hall
    apply hno
    refine ⟨qStar, fun i ↦ ?_⟩
    have h0 : (M.eBar i / M.h i M.theta0) * (1 - ⟪gradH M i, qStar⟫) ^ 2 = 0 :=
      le_antisymm (hall i (Finset.mem_univ i)) (hnonneg i (Finset.mem_univ i))
    have hw : 0 < M.eBar i / M.h i M.theta0 := div_pos (M.eBar_pos i) (hh_pos i)
    have hsq0 : 1 - ⟪gradH M i, qStar⟫ = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left hw.ne')
    linarith

end FisherInformationAlgebra

section HalfChiSquaredLaw

private instance instNullSingletonClassGaussianRealZeroOne :
    NullSingletonClass (gaussianReal 0 1) :=
  nullSingletonClass_gaussianReal (μ := 0) (by norm_num : (1 : ℝ≥0) ≠ 0)

private instance instIsProbabilityMeasureChiSquaredOne :
    IsProbabilityMeasure (chiSquaredMeasure 1) := by
  refine ⟨?_⟩
  have hmeas : Measurable (fun x : ℝ ↦ x ^ 2) := measurable_id.pow_const 2
  rw [← gaussianReal_map_sq, Measure.map_apply hmeas MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

/-- The limiting half-chi-squared mixture `(1 / 2) δ_0 + (1 / 2) χ²_1` is a probability measure. -/
instance instIsProbabilityMeasureHalfChiSqOne : IsProbabilityMeasure halfChiSqOneMeasure := by
  refine ⟨?_⟩
  rw [halfChiSqOneMeasure_def]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    measure_univ, mul_one]
  exact ENNReal.add_halves 1

/-- Upper-tail probability of the half-chi-squared limit at any strictly positive threshold
`c > 0`: `halfChiSqOneMeasure.real (Ioi c) = (1 / 2) * (chiSquaredMeasure 1).real (Ioi c)`. -/
theorem halfChiSqOneMeasure_real_Ioi {c : ℝ} (hc : 0 < c) :
    halfChiSqOneMeasure.real (Set.Ioi c) = (1 / 2) * (chiSquaredMeasure 1).real (Set.Ioi c) := by
  rw [halfChiSqOneMeasure_def]
  simp only [Measure.real, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ measurableSet_Ioi, Set.indicator_of_notMem
      (Set.notMem_Ioi.mpr hc.le), mul_zero, zero_add, ENNReal.toReal_mul,
    ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]

/-- Equality of upper tails `(1 / 2) P(V > c) = P(Z > √c)` for `V ~ χ²_1`, `Z ~ N(0, 1)`, and
`c > 0`. -/
theorem half_chiSquared_Ioi_eq_gaussianReal_Ioi_sqrt {c : ℝ} (hc : 0 < c) :
    (1 / 2) * (chiSquaredMeasure 1).real (Set.Ioi c) = (gaussianReal 0 1).real (Set.Ioi √c) := by
  have hsq_meas : Measurable (fun z : ℝ ↦ z ^ 2) := measurable_id.pow_const 2
  rw [← gaussianReal_map_sq, Measure.real, Measure.map_apply hsq_meas measurableSet_Ioi]
  have hpre : (fun z : ℝ ↦ z ^ 2) ⁻¹' Set.Ioi c = Set.Iio (-√c) ∪ Set.Ioi √c := by
    ext z
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_union, Set.mem_Iio]
    constructor
    · intro hz
      rcases lt_trichotomy z 0 with hneg | rfl | hpos
      · left
        have hlt : (√c) ^ 2 < (-z) ^ 2 := by rw [Real.sq_sqrt hc.le, neg_sq]; exact hz
        linarith [lt_of_pow_lt_pow_left₀ 2 (neg_nonneg.mpr hneg.le) hlt]
      · simp at hz; linarith
      · right
        have hlt : (√c) ^ 2 < z ^ 2 := by rw [Real.sq_sqrt hc.le]; exact hz
        exact lt_of_pow_lt_pow_left₀ 2 hpos.le hlt
    · rintro (hleft | hright)
      · have hpos : 0 < -z := by linarith [Real.sqrt_nonneg c]
        calc c = (√c) ^ 2 := (Real.sq_sqrt hc.le).symm
          _ < (-z) ^ 2 := pow_lt_pow_left₀ (by linarith) (Real.sqrt_nonneg c) two_ne_zero
          _ = z ^ 2 := neg_sq z
      · calc c = (√c) ^ 2 := (Real.sq_sqrt hc.le).symm
          _ < z ^ 2 := pow_lt_pow_left₀ hright (Real.sqrt_nonneg c) two_ne_zero
  have hdisj : Disjoint (Set.Iio (-√c)) (Set.Ioi √c) := by
    rw [Set.disjoint_left]
    intro z h1 h2
    simp only [Set.mem_Iio, Set.mem_Ioi] at h1 h2
    linarith [Real.sqrt_nonneg c]
  have hleft_real : (gaussianReal 0 1).real (Set.Iio (-√c)) =
      (gaussianReal 0 1).real (Set.Ioi √c) := by
    have h0 : (gaussianReal 0 1).real {-√c} = 0 := by simp [Measure.real]
    have hunion : Set.Iic (-√c) = Set.Iio (-√c) ∪ {-√c} := Set.Iio_union_right.symm
    have hiic : (gaussianReal 0 1).real (Set.Iio (-√c)) =
        (gaussianReal 0 1).real (Set.Iic (-√c)) := by
      rw [hunion, measureReal_union (Set.disjoint_singleton_right.mpr (lt_irrefl _))
        (measurableSet_singleton _), h0, add_zero]
    rw [hiic, ← cdf_eq_real, cdf_gaussianReal_zero_one_neg]
    have hioi : (gaussianReal 0 1).real (Set.Ioi √c) = 1 - (cdf (gaussianReal 0 1) √c : ℝ) := by
      rw [measureReal_Ioi_gaussianReal_eq_cdf 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0) √c]
      have harg : (0 - √c) / √(1 : ℝ≥0) = -√c := by simp
      rw [harg, cdf_gaussianReal_zero_one_neg]
    linarith
  rw [hpre]
  change (1 / 2) * (gaussianReal 0 1).real (Set.Iio (-√c) ∪ Set.Ioi √c) = _
  rw [measureReal_union hdisj measurableSet_Ioi, hleft_real]
  ring

private lemma gaussianReal_zero_one_Iic_zero :
    (gaussianReal 0 1) (Set.Iic 0) = 1 / 2 := by
  have hreal : (gaussianReal 0 1).real (Set.Iic 0) = 1 / 2 := by
    rw [← cdf_eq_real, cdf_gaussianReal_self 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)]
  have hne : (gaussianReal 0 1) (Set.Iic 0) ≠ ⊤ := measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal hne, ← Measure.real, hreal, one_div,
    ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

private lemma gaussianReal_zero_one_inter_Ioi_zero_sq {S : Set ℝ} (hS : MeasurableSet S) :
    (gaussianReal 0 1) ((fun z : ℝ ↦ z ^ 2) ⁻¹' S ∩ Set.Ioi 0) =
      (1 / 2) * (chiSquaredMeasure 1) S := by
  have hsq_meas : Measurable (fun z : ℝ ↦ z ^ 2) := measurable_id.pow_const 2
  have hneg : (gaussianReal 0 1).map Neg.neg = gaussianReal 0 1 := by
    have hlaw : HasLaw (-id) (gaussianReal 0 1) (gaussianReal 0 1) := by
      simpa using gaussianReal_neg (μ := 0) (v := 1) (HasLaw.id (μ := gaussianReal 0 1))
    exact hlaw.map_eq
  have hleft_eq : (gaussianReal 0 1) ((fun z : ℝ ↦ z ^ 2) ⁻¹' S ∩ Set.Iio 0) =
      (gaussianReal 0 1) ((fun z : ℝ ↦ z ^ 2) ⁻¹' S ∩ Set.Ioi 0) := by
    conv_lhs => rw [← hneg]
    rw [Measure.map_apply measurable_neg ((hsq_meas hS).inter measurableSet_Iio)]
    congr 1
    ext z
    simp
  have hzero : (gaussianReal 0 1) ((fun z : ℝ ↦ z ^ 2) ⁻¹' S ∩ {0}) = 0 :=
    measure_mono_null Set.inter_subset_right (measure_singleton 0)
  have huniv : ((fun z : ℝ ↦ z ^ 2) ⁻¹' S) =
      (((fun z : ℝ ↦ z ^ 2) ⁻¹' S ∩ Set.Iio 0) ∪
        ((fun z : ℝ ↦ z ^ 2) ⁻¹' S ∩ {0})) ∪
        ((fun z : ℝ ↦ z ^ 2) ⁻¹' S ∩ Set.Ioi 0) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_union, Set.mem_Iio,
      Set.mem_singleton_iff, Set.mem_Ioi]
    rcases lt_trichotomy z 0 with hlt | rfl | hgt <;> tauto
  have hsum : (chiSquaredMeasure 1) S =
      (gaussianReal 0 1) ((fun z : ℝ ↦ z ^ 2) ⁻¹' S ∩ Set.Ioi 0) +
        (gaussianReal 0 1) ((fun z : ℝ ↦ z ^ 2) ⁻¹' S ∩ Set.Ioi 0) := by
    rw [← gaussianReal_map_sq, Measure.map_apply hsq_meas hS]
    conv_lhs => rw [huniv]
    rw [measure_union _ ((hsq_meas hS).inter measurableSet_Ioi),
      measure_union _ ((hsq_meas hS).inter (measurableSet_singleton 0)),
      hleft_eq, hzero, add_zero]
    · rw [Set.disjoint_left]
      intro z h1 h2
      simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_singleton_iff] at h1 h2
      linarith
    · rw [Set.disjoint_left]
      intro z h1 h2
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Iio, Set.mem_singleton_iff,
        Set.mem_Ioi] at h1 h2
      rcases h1 with h1a | h1b
      · linarith [h1a.2, h2.2]
      · linarith [h1b.2, h2.2]
  rw [hsum, ← two_mul, ← mul_assoc, one_div,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

/-- **Pushforward representation of the half-chi-squared limit**: if `Z ~ N(0, 1)`, then
`max(Z, 0)^2` has distribution `(1 / 2) δ_0 + (1 / 2) χ²_1`. -/
theorem map_max_zero_sq_gaussianReal_eq_halfChiSqOneMeasure :
    (gaussianReal 0 1).map (fun z : ℝ ↦ (max z 0) ^ 2) = halfChiSqOneMeasure := by
  have hmeas_pos : Measurable (fun z : ℝ ↦ (max z 0) ^ 2) :=
    ((continuous_id.max continuous_const).pow 2).measurable
  refine Measure.ext fun S hS ↦ ?_
  rw [Measure.map_apply hmeas_pos hS, halfChiSqOneMeasure_def]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hsplit : (fun z : ℝ ↦ (max z 0) ^ 2) ⁻¹' S =
      ((fun z : ℝ ↦ (max z 0) ^ 2) ⁻¹' S ∩ Set.Iic 0) ∪
        ((fun z : ℝ ↦ (max z 0) ^ 2) ⁻¹' S ∩ Set.Ioi 0) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi]
    rcases le_or_gt z 0 with h | h <;> tauto
  have hdisj : Disjoint ((fun z : ℝ ↦ (max z 0) ^ 2) ⁻¹' S ∩ Set.Iic 0)
      ((fun z : ℝ ↦ (max z 0) ^ 2) ⁻¹' S ∩ Set.Ioi 0) := by
    rw [Set.disjoint_left]
    intro z h1 h2
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi] at h1 h2
    linarith
  have hpart2 : (fun z : ℝ ↦ (max z 0) ^ 2) ⁻¹' S ∩ Set.Ioi 0 =
      (fun z : ℝ ↦ z ^ 2) ⁻¹' S ∩ Set.Ioi 0 := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi]
    constructor
    · rintro ⟨hzS, hz⟩
      rw [max_eq_left hz.le] at hzS
      exact ⟨hzS, hz⟩
    · rintro ⟨hzS, hz⟩
      rw [max_eq_left hz.le]
      exact ⟨hzS, hz⟩
  rw [hsplit, measure_union hdisj ((hmeas_pos hS).inter measurableSet_Ioi), hpart2,
    gaussianReal_zero_one_inter_Ioi_zero_sq hS]
  congr 1
  by_cases h0 : (0 : ℝ) ∈ S
  · have hpart1 : (fun z : ℝ ↦ (max z 0) ^ 2) ⁻¹' S ∩ Set.Iic 0 = Set.Iic 0 := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, and_iff_right_iff_imp]
      intro hz
      rw [max_eq_right hz]
      simpa using h0
    rw [hpart1, gaussianReal_zero_one_Iic_zero, Measure.dirac_apply' _ hS,
      Set.indicator_of_mem h0]
    simp
  · have hpart1 : (fun z : ℝ ↦ (max z 0) ^ 2) ⁻¹' S ∩ Set.Iic 0 = ∅ := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro hzS hz
      rw [max_eq_right hz] at hzS
      apply h0
      simpa using hzS
    rw [hpart1, measure_empty, Measure.dirac_apply' _ hS, Set.indicator_of_notMem h0, mul_zero]

/-- Point mass at zero of `halfChiSqOneMeasure` equals `1 / 2`. -/
theorem halfChiSqOneMeasure_real_singleton_zero :
    halfChiSqOneMeasure.real {0} = 1 / 2 := by
  rw [halfChiSqOneMeasure_def]
  have hsq_meas : Measurable (fun z : ℝ ↦ z ^ 2) := measurable_id.pow_const 2
  have hchi0 : (chiSquaredMeasure 1) {0} = 0 := by
    rw [← gaussianReal_map_sq, Measure.map_apply hsq_meas (measurableSet_singleton 0)]
    have hpre : (fun z : ℝ ↦ z ^ 2) ⁻¹' {0} = {0} := by
      ext z; simp
    rw [hpre, measure_singleton 0]
  simp [Measure.real, hchi0]

end HalfChiSquaredLaw

end Papers.arxiv_2610_03685

end
