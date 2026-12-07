module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoxuan Wang, Xinchen Du, Sen Na,
   "Inference of Online Newton Methods with Nesterov's Accelerated Sketching", arXiv:2604.23436
   (v2), https://arxiv.org/abs/2604.23436. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2604_23436.OnlineNewton
public import Papers.arxiv_2604_23436.SpectralRecursion
public import Papers.arxiv_2604_23436.StepBoundsAndLyapunov

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Probability.ProductMeasure
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Kaczmarz Sketching, Streaming Regression Objective, and Trajectory (`d = 2, s = 1`)

Formalizes the `d = 2` equi-correlation regression objective, randomized Kaczmarz sketching
(`s = 1`, $S \sim \mathrm{Unif}\{e_1, e_2\}$), and product probability space / trajectory
(`main.tex:552`, `appendix.tex:1986–2002`) for `arXiv:2604.23436v2` under standard Lean axioms.

## Formalization notes

None.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2604_23436

/-! ### 1. Equi-Correlation Design Matrix and Randomized Kaczmarz Sketching (`d = 2, s = 1`) -/

section KaczmarzSketching

/-- Scaled equi-correlation population Hessian $B^\star = \begin{pmatrix} 3 & 1 \\ 1 & 3
\end{pmatrix}$ (`appendix.tex:1996`), with eigenvalues `2` and `4`. -/
def kaczmarzDesignMat : Matrix (Fin 2) (Fin 2) ℝ := !![3, 1; 1, 3]

/-- Definitional expansion of `kaczmarzDesignMat`. -/
theorem kaczmarzDesignMat_def : kaczmarzDesignMat = !![3, 1; 1, 3] := by rfl

/-- `kaczmarzDesignMat` is symmetric. -/
theorem isSymm_kaczmarzDesignMat : kaczmarzDesignMat.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [kaczmarzDesignMat_def]

private lemma quadForm_kaczmarzDesignMat_bounds (v : Fin 2 → ℝ) :
    2 * dotProduct v v ≤ dotProduct v (kaczmarzDesignMat *ᵥ v) ∧
      dotProduct v (kaczmarzDesignMat *ᵥ v) ≤ 4 * dotProduct v v := by
  have hvv : dotProduct v v = v 0 ^ 2 + v 1 ^ 2 := by simp [dotProduct, Fin.sum_univ_two, sq]
  have hBv : dotProduct v (kaczmarzDesignMat *ᵥ v) = 3 * v 0 ^ 2 + 2 * v 0 * v 1 + 3 * v 1 ^ 2 := by
    simp [kaczmarzDesignMat_def, dotProduct, mulVec, Fin.sum_univ_two]; ring
  rw [hvv, hBv]
  exact ⟨by nlinarith [sq_nonneg (v 0 + v 1)], by nlinarith [sq_nonneg (v 0 - v 1)]⟩

/-- For `κ ∈ [3/4, 5/4]`, `(1 : ℝ) • 1 ≤ κ • kaczmarzDesignMat ≤ (6 : ℝ) • 1`. -/
theorem smul_kaczmarzDesignMat_loewner_bounds {κ : ℝ} (hlo : 3 / 4 ≤ κ) (hhi : κ ≤ 5 / 4) :
    (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ κ • kaczmarzDesignMat ∧
      κ • kaczmarzDesignMat ≤ (6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hBs := isSymm_kaczmarzDesignMat
  refine ⟨Matrix.le_iff.mpr (PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr ((hBs.smul κ).sub (isSymm_one.smul 1))) fun v ↦ ?_),
    Matrix.le_iff.mpr (PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr ((isSymm_one.smul 6).sub (hBs.smul κ))) fun v ↦ ?_)⟩
  · have hnn : 0 ≤ dotProduct v v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
    simp only [star_trivial, sub_mulVec, smul_mulVec, one_smul, one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, sub_nonneg]
    nlinarith [(quadForm_kaczmarzDesignMat_bounds v).1]
  · have hnn : 0 ≤ dotProduct v v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
    simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, sub_nonneg]
    nlinarith [(quadForm_kaczmarzDesignMat_bounds v).2]

/-- Loewner bounds `(1 : ℝ) • 1 ≤ kaczmarzDesignMat ≤ (6 : ℝ) • 1`. -/
theorem kaczmarzDesignMat_loewner_bounds :
    (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ kaczmarzDesignMat ∧
      kaczmarzDesignMat ≤ (6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  simpa only [one_smul] using
    smul_kaczmarzDesignMat_loewner_bounds (κ := 1) (by norm_num) (by norm_num)

/-- Positive definiteness of `kaczmarzDesignMat`. -/
theorem posDef_kaczmarzDesignMat : kaczmarzDesignMat.PosDef :=
  posDef_of_smul_one_le one_pos kaczmarzDesignMat_loewner_bounds.1

/-- Euclidean operator norm bound `‖kaczmarzDesignMat‖ ≤ 6`. -/
theorem norm_kaczmarzDesignMat_le : ‖kaczmarzDesignMat‖ ≤ 6 := by
  have hpsd := posDef_kaczmarzDesignMat.posSemidef
  have heq : ‖kaczmarzDesignMat‖ = hpsd.isHermitian.isSymm.maxEigenvalue :=
    hpsd.maxEigenvalue_eq_l2_opNorm.symm
  rw [heq]
  refine hpsd.isHermitian.isSymm.maxEigenvalue_le_of_forall_le_dotProduct fun v ↦ ?_
  have hnn : 0 ≤ dotProduct v v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
  linarith [(quadForm_kaczmarzDesignMat_bounds v).2]

/-- Explicit inverse of `kaczmarzDesignMat`. -/
theorem inv_kaczmarzDesignMat : kaczmarzDesignMat⁻¹ = !![3 / 8, -1 / 8; -1 / 8, 3 / 8] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [kaczmarzDesignMat_def, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- Standard coordinate Kaczmarz sketching vectors $e_0 = (1, 0)^\top$ and $e_1 = (0, 1)^\top$ in
$\mathbb{R}^{2 \times 1}$ (`appendix.tex:2000`). -/
def kaczmarzAtom (b : Bool) : Matrix (Fin 2) (Fin 1) ℝ :=
  if b then Matrix.single 0 0 1 else Matrix.single 1 0 1

/-- Definitional expansion of `kaczmarzAtom`. -/
theorem kaczmarzAtom_def (b : Bool) :
    kaczmarzAtom b = if b then Matrix.single 0 0 1 else Matrix.single 1 0 1 := by rfl

/-- The Moore–Penrose pseudoinverse of `kaczmarzAtom b` is `(kaczmarzAtom b)ᵀ`. -/
theorem pinv_kaczmarzAtom (b : Bool) : (kaczmarzAtom b).pinv = (kaczmarzAtom b)ᵀ := by
  rw [pinv_eq_iff_isMoorePenroseInverse, isMoorePenroseInverse_iff]
  cases b <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
    try (rw [IsHermitian, conjTranspose_eq_transpose_of_trivial])
  all_goals (ext i j; fin_cases i <;> fin_cases j <;>
    simp [kaczmarzAtom_def, Matrix.mul_apply, Fin.sum_univ_two])

/-- Euclidean operator norm `‖kaczmarzAtom b‖ = 1`. -/
theorem norm_kaczmarzAtom (b : Bool) : ‖kaczmarzAtom b‖ = 1 := by
  refine le_antisymm ?_ ?_
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    cases b <;> simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, kaczmarzAtom_def,
      Matrix.mulVec, dotProduct]
  · let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    have hu : ‖u‖ = 1 := (sq_eq_one_iff.mp (by simp [EuclideanSpace.real_norm_sq_eq, u])
      ).resolve_right (by linarith [norm_nonneg u])
    have hAu : ‖(kaczmarzAtom b).toEuclideanLin u‖ = 1 := (sq_eq_one_iff.mp (by
      cases b <;> simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, kaczmarzAtom_def,
        Matrix.mulVec, dotProduct, u])).resolve_right (by
      linarith [norm_nonneg ((kaczmarzAtom b).toEuclideanLin u)])
    have h1 := (kaczmarzAtom b).l2_opNorm_mulVec u
    change ‖(kaczmarzAtom b).toEuclideanLin u‖ ≤ ‖kaczmarzAtom b‖ * ‖u‖ at h1
    rwa [hAu, hu, mul_one] at h1

/-- Euclidean operator norm `‖(kaczmarzAtom b).pinv‖ = 1`. -/
theorem norm_pinv_kaczmarzAtom (b : Bool) : ‖(kaczmarzAtom b).pinv‖ = 1 := by
  rw [pinv_kaczmarzAtom, ← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose,
    norm_kaczmarzAtom]

/-- Randomized Kaczmarz sketching distribution $S \sim \mathrm{Uniform}\{e_0, e_1\}$
(`appendix.tex:2000`). -/
noncomputable def kaczmarzLaw : Measure (Matrix (Fin 2) (Fin 1) ℝ) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (kaczmarzAtom true) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac (kaczmarzAtom false)

/-- Definitional expansion of `kaczmarzLaw`. -/
theorem kaczmarzLaw_def :
    kaczmarzLaw = (1 / 2 : ℝ≥0∞) • Measure.dirac (kaczmarzAtom true) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac (kaczmarzAtom false) := by rfl

instance isProbabilityMeasure_kaczmarzLaw : IsProbabilityMeasure kaczmarzLaw where
  measure_univ := by
    rw [kaczmarzLaw_def, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ]
    simp only [Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]; rw [ENNReal.add_halves]

/-- Every function on `Matrix (Fin 2) (Fin 1) ℝ` is `kaczmarzLaw`-integrable. -/
theorem integrable_kaczmarzLaw {E : Type*} [NormedAddCommGroup E]
    (g : Matrix (Fin 2) (Fin 1) ℝ → E) : Integrable g kaczmarzLaw := by
  rw [kaczmarzLaw_def]
  exact ((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
    ((integrable_dirac (by simp)).smul_measure (by simp))

/-- Explicit expectation formula under `kaczmarzLaw`. -/
theorem integral_kaczmarzLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (g : Matrix (Fin 2) (Fin 1) ℝ → E) :
    ∫ S, g S ∂kaczmarzLaw =
      (1 / 2 : ℝ) • g (kaczmarzAtom true) + (1 / 2 : ℝ) • g (kaczmarzAtom false) := by
  rw [kaczmarzLaw_def, integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
      ((integrable_dirac (by simp)).smul_measure (by simp)), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac,
    show ((1 / 2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) by norm_num]

private lemma pinv_fin_one_of_ne_zero {a : ℝ} (ha : a ≠ 0) :
    (Matrix.of fun (_ _ : Fin 1) ↦ a).pinv = Matrix.of fun (_ _ : Fin 1) ↦ a⁻¹ := by
  rw [pinv_eq_iff_isMoorePenroseInverse, isMoorePenroseInverse_iff]
  refine ⟨by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply],
    by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]; field_simp [ha], ?_, ?_⟩ <;>
    (rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
     ext i j; fin_cases i; fin_cases j; rfl)

private lemma kaczmarzAtom_gram {κ : ℝ} (b : Bool) :
    (kaczmarzAtom b)ᵀ * (κ • kaczmarzDesignMat) ^ 2 * kaczmarzAtom b =
      Matrix.of fun (_ _ : Fin 1) ↦ 10 * κ ^ 2 := by
  ext i j; fin_cases i; fin_cases j
  cases b <;>
    (simp [sq, kaczmarzAtom_def, kaczmarzDesignMat_def, Matrix.mul_apply, Fin.sum_univ_two]; ring)

/-- Explicit sketching projection `sketchProj (κ • kaczmarzDesignMat) (kaczmarzAtom true)`. -/
theorem sketchProj_smul_kaczmarzDesignMat_true {κ : ℝ} (hκ : κ ≠ 0) :
    sketchProj (κ • kaczmarzDesignMat) (kaczmarzAtom true) =
      !![9 / 10, 3 / 10; 3 / 10, 1 / 10] := by
  rw [sketchProj_def, kaczmarzAtom_gram true, pinv_fin_one_of_ne_zero (by positivity)]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [kaczmarzAtom_def, kaczmarzDesignMat_def, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.vecMul, dotProduct] <;> field_simp [hκ]; norm_num

/-- Explicit sketching projection `sketchProj (κ • kaczmarzDesignMat) (kaczmarzAtom false)`. -/
theorem sketchProj_smul_kaczmarzDesignMat_false {κ : ℝ} (hκ : κ ≠ 0) :
    sketchProj (κ • kaczmarzDesignMat) (kaczmarzAtom false) =
      !![1 / 10, 3 / 10; 3 / 10, 9 / 10] := by
  rw [sketchProj_def, kaczmarzAtom_gram false, pinv_fin_one_of_ne_zero (by positivity)]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [kaczmarzAtom_def, kaczmarzDesignMat_def, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.vecMul, dotProduct] <;> field_simp [hκ]; norm_num

/-- Limiting expected sketching projection $Z^\star = \begin{pmatrix} 1/2 & 3/10 \\ 3/10 & 1/2
\end{pmatrix}$ under `kaczmarzLaw`. -/
noncomputable def kaczmarzExpectedProj : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / 2, 3 / 10; 3 / 10, 1 / 2]

/-- Definitional expansion of `kaczmarzExpectedProj`. -/
theorem kaczmarzExpectedProj_def : kaczmarzExpectedProj = !![1 / 2, 3 / 10; 3 / 10, 1 / 2] := by rfl

/-- Scale-invariant expected projection for `κ ≠ 0`. -/
theorem expectedSketchProj_smul_kaczmarzDesignMat {κ : ℝ} (hκ : κ ≠ 0) :
    expectedSketchProj kaczmarzLaw (κ • kaczmarzDesignMat) id = kaczmarzExpectedProj := by
  rw [expectedSketchProj_def, integral_kaczmarzLaw]; dsimp only [id_eq]
  rw [sketchProj_smul_kaczmarzDesignMat_true hκ, sketchProj_smul_kaczmarzDesignMat_false hκ]
  ext i j; fin_cases i <;> fin_cases j <;> simp [kaczmarzExpectedProj_def] <;> norm_num

/-- Expected sketching projection at `kaczmarzDesignMat`. -/
theorem expectedSketchProj_kaczmarzDesignMat :
    expectedSketchProj kaczmarzLaw kaczmarzDesignMat id = kaczmarzExpectedProj := by
  simpa only [one_smul] using expectedSketchProj_smul_kaczmarzDesignMat one_ne_zero

private lemma loewner_lo_kaczmarzExpectedProj :
    (1 / 5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ kaczmarzExpectedProj := by
  have hs : kaczmarzExpectedProj.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [kaczmarzExpectedProj_def]
  rw [Matrix.le_iff]
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (hs.sub (isSymm_one.smul (1 / 5)))) fun a ↦ ?_
  have ha : dotProduct a (kaczmarzExpectedProj *ᵥ a) - (1 / 5) * dotProduct a a =
      (3 / 10) * (a 0 + a 1) ^ 2 := by
    simp [kaczmarzExpectedProj_def, dotProduct, mulVec, Fin.sum_univ_two]; ring
  rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, ha]; positivity

/-- Uniform Loewner lower bound `(1 / 5 : ℝ) • 1 ≤ expectedSketchProj ...` for `κ ≠ 0`. -/
theorem expectedSketchProj_smul_kaczmarzDesignMat_lo {κ : ℝ} (hκ : κ ≠ 0) :
    (1 / 5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤
      expectedSketchProj kaczmarzLaw (κ • kaczmarzDesignMat) id := by
  rw [expectedSketchProj_smul_kaczmarzDesignMat hκ]; exact loewner_lo_kaczmarzExpectedProj

/-- Loewner lower bound `(1 / 5 : ℝ) • 1 ≤ expectedSketchProj kaczmarzLaw kaczmarzDesignMat id`. -/
theorem expectedSketchProj_kaczmarzDesignMat_lo :
    (1 / 5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤
      expectedSketchProj kaczmarzLaw kaczmarzDesignMat id := by
  simpa only [one_smul] using expectedSketchProj_smul_kaczmarzDesignMat_lo one_ne_zero

/-- Exact lower spectral parameter `sketchParamMu kaczmarzLaw (κ • kaczmarzDesignMat) = 1 / 5`. -/
theorem sketchParamMu_smul_kaczmarzDesignMat {κ : ℝ} (hκ : κ ≠ 0) :
    sketchParamMu kaczmarzLaw (κ • kaczmarzDesignMat) = 1 / 5 := by
  have hBs : (κ • kaczmarzDesignMat).IsSymm := isSymm_kaczmarzDesignMat.smul κ
  have hZeq : expectedSketchProj kaczmarzLaw (κ • kaczmarzDesignMat) id = kaczmarzExpectedProj :=
    expectedSketchProj_smul_kaczmarzDesignMat hκ
  have hZsymm : kaczmarzExpectedProj.IsSymm := hZeq ▸ isSymm_expectedSketchProj hBs
  rw [sketchParamMu_eq_paramMu hBs]
  have hge : 1 / 5 ≤ paramMu (expectedSketchProj kaczmarzLaw (κ • kaczmarzDesignMat) id)
      (isSymm_expectedSketchProj hBs) :=
    le_paramMu_of_smul_one_le _ (expectedSketchProj_smul_kaczmarzDesignMat_lo hκ)
  have hle : paramMu (expectedSketchProj kaczmarzLaw (κ • kaczmarzDesignMat) id)
      (isSymm_expectedSketchProj hBs) ≤ 1 / 5 := by
    rw [paramMu_def, show (isSymm_expectedSketchProj (μ_S := kaczmarzLaw) hBs).minEigenvalue =
        hZsymm.minEigenvalue from by congr 1]
    have hray := hZsymm.minEigenvalue_mul_dotProduct_le ![1, -1]
    rw [show dotProduct (![1, -1] : Fin 2 → ℝ) ![1, -1] = 2 by
        simp [dotProduct, Fin.sum_univ_two]; norm_num,
      show dotProduct (![1, -1] : Fin 2 → ℝ) (kaczmarzExpectedProj *ᵥ ![1, -1]) = 2 / 5 by
        simp [kaczmarzExpectedProj_def, dotProduct, mulVec, Fin.sum_univ_two]; norm_num] at hray
    linarith
  exact le_antisymm hle hge

/-- Exact lower spectral parameter `sketchParamMu kaczmarzLaw kaczmarzDesignMat = 1 / 5`. -/
theorem sketchParamMu_kaczmarzDesignMat : sketchParamMu kaczmarzLaw kaczmarzDesignMat = 1 / 5 := by
  simpa only [one_smul] using sketchParamMu_smul_kaczmarzDesignMat one_ne_zero

private lemma expectedSketchSecondMoment_smul_kaczmarzDesignMat {κ : ℝ} (hκ : κ ≠ 0) :
    expectedSketchSecondMoment kaczmarzLaw (κ • kaczmarzDesignMat) id =
      (2 : ℝ) • kaczmarzExpectedProj := by
  have hinv : kaczmarzExpectedProj⁻¹ = !![25 / 8, -15 / 8; -15 / 8, 25 / 8] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [kaczmarzExpectedProj_def, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  rw [expectedSketchSecondMoment_def, expectedSketchProj_smul_kaczmarzDesignMat hκ, hinv,
    integral_kaczmarzLaw]; dsimp only [id_eq]
  rw [sketchProj_smul_kaczmarzDesignMat_true hκ, sketchProj_smul_kaczmarzDesignMat_false hκ]
  ext i j; fin_cases i <;> fin_cases j <;> simp [kaczmarzExpectedProj_def] <;> norm_num

/-- Exact upper spectral parameter `sketchParamNu kaczmarzLaw (κ • kaczmarzDesignMat) = 2`. -/
theorem sketchParamNu_smul_kaczmarzDesignMat {κ : ℝ} (hκ : κ ≠ 0) :
    sketchParamNu kaczmarzLaw (κ • kaczmarzDesignMat) = 2 := by
  change paramNu (expectedSketchProj kaczmarzLaw (κ • kaczmarzDesignMat) id)
    (expectedSketchSecondMoment kaczmarzLaw (κ • kaczmarzDesignMat) id) = 2
  rw [expectedSketchProj_smul_kaczmarzDesignMat hκ,
    expectedSketchSecondMoment_smul_kaczmarzDesignMat hκ]
  have hZ_pd := posDef_of_smul_one_le (by norm_num) loewner_lo_kaczmarzExpectedProj
  have hA_psd : ((2 : ℝ) • kaczmarzExpectedProj).PosSemidef := hZ_pd.posSemidef.smul zero_le_two
  refine le_antisymm (paramNu_le_of_le_smul hZ_pd hA_psd le_rfl) ?_
  have hray := dotProduct_mulVec_le_paramNu_mul hZ_pd hA_psd ![1, 0]
  rw [show dotProduct (![1, 0] : Fin 2 → ℝ) (((2 : ℝ) • kaczmarzExpectedProj) *ᵥ ![1, 0]) = 1 by
      simp [kaczmarzExpectedProj_def, dotProduct, mulVec, Fin.sum_univ_two],
    show dotProduct (![1, 0] : Fin 2 → ℝ) (kaczmarzExpectedProj *ᵥ ![1, 0]) = 1 / 2 by
      simp [kaczmarzExpectedProj_def, dotProduct, mulVec, Fin.sum_univ_two]] at hray
  linarith

/-- Exact upper spectral parameter `sketchParamNu kaczmarzLaw kaczmarzDesignMat = 2`. -/
theorem sketchParamNu_kaczmarzDesignMat : sketchParamNu kaczmarzLaw kaczmarzDesignMat = 2 := by
  simpa only [one_smul] using sketchParamNu_smul_kaczmarzDesignMat one_ne_zero

/-- Exact Nesterov momentum parameter `sketchParamGamma ... = Real.sqrt (5 / 2)` for `κ ≠ 0`. -/
theorem sketchParamGamma_smul_kaczmarzDesignMat {κ : ℝ} (hκ : κ ≠ 0) :
    sketchParamGamma kaczmarzLaw (κ • kaczmarzDesignMat) = Real.sqrt (5 / 2) := by
  change paramGamma (sketchParamMu kaczmarzLaw (κ • kaczmarzDesignMat))
    (sketchParamNu kaczmarzLaw (κ • kaczmarzDesignMat)) = Real.sqrt (5 / 2)
  rw [sketchParamMu_smul_kaczmarzDesignMat hκ, sketchParamNu_smul_kaczmarzDesignMat hκ,
    paramGamma_def]
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num

/-- Exact Nesterov acceleration factor `sketchParamGamma ... = Real.sqrt (5 / 2)`. -/
theorem sketchParamGamma_kaczmarzDesignMat :
    sketchParamGamma kaczmarzLaw kaczmarzDesignMat = Real.sqrt (5 / 2) := by
  simpa only [one_smul] using sketchParamGamma_smul_kaczmarzDesignMat one_ne_zero

/-- **Strict Nesterov acceleration**: `1 < sketchParamGamma kaczmarzLaw kaczmarzDesignMat`. -/
theorem one_lt_sketchParamGamma_kaczmarzDesignMat :
    1 < sketchParamGamma kaczmarzLaw kaczmarzDesignMat := by
  rw [sketchParamGamma_kaczmarzDesignMat, ← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)

/-- Concrete inner sketching iteration count `τ = 26`. -/
def kaczmarzInnerSteps : ℕ := 26

/-- Definitional expansion of `kaczmarzInnerSteps`. -/
theorem kaczmarzInnerSteps_def : kaczmarzInnerSteps = 26 := by rfl

/-- `2 ≤ kaczmarzInnerSteps`. -/
theorem two_le_kaczmarzInnerSteps : 2 ≤ kaczmarzInnerSteps := by rw [kaczmarzInnerSteps_def]; decide

/-- Arithmetic contraction check `(26 : ℝ) * (1 - √((1/5)/2)) ^ 24 ≤ 1 / (4 * 6)`. -/
theorem kaczmarz_tau_contraction_arith :
    (kaczmarzInnerSteps : ℝ) * (1 - Real.sqrt ((1 / 5 : ℝ) / 2)) ^ (kaczmarzInnerSteps - 2) ≤
      (1 : ℝ) / (4 * 6) := by
  rw [kaczmarzInnerSteps_def]
  have hge : (1 / 4 : ℝ) ≤ Real.sqrt ((1 / 5 : ℝ) / 2) :=
    (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  have hle : Real.sqrt ((1 / 5 : ℝ) / 2) ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 24)
    (by norm_num)).trans (by norm_num : (26 : ℝ) * (3 / 4) ^ 24 ≤ 1 / (4 * 6))

end KaczmarzSketching

/-! ### 2. Streaming Linear Regression Objective and Non-Zero Gradient/Hessian Noise -/

section StreamingRegressionObjective

/-- Streaming sample space `Bool × Bool`, encoding a pair of independent Rademacher innovations. -/
abbrev KaczmarzSample : Type := Bool × Bool

/-- Uniform probability measure `(1 / 4 : ℝ≥0∞) • Measure.count` on `KaczmarzSample`. -/
noncomputable def kaczmarzSampleLaw : Measure KaczmarzSample := (1 / 4 : ℝ≥0∞) • Measure.count

/-- Definitional expansion of `kaczmarzSampleLaw`. -/
theorem kaczmarzSampleLaw_def : kaczmarzSampleLaw = (1 / 4 : ℝ≥0∞) • Measure.count := by rfl

instance isProbabilityMeasure_kaczmarzSampleLaw : IsProbabilityMeasure kaczmarzSampleLaw where
  measure_univ := by
    rw [kaczmarzSampleLaw_def, smul_apply, Measure.count_univ]
    simp only [ENat.card_eq_coe_fintype_card, Fintype.card_prod, Fintype.card_bool, smul_eq_mul]
    norm_num; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Explicit expectation formula under `kaczmarzSampleLaw`. -/
theorem integral_kaczmarzSampleLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (g : KaczmarzSample → E) :
    ∫ z, g z ∂kaczmarzSampleLaw =
      (1 / 4 : ℝ) • (g (true, true) + g (true, false) + g (false, true) + g (false, false)) := by
  rw [kaczmarzSampleLaw_def, integral_smul_measure, integral_count,
    show ((1 / 4 : ℝ≥0∞)).toReal = (1 / 4 : ℝ) by norm_num]
  congr 1; simp only [Fintype.sum_prod_type, Fintype.sum_bool]; abel

/-- Rademacher sign `±1` associated with a Boolean bit. -/
noncomputable def rademacherSign (b : Bool) : ℝ := if b then 1 else -1

/-- Definitional expansion of `rademacherSign`. -/
theorem rademacherSign_def (b : Bool) : rademacherSign b = if b then 1 else -1 := by rfl

/-- Sample Hessian scale `1 + (1/4) * rademacherSign z.1 ∈ {3/4, 5/4}` with unit expectation. -/
noncomputable def sampleScale (z : KaczmarzSample) : ℝ := 1 + (1 / 4 : ℝ) * rademacherSign z.1

/-- Definitional expansion of `sampleScale`. -/
theorem sampleScale_def (z : KaczmarzSample) :
    sampleScale z = 1 + (1 / 4 : ℝ) * rademacherSign z.1 := by rfl

/-- Uniform bounds `sampleScale z ∈ [3/4, 5/4]` and `|sampleScale z - 1| = 1/4`. -/
theorem sampleScale_bounds (z : KaczmarzSample) :
    3 / 4 ≤ sampleScale z ∧ sampleScale z ≤ 5 / 4 ∧ |sampleScale z - 1| = 1 / 4 := by
  rcases z with ⟨b₁, _⟩; cases b₁ <;> simp [sampleScale_def, rademacherSign_def] <;> norm_num

/-- Centered Rademacher linear-observation noise vector in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def sampleNoiseVec (z : KaczmarzSample) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![rademacherSign z.1, rademacherSign z.2]

/-- Definitional expansion of `sampleNoiseVec`. -/
theorem sampleNoiseVec_def (z : KaczmarzSample) :
    sampleNoiseVec z = WithLp.toLp 2 ![rademacherSign z.1, rademacherSign z.2] := by rfl

private lemma norm_sampleNoiseVec_sq (z : KaczmarzSample) : ‖sampleNoiseVec z‖ ^ 2 = 2 := by
  rcases z with ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;>
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, sampleNoiseVec_def, rademacherSign_def]
    <;> norm_num

/-- Norm bound `‖sampleNoiseVec z‖ ≤ 2`. -/
theorem norm_sampleNoiseVec_le_two (z : KaczmarzSample) : ‖sampleNoiseVec z‖ ≤ 2 :=
  (sq_le_sq₀ (norm_nonneg _) zero_le_two).mp (by rw [norm_sampleNoiseVec_sq]; norm_num)

/-- Population linear-regression squared-loss objective $f(x) = \frac{1}{2} \langle B^\star x, x
\rangle$ (`appendix.tex:1988`) with unique minimizer $x^\star = 0$. -/
noncomputable def kaczmarzPopObj (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ⟪kaczmarzDesignMat.toEuclideanLin x, x⟫_ℝ

/-- Definitional expansion of `kaczmarzPopObj`. -/
theorem kaczmarzPopObj_def (x : EuclideanSpace ℝ (Fin 2)) :
    kaczmarzPopObj x = (1 / 2 : ℝ) * ⟪kaczmarzDesignMat.toEuclideanLin x, x⟫_ℝ := by rfl

/-- Constant population Hessian `kaczmarzPopHess x = kaczmarzDesignMat`. -/
def kaczmarzPopHess (_ : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ := kaczmarzDesignMat

/-- Definitional expansion of `kaczmarzPopHess`. -/
theorem kaczmarzPopHess_def (x : EuclideanSpace ℝ (Fin 2)) :
    kaczmarzPopHess x = kaczmarzDesignMat := by rfl

/-- Streaming sample squared-loss objective (`appendix.tex:1988`). -/
noncomputable def kaczmarzSampleObj (x : EuclideanSpace ℝ (Fin 2)) (z : KaczmarzSample) : ℝ :=
  (1 / 2 : ℝ) * sampleScale z * ⟪kaczmarzDesignMat.toEuclideanLin x, x⟫_ℝ -
    ⟪sampleNoiseVec z, x⟫_ℝ

/-- Definitional expansion of `kaczmarzSampleObj`. -/
theorem kaczmarzSampleObj_def (x : EuclideanSpace ℝ (Fin 2)) (z : KaczmarzSample) :
    kaczmarzSampleObj x z = (1 / 2 : ℝ) * sampleScale z *
      ⟪kaczmarzDesignMat.toEuclideanLin x, x⟫_ℝ - ⟪sampleNoiseVec z, x⟫_ℝ := by rfl

/-- Streaming sample Hessian `kaczmarzSampleHess x z = sampleScale z • kaczmarzDesignMat`. -/
noncomputable def kaczmarzSampleHess (_ : EuclideanSpace ℝ (Fin 2)) (z : KaczmarzSample) :
    Matrix (Fin 2) (Fin 2) ℝ := sampleScale z • kaczmarzDesignMat

/-- Definitional expansion of `kaczmarzSampleHess`. -/
theorem kaczmarzSampleHess_def (x : EuclideanSpace ℝ (Fin 2)) (z : KaczmarzSample) :
    kaczmarzSampleHess x z = sampleScale z • kaczmarzDesignMat := by rfl

private lemma hasGradient_and_hessian_quad {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsSymm)
    (v : EuclideanSpace ℝ (Fin 2)) :
    let Q := fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ⟪M.toEuclideanLin x, x⟫_ℝ - ⟪v, x⟫_ℝ
    (∀ x, gradient Q x = M.toEuclideanLin x - v) ∧ HasSymmHessian Q (fun _ ↦ M) := by
  intro Q; let L := M.toEuclideanLin.toContinuousLinearMap
  have hsymm : ∀ u w : EuclideanSpace ℝ (Fin 2),
      ⟪M.toEuclideanLin u, w⟫_ℝ = ⟪M.toEuclideanLin w, u⟫_ℝ := fun u w ↦ by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change dotProduct w.ofLp (M *ᵥ u.ofLp) = dotProduct u.ofLp (M *ᵥ w.ofLp)
    rw [dotProduct_comm w.ofLp, ← hM.eq, ← vecMul_transpose, ← dotProduct_mulVec,
      transpose_transpose, hM.eq]
  have hgrad_eq : ∀ x, gradient Q x = M.toEuclideanLin x - v := fun x ↦ by
    refine HasGradientAt.gradient ?_; rw [hasGradientAt_iff_hasFDerivAt]
    refine (((L.hasFDerivAt (x := x)).inner ℝ (hasFDerivAt_id x)).const_mul (1 / 2 : ℝ) |>.sub
      (innerSL ℝ v).hasFDerivAt).congr_fderiv ?_
    ext h
    simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
      innerSL_apply_apply, InnerProductSpace.toDual_apply_apply, inner_sub_left, smul_eq_mul, L,
      LinearMap.coe_toContinuousLinearMap']
    change 1 / 2 * (⟪M.toEuclideanLin x, h⟫_ℝ + ⟪M.toEuclideanLin h, x⟫_ℝ) - ⟪v, h⟫_ℝ =
      ⟪M.toEuclideanLin x, h⟫_ℝ - ⟪v, h⟫_ℝ
    rw [hsymm h x]; ring
  refine ⟨hgrad_eq, (contDiff_const.mul (isBoundedBilinearMap_inner.contDiff.comp
      (L.contDiff.prodMk contDiff_id))).sub (innerSL ℝ v).contDiff, fun x ↦ ⟨?_, hM⟩⟩
  rw [show gradient Q = fun u ↦ L u - v from funext hgrad_eq]
  exact ((L.hasFDerivAt (x := x)).sub_const v).fderiv

private lemma kaczmarzSampleObj_eq_quad (z : KaczmarzSample) :
    (fun u ↦ kaczmarzSampleObj u z) = fun u ↦
      (1 / 2 : ℝ) * ⟪(sampleScale z • kaczmarzDesignMat).toEuclideanLin u, u⟫_ℝ -
        ⟪sampleNoiseVec z, u⟫_ℝ := by
  ext u
  rw [kaczmarzSampleObj_def, map_smul, LinearMap.smul_apply, inner_smul_left, RCLike.conj_to_real]
  ring

/-- Exact population gradient formula `gradient kaczmarzPopObj x =
kaczmarzDesignMat.toEuclideanLin x`. -/
theorem gradient_kaczmarzPopObj (x : EuclideanSpace ℝ (Fin 2)) :
    gradient kaczmarzPopObj x = kaczmarzDesignMat.toEuclideanLin x := by
  have hQ : kaczmarzPopObj = fun u ↦ (1 / 2 : ℝ) * ⟪kaczmarzDesignMat.toEuclideanLin u, u⟫_ℝ -
      ⟪(0 : EuclideanSpace ℝ (Fin 2)), u⟫_ℝ := by ext u; simp [kaczmarzPopObj_def]
  rw [hQ, (hasGradient_and_hessian_quad isSymm_kaczmarzDesignMat 0).1 x, sub_zero]

/-- `xStar = 0` is the unique stationary point of `kaczmarzPopObj`. -/
@[simp]
theorem gradient_kaczmarzPopObj_zero : gradient kaczmarzPopObj 0 = 0 := by
  rw [gradient_kaczmarzPopObj, map_zero]

/-- Exact sample gradient formula. -/
theorem gradient_kaczmarzSampleObj (x : EuclideanSpace ℝ (Fin 2)) (z : KaczmarzSample) :
    gradient (fun u ↦ kaczmarzSampleObj u z) x =
      (sampleScale z • kaczmarzDesignMat).toEuclideanLin x - sampleNoiseVec z := by
  rw [kaczmarzSampleObj_eq_quad z,
    (hasGradient_and_hessian_quad (isSymm_kaczmarzDesignMat.smul (sampleScale z))
      (sampleNoiseVec z)).1 x]

/-- Verification of Assumption 3.1 (`IsStochasticObjective`) with `(γ_H, Υ_H, Υ_L) = (1, 6, 0)`. -/
theorem isStochasticObjective_kaczmarz :
    IsStochasticObjective kaczmarzPopObj kaczmarzPopHess kaczmarzSampleObj kaczmarzSampleHess
      1 6 0 := by
  have hpopH : HasSymmHessian kaczmarzPopObj kaczmarzPopHess := by
    rw [show kaczmarzPopObj = fun u ↦ (1 / 2 : ℝ) * ⟪kaczmarzDesignMat.toEuclideanLin u, u⟫_ℝ -
        ⟪(0 : EuclideanSpace ℝ (Fin 2)), u⟫_ℝ by ext u; simp [kaczmarzPopObj_def],
      show kaczmarzPopHess = fun _ ↦ kaczmarzDesignMat from rfl]
    exact (hasGradient_and_hessian_quad isSymm_kaczmarzDesignMat 0).2
  refine ⟨⟨one_pos, by norm_num, le_rfl, hpopH, fun _ ↦ kaczmarzDesignMat_loewner_bounds,
    fun _ _ ↦ by simp [kaczmarzPopHess_def]⟩, fun z ↦ ⟨?_, fun _ ↦ ?_⟩⟩
  · rw [kaczmarzSampleObj_eq_quad z,
      show (fun u ↦ kaczmarzSampleHess u z) = fun _ ↦ sampleScale z • kaczmarzDesignMat from rfl]
    exact (hasGradient_and_hessian_quad (isSymm_kaczmarzDesignMat.smul (sampleScale z))
      (sampleNoiseVec z)).2
  · rw [kaczmarzSampleHess_def]
    exact smul_kaczmarzDesignMat_loewner_bounds (sampleScale_bounds z).1 (sampleScale_bounds z).2.1

/-- **Non-zero random gradient noise** at `xStar = 0` for every sample realization `z`. -/
theorem kaczmarz_grad_noise_ne_zero (z : KaczmarzSample) :
    gradient (fun u ↦ kaczmarzSampleObj u z) 0 ≠ 0 := by
  rw [gradient_kaczmarzSampleObj, map_zero, zero_sub, neg_ne_zero]
  intro h0; have hsq := norm_sampleNoiseVec_sq z; rw [h0, norm_zero] at hsq; norm_num at hsq

/-- Existential witness of non-zero gradient noise at `xStar = 0`. -/
theorem exists_kaczmarz_grad_noise_ne_zero :
    ∃ z : KaczmarzSample, gradient (fun u ↦ kaczmarzSampleObj u z) 0 ≠ 0 :=
  ⟨(true, true), kaczmarz_grad_noise_ne_zero (true, true)⟩

/-- **Non-zero random Hessian noise** for every point `x` and sample `z`. -/
theorem kaczmarz_hess_noise_ne_zero (x : EuclideanSpace ℝ (Fin 2)) (z : KaczmarzSample) :
    kaczmarzSampleHess x z ≠ kaczmarzPopHess x := by
  intro heq; have h00 := congrFun (congrFun heq 0) 0
  rcases z with ⟨b₁, _⟩; cases b₁ <;>
    simp [kaczmarzSampleHess_def, kaczmarzPopHess_def, kaczmarzDesignMat_def, sampleScale_def,
      rademacherSign_def] at h00

/-- Existential witness of non-zero Hessian noise at `xStar = 0`. -/
theorem exists_kaczmarz_hess_noise_ne_zero :
    ∃ z : KaczmarzSample, kaczmarzSampleHess 0 z ≠ kaczmarzPopHess 0 :=
  ⟨(true, true), kaczmarz_hess_noise_ne_zero 0 (true, true)⟩

end StreamingRegressionObjective

/-! ### 3. Countable Product Probability Space, Filtration, and Online Newton Trajectory -/

section ProbabilitySpaceAndTrajectory

/-- Countable coordinate index type `ℕ ⊕ (ℕ × Fin τ)`. -/
abbrev KaczmarzIndex (τ : ℕ) : Type := ℕ ⊕ (ℕ × Fin τ)

/-- Coordinate fiber type at index `i`. -/
abbrev KaczmarzFiber (τ : ℕ) : KaczmarzIndex τ → Type
  | Sum.inl _ => KaczmarzSample
  | Sum.inr _ => Matrix (Fin 2) (Fin 1) ℝ

instance instMeasurableSpaceKaczmarzFiber (τ : ℕ) :
    (i : KaczmarzIndex τ) → MeasurableSpace (KaczmarzFiber τ i)
  | Sum.inl _ => inferInstance
  | Sum.inr _ => inferInstance

/-- Canonical countable product sample space `Π i, KaczmarzFiber τ i`. -/
abbrev KaczmarzProbSpace (τ : ℕ) : Type := (i : KaczmarzIndex τ) → KaczmarzFiber τ i

/-- Coordinate marginal probability measure family on `KaczmarzIndex τ`. -/
@[expose] noncomputable def kaczmarzCoordLaw (τ : ℕ) :
    (i : KaczmarzIndex τ) → Measure (KaczmarzFiber τ i)
  | Sum.inl _ => kaczmarzSampleLaw
  | Sum.inr _ => kaczmarzLaw

@[expose] instance isProbabilityMeasure_kaczmarzCoordLaw (τ : ℕ) :
    (i : KaczmarzIndex τ) → IsProbabilityMeasure (kaczmarzCoordLaw τ i)
  | Sum.inl _ => isProbabilityMeasure_kaczmarzSampleLaw
  | Sum.inr _ => isProbabilityMeasure_kaczmarzLaw

/-- Infinite product probability measure `Measure.infinitePi (kaczmarzCoordLaw τ)`. -/
noncomputable def kaczmarzProbMeasure (τ : ℕ) : Measure (KaczmarzProbSpace τ) :=
  Measure.infinitePi (kaczmarzCoordLaw τ)

/-- Definitional expansion of `kaczmarzProbMeasure`. -/
theorem kaczmarzProbMeasure_def (τ : ℕ) :
    kaczmarzProbMeasure τ = Measure.infinitePi (kaczmarzCoordLaw τ) := by rfl

instance isProbabilityMeasure_kaczmarzProbMeasure (τ : ℕ) :
    IsProbabilityMeasure (kaczmarzProbMeasure τ) := by
  rw [kaczmarzProbMeasure_def]; infer_instance

/-- Coordinate history finset up to time `t` on `KaczmarzIndex τ`. -/
def kaczmarzHistFinset (τ t : ℕ) : Finset (KaczmarzIndex τ) :=
  (Finset.range t).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
    ((Finset.range t ×ˢ (Finset.univ : Finset (Fin τ))).map ⟨Sum.inr, Sum.inr_injective⟩)

/-- Membership of `Sum.inl k` in `kaczmarzHistFinset τ t`. -/
@[simp]
theorem mem_kaczmarzHistFinset_inl {τ t k : ℕ} :
    (Sum.inl k : KaczmarzIndex τ) ∈ kaczmarzHistFinset τ t ↔ k < t := by simp [kaczmarzHistFinset]

/-- Membership of `Sum.inr (k, j)` in `kaczmarzHistFinset τ t`. -/
@[simp]
theorem mem_kaczmarzHistFinset_inr {τ t k : ℕ} {j : Fin τ} :
    (Sum.inr (k, j) : KaczmarzIndex τ) ∈ kaczmarzHistFinset τ t ↔ k < t := by
  simp [kaczmarzHistFinset]

/-- Monotonicity of `kaczmarzHistFinset` in the time index. -/
theorem kaczmarzHistFinset_mono (τ : ℕ) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    kaczmarzHistFinset τ t₁ ⊆ kaczmarzHistFinset τ t₂ := by
  rintro (k | ⟨k, j⟩) hm
  · exact mem_kaczmarzHistFinset_inl.mpr ((mem_kaczmarzHistFinset_inl.mp hm).trans_le h)
  · exact mem_kaczmarzHistFinset_inr.mpr ((mem_kaczmarzHistFinset_inr.mp hm).trans_le h)

/-- Natural coordinate filtration `ℱ t` generated by coordinates `< t`. -/
def kaczmarzFiltration (τ : ℕ) :
    Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (KaczmarzProbSpace τ)) where
  seq t := Filtration.piFinset (kaczmarzHistFinset τ t)
  mono' _ _ h := Filtration.piFinset.mono (kaczmarzHistFinset_mono τ h)
  le' t := Filtration.piFinset.le (kaczmarzHistFinset τ t)

/-- Evaluation of `kaczmarzFiltration τ t` as `Filtration.piFinset (kaczmarzHistFinset τ t)`. -/
theorem kaczmarzFiltration_apply (τ t : ℕ) :
    kaczmarzFiltration τ t = Filtration.piFinset (kaczmarzHistFinset τ t) := by rfl

/-- Characterization of `kaczmarzFiltration τ t` as `⨆` of coordinate σ-algebras. -/
theorem kaczmarzFiltration_eq_iSup (τ t : ℕ) :
    kaczmarzFiltration τ t =
      ⨆ i ∈ kaczmarzHistFinset τ t, MeasurableSpace.comap (fun ω ↦ ω i) inferInstance := by
  change MeasurableSpace.comap (kaczmarzHistFinset τ t).restrict MeasurableSpace.pi = _
  rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup, iSup_subtype]
  refine iSup_congr fun i ↦ iSup_congr fun _ ↦ ?_; rw [MeasurableSpace.comap_comp]; rfl

/-- Streaming sample coordinate process `ξ t ω = ω (Sum.inl t)`. -/
def kaczmarzSampleStream (τ t : ℕ) (ω : KaczmarzProbSpace τ) : KaczmarzSample := ω (Sum.inl t)

/-- Definitional expansion of `kaczmarzSampleStream`. -/
theorem kaczmarzSampleStream_def (τ t : ℕ) (ω : KaczmarzProbSpace τ) :
    kaczmarzSampleStream τ t ω = ω (Sum.inl t) := by rfl

/-- Inner sketching coordinate process `S t j ω = ω (Sum.inr (t, j))`. -/
def kaczmarzSketchStream (τ t : ℕ) (j : Fin τ) (ω : KaczmarzProbSpace τ) :
    Matrix (Fin 2) (Fin 1) ℝ := ω (Sum.inr (t, j))

/-- Definitional expansion of `kaczmarzSketchStream`. -/
theorem kaczmarzSketchStream_def (τ t : ℕ) (j : Fin τ) (ω : KaczmarzProbSpace τ) :
    kaczmarzSketchStream τ t j ω = ω (Sum.inr (t, j)) := by rfl

/-- Coordinate projection `ω ↦ ω i` is `Filtration.piFinset s`-measurable when `i ∈ s`. -/
theorem measurable_coord_of_mem {τ : ℕ} {s : Finset (KaczmarzIndex τ)} {i : KaczmarzIndex τ}
    (hi : i ∈ s) : Measurable[Filtration.piFinset s] (fun ω : KaczmarzProbSpace τ ↦ ω i) :=
  (measurable_pi_apply (⟨i, hi⟩ : ↥s)).comp
    (measurable_iff_comap_le.mpr (le_rfl : MeasurableSpace.comap s.restrict MeasurableSpace.pi ≤
      Filtration.piFinset s))

/-- Disjoint coordinate finsets induce independent σ-algebras under `kaczmarzProbMeasure τ`. -/
theorem indep_piFinset_of_disjoint (τ : ℕ) {A B : Finset (KaczmarzIndex τ)}
    (hAB : Disjoint A B) :
    Indep (Filtration.piFinset A) (Filtration.piFinset B) (kaczmarzProbMeasure τ) := by
  have hiind : iIndepFun (fun (i : KaczmarzIndex τ) (ω : KaczmarzProbSpace τ) ↦ ω i)
      (kaczmarzProbMeasure τ) := by
    rw [kaczmarzProbMeasure_def]; exact iIndepFun_infinitePi fun _ ↦ measurable_id
  exact hiind.indepFun_finset A B hAB (fun i ↦ measurable_pi_apply i)

/-- Online Hessian average $B_t(\omega)$ initialized at `B₀ = kaczmarzDesignMat`. -/
noncomputable def kaczmarzHessAvg (τ t : ℕ) (ω : KaczmarzProbSpace τ) : Matrix (Fin 2) (Fin 2) ℝ :=
  hessianAvg kaczmarzDesignMat
    (fun i ↦ sampleScale (kaczmarzSampleStream τ i ω) • kaczmarzDesignMat) t

/-- Definitional expansion of `kaczmarzHessAvg`. -/
theorem kaczmarzHessAvg_def (τ t : ℕ) (ω : KaczmarzProbSpace τ) :
    kaczmarzHessAvg τ t ω = hessianAvg kaczmarzDesignMat
      (fun i ↦ sampleScale (kaczmarzSampleStream τ i ω) • kaczmarzDesignMat) t := by rfl

/-- Scalar Hessian-average multiplier $\kappa_t(\omega) \in [3/4, 5/4]$. -/
noncomputable def kaczmarzAvgScale (τ : ℕ) : ℕ → KaczmarzProbSpace τ → ℝ
  | 0, _ => 1
  | t + 1, ω => ((1 : ℝ) / ((t + 1 : ℕ) : ℝ)) *
      ∑ i ∈ Finset.range (t + 1), sampleScale (kaczmarzSampleStream τ i ω)

/-- Pointwise proportionality `B_t(ω) = κ_t(ω) • kaczmarzDesignMat` with `κ_t(ω) ∈ [3/4, 5/4]`. -/
theorem kaczmarzHessAvg_eq_smul_and_bounds (τ t : ℕ) (ω : KaczmarzProbSpace τ) :
    kaczmarzHessAvg τ t ω = kaczmarzAvgScale τ t ω • kaczmarzDesignMat ∧
      3 / 4 ≤ kaczmarzAvgScale τ t ω ∧ kaczmarzAvgScale τ t ω ≤ 5 / 4 := by
  cases t with
  | zero =>
    refine ⟨by rw [kaczmarzHessAvg_def, hessianAvg_zero, kaczmarzAvgScale, one_smul], ?_, ?_⟩ <;>
      · dsimp only [kaczmarzAvgScale]; norm_num
  | succ k =>
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    refine ⟨by rw [kaczmarzHessAvg_def, hessianAvg_succ, ← Finset.sum_smul, smul_smul]; rfl,
      (mul_le_mul_of_nonneg_left (by
        simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
          Finset.sum_le_sum (s := Finset.range (k + 1)) fun i _ ↦
            (sampleScale_bounds (kaczmarzSampleStream τ i ω)).1)
        (by positivity)).trans_eq' (by field_simp [hk_pos.ne']; norm_cast),
      (mul_le_mul_of_nonneg_left (by
        simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
          Finset.sum_le_sum (s := Finset.range (k + 1)) fun i _ ↦
            (sampleScale_bounds (kaczmarzSampleStream τ i ω)).2.1)
        (by positivity)).trans_eq (by field_simp [hk_pos.ne']; norm_cast)⟩

/-- Recursive online accelerated Newton trajectory `x_t` (`\eqref{equ:update}`). -/
noncomputable def kaczmarzIterates (C_φ φ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ℕ → KaczmarzProbSpace kaczmarzInnerSteps → EuclideanSpace ℝ (Fin 2)
  | 0, _ => x₀
  | t + 1, ω =>
      let xt := kaczmarzIterates C_φ φ x₀ t ω
      let gt := gradient (fun u ↦ kaczmarzSampleObj u
        (kaczmarzSampleStream kaczmarzInnerSteps t ω)) xt
      xt + stepSize C_φ φ t • onlineNewtonDir kaczmarzLaw kaczmarzInnerSteps
        (kaczmarzHessAvg kaczmarzInnerSteps t ω) gt
        (fun j ↦ kaczmarzSketchStream kaczmarzInnerSteps t j ω)

/-- Initial value `kaczmarzIterates C_φ φ x₀ 0 ω = x₀`. -/
@[simp] theorem kaczmarzIterates_zero (C_φ φ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2))
    (ω : KaczmarzProbSpace kaczmarzInnerSteps) : kaczmarzIterates C_φ φ x₀ 0 ω = x₀ := by rfl

/-- Step-`t` stochastic gradient realization $g_t(\omega)$ along `kaczmarzIterates`. -/
noncomputable def kaczmarzGradEst (C_φ φ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) (t : ℕ)
    (ω : KaczmarzProbSpace kaczmarzInnerSteps) : EuclideanSpace ℝ (Fin 2) :=
  gradient (fun u ↦ kaczmarzSampleObj u (kaczmarzSampleStream kaczmarzInnerSteps t ω))
    (kaczmarzIterates C_φ φ x₀ t ω)

/-- Definitional expansion of `kaczmarzGradEst`. -/
theorem kaczmarzGradEst_def (C_φ φ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) (t : ℕ)
    (ω : KaczmarzProbSpace kaczmarzInnerSteps) :
    kaczmarzGradEst C_φ φ x₀ t ω = gradient (fun u ↦ kaczmarzSampleObj u
      (kaczmarzSampleStream kaczmarzInnerSteps t ω)) (kaczmarzIterates C_φ φ x₀ t ω) := by rfl

/-- Step-`t` stochastic Hessian realization $H_t(\omega)$ along `kaczmarzIterates`. -/
noncomputable def kaczmarzHessEst (C_φ φ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) (t : ℕ)
    (ω : KaczmarzProbSpace kaczmarzInnerSteps) : Matrix (Fin 2) (Fin 2) ℝ :=
  kaczmarzSampleHess (kaczmarzIterates C_φ φ x₀ t ω) (kaczmarzSampleStream kaczmarzInnerSteps t ω)

/-- Definitional expansion of `kaczmarzHessEst`. -/
theorem kaczmarzHessEst_def (C_φ φ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) (t : ℕ)
    (ω : KaczmarzProbSpace kaczmarzInnerSteps) :
    kaczmarzHessEst C_φ φ x₀ t ω = kaczmarzSampleHess (kaczmarzIterates C_φ φ x₀ t ω)
      (kaczmarzSampleStream kaczmarzInnerSteps t ω) := by rfl

/-- Successor recurrence of `kaczmarzIterates`. -/
theorem kaczmarzIterates_succ (C_φ φ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) (t : ℕ)
    (ω : KaczmarzProbSpace kaczmarzInnerSteps) :
    kaczmarzIterates C_φ φ x₀ (t + 1) ω = kaczmarzIterates C_φ φ x₀ t ω +
      stepSize C_φ φ t • onlineNewtonDir kaczmarzLaw kaczmarzInnerSteps
        (kaczmarzHessAvg kaczmarzInnerSteps t ω) (kaczmarzGradEst C_φ φ x₀ t ω)
        (fun j ↦ kaczmarzSketchStream kaczmarzInnerSteps t j ω) := by rfl

/-- `kaczmarzIterates` forms a genuine `IsOnlineNewtonTrajectory`. -/
theorem isOnlineNewtonTrajectory_kaczmarz (C_φ φ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    IsOnlineNewtonTrajectory (kaczmarzFiltration kaczmarzInnerSteps) kaczmarzLaw kaczmarzDesignMat
      (stepSize C_φ φ) (kaczmarzIterates C_φ φ x₀) (kaczmarzGradEst C_φ φ x₀)
      (kaczmarzHessEst C_φ φ x₀) (kaczmarzHessAvg kaczmarzInnerSteps)
      (kaczmarzSketchStream kaczmarzInnerSteps) :=
  ⟨measurable_const, fun _ _ ↦ rfl, kaczmarzIterates_succ C_φ φ x₀⟩

/-- Pointwise inner sketching contraction inequality along `kaczmarzHessAvg`. -/
theorem kaczmarz_tau_cond_pointwise (t : ℕ) (ω : KaczmarzProbSpace kaczmarzInnerSteps) :
    (kaczmarzInnerSteps : ℝ) *
      (1 - Real.sqrt (sketchParamMu kaczmarzLaw (kaczmarzHessAvg kaczmarzInnerSteps t ω) /
        sketchParamNu kaczmarzLaw (kaczmarzHessAvg kaczmarzInnerSteps t ω))) ^
        (kaczmarzInnerSteps - 2) ≤ (1 : ℝ) / (4 * 6) := by
  obtain ⟨hB_eq, hκ_lo, _⟩ := kaczmarzHessAvg_eq_smul_and_bounds kaczmarzInnerSteps t ω
  have hκ_ne : kaczmarzAvgScale kaczmarzInnerSteps t ω ≠ 0 := by linarith
  rw [hB_eq, sketchParamMu_smul_kaczmarzDesignMat hκ_ne, sketchParamNu_smul_kaczmarzDesignMat hκ_ne]
  exact kaczmarz_tau_contraction_arith

/-- Almost-everywhere form `hτ_cond` of `kaczmarz_tau_cond_pointwise`. -/
theorem kaczmarz_tau_cond_ae (t : ℕ) :
    ∀ᵐ ω ∂(kaczmarzProbMeasure kaczmarzInnerSteps), (kaczmarzInnerSteps : ℝ) *
      (1 - Real.sqrt (sketchParamMu kaczmarzLaw (kaczmarzHessAvg kaczmarzInnerSteps t ω) /
        sketchParamNu kaczmarzLaw (kaczmarzHessAvg kaczmarzInnerSteps t ω))) ^
        (kaczmarzInnerSteps - 2) ≤ (1 : ℝ) / (4 * 6) :=
  Eventually.of_forall (kaczmarz_tau_cond_pointwise t)

end ProbabilitySpaceAndTrajectory
end Papers.arxiv_2604_23436
