module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingen Pan, "Strict Optimality of Frequency
   and Distribution Estimation Under Local Differential Privacy", arXiv:2603.11523 (v2),
   https://arxiv.org/abs/2603.11523v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_11523.Extremalization
public import Papers.arxiv_2603_11523.FisherOptimality

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Statistics.Asymptotic.HajekConvolution.BowlShaped
import PaperLib.Statistics.Asymptotic.HajekConvolution.LocalMinimax
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# General Non-Regular Asymptotic Distribution $L_1$ Lower Bound (`arXiv:2603.11523v2`)

Proves the unconditional asymptotic minimax distribution $L_1$ lower bound
`simplexLAN_worstDistL1Loss_lower_bound` over the standard simplex without assuming local
regularity or unbiasedness of the estimator sequence.
-/

public section

open scoped BigOperators ENNReal NNReal Matrix RealInnerProductSpace Topology
open MeasureTheory ProbabilityTheory InformationTheory Filter Convexity TauCeti.Probability

namespace Papers.arxiv_2603_11523

open scoped Papers.arxiv_2603_11523

section NonInjectiveBranch

private lemma distL1Loss_le_worstDistL1Loss {d m n : ℕ} {M : Fin d → Fin m → ℝ}
    (hM : IsDiscreteMarkovKernel M) (est : (Fin n → Fin m) → Fin d → ℝ)
    (θ : StdSimplex NNReal (Fin d)) : distL1Loss hM est θ ≤ worstDistL1Loss hM est := by
  rw [worstDistL1Loss_def]; refine le_csSup ⟨∑ O, ∑ x, (|est O x| + 1), ?_⟩ ⟨θ, rfl⟩
  rintro _ ⟨θ', rfl⟩; dsimp only; rw [distL1Loss_def]
  have hθ : ∑ y : Fin d, (θ'.weights y : ℝ) = 1 := by exact_mod_cast θ'.total_of_fintype
  have hle (O : Fin n → Fin m) :
      ∑ x : Fin d, |est O x - (θ'.weights x : ℝ)| ≤ ∑ O', ∑ x : Fin d, (|est O' x| + 1) :=
    (Finset.sum_le_sum fun x _ ↦ (abs_sub (est O x) _).trans (by
      rw [abs_of_nonneg (θ'.weights x).coe_nonneg]
      linarith [hθ ▸ Finset.single_le_sum (fun y _ ↦ (θ'.weights y).coe_nonneg)
        (Finset.mem_univ x)])).trans (Finset.single_le_sum
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ O))
  exact (integral_mono Integrable.of_finite (integrable_const _) hle).trans_eq (by simp)

private lemma liminf_worstDistL1Loss_eq_top_of_not_injective {d m : ℕ} (hd : 2 ≤ d)
    {M : Fin d → Fin m → ℝ} (hM : IsDiscreteMarkovKernel M)
    (hInj : ¬ Function.Injective (perturbMatrix M).mulVec)
    (est : (n : ℕ) → (Fin n → Fin m) → Fin d → ℝ) : (Filter.atTop.liminf fun n : ℕ ↦
      ENNReal.ofReal (√(n : ℝ) * worstDistL1Loss hM (est n))) = ⊤ := by
  obtain ⟨v, hv_ne, hv_ker⟩ : ∃ v : Fin d → ℝ, v ≠ 0 ∧ perturbMatrix M *ᵥ v = 0 := by
    by_contra h; push Not at h; exact hInj fun v₁ v₂ hv ↦ sub_eq_zero.mp <| by_contra fun hne ↦
      h (v₁ - v₂) hne (by rw [Matrix.mulVec_sub, hv, sub_self])
  have hsum_v : ∑ x : Fin d, v x = 0 := by
    rw [show ∑ x, v x = ∑ o, (perturbMatrix M *ᵥ v) o by
      simp_rw [Matrix.mulVec_apply_eq_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ ↦ by
        rw [← Finset.sum_mul, sum_perturbMatrix_col hM x, one_mul]]
    simp [hv_ker]
  let Mv := ∑ x : Fin d, |v x|; have hd_pos : (0 : ℝ) < d := by positivity
  have hMv_pos : 0 < Mv := let ⟨x₀, hx₀⟩ := Function.ne_iff.mp hv_ne
    (abs_pos.mpr hx₀).trans_le (Finset.single_le_sum (fun x _ ↦ abs_nonneg (v x))
      (Finset.mem_univ x₀))
  let θu := uniformSimplex (by omega : 1 ≤ d); let α : ℝ := 1 / (2 * (d : ℝ) * Mv)
  have hα_pos : 0 < α := by positivity
  have hnn {s : ℝ} (hs : |s| = α) (y : Fin d) : 0 ≤ (θu.weights y : ℝ) + s * v y := by
    rw [uniformSimplex_weights]
    have hsv : |s * v y| ≤ 1 / (2 * (d : ℝ)) := by
      rw [abs_mul, hs, show α = 1 / (2 * (d : ℝ) * Mv) from rfl, one_div_mul_eq_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Finset.single_le_sum (fun x _ ↦ abs_nonneg (v x)) (Finset.mem_univ y)]
    linarith [(abs_le.mp hsv).1, one_div_le_one_div_of_le hd_pos (by linarith : (d : ℝ) ≤ 2 * d)]
  have hnn_pos := hnn (abs_of_pos hα_pos); have hnn_neg := hnn (by rw [abs_neg, abs_of_pos hα_pos])
  let θ₁ := simplexPerturb θu v α; let θ₂ := simplexPerturb θu v (-α)
  have hpush (s : ℝ) (hs : ∀ y, 0 ≤ (θu.weights y : ℝ) + s * v y) :
      pushSimplex hM (simplexPerturb θu v s) = pushSimplex hM θu := by
    ext o; simp only [pushSimplex_weights_eq_mulVec]
    rw [show (fun y ↦ ((simplexPerturb θu v s).weights y : ℝ)) = (fun y ↦ (θu.weights y : ℝ)) +
        s • v from funext fun y ↦ simplexPerturb_weights_of_nonneg hs hsum_v y,
      Matrix.mulVec_add, Matrix.mulVec_smul, hv_ker, smul_zero, add_zero]
  have hsep : 1 / (d : ℝ) = ∑ x : Fin d, |(θ₁.weights x : ℝ) - (θ₂.weights x : ℝ)| := by
    simp_rw [fun x : Fin d ↦ show |(θ₁.weights x : ℝ) - (θ₂.weights x : ℝ)| = 2 * α * |v x| by
      rw [simplexPerturb_weights_of_nonneg hnn_pos hsum_v x,
        simplexPerturb_weights_of_nonneg hnn_neg hsum_v x, show (θu.weights x : ℝ) + α * v x -
        ((θu.weights x : ℝ) + (-α) * v x) = (2 * α) * v x by ring, abs_mul,
        abs_of_pos (by positivity)], ← Finset.mul_sum]
    change _ = 2 * (1 / (2 * (d : ℝ) * Mv)) * Mv; field_simp [hd_pos.ne', hMv_pos.ne']
  have hbound (n : ℕ) : 1 / (2 * (d : ℝ)) ≤ worstDistL1Loss hM (est n) := by
    have hsum_loss : 1 / (d : ℝ) ≤ distL1Loss hM (est n) θ₁ + distL1Loss hM (est n) θ₂ := by
      rw [distL1Loss_def, distL1Loss_def, distResponseMeasure_def, distResponseMeasure_def,
        hpush α hnn_pos, hpush (-α) hnn_neg, ← distResponseMeasure_def,
        ← integral_add Integrable.of_finite Integrable.of_finite,
        show 1 / (d : ℝ) = ∫ _ : Fin n → Fin m, ∑ x : Fin d, |(θ₁.weights x : ℝ) -
          (θ₂.weights x : ℝ)| ∂distResponseMeasure hM θu n by
          rw [← hsep, integral_const, probReal_univ, smul_eq_mul, one_mul]]
      refine integral_mono (integrable_const _) Integrable.of_finite fun O ↦ ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun x _ ↦ ?_
      have := abs_sub_le (θ₁.weights x : ℝ) (est n O x) (θ₂.weights x : ℝ)
      rw [abs_sub_comm _ (est n O x)] at this; linarith
    have : 1 / (d : ℝ) = 2 * (1 / (2 * (d : ℝ))) := by field_simp [hd_pos.ne']
    linarith [distL1Loss_le_worstDistL1Loss hM (est n) θ₁,
      distL1Loss_le_worstDistL1Loss hM (est n) θ₂]
  refine top_le_iff.mp <| (ENNReal.tendsto_nhds_top_iff_nnreal.mpr fun M₀ ↦ by
    filter_upwards [((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const
      (by positivity : 0 < 1 / (2 * (d : ℝ)))).eventually_gt_atTop (M₀ : ℝ)] with n hn
    exact ENNReal.coe_lt_ofReal.mpr hn).liminf_eq.symm.trans_le <| Filter.liminf_le_liminf <|
      Eventually.of_forall fun n ↦ ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (hbound n) (Real.sqrt_nonneg _))

end NonInjectiveBranch

section MatrixHelpers

private noncomputable def perturbedFisher {d m' : ℕ} (P : Matrix (Fin m') (Fin d) ℝ) (δ : ℝ) :
    Matrix (Fin d) (Fin d) ℝ := fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ)) -
  allOnesMat d d + (1 / ((d : ℝ) ^ 2 * δ ^ 2)) • allOnesMat d d

private lemma mul_allOnesMat_of_mulVec {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} {c : ℝ}
    (hB : B *ᵥ allOnesVec d = c • allOnesVec d) : B * allOnesMat d d = c • allOnesMat d d := by
  ext x y; simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, allOnesVec_apply, allOnesMat_apply]
    using congr_fun hB x

private lemma fisherUnconstrained_uniform_facts {d m' : ℕ} (hd : 2 ≤ d)
    {P : Matrix (Fin m') (Fin d) ℝ} (hP : IsDiscreteMarkovKernel (kernelOfMatrix P))
    (hInj : Function.Injective P.mulVec) : let A := fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ))
    A.PosDef ∧ A *ᵥ allOnesVec d = (d : ℝ) • allOnesVec d ∧
      A⁻¹ *ᵥ allOnesVec d = (1 / (d : ℝ)) • allOnesVec d := by
  intro A; have hd_pos : (0 : ℝ) < d := by positivity
  have hpos : ∀ _ : Fin d, (0 : ℝ) < 1 / d := fun _ ↦ by positivity
  have hInj' : Function.Injective (perturbMatrix (kernelOfMatrix P)).mulVec := by
    simpa [perturbMatrix_kernelOfMatrix] using hInj
  have hvec : ((1 / (d : ℝ)) • allOnesVec d) = (fun _ : Fin d ↦ 1 / (d : ℝ)) :=
    funext fun _ ↦ by simp [allOnesVec_apply]
  refine ⟨?_, ?_, ?_⟩
  · have h := fisherUnconstrained_posDef hP hInj' hpos
    rwa [perturbMatrix_kernelOfMatrix] at h
  · have hm := fisherUnconstrained_mulVec_theta hP (θ := fun _ : Fin d ↦ 1 / (d : ℝ)) hpos
    rw [perturbMatrix_kernelOfMatrix] at hm
    have hm1 : A *ᵥ ((1 / (d : ℝ)) • allOnesVec d) = allOnesVec d := by rw [hvec]; exact hm
    rw [Matrix.mulVec_smul] at hm1
    have hm' := congrArg ((d : ℝ) • ·) hm1
    rwa [smul_smul, mul_one_div_cancel hd_pos.ne', one_smul] at hm'
  · have hm := fisherUnconstrained_inv_mulVec_allOnes hP hInj'
      (θ := fun _ : Fin d ↦ 1 / (d : ℝ)) hpos
    rw [perturbMatrix_kernelOfMatrix] at hm; exact hm.trans hvec.symm

private lemma perturbedFisher_posDef {d m' : ℕ} (hd : 2 ≤ d) {P : Matrix (Fin m') (Fin d) ℝ}
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) (hInj : Function.Injective P.mulVec)
    {δ : ℝ} (hδ : 0 < δ) : (perturbedFisher P δ).PosDef := by
  have hd_pos : (0 : ℝ) < d := by positivity
  let A := fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ)); let J := allOnesMat d d
  obtain ⟨hA_pd, hA1, _⟩ := fisherUnconstrained_uniform_facts hd hP hInj
  have hA_symm : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA_pd.1
  have hJ_symm : J.IsSymm := by ext i j; simp [J, allOnesMat_apply]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr <| (hA_symm.sub hJ_symm).add (hJ_symm.smul _)) fun v hv ↦ ?_
  let s_sum := ∑ x : Fin d, v x; let m0 := (d : ℝ)⁻¹ * s_sum; let vT := v - m0 • allOnesVec d
  have hvT_sum : ∑ x : Fin d, vT x = 0 := by
    simp only [vT, Pi.sub_apply, Pi.smul_apply, allOnesVec_apply, smul_eq_mul, mul_one,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, m0]
    field_simp [hd_pos.ne']; ring
  have hJ_mul (w : Fin d → ℝ) : J *ᵥ w = (∑ x : Fin d, w x) • allOnesVec d := by
    ext x; simp [J, Matrix.mulVec, dotProduct, allOnesMat_apply, allOnesVec_apply]
  have hAJ_one : (A - J) *ᵥ allOnesVec d = 0 := by
    rw [Matrix.sub_mulVec, hA1, hJ_mul]; simp [allOnesVec_apply]
  have hv_AJ : v ⬝ᵥ ((A - J) *ᵥ v) = vT ⬝ᵥ (A *ᵥ vT) := by
    have hAJ_orth : allOnesVec d ⬝ᵥ ((A - J) *ᵥ vT) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (hA_symm.sub hJ_symm).eq, hAJ_one,
        zero_dotProduct]
    conv_lhs => rw [show v = vT + m0 • allOnesVec d by ext x; simp [vT]]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hAJ_one, smul_zero, add_zero, add_dotProduct,
      smul_dotProduct, hAJ_orth, smul_zero, add_zero, Matrix.sub_mulVec, dotProduct_sub, hJ_mul vT,
      hvT_sum, zero_smul, dotProduct_zero, sub_zero]
  have hv_J : v ⬝ᵥ (((1 / ((d : ℝ) ^ 2 * δ ^ 2)) • J) *ᵥ v) =
      (1 / ((d : ℝ) ^ 2 * δ ^ 2)) * s_sum ^ 2 := by
    rw [Matrix.smul_mulVec, dotProduct_smul, hJ_mul v, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      show v ⬝ᵥ allOnesVec d = s_sum by simp [dotProduct, allOnesVec_apply, s_sum]]; ring
  rw [perturbedFisher, Matrix.add_mulVec, dotProduct_add, star_trivial, hv_AJ, hv_J]
  by_cases hvT0 : vT = 0
  · have hm0 : m0 ≠ 0 := fun h0 ↦ hv <| by ext x; simpa [vT, h0] using congr_fun hvT0 x
    rw [hvT0, zero_dotProduct, zero_add]
    exact mul_pos (by positivity) (sq_pos_of_ne_zero fun h0 ↦ hm0 (by simp [m0, h0]))
  · exact add_pos_of_pos_of_nonneg (hA_pd.dotProduct_mulVec_pos hvT0) (by positivity)

private lemma perturbedFisher_inv {d m' : ℕ} (hd : 2 ≤ d) {P : Matrix (Fin m') (Fin d) ℝ}
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) (hInj : Function.Injective P.mulVec)
    {δ : ℝ} (hδ : 0 < δ) : (perturbedFisher P δ)⁻¹ =
      fisherConstrainedInv P (fun _ ↦ 1 / (d : ℝ)) + δ ^ 2 • allOnesMat d d := by
  have hd_pos : (0 : ℝ) < d := by positivity
  let A := fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ)); let J := allOnesMat d d
  obtain ⟨hA_pd, hA1, hAinv1⟩ := fisherUnconstrained_uniform_facts hd hP hInj
  let _ := hA_pd.isUnit.invertible
  let a : ℝ := -1 + 1 / ((d : ℝ) ^ 2 * δ ^ 2); let b : ℝ := δ ^ 2 - 1 / (d : ℝ) ^ 2
  have hLHS : perturbedFisher P δ = A + a • J := by ext x y; simp [perturbedFisher, A, J, a]; ring
  have hRHS : fisherConstrainedInv P (fun _ ↦ 1 / (d : ℝ)) + δ ^ 2 • J = A⁻¹ + b • J := by
    rw [fisherConstrainedInv_def, show Matrix.vecMulVec (fun _ : Fin d ↦ 1 / (d : ℝ))
      (fun _ ↦ 1 / (d : ℝ)) = (1 / (d : ℝ) ^ 2) • J by
        ext x y; simp [Matrix.vecMulVec_apply, J, allOnesMat_apply]; ring]
    ext x y; simp [A, J, b]; ring
  have hJAinv : J * A⁻¹ = (1 / (d : ℝ)) • J := Matrix.transpose_injective <| by
    rw [Matrix.transpose_mul, (Matrix.isHermitian_iff_isSymm.mp hA_pd.1).inv.eq,
      Matrix.transpose_smul, show Jᵀ = J by ext i j; simp [J, allOnesMat_apply]]
    exact mul_allOnesMat_of_mulVec hAinv1
  have hJJ : J * J = (d : ℝ) • J := by ext x y; simp [J, Matrix.mul_apply, allOnesMat_apply]
  have hcoeff : b * (d : ℝ) + a * (1 / (d : ℝ)) + a * (b * (d : ℝ)) = 0 := by
    dsimp only [a, b]; field_simp [hd_pos.ne', hδ.ne']; ring
  rw [hRHS]; refine Matrix.inv_eq_right_inv ?_
  rw [hLHS, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_inv_of_invertible, mul_allOnesMat_of_mulVec hA1,
    hJAinv, hJJ]; dsimp only [J]; simp_rw [smul_smul]
  rw [add_assoc, ← add_smul, ← add_smul, ← add_assoc, hcoeff, zero_smul, add_zero]

end MatrixHelpers

section SimplexLANModel

private lemma norm_inv_sqrt_smul_lt {d n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r)
    {h : EuclideanSpace ℝ (Fin d)} (hgt : ‖h‖ / r < √(n : ℝ)) : ‖(√(n : ℝ))⁻¹ • h‖ < r := by
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hsn, inv_mul_lt_iff₀ hsn]
  exact (div_lt_iff₀ hr).mp hgt

private lemma pi_avg_sub_mean_sq_integral {α : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] (g : α → ℝ) {n : ℕ}
    (hn : 1 ≤ n) : ∫ ω : Fin n → α, ((n : ℝ)⁻¹ * ∑ i : Fin n, g (ω i) - ∫ a, g a ∂μ) ^ 2
      ∂(Measure.pi fun _ : Fin n ↦ μ) = Var[g; μ] / (n : ℝ) := by
  let _ := Fintype.ofFinite α; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let m_g := ∫ a, g a ∂μ; let P₀ := Measure.pi (fun _ : Fin n ↦ μ)
  let S (ω : Fin n → α) := ∑ i : Fin n, (n : ℝ)⁻¹ * (g (ω i) - m_g)
  have hS_eq (ω : Fin n → α) : (n : ℝ)⁻¹ * (∑ i : Fin n, g (ω i)) - m_g = S ω := by
    simp only [S, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hn_pos.ne']
  have hmean : ∫ ω, S ω ∂P₀ = 0 := by
    simp only [S, MeasureTheory.integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [integral_const_mul, integral_sub Integrable.of_finite (integrable_const m_g),
        integral_comp_eval (μ := fun _ : Fin n ↦ μ) (i := i)
          (measurable_of_finite g).aestronglyMeasurable,
        integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self, mul_zero]
  have hindep : Pairwise fun i j : Fin n ↦
      IndepFun (fun ω : Fin n → α ↦ g (ω i) - m_g) (fun ω ↦ g (ω j) - m_g) P₀ := fun _ _ hij ↦
    ((by exact iIndepFun_pi (μ := fun _ : Fin n ↦ μ) (fun _ ↦ aemeasurable_id) :
      iIndepFun (fun i (ω : Fin n → α) ↦ ω i) P₀).indepFun hij).comp
      (measurable_of_finite (fun a ↦ g a - m_g))
      (measurable_of_finite (fun a ↦ g a - m_g))
  have hvar_i (i : Fin n) : Var[fun ω : Fin n → α ↦ g (ω i) - m_g; P₀] = Var[g; μ] :=
    ((measurePreserving_eval (fun _ : Fin n ↦ μ) i).variance_fun_comp
      (f := fun a ↦ g a - m_g) (measurable_of_finite _).aemeasurable).trans
      (variance_sub_const (measurable_of_finite g).aestronglyMeasurable m_g)
  dsimp only [m_g] at hS_eq; simp_rw [hS_eq]
  rw [← variance_of_integral_eq_zero (measurable_of_finite S).aemeasurable hmean]
  change Var[fun ω ↦ ∑ i : Fin n, (n : ℝ)⁻¹ * (g (ω i) - m_g); P₀] = Var[g; μ] / (n : ℝ)
  rw [variance_weighted_coordinate_sum (fun _ ↦ (n : ℝ)⁻¹) (fun _ ↦ MemLp.of_discrete) hindep]
  simp_rw [hvar_i, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hn_pos.ne']

private lemma tendsto_measureReal_avg_sub_mean_pi {α : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] (g : α → ℝ)
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ μ).real
      {ω : Fin n → α | η ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, g (ω i) - ∫ a, g a ∂μ|}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := Var[g; μ] / η ^ 2)).div_atTop tendsto_natCast_atTop_atTop)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  let P₀ : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ μ
  let f : (Fin n → α) → ℝ := fun ω ↦ ((n : ℝ)⁻¹ * ∑ i : Fin n, g (ω i) - ∫ a, g a ∂μ) ^ 2
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := P₀) (f := f)
    (ae_of_all _ fun _ ↦ sq_nonneg _) Integrable.of_finite (η ^ 2)
  rw [pi_avg_sub_mean_sq_integral μ g hn] at hmk
  have hsub : {ω : Fin n → α | η ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, g (ω i) - ∫ a, g a ∂μ|} ⊆
      {ω : Fin n → α | η ^ 2 ≤ f ω} := fun ω hω ↦ by
    change η ^ 2 ≤ _
    simpa only [f, sq_abs] using pow_le_pow_left₀ hη.le hω 2
  have hmono : η ^ 2 * P₀.real {ω | η ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, g (ω i) - ∫ a, g a ∂μ|} ≤
      Var[g; μ] / (n : ℝ) :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (sq_nonneg η)).trans hmk
  rw [div_div, mul_comm (η ^ 2) (n : ℝ), ← div_div]
  exact (le_div_iff₀' (sq_pos_of_pos hη)).mpr hmono

private def sgn (b : Bool) : ℝ := if b then 1 else -1
private noncomputable def sBar {d : ℕ} (s : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (d : ℝ)⁻¹ * ∑ x : Fin d, s x
private noncomputable def tangentProj {d : ℕ} (s : EuclideanSpace ℝ (Fin d)) (x : Fin d) : ℝ :=
  s x - sBar s
private noncomputable def r₀ (d : ℕ) (δ : ℝ) : ℝ := min (1 / (4 * (d : ℝ))) (δ / 2)
private lemma r₀_pos {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ) : 0 < r₀ d δ :=
  lt_min (by have : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega); positivity) (by positivity)

private lemma inner_sgn_vec {d : ℕ} (h : EuclideanSpace ℝ (Fin d)) (b : Bool) (δ : ℝ) :
    ⟪h, WithLp.toLp 2 (fun _ ↦ sgn b / ((d : ℝ) * δ))⟫ = sgn b * (sBar h / δ) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, sBar, ← Finset.mul_sum]; ring

private lemma pos_of_norm_lt_r0 {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ)
    {s : EuclideanSpace ℝ (Fin d)} (hs : ‖s‖ < r₀ d δ) :
    (∀ x : Fin d, 1 / (2 * (d : ℝ)) < 1 / (d : ℝ) + tangentProj s x) ∧
      (∀ b : Bool, 1 / 2 < 1 + sgn b * (sBar s / δ)) := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hbar_le : |sBar s| ≤ ‖s‖ := by
    rw [sBar, abs_mul, abs_of_nonneg (by positivity), inv_mul_le_iff₀ hd_pos]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun x _ ↦ PiLp.norm_apply_le s x).trans_eq (by simp)
  refine ⟨fun x ↦ ?_, fun b ↦ ?_⟩
  · have hx : |s x| ≤ ‖s‖ := (Real.norm_eq_abs (s x)) ▸ PiLp.norm_apply_le s x
    have hs_lt : ‖s‖ < 1 / (4 * (d : ℝ)) := hs.trans_le (min_le_left _ _)
    have hlt : |tangentProj s x| < 1 / (2 * (d : ℝ)) := by
      dsimp only [tangentProj]
      calc |s x - sBar s| ≤ |s x| + |sBar s| := abs_sub _ _
        _ ≤ ‖s‖ + ‖s‖ := add_le_add hx hbar_le
        _ < 2 * (1 / (4 * (d : ℝ))) := by linarith
        _ = 1 / (2 * (d : ℝ)) := by ring
    have : 1 / (d : ℝ) = 2 * (1 / (2 * (d : ℝ))) := by field_simp [hd_pos.ne']
    linarith [(abs_lt.mp hlt).1]
  · have hbar : |sBar s| < δ / 2 := hbar_le.trans_lt (hs.trans_le (min_le_right _ _))
    have hdiv : |sgn b * (sBar s / δ)| < 1 / 2 := by
      rw [abs_mul, show |sgn b| = 1 by cases b <;> simp [sgn], one_mul, abs_div,
        abs_of_pos hδ, div_lt_iff₀ hδ]; linarith
    linarith [(abs_lt.mp hdiv).1]

private noncomputable def mkStdSimplex {α : Type*} [Fintype α] (w : α → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hsum : ∑ a, w a = 1) : StdSimplex NNReal α where
  weights := Finsupp.equivFunOnFinite.symm fun a ↦ Real.toNNReal (w a)
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]; refine NNReal.coe_injective ?_
    simp only [NNReal.coe_sum, NNReal.coe_one, Finsupp.coe_equivFunOnFinite_symm]
    rwa [Finset.sum_congr rfl fun a _ ↦ Real.coe_toNNReal _ (hw a)]

private noncomputable def simplexLoc {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ)
    (s : EuclideanSpace ℝ (Fin d)) : StdSimplex NNReal (Fin d) := by
  classical
  exact if hs : ‖s‖ < r₀ d δ then mkStdSimplex (fun x ↦ 1 / (d : ℝ) + tangentProj s x)
    (fun x ↦ by linarith [(pos_of_norm_lt_r0 hd hδ hs).1 x,
      show (0 : ℝ) ≤ 1 / (2 * (d : ℝ)) by positivity])
    (by have hd_pos : (0 : ℝ) < d := by positivity
        simp only [tangentProj, sBar, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hd_pos.ne']; ring)
  else uniformSimplex (by omega : 1 ≤ d)

private lemma simplexLoc_weights_of_lt {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ)
    {s : EuclideanSpace ℝ (Fin d)} (hs : ‖s‖ < r₀ d δ) (x : Fin d) :
    ((simplexLoc hd hδ s).weights x : ℝ) = 1 / (d : ℝ) + tangentProj s x := by
  classical
  dsimp only [simplexLoc]; split_ifs
  exact Real.coe_toNNReal _ (by linarith [(pos_of_norm_lt_r0 hd hδ hs).1 x,
    show (0 : ℝ) ≤ 1 / (2 * (d : ℝ)) by positivity])

private noncomputable def radSimplex {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ)
    (s : EuclideanSpace ℝ (Fin d)) : StdSimplex NNReal Bool := by
  classical
  exact if hs : ‖s‖ < r₀ d δ then mkStdSimplex (fun b ↦ (1 + sgn b * (sBar s / δ)) / 2)
    (fun b ↦ by linarith [(pos_of_norm_lt_r0 hd hδ hs).2 b])
    (by rw [Fintype.sum_bool]; simp [sgn]; ring)
  else mkStdSimplex (fun _ ↦ 1 / 2) (fun _ ↦ by norm_num) (by simp)

private lemma radSimplex_weights_of_lt {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ)
    {s : EuclideanSpace ℝ (Fin d)} (hs : ‖s‖ < r₀ d δ) (b : Bool) :
    ((radSimplex hd hδ s).weights b : ℝ) = (1 + sgn b * (sBar s / δ)) / 2 := by
  classical
  dsimp only [radSimplex]; split_ifs
  exact Real.coe_toNNReal _ (by linarith [(pos_of_norm_lt_r0 hd hδ hs).2 b])

private noncomputable abbrev prodMeas {d m' : ℕ} (hd : 2 ≤ d) {P : Matrix (Fin m') (Fin d) ℝ}
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) {δ : ℝ} (hδ : 0 < δ)
    (s : EuclideanSpace ℝ (Fin d)) : Measure (Fin m' × Bool) :=
  (categoricalMeasure (pushSimplex hP (simplexLoc hd hδ s))).prod
    (categoricalMeasure (radSimplex hd hδ s))

private noncomputable abbrev lanMeas {d m' : ℕ} (hd : 2 ≤ d) {P : Matrix (Fin m') (Fin d) ℝ}
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) {δ : ℝ} (hδ : 0 < δ)
    (n : ℕ) (s : EuclideanSpace ℝ (Fin d)) : Measure (Fin n → Fin m' × Bool) :=
  Measure.pi fun _ : Fin n ↦ prodMeas hd hP hδ s

private noncomputable def wObs {d m' : ℕ} (P : Matrix (Fin m') (Fin d) ℝ)
    (o : Fin m') (x : Fin d) : ℝ := if avgRowVec P o = 0 then 0 else P o x / avgRowVec P o - 1
private noncomputable def scoreVec {d m' : ℕ} (P : Matrix (Fin m') (Fin d) ℝ) (δ : ℝ)
    (ab : Fin m' × Bool) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (wObs P ab.1) + WithLp.toLp 2 (fun _ ↦ sgn ab.2 / ((d : ℝ) * δ))
private noncomputable def lanScore {d m' : ℕ} (P : Matrix (Fin m') (Fin d) ℝ) (δ : ℝ)
    (n : ℕ) (ω : Fin n → Fin m' × Bool) : EuclideanSpace ℝ (Fin d) :=
  (√(n : ℝ))⁻¹ • ∑ i : Fin n, scoreVec P δ (ω i)
private noncomputable def lanLLR {d m' : ℕ} (P : Matrix (Fin m') (Fin d) ℝ) (δ : ℝ)
    (n : ℕ) (h : EuclideanSpace ℝ (Fin d)) (ω : Fin n → Fin m' × Bool) : ℝ :=
  let s := (√(n : ℝ))⁻¹ • h
  if ‖s‖ < r₀ d δ then ∑ i : Fin n, (Real.log (1 + ∑ x : Fin d, wObs P (ω i).1 x * s x) +
    Real.log (1 + sgn (ω i).2 * (sBar s / δ))) else 0
private noncomputable def fDens {d m' : ℕ} (P : Matrix (Fin m') (Fin d) ℝ) (δ : ℝ)
    (s : EuclideanSpace ℝ (Fin d)) (ab : Fin m' × Bool) : ℝ :=
  (1 + ∑ x : Fin d, wObs P ab.1 x * s x) * (1 + sgn ab.2 * (sBar s / δ))

private lemma sum_col_eq_one {d m' : ℕ} {P : Matrix (Fin m') (Fin d) ℝ}
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) (x : Fin d) : ∑ o : Fin m', P o x = 1 := by
  simpa [kernelOfMatrix_apply] using hP.sum_eq_one x

private lemma avgRowVec_nonneg {d m' : ℕ} {P : Matrix (Fin m') (Fin d) ℝ}
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) (o : Fin m') : 0 ≤ avgRowVec P o := by
  rw [avgRowVec_apply]; exact div_nonneg (Finset.sum_nonneg fun x _ ↦ by
    simpa [kernelOfMatrix_apply] using hP.nonneg x o) (by positivity)

private lemma eq_zero_of_avgRowVec_eq_zero {d m' : ℕ} (hd : 2 ≤ d) {P : Matrix (Fin m') (Fin d) ℝ}
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) {o : Fin m'} (ho : avgRowVec P o = 0)
    (x : Fin d) : P o x = 0 := by
  have hd_pos : (0 : ℝ) < d := by positivity
  rw [avgRowVec_apply, div_eq_zero_iff] at ho
  exact (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ by
    simpa [kernelOfMatrix_apply] using hP.nonneg y o).mp
    (ho.resolve_right hd_pos.ne') x (Finset.mem_univ x)

private lemma sum_avgRowVec {d m' : ℕ} (hd : 2 ≤ d) {P : Matrix (Fin m') (Fin d) ℝ}
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) : ∑ o : Fin m', avgRowVec P o = 1 := by
  have hd_pos : (0 : ℝ) < d := by positivity
  simp_rw [avgRowVec_apply, ← Finset.sum_div]
  rw [show (∑ i : Fin m', ∑ x : Fin d, P i x) = ∑ x : Fin d, ∑ i : Fin m', P i x from
    Finset.sum_comm]
  simp [sum_col_eq_one hP, hd_pos.ne']

private lemma avgRowVec_mul_one_add_wObs {d m' : ℕ} (hd : 2 ≤ d) {P : Matrix (Fin m') (Fin d) ℝ}
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) (o : Fin m')
    (s : EuclideanSpace ℝ (Fin d)) : avgRowVec P o * (1 + ∑ x : Fin d, wObs P o x * s x) =
      (P *ᵥ (fun x ↦ 1 / (d : ℝ) + tangentProj s x)) o := by
  have hd_pos : (0 : ℝ) < d := by positivity
  rw [Matrix.mulVec_apply_eq_sum]; by_cases ho : avgRowVec P o = 0
  · rw [ho, zero_mul]; symm; exact Finset.sum_eq_zero fun x _ ↦ by
      rw [eq_zero_of_avgRowVec_eq_zero hd hP ho x, zero_mul]
  · have hsum_P : ∑ x : Fin d, P o x = (d : ℝ) * avgRowVec P o := by
      rw [avgRowVec_apply]; field_simp [hd_pos.ne']
    calc avgRowVec P o * (1 + ∑ x : Fin d, wObs P o x * s x)
        = avgRowVec P o + ∑ x : Fin d, P o x * s x - avgRowVec P o * ∑ x : Fin d, s x := by
          rw [mul_add, mul_one, Finset.mul_sum]
          simp_rw [fun x : Fin d ↦ show avgRowVec P o * (wObs P o x * s x) =
            P o x * s x - avgRowVec P o * s x by
              dsimp only [wObs]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h ho]; field_simp [ho],
            Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
      _ = ∑ x : Fin d, P o x * (1 / (d : ℝ) + tangentProj s x) := by
          simp_rw [tangentProj, sBar, mul_add, mul_sub, Finset.sum_add_distrib,
            Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_P]; field_simp [hd_pos.ne']; ring

private lemma half_le_one_add_wObs {d m' : ℕ} (hd : 2 ≤ d) {P : Matrix (Fin m') (Fin d) ℝ}
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) {δ : ℝ} (hδ : 0 < δ)
    {s : EuclideanSpace ℝ (Fin d)} (hs : ‖s‖ < r₀ d δ) (o : Fin m') :
    1 / 2 ≤ 1 + ∑ x : Fin d, wObs P o x * s x := by
  have hd_pos : (0 : ℝ) < d := by positivity
  by_cases ho : avgRowVec P o = 0
  · simp_rw [fun x : Fin d ↦ show wObs P o x = 0 from ite_eq_left_iff.mpr fun h ↦ absurd ho h,
      zero_mul, Finset.sum_const_zero, add_zero]; norm_num
  · have hmul : (1 / 2) * avgRowVec P o ≤ avgRowVec P o * (1 + ∑ x : Fin d, wObs P o x * s x) := by
      rw [avgRowVec_mul_one_add_wObs hd hP o s, Matrix.mulVec_apply_eq_sum]
      calc (1 / 2) * avgRowVec P o = ∑ x : Fin d, P o x * (1 / (2 * (d : ℝ))) := by
            rw [← Finset.sum_mul, avgRowVec_apply]; field_simp [hd_pos.ne']
        _ ≤ ∑ x : Fin d, P o x * (1 / (d : ℝ) + tangentProj s x) := Finset.sum_le_sum fun x _ ↦
            mul_le_mul_of_nonneg_left ((pos_of_norm_lt_r0 hd hδ hs).1 x).le
              (by simpa [kernelOfMatrix_apply] using hP.nonneg x o)
    exact le_of_mul_le_mul_left (by linarith) (lt_of_le_of_ne (avgRowVec_nonneg hP o) (Ne.symm ho))

private lemma prodMeas_singleton_zero {d m' : ℕ} (hd : 2 ≤ d) {P : Matrix (Fin m') (Fin d) ℝ}
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) {δ : ℝ} (hδ : 0 < δ) (o : Fin m') (b : Bool) :
    prodMeas hd hP hδ 0 {(o, b)} = ENNReal.ofReal (avgRowVec P o) * ENNReal.ofReal (1 / 2) := by
  have h0 := r₀_pos hd hδ
  rw [← Set.singleton_prod_singleton, Measure.prod_prod, categoricalMeasure_singleton,
    categoricalMeasure_singleton, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
    pushSimplex_weights_eq_mulVec, show (fun x : Fin d ↦ ((simplexLoc hd hδ 0).weights x : ℝ)) =
      fun _ ↦ 1 / (d : ℝ) from funext fun x ↦ by
        rw [simplexLoc_weights_of_lt hd hδ (by simpa using h0)]; simp [tangentProj, sBar],
    perturbMatrix_kernelOfMatrix, show (P *ᵥ fun _ : Fin d ↦ 1 / (d : ℝ)) o = avgRowVec P o by
      rw [← perturbMatrix_kernelOfMatrix (P := P), perturbMatrix_mulVec_uniform],
    radSimplex_weights_of_lt hd hδ (by simpa using h0) b]; simp [sBar]

private lemma lanMeas_eq_withDensity {d m' : ℕ} (hd : 2 ≤ d) {P : Matrix (Fin m') (Fin d) ℝ}
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) {δ : ℝ} (hδ : 0 < δ) (n : ℕ)
    {s : EuclideanSpace ℝ (Fin d)} (hs : ‖s‖ < r₀ d δ) :
    lanMeas hd hP hδ n s = (lanMeas hd hP hδ n 0).withDensity
      (fun ω ↦ ∏ i : Fin n, ENNReal.ofReal (fDens P δ s (ω i))) := by
  have heq : prodMeas hd hP hδ s =
      (prodMeas hd hP hδ 0).withDensity (fun ab ↦ ENNReal.ofReal (fDens P δ s ab)) := by
    refine Measure.ext_of_singleton fun ⟨o, b⟩ ↦ ?_
    rw [← Set.singleton_prod_singleton, Measure.prod_prod, categoricalMeasure_singleton,
      categoricalMeasure_singleton, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
      pushSimplex_weights_eq_mulVec, perturbMatrix_kernelOfMatrix,
      show (fun x : Fin d ↦ ((simplexLoc hd hδ s).weights x : ℝ)) =
        fun x ↦ 1 / (d : ℝ) + tangentProj s x from
        funext fun x ↦ simplexLoc_weights_of_lt hd hδ hs x,
      ← avgRowVec_mul_one_add_wObs hd hP o s, radSimplex_weights_of_lt hd hδ hs b,
      Set.singleton_prod_singleton, withDensity_apply _ (MeasurableSet.singleton (o, b)),
      lintegral_singleton, prodMeas_singleton_zero hd hP hδ o b]
    have h2 : 0 ≤ 1 + ∑ x : Fin d, wObs P o x * s x :=
      le_trans (by norm_num) (half_le_one_add_wObs hd hP hδ hs o)
    have h3 : 0 ≤ 1 + sgn b * (sBar s / δ) :=
      le_trans (by norm_num) ((pos_of_norm_lt_r0 hd hδ hs).2 b).le
    dsimp only [fDens]; rw [ENNReal.ofReal_mul (avgRowVec_nonneg hP o),
      show (1 + sgn b * (sBar s / δ)) / 2 = (1 + sgn b * (sBar s / δ)) * (1 / 2) by ring,
      ENNReal.ofReal_mul h3, ENNReal.ofReal_mul h2]; ring
  have hsf : SigmaFinite ((prodMeas hd hP hδ 0).withDensity
      (fun ab ↦ ENNReal.ofReal (fDens P δ s ab))) := by rw [← heq]; infer_instance
  change (Measure.pi fun _ : Fin n ↦ prodMeas hd hP hδ s) = _
  simp_rw [heq]; exact TauCeti.pi_withDensity _ fun _ ↦ measurable_of_finite _

private lemma integral_prodMeas_zero {d m' : ℕ} (hd : 2 ≤ d) {P : Matrix (Fin m') (Fin d) ℝ}
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) {δ : ℝ} (hδ : 0 < δ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (g : Fin m' × Bool → E) :
    ∫ ab, g ab ∂(prodMeas hd hP hδ 0) =
      ∑ o : Fin m', avgRowVec P o • ((1 / 2 : ℝ) • (g (o, true) + g (o, false))) := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun o _ ↦ ?_; rw [Fintype.sum_bool]
  have hr (b : Bool) : (prodMeas hd hP hδ 0).real {(o, b)} = avgRowVec P o * (1 / 2) := by
    rw [measureReal_def, prodMeas_singleton_zero hd hP hδ o b,
      ← ENNReal.ofReal_mul (avgRowVec_nonneg hP o),
      ENNReal.toReal_ofReal (mul_nonneg (avgRowVec_nonneg hP o) (by norm_num))]
  rw [hr true, hr false, ← smul_add, ← mul_smul]

private lemma integral_scoreVec_mul_zero {d m' : ℕ} (hd : 2 ≤ d) {P : Matrix (Fin m') (Fin d) ℝ}
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) {δ : ℝ} (hδ : 0 < δ) (a b : Fin d) :
    ∫ ab, (scoreVec P δ ab).ofLp a * (scoreVec P δ ab).ofLp b ∂(prodMeas hd hP hδ 0) =
      perturbedFisher P δ a b := by
  have hF : ∑ o : Fin m', P o a * (avgRowVec P o)⁻¹ * P o b =
      fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ)) a b := by
    rw [fisherUnconstrained_uniform_eq, Matrix.mul_apply]; refine Finset.sum_congr rfl fun o _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single o (fun j _ hj ↦ by simp [invDiag_apply, hj])
      (fun hm ↦ absurd (Finset.mem_univ o) hm)]; simp [invDiag_apply, Matrix.transpose_apply]
  have hsq : ∑ o : Fin m', avgRowVec P o * (wObs P o a * wObs P o b) =
      fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ)) a b - 1 := by
    simp_rw [fun o : Fin m' ↦ show avgRowVec P o * (wObs P o a * wObs P o b) =
        P o a * (avgRowVec P o)⁻¹ * P o b - P o a - P o b + avgRowVec P o by
      dsimp only [wObs]; split_ifs with ho
      · rw [ho, zero_mul, eq_zero_of_avgRowVec_eq_zero hd hP ho a,
          eq_zero_of_avgRowVec_eq_zero hd hP ho b]; ring
      · field_simp [ho]; ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, hF, sum_col_eq_one hP, sum_avgRowVec hd hP]
    ring
  rw [integral_prodMeas_zero hd hP hδ]
  simp only [smul_eq_mul, scoreVec, PiLp.add_apply, sgn, ↓reduceIte, Bool.false_eq_true]
  calc ∑ o : Fin m', avgRowVec P o * ((1 / 2) *
        ((wObs P o a + 1 / ((d : ℝ) * δ)) * (wObs P o b + 1 / ((d : ℝ) * δ)) +
         (wObs P o a + (-1) / ((d : ℝ) * δ)) * (wObs P o b + (-1) / ((d : ℝ) * δ))))
      = ∑ o : Fin m', avgRowVec P o * (wObs P o a * wObs P o b) +
          (∑ o : Fin m', avgRowVec P o) * (1 / ((d : ℝ) ^ 2 * δ ^ 2)) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun o _ ↦ by ring
    _ = perturbedFisher P δ a b := by rw [hsq, sum_avgRowVec hd hP, one_mul]; simp [perturbedFisher]

private lemma tendstoInDistribution_lanScore {d m' : ℕ} (hd : 2 ≤ d)
    {P : Matrix (Fin m') (Fin d) ℝ} (hP : IsDiscreteMarkovKernel (kernelOfMatrix P))
    (hInj : Function.Injective P.mulVec) {δ : ℝ} (hδ : 0 < δ) : TendstoInDistribution (lanScore P δ)
      atTop (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (fun n ↦ lanMeas hd hP hδ n 0) (multivariateGaussian 0 (perturbedFisher P δ)) := by
  let P₀ (n : ℕ) := lanMeas hd hP hδ n 0
  let X (n j : ℕ) (ω : Fin n → Fin m' × Bool) : EuclideanSpace ℝ (Fin d) :=
    if hj : j < n then (√(n : ℝ))⁻¹ • scoreVec P δ (ω ⟨j, hj⟩) else 0
  have hindep (n : ℕ) : iIndepFun ((Finset.range n).restrict (X n)) (P₀ n) := by
    let emb : Finset.range n → Fin n := fun j ↦ ⟨j.1, Finset.mem_range.mp j.2⟩
    rw [show (Finset.range n).restrict (X n) = fun j ω ↦ (fun (i : Fin n)
        (y : Fin n → Fin m' × Bool) ↦ (√(n : ℝ))⁻¹ • scoreVec P δ (y i)) (emb j) ω by
      ext j ω k; simp [X, emb, Finset.mem_range.mp j.2]]
    exact iIndepFun.precomp (fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)) (iIndepFun_pi
      (μ := fun _ ↦ prodMeas hd hP hδ 0) (X := fun _ ab ↦ (√(n : ℝ))⁻¹ • scoreVec P δ ab)
      fun _ ↦ (measurable_of_finite _).aemeasurable)
  have h0 : ∫ ab, scoreVec P δ ab ∂(prodMeas hd hP hδ 0) = 0 := by
    rw [integral_prodMeas_zero hd hP hδ]; ext x
    simp only [PiLp.zero_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
      PiLp.add_apply, smul_eq_mul, scoreVec, sgn, ↓reduceIte, Bool.false_eq_true]
    simp_rw [fun o : Fin m' ↦ show avgRowVec P o * ((1 / 2 : ℝ) * ((wObs P o x +
        1 / ((d : ℝ) * δ)) + (wObs P o x + (-1) / ((d : ℝ) * δ)))) = P o x - avgRowVec P o by
      dsimp only [wObs]; split_ifs with ho
      · rw [ho, zero_mul, eq_zero_of_avgRowVec_eq_zero hd hP ho x, sub_zero]
      · field_simp [ho]; ring,
      Finset.sum_sub_distrib, sum_col_eq_one hP, sum_avgRowVec hd hP, sub_self]
  have hmean (n j : ℕ) (hj : j < n) : ∫ ω, X n j ω ∂(P₀ n) = 0 := by
    rw [show X n j = fun ω ↦ (√(n : ℝ))⁻¹ • scoreVec P δ (ω ⟨j, hj⟩) by ext ω k; simp [X, hj],
      integral_smul, integral_comp_eval (μ := fun _ : Fin n ↦ prodMeas hd hP hδ 0) (i := ⟨j, hj⟩)
        (measurable_of_finite _).aestronglyMeasurable, h0, smul_zero]
  have hlind (η : ℝ) (hη : 0 < η) : Tendsto (fun n ↦ ∑ j ∈ Finset.range n,
      ∫ ω in {ω | η < ‖X n j ω‖}, ‖X n j ω‖ ^ 2 ∂(P₀ n)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop
        ((∑ ab : Fin m' × Bool, ‖scoreVec P δ ab‖) / η), eventually_ge_atTop 1] with n hn_gt hn1
    have hn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)
    symm; refine Finset.sum_eq_zero fun j hj ↦ ?_; have hjk : j < n := Finset.mem_range.mp hj
    rw [show {ω : Fin n → Fin m' × Bool | η < ‖X n j ω‖} = ∅ from Set.eq_empty_of_forall_notMem
      fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq, X, hjk, ↓reduceDIte, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos hn_pos] at hω
        linarith [(mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _)
          (Finset.mem_univ (ω ⟨j, hjk⟩))) (inv_nonneg.mpr hn_pos.le)).trans_lt
          ((inv_mul_lt_iff₀ hn_pos).mpr ((div_lt_iff₀ hη).mp hn_gt))], setIntegral_empty]
  have hcov (a b : Fin d) : Tendsto (fun n ↦ ∑ j ∈ Finset.range n,
      ∫ ω, (X n j ω).ofLp a * (X n j ω).ofLp b ∂(P₀ n)) atTop (𝓝 (perturbedFisher P δ a b)) := by
    refine tendsto_const_nhds.congr' ?_; filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hsq : (√(n : ℝ))⁻¹ * (√(n : ℝ))⁻¹ = (n : ℝ)⁻¹ := by
      rw [← mul_inv, ← sq, Real.sq_sqrt hn_pos.le]
    have hterm (j : ℕ) (hj : j ∈ Finset.range n) :
        ∫ ω, (X n j ω).ofLp a * (X n j ω).ofLp b ∂(P₀ n) = (n : ℝ)⁻¹ * perturbedFisher P δ a b := by
      have hjk : j < n := Finset.mem_range.mp hj
      rw [show (fun ω : Fin n → Fin m' × Bool ↦ (X n j ω).ofLp a * (X n j ω).ofLp b) = fun ω ↦
          (n : ℝ)⁻¹ * ((scoreVec P δ (ω ⟨j, hjk⟩)).ofLp a * (scoreVec P δ (ω ⟨j, hjk⟩)).ofLp b) by
          ext ω; simp only [X, hjk, ↓reduceDIte, PiLp.smul_apply, smul_eq_mul]; rw [← hsq]; ring,
        integral_const_mul, integral_comp_eval (E := ℝ) (μ := fun _ : Fin n ↦ prodMeas hd hP hδ 0)
          (i := ⟨j, hjk⟩) (f := fun ab ↦ (scoreVec P δ ab).ofLp a * (scoreVec P δ ab).ofLp b)
          (measurable_of_finite _).aestronglyMeasurable, integral_scoreVec_mul_zero hd hP hδ a b]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_inv_cancel_left₀ hn_pos.ne']
  have hclt := tendstoInDistribution_sum_multivariateGaussian_of_lindeberg
    (perturbedFisher_posDef hd hP hInj hδ).posSemidef (fun _ _ _ ↦ MemLp.of_discrete)
    hindep hmean hlind hcov (HasLaw.id (μ := multivariateGaussian 0 (perturbedFisher P δ)))
  rwa [show (fun n ω ↦ ∑ j ∈ Finset.range n, X n j ω) = lanScore P δ from funext fun n ↦
    funext fun ω ↦ by rw [lanScore, Finset.smul_sum, ← Fin.sum_univ_eq_sum_range]; exact
      Finset.sum_congr rfl fun j _ ↦ by simp [X, j.isLt]] at hclt

private lemma tendsto_remainder_lan {d m' : ℕ} (hd : 2 ≤ d) {P : Matrix (Fin m') (Fin d) ℝ}
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) {δ : ℝ} (hδ : 0 < δ)
    (h : EuclideanSpace ℝ (Fin d)) {η : ℝ} (hη : 0 < η) : Tendsto (fun n : ℕ ↦
      (lanMeas hd hP hδ n 0).real {ω | η ≤ |lanLLR P δ n h ω - (⟪h, lanScore P δ n ω⟫ -
        (1 / 2) * ⟪h, (perturbedFisher P δ).toEuclideanLin h⟫)|}) atTop (𝓝 0) := by
  let μ₀ := prodMeas hd hP hδ 0
  let g (ab : Fin m' × Bool) := ⟪h, WithLp.toLp 2 (wObs P ab.1)⟫ ^ 2 +
    ⟪h, WithLp.toLp 2 (fun _ ↦ sgn ab.2 / ((d : ℝ) * δ))⟫ ^ 2
  have hsplit : ∫ ab, g ab ∂μ₀ = ⟪h, (perturbedFisher P δ).toEuclideanLin h⟫ := by
    have hpt (ab : Fin m' × Bool) : ⟪h, scoreVec P δ ab⟫ ^ 2 = ∑ a : Fin d, ∑ b : Fin d,
        h a * h b * ((scoreVec P δ ab).ofLp a * (scoreVec P δ ab).ofLp b) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, sq, Finset.sum_mul,
        Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hR : ⟪h, (perturbedFisher P δ).toEuclideanLin h⟫ = ∫ ab, ⟪h, scoreVec P δ ab⟫ ^ 2 ∂μ₀ := by
      simp_rw [hpt, MeasureTheory.integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
      rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.inner_toEuclideanCLM]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [integral_const_mul, integral_scoreVec_mul_zero hd hP hδ a b]; ring
    rw [hR, integral_prodMeas_zero hd hP hδ, integral_prodMeas_zero hd hP hδ]
    refine Finset.sum_congr rfl fun o _ ↦ ?_
    simp only [smul_eq_mul, scoreVec, inner_add_right, g, inner_sgn_vec]
    simp only [sgn, ↓reduceIte, Bool.false_eq_true]; ring
  let C := max (∑ o : Fin m', |⟪h, WithLp.toLp 2 (wObs P o)⟫|) |sBar h / δ|
  have hsqrt : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_measureReal_avg_sub_mean_pi μ₀ g hη)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1, hsqrt.eventually_gt_atTop (‖h‖ / r₀ d δ),
    hsqrt.eventually_ge_atTop (2 * C + 1), hsqrt.eventually_gt_atTop (8 * C ^ 3 / η)] with
    n hn1 hr0 _ hcube
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hs_lt : ‖(√(n : ℝ))⁻¹ • h‖ < r₀ d δ := norm_inv_sqrt_smul_lt hn1 (r₀_pos hd hδ) hr0
  have hcube_lt : 4 * C ^ 3 / √(n : ℝ) < η / 2 := by
    rw [div_lt_iff₀ hsn_pos]; linarith [(div_lt_iff₀ hη).mp hcube]
  refine measureReal_mono fun ω hω ↦ ?_; simp only [Set.mem_ofPred_eq] at hω ⊢
  let s := (√(n : ℝ))⁻¹ • h; let u₁ (i : Fin n) := ∑ x : Fin d, wObs P (ω i).1 x * s x
  let u₂ (i : Fin n) := sgn (ω i).2 * (sBar s / δ)
  have hu1 (i : Fin n) : u₁ i = (√(n : ℝ))⁻¹ * ⟪h, WithLp.toLp 2 (wObs P (ω i).1)⟫ := by
    simp only [u₁, s, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hu2 (i : Fin n) : u₂ i =
      (√(n : ℝ))⁻¹ * ⟪h, WithLp.toLp 2 (fun _ ↦ sgn (ω i).2 / ((d : ℝ) * δ))⟫ := by
    rw [inner_sgn_vec]
    simp only [u₂, s, sBar, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring
  have hbd (u v : ℝ) (hu : u = (√(n : ℝ))⁻¹ * v) (hv : |v| ≤ C) :
      |Real.log (1 + u) - (u - u ^ 2 / 2)| ≤ 2 * (C / √(n : ℝ)) ^ 3 := by
    have hu_abs : |u| ≤ C / √(n : ℝ) := by
      rw [hu, abs_mul, abs_inv, abs_of_pos hsn_pos, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right hv hsn_pos.le
    have hu_half : |u| ≤ 1 / 2 := hu_abs.trans (by rw [div_le_iff₀ hsn_pos]; linarith)
    have ht := Real.abs_log_sub_add_sum_range_le (x := -u)
      (by simpa using hu_half.trans_lt (by norm_num)) 2
    rw [Finset.sum_range_succ, Finset.sum_range_one, abs_neg,
      show ((-u) ^ 1 / (↑(0 : ℕ) + 1) + (-u) ^ 2 / (↑(1 : ℕ) + 1)) + Real.log (1 - -u) =
        Real.log (1 + u) - (u - u ^ 2 / 2) by norm_num; ring] at ht
    exact (ht.trans <| (div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg _) 3)
      (by norm_num : (0 : ℝ) < 1 / 2) (by linarith)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hu_abs 3) zero_le_two)
  let r1 (i : Fin n) := Real.log (1 + u₁ i) - (u₁ i - u₁ i ^ 2 / 2)
  let r2 (i : Fin n) := Real.log (1 + u₂ i) - (u₂ i - u₂ i ^ 2 / 2)
  have hrem : |∑ i : Fin n, (r1 i + r2 i)| ≤ 4 * C ^ 3 / √(n : ℝ) :=
    calc |∑ i : Fin n, (r1 i + r2 i)| ≤ ∑ i : Fin n, |r1 i + r2 i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin n, (4 * C ^ 3 / √(n : ℝ) ^ 3) := Finset.sum_le_sum fun i _ ↦
        (abs_add_le _ _).trans <| (add_le_add
          (hbd _ _ (hu1 i) ((Finset.single_le_sum (f := fun x : Fin m' ↦
            |⟪h, WithLp.toLp 2 (wObs P x)⟫|) (fun _ _ ↦ abs_nonneg _)
            (Finset.mem_univ _)).trans (le_max_left _ _)))
          (hbd _ _ (hu2 i) (by
            rw [inner_sgn_vec, abs_mul, show |sgn (ω i).2| = 1 by cases (ω i).2 <;> simp [sgn],
              one_mul]; exact le_max_right _ _))).trans_eq (by rw [div_pow]; ring)
      _ = 4 * C ^ 3 / √(n : ℝ) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          show √(n : ℝ) ^ 3 = (n : ℝ) * √(n : ℝ) by rw [pow_succ, Real.sq_sqrt hn_pos.le]]
        field_simp [hn_pos.ne', hsn_pos.ne']
  have hid : lanLLR P δ n h ω - (⟪h, lanScore P δ n ω⟫ -
      (1 / 2) * ⟪h, (perturbedFisher P δ).toEuclideanLin h⟫) = (∑ i : Fin n, (r1 i + r2 i)) -
        (1 / 2) * ((n : ℝ)⁻¹ * ∑ i : Fin n, g (ω i) - ∫ a, g a ∂μ₀) := by
    have hinner : ⟪h, lanScore P δ n ω⟫ = ∑ i : Fin n, (u₁ i + u₂ i) := by
      simp only [lanScore, inner_smul_right, inner_sum, scoreVec, inner_add_right, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hu1 i, hu2 i]; ring
    have hsq : ∑ i : Fin n, (u₁ i ^ 2 + u₂ i ^ 2) = (n : ℝ)⁻¹ * ∑ i : Fin n, g (ω i) := by
      simp_rw [fun i ↦ show u₁ i ^ 2 + u₂ i ^ 2 = (n : ℝ)⁻¹ * g (ω i) by
        rw [hu1 i, hu2 i]; dsimp only [g]; rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hn_pos.le]
        ring, ← Finset.mul_sum]
    rw [lanLLR, ite_eq_left_iff.mpr (fun hnot ↦ absurd hs_lt hnot), hinner, ← hsplit, ← hsq]
    simp only [r1, r2, u₁, u₂, s, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div]
    ring
  rw [hid] at hω
  have htri := (abs_sub (∑ i : Fin n, (r1 i + r2 i)) ((1 / 2) * ((n : ℝ)⁻¹ * ∑ i : Fin n,
    g (ω i) - ∫ a, g a ∂μ₀))).trans_lt (add_lt_add_of_lt_of_le (hrem.trans_lt hcube_lt) le_rfl)
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)] at htri; linarith [hω.trans_lt htri]

private lemma hasLAN_simplex {d m' : ℕ} (hd : 2 ≤ d) {P : Matrix (Fin m') (Fin d) ℝ}
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) (hInj : Function.Injective P.mulVec)
    {δ : ℝ} (hδ : 0 < δ) : HasLAN atTop (lanMeas hd hP hδ) 0 (fun n : ℕ ↦ √(n : ℝ))
      (lanScore P δ) (lanLLR P δ) (perturbedFisher P δ) := by
  have hev (h : EuclideanSpace ℝ (Fin d)) : ∀ᶠ n : ℕ in atTop,
      1 ≤ n ∧ ‖(√(n : ℝ))⁻¹ • h‖ < r₀ d δ := by
    filter_upwards [(Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop
        (‖h‖ / r₀ d δ), eventually_ge_atTop 1] with n hr0 hn1
    exact ⟨hn1, norm_inv_sqrt_smul_lt hn1 (r₀_pos hd hδ) hr0⟩
  refine HasLAN.of_tendstoInDistribution (perturbedFisher_posDef hd hP hInj hδ).posSemidef
    ((eventually_ge_atTop 1).mono fun _ hn ↦ Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    (tendstoInDistribution_lanScore hd hP hInj hδ) HasLaw.id
    (fun _ _ ↦ (measurable_of_finite _).aemeasurable)
    (fun _ _ ↦ (measurable_of_finite _).aemeasurable)
    (fun h ↦ (hev h).mono fun n ⟨_, hs⟩ ↦ by
      rw [zero_add, lanMeas_eq_withDensity hd hP hδ n hs]
      exact withDensity_absolutelyContinuous _ _)
    (fun h ↦ (hev h).mono fun n ⟨_, hs⟩ ↦ ?_) (fun h ε hε ↦ tendsto_remainder_lan hd hP hδ h hε)
  let s := (√(n : ℝ))⁻¹ • h
  have hdens : lanMeas hd hP hδ n (0 + s) = (lanMeas hd hP hδ n 0).withDensity
      (fun ω ↦ ∏ i : Fin n, ENNReal.ofReal (fDens P δ s (ω i))) := by
    rw [zero_add]; exact lanMeas_eq_withDensity hd hP hδ n hs
  rw [hdens]
  filter_upwards [(lanMeas hd hP hδ n 0).rnDeriv_withDensity (measurable_of_finite _)] with ω hω
  rw [hω, ENNReal.toReal_prod, lanLLR, ite_eq_left_iff.mpr (fun hnot ↦ absurd hs hnot),
    Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hpos1 : 0 < 1 + ∑ x : Fin d, wObs P (ω i).1 x * s x :=
    lt_of_lt_of_le (by norm_num) (half_le_one_add_wObs hd hP hδ hs (ω i).1)
  have hpos2 : 0 < 1 + sgn (ω i).2 * (sBar s / δ) :=
    lt_of_lt_of_le (by norm_num) ((pos_of_norm_lt_r0 hd hδ hs).2 (ω i).2).le
  dsimp only [fDens]; rw [ENNReal.toReal_ofReal (mul_nonneg hpos1.le hpos2.le), Real.exp_add,
    Real.exp_log hpos1, Real.exp_log hpos2]

end SimplexLANModel

section MinimaxAndMain

private noncomputable def estShift {d m' n : ℕ} (est : (Fin n → Fin m') → Fin d → ℝ)
    (δ : ℝ) (ω : Fin n → Fin m' × Bool) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun x ↦
  (est (fun i ↦ (ω i).1) x - 1 / (d : ℝ)) + δ * ((n : ℝ)⁻¹ * ∑ i : Fin n, sgn (ω i).2)

private lemma integral_estShift_le {d m' n : ℕ} (hd : 2 ≤ d) {P : Matrix (Fin m') (Fin d) ℝ}
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) {δ : ℝ} (hδ : 0 < δ)
    (est : (Fin n → Fin m') → Fin d → ℝ) (hn : 1 ≤ n) {h : EuclideanSpace ℝ (Fin d)}
    (hs : ‖(√(n : ℝ))⁻¹ • h‖ < r₀ d δ) : ∫⁻ ω, ENNReal.ofReal (∑ x : Fin d, |√(n : ℝ) *
      (estShift est δ ω x - ((√(n : ℝ))⁻¹ • h) x)|) ∂(lanMeas hd hP hδ n ((√(n : ℝ))⁻¹ • h)) ≤
      ENNReal.ofReal (√(n : ℝ) * worstDistL1Loss hP est + (d : ℝ) * δ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  let s := (√(n : ℝ))⁻¹ • h; let μ := lanMeas hd hP hδ n s
  change ∫⁻ ω, ENNReal.ofReal (∑ x : Fin d, |√(n : ℝ) * (estShift est δ ω x - s x)|) ∂μ ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal (μ := μ) Integrable.of_finite
    (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  let obs : (Fin n → Fin m' × Bool) → Fin n → Fin m' := fun ω i ↦ (ω i).1
  let rad : (Fin n → Fin m' × Bool) → Fin n → Bool := fun ω i ↦ (ω i).2
  let ν := categoricalMeasure (radSimplex hd hδ s)
  let μ_rad : Measure (Fin n → Bool) := Measure.pi fun _ ↦ ν
  let Z (B : Fin n → Bool) : ℝ := δ * ((n : ℝ)⁻¹ * ∑ i : Fin n, sgn (B i)) - sBar s
  have hint_mono : ∫ ω, ∑ x : Fin d, |√(n : ℝ) * (estShift est δ ω x - s x)| ∂μ ≤
      ∫ ω, √(n : ℝ) * ∑ x : Fin d, |est (obs ω) x - ((simplexLoc hd hδ s).weights x : ℝ)| ∂μ +
      ∫ ω, (d : ℝ) * (√(n : ℝ) * |Z (rad ω)|) ∂μ := by
    refine (integral_mono Integrable.of_finite Integrable.of_finite fun ω ↦ ?_).trans_eq
      (integral_add Integrable.of_finite Integrable.of_finite)
    calc ∑ x : Fin d, |√(n : ℝ) * (estShift est δ ω x - s x)|
        ≤ ∑ x : Fin d, (√(n : ℝ) * |est (obs ω) x - ((simplexLoc hd hδ s).weights x : ℝ)|) +
            ∑ _ : Fin d, (√(n : ℝ) * |Z (rad ω)|) := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun x _ ↦ ?_
          rw [show √(n : ℝ) * (estShift est δ ω x - s x) = √(n : ℝ) *
              (est (obs ω) x - ((simplexLoc hd hδ s).weights x : ℝ)) + √(n : ℝ) * Z (rad ω) by
            rw [simplexLoc_weights_of_lt hd hδ hs x, estShift, tangentProj]; dsimp only [Z]; ring]
          exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_pos hsn_pos])
      _ = √(n : ℝ) * ∑ x : Fin d, |est (obs ω) x - ((simplexLoc hd hδ s).weights x : ℝ)| +
            (d : ℝ) * (√(n : ℝ) * |Z (rad ω)|) := by
          rw [← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have h1 : ∫ ω, √(n : ℝ) * ∑ x : Fin d, |est (obs ω) x - ((simplexLoc hd hδ s).weights x : ℝ)| ∂μ ≤
      √(n : ℝ) * worstDistL1Loss hP est := by
    have hmap : μ.map obs = distResponseMeasure hP (simplexLoc hd hδ s) n := by
      change (Measure.pi fun _ ↦ prodMeas hd hP hδ s).map (fun ω i ↦ (ω i).1) = _
      rw [Measure.pi_map_pi (fun _ ↦ (measurable_of_finite _).aemeasurable),
        distResponseMeasure_def, sampleMeasure_def]
      congr 1; funext _; rw [Measure.map_fst_prod, measure_univ, one_smul]
    rw [integral_const_mul, show ∫ ω, ∑ x : Fin d, |est (obs ω) x -
        ((simplexLoc hd hδ s).weights x : ℝ)| ∂μ = distL1Loss hP est (simplexLoc hd hδ s) by
      rw [distL1Loss_def, ← hmap, integral_map (measurable_of_finite obs).aemeasurable
        Integrable.of_finite.1]]
    exact mul_le_mul_of_nonneg_left (distL1Loss_le_worstDistL1Loss hP est _) hsn_pos.le
  have hν_mean : ∫ b : Bool, sgn b ∂ν = sBar s / δ := by
    rw [integral_categoricalMeasure, Fintype.sum_bool, radSimplex_weights_of_lt hd hδ hs true,
      radSimplex_weights_of_lt hd hδ hs false]; simp [sgn]; ring
  have hZ_abs : ∫ B, |Z B| ∂μ_rad ≤ δ / √(n : ℝ) := by
    have hν_var : Var[sgn; ν] ≤ 1 := by
      rw [variance_eq_sub MemLp.of_discrete, show ∫ b : Bool, (sgn ^ 2) b ∂ν = 1 by
        simp_rw [Pi.pow_apply, show ∀ b, sgn b ^ 2 = 1 by intro b; cases b <;> simp [sgn],
          integral_const, probReal_univ, smul_eq_mul, mul_one], hν_mean]
      linarith [sq_nonneg (sBar s / δ)]
    have hZ_sq : ∫ B, |Z B| ^ 2 ∂μ_rad ≤ δ ^ 2 / (n : ℝ) := by
      have hZ_eq (B : Fin n → Bool) :
          |Z B| ^ 2 = δ ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, sgn (B i) - ∫ b, sgn b ∂ν) ^ 2 := by
        rw [sq_abs]; dsimp only [Z]; rw [hν_mean]; field_simp [hδ.ne']
      simp_rw [hZ_eq]
      rw [integral_const_mul, pi_avg_sub_mean_sq_integral ν sgn hn, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _) hν_var) hn_pos.le
    have hcs : (∫ B, |Z B| ∂μ_rad) ^ 2 ≤ ∫ B, |Z B| ^ 2 ∂μ_rad := by
      have hv := variance_nonneg (fun B ↦ |Z B|) μ_rad
      rw [variance_eq_sub MemLp.of_discrete] at hv; simpa [Pi.pow_apply] using sub_nonneg.mp hv
    exact (Real.le_sqrt_of_sq_le (hcs.trans hZ_sq)).trans_eq
      (by rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hδ.le])
  have h2 : ∫ ω, (d : ℝ) * (√(n : ℝ) * |Z (rad ω)|) ∂μ ≤ (d : ℝ) * δ := by
    have hmap : μ.map rad = μ_rad := by
      change (Measure.pi fun _ ↦ prodMeas hd hP hδ s).map (fun ω i ↦ (ω i).2) = _
      rw [Measure.pi_map_pi (fun _ ↦ (measurable_of_finite _).aemeasurable)]
      congr 1; funext _; rw [Measure.map_snd_prod, measure_univ, one_smul]
    rw [integral_const_mul, integral_const_mul, show ∫ ω, |Z (rad ω)| ∂μ = ∫ B, |Z B| ∂μ_rad by
      rw [← hmap, integral_map (measurable_of_finite rad).aemeasurable Integrable.of_finite.1]]
    calc (d : ℝ) * (√(n : ℝ) * ∫ B, |Z B| ∂μ_rad) ≤ (d : ℝ) * (√(n : ℝ) * (δ / √(n : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZ_abs hsn_pos.le) (by positivity)
      _ = (d : ℝ) * δ := by field_simp [hsn_pos.ne']
  linarith

private lemma injective_lower_bound_of_delta {d m' : ℕ} (hd : 2 ≤ d) {P : Matrix (Fin m') (Fin d) ℝ}
    (hP : IsDiscreteMarkovKernel (kernelOfMatrix P)) (hInj : Function.Injective P.mulVec)
    (est : (n : ℕ) → (Fin n → Fin m') → Fin d → ℝ) {δ : ℝ} (hδ : 0 < δ) : ENNReal.ofReal
      (∑ x : Fin d, √(2 * fisherConstrainedInv P (fun _ ↦ 1 / (d : ℝ)) x x / Real.pi)) ≤
      (Filter.atTop.liminf fun n : ℕ ↦ ENNReal.ofReal (√(n : ℝ) * worstDistL1Loss hP (est n))) +
        ENNReal.ofReal ((d : ℝ) * δ) := by
  have hI₀_pd := perturbedFisher_posDef hd hP hInj hδ
  let W : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ ∑ x : Fin d, |z x|
  let T (n : ℕ) (ω : Fin n → Fin m' × Bool) : EuclideanSpace ℝ (Fin d) := estShift (est n) δ ω
  have hbowl : IsBowlShaped W := by
    refine (isBowlShaped_iff _).mpr ⟨fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun a _ ↦
      ⟨isClosed_Iic.preimage (continuous_finsetSum Finset.univ fun x _ ↦
        continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) x)),
      fun u hu v hv s t hs ht hst ↦ ?_, fun u hu ↦ by simpa [W, abs_neg] using hu⟩⟩
    simp only [Set.mem_ofPred_eq] at hu hv ⊢
    calc ∑ x : Fin d, |(s • u + t • v) x| ≤ ∑ x : Fin d, (s * |u x| + t * |v x|) :=
          Finset.sum_le_sum fun x _ ↦ (abs_add_le _ _).trans_eq
            (by simp [abs_mul, abs_of_nonneg hs, abs_of_nonneg ht])
      _ ≤ a := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          change s * W u + t * W v ≤ a; nlinarith
  have hgauss : ENNReal.ofReal (∑ x : Fin d,
      √(2 * fisherConstrainedInv P (fun _ ↦ 1 / (d : ℝ)) x x / Real.pi)) ≤
      ∫⁻ z : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (W z)
        ∂(multivariateGaussian 0 (perturbedFisher P δ)⁻¹) := by
    let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) (perturbedFisher P δ)⁻¹
    have hS := hI₀_pd.inv.posSemidef
    have hterm (x : Fin d) : ∫⁻ z : EuclideanSpace ℝ (Fin d), ENNReal.ofReal |z x| ∂μ =
        ENNReal.ofReal √(2 * (perturbedFisher P δ)⁻¹ x x / Real.pi) := by
      let ex := EuclideanSpace.single x (1 : ℝ)
      let vx : ℝ≥0 := ⟨ex.ofLp ⬝ᵥ (perturbedFisher P δ)⁻¹.mulVec ex.ofLp,
        hS.dotProduct_mulVec_nonneg ex.ofLp⟩
      have hvx : (vx : ℝ) = (perturbedFisher P δ)⁻¹ x x := by
        change (PiLp.single 2 x (1 : ℝ)).ofLp ⬝ᵥ
          (perturbedFisher P δ)⁻¹.mulVec (PiLp.single 2 x (1 : ℝ)).ofLp = _
        rw [PiLp.ofLp_single]; simp [single_dotProduct, Matrix.mulVec_single]
      simp_rw [fun z : EuclideanSpace ℝ (Fin d) ↦ show z x = ⟪z, ex⟫ by
        rw [EuclideanSpace.inner_single_right]; simp]
      rw [← lintegral_map (f := fun y : ℝ ↦ ENNReal.ofReal |y|) (g := fun z ↦ ⟪z, ex⟫)
          continuous_abs.measurable.ennreal_ofReal (by fun_prop),
        show μ.map (fun z ↦ ⟪z, ex⟫) = gaussianReal 0 vx by
          simpa [inner_zero_left] using map_inner_right_multivariateGaussian 0 ex hS,
        ← ofReal_integral_eq_lintegral_ofReal (integrable_abs_gaussianReal 0 vx)
          (Eventually.of_forall fun _ ↦ abs_nonneg _), integral_abs_gaussianReal vx, hvx]
    have hval : ∫⁻ z : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (W z) ∂μ =
        ENNReal.ofReal (∑ x : Fin d, √(2 * (perturbedFisher P δ)⁻¹ x x / Real.pi)) := by
      change ∫⁻ z : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (∑ x : Fin d, |z x|) ∂μ = _
      rw [show (fun z : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (∑ x : Fin d, |z x|)) =
          fun z ↦ ∑ x : Fin d, ENNReal.ofReal |z x| from
          funext fun z ↦ ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _,
        lintegral_finsetSum Finset.univ (f := fun x (z : EuclideanSpace ℝ (Fin d)) ↦
          ENNReal.ofReal |z x|) fun x _ ↦ (continuous_abs.comp
            (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) x)).measurable.ennreal_ofReal]
      simp_rw [hterm, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.sqrt_nonneg _]
    rw [hval]; refine ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun x _ ↦ Real.sqrt_le_sqrt ?_)
    rw [perturbedFisher_inv hd hP hInj hδ, Matrix.add_apply, Matrix.smul_apply, allOnesMat_apply,
      smul_eq_mul, mul_one]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg δ)) zero_le_two) Real.pi_pos.le
  refine (hgauss.trans (localAsymptoticMinimax_bowlShaped (hasLAN_simplex hd hP hInj hδ) hI₀_pd
    (T := T) (fun _ _ ↦ (measurable_of_finite _).aemeasurable) hbowl)).trans (sSup_le ?_)
  rintro _ ⟨c, _, rfl⟩
  have hev : ∀ᶠ n : ℕ in atTop, sSup ((fun h ↦ ∫⁻ ω,
      ENNReal.ofReal (W (√(n : ℝ) • (T n ω - (0 + (√(n : ℝ))⁻¹ • h))))
        ∂(lanMeas hd hP hδ n (0 + (√(n : ℝ))⁻¹ • h))) '' Metric.closedBall 0 c) ≤
      ENNReal.ofReal (√(n : ℝ) * worstDistL1Loss hP (est n)) + ENNReal.ofReal ((d : ℝ) * δ) := by
    filter_upwards [eventually_ge_atTop 1, (Real.tendsto_sqrt_atTop.comp
      tendsto_natCast_atTop_atTop).eventually_gt_atTop (c / r₀ d δ)] with n hn1 hr0
    have h0 : 0 ≤ distL1Loss hP (est n) (uniformSimplex (by omega : 1 ≤ d)) := by
      rw [distL1Loss_def]; exact integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    rw [← ENNReal.ofReal_add (mul_nonneg (Real.sqrt_nonneg _)
      (h0.trans (distL1Loss_le_worstDistL1Loss hP _ _))) (by positivity)]
    refine sSup_le ?_; rintro _ ⟨h, hh, rfl⟩
    have hs_lt : ‖(√(n : ℝ))⁻¹ • h‖ < r₀ d δ := norm_inv_sqrt_smul_lt hn1 (r₀_pos hd hδ)
      (lt_of_le_of_lt (div_le_div_of_nonneg_right
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hh) (r₀_pos hd hδ).le) hr0)
    simpa [W, T, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, zero_add] using
      integral_estShift_le hd hP hδ (est n) hn1 hs_lt
  exact (Filter.liminf_le_liminf hev).trans_eq
    (Monotone.map_liminf_of_continuousAt (f := fun x : ℝ≥0∞ ↦ x + ENNReal.ofReal ((d : ℝ) * δ))
      (fun _ _ h ↦ add_le_add h le_rfl)
      (fun n : ℕ ↦ ENNReal.ofReal (√(n : ℝ) * worstDistL1Loss hP (est n)))
      (continuous_id.add continuous_const).continuousAt).symm

end MinimaxAndMain

/-- **General Non-Regular Asymptotic Distribution $L_1$ Lower Bound** (`arXiv:2603.11523v2`):
for any $\varepsilon$-LDP mechanism $M$ ($d \ge 2, \varepsilon > 0$) and any arbitrary (not
necessarily unbiased or locally regular) estimator sequence `est`, letting $P_{\mathrm{ext}}$ be
its extremalization (`extremalizePerturb`), either $P_{\mathrm{ext}}$ is not column-injective and
$\liminf_{n \to \infty} \sqrt{n}\,\mathcal{L}_1(\mathrm{est}_n) = \infty$, or $P_{\mathrm{ext}}$
is injective and
$\sum_x \sqrt{\frac{2}{\pi}(\mathscr{I}_C^+(P_{\mathrm{ext}}, \frac{1}{d}\mathbf{1}))_{x,x}} \le
\liminf_{n \to \infty} \sqrt{n}\,\mathcal{L}_1(\mathrm{est}_n)$. -/
theorem simplexLAN_worstDistL1Loss_lower_bound {d m : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε)
    {M : Fin d → Fin m → ℝ} (hM : IsLDPMechanism M ε)
    (est : (n : ℕ) → (Fin n → Fin m) → Fin d → ℝ) :
    let Pext := extremalizePerturb (by omega : 1 ≤ d) M ε
    (¬ Function.Injective Pext.mulVec ∧
      (Filter.atTop.liminf fun n : ℕ ↦
        ENNReal.ofReal (√(n : ℝ) * worstDistL1Loss (isLDPMechanism_iff.mp hM).1 (est n))) = ⊤) ∨
    (Function.Injective Pext.mulVec ∧
      ENNReal.ofReal (∑ x : Fin d,
        √(2 * fisherConstrainedInv Pext (fun _ ↦ 1 / (d : ℝ)) x x / Real.pi)) ≤
        Filter.atTop.liminf fun n : ℕ ↦
          ENNReal.ofReal (√(n : ℝ) * worstDistL1Loss (isLDPMechanism_iff.mp hM).1 (est n))) := by
  intro Pext; have hd1 : 1 ≤ d := by omega
  have hM_ker := (isLDPMechanism_iff.mp hM).1
  have hPext_ker : IsDiscreteMarkovKernel (kernelOfMatrix Pext) :=
    (isLDPMechanism_iff.mp (extremalization_exists hd1 hM hε.le).2.1).1
  let est_ext (n : ℕ) := extremalizeEstimator (est n)
  have hlim_eq : (Filter.atTop.liminf fun n : ℕ ↦
      ENNReal.ofReal (√(n : ℝ) * worstDistL1Loss hM_ker (est n))) = Filter.atTop.liminf fun n : ℕ ↦
        ENNReal.ofReal (√(n : ℝ) * worstDistL1Loss hPext_ker (est_ext n)) := by
    congr 1; funext n; rw [(extremalizeEstimator_preserves_risks hd1 hM hε.le _).2.2.2.2.2.2.1]
  by_cases hInj : Function.Injective Pext.mulVec
  · right; refine ⟨hInj, ?_⟩; rw [hlim_eq]
    refine ENNReal.le_of_forall_pos_le_add fun ε₀ hε₀ _ ↦ ?_
    have hd_pos : (0 : ℝ) < d := by positivity
    have hbound := injective_lower_bound_of_delta hd hPext_ker hInj est_ext
      (div_pos (NNReal.coe_pos.mpr hε₀) hd_pos)
    rwa [show ENNReal.ofReal ((d : ℝ) * ((ε₀ : ℝ) / d)) = (ε₀ : ℝ≥0∞) by
      rw [mul_div_cancel₀ _ hd_pos.ne', ENNReal.ofReal_coe_nnreal]] at hbound
  · left; refine ⟨hInj, ?_⟩; rw [hlim_eq]
    exact liminf_worstDistL1Loss_eq_top_of_not_injective hd hPext_ker
      (by simpa [perturbMatrix_kernelOfMatrix] using hInj) est_ext

end Papers.arxiv_2603_11523
