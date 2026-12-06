module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walid Hachem, "The SK model with a sparse
   variance profile: free energy and AMP-based magnetization estimation at high temperature",
   arXiv:2604.25535 (v2), https://arxiv.org/abs/2604.25535. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25535.FreeEnergyTwoSite

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Fixed-Point Contraction and Lemma 8

Contraction-based concentration bounds (Equation (12)) and complete proof of **Lemma 8**:
uniform concentration
$\mathbb{E}\langle \| R_{12} - q^{(n)} \|_n^2 \rangle_u \le C / \sqrt{K_n}$ for the replica
overlap vector $R_{12} = t S^{(n)} (\sigma^1 \sigma^2)$ around the overlap fixed point $q^{(n)}$.

## Main declarations

- `Papers.arxiv_2604_25535.r12_step3_p_sub_q_bound`: fixed-point concentration of
  $p = t S^{(n)} m^2$ around $q^{(n)}$ (Equation (12)).
- `Papers.arxiv_2604_25535.lemma_R12`: **Lemma 8**.

## Source correspondence

- Walid Hachem, *The SK model with a sparse variance profile: free energy and AMP-based
  magnetization estimation at high temperature*, `arXiv:2604.25535v2`:
  - Section 2.1 (`arxiv.tex`, lines 718--724, 879--923): Lemma 8 and concentration
    (Equation (12), Equation (9)).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2604_25535

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Topology ENNReal NNReal BigOperators

private lemma normN_sub_sq_le_two_add {n : ℕ} (hn : 0 < n) (a b c : Fin n → ℝ) :
    normN (a - c) ^ 2 ≤ 2 * normN (a - b) ^ 2 + 2 * normN (b - c) ^ 2 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [normN_sq hn, normN_sq hn, normN_sq hn, ← mul_div_assoc, ← mul_div_assoc, ← add_div,
    div_le_div_iff_of_pos_right hn', Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [Pi.sub_apply]
  nlinarith [sq_nonneg ((a i - b i) - (b i - c i))]

/-! ### Step 3 (Equation (12)) and Lemma 8 -/

theorem r12_step3_p_sub_q_bound {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ}
    {Cs t : ℝ} (hK : SatisfiesAssK S K Cs) (ht : SatisfiesAssHTNonneg t S) (h : ℝ) :
    ∃ C > 0, ∀ {n : ℕ} (_hn : 0 < n) {u : ℝ} (_hu : u ∈ Set.Icc (0 : ℝ) 1)
      {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {W : Ω → Matrix (Fin n) (Fin n) ℝ} {η : Ω → Fin n → ℝ}
      (_hI : IsInterpolatedSKField t (S n) (overlapSol t h (S n)) P W η),
      ∫ ω, normN ((fun i ↦ t * ∑ j : Fin n, S n i j * interpMag u (W ω) h (η ω) j ^ 2) -
          overlapSol t h (S n)) ^ 2 ∂P ≤
        C / Real.sqrt (K n) := by
  classical
  obtain ⟨C₁, hC₁_pos, h1⟩ := r12_canonical_one_site_expect hK ht h
  obtain ⟨C₂, hC₂_pos, h2⟩ := r12_canonical_two_site_expect hK ht h
  have ht0 : 0 ≤ t := ht.nonneg
  let α : ℝ := t * cRow S
  have hα_nn : 0 ≤ α := mul_nonneg ht0 hK.cRow_nonneg
  have hα_lt : α < 1 := ht.mul_cRow_lt.trans log_two_lt_one
  have h1_sub_α_pos : 0 < 1 - α := sub_pos.mpr hα_lt
  have h1_sub_α2_pos : 0 < 1 - α ^ 2 := sub_pos.mpr (by nlinarith)
  let C₃ : ℝ := (C₂ + 2 * C₁) / (1 - α ^ 2)
  let C₄ : ℝ := (1 - α)⁻¹ ^ 2 * (2 * max (C₁ ^ 2) 4 + 2 * C₃)
  refine ⟨2 * C₃ + 2 * C₄, by positivity,
    fun {n} hn {u} hu {Ω} _ {P} {W} {η} hI ↦ ?_⟩
  have hprob : IsProbabilityMeasure P := hI.isSKMatrix.isProbabilityMeasure
  have hS_vp := hK.isVarianceProfile hn
  have hK_pos : 0 < K n := hK.isSparsityScale.pos hn
  have hcontr : t * rowSumNorm (S n) ≤ α :=
    mul_le_mul_of_nonneg_left (hK.rowSumNorm_le_cRow hn) ht0
  have hcontr_lt1 : t * rowSumNorm (S n) < 1 := hcontr.trans_lt hα_lt
  let q := overlapSol t h (S n)
  have hq_sol := isOverlapSolution_overlapSol (h := h) ht0 hcontr_lt1 hS_vp.nonneg
  have hq : ∀ r : Fin n, 0 ≤ q r := hq_sol.nonneg
  let p_vec (ω : Ω) (i : Fin n) : ℝ :=
    t * ∑ j : Fin n, S n i j * interpMag u (W ω) h (η ω) j ^ 2
  let g_Xp (ω : Ω) : Fin n → ℝ :=
    qIterStep t h (S n) (fun j ↦ u * p_vec ω j + (1 - u) * q j)
  let Ep : Fin n → ℝ := fun i ↦ ∫ ω, p_vec ω i ∂P
  let Eg : Fin n → ℝ := fun i ↦ ∫ ω, g_Xp ω i ∂P
  let c_vec : Fin n → ℝ := qIterStep t h (S n) (fun j ↦ u * Ep j + (1 - u) * q j)
  have hp_eq : ∀ W₀ η₀ i,
      t * ∑ j : Fin n, S n i j * interpMag u W₀ h η₀ j ^ 2 =
        cavityP u t (S n) ∅ i W₀ h η₀ :=
    fun W₀ η₀ i ↦ by simp only [cavityP_def, interpMag_eq_cavityMag_empty]
  have hp_int_i : ∀ i : Fin n, Integrable (fun ω ↦ p_vec ω i) P := fun i ↦ by
    dsimp only [p_vec]; simp_rw [hp_eq]
    exact integrable_interp_cont_bound hI
      (F := fun W₀ η₀ ↦ cavityP u t (S n) ∅ i W₀ h η₀)
      (continuous_cavityP u t (S n) ∅ h i) (B := t * rowSumNorm (S n))
      fun W₀ η₀ ↦ abs_cavityP_le ht0 hS_vp.nonneg ∅ i W₀ h η₀
  have hg_int_i : ∀ i : Fin n, Integrable (fun ω ↦ g_Xp ω i) P := fun i ↦ by
    dsimp only [g_Xp, p_vec]; simp_rw [qIterStep_apply, hp_eq]
    exact integrable_interp_cont_bound hI
      (F := fun W₀ η₀ ↦ t * ∑ j : Fin n, S n i j *
        skOverlapFun h (u * cavityP u t (S n) ∅ j W₀ h η₀ + (1 - u) * q j))
      (continuous_const.mul (continuous_sum_finset _ fun j _ ↦
        continuous_const.mul ((continuous_skOverlapFun h).comp
          ((continuous_const.mul (continuous_cavityP u t (S n) ∅ h j)).add continuous_const))))
      (B := t * rowSumNorm (S n)) fun W₀ η₀ ↦ by
      rw [abs_mul, abs_of_nonneg ht0]
      refine mul_le_mul_of_nonneg_left ?_ ht0
      calc |∑ j : Fin n, S n i j * skOverlapFun h (u * cavityP u t (S n) ∅ j W₀ h η₀ +
              (1 - u) * q j)|
          ≤ ∑ j : Fin n, |S n i j * skOverlapFun h _| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin n, S n i j := Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul, abs_of_nonneg (hS_vp.nonneg i j),
              abs_of_nonneg (skOverlapFun_nonneg _ _)]
            exact mul_le_of_le_one_right (hS_vp.nonneg i j) (skOverlapFun_le_one _ _)
        _ ≤ rowSumNorm (S n) := sum_row_le_rowSumNorm_of_nonneg hS_vp.nonneg i
  have hp_sq_int_i : ∀ i : Fin n, Integrable (fun ω ↦ p_vec ω i ^ 2) P := fun i ↦ by
    dsimp only [p_vec]; simp_rw [hp_eq]
    exact integrable_interp_cont_bound hI
      (F := fun W₀ η₀ ↦ cavityP u t (S n) ∅ i W₀ h η₀ ^ 2)
      ((continuous_cavityP u t (S n) ∅ h i).pow 2) (B := 1) fun W₀ η₀ ↦ by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _)
        ((abs_cavityP_le ht0 hS_vp.nonneg ∅ i W₀ h η₀).trans hcontr_lt1.le)
  have hg_sq_int_i : ∀ i : Fin n, Integrable (fun ω ↦ g_Xp ω i ^ 2) P := fun i ↦ by
    dsimp only [g_Xp, p_vec]; simp_rw [qIterStep_apply, hp_eq]
    exact integrable_interp_cont_bound hI
      (F := fun W₀ η₀ ↦ (t * ∑ j : Fin n, S n i j *
        skOverlapFun h (u * cavityP u t (S n) ∅ j W₀ h η₀ + (1 - u) * q j)) ^ 2)
      ((continuous_const.mul (continuous_sum_finset _ fun j _ ↦
        continuous_const.mul ((continuous_skOverlapFun h).comp
          ((continuous_const.mul (continuous_cavityP u t (S n) ∅ h j)).add
            continuous_const)))).pow 2) (B := 1) fun W₀ η₀ ↦ by
      rw [abs_pow]
      have hb : |t * ∑ j : Fin n, S n i j *
          skOverlapFun h (u * cavityP u t (S n) ∅ j W₀ h η₀ + (1 - u) * q j)| ≤
          t * rowSumNorm (S n) := by
        rw [abs_mul, abs_of_nonneg ht0]
        refine mul_le_mul_of_nonneg_left ?_ ht0
        calc |∑ j : Fin n, S n i j * skOverlapFun h _|
            ≤ ∑ j : Fin n, |S n i j * skOverlapFun h _| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin n, S n i j := Finset.sum_le_sum fun j _ ↦ by
              rw [abs_mul, abs_of_nonneg (hS_vp.nonneg i j),
                abs_of_nonneg (skOverlapFun_nonneg _ _)]
              exact mul_le_of_le_one_right (hS_vp.nonneg i j) (skOverlapFun_le_one _ _)
          _ ≤ rowSumNorm (S n) := sum_row_le_rowSumNorm_of_nonneg hS_vp.nonneg i
      exact pow_le_one₀ (abs_nonneg _) (hb.trans hcontr_lt1.le)
  have hp_norm_sq_int : Integrable (fun ω ↦ normN (p_vec ω) ^ 2) P := by
    simp_rw [normN_sq hn]
    exact (integrable_finsetSum Finset.univ fun i _ ↦ hp_sq_int_i i).div_const _
  have hg_norm_sq_int : Integrable (fun ω ↦ normN (g_Xp ω) ^ 2) P := by
    simp_rw [normN_sq hn]
    exact (integrable_finsetSum Finset.univ fun i _ ↦ hg_sq_int_i i).div_const _
  have hp_Ep_norm_sq_int : Integrable (fun ω ↦ normN (p_vec ω - Ep) ^ 2) P := by
    simp_rw [normN_sq hn, Pi.sub_apply]
    refine (integrable_finsetSum Finset.univ fun i _ ↦ ?_).div_const _
    have hsub : (fun ω ↦ (p_vec ω i - Ep i) ^ 2) =
        fun ω ↦ p_vec ω i ^ 2 - 2 * Ep i * p_vec ω i + Ep i ^ 2 := by ext ω; ring
    rw [hsub]
    exact ((hp_sq_int_i i).sub ((hp_int_i i).const_mul _)).add (integrable_const _)
  have hg_c_norm_sq_int : Integrable (fun ω ↦ normN (g_Xp ω - c_vec) ^ 2) P := by
    simp_rw [normN_sq hn, Pi.sub_apply]
    refine (integrable_finsetSum Finset.univ fun i _ ↦ ?_).div_const _
    have hsub : (fun ω ↦ (g_Xp ω i - c_vec i) ^ 2) =
        fun ω ↦ g_Xp ω i ^ 2 - 2 * c_vec i * g_Xp ω i + c_vec i ^ 2 := by ext ω; ring
    rw [hsub]
    exact ((hg_sq_int_i i).sub ((hg_int_i i).const_mul _)).add (integrable_const _)
  have hEp_sub_Eg : normN (Ep - Eg) ≤ C₁ / Real.sqrt (K n) := by
    refine (normN_le_sup_norm hn (Ep - Eg)).trans ?_
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    simp only [Pi.sub_apply, Real.norm_eq_abs, Ep, Eg, g_Xp, qIterStep_apply]
    have hm_sq_int : ∀ j : Fin n, Integrable (fun ω ↦ interpMag u (W ω) h (η ω) j ^ 2) P :=
      fun j ↦ integrable_interp_cont_bound hI
        (F := fun W₀ η₀ ↦ interpMag u W₀ h η₀ j ^ 2)
        ((continuous_interpMag_pair u h j).pow 2) (B := 1) fun W₀ η₀ ↦ by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_interpMag_le_one u W₀ h η₀ j)
    have hgj_int : ∀ j : Fin n, Integrable (fun ω ↦
        skOverlapFun h (u * p_vec ω j + (1 - u) * q j)) P := fun j ↦ by
      dsimp only [p_vec]; simp_rw [hp_eq]
      exact integrable_interp_cont_bound hI
        (F := fun W₀ η₀ ↦ skOverlapFun h (u * cavityP u t (S n) ∅ j W₀ h η₀ + (1 - u) * q j))
        ((continuous_skOverlapFun h).comp
          ((continuous_const.mul (continuous_cavityP u t (S n) ∅ h j)).add continuous_const))
        (B := 1) fun _ _ ↦ by
        rw [abs_of_nonneg (skOverlapFun_nonneg _ _)]; exact skOverlapFun_le_one _ _
    have hEp_eq : ∫ ω, (t * ∑ j : Fin n, S n i j * interpMag u (W ω) h (η ω) j ^ 2) ∂P =
        t * ∑ j : Fin n, S n i j * ∫ ω, interpMag u (W ω) h (η ω) j ^ 2 ∂P := by
      rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ (hm_sq_int j).const_mul _]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
    have hEg_eq : ∫ ω, (t * ∑ j : Fin n, S n i j *
          skOverlapFun h (u * p_vec ω j + (1 - u) * q j)) ∂P =
        t * ∑ j : Fin n, S n i j *
          ∫ ω, skOverlapFun h (u * p_vec ω j + (1 - u) * q j) ∂P := by
      rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ (hgj_int j).const_mul _]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
    rw [show (∫ ω, p_vec ω i ∂P) - ∫ ω, (t * ∑ j : Fin n, S n i j *
          skOverlapFun h (u * p_vec ω j + (1 - u) * q j)) ∂P =
        t * ∑ j : Fin n, S n i j * (∫ ω, interpMag u (W ω) h (η ω) j ^ 2 ∂P -
          ∫ ω, skOverlapFun h (u * p_vec ω j + (1 - u) * q j) ∂P) by
      rw [hEp_eq, hEg_eq, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring]
    rw [abs_mul, abs_of_nonneg ht0]
    calc t * |∑ j : Fin n, S n i j * (∫ ω, interpMag u (W ω) h (η ω) j ^ 2 ∂P -
            ∫ ω, skOverlapFun h (u * p_vec ω j + (1 - u) * q j) ∂P)|
        ≤ t * ∑ j : Fin n, |S n i j * (∫ ω, interpMag u (W ω) h (η ω) j ^ 2 ∂P -
            ∫ ω, skOverlapFun h (u * p_vec ω j + (1 - u) * q j) ∂P)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) ht0
      _ ≤ t * ∑ j : Fin n, S n i j * (C₁ / Real.sqrt (K n)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) ht0
          rw [abs_mul, abs_of_nonneg (hS_vp.nonneg i j)]
          exact mul_le_mul_of_nonneg_left (h1 hn hu hq hI j) (hS_vp.nonneg i j)
      _ = (t * ∑ j : Fin n, S n i j) * (C₁ / Real.sqrt (K n)) := by
          rw [← Finset.sum_mul]; ring
      _ ≤ 1 * (C₁ / Real.sqrt (K n)) := mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left (sum_row_le_rowSumNorm_of_nonneg hS_vp.nonneg i)
            ht0).trans hcontr_lt1.le) (by positivity)
      _ = C₁ / Real.sqrt (K n) := one_mul _
  have hnorm_sq_diff : |∫ ω, normN (p_vec ω) ^ 2 ∂P - ∫ ω, normN (g_Xp ω) ^ 2 ∂P| ≤
      C₂ / Real.sqrt (K n) := by
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hL : ∫ ω, normN (p_vec ω) ^ 2 ∂P =
        (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, p_vec ω i ^ 2 ∂P := by
      simp_rw [normN_sq hn, div_eq_inv_mul]
      rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hp_sq_int_i i]
    have hR : ∫ ω, normN (g_Xp ω) ^ 2 ∂P =
        (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, g_Xp ω i ^ 2 ∂P := by
      simp_rw [normN_sq hn, div_eq_inv_mul]
      rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hg_sq_int_i i]
    rw [hL, hR, ← mul_sub, abs_mul, abs_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
    calc (n : ℝ)⁻¹ * |∑ i : Fin n, (∫ ω, p_vec ω i ^ 2 ∂P - ∫ ω, g_Xp ω i ^ 2 ∂P)|
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |∫ ω, p_vec ω i ^ 2 ∂P - ∫ ω, g_Xp ω i ^ 2 ∂P| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (C₂ / Real.sqrt (K n)) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦ by
              dsimp only [p_vec, g_Xp]; simp_rw [qIterStep_apply]
              exact h2 hn hu hq hI i) (by positivity)
      _ = C₂ / Real.sqrt (K n) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc, inv_mul_cancel₀ hn'.ne', one_mul]
  have hc_norm : normN c_vec ≤ 1 :=
    (normN_le_sup_norm hn c_vec).trans ((norm_qIterStep_le ht0 (S n) _).trans hcontr_lt1.le)
  have hp_Ep_var : ∫ ω, normN (p_vec ω - Ep) ^ 2 ∂P =
      (∫ ω, normN (p_vec ω) ^ 2 ∂P) - normN Ep ^ 2 := by
    simp_rw [normN_sq hn, div_eq_inv_mul, Pi.sub_apply]
    rw [integral_const_mul, integral_const_mul]
    have hp_lin : ∀ i : Fin n,
        Integrable (fun ω ↦ p_vec ω i ^ 2 - 2 * Ep i * p_vec ω i) P := fun i ↦
      (hp_sq_int_i i).sub ((hp_int_i i).const_mul _)
    have h_i : ∀ i : Fin n, ∫ ω, (p_vec ω i - Ep i) ^ 2 ∂P =
        (∫ ω, p_vec ω i ^ 2 ∂P) - Ep i ^ 2 := fun i ↦ by
      have hsub : (fun ω ↦ (p_vec ω i - Ep i) ^ 2) =
          fun ω ↦ p_vec ω i ^ 2 - 2 * Ep i * p_vec ω i + Ep i ^ 2 := by ext ω; ring
      rw [hsub, integral_add (hp_lin i) (integrable_const _),
        integral_sub (hp_sq_int_i i) ((hp_int_i i).const_mul _),
        integral_const_mul, integral_const, probReal_univ, one_smul]
      change (∫ ω, p_vec ω i ^ 2 ∂P) - 2 * Ep i * Ep i + Ep i ^ 2 = _
      ring
    rw [integral_finsetSum Finset.univ fun i _ ↦ ?_,
      integral_finsetSum Finset.univ fun i _ ↦ hp_sq_int_i i]
    · simp_rw [h_i, Finset.sum_sub_distrib]; ring
    · have hsub : (fun ω ↦ (p_vec ω i - Ep i) ^ 2) =
          fun ω ↦ p_vec ω i ^ 2 - 2 * Ep i * p_vec ω i + Ep i ^ 2 := by ext ω; ring
      rw [hsub]
      exact (hp_lin i).fun_add (integrable_const _)
  have hg_c_exp : ∫ ω, normN (g_Xp ω - c_vec) ^ 2 ∂P =
      (∫ ω, normN (g_Xp ω) ^ 2 ∂P) + normN c_vec ^ 2 - 2 * ((n : ℝ)⁻¹ * dotProduct Eg c_vec) := by
    simp_rw [normN_sq hn, div_eq_inv_mul, Pi.sub_apply]
    rw [integral_const_mul, integral_const_mul]
    have hg_lin : ∀ i : Fin n,
        Integrable (fun ω ↦ g_Xp ω i ^ 2 - 2 * c_vec i * g_Xp ω i) P := fun i ↦
      (hg_sq_int_i i).sub ((hg_int_i i).const_mul _)
    have h_i : ∀ i : Fin n, ∫ ω, (g_Xp ω i - c_vec i) ^ 2 ∂P =
        (∫ ω, g_Xp ω i ^ 2 ∂P) + c_vec i ^ 2 - 2 * (Eg i * c_vec i) := fun i ↦ by
      have hsub : (fun ω ↦ (g_Xp ω i - c_vec i) ^ 2) =
          fun ω ↦ g_Xp ω i ^ 2 - 2 * c_vec i * g_Xp ω i + c_vec i ^ 2 := by ext ω; ring
      rw [hsub, integral_add (hg_lin i) (integrable_const _),
        integral_sub (hg_sq_int_i i) ((hg_int_i i).const_mul _),
        integral_const_mul, integral_const, probReal_univ, one_smul]
      change (∫ ω, g_Xp ω i ^ 2 ∂P) - 2 * c_vec i * Eg i + c_vec i ^ 2 = _
      ring
    rw [integral_finsetSum Finset.univ fun i _ ↦ ?_,
      integral_finsetSum Finset.univ fun i _ ↦ hg_sq_int_i i]
    · simp_rw [h_i, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [dotProduct]; ring
    · have hsub : (fun ω ↦ (g_Xp ω i - c_vec i) ^ 2) =
          fun ω ↦ g_Xp ω i ^ 2 - 2 * c_vec i * g_Xp ω i + c_vec i ^ 2 := by ext ω; ring
      rw [hsub]
      exact (hg_lin i).fun_add (integrable_const _)
  have hEp_c_id : normN (Ep - c_vec) ^ 2 =
      normN Ep ^ 2 + normN c_vec ^ 2 - 2 * ((n : ℝ)⁻¹ * dotProduct Ep c_vec) := by
    simp_rw [normN_sq hn, div_eq_inv_mul, Pi.sub_apply, sub_sq, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    have hdot : ∑ i : Fin n, 2 * Ep i * c_vec i = 2 * dotProduct Ep c_vec := by
      simp only [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hdot]; ring
  have hdot_diff : |(n : ℝ)⁻¹ * dotProduct (Ep - Eg) c_vec| ≤ C₁ / Real.sqrt (K n) :=
    (abs_inv_mul_dotProduct_le_normN hn (Ep - Eg) c_vec).trans
      ((mul_le_mul hEp_sub_Eg hc_norm (normN_nonneg _) (by positivity)).trans_eq (mul_one _))
  have hdot_sub : dotProduct Ep c_vec - dotProduct Eg c_vec = dotProduct (Ep - Eg) c_vec := by
    simp only [dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  have hlip_pt : ∀ ω, normN (g_Xp ω - c_vec) ^ 2 ≤ α ^ 2 * normN (p_vec ω - Ep) ^ 2 := fun ω ↦ by
    have h1 := normN_qIterStep_sub_le ht0 h hS_vp.isSymm hS_vp.nonneg
      (fun j ↦ u * p_vec ω j + (1 - u) * q j) (fun j ↦ u * Ep j + (1 - u) * q j)
    have hsub_in : (fun j ↦ u * p_vec ω j + (1 - u) * q j) -
        (fun j ↦ u * Ep j + (1 - u) * q j) = u • (p_vec ω - Ep) := by
      ext j; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hsmul : normN (u • (p_vec ω - Ep)) = u * normN (p_vec ω - Ep) := by
      refine (sq_eq_sq₀ (normN_nonneg _) (mul_nonneg hu.1 (normN_nonneg _))).mp ?_
      rw [mul_pow, normN_sq hn, normN_sq hn]
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]; ring
    rw [hsub_in, hsmul] at h1
    have h2 : normN (g_Xp ω - c_vec) ≤ α * normN (p_vec ω - Ep) :=
      h1.trans ((mul_le_mul hcontr (mul_le_of_le_one_left (normN_nonneg _) hu.2)
        (mul_nonneg hu.1 (normN_nonneg _)) hα_nn))
    calc normN (g_Xp ω - c_vec) ^ 2 ≤ (α * normN (p_vec ω - Ep)) ^ 2 :=
          pow_le_pow_left₀ (normN_nonneg _) h2 2
      _ = α ^ 2 * normN (p_vec ω - Ep) ^ 2 := by ring
  have hgc_le : ∫ ω, normN (g_Xp ω - c_vec) ^ 2 ∂P ≤
      α ^ 2 * ∫ ω, normN (p_vec ω - Ep) ^ 2 ∂P := by
    calc ∫ ω, normN (g_Xp ω - c_vec) ^ 2 ∂P
        ≤ ∫ ω, α ^ 2 * normN (p_vec ω - Ep) ^ 2 ∂P :=
          integral_mono hg_c_norm_sq_int (hp_Ep_norm_sq_int.const_mul _) hlip_pt
      _ = α ^ 2 * ∫ ω, normN (p_vec ω - Ep) ^ 2 ∂P := integral_const_mul _ _
  have hp_Ep_ineq : ∫ ω, normN (p_vec ω - Ep) ^ 2 ∂P ≤
      α ^ 2 * ∫ ω, normN (p_vec ω - Ep) ^ 2 ∂P + (C₂ + 2 * C₁) / Real.sqrt (K n) := by
    calc ∫ ω, normN (p_vec ω - Ep) ^ 2 ∂P
        ≤ (∫ ω, normN (p_vec ω) ^ 2 ∂P) - normN Ep ^ 2 + normN (Ep - c_vec) ^ 2 := by
          rw [hp_Ep_var]; exact le_add_of_nonneg_right (sq_nonneg _)
      _ = (∫ ω, normN (p_vec ω) ^ 2 ∂P) + normN c_vec ^ 2 -
            2 * ((n : ℝ)⁻¹ * dotProduct Ep c_vec) := by
          rw [hEp_c_id]; ring
      _ ≤ (∫ ω, normN (g_Xp ω) ^ 2 ∂P) + normN c_vec ^ 2 -
            2 * ((n : ℝ)⁻¹ * dotProduct Eg c_vec) + (C₂ + 2 * C₁) / Real.sqrt (K n) := by
          have hb1 : ∫ ω, normN (p_vec ω) ^ 2 ∂P - ∫ ω, normN (g_Xp ω) ^ 2 ∂P ≤
              C₂ / Real.sqrt (K n) := (le_abs_self _).trans hnorm_sq_diff
          have hb2 : -((n : ℝ)⁻¹ * dotProduct Ep c_vec - (n : ℝ)⁻¹ * dotProduct Eg c_vec) ≤
              C₁ / Real.sqrt (K n) := by
            rw [← mul_sub, hdot_sub]; exact (neg_le_abs _).trans hdot_diff
          have hsplit : (C₂ + 2 * C₁) / Real.sqrt (K n) =
              C₂ / Real.sqrt (K n) + 2 * (C₁ / Real.sqrt (K n)) := by ring
          linarith
      _ = ∫ ω, normN (g_Xp ω - c_vec) ^ 2 ∂P + (C₂ + 2 * C₁) / Real.sqrt (K n) := by
          rw [hg_c_exp]
      _ ≤ α ^ 2 * ∫ ω, normN (p_vec ω - Ep) ^ 2 ∂P + (C₂ + 2 * C₁) / Real.sqrt (K n) :=
          add_le_add hgc_le le_rfl
  have hp_Ep_bound : ∫ ω, normN (p_vec ω - Ep) ^ 2 ∂P ≤ C₃ / Real.sqrt (K n) := by
    have hmul : (1 - α ^ 2) * ∫ ω, normN (p_vec ω - Ep) ^ 2 ∂P ≤
        (C₂ + 2 * C₁) / Real.sqrt (K n) := by
      linarith
    rw [← le_div_iff₀' h1_sub_α2_pos] at hmul
    calc ∫ ω, normN (p_vec ω - Ep) ^ 2 ∂P
        ≤ ((C₂ + 2 * C₁) / Real.sqrt (K n)) / (1 - α ^ 2) := hmul
      _ = C₃ / Real.sqrt (K n) := by dsimp only [C₃]; ring
  have hEg_c_sq : normN (Eg - c_vec) ^ 2 ≤ C₃ / Real.sqrt (K n) := by
    have hjensen : normN (Eg - c_vec) ^ 2 ≤ ∫ ω, normN (g_Xp ω - c_vec) ^ 2 ∂P := by
      rw [normN_sq hn]
      have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hg_lin : ∀ i : Fin n,
          Integrable (fun ω ↦ g_Xp ω i ^ 2 - 2 * c_vec i * g_Xp ω i) P := fun i ↦
        (hg_sq_int_i i).sub ((hg_int_i i).const_mul _)
      have hrhs : ∫ ω, normN (g_Xp ω - c_vec) ^ 2 ∂P =
          (∑ i : Fin n, ∫ ω, (g_Xp ω i - c_vec i) ^ 2 ∂P) / (n : ℝ) := by
        simp_rw [normN_sq hn, div_eq_inv_mul, Pi.sub_apply]
        rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ ?_]
        have hsub : (fun ω ↦ (g_Xp ω i - c_vec i) ^ 2) =
            fun ω ↦ g_Xp ω i ^ 2 - 2 * c_vec i * g_Xp ω i + c_vec i ^ 2 := by ext ω; ring
        rw [hsub]
        exact (hg_lin i).fun_add (integrable_const _)
      rw [hrhs, div_le_div_iff_of_pos_right hn']
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi_eq : (Eg - c_vec) i = ∫ ω, (g_Xp ω i - c_vec i) ∂P := by
        simp only [Pi.sub_apply, Eg]
        rw [integral_sub (hg_int_i i) (integrable_const _), integral_const, probReal_univ,
          one_smul]
      have hsub_sq : (fun ω ↦ (g_Xp ω i - c_vec i) ^ 2) =
          fun ω ↦ g_Xp ω i ^ 2 - 2 * c_vec i * g_Xp ω i + c_vec i ^ 2 := by ext ω; ring
      have hint_sq : Integrable (fun ω ↦ |g_Xp ω i - c_vec i| ^ 2) P := by
        simp_rw [sq_abs, hsub_sq]
        exact (hg_lin i).fun_add (integrable_const _)
      calc ((Eg - c_vec) i) ^ 2
          = |∫ ω, (g_Xp ω i - c_vec i) ∂P| ^ 2 := by rw [hi_eq, sq_abs]
        _ ≤ (∫ ω, |g_Xp ω i - c_vec i| ∂P) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) abs_integral_le_integral_abs 2
        _ ≤ ∫ ω, |g_Xp ω i - c_vec i| ^ 2 ∂P := by
            have hcv := (convexOn_pow 2).map_integral_le
              (continuous_pow 2).continuousOn isClosed_Ici
              (Filter.Eventually.of_forall fun _ ↦ Set.mem_Ici.mpr (abs_nonneg _))
              ((hg_int_i i).sub (integrable_const _)).abs
              (by simpa [Function.comp_def] using hint_sq)
            simpa [Function.comp_def] using hcv
        _ = ∫ ω, (g_Xp ω i - c_vec i) ^ 2 ∂P := by simp_rw [sq_abs]
    calc normN (Eg - c_vec) ^ 2
        ≤ ∫ ω, normN (g_Xp ω - c_vec) ^ 2 ∂P := hjensen
      _ ≤ α ^ 2 * ∫ ω, normN (p_vec ω - Ep) ^ 2 ∂P := hgc_le
      _ ≤ 1 * (C₃ / Real.sqrt (K n)) := mul_le_mul (by nlinarith) hp_Ep_bound
          (integral_nonneg fun _ ↦ sq_nonneg _) zero_le_one
      _ = C₃ / Real.sqrt (K n) := one_mul _
  have hEp_Eg_sq : normN (Ep - Eg) ^ 2 ≤ max (C₁ ^ 2) 4 / Real.sqrt (K n) := by
    have h1_sq : normN (Ep - Eg) ^ 2 ≤ C₁ ^ 2 / K n := by
      calc normN (Ep - Eg) ^ 2 ≤ (C₁ / Real.sqrt (K n)) ^ 2 :=
            pow_le_pow_left₀ (normN_nonneg _) hEp_sub_Eg 2
        _ = C₁ ^ 2 / K n := by rw [div_pow, Real.sq_sqrt hK_pos.le]
    have h2_sq : normN (Ep - Eg) ^ 2 ≤ 4 := by
      have hEp_le1 : normN Ep ≤ 1 := (normN_le_sup_norm hn Ep).trans (by
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro i
        rw [Real.norm_eq_abs]
        calc |∫ ω, p_vec ω i ∂P| ≤ ∫ ω, |p_vec ω i| ∂P := abs_integral_le_integral_abs
          _ ≤ ∫ _ω, (t * rowSumNorm (S n)) ∂P := integral_mono (hp_int_i i).abs
              (integrable_const _) fun ω ↦ by
                dsimp only [p_vec]; rw [hp_eq]
                exact abs_cavityP_le ht0 hS_vp.nonneg ∅ i (W ω) h (η ω)
          _ ≤ 1 := by simp [hcontr_lt1.le])
      have hEg_le1 : normN Eg ≤ 1 := (normN_le_sup_norm hn Eg).trans (by
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro i
        rw [Real.norm_eq_abs]
        calc |∫ ω, g_Xp ω i ∂P| ≤ ∫ ω, |g_Xp ω i| ∂P := abs_integral_le_integral_abs
          _ ≤ ∫ _ω, (t * rowSumNorm (S n)) ∂P := integral_mono (hg_int_i i).abs
              (integrable_const _) fun ω ↦ by
                dsimp only [g_Xp]
                exact (by
                  simpa [Real.norm_eq_abs] using
                    norm_le_pi_norm (qIterStep t h (S n) _) i :
                  |qIterStep t h (S n) (fun j ↦ u * p_vec ω j + (1 - u) * q j) i| ≤
                    ‖qIterStep t h (S n) (fun j ↦ u * p_vec ω j + (1 - u) * q j)‖).trans
                  (norm_qIterStep_le ht0 (S n) _)
          _ ≤ 1 := by simp [hcontr_lt1.le])
      have hsub2 : normN (Ep - Eg) ≤ 2 := (normN_sub_le Ep Eg).trans (by linarith)
      exact (pow_le_pow_left₀ (normN_nonneg _) hsub2 2).trans (by norm_num)
    exact le_div_sqrt_of_le_div_and_le hK_pos (sq_nonneg _) (by positivity) h1_sq h2_sq
  have hEp_q_sq : normN (Ep - q) ^ 2 ≤ C₄ / Real.sqrt (K n) := by
    have hc_q : normN (c_vec - q) ≤ α * normN (Ep - q) := by
      have h1 := normN_qIterStep_sub_le ht0 h hS_vp.isSymm hS_vp.nonneg
        (fun j ↦ u * Ep j + (1 - u) * q j) q
      have hsub : (fun j ↦ u * Ep j + (1 - u) * q j) - q = u • (Ep - q) := by
        ext j; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hsmul : normN (u • (Ep - q)) = u * normN (Ep - q) := by
        refine (sq_eq_sq₀ (normN_nonneg _) (mul_nonneg hu.1 (normN_nonneg _))).mp ?_
        rw [mul_pow, normN_sq hn, normN_sq hn]
        simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]; ring
      rw [← hq_sol.eq_step, hsub, hsmul] at h1
      exact h1.trans (mul_le_mul hcontr (mul_le_of_le_one_left (normN_nonneg _) hu.2)
        (mul_nonneg hu.1 (normN_nonneg _)) hα_nn)
    have htri : (1 - α) * normN (Ep - q) ≤ normN (Ep - Eg) + normN (Eg - c_vec) := by
      have h1 : normN (Ep - q) ≤ normN (Ep - Eg) + normN (Eg - c_vec) + normN (c_vec - q) := by
        calc normN (Ep - q) = normN ((Ep - c_vec) + (c_vec - q)) := by
              congr 1; ext i; simp
          _ ≤ normN (Ep - c_vec) + normN (c_vec - q) := normN_add_le _ _
          _ = normN ((Ep - Eg) + (Eg - c_vec)) + normN (c_vec - q) := by
              congr 2; ext i; simp
          _ ≤ (normN (Ep - Eg) + normN (Eg - c_vec)) + normN (c_vec - q) :=
              add_le_add (normN_add_le (Ep - Eg) (Eg - c_vec)) le_rfl
      linarith
    have hsq_step : (1 - α) ^ 2 * normN (Ep - q) ^ 2 ≤
        2 * normN (Ep - Eg) ^ 2 + 2 * normN (Eg - c_vec) ^ 2 := by
      calc (1 - α) ^ 2 * normN (Ep - q) ^ 2
          = ((1 - α) * normN (Ep - q)) ^ 2 := by ring
        _ ≤ (normN (Ep - Eg) + normN (Eg - c_vec)) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg h1_sub_α_pos.le (normN_nonneg _)) htri 2
        _ ≤ 2 * normN (Ep - Eg) ^ 2 + 2 * normN (Eg - c_vec) ^ 2 := by
            nlinarith [sq_nonneg (normN (Ep - Eg) - normN (Eg - c_vec))]
    have hdiv : normN (Ep - q) ^ 2 ≤
        (1 - α)⁻¹ ^ 2 * (2 * normN (Ep - Eg) ^ 2 + 2 * normN (Eg - c_vec) ^ 2) := by
      have h1 : (1 - α)⁻¹ ^ 2 * ((1 - α) ^ 2 * normN (Ep - q) ^ 2) = normN (Ep - q) ^ 2 := by
        field_simp [h1_sub_α_pos.ne']
      rw [← h1]
      exact mul_le_mul_of_nonneg_left hsq_step (sq_nonneg _)
    calc normN (Ep - q) ^ 2
        ≤ (1 - α)⁻¹ ^ 2 * (2 * (max (C₁ ^ 2) 4 / Real.sqrt (K n)) +
            2 * (C₃ / Real.sqrt (K n))) :=
          hdiv.trans (mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left hEp_Eg_sq zero_le_two)
            (mul_le_mul_of_nonneg_left hEg_c_sq zero_le_two)) (sq_nonneg _))
      _ = C₄ / Real.sqrt (K n) := by dsimp only [C₄]; ring
  have hp_q_int : Integrable (fun ω ↦ normN (p_vec ω - q) ^ 2) P := by
    simp_rw [normN_sq hn, Pi.sub_apply]
    refine (integrable_finsetSum Finset.univ fun i _ ↦ ?_).div_const _
    have hsub : (fun ω ↦ (p_vec ω i - q i) ^ 2) =
        fun ω ↦ p_vec ω i ^ 2 - 2 * q i * p_vec ω i + q i ^ 2 := by ext ω; ring
    rw [hsub]
    exact ((hp_sq_int_i i).sub ((hp_int_i i).const_mul _)).add (integrable_const _)
  calc ∫ ω, normN (p_vec ω - q) ^ 2 ∂P
      ≤ ∫ ω, (2 * normN (p_vec ω - Ep) ^ 2 + 2 * normN (Ep - q) ^ 2) ∂P :=
        integral_mono hp_q_int ((hp_Ep_norm_sq_int.const_mul 2).fun_add (integrable_const _))
          fun ω ↦ normN_sub_sq_le_two_add hn (p_vec ω) Ep q
    _ = 2 * ∫ ω, normN (p_vec ω - Ep) ^ 2 ∂P + 2 * normN (Ep - q) ^ 2 := by
        rw [integral_add (hp_Ep_norm_sq_int.const_mul 2) (integrable_const _),
          integral_const_mul, integral_const, probReal_univ, one_smul]
    _ ≤ 2 * (C₃ / Real.sqrt (K n)) + 2 * (C₄ / Real.sqrt (K n)) :=
        add_le_add (mul_le_mul_of_nonneg_left hp_Ep_bound zero_le_two)
          (mul_le_mul_of_nonneg_left hEp_q_sq zero_le_two)
    _ = (2 * C₃ + 2 * C₄) / Real.sqrt (K n) := by ring

/-- **Lemma 8** (`arxiv.tex`, lines 718--724):
Under Assumptions 1 and 2 (including $t = 0$), there exists $C > 0$
depending only on $\boldsymbol{C}_s$, $\boldsymbol{C}_{\mathrm{row}}$, $t$, and $h$ such that
for all $n > 0$, $u \in [0, 1]$, and $(W, \eta)$ satisfying
`IsInterpolatedSKField t (S n) (overlapSol t h (S n)) P W η`,
$\mathbb{E}\langle \| R_{12} - q^{(n)} \|_n^2 \rangle_u \le C / \sqrt{K_n}$. -/
theorem lemma_R12 {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ}
    {Cs t : ℝ} (hK : SatisfiesAssK S K Cs) (ht : SatisfiesAssHTNonneg t S) (h : ℝ) :
    ∃ C > 0, ∀ {n : ℕ} (_hn : 0 < n) {u : ℝ} (_hu : u ∈ Set.Icc (0 : ℝ) 1)
      {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {W : Ω → Matrix (Fin n) (Fin n) ℝ} {η : Ω → Fin n → ℝ}
      (_hI : IsInterpolatedSKField t (S n) (overlapSol t h (S n)) P W η),
      ∫ ω, ∫ σ₁, ∫ σ₂,
          normN (replicaOverlap t (S n) σ₁ σ₂ - overlapSol t h (S n)) ^ 2
          ∂(interpGibbsMeasure u (W ω) h (η ω))
          ∂(interpGibbsMeasure u (W ω) h (η ω)) ∂P ≤
        C / Real.sqrt (K n) := by
  classical
  obtain ⟨C₁, hC₁_pos, h1⟩ := r12_step1_var_bound hK ht h
  obtain ⟨C₂, hC₂_pos, h2⟩ := r12_step3_p_sub_q_bound hK ht h
  have ht0 : 0 ≤ t := ht.nonneg
  refine ⟨2 * C₁ + 2 * C₂, by positivity,
    fun {n} hn {u} hu {Ω} _ {P} {W} {η} hI ↦ ?_⟩
  have hprob : IsProbabilityMeasure P := hI.isSKMatrix.isProbabilityMeasure
  have hS_vp := hK.isVarianceProfile hn
  have hcontr : t * rowSumNorm (S n) < 1 := mul_rowSumNorm_lt_one hK ht hn
  let q := overlapSol t h (S n)
  have hq : ∀ r : Fin n, 0 ≤ q r :=
    (isOverlapSolution_overlapSol (h := h) ht0 hcontr hS_vp.nonneg).nonneg
  let p_vec (W₀ : Matrix (Fin n) (Fin n) ℝ) (η₀ : Fin n → ℝ) (i : Fin n) : ℝ :=
    t * ∑ j : Fin n, S n i j * interpMag u W₀ h η₀ j ^ 2
  have hp_eq : ∀ W₀ η₀ i, p_vec W₀ η₀ i = cavityP u t (S n) ∅ i W₀ h η₀ :=
    fun W₀ η₀ i ↦ by simp only [p_vec, cavityP_def, interpMag_eq_cavityMag_empty]
  let F_lhs (W₀ : Matrix (Fin n) (Fin n) ℝ) (η₀ : Fin n → ℝ) : ℝ :=
    ∫ σ₁, ∫ σ₂, normN (replicaOverlap t (S n) σ₁ σ₂ - q) ^ 2
      ∂(interpGibbsMeasure u W₀ h η₀) ∂(interpGibbsMeasure u W₀ h η₀)
  let F_1 (W₀ : Matrix (Fin n) (Fin n) ℝ) (η₀ : Fin n → ℝ) : ℝ :=
    ∫ σ₁, ∫ σ₂, normN (replicaOverlap t (S n) σ₁ σ₂ - p_vec W₀ η₀) ^ 2
      ∂(interpGibbsMeasure u W₀ h η₀) ∂(interpGibbsMeasure u W₀ h η₀)
  let F_2 (W₀ : Matrix (Fin n) (Fin n) ℝ) (η₀ : Fin n → ℝ) : ℝ :=
    normN (p_vec W₀ η₀ - q) ^ 2
  have hsingle_cont : ∀ σ : Fin n → Bool,
      Continuous fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦
        (interpGibbsMeasure u p.1 h p.2).real {σ} :=
    continuous_interpGibbs_singleton u h
  have hp_cont : ∀ i : Fin n, Continuous fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦
      p_vec p.1 p.2 i := fun i ↦
    continuous_const.mul (continuous_sum_finset _ fun j _ ↦
      continuous_const.mul ((continuous_interpMag_pair u h j).pow 2))
  have hF_lhs_int : Integrable (fun ω ↦ F_lhs (W ω) (η ω)) P := by
    have hcont : Continuous fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦ F_lhs p.1 p.2 := by
      have heq : (fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦ F_lhs p.1 p.2) =
          fun p ↦ ∑ σ₁ : Fin n → Bool, ∑ σ₂ : Fin n → Bool,
            normN (replicaOverlap t (S n) σ₁ σ₂ - q) ^ 2 *
              ((interpGibbsMeasure u p.1 h p.2).real {σ₁} *
                (interpGibbsMeasure u p.1 h p.2).real {σ₂}) := by
        ext p; dsimp only [F_lhs]
        rw [integral_fintype Integrable.of_finite]
        refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
        rw [smul_eq_mul, integral_fintype Integrable.of_finite, Finset.mul_sum]
        exact Finset.sum_congr rfl fun σ₂ _ ↦ by rw [smul_eq_mul]; ring
      rw [heq]
      exact continuous_sum_finset _ fun σ₁ _ ↦ continuous_sum_finset _ fun σ₂ _ ↦
        continuous_const.mul ((hsingle_cont σ₁).mul (hsingle_cont σ₂))
    exact integrable_interp_cont_bound hI hcont
      (B := (t * rowSumNorm (S n) + ‖q‖) ^ 2 + 1) fun W₀ η₀ ↦ by
      have hpt : ∀ σ₁ σ₂, normN (replicaOverlap t (S n) σ₁ σ₂ - q) ^ 2 ≤
          (t * rowSumNorm (S n) + ‖q‖) ^ 2 + 1 := fun σ₁ σ₂ ↦ by
        have hsub : normN (replicaOverlap t (S n) σ₁ σ₂ - q) ≤
            t * rowSumNorm (S n) + ‖q‖ := by
          have h1 := normN_sub_le (replicaOverlap t (S n) σ₁ σ₂) q
          have h2 : normN (replicaOverlap t (S n) σ₁ σ₂) ≤ t * rowSumNorm (S n) := by
            refine (normN_le_sup_norm hn _).trans ?_
            rw [pi_norm_le_iff_of_nonneg (mul_nonneg ht0 (rowSumNorm_nonneg _))]
            intro i
            rw [Real.norm_eq_abs, replicaOverlap_apply, abs_mul, abs_of_nonneg ht0]
            refine mul_le_mul_of_nonneg_left ?_ ht0
            calc |∑ j, S n i j * (isingSpin (σ₁ j) * isingSpin (σ₂ j))|
                ≤ ∑ j, |S n i j * (isingSpin (σ₁ j) * isingSpin (σ₂ j))| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ = ∑ j, S n i j := Finset.sum_congr rfl fun j _ ↦ by
                  rw [abs_mul, abs_mul, abs_isingSpin, abs_isingSpin, mul_one, mul_one,
                    abs_of_nonneg (hS_vp.nonneg i j)]
              _ ≤ rowSumNorm (S n) := sum_row_le_rowSumNorm_of_nonneg hS_vp.nonneg i
          linarith [normN_le_sup_norm hn q]
        have hsq := pow_le_pow_left₀ (normN_nonneg _) hsub 2
        linarith
      dsimp only [F_lhs]
      rw [abs_of_nonneg (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)]
      calc ∫ σ₁, ∫ σ₂, normN (replicaOverlap t (S n) σ₁ σ₂ - q) ^ 2
              ∂(interpGibbsMeasure u W₀ h η₀) ∂(interpGibbsMeasure u W₀ h η₀)
          ≤ ∫ _σ₁, ((t * rowSumNorm (S n) + ‖q‖) ^ 2 + 1)
              ∂(interpGibbsMeasure u W₀ h η₀) :=
            integral_mono Integrable.of_finite (integrable_const _) fun σ₁ ↦
              (integral_mono Integrable.of_finite (integrable_const _)
                (hpt σ₁)).trans_eq (by simp)
        _ = (t * rowSumNorm (S n) + ‖q‖) ^ 2 + 1 := by simp
  have hF1_int : Integrable (fun ω ↦ F_1 (W ω) (η ω)) P := by
    have hcont : Continuous fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦ F_1 p.1 p.2 := by
      have heq : (fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦ F_1 p.1 p.2) =
          fun p ↦ ∑ σ₁ : Fin n → Bool, ∑ σ₂ : Fin n → Bool,
            normN (replicaOverlap t (S n) σ₁ σ₂ - p_vec p.1 p.2) ^ 2 *
              ((interpGibbsMeasure u p.1 h p.2).real {σ₁} *
                (interpGibbsMeasure u p.1 h p.2).real {σ₂}) := by
        ext p; dsimp only [F_1]
        rw [integral_fintype Integrable.of_finite]
        refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
        rw [smul_eq_mul, integral_fintype Integrable.of_finite, Finset.mul_sum]
        exact Finset.sum_congr rfl fun σ₂ _ ↦ by rw [smul_eq_mul]; ring
      rw [heq]
      refine continuous_sum_finset _ fun σ₁ _ ↦ continuous_sum_finset _ fun σ₂ _ ↦ ?_
      have hnc : Continuous fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦
          normN (replicaOverlap t (S n) σ₁ σ₂ - p_vec p.1 p.2) ^ 2 := by
        simp_rw [normN_sq hn]
        exact (continuous_sum_finset _ fun i _ ↦
          (continuous_const.sub (hp_cont i)).pow 2).div_const _
      exact hnc.mul ((hsingle_cont σ₁).mul (hsingle_cont σ₂))
    exact integrable_interp_cont_bound hI hcont (B := 4) fun W₀ η₀ ↦ by
      have hpt : ∀ σ₁ σ₂, normN (replicaOverlap t (S n) σ₁ σ₂ - p_vec W₀ η₀) ^ 2 ≤ 4 :=
        fun σ₁ σ₂ ↦ by
          have hsub : normN (replicaOverlap t (S n) σ₁ σ₂ - p_vec W₀ η₀) ≤ 2 := by
            have h1 := normN_sub_le (replicaOverlap t (S n) σ₁ σ₂) (p_vec W₀ η₀)
            have h2 : normN (replicaOverlap t (S n) σ₁ σ₂) ≤ 1 := by
              refine (normN_le_sup_norm hn _).trans ?_
              rw [pi_norm_le_iff_of_nonneg zero_le_one]
              intro i; rw [Real.norm_eq_abs]
              calc |replicaOverlap t (S n) σ₁ σ₂ i|
                  ≤ t * rowSumNorm (S n) := by
                    rw [replicaOverlap_apply, abs_mul, abs_of_nonneg ht0]
                    refine mul_le_mul_of_nonneg_left ?_ ht0
                    calc |∑ j, S n i j * (isingSpin (σ₁ j) * isingSpin (σ₂ j))|
                        ≤ ∑ j, |S n i j * (isingSpin (σ₁ j) * isingSpin (σ₂ j))| :=
                          Finset.abs_sum_le_sum_abs _ _
                      _ = ∑ j, S n i j := Finset.sum_congr rfl fun j _ ↦ by
                          rw [abs_mul, abs_mul, abs_isingSpin, abs_isingSpin, mul_one, mul_one,
                            abs_of_nonneg (hS_vp.nonneg i j)]
                      _ ≤ rowSumNorm (S n) := sum_row_le_rowSumNorm_of_nonneg hS_vp.nonneg i
                _ ≤ 1 := hcontr.le
            have h3 : normN (p_vec W₀ η₀) ≤ 1 := by
              refine (normN_le_sup_norm hn _).trans ?_
              rw [pi_norm_le_iff_of_nonneg zero_le_one]
              intro i; rw [Real.norm_eq_abs, hp_eq]
              exact (abs_cavityP_le ht0 hS_vp.nonneg ∅ i W₀ h η₀).trans hcontr.le
            linarith
          exact (pow_le_pow_left₀ (normN_nonneg _) hsub 2).trans (by norm_num)
      dsimp only [F_1]
      rw [abs_of_nonneg (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)]
      calc ∫ σ₁, ∫ σ₂, normN (replicaOverlap t (S n) σ₁ σ₂ - p_vec W₀ η₀) ^ 2
              ∂(interpGibbsMeasure u W₀ h η₀) ∂(interpGibbsMeasure u W₀ h η₀)
          ≤ ∫ _σ₁, (4 : ℝ) ∂(interpGibbsMeasure u W₀ h η₀) :=
            integral_mono Integrable.of_finite (integrable_const 4) fun σ₁ ↦
              (integral_mono Integrable.of_finite (integrable_const 4)
                (hpt σ₁)).trans_eq (by simp)
        _ = 4 := by simp
  have hF2_int : Integrable (fun ω ↦ F_2 (W ω) (η ω)) P := by
    have hcont : Continuous fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) ↦ F_2 p.1 p.2 := by
      dsimp only [F_2]; simp_rw [normN_sq hn]
      exact (continuous_sum_finset _ fun i _ ↦
        ((hp_cont i).sub continuous_const).pow 2).div_const _
    exact integrable_interp_cont_bound hI hcont (B := (1 + ‖q‖) ^ 2) fun W₀ η₀ ↦ by
      dsimp only [F_2]
      rw [abs_of_nonneg (sq_nonneg _)]
      have hsub : normN (p_vec W₀ η₀ - q) ≤ 1 + ‖q‖ := by
        have h1 := normN_sub_le (p_vec W₀ η₀) q
        have h3 : normN (p_vec W₀ η₀) ≤ 1 := (normN_le_sup_norm hn _).trans (by
          rw [pi_norm_le_iff_of_nonneg zero_le_one]
          intro i; rw [Real.norm_eq_abs, hp_eq]
          exact (abs_cavityP_le ht0 hS_vp.nonneg ∅ i W₀ h η₀).trans hcontr.le)
        linarith [normN_le_sup_norm hn q]
      exact pow_le_pow_left₀ (normN_nonneg _) hsub 2
  have hpt_le : ∀ ω, F_lhs (W ω) (η ω) ≤ 2 * F_1 (W ω) (η ω) + 2 * F_2 (W ω) (η ω) := fun ω ↦ by
    dsimp only [F_lhs, F_1, F_2]
    let μ := interpGibbsMeasure u (W ω) h (η ω)
    calc ∫ σ₁, ∫ σ₂, normN (replicaOverlap t (S n) σ₁ σ₂ - q) ^ 2 ∂μ ∂μ
        ≤ ∫ σ₁, ∫ σ₂, (2 * normN (replicaOverlap t (S n) σ₁ σ₂ - p_vec (W ω) (η ω)) ^ 2 +
            2 * normN (p_vec (W ω) (η ω) - q) ^ 2) ∂μ ∂μ :=
          integral_mono Integrable.of_finite Integrable.of_finite fun σ₁ ↦
            integral_mono Integrable.of_finite Integrable.of_finite fun σ₂ ↦
              normN_sub_sq_le_two_add hn (replicaOverlap t (S n) σ₁ σ₂) (p_vec (W ω) (η ω)) q
      _ = 2 * ∫ σ₁, ∫ σ₂, normN (replicaOverlap t (S n) σ₁ σ₂ - p_vec (W ω) (η ω)) ^ 2 ∂μ ∂μ +
            2 * normN (p_vec (W ω) (η ω) - q) ^ 2 := by
          have hin : ∀ σ₁, (∫ σ₂, (2 * normN (replicaOverlap t (S n) σ₁ σ₂ -
                p_vec (W ω) (η ω)) ^ 2 + 2 * normN (p_vec (W ω) (η ω) - q) ^ 2) ∂μ) =
              2 * ∫ σ₂, normN (replicaOverlap t (S n) σ₁ σ₂ - p_vec (W ω) (η ω)) ^ 2 ∂μ +
                2 * normN (p_vec (W ω) (η ω) - q) ^ 2 := fun σ₁ ↦ by
            rw [integral_add Integrable.of_finite (integrable_const _),
              integral_const_mul, integral_const, probReal_univ, one_smul]
          simp_rw [hin]
          rw [integral_add Integrable.of_finite (integrable_const _),
            integral_const_mul, integral_const, probReal_univ, one_smul]
  calc ∫ ω, F_lhs (W ω) (η ω) ∂P
      ≤ ∫ ω, (2 * F_1 (W ω) (η ω) + 2 * F_2 (W ω) (η ω)) ∂P :=
        integral_mono hF_lhs_int ((hF1_int.const_mul 2).fun_add (hF2_int.const_mul 2)) hpt_le
    _ = 2 * ∫ ω, F_1 (W ω) (η ω) ∂P + 2 * ∫ ω, F_2 (W ω) (η ω) ∂P := by
        rw [integral_add (hF1_int.const_mul 2) (hF2_int.const_mul 2),
          integral_const_mul, integral_const_mul]
    _ ≤ 2 * (C₁ / Real.sqrt (K n)) + 2 * (C₂ / Real.sqrt (K n)) :=
        add_le_add (mul_le_mul_of_nonneg_left (h1 hn hu hq hI) zero_le_two)
          (mul_le_mul_of_nonneg_left (h2 hn hu hI) zero_le_two)
    _ = (2 * C₁ + 2 * C₂) / Real.sqrt (K n) := by ring

end Papers.arxiv_2604_25535
