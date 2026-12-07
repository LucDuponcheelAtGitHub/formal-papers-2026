module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lisen Ding, Xiangyi Peng, Dongling Wang,
   "Temporal Two-Grid Compact Difference Scheme for Benjamin-Bona-Mahony-Burgers Equation",
   arXiv:2601.00193, https://arxiv.org/abs/2601.00193. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00193.Defs
public import Papers.arxiv_2601_00193.GridLemmas
public import Papers.arxiv_2601_00193.TruncationError
public import Papers.arxiv_2601_00193.CoarseConvergence
public import Papers.arxiv_2601_00193.Step2Convergence

/-!
# Step III Fine-Grid Convergence Estimates and Numerical Experiment Metrics

Formalizes the Step III linearized compact difference error system (Eqs. (5.24a)--(5.24c)),
Theorem 5.3 (`step3_h1_convergence` and `step3_full_convergence`), Corollary 5.2
(`step3_l2_max_convergence` unconditionally via `fullErrorEnergy` and
`step3_l2_max_of_sum_eq_zero` under zero spatial mean), and the Section 6 benchmark refinement
error/rate definitions and fixed-point iteration correspondence
(`V2.tex`, `arXiv:2601.00193v1`, Sections 5.3 and 6), all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_00193.step3Error_step_eq`, `step3Error_aux_eq`,
  `fineErrorW_zero_l2_sq_le`: Step III error equations and initial auxiliary error estimate.
- `Papers.arxiv_2601_00193.step3_full_convergence`, `step3_h1_convergence`,
  `step3_l2_max_convergence`, `step3_l2_max_of_sum_eq_zero`: fourth-order-in-space,
  second-order-in-time Step III convergence in `fullErrorEnergy`, discrete $H^1$, $L^2$, and
  maximum norms.
- `Papers.arxiv_2601_00193.doubleSpatialIndex`, `maxTimeRefinementError`,
  `maxSpaceRefinementError`, `IsNCDFixedPointStep`, `isNCDFixedPointStep_self_iff`:
  Section 6 unknown-solution refinement metrics and fixed-point iteration characterization.

## Source correspondence

- `V2.tex` (`arXiv:2601.00193`), Section 5.3 and Section 6
  (`V2.tex:1197-1225`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2601_00193

/-! ### 1. Step III error system and initial auxiliary estimate -/

/-- Exact discrete PDE error equation satisfied by `(fineErrorU,
fineErrorW)` for `1 ≤ k ≤ N_f = β_τ * N_c` (note `V2.tex:936` prints `0 ≤ k ≤ N_f`). -/
theorem step3Error_step_eq {μ lam a L T : ℝ} {M N_c β_τ : ℕ} {φ : ℝ → ℝ}
    {u w : ℝ × ℝ → ℝ} {u_f w_f u_num w_num : ℕ → ZMod M → ℝ}
    (hstep3 : IsStep3Solution μ lam a L T M N_c β_τ φ u_f w_f u_num w_num)
    {k : ℕ} (hk : k ∈ Finset.Icc 1 (fineGridCount N_c β_τ)) (p : ZMod M) :
    let h := spatialStep L M
    let τ_f := fineTimeStep T N_c β_τ
    let e := fineErrorU a L T M N_c β_τ u u_num
    let ρ := fineErrorW a L T M N_c β_τ w w_num
    let U := sampleSpaceTime a L τ_f M u
    let W := sampleSpaceTime a L τ_f M w
    timeDiff τ_f e k p - μ * timeDiff τ_f ρ k p +
      (advectionPsi h (timeAvg U k) (timeAvg U k) p -
        advectionPsi h (timeAvg u_f k) (timeAvg u_num k) p) -
      (h ^ 2 / 2) * (advectionPsi h (timeAvg W k) (timeAvg U k) p -
        advectionPsi h (timeAvg w_f k) (timeAvg u_num k) p) +
      centerDiffX h (timeAvg e k) p - (h ^ 2 / 6) * centerDiffX h (timeAvg ρ k) p -
      lam * timeAvg ρ k p = truncErrorRHom μ lam a L τ_f M u w k p := by
  dsimp only
  have h1 := ((isStep3Solution_iff μ lam a L T M N_c β_τ φ u_f w_f u_num w_num).mp hstep3).1
    k hk p
  have h2 := ncdStepResidual_exact_eq_truncErrorRHom μ lam a L (fineTimeStep T N_c β_τ) M u w k p
  simp only [linearStepResidual_apply, ncdStepResidual_apply, timeDiff_apply, timeAvg_apply,
    centerDiffX_apply, fineErrorU_apply, fineErrorW_apply] at h1 h2 ⊢
  linear_combination h2 - h1

/-- Exact compact Padé auxiliary error equation satisfied by
`(fineErrorU, fineErrorW)` for `0 ≤ k ≤ N_f = β_τ * N_c`. -/
theorem step3Error_aux_eq {μ lam a L T : ℝ} {M N_c β_τ : ℕ} {φ : ℝ → ℝ}
    {u w : ℝ × ℝ → ℝ} {u_f w_f u_num w_num : ℕ → ZMod M → ℝ}
    (hstep3 : IsStep3Solution μ lam a L T M N_c β_τ φ u_f w_f u_num w_num)
    {k : ℕ} (hk : k ∈ Finset.Icc 0 (fineGridCount N_c β_τ)) (p : ZMod M) :
    let h := spatialStep L M
    let τ_f := fineTimeStep T N_c β_τ
    let e := fineErrorU a L T M N_c β_τ u u_num
    let ρ := fineErrorW a L T M N_c β_τ w w_num
    ρ k p = secondDiffX h (e k) p - (h ^ 2 / 12) * secondDiffX h (ρ k) p +
      truncErrorQ a L τ_f M u w k p := by
  dsimp only
  have h1 := ((isStep3Solution_iff μ lam a L T M N_c β_τ φ u_f w_f u_num w_num).mp hstep3).2.1
    k hk p
  have h2 := compactAux_exact_eq_truncErrorQ a L (fineTimeStep T N_c β_τ) M u w k p
  simp only [secondDiffX_apply, forwardDiffX_apply, backwardDiffX_apply,
    fineErrorU_apply, fineErrorW_apply] at h1 h2 ⊢
  linear_combination h2 - h1

/-- Initial Step III auxiliary error $L^2$ estimate: when `e^0 = 0` and
`|Q_f^0 p| ≤ C_tr * h^4`, `‖ρ^0‖^2 ≤ (9 / 4) * ‖Q_f^0‖^2` and
`‖ρ^0‖^2 ≤ (9 / 4) * L * (C_tr * h^4)^2`. -/
theorem fineErrorW_zero_l2_sq_le {μ lam a L T C_tr : ℝ} (hL : 0 < L)
    {M N_c β_τ : ℕ} [NeZero M] {φ : ℝ → ℝ} {u w : ℝ × ℝ → ℝ}
    {u_f w_f u_num w_num : ℕ → ZMod M → ℝ}
    (hinit : ∀ x : ℝ, u (x, 0) = φ x)
    (hstep3 : IsStep3Solution μ lam a L T M N_c β_τ φ u_f w_f u_num w_num)
    (hQ0 : ∀ p : ZMod M,
      |truncErrorQ a L (fineTimeStep T N_c β_τ) M u w 0 p| ≤ C_tr * spatialStep L M ^ 4) :
    let h := spatialStep L M
    let ρ₀ := fineErrorW a L T M N_c β_τ w w_num 0
    gridL2Norm h ρ₀ ^ 2 ≤
        (9 / 4 : ℝ) * gridL2Norm h (truncErrorQ a L (fineTimeStep T N_c β_τ) M u w 0) ^ 2 ∧
      gridL2Norm h ρ₀ ^ 2 ≤ (9 / 4 : ℝ) * L * (C_tr * h ^ 4) ^ 2 := by
  dsimp only
  set τ_f := fineTimeStep T N_c β_τ
  set h := spatialStep L M
  set ρ₀ := fineErrorW a L T M N_c β_τ w w_num 0
  set Q₀ := truncErrorQ a L τ_f M u w 0
  have he0 : fineErrorU a L T M N_c β_τ u u_num 0 = 0 := funext fun p ↦ by
    have hnum0 := ((isStep3Solution_iff μ lam a L T M N_c β_τ φ u_f w_f u_num w_num).mp hstep3).2.2
      p
    simp [fineErrorU_apply, sampleSpaceTime_apply, timeNode_apply, hinit, hnum0]
  have haux0 := step3Error_aux_eq (u := u) (w := w) hstep3
    (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩)
  have hpade : padeLinearEquiv L hL M ρ₀ = Q₀ := by
    ext p; rw [padeLinearEquiv_apply, padeOperator_apply]
    have h0 := haux0 p; dsimp only at h0; rw [he0] at h0
    have hs0 : secondDiffX h 0 p = 0 := by simp [secondDiffX_apply]
    linarith
  have hρ_eq : ρ₀ = (padeLinearEquiv L hL M).symm Q₀ := (LinearEquiv.eq_symm_apply _).mpr hpade
  have hnorm_le : gridL2Norm h ρ₀ ≤ (3 / 2 : ℝ) * gridL2Norm h Q₀ := by
    rw [hρ_eq]; exact gridL2Norm_padeLinearEquiv_symm_le hL Q₀
  have hsq1 : gridL2Norm h ρ₀ ^ 2 ≤ (9 / 4 : ℝ) * gridL2Norm h Q₀ ^ 2 := by
    linarith [pow_le_pow_left₀ (gridL2Norm_nonneg h ρ₀) hnorm_le 2]
  have hQ_l2 : gridL2Norm h Q₀ ≤ Real.sqrt L * (C_tr * h ^ 4) :=
    (gridL2Norm_le_sqrt_mul_gridMaxNorm hL Q₀).trans
      (mul_le_mul_of_nonneg_left ((gridMaxNorm_le_iff Q₀).mpr hQ0) (Real.sqrt_nonneg L))
  have hQ_sq : gridL2Norm h Q₀ ^ 2 ≤ L * (C_tr * h ^ 4) ^ 2 := by
    have hp := pow_le_pow_left₀ (gridL2Norm_nonneg h Q₀) hQ_l2 2
    rwa [mul_pow, Real.sq_sqrt hL.le] at hp
  exact ⟨hsq1, by nlinarith⟩

/-! ### 2. Global Step II rough-solution bounds without step-size smallness -/

private lemma step2_global_bounds {μ lam L T : ℝ}
    (hμ : 0 < μ) (hlam : 0 < lam) (hL : 0 < L) (hT : 0 < T)
    {φ : ℝ → ℝ} {u w : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 7 u)
    (hsys : IsBBMBSystemSolution μ lam L T φ u w) :
    ∃ C_ef C_rf C_tu C_tw : ℝ, 0 < C_ef ∧ 0 < C_rf ∧ 0 < C_tu ∧ 0 < C_tw ∧
      ∀ (a : ℝ) (M : ℕ) [NeZero M] (N_c β_τ : ℕ), 0 < N_c → 0 < β_τ →
        let τ_c := coarseTimeStep T N_c; let h := spatialStep L M
        ∀ {u_c w_c u_f w_f : ℕ → ZMod M → ℝ},
          IsStep1Solution μ lam a L T M N_c φ u_c w_c →
          IsStep2Solution L M N_c β_τ u_c u_f w_f →
          ∀ k ∈ Finset.Icc 0 (fineGridCount N_c β_τ),
            gridL2Norm h (roughErrorU a L T M N_c β_τ u u_f k) ≤ C_ef * (τ_c ^ 2 + h ^ 4) ∧
              gridMaxNorm (roughErrorU a L T M N_c β_τ u u_f k) ≤ C_tu ∧
              h ^ 2 * gridL2Norm h (roughErrorW a L T M N_c β_τ w w_f k) ≤
                C_rf * (τ_c ^ 2 + h ^ 4) ∧
              h ^ 2 * gridMaxNorm (roughErrorW a L T M N_c β_τ w w_f k) ≤ C_tw := by
  obtain ⟨C₁, hC₁, hbd₁⟩ := step2_rough_convergence hμ hlam hL hT hu hsys
  obtain ⟨C₂, hC₂, hbd₂⟩ := step2_roughW_h2_l2_convergence hμ hlam hL hT hu hsys
  obtain ⟨C_tu, hCtu, hbd_u⟩ := step2_rough_max_unconditional hμ hlam.le hL hT hu hsys
  obtain ⟨C_tw, hCtw, hbd_w⟩ := step2_roughW_h2_max_unconditional hμ hlam.le hL hT hu hsys
  let C_thr : ℝ := max C₁ C₂
  let C_ef : ℝ := max C₁ (C_tu * C_thr)
  let C_rf : ℝ := max C₂ (Real.sqrt L * C_tw * C_thr)
  have hCthr : 0 < C_thr := lt_of_lt_of_le hC₁ (le_max_left _ _)
  refine ⟨C_ef, C_rf, C_tu, C_tw, lt_of_lt_of_le hC₁ (le_max_left _ _),
    lt_of_lt_of_le hC₂ (le_max_left _ _), hCtu, hCtw,
    fun a M _ N_c β_τ hNc hβ u_c w_c u_f w_f hs1 hs2 k hk ↦ ?_⟩
  set τ_c := coarseTimeStep T N_c; set h := spatialStep L M
  have hu_uncond := hbd_u a M N_c β_τ hNc hβ hs1 hs2 k hk
  have hw_uncond := hbd_w a M N_c β_τ hNc hβ hs1 hs2 k hk
  refine ⟨?_, hu_uncond.1, ?_, hw_uncond⟩
  · by_cases hsm : τ_c ^ 2 + h ^ 4 ≤ 1 / C_thr
    · have hsm₁ : τ_c ^ 2 + h ^ 4 ≤ 1 / C₁ :=
        hsm.trans (div_le_div_of_nonneg_left zero_le_one hC₁ (le_max_left _ _))
      exact (hbd₁ a M N_c β_τ hNc hβ hs1 hs2 hsm₁ k hk).1.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · have hgt : 1 ≤ C_thr * (τ_c ^ 2 + h ^ 4) := by
        rw [not_le, div_lt_iff₀ hCthr] at hsm; linarith
      have h1 : C_tu ≤ (C_tu * C_thr) * (τ_c ^ 2 + h ^ 4) :=
        ((mul_one C_tu).symm.trans_le (mul_le_mul_of_nonneg_left hgt hCtu.le)).trans_eq (by ring)
      exact hu_uncond.2.1.trans
        (h1.trans (mul_le_mul_of_nonneg_right (le_max_right C₁ (C_tu * C_thr)) (by positivity)))
  · by_cases hsm : τ_c ^ 2 + h ^ 4 ≤ 1 / C_thr
    · have hsm₂ : τ_c ^ 2 + h ^ 4 ≤ 1 / C₂ :=
        hsm.trans (div_le_div_of_nonneg_left zero_le_one hC₂ (le_max_right _ _))
      exact (hbd₂ a M N_c β_τ hNc hβ hs1 hs2 hsm₂ k hk).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · have hgt : 1 ≤ C_thr * (τ_c ^ 2 + h ^ 4) := by
        rw [not_le, div_lt_iff₀ hCthr] at hsm; linarith
      have hl2_w : h ^ 2 * gridL2Norm h (roughErrorW a L T M N_c β_τ w w_f k) ≤
          Real.sqrt L * C_tw := by
        have h1 := mul_le_mul_of_nonneg_left
          (gridL2Norm_le_sqrt_mul_gridMaxNorm hL (roughErrorW a L T M N_c β_τ w w_f k))
          (sq_nonneg h)
        have h2 := mul_le_mul_of_nonneg_left hw_uncond (Real.sqrt_nonneg L)
        linarith only [h1, h2]
      have h1 : Real.sqrt L * C_tw ≤ (Real.sqrt L * C_tw * C_thr) * (τ_c ^ 2 + h ^ 4) :=
        ((mul_one (Real.sqrt L * C_tw)).symm.trans_le
          (mul_le_mul_of_nonneg_left hgt (by positivity))).trans_eq (by ring)
      exact hl2_w.trans (h1.trans
        (mul_le_mul_of_nonneg_right (le_max_right C₂ (Real.sqrt L * C_tw * C_thr)) (by positivity)))

private lemma timeAvg_norm_le {M : ℕ} (N : (ZMod M → ℝ) → ℝ)
    (hadd : ∀ a b, N (a + b) ≤ N a + N b) (hsmul : ∀ c a, N (c • a) = |c| * N a)
    (v : ℕ → ZMod M → ℝ) (k : ℕ) {B : ℝ} (hk1 : N (v k) ≤ B) (hk0 : N (v (k - 1)) ≤ B) :
    N (timeAvg v k) ≤ B := by
  have heq : timeAvg v k = (1 / 2 : ℝ) • (v k + v (k - 1)) := funext fun p ↦ by
    simp [timeAvg_apply]
  rw [heq, hsmul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith only [hadd (v k) (v (k - 1)), hk1, hk0]

private lemma spatialStep_le_length {L : ℝ} (hL : 0 < L) (M : ℕ) [NeZero M] :
    spatialStep L M ≤ L := by
  rw [spatialStep_apply]; exact div_le_self hL.le (Nat.one_le_cast.mpr (NeZero.pos M))

/-! ### 3. Linearized advection, dispersion, and linear-term one-step inequalities -/

private lemma young_mul_le {w a b : ℝ} (hw : 0 < w) :
    a * b ≤ w * a ^ 2 + (1 / (4 * w)) * b ^ 2 := by
  have hw_ne : w ≠ 0 := hw.ne'
  have hdiff : w * a ^ 2 + (1 / (4 * w)) * b ^ 2 - a * b =
      (1 / (4 * w)) * (2 * w * a - b) ^ 2 := by field_simp; ring
  linarith [show 0 ≤ (1 / (4 * w)) * (2 * w * a - b) ^ 2 by positivity]

private lemma young_abs_gridInner_le {h : ℝ} (hh : 0 ≤ h) {M : ℕ} [NeZero M]
    (w : ℝ) (hw : 0 < w) (v z : ZMod M → ℝ) :
    |gridInner h v z| ≤ w * gridL2Norm h v ^ 2 + (1 / (4 * w)) * gridL2Norm h z ^ 2 :=
  (abs_gridInner_le hh v z).trans (young_mul_le hw)

private lemma gridL2Norm_mul_le_max {h : ℝ} (hh : 0 ≤ h) {M : ℕ} [NeZero M]
    (a b : ZMod M → ℝ) : gridL2Norm h (fun p ↦ a p * b p) ≤ gridMaxNorm a * gridL2Norm h b := by
  have hsum : ∑ p : ZMod M, (a p * b p) * (a p * b p) ≤
      gridMaxNorm a ^ 2 * ∑ p : ZMod M, b p * b p := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p _ ↦ ?_
    have h1 : a p ^ 2 ≤ gridMaxNorm a ^ 2 := by
      rw [← sq_abs (a p), ← sq_abs (gridMaxNorm a)]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_apply_le_gridMaxNorm a p).trans_eq (abs_of_nonneg (gridMaxNorm_nonneg a)).symm) 2
    nlinarith only [mul_le_mul_of_nonneg_right h1 (mul_self_nonneg (b p))]
  have hsq : gridL2Norm h (fun p ↦ a p * b p) ^ 2 ≤ (gridMaxNorm a * gridL2Norm h b) ^ 2 := by
    rw [gridL2Norm_sq hh, mul_pow, gridL2Norm_sq hh, gridInner_apply, gridInner_apply]
    linarith [mul_le_mul_of_nonneg_left hsum hh]
  exact (Real.le_sqrt_of_sq_le hsq).trans_eq
    (Real.sqrt_sq (mul_nonneg (gridMaxNorm_nonneg a) (gridL2Norm_nonneg h b)))

private lemma gridInner_advectionPsi_af_b {h : ℝ} (hh : 0 < h) {M : ℕ} [NeZero M]
    (a_f b dt_e : ZMod M → ℝ) :
    |gridInner h (advectionPsi h a_f b) dt_e| ≤
      (1 / 3 : ℝ) * gridMaxNorm a_f *
          (gridH1Seminorm h b * gridL2Norm h dt_e + gridL2Norm h b * gridH1Seminorm h dt_e) ∧
      |gridInner h (advectionPsi h a_f b) dt_e| ≤
        (1 / 3 : ℝ) * gridL2Norm h a_f *
          (gridH1Seminorm h b * gridMaxNorm dt_e + gridMaxNorm b * gridH1Seminorm h dt_e) := by
  have hexp : advectionPsi h a_f b =
      (1 / 3 : ℝ) • ((fun p ↦ a_f p * centerDiffX h b p) + centerDiffX h (fun j ↦ a_f j * b j)) :=
    funext fun p ↦ by simp [advectionPsi_apply]
  have hm : gridInner h (centerDiffX h (fun j ↦ a_f j * b j)) dt_e =
      -gridInner h (fun j ↦ a_f j * b j) (centerDiffX h dt_e) :=
    gridInner_centerDiffX_skew hh.ne' (fun j ↦ a_f j * b j) dt_e
  have hsplit : gridInner h (advectionPsi h a_f b) dt_e =
      (1 / 3 : ℝ) * (gridInner h (fun p ↦ a_f p * centerDiffX h b p) dt_e -
        gridInner h (fun j ↦ a_f j * b j) (centerDiffX h dt_e)) := by
    rw [hexp, gridInner_smul_left, gridInner_add_left, hm]; ring
  have htri : |gridInner h (advectionPsi h a_f b) dt_e| ≤
      (1 / 3 : ℝ) * (|gridInner h (fun p ↦ a_f p * centerDiffX h b p) dt_e| +
        |gridInner h (fun j ↦ a_f j * b j) (centerDiffX h dt_e)|) := by
    rw [hsplit, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3), sub_eq_add_neg]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans_eq (by rw [abs_neg])) (by norm_num)
  have hcd_b := gridL2Norm_centerDiffX_le_gridH1Seminorm hh.le b
  have hcd_dt := gridL2Norm_centerDiffX_le_gridH1Seminorm hh.le dt_e
  have h1a : |gridInner h (fun p ↦ a_f p * centerDiffX h b p) dt_e| ≤
      gridMaxNorm a_f * gridH1Seminorm h b * gridL2Norm h dt_e :=
    (abs_gridInner_le hh.le _ _).trans (mul_le_mul_of_nonneg_right
      ((gridL2Norm_mul_le_max hh.le a_f (centerDiffX h b)).trans
        (mul_le_mul_of_nonneg_left hcd_b (gridMaxNorm_nonneg a_f))) (gridL2Norm_nonneg h dt_e))
  have h2a : |gridInner h (fun j ↦ a_f j * b j) (centerDiffX h dt_e)| ≤
      gridMaxNorm a_f * gridL2Norm h b * gridH1Seminorm h dt_e :=
    (abs_gridInner_le hh.le _ _).trans (mul_le_mul
      (gridL2Norm_mul_le_max hh.le a_f b) hcd_dt (gridL2Norm_nonneg h _)
      (mul_nonneg (gridMaxNorm_nonneg a_f) (gridL2Norm_nonneg h b)))
  have h1b : |gridInner h (fun p ↦ a_f p * centerDiffX h b p) dt_e| ≤
      gridL2Norm h a_f * gridH1Seminorm h b * gridMaxNorm dt_e := by
    have hsw : gridInner h (fun p ↦ a_f p * centerDiffX h b p) dt_e =
        gridInner h a_f (fun p ↦ dt_e p * centerDiffX h b p) := by
      simp only [gridInner_apply]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsw]; exact (abs_gridInner_le hh.le _ _).trans
      ((mul_le_mul_of_nonneg_left ((gridL2Norm_mul_le_max hh.le dt_e (centerDiffX h b)).trans
        (mul_le_mul_of_nonneg_left hcd_b (gridMaxNorm_nonneg dt_e)))
        (gridL2Norm_nonneg h a_f)).trans_eq (by ring))
  have h2b : |gridInner h (fun j ↦ a_f j * b j) (centerDiffX h dt_e)| ≤
      gridL2Norm h a_f * gridMaxNorm b * gridH1Seminorm h dt_e := by
    have hsw : gridInner h (fun j ↦ a_f j * b j) (centerDiffX h dt_e) =
        gridInner h a_f (fun j ↦ b j * centerDiffX h dt_e j) := by
      simp only [gridInner_apply]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsw]; exact (abs_gridInner_le hh.le _ _).trans
      ((mul_le_mul_of_nonneg_left ((gridL2Norm_mul_le_max hh.le b (centerDiffX h dt_e)).trans
        (mul_le_mul_of_nonneg_left hcd_dt (gridMaxNorm_nonneg b)))
        (gridL2Norm_nonneg h a_f)).trans_eq (by ring))
  refine ⟨htri.trans (mul_le_mul_of_nonneg_left (add_le_add h1a h2a) (by norm_num) |>.trans_eq
    (by ring)), ?_⟩
  exact htri.trans (mul_le_mul_of_nonneg_left (add_le_add h1b h2b) (by norm_num) |>.trans_eq
    (by ring))

private lemma gridInner_advectionPsi_af_smooth_right {h B₀ : ℝ} (hh : 0 < h) (hB₀ : 0 ≤ B₀)
    {M : ℕ} [NeZero M] (a_f U dt_e : ZMod M → ℝ) (hU_max : gridMaxNorm U ≤ B₀)
    (hdU_max : gridMaxNorm (centerDiffX h U) ≤ B₀) :
    |gridInner h (advectionPsi h a_f U) dt_e| ≤
      (1 / 3 : ℝ) * B₀ * gridL2Norm h a_f * (gridL2Norm h dt_e + gridH1Seminorm h dt_e) := by
  have hexp : advectionPsi h a_f U =
      (1 / 3 : ℝ) • ((fun p ↦ a_f p * centerDiffX h U p) + centerDiffX h (fun j ↦ a_f j * U j)) :=
    funext fun p ↦ by simp [advectionPsi_apply]
  have hm : gridInner h (centerDiffX h (fun j ↦ a_f j * U j)) dt_e =
      -gridInner h (fun j ↦ a_f j * U j) (centerDiffX h dt_e) :=
    gridInner_centerDiffX_skew hh.ne' (fun j ↦ a_f j * U j) dt_e
  have hsplit : gridInner h (advectionPsi h a_f U) dt_e =
      (1 / 3 : ℝ) * (gridInner h (fun p ↦ a_f p * centerDiffX h U p) dt_e -
        gridInner h (fun j ↦ a_f j * U j) (centerDiffX h dt_e)) := by
    rw [hexp, gridInner_smul_left, gridInner_add_left, hm]; ring
  have htri : |gridInner h (advectionPsi h a_f U) dt_e| ≤
      (1 / 3 : ℝ) * (|gridInner h (fun p ↦ a_f p * centerDiffX h U p) dt_e| +
        |gridInner h (fun j ↦ a_f j * U j) (centerDiffX h dt_e)|) := by
    rw [hsplit, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3), sub_eq_add_neg]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans_eq (by rw [abs_neg])) (by norm_num)
  have h1 : |gridInner h (fun p ↦ a_f p * centerDiffX h U p) dt_e| ≤
      B₀ * gridL2Norm h a_f * gridL2Norm h dt_e := by
    have hsw : (fun p ↦ a_f p * centerDiffX h U p) = fun p ↦ centerDiffX h U p * a_f p :=
      funext fun p ↦ mul_comm _ _
    rw [hsw]
    exact (abs_gridInner_le hh.le _ _).trans (mul_le_mul_of_nonneg_right
      ((gridL2Norm_mul_le_max hh.le (centerDiffX h U) a_f).trans
        (mul_le_mul_of_nonneg_right hdU_max (gridL2Norm_nonneg h a_f))) (gridL2Norm_nonneg h dt_e))
  have h2 : |gridInner h (fun j ↦ a_f j * U j) (centerDiffX h dt_e)| ≤
      B₀ * gridL2Norm h a_f * gridH1Seminorm h dt_e := by
    have hsw : (fun j ↦ a_f j * U j) = fun j ↦ U j * a_f j := funext fun j ↦ mul_comm _ _
    rw [hsw]
    exact (abs_gridInner_le hh.le _ _).trans (mul_le_mul
      ((gridL2Norm_mul_le_max hh.le U a_f).trans
        (mul_le_mul_of_nonneg_right hU_max (gridL2Norm_nonneg h a_f)))
      (gridL2Norm_centerDiffX_le_gridH1Seminorm hh.le dt_e)
      (gridL2Norm_nonneg h _) (mul_nonneg hB₀ (gridL2Norm_nonneg h a_f)))
  exact htri.trans ((mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by norm_num)).trans_eq (by ring))

private lemma step3_fullErrorEnergy_norms_le {h : ℝ} (hh : 0 < h) {M : ℕ} [NeZero M]
    (e ρ : ZMod M → ℝ) :
    gridL2Norm h e ^ 2 ≤ fullErrorEnergy h e ρ ∧
      gridH1Seminorm h e ^ 2 ≤ fullErrorEnergy h e ρ ∧
      h ^ 2 * gridL2Norm h ρ ^ 2 ≤ 18 * fullErrorEnergy h e ρ := by
  have hge := fullErrorEnergy_ge hh e ρ
  refine ⟨by linarith only [hge, show 0 ≤ gridH1Seminorm h e ^ 2 +
      (h ^ 2 / 18) * gridL2Norm h ρ ^ 2 by positivity],
    by linarith only [hge, show 0 ≤ gridL2Norm h e ^ 2 +
      (h ^ 2 / 18) * gridL2Norm h ρ ^ 2 by positivity],
    by linarith only [hge, show 0 ≤ gridL2Norm h e ^ 2 + gridH1Seminorm h e ^ 2 by positivity]⟩

private lemma fullErrorEnergy_avg_le {h : ℝ} (hh : 0 < h) {M : ℕ} [NeZero M]
    (e ρ : ℕ → ZMod M → ℝ) (k : ℕ) :
    fullErrorEnergy h (timeAvg e k) (timeAvg ρ k) ≤
      (1 / 2 : ℝ) * (fullErrorEnergy h (e k) (ρ k) +
        fullErrorEnergy h (e (k - 1)) (ρ (k - 1))) := by
  have havg : ∀ v : ℕ → ZMod M → ℝ, timeAvg v k = (1 / 2 : ℝ) • (v k + v (k - 1)) :=
    fun v ↦ funext fun p ↦ by simp [timeAvg_apply]
  have hsq2 : ∀ (N : (ZMod M → ℝ) → ℝ) (a b : ZMod M → ℝ),
      (∀ u v, N (u + v) ≤ N u + N v) → (∀ c u, N (c • u) = |c| * N u) → (∀ u, 0 ≤ N u) →
      N ((1 / 2 : ℝ) • (a + b)) ^ 2 ≤ (1 / 2 : ℝ) * (N a ^ 2 + N b ^ 2) := by
    intro N a b hadd hsmul hnn
    have htri : N ((1 / 2 : ℝ) • (a + b)) ≤ (1 / 2 : ℝ) * (N a + N b) := by
      rw [hsmul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact mul_le_mul_of_nonneg_left (hadd a b) (by norm_num)
    have hp := pow_le_pow_left₀ (hnn _) htri 2
    nlinarith only [hp, sq_nonneg (N a - N b)]
  have he_l2 := havg e ▸ hsq2 (gridL2Norm h) (e k) (e (k - 1))
    (gridL2Norm_add_le hh.le) (gridL2Norm_smul h) (gridL2Norm_nonneg h)
  have he_h1 := havg e ▸ hsq2 (gridH1Seminorm h) (e k) (e (k - 1))
    (gridH1Seminorm_add_le hh.le) (gridH1Seminorm_smul h) (gridH1Seminorm_nonneg h)
  have hb_l2 : gridL2Norm h (timeAvg ρ k) ^ 2 + (1 / 4 : ℝ) * gridL2Norm h (ρ k - ρ (k - 1)) ^ 2 =
      (1 / 2 : ℝ) * (gridL2Norm h (ρ k) ^ 2 + gridL2Norm h (ρ (k - 1)) ^ 2) := by
    rw [havg ρ, gridL2Norm_sq hh.le, gridL2Norm_sq hh.le, gridL2Norm_sq hh.le,
      gridL2Norm_sq hh.le, gridInner_smul_left, gridInner_smul_right, gridInner_add_left,
      gridInner_add_right, gridInner_add_right, gridInner_sub_left, gridInner_sub_right,
      gridInner_sub_right, gridInner_comm h (ρ (k - 1)) (ρ k)]
    ring
  have hb_h1 : gridH1Seminorm h (timeAvg ρ k) ^ 2 +
        (1 / 4 : ℝ) * gridH1Seminorm h (ρ k - ρ (k - 1)) ^ 2 =
      (1 / 2 : ℝ) * (gridH1Seminorm h (ρ k) ^ 2 + gridH1Seminorm h (ρ (k - 1)) ^ 2) := by
    have hst : ∀ z : ZMod M → ℝ, gridH1Seminorm h z = gridL2Norm h (backwardDiffX h z) :=
      fun z ↦ by rw [gridH1Seminorm_apply, gridL2Norm_apply, gridH1Inner_apply, gridInner_apply]
    have ha : backwardDiffX h (timeAvg ρ k) =
        (1 / 2 : ℝ) • (backwardDiffX h (ρ k) + backwardDiffX h (ρ (k - 1))) := funext fun p ↦ by
      simp [backwardDiffX_apply, timeAvg_apply]; ring
    have hs : backwardDiffX h (ρ k - ρ (k - 1)) =
        backwardDiffX h (ρ k) - backwardDiffX h (ρ (k - 1)) := funext fun p ↦ by
      simp [backwardDiffX_apply]; ring
    rw [hst, hst, hst (ρ k), hst (ρ (k - 1)), ha, hs, gridL2Norm_sq hh.le, gridL2Norm_sq hh.le,
      gridL2Norm_sq hh.le, gridL2Norm_sq hh.le, gridInner_smul_left, gridInner_smul_right,
      gridInner_add_left, gridInner_add_right, gridInner_add_right, gridInner_sub_left,
      gridInner_sub_right, gridInner_sub_right, gridInner_comm h (backwardDiffX h (ρ (k - 1))) _]
    ring
  have hdiff_nn : 0 ≤ (h ^ 2 / 12) * gridL2Norm h (ρ k - ρ (k - 1)) ^ 2 -
      (h ^ 4 / 144) * gridH1Seminorm h (ρ k - ρ (k - 1)) ^ 2 := by
    have hge := compactSliceEnergy_ge hh (0 : ZMod M → ℝ) (ρ k - ρ (k - 1))
    rw [compactSliceEnergy_apply, gridH1Seminorm_apply, gridH1Inner_apply] at hge
    simp only [backwardDiffX_apply, Pi.zero_apply, sub_zero, mul_zero, Finset.sum_const_zero,
      Real.sqrt_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at hge
    linarith only [hge, show 0 ≤ (h ^ 2 / 18) * gridL2Norm h (ρ k - ρ (k - 1)) ^ 2 by positivity]
  have hr1 : (h ^ 2 / 12) * gridL2Norm h (timeAvg ρ k) ^ 2 +
      (1 / 4 : ℝ) * ((h ^ 2 / 12) * gridL2Norm h (ρ k - ρ (k - 1)) ^ 2) =
      (1 / 2 : ℝ) * ((h ^ 2 / 12) * gridL2Norm h (ρ k) ^ 2 +
        (h ^ 2 / 12) * gridL2Norm h (ρ (k - 1)) ^ 2) := by
    linear_combination (h ^ 2 / 12) * hb_l2
  have hr2 : (h ^ 4 / 144) * gridH1Seminorm h (timeAvg ρ k) ^ 2 +
      (1 / 4 : ℝ) * ((h ^ 4 / 144) * gridH1Seminorm h (ρ k - ρ (k - 1)) ^ 2) =
      (1 / 2 : ℝ) * ((h ^ 4 / 144) * gridH1Seminorm h (ρ k) ^ 2 +
        (h ^ 4 / 144) * gridH1Seminorm h (ρ (k - 1)) ^ 2) := by
    linear_combination (h ^ 4 / 144) * hb_h1
  simp only [fullErrorEnergy_apply, compactSliceEnergy_apply]
  linarith only [he_l2, he_h1, hdiff_nn, hr1, hr2]

private lemma step3_advection_u_bound {μ L C₀ C_tu : ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (hC₀ : 0 ≤ C₀) {M : ℕ} [NeZero M]
    {UAvg u_f_avg e_f_avg eAvg dt_e ρAvg : ZMod M → ℝ}
    (hu_sub : u_f_avg = UAvg - e_f_avg)
    (hU_max : gridMaxNorm UAvg ≤ C₀)
    (hdU_max : gridMaxNorm (centerDiffX (spatialStep L M) UAvg) ≤ C₀)
    (hUf_max : gridMaxNorm (forwardDiffX (spatialStep L M) UAvg) ≤ C₀)
    (hUb_max : gridMaxNorm (backwardDiffX (spatialStep L M) UAvg) ≤ C₀)
    (hef_max : gridMaxNorm e_f_avg ≤ C_tu) :
    let h := spatialStep L M;
    let u_num_avg := UAvg - eAvg;
    let E := fullErrorEnergy h eAvg ρAvg;
    -gridInner h (advectionPsi h UAvg UAvg - advectionPsi h u_f_avg u_num_avg) dt_e ≤
      (1 / 4 : ℝ) * gridL2Norm h dt_e ^ 2 + (μ / 4) * gridH1Seminorm h dt_e ^ 2 +
        (2 * C₀ ^ 2 + (16 / 9 : ℝ) * C_tu ^ 2 + (4 / (9 * μ)) * C_tu ^ 2) * E +
        (4 / 9 * C₀ ^ 2 + 2 / (9 * μ) * C₀ ^ 2) * gridL2Norm h e_f_avg ^ 2 := by
  intro h u_num_avg E
  have hh := spatialStep_pos hL M
  have hE_nn := fullErrorEnergy_nonneg hh eAvg ρAvg
  obtain ⟨hl2_sq, hh1_sq, _⟩ := step3_fullErrorEnergy_norms_le hh eAvg ρAvg
  have hl2_e := Real.le_sqrt_of_sq_le hl2_sq
  have hh1_e := Real.le_sqrt_of_sq_le hh1_sq
  have hsplit : advectionPsi h UAvg UAvg - advectionPsi h u_f_avg u_num_avg =
      advectionPsi h UAvg eAvg + advectionPsi h e_f_avg UAvg - advectionPsi h e_f_avg eAvg := by
    rw [hu_sub]; ext p; dsimp [u_num_avg]; simp only [advectionPsi_apply, centerDiffX_apply,
      Pi.sub_apply]; ring
  rw [hsplit, gridInner_sub_left, gridInner_add_left]
  have h1_n : gridL2Norm h (advectionPsi h UAvg eAvg) ≤
      (2 / 3 : ℝ) * C₀ * gridH1Seminorm h eAvg + (1 / 3 : ℝ) * C₀ * gridL2Norm h eAvg :=
    gridL2Norm_advectionPsi_smooth_left_le hh.le hU_max hUf_max hUb_max
  have h1_c' : |gridInner h (advectionPsi h UAvg eAvg) dt_e| ≤
      (1 / 8 : ℝ) * gridL2Norm h dt_e ^ 2 + 2 * C₀ ^ 2 * E := by
    have h1_e : gridL2Norm h (advectionPsi h UAvg eAvg) ≤ C₀ * Real.sqrt E := by
      have hle : (2 / 3 : ℝ) * C₀ * gridH1Seminorm h eAvg + (1 / 3 : ℝ) * C₀ * gridL2Norm h eAvg ≤
          C₀ * Real.sqrt E := by
        have h1 := mul_le_mul_of_nonneg_left hh1_e (by positivity : 0 ≤ 2 / 3 * C₀)
        have h2 := mul_le_mul_of_nonneg_left hl2_e (by positivity : 0 ≤ 1 / 3 * C₀)
        linarith only [h1, h2]
      exact h1_n.trans hle
    have hcs := (abs_gridInner_le hh.le (advectionPsi h UAvg eAvg) dt_e).trans
      (mul_le_mul_of_nonneg_right h1_e (gridL2Norm_nonneg h dt_e))
    have hy := young_mul_le (w := (1 / 8 : ℝ)) (by norm_num) (a := gridL2Norm h dt_e)
      (b := C₀ * Real.sqrt E)
    have hsq : 1 / (4 * (1 / 8 : ℝ)) * (C₀ * Real.sqrt E) ^ 2 = 2 * C₀ ^ 2 * E := by
      rw [mul_pow, Real.sq_sqrt hE_nn]; ring
    linarith only [hcs, hy, hsq]
  have h2_in := gridInner_advectionPsi_af_smooth_right hh hC₀ e_f_avg UAvg dt_e hU_max hdU_max
  have h2_c : |gridInner h (advectionPsi h e_f_avg UAvg) dt_e| ≤
      (1 / 16 : ℝ) * gridL2Norm h dt_e ^ 2 + (μ / 8) * gridH1Seminorm h dt_e ^ 2 +
        (4 / 9 * C₀ ^ 2 + 2 / (9 * μ) * C₀ ^ 2) * gridL2Norm h e_f_avg ^ 2 := by
    have hy1 := young_mul_le (w := (1 / 16 : ℝ)) (by norm_num) (a := gridL2Norm h dt_e)
      (b := (1 / 3 : ℝ) * C₀ * gridL2Norm h e_f_avg)
    have hy2 := young_mul_le (w := μ / 8) (by positivity) (a := gridH1Seminorm h dt_e)
      (b := (1 / 3 : ℝ) * C₀ * gridL2Norm h e_f_avg)
    have hq1 : 1 / (4 * (1 / 16 : ℝ)) * ((1 / 3 : ℝ) * C₀ * gridL2Norm h e_f_avg) ^ 2 =
        4 / 9 * C₀ ^ 2 * gridL2Norm h e_f_avg ^ 2 := by ring
    have hq2 : 1 / (4 * (μ / 8)) * ((1 / 3 : ℝ) * C₀ * gridL2Norm h e_f_avg) ^ 2 =
        2 / (9 * μ) * C₀ ^ 2 * gridL2Norm h e_f_avg ^ 2 := by
      have hμ_ne := hμ.ne'; field_simp; ring
    linarith only [h2_in, hy1, hy2, hq1, hq2]
  have h3_in := (gridInner_advectionPsi_af_b hh e_f_avg eAvg dt_e).1
  have h3_c : |gridInner h (advectionPsi h e_f_avg eAvg) dt_e| ≤
      (1 / 16 : ℝ) * gridL2Norm h dt_e ^ 2 + (μ / 8) * gridH1Seminorm h dt_e ^ 2 +
        ((16 / 9 : ℝ) * C_tu ^ 2 + (4 / (9 * μ)) * C_tu ^ 2) * E := by
    have hm := mul_le_mul_of_nonneg_left hef_max (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have hsum : (1 / 3 : ℝ) * gridMaxNorm e_f_avg *
        (gridH1Seminorm h eAvg * gridL2Norm h dt_e + gridL2Norm h eAvg * gridH1Seminorm h dt_e) ≤
        ((1 / 3 : ℝ) * C_tu * gridH1Seminorm h eAvg) * gridL2Norm h dt_e +
          ((1 / 3 : ℝ) * C_tu * gridL2Norm h eAvg) * gridH1Seminorm h dt_e := by
      have hn : 0 ≤ gridH1Seminorm h eAvg * gridL2Norm h dt_e +
          gridL2Norm h eAvg * gridH1Seminorm h dt_e :=
        add_nonneg (mul_nonneg (gridH1Seminorm_nonneg _ _) (gridL2Norm_nonneg _ _))
          (mul_nonneg (gridL2Norm_nonneg _ _) (gridH1Seminorm_nonneg _ _))
      nlinarith only [mul_le_mul_of_nonneg_right hm hn]
    have hy1 := young_mul_le (w := (1 / 16 : ℝ)) (by norm_num) (a := gridL2Norm h dt_e)
      (b := (1 / 3 : ℝ) * C_tu * gridH1Seminorm h eAvg)
    have hy2 := young_mul_le (w := μ / 8) (by positivity) (a := gridH1Seminorm h dt_e)
      (b := (1 / 3 : ℝ) * C_tu * gridL2Norm h eAvg)
    have hq1 : 1 / (4 * (1 / 16 : ℝ)) * ((1 / 3 : ℝ) * C_tu * gridH1Seminorm h eAvg) ^ 2 ≤
        (16 / 9 : ℝ) * C_tu ^ 2 * E := by
      have hs := mul_le_mul_of_nonneg_left hh1_sq (by positivity : 0 ≤ (4 / 9 : ℝ) * C_tu ^ 2)
      have heq : 1 / (4 * (1 / 16 : ℝ)) * ((1 / 3 : ℝ) * C_tu * gridH1Seminorm h eAvg) ^ 2 =
          (4 / 9 : ℝ) * C_tu ^ 2 * gridH1Seminorm h eAvg ^ 2 := by ring
      have hdiff : (16 / 9 : ℝ) * C_tu ^ 2 * E - (4 / 9 : ℝ) * C_tu ^ 2 * E =
          (12 / 9 : ℝ) * (C_tu ^ 2 * E) := by ring
      have hdiff_nn : 0 ≤ (12 / 9 : ℝ) * (C_tu ^ 2 * E) := by positivity
      linarith only [hs, heq, hdiff, hdiff_nn]
    have hq2 : 1 / (4 * (μ / 8)) * ((1 / 3 : ℝ) * C_tu * gridL2Norm h eAvg) ^ 2 ≤
        (4 / (9 * μ)) * C_tu ^ 2 * E := by
      have hμ_ne := hμ.ne'
      have hs := mul_le_mul_of_nonneg_left hl2_sq (by positivity : 0 ≤ (2 / (9 * μ)) * C_tu ^ 2)
      have heq : 1 / (4 * (μ / 8)) * ((1 / 3 : ℝ) * C_tu * gridL2Norm h eAvg) ^ 2 =
          (2 / (9 * μ)) * C_tu ^ 2 * gridL2Norm h eAvg ^ 2 := by field_simp; ring
      have hl : (2 / (9 * μ)) * C_tu ^ 2 * E ≤ (4 / (9 * μ)) * C_tu ^ 2 * E := by
        have hdiff : (4 / (9 * μ)) * C_tu ^ 2 * E - (2 / (9 * μ)) * C_tu ^ 2 * E =
            (2 / (9 * μ)) * (C_tu ^ 2 * E) := by ring
        have hdiff_nn : 0 ≤ (2 / (9 * μ)) * (C_tu ^ 2 * E) := by positivity
        linarith only [hdiff, hdiff_nn]
      linarith only [hs, heq, hl]
    linarith only [h3_in, hsum, hy1, hy2, hq1, hq2]
  have hcomb : -(gridInner h (advectionPsi h UAvg eAvg) dt_e +
        gridInner h (advectionPsi h e_f_avg UAvg) dt_e -
        gridInner h (advectionPsi h e_f_avg eAvg) dt_e) ≤
      |gridInner h (advectionPsi h UAvg eAvg) dt_e| +
        |gridInner h (advectionPsi h e_f_avg UAvg) dt_e| +
        |gridInner h (advectionPsi h e_f_avg eAvg) dt_e| := by
    linarith only [neg_le_abs (gridInner h (advectionPsi h UAvg eAvg) dt_e),
      neg_le_abs (gridInner h (advectionPsi h e_f_avg UAvg) dt_e),
      le_abs_self (gridInner h (advectionPsi h e_f_avg eAvg) dt_e)]
  linarith only [hcomb, h1_c', h2_c, h3_c]

private lemma step3_advection_w_bound {μ L C₀ C_tw : ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (hC₀ : 0 ≤ C₀) {M : ℕ} [NeZero M]
    {UAvg WAvg w_f_avg ρ_f_avg eAvg dt_e ρAvg : ZMod M → ℝ}
    (hw_sub : w_f_avg = WAvg - ρ_f_avg)
    (hU_max : gridMaxNorm UAvg ≤ C₀)
    (hdU_max : gridMaxNorm (centerDiffX (spatialStep L M) UAvg) ≤ C₀)
    (hW_max : gridMaxNorm WAvg ≤ C₀)
    (hWf_max : gridMaxNorm (forwardDiffX (spatialStep L M) WAvg) ≤ C₀)
    (hWb_max : gridMaxNorm (backwardDiffX (spatialStep L M) WAvg) ≤ C₀)
    (hρf_max : spatialStep L M ^ 2 * gridMaxNorm ρ_f_avg ≤ C_tw) :
    let h := spatialStep L M;
    let u_num_avg := UAvg - eAvg;
    let E := fullErrorEnergy h eAvg ρAvg;
    (h ^ 2 / 2) *
        gridInner h (advectionPsi h WAvg UAvg - advectionPsi h w_f_avg u_num_avg) dt_e ≤
      (1 / 4 : ℝ) * gridL2Norm h dt_e ^ 2 + (μ / 4) * gridH1Seminorm h dt_e ^ 2 +
        (L ^ 4 * C₀ ^ 2 / 2 + (4 / 9 : ℝ) * C_tw ^ 2 + (1 / (9 * μ)) * C_tw ^ 2) * E +
        ((1 / 9 : ℝ) * C₀ ^ 2 + (1 / (18 * μ)) * C₀ ^ 2) * (h ^ 2 * gridL2Norm h ρ_f_avg) ^ 2 := by
  intro h u_num_avg E
  have hh := spatialStep_pos hL M
  have hh_le := spatialStep_le_length hL M
  have hE_nn := fullErrorEnergy_nonneg hh eAvg ρAvg
  obtain ⟨hl2_sq, hh1_sq, _⟩ := step3_fullErrorEnergy_norms_le hh eAvg ρAvg
  have hl2_e := Real.le_sqrt_of_sq_le hl2_sq
  have hh1_e := Real.le_sqrt_of_sq_le hh1_sq
  have hsplit : advectionPsi h WAvg UAvg - advectionPsi h w_f_avg u_num_avg =
      advectionPsi h WAvg eAvg + advectionPsi h ρ_f_avg UAvg - advectionPsi h ρ_f_avg eAvg := by
    rw [hw_sub]; ext p; dsimp [u_num_avg]; simp only [advectionPsi_apply, centerDiffX_apply,
      Pi.sub_apply]; ring
  rw [hsplit, gridInner_sub_left, gridInner_add_left]
  have h1_n : gridL2Norm h (advectionPsi h WAvg eAvg) ≤
      (2 / 3 : ℝ) * C₀ * gridH1Seminorm h eAvg + (1 / 3 : ℝ) * C₀ * gridL2Norm h eAvg :=
    gridL2Norm_advectionPsi_smooth_left_le hh.le hW_max hWf_max hWb_max
  have h1_c : (h ^ 2 / 2) * |gridInner h (advectionPsi h WAvg eAvg) dt_e| ≤
      (1 / 8 : ℝ) * gridL2Norm h dt_e ^ 2 + (L ^ 4 * C₀ ^ 2 / 2) * E := by
    have hh4_le : h ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ hh.le hh_le 4
    have h1_e : gridL2Norm h (advectionPsi h WAvg eAvg) ≤ C₀ * Real.sqrt E := by
      have hle : (2 / 3 : ℝ) * C₀ * gridH1Seminorm h eAvg + (1 / 3 : ℝ) * C₀ * gridL2Norm h eAvg ≤
          C₀ * Real.sqrt E := by
        have h1 := mul_le_mul_of_nonneg_left hh1_e (by positivity : 0 ≤ 2 / 3 * C₀)
        have h2 := mul_le_mul_of_nonneg_left hl2_e (by positivity : 0 ≤ 1 / 3 * C₀)
        linarith only [h1, h2]
      exact h1_n.trans hle
    have hcs := (abs_gridInner_le hh.le (advectionPsi h WAvg eAvg) dt_e).trans
      (mul_le_mul_of_nonneg_right h1_e (gridL2Norm_nonneg h dt_e))
    have hm : (h ^ 2 / 2) * |gridInner h (advectionPsi h WAvg eAvg) dt_e| ≤
        gridL2Norm h dt_e * ((h ^ 2 / 2) * C₀ * Real.sqrt E) :=
      (mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ h ^ 2 / 2)).trans_eq (by ring)
    have hy := young_mul_le (w := (1 / 8 : ℝ)) (by norm_num) (a := gridL2Norm h dt_e)
      (b := (h ^ 2 / 2) * C₀ * Real.sqrt E)
    have hsq : 1 / (4 * (1 / 8 : ℝ)) * ((h ^ 2 / 2) * C₀ * Real.sqrt E) ^ 2 ≤
        (L ^ 4 * C₀ ^ 2 / 2) * E := by
      have heq : 1 / (4 * (1 / 8 : ℝ)) * ((h ^ 2 / 2) * C₀ * Real.sqrt E) ^ 2 =
          h ^ 4 * (C₀ ^ 2 / 2 * E) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hE_nn]; ring
      rw [heq]
      exact (mul_le_mul_of_nonneg_right hh4_le (by positivity)).trans_eq (by ring)
    linarith only [hm, hy, hsq]
  have h2_in := gridInner_advectionPsi_af_smooth_right hh hC₀ ρ_f_avg UAvg dt_e hU_max hdU_max
  have h2_c : (h ^ 2 / 2) * |gridInner h (advectionPsi h ρ_f_avg UAvg) dt_e| ≤
      (1 / 16 : ℝ) * gridL2Norm h dt_e ^ 2 + (μ / 8) * gridH1Seminorm h dt_e ^ 2 +
        ((1 / 9 : ℝ) * C₀ ^ 2 + (1 / (18 * μ)) * C₀ ^ 2) *
          (h ^ 2 * gridL2Norm h ρ_f_avg) ^ 2 := by
    have hm : (h ^ 2 / 2) * |gridInner h (advectionPsi h ρ_f_avg UAvg) dt_e| ≤
        gridL2Norm h dt_e * ((1 / 6 : ℝ) * C₀ * (h ^ 2 * gridL2Norm h ρ_f_avg)) +
          gridH1Seminorm h dt_e * ((1 / 6 : ℝ) * C₀ * (h ^ 2 * gridL2Norm h ρ_f_avg)) :=
      (mul_le_mul_of_nonneg_left h2_in (by positivity : 0 ≤ h ^ 2 / 2)).trans_eq (by ring)
    have hy1 := young_mul_le (w := (1 / 16 : ℝ)) (by norm_num) (a := gridL2Norm h dt_e)
      (b := (1 / 6 : ℝ) * C₀ * (h ^ 2 * gridL2Norm h ρ_f_avg))
    have hy2 := young_mul_le (w := μ / 8) (by positivity) (a := gridH1Seminorm h dt_e)
      (b := (1 / 6 : ℝ) * C₀ * (h ^ 2 * gridL2Norm h ρ_f_avg))
    have hq1 : 1 / (4 * (1 / 16 : ℝ)) * ((1 / 6 : ℝ) * C₀ * (h ^ 2 * gridL2Norm h ρ_f_avg)) ^ 2 =
        (1 / 9 : ℝ) * C₀ ^ 2 * (h ^ 2 * gridL2Norm h ρ_f_avg) ^ 2 := by ring
    have hq2 : 1 / (4 * (μ / 8)) * ((1 / 6 : ℝ) * C₀ * (h ^ 2 * gridL2Norm h ρ_f_avg)) ^ 2 =
        (1 / (18 * μ)) * C₀ ^ 2 * (h ^ 2 * gridL2Norm h ρ_f_avg) ^ 2 := by
      have hμ_ne := hμ.ne'; field_simp; ring
    linarith only [hm, hy1, hy2, hq1, hq2]
  have h3_in := (gridInner_advectionPsi_af_b hh ρ_f_avg eAvg dt_e).1
  have h3_c : (h ^ 2 / 2) * |gridInner h (advectionPsi h ρ_f_avg eAvg) dt_e| ≤
      (1 / 16 : ℝ) * gridL2Norm h dt_e ^ 2 + (μ / 8) * gridH1Seminorm h dt_e ^ 2 +
        ((4 / 9 : ℝ) * C_tw ^ 2 + (1 / (9 * μ)) * C_tw ^ 2) * E := by
    have hm : (h ^ 2 / 2) * |gridInner h (advectionPsi h ρ_f_avg eAvg) dt_e| ≤
        (h ^ 2 / 2) * ((1 / 3 : ℝ) * gridMaxNorm ρ_f_avg *
          (gridH1Seminorm h eAvg * gridL2Norm h dt_e +
            gridL2Norm h eAvg * gridH1Seminorm h dt_e)) :=
      mul_le_mul_of_nonneg_left h3_in (by positivity : 0 ≤ h ^ 2 / 2)
    have hc : (h ^ 2 / 2) * ((1 / 3 : ℝ) * gridMaxNorm ρ_f_avg) ≤ (1 / 6 : ℝ) * C_tw := by
      have hh2 := mul_le_mul_of_nonneg_left hρf_max (by norm_num : (0 : ℝ) ≤ 1 / 6)
      linarith only [hh2]
    have hsum : (h ^ 2 / 2) * ((1 / 3 : ℝ) * gridMaxNorm ρ_f_avg *
        (gridH1Seminorm h eAvg * gridL2Norm h dt_e + gridL2Norm h eAvg * gridH1Seminorm h dt_e)) ≤
        ((1 / 6 : ℝ) * C_tw * gridH1Seminorm h eAvg) * gridL2Norm h dt_e +
          ((1 / 6 : ℝ) * C_tw * gridL2Norm h eAvg) * gridH1Seminorm h dt_e := by
      have hn : 0 ≤ gridH1Seminorm h eAvg * gridL2Norm h dt_e +
          gridL2Norm h eAvg * gridH1Seminorm h dt_e :=
        add_nonneg (mul_nonneg (gridH1Seminorm_nonneg _ _) (gridL2Norm_nonneg _ _))
          (mul_nonneg (gridL2Norm_nonneg _ _) (gridH1Seminorm_nonneg _ _))
      nlinarith only [mul_le_mul_of_nonneg_right hc hn]
    have hy1 := young_mul_le (w := (1 / 16 : ℝ)) (by norm_num) (a := gridL2Norm h dt_e)
      (b := (1 / 6 : ℝ) * C_tw * gridH1Seminorm h eAvg)
    have hy2 := young_mul_le (w := μ / 8) (by positivity) (a := gridH1Seminorm h dt_e)
      (b := (1 / 6 : ℝ) * C_tw * gridL2Norm h eAvg)
    have hq1 : 1 / (4 * (1 / 16 : ℝ)) * ((1 / 6 : ℝ) * C_tw * gridH1Seminorm h eAvg) ^ 2 ≤
        (4 / 9 : ℝ) * C_tw ^ 2 * E := by
      have hs := mul_le_mul_of_nonneg_left hh1_sq (by positivity : 0 ≤ (1 / 9 : ℝ) * C_tw ^ 2)
      have hl : (1 / 9 : ℝ) * C_tw ^ 2 * E ≤ (4 / 9 : ℝ) * C_tw ^ 2 * E := by
        have hdiff : (4 / 9 : ℝ) * C_tw ^ 2 * E - (1 / 9 : ℝ) * C_tw ^ 2 * E =
            (3 / 9 : ℝ) * (C_tw ^ 2 * E) := by ring
        have hdiff_nn : 0 ≤ (3 / 9 : ℝ) * (C_tw ^ 2 * E) := by positivity
        linarith only [hdiff, hdiff_nn]
      linarith only [hs, hl]
    have hq2 : 1 / (4 * (μ / 8)) * ((1 / 6 : ℝ) * C_tw * gridL2Norm h eAvg) ^ 2 ≤
        (1 / (9 * μ)) * C_tw ^ 2 * E := by
      have hμ_ne := hμ.ne'
      have hs := mul_le_mul_of_nonneg_left hl2_sq (by positivity : 0 ≤ (1 / (18 * μ)) * C_tw ^ 2)
      have heq : 1 / (4 * (μ / 8)) * ((1 / 6 : ℝ) * C_tw * gridL2Norm h eAvg) ^ 2 =
          (1 / (18 * μ)) * C_tw ^ 2 * gridL2Norm h eAvg ^ 2 := by field_simp; ring
      have hl : (1 / (18 * μ)) * C_tw ^ 2 * E ≤ (1 / (9 * μ)) * C_tw ^ 2 * E := by
        have hdiff : (1 / (9 * μ)) * C_tw ^ 2 * E - (1 / (18 * μ)) * C_tw ^ 2 * E =
            (1 / (18 * μ)) * (C_tw ^ 2 * E) := by field_simp; ring
        have hdiff_nn : 0 ≤ (1 / (18 * μ)) * (C_tw ^ 2 * E) := by positivity
        linarith only [hdiff, hdiff_nn]
      linarith only [hs, heq, hl]
    linarith only [hm, hsum, hy1, hy2, hq1, hq2]
  have hcomb : (h ^ 2 / 2) * (gridInner h (advectionPsi h WAvg eAvg) dt_e +
        gridInner h (advectionPsi h ρ_f_avg UAvg) dt_e -
        gridInner h (advectionPsi h ρ_f_avg eAvg) dt_e) ≤
      (h ^ 2 / 2) * |gridInner h (advectionPsi h WAvg eAvg) dt_e| +
        (h ^ 2 / 2) * |gridInner h (advectionPsi h ρ_f_avg UAvg) dt_e| +
        (h ^ 2 / 2) * |gridInner h (advectionPsi h ρ_f_avg eAvg) dt_e| := by
    have hnn : 0 ≤ h ^ 2 / 2 := by positivity
    have h1 := le_abs_self (gridInner h (advectionPsi h WAvg eAvg) dt_e)
    have h2 := le_abs_self (gridInner h (advectionPsi h ρ_f_avg UAvg) dt_e)
    have h3 := neg_le_abs (gridInner h (advectionPsi h ρ_f_avg eAvg) dt_e)
    linarith only [mul_le_mul_of_nonneg_left (by linarith only [h1, h2, h3] :
      gridInner h (advectionPsi h WAvg eAvg) dt_e +
        gridInner h (advectionPsi h ρ_f_avg UAvg) dt_e -
        gridInner h (advectionPsi h ρ_f_avg eAvg) dt_e ≤
      |gridInner h (advectionPsi h WAvg eAvg) dt_e| +
        |gridInner h (advectionPsi h ρ_f_avg UAvg) dt_e| +
        |gridInner h (advectionPsi h ρ_f_avg eAvg) dt_e|) hnn]
  linarith only [hcomb, h1_c, h2_c, h3_c]

private lemma step3_mu_and_linear_bound {μ lam L : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
    (hL : 0 < L) {M : ℕ} [NeZero M] (eAvg ρAvg dt_e dt_ρ QAvg dt_Q Rk : ZMod M → ℝ)
    (hdt_aux : ∀ p : ZMod M, dt_ρ p = secondDiffX (spatialStep L M) dt_e p -
      (spatialStep L M ^ 2 / 12) * secondDiffX (spatialStep L M) dt_ρ p + dt_Q p) :
    let h := spatialStep L M
    let E := fullErrorEnergy h eAvg ρAvg
    μ * gridInner h dt_ρ dt_e + lam * gridInner h eAvg dt_e +
        lam * (h ^ 2 / 12) * gridInner h ρAvg dt_Q +
        lam * gridInner h QAvg dt_e + gridInner h Rk dt_e -
        gridInner h (centerDiffX h eAvg) dt_e +
        (h ^ 2 / 6) * gridInner h (centerDiffX h ρAvg) dt_e ≤
      (3 / 8 : ℝ) * gridL2Norm h dt_e ^ 2 - (μ / 2) * gridH1Seminorm h dt_e ^ 2 +
        (13 + 4 * lam ^ 2) * E +
        (μ * L ^ 2 / 32 + 4 * μ ^ 2 + L ^ 2 * lam ^ 2 / 32) * gridL2Norm h dt_Q ^ 2 +
        4 * lam ^ 2 * gridL2Norm h QAvg ^ 2 + 4 * gridL2Norm h Rk ^ 2 := by
  intro h E
  have hh := spatialStep_pos hL M
  have hh_le := spatialStep_le_length hL M
  have hh2_le : h ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hh.le hh_le 2
  obtain ⟨hl2_sq, hh1_sq, hhr_sq⟩ := step3_fullErrorEnergy_norms_le hh eAvg ρAvg
  have hdt_in := gridInner_le_of_compactAux hh hdt_aux
  have h_mu : μ * gridInner h dt_ρ dt_e ≤
      (1 / 16 : ℝ) * gridL2Norm h dt_e ^ 2 - (μ / 2) * gridH1Seminorm h dt_e ^ 2 +
        (μ * L ^ 2 / 32 + 4 * μ ^ 2) * gridL2Norm h dt_Q ^ 2 := by
    have hy1 := young_abs_gridInner_le hh.le (2 / 3 : ℝ) (by norm_num) dt_ρ dt_Q
    have hy2 := young_abs_gridInner_le hh.le (1 / 16 : ℝ) (by norm_num) dt_e (μ • dt_Q)
    rw [gridL2Norm_smul, abs_of_pos hμ, mul_pow, gridInner_smul_right, abs_mul,
      abs_of_pos hμ, gridInner_comm h dt_e dt_Q] at hy2
    have h_abs1 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hy1)
      (by positivity : 0 ≤ μ * h ^ 2 / 12)
    have h_abs2 := (mul_le_mul_of_nonneg_left (le_abs_self (gridInner h dt_Q dt_e)) hμ.le).trans hy2
    have h_h2 : (μ * h ^ 2 / 32) * gridL2Norm h dt_Q ^ 2 ≤
        (μ * L ^ 2 / 32) * gridL2Norm h dt_Q ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith only [hμ.le, hh2_le]) (sq_nonneg _)
    have h_drop : -(μ / 2) * gridH1Seminorm h dt_e ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith only [hμ]) (sq_nonneg _)
    have h_in_mul := mul_le_mul_of_nonneg_left hdt_in hμ.le
    linarith only [h_in_mul, h_abs1, h_abs2, h_h2, h_drop]
  have he_y : lam * gridInner h eAvg dt_e ≤
      (1 / 16 : ℝ) * gridL2Norm h dt_e ^ 2 + 4 * lam ^ 2 * E := by
    have hy := young_abs_gridInner_le hh.le (1 / 16 : ℝ) (by norm_num) dt_e (lam • eAvg)
    rw [gridL2Norm_smul, abs_of_pos hlam, mul_pow, gridInner_smul_right, abs_mul,
      abs_of_pos hlam, gridInner_comm h dt_e eAvg] at hy
    have h1 := (mul_le_mul_of_nonneg_left (le_abs_self (gridInner h eAvg dt_e)) hlam.le).trans hy
    have h2 := mul_le_mul_of_nonneg_left hl2_sq (by positivity : 0 ≤ 4 * lam ^ 2)
    linarith only [h1, h2]
  have hρQ_y : lam * (h ^ 2 / 12) * gridInner h ρAvg dt_Q ≤
      E + (L ^ 2 * lam ^ 2 / 32) * gridL2Norm h dt_Q ^ 2 := by
    have hy := young_abs_gridInner_le hh.le (1 / 18 : ℝ) (by norm_num)
      (h • ρAvg) ((lam * h / 12) • dt_Q)
    rw [gridL2Norm_smul, abs_of_pos hh, gridL2Norm_smul,
      abs_of_nonneg (by positivity : 0 ≤ lam * h / 12), mul_pow, mul_pow,
      gridInner_smul_left, gridInner_smul_right, abs_mul, abs_of_pos hh,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ lam * h / 12)] at hy
    have h1 : (1 / 18 : ℝ) * (h ^ 2 * gridL2Norm h ρAvg ^ 2) ≤ E := by linarith only [hhr_sq]
    have hc : 1 / (4 * (1 / 18 : ℝ)) * (lam * h / 12) ^ 2 ≤ L ^ 2 * lam ^ 2 / 32 :=
      (by ring : 1 / (4 * (1 / 18 : ℝ)) * (lam * h / 12) ^ 2 = (lam ^ 2 / 32) * h ^ 2).trans_le
        ((mul_le_mul_of_nonneg_left hh2_le (by positivity)).trans_eq (by ring))
    have h2 := mul_le_mul_of_nonneg_right hc (sq_nonneg (gridL2Norm h dt_Q))
    have h_abs : lam * (h ^ 2 / 12) * gridInner h ρAvg dt_Q ≤
        h * (lam * h / 12 * |gridInner h ρAvg dt_Q|) :=
      (by ring : lam * (h ^ 2 / 12) * gridInner h ρAvg dt_Q =
        h * (lam * h / 12 * gridInner h ρAvg dt_Q)).le.trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
          hh.le)
    linarith only [hy, h1, h2, h_abs]
  have hQ_y : lam * gridInner h QAvg dt_e ≤
      (1 / 16 : ℝ) * gridL2Norm h dt_e ^ 2 + 4 * lam ^ 2 * gridL2Norm h QAvg ^ 2 := by
    have hy := young_abs_gridInner_le hh.le (1 / 16 : ℝ) (by norm_num) dt_e (lam • QAvg)
    rw [gridL2Norm_smul, abs_of_pos hlam, mul_pow, gridInner_smul_right, abs_mul,
      abs_of_pos hlam, gridInner_comm h dt_e QAvg] at hy
    linarith only [(mul_le_mul_of_nonneg_left (le_abs_self _) hlam.le).trans hy]
  have hR_y : gridInner h Rk dt_e ≤
      (1 / 16 : ℝ) * gridL2Norm h dt_e ^ 2 + 4 * gridL2Norm h Rk ^ 2 := by
    have hy := young_abs_gridInner_le hh.le (1 / 16 : ℝ) (by norm_num) dt_e Rk
    rw [gridInner_comm h dt_e Rk] at hy
    linarith only [(le_abs_self (gridInner h Rk dt_e)).trans hy]
  have hc_e_y : -gridInner h (centerDiffX h eAvg) dt_e ≤
      (1 / 16 : ℝ) * gridL2Norm h dt_e ^ 2 + 4 * E := by
    have hy := young_abs_gridInner_le hh.le (1 / 16 : ℝ) (by norm_num) dt_e (centerDiffX h eAvg)
    rw [gridInner_comm h dt_e (centerDiffX h eAvg)] at hy
    have hcd := pow_le_pow_left₀ (gridL2Norm_nonneg h (centerDiffX h eAvg))
      (gridL2Norm_centerDiffX_le_gridH1Seminorm hh.le eAvg) 2
    linarith only [(neg_le_abs (gridInner h (centerDiffX h eAvg) dt_e)).trans hy, hcd, hh1_sq]
  have hc_ρ_y : (h ^ 2 / 6) * gridInner h (centerDiffX h ρAvg) dt_e ≤
      (1 / 16 : ℝ) * gridL2Norm h dt_e ^ 2 + 8 * E := by
    have hy := young_abs_gridInner_le hh.le (1 / 16 : ℝ) (by norm_num)
      dt_e ((h ^ 2 / 6) • centerDiffX h ρAvg)
    rw [gridL2Norm_smul, abs_of_pos (by positivity : 0 < h ^ 2 / 6), mul_pow,
      gridInner_smul_right, gridInner_comm h dt_e (centerDiffX h ρAvg)] at hy
    have hcd_le : (h ^ 2 / 6) * gridL2Norm h (centerDiffX h ρAvg) ≤
        (1 / 3 : ℝ) * (h * gridL2Norm h ρAvg) := by
      have h1 := (gridL2Norm_centerDiffX_le_gridH1Seminorm hh.le ρAvg).trans
        (gridH1Seminorm_le_two_div_step_gridL2Norm hh ρAvg)
      have hh_ne := hh.ne'
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by field_simp; ring)
    have hcd_sq := pow_le_pow_left₀
      (mul_nonneg (by positivity) (gridL2Norm_nonneg h _)) hcd_le 2
    have h1 := (le_abs_self ((h ^ 2 / 6) * gridInner h (centerDiffX h ρAvg) dt_e)).trans hy
    have h2 : 4 * ((1 / 3 : ℝ) * (h * gridL2Norm h ρAvg)) ^ 2 ≤ 8 * E := by
      rw [mul_pow, ← mul_pow]
      have hm := mul_le_mul_of_nonneg_left hhr_sq (by norm_num : (0 : ℝ) ≤ 4 / 9)
      linarith only [hm]
    linarith only [h1, hcd_sq, h2]
  linarith only [h_mu, he_y, hρQ_y, hQ_y, hR_y, hc_e_y, hc_ρ_y]

private lemma step3_fullErrorEnergy_step {μ lam L τ C₀ C_tu C_tw : ℝ}
    (hμ : 0 < μ) (hlam : 0 < lam) (hL : 0 < L) (hτ : 0 < τ) (hC₀ : 0 ≤ C₀)
    {M N k : ℕ} [NeZero M] (hk : k ∈ Finset.Icc 1 N)
    {e ρ U W u_f w_f e_f ρ_f u_num w_num Q R : ℕ → ZMod M → ℝ}
    (he_sub : ∀ l : ℕ, u_num l = U l - e l) (hw_sub : ∀ l : ℕ, w_num l = W l - ρ l)
    (hef_sub : ∀ l : ℕ, u_f l = U l - e_f l) (hρf_sub : ∀ l : ℕ, w_f l = W l - ρ_f l)
    (hstep_eq : ∀ p : ZMod M,
      timeDiff τ e k p - μ * timeDiff τ ρ k p +
        (advectionPsi (spatialStep L M) (timeAvg U k) (timeAvg U k) p -
          advectionPsi (spatialStep L M) (timeAvg u_f k) (timeAvg u_num k) p) -
        (spatialStep L M ^ 2 / 2) *
          (advectionPsi (spatialStep L M) (timeAvg W k) (timeAvg U k) p -
            advectionPsi (spatialStep L M) (timeAvg w_f k) (timeAvg u_num k) p) +
        centerDiffX (spatialStep L M) (timeAvg e k) p -
        (spatialStep L M ^ 2 / 6) * centerDiffX (spatialStep L M) (timeAvg ρ k) p -
        lam * timeAvg ρ k p = R k p)
    (haux_eq : ∀ n ∈ Finset.Icc 0 N, ∀ p : ZMod M,
      ρ n p = secondDiffX (spatialStep L M) (e n) p -
        (spatialStep L M ^ 2 / 12) * secondDiffX (spatialStep L M) (ρ n) p + Q n p)
    (hU_max : gridMaxNorm (timeAvg U k) ≤ C₀)
    (hdU_max : gridMaxNorm (centerDiffX (spatialStep L M) (timeAvg U k)) ≤ C₀)
    (hUf_max : gridMaxNorm (forwardDiffX (spatialStep L M) (timeAvg U k)) ≤ C₀)
    (hUb_max : gridMaxNorm (backwardDiffX (spatialStep L M) (timeAvg U k)) ≤ C₀)
    (hW_max : gridMaxNorm (timeAvg W k) ≤ C₀)
    (hWf_max : gridMaxNorm (forwardDiffX (spatialStep L M) (timeAvg W k)) ≤ C₀)
    (hWb_max : gridMaxNorm (backwardDiffX (spatialStep L M) (timeAvg W k)) ≤ C₀)
    (hef_max : gridMaxNorm (timeAvg e_f k) ≤ C_tu)
    (hρf_max : spatialStep L M ^ 2 * gridMaxNorm (timeAvg ρ_f k) ≤ C_tw) :
    let h := spatialStep L M
    let R_rate : ℝ := (13 + 4 * lam ^ 2 + 2 * C₀ ^ 2 + L ^ 4 * C₀ ^ 2 / 2 +
      (16 / 9 + 4 / (9 * μ)) * C_tu ^ 2 + (4 / 9 + 1 / (9 * μ)) * C_tw ^ 2) / (2 * lam)
    let C_f : ℝ := (4 / 9 * C₀ ^ 2 + 2 / (9 * μ) * C₀ ^ 2) / lam
    let C_trc : ℝ := (μ * L ^ 2 / 32 + 4 * μ ^ 2 + L ^ 2 * lam ^ 2 / 32 +
      4 * lam ^ 2 + 4) / lam
    (1 / (2 * τ)) *
        (fullErrorEnergy h (e k) (ρ k) - fullErrorEnergy h (e (k - 1)) (ρ (k - 1))) ≤
      R_rate * (fullErrorEnergy h (e k) (ρ k) + fullErrorEnergy h (e (k - 1)) (ρ (k - 1))) +
        C_f * (gridL2Norm h (timeAvg e_f k) ^ 2 + (h ^ 2 * gridL2Norm h (timeAvg ρ_f k)) ^ 2) +
        C_trc * (gridL2Norm h (timeDiff τ Q k) ^ 2 + gridL2Norm h (timeAvg Q k) ^ 2 +
          gridL2Norm h (R k) ^ 2) := by
  intro h R_rate C_f C_trc
  have hh := spatialStep_pos hL M
  set eAvg := timeAvg e k; set ρAvg := timeAvg ρ k
  set dt_e := timeDiff τ e k; set dt_ρ := timeDiff τ ρ k
  set QAvg := timeAvg Q k; set dt_Q := timeDiff τ Q k
  set E := fullErrorEnergy h eAvg ρAvg
  have hu_avg : timeAvg u_num k = timeAvg U k - eAvg := funext fun p ↦ by
    simp [timeAvg_apply, he_sub, eAvg]; ring
  have hw_avg : timeAvg w_num k = timeAvg W k - ρAvg := funext fun p ↦ by
    simp [timeAvg_apply, hw_sub, ρAvg]; ring
  have huf_avg : timeAvg u_f k = timeAvg U k - timeAvg e_f k := funext fun p ↦ by
    simp [timeAvg_apply, hef_sub]; ring
  have hwf_avg : timeAvg w_f k = timeAvg W k - timeAvg ρ_f k := funext fun p ↦ by
    simp [timeAvg_apply, hρf_sub]; ring
  have hres_vec : dt_e - μ • dt_ρ +
      (advectionPsi h (timeAvg U k) (timeAvg U k) -
        advectionPsi h (timeAvg u_f k) (timeAvg U k - eAvg)) -
      (h ^ 2 / 2) • (advectionPsi h (timeAvg W k) (timeAvg U k) -
        advectionPsi h (timeAvg w_f k) (timeAvg U k - eAvg)) +
      centerDiffX h eAvg - (h ^ 2 / 6) • centerDiffX h ρAvg - lam • ρAvg = R k := by
    ext p; rw [← hu_avg]
    simpa only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using hstep_eq p
  have hin_eq : gridL2Norm h dt_e ^ 2 - μ * gridInner h dt_ρ dt_e +
      gridInner h (advectionPsi h (timeAvg U k) (timeAvg U k) -
        advectionPsi h (timeAvg u_f k) (timeAvg U k - eAvg)) dt_e -
      (h ^ 2 / 2) * gridInner h (advectionPsi h (timeAvg W k) (timeAvg U k) -
        advectionPsi h (timeAvg w_f k) (timeAvg U k - eAvg)) dt_e +
      gridInner h (centerDiffX h eAvg) dt_e -
      (h ^ 2 / 6) * gridInner h (centerDiffX h ρAvg) dt_e -
      lam * gridInner h ρAvg dt_e = gridInner h (R k) dt_e := by
    have h0 := congrArg (fun v ↦ gridInner h v dt_e) hres_vec
    rwa [gridInner_sub_left, gridInner_sub_left, gridInner_add_left, gridInner_sub_left,
      gridInner_add_left, gridInner_sub_left, gridInner_smul_left, gridInner_smul_left,
      gridInner_smul_left, gridInner_smul_left, ← gridL2Norm_sq hh.le dt_e] at h0
  have hdt_aux : ∀ p : ZMod M, dt_ρ p = secondDiffX h dt_e p -
      (h ^ 2 / 12) * secondDiffX h dt_ρ p + dt_Q p := fun p ↦ by
    rw [Finset.mem_Icc] at hk
    have h1 := haux_eq k (Finset.mem_Icc.mpr ⟨by omega, hk.2⟩) p
    have h0 := haux_eq (k - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) p
    simp only [dt_ρ, dt_e, dt_Q, timeDiff_apply, secondDiffX_eq_threePoint] at h1 h0 ⊢
    linear_combination (1 / τ) * h1 - (1 / τ) * h0
  have hρ_dt := gridInner_timeAvg_timeDiff_of_compactAux hh hτ.ne' haux_eq hk
  have he_dt : gridInner h eAvg dt_e =
      (1 / (2 * τ)) * (gridL2Norm h (e k) ^ 2 - gridL2Norm h (e (k - 1)) ^ 2) := by
    rw [gridInner_comm, gridInner_timeDiff_timeAvg hh.le hτ.ne' e k]
  have hE_diff : (lam / (2 * τ)) *
      (fullErrorEnergy h (e k) (ρ k) - fullErrorEnergy h (e (k - 1)) (ρ (k - 1))) =
      lam * gridInner h eAvg dt_e - lam * gridInner h ρAvg dt_e +
        lam * (h ^ 2 / 12) * gridInner h ρAvg dt_Q + lam * gridInner h QAvg dt_e := by
    change _ = lam * gridInner h (timeAvg e k) (timeDiff τ e k) -
      lam * gridInner h (timeAvg ρ k) (timeDiff τ e k) +
      lam * (h ^ 2 / 12) * gridInner h (timeAvg ρ k) (timeDiff τ Q k) +
      lam * gridInner h (timeAvg Q k) (timeDiff τ e k)
    simp only [fullErrorEnergy_apply, compactSliceEnergy_apply]; rw [he_dt, hρ_dt]; ring
  have h_ml := step3_mu_and_linear_bound hμ hlam hL eAvg ρAvg dt_e dt_ρ QAvg dt_Q (R k) hdt_aux
  have h_au := step3_advection_u_bound hμ hL hC₀ (eAvg := eAvg) (dt_e := dt_e)
    (ρAvg := ρAvg) huf_avg hU_max hdU_max hUf_max hUb_max hef_max
  have h_aw := step3_advection_w_bound hμ hL hC₀ (eAvg := eAvg) (dt_e := dt_e)
    (ρAvg := ρAvg) hwf_avg hU_max hdU_max hW_max hWf_max hWb_max hρf_max
  have hcf_cmp : ((1 / 9 : ℝ) * C₀ ^ 2 + (1 / (18 * μ)) * C₀ ^ 2) *
      (h ^ 2 * gridL2Norm h (timeAvg ρ_f k)) ^ 2 ≤
      (4 / 9 * C₀ ^ 2 + 2 / (9 * μ) * C₀ ^ 2) *
        (h ^ 2 * gridL2Norm h (timeAvg ρ_f k)) ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hμ_ne := hμ.ne'
    have hdiff : (4 / 9 * C₀ ^ 2 + 2 / (9 * μ) * C₀ ^ 2) -
        ((1 / 9 : ℝ) * C₀ ^ 2 + (1 / (18 * μ)) * C₀ ^ 2) =
        (1 / 3 + 1 / (6 * μ)) * C₀ ^ 2 := by field_simp; ring
    have hnn : 0 ≤ (1 / 3 + 1 / (6 * μ)) * C₀ ^ 2 := by positivity
    linarith only [hdiff, hnn]
  have hlam_E : (lam / (2 * τ)) *
      (fullErrorEnergy h (e k) (ρ k) - fullErrorEnergy h (e (k - 1)) (ρ (k - 1))) ≤
      (13 + 4 * lam ^ 2 + 2 * C₀ ^ 2 + L ^ 4 * C₀ ^ 2 / 2 +
        (16 / 9 + 4 / (9 * μ)) * C_tu ^ 2 + (4 / 9 + 1 / (9 * μ)) * C_tw ^ 2) * E +
        (4 / 9 * C₀ ^ 2 + 2 / (9 * μ) * C₀ ^ 2) *
          (gridL2Norm h (timeAvg e_f k) ^ 2 + (h ^ 2 * gridL2Norm h (timeAvg ρ_f k)) ^ 2) +
        (μ * L ^ 2 / 32 + 4 * μ ^ 2 + L ^ 2 * lam ^ 2 / 32 + 4 * lam ^ 2 + 4) *
          (gridL2Norm h dt_Q ^ 2 + gridL2Norm h QAvg ^ 2 + gridL2Norm h (R k) ^ 2) := by
    have h_l2_drop : (1 / 8 : ℝ) * gridL2Norm h dt_e ^ 2 ≥ 0 := by positivity
    have hd_l2 := sq_nonneg (gridL2Norm h dt_Q)
    have hd_q := sq_nonneg (gridL2Norm h QAvg)
    have hd_r := sq_nonneg (gridL2Norm h (R k))
    have hc_tr1 : μ * L ^ 2 / 32 + 4 * μ ^ 2 + L ^ 2 * lam ^ 2 / 32 ≤
        μ * L ^ 2 / 32 + 4 * μ ^ 2 + L ^ 2 * lam ^ 2 / 32 + 4 * lam ^ 2 + 4 := by
      have hnn : 0 ≤ 4 * lam ^ 2 + 4 := by positivity
      linarith only [hnn]
    have hc_tr2 : 4 * lam ^ 2 ≤
        μ * L ^ 2 / 32 + 4 * μ ^ 2 + L ^ 2 * lam ^ 2 / 32 + 4 * lam ^ 2 + 4 := by
      have hnn : 0 ≤ μ * L ^ 2 / 32 + 4 * μ ^ 2 + L ^ 2 * lam ^ 2 / 32 + 4 := by positivity
      linarith only [hnn]
    have hc_tr3 : (4 : ℝ) ≤
        μ * L ^ 2 / 32 + 4 * μ ^ 2 + L ^ 2 * lam ^ 2 / 32 + 4 * lam ^ 2 + 4 := by
      have hnn : 0 ≤ μ * L ^ 2 / 32 + 4 * μ ^ 2 + L ^ 2 * lam ^ 2 / 32 + 4 * lam ^ 2 := by
        positivity
      linarith only [hnn]
    have h_trc := add_le_add (add_le_add
        (mul_le_mul_of_nonneg_right hc_tr1 hd_l2)
        (mul_le_mul_of_nonneg_right hc_tr2 hd_q))
      (mul_le_mul_of_nonneg_right hc_tr3 hd_r)
    dsimp only at hin_eq hE_diff h_ml h_au h_aw hcf_cmp h_l2_drop h_trc ⊢
    linarith only [hin_eq, hE_diff, h_ml, h_au, h_aw, hcf_cmp, h_l2_drop, h_trc]
  have hE_avg := mul_le_mul_of_nonneg_left
    (by simpa only [E, eAvg, ρAvg] using fullErrorEnergy_avg_le hh e ρ k)
    (by positivity : 0 ≤ 13 + 4 * lam ^ 2 + 2 * C₀ ^ 2 + L ^ 4 * C₀ ^ 2 / 2 +
      (16 / 9 + 4 / (9 * μ)) * C_tu ^ 2 + (4 / 9 + 1 / (9 * μ)) * C_tw ^ 2)
  have hlam_ne := hlam.ne'
  rw [show (1 / (2 * τ)) * (fullErrorEnergy h (e k) (ρ k) -
      fullErrorEnergy h (e (k - 1)) (ρ (k - 1))) =
      ((lam / (2 * τ)) * (fullErrorEnergy h (e k) (ρ k) -
        fullErrorEnergy h (e (k - 1)) (ρ (k - 1)))) / lam by field_simp]
  have h_lam_num : (lam / (2 * τ)) *
      (fullErrorEnergy h (e k) (ρ k) - fullErrorEnergy h (e (k - 1)) (ρ (k - 1))) ≤
      (13 + 4 * lam ^ 2 + 2 * C₀ ^ 2 + L ^ 4 * C₀ ^ 2 / 2 +
        (16 / 9 + 4 / (9 * μ)) * C_tu ^ 2 + (4 / 9 + 1 / (9 * μ)) * C_tw ^ 2) *
          ((1 / 2 : ℝ) * (fullErrorEnergy h (e k) (ρ k) +
            fullErrorEnergy h (e (k - 1)) (ρ (k - 1)))) +
        (4 / 9 * C₀ ^ 2 + 2 / (9 * μ) * C₀ ^ 2) *
          (gridL2Norm h (timeAvg e_f k) ^ 2 + (h ^ 2 * gridL2Norm h (timeAvg ρ_f k)) ^ 2) +
        (μ * L ^ 2 / 32 + 4 * μ ^ 2 + L ^ 2 * lam ^ 2 / 32 + 4 * lam ^ 2 + 4) *
          (gridL2Norm h dt_Q ^ 2 + gridL2Norm h QAvg ^ 2 + gridL2Norm h (R k) ^ 2) := by
    dsimp only [E] at hlam_E hE_avg
    linarith only [hlam_E, hE_avg]
  refine (div_le_div_of_nonneg_right h_lam_num hlam.le).trans_eq ?_
  dsimp [R_rate, C_f, C_trc]; field_simp

/-! ### 4. Theorem 5.3 and Corollary 5.2: Step III fine-grid convergence -/

private lemma gridL2Norm_sq_le_of_max_bd {L B : ℝ} (hL : 0 < L)
    {M : ℕ} [NeZero M] {v : ZMod M → ℝ} (hv : ∀ p : ZMod M, |v p| ≤ B) :
    gridL2Norm (spatialStep L M) v ^ 2 ≤ L * B ^ 2 := by
  have hl := (gridL2Norm_le_sqrt_mul_gridMaxNorm hL v).trans
    (mul_le_mul_of_nonneg_left ((gridMaxNorm_le_iff v).mpr hv) (Real.sqrt_nonneg L))
  have hp := pow_le_pow_left₀ (gridL2Norm_nonneg _ v) hl 2
  rwa [mul_pow, Real.sq_sqrt hL.le] at hp

private lemma step3_op_timeAvg_max_le {M : ℕ} [NeZero M] {C₀ : ℝ}
    (op : (ZMod M → ℝ) → (ZMod M → ℝ))
    (hadd : ∀ a b, op (a + b) = op a + op b) (hsmul : ∀ c : ℝ, ∀ a, op (c • a) = c • op a)
    (v : ℕ → ZMod M → ℝ) (k : ℕ)
    (h1 : gridMaxNorm (op (v k)) ≤ C₀) (h0 : gridMaxNorm (op (v (k - 1))) ≤ C₀) :
    gridMaxNorm (op (timeAvg v k)) ≤ C₀ := by
  have heq : timeAvg v k = (1 / 2 : ℝ) • (v k + v (k - 1)) := funext fun p ↦ by
    simp [timeAvg_apply]
  rw [heq, hsmul, hadd, gridMaxNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith only [gridMaxNorm_add_le (op (v k)) (op (v (k - 1))), h1, h0]

private lemma step3_diff_timeAvg_max_le {h C₀ : ℝ} {M : ℕ} [NeZero M]
    (v : ℕ → ZMod M → ℝ) (k : ℕ)
    (h1 : gridMaxNorm (centerDiffX h (v k)) ≤ C₀ ∧
      gridMaxNorm (backwardDiffX h (v k)) ≤ C₀ ∧
      gridMaxNorm (forwardDiffX h (v k)) ≤ C₀)
    (h0 : gridMaxNorm (centerDiffX h (v (k - 1))) ≤ C₀ ∧
      gridMaxNorm (backwardDiffX h (v (k - 1))) ≤ C₀ ∧
      gridMaxNorm (forwardDiffX h (v (k - 1))) ≤ C₀) :
    gridMaxNorm (centerDiffX h (timeAvg v k)) ≤ C₀ ∧
      gridMaxNorm (backwardDiffX h (timeAvg v k)) ≤ C₀ ∧
      gridMaxNorm (forwardDiffX h (timeAvg v k)) ≤ C₀ :=
  ⟨step3_op_timeAvg_max_le (centerDiffX h)
      (fun a b ↦ funext fun p ↦ by simp [centerDiffX_apply]; ring)
      (fun c a ↦ funext fun p ↦ by simp [centerDiffX_apply]; ring) v k h1.1 h0.1,
    step3_op_timeAvg_max_le (backwardDiffX h)
      (fun a b ↦ funext fun p ↦ by simp [backwardDiffX_apply]; ring)
      (fun c a ↦ funext fun p ↦ by simp [backwardDiffX_apply]; ring) v k h1.2.1 h0.2.1,
    step3_op_timeAvg_max_le (forwardDiffX h)
      (fun a b ↦ funext fun p ↦ by simp [forwardDiffX_apply]; ring)
      (fun c a ↦ funext fun p ↦ by simp [forwardDiffX_apply]; ring) v k h1.2.2 h0.2.2⟩

/-- Full-energy convergence of the Step III linearized compact difference scheme: there exist
constants `R₃, C > 0` independent of `a`, `M`, `N_c`, and `β_τ` such that whenever
`2 * R₃ * τ_f < 1 / 3`, `fullErrorEnergy h (e k) (ρ k) ≤ C ^ 2 * (τ_c^2 + τ_f^2 + h^4)^2`
holds unconditionally for all `0 ≤ k ≤ N_f = β_τ * N_c` without any smallness restriction on
`τ_c^2 + h^4` or `h ≤ 1`. -/
theorem step3_full_convergence {μ lam L T : ℝ}
    (hμ : 0 < μ) (hlam : 0 < lam) (hL : 0 < L) (hT : 0 < T)
    {φ : ℝ → ℝ} {u w : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 7 u)
    (hsys : IsBBMBSystemSolution μ lam L T φ u w) :
    ∃ R₃ C : ℝ, 0 < R₃ ∧ 0 < C ∧
      ∀ (a : ℝ) (M : ℕ) [NeZero M] (N_c β_τ : ℕ), 0 < N_c → 0 < β_τ →
        let τ_c := coarseTimeStep T N_c
        let τ_f := fineTimeStep T N_c β_τ
        let h := spatialStep L M
        2 * R₃ * τ_f < 1 / 3 →
        ∀ {u_c w_c u_f w_f u_num w_num : ℕ → ZMod M → ℝ},
          IsStep1Solution μ lam a L T M N_c φ u_c w_c →
          IsStep2Solution L M N_c β_τ u_c u_f w_f →
          IsStep3Solution μ lam a L T M N_c β_τ φ u_f w_f u_num w_num →
          ∀ k ∈ Finset.Icc 0 (fineGridCount N_c β_τ),
            fullErrorEnergy h (fineErrorU a L T M N_c β_τ u u_num k)
              (fineErrorW a L T M N_c β_τ w w_num k) ≤
              C ^ 2 * (τ_c ^ 2 + τ_f ^ 2 + h ^ 4) ^ 2 := by
  have hsys_src := (isBBMBSystemSolution_def μ lam L T φ u w).mp hsys
  obtain ⟨_, _, _, hinit⟩ := (isBBMBSystemWithSource_iff μ lam L T φ _ u w).mp hsys_src
  obtain ⟨C₀, hC₀_nn, _, hC₀⟩ := exists_uniform_c0_bound hL hT hu hsys_src
  obtain ⟨C_tr, hCtr_pos, hCtr⟩ := exists_truncation_bounds_hom hL hT hu hsys
  obtain ⟨C_ef, C_rf, C_tu, C_tw, hCef, hCrf, hCtu, hCtw, hstep2_bd⟩ :=
    step2_global_bounds hμ hlam hL hT hu hsys
  let R₃ : ℝ := (13 + 4 * lam ^ 2 + 2 * C₀ ^ 2 + L ^ 4 * C₀ ^ 2 / 2 +
    (16 / 9 + 4 / (9 * μ)) * C_tu ^ 2 + (4 / 9 + 1 / (9 * μ)) * C_tw ^ 2) / (2 * lam)
  let C_f : ℝ := (4 / 9 * C₀ ^ 2 + 2 / (9 * μ) * C₀ ^ 2) / lam
  let C_trc : ℝ := (μ * L ^ 2 / 32 + 4 * μ ^ 2 + L ^ 2 * lam ^ 2 / 32 + 4 * lam ^ 2 + 4) / lam
  have hR_pos : 0 < R₃ := by dsimp [R₃]; positivity
  let G0_c : ℝ := (3 / 16 : ℝ) * L ^ 3 * C_tr ^ 2
  let B_f : ℝ := C_f * (C_ef ^ 2 + C_rf ^ 2) + C_trc * (3 * L * C_tr ^ 2)
  let C_raw : ℝ := Real.exp (6 * R₃ * T) * ((3 / 2 : ℝ) * G0_c + B_f / (2 * R₃))
  have hCraw_pos : 0 < C_raw := by dsimp [C_raw, G0_c, B_f, C_f, C_trc]; positivity
  let C : ℝ := Real.sqrt C_raw + 1
  have hC_pos : 0 < C := by dsimp [C]; positivity
  have hCraw_le_Csq : C_raw ≤ C ^ 2 := by
    have hrm : Real.sqrt C_raw ≤ C := by dsimp [C]; linarith only
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg C_raw) hrm 2
    rwa [Real.sq_sqrt hCraw_pos.le] at h2
  refine ⟨R₃, C, hR_pos, hC_pos,
    fun a M _ N_c β_τ hNc hβ hstep u_c w_c u_f w_f u_num w_num hs1 hs2 hs3 k hk ↦ ?_⟩
  let τ_c := coarseTimeStep T N_c
  let τ_f := fineTimeStep T N_c β_τ
  let h := spatialStep L M
  change 2 * R₃ * τ_f < 1 / 3 at hstep
  change fullErrorEnergy h (fineErrorU a L T M N_c β_τ u u_num k)
    (fineErrorW a L T M N_c β_τ w w_num k) ≤ C ^ 2 * (τ_c ^ 2 + τ_f ^ 2 + h ^ 4) ^ 2
  have hh : 0 < h := spatialStep_pos hL M
  have hh_le : h ≤ L := spatialStep_le_length hL M
  have hNf_pos : 0 < fineGridCount N_c β_τ := fineGridCount_apply N_c β_τ ▸ Nat.mul_pos hβ hNc
  have hτ : 0 < τ_f := by
    dsimp [τ_f]; rw [fineTimeStep_apply]; exact div_pos hT (Nat.cast_pos.mpr (Nat.mul_pos hβ hNc))
  have hNfT : (fineGridCount N_c β_τ : ℝ) * τ_f = T := by
    dsimp [τ_f]; rw [fineTimeStep_apply, fineGridCount_apply]; push_cast
    field_simp [Nat.cast_ne_zero.mpr hβ.ne', Nat.cast_ne_zero.mpr hNc.ne']
  set e := fineErrorU a L T M N_c β_τ u u_num
  set ρ := fineErrorW a L T M N_c β_τ w w_num
  set e_f := roughErrorU a L T M N_c β_τ u u_f
  set ρ_f := roughErrorW a L T M N_c β_τ w w_f
  set G : ℕ → ℝ := fun n ↦ fullErrorEnergy h (e n) (ρ n)
  obtain ⟨hR_bd, hQ_bd, hdtQ_bd⟩ := hCtr a M (fineGridCount N_c β_τ) hNf_pos
  have hS_pow : (τ_c ^ 2 + h ^ 4) ^ 2 ≤ (τ_c ^ 2 + τ_f ^ 2 + h ^ 4) ^ 2 ∧
      (τ_f ^ 2 + h ^ 4) ^ 2 ≤ (τ_c ^ 2 + τ_f ^ 2 + h ^ 4) ^ 2 ∧
      h ^ 8 ≤ (τ_c ^ 2 + τ_f ^ 2 + h ^ 4) ^ 2 := by
    have hpow4 : (h ^ 4) ^ 2 = h ^ 8 := by ring
    exact ⟨pow_le_pow_left₀ (by positivity) (by linarith only [sq_nonneg τ_f]) 2,
      pow_le_pow_left₀ (by positivity) (by linarith only [sq_nonneg τ_c]) 2,
      hpow4 ▸ pow_le_pow_left₀ (by positivity)
        (by linarith only [sq_nonneg τ_c, sq_nonneg τ_f]) 2⟩
  have hG0_le : G 0 ≤ G0_c * (τ_c ^ 2 + τ_f ^ 2 + h ^ 4) ^ 2 := by
    have h0_l2 := (fineErrorW_zero_l2_sq_le hL hinit hs3 fun p ↦ by
      simpa [τ_f, fineTimeStep_def] using hQ_bd 0 (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩) p).2
    have he0 : e 0 = 0 := funext fun p ↦ by
      have hnum0 :=
        ((isStep3Solution_iff μ lam a L T M N_c β_τ φ u_f w_f u_num w_num).mp hs3).2.2 p
      simp [e, fineErrorU_apply, sampleSpaceTime_apply, timeNode_apply, hinit, hnum0]
    have he0_l2 : gridL2Norm h (e 0) = 0 := by rw [he0, gridL2Norm_apply, gridInner_apply]; simp
    have he0_h1 : gridH1Seminorm h (e 0) = 0 := by
      rw [he0, gridH1Seminorm_apply, gridH1Inner_apply]; simp [backwardDiffX_apply]
    have hG0_upper : G 0 ≤ (h ^ 2 / 12) * gridL2Norm h (ρ 0) ^ 2 := by
      simp only [G, fullErrorEnergy_apply, compactSliceEnergy_apply, he0_l2, he0_h1]
      linarith only [show 0 ≤ (h ^ 4 / 144) * gridH1Seminorm h (ρ 0) ^ 2 by positivity]
    have hh2_le : h ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hh.le hh_le 2
    have hmul := mul_le_mul_of_nonneg_left h0_l2 (by positivity : 0 ≤ h ^ 2 / 12)
    have hG0_nn : 0 ≤ G0_c := by dsimp [G0_c]; positivity
    calc G 0 ≤ (h ^ 2 / 12) * ((9 / 4 : ℝ) * L * (C_tr * h ^ 4) ^ 2) := hG0_upper.trans hmul
      _ = h ^ 2 * ((3 / 16 : ℝ) * L * C_tr ^ 2 * h ^ 8) := by ring
      _ ≤ L ^ 2 * ((3 / 16 : ℝ) * L * C_tr ^ 2 * h ^ 8) :=
          mul_le_mul_of_nonneg_right hh2_le (by positivity)
      _ = G0_c * h ^ 8 := by dsimp [G0_c]; ring
      _ ≤ G0_c * (τ_c ^ 2 + τ_f ^ 2 + h ^ 4) ^ 2 :=
          mul_le_mul_of_nonneg_left hS_pow.2.2 hG0_nn
  have hk_le := (Finset.mem_Icc.mp hk).2
  have hkT : (k : ℝ) * τ_f ≤ T :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk_le) hτ.le).trans_eq hNfT
  have hstep_le : ∀ n < k, (1 / (2 * τ_f)) * (G (n + 1) - G n) ≤
      R₃ * (G (n + 1) + G n) + B_f * (τ_c ^ 2 + τ_f ^ 2 + h ^ 4) ^ 2 := by
    intro n hnk
    have hn1 : n + 1 ∈ Finset.Icc 1 (fineGridCount N_c β_τ) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hn0_m : n ∈ Finset.Icc 0 (fineGridCount N_c β_τ) :=
      Finset.mem_Icc.mpr ⟨Nat.zero_le n, by omega⟩
    have hn1_m : n + 1 ∈ Finset.Icc 0 (fineGridCount N_c β_τ) :=
      Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
    have ht_mem : ∀ m ≤ fineGridCount N_c β_τ, timeNode τ_f m ∈ Set.Icc 0 T := fun m hm ↦ by
      rw [timeNode_apply]
      exact ⟨by positivity, (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hτ.le).trans_eq hNfT⟩
    have hU0 := hC₀ a τ_f M n (ht_mem n (by omega))
    have hU1 := hC₀ a τ_f M (n + 1) (ht_mem (n + 1) (by omega))
    set U := sampleSpaceTime a L τ_f M u; set W := sampleSpaceTime a L τ_f M w
    have hUd := step3_diff_timeAvg_max_le U (n + 1)
      ⟨hU1.2.2.1, hU1.2.2.2.1, hU1.2.2.2.2.1⟩ ⟨hU0.2.2.1, hU0.2.2.2.1, hU0.2.2.2.2.1⟩
    have hWd := step3_diff_timeAvg_max_le W (n + 1)
      ⟨hU1.2.2.2.2.2.1, hU1.2.2.2.2.2.2.1, hU1.2.2.2.2.2.2.2⟩
      ⟨hU0.2.2.2.2.2.1, hU0.2.2.2.2.2.2.1, hU0.2.2.2.2.2.2.2⟩
    have hs2_1 := hstep2_bd a M N_c β_τ hNc hβ hs1 hs2 (n + 1) hn1_m
    have hs2_0 := hstep2_bd a M N_c β_τ hNc hβ hs1 hs2 n hn0_m
    have hef_avg_max : gridMaxNorm (timeAvg e_f (n + 1)) ≤ C_tu :=
      step3_op_timeAvg_max_le id (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) e_f (n + 1) hs2_1.2.1 hs2_0.2.1
    have hρf_avg_max : h ^ 2 * gridMaxNorm (timeAvg ρ_f (n + 1)) ≤ C_tw := by
      have havg_ρf : timeAvg ρ_f (n + 1) = (1 / 2 : ℝ) • (ρ_f (n + 1) + ρ_f n) := funext fun p ↦ by
        simp [timeAvg_apply]
      rw [havg_ρf, gridMaxNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hm := mul_le_mul_of_nonneg_left (gridMaxNorm_add_le (ρ_f (n + 1)) (ρ_f n)) (sq_nonneg h)
      linarith only [hm, hs2_1.2.2.2, hs2_0.2.2.2]
    have hstep1 := step3_fullErrorEnergy_step hμ hlam hL hτ hC₀_nn hn1
      (e := e) (ρ := ρ) (U := U) (W := W) (u_f := u_f) (w_f := w_f) (e_f := e_f) (ρ_f := ρ_f)
      (u_num := u_num) (w_num := w_num) (Q := truncErrorQ a L τ_f M u w)
      (R := truncErrorRHom μ lam a L τ_f M u w)
      (fun l ↦ funext fun p ↦ by simp [e, U, τ_f])
      (fun l ↦ funext fun p ↦ by simp [ρ, W, τ_f])
      (fun l ↦ funext fun p ↦ by simp [e_f, U, τ_f])
      (fun l ↦ funext fun p ↦ by simp [ρ_f, W, τ_f])
      (step3Error_step_eq hs3 hn1) (fun m hm p ↦ step3Error_aux_eq hs3 hm p)
      (step3_op_timeAvg_max_le id (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) U (n + 1)
        (by simpa [Nat.add_sub_cancel] using hU1.1) (by simpa [Nat.add_sub_cancel] using hU0.1))
      hUd.1 hUd.2.2 hUd.2.1
      (step3_op_timeAvg_max_le id (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) W (n + 1)
        (by simpa [Nat.add_sub_cancel] using hU1.2.1)
        (by simpa [Nat.add_sub_cancel] using hU0.2.1))
      hWd.2.2 hWd.2.1 hef_avg_max hρf_avg_max
    simp only [Nat.add_sub_cancel] at hstep1
    have hef_avg_l2 : gridL2Norm h (timeAvg e_f (n + 1)) ^ 2 ≤
        C_ef ^ 2 * (τ_c ^ 2 + τ_f ^ 2 + h ^ 4) ^ 2 := by
      have h1 : gridL2Norm h (timeAvg e_f (n + 1)) ≤ C_ef * (τ_c ^ 2 + h ^ 4) :=
        timeAvg_norm_le (gridL2Norm h) (gridL2Norm_add_le hh.le) (gridL2Norm_smul h) e_f (n + 1)
          hs2_1.1 (by rw [Nat.add_sub_cancel]; exact hs2_0.1)
      have hp := (pow_le_pow_left₀ (gridL2Norm_nonneg _ _) h1 2).trans_eq (mul_pow _ _ 2)
      exact hp.trans (mul_le_mul_of_nonneg_left hS_pow.1 (sq_nonneg C_ef))
    have hρf_avg_l2 : (h ^ 2 * gridL2Norm h (timeAvg ρ_f (n + 1))) ^ 2 ≤
        C_rf ^ 2 * (τ_c ^ 2 + τ_f ^ 2 + h ^ 4) ^ 2 := by
      have havg_ρf : timeAvg ρ_f (n + 1) = (1 / 2 : ℝ) • (ρ_f (n + 1) + ρ_f n) := funext fun p ↦ by
        simp [timeAvg_apply]
      have h1 : h ^ 2 * gridL2Norm h (timeAvg ρ_f (n + 1)) ≤ C_rf * (τ_c ^ 2 + h ^ 4) := by
        rw [havg_ρf, gridL2Norm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have hm := mul_le_mul_of_nonneg_left
          (gridL2Norm_add_le hh.le (ρ_f (n + 1)) (ρ_f n)) (sq_nonneg h)
        linarith only [hm, hs2_1.2.2.1, hs2_0.2.2.1]
      have hp := (pow_le_pow_left₀ (mul_nonneg (sq_nonneg h) (gridL2Norm_nonneg _ _)) h1 2).trans_eq
        (mul_pow _ _ 2)
      exact hp.trans (mul_le_mul_of_nonneg_left hS_pow.1 (sq_nonneg C_rf))
    have hh4_le : h ^ 4 ≤ τ_c ^ 2 + τ_f ^ 2 + h ^ 4 := by
      linarith only [sq_nonneg τ_c, sq_nonneg τ_f]
    have htf_le : τ_f ^ 2 + h ^ 4 ≤ τ_c ^ 2 + τ_f ^ 2 + h ^ 4 := by linarith only [sq_nonneg τ_c]
    have hB_q : C_tr * h ^ 4 ≤ C_tr * (τ_c ^ 2 + τ_f ^ 2 + h ^ 4) :=
      mul_le_mul_of_nonneg_left hh4_le hCtr_pos.le
    have hB_r : C_tr * (τ_f ^ 2 + h ^ 4) ≤ C_tr * (τ_c ^ 2 + τ_f ^ 2 + h ^ 4) :=
      mul_le_mul_of_nonneg_left htf_le hCtr_pos.le
    have hdtQ_l2 : gridL2Norm h (timeDiff τ_f (truncErrorQ a L τ_f M u w) (n + 1)) ^ 2 ≤
        L * C_tr ^ 2 * (τ_c ^ 2 + τ_f ^ 2 + h ^ 4) ^ 2 := by
      refine (gridL2Norm_sq_le_of_max_bd (B := C_tr * (τ_c ^ 2 + τ_f ^ 2 + h ^ 4)) hL
        fun p ↦ ?_).trans_eq (by ring)
      have hbd : |timeDiff τ_f (truncErrorQ a L τ_f M u w) (n + 1) p| ≤ C_tr * h ^ 4 := by
        simpa only [τ_f, fineTimeStep_def] using hdtQ_bd (n + 1) hn1 p
      exact hbd.trans hB_q
    have hQavg_l2 : gridL2Norm h (timeAvg (truncErrorQ a L τ_f M u w) (n + 1)) ^ 2 ≤
        L * C_tr ^ 2 * (τ_c ^ 2 + τ_f ^ 2 + h ^ 4) ^ 2 := by
      refine (gridL2Norm_sq_le_of_max_bd (B := C_tr * (τ_c ^ 2 + τ_f ^ 2 + h ^ 4)) hL
        fun p ↦ ?_).trans_eq (by ring)
      rw [timeAvg_apply, Nat.add_sub_cancel]
      have ha0 : |truncErrorQ a L τ_f M u w (n + 1) p| ≤ C_tr * h ^ 4 := by
        simpa only [τ_f, fineTimeStep_def] using hQ_bd (n + 1) hn1_m p
      have hb0 : |truncErrorQ a L τ_f M u w n p| ≤ C_tr * h ^ 4 := by
        simpa only [τ_f, fineTimeStep_def] using hQ_bd n hn0_m p
      have ha := ha0.trans hB_q
      have hb := hb0.trans hB_q
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith only [abs_add_le (truncErrorQ a L τ_f M u w (n + 1) p)
        (truncErrorQ a L τ_f M u w n p), ha, hb]
    have hR_l2 : gridL2Norm h (truncErrorRHom μ lam a L τ_f M u w (n + 1)) ^ 2 ≤
        L * C_tr ^ 2 * (τ_c ^ 2 + τ_f ^ 2 + h ^ 4) ^ 2 := by
      refine (gridL2Norm_sq_le_of_max_bd (B := C_tr * (τ_c ^ 2 + τ_f ^ 2 + h ^ 4)) hL
        fun p ↦ ?_).trans_eq (by ring)
      have hbd : |truncErrorRHom μ lam a L τ_f M u w (n + 1) p| ≤ C_tr * (τ_f ^ 2 + h ^ 4) := by
        simpa only [τ_f, fineTimeStep_def] using hR_bd (n + 1) hn1 p
      exact hbd.trans hB_r
    have hCf_nn : 0 ≤ C_f := by dsimp [C_f]; positivity
    have hCtrc_nn : 0 ≤ C_trc := by dsimp [C_trc]; positivity
    have hf_mul := mul_le_mul_of_nonneg_left (add_le_add hef_avg_l2 hρf_avg_l2) hCf_nn
    have htrc_mul := mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add hdtQ_l2 hQavg_l2) hR_l2) hCtrc_nn
    have hB_eq : C_f * (C_ef ^ 2 * (τ_c ^ 2 + τ_f ^ 2 + h ^ 4) ^ 2 +
          C_rf ^ 2 * (τ_c ^ 2 + τ_f ^ 2 + h ^ 4) ^ 2) +
        C_trc * (L * C_tr ^ 2 * (τ_c ^ 2 + τ_f ^ 2 + h ^ 4) ^ 2 +
          L * C_tr ^ 2 * (τ_c ^ 2 + τ_f ^ 2 + h ^ 4) ^ 2 +
          L * C_tr ^ 2 * (τ_c ^ 2 + τ_f ^ 2 + h ^ 4) ^ 2) =
        B_f * (τ_c ^ 2 + τ_f ^ 2 + h ^ 4) ^ 2 := by
      dsimp [B_f]; ring
    dsimp [G, B_f, R₃, C_f, C_trc] at hstep1 hf_mul htrc_mul hB_eq ⊢
    linarith only [hstep1, hf_mul, htrc_mul, hB_eq]
  have hgr := gronwall_crank_nicolson (G := G) hτ hkT hR_pos
    (by dsimp [B_f, C_f, C_trc]; positivity)
    hstep (fun n _ ↦ fullErrorEnergy_nonneg hh (e n) (ρ n)) hstep_le
  have h1 : (3 / 2 : ℝ) * G 0 ≤ (3 / 2 : ℝ) * (G0_c * (τ_c ^ 2 + τ_f ^ 2 + h ^ 4) ^ 2) :=
    mul_le_mul_of_nonneg_left hG0_le (by norm_num)
  have h2 : (3 / 2 : ℝ) * G 0 + B_f * (τ_c ^ 2 + τ_f ^ 2 + h ^ 4) ^ 2 / (2 * R₃) ≤
      ((3 / 2 : ℝ) * G0_c + B_f / (2 * R₃)) * (τ_c ^ 2 + τ_f ^ 2 + h ^ 4) ^ 2 := by
    linarith only [h1, show B_f * (τ_c ^ 2 + τ_f ^ 2 + h ^ 4) ^ 2 / (2 * R₃) =
      (B_f / (2 * R₃)) * (τ_c ^ 2 + τ_f ^ 2 + h ^ 4) ^ 2 by ring]
  have h3 : G k ≤ C_raw * (τ_c ^ 2 + τ_f ^ 2 + h ^ 4) ^ 2 :=
    (hgr.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos (6 * R₃ * T)).le)).trans_eq
      (by dsimp [C_raw]; ring)
  exact h3.trans (mul_le_mul_of_nonneg_right hCraw_le_Csq (sq_nonneg (τ_c ^ 2 + τ_f ^ 2 + h ^ 4)))

/-- Theorem 5.3: fourth-order-in-space, second-order-in-time discrete $H^1$
convergence of Step III (`|e^k|_1 ≤ C * (τ_c^2 + τ_f^2 + h^4)`) under `2 * τ_f * R₃ < 1 / 3`. -/
theorem step3_h1_convergence {μ lam L T : ℝ}
    (hμ : 0 < μ) (hlam : 0 < lam) (hL : 0 < L) (hT : 0 < T)
    {φ : ℝ → ℝ} {u w : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 7 u)
    (hsys : IsBBMBSystemSolution μ lam L T φ u w) :
    ∃ R₃ C : ℝ, 0 < R₃ ∧ 0 < C ∧
      ∀ (a : ℝ) (M : ℕ) [NeZero M] (N_c β_τ : ℕ), 0 < N_c → 0 < β_τ →
        2 * R₃ * fineTimeStep T N_c β_τ < 1 / 3 →
        ∀ {u_c w_c u_f w_f u_num w_num : ℕ → ZMod M → ℝ},
          IsStep1Solution μ lam a L T M N_c φ u_c w_c →
          IsStep2Solution L M N_c β_τ u_c u_f w_f →
          IsStep3Solution μ lam a L T M N_c β_τ φ u_f w_f u_num w_num →
          ∀ k ∈ Finset.Icc 0 (fineGridCount N_c β_τ),
            gridH1Seminorm (spatialStep L M) (fineErrorU a L T M N_c β_τ u u_num k) ≤
              C * (coarseTimeStep T N_c ^ 2 + fineTimeStep T N_c β_τ ^ 2 +
                spatialStep L M ^ 4) := by
  obtain ⟨R₃, C, hR₃, hC, hbd⟩ := step3_full_convergence hμ hlam hL hT hu hsys
  refine ⟨R₃, C, hR₃, hC, fun a M _ N_c β_τ hNc hβ hstep u_c w_c u_f w_f u_num w_num
      hs1 hs2 hs3 k hk ↦ ?_⟩
  have hh1 := (step3_fullErrorEnergy_norms_le (spatialStep_pos hL M)
    (fineErrorU a L T M N_c β_τ u u_num k) (fineErrorW a L T M N_c β_τ w w_num k)).2.1
  have hsq := (hh1.trans (hbd a M N_c β_τ hNc hβ hstep hs1 hs2 hs3 k hk)).trans_eq
    (mul_pow _ _ 2).symm
  exact Real.le_sqrt_of_sq_le hsq |>.trans_eq (Real.sqrt_sq (by positivity))

/-- Unconditional discrete $L^2$ and $L^\infty$ convergence of Step III on the fine grid derived
from `fullErrorEnergy` without assuming zero spatial mean on the error. -/
theorem step3_l2_max_convergence {μ lam L T : ℝ}
    (hμ : 0 < μ) (hlam : 0 < lam) (hL : 0 < L) (hT : 0 < T)
    {φ : ℝ → ℝ} {u w : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 7 u)
    (hsys : IsBBMBSystemSolution μ lam L T φ u w) :
    ∃ R₃ C : ℝ, 0 < R₃ ∧ 0 < C ∧
      ∀ (a : ℝ) (M : ℕ) [NeZero M] (N_c β_τ : ℕ), 0 < N_c → 0 < β_τ →
        2 * R₃ * fineTimeStep T N_c β_τ < 1 / 3 →
        ∀ {u_c w_c u_f w_f u_num w_num : ℕ → ZMod M → ℝ},
          IsStep1Solution μ lam a L T M N_c φ u_c w_c →
          IsStep2Solution L M N_c β_τ u_c u_f w_f →
          IsStep3Solution μ lam a L T M N_c β_τ φ u_f w_f u_num w_num →
          ∀ k ∈ Finset.Icc 0 (fineGridCount N_c β_τ),
            gridL2Norm (spatialStep L M) (fineErrorU a L T M N_c β_τ u u_num k) ≤
                C * (coarseTimeStep T N_c ^ 2 + fineTimeStep T N_c β_τ ^ 2 +
                  spatialStep L M ^ 4) ∧
              gridMaxNorm (fineErrorU a L T M N_c β_τ u u_num k) ≤
                C * (coarseTimeStep T N_c ^ 2 + fineTimeStep T N_c β_τ ^ 2 +
                  spatialStep L M ^ 4) := by
  obtain ⟨R₃, C₀, hR₃, hC₀, hbd⟩ := step3_full_convergence hμ hlam hL hT hu hsys
  let S_sob : ℝ := 1 / Real.sqrt L + Real.sqrt L / 2
  let C : ℝ := max C₀ (S_sob * C₀)
  refine ⟨R₃, C, hR₃, lt_of_lt_of_le hC₀ (le_max_left _ _),
    fun a M _ N_c β_τ hNc hβ hstep u_c w_c u_f w_f u_num w_num hs1 hs2 hs3 k hk ↦ ?_⟩
  set τ_c := coarseTimeStep T N_c
  set τ_f := fineTimeStep T N_c β_τ
  set h := spatialStep L M
  obtain ⟨hl2_sq, hh1_sq, _⟩ := step3_fullErrorEnergy_norms_le (spatialStep_pos hL M)
    (fineErrorU a L T M N_c β_τ u u_num k) (fineErrorW a L T M N_c β_τ w w_num k)
  have hE := hbd a M N_c β_τ hNc hβ hstep hs1 hs2 hs3 k hk
  have hl2 : gridL2Norm h (fineErrorU a L T M N_c β_τ u u_num k) ≤
      C₀ * (τ_c ^ 2 + τ_f ^ 2 + h ^ 4) :=
    (Real.le_sqrt_of_sq_le (hl2_sq.trans hE)).trans_eq
      (by rw [← mul_pow, Real.sqrt_sq (by positivity)])
  have hh1 : gridH1Seminorm h (fineErrorU a L T M N_c β_τ u u_num k) ≤
      C₀ * (τ_c ^ 2 + τ_f ^ 2 + h ^ 4) :=
    (Real.le_sqrt_of_sq_le (hh1_sq.trans hE)).trans_eq
      (by rw [← mul_pow, Real.sqrt_sq (by positivity)])
  refine ⟨hl2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)), ?_⟩
  have hsob := gridMaxNorm_le_l2_add_h1 hL (fineErrorU a L T M N_c β_τ u u_num k)
  have h1 := mul_le_mul_of_nonneg_left hl2 (by positivity : 0 ≤ 1 / Real.sqrt L)
  have h2 := mul_le_mul_of_nonneg_left hh1 (by positivity : 0 ≤ Real.sqrt L / 2)
  have h3 : S_sob * C₀ * (τ_c ^ 2 + τ_f ^ 2 + h ^ 4) ≤ C * (τ_c ^ 2 + τ_f ^ 2 + h ^ 4) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  dsimp [S_sob] at h3; linarith only [hsob, h1, h2, h3]

/-- Corollary 5.2: sharp periodic Poincaré-Sobolev
$L^2$ and $L^\infty$ bounds for zero-mean fine-grid errors. -/
theorem step3_l2_max_of_sum_eq_zero {L C τ_c τ_f : ℝ} (hL : 0 < L) {M : ℕ} [NeZero M]
    {e : ZMod M → ℝ} (hsum : ∑ p : ZMod M, e p = 0)
    (hh1 : gridH1Seminorm (spatialStep L M) e ≤ C * (τ_c ^ 2 + τ_f ^ 2 + spatialStep L M ^ 4)) :
    gridL2Norm (spatialStep L M) e ≤
        (L * C / Real.sqrt 6) * (τ_c ^ 2 + τ_f ^ 2 + spatialStep L M ^ 4) ∧
      gridMaxNorm e ≤
        (C * Real.sqrt L / 2) * (τ_c ^ 2 + τ_f ^ 2 + spatialStep L M ^ 4) :=
  ⟨((gridL2Norm_le_of_sum_eq_zero hL hsum).trans
    (mul_le_mul_of_nonneg_left hh1 (by positivity))).trans_eq (by ring),
    ((gridMaxNorm_le_of_sum_eq_zero hL hsum).trans
      (mul_le_mul_of_nonneg_left hh1 (by positivity))).trans_eq (by ring)⟩

/-! ### 5. Section 6 unknown-solution refinement metrics and fixed-point iteration -/

/-- Node-doubling map `ZMod M → ZMod (2 * M)` corresponding to spatial refinement `h ↦ h / 2`,
mapping `1 ≤ p ≤ M` to `2p`. -/
def doubleSpatialIndex {M : ℕ} (p : ZMod M) : ZMod (2 * M) :=
  (2 * p.val : ℕ)

theorem doubleSpatialIndex_def (M : ℕ) :
    doubleSpatialIndex (M := M) = fun p : ZMod M ↦ ((2 * p.val : ℕ) : ZMod (2 * M)) := by rfl

@[simp]
theorem doubleSpatialIndex_apply {M : ℕ} (p : ZMod M) :
    doubleSpatialIndex p = ((2 * p.val : ℕ) : ZMod (2 * M)) := by rfl

/-- Temporal-refinement maximum-norm difference `Error_{\infty,t}^{\star}(\tau_f, h)` between
the coarse-time solution `u(τ_f, h)` at step `k` and the half-time-step solution `u(τ_f / 2, h)`
at step `2k` (`V2.tex:1199`). -/
noncomputable def maxTimeRefinementError {M : ℕ} [NeZero M] (N_f : ℕ)
    (uCoarseTime uFineTime : ℕ → ZMod M → ℝ) : ℝ :=
  (Finset.Icc 0 N_f).sup' (Finset.nonempty_Icc.mpr (Nat.zero_le N_f))
    (fun k ↦ gridMaxNorm (fun p ↦ uCoarseTime k p - uFineTime (2 * k) p))

theorem maxTimeRefinementError_def (M : ℕ) [NeZero M] (N_f : ℕ) :
    maxTimeRefinementError (M := M) N_f =
      fun uCoarseTime uFineTime ↦
        (Finset.Icc 0 N_f).sup' (Finset.nonempty_Icc.mpr (Nat.zero_le N_f))
          (fun k ↦ gridMaxNorm (fun p ↦ uCoarseTime k p - uFineTime (2 * k) p)) := by rfl

@[simp]
theorem maxTimeRefinementError_apply {M : ℕ} [NeZero M] (N_f : ℕ)
    (uCoarseTime uFineTime : ℕ → ZMod M → ℝ) :
    maxTimeRefinementError N_f uCoarseTime uFineTime =
      (Finset.Icc 0 N_f).sup' (Finset.nonempty_Icc.mpr (Nat.zero_le N_f))
        (fun k ↦ gridMaxNorm (fun p ↦ uCoarseTime k p - uFineTime (2 * k) p)) := by rfl

/-- Spatial-refinement maximum-norm difference `Error_{\infty,s}^{\star}(\tau_f, h)` between
`u_p^k(τ_f, h)` and `u_{2p}^k(τ_f, h / 2)` (`V2.tex:1200`). -/
noncomputable def maxSpaceRefinementError {M : ℕ} [NeZero M] (N_f : ℕ)
    (uCoarseSpace : ℕ → ZMod M → ℝ) (uFineSpace : ℕ → ZMod (2 * M) → ℝ) : ℝ :=
  (Finset.Icc 0 N_f).sup' (Finset.nonempty_Icc.mpr (Nat.zero_le N_f))
    (fun k ↦ gridMaxNorm (fun p ↦ uCoarseSpace k p - uFineSpace k (doubleSpatialIndex p)))

theorem maxSpaceRefinementError_def (M : ℕ) [NeZero M] (N_f : ℕ) :
    maxSpaceRefinementError (M := M) N_f =
      fun uCoarseSpace uFineSpace ↦
        (Finset.Icc 0 N_f).sup' (Finset.nonempty_Icc.mpr (Nat.zero_le N_f))
          (fun k ↦ gridMaxNorm (fun p ↦ uCoarseSpace k p - uFineSpace k (doubleSpatialIndex p))) :=
  by rfl

@[simp]
theorem maxSpaceRefinementError_apply {M : ℕ} [NeZero M] (N_f : ℕ)
    (uCoarseSpace : ℕ → ZMod M → ℝ) (uFineSpace : ℕ → ZMod (2 * M) → ℝ) :
    maxSpaceRefinementError N_f uCoarseSpace uFineSpace =
      (Finset.Icc 0 N_f).sup' (Finset.nonempty_Icc.mpr (Nat.zero_le N_f))
        (fun k ↦ gridMaxNorm (fun p ↦ uCoarseSpace k p - uFineSpace k (doubleSpatialIndex p))) :=
  by rfl

/-- Pointwise bilinear midpoint identity used in the Section 6 fixed-point iteration
(`V2.tex:1213-1214`):
`(1/4) * (Ψ(a₁, b₁) + Ψ(a₁, b₀) + Ψ(a₀, b₁) + Ψ(a₀, b₀)) = Ψ((a₁ + a₀)/2, (b₁ + b₀)/2)`. -/
theorem quarter_sum_advectionPsi_eq (h : ℝ) {M : ℕ} (a₁ a₀ b₁ b₀ : ZMod M → ℝ) (p : ZMod M) :
    (1 / 4 : ℝ) * (advectionPsi h a₁ b₁ p + advectionPsi h a₁ b₀ p +
        advectionPsi h a₀ b₁ p + advectionPsi h a₀ b₀ p) =
      advectionPsi h (fun q ↦ (1 / 2 : ℝ) * (a₁ q + a₀ q))
        (fun q ↦ (1 / 2 : ℝ) * (b₁ q + b₀ q)) p := by
  simp only [advectionPsi_apply, centerDiffX_apply]; ring

/-- Fixed-point linear update relation (`V2.tex:1211-1215`) at time step `l`, advancing
iterate `u_cur` (`u^{l, m}`) to `u_next` (`u^{l, m+1}`) from previous level `(u_prev, w_prev)`,
with `w_next = compactSecondDiff L hL M u_next`, `w_prev = compactSecondDiff L hL M u_prev`. -/
def IsNCDFixedPointStep (μ lam L τ : ℝ) (hL : 0 < L) {M : ℕ} [NeZero M]
    (u_prev u_cur u_next : ZMod M → ℝ) : Prop :=
  let h := spatialStep L M
  let w_prev := compactSecondDiff L hL M u_prev
  let w_next := compactSecondDiff L hL M u_next
  ∀ p : ZMod M,
    (1 / τ) * (u_next p - u_prev p) - (μ / τ) * (w_next p - w_prev p) +
      (1 / 4 : ℝ) * (advectionPsi h u_next u_cur p + advectionPsi h u_next u_prev p +
        advectionPsi h u_prev u_next p + advectionPsi h u_prev u_prev p) -
      (h ^ 2 / 8 : ℝ) * (advectionPsi h w_next u_cur p + advectionPsi h w_next u_prev p +
        advectionPsi h w_prev u_next p + advectionPsi h w_prev u_prev p) +
      (1 / 2 : ℝ) * (centerDiffX h u_next p + centerDiffX h u_prev p) -
      (h ^ 2 / 12 : ℝ) * (centerDiffX h w_next p + centerDiffX h w_prev p) -
      (lam / 2 : ℝ) * (w_next p + w_prev p) = 0

theorem isNCDFixedPointStep_def (μ lam L τ : ℝ) (hL : 0 < L) {M : ℕ} [NeZero M]
    (u_prev u_cur u_next : ZMod M → ℝ) :
    IsNCDFixedPointStep μ lam L τ hL u_prev u_cur u_next =
      (∀ p : ZMod M,
        (1 / τ) * (u_next p - u_prev p) -
          (μ / τ) * (compactSecondDiff L hL M u_next p - compactSecondDiff L hL M u_prev p) +
          (1 / 4 : ℝ) *
            (advectionPsi (spatialStep L M) u_next u_cur p +
              advectionPsi (spatialStep L M) u_next u_prev p +
              advectionPsi (spatialStep L M) u_prev u_next p +
              advectionPsi (spatialStep L M) u_prev u_prev p) -
          (spatialStep L M ^ 2 / 8 : ℝ) *
            (advectionPsi (spatialStep L M) (compactSecondDiff L hL M u_next) u_cur p +
              advectionPsi (spatialStep L M) (compactSecondDiff L hL M u_next) u_prev p +
              advectionPsi (spatialStep L M) (compactSecondDiff L hL M u_prev) u_next p +
              advectionPsi (spatialStep L M) (compactSecondDiff L hL M u_prev) u_prev p) +
          (1 / 2 : ℝ) *
            (centerDiffX (spatialStep L M) u_next p + centerDiffX (spatialStep L M) u_prev p) -
          (spatialStep L M ^ 2 / 12 : ℝ) *
            (centerDiffX (spatialStep L M) (compactSecondDiff L hL M u_next) p +
              centerDiffX (spatialStep L M) (compactSecondDiff L hL M u_prev) p) -
          (lam / 2 : ℝ) *
            (compactSecondDiff L hL M u_next p + compactSecondDiff L hL M u_prev p) = 0) :=
  by rfl

@[simp]
theorem isNCDFixedPointStep_iff (μ lam L τ : ℝ) (hL : 0 < L) {M : ℕ} [NeZero M]
    (u_prev u_cur u_next : ZMod M → ℝ) :
    IsNCDFixedPointStep μ lam L τ hL u_prev u_cur u_next ↔
      ∀ p : ZMod M,
        (1 / τ) * (u_next p - u_prev p) -
          (μ / τ) * (compactSecondDiff L hL M u_next p - compactSecondDiff L hL M u_prev p) +
          (1 / 4 : ℝ) *
            (advectionPsi (spatialStep L M) u_next u_cur p +
              advectionPsi (spatialStep L M) u_next u_prev p +
              advectionPsi (spatialStep L M) u_prev u_next p +
              advectionPsi (spatialStep L M) u_prev u_prev p) -
          (spatialStep L M ^ 2 / 8 : ℝ) *
            (advectionPsi (spatialStep L M) (compactSecondDiff L hL M u_next) u_cur p +
              advectionPsi (spatialStep L M) (compactSecondDiff L hL M u_next) u_prev p +
              advectionPsi (spatialStep L M) (compactSecondDiff L hL M u_prev) u_next p +
              advectionPsi (spatialStep L M) (compactSecondDiff L hL M u_prev) u_prev p) +
          (1 / 2 : ℝ) *
            (centerDiffX (spatialStep L M) u_next p + centerDiffX (spatialStep L M) u_prev p) -
          (spatialStep L M ^ 2 / 12 : ℝ) *
            (centerDiffX (spatialStep L M) (compactSecondDiff L hL M u_next) p +
              centerDiffX (spatialStep L M) (compactSecondDiff L hL M u_prev) p) -
          (lam / 2 : ℝ) *
            (compactSecondDiff L hL M u_next p + compactSecondDiff L hL M u_prev p) = 0 :=
  by rfl

/-- Fixed-point correspondence: `u_next` satisfies `IsNCDFixedPointStep` with `u_cur = u_next`
if and only if the two-level step `(u_prev, u_next)` with resolved `compactSecondDiff` auxiliary
values makes `ncdStepResidual` vanish identically (`V2.tex:1209-1216`). -/
theorem isNCDFixedPointStep_self_iff (μ lam L τ : ℝ) (hL : 0 < L) {M : ℕ} [NeZero M]
    (u_prev u_next : ZMod M → ℝ) :
    IsNCDFixedPointStep μ lam L τ hL u_prev u_next u_next ↔
      ∀ p : ZMod M,
        ncdStepResidual μ lam (spatialStep L M) τ
          (fun l ↦ if l = 0 then u_prev else u_next)
          (fun l ↦ compactSecondDiff L hL M (if l = 0 then u_prev else u_next)) 1 p = 0 := by
  rw [isNCDFixedPointStep_iff]
  refine forall_congr' fun p ↦ ?_
  have h1 := quarter_sum_advectionPsi_eq (spatialStep L M) u_next u_prev u_next u_prev p
  have h2 := quarter_sum_advectionPsi_eq (spatialStep L M)
    (compactSecondDiff L hL M u_next) (compactSecondDiff L hL M u_prev) u_next u_prev p
  rw [ncdStepResidual_apply, timeDiff_apply, timeDiff_apply]
  have hta_u : timeAvg (fun l ↦ if l = 0 then u_prev else u_next) 1 =
      fun q ↦ (1 / 2 : ℝ) * (u_next q + u_prev q) := funext fun q ↦ by simp [timeAvg_apply]
  have hta_w : timeAvg (fun l ↦ compactSecondDiff L hL M (if l = 0 then u_prev else u_next)) 1 =
      fun q ↦ (1 / 2 : ℝ) * (compactSecondDiff L hL M u_next q +
        compactSecondDiff L hL M u_prev q) := funext fun q ↦ by simp [timeAvg_apply]
  rw [hta_u, hta_w]
  have hc_u : centerDiffX (spatialStep L M) (fun q ↦ (1 / 2 : ℝ) * (u_next q + u_prev q)) p =
      (1 / 2 : ℝ) * (centerDiffX (spatialStep L M) u_next p +
        centerDiffX (spatialStep L M) u_prev p) := by
    simp only [centerDiffX_apply]; ring
  have hc_w : centerDiffX (spatialStep L M) (fun q ↦ (1 / 2 : ℝ) *
        (compactSecondDiff L hL M u_next q + compactSecondDiff L hL M u_prev q)) p =
      (1 / 2 : ℝ) * (centerDiffX (spatialStep L M) (compactSecondDiff L hL M u_next) p +
        centerDiffX (spatialStep L M) (compactSecondDiff L hL M u_prev) p) := by
    simp only [centerDiffX_apply]; ring
  simp only [Nat.one_ne_zero, ↓reduceIte, Nat.sub_self]
  rw [h1, hc_u, hc_w, ← h2]
  constructor <;> intro heq <;> linear_combination heq

end Papers.arxiv_2601_00193
