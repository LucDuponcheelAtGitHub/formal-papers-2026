module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zetai Cen, Chenfei Gu, Jin Zhu, Ting Li,
   Yunxiao Chen, Chengchun Shi, "Learning Perturbations to Extrapolate Your LLM",
   arXiv:2605.13284 (v1), https://arxiv.org/abs/2605.13284. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13284.Model
public import Papers.arxiv_2605_13284.FisherConsistency
public import Papers.arxiv_2605_13284.OverparametrizedConsistency
public import Papers.arxiv_2605_13284.ErrataModels
public import Papers.arxiv_2605_13284.GaussianModel
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Real

import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Counterexample to Unguarded Theorem 2 (`thm: consistency_2_rate`) of `arXiv:2605.13284v1`

This module formalizes `erratum_rate_counterexample`, showing on `EuclideanSpace ℝ (Fin 2)` with
`r₀ = 1`, normalized product-Gaussian `ContinuousPerturbModel` (`d = 2, L = 2, K = 1, r = 1`),
and i.i.d. observation process `(gpmP 2, gpmZ 2, gpmMu 2)` satisfying `HasPerturbedDGP` across the
entire stationary set `Γ*` that unguarded Theorem `thm: consistency_2_rate` (Section 3, lines
553–558; proof lines 1644–1711) of Cen et al. (`arXiv:2605.13284v1`) fails even when
`AssCompact`, `AssSmoothJ`, `AssHessian`, Hessian symmetry, alignment `(1 - Q Qᵀ) H(γ*) = 0`, and
constant `H* = !![-1]` all hold: flat directions in `ker Qᵀ` permit a measurable consistent
estimator `γ_hat ∈ Γ` solving `Ψ_n(γ_hat) = 0` with `P(Ψ_n(γ_hat) ≠ 0) → 0` and
`‖Ψ_n(γ_hat)‖ →p 0`, yet on an event of uniform positive probability `η > 0`, `Ψ_n(γ_hat) = 0`
and `√n * d(γ_hat, Γ*) ≥ c * n^(3/8)`, refuting `d(γ_hat, Γ*) = O_P(n⁻¹/² + ‖Ψ_n(γ_hat)‖)`.

## Source correspondence

* `thm: consistency_2_rate` (`arxiv_main.tex:553-558`, `1644-1711`) ↦ refuted by
  `erratum_rate_counterexample` (see `OverparametrizedRate.lean` for the repaired theorem)
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory Topology InnerProductSpace

namespace Papers.arxiv_2605_13284

section RateCounterexample

private def ce1M (θ β : ℝ) : TokenEmb 2 := ![θ - oddBump4 1 β, oddBump4 1 β]

private def ce1Model : ContinuousPerturbModel (EuclideanSpace ℝ (Fin 2)) ℝ ℝ 2 2 1 1 :=
  gaussianPerturbModel ce1M

private def ce1DmVec (γ : EuclideanSpace ℝ (Fin 2)) : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => e₀ - oddBump4Deriv 1 (γ 1) • e₁
  | 1 => oddBump4Deriv 1 (γ 1) • e₁

private lemma ce1_hm_fderiv (γ : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ ce1M (x 0) (x 1) j)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))) (ce1DmVec γ j)) γ := by
  have hp := hasFDerivAt_oddBump4_coord1 (by norm_num : (0 : ℝ) < 1) 0 γ
  have hp' : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ oddBump4 1 (x 1))
      (oddBump4Deriv 1 (γ 1) • p₁) γ := by
    simpa [zero_add] using hp
  fin_cases j
  · have hp₀ : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) p₀ γ :=
      p₀.hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ (p₀_apply x).symm)
    refine (hp₀.sub hp').congr_fderiv ?_
    change p₀ - oddBump4Deriv 1 (γ 1) • p₁ =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))) (e₀ - oddBump4Deriv 1 (γ 1) • e₁)
    rw [map_sub, map_smul, e₀_def, e₁_def, toDual_toLp2, toDual_toLp2]
    ext v; simp
  · refine hp'.congr_fderiv ?_
    change oddBump4Deriv 1 (γ 1) • p₁ =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))) (oddBump4Deriv 1 (γ 1) • e₁)
    rw [map_smul, e₁_def, toDual_toLp2, zero_smul, one_smul, zero_add]

private lemma ce1_hm_cont (θ : ℝ) (j : Fin 2) : Continuous (fun β : ℝ ↦ ce1M θ β j) := by
  fin_cases j
  · exact continuous_const.sub (continuous_oddBump4 (by norm_num))
  · exact continuous_oddBump4 (by norm_num)

private lemma ce1_sampleScoreDiff_eq (γ : EuclideanSpace ℝ (Fin 2))
    (obs : PerturbTrainingObs 2 2 1 1) :
    sampleScoreDiff ce1Model γ obs = WithLp.toLp 2 ![
      obsD obs 0 - (γ 0 - oddBump4 1 (γ 1)),
      ((γ 0 - 2 * oddBump4 1 (γ 1)) + (obsD obs 1 - obsD obs 0)) * oddBump4Deriv 1 (γ 1)] := by
  rw [ce1Model, gp_sampleScoreDiff_eq ce1_hm_fderiv, Fin.sum_univ_two]
  ext i; fin_cases i
  · simp [ce1M, ce1DmVec, e₀_def, e₁_def]
  · simp [ce1M, ce1DmVec, e₀_def, e₁_def]; ring

private def ce1Psi' (γ : EuclideanSpace ℝ (Fin 2)) (obs : PerturbTrainingObs 2 2 1 1) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let b := oddBump4 1 (γ 1)
  let b' := oddBump4Deriv 1 (γ 1)
  let b'' := oddBump4Deriv2 1 (γ 1)
  let w := (γ 0 - 2 * b) + (obsD obs 1 - obsD obs 0)
  matCLM (-1) b' b' (-2 * b' ^ 2 + w * b'')

private lemma ce1_sampleScoreDiff_hasFDerivAt (γ : EuclideanSpace ℝ (Fin 2))
    (obs : PerturbTrainingObs 2 2 1 1) :
    HasFDerivAt (fun x ↦ sampleScoreDiff ce1Model x obs) (ce1Psi' γ obs) γ := by
  simp_rw [ce1_sampleScoreDiff_eq]
  have hp₀ : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) p₀ γ :=
    p₀.hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ (p₀_apply x).symm)
  have hp : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ oddBump4 1 (x 1))
      (oddBump4Deriv 1 (γ 1) • p₁) γ := by
    simpa [zero_add] using hasFDerivAt_oddBump4_coord1 (by norm_num : (0 : ℝ) < 1) 0 γ
  have hp' : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ oddBump4Deriv 1 (x 1))
      (oddBump4Deriv2 1 (γ 1) • p₁) γ := by
    simpa [zero_add] using hasFDerivAt_oddBump4Deriv_coord1 (by norm_num : (0 : ℝ) < 1) 0 γ
  have hd₀ : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦
      obsD obs 0 - (x 0 - oddBump4 1 (x 1)))
      ((-1 : ℝ) • p₀ + oddBump4Deriv 1 (γ 1) • p₁) γ := by
    refine ((hp₀.sub hp).const_sub (obsD obs 0)).congr_fderiv ?_
    ext v; simp; ring
  have hw : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (x 0 - 2 * oddBump4 1 (x 1)) + (obsD obs 1 - obsD obs 0))
      ((1 : ℝ) • p₀ + (-2 * oddBump4Deriv 1 (γ 1)) • p₁) γ := by
    refine (((hp₀.sub (hp.const_mul 2)).add_const (obsD obs 1 - obsD obs 0))).congr_fderiv ?_
    ext v; simp; ring
  have hd₁ : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ((x 0 - 2 * oddBump4 1 (x 1)) + (obsD obs 1 - obsD obs 0)) * oddBump4Deriv 1 (x 1))
      (oddBump4Deriv 1 (γ 1) • p₀ +
        (-2 * (oddBump4Deriv 1 (γ 1)) ^ 2 +
          ((γ 0 - 2 * oddBump4 1 (γ 1)) + (obsD obs 1 - obsD obs 0)) *
            oddBump4Deriv2 1 (γ 1)) • p₁) γ := by
    refine (hw.mul hp').congr_fderiv ?_
    ext v; simp; ring
  exact hasFDerivAt_vec2 hd₀ hd₁

private lemma ce1_measurable_score (γ : EuclideanSpace ℝ (Fin 2)) :
    Measurable (fun obs ↦ sampleScoreDiff ce1Model γ obs) := by
  have ha := measurable_obsD (d := 2) 0
  have hb := measurable_obsD (d := 2) 1
  rw [show (fun obs ↦ sampleScoreDiff ce1Model γ obs) = fun obs ↦
      (obsD obs 0 - (γ 0 - oddBump4 1 (γ 1))) • e₀ +
      (((γ 0 - 2 * oddBump4 1 (γ 1)) + (obsD obs 1 - obsD obs 0)) *
        oddBump4Deriv 1 (γ 1)) • e₁ from
    funext fun obs ↦ by rw [ce1_sampleScoreDiff_eq, toLp_eq_smul_add]]
  exact ((ha.sub_const _).smul_const e₀).add
    ((((hb.sub ha).const_add _).mul_const _).smul_const e₁)

private lemma ce1_memLp_score (γ : EuclideanSpace ℝ (Fin 2)) :
    MemLp (sampleScoreDiff ce1Model γ) 2 (gpmMu 2) := by
  rw [show sampleScoreDiff ce1Model γ = fun obs ↦
      (obsD obs 0 - (γ 0 - oddBump4 1 (γ 1))) • e₀ +
      (((γ 0 - 2 * oddBump4 1 (γ 1)) + (obsD obs 1 - obsD obs 0)) *
        oddBump4Deriv 1 (γ 1)) • e₁ from
    funext fun obs ↦ by rw [ce1_sampleScoreDiff_eq, toLp_eq_smul_add]]
  exact (memLp_smul_const ((gpm_obsD_memLp 2 0).sub (memLp_const _)) e₀).add
    (memLp_smul_const ((((memLp_const _).add
      ((gpm_obsD_memLp 2 1).sub (gpm_obsD_memLp 2 0))).mul_const _)) e₁)

private lemma ce1_popGrad_eq (γ : EuclideanSpace ℝ (Fin 2)) :
    popGrad ce1Model (gpmMu 2) γ = WithLp.toLp 2 ![
      -(γ 0 - oddBump4 1 (γ 1)),
      (γ 0 - 2 * oddBump4 1 (γ 1)) * oddBump4Deriv 1 (γ 1)] := by
  have h0i : Integrable (fun obs : PerturbTrainingObs 2 2 1 1 ↦ obsD obs 0) (gpmMu 2) :=
    (gpm_obsD_memLp 2 0).integrable one_le_two
  have h1i : Integrable (fun obs : PerturbTrainingObs 2 2 1 1 ↦ obsD obs 1) (gpmMu 2) :=
    (gpm_obsD_memLp 2 1).integrable one_le_two
  have ht0 : Integrable (fun obs ↦ (obsD obs 0 - (γ 0 - oddBump4 1 (γ 1))) • e₀) (gpmMu 2) :=
    (h0i.sub (integrable_const _)).smul_const e₀
  have hdiff : Integrable (fun obs : PerturbTrainingObs 2 2 1 1 ↦ obsD obs 1 - obsD obs 0)
      (gpmMu 2) := h1i.sub h0i
  have ht1 : Integrable (fun obs ↦
      (((γ 0 - 2 * oddBump4 1 (γ 1)) + (obsD obs 1 - obsD obs 0)) *
        oddBump4Deriv 1 (γ 1)) • e₁) (gpmMu 2) :=
    (((integrable_const _).add hdiff).mul_const _).smul_const e₁
  have hidiff : ∫ obs : PerturbTrainingObs 2 2 1 1, (obsD obs 1 - obsD obs 0) ∂(gpmMu 2) = 0 := by
    rw [integral_sub h1i h0i, gpm_integral_obsD_eq_zero 2 1, gpm_integral_obsD_eq_zero 2 0,
      sub_zero]
  rw [popGrad_def]
  simp_rw [ce1_sampleScoreDiff_eq, toLp_eq_smul_add]
  rw [integral_add ht0 ht1, integral_smul_const, integral_smul_const,
    integral_sub h0i (integrable_const _), gpm_integral_obsD_eq_zero 2 0,
    integral_mul_const, integral_add (integrable_const _) hdiff, hidiff]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, zero_sub, add_zero]

private def ce1Eta1 : ℝ := (gaussianReal 0 1).real (Set.Icc (1 / 2) 1)

private lemma ce1Eta1_pos : 0 < ce1Eta1 :=
  TauCeti.Probability.measureReal_gaussianReal_pos 0 one_ne_zero
    (l := ((1 / 2 : ℝ) : EReal)) (r := ((1 : ℝ) : EReal))
    (EReal.coe_lt_coe_iff.mpr (by norm_num))
    fun _ hx ↦ ⟨(EReal.coe_lt_coe_iff.mp hx.1).le, (EReal.coe_lt_coe_iff.mp hx.2).le⟩

private def ce1R0 : ℝ := max 2 (4 / ce1Eta1)

private lemma ce1R0_ge_two : 2 ≤ ce1R0 := le_max_left 2 (4 / ce1Eta1)

private lemma ce1R0_ge_div : 4 / ce1Eta1 ≤ ce1R0 := le_max_right 2 (4 / ce1Eta1)

private def ce1Gamma : Set (EuclideanSpace ℝ (Fin 2)) := boxSet2D 0 (ce1R0 + 2)

private def ce1Gamma0 : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 (ce1R0 + 4)

private lemma ce1_stationarySet_eq :
    stationarySet ce1Model (gpmMu 2) ce1Gamma = segSet2D 0 1 := by
  ext γ; rw [mem_stationarySet_iff, ce1_popGrad_eq, mem_segSet2D_iff]; constructor
  · rintro ⟨_, h0⟩
    have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    have h01 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply] at h00 h01
    have hγ0 : γ 0 = oddBump4 1 (γ 1) := by linarith
    rw [hγ0, show oddBump4 1 (γ 1) - 2 * oddBump4 1 (γ 1) = -oddBump4 1 (γ 1) by ring] at h01
    have hsq : (γ 1) ^ 2 ≤ 1 := by
      rcases mul_eq_zero.mp (by linarith : oddBump4 1 (γ 1) * oddBump4Deriv 1 (γ 1) = 0) with
        hA | hB
      · exact oddBump4_eq_zero_iff.mp hA
      · exact (oddBump4Deriv_eq_zero_iff (by norm_num : (0 : ℝ) < 1)).mp hB
    exact ⟨by rw [hγ0]; exact oddBump4_eq_zero hsq,
      (sq_le_sq_iff_abs (by norm_num : (0 : ℝ) ≤ 1)).mp (by simpa using hsq)⟩
  · rintro ⟨h0, h1⟩
    have hsq : (γ 1) ^ 2 ≤ 1 := by
      simpa using (sq_le_sq_iff_abs (by norm_num : (0 : ℝ) ≤ 1)).mpr h1
    refine ⟨mem_boxSet2D_iff.mpr ⟨by simp [h0]; linarith [ce1R0_ge_two],
      by linarith [ce1R0_ge_two]⟩, ?_⟩
    ext i; fin_cases i <;> simp [h0, oddBump4_eq_zero hsq, oddBump4Deriv_eq_zero hsq]

private lemma ce1_assCompact : AssCompact ce1Model (gpmMu 2) ce1Gamma := by
  rw [assCompact_iff]
  refine ⟨boxSet2D_isCompact 0 (ce1R0 + 2), fun γ hγ ↦ ?_⟩
  rw [ce1_stationarySet_eq, mem_segSet2D_iff] at hγ
  exact mem_interior_boxSet2D (by simp [hγ.1]; linarith [ce1R0_ge_two])
    (by linarith [hγ.2, ce1R0_ge_two])

private lemma ce1_assSmoothJ : AssSmoothJ ce1Model (gpmMu 2) ce1Gamma ce1Gamma0 := by
  let R : ℝ := ce1R0 + 4
  have hR_pos : 0 < R := by dsimp only [R]; linarith [ce1R0_ge_two]
  have hstat_sub : stationarySet ce1Model (gpmMu 2) ce1Gamma ⊆ ce1Gamma0 := fun γ hγ ↦ by
    rw [ce1_stationarySet_eq, mem_segSet2D_iff] at hγ
    rw [ce1Gamma0, Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) hR_pos.le,
      EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, hγ.1]
    have hR6 : 6 ≤ R := by dsimp only [R]; linarith [ce1R0_ge_two]
    nlinarith [sq_abs (γ 1), abs_nonneg (γ 1), hγ.2]
  let c₀ : ℝ := (R + R ^ 8) + (R + 2 * R ^ 8) * (8 * R ^ 7) + 1
  let D : PerturbTrainingObs 2 2 1 1 → ℝ :=
    fun obs ↦ (1 + 8 * R ^ 7) * (|obsD obs 0| + |obsD obs 1|) + c₀
  have hD_int : Integrable D (gpmMu 2) :=
    (((((gpm_obsD_memLp 2 0).integrable one_le_two).norm.add
      ((gpm_obsD_memLp 2 1).integrable one_le_two).norm).const_mul (1 + 8 * R ^ 7)).add
      (integrable_const _))
  let Mₑ : ℝ := ‖clmE 0 0‖ + ‖clmE 0 1‖ + ‖clmE 1 0‖ + ‖clmE 1 1‖
  let C' : ℝ := 1 + 8 * R ^ 7 + 2 * (8 * R ^ 7) ^ 2 + (R + 2 * R ^ 8) * (56 * R ^ 6)
  let D' : PerturbTrainingObs 2 2 1 1 → ℝ :=
    fun obs ↦ (56 * R ^ 6 * (|obsD obs 0| + |obsD obs 1|) + C') * Mₑ
  have hD'_lp : MemLp D' 2 (gpmMu 2) :=
    ((((((gpm_obsD_memLp 2 0).norm.add (gpm_obsD_memLp 2 1).norm).const_mul
      (56 * R ^ 6))).add (memLp_const C')).mul_const Mₑ)
  rw [assSmoothJ_iff]
  refine ⟨Metric.isOpen_ball, hstat_sub, fun obs ↦ (continuous_iff_continuousAt.mpr fun γ ↦
      (ce1_sampleScoreDiff_hasFDerivAt γ obs).continuousAt).continuousOn,
    fun γ _ ↦ ce1_measurable_score γ, ⟨D, hD_int, fun γ hγ obs ↦ ?_⟩,
    fun γ _ ↦ ce1_memLp_score γ, ce1Psi', fun γ _ obs ↦ ce1_sampleScoreDiff_hasFDerivAt γ obs,
    fun obs ↦ ?_, fun γ _ ↦ ?_, ⟨D', hD'_lp, fun γ hγ obs ↦ ?_⟩⟩
  · rw [ce1Gamma, mem_boxSet2D_iff, sub_zero] at hγ
    have hγ0 : |γ 0| ≤ R := hγ.1.trans (by dsimp only [R]; linarith)
    have hγ1 : |γ 1| ≤ R := hγ.2.trans (by dsimp only [R]; linarith)
    obtain ⟨hb, hb', _⟩ := oddBump4_bounds (rSq := 1) (by norm_num) hR_pos.le hγ1
    have hc0 : |obsD obs 0 - (γ 0 - oddBump4 1 (γ 1))| ≤ |obsD obs 0| + (R + R ^ 8) :=
      (abs_sub _ _).trans (add_le_add le_rfl ((abs_sub _ _).trans (add_le_add hγ0 hb)))
    have hw : |(γ 0 - 2 * oddBump4 1 (γ 1)) + (obsD obs 1 - obsD obs 0)| ≤
        R + 2 * R ^ 8 + (|obsD obs 0| + |obsD obs 1|) := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (abs_sub _ _).trans (add_le_add hγ0 ?_)
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
      · exact (abs_sub _ _).trans (by linarith)
    have hc1 : |((γ 0 - 2 * oddBump4 1 (γ 1)) + (obsD obs 1 - obsD obs 0)) *
        oddBump4Deriv 1 (γ 1)| ≤
        8 * R ^ 7 * (|obsD obs 0| + |obsD obs 1|) + (R + 2 * R ^ 8) * (8 * R ^ 7) := by
      rw [abs_mul]
      calc _ ≤ (R + 2 * R ^ 8 + (|obsD obs 0| + |obsD obs 1|)) * (8 * R ^ 7) :=
            mul_le_mul hw hb' (abs_nonneg _) (by positivity)
        _ = 8 * R ^ 7 * (|obsD obs 0| + |obsD obs 1|) + (R + 2 * R ^ 8) * (8 * R ^ 7) := by ring
    rw [ce1_sampleScoreDiff_eq]; refine (norm_toLp2_le _ _).trans ?_
    dsimp only [D, c₀]; linarith [abs_nonneg (obsD obs 1)]
  · have hc0 : Continuous (fun γ : EuclideanSpace ℝ (Fin 2) ↦ γ 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
    have hc1 : Continuous (fun γ : EuclideanSpace ℝ (Fin 2) ↦ γ 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous
    have hb := (continuous_oddBump4 (by norm_num : (0 : ℝ) < 1)).comp hc1
    have hb' := (continuous_oddBump4Deriv (by norm_num : (0 : ℝ) < 1)).comp hc1
    have hb'' := (continuous_oddBump4Deriv2 (by norm_num : (0 : ℝ) < 1)).comp hc1
    have hw : Continuous (fun γ : EuclideanSpace ℝ (Fin 2) ↦
        (γ 0 - 2 * oddBump4 1 (γ 1)) + (obsD obs 1 - obsD obs 0)) :=
      (hc0.sub (continuous_const.mul hb)).add continuous_const
    exact continuousOn_matCLM continuousOn_const hb'.continuousOn hb'.continuousOn
      ((((hb'.pow 2).const_mul (-2)).add (hw.mul hb'')).continuousOn)
  · exact measurable_matCLM measurable_const measurable_const measurable_const
      (measurable_const.add (((measurable_const.add ((measurable_obsD 1).sub
        (measurable_obsD 0))).mul_const _)))
  · have hγ_norm : ‖γ‖ < R := by simpa [ce1Gamma0, Metric.mem_ball, dist_zero_right] using hγ
    have hγ0 : |γ 0| ≤ R := by
      simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le γ 0).trans hγ_norm.le
    have hγ1 : |γ 1| ≤ R := by
      simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le γ 1).trans hγ_norm.le
    obtain ⟨hb, hb', hb''⟩ := oddBump4_bounds (rSq := 1) (by norm_num) hR_pos.le hγ1
    let b := oddBump4 1 (γ 1)
    let b' := oddBump4Deriv 1 (γ 1)
    let b'' := oddBump4Deriv2 1 (γ 1)
    let B : ℝ := 56 * R ^ 6 * (|obsD obs 0| + |obsD obs 1|) + C'
    have ha_nn : 0 ≤ |obsD obs 0| + |obsD obs 1| := by positivity
    have hC'_nn : 0 ≤ C' := by dsimp only [C']; positivity
    have h00 : |(-1 : ℝ)| ≤ B := by
      have hpos : 0 ≤ 56 * R ^ 6 * (|obsD obs 0| + |obsD obs 1|) +
          (8 * R ^ 7 + 2 * (8 * R ^ 7) ^ 2 + (R + 2 * R ^ 8) * (56 * R ^ 6)) := by
        positivity
      rw [abs_neg, abs_one]; dsimp only [B, C']; linarith
    have h01 : |b'| ≤ B := by
      dsimp only [B, C']
      have hpos1 : 0 ≤ 56 * R ^ 6 * (|obsD obs 0| + |obsD obs 1|) := by positivity
      have hpos2 : 0 ≤ 2 * (8 * R ^ 7) ^ 2 + (R + 2 * R ^ 8) * (56 * R ^ 6) := by positivity
      linarith
    have hw : |(γ 0 - 2 * b) + (obsD obs 1 - obsD obs 0)| ≤
        R + 2 * R ^ 8 + (|obsD obs 0| + |obsD obs 1|) := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (abs_sub _ _).trans (add_le_add hγ0 ?_)
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
      · exact (abs_sub _ _).trans (by linarith)
    have h11 : |-2 * b' ^ 2 + ((γ 0 - 2 * b) + (obsD obs 1 - obsD obs 0)) * b''| ≤ B := by
      have hsq : |-2 * b' ^ 2| ≤ 2 * (8 * R ^ 7) ^ 2 := by
        rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_pow]
        have hp2 := pow_le_pow_left₀ (abs_nonneg b') hb' 2; linarith
      have hrem : |((γ 0 - 2 * b) + (obsD obs 1 - obsD obs 0)) * b''| ≤
          56 * R ^ 6 * (|obsD obs 0| + |obsD obs 1|) + (R + 2 * R ^ 8) * (56 * R ^ 6) := by
        rw [abs_mul]
        calc _ ≤ (R + 2 * R ^ 8 + (|obsD obs 0| + |obsD obs 1|)) * (56 * R ^ 6) :=
              mul_le_mul hw hb'' (abs_nonneg _) (by positivity)
          _ = 56 * R ^ 6 * (|obsD obs 0| + |obsD obs 1|) + (R + 2 * R ^ 8) * (56 * R ^ 6) := by ring
      have h08 : 0 ≤ 1 + 8 * R ^ 7 := by positivity
      refine (abs_add_le _ _).trans ?_; dsimp only [B, C']; linarith [h08]
    exact norm_matCLM_le_of_bounds h00 h01 h01 h11

private lemma ce1_hessMat_eq {γStar : EuclideanSpace ℝ (Fin 2)}
    (hγ : γStar ∈ stationarySet ce1Model (gpmMu 2) ce1Gamma) :
    hessMat ce1Model (gpmMu 2) γStar = ceH := by
  rw [ce1_stationarySet_eq, mem_segSet2D_iff] at hγ
  have hsq : (γStar 1) ^ 2 ≤ 1 := by
    simpa using (sq_le_sq_iff_abs (by norm_num : (0 : ℝ) ≤ 1)).mpr hγ.2
  have hclm (obs : PerturbTrainingObs 2 2 1 1) :
      ce1Psi' γStar obs = Matrix.toEuclideanCLM (𝕜 := ℝ) ceH := by
    ext v i
    have hpsi : ce1Psi' γStar obs = matCLM (-1) 0 0 0 := by
      simp [ce1Psi', oddBump4_eq_zero hsq, oddBump4Deriv_eq_zero hsq, oddBump4Deriv2_eq_zero hsq]
    rw [hpsi, matCLM_apply, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply]
    fin_cases i <;> simp [ceH_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hpop : popHessian ce1Model (gpmMu 2) γStar = Matrix.toEuclideanCLM (𝕜 := ℝ) ceH := by
    rw [popHessian_def]
    simp_rw [fun obs ↦ (ce1_sampleScoreDiff_hasFDerivAt γStar obs).fderiv, hclm]
    simp
  rw [hessMat_def, hpop, (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm_apply_apply]

private lemma ce1_assHessian : AssHessian ce1Model (gpmMu 2) ce1Gamma ceQ :=
  ce_assHessian_of ce1Model (gpmMu 2) ce1Gamma ce1Gamma0 0 1 ce1_assSmoothJ ce1_stationarySet_eq
    fun _ h ↦ ce1_hessMat_eq h

private def ce1B0 (n : ℕ) (ω : ℕ → GPMOmega 2) : ℝ := xBar (gpmB 2 0) n ω
private def ce1B1 (n : ℕ) (ω : ℕ → GPMOmega 2) : ℝ := xBar (gpmB 2 1) n ω

private def ce1Est (n : ℕ) (ω : ℕ → GPMOmega 2) : EuclideanSpace ℝ (Fin 2) :=
  let b₀ := ce1B0 n ω
  let b₁ := ce1B1 n ω
  if |√2 * b₀| ≤ ce1R0 ∧ |√2 * b₁| ≤ 1 then
    WithLp.toLp 2 ![√2 * (b₁ + b₀), oddBump4Inv (√2 * b₁)]
  else 0

private lemma ce1Est_mem (n : ℕ) (ω : ℕ → GPMOmega 2) : ce1Est n ω ∈ ce1Gamma := by
  dsimp only [ce1Est]; rw [ce1Gamma, mem_boxSet2D_iff, sub_zero]; split_ifs with h
  · obtain ⟨_, hy⟩ := oddBump4Inv_abs_bounds h.2
    have hc0 : |√2 * (ce1B1 n ω + ce1B0 n ω)| ≤ ce1R0 + 2 := by
      calc |√2 * (ce1B1 n ω + ce1B0 n ω)| = |√2 * ce1B1 n ω + √2 * ce1B0 n ω| := by ring_nf
        _ ≤ |√2 * ce1B1 n ω| + |√2 * ce1B0 n ω| := abs_add_le _ _
        _ ≤ 1 + ce1R0 := add_le_add h.2 h.1
        _ ≤ ce1R0 + 2 := by linarith
    have hc1 : |oddBump4Inv (√2 * ce1B1 n ω)| ≤ ce1R0 + 2 := by
      have hsqrt2 : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by positivity, by norm_num⟩
      linarith [ce1R0_ge_two]
    exact ⟨hc0, hc1⟩
  · simp; linarith [ce1R0_ge_two]

private lemma ce1Est_measurable (n : ℕ) : Measurable (ce1Est n) := by
  have hb0 : Measurable (ce1B0 n) := measurable_xBar (measurable_gpmB 2 0) n
  have hb1 : Measurable (ce1B1 n) := measurable_xBar (measurable_gpmB 2 1) n
  have hsb0 : Measurable (fun ω ↦ √2 * ce1B0 n ω) := measurable_const.mul hb0
  have hsb1 : Measurable (fun ω ↦ √2 * ce1B1 n ω) := measurable_const.mul hb1
  have hset : MeasurableSet {ω | |√2 * ce1B0 n ω| ≤ ce1R0 ∧ |√2 * ce1B1 n ω| ≤ 1} :=
    (measurableSet_le (continuous_abs.measurable.comp hsb0) measurable_const).inter
      (measurableSet_le (continuous_abs.measurable.comp hsb1) measurable_const)
  rw [show ce1Est n = fun ω ↦ if |√2 * ce1B0 n ω| ≤ ce1R0 ∧ |√2 * ce1B1 n ω| ≤ 1 then
      (√2 * (ce1B1 n ω + ce1B0 n ω)) • e₀ + oddBump4Inv (√2 * ce1B1 n ω) • e₁ else 0 from
    funext fun ω ↦ by dsimp only [ce1Est]; split_ifs <;> simp [toLp_eq_smul_add]]
  exact (((measurable_const.mul (hb1.add hb0)).smul_const e₀).add
    ((measurable_oddBump4Inv.comp hsb1).smul_const e₁)).piecewise hset measurable_const

private lemma ce1_empEq_eq_zero_of_abs_le {n : ℕ} {ω : ℕ → GPMOmega 2}
    (hle : |√2 * ce1B0 n ω| ≤ ce1R0 ∧ |√2 * ce1B1 n ω| ≤ 1) :
    empiricalEstimatingEq ce1Model (ce1Est n ω) (fun i : Fin n ↦ gpmZ 2 i.1 ω) = 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [empiricalEstimatingEq_def]
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have havg (j : Fin 2) : (n : ℝ)⁻¹ * ∑ i : Fin n, obsD (gpmZ 2 i.1 ω) j =
        √2 * xBar (gpmB 2 j) n ω := by
      have hterm (i : Fin n) : obsD (gpmZ 2 i.1 ω) j = √2 * gpmB 2 j i.1 ω := by
        rw [gpmB_def, mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))]
      simp_rw [hterm, ← Finset.mul_sum, xBar_def]; ring
    have havg0 : (n : ℝ)⁻¹ * ∑ i : Fin n, obsD (gpmZ 2 i.1 ω) 0 = √2 * ce1B0 n ω := havg 0
    have havg1 : (n : ℝ)⁻¹ * ∑ i : Fin n, obsD (gpmZ 2 i.1 ω) 1 = √2 * ce1B1 n ω := havg 1
    have hemp (γ : EuclideanSpace ℝ (Fin 2)) :
        empiricalEstimatingEq ce1Model γ (fun i : Fin n ↦ gpmZ 2 i.1 ω) =
          WithLp.toLp 2 ![
            √2 * ce1B0 n ω - (γ 0 - oddBump4 1 (γ 1)),
            ((γ 0 - 2 * oddBump4 1 (γ 1)) + (√2 * ce1B1 n ω - √2 * ce1B0 n ω)) *
              oddBump4Deriv 1 (γ 1)] := by
      rw [empiricalEstimatingEq_def]; simp_rw [ce1_sampleScoreDiff_eq]; rw [inv_nsmul_sum_toLp2]
      ext j; fin_cases j <;> dsimp
      · have hsum0 : ∑ i : Fin n, (obsD (gpmZ 2 i.1 ω) 0 - (γ 0 - oddBump4 1 (γ 1))) =
            (∑ i : Fin n, obsD (gpmZ 2 i.1 ω) 0) - (n : ℝ) * (γ 0 - oddBump4 1 (γ 1)) := by
          simp [Finset.sum_sub_distrib]; ring
        rw [hsum0, mul_sub, inv_mul_cancel_left₀ hn_ne, havg0]
      · simp_rw [← Finset.sum_mul, Finset.sum_add_distrib,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← mul_assoc, mul_add, inv_mul_cancel_left₀ hn_ne, Finset.sum_sub_distrib,
          mul_sub, havg1, havg0]
    rw [hemp]; dsimp only [ce1Est]; simp only [hle.1, hle.2, and_self, ↓reduceIte]
    have hinv : oddBump4 1 (oddBump4Inv (√2 * ce1B1 n ω)) = √2 * ce1B1 n ω :=
      oddBump4_oddBump4Inv _
    ext j; fin_cases j <;> dsimp <;> simp only [hinv] <;> ring

/-- **Counterexample 1 to unguarded `thm: consistency_2_rate` (Section 3, lines 553–558)**:
Constructs a normalized Gaussian `ContinuousPerturbModel` on `ℝ²` (`d = 2`, `r₀ = 1`) and i.i.d.
observation process `(gpmP 2, gpmZ 2, gpmMu 2)` satisfying `HasPerturbedDGP` across the entire
stationary set `Γ*`, `AssCompact`, `AssSmoothJ`, `AssHessian`, symmetry `(hessMat M μ γ*).IsSymm`,
orthogonal alignment `(1 - Q Qᵀ) H(γ*) = 0`, and constant `H* = !![-1]`, together with a
measurable consistent estimator `γ_hat` in `Γ` (`d(γ_hat, Γ*) →p 0`, `‖Ψ_n(γ_hat)‖ →p 0`, and
`P(Ψ_n(γ_hat) ≠ 0) → 0`), yet on an event of uniform positive probability `η > 0`, `Ψ_n(γ_hat) = 0`
and `√n * d(γ_hat, Γ*) ≥ c * n^(3/8)`, refuting `d(γ_hat, Γ*) = O_P(n^{-1/2} + ‖Ψ_n(γ_hat)‖)`. -/
theorem erratum_rate_counterexample :
    ∃ (M : ContinuousPerturbModel (EuclideanSpace ℝ (Fin 2)) ℝ ℝ 2 2 1 1)
      (μ : Measure (PerturbTrainingObs 2 2 1 1))
      (Γ Γ₀ : Set (EuclideanSpace ℝ (Fin 2))) (Q : Matrix (Fin 2) (Fin 1) ℝ)
      (P : Measure (ℕ → GPMOmega 2)) (Z : ℕ → (ℕ → GPMOmega 2) → PerturbTrainingObs 2 2 1 1)
      (γ_hat : ℕ → (ℕ → GPMOmega 2) → EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure P ∧ (stationarySet M μ Γ).Nonempty ∧
      AssCompact M μ Γ ∧ AssSmoothJ M μ Γ Γ₀ ∧ AssHessian M μ Γ Q ∧
      (∀ γStar ∈ stationarySet M μ Γ, (hessMat M μ γStar).IsSymm) ∧
      (∀ γStar ∈ stationarySet M μ Γ, (1 - Q * Qᵀ) * hessMat M μ γStar = 0) ∧
      (∀ γStar ∈ stationarySet M μ Γ, Qᵀ * hessMat M μ γStar * Q = !![-1]) ∧
      iIndepFun Z P ∧ (∀ i, IdentDistrib (Z i) (Z 0) P P) ∧ P.map (Z 0) = μ ∧
      (∀ γStar ∈ stationarySet M μ Γ, ∀ n : ℕ,
        HasPerturbedDGP M γStar P (fun i : Fin n ↦ Z i.1)) ∧
      (∀ n ω, γ_hat n ω ∈ Γ) ∧ (∀ n, Measurable (γ_hat n)) ∧
      (∀ ε > 0, Tendsto (fun n ↦ P.real {ω |
        ε ≤ paramSetDist (γ_hat n ω) (stationarySet M μ Γ)}) atTop (𝓝 0)) ∧
      (∀ ε > 0, Tendsto (fun n ↦ P.real {ω |
        ε ≤ ‖empiricalEstimatingEq M (γ_hat n ω) (fun i : Fin n ↦ Z i.1 ω)‖}) atTop (𝓝 0)) ∧
      Tendsto (fun n ↦ P.real {ω |
        empiricalEstimatingEq M (γ_hat n ω) (fun i : Fin n ↦ Z i.1 ω) ≠ 0}) atTop (𝓝 0) ∧
      (∃ c > 0, ∃ η > 0, ∀ n ≥ 4, η ≤ P.real {ω |
        empiricalEstimatingEq M (γ_hat n ω) (fun i : Fin n ↦ Z i.1 ω) = 0 ∧
        c * (n : ℝ) ^ ((3 : ℝ) / 8) ≤
          √(n : ℝ) * paramSetDist (γ_hat n ω) (stationarySet M μ Γ)}) ∧
      (∀ C > 0, ∃ η > 0, ∀ N : ℕ, ∃ n ≥ N, η ≤ P.real {ω |
        C * ((√(n : ℝ))⁻¹ + ‖empiricalEstimatingEq M (γ_hat n ω) (fun i : Fin n ↦ Z i.1 ω)‖) ≤
          paramSetDist (γ_hat n ω) (stationarySet M μ Γ)}) ∧
      ¬ (∀ η > 0, ∃ C > 0, ∀ᶠ n : ℕ in atTop, P.real {ω |
        C * ((√(n : ℝ))⁻¹ + ‖empiricalEstimatingEq M (γ_hat n ω) (fun i : Fin n ↦ Z i.1 ω)‖) ≤
          paramSetDist (γ_hat n ω) (stationarySet M μ Γ)} < η) := by
  have hstat_ne : (stationarySet ce1Model (gpmMu 2) ce1Gamma).Nonempty := by
    rw [ce1_stationarySet_eq]; exact ⟨0, by simp⟩
  have hdgp : ∀ γStar ∈ stationarySet ce1Model (gpmMu 2) ce1Gamma, ∀ n : ℕ,
      HasPerturbedDGP ce1Model γStar (gpmP 2) (fun i : Fin n ↦ gpmZ 2 i.1) :=
    fun γStar hγStar n ↦ by
    rw [ce1_stationarySet_eq, mem_segSet2D_iff] at hγStar
    have hsq : (γStar 1) ^ 2 ≤ 1 := by
      simpa using (sq_le_sq_iff_abs (by norm_num : (0 : ℝ) ≤ 1)).mpr hγStar.2
    refine gp_hasPerturbedDGP ce1_hm_fderiv ce1_hm_cont γStar (fun j ↦ ?_) n
    fin_cases j <;> simp [ce1M, hγStar.1, oddBump4_eq_zero hsq]
  have htail0 : Tendsto (fun n ↦ (gpmP 2).real {ω | ce1R0 < |√2 * ce1B0 n ω|}) atTop (𝓝 0) := by
    have heq : (fun n ↦ (gpmP 2).real {ω | ce1R0 < |√2 * ce1B0 n ω|}) =
        fun n ↦ (gpmP 2).real {ω | ce1R0 / √2 < |ce1B0 n ω|} := by
      ext n; congr 2; ext ω
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2),
        div_lt_iff₀' (Real.sqrt_pos.mpr (by norm_num))]
    rw [heq]
    exact squeeze_zero (fun _ ↦ measureReal_nonneg)
      (fun n ↦ measureReal_mono (fun _ (h : _ < _) ↦ h.le) (measure_ne_top _ _))
      (tendsto_probReal_abs_xBar_ge (iIndepFun_gpmB 2 0) (measurable_gpmB 2 0)
        (hasLaw_gpmB 2 0) (ε := ce1R0 / √2) (by have := ce1R0_ge_two; positivity))
  have htail1 : Tendsto (fun n ↦ (gpmP 2).real {ω | 1 < |√2 * ce1B1 n ω|}) atTop (𝓝 0) := by
    have heq : (fun n ↦ (gpmP 2).real {ω | 1 < |√2 * ce1B1 n ω|}) =
        fun n ↦ (gpmP 2).real {ω | (√2)⁻¹ < |ce1B1 n ω|} := by
      ext n; congr 2; ext ω
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2), ← one_div,
        div_lt_iff₀' (Real.sqrt_pos.mpr (by norm_num))]
    rw [heq]
    exact squeeze_zero (fun _ ↦ measureReal_nonneg)
      (fun n ↦ measureReal_mono (fun _ (h : _ < _) ↦ h.le) (measure_ne_top _ _))
      (tendsto_probReal_abs_xBar_ge (iIndepFun_gpmB 2 1) (measurable_gpmB 2 1)
        (hasLaw_gpmB 2 1) (ε := (√2)⁻¹) (by positivity))
  have hneq_zero : Tendsto (fun n ↦ (gpmP 2).real {ω |
      empiricalEstimatingEq ce1Model (ce1Est n ω) (fun i : Fin n ↦ gpmZ 2 i.1 ω) ≠ 0})
      atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦
      (measureReal_mono (s₂ := {ω | ce1R0 < |√2 * ce1B0 n ω|} ∪ {ω | 1 < |√2 * ce1B1 n ω|})
        fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢; by_contra! hnot
        exact hω (ce1_empEq_eq_zero_of_abs_le hnot)).trans (measureReal_union_le _ _))
      (by simpa only [add_zero] using htail0.add htail1)
  have hest_zero : ∀ ε > 0, Tendsto (fun n ↦ (gpmP 2).real {ω |
      ε ≤ ‖empiricalEstimatingEq ce1Model (ce1Est n ω) (fun i : Fin n ↦ gpmZ 2 i.1 ω)‖})
      atTop (𝓝 0) := fun ε hε ↦
    squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ by
      by_contra heq; change ε ≤ _ at hω; change ¬ _ at heq
      rw [not_not.mp heq, norm_zero] at hω; linarith) hneq_zero
  have hcons : ∀ ε > 0, Tendsto (fun n ↦ (gpmP 2).real {ω |
      ε ≤ paramSetDist (ce1Est n ω) (stationarySet ce1Model (gpmMu 2) ce1Gamma)})
      atTop (𝓝 0) :=
    fun ε hε ↦ (overparametrized_consistency ce1Model (gpmMu 2) ce1Gamma ce1Gamma0 ce1_assCompact
      ce1_assSmoothJ hstat_ne (fun _ _ hij ↦ (gpmZ_indep 2).indepFun hij) (gpmZ_ident 2)
      (gpmZ_map 2 0) ce1Est ce1Est_mem hest_zero ε hε).1
  let η₀ : ℝ := ce1Eta1 / 2
  have hη₀ : 0 < η₀ := half_pos ce1Eta1_pos
  let c₀ : ℝ := (√2 / 2) ^ ((1 : ℝ) / 4) / 3
  have hc₀ : 0 < c₀ := by positivity
  have hrate_ev : ∀ n ≥ 4, η₀ ≤ (gpmP 2).real {ω |
      empiricalEstimatingEq ce1Model (ce1Est n ω) (fun i : Fin n ↦ gpmZ 2 i.1 ω) = 0 ∧
      c₀ * (n : ℝ) ^ ((3 : ℝ) / 8) ≤
        √(n : ℝ) * paramSetDist (ce1Est n ω) (stationarySet ce1Model (gpmMu 2) ce1Gamma)} := by
    intro n hn
    have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    have hsqrt_ge2 : 2 ≤ √(n : ℝ) := by
      have : (2 : ℝ) ^ 2 ≤ n := by exact_mod_cast (by omega : 4 ≤ n)
      exact Real.le_sqrt_of_sq_le this
    have hsqrt2_pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt2_le2 : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by positivity, by norm_num⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    let A : Set (ℕ → GPMOmega 2) :=
      {ω | 1 / 2 ≤ √(n : ℝ) * ce1B1 n ω ∧ √(n : ℝ) * ce1B1 n ω ≤ 1}
    let B : Set (ℕ → GPMOmega 2) := {ω | ce1R0 < |√2 * ce1B0 n ω|}
    have hA_prob : (gpmP 2).real A = ce1Eta1 :=
      probReal_sqrt_mul_xBar_Icc_eq (iIndepFun_gpmB 2 1) (measurable_gpmB 2 1)
        (hasLaw_gpmB 2 1) (by omega) (1 / 2) 1
    have hB_prob : (gpmP 2).real B ≤ ce1Eta1 / 2 := by
      have hsubB : B ⊆ {ω | ce1R0 / √2 ≤ √(n : ℝ) * |ce1B0 n ω|} := fun ω (hω : ce1R0 < _) ↦ by
        rw [abs_mul, abs_of_nonneg hsqrt2_pos.le] at hω
        have h1 : ce1R0 / √2 ≤ |ce1B0 n ω| := ((div_lt_iff₀' hsqrt2_pos).mpr hω).le
        have hsq1 : (1 : ℝ) ≤ √(n : ℝ) := by linarith
        exact h1.trans (le_mul_of_one_le_left (abs_nonneg _) hsq1)
      have hmark : (gpmP 2).real {ω | ce1R0 / √2 ≤ √(n : ℝ) * |ce1B0 n ω|} ≤
          (∫ x : ℝ, |x| ∂gaussianReal 0 1) / (ce1R0 / √2) :=
        probReal_abs_xBar_ge_le (iIndepFun_gpmB 2 0) (measurable_gpmB 2 0) (hasLaw_gpmB 2 0)
          (by omega) (by have := ce1R0_ge_two; positivity)
      have hub : (∫ x : ℝ, |x| ∂gaussianReal 0 1) / (ce1R0 / √2) ≤ ce1Eta1 / 2 := by
        calc (∫ x : ℝ, |x| ∂gaussianReal 0 1) / (ce1R0 / √2)
          _ ≤ 1 / (ce1R0 / √2) := div_le_div_of_nonneg_right integral_abs_gaussianReal_le_one
              (by have := ce1R0_ge_two; positivity)
          _ = √2 / ce1R0 := by rw [one_div, inv_div]
          _ ≤ 2 / (4 / ce1Eta1) := div_le_div₀ (by norm_num) hsqrt2_le2
              (div_pos (by norm_num) ce1Eta1_pos) ce1R0_ge_div
          _ = ce1Eta1 / 2 := by field_simp [ce1Eta1_pos.ne']; norm_num
      exact ((measureReal_mono hsubB (measure_ne_top _ _)).trans hmark).trans hub
    have hsub_ev : A \ B ⊆ {ω |
        empiricalEstimatingEq ce1Model (ce1Est n ω) (fun i : Fin n ↦ gpmZ 2 i.1 ω) = 0 ∧
        c₀ * (n : ℝ) ^ ((3 : ℝ) / 8) ≤
          √(n : ℝ) * paramSetDist (ce1Est n ω) (stationarySet ce1Model (gpmMu 2) ce1Gamma)} := by
      rintro ω ⟨⟨hlo, hhi⟩, hnB⟩
      have hb0_le : |√2 * ce1B0 n ω| ≤ ce1R0 := not_lt.mp hnB
      have hb1_pos : 0 < ce1B1 n ω := by nlinarith
      have hb1_le_half : ce1B1 n ω ≤ 1 / 2 := by
        have : √(n : ℝ) * ce1B1 n ω ≤ √(n : ℝ) * (1 / 2) := hhi.trans (by linarith)
        exact le_of_mul_le_mul_left this hsqrt_pos
      have hsb1_nn : 0 ≤ √2 * ce1B1 n ω := by positivity
      have hsb1_le1 : |√2 * ce1B1 n ω| ≤ 1 := by
        rw [abs_of_nonneg hsb1_nn]; nlinarith [hsqrt2_le2]
      refine ⟨ce1_empEq_eq_zero_of_abs_le ⟨hb0_le, hsb1_le1⟩, ?_⟩
      let y : ℝ := oddBump4Inv (√2 * ce1B1 n ω)
      have hest_eq : ce1Est n ω =
          WithLp.toLp 2 ![√2 * (ce1B1 n ω + ce1B0 n ω), y] := by
        dsimp only [ce1Est]; simp only [hb0_le, hsb1_le1, and_self, ↓reduceIte]; rfl
      have hy_val : y = √(1 + (√2 * ce1B1 n ω) ^ ((1 : ℝ) / 4)) := by
        dsimp only [y]; rw [oddBump4Inv_def]; simp [hsb1_nn, abs_of_nonneg hsb1_nn]
      have hy_ge1 : 1 ≤ y := by
        rw [hy_val]
        exact Real.one_le_sqrt.mpr (by linarith [Real.rpow_nonneg hsb1_nn ((1 : ℝ) / 4)])
      have hy_le_s2 : y ≤ √2 := by
        obtain ⟨_, hyb⟩ := oddBump4Inv_abs_bounds hsb1_le1
        exact (le_abs_self y).trans hyb
      have hdist_ge : y - 1 ≤
          paramSetDist (ce1Est n ω) (stationarySet ce1Model (gpmMu 2) ce1Gamma) := by
        rw [paramSetDist_def, Metric.le_infDist hstat_ne]; intro γStar hγStar
        rw [ce1_stationarySet_eq, mem_segSet2D_iff] at hγStar
        have hsub : y - 1 ≤ |ce1Est n ω 1 - γStar 1| := by
          rw [hest_eq, WithLp.ofLp_toLp]; simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
          rw [abs_of_nonneg (by linarith [(abs_le.mp hγStar.2).2])]
          linarith [(abs_le.mp hγStar.2).2]
        exact hsub.trans (by
          change |(ce1Est n ω - γStar).ofLp 1| ≤ ‖ce1Est n ω - γStar‖
          simpa only [Real.norm_eq_abs, dist_eq_norm] using
            PiLp.norm_apply_le (ce1Est n ω - γStar) 1)
      have hpow4 : (y ^ 2 - 1) ^ 4 = √2 * ce1B1 n ω := by
        have hsq_eq : y ^ 2 - 1 = (√2 * ce1B1 n ω) ^ ((1 : ℝ) / 4) := by
          rw [hy_val, Real.sq_sqrt (by positivity)]; ring
        rw [hsq_eq, ← Real.rpow_natCast, ← Real.rpow_mul hsb1_nn]; norm_num
      have hsq_nn : 0 ≤ y ^ 2 - 1 := by nlinarith
      have hpow4_lo : (√2 / 2) * (n : ℝ) ^ (-(1 : ℝ) / 2) ≤ (y ^ 2 - 1) ^ 4 := by
        rw [hpow4]
        have hinv_le : (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 2) ≤ ce1B1 n ω := by
          rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg hn_pos.le,
            ← Real.sqrt_eq_rpow (n : ℝ), ← div_eq_mul_inv, div_le_iff₀ hsqrt_pos]
          linarith [show √(n : ℝ) * ce1B1 n ω = ce1B1 n ω * √(n : ℝ) by ring]
        calc (√2 / 2) * (n : ℝ) ^ (-(1 : ℝ) / 2)
          _ = √2 * ((1 / 2 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 2)) := by ring
          _ ≤ √2 * ce1B1 n ω := mul_le_mul_of_nonneg_left hinv_le hsqrt2_pos.le
      have hrpow : (√2 / 2) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ (-(1 : ℝ) / 8) ≤ y ^ 2 - 1 := by
        have hle := Real.rpow_le_rpow (by positivity) hpow4_lo (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hn_pos.le _),
          ← Real.rpow_mul hn_pos.le, show (-(1 : ℝ) / 2) * (1 / 4) = -(1 : ℝ) / 8 by norm_num,
          ← Real.rpow_natCast (y ^ 2 - 1) 4, ← Real.rpow_mul hsq_nn,
          show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one] at hle
        exact hle
      have hy_diff : (y ^ 2 - 1) / 3 ≤ y - 1 := by
        rw [div_le_iff₀ (by norm_num), show y ^ 2 - 1 = (y - 1) * (y + 1) by ring]
        exact mul_le_mul_of_nonneg_left (by linarith [hy_le_s2, hsqrt2_le2]) (by linarith)
      calc c₀ * (n : ℝ) ^ ((3 : ℝ) / 8)
        _ = √(n : ℝ) * (((√2 / 2) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ (-(1 : ℝ) / 8)) / 3) := by
            dsimp only [c₀]; rw [Real.sqrt_eq_rpow (n : ℝ)]
            calc ((√2 / 2) ^ ((1 : ℝ) / 4) / 3) * (n : ℝ) ^ ((3 : ℝ) / 8)
              _ = ((√2 / 2) ^ ((1 : ℝ) / 4) / 3) *
                    ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (-(1 : ℝ) / 8)) := by
                  rw [← Real.rpow_add hn_pos]; norm_num
              _ = _ := by ring
        _ ≤ √(n : ℝ) * ((y ^ 2 - 1) / 3) := by gcongr
        _ ≤ √(n : ℝ) * (y - 1) := by gcongr
        _ ≤ √(n : ℝ) * paramSetDist (ce1Est n ω) (stationarySet ce1Model (gpmMu 2) ce1Gamma) := by
            gcongr
    have hdiff_ge : η₀ ≤ (gpmP 2).real (A \ B) := by
      have hun : A ⊆ (A \ B) ∪ B := Set.subset_sdiff_union A B
      have hle := (measureReal_mono (μ := gpmP 2) hun (measure_ne_top (gpmP 2) _)).trans
        (measureReal_union_le (A \ B) B)
      dsimp only [η₀]; linarith [hA_prob, hB_prob]
    exact hdiff_ge.trans (measureReal_mono hsub_ev (measure_ne_top _ _))
  have hfail₀ : ∀ C > 0, ∀ N : ℕ, ∃ n ≥ N, η₀ ≤ (gpmP 2).real {ω |
      C * ((√(n : ℝ))⁻¹ + ‖empiricalEstimatingEq ce1Model (ce1Est n ω)
        (fun i : Fin n ↦ gpmZ 2 i.1 ω)‖) ≤
        paramSetDist (ce1Est n ω) (stationarySet ce1Model (gpmMu 2) ce1Gamma)} := fun C hC N ↦ by
    have hlim : Tendsto (fun n : ℕ ↦ c₀ * (n : ℝ) ^ ((3 : ℝ) / 8)) atTop atTop :=
      Tendsto.const_mul_atTop hc₀
        ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hlim.eventually_gt_atTop C)
    let n := max (max N N₀) 4
    refine ⟨n, (le_max_left _ _).trans (le_max_left _ _), (hrate_ev n (le_max_right _ _)).trans
      (measureReal_mono ?_ (measure_ne_top _ _))⟩
    rintro ω ⟨hz, hlow⟩
    have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    have hCn : C < √(n : ℝ) *
        paramSetDist (ce1Est n ω) (stationarySet ce1Model (gpmMu 2) ce1Gamma) :=
      lt_of_lt_of_le (hN₀ n ((le_max_right _ _).trans (le_max_left _ _))) hlow
    change C * ((√(n : ℝ))⁻¹ + ‖_‖) ≤ _; rw [hz, norm_zero, add_zero]
    calc C * (√(n : ℝ))⁻¹
      _ ≤ (√(n : ℝ) * paramSetDist (ce1Est n ω) (stationarySet ce1Model (gpmMu 2) ce1Gamma)) *
            (√(n : ℝ))⁻¹ := mul_le_mul_of_nonneg_right hCn.le (by positivity)
      _ = paramSetDist (ce1Est n ω) (stationarySet ce1Model (gpmMu 2) ce1Gamma) := by
          rw [mul_comm (√(n : ℝ)), mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', mul_one]
  refine ⟨ce1Model, gpmMu 2, ce1Gamma, ce1Gamma0, ceQ, gpmP 2, gpmZ 2, ce1Est,
    inferInstance, inferInstance, hstat_ne, ce1_assCompact, ce1_assSmoothJ, ce1_assHessian,
    fun _ h ↦ by rw [ce1_hessMat_eq h]; exact ceH_isSymm,
    fun _ h ↦ by rw [ce1_hessMat_eq h]; exact ceQ_align_ceH,
    fun _ h ↦ by rw [ce1_hessMat_eq h]; exact ceQ_mul_ceH_mul_ceQ,
    gpmZ_indep 2, gpmZ_ident 2, gpmZ_map 2 0, hdgp, ce1Est_mem, ce1Est_measurable, hcons,
    hest_zero, hneq_zero, ⟨c₀, hc₀, η₀, hη₀, hrate_ev⟩, fun C hC ↦ ⟨η₀, hη₀, hfail₀ C hC⟩,
    fun hOP ↦ ?_⟩
  obtain ⟨C, hC_pos, hev⟩ := hOP η₀ hη₀
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  obtain ⟨n, hn, hge⟩ := hfail₀ C hC_pos N₀
  linarith [hN₀ n hn]

end RateCounterexample

end Papers.arxiv_2605_13284
