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

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Counterexamples and Obstruction to Lemma 1 (`lem: unique_iden`) of `arXiv:2605.13284v1`

This module formalizes genuine-carrier counterexamples on `EuclideanSpace ℝ (Fin 2)` (`r₀ = 1`)
using normalized product-Gaussian `ContinuousPerturbModel`s (`d = 2, L = 2, K = 1, r = 1`) and
i.i.d. observation process `(gpmP 2, gpmZ 2, gpmMu 2)` satisfying `HasPerturbedDGP` across the
entire stationary set `Γ*` together with all stated assumptions (`AssCompact`, `AssSmoothJ`,
`AssHessian`), and proves a general boundary impossibility theorem for Lemma 1 (`lem: unique_iden`,
Appendix C, lines 1414–1457) in Cen et al. (`arXiv:2605.13284v1`):

1. **Counterexample 1 (`erratum_lemma1_part1_counterexample`)**: Realizes a normalized Gaussian
   `ContinuousPerturbModel` with `Γ = boxSet2D 0 2`, `Γ₀ = Metric.ball 0 4`, `Q = ceQ`, stationary
   set `Γ* = {γ : γ₀ = γ₁ ∧ |γ₀| ≤ 1} ⊆ interior Γ`, `HasPerturbedDGP` on all of `Γ*`, and
   `H(γ*) = !![-1, 1; 1, -1]` (symmetric, rank `1`, `Qᵀ H(γ*) Q = !![-1]`). Every hypothesis of
   `AssCompact`, `AssSmoothJ`, `AssHessian`, and Hessian symmetry holds, yet `Qᵀ Γ*` contains both
   `![0]` and `![1]` (not a singleton) and `(1 - Q Qᵀ) H(γ*) ≠ 0`.
2. **Counterexample 2 (`erratum_lemma1_part2_counterexample`)**: Realizes a normalized Gaussian
   `ContinuousPerturbModel` with `Γ = boxSet2D 0 2`, `Γ₀ = Metric.ball 0 4`, `Q = ceQ`, stationary
   segment `Γ* = segSet2D 0 1 ⊆ interior Γ`, `HasPerturbedDGP` on all of `Γ*`, and
   `H(γ*) = ceH = !![-1, 0; 0, 0]`. Full `AssCompact`, `AssSmoothJ`, `AssHessian`, symmetry,
   alignment `(1 - Q Qᵀ) H(γ*) = 0`, and `Qᵀ Γ* = {![0]}` all hold, yet `γ = (0, 2) ∈ Γ` has
   unique nearest point `γ* = (0, 1) ∈ Γ*` with `paramSetDist γ Γ* = 1 ≠ 0 = ‖Qᵀ (γ - γ*)‖`.
3. **General boundary impossibility (`erratum_lemma1_part2_boundary_impossibility`)**: Whenever
   `r₀ < p`, `Γ` is compact, `Γ*` is nonempty, closed, and contained in `interior Γ`, and `Qᵀ Γ*`
   is a singleton, there exist `γ ∈ Γ` and a nearest point `γ* ∈ Γ*` with
   `‖Qᵀ (γ - γ*)‖ < paramSetDist γ Γ*`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2605_13284

section SharedSetup

private abbrev l1Gamma : Set (EuclideanSpace ℝ (Fin 2)) := boxSet2D 0 2
private abbrev l1Gamma0 : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 4

end SharedSetup

/-! ### 1. Counterexample to Lemma 1(i) (`lem: unique_iden`) -/

section Counterexample1

private def l1M (θ β : ℝ) : TokenEmb 2 := ![θ - β, bump4 1 ((θ + β) / 2)]

private def l1Model : ContinuousPerturbModel (EuclideanSpace ℝ (Fin 2)) ℝ ℝ 2 2 1 1 :=
  gaussianPerturbModel l1M

private def l1HessMat : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 1; 1, -1]

private def l1DmVec (γ : EuclideanSpace ℝ (Fin 2)) : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => e₀ - e₁
  | 1 => (bump4Deriv 1 ((γ 0 + γ 1) / 2) / 2) • (e₀ + e₁)

private lemma l1_hasFDerivAt_mid (γ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0 + x 1) / 2)
      ((1 / 2 : ℝ) • (p₀ + p₁)) γ := by
  have hp₀ : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) p₀ γ :=
    p₀.hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ (p₀_apply x).symm)
  have hp₁ : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) p₁ γ :=
    p₁.hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ (p₁_apply x).symm)
  rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0 + x 1) / 2) =
      fun x ↦ (x 0 + x 1) * (2⁻¹ : ℝ) from funext fun x ↦ by ring]
  refine ((hp₀.add hp₁).mul_const (2⁻¹ : ℝ)).congr_fderiv ?_
  ext v; simp

private lemma l1_hm_fderiv (γ : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ l1M (x 0) (x 1) j)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))) (l1DmVec γ j)) γ := by
  fin_cases j
  · have hp₀ : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) p₀ γ :=
      p₀.hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ (p₀_apply x).symm)
    have hp₁ : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) p₁ γ :=
      p₁.hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ (p₁_apply x).symm)
    refine (hp₀.sub hp₁).congr_fderiv ?_
    change p₀ - p₁ = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))) (e₀ - e₁)
    rw [map_sub, e₀_def, e₁_def, toDual_toLp2, toDual_toLp2]
    ext v; simp
  · have hm := l1_hasFDerivAt_mid γ
    have hb := (bump4_hasDerivAt 1 ((γ 0 + γ 1) / 2)).comp_hasFDerivAt γ hm
    refine hb.congr_fderiv ?_
    change bump4Deriv 1 ((γ 0 + γ 1) / 2) • ((1 / 2 : ℝ) • (p₀ + p₁)) =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)))
        ((bump4Deriv 1 ((γ 0 + γ 1) / 2) / 2) • (e₀ + e₁))
    rw [map_smul, map_add, e₀_def, e₁_def, toDual_toLp2, toDual_toLp2, smul_smul]
    ext v; simp; ring

private lemma l1_hm_cont (θ : ℝ) (j : Fin 2) : Continuous (fun β : ℝ ↦ l1M θ β j) := by
  fin_cases j
  · exact continuous_const.sub continuous_id
  · exact (continuous_bump4 1).comp ((continuous_const.add continuous_id).div_const 2)

private lemma l1_sampleScoreDiff_eq (γ : EuclideanSpace ℝ (Fin 2))
    (obs : PerturbTrainingObs 2 2 1 1) :
    let m := (γ 0 + γ 1) / 2
    let b := bump4 1 m
    let b' := bump4Deriv 1 m
    sampleScoreDiff l1Model γ obs = WithLp.toLp 2 ![
      obsD obs 0 - (γ 0 - γ 1) + (obsD obs 1 - b) * b' / 2,
      -(obsD obs 0 - (γ 0 - γ 1)) + (obsD obs 1 - b) * b' / 2] := by
  rw [l1Model, gp_sampleScoreDiff_eq l1_hm_fderiv, Fin.sum_univ_two]
  ext i; fin_cases i <;> simp [l1M, l1DmVec, e₀_def, e₁_def] <;> ring

private def l1Psi' (γ : EuclideanSpace ℝ (Fin 2)) (obs : PerturbTrainingObs 2 2 1 1) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let m := (γ 0 + γ 1) / 2
  let q := (-(bump4Deriv 1 m) ^ 2 + (obsD obs 1 - bump4 1 m) * bump4Deriv2 1 m) / 4
  matCLM (-1 + q) (1 + q) (1 + q) (-1 + q)

private lemma l1_sampleScoreDiff_hasFDerivAt (γ : EuclideanSpace ℝ (Fin 2))
    (obs : PerturbTrainingObs 2 2 1 1) :
    HasFDerivAt (fun x ↦ sampleScoreDiff l1Model x obs) (l1Psi' γ obs) γ := by
  simp_rw [l1_sampleScoreDiff_eq]
  have hp₀ : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) p₀ γ :=
    p₀.hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ (p₀_apply x).symm)
  have hp₁ : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) p₁ γ :=
    p₁.hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ (p₁_apply x).symm)
  let m := (γ 0 + γ 1) / 2
  have hm := l1_hasFDerivAt_mid γ
  have hb : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ bump4 1 ((x 0 + x 1) / 2))
      ((bump4Deriv 1 m / 2) • (p₀ + p₁)) γ := by
    refine ((bump4_hasDerivAt 1 m).comp_hasFDerivAt γ hm).congr_fderiv ?_; ext v; simp; ring
  have hb' : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ bump4Deriv 1 ((x 0 + x 1) / 2))
      ((bump4Deriv2 1 m / 2) • (p₀ + p₁)) γ := by
    refine ((bump4Deriv_hasDerivAt 1 m).comp_hasFDerivAt γ hm).congr_fderiv ?_; ext v; simp; ring
  let q := (-(bump4Deriv 1 m) ^ 2 + (obsD obs 1 - bump4 1 m) * bump4Deriv2 1 m) / 4
  have hprod : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (obsD obs 1 - bump4 1 ((x 0 + x 1) / 2)) * bump4Deriv 1 ((x 0 + x 1) / 2) / 2)
      (q • (p₀ + p₁)) γ := by
    rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (obsD obs 1 - bump4 1 ((x 0 + x 1) / 2)) * bump4Deriv 1 ((x 0 + x 1) / 2) / 2) =
        fun x ↦ ((obsD obs 1 - bump4 1 ((x 0 + x 1) / 2)) *
          bump4Deriv 1 ((x 0 + x 1) / 2)) * (2⁻¹ : ℝ) from funext fun x ↦ by ring]
    refine (((hb.const_sub (obsD obs 1)).mul hb').mul_const (2⁻¹ : ℝ)).congr_fderiv ?_
    ext v; simp [q, m]; ring
  have hu : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ obsD obs 0 - (x 0 - x 1))
      ((-1 : ℝ) • p₀ + (1 : ℝ) • p₁) γ := by
    refine ((hp₀.sub hp₁).const_sub (obsD obs 0)).congr_fderiv ?_
    ext v; simp; ring
  have hd₀ : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦
      obsD obs 0 - (x 0 - x 1) +
        (obsD obs 1 - bump4 1 ((x 0 + x 1) / 2)) * bump4Deriv 1 ((x 0 + x 1) / 2) / 2)
      ((-1 + q) • p₀ + (1 + q) • p₁) γ := by
    refine (hu.add hprod).congr_fderiv ?_; ext v; simp; ring
  have hd₁ : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦
      -(obsD obs 0 - (x 0 - x 1)) +
        (obsD obs 1 - bump4 1 ((x 0 + x 1) / 2)) * bump4Deriv 1 ((x 0 + x 1) / 2) / 2)
      ((1 + q) • p₀ + (-1 + q) • p₁) γ := by
    refine (hu.neg.add hprod).congr_fderiv ?_; ext v; simp; ring
  exact hasFDerivAt_vec2 hd₀ hd₁

private lemma l1_measurable_score (γ : EuclideanSpace ℝ (Fin 2)) :
    Measurable (fun obs ↦ sampleScoreDiff l1Model γ obs) := by
  have ha := measurable_obsD (d := 2) 0
  have hb := measurable_obsD (d := 2) 1
  rw [show (fun obs ↦ sampleScoreDiff l1Model γ obs) = fun obs ↦
      (obsD obs 0 - (γ 0 - γ 1) +
        (obsD obs 1 - bump4 1 ((γ 0 + γ 1) / 2)) * bump4Deriv 1 ((γ 0 + γ 1) / 2) / 2) • e₀ +
      (-(obsD obs 0 - (γ 0 - γ 1)) +
        (obsD obs 1 - bump4 1 ((γ 0 + γ 1) / 2)) * bump4Deriv 1 ((γ 0 + γ 1) / 2) / 2) • e₁
    from funext fun obs ↦ by rw [l1_sampleScoreDiff_eq, toLp_eq_smul_add]]
  have hB : Measurable (fun obs ↦
      (obsD obs 1 - bump4 1 ((γ 0 + γ 1) / 2)) * bump4Deriv 1 ((γ 0 + γ 1) / 2) / 2) :=
    (((hb.sub_const _).mul_const _).div_const 2)
  exact (((ha.sub_const _).add hB).smul_const e₀).add
    ((((ha.sub_const _).neg).add hB).smul_const e₁)

private lemma l1_memLp_score (γ : EuclideanSpace ℝ (Fin 2)) :
    MemLp (sampleScoreDiff l1Model γ) 2 (gpmMu 2) := by
  rw [show sampleScoreDiff l1Model γ = fun obs ↦
      (obsD obs 0 - (γ 0 - γ 1) +
        (obsD obs 1 - bump4 1 ((γ 0 + γ 1) / 2)) * bump4Deriv 1 ((γ 0 + γ 1) / 2) / 2) • e₀ +
      (-(obsD obs 0 - (γ 0 - γ 1)) +
        (obsD obs 1 - bump4 1 ((γ 0 + γ 1) / 2)) * bump4Deriv 1 ((γ 0 + γ 1) / 2) / 2) • e₁
    from funext fun obs ↦ by rw [l1_sampleScoreDiff_eq, toLp_eq_smul_add]]
  have hB : MemLp (fun obs ↦
      (obsD obs 1 - bump4 1 ((γ 0 + γ 1) / 2)) * bump4Deriv 1 ((γ 0 + γ 1) / 2) / 2) 2
      (gpmMu 2) := by
    rw [show (fun obs ↦ (obsD obs 1 - bump4 1 ((γ 0 + γ 1) / 2)) *
        bump4Deriv 1 ((γ 0 + γ 1) / 2) / 2) = fun obs ↦
        (obsD obs 1 - bump4 1 ((γ 0 + γ 1) / 2)) *
          bump4Deriv 1 ((γ 0 + γ 1) / 2) * (2⁻¹ : ℝ) from
      funext fun _ ↦ div_eq_mul_inv _ _]
    exact (((gpm_obsD_memLp 2 1).sub (memLp_const _)).mul_const _).mul_const (2⁻¹ : ℝ)
  have hA : MemLp (fun obs ↦ obsD obs 0 - (γ 0 - γ 1)) 2 (gpmMu 2) :=
    (gpm_obsD_memLp 2 0).sub (memLp_const _)
  exact (memLp_smul_const (hA.add hB) e₀).add (memLp_smul_const (hA.neg.add hB) e₁)

private lemma l1_popGrad_eq (γ : EuclideanSpace ℝ (Fin 2)) :
    let B := bump4 1 ((γ 0 + γ 1) / 2) * bump4Deriv 1 ((γ 0 + γ 1) / 2) / 2
    popGrad l1Model (gpmMu 2) γ = WithLp.toLp 2 ![-(γ 0 - γ 1) - B, (γ 0 - γ 1) - B] := by
  have h0i : Integrable (fun obs : PerturbTrainingObs 2 2 1 1 ↦ obsD obs 0) (gpmMu 2) :=
    (gpm_obsD_memLp 2 0).integrable one_le_two
  have h1i : Integrable (fun obs : PerturbTrainingObs 2 2 1 1 ↦ obsD obs 1) (gpmMu 2) :=
    (gpm_obsD_memLp 2 1).integrable one_le_two
  have hA : Integrable (fun obs ↦ obsD obs 0 - (γ 0 - γ 1)) (gpmMu 2) :=
    h0i.sub (integrable_const _)
  have hA_neg : Integrable (fun obs ↦ -(obsD obs 0 - (γ 0 - γ 1))) (gpmMu 2) := hA.neg
  have hB : Integrable (fun obs ↦
      (obsD obs 1 - bump4 1 ((γ 0 + γ 1) / 2)) * bump4Deriv 1 ((γ 0 + γ 1) / 2) / 2)
      (gpmMu 2) :=
    ((h1i.sub (integrable_const _)).mul_const _).div_const 2
  have ht0 : Integrable (fun obs ↦
      (obsD obs 0 - (γ 0 - γ 1) +
        (obsD obs 1 - bump4 1 ((γ 0 + γ 1) / 2)) * bump4Deriv 1 ((γ 0 + γ 1) / 2) / 2) • e₀)
      (gpmMu 2) := (hA.add hB).smul_const e₀
  have ht1 : Integrable (fun obs ↦
      (-(obsD obs 0 - (γ 0 - γ 1)) +
        (obsD obs 1 - bump4 1 ((γ 0 + γ 1) / 2)) * bump4Deriv 1 ((γ 0 + γ 1) / 2) / 2) • e₁)
      (gpmMu 2) := (hA_neg.add hB).smul_const e₁
  have hiA : ∫ obs, (obsD obs 0 - (γ 0 - γ 1)) ∂(gpmMu 2) = -(γ 0 - γ 1) := by
    rw [integral_sub h0i (integrable_const _), gpm_integral_obsD_eq_zero 2 0, integral_const,
      probReal_univ, one_smul, zero_sub]
  have hiB : ∫ obs, (obsD obs 1 - bump4 1 ((γ 0 + γ 1) / 2)) *
      bump4Deriv 1 ((γ 0 + γ 1) / 2) / 2 ∂(gpmMu 2) =
      -(bump4 1 ((γ 0 + γ 1) / 2) * bump4Deriv 1 ((γ 0 + γ 1) / 2) / 2) := by
    rw [integral_div, integral_mul_const, integral_sub h1i (integrable_const _),
      gpm_integral_obsD_eq_zero 2 1, integral_const, probReal_univ, one_smul, zero_sub]; ring
  rw [popGrad_def]
  simp_rw [l1_sampleScoreDiff_eq, toLp_eq_smul_add]
  rw [integral_add ht0 ht1, integral_smul_const, integral_smul_const, integral_add hA hB,
    integral_add hA_neg hB, integral_neg, hiA, hiB]
  ext i; fin_cases i <;> simp [e₀_def, e₁_def] <;> ring

private lemma l1_stationarySet_eq :
    stationarySet l1Model (gpmMu 2) l1Gamma = {γ | γ 0 = γ 1 ∧ |γ 0| ≤ 1} := by
  ext γ; rw [mem_stationarySet_iff, l1_popGrad_eq]; simp only [mem_ofPred_eq]; constructor
  · rintro ⟨_, h0⟩
    have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    have h01 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply] at h00 h01
    have hdiff : γ 0 = γ 1 := by linarith
    have hprod : bump4 1 (γ 0) * bump4Deriv 1 (γ 0) = 0 := by
      have hm : (γ 0 + γ 1) / 2 = γ 0 := by linarith
      rw [hm] at h00 h01; linarith
    have hsq : (γ 0) ^ 2 ≤ 1 := by
      rcases mul_eq_zero.mp hprod with hA | hB
      · exact bump4_eq_zero_iff.mp hA
      · exact (bump4Deriv_eq_zero_iff (by norm_num : (0 : ℝ) < 1)).mp hB
    exact ⟨hdiff, (sq_le_sq_iff_abs (by norm_num : (0 : ℝ) ≤ 1)).mp (by simpa using hsq)⟩
  · rintro ⟨hdiff, h1⟩
    have hsq : (γ 0) ^ 2 ≤ 1 := by
      simpa using (sq_le_sq_iff_abs (by norm_num : (0 : ℝ) ≤ 1)).mpr h1
    have hm : (γ 0 + γ 1) / 2 = γ 0 := by linarith
    refine ⟨mem_boxSet2D_iff.mpr ⟨by simpa using h1.trans (by norm_num),
      by rw [← hdiff]; exact h1.trans (by norm_num)⟩, ?_⟩
    rw [hm, bump4_eq_zero hsq, bump4Deriv_eq_zero hsq, zero_mul, zero_div, ← hdiff]
    ext i; fin_cases i <;> simp

private lemma l1_assCompact : AssCompact l1Model (gpmMu 2) l1Gamma := by
  rw [assCompact_iff]
  refine ⟨boxSet2D_isCompact 0 2, fun γ hγ ↦ ?_⟩
  rw [l1_stationarySet_eq] at hγ
  exact mem_interior_boxSet2D (by simp; linarith [hγ.2]) (by rw [← hγ.1]; linarith [hγ.2])

private lemma l1_assSmoothJ : AssSmoothJ l1Model (gpmMu 2) l1Gamma l1Gamma0 := by
  have hstat_sub : stationarySet l1Model (gpmMu 2) l1Gamma ⊆ l1Gamma0 := fun γ hγ ↦ by
    rw [l1_stationarySet_eq] at hγ
    rw [Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) (by norm_num),
      EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    have h0 : (γ 0) ^ 2 ≤ 1 := by nlinarith [sq_abs (γ 0), abs_nonneg (γ 0), hγ.2]
    rw [← hγ.1]; linarith
  let D : PerturbTrainingObs 2 2 1 1 → ℝ :=
    fun obs ↦ 2 * |obsD obs 0| + 1024 * |obsD obs 1| + 262152
  have hD_int : Integrable D (gpmMu 2) :=
    ((((gpm_obsD_memLp 2 0).integrable one_le_two).norm.const_mul 2).add
      (((gpm_obsD_memLp 2 1).integrable one_le_two).norm.const_mul 1024)).add
      (integrable_const _)
  let Mₑ : ℝ := ‖clmE 0 0‖ + ‖clmE 0 1‖ + ‖clmE 1 0‖ + ‖clmE 1 1‖
  let C' : ℝ := (131072 ^ 2 + 65536 * 229376) / 4 + 1
  let D' : PerturbTrainingObs 2 2 1 1 → ℝ :=
    fun obs ↦ (57344 * |obsD obs 1| + C') * Mₑ
  have hD'_lp : MemLp D' 2 (gpmMu 2) :=
    (((gpm_obsD_memLp 2 1).norm.const_mul 57344).add (memLp_const C')).mul_const Mₑ
  rw [assSmoothJ_iff]
  refine ⟨Metric.isOpen_ball, hstat_sub, fun obs ↦ (continuous_iff_continuousAt.mpr fun γ ↦
      (l1_sampleScoreDiff_hasFDerivAt γ obs).continuousAt).continuousOn,
    fun γ _ ↦ l1_measurable_score γ, ⟨D, hD_int, fun γ hγ obs ↦ ?_⟩,
    fun γ _ ↦ l1_memLp_score γ, l1Psi', fun γ _ obs ↦ l1_sampleScoreDiff_hasFDerivAt γ obs,
    fun obs ↦ ?_, fun γ _ ↦ ?_, ⟨D', hD'_lp, fun γ hγ obs ↦ ?_⟩⟩
  · rw [mem_boxSet2D_iff, sub_zero] at hγ
    have hm_le : |(γ 0 + γ 1) / 2| ≤ 2 := by
      rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith [(abs_add_le (γ 0) (γ 1)).trans (add_le_add hγ.1 hγ.2)]
    obtain ⟨hb, hb', _⟩ := bump4_bounds (rSq := 1) (by norm_num) (by norm_num : (0 : ℝ) ≤ 2) hm_le
    have hb_nn := bump4_nonneg 1 ((γ 0 + γ 1) / 2)
    have hA : |obsD obs 0 - (γ 0 - γ 1)| ≤ |obsD obs 0| + 4 :=
      (abs_sub _ _).trans (add_le_add le_rfl
        ((abs_sub _ _).trans (by linarith [hγ.1, hγ.2])))
    have hB : |(obsD obs 1 - bump4 1 ((γ 0 + γ 1) / 2)) *
        bump4Deriv 1 ((γ 0 + γ 1) / 2) / 2| ≤ 512 * |obsD obs 1| + 131072 := by
      rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      calc |obsD obs 1 - bump4 1 ((γ 0 + γ 1) / 2)| * |bump4Deriv 1 ((γ 0 + γ 1) / 2)| / 2
        _ ≤ (|obsD obs 1| + 2 ^ 8) * (8 * 2 ^ 7) / 2 := by
            gcongr
            exact (abs_sub _ _).trans (add_le_add le_rfl (by rwa [abs_of_nonneg hb_nn]))
        _ = 512 * |obsD obs 1| + 131072 := by ring
    have hc0 : |obsD obs 0 - (γ 0 - γ 1) +
        (obsD obs 1 - bump4 1 ((γ 0 + γ 1) / 2)) * bump4Deriv 1 ((γ 0 + γ 1) / 2) / 2| ≤
        |obsD obs 0| + 512 * |obsD obs 1| + 131076 := (abs_add_le _ _).trans (by linarith)
    have hc1 : |-(obsD obs 0 - (γ 0 - γ 1)) +
        (obsD obs 1 - bump4 1 ((γ 0 + γ 1) / 2)) * bump4Deriv 1 ((γ 0 + γ 1) / 2) / 2| ≤
        |obsD obs 0| + 512 * |obsD obs 1| + 131076 := by
      refine (abs_add_le _ _).trans ?_; rw [abs_neg]; linarith
    rw [l1_sampleScoreDiff_eq]; refine (norm_toLp2_le _ _).trans ?_
    dsimp only [D]; change _ ≤ 2 * |obsD obs 0| + 1024 * |obsD obs 1| + 262152; linarith
  · have hm_cont : Continuous (fun γ : EuclideanSpace ℝ (Fin 2) ↦ (γ 0 + γ 1) / 2) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.add
        (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous).div_const 2
    have hb := (continuous_bump4 1).comp hm_cont
    have hb' := (continuous_bump4Deriv 1).comp hm_cont
    have hb'' := (continuous_bump4Deriv2 1).comp hm_cont
    have hq : Continuous (fun γ : EuclideanSpace ℝ (Fin 2) ↦
        (-(bump4Deriv 1 ((γ 0 + γ 1) / 2)) ^ 2 +
          (obsD obs 1 - bump4 1 ((γ 0 + γ 1) / 2)) * bump4Deriv2 1 ((γ 0 + γ 1) / 2)) / 4) :=
      (((hb'.pow 2).neg).add ((continuous_const.sub hb).mul hb'')).div_const 4
    exact continuousOn_matCLM (continuousOn_const.add hq.continuousOn)
      (continuousOn_const.add hq.continuousOn) (continuousOn_const.add hq.continuousOn)
      (continuousOn_const.add hq.continuousOn)
  · have hq : Measurable (fun obs : PerturbTrainingObs 2 2 1 1 ↦
        (-(bump4Deriv 1 ((γ 0 + γ 1) / 2)) ^ 2 +
          (obsD obs 1 - bump4 1 ((γ 0 + γ 1) / 2)) * bump4Deriv2 1 ((γ 0 + γ 1) / 2)) / 4) :=
      (measurable_const.add (((measurable_obsD 1).sub_const _).mul_const _)).div_const 4
    exact measurable_matCLM (measurable_const.add hq) (measurable_const.add hq)
      (measurable_const.add hq) (measurable_const.add hq)
  · have hγ_norm : ‖γ‖ < 4 := by simpa [Metric.mem_ball, dist_zero_right] using hγ
    have hγ0 : |γ 0| ≤ 4 := by
      simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le γ 0).trans hγ_norm.le
    have hγ1 : |γ 1| ≤ 4 := by
      simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le γ 1).trans hγ_norm.le
    have hm_le : |(γ 0 + γ 1) / 2| ≤ 4 := by
      rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith [(abs_add_le (γ 0) (γ 1)).trans (add_le_add hγ0 hγ1)]
    obtain ⟨hb, hb', hb''⟩ :=
      bump4_bounds (rSq := 1) (by norm_num) (by norm_num : (0 : ℝ) ≤ 4) hm_le
    have hb_nn := bump4_nonneg 1 ((γ 0 + γ 1) / 2)
    let m := (γ 0 + γ 1) / 2
    let q := (-(bump4Deriv 1 m) ^ 2 + (obsD obs 1 - bump4 1 m) * bump4Deriv2 1 m) / 4
    have hq_le : |q| ≤ 57344 * |obsD obs 1| + (131072 ^ 2 + 65536 * 229376) / 4 := by
      have hsq : |-(bump4Deriv 1 m) ^ 2| ≤ 131072 ^ 2 := by
        rw [abs_neg, abs_pow]
        calc |bump4Deriv 1 m| ^ 2 ≤ (8 * 4 ^ 7) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hb' 2
          _ = 131072 ^ 2 := by norm_num
      have hrem : |(obsD obs 1 - bump4 1 m) * bump4Deriv2 1 m| ≤
          (|obsD obs 1| + 65536) * 229376 := by
        rw [abs_mul]
        calc |obsD obs 1 - bump4 1 m| * |bump4Deriv2 1 m|
          _ ≤ (|obsD obs 1| + 4 ^ 8) * (56 * 4 ^ 6) := mul_le_mul
              ((abs_sub _ _).trans (add_le_add le_rfl (by rwa [abs_of_nonneg hb_nn])))
              hb'' (abs_nonneg _) (by positivity)
          _ = (|obsD obs 1| + 65536) * 229376 := by norm_num
      dsimp only [q]; rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      have hsum := (abs_add_le (-(bump4Deriv 1 m) ^ 2) ((obsD obs 1 - bump4 1 m) *
        bump4Deriv2 1 m)).trans (add_le_add hsq hrem)
      linarith
    have hbd_m : |-1 + q| ≤ 57344 * |obsD obs 1| + C' := by
      refine (abs_add_le (-1) q).trans ?_; rw [abs_neg, abs_one]; dsimp only [C']; linarith
    have hbd_p : |1 + q| ≤ 57344 * |obsD obs 1| + C' := by
      refine (abs_add_le 1 q).trans ?_; rw [abs_one]; dsimp only [C']; linarith
    exact norm_matCLM_le_of_bounds hbd_m hbd_p hbd_p hbd_m

private lemma l1_hessMat_eq {γStar : EuclideanSpace ℝ (Fin 2)}
    (hγ : γStar ∈ stationarySet l1Model (gpmMu 2) l1Gamma) :
    hessMat l1Model (gpmMu 2) γStar = l1HessMat := by
  rw [l1_stationarySet_eq] at hγ
  have hsq : ((γStar 0 + γStar 1) / 2) ^ 2 ≤ 1 := by
    rw [show (γStar 0 + γStar 1) / 2 = γStar 0 by linarith [hγ.1]]
    simpa using (sq_le_sq_iff_abs (by norm_num : (0 : ℝ) ≤ 1)).mpr hγ.2
  have hclm (obs : PerturbTrainingObs 2 2 1 1) :
      l1Psi' γStar obs = Matrix.toEuclideanCLM (𝕜 := ℝ) l1HessMat := by
    ext v i
    have hpsi : l1Psi' γStar obs = matCLM (-1) 1 1 (-1) := by
      dsimp only [l1Psi']
      rw [bump4_eq_zero hsq, bump4Deriv_eq_zero hsq, bump4Deriv2_eq_zero hsq]
      norm_num
    rw [hpsi, matCLM_apply, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply]
    fin_cases i <;> simp [l1HessMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hpop : popHessian l1Model (gpmMu 2) γStar = Matrix.toEuclideanCLM (𝕜 := ℝ) l1HessMat := by
    rw [popHessian_def]
    simp_rw [fun obs ↦ (l1_sampleScoreDiff_hasFDerivAt γStar obs).fderiv, hclm]
    simp
  rw [hessMat_def, hpop, (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm_apply_apply]

private lemma l1HessMat_rank : l1HessMat.rank = 1 := by
  have hle : (-l1HessMat).rank ≤ 1 := by
    rw [Matrix.rank_le_iff_exists_eq_mul]
    exact ⟨!![1; -1], !![1, -1], by
      ext i j; fin_cases i <;> fin_cases j <;> simp [l1HessMat, Matrix.mul_apply]⟩
  have hge : 1 ≤ (-l1HessMat).rank := by
    by_contra hlt; have hzero : (-l1HessMat).rank = 0 := by omega
    rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at hzero
    have hv : ((-l1HessMat).mulVecLin ![1, 0]) 0 = 0 :=
      congrFun (congrArg (fun f : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) ↦ f ![1, 0]) hzero) 0
    simp [Matrix.mulVec, dotProduct, l1HessMat, Fin.sum_univ_two] at hv
  have hneg : (-l1HessMat).rank = 1 := le_antisymm hle hge
  rwa [Matrix.rank_neg] at hneg

private lemma l1_assHessian : AssHessian l1Model (gpmMu 2) l1Gamma ceQ := by
  rw [assHessian_iff]
  refine ⟨?_, ?_, (continuousOn_popHessian_of_assSmoothJ l1Model l1_assSmoothJ).mono
      (assSmoothJ_iff.mp l1_assSmoothJ).2.1,
    ⟨1, fun γ hγ ↦ by rw [l1_hessMat_eq hγ, l1HessMat_rank]⟩,
    ceQ_transpose_mul_self, fun γ hγ ↦ ?_⟩
  · rw [l1_stationarySet_eq]
    exact (isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
      (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous).inter
      (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.abs continuous_const)
  · rw [l1_stationarySet_eq]
    intro x hx y hy a b ha hb hab
    simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    refine ⟨by linear_combination a * hx.1 + b * hy.1, ?_⟩
    calc |a * x 0 + b * y 0| ≤ |a * x 0| + |b * y 0| := abs_add_le _ _
      _ = a * |x 0| + b * |y 0| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := by gcongr; exacts [hx.2, hy.2]
      _ = 1 := by linear_combination hab
  · rw [l1_hessMat_eq hγ]
    have hq : ceQᵀ * l1HessMat * ceQ = !![-1] := by
      ext i j; fin_cases i; fin_cases j
      simp [ceQ_def, l1HessMat, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hq]; simpa using posDef_one_mat

/-- **Counterexample 1 to unguarded Lemma 1(i) (`lem: unique_iden`, Appendix C, L1417, L1432)**:
Constructs a normalized Gaussian `ContinuousPerturbModel`, observation process `(P, Z, μ)`
satisfying `HasPerturbedDGP` across all of `Γ*`, `Γ = boxSet2D 0 2`, `Γ₀ = Metric.ball 0 4`, and
`Q = ceQ` satisfying all hypotheses of `AssCompact`, `AssSmoothJ`, `AssHessian`, and Hessian
symmetry (`rank = 1`), yet `Qᵀ Γ*` contains both `![0]` and `![1]` (not a singleton) and
`(1 - Q Qᵀ) H(γ*) ≠ 0`. -/
theorem erratum_lemma1_part1_counterexample :
    ∃ (M : ContinuousPerturbModel (EuclideanSpace ℝ (Fin 2)) ℝ ℝ 2 2 1 1)
      (μ : Measure (PerturbTrainingObs 2 2 1 1))
      (Γ Γ₀ : Set (EuclideanSpace ℝ (Fin 2))) (Q : Matrix (Fin 2) (Fin 1) ℝ),
      IsProbabilityMeasure μ ∧ (stationarySet M μ Γ).Nonempty ∧
      (∃ (P : Measure (ℕ → GPMOmega 2))
        (Z : ℕ → (ℕ → GPMOmega 2) → PerturbTrainingObs 2 2 1 1),
        IsProbabilityMeasure P ∧ iIndepFun Z P ∧ (∀ i, IdentDistrib (Z i) (Z 0) P P) ∧
        P.map (Z 0) = μ ∧
        (∀ γStar ∈ stationarySet M μ Γ, ∀ n : ℕ,
          HasPerturbedDGP M γStar P (fun i : Fin n ↦ Z i.1))) ∧
      AssCompact M μ Γ ∧ AssSmoothJ M μ Γ Γ₀ ∧ AssHessian M μ Γ Q ∧
      (∀ γStar ∈ stationarySet M μ Γ, (hessMat M μ γStar).IsSymm) ∧
      (∀ γStar ∈ stationarySet M μ Γ, (hessMat M μ γStar).rank = 1) ∧
      Qᵀ * Q = 1 ∧
      (![0] : Fin 1 → ℝ) ∈
        (fun γ : EuclideanSpace ℝ (Fin 2) ↦ Qᵀ *ᵥ γ.ofLp) '' stationarySet M μ Γ ∧
      (![1] : Fin 1 → ℝ) ∈
        (fun γ : EuclideanSpace ℝ (Fin 2) ↦ Qᵀ *ᵥ γ.ofLp) '' stationarySet M μ Γ ∧
      ¬ Set.Subsingleton
        ((fun γ : EuclideanSpace ℝ (Fin 2) ↦ Qᵀ *ᵥ γ.ofLp) '' stationarySet M μ Γ) ∧
      (∀ γStar ∈ stationarySet M μ Γ,
        Qᵀ * hessMat M μ γStar ≠ (Qᵀ * hessMat M μ γStar * Q) * Qᵀ) ∧
      (∀ γStar ∈ stationarySet M μ Γ, (1 - Q * Qᵀ) * hessMat M μ γStar ≠ 0) := by
  have hstat_ne : (stationarySet l1Model (gpmMu 2) l1Gamma).Nonempty := by
    rw [l1_stationarySet_eq]; exact ⟨0, by simp⟩
  have h0_mem : (![0] : Fin 1 → ℝ) ∈ (fun γ : EuclideanSpace ℝ (Fin 2) ↦ ceQᵀ *ᵥ γ.ofLp) ''
      stationarySet l1Model (gpmMu 2) l1Gamma := by
    refine ⟨WithLp.toLp 2 ![0, 0], ?_, ?_⟩
    · rw [l1_stationarySet_eq]; simp
    · ext i; fin_cases i; simp [ceQ_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h1_mem : (![1] : Fin 1 → ℝ) ∈ (fun γ : EuclideanSpace ℝ (Fin 2) ↦ ceQᵀ *ᵥ γ.ofLp) ''
      stationarySet l1Model (gpmMu 2) l1Gamma := by
    refine ⟨WithLp.toLp 2 ![1, 1], ?_, ?_⟩
    · rw [l1_stationarySet_eq]; simp
    · ext i; fin_cases i; simp [ceQ_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hdgp : ∀ γStar ∈ stationarySet l1Model (gpmMu 2) l1Gamma, ∀ n : ℕ,
      HasPerturbedDGP l1Model γStar (gpmP 2) (fun i : Fin n ↦ gpmZ 2 i.1) := fun γStar hγStar n ↦ by
    rw [l1_stationarySet_eq] at hγStar
    have hsq : ((γStar 0 + γStar 1) / 2) ^ 2 ≤ 1 := by
      rw [show (γStar 0 + γStar 1) / 2 = γStar 0 by linarith [hγStar.1]]
      simpa using (sq_le_sq_iff_abs (by norm_num : (0 : ℝ) ≤ 1)).mpr hγStar.2
    refine gp_hasPerturbedDGP l1_hm_fderiv l1_hm_cont γStar (fun j ↦ ?_) n
    fin_cases j
    · simp [l1M, hγStar.1]
    · simp [l1M, bump4_eq_zero hsq]
  refine ⟨l1Model, gpmMu 2, l1Gamma, l1Gamma0, ceQ, inferInstance, hstat_ne,
    ⟨gpmP 2, gpmZ 2, inferInstance, gpmZ_indep 2, gpmZ_ident 2, gpmZ_map 2 0, hdgp⟩,
    l1_assCompact, l1_assSmoothJ, l1_assHessian, fun _ h ↦ ?_,
    fun _ h ↦ by rw [l1_hessMat_eq h, l1HessMat_rank], ceQ_transpose_mul_self, h0_mem, h1_mem,
    fun hsub ↦ ?_, fun _ h ↦ ?_, fun _ h ↦ ?_⟩
  · rw [l1_hessMat_eq h]; ext i j; fin_cases i <;> fin_cases j <;> simp [l1HessMat]
  · have heq := congrFun (hsub h0_mem h1_mem) 0; norm_num at heq
  · rw [l1_hessMat_eq h]; intro heq
    have h01 := congrFun (congrFun heq 0) 1
    simp [ceQ_def, l1HessMat, Matrix.mul_apply, Fin.sum_univ_two] at h01
  · rw [l1_hessMat_eq h]; intro heq
    have h10 := congrFun (congrFun heq 1) 0
    simp [ceQ_def, l1HessMat, Matrix.mul_apply, Fin.sum_univ_two] at h10

end Counterexample1

/-! ### 2. Counterexample to Lemma 1(ii) (`lem: unique_iden`) -/

section Counterexample2

private def l2M (θ β : ℝ) : TokenEmb 2 := ![θ, bump4 1 β]

private def l2Model : ContinuousPerturbModel (EuclideanSpace ℝ (Fin 2)) ℝ ℝ 2 2 1 1 :=
  gaussianPerturbModel l2M

private def l2DmVec (γ : EuclideanSpace ℝ (Fin 2)) : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => e₀
  | 1 => bump4Deriv 1 (γ 1) • e₁

private lemma l2_hm_fderiv (γ : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ l2M (x 0) (x 1) j)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))) (l2DmVec γ j)) γ := by
  fin_cases j
  · have hp₀ : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) p₀ γ :=
      p₀.hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ (p₀_apply x).symm)
    refine hp₀.congr_fderiv ?_
    change p₀ = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))) e₀
    rw [e₀_def, toDual_toLp2, one_smul, zero_smul, add_zero]
  · have hp := hasFDerivAt_bump4_coord1 1 0 γ
    refine (hp.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
      simp [l2M, zero_add])).congr_fderiv ?_
    change bump4Deriv 1 (0 + γ 1) • p₁ =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))) (bump4Deriv 1 (γ 1) • e₁)
    rw [zero_add, map_smul, e₁_def, toDual_toLp2, zero_smul, one_smul, zero_add]

private lemma l2_hm_cont (θ : ℝ) (j : Fin 2) : Continuous (fun β : ℝ ↦ l2M θ β j) := by
  fin_cases j
  · exact continuous_const
  · exact continuous_bump4 1

private lemma l2_sampleScoreDiff_eq (γ : EuclideanSpace ℝ (Fin 2))
    (obs : PerturbTrainingObs 2 2 1 1) :
    sampleScoreDiff l2Model γ obs = WithLp.toLp 2 ![
      obsD obs 0 - γ 0,
      (obsD obs 1 - bump4 1 (γ 1)) * bump4Deriv 1 (γ 1)] := by
  rw [l2Model, gp_sampleScoreDiff_eq l2_hm_fderiv, Fin.sum_univ_two]
  ext i; fin_cases i <;>
    simp [l2M, l2DmVec, e₀_def, e₁_def, smul_smul, mul_comm]

private def l2Psi' (γ : EuclideanSpace ℝ (Fin 2)) (obs : PerturbTrainingObs 2 2 1 1) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  matCLM (-1) 0 0
    (-(bump4Deriv 1 (γ 1)) ^ 2 + (obsD obs 1 - bump4 1 (γ 1)) * bump4Deriv2 1 (γ 1))

private lemma l2_sampleScoreDiff_hasFDerivAt (γ : EuclideanSpace ℝ (Fin 2))
    (obs : PerturbTrainingObs 2 2 1 1) :
    HasFDerivAt (fun x ↦ sampleScoreDiff l2Model x obs) (l2Psi' γ obs) γ := by
  simp_rw [l2_sampleScoreDiff_eq]
  have hp₀ : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) p₀ γ :=
    p₀.hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ (p₀_apply x).symm)
  have hp := hasFDerivAt_bump4_coord1 1 0 γ
  have hp' := hasFDerivAt_bump4Deriv_coord1 1 0 γ
  have hd₀ : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ obsD obs 0 - x 0)
      ((-1 : ℝ) • p₀ + (0 : ℝ) • p₁) γ := by
    refine (hp₀.const_sub (obsD obs 0)).congr_fderiv ?_
    ext v; simp
  have hd₁ : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (obsD obs 1 - bump4 1 (x 1)) * bump4Deriv 1 (x 1))
      ((0 : ℝ) • p₀ + (-(bump4Deriv 1 (γ 1)) ^ 2 +
        (obsD obs 1 - bump4 1 (γ 1)) * bump4Deriv2 1 (γ 1)) • p₁) γ := by
    have hp0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ bump4 1 (x 1))
        (bump4Deriv 1 (γ 1) • p₁) γ := by
      simpa [zero_add] using hp
    have hp'0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ bump4Deriv 1 (x 1))
        (bump4Deriv2 1 (γ 1) • p₁) γ := by
      simpa [zero_add] using hp'
    refine ((hp0.const_sub (obsD obs 1)).mul hp'0).congr_fderiv ?_
    ext v; simp; ring
  exact hasFDerivAt_vec2 hd₀ hd₁

private lemma l2_measurable_score (γ : EuclideanSpace ℝ (Fin 2)) :
    Measurable (fun obs ↦ sampleScoreDiff l2Model γ obs) := by
  have ha := measurable_obsD (d := 2) 0
  have hb := measurable_obsD (d := 2) 1
  rw [show (fun obs ↦ sampleScoreDiff l2Model γ obs) = fun obs ↦
      (obsD obs 0 - γ 0) • e₀ +
        ((obsD obs 1 - bump4 1 (γ 1)) * bump4Deriv 1 (γ 1)) • e₁ from
    funext fun obs ↦ by rw [l2_sampleScoreDiff_eq, toLp_eq_smul_add]]
  exact ((ha.sub_const _).smul_const e₀).add (((hb.sub_const _).mul_const _).smul_const e₁)

private lemma l2_memLp_score (γ : EuclideanSpace ℝ (Fin 2)) :
    MemLp (sampleScoreDiff l2Model γ) 2 (gpmMu 2) := by
  rw [show sampleScoreDiff l2Model γ = fun obs ↦
      (obsD obs 0 - γ 0) • e₀ +
        ((obsD obs 1 - bump4 1 (γ 1)) * bump4Deriv 1 (γ 1)) • e₁ from
    funext fun obs ↦ by rw [l2_sampleScoreDiff_eq, toLp_eq_smul_add]]
  exact (memLp_smul_const ((gpm_obsD_memLp 2 0).sub (memLp_const _)) e₀).add
    (memLp_smul_const (((gpm_obsD_memLp 2 1).sub (memLp_const _)).mul_const _) e₁)

private lemma l2_popGrad_eq (γ : EuclideanSpace ℝ (Fin 2)) :
    popGrad l2Model (gpmMu 2) γ =
      WithLp.toLp 2 ![-γ 0, -bump4 1 (γ 1) * bump4Deriv 1 (γ 1)] := by
  have h0i : Integrable (fun obs : PerturbTrainingObs 2 2 1 1 ↦ obsD obs 0) (gpmMu 2) :=
    (gpm_obsD_memLp 2 0).integrable one_le_two
  have h1i : Integrable (fun obs : PerturbTrainingObs 2 2 1 1 ↦ obsD obs 1) (gpmMu 2) :=
    (gpm_obsD_memLp 2 1).integrable one_le_two
  have ht0 : Integrable (fun obs ↦ (obsD obs 0 - γ 0) • e₀) (gpmMu 2) :=
    (h0i.sub (integrable_const _)).smul_const e₀
  have ht1 : Integrable (fun obs ↦
      ((obsD obs 1 - bump4 1 (γ 1)) * bump4Deriv 1 (γ 1)) • e₁) (gpmMu 2) :=
    ((h1i.sub (integrable_const _)).mul_const _).smul_const e₁
  rw [popGrad_def]
  simp_rw [l2_sampleScoreDiff_eq, toLp_eq_smul_add]
  rw [integral_add ht0 ht1, integral_smul_const, integral_smul_const,
    integral_sub h0i (integrable_const _), gpm_integral_obsD_eq_zero 2 0,
    integral_mul_const, integral_sub h1i (integrable_const _), gpm_integral_obsD_eq_zero 2 1]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, zero_sub, neg_mul]

private lemma l2_stationarySet_eq :
    stationarySet l2Model (gpmMu 2) l1Gamma = segSet2D 0 1 := by
  ext γ; rw [mem_stationarySet_iff, l2_popGrad_eq, mem_segSet2D_iff]; constructor
  · rintro ⟨_, h0⟩
    have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    have h01 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply] at h00 h01
    have hprod : bump4 1 (γ 1) * bump4Deriv 1 (γ 1) = 0 := by linarith
    have hsq : (γ 1) ^ 2 ≤ 1 := by
      rcases mul_eq_zero.mp hprod with hA | hB
      · exact bump4_eq_zero_iff.mp hA
      · exact (bump4Deriv_eq_zero_iff (by norm_num : (0 : ℝ) < 1)).mp hB
    exact ⟨by linarith, (sq_le_sq_iff_abs (by norm_num : (0 : ℝ) ≤ 1)).mp (by simpa using hsq)⟩
  · rintro ⟨h0, h1⟩
    have hsq : (γ 1) ^ 2 ≤ 1 := by
      simpa using (sq_le_sq_iff_abs (by norm_num : (0 : ℝ) ≤ 1)).mpr h1
    refine ⟨mem_boxSet2D_iff.mpr ⟨by simp [h0], by linarith⟩, ?_⟩
    ext i; fin_cases i <;> simp [h0, bump4_eq_zero hsq, bump4Deriv_eq_zero hsq]

private lemma l2_assCompact : AssCompact l2Model (gpmMu 2) l1Gamma := by
  rw [assCompact_iff]
  refine ⟨boxSet2D_isCompact 0 2, fun γ hγ ↦ ?_⟩
  rw [l2_stationarySet_eq, mem_segSet2D_iff] at hγ
  exact mem_interior_boxSet2D (by simp [hγ.1]) (by linarith [hγ.2])

private lemma l2_assSmoothJ : AssSmoothJ l2Model (gpmMu 2) l1Gamma l1Gamma0 := by
  have hstat_sub : stationarySet l2Model (gpmMu 2) l1Gamma ⊆ l1Gamma0 := fun γ hγ ↦ by
    rw [l2_stationarySet_eq, mem_segSet2D_iff] at hγ
    rw [Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) (by norm_num),
      EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, hγ.1]
    nlinarith [sq_abs (γ 1), abs_nonneg (γ 1), hγ.2]
  let D : PerturbTrainingObs 2 2 1 1 → ℝ :=
    fun obs ↦ |obsD obs 0| + 1024 * |obsD obs 1| + 262146
  have hD_int : Integrable D (gpmMu 2) :=
    (((gpm_obsD_memLp 2 0).integrable one_le_two).norm.add
      (((gpm_obsD_memLp 2 1).integrable one_le_two).norm.const_mul 1024)).add
      (integrable_const _)
  let Mₑ : ℝ := ‖clmE 0 0‖ + ‖clmE 0 1‖ + ‖clmE 1 0‖ + ‖clmE 1 1‖
  let C' : ℝ := 131072 ^ 2 + 65536 * 229376 + 1
  let D' : PerturbTrainingObs 2 2 1 1 → ℝ :=
    fun obs ↦ (229376 * |obsD obs 1| + C') * Mₑ
  have hD'_lp : MemLp D' 2 (gpmMu 2) :=
    (((gpm_obsD_memLp 2 1).norm.const_mul 229376).add (memLp_const C')).mul_const Mₑ
  rw [assSmoothJ_iff]
  refine ⟨Metric.isOpen_ball, hstat_sub, fun obs ↦ (continuous_iff_continuousAt.mpr fun γ ↦
      (l2_sampleScoreDiff_hasFDerivAt γ obs).continuousAt).continuousOn,
    fun γ _ ↦ l2_measurable_score γ, ⟨D, hD_int, fun γ hγ obs ↦ ?_⟩,
    fun γ _ ↦ l2_memLp_score γ, l2Psi', fun γ _ obs ↦ l2_sampleScoreDiff_hasFDerivAt γ obs,
    fun obs ↦ ?_, fun γ _ ↦ ?_, ⟨D', hD'_lp, fun γ hγ obs ↦ ?_⟩⟩
  · rw [mem_boxSet2D_iff, sub_zero] at hγ
    obtain ⟨hb, hb', _⟩ := bump4_bounds (rSq := 1) (by norm_num) (by norm_num : (0 : ℝ) ≤ 2) hγ.2
    have hb_nn := bump4_nonneg 1 (γ 1)
    have hc0 : |obsD obs 0 - γ 0| ≤ |obsD obs 0| + 2 :=
      (abs_sub _ _).trans (add_le_add le_rfl hγ.1)
    have hc1 : |(obsD obs 1 - bump4 1 (γ 1)) * bump4Deriv 1 (γ 1)| ≤
        1024 * |obsD obs 1| + 262144 := by
      rw [abs_mul]
      calc |obsD obs 1 - bump4 1 (γ 1)| * |bump4Deriv 1 (γ 1)|
        _ ≤ (|obsD obs 1| + 2 ^ 8) * (8 * 2 ^ 7) := mul_le_mul
            ((abs_sub _ _).trans (add_le_add le_rfl (by rwa [abs_of_nonneg hb_nn])))
            hb' (abs_nonneg _) (by positivity)
        _ = 1024 * |obsD obs 1| + 262144 := by ring
    rw [l2_sampleScoreDiff_eq]; refine (norm_toLp2_le _ _).trans ?_
    dsimp only [D]; change _ ≤ |obsD obs 0| + 1024 * |obsD obs 1| + 262146; linarith
  · have hc1 : Continuous (fun γ : EuclideanSpace ℝ (Fin 2) ↦ γ 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous
    have hb := (continuous_bump4 1).comp hc1
    have hb' := (continuous_bump4Deriv 1).comp hc1
    have hb'' := (continuous_bump4Deriv2 1).comp hc1
    exact continuousOn_matCLM continuousOn_const continuousOn_const continuousOn_const
      (((hb'.pow 2).neg.add ((continuous_const.sub hb).mul hb'')).continuousOn)
  · exact measurable_matCLM measurable_const measurable_const measurable_const
      (measurable_const.add (((measurable_obsD 1).sub_const _).mul_const _))
  · have hγ_norm : ‖γ‖ < 4 := by simpa [Metric.mem_ball, dist_zero_right] using hγ
    have hγ1 : |γ 1| ≤ 4 := by
      simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le γ 1).trans hγ_norm.le
    obtain ⟨hb, hb', hb''⟩ := bump4_bounds (rSq := 1) (by norm_num) (by norm_num : (0 : ℝ) ≤ 4) hγ1
    have hb_nn := bump4_nonneg 1 (γ 1)
    have h00 : |(-1 : ℝ)| ≤ 229376 * |obsD obs 1| + C' := by
      rw [abs_neg, abs_one]; dsimp only [C']; linarith [abs_nonneg (obsD obs 1)]
    have h01 : |(0 : ℝ)| ≤ 229376 * |obsD obs 1| + C' := by
      rw [abs_zero]; dsimp only [C']; positivity
    have h11 : |-(bump4Deriv 1 (γ 1)) ^ 2 +
        (obsD obs 1 - bump4 1 (γ 1)) * bump4Deriv2 1 (γ 1)| ≤
        229376 * |obsD obs 1| + C' := by
      have hsq : |-(bump4Deriv 1 (γ 1)) ^ 2| ≤ 131072 ^ 2 := by
        rw [abs_neg, abs_pow]
        calc |bump4Deriv 1 (γ 1)| ^ 2 ≤ (8 * 4 ^ 7) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hb' 2
          _ = 131072 ^ 2 := by norm_num
      have hrem : |(obsD obs 1 - bump4 1 (γ 1)) * bump4Deriv2 1 (γ 1)| ≤
          (|obsD obs 1| + 65536) * 229376 := by
        rw [abs_mul]
        calc |obsD obs 1 - bump4 1 (γ 1)| * |bump4Deriv2 1 (γ 1)|
          _ ≤ (|obsD obs 1| + 4 ^ 8) * (56 * 4 ^ 6) := mul_le_mul
              ((abs_sub _ _).trans (add_le_add le_rfl (by rwa [abs_of_nonneg hb_nn])))
              hb'' (abs_nonneg _) (by positivity)
          _ = (|obsD obs 1| + 65536) * 229376 := by norm_num
      refine (abs_add_le _ _).trans ?_; dsimp only [C']; linarith
    exact norm_matCLM_le_of_bounds h00 h01 h01 h11

private lemma l2_hessMat_eq {γStar : EuclideanSpace ℝ (Fin 2)}
    (hγ : γStar ∈ stationarySet l2Model (gpmMu 2) l1Gamma) :
    hessMat l2Model (gpmMu 2) γStar = ceH := by
  rw [l2_stationarySet_eq, mem_segSet2D_iff] at hγ
  have hsq : (γStar 1) ^ 2 ≤ 1 := by
    simpa using (sq_le_sq_iff_abs (by norm_num : (0 : ℝ) ≤ 1)).mpr hγ.2
  have hclm (obs : PerturbTrainingObs 2 2 1 1) :
      l2Psi' γStar obs = Matrix.toEuclideanCLM (𝕜 := ℝ) ceH := by
    ext v i
    have hpsi : l2Psi' γStar obs = matCLM (-1) 0 0 0 := by
      simp [l2Psi', bump4_eq_zero hsq, bump4Deriv_eq_zero hsq, bump4Deriv2_eq_zero hsq]
    rw [hpsi, matCLM_apply, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply]
    fin_cases i <;> simp [ceH_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hpop : popHessian l2Model (gpmMu 2) γStar = Matrix.toEuclideanCLM (𝕜 := ℝ) ceH := by
    rw [popHessian_def]
    simp_rw [fun obs ↦ (l2_sampleScoreDiff_hasFDerivAt γStar obs).fderiv, hclm]
    simp
  rw [hessMat_def, hpop, (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm_apply_apply]

private lemma l2_assHessian : AssHessian l2Model (gpmMu 2) l1Gamma ceQ :=
  ce_assHessian_of l2Model (gpmMu 2) l1Gamma l1Gamma0 0 1 l2_assSmoothJ l2_stationarySet_eq
    fun _ h ↦ l2_hessMat_eq h

/-- **Counterexample 2 to unguarded Lemma 1(ii) (`lem: unique_iden`, Appendix C, L1418–1424)**:
Constructs a normalized Gaussian `ContinuousPerturbModel`, observation process `(P, Z, μ)`
satisfying `HasPerturbedDGP` across all of `Γ*`, `Γ = boxSet2D 0 2`, `Γ₀ = Metric.ball 0 4`, and
`Q = ceQ` satisfying all hypotheses of `AssCompact`, `AssSmoothJ`, `AssHessian`, Hessian symmetry,
alignment `(1 - Q Qᵀ) H(γ*) = 0`, constant `H* = !![-1]`, and singleton projection
`Qᵀ Γ* = {![0]}`, yet `γ = (0, 2) ∈ Γ` has unique nearest point `γ* = (0, 1) ∈ Γ*` with
`paramSetDist γ Γ* = 1 ≠ 0 = ‖Qᵀ (γ - γ*)‖`. -/
theorem erratum_lemma1_part2_counterexample :
    ∃ (M : ContinuousPerturbModel (EuclideanSpace ℝ (Fin 2)) ℝ ℝ 2 2 1 1)
      (μ : Measure (PerturbTrainingObs 2 2 1 1))
      (Γ Γ₀ : Set (EuclideanSpace ℝ (Fin 2))) (Q : Matrix (Fin 2) (Fin 1) ℝ)
      (γ γStar : EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure μ ∧ (stationarySet M μ Γ).Nonempty ∧
      (∃ (P : Measure (ℕ → GPMOmega 2))
        (Z : ℕ → (ℕ → GPMOmega 2) → PerturbTrainingObs 2 2 1 1),
        IsProbabilityMeasure P ∧ iIndepFun Z P ∧ (∀ i, IdentDistrib (Z i) (Z 0) P P) ∧
        P.map (Z 0) = μ ∧
        (∀ γStar ∈ stationarySet M μ Γ, ∀ n : ℕ,
          HasPerturbedDGP M γStar P (fun i : Fin n ↦ Z i.1))) ∧
      AssCompact M μ Γ ∧ AssSmoothJ M μ Γ Γ₀ ∧ AssHessian M μ Γ Q ∧
      (∀ w ∈ stationarySet M μ Γ, (hessMat M μ w).IsSymm) ∧
      (∀ w ∈ stationarySet M μ Γ, (1 - Q * Qᵀ) * hessMat M μ w = 0) ∧
      (∀ w ∈ stationarySet M μ Γ, Qᵀ * hessMat M μ w * Q = !![-1]) ∧
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ Qᵀ *ᵥ w.ofLp) '' stationarySet M μ Γ = {![0]} ∧
      γ ∈ Γ ∧ γStar ∈ stationarySet M μ Γ ∧
      (∀ x ∈ stationarySet M μ Γ, dist γ γStar ≤ dist γ x) ∧
      (∀ x ∈ stationarySet M μ Γ, dist γ x ≤ dist γ γStar → x = γStar) ∧
      paramSetDist γ (stationarySet M μ Γ) = 1 ∧
      ‖Qᵀ.toEuclideanLin (γ - γStar)‖ = 0 ∧
      ‖Qᵀ.toEuclideanLin (γ - γStar)‖ ≠ paramSetDist γ (stationarySet M μ Γ) ∧
      Q * Qᵀ ≠ 1 ∧
      ¬ ∃ u : Fin 1 → ℝ, Q *ᵥ u = (γ - γStar).ofLp := by
  let γ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 2]
  let γStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hstat_ne : (stationarySet l2Model (gpmMu 2) l1Gamma).Nonempty := by
    rw [l2_stationarySet_eq, segSet2D_def]; exact ⟨γStar, by simp [γStar]⟩
  have hγ_mem : γ ∈ l1Gamma := by simp [l1Gamma, γ]
  have hγStar_mem : γStar ∈ stationarySet l2Model (gpmMu 2) l1Gamma := by
    rw [l2_stationarySet_eq, mem_segSet2D_iff]; simp [γStar]
  have hdist_sq (x : EuclideanSpace ℝ (Fin 2)) : dist γ x ^ 2 = (x 0) ^ 2 + (2 - x 1) ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, γ]
  have hdist1 : dist γ γStar = 1 := by
    have hsq : dist γ γStar ^ 2 = 1 ^ 2 := by rw [hdist_sq]; simp [γStar]; norm_num
    nlinarith [dist_nonneg (x := γ) (y := γStar)]
  have hge1 : ∀ x ∈ stationarySet l2Model (gpmMu 2) l1Gamma, 1 ≤ dist γ x := fun x hx ↦ by
    rw [l2_stationarySet_eq, mem_segSet2D_iff] at hx
    have hsq : 1 ^ 2 ≤ dist γ x ^ 2 := by
      rw [hdist_sq, hx.1]; nlinarith [(abs_le.mp hx.2).2]
    nlinarith [dist_nonneg (x := γ) (y := x)]
  have huniq : ∀ x ∈ stationarySet l2Model (gpmMu 2) l1Gamma,
      dist γ x ≤ dist γ γStar → x = γStar := by
    intro x hx hle; rw [l2_stationarySet_eq, mem_segSet2D_iff] at hx
    have hle' : dist γ x ≤ 1 := hle.trans_eq hdist1
    have hsq : (x 0) ^ 2 + (2 - x 1) ^ 2 ≤ 1 := by
      rw [← hdist_sq]; nlinarith [dist_nonneg (x := γ) (y := x)]
    rw [hx.1] at hsq
    have hx1 : x 1 = 1 := by nlinarith [(abs_le.mp hx.2).2]
    ext i; fin_cases i <;> simp [γStar, hx.1, hx1]
  have hdist_param : paramSetDist γ (stationarySet l2Model (gpmMu 2) l1Gamma) = 1 := by
    apply le_antisymm
    · exact (paramSetDist_le_dist_of_mem hγStar_mem).trans_eq hdist1
    · rw [paramSetDist_def, Metric.le_infDist hstat_ne]; exact hge1
  have hproj0 : ‖ceQᵀ.toEuclideanLin (γ - γStar)‖ = 0 := by
    have hz : ceQᵀ.toEuclideanLin (γ - γStar) = 0 := by
      ext i; fin_cases i
      simp [ceQ_def, Matrix.toLpLin_apply, γ, γStar]
    rw [hz, norm_zero]
  have him : (fun w : EuclideanSpace ℝ (Fin 2) ↦ ceQᵀ *ᵥ w.ofLp) ''
      stationarySet l2Model (gpmMu 2) l1Gamma = {![0]} := by
    ext v; simp only [mem_image, mem_singleton_iff]; constructor
    · rintro ⟨w, hw, rfl⟩; rw [l2_stationarySet_eq, mem_segSet2D_iff] at hw
      ext i; fin_cases i; simp [ceQ_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hw.1]
    · rintro rfl; refine ⟨γStar, hγStar_mem, ?_⟩
      ext i; fin_cases i; simp [ceQ_def, γStar, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hdgp : ∀ w ∈ stationarySet l2Model (gpmMu 2) l1Gamma, ∀ n : ℕ,
      HasPerturbedDGP l2Model w (gpmP 2) (fun i : Fin n ↦ gpmZ 2 i.1) := fun w hw n ↦ by
    rw [l2_stationarySet_eq, mem_segSet2D_iff] at hw
    have hsq : (w 1) ^ 2 ≤ 1 := by
      simpa using (sq_le_sq_iff_abs (by norm_num : (0 : ℝ) ≤ 1)).mpr hw.2
    refine gp_hasPerturbedDGP l2_hm_fderiv l2_hm_cont w (fun j ↦ ?_) n
    fin_cases j
    · simp [l2M, hw.1]
    · simp [l2M, bump4_eq_zero hsq]
  refine ⟨l2Model, gpmMu 2, l1Gamma, l1Gamma0, ceQ, γ, γStar, inferInstance, hstat_ne,
    ⟨gpmP 2, gpmZ 2, inferInstance, gpmZ_indep 2, gpmZ_ident 2, gpmZ_map 2 0, hdgp⟩,
    l2_assCompact, l2_assSmoothJ, l2_assHessian,
    fun _ h ↦ by rw [l2_hessMat_eq h]; exact ceH_isSymm,
    fun _ h ↦ by rw [l2_hessMat_eq h]; exact ceQ_align_ceH,
    fun _ h ↦ by rw [l2_hessMat_eq h]; exact ceQ_mul_ceH_mul_ceQ, him, hγ_mem, hγStar_mem,
    fun x hx ↦ hdist1.symm ▸ hge1 x hx, huniq, hdist_param, hproj0,
    by rw [hproj0, hdist_param]; norm_num,
    fun h ↦ by
      have h11 := congrFun (congrFun h 1) 1; simp [ceQ_def, Matrix.mul_apply] at h11,
    fun ⟨u, hu⟩ ↦ by
      have h1 := congrFun hu 1
      simp [ceQ_def, γ, γStar, Matrix.mulVec, dotProduct] at h1; norm_num at h1⟩

end Counterexample2

/-! ### 3. General Boundary Impossibility for Lemma 1(ii) (`lem: unique_iden`) -/

section BoundaryImpossibility

/-- **General boundary impossibility for Lemma 1(ii) (`lem: unique_iden`, Appendix C,
lines 1418–1424)**: for any `r₀ < p`, compact `Γ`, nonempty closed `Γ* ⊆ interior Γ`
(Assumption `ass: compact`, lines 487–490), and matrix `Q : Matrix (Fin p) (Fin r₀) ℝ` whose
transpose projection `Qᵀ` collapses `Γ*` to a singleton, there exist `γ ∈ Γ` and a nearest point
`γ* ∈ Γ*` minimizing `dist γ` on `Γ*` such that `‖Qᵀ.toEuclideanLin (γ - γ*)‖ < d(γ, Γ*)`.
Thus even assuming `Qᵀ Q = 1` cannot rescue Lemma 1(ii) in the over-parameterized regime `r₀ < p`,
because `ker Qᵀ ≠ ⊥` always permits stepping out of `Γ*` inside `interior Γ` along `ker Qᵀ`. -/
theorem erratum_lemma1_part2_boundary_impossibility
    {p r₀ : ℕ} (hr₀_lt : r₀ < p)
    {Γ ΓStar : Set (EuclideanSpace ℝ (Fin p))}
    (hΓ_comp : IsCompact Γ) (hΓStar_ne : ΓStar.Nonempty) (hΓStar_closed : IsClosed ΓStar)
    (hΓStar_sub : ΓStar ⊆ interior Γ)
    {Q : Matrix (Fin p) (Fin r₀) ℝ}
    (hQ_const : ∀ γ₁ ∈ ΓStar, ∀ γ₂ ∈ ΓStar, Qᵀ *ᵥ γ₁.ofLp = Qᵀ *ᵥ γ₂.ofLp) :
    ∃ γ ∈ Γ, ∃ γStar ∈ ΓStar,
      (∀ w ∈ ΓStar, dist γ γStar ≤ dist γ w) ∧
      ‖Qᵀ.toEuclideanLin (γ - γStar)‖ < paramSetDist γ ΓStar := by
  have hrank_null := LinearMap.finrank_range_add_finrank_ker Qᵀ.toEuclideanLin
  have hrange_le : Module.finrank ℝ (LinearMap.range Qᵀ.toEuclideanLin) ≤ r₀ := by
    calc
      Module.finrank ℝ (LinearMap.range Qᵀ.toEuclideanLin)
        ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin r₀)) :=
          Submodule.finrank_le (LinearMap.range Qᵀ.toEuclideanLin)
      _ = r₀ := finrank_euclideanSpace_fin
  have hdom : Module.finrank ℝ (EuclideanSpace ℝ (Fin p)) = p :=
    finrank_euclideanSpace_fin
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker Qᵀ.toEuclideanLin) := by
    omega
  have hker_ne_bot : LinearMap.ker Qᵀ.toEuclideanLin ≠ ⊥ := by
    intro hbot
    have hzero : Module.finrank ℝ (LinearMap.ker Qᵀ.toEuclideanLin) = 0 :=
      Submodule.finrank_eq_zero.mpr hbot
    omega
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
  have hv_map : Qᵀ.toEuclideanLin v = 0 := LinearMap.mem_ker.mp hv_ker
  have hΓStar_comp : IsCompact ΓStar :=
    hΓ_comp.of_isClosed_subset hΓStar_closed (hΓStar_sub.trans interior_subset)
  have hinner_cont : Continuous (fun x : EuclideanSpace ℝ (Fin p) ↦ ⟪x, v⟫_ℝ) :=
    continuous_id.inner continuous_const
  obtain ⟨γ_bd, hγ_bd_mem, hγ_bd_max⟩ :=
    hΓStar_comp.exists_isMaxOn hΓStar_ne hinner_cont.continuousOn
  obtain ⟨ε, hε_pos, hball⟩ :=
    Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp (hΓStar_sub hγ_bd_mem))
  have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let t : ℝ := (ε / 2) / ‖v‖
  have ht_pos : 0 < t := div_pos (half_pos hε_pos) hv_norm_pos
  let γ : EuclideanSpace ℝ (Fin p) := γ_bd + t • v
  have hγ_ball : γ ∈ Metric.ball γ_bd ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : γ - γ_bd = t • v := by simp [γ]
    rw [hsub, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have hmul : t * ‖v‖ = ε / 2 := div_mul_cancel₀ (ε / 2) hv_norm_pos.ne'
    linarith
  have hγ_mem : γ ∈ Γ := hball hγ_ball
  have hγ_not_mem : γ ∉ ΓStar := by
    intro hmem
    have hle : ⟪γ, v⟫_ℝ ≤ ⟪γ_bd, v⟫_ℝ := hγ_bd_max hmem
    have hv_sq : 0 < ⟪v, v⟫_ℝ := by
      rw [real_inner_self_eq_norm_sq]
      exact sq_pos_of_pos hv_norm_pos
    have hinner_γ : ⟪γ, v⟫_ℝ = ⟪γ_bd, v⟫_ℝ + t * ⟪v, v⟫_ℝ := by
      dsimp only [γ]
      rw [inner_add_left, real_inner_smul_left]
    linarith [mul_pos ht_pos hv_sq]
  have hdist_cont : Continuous (fun w : EuclideanSpace ℝ (Fin p) ↦ dist γ w) :=
    continuous_const.dist continuous_id
  obtain ⟨γStar, hγStar_mem, hγStar_min⟩ :=
    hΓStar_comp.exists_isMinOn hΓStar_ne hdist_cont.continuousOn
  have hdist_pos : 0 < paramSetDist γ ΓStar := by
    rw [paramSetDist_def]
    exact (hΓStar_closed.notMem_iff_infDist_pos hΓStar_ne).mp hγ_not_mem
  have hproj_zero : Qᵀ.toEuclideanLin (γ - γStar) = 0 := by
    have hdiff : γ - γStar = (γ_bd - γStar) + t • v := by
      dsimp only [γ]
      abel
    have hconst : Qᵀ.toEuclideanLin (γ_bd - γStar) = 0 := by
      rw [map_sub, sub_eq_zero]
      change Matrix.toLpLin 2 2 Qᵀ γ_bd = Matrix.toLpLin 2 2 Qᵀ γStar
      rw [Matrix.toLpLin_apply, Matrix.toLpLin_apply, hQ_const γ_bd hγ_bd_mem γStar hγStar_mem]
    rw [hdiff, map_add, map_smul, hconst, hv_map, smul_zero, add_zero]
  refine ⟨γ, hγ_mem, γStar, hγStar_mem, fun w hw ↦ hγStar_min hw, ?_⟩
  rw [hproj_zero, norm_zero]
  exact hdist_pos

end BoundaryImpossibility

end Papers.arxiv_2605_13284
