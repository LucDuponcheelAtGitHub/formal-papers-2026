module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Witold Bednorz, Rafał Martynek, Rafał
   Meller, "Operator-norm Sudakov minoration for Gaussian chaos of order two",
   arXiv:2609.23558 (v2), https://arxiv.org/abs/2609.23558. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23558.CoisometryEntropy

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Adaptive Gaussian Experiment and Weighted Entropy Inequality for Coisometries

This module completes the proof of the weighted conditional-entropy inequality for separated
coisometries (`arXiv:2609.23558v2`, Section 2, Theorem 2.1) in Lean with standard Lean axioms:

1. **Single-query potential, Shannon, and conditional-entropy drift**: along any active Gaussian
   query along a unit direction $x \in S^{r-1}$ with posterior row variance $v(\nu) > \kappa > 0$,
   the weighted potential $\phi(\nu)$ drops by at least $(\kappa^2 / 16) \sum_i \nu_i \lambda_i$,
   the unweighted Shannon entropy $S(\nu)$ drops by at least $\kappa^2 / 16$, and the conditional
   entropy $H_W(\nu)$ drops by at most $\sum_i \nu_i \lambda_i$, making $H_W - (16/\kappa^2)\phi$
   a submartingale.
2. **Query-block accumulation**: across up to $Q$ Gaussian queries in `queryBlockOp`, boundedness
   of $S(\nu) \le \log m$ controls the continuation probability, while the Frobenius bias-variance
   identity yields at least $\kappa$ progress in posterior matrix variance
   $V(\nu) = r - \|M(\nu)\|_{\mathrm{HS}}^2$ whenever the block stops within $Q$ steps.
3. **Direction net and multi-round adaptive experiment**: using a $\delta/8$-net of the unit sphere
   $S^{r-1}$ of cardinality at most $(1 + 16/\delta)^r$ and finite round/query truncations, we
   obtain Theorem 2.1 in general (`coisometry_condEntropyReal_le`), stationary
   (`coisometry_stationary_condEntropy_le`), and stationary matrix
   (`coisometry_stationary_matrix_entropy_le`) forms with constants depending solely on $\delta$.

## Main declarations

- `Papers.arxiv_2609_23558.queryStep_potential_drop`,
  `Papers.arxiv_2609_23558.queryStep_shannon_drop`,
  `Papers.arxiv_2609_23558.queryStep_condEnt_drop_le`,
  `Papers.arxiv_2609_23558.queryStep_var_drop`
- `Papers.arxiv_2609_23558.exists_unit_direction_net`
- `Papers.arxiv_2609_23558.coisometry_condEntropyReal_le`,
  `Papers.arxiv_2609_23558.coisometry_stationary_condEntropy_le`,
  `Papers.arxiv_2609_23558.coisometry_stationary_matrix_entropy_le`

## Source correspondence

- `nowy_operator_sudakov_gaussian_chaos.tex`,
  `\label{sec:information}`:
  - `\label{eq:direction-alphabet}`, `\label{eq:direction-witness}`:
    `exists_unit_direction_net`.
  - `\label{eq:query-count}`, `\label{eq:local-information-charge}`:
    `queryStep_potential_drop`, `queryStep_shannon_drop`, `queryStep_condEnt_drop_le`,
    `queryStep_var_drop`.
  - `\label{thm:entropy}`,
    `\label{eq:stationary-entropy}`: `coisometry_condEntropyReal_le`,
    `coisometry_stationary_condEntropy_le`, `coisometry_stationary_matrix_entropy_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2609_23558

/-! ### 1. Single-Query Potential, Shannon, Conditional-Entropy, and Variance Drift -/

section SingleQueryDrift

private lemma posteriorMeanMat_eq {r n m : ℕ} (U : Fin m → Matrix (Fin r) (Fin n) ℝ)
    (ν : Fin m → ℝ) :
    posteriorMeanMat U ν = ∑ i : Fin m, ν i • U i := rfl

private lemma queryDirDensity_eq {r n m : ℕ} (U : Fin m → Matrix (Fin r) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin r)) (i : Fin m) (y : EuclideanSpace ℝ (Fin n)) :
    queryDirDensity U x i y =
      TauCeti.Probability.multivariateGaussianPDFReal ((U i)ᵀ.toEuclideanLin x) 1 y := rfl

private lemma posteriorCondEnt_eq {m : ℕ} (W : Fin m → Fin m → ℝ) (ν : Fin m → ℝ) :
    posteriorCondEnt W ν =
      ∑ j : Fin m, ∑ i : Fin m,
        (ν i * W i j) * Real.log ((∑ i' : Fin m, ν i' * W i' j) / (ν i * W i j)) := rfl

private lemma densityBayesUpdate_eq {m : ℕ} {E : Type*} (ν : Fin m → ℝ)
    (g : Fin m → E → ℝ) (y : E) :
    densityBayesUpdate ν g y =
      let gν := ∑ i : Fin m, ν i * g i y
      if gν = 0 then ν else fun i ↦ (ν i * g i y) / gν := rfl

/-- One active Gaussian query along unit direction `x` drops the weighted entropy potential
`φ(ν)` by at least `(κ^2 / 16) * ∑ i, ν i * lam i`. -/
theorem queryStep_potential_drop {r n m : ℕ} {U : Fin m → Matrix (Fin r) (Fin n) ℝ}
    (hU : ∀ i, U i * (U i)ᵀ = 1) {x : EuclideanSpace ℝ (Fin r)} (hx : ‖x‖ = 1)
    {lam ν : Fin m → ℝ} (hlam : ∀ i, 0 ≤ lam i) (hν : IsProbVec ν)
    {κ : ℝ} (hκ0 : 0 < κ) (hκv : κ < 1 - ‖(posteriorMeanMat U ν)ᵀ.toEuclideanLin x‖ ^ 2) :
    (κ ^ 2 / 16) * (∑ i : Fin m, ν i * lam i) ≤
      weightedEntropyPotential lam ν -
        ∫ y, weightedEntropyPotential lam (densityBayesUpdate ν (queryDirDensity U x) y) *
          (∑ j : Fin m, ν j * queryDirDensity U x j y) ∂volume := by
  let g := queryDirDensity U x
  have hg_meas : ∀ i, Measurable (g i) :=
    fun i ↦ TauCeti.Probability.measurable_multivariateGaussianPDFReal _ 1
  have hg_pos : ∀ i y, 0 < g i y := queryDirDensity_pos U x
  have hg_int : ∀ i, Integrable (g i) volume :=
    fun i ↦ (integrable_and_mass_multivariateGaussianPDFReal_one ((U i)ᵀ.toEuclideanLin x)).1
  have hg_mass : ∀ i, ∫ y, g i y ∂volume = 1 :=
    fun i ↦ (integrable_and_mass_multivariateGaussianPDFReal_one ((U i)ᵀ.toEuclideanLin x)).2
  rw [weightedEntropyPotential_sub_density volume hν.1 hν.2 hg_meas hg_pos hg_int hg_mass,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rcases (hν.1 i).eq_or_lt with hνi0 | hνipos
  · simp [← hνi0]
  · have ha : ∀ k : Fin m, ‖(U k)ᵀ.toEuclideanLin x‖ = 1 := fun k ↦ by
      rw [norm_transpose_toEuclideanLin_of_coisometry (hU k), hx]
    have hmean_eq : ∑ j : Fin m, ν j • (U j)ᵀ.toEuclideanLin x =
        (posteriorMeanMat U ν)ᵀ.toEuclideanLin x := by
      simp only [posteriorMeanMat_eq, Matrix.transpose_sum, Matrix.transpose_smul, map_sum,
        LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
    have hkl := toReal_sourcewise_klDiv_ge ha hν.1 hν.2 hκ0 (hmean_eq ▸ hκv) hνipos
    have hwd_eq : ∀ k : Fin m,
        (volume.withDensity fun y ↦ ENNReal.ofReal (g k y)) =
          multivariateGaussian ((U k)ᵀ.toEuclideanLin x) 1 := fun k ↦ by
      have hg_fn : g k = TauCeti.Probability.multivariateGaussianPDFReal
          ((U k)ᵀ.toEuclideanLin x) 1 := funext (queryDirDensity_eq U x k)
      rw [hg_fn, ← TauCeti.Probability.multivariateGaussianPDF_def,
        ← TauCeti.Probability.multivariateGaussian_eq_withDensity
          (Matrix.PosDef.one (n := Fin n)) _]
    have hmix_eq : (volume.withDensity fun y ↦ ENNReal.ofReal (∑ j : Fin m, ν j * g j y)) =
        ∑ j : Fin m, ENNReal.ofReal (ν j) •
          multivariateGaussian ((U j)ᵀ.toEuclideanLin x) 1 := by
      ext s hs
      rw [withDensity_apply _ hs, FunLike.coe_sum, Finset.sum_apply]
      have h1 : ∀ j : Fin m, (ENNReal.ofReal (ν j) •
          multivariateGaussian ((U j)ᵀ.toEuclideanLin x) 1) s =
          ∫⁻ y in s, ENNReal.ofReal (ν j * g j y) ∂volume := fun j ↦ by
        rw [smul_apply, smul_eq_mul, ← hwd_eq j, withDensity_apply _ hs,
          ← lintegral_const_mul _ (hg_meas j).ennreal_ofReal]
        exact lintegral_congr_ae (ae_of_all _ fun y ↦ (ENNReal.ofReal_mul (hν.1 j)).symm)
      simp_rw [h1]
      rw [← lintegral_finsetSum' Finset.univ
        (fun j _ ↦ (Measurable.ennreal_ofReal (by fun_prop)).aemeasurable)]
      refine lintegral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      exact ENNReal.ofReal_sum_of_nonneg
        (fun j _ ↦ mul_nonneg (hν.1 j) (hg_pos j y).le)
    rw [hwd_eq i, hmix_eq]
    calc κ ^ 2 / 16 * (ν i * lam i) = (ν i * lam i) * (κ ^ 2 / 16) := by ring
      _ ≤ (ν i * lam i) * (klDiv (multivariateGaussian ((U i)ᵀ.toEuclideanLin x) 1)
            (∑ j : Fin m, ENNReal.ofReal (ν j) •
              multivariateGaussian ((U j)ᵀ.toEuclideanLin x) 1)).toReal :=
          mul_le_mul_of_nonneg_left hkl (mul_nonneg hνipos.le (hlam i))

/-- One active Gaussian query drops the unweighted Shannon entropy `S(ν)` by at least `κ^2 / 16`. -/
theorem queryStep_shannon_drop {r n m : ℕ} {U : Fin m → Matrix (Fin r) (Fin n) ℝ}
    (hU : ∀ i, U i * (U i)ᵀ = 1) {x : EuclideanSpace ℝ (Fin r)} (hx : ‖x‖ = 1)
    {ν : Fin m → ℝ} (hν : IsProbVec ν)
    {κ : ℝ} (hκ0 : 0 < κ) (hκv : κ < 1 - ‖(posteriorMeanMat U ν)ᵀ.toEuclideanLin x‖ ^ 2) :
    κ ^ 2 / 16 ≤
      posteriorShannon ν -
        ∫ y, posteriorShannon (densityBayesUpdate ν (queryDirDensity U x) y) *
          (∑ j : Fin m, ν j * queryDirDensity U x j y) ∂volume := by
  have h := queryStep_potential_drop hU hx (lam := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
    hν hκ0 hκv
  simp only [mul_one, hν.2] at h
  exact h

/-- One Gaussian query along unit direction `x` reduces `posteriorCondEnt W ν` by at most
`∑ i, ν i * ‖(1/2) • ∑ j, W i j • ((U i - U j) * (U i - U j)ᵀ)‖`. -/
theorem queryStep_condEnt_drop_le {r n m : ℕ} (U : Fin m → Matrix (Fin r) (Fin n) ℝ)
    {x : EuclideanSpace ℝ (Fin r)} (hx : ‖x‖ = 1)
    {W : Fin m → Fin m → ℝ} (hW0 : ∀ i j, 0 ≤ W i j) (hW1 : ∀ i, ∑ j, W i j = 1)
    {ν : Fin m → ℝ} (hν : IsProbVec ν) :
    posteriorCondEnt W ν -
        ∫ y, posteriorCondEnt W (densityBayesUpdate ν (queryDirDensity U x) y) *
          (∑ k : Fin m, ν k * queryDirDensity U x k y) ∂volume ≤
      ∑ i : Fin m, ν i *
        ‖(1 / 2 : ℝ) • ∑ j : Fin m, W i j • ((U i - U j) * (U i - U j)ᵀ)‖ := by
  by_cases hm0 : m = 0
  · subst hm0; simp [posteriorCondEnt_eq]
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
  let g := queryDirDensity U x
  have hg_pos : ∀ i y, 0 < g i y := queryDirDensity_pos U x
  have hg_meas : ∀ i, Measurable (g i) :=
    fun i ↦ TauCeti.Probability.measurable_multivariateGaussianPDFReal _ 1
  have hg_int : ∀ i, Integrable (g i) volume :=
    fun i ↦ (integrable_and_mass_multivariateGaussianPDFReal_one ((U i)ᵀ.toEuclideanLin x)).1
  have hg_mass : ∀ i, ∫ y, g i y ∂volume = 1 :=
    fun i ↦ (integrable_and_mass_multivariateGaussianPDFReal_one ((U i)ᵀ.toEuclideanLin x)).2
  set gν : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ∑ k : Fin m, ν k * g k y
  have hgν_pos : ∀ y, 0 < gν y := by
    obtain ⟨i₀, hi₀⟩ := exists_pos_of_isProbVec hν
    exact fun y ↦ lt_of_lt_of_le (mul_pos hi₀ (hg_pos i₀ y))
      (Finset.single_le_sum (fun k _ ↦ mul_nonneg (hν.1 k) (hg_pos k y).le) (Finset.mem_univ i₀))
  have hgν_int : Integrable gν volume :=
    integrable_finsetSum Finset.univ fun k _ ↦ (hg_int k).const_mul (ν k)
  have hterm_int : ∀ (j i : Fin m), Integrable (fun y ↦
      (densityBayesUpdate ν g y i * W i j) *
        Real.log ((∑ i' : Fin m, densityBayesUpdate ν g y i' * W i' j) /
          (densityBayesUpdate ν g y i * W i j)) * gν y) volume := fun j i ↦ by
    have hupd_meas : Measurable (fun y ↦ densityBayesUpdate ν g y) := by
      rw [measurable_pi_iff]; intro k
      have hpt : (fun y ↦ densityBayesUpdate ν g y k) = fun y ↦ (ν k * g k y) / gν y := by
        ext y; simp [densityBayesUpdate_eq, gν, (hgν_pos y).ne']
      rw [hpt]
      exact (measurable_const.mul (hg_meas k)).div
        (Finset.measurable_sum Finset.univ fun l _ ↦ measurable_const.mul (hg_meas l))
    have hmeas : Measurable (fun y ↦
        (densityBayesUpdate ν g y i * W i j) *
          Real.log ((∑ i' : Fin m, densityBayesUpdate ν g y i' * W i' j) /
            (densityBayesUpdate ν g y i * W i j)) * gν y) := by
      have hf1 : Measurable (fun y ↦ densityBayesUpdate ν g y i * W i j) :=
        ((measurable_pi_apply i).comp hupd_meas).mul measurable_const
      have hf2 : Measurable (fun y ↦ ∑ i' : Fin m, densityBayesUpdate ν g y i' * W i' j) :=
        Finset.measurable_sum Finset.univ fun i' _ ↦
          ((measurable_pi_apply i').comp hupd_meas).mul measurable_const
      exact (hf1.mul (Real.measurable_log.comp (hf2.div hf1))).mul
        (Finset.measurable_sum Finset.univ fun l _ ↦ measurable_const.mul (hg_meas l))
    refine hgν_int.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    have hgνy := hgν_pos y
    have hνy := isProbVec_densityBayesUpdate hν hg_pos y
    set p := densityBayesUpdate ν g y i * W i j
    set q := ∑ i' : Fin m, densityBayesUpdate ν g y i' * W i' j
    have hp0 : 0 ≤ p := mul_nonneg (hνy.1 i) (hW0 i j)
    have hpq : p ≤ q := Finset.single_le_sum
      (fun i' _ ↦ mul_nonneg (hνy.1 i') (hW0 i' j)) (Finset.mem_univ i)
    have hq1 : q ≤ 1 := by
      calc q ≤ ∑ i' : Fin m, densityBayesUpdate ν g y i' * 1 :=
            Finset.sum_le_sum fun i' _ ↦ mul_le_mul_of_nonneg_left
              (hW1 i' ▸ Finset.single_le_sum (fun j' _ ↦ hW0 i' j') (Finset.mem_univ j)) (hνy.1 i')
        _ = 1 := by simp [hνy.2]
    have hbound : |p * Real.log (q / p)| ≤ 1 := by
      rcases hp0.eq_or_lt with hp_eq | hp_pos
      · simp [← hp_eq]
      · have hq_pos : 0 < q := lt_of_lt_of_le hp_pos hpq
        have hnn : 0 ≤ p * Real.log (q / p) :=
          mul_nonneg hp_pos.le (Real.log_nonneg ((one_le_div hp_pos).mpr hpq))
        rw [abs_of_nonneg hnn]
        have hlt := Real.log_le_sub_one_of_pos (div_pos hq_pos hp_pos)
        have hmul := mul_le_mul_of_nonneg_left hlt hp_pos.le
        rw [mul_sub, mul_div_cancel₀ _ hp_pos.ne', mul_one] at hmul
        linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hgνy]
    exact le_trans (mul_le_mul_of_nonneg_right hbound hgνy.le) (by linarith)
  have hsum_int : ∫ y, posteriorCondEnt W (densityBayesUpdate ν g y) * gν y ∂volume =
      ∑ j : Fin m, ∑ i : Fin m, ∫ y, (densityBayesUpdate ν g y i * W i j) *
        Real.log ((∑ i' : Fin m, densityBayesUpdate ν g y i' * W i' j) /
          (densityBayesUpdate ν g y i * W i j)) * gν y ∂volume := by
    simp_rw [posteriorCondEnt_eq, Finset.sum_mul]
    rw [integral_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun i _ ↦ hterm_int j i]
    exact Finset.sum_congr rfl fun j _ ↦ integral_finsetSum Finset.univ fun i _ ↦ hterm_int j i
  have hcol_bound : ∀ j : Fin m,
      (∑ i : Fin m, (ν i * W i j) * Real.log ((∑ i' : Fin m, ν i' * W i' j) / (ν i * W i j))) -
        (∑ i : Fin m, ∫ y, (densityBayesUpdate ν g y i * W i j) *
          Real.log ((∑ i' : Fin m, densityBayesUpdate ν g y i' * W i' j) /
            (densityBayesUpdate ν g y i * W i j)) * gν y ∂volume) ≤
      ∑ i : Fin m, ν i * W i j * ((1 / 2 : ℝ) *
        ‖(U i)ᵀ.toEuclideanLin x - (U j)ᵀ.toEuclideanLin x‖ ^ 2) := fun j ↦ by
    set B := ∑ i' : Fin m, ν i' * W i' j
    have hB0 : 0 ≤ B := Finset.sum_nonneg fun i' _ ↦ mul_nonneg (hν.1 i') (hW0 i' j)
    rcases hB0.eq_or_lt with hBeq | hBpos
    · have hall : ∀ i, ν i * W i j = 0 := fun i ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ mul_nonneg (hν.1 i') (hW0 i' j)).mp
          hBeq.symm i (Finset.mem_univ i)
      have hint0 : ∀ i, ∫ y, (densityBayesUpdate ν g y i * W i j) *
          Real.log ((∑ i' : Fin m, densityBayesUpdate ν g y i' * W i' j) /
            (densityBayesUpdate ν g y i * W i j)) * gν y ∂volume = 0 := fun i ↦ by
        have hpt0 : ∀ y, densityBayesUpdate ν g y i * W i j = 0 := fun y ↦ by
          have hu : densityBayesUpdate ν g y i * W i j = (ν i * W i j) * g i y / gν y := by
            simp [densityBayesUpdate_eq, gν, (hgν_pos y).ne']; ring
          rw [hu, hall i, zero_mul, zero_div]
        simp [hpt0]
      simp [hall, hint0]
    · set b : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ∑ i' : Fin m, ν i' * W i' j * g i' y
      have hb_pos : ∀ y, 0 < b y := fun y ↦ by
        obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, 0 < ν i₀ * W i₀ j := by
          by_contra hall; push Not at hall
          have h0 : B = 0 := Finset.sum_eq_zero fun i' _ ↦
            le_antisymm (hall i') (mul_nonneg (hν.1 i') (hW0 i' j))
          linarith
        exact lt_of_lt_of_le (mul_pos hi₀ (hg_pos i₀ y))
          (Finset.single_le_sum (fun i' _ ↦ mul_nonneg (mul_nonneg (hν.1 i') (hW0 i' j))
            (hg_pos i' y).le) (Finset.mem_univ i₀))
      have hb_int : Integrable b volume :=
        integrable_finsetSum Finset.univ fun i' _ ↦ (hg_int i').const_mul (ν i' * W i' j)
      have hb_mass : ∫ y, b y ∂volume = B := by
        simp_rw [b]
        rw [integral_finsetSum Finset.univ fun i' _ ↦ (hg_int i').const_mul (ν i' * W i' j)]
        simp_rw [integral_const_mul, hg_mass, mul_one]; rfl
      have hpos1 : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef := Matrix.PosDef.one
      have hlog_ratio : ∀ (i : Fin m) (y : EuclideanSpace ℝ (Fin n)),
          2⁻¹ * (Real.log ((1 : Matrix (Fin n) (Fin n) ℝ).det /
              (1 : Matrix (Fin n) (Fin n) ℝ).det) -
            ⟪y - (U i)ᵀ.toEuclideanLin x,
              (1 : Matrix (Fin n) (Fin n) ℝ)⁻¹.toEuclideanLin (y - (U i)ᵀ.toEuclideanLin x)⟫ +
            ⟪y - (U j)ᵀ.toEuclideanLin x,
              (1 : Matrix (Fin n) (Fin n) ℝ)⁻¹.toEuclideanLin (y - (U j)ᵀ.toEuclideanLin x)⟫) =
          Real.log (g i y / g j y) := by
        intro i y
        have hgi_eq : g i y = (2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2) *
            (1 : Matrix (Fin n) (Fin n) ℝ).det ^ (-(1 : ℝ) / 2) *
            Real.exp (-⟪y - (U i)ᵀ.toEuclideanLin x,
              (1 : Matrix (Fin n) (Fin n) ℝ)⁻¹.toEuclideanLin
                (y - (U i)ᵀ.toEuclideanLin x)⟫ / 2) :=
          congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def
            ((U i)ᵀ.toEuclideanLin x) 1) y
        have hgj_eq : g j y = (2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2) *
            (1 : Matrix (Fin n) (Fin n) ℝ).det ^ (-(1 : ℝ) / 2) *
            Real.exp (-⟪y - (U j)ᵀ.toEuclideanLin x,
              (1 : Matrix (Fin n) (Fin n) ℝ)⁻¹.toEuclideanLin
                (y - (U j)ᵀ.toEuclideanLin x)⟫ / 2) :=
          congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def
            ((U j)ᵀ.toEuclideanLin x) 1) y
        have hc_ne : ((2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2) *
            (1 : Matrix (Fin n) (Fin n) ℝ).det ^ (-(1 : ℝ) / 2)) ≠ 0 := by
          rw [Matrix.det_one]
          positivity
        rw [hgi_eq, hgj_eq, mul_div_mul_left _ _ hc_ne, ← Real.exp_sub, Real.log_exp,
          Matrix.det_one, div_one, Real.log_one]
        ring
      have hkl_ij : ∀ i : Fin m, ∫ y, g i y * Real.log (g i y / g j y) ∂volume =
          (1 / 2 : ℝ) * ‖(U i)ᵀ.toEuclideanLin x - (U j)ᵀ.toEuclideanLin x‖ ^ 2 := fun i ↦ by
        set P_i := multivariateGaussian ((U i)ᵀ.toEuclideanLin x) 1
        set P_j := multivariateGaussian ((U j)ᵀ.toEuclideanLin x) 1
        have hkl_form := InformationTheory.toReal_klDiv_multivariateGaussian_same_cov
          ((U i)ᵀ.toEuclideanLin x) ((U j)ᵀ.toEuclideanLin x) hpos1
        have hone_inv : ∀ v : EuclideanSpace ℝ (Fin n),
            (1 : Matrix (Fin n) (Fin n) ℝ)⁻¹.toEuclideanLin v = v := by
          intro v; rw [inv_one]; ext k; simp
        rw [hone_inv, real_inner_self_eq_norm_sq, norm_sub_rev] at hkl_form
        have hac_ij : P_i ≪ P_j :=
          InformationTheory.multivariateGaussian_absolutelyContinuous_multivariateGaussian
            ((U i)ᵀ.toEuclideanLin x) ((U j)ᵀ.toEuclideanLin x) hpos1 hpos1
        have hllr : llr P_i P_j =ᵐ[volume] fun y ↦ Real.log (g i y / g j y) := by
          filter_upwards [InformationTheory.llr_multivariateGaussian_ae_volume
            ((U i)ᵀ.toEuclideanLin x) ((U j)ᵀ.toEuclideanLin x) hpos1 hpos1] with y hy
          exact hy.trans (hlog_ratio i y)
        have hkl_def := InformationTheory.toReal_klDiv_of_measure_eq hac_ij
          (by rw [measure_univ, measure_univ])
        have hPi_wd : P_i = volume.withDensity (fun y ↦ ENNReal.ofReal (g i y)) := by
          have hg_fn : g i = TauCeti.Probability.multivariateGaussianPDFReal
              ((U i)ᵀ.toEuclideanLin x) 1 := funext (queryDirDensity_eq U x i)
          dsimp [P_i]
          rw [hg_fn, ← TauCeti.Probability.multivariateGaussianPDF_def,
            ← TauCeti.Probability.multivariateGaussian_eq_withDensity hpos1 _]
        rw [hPi_wd, integral_withDensity_eq_integral_toReal_smul (hg_meas i).ennreal_ofReal
            (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), ← hPi_wd] at hkl_def
        have hcongr : ∫ y, (ENNReal.ofReal (g i y)).toReal • llr P_i P_j y ∂volume =
            ∫ y, g i y * Real.log (g i y / g j y) ∂volume := by
          refine integral_congr_ae ?_
          filter_upwards [hllr] with y hy
          rw [ENNReal.toReal_ofReal (hg_pos i y).le, smul_eq_mul, hy]
        linarith
      have h_int_ij : ∀ i : Fin m, Integrable
          (fun y ↦ (ν i * W i j) * g i y * Real.log (g i y / g j y)) volume := fun i ↦ by
        have hllr_int := InformationTheory.integrable_llr_multivariateGaussian
          ((U i)ᵀ.toEuclideanLin x) ((U j)ᵀ.toEuclideanLin x) hpos1 hpos1
        have hPi_wd : multivariateGaussian ((U i)ᵀ.toEuclideanLin x) 1 =
            volume.withDensity (fun y ↦ ENNReal.ofReal (g i y)) := by
          have hg_fn : g i = TauCeti.Probability.multivariateGaussianPDFReal
              ((U i)ᵀ.toEuclideanLin x) 1 := funext (queryDirDensity_eq U x i)
          rw [hg_fn, ← TauCeti.Probability.multivariateGaussianPDF_def,
            ← TauCeti.Probability.multivariateGaussian_eq_withDensity hpos1 _]
        rw [hPi_wd, integrable_withDensity_iff (hg_meas i).ennreal_ofReal
            (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hllr_int
        have hllr : llr (multivariateGaussian ((U i)ᵀ.toEuclideanLin x) 1)
            (multivariateGaussian ((U j)ᵀ.toEuclideanLin x) 1) =ᵐ[volume]
            fun y ↦ Real.log (g i y / g j y) := by
          filter_upwards [InformationTheory.llr_multivariateGaussian_ae_volume
            ((U i)ᵀ.toEuclideanLin x) ((U j)ᵀ.toEuclideanLin x) hpos1 hpos1] with y hy
          exact hy.trans (hlog_ratio i y)
        have h1 : Integrable (fun y ↦ g i y * Real.log (g i y / g j y)) volume := by
          refine hllr_int.congr ?_
          filter_upwards [hllr] with y hy
          rw [← hPi_wd, ENNReal.toReal_ofReal (hg_pos i y).le, hy, mul_comm]
        exact (h1.const_mul (ν i * W i j)).congr (ae_of_all _ fun y ↦ by ring)
      have h_int_b : ∀ i : Fin m, Integrable
          (fun y ↦ (ν i * W i j * g i y) * Real.log (b y / (B * g j y))) volume := by
        intro i
        set A := ν i * W i j
        have hA0 : 0 ≤ A := mul_nonneg (hν.1 i) (hW0 i j)
        rcases hA0.eq_or_lt with hAeq | hApos
        · simp [← hAeq]
        · have hpt_id : ∀ y, A * g i y * Real.log (b y / (B * g j y)) =
              A * g i y * Real.log (g i y / g j y) -
                A * g i y * Real.log (B / A) +
                A * g i y * Real.log (b y / (A * g i y)) := fun y ↦ by
            have hgiy := hg_pos i y; have hgjy := hg_pos j y; have hby := hb_pos y
            have hlog : Real.log (b y / (B * g j y)) =
                Real.log (g i y / g j y) - Real.log (B / A) +
                  Real.log (b y / (A * g i y)) := by
              rw [Real.log_div hby.ne' (mul_pos hBpos hgjy).ne',
                Real.log_mul hBpos.ne' hgjy.ne',
                Real.log_div hgiy.ne' hgjy.ne',
                Real.log_div hBpos.ne' hApos.ne',
                Real.log_div hby.ne' (mul_pos hApos hgiy).ne',
                Real.log_mul hApos.ne' hgiy.ne']; ring
            rw [hlog]; ring
          have hint1 : Integrable (fun y ↦ A * g i y * Real.log (B / A)) volume :=
            ((hg_int i).const_mul (A * Real.log (B / A))).congr (ae_of_all _ fun y ↦ by ring)
          have hint2 : Integrable (fun y ↦ A * g i y * Real.log (b y / (A * g i y))) volume := by
            refine (hterm_int j i).congr (ae_of_all _ fun y ↦ ?_)
            dsimp only
            have hgνy := hgν_pos y
            have hupd_i : densityBayesUpdate ν g y i * W i j = A * g i y / gν y := by
              simp [densityBayesUpdate_eq, gν, hgνy.ne', A]; ring
            have hupd_sum : (∑ i' : Fin m, densityBayesUpdate ν g y i' * W i' j) =
                b y / gν y := by
              simp_rw [show ∀ i', densityBayesUpdate ν g y i' * W i' j =
                (ν i' * W i' j * g i' y) / gν y from fun i' ↦ by
                  simp [densityBayesUpdate_eq, gν, hgνy.ne']; ring]
              rw [← Finset.sum_div]
            rw [hupd_i, hupd_sum, div_div_div_cancel_right₀ hgνy.ne']
            field_simp [hgνy.ne']
          exact (((h_int_ij i).sub hint1).add hint2).congr (ae_of_all _ fun y ↦ (hpt_id y).symm)
      have hterm_eq : ∀ i : Fin m,
          (ν i * W i j) * Real.log (B / (ν i * W i j)) -
            (∫ y, (densityBayesUpdate ν g y i * W i j) *
              Real.log ((∑ i' : Fin m, densityBayesUpdate ν g y i' * W i' j) /
                (densityBayesUpdate ν g y i * W i j)) * gν y ∂volume) =
          (ν i * W i j) * ((1 / 2 : ℝ) *
            ‖(U i)ᵀ.toEuclideanLin x - (U j)ᵀ.toEuclideanLin x‖ ^ 2) -
            ∫ y, (ν i * W i j * g i y) * Real.log (b y / (B * g j y)) ∂volume := fun i ↦ by
        set A := ν i * W i j
        have hA0 : 0 ≤ A := mul_nonneg (hν.1 i) (hW0 i j)
        rcases hA0.eq_or_lt with hAeq | hApos
        · have hpt0 : ∀ y, densityBayesUpdate ν g y i * W i j = 0 := fun y ↦ by
            have hu : densityBayesUpdate ν g y i * W i j = A * g i y / gν y := by
              simp [densityBayesUpdate_eq, gν, (hgν_pos y).ne', A]; ring
            rw [hu, ← hAeq, zero_mul, zero_div]
          simp [← hAeq, hpt0]
        · have hterm_simp : (fun y ↦ (densityBayesUpdate ν g y i * W i j) *
              Real.log ((∑ i' : Fin m, densityBayesUpdate ν g y i' * W i' j) /
                (densityBayesUpdate ν g y i * W i j)) * gν y) =
              fun y ↦ A * g i y * Real.log (b y / (A * g i y)) := by
            ext y
            have hgνy := hgν_pos y
            have hupd_i : densityBayesUpdate ν g y i * W i j = A * g i y / gν y := by
              simp [densityBayesUpdate_eq, gν, hgνy.ne', A]; ring
            have hupd_sum : (∑ i' : Fin m, densityBayesUpdate ν g y i' * W i' j) = b y / gν y := by
              simp_rw [show ∀ i', densityBayesUpdate ν g y i' * W i' j =
                (ν i' * W i' j * g i' y) / gν y from fun i' ↦ by
                  simp [densityBayesUpdate_eq, gν, hgνy.ne']; ring]
              rw [← Finset.sum_div]
            rw [hupd_i, hupd_sum, div_div_div_cancel_right₀ hgνy.ne']
            field_simp [hgνy.ne']
          have hfirst : A * Real.log (B / A) = ∫ y, A * g i y * Real.log (B / A) ∂volume := by
            rw [show (fun y ↦ A * g i y * Real.log (B / A)) =
                fun y ↦ (A * Real.log (B / A)) * g i y by ext y; ring,
              integral_const_mul, hg_mass i, mul_one]
          have hkl_scaled : A * ((1 / 2 : ℝ) *
              ‖(U i)ᵀ.toEuclideanLin x - (U j)ᵀ.toEuclideanLin x‖ ^ 2) =
              ∫ y, A * g i y * Real.log (g i y / g j y) ∂volume := by
            rw [← hkl_ij i, show (fun y ↦ A * g i y * Real.log (g i y / g j y)) =
                fun y ↦ A * (g i y * Real.log (g i y / g j y)) by ext y; ring,
              integral_const_mul]
          have hint_eq : ∫ y, (densityBayesUpdate ν g y i * W i j) *
              Real.log ((∑ i' : Fin m, densityBayesUpdate ν g y i' * W i' j) /
                (densityBayesUpdate ν g y i * W i j)) * gν y ∂volume =
              ∫ y, A * g i y * Real.log (b y / (A * g i y)) ∂volume :=
            integral_congr_ae (ae_of_all _ fun y ↦ congrFun hterm_simp y)
          rw [hfirst, hkl_scaled, hint_eq]
          have hint1 : Integrable (fun y ↦ A * g i y * Real.log (B / A)) volume :=
            ((hg_int i).const_mul (A * Real.log (B / A))).congr (ae_of_all _ fun y ↦ by ring)
          have hint2 : Integrable (fun y ↦ A * g i y * Real.log (b y / (A * g i y))) volume :=
            (hterm_int j i).congr (ae_of_all _ fun y ↦ congrFun hterm_simp y)
          have hsub1 := integral_sub hint1 hint2
          have hsub2 := integral_sub (h_int_ij i) (h_int_b i)
          rw [← hsub1, ← hsub2]
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          have hgiy := hg_pos i y; have hgjy := hg_pos j y; have hby := hb_pos y
          have hlog : Real.log (B / A) - Real.log (b y / (A * g i y)) =
              Real.log (g i y / g j y) - Real.log (b y / (B * g j y)) := by
            rw [Real.log_div hBpos.ne' hApos.ne',
              Real.log_div hby.ne' (mul_pos hApos hgiy).ne',
              Real.log_mul hApos.ne' hgiy.ne',
              Real.log_div hgiy.ne' hgjy.ne',
              Real.log_div hby.ne' (mul_pos hBpos hgjy).ne',
              Real.log_mul hBpos.ne' hgjy.ne']; ring
          calc A * g i y * Real.log (B / A) - A * g i y * Real.log (b y / (A * g i y))
              = A * g i y * (Real.log (B / A) - Real.log (b y / (A * g i y))) := by ring
            _ = A * g i y * (Real.log (g i y / g j y) - Real.log (b y / (B * g j y))) := by
                rw [hlog]
            _ = A * g i y * Real.log (g i y / g j y) -
                  A * g i y * Real.log (b y / (B * g j y)) := by ring
      have hgibbs_int : Integrable (fun y ↦ b y * Real.log (b y / (B * g j y))) volume := by
        have hsum_b : (fun y ↦ b y * Real.log (b y / (B * g j y))) =
            fun y ↦ ∑ i : Fin m, (ν i * W i j * g i y) * Real.log (b y / (B * g j y)) := by
          ext y; simp only [b, Finset.sum_mul]
        rw [hsum_b]
        exact integrable_finsetSum Finset.univ fun i _ ↦ h_int_b i
      have hgibbs_nonneg : 0 ≤ ∫ y, b y * Real.log (b y / (B * g j y)) ∂volume := by
        have hpt : ∀ y, b y - B * g j y ≤ b y * Real.log (b y / (B * g j y)) := fun y ↦ by
          have hby := hb_pos y; have hgjy := hg_pos j y
          have hlog := Real.log_le_sub_one_of_pos (div_pos (mul_pos hBpos hgjy) hby)
          have hinv : Real.log ((B * g j y) / b y) = -Real.log (b y / (B * g j y)) := by
            rw [Real.log_div (mul_pos hBpos hgjy).ne' hby.ne',
              Real.log_div hby.ne' (mul_pos hBpos hgjy).ne']; ring
          have hmul := mul_le_mul_of_nonneg_left (hinv ▸ hlog) hby.le
          rw [mul_sub, mul_div_cancel₀ _ hby.ne', mul_one] at hmul
          linarith
        have hint_lhs : Integrable (fun y ↦ b y - B * g j y) volume :=
          hb_int.sub ((hg_int j).const_mul B)
        have h0 : ∫ y, (b y - B * g j y) ∂volume = 0 := by
          rw [integral_sub hb_int ((hg_int j).const_mul B), integral_const_mul, hb_mass,
            hg_mass j, mul_one, sub_self]
        rw [← h0]
        exact integral_mono hint_lhs hgibbs_int hpt
      rw [← Finset.sum_sub_distrib]
      simp_rw [hterm_eq, Finset.sum_sub_distrib]
      have hsum_gibbs : ∑ i : Fin m, ∫ y, (ν i * W i j * g i y) *
          Real.log (b y / (B * g j y)) ∂volume =
          ∫ y, b y * Real.log (b y / (B * g j y)) ∂volume := by
        rw [← integral_finsetSum Finset.univ fun i _ ↦ h_int_b i]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        simp only [b, Finset.sum_mul]
      rw [hsum_gibbs]
      linarith
  rw [hsum_int, posteriorCondEnt_eq, ← Finset.sum_sub_distrib]
  calc ∑ j : Fin m, ((∑ i : Fin m, (ν i * W i j) *
          Real.log ((∑ i' : Fin m, ν i' * W i' j) / (ν i * W i j))) -
        (∑ i : Fin m, ∫ y, (densityBayesUpdate ν g y i * W i j) *
          Real.log ((∑ i' : Fin m, densityBayesUpdate ν g y i' * W i' j) /
            (densityBayesUpdate ν g y i * W i j)) * gν y ∂volume))
      ≤ ∑ j : Fin m, ∑ i : Fin m, ν i * W i j * ((1 / 2 : ℝ) *
          ‖(U i)ᵀ.toEuclideanLin x - (U j)ᵀ.toEuclideanLin x‖ ^ 2) :=
        Finset.sum_le_sum fun j _ ↦ hcol_bound j
    _ = ∑ i : Fin m, ν i * ∑ j : Fin m, W i j * ((1 / 2 : ℝ) *
          ‖(U i - U j)ᵀ.toEuclideanLin x‖ ^ 2) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.transpose_sub, map_sub, LinearMap.sub_apply]; ring
    _ ≤ ∑ i : Fin m, ν i *
          ‖(1 / 2 : ℝ) • ∑ j : Fin m, W i j • ((U i - U j) * (U i - U j)ᵀ)‖ := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hν.1 i)
        set Λi : Matrix (Fin r) (Fin r) ℝ :=
          (1 / 2 : ℝ) • ∑ j : Fin m, W i j • ((U i - U j) * (U i - U j)ᵀ)
        have hquad : ∑ j : Fin m, W i j * ((1 / 2 : ℝ) *
            ‖(U i - U j)ᵀ.toEuclideanLin x‖ ^ 2) = ⟪x, Λi.toEuclideanLin x⟫ := by
          simp only [Λi, map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply,
            real_inner_smul_right, inner_sum]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hinner_j := Matrix.inner_toEuclideanLin_toEuclideanLin (U i - U j)ᵀ
            (1 : Matrix (Fin n) (Fin n) ℝ) x
          have htr : (U i - U j)ᵀᴴ = U i - U j := by
            rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
          have hone : ∀ v : EuclideanSpace ℝ (Fin n),
              (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin v = v := fun v ↦ by ext k; simp
          rw [hone, htr, Matrix.mul_one] at hinner_j
          rw [← real_inner_self_eq_norm_sq, ← hinner_j]; ring
        rw [hquad]
        calc ⟪x, Λi.toEuclideanLin x⟫ ≤ ‖x‖ * ‖Λi.toEuclideanLin x‖ := real_inner_le_norm x _
          _ ≤ 1 * (‖Λi‖ * 1) := by
              rw [hx]
              exact mul_le_mul_of_nonneg_left
                ((Λi.l2_opNorm_mulVec x).trans_eq (by rw [hx, mul_one])) zero_le_one
          _ = ‖Λi‖ := by ring

end SingleQueryDrift

end Papers.arxiv_2609_23558
