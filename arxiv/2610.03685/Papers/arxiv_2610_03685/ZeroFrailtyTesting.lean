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

public import Papers.arxiv_2610_03685.ZeroFrailtyAsymptotics
public import Papers.arxiv_2610_03685.LocalPower

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Statistics.Asymptotic.Contiguity.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Joint Zero-Frailty Testing Rules, Anti-Conservatism, and Near-Zero Frailty Alternatives

Quantile testing rule `T > F_K^{-1}(1 - α)`, strict null
Type I error inflation under the half-chi-squared cutoff when `k_{12} < 0`, recovery of `(1/2)
δ_0 + (1/2) χ²_1` when `k_{12} = 0`, and
contiguous near-zero frailty local alternatives `γ_n = τ / √n`.

## Source correspondence

* Section 2.5, Appendix D.3, and Appendix D.4 in
  `main.tex` (`arXiv:2610.03685v2`).

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2610_03685

/-! ### 0. Private Helpers -/

section Helpers
private abbrev E (k : ℕ) := EuclideanSpace ℝ (Fin k)
private abbrev E2 := E 2
private abbrev P0 {m p : ℕ} (M : MakehamModel m p) (n : ℕ) := poissonExperiment M n 0 M.theta0
private abbrev clm {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) := Matrix.toEuclideanCLM (𝕜 := ℝ) A
private abbrev lin {k₁ k₂ : ℕ} (A : Matrix (Fin k₁) (Fin k₂) ℝ) := A.toEuclideanLin
private abbrev lp2 (f : Fin 2 → ℝ) : E2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm f
private lemma fin12 (q : ℕ) : ((1 : Fin (1 + q + 1)) : ℕ) = 1 :=
  (Fin.coe_ofNat_eq_mod _ _).trans (Nat.mod_eq_of_lt (by omega))
private lemma clm_mul_inv {k} {A : Matrix (Fin k) (Fin k) ℝ} (h : A.PosDef) (x : E k) :
    clm A (clm A⁻¹ x) = x :=
  Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply h.det_pos.ne' x
private lemma dot_mulVec_inner {k} (A : Matrix (Fin k) (Fin k) ℝ) (x : E k) :
    x.ofLp ⬝ᵥ A.mulVec x.ofLp = ⟪x, clm A x⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanCLM_apply,
    Matrix.toLpLin_apply, dotProduct]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
private lemma inner_clm_symm {k} {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsSymm) (x y : E k) :
    ⟪x, clm A y⟫ = ⟪y, clm A x⟫ := by
  simp only [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by rw [hA.apply j l]; ring
private lemma inner_blockEtaPsi_eq {m q : ℕ} (M : MakehamModel m (1 + q)) (t : E q) (z : E2) :
    ⟪t, lin (blockEtaPsi M) z⟫ = ⟪z, lin (blockPsiEta M) t⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
    rw [blockPsiEta_apply, blockEtaPsi_apply,
      (fisherInfoMatrix_isSymm M).apply ⟨j.1, by omega⟩ ⟨2 + i.1, by omega⟩]; ring
private lemma inner_join2 {q : ℕ} (z₁ z₂ : E2) (t₁ t₂ : E q) :
    ⟪join2 z₁ t₁, join2 z₂ t₂⟫ = ⟪z₁, z₂⟫ + ⟪t₁, t₂⟫ := by
  let e : Fin (2 + q) ≃ Fin (1 + q + 1) := finCongr (by omega)
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [← e.sum_comp, Fin.sum_univ_add, Fin.sum_univ_two, show e (Fin.castAdd q 0) = 0 from rfl,
    show e (Fin.castAdd q 1) = 1 from Fin.ext (fin12 q).symm]
  simp_rw [show ∀ j : Fin q, e (Fin.natAdd 2 j) = ⟨2 + j.1, by omega⟩ from fun _ ↦ rfl,
    join2_zero, join2_one, join2_tail, Fin.sum_univ_two]
end Helpers

/-! ### 4. Joint Boundary Quantile Rule and Anti-Conservatism -/

section JointBoundaryTesting
variable {m q : ℕ}
/-- Limiting cumulative distribution function `F_K(c) = P(T_0(W) ≤ c)` for `W ~ N_2(0, K)`. -/
def zeroFrailtyCdf (K : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) : ℝ :=
  ((multivariateGaussian 0 K).map (zeroFrailtyLimitStat K)).real (Set.Iic c)
theorem zeroFrailtyCdf_def (K : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) :
    zeroFrailtyCdf K c =
      ((multivariateGaussian 0 K).map (zeroFrailtyLimitStat K)).real (Set.Iic c) := by
  dsimp only [zeroFrailtyCdf]
private lemma zeroFrailtyCdf_eq_cdf {K : Matrix (Fin 2) (Fin 2) ℝ} :
    zeroFrailtyCdf K = cdf ((multivariateGaussian 0 K).map (zeroFrailtyLimitStat K)) :=
  funext fun _ ↦ by rw [zeroFrailtyCdf_def, cdf_eq_real]
private lemma tendsto_prob_gt_of_cdf {P : ℕ → Measure (Fin m → ℕ)}
    [∀ n, IsProbabilityMeasure (P n)] {f : ℕ → (Fin m → ℕ) → ℝ} (pm : ProbabilityMeasure ℝ)
    (ht : Tendsto (β := ProbabilityMeasure ℝ) (fun n ↦ ⟨(P n).map (f n), inferInstance⟩)
      atTop (𝓝 pm)) (c : ℝ) (hc : (pm : Measure ℝ) {c} = 0) :
    Tendsto (fun n ↦ (P n).real {d | c < f n d}) atTop (𝓝 (1 - cdf (pm : Measure ℝ) c)) :=
  (tendsto_const_nhds.sub (ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt ht
    ((Measure.continuousAt_cdf_iff (pm : Measure ℝ) c).mpr hc))).congr fun n ↦ by
    rw [ProbabilityMeasure.coe_mk, ← Measure.measureReal_Ioi_eq_one_sub_cdf, Measure.real_def,
      Measure.real_def, Measure.map_apply Measurable.of_discrete measurableSet_Ioi]; rfl
private lemma tendsto_lrt_gt_of_sing {M : MakehamModel m (1 + q)} {gammaBar : ℝ}
    {etaSet : Set (EuclideanSpace ℝ (Fin q))} {kappa_hat theta_hat θ0_hat}
    (hA : JointBoundaryAssumptions M gammaBar etaSet kappa_hat theta_hat θ0_hat)
    (hK01 : jointInfoK M 0 1 < 0) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n ↦ (P0 M n).real {d | c < lrtStat M n (kappa_hat n d) (theta_hat n d)
      (θ0_hat n d) d}) atTop (𝓝 (1 - cdf ((multivariateGaussian 0 (jointInfoK M)).map
        (zeroFrailtyLimitStat (jointInfoK M))) c)) :=
  let hK := jointInfoK_posDef M hA.fisherInfo_posDef
  tendsto_prob_gt_of_cdf ⟨_, (Measure.isProbabilityMeasure_map_iff
    (measurable_zeroFrailtyLimitStat hK).aemeasurable).mpr inferInstance⟩
    (lrtStat_zeroFrailty_tendstoInDistribution M hA).tendsto c <| by
      change ((multivariateGaussian 0 (jointInfoK M)).map _) {c} = 0
      rw [Measure.map_apply (measurable_zeroFrailtyLimitStat hK) (measurableSet_singleton c)]
      exact measure_zeroFrailtyLimitStat_eq_const_zero hK hK01 hc
/-- **Joint zero-frailty quantile testing rule**: when
`k_{12} < 0` and `0 < α < 1/2`, rejecting `H_0` when `T > F_K^{-1}(1 - α)` has null rejection
probability converging to `α`. -/
theorem lrtStat_zeroFrailty_quantile_rejection_prob_tendsto
    (M : MakehamModel m (1 + q)) {gammaBar : ℝ}
    {etaSet : Set (EuclideanSpace ℝ (Fin q))} {kappa_hat : ℕ → (Fin m → ℕ) → ℝ}
    {theta_hat θ0_hat : ℕ → (Fin m → ℕ) → EuclideanSpace ℝ (Fin (1 + q))}
    (hA : JointBoundaryAssumptions M gammaBar etaSet kappa_hat theta_hat θ0_hat)
    (hK01 : jointInfoK M 0 1 < 0) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    Tendsto (fun n : ℕ ↦ (poissonExperiment M n 0 M.theta0).real
      {d : Fin m → ℕ | genInvCdf (zeroFrailtyCdf (jointInfoK M)) (1 - α) <
        lrtStat M n (kappa_hat n d) (theta_hat n d) (θ0_hat n d) d}) atTop (𝓝 α) := by
  let K := jointInfoK M; have hK := jointInfoK_posDef M hA.fisherInfo_posDef
  let ν := (multivariateGaussian 0 K).map (zeroFrailtyLimitStat K)
  let q_crit := genInvCdf (zeroFrailtyCdf K) (1 - α)
  have hcdf0 : zeroFrailtyCdf K 0 < 1 - α := by
    rw [zeroFrailtyCdf_def, Measure.real, Measure.map_apply (measurable_zeroFrailtyLimitStat hK)
      measurableSet_Iic, show zeroFrailtyLimitStat K ⁻¹' Set.Iic 0 = {w | zeroFrailtyLimitStat K
      w = 0} from Set.ext fun w ↦ ⟨fun hw ↦ le_antisymm hw (zeroFrailtyLimitStat_nonneg hK w),
      (· ▸ le_rfl)⟩]
    exact (measureReal_zeroFrailtyLimitStat_eq_zero_lt_half hK hK01).trans (by linarith)
  have hq_pos : 0 < q_crit := (zeroFrailtyCdf_eq_cdf ▸ isCdf_cdf ν).lt_genInvCdf_iff
    (by linarith) (by linarith) |>.mpr (by simpa [zeroFrailtyCdf_eq_cdf] using hcdf0)
  have hν_sing : ν {q_crit} = 0 := by
    rw [Measure.map_apply (measurable_zeroFrailtyLimitStat hK) (measurableSet_singleton q_crit)]
    exact measure_zeroFrailtyLimitStat_eq_const_zero hK hK01 hq_pos
  have hcdf_val : cdf ν q_crit = 1 - α := le_antisymm
    (le_of_tendsto (((Measure.continuousAt_cdf_iff ν q_crit).mpr hν_sing).continuousWithinAt
      (s := Set.Iio q_crit)) (eventually_nhdsWithin_of_forall fun _ hx ↦
        ((isCdf_cdf ν).lt_genInvCdf_iff (by linarith) (by linarith)).mp
          (by rwa [← zeroFrailtyCdf_eq_cdf]) |>.le))
    (by rw [show q_crit = genInvCdf (cdf ν) (1 - α) by rw [← zeroFrailtyCdf_eq_cdf]]
        exact (isCdf_cdf ν).le_apply_genInvCdf (by linarith))
  have ht := tendsto_lrt_gt_of_sing hA hK01 hq_pos
  rwa [show (1 : ℝ) - cdf ν q_crit = α by linarith] at ht
/-- **Anti-conservatism of the half-chi-squared rule under negative correlation**: when `k_{12}
< 0` and `0 < α < 1/2`,
rejecting `H_0` when `T > z_{1-α}^2` has null rejection prob converging to a limit `> α`. -/
theorem lrtStat_zeroFrailty_naive_rejection_prob_tendsto_gt
    (M : MakehamModel m (1 + q)) {gammaBar : ℝ}
    {etaSet : Set (EuclideanSpace ℝ (Fin q))} {kappa_hat : ℕ → (Fin m → ℕ) → ℝ}
    {theta_hat θ0_hat : ℕ → (Fin m → ℕ) → EuclideanSpace ℝ (Fin (1 + q))}
    (hA : JointBoundaryAssumptions M gammaBar etaSet kappa_hat theta_hat θ0_hat)
    (hK01 : jointInfoK M 0 1 < 0) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    ∃ p_lim : ℝ, α < p_lim ∧
      Tendsto (fun n : ℕ ↦ (poissonExperiment M n 0 M.theta0).real
        {d : Fin m → ℕ | stdNormalUpperQuantile α ^ 2 <
          lrtStat M n (kappa_hat n d) (theta_hat n d) (θ0_hat n d) d}) atTop (𝓝 p_lim) :=
  let K := jointInfoK M; have hK := jointInfoK_posDef M hA.fisherInfo_posDef
  ⟨(multivariateGaussian 0 K).real {w | stdNormalUpperQuantile α ^ 2 < zeroFrailtyLimitStat K w},
    measureReal_zeroFrailtyLimitStat_Ioi_quantile_gt_alpha hK hK01 hα0 hα1, by
    have ht := tendsto_lrt_gt_of_sing hA hK01 (sq_pos_of_pos (stdNormalUpperQuantile_pos hα0 hα1))
    rwa [← Measure.measureReal_Ioi_eq_one_sub_cdf,
      map_measureReal_apply (measurable_zeroFrailtyLimitStat hK) measurableSet_Ioi] at ht⟩
/-- **Uncorrelated boundary recovery**: when `k_{12} = 0`, the joint
boundary LRT statistic converges in distribution to `(1 / 2) δ_0 + (1 / 2) χ²_1`. -/
theorem lrtStat_zeroFrailty_diag_tendstoInDistribution
    (M : MakehamModel m (1 + q)) {gammaBar : ℝ}
    {etaSet : Set (EuclideanSpace ℝ (Fin q))} {kappa_hat : ℕ → (Fin m → ℕ) → ℝ}
    {theta_hat θ0_hat : ℕ → (Fin m → ℕ) → EuclideanSpace ℝ (Fin (1 + q))}
    (hA : JointBoundaryAssumptions M gammaBar etaSet kappa_hat theta_hat θ0_hat)
    (hK01 : jointInfoK M 0 1 = 0) :
    TendstoInDistribution
      (fun n d ↦ lrtStat M n (kappa_hat n d) (theta_hat n d) (θ0_hat n d) d)
      atTop (id : ℝ → ℝ) (fun n ↦ poissonExperiment M n 0 M.theta0) halfChiSqOneMeasure :=
  let h := lrtStat_zeroFrailty_tendstoInDistribution M hA
  have hpm : (⟨(multivariateGaussian 0 (jointInfoK M)).map (zeroFrailtyLimitStat (jointInfoK M)),
      (Measure.isProbabilityMeasure_map_iff (measurable_zeroFrailtyLimitStat
        (jointInfoK_posDef M hA.fisherInfo_posDef)).aemeasurable).mpr inferInstance⟩ :
      ProbabilityMeasure ℝ) = ⟨halfChiSqOneMeasure.map id, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective
      ((map_zeroFrailtyLimitStat_of_diag (jointInfoK_posDef M hA.fisherInfo_posDef) hK01).trans
        Measure.map_id.symm)
  ⟨h.forall_aemeasurable, aemeasurable_id, by have ht := h.tendsto; rwa [hpm] at ht⟩
/-- **Uncorrelated boundary size calibration**: when `k_{12} = 0`,
the half-chi-squared rejection rule achieves asymptotic level `α`. -/
theorem lrtStat_zeroFrailty_diag_rejection_prob_tendsto
    (M : MakehamModel m (1 + q)) {gammaBar : ℝ}
    {etaSet : Set (EuclideanSpace ℝ (Fin q))} {kappa_hat : ℕ → (Fin m → ℕ) → ℝ}
    {theta_hat θ0_hat : ℕ → (Fin m → ℕ) → EuclideanSpace ℝ (Fin (1 + q))}
    (hA : JointBoundaryAssumptions M gammaBar etaSet kappa_hat theta_hat θ0_hat)
    (hK01 : jointInfoK M 0 1 = 0) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    Tendsto (fun n : ℕ ↦ (poissonExperiment M n 0 M.theta0).real
      {d : Fin m → ℕ | stdNormalUpperQuantile α ^ 2 <
        lrtStat M n (kappa_hat n d) (theta_hat n d) (θ0_hat n d) d}) atTop (𝓝 α) := by
  let pm : ProbabilityMeasure ℝ := ⟨halfChiSqOneMeasure, inferInstance⟩
  have htend := (lrtStat_zeroFrailty_diag_tendstoInDistribution M hA hK01).tendsto
  rw [show (⟨halfChiSqOneMeasure.map id, inferInstance⟩ : ProbabilityMeasure ℝ) = pm from
    ProbabilityMeasure.toMeasure_injective Measure.map_id] at htend
  have ht := tendsto_prob_gt_of_cdf pm htend (stdNormalUpperQuantile α ^ 2)
    (halfChiSqOneMeasure_singleton_of_pos (sq_pos_of_pos (stdNormalUpperQuantile_pos hα0 hα1)))
  rwa [show 1 - cdf (pm : Measure ℝ) (stdNormalUpperQuantile α ^ 2) = α by
    change 1 - cdf halfChiSqOneMeasure _ = α; rw [← Measure.measureReal_Ioi_eq_one_sub_cdf,
      halfChiSqOneMeasure_real_Ioi_stdNormalUpperQuantile_sq hα0 hα1]] at ht
end JointBoundaryTesting

/-! ### 5. Near-Zero Frailty Local Alternatives -/

section NearZeroFrailty
/-- Local boundary perturbation `(0, τ, 0, …, 0)^⊤ ∈ ℝ^{2+q}` shifting frailty by `τ / √n`
while holding `κ = 0` and interior nuisance `η` fixed. -/
def nearZeroPerturb (q : ℕ) (τ : ℝ) : EuclideanSpace ℝ (Fin (1 + q + 1)) :=
  join2 ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, τ]) 0
theorem nearZeroPerturb_def (q : ℕ) (τ : ℝ) :
    nearZeroPerturb q τ = join2 ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, τ]) 0 := by
  dsimp only [nearZeroPerturb]
@[simp] theorem nearZeroPerturb_zero (q : ℕ) (τ : ℝ) : nearZeroPerturb q τ 0 = 0 := by
  rw [nearZeroPerturb_def, join2_zero]; rfl
@[simp] theorem nearZeroPerturb_one (q : ℕ) (τ : ℝ) : nearZeroPerturb q τ 1 = τ := by
  rw [nearZeroPerturb_def, join2_one]; rfl
@[simp] theorem nearZeroPerturb_tail (q : ℕ) (τ : ℝ) (j : Fin q) :
    nearZeroPerturb q τ ⟨2 + j.1, by omega⟩ = 0 := by rw [nearZeroPerturb_def, join2_tail]; rfl
private lemma fisherInfoMatrix_bilin_jointBlock {m q : ℕ} (M : MakehamModel m (1 + q))
    (z₁ z₂ : E2) (t₁ t₂ : E q) :
    ⟪join2 z₁ t₁, clm (fisherInfoMatrix M) (join2 z₂ t₂)⟫ = ⟪z₁, clm (blockPsiPsi M) z₂⟫ +
      ⟪t₁, lin (blockEtaPsi M) z₂⟫ + ⟪t₂, lin (blockEtaPsi M) z₁⟫ +
      ⟪t₁, clm (blockEtaEta M) t₂⟫ := by
  have h1 := fisherInfoMatrix_quadraticForm_jointBlock M (z₁ + z₂) (t₁ + t₂)
  have h2 := fisherInfoMatrix_quadraticForm_jointBlock M z₁ t₁
  have h3 := fisherInfoMatrix_quadraticForm_jointBlock M z₂ t₂
  have hj : join2 (z₁ + z₂) (t₁ + t₂) = join2 z₁ t₁ + join2 z₂ t₂ := by
    rw [← join2_head2_tailQ (join2 z₁ t₁ + join2 z₂ t₂)]
    congr 1 <;> [ext i; ext j] <;> [fin_cases i <;> simp; simp]
  have hbp : (blockPsiPsi M).IsSymm := Matrix.IsSymm.ext fun i j ↦ by
    simp only [blockPsiPsi_apply]; exact (fisherInfoMatrix_isSymm M).apply ⟨i.1, by omega⟩
      ⟨j.1, by omega⟩
  rw [hj, map_add, inner_add_left, inner_add_right, inner_add_right, inner_clm_symm
    (fisherInfoMatrix_isSymm M) (join2 z₂ t₂) (join2 z₁ t₁)] at h1
  simp only [map_add, inner_add_left, inner_add_right] at h1
  rw [inner_clm_symm hbp z₂ z₁, inner_clm_symm (blockEtaEta_isSymm M) t₂ t₁] at h1; linarith
/-- **Near-zero frailty score shift**: under `γ_n = τ / √n`, the
adjusted score vector satisfies `W_n →_d N_2(K (0, τ)^⊤, K)`. -/
theorem jointEffScore_tendstoInDistribution_nearZero
    {m q : ℕ} (M : MakehamModel m (1 + q)) (hh_pos : ∀ i : Fin m, 0 < M.h i M.theta0)
    (hcont : ∃ U ∈ 𝓝 M.theta0, ∀ i : Fin m, ContDiffOn ℝ 3 (M.h i) U)
    (hI : (fisherInfoMatrix M).PosDef) (τ : ℝ) :
    TendstoInDistribution (jointEffScore M) atTop (id : EuclideanSpace ℝ (Fin 2) → _)
      (fun n ↦ poissonExperiment M n 0
        (M.theta0 + (Real.sqrt (n : ℝ))⁻¹ • tailVec (nearZeroPerturb q τ)))
      (multivariateGaussian (Matrix.toEuclideanCLM (𝕜 := ℝ) (jointInfoK M)
        ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, τ])) (jointInfoK M)) := by
  have hIη := blockEtaEta_posDef M hI; have hK := jointInfoK_posDef M hI
  have hI_psd := fisherInfoMatrix_posSemidef M hh_pos; let h_pert := nearZeroPerturb q τ
  let μ n := poissonExperiment M n 0 (M.theta0 + (Real.sqrt (n : ℝ))⁻¹ • tailVec h_pert)
  have hPeq (n : ℕ) : poissonExperimentVec M n (0 + (Real.sqrt (n : ℝ))⁻¹ • h_pert) = μ n := by
    rw [poissonExperimentVec_def, zero_add]; congr 1 <;> [simp [h_pert]; (ext j; simp)]
  have hshift :=
    (poissonExperiment_hasLAN M hh_pos hcont).tendstoInDistribution_score_shift h_pert
  simp_rw [hPeq] at hshift
  rw [tendstoInDistribution_multivariateGaussian_iff hK.posSemidef
    (fun _ ↦ (measurable_jointEffScore M _).aemeasurable) HasLaw.id]; intro u
  let tᵤ := clm (blockEtaEta M)⁻¹ (lin (blockEtaPsi M) u); let v := join2 u (-tᵤ)
  have htᵤ : clm (blockEtaEta M) tᵤ = lin (blockEtaPsi M) u := clm_mul_inv hIη _
  have hinn (n : ℕ) (d : Fin m → ℕ) : ⟪jointEffScore M n d, u⟫ = ⟪normScore M n d, v⟫ := by
    have h1 := inner_clm_symm (blockEtaEta_isSymm M) tᵤ (clm (blockEtaEta M)⁻¹
      (tailQ (normScore M n d)))
    rw [htᵤ, clm_mul_inv hIη, inner_blockEtaPsi_eq] at h1
    conv_rhs => rw [← join2_head2_tailQ (normScore M n d)]
    rw [jointEffScore_def, inner_sub_left, inner_join2, inner_neg_right, real_inner_comm tᵤ _, h1,
      real_inner_comm _ u, sub_eq_add_neg]
  have hKw_eq (w : E2) : clm (jointInfoK M) w = clm (blockPsiPsi M) w -
      lin (blockPsiEta M) (clm (blockEtaEta M)⁻¹ (lin (blockEtaPsi M) w)) := by
    ext i; rw [jointInfoK_def]; simp [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply,
      Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hschur (w : E2) :
      ⟪v, clm (fisherInfoMatrix M) (join2 w 0)⟫ = ⟪clm (jointInfoK M) w, u⟫ := by
    let uw := clm (blockEtaEta M)⁻¹ (lin (blockEtaPsi M) w)
    have hcr : ⟪tᵤ, lin (blockEtaPsi M) w⟫ = ⟪u, lin (blockPsiEta M) uw⟫ := by
      rw [← clm_mul_inv hIη (lin (blockEtaPsi M) w), inner_clm_symm (blockEtaEta_isSymm M) tᵤ uw,
        htᵤ, inner_blockEtaPsi_eq]
    rw [fisherInfoMatrix_bilin_jointBlock, map_zero, inner_zero_left, inner_zero_right, add_zero,
      add_zero, inner_neg_left, hcr, ← inner_neg_right, ← inner_add_right, ← sub_eq_add_neg,
      ← hKw_eq, real_inner_comm]
  have hvar : v.ofLp ⬝ᵥ (fisherInfoMatrix M).mulVec v.ofLp =
      u.ofLp ⬝ᵥ (jointInfoK M).mulVec u.ofLp := by
    rw [dot_mulVec_inner, dot_mulVec_inner]; change ⟪v, clm (fisherInfoMatrix M) v⟫ = _
    rw [fisherInfoMatrix_bilin_jointBlock, map_neg, inner_neg_left, inner_neg_left,
      inner_neg_right, neg_neg, htᵤ, hKw_eq u, inner_sub_right, inner_blockEtaPsi_eq]; ring
  let vμ : ℝ≥0 := ⟨u.ofLp ⬝ᵥ (jointInfoK M).mulVec u.ofLp, hK.posSemidef.dotProduct_mulVec_nonneg _⟩
  let μg := gaussianReal ⟪clm (jointInfoK M) (lp2 ![0, τ]), u⟫ vμ
  have hμg_prob : IsProbabilityMeasure μg :=
    inferInstanceAs (IsProbabilityMeasure (gaussianReal _ _))
  have hpm : IsProbabilityMeasure (μg.map id) := by rw [Measure.map_id]; exact hμg_prob
  have ht := (hshift.continuous_comp (g := fun x : E (1 + q + 1) ↦ ⟪x, v⟫)
    (continuous_id.inner continuous_const)).tendsto
  have hL : (fun n ↦ (⟨(μ n).map ((fun x ↦ ⟪x, v⟫) ∘ normScore M n), inferInstance⟩ :
      ProbabilityMeasure ℝ)) = fun n ↦ ⟨(μ n).map (fun d ↦ ⟪jointEffScore M n d, u⟫),
      inferInstance⟩ := funext fun n ↦ ProbabilityMeasure.toMeasure_injective (by
    simp only [ProbabilityMeasure.coe_mk]; congr 1; ext d; exact (hinn n d).symm)
  have hR : (⟨(multivariateGaussian ((fisherInfoMatrix M).toEuclideanLin h_pert)
      (fisherInfoMatrix M)).map ((fun x ↦ ⟪x, v⟫) ∘ id), inferInstance⟩ :
      ProbabilityMeasure ℝ) = ⟨μg.map id, hpm⟩ := ProbabilityMeasure.toMeasure_injective (by
    simp only [ProbabilityMeasure.coe_mk, Function.comp_id, Measure.map_id]
    rw [map_inner_right_multivariateGaussian _ v hI_psd, real_inner_comm,
      ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ),
      show h_pert = join2 (lp2 ![0, τ]) 0 from nearZeroPerturb_def q τ, hschur (lp2 ![0, τ])]
    exact congrArg (gaussianReal _) (NNReal.coe_injective hvar))
  rw [hL, hR] at ht; exact ⟨fun _ ↦ Measurable.of_discrete.aemeasurable, aemeasurable_id, ht⟩
/-- **Near-zero frailty limiting LRT law**: along local frailty
alternatives `γ_n = τ / √n`, `T →_d T_0(W_τ)` where `W_τ ~ N_2(K (0, τ)^⊤, K)`. -/
theorem lrtStat_nearZero_tendstoInDistribution
    {m q : ℕ} (M : MakehamModel m (1 + q)) {gammaBar : ℝ}
    {etaSet : Set (EuclideanSpace ℝ (Fin q))} {kappa_hat : ℕ → (Fin m → ℕ) → ℝ}
    {theta_hat θ0_hat : ℕ → (Fin m → ℕ) → EuclideanSpace ℝ (Fin (1 + q))}
    (hA : JointBoundaryAssumptions M gammaBar etaSet kappa_hat theta_hat θ0_hat) (τ : ℝ) :
    TendstoInDistribution
      (fun n d ↦ lrtStat M n (kappa_hat n d) (theta_hat n d) (θ0_hat n d) d)
      atTop (zeroFrailtyLimitStat (jointInfoK M))
      (fun n ↦ poissonExperiment M n 0
        (M.theta0 + (Real.sqrt (n : ℝ))⁻¹ • tailVec (nearZeroPerturb q τ)))
      (multivariateGaussian (Matrix.toEuclideanCLM (𝕜 := ℝ) (jointInfoK M)
        ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, τ])) (jointInfoK M)) := by
  have hmc := poissonExperiment_isMutuallyContiguous_local M hA.h_theta0_pos hA.h_contDiff
    (nearZeroPerturb q τ); simp only [nearZeroPerturb_zero, zero_div] at hmc
  exact tendstoInDistribution_of_tendsto_measure_dist_ge
    ((jointEffScore_tendstoInDistribution_nearZero M hA.h_theta0_pos hA.h_contDiff
      hA.fisherInfo_posDef τ).continuous_comp
      (continuous_zeroFrailtyLimitStat (jointInfoK_posDef M hA.fisherInfo_posDef)))
    (fun _ ↦ Measurable.of_discrete.aemeasurable) fun ε hε ↦ hmc.2.tendsto_measureReal_dist_ge
      (fun _ ↦ MeasurableSet.of_discrete) (by simpa only [Real.dist_eq, Function.comp_apply] using
        lrtStat_sub_zeroFrailtyLimitStat_tendstoInMeasure M hA hε)
end NearZeroFrailty

end Papers.arxiv_2610_03685

end
