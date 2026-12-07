module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhinav Chakraborty, Subha Maity, "The
   Statistical Cost of Adaptation in Multi-Source Transfer Learning", arXiv:2605.09471 (v1),
   https://arxiv.org/abs/2605.09471v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_09471.Setup

import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import PaperLib.Statistics.HighDimensional.MetricAssouad
import TauCeti.Probability.Independence.Basic

/-!
# Oracle Minimax Rate for Multi-Source Transfer Learning

Formalizes the oracle minimax rate characterization, the
oracle subset-weighted estimator and bias-variance trade-off, the single-source and uniform-bias
specializations
(Remark 4 parts 1 and 2), the multivariate Assouad lower bound,
the complete upper and lower bound proofs, two source note witnesses for Definition 1
and Theorem 2, and a joint intended-domain non-vacuity witness at
`d = 2, m = 2`.

## Main declarations

- **Oracle subset-weighted estimator and upper bound**:
  `oracleSubsetWeightedEstimator`,
  `oracleSubsetWeightedEstimator_def`,
  `measurable_oracleSubsetWeightedEstimator`,
  `integrable_norm_sub_sq_oracleSubsetWeightedEstimator`,
  `oracleSubsetWeightedEstimator_transferRiskReal_le`,
  `oracleSubsetWeightedEstimator_transferSqRisk_le`,
  `exists_oracleOptimalSubset`,
  `oracle_minimax_rate_upper`.
- **Multivariate Assouad lower bound and oracle minimax theorem**:
  `multivar_lower_bound`,
  `oracle_minimax_rate_lower`,
  `oracle_minimax_rate_two_sided`,
  `oracleRate_fin_one_two_sided`,
  `oracleMinimaxERisk_fin_one_two_sided`,
  `oracleRate_uniformBiasBall_two_sided`,
  `oracleMinimaxERisk_uniformBiasBall_two_sided`.
- **Source note witnesses and non-vacuity**:
  `uncentered_setup_nonunique_targetMean`,
  `modalVoteEstimator`,
  `modalVoteEstimator_def`,
  `measurable_modalVoteEstimator`,
  `small_Cτ_modalVote_beats_oracleRate`,
  `oracle_minimax_rate_nonvacuity_fin_two`.

## Source correspondence

- `JMLR-sections/setup_v3.tex` (`arXiv:2605.09471`):
  - Definition 1: `uncentered_setup_nonunique_targetMean`.
  - Theorem 2: `oracle_minimax_rate_upper`, `oracle_minimax_rate_lower`,
    `oracle_minimax_rate_two_sided`, `small_Cτ_modalVote_beats_oracleRate`.
  - Remark 3: `oracleSubsetWeightedEstimator`,
    `oracleSubsetWeightedEstimator_def`, `measurable_oracleSubsetWeightedEstimator`,
    `oracleSubsetWeightedEstimator_transferRiskReal_le`, `exists_oracleOptimalSubset`.
  - Remark 4 (parts 1 and 2):
    `oracleRate_fin_one_two_sided`, `oracleMinimaxERisk_fin_one_two_sided`,
    `oracleRate_uniformBiasBall_two_sided`, `oracleMinimaxERisk_uniformBiasBall_two_sided`.
- `JMLR-supp/supp-sec-2.tex`:
  - Lemma 26: `multivar_lower_bound`.
  - Appendix A.2 (proof of Theorem 2): `oracle_minimax_rate_lower`,
    `oracle_minimax_rate_upper`, `oracle_minimax_rate_two_sided`.

## Formalization notes

Two statement discrepancies in `JMLR-sections/setup_v3.tex`
(`arXiv:2605.09471`) are witnessed constructively below:
1. Definition 1 omits the centering requirement $\mathbb{E}_P[\widetilde{\theta}_k] =
   \theta_k^\star$. Without centering, `uncentered_setup_nonunique_targetMean` shows that the
   point mass `Measure.dirac 0` satisfies the directional sub-Gaussian tail condition of
   Eq. (2.1) simultaneously for two distinct target parameters $\theta_0^\star = 0$
   and $\theta_0' = \tfrac{1}{2} e_0$ at $d = 1, m = 1, C_\tau = 2, \tau = 1, n = (1, 1), h_1 = 0$.
2. Theorem 2 asserts a minimax lower bound $c \cdot \mathfrak{R}$ for
   arbitrary $C_\tau > 0$ from Definition 1, whereas the Gaussian lower-bound construction
   requires $C_\tau \ge 1/2$. When $C_\tau = 1/8 < 1/2$, `small_Cτ_modalVote_beats_oracleRate`
   shows that every distribution in `transferClass 1 m 0 (fun _ ↦ 1) 1 (1 / 8)` places mass at
   least $3/4$ on $\theta_0^\star$ at every domain $k$, so `modalVoteEstimator` achieves
   exponentially decaying MSE in $m$ and strictly beats `c * oracleRate` for every `c > 0` once
   $m$ is large enough.
-/

public section

noncomputable section

open InformationTheory MeasureTheory ProbabilityTheory Filter Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal
open scoped ProbabilityTheory Topology

namespace Papers.arxiv_2605_09471

/-! ### 1. Oracle Subset-Weighted Estimator and Upper Bound -/

section OracleUpperBound

/-- Sample-size-weighted average estimator
$\widehat{\theta}_{0, S} := N_S^{-1} \sum_{k \in S} n_k \omega_k$ over a domain subset
$S \subseteq \{0, \dots, m\}$. -/
@[expose] def oracleSubsetWeightedEstimator {d m : ℕ} (n : Fin (m + 1) → ℕ)
    (S : Finset (Fin (m + 1))) (ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (∑ k ∈ S, (n k : ℝ))⁻¹ • ∑ k ∈ S, (n k : ℝ) • ω k

/-- Definitional unfolding of `oracleSubsetWeightedEstimator`. -/
lemma oracleSubsetWeightedEstimator_def {d m : ℕ} (n : Fin (m + 1) → ℕ)
    (S : Finset (Fin (m + 1))) (ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    oracleSubsetWeightedEstimator n S ω =
      (∑ k ∈ S, (n k : ℝ))⁻¹ • ∑ k ∈ S, (n k : ℝ) • ω k := rfl

/-- Measurability of `oracleSubsetWeightedEstimator` as a function of `ω`. -/
@[fun_prop]
theorem measurable_oracleSubsetWeightedEstimator {d m : ℕ} (n : Fin (m + 1) → ℕ)
    (S : Finset (Fin (m + 1))) :
    Measurable (oracleSubsetWeightedEstimator (d := d) n S) := by
  have hfun : (oracleSubsetWeightedEstimator (d := d) n S) =
      fun ω ↦ (∑ k ∈ S, (n k : ℝ))⁻¹ • ∑ k ∈ S, (n k : ℝ) • ω k :=
    funext (oracleSubsetWeightedEstimator_def n S)
  rw [hfun]; fun_prop

private lemma norm_sq_eq_sum_inner_single {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    ‖z‖ ^ 2 = ∑ i : Fin d, ⟪EuclideanSpace.single i (1 : ℝ), z⟫_ℝ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Real.norm_eq_abs, sq_abs, EuclideanSpace.inner_single_left, conj_trivial, one_mul]

private lemma sum_n_pos_of_mem_sourceSubsets {m : ℕ} {n : Fin (m + 1) → ℕ}
    (hn : ∀ k, 1 ≤ n k) {S : Finset (Fin (m + 1))} (hS : S ∈ sourceSubsets m) :
    0 < ∑ k ∈ S, (n k : ℝ) :=
  lt_of_lt_of_le (by exact_mod_cast hn 0)
    (Finset.single_le_sum (fun k _ ↦ Nat.cast_nonneg (n k)) ((mem_sourceSubsets_iff m S).mp hS))

private lemma memLp_two_coord_sub_of_mem_transferClass {d m : ℕ} {h : Fin m → ℝ}
    {n : Fin (m + 1) → ℕ} {τ Cτ : ℝ}
    {P : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin d))}
    (hP : P ∈ transferClass d m h n τ Cτ) (k : Fin (m + 1)) :
    MemLp (fun ω ↦ ω k - ∫ ω', ω' k ∂P) 2 P := by
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_mem_transferClass hP
  exact (memLp_two_iff_integrable_sq_norm
    (((measurable_pi_apply k).sub measurable_const).aestronglyMeasurable)).mpr
    (integrable_norm_sub_sq_of_mem_transferClass hP k)

private lemma oracleSubsetWeightedEstimator_sub_eq {d m : ℕ} (n : Fin (m + 1) → ℕ)
    (S : Finset (Fin (m + 1))) (θ : Fin (m + 1) → EuclideanSpace ℝ (Fin d))
    (ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    oracleSubsetWeightedEstimator n S ω - θ 0 =
      (∑ k ∈ S, ((∑ j ∈ S, (n j : ℝ))⁻¹ * (n k : ℝ)) • (ω k - θ k)) +
        ((∑ k ∈ S, ((∑ j ∈ S, (n j : ℝ))⁻¹ * (n k : ℝ)) • θ k) - θ 0) := by
  rw [oracleSubsetWeightedEstimator_def, Finset.smul_sum]
  have hsmul : ∑ k ∈ S, (∑ j ∈ S, (n j : ℝ))⁻¹ • (n k : ℝ) • ω k =
      ∑ k ∈ S, ((∑ j ∈ S, (n j : ℝ))⁻¹ * (n k : ℝ)) • ω k :=
    Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul]
  rw [hsmul]
  simp only [smul_sub, Finset.sum_sub_distrib]
  abel

/-- Squared estimation error of `oracleSubsetWeightedEstimator n S` is Bochner integrable under
any distribution `P ∈ transferClass d m h n τ Cτ` whenever `S ∈ sourceSubsets m`. -/
theorem integrable_norm_sub_sq_oracleSubsetWeightedEstimator {d m : ℕ} {h : Fin m → ℝ}
    {n : Fin (m + 1) → ℕ} {τ Cτ : ℝ}
    {P : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin d))}
    (hP : P ∈ transferClass d m h n τ Cτ) (S : Finset (Fin (m + 1))) :
    Integrable (fun ω ↦ ‖oracleSubsetWeightedEstimator n S ω - targetMean P‖ ^ 2) P := by
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_mem_transferClass hP
  let w : Fin (m + 1) → ℝ := fun k ↦ (∑ j ∈ S, (n j : ℝ))⁻¹ * (n k : ℝ)
  let θ : Fin (m + 1) → EuclideanSpace ℝ (Fin d) := fun k ↦ ∫ ω, ω k ∂P
  have hdev : MemLp (fun ω ↦ ∑ k ∈ S, w k • (ω k - θ k)) 2 P :=
    memLp_finsetSum S fun k _ ↦ (memLp_two_coord_sub_of_mem_transferClass hP k).const_smul (w k)
  have htot : MemLp (fun ω ↦ (∑ k ∈ S, w k • (ω k - θ k)) +
      ((∑ k ∈ S, w k • θ k) - θ 0)) 2 P :=
    hdev.add (memLp_const _)
  have hfun : ∀ ω, oracleSubsetWeightedEstimator n S ω - targetMean P =
      (∑ k ∈ S, w k • (ω k - θ k)) + ((∑ k ∈ S, w k • θ k) - θ 0) := fun ω ↦ by
    simpa [θ, targetMean_def] using oracleSubsetWeightedEstimator_sub_eq n S θ ω
  simp_rw [hfun]
  exact (memLp_two_iff_integrable_sq_norm htot.aestronglyMeasurable).mp htot

private lemma oracleSubsetWeightedEstimator_coord_var {d m : ℕ} {h : Fin m → ℝ}
    {n : Fin (m + 1) → ℕ} {τ Cτ : ℝ}
    {P : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin d))}
    (hP : P ∈ transferClass d m h n τ Cτ) (S : Finset (Fin (m + 1)))
    (w : Fin (m + 1) → ℝ) (i : Fin d) :
    let θ : Fin (m + 1) → EuclideanSpace ℝ (Fin d) := fun k ↦ ∫ ω, ω k ∂P
    let Z : Fin (m + 1) → (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
      fun k ω ↦ ω k - θ k
    ∫ ω, ⟪EuclideanSpace.single i (1 : ℝ), ∑ k ∈ S, w k • Z k ω⟫_ℝ ^ 2 ∂P =
      ∑ k ∈ S, w k ^ 2 * ∫ ω, ⟪EuclideanSpace.single i (1 : ℝ), Z k ω⟫_ℝ ^ 2 ∂P := by
  intro θ Z
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_mem_transferClass hP
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
  let Y : Fin (m + 1) → (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun k ω ↦ w k * ⟪e, Z k ω⟫_ℝ
  have hZ_memLp : ∀ k, MemLp (Z k) 2 P := fun k ↦ memLp_two_coord_sub_of_mem_transferClass hP k
  have hY_memLp : ∀ k, MemLp (Y k) 2 P := fun k ↦ by
    have hlin : MemLp (fun ω ↦ ⟪e, Z k ω⟫_ℝ) 2 P := by
      simpa using (hZ_memLp k).continuousLinearMap_comp (innerSL ℝ e)
    exact hlin.const_mul (w k)
  have hZ_mean : ∀ k, ∫ ω, Z k ω ∂P = 0 := fun k ↦ by
    change ∫ ω, (ω k - θ k) ∂P = 0
    rw [integral_sub (integrable_coord_of_mem_transferClass hP k) (integrable_const (θ k)),
      integral_const, probReal_univ, one_smul, sub_self]
  have hY_mean : ∀ k, ∫ ω, Y k ω ∂P = 0 := fun k ↦ by
    have hcomm : ∫ ω, ⟪e, Z k ω⟫_ℝ ∂P = ⟪e, ∫ ω, Z k ω ∂P⟫_ℝ :=
      (innerSL ℝ e).integral_comp_comm ((hZ_memLp k).integrable one_le_two)
    rw [show (fun ω ↦ Y k ω) = fun ω ↦ w k * ⟪e, Z k ω⟫_ℝ from rfl, integral_const_mul,
      hcomm, hZ_mean k, inner_zero_right, mul_zero]
  have hY_indep : iIndepFun Y P := (iIndepFun_of_mem_transferClass hP).comp
    (fun k v ↦ w k * ⟪e, v - θ k⟫_ℝ) fun k ↦ by fun_prop
  have hsum_memLp : MemLp (fun ω ↦ ∑ k ∈ S, Y k ω) 2 P := memLp_finsetSum S fun k _ ↦ hY_memLp k
  have hsum_mean : ∫ ω, (∑ k ∈ S, Y k ω) ∂P = 0 := by
    rw [integral_finsetSum S (f := Y) fun k _ ↦ (hY_memLp k).integrable one_le_two]
    exact Finset.sum_eq_zero fun k _ ↦ hY_mean k
  have hvar_sum : variance (fun ω ↦ ∑ k ∈ S, Y k ω) P = ∫ ω, (∑ k ∈ S, Y k ω) ^ 2 ∂P := by
    rw [variance_eq_sub hsum_memLp]
    simp only [Pi.pow_apply, hsum_mean, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero]
  have hvar_term : ∀ k, variance (Y k) P = ∫ ω, Y k ω ^ 2 ∂P := fun k ↦ by
    rw [variance_eq_sub (hY_memLp k)]
    simp only [Pi.pow_apply, hY_mean k, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero]
  have hsum_fn : (fun ω ↦ ∑ k ∈ S, Y k ω) = ∑ k ∈ S, Y k :=
    funext fun ω ↦ (Finset.sum_apply ω S Y).symm
  have hvar_add := IndepFun.variance_sum (s := S) (fun k _ ↦ hY_memLp k)
    (fun j _ k _ hjk ↦ hY_indep.indepFun hjk)
  have hsum_eq : ∀ ω, ⟪EuclideanSpace.single i (1 : ℝ), ∑ k ∈ S, w k • Z k ω⟫_ℝ =
      ∑ k ∈ S, Y k ω := fun ω ↦ by
    rw [inner_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_smul_right]
  simp_rw [hsum_eq]
  rw [← hvar_sum, hsum_fn, hvar_add]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hvar_term k]
  simp only [Y, e, mul_pow, integral_const_mul]

/-- **Oracle weighted estimator MSE upper bound**: for any
subset `S ∈ sourceSubsets m` and any `P ∈ transferClass d m h n τ Cτ`, the real-valued MSE of
`oracleSubsetWeightedEstimator n S` is at most
`max (4 * Cτ) 1 * oracleRateTerm d m h n τ S`. -/
theorem oracleSubsetWeightedEstimator_transferRiskReal_le {d m : ℕ} {h : Fin m → ℝ}
    {n : Fin (m + 1) → ℕ} {τ Cτ : ℝ}
    {P : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin d))}
    (hP : P ∈ transferClass d m h n τ Cτ) {S : Finset (Fin (m + 1))}
    (hS : S ∈ sourceSubsets m) :
    transferRiskReal (oracleSubsetWeightedEstimator n S) (targetMean P) P ≤
      max (4 * Cτ) 1 * oracleRateTerm d m h n τ S := by
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_mem_transferClass hP
  have hn : ∀ k, 1 ≤ n k := hP.2.2.2.1
  have hball : (fun k ↦ ∫ ω, ω k ∂P) ∈ biasBall d m h :=
    integral_mem_biasBall_of_mem_transferClass hP
  let θ : Fin (m + 1) → EuclideanSpace ℝ (Fin d) := fun k ↦ ∫ ω, ω k ∂P
  let N : ℝ := ∑ k ∈ S, (n k : ℝ)
  have hN_pos : 0 < N := sum_n_pos_of_mem_sourceSubsets hn hS
  let w : Fin (m + 1) → ℝ := fun k ↦ N⁻¹ * (n k : ℝ)
  have hw_nn : ∀ k, 0 ≤ w k := fun k ↦ mul_nonneg (inv_nonneg.mpr hN_pos.le) (Nat.cast_nonneg _)
  have hw_sum : ∑ k ∈ S, w k = 1 := by
    simp only [w, ← Finset.mul_sum]; exact inv_mul_cancel₀ hN_pos.ne'
  let Z : Fin (m + 1) → (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun k ω ↦ ω k - θ k
  let dev : (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ ∑ k ∈ S, w k • Z k ω
  let b : EuclideanSpace ℝ (Fin d) := (∑ k ∈ S, w k • θ k) - θ 0
  have hZ_memLp : ∀ k, MemLp (Z k) 2 P := fun k ↦ memLp_two_coord_sub_of_mem_transferClass hP k
  have hZ_int : ∀ k, Integrable (Z k) P := fun k ↦ (hZ_memLp k).integrable one_le_two
  have hZ_mean : ∀ k, ∫ ω, Z k ω ∂P = 0 := fun k ↦ by
    change ∫ ω, (ω k - θ k) ∂P = 0
    rw [integral_sub (integrable_coord_of_mem_transferClass hP k) (integrable_const (θ k)),
      integral_const, probReal_univ, one_smul, sub_self]
  have hdev_memLp : MemLp dev 2 P :=
    memLp_finsetSum S fun k _ ↦ (hZ_memLp k).const_smul (w k)
  have hdev_int : Integrable dev P := hdev_memLp.integrable one_le_two
  have hdev_mean : ∫ ω, dev ω ∂P = 0 := by
    rw [show dev = fun ω ↦ ∑ k ∈ S, w k • Z k ω from rfl,
      integral_finsetSum S (f := fun k ω ↦ w k • Z k ω) fun k _ ↦ (hZ_int k).smul (w k)]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [integral_smul, hZ_mean k, smul_zero]
  have hcross_int : Integrable (fun ω ↦ 2 * ⟪dev ω, b⟫_ℝ) P :=
    (hdev_int.inner_const b).const_mul 2
  have hcross_mean : ∫ ω, 2 * ⟪dev ω, b⟫_ℝ ∂P = 0 := by
    have hcomm : (fun ω ↦ 2 * ⟪dev ω, b⟫_ℝ) = fun ω ↦ 2 * ⟪b, dev ω⟫_ℝ :=
      funext fun ω ↦ by rw [real_inner_comm]
    rw [hcomm, integral_const_mul, integral_inner hdev_int, hdev_mean, inner_zero_right, mul_zero]
  have hdev_sq_int : Integrable (fun ω ↦ ‖dev ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hdev_memLp.aestronglyMeasurable).mp hdev_memLp
  have hfun : ∀ ω, oracleSubsetWeightedEstimator n S ω - targetMean P = dev ω + b := fun ω ↦ by
    simpa [θ, targetMean_def, dev, b, Z, w, N] using oracleSubsetWeightedEstimator_sub_eq n S θ ω
  have hdecomp : transferRiskReal (oracleSubsetWeightedEstimator n S) (targetMean P) P =
      (∫ ω, ‖dev ω‖ ^ 2 ∂P) + ‖b‖ ^ 2 := by
    rw [transferRiskReal_def]
    simp_rw [hfun, norm_add_sq_real]
    rw [integral_add (f := fun ω ↦ ‖dev ω‖ ^ 2 + 2 * ⟪dev ω, b⟫_ℝ) (g := fun _ ↦ ‖b‖ ^ 2)
        (hdev_sq_int.add hcross_int) (integrable_const (‖b‖ ^ 2)),
      integral_add (f := fun ω ↦ ‖dev ω‖ ^ 2) (g := fun ω ↦ 2 * ⟪dev ω, b⟫_ℝ)
        hdev_sq_int hcross_int,
      hcross_mean, add_zero, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hZ_coord_int : ∀ (k : Fin (m + 1)) (i : Fin d),
      Integrable (fun ω ↦ ⟪EuclideanSpace.single i (1 : ℝ), Z k ω⟫_ℝ ^ 2) P := fun k i ↦ by
    have hlin : MemLp (fun ω ↦ ⟪EuclideanSpace.single i (1 : ℝ), Z k ω⟫_ℝ) 2 P := by
      simpa using (hZ_memLp k).continuousLinearMap_comp
        (innerSL ℝ (EuclideanSpace.single i (1 : ℝ)))
    exact hlin.integrable_sq
  have hdev_var_eq : ∫ ω, ‖dev ω‖ ^ 2 ∂P = ∑ k ∈ S, w k ^ 2 * ∫ ω, ‖Z k ω‖ ^ 2 ∂P := by
    have hdev_coord_int : ∀ i : Fin d,
        Integrable (fun ω ↦ ⟪EuclideanSpace.single i (1 : ℝ), dev ω⟫_ℝ ^ 2) P := fun i ↦ by
      have hlin : MemLp (fun ω ↦ ⟪EuclideanSpace.single i (1 : ℝ), dev ω⟫_ℝ) 2 P := by
        simpa using hdev_memLp.continuousLinearMap_comp
          (innerSL ℝ (EuclideanSpace.single i (1 : ℝ)))
      exact hlin.integrable_sq
    rw [show (fun ω ↦ ‖dev ω‖ ^ 2) = fun ω ↦ ∑ i : Fin d,
          ⟪EuclideanSpace.single i (1 : ℝ), dev ω⟫_ℝ ^ 2 from
        funext fun ω ↦ norm_sq_eq_sum_inner_single (dev ω),
      integral_finsetSum Finset.univ fun i _ ↦ hdev_coord_int i]
    simp_rw [show ∀ i, ∫ ω, ⟪EuclideanSpace.single i (1 : ℝ), dev ω⟫_ℝ ^ 2 ∂P =
        ∑ k ∈ S, w k ^ 2 * ∫ ω, ⟪EuclideanSpace.single i (1 : ℝ), Z k ω⟫_ℝ ^ 2 ∂P from
      fun i ↦ oracleSubsetWeightedEstimator_coord_var hP S w i]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.mul_sum, ← integral_finsetSum Finset.univ fun i _ ↦ hZ_coord_int k i]
    congr 2; ext ω; exact (norm_sq_eq_sum_inner_single (Z k ω)).symm
  have hvar_le : ∫ ω, ‖dev ω‖ ^ 2 ∂P ≤ 4 * Cτ * ((d : ℝ) * τ ^ 2 / N) := by
    rw [hdev_var_eq]
    calc ∑ k ∈ S, w k ^ 2 * ∫ ω, ‖Z k ω‖ ^ 2 ∂P
        ≤ ∑ k ∈ S, w k ^ 2 * (4 * Cτ * d * τ ^ 2 / (n k : ℝ)) := by
          refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          simpa only [Z, θ] using integral_norm_sub_sq_le_of_mem_transferClass hP k
      _ = ∑ k ∈ S, (4 * Cτ * (d : ℝ) * τ ^ 2 / N ^ 2) * (n k : ℝ) :=
          Finset.sum_congr rfl fun k _ ↦ by
            have hnk_ne : (n k : ℝ) ≠ 0 := by exact_mod_cast (by have := hn k; omega : n k ≠ 0)
            dsimp only [w]; field_simp [hN_pos.ne', hnk_ne]
      _ = (4 * Cτ * (d : ℝ) * τ ^ 2 / N ^ 2) * N := by rw [← Finset.mul_sum]
      _ = 4 * Cτ * ((d : ℝ) * τ ^ 2 / N) := by field_simp [hN_pos.ne']
  let hS_sup : ℝ := (insert 0 S).sup' (Finset.insert_nonempty 0 S) (padBias h)
  have hbias_le : ‖b‖ ≤ hS_sup := by
    have hb_eq : b = ∑ k ∈ S, w k • (θ k - θ 0) := by
      dsimp only [b]; simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw_sum,
        one_smul]
    calc ‖b‖ = ‖∑ k ∈ S, w k • (θ k - θ 0)‖ := by rw [hb_eq]
      _ ≤ ∑ k ∈ S, ‖w k • (θ k - θ 0)‖ := norm_sum_le S _
      _ = ∑ k ∈ S, w k * ‖θ k - θ 0‖ :=
          Finset.sum_congr rfl fun k _ ↦ by rw [norm_smul, Real.norm_of_nonneg (hw_nn k)]
      _ ≤ ∑ k ∈ S, w k * hS_sup := by
          refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (hw_nn k)
          have hpad_k : ‖θ k - θ 0‖ ≤ padBias h k := by
            cases k using Fin.cases with
            | zero => simp [padBias_zero]
            | succ j => rw [padBias_succ]; exact (mem_biasBall_iff d m h θ).mp hball j
          exact hpad_k.trans (Finset.le_sup' (padBias h) (Finset.mem_insert_of_mem hk))
      _ = hS_sup := by rw [← Finset.sum_mul, hw_sum, one_mul]
  have hbias_sq_le : ‖b‖ ^ 2 ≤ hS_sup ^ 2 := pow_le_pow_left₀ (norm_nonneg b) hbias_le 2
  have hterm1_nn : 0 ≤ (d : ℝ) * τ ^ 2 / N := by positivity
  rw [hdecomp, oracleRateTerm_def]
  calc (∫ ω, ‖dev ω‖ ^ 2 ∂P) + ‖b‖ ^ 2
      ≤ 4 * Cτ * ((d : ℝ) * τ ^ 2 / N) + 1 * hS_sup ^ 2 := by linarith [hvar_le, hbias_sq_le]
    _ ≤ max (4 * Cτ) 1 * ((d : ℝ) * τ ^ 2 / N) + max (4 * Cτ) 1 * hS_sup ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hterm1_nn)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg hS_sup))
    _ = max (4 * Cτ) 1 * ((d : ℝ) * τ ^ 2 / N + hS_sup ^ 2) := by ring

/-- Extended-real MSE upper bound for `oracleSubsetWeightedEstimator n S` under any
`P ∈ transferClass d m h n τ Cτ` whenever `S ∈ sourceSubsets m`. -/
theorem oracleSubsetWeightedEstimator_transferSqRisk_le {d m : ℕ} {h : Fin m → ℝ}
    {n : Fin (m + 1) → ℕ} {τ Cτ : ℝ}
    {P : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin d))}
    (hP : P ∈ transferClass d m h n τ Cτ) {S : Finset (Fin (m + 1))}
    (hS : S ∈ sourceSubsets m) :
    transferSqRisk (oracleSubsetWeightedEstimator n S) (targetMean P) P ≤
      ENNReal.ofReal (max (4 * Cτ) 1 * oracleRateTerm d m h n τ S) := by
  rw [transferSqRisk_eq_ofReal_transferRiskReal
    (integrable_norm_sub_sq_oracleSubsetWeightedEstimator hP S)]
  exact ENNReal.ofReal_le_ofReal (oracleSubsetWeightedEstimator_transferRiskReal_le hP hS)

/-- Existence of an oracle-optimal subset `S★ ∈ sourceSubsets m` attaining `oracleRate d m h n τ`.
-/
theorem exists_oracleOptimalSubset (d m : ℕ) (h : Fin m → ℝ) (n : Fin (m + 1) → ℕ) (τ : ℝ) :
    ∃ S ∈ sourceSubsets m, oracleRateTerm d m h n τ S = oracleRate d m h n τ := by
  obtain ⟨S, hS, hmin⟩ :=
    (sourceSubsets m).exists_min_image (oracleRateTerm d m h n τ) (sourceSubsets_nonempty m)
  exact ⟨S, hS, le_antisymm (le_oracleRate d m h n τ hmin) (oracleRate_le d m h n τ hS)⟩

/-- **Oracle minimax upper bound**: evaluating at an
oracle-optimal subset `S★` yields
`oracleMinimaxERisk d m h n τ Cτ ≤ ENNReal.ofReal (max (4 * Cτ) 1 * oracleRate d m h n τ)`. -/
theorem oracle_minimax_rate_upper (d m : ℕ) (h : Fin m → ℝ) (n : Fin (m + 1) → ℕ) (τ Cτ : ℝ) :
    oracleMinimaxERisk d m h n τ Cτ ≤
      ENNReal.ofReal (max (4 * Cτ) 1 * oracleRate d m h n τ) := by
  obtain ⟨S, hS, hS_eq⟩ := exists_oracleOptimalSubset d m h n τ
  refine (oracleMinimaxERisk_le (measurable_oracleSubsetWeightedEstimator n S)).trans
    (iSup_le fun P ↦ ?_)
  rw [← hS_eq]
  exact oracleSubsetWeightedEstimator_transferSqRisk_le P.2 hS

end OracleUpperBound

/-! ### 2. Multivariate Assouad Lower Bound -/

section MultivariateLowerBound

private noncomputable def activeScaleSubset {d m : ℕ} (h : Fin m → ℝ) (η : ℝ) :
    Finset (Fin (m + 1)) :=
  Finset.univ.filter (fun k : Fin (m + 1) ↦ padBias h k / (2 * Real.sqrt d) ≤ η)

private lemma zero_mem_activeScaleSubset {d m : ℕ} {h : Fin m → ℝ} {η : ℝ} (hη : 0 ≤ η) :
    (0 : Fin (m + 1)) ∈ activeScaleSubset (d := d) h η := by
  simp only [activeScaleSubset, Finset.mem_filter, Finset.mem_univ, true_and, padBias_zero,
    zero_div]
  exact hη

private noncomputable def hypercubeBiasTuple {d m : ℕ} (h : Fin m → ℝ) (η : ℝ)
    (u : Fin d → Bool) (k : Fin (m + 1)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j : Fin d ↦
    if u j then η + padBias h k / (2 * Real.sqrt d)
    else if k ∈ activeScaleSubset (d := d) h η then padBias h k / (2 * Real.sqrt d)
    else η + padBias h k / (2 * Real.sqrt d)

private lemma hypercubeBiasTuple_mem_biasBall {d m : ℕ} (hd : 1 ≤ d) {h : Fin m → ℝ}
    (hh : ∀ k, 0 ≤ h k) {η : ℝ} (hη : 0 ≤ η) (u : Fin d → Bool) :
    hypercubeBiasTuple h η u ∈ biasBall d m h := by
  rw [mem_biasBall_iff]; intro k
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hk_nn : 0 ≤ h k := hh k
  have h0_mem := zero_mem_activeScaleSubset (d := d) (h := h) hη
  have hcoord_le : ∀ j : Fin d,
      |hypercubeBiasTuple h η u k.succ j - hypercubeBiasTuple h η u 0 j| ≤
        h k / Real.sqrt d := fun j ↦ by
    simp only [hypercubeBiasTuple, padBias_zero, zero_div, add_zero, h0_mem, ↓reduceIte,
      padBias_succ]
    by_cases hkT : k.succ ∈ activeScaleSubset (d := d) h η
    · simp only [hkT, ↓reduceIte]
      have hdiff : ∀ b : Bool,
          (if b then η + h k / (2 * Real.sqrt d) else h k / (2 * Real.sqrt d)) -
            (if b then η else 0) = h k / (2 * Real.sqrt d) := fun b ↦ by cases b <;> simp
      rw [hdiff (u j), abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_left hk_nn hsqrt_pos (by linarith)
    · simp only [hkT, ↓reduceIte]
      have hlt : η < h k / (2 * Real.sqrt d) := by
        simpa only [activeScaleSubset, Finset.mem_filter, Finset.mem_univ, true_and,
          padBias_succ, not_le] using hkT
      cases huj : u j
      · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
        rw [abs_of_nonneg (by positivity)]
        have h2 : h k / (2 * Real.sqrt d) + h k / (2 * Real.sqrt d) = h k / Real.sqrt d := by
          field_simp [hsqrt_pos.ne']; ring
        linarith
      · simp only [↓reduceIte, add_sub_cancel_left]
        rw [abs_of_nonneg (by positivity)]
        exact div_le_div_of_nonneg_left hk_nn hsqrt_pos (by linarith)
  have hsq_le : ‖hypercubeBiasTuple h η u k.succ - hypercubeBiasTuple h η u 0‖ ^ 2 ≤ h k ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ j : Fin d, ‖(hypercubeBiasTuple h η u k.succ - hypercubeBiasTuple h η u 0) j‖ ^ 2
        ≤ ∑ _j : Fin d, (h k / Real.sqrt d) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord_le j) 2
      _ = (d : ℝ) * (h k / Real.sqrt d) ^ 2 := by simp
      _ = h k ^ 2 := by rw [div_pow, Real.sq_sqrt hd_pos.le]; field_simp [hd_pos.ne']
  exact (abs_le_of_sq_le_sq' hsq_le hk_nn).2

private lemma hypercubeTarget_dist_sq {d m : ℕ} (h : Fin m → ℝ) {η : ℝ} (hη : 0 ≤ η)
    (u v : Fin d → Bool) :
    dist (hypercubeBiasTuple h η u 0) (hypercubeBiasTuple h η v 0) ^ 2 =
      η ^ 2 * (hammingDist u v : ℝ) := by
  have h0_mem := zero_mem_activeScaleSubset (d := d) (h := h) hη
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
  have hterm : ∀ j : Fin d,
      ‖(hypercubeBiasTuple h η u 0 - hypercubeBiasTuple h η v 0) j‖ ^ 2 =
        if u j ≠ v j then η ^ 2 else 0 := fun j ↦ by
    simp only [PiLp.sub_apply, hypercubeBiasTuple, padBias_zero, zero_div, add_zero, h0_mem,
      ↓reduceIte, Real.norm_eq_abs, sq_abs]
    cases u j <;> cases v j <;> simp
  simp_rw [hterm]
  rw [hammingDist, Finset.card_filter]; push_cast; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by by_cases hij : u j = v j <;> simp [hij]

private lemma posDef_const_smul_one {d : ℕ} {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := by
  have hdiag : c • (1 : Matrix (Fin d) (Fin d) ℝ) = Matrix.diagonal fun _ : Fin d ↦ c := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiag]; exact Matrix.PosDef.diagonal fun _ ↦ hc

private lemma inv_const_smul_one {d : ℕ} {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ hc, one_smul]

private lemma hypercube_klDiv_le {d m : ℕ} {h : Fin m → ℝ} {n : Fin (m + 1) → ℕ}
    (hn : ∀ k, 1 ≤ n k) {τ : ℝ} (hτ : 0 < τ) {η : ℝ}
    (hcap : η ^ 2 * ∑ k ∈ activeScaleSubset (d := d) h η, (n k : ℝ) / τ ^ 2 ≤ 1)
    (u : Fin d → Bool) (j : Fin d) :
    klDiv
        (Measure.pi fun k : Fin (m + 1) ↦ multivariateGaussian (hypercubeBiasTuple h η u k)
          ((τ ^ 2 / (n k : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)))
        (Measure.pi fun k : Fin (m + 1) ↦ multivariateGaussian
          (hypercubeBiasTuple h η (hypercubeFlip u j) k)
          ((τ ^ 2 / (n k : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ))) ≤
      ENNReal.ofReal (1 / 2) := by
  let S : Fin (m + 1) → Matrix (Fin d) (Fin d) ℝ :=
    fun k ↦ (τ ^ 2 / (n k : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hS_pos : ∀ k, (S k).PosDef := fun k ↦
    posDef_const_smul_one (div_pos (sq_pos_of_pos hτ) (by exact_mod_cast hn k))
  let v : Fin d → Bool := hypercubeFlip u j
  rw [klDiv_pi_eq_sum (fun k ↦ multivariateGaussian (hypercubeBiasTuple h η u k) (S k))
    (fun k ↦ multivariateGaussian (hypercubeBiasTuple h η v k) (S k))]
  have hterm : ∀ k : Fin (m + 1),
      klDiv (multivariateGaussian (hypercubeBiasTuple h η u k) (S k))
          (multivariateGaussian (hypercubeBiasTuple h η v k) (S k)) =
        ENNReal.ofReal (if k ∈ activeScaleSubset (d := d) h η then
          (1 / 2 : ℝ) * η ^ 2 * ((n k : ℝ) / τ ^ 2) else 0) := fun k ↦ by
    rw [klDiv_multivariateGaussian_same_cov _ _ (hS_pos k)]
    have hnk_pos : (0 : ℝ) < n k := by exact_mod_cast hn k
    have hSinv : (S k)⁻¹ = ((n k : ℝ) / τ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      dsimp only [S]
      rw [inv_const_smul_one (div_pos (sq_pos_of_pos hτ) hnk_pos).ne', inv_div]
    have hquad : ⟪hypercubeBiasTuple h η v k - hypercubeBiasTuple h η u k,
        (S k)⁻¹.toEuclideanLin (hypercubeBiasTuple h η v k - hypercubeBiasTuple h η u k)⟫_ℝ =
        ((n k : ℝ) / τ ^ 2) * ‖hypercubeBiasTuple h η v k - hypercubeBiasTuple h η u k‖ ^ 2 := by
      rw [hSinv, map_smul, LinearMap.smul_apply,
        show (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin = LinearMap.id from Matrix.toLpLin_one 2,
        LinearMap.id_apply, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hnorm_sq : ‖hypercubeBiasTuple h η v k - hypercubeBiasTuple h η u k‖ ^ 2 =
        if k ∈ activeScaleSubset (d := d) h η then η ^ 2 else 0 := by
      by_cases hkT : k ∈ activeScaleSubset (d := d) h η
      · simp only [hkT, ↓reduceIte, EuclideanSpace.norm_sq_eq]
        have hcoord : ∀ i : Fin d,
            ‖(hypercubeBiasTuple h η v k - hypercubeBiasTuple h η u k) i‖ ^ 2 =
              if i = j then η ^ 2 else 0 := fun i ↦ by
          by_cases hij : i = j
          · subst hij
            simp only [PiLp.sub_apply, hypercubeBiasTuple, hkT, ↓reduceIte, v,
              hypercubeFlip_self, Real.norm_eq_abs, sq_abs]
            cases u i <;> simp
          · simp only [PiLp.sub_apply, hypercubeBiasTuple, hkT, ↓reduceIte, v,
              hypercubeFlip_of_ne u hij, hij, sub_self, norm_zero, ne_eq,
              OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        simp_rw [hcoord]; simp
      · have heq : hypercubeBiasTuple h η v k = hypercubeBiasTuple h η u k := by
          ext i; simp [hypercubeBiasTuple, hkT]
        simp [hkT, heq]
    rw [hquad, hnorm_sq]
    by_cases hkT : k ∈ activeScaleSubset (d := d) h η
    · simp only [hkT, ↓reduceIte]
      congr 1; ring
    · simp [hkT]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by split_ifs <;> positivity]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hsum_eq : ∑ k ∈ activeScaleSubset (d := d) h η, (1 / 2 : ℝ) * η ^ 2 * ((n k : ℝ) / τ ^ 2) =
      (1 / 2 : ℝ) * (η ^ 2 * ∑ k ∈ activeScaleSubset (d := d) h η, (n k : ℝ) / τ ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum_eq]
  linarith

private lemma targetMean_pi_multivariateGaussian {d m : ℕ}
    (θ : Fin (m + 1) → EuclideanSpace ℝ (Fin d))
    (S : Fin (m + 1) → Matrix (Fin d) (Fin d) ℝ) :
    targetMean (Measure.pi fun k ↦ multivariateGaussian (θ k) (S k)) = θ 0 := by
  have hmp := measurePreserving_eval (fun k ↦ multivariateGaussian (θ k) (S k)) 0
  have heq : (∫ ω, ω 0 ∂Measure.pi fun k ↦ multivariateGaussian (θ k) (S k)) =
      ∫ x, x ∂(Measure.pi fun k ↦ multivariateGaussian (θ k) (S k)).map (Function.eval 0) :=
    (integral_map (μ := Measure.pi fun k ↦ multivariateGaussian (θ k) (S k))
      (φ := Function.eval 0) (f := id)
      (measurable_pi_apply 0).aemeasurable aestronglyMeasurable_id).symm
  rw [targetMean_def, heq, hmp.map_eq]
  exact integral_id_multivariateGaussian

/-- **Multivariate Assouad lower bound**: for `1 ≤ d`, `1 ≤ m`,
nonnegative bias bounds `h`, `1 ≤ n k`, `0 < τ`, `1 / 2 ≤ Cτ`, and any `η > 0` satisfying the
information-capacity inequality
$\eta^2 \sum_{k : h_k / (2 \sqrt{d}) \le \eta} n_k / \tau^2 \le 1$,
the oracle minimax risk satisfies
$\frac{1}{16} d \eta^2 \le \mathfrak{R}_{\mathrm{minimax}}(\mathbf{h}, \mathbf{n}, \tau, C_\tau)$.
-/
theorem multivar_lower_bound {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) {h : Fin m → ℝ}
    (hh : ∀ k, 0 ≤ h k) {n : Fin (m + 1) → ℕ} (hn : ∀ k, 1 ≤ n k) {τ Cτ : ℝ}
    (hτ : 0 < τ) (hCτ : 1 / 2 ≤ Cτ) {η : ℝ} (hη : 0 < η)
    (hcap : η ^ 2 * ∑ k ∈ Finset.univ.filter
      (fun k : Fin (m + 1) ↦ padBias h k / (2 * Real.sqrt d) ≤ η), (n k : ℝ) / τ ^ 2 ≤ 1) :
    ENNReal.ofReal ((1 / 16 : ℝ) * d * η ^ 2) ≤ oracleMinimaxERisk d m h n τ Cτ := by
  have _ := hm
  let ψ : (Fin d → Bool) → EuclideanSpace ℝ (Fin d) := fun u ↦ hypercubeBiasTuple h η u 0
  let P : (Fin d → Bool) → Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) := fun u ↦
    Measure.pi fun k : Fin (m + 1) ↦ multivariateGaussian (hypercubeBiasTuple h η u k)
      ((τ ^ 2 / (n k : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ))
  have hP_mem : ∀ u, P u ∈ transferClass d m h n τ Cτ := fun u ↦
    multivariateGaussian_pi_mem_transferClass
      (hypercubeBiasTuple_mem_biasBall hd hh hη.le u) hτ hCτ hn
  have hP_mean : ∀ u, targetMean (P u) = ψ u := fun u ↦
    targetMean_pi_multivariateGaussian (hypercubeBiasTuple h η u) _
  have hsep : η ^ 2 ≤ assouadMinSepRatio hd ψ 2 := by
    rw [assouadMinSepRatio_def]
    refine Finset.le_inf' _ _ fun p hp ↦ ?_
    have hham_pos : (0 : ℝ) < (hammingDist p.1 p.2 : ℝ) := by
      exact_mod_cast (Finset.mem_filter.mp hp).2
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      hypercubeTarget_dist_sq h hη.le p.1 p.2, mul_div_cancel_right₀ _ hham_pos.ne']
  refine le_oracleMinimaxERisk fun est hest ↦ ?_
  have hass := assouad_pseudoMetric_erisk_lower_bound_of_klDiv_le hd ψ P zero_lt_two
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (fun j u _ ↦ hypercube_klDiv_le hn hτ hcap u j) est
    fun u ↦ (continuous_id.dist continuous_const).measurable.comp hest
  have hsqrt : (1 : ℝ) - √((1 / 2 : ℝ) / 2) = 1 / 2 := by
    rw [show (1 / 2 : ℝ) / 2 = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hconst_le : (1 / 16 : ℝ) * d * η ^ 2 ≤
      (d : ℝ) / (2 : ℝ) ^ ((2 : ℝ) + 1) * assouadMinSepRatio hd ψ 2 *
        max (1 - √((1 / 2 : ℝ) / 2)) 0 := by
    rw [hsqrt, max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2),
      show (2 : ℝ) ^ ((2 : ℝ) + 1) = (2 : ℝ) ^ (3 : ℕ) by norm_cast]
    have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith [hsep]
  refine (ENNReal.ofReal_le_ofReal hconst_le).trans (hass.trans (iSup_le fun u ↦ ?_))
  have hrisk_eq : ∫⁻ x, ENNReal.ofReal (dist (est x) (ψ u) ^ (2 : ℝ)) ∂(P u) =
      transferSqRisk est (targetMean (P u)) (P u) := by
    rw [transferSqRisk_def, hP_mean u]
    exact lintegral_congr fun x ↦ by
      rw [dist_eq_norm, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hrisk_eq]
  exact le_iSup (fun Q : transferClass d m h n τ Cτ ↦ transferSqRisk est (targetMean Q.1) Q.1)
    ⟨P u, hP_mem u⟩

end MultivariateLowerBound

/-! ### 3. Oracle Minimax Lower Bound, Two-Sided Rate, and Specializations -/

section OracleMinimaxTheorem

private noncomputable def scaleFeasibleSet (d m : ℕ) (h : Fin m → ℝ) (n : Fin (m + 1) → ℕ)
    (τ : ℝ) : Set ℝ :=
  {η : ℝ | 0 ≤ η ∧ η ^ 2 * ∑ k ∈ Finset.univ.filter
    (fun k : Fin (m + 1) ↦ padBias h k / (2 * Real.sqrt d) ≤ η), (n k : ℝ) / τ ^ 2 ≤ 1}

private lemma scaleFeasibleSet_bddAbove {d m : ℕ} (h : Fin m → ℝ) {n : Fin (m + 1) → ℕ}
    (hn : ∀ k, 1 ≤ n k) {τ : ℝ} (hτ : 0 < τ) :
    BddAbove (scaleFeasibleSet d m h n τ) := by
  refine ⟨τ, fun η hη ↦ ?_⟩
  have h0_mem : (0 : Fin (m + 1)) ∈ Finset.univ.filter
      (fun k : Fin (m + 1) ↦ padBias h k / (2 * Real.sqrt d) ≤ η) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, padBias_zero, zero_div]
    exact hη.1
  have hsum_ge : (1 : ℝ) / τ ^ 2 ≤ ∑ k ∈ Finset.univ.filter
      (fun k : Fin (m + 1) ↦ padBias h k / (2 * Real.sqrt d) ≤ η), (n k : ℝ) / τ ^ 2 :=
    (div_le_div_of_nonneg_right (by exact_mod_cast hn 0) (sq_nonneg τ)).trans
      (Finset.single_le_sum (fun k _ ↦ div_nonneg (Nat.cast_nonneg _) (sq_nonneg τ)) h0_mem)
  have hsq : η ^ 2 ≤ τ ^ 2 := by
    have hmul : η ^ 2 * ((1 : ℝ) / τ ^ 2) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hsum_ge (sq_nonneg η)).trans hη.2
    rwa [← div_eq_mul_one_div, div_le_one (sq_pos_of_pos hτ)] at hmul
  exact (abs_le_of_sq_le_sq' hsq hτ.le).2

private lemma scaleFeasibleSet_exists_pos_mem {d m : ℕ} (h : Fin m → ℝ) {n : Fin (m + 1) → ℕ}
    (hn : ∀ k, 1 ≤ n k) {τ : ℝ} (hτ : 0 < τ) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ∈ scaleFeasibleSet d m h n τ := by
  let η₀ : ℝ := τ / Real.sqrt (∑ k : Fin (m + 1), (n k : ℝ))
  have hsum_pos : 0 < ∑ k : Fin (m + 1), (n k : ℝ) :=
    lt_of_lt_of_le (by exact_mod_cast hn 0)
      (Finset.single_le_sum (fun k _ ↦ Nat.cast_nonneg (n k)) (Finset.mem_univ 0))
  have hη₀_pos : 0 < η₀ := div_pos hτ (Real.sqrt_pos.mpr hsum_pos)
  refine ⟨η₀, hη₀_pos, hη₀_pos.le, ?_⟩
  have hsub : ∑ k ∈ Finset.univ.filter
      (fun k : Fin (m + 1) ↦ padBias h k / (2 * Real.sqrt d) ≤ η₀), (n k : ℝ) / τ ^ 2 ≤
      ∑ k : Fin (m + 1), (n k : ℝ) / τ ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun k ↦ div_nonneg (Nat.cast_nonneg _) (sq_nonneg τ)
  have hprod : η₀ ^ 2 * ∑ k : Fin (m + 1), (n k : ℝ) / τ ^ 2 = 1 := by
    dsimp only [η₀]; rw [div_pow, Real.sq_sqrt hsum_pos.le, ← Finset.sum_div]
    field_simp [hsum_pos.ne', hτ.ne']
  exact (mul_le_mul_of_nonneg_left hsub (sq_nonneg η₀)).trans_eq hprod

/-- **Oracle minimax lower bound**: when `1 ≤ d`, `1 ≤ m`, `0 ≤ h k`, `1 ≤ n k`, `0 < τ`,
and `1 / 2 ≤ Cτ`, optimizing the capacity threshold `η⋆` in `multivar_lower_bound` gives
`ENNReal.ofReal ((1 / 80 : ℝ) * oracleRate d m h n τ) ≤ oracleMinimaxERisk d m h n τ Cτ`. -/
theorem oracle_minimax_rate_lower {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) {h : Fin m → ℝ}
    (hh : ∀ k, 0 ≤ h k) {n : Fin (m + 1) → ℕ} (hn : ∀ k, 1 ≤ n k) {τ Cτ : ℝ}
    (hτ : 0 < τ) (hCτ : 1 / 2 ≤ Cτ) :
    ENNReal.ofReal ((1 / 80 : ℝ) * oracleRate d m h n τ) ≤ oracleMinimaxERisk d m h n τ Cτ := by
  let E : Set ℝ := scaleFeasibleSet d m h n τ
  obtain ⟨η₀, hη₀_pos, hη₀_mem⟩ := scaleFeasibleSet_exists_pos_mem (d := d) h hn hτ
  have hE_ne : E.Nonempty := ⟨η₀, hη₀_mem⟩
  have hE_bdd : BddAbove E := scaleFeasibleSet_bddAbove h hn hτ
  let ηStar : ℝ := sSup E
  have hηStar_pos : 0 < ηStar := hη₀_pos.trans_le (le_csSup hE_bdd hη₀_mem)
  have hstep1 : ENNReal.ofReal ((1 / 16 : ℝ) * d * ηStar ^ 2) ≤
      oracleMinimaxERisk d m h n τ Cτ := by
    by_cases htop : oracleMinimaxERisk d m h n τ Cτ = ⊤
    · rw [htop]; exact le_top
    · rw [← ENNReal.ofReal_toReal htop]
      refine ENNReal.ofReal_le_ofReal ?_
      let seq : ℕ → ℝ := fun k ↦ ηStar * (1 - 1 / ((k : ℝ) + 2))
      have hseq_pos : ∀ k : ℕ, 0 < seq k := fun k ↦
        mul_pos hηStar_pos (sub_pos.mpr ((one_div_lt_one_div_of_lt one_pos (by linarith)).trans_eq
          one_div_one))
      have hseq_lt : ∀ k : ℕ, seq k < ηStar := fun k ↦
        mul_lt_of_lt_one_right hηStar_pos (sub_lt_self 1 (by positivity))
      have hseq_le : ∀ k : ℕ, (1 / 16 : ℝ) * d * (seq k) ^ 2 ≤
          (oracleMinimaxERisk d m h n τ Cτ).toReal := fun k ↦ by
        obtain ⟨η, hη_mem, hη_gt⟩ := exists_lt_of_lt_csSup hE_ne (hseq_lt k)
        have hlow := (ENNReal.ofReal_le_iff_le_toReal htop).mp
          (multivar_lower_bound hd hm hh hn hτ hCτ ((hseq_pos k).trans hη_gt) hη_mem.2)
        have hmul : (1 / 16 : ℝ) * d * (seq k) ^ 2 ≤ (1 / 16 : ℝ) * d * η ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hseq_pos k).le hη_gt.le 2) (by positivity)
        exact hmul.trans hlow
      have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hseq_tend : Tendsto seq atTop (𝓝 ηStar) := by
        rw [← mul_one ηStar, ← sub_zero (1 : ℝ)]
        exact tendsto_const_nhds.mul (tendsto_const_nhds.sub hinv)
      have htend : Tendsto (fun k : ℕ ↦ (1 / 16 : ℝ) * d * (seq k) ^ 2)
          atTop (𝓝 ((1 / 16 : ℝ) * d * ηStar ^ 2)) :=
        tendsto_const_nhds.mul (hseq_tend.pow 2)
      exact le_of_tendsto htend (Eventually.of_forall hseq_le)
  have hstep2_delta : ∀ δ : ℝ, 0 < δ → oracleRate d m h n τ ≤ 5 * (d : ℝ) * (ηStar + δ) ^ 2 := by
    intro δ hδ
    let η : ℝ := ηStar + δ
    have hη_pos : 0 < η := add_pos hηStar_pos hδ
    have hη_not_mem : η ∉ E := fun hmem ↦ by linarith [le_csSup hE_bdd hmem]
    let Sδ : Finset (Fin (m + 1)) :=
      Finset.univ.filter (fun k : Fin (m + 1) ↦ padBias h k / (2 * Real.sqrt d) ≤ η)
    have h0_mem : (0 : Fin (m + 1)) ∈ Sδ := by
      simp only [Sδ, Finset.mem_filter, Finset.mem_univ, true_and, padBias_zero, zero_div]
      exact hη_pos.le
    have hSδ_mem : Sδ ∈ sourceSubsets m := (mem_sourceSubsets_iff m Sδ).mpr h0_mem
    have hviol : 1 < η ^ 2 * ∑ k ∈ Sδ, (n k : ℝ) / τ ^ 2 := by
      by_contra hle; push Not at hle; exact hη_not_mem ⟨hη_pos.le, hle⟩
    have hN_pos : 0 < ∑ k ∈ Sδ, (n k : ℝ) := sum_n_pos_of_mem_sourceSubsets hn hSδ_mem
    have hvar_le : (d : ℝ) * τ ^ 2 / (∑ k ∈ Sδ, (n k : ℝ)) ≤ (d : ℝ) * η ^ 2 := by
      rw [← Finset.sum_div] at hviol
      have hdiv_lt : τ ^ 2 / (∑ k ∈ Sδ, (n k : ℝ)) < η ^ 2 := by
        rw [div_lt_iff₀ hN_pos]; rw [← mul_div_assoc, one_lt_div (sq_pos_of_pos hτ)] at hviol
        linarith
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hdiv_lt.le (Nat.cast_nonneg d)
    have hbias_le : ((insert 0 Sδ).sup' (Finset.insert_nonempty 0 Sδ) (padBias h)) ^ 2 ≤
        4 * (d : ℝ) * η ^ 2 := by
      have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
      have hsup_le : (insert 0 Sδ).sup' (Finset.insert_nonempty 0 Sδ) (padBias h) ≤
          2 * Real.sqrt d * η := Finset.sup'_le _ _ fun k hk ↦ by
        rw [Finset.insert_eq_of_mem h0_mem] at hk
        linarith [(div_le_iff₀ (by positivity : 0 < 2 * Real.sqrt d)).mp
          (Finset.mem_filter.mp hk).2]
      have hsup_nn : 0 ≤ (insert 0 Sδ).sup' (Finset.insert_nonempty 0 Sδ) (padBias h) := by
        have h0 := Finset.le_sup' (padBias h) (Finset.mem_insert_self 0 Sδ)
        rwa [padBias_zero] at h0
      calc ((insert 0 Sδ).sup' (Finset.insert_nonempty 0 Sδ) (padBias h)) ^ 2
          ≤ (2 * Real.sqrt d * η) ^ 2 := pow_le_pow_left₀ hsup_nn hsup_le 2
        _ = 4 * (d : ℝ) * η ^ 2 := by rw [mul_pow, mul_pow, Real.sq_sqrt hd_pos.le]; ring
    calc oracleRate d m h n τ
        ≤ oracleRateTerm d m h n τ Sδ := oracleRate_le d m h n τ hSδ_mem
      _ = (d : ℝ) * τ ^ 2 / (∑ k ∈ Sδ, (n k : ℝ)) +
            ((insert 0 Sδ).sup' (Finset.insert_nonempty 0 Sδ) (padBias h)) ^ 2 :=
          oracleRateTerm_def d m h n τ Sδ
      _ ≤ (d : ℝ) * η ^ 2 + 4 * (d : ℝ) * η ^ 2 := add_le_add hvar_le hbias_le
      _ = 5 * (d : ℝ) * η ^ 2 := by ring
  have hstep2 : oracleRate d m h n τ ≤ 5 * (d : ℝ) * ηStar ^ 2 := by
    have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have htend : Tendsto (fun k : ℕ ↦ 5 * (d : ℝ) * (ηStar + 1 / ((k : ℝ) + 1)) ^ 2)
        atTop (𝓝 (5 * (d : ℝ) * ηStar ^ 2)) := by
      have hadd := (tendsto_const_nhds (x := ηStar)).add hinv
      rw [add_zero] at hadd; exact tendsto_const_nhds.mul (hadd.pow 2)
    exact ge_of_tendsto htend (Eventually.of_forall fun k ↦ hstep2_delta _ (by positivity))
  exact (ENNReal.ofReal_le_ofReal (by linarith)).trans hstep1

/-- **Two-sided oracle minimax rate**: for `1 ≤ d`, `1 ≤ m`,
`∀ k, 0 ≤ h k`, `∀ k, 1 ≤ n k`, `0 < τ`, and `1 / 2 ≤ Cτ`,
`(1 / 80) * oracleRate d m h n τ ≤ oracleMinimaxERisk d m h n τ Cτ ≤ max (4 * Cτ) 1 * oracleRate`.
-/
theorem oracle_minimax_rate_two_sided {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) {h : Fin m → ℝ}
    (hh : ∀ k, 0 ≤ h k) {n : Fin (m + 1) → ℕ} (hn : ∀ k, 1 ≤ n k) {τ Cτ : ℝ}
    (hτ : 0 < τ) (hCτ : 1 / 2 ≤ Cτ) :
    ENNReal.ofReal ((1 / 80 : ℝ) * oracleRate d m h n τ) ≤ oracleMinimaxERisk d m h n τ Cτ ∧
      oracleMinimaxERisk d m h n τ Cτ ≤
        ENNReal.ofReal (max (4 * Cτ) 1 * oracleRate d m h n τ) :=
  ⟨oracle_minimax_rate_lower hd hm hh hn hτ hCτ, oracle_minimax_rate_upper d m h n τ Cτ⟩

private lemma min_add_two_sided {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hac : a ≤ c) :
    (1 / 2 : ℝ) * (a + min b c) ≤ min (a + b) c ∧ min (a + b) c ≤ a + min b c := by
  refine ⟨?_, ?_⟩
  · rcases le_total (a + b) c with h | h
    · rw [min_eq_left h]; linarith [min_le_left b c]
    · rw [min_eq_right h]; linarith [min_le_right b c]
  · rcases le_total b c with hbc | hcb
    · rw [min_eq_left hbc]; exact min_le_left _ _
    · rw [min_eq_right hcb]; exact (min_le_right _ _).trans (by linarith)

/-- **Single-source rate equivalence** (Remark 4 part 1): for
`m = 1`, `0 ≤ h 0`, and `1 ≤ n k`, `oracleRate d 1 h n τ` is within a factor of `1/2` to `1` of
$d\tau^2 / (n_0 + n_1) + (h_0^2 \wedge d\tau^2 / n_0)$. -/
theorem oracleRate_fin_one_two_sided (d : ℕ) {h : Fin 1 → ℝ} (hh : 0 ≤ h 0) {n : Fin 2 → ℕ}
    (hn : ∀ k, 1 ≤ n k) (τ : ℝ) :
    (1 / 2 : ℝ) * ((d : ℝ) * τ ^ 2 / ((n 0 : ℝ) + (n 1 : ℝ)) +
        min (h 0 ^ 2) ((d : ℝ) * τ ^ 2 / (n 0 : ℝ))) ≤ oracleRate d 1 h n τ ∧
      oracleRate d 1 h n τ ≤ (d : ℝ) * τ ^ 2 / ((n 0 : ℝ) + (n 1 : ℝ)) +
        min (h 0 ^ 2) ((d : ℝ) * τ ^ 2 / (n 0 : ℝ)) := by
  rw [oracleRate_fin_one d hh n τ]
  have hn0_pos : (0 : ℝ) < n 0 := by exact_mod_cast hn 0
  have ha_nn : 0 ≤ (d : ℝ) * τ ^ 2 / ((n 0 : ℝ) + (n 1 : ℝ)) := by positivity
  have hac : (d : ℝ) * τ ^ 2 / ((n 0 : ℝ) + (n 1 : ℝ)) ≤ (d : ℝ) * τ ^ 2 / (n 0 : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hn0_pos (by linarith [Nat.cast_nonneg (α := ℝ) (n 1)])
  exact min_add_two_sided ha_nn (sq_nonneg _) hac

/-- **Single-source oracle minimax rate** (Remark 4 part 1): when
`1 ≤ d`, `0 ≤ h 0`, `1 ≤ n k`, `0 < τ`, and `1 / 2 ≤ Cτ`, `oracleMinimaxERisk d 1 h n τ Cτ` is
bounded above and below by universal multiples of
$d\tau^2 / (n_0 + n_1) + (h_0^2 \wedge d\tau^2 / n_0)$. -/
theorem oracleMinimaxERisk_fin_one_two_sided {d : ℕ} (hd : 1 ≤ d) {h : Fin 1 → ℝ} (hh : 0 ≤ h 0)
    {n : Fin 2 → ℕ} (hn : ∀ k, 1 ≤ n k) {τ Cτ : ℝ} (hτ : 0 < τ) (hCτ : 1 / 2 ≤ Cτ) :
    ENNReal.ofReal ((1 / 160 : ℝ) * ((d : ℝ) * τ ^ 2 / ((n 0 : ℝ) + (n 1 : ℝ)) +
        min (h 0 ^ 2) ((d : ℝ) * τ ^ 2 / (n 0 : ℝ)))) ≤
      oracleMinimaxERisk d 1 h n τ Cτ ∧
      oracleMinimaxERisk d 1 h n τ Cτ ≤
        ENNReal.ofReal (max (4 * Cτ) 1 * ((d : ℝ) * τ ^ 2 / ((n 0 : ℝ) + (n 1 : ℝ)) +
          min (h 0 ^ 2) ((d : ℝ) * τ ^ 2 / (n 0 : ℝ)))) := by
  have hh' : ∀ k : Fin 1, 0 ≤ h k := fun k ↦ by rw [Fin.eq_zero k]; exact hh
  obtain ⟨hlow, hup⟩ := oracle_minimax_rate_two_sided hd le_rfl hh' hn hτ hCτ
  obtain ⟨hR_low, hR_up⟩ := oracleRate_fin_one_two_sided d hh hn τ
  refine ⟨(ENNReal.ofReal_le_ofReal (by linarith)).trans hlow,
    hup.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hR_up (by positivity)))⟩

/-- **Uniform-bias rate equivalence** (Remark 4 part 2): under the
uniform-bias configuration $h_k = h \mathbf{1}_{k \in A} + 1 \mathbf{1}_{k \notin A}$ with
$0 \le h$, $1 \le n_k$, and $d \tau^2 / n_0 \le 1$, `oracleRate` is within a factor of `1/2` to
`1` of $d\tau^2 / N_{\{0\} \cup A} + (d\tau^2 / n_0 \wedge h^2)$. -/
theorem oracleRate_uniformBiasBall_two_sided {d m : ℕ} {h : ℝ} (hh : 0 ≤ h)
    (A : Finset (Fin m)) {n : Fin (m + 1) → ℕ} (hn : ∀ k, 1 ≤ n k) {τ : ℝ}
    (hqual : (d : ℝ) * τ ^ 2 / (n 0 : ℝ) ≤ 1) :
    (1 / 2 : ℝ) * ((d : ℝ) * τ ^ 2 / (∑ k ∈ insert 0 (A.image Fin.succ), (n k : ℝ)) +
        min ((d : ℝ) * τ ^ 2 / (n 0 : ℝ)) (h ^ 2)) ≤
      oracleRate d m (fun k ↦ if k ∈ A then h else 1) n τ ∧
      oracleRate d m (fun k ↦ if k ∈ A then h else 1) n τ ≤
        (d : ℝ) * τ ^ 2 / (∑ k ∈ insert 0 (A.image Fin.succ), (n k : ℝ)) +
          min ((d : ℝ) * τ ^ 2 / (n 0 : ℝ)) (h ^ 2) := by
  rw [oracleRate_uniformBiasBall hh A hn hqual, min_comm ((d : ℝ) * τ ^ 2 / (n 0 : ℝ)) (h ^ 2),
    min_comm ((d : ℝ) * τ ^ 2 / (n 0 : ℝ)) _]
  have hn0_pos : (0 : ℝ) < n 0 := by exact_mod_cast hn 0
  have ha_nn : 0 ≤ (d : ℝ) * τ ^ 2 / (∑ k ∈ insert 0 (A.image Fin.succ), (n k : ℝ)) := by
    positivity
  have hN_ge : (n 0 : ℝ) ≤ ∑ k ∈ insert 0 (A.image Fin.succ), (n k : ℝ) :=
    Finset.single_le_sum (fun k _ ↦ Nat.cast_nonneg (n k)) (Finset.mem_insert_self 0 _)
  have hac : (d : ℝ) * τ ^ 2 / (∑ k ∈ insert 0 (A.image Fin.succ), (n k : ℝ)) ≤
      (d : ℝ) * τ ^ 2 / (n 0 : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hn0_pos hN_ge
  exact min_add_two_sided ha_nn (sq_nonneg h) hac

/-- **Uniform-bias oracle minimax rate** (Remark 4 part 2): when
`1 ≤ d`, `1 ≤ m`, `0 ≤ h`, `1 ≤ n k`, `0 < τ`, `1 / 2 ≤ Cτ`, and $d \tau^2 / n_0 \le 1$,
`oracleMinimaxERisk` under the uniform-bias configuration $h_k = h \mathbf{1}_{k \in A} + 1
\mathbf{1}_{k \notin A}$ matches $d\tau^2 / N_{\{0\} \cup A} + (d\tau^2 / n_0 \wedge h^2)$ up to
universal constants depending only on $C_\tau$. -/
theorem oracleMinimaxERisk_uniformBiasBall_two_sided {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    {h : ℝ} (hh : 0 ≤ h) (A : Finset (Fin m)) {n : Fin (m + 1) → ℕ} (hn : ∀ k, 1 ≤ n k)
    {τ Cτ : ℝ} (hτ : 0 < τ) (hCτ : 1 / 2 ≤ Cτ) (hqual : (d : ℝ) * τ ^ 2 / (n 0 : ℝ) ≤ 1) :
    ENNReal.ofReal ((1 / 160 : ℝ) *
        ((d : ℝ) * τ ^ 2 / (∑ k ∈ insert 0 (A.image Fin.succ), (n k : ℝ)) +
          min ((d : ℝ) * τ ^ 2 / (n 0 : ℝ)) (h ^ 2))) ≤
      oracleMinimaxERisk d m (fun k ↦ if k ∈ A then h else 1) n τ Cτ ∧
      oracleMinimaxERisk d m (fun k ↦ if k ∈ A then h else 1) n τ Cτ ≤
        ENNReal.ofReal (max (4 * Cτ) 1 *
          ((d : ℝ) * τ ^ 2 / (∑ k ∈ insert 0 (A.image Fin.succ), (n k : ℝ)) +
            min ((d : ℝ) * τ ^ 2 / (n 0 : ℝ)) (h ^ 2))) := by
  have hh' : ∀ k : Fin m, 0 ≤ if k ∈ A then h else 1 := fun k ↦ by split_ifs <;> linarith
  obtain ⟨hlow, hup⟩ := oracle_minimax_rate_two_sided hd hm hh' hn hτ hCτ
  obtain ⟨hR_low, hR_up⟩ := oracleRate_uniformBiasBall_two_sided hh A hn hqual
  refine ⟨(ENNReal.ofReal_le_ofReal (by linarith)).trans hlow,
    hup.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hR_up (by positivity)))⟩

end OracleMinimaxTheorem

/-! ### 4. Source Discrepancy Counterexamples and Joint Intended-Domain Non-Vacuity -/

section NotesAndNonVacuity

private lemma iIndepFun_dirac_coord {d m : ℕ} :
    iIndepFun (fun k (ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) ↦ ω k) (Measure.dirac 0) :=
  TauCeti.Probability.iIndepFun_of_ae_eq_const_outside_subsingleton (s := ∅)
    Set.subsingleton_empty fun k _ ↦ ⟨0, by
      have hae : ∀ᵐ ω ∂(Measure.dirac (0 : Fin (m + 1) → EuclideanSpace ℝ (Fin d))), ω = 0 :=
        (ae_dirac_iff measurableSet_eq).mpr rfl
      exact hae.mono fun ω hω ↦ congrFun hω k⟩

/-- **Note 1 (Definition 1, uncentered target ambiguity)**: without the centering
condition $\mathbb{E}_P[\omega_k] = \theta_k^\star$, the point mass `Measure.dirac 0` at
`d = 1, m = 1, Cτ = 2, τ = 1, n = (1, 1), h = 0` satisfies independence and the directional
sub-Gaussian tail inequality Eq. (2.1) simultaneously for two distinct parameter
tuples $\theta^{(1)}_k = 0$ and $\theta^{(2)}_k = \tfrac{1}{2} e_0$ in `biasBall 1 1 0`. -/
theorem uncentered_setup_nonunique_targetMean :
    let P : Measure (Fin 2 → EuclideanSpace ℝ (Fin 1)) := Measure.dirac 0
    let θ₁ : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let θ₂ : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 (1 / 2 : ℝ)
    IsProbabilityMeasure P ∧
      iIndepFun (fun k (ω : Fin 2 → EuclideanSpace ℝ (Fin 1)) ↦ ω k) P ∧
      θ₁ ∈ biasBall 1 1 0 ∧ θ₂ ∈ biasBall 1 1 0 ∧ θ₁ 0 ≠ θ₂ 0 ∧
      (∀ (k : Fin 2) (a : EuclideanSpace ℝ (Fin 1)), ‖a‖ = 1 → ∀ t > 0,
        P.real {ω | t < ⟪a, ω k - θ₁ k⟫_ℝ} ≤ 2 * Real.exp (-(1 : ℝ) * t ^ 2 / (2 * 1 ^ 2))) ∧
      (∀ (k : Fin 2) (a : EuclideanSpace ℝ (Fin 1)), ‖a‖ = 1 → ∀ t > 0,
        P.real {ω | t < ⟪a, ω k - θ₂ k⟫_ℝ} ≤ 2 * Real.exp (-(1 : ℝ) * t ^ 2 / (2 * 1 ^ 2))) := by
  intro P θ₁ θ₂
  have hne : θ₁ 0 ≠ θ₂ 0 := fun heq ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq; simp [θ₁, θ₂] at h0
  have htail₁ : ∀ (k : Fin 2) (a : EuclideanSpace ℝ (Fin 1)), ‖a‖ = 1 → ∀ t > 0,
      P.real {ω | t < ⟪a, ω k - θ₁ k⟫_ℝ} ≤ 2 * Real.exp (-(1 : ℝ) * t ^ 2 / (2 * 1 ^ 2)) := by
    intro k a _ t ht
    have hnot : (0 : Fin 2 → EuclideanSpace ℝ (Fin 1)) ∉ {ω | t < ⟪a, ω k - θ₁ k⟫_ℝ} := by
      simp only [Set.mem_ofPred_eq, Pi.zero_apply, θ₁, sub_self, inner_zero_right, not_lt]
      exact ht.le
    rw [Measure.real, Measure.dirac_apply' _ (measurableSet_lt measurable_const (by fun_prop)),
      Set.indicator_of_notMem hnot, ENNReal.toReal_zero]
    positivity
  have htail₂ : ∀ (k : Fin 2) (a : EuclideanSpace ℝ (Fin 1)), ‖a‖ = 1 → ∀ t > 0,
      P.real {ω | t < ⟪a, ω k - θ₂ k⟫_ℝ} ≤ 2 * Real.exp (-(1 : ℝ) * t ^ 2 / (2 * 1 ^ 2)) := by
    intro k a ha t ht
    by_cases ht_half : t < 1 / 2
    · have hmeas_le : P.real {ω | t < ⟪a, ω k - θ₂ k⟫_ℝ} ≤ 1 :=
        (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      have harg : -(1 : ℝ) / 8 ≤ -(1 : ℝ) * t ^ 2 / (2 * 1 ^ 2) := by
        have hsq : t ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith
        linarith
      have hexp : 7 / 8 ≤ Real.exp (-(1 : ℝ) * t ^ 2 / (2 * 1 ^ 2)) := by
        linarith [Real.add_one_le_exp (-(1 : ℝ) * t ^ 2 / (2 * 1 ^ 2))]
      linarith
    · push Not at ht_half
      have hnot : (0 : Fin 2 → EuclideanSpace ℝ (Fin 1)) ∉ {ω | t < ⟪a, ω k - θ₂ k⟫_ℝ} := by
        simp only [Set.mem_ofPred_eq, Pi.zero_apply, zero_sub, inner_neg_right, not_lt, θ₂]
        have hle : |⟪a, EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ)⟫_ℝ| ≤ 1 / 2 :=
          (abs_real_inner_le_norm _ _).trans_eq (by rw [ha, one_mul, PiLp.norm_single]; norm_num)
        linarith [(abs_le.mp hle).1]
      rw [Measure.real, Measure.dirac_apply' _ (measurableSet_lt measurable_const (by fun_prop)),
        Set.indicator_of_notMem hnot, ENNReal.toReal_zero]
      positivity
  exact ⟨inferInstance, iIndepFun_dirac_coord, const_mem_biasBall (fun _ ↦ le_rfl) 0,
    const_mem_biasBall (fun _ ↦ le_rfl) (EuclideanSpace.single 0 (1 / 2 : ℝ)), hne,
    htail₁, htail₂⟩

/-- Empirical strict-majority / modal-vote estimator returning an entry $\omega_k$ appearing more
than $(m + 1) / 2$ times among $(\omega_0, \dots, \omega_m)$, defaulting to $\omega_0$ when no
strict majority exists. -/
@[expose] noncomputable def modalVoteEstimator {d m : ℕ}
    (ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : ∃ k : Fin (m + 1),
      m + 1 < 2 * (Finset.univ.filter fun j : Fin (m + 1) ↦ ω j = ω k).card
    then ω h.choose else ω 0

/-- Definitional unfolding of `modalVoteEstimator`. -/
lemma modalVoteEstimator_def {d m : ℕ} (ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    modalVoteEstimator ω = by
      classical
      exact if h : ∃ k : Fin (m + 1),
          m + 1 < 2 * (Finset.univ.filter fun j : Fin (m + 1) ↦ ω j = ω k).card
        then ω h.choose else ω 0 := rfl

private lemma strict_majority_unique {d m : ℕ}
    {ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d)} {v₁ v₂ : EuclideanSpace ℝ (Fin d)}
    (h₁ : m + 1 < 2 * (by classical exact (Finset.univ.filter fun j ↦ ω j = v₁).card))
    (h₂ : m + 1 < 2 * (by classical exact (Finset.univ.filter fun j ↦ ω j = v₂).card)) :
    v₁ = v₂ := by
  classical
  by_contra hne
  let S₁ : Finset (Fin (m + 1)) := Finset.univ.filter fun j ↦ ω j = v₁
  let S₂ : Finset (Fin (m + 1)) := Finset.univ.filter fun j ↦ ω j = v₂
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦
    hne (((Finset.mem_filter.mp hj₁).2).symm.trans (Finset.mem_filter.mp hj₂).2)
  have hcard : S₁.card + S₂.card ≤ m + 1 := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin (m + 1))
  have h₁' : m + 1 < 2 * S₁.card := h₁
  have h₂' : m + 1 < 2 * S₂.card := h₂
  omega

/-- Measurability of `modalVoteEstimator`. -/
@[fun_prop]
theorem measurable_modalVoteEstimator {d m : ℕ} :
    Measurable (modalVoteEstimator (d := d) (m := m)) := by
  classical
  let eqSet : Fin (m + 1) → Fin (m + 1) →
      Set (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) := fun j k ↦ {ω | ω j = ω k}
  have heq_meas : ∀ j k, MeasurableSet (eqSet j k) := fun j k ↦ by
    have hpre : eqSet j k = (fun ω ↦ ω j - ω k) ⁻¹' {0} := by ext ω; simp [eqSet, sub_eq_zero]
    rw [hpre]
    exact (measurableSet_singleton 0).preimage ((measurable_pi_apply j).sub (measurable_pi_apply k))
  let cnt : Fin (m + 1) → (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) → ℕ := fun k ω ↦
    (Finset.univ.filter fun j : Fin (m + 1) ↦ ω j = ω k).card
  have hcnt_meas : ∀ k, Measurable (cnt k) := fun k ↦ by
    have hsum : cnt k = fun ω ↦ ∑ j : Fin (m + 1), if ω ∈ eqSet j k then (1 : ℕ) else 0 := by
      ext ω; simp only [cnt, eqSet, Set.mem_ofPred_eq, Finset.card_filter]
    rw [hsum]
    exact Finset.measurable_sum Finset.univ fun j _ ↦
      Measurable.ite (heq_meas j k) measurable_const measurable_const
  let majSet : Fin (m + 1) → Set (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) := fun k ↦
    {ω | m + 1 < 2 * cnt k ω}
  have hmaj_meas : ∀ k, MeasurableSet (majSet k) := fun k ↦
    (measurableSet_Ioi (a := m + 1)).preimage (measurable_const.mul (hcnt_meas k))
  intro s hs
  have hpre : modalVoteEstimator (d := d) (m := m) ⁻¹' s =
      (⋃ k : Fin (m + 1), majSet k ∩ (fun ω ↦ ω k) ⁻¹' s) ∪
        ((⋂ k : Fin (m + 1), (majSet k)ᶜ) ∩ (fun ω ↦ ω 0) ⁻¹' s) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_compl_iff, modalVoteEstimator, majSet, cnt, Set.mem_ofPred_eq]
    by_cases h : ∃ k : Fin (m + 1),
        m + 1 < 2 * (Finset.univ.filter fun j : Fin (m + 1) ↦ ω j = ω k).card
    · rw [dite_eq_left h]
      refine ⟨fun hmem ↦ Or.inl ⟨h.choose, h.choose_spec, hmem⟩, ?_⟩
      rintro (⟨k, hk, hmem⟩ | ⟨hall, _⟩)
      · rwa [strict_majority_unique h.choose_spec hk]
      · exact absurd h.choose_spec (hall h.choose)
    · rw [dite_eq_right h]
      refine ⟨fun hmem ↦ Or.inr ⟨fun k hk ↦ h ⟨k, hk⟩, hmem⟩, ?_⟩
      rintro (⟨k, hk, _⟩ | ⟨_, hmem⟩)
      · exact absurd ⟨k, hk⟩ h
      · exact hmem
  rw [hpre]
  exact (MeasurableSet.iUnion fun k ↦ (hmaj_meas k).inter ((measurable_pi_apply k) hs)).union
    ((MeasurableSet.iInter fun k ↦ (hmaj_meas k).compl).inter ((measurable_pi_apply 0) hs))

private lemma modalVoteEstimator_eq_of_strict_majority {d m : ℕ}
    {ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d)} {v : EuclideanSpace ℝ (Fin d)}
    (hmaj : m + 1 < 2 * (by classical exact (Finset.univ.filter fun j ↦ ω j = v).card)) :
    modalVoteEstimator ω = v := by
  classical
  have hne : (Finset.univ.filter fun j : Fin (m + 1) ↦ ω j = v).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hempty
    rw [hempty, Finset.card_empty, mul_zero] at hmaj; omega
  obtain ⟨k₀, hk₀⟩ := hne
  have hex : ∃ k : Fin (m + 1),
      m + 1 < 2 * (Finset.univ.filter fun j : Fin (m + 1) ↦ ω j = ω k).card :=
    ⟨k₀, by simpa [(Finset.mem_filter.mp hk₀).2] using hmaj⟩
  rw [modalVoteEstimator_def, dite_eq_left hex]
  exact strict_majority_unique hex.choose_spec hmaj

private lemma modalVoteEstimator_sub_norm_sq_le {d m : ℕ}
    (ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (θ₀ : EuclideanSpace ℝ (Fin d)) :
    ‖modalVoteEstimator ω - θ₀‖ ^ 2 ≤ ∑ k : Fin (m + 1), ‖ω k - θ₀‖ ^ 2 := by
  classical
  by_cases h : ∃ k : Fin (m + 1),
      m + 1 < 2 * (Finset.univ.filter fun j : Fin (m + 1) ↦ ω j = ω k).card
  · rw [modalVoteEstimator_def, dite_eq_left h]
    exact Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖ω k - θ₀‖) (Finset.mem_univ h.choose)
  · rw [modalVoteEstimator_def, dite_eq_right h]
    exact Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖ω k - θ₀‖) (Finset.mem_univ 0)

private lemma small_Cτ_coord_props {m : ℕ}
    {P : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin 1))}
    (hP : P ∈ transferClass 1 m 0 (fun _ ↦ 1) 1 (1 / 8)) (k : Fin (m + 1)) :
    Integrable (fun ω ↦ ‖ω k - targetMean P‖ ^ 2) P ∧
      Integrable (fun ω ↦ ‖ω k - targetMean P‖ ^ 4) P ∧
      ∫ ω, ‖ω k - targetMean P‖ ^ 4 ∂P ≤ 4 := by
  have hmean : targetMean P = ∫ ω, ω k ∂P :=
    targetMean_eq_of_mem_transferClass hP (by cases k using Fin.cases <;> simp)
  have h4 := integral_norm_sub_pow_four_le_of_mem_transferClass hP k
  rw [← hmean] at h4
  refine ⟨by simpa [← hmean] using integrable_norm_sub_sq_of_mem_transferClass hP k,
    by simpa [← hmean] using integrable_norm_sub_pow_four_of_mem_transferClass hP k, ?_⟩
  norm_num at h4; linarith

private lemma small_Cτ_coord_ne_measureReal_le {m : ℕ}
    {P : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin 1))}
    (hP : P ∈ transferClass 1 m 0 (fun _ ↦ 1) 1 (1 / 8)) (k : Fin (m + 1)) :
    P.real {ω | ω k ≠ targetMean P} ≤ 1 / 4 := by
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_mem_transferClass hP
  rcases hP with ⟨_, _, _, _, _, θ, hθ_ball, hθ_mean, htail⟩
  have hθ_eq : θ k = targetMean P := by
    rw [targetMean_def, hθ_mean 0]
    cases k using Fin.cases with
    | zero => rfl
    | succ j => exact sub_eq_zero.mp (norm_le_zero_iff.mp (hθ_ball j))
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hne₀ : ‖-e₀‖ = 1 := by simpa only [norm_neg] using he₀
  have hnorm_eq : ∀ ω : Fin (m + 1) → EuclideanSpace ℝ (Fin 1),
      ‖ω k - targetMean P‖ = |⟪e₀, ω k - θ k⟫_ℝ| := fun ω ↦ by
    rw [hθ_eq]
    have hsq : ‖ω k - targetMean P‖ ^ 2 = |⟪e₀, ω k - targetMean P⟫_ℝ| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [e₀, EuclideanSpace.inner_single_left]
    exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq
  let E : ℕ → Set (Fin (m + 1) → EuclideanSpace ℝ (Fin 1)) := fun r ↦
    {ω | 1 / ((r : ℝ) + 1) < |⟪e₀, ω k - θ k⟫_ℝ|}
  have hE_mono : Monotone E := fun r s hrs ω hω ↦
    lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hrs 1)) (Set.mem_ofPred_eq.mp hω)
  have hE_union : {ω | ω k ≠ targetMean P} = ⋃ r : ℕ, E r := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, E, ← hnorm_eq ω, ne_eq]
    constructor
    · intro hne
      obtain ⟨r, hr⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
      exact ⟨r, by simpa using hr⟩
    · rintro ⟨r, hr⟩
      exact sub_ne_zero.mp (norm_pos_iff.mp (lt_trans (by positivity) hr))
  have hE_bound : ∀ r : ℕ, P (E r) ≤ ENNReal.ofReal (1 / 4) := fun r ↦ by
    have ht : (0 : ℝ) < 1 / ((r : ℝ) + 1) := by positivity
    have hsub : E r = {ω | 1 / ((r : ℝ) + 1) < ⟪e₀, ω k - θ k⟫_ℝ} ∪
        {ω | 1 / ((r : ℝ) + 1) < ⟪-e₀, ω k - θ k⟫_ℝ} := by
      ext ω; simp only [E, Set.mem_ofPred_eq, Set.mem_union, lt_abs, inner_neg_left]
    have harg_le : -(1 : ℝ) * (1 / ((r : ℝ) + 1)) ^ 2 / (2 * 1 ^ 2) ≤ 0 := by
      rw [neg_mul, neg_div]
      exact neg_nonpos.mpr (by positivity)
    have hexp_le : Real.exp (-(1 : ℝ) * (1 / ((r : ℝ) + 1)) ^ 2 / (2 * 1 ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr harg_le
    have hreal : P.real (E r) ≤ 1 / 4 := by
      rw [hsub]
      calc P.real ({ω | 1 / ((r : ℝ) + 1) < ⟪e₀, ω k - θ k⟫_ℝ} ∪
              {ω | 1 / ((r : ℝ) + 1) < ⟪-e₀, ω k - θ k⟫_ℝ})
          ≤ P.real {ω | 1 / ((r : ℝ) + 1) < ⟪e₀, ω k - θ k⟫_ℝ} +
              P.real {ω | 1 / ((r : ℝ) + 1) < ⟪-e₀, ω k - θ k⟫_ℝ} := measureReal_union_le _ _
        _ ≤ (1 / 8 : ℝ) * Real.exp (-(1 : ℝ) * (1 / ((r : ℝ) + 1)) ^ 2 / (2 * 1 ^ 2)) +
              (1 / 8 : ℝ) * Real.exp (-(1 : ℝ) * (1 / ((r : ℝ) + 1)) ^ 2 / (2 * 1 ^ 2)) :=
            add_le_add (by simpa using htail k e₀ he₀ _ ht) (by simpa using htail k (-e₀) hne₀ _ ht)
        _ ≤ (1 / 8 : ℝ) * 1 + (1 / 8 : ℝ) * 1 := by gcongr
        _ = 1 / 4 := by norm_num
    rw [← ofReal_measureReal (measure_ne_top P (E r))]; exact ENNReal.ofReal_le_ofReal hreal
  have hmeas_ne : P {ω | ω k ≠ targetMean P} ≤ ENNReal.ofReal (1 / 4) := by
    rw [hE_union, hE_mono.measure_iUnion]; exact iSup_le hE_bound
  have hreal_ne := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_ne
  rwa [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4)] at hreal_ne

private lemma small_Cτ_modalVote_prob_fail_le {m : ℕ}
    {P : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin 1))}
    (hP : P ∈ transferClass 1 m 0 (fun _ ↦ 1) 1 (1 / 8)) :
    P.real {ω | modalVoteEstimator ω ≠ targetMean P} ≤ Real.exp (-((m : ℝ) + 1) / 8) := by
  classical
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_mem_transferClass hP
  let θ₀ : EuclideanSpace ℝ (Fin 1) := targetMean P
  let X : Fin (m + 1) → (Fin (m + 1) → EuclideanSpace ℝ (Fin 1)) → ℝ :=
    fun k ω ↦ if ω k = θ₀ then 0 else 1
  have hX_meas : ∀ k, Measurable (X k) := fun k ↦
    Measurable.ite ((measurableSet_singleton θ₀).preimage (measurable_pi_apply k))
      measurable_const measurable_const
  have hX_subG : ∀ k, HasSubgaussianMGF (fun ω ↦ X k ω - P[X k]) (1 / 4 : ℝ≥0) P := fun k ↦ by
    have hb : ∀ᵐ ω ∂P, X k ω ∈ Set.Icc (0 : ℝ) 1 := ae_of_all _ fun ω ↦ by
      dsimp only [X]; split_ifs <;> constructor <;> norm_num
    have hsg := hasSubgaussianMGF_of_mem_Icc (hX_meas k).aemeasurable hb
    have hc : (‖(1 : ℝ) - 0‖₊ / 2) ^ 2 = (1 / 4 : ℝ≥0) := by ext; norm_num
    rwa [hc] at hsg
  have hX_indep : iIndepFun (fun k ω ↦ X k ω - P[X k]) P := by
    let g : Fin (m + 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun k v ↦ (if v = θ₀ then (0 : ℝ) else 1) - P[X k]
    have hg : ∀ k, Measurable (g k) := fun k ↦
      (Measurable.ite (measurableSet_singleton θ₀) measurable_const measurable_const).sub
        measurable_const
    exact (iIndepFun_of_mem_transferClass hP).comp g hg
  have hX_mean : ∀ k, P[X k] ≤ 1 / 4 := fun k ↦ by
    have hset_eq : X k = ({ω | ω k ≠ θ₀} : Set _).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; simp only [X, Set.indicator_apply, Set.mem_ofPred_eq, ne_eq]; split_ifs <;> simp_all
    have hset_meas : MeasurableSet {ω : Fin (m + 1) → EuclideanSpace ℝ (Fin 1) | ω k ≠ θ₀} :=
      (measurableSet_singleton θ₀).compl.preimage (measurable_pi_apply k)
    rw [hset_eq, integral_indicator_const 1 hset_meas, smul_eq_mul, mul_one]
    exact small_Cτ_coord_ne_measureReal_le hP k
  have hsub : {ω | modalVoteEstimator ω ≠ θ₀} ⊆
      {ω | ((m : ℝ) + 1) / 4 ≤ ∑ k : Fin (m + 1), (X k ω - P[X k])} := by
    intro ω hω
    have hnot_maj : ¬ m + 1 < 2 * (Finset.univ.filter fun j : Fin (m + 1) ↦ ω j = θ₀).card :=
      fun hmaj ↦ hω (modalVoteEstimator_eq_of_strict_majority hmaj)
    have hcard_eq : (Finset.univ.filter fun j : Fin (m + 1) ↦ ω j = θ₀).card +
        (Finset.univ.filter fun j : Fin (m + 1) ↦ ω j ≠ θ₀).card = m + 1 := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (p := fun j : Fin (m + 1) ↦ ω j = θ₀)
    have hbad_ge : m + 1 ≤ 2 * (Finset.univ.filter fun j : Fin (m + 1) ↦ ω j ≠ θ₀).card := by
      omega
    have hsum_X : ∑ k : Fin (m + 1), X k ω =
        ((Finset.univ.filter fun j : Fin (m + 1) ↦ ω j ≠ θ₀).card : ℝ) := by
      rw [Finset.card_filter]; push_cast
      exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [X]; split_ifs <;> simp_all
    have hsum_X_ge : ((m : ℝ) + 1) / 2 ≤ ∑ k : Fin (m + 1), X k ω := by
      rw [hsum_X]; have hreal : ((m : ℝ) + 1) ≤
          2 * ((Finset.univ.filter fun j : Fin (m + 1) ↦ ω j ≠ θ₀).card : ℝ) := by
        exact_mod_cast hbad_ge
      linarith
    have hsum_mean : ∑ k : Fin (m + 1), P[X k] ≤ ((m : ℝ) + 1) / 4 :=
      (Finset.sum_le_sum fun k _ ↦ hX_mean k).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul]; ring)
    simp only [Set.mem_ofPred_eq, Finset.sum_sub_distrib]; linarith
  have hhoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hX_indep (s := Finset.univ)
    (fun k _ ↦ hX_subG k) (by positivity : (0 : ℝ) ≤ ((m : ℝ) + 1) / 4)
  have hexp_eq : -(((m : ℝ) + 1) / 4) ^ 2 /
      (2 * ((∑ _k : Fin (m + 1), (1 / 4 : ℝ≥0) : ℝ≥0) : ℝ)) = -((m : ℝ) + 1) / 8 := by
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    rw [NNReal.coe_sum]
    simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    field_simp [hm1]; ring
  rw [hexp_eq] at hhoeff
  exact (measureReal_mono hsub).trans hhoeff

private lemma modalVoteEstimator_transferSqRisk_le_small_Cτ {m : ℕ}
    {P : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin 1))}
    (hP : P ∈ transferClass 1 m 0 (fun _ ↦ 1) 1 (1 / 8)) :
    transferSqRisk modalVoteEstimator (targetMean P) P ≤
      ENNReal.ofReal (2 * ((m : ℝ) + 1) * Real.exp (-((m : ℝ) + 1) / 16)) := by
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_mem_transferClass hP
  let θ₀ : EuclideanSpace ℝ (Fin 1) := targetMean P
  let Efail : Set (Fin (m + 1) → EuclideanSpace ℝ (Fin 1)) := {ω | modalVoteEstimator ω ≠ θ₀}
  have hEfail_meas : MeasurableSet Efail :=
    (measurableSet_singleton θ₀).compl.preimage measurable_modalVoteEstimator
  have hP_fail := small_Cτ_modalVote_prob_fail_le hP
  have hint_sq : Integrable (fun ω ↦ ‖modalVoteEstimator ω - θ₀‖ ^ 2) P := by
    have hint_sum := integrable_finsetSum Finset.univ fun k _ ↦ (small_Cτ_coord_props hP k).1
    exact hint_sum.mono' ((continuous_norm.pow 2).comp_aestronglyMeasurable
      ((measurable_modalVoteEstimator.sub measurable_const).aestronglyMeasurable))
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact modalVoteEstimator_sub_norm_sq_le ω θ₀)
  let ind : (Fin (m + 1) → EuclideanSpace ℝ (Fin 1)) → ℝ := Efail.indicator fun _ ↦ 1
  have hind_memLp : MemLp ind (ENNReal.ofReal 2) P := by
    rw [show (ENNReal.ofReal 2 : ℝ≥0∞) = 2 by norm_num]
    refine (memLp_two_iff_integrable_sq
      (measurable_const.indicator hEfail_meas).aestronglyMeasurable).mpr ?_
    have hsq : (fun ω ↦ ind ω ^ 2) = ind := by
      ext ω; dsimp [ind]; by_cases hω : ω ∈ Efail <;> simp [hω]
    rw [hsq]; exact (integrable_const (1 : ℝ)).indicator hEfail_meas
  have hcs_term : ∀ k : Fin (m + 1),
      ∫ ω, ind ω * ‖ω k - θ₀‖ ^ 2 ∂P ≤ 2 * Real.exp (-((m : ℝ) + 1) / 16) := fun k ↦ by
    obtain ⟨_, hk_pow4_int, hk_pow4_le⟩ := small_Cτ_coord_props hP k
    have hk_sq_memLp : MemLp (fun ω ↦ ‖ω k - θ₀‖ ^ 2) (ENNReal.ofReal 2) P := by
      rw [show (ENNReal.ofReal 2 : ℝ≥0∞) = 2 by norm_num]
      refine (memLp_two_iff_integrable_sq ((continuous_norm.pow 2).comp_aestronglyMeasurable
        ((measurable_pi_apply k).sub measurable_const).aestronglyMeasurable)).mpr ?_
      convert hk_pow4_int using 2 with ω; simp; ring
    have hhol := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := P) Real.HolderConjugate.two_two
      (ae_of_all _ fun ω ↦ by by_cases hω : ω ∈ Efail <;> simp [ind, hω])
      (ae_of_all _ fun ω ↦ sq_nonneg _) hind_memLp hk_sq_memLp
    have hind_int : ∫ ω, ind ω ^ (2 : ℝ) ∂P = P.real Efail := by
      have hpow : (fun ω ↦ ind ω ^ (2 : ℝ)) = ind := by
        ext ω; dsimp [ind]; by_cases hω : ω ∈ Efail <;> simp [hω]
      rw [hpow, integral_indicator_const 1 hEfail_meas, smul_eq_mul, mul_one]
    have hpow4_int : ∫ ω, (‖ω k - θ₀‖ ^ 2) ^ (2 : ℝ) ∂P = ∫ ω, ‖ω k - θ₀‖ ^ 4 ∂P :=
      integral_congr_ae (ae_of_all _ fun ω ↦ (Real.rpow_two (‖ω k - θ₀‖ ^ 2)).trans (by ring))
    rw [hind_int, hpow4_int, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hhol
    have hsqrt1 : √(P.real Efail) ≤ Real.exp (-((m : ℝ) + 1) / 16) :=
      (Real.sqrt_le_sqrt hP_fail).trans_eq (by rw [← Real.exp_half]; congr 1; ring)
    have hsqrt2 : √(∫ ω, ‖ω k - θ₀‖ ^ 4 ∂P) ≤ 2 :=
      (Real.sqrt_le_sqrt hk_pow4_le).trans_eq (by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two])
    exact hhol.trans ((mul_le_mul hsqrt1 hsqrt2 (Real.sqrt_nonneg _) (Real.exp_nonneg _)).trans_eq
      (by ring))
  have hprod_int : ∀ k : Fin (m + 1), Integrable (fun ω ↦ ind ω * ‖ω k - θ₀‖ ^ 2) P := fun k ↦
    (small_Cτ_coord_props hP k).1.mono' ((measurable_const.indicator hEfail_meas).mul
      ((continuous_norm.pow 2).measurable.comp
        ((measurable_pi_apply k).sub measurable_const))).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        have hind_le : |ind ω| ≤ 1 := by dsimp [ind]; by_cases hω : ω ∈ Efail <;> simp [hω]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖ω k - θ₀‖)]
        exact mul_le_of_le_one_left (sq_nonneg _) hind_le)
  have hpt_le : ∀ ω, ‖modalVoteEstimator ω - θ₀‖ ^ 2 ≤
      ∑ k : Fin (m + 1), ind ω * ‖ω k - θ₀‖ ^ 2 := fun ω ↦ by
    by_cases hω : ω ∈ Efail
    · have hind1 : ind ω = 1 := Set.indicator_of_mem hω _
      simp_rw [hind1, one_mul]; exact modalVoteEstimator_sub_norm_sq_le ω θ₀
    · have heq : modalVoteEstimator ω = θ₀ := by simpa [Efail] using hω
      simp only [heq, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact Finset.sum_nonneg fun k _ ↦
        mul_nonneg (by by_cases hmem : ω ∈ Efail <;> simp [ind, hmem]) (sq_nonneg _)
  have hreal_le : transferRiskReal modalVoteEstimator θ₀ P ≤
      2 * ((m : ℝ) + 1) * Real.exp (-((m : ℝ) + 1) / 16) := by
    rw [transferRiskReal_def]
    calc ∫ ω, ‖modalVoteEstimator ω - θ₀‖ ^ 2 ∂P
        ≤ ∫ ω, ∑ k : Fin (m + 1), ind ω * ‖ω k - θ₀‖ ^ 2 ∂P :=
          integral_mono hint_sq (integrable_finsetSum Finset.univ fun k _ ↦ hprod_int k) hpt_le
      _ = ∑ k : Fin (m + 1), ∫ ω, ind ω * ‖ω k - θ₀‖ ^ 2 ∂P :=
          integral_finsetSum Finset.univ fun k _ ↦ hprod_int k
      _ ≤ ∑ _k : Fin (m + 1), 2 * Real.exp (-((m : ℝ) + 1) / 16) :=
          Finset.sum_le_sum fun k _ ↦ hcs_term k
      _ = 2 * ((m : ℝ) + 1) * Real.exp (-((m : ℝ) + 1) / 16) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  rw [transferSqRisk_eq_ofReal_transferRiskReal hint_sq]
  exact ENNReal.ofReal_le_ofReal hreal_le

/-- **Note 2 (Theorem 2, `Cτ < 1 / 2` phase collapse)**: at `Cτ = 1 / 8`,
`d = 1`, `h = 0`, `n = 1`, `τ = 1`, every distribution in `transferClass 1 m 0 (fun _ ↦ 1) 1 (1/8)`
concentrates at least mass `3 / 4` at `θ₀⋆(P)` in every domain `k`. Consequently, for every `c > 0`,
there exists `m ≥ 1` where `transferClass 1 m 0 (fun _ ↦ 1) 1 (1 / 8)` is nonempty (witnessed by
`Measure.dirac 0`) and the worst-case risk of `modalVoteEstimator` is strictly smaller than
`c * oracleRate 1 m 0 (fun _ ↦ 1) 1`. -/
theorem small_Cτ_modalVote_beats_oracleRate :
    ∀ c : ℝ, 0 < c → ∃ m : ℕ, 1 ≤ m ∧
      (Measure.dirac (0 : Fin (m + 1) → EuclideanSpace ℝ (Fin 1))) ∈
        transferClass 1 m 0 (fun _ ↦ 1) 1 (1 / 8) ∧
      (⨆ P : transferClass 1 m 0 (fun _ ↦ 1) 1 (1 / 8),
        transferSqRisk modalVoteEstimator (targetMean P.1) P.1) <
          ENNReal.ofReal (c * oracleRate 1 m 0 (fun _ ↦ 1) 1) := by
  intro c hc
  have hrate : ∀ m : ℕ, oracleRate 1 m 0 (fun _ ↦ 1) 1 = 1 / ((m : ℝ) + 1) := fun m ↦ by
    refine le_antisymm ?_ ?_
    · refine (oracleRate_le 1 m 0 (fun _ ↦ 1) 1 (univ_mem_sourceSubsets m)).trans_eq ?_
      rw [oracleRateTerm_zero_bias]; simp [Finset.sum_const, nsmul_eq_mul]
    · have hge := oracleRate_ge_allPooled 1 m 0 (fun _ : Fin (m + 1) ↦ le_rfl) 1
      simpa [Finset.sum_const, nsmul_eq_mul] using hge
  have harg : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) / 16) atTop atTop :=
    ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const (by norm_num))
  have htend : Tendsto (fun m : ℕ ↦
      2 * (16 : ℝ) ^ 2 * ((((m : ℝ) + 1) / 16) ^ 2 * Real.exp (-(((m : ℝ) + 1) / 16))))
      atTop (𝓝 0) := by
    have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp harg
    simpa using h0.const_mul (2 * (16 : ℝ) ^ 2)
  have hev : ∀ᶠ m : ℕ in atTop,
      2 * ((m : ℝ) + 1) ^ 2 * Real.exp (-((m : ℝ) + 1) / 16) < c := by
    refine (htend.eventually (gt_mem_nhds hc)).mono fun m hm ↦ ?_
    have heq : 2 * ((m : ℝ) + 1) ^ 2 * Real.exp (-((m : ℝ) + 1) / 16) =
        2 * (16 : ℝ) ^ 2 * ((((m : ℝ) + 1) / 16) ^ 2 * Real.exp (-(((m : ℝ) + 1) / 16))) := by
      ring_nf
    rwa [heq]
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev.and (eventually_ge_atTop 1))
  let m : ℕ := max N 1
  have hdirac : (Measure.dirac (0 : Fin (m + 1) → EuclideanSpace ℝ (Fin 1))) ∈
      transferClass 1 m 0 (fun _ ↦ 1) 1 (1 / 8) := by
    refine ⟨inferInstance, zero_lt_one, by norm_num, fun _ ↦ le_rfl, iIndepFun_dirac_coord,
      0, const_mem_biasBall (fun _ ↦ le_rfl) 0, fun k ↦ by simp, fun k a _ t ht ↦ ?_⟩
    have hnot : (0 : Fin (m + 1) → EuclideanSpace ℝ (Fin 1)) ∉
        {ω | t < ⟪a, ω k - (0 : Fin (m + 1) → EuclideanSpace ℝ (Fin 1)) k⟫_ℝ} := by
      simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_self, inner_zero_right, not_lt]
      exact ht.le
    rw [Measure.real, Measure.dirac_apply' _ (measurableSet_lt measurable_const (by fun_prop)),
      Set.indicator_of_notMem hnot, ENNReal.toReal_zero]
    positivity
  refine ⟨m, le_max_right N 1, hdirac, ?_⟩
  have hsup_le : (⨆ P : transferClass 1 m 0 (fun _ ↦ 1) 1 (1 / 8),
      transferSqRisk modalVoteEstimator (targetMean P.1) P.1) ≤
      ENNReal.ofReal (2 * ((m : ℝ) + 1) * Real.exp (-((m : ℝ) + 1) / 16)) :=
    iSup_le fun P ↦ modalVoteEstimator_transferSqRisk_le_small_Cτ P.2
  have hlt_real : 2 * ((m : ℝ) + 1) * Real.exp (-((m : ℝ) + 1) / 16) <
      c * oracleRate 1 m 0 (fun _ ↦ 1) 1 := by
    rw [hrate m, one_div, lt_mul_inv_iff₀ (by positivity)]
    have hlhs : 2 * ((m : ℝ) + 1) * Real.exp (-((m : ℝ) + 1) / 16) * ((m : ℝ) + 1) =
        2 * ((m : ℝ) + 1) ^ 2 * Real.exp (-((m : ℝ) + 1) / 16) := by ring
    rw [hlhs]
    exact (hN m (le_max_left N 1)).1
  have hpos_rhs : 0 < c * oracleRate 1 m 0 (fun _ ↦ 1) 1 := by rw [hrate m]; positivity
  exact hsup_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hpos_rhs).mpr hlt_real)

/-- **Joint intended-domain non-vacuity witness** at `d = 2, m = 2`: verifies that all
hypotheses of `oracle_minimax_rate_two_sided` (together with $d\tau^2 / n_0 \le 1$) are jointly
inhabited by a genuine multi-source Gaussian normal-mean family
(`normalMeanEstimator_mem_transferClass` and `multivariateGaussian_pi_mem_transferClass`) with
heterogeneous biases `h = (1 / 2, 1)` and sample sizes `n = (4, 8, 12)`. -/
theorem oracle_minimax_rate_nonvacuity_fin_two :
    let h : Fin 2 → ℝ := fun k ↦ if k = 0 then 1 / 2 else 1
    let n : Fin 3 → ℕ := fun k ↦ if k = 0 then 4 else if k = 1 then 8 else 12
    let θ : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun k ↦
      if k = 0 then 0 else if k = 1 then EuclideanSpace.single 0 (1 / 2 : ℝ)
      else EuclideanSpace.single 1 (1 : ℝ)
    let Ω := (k : Fin 3) → Fin (n k) → EuclideanSpace ℝ (Fin 2)
    let P₀ : Measure Ω :=
      Measure.pi fun k : Fin 3 ↦ Measure.pi fun _ : Fin (n k) ↦
        multivariateGaussian (θ k) (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let Pnorm : Measure (Fin 3 → EuclideanSpace ℝ (Fin 2)) :=
      P₀.map (fun ω k ↦ (n k : ℝ)⁻¹ • ∑ i : Fin (n k), ω k i)
    let Pgauss : Measure (Fin 3 → EuclideanSpace ℝ (Fin 2)) :=
      Measure.pi fun k : Fin 3 ↦
        multivariateGaussian (θ k) ((1 ^ 2 / (n k : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (1 ≤ 2 ∧ 1 ≤ 2 ∧ (∀ k, 0 ≤ h k) ∧ (∀ k, 1 ≤ n k) ∧ (0 : ℝ) < 1 ∧ (1 / 2 : ℝ) ≤ 1 ∧
      (2 : ℝ) * 1 ^ 2 / (n 0 : ℝ) ≤ 1) ∧
      0 < oracleRate 2 2 h n 1 ∧
      ENNReal.ofReal ((1 / 80 : ℝ) * oracleRate 2 2 h n 1) ≤ oracleMinimaxERisk 2 2 h n 1 1 ∧
      oracleMinimaxERisk 2 2 h n 1 1 ≤ ENNReal.ofReal (4 * oracleRate 2 2 h n 1) ∧
      θ ∈ biasBall 2 2 h ∧ Pnorm ∈ transferClass 2 2 h n 1 1 ∧
      Pgauss ∈ transferClass 2 2 h n 1 1 ∧ targetMean Pgauss = 0 := by
  intro h n θ Ω P₀ Pnorm Pgauss
  have hh : ∀ k : Fin 2, 0 ≤ h k := fun k ↦ by fin_cases k <;> norm_num [h]
  have hn : ∀ k : Fin 3, 1 ≤ n k := fun k ↦ by fin_cases k <;> norm_num [n]
  have hθ : θ ∈ biasBall 2 2 h := by
    rw [mem_biasBall_iff]; intro k; fin_cases k <;> simp [θ, h, PiLp.norm_single]
  have htwo := oracle_minimax_rate_two_sided (d := 2) (m := 2) (by omega) (by omega) hh hn
    zero_lt_one (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hmax : max (4 * (1 : ℝ)) 1 = 4 := by norm_num
  rw [hmax] at htwo
  have hPgauss : Pgauss ∈ transferClass 2 2 h n 1 1 :=
    multivariateGaussian_pi_mem_transferClass hθ zero_lt_one (by norm_num) hn
  have hPnorm : Pnorm ∈ transferClass 2 2 h n 1 1 := by
    let Pσ : Measure ((p : (k : Fin 3) × Fin (n k)) → EuclideanSpace ℝ (Fin 2)) :=
      Measure.pi fun p ↦ multivariateGaussian (θ p.1) (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let e := MeasurableEquiv.piCurry (fun k (_ : Fin (n k)) ↦ EuclideanSpace ℝ (Fin 2))
    have hP₀_eq : P₀ = Pσ.map e := by
      have hsymm : P₀.map e.symm = Pσ := by
        refine (Measure.pi_eq fun s _ ↦ ?_).symm
        rw [MeasurableEquiv.map_apply]
        have hpre : e.symm ⁻¹' Set.univ.pi s =
            Set.univ.pi fun k ↦ Set.univ.pi fun i ↦ s ⟨k, i⟩ := by
          ext f; simp [e, Sigma.forall]; rfl
        rw [hpre, Measure.pi_pi, Fintype.prod_sigma]
        exact Finset.prod_congr rfl fun k _ ↦ by rw [Measure.pi_pi]
      exact ((e.map_apply_eq_iff_map_symm_apply_eq).mpr hsymm.symm).symm
    let Z : (k : Fin 3) → Fin (n k) →
        ((p : (k : Fin 3) × Fin (n k)) → EuclideanSpace ℝ (Fin 2)) →
        EuclideanSpace ℝ (Fin 2) := fun k i ω ↦ ω ⟨k, i⟩
    have hZ_meas : ∀ k i, Measurable (Z k i) := fun k i ↦
      measurable_pi_apply (⟨k, i⟩ : (k : Fin 3) × Fin (n k))
    have hindep : iIndepFun (fun (p : (k : Fin 3) × Fin (n k)) ω ↦ Z p.1 p.2 ω) Pσ :=
      iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
    have hZ_law : ∀ k i,
        HasLaw (Z k i) (multivariateGaussian (θ k) (1 : Matrix (Fin 2) (Fin 2) ℝ)) Pσ :=
      fun k i ↦ ⟨(hZ_meas k i).aemeasurable,
        (measurePreserving_eval (fun p : (k : Fin 3) × Fin (n k) ↦
          multivariateGaussian (θ p.1) (1 : Matrix (Fin 2) (Fin 2) ℝ)) ⟨k, i⟩).map_eq⟩
    have h1_norm : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ (1 : ℝ) ^ 2 := by
      rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
      simp
    have hmem := normalMeanEstimator_mem_transferClass hθ
      (fun _ ↦ Matrix.PosSemidef.one) (fun _ ↦ h1_norm) zero_lt_one hn hZ_meas hindep hZ_law
    have hmap_eq : Pnorm = Pσ.map (fun ω k ↦ (n k : ℝ)⁻¹ • ∑ i : Fin (n k), Z k i ω) := by
      dsimp only [Pnorm]
      rw [hP₀_eq, Measure.map_map (by fun_prop) e.measurable]
      rfl
    rwa [hmap_eq]
  have hmean0 : targetMean Pgauss = 0 := by
    rw [targetMean_pi_multivariateGaussian]; rfl
  exact ⟨⟨by omega, by omega, hh, hn, zero_lt_one, by norm_num, by norm_num [n]⟩,
    oracleRate_pos (by omega) h hn zero_lt_one, htwo.1, htwo.2, hθ, hPnorm, hPgauss, hmean0⟩

end NotesAndNonVacuity

end Papers.arxiv_2605_09471

end
