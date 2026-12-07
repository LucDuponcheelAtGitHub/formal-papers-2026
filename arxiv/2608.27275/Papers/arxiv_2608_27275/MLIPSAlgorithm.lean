module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Rubén Aylwin and José Pinto,
"A Multilevel Interacting Particle System Method for the estimation of Failure Probabilities",
arXiv:2608.27275 (v1), https://arxiv.org/abs/2608.27275.
Original paper copyright (c) 2026 Rubén Aylwin and José Pinto, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.Filtering.MultilevelParticleBounds
public import Papers.arxiv_2608_27275.RadialBenchmark

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# MLIPS Estimator, Iterative Algorithm, Pairwise Minorization, and Particle $L^2$ Error

The Multilevel Interacting Particle System (MLIPS) estimator, its iterative computation loop,
pairwise Doeblin minorization on nested active sets, repaired non-asymptotic particle $L^2$ /
RMSE error bounds, and finite-horizon particle decomposition from Rubén Aylwin and José Pinto,
*A Multilevel Interacting Particle System Method for the estimation of Failure Probabilities*
(`arXiv:2608.27275v1`, Sections 4.2--4.4):

1. **MLIPS estimator & iterative loop**: `mlipsApprox`, exact unbiasedness
   `integral_mlipsApprox_eq`, the imperative loop `mlipsCompLoop` and its exact equivalence
   `mlipsCompLoop_eq_mlipsApprox` under the repaired active-set threshold, plus the explicit
   counterexample `symmetricUnitInterval_algComp_line731_counterexample` to the literal
   line-731 acceptance threshold.
2. **Pairwise Doeblin minorization & repaired particle $L^2$ bound**:
   `IsPairwiseMinorizedOnActiveSets`, `exists_isPairwiseMinorized_subsetResample_mlipsFamily`,
   potential-ratio bound `measureEval_mul_supNorm_feynmanKacBackwardPotentialOp_le`, repaired
   particle RMSE bound `rmse_mlipsParticleUnnorm_le` (requiring $\ell \le C_N N_\ell$ and uniform
   conditional survival $q_{\min} > 0$), and the unit-sample counterexample
   `symmetricUnitInterval_lemConvSimp_unitSample_counterexample`.
3. **Multilevel MLIPS bias--variance decomposition**: `rmse_mlipsApprox_le_of_feynmanKac`.

## Main declarations

- `mlipsApprox`, `integral_mlipsApprox_eq`
- `mlipsCompStep`, `mlipsCompLoopAux`, `mlipsCompLoop`, `mlipsCompLoop_eq_mlipsApprox`,
  `mlipsCompLoop_mlipsActiveSet_eq_mlipsApprox`
- `mlipsLine731Test`, `symmetricUnitInterval_algComp_line731_counterexample`
- `IsPairwiseMinorizedOnActiveSets`, `isPairwiseMinorizedOnActiveSets_iff`,
  `exists_isPairwiseMinorized_subsetResample_mlipsFamily`
- `measureEval_mul_supNorm_feynmanKacBackwardPotentialOp_le`, `rmse_mlipsParticleUnnorm_le`
- `symmetricUnitInterval_lemConvSimp_unitSample_counterexample`
- `rmse_mlipsApprox_le_of_feynmanKac`

## Source correspondence

- `article_arx.tex` (`arXiv:2608.27275v1`):
  - Section 4.2 (Algorithm 1, lines 639--666) & Section 4.3 (Definition 16,
    Algorithm 2, lines 703--752): `mlipsApprox`, `mlipsCompStep`, `mlipsCompLoop`,
    `mlipsCompLoop_eq_mlipsApprox`, `mlipsLine731Test`.
  - Section 4.4 (Assumption 18, Lemma 19, lines 762--802, and
    proof lines 831--848): `IsPairwiseMinorizedOnActiveSets`, `rmse_mlipsParticleUnnorm_le`,
    `symmetricUnitInterval_lemConvSimp_unitSample_counterexample`,
    `rmse_mlipsApprox_le_of_feynmanKac`.

## Formalization Notes

- **Acceptance-threshold typo in Algorithm 2 (line 731)**: line 731 checks
  $|G_\ell(x_\ell^{(i)})| < C_G \alpha^{q + 1} \sum_{j = \ell}^\infty \alpha^{q j}$ instead of
  $|G_\ell(x_\ell^{(i)})| \le C_G (\alpha^q + 1) \sum_{j = \ell}^\infty \alpha^{q j}$
  (`mlipsActiveSet`). On `Set.Icc (-1 : ℝ) 1` with $\alpha = 1/2$, $q = 1$, $C_G = 1/12$,
  `symmetricUnitInterval_algComp_line731_counterexample` constructs an active sample contributing
  nonzero $\Delta_1 \mathbb{H}$ that is rejected by `mlipsLine731Test`.
- **Omitted sample-count and conditional-survival conditions in Lemma 19 (lines 787--802)**:
  literal Lemma 19 asserts a bound independent of $\ell$ for arbitrary non-increasing sequences
  $\mathcal{N}_\ell$, which fails at $N_p \equiv 1$
  (`symmetricUnitInterval_lemConvSimp_unitSample_counterexample`). Requiring linear sample growth
  $\ell \le C_N N_\ell$ and uniform conditional survival $q_{\min} > 0$ yields the non-asymptotic
  bound `rmse_mlipsParticleUnnorm_le` via `ProbabilityTheory.rmse_feynmanKacParticleUnnorm_le`.
-/

public section

open Finset MeasureTheory Set
open scoped ENNReal ProbabilityTheory BigOperators

namespace Papers.arxiv_2608_27275

open ProbabilityTheory

/-! ### 1. MLIPS estimator and iterative computation loop -/

section EstimatorAndLoop

/-- Multilevel Interacting Particle System (MLIPS) estimator
$\mathtt{MLIPS}_{\mathcal{N}_L}(\mathbb{H}_G) =
\sum_{\ell = 0}^L \gamma_\ell^{\mathcal{N}_\ell}(\mathbb{H}_{G_\ell} - \mathbb{H}_{G_{\ell - 1}})$
evaluated on a trajectory $\omega$ in `FeynmanKacParticleTraj (fun _ ↦ P) N L`. -/
noncomputable def mlipsApprox {P : Type*} [MeasurableSpace P] (A : ℕ → Set P)
    (GApprox : ℕ → P → ℝ) (L : ℕ) (N : ℕ → ℕ)
    (ω : FeynmanKacParticleTraj (fun _ : ℕ ↦ P) N L) : ℝ :=
  ∑ ℓ : Fin (L + 1),
    feynmanKacParticleUnnorm (fun k ↦ (A k).indicator 1) ω ℓ
      (mlmcLevelDiff (fun k ↦ failureIndicator (GApprox k)) ℓ)

lemma mlipsApprox_def {P : Type*} [MeasurableSpace P] (A : ℕ → Set P) (GApprox : ℕ → P → ℝ)
    (L : ℕ) (N : ℕ → ℕ) :
    mlipsApprox A GApprox L N = fun ω ↦ ∑ ℓ : Fin (L + 1),
      feynmanKacParticleUnnorm (fun k ↦ (A k).indicator 1) ω ℓ
        (mlmcLevelDiff (fun k ↦ failureIndicator (GApprox k)) ℓ) := by rfl

@[simp, grind =]
lemma mlipsApprox_apply {P : Type*} [MeasurableSpace P] (A : ℕ → Set P) (GApprox : ℕ → P → ℝ)
    (L : ℕ) (N : ℕ → ℕ) (ω : FeynmanKacParticleTraj (fun _ : ℕ ↦ P) N L) :
    mlipsApprox A GApprox L N ω = ∑ ℓ : Fin (L + 1),
      feynmanKacParticleUnnorm (fun k ↦ (A k).indicator 1) ω ℓ
        (mlmcLevelDiff (fun k ↦ failureIndicator (GApprox k)) ℓ) := by rfl

lemma mlipsApprox_zero {P : Type*} [MeasurableSpace P] (A : ℕ → Set P) (GApprox : ℕ → P → ℝ)
    (N : ℕ → ℕ) (ω : FeynmanKacParticleTraj (fun _ : ℕ ↦ P) N 0) :
    mlipsApprox A GApprox 0 N ω =
      feynmanKacParticleUnnorm (fun k ↦ (A k).indicator 1) ω 0
        (failureIndicator (GApprox 0)) := by
  simp [mlipsApprox_apply]

private lemma isBoundedMeasurable_indicator_one {P : Type*} [MeasurableSpace P] {S : Set P}
    (hS : MeasurableSet S) : IsBoundedMeasurable (S.indicator (1 : P → ℝ)) :=
  isBoundedMeasurable_indicator hS (isBoundedMeasurable_const 1)

private lemma isBoundedMeasurable_mlmcLevelDiff_failureIndicator {P : Type*} [MeasurableSpace P]
    {GApprox : ℕ → P → ℝ} (hGApprox : ∀ k : ℕ, Measurable (GApprox k)) (ℓ : ℕ) :
    IsBoundedMeasurable (mlmcLevelDiff (fun k ↦ failureIndicator (GApprox k)) ℓ) := by
  rcases eq_or_ne ℓ 0 with rfl | hℓ0
  · refine ⟨?_, 1, fun y ↦ ?_⟩
    · rw [show mlmcLevelDiff (fun k ↦ failureIndicator (GApprox k)) 0 =
        failureIndicator (GApprox 0) from funext (mlmcLevelDiff_zero _)]
      exact measurable_failureIndicator (hGApprox 0)
    · rw [mlmcLevelDiff_zero]; exact abs_failureIndicator_le_one (GApprox 0) y
  · have hmeas : Measurable (mlmcLevelDiff (fun k ↦ failureIndicator (GApprox k)) ℓ) := by
      rw [show mlmcLevelDiff (fun k ↦ failureIndicator (GApprox k)) ℓ =
        fun y ↦ failureIndicator (GApprox ℓ) y - failureIndicator (GApprox (ℓ - 1)) y from
        funext fun y ↦ mlmcLevelDiff_of_pos _ (Nat.pos_of_ne_zero hℓ0) y]
      exact (measurable_failureIndicator (hGApprox ℓ)).sub
        (measurable_failureIndicator (hGApprox (ℓ - 1)))
    refine ⟨hmeas, 1, fun y ↦ ?_⟩
    rw [mlmcLevelDiff_of_pos _ (Nat.pos_of_ne_zero hℓ0)]
    exact abs_failureIndicator_sub_le_one (GApprox ℓ) (GApprox (ℓ - 1)) y

private lemma supNorm_mlmcLevelDiff_failureIndicator_le_one {P : Type*} (GApprox : ℕ → P → ℝ)
    (ℓ : ℕ) : supNorm (mlmcLevelDiff (fun k ↦ failureIndicator (GApprox k)) ℓ) ≤ 1 := by
  refine supNorm_le_of_nonneg zero_le_one fun y ↦ ?_
  rcases eq_or_ne ℓ 0 with rfl | hℓ0
  · rw [mlmcLevelDiff_zero]; exact abs_failureIndicator_le_one (GApprox 0) y
  · rw [mlmcLevelDiff_of_pos _ (Nat.pos_of_ne_zero hℓ0)]
    exact abs_failureIndicator_sub_le_one (GApprox ℓ) (GApprox (ℓ - 1)) y

private lemma integral_feynmanKacParticleMeasure_level_eq {P : Type*} [MeasurableSpace P]
    {μ : Measure P} [IsProbabilityMeasure μ] {M : ∀ _ : ℕ, Kernel P P}
    (hM : ∀ k : ℕ, IsMarkovKernel (M k)) {GPot : ∀ _ : ℕ, P → ℝ}
    (hG_bm : ∀ k : ℕ, IsBoundedMeasurable (GPot k)) (hG_nonneg : ∀ (k : ℕ) (x : P), 0 ≤ GPot k x)
    {L : ℕ} {N : ℕ → ℕ} (hN : ∀ ℓ ≤ L, 0 < N ℓ) (ℓ : Fin (L + 1)) {f : P → ℝ}
    (hf : IsBoundedMeasurable f) :
    ∫ ω, feynmanKacParticleUnnorm GPot ω ℓ f
        ∂feynmanKacParticleMeasure μ M GPot N L =
      measureEval (feynmanKacUnnormFlow μ M GPot ℓ.1) f := by
  have hℓL : ℓ.1 ≤ L := Nat.le_of_lt_succ ℓ.2
  have hG_meas : ∀ k : ℕ, Measurable (GPot k) := fun k ↦ (hG_bm k).measurable
  have hmp := measurePreserving_feynmanKacParticlePrefix (η₀ := μ) (N := N) hM hG_meas hG_nonneg hℓL
  let g : FeynmanKacParticleTraj (fun _ : ℕ ↦ P) N ℓ.1 → ℝ := fun ω' ↦
    feynmanKacParticleUnnorm GPot ω' (Fin.last ℓ.1) f
  have hg_bm : IsBoundedMeasurable g :=
    isBoundedMeasurable_feynmanKacParticleUnnorm (N := N) hG_bm (Fin.last ℓ.1) hf
  have hcomp : (fun ω : FeynmanKacParticleTraj (fun _ : ℕ ↦ P) N L ↦
      feynmanKacParticleUnnorm GPot ω ℓ f) = g ∘ feynmanKacParticlePrefix hℓL := by
    ext ω
    change feynmanKacParticleUnnorm GPot ω ⟨ℓ.1, ℓ.2⟩ f = _
    exact feynmanKacParticleUnnorm_prefix GPot hℓL ω f
  have hint_map : ∫ ω, g (feynmanKacParticlePrefix hℓL ω)
        ∂feynmanKacParticleMeasure μ M GPot N L =
      ∫ ω', g ω' ∂feynmanKacParticleMeasure μ M GPot N ℓ.1 := by
    rw [← integral_map hmp.measurable.aemeasurable
      (hmp.map_eq.symm ▸ hg_bm.measurable.aestronglyMeasurable), hmp.map_eq]
  rw [hcomp]
  change ∫ ω, g (feynmanKacParticlePrefix hℓL ω) ∂feynmanKacParticleMeasure μ M GPot N L = _
  rw [hint_map]
  exact integral_feynmanKacParticleUnnorm_eq hM hG_bm hG_nonneg
    (fun p hp ↦ hN p (hp.trans hℓL)) hf

/-- Exact unbiasedness of the MLIPS estimator `mlipsApprox` for the finite-level failure
probability $\mathbb{E}_\mu[\mathbb{H}_{G_L}]$ whenever every active set contains its level's
transition band and each Markov kernel $M_k$ preserves $\mu|_{A_k}$. -/
theorem integral_mlipsApprox_eq {P : Type*} [MeasurableSpace P] {μ : Measure P}
    [IsProbabilityMeasure μ] {G : P → ℝ} {GApprox : ℕ → P → ℝ}
    (hGApprox : ∀ k : ℕ, Measurable (GApprox k)) {CG α q : ℝ}
    (happrox : HasQoIApproxRate G GApprox CG α q) {A : ℕ → Set P}
    (hA_meas : ∀ k : ℕ, MeasurableSet (A k)) (hA_nest : ∀ k : ℕ, A (k + 1) ⊆ A k)
    (hA_sub : ∀ k : ℕ, {y : P | |GApprox k y| ≤ CG * α ^ (q * (k : ℝ)) * (α ^ q + 1)} ⊆ A k)
    {M : ℕ → Kernel P P} (hM : ∀ k : ℕ, IsMarkovKernel (M k))
    (hM_inv : ∀ k : ℕ, M k ∘ₘ μ.restrict (A k) = μ.restrict (A k))
    {L : ℕ} {N : ℕ → ℕ} (hN : ∀ ℓ ≤ L, 0 < N ℓ) :
    ∫ ω, mlipsApprox A GApprox L N ω
        ∂feynmanKacParticleMeasure μ M (fun k ↦ (A k).indicator 1) N L =
      ∫ y, failureIndicator (GApprox L) y ∂μ := by
  let GPot : ℕ → P → ℝ := fun k ↦ (A k).indicator 1
  let νL := feynmanKacParticleMeasure μ M GPot N L
  have hG_bm : ∀ k : ℕ, IsBoundedMeasurable (GPot k) :=
    fun k ↦ isBoundedMeasurable_indicator_one (hA_meas k)
  have hG_meas : ∀ k : ℕ, Measurable (GPot k) := fun k ↦ (hG_bm k).measurable
  have hG_nonneg : ∀ (k : ℕ) (x : P), 0 ≤ GPot k x :=
    fun k x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have : IsProbabilityMeasure νL :=
    isProbabilityMeasure_feynmanKacParticleMeasure hM hG_meas hG_nonneg L
  have hf_bm : ∀ ℓ : Fin (L + 1),
      IsBoundedMeasurable (mlmcLevelDiff (fun k ↦ failureIndicator (GApprox k)) ℓ) :=
    fun ℓ ↦ isBoundedMeasurable_mlmcLevelDiff_failureIndicator hGApprox ℓ
  have hint : ∀ ℓ ∈ (Finset.univ : Finset (Fin (L + 1))),
      Integrable (fun ω ↦ feynmanKacParticleUnnorm GPot ω ℓ
        (mlmcLevelDiff (fun k ↦ failureIndicator (GApprox k)) ℓ)) νL := fun ℓ _ ↦
    (isBoundedMeasurable_feynmanKacParticleUnnorm (N := N) hG_bm ℓ (hf_bm ℓ)).integrable_finite
  simp_rw [mlipsApprox_apply]
  rw [integral_finsetSum Finset.univ hint]
  have hterm : ∀ ℓ : Fin (L + 1),
      ∫ ω, feynmanKacParticleUnnorm GPot ω ℓ
          (mlmcLevelDiff (fun k ↦ failureIndicator (GApprox k)) ℓ) ∂νL =
        ∫ y, mlmcLevelDiff (fun k ↦ failureIndicator (GApprox k)) ℓ y ∂μ := fun ℓ ↦ by
    rw [integral_feynmanKacParticleMeasure_level_eq hM hG_bm hG_nonneg hN ℓ (hf_bm ℓ),
      measureEval_feynmanKacUnnormFlow_indicator_eq hA_meas hA_nest hM_inv ℓ.1,
      ← integral_mlmcLevelDiff_failureIndicator_eq_cond_mul_measureReal hGApprox happrox ℓ.1
        (fun p _ ↦ hA_meas p) (fun p _ ↦ hA_sub p)]
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦
      ∫ y, mlmcLevelDiff (fun j ↦ failureIndicator (GApprox j)) k y ∂μ) (L + 1),
    ← integral_failureIndicator_eq_sum_mlmcLevelDiff μ hGApprox L]

/-- One iteration of the imperative MLIPS evaluation loop updating `(MLIPS, p)` at level `ℓ`. -/
noncomputable def mlipsCompStep {P : Type*} (inActive : ℕ → P → Prop) (GApprox : ℕ → P → ℝ)
    {L : ℕ} (N : ℕ → ℕ) (ω : FeynmanKacParticleTraj (fun _ : ℕ ↦ P) N L) (ℓ : Fin (L + 1))
    (st : ℝ × ℝ) : ℝ × ℝ :=
  let _ : DecidablePred (inActive ℓ) := Classical.decPred _
  let Rℓ : ℝ := ∑ i : Fin (N ℓ), mlmcLevelDiff (fun k ↦ failureIndicator (GApprox k)) ℓ (ω ℓ i)
  let pℓ : ℝ := ∑ i : Fin (N ℓ), if inActive ℓ (ω ℓ i) then 1 else 0
  (st.1 + st.2 * (Rℓ / (N ℓ : ℝ)), st.2 * (pℓ / (N ℓ : ℝ)))

lemma mlipsCompStep_def {P : Type*} (inActive : ℕ → P → Prop) (GApprox : ℕ → P → ℝ)
    {L : ℕ} (N : ℕ → ℕ) (ω : FeynmanKacParticleTraj (fun _ : ℕ ↦ P) N L) (ℓ : Fin (L + 1))
    (st : ℝ × ℝ) :
    mlipsCompStep inActive GApprox N ω ℓ st =
      let _ : DecidablePred (inActive ℓ) := Classical.decPred _
      let Rℓ : ℝ :=
        ∑ i : Fin (N ℓ), mlmcLevelDiff (fun k ↦ failureIndicator (GApprox k)) ℓ (ω ℓ i)
      let pℓ : ℝ := ∑ i : Fin (N ℓ), if inActive ℓ (ω ℓ i) then 1 else 0
      (st.1 + st.2 * (Rℓ / (N ℓ : ℝ)), st.2 * (pℓ / (N ℓ : ℝ))) := by rfl

/-- Auxiliary accumulator running `k` steps of `mlipsCompStep` from `(0, 1)`. -/
noncomputable def mlipsCompLoopAux {P : Type*} (inActive : ℕ → P → Prop) (GApprox : ℕ → P → ℝ)
    {L : ℕ} (N : ℕ → ℕ) (ω : FeynmanKacParticleTraj (fun _ : ℕ ↦ P) N L) : ℕ → ℝ × ℝ
  | 0 => (0, 1)
  | k + 1 =>
    if hk : k < L + 1 then
      mlipsCompStep inActive GApprox N ω ⟨k, hk⟩ (mlipsCompLoopAux inActive GApprox N ω k)
    else mlipsCompLoopAux inActive GApprox N ω k

lemma mlipsCompLoopAux_zero {P : Type*} (inActive : ℕ → P → Prop) (GApprox : ℕ → P → ℝ)
    {L : ℕ} (N : ℕ → ℕ) (ω : FeynmanKacParticleTraj (fun _ : ℕ ↦ P) N L) :
    mlipsCompLoopAux inActive GApprox N ω 0 = (0, 1) := by rfl

lemma mlipsCompLoopAux_succ_of_lt {P : Type*} (inActive : ℕ → P → Prop) (GApprox : ℕ → P → ℝ)
    {L : ℕ} (N : ℕ → ℕ) (ω : FeynmanKacParticleTraj (fun _ : ℕ ↦ P) N L) {k : ℕ}
    (hk : k < L + 1) :
    mlipsCompLoopAux inActive GApprox N ω (k + 1) =
      mlipsCompStep inActive GApprox N ω ⟨k, hk⟩ (mlipsCompLoopAux inActive GApprox N ω k) := by
  rw [mlipsCompLoopAux, dite_eq_left hk]

/-- Output $\mathsf{MLIPS}$ produced by iterating `mlipsCompStep` across $\ell \in \{0, \dots, L\}$.
-/
noncomputable def mlipsCompLoop {P : Type*} (inActive : ℕ → P → Prop) (GApprox : ℕ → P → ℝ)
    (L : ℕ) (N : ℕ → ℕ) (ω : FeynmanKacParticleTraj (fun _ : ℕ ↦ P) N L) : ℝ :=
  (mlipsCompLoopAux inActive GApprox N ω (L + 1)).1

lemma mlipsCompLoop_def {P : Type*} (inActive : ℕ → P → Prop) (GApprox : ℕ → P → ℝ)
    (L : ℕ) (N : ℕ → ℕ) (ω : FeynmanKacParticleTraj (fun _ : ℕ ↦ P) N L) :
    mlipsCompLoop inActive GApprox L N ω =
      (mlipsCompLoopAux inActive GApprox N ω (L + 1)).1 := by rfl

private lemma mlipsCompLoopAux_eq_sums {P : Type*} [MeasurableSpace P] {A : ℕ → Set P}
    (hA_meas : ∀ k : ℕ, MeasurableSet (A k)) {GApprox : ℕ → P → ℝ}
    (hGApprox : ∀ k : ℕ, Measurable (GApprox k)) (L : ℕ) (N : ℕ → ℕ)
    (ω : FeynmanKacParticleTraj (fun _ : ℕ ↦ P) N L) (m : ℕ) (hm : m ≤ L + 1) :
    mlipsCompLoopAux (fun k y ↦ y ∈ A k) GApprox N ω m =
      (∑ k : Fin m,
        feynmanKacParticleUnnorm (fun j ↦ (A j).indicator 1) ω ⟨k.1, k.2.trans_le hm⟩
          (mlmcLevelDiff (fun j ↦ failureIndicator (GApprox j)) k.1),
      ∏ p : Fin m, measureEval
        (feynmanKacParticleEmpMeasure ω ⟨p.1, p.2.trans_le hm⟩) ((A p.1).indicator 1)) := by
  induction m with
  | zero => simp [mlipsCompLoopAux_zero]
  | succ k ih =>
    have hk_lt : k < L + 1 := hm
    rw [mlipsCompLoopAux_succ_of_lt _ _ _ _ hk_lt, ih (Nat.le_of_lt hk_lt), mlipsCompStep_def]
    dsimp only
    have hf_meas : Measurable (mlmcLevelDiff (fun j ↦ failureIndicator (GApprox j)) k) :=
      (isBoundedMeasurable_mlmcLevelDiff_failureIndicator hGApprox k).measurable
    have hR : (N k : ℝ)⁻¹ *
        ∑ i : Fin (N k), mlmcLevelDiff (fun j ↦ failureIndicator (GApprox j)) k
          (ω ⟨k, hk_lt⟩ i) =
        measureEval (feynmanKacParticleEmpMeasure ω ⟨k, hk_lt⟩)
          (mlmcLevelDiff (fun j ↦ failureIndicator (GApprox j)) k) := by
      rw [feynmanKacParticleEmpMeasure_apply, measureEval_empiricalFiniteMeasure hf_meas]
    have hA_ind : ∀ y : P, (@ite _ (y ∈ A k) (Classical.propDecidable _) (1 : ℝ) 0) =
        (A k).indicator (fun _ : P ↦ (1 : ℝ)) y := fun y ↦ by
      classical
      by_cases hy : y ∈ A k <;> simp [hy]
    have hp : (N k : ℝ)⁻¹ * ∑ i : Fin (N k),
          (@ite _ (ω ⟨k, hk_lt⟩ i ∈ A k) (Classical.propDecidable _) (1 : ℝ) 0) =
        measureEval (feynmanKacParticleEmpMeasure ω ⟨k, hk_lt⟩) ((A k).indicator 1) := by
      simp_rw [hA_ind]
      change (N k : ℝ)⁻¹ * ∑ i : Fin (N k),
          ((A k).indicator (fun _ : P ↦ (1 : ℝ)) (ω ⟨k, hk_lt⟩ i)) =
        measureEval (feynmanKacParticleEmpMeasure ω ⟨k, hk_lt⟩)
          ((A k).indicator (fun _ : P ↦ (1 : ℝ)))
      rw [feynmanKacParticleEmpMeasure_apply,
        measureEval_empiricalFiniteMeasure (measurable_const.indicator (hA_meas k))]
    have hdivR : (∑ i : Fin (N k),
        mlmcLevelDiff (fun j ↦ failureIndicator (GApprox j)) k (ω ⟨k, hk_lt⟩ i)) / (N k : ℝ) =
        measureEval (feynmanKacParticleEmpMeasure ω ⟨k, hk_lt⟩)
          (mlmcLevelDiff (fun j ↦ failureIndicator (GApprox j)) k) := by
      rw [div_eq_mul_inv, mul_comm]; exact hR
    have hdivp : (∑ i : Fin (N k),
        (@ite _ (ω ⟨k, hk_lt⟩ i ∈ A k) (Classical.propDecidable _) (1 : ℝ) 0)) / (N k : ℝ) =
        measureEval (feynmanKacParticleEmpMeasure ω ⟨k, hk_lt⟩) ((A k).indicator 1) := by
      rw [div_eq_mul_inv, mul_comm]; exact hp
    ext1
    · dsimp only
      rw [Fin.sum_univ_castSucc, hdivR, feynmanKacParticleUnnorm_apply]
      congr 1
      simp only [Fin.val_last]
      rw [mul_comm]
    · dsimp only
      rw [Fin.prod_univ_castSucc, hdivp]
      simp [Fin.val_last, Fin.val_castSucc]

/-- Exact equivalence between the iterative loop `mlipsCompLoop` (with active-set membership
`y ∈ A ℓ`) and the MLIPS estimator `mlipsApprox`. -/
theorem mlipsCompLoop_eq_mlipsApprox {P : Type*} [MeasurableSpace P] {A : ℕ → Set P}
    (hA_meas : ∀ k : ℕ, MeasurableSet (A k)) {GApprox : ℕ → P → ℝ}
    (hGApprox : ∀ k : ℕ, Measurable (GApprox k)) (L : ℕ) (N : ℕ → ℕ)
    (ω : FeynmanKacParticleTraj (fun _ : ℕ ↦ P) N L) :
    mlipsCompLoop (fun k y ↦ y ∈ A k) GApprox L N ω = mlipsApprox A GApprox L N ω := by
  rw [mlipsCompLoop_def, mlipsCompLoopAux_eq_sums hA_meas hGApprox L N ω (L + 1) le_rfl,
    mlipsApprox_apply]

/-- Specialization of `mlipsCompLoop_eq_mlipsApprox` to `mlipsActiveSet GApprox CG α q`. -/
theorem mlipsCompLoop_mlipsActiveSet_eq_mlipsApprox {P : Type*} [MeasurableSpace P]
    {GApprox : ℕ → P → ℝ} (hGApprox : ∀ k : ℕ, Measurable (GApprox k))
    (CG α q : ℝ) (L : ℕ) (N : ℕ → ℕ)
    (ω : FeynmanKacParticleTraj (fun _ : ℕ ↦ P) N L) :
    mlipsCompLoop (fun k y ↦ y ∈ mlipsActiveSet GApprox CG α q k) GApprox L N ω =
      mlipsApprox (mlipsActiveSet GApprox CG α q) GApprox L N ω :=
  mlipsCompLoop_eq_mlipsApprox (fun k ↦ measurableSet_mlipsActiveSet (hGApprox k)) hGApprox L N ω

/-- Literal acceptance predicate from line 731 of `arXiv:2608.27275v1`:
$|G_\ell(y)| < C_G \alpha^{q + 1} \sum_{j = \ell}^\infty \alpha^{q j}$. -/
def mlipsLine731Test {P : Type*} (GApprox : ℕ → P → ℝ) (CG α q : ℝ) (ℓ : ℕ) (y : P) : Prop :=
  |GApprox ℓ y| < CG * α ^ (q + 1) * ∑' j : ℕ, α ^ (q * ((ℓ + j : ℕ) : ℝ))

lemma mlipsLine731Test_def {P : Type*} (GApprox : ℕ → P → ℝ) (CG α q : ℝ) (ℓ : ℕ) (y : P) :
    mlipsLine731Test GApprox CG α q ℓ y =
      (|GApprox ℓ y| < CG * α ^ (q + 1) * ∑' j : ℕ, α ^ (q * ((ℓ + j : ℕ) : ℝ))) := by rfl

/-- Closed-form geometric evaluation of `mlipsLine731Test` for $\alpha \in (0, 1)$ and $q > 0$. -/
theorem mlipsLine731Test_iff_lt_div {P : Type*} (GApprox : ℕ → P → ℝ) (CG : ℝ) {α q : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hq : 0 < q) (ℓ : ℕ) (y : P) :
    mlipsLine731Test GApprox CG α q ℓ y ↔
      |GApprox ℓ y| < CG * α ^ (q + 1) / (1 - α ^ q) * α ^ (q * (ℓ : ℝ)) := by
  have htsum : (∑' j : ℕ, α ^ (q * ((ℓ + j : ℕ) : ℝ))) = α ^ (q * (ℓ : ℝ)) / (1 - α ^ q) := by
    have hterm : ∀ j : ℕ, α ^ (q * ((ℓ + j : ℕ) : ℝ)) = α ^ (q * (ℓ : ℝ)) * (α ^ q) ^ j :=
      fun j ↦ by rw [Nat.cast_add, mul_add, Real.rpow_add hα0, Real.rpow_mul hα0.le,
        Real.rpow_natCast, Real.rpow_mul hα0.le, Real.rpow_natCast]
    simp_rw [hterm, tsum_mul_left]
    rw [tsum_geometric_of_lt_one (Real.rpow_nonneg hα0.le q) (Real.rpow_lt_one hα0.le hα1 hq),
      div_eq_mul_inv]
  rw [mlipsLine731Test_def, htsum]; ring_nf

/-- Explicit counterexample on `Set.Icc (-1 : ℝ) 1` ($C_G = 1/12$, $\alpha = 1/2$, $q = 1$)
refuting the literal acceptance condition in line 731 of Algorithm 2: the active point
$y_0 = 1/48$ lies in both the level-$0$ transition band and `mlipsActiveSet ... 0` with nonzero
level difference $\Delta_1 \mathbb{H}(y_0) = -1$, yet fails `mlipsLine731Test` and causes the
line-731 loop to disagree with `mlipsApprox`. -/
theorem symmetricUnitInterval_algComp_line731_counterexample :
    let P := Set.Icc (-1 : ℝ) 1
    let G : P → ℝ := Subtype.val
    let GApprox : ℕ → P → ℝ :=
      fun ℓ y ↦ (y : ℝ) + (-1 : ℝ) ^ (ℓ + 1) * (1 / 12) * (1 / 2 : ℝ) ^ ℓ
    let A : ℕ → Set P := mlipsActiveSet GApprox (1 / 12) (1 / 2) 1
    let y₀ : P := ⟨1 / 48, by constructor <;> norm_num⟩
    let N : ℕ → ℕ := fun _ ↦ 1
    let ω : FeynmanKacParticleTraj (fun _ : ℕ ↦ P) N 1 := fun _ _ ↦ y₀
    HasQoIApproxRate G GApprox (1 / 12) (1 / 2) 1 ∧
      HasThresholdRegularity symmetricUnitIntervalMeasure G 1 (1 / 12) ∧
      |GApprox 0 y₀| ≤ (1 / 12 : ℝ) * (1 / 2 : ℝ) ^ ((1 : ℝ) * 0) * ((1 / 2 : ℝ) ^ (1 : ℝ) + 1) ∧
      y₀ ∈ A 0 ∧
      mlmcLevelDiff (fun k ↦ failureIndicator (GApprox k)) 1 y₀ ≠ 0 ∧
      ¬ mlipsLine731Test GApprox (1 / 12) (1 / 2) 1 0 y₀ ∧
      mlipsCompLoop (mlipsLine731Test GApprox (1 / 12) (1 / 2) 1) GApprox 1 N ω ≠
        mlipsApprox A GApprox 1 N ω := by
  dsimp only
  let P := Set.Icc (-1 : ℝ) 1
  let G : P → ℝ := Subtype.val
  let GApprox : ℕ → P → ℝ :=
    fun ℓ y ↦ (y : ℝ) + (-1 : ℝ) ^ (ℓ + 1) * (1 / 12) * (1 / 2 : ℝ) ^ ℓ
  let A : ℕ → Set P := mlipsActiveSet GApprox (1 / 12) (1 / 2) 1
  let y₀ : P := ⟨1 / 48, by constructor <;> norm_num⟩
  let N : ℕ → ℕ := fun _ ↦ 1
  let ω : FeynmanKacParticleTraj (fun _ : ℕ ↦ P) N 1 := fun _ _ ↦ y₀
  have happrox : HasQoIApproxRate G GApprox (1 / 12) (1 / 2) 1 := by
    rw [hasQoIApproxRate_iff]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun ℓ y ↦ ?_⟩
    have hpow : (1 / 2 : ℝ) ^ ((1 : ℝ) * (ℓ : ℝ)) = (1 / 2 : ℝ) ^ ℓ := by
      rw [one_mul, Real.rpow_natCast]
    have hsub : G y - GApprox ℓ y = -((-1 : ℝ) ^ (ℓ + 1) * (1 / 12) * (1 / 2 : ℝ) ^ ℓ) := by
      dsimp only [G, GApprox]; ring
    rw [hsub, abs_neg, abs_mul, abs_mul, abs_neg_one_pow, one_mul,
      abs_of_pos (by norm_num), abs_of_pos (pow_pos (by norm_num) ℓ), hpow]
  have hreg : HasThresholdRegularity symmetricUnitIntervalMeasure G 1 (1 / 12) := by
    rw [hasThresholdRegularity_iff]
    refine ⟨zero_lt_one, by norm_num, 1, zero_lt_one, fun ε hε0 hε1 ↦ ?_⟩
    rw [one_mul, Measure.real, symmetricUnitIntervalMeasure_def, smul_apply, smul_eq_mul]
    have hemb : MeasurableEmbedding (Subtype.val : Set.Icc (-1 : ℝ) 1 → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_Icc
    rw [hemb.comap_apply]
    have himg : (Subtype.val '' {y : P | G y ∈ Set.Ioo (-ε) ε}) = Set.Ioo (-ε) ε := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · rintro ⟨h1, h2⟩; exact ⟨⟨x, by linarith, by linarith⟩, ⟨h1, h2⟩, rfl⟩
    have hsub : Set.Ioo (-ε) ε ⊆ Set.Icc (-1 : ℝ) 1 :=
      fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [himg, Measure.restrict_apply measurableSet_Ioo, inter_eq_self_of_subset_left hsub,
      Real.volume_Ioo, show ε - -ε = 2 * ε by ring, ENNReal.ofReal_mul zero_le_two,
      ENNReal.ofReal_ofNat, ENNReal.inv_mul_cancel_left (by norm_num) (by norm_num),
      ENNReal.toReal_ofReal hε0.le]
  have hG0_val : GApprox 0 y₀ = -(1 / 16 : ℝ) := by norm_num [GApprox, y₀]
  have hG1_val : GApprox 1 y₀ = (1 / 16 : ℝ) := by norm_num [GApprox, y₀]
  have hband : |GApprox 0 y₀| ≤ (1 / 12 : ℝ) * (1 / 2 : ℝ) ^ ((1 : ℝ) * 0) *
      ((1 / 2 : ℝ) ^ (1 : ℝ) + 1) := by
    rw [hG0_val]; norm_num
  have hy₀_mem : y₀ ∈ A 0 :=
    activeBand_subset_mlipsActiveSet happrox 0 (Set.mem_ofPred.mpr (by simpa using hband))
  have hdiff : mlmcLevelDiff (fun k ↦ failureIndicator (GApprox k)) 1 y₀ = -1 := by
    rw [mlmcLevelDiff_succ, failureIndicator_of_nonneg (by rw [hG1_val]; norm_num),
      failureIndicator_of_lt (by rw [hG0_val]; norm_num)]
    norm_num
  have hnot731 : ¬ mlipsLine731Test GApprox (1 / 12) (1 / 2) 1 0 y₀ := by
    rw [mlipsLine731Test_iff_lt_div GApprox (1 / 12) (by norm_num) (by norm_num) (by norm_num),
      hG0_val]
    norm_num
  have hloop_ne : mlipsCompLoop (mlipsLine731Test GApprox (1 / 12) (1 / 2) 1) GApprox 1 N ω ≠
      mlipsApprox A GApprox 1 N ω := by
    have hGApprox_meas : ∀ k : ℕ, Measurable (GApprox k) := fun k ↦
      measurable_subtype_coe.add measurable_const
    rw [← mlipsCompLoop_mlipsActiveSet_eq_mlipsApprox hGApprox_meas (1 / 12) (1 / 2) 1 1 N ω]
    have hstep0 : mlmcLevelDiff (fun k ↦ failureIndicator (GApprox k)) 0 y₀ = 1 := by
      rw [mlmcLevelDiff_zero, failureIndicator_of_lt (by rw [hG0_val]; norm_num)]
    have hL : mlipsCompLoop (mlipsLine731Test GApprox (1 / 12) (1 / 2) 1) GApprox 1 N ω = 1 := by
      rw [mlipsCompLoop_def, mlipsCompLoopAux_succ_of_lt _ _ _ _ (by omega),
        mlipsCompLoopAux_succ_of_lt _ _ _ _ (by omega), mlipsCompLoopAux_zero,
        mlipsCompStep_def, mlipsCompStep_def]
      dsimp only [ω, N]
      rw [Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one, hstep0, hdiff]
      simp only [hnot731, ↓reduceIte]
      norm_num
    have hR : mlipsCompLoop (fun k y ↦ y ∈ mlipsActiveSet GApprox (1 / 12) (1 / 2) 1 k)
        GApprox 1 N ω = 0 := by
      rw [mlipsCompLoop_def, mlipsCompLoopAux_succ_of_lt _ _ _ _ (by omega),
        mlipsCompLoopAux_succ_of_lt _ _ _ _ (by omega), mlipsCompLoopAux_zero,
        mlipsCompStep_def, mlipsCompStep_def]
      dsimp only [ω, N]
      rw [Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one, hstep0, hdiff]
      simp only [show y₀ ∈ mlipsActiveSet GApprox (1 / 12) (1 / 2) 1 0 from hy₀_mem, ↓reduceIte]
      norm_num
    rw [hL, hR]; norm_num
  exact ⟨happrox, hreg, hband, hy₀_mem, by rw [hdiff]; norm_num, hnot731, hloop_ne⟩

end EstimatorAndLoop

/-! ### 2. Pairwise Doeblin minorization and repaired Feynman–Kac particle bound -/

section MinorizationAndParticleL2

/-- Pairwise Doeblin minorization and subset accessibility on active sets
$\{A_p\}_{p \in \mathbb{N}}$ (Assumption 18 in `arXiv:2608.27275v1`, 0-indexed so `M p` moves out of
`A p` with `M p`-mass on `A (p + 1)`): there exists $c \in (0, 1)$ such that
$M_p(x, B) \ge c\,M_p(y, B)$ for all $x, y \in A_p$ and measurable $B \subseteq \mathcal{P}$,
and $M_p(x, A_{p + 1}) > 0$ for all $x \in A_p$. -/
def IsPairwiseMinorizedOnActiveSets {P : Type*} [MeasurableSpace P]
    (M : ℕ → Kernel P P) (A : ℕ → Set P) (c : ℝ) : Prop :=
  0 < c ∧ c < 1 ∧
    (∀ p : ℕ, ∀ x ∈ A p, ∀ y ∈ A p, ∀ B : Set P, MeasurableSet B →
      ENNReal.ofReal c * M p y B ≤ M p x B) ∧
    (∀ p : ℕ, ∀ x ∈ A p, 0 < M p x (A (p + 1)))

lemma isPairwiseMinorizedOnActiveSets_def {P : Type*} [MeasurableSpace P]
    (M : ℕ → Kernel P P) (A : ℕ → Set P) (c : ℝ) :
    IsPairwiseMinorizedOnActiveSets M A c = (0 < c ∧ c < 1 ∧
      (∀ p : ℕ, ∀ x ∈ A p, ∀ y ∈ A p, ∀ B : Set P, MeasurableSet B →
        ENNReal.ofReal c * M p y B ≤ M p x B) ∧
      (∀ p : ℕ, ∀ x ∈ A p, 0 < M p x (A (p + 1)))) := by rfl

@[grind =]
lemma isPairwiseMinorizedOnActiveSets_iff {P : Type*} [MeasurableSpace P]
    {M : ℕ → Kernel P P} {A : ℕ → Set P} {c : ℝ} :
    IsPairwiseMinorizedOnActiveSets M A c ↔ 0 < c ∧ c < 1 ∧
      (∀ p : ℕ, ∀ x ∈ A p, ∀ y ∈ A p, ∀ B : Set P, MeasurableSet B →
        ENNReal.ofReal c * M p y B ≤ M p x B) ∧
      (∀ p : ℕ, ∀ x ∈ A p, 0 < M p x (A (p + 1))) := Iff.rfl

/-- Bridge from `exists_minorized_subsetResample_mlipsFamily` to `IsPairwiseMinorizedOnActiveSets`:
subset accept–reject kernels driven by `subsetCondResampleKernel` satisfy
`IsPairwiseMinorizedOnActiveSets` for every $c \in (0, 1)$. -/
theorem exists_isPairwiseMinorized_subsetResample_mlipsFamily {P : Type*} [MeasurableSpace P]
    {μ : Measure P} [IsProbabilityMeasure μ] {G : P → ℝ} {GApprox : ℕ → P → ℝ}
    (hGApprox : ∀ ℓ : ℕ, Measurable (GApprox ℓ)) {CG α q ε₀ : ℝ}
    (happrox : HasQoIApproxRate G GApprox CG α q)
    (hreg : HasTwoSidedThresholdRegularity μ G ε₀ CG) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    let A : ℕ → Set P := mlipsActiveSet GApprox CG α q
    let M : ℕ → Kernel P P :=
      fun p ↦ subsetAcceptRejectKernel (subsetCondResampleKernel μ (A p)) (A p)
    (∀ p : ℕ, IsMarkovKernel (M p)) ∧
      (∀ p : ℕ, Kernel.Invariant (M p) μ) ∧
      (∀ p : ℕ, M p ∘ₘ μ.restrict (A p) = μ.restrict (A p)) ∧
      IsPairwiseMinorizedOnActiveSets M A c := by
  dsimp only
  let A : ℕ → Set P := mlipsActiveSet GApprox CG α q
  let Mtilde : ℕ → Kernel P P := fun p ↦ subsetCondResampleKernel μ (A p)
  let M : ℕ → Kernel P P := fun p ↦ subsetAcceptRejectKernel (Mtilde p) (A p)
  obtain ⟨_, hMt_markov, hMt_rev, hM_inv, _, hmin, hpos⟩ :=
    exists_minorized_subsetResample_mlipsFamily hGApprox happrox hreg
  have hM_markov : ∀ p : ℕ, IsMarkovKernel (M p) := fun p ↦
    have := hMt_markov p
    isMarkovKernel_subsetAcceptRejectKernel (Mtilde p) (measurableSet_mlipsActiveSet (hGApprox p))
  have hM_res : ∀ p : ℕ, M p ∘ₘ μ.restrict (A p) = μ.restrict (A p) := fun p ↦
    have := hMt_markov p
    invariant_subsetAcceptRejectKernel_restrict (measurableSet_mlipsActiveSet (hGApprox p))
      (hMt_rev p)
  exact ⟨hM_markov, hM_inv, hM_res, hc0, hc1,
    fun p x hx y hy B _ ↦ hmin p c ⟨hc0, hc1⟩ x hx y hy B, hpos⟩

private lemma kernelMarkovOp_le_of_smul_le {P : Type*} [MeasurableSpace P] {ν₁ ν₂ : Measure P}
    [IsProbabilityMeasure ν₂] {c : ℝ} (hc0 : 0 ≤ c)
    (hle : ∀ B : Set P, MeasurableSet B → ENNReal.ofReal c * ν₁ B ≤ ν₂ B)
    {h : P → ℝ} (hh : IsBoundedMeasurable h) (hh_nonneg : ∀ x : P, 0 ≤ h x) :
    c * ∫ z, h z ∂ν₁ ≤ ∫ z, h z ∂ν₂ := by
  have hmeas_le : ENNReal.ofReal c • ν₁ ≤ ν₂ := Measure.le_iff.mpr fun B hB ↦ hle B hB
  have hlint : ∫⁻ z, ENNReal.ofReal (h z) ∂(ENNReal.ofReal c • ν₁) ≤
      ∫⁻ z, ENNReal.ofReal (h z) ∂ν₂ :=
    lintegral_mono' hmeas_le le_rfl
  rw [lintegral_smul_measure] at hlint
  have hint1 : ∫ z, h z ∂ν₁ = (∫⁻ z, ENNReal.ofReal (h z) ∂ν₁).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hh_nonneg)
      hh.measurable.aestronglyMeasurable
  have hint2 : ∫ z, h z ∂ν₂ = (∫⁻ z, ENNReal.ofReal (h z) ∂ν₂).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hh_nonneg)
      hh.measurable.aestronglyMeasurable
  have htop2 : ∫⁻ z, ENNReal.ofReal (h z) ∂ν₂ < ⊤ := by
    have hlt := ofReal_integral_eq_lintegral_ofReal (hh.integrable_finite : Integrable h ν₂)
      (Filter.Eventually.of_forall hh_nonneg)
    rw [← hlt]; exact ENNReal.ofReal_lt_top
  have hreal := ENNReal.toReal_mono htop2.ne hlint
  rwa [smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0, ← hint1, ← hint2] at hreal

private lemma measureReal_activeSet_pos_of_condSurvival {P : Type*} [MeasurableSpace P]
    {μ : Measure P} {A : ℕ → Set P} {qmin : ℝ} (hqmin0 : 0 < qmin)
    (hqmin_A0 : qmin ≤ μ.real (A 0))
    (hqmin_step : ∀ p : ℕ, qmin * μ.real (A p) ≤ μ.real (A (p + 1))) (p : ℕ) :
    0 < μ.real (A p) := by
  induction p with
  | zero => exact hqmin0.trans_le hqmin_A0
  | succ k ih => exact (mul_pos hqmin0 ih).trans_le (hqmin_step k)

/-- Backward potential ratio bound on indicator-potential Feynman–Kac flows under pairwise
Doeblin minorization `IsPairwiseMinorizedOnActiveSets` and uniform conditional survival
$q_{\min} > 0$: $\gamma_p(1)\,\|Q_{p, m}(1)\|_\infty \le (c q_{\min})^{-1} \gamma_m(1)$ for all
$p < m$. -/
theorem measureEval_mul_supNorm_feynmanKacBackwardPotentialOp_le {P : Type*} [MeasurableSpace P]
    {μ : Measure P} [IsProbabilityMeasure μ]
    {M : ℕ → Kernel P P} (hM : ∀ t : ℕ, IsMarkovKernel (M t))
    {A : ℕ → Set P} (hA_meas : ∀ t : ℕ, MeasurableSet (A t)) (hA_nest : ∀ t : ℕ, A (t + 1) ⊆ A t)
    (hM_inv : ∀ t : ℕ, M t ∘ₘ μ.restrict (A t) = μ.restrict (A t)) {c : ℝ}
    (hmin : IsPairwiseMinorizedOnActiveSets M A c) {qmin : ℝ} (hqmin0 : 0 < qmin)
    (hqmin_A0 : qmin ≤ μ.real (A 0))
    (hqmin_step : ∀ p : ℕ, qmin * μ.real (A p) ≤ μ.real (A (p + 1)))
    {p m : ℕ} (hpm : p < m) :
    let GPot : ℕ → P → ℝ := fun k ↦ (A k).indicator 1
    measureEval (feynmanKacUnnormFlow μ M GPot p) (fun _ ↦ 1) *
        supNorm (feynmanKacBackwardPotentialOp M GPot p m (fun _ ↦ 1)) ≤
      (c * qmin)⁻¹ * measureEval (feynmanKacUnnormFlow μ M GPot m) (fun _ ↦ 1) := by
  dsimp only
  let GPot : ℕ → P → ℝ := fun k ↦ (A k).indicator 1
  have hG_bm : ∀ t : ℕ, IsBoundedMeasurable (GPot t) :=
    fun t ↦ isBoundedMeasurable_indicator_one (hA_meas t)
  have hG_nonneg : ∀ (t : ℕ) (x : P), 0 ≤ GPot t x :=
    fun t x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  obtain ⟨hc0, _, hmin_ker, _⟩ := isPairwiseMinorizedOnActiveSets_iff.mp hmin
  let Qpm := feynmanKacBackwardPotentialOp M GPot p m (fun _ ↦ 1)
  have hQ_bm : IsBoundedMeasurable Qpm :=
    isBoundedMeasurable_feynmanKacBackwardPotentialOp hM hG_bm p m (isBoundedMeasurable_const 1)
  have hQ_nonneg : ∀ x : P, 0 ≤ Qpm x :=
    feynmanKacBackwardPotentialOp_nonneg hM hG_nonneg p m (fun _ ↦ zero_le_one)
  let Qnext := feynmanKacBackwardPotentialOp M GPot (p + 1) m (fun _ ↦ 1)
  have hQnext_bm : IsBoundedMeasurable Qnext :=
    isBoundedMeasurable_feynmanKacBackwardPotentialOp hM hG_bm (p + 1) m
      (isBoundedMeasurable_const 1)
  have hQnext_nonneg : ∀ x : P, 0 ≤ Qnext x :=
    feynmanKacBackwardPotentialOp_nonneg hM hG_nonneg (p + 1) m (fun _ ↦ zero_le_one)
  have hμAp_pos : 0 < μ.real (A p) :=
    measureReal_activeSet_pos_of_condSurvival hqmin0 hqmin_A0 hqmin_step p
  have hZm_eq : measureEval (feynmanKacUnnormFlow μ M GPot m) (fun _ ↦ 1) =
      measureEval (feynmanKacUnnormFlow μ M GPot p) Qpm :=
    (measureEval_unnormFlow_feynmanKacBackwardPotentialOp hM hG_bm hG_nonneg hpm.le
      (isBoundedMeasurable_const 1)).symm
  have hZm_nonneg : 0 ≤ measureEval (feynmanKacUnnormFlow μ M GPot m) (fun _ ↦ 1) :=
    measureEval_feynmanKacUnnormFlow_one_nonneg hM hG_bm hG_nonneg m
  have hAp_sub_cond : A p ⊆ condLevelSet A p := by
    cases p with
    | zero => rw [condLevelSet_zero]; exact Set.subset_univ _
    | succ k => rw [condLevelSet_succ]; exact hA_nest k
  have hZp_eq : measureEval (feynmanKacUnnormFlow μ M GPot p) (fun _ ↦ 1) =
      μ.real (condLevelSet A p) :=
    measureEval_feynmanKacUnnormFlow_indicator_one μ hA_meas hA_nest hM_inv p
  have hratio : μ.real (condLevelSet A p) ≤ qmin⁻¹ * μ.real (A p) := by
    rw [le_inv_mul_iff₀ hqmin0]
    cases p with
    | zero => rw [condLevelSet_zero, probReal_univ, mul_one]; exact hqmin_A0
    | succ k => rw [condLevelSet_succ]; exact hqmin_step k
  have hpt : ∀ x : P, |Qpm x| ≤ (c * μ.real (A p))⁻¹ *
      measureEval (feynmanKacUnnormFlow μ M GPot m) (fun _ ↦ 1) := fun x ↦ by
    rw [abs_of_nonneg (hQ_nonneg x)]
    by_cases hx : x ∈ A p
    · have hpair : ∀ y ∈ A p, c * Qpm x ≤ Qpm y := fun y hy ↦ by
        have hx1 : GPot p x = 1 := Set.indicator_of_mem hx _
        have hy1 : GPot p y = 1 := Set.indicator_of_mem hy _
        change c * feynmanKacBackwardPotentialOp M GPot p m (fun _ ↦ 1) x ≤
          feynmanKacBackwardPotentialOp M GPot p m (fun _ ↦ 1) y
        rw [feynmanKacBackwardPotentialOp_of_lt M GPot hpm]
        dsimp only
        rw [hx1, hy1, one_mul, one_mul, kernelMarkovOp_apply, kernelMarkovOp_apply]
        have := hM p
        exact kernelMarkovOp_le_of_smul_le hc0.le (fun B hB ↦ hmin_ker p y hy x hx B hB)
          hQnext_bm hQnext_nonneg
      have hint_Ap : Integrable Qpm (μ.restrict (A p)) := hQ_bm.integrable_finite
      have hint_cond : Integrable Qpm (μ.restrict (condLevelSet A p)) := hQ_bm.integrable_finite
      have hint_const : c * μ.real (A p) * Qpm x ≤ ∫ y in A p, Qpm y ∂μ := by
        have hconst_int : ∫ _ in A p, c * Qpm x ∂μ = c * μ.real (A p) * Qpm x := by
          rw [setIntegral_const, smul_eq_mul]; ring
        rw [← hconst_int]
        exact setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ (A p))) hint_Ap
          (hA_meas p) hpair
      have hmono_cond : ∫ y in A p, Qpm y ∂μ ≤ ∫ y in condLevelSet A p, Qpm y ∂μ :=
        setIntegral_mono_set hint_cond (Filter.Eventually.of_forall hQ_nonneg)
          hAp_sub_cond.eventuallySubset
      have hcond_eq : ∫ y in condLevelSet A p, Qpm y ∂μ =
          measureEval (feynmanKacUnnormFlow μ M GPot m) (fun _ ↦ 1) := by
        rw [hZm_eq, feynmanKacUnnormFlow_indicator_eq_restrict μ hA_meas hA_nest hM_inv p,
          measureEval_apply]
      have htot := hint_const.trans (hmono_cond.trans_eq hcond_eq)
      rw [mul_assoc, mul_comm (μ.real (A p)), ← mul_assoc] at htot
      exact (le_inv_mul_iff₀ (mul_pos hc0 hμAp_pos)).mpr (by linarith)
    · have hx0 : Qpm x = 0 := by
        change feynmanKacBackwardPotentialOp M GPot p m (fun _ ↦ 1) x = 0
        rw [feynmanKacBackwardPotentialOp_of_lt M GPot hpm]
        dsimp only [GPot]; rw [Set.indicator_of_notMem hx, zero_mul]
      rw [hx0]; positivity
  have hsup := supNorm_le_of_nonneg (by positivity) hpt
  rw [hZp_eq]
  calc μ.real (condLevelSet A p) * supNorm Qpm
      ≤ (qmin⁻¹ * μ.real (A p)) *
          ((c * μ.real (A p))⁻¹ * measureEval (feynmanKacUnnormFlow μ M GPot m) (fun _ ↦ 1)) :=
        mul_le_mul hratio hsup (supNorm_nonneg Qpm) (by positivity)
    _ = (c * qmin)⁻¹ * measureEval (feynmanKacUnnormFlow μ M GPot m) (fun _ ↦ 1) := by
        field_simp [hc0.ne', hqmin0.ne', hμAp_pos.ne']

/-- Repaired non-asymptotic $L^2$ / RMSE particle bound (Lemma 19 in
`arXiv:2608.27275v1`): assuming Markov transitions $M_p$ preserving $\mu|_{A_p}$, pairwise
Doeblin minorization `IsPairwiseMinorizedOnActiveSets M A c`, uniform conditional survival
$q_{\min} > 0$, nonincreasing positive sample sizes $N_0 \ge \dots \ge N_\ell \ge 1$, and linear
horizon threshold $\ell \le C_N N_\ell$, the particle RMSE satisfies
$\|\gamma_\ell^N(f) - \gamma_\ell(f)\|_{L^2} \le
(c q_{\min})^{-1} e^{(c q_{\min})^{-2} C_N / 2} N_\ell^{-1/2} (\ell + 1)^{1/2} \gamma_\ell(1)
\|f\|_\infty$. -/
theorem rmse_mlipsParticleUnnorm_le {P : Type*} [MeasurableSpace P] {μ : Measure P}
    [IsProbabilityMeasure μ] {M : ℕ → Kernel P P} (hM : ∀ t : ℕ, IsMarkovKernel (M t))
    {A : ℕ → Set P} (hA_meas : ∀ t : ℕ, MeasurableSet (A t)) (hA_nest : ∀ t : ℕ, A (t + 1) ⊆ A t)
    (hM_inv : ∀ t : ℕ, M t ∘ₘ μ.restrict (A t) = μ.restrict (A t)) {c : ℝ}
    (hmin : IsPairwiseMinorizedOnActiveSets M A c) {qmin : ℝ} (hqmin0 : 0 < qmin)
    (hqmin_A0 : qmin ≤ μ.real (A 0))
    (hqmin_step : ∀ p : ℕ, qmin * μ.real (A p) ≤ μ.real (A (p + 1)))
    {ℓ : ℕ} {N : ℕ → ℕ} (hN : ∀ p ≤ ℓ, 0 < N p)
    (hN_mono : ∀ p q : ℕ, p ≤ q → q ≤ ℓ → N q ≤ N p)
    {CN : ℝ} (hCN0 : 0 ≤ CN) (hℓN : (ℓ : ℝ) ≤ CN * (N ℓ : ℝ))
    {f : P → ℝ} (hf : IsBoundedMeasurable f) :
    let GPot : ℕ → P → ℝ := fun k ↦ (A k).indicator 1
    (∫ ω, |feynmanKacParticleUnnorm GPot ω (Fin.last ℓ) f -
        measureEval (feynmanKacUnnormFlow μ M GPot ℓ) f| ^ 2
      ∂feynmanKacParticleMeasure μ M GPot N ℓ) ^ ((1 : ℝ) / 2) ≤
      (c * qmin)⁻¹ * Real.exp (((c * qmin)⁻¹) ^ 2 * CN / 2) *
        (N ℓ : ℝ) ^ (-(1 : ℝ) / 2) * ((ℓ : ℝ) + 1) ^ ((1 : ℝ) / 2) *
        measureEval (feynmanKacUnnormFlow μ M GPot ℓ) (fun _ ↦ 1) * supNorm f := by
  dsimp only
  let GPot : ℕ → P → ℝ := fun k ↦ (A k).indicator 1
  obtain ⟨hc0, _, _, _⟩ := isPairwiseMinorizedOnActiveSets_iff.mp hmin
  have hA0_le1 : μ.real (A 0) ≤ 1 :=
    (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (Set.subset_univ _))).trans_eq
      probReal_univ
  have hcq_le1 : c * qmin ≤ 1 := by
    have : c * qmin ≤ 1 * 1 := mul_le_mul (isPairwiseMinorizedOnActiveSets_iff.mp hmin).2.1.le
      (hqmin_A0.trans hA0_le1) hqmin0.le zero_le_one
    linarith
  have hκ1 : 1 ≤ (c * qmin)⁻¹ := (one_le_inv₀ (mul_pos hc0 hqmin0)).mpr hcq_le1
  have hrmse := rmse_feynmanKacParticleUnnorm_le (η₀ := μ) (M := M) (G := GPot) (N := N) hM
    (fun t ↦ isBoundedMeasurable_indicator_one (hA_meas t))
    (fun t x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
    hN hN_mono (zero_le_one.trans hκ1) hCN0 hℓN
    (fun p m hpm _ ↦ measureEval_mul_supNorm_feynmanKacBackwardPotentialOp_le hM hA_meas hA_nest
      hM_inv hmin hqmin0 hqmin_A0 hqmin_step hpm) hf
  rwa [max_eq_left hκ1] at hrmse

private lemma symmetricUnitIntervalMeasure_abs_le_val {r : ℝ} (hr1 : r ≤ 1) :
    symmetricUnitIntervalMeasure {y : Set.Icc (-1 : ℝ) 1 | |y.1| ≤ r} = ENNReal.ofReal r := by
  rw [symmetricUnitIntervalMeasure_def, smul_apply, smul_eq_mul]
  have hemb : MeasurableEmbedding (Subtype.val : Set.Icc (-1 : ℝ) 1 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  rw [hemb.comap_apply]
  have himg : (Subtype.val '' {y : Set.Icc (-1 : ℝ) 1 | |y.1| ≤ r}) = Set.Icc (-r) r := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; exact abs_le.mp hy
    · rintro ⟨h1, h2⟩; exact ⟨⟨x, by linarith, by linarith⟩, abs_le.mpr ⟨h1, h2⟩, rfl⟩
  have hsub : Set.Icc (-r) r ⊆ Set.Icc (-1 : ℝ) 1 :=
    fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [himg, Measure.restrict_apply measurableSet_Icc, inter_eq_self_of_subset_left hsub,
    Real.volume_Icc, show r - -r = 2 * r by ring, ENNReal.ofReal_mul zero_le_two,
    ENNReal.ofReal_ofNat, ENNReal.inv_mul_cancel_left (by norm_num) (by norm_num)]

private lemma sq_le_two_pow_of_four_le {m : ℕ} (hm : 4 ≤ m) : (m : ℝ) ^ 2 ≤ (2 : ℝ) ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 3 ≤ k)
    have hexp : ((k + 1 : ℕ) : ℝ) ^ 2 = (k : ℝ) ^ 2 + 2 * (k : ℝ) + 1 := by push_cast; ring
    have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := pow_succ' 2 k
    nlinarith

/-- Counterexample refuting the literal formulation of Lemma 19 (`arXiv:2608.27275v1`,
lines 787--802) at unit sample size $N_p \equiv 1$: on `Set.Icc (-1 : ℝ) 1` with
`symmetricUnitIntervalMeasure`, $G(y) = G_\ell(y) = y$, and minorized subset-resampling kernels,
all multilevel, two-sided regularity, and pairwise minorization hypotheses hold, yet no constant
$C > 0$ independent of $\ell$ bounds the RMSE at $N_p \equiv 1$ and $f \equiv 1$. -/
theorem symmetricUnitInterval_lemConvSimp_unitSample_counterexample :
    let P := Set.Icc (-1 : ℝ) 1
    let μ := symmetricUnitIntervalMeasure
    let G : P → ℝ := Subtype.val
    let GApprox : ℕ → P → ℝ := fun _ y ↦ y.1
    let A : ℕ → Set P := mlipsActiveSet GApprox (1 / 12) (1 / 2) 1
    let GPot : ℕ → P → ℝ := fun k ↦ (A k).indicator 1
    let M : ℕ → Kernel P P :=
      fun p ↦ subsetAcceptRejectKernel (subsetCondResampleKernel μ (A p)) (A p)
    let N : ℕ → ℕ := fun _ ↦ 1
    HasMultilevelApproxAndWork G GApprox (fun ℓ ↦ (2 : ℝ) ^ ℓ) (1 / 12) (1 / 2) 1 1 ∧
      HasTwoSidedThresholdRegularity μ G 1 (1 / 12) ∧
      (∀ p : ℕ, IsMarkovKernel (M p)) ∧
      (∀ p : ℕ, Kernel.Invariant (M p) μ) ∧
      (∀ p : ℕ, M p ∘ₘ μ.restrict (A p) = μ.restrict (A p)) ∧
      IsPairwiseMinorizedOnActiveSets M A (1 / 2) ∧
      (∀ p : ℕ, 0 < N p) ∧ Antitone N ∧
      ¬ ∃ C : ℝ, ∀ (ℓ : ℕ) (f : P → ℝ), IsBoundedMeasurable f →
          (∫ ω, |feynmanKacParticleUnnorm GPot ω (Fin.last ℓ) f -
              measureEval (feynmanKacUnnormFlow μ M GPot ℓ) f| ^ 2
            ∂feynmanKacParticleMeasure μ M GPot N ℓ) ^ ((1 : ℝ) / 2) ≤
            C * (N ℓ : ℝ) ^ (-(1 : ℝ) / 2) * ((ℓ : ℝ) + 1) ^ ((1 : ℝ) / 2) *
              measureEval (feynmanKacUnnormFlow μ M GPot ℓ) (fun _ ↦ 1) * supNorm f := by
  dsimp only
  let P := Set.Icc (-1 : ℝ) 1
  let μ := symmetricUnitIntervalMeasure
  let G : P → ℝ := Subtype.val
  let GApprox : ℕ → P → ℝ := fun _ y ↦ y.1
  let A : ℕ → Set P := mlipsActiveSet GApprox (1 / 12) (1 / 2) 1
  let GPot : ℕ → P → ℝ := fun k ↦ (A k).indicator 1
  let M : ℕ → Kernel P P :=
    fun p ↦ subsetAcceptRejectKernel (subsetCondResampleKernel μ (A p)) (A p)
  let N : ℕ → ℕ := fun _ ↦ 1
  have hGApprox_meas : ∀ ℓ : ℕ, Measurable (GApprox ℓ) := fun _ ↦ measurable_subtype_coe
  have happrox : HasQoIApproxRate G GApprox (1 / 12) (1 / 2) 1 := by
    rw [hasQoIApproxRate_iff]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun ℓ y ↦ ?_⟩
    simp only [G, GApprox, sub_self, abs_zero]; positivity
  have hmw : HasMultilevelApproxAndWork G GApprox (fun ℓ ↦ (2 : ℝ) ^ ℓ) (1 / 12) (1 / 2) 1 1 := by
    rw [hasMultilevelApproxAndWork_iff, hasLevelWorkBound_iff]
    refine ⟨happrox, fun ℓ ↦ by positivity, pow_right_mono₀ (by norm_num : (1 : ℝ) ≤ 2),
      by norm_num, 1, zero_lt_one, fun ℓ ↦ by
        rw [one_mul, one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two,
          show -(-1 * (ℓ : ℝ)) = (ℓ : ℝ) by ring, Real.rpow_natCast]⟩
  have hIoo_eq : ∀ ε : ℝ, 0 < ε → ε < 1 →
      μ.real {z : P | G z ∈ Set.Ioo (-ε) ε} = ε := fun ε hε0 hε1 ↦ by
    dsimp only [μ]
    rw [Measure.real, symmetricUnitIntervalMeasure_def, smul_apply, smul_eq_mul]
    have hemb : MeasurableEmbedding (Subtype.val : Set.Icc (-1 : ℝ) 1 → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_Icc
    rw [hemb.comap_apply]
    have himg : (Subtype.val '' {y : P | G y ∈ Set.Ioo (-ε) ε}) = Set.Ioo (-ε) ε := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · rintro ⟨h1, h2⟩; exact ⟨⟨x, by linarith, by linarith⟩, ⟨h1, h2⟩, rfl⟩
    have hsub : Set.Ioo (-ε) ε ⊆ Set.Icc (-1 : ℝ) 1 :=
      fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [himg, Measure.restrict_apply measurableSet_Ioo, inter_eq_self_of_subset_left hsub,
      Real.volume_Ioo, show ε - -ε = 2 * ε by ring, ENNReal.ofReal_mul zero_le_two,
      ENNReal.ofReal_ofNat, ENNReal.inv_mul_cancel_left (by norm_num) (by norm_num),
      ENNReal.toReal_ofReal hε0.le]
  have hreg2 : HasTwoSidedThresholdRegularity μ G 1 (1 / 12) := by
    rw [hasTwoSidedThresholdRegularity_iff, hasThresholdRegularity_iff]
    refine ⟨⟨zero_lt_one, by norm_num, 1, zero_lt_one, fun ε hε0 hε1 ↦ by
        rw [one_mul, hIoo_eq ε hε0 hε1]⟩,
      1, zero_lt_one, fun ε hε0 hε1 ↦ by rw [one_mul, hIoo_eq ε hε0 hε1]⟩
  obtain ⟨hM_markov, hM_inv, hM_res, hmin⟩ :=
    exists_isPairwiseMinorized_subsetResample_mlipsFamily hGApprox_meas happrox hreg2
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨hmw, hreg2, hM_markov, hM_inv, hM_res, hmin, fun _ ↦ zero_lt_one, fun _ _ _ ↦ le_rfl, ?_⟩
  rintro ⟨C, hbound⟩
  have hA_meas : ∀ k : ℕ, MeasurableSet (A k) :=
    fun k ↦ measurableSet_mlipsActiveSet (hGApprox_meas k)
  have hA_nest : ∀ k : ℕ, A (k + 1) ⊆ A k := mlipsActiveSet_succ_subset happrox
  have hA_eq : ∀ k : ℕ, A k = {y : P | |y.1| ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k} := fun k ↦ by
    change mlipsActiveSet GApprox (1 / 12) (1 / 2) 1 k = _
    rw [mlipsActiveSet_eq_closed_band GApprox (1 / 12) (by norm_num) (by norm_num) (by norm_num) k,
      one_mul, Real.rpow_natCast]
    ext y; simp only [Set.mem_ofPred_eq, GApprox]; constructor <;> intro h <;> linarith
  have hμAk : ∀ k : ℕ, μ.real (A k) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := fun k ↦ by
    have hle1 : (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k ≤ 1 := by
      have hp : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    rw [Measure.real, hA_eq k, symmetricUnitIntervalMeasure_abs_le_val hle1,
      ENNReal.toReal_ofReal (by positivity)]
  let m : ℕ := max 4 (⌈4 * C ^ 2⌉₊ + 1)
  have hm4 : 4 ≤ m := le_max_left 4 _
  have hm_big : 4 * C ^ 2 < (m : ℝ) := by
    have hm_ge : ⌈4 * C ^ 2⌉₊ + 1 ≤ m := le_max_right 4 _
    have h1 : 4 * C ^ 2 ≤ (⌈4 * C ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈4 * C ^ 2⌉₊ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm_ge
    linarith
  have hbound_m := hbound m (fun _ ↦ (1 : ℝ)) (isBoundedMeasurable_const 1)
  have hG_bm : ∀ t : ℕ, IsBoundedMeasurable (GPot t) :=
    fun t ↦ isBoundedMeasurable_indicator_one (hA_meas t)
  have hG_meas : ∀ t : ℕ, Measurable (GPot t) := fun t ↦ (hG_bm t).measurable
  have hG_nonneg : ∀ (t : ℕ) (x : P), 0 ≤ GPot t x :=
    fun t x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hprob := isProbabilityMeasure_feynmanKacParticleMeasure (η₀ := μ) (N := N)
    hM_markov hG_meas hG_nonneg m
  let zm := measureEval (feynmanKacUnnormFlow μ M GPot m) (fun _ ↦ 1)
  have hzm_eq : zm = (1 / 2 : ℝ) ^ (m + 1) := by
    dsimp only [zm]
    change measureEval (feynmanKacUnnormFlow μ M GPot m) 1 = _
    rw [measureEval_feynmanKacUnnormFlow_indicator_one μ hA_meas hA_nest hM_res m,
      condLevelSet_of_pos A (by omega : 0 < m), hμAk (m - 1)]
    rw [show (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (m - 1) = (1 / 2 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (m - 1) by
      norm_num, ← pow_add, show 2 + (m - 1) = m + 1 by omega]
  have hzm_pos : 0 < zm := by rw [hzm_eq]; positivity
  have hzm_le : zm ≤ 1 / 4 := by
    rw [hzm_eq]
    have h5 : 5 ≤ m + 1 := by omega
    calc (1 / 2 : ℝ) ^ (m + 1) ≤ (1 / 2 : ℝ) ^ 5 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) h5
      _ ≤ 1 / 4 := by norm_num
  have hZ_idem : ∀ ω : FeynmanKacParticleTraj (fun _ : ℕ ↦ P) N m,
      (feynmanKacParticleUnnorm GPot ω (Fin.last m) (fun _ ↦ 1)) ^ 2 =
        feynmanKacParticleUnnorm GPot ω (Fin.last m) (fun _ ↦ 1) := fun ω ↦ by
    have : Nonempty (Fin (N (Fin.last m).1)) := ⟨0⟩
    have hprob_emp : IsProbabilityMeasure (feynmanKacParticleEmpMeasure ω (Fin.last m)) := by
      rw [feynmanKacParticleEmpMeasure_apply]; infer_instance
    have h1 : measureEval (feynmanKacParticleEmpMeasure ω (Fin.last m)) (fun _ ↦ (1 : ℝ)) = 1 :=
      measureEval_const _ 1
    rw [feynmanKacParticleUnnorm_apply, h1, one_mul, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [feynmanKacParticleEmpMeasure_apply, measureEval_empiricalFiniteMeasure (hG_meas p.1)]
    dsimp only [N]
    rw [Fin.sum_univ_one]
    simp only [Nat.cast_one, inv_one, one_mul, GPot]
    by_cases hmem : ω ⟨p.1, p.2.trans (Fin.last m).2⟩ 0 ∈ A p.1 <;> simp [hmem]
  have hunb : ∫ ω, feynmanKacParticleUnnorm GPot ω (Fin.last m) (fun _ ↦ 1)
      ∂feynmanKacParticleMeasure μ M GPot N m = zm :=
    integral_feynmanKacParticleUnnorm_eq hM_markov hG_bm hG_nonneg (fun _ _ ↦ zero_lt_one)
      (isBoundedMeasurable_const 1)
  have hbm1 := isBoundedMeasurable_feynmanKacParticleUnnorm (N := N) hG_bm (Fin.last m)
    (isBoundedMeasurable_const (1 : ℝ))
  have hvar_eq : ∫ ω, |feynmanKacParticleUnnorm GPot ω (Fin.last m) (fun _ ↦ 1) - zm| ^ 2
      ∂feynmanKacParticleMeasure μ M GPot N m = zm * (1 - zm) := by
    simp_rw [sq_abs]
    have hZ2 : Integrable (fun ω ↦ (feynmanKacParticleUnnorm GPot ω (Fin.last m) (fun _ ↦ 1)) ^ 2)
        (feynmanKacParticleMeasure μ M GPot N m) := (hbm1.pow 2).integrable_finite
    have hZc : Integrable (fun ω ↦ 2 * zm *
        feynmanKacParticleUnnorm GPot ω (Fin.last m) (fun _ ↦ 1))
        (feynmanKacParticleMeasure μ M GPot N m) := (hbm1.const_mul (2 * zm)).integrable_finite
    have hZsub : Integrable (fun ω ↦
        (feynmanKacParticleUnnorm GPot ω (Fin.last m) (fun _ ↦ 1)) ^ 2 -
          2 * zm * feynmanKacParticleUnnorm GPot ω (Fin.last m) (fun _ ↦ 1))
        (feynmanKacParticleMeasure μ M GPot N m) := hZ2.sub hZc
    have hexp : (fun ω : FeynmanKacParticleTraj (fun _ : ℕ ↦ P) N m ↦
        (feynmanKacParticleUnnorm GPot ω (Fin.last m) (fun _ ↦ 1) - zm) ^ 2) =
        fun ω ↦ ((feynmanKacParticleUnnorm GPot ω (Fin.last m) (fun _ ↦ 1)) ^ 2 -
          2 * zm * feynmanKacParticleUnnorm GPot ω (Fin.last m) (fun _ ↦ 1)) + zm ^ 2 := by
      ext ω; ring
    rw [hexp, integral_add hZsub (integrable_const _), integral_sub hZ2 hZc, integral_const_mul,
      integral_const, probReal_univ, one_smul,
      integral_congr_ae (Filter.Eventually.of_forall hZ_idem), hunb]
    ring
  have hsup1 : supNorm (fun _ : P ↦ (1 : ℝ)) = 1 := by
    have : Nonempty P := ⟨⟨0, by constructor <;> norm_num⟩⟩
    rw [supNorm_const]; norm_num
  have hN1 : (N m : ℝ) ^ (-(1 : ℝ) / 2) = 1 := by simp [N]
  rw [hvar_eq, hN1, mul_one, hsup1, mul_one] at hbound_m
  have hsq_le : ((zm * (1 - zm)) ^ ((1 : ℝ) / 2)) ^ (2 : ℝ) ≤
      (C * ((m : ℝ) + 1) ^ ((1 : ℝ) / 2) * zm) ^ (2 : ℝ) :=
    Real.rpow_le_rpow (Real.rpow_nonneg (mul_nonneg hzm_pos.le (by linarith)) _) hbound_m
      (by norm_num)
  have hLHS : ((zm * (1 - zm)) ^ ((1 : ℝ) / 2)) ^ (2 : ℝ) = zm * (1 - zm) := by
    rw [← Real.rpow_mul (mul_nonneg hzm_pos.le (by linarith))]; norm_num
  have hRHS : (C * ((m : ℝ) + 1) ^ ((1 : ℝ) / 2) * zm) ^ (2 : ℝ) =
      C ^ 2 * ((m : ℝ) + 1) * zm ^ 2 := by
    rw [Real.rpow_two, mul_pow, mul_pow,
      ← Real.rpow_natCast (((m : ℝ) + 1) ^ ((1 : ℝ) / 2)) 2,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]
    norm_num
  rw [hLHS, hRHS] at hsq_le
  have hdiv : 1 - zm ≤ C ^ 2 * ((m : ℝ) + 1) * zm := by
    have hzm2 : zm * (1 - zm) ≤ zm * (C ^ 2 * ((m : ℝ) + 1) * zm) := by linarith
    exact le_of_mul_le_mul_left hzm2 hzm_pos
  have hgeom : ((m : ℝ) + 1) * zm ≤ 1 / (m : ℝ) := by
    have hm_pos : (0 : ℝ) < m := by positivity
    have hm1_le : (m : ℝ) + 1 ≤ 2 * (m : ℝ) := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      linarith
    have h2pow : (m : ℝ) ^ 2 ≤ (2 : ℝ) ^ m := sq_le_two_pow_of_four_le hm4
    have hinv_pow : (1 / 2 : ℝ) ^ (m + 1) ≤ (2 * (m : ℝ) ^ 2)⁻¹ := by
      rw [one_div, inv_pow, pow_succ, inv_le_inv₀
        (mul_pos (pow_pos (zero_lt_two : (0 : ℝ) < 2) m) zero_lt_two) (by positivity)]
      linarith
    rw [hzm_eq]
    calc ((m : ℝ) + 1) * (1 / 2 : ℝ) ^ (m + 1)
        ≤ (2 * (m : ℝ)) * (2 * (m : ℝ) ^ 2)⁻¹ :=
          mul_le_mul hm1_le hinv_pow (by positivity) (by positivity)
      _ = 1 / (m : ℝ) := by field_simp [hm_pos.ne']
  have hcontra : (3 / 4 : ℝ) ≤ C ^ 2 * (1 / (m : ℝ)) := by
    calc (3 / 4 : ℝ) ≤ 1 - zm := by linarith
      _ ≤ C ^ 2 * ((m : ℝ) + 1) * zm := hdiv
      _ = C ^ 2 * (((m : ℝ) + 1) * zm) := by ring
      _ ≤ C ^ 2 * (1 / (m : ℝ)) := mul_le_mul_of_nonneg_left hgeom (sq_nonneg C)
  have hm_pos : (0 : ℝ) < m := by positivity
  have hlt_quarter : C ^ 2 * (1 / (m : ℝ)) < 1 / 4 := by
    rw [mul_one_div, div_lt_iff₀ hm_pos]
    linarith
  linarith

end MinorizationAndParticleL2

/-! ### 3. Finite-horizon MLIPS bias--variance decomposition -/

section MLIPSErrorDecomposition

private lemma lpNorm_two_real_eq_rpow {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {g : Ω → ℝ}
    (hg : AEStronglyMeasurable g ν) :
    lpNorm g 2 ν = (∫ ω, |g ω| ^ 2 ∂ν) ^ ((1 : ℝ) / 2) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top hg]
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2, one_div]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, Real.rpow_two]

/-- Multilevel bias--variance decomposition for `mlipsApprox` (`arXiv:2608.27275v1`,
 proof lines 831--848): under `HasQoIApproxRate`, `HasThresholdRegularity`,
Markov kernels $M_t$ preserving $\mu|_{A_t}$, `IsPairwiseMinorizedOnActiveSets`, uniform
conditional survival $q_{\min} > 0$, nonincreasing positive sample sizes
$N_0 \ge \dots \ge N_L \ge 1$, and $p \le C_N N_p$ ($0 \le p \le L$), there exist constants
$C_{\mathrm{bias}}, C_{\mathrm{part}} > 0$ independent of $L$ and $N$ such that the MLIPS
root-mean-squared error is bounded by
$C_{\mathrm{bias}} \alpha^{q L} + C_{\mathrm{part}} \sum_{\ell = 0}^L N_\ell^{-1/2}
(\ell + 1)^{1/2} \alpha^{q \ell}$. -/
theorem rmse_mlipsApprox_le_of_feynmanKac {P : Type*} [MeasurableSpace P] {μ : Measure P}
    [IsProbabilityMeasure μ] {G : P → ℝ} (hG : Measurable G) {GApprox : ℕ → P → ℝ}
    (hGApprox : ∀ k : ℕ, Measurable (GApprox k)) {CG α q ε₀ : ℝ}
    (happrox : HasQoIApproxRate G GApprox CG α q) (hreg : HasThresholdRegularity μ G ε₀ CG)
    {M : ℕ → Kernel P P} (hM : ∀ t : ℕ, IsMarkovKernel (M t))
    (hM_inv : ∀ t : ℕ,
      M t ∘ₘ μ.restrict (mlipsActiveSet GApprox CG α q t) =
        μ.restrict (mlipsActiveSet GApprox CG α q t))
    {c : ℝ} (hmin : IsPairwiseMinorizedOnActiveSets M (mlipsActiveSet GApprox CG α q) c)
    {qmin : ℝ} (hqmin0 : 0 < qmin)
    (hqmin_A0 : qmin ≤ μ.real (mlipsActiveSet GApprox CG α q 0))
    (hqmin_step : ∀ p : ℕ,
      qmin * μ.real (mlipsActiveSet GApprox CG α q p) ≤
        μ.real (mlipsActiveSet GApprox CG α q (p + 1)))
    {CN : ℝ} (hCN0 : 0 ≤ CN) :
    ∃ Cbias Cpart : ℝ, 0 < Cbias ∧ 0 < Cpart ∧
      ∀ {L : ℕ} {N : ℕ → ℕ}, (∀ p ≤ L, 0 < N p) →
        (∀ p q : ℕ, p ≤ q → q ≤ L → N q ≤ N p) →
        (∀ ℓ ≤ L, (ℓ : ℝ) ≤ CN * (N ℓ : ℝ)) →
        (∫ ω, |(∫ y, failureIndicator G y ∂μ) -
            mlipsApprox (mlipsActiveSet GApprox CG α q) GApprox L N ω| ^ 2
          ∂feynmanKacParticleMeasure μ M
            (fun k ↦ (mlipsActiveSet GApprox CG α q k).indicator 1) N L) ^ ((1 : ℝ) / 2) ≤
          Cbias * α ^ (q * (L : ℝ)) +
            Cpart * ∑ ℓ ∈ Finset.range (L + 1),
              (N ℓ : ℝ) ^ (-(1 : ℝ) / 2) * ((ℓ : ℝ) + 1) ^ ((1 : ℝ) / 2) * α ^ (q * (ℓ : ℝ)) := by
  let A : ℕ → Set P := mlipsActiveSet GApprox CG α q
  let GPot : ℕ → P → ℝ := fun k ↦ (A k).indicator 1
  obtain ⟨_, hα0, _, _, _⟩ := hasQoIApproxRate_iff.mp happrox
  obtain ⟨hc0, _, _, _⟩ := isPairwiseMinorizedOnActiveSets_iff.mp hmin
  obtain ⟨Cbias, hCbias_pos, _, _, hbias_l2⟩ :=
    exists_failureIndicator_bias_and_l2_bound hG hGApprox happrox hreg
  obtain ⟨CA, hCA_pos, hCA⟩ := exists_measureReal_mlipsActiveSet_le happrox hreg
  let Cγ : ℝ := max 1 (CA * α ^ (-q))
  let Cpart : ℝ := (c * qmin)⁻¹ * Real.exp (((c * qmin)⁻¹) ^ 2 * CN / 2) * Cγ
  have hCγ_pos : 0 < Cγ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hCpart_pos : 0 < Cpart := by dsimp [Cpart]; positivity
  refine ⟨Cbias, Cpart, hCbias_pos, hCpart_pos, fun {L N} hN hN_mono hLN ↦ ?_⟩
  have hA_meas : ∀ t : ℕ, MeasurableSet (A t) := fun t ↦ measurableSet_mlipsActiveSet (hGApprox t)
  have hA_nest : ∀ t : ℕ, A (t + 1) ⊆ A t := mlipsActiveSet_succ_subset happrox
  have hG_bm : ∀ t : ℕ, IsBoundedMeasurable (GPot t) :=
    fun t ↦ isBoundedMeasurable_indicator_one (hA_meas t)
  have hG_meas : ∀ t : ℕ, Measurable (GPot t) := fun t ↦ (hG_bm t).measurable
  have hG_nonneg : ∀ (t : ℕ) (x : P), 0 ≤ GPot t x :=
    fun t x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  let νL := feynmanKacParticleMeasure μ M GPot N L
  have : IsProbabilityMeasure νL :=
    isProbabilityMeasure_feynmanKacParticleMeasure hM hG_meas hG_nonneg L
  let fℓ : ℕ → P → ℝ := fun ℓ ↦ mlmcLevelDiff (fun k ↦ failureIndicator (GApprox k)) ℓ
  let u : FeynmanKacParticleTraj (fun _ : ℕ ↦ P) N L → ℝ :=
    fun _ ↦ (∫ y, failureIndicator G y ∂μ) - ∫ y, failureIndicator (GApprox L) y ∂μ
  let e : Fin (L + 1) → FeynmanKacParticleTraj (fun _ : ℕ ↦ P) N L → ℝ := fun ℓ ω ↦
    measureEval (feynmanKacUnnormFlow μ M GPot ℓ.1) (fℓ ℓ.1) -
      feynmanKacParticleUnnorm GPot ω ℓ (fℓ ℓ.1)
  have hu : MemLp u 2 νL := memLp_const _
  have he_bm : ∀ ℓ : Fin (L + 1), IsBoundedMeasurable (e ℓ) := fun ℓ ↦
    (isBoundedMeasurable_const _).sub
      (isBoundedMeasurable_feynmanKacParticleUnnorm (N := N) hG_bm ℓ
        (isBoundedMeasurable_mlmcLevelDiff_failureIndicator hGApprox ℓ.1))
  have he_mem : ∀ ℓ ∈ (Finset.univ : Finset (Fin (L + 1))), MemLp (e ℓ) 2 νL := fun ℓ _ ↦ by
    rcases (he_bm ℓ).exists_abs_le with ⟨B, hB⟩
    exact MemLp.of_bound (he_bm ℓ).measurable.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hB ω)
  have hsum_mean : ∑ ℓ : Fin (L + 1), measureEval (feynmanKacUnnormFlow μ M GPot ℓ.1) (fℓ ℓ.1) =
      ∫ y, failureIndicator (GApprox L) y ∂μ := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ measureEval (feynmanKacUnnormFlow μ M GPot k) (fℓ k))
      (L + 1)]
    exact sum_measureEval_feynmanKacUnnormFlow_mlmcLevelDiff_eq hGApprox happrox hM_inv L
  have hdecomp : (fun ω ↦ (∫ y, failureIndicator G y ∂μ) - mlipsApprox A GApprox L N ω) =
      u + ∑ ℓ : Fin (L + 1), e ℓ := by
    ext ω
    simp only [u, e, mlipsApprox_apply, Pi.add_apply, Finset.sum_apply, Finset.sum_sub_distrib,
      hsum_mean]
    ring
  have hsum_mem : MemLp (∑ ℓ : Fin (L + 1), e ℓ) 2 νL := memLp_finsetSum' Finset.univ he_mem
  have hu_norm : lpNorm u 2 νL ≤ Cbias * α ^ (q * (L : ℝ)) := by
    rw [lpNorm_two_real_eq_rpow hu.aestronglyMeasurable]
    simp only [u, integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (abs_nonneg _)]
    exact (hbias_l2 L).1
  have hflow_bound : ∀ ℓ : ℕ,
      measureEval (feynmanKacUnnormFlow μ M GPot ℓ) (fun _ ↦ 1) ≤ Cγ * α ^ (q * (ℓ : ℝ)) := by
    intro ℓ
    change measureEval (feynmanKacUnnormFlow μ M GPot ℓ) 1 ≤ _
    rw [measureEval_feynmanKacUnnormFlow_indicator_one μ hA_meas hA_nest hM_inv ℓ]
    cases ℓ with
    | zero =>
      simp only [condLevelSet_zero, probReal_univ, Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one]
      exact le_max_left 1 _
    | succ k =>
      have hq_cancel : α ^ (-q) * α ^ q = 1 := by
        rw [← Real.rpow_add hα0, neg_add_cancel, Real.rpow_zero]
      rw [condLevelSet_succ, Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.rpow_add hα0]
      calc μ.real (A k) ≤ CA * α ^ (q * (k : ℝ)) := hCA k
        _ = CA * (α ^ (-q) * α ^ q) * α ^ (q * (k : ℝ)) := by rw [hq_cancel, mul_one]
        _ = (CA * α ^ (-q)) * (α ^ (q * (k : ℝ)) * α ^ q) := by ring
        _ ≤ Cγ * (α ^ (q * (k : ℝ)) * α ^ q) :=
            mul_le_mul_of_nonneg_right (le_max_right 1 _)
              (mul_nonneg (Real.rpow_nonneg hα0.le _) (Real.rpow_nonneg hα0.le _))
  have he_norm : ∀ ℓ : Fin (L + 1), lpNorm (e ℓ) 2 νL ≤
      Cpart * ((N ℓ.1 : ℝ) ^ (-(1 : ℝ) / 2) * ((ℓ.1 : ℝ) + 1) ^ ((1 : ℝ) / 2) *
        α ^ (q * (ℓ.1 : ℝ))) := fun ℓ ↦ by
    have hℓL : ℓ.1 ≤ L := Nat.le_of_lt_succ ℓ.2
    have hmp := measurePreserving_feynmanKacParticlePrefix (η₀ := μ) (N := N)
      hM hG_meas hG_nonneg hℓL
    let g : FeynmanKacParticleTraj (fun _ : ℕ ↦ P) N ℓ.1 → ℝ := fun ω' ↦
      (feynmanKacParticleUnnorm GPot ω' (Fin.last ℓ.1) (fℓ ℓ.1) -
        measureEval (feynmanKacUnnormFlow μ M GPot ℓ.1) (fℓ ℓ.1)) ^ 2
    have hg_bm : IsBoundedMeasurable g :=
      ((isBoundedMeasurable_feynmanKacParticleUnnorm (N := N) hG_bm (Fin.last ℓ.1)
        (isBoundedMeasurable_mlmcLevelDiff_failureIndicator hGApprox ℓ.1)).sub
        (isBoundedMeasurable_const _)).pow 2
    have hcomp_eq : (fun ω : FeynmanKacParticleTraj (fun _ : ℕ ↦ P) N L ↦ |e ℓ ω| ^ 2) =
        g ∘ feynmanKacParticlePrefix hℓL := by
      ext ω
      dsimp only [e, g, Function.comp_apply]
      rw [sq_abs]
      change (measureEval (feynmanKacUnnormFlow μ M GPot ℓ.1) (fℓ ℓ.1) -
          feynmanKacParticleUnnorm GPot ω ⟨ℓ.1, ℓ.2⟩ (fℓ ℓ.1)) ^ 2 = _
      rw [feynmanKacParticleUnnorm_prefix GPot hℓL ω (fℓ ℓ.1)]
      ring
    have hint_map : ∫ ω, g (feynmanKacParticlePrefix hℓL ω) ∂νL =
        ∫ ω', g ω' ∂feynmanKacParticleMeasure μ M GPot N ℓ.1 := by
      rw [← integral_map hmp.measurable.aemeasurable
        (hmp.map_eq.symm ▸ hg_bm.measurable.aestronglyMeasurable), hmp.map_eq]
    rw [lpNorm_two_real_eq_rpow (he_mem ℓ (Finset.mem_univ ℓ)).aestronglyMeasurable, hcomp_eq]
    change (∫ ω, g (feynmanKacParticlePrefix hℓL ω) ∂νL) ^ ((1 : ℝ) / 2) ≤ _
    rw [hint_map]
    have hrmse := rmse_mlipsParticleUnnorm_le hM hA_meas hA_nest hM_inv hmin hqmin0 hqmin_A0
      hqmin_step (fun p hp ↦ hN p (hp.trans hℓL))
      (fun p r hpr hrℓ ↦ hN_mono p r hpr (hrℓ.trans hℓL)) hCN0 (hLN ℓ.1 hℓL)
      (isBoundedMeasurable_mlmcLevelDiff_failureIndicator hGApprox ℓ.1)
    simp_rw [sq_abs] at hrmse
    have hZℓ := hflow_bound ℓ.1
    have hsup1 : supNorm (fℓ ℓ.1) ≤ 1 := supNorm_mlmcLevelDiff_failureIndicator_le_one GApprox ℓ.1
    have hpref_nonneg : 0 ≤ (c * qmin)⁻¹ * Real.exp (((c * qmin)⁻¹) ^ 2 * CN / 2) *
        (N ℓ.1 : ℝ) ^ (-(1 : ℝ) / 2) * ((ℓ.1 : ℝ) + 1) ^ ((1 : ℝ) / 2) := by positivity
    calc (∫ ω', g ω' ∂feynmanKacParticleMeasure μ M GPot N ℓ.1) ^ ((1 : ℝ) / 2)
        ≤ (c * qmin)⁻¹ * Real.exp (((c * qmin)⁻¹) ^ 2 * CN / 2) *
            (N ℓ.1 : ℝ) ^ (-(1 : ℝ) / 2) * ((ℓ.1 : ℝ) + 1) ^ ((1 : ℝ) / 2) *
            measureEval (feynmanKacUnnormFlow μ M GPot ℓ.1) (fun _ ↦ 1) * supNorm (fℓ ℓ.1) :=
          hrmse
      _ ≤ (c * qmin)⁻¹ * Real.exp (((c * qmin)⁻¹) ^ 2 * CN / 2) *
            (N ℓ.1 : ℝ) ^ (-(1 : ℝ) / 2) * ((ℓ.1 : ℝ) + 1) ^ ((1 : ℝ) / 2) *
            (Cγ * α ^ (q * (ℓ.1 : ℝ))) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hZℓ hpref_nonneg) hsup1 (supNorm_nonneg _)
            (mul_nonneg hpref_nonneg (by positivity))
      _ = Cpart * ((N ℓ.1 : ℝ) ^ (-(1 : ℝ) / 2) * ((ℓ.1 : ℝ) + 1) ^ ((1 : ℝ) / 2) *
            α ^ (q * (ℓ.1 : ℝ))) := by dsimp [Cpart]; ring
  rw [← lpNorm_two_real_eq_rpow (hdecomp ▸ (hu.add hsum_mem).aestronglyMeasurable), hdecomp]
  calc lpNorm (u + ∑ ℓ : Fin (L + 1), e ℓ) 2 νL
      ≤ lpNorm u 2 νL + lpNorm (∑ ℓ : Fin (L + 1), e ℓ) 2 νL := lpNorm_add_le hu one_le_two
    _ ≤ Cbias * α ^ (q * (L : ℝ)) + ∑ ℓ : Fin (L + 1), lpNorm (e ℓ) 2 νL :=
        add_le_add hu_norm (lpNorm_sum_le he_mem one_le_two)
    _ ≤ Cbias * α ^ (q * (L : ℝ)) + ∑ ℓ : Fin (L + 1),
          Cpart * ((N ℓ.1 : ℝ) ^ (-(1 : ℝ) / 2) * ((ℓ.1 : ℝ) + 1) ^ ((1 : ℝ) / 2) *
            α ^ (q * (ℓ.1 : ℝ))) :=
        add_le_add le_rfl (Finset.sum_le_sum fun ℓ _ ↦ he_norm ℓ)
    _ = Cbias * α ^ (q * (L : ℝ)) + Cpart * ∑ ℓ ∈ Finset.range (L + 1),
          (N ℓ : ℝ) ^ (-(1 : ℝ) / 2) * ((ℓ : ℝ) + 1) ^ ((1 : ℝ) / 2) * α ^ (q * (ℓ : ℝ)) := by
        rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k ↦
          (N k : ℝ) ^ (-(1 : ℝ) / 2) * ((k : ℝ) + 1) ^ ((1 : ℝ) / 2) * α ^ (q * (k : ℝ))) (L + 1)]

end MLIPSErrorDecomposition

end Papers.arxiv_2608_27275
