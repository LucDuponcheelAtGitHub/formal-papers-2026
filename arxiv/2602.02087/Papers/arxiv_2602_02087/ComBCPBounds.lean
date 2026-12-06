module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Kontogiannis, Vasilis Pollatos,
   Panayotis Mertikopoulos, Ioannis Panageas, "Efficient Swap Regret Minimization in
   Combinatorial Bandits", arXiv:2602.02087 (v1), https://arxiv.org/abs/2602.02087. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_02087.ComBCPCore

import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# `Lazy-ComBCP` Estimator Unbiasedness, Boundedness, Variance, and Interval Regret

This module formalizes Proposition 3.10 (`prop: opt_`), Lemma 3.8 / Lemma 3.14 (`bcp: properties_`,
`lem:combcp_bounded_variance`), the exact mixing identity `lazyIntervalExternalRegret_combcp_eq`,
and the repaired Proposition 3.11 (`prop: combcp_`) of Kontogiannis, Pollatos, Mertikopoulos, and
Panageas, *Efficient Swap Regret Minimization in Combinatorial Bandits* (`arXiv:2602.02087v1`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2602_02087.prop_opt`: Carathéodory representation of optimal actions $M^* / m$.
- `Papers.arxiv_2602_02087.bcp_properties_unbiased_metaDay`,
  `Papers.arxiv_2602_02087.bcp_properties_unbiased`: master-trajectory unbiasedness
  $\mathbb{E}[q_h \cdot \widetilde{X}_h] = \mathbb{E}[q_h \cdot X_h]$.
- `Papers.arxiv_2602_02087.bcp_properties_bounded_round`,
  `Papers.arxiv_2602_02087.bcp_properties_bounded`,
  `Papers.arxiv_2602_02087.bcp_properties_bounded_of_inv_cube`: $\ell_\infty$ and $\ell_2$ norm
  bounds on $\widetilde{R}_t$ and $\widetilde{X}_{k,l,h}$.
- `Papers.arxiv_2602_02087.lem_combcp_bounded_variance`,
  `Papers.arxiv_2602_02087.lem_combcp_bounded_variance_of_inv_cube`: second-moment variance bounds
  $\mathbb{E}[q_h \cdot \widetilde{X}_h^2] \le H^{2k-2} d / (\gamma \lambda_{\min}(\Sigma(\mu)))$.
- `Papers.arxiv_2602_02087.lazyIntervalExternalRegret_combcp_eq`,
  `Papers.arxiv_2602_02087.prop_combcp_repaired`: exact surrogate regret identity and repaired
  Proposition 3.11 with mixing penalty $+\gamma H^k$.

## Source correspondence

- `5-combcp.tex:81–88, 146–160` & `appendix.tex:357–508`: `bcp_properties_unbiased`,
  `bcp_properties_bounded_round`, `bcp_properties_bounded`, `lem_combcp_bounded_variance`.
- `5-combcp.tex:112–115` & `appendix.tex:512–526`: `prop_opt`.
- `5-combcp.tex:119–124` & `appendix.tex:570–577`:
  `prop_combcp_repaired`.

## Formalization Notes

- In `5-combcp.tex:122` (Proposition 3.11), `arXiv:2602.02087v1` writes
  the mixing penalty term as $+\gamma H^{k-1}$ instead of $+\gamma H^k$ (the latter appears in
  the appendix proof at `appendix.tex:576`). `prop_combcp_repaired` proves the repaired bound with
  $+\gamma H^k$ (and `ComBCPCounterexample.lean` exhibits an explicit counterexample on $2$-sets
  of $[4]$).
- In `appendix.tex:468`, the intermediate variance step writes $\widehat{M}^2 \cdot \widetilde{R}^2
  \le M_\tau^\top \Sigma_\tau^{-1} \widehat{M} \widehat{M}^\top \Sigma_\tau^{-1} M_\tau$, which
  can fail when $\Sigma_\tau^{-1} M_\tau$ has mixed signs on $\mathrm{supp}(\widehat{M})$; our
  proof of `lem_combcp_bounded_variance` instead uses $0 \le q_{h,i} \le 1/m \le 1$ directly.
-/

public section

open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2602_02087

/-- **Proposition 3.10 / F.5 (`prop: opt_`)**: for any action `Mstar ∈ A` in a uniform combinatorial
action set of size `m`, setting `qstar = m⁻¹ • Mstar` yields `qstar ∈ scaledActionPolytope m A`
and `m • qstar = ∑ M : A, ((PMF.pure ⟨Mstar, hMstar⟩) M).toReal • M.1`. -/
theorem prop_opt {d m : ℕ} {A : Finset (Fin d → ℝ)} (hA : IsUniformCombActionSet m A)
    {Mstar : Fin d → ℝ} (hMstar : Mstar ∈ A) :
    let qstar : Fin d → ℝ := (m : ℝ)⁻¹ • Mstar
    qstar ∈ scaledActionPolytope m A ∧
      (m : ℝ) • qstar = ∑ M : A, ((PMF.pure (⟨Mstar, hMstar⟩ : A)) M).toReal • M.1 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hA.one_le)
  refine ⟨mem_scaledActionPolytope_of_mem hMstar, ?_⟩
  classical
  rw [smul_smul, mul_inv_cancel₀ hm0, one_smul,
    Fintype.sum_eq_single (⟨Mstar, hMstar⟩ : A)]
  · simp
  · intro M hM
    simp [PMF.pure_apply_of_ne _ _ hM]

private theorem mem_span_of_mem_scaledActionPolytope {d m : ℕ} {A : Finset (Fin d → ℝ)}
    {q : Fin d → ℝ} (hq : q ∈ scaledActionPolytope m A) :
    q ∈ Submodule.span ℝ (A : Set (Fin d → ℝ)) := by
  rcases mem_scaledActionPolytope_iff.mp hq with ⟨x, hx, rfl⟩
  exact Submodule.smul_mem _ (m : ℝ)⁻¹
    (convexHull_min Submodule.subset_span (Submodule.span ℝ (A : Set (Fin d → ℝ))).convex
      (mem_actionConvexHull_iff.mp hx))

private theorem sum_pmf_dotProduct_rewardEstimate_eq_of_mem_span {d : ℕ} {A : Finset (Fin d → ℝ)}
    {μ p : PMF A} {γ : ℝ} (hγ : 0 < γ) (hle : ∀ M : A, γ * (μ M).toReal ≤ (p M).toReal)
    (hμ : IsSpanningExplorationDist A μ) (R : Fin d → ℝ)
    {q : Fin d → ℝ} (hq : q ∈ Submodule.span ℝ (A : Set (Fin d → ℝ))) :
    ∑ M' : A, (p M').toReal * dotProduct q (rewardEstimate p (dotProduct R M'.1) M'.1) =
      dotProduct q R := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
  · intro M hM
    rw [Finset.sum_congr rfl fun M' _ ↦ by rw [dotProduct_comm M]]
    rw [sum_pmf_dotProduct_rewardEstimate_eq hγ hle hμ R hM, dotProduct_comm]
  · simp
  · intro u v _ _ hu hv
    simp_rw [add_dotProduct, mul_add, Finset.sum_add_distrib]
    rw [hu, hv]
  · intro c u _ hu
    simp_rw [smul_dotProduct, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum]
    rw [hu]

/-- Scale-learner family deploying `Lazy-ComBCP` across all scales and restart intervals. -/
@[nolint defsWithUnderscore]
noncomputable def lazyComBCPScaleAlg {d K H : ℕ} {A : Finset (Fin d → ℝ)}
    (q₀ : Fin d → ℝ) (μ : PMF A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (η : Fin K → ℝ)
    (decomp : (Fin d → ℝ) → PMF A) (proj : (Fin d → ℝ) → (Fin d → ℝ)) :
    (k : Fin K) → ℕ → LazyIntervalPolicy A H :=
  fun k _ ↦ lazyComBCPPolicy q₀ μ hγ0 hγ1 (η k) decomp proj

/-- Unfolding formula for `lazyComBCPScaleAlg`. -/
theorem lazyComBCPScaleAlg_def {d K H : ℕ} {A : Finset (Fin d → ℝ)}
    (q₀ : Fin d → ℝ) (μ : PMF A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (η : Fin K → ℝ)
    (decomp : (Fin d → ℝ) → PMF A) (proj : (Fin d → ℝ) → (Fin d → ℝ)) :
    lazyComBCPScaleAlg (H := H) q₀ μ hγ0 hγ1 η decomp proj =
      fun k _ ↦ lazyComBCPPolicy q₀ μ hγ0 hγ1 (η k) decomp proj := by
  rfl

/-- Evaluation of `lazyComBCPScaleAlg` at scale `k` and interval `l`. -/
@[simp]
theorem lazyComBCPScaleAlg_apply {d K H : ℕ} {A : Finset (Fin d → ℝ)}
    (q₀ : Fin d → ℝ) (μ : PMF A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (η : Fin K → ℝ)
    (decomp : (Fin d → ℝ) → PMF A) (proj : (Fin d → ℝ) → (Fin d → ℝ))
    (k : Fin K) (l : ℕ) :
    lazyComBCPScaleAlg (H := H) q₀ μ hγ0 hγ1 η decomp proj k l =
      lazyComBCPPolicy q₀ μ hγ0 hγ1 (η k) decomp proj := by
  rfl

/-- `swapComBCPLearner` equals `multiScaleMasterLearner` instantiated with `lazyComBCPScaleAlg`. -/
theorem swapComBCPLearner_eq_multiScaleMasterLearner {d : ℕ} {A : Finset (Fin d → ℝ)}
    (T K H : ℕ) (hK : 1 ≤ K) (hH : 1 ≤ H)
    (q₀ : Fin d → ℝ) (μ : PMF A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (η : Fin K → ℝ) (decomp : (Fin d → ℝ) → PMF A) (proj : (Fin d → ℝ) → (Fin d → ℝ)) :
    swapComBCPLearner T K H hK hH q₀ μ hγ0 hγ1 η decomp proj =
      multiScaleMasterLearner T K H hK hH
        (lazyComBCPScaleAlg q₀ μ hγ0 hγ1 η decomp proj) := by
  rw [swapComBCPLearner_def, lazyComBCPScaleAlg_def]

/-- Primal iterate $q_{k,l,h}(\omega)$ of `Lazy-ComBCP` along trajectory `ω`. -/
@[nolint defsWithUnderscore]
noncomputable def lazyComBCPMetaState {d T K H : ℕ} {A : Finset (Fin d → ℝ)}
    (hK : 1 ≤ K) (hH : 1 ≤ H) (q₀ : Fin d → ℝ) (μ : PMF A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (η : Fin K → ℝ) (decomp : (Fin d → ℝ) → PMF A) (proj : (Fin d → ℝ) → (Fin d → ℝ))
    (R : Fin T → Fin d → ℝ) (k : Fin K) (l : ℕ) (h : Fin H) (ω : Fin T → A) : Fin d → ℝ :=
  lazyComBCPState q₀ (η k) proj h.1
    (fun h' ↦ aggEstReward T K H hK hH (lazyComBCPScaleAlg q₀ μ hγ0 hγ1 η decomp proj)
      (k.1 + 1) l h'.1 R ω)

/-- Unfolding formula for `lazyComBCPMetaState`. -/
theorem lazyComBCPMetaState_def {d T K H : ℕ} {A : Finset (Fin d → ℝ)}
    (hK : 1 ≤ K) (hH : 1 ≤ H) (q₀ : Fin d → ℝ) (μ : PMF A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (η : Fin K → ℝ) (decomp : (Fin d → ℝ) → PMF A) (proj : (Fin d → ℝ) → (Fin d → ℝ))
    (R : Fin T → Fin d → ℝ) (k : Fin K) (l : ℕ) (h : Fin H) (ω : Fin T → A) :
    lazyComBCPMetaState hK hH q₀ μ hγ0 hγ1 η decomp proj R k l h ω =
      lazyComBCPState q₀ (η k) proj h.1
        (fun h' ↦ aggEstReward T K H hK hH (lazyComBCPScaleAlg q₀ μ hγ0 hγ1 η decomp proj)
          (k.1 + 1) l h'.1 R ω) := by
  rfl

/-- **Lemma 3.8 / F.4 (1) — Unbiasedness (`bcp: properties_`)**: at every scale `k : Fin K`,
interval `l : ℕ`, and meta-day `h : Fin H`, `𝔼[q_h · X̃_h] = 𝔼[q_h · X_h]` under the master
trajectory distribution whenever `0 < γ ≤ 1`, `μ` is a spanning exploration distribution,
`q₀ ∈ scaledActionPolytope m A` is positive, and `proj` satisfies `IsPolytopeKLProj`. -/
theorem bcp_properties_unbiased_metaDay {d m T K H : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : IsCombActionSet m A) (hK : 1 ≤ K) (hH : 1 ≤ H)
    {q₀ : Fin d → ℝ} (hq₀_mem : q₀ ∈ scaledActionPolytope m A) (hq₀_pos : ∀ i, 0 < q₀ i)
    {μ : PMF A} (hμ : IsSpanningExplorationDist A μ) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (η : Fin K → ℝ) (decomp : (Fin d → ℝ) → PMF A)
    {proj : (Fin d → ℝ) → (Fin d → ℝ)} (hproj : IsPolytopeKLProj m A proj)
    (R : Fin T → Fin d → ℝ) (k : Fin K) (l : ℕ) (h : Fin H) :
    let scaleAlg := lazyComBCPScaleAlg (H := H) q₀ μ hγ0.le hγ1 η decomp proj
    let master := multiScaleMasterLearner T K H hK hH scaleAlg
    let qh := lazyComBCPMetaState hK hH q₀ μ hγ0.le hγ1 η decomp proj R k l h
    ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
        dotProduct (qh ω) (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω) =
      ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
        dotProduct (qh ω) (aggTrueReward T H (k.1 + 1) l h.1 R) := by
  intro scaleAlg master qh
  have hdom : ∀ (k' : Fin K) (l' : ℕ) (h' : Fin H) (prev : Fin h'.1 → Fin d → ℝ) (M : A),
      γ * (μ M).toReal ≤ (scaleAlg k' l' h' prev M).toReal := fun k' _ h' prev M ↦
    lazyComBCPPolicy_ge_mul_exploration q₀ μ hγ0.le hγ1 (η k') decomp proj h' prev M
  have hlhs_sum :
      ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
          dotProduct (qh ω) (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω) =
        ∑ t ∈ metaDayRounds T H (k.1 + 1) l h.1,
          ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
            dotProduct (qh ω) (multiScaleBroadcastEst T K H hK hH scaleAlg R ω t) := by
    simp_rw [aggEstReward_def, dotProduct_sum, Finset.mul_sum]
    exact Finset.sum_comm
  have hrhs_sum :
      ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
          dotProduct (qh ω) (aggTrueReward T H (k.1 + 1) l h.1 R) =
        ∑ t ∈ metaDayRounds T H (k.1 + 1) l h.1,
          ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
            dotProduct (qh ω) (R t) := by
    simp_rw [aggTrueReward_def, dotProduct_sum, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hlhs_sum, hrhs_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht_start : metaDayStart H (k.1 + 1) l h.1 ≤ t.1 := (mem_metaDayRounds_iff.mp ht).1
  let qPref : (Fin t.1 → A) → Fin d → ℝ := fun hist ↦
    lazyComBCPState q₀ (η k) proj h.1
      (prefixPrevEstRewards K H hK hH scaleAlg R (k.1 + 1) l h.1 t hist)
  have hqh_eq : ∀ ω : Fin T → A, qh ω = qPref (takePrefix t ω) := fun ω ↦ by
    dsimp only [qh, qPref, lazyComBCPMetaState]
    rw [aggEstReward_prev_eq_prefixPrevEstRewards K H hK hH scaleAlg R
      (Nat.succ_le_succ (Nat.zero_le k.1)) ht_start ω]
  have hqPref_span : ∀ hist : Fin t.1 → A,
      qPref hist ∈ Submodule.span ℝ (A : Set (Fin d → ℝ)) := fun hist ↦
    mem_span_of_mem_scaledActionPolytope
      (lazyComBCPState_mem_and_pos hA hq₀_mem hq₀_pos (η k) hproj h.1 _).1
  have hlhs_t :
      ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
          dotProduct (qh ω) (multiScaleBroadcastEst T K H hK hH scaleAlg R ω t) =
        ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
          dotProduct (qPref (takePrefix t ω))
            (rewardEstimate (banditStepKernel master R t (takePrefix t ω))
              (dotProduct (R t) (ω t).1) (ω t).1) := by
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [hqh_eq ω, multiScaleBroadcastEst_def]
  rw [hlhs_t, expect_bandit_cond_step master R t
    (fun hist M ↦ dotProduct (qPref hist)
      (rewardEstimate (banditStepKernel master R t hist) (dotProduct (R t) M.1) M.1))]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [hqh_eq ω]
  congr 1
  exact sum_pmf_dotProduct_rewardEstimate_eq_of_mem_span hγ0
    (masterStepKernel_ge_mul_exploration hK hH hdom R t ω) hμ (R t)
    (hqPref_span (takePrefix t ω))

/-- Summed-over-meta-days unbiasedness `𝔼[∑ h, q_h · X̃_h] = 𝔼[∑ h, q_h · X_h]`
(`bcp: properties_` (1)). -/
theorem bcp_properties_unbiased {d m T K H : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : IsCombActionSet m A) (hK : 1 ≤ K) (hH : 1 ≤ H)
    {q₀ : Fin d → ℝ} (hq₀_mem : q₀ ∈ scaledActionPolytope m A) (hq₀_pos : ∀ i, 0 < q₀ i)
    {μ : PMF A} (hμ : IsSpanningExplorationDist A μ) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (η : Fin K → ℝ) (decomp : (Fin d → ℝ) → PMF A)
    {proj : (Fin d → ℝ) → (Fin d → ℝ)} (hproj : IsPolytopeKLProj m A proj)
    (R : Fin T → Fin d → ℝ) (k : Fin K) (l : ℕ) :
    let scaleAlg := lazyComBCPScaleAlg (H := H) q₀ μ hγ0.le hγ1 η decomp proj
    let master := multiScaleMasterLearner T K H hK hH scaleAlg
    let qh := fun h : Fin H ↦ lazyComBCPMetaState hK hH q₀ μ hγ0.le hγ1 η decomp proj R k l h
    ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
        ∑ h : Fin H, dotProduct (qh h ω) (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω) =
      ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
        ∑ h : Fin H, dotProduct (qh h ω) (aggTrueReward T H (k.1 + 1) l h.1 R) := by
  intro scaleAlg master qh
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun h _ ↦
    bcp_properties_unbiased_metaDay hA hK hH hq₀_mem hq₀_pos hμ hγ0 hγ1 η decomp hproj R k l h

/-- **Per-round estimator boundedness (`appendix.tex:362`)**: for any trajectory `ω` and round `t`,
`‖R̃_t‖_2 ≤ √m / (γ λ_min(Σ(μ)))` whenever every scale policy dominates `γ μ`. -/
theorem bcp_properties_bounded_round {d m T K H : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : IsCombActionSet m A) (hK : 1 ≤ K) (hH : 1 ≤ H)
    {scaleAlg : (k : Fin K) → (l : ℕ) → LazyIntervalPolicy A H}
    {μ : PMF A} {γ : ℝ} (hγ0 : 0 < γ) (hμ : IsSpanningExplorationDist A μ)
    (hdom : ∀ (k : Fin K) (l : ℕ) (h : Fin H) (prev : Fin h.1 → Fin d → ℝ) (M : A),
      γ * (μ M).toReal ≤ (scaleAlg k l h prev M).toReal)
    {R : Fin T → Fin d → ℝ} (hR : IsValidRewardSeq A R) (ω : Fin T → A) (t : Fin T) :
    let rt := multiScaleBroadcastEst T K H hK hH scaleAlg R ω t
    Real.sqrt (dotProduct rt rt) ≤
      Real.sqrt (m : ℝ) / (γ * minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ)) := by
  intro rt
  let master := multiScaleMasterLearner T K H hK hH scaleAlg
  let p := banditStepKernel master R t (takePrefix t ω)
  have hlμ_pos : 0 < minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ) :=
    minNonzeroEigenvalue_coOccurrenceMatrix_pos hμ
  have hlp : γ * minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ) ≤
      minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix p) :=
    mul_minNonzeroEigenvalue_le_of_domination hγ0
      (masterStepKernel_ge_mul_exploration hK hH hdom R t ω) hμ
  have hS_psd := posSemidef_coOccurrenceMatrix p
  have hrt_eq : rt = dotProduct (R t) (ω t).1 •
      ((coOccurrenceMatrix p).covariancePseudoInverse *ᵥ (ω t).1) := by
    dsimp only [rt]; rw [multiScaleBroadcastEst_def, rewardEstimate_def]
  have hnorm_sq : dotProduct rt rt ≤
      (minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix p))⁻¹ ^ 2 * (m : ℝ) := by
    rw [hrt_eq, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    have hr_sq : dotProduct (R t) (ω t).1 * dotProduct (R t) (ω t).1 ≤ 1 := by
      have : dotProduct (R t) (ω t).1 * dotProduct (R t) (ω t).1 =
          (dotProduct (R t) (ω t).1) ^ 2 := by ring
      rw [this, ← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (hR.abs_le_one t (ω t).2)
    have hpinv := dotProduct_pseudoInverse_sq_le hS_psd (ω t).1
    have hM_le : dotProduct (ω t).1 (ω t).1 ≤ (m : ℝ) := hA.dotProduct_self_le (ω t).2
    have hpinv_nn : 0 ≤ dotProduct ((coOccurrenceMatrix p).covariancePseudoInverse *ᵥ (ω t).1)
        ((coOccurrenceMatrix p).covariancePseudoInverse *ᵥ (ω t).1) :=
      Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    calc (dotProduct (R t) (ω t).1 * dotProduct (R t) (ω t).1) *
          dotProduct ((coOccurrenceMatrix p).covariancePseudoInverse *ᵥ (ω t).1)
            ((coOccurrenceMatrix p).covariancePseudoInverse *ᵥ (ω t).1)
        ≤ 1 * dotProduct ((coOccurrenceMatrix p).covariancePseudoInverse *ᵥ (ω t).1)
            ((coOccurrenceMatrix p).covariancePseudoInverse *ᵥ (ω t).1) :=
          mul_le_mul_of_nonneg_right hr_sq hpinv_nn
      _ = _ := one_mul _
      _ ≤ _ := hpinv
      _ ≤ _ := mul_le_mul_of_nonneg_left hM_le (sq_nonneg _)
  have hinv_le : (minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix p))⁻¹ ≤
      (γ * minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ))⁻¹ :=
    inv_anti₀ (mul_pos hγ0 hlμ_pos) hlp
  have hinv_nn : 0 ≤ (minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix p))⁻¹ :=
    inv_nonneg.mpr (minNonzeroEigenvalue_nonneg_of_posSemidef hS_psd)
  calc Real.sqrt (dotProduct rt rt)
      ≤ Real.sqrt ((minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix p))⁻¹ ^ 2 * (m : ℝ)) :=
        Real.sqrt_le_sqrt hnorm_sq
    _ = (minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix p))⁻¹ * Real.sqrt (m : ℝ) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hinv_nn]
    _ ≤ (γ * minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ))⁻¹ * Real.sqrt (m : ℝ) :=
        mul_le_mul_of_nonneg_right hinv_le (Real.sqrt_nonneg _)
    _ = Real.sqrt (m : ℝ) / (γ * minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ)) := by
        rw [div_eq_mul_inv, mul_comm]

private theorem sqrt_dotProduct_sum_le {d : ℕ} {ι : Type*} (S : Finset ι) (v : ι → Fin d → ℝ) :
    Real.sqrt (dotProduct (∑ t ∈ S, v t) (∑ t ∈ S, v t)) ≤
      ∑ t ∈ S, Real.sqrt (dotProduct (v t) (v t)) := by
  have hnorm : ∀ x : Fin d → ℝ, ‖WithLp.toLp 2 x‖ = Real.sqrt (dotProduct x x) := fun x ↦ by
    rw [EuclideanSpace.norm_eq]; congr 1; simp [dotProduct, sq]
  rw [← hnorm (∑ t ∈ S, v t)]
  have hmap : WithLp.toLp 2 (∑ t ∈ S, v t) = ∑ t ∈ S, WithLp.toLp 2 (v t) :=
    map_sum (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm v S
  rw [hmap]
  calc ‖∑ t ∈ S, WithLp.toLp 2 (v t)‖ ≤ ∑ t ∈ S, ‖WithLp.toLp 2 (v t)‖ := norm_sum_le S _
    _ = ∑ t ∈ S, Real.sqrt (dotProduct (v t) (v t)) := by simp_rw [hnorm]

private theorem abs_apply_le_sqrt_dotProduct {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    |x i| ≤ Real.sqrt (dotProduct x x) := by
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  rw [sq, dotProduct]
  exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (x j)) (Finset.mem_univ i)

/-- **Lemma 3.8 / F.4 (2) — Meta-day boundedness (`bcp: properties_`)**: for every meta-day `h`,
`‖X̃_{k,l,h}‖_∞ ≤ ‖X̃_{k,l,h}‖_2 ≤ H^{k.1} √m / (γ λ_min(Σ(μ)))`. -/
theorem bcp_properties_bounded {d m T K H : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : IsCombActionSet m A) (hK : 1 ≤ K) (hH : 1 ≤ H)
    {scaleAlg : (k : Fin K) → (l : ℕ) → LazyIntervalPolicy A H}
    {μ : PMF A} {γ : ℝ} (hγ0 : 0 < γ) (hμ : IsSpanningExplorationDist A μ)
    (hdom : ∀ (k : Fin K) (l : ℕ) (h : Fin H) (prev : Fin h.1 → Fin d → ℝ) (M : A),
      γ * (μ M).toReal ≤ (scaleAlg k l h prev M).toReal)
    {R : Fin T → Fin d → ℝ} (hR : IsValidRewardSeq A R) (ω : Fin T → A)
    (k : Fin K) (l : ℕ) (h : Fin H) :
    let Xh := aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω
    (∀ i : Fin d, |Xh i| ≤ Real.sqrt (dotProduct Xh Xh)) ∧
      Real.sqrt (dotProduct Xh Xh) ≤
        (H : ℝ) ^ k.1 * Real.sqrt (m : ℝ) /
          (γ * minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ)) := by
  intro Xh
  refine ⟨abs_apply_le_sqrt_dotProduct Xh, ?_⟩
  let S := metaDayRounds T H (k.1 + 1) l h.1
  have hlμ_pos : 0 < minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ) :=
    minNonzeroEigenvalue_coOccurrenceMatrix_pos hμ
  have hB_nn :
      0 ≤ Real.sqrt (m : ℝ) / (γ * minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ)) := by
    positivity
  have hcard : (S.card : ℝ) ≤ (H : ℝ) ^ k.1 := by
    exact_mod_cast (by simpa using card_metaDayRounds_le T H (k.1 + 1) l h.1 : S.card ≤ H ^ k.1)
  calc Real.sqrt (dotProduct Xh Xh)
      ≤ ∑ t ∈ S, Real.sqrt (dotProduct (multiScaleBroadcastEst T K H hK hH scaleAlg R ω t)
          (multiScaleBroadcastEst T K H hK hH scaleAlg R ω t)) := by
        dsimp only [Xh]; rw [aggEstReward_def]; exact sqrt_dotProduct_sum_le S _
    _ ≤ ∑ _t ∈ S, Real.sqrt (m : ℝ) /
          (γ * minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ)) :=
        Finset.sum_le_sum fun t _ ↦ bcp_properties_bounded_round hA hK hH hγ0 hμ hdom hR ω t
    _ = (S.card : ℝ) * (Real.sqrt (m : ℝ) /
          (γ * minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ))) := by simp
    _ ≤ (H : ℝ) ^ k.1 * (Real.sqrt (m : ℝ) /
          (γ * minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ))) :=
        mul_le_mul_of_nonneg_right hcard hB_nn
    _ = (H : ℝ) ^ k.1 * Real.sqrt (m : ℝ) /
          (γ * minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ)) := by ring

/-- Boundedness of `X̃_{k,l,h}` when `1 / (C^2 d^3) ≤ λ_min(Σ(μ))` (`5-combcp.tex:85` for `C = 2`).
-/
theorem bcp_properties_bounded_of_inv_cube {d m T K H : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : IsCombActionSet m A) (hd : 1 ≤ d) (hK : 1 ≤ K) (hH : 1 ≤ H)
    {scaleAlg : (k : Fin K) → (l : ℕ) → LazyIntervalPolicy A H}
    {μ : PMF A} {γ C : ℝ} (hγ0 : 0 < γ) (hC : 0 < C)
    (hμ : IsSpanningExplorationDist A μ)
    (hμ_eig : 1 / (C ^ 2 * (d : ℝ) ^ 3) ≤ minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ))
    (hdom : ∀ (k : Fin K) (l : ℕ) (h : Fin H) (prev : Fin h.1 → Fin d → ℝ) (M : A),
      γ * (μ M).toReal ≤ (scaleAlg k l h prev M).toReal)
    {R : Fin T → Fin d → ℝ} (hR : IsValidRewardSeq A R) (ω : Fin T → A)
    (k : Fin K) (l : ℕ) (h : Fin H) :
    let Xh := aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω
    (∀ i : Fin d, |Xh i| ≤ C ^ 2 * (H : ℝ) ^ k.1 * (d : ℝ) ^ 3 * Real.sqrt (m : ℝ) / γ) ∧
      Real.sqrt (dotProduct Xh Xh) ≤
        C ^ 2 * (H : ℝ) ^ k.1 * (d : ℝ) ^ 3 * Real.sqrt (m : ℝ) / γ := by
  intro Xh
  obtain ⟨hinf, h2⟩ := bcp_properties_bounded hA hK hH hγ0 hμ hdom hR ω k l h
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hden_pos : 0 < γ * (1 / (C ^ 2 * (d : ℝ) ^ 3)) := by positivity
  have hbound : (H : ℝ) ^ k.1 * Real.sqrt (m : ℝ) /
        (γ * minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ)) ≤
      C ^ 2 * (H : ℝ) ^ k.1 * (d : ℝ) ^ 3 * Real.sqrt (m : ℝ) / γ := by
    calc (H : ℝ) ^ k.1 * Real.sqrt (m : ℝ) /
          (γ * minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ))
        ≤ (H : ℝ) ^ k.1 * Real.sqrt (m : ℝ) / (γ * (1 / (C ^ 2 * (d : ℝ) ^ 3))) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos
            (mul_le_mul_of_nonneg_left hμ_eig hγ0.le)
      _ = C ^ 2 * (H : ℝ) ^ k.1 * (d : ℝ) ^ 3 * Real.sqrt (m : ℝ) / γ := by
          field_simp [hγ0.ne', hC.ne', hd_pos.ne']
  exact ⟨fun i ↦ (hinf i).trans (h2.trans hbound), h2.trans hbound⟩

/-- **Lemma 3.14 / F.4 (3) — Bounded Variance (`lem:combcp_bounded_variance`)** in terms of
`λ_min(Σ(μ))`:
`𝔼[q_h · X̃_h^2] ≤ H^{k.1} ∑_{t ∈ metaDayRounds} 𝔼[M_t^T Σ_t^{+2} M_t]` and
`𝔼[q_h · X̃_h^2] ≤ H^{2k.1} d / (γ λ_min(Σ(μ)))`. -/
theorem lem_combcp_bounded_variance {d m T K H : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : IsUniformCombActionSet m A) (hK : 1 ≤ K) (hH : 1 ≤ H)
    {q₀ : Fin d → ℝ} (hq₀_mem : q₀ ∈ scaledActionPolytope m A) (hq₀_pos : ∀ i, 0 < q₀ i)
    {μ : PMF A} (hμ : IsSpanningExplorationDist A μ) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (η : Fin K → ℝ) (decomp : (Fin d → ℝ) → PMF A)
    {proj : (Fin d → ℝ) → (Fin d → ℝ)} (hproj : IsPolytopeKLProj m A proj)
    {R : Fin T → Fin d → ℝ} (hR : IsValidRewardSeq A R) (k : Fin K) (l : ℕ) (h : Fin H) :
    let scaleAlg := lazyComBCPScaleAlg (H := H) q₀ μ hγ0.le hγ1 η decomp proj
    let master := multiScaleMasterLearner T K H hK hH scaleAlg
    let qh := lazyComBCPMetaState hK hH q₀ μ hγ0.le hγ1 η decomp proj R k l h
    ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
        dotProduct (qh ω) (fun i ↦ (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω i) ^ 2) ≤
      (H : ℝ) ^ (2 * k.1) * (d : ℝ) /
        (γ * minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ)) := by
  intro scaleAlg master qh
  let S := metaDayRounds T H (k.1 + 1) l h.1
  have hdom : ∀ (k' : Fin K) (l' : ℕ) (h' : Fin H) (prev : Fin h'.1 → Fin d → ℝ) (M : A),
      γ * (μ M).toReal ≤ (scaleAlg k' l' h' prev M).toReal := fun k' _ h' prev M ↦
    lazyComBCPPolicy_ge_mul_exploration q₀ μ hγ0.le hγ1 (η k') decomp proj h' prev M
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hA.one_le
  have hqh_bounds : ∀ ω : Fin T → A, ∀ i : Fin d, 0 ≤ qh ω i ∧ qh ω i ≤ 1 := by
    intro ω i
    have hmem : qh ω ∈ scaledActionPolytope m A :=
      (lazyComBCPState_mem_and_pos hA.toIsCombActionSet hq₀_mem hq₀_pos (η k) hproj h.1 _).1
    have hnn := nonneg_of_mem_scaledActionPolytope hA hmem i
    have hle_one := le_one_of_mem_actionConvexHull hA.toIsCombActionSet
      (smul_mem_actionConvexHull_of_mem_scaledActionPolytope hA hmem) i
    have hmul_le : (m : ℝ) * qh ω i ≤ 1 := by simpa [Pi.smul_apply, smul_eq_mul] using hle_one
    exact ⟨hnn, le_trans (le_mul_of_one_le_left hnn hm_ge1) hmul_le⟩
  have hcard : (S.card : ℝ) ≤ (H : ℝ) ^ k.1 := by
    exact_mod_cast (by simpa using card_metaDayRounds_le T H (k.1 + 1) l h.1 : S.card ≤ H ^ k.1)
  have hpoint : ∀ ω : Fin T → A,
      dotProduct (qh ω) (fun i ↦ (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω i) ^ 2) ≤
        (H : ℝ) ^ k.1 * ∑ t ∈ S,
          dotProduct
            ((coOccurrenceMatrix
              (banditStepKernel master R t (takePrefix t ω))).covariancePseudoInverse *ᵥ (ω t).1)
            ((coOccurrenceMatrix
              (banditStepKernel master R t (takePrefix t ω))).covariancePseudoInverse *ᵥ
              (ω t).1) := by
    intro ω
    calc dotProduct (qh ω)
            (fun i ↦ (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω i) ^ 2)
        = ∑ i : Fin d, qh ω i *
            (∑ t ∈ S, multiScaleBroadcastEst T K H hK hH scaleAlg R ω t i) ^ 2 := by
          simp [dotProduct, aggEstReward_apply, S]
      _ ≤ ∑ i : Fin d, qh ω i *
            ((S.card : ℝ) * ∑ t ∈ S, (multiScaleBroadcastEst T K H hK hH scaleAlg R ω t i) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left sq_sum_le_card_mul_sum_sq (hqh_bounds ω i).1
      _ ≤ ∑ i : Fin d, 1 * ((H : ℝ) ^ k.1 *
            ∑ t ∈ S, (multiScaleBroadcastEst T K H hK hH scaleAlg R ω t i) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul (hqh_bounds ω i).2
            (mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
            (by positivity) zero_le_one
      _ = (H : ℝ) ^ k.1 * ∑ t ∈ S,
            dotProduct (multiScaleBroadcastEst T K H hK hH scaleAlg R ω t)
              (multiScaleBroadcastEst T K H hK hH scaleAlg R ω t) := by
          simp_rw [one_mul, ← Finset.mul_sum]
          rw [Finset.sum_comm]
          congr 1
          exact Finset.sum_congr rfl fun t _ ↦ by simp [dotProduct, sq]
      _ ≤ (H : ℝ) ^ k.1 * ∑ t ∈ S,
            dotProduct
              ((coOccurrenceMatrix
                (banditStepKernel master R t (takePrefix t ω))).covariancePseudoInverse *ᵥ
                (ω t).1)
              ((coOccurrenceMatrix
                (banditStepKernel master R t (takePrefix t ω))).covariancePseudoInverse *ᵥ
                (ω t).1) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ ?_) (by positivity)
          dsimp only [master]
          rw [multiScaleBroadcastEst_def, rewardEstimate_def, dotProduct_smul, smul_dotProduct,
            smul_eq_mul, smul_eq_mul, ← mul_assoc]
          have hr_sq : dotProduct (R t) (ω t).1 * dotProduct (R t) (ω t).1 ≤ 1 := by
            have : dotProduct (R t) (ω t).1 * dotProduct (R t) (ω t).1 =
                (dotProduct (R t) (ω t).1) ^ 2 := by ring
            rw [this, ← sq_abs]
            exact pow_le_one₀ (abs_nonneg _) (hR.abs_le_one t (ω t).2)
          have hnn : 0 ≤ dotProduct
              ((coOccurrenceMatrix (banditStepKernel (multiScaleMasterLearner T K H hK hH scaleAlg)
                R t (takePrefix t ω))).covariancePseudoInverse *ᵥ (ω t).1)
              ((coOccurrenceMatrix (banditStepKernel (multiScaleMasterLearner T K H hK hH scaleAlg)
                R t (takePrefix t ω))).covariancePseudoInverse *ᵥ (ω t).1) :=
            Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hr_sq hnn
  have hlμ_pos : 0 < minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ) :=
    minNonzeroEigenvalue_coOccurrenceMatrix_pos hμ
  calc ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
          dotProduct (qh ω) (fun i ↦ (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω i) ^ 2)
      ≤ ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
          ((H : ℝ) ^ k.1 * ∑ t ∈ S,
            dotProduct
              ((coOccurrenceMatrix
                (banditStepKernel master R t (takePrefix t ω))).covariancePseudoInverse *ᵥ
                (ω t).1)
              ((coOccurrenceMatrix
                (banditStepKernel master R t (takePrefix t ω))).covariancePseudoInverse *ᵥ
                (ω t).1)) :=
        Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (hpoint ω) ENNReal.toReal_nonneg
    _ = (H : ℝ) ^ k.1 * ∑ t ∈ S, ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
          dotProduct
            ((coOccurrenceMatrix
              (banditStepKernel master R t (takePrefix t ω))).covariancePseudoInverse *ᵥ (ω t).1)
            ((coOccurrenceMatrix
              (banditStepKernel master R t (takePrefix t ω))).covariancePseudoInverse *ᵥ
              (ω t).1) := by
        simp_rw [mul_left_comm _ ((H : ℝ) ^ k.1), ← Finset.mul_sum, Finset.mul_sum]
        rw [Finset.sum_comm]
    _ ≤ (H : ℝ) ^ k.1 * ∑ _t ∈ S,
          ((d : ℝ) / (γ * minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ))) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun t _ ↦
            expect_master_pseudoInverse_sq_le hA.nonempty hK hH hγ0 hμ hdom R t)
          (by positivity)
    _ = (H : ℝ) ^ k.1 * ((S.card : ℝ) *
          ((d : ℝ) / (γ * minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ)))) := by simp
    _ ≤ (H : ℝ) ^ k.1 * ((H : ℝ) ^ k.1 *
          ((d : ℝ) / (γ * minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard (by positivity)) (by positivity)
    _ = (H : ℝ) ^ (2 * k.1) * (d : ℝ) /
          (γ * minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ)) := by
        rw [two_mul, pow_add]; ring

/-- Bounded variance under `1 / (C^2 d^3) ≤ λ_min(Σ(μ))` (`5-combcp.tex:158` for `C = 2`,
`appendix.tex:363`). -/
theorem lem_combcp_bounded_variance_of_inv_cube {d m T K H : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : IsUniformCombActionSet m A) (hd : 1 ≤ d) (hK : 1 ≤ K) (hH : 1 ≤ H)
    {q₀ : Fin d → ℝ} (hq₀_mem : q₀ ∈ scaledActionPolytope m A) (hq₀_pos : ∀ i, 0 < q₀ i)
    {μ : PMF A} {γ C : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hC : 0 < C)
    (hμ : IsSpanningExplorationDist A μ)
    (hμ_eig : 1 / (C ^ 2 * (d : ℝ) ^ 3) ≤ minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ))
    (η : Fin K → ℝ) (decomp : (Fin d → ℝ) → PMF A)
    {proj : (Fin d → ℝ) → (Fin d → ℝ)} (hproj : IsPolytopeKLProj m A proj)
    {R : Fin T → Fin d → ℝ} (hR : IsValidRewardSeq A R) (k : Fin K) (l : ℕ) (h : Fin H) :
    let scaleAlg := lazyComBCPScaleAlg (H := H) q₀ μ hγ0.le hγ1 η decomp proj
    let master := multiScaleMasterLearner T K H hK hH scaleAlg
    let qh := lazyComBCPMetaState hK hH q₀ μ hγ0.le hγ1 η decomp proj R k l h
    ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
        dotProduct (qh ω) (fun i ↦ (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω i) ^ 2) ≤
      C ^ 2 * (H : ℝ) ^ (2 * k.1) * (d : ℝ) ^ 4 / γ := by
  intro scaleAlg master qh
  have hvar :=
    lem_combcp_bounded_variance hA hK hH hq₀_mem hq₀_pos hμ hγ0 hγ1 η decomp hproj hR k l h
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hden_pos : 0 < γ * (1 / (C ^ 2 * (d : ℝ) ^ 3)) := by positivity
  calc ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
          dotProduct (qh ω)
            (fun i ↦ (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω i) ^ 2)
      ≤ (H : ℝ) ^ (2 * k.1) * (d : ℝ) /
          (γ * minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ)) := hvar
    _ ≤ (H : ℝ) ^ (2 * k.1) * (d : ℝ) / (γ * (1 / (C ^ 2 * (d : ℝ) ^ 3))) :=
        div_le_div_of_nonneg_left (by positivity) hden_pos (mul_le_mul_of_nonneg_left hμ_eig hγ0.le)
    _ = C ^ 2 * (H : ℝ) ^ (2 * k.1) * (d : ℝ) ^ 4 / γ := by
        field_simp [hγ0.ne', hC.ne', hd_pos.ne']

/-- Exact identity relating `lazyIntervalExternalRegret` of `Lazy-ComBCP` to the primal surrogate
regret plus the exploration mixing discrepancy (valid for every `Mstar ∈ A` achieving `A.sup'`). -/
theorem lazyIntervalExternalRegret_combcp_eq {d m T K H : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : IsUniformCombActionSet m A) (hK : 1 ≤ K) (hH : 1 ≤ H)
    {q₀ : Fin d → ℝ} (hq₀_mem : q₀ ∈ scaledActionPolytope m A) (hq₀_pos : ∀ i, 0 < q₀ i)
    {μ : PMF A} (hμ : IsSpanningExplorationDist A μ) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (η : Fin K → ℝ) {decomp : (Fin d → ℝ) → PMF A}
    (hdecomp : IsPolytopeDecomp m A decomp)
    {proj : (Fin d → ℝ) → (Fin d → ℝ)} (hproj : IsPolytopeKLProj m A proj)
    (R : Fin T → Fin d → ℝ) (k : Fin K) (l : ℕ) {Mstar : Fin d → ℝ} (hMstar : Mstar ∈ A)
    (hMstar_opt : (∑ h : Fin H, dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) Mstar) =
      A.sup' hA.nonempty
        (fun M ↦ ∑ h : Fin H, dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) M)) :
    let scaleAlg := lazyComBCPScaleAlg (H := H) q₀ μ hγ0.le hγ1 η decomp proj
    let master := multiScaleMasterLearner T K H hK hH scaleAlg
    let qstar : Fin d → ℝ := (m : ℝ)⁻¹ • Mstar
    let qh := fun h : Fin H ↦ lazyComBCPMetaState hK hH q₀ μ hγ0.le hγ1 η decomp proj R k l h
    lazyIntervalExternalRegret hA.nonempty T K H hK hH scaleAlg k l R =
      (m : ℝ) * ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
          ∑ h : Fin H, dotProduct (qstar - qh h ω)
            (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω) +
        γ * (∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
          ∑ h : Fin H,
            (dotProduct ((m : ℝ) • qh h ω) (aggTrueReward T H (k.1 + 1) l h.1 R) -
              ∑ M : A, (μ M).toReal * dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) M.1)) := by
  intro scaleAlg master qstar qh
  have : Nonempty A := hA.nonempty.to_subtype
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hA.one_le)
  have hM_eq : Mstar = (m : ℝ) • qstar := by simp [qstar, smul_smul, hm0]
  have hdecomp_eq : ∀ h : Fin H, ∀ ω : Fin T → A,
      ∑ M : A, (decomp (qh h ω) M).toReal * dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) M.1 =
        dotProduct ((m : ℝ) • qh h ω) (aggTrueReward T H (k.1 + 1) l h.1 R) := fun h ω ↦ by
    have hq_mem : qh h ω ∈ scaledActionPolytope m A :=
      (lazyComBCPState_mem_and_pos hA.toIsCombActionSet hq₀_mem hq₀_pos (η k) hproj h.1 _).1
    have hd := (isPolytopeDecomp_iff.mp hdecomp) (qh h ω) hq_mem
    calc ∑ M : A, (decomp (qh h ω) M).toReal * dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) M.1
        = dotProduct (∑ M : A, (decomp (qh h ω) M).toReal • M.1)
            (aggTrueReward T H (k.1 + 1) l h.1 R) := by
          rw [sum_dotProduct]
          exact Finset.sum_congr rfl fun M _ ↦ by
            rw [smul_dotProduct, smul_eq_mul, dotProduct_comm M.1]
      _ = dotProduct ((m : ℝ) • qh h ω) (aggTrueReward T H (k.1 + 1) l h.1 R) := by rw [hd]
  have hpol_eq : ∀ h : Fin H, ∀ ω : Fin T → A,
      ∑ M : A, (scaleMetaDayPolicy K H hK hH scaleAlg R k l h ω M).toReal *
          dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) M.1 =
        (1 - γ) * dotProduct ((m : ℝ) • qh h ω) (aggTrueReward T H (k.1 + 1) l h.1 R) +
          γ * ∑ M : A, (μ M).toReal * dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) M.1 := by
    intro h ω
    have hmix : scaleMetaDayPolicy K H hK hH scaleAlg R k l h ω =
        mixPMF hγ0.le hγ1 (decomp (qh h ω)) μ := by
      dsimp only [scaleAlg]
      rw [scaleMetaDayPolicy_def, lazyComBCPScaleAlg_apply, lazyComBCPPolicy_apply]
      rfl
    rw [hmix]
    simp_rw [toReal_mixPMF_apply, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum,
      hdecomp_eq h ω]
  have hunbias := bcp_properties_unbiased hA.toIsCombActionSet hK hH hq₀_mem hq₀_pos hμ hγ0 hγ1
    η decomp hproj R k l
  have hsurrogate :
      (m : ℝ) * ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
          ∑ h : Fin H, dotProduct (qstar - qh h ω)
            (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω) =
        (∑ h : Fin H, dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) Mstar) -
          ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
            ∑ h : Fin H, dotProduct ((m : ℝ) • qh h ω) (aggTrueReward T H (k.1 + 1) l h.1 R) := by
    have hsplit_est :
        ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
            ∑ h : Fin H, dotProduct (qstar - qh h ω)
              (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω) =
          (∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
              ∑ h : Fin H, dotProduct qstar
                (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω)) -
            ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
              ∑ h : Fin H, dotProduct (qh h ω)
                (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω) := by
      simp_rw [sub_dotProduct, Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib]
    have hqstar_unbias :
        (m : ℝ) * ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
            ∑ h : Fin H, dotProduct qstar (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω) =
          ∑ h : Fin H, dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) Mstar := by
      have hl :
          ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
              ∑ h : Fin H, dotProduct qstar
                (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω) =
            ∑ h : Fin H, ∑ t ∈ metaDayRounds T H (k.1 + 1) l h.1,
              ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
                dotProduct qstar (multiScaleBroadcastEst T K H hK hH scaleAlg R ω t) := by
        simp_rw [aggEstReward_def, dotProduct_sum, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun h _ ↦ Finset.sum_comm
      have hr :
          ∑ h : Fin H, dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) Mstar =
            (m : ℝ) * ∑ h : Fin H, ∑ t ∈ metaDayRounds T H (k.1 + 1) l h.1,
              dotProduct qstar (R t) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        rw [Finset.mul_sum, dotProduct_aggTrueReward]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [hM_eq, dotProduct_smul, smul_eq_mul, dotProduct_comm qstar]
      rw [hl, hr]
      congr 1
      refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
      have hdom : ∀ (k' : Fin K) (l' : ℕ) (h' : Fin H) (prev : Fin h'.1 → Fin d → ℝ) (M : A),
          γ * (μ M).toReal ≤ (scaleAlg k' l' h' prev M).toReal := fun k' _ h' prev M ↦
        lazyComBCPPolicy_ge_mul_exploration q₀ μ hγ0.le hγ1 (η k') decomp proj h' prev M
      have ht_eq :
          ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
              dotProduct qstar (multiScaleBroadcastEst T K H hK hH scaleAlg R ω t) =
            ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
              ∑ M : A, (banditStepKernel master R t (takePrefix t ω) M).toReal *
                dotProduct qstar (rewardEstimate (banditStepKernel master R t (takePrefix t ω))
                  (dotProduct (R t) M.1) M.1) := by
        simp_rw [multiScaleBroadcastEst_def]
        exact expect_bandit_cond_step master R t
          (fun hist M ↦ dotProduct qstar
            (rewardEstimate (banditStepKernel master R t hist) (dotProduct (R t) M.1) M.1))
      rw [ht_eq]
      have hinner : ∀ ω : Fin T → A,
          ∑ M : A, (banditStepKernel master R t (takePrefix t ω) M).toReal *
              dotProduct qstar (rewardEstimate (banditStepKernel master R t (takePrefix t ω))
                (dotProduct (R t) M.1) M.1) =
            dotProduct qstar (R t) := fun ω ↦
        sum_pmf_dotProduct_rewardEstimate_eq_of_mem_span hγ0
          (masterStepKernel_ge_mul_exploration hK hH hdom R t ω) hμ (R t)
          (mem_span_of_mem_scaledActionPolytope (mem_scaledActionPolytope_of_mem hMstar))
      simp_rw [hinner, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    rw [hsplit_est, mul_sub, hqstar_unbias]
    congr 1
    dsimp only [master, scaleAlg, qh] at hunbias ⊢
    rw [hunbias, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [smul_dotProduct, smul_eq_mul]
  let A_sum : ℝ := ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
    ∑ h : Fin H, dotProduct ((m : ℝ) • qh h ω) (aggTrueReward T H (k.1 + 1) l h.1 R)
  let B_sum : ℝ := ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
    ∑ h : Fin H, ∑ M : A, (μ M).toReal * dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) M.1
  have hlearn_split :
      (∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
        ∑ h : Fin H, ∑ M : A,
          (scaleMetaDayPolicy K H hK hH scaleAlg R k l h ω M).toReal *
            dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) M.1) =
        (1 - γ) * A_sum + γ * B_sum := by
    simp_rw [hpol_eq, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
    congr 1
    · dsimp only [A_sum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [← Finset.mul_sum, mul_left_comm]
    · dsimp only [B_sum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [← Finset.mul_sum, mul_left_comm]
  have hmix_diff :
      ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
          ∑ h : Fin H,
            (dotProduct ((m : ℝ) • qh h ω) (aggTrueReward T H (k.1 + 1) l h.1 R) -
              ∑ M : A, (μ M).toReal * dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) M.1) =
        A_sum - B_sum := by
    simp_rw [Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib]
    rfl
  rw [lazyIntervalExternalRegret_def, ← hMstar_opt, hsurrogate, hlearn_split, hmix_diff]
  dsimp only [A_sum, B_sum]
  ring

/-- **Repaired Proposition 3.11 (`prop: combcp_`)**: for every scale `k : Fin K`, interval `l`, and
any optimal hindsight action `Mstar ∈ A`,
`lazyIntervalExternalRegret ≤ m 𝔼[∑ h, (q* - q_h) · X̃_h] + γ H^{k.1} H`
(repairing `+ γ H^{k-1}` in `5-combcp.tex:122` to `+ γ H^k`, matching `appendix.tex:576`). -/
theorem prop_combcp_repaired {d m T K H : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : IsUniformCombActionSet m A) (hK : 1 ≤ K) (hH : 1 ≤ H)
    {q₀ : Fin d → ℝ} (hq₀_mem : q₀ ∈ scaledActionPolytope m A) (hq₀_pos : ∀ i, 0 < q₀ i)
    {μ : PMF A} (hμ : IsSpanningExplorationDist A μ) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (η : Fin K → ℝ) {decomp : (Fin d → ℝ) → PMF A}
    (hdecomp : IsPolytopeDecomp m A decomp)
    {proj : (Fin d → ℝ) → (Fin d → ℝ)} (hproj : IsPolytopeKLProj m A proj)
    {R : Fin T → Fin d → ℝ} (hR : IsValidRewardSeq A R) (k : Fin K) (l : ℕ)
    {Mstar : Fin d → ℝ} (hMstar : Mstar ∈ A)
    (hMstar_opt : (∑ h : Fin H, dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) Mstar) =
      A.sup' hA.nonempty
        (fun M ↦ ∑ h : Fin H, dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) M)) :
    let scaleAlg := lazyComBCPScaleAlg (H := H) q₀ μ hγ0.le hγ1 η decomp proj
    let master := multiScaleMasterLearner T K H hK hH scaleAlg
    let qstar : Fin d → ℝ := (m : ℝ)⁻¹ • Mstar
    let qh := fun h : Fin H ↦ lazyComBCPMetaState hK hH q₀ μ hγ0.le hγ1 η decomp proj R k l h
    lazyIntervalExternalRegret hA.nonempty T K H hK hH scaleAlg k l R ≤
      (m : ℝ) * ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
          ∑ h : Fin H, dotProduct (qstar - qh h ω)
            (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω) +
        γ * ((H : ℝ) ^ k.1) * (H : ℝ) := by
  intro scaleAlg master qstar qh
  rw [lazyIntervalExternalRegret_combcp_eq hA hK hH hq₀_mem hq₀_pos hμ hγ0 hγ1 η hdecomp hproj
    R k l hMstar hMstar_opt]
  have : Nonempty A := hA.nonempty.to_subtype
  have hmix_le : ∀ ω : Fin T → A,
      ∑ h : Fin H,
        (dotProduct ((m : ℝ) • qh h ω) (aggTrueReward T H (k.1 + 1) l h.1 R) -
          ∑ M : A, (μ M).toReal * dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) M.1) ≤
        ((H : ℝ) ^ k.1) * (H : ℝ) := by
    intro ω
    calc ∑ h : Fin H,
          (dotProduct ((m : ℝ) • qh h ω) (aggTrueReward T H (k.1 + 1) l h.1 R) -
            ∑ M : A, (μ M).toReal * dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) M.1)
        ≤ ∑ _h : Fin H, ((H : ℝ) ^ k.1) := by
          refine Finset.sum_le_sum fun h _ ↦ ?_
          have hmq_mem : (m : ℝ) • qh h ω ∈ actionConvexHull A :=
            smul_mem_actionConvexHull_of_mem_scaledActionPolytope hA
              (lazyComBCPState_mem_and_pos hA.toIsCombActionSet hq₀_mem hq₀_pos (η k) hproj h.1 _).1
          have hmq_le : dotProduct ((m : ℝ) • qh h ω) (aggTrueReward T H (k.1 + 1) l h.1 R) ≤
              (H : ℝ) ^ k.1 := by
            rw [dotProduct_comm]
            calc dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) ((m : ℝ) • qh h ω)
                ≤ A.sup' hA.nonempty
                    (fun M ↦ dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) M) :=
                  dotProduct_le_sup'_of_mem_actionConvexHull hA.nonempty _ hmq_mem
              _ ≤ (H : ℝ) ^ k.1 := by
                  refine Finset.sup'_le hA.nonempty _ fun M hM ↦ ?_
                  exact (dotProduct_aggTrueReward_bounds hR hM).2.trans_eq (by simp)
          have hμ_nonneg :
              0 ≤ ∑ M : A, (μ M).toReal * dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) M.1 :=
            Finset.sum_nonneg fun M _ ↦
              mul_nonneg ENNReal.toReal_nonneg (dotProduct_aggTrueReward_bounds hR M.2).1
          linarith
      _ = ((H : ℝ) ^ k.1) * (H : ℝ) := by simp [mul_comm]
  have hsum_le :
      ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
          ∑ h : Fin H,
            (dotProduct ((m : ℝ) • qh h ω) (aggTrueReward T H (k.1 + 1) l h.1 R) -
              ∑ M : A, (μ M).toReal * dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) M.1) ≤
        ((H : ℝ) ^ k.1) * (H : ℝ) := by
    calc _ ≤ ∑ ω : Fin T → A,
              (banditTrajectoryPMF master R ω).toReal * (((H : ℝ) ^ k.1) * (H : ℝ)) :=
          Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (hmix_le ω) ENNReal.toReal_nonneg
      _ = ((H : ℝ) ^ k.1) * (H : ℝ) := by
          rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left hsum_le hγ0.le]

end Papers.arxiv_2602_02087
