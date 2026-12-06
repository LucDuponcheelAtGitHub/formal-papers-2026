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

public import Papers.arxiv_2602_02087.ComBCPBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# `Lazy-ComBCP` No-External-Regret Bounds and $m$-Set Spectral Initialization

This module formalizes Theorem 3.9 (`thm:combcp_no_regret_`) — surrogate, general,
eigenvalue-parameterized, and spanner-initialized external-regret guarantees for `Lazy-ComBCP` —
together with the uniform spectral lower bound and polytope initialization properties for $m$-sets
`mSetActions d m` of Kontogiannis, Pollatos, Mertikopoulos, and Panageas, *Efficient Swap Regret
Minimization in Combinatorial Bandits* (`arXiv:2602.02087v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2602_02087.combcp_surrogate_regret_le`: primal OMD surrogate regret bound on
  `scaledActionPolytope m A`.
- `Papers.arxiv_2602_02087.thm_combcp_no_regret_general`: general external-regret bound
  parameterized by `q₀`, `μ`, `C`, `γ`, `η'`.
- `Papers.arxiv_2602_02087.thm_combcp_no_regret_of_eig`,
  `Papers.arxiv_2602_02087.thm_combcp_no_regret`: external-regret bound
  $3 H^{k-1} H^{2/3} d^3 m^{3/2} \log d$ for `Lazy-ComBCP` (`thm:combcp_no_regret_`).
- `Papers.arxiv_2602_02087.minEigenvalue_mSetUniformPMF_ge`,
  `Papers.arxiv_2602_02087.inv_dim_mem_scaledActionPolytope_mSetActions`: spectral lower bound
  $1/d \le \lambda_{\min}(\Sigma(\mu_{\mathrm{unif}}))$ and uniform polytope membership
  $[1/d, \dots, 1/d] \in \mathcal{P}$ for $m$-sets.

## Source correspondence

- `5-combcp.tex:98–100` & `appendix.tex:561–625`:
  `combcp_surrogate_regret_le`, `thm_combcp_no_regret_general`, `thm_combcp_no_regret`.

## Formalization Notes

- As established in `SpectralVariance.lean`
  (`exists_uniformCombActionSet_spanner_minEigenvalue_lt`) and `ComBCPCounterexample.lean`
  (`exists_uniformCombActionSet_john_inv_dim_not_mem_polytope`), the spanner minimum-eigenvalue
  bound $1 / (4 d^3)$ requires the John-type condition
  $\exists \mu', 1/d \le \lambda_{\min}(\Sigma(\mu'))$, and Algorithm 2's initialization
  $q_0 = [1/d, \dots, 1/d]$ requires $q_0 \in \mathcal{P}$; both are explicit hypotheses of
  `thm_combcp_no_regret` and are discharged unconditionally for $m$-sets by
  `minEigenvalue_mSetUniformPMF_ge` and `inv_dim_mem_scaledActionPolytope_mSetActions`.
-/

public section

open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2602_02087

private theorem log_two_gt_half_ext : (1 : ℝ) / 2 < Real.log 2 := by
  linarith [Real.log_two_gt_d9]

private theorem mul_sqrt_eq_rpow_three_halves {x : ℝ} (hx : 0 ≤ x) :
    x * Real.sqrt x = x ^ ((3 : ℝ) / 2) := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp [Real.zero_rpow (by norm_num : ((3 : ℝ) / 2) ≠ 0)]
  · rw [Real.sqrt_eq_rpow]
    conv_lhs => arg 1; rw [← Real.rpow_one x]
    rw [← Real.rpow_add hpos]
    norm_num

/-- Primal OMD surrogate regret bound for `Lazy-ComBCP` (`appendix.tex:578–595`). -/
theorem combcp_surrogate_regret_le {d m T K H : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : IsUniformCombActionSet m A) (hd : 1 ≤ d) (hK : 1 ≤ K) (hH : 1 ≤ H)
    {q₀ : Fin d → ℝ} (hq₀_mem : q₀ ∈ scaledActionPolytope m A) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hq₀_ge : ∀ i, c₀ ≤ q₀ i)
    {μ : PMF A} {C γ η' : ℝ} (hC : 0 < C) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hη' : 0 < η')
    (hμ : IsSpanningExplorationDist A μ)
    (hμ_eig : 1 / (C ^ 2 * (d : ℝ) ^ 3) ≤ minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ))
    (hη'_le : η' ≤ γ / (C ^ 2 * (d : ℝ) ^ 3 * Real.sqrt (m : ℝ)))
    (decomp : (Fin d → ℝ) → PMF A)
    {proj : (Fin d → ℝ) → (Fin d → ℝ)} (hproj : IsPolytopeKLProj m A proj)
    {R : Fin T → Fin d → ℝ} (hR : IsValidRewardSeq A R) (k : Fin K) (l : ℕ)
    {Mstar : Fin d → ℝ} (hMstar : Mstar ∈ A) :
    let η : Fin K → ℝ := fun j ↦ η' / (H : ℝ) ^ j.1
    let scaleAlg := lazyComBCPScaleAlg (H := H) q₀ μ hγ0.le hγ1 η decomp proj
    let master := multiScaleMasterLearner T K H hK hH scaleAlg
    let qstar : Fin d → ℝ := (m : ℝ)⁻¹ • Mstar
    let qh := fun h : Fin H ↦ lazyComBCPMetaState hK hH q₀ μ hγ0.le hγ1 η decomp proj R k l h
    (m : ℝ) * ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
        ∑ h : Fin H, dotProduct (qstar - qh h ω)
          (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω) ≤
      (H : ℝ) ^ k.1 *
        (η' * (H : ℝ) * (m : ℝ) * (d : ℝ) ^ 4 * C ^ 2 / γ +
          (m : ℝ) * Real.log c₀⁻¹ / η') := by
  intro η scaleAlg master qstar qh
  have : Nonempty A := hA.nonempty.to_subtype
  have hq₀_pos : ∀ i, 0 < q₀ i := fun i ↦ lt_of_lt_of_le hc₀ (hq₀_ge i)
  have hq₀_sum : ∑ i : Fin d, q₀ i = 1 := sum_eq_one_of_mem_scaledActionPolytope hA hq₀_mem
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hA.one_le
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hHk_pos : (0 : ℝ) < (H : ℝ) ^ k.1 := pow_pos hH_pos k.1
  have hηk_pos : 0 < η k := div_pos hη' hHk_pos
  have hdom : ∀ (k' : Fin K) (l' : ℕ) (h' : Fin H) (prev : Fin h'.1 → Fin d → ℝ) (M : A),
      γ * (μ M).toReal ≤ (scaleAlg k' l' h' prev M).toReal := fun k' l' h' prev M ↦ by
    dsimp only [scaleAlg]
    rw [lazyComBCPScaleAlg_apply]
    exact lazyComBCPPolicy_ge_mul_exploration q₀ μ hγ0.le hγ1 (η k') decomp proj h' prev M
  have hqstar_mem : qstar ∈ scaledActionPolytope m A := mem_scaledActionPolytope_of_mem hMstar
  have hstep_le : ∀ (ω : Fin T → A) (h : Fin H) (i : Fin d),
      η k * aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω i ≤ 1 := by
    intro ω h i
    have hbd := (bcp_properties_bounded_of_inv_cube hA.toIsCombActionSet hd hK hH hγ0 hC hμ
      hμ_eig hdom hR ω k l h).1 i
    have hX_le : aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω i ≤
        C ^ 2 * (H : ℝ) ^ k.1 * (d : ℝ) ^ 3 * Real.sqrt (m : ℝ) / γ :=
      (le_abs_self _).trans hbd
    have hηk_le : η k ≤ γ / (C ^ 2 * (H : ℝ) ^ k.1 * (d : ℝ) ^ 3 * Real.sqrt (m : ℝ)) := by
      dsimp only [η]
      rw [div_le_div_iff₀ hHk_pos (by positivity)]
      calc η' * (C ^ 2 * (H : ℝ) ^ k.1 * (d : ℝ) ^ 3 * Real.sqrt (m : ℝ))
          = (η' * (C ^ 2 * (d : ℝ) ^ 3 * Real.sqrt (m : ℝ))) * (H : ℝ) ^ k.1 := by ring
        _ ≤ γ * (H : ℝ) ^ k.1 :=
            mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mp hη'_le) hHk_pos.le
    have hstep_le_rhs :
        η k * aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω i ≤
          (γ / (C ^ 2 * (H : ℝ) ^ k.1 * (d : ℝ) ^ 3 * Real.sqrt (m : ℝ))) *
            (C ^ 2 * (H : ℝ) ^ k.1 * (d : ℝ) ^ 3 * Real.sqrt (m : ℝ) / γ) := by
      by_cases hneg : 0 ≤ aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω i
      · exact mul_le_mul hηk_le hX_le hneg (by positivity)
      · push Not at hneg
        have h1 : η k * aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω i ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hηk_pos.le hneg.le
        have h2 : 0 ≤ (γ / (C ^ 2 * (H : ℝ) ^ k.1 * (d : ℝ) ^ 3 * Real.sqrt (m : ℝ))) *
            (C ^ 2 * (H : ℝ) ^ k.1 * (d : ℝ) ^ 3 * Real.sqrt (m : ℝ) / γ) := by positivity
        linarith
    calc η k * aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω i
        ≤ (γ / (C ^ 2 * (H : ℝ) ^ k.1 * (d : ℝ) ^ 3 * Real.sqrt (m : ℝ))) *
            (C ^ 2 * (H : ℝ) ^ k.1 * (d : ℝ) ^ 3 * Real.sqrt (m : ℝ) / γ) := hstep_le_rhs
      _ = 1 := by field_simp [hγ0.ne', hC.ne', hHk_pos.ne', hd_pos.ne', hm_pos.ne']
  have htraj : ∀ ω : Fin T → A,
      ∑ h : Fin H, dotProduct (qstar - qh h ω)
          (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω) ≤
        η k * ∑ h : Fin H, dotProduct (qh h ω)
            (fun i ↦ (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω i) ^ 2) +
          genKLDivergence qstar q₀ / η k := by
    intro ω
    let X : ℕ → Fin d → ℝ := fun h' ↦ aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h' R ω
    have hqh_seq : ∀ h : Fin H, qh h ω = lazyComBCPSeq q₀ (η k) proj X h.1 := fun h ↦ by
      dsimp only [qh]
      rw [lazyComBCPMetaState_def]
      exact lazyComBCPState_eq_seq q₀ (η k) proj X h.1 _ (fun _ ↦ rfl)
    simp_rw [hqh_seq]
    exact omd_regret_le hA.toIsCombActionSet hq₀_mem hq₀_pos hηk_pos hproj X
      (fun h i ↦ hstep_le ω h i) hqstar_mem
  have hexp_omd :
      ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
          ∑ h : Fin H, dotProduct (qstar - qh h ω)
            (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω) ≤
        η k * ∑ h : Fin H, ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
            dotProduct (qh h ω)
              (fun i ↦ (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω i) ^ 2) +
          genKLDivergence qstar q₀ / η k := by
    calc ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
            ∑ h : Fin H, dotProduct (qstar - qh h ω)
              (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω)
        ≤ ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
            (η k * ∑ h : Fin H, dotProduct (qh h ω)
              (fun i ↦ (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω i) ^ 2) +
              genKLDivergence qstar q₀ / η k) :=
          Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (htraj ω) ENNReal.toReal_nonneg
      _ = η k * ∑ h : Fin H, ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
            dotProduct (qh h ω)
              (fun i ↦ (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω i) ^ 2) +
            genKLDivergence qstar q₀ / η k := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one,
            one_mul]
          congr 1
          simp_rw [mul_left_comm _ (η k), ← Finset.mul_sum, Finset.mul_sum]
          rw [Finset.sum_comm]
  have hvar_sum :
      ∑ h : Fin H, ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
          dotProduct (qh h ω)
            (fun i ↦ (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω i) ^ 2) ≤
        (H : ℝ) * (C ^ 2 * (H : ℝ) ^ (2 * k.1) * (d : ℝ) ^ 4 / γ) := by
    calc ∑ h : Fin H, ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
            dotProduct (qh h ω)
              (fun i ↦ (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω i) ^ 2)
        ≤ ∑ _h : Fin H, (C ^ 2 * (H : ℝ) ^ (2 * k.1) * (d : ℝ) ^ 4 / γ) :=
          Finset.sum_le_sum fun h _ ↦ lem_combcp_bounded_variance_of_inv_cube hA hd hK hH
            hq₀_mem hq₀_pos hγ0 hγ1 hC hμ hμ_eig η decomp hproj hR k l h
      _ = (H : ℝ) * (C ^ 2 * (H : ℝ) ^ (2 * k.1) * (d : ℝ) ^ 4 / γ) := by simp
  have hkl_le : genKLDivergence qstar q₀ ≤ Real.log c₀⁻¹ :=
    genKLDivergence_le_log_inv_of_ge hA hMstar hc₀ hq₀_ge hq₀_sum
  have hcomb :
      (m : ℝ) * ∑ ω : Fin T → A, (banditTrajectoryPMF master R ω).toReal *
          ∑ h : Fin H, dotProduct (qstar - qh h ω)
            (aggEstReward T K H hK hH scaleAlg (k.1 + 1) l h.1 R ω) ≤
        (m : ℝ) * (η k * ((H : ℝ) * (C ^ 2 * (H : ℝ) ^ (2 * k.1) * (d : ℝ) ^ 4 / γ)) +
          Real.log c₀⁻¹ / η k) := by
    refine mul_le_mul_of_nonneg_left ?_ hm_pos.le
    exact hexp_omd.trans (add_le_add
      (mul_le_mul_of_nonneg_left hvar_sum hηk_pos.le)
      (div_le_div_of_nonneg_right hkl_le hηk_pos.le))
  refine hcomb.trans_eq ?_
  dsimp only [η]
  rw [two_mul, pow_add]
  field_simp [hHk_pos.ne', hγ0.ne', hη'.ne']

/-- General external-regret bound for `Lazy-ComBCP` (`appendix.tex:594`) with arbitrary positive
initial vector `q₀ ∈ scaledActionPolytope m A` (`∀ i, c₀ ≤ q₀ i`), exploration distribution `μ`
with `1 / (C^2 d^3) ≤ λ_min(Σ(μ))`, mixing rate `γ`, and scale step size `η k = η' / H^{k.1}`. -/
theorem thm_combcp_no_regret_general {d m T K H : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : IsUniformCombActionSet m A) (hd : 1 ≤ d) (hK : 1 ≤ K) (hH : 1 ≤ H)
    {q₀ : Fin d → ℝ} (hq₀_mem : q₀ ∈ scaledActionPolytope m A) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hq₀_ge : ∀ i, c₀ ≤ q₀ i)
    {μ : PMF A} {C γ η' : ℝ} (hC : 0 < C) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hη' : 0 < η')
    (hμ : IsSpanningExplorationDist A μ)
    (hμ_eig : 1 / (C ^ 2 * (d : ℝ) ^ 3) ≤ minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ))
    (hη'_le : η' ≤ γ / (C ^ 2 * (d : ℝ) ^ 3 * Real.sqrt (m : ℝ)))
    (decomp : (Fin d → ℝ) → PMF A) (hdecomp : IsPolytopeDecomp m A decomp)
    (proj : (Fin d → ℝ) → (Fin d → ℝ)) (hproj : IsPolytopeKLProj m A proj)
    {R : Fin T → Fin d → ℝ} (hR : IsValidRewardSeq A R) (k : Fin K) (l : ℕ) :
    let η : Fin K → ℝ := fun j ↦ η' / (H : ℝ) ^ j.1
    let scaleAlg := lazyComBCPScaleAlg (H := H) q₀ μ hγ0.le hγ1 η decomp proj
    lazyIntervalExternalRegret hA.nonempty T K H hK hH scaleAlg k l R ≤
      (H : ℝ) ^ k.1 *
        (η' * (H : ℝ) * (m : ℝ) * (d : ℝ) ^ 4 * C ^ 2 / γ +
          (m : ℝ) * Real.log c₀⁻¹ / η' + γ * (H : ℝ)) := by
  intro η scaleAlg
  obtain ⟨Mstar, hMstar, hMstar_opt⟩ := Finset.exists_mem_eq_sup' hA.nonempty
    (fun M ↦ ∑ h : Fin H, dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) M)
  have hq₀_pos : ∀ i, 0 < q₀ i := fun i ↦ lt_of_lt_of_le hc₀ (hq₀_ge i)
  have hprop := prop_combcp_repaired hA hK hH hq₀_mem hq₀_pos hμ hγ0 hγ1 η hdecomp hproj hR k l
    hMstar hMstar_opt.symm
  have hsur := combcp_surrogate_regret_le hA hd hK hH hq₀_mem hc₀ hq₀_ge hC hγ0 hγ1 hη' hμ
    hμ_eig hη'_le decomp hproj hR k l hMstar
  linarith [hprop, hsur]

private theorem lazyIntervalExternalRegret_trivial_le {d T K H : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : A.Nonempty) (hK : 1 ≤ K) (hH : 1 ≤ H)
    (scaleAlg : (k : Fin K) → (l : ℕ) → LazyIntervalPolicy A H)
    {R : Fin T → Fin d → ℝ} (hR : IsValidRewardSeq A R) (k : Fin K) (l : ℕ) :
    lazyIntervalExternalRegret hA T K H hK hH scaleAlg k l R ≤ (H : ℝ) ^ k.1 * (H : ℝ) := by
  have : Nonempty A := hA.to_subtype
  rw [lazyIntervalExternalRegret_def]
  have hsup : A.sup' hA (fun Mstar ↦ ∑ h : Fin H, dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R)
      Mstar) ≤ (H : ℝ) ^ k.1 * (H : ℝ) := by
    refine Finset.sup'_le hA _ fun M hM ↦ ?_
    calc ∑ h : Fin H, dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) M
        ≤ ∑ _h : Fin H, (H : ℝ) ^ k.1 :=
          Finset.sum_le_sum fun h _ ↦ (dotProduct_aggTrueReward_bounds hR hM).2.trans_eq (by simp)
      _ = (H : ℝ) ^ k.1 * (H : ℝ) := by simp [mul_comm]
  have hpol : 0 ≤ ∑ ω : Fin T → A,
      (banditTrajectoryPMF (multiScaleMasterLearner T K H hK hH scaleAlg) R ω).toReal *
        ∑ h : Fin H, ∑ M : A, (scaleMetaDayPolicy K H hK hH scaleAlg R k l h ω M).toReal *
          dotProduct (aggTrueReward T H (k.1 + 1) l h.1 R) M.1 :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg <|
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun M _ ↦
        mul_nonneg ENNReal.toReal_nonneg (dotProduct_aggTrueReward_bounds hR M.2).1
  linarith

private theorem combcp_coeff_sum_le {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m) :
    4 * (d : ℝ) * Real.sqrt (m : ℝ) +
        (d : ℝ) ^ 3 * (m : ℝ) ^ ((3 : ℝ) / 2) * Real.log (d : ℝ) + 1 ≤
      3 * (d : ℝ) ^ 3 * (m : ℝ) ^ ((3 : ℝ) / 2) * Real.log (d : ℝ) := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlogd : (1 : ℝ) / 2 ≤ Real.log (d : ℝ) :=
    (log_two_gt_half_ext.le).trans (Real.log_le_log (by norm_num) hd2)
  have hlogd_tight : (9 : ℝ) / 16 ≤ Real.log (d : ℝ) := by
    have h0 : (9 : ℝ) / 16 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    exact h0.le.trans (Real.log_le_log (by norm_num) hd2)
  have hsqrtm1 : 1 ≤ Real.sqrt (m : ℝ) := by
    simpa using Real.sqrt_le_sqrt hm1
  have hm32 : (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) ^ ((3 : ℝ) / 2) :=
    mul_sqrt_eq_rpow_three_halves (by linarith)
  have h4d : 4 * (d : ℝ) ≤ (d : ℝ) ^ 3 := by
    calc 4 * (d : ℝ) ≤ (d : ℝ) ^ 2 * (d : ℝ) :=
          mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
      _ = (d : ℝ) ^ 3 := by ring
  have hsqrt_le : Real.sqrt (m : ℝ) ≤ (m : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [← hm32]; nlinarith
  have hterm1 : 4 * (d : ℝ) * Real.sqrt (m : ℝ) ≤ (d : ℝ) ^ 3 * (m : ℝ) ^ ((3 : ℝ) / 2) :=
    mul_le_mul h4d hsqrt_le (Real.sqrt_nonneg _) (by positivity)
  have hterm2 : (8 : ℝ) ≤ (d : ℝ) ^ 3 * (m : ℝ) ^ ((3 : ℝ) / 2) := by
    have hd8 : (8 : ℝ) ≤ (d : ℝ) ^ 3 := by nlinarith
    have hm32_ge1 : 1 ≤ (m : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [← hm32]; nlinarith
    nlinarith
  have h98 : 4 * (d : ℝ) * Real.sqrt (m : ℝ) + 1 ≤
      (9 : ℝ) / 8 * ((d : ℝ) ^ 3 * (m : ℝ) ^ ((3 : ℝ) / 2)) := by linarith
  have hmul : (9 : ℝ) / 8 * ((d : ℝ) ^ 3 * (m : ℝ) ^ ((3 : ℝ) / 2)) ≤
      2 * ((d : ℝ) ^ 3 * (m : ℝ) ^ ((3 : ℝ) / 2) * Real.log (d : ℝ)) := by
    have hnn : 0 ≤ (d : ℝ) ^ 3 * (m : ℝ) ^ ((3 : ℝ) / 2) := by positivity
    nlinarith
  linarith

/-- External-regret bound for `Lazy-ComBCP` given any spanning exploration distribution `μ`
with `1 / (4 d^3) ≤ λ_min(Σ(μ))` and `(fun _ ↦ 1 / d) ∈ scaledActionPolytope m A`. -/
theorem thm_combcp_no_regret_of_eig {d m T K H : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : IsUniformCombActionSet m A) (hd : 2 ≤ d) (hK : 1 ≤ K) (hH : 1 ≤ H)
    (hq₀_mem : (fun _ : Fin d ↦ (d : ℝ)⁻¹) ∈ scaledActionPolytope m A)
    {μ : PMF A} (hμ : IsSpanningExplorationDist A μ)
    (hμ_eig : 1 / (4 * (d : ℝ) ^ 3) ≤ minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ))
    (decomp : (Fin d → ℝ) → PMF A) (hdecomp : IsPolytopeDecomp m A decomp)
    (proj : (Fin d → ℝ) → (Fin d → ℝ)) (hproj : IsPolytopeKLProj m A proj)
    {R : Fin T → Fin d → ℝ} (hR : IsValidRewardSeq A R) (k : Fin K) (l : ℕ) :
    let γ : ℝ := (H : ℝ) ^ (-(1 : ℝ) / 3)
    let hγ0 : 0 ≤ γ := Real.rpow_nonneg (Nat.cast_nonneg H) _
    let hγ1 : γ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hH) (by norm_num)
    let η : Fin K → ℝ :=
      fun j ↦ ((d : ℝ) ^ 3 * Real.sqrt (m : ℝ) * (H : ℝ) ^ j.1 * (H : ℝ) ^ ((2 : ℝ) / 3))⁻¹
    let scaleAlg := lazyComBCPScaleAlg (H := H) (fun _ ↦ (d : ℝ)⁻¹) μ hγ0 hγ1 η decomp proj
    lazyIntervalExternalRegret hA.nonempty T K H hK hH scaleAlg k l R ≤
      3 * (H : ℝ) ^ k.1 * (H : ℝ) ^ ((2 : ℝ) / 3) * (d : ℝ) ^ 3 * (m : ℝ) ^ ((3 : ℝ) / 2) *
        Real.log (d : ℝ) := by
  intro γ hγ0 hγ1 η scaleAlg
  have hd1 : 1 ≤ d := le_trans (by decide : 1 ≤ 2) hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hA.one_le
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hH13_pos : (0 : ℝ) < (H : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hH_pos _
  have hH23_pos : (0 : ℝ) < (H : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hH_pos _
  have hH_split : (H : ℝ) = (H : ℝ) ^ ((2 : ℝ) / 3) * (H : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_add hH_pos]; norm_num
  have hγ_inv : γ = ((H : ℝ) ^ ((1 : ℝ) / 3))⁻¹ := by
    dsimp only [γ]
    rw [← Real.rpow_neg hH_pos.le]; congr 1; norm_num
  have hγ_pos : 0 < γ := Real.rpow_pos_of_pos hH_pos _
  by_cases hH64 : H < 64
  · have hH_le_64 : (H : ℝ) ≤ 64 := by exact_mod_cast hH64.le
    have hH13_le_4 : (H : ℝ) ^ ((1 : ℝ) / 3) ≤ 4 := by
      have h64 : (H : ℝ) ≤ (4 : ℝ) ^ (3 : ℕ) := by linarith
      calc (H : ℝ) ^ ((1 : ℝ) / 3)
          ≤ ((4 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow hH_pos.le h64 (by norm_num)
        _ = 4 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have h12_le : (4 : ℝ) ≤ 3 * (d : ℝ) ^ 3 * (m : ℝ) ^ ((3 : ℝ) / 2) * Real.log (d : ℝ) := by
      have h2 := combcp_coeff_sum_le hd hA.one_le
      have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hA.one_le
      have hsqrtm1 : 1 ≤ Real.sqrt (m : ℝ) := by simpa using Real.sqrt_le_sqrt hm1
      have h4_le : (4 : ℝ) ≤ 4 * (d : ℝ) * Real.sqrt (m : ℝ) := by nlinarith
      have hnonneg : 0 ≤ (d : ℝ) ^ 3 * (m : ℝ) ^ ((3 : ℝ) / 2) * Real.log (d : ℝ) :=
        mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
      linarith
    calc lazyIntervalExternalRegret hA.nonempty T K H hK hH scaleAlg k l R
        ≤ (H : ℝ) ^ k.1 * (H : ℝ) :=
          lazyIntervalExternalRegret_trivial_le hA.nonempty hK hH scaleAlg hR k l
      _ = (H : ℝ) ^ k.1 * (H : ℝ) ^ ((2 : ℝ) / 3) * (H : ℝ) ^ ((1 : ℝ) / 3) := by
          conv_lhs => arg 2; rw [hH_split]
          ring
      _ ≤ (H : ℝ) ^ k.1 * (H : ℝ) ^ ((2 : ℝ) / 3) *
            (3 * (d : ℝ) ^ 3 * (m : ℝ) ^ ((3 : ℝ) / 2) * Real.log (d : ℝ)) :=
          mul_le_mul_of_nonneg_left (hH13_le_4.trans h12_le) (by positivity)
      _ = 3 * (H : ℝ) ^ k.1 * (H : ℝ) ^ ((2 : ℝ) / 3) * (d : ℝ) ^ 3 * (m : ℝ) ^ ((3 : ℝ) / 2) *
            Real.log (d : ℝ) := by ring
  · push Not at hH64
    have hH13_ge4 : 4 ≤ (H : ℝ) ^ ((1 : ℝ) / 3) := by
      have h64 : (4 : ℝ) ^ (3 : ℕ) ≤ (H : ℝ) := by
        have : (64 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH64
        linarith
      calc (4 : ℝ) = ((4 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (H : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (by norm_num) h64 (by norm_num)
    let η' : ℝ := ((d : ℝ) ^ 3 * Real.sqrt (m : ℝ) * (H : ℝ) ^ ((2 : ℝ) / 3))⁻¹
    have hη' : 0 < η' := by positivity
    have hη'_le : η' ≤ γ / ((2 : ℝ) ^ 2 * (d : ℝ) ^ 3 * Real.sqrt (m : ℝ)) := by
      have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
      rw [hγ_inv, le_div_iff₀ (by positivity)]
      have hmul_eq :
          η' * ((2 : ℝ) ^ 2 * (d : ℝ) ^ 3 * Real.sqrt (m : ℝ)) =
            4 / (H : ℝ) ^ ((2 : ℝ) / 3) := by
        dsimp only [η']
        field_simp [hd_pos.ne', hsqrt_pos.ne', hH23_pos.ne']
        norm_num
      rw [hmul_eq, inv_eq_one_div, div_le_div_iff₀ hH23_pos hH13_pos, one_mul]
      calc 4 * (H : ℝ) ^ ((1 : ℝ) / 3)
          ≤ (H : ℝ) ^ ((1 : ℝ) / 3) * (H : ℝ) ^ ((1 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_right hH13_ge4 hH13_pos.le
        _ = (H : ℝ) ^ ((2 : ℝ) / 3) := by
            rw [← Real.rpow_add hH_pos]; congr 1; norm_num
    have hη_eq : η = fun j ↦ η' / (H : ℝ) ^ j.1 := by
      ext j; dsimp only [η, η']; ring
    have hμ_eig2 : 1 / ((2 : ℝ) ^ 2 * (d : ℝ) ^ 3) ≤
        minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ) := by
      simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using hμ_eig
    have hgen := thm_combcp_no_regret_general hA hd1 hK hH hq₀_mem (inv_pos.mpr hd_pos)
      (fun _ ↦ le_rfl) (by norm_num : (0 : ℝ) < 2) hγ_pos hγ1 hη' hμ hμ_eig2 hη'_le
      decomp hdecomp proj hproj hR k l
    have hscale_eq : scaleAlg =
        lazyComBCPScaleAlg (H := H) (fun _ ↦ (d : ℝ)⁻¹) μ hγ_pos.le hγ1
          (fun j ↦ η' / (H : ℝ) ^ j.1) decomp proj := by
      dsimp only [scaleAlg]; rw [hη_eq]
    rw [hscale_eq]
    refine hgen.trans ?_
    have hm32 : (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) ^ ((3 : ℝ) / 2) :=
      mul_sqrt_eq_rpow_three_halves hm_pos.le
    have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hm_sq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
    have h13_sq : (H : ℝ) ^ ((1 : ℝ) / 3) * (H : ℝ) ^ ((1 : ℝ) / 3) = (H : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_add hH_pos]; congr 1; norm_num
    have hH_div : (H : ℝ) / γ = (H : ℝ) ^ ((2 : ℝ) / 3) * (H : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [hγ_inv, div_inv_eq_mul]
      conv_lhs => arg 1; rw [hH_split]
      rw [mul_assoc, h13_sq]
    have ht1 :
        η' * (H : ℝ) * (m : ℝ) * (d : ℝ) ^ 4 * (2 : ℝ) ^ 2 / γ =
          (H : ℝ) ^ ((2 : ℝ) / 3) * (4 * (d : ℝ) * Real.sqrt (m : ℝ)) := by
      calc η' * (H : ℝ) * (m : ℝ) * (d : ℝ) ^ 4 * (2 : ℝ) ^ 2 / γ
          = η' * ((H : ℝ) / γ) * (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) *
              (d : ℝ) ^ 4 * 4 := by
            rw [hm_sq]; ring
        _ = ((d : ℝ) ^ 3 * Real.sqrt (m : ℝ) * (H : ℝ) ^ ((2 : ℝ) / 3))⁻¹ *
              ((H : ℝ) ^ ((2 : ℝ) / 3) * (H : ℝ) ^ ((2 : ℝ) / 3)) *
              (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) * (d : ℝ) ^ 4 * 4 := by
            dsimp only [η']; rw [hH_div]
        _ = (H : ℝ) ^ ((2 : ℝ) / 3) * (4 * (d : ℝ) * Real.sqrt (m : ℝ)) := by
            field_simp [hd_pos.ne', hsqrt_pos.ne', hH23_pos.ne']
    have ht2 :
        (m : ℝ) * Real.log ((d : ℝ)⁻¹)⁻¹ / η' =
          (H : ℝ) ^ ((2 : ℝ) / 3) *
            ((d : ℝ) ^ 3 * (m : ℝ) ^ ((3 : ℝ) / 2) * Real.log (d : ℝ)) := by
      rw [inv_inv, ← hm32]
      dsimp only [η']
      rw [div_inv_eq_mul]
      ring
    have ht3 : γ * (H : ℝ) = (H : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [hγ_inv]
      conv_lhs => arg 2; rw [hH_split]
      field_simp [hH13_pos.ne']
    have hsimpl :
        η' * (H : ℝ) * (m : ℝ) * (d : ℝ) ^ 4 * (2 : ℝ) ^ 2 / γ +
            (m : ℝ) * Real.log ((d : ℝ)⁻¹)⁻¹ / η' + γ * (H : ℝ) =
          (H : ℝ) ^ ((2 : ℝ) / 3) * (4 * (d : ℝ) * Real.sqrt (m : ℝ) +
            (d : ℝ) ^ 3 * (m : ℝ) ^ ((3 : ℝ) / 2) * Real.log (d : ℝ) + 1) := by
      rw [ht1, ht2, ht3]
      ring
    rw [hsimpl]
    calc (H : ℝ) ^ k.1 * ((H : ℝ) ^ ((2 : ℝ) / 3) * (4 * (d : ℝ) * Real.sqrt (m : ℝ) +
            (d : ℝ) ^ 3 * (m : ℝ) ^ ((3 : ℝ) / 2) * Real.log (d : ℝ) + 1))
        ≤ (H : ℝ) ^ k.1 * ((H : ℝ) ^ ((2 : ℝ) / 3) *
            (3 * (d : ℝ) ^ 3 * (m : ℝ) ^ ((3 : ℝ) / 2) * Real.log (d : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (combcp_coeff_sum_le hd hA.one_le) hH23_pos.le) (by positivity)
      _ = 3 * (H : ℝ) ^ k.1 * (H : ℝ) ^ ((2 : ℝ) / 3) * (d : ℝ) ^ 3 * (m : ℝ) ^ ((3 : ℝ) / 2) *
            Real.log (d : ℝ) := by ring

/-- **Theorem 3.9 (`thm:combcp_no_regret_`)**: for a $2$-approximate barycentric spanner `b`
satisfying John's condition `∃ μ', 1 / d ≤ λ_min(Σ(μ'))` and `q₀ = [1/d, ..., 1/d] ∈ P`,
`Lazy-ComBCP` achieves external regret at most $3 H^{k-1} H^{2/3} d^3 m^{3/2} \log d$. -/
theorem thm_combcp_no_regret {d m T K H : ℕ} {A : Finset (Fin d → ℝ)}
    (hA : IsUniformCombActionSet m A) (hd : 2 ≤ d) (hK : 1 ≤ K) (hH : 1 ≤ H)
    {b : Fin d → Fin d → ℝ}
    (hb : Optimization.IsApproxBarycentricSpanner 2 (A : Set (Fin d → ℝ)) b)
    (hspan : Submodule.span ℝ (A : Set (Fin d → ℝ)) = ⊤)
    (hjohn : ∃ μ' : PMF A,
      1 / (d : ℝ) ≤ minEigenvalue (le_trans (by decide : 1 ≤ 2) hd)
        (isHermitian_coOccurrenceMatrix μ'))
    (hq₀_mem : (fun _ : Fin d ↦ (d : ℝ)⁻¹) ∈ scaledActionPolytope m A)
    (decomp : (Fin d → ℝ) → PMF A) (hdecomp : IsPolytopeDecomp m A decomp)
    (proj : (Fin d → ℝ) → (Fin d → ℝ)) (hproj : IsPolytopeKLProj m A proj)
    {R : Fin T → Fin d → ℝ} (hR : IsValidRewardSeq A R) (k : Fin K) (l : ℕ) :
    let hd1 : 1 ≤ d := le_trans (by decide : 1 ≤ 2) hd
    let μ := spannerUniformPMF hd1 hb hspan
    let γ : ℝ := (H : ℝ) ^ (-(1 : ℝ) / 3)
    let hγ0 : 0 ≤ γ := Real.rpow_nonneg (Nat.cast_nonneg H) _
    let hγ1 : γ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hH) (by norm_num)
    let η : Fin K → ℝ :=
      fun j ↦ ((d : ℝ) ^ 3 * Real.sqrt (m : ℝ) * (H : ℝ) ^ j.1 * (H : ℝ) ^ ((2 : ℝ) / 3))⁻¹
    let scaleAlg := lazyComBCPScaleAlg (H := H) (fun _ ↦ (d : ℝ)⁻¹) μ hγ0 hγ1 η decomp proj
    lazyIntervalExternalRegret hA.nonempty T K H hK hH scaleAlg k l R ≤
      3 * (H : ℝ) ^ k.1 * (H : ℝ) ^ ((2 : ℝ) / 3) * (d : ℝ) ^ 3 * (m : ℝ) ^ ((3 : ℝ) / 2) *
        Real.log (d : ℝ) := by
  intro hd1 μ
  have hμ : IsSpanningExplorationDist A μ :=
    isSpanningExplorationDist_spannerUniformPMF hd1 hb hspan
  have hμ_eig :
      1 / (4 * (d : ℝ) ^ 3) ≤ minNonzeroEigenvalue (isHermitian_coOccurrenceMatrix μ) := by
    dsimp only [μ]
    rw [minNonzeroEigenvalue_spannerUniformPMF_eq hd1 hb hspan]
    exact spanner_minEigenvalue_ge_inv_four_cube_of_exists hd1 hb hspan hjohn
  exact thm_combcp_no_regret_of_eig hA hd hK hH hq₀_mem hμ hμ_eig decomp hdecomp proj hproj hR k l

private theorem inner_euclideanSpace_eq_dotProduct' {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ u v = dotProduct u.ofLp v.ofLp := by
  rw [PiLp.inner_apply]
  simp [dotProduct, mul_comm]

/-- Spectral lower bound $\lambda_{\min}(\Sigma(\mu_{\mathrm{unif}})) \ge 1 / d$ on the uniform
$m$-set distribution when $1 \le m < d$. -/
theorem minEigenvalue_mSetUniformPMF_ge {d m : ℕ} (hm : 1 ≤ m) (hmd : m < d) :
    let hd1 : 1 ≤ d := le_trans hm hmd.le
    1 / (d : ℝ) ≤
      minEigenvalue hd1 (isHermitian_coOccurrenceMatrix (mSetUniformPMF hm hmd.le)) := by
  intro hd1
  let hS := isHermitian_coOccurrenceMatrix (mSetUniformPMF hm hmd.le)
  obtain ⟨i, hi⟩ := exists_eigenvalue_eq_minEigenvalue hd1 hS
  let u : Fin d → ℝ := (hS.eigenvectorBasis i).ofLp
  have huu : dotProduct u u = 1 := by
    rw [← inner_euclideanSpace_eq_dotProduct', real_inner_self_eq_norm_sq,
      hS.eigenvectorBasis.orthonormal.1 i, one_pow]
  have hSu : dotProduct u (coOccurrenceMatrix (mSetUniformPMF hm hmd.le) *ᵥ u) =
      minEigenvalue hd1 hS := by
    have hmul : coOccurrenceMatrix (mSetUniformPMF hm hmd.le) *ᵥ u = hS.eigenvalues i • u := by
      simpa [u] using hS.mulVec_eigenvectorBasis i
    rw [hmul, dotProduct_smul, smul_eq_mul, huu, mul_one, hi]
  have hge := mSet_coOccurrenceMatrix_dotProduct_ge hm hmd u
  rw [huu, mul_one, hSu] at hge
  exact hge

/-- The uniform coordinate vector $[1/d, \dots, 1/d]$ lies in
`scaledActionPolytope m (mSetActions d m)` for all $1 \le m \le d$. -/
theorem inv_dim_mem_scaledActionPolytope_mSetActions {d m : ℕ} (hm : 1 ≤ m) (hmd : m ≤ d) :
    (fun _ : Fin d ↦ (d : ℝ)⁻¹) ∈ scaledActionPolytope m (mSetActions d m) := by
  have hA := isUniformCombActionSet_mSetActions hm hmd
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hm)
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp (hm.trans hmd))
  let μ := mSetUniformPMF hm hmd
  have hconv : ∑ M : mSetActions d m, (μ M).toReal • M.1 ∈ actionConvexHull (mSetActions d m) :=
    (convex_actionConvexHull _).sum_mem (fun _ _ ↦ ENNReal.toReal_nonneg) μ.sum_toReal_eq_one
      fun M _ ↦ mem_actionConvexHull_of_mem M.2
  have hvec : ∑ M : mSetActions d m, (μ M).toReal • M.1 = fun _ : Fin d ↦ (m : ℝ) / (d : ℝ) := by
    ext i
    have hdiag := coOccurrenceMatrix_mSetUniformPMF_diag hm hmd i
    rw [coOccurrenceMatrix_apply] at hdiag
    calc (∑ M : mSetActions d m, (μ M).toReal • M.1) i
        = ∑ M : mSetActions d m, (μ M).toReal * M.1 i := by
          simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      _ = ∑ M : mSetActions d m, (μ M).toReal * (M.1 i * M.1 i) :=
          Finset.sum_congr rfl fun M _ ↦ by rw [(hA.isBinary M.2).mul_self_apply i]
      _ = (m : ℝ) / (d : ℝ) := hdiag
  rw [hvec] at hconv
  rw [mem_scaledActionPolytope_iff]
  refine ⟨fun _ ↦ (m : ℝ) / (d : ℝ), hconv, ?_⟩
  ext i
  simp [div_eq_mul_inv, hm0]

end Papers.arxiv_2602_02087
