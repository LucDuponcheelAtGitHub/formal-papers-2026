module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunjin Tong, Luca-Andrei Manea, "Data
   Sharing and Competition in Learning-by-Deploying Industries: Insights from Robotics and
   Beyond", arXiv:2607.00168 (v1), https://arxiv.org/abs/2607.00168. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_00168.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# General Inverse Demand and Multi-Firm Extensions

Formalization of Sections 4.2 and 5 (`main.tex`, lines 462–526, and Figures 1–2) of Tong and
Manea (`arXiv:2607.00168v1`):

1. **General sustainability characterization**:
   - `generalVal2NoExp_eq_half_totalIndustryRevenue` and `generalExogCapPoolingDiff_eq` express
     the per-firm period-2 continuation value and period-0 pooling payoff difference in terms of
     total industry revenue $T(Q) = Q P(Q)$.
   - `generalExogCapPoolingDiff_pos_iff` and `isSustainablePooling_general_iff` prove that under
     exogenous period-1 capacity $K$ and vanishing period-2 expansion, data pooling is sustainable
     if and only if $T(2K\eta(2K)) > T(2K\eta(K))$.
2. **Local demand elasticity identity and interval criteria**:
   - `hasDerivAt_totalIndustryRevenue` and `deriv_totalIndustryRevenue_eq_elasticity` establish
     $T'(Q) = P(Q)(1 - 1/\varepsilon_D(Q))$ where $\varepsilon_D(Q) = -P(Q)/(Q P'(Q))$.
   - `generalExogCapPoolingDiff_pos_of_elastic` and `generalExogCapPoolingDiff_neg_of_inelastic`
     show via the Mean Value Theorem that pooling is sustainable when $\varepsilon_D > 1$ across
     $(2K\eta(K), 2K\eta(2K))$ and unsustainable when $\varepsilon_D < 1$ across that interval.
3. **Closed-form specializations and representative demand shapes**:
   - Linear demand (`generalExogCapPoolingDiff_linear`, `generalExogCapPoolingDiff_linear_pos_iff`)
     recovers the closed-form slope threshold $b^\star(K)$.
   - Isoelastic demand $P(Q) = A Q^{-1/\varepsilon}$ (`localDemandElasticity_isoelasticInvDemand`,
     `generalExogCapPoolingDiff_isoelastic_pos_iff`) yields constant elasticity $\varepsilon$ and
     the parameter-free sustainability condition $\varepsilon > 1$.
   - Figures 1–2 rational "Logit" demand $P(Q) = a/(1 + kQ)$ (`strictConvexOn_logitInvDemand`,
     `localDemandElasticity_logitInvDemand`, `generalExogCapPoolingDiff_logit_pos`) is strictly
     convex with $\varepsilon_D(Q) = 1 + 1/(kQ) > 1$ everywhere on $Q > 0$, making pooling
     unconditionally sustainable.
   - Ceiling-saturating binary logit demand $P(Q) = p_0 + \beta^{-1}\ln((M - Q)/Q)$
     (`saturatingLogitInvDemand`, `strictConcaveOn_saturatingLogitInvDemand_right`,
     `generalExogCapPoolingDiff_saturatingLogit_pos`,
     `generalExogCapPoolingDiff_saturatingLogit_neg`) captures the S-shaped maturing market of
     Section 5 (`main.tex`, line 493), whose price drop steepens toward the ceiling $M$ and whose
     pooling gain reverses sign between early and near-saturation outputs.
   - Convex exponential demand $P(Q) = a e^{-\beta Q}$ (`localDemandElasticity_convexInvDemand`,
     `generalExogCapPoolingDiff_convex_pos_of_lt`, `generalExogCapPoolingDiff_convex_neg_of_gt`)
     has $\varepsilon_D(Q) = 1/(\beta Q)$, making pooling sustainable when $2K\eta(2K) \le 1/\beta$
     and unsustainable when $1/\beta \le 2K\eta(K)$.
4. **Multi-firm ($n$-firm) Cournot extension**:
   - `cournotPeriod2SymEqMulti_gt` and `cournotPeriod2SymEqMulti_isSymCournot` characterize the
     symmetric $n$-firm period-2 Cournot equilibrium capacity.
   - `exogCapPoolingDiffMultiNoExp_pos_iff` and `sharingThresholdSlopeMulti_strictAnti` establish
     the $n$-firm sharing-sustainability threshold $b^\star(n, K) = a/[nK(\eta(nK) + \eta(K))]$
     and show that it strictly decreases in the number of competitors $n$.

## Main declarations

- `Papers.arxiv_2607_00168.generalVal2NoExp_eq_half_totalIndustryRevenue`
- `Papers.arxiv_2607_00168.generalExogCapPoolingDiff_eq`
- `Papers.arxiv_2607_00168.generalExogCapPoolingDiff_pos_iff`
- `Papers.arxiv_2607_00168.isSustainablePooling_general_iff`
- `Papers.arxiv_2607_00168.hasDerivAt_totalIndustryRevenue`
- `Papers.arxiv_2607_00168.deriv_totalIndustryRevenue_eq_elasticity`
- `Papers.arxiv_2607_00168.generalExogCapPoolingDiff_pos_of_elastic`
- `Papers.arxiv_2607_00168.generalExogCapPoolingDiff_neg_of_inelastic`
- `Papers.arxiv_2607_00168.generalExogCapPoolingDiff_linear`
- `Papers.arxiv_2607_00168.generalExogCapPoolingDiff_linear_pos_iff`
- `Papers.arxiv_2607_00168.localDemandElasticity_isoelasticInvDemand`
- `Papers.arxiv_2607_00168.generalExogCapPoolingDiff_isoelastic_pos_iff`
- `Papers.arxiv_2607_00168.strictConvexOn_logitInvDemand`
- `Papers.arxiv_2607_00168.localDemandElasticity_logitInvDemand`
- `Papers.arxiv_2607_00168.generalExogCapPoolingDiff_logit_pos`
- `Papers.arxiv_2607_00168.strictConcaveOn_saturatingLogitInvDemand_right`
- `Papers.arxiv_2607_00168.localDemandElasticity_saturatingLogitInvDemand`
- `Papers.arxiv_2607_00168.generalExogCapPoolingDiff_saturatingLogit_pos`
- `Papers.arxiv_2607_00168.generalExogCapPoolingDiff_saturatingLogit_neg`
- `Papers.arxiv_2607_00168.localDemandElasticity_convexInvDemand`
- `Papers.arxiv_2607_00168.generalExogCapPoolingDiff_convex_pos_of_lt`
- `Papers.arxiv_2607_00168.generalExogCapPoolingDiff_convex_neg_of_gt`
- `Papers.arxiv_2607_00168.cournotPeriod2SymEqMulti_gt`
- `Papers.arxiv_2607_00168.cournotPeriod2SymEqMulti_isSymCournot`
- `Papers.arxiv_2607_00168.exogCapPoolingDiffMultiNoExp_pos_iff`
- `Papers.arxiv_2607_00168.sharingThresholdSlopeMulti_strictAnti`

## Source correspondence

- Section 4.2 and Proposition 7 (`main.tex`, lines 462–483 and 693–697): general inverse demand
  sustainability characterization and elasticity criteria.
- Section 5 and Figures 1–2 (`main.tex`, lines 485–526; `fig_sim_paths.png`,
  `fig_sim_competition.png`): isoelastic, logit, and convex inverse demand specifications and
  multi-firm Cournot competition.

## Formalization Notes

- Section 5 (`main.tex`, line 493) describes the "Logit (maturing market)" benchmark qualitatively
  as an S-shaped, saturating market whose marginal price drop steepens toward a ceiling, whereas
  Figures 1 and 2 (`fig_sim_paths.png` and `fig_sim_competition.png`, `main.tex`, lines 500–523)
  plot the rational curve $P(Q) = a/(1 + kQ)$ under the label "Logit". We formalize both:
  `logitInvDemand` covers the explicit Figure 1–2 rational formula (strictly convex and globally
  elastic), while `saturatingLogitInvDemand` covers the S-shaped ceiling-saturating binary logit
  inverse demand matching the Section 5 prose.
-/

public section

namespace Papers.arxiv_2607_00168

section GeneralSustainability

/-- Per-firm reduced period-2 value under general inverse demand $P$ equals half of total
industry revenue at symmetric aggregate output $2 K \eta$. -/
theorem generalVal2NoExp_eq_half_totalIndustryRevenue (P : ℝ → ℝ) (η_val K : ℝ) :
    generalVal2NoExp P η_val K = (1 / 2) * totalIndustryRevenue P (2 * K * η_val) := by
  simp only [generalVal2NoExp_apply, totalIndustryRevenue_apply]
  ring

/-- Period-0 pooling payoff gain $U^P - U^F$ in terms of total industry revenue $T(Q) = Q P(Q)$
in the exogenous period-1 capacity, no-expansion benchmark. -/
theorem generalExogCapPoolingDiff_eq (P : ℝ → ℝ) (δ : ℝ) (η : ℝ → ℝ) (K : ℝ) :
    generalExogCapPoolingDiff P δ η K =
      (δ / 2) * (totalIndustryRevenue P (2 * K * η (2 * K)) -
        totalIndustryRevenue P (2 * K * η K)) := by
  simp only [generalExogCapPoolingDiff_apply, generalVal2NoExp_eq_half_totalIndustryRevenue]
  ring

/-- General sustainability characterization: for $\delta > 0$, the period-0 pooling payoff gain
is strictly positive if and only if total industry revenue is strictly higher at pooled output
$2 K \eta(2K)$ than at fragmented output $2 K \eta(K)$. -/
theorem generalExogCapPoolingDiff_pos_iff (P : ℝ → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (η : ℝ → ℝ) (K : ℝ) :
    0 < generalExogCapPoolingDiff P δ η K ↔
      totalIndustryRevenue P (2 * K * η K) < totalIndustryRevenue P (2 * K * η (2 * K)) := by
  rw [generalExogCapPoolingDiff_eq]
  have hδ2 : 0 < δ / 2 := half_pos hδ
  constructor
  · intro h
    exact sub_pos.mp (pos_of_mul_pos_right h hδ2.le)
  · intro h
    exact mul_pos hδ2 (sub_pos.mpr h)

/-- Negative pooling gain characterization: for $\delta > 0$, the period-0 pooling payoff gain
is strictly negative if and only if total industry revenue is strictly lower at pooled output
$2 K \eta(2K)$ than at fragmented output $2 K \eta(K)$. -/
theorem generalExogCapPoolingDiff_neg_iff (P : ℝ → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (η : ℝ → ℝ) (K : ℝ) :
    generalExogCapPoolingDiff P δ η K < 0 ↔
      totalIndustryRevenue P (2 * K * η (2 * K)) < totalIndustryRevenue P (2 * K * η K) := by
  rw [generalExogCapPoolingDiff_eq]
  have hδ2 : 0 < δ / 2 := half_pos hδ
  constructor
  · intro h
    have hsub : totalIndustryRevenue P (2 * K * η (2 * K)) -
        totalIndustryRevenue P (2 * K * η K) < 0 := by
      by_contra hge
      push Not at hge
      exact not_lt_of_ge (mul_nonneg hδ2.le hge) h
    exact sub_lt_zero.mp hsub
  · intro h
    exact mul_neg_of_pos_of_neg hδ2 (sub_lt_zero.mpr h)

/-- Symmetric two-period firm payoff $V^R(K)$ under general inverse demand $P$ in the exogenous
period-1 capacity, no-expansion benchmark for regime $R \in \{P, F\}$. -/
@[expose] noncomputable def generalExogCapVal
    (P : ℝ → ℝ) (c₁ δ : ℝ) (η : ℝ → ℝ) (r : Regime) (K : ℝ) : ℝ :=
  P (2 * K * η 0) * (K * η 0) - (c₁ / 2) * K ^ 2 +
    δ * generalVal2NoExp P (regimeProductivity η r K) K

/-- Definitional equality for `generalExogCapVal`. -/
theorem generalExogCapVal_def (P : ℝ → ℝ) (c₁ δ : ℝ) (η : ℝ → ℝ) :
    generalExogCapVal P c₁ δ η = fun r K ↦
      P (2 * K * η 0) * (K * η 0) - (c₁ / 2) * K ^ 2 +
        δ * generalVal2NoExp P (regimeProductivity η r K) K :=
  rfl

/-- Pointwise evaluation of `generalExogCapVal`. -/
@[simp]
theorem generalExogCapVal_apply (P : ℝ → ℝ) (c₁ δ : ℝ) (η : ℝ → ℝ) (r : Regime) (K : ℝ) :
    generalExogCapVal P c₁ δ η r K =
      P (2 * K * η 0) * (K * η 0) - (c₁ / 2) * K ^ 2 +
        δ * generalVal2NoExp P (regimeProductivity η r K) K :=
  rfl

/-- The difference between pooled and fragmented two-period payoffs under general inverse demand
reduces to `generalExogCapPoolingDiff`. -/
theorem generalExogCapVal_pooled_sub_fragmented (P : ℝ → ℝ) (c₁ δ : ℝ) (η : ℝ → ℝ) (K : ℝ) :
    generalExogCapVal P c₁ δ η .pooled K - generalExogCapVal P c₁ δ η .fragmented K =
      generalExogCapPoolingDiff P δ η K := by
  simp only [generalExogCapVal_apply, regimeProductivity_pooled, regimeProductivity_fragmented,
    generalExogCapPoolingDiff_apply]
  ring

/-- Sustainability of data pooling in the exogenous period-1 capacity, no-expansion benchmark
under general inverse demand $P$. -/
theorem isSustainablePooling_general_iff (P : ℝ → ℝ) (c₁ : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (η : ℝ → ℝ) (K : ℝ) :
    IsSustainablePooling (generalExogCapVal P c₁ δ η .pooled K)
      (generalExogCapVal P c₁ δ η .fragmented K) ↔
      totalIndustryRevenue P (2 * K * η K) < totalIndustryRevenue P (2 * K * η (2 * K)) := by
  rw [isSustainablePooling_iff, ← sub_pos, generalExogCapVal_pooled_sub_fragmented]
  exact generalExogCapPoolingDiff_pos_iff P hδ η K

/-- Sustainability of data pooling for any pair of regime payoffs $(U^P, U^F)$ whose difference
equals `generalExogCapPoolingDiff P δ η K`. -/
theorem isSustainablePooling_general_of_diff (P : ℝ → ℝ) {δ uP uF : ℝ} (hδ : 0 < δ)
    (η : ℝ → ℝ) (K : ℝ) (hdiff : uP - uF = generalExogCapPoolingDiff P δ η K) :
    IsSustainablePooling uP uF ↔
      totalIndustryRevenue P (2 * K * η K) < totalIndustryRevenue P (2 * K * η (2 * K)) := by
  rw [isSustainablePooling_iff, ← sub_pos, hdiff]
  exact generalExogCapPoolingDiff_pos_iff P hδ η K

end GeneralSustainability

section ElasticityCriteria

/-- Product rule for total industry revenue $T(Q) = Q P(Q)$. -/
theorem hasDerivAt_totalIndustryRevenue {P : ℝ → ℝ} {p' Q : ℝ} (hP : HasDerivAt P p' Q) :
    HasDerivAt (totalIndustryRevenue P) (P Q + Q * p') Q := by
  rw [totalIndustryRevenue_def]
  simpa using (hasDerivAt_id Q).fun_mul hP

/-- Differentiability of total industry revenue $T(Q) = Q P(Q)$ inherited from $P$. -/
theorem differentiableAt_totalIndustryRevenue {P : ℝ → ℝ} {Q : ℝ} (hP : DifferentiableAt ℝ P Q) :
    DifferentiableAt ℝ (totalIndustryRevenue P) Q :=
  (hasDerivAt_totalIndustryRevenue hP.hasDerivAt).differentiableAt

/-- Derivative of total industry revenue $T'(Q) = P(Q) + Q P'(Q)$. -/
theorem deriv_totalIndustryRevenue {P : ℝ → ℝ} {Q : ℝ} (hP : DifferentiableAt ℝ P Q) :
    deriv (totalIndustryRevenue P) Q = P Q + Q * deriv P Q :=
  (hasDerivAt_totalIndustryRevenue hP.hasDerivAt).deriv

/-- Marginal revenue elasticity identity $T'(Q) = P(Q)(1 - 1 / \varepsilon_D(Q))$ where
$\varepsilon_D(Q) = -P(Q) / (Q P'(Q))$ is the local demand elasticity. -/
theorem deriv_totalIndustryRevenue_eq_elasticity {P : ℝ → ℝ} {Q : ℝ}
    (hP : DifferentiableAt ℝ P Q) (hP0 : P Q ≠ 0) (hQ : Q ≠ 0) (hdP : deriv P Q ≠ 0) :
    deriv (totalIndustryRevenue P) Q = P Q * (1 - 1 / localDemandElasticity P Q) := by
  rw [deriv_totalIndustryRevenue hP, localDemandElasticity_apply]
  have hne : Q * deriv P Q ≠ 0 := mul_ne_zero hQ hdP
  have hmul : (-P Q / (Q * deriv P Q)) * (Q * deriv P Q) = -P Q := div_mul_cancel₀ (-P Q) hne
  have hel0 : -P Q / (Q * deriv P Q) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hmul
    exact hP0 (neg_eq_zero.mp hmul.symm)
  have hdiv : P Q / (-P Q / (Q * deriv P Q)) = -(Q * deriv P Q) := by
    calc P Q / (-P Q / (Q * deriv P Q))
      _ = -((-P Q / (Q * deriv P Q)) * (Q * deriv P Q)) / (-P Q / (Q * deriv P Q)) := by
          rw [hmul, neg_neg]
      _ = -(Q * deriv P Q) := by
          rw [neg_div, mul_div_cancel_left₀ _ hel0]
  rw [mul_sub, mul_one, mul_one_div, hdiv]
  ring

/-- Local demand elasticity is strictly positive when price and quantity are strictly positive
and inverse demand is strictly downward-sloping ($P'(Q) < 0$). -/
theorem localDemandElasticity_pos {P : ℝ → ℝ} {Q : ℝ}
    (hP : 0 < P Q) (hQ : 0 < Q) (hdP : deriv P Q < 0) :
    0 < localDemandElasticity P Q := by
  rw [localDemandElasticity_apply]
  exact div_pos_of_neg_of_neg (neg_lt_zero.mpr hP) (mul_neg_of_pos_of_neg hQ hdP)

private lemma output_interval_bounds {K : ℝ} {η : ℝ → ℝ}
    (hK : 0 < K) (hη0 : 0 ≤ η 0) (hη : StrictMonoOn η (Set.Ici 0)) :
    0 < 2 * K * η K ∧ 2 * K * η K < 2 * K * η (2 * K) := by
  have h0_mem : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
  have hK_mem : K ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr hK.le
  have h2K_mem : 2 * K ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by linarith)
  have hηK_pos : 0 < η K := hη0.trans_lt (hη h0_mem hK_mem hK)
  have hη_lt : η K < η (2 * K) := hη hK_mem h2K_mem (by linarith)
  exact ⟨mul_pos (mul_pos two_pos hK) hηK_pos,
    mul_lt_mul_of_pos_left hη_lt (mul_pos two_pos hK)⟩

/-- Elastic demand criterion: if inverse demand is continuous on $[2K\eta(K), 2K\eta(2K)]$ and
strictly elastic ($\varepsilon_D(Q) > 1$, with $P(Q) > 0$ and $P'(Q) < 0$) on the open interval
$(2K\eta(K), 2K\eta(2K))$, then data pooling is strictly sustainable. -/
theorem generalExogCapPoolingDiff_pos_of_elastic (P : ℝ → ℝ) {δ K : ℝ} {η : ℝ → ℝ}
    (hδ : 0 < δ) (hK : 0 < K) (hη0 : 0 ≤ η 0) (hη : StrictMonoOn η (Set.Ici 0))
    (hP_cont : ContinuousOn P (Set.Icc (2 * K * η K) (2 * K * η (2 * K))))
    (hP_el : ∀ Q ∈ Set.Ioo (2 * K * η K) (2 * K * η (2 * K)),
      DifferentiableAt ℝ P Q ∧ 0 < P Q ∧ deriv P Q < 0 ∧ 1 < localDemandElasticity P Q) :
    0 < generalExogCapPoolingDiff P δ η K := by
  obtain ⟨hQF_pos, hQ_lt⟩ := output_interval_bounds hK hη0 hη
  have hT_cont : ContinuousOn (totalIndustryRevenue P)
      (Set.Icc (2 * K * η K) (2 * K * η (2 * K))) := by
    rw [totalIndustryRevenue_def]
    exact continuousOn_id.mul hP_cont
  have hT_mono : StrictMonoOn (totalIndustryRevenue P)
      (Set.Icc (2 * K * η K) (2 * K * η (2 * K))) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hT_cont fun Q hQ ↦ ?_
    rw [interior_Icc] at hQ
    obtain ⟨hdiff, hP_pos, hdP_neg, hel⟩ := hP_el Q hQ
    have hQ_pos : 0 < Q := hQF_pos.trans hQ.1
    rw [deriv_totalIndustryRevenue_eq_elasticity hdiff hP_pos.ne' hQ_pos.ne' hdP_neg.ne]
    have h_inv_lt : 1 / localDemandElasticity P Q < 1 :=
      (div_lt_one (zero_lt_one.trans hel)).mpr hel
    exact mul_pos hP_pos (sub_pos.mpr h_inv_lt)
  rw [generalExogCapPoolingDiff_pos_iff P hδ η K]
  exact hT_mono (Set.left_mem_Icc.mpr hQ_lt.le) (Set.right_mem_Icc.mpr hQ_lt.le) hQ_lt

/-- Inelastic demand criterion: if inverse demand is continuous on $[2K\eta(K), 2K\eta(2K)]$ and
strictly inelastic ($\varepsilon_D(Q) < 1$, with $P(Q) > 0$ and $P'(Q) < 0$) on the open interval
$(2K\eta(K), 2K\eta(2K))$, then data pooling is strictly unsustainable. -/
theorem generalExogCapPoolingDiff_neg_of_inelastic (P : ℝ → ℝ) {δ K : ℝ} {η : ℝ → ℝ}
    (hδ : 0 < δ) (hK : 0 < K) (hη0 : 0 ≤ η 0) (hη : StrictMonoOn η (Set.Ici 0))
    (hP_cont : ContinuousOn P (Set.Icc (2 * K * η K) (2 * K * η (2 * K))))
    (hP_el : ∀ Q ∈ Set.Ioo (2 * K * η K) (2 * K * η (2 * K)),
      DifferentiableAt ℝ P Q ∧ 0 < P Q ∧ deriv P Q < 0 ∧ localDemandElasticity P Q < 1) :
    generalExogCapPoolingDiff P δ η K < 0 := by
  obtain ⟨hQF_pos, hQ_lt⟩ := output_interval_bounds hK hη0 hη
  have hT_cont : ContinuousOn (totalIndustryRevenue P)
      (Set.Icc (2 * K * η K) (2 * K * η (2 * K))) := by
    rw [totalIndustryRevenue_def]
    exact continuousOn_id.mul hP_cont
  have hT_anti : StrictAntiOn (totalIndustryRevenue P)
      (Set.Icc (2 * K * η K) (2 * K * η (2 * K))) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hT_cont fun Q hQ ↦ ?_
    rw [interior_Icc] at hQ
    obtain ⟨hdiff, hP_pos, hdP_neg, hel⟩ := hP_el Q hQ
    have hQ_pos : 0 < Q := hQF_pos.trans hQ.1
    rw [deriv_totalIndustryRevenue_eq_elasticity hdiff hP_pos.ne' hQ_pos.ne' hdP_neg.ne]
    have hel_pos : 0 < localDemandElasticity P Q := localDemandElasticity_pos hP_pos hQ_pos hdP_neg
    have h_one_lt : 1 < 1 / localDemandElasticity P Q := (one_lt_div hel_pos).mpr hel
    exact mul_neg_of_pos_of_neg hP_pos (sub_lt_zero.mpr h_one_lt)
  rw [generalExogCapPoolingDiff_neg_iff P hδ η K]
  exact hT_anti (Set.left_mem_Icc.mpr hQ_lt.le) (Set.right_mem_Icc.mpr hQ_lt.le) hQ_lt

end ElasticityCriteria

section DemandSpecifications

/-! ### Linear Inverse Demand -/

/-- Under linear inverse demand $P(Q) = a - bQ$, the general pooling payoff difference equals
the linear no-expansion payoff difference. -/
theorem generalExogCapPoolingDiff_linear (a b δ : ℝ) (η : ℝ → ℝ) (K : ℝ) :
    generalExogCapPoolingDiff (linearInvDemand a b) δ η K = exogCapPoolingDiffNoExp a b δ η K := by
  simp only [generalExogCapPoolingDiff_apply, generalVal2NoExp_apply, linearInvDemand_apply,
    exogCapPoolingDiffNoExp_apply, cournotVal2NoExp_apply]
  ring

/-- Under linear inverse demand $P(Q) = a - bQ$, data pooling is sustainable if and only if
the demand slope lies strictly below $b^\star(K) = \frac{a}{2K(\eta(2K) + \eta(K))}$. -/
theorem generalExogCapPoolingDiff_linear_pos_iff (a b : ℝ) {δ K : ℝ} {η : ℝ → ℝ}
    (hδ : 0 < δ) (hK : 0 < K) (hη0 : 0 ≤ η 0) (hη : StrictMonoOn η (Set.Ici 0)) :
    0 < generalExogCapPoolingDiff (linearInvDemand a b) δ η K ↔
      b < sharingThresholdSlope a η K := by
  have h0_mem : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
  have hK_mem : K ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr hK.le
  have h2K_mem : 2 * K ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by linarith)
  have hηK_pos : 0 < η K := hη0.trans_lt (hη h0_mem hK_mem hK)
  have hη_lt : η K < η (2 * K) := hη hK_mem h2K_mem (by linarith)
  have h_sum_pos : 0 < η (2 * K) + η K := add_pos (hηK_pos.trans hη_lt) hηK_pos
  have h_den_pos : 0 < 2 * K * (η (2 * K) + η K) := mul_pos (mul_pos two_pos hK) h_sum_pos
  have h_pref_pos : 0 < δ * K * (η (2 * K) - η K) :=
    mul_pos (mul_pos hδ hK) (sub_pos.mpr hη_lt)
  have h_fac : generalExogCapPoolingDiff (linearInvDemand a b) δ η K =
      (δ * K * (η (2 * K) - η K)) * (a - b * (2 * K * (η (2 * K) + η K))) := by
    rw [generalExogCapPoolingDiff_linear]
    simp only [exogCapPoolingDiffNoExp_apply, cournotVal2NoExp_apply]
    ring
  rw [h_fac, sharingThresholdSlope_apply, lt_div_iff₀ h_den_pos]
  constructor
  · intro h
    exact sub_pos.mp (pos_of_mul_pos_right h h_pref_pos.le)
  · intro h
    exact mul_pos h_pref_pos (sub_pos.mpr h)

/-- Derivative of linear inverse demand $P(Q) = a - bQ$. -/
theorem hasDerivAt_linearInvDemand (a b Q : ℝ) :
    HasDerivAt (linearInvDemand a b) (-b) Q := by
  rw [linearInvDemand_def]
  simpa using (hasDerivAt_const Q a).fun_sub ((hasDerivAt_id Q).const_mul b)

/-- Local demand elasticity of linear inverse demand $P(Q) = a - bQ$ is $\frac{a - bQ}{bQ}$. -/
theorem localDemandElasticity_linearInvDemand (a : ℝ) {b Q : ℝ} (hb : 0 < b) (hQ : 0 < Q) :
    localDemandElasticity (linearInvDemand a b) Q = (a - b * Q) / (b * Q) := by
  rw [localDemandElasticity_apply, (hasDerivAt_linearInvDemand a b Q).deriv, linearInvDemand_apply]
  have hbQ : b * Q ≠ 0 := (mul_pos hb hQ).ne'
  field_simp [hbQ]

/-! ### Isoelastic (Constant-Elasticity) Inverse Demand -/

/-- Isoelastic inverse demand $P(Q) = A Q^{-1/\varepsilon}$ is strictly positive for $A, Q > 0$. -/
theorem isoelasticInvDemand_pos {A Q : ℝ} (ε : ℝ) (hA : 0 < A) (hQ : 0 < Q) :
    0 < isoelasticInvDemand A ε Q := by
  rw [isoelasticInvDemand_apply]
  exact mul_pos hA (Real.rpow_pos_of_pos hQ _)

/-- Isoelastic inverse demand $P(Q) = A Q^{-1/\varepsilon}$ is strictly decreasing on $(0, \infty)$
for $A, \varepsilon > 0$. -/
theorem strictAntiOn_isoelasticInvDemand {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    StrictAntiOn (isoelasticInvDemand A ε) (Set.Ioi 0) := by
  intro x hx y hy hxy
  simp only [isoelasticInvDemand_apply]
  exact mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow_of_neg hx hxy (neg_lt_zero.mpr (one_div_pos.mpr hε))) hA

/-- Derivative of isoelastic inverse demand $P(Q) = A Q^{-1/\varepsilon}$ on $Q > 0$. -/
theorem hasDerivAt_isoelasticInvDemand (A ε : ℝ) {Q : ℝ} (hQ : 0 < Q) :
    HasDerivAt (isoelasticInvDemand A ε) (-(A / ε) * Q ^ (-(1 / ε) - 1)) Q := by
  rw [isoelasticInvDemand_def]
  convert (Real.hasDerivAt_rpow_const (Or.inl hQ.ne')).const_mul A using 1
  ring

/-- Local demand elasticity of isoelastic inverse demand $P(Q) = A Q^{-1/\varepsilon}$ equals
$\varepsilon$ identically for $A, \varepsilon, Q > 0$. -/
theorem localDemandElasticity_isoelasticInvDemand {A ε Q : ℝ}
    (hA : 0 < A) (hε : 0 < ε) (hQ : 0 < Q) :
    localDemandElasticity (isoelasticInvDemand A ε) Q = ε := by
  rw [localDemandElasticity_apply, (hasDerivAt_isoelasticInvDemand A ε hQ).deriv,
    isoelasticInvDemand_apply]
  have hrpow : Q ^ (-(1 / ε) - 1) = Q ^ (-(1 / ε)) / Q := by
    rw [Real.rpow_sub hQ, Real.rpow_one]
  have hpow_ne : Q ^ (-(1 / ε)) ≠ 0 := (Real.rpow_pos_of_pos hQ _).ne'
  rw [hrpow]
  field_simp [hA.ne', hε.ne', hQ.ne', hpow_ne]

/-- Total industry revenue under isoelastic inverse demand $P(Q) = A Q^{-1/\varepsilon}$ is
$T(Q) = A Q^{1 - 1/\varepsilon}$ for $Q > 0$. -/
theorem totalIndustryRevenue_isoelasticInvDemand (A ε : ℝ) {Q : ℝ} (hQ : 0 < Q) :
    totalIndustryRevenue (isoelasticInvDemand A ε) Q = A * Q ^ (1 - 1 / ε) := by
  rw [totalIndustryRevenue_apply, isoelasticInvDemand_apply, sub_eq_add_neg, Real.rpow_add hQ,
    Real.rpow_one]
  ring

/-- Under isoelastic inverse demand $P(Q) = A Q^{-1/\varepsilon}$, data pooling is sustainable if
and only if demand is elastic ($\varepsilon > 1$). -/
theorem generalExogCapPoolingDiff_isoelastic_pos_iff {A ε δ K : ℝ} {η : ℝ → ℝ}
    (hA : 0 < A) (hε : 0 < ε) (hδ : 0 < δ) (hK : 0 < K) (hη0 : 0 < η 0)
    (hη : StrictMonoOn η (Set.Ici 0)) :
    0 < generalExogCapPoolingDiff (isoelasticInvDemand A ε) δ η K ↔ 1 < ε := by
  obtain ⟨hQF_pos, hQ_lt⟩ := output_interval_bounds hK hη0.le hη
  have hQP_pos : 0 < 2 * K * η (2 * K) := hQF_pos.trans hQ_lt
  rw [generalExogCapPoolingDiff_pos_iff (isoelasticInvDemand A ε) hδ η K,
    totalIndustryRevenue_isoelasticInvDemand A ε hQF_pos,
    totalIndustryRevenue_isoelasticInvDemand A ε hQP_pos,
    mul_lt_mul_iff_right₀ hA]
  constructor
  · intro hpow
    have hexp : 0 < 1 - 1 / ε := by
      rcases lt_trichotomy (1 - 1 / ε) 0 with hneg | hzero | hpos
      · exact False.elim (not_lt_of_gt
          (Real.rpow_lt_rpow_of_neg hQF_pos hQ_lt hneg) hpow)
      · rw [hzero, Real.rpow_zero, Real.rpow_zero] at hpow
        exact False.elim (lt_irrefl 1 hpow)
      · exact hpos
    exact (div_lt_one hε).mp (sub_pos.mp hexp)
  · intro hε1
    have hexp : 0 < 1 - 1 / ε := sub_pos.mpr ((div_lt_one hε).mpr hε1)
    exact Real.rpow_lt_rpow hQF_pos.le hQ_lt hexp

/-- Under isoelastic inverse demand $P(Q) = A Q^{-1/\varepsilon}$, data pooling is strictly
unsustainable if and only if demand is inelastic ($\varepsilon < 1$). -/
theorem generalExogCapPoolingDiff_isoelastic_neg_iff {A ε δ K : ℝ} {η : ℝ → ℝ}
    (hA : 0 < A) (hε : 0 < ε) (hδ : 0 < δ) (hK : 0 < K) (hη0 : 0 < η 0)
    (hη : StrictMonoOn η (Set.Ici 0)) :
    generalExogCapPoolingDiff (isoelasticInvDemand A ε) δ η K < 0 ↔ ε < 1 := by
  obtain ⟨hQF_pos, hQ_lt⟩ := output_interval_bounds hK hη0.le hη
  have hQP_pos : 0 < 2 * K * η (2 * K) := hQF_pos.trans hQ_lt
  rw [generalExogCapPoolingDiff_neg_iff (isoelasticInvDemand A ε) hδ η K,
    totalIndustryRevenue_isoelasticInvDemand A ε hQP_pos,
    totalIndustryRevenue_isoelasticInvDemand A ε hQF_pos,
    mul_lt_mul_iff_right₀ hA]
  constructor
  · intro hpow
    have hexp : 1 - 1 / ε < 0 := by
      rcases lt_trichotomy (1 - 1 / ε) 0 with hneg | hzero | hpos
      · exact hneg
      · rw [hzero, Real.rpow_zero, Real.rpow_zero] at hpow
        exact False.elim (lt_irrefl 1 hpow)
      · exact False.elim (not_lt_of_gt
          (Real.rpow_lt_rpow hQF_pos.le hQ_lt hpos) hpow)
    exact (one_lt_div hε).mp (sub_lt_zero.mp hexp)
  · intro hε1
    have hexp : 1 - 1 / ε < 0 := sub_lt_zero.mpr ((one_lt_div hε).mpr hε1)
    exact Real.rpow_lt_rpow_of_neg hQF_pos hQ_lt hexp

/-- Under isoelastic inverse demand with $\varepsilon = 2$, data pooling is strictly sustainable. -/
theorem generalExogCapPoolingDiff_isoelastic_two_pos {A δ K : ℝ} {η : ℝ → ℝ}
    (hA : 0 < A) (hδ : 0 < δ) (hK : 0 < K) (hη0 : 0 < η 0)
    (hη : StrictMonoOn η (Set.Ici 0)) :
    0 < generalExogCapPoolingDiff (isoelasticInvDemand A 2) δ η K :=
  (generalExogCapPoolingDiff_isoelastic_pos_iff hA two_pos hδ hK hη0 hη).mpr one_lt_two

/-! ### Rational "Logit" Inverse Demand (Figures 1 and 2 Formula) -/

/-- Figures 1–2 rational "Logit" inverse demand $P(Q) = \frac{a}{1 + kQ}$ is strictly positive
for $a, k > 0$ and $Q \ge 0$. -/
theorem logitInvDemand_pos {a k Q : ℝ} (ha : 0 < a) (hk : 0 < k) (hQ : 0 ≤ Q) :
    0 < logitInvDemand a k Q := by
  rw [logitInvDemand_apply]
  exact div_pos ha (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hk.le hQ))

/-- Figures 1–2 rational "Logit" inverse demand $P(Q) = \frac{a}{1 + kQ}$ is strictly decreasing
on $[0, \infty)$ for $a, k > 0$. -/
theorem strictAntiOn_logitInvDemand {a k : ℝ} (ha : 0 < a) (hk : 0 < k) :
    StrictAntiOn (logitInvDemand a k) (Set.Ici 0) := by
  intro x hx y hy hxy
  simp only [logitInvDemand_apply]
  have hx_nonneg : 0 ≤ x := hx
  have hden_pos : 0 < 1 + k * x :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hk.le hx_nonneg)
  exact div_lt_div_of_pos_left ha hden_pos (by linarith [mul_lt_mul_of_pos_left hxy hk])

/-- Derivative of Figures 1–2 rational "Logit" inverse demand $P(Q) = \frac{a}{1 + kQ}$ whenever
$1 + kQ \neq 0$. -/
theorem hasDerivAt_logitInvDemand (a k Q : ℝ) (hne : 1 + k * Q ≠ 0) :
    HasDerivAt (logitInvDemand a k) (-a * k / (1 + k * Q) ^ 2) Q := by
  rw [logitInvDemand_def]
  have hden : HasDerivAt (fun x ↦ 1 + k * x) k Q := by
    simpa using ((hasDerivAt_id Q).const_mul k).const_add 1
  convert (hasDerivAt_const Q a).fun_div hden hne using 1
  ring

/-- Figures 1–2 rational "Logit" inverse demand $P(Q) = \frac{a}{1 + kQ}$ is strictly convex
on $[0, \infty)$ for $a, k > 0$ (no inflection point or market ceiling). -/
theorem strictConvexOn_logitInvDemand {a k : ℝ} (ha : 0 < a) (hk : 0 < k) :
    StrictConvexOn ℝ (Set.Ici (0 : ℝ)) (logitInvDemand a k) := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ici (0 : ℝ)) ?_ ?_
  · rw [logitInvDemand_def]
    refine ContinuousOn.div continuousOn_const
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) fun Q hQ ↦ ?_
    exact (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hk.le hQ)).ne'
  · rw [interior_Ici]
    intro x hx y hy hxy
    have hx_pos : 0 < x := hx
    have hy_pos : 0 < y := hy
    have hx_den : 0 < 1 + k * x := add_pos zero_lt_one (mul_pos hk hx_pos)
    have hy_den : 0 < 1 + k * y := add_pos zero_lt_one (mul_pos hk hy_pos)
    rw [(hasDerivAt_logitInvDemand a k x hx_den.ne').deriv,
      (hasDerivAt_logitInvDemand a k y hy_den.ne').deriv]
    have hmul_lt : k * x < k * y := mul_lt_mul_of_pos_left hxy hk
    have hden_lt : (1 + k * x) ^ 2 < (1 + k * y) ^ 2 := by nlinarith
    have hdiv : a * k / (1 + k * y) ^ 2 < a * k / (1 + k * x) ^ 2 :=
      div_lt_div_of_pos_left (mul_pos ha hk) (sq_pos_of_pos hx_den) hden_lt
    simp only [neg_mul, neg_div]
    linarith

/-- Local demand elasticity of Figures 1–2 rational "Logit" inverse demand
$P(Q) = \frac{a}{1 + kQ}$ equals $1 + \frac{1}{kQ}$ for $a, k, Q > 0$. -/
theorem localDemandElasticity_logitInvDemand {a k Q : ℝ}
    (ha : 0 < a) (hk : 0 < k) (hQ : 0 < Q) :
    localDemandElasticity (logitInvDemand a k) Q = 1 + 1 / (k * Q) := by
  have hden : 1 + k * Q ≠ 0 := (add_pos zero_lt_one (mul_pos hk hQ)).ne'
  rw [localDemandElasticity_apply, (hasDerivAt_logitInvDemand a k Q hden).deriv,
    logitInvDemand_apply]
  field_simp [ha.ne', hk.ne', hQ.ne', hden]
  ring

/-- Figures 1–2 rational "Logit" inverse demand is strictly elastic ($\varepsilon_D(Q) > 1$) at
every positive output $Q > 0$ for $a, k > 0$. -/
theorem one_lt_localDemandElasticity_logitInvDemand {a k Q : ℝ}
    (ha : 0 < a) (hk : 0 < k) (hQ : 0 < Q) :
    1 < localDemandElasticity (logitInvDemand a k) Q := by
  rw [localDemandElasticity_logitInvDemand ha hk hQ]
  exact lt_add_of_pos_right 1 (one_div_pos.mpr (mul_pos hk hQ))

/-- Under Figures 1–2 rational "Logit" inverse demand $P(Q) = \frac{a}{1 + kQ}$, data pooling is
unconditionally sustainable in the exogenous-capacity benchmark for all $a, k, \delta, K > 0$ and
strictly increasing non-negative learning curves. -/
theorem generalExogCapPoolingDiff_logit_pos {a k δ K : ℝ} {η : ℝ → ℝ}
    (ha : 0 < a) (hk : 0 < k) (hδ : 0 < δ) (hK : 0 < K) (hη0 : 0 ≤ η 0)
    (hη : StrictMonoOn η (Set.Ici 0)) :
    0 < generalExogCapPoolingDiff (logitInvDemand a k) δ η K := by
  obtain ⟨hQF_pos, _⟩ := output_interval_bounds hK hη0 hη
  refine generalExogCapPoolingDiff_pos_of_elastic (logitInvDemand a k) hδ hK hη0 hη ?_ ?_
  · rw [logitInvDemand_def]
    refine ContinuousOn.div continuousOn_const
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) fun Q hQ ↦ ?_
    have hQ_pos : 0 < Q := hQF_pos.trans_le hQ.1
    exact (add_pos zero_lt_one (mul_pos hk hQ_pos)).ne'
  · intro Q hQ
    have hQ_pos : 0 < Q := hQF_pos.trans hQ.1
    have hden_pos : 0 < 1 + k * Q := add_pos zero_lt_one (mul_pos hk hQ_pos)
    have hderiv := hasDerivAt_logitInvDemand a k Q hden_pos.ne'
    refine ⟨hderiv.differentiableAt, logitInvDemand_pos ha hk hQ_pos.le, ?_,
      one_lt_localDemandElasticity_logitInvDemand ha hk hQ_pos⟩
    rw [hderiv.deriv]
    exact div_neg_of_neg_of_pos (by nlinarith) (sq_pos_of_pos hden_pos)

/-! ### Ceiling-Saturating Binary Logit Inverse Demand (Section 5 Prose) -/

/-- `saturatingLogitInvDemand` inverts the S-shaped direct binary logit demand curve
$Q(P) = \frac{M}{1 + e^{\beta (P - p_0)}}$ on $(0, M)$. -/
theorem saturatingLogitInvDemand_eq_logit_inverse {M p₀ β Q : ℝ}
    (hβ : 0 < β) (hQ0 : 0 < Q) (hQM : Q < M) :
    M / (1 + Real.exp (β * (saturatingLogitInvDemand M p₀ β Q - p₀))) = Q := by
  rw [saturatingLogitInvDemand_apply]
  have harg : β * (p₀ + 1 / β * Real.log ((M - Q) / Q) - p₀) = Real.log ((M - Q) / Q) := by
    field_simp [hβ.ne']
    ring
  have hpos : 0 < (M - Q) / Q := div_pos (sub_pos.mpr hQM) hQ0
  rw [harg, Real.exp_log hpos]
  field_simp [hQ0.ne']
  ring

/-- Ceiling-saturating binary logit inverse demand is strictly positive on $(0, Q_{\mathrm{choke}})$
where $Q_{\mathrm{choke}} = \frac{M}{1 + e^{-\beta p_0}} < M$. -/
theorem saturatingLogitInvDemand_pos {M p₀ β Q : ℝ}
    (hβ : 0 < β) (hQ0 : 0 < Q) (hQlt : Q < M / (1 + Real.exp (-β * p₀))) :
    0 < saturatingLogitInvDemand M p₀ β Q := by
  rw [saturatingLogitInvDemand_apply]
  have hden_pos : 0 < 1 + Real.exp (-β * p₀) := add_pos zero_lt_one (Real.exp_pos _)
  have hQM_mul : Q * (1 + Real.exp (-β * p₀)) < M := (lt_div_iff₀ hden_pos).mp hQlt
  have hexp_lt : Real.exp (-β * p₀) < (M - Q) / Q := by
    rw [lt_div_iff₀ hQ0]
    linarith
  have hlog : -β * p₀ < Real.log ((M - Q) / Q) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hexp_lt
  have hmul : -p₀ < (1 / β) * Real.log ((M - Q) / Q) := by
    rw [one_div, ← div_eq_inv_mul, lt_div_iff₀ hβ]
    linarith
  linarith

/-- Ceiling-saturating binary logit inverse demand is strictly decreasing on $(0, M)$ for
$M, \beta > 0$. -/
theorem strictAntiOn_saturatingLogitInvDemand {M p₀ β : ℝ} (hM : 0 < M) (hβ : 0 < β) :
    StrictAntiOn (saturatingLogitInvDemand M p₀ β) (Set.Ioo 0 M) := by
  intro x hx y hy hxy
  simp only [saturatingLogitInvDemand_apply]
  have hratio_pos : 0 < (M - y) / y := div_pos (sub_pos.mpr hy.2) hy.1
  have hratio_lt : (M - y) / y < (M - x) / x := by
    rw [div_lt_div_iff₀ hy.1 hx.1]
    nlinarith
  have hlog_lt : Real.log ((M - y) / y) < Real.log ((M - x) / x) :=
    Real.log_lt_log hratio_pos hratio_lt
  linarith [mul_lt_mul_of_pos_left hlog_lt (one_div_pos.mpr hβ)]

/-- Derivative of ceiling-saturating binary logit inverse demand on $(0, M)$:
$P'(Q) = -\frac{M}{\beta Q (M - Q)}$. -/
theorem hasDerivAt_saturatingLogitInvDemand {M p₀ β Q : ℝ}
    (hβ : 0 < β) (hQ : Q ∈ Set.Ioo 0 M) :
    HasDerivAt (saturatingLogitInvDemand M p₀ β) (-M / (β * Q * (M - Q))) Q := by
  rw [saturatingLogitInvDemand_def]
  have hnum : HasDerivAt (fun x : ℝ ↦ M - x) (-1) Q := by
    simpa using (hasDerivAt_const Q M).fun_sub (hasDerivAt_id Q)
  have hrat : HasDerivAt (fun x : ℝ ↦ (M - x) / x) ((-1 * Q - (M - Q) * 1) / Q ^ 2) Q :=
    hnum.fun_div (hasDerivAt_id Q) hQ.1.ne'
  have hlog_ne : (M - Q) / Q ≠ 0 := (div_pos (sub_pos.mpr hQ.2) hQ.1).ne'
  have hlog := hrat.log hlog_ne
  have hfull := (hlog.const_mul (1 / β)).const_add p₀
  convert hfull using 1
  have hMQ : M - Q ≠ 0 := (sub_pos.mpr hQ.2).ne'
  field_simp [hβ.ne', hQ.1.ne', hMQ]
  ring

/-- On $(0, M/2]$, the slope $P'(Q)$ of ceiling-saturating binary logit inverse demand is strictly
increasing (early convex regime). -/
theorem strictMonoOn_deriv_saturatingLogitInvDemand_left {M p₀ β : ℝ}
    (hM : 0 < M) (hβ : 0 < β) :
    StrictMonoOn (deriv (saturatingLogitInvDemand M p₀ β)) (Set.Ioc 0 (M / 2)) := by
  intro x hx y hy hxy
  have hx_mem : x ∈ Set.Ioo 0 M := ⟨hx.1, hx.2.trans_lt (by linarith)⟩
  have hy_mem : y ∈ Set.Ioo 0 M := ⟨hy.1, hy.2.trans_lt (by linarith)⟩
  rw [(hasDerivAt_saturatingLogitInvDemand hβ hx_mem).deriv,
    (hasDerivAt_saturatingLogitInvDemand hβ hy_mem).deriv]
  have hx_den : 0 < β * x * (M - x) := mul_pos (mul_pos hβ hx.1) (sub_pos.mpr hx_mem.2)
  have hprod_lt : x * (M - x) < y * (M - y) := by
    have h1 : (y - M / 2) ^ 2 < (x - M / 2) ^ 2 := by
      have : 0 ≤ M / 2 - y := sub_nonneg.mpr hy.2
      nlinarith
    nlinarith
  have hden_lt : β * x * (M - x) < β * y * (M - y) := by nlinarith
  have hdiv : M / (β * y * (M - y)) < M / (β * x * (M - x)) :=
    div_lt_div_of_pos_left hM hx_den hden_lt
  simp only [neg_div]
  linarith

/-- On $[M/2, M)$, the slope $P'(Q)$ of ceiling-saturating binary logit inverse demand is strictly
decreasing: each additional unit depresses price more sharply as the ceiling $M$ approaches. -/
theorem strictAntiOn_deriv_saturatingLogitInvDemand_right {M p₀ β : ℝ}
    (hM : 0 < M) (hβ : 0 < β) :
    StrictAntiOn (deriv (saturatingLogitInvDemand M p₀ β)) (Set.Ico (M / 2) M) := by
  intro x hx y hy hxy
  have hx_mem : x ∈ Set.Ioo 0 M := ⟨(half_pos hM).trans_le hx.1, hx.2⟩
  have hy_mem : y ∈ Set.Ioo 0 M := ⟨(half_pos hM).trans_le hy.1, hy.2⟩
  rw [(hasDerivAt_saturatingLogitInvDemand hβ hx_mem).deriv,
    (hasDerivAt_saturatingLogitInvDemand hβ hy_mem).deriv]
  have hy_den : 0 < β * y * (M - y) := mul_pos (mul_pos hβ hy_mem.1) (sub_pos.mpr hy.2)
  have hprod_lt : y * (M - y) < x * (M - x) := by
    have h1 : (x - M / 2) ^ 2 < (y - M / 2) ^ 2 := by
      have : 0 ≤ x - M / 2 := sub_nonneg.mpr hx.1
      nlinarith
    nlinarith
  have hden_lt : β * y * (M - y) < β * x * (M - x) := by nlinarith
  have hdiv : M / (β * x * (M - x)) < M / (β * y * (M - y)) :=
    div_lt_div_of_pos_left hM hy_den hden_lt
  simp only [neg_div]
  linarith

/-- On $[M/2, M)$, ceiling-saturating binary logit inverse demand is strictly concave, matching the
saturating upper branch of the S-curve in Section 5 (`main.tex`, line 493). -/
theorem strictConcaveOn_saturatingLogitInvDemand_right {M p₀ β : ℝ}
    (hM : 0 < M) (hβ : 0 < β) :
    StrictConcaveOn ℝ (Set.Ico (M / 2) M) (saturatingLogitInvDemand M p₀ β) := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ico (M / 2) M) ?_ ?_
  · intro Q hQ
    have hQ_mem : Q ∈ Set.Ioo 0 M := ⟨(half_pos hM).trans_le hQ.1, hQ.2⟩
    exact (hasDerivAt_saturatingLogitInvDemand hβ hQ_mem).continuousAt.continuousWithinAt
  · rw [interior_Ico]
    exact (strictAntiOn_deriv_saturatingLogitInvDemand_right hM hβ).mono Set.Ioo_subset_Ico_self

/-- Local demand elasticity of ceiling-saturating binary logit inverse demand on $(0, M)$ equals
$\frac{(M - Q)(\beta p_0 + \ln((M - Q)/Q))}{M}$. -/
theorem localDemandElasticity_saturatingLogitInvDemand {M p₀ β Q : ℝ}
    (hM : 0 < M) (hβ : 0 < β) (hQ : Q ∈ Set.Ioo 0 M) :
    localDemandElasticity (saturatingLogitInvDemand M p₀ β) Q =
      (M - Q) * (β * p₀ + Real.log ((M - Q) / Q)) / M := by
  rw [localDemandElasticity_apply, (hasDerivAt_saturatingLogitInvDemand hβ hQ).deriv,
    saturatingLogitInvDemand_apply]
  have hMQ : M - Q ≠ 0 := (sub_pos.mpr hQ.2).ne'
  field_simp [hM.ne', hβ.ne', hQ.1.ne', hMQ]

/-- Under ceiling-saturating binary logit inverse demand, data pooling is sustainable when the
induced output interval $(2K\eta(K), 2K\eta(2K)) \subseteq (0, Q_{\mathrm{choke}})$ lies in the
early elastic region $\varepsilon_D > 1$. -/
theorem generalExogCapPoolingDiff_saturatingLogit_pos {M p₀ β δ K : ℝ} {η : ℝ → ℝ}
    (hM : 0 < M) (hβ : 0 < β) (hδ : 0 < δ) (hK : 0 < K) (hη0 : 0 ≤ η 0)
    (hη : StrictMonoOn η (Set.Ici 0))
    (hchoke : 2 * K * η (2 * K) < M / (1 + Real.exp (-β * p₀)))
    (hel : ∀ Q ∈ Set.Ioo (2 * K * η K) (2 * K * η (2 * K)),
      M < (M - Q) * (β * p₀ + Real.log ((M - Q) / Q))) :
    0 < generalExogCapPoolingDiff (saturatingLogitInvDemand M p₀ β) δ η K := by
  obtain ⟨hQF_pos, _⟩ := output_interval_bounds hK hη0 hη
  have hden_pos : 0 < 1 + Real.exp (-β * p₀) := add_pos zero_lt_one (Real.exp_pos _)
  have hchoke_lt_M : M / (1 + Real.exp (-β * p₀)) < M :=
    div_lt_self hM (lt_add_of_pos_right 1 (Real.exp_pos _))
  refine generalExogCapPoolingDiff_pos_of_elastic
    (saturatingLogitInvDemand M p₀ β) hδ hK hη0 hη ?_ ?_
  · intro Q hQ
    have hQ_mem : Q ∈ Set.Ioo 0 M :=
      ⟨hQF_pos.trans_le hQ.1, hQ.2.trans_lt (hchoke.trans hchoke_lt_M)⟩
    exact (hasDerivAt_saturatingLogitInvDemand (p₀ := p₀) hβ
      hQ_mem).continuousAt.continuousWithinAt
  · intro Q hQ
    have hQ_pos : 0 < Q := hQF_pos.trans hQ.1
    have hQ_choke : Q < M / (1 + Real.exp (-β * p₀)) := hQ.2.trans hchoke
    have hQ_mem : Q ∈ Set.Ioo 0 M := ⟨hQ_pos, hQ_choke.trans hchoke_lt_M⟩
    have hderiv := hasDerivAt_saturatingLogitInvDemand (p₀ := p₀) hβ hQ_mem
    refine ⟨hderiv.differentiableAt, saturatingLogitInvDemand_pos hβ hQ_pos hQ_choke, ?_, ?_⟩
    · rw [hderiv.deriv]
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hM)
        (mul_pos (mul_pos hβ hQ_pos) (sub_pos.mpr hQ_mem.2))
    · rw [localDemandElasticity_saturatingLogitInvDemand hM hβ hQ_mem]
      exact (lt_div_iff₀ hM).mpr (by simpa [one_mul] using hel Q hQ)

/-- Under ceiling-saturating binary logit inverse demand, data pooling is NOT sustainable when the
induced output interval $(2K\eta(K), 2K\eta(2K)) \subseteq (0, Q_{\mathrm{choke}})$ lies in the
maturing inelastic region $\varepsilon_D < 1$ near the market ceiling. -/
theorem generalExogCapPoolingDiff_saturatingLogit_neg {M p₀ β δ K : ℝ} {η : ℝ → ℝ}
    (hM : 0 < M) (hβ : 0 < β) (hδ : 0 < δ) (hK : 0 < K) (hη0 : 0 ≤ η 0)
    (hη : StrictMonoOn η (Set.Ici 0))
    (hchoke : 2 * K * η (2 * K) < M / (1 + Real.exp (-β * p₀)))
    (hinel : ∀ Q ∈ Set.Ioo (2 * K * η K) (2 * K * η (2 * K)),
      (M - Q) * (β * p₀ + Real.log ((M - Q) / Q)) < M) :
    generalExogCapPoolingDiff (saturatingLogitInvDemand M p₀ β) δ η K < 0 := by
  obtain ⟨hQF_pos, _⟩ := output_interval_bounds hK hη0 hη
  have hchoke_lt_M : M / (1 + Real.exp (-β * p₀)) < M :=
    div_lt_self hM (lt_add_of_pos_right 1 (Real.exp_pos _))
  refine generalExogCapPoolingDiff_neg_of_inelastic
    (saturatingLogitInvDemand M p₀ β) hδ hK hη0 hη ?_ ?_
  · intro Q hQ
    have hQ_mem : Q ∈ Set.Ioo 0 M :=
      ⟨hQF_pos.trans_le hQ.1, hQ.2.trans_lt (hchoke.trans hchoke_lt_M)⟩
    exact (hasDerivAt_saturatingLogitInvDemand (p₀ := p₀) hβ
      hQ_mem).continuousAt.continuousWithinAt
  · intro Q hQ
    have hQ_pos : 0 < Q := hQF_pos.trans hQ.1
    have hQ_choke : Q < M / (1 + Real.exp (-β * p₀)) := hQ.2.trans hchoke
    have hQ_mem : Q ∈ Set.Ioo 0 M := ⟨hQ_pos, hQ_choke.trans hchoke_lt_M⟩
    have hderiv := hasDerivAt_saturatingLogitInvDemand (p₀ := p₀) hβ hQ_mem
    refine ⟨hderiv.differentiableAt, saturatingLogitInvDemand_pos hβ hQ_pos hQ_choke, ?_, ?_⟩
    · rw [hderiv.deriv]
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hM)
        (mul_pos (mul_pos hβ hQ_pos) (sub_pos.mpr hQ_mem.2))
    · rw [localDemandElasticity_saturatingLogitInvDemand hM hβ hQ_mem]
      exact (div_lt_iff₀ hM).mpr (by simpa [one_mul] using hinel Q hQ)

/-! ### Convex (Exponential Capacity-Limited) Inverse Demand -/

/-- Convex exponential inverse demand $P(Q) = a e^{-\beta Q}$ is strictly positive for $a > 0$. -/
theorem convexInvDemand_pos {a : ℝ} (β Q : ℝ) (ha : 0 < a) :
    0 < convexInvDemand a β Q := by
  rw [convexInvDemand_apply]
  exact mul_pos ha (Real.exp_pos _)

/-- Convex exponential inverse demand $P(Q) = a e^{-\beta Q}$ is strictly decreasing on $\mathbb{R}$
for $a, \beta > 0$. -/
theorem strictAnti_convexInvDemand {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) :
    StrictAnti (convexInvDemand a β) := by
  intro x y hxy
  simp only [convexInvDemand_apply]
  exact mul_lt_mul_of_pos_left
    (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hxy (neg_lt_zero.mpr hβ))) ha

/-- Convex exponential inverse demand $P(Q) = a e^{-\beta Q}$ is strictly decreasing on
$[0, \infty)$ for $a, \beta > 0$. -/
theorem strictAntiOn_convexInvDemand {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) :
    StrictAntiOn (convexInvDemand a β) (Set.Ici 0) :=
  (strictAnti_convexInvDemand ha hβ).strictAntiOn (Set.Ici 0)

/-- Derivative of convex exponential inverse demand $P(Q) = a e^{-\beta Q}$. -/
theorem hasDerivAt_convexInvDemand (a β Q : ℝ) :
    HasDerivAt (convexInvDemand a β) (-a * β * Real.exp (-β * Q)) Q := by
  rw [convexInvDemand_def]
  have hlin : HasDerivAt (fun x ↦ -β * x) (-β) Q := by
    simpa using (hasDerivAt_id Q).const_mul (-β)
  convert hlin.exp.const_mul a using 1
  ring

/-- Local demand elasticity of convex exponential inverse demand $P(Q) = a e^{-\beta Q}$ equals
$\frac{1}{\beta Q}$ for $a, \beta, Q > 0$. -/
theorem localDemandElasticity_convexInvDemand {a β Q : ℝ}
    (ha : 0 < a) (hβ : 0 < β) (hQ : 0 < Q) :
    localDemandElasticity (convexInvDemand a β) Q = 1 / (β * Q) := by
  rw [localDemandElasticity_apply, (hasDerivAt_convexInvDemand a β Q).deriv,
    convexInvDemand_apply]
  have hexp : Real.exp (-β * Q) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [ha.ne', hβ.ne', hQ.ne', hexp]

/-- Under convex exponential inverse demand $P(Q) = a e^{-\beta Q}$, data pooling is sustainable
whenever pooled output does not exceed the unit-elasticity threshold $1 / \beta$. -/
theorem generalExogCapPoolingDiff_convex_pos_of_lt {a β δ K : ℝ} {η : ℝ → ℝ}
    (ha : 0 < a) (hβ : 0 < β) (hδ : 0 < δ) (hK : 0 < K) (hη0 : 0 ≤ η 0)
    (hη : StrictMonoOn η (Set.Ici 0)) (hle : 2 * K * η (2 * K) ≤ 1 / β) :
    0 < generalExogCapPoolingDiff (convexInvDemand a β) δ η K := by
  obtain ⟨hQF_pos, _⟩ := output_interval_bounds hK hη0 hη
  refine generalExogCapPoolingDiff_pos_of_elastic (convexInvDemand a β) hδ hK hη0 hη ?_ ?_
  · rw [convexInvDemand_def]
    exact (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
  · intro Q hQ
    have hQ_pos : 0 < Q := hQF_pos.trans hQ.1
    have hderiv := hasDerivAt_convexInvDemand a β Q
    refine ⟨hderiv.differentiableAt, convexInvDemand_pos β Q ha, ?_, ?_⟩
    · rw [hderiv.deriv]
      exact mul_neg_of_neg_of_pos (by nlinarith) (Real.exp_pos _)
    · rw [localDemandElasticity_convexInvDemand ha hβ hQ_pos]
      exact (one_lt_div (mul_pos hβ hQ_pos)).mpr ((lt_div_iff₀' hβ).mp (hQ.2.trans_le hle))

/-- Under convex exponential inverse demand $P(Q) = a e^{-\beta Q}$, data pooling is NOT
sustainable whenever fragmented output already exceeds the unit-elasticity threshold $1 / \beta$. -/
theorem generalExogCapPoolingDiff_convex_neg_of_gt {a β δ K : ℝ} {η : ℝ → ℝ}
    (ha : 0 < a) (hβ : 0 < β) (hδ : 0 < δ) (hK : 0 < K) (hη0 : 0 ≤ η 0)
    (hη : StrictMonoOn η (Set.Ici 0)) (hge : 1 / β ≤ 2 * K * η K) :
    generalExogCapPoolingDiff (convexInvDemand a β) δ η K < 0 := by
  obtain ⟨hQF_pos, _⟩ := output_interval_bounds hK hη0 hη
  refine generalExogCapPoolingDiff_neg_of_inelastic (convexInvDemand a β) hδ hK hη0 hη ?_ ?_
  · rw [convexInvDemand_def]
    exact (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
  · intro Q hQ
    have hQ_pos : 0 < Q := hQF_pos.trans hQ.1
    have hderiv := hasDerivAt_convexInvDemand a β Q
    refine ⟨hderiv.differentiableAt, convexInvDemand_pos β Q ha, ?_, ?_⟩
    · rw [hderiv.deriv]
      exact mul_neg_of_neg_of_pos (by nlinarith) (Real.exp_pos _)
    · rw [localDemandElasticity_convexInvDemand ha hβ hQ_pos]
      exact (div_lt_one (mul_pos hβ hQ_pos)).mpr ((div_lt_iff₀' hβ).mp (hge.trans_lt hQ.1))

/-- Exact sustainability characterization for convex exponential inverse demand
$P(Q) = a e^{-\beta Q}$ (covering the interior crossing case $2K\eta(K) < 1/\beta < 2K\eta(2K)$):
pooling is sustainable if and only if
$2K\eta(K) e^{-\beta(2K\eta(K))} < 2K\eta(2K) e^{-\beta(2K\eta(2K))}$. -/
theorem generalExogCapPoolingDiff_convex_pos_iff {a δ : ℝ} (β K : ℝ) (η : ℝ → ℝ)
    (ha : 0 < a) (hδ : 0 < δ) :
    0 < generalExogCapPoolingDiff (convexInvDemand a β) δ η K ↔
      (2 * K * η K) * Real.exp (-β * (2 * K * η K)) <
        (2 * K * η (2 * K)) * Real.exp (-β * (2 * K * η (2 * K))) := by
  rw [generalExogCapPoolingDiff_pos_iff (convexInvDemand a β) hδ η K]
  simp only [totalIndustryRevenue_apply, convexInvDemand_apply]
  have h1 : (2 * K * η K) * (a * Real.exp (-β * (2 * K * η K))) =
      a * ((2 * K * η K) * Real.exp (-β * (2 * K * η K))) := by ring
  have h2 : (2 * K * η (2 * K)) * (a * Real.exp (-β * (2 * K * η (2 * K)))) =
      a * ((2 * K * η (2 * K)) * Real.exp (-β * (2 * K * η (2 * K)))) := by ring
  rw [h1, h2, mul_lt_mul_iff_right₀ ha]

end DemandSpecifications

section MultiFirmCournot

/-- At $n = 2$, the multi-firm symmetric period-2 Cournot capacity reduces to the duopoly
formula `cournotPeriod2SymEq`. -/
theorem cournotPeriod2SymEqMulti_two (a b c₂ η K₁ : ℝ) :
    cournotPeriod2SymEqMulti 2 a b c₂ η K₁ = cournotPeriod2SymEq a b c₂ η K₁ := by
  simp only [cournotPeriod2SymEqMulti_apply, cournotPeriod2SymEq_apply]
  norm_num

/-- Slackness of the period-2 irreversibility constraint $K_2^*(n, \eta, K_1) > K_1$ in the
$n$-firm symmetric Cournot equilibrium when $((n + 1) b \eta K_1 < a)$. -/
theorem cournotPeriod2SymEqMulti_gt (n : ℕ) (a b c₂ η K₁ : ℝ)
    (hn : 1 ≤ n) (hb : 0 ≤ b) (hc₂ : 0 < c₂) (hη : 0 < η)
    (hint : ((n : ℝ) + 1) * b * η * K₁ < a) :
    K₁ < cournotPeriod2SymEqMulti n a b c₂ η K₁ := by
  rw [cournotPeriod2SymEqMulti_apply, ← sub_pos]
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hn
    linarith
  have hden : 0 < ((n : ℝ) + 1) * b * η ^ 2 + c₂ :=
    add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg hn1.le hb) (sq_nonneg η)) hc₂
  have hdiff : (a * η + c₂ * K₁) / (((n : ℝ) + 1) * b * η ^ 2 + c₂) - K₁ =
      (η * (a - ((n : ℝ) + 1) * b * η * K₁)) / (((n : ℝ) + 1) * b * η ^ 2 + c₂) := by
    field_simp [hden.ne']
    ring
  rw [hdiff]
  exact div_pos (mul_pos hη (sub_pos.mpr hint)) hden

/-- Fixed-point characterization of `cournotPeriod2SymEqMulti`: $K_2$ equals the symmetric
$n$-firm period-2 Cournot equilibrium capacity if and only if it solves the unconstrained
best-response fixed-point equation against $n - 1$ symmetric rivals. -/
theorem cournotPeriod2SymEqMulti_isSymCournot (n : ℕ) (a b c₂ η K₁ K₂ : ℝ)
    (hb : 0 ≤ b) (hc₂ : 0 < c₂) :
    (η * (a - ((n : ℝ) - 1) * b * η * K₂) + c₂ * K₁) / (2 * b * η ^ 2 + c₂) = K₂ ↔
      K₂ = cournotPeriod2SymEqMulti n a b c₂ η K₁ := by
  rw [cournotPeriod2SymEqMulti_apply]
  have hden1 : 0 < 2 * b * η ^ 2 + c₂ :=
    add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg two_pos.le hb) (sq_nonneg η)) hc₂
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have hden2 : 0 < ((n : ℝ) + 1) * b * η ^ 2 + c₂ :=
    add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg hn_nonneg hb) (sq_nonneg η)) hc₂
  rw [div_eq_iff hden1.ne', eq_div_iff hden2.ne']
  constructor <;> intro h <;> linear_combination -h

/-- Symmetric $n$-firm period-2 Cournot best response to $n - 1$ rivals choosing
$K_{\mathrm{rival}}$ subject to the irreversibility constraint $K_{i,2} \ge K_1$. -/
@[expose] noncomputable def cournotPeriod2BRMulti (n : ℕ) (a b c₂ η K₁ K_rival : ℝ) : ℝ :=
  max K₁ ((η * (a - ((n : ℝ) - 1) * b * η * K_rival) + c₂ * K₁) / (2 * b * η ^ 2 + c₂))

/-- Definitional equality for `cournotPeriod2BRMulti`. -/
theorem cournotPeriod2BRMulti_def (n : ℕ) (a b c₂ η K₁ : ℝ) :
    cournotPeriod2BRMulti n a b c₂ η K₁ = fun K_rival ↦
      max K₁ ((η * (a - ((n : ℝ) - 1) * b * η * K_rival) + c₂ * K₁) / (2 * b * η ^ 2 + c₂)) :=
  rfl

/-- Pointwise evaluation of `cournotPeriod2BRMulti`. -/
@[simp]
theorem cournotPeriod2BRMulti_apply (n : ℕ) (a b c₂ η K₁ K_rival : ℝ) :
    cournotPeriod2BRMulti n a b c₂ η K₁ K_rival =
      max K₁ ((η * (a - ((n : ℝ) - 1) * b * η * K_rival) + c₂ * K₁) / (2 * b * η ^ 2 + c₂)) :=
  rfl

/-- In the interior Cournot region, `cournotPeriod2SymEqMulti` is a fixed point of the
constrained $n$-firm period-2 best response `cournotPeriod2BRMulti`. -/
theorem cournotPeriod2BRMulti_fixedPoint (n : ℕ) (a b c₂ η K₁ : ℝ)
    (hn : 1 ≤ n) (hb : 0 ≤ b) (hc₂ : 0 < c₂) (hη : 0 < η)
    (hint : ((n : ℝ) + 1) * b * η * K₁ < a) :
    cournotPeriod2BRMulti n a b c₂ η K₁ (cournotPeriod2SymEqMulti n a b c₂ η K₁) =
      cournotPeriod2SymEqMulti n a b c₂ η K₁ := by
  rw [cournotPeriod2BRMulti_apply,
    (cournotPeriod2SymEqMulti_isSymCournot n a b c₂ η K₁ _ hb hc₂).mpr rfl]
  exact max_eq_right (cournotPeriod2SymEqMulti_gt n a b c₂ η K₁ hn hb hc₂ hη hint).le

/-- Per-firm reduced period-2 payoff $K \eta (a - n b K \eta)$ in the $n$-firm exogenous period-1
capacity, no-expansion benchmark. -/
@[expose] def cournotVal2MultiNoExp (n : ℕ) (a b η K : ℝ) : ℝ :=
  K * η * (a - (n : ℝ) * b * K * η)

/-- Definitional equality for `cournotVal2MultiNoExp`. -/
theorem cournotVal2MultiNoExp_def (n : ℕ) (a b : ℝ) :
    cournotVal2MultiNoExp n a b = fun η K ↦ K * η * (a - (n : ℝ) * b * K * η) :=
  rfl

/-- Pointwise evaluation of `cournotVal2MultiNoExp`. -/
@[simp]
theorem cournotVal2MultiNoExp_apply (n : ℕ) (a b η K : ℝ) :
    cournotVal2MultiNoExp n a b η K = K * η * (a - (n : ℝ) * b * K * η) :=
  rfl

/-- At $n = 2$, `cournotVal2MultiNoExp` coincides with `cournotVal2NoExp`. -/
theorem cournotVal2MultiNoExp_two (a b η K : ℝ) :
    cournotVal2MultiNoExp 2 a b η K = cournotVal2NoExp a b η K := by
  simp only [cournotVal2MultiNoExp_apply, cournotVal2NoExp_apply]
  norm_num

/-- Period-0 pooling payoff difference $U^P - U^F$ in the $n$-firm exogenous period-1 capacity,
no-expansion benchmark. -/
@[expose] def exogCapPoolingDiffMultiNoExp (n : ℕ) (a b δ : ℝ) (η : ℝ → ℝ) (K : ℝ) : ℝ :=
  δ * (cournotVal2MultiNoExp n a b (η ((n : ℝ) * K)) K - cournotVal2MultiNoExp n a b (η K) K)

/-- Definitional equality for `exogCapPoolingDiffMultiNoExp`. -/
theorem exogCapPoolingDiffMultiNoExp_def (n : ℕ) (a b δ : ℝ) (η : ℝ → ℝ) :
    exogCapPoolingDiffMultiNoExp n a b δ η = fun K ↦
      δ * (cournotVal2MultiNoExp n a b (η ((n : ℝ) * K)) K - cournotVal2MultiNoExp n a b (η K) K) :=
  rfl

/-- Pointwise evaluation of `exogCapPoolingDiffMultiNoExp`. -/
@[simp]
theorem exogCapPoolingDiffMultiNoExp_apply (n : ℕ) (a b δ : ℝ) (η : ℝ → ℝ) (K : ℝ) :
    exogCapPoolingDiffMultiNoExp n a b δ η K =
      δ * (cournotVal2MultiNoExp n a b (η ((n : ℝ) * K)) K - cournotVal2MultiNoExp n a b (η K) K) :=
  rfl

/-- At $n = 2$, `exogCapPoolingDiffMultiNoExp` coincides with `exogCapPoolingDiffNoExp`. -/
theorem exogCapPoolingDiffMultiNoExp_two (a b δ : ℝ) (η : ℝ → ℝ) (K : ℝ) :
    exogCapPoolingDiffMultiNoExp 2 a b δ η K = exogCapPoolingDiffNoExp a b δ η K := by
  simp only [exogCapPoolingDiffMultiNoExp_apply, exogCapPoolingDiffNoExp_apply,
    cournotVal2MultiNoExp_two]
  norm_num

/-- At $n = 2$, `sharingThresholdSlopeMulti` coincides with `sharingThresholdSlope`. -/
theorem sharingThresholdSlopeMulti_two (a : ℝ) (η : ℝ → ℝ) (K : ℝ) :
    sharingThresholdSlopeMulti 2 a η K = sharingThresholdSlope a η K := by
  simp only [sharingThresholdSlopeMulti_apply, sharingThresholdSlope_apply]
  norm_num

/-- Factored expression for `exogCapPoolingDiffMultiNoExp`. -/
theorem exogCapPoolingDiffMultiNoExp_eq (n : ℕ) (a b δ : ℝ) (η : ℝ → ℝ) (K : ℝ) :
    exogCapPoolingDiffMultiNoExp n a b δ η K =
      (δ * K * (η ((n : ℝ) * K) - η K)) * (a - b * ((n : ℝ) * K * (η ((n : ℝ) * K) + η K))) := by
  simp only [exogCapPoolingDiffMultiNoExp_apply, cournotVal2MultiNoExp_apply]
  ring

/-- Multi-firm sharing-sustainability threshold: in the $n$-firm ($n \ge 2$) exogenous period-1
capacity, no-expansion benchmark, pooling is sustainable if and only if
$b < b^\star(n, K) = \frac{a}{nK(\eta(nK) + \eta(K))}$. -/
theorem exogCapPoolingDiffMultiNoExp_pos_iff (n : ℕ) (a b : ℝ) {δ K : ℝ} {η : ℝ → ℝ}
    (hn : 2 ≤ n) (hδ : 0 < δ) (hK : 0 < K) (hη0 : 0 ≤ η 0) (hη : StrictMonoOn η (Set.Ici 0)) :
    0 < exogCapPoolingDiffMultiNoExp n a b δ η K ↔
      b < sharingThresholdSlopeMulti n a η K := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have h0_mem : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
  have hK_mem : K ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr hK.le
  have hnK_mem : (n : ℝ) * K ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (mul_pos hn_pos hK).le
  have hηK_pos : 0 < η K := hη0.trans_lt (hη h0_mem hK_mem hK)
  have hK_lt_nK : K < (n : ℝ) * K := by nlinarith
  have hη_lt : η K < η ((n : ℝ) * K) := hη hK_mem hnK_mem hK_lt_nK
  have h_sum_pos : 0 < η ((n : ℝ) * K) + η K := add_pos (hηK_pos.trans hη_lt) hηK_pos
  have h_den_pos : 0 < (n : ℝ) * K * (η ((n : ℝ) * K) + η K) :=
    mul_pos (mul_pos hn_pos hK) h_sum_pos
  have h_pref_pos : 0 < δ * K * (η ((n : ℝ) * K) - η K) :=
    mul_pos (mul_pos hδ hK) (sub_pos.mpr hη_lt)
  rw [exogCapPoolingDiffMultiNoExp_eq, sharingThresholdSlopeMulti_apply, lt_div_iff₀ h_den_pos]
  constructor
  · intro h
    exact sub_pos.mp (pos_of_mul_pos_right h h_pref_pos.le)
  · intro h
    exact mul_pos h_pref_pos (sub_pos.mpr h)

/-- Competition intensity erodes the linear sharing-sustainability threshold: for $a, K > 0$,
$b^\star(n, K)$ is strictly decreasing in the number of firms $n \ge 1$. -/
theorem sharingThresholdSlopeMulti_strictAnti {n₁ n₂ : ℕ} {a K : ℝ} {η : ℝ → ℝ}
    (hn₁ : 1 ≤ n₁) (hn : n₁ < n₂) (ha : 0 < a) (hK : 0 < K) (hη0 : 0 ≤ η 0)
    (hη : StrictMonoOn η (Set.Ici 0)) :
    sharingThresholdSlopeMulti n₂ a η K < sharingThresholdSlopeMulti n₁ a η K := by
  have hn1_pos : (0 : ℝ) < (n₁ : ℝ) := by
    have : (1 : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast hn₁
    linarith
  have hn12 : (n₁ : ℝ) < (n₂ : ℝ) := by exact_mod_cast hn
  have h0_mem : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
  have hK_mem : K ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr hK.le
  have hn1K_mem : (n₁ : ℝ) * K ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (mul_pos hn1_pos hK).le
  have hn2K_mem : (n₂ : ℝ) * K ∈ Set.Ici (0 : ℝ) :=
    Set.mem_Ici.mpr (mul_pos (hn1_pos.trans hn12) hK).le
  have hηK_pos : 0 < η K := hη0.trans_lt (hη h0_mem hK_mem hK)
  have hη1_pos : 0 < η ((n₁ : ℝ) * K) :=
    hη0.trans_lt (hη h0_mem hn1K_mem (mul_pos hn1_pos hK))
  have hη12 : η ((n₁ : ℝ) * K) < η ((n₂ : ℝ) * K) :=
    hη hn1K_mem hn2K_mem (mul_lt_mul_of_pos_right hn12 hK)
  have hden1_pos : 0 < (n₁ : ℝ) * K * (η ((n₁ : ℝ) * K) + η K) :=
    mul_pos (mul_pos hn1_pos hK) (add_pos hη1_pos hηK_pos)
  have hden_lt : (n₁ : ℝ) * K * (η ((n₁ : ℝ) * K) + η K) <
      (n₂ : ℝ) * K * (η ((n₂ : ℝ) * K) + η K) :=
    mul_lt_mul'' (mul_lt_mul_of_pos_right hn12 hK) (by linarith)
      (mul_pos hn1_pos hK).le (add_pos hη1_pos hηK_pos).le
  simp only [sharingThresholdSlopeMulti_apply]
  exact div_lt_div_of_pos_left ha hden1_pos hden_lt

end MultiFirmCournot

section BenchmarkExamples

/-- Baseline value of the canonical saturating learning curve $\eta_{\mathrm{sat}}(0) = 1$. -/
theorem saturatingLearningCurve_zero : saturatingLearningCurve 0 = 1 := by
  simp only [saturatingLearningCurve_apply]
  norm_num

/-- Non-negativity of $\eta_{\mathrm{sat}}(0)$. -/
theorem saturatingLearningCurve_nonneg_zero : 0 ≤ saturatingLearningCurve 0 := by
  rw [saturatingLearningCurve_zero]
  exact zero_le_one

/-- Benchmark verification: under the canonical saturating learning curve $\eta_{\mathrm{sat}}$,
isoelastic demand with $\varepsilon = 2$ yields strictly sustainable data pooling for all
$A, \delta, K > 0$. -/
theorem saturating_isoelastic_two_sustainable {A δ K : ℝ} (hA : 0 < A) (hδ : 0 < δ) (hK : 0 < K) :
    0 < generalExogCapPoolingDiff (isoelasticInvDemand A 2) δ saturatingLearningCurve K :=
  generalExogCapPoolingDiff_isoelastic_two_pos hA hδ hK
    (by rw [saturatingLearningCurve_zero]; exact zero_lt_one)
    strictMonoOn_saturatingLearningCurve

/-- Benchmark verification: under $\eta_{\mathrm{sat}}$, Figures 1–2 rational "Logit" demand
$P(Q) = \frac{a}{1 + kQ}$ yields strictly sustainable data pooling for all $a, k, \delta, K > 0$. -/
theorem saturating_logit_sustainable {a k δ K : ℝ}
    (ha : 0 < a) (hk : 0 < k) (hδ : 0 < δ) (hK : 0 < K) :
    0 < generalExogCapPoolingDiff (logitInvDemand a k) δ saturatingLearningCurve K :=
  generalExogCapPoolingDiff_logit_pos ha hk hδ hK saturatingLearningCurve_nonneg_zero
    strictMonoOn_saturatingLearningCurve

/-- Benchmark verification: under $\eta_{\mathrm{sat}}$ and ceiling-saturating binary logit
demand `saturatingLogitInvDemand 12 2 1`, pooling is strictly sustainable in the early market
($K = 1/4$) and strictly unsustainable in the maturing ceiling-approaching regime ($K = 2$). -/
theorem saturating_saturatingLogit_regime_split {δ : ℝ} (hδ : 0 < δ) :
    0 < generalExogCapPoolingDiff (saturatingLogitInvDemand 12 2 1) δ
        saturatingLearningCurve (1 / 4) ∧
      generalExogCapPoolingDiff (saturatingLogitInvDemand 12 2 1) δ
        saturatingLearningCurve 2 < 0 := by
  have hexp1 : 2 < Real.exp (1 : ℝ) :=
    by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hexp2 : 4 < Real.exp (2 : ℝ) := by
    have h2 : Real.exp (2 : ℝ) = Real.exp 1 * Real.exp 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  have hexpm2 : Real.exp (-(1 : ℝ) * 2) < 1 / 4 := by
    rw [neg_one_mul, Real.exp_neg, inv_eq_one_div, div_lt_div_iff₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have hchoke_gt : (48 / 5 : ℝ) < 12 / (1 + Real.exp (-(1 : ℝ) * 2)) := by
    have hden_pos : 0 < 1 + Real.exp (-(1 : ℝ) * 2) := by positivity
    exact (lt_div_iff₀ hden_pos).mpr (by linarith)
  constructor
  · refine generalExogCapPoolingDiff_saturatingLogit_pos (by norm_num) one_pos hδ
      (by norm_num) saturatingLearningCurve_nonneg_zero strictMonoOn_saturatingLearningCurve
      ?_ ?_
    · have hval : 2 * (1 / 4 : ℝ) * saturatingLearningCurve (2 * (1 / 4)) = 2 / 3 := by
        simp only [saturatingLearningCurve_apply]
        norm_num
      linarith
    · intro Q hQ
      have hval1 : 2 * (1 / 4 : ℝ) * saturatingLearningCurve (1 / 4) = 3 / 5 := by
        simp only [saturatingLearningCurve_apply]
        norm_num
      have hval2 : 2 * (1 / 4 : ℝ) * saturatingLearningCurve (2 * (1 / 4)) = 2 / 3 := by
        simp only [saturatingLearningCurve_apply]
        norm_num
      have hQ1 : 3 / 5 < Q := hval1 ▸ hQ.1
      have hQ2 : Q < 2 / 3 := hval2 ▸ hQ.2
      have hlog_pos : 0 < Real.log ((12 - Q) / Q) := by
        refine Real.log_pos ?_
        rw [one_lt_div (by linarith)]
        linarith
      nlinarith
  · refine generalExogCapPoolingDiff_saturatingLogit_neg (by norm_num) one_pos hδ
      (by norm_num) saturatingLearningCurve_nonneg_zero strictMonoOn_saturatingLearningCurve
      ?_ ?_
    · have hval : 2 * (2 : ℝ) * saturatingLearningCurve (2 * 2) = 36 / 5 := by
        simp only [saturatingLearningCurve_apply]
        norm_num
      linarith
    · intro Q hQ
      have hval1 : 2 * (2 : ℝ) * saturatingLearningCurve 2 = 20 / 3 := by
        simp only [saturatingLearningCurve_apply]
        norm_num
      have hval2 : 2 * (2 : ℝ) * saturatingLearningCurve (2 * 2) = 36 / 5 := by
        simp only [saturatingLearningCurve_apply]
        norm_num
      have hQ1 : 20 / 3 < Q := hval1 ▸ hQ.1
      have hQ2 : Q < 36 / 5 := hval2 ▸ hQ.2
      have hlog_neg : Real.log ((12 - Q) / Q) < 0 := by
        refine Real.log_neg (div_pos (by linarith) (by linarith)) ?_
        rw [div_lt_one (by linarith)]
        linarith
      nlinarith

/-- Benchmark verification: under $\eta_{\mathrm{sat}}$ and convex demand $P(Q) = a e^{-\beta Q}$,
pooling is sustainable when $2K \eta_{\mathrm{sat}}(2K) \le 1/\beta$ and unsustainable when
$1/\beta \le 2K \eta_{\mathrm{sat}}(K)$. -/
theorem saturating_convex_regime_split {a β δ K : ℝ}
    (ha : 0 < a) (hβ : 0 < β) (hδ : 0 < δ) (hK : 0 < K) :
    (2 * K * saturatingLearningCurve (2 * K) ≤ 1 / β →
      0 < generalExogCapPoolingDiff (convexInvDemand a β) δ saturatingLearningCurve K) ∧
    (1 / β ≤ 2 * K * saturatingLearningCurve K →
      generalExogCapPoolingDiff (convexInvDemand a β) δ saturatingLearningCurve K < 0) :=
  ⟨generalExogCapPoolingDiff_convex_pos_of_lt ha hβ hδ hK saturatingLearningCurve_nonneg_zero
      strictMonoOn_saturatingLearningCurve,
   generalExogCapPoolingDiff_convex_neg_of_gt ha hβ hδ hK saturatingLearningCurve_nonneg_zero
      strictMonoOn_saturatingLearningCurve⟩

end BenchmarkExamples

end Papers.arxiv_2607_00168
