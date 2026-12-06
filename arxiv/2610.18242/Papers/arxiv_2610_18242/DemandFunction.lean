module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Bagagiolo, Andrea Corli, Stefan
   Moreti, Massimiliano D. Rosini, "One-way pressure-independent valves with hysteresis and
   chattering", arXiv:2610.18242 (v1), https://arxiv.org/abs/2610.18242. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_18242.IntersectionStates

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Demand Function Regularity and Bounds

Positivity, closed-form identities, momentum bounds, $C^1$ regularity on $\Omega$, and
monotone-decrease estimates along $\mathsf{FL}_1^{u_\ell}$ for the demand function
$\overline{Q}(u)$, formalized under standard Lean axioms.

## Source correspondence

* `arXiv:2610.18242v1`, Section 2.3 (`\label{s:basic}`): Lemma 2.7 (`\label{e:SleepToken}`),
  and the upstream demand bound along $\mathsf{FL}_1^{u_\ell}$ used in Theorem 5.1
  (`\label{t:coherence}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2610_18242

open Set Filter Topology Asymptotics

/-! ### Positivity and Momentum Bounds (Lemma 2.7) -/

/-- Strict positivity $\frac{a \rho}{e} \exp(v(u)/a) > 0$ on $\Omega$ for $a > 0$. -/
theorem subsonicDemand_pos {a : ℝ} (ha : 0 < a) {u : ℝ × ℝ} (hu : u ∈ stateDomain) :
    0 < subsonicDemand a u := by
  have hu' := mem_stateDomain_iff.mp hu
  rw [subsonicDemand_def]; positivity

private lemma snd_le_subsonicDemand {a : ℝ} (ha : 0 < a) {u : ℝ × ℝ} (hu : u ∈ stateDomain) :
    u.2 ≤ subsonicDemand a u := by
  have hu' := mem_stateDomain_iff.mp hu
  have hexp : velocity u / a ≤ Real.exp (velocity u / a) / Real.exp 1 := by
    rw [← Real.exp_sub]; linarith [Real.add_one_le_exp (velocity u / a - 1)]
  rw [subsonicDemand_def]
  have hmul : (a * u.1) * (velocity u / a) ≤ (a * u.1) * (Real.exp (velocity u / a) / Real.exp 1) :=
    mul_le_mul_of_nonneg_left hexp (by positivity)
  have hlhs : (a * u.1) * (velocity u / a) = u.2 := by
    rw [velocity_def]; field_simp [ha.ne', hu'.ne']
  have hrhs : (a * u.1) * (Real.exp (velocity u / a) / Real.exp 1) =
      (a * u.1 / Real.exp 1) * Real.exp (velocity u / a) := by ring
  linarith

/-- Strict positivity $\overline{Q}(u) > 0$ on $\Omega$ for $a > 0$. -/
theorem demandFlow_pos {a : ℝ} (ha : 0 < a) {u : ℝ × ℝ} (hu : u ∈ stateDomain) :
    0 < demandFlow a u := by
  have hu' := mem_stateDomain_iff.mp hu
  by_cases h : a ≤ velocity u
  · rw [demandFlow_of_ge h]
    have hv : a ≤ u.2 / u.1 := velocity_def u ▸ h
    rw [le_div_iff₀ hu'] at hv; nlinarith
  · rw [demandFlow_of_lt (lt_of_not_ge h)]
    exact subsonicDemand_pos ha hu

/-- Subsonic/sonic identity $\overline{Q}(u) = \bar{q}(u)$ when $v(u) \le a$. -/
theorem demandFlow_eq_maxFlowQ_of_le {a : ℝ} (ha : 0 < a) {u : ℝ × ℝ} (hu : u ∈ stateDomain)
    (hvel : velocity u ≤ a) : demandFlow a u = maxFlowQ a u := by
  rw [maxFlowQ_subsonic ha hu hvel]
  rcases eq_or_lt_of_le hvel with heq | hlt
  · have hu' := mem_stateDomain_iff.mp hu
    rw [demandFlow_of_ge heq.ge, subsonicDemand_def, heq, div_self ha.ne', div_mul_cancel₀ _
      (Real.exp_pos 1).ne']
    rw [velocity_def] at heq; exact ((eq_div_iff hu'.ne').mp heq.symm).symm
  · exact demandFlow_of_lt hlt

/-- Global upper bound $\overline{Q}(u) \le \bar{q}(u)$ on $\Omega$. -/
theorem demandFlow_le_maxFlowQ {a : ℝ} (ha : 0 < a) {u : ℝ × ℝ} (hu : u ∈ stateDomain) :
    demandFlow a u ≤ maxFlowQ a u := by
  by_cases h : a ≤ velocity u
  · rw [demandFlow_of_ge h]; exact snd_le_maxFlowQ ha hu
  · rw [demandFlow_eq_maxFlowQ_of_le ha hu (le_of_lt (lt_of_not_ge h))]

/-- Global upper bound $\overline{Q}(u) \le \frac{a \rho}{e} \exp(v(u)/a)$ on $\Omega$. -/
theorem demandFlow_le_subsonicDemand {a : ℝ} (ha : 0 < a) {u : ℝ × ℝ} (hu : u ∈ stateDomain) :
    demandFlow a u ≤ subsonicDemand a u := by
  by_cases h : a ≤ velocity u
  · rw [demandFlow_of_ge h]; exact snd_le_subsonicDemand ha hu
  · rw [demandFlow_of_lt (lt_of_not_ge h)]

/-- Lower momentum bound $q \le \overline{Q}(u)$ on $\Omega$. -/
theorem snd_le_demandFlow {a : ℝ} (ha : 0 < a) {u : ℝ × ℝ} (hu : u ∈ stateDomain) :
    u.2 ≤ demandFlow a u := by
  by_cases h : a ≤ velocity u
  · rw [demandFlow_of_ge h]
  · rw [demandFlow_of_lt (lt_of_not_ge h)]; exact snd_le_subsonicDemand ha hu

/-- Lemma 2.7 interval inclusions: $0 < \overline{Q}(u)$ and
$\overline{Q}(u) \in [q, \frac{a \rho}{e} \exp(v(u)/a)]$ on $\Omega$. -/
theorem demandFlow_mem_Icc_subsonicDemand {a : ℝ} (ha : 0 < a) {u : ℝ × ℝ}
    (hu : u ∈ stateDomain) :
    0 < demandFlow a u ∧ demandFlow a u ∈ Icc u.2 (subsonicDemand a u) :=
  ⟨demandFlow_pos ha hu, snd_le_demandFlow ha hu, demandFlow_le_subsonicDemand ha hu⟩

/-- Interval inclusion $\overline{Q}(u) \in [q, \bar{q}(u)]$ on $\Omega$. -/
theorem demandFlow_mem_Icc_maxFlowQ {a : ℝ} (ha : 0 < a) {u : ℝ × ℝ} (hu : u ∈ stateDomain) :
    demandFlow a u ∈ Icc u.2 (maxFlowQ a u) :=
  ⟨snd_le_demandFlow ha hu, demandFlow_le_maxFlowQ ha hu⟩

/-! ### $C^1$ Regularity of `demandFlow` on $\Omega$ -/

private def subsonicDemandFDeriv (a : ℝ) (u : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  ((a - velocity u) * Real.exp (velocity u / a - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    Real.exp (velocity u / a - 1) • ContinuousLinearMap.snd ℝ ℝ ℝ

private def demandFDeriv (a : ℝ) (u : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  if a ≤ velocity u then ContinuousLinearMap.snd ℝ ℝ ℝ else subsonicDemandFDeriv a u

private lemma isOpen_stateDomain : IsOpen stateDomain := by
  rw [stateDomain_def]; exact isOpen_lt continuous_const continuous_fst

private lemma continuousOn_velocity : ContinuousOn velocity stateDomain := by
  rw [show velocity = fun v : ℝ × ℝ ↦ v.2 / v.1 from funext velocity_def]
  exact continuousOn_snd.div continuousOn_fst fun v hv ↦ (mem_stateDomain_iff.mp hv).ne'

private lemma hasFDerivAt_subsonicDemand {a : ℝ} (ha : 0 < a) {u : ℝ × ℝ} (hu : u ∈ stateDomain) :
    HasFDerivAt (subsonicDemand a) (subsonicDemandFDeriv a u) u := by
  have hu' := mem_stateDomain_iff.mp hu
  have hinv : HasFDerivAt (fun v : ℝ × ℝ ↦ v.1⁻¹)
      (-(u.1 ^ 2)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) u :=
    (hasDerivAt_inv hu'.ne').comp_hasFDerivAt u hasFDerivAt_fst
  have hvel : HasFDerivAt velocity ((-(velocity u / u.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (1 / u.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) u := by
    rw [show velocity = fun v : ℝ × ℝ ↦ v.2 * v.1⁻¹ from
      funext fun v ↦ by rw [velocity_def, div_eq_mul_inv]]
    refine ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := u)).mul hinv).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨dρ, dq⟩ ↦ ?_)
    simp; field_simp [hu'.ne']
  have hexp : HasFDerivAt (fun v : ℝ × ℝ ↦ Real.exp (a⁻¹ * velocity v))
      (Real.exp (a⁻¹ * velocity u) •
        (a⁻¹ • ((-(velocity u / u.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (1 / u.1) • ContinuousLinearMap.snd ℝ ℝ ℝ))) u :=
    (hvel.const_mul a⁻¹).exp
  rw [show subsonicDemand a = fun v : ℝ × ℝ ↦ (a / Real.exp 1 * v.1) * Real.exp (a⁻¹ * velocity v)
    from funext fun v ↦ by rw [subsonicDemand_def, inv_mul_eq_div]; ring]
  refine (((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := u)).const_mul
    (a / Real.exp 1)).mul hexp).congr_fderiv (ContinuousLinearMap.ext fun ⟨dρ, dq⟩ ↦ ?_)
  dsimp only [subsonicDemandFDeriv]
  simp [Real.exp_sub, inv_mul_eq_div]
  field_simp [hu'.ne', ha.ne', (Real.exp_pos 1).ne']; ring

private lemma hasFDerivAt_demandFlow {a : ℝ} (ha : 0 < a) {u : ℝ × ℝ} (hu : u ∈ stateDomain) :
    HasFDerivAt (demandFlow a) (demandFDeriv a u) u := by
  have hcont_vel : ContinuousAt velocity u :=
    (continuousOn_velocity u hu).continuousAt (isOpen_stateDomain.mem_nhds hu)
  rcases lt_trichotomy a (velocity u) with hgt | heq | hlt
  · have hev : demandFlow a =ᶠ[𝓝 u] Prod.snd := by
      filter_upwards [hcont_vel.eventually (Ioi_mem_nhds hgt)] with v hv
      exact demandFlow_of_ge (Set.mem_Ioi.mp hv).le
    simp only [demandFDeriv, hgt.le, ↓reduceIte]
    exact (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := u)).congr_of_eventuallyEq hev
  · have hsub := hasFDerivAt_subsonicDemand ha hu
    have hsub_eq : subsonicDemandFDeriv a u = ContinuousLinearMap.snd ℝ ℝ ℝ := by
      refine ContinuousLinearMap.ext fun ⟨dρ, dq⟩ ↦ ?_
      dsimp only [subsonicDemandFDeriv]
      simp [← heq, div_self ha.ne']
    have hsub_val : subsonicDemand a u = u.2 := by
      have hu' := mem_stateDomain_iff.mp hu
      rw [subsonicDemand_def, ← heq, div_self ha.ne', div_mul_cancel₀ _ (Real.exp_pos 1).ne']
      rw [velocity_def] at heq; exact (eq_div_iff hu'.ne').mp heq
    simp only [demandFDeriv, heq.le, ↓reduceIte]
    rw [hsub_eq] at hsub
    have hlit := hasFDerivAt_iff_isLittleO.mp hsub
    rw [hasFDerivAt_iff_isLittleO, isLittleO_iff]
    intro c hc
    filter_upwards [isOpen_stateDomain.mem_nhds hu, isLittleO_iff.mp hlit hc] with v hv hbound
    have h0 : 0 ≤ demandFlow a v - v.2 := sub_nonneg.mpr (snd_le_demandFlow ha hv)
    have h1 : demandFlow a v - v.2 ≤ subsonicDemand a v - v.2 :=
      sub_le_sub_right (demandFlow_le_subsonicDemand ha hv) v.2
    have hnorm1 : ‖demandFlow a v - demandFlow a u - (ContinuousLinearMap.snd ℝ ℝ ℝ) (v - u)‖ =
        demandFlow a v - v.2 := by
      rw [demandFlow_of_ge heq.le]
      simp only [ContinuousLinearMap.coe_snd', Prod.snd_sub,
        show demandFlow a v - u.2 - (v.2 - u.2) = demandFlow a v - v.2 by ring,
        Real.norm_of_nonneg h0]
    have hnorm2 : ‖subsonicDemand a v - subsonicDemand a u -
        (ContinuousLinearMap.snd ℝ ℝ ℝ) (v - u)‖ = subsonicDemand a v - v.2 := by
      rw [hsub_val]
      simp only [ContinuousLinearMap.coe_snd', Prod.snd_sub,
        show subsonicDemand a v - u.2 - (v.2 - u.2) = subsonicDemand a v - v.2 by ring,
        Real.norm_of_nonneg (h0.trans h1)]
    rw [hnorm1]; exact h1.trans (hnorm2 ▸ hbound)
  · have hev : demandFlow a =ᶠ[𝓝 u] subsonicDemand a := by
      filter_upwards [hcont_vel.eventually (Iio_mem_nhds hlt)] with v hv
      exact demandFlow_of_lt (Set.mem_Iio.mp hv)
    simp only [demandFDeriv, not_le.mpr hlt, ↓reduceIte]
    exact (hasFDerivAt_subsonicDemand ha hu).congr_of_eventuallyEq hev

private lemma continuousOn_demandFDeriv {a : ℝ} (ha : 0 < a) :
    ContinuousOn (demandFDeriv a) stateDomain := by
  let c₁ : ℝ → ℝ := fun t ↦ if a ≤ t then 0 else (a - t) * Real.exp (t / a - 1)
  let c₂ : ℝ → ℝ := fun t ↦ if a ≤ t then 1 else Real.exp (t / a - 1)
  have hexp_cont : Continuous (fun t : ℝ ↦ Real.exp (t / a - 1)) :=
    Real.continuous_exp.comp ((continuous_id.div_const a).sub continuous_const)
  have hc₁ : Continuous c₁ :=
    continuous_const.if_le ((continuous_const.sub continuous_id).mul hexp_cont)
      continuous_const continuous_id fun t ht ↦ by simp [ht]
  have hc₂ : Continuous c₂ :=
    continuous_const.if_le hexp_cont continuous_const continuous_id fun t ht ↦ by
      rw [← ht, div_self ha.ne', sub_self, Real.exp_zero]
  have heq : ∀ u, demandFDeriv a u = c₁ (velocity u) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      c₂ (velocity u) • ContinuousLinearMap.snd ℝ ℝ ℝ := fun u ↦ by
    dsimp [demandFDeriv, subsonicDemandFDeriv, c₁, c₂]
    by_cases h : a ≤ velocity u <;> simp [h]
  rw [show demandFDeriv a = fun u ↦ c₁ (velocity u) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      c₂ (velocity u) • ContinuousLinearMap.snd ℝ ℝ ℝ from funext heq]
  exact ((hc₁.comp_continuousOn continuousOn_velocity).smul continuousOn_const).add
    ((hc₂.comp_continuousOn continuousOn_velocity).smul continuousOn_const)

/-- Continuous differentiability $\overline{Q} \in \mathbf{C^1}(\Omega)$ for $a > 0$. -/
theorem contDiffOn_one_demandFlow {a : ℝ} (ha : 0 < a) :
    ContDiffOn ℝ 1 (demandFlow a) stateDomain := by
  rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by rfl,
    contDiffOn_succ_iff_fderiv_of_isOpen isOpen_stateDomain]
  refine ⟨fun u hu ↦ (hasFDerivAt_demandFlow ha hu).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  rw [contDiffOn_zero]
  exact (continuousOn_demandFDeriv ha).congr fun u hu ↦ (hasFDerivAt_demandFlow ha hu).fderiv

/-- Continuity $\overline{Q} \in \mathbf{C^0}(\Omega)$ for $a > 0$. -/
theorem continuousOn_demandFlow {a : ℝ} (ha : 0 < a) : ContinuousOn (demandFlow a) stateDomain :=
  (contDiffOn_one_demandFlow ha).continuousOn

/-! ### Demand Monotonicity Along `FL_1` -/

private lemma subsonicDemand_rarefactionCurve_one_eq {a : ℝ} (ha : 0 < a) {uL : ℝ × ℝ}
    (huL : uL ∈ stateDomain) {ρ : ℝ} (hρ : 0 < ρ) :
    subsonicDemand a (ρ, rarefactionCurve a 1 uL ρ) = subsonicDemand a uL := by
  have huL' := mem_stateDomain_iff.mp huL
  rw [subsonicDemand_def, subsonicDemand_def, velocity_mk, rarefactionCurve_def, pow_one,
    mul_div_cancel_right₀ _ hρ.ne', show (velocity uL + -1 * a * Real.log (ρ / uL.1)) / a =
      velocity uL / a - Real.log (ρ / uL.1) by field_simp [ha.ne']; ring,
    Real.exp_sub, Real.exp_log (div_pos hρ huL')]
  field_simp [huL'.ne', (Real.exp_pos 1).ne']

/-- Monotone bound $\frac{a \rho}{e} \exp(v(\rho, \mathcal{FL}_1^{u_\ell}(\rho))/a) \le
\frac{a \rho_\ell}{e} \exp(v(u_\ell)/a)$ for all $\rho > 0$. -/
theorem subsonicDemand_forwardLaxCurve_one_le {a : ℝ} (ha : 0 < a) {uL : ℝ × ℝ}
    (huL : uL ∈ stateDomain) {ρ : ℝ} (hρ : 0 < ρ) :
    subsonicDemand a (ρ, forwardLaxCurve a 1 uL ρ) ≤ subsonicDemand a uL := by
  rcases le_or_gt ρ uL.1 with hle | hgt
  · simp only [forwardLaxCurve_one, hle, ↓reduceIte]
    exact (subsonicDemand_rarefactionCurve_one_eq ha huL hρ).le
  · have hord := (laxCurves_order_of_gt ha huL hgt).2.1
    rw [← subsonicDemand_rarefactionCurve_one_eq ha huL hρ, subsonicDemand_def, subsonicDemand_def]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    rw [velocity_mk, velocity_mk]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hord.le hρ.le) ha.le

/-- Upstream demand decrease along $\mathsf{FL}_1^{u_\ell}$: for subsonic/sonic $u_\ell$
($v(u_\ell) \le a$) and $q_o \le \bar{q}(u_\ell)$,
$\overline{Q}(\hat{u}(q_o, u_\ell)) \le \overline{Q}(u_\ell)$. -/
theorem demandFlow_hatState_le_of_velocity_le {a q₀ : ℝ} (ha : 0 < a) {uL : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (hvel : velocity uL ≤ a) (hq₀ : q₀ ≤ maxFlowQ a uL) :
    demandFlow a (hatState a q₀ uL) ≤ demandFlow a uL := by
  have hmem := hatState_mem_stateDomain ha huL hq₀
  have hρ := hatRho_pos ha huL hq₀
  have hhat : hatState a q₀ uL = (hatRho a q₀ uL, forwardLaxCurve a 1 uL (hatRho a q₀ uL)) :=
    Prod.ext (hatState_fst _ _ _)
      ((hatState_snd _ _ _).trans (forwardLaxCurve_one_hatRho ha huL hq₀).symm)
  calc demandFlow a (hatState a q₀ uL)
      ≤ subsonicDemand a (hatState a q₀ uL) := demandFlow_le_subsonicDemand ha hmem
    _ = subsonicDemand a (hatRho a q₀ uL, forwardLaxCurve a 1 uL (hatRho a q₀ uL)) := by
        rw [hhat]
    _ ≤ subsonicDemand a uL := subsonicDemand_forwardLaxCurve_one_le ha huL hρ
    _ = demandFlow a uL := by
        rw [demandFlow_eq_maxFlowQ_of_le ha huL hvel, maxFlowQ_subsonic ha huL hvel]

end Papers.arxiv_2610_18242

end
