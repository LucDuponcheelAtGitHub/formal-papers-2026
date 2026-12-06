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

public import Papers.arxiv_2610_18242.DemandFunction
public import TauCeti.Analysis.BoundedVariation.OneDimensional.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.TestFunction.Divergence

/-!
# Entropy Pairs, Shock Dissipation, and Self-Similar 2D BV Regularity

Mechanical convex entropy pair witnessing `IsConvexEntropyPair`, Rankine-Hugoniot derivation for
piecewise $C^1$ weak solutions, convex entropy shock dissipation inequalities along $1$- and
$2$-shock curves, rarefaction fan flux and entropy derivatives, and self-similar 2D BV, local
integrability, and strip integration-by-parts identities, formalized under standard Lean axioms.

## Source correspondence

* `arXiv:2610.18242v1`, Section 2.1 (`\label{s:basic}`): `\label{e:RH1}`, `\label{e:RH2}`,
  Definition 2.2 (`\label{d:entro}`, `\label{e:econd}`).
* `arXiv:2610.18242v1`, Section 2.3 & Section 3 (`\label{s:flowv}`): `\label{d:csol}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_18242

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped Distributions ContDiff ENNReal

/-! ### Section 1: Mechanical Convex Entropy Pair -/

/-- Physical mechanical energy entropy $\mathcal{E}(\rho, q) = \frac{q^2}{2\rho} + a^2 \rho \ln
\rho$ on $\Omega$. -/
def mechanicalEntropy (a : ℝ) (u : ℝ × ℝ) : ℝ :=
  u.2 ^ 2 / (2 * u.1) + a ^ 2 * u.1 * Real.log u.1

theorem mechanicalEntropy_def (a : ℝ) (u : ℝ × ℝ) :
    mechanicalEntropy a u = u.2 ^ 2 / (2 * u.1) + a ^ 2 * u.1 * Real.log u.1 := by rfl

/-- Physical mechanical energy entropy flux $\mathcal{Q}(\rho, q) = \frac{q^3}{2\rho^2} + a^2 q
(\ln \rho + 1)$ on $\Omega$. -/
def mechanicalEntropyFlux (a : ℝ) (u : ℝ × ℝ) : ℝ :=
  u.2 ^ 3 / (2 * u.1 ^ 2) + a ^ 2 * u.2 * (Real.log u.1 + 1)

theorem mechanicalEntropyFlux_def (a : ℝ) (u : ℝ × ℝ) :
    mechanicalEntropyFlux a u = u.2 ^ 3 / (2 * u.1 ^ 2) + a ^ 2 * u.2 * (Real.log u.1 + 1) := by
  rfl

private lemma isOpen_stateDomain' : IsOpen stateDomain :=
  stateDomain_def ▸ isOpen_lt continuous_const continuous_fst

private lemma convex_stateDomain : Convex ℝ stateDomain :=
  stateDomain_def ▸ (convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.fst ℝ ℝ ℝ)

/-- The mechanical energy pair $(\mathcal{E}, \mathcal{Q})$ is a convex entropy pair on $\Omega$
for every sound speed $a \in \mathbb{R}$. -/
theorem isConvexEntropyPair_mechanicalEntropy {a : ℝ} :
    IsConvexEntropyPair a (mechanicalEntropy a) (mechanicalEntropyFlux a) := by
  have hne : ∀ u ∈ stateDomain, u.1 ≠ 0 := fun u hu ↦ (mem_stateDomain_iff.mp hu).ne'
  have hlog : ContDiffOn ℝ 1 (fun u : ℝ × ℝ ↦ Real.log u.1) stateDomain :=
    Real.contDiffOn_log.comp contDiffOn_fst fun u hu ↦ mem_compl_singleton_iff.mpr (hne u hu)
  have hEc : ContDiffOn ℝ 1 (mechanicalEntropy a) stateDomain := by
    rw [show mechanicalEntropy a = _ from funext (mechanicalEntropy_def a)]
    exact ((contDiffOn_snd.pow 2).div (contDiffOn_const.mul contDiffOn_fst)
      fun u hu ↦ mul_ne_zero two_ne_zero (hne u hu)).add
      ((contDiffOn_const.mul contDiffOn_fst).mul hlog)
  have hQc : ContDiffOn ℝ 1 (mechanicalEntropyFlux a) stateDomain := by
    rw [show mechanicalEntropyFlux a = _ from funext (mechanicalEntropyFlux_def a)]
    exact ((contDiffOn_snd.pow 3).div (contDiffOn_const.mul (contDiffOn_fst.pow 2))
      fun u hu ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (hne u hu))).add
      ((contDiffOn_const.mul contDiffOn_snd).mul (hlog.add contDiffOn_const))
  rw [isConvexEntropyPair_iff, isEntropyPair_def]
  refine ⟨⟨hEc, hQc, fun u hu ↦ ?_⟩, ?_⟩
  · have hu' := mem_stateDomain_iff.mp hu
    have hf := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := u)
    have hs := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := u)
    have hE : HasFDerivAt (mechanicalEntropy a) _ u :=
      (((hs.pow 2).mul ((hasDerivAt_inv (mul_ne_zero two_ne_zero hu'.ne')).comp_hasFDerivAt u
        (hf.const_mul 2))).add ((hf.const_mul (a ^ 2)).mul (hf.log hu'.ne'))).congr_of_eventuallyEq
        (Eventually.of_forall fun v ↦ by rw [mechanicalEntropy_def, div_eq_mul_inv]; rfl)
    have hQ : HasFDerivAt (mechanicalEntropyFlux a) _ u :=
      (((hs.pow 3).mul ((hasDerivAt_inv (mul_ne_zero two_ne_zero
        (pow_ne_zero 2 hu'.ne'))).comp_hasFDerivAt u ((hf.pow 2).const_mul 2))).add
        ((hs.const_mul (a ^ 2)).mul ((hf.log hu'.ne').add_const 1))).congr_of_eventuallyEq
        (Eventually.of_forall fun v ↦ by rw [mechanicalEntropyFlux_def, div_eq_mul_inv]; rfl)
    rw [hQ.fderiv, hE.fderiv, (hasFDerivAt_eulerFlux a hu).fderiv]
    refine ContinuousLinearMap.ext fun ⟨dρ, dq⟩ ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, add_apply,
      smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
      velocity_def, Function.comp_apply]
    field_simp [hu'.ne']; ring
  · have hkin : ConvexOn ℝ stateDomain (fun u : ℝ × ℝ ↦ u.2 ^ 2 / (2 * u.1)) := by
      refine ⟨convex_stateDomain, fun u hu v hv c d hc hd hcd ↦ ?_⟩
      have hu' := mem_stateDomain_iff.mp hu; have hv' := mem_stateDomain_iff.mp hv
      have hρ := mem_stateDomain_iff.mp (convex_stateDomain hu hv hc hd hcd)
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hρ ⊢
      have hd_eq : d = 1 - c := by linarith
      subst hd_eq
      rw [← sub_nonneg, show c * (u.2 ^ 2 / (2 * u.1)) + (1 - c) * (v.2 ^ 2 / (2 * v.1)) -
          (c * u.2 + (1 - c) * v.2) ^ 2 / (2 * (c * u.1 + (1 - c) * v.1)) =
          c * (1 - c) * (v.1 * u.2 - u.1 * v.2) ^ 2 /
            (2 * u.1 * v.1 * (c * u.1 + (1 - c) * v.1)) by
          field_simp [hu'.ne', hv'.ne', hρ.ne']; ring]
      exact div_nonneg (mul_nonneg (mul_nonneg hc hd) (sq_nonneg _)) (by positivity)
    have hlogc : ConvexOn ℝ stateDomain (fun u : ℝ × ℝ ↦ a ^ 2 * u.1 * Real.log u.1) := by
      refine ⟨convex_stateDomain, fun u hu v hv c d hc hd hcd ↦ ?_⟩
      have hm := Real.convexOn_mul_log.2 (mem_stateDomain_iff.mp hu).le
        (mem_stateDomain_iff.mp hv).le hc hd hcd
      simp only [smul_eq_mul, Prod.smul_fst, Prod.fst_add] at hm ⊢
      linarith [mul_le_mul_of_nonneg_left hm (sq_nonneg a)]
    exact (hkin.add hlogc).congr fun u _ ↦ (mechanicalEntropy_def a u).symm

/-! ### Section 2: Piecewise Regular Weak Solution Implies Rankine-Hugoniot -/

private lemma integrable_of_bound_compact {f : ℝ × ℝ → ℝ} {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hf : AEStronglyMeasurable f (volume.restrict K)) (C : ℝ) (hbd : ∀ x ∈ K, |f x| ≤ C)
    (hzero : ∀ x ∉ K, f x = 0) : Integrable f volume :=
  ((integrable_indicator_iff hK.measurableSet).mpr (IntegrableOn.of_bound hK.measure_lt_top hf C
    (by filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
        simpa [Real.norm_eq_abs] using hbd x hx))).congr
    (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ K <;> simp [hx, hzero])

private lemma deriv_eq_zero_of_notMem_tsupport {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∉ tsupport f) :
    deriv (fun t ↦ f (t, p.2)) p.1 = 0 ∧ deriv (fun x ↦ f (p.1, x)) p.2 = 0 :=
  have hev : f =ᶠ[𝓝 p] fun _ ↦ 0 := notMem_tsupport_iff_eventuallyEq.mp hp
  ⟨(hev.comp_tendsto ((continuousAt_id (x := p.1)).prodMk
      (continuousAt_const (x := p.1) (y := p.2)))).deriv_eq.trans (deriv_const p.1 0),
   (hev.comp_tendsto ((continuousAt_const (x := p.2) (y := p.1)).prodMk
      (continuousAt_id (x := p.2)))).deriv_eq.trans (deriv_const p.2 0)⟩

private lemma aestronglyMeasurable_if_lt_on {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    {ψ fM fP : ℝ × ℝ → ℝ} (hψ : ContinuousOn ψ V) (hfM : ContinuousOn fM V)
    (hfP : ContinuousOn fP V) :
    AEStronglyMeasurable (fun p ↦ if ψ p < 0 then fM p else fP p) (volume.restrict V) := by
  classical
  let S : Set (ℝ × ℝ) := V ∩ ψ ⁻¹' Iio (0 : ℝ)
  have hS : MeasurableSet S := (hψ.isOpen_inter_preimage hV isOpen_Iio).measurableSet
  exact (AEStronglyMeasurable.piecewise (s := S) hS.nullMeasurableSet
    ((hfM.aestronglyMeasurable hV.measurableSet).mono_measure Measure.restrict_le_self)
    ((hfP.aestronglyMeasurable hV.measurableSet).mono_measure Measure.restrict_le_self)).congr
    (ae_restrict_of_forall_mem hV.measurableSet fun p hp ↦ by
      by_cases hlt : ψ p < 0 <;> simp [S, Set.piecewise, hp, hlt])

private lemma measure_unitSquare_lt_top : volume (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) < ⊤ := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private lemma volume_real_unitSquare : volume.real (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) = 4 := by
  rw [Measure.real_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)]; norm_num

private lemma unit_bump_exists : ∃ (α : ℝ → ℝ) (Mα : ℝ),
    ContDiff ℝ ∞ α ∧ 0 ≤ Mα ∧ (∀ x, 0 ≤ α x ∧ |α x| ≤ 1 ∧ |deriv α x| ≤ Mα) ∧
    1 ≤ ∫ s in Ioo (-1 : ℝ) 1, α s ∧ (∀ s : ℝ, 1 ≤ |s| → α s = 0 ∧ deriv α s = 0) ∧
    (∀ z ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2), deriv α z = 0) ∧
    (∀ cM cP : ℝ,
      ∫ z in Ioo (-1 : ℝ) 1, (if z < 0 then cM else cP) * deriv α z = cM - cP) := by
  let α : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hα_c1 : ContDiff ℝ 1 (α : ℝ → ℝ) := α.contDiff
  have hα_zero : ∀ s : ℝ, 1 ≤ |s| → α s = 0 ∧ deriv α s = 0 := fun s hs ↦
    have h0 : α s = 0 := α.zero_of_le_dist (by simpa [Real.dist_eq] using hs)
    have hm : IsLocalMin (α : ℝ → ℝ) s :=
      Filter.Eventually.of_forall fun y ↦ by rw [h0]; exact α.nonneg
    ⟨h0, hm.deriv_eq_zero⟩
  obtain ⟨Mα', hMα'⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hα_c1.continuous_deriv le_rfl).continuousOn
  have hα_deriv : (∫ z in Ioo (-1 : ℝ) 0, deriv α z = 1) ∧
      (∫ z in Ioo (0 : ℝ) 1, deriv α z = -1) := by
    have hc : ContinuousOn (deriv α) univ := (hα_c1.continuous_deriv le_rfl).continuousOn
    have hd : ∀ x : ℝ, DifferentiableAt ℝ α x := fun x ↦ hα_c1.differentiable one_ne_zero x
    refine ⟨?_, ?_⟩ <;> rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le
        (by norm_num), intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ hd x)
        (hc.mono (subset_univ _)).intervalIntegrable]
    · rw [α.one_of_mem_closedBall (by simp [α]), (hα_zero (-1) (by norm_num)).1, sub_zero]
    · rw [(hα_zero 1 (by norm_num)).1, α.one_of_mem_closedBall (by simp [α]), zero_sub]
  refine ⟨α, max Mα' 0, α.contDiff, le_max_right _ _, fun x ↦ ⟨α.nonneg,
    (abs_of_nonneg α.nonneg).symm ▸ α.le_one, by
      by_cases hx : 1 ≤ |x|; · simp [(hα_zero x hx).2]
      · exact (hMα' x (abs_le.mp (not_le.mp hx).le)).trans (le_max_left _ _)⟩, ?_,
    hα_zero, fun z hz ↦ (α.eventuallyEq_one_of_mem_ball (by
      dsimp [α]; rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt])).deriv_eq.trans (by simp),
    fun cM cP ↦ ?_⟩
  · have hcon : EqOn α (fun _ ↦ 1) (Ioo (-(1 / 2 : ℝ)) (1 / 2)) := fun s hs ↦
      α.one_of_mem_closedBall (by
        dsimp [α]; rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
        exact ⟨hs.1.le, hs.2.le⟩)
    calc (1 : ℝ) = ∫ s in Ioo (-(1 / 2 : ℝ)) (1 / 2), α s := by
          rw [setIntegral_congr_fun measurableSet_Ioo hcon, setIntegral_const, smul_eq_mul,
            mul_one, Real.volume_real_Ioo]; norm_num
      _ ≤ ∫ s in Ioo (-1 : ℝ) 1, α s := setIntegral_mono_set
          (α.continuous.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
          (ae_of_all _ fun _ ↦ α.nonneg)
          (ae_of_all _ (fun _ hx ↦ Ioo_subset_Ioo (by norm_num) (by norm_num) hx))
  · have hint : ∀ s, s ⊆ Ioo (-1 : ℝ) 1 → ∀ c : ℝ,
        IntegrableOn (fun z ↦ c * deriv α z) s volume := fun s hs c ↦
      ((hα_c1.continuous_deriv le_rfl).continuousOn.const_mul c).integrableOn_Icc.mono_set
        (hs.trans Ioo_subset_Icc_self)
    have h1 : IntegrableOn (fun z ↦ (if z < 0 then cM else cP) * deriv α z)
        (Ioo (-1 : ℝ) 0) volume := (hint (Ioo (-1) 0) (fun _ h ↦ ⟨h.1, h.2.trans zero_lt_one⟩)
      cM).congr_fun (fun z hz ↦ by simp [hz.2]) measurableSet_Ioo
    have h2 : IntegrableOn (fun z ↦ (if z < 0 then cM else cP) * deriv α z)
        (Ico (0 : ℝ) 1) volume := (hint (Ico 0 1) (fun _ h ↦ ⟨by linarith [h.1], h.2⟩)
      cP).congr_fun (fun z hz ↦ by simp [not_lt.mpr hz.1]) measurableSet_Ico
    rw [← Ioo_union_Ico_eq_Ioo (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) ≤ 1),
      setIntegral_union ((Set.disjoint_left (s := Ioo (-1 : ℝ) 0) (t := Ico (0 : ℝ) 1)).mpr
        fun _ hx1 hx2 ↦ hx2.1.not_gt hx1.2) measurableSet_Ico h1 h2,
      setIntegral_congr_fun (g := fun z ↦ cM * deriv α z) measurableSet_Ioo
        (fun z h ↦ by simp [h.2]),
      setIntegral_congr_fun (g := fun z ↦ cP * deriv α z) measurableSet_Ico
        (fun z h ↦ by simp [not_lt.mpr h.1]),
      ← restrict_Ioo_eq_restrict_Ico, integral_const_mul, integral_const_mul,
      hα_deriv.1, hα_deriv.2]; ring

private lemma rankineHugoniot_shear_zero {U : Set (ℝ × ℝ)} (hU_open : IsOpen U) {t₀ : ℝ}
    {γ : ℝ → ℝ} (hγ_c : ContinuousOn γ (Prod.fst '' U)) {g₁ g₂ gM₁ gM₂ gP₁ gP₂ : ℝ × ℝ → ℝ}
    (hgM_cont : ContinuousOn gM₁ U ∧ ContinuousOn gM₂ U)
    (hgP_cont : ContinuousOn gP₁ U ∧ ContinuousOn gP₂ U)
    (hgM_eq : ∀ p ∈ U, p.2 < γ p.1 → g₁ p = gM₁ p ∧ g₂ p = gM₂ p)
    (hgP_eq : ∀ p ∈ U, γ p.1 < p.2 → g₁ p = gP₁ p ∧ g₂ p = gP₂ p)
    (hweak : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ p in U, (g₁ p * deriv (fun t ↦ φ (t, p.2)) p.1 +
        g₂ p * deriv (fun x ↦ φ (p.1, x)) p.2) = 0)
    {α : ℝ → ℝ} {Mα : ℝ} (hα_cd : ContDiff ℝ ∞ α) (hMα : 0 ≤ Mα)
    (hα_bd : ∀ x, 0 ≤ α x ∧ |α x| ≤ 1 ∧ |deriv α x| ≤ Mα)
    (hα_zero : ∀ s : ℝ, 1 ≤ |s| → α s = 0 ∧ deriv α s = 0)
    {B : Set (ℝ × ℝ)} (hB_cpt : IsCompact B) (hB_sub : B ⊆ U)
    {σ κ ε η Mg Mg₂ : ℝ} (hκ : 0 < κ) (hε : 0 < ε) (hη_eq : η = κ * ε)
    (hsz_mem_B : ∀ p : ℝ × ℝ, |(p.1 - t₀) / ε| < 1 →
      |(p.2 - γ t₀ - σ * (p.1 - t₀)) / η| < 1 → p ∈ B)
    (hg_bd : ∀ p ∈ B, |gM₁ p| ≤ Mg ∧ |gP₁ p| ≤ Mg ∧ |gM₂ p| ≤ Mg₂ ∧ |gP₂ p| ≤ Mg₂) :
    let Φ : ℝ × ℝ → ℝ × ℝ := fun q ↦ (t₀ + ε * q.1, γ t₀ + σ * ε * q.1 + η * q.2)
    let gT₁ : ℝ × ℝ → ℝ := fun p ↦ if p.2 - γ p.1 < 0 then gM₁ p else gP₁ p
    let gT₂ : ℝ × ℝ → ℝ := fun p ↦ if p.2 - γ p.1 < 0 then gM₂ p else gP₂ p
    let T₁ : ℝ × ℝ → ℝ := fun q ↦ κ * gT₁ (Φ q) * deriv α q.1 * α q.2
    let T₂ : ℝ × ℝ → ℝ := fun q ↦ (gT₂ (Φ q) - σ * gT₁ (Φ q)) * α q.1 * deriv α q.2
    IntegrableOn T₁ (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) volume ∧
      IntegrableOn T₂ (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) volume ∧
      |∫ q in Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, T₁ q| ≤ κ * Mg * Mα * 4 ∧
      ∫ q in Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, (T₁ q + T₂ q) = 0 := by
  have hη : 0 < η := hη_eq ▸ mul_pos hκ hε
  have hα_c1 : ContDiff ℝ 1 α := hα_cd.of_le (by simp)
  have hαd_cont : Continuous (deriv α) := hα_c1.continuous_deriv le_rfl
  let s_of : ℝ × ℝ → ℝ := fun p ↦ (p.1 - t₀) / ε
  let z_of : ℝ × ℝ → ℝ := fun p ↦ (p.2 - γ t₀ - σ * (p.1 - t₀)) / η
  let φ : ℝ × ℝ → ℝ := fun p ↦ α (s_of p) * α (z_of p)
  have hφ_cd : ContDiff ℝ ∞ φ :=
    (hα_cd.comp ((contDiff_fst.sub contDiff_const).div_const ε)).mul (hα_cd.comp
      (((contDiff_snd.sub contDiff_const).sub (contDiff_const.mul
        (contDiff_fst.sub contDiff_const))).div_const η))
  have hφ_supp : tsupport φ ⊆ B := closure_minimal (fun p hp ↦ hsz_mem_B p
    (by by_contra h; exact hp (by simp [φ, s_of, (hα_zero _ (not_lt.mp h)).1]))
    (by by_contra h; exact hp (by simp [φ, z_of, (hα_zero _ (not_lt.mp h)).1]))) hB_cpt.isClosed
  have hweak_φ := hweak φ hφ_cd
    (.of_support_subset_isCompact hB_cpt (subset_closure.trans hφ_supp)) (hφ_supp.trans hB_sub)
  have hc_sub : ContinuousOn (fun p : ℝ × ℝ ↦ p.2 - γ p.1) U :=
    continuousOn_snd.sub (hγ_c.comp continuousOn_fst fun p hp ↦ ⟨p, hp, rfl⟩)
  have hgraph_null : volume {p ∈ U | p.2 = γ p.1} = 0 := by
    have hS_meas : MeasurableSet {p ∈ U | p.2 = γ p.1} := by
      rw [show {p ∈ U | p.2 = γ p.1} = U \ (U ∩ (fun p : ℝ × ℝ ↦ p.2 - γ p.1) ⁻¹' {0}ᶜ) from
        by ext p; simp [sub_eq_zero]]
      exact hU_open.measurableSet.diff
        (hc_sub.isOpen_inter_preimage hU_open isClosed_singleton.isOpen_compl).measurableSet
    rw [Measure.volume_eq_prod, Measure.prod_apply hS_meas]
    simp_rw [show ∀ t : ℝ, volume (Prod.mk t ⁻¹' {p ∈ U | p.2 = γ p.1}) = 0 from
      fun t ↦ measure_mono_null (fun _ h ↦ h.2) (measure_singleton (γ t)), lintegral_zero]
  let gT₁ : ℝ × ℝ → ℝ := fun p ↦ if p.2 - γ p.1 < 0 then gM₁ p else gP₁ p
  let gT₂ : ℝ × ℝ → ℝ := fun p ↦ if p.2 - γ p.1 < 0 then gM₂ p else gP₂ p
  let H : ℝ × ℝ → ℝ := fun p ↦ (1 / ε) * gT₁ p * deriv α (s_of p) * α (z_of p) +
    (1 / η) * (gT₂ p - σ * gT₁ p) * α (s_of p) * deriv α (z_of p)
  have hα_d : ∀ x, HasDerivAt α (deriv α x) x :=
    fun x ↦ (hα_c1.differentiable one_ne_zero x).hasDerivAt
  have hdt_φ : ∀ p : ℝ × ℝ, deriv (fun t ↦ φ (t, p.2)) p.1 =
      (1 / ε) * deriv α (s_of p) * α (z_of p) - (σ / η) * α (s_of p) * deriv α (z_of p) :=
    fun p ↦ by
      have hd1 : HasDerivAt (fun t ↦ α ((t - t₀) / ε)) (deriv α (s_of p) * (1 / ε)) p.1 :=
        (hα_d (s_of p)).comp p.1 (((hasDerivAt_id' p.1).sub_const t₀).div_const ε)
      have hd2 : HasDerivAt (fun t ↦ α ((p.2 - γ t₀ - σ * (t - t₀)) / η))
          (deriv α (z_of p) * ((0 - σ * 1) / η)) p.1 :=
        (hα_d (z_of p)).comp p.1 (((hasDerivAt_const p.1 (p.2 - γ t₀)).sub
          (((hasDerivAt_id' p.1).sub_const t₀).const_mul σ)).div_const η)
      exact ((hd1.mul hd2).congr_deriv (by dsimp only [s_of, z_of]; ring)).deriv
  have hdx_φ : ∀ p : ℝ × ℝ, deriv (fun x ↦ φ (p.1, x)) p.2 =
      (1 / η) * α (s_of p) * deriv α (z_of p) := fun p ↦ by
    have hd : HasDerivAt (fun x ↦ α ((x - γ t₀ - σ * (p.1 - t₀)) / η))
        (deriv α (z_of p) * (1 / η)) p.2 :=
      (hα_d (z_of p)).comp p.2 ((((hasDerivAt_id' p.2).sub_const (γ t₀)).sub_const
        (σ * (p.1 - t₀))).div_const η)
    exact ((hd.const_mul (α (s_of p))).congr_deriv (by dsimp only [s_of, z_of]; ring)).deriv
  have hH_ae : ∀ᵐ p ∂volume.restrict U,
      g₁ p * deriv (fun t ↦ φ (t, p.2)) p.1 + g₂ p * deriv (fun x ↦ φ (p.1, x)) p.2 = H p := by
    rw [ae_restrict_iff' hU_open.measurableSet]
    filter_upwards [compl_mem_ae_iff.mpr hgraph_null] with p hp hU
    rcases lt_or_gt_of_ne (fun h ↦ hp ⟨hU, h⟩) with hlt | hgt
    · simp only [H, gT₁, gT₂, sub_lt_zero.mpr hlt, ↓reduceIte,
        (hgM_eq p hU hlt).1, (hgM_eq p hU hlt).2, hdt_φ p, hdx_φ p]; ring
    · simp only [H, gT₁, gT₂, not_lt.mpr (sub_nonneg.mpr hgt.le), ↓reduceIte,
        (hgP_eq p hU hgt).1, (hgP_eq p hU hgt).2, hdt_φ p, hdx_φ p]; ring
  have hH_zero : ∀ p ∉ B, H p = 0 := fun p hp ↦ by
    have hge : 1 ≤ |s_of p| ∨ 1 ≤ |z_of p| := by
      by_contra h; push Not at h; exact hp (hsz_mem_B p h.1 h.2)
    rcases hge with h | h <;> simp [H, (hα_zero _ h).1, (hα_zero _ h).2]
  have hg_bd' : ∀ p ∈ B, |gT₁ p| ≤ Mg ∧ |gT₂ p| ≤ Mg₂ := fun p hp ↦ by
    dsimp [gT₁, gT₂]; split_ifs
    exacts [⟨(hg_bd p hp).1, (hg_bd p hp).2.2.1⟩, ⟨(hg_bd p hp).2.1, (hg_bd p hp).2.2.2⟩]
  have hH_int : Integrable H volume := by
    have hg1m :=
      (aestronglyMeasurable_if_lt_on hU_open hc_sub hgM_cont.1 hgP_cont.1).mono_set hB_sub
    have hg2m :=
      (aestronglyMeasurable_if_lt_on hU_open hc_sub hgM_cont.2 hgP_cont.2).mono_set hB_sub
    have hs_c : Continuous s_of := (continuous_fst.sub continuous_const).div_const ε
    have hz_c : Continuous z_of := ((continuous_snd.sub continuous_const).sub
      (continuous_const.mul (continuous_fst.sub continuous_const))).div_const η
    refine integrable_of_bound_compact hB_cpt ((((aestronglyMeasurable_const.mul hg1m).mul
      (hαd_cont.comp hs_c).aestronglyMeasurable).mul
      (hα_cd.continuous.comp hz_c).aestronglyMeasurable).add (((aestronglyMeasurable_const.mul
      (hg2m.sub (aestronglyMeasurable_const.mul hg1m))).mul
      (hα_cd.continuous.comp hs_c).aestronglyMeasurable).mul
      (hαd_cont.comp hz_c).aestronglyMeasurable))
      ((1 / ε) * Mg * Mα + (1 / η) * (Mg₂ + |σ| * Mg) * Mα) (fun p hp ↦ ?_) hH_zero
    obtain ⟨hg1b, hg2b⟩ := hg_bd' p hp
    have hMg0 : 0 ≤ Mg := (abs_nonneg _).trans hg1b
    have hMg2 : 0 ≤ Mg₂ := (abs_nonneg _).trans hg2b
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hε)]
      exact (by gcongr; exacts [(hα_bd _).2.2, (hα_bd _).2.1] : _ ≤ (1 / ε) * Mg * Mα * 1).trans_eq
        (mul_one _)
    · rw [abs_mul, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hη)]
      exact (by gcongr; exacts [(abs_sub _ _).trans (by rw [abs_mul]; gcongr), (hα_bd _).2.1,
        (hα_bd _).2.2] : _ ≤ (1 / η) * (Mg₂ + |σ| * Mg) * 1 * Mα).trans_eq (by ring)
  let Φ : ℝ × ℝ → ℝ × ℝ := fun q ↦ (t₀ + ε * q.1, γ t₀ + σ * ε * q.1 + η * q.2)
  have hH_coord : ∫ s : ℝ, ∫ z : ℝ, η * H (Φ (s, z)) = 0 := by
    have h0 : ∫ p : ℝ × ℝ, H p = 0 := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun p hp ↦
        hH_zero p fun hm ↦ hp (hB_sub hm)]
      exact (integral_congr_ae hH_ae).symm.trans hweak_φ
    rw [Measure.volume_eq_prod, integral_prod _ (Measure.volume_eq_prod ℝ ℝ ▸ hH_int)] at h0
    have hlin : ∀ (f : ℝ → ℝ) (c r : ℝ), 0 < r → ∫ x : ℝ, f (c + r * x) = r⁻¹ * ∫ x, f x :=
      fun f c r hr0 ↦ (Measure.integral_comp_mul_left (fun y ↦ f (c + y)) r).trans
        (by rw [abs_of_pos (inv_pos.mpr hr0), smul_eq_mul, integral_add_left_eq_self f c])
    have hx_chg : ∀ t : ℝ, ∫ z : ℝ, η * H (t, γ t₀ + σ * (t - t₀) + η * z) = ∫ x, H (t, x) :=
      fun t ↦ by
        rw [integral_const_mul, hlin (fun x ↦ H (t, x)) _ η hη, mul_inv_cancel_left₀ hη.ne']
    have ht_chg : ∫ s : ℝ, ∫ z : ℝ, η * H (Φ (s, z)) =
        ε⁻¹ * ∫ t : ℝ, ∫ z : ℝ, η * H (t, γ t₀ + σ * (t - t₀) + η * z) := by
      rw [← hlin (fun t ↦ ∫ z : ℝ, η * H (t, γ t₀ + σ * (t - t₀) + η * z)) t₀ ε hε]
      exact integral_congr_ae (Eventually.of_forall fun s ↦ integral_congr_ae
        (Eventually.of_forall fun z ↦ by dsimp [Φ]; ring_nf))
    simp_rw [ht_chg, hx_chg, h0, mul_zero]
  let S₁ : Set (ℝ × ℝ) := Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1
  have hS₁_open : IsOpen S₁ := isOpen_Ioo.prod isOpen_Ioo
  let T₁ : ℝ × ℝ → ℝ := fun q ↦ κ * gT₁ (Φ q) * deriv α q.1 * α q.2
  let T₂ : ℝ × ℝ → ℝ := fun q ↦ (gT₂ (Φ q) - σ * gT₁ (Φ q)) * α q.1 * deriv α q.2
  have hΦ_mem_B : ∀ q ∈ S₁, Φ q ∈ B := fun q hq ↦ hsz_mem_B (Φ q)
    (by dsimp [Φ]; rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hε.ne', abs_lt]; exact hq.1)
    (by dsimp [Φ]; rw [show γ t₀ + σ * ε * q.1 + η * q.2 - γ t₀ - σ * (t₀ + ε * q.1 - t₀) =
          η * q.2 by ring, mul_div_cancel_left₀ _ hη.ne', abs_lt]; exact hq.2)
  have hH_Φ : ∀ s z : ℝ, η * H (Φ (s, z)) = T₁ (s, z) + T₂ (s, z) := fun s z ↦ by
    have hs : s_of (Φ (s, z)) = s := by dsimp [s_of, Φ]; field_simp [hε.ne']; ring
    have hz : z_of (Φ (s, z)) = z := by dsimp [z_of, Φ]; field_simp [hη.ne']; ring
    dsimp [H, T₁, T₂]; rw [hs, hz]; field_simp [hε.ne', hη.ne']; rw [hη_eq]; ring
  have hΦ_cont : Continuous Φ := (continuous_const.add (continuous_const.mul continuous_fst)).prodMk
    ((continuous_const.add (continuous_const.mul continuous_fst)).add
      (continuous_const.mul continuous_snd))
  have hT_meas : AEStronglyMeasurable (fun q ↦ gT₁ (Φ q)) (volume.restrict S₁) ∧
      AEStronglyMeasurable (fun q ↦ gT₂ (Φ q)) (volume.restrict S₁) :=
    ⟨aestronglyMeasurable_if_lt_on hS₁_open (hc_sub.comp hΦ_cont.continuousOn fun q h ↦ hB_sub
        (hΦ_mem_B q h)) (hgM_cont.1.comp hΦ_cont.continuousOn fun q h ↦ hB_sub (hΦ_mem_B q h))
        (hgP_cont.1.comp hΦ_cont.continuousOn fun q h ↦ hB_sub (hΦ_mem_B q h)),
     aestronglyMeasurable_if_lt_on hS₁_open (hc_sub.comp hΦ_cont.continuousOn fun q h ↦ hB_sub
        (hΦ_mem_B q h)) (hgM_cont.2.comp hΦ_cont.continuousOn fun q h ↦ hB_sub (hΦ_mem_B q h))
        (hgP_cont.2.comp hΦ_cont.continuousOn fun q h ↦ hB_sub (hΦ_mem_B q h))⟩
  have hInt_S₁ : ∀ {f : ℝ × ℝ → ℝ} (C : ℝ), AEStronglyMeasurable f (volume.restrict S₁) →
      (∀ q ∈ S₁, |f q| ≤ C) → IntegrableOn f S₁ volume := fun C hm hbd ↦
    IntegrableOn.of_bound measure_unitSquare_lt_top hm C (ae_restrict_of_forall_mem
      hS₁_open.measurableSet fun q hq ↦ by simpa [Real.norm_eq_abs] using hbd q hq)
  have hT₁_bd_pt : ∀ q ∈ S₁, |T₁ q| ≤ κ * Mg * Mα := fun q hq ↦ by
    have hMg0 : 0 ≤ Mg := (abs_nonneg _).trans (hg_bd' (Φ q) (hΦ_mem_B q hq)).1
    dsimp [T₁]; rw [abs_mul, abs_mul, abs_mul, abs_of_pos hκ]
    exact (by gcongr; exacts [(hg_bd' _ (hΦ_mem_B q hq)).1, (hα_bd q.1).2.2,
      (hα_bd q.2).2.1] : _ ≤ κ * Mg * Mα * 1).trans_eq (mul_one _)
  have hT₁_int : IntegrableOn T₁ S₁ volume := hInt_S₁ (κ * Mg * Mα)
    (((aestronglyMeasurable_const.mul hT_meas.1).mul
      (hαd_cont.measurable.comp measurable_fst).aestronglyMeasurable).mul
      (hα_cd.continuous.measurable.comp measurable_snd).aestronglyMeasurable) hT₁_bd_pt
  have hT₂_int : IntegrableOn T₂ S₁ volume := hInt_S₁ ((Mg₂ + |σ| * Mg) * Mα)
    (((hT_meas.2.sub (aestronglyMeasurable_const.mul hT_meas.1)).mul
      (hα_cd.continuous.measurable.comp measurable_fst).aestronglyMeasurable).mul
      (hαd_cont.measurable.comp measurable_snd).aestronglyMeasurable) fun q hq ↦ by
    obtain ⟨hg1, hg2⟩ := hg_bd' (Φ q) (hΦ_mem_B q hq)
    have hMg0 : 0 ≤ Mg := (abs_nonneg _).trans hg1; have hMg2 : 0 ≤ Mg₂ := (abs_nonneg _).trans hg2
    dsimp [T₂]; rw [abs_mul, abs_mul]
    exact (by gcongr; exacts [(abs_sub _ _).trans (by rw [abs_mul]; gcongr),
      (hα_bd q.1).2.1, (hα_bd q.2).2.2] : _ ≤ (Mg₂ + |σ| * Mg) * 1 * Mα).trans_eq (by ring)
  have hT₁_bd : |∫ q in S₁, T₁ q| ≤ κ * Mg * Mα * 4 := by
    have hle := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := S₁) (f := T₁)
      measure_unitSquare_lt_top (C := κ * Mg * Mα) fun q hq ↦ by
        rw [Real.norm_eq_abs]; exact hT₁_bd_pt q hq
    rwa [Real.norm_eq_abs, volume_real_unitSquare] at hle
  refine ⟨hT₁_int, hT₂_int, hT₁_bd, ?_⟩
  have hcomp : ∀ s z : ℝ, (s ∉ Ioo (-1) 1 ∨ z ∉ Ioo (-1) 1) → T₁ (s, z) + T₂ (s, z) = 0 := by
    rintro s z (h | h) <;> [have hge : 1 ≤ |s| := not_lt.mp fun h' ↦ h (abs_lt.mp h');
      have hge : 1 ≤ |z| := not_lt.mp fun h' ↦ h (abs_lt.mp h')] <;>
      simp [T₁, T₂, (hα_zero _ hge).1, (hα_zero _ hge).2]
  have hs_eq : ∫ s : ℝ, ∫ z : ℝ, (T₁ (s, z) + T₂ (s, z)) =
      ∫ s in Ioo (-1) 1, ∫ z in Ioo (-1) 1, (T₁ (s, z) + T₂ (s, z)) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo (-1) 1) fun s hs ↦ by
      simp_rw [hcomp s _ (Or.inl hs), integral_zero]]
    exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦
      (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo (-1) 1) fun z hz ↦
        hcomp s z (Or.inr hz)).symm
  simp_rw [hH_Φ] at hH_coord
  rwa [hs_eq, ← setIntegral_prod (fun q ↦ T₁ q + T₂ q)
    (Measure.volume_eq_prod ℝ ℝ ▸ (hT₁_int.add hT₂_int))] at hH_coord

private lemma rankineHugoniot_comp_of_weak {U : Set (ℝ × ℝ)} (hU_open : IsOpen U) {t₀ : ℝ}
    {γ : ℝ → ℝ} (hγ : ContDiffOn ℝ 1 γ (Prod.fst '' U)) (hp₀ : (t₀, γ t₀) ∈ U)
    (hfst_open : IsOpen (Prod.fst '' U)) {g₁ g₂ gM₁ gM₂ gP₁ gP₂ : ℝ × ℝ → ℝ}
    (hgM_cont : ContinuousOn gM₁ U ∧ ContinuousOn gM₂ U)
    (hgP_cont : ContinuousOn gP₁ U ∧ ContinuousOn gP₂ U)
    (hgM_eq : ∀ p ∈ U, p.2 < γ p.1 → g₁ p = gM₁ p ∧ g₂ p = gM₂ p)
    (hgP_eq : ∀ p ∈ U, γ p.1 < p.2 → g₁ p = gP₁ p ∧ g₂ p = gP₂ p)
    (hweak : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ p in U, (g₁ p * deriv (fun t ↦ φ (t, p.2)) p.1 +
        g₂ p * deriv (fun x ↦ φ (p.1, x)) p.2) = 0) :
    (gP₁ (t₀, γ t₀) - gM₁ (t₀, γ t₀)) * deriv γ t₀ = gP₂ (t₀, γ t₀) - gM₂ (t₀, γ t₀) := by
  obtain ⟨α, Mα, hα_cd, hMα, hα_bd, hα_int, hα_zero, hα_half, hα_jump⟩ := unit_bump_exists
  set p₀ : ℝ × ℝ := (t₀, γ t₀); set σ := deriv γ t₀
  set diff := (gP₂ p₀ - gM₂ p₀) - σ * (gP₁ p₀ - gM₁ p₀)
  by_contra hne
  have hdiff_pos : 0 < |diff| := abs_pos.mpr (sub_ne_zero.mpr fun h ↦ hne (by linarith))
  set τ₀ := |diff| / (16 * (1 + |σ|) * (Mα + 1)); have hτ₀ : 0 < τ₀ := by positivity
  have hcont_bd : ∀ {f : ℝ × ℝ → ℝ}, ContinuousOn f U → ∀ᶠ p in 𝓝 p₀, |f p - f p₀| ≤ τ₀ := by
    intro f hf
    simpa [Real.dist_eq] using
      ((hf p₀ hp₀).continuousAt (hU_open.mem_nhds hp₀)).eventually
        (Metric.closedBall_mem_nhds _ hτ₀)
  have hmem_U : ∀ᶠ p in 𝓝 p₀, p ∈ U := hU_open.mem_nhds hp₀
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_mem⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hmem_U.and ((hcont_bd hgM_cont.1).and ((hcont_bd hgM_cont.2).and
      ((hcont_bd hgP_cont.1).and (hcont_bd hgP_cont.2)))))
  set B := Metric.closedBall p₀ ρ₀
  have hMg_bd : ∀ p ∈ B, |gM₁ p| ≤ max |gM₁ p₀| |gP₁ p₀| + τ₀ ∧
      |gP₁ p| ≤ max |gM₁ p₀| |gP₁ p₀| + τ₀ ∧ |gM₂ p| ≤ max |gM₂ p₀| |gP₂ p₀| + τ₀ ∧
      |gP₂ p| ≤ max |gM₂ p₀| |gP₂ p₀| + τ₀ := fun p hp ↦ by
    have hm := (hρ₀_mem hp).2; refine ⟨?_, ?_, ?_, ?_⟩ <;>
      linarith [abs_sub_abs_le_abs_sub (gM₁ p) (gM₁ p₀), abs_sub_abs_le_abs_sub (gP₁ p) (gP₁ p₀),
        abs_sub_abs_le_abs_sub (gM₂ p) (gM₂ p₀), abs_sub_abs_le_abs_sub (gP₂ p) (gP₂ p₀),
        le_max_left |gM₁ p₀| |gP₁ p₀|, le_max_right |gM₁ p₀| |gP₁ p₀|,
        le_max_left |gM₂ p₀| |gP₂ p₀|, le_max_right |gM₂ p₀| |gP₂ p₀|]
  set Mg := max |gM₁ p₀| |gP₁ p₀| + τ₀; set Mg₂ := max |gM₂ p₀| |gP₂ p₀| + τ₀
  have hMg : 0 ≤ Mg := by positivity
  set κ := min (1 / 2 : ℝ) (|diff| / (16 * (Mg + 1) * (Mα + 1)))
  have hκ : 0 < κ := lt_min (by norm_num) (by positivity)
  have hγ_t₀ : HasDerivAt γ σ t₀ :=
    ((hγ.differentiableOn one_ne_zero t₀ ⟨p₀, hp₀, rfl⟩).differentiableAt
      (hfst_open.mem_nhds ⟨p₀, hp₀, rfl⟩)).hasDerivAt
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ : ∃ δ₁ > 0, ∀ t, |t - t₀| < δ₁ →
      |γ t - γ t₀ - σ * (t - t₀)| ≤ (κ / 4) * |t - t₀| := by
    obtain ⟨δ₁, hδ₁, hb⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      (hasDerivAt_iff_tendsto_slope.mp hγ_t₀) (κ / 4) (by positivity)
    refine ⟨δ₁, hδ₁, fun t ht ↦ ?_⟩
    by_cases hteq : t = t₀; · simp [hteq]
    · have hs := hb hteq (by simpa [Real.dist_eq] using ht)
      rw [Real.dist_eq, slope_def_field, show (γ t - γ t₀) / (t - t₀) - σ =
        (γ t - γ t₀ - σ * (t - t₀)) / (t - t₀) by field_simp [sub_ne_zero.mpr hteq],
        abs_div, div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hteq))] at hs
      exact hs.le
  set ε := min (δ₁ / 2) (ρ₀ / (4 * (|σ| + 1)))
  have hε : 0 < ε := lt_min (half_pos hδ₁_pos) (by positivity)
  set η := κ * ε; have hη : 0 < η := mul_pos hκ hε
  have hsz_mem_B : ∀ p : ℝ × ℝ, |(p.1 - t₀) / ε| < 1 →
      |(p.2 - γ t₀ - σ * (p.1 - t₀)) / η| < 1 → p ∈ B := fun p hs hz ↦ by
    have hs1 : |p.1 - t₀| < ε := by rwa [abs_div, abs_of_pos hε, div_lt_one hε] at hs
    have hz1 : |p.2 - γ t₀ - σ * (p.1 - t₀)| < η := by
      rwa [abs_div, abs_of_pos hη, div_lt_one hη] at hz
    have hε2 : ε * (4 * (|σ| + 1)) ≤ ρ₀ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have hη_le : η ≤ ε := mul_le_of_le_one_left hε.le ((min_le_left _ _).trans (by norm_num))
    have htri := abs_add_le (p.2 - γ t₀ - σ * (p.1 - t₀)) (σ * (p.1 - t₀))
    rw [show p.2 - γ t₀ - σ * (p.1 - t₀) + σ * (p.1 - t₀) = p.2 - γ t₀ by ring, abs_mul] at htri
    have hσε : (1 + |σ|) * ε ≤ ρ₀ / 4 := by linarith [abs_nonneg σ]
    have hσhs : |σ| * |p.1 - t₀| ≤ |σ| * ε := mul_le_mul_of_nonneg_left hs1.le (abs_nonneg σ)
    have hε_le : ε ≤ ρ₀ / 4 :=
      (le_mul_of_one_le_left hε.le (by linarith [abs_nonneg σ])).trans hσε
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
    dsimp only [p₀]; exact ⟨by linarith, by linarith⟩
  obtain ⟨hT₁_int, hT₂_int, hT₁_le, hsum_S₁⟩ := rankineHugoniot_shear_zero hU_open
    hγ.continuousOn hgM_cont hgP_cont hgM_eq hgP_eq hweak hα_cd hMα hα_bd hα_zero
    (isCompact_closedBall p₀ ρ₀) (fun p hp ↦ (hρ₀_mem hp).1) hκ hε rfl hsz_mem_B hMg_bd
  let Φ : ℝ × ℝ → ℝ × ℝ := fun q ↦ (t₀ + ε * q.1, γ t₀ + σ * ε * q.1 + η * q.2)
  let gT₁ : ℝ × ℝ → ℝ := fun p ↦ if p.2 - γ p.1 < 0 then gM₁ p else gP₁ p
  let gT₂ : ℝ × ℝ → ℝ := fun p ↦ if p.2 - γ p.1 < 0 then gM₂ p else gP₂ p
  let T₁ : ℝ × ℝ → ℝ := fun q ↦ κ * gT₁ (Φ q) * deriv α q.1 * α q.2
  let T₂ : ℝ × ℝ → ℝ := fun q ↦ (gT₂ (Φ q) - σ * gT₁ (Φ q)) * α q.1 * deriv α q.2
  let cM := gM₂ p₀ - σ * gM₁ p₀; let cP := gP₂ p₀ - σ * gP₁ p₀
  let T₂f : ℝ × ℝ → ℝ := fun q ↦ (if q.2 < 0 then cM else cP) * α q.1 * deriv α q.2
  let S₁ : Set (ℝ × ℝ) := Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1
  have hΦ_mem_B : ∀ q ∈ S₁, Φ q ∈ B := fun q hq ↦ hsz_mem_B (Φ q)
    (by dsimp [Φ]; rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hε.ne', abs_lt]; exact hq.1)
    (by dsimp [Φ]; rw [show γ t₀ + σ * ε * q.1 + η * q.2 - γ t₀ - σ * (t₀ + ε * q.1 - t₀) =
          η * q.2 by ring, mul_div_cancel_left₀ _ hη.ne', abs_lt]; exact hq.2)
  have hT₁_bd : |∫ q in S₁, T₁ q| ≤ |diff| / 4 := by
    have hκ_le : κ * (16 * (Mg + 1) * (Mα + 1)) ≤ |diff| :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    exact hT₁_le.trans (calc κ * Mg * Mα * 4 = κ * (16 * Mg * Mα) / 4 := by ring
      _ ≤ κ * (16 * (Mg + 1) * (Mα + 1)) / 4 := by gcongr <;> linarith
      _ ≤ |diff| / 4 := by gcongr)
  have hT₂_err_bd : |∫ q in S₁, (T₂ q - T₂f q)| ≤ |diff| / 4 := by
    have hle := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := S₁)
      (f := fun q ↦ T₂ q - T₂f q) measure_unitSquare_lt_top (C := (1 + |σ|) * τ₀ * Mα)
      fun q hq ↦ by
        rw [Real.norm_eq_abs]
        by_cases hmid : q.2 ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2)
        · simp only [T₂, T₂f, hα_half q.2 hmid, mul_zero, sub_self, abs_zero]; positivity
        · have hcont := (hρ₀_mem (hΦ_mem_B q hq)).2
          have ht_diff : |t₀ + ε * q.1 - t₀| < δ₁ := by
            rw [add_sub_cancel_left, abs_mul, abs_of_pos hε]
            exact (mul_le_mul_of_nonneg_left (abs_lt.mpr hq.1).le hε.le).trans_lt
              (by rw [mul_one]; exact (min_le_left _ _).trans_lt (half_lt_self hδ₁_pos))
          have hγ_err : |γ (t₀ + ε * q.1) - γ t₀ - σ * (ε * q.1)| < η / 4 := by
            have h1 := hδ₁ (t₀ + ε * q.1) ht_diff
            rw [add_sub_cancel_left, abs_mul, abs_of_pos hε] at h1
            calc _ ≤ (κ / 4) * (ε * |q.1|) := h1
              _ < (κ / 4) * (ε * 1) := by gcongr; exact abs_lt.mpr hq.1
              _ = η / 4 := by dsimp [η]; ring
          have hsame : (Φ q).2 - γ (Φ q).1 < 0 ↔ q.2 < 0 := by
            rcases le_or_gt q.2 (-(1 / 2)) with hle | hgt
            · have hmul : η * q.2 ≤ -(η / 2) := by nlinarith
              exact iff_of_true (by dsimp [Φ]; linarith [(abs_lt.mp hγ_err).1]) (by linarith)
            · have hge : (1 / 2 : ℝ) ≤ q.2 := by by_contra hlt; exact hmid ⟨hgt, not_le.mp hlt⟩
              have hmul : η / 2 ≤ η * q.2 := by nlinarith
              exact iff_of_false
                (not_lt.mpr (by dsimp [Φ]; linarith [(abs_lt.mp hγ_err).2])) (by linarith)
          have hdiff_bd : ∀ a₁ a₂ b₁ b₂ : ℝ, |a₁ - b₁| ≤ τ₀ → |a₂ - b₂| ≤ τ₀ →
              |(a₂ - σ * a₁) * α q.1 * deriv α q.2 - (b₂ - σ * b₁) * α q.1 * deriv α q.2| ≤
                (1 + |σ|) * τ₀ * Mα := fun a₁ a₂ b₁ b₂ h1 h2 ↦ by
            rw [show (a₂ - σ * a₁) * α q.1 * deriv α q.2 -
              (b₂ - σ * b₁) * α q.1 * deriv α q.2 =
              ((a₂ - b₂) - σ * (a₁ - b₁)) * α q.1 * deriv α q.2 by ring, abs_mul, abs_mul]
            exact (by gcongr; exacts [(abs_sub _ _).trans (by rw [abs_mul]; gcongr),
              (hα_bd q.1).2.1, (hα_bd q.2).2.2] :
              _ ≤ (τ₀ + |σ| * τ₀) * 1 * Mα).trans_eq (by ring)
          dsimp [T₂, T₂f, gT₁, gT₂, cM, cP]; simp only [hsame]; split_ifs
          exacts [hdiff_bd _ _ _ _ hcont.1 hcont.2.1, hdiff_bd _ _ _ _ hcont.2.2.1 hcont.2.2.2]
    rw [Real.norm_eq_abs, volume_real_unitSquare] at hle
    exact hle.trans (calc (1 + |σ|) * τ₀ * Mα * 4 = 4 * (1 + |σ|) * Mα * τ₀ := by ring
      _ ≤ 4 * (1 + |σ|) * (Mα + 1) * τ₀ := by gcongr; linarith
      _ = |diff| / 4 := by dsimp [τ₀]; field_simp; ring)
  have hT₂f_int : IntegrableOn T₂f S₁ volume := by
    have hm : Measurable (fun q : ℝ × ℝ ↦ if q.2 < 0 then cM else cP) := Measurable.ite
      (measurableSet_lt measurable_snd measurable_const) measurable_const measurable_const
    refine IntegrableOn.of_bound measure_unitSquare_lt_top
      (((hm.aestronglyMeasurable.mul (hα_cd.continuous.measurable.comp
        measurable_fst).aestronglyMeasurable).mul (((hα_cd.of_le (by simp)).continuous_deriv
        le_rfl).measurable.comp measurable_snd).aestronglyMeasurable)) ((|cM| + |cP|) * Mα)
      (ae_restrict_of_forall_mem (isOpen_Ioo.prod isOpen_Ioo).measurableSet fun q _ ↦ by
        rw [Real.norm_eq_abs]; dsimp [T₂f]; rw [abs_mul, abs_mul]
        have hif : |if q.2 < 0 then cM else cP| ≤ |cM| + |cP| := by
          split_ifs <;> linarith [abs_nonneg cM, abs_nonneg cP]
        exact (by gcongr; exacts [(hα_bd q.1).2.1, (hα_bd q.2).2.2] :
          _ ≤ (|cM| + |cP|) * 1 * Mα).trans_eq (by ring))
  have hT₂f_val : ∫ q in S₁, T₂f q = -diff * ∫ s in Ioo (-1 : ℝ) 1, α s := by
    rw [Measure.volume_eq_prod, setIntegral_prod T₂f (Measure.volume_eq_prod ℝ ℝ ▸ hT₂f_int)]
    simp_rw [show ∀ s : ℝ, ∫ z in Ioo (-1 : ℝ) 1, T₂f (s, z) = -diff * α s from fun s ↦ by
      rw [show (fun z ↦ T₂f (s, z)) = fun z ↦ α s * ((if z < 0 then cM else cP) * deriv α z) from
        funext fun z ↦ by dsimp [T₂f]; ring, integral_const_mul, hα_jump cM cP]
      dsimp [diff, cM, cP]; ring, integral_const_mul]
  have hmain_ge : |diff| ≤ |∫ q in S₁, T₂f q| := by
    rw [hT₂f_val, abs_mul, abs_neg,
      abs_of_nonneg (setIntegral_nonneg measurableSet_Ioo fun s _ ↦ (hα_bd s).1)]
    exact le_mul_of_one_le_right (abs_nonneg diff) hα_int
  have hcomb : ∫ q in S₁, T₂f q = -((∫ q in S₁, T₁ q) + ∫ q in S₁, (T₂ q - T₂f q)) := by
    have hT2_sub : IntegrableOn (fun q ↦ T₂ q - T₂f q) S₁ volume := hT₂_int.sub hT₂f_int
    have hT2_sum : IntegrableOn (fun q ↦ (T₂ q - T₂f q) + T₂f q) S₁ volume := hT2_sub.add hT₂f_int
    have hsum' : ∫ q in S₁, (T₁ q + ((T₂ q - T₂f q) + T₂f q)) = 0 :=
      (setIntegral_congr_fun (isOpen_Ioo.prod isOpen_Ioo).measurableSet fun q _ ↦ by ring).trans
        hsum_S₁
    rw [integral_add hT₁_int hT2_sum, integral_add hT2_sub hT₂f_int] at hsum'; linarith
  have hbad : |diff| ≤ |diff| / 2 := calc
    |diff| ≤ |∫ q in S₁, T₂f q| := hmain_ge
    _ = |(∫ q in S₁, T₁ q) + ∫ q in S₁, (T₂ q - T₂f q)| := by rw [hcomb, abs_neg]
    _ ≤ |∫ q in S₁, T₁ q| + |∫ q in S₁, (T₂ q - T₂f q)| := abs_add_le _ _
    _ ≤ |diff| / 4 + |diff| / 4 := add_le_add hT₁_bd hT₂_err_bd
    _ = |diff| / 2 := by ring
  linarith

/-- Any piecewise $C^1$ weak solution of the isothermal Euler system across a $C^1$ curve $x =
\gamma(t)$ satisfies the Rankine-Hugoniot jump conditions at $(t_0, \gamma(t_0))$ with shock
speed $\dot{\gamma}(t_0)$. -/
theorem rankineHugoniot_of_piecewise_weak_solution {a : ℝ}
    {u₀ : ℝ → ℝ × ℝ} {u : ℝ → ℝ → ℝ × ℝ} (hw : IsWeakSolution a u₀ u)
    {t₁ t₂ r t₀ : ℝ} (ht : Ioo t₁ t₂ ⊆ Ioi 0) (hr : 0 < r) (ht₀ : t₀ ∈ Ioo t₁ t₂)
    {γ : ℝ → ℝ} (hγ : ContDiffOn ℝ 1 γ (Ioo t₁ t₂))
    {uMinus uPlus : ℝ × ℝ → ℝ × ℝ}
    (huMinus_c1 : ContDiffOn ℝ 1 uMinus (Ioo t₁ t₂ ×ˢ Ioo (γ t₀ - r) (γ t₀ + r)))
    (huPlus_c1 : ContDiffOn ℝ 1 uPlus (Ioo t₁ t₂ ×ˢ Ioo (γ t₀ - r) (γ t₀ + r)))
    (huMinus_dom : ∀ p ∈ Ioo t₁ t₂ ×ˢ Ioo (γ t₀ - r) (γ t₀ + r), uMinus p ∈ stateDomain)
    (huPlus_dom : ∀ p ∈ Ioo t₁ t₂ ×ˢ Ioo (γ t₀ - r) (γ t₀ + r), uPlus p ∈ stateDomain)
    (huMinus_eq : ∀ p ∈ Ioo t₁ t₂ ×ˢ Ioo (γ t₀ - r) (γ t₀ + r),
      p.2 < γ p.1 → u p.1 p.2 = uMinus p)
    (huPlus_eq : ∀ p ∈ Ioo t₁ t₂ ×ˢ Ioo (γ t₀ - r) (γ t₀ + r),
      γ p.1 < p.2 → u p.1 p.2 = uPlus p) :
    RankineHugoniot a (uMinus (t₀, γ t₀)) (uPlus (t₀, γ t₀)) (deriv γ t₀) := by
  have hw' := (isWeakSolution_def a u₀ u).mp hw
  let U : Set (ℝ × ℝ) := Ioo t₁ t₂ ×ˢ Ioo (γ t₀ - r) (γ t₀ + r)
  have hfst_eq : Prod.fst '' U = Ioo t₁ t₂ := fst_image_prod _ ⟨γ t₀, by linarith, by linarith⟩
  have hp₀ : (t₀, γ t₀) ∈ U := ⟨ht₀, by linarith, by linarith⟩
  have hweak_U : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ p in U, ((u p.1 p.2).1 * deriv (fun t ↦ φ (t, p.2)) p.1 +
          (u p.1 p.2).2 * deriv (fun x ↦ φ (p.1, x)) p.2) = 0) ∧
        (∫ p in U, ((u p.1 p.2).2 * deriv (fun t ↦ φ (t, p.2)) p.1 +
          dynamicPressure a (u p.1 p.2) * deriv (fun x ↦ φ (p.1, x)) p.2) = 0) := by
    intro φ hφ hcφ hsupp
    have h0 : ∀ x, φ (0, x) = 0 := fun x ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl 0 (ht (hsupp hm).1)
    have hw_φ := hw'.2.2 φ hφ hcφ; simp only [h0, mul_zero, integral_zero, add_zero] at hw_φ
    have hc : ∀ (T : Set (ℝ × ℝ)), U ⊆ T → ∀ (f₁ f₂ : ℝ × ℝ → ℝ),
        ∫ p in T, (f₁ p * deriv (fun t ↦ φ (t, p.2)) p.1 +
            f₂ p * deriv (fun x ↦ φ (p.1, x)) p.2) =
          ∫ p : ℝ × ℝ, (f₁ p * deriv (fun t ↦ φ (t, p.2)) p.1 +
            f₂ p * deriv (fun x ↦ φ (p.1, x)) p.2) :=
      fun T hT f₁ f₂ ↦ setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ by
        obtain ⟨hd1, hd2⟩ := deriv_eq_zero_of_notMem_tsupport (fun hm ↦ hp (hT (hsupp hm)))
        simp [hd1, hd2]
    have hU_sub : U ⊆ Ici 0 ×ˢ (univ : Set ℝ) := fun p hp ↦ ⟨(ht hp.1).le, mem_univ _⟩
    exact ⟨((hc _ hU_sub _ _).trans (hc U subset_rfl _ _).symm).symm.trans hw_φ.1,
      ((hc _ hU_sub _ _).trans (hc U subset_rfl _ _).symm).symm.trans hw_φ.2⟩
  have huM_c := huMinus_c1.continuousOn; have huP_c := huPlus_c1.continuousOn
  have hP_c : ∀ v : ℝ × ℝ → ℝ × ℝ, ContinuousOn v U → (∀ p ∈ U, v p ∈ stateDomain) →
      ContinuousOn (fun p ↦ dynamicPressure a (v p)) U := fun v hv hvdom ↦
    ContinuousOn.congr ((((continuousOn_snd.comp hv (fun _ _ ↦ mem_univ _)).pow 2).div
      (continuousOn_fst.comp hv (fun _ _ ↦ mem_univ _)) fun p hp ↦
      (mem_stateDomain_iff.mp (hvdom p hp)).ne').add
      (continuousOn_const.mul (continuousOn_fst.comp hv (fun _ _ ↦ mem_univ _))))
      fun p _ ↦ dynamicPressure_apply a (v p)
  have hγ_U : ContDiffOn ℝ 1 γ (Prod.fst '' U) := by rw [hfst_eq]; exact hγ
  have hopen_U : IsOpen (Prod.fst '' U) := by rw [hfst_eq]; exact isOpen_Ioo
  rw [rankineHugoniot_iff]
  exact ⟨rankineHugoniot_comp_of_weak (isOpen_Ioo.prod isOpen_Ioo) hγ_U hp₀
      hopen_U ⟨continuousOn_fst.comp huM_c (fun _ _ ↦ mem_univ _),
        continuousOn_snd.comp huM_c (fun _ _ ↦ mem_univ _)⟩
      ⟨continuousOn_fst.comp huP_c (fun _ _ ↦ mem_univ _),
        continuousOn_snd.comp huP_c (fun _ _ ↦ mem_univ _)⟩
      (fun p hp h ↦ ⟨congrArg Prod.fst (huMinus_eq p hp h), congrArg Prod.snd (huMinus_eq p hp h)⟩)
      (fun p hp h ↦ ⟨congrArg Prod.fst (huPlus_eq p hp h), congrArg Prod.snd (huPlus_eq p hp h)⟩)
      (fun φ hφ hcφ hs ↦ (hweak_U φ hφ hcφ hs).1),
    rankineHugoniot_comp_of_weak (isOpen_Ioo.prod isOpen_Ioo) hγ_U hp₀
      hopen_U ⟨continuousOn_snd.comp huM_c (fun _ _ ↦ mem_univ _),
        hP_c uMinus huM_c huMinus_dom⟩ ⟨continuousOn_snd.comp huP_c (fun _ _ ↦ mem_univ _),
        hP_c uPlus huP_c huPlus_dom⟩
      (fun p hp h ↦ ⟨congrArg Prod.snd (huMinus_eq p hp h),
        congrArg (dynamicPressure a) (huMinus_eq p hp h)⟩)
      (fun p hp h ↦ ⟨congrArg Prod.snd (huPlus_eq p hp h),
        congrArg (dynamicPressure a) (huPlus_eq p hp h)⟩)
      (fun φ hφ hcφ hs ↦ (hweak_U φ hφ hcφ hs).2)⟩

/-! ### Section 3: General Convex Entropy Shock Dissipation -/

/-- First-order convexity tangent bound $\mathcal{E}(u) - \mathcal{E}(u_o) \le D\mathcal{E}(u)
(u - u_o)$ for any $C^1$ convex function on $\Omega$. -/
theorem convexOn_sub_le_fderiv {E : ℝ × ℝ → ℝ} (hEc : ContDiffOn ℝ 1 E stateDomain)
    (hEconv : ConvexOn ℝ stateDomain E) {u₀ u : ℝ × ℝ}
    (hu₀ : u₀ ∈ stateDomain) (hu : u ∈ stateDomain) :
    E u - E u₀ ≤ fderiv ℝ E u (u - u₀) := by
  let φ : ℝ → ℝ := fun t ↦ E (u + t • (u₀ - u))
  have hEd : DifferentiableAt ℝ E u :=
    (hEc.differentiableOn one_ne_zero u hu).differentiableAt (isOpen_stateDomain'.mem_nhds hu)
  have hline : HasDerivAt (fun t : ℝ ↦ u + t • (u₀ - u)) (u₀ - u) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (u₀ - u)).const_add u
  have hEd0 : HasFDerivAt E (fderiv ℝ E u) (u + (0 : ℝ) • (u₀ - u)) := by
    simpa only [zero_smul, add_zero] using hEd.hasFDerivAt
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • (φ (0 + t) - φ 0)) (𝓝[>] 0)
      (𝓝 (fderiv ℝ E u (u₀ - u))) := (hEd0.comp_hasDerivAt 0 hline).tendsto_slope_zero_right
  have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ • (φ (0 + t) - φ 0) ≤ E u₀ - E u := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds one_pos), self_mem_nhdsWithin] with t ht1 ht0
    have hconv := hEconv.2 hu hu₀ (sub_nonneg.mpr (Set.mem_Iio.mp ht1).le)
      (Set.mem_Ioi.mp ht0).le (by ring)
    rw [show (1 - t) • u + t • u₀ = u + t • (u₀ - u) by rw [sub_smul, one_smul, smul_sub]; abel]
      at hconv
    rw [smul_eq_mul, ← div_eq_inv_mul, zero_add, div_le_iff₀ (Set.mem_Ioi.mp ht0)]
    dsimp only [φ]; rw [zero_smul, add_zero]
    linarith [smul_eq_mul (1 - t) (E u), smul_eq_mul t (E u₀)]
  have hlim := le_of_tendsto hslope hle
  rw [show u₀ - u = -(u - u₀) by abel, map_neg] at hlim; linarith

private lemma hasDerivAt_shockEntropyDiss {a : ℝ} {E Q : ℝ × ℝ → ℝ}
    (hEQ : IsConvexEntropyPair a E Q) {i : ℕ} {u₀ : ℝ × ℝ} (hu₀ : u₀ ∈ stateDomain)
    {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (fun r ↦ (Q u₀ - shockSpeed a i u₀ r * E u₀) -
        (Q (r, shockCurve a i u₀ r) - shockSpeed a i u₀ r * E (r, shockCurve a i u₀ r)))
      (((-1 : ℝ) ^ i * a / (2 * Real.sqrt u₀.1 * Real.sqrt ρ)) *
        ((E (ρ, shockCurve a i u₀ ρ) - E u₀) -
          fderiv ℝ E (ρ, shockCurve a i u₀ ρ) ((ρ, shockCurve a i u₀ ρ) - u₀))) ρ := by
  have hEp := (isEntropyPair_def a E Q).mp ((isConvexEntropyPair_iff a E Q).mp hEQ).1
  let γ : ℝ → ℝ × ℝ := fun r ↦ (r, shockCurve a i u₀ r)
  let σ := shockSpeed a i u₀; let σ' := (-1 : ℝ) ^ i * a / (2 * Real.sqrt u₀.1 * Real.sqrt ρ)
  have hγ_diff : HasDerivAt γ (1, deriv (shockCurve a i u₀) ρ) ρ := (hasDerivAt_id ρ).prodMk
    (((contDiffOn_two_shockCurve a i hu₀).differentiableOn (by norm_num) ρ hρ).differentiableAt
      (isOpen_Ioi.mem_nhds hρ)).hasDerivAt
  have hσ_diff : HasDerivAt σ σ' ρ := by
    have hev : σ =ᶠ[𝓝 ρ] fun r ↦
        velocity u₀ + ((-1 : ℝ) ^ i * a / Real.sqrt u₀.1) * Real.sqrt r := by
      filter_upwards [Ioi_mem_nhds hρ] with r hr
      dsimp only [σ]; rw [shockSpeed_def, Real.sqrt_div (Set.mem_Ioi.mp hr).le]; ring
    exact (((Real.hasDerivAt_sqrt hρ.ne').const_mul _).const_add _).congr_of_eventuallyEq hev
      |>.congr_deriv (by ring)
  have hmem : γ ρ ∈ stateDomain := mem_stateDomain_iff.mpr hρ
  have hEd := (hEp.1.differentiableOn one_ne_zero (γ ρ) hmem).differentiableAt
    (isOpen_stateDomain'.mem_nhds hmem)
  have hQd := (hEp.2.1.differentiableOn one_ne_zero (γ ρ) hmem).differentiableAt
    (isOpen_stateDomain'.mem_nhds hmem)
  have hflux_eq : (fun r ↦ eulerFlux a (γ r)) =ᶠ[𝓝 ρ]
      fun r ↦ eulerFlux a u₀ + (σ • fun x ↦ γ x - u₀) r := by
    filter_upwards [Ioi_mem_nhds hρ] with r hr
    have hRH := (rankineHugoniot_iff a u₀ (γ r) (σ r)).mp
      (rankineHugoniot_shockCurve hu₀ (Set.mem_Ioi.mp hr))
    rw [dynamicPressure_apply, dynamicPressure_apply] at hRH
    ext <;> simp [smul_eq_mul] <;> linarith [hRH.1, hRH.2]
  have hflux_rel : fderiv ℝ (eulerFlux a) (γ ρ) (1, deriv (shockCurve a i u₀) ρ) =
      σ' • (γ ρ - u₀) + σ ρ • (1, deriv (shockCurve a i u₀) ρ) :=
    ((hasFDerivAt_eulerFlux a hmem).differentiableAt.hasFDerivAt.comp_hasDerivAt ρ
      hγ_diff).unique ((((hσ_diff.smul (hγ_diff.sub_const u₀)).const_add
        (eulerFlux a u₀)).congr_of_eventuallyEq hflux_eq).congr_deriv (by rw [add_comm]))
  refine (((hasDerivAt_const ρ (Q u₀)).sub (hσ_diff.mul_const (E u₀))).sub
    ((hQd.hasFDerivAt.comp_hasDerivAt ρ hγ_diff).sub
      (hσ_diff.mul (hEd.hasFDerivAt.comp_hasDerivAt ρ hγ_diff)))).congr_deriv ?_
  have hQ_eq : fderiv ℝ Q (γ ρ) (1, deriv (shockCurve a i u₀) ρ) =
      σ' * fderiv ℝ E (γ ρ) (γ ρ - u₀) +
        σ ρ * fderiv ℝ E (γ ρ) (1, deriv (shockCurve a i u₀) ρ) := by
    rw [hEp.2.2 (γ ρ) hmem, ContinuousLinearMap.comp_apply, hflux_rel, map_add, map_smul,
      map_smul, smul_eq_mul, smul_eq_mul]
  dsimp only [Function.comp_apply, γ, σ, σ'] at hQ_eq ⊢; rw [hQ_eq]; ring

/-- Lax entropy dissipation along a $1$-shock curve: for any convex entropy pair $(\mathcal{E},
\mathcal{Q})$, $(\mathcal{Q}(u_o) - s_1^{u_o}(\rho)\mathcal{E}(u_o)) - (\mathcal{Q}(u) -
s_1^{u_o}(\rho)\mathcal{E}(u)) \ge 0$ for $\rho \ge \rho_o$. -/
theorem shock1_entropy_dissipation {a : ℝ} (ha : 0 < a) {E Q : ℝ × ℝ → ℝ}
    (hEQ : IsConvexEntropyPair a E Q) {u₀ : ℝ × ℝ} (hu₀ : u₀ ∈ stateDomain)
    {ρ : ℝ} (hρ : u₀.1 ≤ ρ) :
    0 ≤ (Q u₀ - shockSpeed a 1 u₀ ρ * E u₀) -
      (Q (ρ, shockCurve a 1 u₀ ρ) - shockSpeed a 1 u₀ ρ * E (ρ, shockCurve a 1 u₀ ρ)) := by
  have hEQ' := (isConvexEntropyPair_iff a E Q).mp hEQ
  have hEp := (isEntropyPair_def a E Q).mp hEQ'.1
  let D : ℝ → ℝ := fun r ↦ (Q u₀ - shockSpeed a 1 u₀ r * E u₀) -
    (Q (r, shockCurve a 1 u₀ r) - shockSpeed a 1 u₀ r * E (r, shockCurve a 1 u₀ r))
  have hu₀' := mem_stateDomain_iff.mp hu₀
  have hD : ∀ r ∈ Ici u₀.1, HasDerivAt D _ r :=
    fun r hr ↦ hasDerivAt_shockEntropyDiss hEQ hu₀ (hu₀'.trans_le hr)
  have hmono : MonotoneOn D (Ici u₀.1) := monotoneOn_of_deriv_nonneg (convex_Ici u₀.1)
    (fun r hr ↦ (hD r hr).continuousAt.continuousWithinAt)
    (fun r hr ↦ (hD r (interior_subset hr)).differentiableAt.differentiableWithinAt) fun r hr ↦ by
      rw [interior_Ici] at hr; rw [(hD r hr.le).deriv]
      refine mul_nonneg_of_nonpos_of_nonpos ?_ (sub_nonpos.mpr (convexOn_sub_le_fderiv hEp.1 hEQ'.2
        hu₀ (mem_stateDomain_iff.mpr (hu₀'.trans hr))))
      rw [pow_one, neg_one_mul]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  rw [← show D u₀.1 = 0 by dsimp [D]; rw [shockCurve_eq_self hu₀]; ring]
  exact hmono (le_refl _) hρ hρ

/-- Lax entropy dissipation along a $2$-shock curve: for any convex entropy pair $(\mathcal{E},
\mathcal{Q})$, $(\mathcal{Q}(u_o) - s_2^{u_o}(\rho)\mathcal{E}(u_o)) - (\mathcal{Q}(u) -
s_2^{u_o}(\rho)\mathcal{E}(u)) \ge 0$ for $0 < \rho \le \rho_o$. -/
theorem shock2_entropy_dissipation {a : ℝ} (ha : 0 < a) {E Q : ℝ × ℝ → ℝ}
    (hEQ : IsConvexEntropyPair a E Q) {u₀ : ℝ × ℝ} (hu₀ : u₀ ∈ stateDomain)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ ≤ u₀.1) :
    0 ≤ (Q u₀ - shockSpeed a 2 u₀ ρ * E u₀) -
      (Q (ρ, shockCurve a 2 u₀ ρ) - shockSpeed a 2 u₀ ρ * E (ρ, shockCurve a 2 u₀ ρ)) := by
  have hEQ' := (isConvexEntropyPair_iff a E Q).mp hEQ
  have hEp := (isEntropyPair_def a E Q).mp hEQ'.1
  let D : ℝ → ℝ := fun r ↦ (Q u₀ - shockSpeed a 2 u₀ r * E u₀) -
    (Q (r, shockCurve a 2 u₀ r) - shockSpeed a 2 u₀ r * E (r, shockCurve a 2 u₀ r))
  have hu₀' := mem_stateDomain_iff.mp hu₀
  have hD : ∀ r ∈ Ioc 0 u₀.1, HasDerivAt D _ r :=
    fun r hr ↦ hasDerivAt_shockEntropyDiss hEQ hu₀ hr.1
  have hanti : AntitoneOn D (Ioc 0 u₀.1) := antitoneOn_of_deriv_nonpos (convex_Ioc 0 u₀.1)
    (fun r hr ↦ (hD r hr).continuousAt.continuousWithinAt)
    (fun r hr ↦ (hD r (interior_subset hr)).differentiableAt.differentiableWithinAt) fun r hr ↦ by
      rw [interior_Ioc] at hr; rw [(hD r (Ioo_subset_Ioc_self hr)).deriv]
      refine mul_nonpos_of_nonneg_of_nonpos ?_ (sub_nonpos.mpr (convexOn_sub_le_fderiv hEp.1 hEQ'.2
        hu₀ (mem_stateDomain_iff.mpr hr.1)))
      rw [show (-1 : ℝ) ^ 2 = (1 : ℝ) by norm_num, one_mul]; positivity
  rw [← show D u₀.1 = 0 by dsimp [D]; rw [shockCurve_eq_self hu₀]; ring]
  exact hanti ⟨hρ0, hρ⟩ ⟨hu₀', le_rfl⟩ hρ

/-! ### Section 4: Rarefaction Fan Flux and Entropy Derivatives -/

private lemma rarefactionFan1Rho_pos {uL : ℝ × ℝ} (huL : uL ∈ stateDomain) (a ξ : ℝ) :
    0 < rarefactionFan1Rho a uL ξ :=
  (rarefactionFan1Rho_def a uL ξ).symm ▸ mul_pos (mem_stateDomain_iff.mp huL) (Real.exp_pos _)

private lemma rarefactionFan2Rho_pos {uR : ℝ × ℝ} (huR : uR ∈ stateDomain) (a ξ : ℝ) :
    0 < rarefactionFan2Rho a uR ξ :=
  (rarefactionFan2Rho_def a uR ξ).symm ▸ mul_pos (mem_stateDomain_iff.mp huR) (Real.exp_pos _)

private lemma hasDerivAt_rarefaction_eulerFlux_sub_aux {a : ℝ} {rf : ℝ → ℝ × ℝ} {c : ℝ}
    (ξ : ℝ) (hu : HasDerivAt rf (c • ((1 : ℝ), ξ)) ξ) (hmem : rf ξ ∈ stateDomain)
    {i : ℕ} (hi : i = 1 ∨ i = 2) (hcs : charSpeed a i (rf ξ) = ξ) :
    HasDerivAt (fun r ↦ eulerFlux a (rf r) - r • rf r) (-(rf ξ)) ξ := by
  have hf := (hasFDerivAt_eulerFlux a hmem).comp_hasDerivAt ξ hu
  rw [← (hasFDerivAt_eulerFlux a hmem).fderiv] at hf
  have heig : fderiv ℝ (eulerFlux a) (rf ξ) (c • ((1 : ℝ), ξ)) = ξ • (c • ((1 : ℝ), ξ)) := by
    have hev := eulerFlux_eigenvector a hi hmem; rw [hcs] at hev; rw [map_smul, hev, smul_comm]
  refine (hf.sub ((hasDerivAt_id ξ).smul hu)).congr_deriv ?_
  rw [heig]; ext <;> simp [smul_eq_mul]

private lemma hasDerivAt_rarefaction_entropy_sub_aux {a : ℝ} {rf : ℝ → ℝ × ℝ} {c : ℝ}
    {E Q : ℝ × ℝ → ℝ} (hEQ : IsEntropyPair a E Q) (ξ : ℝ)
    (hu : HasDerivAt rf (c • ((1 : ℝ), ξ)) ξ) (hmem : rf ξ ∈ stateDomain)
    {i : ℕ} (hi : i = 1 ∨ i = 2) (hcs : charSpeed a i (rf ξ) = ξ) :
    HasDerivAt (fun r ↦ Q (rf r) - r * E (rf r)) (-E (rf ξ)) ξ := by
  have hEp := (isEntropyPair_def a E Q).mp hEQ
  have hEd := (hEp.1.differentiableOn one_ne_zero _ hmem).differentiableAt
    (isOpen_stateDomain'.mem_nhds hmem)
  have hQd := (hEp.2.1.differentiableOn one_ne_zero _ hmem).differentiableAt
    (isOpen_stateDomain'.mem_nhds hmem)
  refine ((hQd.hasFDerivAt.comp_hasDerivAt ξ hu).sub
    ((hasDerivAt_id ξ).mul (hEd.hasFDerivAt.comp_hasDerivAt ξ hu))).congr_deriv ?_
  have heig : fderiv ℝ Q (rf ξ) (c • ((1 : ℝ), ξ)) =
      ξ * fderiv ℝ E (rf ξ) (c • ((1 : ℝ), ξ)) := by
    rw [hEp.2.2 _ hmem, ContinuousLinearMap.comp_apply, map_smul, map_smul]
    have hev := eulerFlux_eigenvector a hi hmem
    rw [hcs] at hev; rw [hev, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  rw [heig]; simp only [id_eq, one_mul, Function.comp_apply]; ring

/-- Derivative of the $1$-rarefaction fan self-similar state
$\xi \mapsto u_1^{\mathrm{rf}}(\xi)$. -/
theorem hasDerivAt_rarefactionFan1State {a : ℝ} (ha : 0 < a) (uL : ℝ × ℝ) (ξ : ℝ) :
    HasDerivAt (rarefactionFan1State a uL)
      ((-(rarefactionFan1Rho a uL ξ / a)) • ((1 : ℝ), ξ)) ξ := by
  have hlin : HasDerivAt (fun r : ℝ ↦ (velocity uL - a - r) / a) (-(1 / a)) ξ :=
    (((hasDerivAt_const ξ (velocity uL - a)).sub (hasDerivAt_id ξ)).div_const a).congr_deriv
      (by ring)
  have hr : HasDerivAt (rarefactionFan1Rho a uL) (-(rarefactionFan1Rho a uL ξ / a)) ξ :=
    ((hlin.exp.const_mul uL.1).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ rarefactionFan1Rho_def a uL r)).congr_deriv
      (by rw [rarefactionFan1Rho_def]; ring)
  have hq : HasDerivAt (fun r ↦ (r + a) * rarefactionFan1Rho a uL r)
      (-(rarefactionFan1Rho a uL ξ / a) * ξ) ξ :=
    (((hasDerivAt_id ξ).add_const a).mul hr).congr_deriv
      (by simp only [id_eq]; field_simp [ha.ne']; ring)
  exact ((hr.prodMk hq).congr_of_eventuallyEq
    (Eventually.of_forall fun r ↦ rarefactionFan1State_def a uL r)).congr_deriv
    (by ext <;> simp [smul_eq_mul])

/-- Derivative of the $2$-rarefaction fan self-similar state
$\xi \mapsto u_2^{\mathrm{rf}}(\xi)$. -/
theorem hasDerivAt_rarefactionFan2State {a : ℝ} (ha : 0 < a) (uR : ℝ × ℝ) (ξ : ℝ) :
    HasDerivAt (rarefactionFan2State a uR)
      ((rarefactionFan2Rho a uR ξ / a) • ((1 : ℝ), ξ)) ξ := by
  have hlin : HasDerivAt (fun r : ℝ ↦ (r - velocity uR - a) / a) (1 / a) ξ :=
    ((((hasDerivAt_id ξ).sub_const (velocity uR)).sub_const a).div_const a).congr_deriv (by ring)
  have hr : HasDerivAt (rarefactionFan2Rho a uR) (rarefactionFan2Rho a uR ξ / a) ξ :=
    ((hlin.exp.const_mul uR.1).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ rarefactionFan2Rho_def a uR r)).congr_deriv
      (by rw [rarefactionFan2Rho_def]; ring)
  have hq : HasDerivAt (fun r ↦ (r - a) * rarefactionFan2Rho a uR r)
      ((rarefactionFan2Rho a uR ξ / a) * ξ) ξ :=
    (((hasDerivAt_id ξ).sub_const a).mul hr).congr_deriv
      (by simp only [id_eq]; field_simp [ha.ne']; ring)
  exact ((hr.prodMk hq).congr_of_eventuallyEq
    (Eventually.of_forall fun r ↦ rarefactionFan2State_def a uR r)).congr_deriv
    (by ext <;> simp [smul_eq_mul])

/-- Self-similar flux identity $\frac{d}{d\xi}(f(u_1^{\mathrm{rf}}(\xi)) - \xi u_1^{\mathrm{rf}}
(\xi)) = -u_1^{\mathrm{rf}}(\xi)$ along a $1$-rarefaction fan. -/
theorem hasDerivAt_rarefactionFan1_eulerFlux_sub {a : ℝ} (ha : 0 < a) {uL : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (ξ : ℝ) :
    HasDerivAt
      (fun r ↦ eulerFlux a (rarefactionFan1State a uL r) - r • rarefactionFan1State a uL r)
      (-(rarefactionFan1State a uL ξ)) ξ :=
  hasDerivAt_rarefaction_eulerFlux_sub_aux ξ (hasDerivAt_rarefactionFan1State ha uL ξ)
    (mem_stateDomain_iff.mpr
      (by rw [rarefactionFan1State_def]; exact rarefactionFan1Rho_pos huL a ξ))
    (Or.inl rfl) (by rw [charSpeed_one, velocity_def, rarefactionFan1State_def,
      mul_div_cancel_right₀ _ (rarefactionFan1Rho_pos huL a ξ).ne']; ring)

/-- First-component flux identity along a $1$-rarefaction fan. -/
theorem hasDerivAt_rarefactionFan1_eulerFlux_sub_fst {a : ℝ} (ha : 0 < a) {uL : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (ξ : ℝ) :
    HasDerivAt (fun r ↦ (eulerFlux a (rarefactionFan1State a uL r)).1 -
        r * (rarefactionFan1State a uL r).1) (-(rarefactionFan1State a uL ξ).1) ξ :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt ξ
    (hasDerivAt_rarefactionFan1_eulerFlux_sub ha huL ξ)).congr_deriv (by simp)

/-- Second-component flux identity along a $1$-rarefaction fan. -/
theorem hasDerivAt_rarefactionFan1_eulerFlux_sub_snd {a : ℝ} (ha : 0 < a) {uL : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (ξ : ℝ) :
    HasDerivAt (fun r ↦ (eulerFlux a (rarefactionFan1State a uL r)).2 -
        r * (rarefactionFan1State a uL r).2) (-(rarefactionFan1State a uL ξ).2) ξ :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt ξ
    (hasDerivAt_rarefactionFan1_eulerFlux_sub ha huL ξ)).congr_deriv (by simp)

/-- Self-similar flux identity $\frac{d}{d\xi}(f(u_2^{\mathrm{rf}}(\xi)) - \xi u_2^{\mathrm{rf}}
(\xi)) = -u_2^{\mathrm{rf}}(\xi)$ along a $2$-rarefaction fan. -/
theorem hasDerivAt_rarefactionFan2_eulerFlux_sub {a : ℝ} (ha : 0 < a) {uR : ℝ × ℝ}
    (huR : uR ∈ stateDomain) (ξ : ℝ) :
    HasDerivAt
      (fun r ↦ eulerFlux a (rarefactionFan2State a uR r) - r • rarefactionFan2State a uR r)
      (-(rarefactionFan2State a uR ξ)) ξ :=
  hasDerivAt_rarefaction_eulerFlux_sub_aux ξ (hasDerivAt_rarefactionFan2State ha uR ξ)
    (mem_stateDomain_iff.mpr
      (by rw [rarefactionFan2State_def]; exact rarefactionFan2Rho_pos huR a ξ))
    (Or.inr rfl) (by rw [charSpeed_two, velocity_def, rarefactionFan2State_def,
      mul_div_cancel_right₀ _ (rarefactionFan2Rho_pos huR a ξ).ne']; ring)

/-- First-component flux identity along a $2$-rarefaction fan. -/
theorem hasDerivAt_rarefactionFan2_eulerFlux_sub_fst {a : ℝ} (ha : 0 < a) {uR : ℝ × ℝ}
    (huR : uR ∈ stateDomain) (ξ : ℝ) :
    HasDerivAt (fun r ↦ (eulerFlux a (rarefactionFan2State a uR r)).1 -
        r * (rarefactionFan2State a uR r).1) (-(rarefactionFan2State a uR ξ).1) ξ :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt ξ
    (hasDerivAt_rarefactionFan2_eulerFlux_sub ha huR ξ)).congr_deriv (by simp)

/-- Second-component flux identity along a $2$-rarefaction fan. -/
theorem hasDerivAt_rarefactionFan2_eulerFlux_sub_snd {a : ℝ} (ha : 0 < a) {uR : ℝ × ℝ}
    (huR : uR ∈ stateDomain) (ξ : ℝ) :
    HasDerivAt (fun r ↦ (eulerFlux a (rarefactionFan2State a uR r)).2 -
        r * (rarefactionFan2State a uR r).2) (-(rarefactionFan2State a uR ξ).2) ξ :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt ξ
    (hasDerivAt_rarefactionFan2_eulerFlux_sub ha huR ξ)).congr_deriv (by simp)

/-- Self-similar entropy identity $\frac{d}{d\xi}(\mathcal{Q}(u_1^{\mathrm{rf}}(\xi)) - \xi
\mathcal{E}(u_1^{\mathrm{rf}}(\xi))) = -\mathcal{E}(u_1^{\mathrm{rf}}(\xi))$ for any entropy pair
$(\mathcal{E}, \mathcal{Q})$. -/
theorem hasDerivAt_rarefactionFan1_entropy_sub {a : ℝ} (ha : 0 < a) {uL : ℝ × ℝ}
    (huL : uL ∈ stateDomain) {E Q : ℝ × ℝ → ℝ} (hEQ : IsEntropyPair a E Q) (ξ : ℝ) :
    HasDerivAt (fun r ↦ Q (rarefactionFan1State a uL r) - r * E (rarefactionFan1State a uL r))
      (-E (rarefactionFan1State a uL ξ)) ξ :=
  hasDerivAt_rarefaction_entropy_sub_aux hEQ ξ (hasDerivAt_rarefactionFan1State ha uL ξ)
    (mem_stateDomain_iff.mpr
      (by rw [rarefactionFan1State_def]; exact rarefactionFan1Rho_pos huL a ξ))
    (Or.inl rfl) (by rw [charSpeed_one, velocity_def, rarefactionFan1State_def,
      mul_div_cancel_right₀ _ (rarefactionFan1Rho_pos huL a ξ).ne']; ring)

/-- Self-similar entropy identity $\frac{d}{d\xi}(\mathcal{Q}(u_2^{\mathrm{rf}}(\xi)) - \xi
\mathcal{E}(u_2^{\mathrm{rf}}(\xi))) = -\mathcal{E}(u_2^{\mathrm{rf}}(\xi))$ for any entropy pair
$(\mathcal{E}, \mathcal{Q})$. -/
theorem hasDerivAt_rarefactionFan2_entropy_sub {a : ℝ} (ha : 0 < a) {uR : ℝ × ℝ}
    (huR : uR ∈ stateDomain) {E Q : ℝ × ℝ → ℝ} (hEQ : IsEntropyPair a E Q) (ξ : ℝ) :
    HasDerivAt (fun r ↦ Q (rarefactionFan2State a uR r) - r * E (rarefactionFan2State a uR r))
      (-E (rarefactionFan2State a uR ξ)) ξ :=
  hasDerivAt_rarefaction_entropy_sub_aux hEQ ξ (hasDerivAt_rarefactionFan2State ha uR ξ)
    (mem_stateDomain_iff.mpr
      (by rw [rarefactionFan2State_def]; exact rarefactionFan2Rho_pos huR a ξ))
    (Or.inr rfl) (by rw [charSpeed_two, velocity_def, rarefactionFan2State_def,
      mul_div_cancel_right₀ _ (rarefactionFan2Rho_pos huR a ξ).ne']; ring)

/-! ### Section 5: Self-Similar 2D BV, Local Integrability, and Strip IBP -/

/-- Any bounded measurable self-similar field $u(t, x) = F(x / t)$ ($t > 0$) is locally
integrable on $[0, +\infty) \times \mathbb{R}$. -/
theorem locallyIntegrableOn_of_selfSimilar {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {F : ℝ → E} {u : ℝ → ℝ → E} (hmeas : Measurable F) (hbd : ∃ C : ℝ, ∀ ξ, ‖F ξ‖ ≤ C)
    (hu : ∀ t > 0, ∀ x, u t x = F (x / t)) :
    LocallyIntegrableOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) volume := by
  obtain ⟨C, hC⟩ := hbd
  let v : ℝ × ℝ → E := fun p ↦ if 0 < p.1 then F (p.2 / p.1) else 0
  have hv_m : Measurable v := Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    (hmeas.comp (measurable_snd.div measurable_fst)) measurable_const
  have hv_loc : LocallyIntegrableOn v (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) volume :=
    (memLp_top_of_bound hv_m.aestronglyMeasurable (max C 0) (Eventually.of_forall fun p ↦ by
      dsimp [v]; split_ifs; exacts [(hC _).trans (le_max_left _ _), by simp])).locallyIntegrable
      le_top |>.locallyIntegrableOn _
  refine hv_loc.congr ?_
  have hz : volume ({(0 : ℝ)} ×ˢ (univ : Set ℝ)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]
  rw [EventuallyEq, ae_restrict_iff' (measurableSet_Ici.prod MeasurableSet.univ)]
  filter_upwards [compl_mem_ae_iff.mpr hz] with p hp hmem
  have hp0 : 0 < p.1 := lt_of_le_of_ne hmem.1 (fun h ↦ hp ⟨h.symm, mem_univ _⟩)
  simp [v, hp0, (hu p.1 hp0 p.2).symm]

private lemma strip_prod_integrable {F : ℝ → ℝ} (hF_m : Measurable F) {C : ℝ}
    (hF_b : ∀ ξ, |F ξ| ≤ C) {ε T M : ℝ} {g : ℝ × ℝ → ℝ} (hg_c : Continuous g)
    (hg_0 : ∀ q ∈ Ioo ε T ×ˢ (univ : Set ℝ), q ∉ Icc ε T ×ˢ Icc (-M) M → g q = 0) :
    Integrable (fun q : ℝ × ℝ ↦ F q.2 * g q) ((volume.restrict (Ioo ε T)).prod volume) := by
  set S : Set (ℝ × ℝ) := Ioo ε T ×ˢ (univ : Set ℝ); set K : Set (ℝ × ℝ) := Icc ε T ×ˢ Icc (-M) M
  have hS : MeasurableSet S := measurableSet_Ioo.prod MeasurableSet.univ
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨Mg, hMg⟩ := hK.exists_bound_of_continuousOn hg_c.continuousOn
  have hf_m : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ F q.2 * g q) (volume.restrict S) :=
    ((hF_m.comp measurable_snd).mul hg_c.measurable).aestronglyMeasurable
  rw [← Measure.restrict_univ (μ := volume), Measure.prod_restrict (Ioo ε T) univ,
    Measure.restrict_univ, ← Measure.volume_eq_prod]
  refine (integrable_indicator_iff hS).mp (integrable_of_bound_compact hK
    (((aestronglyMeasurable_indicator_iff hS).mpr hf_m).mono_measure Measure.restrict_le_self)
    (max C 0 * max Mg 0) (fun q hq ↦ ?_) (fun q hq ↦ ?_))
  · by_cases hqs : q ∈ S
    · rw [indicator_of_mem hqs, abs_mul]; exact mul_le_mul ((hF_b _).trans (le_max_left _ _))
        ((hMg q hq).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _)
    · rw [indicator_of_notMem hqs, abs_zero]; positivity
  · by_cases hqs : q ∈ S; · simp [indicator_of_mem, hqs, hg_0 q hqs hq]
    · simp [indicator_of_notMem, hqs]

private lemma strip_vanish_outside_box {φ : ℝ × ℝ → ℝ} {ε T R : ℝ} (hε : 0 < ε)
    (hR : tsupport φ ⊆ Metric.closedBall 0 R) {q : ℝ × ℝ} (hq : q ∈ Ioo ε T ×ˢ (univ : Set ℝ))
    (hnq : q ∉ Icc ε T ×ˢ Icc (-(|R| / ε)) (|R| / ε)) :
    φ (q.1, q.1 * q.2) = 0 ∧ fderiv ℝ φ (q.1, q.1 * q.2) = 0 := by
  have hq2 : |R| / ε < |q.2| := by
    by_contra hle; exact hnq ⟨Ioo_subset_Icc_self hq.1, abs_le.mp (not_lt.mp hle)⟩
  have hnorm : R < ‖(q.1, q.1 * q.2)‖ := by
    have hmul : |R| < q.1 * |q.2| := calc
      |R| = ε * (|R| / ε) := by field_simp [hε.ne']
      _ < q.1 * |q.2| := mul_lt_mul' hq.1.1.le hq2 (by positivity) (hε.trans hq.1.1)
    calc R ≤ |R| := le_abs_self R
      _ < |q.1 * q.2| := by rwa [abs_mul, abs_of_pos (hε.trans hq.1.1)]
      _ ≤ ‖(q.1, q.1 * q.2)‖ := le_max_right _ _
  have hev := notMem_tsupport_iff_eventuallyEq.mp
    fun hm ↦ hnorm.not_ge (mem_closedBall_zero_iff.mp (hR hm))
  exact ⟨hev.eq_of_nhds, hev.fderiv_eq.trans (by simp)⟩

private lemma deriv_fst_eq {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (p : ℝ × ℝ) :
    deriv (fun t ↦ φ (t, p.2)) p.1 = fderiv ℝ φ p (1, 0) :=
  ((hφ.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.1
    (((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)).congr_deriv (by simp))).deriv

private lemma deriv_snd_eq {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (p : ℝ × ℝ) :
    deriv (fun x ↦ φ (p.1, x)) p.2 = fderiv ℝ φ p (0, 1) :=
  ((hφ.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.2
    (((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)).congr_deriv (by simp))).deriv

private lemma deriv_scale_snd {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (t ξ : ℝ) :
    deriv (fun s ↦ φ (t, t * s)) ξ = t * fderiv ℝ φ (t, t * ξ) (0, 1) :=
  (((hφ.differentiable one_ne_zero (t, t * ξ)).hasFDerivAt.comp_hasDerivAt ξ
    ((hasDerivAt_const ξ t).prodMk ((hasDerivAt_id' ξ).const_mul t))).congr_deriv (by
      rw [show ((0 : ℝ), t * 1) = t • ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
        map_smul, smul_eq_mul])).deriv

private lemma integrable_div_mul_fderiv {F : ℝ → ℝ} (hF_m : Measurable F) {C : ℝ}
    (hF_b : ∀ ξ, |F ξ| ≤ C) {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hcφ : HasCompactSupport φ) (v : ℝ × ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ F (p.2 / p.1) * fderiv ℝ φ p v) volume := by
  obtain ⟨R, _, hR⟩ := hcφ.isCompact.isBounded.subset_closedBall_lt 0 (0 : ℝ × ℝ)
  have hd : Continuous fun p : ℝ × ℝ ↦ fderiv ℝ φ p v :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : ℝ × ℝ) R).exists_bound_of_continuousOn hd.continuousOn
  refine integrable_of_bound_compact (isCompact_closedBall 0 R)
    ((hF_m.comp (measurable_snd.div measurable_fst)).mul hd.measurable).aestronglyMeasurable
    (max C 0 * max M 0) (fun p hp ↦ ?_) (fun p hp ↦ ?_)
  · rw [abs_mul]; exact mul_le_mul ((hF_b _).trans (le_max_left _ _))
      ((hM p hp).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _)
  · rw [(notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hp (hR hm)).fderiv_eq]; simp

private lemma strip_selfSimilar_ibp {F G : ℝ → ℝ}
    (hF_meas : Measurable F) (hG_meas : Measurable G)
    (hbd : ∃ C : ℝ, (∀ ξ, |F ξ| ≤ C) ∧ (∀ ξ, |G ξ| ≤ C))
    {ε T : ℝ} (hε : 0 < ε) (hεT : ε < T)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ) :
    IntegrableOn (fun p : ℝ × ℝ ↦
        F (p.2 / p.1) * deriv (fun t ↦ φ (t, p.2)) p.1 +
          G (p.2 / p.1) * deriv (fun x ↦ φ (p.1, x)) p.2)
      (Ioo ε T ×ˢ (univ : Set ℝ)) volume ∧
    Integrable (fun q : ℝ × ℝ ↦
        (G q.2 - q.2 * F q.2) * deriv (fun s ↦ φ (q.1, q.1 * s)) q.2 -
          F q.2 * φ (q.1, q.1 * q.2))
      ((volume.restrict (Ioo ε T)).prod volume) ∧
    ∫ p in Ioo ε T ×ˢ (univ : Set ℝ),
        (F (p.2 / p.1) * deriv (fun t ↦ φ (t, p.2)) p.1 +
          G (p.2 / p.1) * deriv (fun x ↦ φ (p.1, x)) p.2) =
      (∫ ξ : ℝ, (T * F ξ * φ (T, T * ξ) - ε * F ξ * φ (ε, ε * ξ))) +
        ∫ t in Ioo ε T, ∫ ξ : ℝ,
          ((G ξ - ξ * F ξ) * deriv (fun s ↦ φ (t, t * s)) ξ - F ξ * φ (t, t * ξ)) := by
  obtain ⟨C, hF_bd, hG_bd⟩ := hbd
  obtain ⟨R, _, hR⟩ := hcφ.isCompact.isBounded.subset_closedBall_lt 0 (0 : ℝ × ℝ)
  let ψ : ℝ → ℝ → ℝ := fun t ξ ↦ φ (t, t * ξ)
  have hψ_t : ∀ t ξ, HasDerivAt (fun s ↦ s * ψ s ξ)
      (ψ t ξ + t * (fderiv ℝ φ (t, t * ξ) (1, 0) + ξ * fderiv ℝ φ (t, t * ξ) (0, 1))) t :=
    fun t ξ ↦ by
      have hl : HasDerivAt (fun s : ℝ ↦ (s, s * ξ)) (1, ξ) t :=
        (hasDerivAt_id' t).prodMk (((hasDerivAt_id' t).mul_const ξ).congr_deriv (one_mul ξ))
      have hφt := (hφ.differentiable one_ne_zero (t, t * ξ)).hasFDerivAt.comp_hasDerivAt t hl
      have hlin : fderiv ℝ φ (t, t * ξ) (1, ξ) =
          fderiv ℝ φ (t, t * ξ) (1, 0) + ξ * fderiv ℝ φ (t, t * ξ) (0, 1) := by
        rw [show ((1 : ℝ), ξ) = ((1 : ℝ), (0 : ℝ)) + ξ • ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
          map_add, map_smul, smul_eq_mul]
      simpa [ψ, hlin] using (hasDerivAt_id' t).fun_mul hφt
  have hmap : Continuous fun q : ℝ × ℝ ↦ (q.1, q.1 * q.2) :=
    continuous_fst.prodMk (continuous_fst.mul continuous_snd)
  have hd_cont : ∀ v : ℝ × ℝ, Continuous fun q : ℝ × ℝ ↦ fderiv ℝ φ (q.1, q.1 * q.2) v :=
    fun v ↦ ((hφ.continuous_fderiv one_ne_zero).comp hmap).clm_apply continuous_const
  have hcontA : Continuous fun q : ℝ × ℝ ↦ deriv (fun s ↦ s * ψ s q.2) q.1 := by
    rw [show (fun q : ℝ × ℝ ↦ deriv (fun s ↦ s * ψ s q.2) q.1) = fun q ↦
        ψ q.1 q.2 + q.1 * (fderiv ℝ φ (q.1, q.1 * q.2) (1, 0) +
          q.2 * fderiv ℝ φ (q.1, q.1 * q.2) (0, 1)) from funext fun q ↦ (hψ_t q.1 q.2).deriv]
    exact (hφ.continuous.comp hmap).add
      (continuous_fst.mul ((hd_cont (1, 0)).add (continuous_snd.mul (hd_cont (0, 1)))))
  have hcont_dx : Continuous fun q : ℝ × ℝ ↦ deriv (fun s ↦ ψ q.1 s) q.2 := by
    simp_rw [show ∀ q : ℝ × ℝ,
        deriv (fun s ↦ ψ q.1 s) q.2 = q.1 * fderiv ℝ φ (q.1, q.1 * q.2) (0, 1)
      from fun q ↦ deriv_scale_snd hφ q.1 q.2]
    exact continuous_fst.mul (hd_cont (0, 1))
  have hA_int := strip_prod_integrable hF_meas hF_bd (T := T) (M := |R| / ε) hcontA
    fun q hq hnq ↦ by
      obtain ⟨h0, hf0⟩ := strip_vanish_outside_box (T := T) hε hR hq hnq
      rw [(hψ_t q.1 q.2).deriv]; simp [ψ, h0, hf0]
  have hB1_int := strip_prod_integrable hG_meas hG_bd (T := T) (M := |R| / ε) hcont_dx
    fun q hq hnq ↦ by
      obtain ⟨_, hf0⟩ := strip_vanish_outside_box (T := T) hε hR hq hnq
      rw [deriv_scale_snd hφ, hf0]; simp
  have hB2_int := strip_prod_integrable hF_meas hF_bd (T := T) (M := |R| / ε)
    ((continuous_snd.mul hcont_dx).add (hφ.continuous.comp hmap)) fun q hq hnq ↦ by
      obtain ⟨h0, hf0⟩ := strip_vanish_outside_box (T := T) hε hR hq hnq
      simp [ψ, deriv_scale_snd hφ, h0, hf0]
  have hB_int : Integrable (fun q : ℝ × ℝ ↦
      (G q.2 - q.2 * F q.2) * deriv (fun s ↦ ψ q.1 s) q.2 - F q.2 * ψ q.1 q.2)
      ((volume.restrict (Ioo ε T)).prod volume) :=
    (hB1_int.sub hB2_int).congr (Eventually.of_forall fun q ↦ by
      dsimp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Function.comp_apply, ψ]; ring)
  have hI_int : Integrable (fun p : ℝ × ℝ ↦
      F (p.2 / p.1) * deriv (fun t ↦ φ (t, p.2)) p.1 +
        G (p.2 / p.1) * deriv (fun x ↦ φ (p.1, x)) p.2) volume := by
    simp_rw [deriv_fst_eq hφ, deriv_snd_eq hφ]
    exact (integrable_div_mul_fderiv hF_meas hF_bd hφ hcφ (1, 0)).add
      (integrable_div_mul_fderiv hG_meas hG_bd hφ hcφ (0, 1))
  refine ⟨hI_int.integrableOn, hB_int, ?_⟩
  have hLHS : ∫ p in Ioo ε T ×ˢ (univ : Set ℝ),
      (F (p.2 / p.1) * deriv (fun t ↦ φ (t, p.2)) p.1 +
        G (p.2 / p.1) * deriv (fun x ↦ φ (p.1, x)) p.2) =
      ∫ t in Ioo ε T, ∫ ξ : ℝ, (F ξ * deriv (fun s ↦ s * ψ s ξ) t +
        ((G ξ - ξ * F ξ) * deriv (fun s ↦ ψ t s) ξ - F ξ * ψ t ξ)) := by
    rw [Measure.volume_eq_prod,
      setIntegral_prod _ (Measure.volume_eq_prod ℝ ℝ ▸ hI_int.integrableOn)]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have ht0 : 0 < t := hε.trans ht.1
    rw [setIntegral_univ]
    have hc := Measure.integral_comp_mul_left (fun x ↦
      F (x / t) * deriv (fun s ↦ φ (s, x)) t + G (x / t) * deriv (fun y ↦ φ (t, y)) x) t
    rw [abs_of_pos (inv_pos.mpr ht0), smul_eq_mul] at hc
    have hmul := congrArg (t * ·) hc; rw [← mul_assoc, mul_inv_cancel₀ ht0.ne', one_mul] at hmul
    rw [← hmul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only; rw [mul_div_cancel_left₀ _ ht0.ne', deriv_fst_eq hφ (t, t * ξ),
      deriv_snd_eq hφ (t, t * ξ), (hψ_t t ξ).deriv, deriv_scale_snd hφ]; ring
  have hA_ftc : ∀ ξ : ℝ, ∫ t in Ioo ε T, F ξ * deriv (fun s ↦ s * ψ s ξ) t =
      T * F ξ * φ (T, T * ξ) - ε * F ξ * φ (ε, ε * ξ) := fun ξ ↦ by
    have hd : IntervalIntegrable (deriv (fun s ↦ s * ψ s ξ)) volume ε T :=
      (hcontA.comp (continuous_id.prodMk continuous_const)).continuousOn.intervalIntegrable
    rw [integral_const_mul, restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hεT.le,
      intervalIntegral.integral_deriv_eq_sub (fun s _ ↦ (hψ_t s ξ).differentiableAt) hd]
    dsimp [ψ]; ring
  have hAB : Integrable (fun q : ℝ × ℝ ↦ F q.2 * deriv (fun s ↦ s * ψ s q.2) q.1 +
      ((G q.2 - q.2 * F q.2) * deriv (fun s ↦ ψ q.1 s) q.2 - F q.2 * ψ q.1 q.2))
      ((volume.restrict (Ioo ε T)).prod volume) := hA_int.add hB_int
  rw [hLHS, ← integral_prod (fun q : ℝ × ℝ ↦ F q.2 * deriv (fun s ↦ s * ψ s q.2) q.1 +
      ((G q.2 - q.2 * F q.2) * deriv (fun s ↦ ψ q.1 s) q.2 - F q.2 * ψ q.1 q.2)) hAB,
    integral_add hA_int hB_int, integral_prod_symm _ hA_int, integral_prod _ hB_int]
  congr 1; simp_rw [hA_ftc]

/-- Strip rescaling and integration-by-parts identity for self-similar integrands on
$(\varepsilon, T) \times \mathbb{R}$ via $\psi(t, \xi) = \varphi(t, t\xi)$. -/
theorem integral_strip_selfSimilar_eq {F G : ℝ → ℝ}
    (hF_meas : Measurable F) (hG_meas : Measurable G)
    (hbd : ∃ C : ℝ, (∀ ξ, |F ξ| ≤ C) ∧ (∀ ξ, |G ξ| ≤ C))
    {ε T : ℝ} (hε : 0 < ε) (hεT : ε < T)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ) :
    ∫ p in Ioo ε T ×ˢ (univ : Set ℝ),
        (F (p.2 / p.1) * deriv (fun t ↦ φ (t, p.2)) p.1 +
          G (p.2 / p.1) * deriv (fun x ↦ φ (p.1, x)) p.2) =
      (∫ ξ : ℝ, (T * F ξ * φ (T, T * ξ) - ε * F ξ * φ (ε, ε * ξ))) +
        ∫ t in Ioo ε T, ∫ ξ : ℝ,
          ((G ξ - ξ * F ξ) * deriv (fun s ↦ φ (t, t * s)) ξ - F ξ * φ (t, t * ξ)) :=
  (strip_selfSimilar_ibp hF_meas hG_meas hbd hε hεT hφ hcφ).2.2

private lemma memBV_of_selfSimilar_comp {f : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ∀ t > 0, ∀ x, u t x = f (x / t)) (hf_bv : BoundedVariationOn f univ)
    (hf_meas : Measurable f) {M : ℝ} (hM : 0 < M)
    (hf_lt : ∀ ξ < -M, f ξ = f (-M)) (hf_ge : ∀ ξ ≥ M, f ξ = f M)
    (U : Opens (EuclideanSpace ℝ (Fin 2)))
    (hU_bd : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin 2))))
    (hU_pos : ∀ p ∈ U, 0 < p 0) :
    TauCeti.MemBV volume U (fun p ↦ u (p 0) (p 1)) := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ ξ, |f ξ| ≤ C :=
    ⟨|f 0| + (eVariationOn f univ).toReal, fun ξ ↦ by
      have hd : dist (f ξ) (f 0) ≤ (eVariationOn f univ).toReal :=
        dist_edist (f ξ) (f 0) ▸ ENNReal.toReal_mono hf_bv
          (eVariationOn.edist_le f (mem_univ ξ) (mem_univ 0))
      rw [Real.dist_eq] at hd; linarith [abs_sub_abs_le_abs_sub (f ξ) (f 0)]⟩
  obtain ⟨R, _, hR⟩ := hU_bd.subset_closedBall_lt 0 (0 : EuclideanSpace ℝ (Fin 2))
  have hU_int : IntegrableOn (fun p : EuclideanSpace ℝ (Fin 2) ↦ u (p 0) (p 1)) U volume := by
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ if 0 < p 0 then f (p 1 / p 0) else 0
    have hp0_m : Measurable fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0 :=
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).measurable
    have hp1_m : Measurable fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1 :=
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).measurable
    have hg_m : Measurable g := Measurable.ite (measurableSet_lt measurable_const hp0_m)
      (hf_meas.comp (hp1_m.div hp0_m)) measurable_const
    exact (IntegrableOn.of_bound
      (lt_of_le_of_lt (measure_mono hR) (isCompact_closedBall 0 R).measure_lt_top)
      hg_m.aestronglyMeasurable (max C 0) (ae_restrict_of_forall_mem U.isOpen.measurableSet
        fun p _ ↦ by dsimp [g]; split_ifs <;> simp [(hC _).trans (le_max_left _ _)])).congr_fun
      (fun p hp ↦ by simp only [g, hU_pos p hp, ↓reduceIte, hu (p 0) (hU_pos p hp) (p 1)])
      U.isOpen.measurableSet
  rw [TauCeti.memBV_iff]; refine ⟨hU_int, ?_⟩
  set C₀ : ℝ := (R + 1) * (M + 1) * (hf_bv.vectorMeasure.variation univ).toReal
  refine lt_of_le_of_lt ((TauCeti.totalVariationOn_le_iff (c := ENNReal.ofReal C₀)).mpr
    fun φ hφ ↦ ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_lt_top
  by_cases hne : (tsupport φ).Nonempty
  · obtain ⟨p_min, hp_min_mem, hp_min⟩ := φ.hasCompactSupport.exists_isMinOn hne
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).continuousOn
    have hε : 0 < p_min 0 / 2 := half_pos (hU_pos p_min (φ.tsupport_subset hp_min_mem))
    set ε : ℝ := p_min 0 / 2; set T : ℝ := R + 1
    have hεT : ε < T := by
      have hpR : p_min 0 ≤ R := (le_abs_self _).trans ((PiLp.norm_apply_le p_min 0).trans
        (mem_closedBall_zero_iff.mp (hR (φ.tsupport_subset hp_min_mem))))
      dsimp [ε, T]; linarith [hε]
    let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
    have he_mp : MeasurePreserving e volume volume := by
      have h2 := measurePreserving_finTwoArrow (volume : Measure ℝ)
      rw [← MeasureTheory.volume_pi] at h2; rw [Measure.volume_eq_prod ℝ ℝ]
      exact h2.comp (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
    let b := PiLp.basisFun 2 ℝ (Fin 2)
    have he_symm : ∀ q : ℝ × ℝ, e.symm q = q.1 • b 0 + q.2 • b 1 := fun q ↦ by
      ext i; fin_cases i <;> simp [e, b, PiLp.basisFun_apply]
    let φc : Fin 2 → ℝ × ℝ → ℝ := fun i q ↦ φ (q.1 • b 0 + q.2 • b 1) i
    have hproj_cd : ∀ i : Fin 2, ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i) := fun i ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
        (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap).contDiff
    have hφc_cd : ∀ i : Fin 2, ContDiff ℝ 1 (φc i) := fun i ↦ ((hproj_cd i).comp (φ.contDiff.comp
      ((contDiff_fst.smul contDiff_const).add (contDiff_snd.smul contDiff_const)))).of_le (by simp)
    have hsupp_box : ∀ {q : ℝ × ℝ}, (q.1 • b 0 + q.2 • b 1) ∈ tsupport φ →
        q.1 ∈ Ioo ε T ∧ q.2 ∈ Icc (-R) R := fun {q} hq ↦ by
      have hleR : ‖q.1 • b 0 + q.2 • b 1‖ ≤ R :=
        mem_closedBall_zero_iff.mp (hR (φ.tsupport_subset hq))
      have h0 : (q.1 • b 0 + q.2 • b 1) 0 = q.1 := by simp [b, PiLp.basisFun_apply]
      have h1 : (q.1 • b 0 + q.2 • b 1) 1 = q.2 := by simp [b, PiLp.basisFun_apply]
      have hmin : p_min 0 ≤ q.1 := by simpa [h0] using hp_min hq
      have hq1_le : q.1 ≤ R := (le_abs_self q.1).trans (h0 ▸ (PiLp.norm_apply_le _ 0).trans hleR)
      exact ⟨⟨by dsimp [ε] at hε ⊢; linarith, by dsimp [T]; linarith⟩,
        abs_le.mp (h1 ▸ (PiLp.norm_apply_le _ 1).trans hleR)⟩
    have hφc_supp : ∀ i : Fin 2, HasCompactSupport (φc i) := fun i ↦
      .of_support_subset_isCompact (isCompact_Icc.prod isCompact_Icc :
          IsCompact (Icc ε T ×ˢ Icc (-R) R)) fun q hq ↦
        have hm : (q.1 • b 0 + q.2 • b 1) ∈ tsupport φ :=
          subset_closure fun h0 ↦ hq (by simp [φc, h0])
        ⟨Ioo_subset_Icc_self (hsupp_box hm).1, (hsupp_box hm).2⟩
    have hdiv_eq : ∀ q : ℝ × ℝ, TestFunction.divergenceCLM φ (e.symm q) =
        deriv (fun s ↦ φc 0 (s, q.2)) q.1 + deriv (fun y ↦ φc 1 (q.1, y)) q.2 := fun q ↦ by
      rw [TestFunction.divergenceCLM_apply_eq_sum b φ (e.symm q), Fin.sum_univ_two]
      have hd : ∀ i : Fin 2, Differentiable ℝ ((fun y : EuclideanSpace ℝ (Fin 2) ↦ y i) ∘ φ) :=
        fun i ↦ ((hproj_cd i).comp φ.contDiff).differentiable (by simp)
      have hrep : ∀ i : Fin 2, (fun y ↦ (b.repr (φ y)) i) = (fun y ↦ y i) ∘ φ :=
        fun i ↦ funext fun y ↦ by simp [b, PiLp.basisFun_repr]
      have h0 : HasDerivAt (fun s ↦ φc 0 (s, q.2))
          (fderiv ℝ ((fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) ∘ φ) (e.symm q) (b 0)) q.1 := by
        have hl : HasDerivAt (fun s : ℝ ↦ s • b 0 + q.2 • b 1) (b 0) q.1 := by
          simpa using ((hasDerivAt_id' q.1).smul_const (b 0)).add_const (q.2 • b 1)
        rw [he_symm q]
        exact ((hd 0 _).hasFDerivAt.comp_hasDerivAt q.1 hl).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
      have h1 : HasDerivAt (fun y ↦ φc 1 (q.1, y))
          (fderiv ℝ ((fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) ∘ φ) (e.symm q) (b 1)) q.2 := by
        have hl : HasDerivAt (fun y : ℝ ↦ q.1 • b 0 + y • b 1) (b 1) q.2 := by
          simpa using ((hasDerivAt_id' q.2).smul_const (b 1)).const_add (q.1 • b 0)
        rw [he_symm q]
        exact ((hd 1 _).hasFDerivAt.comp_hasDerivAt q.2 hl).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
      rw [hrep 0, hrep 1, (hd 0 _).lineDeriv_eq_fderiv, (hd 1 _).lineDeriv_eq_fderiv,
        h0.deriv, h1.deriv]
    have hφ_vanish : ∀ (i : Fin 2) {q : ℝ × ℝ}, (q.1 • b 0 + q.2 • b 1) ∉ tsupport φ →
        φc i q = 0 := fun i q hq ↦ by simp [φc, image_eq_zero_of_notMem_tsupport hq]
    have hint_eq : ∫ p : EuclideanSpace ℝ (Fin 2), TestFunction.divergenceCLM φ p * u (p 0) (p 1) =
        ∫ t in Ioo ε T, ∫ ξ : ℝ,
          deriv (fun s ↦ φc 1 (t, t * s) - s * φc 0 (t, t * s)) ξ * f ξ := by
      rw [← he_mp.symm.integral_comp']
      have hsupp_strip : ∀ q ∉ Ioo ε T ×ˢ (univ : Set ℝ),
          TestFunction.divergenceCLM φ (e.symm q) * u (e.symm q 0) (e.symm q 1) = 0 :=
        fun q hq ↦ by
          have hev : (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =ᶠ[𝓝 (e.symm q)] 0 :=
            notMem_tsupport_iff_eventuallyEq.mp
              fun hm ↦ hq ⟨(hsupp_box (by rwa [← he_symm q])).1, mem_univ _⟩
          rw [TestFunction.divergenceCLM_apply, hev.fderiv_eq]; simp
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_strip]
      have hcon_strip : EqOn
          (fun q : ℝ × ℝ ↦ TestFunction.divergenceCLM φ (e.symm q) * u (e.symm q 0) (e.symm q 1))
          (fun q : ℝ × ℝ ↦ f (q.2 / q.1) * deriv (fun s ↦ φc 0 (s, q.2)) q.1 +
            f (q.2 / q.1) * deriv (fun y ↦ φc 1 (q.1, y)) q.2)
          (Ioo ε T ×ˢ (univ : Set ℝ)) := fun q hq ↦ by
        have h0 : e.symm q 0 = q.1 := by simp [he_symm q, b, PiLp.basisFun_apply]
        have h1 : e.symm q 1 = q.2 := by simp [he_symm q, b, PiLp.basisFun_apply]
        dsimp only; rw [h0, h1, hu q.1 (hε.trans hq.1.1) q.2, hdiv_eq q]; ring
      rw [setIntegral_congr_fun (measurableSet_Ioo.prod MeasurableSet.univ) hcon_strip]
      obtain ⟨hI0, hP0, hstrip0⟩ := strip_selfSimilar_ibp hf_meas measurable_const
        ⟨max C 0, fun ξ ↦ (hC ξ).trans (le_max_left _ _), fun _ ↦ by
          rw [abs_zero]; exact le_max_right _ _⟩ hε hεT (hφc_cd 0) (hφc_supp 0)
      obtain ⟨hI1, hP1, hstrip1⟩ := strip_selfSimilar_ibp measurable_const hf_meas
        ⟨max C 0, fun _ ↦ by rw [abs_zero]; exact le_max_right _ _,
          fun ξ ↦ (hC ξ).trans (le_max_left _ _)⟩ hε hεT (hφc_cd 1) (hφc_supp 1)
      have h0T : ∀ ξ : ℝ, T * f ξ * φc 0 (T, T * ξ) - ε * f ξ * φc 0 (ε, ε * ξ) = 0 := fun ξ ↦ by
        rw [hφ_vanish 0 fun hm ↦ lt_irrefl T (hsupp_box hm).1.2,
          hφ_vanish 0 fun hm ↦ lt_irrefl ε (hsupp_box hm).1.1]; ring
      simp only [zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub, h0T,
        integral_zero] at hI0 hI1 hP0 hP1 hstrip0 hstrip1
      have hP_sum : Integrable (fun q : ℝ × ℝ ↦
          (-(q.2 * f q.2) * deriv (fun s ↦ φc 0 (q.1, q.1 * s)) q.2 -
            f q.2 * φc 0 (q.1, q.1 * q.2)) +
          f q.2 * deriv (fun s ↦ φc 1 (q.1, q.1 * s)) q.2)
          ((volume.restrict (Ioo ε T)).prod volume) := hP0.add hP1
      rw [integral_add hI0 hI1, hstrip0, hstrip1, ← integral_prod _ hP0, ← integral_prod _ hP1,
        ← integral_add hP0 hP1, integral_prod _ hP_sum]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦
        integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      have hd : ∀ i : Fin 2, HasDerivAt (fun s ↦ φc i (t, t * s))
          (deriv (fun s ↦ φc i (t, t * s)) ξ) ξ := fun i ↦
        (((hφc_cd i).comp (contDiff_const.prodMk (contDiff_const.mul
          contDiff_id))).differentiable one_ne_zero ξ).hasDerivAt
      dsimp only; rw [((hd 1).fun_sub ((hasDerivAt_id' ξ).fun_mul (hd 0))).deriv]; ring
    rw [hint_eq]
    have hvar_compl : hf_bv.vectorMeasure.variation (Icc (-M) M)ᶜ = 0 := by
      have h0L : eVariationOn f (Iio (-M)) = 0 := by
        rw [eVariationOn.eq_zero_iff]; intro x hx y hy; rw [hf_lt x hx, hf_lt y hy, edist_self]
      have h0R : eVariationOn f (Ioi M) = 0 := by
        rw [eVariationOn.eq_zero_iff]
        intro x hx y hy; rw [hf_ge x hx.le, hf_ge y hy.le, edist_self]
      rw [show (Icc (-M) M)ᶜ = Iio (-M) ∪ Ioi M from by
        ext x; simp only [mem_compl_iff, mem_Icc, not_and_or, not_le, mem_union, mem_Iio, mem_Ioi]]
      exact measure_union_null (le_antisymm (hf_bv.variation_vectorMeasure_Iio_le.trans h0L.le)
        bot_le) (le_antisymm (hf_bv.variation_vectorMeasure_Ioi_le.trans h0R.le) bot_le)
    have hinner : ∀ t ∈ Ioo ε T,
        |∫ ξ : ℝ, deriv (fun s ↦ φc 1 (t, t * s) - s * φc 0 (t, t * s)) ξ * f ξ| ≤
          (M + 1) * (hf_bv.vectorMeasure.variation univ).toReal := fun t ht ↦ by
      have ht0 : 0 < t := hε.trans ht.1
      let g : ℝ → ℝ := fun s ↦ φc 1 (t, t * s) - s * φc 0 (t, t * s)
      have hline_cd : ContDiff ℝ 1 (fun s : ℝ ↦ (t, t * s)) :=
        contDiff_const.prodMk (contDiff_const.mul contDiff_id)
      have hg_cd : ContDiff ℝ 1 g :=
        ((hφc_cd 1).comp hline_cd).sub (contDiff_id.mul ((hφc_cd 0).comp hline_cd))
      have hg_supp : HasCompactSupport g :=
        .of_support_subset_isCompact (isCompact_Icc (a := -(|R| / ε)) (b := |R| / ε)) fun s hs ↦ by
          by_contra hns
          have hlt : |R| / ε < |s| := by by_contra hle; exact hns (abs_le.mp (not_lt.mp hle))
          have hnorm : R < |t * s| := calc
            R ≤ |R| := le_abs_self R
            _ = ε * (|R| / ε) := by field_simp [hε.ne']
            _ < t * |s| := mul_lt_mul' ht.1.le hlt (by positivity) ht0
            _ = |t * s| := by rw [abs_mul, abs_of_pos ht0]
          have hnt : t • b 0 + (t * s) • b 1 ∉ tsupport φ :=
            fun hm ↦ hnorm.not_ge (abs_le.mpr (hsupp_box (q := (t, t * s)) hm).2)
          exact hs (by
            simp [g, hφ_vanish 0 (q := (t, t * s)) hnt, hφ_vanish 1 (q := (t, t * s)) hnt])
      have heq := hf_bv.integral_deriv_smul_eq_neg_integral_vectorMeasure hg_cd hg_supp
      simp_rw [smul_eq_mul] at heq
      have hset : ∫ᵛ x, g x ∂•hf_bv.vectorMeasure =
          ∫ᵛ x in Icc (-M) M, g x ∂•hf_bv.vectorMeasure := by
        rw [← MeasureTheory.VectorMeasure.setIntegral_add_compl measurableSet_Icc
          (hg_cd.continuous.integrable_of_hasCompactSupport hg_supp),
          MeasureTheory.VectorMeasure.setIntegral_of_variation_apply_eq_zero _ hvar_compl, add_zero]
      have hen : ‖∫ᵛ x in Icc (-M) M, g x ∂•hf_bv.vectorMeasure‖ₑ ≤
          ENNReal.ofReal (M + 1) * 1 * hf_bv.vectorMeasure.variation (Icc (-M) M) :=
        (MeasureTheory.VectorMeasure.eNorm_setIntegral_le_of_eNorm_le_const (fun ξ hξ ↦ by
          have hφ0 : |φc 0 (t, t * ξ)| ≤ 1 :=
            (PiLp.norm_apply_le (φ (t • b 0 + (t * ξ) • b 1)) 0).trans (hφ _)
          have hφ1 : |φc 1 (t, t * ξ)| ≤ 1 :=
            (PiLp.norm_apply_le (φ (t • b 0 + (t * ξ) • b 1)) 1).trans (hφ _)
          have hξM : |ξ| ≤ M := abs_le.mpr hξ
          rw [Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (calc
            |g ξ| ≤ |φc 1 (t, t * ξ)| + |ξ * φc 0 (t, t * ξ)| := abs_sub _ _
            _ ≤ 1 + M * 1 := by rw [abs_mul]; gcongr
            _ = M + 1 := by ring))).trans (by gcongr; exact ContinuousLinearMap.opENorm_lsmul_le)
      have hle : ‖∫ ξ : ℝ, deriv g ξ * f ξ‖ₑ ≤
          ENNReal.ofReal (M + 1) * hf_bv.vectorMeasure.variation univ := by
        rw [heq, eNorm_neg, hset]
        exact hen.trans (by rw [mul_one]; gcongr; exact subset_univ _)
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_toReal
        (MeasureTheory.measure_lt_top hf_bv.vectorMeasure.variation univ).ne,
        ← ENNReal.ofReal_mul (by positivity)] at hle
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
    have houter := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioo ε T)
      (f := fun t ↦ ∫ ξ : ℝ, deriv (fun s ↦ φc 1 (t, t * s) - s * φc 0 (t, t * s)) ξ * f ξ)
      (C := (M + 1) * (hf_bv.vectorMeasure.variation univ).toReal)
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
      fun t ht ↦ by simpa [Real.norm_eq_abs] using hinner t ht
    have hvol : volume.real (Ioo ε T) ≤ R + 1 := by
      rw [Real.volume_real_Ioo]; exact max_le (by dsimp [T]; linarith) (by positivity)
    calc _ ≤ |∫ t in Ioo ε T, ∫ ξ : ℝ,
            deriv (fun s ↦ φc 1 (t, t * s) - s * φc 0 (t, t * s)) ξ * f ξ| := le_abs_self _
      _ ≤ (M + 1) * (hf_bv.vectorMeasure.variation univ).toReal * volume.real (Ioo ε T) := houter
      _ ≤ (M + 1) * (hf_bv.vectorMeasure.variation univ).toReal * (R + 1) := by gcongr
      _ = C₀ := by dsimp [C₀]; ring
  · have hφ0 : (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) = 0 :=
      funext fun p ↦ (notMem_tsupport_iff_eventuallyEq.mp
        (by simp [Set.not_nonempty_iff_eq_empty.mp hne])).eq_of_nhds
    have hdiv0 : ∀ p, TestFunction.divergenceCLM φ p = 0 := fun p ↦ by
      rw [TestFunction.divergenceCLM_apply, hφ0]
      simp
    simp only [hdiv0, zero_mul, integral_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (by positivity)) ENNReal.toReal_nonneg

/-- Any globally bounded-variation measurable self-similar field $u(t, x) = F(x / t)$ ($t > 0$)
that is constant outside $[-M, M]$ belongs to $\mathbf{BV}_{\mathrm{loc}}((0, +\infty) \times
\mathbb{R})$. -/
theorem isBV2DLocOnPosTime_of_selfSimilar {F : ℝ → ℝ × ℝ} {u : ℝ → ℝ → ℝ × ℝ}
    (hu : ∀ t > 0, ∀ x, u t x = F (x / t)) (hBV : BoundedVariationOn F univ)
    (hmeas : Measurable F)
    (hconst : ∃ M > 0, (∀ ξ < -M, F ξ = F (-M)) ∧ (∀ ξ ≥ M, F ξ = F M)) :
    IsBV2DLocOnPosTime u := by
  obtain ⟨M, hM, hlt, hge⟩ := hconst
  rw [isBV2DLocOnPosTime_def]; intro U hU_bd hU_pos
  exact ⟨memBV_of_selfSimilar_comp (fun t ht x ↦ congrArg Prod.fst (hu t ht x))
      ((LipschitzWith.prod_fst (α := ℝ) (β := ℝ)).comp_boundedVariationOn hBV)
      (continuous_fst.measurable.comp hmeas) hM (fun ξ hξ ↦ congrArg Prod.fst (hlt ξ hξ))
      (fun ξ hξ ↦ congrArg Prod.fst (hge ξ hξ)) U hU_bd hU_pos,
    memBV_of_selfSimilar_comp (fun t ht x ↦ congrArg Prod.snd (hu t ht x))
      ((LipschitzWith.prod_snd (α := ℝ) (β := ℝ)).comp_boundedVariationOn hBV)
      (continuous_snd.measurable.comp hmeas) hM (fun ξ hξ ↦ congrArg Prod.snd (hlt ξ hξ))
      (fun ξ hξ ↦ congrArg Prod.snd (hge ξ hξ)) U hU_bd hU_pos⟩

end Papers.arxiv_2610_18242

end
