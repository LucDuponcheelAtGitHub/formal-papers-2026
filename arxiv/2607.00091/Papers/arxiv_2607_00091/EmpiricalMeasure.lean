module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandr Semenov, Alexander Fradkov, "A
   Priori Integral Persistent Excitation in Conservative Polynomial ODEs with Higher-Order
   Interactions", arXiv:2607.00091, https://arxiv.org/abs/2607.00091. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_00091.Basic

import Papers.arxiv_2607_00091.EmpiricalRieszMeasure
import PaperLib.Analysis.ODE.AutonomousJet
import PaperLib.Analysis.ODE.NovikovYakovenko
import PaperLib.Dynamics.Birkhoff.FlowErgodic.ErgodicTheorem
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Empirical Riesz Measures and Simultaneous Sublevel Limits (Proposition 8)

This module proves the simultaneous full-measure convergence theorem for sublevel time averages
along conservative polynomial ODE trajectories (`exists_simultaneous_sublevel_ergodicSet`),
combining the continuous-time Birkhoff ergodic theorem on a countable dense subset of
$C(K, \mathbb{R})$, Riesz–Markov–Kakutani empirical limit measures (`EmpiricalRieszMeasure`), and
the Novikov–Yakovenko identity principle for $t \mapsto Q(\Phi^t x)$.

## Main declarations

- `Papers.arxiv_2607_00091.exists_simultaneous_sublevel_ergodicSet`: constructs the measurable
  $\Phi$-invariant full-measure set $X_0 \subseteq K$ on which
  $b(\delta) = \lim_{T \to \infty} \frac{1}{T}\int_0^T \mathbf{1}_{W_\delta}(\Phi^t x)\,
  \mathrm{d}t$ exists simultaneously for every real $\delta > 0$ and satisfies
  $\lim_{\delta \downarrow 0} b(\delta) = 0$.

## Source correspondence

Supports `SingularAndErgodic.lean` for `main_34_.tex`, Proposition 8, Eq. (14) (lines 445–452).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2607_00091

section EmpiricalMeasure

variable {n : ℕ}

private lemma flowBirkhoffAverage_eq_funTimeAvg (sys : ConservativePolyODESystem n)
    (g : (Fin n → ℝ) → ℝ) (T : ℝ) (x : Fin n → ℝ) :
    flowBirkhoffAverage sys.flow g T x = funTimeAvg sys g T x := by
  rw [funTimeAvg_eq, flowBirkhoffAverage_def, flowOrbitalIntegral_def, smul_eq_mul]

private lemma coordDeriv_mvPolynomial_eval (p : MvPolynomial (Fin n) ℝ) (j : Fin n)
    (x : Fin n → ℝ) :
    MultiIndex.coordDeriv ℝ j (fun y : Fin n → ℝ ↦ MvPolynomial.eval y p) x =
      MvPolynomial.eval x (MvPolynomial.pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.pderiv_C, map_zero, MvPolynomial.eval_C]
    exact ODE.coordDeriv_const a j x
  | add p q hp hq =>
    have hdp : DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ MvPolynomial.eval y p) x :=
      (contDiff_mvPolynomial_eval p).differentiable (by simp) x
    have hdq : DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ MvPolynomial.eval y q) x :=
      (contDiff_mvPolynomial_eval q).differentiable (by simp) x
    simp only [map_add]
    rw [ODE.coordDeriv_add hdp hdq, hp, hq]
  | mul_X p i hp =>
    have hdp : DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ MvPolynomial.eval y p) x :=
      (contDiff_mvPolynomial_eval p).differentiable (by simp) x
    have hdi : DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ y i) x :=
      (ContinuousLinearMap.proj (R := ℝ) i : (Fin n → ℝ) →L[ℝ] ℝ).differentiableAt
    simp only [map_mul, MvPolynomial.eval_X]
    rw [ODE.coordDeriv_mul hdp hdi, ODE.coordDeriv_proj, hp, MvPolynomial.pderiv_mul]
    simp only [map_add, map_mul, MvPolynomial.eval_X]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij, MvPolynomial.pderiv_X_of_ne hij]

private def constQSet (sys : ConservativePolyODESystem n) : Set (Fin n → ℝ) :=
  {y ∈ sys.domain |
    ∀ t : ℝ, observabilityDet sys.polyField (sys.flow t y) = observabilityDet sys.polyField y}

private lemma isClosed_constQSet (sys : ConservativePolyODESystem n)
    (Qpoly : MvPolynomial (Fin n) ℝ)
    (hQ : ∀ x : Fin n → ℝ, MvPolynomial.eval x Qpoly = observabilityDet sys.polyField x) :
    IsClosed (constQSet sys) := by
  have heq : constQSet sys = sys.domain ∩ ⋂ t : ℝ,
      {y : Fin n → ℝ |
        observabilityDet sys.polyField (sys.flow t y) = observabilityDet sys.polyField y} := by
    ext y
    simp [constQSet]
  rw [heq]
  refine sys.isCompact_domain.isClosed.inter (isClosed_iInter fun t ↦ ?_)
  have hcont : Continuous (fun y : Fin n → ℝ ↦
      observabilityDet sys.polyField (sys.flow t y) - observabilityDet sys.polyField y) :=
    ((continuous_observabilityDet' sys Qpoly hQ).comp
      (sys.continuous_flow.comp (continuous_const.prodMk continuous_id))).sub
      (continuous_observabilityDet' sys Qpoly hQ)
  have heq2 :
      {y : Fin n → ℝ |
          observabilityDet sys.polyField (sys.flow t y) = observabilityDet sys.polyField y} =
        (fun y : Fin n → ℝ ↦
          observabilityDet sys.polyField (sys.flow t y) - observabilityDet sys.polyField y) ⁻¹'
          {(0 : ℝ)} := by
    ext y
    simp [sub_eq_zero]
  rw [heq2]
  exact (isClosed_singleton (x := (0 : ℝ))).preimage hcont

private lemma mapsTo_constQSet (sys : ConservativePolyODESystem n) (s : ℝ) :
    MapsTo (sys.flow s) (constQSet sys) (constQSet sys) := by
  intro y hy
  refine ⟨sys.mapsTo_flow s hy.1, fun t ↦ ?_⟩
  rw [← sys.flow_add s t y, hy.2 (s + t), hy.2 s]

private def constQSubSet (sys : ConservativePolyODESystem n) : Set sys.domain :=
  Subtype.val ⁻¹' constQSet sys

private noncomputable def constQApprox (sys : ConservativePolyODESystem n) (k : ℕ) :
    C(sys.domain, ℝ) where
  toFun y := max 0 (1 - ((k : ℝ) + 1) * Metric.infDist y (constQSubSet sys))
  continuous_toFun :=
    continuous_const.max
      (continuous_const.sub (continuous_const.mul (Metric.continuous_infDist_pt _)))

private lemma constQApprox_bounds (sys : ConservativePolyODESystem n) (k : ℕ)
    (y : sys.domain) :
    0 ≤ constQApprox sys k y ∧ constQApprox sys k y ≤ 1 := by
  refine ⟨le_max_left 0 _, max_le zero_le_one ?_⟩
  have hnonneg : 0 ≤ ((k : ℝ) + 1) * Metric.infDist y (constQSubSet sys) :=
    mul_nonneg (by positivity) Metric.infDist_nonneg
  linarith

private lemma constQApprox_eq_one (sys : ConservativePolyODESystem n) (k : ℕ)
    {y : sys.domain} (hy : y ∈ constQSubSet sys) :
    constQApprox sys k y = 1 := by
  have hd : Metric.infDist y (constQSubSet sys) = 0 := Metric.infDist_zero_of_mem hy
  simp [constQApprox, hd]

private lemma tendsto_constQApprox (sys : ConservativePolyODESystem n)
    (Qpoly : MvPolynomial (Fin n) ℝ)
    (hQ : ∀ x : Fin n → ℝ, MvPolynomial.eval x Qpoly = observabilityDet sys.polyField x)
    (hne : (constQSubSet sys).Nonempty) (y : sys.domain) :
    Tendsto (fun k : ℕ ↦ constQApprox sys k y) atTop
      (𝓝 ((constQSubSet sys).indicator (fun _ ↦ (1 : ℝ)) y)) := by
  by_cases hy : y ∈ constQSubSet sys
  · simp only [indicator_of_mem hy]
    refine tendsto_const_nhds.congr'
      (Eventually.of_forall fun k ↦ (constQApprox_eq_one sys k hy).symm)
  · simp only [indicator_of_notMem hy]
    have hclosed : IsClosed (constQSubSet sys) :=
      (isClosed_constQSet sys Qpoly hQ).preimage continuous_subtype_val
    have hd_pos : 0 < Metric.infDist y (constQSubSet sys) :=
      (hclosed.notMem_iff_infDist_pos hne).mp hy
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hd_pos
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop K] with k hk
    have hK_le : (K : ℝ) + 1 ≤ (k : ℝ) + 1 := by gcongr
    have hmul : 1 ≤ ((k : ℝ) + 1) * Metric.infDist y (constQSubSet sys) := by
      have h1 : 1 / ((K : ℝ) + 1) < Metric.infDist y (constQSubSet sys) := hK
      have hposK : (0 : ℝ) < (K : ℝ) + 1 := by positivity
      calc
        1 = ((K : ℝ) + 1) * (1 / ((K : ℝ) + 1)) := by field_simp [hposK.ne']
        _ ≤ ((k : ℝ) + 1) * (1 / ((K : ℝ) + 1)) := by gcongr
        _ ≤ ((k : ℝ) + 1) * Metric.infDist y (constQSubSet sys) := by gcongr
    have hle0 : 1 - ((k : ℝ) + 1) * Metric.infDist y (constQSubSet sys) ≤ 0 := by linarith
    exact (max_eq_left hle0).symm

private noncomputable def empConstQMass (sys : ConservativePolyODESystem n)
    (x : Fin n → ℝ) : ℝ :=
  by
    classical
    exact if (constQSubSet sys).Nonempty then
      Filter.limsup (fun k : ℕ ↦
        Filter.limsup (fun m : ℕ ↦
          funTimeAvg sys (extDomainMap sys (constQApprox sys k))
            ((m + 1 : ℕ) : ℝ) x) atTop) atTop
    else 0

private lemma empConstQMass_of_nonempty (sys : ConservativePolyODESystem n)
    (hne : (constQSubSet sys).Nonempty) (x : Fin n → ℝ) :
    empConstQMass sys x =
      Filter.limsup (fun k : ℕ ↦
        Filter.limsup (fun m : ℕ ↦
          funTimeAvg sys (extDomainMap sys (constQApprox sys k))
            ((m + 1 : ℕ) : ℝ) x) atTop) atTop := by
  classical
  simp [empConstQMass, hne]

private lemma empConstQMass_of_not_nonempty (sys : ConservativePolyODESystem n)
    (hne : ¬(constQSubSet sys).Nonempty) (x : Fin n → ℝ) :
    empConstQMass sys x = 0 := by
  classical
  simp [empConstQMass, hne]

private lemma measurable_empConstQMass (sys : ConservativePolyODESystem n) :
    Measurable (empConstQMass sys) := by
  by_cases hne : (constQSubSet sys).Nonempty
  · have heq : empConstQMass sys = fun x ↦ Filter.limsup (fun k : ℕ ↦
        Filter.limsup (fun m : ℕ ↦
          funTimeAvg sys (extDomainMap sys (constQApprox sys k))
            ((m + 1 : ℕ) : ℝ) x) atTop) atTop :=
      funext fun x ↦ empConstQMass_of_nonempty sys hne x
    rw [heq]
    exact Measurable.limsup fun k ↦ Measurable.limsup fun m ↦
      measurable_funTimeAvg_nat sys (measurable_extDomainMap sys (constQApprox sys k)) m
  · have heq : empConstQMass sys = fun _ ↦ (0 : ℝ) :=
      funext fun x ↦ empConstQMass_of_not_nonempty sys hne x
    rw [heq]
    exact measurable_const

private lemma empConstQMass_eq_measure (sys : ConservativePolyODESystem n)
    (Qpoly : MvPolynomial (Fin n) ℝ)
    (hQ : ∀ x : Fin n → ℝ, MvPolynomial.eval x Qpoly = observabilityDet sys.polyField x)
    (hne : (constQSubSet sys).Nonempty) {x : Fin n → ℝ}
    (hx : ∀ f : C(sys.domain, ℝ), ∃ b : ℝ,
      Tendsto (fun T : ℝ ↦ funTimeAvg sys (extDomainMap sys f) T x) atTop (𝓝 b)) :
    empConstQMass sys x = (empMeasure sys x hx (constQSubSet sys)).toReal := by
  rw [empConstQMass_of_nonempty sys hne]
  have hinner : ∀ k : ℕ,
      Filter.limsup (fun m : ℕ ↦
        funTimeAvg sys (extDomainMap sys (constQApprox sys k))
          ((m + 1 : ℕ) : ℝ) x) atTop =
        empLim sys x (constQApprox sys k) := fun k ↦ by
    have ht := tendsto_empLim sys hx (constQApprox sys k)
    exact (ht.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).limsup_eq
  simp_rw [hinner]
  have houter :
      Tendsto (fun k : ℕ ↦ empLim sys x (constQApprox sys k)) atTop
        (𝓝 (empMeasure sys x hx (constQSubSet sys)).toReal) := by
    have hmeas_sub : MeasurableSet (constQSubSet sys) :=
      ((isClosed_constQSet sys Qpoly hQ).preimage continuous_subtype_val).measurableSet
    have hI : ∀ k : ℕ, empLim sys x (constQApprox sys k) =
        ∫ y : sys.domain, constQApprox sys k y ∂(empMeasure sys x hx) := fun k ↦
      (integral_empMeasure sys x hx (constQApprox sys k)).symm
    simp_rw [hI]
    have hc : CompactSpace sys.domain := isCompact_iff_compactSpace.mp sys.isCompact_domain
    have hfin : IsFiniteMeasure (empMeasure sys x hx) :=
      isFiniteMeasure_empMeasure sys x hx
    have hdom :
        Tendsto (fun k : ℕ ↦
            ∫ y : sys.domain, constQApprox sys k y ∂(empMeasure sys x hx))
          atTop (𝓝 (∫ y : sys.domain, (constQSubSet sys).indicator (fun _ ↦ (1 : ℝ)) y
            ∂(empMeasure sys x hx))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun k ↦ (constQApprox sys k).continuous.aestronglyMeasurable) (integrable_const 1)
        (fun k ↦ Eventually.of_forall fun y ↦ ?_)
        (Eventually.of_forall fun y ↦ tendsto_constQApprox sys Qpoly hQ hne y)
      rw [Real.norm_of_nonneg (constQApprox_bounds sys k y).1]
      exact (constQApprox_bounds sys k y).2
    rw [integral_indicator hmeas_sub, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def] at hdom
    exact hdom
  exact houter.limsup_eq

private lemma empConstQMass_flow_eq (sys : ConservativePolyODESystem n)
    {x : Fin n → ℝ}
    (hx : ∀ f : C(sys.domain, ℝ), ∃ b : ℝ,
      Tendsto (fun T : ℝ ↦ funTimeAvg sys (extDomainMap sys f) T x) atTop (𝓝 b))
    (t : ℝ) :
    empConstQMass sys (sys.flow t x) = empConstQMass sys x := by
  by_cases hne : (constQSubSet sys).Nonempty
  · rw [empConstQMass_of_nonempty sys hne, empConstQMass_of_nonempty sys hne]
    congr 1
    ext k
    obtain ⟨Mk, _, hMk⟩ := exists_abs_extDomainMap_le sys (constQApprox sys k)
    have ht1 : Tendsto (fun m : ℕ ↦
        funTimeAvg sys (extDomainMap sys (constQApprox sys k)) ((m + 1 : ℕ) : ℝ) x)
        atTop (𝓝 (empLim sys x (constQApprox sys k))) :=
      (tendsto_empLim sys hx (constQApprox sys k)).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have ht2 : Tendsto (fun m : ℕ ↦
        funTimeAvg sys (extDomainMap sys (constQApprox sys k))
          ((m + 1 : ℕ) : ℝ) (sys.flow t x))
        atTop (𝓝 (empLim sys x (constQApprox sys k))) :=
      (tendsto_funTimeAvg_flow_of_tendsto sys
        (measurable_extDomainMap sys (constQApprox sys k)) hMk t
        (tendsto_empLim sys hx (constQApprox sys k))).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    rw [ht2.limsup_eq, ht1.limsup_eq]
  · rw [empConstQMass_of_not_nonempty sys hne, empConstQMass_of_not_nonempty sys hne]

private lemma ae_empConstQMass_eq_zero_of_not_mem (sys : ConservativePolyODESystem n)
    (Qpoly : MvPolynomial (Fin n) ℝ)
    (hQ : ∀ x : Fin n → ℝ, MvPolynomial.eval x Qpoly = observabilityDet sys.polyField x)
    (hX_ae : ∀ᵐ x ∂sys.measure, x ∈ sys.domain ∧
      ∀ f : C(sys.domain, ℝ), ∃ b : ℝ,
        Tendsto (fun T : ℝ ↦ funTimeAvg sys (extDomainMap sys f) T x) atTop (𝓝 b)) :
    ∀ᵐ x ∂sys.measure, x ∉ constQSet sys → empConstQMass sys x = 0 := by
  have hp := sys.isProbabilityMeasure
  by_cases hne : (constQSubSet sys).Nonempty
  · have hmeas_psi : Measurable (empConstQMass sys) := measurable_empConstQMass sys
    have hpsi_bdd : ∀ᵐ x ∂sys.measure, ‖empConstQMass sys x‖ ≤ 1 := by
      filter_upwards [hX_ae] with x ⟨hxK, hx_conv⟩
      rw [empConstQMass_eq_measure sys Qpoly hQ hne hx_conv]
      have hp_emp : IsProbabilityMeasure (empMeasure sys x hx_conv) :=
        isProbabilityMeasure_empMeasure sys hxK hx_conv
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    have hpsi_int : Integrable (empConstQMass sys) sys.measure :=
      Integrable.of_bound hmeas_psi.aestronglyMeasurable 1 hpsi_bdd
    have hcond_eq : ∀ k : ℕ,
        (fun x ↦
          sys.measure[extDomainMap sys (constQApprox sys k) | semiflowInvariants sys.flow] x)
          =ᵐ[sys.measure] fun x ↦ empLim sys x (constQApprox sys k) := fun k ↦ by
      have hbk := ae_tendsto_flowBirkhoffAverage_condExp sys.flow_zero
        (fun s t _ _ y ↦ sys.flow_add s t y) sys.continuous_flow.measurable
        (fun t _ ↦ sys.measurePreserving_flow t)
        (integrable_extDomainMap sys (constQApprox sys k))
      filter_upwards [hbk, hX_ae] with x hx_bk ⟨_, hx_conv⟩
      simp_rw [flowBirkhoffAverage_eq_funTimeAvg] at hx_bk
      exact tendsto_nhds_unique hx_bk (tendsto_empLim sys hx_conv (constQApprox sys k))
    have hpsi_lim :
        Tendsto (fun k : ℕ ↦ ∫ x, extDomainMap sys (constQApprox sys k) x ∂sys.measure)
          atTop (𝓝 (∫ x, empConstQMass sys x ∂sys.measure)) := by
      have hint_cond : ∀ k : ℕ,
          ∫ x, extDomainMap sys (constQApprox sys k) x ∂sys.measure =
            ∫ x, empLim sys x (constQApprox sys k) ∂sys.measure := fun k ↦ by
        rw [← integral_condExp (semiflowInvariants_le sys.flow) (μ := sys.measure)
          (f := extDomainMap sys (constQApprox sys k))]
        exact integral_congr_ae (hcond_eq k)
      simp_rw [hint_cond]
      have hmeas_lim : ∀ k : ℕ,
          AEStronglyMeasurable (fun x ↦ empLim sys x (constQApprox sys k)) sys.measure := fun k ↦
        (stronglyMeasurable_condExp.measurable.mono (semiflowInvariants_le sys.flow)
          le_rfl).aestronglyMeasurable.congr (hcond_eq k)
      have hdom_lim : ∀ k : ℕ, ∀ᵐ x ∂sys.measure,
          ‖empLim sys x (constQApprox sys k)‖ ≤ 1 := fun k ↦ by
        filter_upwards [hX_ae] with x ⟨_, hx_conv⟩
        have hI : empLim sys x (constQApprox sys k) =
            ∫ y : sys.domain, constQApprox sys k y ∂(empMeasure sys x hx_conv) :=
          (integral_empMeasure sys x hx_conv (constQApprox sys k)).symm
        have hc : CompactSpace sys.domain := isCompact_iff_compactSpace.mp sys.isCompact_domain
        have hfin : IsFiniteMeasure (empMeasure sys x hx_conv) :=
          isFiniteMeasure_empMeasure sys x hx_conv
        have hnonneg : 0 ≤ empLim sys x (constQApprox sys k) := by
          rw [hI]
          exact integral_nonneg fun y ↦ (constQApprox_bounds sys k y).1
        have hle1 : empLim sys x (constQApprox sys k) ≤ 1 := by
          have ht := tendsto_empLim sys hx_conv (constQApprox sys k)
          refine le_of_tendsto ht ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ ?_)
          exact (le_abs_self _).trans (abs_funTimeAvg_le sys
            (measurable_extDomainMap sys (constQApprox sys k)) (fun y ↦ by
              by_cases hy : y ∈ sys.domain
              · rw [extDomainMap_of_mem sys _ hy,
                  abs_of_nonneg (constQApprox_bounds sys k ⟨y, hy⟩).1]
                exact (constQApprox_bounds sys k ⟨y, hy⟩).2
              · rw [extDomainMap_of_notMem sys _ hy, abs_zero]
                exact zero_le_one) hT x)
        rw [Real.norm_of_nonneg hnonneg]
        exact hle1
      have hpt : ∀ᵐ x ∂sys.measure,
          Tendsto (fun k : ℕ ↦ empLim sys x (constQApprox sys k)) atTop
            (𝓝 (empConstQMass sys x)) := by
        filter_upwards [hX_ae] with x ⟨_, hx_conv⟩
        rw [empConstQMass_eq_measure sys Qpoly hQ hne hx_conv]
        have hmeas_sub : MeasurableSet (constQSubSet sys) :=
          ((isClosed_constQSet sys Qpoly hQ).preimage continuous_subtype_val).measurableSet
        have hI : ∀ k : ℕ, empLim sys x (constQApprox sys k) =
            ∫ y : sys.domain, constQApprox sys k y ∂(empMeasure sys x hx_conv) := fun k ↦
          (integral_empMeasure sys x hx_conv (constQApprox sys k)).symm
        simp_rw [hI]
        have hc : CompactSpace sys.domain := isCompact_iff_compactSpace.mp sys.isCompact_domain
        have hfin : IsFiniteMeasure (empMeasure sys x hx_conv) :=
          isFiniteMeasure_empMeasure sys x hx_conv
        have hdom :
            Tendsto (fun k : ℕ ↦
                ∫ y : sys.domain, constQApprox sys k y ∂(empMeasure sys x hx_conv))
              atTop (𝓝 (∫ y : sys.domain, (constQSubSet sys).indicator (fun _ ↦ (1 : ℝ)) y
                ∂(empMeasure sys x hx_conv))) :=
          tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
            (fun k ↦ (constQApprox sys k).continuous.aestronglyMeasurable) (integrable_const 1)
            (fun k ↦ Eventually.of_forall fun y ↦ by
              rw [Real.norm_of_nonneg (constQApprox_bounds sys k y).1]
              exact (constQApprox_bounds sys k y).2)
            (Eventually.of_forall fun y ↦ tendsto_constQApprox sys Qpoly hQ hne y)
        rw [integral_indicator hmeas_sub, setIntegral_const, smul_eq_mul, mul_one,
          measureReal_def] at hdom
        exact hdom
      exact tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hmeas_lim
        (integrable_const 1) hdom_lim hpt
    have hconstQ_lim :
        Tendsto (fun k : ℕ ↦ ∫ x, extDomainMap sys (constQApprox sys k) x ∂sys.measure)
          atTop (𝓝 (sys.measure (constQSet sys)).toReal) := by
      have hpt : ∀ᵐ x ∂sys.measure,
          Tendsto (fun k : ℕ ↦ extDomainMap sys (constQApprox sys k) x) atTop
            (𝓝 ((constQSet sys).indicator (fun _ ↦ (1 : ℝ)) x)) := by
        filter_upwards [ae_iff.mpr sys.measure_compl_domain] with x hxK
        by_cases hxE : x ∈ constQSet sys
        · have hxE' : (⟨x, hxK⟩ : sys.domain) ∈ constQSubSet sys := hxE
          simp only [indicator_of_mem hxE]
          refine tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ ?_)
          dsimp only
          rw [extDomainMap_of_mem sys _ hxK, constQApprox_eq_one sys k hxE']
        · have hxE' : (⟨x, hxK⟩ : sys.domain) ∉ constQSubSet sys := hxE
          simp only [indicator_of_notMem hxE]
          have hconv_pt := tendsto_constQApprox sys Qpoly hQ hne ⟨x, hxK⟩
          simp only [indicator_of_notMem hxE'] at hconv_pt
          exact hconv_pt.congr fun k ↦ (extDomainMap_of_mem sys _ hxK).symm
      have hdom := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun k ↦ (measurable_extDomainMap sys (constQApprox sys k)).aestronglyMeasurable)
        (integrable_const 1)
        (fun k ↦ Eventually.of_forall fun x ↦ by
          by_cases hxK : x ∈ sys.domain
          · rw [extDomainMap_of_mem sys _ hxK,
              Real.norm_of_nonneg (constQApprox_bounds sys k ⟨x, hxK⟩).1]
            exact (constQApprox_bounds sys k ⟨x, hxK⟩).2
          · rw [extDomainMap_of_notMem sys _ hxK, norm_zero]
            exact zero_le_one)
        hpt
      rw [integral_indicator (isClosed_constQSet sys Qpoly hQ).measurableSet,
        setIntegral_const, smul_eq_mul, mul_one, measureReal_def] at hdom
      exact hdom
    have htotal :
        ∫ x, empConstQMass sys x ∂sys.measure = (sys.measure (constQSet sys)).toReal :=
      tendsto_nhds_unique hpsi_lim hconstQ_lim
    have honE_ae :
        ∀ᵐ x ∂sys.measure, x ∈ constQSet sys → empConstQMass sys x = 1 := by
      filter_upwards [hX_ae] with x ⟨_, _⟩ hxE
      have hall1 : ∀ k : ℕ,
          Filter.limsup (fun m : ℕ ↦
            funTimeAvg sys (extDomainMap sys (constQApprox sys k))
              ((m + 1 : ℕ) : ℝ) x) atTop = 1 := fun k ↦ by
        have hev : (fun m : ℕ ↦
            funTimeAvg sys (extDomainMap sys (constQApprox sys k)) ((m + 1 : ℕ) : ℝ) x) =
            fun _ ↦ (1 : ℝ) := by
          ext m
          have hm : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
          exact funTimeAvg_extDomainMap_const_one sys (constQApprox sys k) hm x fun t ↦ by
            have htx := mapsTo_constQSet sys t hxE
            rw [extDomainMap_of_mem sys _ htx.1]
            exact constQApprox_eq_one sys k
              (show (⟨sys.flow t x, htx.1⟩ : sys.domain) ∈ constQSubSet sys from htx)
        rw [hev]
        exact tendsto_const_nhds.limsup_eq
      rw [empConstQMass_of_nonempty sys hne]
      simp only [hall1]
      exact tendsto_const_nhds.limsup_eq
    have honE : ∫ x in constQSet sys, empConstQMass sys x ∂sys.measure =
        (sys.measure (constQSet sys)).toReal := by
      rw [setIntegral_congr_ae (isClosed_constQSet sys Qpoly hQ).measurableSet honE_ae,
        setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
    have hsplit := integral_add_compl (isClosed_constQSet sys Qpoly hQ).measurableSet hpsi_int
    have hcompl_zero : ∫ x in (constQSet sys)ᶜ, empConstQMass sys x ∂sys.measure = 0 := by
      linarith [hsplit, htotal, honE]
    have hnonneg :
        ∀ᵐ x ∂(sys.measure.restrict (constQSet sys)ᶜ), 0 ≤ empConstQMass sys x := by
      filter_upwards [ae_restrict_of_ae hX_ae] with x ⟨_, hx_conv⟩
      rw [empConstQMass_eq_measure sys Qpoly hQ hne hx_conv]
      exact ENNReal.toReal_nonneg
    have hzero_ae :
        empConstQMass sys =ᵐ[sys.measure.restrict (constQSet sys)ᶜ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnonneg hpsi_int.restrict).mp hcompl_zero
    exact (ae_restrict_iff' (isClosed_constQSet sys Qpoly hQ).measurableSet.compl).mp hzero_ae
  · exact Eventually.of_forall fun x _ ↦ empConstQMass_of_not_nonempty sys hne x

private lemma finite_Icc_observabilityDet_eq (sys : ConservativePolyODESystem n)
    (Qpoly : MvPolynomial (Fin n) ℝ)
    (hQ : ∀ x : Fin n → ℝ, MvPolynomial.eval x Qpoly = observabilityDet sys.polyField x)
    {y : Fin n → ℝ} (hyK : y ∈ sys.domain) (hyE : y ∉ constQSet sys) (c : ℝ) :
    {t ∈ Set.Icc (0 : ℝ) 1 | observabilityDet sys.polyField (sys.flow t y) = c}.Finite := by
  have hyE' : ¬ ∀ t : ℝ, observabilityDet sys.polyField (sys.flow t y) =
      observabilityDet sys.polyField y := fun h ↦ hyE ⟨hyK, h⟩
  push Not at hyE'
  obtain ⟨t₀, ht₀⟩ := hyE'
  let a : ℝ := min 0 t₀
  let b : ℝ := max 1 t₀
  have hab : 0 ≤ b - a := by
    have ha0 : a ≤ 0 := min_le_left 0 t₀
    have hb1 : 1 ≤ b := le_max_left 1 t₀
    linarith
  let QderivPoly : MvPolynomial (Fin n) ℝ :=
    ∑ i : Fin n, MvPolynomial.pderiv i Qpoly * sys.polyField i
  let Paug : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℝ := fun k ↦
    Fin.lastCases
      (MvPolynomial.rename Fin.castSucc QderivPoly)
      (fun i ↦ MvPolynomial.rename Fin.castSucc (sys.polyField i))
      k
  let Kaug : Set (Fin (n + 1) → ℝ) :=
    (fun z : Fin n → ℝ ↦ Fin.snoc z (observabilityDet sys.polyField z)) '' sys.domain
  have hsnoc_cont : Continuous
      (fun z : Fin n → ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) z (observabilityDet sys.polyField z)) := by
    refine continuous_pi fun k ↦ ?_
    induction k using Fin.lastCases with
    | last =>
      simpa only [Fin.snoc_last] using continuous_observabilityDet' sys Qpoly hQ
    | cast i =>
      simpa only [Fin.snoc_castSucc] using continuous_apply i
  have hKaug : IsCompact Kaug := sys.isCompact_domain.image hsnoc_cont
  let Γ : ℝ → Fin (n + 1) → ℝ := fun t ↦
    Fin.snoc (sys.flow t y) (observabilityDet sys.polyField (sys.flow t y))
  have hΓ_K : ∀ t ∈ Set.Icc a (a + (b - a)), Γ t ∈ Kaug := fun t _ ↦
    ⟨sys.flow t y, sys.mapsTo_flow t hyK, rfl⟩
  have hΓ_deriv : ∀ t ∈ Set.Icc a (a + (b - a)),
      HasDerivAt Γ (fun k ↦ MvPolynomial.eval (Γ t) (Paug k)) t := fun t _ ↦ by
    rw [hasDerivAt_pi]
    intro k
    induction k using Fin.lastCases with
    | last =>
      have hfun : (fun s : ℝ ↦ Γ s (Fin.last n)) =
          fun s : ℝ ↦ MvPolynomial.eval (sys.flow s y) Qpoly := by
        ext s
        simp [Γ, hQ]
      rw [hfun]
      have hQdiff : DifferentiableAt ℝ (fun z : Fin n → ℝ ↦ MvPolynomial.eval z Qpoly)
          (sys.flow t y) :=
        (contDiff_mvPolynomial_eval Qpoly).differentiable (by simp) _
      have hcomp := hQdiff.hasFDerivAt.comp_hasDerivAt t (sys.hasDerivAt_flow y hyK t)
      have heval :
          (fderiv ℝ (fun z : Fin n → ℝ ↦ MvPolynomial.eval z Qpoly) (sys.flow t y))
              (polyVecFieldEval sys.polyField (sys.flow t y)) =
            MvPolynomial.eval (Γ t) (Paug (Fin.last n)) := by
        rw [ODE.fderiv_apply_eq_sum_coordDeriv_real]
        simp only [Paug, Fin.lastCases_last, MvPolynomial.eval_rename, Function.comp_def,
          Fin.snoc_castSucc, Γ, QderivPoly, map_sum, map_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [coordDeriv_mvPolynomial_eval, polyVecFieldEval_apply]
      simpa only [Function.comp_def, heval] using hcomp
    | cast i =>
      have hfun : (fun s : ℝ ↦ Γ s i.castSucc) = fun s : ℝ ↦ sys.flow s y i := by
        ext s
        simp [Γ]
      rw [hfun]
      have hd := (hasDerivAt_pi.mp (sys.hasDerivAt_flow y hyK t)) i
      have heval : polyVecFieldEval sys.polyField (sys.flow t y) i =
          MvPolynomial.eval (Γ t) (Paug i.castSucc) := by
        simp only [Paug, Fin.lastCases_castSucc, MvPolynomial.eval_rename, Function.comp_def,
          Fin.snoc_castSucc, Γ, polyVecFieldEval_apply]
      rwa [heval] at hd
  let avec : Fin (n + 1) → ℝ := Fin.snoc 0 1
  have hne_pt : ∃ t ∈ Set.Icc a (a + (b - a)), dotProduct avec (Γ t) + (-c) ≠ 0 := by
    have hdot : ∀ t : ℝ, dotProduct avec (Γ t) + (-c) =
        observabilityDet sys.polyField (sys.flow t y) - c := fun t ↦ by
      simp [avec, Γ, dotProduct, Fin.sum_univ_castSucc, sub_eq_add_neg]
    by_cases h0 : observabilityDet sys.polyField y = c
    · refine ⟨t₀, ⟨min_le_right 0 t₀, by linarith [le_max_right 1 t₀]⟩, ?_⟩
      rw [hdot t₀, sub_ne_zero, ← h0]
      exact ht₀
    · refine ⟨0, ⟨min_le_left 0 t₀, by linarith [le_max_left 1 t₀]⟩, ?_⟩
      rw [hdot 0, sys.flow_zero, sub_ne_zero]
      exact h0
  obtain ⟨_, hNY⟩ := ODE.novikovYakovenko_compact_uniform_intersections Paug hKaug hab
  obtain ⟨hNY_fin, _⟩ := hNY hΓ_deriv hΓ_K avec (-c) hne_pt
  refine hNY_fin.subset fun t ht ↦ ?_
  have ht_ab : t ∈ Set.Icc a (a + (b - a)) :=
    ⟨(min_le_left 0 t₀).trans ht.1.1, by linarith [ht.1.2, le_max_left 1 t₀]⟩
  refine ⟨ht_ab, ?_⟩
  simp only [avec, Γ, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Pi.zero_apply,
    zero_mul, Finset.sum_const_zero, zero_add, Fin.snoc_last, one_mul, ht.2, add_neg_cancel]

private lemma volume_Icc_abs_observabilityDet_eq_zero (sys : ConservativePolyODESystem n)
    (Qpoly : MvPolynomial (Fin n) ℝ)
    (hQ : ∀ x : Fin n → ℝ, MvPolynomial.eval x Qpoly = observabilityDet sys.polyField x)
    {y : Fin n → ℝ} (hyK : y ∈ sys.domain) (hyE : y ∉ constQSet sys) (δ : ℝ) :
    volume
      {t ∈ Set.Icc (0 : ℝ) 1 | |observabilityDet sys.polyField (sys.flow t y)| = δ} = 0 := by
  have hsub :
      {t ∈ Set.Icc (0 : ℝ) 1 | |observabilityDet sys.polyField (sys.flow t y)| = δ} ⊆
        {t ∈ Set.Icc (0 : ℝ) 1 | observabilityDet sys.polyField (sys.flow t y) = δ} ∪
          {t ∈ Set.Icc (0 : ℝ) 1 | observabilityDet sys.polyField (sys.flow t y) = -δ} := by
    intro t ht
    rcases abs_eq (by linarith [abs_nonneg (observabilityDet sys.polyField (sys.flow t y)), ht.2] :
        0 ≤ δ) |>.mp ht.2 with hpos | hneg
    · exact Or.inl ⟨ht.1, hpos⟩
    · exact Or.inr ⟨ht.1, hneg⟩
  exact ((finite_Icc_observabilityDet_eq sys Qpoly hQ hyK hyE δ).union
    (finite_Icc_observabilityDet_eq sys Qpoly hQ hyK hyE (-δ))).subset hsub
    |>.measure_zero volume

private lemma empMeasure_levelSet_eq_zero (sys : ConservativePolyODESystem n)
    (Qpoly : MvPolynomial (Fin n) ℝ)
    (hQ : ∀ x : Fin n → ℝ, MvPolynomial.eval x Qpoly = observabilityDet sys.polyField x)
    {x : Fin n → ℝ} (hxK : x ∈ sys.domain)
    (hx_conv : ∀ f : C(sys.domain, ℝ),
      ∃ b : ℝ, Tendsto (fun T : ℝ ↦ funTimeAvg sys (extDomainMap sys f) T x) atTop (𝓝 b))
    (hx_mass : empMeasure sys x hx_conv (constQSubSet sys) = 0) (δ : ℝ) :
    empMeasure sys x hx_conv {y : sys.domain | |observabilityDet sys.polyField y.1| = δ} = 0 := by
  let ν := empMeasure sys x hx_conv
  let A : Set sys.domain :=
    {y : sys.domain | y.1 ∉ constQSet sys ∧ |observabilityDet sys.polyField y.1| = δ}
  have hsub : {y : sys.domain | |observabilityDet sys.polyField y.1| = δ} ⊆
      constQSubSet sys ∪ A := by
    intro y hy
    by_cases hyE : y.1 ∈ constQSet sys
    · exact Or.inl hyE
    · exact Or.inr ⟨hyE, hy⟩
  refine measure_mono_null hsub (measure_union_null hx_mass ?_)
  have hp : IsProbabilityMeasure ν := isProbabilityMeasure_empMeasure sys hxK hx_conv
  have hA_meas : MeasurableSet A :=
    ((isClosed_constQSet sys Qpoly hQ).preimage continuous_subtype_val).measurableSet.compl.inter
      (((continuous_observabilityDet' sys Qpoly hQ).comp
        continuous_subtype_val).abs.measurable (measurableSet_singleton δ))
  have hconst_int :
      ∫ _t in Set.Ioc (0 : ℝ) 1, (ν A).toReal = (ν A).toReal := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le zero_le_one, sub_zero, one_mul]
  have hinv_int :
      (∫ _t in Set.Ioc (0 : ℝ) 1, (ν A).toReal) =
        ∫ t in Set.Ioc (0 : ℝ) 1,
          ∫ y : sys.domain, A.indicator (fun _ ↦ (1 : ℝ)) (domainFlow sys t y) ∂ν := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    have hmp := measurePreserving_empMeasure sys hxK hx_conv t
    have hpre : ν ((domainFlow sys t) ⁻¹' A) = ν A :=
      hmp.measure_preimage hA_meas.nullMeasurableSet
    rw [← hpre]
    have hmeas_pre : MeasurableSet ((domainFlow sys t) ⁻¹' A) :=
      hA_meas.preimage (domainFlow sys t).continuous.measurable
    change (ν ((domainFlow sys t) ⁻¹' A)).toReal =
      ∫ y : sys.domain, ((domainFlow sys t) ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) y ∂ν
    rw [integral_indicator hmeas_pre, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
  have hjoint_meas :
      Measurable (fun p : ℝ × sys.domain ↦
        A.indicator (fun _ ↦ (1 : ℝ)) (domainFlow sys p.1 p.2)) :=
    (measurable_const.indicator hA_meas).comp (continuous_domainFlow sys).measurable
  have hjoint_int :
      Integrable (Function.uncurry fun (t : ℝ) (y : sys.domain) ↦
          A.indicator (fun _ ↦ (1 : ℝ)) (domainFlow sys t y))
        ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod ν) := by
    have hfin_ioc : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      ⟨by simp [Real.volume_Ioc]⟩
    refine Integrable.of_bound hjoint_meas.aestronglyMeasurable 1 (Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry]
    rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
    exact indicator_le_self' (fun _ _ ↦ zero_le_one) _
  have hswap := integral_integral_swap hjoint_int
  have hinner_zero : ∀ y : sys.domain,
      (∫ t in Set.Ioc (0 : ℝ) 1,
        A.indicator (fun _ ↦ (1 : ℝ)) (domainFlow sys t y)) = 0 := by
    intro y
    by_cases hyE : y.1 ∈ constQSet sys
    · have h0 : ∀ t : ℝ, A.indicator (fun _ ↦ (1 : ℝ)) (domainFlow sys t y) = 0 := fun t ↦
        indicator_of_notMem
          (fun hmem ↦ by
            change (domainFlow sys t y).1 ∉ constQSet sys ∧ _ at hmem
            exact hmem.1 (by rw [domainFlow_coe]; exact mapsTo_constQSet sys t hyE)) _
      simp [h0]
    · have hvol0 : volume.restrict (Set.Ioc (0 : ℝ) 1)
          {t : ℝ | A.indicator (fun _ ↦ (1 : ℝ)) (domainFlow sys t y) ≠ 0} = 0 := by
        have hsub_t :
            {t : ℝ | A.indicator (fun _ ↦ (1 : ℝ)) (domainFlow sys t y) ≠ 0} ∩ Set.Ioc 0 1 ⊆
              {t ∈ Set.Icc (0 : ℝ) 1 |
                |observabilityDet sys.polyField (sys.flow t y.1)| = δ} := by
          intro t ⟨ht1, ht2⟩
          have hmem : domainFlow sys t y ∈ A := by
            by_contra hnot
            exact ht1 (indicator_of_notMem hnot _)
          change (domainFlow sys t y).1 ∉ constQSet sys ∧
            |observabilityDet sys.polyField (domainFlow sys t y).1| = δ at hmem
          exact ⟨Set.Ioc_subset_Icc_self ht2, by simpa [domainFlow_coe] using hmem.2⟩
        rw [Measure.restrict_apply']
        · exact measure_mono_null hsub_t
            (volume_Icc_abs_observabilityDet_eq_zero sys Qpoly hQ y.2 hyE δ)
        · exact measurableSet_Ioc
      exact integral_eq_zero_of_ae (ae_iff.mpr hvol0)
  have htoReal0 : (ν A).toReal = 0 := by
    rw [← hconst_int, hinv_int, hswap]
    simp [hinner_zero]
  exact (ENNReal.toReal_eq_zero_iff _).mp htoReal0 |>.resolve_right (measure_ne_top ν A)

private lemma tendsto_sublevelTimeAvg_of_empMeasure (sys : ConservativePolyODESystem n)
    (Qpoly : MvPolynomial (Fin n) ℝ)
    (hQ : ∀ x : Fin n → ℝ, MvPolynomial.eval x Qpoly = observabilityDet sys.polyField x)
    {x : Fin n → ℝ} (hxK : x ∈ sys.domain)
    (hx_conv : ∀ f : C(sys.domain, ℝ),
      ∃ b : ℝ, Tendsto (fun T : ℝ ↦ funTimeAvg sys (extDomainMap sys f) T x) atTop (𝓝 b))
    (hx_null : x ∉ constQSet sys → empMeasure sys x hx_conv (constQSubSet sys) = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ b : ℝ, Tendsto (fun T : ℝ ↦ sublevelTimeAvg' sys δ T x) atTop (𝓝 b) := by
  by_cases hxE : x ∈ constQSet sys
  · refine ⟨(singularSublevel sys.polyField sys.domain δ).indicator (fun _ ↦ (1 : ℝ)) x, ?_⟩
    have hev : (fun T : ℝ ↦ sublevelTimeAvg' sys δ T x) =ᶠ[atTop]
        fun _ : ℝ ↦
          (singularSublevel sys.polyField sys.domain δ).indicator (fun _ ↦ (1 : ℝ)) x := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      exact sublevelTimeAvg'_const_of_flow_eq sys hT hxK hxE.2
    exact tendsto_const_nhds.congr' hev.symm
  · let ν := empMeasure sys x hx_conv
    have hp : IsProbabilityMeasure ν := isProbabilityMeasure_empMeasure sys hxK hx_conv
    let Wlt : Set sys.domain := {y : sys.domain | |observabilityDet sys.polyField y.1| < δ}
    let Wle : Set sys.domain := {y : sys.domain | |observabilityDet sys.polyField y.1| ≤ δ}
    let Weq : Set sys.domain := {y : sys.domain | |observabilityDet sys.polyField y.1| = δ}
    have hWlt_meas : MeasurableSet Wlt :=
      ((continuous_observabilityDet' sys Qpoly hQ).comp
        continuous_subtype_val).abs.measurable measurableSet_Iio
    have hWle_meas : MeasurableSet Wle :=
      ((continuous_observabilityDet' sys Qpoly hQ).comp
        continuous_subtype_val).abs.measurable measurableSet_Iic
    have hWeq_zero : ν Weq = 0 :=
      empMeasure_levelSet_eq_zero sys Qpoly hQ hxK hx_conv (hx_null hxE) δ
    have hWle_eq : ν Wle = ν Wlt := by
      have hsub : Wle ⊆ Wlt ∪ Weq := fun y hy ↦ by
        rcases lt_or_eq_of_le (show |observabilityDet sys.polyField y.1| ≤ δ from hy) with
            hlt | heq
        · exact Or.inl hlt
        · exact Or.inr heq
      have hsup : Wlt ⊆ Wle := fun y hy ↦
        show |observabilityDet sys.polyField y.1| ≤ δ from
          (show |observabilityDet sys.polyField y.1| < δ from hy).le
      exact le_antisymm
        ((measure_mono hsub).trans ((measure_union_le _ _).trans_eq (by simp [hWeq_zero])))
        (measure_mono hsup)
    let hMinus : ℕ → C(sys.domain, ℝ) := fun k ↦
      { toFun y :=
          max 0 (min 1 ((δ - |observabilityDet sys.polyField y.1|) / (δ / ((k : ℝ) + 2))))
        continuous_toFun := continuous_const.max (continuous_const.min
          ((continuous_const.sub ((continuous_observabilityDet' sys Qpoly hQ).comp
            continuous_subtype_val).abs).div_const _)) }
    let hPlus : ℕ → C(sys.domain, ℝ) := fun k ↦
      { toFun y :=
          max 0 (min 1
            ((δ + δ / ((k : ℝ) + 2) - |observabilityDet sys.polyField y.1|) /
              (δ / ((k : ℝ) + 2))))
        continuous_toFun := continuous_const.max (continuous_const.min
          ((continuous_const.sub ((continuous_observabilityDet' sys Qpoly hQ).comp
            continuous_subtype_val).abs).div_const _)) }
    have hMinus_bounds : ∀ k y, 0 ≤ hMinus k y ∧ hMinus k y ≤ 1 := fun k y ↦
      ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩
    have hPlus_bounds : ∀ k y, 0 ≤ hPlus k y ∧ hPlus k y ≤ 1 := fun k y ↦
      ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩
    have hMinus_le : ∀ k (y : Fin n → ℝ),
        extDomainMap sys (hMinus k) y ≤
          (singularSublevel sys.polyField sys.domain δ).indicator (fun _ ↦ (1 : ℝ)) y := by
      intro k y
      by_cases hyK : y ∈ sys.domain
      · rw [extDomainMap_of_mem sys _ hyK]
        by_cases hyW : y ∈ singularSublevel sys.polyField sys.domain δ
        · simp only [indicator_of_mem hyW]
          exact (hMinus_bounds k ⟨y, hyK⟩).2
        · simp only [indicator_of_notMem hyW]
          have hge : δ ≤ |observabilityDet sys.polyField y| := by
            by_contra hlt
            exact hyW ⟨hyK, not_le.mp hlt⟩
          have hdiv : (δ - |observabilityDet sys.polyField y|) / (δ / ((k : ℝ) + 2)) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hge) (by positivity)
          have hmin :
              min 1 ((δ - |observabilityDet sys.polyField y|) / (δ / ((k : ℝ) + 2))) ≤ 0 :=
            min_le_of_right_le hdiv
          exact le_of_eq (max_eq_left hmin)
      · rw [extDomainMap_of_notMem sys _ hyK]
        exact indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have hle_hPlus : ∀ k (y : Fin n → ℝ),
        (singularSublevel sys.polyField sys.domain δ).indicator (fun _ ↦ (1 : ℝ)) y ≤
          extDomainMap sys (hPlus k) y := by
      intro k y
      by_cases hyK : y ∈ sys.domain
      · rw [extDomainMap_of_mem sys _ hyK]
        by_cases hyW : y ∈ singularSublevel sys.polyField sys.domain δ
        · simp only [indicator_of_mem hyW]
          have hε : 0 < δ / ((k : ℝ) + 2) := by positivity
          have hge1 : 1 ≤ (δ + δ / ((k : ℝ) + 2) - |observabilityDet sys.polyField y|) /
              (δ / ((k : ℝ) + 2)) := by
            rw [le_div_iff₀ hε]
            linarith [hyW.2]
          have hmin1 : min 1 ((δ + δ / ((k : ℝ) + 2) - |observabilityDet sys.polyField y|) /
              (δ / ((k : ℝ) + 2))) = 1 := min_eq_left hge1
          exact le_of_eq (by simp [hPlus, hmin1])
        · simp only [indicator_of_notMem hyW]
          exact (hPlus_bounds k ⟨y, hyK⟩).1
      · rw [extDomainMap_of_notMem sys _ hyK,
          indicator_of_notMem (fun hmem ↦ hyK ((mem_singularSublevel_iff _ _ _ _).mp hmem).1)]
    have hMinus_tendsto :
        Tendsto (fun k : ℕ ↦ empLim sys x (hMinus k)) atTop (𝓝 (ν Wlt).toReal) := by
      have hpt : ∀ y : sys.domain,
          Tendsto (fun k : ℕ ↦ hMinus k y) atTop
            (𝓝 (Wlt.indicator (fun _ ↦ (1 : ℝ)) y)) := by
        intro y
        by_cases hy : y ∈ Wlt
        · simp only [indicator_of_mem hy]
          have hdiff_pos : 0 < δ - |observabilityDet sys.polyField y.1| := sub_pos.mpr hy
          obtain ⟨K, hK⟩ := exists_nat_one_div_lt
            (show 0 < (δ - |observabilityDet sys.polyField y.1|) / δ from div_pos hdiff_pos hδ)
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop K] with k hk
          have hε : 0 < δ / ((k : ℝ) + 2) := by positivity
          have hK2 : δ / ((k : ℝ) + 2) ≤ δ / ((K : ℝ) + 1) := by
            gcongr
            linarith
          have hle_diff : δ / ((k : ℝ) + 2) ≤ δ - |observabilityDet sys.polyField y.1| := by
            have h1 : 1 / ((K : ℝ) + 1) < (δ - |observabilityDet sys.polyField y.1|) / δ := hK
            rw [div_lt_div_iff₀ (by positivity) hδ] at h1
            have h2 : δ / ((K : ℝ) + 1) < δ - |observabilityDet sys.polyField y.1| := by
              rw [div_lt_iff₀ (by positivity)]
              linarith
            exact hK2.trans h2.le
          have hge1 :
              1 ≤ (δ - |observabilityDet sys.polyField y.1|) / (δ / ((k : ℝ) + 2)) := by
            rwa [le_div_iff₀ hε, one_mul]
          exact (by simp [hMinus, min_eq_left hge1] : (1 : ℝ) = hMinus k y)
        · simp only [indicator_of_notMem hy]
          have hge : δ ≤ |observabilityDet sys.polyField y.1| := not_lt.mp hy
          refine tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ ?_)
          have hdiv : (δ - |observabilityDet sys.polyField y.1|) / (δ / ((k : ℝ) + 2)) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hge) (by positivity)
          exact (max_eq_left (min_le_of_right_le hdiv)).symm
      have hI : ∀ k : ℕ, empLim sys x (hMinus k) = ∫ y : sys.domain, hMinus k y ∂ν :=
        fun k ↦ (integral_empMeasure sys x hx_conv (hMinus k)).symm
      simp_rw [hI]
      have hdom := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun k ↦ (hMinus k).continuous.aestronglyMeasurable) (integrable_const (μ := ν) 1)
        (fun k ↦ Eventually.of_forall fun y ↦ by
          rw [Real.norm_of_nonneg (hMinus_bounds k y).1]
          exact (hMinus_bounds k y).2)
        (Eventually.of_forall hpt)
      rw [integral_indicator hWlt_meas, setIntegral_const, smul_eq_mul, mul_one,
        measureReal_def] at hdom
      exact hdom
    have hPlus_tendsto :
        Tendsto (fun k : ℕ ↦ empLim sys x (hPlus k)) atTop (𝓝 (ν Wlt).toReal) := by
      have hpt : ∀ y : sys.domain,
          Tendsto (fun k : ℕ ↦ hPlus k y) atTop
            (𝓝 (Wle.indicator (fun _ ↦ (1 : ℝ)) y)) := by
        intro y
        by_cases hy : y ∈ Wle
        · simp only [indicator_of_mem hy]
          refine tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ ?_)
          have hε : 0 < δ / ((k : ℝ) + 2) := by positivity
          have hge1 : 1 ≤ (δ + δ / ((k : ℝ) + 2) - |observabilityDet sys.polyField y.1|) /
              (δ / ((k : ℝ) + 2)) := by
            rw [le_div_iff₀ hε]
            linarith [show |observabilityDet sys.polyField y.1| ≤ δ from hy]
          exact (by simp [hPlus, min_eq_left hge1] : (1 : ℝ) = hPlus k y)
        · simp only [indicator_of_notMem hy]
          have hdiff_pos : 0 < |observabilityDet sys.polyField y.1| - δ :=
            sub_pos.mpr (not_le.mp hy)
          obtain ⟨K, hK⟩ := exists_nat_one_div_lt
            (show 0 < (|observabilityDet sys.polyField y.1| - δ) / δ from div_pos hdiff_pos hδ)
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop K] with k hk
          have hK2 : δ / ((k : ℝ) + 2) ≤ δ / ((K : ℝ) + 1) := by
            gcongr
            linarith
          have hle_diff : δ / ((k : ℝ) + 2) ≤ |observabilityDet sys.polyField y.1| - δ := by
            have h1 : 1 / ((K : ℝ) + 1) < (|observabilityDet sys.polyField y.1| - δ) / δ := hK
            rw [div_lt_div_iff₀ (by positivity) hδ] at h1
            have h2 : δ / ((K : ℝ) + 1) < |observabilityDet sys.polyField y.1| - δ := by
              rw [div_lt_iff₀ (by positivity)]
              linarith
            exact hK2.trans h2.le
          have hle0 : (δ + δ / ((k : ℝ) + 2) - |observabilityDet sys.polyField y.1|) /
              (δ / ((k : ℝ) + 2)) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
          exact (max_eq_left (min_le_of_right_le hle0)).symm
      have hI : ∀ k : ℕ, empLim sys x (hPlus k) = ∫ y : sys.domain, hPlus k y ∂ν :=
        fun k ↦ (integral_empMeasure sys x hx_conv (hPlus k)).symm
      simp_rw [hI]
      have hdom := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun k ↦ (hPlus k).continuous.aestronglyMeasurable) (integrable_const (μ := ν) 1)
        (fun k ↦ Eventually.of_forall fun y ↦ by
          rw [Real.norm_of_nonneg (hPlus_bounds k y).1]
          exact (hPlus_bounds k y).2)
        (Eventually.of_forall hpt)
      rw [integral_indicator hWle_meas, setIntegral_const, smul_eq_mul, mul_one,
        measureReal_def, hWle_eq] at hdom
      exact hdom
    refine ⟨(ν Wlt).toReal, Metric.tendsto_atTop.mpr fun η hη ↦ ?_⟩
    obtain ⟨k₁, hk₁⟩ := Metric.tendsto_atTop.mp hMinus_tendsto (η / 2) (by positivity)
    obtain ⟨k₂, hk₂⟩ := Metric.tendsto_atTop.mp hPlus_tendsto (η / 2) (by positivity)
    let k : ℕ := max k₁ k₂
    have hk_minus : (ν Wlt).toReal - η / 2 < empLim sys x (hMinus k) := by
      have h := hk₁ k (le_max_left _ _)
      rw [Real.dist_eq] at h
      linarith [(abs_lt.mp h).1]
    have hk_plus : empLim sys x (hPlus k) < (ν Wlt).toReal + η / 2 := by
      have h := hk₂ k (le_max_right _ _)
      rw [Real.dist_eq] at h
      linarith [(abs_lt.mp h).2]
    obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp (tendsto_empLim sys hx_conv (hMinus k))
      (η / 2) (by positivity)
    obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp (tendsto_empLim sys hx_conv (hPlus k))
      (η / 2) (by positivity)
    refine ⟨max (max T₁ T₂) 1, fun T hT ↦ ?_⟩
    have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hT)
    have hT1_le : T₁ ≤ T := (le_max_left _ _).trans ((le_max_left _ _).trans hT)
    have hT2_le : T₂ ≤ T := (le_max_right _ _).trans ((le_max_left _ _).trans hT)
    have h_low :
        funTimeAvg sys (extDomainMap sys (hMinus k)) T x ≤ sublevelTimeAvg' sys δ T x :=
      funTimeAvg_extDomainMap_le_sublevelTimeAvg' sys Qpoly hQ (hMinus k) δ (hMinus_le k) hT_pos x
    have h_high :
        sublevelTimeAvg' sys δ T x ≤ funTimeAvg sys (extDomainMap sys (hPlus k)) T x :=
      sublevelTimeAvg'_le_funTimeAvg_extDomainMap sys Qpoly hQ (hPlus k) δ (hle_hPlus k) hT_pos x
    have h1 := hT₁ T hT1_le
    have h2 := hT₂ T hT2_le
    rw [Real.dist_eq] at h1 h2 ⊢
    rw [abs_lt]
    constructor
    · linarith [(abs_lt.mp h1).1]
    · linarith [(abs_lt.mp h2).2]

/-- Simultaneous full-measure invariant ergodic set for sublevel time averages over all real
thresholds $\delta > 0$. -/
theorem exists_simultaneous_sublevel_ergodicSet (sys : ConservativePolyODESystem n)
    (Qpoly : MvPolynomial (Fin n) ℝ)
    (hQ : ∀ x : Fin n → ℝ, MvPolynomial.eval x Qpoly = observabilityDet sys.polyField x)
    (hL_ae : ∀ᵐ x ∂sys.measure,
      Tendsto (fun k : ℕ ↦
        Filter.limsup (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T,
          (singularSublevel sys.polyField sys.domain (1 / ((k : ℝ) + 1))).indicator
            (fun _ ↦ (1 : ℝ)) (sys.flow t x)) atTop) atTop (𝓝 0)) :
    ∃ X₀ : Set (Fin n → ℝ),
      X₀ ⊆ sys.domain ∧
      MeasurableSet X₀ ∧
      sys.measure X₀ = 1 ∧
      (∀ t : ℝ, MapsTo (sys.flow t) X₀ X₀) ∧
      (∀ x ∈ X₀, ∀ η > 0, ∃ δ > 0, ∀ᶠ T : ℝ in atTop,
        T⁻¹ * ∫ t in (0 : ℝ)..T,
          (singularSublevel sys.polyField sys.domain δ).indicator (fun _ ↦ (1 : ℝ))
            (sys.flow t x) < η) ∧
      (∀ x ∈ X₀, Tendsto (fun δ : ℝ ↦ Filter.limsup (fun T : ℝ ↦
        T⁻¹ * ∫ t in (0 : ℝ)..T,
          (singularSublevel sys.polyField sys.domain δ).indicator (fun _ ↦ (1 : ℝ))
            (sys.flow t x)) atTop) (𝓝[>] 0) (𝓝 0)) ∧
      (∀ x ∈ X₀, ∃ b : ℝ → ℝ,
        (∀ δ : ℝ, 0 < δ →
          Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T,
            (singularSublevel sys.polyField sys.domain δ).indicator (fun _ ↦ (1 : ℝ))
              (sys.flow t x)) atTop (𝓝 (b δ))) ∧
        Tendsto b (𝓝[>] 0) (𝓝 0)) := by
  have hp := sys.isProbabilityMeasure
  have hc : CompactSpace sys.domain := isCompact_iff_compactSpace.mp sys.isCompact_domain
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense C(sys.domain, ℝ)
  let δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  let L : ℕ → (Fin n → ℝ) → ℝ := fun k x ↦
    Filter.limsup (fun T : ℝ ↦ sublevelTimeAvg' sys (δ k) T x) atTop
  let gSub : ℝ → (Fin n → ℝ) → ℝ := fun r ↦
    (singularSublevel sys.polyField sys.domain r).indicator (fun _ ↦ (1 : ℝ))
  have hgSub_meas : ∀ r : ℝ, Measurable (gSub r) := fun r ↦
    measurable_const.indicator (measurableSet_singularSublevel' sys Qpoly hQ r)
  have hgSub_bdd : ∀ r : ℝ, ∀ y : Fin n → ℝ, |gSub r y| ≤ 1 := fun r y ↦ by
    rw [abs_of_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
    exact indicator_le_self' (fun _ _ ↦ zero_le_one) _
  let X₀ : Set (Fin n → ℝ) :=
    {x ∈ sys.domain |
      Tendsto (fun k : ℕ ↦ L k x) atTop (𝓝 0) ∧
      (∀ g ∈ D, ∃ b : ℝ,
        Tendsto (fun T : ℝ ↦ funTimeAvg sys (extDomainMap sys g) T x) atTop (𝓝 b)) ∧
      (x ∉ constQSet sys → empConstQMass sys x = 0)}
  have hX₀_meas : MeasurableSet X₀ := by
    have hconv_meas :
        MeasurableSet {x : Fin n → ℝ | Tendsto (fun k : ℕ ↦ L k x) atTop (𝓝 0)} := by
      have heq :
          {x : Fin n → ℝ | Tendsto (fun k : ℕ ↦ L k x) atTop (𝓝 0)} =
            ⋂ m : ℕ, ⋃ K : ℕ, ⋂ k : ℕ, ⋂ (_ : K ≤ k),
              {x : Fin n → ℝ | |L k x| < 1 / ((m : ℝ) + 1)} := by
        ext x
        simp only [Metric.tendsto_atTop, Real.dist_eq, sub_zero, mem_ofPred_eq, mem_iInter,
          mem_iUnion]
        refine ⟨fun hx m ↦ hx (1 / ((m : ℝ) + 1)) (by positivity), fun hx ε hε ↦ ?_⟩
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
        obtain ⟨K, hK⟩ := hx m
        exact ⟨K, fun k hk ↦ (hK k hk).trans hm⟩
      rw [heq]
      refine MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
        MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦ ?_
      have hL_meas : Measurable (L k) := by
        have hnat : L k = fun x ↦
            Filter.limsup (fun m : ℕ ↦
              funTimeAvg sys (gSub (δ k)) ((m + 1 : ℕ) : ℝ) x) atTop := by
          ext x
          dsimp only [L]
          simp_rw [sublevelTimeAvg'_eq_funTimeAvg]
          exact limsup_funTimeAvg_eq_nat sys (hgSub_meas (δ k)) (hgSub_bdd (δ k)) x
        rw [hnat]
        exact Measurable.limsup fun m ↦ measurable_funTimeAvg_nat sys (hgSub_meas (δ k)) m
      exact hL_meas.norm measurableSet_Iio
    have hD_meas :
        MeasurableSet {x : Fin n → ℝ | ∀ g ∈ D, ∃ b : ℝ,
          Tendsto (fun T : ℝ ↦ funTimeAvg sys (extDomainMap sys g) T x) atTop (𝓝 b)} := by
      have heq :
          {x : Fin n → ℝ | ∀ g ∈ D, ∃ b : ℝ,
            Tendsto (fun T : ℝ ↦ funTimeAvg sys (extDomainMap sys g) T x) atTop (𝓝 b)} =
            ⋂ g ∈ D, {x : Fin n → ℝ | ∃ b : ℝ,
              Tendsto (fun T : ℝ ↦ funTimeAvg sys (extDomainMap sys g) T x) atTop (𝓝 b)} := by
        ext x
        simp
      rw [heq]
      refine MeasurableSet.biInter hD_count fun g _ ↦ ?_
      obtain ⟨Mg, _, hMg⟩ := exists_abs_extDomainMap_le sys g
      exact measurableSet_exists_tendsto_funTimeAvg sys (measurable_extDomainMap sys g) hMg
    have hmass_meas :
        MeasurableSet {x : Fin n → ℝ | x ∉ constQSet sys → empConstQMass sys x = 0} := by
      have heq :
          {x : Fin n → ℝ | x ∉ constQSet sys → empConstQMass sys x = 0} =
            constQSet sys ∪ {x : Fin n → ℝ | empConstQMass sys x = 0} := by
        ext x
        simp [imp_iff_not_or]
      rw [heq]
      exact (isClosed_constQSet sys Qpoly hQ).measurableSet.union
        ((measurable_empConstQMass sys) (measurableSet_singleton 0))
    exact sys.isCompact_domain.measurableSet.inter (hconv_meas.inter (hD_meas.inter hmass_meas))
  have hD_ae : ∀ᵐ x ∂sys.measure, ∀ g ∈ D, ∃ b : ℝ,
      Tendsto (fun T : ℝ ↦ funTimeAvg sys (extDomainMap sys g) T x) atTop (𝓝 b) := by
    refine (ae_ball_iff hD_count).mpr fun g _ ↦ ?_
    have hbk := ae_tendsto_flowBirkhoffAverage_condExp sys.flow_zero
      (fun s t _ _ x ↦ sys.flow_add s t x) sys.continuous_flow.measurable
      (fun t _ ↦ sys.measurePreserving_flow t) (integrable_extDomainMap sys g)
    filter_upwards [hbk] with x hx
    simp_rw [flowBirkhoffAverage_eq_funTimeAvg] at hx
    exact ⟨_, hx⟩
  have hX_ae : ∀ᵐ x ∂sys.measure, x ∈ sys.domain ∧
      ∀ f : C(sys.domain, ℝ), ∃ b : ℝ,
        Tendsto (fun T : ℝ ↦ funTimeAvg sys (extDomainMap sys f) T x) atTop (𝓝 b) := by
    filter_upwards [ae_iff.mpr sys.measure_compl_domain, hD_ae] with x hxK hxD
    exact ⟨hxK, exists_tendsto_extDomainMap_of_dense sys hD_dense hxD⟩
  have hL_ae' : ∀ᵐ x ∂sys.measure, Tendsto (fun k : ℕ ↦ L k x) atTop (𝓝 0) := by
    simpa only [L, δ, sublevelTimeAvg'_eq] using hL_ae
  refine ⟨X₀, fun _ hx ↦ hx.1, hX₀_meas, ?_, ?_, ?_, ?_, ?_⟩
  · have hae : ∀ᵐ x ∂sys.measure, x ∈ X₀ := by
      filter_upwards [ae_iff.mpr sys.measure_compl_domain,
        hL_ae', hD_ae,
        ae_empConstQMass_eq_zero_of_not_mem sys Qpoly hQ hX_ae] with x hxK hxL hxD hxmass
      exact ⟨hxK, hxL, hxD, hxmass⟩
    exact (prob_compl_eq_zero_iff hX₀_meas).mp (ae_iff.mp hae)
  · intro t x hx
    refine ⟨sys.mapsTo_flow t hx.1, ?_, ?_, ?_⟩
    · have heq_flow : (fun k : ℕ ↦ L k (sys.flow t x)) = fun k : ℕ ↦ L k x := by
        ext k
        dsimp only [L]
        simp_rw [sublevelTimeAvg'_eq_funTimeAvg]
        exact limsup_funTimeAvg_flow sys (hgSub_meas (δ k)) (hgSub_bdd (δ k)) t x
      rw [heq_flow]
      exact hx.2.1
    · intro g hgD
      obtain ⟨Mg, _, hMg⟩ := exists_abs_extDomainMap_le sys g
      exact (exists_tendsto_funTimeAvg_flow sys (measurable_extDomainMap sys g) hMg t x).mpr
        (hx.2.2.1 g hgD)
    · intro hnotE
      have hx_notE : x ∉ constQSet sys := fun hxE ↦ hnotE (mapsTo_constQSet sys t hxE)
      have hx_conv := exists_tendsto_extDomainMap_of_dense sys hD_dense hx.2.2.1
      rw [empConstQMass_flow_eq sys hx_conv t]
      exact hx.2.2.2 hx_notE
  · intro x hx η hη
    obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hx.2.1 η hη
    specialize hk k le_rfl
    have hk_lt : L k x < η := by
      have hnonneg : 0 ≤ L k x := sublevelTimeAvg'_limsup_nonneg sys Qpoly hQ (δ k) x
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hk
      exact hk
    refine ⟨δ k, by change 0 < 1 / ((k : ℝ) + 1); positivity, ?_⟩
    simp_rw [← sublevelTimeAvg'_eq]
    exact Filter.eventually_lt_of_limsup_lt hk_lt
      (sublevelTimeAvg'_limsup_isBoundedUnder sys Qpoly hQ (δ k) x)
  · intro x hx
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hx.2.1 ε hε
    specialize hk k le_rfl
    have hk_limsup : L k x < ε := by
      have hnonneg : 0 ≤ L k x := sublevelTimeAvg'_limsup_nonneg sys Qpoly hQ (δ k) x
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hk
      exact hk
    refine ⟨δ k, by change 0 < 1 / ((k : ℝ) + 1); positivity, fun {r} hr0 hr_dist ↦ ?_⟩
    have hr_lt : r < δ k := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr0] at hr_dist
      exact hr_dist
    simp_rw [← sublevelTimeAvg'_eq]
    change |Filter.limsup (fun T : ℝ ↦ sublevelTimeAvg' sys r T x) atTop - 0| < ε
    rw [sub_zero, abs_of_nonneg (sublevelTimeAvg'_limsup_nonneg sys Qpoly hQ r x)]
    exact (sublevelTimeAvg'_limsup_mono sys Qpoly hQ hr_lt.le x).trans_lt hk_limsup
  · intro x hx
    let b : ℝ → ℝ := fun r ↦ Filter.limsup (fun T : ℝ ↦ sublevelTimeAvg' sys r T x) atTop
    have hx_conv := exists_tendsto_extDomainMap_of_dense sys hD_dense hx.2.2.1
    have hx_null : x ∉ constQSet sys → empMeasure sys x hx_conv (constQSubSet sys) = 0 := by
      intro hnotE
      by_cases hne : (constQSubSet sys).Nonempty
      · have h0 := hx.2.2.2 hnotE
        rw [empConstQMass_eq_measure sys Qpoly hQ hne hx_conv] at h0
        have hfin : IsFiniteMeasure (empMeasure sys x hx_conv) :=
          isFiniteMeasure_empMeasure sys x hx_conv
        have hfin_ne : empMeasure sys x hx_conv (constQSubSet sys) ≠ ⊤ := measure_ne_top _ _
        exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right hfin_ne
      · have hE_empty : constQSubSet sys = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
        simp [hE_empty]
    refine ⟨b, fun r hr ↦ ?_, ?_⟩
    · obtain ⟨br, hbr⟩ :=
        tendsto_sublevelTimeAvg_of_empMeasure sys Qpoly hQ hx.1 hx_conv hx_null hr
      have hbeq : b r = br := hbr.limsup_eq
      simp_rw [← sublevelTimeAvg'_eq]
      rwa [hbeq]
    · rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hx.2.1 ε hε
      specialize hk k le_rfl
      have hk_limsup : L k x < ε := by
        have hnonneg : 0 ≤ L k x := sublevelTimeAvg'_limsup_nonneg sys Qpoly hQ (δ k) x
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hk
        exact hk
      refine ⟨δ k, by change 0 < 1 / ((k : ℝ) + 1); positivity, fun {r} hr0 hr_dist ↦ ?_⟩
      have hr_lt : r < δ k := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hr0] at hr_dist
        exact hr_dist
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (sublevelTimeAvg'_limsup_nonneg sys Qpoly hQ r x)]
      exact (sublevelTimeAvg'_limsup_mono sys Qpoly hQ hr_lt.le x).trans_lt hk_limsup

end EmpiricalMeasure

end Papers.arxiv_2607_00091
