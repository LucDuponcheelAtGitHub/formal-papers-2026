module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassine El Gantouh, Jun Zheng, Guchuan Zhu,
   Dingshi Li, "A Spectral-based ISS small-gain theorem for boundary control systems with
   infinite couplings", arXiv:2604.11031v1, https://arxiv.org/abs/2604.11031. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11031.KineticNetworkSemigroup

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral

/-!
# Kinetic Transport Networks: Bridging API, Positivity, and Large-$\lambda$ Operator Estimates

This module establishes the evaluation API, positivity properties, and large-$\lambda$
operator-norm bounds for the kinetic transport network lifts and boundary feedback operators
under standard Lean axioms for `Papers/arxiv_2604_11031`:

1. **Bridging API and positivity**: `_apply` lemmas for `networkCouplingP`, `networkInputK`,
   `dirichletNetworkCLM`, and `boundaryFeedbackCLM`, together with positivity of `edgeTraceZero`,
   `edgeTraceEnd`, `historyContinuousRep`, `delayOp`, `networkCouplingP`, `networkInputK`,
   `xiEndCLM`, `routingXiCLM`, `delayExpCLM`, `dirichletNetworkCLM`, and `boundaryFeedbackCLM`.
2. **Large-$\lambda$ operator norm bounds and invertibility**: exponential transit decay of
   `xiEndCLM` and `routingXiCLM` under `0 < lInf l`, $\lambda$-uniform bound on `delayExpCLM`
   for $\lambda \ge 0$, `‖(P D_λ)^2‖ ≤ 1 / 2` and `gelfandRadius (P D_λ) < 1` with uniform
   bound on `invOneSub (P D_λ)` for large $\lambda$, and $O(1 / \lambda)$ bounds on `XiCLM`,
   `expLiftCLM`, and `dirichletNetworkCLM`.

## Main declarations

* `Papers.arxiv_2604_11031.networkCouplingP_apply`,
  `Papers.arxiv_2604_11031.networkInputK_apply`,
  `Papers.arxiv_2604_11031.dirichletNetworkCLM_apply`,
  `Papers.arxiv_2604_11031.boundaryFeedbackCLM_apply`
* `Papers.arxiv_2604_11031.delayOp_nonneg`,
  `Papers.arxiv_2604_11031.networkCouplingP_nonneg`,
  `Papers.arxiv_2604_11031.boundaryFeedbackCLM_nonneg`
* `Papers.arxiv_2604_11031.tendsto_norm_routingXiCLM_zero`,
  `Papers.arxiv_2604_11031.norm_delayExpCLM_le_of_nonneg`,
  `Papers.arxiv_2604_11031.exists_gelfandRadius_boundaryFeedbackCLM_lt_one`,
  `Papers.arxiv_2604_11031.norm_XiCLM_le_of_gt`,
  `Papers.arxiv_2604_11031.norm_expLiftCLM_le_of_pos`,
  `Papers.arxiv_2604_11031.norm_dirichletNetworkCLM_le_of_gt`

## Source correspondence

* `Yassine_ISS.tex`, Section 5 (eqs. `(5.1)`–`(5.11b)`).

## Formalization notes

* Large-$\lambda$ invertibility of $I - P D_\lambda$ is established via the transit-decay estimate
  on $(P D_\lambda)^2 = \mathrm{diag}(L e_\lambda \mathcal{F} \Xi_\lambda,
  \mathcal{F} \Xi_\lambda L e_\lambda)$ under `0 < lInf l`, avoiding the refuted uniform Stieltjes
  decay `counterexample_appendix_uniform_stieltjes_decay` (`KineticNetworkAppendix.lean`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology ContinuousLinearMap TauCeti.Semigroups
open scoped ENNReal NNReal

namespace Papers.arxiv_2604_11031

/-! ### 1. Bridging Evaluation API and Positivity of Trace, Delay, and Feedback Operators -/

/-- Evaluation of `networkInputK`. -/
@[simp, grind =]
theorem networkInputK_apply {J : Type*} (vmin vmax : ℝ) (M : J → J → ℝ)
    (hM : HasColumnL1Bound M) (u : JunctionSpace J vmin vmax) :
    networkInputK vmin vmax M hM u = WithLp.toLp 1 (routingCLM vmin vmax M hM u, 0) := by rfl

/-- Evaluation of `dirichletNetworkCLM`. -/
@[simp, grind =]
theorem dirichletNetworkCLM_apply {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hl : ∀ j : J, 0 ≤ l j) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 ≤ r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β) (lam : ℝ)
    (y : NetworkBoundarySpace J vmin vmax) :
    dirichletNetworkCLM hvmin hl hl_bdd hr hr_bdd hcoeff lam y =
      WithLp.toLp 1 (XiCLM hvmin hl hl_bdd hcoeff lam y.fst,
        expLiftCLM (vmin := vmin) (vmax := vmax) hr hr_bdd lam y.snd) :=
  (rfl : dirichletNetworkCLM hvmin hl hl_bdd hr hr_bdd hcoeff lam y = _)

/-- Evaluation of `boundaryFeedbackCLM`. -/
@[simp, grind =]
theorem boundaryFeedbackCLM_apply {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (lam : ℝ)
    (y : NetworkBoundarySpace J vmin vmax) :
    boundaryFeedbackCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM lam y =
      blockAntiDiag
        (delayExpCLM hvmin hv hr hr_bdd hcoeff.β_memLp_top hβ_bdd hη hvar_bdd lam)
        (routingXiCLM hvmin hl hl_bdd hcoeff hM lam) y := by rfl

/-- Operator norm bound `‖networkInputK vmin vmax M hM‖ ≤ colNormSup M`. -/
theorem norm_networkInputK_le {J : Type*} (vmin vmax : ℝ) (M : J → J → ℝ)
    (hM : HasColumnL1Bound M) :
    ‖networkInputK vmin vmax M hM‖ ≤ colNormSup M :=
  ContinuousLinearMap.opNorm_le_bound _ (colNormSup_nonneg M hM) fun u ↦ by
    rw [networkInputK_apply, norm_toLp_one_prod, norm_zero, add_zero]
    exact ((routingCLM vmin vmax M hM).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (norm_routingCLM_le vmin vmax M hM) (norm_nonneg u))

/-- Positivity of `networkInputK` when `0 ≤ M i j`. -/
theorem networkInputK_nonneg {J : Type*} {vmin vmax : ℝ} {M : J → J → ℝ}
    (hM : HasColumnL1Bound M) (hM_pos : ∀ i j : J, 0 ≤ M i j)
    {u : JunctionSpace J vmin vmax} (hu : 0 ≤ u) :
    0 ≤ networkInputK vmin vmax M hM u := by
  rw [networkInputK_apply, toLp_prod_nonneg_iff]
  exact ⟨routingCLM_nonneg hM hM_pos hu, le_rfl⟩

/-- Positivity of `xiEndCLM`. -/
theorem xiEndCLM_nonneg {J : Type*} {l : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hl : ∀ j : J, 0 < l j) (hl_bdd : BddAbove (Set.range l))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β) (lam : ℝ)
    {g : JunctionSpace J vmin vmax} (hg : 0 ≤ g) :
    0 ≤ xiEndCLM hvmin hl hl_bdd hcoeff lam g := by
  rw [lp.nonneg_iff] at hg ⊢
  intro j; rw [← Lp.coeFn_nonneg]
  filter_upwards [xiEndCLM_coeFn hvmin hl hl_bdd hcoeff lam g j,
    (Lp.coeFn_nonneg (g j)).mpr (hg j)] with v hv_eq hgv
  rw [hv_eq, Pi.zero_apply]
  exact mul_nonneg (Real.exp_nonneg _) hgv

/-- Positivity of `routingXiCLM` when `0 ≤ M i j`. -/
theorem routingXiCLM_nonneg {J : Type*} {l : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hl : ∀ j : J, 0 < l j) (hl_bdd : BddAbove (Set.range l))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (hM_pos : ∀ i j : J, 0 ≤ M i j) (lam : ℝ)
    {g : JunctionSpace J vmin vmax} (hg : 0 ≤ g) :
    0 ≤ routingXiCLM hvmin hl hl_bdd hcoeff hM lam g := by
  rw [routingXiCLM_apply]
  exact routingCLM_nonneg hM hM_pos (xiEndCLM_nonneg hvmin hl hl_bdd hcoeff lam hg)

/-- Positivity of `delayExpCLM` under `IsPositiveStieltjesFamily`. -/
theorem delayExpCLM_nonneg {J : Type*} {r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax) (hr : ∀ j : J, 0 < r j)
    (hr_bdd : BddAbove (Set.range r))
    {β : J → ℝ × ℝ → ℝ} (hβ : ∀ j : J, MemLp (β j) ⊤ (velocityPairMeasure vmin vmax))
    (hβ_nn : ∀ j : J, ∀ᵐ p ∂(velocityPairMeasure vmin vmax), 0 ≤ β j p)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η)
    (hη_pos : IsPositiveStieltjesFamily η r)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    (lam : ℝ) {h : JunctionSpace J vmin vmax} (hh : 0 ≤ h) :
    0 ≤ delayExpCLM hvmin hv hr hr_bdd hβ hβ_bdd hη hvar_bdd lam h := by
  rw [lp.nonneg_iff] at hh ⊢
  intro j
  rw [delayExpCLM_apply, stieltjesExpCLM_def]
  exact invVelCLM_nonneg hvmin hv
    (integral_smul_delayVectorMeasure_nonneg (fun k ↦ (hr k).le) hη.bv hη_pos j
      measurableSet_Icc ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc)
      (fun _ _ ↦ Real.exp_nonneg _) (fluxScatterCLM_nonneg hvmin hv hβ hβ_nn j (hh j)))

/-- Positivity of `dirichletNetworkCLM`. -/
theorem dirichletNetworkCLM_nonneg {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hl : ∀ j : J, 0 ≤ l j) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 ≤ r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β) (lam : ℝ)
    {y : NetworkBoundarySpace J vmin vmax} (hy : 0 ≤ y) :
    0 ≤ dirichletNetworkCLM hvmin hl hl_bdd hr hr_bdd hcoeff lam y := by
  rw [dirichletNetworkCLM_apply, toLp_prod_nonneg_iff]
  exact ⟨XiCLM_nonneg hvmin hl hl_bdd hcoeff lam hy.1, expLiftCLM_nonneg hr hr_bdd lam hy.2⟩

/-- Positivity of `boundaryFeedbackCLM` when $d\eta_j \ge 0$ and $M_{ij} \ge 0$. -/
theorem boundaryFeedbackCLM_nonneg {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η)
    (hη_pos : IsPositiveStieltjesFamily η r)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (hM_pos : ∀ i j : J, 0 ≤ M i j) (lam : ℝ)
    {y : NetworkBoundarySpace J vmin vmax} (hy : 0 ≤ y) :
    0 ≤ boundaryFeedbackCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM lam y := by
  rw [boundaryFeedbackCLM_apply]
  exact blockAntiDiag_nonneg
    (fun _ hh ↦ delayExpCLM_nonneg hvmin hv hr hr_bdd hcoeff.β_memLp_top hcoeff.β_nonneg
      hβ_bdd hη hη_pos hvar_bdd lam hh)
    (fun _ hg ↦ routingXiCLM_nonneg hvmin hl hl_bdd hcoeff hM hM_pos lam hg) hy

private lemma continuousOn_nonneg_of_ae_Ioo {a b : ℝ} (hab : a < b) {F : ℝ → ℝ}
    (hcont : ContinuousOn F (Set.Icc a b))
    (hae : ∀ᵐ x ∂(volume.restrict (Set.Ioo a b)), 0 ≤ F x) :
    ∀ x ∈ Set.Icc a b, 0 ≤ F x := by
  have hIoo_nn : ∀ x ∈ Set.Ioo a b, 0 ≤ F x := by
    by_contra hnot
    push Not at hnot
    obtain ⟨x₀, hx₀_in, hx₀_neg⟩ := hnot
    obtain ⟨V, hV_open, hFV⟩ := continuousOn_iff'.mp (hcont.mono Ioo_subset_Icc_self)
      (Set.Iio (0 : ℝ)) isOpen_Iio
    let U : Set ℝ := V ∩ Set.Ioo a b
    have hU_open : IsOpen U := hV_open.inter isOpen_Ioo
    have hx₀_U : x₀ ∈ U := by
      have : x₀ ∈ F ⁻¹' Set.Iio 0 ∩ Set.Ioo a b := ⟨hx₀_neg, hx₀_in⟩
      rwa [hFV] at this
    have hU_null : volume U = 0 := by
      have hsub : U ⊆ {x ∈ Set.Ioo a b | ¬ 0 ≤ F x} := fun x hx ↦ by
        have hx' : x ∈ F ⁻¹' Set.Iio 0 ∩ Set.Ioo a b := by rwa [hFV]
        exact ⟨hx'.2, not_le.mpr hx'.1⟩
      have h0 : volume {x ∈ Set.Ioo a b | ¬ 0 ≤ F x} = 0 := by
        have hae' : ∀ᵐ x ∂volume, x ∈ Set.Ioo a b → 0 ≤ F x :=
          (ae_restrict_iff' isOpen_Ioo.measurableSet).mp hae
        exact measure_mono_null (fun x hx ↦ fun h ↦ hx.2 (h hx.1)) hae'
      exact measure_mono_null hsub h0
    exact Set.notMem_empty x₀ ((hU_open.measure_eq_zero_iff volume).mp hU_null ▸ hx₀_U)
  intro x hx
  have hx_cl : x ∈ closure (Set.Ioo a b) := by rwa [closure_Ioo hab.ne]
  obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hx_cl
  have hFu_lim : Tendsto (fun n ↦ F (u n)) atTop (𝓝 (F x)) :=
    (hcont x hx).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hu_lim, Eventually.of_forall fun n ↦ Ioo_subset_Icc_self (hu_mem n)⟩)
  exact ge_of_tendsto hFu_lim (Eventually.of_forall fun n ↦ hIoo_nn (u n) (hu_mem n))

/-- Positivity of `edgeTraceZero` and `edgeTraceEnd` on nonnegative elements of `EdgeACDomain`. -/
theorem edgeTraceZero_and_edgeTraceEnd_nonneg {J : Type*} {l : J → ℝ} {vmin vmax : ℝ}
    (hl : ∀ j : J, 0 < l j) {f : EdgeACDomain J l vmin vmax}
    (hf : 0 ≤ (f : EdgeSpace J l vmin vmax)) :
    0 ≤ edgeTraceZero hl f ∧ 0 ≤ edgeTraceEnd hl f := by
  have hf_j := (lp.nonneg_iff).mp hf
  have hj_both : ∀ j : J, 0 ≤ edgeTraceZero hl f j ∧ 0 ≤ edgeTraceEnd hl f j := fun j ↦ by
    have hf_slice : ∀ᵐ v ∂(velocityMeasure vmin vmax),
        ∀ᵐ x ∂(volume.restrict (Set.Ioo 0 (l j))), 0 ≤ (f : EdgeSpace J l vmin vmax) j (x, v) :=
      Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
        ((Lp.coeFn_nonneg ((f : EdgeSpace J l vmin vmax) j)).mpr (hf_j j)))
    have hrep_slice : ∀ᵐ v ∂(velocityMeasure vmin vmax),
        ∀ᵐ x ∂(volume.restrict (Set.Ioo 0 (l j))),
          (f : EdgeSpace J l vmin vmax) j (x, v) =
            edgeTraceZero hl f j v + ∫ y in Set.Ioc 0 x, edgeDeriv hl f j (y, v) :=
      Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
        (isEdgeACRep_edgeTraceZero_edgeDeriv hl f j))
    have hboth : ∀ᵐ v ∂(velocityMeasure vmin vmax),
        0 ≤ edgeTraceZero hl f j v ∧ 0 ≤ edgeTraceEnd hl f j v := by
      filter_upwards [hf_slice, hrep_slice, edgeTraceEnd_coeFn hl f j,
        ae_velocity_integrable_slice (edgeDeriv hl f j)] with v hfv hrep hend hint
      let F : ℝ → ℝ := fun x ↦ edgeTraceZero hl f j v + ∫ y in (0 : ℝ)..x, edgeDeriv hl f j (y, v)
      have hint_iv : IntervalIntegrable (fun y ↦ edgeDeriv hl f j (y, v)) volume 0 (l j) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (hl j).le).mpr hint
      have hF_cont : ContinuousOn F (Set.Icc 0 (l j)) :=
        continuousOn_const.add ((hint_iv.absolutelyContinuousOnInterval_intervalIntegral
          (c := 0) (by rw [uIcc_of_le (hl j).le]; exact ⟨le_rfl, (hl j).le⟩)).continuousOn.mono
          (by rw [uIcc_of_le (hl j).le]))
      have hF_ae : ∀ᵐ x ∂(volume.restrict (Set.Ioo 0 (l j))), 0 ≤ F x := by
        filter_upwards [hfv, hrep, ae_restrict_mem isOpen_Ioo.measurableSet] with x hfx hrx hxin
        dsimp only [F]
        rw [intervalIntegral.integral_of_le hxin.1.le, ← hrx]
        exact hfx
      have hF_nn := continuousOn_nonneg_of_ae_Ioo (hl j) hF_cont hF_ae
      have h0 : 0 ≤ edgeTraceZero hl f j v := by
        simpa [F] using hF_nn 0 ⟨le_rfl, (hl j).le⟩
      have hl_end : 0 ≤ edgeTraceEnd hl f j v := by
        rw [hend]
        simpa [F, intervalIntegral.integral_of_le (hl j).le] using hF_nn (l j) ⟨(hl j).le, le_rfl⟩
      exact ⟨h0, hl_end⟩
    exact ⟨(Lp.coeFn_nonneg _).mp (hboth.mono fun _ h ↦ h.1),
      (Lp.coeFn_nonneg _).mp (hboth.mono fun _ h ↦ h.2)⟩
  exact ⟨(lp.nonneg_iff).mpr fun j ↦ (hj_both j).1, (lp.nonneg_iff).mpr fun j ↦ (hj_both j).2⟩

/-- Positivity of `historyContinuousRep` on `[-r j, 0]` for nonnegative `φ ∈ HistoryACDomain`. -/
theorem historyContinuousRep_nonneg_of_mem_Icc {J : Type*} {r : J → ℝ} {vmin vmax : ℝ}
    (hr : ∀ j : J, 0 < r j) {φ : HistoryACDomain J r vmin vmax}
    (hφ : 0 ≤ (φ : HistorySpace J r vmin vmax)) (j : J) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (-(r j)) 0) :
    0 ≤ historyContinuousRep hr φ j θ := by
  have hφ_j := (lp.nonneg_iff).mp hφ j
  have hφ_slice : ∀ᵐ v ∂(velocityMeasure vmin vmax),
      ∀ᵐ σ ∂(volume.restrict (Set.Ioo (-(r j)) 0)),
        0 ≤ (φ : HistorySpace J r vmin vmax) j (σ, v) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
      ((Lp.coeFn_nonneg ((φ : HistorySpace J r vmin vmax) j)).mpr hφ_j))
  have hrep_slice : ∀ᵐ v ∂(velocityMeasure vmin vmax),
      ∀ᵐ σ ∂(volume.restrict (Set.Ioo (-(r j)) 0)),
        (φ : HistorySpace J r vmin vmax) j (σ, v) =
          historyTraceZero hr φ j v - ∫ s in Set.Ioc σ 0, historyDeriv hr φ j (s, v) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
      (isHistoryACRep_historyTraceZero_historyDeriv hr φ j))
  rw [← Lp.coeFn_nonneg]
  filter_upwards [hφ_slice, hrep_slice, historyContinuousRep_coeFn_of_mem_Icc hr φ j hθ,
    ae_velocity_integrable_slice (historyDeriv hr φ j)] with v hφv hrep hc hint
  rw [hc, Pi.zero_apply]
  have hneg : -(r j) < 0 := neg_lt_zero.mpr (hr j)
  let F : ℝ → ℝ := fun s ↦ historyTraceZero hr φ j v +
    ∫ y in (0 : ℝ)..s, historyDeriv hr φ j (y, v)
  have hint_iv : IntervalIntegrable (fun y ↦ historyDeriv hr φ j (y, v)) volume (-(r j)) 0 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hneg.le).mpr hint
  have hF_cont : ContinuousOn F (Set.Icc (-(r j)) 0) :=
    continuousOn_const.add ((hint_iv.absolutelyContinuousOnInterval_intervalIntegral
      (c := 0) (by rw [uIcc_of_le hneg.le]; exact ⟨hneg.le, le_rfl⟩)).continuousOn.mono
      (by rw [uIcc_of_le hneg.le]))
  have hF_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioo (-(r j)) 0)), 0 ≤ F s := by
    filter_upwards [hφv, hrep, ae_restrict_mem isOpen_Ioo.measurableSet] with s hφs hrs hsin
    dsimp only [F]
    rw [intervalIntegral.integral_symm s 0, intervalIntegral.integral_of_le hsin.2.le,
      ← sub_eq_add_neg, ← hrs]
    exact hφs
  have hF_θ := continuousOn_nonneg_of_ae_Ioo hneg hF_cont hF_ae θ hθ
  dsimp only [F] at hF_θ
  rwa [intervalIntegral.integral_symm θ 0, intervalIntegral.integral_of_le hθ.2,
    ← sub_eq_add_neg] at hF_θ

private lemma opNorm_flip_id_le_one (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    let LV := V →L[ℝ] V
    let : NormedAddCommGroup LV := inferInstance
    let : NormedSpace ℝ LV := inferInstance
    let F := LV →L[ℝ] V
    let : NormedAddCommGroup F := inferInstance
    let : NormedSpace ℝ F := inferInstance
    ‖(ContinuousLinearMap.id ℝ LV).flip‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by simp) fun T ↦ ?_
  simpa [mul_comm] using T.le_opNorm w

private lemma opNorm_lsmul_le_one (L : Type*) [NormedAddCommGroup L] [NormedSpace ℝ L] :
    ‖(lsmul ℝ ℝ : ℝ →L[ℝ] L →L[ℝ] L)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by simp) fun T ↦ by
    simp [norm_smul]

private lemma norm_setIntegral_smul_exp_le {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    (μ : VectorMeasure ℝ L) [IsFiniteMeasure μ.variation] {a : ℝ} {lam : ℝ} (hlam : 0 ≤ lam) :
    ‖∫ᵛ θ in Set.Icc a 0, Real.exp (lam * θ) ∂•μ‖ ≤ μ.variation.real (Set.Icc a 0) := by
  have hBl : ‖(lsmul ℝ ℝ : ℝ →L[ℝ] L →L[ℝ] L)‖ ≤ 1 := opNorm_lsmul_le_one L
  refine (VectorMeasure.norm_setIntegral_le_of_norm_le_const (μ := μ) (B := lsmul ℝ ℝ)
    (s := Set.Icc a 0) (C := 1) fun θ hθ ↦ by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
      exact mul_nonpos_of_nonneg_of_nonpos hlam hθ.2).trans ?_
  calc 1 * ‖(lsmul ℝ ℝ : ℝ →L[ℝ] L →L[ℝ] L)‖ * μ.variation.real (Set.Icc a 0)
      ≤ 1 * 1 * μ.variation.real (Set.Icc a 0) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBl zero_le_one)
          ENNReal.toReal_nonneg
    _ = μ.variation.real (Set.Icc a 0) := by ring

private lemma vectorMeasure_setIntegral_nonneg_of_continuous {V L : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [Lattice V] [IsOrderedAddMonoid V] [HasSolidNorm V]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {a b : ℝ} (hab : a < b) (B : V →L[ℝ] L →L[ℝ] V) (hB_norm : ‖B‖ ≤ 1)
    (μ : VectorMeasure ℝ L) (hfin : IsFiniteMeasure μ.variation)
    (hμ_nn : ∀ {s : Set ℝ}, MeasurableSet s → ∀ w : V, 0 ≤ w → 0 ≤ B w (μ s))
    {u : ℝ → V} (hu_cont : Continuous u) (hu_nn : ∀ θ ∈ Set.Icc a b, 0 ≤ u θ)
    (hu_int : μ.IntegrableOn u (Set.Icc a b)) :
    0 ≤ ∫ᵛ θ in Set.Icc a b, u θ ∂[B; μ] := by
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  let dyadPt : ℕ → ℕ → ℝ := fun n k ↦ a + (k : ℝ) * (b - a) / ((2 ^ n : ℕ) : ℝ)
  let dyadSet : ℕ → ℕ → Set ℝ := fun n k ↦ Set.Ioc (dyadPt n k) (dyadPt n (k + 1))
  let stepFun : ℕ → ℝ → V := fun n θ ↦
    ({a} : Set ℝ).indicator (fun _ ↦ u a) θ +
      ∑ k ∈ Finset.range (2 ^ n), (dyadSet n k).indicator (fun _ ↦ u (dyadPt n (k + 1))) θ
  have hdisj_dyad : ∀ n : ℕ, Set.Pairwise (Finset.range (2 ^ n) : Set ℕ)
      (Function.onFun Disjoint (dyadSet n)) :=
    fun n i _ k _ hne ↦ by
      have hn_pos : (0 : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by positivity
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine Set.Ioc_disjoint_Ioc_of_le ?_
        dsimp only [dyadPt]
        have hik : ((i + 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt hlt)
        exact add_le_add_right (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hik hba_pos.le) hn_pos) _
      · refine (Set.Ioc_disjoint_Ioc_of_le ?_).symm
        dsimp only [dyadPt]
        have hki : ((k + 1 : ℕ) : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt hgt)
        exact add_le_add_right (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hki hba_pos.le) hn_pos) _
  have hbunion_eq : ∀ n : ℕ, (⋃ k ∈ Finset.range (2 ^ n), dyadSet n k) = Set.Ioc a b :=
    fun n ↦ by
      have hn_pos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
      ext θ; simp only [mem_iUnion, Finset.mem_range, dyadSet, mem_Ioc]
      constructor
      · rintro ⟨k, hk, h1, h2⟩
        refine ⟨?_, ?_⟩
        · have hk0 : a ≤ dyadPt n k := by
            dsimp [dyadPt]
            have hdiv : 0 ≤ (k : ℝ) * (b - a) / ((2 ^ n : ℕ) : ℝ) :=
              div_nonneg (mul_nonneg (Nat.cast_nonneg k) hba_pos.le) hn_pos.le
            linarith
          exact hk0.trans_lt h1
        · have hk_hi : dyadPt n (k + 1) ≤ b := by
            dsimp [dyadPt]
            have : ((k + 1 : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := Nat.cast_le.mpr hk
            have hdiv : ((k + 1 : ℕ) : ℝ) * (b - a) / ((2 ^ n : ℕ) : ℝ) ≤ b - a := by
              rw [div_le_iff₀ hn_pos]; nlinarith [hba_pos]
            linarith
          exact h2.trans hk_hi
      · rintro ⟨h1, h2⟩
        let q : ℝ := (θ - a) * ((2 ^ n : ℕ) : ℝ) / (b - a)
        have hq_pos : 0 < q := div_pos (mul_pos (by linarith) hn_pos) hba_pos
        have hq_le : q ≤ ((2 ^ n : ℕ) : ℝ) := by
          dsimp [q]; rw [div_le_iff₀ hba_pos]; nlinarith [hba_pos]
        let k₀ : ℕ := Nat.ceil q - 1
        have hceil_pos : 1 ≤ Nat.ceil q := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hq_pos).ne'
        have hceil_le : Nat.ceil q ≤ 2 ^ n := Nat.ceil_le.mpr hq_le
        refine ⟨k₀, by omega, ?_, ?_⟩
        · dsimp [dyadPt]
          have hk_eq : (k₀ : ℝ) = (Nat.ceil q : ℝ) - (1 : ℕ) := Nat.cast_sub hceil_pos
          rw [Nat.cast_one] at hk_eq; rw [hk_eq]
          have hlt_q : (Nat.ceil q : ℝ) - 1 < q := by linarith [Nat.ceil_lt_add_one hq_pos.le]
          dsimp [q] at hlt_q
          rw [lt_div_iff₀ hba_pos] at hlt_q
          have hdiv_lt : ((Nat.ceil q : ℝ) - 1) * (b - a) / ((2 ^ n : ℕ) : ℝ) < θ - a := by
            rw [div_lt_iff₀ hn_pos]; linarith
          linarith
        · dsimp [dyadPt]
          rw [show k₀ + 1 = Nat.ceil q from Nat.sub_add_cancel hceil_pos]
          have hge_q : q ≤ (Nat.ceil q : ℝ) := Nat.le_ceil q
          dsimp [q] at hge_q
          rw [div_le_iff₀ hba_pos] at hge_q
          have hle_div : θ - a ≤ (Nat.ceil q : ℝ) * (b - a) / ((2 ^ n : ℕ) : ℝ) := by
            rw [le_div_iff₀ hn_pos]; linarith
          linarith
  have hstep_int_nn : ∀ n : ℕ,
      μ.IntegrableOn (stepFun n) (Set.Icc a b) ∧
      0 ≤ ∫ᵛ θ in Set.Icc a b, stepFun n θ ∂[B; μ] := fun n ↦ by
    have hsm : StronglyMeasurable (stepFun n) :=
      (stronglyMeasurable_const.indicator (measurableSet_singleton _)).add
        (Finset.stronglyMeasurable_fun_sum _ fun k _ ↦
          stronglyMeasurable_const.indicator measurableSet_Ioc)
    let M_n : ℝ := ‖u a‖ + ∑ k ∈ Finset.range (2 ^ n), ‖u (dyadPt n (k + 1))‖
    have hbdd_n : ∀ θ : ℝ, ‖stepFun n θ‖ ≤ M_n := fun θ ↦ by
      dsimp only [stepFun, M_n]
      refine (norm_add_le _ _).trans (add_le_add (norm_indicator_le_norm_self _ _) ?_)
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ norm_indicator_le_norm_self _ _)
    have hint_s : ∀ {s : Set ℝ}, MeasurableSet s → μ.IntegrableOn (stepFun n) s :=
      fun {s} hs ↦ by
        have : IsFiniteMeasure μ.variation := hfin
        rw [VectorMeasure.IntegrableOn, VectorMeasure.Integrable,
          VectorMeasure.variation_restrict hs]
        exact IntegrableOn.of_bound (measure_lt_top _ _) hsm.aestronglyMeasurable M_n
          (Eventually.of_forall hbdd_n)
    refine ⟨hint_s measurableSet_Icc, ?_⟩
    have hIcc_union : Set.Icc a b = {a} ∪ Set.Ioc a b := by
      ext θ; simp only [mem_Icc, mem_union, mem_singleton_iff, mem_Ioc]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.eq_or_lt.elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr ⟨h, h2⟩),
        fun h ↦ h.elim (fun h ↦ ⟨h.ge, h.trans_le hab.le⟩) (fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩)⟩
    have hdisj0 : Disjoint ({a} : Set ℝ) (Set.Ioc a b) :=
      disjoint_singleton_left.mpr fun h ↦ lt_irrefl _ h.1
    rw [hIcc_union, VectorMeasure.setIntegral_union hdisj0 (measurableSet_singleton _)
      measurableSet_Ioc (hint_s (measurableSet_singleton _)) (hint_s measurableSet_Ioc)]
    have h_sing : (∫ᵛ θ in ({a} : Set ℝ), stepFun n θ ∂[B; μ]) = B (u a) (μ {a}) := by
      have hcongr : EqOn (stepFun n) (fun _ ↦ u a) ({a} : Set ℝ) := fun θ hθ ↦ by
        rw [mem_singleton_iff] at hθ; subst hθ
        dsimp only [stepFun]
        rw [Set.indicator_of_mem (mem_singleton _), Finset.sum_eq_zero fun k hk ↦
          Set.indicator_of_notMem (fun hmem ↦ by
            have := hbunion_eq n ▸ mem_biUnion hk hmem
            exact lt_irrefl _ this.1) _, add_zero]
      rw [VectorMeasure.setIntegral_congr_fun hcongr, VectorMeasure.setIntegral_const]
    have h_ioc : (∫ᵛ θ in Set.Ioc a b, stepFun n θ ∂[B; μ]) =
        ∑ k ∈ Finset.range (2 ^ n), B (u (dyadPt n (k + 1))) (μ (dyadSet n k)) := by
      rw [← hbunion_eq n, VectorMeasure.setIntegral_biUnion_finset (Finset.range (2 ^ n))
        (fun _ _ ↦ measurableSet_Ioc) (hdisj_dyad n) (fun _ _ ↦ hint_s measurableSet_Ioc)]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hcongr : EqOn (stepFun n) (fun _ ↦ u (dyadPt n (k + 1))) (dyadSet n k) :=
        fun θ hθ ↦ by
          have hθ_ioc : θ ∈ Set.Ioc a b := hbunion_eq n ▸ mem_biUnion hk hθ
          dsimp only [stepFun]
          rw [Set.indicator_of_notMem (fun h0 ↦ lt_irrefl _ (mem_singleton_iff.mp h0 ▸ hθ_ioc.1)),
            zero_add, Finset.sum_eq_single k]
          · exact Set.indicator_of_mem hθ _
          · intro m hm hne
            exact Set.indicator_of_notMem
              (fun hmθ ↦ Set.disjoint_left.mp (hdisj_dyad n hm hk hne) hmθ hθ) _
          · intro hnot; exact absurd hk hnot
      rw [VectorMeasure.setIntegral_congr_fun hcongr, VectorMeasure.setIntegral_const]
    rw [h_sing, h_ioc]
    have hpt_in : ∀ k ∈ Finset.range (2 ^ n), dyadPt n (k + 1) ∈ Set.Icc a b :=
      fun k hk ↦ by
        have hn_pos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
        refine ⟨?_, ?_⟩
        · dsimp [dyadPt]
          have : 0 ≤ ((k + 1 : ℕ) : ℝ) * (b - a) / ((2 ^ n : ℕ) : ℝ) :=
            div_nonneg (mul_nonneg (Nat.cast_nonneg _) hba_pos.le) hn_pos.le
          linarith
        · dsimp [dyadPt]
          have hk_le : ((k + 1 : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) :=
            Nat.cast_le.mpr (Finset.mem_range.mp hk)
          have hdiv : ((k + 1 : ℕ) : ℝ) * (b - a) / ((2 ^ n : ℕ) : ℝ) ≤ b - a := by
            rw [div_le_iff₀ hn_pos]; nlinarith [hba_pos]
          linarith
    exact add_nonneg
      (hμ_nn (measurableSet_singleton _) _ (hu_nn _ ⟨le_rfl, hab.le⟩))
      (Finset.sum_nonneg fun k hk ↦ hμ_nn measurableSet_Ioc _ (hu_nn _ (hpt_in k hk)))
  have htend : Tendsto (fun n ↦ ∫ᵛ θ in Set.Icc a b, stepFun n θ ∂[B; μ]) atTop
      (𝓝 (∫ᵛ θ in Set.Icc a b, u θ ∂[B; μ])) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hunif : UniformContinuousOn u (Set.Icc a b) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hu_cont.continuousOn
    let V_tot : ℝ := μ.variation.real (Set.Icc a b) + 1
    have hV_pos : 0 < V_tot := by dsimp [V_tot]; positivity
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / (2 * V_tot))
      (div_pos hε (by positivity))
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((b - a) / δ)
    refine ⟨N₀, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
    have hmesh : (b - a) / ((2 ^ n : ℕ) : ℝ) < δ := by
      rw [div_lt_iff₀ hn_pos]
      have h1 : b - a < (N₀ : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hN₀
      have h2 : (N₀ : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
        exact_mod_cast hn.trans (Nat.le_of_lt (Nat.lt_pow_self (by omega : 1 < 2)))
      nlinarith
    have hpt_err : ∀ θ ∈ Set.Icc a b, ‖stepFun n θ - u θ‖ ≤ ε / (2 * V_tot) :=
      fun θ hθ ↦ by
        rcases hθ.1.eq_or_lt with heq | hgt
        · subst heq
          have hval : stepFun n a = u a := by
            dsimp only [stepFun]
            rw [Set.indicator_of_mem (mem_singleton _), Finset.sum_eq_zero fun k hk ↦
              Set.indicator_of_notMem (fun hmem ↦ by
                have := hbunion_eq n ▸ mem_biUnion hk hmem
                exact lt_irrefl _ this.1) _, add_zero]
          rw [hval, sub_self, norm_zero]
          positivity
        · have hθ_ioc : θ ∈ ⋃ k ∈ Finset.range (2 ^ n), dyadSet n k := by
            rw [hbunion_eq n]; exact ⟨hgt, hθ.2⟩
          obtain ⟨k, hk, hkθ⟩ := mem_iUnion₂.mp hθ_ioc
          have hval : stepFun n θ = u (dyadPt n (k + 1)) := by
            dsimp only [stepFun]
            rw [Set.indicator_of_notMem (fun h0 ↦ ne_of_gt hgt (mem_singleton_iff.mp h0)),
              zero_add, Finset.sum_eq_single k]
            · exact Set.indicator_of_mem hkθ _
            · intro m hm hne
              exact Set.indicator_of_notMem
                (fun hmθ ↦ Set.disjoint_left.mp (hdisj_dyad n hm hk hne) hmθ hkθ) _
            · intro hnot; exact absurd hk hnot
          rw [hval]
          have hpt_in : dyadPt n (k + 1) ∈ Set.Icc a b := by
            refine ⟨?_, ?_⟩
            · dsimp [dyadPt]
              have : 0 ≤ ((k + 1 : ℕ) : ℝ) * (b - a) / ((2 ^ n : ℕ) : ℝ) :=
                div_nonneg (mul_nonneg (Nat.cast_nonneg _) hba_pos.le) hn_pos.le
              linarith
            · dsimp [dyadPt]
              have hk_le : ((k + 1 : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) :=
                Nat.cast_le.mpr (Finset.mem_range.mp hk)
              have hdiv : ((k + 1 : ℕ) : ℝ) * (b - a) / ((2 ^ n : ℕ) : ℝ) ≤ b - a := by
                rw [div_le_iff₀ hn_pos]; nlinarith [hba_pos]
              linarith
          have hdist : dist (dyadPt n (k + 1)) θ < δ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hkθ.2)]
            have hlen : dyadPt n (k + 1) - dyadPt n k = (b - a) / ((2 ^ n : ℕ) : ℝ) := by
              dsimp [dyadPt]; push_cast; ring
            linarith [hkθ.1]
          exact ((dist_eq_norm (u (dyadPt n (k + 1))) (u θ)).symm ▸
            (hδ (dyadPt n (k + 1)) hpt_in θ hθ hdist).le)
    rw [dist_eq_norm, ← VectorMeasure.integral_sub (hstep_int_nn n).1 hu_int]
    have hnorm_le := VectorMeasure.norm_setIntegral_le_of_norm_le_const (μ := μ) (B := B)
      (s := Set.Icc a b) (f := fun θ ↦ stepFun n θ - u θ) (C := ε / (2 * V_tot)) hpt_err
    calc ‖∫ᵛ θ in Set.Icc a b, (stepFun n θ - u θ) ∂[B; μ]‖
        ≤ (ε / (2 * V_tot)) * ‖B‖ * μ.variation.real (Set.Icc a b) := hnorm_le
      _ ≤ (ε / (2 * V_tot)) * 1 * V_tot := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hB_norm (by positivity))
            (by dsimp [V_tot]; linarith) ENNReal.toReal_nonneg (by positivity)
      _ = ε / 2 := by field_simp [hV_pos.ne']
      _ < ε := half_lt_self hε
  exact isClosed_nonneg.mem_of_tendsto htend (Eventually.of_forall fun n ↦ (hstep_int_nn n).2)

/-- Positivity of `delayOp` under `IsPositiveStieltjesFamily`. -/
theorem delayOp_nonneg {J : Type*} {r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax) (hr : ∀ j : J, 0 < r j)
    {β : J → ℝ × ℝ → ℝ} (hβ : ∀ j : J, MemLp (β j) ⊤ (velocityPairMeasure vmin vmax))
    (hβ_nn : ∀ j : J, ∀ᵐ p ∂(velocityPairMeasure vmin vmax), 0 ≤ β j p)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η)
    (hη_pos : IsPositiveStieltjesFamily η r)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {φ : HistoryACDomain J r vmin vmax}
    (hφ : 0 ≤ (φ : HistorySpace J r vmin vmax)) :
    0 ≤ delayOp hvmin hv hr hβ hβ_bdd hη hvar_bdd φ := by
  rw [lp.nonneg_iff]
  intro j
  rw [delayOp_apply]
  let LV := VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax
  let : NormedAddCommGroup LV := inferInstance
  let : NormedSpace ℝ LV := inferInstance
  let F := LV →L[ℝ] VelocitySpace vmin vmax
  let : NormedAddCommGroup F := inferInstance
  let : NormedSpace ℝ F := inferInstance
  let B : VelocitySpace vmin vmax →L[ℝ] F := (ContinuousLinearMap.id ℝ LV).flip
  have hB_norm : ‖B‖ ≤ 1 := opNorm_flip_id_le_one (VelocitySpace vmin vmax)
  exact invVelCLM_nonneg hvmin hv
    (vectorMeasure_setIntegral_nonneg_of_continuous (neg_lt_zero.mpr (hr j)) B hB_norm
      (delayVectorMeasure η r j)
      (instIsFiniteMeasureVariationDelayVectorMeasure η r j)
      (fun hs _ hw ↦ delayVectorMeasure_apply_nonneg (fun k ↦ (hr k).le) hη.bv hη_pos j hs hw)
      ((fluxScatterCLM hvmin hv hβ j).continuous.comp (continuous_historyContinuousRep hr φ j))
      (fun θ hθ ↦ fluxScatterCLM_nonneg hvmin hv hβ hβ_nn j
        (historyContinuousRep_nonneg_of_mem_Icc hr hφ j hθ))
      (integrable_delayOp_path hvmin hv hr hβ η φ j).integrableOn)

/-- Positivity of `networkCouplingP` under `IsPositiveStieltjesFamily` and `0 ≤ M i j`. -/
theorem networkCouplingP_nonneg {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax) (hl : ∀ j : J, 0 < l j) (hr : ∀ j : J, 0 < r j)
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η)
    (hη_pos : IsPositiveStieltjesFamily η r)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (hM_pos : ∀ i j : J, 0 ≤ M i j)
    {ζ : (networkMaxOp hl hr hcoeff).domain}
    (hζ : 0 ≤ (ζ : NetworkStateSpace J l r vmin vmax)) :
    0 ≤ networkCouplingP hvmin hv hl hr hcoeff hβ_bdd hη hvar_bdd hM ζ := by
  rw [networkCouplingP_apply, toLp_prod_nonneg_iff, routingTraceF_apply]
  exact ⟨delayOp_nonneg hvmin hv hr hcoeff.β_memLp_top hcoeff.β_nonneg hβ_bdd hη hη_pos
      hvar_bdd hζ.2,
    routingCLM_nonneg hM hM_pos (edgeTraceZero_and_edgeTraceEnd_nonneg hl hζ.1).2⟩

/-! ### 2. Large-$\lambda$ Operator Norm Estimates and Invertibility of $I - P D_\lambda$ -/

private lemma integral_lam_exp_Ioc_le {a : ℝ} (ha : a ≤ 0) {lam : ℝ} (hlam : 0 < lam) :
    (∫ θ in Set.Ioc a 0, Real.exp (lam * θ)) ≤ 1 / lam := by
  rw [← intervalIntegral.integral_of_le ha]
  have hd : ∀ θ ∈ Set.uIcc a 0,
      HasDerivAt (fun s : ℝ ↦ Real.exp (lam * s) / lam) (Real.exp (lam * θ)) θ := fun θ _ ↦ by
    have h1 := (((hasDerivAt_id θ).const_mul lam).exp).div_const lam
    convert h1 using 1 <;> simp [hlam.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) a 0), mul_zero, Real.exp_zero]
  have : 0 ≤ Real.exp (lam * a) / lam := div_nonneg (Real.exp_nonneg _) hlam.le
  linarith

/-- Exponential transit decay bound on `xiEndCLM` for `0 ≤ lam`. -/
theorem norm_xiEndCLM_le_of_nonneg {J : Type*} {l : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hl : ∀ j : J, 0 < l j)
    (hl_bdd : BddAbove (Set.range l))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    let γ₁ := Classical.choose hcoeff.q_bounded
    let γ₂ := Classical.choose (Classical.choose_spec hcoeff.q_bounded)
    ‖xiEndCLM hvmin hl hl_bdd hcoeff lam‖ ≤
      Real.exp (max |γ₁| |γ₂| * max 0 (lSup l) / vmin - lam * lInf l / vmax) := by
  let γ₁ := Classical.choose hcoeff.q_bounded
  let γ₂ := Classical.choose (Classical.choose_spec hcoeff.q_bounded)
  let γbar : ℝ := max |γ₁| |γ₂|
  let B_exp : ℝ := Real.exp (γbar * max 0 (lSup l) / vmin - lam * lInf l / vmax)
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_nonneg _) fun g ↦ ?_
  have hg_sum : HasSum (fun j : J ↦ ‖g j‖) ‖g‖ := by
    simpa [ENNReal.toReal_one] using lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal) g
  have hxi_sum : HasSum (fun j : J ↦ ‖xiEndCLM hvmin hl hl_bdd hcoeff lam g j‖)
      ‖xiEndCLM hvmin hl hl_bdd hcoeff lam g‖ := by
    simpa [ENNReal.toReal_one] using lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal)
      (xiEndCLM hvmin hl hl_bdd hcoeff lam g)
  refine hasSum_le_of_le hxi_sum (hg_sum.mul_left B_exp) fun j ↦ ?_
  have hγ_ae := Classical.choose_spec (Classical.choose_spec hcoeff.q_bounded) j
  have hqv : ∀ᵐ v ∂(velocityMeasure vmin vmax),
      ∀ᵐ y ∂(volume.restrict (Set.Ioo 0 (l j))), γ₁ ≤ q j (y, v) ∧ q j (y, v) ≤ γ₂ :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hγ_ae)
  have hq_int : Integrable (fun p : ℝ × ℝ ↦ (lam + q j p) / p.2) (edgeMeasure (l j) vmin vmax) :=
    (integrable_const ((|lam| + γbar) / vmin)).mono'
      (damping_rate_meas_and_bdd hvmin hcoeff lam j).1
      ((damping_rate_meas_and_bdd hvmin hcoeff lam j).2.mono fun _ hp ↦ by
        rwa [Real.norm_eq_abs])
  have hkernel_ae : ∀ᵐ v ∂(velocityMeasure vmin vmax),
      Real.exp (-∫ y in Set.Ioc 0 (l j), (lam + q j (y, v)) / v) ≤ B_exp := by
    filter_upwards [hqv, hq_int.prod_left_ae, ae_restrict_mem measurableSet_Icc]
      with v hq hv_int hv_in
    have hv_pos : 0 < v := hvmin.trans_le hv_in.1
    have hv_int_ioc : IntegrableOn (fun y ↦ (lam + q j (y, v)) / v) (Set.Ioc 0 (l j)) volume := by
      rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact hv_int
    refine Real.exp_le_exp.mpr ?_
    have hlb_ae : ∀ᵐ y ∂(volume.restrict (Set.Ioc 0 (l j))),
        (lam - γbar) / v ≤ (lam + q j (y, v)) / v := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      refine hq.mono fun y hy ↦ div_le_div_of_nonneg_right ?_ hv_pos.le
      have : -γbar ≤ γ₁ := by
        linarith [le_abs_self (-γ₁), abs_neg γ₁, le_max_left |γ₁| |γ₂|]
      linarith [hy.1]
    have hlb_int : (lam - γbar) / v * l j ≤ ∫ y in Set.Ioc 0 (l j), (lam + q j (y, v)) / v := by
      have hconst : (∫ _ in Set.Ioc 0 (l j), (lam - γbar) / v) = (lam - γbar) / v * l j := by
        rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal (hl j).le, smul_eq_mul, mul_comm]
      rw [← hconst]
      exact integral_mono_ae (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hv_int_ioc hlb_ae
    have h1 : -∫ y in Set.Ioc 0 (l j), (lam + q j (y, v)) / v ≤ (γbar - lam) / v * l j := by
      rw [show (γbar - lam) / v * l j = -((lam - γbar) / v * l j) by ring]
      linarith
    have hsplit : (γbar - lam) / v * l j = γbar * l j / v - lam * l j / v := by ring
    have hγbar_nn : 0 ≤ γbar := le_max_of_le_left (abs_nonneg _)
    have hterm1 : γbar * l j / v ≤ γbar * max 0 (lSup l) / vmin := by
      have hlj_le : l j ≤ max 0 (lSup l) := (le_lSup hl_bdd j).trans (le_max_right _ _)
      exact div_le_div₀ (mul_nonneg hγbar_nn (le_max_left _ _))
        (mul_le_mul_of_nonneg_left hlj_le hγbar_nn) hvmin hv_in.1
    have hterm2 : lam * lInf l / vmax ≤ lam * l j / v := by
      have hl_inf_le : lInf l ≤ l j := lInf_le (fun k ↦ (hl k).le) j
      have hl_inf_nn : 0 ≤ lInf l := by
        rw [lInf_def]; exact Real.iInf_nonneg fun k ↦ (hl k).le
      exact div_le_div₀ (mul_nonneg hlam (hl j).le)
        (mul_le_mul_of_nonneg_left hl_inf_le hlam) hv_pos hv_in.2
    linarith
  have hnorm_eq : ‖xiEndCLM hvmin hl hl_bdd hcoeff lam g j‖ =
      ∫ v, ‖Real.exp (-∫ y in Set.Ioc 0 (l j), (lam + q j (y, v)) / v) * g j v‖
        ∂(velocityMeasure vmin vmax) := by
    rw [Lp.norm_def,
      eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
      ← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
    exact integral_congr_ae ((xiEndCLM_coeFn hvmin hl hl_bdd hcoeff lam g j).mono
      fun v hv_eq ↦ congrArg norm hv_eq)
  rw [hnorm_eq]
  have hint_rhs : Integrable (fun v ↦ B_exp * ‖g j v‖) (velocityMeasure vmin vmax) :=
    (L1.integrable_coeFn (g j)).norm.const_mul B_exp
  have hint_lhs : Integrable (fun v ↦
      ‖Real.exp (-∫ y in Set.Ioc 0 (l j), (lam + q j (y, v)) / v) * g j v‖)
      (velocityMeasure vmin vmax) :=
    (L1.integrable_coeFn (xiEndCLM hvmin hl hl_bdd hcoeff lam g j)).norm.congr
      ((xiEndCLM_coeFn hvmin hl hl_bdd hcoeff lam g j).mono fun v hv_eq ↦ congrArg norm hv_eq)
  calc ∫ v, ‖Real.exp (-∫ y in Set.Ioc 0 (l j), (lam + q j (y, v)) / v) * g j v‖
          ∂(velocityMeasure vmin vmax)
      ≤ ∫ v, B_exp * ‖g j v‖ ∂(velocityMeasure vmin vmax) := by
        refine integral_mono_ae hint_lhs hint_rhs (hkernel_ae.mono fun v hv_le ↦ ?_)
        dsimp only
        rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact mul_le_mul_of_nonneg_right hv_le (norm_nonneg _)
    _ = B_exp * ‖g j‖ := by
        rw [integral_const_mul,
          integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable (g j)),
          ← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable (g j)), ← Lp.norm_def]

/-- Exponential transit decay bound on `routingXiCLM` for `0 ≤ lam`. -/
theorem norm_routingXiCLM_le_of_nonneg {J : Type*} {l : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hl : ∀ j : J, 0 < l j)
    (hl_bdd : BddAbove (Set.range l))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) {lam : ℝ} (hlam : 0 ≤ lam) :
    let γ₁ := Classical.choose hcoeff.q_bounded
    let γ₂ := Classical.choose (Classical.choose_spec hcoeff.q_bounded)
    ‖routingXiCLM hvmin hl hl_bdd hcoeff hM lam‖ ≤
      colNormSup M *
        Real.exp (max |γ₁| |γ₂| * max 0 (lSup l) / vmin - lam * lInf l / vmax) := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (colNormSup_nonneg M hM) (Real.exp_nonneg _)) fun g ↦ ?_
  rw [routingXiCLM_apply]
  have h1 := ((routingCLM vmin vmax M hM).le_opNorm
    (xiEndCLM hvmin hl hl_bdd hcoeff lam g)).trans
    (mul_le_mul_of_nonneg_right (norm_routingCLM_le vmin vmax M hM) (norm_nonneg _))
  have h2 := ((xiEndCLM hvmin hl hl_bdd hcoeff lam).le_opNorm g).trans
    (mul_le_mul_of_nonneg_right (norm_xiEndCLM_le_of_nonneg hvmin hl hl_bdd hcoeff hlam)
      (norm_nonneg g))
  calc ‖routingCLM vmin vmax M hM (xiEndCLM hvmin hl hl_bdd hcoeff lam g)‖
      ≤ colNormSup M * ‖xiEndCLM hvmin hl hl_bdd hcoeff lam g‖ := h1
    _ ≤ colNormSup M *
          (Real.exp (max |Classical.choose hcoeff.q_bounded|
            |Classical.choose (Classical.choose_spec hcoeff.q_bounded)| *
              max 0 (lSup l) / vmin - lam * lInf l / vmax) * ‖g‖) :=
        mul_le_mul_of_nonneg_left h2 (colNormSup_nonneg M hM)
    _ = _ := by ring

/-- Under `0 < lInf l`, `‖routingXiCLM ... lam‖ → 0` as `lam → +∞`. -/
theorem tendsto_norm_routingXiCLM_zero {J : Type*} {l : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax) (hl : ∀ j : J, 0 < l j)
    (hl_inf : 0 < lInf l) (hl_bdd : BddAbove (Set.range l))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) :
    Tendsto (fun lam : ℝ ↦ ‖routingXiCLM hvmin hl hl_bdd hcoeff hM lam‖) atTop (𝓝 0) := by
  let γ₁ := Classical.choose hcoeff.q_bounded
  let γ₂ := Classical.choose (Classical.choose_spec hcoeff.q_bounded)
  let c₀ : ℝ := max |γ₁| |γ₂| * max 0 (lSup l) / vmin
  let rate : ℝ := lInf l / vmax
  have hrate_pos : 0 < rate := div_pos hl_inf (hvmin.trans_le hv)
  have hlim_exp : Tendsto
      (fun lam : ℝ ↦ colNormSup M * (Real.exp c₀ * Real.exp (-(rate * lam))))
      atTop (𝓝 0) := by
    have h0 := tendsto_const_nhds (x := colNormSup M) |>.mul
      (tendsto_const_nhds (x := Real.exp c₀) |>.mul
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hrate_pos)))
    simpa only [mul_zero, Function.comp_def, id_eq] using h0
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim_exp
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with lam hlam
  refine (norm_routingXiCLM_le_of_nonneg hvmin hl hl_bdd hcoeff hM hlam).trans_eq ?_
  rw [sub_eq_add_neg, Real.exp_add]
  dsimp only [c₀, rate]
  rw [show lam * lInf l / vmax = lInf l / vmax * lam by ring]

private lemma norm_stieltjesExpCLM_le_of_nonneg {J : Type*} {r : J → ℝ} {vmin vmax : ℝ}
    (hr : ∀ j : J, 0 < r j)
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    (j : J) {lam : ℝ} (hlam : 0 ≤ lam) :
    ‖stieltjesExpCLM η r j lam‖ ≤ varSup η r := by
  let L := VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax
  let : NormedAddCommGroup L := inferInstance
  let : NormedSpace ℝ L := inferInstance
  have : IsFiniteMeasure (delayVectorMeasure η r j).variation :=
    instIsFiniteMeasureVariationDelayVectorMeasure η r j
  have hvar_j : (delayVectorMeasure η r j).variation.real (Set.Icc (-(r j)) 0) ≤ varSup η r :=
    ((ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))).trans
      (ENNReal.toReal_mono (hη.bv j)
        (variation_delayVectorMeasure_univ_le (hr j).le (hη.bv j)))).trans
      (le_varSup hvar_bdd j)
  rw [stieltjesExpCLM_def]
  exact (norm_setIntegral_smul_exp_le (L := L) (delayVectorMeasure η r j) hlam).trans hvar_j

/-- $\lambda$-uniform operator norm bound on `delayExpCLM` for `0 ≤ lam`. -/
theorem norm_delayExpCLM_le_of_nonneg {J : Type*} {r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax) (hr : ∀ j : J, 0 < r j)
    {β : J → ℝ × ℝ → ℝ} (hβ : ∀ j : J, MemLp (β j) ⊤ (velocityPairMeasure vmin vmax))
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    (hr_bdd : BddAbove (Set.range r)) {lam : ℝ} (hlam : 0 ≤ lam) :
    ‖delayExpCLM hvmin hv hr hr_bdd hβ hβ_bdd hη hvar_bdd lam‖ ≤
      max 0 (varSup η r * (betaSup vmin vmax β * vmax * ((vmax - vmin) / vmin))) := by
  let C_del : ℝ := max 0 (varSup η r * (betaSup vmin vmax β * vmax * ((vmax - vmin) / vmin)))
  refine ContinuousLinearMap.opNorm_le_bound _ (le_max_left _ _) fun h ↦ ?_
  have hh_sum : HasSum (fun j : J ↦ ‖h j‖) ‖h‖ := by
    simpa [ENNReal.toReal_one] using lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal) h
  have hd_sum : HasSum
      (fun j : J ↦ ‖delayExpCLM hvmin hv hr hr_bdd hβ hβ_bdd hη hvar_bdd lam h j‖)
      ‖delayExpCLM hvmin hv hr hr_bdd hβ hβ_bdd hη hvar_bdd lam h‖ := by
    simpa [ENNReal.toReal_one] using lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal)
      (delayExpCLM hvmin hv hr hr_bdd hβ hβ_bdd hη hvar_bdd lam h)
  refine hasSum_le_of_le hd_sum (hh_sum.mul_left C_del) fun j ↦ ?_
  rw [delayExpCLM_apply]
  have hst := norm_stieltjesExpCLM_le_of_nonneg hr hη hvar_bdd j hlam
  have hvar_nn : 0 ≤ varSup η r := le_trans ENNReal.toReal_nonneg (le_varSup hvar_bdd j)
  have hmid :
      ‖stieltjesExpCLM η r j lam (fluxScatterCLM hvmin hv hβ j (h j))‖ ≤
        varSup η r * ((betaSup vmin vmax β * vmax * (vmax - vmin)) * ‖h j‖) :=
    ((stieltjesExpCLM η r j lam).le_opNorm _).trans
      (mul_le_mul hst
        (((fluxScatterCLM hvmin hv hβ j).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (norm_fluxScatterCLM_le hvmin hv hβ hβ_bdd j)
            (norm_nonneg _)))
        (norm_nonneg _) hvar_nn)
  calc ‖invVelCLM hvmin hv (stieltjesExpCLM η r j lam (fluxScatterCLM hvmin hv hβ j (h j)))‖
      ≤ ‖invVelCLM hvmin hv‖ *
          ‖stieltjesExpCLM η r j lam (fluxScatterCLM hvmin hv hβ j (h j))‖ :=
        (invVelCLM hvmin hv).le_opNorm _
    _ ≤ vmin⁻¹ * (varSup η r * ((betaSup vmin vmax β * vmax * (vmax - vmin)) * ‖h j‖)) :=
        mul_le_mul (norm_invVelCLM_le hvmin hv) hmid (norm_nonneg _) (inv_nonneg.mpr hvmin.le)
    _ = (varSup η r * (betaSup vmin vmax β * vmax * ((vmax - vmin) / vmin))) * ‖h j‖ := by ring
    _ ≤ C_del * ‖h j‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

/-- Square-norm decay of `boundaryFeedbackCLM` for large `lam`: `‖(P D_lam)^2‖ → 0`. -/
theorem norm_boundaryFeedbackCLM_sq_le {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) {lam : ℝ} (hlam : 0 ≤ lam) :
    ‖boundaryFeedbackCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM lam ^ 2‖ ≤
      max 0 (varSup η r * (betaSup vmin vmax β * vmax * ((vmax - vmin) / vmin))) *
        ‖routingXiCLM hvmin hl hl_bdd hcoeff hM lam‖ := by
  let B₁ := delayExpCLM hvmin hv hr hr_bdd hcoeff.β_memLp_top hβ_bdd hη hvar_bdd lam
  let B₂ := routingXiCLM hvmin hl hl_bdd hcoeff hM lam
  have hsq : ∀ y : NetworkBoundarySpace J vmin vmax,
      (boundaryFeedbackCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM lam ^ 2) y =
        WithLp.toLp 1 (B₁ (B₂ y.fst), B₂ (B₁ y.snd)) := fun y ↦ by
    rw [sq, mul_apply_eq_comp, boundaryFeedbackCLM_apply, blockAntiDiag_apply,
      boundaryFeedbackCLM_apply, blockAntiDiag_apply]
    rfl
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (le_max_left _ _) (norm_nonneg _)) fun y ↦ ?_
  rw [hsq y, norm_toLp_one_prod]
  have hB₁_le := norm_delayExpCLM_le_of_nonneg hvmin hv hr hcoeff.β_memLp_top hβ_bdd hη hvar_bdd
    hr_bdd hlam
  let C_del := max 0 (varSup η r * (betaSup vmin vmax β * vmax * ((vmax - vmin) / vmin)))
  have h1 : ‖B₁ (B₂ y.fst)‖ ≤ C_del * ‖B₂‖ * ‖y.fst‖ :=
    (B₁.le_opNorm _).trans <|
      (mul_le_mul_of_nonneg_right hB₁_le (norm_nonneg _)).trans <|
        (mul_le_mul_of_nonneg_left (B₂.le_opNorm _) (le_max_left _ _)).trans_eq (by ring)
  have h2 : ‖B₂ (B₁ y.snd)‖ ≤ C_del * ‖B₂‖ * ‖y.snd‖ :=
    (B₂.le_opNorm _).trans <|
      (mul_le_mul_of_nonneg_left ((B₁.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hB₁_le (norm_nonneg _))) (norm_nonneg _)).trans_eq (by ring)
  calc ‖B₁ (B₂ y.fst)‖ + ‖B₂ (B₁ y.snd)‖
      ≤ C_del * ‖B₂‖ * ‖y.fst‖ + C_del * ‖B₂‖ * ‖y.snd‖ := add_le_add h1 h2
    _ = C_del * ‖B₂‖ * (‖y.fst‖ + ‖y.snd‖) := by ring
    _ = C_del * ‖B₂‖ * ‖y‖ := by rw [WithLp.prod_norm_eq_of_L1]

/-- For sufficiently large `lam`, `‖(P D_lam)^2‖ ≤ 1 / 2`, `gelfandRadius (P D_lam) < 1`, and
`‖invOneSub (P D_lam)‖` is uniformly bounded. -/
theorem exists_gelfandRadius_boundaryFeedbackCLM_lt_one {J : Type*} {l r : J → ℝ}
    {vmin vmax : ℝ} (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_inf : 0 < lInf l) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) :
    ∃ (lam₁ C_inv : ℝ), 0 ≤ lam₁ ∧ 0 ≤ C_inv ∧ ∀ lam : ℝ, lam₁ ≤ lam →
      ‖boundaryFeedbackCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM lam ^ 2‖ ≤
        1 / 2 ∧
      gelfandRadius
        (boundaryFeedbackCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM lam) < 1 ∧
      ‖invOneSub
        (boundaryFeedbackCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM lam)‖ ≤
        C_inv := by
  let C_del : ℝ := max 0 (varSup η r * (betaSup vmin vmax β * vmax * ((vmax - vmin) / vmin)))
  have hC_del_nn : 0 ≤ C_del := le_max_left _ _
  have hlim := tendsto_norm_routingXiCLM_zero hvmin hv hl hl_inf hl_bdd hcoeff hM
  have hlim_prod : Tendsto (fun lam : ℝ ↦ C_del * ‖routingXiCLM hvmin hl hl_bdd hcoeff hM lam‖)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hlim
  obtain ⟨lam₀, hlam₀⟩ := eventually_atTop.mp (hlim_prod.eventually (gt_mem_nhds (by norm_num :
    (0 : ℝ) < 1 / 2)))
  let lam₁ : ℝ := max 0 lam₀
  have hlam₁_nn : 0 ≤ lam₁ := le_max_left _ _
  let γ₁ := Classical.choose hcoeff.q_bounded
  let γ₂ := Classical.choose (Classical.choose_spec hcoeff.q_bounded)
  let B_end : ℝ := Real.exp (max |γ₁| |γ₂| * max 0 (lSup l) / vmin)
  let C_PD : ℝ := max C_del (colNormSup M * B_end)
  let C_inv : ℝ := (1 + C_PD) * 2
  refine ⟨lam₁, C_inv, hlam₁_nn, by
    have : 0 ≤ C_PD := le_max_of_le_left hC_del_nn
    positivity, fun lam hlam ↦ ?_⟩
  have hlam_nn : 0 ≤ lam := hlam₁_nn.trans hlam
  have hlam₀_le : lam₀ ≤ lam := (le_max_right _ _).trans hlam
  let T : NetworkBoundarySpace J vmin vmax →L[ℝ] NetworkBoundarySpace J vmin vmax :=
    boundaryFeedbackCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM lam
  have hT2_le : ‖T ^ 2‖ ≤ 1 / 2 :=
    (norm_boundaryFeedbackCLM_sq_le hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd
      hM hlam_nn).trans (hlam₀ lam hlam₀_le).le
  have hrT : gelfandRadius T < 1 := by
    refine (gelfandRadius_le_norm_pow T two_ne_zero).trans_lt ?_
    have hlt1 : ‖T ^ 2‖ < 1 := hT2_le.trans_lt (by norm_num)
    exact Real.rpow_lt_one (norm_nonneg _) hlt1 (by norm_num)
  have hrT2 : gelfandRadius (T ^ 2) < 1 := (gelfandRadius_le_norm (T ^ 2)).trans_lt
    (hT2_le.trans_lt (by norm_num))
  have hT_le_PD : ‖T‖ ≤ C_PD := by
    have hT_eq : T = blockAntiDiag
        (delayExpCLM hvmin hv hr hr_bdd hcoeff.β_memLp_top hβ_bdd hη hvar_bdd lam)
        (routingXiCLM hvmin hl hl_bdd hcoeff hM lam) := by
      ext y; exact boundaryFeedbackCLM_apply _ _ _ _ _ _ _ _ _ _ _ _ _
    rw [hT_eq, norm_blockAntiDiag]
    refine max_le
      ((norm_delayExpCLM_le_of_nonneg hvmin hv hr hcoeff.β_memLp_top hβ_bdd hη
        hvar_bdd hr_bdd hlam_nn).trans (le_max_left _ _)) ?_
    refine (norm_routingXiCLM_le_of_nonneg hvmin hl hl_bdd hcoeff hM hlam_nn).trans ?_
    have hl_inf_nn : 0 ≤ lInf l := by
      rw [lInf_def]; exact Real.iInf_nonneg fun k ↦ (hl k).le
    have hexp_le : Real.exp (max |γ₁| |γ₂| * max 0 (lSup l) / vmin - lam * lInf l / vmax) ≤
        B_end := Real.exp_le_exp.mpr <| sub_le_self _
          (div_nonneg (mul_nonneg hlam_nn hl_inf_nn) (hvmin.le.trans hv))
    exact (mul_le_mul_of_nonneg_left hexp_le (colNormSup_nonneg M hM)).trans (le_max_right _ _)
  have hinv_eq : invOneSub T = (1 + T).comp (invOneSub (T ^ 2)) := by
    have h_left : (1 - T).comp ((1 + T).comp (invOneSub (T ^ 2))) = 1 := by
      have hfactor : (1 - T).comp (1 + T) = 1 - T ^ 2 := by
        ext y; simp only [ContinuousLinearMap.comp_apply, sub_apply, add_apply,
          one_apply_eq_self, map_add, sq, mul_apply_eq_comp]; abel
      rw [← ContinuousLinearMap.comp_assoc, hfactor]
      exact id_sub_comp_invOneSub hrT2
    calc invOneSub T
        = (invOneSub T).comp ((1 - T).comp ((1 + T).comp (invOneSub (T ^ 2)))) := by
          rw [h_left, show (1 : NetworkBoundarySpace J vmin vmax →L[ℝ]
            NetworkBoundarySpace J vmin vmax) = ContinuousLinearMap.id ℝ _ from rfl,
            ContinuousLinearMap.comp_id]
      _ = ((invOneSub T).comp (1 - T)).comp ((1 + T).comp (invOneSub (T ^ 2))) := by
          rw [ContinuousLinearMap.comp_assoc]
      _ = (1 + T).comp (invOneSub (T ^ 2)) := by
          rw [show (1 : NetworkBoundarySpace J vmin vmax →L[ℝ] NetworkBoundarySpace J vmin vmax) =
            ContinuousLinearMap.id ℝ _ from rfl, invOneSub_comp_id_sub hrT,
            ContinuousLinearMap.id_comp]
  have hinv2_le : ‖invOneSub (T ^ 2)‖ ≤ 2 :=
    (norm_invOneSub_le_of_norm_lt_one (hT2_le.trans_lt (by norm_num))).trans <| by
      rw [inv_le_comm₀ (by linarith) (by norm_num : (0 : ℝ) < 2)]
      linarith
  have hinv_le : ‖invOneSub T‖ ≤ C_inv := by
    rw [hinv_eq]
    calc ‖(1 + T).comp (invOneSub (T ^ 2))‖
        ≤ ‖1 + T‖ * ‖invOneSub (T ^ 2)‖ := opNorm_comp_le _ _
      _ ≤ (‖(1 : NetworkBoundarySpace J vmin vmax →L[ℝ] NetworkBoundarySpace J vmin vmax)‖ +
            ‖T‖) * 2 :=
          mul_le_mul (norm_add_le _ _) hinv2_le (norm_nonneg _) (by positivity)
      _ ≤ (1 + C_PD) * 2 := by
          have h1 : ‖(1 : NetworkBoundarySpace J vmin vmax →L[ℝ]
              NetworkBoundarySpace J vmin vmax)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
          linarith [norm_nonneg T]
  exact ⟨hT2_le, hrT, hinv_le⟩

/-- Explicit $O(1 / \lambda)$ operator norm bound on `XiCLM` for $\lambda > \max(0, \bar\gamma)$. -/
theorem norm_XiCLM_le_of_gt {J : Type*} {l : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax) (hl : ∀ j : J, 0 < l j)
    (hl_bdd : BddAbove (Set.range l))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    {lam : ℝ}
    (hlam : max 0 (max |Classical.choose hcoeff.q_bounded|
      |Classical.choose (Classical.choose_spec hcoeff.q_bounded)|) < lam) :
    let γ₁ := Classical.choose hcoeff.q_bounded
    let γ₂ := Classical.choose (Classical.choose_spec hcoeff.q_bounded)
    ‖XiCLM hvmin (fun j ↦ (hl j).le) hl_bdd hcoeff lam‖ ≤
      vmax / (lam - max |γ₁| |γ₂|) := by
  let γ₁ := Classical.choose hcoeff.q_bounded
  let γ₂ := Classical.choose (Classical.choose_spec hcoeff.q_bounded)
  let γbar : ℝ := max |γ₁| |γ₂|
  have hlam_pos : 0 < lam := (le_max_left _ _).trans_lt hlam
  have hlam_gt : γbar < lam := (le_max_right _ _).trans_lt hlam
  have ha_pos : 0 < (lam - γbar) / vmax :=
    div_pos (sub_pos.mpr hlam_gt) (hvmin.trans_le hv)
  refine ContinuousLinearMap.opNorm_le_bound _
    (div_nonneg (hvmin.le.trans hv) (sub_pos.mpr hlam_gt).le) fun g ↦ ?_
  have hg_sum : HasSum (fun j : J ↦ ‖g j‖) ‖g‖ := by
    simpa [ENNReal.toReal_one] using lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal) g
  have hxi_sum : HasSum
      (fun j : J ↦ ‖XiCLM hvmin (fun k ↦ (hl k).le) hl_bdd hcoeff lam g j‖)
      ‖XiCLM hvmin (fun k ↦ (hl k).le) hl_bdd hcoeff lam g‖ := by
    simpa [ENNReal.toReal_one] using lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal)
      (XiCLM hvmin (fun k ↦ (hl k).le) hl_bdd hcoeff lam g)
  refine hasSum_le_of_le hxi_sum (hg_sum.mul_left (vmax / (lam - γbar))) fun j ↦ ?_
  have hγ_ae := Classical.choose_spec (Classical.choose_spec hcoeff.q_bounded) j
  have hqv : ∀ᵐ v ∂(velocityMeasure vmin vmax),
      ∀ᵐ y ∂(volume.restrict (Set.Ioo 0 (l j))), γ₁ ≤ q j (y, v) ∧ q j (y, v) ≤ γ₂ :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hγ_ae)
  have hq_int : Integrable (fun p : ℝ × ℝ ↦ (lam + q j p) / p.2) (edgeMeasure (l j) vmin vmax) :=
    (integrable_const ((|lam| + γbar) / vmin)).mono'
      (damping_rate_meas_and_bdd hvmin hcoeff lam j).1
      ((damping_rate_meas_and_bdd hvmin hcoeff lam j).2.mono fun _ hp ↦ by
        rwa [Real.norm_eq_abs])
  have hnorm_eq : ‖XiCLM hvmin (fun k ↦ (hl k).le) hl_bdd hcoeff lam g j‖ =
      ∫ v, (∫ x in Set.Ioo 0 (l j),
        Real.exp (-∫ y in Set.Ioc 0 x, (lam + q j (y, v)) / v)) * ‖g j v‖
        ∂(velocityMeasure vmin vmax) := by
    have hXi_int : Integrable (fun p : ℝ × ℝ ↦
        Real.exp (-∫ y in Set.Ioc 0 p.1, (lam + q j (y, p.2)) / p.2) * g j p.2)
        (edgeMeasure (l j) vmin vmax) :=
      (L1.integrable_coeFn (XiCLM hvmin (fun k ↦ (hl k).le) hl_bdd hcoeff lam g j)).congr
        (XiCLM_coeFn hvmin (fun k ↦ (hl k).le) hl_bdd hcoeff lam g j)
    rw [Lp.norm_def,
      eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
      ← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
    calc ∫ p, ‖XiCLM hvmin (fun k ↦ (hl k).le) hl_bdd hcoeff lam g j p‖
            ∂(edgeMeasure (l j) vmin vmax)
        = ∫ p, Real.exp (-∫ y in Set.Ioc 0 p.1, (lam + q j (y, p.2)) / p.2) * ‖g j p.2‖
            ∂(edgeMeasure (l j) vmin vmax) := by
          refine integral_congr_ae
            ((XiCLM_coeFn hvmin (fun k ↦ (hl k).le) hl_bdd hcoeff lam g j).mono
              fun p hp ↦ ?_)
          dsimp only; rw [hp, norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      _ = ∫ v, (∫ x in Set.Ioo 0 (l j),
            Real.exp (-∫ y in Set.Ioc 0 x, (lam + q j (y, v)) / v) * ‖g j v‖)
            ∂(velocityMeasure vmin vmax) := by
          rw [integral_prod_symm _ (by
            refine hXi_int.norm.congr (Eventually.of_forall fun p ↦ ?_)
            dsimp only; rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)])]
      _ = ∫ v, (∫ x in Set.Ioo 0 (l j),
            Real.exp (-∫ y in Set.Ioc 0 x, (lam + q j (y, v)) / v)) * ‖g j v‖
            ∂(velocityMeasure vmin vmax) := by
          refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
          exact integral_mul_const _ _
  have hv_bound : ∀ᵐ v ∂(velocityMeasure vmin vmax),
      (∫ x in Set.Ioo 0 (l j), Real.exp (-∫ y in Set.Ioc 0 x, (lam + q j (y, v)) / v)) ≤
        vmax / (lam - γbar) := by
    filter_upwards [hqv, hq_int.prod_left_ae, ae_restrict_mem measurableSet_Icc]
      with v hq hv_int hv_in
    have hv_pos : 0 < v := hvmin.trans_le hv_in.1
    have hv_int_ioc : IntegrableOn (fun y ↦ (lam + q j (y, v)) / v) (Set.Ioc 0 (l j)) volume := by
      rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact hv_int
    have hpt : ∀ x ∈ Set.Ioo 0 (l j),
        Real.exp (-∫ y in Set.Ioc 0 x, (lam + q j (y, v)) / v) ≤
          Real.exp (-(((lam - γbar) / vmax) * x)) := fun x hx ↦ by
      refine Real.exp_le_exp.mpr ?_
      have hlb_ae : ∀ᵐ y ∂(volume.restrict (Set.Ioc 0 x)),
          (lam - γbar) / vmax ≤ (lam + q j (y, v)) / v := by
        rw [restrict_eq_restrict_Ioo_of_subset_Icc measurableSet_Ioc
          (fun _ hy ↦ ⟨hy.1.le, hy.2.trans hx.2.le⟩)]
        refine ae_restrict_of_ae (hq.mono fun y hy ↦ ?_)
        have h1 : (lam - γbar) / vmax ≤ (lam - γbar) / v :=
          div_le_div_of_nonneg_left (sub_nonneg.mpr hlam_gt.le) hv_pos hv_in.2
        have h2 : (lam - γbar) / v ≤ (lam + q j (y, v)) / v :=
          div_le_div_of_nonneg_right (by
            have : -γbar ≤ γ₁ := by
              linarith [le_abs_self (-γ₁), abs_neg γ₁, le_max_left |γ₁| |γ₂|]
            linarith [hy.1]) hv_pos.le
        exact h1.trans h2
      have hsub_int : IntegrableOn (fun y ↦ (lam + q j (y, v)) / v) (Set.Ioc 0 x) volume :=
        hv_int_ioc.mono_set (Ioc_subset_Ioc_right hx.2.le)
      have hconst : (∫ _ in Set.Ioc 0 x, (lam - γbar) / vmax) = ((lam - γbar) / vmax) * x := by
        rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal hx.1.le, smul_eq_mul, mul_comm]
      have hint_ge := integral_mono_ae (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        hsub_int hlb_ae
      linarith
    have hint_le : (∫ x in Set.Ioo 0 (l j),
          Real.exp (-∫ y in Set.Ioc 0 x, (lam + q j (y, v)) / v)) ≤
        ∫ x in Set.Ioo 0 (l j), Real.exp (-(((lam - γbar) / vmax) * x)) := by
      have hint_exp : IntegrableOn (fun x : ℝ ↦
          Real.exp (-∫ y in Set.Ioc 0 x, (lam + q j (y, v)) / v)) (Set.Ioo 0 (l j)) volume := by
        have hcont_A : ContinuousOn (fun x : ℝ ↦
            Real.exp (-∫ y in (0 : ℝ)..x, (lam + q j (y, v)) / v)) (Set.Icc 0 (l j)) :=
          Real.continuous_exp.comp_continuousOn
            (((intervalIntegrable_iff_integrableOn_Ioc_of_le (hl j).le).mpr
              hv_int_ioc).absolutelyContinuousOnInterval_intervalIntegral
                (c := 0) (by rw [uIcc_of_le (hl j).le]; exact ⟨le_rfl, (hl j).le⟩)
                |>.continuousOn.mono (by rw [uIcc_of_le (hl j).le]) |>.neg)
        have hcont_int := (hcont_A.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self
        refine hcont_int.congr_fun (fun x hx ↦ ?_) isOpen_Ioo.measurableSet
        dsimp only
        rw [intervalIntegral.integral_of_le hx.1.le]
      exact setIntegral_mono_on hint_exp
        ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        isOpen_Ioo.measurableSet hpt
    have hexp_val : (∫ x in Set.Ioo 0 (l j), Real.exp (-(((lam - γbar) / vmax) * x))) ≤
        vmax / (lam - γbar) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (hl j).le]
      have hd : ∀ x ∈ Set.uIcc 0 (l j),
          HasDerivAt (fun s : ℝ ↦
            Real.exp (-((lam - γbar) / vmax) * s) / (-((lam - γbar) / vmax)))
            (Real.exp (-(((lam - γbar) / vmax) * x))) x := fun x _ ↦ by
        have h1 := (((hasDerivAt_id x).const_mul (-((lam - γbar) / vmax))).exp).div_const
          (-((lam - γbar) / vmax))
        convert h1 using 1 <;> simp [mul_one, ha_pos.ne', neg_mul]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) 0 (l j)),
        mul_zero, Real.exp_zero]
      have heq_div : Real.exp (-((lam - γbar) / vmax) * l j) / (-((lam - γbar) / vmax)) -
            1 / (-((lam - γbar) / vmax)) =
          (1 - Real.exp (-((lam - γbar) / vmax) * l j)) * (vmax / (lam - γbar)) := by
        field_simp [ha_pos.ne']; ring
      rw [heq_div]
      refine mul_le_of_le_one_left (div_nonneg (hvmin.le.trans hv) (sub_pos.mpr hlam_gt).le) ?_
      linarith [Real.exp_pos (-((lam - γbar) / vmax) * l j)]
    exact hint_le.trans hexp_val
  rw [hnorm_eq]
  have hint_lhs : Integrable (fun v ↦
      (∫ x in Set.Ioo 0 (l j), Real.exp (-∫ y in Set.Ioc 0 x, (lam + q j (y, v)) / v)) *
        ‖g j v‖) (velocityMeasure vmin vmax) := by
    have hXi_int : Integrable (fun p : ℝ × ℝ ↦
        Real.exp (-∫ y in Set.Ioc 0 p.1, (lam + q j (y, p.2)) / p.2) * g j p.2)
        (edgeMeasure (l j) vmin vmax) :=
      (L1.integrable_coeFn (XiCLM hvmin (fun k ↦ (hl k).le) hl_bdd hcoeff lam g j)).congr
        (XiCLM_coeFn hvmin (fun k ↦ (hl k).le) hl_bdd hcoeff lam g j)
    refine hXi_int.norm.integral_prod_right.congr (Eventually.of_forall fun v ↦ ?_)
    have hfn : (fun x ↦ ‖Real.exp (-∫ y in Set.Ioc 0 x, (lam + q j (y, v)) / v) * g j v‖) =
        fun x ↦ Real.exp (-∫ y in Set.Ioc 0 x, (lam + q j (y, v)) / v) * ‖g j v‖ :=
      funext fun _ ↦ by rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    change (∫ x in Set.Ioo 0 (l j),
        ‖Real.exp (-∫ y in Set.Ioc 0 x, (lam + q j (y, v)) / v) * g j v‖) = _
    rw [hfn, integral_mul_const]
  have hint_rhs : Integrable (fun v ↦ (vmax / (lam - γbar)) * ‖g j v‖)
      (velocityMeasure vmin vmax) :=
    (L1.integrable_coeFn (g j)).norm.const_mul _
  calc ∫ v, (∫ x in Set.Ioo 0 (l j),
          Real.exp (-∫ y in Set.Ioc 0 x, (lam + q j (y, v)) / v)) * ‖g j v‖
          ∂(velocityMeasure vmin vmax)
      ≤ ∫ v, (vmax / (lam - γbar)) * ‖g j v‖ ∂(velocityMeasure vmin vmax) :=
        integral_mono_ae hint_lhs hint_rhs (hv_bound.mono fun v hv_le ↦
          mul_le_mul_of_nonneg_right hv_le (norm_nonneg _))
    _ = (vmax / (lam - γbar)) * ‖g j‖ := by
        rw [integral_const_mul,
          integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable (g j)),
          ← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable (g j)), ← Lp.norm_def]

/-- Explicit $O(1 / \lambda)$ operator norm bound on `expLiftCLM` for $0 < \lambda$. -/
theorem norm_expLiftCLM_le_of_pos {J : Type*} {r : J → ℝ} {vmin vmax : ℝ}
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r)) {lam : ℝ} (hlam : 0 < lam) :
    ‖expLiftCLM (vmin := vmin) (vmax := vmax) (fun j ↦ (hr j).le) hr_bdd lam‖ ≤ 1 / lam := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
  have hh_sum : HasSum (fun j : J ↦ ‖h j‖) ‖h‖ := by
    simpa [ENNReal.toReal_one] using lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal) h
  have he_sum : HasSum
      (fun j : J ↦ ‖expLiftCLM (vmin := vmin) (vmax := vmax) (fun k ↦ (hr k).le) hr_bdd lam h j‖)
      ‖expLiftCLM (vmin := vmin) (vmax := vmax) (fun k ↦ (hr k).le) hr_bdd lam h‖ := by
    simpa [ENNReal.toReal_one] using lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal)
      (expLiftCLM (vmin := vmin) (vmax := vmax) (fun k ↦ (hr k).le) hr_bdd lam h)
  refine hasSum_le_of_le he_sum (hh_sum.mul_left (1 / lam)) fun j ↦ ?_
  have hnorm_eq : ‖expLiftCLM (vmin := vmin) (vmax := vmax) (fun k ↦ (hr k).le) hr_bdd lam h j‖ =
      (∫ θ in Set.Ioo (-(r j)) 0, Real.exp (lam * θ)) * ‖h j‖ := by
    rw [Lp.norm_def,
      eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
      ← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
    calc ∫ p, ‖expLiftCLM (vmin := vmin) (vmax := vmax) (fun k ↦ (hr k).le) hr_bdd lam h j p‖
            ∂(historyMeasure (r j) vmin vmax)
        = ∫ p, Real.exp (lam * p.1) * ‖h j p.2‖ ∂(historyMeasure (r j) vmin vmax) := by
          refine integral_congr_ae ((expLiftCLM_coeFn (fun k ↦ (hr k).le) hr_bdd lam h j).mono
            fun p hp ↦ ?_)
          dsimp only; rw [hp, norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      _ = (∫ θ in Set.Ioo (-(r j)) 0, Real.exp (lam * θ)) *
            ∫ v, ‖h j v‖ ∂(velocityMeasure vmin vmax) :=
          integral_prod_mul (fun θ : ℝ ↦ Real.exp (lam * θ)) (fun v : ℝ ↦ ‖h j v‖)
      _ = (∫ θ in Set.Ioo (-(r j)) 0, Real.exp (lam * θ)) * ‖h j‖ := by
          rw [integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable (h j)),
            ← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable (h j)), ← Lp.norm_def]
  have hint_le : (∫ θ in Set.Ioo (-(r j)) 0, Real.exp (lam * θ)) ≤ 1 / lam := by
    rw [← integral_Ioc_eq_integral_Ioo]
    exact integral_lam_exp_Ioc_le (neg_nonpos.mpr (hr j).le) hlam
  rw [hnorm_eq]
  exact mul_le_mul_of_nonneg_right hint_le (norm_nonneg _)

/-- Explicit $O(1 / \lambda)$ bound on `dirichletNetworkCLM` for large $\lambda$. -/
theorem norm_dirichletNetworkCLM_le_of_gt {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax) (hl : ∀ j : J, 0 < l j)
    (hl_bdd : BddAbove (Set.range l)) (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    {lam : ℝ}
    (hlam : max 0 (max |Classical.choose hcoeff.q_bounded|
      |Classical.choose (Classical.choose_spec hcoeff.q_bounded)|) < lam) :
    let γ₁ := Classical.choose hcoeff.q_bounded
    let γ₂ := Classical.choose (Classical.choose_spec hcoeff.q_bounded)
    ‖dirichletNetworkCLM hvmin (fun j ↦ (hl j).le) hl_bdd (fun j ↦ (hr j).le) hr_bdd
      hcoeff lam‖ ≤ max (vmax / (lam - max |γ₁| |γ₂|)) (1 / lam) := by
  let γ₁ := Classical.choose hcoeff.q_bounded
  let γ₂ := Classical.choose (Classical.choose_spec hcoeff.q_bounded)
  let γbar : ℝ := max |γ₁| |γ₂|
  have hlam_pos : 0 < lam := (le_max_left _ _).trans_lt hlam
  have hlam_gt : γbar < lam := (le_max_right _ _).trans_lt hlam
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
  rw [dirichletNetworkCLM_apply, norm_toLp_one_prod]
  have h1 := ((XiCLM hvmin (fun j ↦ (hl j).le) hl_bdd hcoeff lam).le_opNorm y.fst).trans
    (mul_le_mul_of_nonneg_right (norm_XiCLM_le_of_gt hvmin hv hl hl_bdd hcoeff hlam)
      (norm_nonneg _))
  have h2 := ((expLiftCLM (vmin := vmin) (vmax := vmax) (fun j ↦ (hr j).le) hr_bdd lam).le_opNorm
    y.snd).trans (mul_le_mul_of_nonneg_right (norm_expLiftCLM_le_of_pos hr hr_bdd hlam_pos)
    (norm_nonneg _))
  let M : ℝ := max (vmax / (lam - γbar)) (1 / lam)
  calc ‖XiCLM hvmin (fun j ↦ (hl j).le) hl_bdd hcoeff lam y.fst‖ +
          ‖expLiftCLM (vmin := vmin) (vmax := vmax) (fun j ↦ (hr j).le) hr_bdd lam y.snd‖
      ≤ M * ‖y.fst‖ + M * ‖y.snd‖ :=
        add_le_add (h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
          (h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
    _ = M * ‖y‖ := by rw [← mul_add, WithLp.prod_norm_eq_of_L1]

end Papers.arxiv_2604_11031

end
