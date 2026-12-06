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

public import Papers.arxiv_2604_11031.KineticNetworkSobolev

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral

/-!
# Kinetic Transport Networks: Scattering, Delay-Stieltjes, Dirichlet Lifts, and Boundary Operators

This module formalizes the bounded scattering, Laplace–Stieltjes delay, Dirichlet lift,
boundary feedback, and transmission operators for infinite kinetic transport networks under
standard Lean axioms for `Papers/arxiv_2604_11031`:

1. **Scattering operator (`scatterCLM` = `invVelCLM ∘ fluxScatterCLM`)**:
   inverse-velocity multiplier `invVelCLM`, flux-scattering integral `fluxScatterCLM` (with
   norm bounds `norm_fluxScatterCLM_le`, `norm_fluxScatterCLM_le_of_mass_conservation`),
   and `scatterCLM` with general $L^\infty$ norm bound `norm_scatterCLM_le`, positivity
   `scatterCLM_nonneg`, and mass-conservation norm bound
   `norm_scatterCLM_le_of_mass_conservation` ($\|S_j\| \le v_{\max}/v_{\min}$ when
   $\int \beta_j(v, v')\,dv = 1$).
2. **Stieltjes and distributed delay operators**:
   `stieltjesExpCLM`, `delayOp` ($L$), `expLiftCLM` ($e_\lambda$), `delayExpCLM` ($L e_\lambda$),
   and the exact action identity `delayOp_expLiftCLM_apply`.
3. **Edge exponential transport lift ($\Xi_\lambda$) and routing traces**:
   `XiCLM`, `mem_domain_and_apply_XiCLM`, `routingTraceF` ($\mathcal{F}$), `xiEndCLM`, and
   `routingXiCLM` ($\mathcal{F} \Xi_\lambda$).
4. **Augmented network boundary control operators and transmission operator**:
   `networkMaxOp` ($\tilde{A}$), `networkTraceG` ($G$) with `networkTraceG_surjective`,
   `networkCouplingP` ($P$), `networkInputK` ($K$), `dirichletNetworkCLM` ($D_\lambda$),
   `boundaryFeedbackCLM` ($P D_\lambda$), and `transmissionOp` ($\Lambda = L e_0 \mathcal{F}
   \Xi_0$) together with `transmissionOp_nonneg` and
   `gelfandRadius_boundaryFeedbackCLM_zero_lt_one_iff`.

## Main declarations

* `Papers.arxiv_2604_11031.invVelCLM`, `Papers.arxiv_2604_11031.fluxScatterCLM`,
  `Papers.arxiv_2604_11031.scatterCLM`, `Papers.arxiv_2604_11031.norm_scatterCLM_le`,
  `Papers.arxiv_2604_11031.norm_scatterCLM_le_of_mass_conservation`
* `Papers.arxiv_2604_11031.stieltjesExpCLM`, `Papers.arxiv_2604_11031.delayOp`,
  `Papers.arxiv_2604_11031.expLiftCLM`, `Papers.arxiv_2604_11031.delayExpCLM`
* `Papers.arxiv_2604_11031.XiCLM`, `Papers.arxiv_2604_11031.mem_domain_and_apply_XiCLM`,
  `Papers.arxiv_2604_11031.routingTraceF`, `Papers.arxiv_2604_11031.routingXiCLM`
* `Papers.arxiv_2604_11031.networkMaxOp`, `Papers.arxiv_2604_11031.networkTraceG`,
  `Papers.arxiv_2604_11031.networkCouplingP`, `Papers.arxiv_2604_11031.networkInputK`,
  `Papers.arxiv_2604_11031.dirichletNetworkCLM`,
  `Papers.arxiv_2604_11031.boundaryFeedbackCLM`, `Papers.arxiv_2604_11031.transmissionOp`,
  `Papers.arxiv_2604_11031.gelfandRadius_boundaryFeedbackCLM_zero_lt_one_iff`

## Source correspondence

* `Yassine_ISS.tex`, Section 5 (lines 950–1166):
  scattering operator, distributed delay operator $L$, Dirichlet lifts $\Xi_\lambda, e_\lambda,
  D_\lambda$, boundary operators $G, P, K$, transmission operator $\Lambda$, and Schur spectral
  radius equivalence.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology ContinuousLinearMap
open scoped ENNReal NNReal

namespace Papers.arxiv_2604_11031

open TauCeti

/-! ### 1. Scattering Operator `scatterCLM = invVelCLM ∘ fluxScatterCLM` -/

/-- Velocity scattering operator `scatterCLM hvmin hv hβ j = invVelCLM ∘ fluxScatterCLM j`. -/
@[expose] noncomputable def scatterCLM {J : Type*} {vmin vmax : ℝ} (hvmin : 0 < vmin)
    (hv : vmin ≤ vmax) {β : J → ℝ × ℝ → ℝ}
    (hβ : ∀ j : J, MemLp (β j) ⊤ (velocityPairMeasure vmin vmax)) (j : J) :
    VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax :=
  (invVelCLM hvmin hv).comp (fluxScatterCLM hvmin hv hβ j)

/-- Factorization `invVelCLM ∘ fluxScatterCLM = scatterCLM`. -/
theorem invVelCLM_comp_fluxScatterCLM {J : Type*} {vmin vmax : ℝ} (hvmin : 0 < vmin)
    (hv : vmin ≤ vmax) {β : J → ℝ × ℝ → ℝ}
    (hβ : ∀ j : J, MemLp (β j) ⊤ (velocityPairMeasure vmin vmax)) (j : J) :
    (invVelCLM hvmin hv).comp (fluxScatterCLM hvmin hv hβ j) = scatterCLM hvmin hv hβ j := by rfl

/-- Pointwise operator factorization `invVelCLM (fluxScatterCLM j w) = scatterCLM j w`. -/
@[simp]
theorem invVelCLM_fluxScatterCLM_apply {J : Type*} {vmin vmax : ℝ} (hvmin : 0 < vmin)
    (hv : vmin ≤ vmax) {β : J → ℝ × ℝ → ℝ}
    (hβ : ∀ j : J, MemLp (β j) ⊤ (velocityPairMeasure vmin vmax))
    (j : J) (w : VelocitySpace vmin vmax) :
    invVelCLM hvmin hv (fluxScatterCLM hvmin hv hβ j w) = scatterCLM hvmin hv hβ j w := by rfl

/-- Almost-everywhere evaluation of `scatterCLM`. -/
theorem scatterCLM_coeFn {J : Type*} {vmin vmax : ℝ} (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    {β : J → ℝ × ℝ → ℝ} (hβ : ∀ j : J, MemLp (β j) ⊤ (velocityPairMeasure vmin vmax))
    (j : J) (w : VelocitySpace vmin vmax) :
    (scatterCLM hvmin hv hβ j w : ℝ → ℝ) =ᵐ[velocityMeasure vmin vmax]
      fun v ↦ v⁻¹ * ∫ v', β j (v, v') * (v' * w v') ∂(velocityMeasure vmin vmax) := by
  filter_upwards [invVelCLM_coeFn hvmin hv (fluxScatterCLM hvmin hv hβ j w),
    fluxScatterCLM_coeFn hvmin hv hβ j w] with v hinv hflux
  exact hinv.trans (congrArg (v⁻¹ * ·) hflux)

/-- Positivity of `scatterCLM` when `0 ≤ᵐ β j`. -/
theorem scatterCLM_nonneg {J : Type*} {vmin vmax : ℝ} (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    {β : J → ℝ × ℝ → ℝ} (hβ : ∀ j : J, MemLp (β j) ⊤ (velocityPairMeasure vmin vmax))
    (hβ_nn : ∀ j : J, ∀ᵐ p ∂(velocityPairMeasure vmin vmax), 0 ≤ β j p)
    (j : J) {w : VelocitySpace vmin vmax} (hw : 0 ≤ w) :
    0 ≤ scatterCLM hvmin hv hβ j w :=
  invVelCLM_nonneg hvmin hv (fluxScatterCLM_nonneg hvmin hv hβ hβ_nn j hw)

private lemma integrable_scatter_prod {vmin vmax : ℝ} (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    {βj : ℝ × ℝ → ℝ} (hβj : MemLp βj ⊤ (velocityPairMeasure vmin vmax))
    (w : VelocitySpace vmin vmax) :
    (∀ᵐ p ∂(velocityPairMeasure vmin vmax),
        |βj p| ≤ (eLpNorm βj ⊤ (velocityPairMeasure vmin vmax)).toReal) ∧
      Integrable (fun p : ℝ × ℝ ↦ p.1⁻¹ * (βj p * (p.2 * w p.2)))
        (velocityPairMeasure vmin vmax) := by
  obtain ⟨hβ_ae, hflux_int⟩ := integrable_fluxScatter_prod hvmin hv hβj w
  have hinv : AEStronglyMeasurable (fun v : ℝ ↦ v⁻¹) (velocityMeasure vmin vmax) :=
    ContinuousOn.aestronglyMeasurable
      (continuousOn_id.inv₀ fun v (hv_in : v ∈ Set.Icc vmin vmax) ↦ (hvmin.trans_le hv_in.1).ne')
      measurableSet_Icc
  refine ⟨hβ_ae, (hflux_int.norm.const_mul vmin⁻¹).mono'
    ((hinv.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      (hβj.aestronglyMeasurable.mul
        (continuous_snd.aestronglyMeasurable.mul (Lp.aestronglyMeasurable w).comp_snd))) ?_⟩
  filter_upwards [MeasureTheory.QuasiMeasurePreserving.ae
    Measure.quasiMeasurePreserving_fst (ae_restrict_mem measurableSet_Icc)] with p hpm
  have hp1_pos : 0 < p.1 := hvmin.trans_le hpm.1
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp1_pos)]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hvmin hpm.1) (norm_nonneg _)

/-- General $L^\infty$ operator-norm bound on `scatterCLM`. -/
theorem norm_scatterCLM_le {J : Type*} {vmin vmax : ℝ} (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    {β : J → ℝ × ℝ → ℝ} (hβ : ∀ j : J, MemLp (β j) ⊤ (velocityPairMeasure vmin vmax))
    (hbdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal)) (j : J) :
    ‖scatterCLM hvmin hv hβ j‖ ≤ betaSup vmin vmax β * vmax * Real.log (vmax / vmin) := by
  let μv := velocityMeasure vmin vmax
  let B_j := (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal
  have h1 : ‖scatterCLM hvmin hv hβ j‖ ≤ B_j * vmax * Real.log (vmax / vmin) :=
    ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (hvmin.le.trans hv))
        (Real.log_nonneg ((one_le_div hvmin).mpr hv)))
      (fun w ↦ by
        obtain ⟨hβ_ae, hprod_int⟩ := integrable_scatter_prod hvmin hv (hβ j) w
        have hinv_int : ∫ v, v⁻¹ ∂μv = Real.log (vmax / vmin) := by
          rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hv,
            integral_inv_of_pos hvmin (hvmin.trans_le hv)]
        have hinv_integrable : Integrable (fun v : ℝ ↦ v⁻¹) μv :=
          ContinuousOn.integrableOn_Icc
            (continuousOn_id.inv₀ fun _ hv' ↦ (hvmin.trans_le hv'.1).ne')
        rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
          ← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
        calc ∫ v, ‖scatterCLM hvmin hv hβ j w v‖ ∂μv
            = ∫ v, ‖v⁻¹ * ∫ v', β j (v, v') * (v' * w v') ∂μv‖ ∂μv :=
              integral_congr_ae ((scatterCLM_coeFn hvmin hv hβ j w).mono fun v hv' ↦
                congrArg norm hv')
          _ ≤ ∫ v, (∫ v', ‖v⁻¹ * (β j (v, v') * (v' * w v'))‖ ∂μv) ∂μv :=
              integral_mono_ae
                ((L1.integrable_coeFn (scatterCLM hvmin hv hβ j w)).norm.congr
                  ((scatterCLM_coeFn hvmin hv hβ j w).mono fun _ h' ↦ congrArg norm h'))
                hprod_int.integral_norm_prod_left (Eventually.of_forall fun v ↦ by
                  have hconst : (fun v' ↦ ‖v⁻¹ * (β j (v, v') * (v' * w v'))‖) =
                      fun v' ↦ ‖v⁻¹‖ * ‖β j (v, v') * (v' * w v')‖ :=
                    funext fun _ ↦ norm_mul _ _
                  dsimp only
                  rw [hconst, integral_const_mul, norm_mul]
                  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
                    (norm_nonneg _))
          _ = ∫ p, ‖p.1⁻¹ * (β j p * (p.2 * w p.2))‖ ∂(velocityPairMeasure vmin vmax) :=
              (integral_prod _ hprod_int.norm).symm
          _ ≤ ∫ p, (p.1⁻¹ * (B_j * vmax * ‖w p.2‖)) ∂(velocityPairMeasure vmin vmax) := by
              refine integral_mono_ae hprod_int.norm
                (hinv_integrable.mul_prod ((L1.integrable_coeFn w).norm.const_mul (B_j * vmax)))
                ?_
              filter_upwards [hβ_ae, (MeasureTheory.QuasiMeasurePreserving.ae
                Measure.quasiMeasurePreserving_fst (ae_restrict_mem measurableSet_Icc)).and
                (MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
                  (ae_restrict_mem measurableSet_Icc))] with p hβp hpm
              have hp1_pos : 0 < p.1 := hvmin.trans_le hpm.1.1
              have hp2_pos : 0 < p.2 := hvmin.trans_le hpm.2.1
              have hBj_nn : 0 ≤ B_j := ENNReal.toReal_nonneg
              rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
                abs_of_pos (inv_pos.mpr hp1_pos), abs_of_pos hp2_pos]
              calc p.1⁻¹ * (|β j p| * (p.2 * |w p.2|))
                  ≤ p.1⁻¹ * (B_j * (vmax * |w p.2|)) := by gcongr; exact hpm.2.2
                _ = p.1⁻¹ * (B_j * vmax * |w p.2|) := by ring
          _ = (∫ v, v⁻¹ ∂μv) * ∫ v', B_j * vmax * ‖w v'‖ ∂μv :=
              integral_prod_mul (fun v : ℝ ↦ v⁻¹) (fun v' : ℝ ↦ B_j * vmax * ‖w v'‖)
          _ = (B_j * vmax * Real.log (vmax / vmin)) * ‖w‖ := by
              rw [hinv_int, integral_const_mul,
                integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable w),
                ← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable w), ← Lp.norm_def]
              ring)
  have hlog : 0 ≤ Real.log (vmax / vmin) := Real.log_nonneg ((one_le_div hvmin).mpr hv)
  have hvmax : 0 ≤ vmax := hvmin.le.trans hv
  exact h1.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_betaSup hbdd j) hvmax) hlog)

/-- Under mass conservation `∫ v, β j (v, v') dv = 1` a.e. and `0 ≤ᵐ β j`,
`‖scatterCLM ... j‖ ≤ vmax / vmin`. -/
theorem norm_scatterCLM_le_of_mass_conservation {J : Type*} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    {β : J → ℝ × ℝ → ℝ} (hβ : ∀ j : J, MemLp (β j) ⊤ (velocityPairMeasure vmin vmax))
    (hβ_nn : ∀ j : J, ∀ᵐ p ∂(velocityPairMeasure vmin vmax), 0 ≤ β j p) (j : J)
    (hmass : ∀ᵐ v' ∂(velocityMeasure vmin vmax),
      (∫ v, β j (v, v') ∂(velocityMeasure vmin vmax)) = 1) :
    ‖scatterCLM hvmin hv hβ j‖ ≤ vmax / vmin := by
  refine ((opNorm_comp_le _ _).trans (mul_le_mul (norm_invVelCLM_le hvmin hv)
    (norm_fluxScatterCLM_le_of_mass_conservation hvmin hv hβ hβ_nn j hmass)
    (norm_nonneg _) (inv_nonneg.mpr hvmin.le))).trans_eq ?_
  ring

/-! ### 2. Laplace–Stieltjes Delay Operators, `expLiftCLM`, and `delayExpCLM` -/

/-- Operator-valued Laplace–Stieltjes integral `stieltjesExpCLM η r j lam`. -/
noncomputable def stieltjesExpCLM {J : Type*} {vmin vmax : ℝ}
    (η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax))
    (r : J → ℝ) (j : J) (lam : ℝ) :
    VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax :=
  ∫ᵛ θ in Set.Icc (-(r j)) 0, Real.exp (lam * θ) ∂•(delayVectorMeasure η r j)

/-- Definitional unfolding of `stieltjesExpCLM`. -/
theorem stieltjesExpCLM_def {J : Type*} {vmin vmax : ℝ}
    (η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax))
    (r : J → ℝ) (j : J) (lam : ℝ) :
    stieltjesExpCLM η r j lam =
      ∫ᵛ θ in Set.Icc (-(r j)) 0, Real.exp (lam * θ) ∂•(delayVectorMeasure η r j) := by rfl

/-- Integrability of the delay flux-scattering path
`θ ↦ fluxScatterCLM hvmin hv hβ j (historyContinuousRep hr φ j θ)` against
`delayVectorMeasure η r j`. -/
lemma integrable_delayOp_path {J : Type*} {r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax) (hr : ∀ j : J, 0 < r j)
    {β : J → ℝ × ℝ → ℝ} (hβ : ∀ j : J, MemLp (β j) ⊤ (velocityPairMeasure vmin vmax))
    (η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax))
    (φ : HistoryACDomain J r vmin vmax) (j : J) :
    (delayVectorMeasure η r j).Integrable
      (fun θ ↦ fluxScatterCLM hvmin hv hβ j (historyContinuousRep hr φ j θ)) :=
  Integrable.of_bound
    (((fluxScatterCLM hvmin hv hβ j).continuous.comp
      (continuous_historyContinuousRep hr φ j)).aestronglyMeasurable)
    (‖fluxScatterCLM hvmin hv hβ j‖ * (‖historyTraceZero hr φ j‖ + ‖historyDeriv hr φ j‖))
    (Eventually.of_forall fun θ ↦ ((fluxScatterCLM hvmin hv hβ j).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_historyContinuousRep_le hr φ j θ) (norm_nonneg _)))

private lemma memℓp_delayOp {J : Type*} {r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax) (hr : ∀ j : J, 0 < r j)
    {β : J → ℝ × ℝ → ℝ} (hβ : ∀ j : J, MemLp (β j) ⊤ (velocityPairMeasure vmin vmax))
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    (φ : HistoryACDomain J r vmin vmax) :
    Memℓp (fun j : J ↦ invVelCLM hvmin hv (∫ᵛ θ in Set.Icc (-(r j)) 0,
      fluxScatterCLM hvmin hv hβ j (historyContinuousRep hr φ j θ)
      ∂[(ContinuousLinearMap.id ℝ
        (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)).flip;
        delayVectorMeasure η r j])) 1 := by
  rcases isEmpty_or_nonempty J with _ | hJ
  · exact memℓp_gen (by simp)
  let V := VelocitySpace vmin vmax
  let B : V →L[ℝ] (V →L[ℝ] V) →L[ℝ] V := (ContinuousLinearMap.id ℝ (V →L[ℝ] V)).flip
  have hB_norm : ‖B‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun T ↦ by
      simpa [B, mul_comm] using T.le_opNorm w
  let C_fs := betaSup vmin vmax β * vmax * (vmax - vmin)
  have hCfs_nn : 0 ≤ C_fs := mul_nonneg (mul_nonneg
    (le_trans ENNReal.toReal_nonneg (le_betaSup hβ_bdd hJ.some)) (hvmin.le.trans hv))
    (sub_nonneg.mpr hv)
  let C_sc := vmin⁻¹ * C_fs
  have hCsc_nn : 0 ≤ C_sc := mul_nonneg (inv_nonneg.mpr hvmin.le) hCfs_nn
  have htr : Summable (fun j : J ↦ ‖historyTraceZero hr φ j‖) := by
    simpa [ENNReal.toReal_one] using (lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal)
      (historyTraceZero hr φ)).summable
  have hder : Summable (fun j : J ↦ ‖historyDeriv hr φ j‖) := by
    simpa [ENNReal.toReal_one] using (lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal)
      (historyDeriv hr φ)).summable
  have hle_j : ∀ j : J,
      ‖invVelCLM hvmin hv (∫ᵛ θ in Set.Icc (-(r j)) 0,
          fluxScatterCLM hvmin hv hβ j (historyContinuousRep hr φ j θ)
          ∂[B; delayVectorMeasure η r j])‖ ≤
        (C_sc * varSup η r) * (‖historyTraceZero hr φ j‖ + ‖historyDeriv hr φ j‖) := fun j ↦ by
    have h1 := VectorMeasure.norm_setIntegral_le_of_norm_le_const
      (μ := delayVectorMeasure η r j) (B := B) (s := Set.Icc (-(r j)) 0)
      (C := C_fs * (‖historyTraceZero hr φ j‖ + ‖historyDeriv hr φ j‖))
      (fun θ _ ↦ ((fluxScatterCLM hvmin hv hβ j).le_opNorm _).trans
        ((mul_le_mul_of_nonneg_left (norm_historyContinuousRep_le hr φ j θ) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_right (norm_fluxScatterCLM_le hvmin hv hβ hβ_bdd j)
            (add_nonneg (norm_nonneg _) (norm_nonneg _)))))
    have hvar_j : (delayVectorMeasure η r j).variation.real (Set.Icc (-(r j)) 0) ≤
        varSup η r :=
      ((ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))).trans
        (ENNReal.toReal_mono (hη.bv j)
          (variation_delayVectorMeasure_univ_le (hr j).le (hη.bv j)))).trans
        (le_varSup hvar_bdd j)
    refine ((invVelCLM hvmin hv).le_opNorm _).trans ?_
    calc ‖invVelCLM hvmin hv‖ *
            ‖∫ᵛ θ in Set.Icc (-(r j)) 0,
              fluxScatterCLM hvmin hv hβ j (historyContinuousRep hr φ j θ)
              ∂[B; delayVectorMeasure η r j]‖
        ≤ vmin⁻¹ * ((C_fs * (‖historyTraceZero hr φ j‖ + ‖historyDeriv hr φ j‖)) * ‖B‖ *
            (delayVectorMeasure η r j).variation.real (Set.Icc (-(r j)) 0)) :=
          mul_le_mul (norm_invVelCLM_le hvmin hv) h1 (norm_nonneg _) (inv_nonneg.mpr hvmin.le)
      _ ≤ vmin⁻¹ * ((C_fs * (‖historyTraceZero hr φ j‖ + ‖historyDeriv hr φ j‖)) * 1 *
            varSup η r) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hvmin.le)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hB_norm
            (mul_nonneg hCfs_nn (add_nonneg (norm_nonneg _) (norm_nonneg _)))) hvar_j
            ENNReal.toReal_nonneg
            (mul_nonneg (mul_nonneg hCfs_nn (add_nonneg (norm_nonneg _) (norm_nonneg _)))
              zero_le_one)
      _ = (C_sc * varSup η r) * (‖historyTraceZero hr φ j‖ + ‖historyDeriv hr φ j‖) := by
          dsimp [C_sc]; ring
  have hsum : Summable (fun j : J ↦
      ‖invVelCLM hvmin hv (∫ᵛ θ in Set.Icc (-(r j)) 0,
        fluxScatterCLM hvmin hv hβ j (historyContinuousRep hr φ j θ)
        ∂[B; delayVectorMeasure η r j])‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_j
      ((htr.add hder).mul_left (C_sc * varSup η r))
  exact memℓp_gen (by simpa [ENNReal.toReal_one] using hsum)

/-- Distributed delay operator $L : D(\tilde{A}_\theta) \toₗ[\mathbb{R}] \bm{\ell}(V)$,
defined componentwise by $L_j(\varphi_j) = M_{1/v} \int_{-r_j}^0 d\eta_j(\theta) S_j^{\mathrm{flux}}
\varphi_j(\theta)$. -/
noncomputable def delayOp {J : Type*} {r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax) (hr : ∀ j : J, 0 < r j)
    {β : J → ℝ × ℝ → ℝ} (hβ : ∀ j : J, MemLp (β j) ⊤ (velocityPairMeasure vmin vmax))
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal)) :
    HistoryACDomain J r vmin vmax →ₗ[ℝ] JunctionSpace J vmin vmax where
  toFun φ := ⟨fun j ↦ invVelCLM hvmin hv (∫ᵛ θ in Set.Icc (-(r j)) 0,
    fluxScatterCLM hvmin hv hβ j (historyContinuousRep hr φ j θ)
    ∂[(ContinuousLinearMap.id ℝ
      (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)).flip;
      delayVectorMeasure η r j]),
    memℓp_delayOp hvmin hv hr hβ hβ_bdd hη hvar_bdd φ⟩
  map_add' φ₁ φ₂ := lp.ext <| funext fun j ↦ by
    let B := (ContinuousLinearMap.id ℝ
      (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)).flip
    change invVelCLM hvmin hv (∫ᵛ θ in Set.Icc (-(r j)) 0,
        fluxScatterCLM hvmin hv hβ j (historyContinuousRep hr (φ₁ + φ₂) j θ)
        ∂[B; delayVectorMeasure η r j]) =
      invVelCLM hvmin hv (∫ᵛ θ in Set.Icc (-(r j)) 0,
        fluxScatterCLM hvmin hv hβ j (historyContinuousRep hr φ₁ j θ)
        ∂[B; delayVectorMeasure η r j]) +
      invVelCLM hvmin hv (∫ᵛ θ in Set.Icc (-(r j)) 0,
        fluxScatterCLM hvmin hv hβ j (historyContinuousRep hr φ₂ j θ)
        ∂[B; delayVectorMeasure η r j])
    have hfn : (fun θ ↦ fluxScatterCLM hvmin hv hβ j (historyContinuousRep hr (φ₁ + φ₂) j θ)) =
        fun θ ↦ fluxScatterCLM hvmin hv hβ j (historyContinuousRep hr φ₁ j θ) +
          fluxScatterCLM hvmin hv hβ j (historyContinuousRep hr φ₂ j θ) :=
      funext fun θ ↦ by rw [historyContinuousRep_add, map_add]
    rw [hfn, VectorMeasure.integral_fun_add
      (integrable_delayOp_path hvmin hv hr hβ η φ₁ j).integrableOn
      (integrable_delayOp_path hvmin hv hr hβ η φ₂ j).integrableOn, map_add]
  map_smul' c φ := lp.ext <| funext fun j ↦ by
    let B := (ContinuousLinearMap.id ℝ
      (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)).flip
    change invVelCLM hvmin hv (∫ᵛ θ in Set.Icc (-(r j)) 0,
        fluxScatterCLM hvmin hv hβ j (historyContinuousRep hr (c • φ) j θ)
        ∂[B; delayVectorMeasure η r j]) =
      c • invVelCLM hvmin hv (∫ᵛ θ in Set.Icc (-(r j)) 0,
        fluxScatterCLM hvmin hv hβ j (historyContinuousRep hr φ j θ)
        ∂[B; delayVectorMeasure η r j])
    have hfn : (fun θ ↦ fluxScatterCLM hvmin hv hβ j (historyContinuousRep hr (c • φ) j θ)) =
        fun θ ↦ c • fluxScatterCLM hvmin hv hβ j (historyContinuousRep hr φ j θ) :=
      funext fun θ ↦ by rw [historyContinuousRep_smul, map_smul]
    rw [hfn, VectorMeasure.integral_fun_smul, map_smul]

/-- Coordinate evaluation of `delayOp`. -/
@[simp, grind =]
theorem delayOp_apply {J : Type*} {r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax) (hr : ∀ j : J, 0 < r j)
    {β : J → ℝ × ℝ → ℝ} (hβ : ∀ j : J, MemLp (β j) ⊤ (velocityPairMeasure vmin vmax))
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    (φ : HistoryACDomain J r vmin vmax) (j : J) :
    delayOp hvmin hv hr hβ hβ_bdd hη hvar_bdd φ j =
      invVelCLM hvmin hv (∫ᵛ θ in Set.Icc (-(r j)) 0,
        fluxScatterCLM hvmin hv hβ j (historyContinuousRep hr φ j θ)
        ∂[(ContinuousLinearMap.id ℝ
          (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)).flip;
          delayVectorMeasure η r j]) := by rfl

private lemma ae_expLift_bdd {J : Type*} {r : J → ℝ} {vmin vmax : ℝ}
    (hr_bdd : BddAbove (Set.range r)) (lam : ℝ) (j : J) :
    ∀ᵐ p ∂(historyMeasure (r j) vmin vmax),
      |Real.exp (lam * p.1)| ≤ Real.exp (|lam| * max 0 (rSup r)) := by
  filter_upwards [MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
    (ae_restrict_mem isOpen_Ioo.measurableSet)] with p hp
  rw [abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr ?_
  calc lam * p.1 ≤ |lam| * |p.1| := (le_abs_self _).trans_eq (abs_mul _ _)
    _ ≤ |lam| * r j := by gcongr; rw [abs_of_neg hp.2]; linarith [hp.1]
    _ ≤ |lam| * max 0 (rSup r) := by gcongr; exact (le_rSup hr_bdd j).trans (le_max_right _ _)

/-- Delay exponential lift $e_\lambda : \bm{\ell}(V) \toL[\mathbb{R}] X^o$. -/
noncomputable def expLiftCLM {J : Type*} {r : J → ℝ} {vmin vmax : ℝ}
    (hr : ∀ j : J, 0 ≤ r j) (hr_bdd : BddAbove (Set.range r)) (lam : ℝ) :
    JunctionSpace J vmin vmax →L[ℝ] HistorySpace J r vmin vmax :=
  diagLpOneCLM
    (fun j ↦ liftSndMulL1CLM (fun p ↦ Real.exp (lam * p.1))
      (by fun_prop) (Real.exp (|lam| * max 0 (rSup r))) (Real.exp_nonneg _)
      (ae_expLift_bdd hr_bdd lam j))
    (max 0 (rSup r) * Real.exp (|lam| * max 0 (rSup r)))
    (mul_nonneg (le_max_left _ _) (Real.exp_nonneg _))
    (fun j ↦ (norm_liftSndMulL1CLM_le _ _ _ _ _).trans <| by
      rw [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioo, sub_neg_eq_add, zero_add,
        ENNReal.toReal_ofReal (hr j)]
      exact mul_le_mul_of_nonneg_right ((le_rSup hr_bdd j).trans (le_max_right _ _))
        (Real.exp_nonneg _))

/-- Almost-everywhere evaluation of `expLiftCLM`. -/
theorem expLiftCLM_coeFn {J : Type*} {r : J → ℝ} {vmin vmax : ℝ}
    (hr : ∀ j : J, 0 ≤ r j) (hr_bdd : BddAbove (Set.range r)) (lam : ℝ)
    (h : JunctionSpace J vmin vmax) (j : J) :
    (expLiftCLM hr hr_bdd lam h j : ℝ × ℝ → ℝ) =ᵐ[historyMeasure (r j) vmin vmax]
      fun p ↦ Real.exp (lam * p.1) * h j p.2 := by
  have hdef : expLiftCLM hr hr_bdd lam h j = liftSndMulL1CLM _ (by fun_prop)
      (Real.exp (|lam| * max 0 (rSup r))) (Real.exp_nonneg _)
      (ae_expLift_bdd hr_bdd lam j) (h j) :=
    diagLpOneCLM_apply _ _ _ _ h j
  rw [hdef]
  exact liftSndMulL1CLM_coeFn _ _ _ _ _ (h j)

/-- Positivity of `expLiftCLM`. -/
theorem expLiftCLM_nonneg {J : Type*} {r : J → ℝ} {vmin vmax : ℝ}
    (hr : ∀ j : J, 0 ≤ r j) (hr_bdd : BddAbove (Set.range r)) (lam : ℝ)
    {h : JunctionSpace J vmin vmax} (hh : 0 ≤ h) :
    0 ≤ expLiftCLM hr hr_bdd lam h := by
  rw [lp.nonneg_iff] at hh ⊢
  intro j; rw [← Lp.coeFn_nonneg]
  filter_upwards [expLiftCLM_coeFn hr hr_bdd lam h j,
    ae_history_of_ae_velocity (rj := r j) ((Lp.coeFn_nonneg (h j)).mpr (hh j))] with p hp hhp
  rw [hp, Pi.zero_apply]; exact mul_nonneg (Real.exp_nonneg _) hhp

private lemma integral_lam_exp_Ioc {a : ℝ} (ha : a ≤ 0) (lam : ℝ) :
    (∫ σ in Set.Ioc a 0, lam * Real.exp (lam * σ)) = 1 - Real.exp (lam * a) := by
  rw [← intervalIntegral.integral_of_le ha]
  have hd : ∀ x ∈ Set.uIcc a 0,
      HasDerivAt (fun σ : ℝ ↦ Real.exp (lam * σ)) (lam * Real.exp (lam * x)) x := fun x _ ↦ by
    have h1 := ((hasDerivAt_id x).const_mul lam).exp
    change HasDerivAt (fun σ : ℝ ↦ Real.exp (lam * σ)) (Real.exp (lam * x) * (lam * 1)) x at h1
    simpa only [mul_one, mul_comm (Real.exp _)] using h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) a 0)]
  simp [mul_zero]

/-- Explicit AC representation of `expLiftCLM ... lam h`. -/
theorem isHistoryACRep_expLiftCLM {J : Type*} {r : J → ℝ} {vmin vmax : ℝ}
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r)) (lam : ℝ)
    (h : JunctionSpace J vmin vmax) :
    IsHistoryACRep (expLiftCLM (fun j ↦ (hr j).le) hr_bdd lam h) h
      (lam • expLiftCLM (fun j ↦ (hr j).le) hr_bdd lam h) := by
  intro j
  let hr0 : ∀ k : J, 0 ≤ r k := fun k ↦ (hr k).le
  filter_upwards [expLiftCLM_coeFn hr0 hr_bdd lam h j,
    ae_history_of_ae_velocity (rj := r j)
      (ae_slice_eq_of_ae_prod (Lp.coeFn_smul lam (expLiftCLM hr0 hr_bdd lam h j))),
    ae_history_of_ae_velocity (rj := r j)
      (ae_slice_eq_of_ae_prod (expLiftCLM_coeFn hr0 hr_bdd lam h j)),
    MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (ae_restrict_mem isOpen_Ioo.measurableSet)] with p hp hsl1 hsl2 hpin
  have hsub : Set.Ioc p.1 0 ⊆ Set.Icc (-(r j)) 0 := fun _ hσ ↦ ⟨hpin.1.le.trans hσ.1.le, hσ.2⟩
  change (expLiftCLM hr0 hr_bdd lam h j) p =
    h j p.2 - ∫ σ in Set.Ioc p.1 0, (lam • (expLiftCLM hr0 hr_bdd lam h j)) (σ, p.2)
  rw [hp, hsl1 (Set.Ioc p.1 0) measurableSet_Ioc hsub]
  simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]
  rw [hsl2 (Set.Ioc p.1 0) measurableSet_Ioc hsub]
  have h1 : lam * ∫ σ in Set.Ioc p.1 0, Real.exp (lam * σ) * h j p.2 =
      (∫ σ in Set.Ioc p.1 0, lam * Real.exp (lam * σ)) * h j p.2 := by
    rw [← integral_const_mul, ← integral_mul_const]
    exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
  rw [h1, integral_lam_exp_Ioc hpin.2.le lam]
  ring

/-- `expLiftCLM ... lam h ∈ HistoryACDomain J r vmin vmax`. -/
theorem expLiftCLM_mem_domain {J : Type*} {r : J → ℝ} {vmin vmax : ℝ}
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r)) (lam : ℝ)
    (h : JunctionSpace J vmin vmax) :
    expLiftCLM (fun j ↦ (hr j).le) hr_bdd lam h ∈ HistoryACDomain J r vmin vmax :=
  ⟨h, _, isHistoryACRep_expLiftCLM hr hr_bdd lam h⟩

/-- Zero-trace of `expLiftCLM ... lam h` equals `h`. -/
@[simp]
theorem historyTraceZero_expLiftCLM {J : Type*} {r : J → ℝ} {vmin vmax : ℝ}
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r)) (lam : ℝ)
    (h : JunctionSpace J vmin vmax) :
    historyTraceZero hr ⟨expLiftCLM (fun j ↦ (hr j).le) hr_bdd lam h,
      expLiftCLM_mem_domain hr hr_bdd lam h⟩ = h :=
  (historyTraceZero_and_historyDeriv_eq_of_isHistoryACRep hr
    (isHistoryACRep_expLiftCLM hr hr_bdd lam h)).choose_spec.1

/-- Shift derivative of `expLiftCLM ... lam h` equals `lam • expLiftCLM ... lam h`. -/
@[simp]
theorem historyShiftOp_expLiftCLM {J : Type*} {r : J → ℝ} {vmin vmax : ℝ}
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r)) (lam : ℝ)
    (h : JunctionSpace J vmin vmax) :
    historyShiftOp hr ⟨expLiftCLM (fun j ↦ (hr j).le) hr_bdd lam h,
      by rw [historyShiftOp_domain]; exact expLiftCLM_mem_domain hr hr_bdd lam h⟩ =
      lam • expLiftCLM (fun j ↦ (hr j).le) hr_bdd lam h := by
  rw [historyShiftOp_apply hr ⟨expLiftCLM (fun j ↦ (hr j).le) hr_bdd lam h,
    expLiftCLM_mem_domain hr hr_bdd lam h⟩]
  exact (historyTraceZero_and_historyDeriv_eq_of_isHistoryACRep hr
    (isHistoryACRep_expLiftCLM hr hr_bdd lam h)).choose_spec.2

/-- Exact action
`(delayOp (e_λ h))_j = invVelCLM (stieltjesExpCLM η r j λ (fluxScatterCLM ... j (h j)))`. -/
theorem delayOp_expLiftCLM_apply {J : Type*} {r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax) (hr : ∀ j : J, 0 < r j)
    (hr_bdd : BddAbove (Set.range r))
    {β : J → ℝ × ℝ → ℝ} (hβ : ∀ j : J, MemLp (β j) ⊤ (velocityPairMeasure vmin vmax))
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    (lam : ℝ) (h : JunctionSpace J vmin vmax) (j : J) :
    delayOp hvmin hv hr hβ hβ_bdd hη hvar_bdd
      ⟨expLiftCLM (fun k ↦ (hr k).le) hr_bdd lam h, expLiftCLM_mem_domain hr hr_bdd lam h⟩ j =
      invVelCLM hvmin hv (stieltjesExpCLM η r j lam (fluxScatterCLM hvmin hv hβ j (h j))) := by
  let V := VelocitySpace vmin vmax
  let B : V →L[ℝ] (V →L[ℝ] V) →L[ℝ] V := (ContinuousLinearMap.id ℝ (V →L[ℝ] V)).flip
  let φ : HistoryACDomain J r vmin vmax :=
    ⟨expLiftCLM (fun k ↦ (hr k).le) hr_bdd lam h, expLiftCLM_mem_domain hr hr_bdd lam h⟩
  have hrep : ∀ θ ∈ Set.Icc (-(r j)) 0,
      historyContinuousRep hr φ j θ = Real.exp (lam * θ) • h j := fun θ hθ ↦ Lp.ext_iff.mpr <| by
    have htr : historyTraceZero hr φ = h := historyTraceZero_expLiftCLM hr hr_bdd lam h
    have hder : historyDeriv hr φ = lam • expLiftCLM (fun k ↦ (hr k).le) hr_bdd lam h := by
      have h1 := historyShiftOp_expLiftCLM hr hr_bdd lam h
      rwa [historyShiftOp_apply hr φ] at h1
    filter_upwards [historyContinuousRep_coeFn_of_mem_Icc hr φ j hθ,
      Lp.coeFn_smul (Real.exp (lam * θ)) (h j),
      ae_slice_eq_of_ae_prod (Lp.coeFn_smul lam
        (expLiftCLM (fun k ↦ (hr k).le) hr_bdd lam h j)),
      ae_slice_eq_of_ae_prod (expLiftCLM_coeFn (fun k ↦ (hr k).le) hr_bdd lam h j)]
      with v hc hsm hsl1 hsl2
    have hsub : Set.Ioc θ 0 ⊆ Set.Icc (-(r j)) 0 := fun _ hσ ↦ ⟨hθ.1.trans hσ.1.le, hσ.2⟩
    rw [hc, hsm, Pi.smul_apply, smul_eq_mul, htr, hder]
    change h j v - ∫ σ in Set.Ioc θ 0, (lam • (expLiftCLM _ hr_bdd lam h j)) (σ, v) = _
    rw [hsl1 (Set.Ioc θ 0) measurableSet_Ioc hsub]
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]
    rw [hsl2 (Set.Ioc θ 0) measurableSet_Ioc hsub]
    have h1 : lam * ∫ σ in Set.Ioc θ 0, Real.exp (lam * σ) * h j v =
        (∫ σ in Set.Ioc θ 0, lam * Real.exp (lam * σ)) * h j v := by
      rw [← integral_const_mul, ← integral_mul_const]
      exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
    rw [h1, integral_lam_exp_Ioc hθ.2 lam]
    ring
  rw [delayOp_apply, stieltjesExpCLM_def]
  congr 1
  let w₀ : V := fluxScatterCLM hvmin hv hβ j (h j)
  let C_sm : ℝ →L[ℝ] V := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) w₀
  have hcongr := VectorMeasure.setIntegral_congr_fun (μ := delayVectorMeasure η r j) (B := B)
    (s := Set.Icc (-(r j)) 0)
    (f := fun θ ↦ fluxScatterCLM hvmin hv hβ j (historyContinuousRep hr φ j θ))
    (g := fun θ ↦ C_sm (Real.exp (lam * θ)))
    (fun θ hθ ↦ by dsimp only; rw [hrep θ hθ, map_smul]; simp [C_sm, w₀])
  change (∫ᵛ θ in Set.Icc (-(r j)) 0,
      fluxScatterCLM hvmin hv hβ j (historyContinuousRep hr φ j θ)
        ∂[B; delayVectorMeasure η r j]) = _
  rw [hcongr]
  let μs := (delayVectorMeasure η r j).restrict (Set.Icc (-(r j)) 0)
  have hfin_μs : IsFiniteMeasure μs.variation := by
    rw [VectorMeasure.variation_restrict measurableSet_Icc]; infer_instance
  have hexp_int : Integrable (fun θ : ℝ ↦ Real.exp (lam * θ)) μs.variation := by
    have hcont : Continuous (fun θ : ℝ ↦ Real.exp (lam * max (-(r j)) (min 0 θ))) := by fun_prop
    refine (Integrable.of_bound hcont.aestronglyMeasurable (Real.exp (|lam| * (r j)))
      (Eventually.of_forall fun θ ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        refine Real.exp_le_exp.mpr ?_
        calc lam * max (-(r j)) (min 0 θ)
            ≤ |lam| * |max (-(r j)) (min 0 θ)| := (le_abs_self _).trans_eq (abs_mul _ _)
          _ ≤ |lam| * r j := by
              gcongr; rw [abs_le]
              exact ⟨le_max_left _ _, max_le (neg_nonpos.mpr (hr j).le) (min_le_left _ _)
                |>.trans (hr j).le⟩)).congr ?_
    rw [VectorMeasure.variation_restrict measurableSet_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
    rw [min_eq_right hθ.2, max_eq_right hθ.1]
  have h1 := VectorMeasure.integral_continuousLinearMap_comp (μ := μs) (B := B) (C := C_sm)
    hexp_int
  have h2 := VectorMeasure.continuousLinearMap_apply_integral (μ := μs) (B := lsmul ℝ ℝ)
    (C := ContinuousLinearMap.apply ℝ V w₀) hexp_int
  have hcbm : B ∘L C_sm =
      (compL ℝ (V →L[ℝ] V) (V →L[ℝ] V) V (ContinuousLinearMap.apply ℝ V w₀)) ∘L lsmul ℝ ℝ := by
    ext c; simp [B, C_sm]
  change (∫ᵛ θ, C_sm (Real.exp (lam * θ)) ∂[B; μs]) =
    (ContinuousLinearMap.apply ℝ V w₀) (∫ᵛ θ, Real.exp (lam * θ) ∂[lsmul ℝ ℝ; μs])
  rw [h1, h2, hcbm]

private lemma norm_stieltjesExp_comp_scatter_le {J : Type*} {r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax) (hr : ∀ j : J, 0 < r j)
    (hr_bdd : BddAbove (Set.range r))
    {β : J → ℝ × ℝ → ℝ} (hβ : ∀ j : J, MemLp (β j) ⊤ (velocityPairMeasure vmin vmax))
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    (lam : ℝ) (j : J) :
    ‖(invVelCLM hvmin hv).comp ((stieltjesExpCLM η r j lam).comp
        (fluxScatterCLM hvmin hv hβ j))‖ ≤
      max 0 (Real.exp (|lam| * max 0 (rSup r)) * varSup η r *
        (betaSup vmin vmax β * vmax * ((vmax - vmin) / vmin))) := by
  have hBl : ‖(lsmul ℝ ℝ : ℝ →L[ℝ]
      (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax) →L[ℝ]
      (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax))‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun T ↦ by simp [norm_smul]
  have hvar_j : (delayVectorMeasure η r j).variation.real (Set.Icc (-(r j)) 0) ≤ varSup η r :=
    ((ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))).trans
      (ENNReal.toReal_mono (hη.bv j)
        (variation_delayVectorMeasure_univ_le (hr j).le (hη.bv j)))).trans
      (le_varSup hvar_bdd j)
  have hst : ‖stieltjesExpCLM η r j lam‖ ≤ Real.exp (|lam| * max 0 (rSup r)) * varSup η r := by
    rw [stieltjesExpCLM_def]
    refine (VectorMeasure.norm_setIntegral_le_of_norm_le_const
      (μ := delayVectorMeasure η r j) (B := lsmul ℝ ℝ) (s := Set.Icc (-(r j)) 0)
      (C := Real.exp (|lam| * max 0 (rSup r))) fun θ hθ ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        refine Real.exp_le_exp.mpr ?_
        calc lam * θ ≤ |lam| * |θ| := (le_abs_self _).trans_eq (abs_mul _ _)
          _ ≤ |lam| * r j := by gcongr; rw [abs_le]; exact ⟨hθ.1, hθ.2.trans (hr j).le⟩
          _ ≤ |lam| * max 0 (rSup r) := by
              gcongr; exact (le_rSup hr_bdd j).trans (le_max_right _ _)).trans ?_
    calc Real.exp (|lam| * max 0 (rSup r)) * ‖_‖ * _
        ≤ Real.exp (|lam| * max 0 (rSup r)) * 1 * varSup η r :=
          mul_le_mul (mul_le_mul_of_nonneg_left hBl (Real.exp_nonneg _)) hvar_j
            ENNReal.toReal_nonneg (mul_nonneg (Real.exp_nonneg _) zero_le_one)
      _ = Real.exp (|lam| * max 0 (rSup r)) * varSup η r := by ring
  have hcomp :
      ‖(stieltjesExpCLM η r j lam).comp (fluxScatterCLM hvmin hv hβ j)‖ ≤
        Real.exp (|lam| * max 0 (rSup r)) * varSup η r *
          (betaSup vmin vmax β * vmax * (vmax - vmin)) :=
    (opNorm_comp_le _ _).trans (mul_le_mul hst
      (norm_fluxScatterCLM_le hvmin hv hβ hβ_bdd j) (norm_nonneg _)
      (mul_nonneg (Real.exp_nonneg _)
        (le_trans ENNReal.toReal_nonneg (le_varSup hvar_bdd j))))
  have h1 : ‖(invVelCLM hvmin hv).comp ((stieltjesExpCLM η r j lam).comp
      (fluxScatterCLM hvmin hv hβ j))‖ ≤
      vmin⁻¹ * (Real.exp (|lam| * max 0 (rSup r)) * varSup η r *
        (betaSup vmin vmax β * vmax * (vmax - vmin))) :=
    (opNorm_comp_le _ _).trans (mul_le_mul (norm_invVelCLM_le hvmin hv) hcomp (norm_nonneg _)
      (inv_nonneg.mpr hvmin.le))
  refine (h1.trans_eq ?_).trans (le_max_right _ _)
  ring

/-- Bounded linear operator $L \circ e_\lambda : \bm{\ell}(V) \toL[\mathbb{R}] \bm{\ell}(V)$. -/
noncomputable def delayExpCLM {J : Type*} {r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax) (hr : ∀ j : J, 0 < r j)
    (hr_bdd : BddAbove (Set.range r))
    {β : J → ℝ × ℝ → ℝ} (hβ : ∀ j : J, MemLp (β j) ⊤ (velocityPairMeasure vmin vmax))
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    (lam : ℝ) :
    JunctionSpace J vmin vmax →L[ℝ] JunctionSpace J vmin vmax :=
  diagLpOneCLM
    (fun j ↦ (invVelCLM hvmin hv).comp
      ((stieltjesExpCLM η r j lam).comp (fluxScatterCLM hvmin hv hβ j)))
    (max 0 (Real.exp (|lam| * max 0 (rSup r)) * varSup η r *
      (betaSup vmin vmax β * vmax * ((vmax - vmin) / vmin))))
    (le_max_left _ _)
    (norm_stieltjesExp_comp_scatter_le hvmin hv hr hr_bdd hβ hβ_bdd hη hvar_bdd lam)

/-- Coordinate evaluation of `delayExpCLM`. -/
@[simp, grind =]
theorem delayExpCLM_apply {J : Type*} {r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax) (hr : ∀ j : J, 0 < r j)
    (hr_bdd : BddAbove (Set.range r))
    {β : J → ℝ × ℝ → ℝ} (hβ : ∀ j : J, MemLp (β j) ⊤ (velocityPairMeasure vmin vmax))
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    (lam : ℝ) (h : JunctionSpace J vmin vmax) (j : J) :
    delayExpCLM hvmin hv hr hr_bdd hβ hβ_bdd hη hvar_bdd lam h j =
      invVelCLM hvmin hv (stieltjesExpCLM η r j lam (fluxScatterCLM hvmin hv hβ j (h j))) :=
  diagLpOneCLM_apply _ _ _ _ h j

/-! ### 3. Edge Exponential Transport Lift `XiCLM` and Boundary Operators -/

private lemma exp_setIntegral_Ioc_eq {L : ℝ} (hL : 0 ≤ L) {a : ℝ → ℝ}
    (ha : IntegrableOn a (Set.Ioc 0 L) volume) {x : ℝ} (hx : x ∈ Set.Icc 0 L) :
    Real.exp (∫ y in Set.Ioc 0 x, a y) =
      1 + ∫ y in Set.Ioc 0 x, a y * Real.exp (∫ s in Set.Ioc 0 y, a s) := by
  have ha_int : IntervalIntegrable a volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hL).mpr ha
  let A : ℝ → ℝ := fun z ↦ ∫ y in (0 : ℝ)..z, a y
  have hA_ac : AbsolutelyContinuousOnInterval A 0 L :=
    ha_int.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  obtain ⟨R, hR⟩ := (isCompact_uIcc.image_of_continuousOn hA_ac.continuousOn).bddAbove
  have hlip_im : LipschitzOnWith (Real.exp R).toNNReal Real.exp (A '' uIcc 0 L) :=
    (Convex.lipschitzOnWith_of_nnNorm_deriv_le (fun _ _ ↦ Real.differentiableAt_exp)
      (fun z (hz : z ≤ R) ↦ by
        rw [← NNReal.coe_le_coe, Real.deriv_exp, coe_nnNorm,
          Real.norm_of_nonneg (Real.exp_nonneg _), Real.coe_toNNReal _ (Real.exp_nonneg _)]
        exact Real.exp_le_exp.mpr hz) (convex_Iic R)).mono (fun _ hw ↦ hR hw)
  have hE_ac : AbsolutelyContinuousOnInterval (Real.exp ∘ A) 0 x :=
    (hlip_im.comp_absolutelyContinuousOnInterval (mapsTo_image A (uIcc 0 L)) hA_ac).mono
      (by rw [uIcc_of_le hx.1, uIcc_of_le hL]; exact Icc_subset_Icc_right hx.2)
  have hftc := hE_ac.integral_deriv_eq_sub
  have hE0 : (Real.exp ∘ A) 0 = 1 := by simp [A]
  have hEx : (Real.exp ∘ A) x = Real.exp (∫ y in Set.Ioc 0 x, a y) := by
    simp [A, intervalIntegral.integral_of_le hx.1]
  rw [hEx, hE0] at hftc
  rw [← sub_eq_iff_eq_add', ← hftc, intervalIntegral.integral_of_le hx.1]
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  filter_upwards [ha_int.ae_hasDerivAt_integral] with y hy
  intro hy_in
  have hd : HasDerivAt (Real.exp ∘ A) (Real.exp (A y) * a y) y :=
    (Real.hasDerivAt_exp (A y)).comp y (hy (by rw [uIcc_of_le hL]; exact ⟨hy_in.1.le,
      hy_in.2.trans hx.2⟩) 0 (by rw [uIcc_of_le hL]; exact ⟨le_rfl, hL⟩))
  rw [hd.deriv, show A y = ∫ s in Set.Ioc 0 y, a s from intervalIntegral.integral_of_le hy_in.1.le,
    mul_comm]

/-- Measurability and a.e. bound of `(lam + q j (x, v)) / v` on `edgeMeasure`. -/
theorem damping_rate_meas_and_bdd {J : Type*} {l : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) {q β : J → ℝ × ℝ → ℝ}
    (hcoeff : KineticCoeffAssumptions l vmin vmax q β) (lam : ℝ) (j : J) :
    let γ₁ := Classical.choose hcoeff.q_bounded
    let γ₂ := Classical.choose (Classical.choose_spec hcoeff.q_bounded)
    AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (lam + q j p) / p.2) (edgeMeasure (l j) vmin vmax) ∧
      ∀ᵐ p ∂(edgeMeasure (l j) vmin vmax),
        |(lam + q j p) / p.2| ≤ (|lam| + max |γ₁| |γ₂|) / vmin := by
  let γ₁ := Classical.choose hcoeff.q_bounded
  let γ₂ := Classical.choose (Classical.choose_spec hcoeff.q_bounded)
  have hγ := Classical.choose_spec (Classical.choose_spec hcoeff.q_bounded)
  have hinv : AEStronglyMeasurable (fun v : ℝ ↦ v⁻¹) (velocityMeasure vmin vmax) :=
    ContinuousOn.aestronglyMeasurable
      (continuousOn_id.inv₀ fun v (hv : v ∈ Set.Icc vmin vmax) ↦ (hvmin.trans_le hv.1).ne')
      measurableSet_Icc
  refine ⟨((aestronglyMeasurable_const.add (hcoeff.q_measurable j)).mul hinv.comp_snd).congr
    (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm), ?_⟩
  filter_upwards [hγ j, ae_edge_of_ae_velocity (lj := l j)
    (ae_restrict_mem measurableSet_Icc)] with p hqp hpv
  rw [abs_div, abs_of_pos (hvmin.trans_le hpv.1)]
  refine div_le_div₀ (by positivity) ((abs_add_le _ _).trans ?_) hvmin hpv.1
  gcongr; rw [abs_le]
  exact ⟨by linarith [le_abs_self (-γ₁), abs_neg γ₁, le_max_left |γ₁| |γ₂|],
    by linarith [le_abs_self γ₂, le_max_right |γ₁| |γ₂|]⟩

private lemma xiKernel_meas_and_bdd {J : Type*} {l : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hl_bdd : BddAbove (Set.range l))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (lam : ℝ) (j : J) :
    let γ₁ := Classical.choose hcoeff.q_bounded
    let γ₂ := Classical.choose (Classical.choose_spec hcoeff.q_bounded)
    let C_exp := Real.exp (((|lam| + max |γ₁| |γ₂|) / vmin) * max 0 (lSup l))
    AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ Real.exp (-∫ y in Set.Ioc 0 p.1, (lam + q j (y, p.2)) / p.2))
      (edgeMeasure (l j) vmin vmax) ∧
    ∀ᵐ p ∂(edgeMeasure (l j) vmin vmax),
      |Real.exp (-∫ y in Set.Ioc 0 p.1, (lam + q j (y, p.2)) / p.2)| ≤ C_exp := by
  let γ₁ := Classical.choose hcoeff.q_bounded
  let γ₂ := Classical.choose (Classical.choose_spec hcoeff.q_bounded)
  let C_m : ℝ := (|lam| + max |γ₁| |γ₂|) / vmin
  refine ⟨Real.continuous_exp.comp_aestronglyMeasurable <|
    (aestronglyMeasurable_volterra (damping_rate_meas_and_bdd hvmin hcoeff lam j).1
      ((measurableSet_Ioi.preimage measurable_snd).inter
        (isClosed_le continuous_snd continuous_fst).measurableSet)
      (fun _ hx _ hy ↦ ⟨hy.1.le, hy.2.trans hx.2.le⟩)).neg, ?_⟩
  have hqv : ∀ᵐ v ∂(velocityMeasure vmin vmax),
      ∀ᵐ y ∂(volume.restrict (Set.Ioo 0 (l j))), |(lam + q j (y, v)) / v| ≤ C_m :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
      (damping_rate_meas_and_bdd hvmin hcoeff lam j).2)
  filter_upwards [ae_edge_of_ae_velocity (lj := l j) hqv,
    MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (ae_restrict_mem isOpen_Ioo.measurableSet)] with p hqp hpin
  rw [abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr ?_
  have hsub : Set.Ioc 0 p.1 ⊆ Set.Icc 0 (l j) := fun _ hy ↦ ⟨hy.1.le, hy.2.trans hpin.2.le⟩
  calc (-∫ y in Set.Ioc 0 p.1, (lam + q j (y, p.2)) / p.2)
      ≤ ‖∫ y in Set.Ioc 0 p.1, (lam + q j (y, p.2)) / p.2‖ :=
        (neg_le_abs _).trans_eq (Real.norm_eq_abs _).symm
    _ ≤ ∫ y in Set.Ioc 0 p.1, ‖(lam + q j (y, p.2)) / p.2‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ in Set.Ioc 0 p.1, C_m := by
        rw [restrict_eq_restrict_Ioo_of_subset_Icc measurableSet_Ioc hsub]
        exact integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _)
          (ae_restrict_of_ae (hqp.mono fun y hy ↦ by
            change ‖(lam + q j (y, p.2)) / p.2‖ ≤ C_m; rwa [Real.norm_eq_abs]))
    _ = C_m * p.1 := by
        rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal hpin.1.le, smul_eq_mul, mul_comm]
    _ ≤ C_m * max 0 (lSup l) := by
        gcongr; exact hpin.2.le.trans ((le_lSup hl_bdd j).trans (le_max_right _ _))

/-- Edge exponential transport lift $\Xi_\lambda : \bm{\ell}(V) \toL[\mathbb{R}] X^{\mathsf{e}}$. -/
noncomputable def XiCLM {J : Type*} {l : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hl : ∀ j : J, 0 ≤ l j) (hl_bdd : BddAbove (Set.range l))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β) (lam : ℝ) :
    JunctionSpace J vmin vmax →L[ℝ] EdgeSpace J l vmin vmax :=
  let γ₁ := Classical.choose hcoeff.q_bounded
  let γ₂ := Classical.choose (Classical.choose_spec hcoeff.q_bounded)
  let C_exp := Real.exp (((|lam| + max |γ₁| |γ₂|) / vmin) * max 0 (lSup l))
  diagLpOneCLM
    (fun j ↦ liftSndMulL1CLM _ (xiKernel_meas_and_bdd hvmin hl_bdd hcoeff lam j).1
      C_exp (Real.exp_nonneg _) (xiKernel_meas_and_bdd hvmin hl_bdd hcoeff lam j).2)
    (max 0 (lSup l) * C_exp) (mul_nonneg (le_max_left _ _) (Real.exp_nonneg _))
    (fun j ↦ (norm_liftSndMulL1CLM_le _ _ _ _ _).trans <| by
      rw [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal (hl j)]
      exact mul_le_mul_of_nonneg_right ((le_lSup hl_bdd j).trans (le_max_right _ _))
        (Real.exp_nonneg _))

/-- Almost-everywhere evaluation of `XiCLM`. -/
theorem XiCLM_coeFn {J : Type*} {l : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hl : ∀ j : J, 0 ≤ l j) (hl_bdd : BddAbove (Set.range l))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β) (lam : ℝ)
    (g : JunctionSpace J vmin vmax) (j : J) :
    (XiCLM hvmin hl hl_bdd hcoeff lam g j : ℝ × ℝ → ℝ) =ᵐ[edgeMeasure (l j) vmin vmax]
      fun p ↦ Real.exp (-∫ y in Set.Ioc 0 p.1, (lam + q j (y, p.2)) / p.2) * g j p.2 := by
  have hdef : XiCLM hvmin hl hl_bdd hcoeff lam g j = liftSndMulL1CLM _
      (xiKernel_meas_and_bdd hvmin hl_bdd hcoeff lam j).1 _ (Real.exp_nonneg _)
      (xiKernel_meas_and_bdd hvmin hl_bdd hcoeff lam j).2 (g j) :=
    diagLpOneCLM_apply _ _ _ _ g j
  rw [hdef]
  exact liftSndMulL1CLM_coeFn _ _ _ _ _ (g j)

/-- Positivity of `XiCLM`. -/
theorem XiCLM_nonneg {J : Type*} {l : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hl : ∀ j : J, 0 ≤ l j) (hl_bdd : BddAbove (Set.range l))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β) (lam : ℝ)
    {g : JunctionSpace J vmin vmax} (hg : 0 ≤ g) :
    0 ≤ XiCLM hvmin hl hl_bdd hcoeff lam g := by
  rw [lp.nonneg_iff] at hg ⊢
  intro j; rw [← Lp.coeFn_nonneg]
  filter_upwards [XiCLM_coeFn hvmin hl hl_bdd hcoeff lam g j,
    ae_edge_of_ae_velocity (lj := l j) ((Lp.coeFn_nonneg (g j)).mpr (hg j))] with p hp hgp
  rw [hp, Pi.zero_apply]; exact mul_nonneg (Real.exp_nonneg _) hgp

/-- `XiCLM ... lam g` lies in `EdgeACDomain` with zero-trace `g`, transport action `lam • XiCLM`,
and endpoint trace `exp(-∫_0^{l_j} (lam + q_j(y, v))/v dy) * g_j(v)`. -/
theorem mem_domain_and_apply_XiCLM {J : Type*} {l : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hl : ∀ j : J, 0 < l j) (hl_bdd : BddAbove (Set.range l))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β) (lam : ℝ)
    (g : JunctionSpace J vmin vmax) :
    ∃ hXi : XiCLM hvmin (fun j ↦ (hl j).le) hl_bdd hcoeff lam g ∈ EdgeACDomain J l vmin vmax,
      edgeTraceZero hl ⟨XiCLM hvmin (fun j ↦ (hl j).le) hl_bdd hcoeff lam g, hXi⟩ = g ∧
      edgeTransportOp hl hcoeff ⟨XiCLM hvmin (fun j ↦ (hl j).le) hl_bdd hcoeff lam g,
        by rw [edgeTransportOp_domain]; exact hXi⟩ =
        lam • XiCLM hvmin (fun j ↦ (hl j).le) hl_bdd hcoeff lam g ∧
      ∀ j : J, (edgeTraceEnd hl ⟨XiCLM hvmin (fun k ↦ (hl k).le) hl_bdd hcoeff lam g, hXi⟩ j :
        ℝ → ℝ) =ᵐ[velocityMeasure vmin vmax]
        fun v ↦ Real.exp (-∫ y in Set.Ioc 0 (l j), (lam + q j (y, v)) / v) * g j v := by
  let hl0 : ∀ j : J, 0 ≤ l j := fun j ↦ (hl j).le
  let f := XiCLM hvmin hl0 hl_bdd hcoeff lam g
  let γ₁ := Classical.choose hcoeff.q_bounded
  let γ₂ := Classical.choose (Classical.choose_spec hcoeff.q_bounded)
  let C_m : ℝ := (|lam| + max |γ₁| |γ₂|) / vmin
  have hm_meas : ∀ j : J, AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ -((lam + q j p) / p.2)) (edgeMeasure (l j) vmin vmax) :=
    fun j ↦ (damping_rate_meas_and_bdd hvmin hcoeff lam j).1.neg
  have hm_bdd : ∀ j : J, ∀ᵐ p ∂(edgeMeasure (l j) vmin vmax),
      |-((lam + q j p) / p.2)| ≤ C_m := fun j ↦
    (damping_rate_meas_and_bdd hvmin hcoeff lam j).2.mono fun _ hp ↦ by rwa [abs_neg]
  let df := edgeMultiplierCLM (fun j p ↦ -((lam + q j p) / p.2)) hm_meas C_m (by positivity)
    hm_bdd f
  have hq_int_v : ∀ j : J, ∀ᵐ v ∂(velocityMeasure vmin vmax),
      IntegrableOn (fun y ↦ -((lam + q j (y, v)) / v)) (Set.Ioc 0 (l j)) volume := fun j ↦ by
    filter_upwards [((integrable_const C_m).mono' (hm_meas j)
      ((hm_bdd j).mono fun _ hp ↦ by rwa [Real.norm_eq_abs])).prod_left_ae] with v hv
    have heq : volume.restrict (Set.Ioc 0 (l j)) = volume.restrict (Set.Ioo 0 (l j)) :=
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
    rwa [IntegrableOn, heq]
  have hrep : IsEdgeACRep f g df := by
    intro j
    filter_upwards [XiCLM_coeFn hvmin hl0 hl_bdd hcoeff lam g j,
      ae_edge_of_ae_velocity (lj := l j)
        (ae_slice_eq_of_ae_prod (edgeMultiplierCLM_coeFn _ hm_meas C_m (by positivity) hm_bdd f j)),
      ae_edge_of_ae_velocity (lj := l j)
        (ae_slice_eq_of_ae_prod ((XiCLM_coeFn hvmin hl0 hl_bdd hcoeff lam g j).mono
          fun p hp ↦ congrArg (-((lam + q j p) / p.2) * ·) hp)),
      ae_edge_of_ae_velocity (lj := l j) (hq_int_v j),
      MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
        (ae_restrict_mem isOpen_Ioo.measurableSet)] with p hfp hsl1 hsl2 hqv hpin
    have hsub : Set.Ioc 0 p.1 ⊆ Set.Icc 0 (l j) := fun _ hy ↦ ⟨hy.1.le, hy.2.trans hpin.2.le⟩
    change f j p = g j p.2 + ∫ y in Set.Ioc 0 p.1, df j (y, p.2)
    rw [hfp, hsl1 (Set.Ioc 0 p.1) measurableSet_Ioc hsub]
    have hsl2' := hsl2 (Set.Ioc 0 p.1) measurableSet_Ioc hsub
    rw [hsl2']
    have hexp_eq := exp_setIntegral_Ioc_eq (hl j).le hqv ⟨hpin.1.le, hpin.2.le⟩
    have hneg_int : ∀ z : ℝ, (∫ y in Set.Ioc 0 z, -((lam + q j (y, p.2)) / p.2)) =
        -∫ y in Set.Ioc 0 z, (lam + q j (y, p.2)) / p.2 := fun _ ↦ integral_neg _
    rw [hneg_int p.1] at hexp_eq
    calc Real.exp (-∫ y in Set.Ioc 0 p.1, (lam + q j (y, p.2)) / p.2) * g j p.2
        = (1 + ∫ y in Set.Ioc 0 p.1, -((lam + q j (y, p.2)) / p.2) *
            Real.exp (-∫ s in Set.Ioc 0 y, (lam + q j (s, p.2)) / p.2)) * g j p.2 := by
          rw [hexp_eq]; congr 2; exact setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ by
            rw [hneg_int y]
      _ = g j p.2 + ∫ y in Set.Ioc 0 p.1, -((lam + q j (y, p.2)) / p.2) *
            (Real.exp (-∫ s in Set.Ioc 0 y, (lam + q j (s, p.2)) / p.2) * g j p.2) := by
          rw [add_mul, one_mul, ← integral_mul_const]
          congr 1; exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
  obtain ⟨hXi, htr, hder⟩ := edgeTraceZero_and_edgeDeriv_eq_of_isEdgeACRep hl hrep
  refine ⟨hXi, htr, ?_, fun j ↦ ?_⟩
  · refine lp.ext <| funext fun j ↦ Lp.ext_iff.mpr <| ?_
    filter_upwards [edgeTransportOp_coeFn hl hcoeff ⟨f, hXi⟩ j,
      Lp.coeFn_smul lam (f j),
      edgeMultiplierCLM_coeFn _ hm_meas C_m (by positivity) hm_bdd f j,
      ae_edge_of_ae_velocity (lj := l j) (ae_restrict_mem measurableSet_Icc)]
      with p htop hsm hdf hpv
    have hv_ne : p.2 ≠ 0 := (hvmin.trans_le hpv.1).ne'
    change ((edgeTransportOp hl hcoeff)
      ⟨f, by rw [edgeTransportOp_domain]; exact hXi⟩ j : ℝ × ℝ → ℝ) p = (lam • f) j p
    have hsm' : (lam • f) j p = lam * f j p := by
      change (lam • f j) p = _
      rw [hsm, Pi.smul_apply, smul_eq_mul]
    rw [htop, hsm', show edgeDeriv hl ⟨f, hXi⟩ = df from hder, hdf]
    field_simp [hv_ne]; ring
  · filter_upwards [edgeTraceEnd_coeFn hl ⟨f, hXi⟩ j,
      ae_slice_eq_of_ae_prod (edgeMultiplierCLM_coeFn _ hm_meas C_m (by positivity) hm_bdd f j),
      ae_slice_eq_of_ae_prod ((XiCLM_coeFn hvmin hl0 hl_bdd hcoeff lam g j).mono
        fun p hp ↦ congrArg (-((lam + q j p) / p.2) * ·) hp),
      hq_int_v j] with v hend hsl1 hsl2 hqv
    rw [hend, htr, show edgeDeriv hl ⟨f, hXi⟩ = df from hder,
      hsl1 (Set.Ioc 0 (l j)) measurableSet_Ioc Ioc_subset_Icc_self]
    have hsl2' := hsl2 (Set.Ioc 0 (l j)) measurableSet_Ioc Ioc_subset_Icc_self
    rw [hsl2']
    have hexp_eq := exp_setIntegral_Ioc_eq (hl j).le hqv ⟨(hl j).le, le_rfl⟩
    have hneg_int : ∀ z : ℝ, (∫ y in Set.Ioc 0 z, -((lam + q j (y, v)) / v)) =
        -∫ y in Set.Ioc 0 z, (lam + q j (y, v)) / v := fun _ ↦ integral_neg _
    rw [hneg_int (l j)] at hexp_eq
    have hmul : (∫ y in Set.Ioc 0 (l j), -((lam + q j (y, v)) / v) *
          (Real.exp (-∫ s in Set.Ioc 0 y, (lam + q j (s, v)) / v) * g j v)) =
        (∫ y in Set.Ioc 0 (l j), -((lam + q j (y, v)) / v) *
          Real.exp (∫ s in Set.Ioc 0 y, -((lam + q j (s, v)) / v))) * g j v := by
      rw [← integral_mul_const]
      exact setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ by rw [hneg_int y]; ring
    rw [hmul]; linarith [congrArg (· * g j v) hexp_eq]

/-- Routing trace operator $\mathcal{F} : D(\tilde{A}_{\mathsf{e}}) \toₗ[\mathbb{R}]
\bm{\ell}(V)$. -/
noncomputable def routingTraceF {J : Type*} {l : J → ℝ} {vmin vmax : ℝ}
    (hl : ∀ j : J, 0 < l j) {M : J → J → ℝ} (hM : HasColumnL1Bound M) :
    EdgeACDomain J l vmin vmax →ₗ[ℝ] JunctionSpace J vmin vmax :=
  (routingCLM vmin vmax M hM).toLinearMap.comp (edgeTraceEnd hl)

/-- Definitional evaluation of `routingTraceF`. -/
@[simp, grind =]
theorem routingTraceF_apply {J : Type*} {l : J → ℝ} {vmin vmax : ℝ}
    (hl : ∀ j : J, 0 < l j) {M : J → J → ℝ} (hM : HasColumnL1Bound M)
    (f : EdgeACDomain J l vmin vmax) :
    routingTraceF hl hM f = routingCLM vmin vmax M hM (edgeTraceEnd hl f) := by rfl

private lemma endKernel_meas_and_bdd {J : Type*} {l : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hl : ∀ j : J, 0 < l j) (hl_bdd : BddAbove (Set.range l))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (lam : ℝ) (j : J) :
    let γ₁ := Classical.choose hcoeff.q_bounded
    let γ₂ := Classical.choose (Classical.choose_spec hcoeff.q_bounded)
    let C_end := Real.exp (((|lam| + max |γ₁| |γ₂|) / vmin) * max 0 (lSup l))
    AEStronglyMeasurable
      (fun v : ℝ ↦ Real.exp (-∫ y in Set.Ioc 0 (l j), (lam + q j (y, v)) / v))
      (velocityMeasure vmin vmax) ∧
    ∀ᵐ v ∂(velocityMeasure vmin vmax),
      |Real.exp (-∫ y in Set.Ioc 0 (l j), (lam + q j (y, v)) / v)| ≤ C_end := by
  let γ₁ := Classical.choose hcoeff.q_bounded
  let γ₂ := Classical.choose (Classical.choose_spec hcoeff.q_bounded)
  let C_m : ℝ := (|lam| + max |γ₁| |γ₂|) / vmin
  have hq_int : Integrable (fun p : ℝ × ℝ ↦ (lam + q j p) / p.2) (edgeMeasure (l j) vmin vmax) :=
    (integrable_const C_m).mono' (damping_rate_meas_and_bdd hvmin hcoeff lam j).1
      ((damping_rate_meas_and_bdd hvmin hcoeff lam j).2.mono fun _ hp ↦ by rwa [Real.norm_eq_abs])
  have heq : volume.restrict (Set.Ioc 0 (l j)) = volume.restrict (Set.Ioo 0 (l j)) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
  refine ⟨Real.continuous_exp.comp_aestronglyMeasurable
    (((memLp_one_iff_integrable.mpr hq_int.integral_prod_right).aestronglyMeasurable.congr
      (Eventually.of_forall fun v ↦ by
        change ∫ y in Set.Ioo 0 (l j), (lam + q j (y, v)) / v =
          ∫ y in Set.Ioc 0 (l j), (lam + q j (y, v)) / v
        rw [heq])).neg), ?_⟩
  have hqv : ∀ᵐ v ∂(velocityMeasure vmin vmax),
      ∀ᵐ y ∂(volume.restrict (Set.Ioo 0 (l j))), |(lam + q j (y, v)) / v| ≤ C_m :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
      (damping_rate_meas_and_bdd hvmin hcoeff lam j).2)
  filter_upwards [hqv] with v hqp
  rw [abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr ?_
  calc (-∫ y in Set.Ioc 0 (l j), (lam + q j (y, v)) / v)
      ≤ ‖∫ y in Set.Ioc 0 (l j), (lam + q j (y, v)) / v‖ :=
        (neg_le_abs _).trans_eq (Real.norm_eq_abs _).symm
    _ ≤ ∫ y in Set.Ioc 0 (l j), ‖(lam + q j (y, v)) / v‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ in Set.Ioc 0 (l j), C_m := by
        rw [restrict_eq_restrict_Ioo_of_subset_Icc measurableSet_Ioc Ioc_subset_Icc_self]
        exact integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _)
          (ae_restrict_of_ae (hqp.mono fun y hy ↦ by
            change ‖(lam + q j (y, v)) / v‖ ≤ C_m; rwa [Real.norm_eq_abs]))
    _ = C_m * l j := by
        rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal (hl j).le, smul_eq_mul, mul_comm]
    _ ≤ C_m * max 0 (lSup l) := by
        gcongr; exact (le_lSup hl_bdd j).trans (le_max_right _ _)

/-- Bounded endpoint attenuation operator $(g_j(v) \mapsto \exp(-\int_0^{l_j}
\frac{\lambda + q_j(y, v)}{v}\,dy) g_j(v))_{j \in J}$ on `JunctionSpace`. -/
noncomputable def xiEndCLM {J : Type*} {l : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hl : ∀ j : J, 0 < l j) (hl_bdd : BddAbove (Set.range l))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β) (lam : ℝ) :
    JunctionSpace J vmin vmax →L[ℝ] JunctionSpace J vmin vmax :=
  let γ₁ := Classical.choose hcoeff.q_bounded
  let γ₂ := Classical.choose (Classical.choose_spec hcoeff.q_bounded)
  let C_end := Real.exp (((|lam| + max |γ₁| |γ₂|) / vmin) * max 0 (lSup l))
  diagLpOneCLM
    (fun j ↦ mulL1CLM _ (endKernel_meas_and_bdd hvmin hl hl_bdd hcoeff lam j).1
      C_end (Real.exp_nonneg _) (endKernel_meas_and_bdd hvmin hl hl_bdd hcoeff lam j).2)
    C_end (Real.exp_nonneg _) (fun _ ↦ norm_mulL1CLM_le _ _ _ _ _)

/-- Almost-everywhere evaluation of `xiEndCLM`. -/
theorem xiEndCLM_coeFn {J : Type*} {l : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hl : ∀ j : J, 0 < l j) (hl_bdd : BddAbove (Set.range l))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β) (lam : ℝ)
    (g : JunctionSpace J vmin vmax) (j : J) :
    (xiEndCLM hvmin hl hl_bdd hcoeff lam g j : ℝ → ℝ) =ᵐ[velocityMeasure vmin vmax]
      fun v ↦ Real.exp (-∫ y in Set.Ioc 0 (l j), (lam + q j (y, v)) / v) * g j v := by
  have hdef : xiEndCLM hvmin hl hl_bdd hcoeff lam g j = mulL1CLM _
      (endKernel_meas_and_bdd hvmin hl hl_bdd hcoeff lam j).1 _ (Real.exp_nonneg _)
      (endKernel_meas_and_bdd hvmin hl hl_bdd hcoeff lam j).2 (g j) :=
    diagLpOneCLM_apply _ _ _ _ g j
  rw [hdef]
  exact mulL1CLM_coeFn _ _ _ _ _ (g j)

/-- Bounded operator $\mathcal{F} \circ \Xi_\lambda : \bm{\ell}(V) \toL[\mathbb{R}]
\bm{\ell}(V)$. -/
noncomputable def routingXiCLM {J : Type*} {l : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hl : ∀ j : J, 0 < l j) (hl_bdd : BddAbove (Set.range l))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (lam : ℝ) :
    JunctionSpace J vmin vmax →L[ℝ] JunctionSpace J vmin vmax :=
  (routingCLM vmin vmax M hM).comp (xiEndCLM hvmin hl hl_bdd hcoeff lam)

/-- Definitional evaluation of `routingXiCLM`. -/
@[simp, grind =]
theorem routingXiCLM_apply {J : Type*} {l : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hl : ∀ j : J, 0 < l j) (hl_bdd : BddAbove (Set.range l))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (lam : ℝ) (g : JunctionSpace J vmin vmax) :
    routingXiCLM hvmin hl hl_bdd hcoeff hM lam g =
      routingCLM vmin vmax M hM (xiEndCLM hvmin hl hl_bdd hcoeff lam g) := by rfl

/-- Identification `(routingXiCLM ... lam g) = routingTraceF ... (XiCLM ... lam g)`. -/
theorem routingXiCLM_eq_routingTraceF {J : Type*} {l : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hl : ∀ j : J, 0 < l j) (hl_bdd : BddAbove (Set.range l))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (lam : ℝ) (g : JunctionSpace J vmin vmax) :
    routingXiCLM hvmin hl hl_bdd hcoeff hM lam g =
      routingTraceF hl hM
        ⟨XiCLM hvmin (fun j ↦ (hl j).le) hl_bdd hcoeff lam g,
          (mem_domain_and_apply_XiCLM hvmin hl hl_bdd hcoeff lam g).choose⟩ := by
  dsimp only [routingXiCLM, routingTraceF, ContinuousLinearMap.comp_apply,
    LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  congr 1
  refine lp.ext <| funext fun j ↦ Lp.ext_iff.mpr ?_
  exact (xiEndCLM_coeFn hvmin hl hl_bdd hcoeff lam g j).trans
    ((mem_domain_and_apply_XiCLM hvmin hl hl_bdd hcoeff lam g).choose_spec.2.2 j).symm

/-- Maximal augmented differential operator $\tilde{A} := \mathrm{diag}(\tilde{A}_{\mathsf{e}},
\tilde{A}_\theta)$ on `NetworkStateSpace`. -/
noncomputable def networkMaxOp {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hl : ∀ j : J, 0 < l j) (hr : ∀ j : J, 0 < r j)
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β) :
    NetworkStateSpace J l r vmin vmax →ₗ.[ℝ] NetworkStateSpace J l r vmin vmax where
  domain :=
    { carrier := {ζ | ζ.fst ∈ EdgeACDomain J l vmin vmax ∧ ζ.snd ∈ HistoryACDomain J r vmin vmax}
      zero_mem' := ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
      add_mem' := fun h₁ h₂ ↦ ⟨Submodule.add_mem _ h₁.1 h₂.1, Submodule.add_mem _ h₁.2 h₂.2⟩
      smul_mem' := fun c _ h ↦ ⟨Submodule.smul_mem _ c h.1, Submodule.smul_mem _ c h.2⟩ }
  toFun :=
    { toFun := fun ζ ↦ WithLp.toLp 1
        (edgeTransportOp hl hcoeff ⟨ζ.1.fst, by rw [edgeTransportOp_domain]; exact ζ.2.1⟩,
         historyShiftOp hr ⟨ζ.1.snd, by rw [historyShiftOp_domain]; exact ζ.2.2⟩)
      map_add' := fun ζ₁ ζ₂ ↦ WithLp.ofLp_injective 1 <| Prod.ext
        ((edgeTransportOp hl hcoeff).map_add
          ⟨ζ₁.1.fst, by rw [edgeTransportOp_domain]; exact ζ₁.2.1⟩
          ⟨ζ₂.1.fst, by rw [edgeTransportOp_domain]; exact ζ₂.2.1⟩)
        ((historyShiftOp hr).map_add
          ⟨ζ₁.1.snd, by rw [historyShiftOp_domain]; exact ζ₁.2.2⟩
          ⟨ζ₂.1.snd, by rw [historyShiftOp_domain]; exact ζ₂.2.2⟩)
      map_smul' := fun c ζ ↦ WithLp.ofLp_injective 1 <| Prod.ext
        ((edgeTransportOp hl hcoeff).map_smul c
          ⟨ζ.1.fst, by rw [edgeTransportOp_domain]; exact ζ.2.1⟩)
        ((historyShiftOp hr).map_smul c
          ⟨ζ.1.snd, by rw [historyShiftOp_domain]; exact ζ.2.2⟩) }

/-- Membership characterization for `(networkMaxOp hl hr hcoeff).domain`. -/
@[simp]
theorem mem_networkMaxOp_domain_iff {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hl : ∀ j : J, 0 < l j) (hr : ∀ j : J, 0 < r j)
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (ζ : NetworkStateSpace J l r vmin vmax) :
    ζ ∈ (networkMaxOp hl hr hcoeff).domain ↔
      ζ.fst ∈ EdgeACDomain J l vmin vmax ∧ ζ.snd ∈ HistoryACDomain J r vmin vmax := by rfl

/-- Evaluation of `networkMaxOp`. -/
@[simp, grind =]
theorem networkMaxOp_apply {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hl : ∀ j : J, 0 < l j) (hr : ∀ j : J, 0 < r j)
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (ζ : (networkMaxOp hl hr hcoeff).domain) :
    networkMaxOp hl hr hcoeff ζ = WithLp.toLp 1
      (edgeTransportOp hl hcoeff ⟨ζ.1.fst, by rw [edgeTransportOp_domain]; exact ζ.2.1⟩,
       historyShiftOp hr ⟨ζ.1.snd, by rw [historyShiftOp_domain]; exact ζ.2.2⟩) := by rfl

/-- Network zero-trace boundary operator $G := \mathrm{diag}(\delta_0^{X^{\mathsf{e}}},
\delta_0^{X^o}) : D(\tilde{A}) \toₗ[\mathbb{R}] Y$. -/
noncomputable def networkTraceG {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hl : ∀ j : J, 0 < l j) (hr : ∀ j : J, 0 < r j)
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β) :
    (networkMaxOp hl hr hcoeff).domain →ₗ[ℝ] NetworkBoundarySpace J vmin vmax where
  toFun ζ := WithLp.toLp 1 (edgeTraceZero hl ⟨ζ.1.fst, ζ.2.1⟩, historyTraceZero hr ⟨ζ.1.snd, ζ.2.2⟩)
  map_add' ζ₁ ζ₂ := WithLp.ofLp_injective 1 <| Prod.ext
    ((edgeTraceZero hl).map_add ⟨ζ₁.1.fst, ζ₁.2.1⟩ ⟨ζ₂.1.fst, ζ₂.2.1⟩)
    ((historyTraceZero hr).map_add ⟨ζ₁.1.snd, ζ₁.2.2⟩ ⟨ζ₂.1.snd, ζ₂.2.2⟩)
  map_smul' c ζ := WithLp.ofLp_injective 1 <| Prod.ext
    ((edgeTraceZero hl).map_smul c ⟨ζ.1.fst, ζ.2.1⟩)
    ((historyTraceZero hr).map_smul c ⟨ζ.1.snd, ζ.2.2⟩)

/-- Evaluation of `networkTraceG`. -/
@[simp, grind =]
theorem networkTraceG_apply {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hl : ∀ j : J, 0 < l j) (hr : ∀ j : J, 0 < r j)
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (ζ : (networkMaxOp hl hr hcoeff).domain) :
    networkTraceG hl hr hcoeff ζ =
      WithLp.toLp 1
        (edgeTraceZero hl ⟨ζ.1.fst,
          ((mem_networkMaxOp_domain_iff hl hr hcoeff ζ.1).mp ζ.2).1⟩,
         historyTraceZero hr ⟨ζ.1.snd,
          ((mem_networkMaxOp_domain_iff hl hr hcoeff ζ.1).mp ζ.2).2⟩) := by rfl

/-- Network interconnection boundary operator $P : D(\tilde{A}) \toₗ[\mathbb{R}] Y$. -/
noncomputable def networkCouplingP {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax) (hl : ∀ j : J, 0 < l j) (hr : ∀ j : J, 0 < r j)
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) :
    (networkMaxOp hl hr hcoeff).domain →ₗ[ℝ] NetworkBoundarySpace J vmin vmax where
  toFun ζ := WithLp.toLp 1
    (delayOp hvmin hv hr hcoeff.β_memLp_top hβ_bdd hη hvar_bdd ⟨ζ.1.snd, ζ.2.2⟩,
     routingTraceF hl hM ⟨ζ.1.fst, ζ.2.1⟩)
  map_add' ζ₁ ζ₂ := WithLp.ofLp_injective 1 <| Prod.ext
    ((delayOp hvmin hv hr hcoeff.β_memLp_top hβ_bdd hη hvar_bdd).map_add
      ⟨ζ₁.1.snd, ζ₁.2.2⟩ ⟨ζ₂.1.snd, ζ₂.2.2⟩)
    ((routingTraceF hl hM).map_add ⟨ζ₁.1.fst, ζ₁.2.1⟩ ⟨ζ₂.1.fst, ζ₂.2.1⟩)
  map_smul' c ζ := WithLp.ofLp_injective 1 <| Prod.ext
    ((delayOp hvmin hv hr hcoeff.β_memLp_top hβ_bdd hη hvar_bdd).map_smul c ⟨ζ.1.snd, ζ.2.2⟩)
    ((routingTraceF hl hM).map_smul c ⟨ζ.1.fst, ζ.2.1⟩)

/-- Evaluation of `networkCouplingP`. -/
@[simp, grind =]
theorem networkCouplingP_apply {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hv : vmin ≤ vmax) (hl : ∀ j : J, 0 < l j) (hr : ∀ j : J, 0 < r j)
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M)
    (ζ : (networkMaxOp hl hr hcoeff).domain) :
    networkCouplingP hvmin hv hl hr hcoeff hβ_bdd hη hvar_bdd hM ζ =
      WithLp.toLp 1
        (delayOp hvmin hv hr hcoeff.β_memLp_top hβ_bdd hη hvar_bdd
           ⟨ζ.1.snd, ((mem_networkMaxOp_domain_iff hl hr hcoeff ζ.1).mp ζ.2).2⟩,
         routingTraceF hl hM
           ⟨ζ.1.fst, ((mem_networkMaxOp_domain_iff hl hr hcoeff ζ.1).mp ζ.2).1⟩) := by rfl

/-- Network boundary input operator $K := (M, 0)^\top : \bm{\ell}(V) \toL[\mathbb{R}] Y$. -/
@[expose] noncomputable def networkInputK {J : Type*} (vmin vmax : ℝ)
    (M : J → J → ℝ) (hM : HasColumnL1Bound M) :
    JunctionSpace J vmin vmax →L[ℝ] NetworkBoundarySpace J vmin vmax :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ WithLp.toLp 1 (routingCLM vmin vmax M hM u, 0)
      map_add' := fun u₁ u₂ ↦ WithLp.ofLp_injective 1 <|
        Prod.ext (map_add _ u₁ u₂) (zero_add 0).symm
      map_smul' := fun c u ↦ WithLp.ofLp_injective 1 <|
        Prod.ext (map_smul _ c u) (smul_zero c).symm }
    ‖routingCLM vmin vmax M hM‖
    (fun u ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, WithLp.prod_norm_eq_of_L1, WithLp.toLp_fst,
        WithLp.toLp_snd, norm_zero, add_zero]
      exact (routingCLM vmin vmax M hM).le_opNorm u)

/-- Dirichlet lift $D_\lambda(g, h) := (\Xi_\lambda g, e_\lambda h) : Y \toL[\mathbb{R}] X$. -/
@[expose] noncomputable def dirichletNetworkCLM {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hl : ∀ j : J, 0 ≤ l j) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 ≤ r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β) (lam : ℝ) :
    NetworkBoundarySpace J vmin vmax →L[ℝ] NetworkStateSpace J l r vmin vmax :=
  let Xl := XiCLM hvmin hl hl_bdd hcoeff lam
  let El := expLiftCLM (vmin := vmin) (vmax := vmax) hr hr_bdd lam
  LinearMap.mkContinuous
    { toFun := fun y ↦ WithLp.toLp 1 (Xl y.fst, El y.snd)
      map_add' := fun y₁ y₂ ↦ WithLp.ofLp_injective 1 <|
        Prod.ext (map_add Xl y₁.fst y₂.fst) (map_add El y₁.snd y₂.snd)
      map_smul' := fun c y ↦ WithLp.ofLp_injective 1 <|
        Prod.ext (map_smul Xl c y.fst) (map_smul El c y.snd) }
    (max ‖Xl‖ ‖El‖)
    (fun y ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, WithLp.prod_norm_eq_of_L1, WithLp.toLp_fst,
        WithLp.toLp_snd]
      calc ‖Xl y.fst‖ + ‖El y.snd‖
          ≤ ‖Xl‖ * ‖y.fst‖ + ‖El‖ * ‖y.snd‖ := add_le_add (Xl.le_opNorm _) (El.le_opNorm _)
        _ ≤ max ‖Xl‖ ‖El‖ * ‖y.fst‖ + max ‖Xl‖ ‖El‖ * ‖y.snd‖ :=
            add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
        _ = max ‖Xl‖ ‖El‖ * (‖y.fst‖ + ‖y.snd‖) := by ring)

/-- `networkTraceG` is surjective (`G(D_0 y) = y` for all `y ∈ Y`). -/
theorem networkTraceG_surjective {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
    (hvmin : 0 < vmin) (hl : ∀ j : J, 0 < l j) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β) :
    Function.Surjective (networkTraceG hl hr hcoeff) := fun y ↦ by
  obtain ⟨hXi, htr_e, -⟩ := mem_domain_and_apply_XiCLM hvmin hl hl_bdd hcoeff 0 y.fst
  exact ⟨⟨dirichletNetworkCLM hvmin (fun j ↦ (hl j).le) hl_bdd (fun j ↦ (hr j).le) hr_bdd
      hcoeff 0 y, ⟨hXi, expLiftCLM_mem_domain hr hr_bdd 0 y.snd⟩⟩,
    WithLp.ofLp_injective 1 <| Prod.ext htr_e (historyTraceZero_expLiftCLM hr hr_bdd 0 y.snd)⟩

/-- Boundary feedback operator $P D_\lambda = \mathrm{blockAntiDiag}(L e_\lambda, \mathcal{F}
\Xi_\lambda)$ on `NetworkBoundarySpace`. -/
@[expose] noncomputable def boundaryFeedbackCLM {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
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
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (lam : ℝ) :
    NetworkBoundarySpace J vmin vmax →L[ℝ] NetworkBoundarySpace J vmin vmax :=
  blockAntiDiag
    (delayExpCLM hvmin hv hr hr_bdd hcoeff.β_memLp_top hβ_bdd hη hvar_bdd lam)
    (routingXiCLM hvmin hl hl_bdd hcoeff hM lam)

/-- Network transmission operator $\Lambda := (L e_0) \circ (\mathcal{F} \Xi_0) :
\bm{\ell}(V) \toL[\mathbb{R}] \bm{\ell}(V)$. -/
noncomputable def transmissionOp {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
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
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) :
    JunctionSpace J vmin vmax →L[ℝ] JunctionSpace J vmin vmax :=
  (delayExpCLM hvmin hv hr hr_bdd hcoeff.β_memLp_top hβ_bdd hη hvar_bdd 0).comp
    (routingXiCLM hvmin hl hl_bdd hcoeff hM 0)

/-- Evaluation of `transmissionOp`. -/
@[simp, grind =]
theorem transmissionOp_apply {J : Type*} {l r : J → ℝ} {vmin vmax : ℝ}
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
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) (g : JunctionSpace J vmin vmax) (j : J) :
    transmissionOp hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM g j =
      invVelCLM hvmin hv
        (stieltjesExpCLM η r j 0
          (fluxScatterCLM hvmin hv hcoeff.β_memLp_top j
            (routingXiCLM hvmin hl hl_bdd hcoeff hM 0 g j))) := by
  dsimp only [transmissionOp, ContinuousLinearMap.comp_apply]
  exact delayExpCLM_apply hvmin hv hr hr_bdd hcoeff.β_memLp_top hβ_bdd hη hvar_bdd 0 _ j

/-- Schur spectral-radius equivalence `gelfandRadius (P D_0) < 1 ↔ gelfandRadius Λ < 1`. -/
theorem gelfandRadius_boundaryFeedbackCLM_zero_lt_one_iff {J : Type*} {l r : J → ℝ}
    {vmin vmax : ℝ} (hvmin : 0 < vmin) (hv : vmin ≤ vmax)
    (hl : ∀ j : J, 0 < l j) (hl_bdd : BddAbove (Set.range l))
    (hr : ∀ j : J, 0 < r j) (hr_bdd : BddAbove (Set.range r))
    {q β : J → ℝ × ℝ → ℝ} (hcoeff : KineticCoeffAssumptions l vmin vmax q β)
    (hβ_bdd : BddAbove (Set.range fun j : J ↦
      (eLpNorm (β j) ⊤ (velocityPairMeasure vmin vmax)).toReal))
    {η : J → ℝ → (VelocitySpace vmin vmax →L[ℝ] VelocitySpace vmin vmax)}
    (hη : DelayMeasureAssumptions r vmin vmax η)
    (hvar_bdd : BddAbove (Set.range fun j : J ↦
      (eVariationOn (η j) (Set.Icc (-(r j)) 0)).toReal))
    {M : J → J → ℝ} (hM : HasColumnL1Bound M) :
    gelfandRadius
      (boundaryFeedbackCLM hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM 0) < 1 ↔
      gelfandRadius
        (transmissionOp hvmin hv hl hl_bdd hr hr_bdd hcoeff hβ_bdd hη hvar_bdd hM) < 1 :=
  gelfandRadius_blockAntiDiag_lt_one_iff
    (delayExpCLM hvmin hv hr hr_bdd hcoeff.β_memLp_top hβ_bdd hη hvar_bdd 0)
    (routingXiCLM hvmin hl hl_bdd hcoeff hM 0)

end Papers.arxiv_2604_11031

end
