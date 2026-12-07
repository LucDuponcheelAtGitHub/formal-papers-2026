module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph K. Miller, "A Formalization of the
   Mean-Field Derivation of the Vlasov Equation", arXiv:2607.08986 (v2),
   https://arxiv.org/abs/2607.08986. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_08986.TwoParamFlow
public import TauCeti.Analysis.ODE.DysonSeries

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Linearized Variational Equation and $C^1$ Regularity of the Two-Parameter Flow

This module establishes the Fréchet differentiability of the convolved force field under `AssW2`,
constructs the linearized Vlasov derivative `clampedVlasovFDeriv` and Dyson propagator
`fundamentalMatrix`, identifies $D_z \Phi_{s \to t}(z)$ with `fundamentalMatrix`, computes the
backward derivative $\partial_s \Phi_{s \to t}(z) = -D_z \Phi_{s \to t}(z)\,v(s, z)$, and proves
joint $C^1$ regularity $(s, z) \mapsto \Phi_{s \to t}(z)$ (`charFlow_inverse_joint_contDiff`) from
Joseph K. Miller, *A Formalization of the Mean-Field Derivation of the Vlasov Equation*
(`arXiv:2607.08986v2`).

## Main declarations

* `Papers.arxiv_2607_08986.clampedVlasovFDeriv` and
  `Papers.arxiv_2607_08986.fundamentalMatrix`: the Fréchet derivative of `clampedVlasovField`
  and the Dyson fundamental matrix $M(s, t, z)$ along the characteristic trajectory.
* `Papers.arxiv_2607_08986.hasFDerivAt_convolveFunctionMeasure` and
  `Papers.arxiv_2607_08986.contDiff_clampedVlasovField`: spatial $C^1$ differentiability of the
  mean-field force and vector field under `AssW2`.
* `Papers.arxiv_2607_08986.charFlow_hasFDerivAt_in_initialPoint`,
  `Papers.arxiv_2607_08986.charFlow_hasDerivAt_in_initialTime`, and
  `Papers.arxiv_2607_08986.charFlow_inverse_joint_contDiff`: differentiability in the initial
  point and initial time, and joint $C^1$ regularity of $(s, z) \mapsto \Phi_{s \to t}(z)$.

## Source correspondence

* Section 1.3 (`\label{ass:2}`), Section 3.4 (`\label{ssec:superposition}`), lines 969–1000 ->
  `clampedVlasovFDeriv`, `fundamentalMatrix`, `charFlow_hasFDerivAt_in_initialPoint`,
  `charFlow_hasDerivAt_in_initialTime`, `charFlow_inverse_joint_contDiff`
-/

public section

noncomputable section

open MeasureTheory Filter Topology Set Function intervalIntegral ContinuousLinearMap
open scoped ENNReal NNReal ContDiff

namespace Papers.arxiv_2607_08986

/-! ### Linearized Vlasov Field and Dyson Propagator -/

/-- The spatial-velocity Fréchet derivative $A(t, z)$ of `clampedVlasovField`. -/
def clampedVlasovFDeriv {d : ℕ} (gradW : PhysSpace d → PhysSpace d)
    (f : ℝ → Measure (PhaseSpace d)) (T : ℝ) (t : ℝ) (z : PhaseSpace d) :
    PhaseSpace d →L[ℝ] PhaseSpace d :=
  (ContinuousLinearMap.snd ℝ (PhysSpace d) (PhysSpace d)).prod
    (-((∫ y, fderiv ℝ gradW (z.1 - y) ∂(spatialMarginal (f (clampedTime T t)))).comp
      (ContinuousLinearMap.fst ℝ (PhysSpace d) (PhysSpace d))))

/-- Pointwise evaluation of `clampedVlasovFDeriv`. -/
@[simp]
theorem clampedVlasovFDeriv_apply {d : ℕ} (gradW : PhysSpace d → PhysSpace d)
    (f : ℝ → Measure (PhaseSpace d)) (T : ℝ) (t : ℝ) (z dz : PhaseSpace d) :
    clampedVlasovFDeriv gradW f T t z dz =
      (dz.2, -(∫ y, fderiv ℝ gradW (z.1 - y) ∂(spatialMarginal (f (clampedTime T t)))) dz.1) := by
  rfl

/-- **Fundamental matrix / Dyson linear propagator $M(s, t, z)$** along the characteristic
trajectory $\tau \mapsto \Phi_{s \to \tau}(z)$. -/
def fundamentalMatrix {d : ℕ} (gradW : PhysSpace d → PhysSpace d)
    (f : ℝ → Measure (PhaseSpace d)) (T : ℝ) (s t : ℝ) (z : PhaseSpace d) :
    PhaseSpace d →L[ℝ] PhaseSpace d :=
  TauCeti.dysonSeriesLeft
    (fun r ↦ clampedVlasovFDeriv gradW f T (s + r) (twoParamFlow gradW f T s (s + r) z))
    (t - s)

/-- Unfolding lemma for `fundamentalMatrix`. -/
theorem fundamentalMatrix_def {d : ℕ} (gradW : PhysSpace d → PhysSpace d)
    (f : ℝ → Measure (PhaseSpace d)) (T : ℝ) (s t : ℝ) (z : PhaseSpace d) :
    fundamentalMatrix gradW f T s t z =
      TauCeti.dysonSeriesLeft
        (fun r ↦ clampedVlasovFDeriv gradW f T (s + r) (twoParamFlow gradW f T s (s + r) z))
        (t - s) := by rfl

/-- At coinciding times $t = s$, `fundamentalMatrix` is the identity continuous linear map. -/
@[simp, grind =]
theorem fundamentalMatrix_self {d : ℕ} (gradW : PhysSpace d → PhysSpace d)
    (f : ℝ → Measure (PhaseSpace d)) (T : ℝ) (s : ℝ) (z : PhaseSpace d) :
    fundamentalMatrix gradW f T s s z = ContinuousLinearMap.id ℝ (PhaseSpace d) := by
  rw [fundamentalMatrix_def, sub_self, TauCeti.dysonSeriesLeft_zero]; rfl

private theorem continuous_comp_pair_sub {d : ℕ} {Y : Type*} [TopologicalSpace Y]
    (D : ((ℝ × ℝ) × PhaseSpace d) × ℝ → Y) (hD : Continuous D) :
    Continuous (fun p : (ℝ × ℝ) × PhaseSpace d ↦ D (p, p.1.2 - p.1.1)) :=
  hD.comp (continuous_id.prodMk (continuous_fst.snd.sub continuous_fst.fst))

private theorem continuous_fix_target {d : ℕ} {Y : Type*} [TopologicalSpace Y]
    (F : (ℝ × ℝ) × PhaseSpace d → Y) (hF : Continuous F) (t : ℝ) :
    Continuous (fun q : ℝ × PhaseSpace d ↦ F ((q.1, t), q.2)) :=
  hF.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)

private theorem continuous_smulRight_fst_add_comp_snd {d : ℕ}
    (V : ℝ × PhaseSpace d → PhaseSpace d) (hV : Continuous V)
    (M : ℝ × PhaseSpace d → (PhaseSpace d →L[ℝ] PhaseSpace d)) (hM : Continuous M) :
    Continuous (fun p : ℝ × PhaseSpace d ↦
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ (PhaseSpace d)) (V p)) +
        (M p).comp (ContinuousLinearMap.snd ℝ ℝ (PhaseSpace d))) :=
  ((ContinuousLinearMap.smulRightL ℝ (ℝ × PhaseSpace d) (PhaseSpace d)
    (ContinuousLinearMap.fst ℝ ℝ (PhaseSpace d))).continuous.comp hV).add
    (hM.clm_comp continuous_const)

/-! ### Variational Equation and Joint $C^1$ Regularity -/

section Variational

variable {d : ℕ} (W : PhysSpace d → ℝ) [AssW2 W]
  {gradW : PhysSpace d → PhysSpace d} (hgradW : ∀ x, gradW x = gradient W x)
  {L : NNReal} (hL : LipschitzWith L gradW)
  {f : ℝ → Measure (PhaseSpace d)} {T : ℝ} (hT : 0 ≤ T)
  (hf_mom : ∀ t ∈ Set.Icc (0 : ℝ) T, HasFiniteFirstMoment (f t))
  (hf_cont : ∀ x, Continuous (fun t ↦ convolveFunctionMeasure gradW (spatialMarginal (f t)) x))
  (hf_cont_deriv : ContinuousOn
    (fun p : ℝ × PhysSpace d ↦
      ∫ y, fderiv ℝ gradW (p.2 - y) ∂(spatialMarginal (f p.1)))
    (Set.Icc 0 T ×ˢ (Set.univ : Set (PhysSpace d))))

include W hgradW in
/-- Under `AssW2 W`, `gradW` is $C^1$ on `PhysSpace d`. -/
theorem contDiff_gradW_of_assW2 : ContDiff ℝ 1 gradW := by
  rw [show gradW = gradient W from funext hgradW]
  exact AssW2.contDiff_gradient W

include W hgradW hL in
/-- **Fréchet derivative of the spatial convolution force `convolveFunctionMeasure gradW ρ`.** -/
theorem hasFDerivAt_convolveFunctionMeasure {ρ : Measure (PhysSpace d)} [IsProbabilityMeasure ρ]
    (hρ : Integrable (fun y : PhysSpace d ↦ ‖y‖) ρ) (x₀ : PhysSpace d) :
    HasFDerivAt (convolveFunctionMeasure gradW ρ)
      (∫ y, fderiv ℝ gradW (x₀ - y) ∂ρ) x₀ := by
  have hcd : ContDiff ℝ 1 gradW := contDiff_gradW_of_assW2 W hgradW
  have hdiff : Differentiable ℝ gradW := hcd.differentiable one_ne_zero
  have hfn : convolveFunctionMeasure gradW ρ = fun x ↦ ∫ y, gradW (x - y) ∂ρ := by
    funext x; rw [convolveFunctionMeasure_def]
  rw [hfn]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x y ↦ gradW (x - y)) (F' := fun x y ↦ fderiv ℝ gradW (x - y))
    (bound := fun _ ↦ (L : ℝ)) (s := Set.univ) Filter.univ_mem
    (Eventually.of_forall fun x ↦
      (hL.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (integrable_sub_of_lipschitzWith hL hρ x₀)
    (((hcd.continuous_fderiv one_ne_zero).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun y _ _ ↦ norm_fderiv_le_of_lipschitz ℝ hL)
    (integrable_const (L : ℝ))
    (Eventually.of_forall fun y x _ ↦ by
      have hsub : HasFDerivAt (fun x' : PhysSpace d ↦ x' - y)
          (ContinuousLinearMap.id ℝ (PhysSpace d)) x := by
        simpa using (hasFDerivAt_id x).sub_const y
      exact ((hdiff (x - y)).hasFDerivAt.comp x hsub).congr_fderiv (ContinuousLinearMap.comp_id _))

include W hgradW hL hT hf_mom in
/-- `clampedVlasovField gradW f T t` has Fréchet derivative `clampedVlasovFDeriv gradW f T t z`. -/
theorem hasFDerivAt_clampedVlasovField (t : ℝ) (z : PhaseSpace d) :
    HasFDerivAt (clampedVlasovField gradW f T t)
      (clampedVlasovFDeriv gradW f T t z) z := by
  have hmom := hf_mom (clampedTime T t) (clampedTime_mem_Icc hT t)
  have : IsProbabilityMeasure (spatialMarginal (f (clampedTime T t))) :=
    hmom.isProbabilityMeasure_spatialMarginal
  have hconv := hasFDerivAt_convolveFunctionMeasure W hgradW hL
    hmom.integrable_norm_spatialMarginal z.1
  have hfn : clampedVlasovField gradW f T t = fun w ↦
      (w.2, -convolveFunctionMeasure gradW (spatialMarginal (f (clampedTime T t))) w.1) := by
    funext w; rw [clampedVlasovField_def]
  rw [hfn]
  exact (ContinuousLinearMap.snd ℝ (PhysSpace d) (PhysSpace d)).hasFDerivAt.prodMk
    ((hconv.comp z (ContinuousLinearMap.fst ℝ (PhysSpace d) (PhysSpace d)).hasFDerivAt).neg)

include W hgradW hL hT hf_mom in
/-- Exact `fderiv` identity for `clampedVlasovField`. -/
theorem fderiv_clampedVlasovField (t : ℝ) (z : PhaseSpace d) :
    fderiv ℝ (clampedVlasovField gradW f T t) z = clampedVlasovFDeriv gradW f T t z :=
  (hasFDerivAt_clampedVlasovField W hgradW hL hT hf_mom t z).fderiv

include hT hf_cont_deriv in
/-- Joint continuity of `(t, z) ↦ clampedVlasovFDeriv gradW f T t z` from `hf_cont_deriv`. -/
theorem continuous_clampedVlasovFDeriv :
    Continuous (fun p : ℝ × PhaseSpace d ↦ clampedVlasovFDeriv gradW f T p.1 p.2) := by
  have hclamp : Continuous (fun p : ℝ × PhaseSpace d ↦ (clampedTime T p.1, p.2.1)) :=
    ((continuous_clampedTime T).comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)
  have hint : Continuous (fun p : ℝ × PhaseSpace d ↦
      ∫ y, fderiv ℝ gradW (p.2.1 - y) ∂(spatialMarginal (f (clampedTime T p.1)))) :=
    hf_cont_deriv.comp_continuous hclamp fun p ↦ ⟨clampedTime_mem_Icc hT p.1, Set.mem_univ _⟩
  have hcomp : Continuous (fun p : ℝ × PhaseSpace d ↦
      -((∫ y, fderiv ℝ gradW (p.2.1 - y) ∂(spatialMarginal (f (clampedTime T p.1)))).comp
        (ContinuousLinearMap.fst ℝ (PhysSpace d) (PhysSpace d)))) :=
    (hint.clm_comp continuous_const).neg
  have hdecomp : (fun p : ℝ × PhaseSpace d ↦ clampedVlasovFDeriv gradW f T p.1 p.2) =
      fun p : ℝ × PhaseSpace d ↦
        (ContinuousLinearMap.inl ℝ (PhysSpace d) (PhysSpace d)).comp
          (ContinuousLinearMap.snd ℝ (PhysSpace d) (PhysSpace d)) +
        (ContinuousLinearMap.inr ℝ (PhysSpace d) (PhysSpace d)).comp
          (-((∫ y, fderiv ℝ gradW (p.2.1 - y) ∂(spatialMarginal (f (clampedTime T p.1)))).comp
            (ContinuousLinearMap.fst ℝ (PhysSpace d) (PhysSpace d)))) := by
    funext p; apply ContinuousLinearMap.ext; intro dz; ext <;> simp
  rw [hdecomp]
  exact continuous_const.add (continuous_const.clm_comp hcomp)

include W hgradW hL hT hf_mom hf_cont_deriv in
/-- For every $t \in \mathbb{R}$, `clampedVlasovField gradW f T t` is `ContDiff ℝ 1`. -/
theorem contDiff_clampedVlasovField (t : ℝ) :
    ContDiff ℝ 1 (clampedVlasovField gradW f T t) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun z ↦ (hasFDerivAt_clampedVlasovField W hgradW hL hT hf_mom t z).differentiableAt, ?_⟩
  rw [show fderiv ℝ (clampedVlasovField gradW f T t) = clampedVlasovFDeriv gradW f T t from
    funext (fderiv_clampedVlasovField W hgradW hL hT hf_mom t)]
  exact (continuous_clampedVlasovFDeriv hT hf_cont_deriv).comp
    (continuous_const.prodMk continuous_id)

include hL hT hf_mom hf_cont hf_cont_deriv in
/-- **Time derivative of `fundamentalMatrix`.** -/
theorem hasDerivAt_fundamentalMatrix (s t : ℝ) (z : PhaseSpace d) :
    HasDerivAt (fun u ↦ fundamentalMatrix gradW f T s u z)
      ((clampedVlasovFDeriv gradW f T t (twoParamFlow gradW f T s t z)).comp
        (fundamentalMatrix gradW f T s t z)) t := by
  have hp : Continuous
      (fun r : ℝ ↦ clampedVlasovFDeriv gradW f T (s + r) (twoParamFlow gradW f T s (s + r) z)) :=
    (continuous_clampedVlasovFDeriv hT hf_cont_deriv).comp
      ((continuous_const.add continuous_id).prodMk
        ((continuous_twoParamFlow_target hL hT hf_mom hf_cont s z).comp
          (continuous_const.add continuous_id)))
  have hd := (TauCeti.hasDerivAt_dysonSeriesLeft hp (t - s)).comp_sub_const t s
  have hadd : s + (t - s) = t := by ring
  simpa only [fundamentalMatrix_def, hadd, ContinuousLinearMap.mul_def] using hd

include hL hT hf_mom hf_cont hf_cont_deriv in
/-- Joint continuity of `(s, t, z) ↦ fundamentalMatrix gradW f T s t z`. -/
theorem continuous_fundamentalMatrix :
    Continuous (fun p : (ℝ × ℝ) × PhaseSpace d ↦
      fundamentalMatrix gradW f T p.1.1 p.1.2 p.2) := by
  have hP : Continuous (uncurry fun (x : (ℝ × ℝ) × PhaseSpace d) (r : ℝ) ↦
      clampedVlasovFDeriv gradW f T (x.1.1 + r)
        (twoParamFlow gradW f T x.1.1 (x.1.1 + r) x.2)) := by
    have harg : Continuous
        (fun xr : ((ℝ × ℝ) × PhaseSpace d) × ℝ ↦
          (xr.1.1.1 + xr.2, twoParamFlow gradW f T xr.1.1.1 (xr.1.1.1 + xr.2) xr.1.2)) :=
      (continuous_fst.fst.fst.add continuous_snd).prodMk
        ((continuous_twoParamFlow hL hT hf_mom hf_cont).comp
          ((continuous_fst.fst.fst.prodMk (continuous_fst.fst.fst.add continuous_snd)).prodMk
            continuous_fst.snd))
    exact (continuous_clampedVlasovFDeriv hT hf_cont_deriv).comp harg
  simpa only [fundamentalMatrix_def] using
    continuous_comp_pair_sub _ (TauCeti.continuous_parametric_dysonSeriesLeft hP)

include W hgradW hL hT hf_mom hf_cont hf_cont_deriv in
private theorem continuousOn_iteratedFDeriv_clampedVlasovField (a b : ℝ) :
    ∀ k : ℕ, (k : ℕ∞) ≤ (0 : ℕ∞) + 1 →
      ContinuousOn
        (fun p : ℝ × PhaseSpace d ↦ iteratedFDeriv ℝ k (clampedVlasovField gradW f T p.1) p.2)
        (Set.Icc a b ×ˢ Set.univ) := by
  intro k hk
  have hk1 : k ≤ 1 := by exact_mod_cast hk
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk1 with rfl | rfl
  · have hfun : (fun p : ℝ × PhaseSpace d ↦
        iteratedFDeriv ℝ 0 (clampedVlasovField gradW f T p.1) p.2) =
      (continuousMultilinearCurryFin0 ℝ (PhaseSpace d) (PhaseSpace d)).symm ∘
        uncurry (clampedVlasovField gradW f T) := by
      funext p; apply ContinuousMultilinearMap.ext; intro m
      rw [Function.comp_apply, iteratedFDeriv_zero_apply,
        continuousMultilinearCurryFin0_symm_apply, ContinuousMultilinearMap.uncurry0_apply,
        uncurry_apply_pair]
    rw [hfun]
    exact ((continuousMultilinearCurryFin0 ℝ (PhaseSpace d) (PhaseSpace d)).symm.continuous.comp
      (continuous_uncurry_clampedVlasovField hL hT hf_mom hf_cont)).continuousOn
  · have hfun : (fun p : ℝ × PhaseSpace d ↦
        iteratedFDeriv ℝ 1 (clampedVlasovField gradW f T p.1) p.2) =
      (continuousMultilinearCurryFin1 ℝ (PhaseSpace d) (PhaseSpace d)).symm ∘
        (fun p : ℝ × PhaseSpace d ↦ clampedVlasovFDeriv gradW f T p.1 p.2) := by
      funext p; apply ContinuousMultilinearMap.ext; intro m
      rw [Function.comp_apply, iteratedFDeriv_one_apply,
        continuousMultilinearCurryFin1_symm_apply,
        fderiv_clampedVlasovField W hgradW hL hT hf_mom]
    rw [hfun]
    exact ((continuousMultilinearCurryFin1 ℝ (PhaseSpace d) (PhaseSpace d)).symm.continuous.comp
      (continuous_clampedVlasovFDeriv hT hf_cont_deriv)).continuousOn

include W hgradW hL hT hf_mom hf_cont hf_cont_deriv in
/-- For fixed times $s, t \in \mathbb{R}$, the flow map $z \mapsto \Phi_{s \to t}(z)$ is $C^1$. -/
theorem contDiff_twoParamFlow (s t : ℝ) :
    ContDiff ℝ 1 (twoParamFlow gradW f T s t) := by
  have h01 : ((0 : ℕ∞) : WithTop ℕ∞) + 1 = 1 := rfl
  have hcd := ODE.contDiff_nonautFlow (n := (0 : ℕ∞))
    (a := min s t) (b := max s t) (t₀ := s) (t := t)
    ⟨min_le_left s t, le_max_left s t⟩ ⟨min_le_right s t, le_max_right s t⟩
    (fun τ _ ↦ by
      rw [h01]; exact contDiff_clampedVlasovField W hgradW hL hT hf_mom hf_cont_deriv τ)
    (continuousOn_iteratedFDeriv_clampedVlasovField W hgradW hL hT hf_mom hf_cont
      hf_cont_deriv (min s t) (max s t))
    (fun τ _ ↦ norm_clampedVlasovField_sub_le hL hT hf_mom τ)
  have heq : twoParamFlow gradW f T s t =
      fun z ↦ ODE.nonautFlow (clampedVlasovField gradW f T) (min s t) (max s t) s z t :=
    funext fun z ↦ twoParamFlow_eq_nonautFlow hL hT hf_mom hf_cont
      ⟨min_le_left s t, le_max_left s t⟩ ⟨min_le_right s t, le_max_right s t⟩ z
  rw [heq]
  rwa [h01] at hcd

include W hgradW hL hT hf_mom hf_cont hf_cont_deriv in
/-- Differentiability of $z \mapsto \Phi_{s \to t}(z)$ at any $z \in \mathrm{PhaseSpace}\ d$. -/
theorem differentiableAt_twoParamFlow (s t : ℝ) (z : PhaseSpace d) :
    DifferentiableAt ℝ (twoParamFlow gradW f T s t) z :=
  ((contDiff_twoParamFlow W hgradW hL hT hf_mom hf_cont hf_cont_deriv s t).differentiable
    one_ne_zero) z

include W hgradW hL hT hf_mom hf_cont hf_cont_deriv in
/-- The directional spatial derivative $\tau \mapsto D_z \Phi_{s \to \tau}(z)(v)$ solves the
linearized Vlasov variational equation. -/
theorem hasDerivAt_fderiv_twoParamFlow_apply (s t : ℝ) (z v : PhaseSpace d) :
    HasDerivAt (fun τ ↦ fderiv ℝ (twoParamFlow gradW f T s τ) z v)
      (clampedVlasovFDeriv gradW f T t (twoParamFlow gradW f T s t z)
        (fderiv ℝ (twoParamFlow gradW f T s t) z v)) t := by
  let a : ℝ := min s t - 1
  let b : ℝ := max s t + 1
  have hab : a ≤ b := by linarith [min_le_left s t, le_max_left s t]
  have hs : s ∈ Set.Icc a b := ⟨by linarith [min_le_left s t], by linarith [le_max_left s t]⟩
  have ht_oo : t ∈ Set.Ioo a b := ⟨by linarith [min_le_right s t], by linarith [le_max_right s t]⟩
  have ht : t ∈ Set.Icc a b := Ioo_subset_Icc_self ht_oo
  let F := clampedVlasovField gradW f T
  have hF_cont : ContinuousOn (uncurry F) (Set.Icc a b ×ˢ Set.univ) :=
    (continuous_uncurry_clampedVlasovField hL hT hf_mom hf_cont).continuousOn
  have hF_lip : ∀ τ ∈ Set.Icc a b, ∀ x y, ‖F τ x - F τ y‖ ≤ ((max 1 L : NNReal) : ℝ) * ‖x - y‖ :=
    fun τ _ ↦ norm_clampedVlasovField_sub_le hL hT hf_mom τ
  have h01 : ((0 : ℕ∞) : WithTop ℕ∞) + 1 = 1 := rfl
  have hpath := ODE.contDiff_nonautFlow_path (n := (0 : ℕ∞)) hs hF_cont
    (fun τ _ ↦ by
      rw [h01]; exact contDiff_clampedVlasovField W hgradW hL hT hf_mom hf_cont_deriv τ)
    (continuousOn_iteratedFDeriv_clampedVlasovField W hgradW hL hT hf_mom hf_cont
      hf_cont_deriv a b) hF_lip
  let Φ : PhaseSpace d → C(Set.Icc a b, PhaseSpace d) := fun y ↦
    ⟨fun τ : Set.Icc a b ↦ ODE.nonautFlow F a b s y τ,
      (ODE.continuousOn_nonautFlow hs hF_cont hF_lip y).comp_continuous continuous_subtype_val
        fun τ ↦ τ.2⟩
  have hΦ_diff : Differentiable ℝ Φ := hpath.differentiable (by simp)
  have heval_diff (y : PhaseSpace d) (τ : Set.Icc a b) :
      DifferentiableAt ℝ (fun w ↦ ODE.nonautFlow F a b s w τ) y := by
    change DifferentiableAt ℝ ((ContinuousMap.evalCLM (R := ℝ) τ) ∘ Φ) y
    exact (ContinuousMap.evalCLM (R := ℝ) τ).differentiableAt.comp y (hΦ_diff y)
  have heval_fderiv (y : PhaseSpace d) (τ : Set.Icc a b) :
      fderiv ℝ (fun w ↦ ODE.nonautFlow F a b s w τ) y v = (fderiv ℝ Φ y v) τ := by
    have hcomp : (fun w ↦ ODE.nonautFlow F a b s w τ) =
        (ContinuousMap.evalCLM (R := ℝ) τ) ∘ Φ := rfl
    rw [hcomp, fderiv_comp y (ContinuousMap.evalCLM (R := ℝ) τ).differentiableAt (hΦ_diff y),
      ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply]
    rfl
  let rhs : ℝ → PhaseSpace d := fun σ ↦
    clampedVlasovFDeriv gradW f T (projIcc a b hab σ)
      (ODE.nonautFlow F a b s z (projIcc a b hab σ))
      ((fderiv ℝ Φ z v) (projIcc a b hab σ))
  have hrhs_cont : Continuous rhs := by
    have h1 : Continuous (fun σ : ℝ ↦ (projIcc a b hab σ : ℝ)) :=
      continuous_subtype_val.comp (continuous_projIcc (h := hab))
    have h2 : Continuous (fun σ : ℝ ↦ ODE.nonautFlow F a b s z (projIcc a b hab σ)) :=
      (Φ z).continuous.comp (continuous_projIcc (h := hab))
    have h3 : Continuous (fun σ : ℝ ↦ (fderiv ℝ Φ z v) (projIcc a b hab σ)) :=
      (fderiv ℝ Φ z v).continuous.comp (continuous_projIcc (h := hab))
    exact ((continuous_clampedVlasovFDeriv hT hf_cont_deriv).comp (h1.prodMk h2)).clm_apply h3
  have hint_eq (τ : ℝ) (hτ : τ ∈ Set.Icc a b) :
      fderiv ℝ (fun w ↦ ODE.nonautFlow F a b s w τ) z v = v + ∫ σ in s..τ, rhs σ := by
    set K : ℝ := ((max 1 L : NNReal) : ℝ)
    have hθ : HasDerivAt (fun ε : ℝ ↦ z + ε • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
    have h_lhs : HasDerivAt (fun ε : ℝ ↦ ODE.nonautFlow F a b s (z + ε • v) τ)
        (fderiv ℝ (fun w ↦ ODE.nonautFlow F a b s w τ) z v) 0 :=
      (heval_diff z ⟨τ, hτ⟩).hasFDerivAt.comp_hasDerivAt_of_eq 0 hθ (by simp)
    have hcont_ε (ε : ℝ) : ContinuousOn
        (fun σ ↦ F σ (ODE.nonautFlow F a b s (z + ε • v) σ)) (Set.Icc a b) :=
      hF_cont.comp (continuousOn_id.prodMk (ODE.continuousOn_nonautFlow hs hF_cont hF_lip _))
        fun σ hσ ↦ ⟨hσ, Set.mem_univ _⟩
    have hdom := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (a := s) (b := τ) (x₀ := (0 : ℝ))
      (F := fun ε σ ↦ F σ (ODE.nonautFlow F a b s (z + ε • v) σ))
      (F' := fun ε σ ↦
        clampedVlasovFDeriv gradW f T σ (ODE.nonautFlow F a b s (z + ε • v) σ)
          (fderiv ℝ (fun w ↦ ODE.nonautFlow F a b s w σ) (z + ε • v) v))
      (bound := fun _ ↦ (1 + K) * Real.exp (K * (b - a)) * ‖v‖)
      (s := Set.univ) Filter.univ_mem
      (Eventually.of_forall fun ε ↦
        ((hcont_ε ε).mono (uIoc_subset_uIcc.trans (uIcc_subset_Icc hs hτ))).aestronglyMeasurable
          measurableSet_uIoc)
      ((hcont_ε 0).mono (uIcc_subset_Icc hs hτ)).intervalIntegrable
      (by
        refine (hrhs_cont.aestronglyMeasurable.mono_measure Measure.restrict_le_self).congr ?_
        refine ae_restrict_of_forall_mem measurableSet_uIoc fun σ hσ ↦ ?_
        have hσ_mem : σ ∈ Set.Icc a b := uIcc_subset_Icc hs hτ (uIoc_subset_uIcc hσ)
        dsimp only [rhs]
        rw [zero_smul, add_zero, projIcc_of_mem hab hσ_mem, ← heval_fderiv z ⟨σ, hσ_mem⟩])
      (ae_of_all _ fun σ hσ ε _ ↦ by
        have hσ_mem : σ ∈ Set.Icc a b := uIcc_subset_Icc hs hτ (uIoc_subset_uIcc hσ)
        have hnorm_A : ‖clampedVlasovFDeriv gradW f T σ
            (ODE.nonautFlow F a b s (z + ε • v) σ)‖ ≤ K := by
          rw [← fderiv_clampedVlasovField W hgradW hL hT hf_mom]
          exact norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_clampedVlasovField hL hT hf_mom σ)
        have hnorm_D : ‖fderiv ℝ (fun w ↦ ODE.nonautFlow F a b s w σ) (z + ε • v)‖ ≤
            Real.exp (K * (b - a)) :=
          (ODE.norm_fderiv_nonautFlow_le hs hσ_mem hF_cont hF_lip (z + ε • v)).trans
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
              (abs_le.mpr ⟨by linarith [hσ_mem.1, hs.2], by linarith [hσ_mem.2, hs.1]⟩)
              (by positivity)))
        calc ‖clampedVlasovFDeriv gradW f T σ (ODE.nonautFlow F a b s (z + ε • v) σ)
              (fderiv ℝ (fun w ↦ ODE.nonautFlow F a b s w σ) (z + ε • v) v)‖
            ≤ ‖clampedVlasovFDeriv gradW f T σ (ODE.nonautFlow F a b s (z + ε • v) σ)‖ *
                (‖fderiv ℝ (fun w ↦ ODE.nonautFlow F a b s w σ) (z + ε • v)‖ * ‖v‖) :=
              (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
          _ ≤ (1 + K) * (Real.exp (K * (b - a)) * ‖v‖) :=
              mul_le_mul (hnorm_A.trans (by linarith))
                (mul_le_mul_of_nonneg_right hnorm_D (norm_nonneg _)) (by positivity) (by positivity)
          _ = (1 + K) * Real.exp (K * (b - a)) * ‖v‖ := by ring)
      intervalIntegrable_const
      (ae_of_all _ fun σ hσ ε _ ↦ by
        have hσ_mem : σ ∈ Set.Icc a b := uIcc_subset_Icc hs hτ (uIoc_subset_uIcc hσ)
        have hd_F := hasFDerivAt_clampedVlasovField W hgradW hL hT hf_mom σ
          (ODE.nonautFlow F a b s (z + ε • v) σ)
        have hd_flow : HasFDerivAt (fun w ↦ ODE.nonautFlow F a b s w σ)
            (fderiv ℝ (fun w ↦ ODE.nonautFlow F a b s w σ) (z + ε • v)) (z + ε • v) :=
          (heval_diff (z + ε • v) ⟨σ, hσ_mem⟩).hasFDerivAt
        have hd_θ : HasDerivAt (fun r : ℝ ↦ z + r • v) v ε := by
          simpa using ((hasDerivAt_id ε).smul_const v).const_add z
        have h1 := hd_flow.comp_hasDerivAt ε hd_θ
        exact hd_F.comp_hasDerivAt ε h1)
    have h_int : HasDerivAt
        (fun ε : ℝ ↦ ∫ σ in s..τ, F σ (ODE.nonautFlow F a b s (z + ε • v) σ))
        (∫ σ in s..τ, rhs σ) 0 := by
      refine hdom.2.congr_deriv (intervalIntegral.integral_congr fun σ hσ ↦ ?_)
      have hσ_mem : σ ∈ Set.Icc a b := uIcc_subset_Icc hs hτ hσ
      dsimp only [rhs]
      rw [zero_smul, add_zero, projIcc_of_mem hab hσ_mem, ← heval_fderiv z ⟨σ, hσ_mem⟩]
    have h_eq : (fun ε : ℝ ↦ ODE.nonautFlow F a b s (z + ε • v) τ) =
        (fun ε : ℝ ↦ (z + ε • v) + ∫ σ in s..τ, F σ (ODE.nonautFlow F a b s (z + ε • v) σ)) :=
      funext fun ε ↦ ODE.nonautFlow_eq_integral hs hF_cont hF_lip (z + ε • v) hτ
    rw [h_eq] at h_lhs
    exact h_lhs.unique (hθ.add h_int)
  have hprim := (hrhs_cont.integral_hasStrictDerivAt s t).hasDerivAt.const_add v
  have hderiv_at : HasDerivAt (fun τ ↦ v + ∫ σ in s..τ, rhs σ)
      (clampedVlasovFDeriv gradW f T t (twoParamFlow gradW f T s t z)
        (fderiv ℝ (twoParamFlow gradW f T s t) z v)) t := by
    refine hprim.congr_deriv ?_
    have heq_flow : twoParamFlow gradW f T s t = (fun w ↦ ODE.nonautFlow F a b s w t) :=
      funext fun w ↦ twoParamFlow_eq_nonautFlow hL hT hf_mom hf_cont hs ht w
    simp only [rhs, projIcc_of_mem hab ht, ← heval_fderiv z ⟨t, ht⟩, heq_flow]
  refine hderiv_at.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht_oo.1 ht_oo.2] with τ hτ
  have heq_flow : twoParamFlow gradW f T s τ = (fun w ↦ ODE.nonautFlow F a b s w τ) :=
    funext fun w ↦ twoParamFlow_eq_nonautFlow hL hT hf_mom hf_cont hs hτ w
  exact (congrArg (fun g ↦ fderiv ℝ g z v) heq_flow).trans (hint_eq τ hτ)

include W hgradW hL hT hf_mom hf_cont hf_cont_deriv in
/-- **Identification of `fderiv ℝ (twoParamFlow gradW f T s t) z` with `fundamentalMatrix`.** -/
theorem fderiv_twoParamFlow_eq_fundamentalMatrix (s t : ℝ) (z : PhaseSpace d) :
    fderiv ℝ (twoParamFlow gradW f T s t) z = fundamentalMatrix gradW f T s t z := by
  apply ContinuousLinearMap.ext; intro v
  let M : ℝ → (PhaseSpace d →L[ℝ] PhaseSpace d) :=
    fun r ↦ clampedVlasovFDeriv gradW f T (s + r) (twoParamFlow gradW f T s (s + r) z)
  have hM : Continuous M :=
    (continuous_clampedVlasovFDeriv hT hf_cont_deriv).comp
      ((continuous_const.add continuous_id).prodMk
        ((continuous_twoParamFlow_target hL hT hf_mom hf_cont s z).comp
          (continuous_const.add continuous_id)))
  let w : ℝ → PhaseSpace d := fun r ↦ fderiv ℝ (twoParamFlow gradW f T s (s + r)) z v
  have hw (r : ℝ) : HasDerivAt w (M r (w r)) r :=
    (hasDerivAt_fderiv_twoParamFlow_apply W hgradW hL hT hf_mom hf_cont hf_cont_deriv
      s (s + r) z v).comp_const_add s r
  have h0 : w 0 = v := by
    change fderiv ℝ (twoParamFlow gradW f T s (s + 0)) z v = v
    have hid : twoParamFlow gradW f T s (s + 0) = fun y ↦ y := by
      funext y; simp [twoParamFlow_self]
    rw [hid, fderiv_fun_id, ContinuousLinearMap.id_apply]
  have heq := TauCeti.eq_dysonSeriesLeft_apply hM hw (t - s)
  rw [h0] at heq
  have hadd : s + (t - s) = t := by ring
  simpa only [w, hadd, fundamentalMatrix_def, M] using heq

include W hgradW hL hT hf_mom hf_cont hf_cont_deriv in
/-- **Fréchet derivative of $\Phi_{s \to t}(z)$ in the initial point $z$.** -/
theorem charFlow_hasFDerivAt_in_initialPoint (s t : ℝ) (z : PhaseSpace d) :
    HasFDerivAt (twoParamFlow gradW f T s t) (fundamentalMatrix gradW f T s t z) z := by
  rw [← fderiv_twoParamFlow_eq_fundamentalMatrix W hgradW hL hT hf_mom hf_cont hf_cont_deriv
    s t z]
  exact (differentiableAt_twoParamFlow W hgradW hL hT hf_mom hf_cont hf_cont_deriv
    s t z).hasFDerivAt

include W hgradW hL hT hf_mom hf_cont hf_cont_deriv in
/-- **Derivative of $\Phi_{s \to t}(z)$ with respect to the initial time $s$.** -/
theorem charFlow_hasDerivAt_in_initialTime (s t : ℝ) (z : PhaseSpace d) :
    HasDerivAt (fun s' ↦ twoParamFlow gradW f T s' t z)
      (-fundamentalMatrix gradW f T s t z (clampedVlasovField gradW f T s z)) s := by
  let a : ℝ := min s t - 1
  let b : ℝ := max s t + 1
  have hs_oo : s ∈ Set.Ioo a b := ⟨by linarith [min_le_left s t], by linarith [le_max_left s t]⟩
  have hs : s ∈ Set.Icc a b := Ioo_subset_Icc_self hs_oo
  have ht : t ∈ Set.Icc a b := ⟨by linarith [min_le_right s t], by linarith [le_max_right s t]⟩
  have hF_cont : ContinuousOn (uncurry (clampedVlasovField gradW f T)) (Set.Icc a b ×ˢ Set.univ) :=
    (continuous_uncurry_clampedVlasovField hL hT hf_mom hf_cont).continuousOn
  have hF_lip : ∀ τ ∈ Set.Icc a b, ∀ x y,
      ‖clampedVlasovField gradW f T τ x - clampedVlasovField gradW f T τ y‖ ≤
        ((max 1 L : NNReal) : ℝ) * ‖x - y‖ :=
    fun τ _ ↦ norm_clampedVlasovField_sub_le hL hT hf_mom τ
  have heq_s : (fun y ↦ ODE.nonautFlow (clampedVlasovField gradW f T) a b s y t) =
      twoParamFlow gradW f T s t :=
    funext fun y ↦ (twoParamFlow_eq_nonautFlow hL hT hf_mom hf_cont hs ht y).symm
  have hdiff : DifferentiableAt ℝ
      (fun y ↦ ODE.nonautFlow (clampedVlasovField gradW f T) a b s y t) z := by
    rw [heq_s]
    exact differentiableAt_twoParamFlow W hgradW hL hT hf_mom hf_cont hf_cont_deriv s t z
  have hwithin := ODE.hasDerivWithinAt_nonautFlow_initTime hs ht hF_cont hF_lip hdiff
  have hwithin' : HasDerivWithinAt (fun s' ↦ twoParamFlow gradW f T s' t z)
      (-fundamentalMatrix gradW f T s t z (clampedVlasovField gradW f T s z))
      (Set.Icc a b) s := by
    refine (hwithin.congr (fun s' hs' ↦
      twoParamFlow_eq_nonautFlow hL hT hf_mom hf_cont hs' ht z)
      (twoParamFlow_eq_nonautFlow hL hT hf_mom hf_cont hs ht z)).congr_deriv ?_
    rw [heq_s,
      fderiv_twoParamFlow_eq_fundamentalMatrix W hgradW hL hT hf_mom hf_cont hf_cont_deriv s t z,
      map_neg]
  exact hwithin'.hasDerivAt (Icc_mem_nhds hs_oo.1 hs_oo.2)

include W hgradW hL hT hf_mom hf_cont hf_cont_deriv in
/-- **Joint Fréchet derivative of $(s, z) \mapsto \Phi_{s \to t}(z)$.** -/
theorem hasFDerivAt_twoParamFlow_initPair (t : ℝ) (p : ℝ × PhaseSpace d) :
    HasFDerivAt (fun q : ℝ × PhaseSpace d ↦ twoParamFlow gradW f T q.1 t q.2)
      ((ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ (PhaseSpace d))
          (-fundamentalMatrix gradW f T p.1 t p.2 (clampedVlasovField gradW f T p.1 p.2))) +
        (fundamentalMatrix gradW f T p.1 t p.2).comp
          (ContinuousLinearMap.snd ℝ ℝ (PhaseSpace d))) p := by
  have hM_cont : Continuous (fun q : ℝ × PhaseSpace d ↦ fundamentalMatrix gradW f T q.1 t q.2) :=
    continuous_fix_target _ (continuous_fundamentalMatrix hL hT hf_mom hf_cont hf_cont_deriv) t
  have hV_cont : Continuous (fun q : ℝ × PhaseSpace d ↦
      -fundamentalMatrix gradW f T q.1 t q.2 (clampedVlasovField gradW f T q.1 q.2)) :=
    (hM_cont.clm_apply (continuous_uncurry_clampedVlasovField hL hT hf_mom hf_cont)).neg
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ₁, hδ₁, hM_close⟩ := Metric.continuousAt_iff.mp (hM_cont.continuousAt (x := p))
    (c / 2) (half_pos hc)
  obtain ⟨δ₂, hδ₂, hV_close⟩ := Metric.continuousAt_iff.mp (hV_cont.continuousAt (x := p))
    (c / 2) (half_pos hc)
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds p (lt_min hδ₁ hδ₂)) fun q hq ↦ ?_
  have hq₁ : dist q p < δ₁ := (Metric.mem_ball.mp hq).trans_le (min_le_left _ _)
  have hq₂ : dist q p < δ₂ := (Metric.mem_ball.mp hq).trans_le (min_le_right _ _)
  set v₀ : PhaseSpace d :=
    -fundamentalMatrix gradW f T p.1 t p.2 (clampedVlasovField gradW f T p.1 p.2)
  set M₀ : PhaseSpace d →L[ℝ] PhaseSpace d := fundamentalMatrix gradW f T p.1 t p.2
  have hdiff_s : ‖twoParamFlow gradW f T q.1 t p.2 - twoParamFlow gradW f T p.1 t p.2 -
      (q.1 - p.1) • v₀‖ ≤ (c / 2) * |q.1 - p.1| := by
    let g : ℝ → PhaseSpace d := fun s' ↦ twoParamFlow gradW f T s' t p.2 - (s' - p.1) • v₀
    have hg_deriv (s' : ℝ) : HasDerivAt g
        ((-fundamentalMatrix gradW f T s' t p.2 (clampedVlasovField gradW f T s' p.2)) - v₀)
        s' := by
      have h1 := charFlow_hasDerivAt_in_initialTime W hgradW hL hT hf_mom hf_cont hf_cont_deriv
        s' t p.2
      have h2 : HasDerivAt (fun r : ℝ ↦ (r - p.1) • v₀) ((1 : ℝ) • v₀) s' :=
        ((hasDerivAt_id s').sub_const p.1).smul_const v₀
      rw [one_smul] at h2; exact h1.sub h2
    have hseg_bound : ∀ s' ∈ segment ℝ p.1 q.1,
        ‖(-fundamentalMatrix gradW f T s' t p.2 (clampedVlasovField gradW f T s' p.2)) - v₀‖ ≤
          c / 2 := by
      intro s' hs'
      have hs'_uIcc : s' ∈ uIcc p.1 q.1 := segment_subset_uIcc p.1 q.1 hs'
      have hs'_dist : dist s' p.1 ≤ dist q.1 p.1 := by
        rw [dist_comm q.1 p.1]; exact Real.dist_le_of_mem_uIcc hs'_uIcc left_mem_uIcc
      have hqp₁ : dist q.1 p.1 < δ₂ := (le_max_left (dist q.1 p.1) (dist q.2 p.2)).trans_lt hq₂
      have hdist_s' : dist (s', p.2) p < δ₂ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hs'_dist.trans_lt hqp₁
      simpa only [dist_eq_norm] using (hV_close hdist_s').le
    have hmvt := (convex_segment p.1 q.1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s' _ ↦ (hg_deriv s').hasDerivWithinAt) hseg_bound
      (left_mem_segment ℝ p.1 q.1) (right_mem_segment ℝ p.1 q.1)
    have heq_g : g q.1 - g p.1 =
        twoParamFlow gradW f T q.1 t p.2 - twoParamFlow gradW f T p.1 t p.2 -
          (q.1 - p.1) • v₀ := by
      simp only [g, sub_self, zero_smul, sub_zero]; abel
    rwa [heq_g, Real.norm_eq_abs] at hmvt
  have hdiff_z : ‖twoParamFlow gradW f T q.1 t q.2 - twoParamFlow gradW f T q.1 t p.2 -
      M₀ (q.2 - p.2)‖ ≤ (c / 2) * ‖q.2 - p.2‖ := by
    let h : PhaseSpace d → PhaseSpace d := fun z' ↦ twoParamFlow gradW f T q.1 t z' - M₀ (z' - p.2)
    have hh_fderiv (z' : PhaseSpace d) : HasFDerivAt h
        (fundamentalMatrix gradW f T q.1 t z' - M₀) z' := by
      have h1 := charFlow_hasFDerivAt_in_initialPoint W hgradW hL hT hf_mom hf_cont hf_cont_deriv
        q.1 t z'
      have hsub : HasFDerivAt (fun w : PhaseSpace d ↦ w - p.2)
          (ContinuousLinearMap.id ℝ (PhaseSpace d)) z' := by
        simpa using (hasFDerivAt_id z').sub_const p.2
      exact h1.sub ((M₀.hasFDerivAt.comp z' hsub).congr_fderiv (ContinuousLinearMap.comp_id _))
    have hseg_bound : ∀ z' ∈ segment ℝ p.2 q.2,
        ‖fundamentalMatrix gradW f T q.1 t z' - M₀‖ ≤ c / 2 := by
      intro z' hz'
      have hdist_z' : dist (q.1, z') p < δ₁ := by
        rw [Prod.dist_eq]
        refine max_lt ((le_max_left (dist q.1 p.1) (dist q.2 p.2)).trans_lt hq₁) ?_
        rw [dist_eq_norm]
        exact (norm_sub_le_of_mem_segment hz').trans_lt
          (by simpa only [dist_eq_norm] using
            (le_max_right (dist q.1 p.1) (dist q.2 p.2)).trans_lt hq₁)
      simpa only [dist_eq_norm] using (hM_close hdist_z').le
    have hmvt := (convex_segment p.2 q.2).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z' _ ↦ (hh_fderiv z').hasFDerivWithinAt) hseg_bound
      (left_mem_segment ℝ p.2 q.2) (right_mem_segment ℝ p.2 q.2)
    have heq_h : h q.2 - h p.2 =
        twoParamFlow gradW f T q.1 t q.2 - twoParamFlow gradW f T q.1 t p.2 - M₀ (q.2 - p.2) := by
      simp only [h, sub_self, map_zero, sub_zero]; abel
    rwa [heq_h] at hmvt
  have hL_apply :
      ((ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ (PhaseSpace d)) v₀) +
        M₀.comp (ContinuousLinearMap.snd ℝ ℝ (PhaseSpace d))) (q - p) =
      (q.1 - p.1) • v₀ + M₀ (q.2 - p.2) := by
    rw [add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', Prod.fst_sub, Prod.snd_sub]
  have hsplit : twoParamFlow gradW f T q.1 t q.2 - twoParamFlow gradW f T p.1 t p.2 -
      (((ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ (PhaseSpace d)) v₀) +
        M₀.comp (ContinuousLinearMap.snd ℝ ℝ (PhaseSpace d))) (q - p)) =
      (twoParamFlow gradW f T q.1 t q.2 - twoParamFlow gradW f T q.1 t p.2 - M₀ (q.2 - p.2)) +
      (twoParamFlow gradW f T q.1 t p.2 - twoParamFlow gradW f T p.1 t p.2 -
        (q.1 - p.1) • v₀) := by
    rw [hL_apply]; abel
  rw [hsplit]
  have h1 : |q.1 - p.1| ≤ ‖q - p‖ := by rw [← Real.norm_eq_abs]; exact norm_fst_le (q - p)
  have h2 : ‖q.2 - p.2‖ ≤ ‖q - p‖ := norm_snd_le (q - p)
  calc ‖(twoParamFlow gradW f T q.1 t q.2 - twoParamFlow gradW f T q.1 t p.2 - M₀ (q.2 - p.2)) +
        (twoParamFlow gradW f T q.1 t p.2 - twoParamFlow gradW f T p.1 t p.2 -
          (q.1 - p.1) • v₀)‖
      ≤ (c / 2) * ‖q.2 - p.2‖ + (c / 2) * |q.1 - p.1| :=
        (norm_add_le _ _).trans (add_le_add hdiff_z hdiff_s)
    _ ≤ (c / 2) * ‖q - p‖ + (c / 2) * ‖q - p‖ :=
        add_le_add (mul_le_mul_of_nonneg_left h2 (by positivity))
          (mul_le_mul_of_nonneg_left h1 (by positivity))
    _ = c * ‖q - p‖ := by ring

include W hgradW hL hT hf_mom hf_cont hf_cont_deriv in
/-- **Joint $C^1$ regularity of $(s, z) \mapsto \Phi_{s \to t}(z)$.** -/
theorem charFlow_inverse_joint_contDiff (t : ℝ) :
    ContDiff ℝ 1 (fun q : ℝ × PhaseSpace d ↦ twoParamFlow gradW f T q.1 t q.2) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun p ↦ (hasFDerivAt_twoParamFlow_initPair W hgradW hL hT hf_mom hf_cont hf_cont_deriv
    t p).differentiableAt, ?_⟩
  have hfderiv_eq : fderiv ℝ (fun q : ℝ × PhaseSpace d ↦ twoParamFlow gradW f T q.1 t q.2) =
      fun p : ℝ × PhaseSpace d ↦
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ (PhaseSpace d))
            (-fundamentalMatrix gradW f T p.1 t p.2 (clampedVlasovField gradW f T p.1 p.2))) +
          (fundamentalMatrix gradW f T p.1 t p.2).comp
            (ContinuousLinearMap.snd ℝ ℝ (PhaseSpace d)) :=
    funext fun p ↦ (hasFDerivAt_twoParamFlow_initPair W hgradW hL hT hf_mom hf_cont hf_cont_deriv
      t p).fderiv
  rw [hfderiv_eq]
  have hM_cont : Continuous (fun q : ℝ × PhaseSpace d ↦ fundamentalMatrix gradW f T q.1 t q.2) :=
    continuous_fix_target _ (continuous_fundamentalMatrix hL hT hf_mom hf_cont hf_cont_deriv) t
  have hV_cont : Continuous (fun q : ℝ × PhaseSpace d ↦
      -fundamentalMatrix gradW f T q.1 t q.2 (clampedVlasovField gradW f T q.1 q.2)) :=
    (hM_cont.clm_apply (continuous_uncurry_clampedVlasovField hL hT hf_mom hf_cont)).neg
  exact continuous_smulRight_fst_add_comp_snd _ hV_cont _ hM_cont

end Variational

end Papers.arxiv_2607_08986

end
