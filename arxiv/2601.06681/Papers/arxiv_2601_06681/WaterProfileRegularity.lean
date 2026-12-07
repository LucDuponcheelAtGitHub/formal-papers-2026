module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Tadej, Ricardo Martinez-Garcia,
   Michael Hecht, "Extinction and persistence criteria in non-local Klausmeier model of
   vegetation dynamics on flat landscapes", arXiv:2601.06681 (v2),
   https://arxiv.org/abs/2601.06681. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2601_06681.EllipticWater
public import Papers.arxiv_2601_06681.FunctionSpaces
public import Papers.arxiv_2601_06681.KineticStates
public import TauCeti.Analysis.PDE.DirichletProblem

import PaperLib.Analysis.EllipticPDE.DirichletExistence
import PaperLib.Analysis.EllipticPDE.DirichletLocal
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.PDE.EnergyForm.Sobolev
import TauCeti.Analysis.Sobolev.W1p.Truncation
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Water Profile Regularity and Singular Limit $d_w \to 0^+$ (`arXiv:2601.06681v2`)

This module formalizes higher Fr\'echet differentiability of the elliptic water resolvent
`waterResolvent`, the water profile `waterProfile`, and the reduced Klausmeier reaction map
`reducedReaction`, as well as the singular-limit $d_w \to 0^+$ analysis from Section 3.1–3.2 of
Tadej, Martinez-Garcia, and Hecht (`arXiv:2601.06681v2`), proved under standard Lean axioms:

- **Higher Fr\'echet regularity ($C^2$ and $C^\infty$)**: `waterResolvent`, `waterProfile`, and
  `reducedReaction` ($f(v) = v^2 W(v) - B v$) are `ContDiff ℝ (⊤ : ℕ∞)` (and `ContDiff ℝ 2`),
  with exact derivative formulas (`waterResolventDeriv`, `waterProfileDeriv`,
  `fderiv_fderiv_waterProfile_apply`) and $d_w$-independent norm bounds
  (`norm_fderiv_waterProfile_le`, `norm_iteratedFDeriv_two_waterProfile_le`).
- **Singular limit $d_w \to 0^+$ (erratum witness and repaired $L^2(\Omega)$ convergence)**:
  witnesses the boundary-layer failure of uniform/$L^\infty$ convergence for the stationary
  water-profile estimate (`exists_lt_abs_waterProfile_sub_wStar`,
  `norm_waterProfile_sub_constIndicator_ge`, `ofReal_abs_le_eLpNorm_waterProfile_sub_wStar`,
  `norm_reducedReaction_constIndicator_ge`) and non-summability of Dirichlet sine coefficients on
  $(-L, L)$ (`not_summable_abs_sine_one_coeff`), and proves the repaired energy estimate and
  $L^2(\Omega)$ convergence $\|W_{d_w}(v_*) - w_*\|_{L^2(\Omega)} \to 0$ as $d_w \to 0^+$
  (`norm_waterProfile_toLp_sub_le`, `exists_norm_waterProfile_toLp_sub_lt`,
  `tendsto_waterProfile_toLp_nhdsWithin`).

## Main declarations

- `waterResolventDeriv`, `waterResolventDeriv_apply`, `hasFDerivAt_waterResolvent`,
  `contDiff_waterResolvent`, `contDiff_two_waterResolvent`
- `waterProfileDeriv`, `waterProfileDeriv_apply`, `hasFDerivAt_waterProfile`,
  `fderiv_waterProfile_eq`, `contDiff_waterProfile`, `contDiff_two_waterProfile`,
  `contDiff_waterProfileCZeroOmega`, `waterProfileSecondDeriv`, `fderiv_fderiv_waterProfile_apply`,
  `norm_fderiv_waterProfile_le`, `norm_fderiv_fderiv_waterProfile_le`,
  `norm_iteratedFDeriv_two_waterProfile_le`
- `reducedReaction`, `reducedReaction_apply`, `contDiff_reducedReaction`,
  `contDiff_two_reducedReaction`
- `exists_lt_abs_waterProfile_sub_wStar`, `norm_waterProfile_sub_constIndicator_ge`,
  `ofReal_abs_le_eLpNorm_waterProfile_sub_wStar`, `norm_reducedReaction_constIndicator_ge`,
  `not_summable_abs_sine_one_coeff`, `norm_waterProfile_toLp_sub_le`,
  `exists_norm_waterProfile_toLp_sub_lt`,
  `exists_norm_waterProfile_toLp_sub_lt_of_isConstantSteadyState`,
  `tendsto_waterProfile_toLp_nhdsWithin`

## Source correspondence

- `main.tex` Section 3.1–3.2:
  - `\label{lem:stationary_v_estimate_v_star}` (erratum witnesses + repaired $L^2(\Omega)$ limit).
  - `\label{prp:nonlinearity_f_properties_at_v_star}` ($C^2$ and $C^\infty$ Fr\'echet regularity
    of `waterProfile` and `reducedReaction`).

## Formalization notes

- Lemma `\label{lem:stationary_v_estimate_v_star}` (`main.tex`,
  Section 3.1) states $\|W(v_*) - w_*\|_\infty < \epsilon$ for sufficiently small $d_w > 0$ with
  $w_* = A / (v_*^2 + 1)$. Because $W(v_*) \in C_0(\Omega)$ vanishes on
  $\partial\Omega \neq \emptyset$, $\|W(v_*) - w_*\|_{L^\infty(\Omega)} \ge |w_*|$ for all
  $d_w > 0$ (`norm_waterProfile_sub_constIndicator_ge`,
  `ofReal_abs_le_eLpNorm_waterProfile_sub_wStar`, `norm_reducedReaction_constIndicator_ge`), and
  the Dirichlet sine coefficients of $1$ on $(-L, L)$ are non-summable
  (`not_summable_abs_sine_one_coeff`). Convergence holds in $L^2(\Omega)$
  (`tendsto_waterProfile_toLp_nhdsWithin`).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2601_06681

open TauCeti TauCeti.PDE TauCeti.PDE.DirichletW2p

attribute [local instance] instSeminormedAddCommGroupW1p instNormedSpaceW1p
  W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### Private measure helpers -/

private lemma waterMass_meas' {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} (v : CZeroOmega Ω) :
    AEStronglyMeasurable (fun x ↦ v x ^ 2 + 1)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  ((v.continuousOn.pow 2).add continuousOn_const).aestronglyMeasurable Ω.isOpen.measurableSet

private lemma waterMass_norm_le' {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} (v : CZeroOmega Ω)
    (x : EuclideanSpace ℝ (Fin n)) : ‖v x ^ 2 + 1‖ ≤ ‖v‖ ^ 2 + 1 := by
  have hvx : v x ^ 2 ≤ ‖v‖ ^ 2 := by
    nlinarith [v.norm_apply_le x, sq_abs (v x), abs_nonneg (v x), norm_nonneg v]
  rw [Real.norm_of_nonneg (by positivity)]; linarith

/-! ### Higher Fréchet differentiability ($C^2$ and $C^\infty$) of $W$ and $f$ -/

section FrechetDifferentiability

variable {n : ℕ} {hn : 0 < n} {Ω : Opens (EuclideanSpace ℝ (Fin n))}

private def mulCLM (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    CZeroOmega Ω →L[ℝ] CZeroOmega Ω →L[ℝ] CZeroOmega Ω :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ u.mul v
          map_add' := fun v₁ v₂ ↦ by ext x; simp [mul_add]
          map_smul' := fun c v ↦ by ext x; simp; ring }
      map_add' := fun u₁ u₂ ↦ by ext v x; simp [add_mul]
      map_smul' := fun c u ↦ by ext v x; simp; ring }
    1 fun u v ↦ by change ‖u.mul v‖ ≤ 1 * ‖u‖ * ‖v‖; simpa only [one_mul] using
      CZeroOmega.norm_mul_le u v

@[simp] private lemma mulCLM_apply (Ω : Opens (EuclideanSpace ℝ (Fin n))) (u v : CZeroOmega Ω) :
    mulCLM Ω u v = u.mul v := rfl

private def dWaterLeft (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    CZeroOmega Ω → (CZeroOmega Ω →L[ℝ] DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))) →
      (CZeroOmega Ω →L[ℝ] DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  fun v T ↦ (-2 : ℝ) • ((ContinuousLinearMap.compL ℝ (CZeroOmega Ω) (CZeroOmega Ω)
    (DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))) T) (mulCLM Ω v))

private def dWaterRight (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    (CZeroOmega Ω →L[ℝ] DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))) →L[ℝ]
      (CZeroOmega Ω →L[ℝ] CZeroOmega Ω →L[ℝ] CZeroOmega Ω) :=
  let ι : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n))) →L[ℝ] CZeroOmega Ω :=
    (dirichletC0ToCZeroOmega Ω).toContinuousLinearMap
  let s1 := ContinuousLinearMap.compL ℝ (CZeroOmega Ω)
    (DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))) (CZeroOmega Ω) ι
  let s2 := ContinuousLinearMap.compL ℝ (CZeroOmega Ω) (CZeroOmega Ω)
    (CZeroOmega Ω →L[ℝ] CZeroOmega Ω) (mulCLM Ω)
  let s3 := (ContinuousLinearMap.flipₗᵢ ℝ (CZeroOmega Ω) (CZeroOmega Ω)
    (CZeroOmega Ω)).toLinearIsometry.toContinuousLinearMap
  s3.comp (s2.comp s1)

private def dWaterOp (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    CZeroOmega Ω × (CZeroOmega Ω →L[ℝ] DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))) →
      (CZeroOmega Ω →L[ℝ] CZeroOmega Ω →L[ℝ]
        DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  fun p ↦ (ContinuousLinearMap.compL ℝ (CZeroOmega Ω) (CZeroOmega Ω)
    (DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))) (dWaterLeft Ω p.1 p.2)).comp
    (dWaterRight Ω p.2)

@[simp] private lemma dWaterOp_apply (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (v : CZeroOmega Ω)
    (T : CZeroOmega Ω →L[ℝ] DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (h g : CZeroOmega Ω) :
    dWaterOp Ω (v, T) h g =
      - T ((2 : ℝ) • (v.mul (h.mul (dirichletC0ToCZeroOmega Ω (T g))))) := by
  have h1 : dWaterOp Ω (v, T) h g =
      (-2 : ℝ) • T (v.mul (((dirichletC0ToCZeroOmega Ω) (T g)).mul h)) := rfl
  have hcomm : ((dirichletC0ToCZeroOmega Ω) (T g)).mul h =
      h.mul ((dirichletC0ToCZeroOmega Ω) (T g)) := by ext x; simp [mul_comm]
  rw [h1, hcomm, neg_smul, ← map_smul]

private lemma contDiff_dWaterOp (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    ContDiff ℝ (⊤ : ℕ∞) (dWaterOp Ω) := by
  let X := CZeroOmega Ω
  let Y := DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))
  have hcompB : ContDiff ℝ (⊤ : ℕ∞) (fun q : (X →L[ℝ] Y) × (X →L[ℝ] X) ↦
      ContinuousLinearMap.compL ℝ X X Y q.1 q.2) :=
    (ContinuousLinearMap.compL ℝ X X Y).isBoundedBilinearMap.contDiff
  have hleft : ContDiff ℝ (⊤ : ℕ∞) (fun p : X × (X →L[ℝ] Y) ↦ dWaterLeft Ω p.1 p.2) :=
    ContDiff.const_smul (-2 : ℝ) (hcompB.comp (contDiff_snd.prodMk
      ((mulCLM Ω).contDiff.comp contDiff_fst)))
  have hright : ContDiff ℝ (⊤ : ℕ∞) (fun p : X × (X →L[ℝ] Y) ↦ dWaterRight Ω p.2) :=
    contDiff_const.clm_apply contDiff_snd
  let compOp := (ContinuousLinearMap.compL ℝ X (X →L[ℝ] X) (X →L[ℝ] Y)).comp
    (ContinuousLinearMap.compL ℝ X X Y)
  exact (compOp.isBoundedBilinearMap.contDiff).comp (hleft.prodMk hright)

/-- Fr\'echet derivative of the elliptic water resolvent $v \mapsto S_v$ at $v$, sending
direction $h$ and forcing $g$ to $-S_v(2 v h\, S_v g)$. -/
def waterResolventDeriv (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (v : CZeroOmega Ω) :
    CZeroOmega Ω →L[ℝ]
      (CZeroOmega Ω →L[ℝ] DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  dWaterOp Ω (v, waterResolvent hΩ hd_w v)

/-- Pointwise evaluation of the resolvent derivative `waterResolventDeriv hΩ hd_w v h g`. -/
@[simp] theorem waterResolventDeriv_apply (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (v h g : CZeroOmega Ω) :
    waterResolventDeriv hΩ hd_w v h g = - waterResolvent hΩ hd_w v
      ((2 : ℝ) • (v.mul (h.mul (dirichletC0ToCZeroOmega Ω (waterResolvent hΩ hd_w v g))))) :=
  dWaterOp_apply Ω v (waterResolvent hΩ hd_w v) h g

/-- Fr\'echet differentiability of the elliptic water resolvent $v \mapsto S_v$ in operator norm. -/
theorem hasFDerivAt_waterResolvent (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (v : CZeroOmega Ω) :
    HasFDerivAt (waterResolvent hΩ hd_w) (waterResolventDeriv hΩ hd_w v) v := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hdiff_bound : ∀ h g : CZeroOmega Ω,
      ‖waterResolvent hΩ hd_w (v + h) g - waterResolvent hΩ hd_w v g‖ ≤
        (2 * ‖v‖ + ‖h‖) * ‖h‖ * ‖g‖ := fun h g ↦ by
    rw [waterResolvent_second_resolvent_eq hΩ hd_w (v + h) v g, norm_neg]
    have hsq : (v + h).mul (v + h) - v.mul v = ((2 : ℝ) • v + h).mul h := by
      ext x; simp only [CZeroOmega.sub_apply, CZeroOmega.mul_apply, CZeroOmega.add_apply,
        CZeroOmega.smul_apply]; ring
    refine (norm_waterResolvent_apply_le hΩ hd_w (v + h) _).trans
      ((CZeroOmega.norm_mul_le _ _).trans ?_)
    rw [hsq, (dirichletC0ToCZeroOmega Ω).norm_map]
    refine (mul_le_mul (CZeroOmega.norm_mul_le _ _) (norm_waterResolvent_apply_le hΩ hd_w v g)
      (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans ?_
    gcongr
    exact (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg (by positivity)])
  have hrem_bound : ∀ h : CZeroOmega Ω, ‖waterResolvent hΩ hd_w (v + h) - waterResolvent hΩ hd_w v -
      waterResolventDeriv hΩ hd_w v h‖ ≤ (2 * ‖v‖ * (2 * ‖v‖ + ‖h‖) + 1) * ‖h‖ ^ 2 := fun h ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g ↦ ?_
    rw [sub_apply, sub_apply, waterResolventDeriv_apply]
    let Sg := dirichletC0ToCZeroOmega Ω (waterResolvent hΩ hd_w v g)
    have hSg : ‖Sg‖ ≤ ‖g‖ := by
      simpa only [Sg, (dirichletC0ToCZeroOmega Ω).norm_map] using
        norm_waterResolvent_apply_le hΩ hd_w v g
    have hsplit : (v + h).mul (v + h) - v.mul v = (2 : ℝ) • (v.mul h) + h.mul h := by
      ext x; simp only [CZeroOmega.sub_apply, CZeroOmega.mul_apply, CZeroOmega.add_apply,
        CZeroOmega.smul_apply]; ring
    have h2 : (2 : ℝ) • (v.mul (h.mul Sg)) = ((2 : ℝ) • (v.mul h)).mul Sg := by
      ext x; simp only [CZeroOmega.smul_apply, CZeroOmega.mul_apply]; ring
    have hid : waterResolvent hΩ hd_w (v + h) g - waterResolvent hΩ hd_w v g -
          (- waterResolvent hΩ hd_w v ((2 : ℝ) • (v.mul (h.mul Sg)))) =
        - (waterResolvent hΩ hd_w (v + h) (((2 : ℝ) • (v.mul h)).mul Sg) -
            waterResolvent hΩ hd_w v (((2 : ℝ) • (v.mul h)).mul Sg)) -
          waterResolvent hΩ hd_w (v + h) ((h.mul h).mul Sg) := by
      rw [waterResolvent_second_resolvent_eq hΩ hd_w (v + h) v g, hsplit, h2,
        show ((2 : ℝ) • (v.mul h) + h.mul h).mul Sg = ((2 : ℝ) • (v.mul h)).mul Sg +
          (h.mul h).mul Sg from by ext x; simp [add_mul], map_add]; abel
    rw [hid]
    have ht1 : ‖waterResolvent hΩ hd_w (v + h) (((2 : ℝ) • (v.mul h)).mul Sg) -
          waterResolvent hΩ hd_w v (((2 : ℝ) • (v.mul h)).mul Sg)‖ ≤
        (2 * ‖v‖ + ‖h‖) * ‖h‖ * (2 * ‖v‖ * ‖h‖ * ‖g‖) := by
      refine (hdiff_bound h _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      calc ‖((2 : ℝ) • (v.mul h)).mul Sg‖ ≤ ‖(2 : ℝ) • (v.mul h)‖ * ‖Sg‖ :=
            CZeroOmega.norm_mul_le _ _
        _ ≤ 2 * (‖v‖ * ‖h‖) * ‖g‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity)]
            exact mul_le_mul (mul_le_mul_of_nonneg_left (CZeroOmega.norm_mul_le v h)
              (by positivity)) hSg (norm_nonneg _) (by positivity)
        _ = 2 * ‖v‖ * ‖h‖ * ‖g‖ := by ring
    have ht2 : ‖waterResolvent hΩ hd_w (v + h) ((h.mul h).mul Sg)‖ ≤ ‖h‖ ^ 2 * ‖g‖ := by
      refine (norm_waterResolvent_apply_le hΩ hd_w (v + h) _).trans
        ((CZeroOmega.norm_mul_le _ _).trans ?_)
      exact (mul_le_mul (CZeroOmega.norm_mul_le h h) hSg (norm_nonneg _) (by positivity)).trans_eq
        (by ring)
    exact (norm_sub_le _ _).trans (by rw [norm_neg]; exact (add_le_add ht1 ht2).trans_eq (by ring))
  refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
  let M : ℝ := 2 * ‖v‖ * (2 * ‖v‖ + 1) + 1; have hM : 0 < M := by positivity
  refine Metric.eventually_nhds_iff.2 ⟨min 1 (ε / M), lt_min zero_lt_one (div_pos hε hM),
    fun {h} hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  have hh1 : ‖h‖ ≤ 1 := (hh.trans_le (min_le_left _ _)).le
  have hhε : ‖h‖ ≤ ε / M := (hh.trans_le (min_le_right _ _)).le
  calc ‖waterResolvent hΩ hd_w (v + h) - waterResolvent hΩ hd_w v -
          waterResolventDeriv hΩ hd_w v h‖
      ≤ (2 * ‖v‖ * (2 * ‖v‖ + ‖h‖) + 1) * ‖h‖ ^ 2 := hrem_bound h
    _ ≤ M * ‖h‖ ^ 2 := by dsimp only [M]; gcongr
    _ = (M * ‖h‖) * ‖h‖ := by ring
    _ ≤ ε * ‖h‖ := by
        gcongr; exact (mul_le_mul_of_nonneg_left hhε hM.le).trans_eq (mul_div_cancel₀ ε hM.ne')

/-- The elliptic water resolvent $v \mapsto S_v$ is $C^\infty$ Fr\'echet differentiable. -/
theorem contDiff_waterResolvent (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) : ContDiff ℝ (⊤ : ℕ∞) (waterResolvent hΩ hd_w) := by
  have hdiff : Differentiable ℝ (waterResolvent hΩ hd_w) := fun v ↦
    (hasFDerivAt_waterResolvent hΩ hd_w v).differentiableAt
  have hfderiv : fderiv ℝ (waterResolvent hΩ hd_w) = fun v ↦ waterResolventDeriv hΩ hd_w v :=
    funext fun v ↦ (hasFDerivAt_waterResolvent hΩ hd_w v).fderiv
  rw [contDiff_infty]; intro m
  induction m with
  | zero => exact contDiff_zero.2 hdiff.continuous
  | succ m ih =>
      rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
      refine ⟨hdiff, fun h ↦ absurd h (by simp), ?_⟩; rw [hfderiv]
      exact ((contDiff_dWaterOp Ω).of_le (WithTop.coe_le_coe.2 le_top)).comp (contDiff_id.prodMk ih)

/-- The elliptic water resolvent $v \mapsto S_v$ is $C^2$ Fr\'echet differentiable. -/
theorem contDiff_two_waterResolvent (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) : ContDiff ℝ 2 (waterResolvent hΩ hd_w) :=
  (contDiff_waterResolvent hΩ hd_w).of_le (WithTop.coe_le_coe.2 le_top)

/-- First Fr\'echet derivative $W'(v) : C_{0,\Omega}(\mathbb{R}^n) \toL[\mathbb{R}] C_0(\Omega)$
of the water profile $W(v)$. -/
@[expose] def waterProfileDeriv (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (A : ℝ) (v : CZeroOmega Ω) :
    CZeroOmega Ω →L[ℝ] DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
  (ContinuousLinearMap.apply ℝ (DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (CZeroOmega.constIndicator Ω A)).comp (waterResolventDeriv hΩ hd_w v)

/-- Pointwise evaluation of the water-profile derivative `waterProfileDeriv hΩ hd_w A v h`. -/
@[simp] theorem waterProfileDeriv_apply (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (A : ℝ) (v h : CZeroOmega Ω) :
    waterProfileDeriv hΩ hd_w A v h = - waterResolvent hΩ hd_w v
      ((2 : ℝ) • (v.mul (h.mul (dirichletC0ToCZeroOmega Ω (waterProfile hΩ hd_w A v))))) :=
  waterResolventDeriv_apply hΩ hd_w v h (CZeroOmega.constIndicator Ω A)

/-- First Fr\'echet derivative of $v \mapsto W(v)$ at any $v \in C_{0,\Omega}(\mathbb{R}^n)$. -/
theorem hasFDerivAt_waterProfile (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (A : ℝ) (v : CZeroOmega Ω) :
    HasFDerivAt (waterProfile hΩ hd_w A) (waterProfileDeriv hΩ hd_w A v) v :=
  (ContinuousLinearMap.apply ℝ (DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (CZeroOmega.constIndicator Ω A)).hasFDerivAt.comp v (hasFDerivAt_waterResolvent hΩ hd_w v)

/-- Identification of `fderiv ℝ (waterProfile hΩ hd_w A) v` with `waterProfileDeriv hΩ hd_w A v`. -/
theorem fderiv_waterProfile_eq (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (A : ℝ) (v : CZeroOmega Ω) :
    fderiv ℝ (waterProfile hΩ hd_w A) v = waterProfileDeriv hΩ hd_w A v :=
  (hasFDerivAt_waterProfile hΩ hd_w A v).fderiv

/-- The water profile $v \mapsto W(v)$ is $C^\infty$ Fr\'echet differentiable. -/
theorem contDiff_waterProfile (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (A : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (waterProfile hΩ hd_w A) :=
  (ContinuousLinearMap.apply ℝ (DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (CZeroOmega.constIndicator Ω A)).contDiff.comp (contDiff_waterResolvent hΩ hd_w)

/-- The water profile $v \mapsto W(v)$ is $C^2$ Fr\'echet differentiable. -/
theorem contDiff_two_waterProfile (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (A : ℝ) : ContDiff ℝ 2 (waterProfile hΩ hd_w A) :=
  (contDiff_waterProfile hΩ hd_w A).of_le (WithTop.coe_le_coe.2 le_top)

/-- The water profile $v \mapsto W(v)$, viewed into $C_{0,\Omega}(\mathbb{R}^n)$, is $C^\infty$
Fr\'echet differentiable. -/
theorem contDiff_waterProfileCZeroOmega
    (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (A : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun v ↦ dirichletC0ToCZeroOmega Ω (waterProfile hΩ hd_w A v)) :=
  (dirichletC0ToCZeroOmega Ω).toContinuousLinearMap.contDiff.comp
    (contDiff_waterProfile hΩ hd_w A)

/-- Second Fr\'echet derivative bilinear map of $v \mapsto W(v)$ at $v$. -/
@[expose] def waterProfileSecondDeriv (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (A : ℝ) (v : CZeroOmega Ω) :
    CZeroOmega Ω →L[ℝ]
      CZeroOmega Ω →L[ℝ] DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
  fderiv ℝ (waterProfileDeriv hΩ hd_w A) v

/-- Exact second Fr\'echet derivative formula for $W''(v)(k, h)$:
$(d_w \Delta - (v^2 + 1))(W''(v)(k, h)) = 2 W(v) h k + 2 v (W'(v) h \cdot k + W'(v) k \cdot h)$. -/
theorem fderiv_fderiv_waterProfile_apply
    (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (A : ℝ) (v k h : CZeroOmega Ω) :
    fderiv ℝ (fderiv ℝ (waterProfile hΩ hd_w A)) v k h =
      - waterResolvent hΩ hd_w v
        ((2 : ℝ) • ((dirichletC0ToCZeroOmega Ω (waterProfile hΩ hd_w A v)).mul (h.mul k)) +
          (2 : ℝ) • (v.mul
            ((dirichletC0ToCZeroOmega Ω (waterProfileDeriv hΩ hd_w A v h)).mul k +
              (dirichletC0ToCZeroOmega Ω (waterProfileDeriv hΩ hd_w A v k)).mul h))) := by
  have hfeq : fderiv ℝ (waterProfile hΩ hd_w A) = waterProfileDeriv hΩ hd_w A :=
    funext (fderiv_waterProfile_eq hΩ hd_w A)
  rw [hfeq]
  have hcd1 : ContDiff ℝ 1 (waterProfileDeriv hΩ hd_w A) := by
    rw [← hfeq]; exact (contDiff_succ_iff_fderiv.1 (contDiff_two_waterProfile hΩ hd_w A)).2.2
  have happ : fderiv ℝ (waterProfileDeriv hΩ hd_w A) v k h =
      fderiv ℝ (fun x ↦ waterProfileDeriv hΩ hd_w A x h) v k := by
    have ha := (ContinuousLinearMap.apply ℝ
      (DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))) h).hasFDerivAt.comp v
      (hcd1.differentiable one_ne_zero v).hasFDerivAt
    exact (congrFun (congrArg DFunLike.coe ha.fderiv) k).symm
  rw [happ]
  let ι : DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n))) →L[ℝ] CZeroOmega Ω :=
    (dirichletC0ToCZeroOmega Ω).toContinuousLinearMap
  let evalCLM : (CZeroOmega Ω →L[ℝ] DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n)))) →L[ℝ]
      CZeroOmega Ω →L[ℝ] DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    ContinuousLinearMap.id ℝ _
  let g : CZeroOmega Ω → CZeroOmega Ω := fun x ↦
    (2 : ℝ) • (x.mul (h.mul (ι (waterProfile hΩ hd_w A x))))
  let g' : CZeroOmega Ω →L[ℝ] CZeroOmega Ω :=
    (2 : ℝ) • ((mulCLM Ω).flip (h.mul (ι (waterProfile hΩ hd_w A v)))) +
      (2 : ℝ) • ((mulCLM Ω v).comp ((mulCLM Ω h).comp (ι.comp (waterProfileDeriv hΩ hd_w A v))))
  have hg_deriv : HasFDerivAt g g' v := by
    let p₁ : CZeroOmega Ω → CZeroOmega Ω := fun x ↦ mulCLM Ω h (ι (waterProfile hΩ hd_w A x))
    have hp₁ : HasFDerivAt p₁ ((mulCLM Ω h).comp (ι.comp (waterProfileDeriv hΩ hd_w A v))) v :=
      ((mulCLM Ω h).comp ι).hasFDerivAt.comp v (hasFDerivAt_waterProfile hΩ hd_w A v)
    refine (((mulCLM Ω).hasFDerivAt_of_bilinear (hasFDerivAt_id v) hp₁).const_smul
      (2 : ℝ)).congr_fderiv ?_
    ext x y
    simp only [g', add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.precompR_apply,
      ContinuousLinearMap.precompL_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.id_apply, id_eq, mulCLM_apply, CZeroOmega.add_apply,
      CZeroOmega.smul_apply, p₁]; ring
  have hneg_deriv : HasFDerivAt (fun x ↦ - evalCLM (waterResolvent hΩ hd_w x) (g x))
      (- (evalCLM.precompR (CZeroOmega Ω) (waterResolvent hΩ hd_w v) g' +
        evalCLM.precompL (CZeroOmega Ω) (waterResolventDeriv hΩ hd_w v) (g v))) v :=
    (evalCLM.hasFDerivAt_of_bilinear (hasFDerivAt_waterResolvent hΩ hd_w v) hg_deriv).neg
  have hfun_eq : (fun x ↦ waterProfileDeriv hΩ hd_w A x h) =
      fun x ↦ - evalCLM (waterResolvent hΩ hd_w x) (g x) :=
    funext fun x ↦ waterProfileDeriv_apply hΩ hd_w A x h
  rw [hfun_eq, hneg_deriv.fderiv]
  simp only [evalCLM, neg_apply, add_apply, ContinuousLinearMap.precompR_apply,
    ContinuousLinearMap.precompL_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,
    waterResolventDeriv_apply, g]
  have hWg : waterResolvent hΩ hd_w v ((2 : ℝ) • (v.mul (h.mul (ι (waterProfile hΩ hd_w A v))))) =
      - waterProfileDeriv hΩ hd_w A v h := by
    dsimp only [ι]; rw [waterProfileDeriv_apply, neg_neg]; rfl
  rw [hWg]
  have hneg_in : -waterResolvent hΩ hd_w v ((2 : ℝ) • (v.mul (k.mul (dirichletC0ToCZeroOmega Ω
      (-waterProfileDeriv hΩ hd_w A v h))))) = waterResolvent hΩ hd_w v ((2 : ℝ) • (v.mul
      ((dirichletC0ToCZeroOmega Ω (waterProfileDeriv hΩ hd_w A v h)).mul k))) := by
    rw [← map_neg]; congr 1; ext x
    simp only [map_neg, CZeroOmega.neg_apply, CZeroOmega.smul_apply, CZeroOmega.mul_apply]; ring
  have hrhs_in : g' k = (2 : ℝ) • ((dirichletC0ToCZeroOmega Ω
      (waterProfile hΩ hd_w A v)).mul (h.mul k)) + (2 : ℝ) • (v.mul
      ((dirichletC0ToCZeroOmega Ω (waterProfileDeriv hΩ hd_w A v k)).mul h)) := by
    ext x
    simp only [g', add_apply, smul_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.comp_apply, mulCLM_apply, CZeroOmega.add_apply, CZeroOmega.smul_apply,
      CZeroOmega.mul_apply]
    have hι1 : (ι (waterProfile hΩ hd_w A v)) x =
        (dirichletC0ToCZeroOmega Ω (waterProfile hΩ hd_w A v)) x := rfl
    have hι2 : (ι (waterProfileDeriv hΩ hd_w A v k)) x =
        (dirichletC0ToCZeroOmega Ω (waterProfileDeriv hΩ hd_w A v k)) x := rfl
    rw [hι1, hι2]; ring
  rw [hrhs_in, hneg_in, ← map_add]; congr 2; ext x
  simp only [CZeroOmega.add_apply, CZeroOmega.smul_apply, CZeroOmega.mul_apply]; ring

/-- Operator-norm bound $\|W'(v)\| \le 2 |A| \|v\|_\infty$ (independent of $d_w > 0$). -/
theorem norm_fderiv_waterProfile_le (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (A : ℝ) (v : CZeroOmega Ω) :
    ‖fderiv ℝ (waterProfile hΩ hd_w A) v‖ ≤ 2 * |A| * ‖v‖ := by
  rw [fderiv_waterProfile_eq]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
  rw [waterProfileDeriv_apply, norm_neg]
  refine (norm_waterResolvent_apply_le hΩ hd_w v _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have h1 : ‖v.mul (h.mul (dirichletC0ToCZeroOmega Ω (waterProfile hΩ hd_w A v)))‖ ≤
      ‖v‖ * (‖h‖ * |A|) := by
    refine (CZeroOmega.norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg v))
    refine (CZeroOmega.norm_mul_le _ _).trans ?_
    rw [(dirichletC0ToCZeroOmega Ω).norm_map]
    exact mul_le_mul_of_nonneg_left (norm_waterProfile_le hΩ hd_w A v) (norm_nonneg h)
  linarith

/-- Operator-norm bound $\|D^2 W(v)\| \le (2 + 8 \|v\|_\infty^2) |A|$ (independent of $d_w > 0$). -/
theorem norm_fderiv_fderiv_waterProfile_le
    (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (A : ℝ) (v : CZeroOmega Ω) :
    ‖fderiv ℝ (fderiv ℝ (waterProfile hΩ hd_w A)) v‖ ≤ (2 + 8 * ‖v‖ ^ 2) * |A| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun k ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
  rw [fderiv_fderiv_waterProfile_apply hΩ hd_w A v k h, norm_neg]
  refine (norm_waterResolvent_apply_le hΩ hd_w v _).trans ?_
  have hW_norm : ‖dirichletC0ToCZeroOmega Ω (waterProfile hΩ hd_w A v)‖ ≤ |A| := by
    rw [(dirichletC0ToCZeroOmega Ω).norm_map]; exact norm_waterProfile_le hΩ hd_w A v
  have hW'_le : ∀ w : CZeroOmega Ω,
      ‖dirichletC0ToCZeroOmega Ω (waterProfileDeriv hΩ hd_w A v w)‖ ≤
        2 * |A| * ‖v‖ * ‖w‖ := fun w ↦ by
    rw [(dirichletC0ToCZeroOmega Ω).norm_map, ← fderiv_waterProfile_eq hΩ hd_w A v]
    exact (ContinuousLinearMap.le_opNorm _ w).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_waterProfile_le hΩ hd_w A v) (norm_nonneg w))
  have ht1 : ‖(2 : ℝ) • ((dirichletC0ToCZeroOmega Ω (waterProfile hΩ hd_w A v)).mul
      (h.mul k))‖ ≤ 2 * |A| * ‖k‖ * ‖h‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hmul := (CZeroOmega.norm_mul_le _ _).trans (mul_le_mul hW_norm (CZeroOmega.norm_mul_le h k)
      (norm_nonneg _) (abs_nonneg A))
    linarith [show 2 * (|A| * (‖h‖ * ‖k‖)) = 2 * |A| * ‖k‖ * ‖h‖ by ring]
  have ht2 : ‖(2 : ℝ) • (v.mul
      ((dirichletC0ToCZeroOmega Ω (waterProfileDeriv hΩ hd_w A v h)).mul k +
        (dirichletC0ToCZeroOmega Ω (waterProfileDeriv hΩ hd_w A v k)).mul h))‖ ≤
      8 * |A| * ‖v‖ ^ 2 * ‖k‖ * ‖h‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hsum : ‖(dirichletC0ToCZeroOmega Ω (waterProfileDeriv hΩ hd_w A v h)).mul k +
        (dirichletC0ToCZeroOmega Ω (waterProfileDeriv hΩ hd_w A v k)).mul h‖ ≤
        4 * |A| * ‖v‖ * ‖k‖ * ‖h‖ := (norm_add_le _ _).trans (by
      have ha := (CZeroOmega.norm_mul_le _ k).trans
        (mul_le_mul_of_nonneg_right (hW'_le h) (norm_nonneg k))
      have hb := (CZeroOmega.norm_mul_le _ h).trans
        (mul_le_mul_of_nonneg_right (hW'_le k) (norm_nonneg h))
      linarith)
    calc 2 * ‖v.mul _‖ ≤ 2 * (‖v‖ * ‖_‖) :=
          mul_le_mul_of_nonneg_left (CZeroOmega.norm_mul_le _ _) (by positivity)
      _ ≤ 2 * (‖v‖ * (4 * |A| * ‖v‖ * ‖k‖ * ‖h‖)) := by gcongr
      _ = 8 * |A| * ‖v‖ ^ 2 * ‖k‖ * ‖h‖ := by ring
  exact (norm_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))

/-- Operator-norm bound on `iteratedFDeriv ℝ 2 (waterProfile hΩ hd_w A) v`. -/
theorem norm_iteratedFDeriv_two_waterProfile_le
    (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (A : ℝ) (v : CZeroOmega Ω) :
    ‖iteratedFDeriv ℝ 2 (waterProfile hΩ hd_w A) v‖ ≤ (2 + 8 * ‖v‖ ^ 2) * |A| := by
  have h := TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two (𝕜 := ℝ)
    (waterProfile hΩ hd_w A) v
  have hnorm : ‖iteratedFDeriv ℝ 2 (waterProfile hΩ hd_w A) v‖ =
      ‖fderiv ℝ (fderiv ℝ (waterProfile hΩ hd_w A)) v‖ := by
    rw [← h]; exact ((TauCeti.continuousMultilinearCurryFin2 ℝ (CZeroOmega Ω)
      (DirichletC0Space (Ω : Set (EuclideanSpace ℝ (Fin n))))).norm_map _).symm
  rw [hnorm]; exact norm_fderiv_fderiv_waterProfile_le hΩ hd_w A v

/-- The reduced Klausmeier reaction nonlinearity $f(v) = v^2 W(v) - B v$ on
$C_{0,\Omega}(\mathbb{R}^n)$. -/
@[expose] def reducedReaction (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (A B : ℝ) (v : CZeroOmega Ω) : CZeroOmega Ω :=
  (v.mul v).mul (dirichletC0ToCZeroOmega Ω (waterProfile hΩ hd_w A v)) - B • v

/-- Pointwise evaluation of `reducedReaction hΩ hd_w A B v` at $x \in \mathbb{R}^n$. -/
theorem reducedReaction_apply (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (A B : ℝ) (v : CZeroOmega Ω) (x : EuclideanSpace ℝ (Fin n)) :
    reducedReaction hΩ hd_w A B v x =
      v x ^ 2 * (waterProfile hΩ hd_w A v).extendZero x - B * v x := by
  simp only [reducedReaction, CZeroOmega.sub_apply, CZeroOmega.mul_apply, CZeroOmega.smul_apply,
    dirichletC0ToCZeroOmega_apply]; ring

/-- The reduced reaction nonlinearity $f(v) = v^2 W(v) - B v$ is $C^\infty$ Fr\'echet
differentiable on $C_{0,\Omega}(\mathbb{R}^n)$. -/
theorem contDiff_reducedReaction (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (A B : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (reducedReaction hΩ hd_w A B) := by
  have hmul : ContDiff ℝ (⊤ : ℕ∞) (fun q : CZeroOmega Ω × CZeroOmega Ω ↦ mulCLM Ω q.1 q.2) :=
    (mulCLM Ω).isBoundedBilinearMap.contDiff
  have hsq : ContDiff ℝ (⊤ : ℕ∞) (fun v : CZeroOmega Ω ↦ v.mul v) :=
    hmul.comp (contDiff_id.prodMk contDiff_id)
  exact (hmul.comp (hsq.prodMk (contDiff_waterProfileCZeroOmega hΩ hd_w A))).sub
    (contDiff_id.const_smul B)

/-- The reduced reaction nonlinearity $f(v) = v^2 W(v) - B v$ is $C^2$ Fr\'echet
differentiable on $C_{0,\Omega}(\mathbb{R}^n)$. -/
theorem contDiff_two_reducedReaction (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (A B : ℝ) : ContDiff ℝ 2 (reducedReaction hΩ hd_w A B) :=
  (contDiff_reducedReaction hΩ hd_w A B).of_le (WithTop.coe_le_coe.2 le_top)

end FrechetDifferentiability

/-! ### Singular limit $d_w \to 0^+$: erratum witness and repaired $L^2(\Omega)$ convergence -/

section SingularLimit

variable {n : ℕ} {hn : 0 < n} {Ω : Opens (EuclideanSpace ℝ (Fin n))}

/-- **Erratum counterexample (pointwise interior gap)**: for any $\varepsilon < |w_*|$ and any
$d_w > 0$, there exists an interior point $x \in \Omega$ with $|W(v_*)(x) - w_*| > \varepsilon$. -/
theorem exists_lt_abs_waterProfile_sub_wStar
    (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (A v_star : ℝ) {ε : ℝ} (hε : ε < |A / (v_star ^ 2 + 1)|) :
    ∃ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ε < |(waterProfile hΩ hd_w A (CZeroOmega.constIndicator Ω v_star)).extendZero x -
        A / (v_star ^ 2 + 1)| := by
  set w_star := A / (v_star ^ 2 + 1)
  set Wv := waterProfile hΩ hd_w A (CZeroOmega.constIndicator Ω v_star)
  obtain ⟨z, hz⟩ := frontier_nonempty_of_isC11Domain hΩ
  have hz0 : Wv.extendZero z = 0 := Wv.extendZero_of_notMem_interior hz.2
  have hmem : Metric.ball (Wv.extendZero z) (|w_star| - ε) ∈ 𝓝 (Wv.extendZero z) :=
    Metric.ball_mem_nhds _ (sub_pos.2 hε)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
    (Wv.continuous_extendZero.continuousAt.preimage_mem_nhds hmem)
  obtain ⟨x, hxΩ, hxδ⟩ := (mem_closure_iff_nhds_basis Metric.nhds_basis_ball).1
    (frontier_subset_closure hz) δ hδ
  have hx_lt : |Wv.extendZero x| < |w_star| - ε := by
    simpa [Real.dist_eq, hz0] using hball hxδ
  have h1 : |w_star| - |Wv.extendZero x| ≤ |Wv.extendZero x - w_star| := by
    rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub w_star (Wv.extendZero x)
  exact ⟨x, hxΩ, by linarith⟩

/-- **Erratum counterexample (supremum norm on $C_{0,\Omega}(\mathbb{R}^n)$)**:
$\|W(v_*) - w_*\|_{L^\infty(\Omega)} \ge |w_*|$ for every $d_w > 0$. -/
theorem norm_waterProfile_sub_constIndicator_ge
    (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (A v_star : ℝ) :
    |A / (v_star ^ 2 + 1)| ≤ ‖dirichletC0ToCZeroOmega Ω
        (waterProfile hΩ hd_w A (CZeroOmega.constIndicator Ω v_star)) -
      CZeroOmega.constIndicator Ω (A / (v_star ^ 2 + 1))‖ := by
  set w_star := A / (v_star ^ 2 + 1)
  set D := dirichletC0ToCZeroOmega Ω
    (waterProfile hΩ hd_w A (CZeroOmega.constIndicator Ω v_star)) -
    CZeroOmega.constIndicator Ω w_star
  refine le_of_forall_lt_imp_le_of_dense fun ε hε ↦ ?_
  obtain ⟨x, hxΩ, hlt⟩ := exists_lt_abs_waterProfile_sub_wStar hΩ hd_w A v_star hε
  have hDx : D x = (waterProfile hΩ hd_w A (CZeroOmega.constIndicator Ω v_star)).extendZero x -
      w_star := by
    simp only [D, CZeroOmega.sub_apply, dirichletC0ToCZeroOmega_apply,
      CZeroOmega.constIndicator_apply_mem Ω w_star hxΩ]
  exact hlt.le.trans (hDx ▸ D.norm_apply_le x)

/-- **Erratum counterexample (essential $L^\infty(\Omega)$ norm)**: for every $d_w > 0$,
$\|W(v_*) - w_*\|_{L^\infty(\Omega)} \ge |w_*|$. -/
theorem ofReal_abs_le_eLpNorm_waterProfile_sub_wStar
    (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (A v_star : ℝ) :
    ENNReal.ofReal |A / (v_star ^ 2 + 1)| ≤
      eLpNorm
        (fun x ↦ (waterProfile hΩ hd_w A (CZeroOmega.constIndicator Ω v_star)).extendZero x -
          A / (v_star ^ 2 + 1))
        ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  set w_star := A / (v_star ^ 2 + 1)
  set Wv := waterProfile hΩ hd_w A (CZeroOmega.constIndicator Ω v_star)
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ Wv.extendZero x - w_star
  refine ENNReal.ofReal_le_of_le_toReal (le_of_forall_lt_imp_le_of_dense fun t ht ↦ ?_)
  rcases le_or_gt t 0 with ht0 | ht0
  · exact ht0.trans ENNReal.toReal_nonneg
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Ω : Set _)) :=
    (Wv.continuous_extendZero.sub continuous_const).aestronglyMeasurable
  have hfin : eLpNorm f ⊤ (volume.restrict (Ω : Set _)) ≠ ⊤ :=
    (memLp_top_of_bound hf_meas (‖Wv‖ + |w_star|) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]
      exact (abs_sub _ _).trans (add_le_add (Wv.abs_extendZero_le x) le_rfl))).eLpNorm_ne_top
  obtain ⟨x, hxΩ, hx_gt⟩ := exists_lt_abs_waterProfile_sub_wStar hΩ hd_w A v_star ht
  have hpos : 0 < (volume.restrict (Ω : Set _)) {y | t < |f y|} := by
    rw [Measure.restrict_apply' Ω.isOpen.measurableSet, Set.inter_comm]
    exact (Ω.isOpen.inter (isOpen_lt continuous_const
      (Wv.continuous_extendZero.sub continuous_const).abs)).measure_pos volume ⟨x, hxΩ, hx_gt⟩
  have hle_ess : ENNReal.ofReal t ≤ eLpNorm f ⊤ (volume.restrict (Ω : Set _)) := by
    by_contra hlt; push Not at hlt
    have hlt' : eLpNormEssSup f (volume.restrict (Ω : Set _)) < ENNReal.ofReal t := by
      rwa [eLpNorm_exponent_top] at hlt
    have hae : ∀ᵐ y ∂volume.restrict (Ω : Set _), |f y| ≤ t := by
      filter_upwards [ae_le_eLpNormEssSup (μ := volume.restrict (Ω : Set _)) (f := f)] with y hy
      by_contra hgt; push Not at hgt
      have h1 : ENNReal.ofReal t < ‖f y‖ₑ := by
        rw [← ofReal_norm, Real.norm_eq_abs]
        exact (ENNReal.ofReal_lt_ofReal_iff (ht0.trans hgt)).2 hgt
      exact (h1.trans_le hy).not_gt hlt'
    have hzero : (volume.restrict (Ω : Set _)) {y | t < |f y|} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hae] with y hy hgt; exact absurd hgt (not_lt.2 hy)
    exact hpos.ne' hzero
  simpa only [ENNReal.toReal_ofReal ht0.le] using ENNReal.toReal_mono hfin hle_ess

/-- Propagated $L^\infty$ failure for $f(v_*) = v_*^2 W(v_*) - B v_*$ at any constant steady state
$(v_*, w_*)$: $\|f(v_*)\|_\infty \ge v_*^2 |w_*|$ for every $d_w > 0$. -/
theorem norm_reducedReaction_constIndicator_ge
    (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w A B v_star w_star : ℝ} (hd_w : 0 < d_w)
    (hss : IsConstantSteadyState A B v_star w_star) :
    v_star ^ 2 * |w_star| ≤
      ‖reducedReaction hΩ hd_w A B (CZeroOmega.constIndicator Ω v_star)‖ := by
  have hmul_eq : v_star ^ 2 * w_star - B * v_star = 0 :=
    (isConstantSteadyState_iff A B v_star w_star).1 hss |>.1
  have hrel : reducedReaction hΩ hd_w A B (CZeroOmega.constIndicator Ω v_star) =
      v_star ^ 2 • (dirichletC0ToCZeroOmega Ω (waterProfile hΩ hd_w A
        (CZeroOmega.constIndicator Ω v_star)) - CZeroOmega.constIndicator Ω w_star) := by
    ext x; by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
    · rw [reducedReaction_apply, CZeroOmega.smul_apply, CZeroOmega.sub_apply,
        dirichletC0ToCZeroOmega_apply, CZeroOmega.constIndicator_apply_mem Ω v_star hx,
        CZeroOmega.constIndicator_apply_mem Ω w_star hx]; linarith
    · rw [reducedReaction_apply, CZeroOmega.smul_apply, CZeroOmega.sub_apply,
        dirichletC0ToCZeroOmega_apply, CZeroOmega.constIndicator_apply_notMem Ω v_star hx,
        CZeroOmega.constIndicator_apply_notMem Ω w_star hx,
        DirichletC0Space.extendZero_of_notMem_interior _ (by rwa [Ω.isOpen.interior_eq])]; ring
  rw [hrel, norm_smul, Real.norm_of_nonneg (sq_nonneg v_star), wStar_eq_div hss]
  exact mul_le_mul_of_nonneg_left
    (norm_waterProfile_sub_constIndicator_ge hΩ hd_w A v_star) (sq_nonneg v_star)

private lemma intervalIntegral_sine_one_coeff {L : ℝ} (hL : 0 < L) (m : ℕ) :
    ∫ t in (-L)..L, (1 / Real.sqrt L) *
        Real.sin (((2 * m + 1 : ℕ) : ℝ) * π * (t + L) / (2 * L)) =
      4 * Real.sqrt L / (((2 * m + 1 : ℕ) : ℝ) * π) := by
  have hsqrt : Real.sqrt L ≠ 0 := (Real.sqrt_pos.2 hL).ne'
  set k : ℕ := 2 * m + 1
  set c : ℝ := (k : ℝ) * π / (2 * L)
  have hc : c ≠ 0 := by positivity
  have hderiv : ∀ t ∈ uIcc (-L) L, HasDerivAt
      (fun s ↦ -(1 / Real.sqrt L) * Real.cos (c * (s + L)) / c)
      ((1 / Real.sqrt L) * Real.sin (c * (t + L))) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun s ↦ c * (s + L)) c t := by
      simpa using ((hasDerivAt_id' t).add_const L).const_mul c
    have h1 : HasDerivAt (fun s ↦ -(1 / Real.sqrt L) * Real.cos (c * (s + L)))
        (-(1 / Real.sqrt L) * (-Real.sin (c * (t + L)) * c)) t :=
      (hlin.cos).const_mul (-(1 / Real.sqrt L))
    refine (h1.div_const c).congr_deriv ?_
    field_simp [hc]
  have hint : ∫ t in (-L)..L, (1 / Real.sqrt L) * Real.sin
        (((2 * m + 1 : ℕ) : ℝ) * π * (t + L) / (2 * L)) =
      ∫ t in (-L)..L, (1 / Real.sqrt L) * Real.sin (c * (t + L)) :=
    intervalIntegral.integral_congr fun t _ ↦ by
      simp only [c, k, mul_div_right_comm]
  have hcont : Continuous (fun t ↦ (1 / Real.sqrt L) * Real.sin (c * (t + L))) :=
    continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul
      (continuous_id.add continuous_const)))
  rw [hint, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have harg1 : c * (L + L) = (k : ℝ) * π := by
    simp only [c]; rw [show L + L = 2 * L by ring, div_mul_cancel₀ _ (by positivity)]
  have hcos_k : Real.cos ((k : ℝ) * π) = -1 := by
    rw [Real.cos_nat_mul_pi k, show k = 2 * m + 1 from rfl, pow_add, pow_mul]; norm_num
  have hL_div : L / Real.sqrt L = Real.sqrt L := by
    rw [div_eq_iff hsqrt, Real.mul_self_sqrt hL.le]
  rw [harg1, show c * (-L + L) = 0 by ring, Real.cos_zero, hcos_k]
  calc - (1 / Real.sqrt L) * (-1) / c - (- (1 / Real.sqrt L) * 1 / c)
      = (2 / Real.sqrt L) / ((k : ℝ) * π / (2 * L)) := by simp only [c]; ring
    _ = (2 / Real.sqrt L) * (2 * L) / ((k : ℝ) * π) := div_div_eq_mul_div _ _ _
    _ = 4 * (L / Real.sqrt L) / ((k : ℝ) * π) := by ring
    _ = 4 * Real.sqrt L / ((k : ℝ) * π) := by rw [hL_div]

/-- **Non-summability of 1D Dirichlet sine coefficients of a constant** on $\Omega = (-L, L)$:
$a_{2m} = \frac{4\sqrt{L}}{(2m+1)\pi}$, so $\sum_{k=0}^\infty |a_k| = \infty$. -/
theorem not_summable_abs_sine_one_coeff {L : ℝ} (hL : 0 < L) :
    (∀ m : ℕ, (∫ t in (-L)..L, (1 / Real.sqrt L) *
        Real.sin (((2 * m + 1 : ℕ) : ℝ) * π * (t + L) / (2 * L))) =
      4 * Real.sqrt L / (((2 * m + 1 : ℕ) : ℝ) * π)) ∧
      ¬ Summable (fun k : ℕ ↦ |∫ t in (-L)..L, (1 / Real.sqrt L) *
        Real.sin (((k + 1 : ℕ) : ℝ) * π * (t + L) / (2 * L))|) := by
  refine ⟨fun m ↦ intervalIntegral_sine_one_coeff hL m, fun hs ↦ ?_⟩
  let a : ℕ → ℝ := fun k ↦ |∫ t in (-L)..L, (1 / Real.sqrt L) *
    Real.sin (((k + 1 : ℕ) : ℝ) * π * (t + L) / (2 * L))|
  let c₀ : ℝ := 4 * Real.sqrt L / π
  have hc₀ : 0 < c₀ := by positivity
  have ha_nonneg : ∀ k, 0 ≤ a k := fun k ↦ abs_nonneg _
  have ha_even : ∀ m : ℕ, a (2 * m) = c₀ / (2 * (m : ℝ) + 1) := fun m ↦ by
    dsimp only [a, c₀]
    rw [show 2 * m + 1 = 2 * m + 1 from rfl, intervalIntegral_sine_one_coeff hL m,
      abs_of_nonneg (by positivity)]
    push_cast; field_simp [Real.pi_ne_zero]
  have hsum_even_le : ∀ N : ℕ, ∑ m ∈ Finset.range N, a (2 * m) ≤ ∑' k, a k := fun N ↦ by
    have hinj : ∀ m₁ ∈ Finset.range N, ∀ m₂ ∈ Finset.range N, 2 * m₁ = 2 * m₂ → m₁ = m₂ :=
      fun _ _ _ _ h ↦ by omega
    rw [← Finset.sum_image hinj]
    exact hs.sum_le_tsum _ fun k _ ↦ ha_nonneg k
  have hblock : ∀ r : ℕ, (r : ℝ) * (c₀ / 4) ≤ ∑ m ∈ Finset.range (2 ^ r), a (2 * m) := by
    intro r
    induction r with
    | zero => simpa using ha_nonneg 0
    | succ r ih =>
        rw [pow_succ, show 2 ^ r * 2 = 2 ^ r + 2 ^ r by omega, Finset.sum_range_add]
        have htail : c₀ / 4 ≤ ∑ x ∈ Finset.range (2 ^ r), a (2 * (2 ^ r + x)) := by
          have hterm : ∀ x ∈ Finset.range (2 ^ r),
              c₀ / (4 * (2 ^ r : ℝ)) ≤ a (2 * (2 ^ r + x)) := fun x hx ↦ by
            rw [ha_even]
            have hnat : 2 * (2 ^ r + x) + 1 ≤ 4 * 2 ^ r := by
              have hx_lt := Finset.mem_range.1 hx
              have h1 := Nat.one_le_pow r 2 (by omega)
              omega
            have hden : 2 * ((2 ^ r + x : ℕ) : ℝ) + 1 ≤ 4 * (2 ^ r : ℝ) := by
              exact_mod_cast hnat
            exact div_le_div_of_nonneg_left hc₀.le (by positivity) hden
          calc c₀ / 4 = (2 ^ r : ℝ) * (c₀ / (4 * (2 ^ r : ℝ))) := by
                have h2r : (2 ^ r : ℝ) ≠ 0 := by positivity
                field_simp [h2r]
            _ = ∑ _ ∈ Finset.range (2 ^ r), c₀ / (4 * (2 ^ r : ℝ)) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
            _ ≤ ∑ x ∈ Finset.range (2 ^ r), a (2 * (2 ^ r + x)) := Finset.sum_le_sum hterm
        push_cast; linarith
  let R : ℕ := Nat.floor (max (∑' k, a k) 0 / (c₀ / 4)) + 1
  have hgt : ∑' k, a k < (R : ℝ) * (c₀ / 4) := by
    have h1 : max (∑' k, a k) 0 / (c₀ / 4) < (R : ℝ) := by
      dsimp only [R]; push_cast; exact Nat.lt_floor_add_one _
    exact (le_max_left _ _).trans_lt ((div_lt_iff₀ (by positivity)).1 h1)
  linarith [hblock R, hsum_even_le (2 ^ R)]

private lemma l2_inner_vec_mul_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (d_w : ℝ) (f g : Lp (EuclideanSpace ℝ (Fin n)) 2 μ) :
    d_w * ⟪f, g⟫_ℝ = ∫ x, d_w * (g x ⬝ᵥ f x) ∂μ := by
  rw [L2.inner_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma l2_integrable_vec_dot {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (d_w : ℝ) (f g : Lp (EuclideanSpace ℝ (Fin n)) 2 μ) :
    Integrable (fun x ↦ d_w * (g x ⬝ᵥ f x)) μ :=
  ((L2.integrable_inner (𝕜 := ℝ) f g).const_mul d_w).congr (ae_of_all _ fun x ↦ by
    dsimp only; rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm])

private lemma l2_real_inner_sub_eq_inner {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (c : ℝ) (u w ψ aLp : Lp ℝ 2 μ) (m : α → ℝ)
    (hint2 : Integrable (fun x ↦ m x * u x * ψ x) μ)
    (hae : ∀ᵐ x ∂μ, c * (u x - w x) * ψ x = m x * u x * ψ x - aLp x * ψ x) :
    c * ⟪u - w, ψ⟫_ℝ = (∫ x, m x * u x * ψ x ∂μ) - ⟪aLp, ψ⟫_ℝ := by
  have hintA : Integrable (fun x ↦ aLp x * ψ x) μ := (Lp.memLp aLp).integrable_mul (Lp.memLp ψ)
  have ha_in : ⟪aLp, ψ⟫_ℝ = ∫ x, aLp x * ψ x ∂μ := by
    rw [L2.inner_def]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    exact mul_comm _ _
  rw [ha_in, L2.inner_def, ← integral_const_mul, ← integral_sub hint2 hintA]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub u w, hae] with x hx_sub hx_eq
  have hin : ⟪(u - w) x, ψ x⟫_ℝ = (u - w) x * ψ x := mul_comm _ _
  change c * ⟪(u - w) x, ψ x⟫_ℝ = m x * u x * ψ x - aLp x * ψ x
  rw [hin, hx_sub, Pi.sub_apply, ← mul_assoc, hx_eq]

private lemma inner_half_norm_sq_sub_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b : H) :
    (1 / 2 : ℝ) * ‖a‖ ^ 2 - (1 / 2 : ℝ) * ‖b‖ ^ 2 ≤ ⟪a, a - b⟫_ℝ := by
  rw [inner_sub_right, real_inner_self_eq_norm_sq]
  nlinarith [real_inner_le_norm a b, sq_nonneg (‖a‖ - ‖b‖)]

private lemma w1p0_singular_energy_le
    {mu : Measure (EuclideanSpace ℝ (Fin n))} [mu.IsAddHaarMeasure]
    {d_w : ℝ} (hd_w : 0 < d_w) (A v_star w_star : ℝ)
    (hA_val : (v_star ^ 2 + 1) * w_star = A)
    (v_c : CZeroOmega Ω) (hv_c : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), v_c x = v_star)
    (hm_top : MemLp (fun x ↦ v_c x ^ 2 + 1) ⊤ (mu.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (wLp aLp : Lp ℝ 2 (mu.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hw_ae : ∀ᵐ x ∂mu.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))), wLp x = w_star)
    (ha_ae : ∀ᵐ x ∂mu.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))), aLp x = A)
    (u φ : W1p0 mu Ω 2)
    (hu_weak : IsWeakSolutionDirichlet (fun _ ↦ d_w • (1 : Matrix (Fin n) (Fin n) ℝ)) 0
      (fun x ↦ v_c x ^ 2 + 1) aLp u) :
    ‖W1p.value (u : W1p mu Ω 2) - wLp‖ ^ 2 ≤
      ‖W1p.value (φ : W1p mu Ω 2) - wLp‖ ^ 2 +
        (d_w / (v_star ^ 2 + 1)) * ‖W1p.gradient (φ : W1p mu Ω 2)‖ ^ 2 := by
  let ψ : W1p0 mu Ω 2 := u - φ
  have hweak_ψ := hu_weak.energyFormH1_eq_dirichletForcing ψ
  have hgrad_id := l2_inner_vec_mul_eq d_w (W1p.gradient (u : W1p mu Ω 2))
    (W1p.gradient (ψ : W1p mu Ω 2))
  have hmu : MemLp (fun x ↦ (v_c x ^ 2 + 1) * W1p.value (u : W1p mu Ω 2) x) 2
      (mu.restrict (Ω : Set _)) := hm_top.fun_mul (Lp.memLp (W1p.value (u : W1p mu Ω 2)))
  have hint2 : Integrable (fun x ↦ (v_c x ^ 2 + 1) * W1p.value (u : W1p mu Ω 2) x *
      W1p.value (ψ : W1p mu Ω 2) x) (mu.restrict (Ω : Set _)) :=
    hmu.integrable_mul (Lp.memLp (W1p.value (ψ : W1p mu Ω 2)))
  have hmass_id : (v_star ^ 2 + 1) * ⟪W1p.value (u : W1p mu Ω 2) - wLp,
        W1p.value (ψ : W1p mu Ω 2)⟫_ℝ =
      (∫ x in (Ω : Set _), (v_c x ^ 2 + 1) * W1p.value (u : W1p mu Ω 2) x *
          W1p.value (ψ : W1p mu Ω 2) x ∂mu) - dirichletForcing aLp ψ := by
    rw [dirichletForcing_apply]
    refine l2_real_inner_sub_eq_inner (v_star ^ 2 + 1) (W1p.value (u : W1p mu Ω 2)) wLp
      (W1p.value (ψ : W1p mu Ω 2)) aLp (fun x ↦ v_c x ^ 2 + 1) hint2 ?_
    filter_upwards [hw_ae, ha_ae, ae_restrict_mem Ω.isOpen.measurableSet] with x hx_w hx_A hxΩ
    rw [hx_w, hx_A, hv_c x hxΩ]
    linear_combination -W1p.value (ψ : W1p mu Ω 2) x * hA_val
  have henergy_eq : d_w * ⟪W1p.gradient (u : W1p mu Ω 2),
      W1p.gradient (ψ : W1p mu Ω 2)⟫_ℝ + (v_star ^ 2 + 1) *
      ⟪W1p.value (u : W1p mu Ω 2) - wLp, W1p.value (ψ : W1p mu Ω 2)⟫_ℝ = 0 := by
    have hint1 := l2_integrable_vec_dot d_w (W1p.gradient (u : W1p mu Ω 2))
      (W1p.gradient (ψ : W1p mu Ω 2))
    have hsplit_e : energyFormH1 (fun _ ↦ d_w • (1 : Matrix (Fin n) (Fin n) ℝ)) 0
          (fun x ↦ v_c x ^ 2 + 1) (u : W1p mu Ω 2) (ψ : W1p mu Ω 2) =
        (∫ x in (Ω : Set _), d_w * (W1p.gradient (ψ : W1p mu Ω 2) x ⬝ᵥ
          W1p.gradient (u : W1p mu Ω 2) x) ∂mu) +
        ∫ x in (Ω : Set _), (v_c x ^ 2 + 1) * W1p.value (u : W1p mu Ω 2) x *
          W1p.value (ψ : W1p mu Ω 2) x ∂mu := by
      simp only [energyFormH1_def, Pi.zero_apply]; rw [← integral_add hint1 hint2]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only [energyIntegrand_apply, jetField_apply, driftForm_apply, inner_zero_left, zero_mul,
        add_zero, massForm_apply, matrixBilinearForm_apply, Matrix.smul_mulVec, dotProduct_smul,
        Matrix.one_mulVec, smul_eq_mul]
    rw [hgrad_id, hmass_id]
    have hzero := sub_eq_zero.2 (hsplit_e.symm.trans hweak_ψ)
    linarith [hzero]
  have hgrad_ineq : (1 / 2 : ℝ) * ‖W1p.gradient (u : W1p mu Ω 2)‖ ^ 2 -
        (1 / 2 : ℝ) * ‖W1p.gradient (φ : W1p mu Ω 2)‖ ^ 2 ≤
      ⟪W1p.gradient (u : W1p mu Ω 2), W1p.gradient (ψ : W1p mu Ω 2)⟫_ℝ := by
    have hψ_grad : W1p.gradient (ψ : W1p mu Ω 2) =
        W1p.gradient (u : W1p mu Ω 2) - W1p.gradient (φ : W1p mu Ω 2) := by
      dsimp only [ψ]; rw [Submodule.coe_sub]; exact W1p.gradient_sub _ _
    rw [hψ_grad]; exact inner_half_norm_sq_sub_le _ _
  have hmass_ineq : (1 / 2 : ℝ) * ‖W1p.value (u : W1p mu Ω 2) - wLp‖ ^ 2 -
        (1 / 2 : ℝ) * ‖W1p.value (φ : W1p mu Ω 2) - wLp‖ ^ 2 ≤
      ⟪W1p.value (u : W1p mu Ω 2) - wLp, W1p.value (ψ : W1p mu Ω 2)⟫_ℝ := by
    have hψ_val : W1p.value (ψ : W1p mu Ω 2) =
        (W1p.value (u : W1p mu Ω 2) - wLp) - (W1p.value (φ : W1p mu Ω 2) - wLp) := by
      rw [← W1p.valueL_apply]; dsimp only [ψ]; rw [Submodule.coe_sub, map_sub, W1p.valueL_apply,
        W1p.valueL_apply]; abel
    rw [hψ_val]; exact inner_half_norm_sq_sub_le _ _
  have hcomb : d_w * ((1 / 2 : ℝ) * ‖W1p.gradient (u : W1p mu Ω 2)‖ ^ 2 -
        (1 / 2 : ℝ) * ‖W1p.gradient (φ : W1p mu Ω 2)‖ ^ 2) +
      (v_star ^ 2 + 1) * ((1 / 2 : ℝ) * ‖W1p.value (u : W1p mu Ω 2) - wLp‖ ^ 2 -
        (1 / 2 : ℝ) * ‖W1p.value (φ : W1p mu Ω 2) - wLp‖ ^ 2) ≤ 0 :=
    by nlinarith [henergy_eq, mul_le_mul_of_nonneg_left hgrad_ineq hd_w.le,
      mul_le_mul_of_nonneg_left hmass_ineq (by positivity : (0 : ℝ) ≤ v_star ^ 2 + 1)]
  have hdrop : (v_star ^ 2 + 1) * (1 / 2 : ℝ) * ‖W1p.value (u : W1p mu Ω 2) - wLp‖ ^ 2 ≤
      (v_star ^ 2 + 1) * (1 / 2 : ℝ) * ‖W1p.value (φ : W1p mu Ω 2) - wLp‖ ^ 2 +
        d_w * (1 / 2 : ℝ) * ‖W1p.gradient (φ : W1p mu Ω 2)‖ ^ 2 := by
    have : 0 ≤ d_w * (1 / 2 : ℝ) * ‖W1p.gradient (u : W1p mu Ω 2)‖ ^ 2 := by positivity
    linarith
  rw [← le_div_iff₀' (by positivity : 0 < (v_star ^ 2 + 1) * (1 / 2 : ℝ))] at hdrop
  refine hdrop.trans_eq ?_
  field_simp [show (v_star ^ 2 + 1 : ℝ) ≠ 0 by positivity]

/-- Quantitative $L^2(\Omega)$ singular-perturbation energy estimate against any $H^1_0(\Omega)$
approximation $\varphi$ of $w_* = A / (v_*^2 + 1)$:
$$\|W_{d_w}(v_*) - w_*\|_{L^2(\Omega)}^2 \le \|\varphi - w_*\|_{L^2(\Omega)}^2 +
\frac{d_w}{v_*^2 + 1} \|\nabla\varphi\|_{L^2(\Omega)}^2.$$ -/
theorem norm_waterProfile_toLp_sub_le
    (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {d_w : ℝ} (hd_w : 0 < d_w) (A v_star : ℝ)
    (φ : W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2) :
    ‖dirichletC0ToL2 hΩ.isBounded
        (waterProfile hΩ hd_w A (CZeroOmega.constIndicator Ω v_star)) -
      CZeroOmega.toLp Ω 2 hΩ.isBounded
        (CZeroOmega.constIndicator Ω (A / (v_star ^ 2 + 1)))‖ ^ 2 ≤
      ‖W1p.value (φ : W1p volume Ω 2) -
        CZeroOmega.toLp Ω 2 hΩ.isBounded
          (CZeroOmega.constIndicator Ω (A / (v_star ^ 2 + 1)))‖ ^ 2 +
        (d_w / (v_star ^ 2 + 1)) * ‖W1p.gradient (φ : W1p volume Ω 2)‖ ^ 2 := by
  obtain ⟨u, ⟨hu_weak, hae_u⟩, -⟩ :=
    existsUnique_waterProfile_weak hΩ hd_w A (CZeroOmega.constIndicator Ω v_star)
  have hWv_lp : dirichletC0ToL2 hΩ.isBounded
      (waterProfile hΩ hd_w A (CZeroOmega.constIndicator Ω v_star)) =
      W1p.value (u : W1p volume Ω 2) :=
    Lp.ext ((coeFn_dirichletC0ToL2 hΩ.isBounded _).trans hae_u)
  rw [hWv_lp]
  refine w1p0_singular_energy_le hd_w A v_star (A / (v_star ^ 2 + 1))
    (by field_simp [show (v_star ^ 2 + 1 : ℝ) ≠ 0 by positivity])
    (CZeroOmega.constIndicator Ω v_star)
    (fun x hxΩ ↦ CZeroOmega.constIndicator_apply_mem Ω v_star hxΩ)
    (memLp_top_of_bound (waterMass_meas' _) (‖CZeroOmega.constIndicator Ω v_star‖ ^ 2 + 1)
      (ae_of_all _ (waterMass_norm_le' _)))
    _ _ ?_ ?_ u φ hu_weak
  · filter_upwards [CZeroOmega.coeFn_toLp Ω 2 hΩ.isBounded _,
      ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
    rw [hx, CZeroOmega.constIndicator_apply_mem Ω _ hxΩ]
  · filter_upwards [CZeroOmega.coeFn_toLp Ω 2 hΩ.isBounded _,
      ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
    rw [hx, CZeroOmega.constIndicator_apply_mem Ω _ hxΩ]

/-- **Repaired singular-limit convergence in $L^2(\Omega)$**: for every $\varepsilon > 0$ there
exists $d_0 > 0$ such that $\|W_{d_w}(v_*) - w_*\|_{L^2(\Omega)} < \varepsilon$ for all
$0 < d_w < d_0$. -/
theorem exists_norm_waterProfile_toLp_sub_lt
    (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (A v_star : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ d₀ > 0, ∀ {d_w : ℝ} (hd_w : 0 < d_w), d_w < d₀ →
      ‖dirichletC0ToL2 hΩ.isBounded
          (waterProfile hΩ hd_w A (CZeroOmega.constIndicator Ω v_star)) -
        CZeroOmega.toLp Ω 2 hΩ.isBounded
          (CZeroOmega.constIndicator Ω (A / (v_star ^ 2 + 1)))‖ < ε := by
  let w_star : ℝ := A / (v_star ^ 2 + 1)
  let wLp := CZeroOmega.toLp Ω 2 hΩ.isBounded (CZeroOmega.constIndicator Ω w_star)
  obtain ⟨y, hy_ball, ⟨φ, rfl⟩⟩ := (W1p0.denseRange_valueL_two (mu := volume)
    (Omega := Ω)).inter_open_nonempty (Metric.ball wLp (ε / 2)) Metric.isOpen_ball
    ⟨wLp, Metric.mem_ball_self (half_pos hε)⟩
  rw [W1p0.valueL_apply, Metric.mem_ball, dist_eq_norm] at hy_ball
  let G : ℝ := ‖W1p.gradient (φ : W1p volume Ω 2)‖ ^ 2 + 1
  have hG : 0 < G := by positivity
  refine ⟨(v_star ^ 2 + 1) * (ε ^ 2 / 2) / G, by positivity, fun {d_w} hd_w hd_lt ↦ ?_⟩
  have hest := norm_waterProfile_toLp_sub_le hΩ hd_w A v_star φ
  have h1 : ‖W1p.value (φ : W1p volume Ω 2) - wLp‖ ^ 2 < ε ^ 2 / 2 := by
    have hsq : ‖W1p.value (φ : W1p volume Ω 2) - wLp‖ ^ 2 < (ε / 2) ^ 2 := by
      nlinarith [norm_nonneg (W1p.value (φ : W1p volume Ω 2) - wLp)]
    linarith [show (ε / 2) ^ 2 < ε ^ 2 / 2 by nlinarith]
  have h2 : (d_w / (v_star ^ 2 + 1)) * ‖W1p.gradient (φ : W1p volume Ω 2)‖ ^ 2 < ε ^ 2 / 2 := by
    have hlt_frac : d_w / (v_star ^ 2 + 1) < (ε ^ 2 / 2) / G := by
      rw [div_lt_div_iff₀ (by positivity) hG]; linarith [(lt_div_iff₀ hG).1 hd_lt]
    calc (d_w / (v_star ^ 2 + 1)) * ‖W1p.gradient (φ : W1p volume Ω 2)‖ ^ 2
        ≤ (d_w / (v_star ^ 2 + 1)) * G :=
          mul_le_mul_of_nonneg_left (by dsimp only [G]; linarith) (by positivity)
      _ < ((ε ^ 2 / 2) / G) * G := mul_lt_mul_of_pos_right hlt_frac hG
      _ = ε ^ 2 / 2 := div_mul_cancel₀ _ hG.ne'
  nlinarith [norm_nonneg (dirichletC0ToL2 hΩ.isBounded
    (waterProfile hΩ hd_w A (CZeroOmega.constIndicator Ω v_star)) - wLp)]

/-- Repaired $L^2(\Omega)$ singular-limit approximation at any constant steady state
$(v_*, w_*)$ satisfying `IsConstantSteadyState A B v_* w_*`. -/
theorem exists_norm_waterProfile_toLp_sub_lt_of_isConstantSteadyState
    (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {A B v_star w_star : ℝ} (hss : IsConstantSteadyState A B v_star w_star)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d₀ > 0, ∀ {d_w : ℝ} (hd_w : 0 < d_w), d_w < d₀ →
      ‖dirichletC0ToL2 hΩ.isBounded
          (waterProfile hΩ hd_w A (CZeroOmega.constIndicator Ω v_star)) -
        CZeroOmega.toLp Ω 2 hΩ.isBounded (CZeroOmega.constIndicator Ω w_star)‖ < ε := by
  rw [wStar_eq_div hss]; exact exists_norm_waterProfile_toLp_sub_lt hΩ A v_star hε

/-- Filter-convergence form of the repaired singular limit $W_{d_w}(v_*) \to w_*$ in
$L^2(\Omega)$ as $d_w \to 0^+$. -/
theorem tendsto_waterProfile_toLp_nhdsWithin
    (hΩ : IsC11Domain hn (Ω : Set (EuclideanSpace ℝ (Fin n)))) (A v_star : ℝ) :
    Tendsto (fun d_w : ℝ ↦
        if hd_w : 0 < d_w then
          dirichletC0ToL2 hΩ.isBounded
            (waterProfile hΩ hd_w A (CZeroOmega.constIndicator Ω v_star))
        else 0)
      (𝓝[>] 0)
      (𝓝 (CZeroOmega.toLp Ω 2 hΩ.isBounded
        (CZeroOmega.constIndicator Ω (A / (v_star ^ 2 + 1))))) := by
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨d₀, hd₀, hbound⟩ := exists_norm_waterProfile_toLp_sub_lt hΩ A v_star hε
  refine ⟨d₀, hd₀, fun {d_w} hd_pos hd_dist ↦ ?_⟩
  have hpos : 0 < d_w := mem_Ioi.1 hd_pos
  have hlt : d_w < d₀ := by simpa [Real.dist_eq, abs_of_pos hpos] using hd_dist
  split_ifs; rw [dist_eq_norm]; exact hbound hpos hlt

end SingularLimit

end Papers.arxiv_2601_06681
