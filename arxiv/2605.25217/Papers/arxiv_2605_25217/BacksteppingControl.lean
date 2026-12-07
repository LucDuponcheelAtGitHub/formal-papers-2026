module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Camil Belhadjoudja, "Backstepping
   Control of First-Order Hyperbolic Equations in Arbitrary Dimensions with Non-Trapping
   Characteristics", arXiv:2605.25217 (v3), https://arxiv.org/abs/2605.25217. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_25217.Characteristics
public import Papers.arxiv_2605_25217.CharacteristicReduction
public import PaperLib.Analysis.PDE.BacksteppingKernel.WellPosedness

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Leafwise Backstepping Controller and Feedback Equivalence (Section 4)

This module formalizes the characteristic normalization, reaction absorption, leafwise Goursat
backstepping kernel, and arc-length feedback law of Section 4 of Belhadjoudja
(`arXiv:2605.25217v3`): normalization of each characteristic leaf interval $[0, T(\rho)]$ to
$[0, 1]$, exponential integrating-factor absorption of the reaction term, the leafwise Goursat
backstepping kernel $k(\cdot, \cdot; \rho)$, and the arc-length feedback control law
$U(z, t) = \int_{C(z)} \mathcal{K}(z, y) v(y, t)\,d\ell(y)$ (Theorem 2 is formalized in
`Papers.arxiv_2605_25217.MainTheorem`).

## Main declarations

* `Papers.arxiv_2605_25217.normalizedCharState`,
  `Papers.arxiv_2605_25217.rescaledLambda`,
  `Papers.arxiv_2605_25217.rescaledG`,
  `Papers.arxiv_2605_25217.rescaledF`,
  `Papers.arxiv_2605_25217.rescaledCharState_pde_and_bc`: spatial-temporal rescaling from
  $[0, T(\rho)]$ to $[0, 1]$ (Eqs. (30)–(32)).
* `Papers.arxiv_2605_25217.reactionExponent`,
  `Papers.arxiv_2605_25217.absorbedCharState`,
  `Papers.arxiv_2605_25217.unabsorbedCharState`,
  `Papers.arxiv_2605_25217.absorbedG`,
  `Papers.arxiv_2605_25217.absorbedF`,
  `Papers.arxiv_2605_25217.isNormalizedHyperbolicSol_absorbedCharState`,
  `Papers.arxiv_2605_25217.satisfiesReducedSystem_of_normalizedHyperbolicSol`: exponential
  absorption of the reaction term (Eqs. (33)–(36)) and equivalence with
  the reduced 1D continuum system Eqs. (15)–(16).
* `Papers.arxiv_2605_25217.C1CoefficientsAlongCharacteristics`,
  `Papers.arxiv_2605_25217.leafBacksteppingKernel`,
  `Papers.arxiv_2605_25217.contDiffOn_leafBacksteppingKernel`,
  `Papers.arxiv_2605_25217.leafBacksteppingKernel_goursat_pde`,
  `Papers.arxiv_2605_25217.leafBacksteppingKernel_zero_snd`,
  `Papers.arxiv_2605_25217.leafTargetState`,
  `Papers.arxiv_2605_25217.charFeedbackGain`,
  `Papers.arxiv_2605_25217.physicalFeedbackKernel`,
  `Papers.arxiv_2605_25217.backsteppingFeedbackLaw`,
  `Papers.arxiv_2605_25217.backsteppingFeedbackLaw_eq_arcLength`,
  `Papers.arxiv_2605_25217.backsteppingFeedbackLaw_congr`,
  `Papers.arxiv_2605_25217.backsteppingFeedbackLaw_iff_normalizedFeedback`: leafwise
  backstepping kernel (Eqs. (40)–(41)), feedback gain kernels
  (Eq. (47)), arc-length representation (Eqs. (44)–(46)),
  and boundary feedback equivalence (Eqs. (42)–(43)).

## Source correspondence

* `Paper_1.tex` (`arXiv:2605.25217v3`):
  - Section 4, Equations Eqs. (30)–(32) (lines 635–685):
    `normalizedCharState`, `rescaledLambda`, `rescaledG`, `rescaledF`,
    `rescaledCharState_pde_and_bc`.
  - Section 4, Equations Eqs. (33)–(36) (lines 686–749):
    `reactionExponent`, `absorbedCharState`, `unabsorbedCharState`, `absorbedG`, `absorbedF`,
    `isNormalizedHyperbolicSol_absorbedCharState`,
    `satisfiesReducedSystem_of_normalizedHyperbolicSol`.
  - Section 4, Equations Eqs. (37)–(47) (lines 750–844):
    `leafBacksteppingKernel`, `contDiffOn_leafBacksteppingKernel`,
    `leafBacksteppingKernel_goursat_pde`, `leafBacksteppingKernel_zero_snd`, `leafTargetState`,
    `charFeedbackGain`, `physicalFeedbackKernel`, `backsteppingFeedbackLaw`,
    `backsteppingFeedbackLaw_eq_arcLength`, `backsteppingFeedbackLaw_congr`,
    `backsteppingFeedbackLaw_iff_normalizedFeedback`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace NNReal Real

namespace Papers.arxiv_2605_25217

/-! ### Calculus, Exponential, and Scaling Helpers -/

section Helpers

private lemma outflowBoundary_mem_closure_sub_tangential {n : ℕ} (D : NonTrappingDomain n)
    {ρ : EuclideanSpace ℝ (Fin n)} (hρ : ρ ∈ outflowBoundary D.Ω D.a) :
    ρ ∈ closure D.Ω \ tangentialBoundary D.Ω D.a :=
  ⟨frontier_subset_closure (mem_outflowBoundary_iff.mp hρ).1,
    Set.disjoint_left.mp (outflowBoundary_disjoint_tangentialBoundary D.Ω D.a) hρ⟩

private lemma inflowBoundary_mem_closure_sub_tangential {n : ℕ} (D : NonTrappingDomain n)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ inflowBoundary D.Ω D.a) :
    z ∈ closure D.Ω \ tangentialBoundary D.Ω D.a :=
  ⟨frontier_subset_closure (mem_inflowBoundary_iff.mp hz).1,
    Set.disjoint_left.mp (inflowBoundary_disjoint_tangentialBoundary D.Ω D.a) hz⟩

private lemma transitTime_pos_of_outflow {n : ℕ} (D : NonTrappingDomain n)
    {ρ : EuclideanSpace ℝ (Fin n)} (hρ : ρ ∈ outflowBoundary D.Ω D.a) :
    0 < transitTime D.Ω D.a ρ :=
  transitTime_pos D (outflowBoundary_mem_closure_sub_tangential D hρ)

private lemma exp_neg_mul_exp (x : ℝ) : Real.exp (-x) * Real.exp x = 1 := by
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

private lemma exp_mul_exp_neg (x : ℝ) : Real.exp x * Real.exp (-x) = 1 := by
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

private lemma exp_neg_mul_exp_sub (x y : ℝ) :
    Real.exp (-x) * Real.exp (x - y) = Real.exp (-y) := by
  rw [← Real.exp_add]; congr 1; ring

private lemma exp_sub_mul_exp (x y : ℝ) :
    Real.exp (x - y) * Real.exp y = Real.exp x := by
  rw [← Real.exp_add, sub_add_cancel]

private lemma mapsTo_mul_Icc {T : ℝ} (hT : 0 < T) :
    Set.MapsTo (fun s : ℝ ↦ T * s) (Set.Icc 0 1) (Set.Icc 0 T) := fun _ hs ↦
  ⟨mul_nonneg hT.le hs.1, by simpa using mul_le_mul_of_nonneg_left hs.2 hT.le⟩

private lemma mapsTo_div_Icc {T : ℝ} (hT : 0 < T) :
    Set.MapsTo (fun σ : ℝ ↦ σ / T) (Set.Icc 0 T) (Set.Icc 0 1) := fun _ hσ ↦
  ⟨div_nonneg hσ.1 hT.le, (div_le_one hT).mpr hσ.2⟩

private lemma mapsTo_mul_Ioo {T : ℝ} (hT : 0 < T) :
    Set.MapsTo (fun s : ℝ ↦ T * s) (Set.Ioo 0 1) (Set.Ioo 0 T) := fun _ hs ↦
  ⟨mul_pos hT hs.1, by simpa using mul_lt_mul_of_pos_left hs.2 hT⟩

private lemma mapsTo_div_Ioo {T : ℝ} (hT : 0 < T) :
    Set.MapsTo (fun σ : ℝ ↦ σ / T) (Set.Ioo 0 T) (Set.Ioo 0 1) := fun _ hσ ↦
  ⟨div_pos hσ.1 hT, (div_lt_one hT).mpr hσ.2⟩

private lemma differentiableAt_fst_of_contDiffOn {U V : Set ℝ} (hU : IsOpen U) (hV : IsOpen V)
    {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 1 F (U ×ˢ V)) {x y : ℝ} (hx : x ∈ U) (hy : y ∈ V) :
    DifferentiableAt ℝ (fun s ↦ F (s, y)) x :=
  ((hF.contDiffAt ((hU.prod hV).mem_nhds ⟨hx, hy⟩)).differentiableAt one_ne_zero).comp x
    ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y)).differentiableAt

private lemma differentiableAt_snd_of_contDiffOn {U V : Set ℝ} (hU : IsOpen U) (hV : IsOpen V)
    {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 1 F (U ×ˢ V)) {x y : ℝ} (hx : x ∈ U) (hy : y ∈ V) :
    DifferentiableAt ℝ (fun t ↦ F (x, t)) y :=
  ((hF.contDiffAt ((hU.prod hV).mem_nhds ⟨hx, hy⟩)).differentiableAt one_ne_zero).comp y
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y)).differentiableAt

private lemma hasDerivWithinAt_integral_Icc {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc 0 1)) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun x ↦ ∫ ξ in (0 : ℝ)..x, h ξ) (h s) (Set.Icc 0 1) s := by
  let he : ℝ → ℝ := fun x ↦ h (projIcc 0 1 zero_le_one x)
  have hhe : Continuous he :=
    hh.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := zero_le_one)))
      fun x ↦ (projIcc 0 1 zero_le_one x).2
  have hd : HasDerivAt (fun x ↦ ∫ ξ in (0 : ℝ)..x, he ξ) (he s) s :=
    intervalIntegral.integral_hasDerivAt_right (hhe.intervalIntegrable 0 s)
      hhe.aestronglyMeasurable.stronglyMeasurableAtFilter hhe.continuousAt
  refine ((by simpa [he, projIcc_of_mem zero_le_one hs] using hd.hasDerivWithinAt :
    HasDerivWithinAt (fun x ↦ ∫ ξ in (0 : ℝ)..x, he ξ) (h s) (Set.Icc 0 1) s)).congr
    (fun x hx ↦ intervalIntegral.integral_congr fun ξ hξ ↦ by
      rw [Set.uIcc_of_le hx.1] at hξ
      simp [he, projIcc_of_mem zero_le_one ⟨hξ.1, hξ.2.trans hx.2⟩])
    (intervalIntegral.integral_congr fun ξ hξ ↦ by
      rw [Set.uIcc_of_le hs.1] at hξ
      simp [he, projIcc_of_mem zero_le_one ⟨hξ.1, hξ.2.trans hs.2⟩])

private lemma continuousOn_integral_Icc {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 1)) :
    ContinuousOn (fun s ↦ ∫ ξ in (0 : ℝ)..s, h ξ) (Set.Icc 0 1) :=
  fun _ hs ↦ (hasDerivWithinAt_integral_Icc hh hs).continuousWithinAt

private lemma contDiffOn_integral_Icc {h : ℝ → ℝ} (hh : ContDiffOn ℝ 1 h (Set.Icc 0 1)) :
    ContDiffOn ℝ 1 (fun s ↦ ∫ ξ in (0 : ℝ)..s, h ξ) (Set.Icc 0 1) := by
  refine contDiffOn_succ_of_fderivWithin (n := 0)
    (fun s hs ↦ (hasDerivWithinAt_integral_Icc hh.continuousOn hs).differentiableWithinAt)
    (by simp) ?_
  rw [contDiffOn_zero]
  have heq : Set.EqOn (fderivWithin ℝ (fun s ↦ ∫ ξ in (0 : ℝ)..s, h ξ) (Set.Icc 0 1))
      (fun s ↦ h s • ContinuousLinearMap.id ℝ ℝ) (Set.Icc 0 1) := fun s hs ↦ by
    rw [(hasDerivWithinAt_integral_Icc hh.continuousOn hs).hasFDerivWithinAt.fderivWithin
      (uniqueDiffOn_Icc zero_lt_one s hs)]
    ext; simp
  exact (hh.continuousOn.smul continuousOn_const).congr fun s hs ↦ heq hs

private lemma hasDerivAt_integral_Ioo {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc 0 1)) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x ↦ ∫ ξ in (0 : ℝ)..x, h ξ) (h s) s :=
  (hasDerivWithinAt_integral_Icc hh ⟨hs.1.le, hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2)

private lemma contDiffOn_integral_Ioo {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 1)) :
    ContDiffOn ℝ 1 (fun s ↦ ∫ ξ in (0 : ℝ)..s, h ξ) (Set.Ioo 0 1) := by
  refine contDiffOn_succ_of_fderivWithin (n := 0)
    (fun s hs ↦ (hasDerivAt_integral_Ioo hh hs).differentiableAt.differentiableWithinAt)
    (by simp) ?_
  rw [contDiffOn_zero]
  have heq : Set.EqOn (fderivWithin ℝ (fun s ↦ ∫ ξ in (0 : ℝ)..s, h ξ) (Set.Ioo 0 1))
      (fun s ↦ h s • ContinuousLinearMap.id ℝ ℝ) (Set.Ioo 0 1) := fun s hs ↦ by
    rw [(hasDerivAt_integral_Ioo hh hs).hasDerivWithinAt.hasFDerivWithinAt.fderivWithin
      (isOpen_Ioo.uniqueDiffOn s hs)]
    ext; simp
  exact ((hh.mono Set.Ioo_subset_Icc_self).smul continuousOn_const).congr fun s hs ↦ heq hs

private lemma contDiffOn_norm_of_ne_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set ℝ} {f : ℝ → E} (hf : ContDiffOn ℝ 1 f S) (hne : ∀ s ∈ S, f s ≠ 0) :
    ContDiffOn ℝ 1 (fun s ↦ ‖f s‖) S := by
  have hinner : ContDiffOn ℝ 1 (fun s ↦ inner ℝ (f s) (f s)) S :=
    (isBoundedBilinearMap_inner (𝕜 := ℝ)).contDiff.comp_contDiffOn (hf.prodMk hf)
  have hsqrt : ContDiffOn ℝ 1 (fun s ↦ Real.sqrt (inner ℝ (f s) (f s))) S :=
    hinner.sqrt fun s hs ↦ by
      rw [real_inner_self_eq_norm_sq]
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (hne s hs))
  exact hsqrt.congr fun s _ ↦ by rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

end Helpers

/-! ### 1. Interval Normalization `[0, T(ρ)] → [0, 1]` (Eqs. (30)–(32)) -/

section IntervalNormalization

variable {n : ℕ}

/-- The **normalized characteristic state** $\bar{v}(\bar{\sigma}, \rho, \bar{t}) =
u(T(\rho)\bar{\sigma}, \rho, T(\rho)\bar{t})$ on $[0, 1] \times [0, +\infty)$
(Eq. (30)). -/
@[nolint defsWithUnderscore]
def normalizedCharState (D : NonTrappingDomain n)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (σbar : ℝ) (ρ : EuclideanSpace ℝ (Fin n)) (tbar : ℝ) : ℝ :=
  u (transitTime D.Ω D.a ρ * σbar) ρ (transitTime D.Ω D.a ρ * tbar)

/-- Definitional unfolding of `normalizedCharState`. -/
theorem normalizedCharState_def (D : NonTrappingDomain n)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (σbar : ℝ) (ρ : EuclideanSpace ℝ (Fin n)) (tbar : ℝ) :
    normalizedCharState D u σbar ρ tbar =
      u (transitTime D.Ω D.a ρ * σbar) ρ (transitTime D.Ω D.a ρ * tbar) := by
  rw [normalizedCharState]

/-- Rescaled reaction coefficient $\bar{\lambda}(\bar{\sigma}, \rho) =
T(\rho)\,\hat{\lambda}(T(\rho)\bar{\sigma}, \rho)$. -/
@[nolint defsWithUnderscore]
def rescaledLambda (D : NonTrappingDomain n) (lam : EuclideanSpace ℝ (Fin n) → ℝ)
    (σbar : ℝ) (ρ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  transitTime D.Ω D.a ρ * transformedLambda D lam (transitTime D.Ω D.a ρ * σbar) ρ

/-- Definitional unfolding of `rescaledLambda`. -/
theorem rescaledLambda_def (D : NonTrappingDomain n) (lam : EuclideanSpace ℝ (Fin n) → ℝ)
    (σbar : ℝ) (ρ : EuclideanSpace ℝ (Fin n)) :
    rescaledLambda D lam σbar ρ =
      transitTime D.Ω D.a ρ * transformedLambda D lam (transitTime D.Ω D.a ρ * σbar) ρ := by
  rw [rescaledLambda]

/-- Rescaled recirculation coefficient $\bar{g}(\bar{\sigma}, \rho) =
T(\rho)\,\hat{g}(T(\rho)\bar{\sigma}, \rho)$. -/
@[nolint defsWithUnderscore]
def rescaledG (D : NonTrappingDomain n) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (σbar : ℝ) (ρ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  transitTime D.Ω D.a ρ * transformedG D g (transitTime D.Ω D.a ρ * σbar) ρ

/-- Definitional unfolding of `rescaledG`. -/
theorem rescaledG_def (D : NonTrappingDomain n) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (σbar : ℝ) (ρ : EuclideanSpace ℝ (Fin n)) :
    rescaledG D g σbar ρ =
      transitTime D.Ω D.a ρ * transformedG D g (transitTime D.Ω D.a ρ * σbar) ρ := by
  rw [rescaledG]

/-- Rescaled nonlocal kernel $\bar{f}(\bar{\sigma}, \rho, \bar{y}) =
T(\rho)^2\,\hat{f}(T(\rho)\bar{\sigma}, \rho, T(\rho)\bar{y})$. -/
@[nolint defsWithUnderscore]
def rescaledF (D : NonTrappingDomain n)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (σbar : ℝ) (ρ : EuclideanSpace ℝ (Fin n)) (ybar : ℝ) : ℝ :=
  transitTime D.Ω D.a ρ ^ 2 *
    transformedF D f (transitTime D.Ω D.a ρ * σbar) ρ (transitTime D.Ω D.a ρ * ybar)

/-- Definitional unfolding of `rescaledF`. -/
theorem rescaledF_def (D : NonTrappingDomain n)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (σbar : ℝ) (ρ : EuclideanSpace ℝ (Fin n)) (ybar : ℝ) :
    rescaledF D f σbar ρ ybar =
      transitTime D.Ω D.a ρ ^ 2 *
        transformedF D f (transitTime D.Ω D.a ρ * σbar) ρ (transitTime D.Ω D.a ρ * ybar) := by
  rw [rescaledF]

/-- Under Assumption 4, the rescaled coefficients $\bar{\lambda}(\cdot, \rho)$,
$\bar{g}(\cdot, \rho)$, and $\bar{f}(\cdot, \rho, \cdot)$ are continuous on $[0, 1]$ and
$[0, 1]^2$, respectively, for every $\rho \in \Gamma^-$. -/
theorem continuousOn_rescaledCoeffs {D : NonTrappingDomain n}
    {lam g : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hcoeff : ContinuityAlongCharacteristics D lam g f)
    {ρ : EuclideanSpace ℝ (Fin n)} (hρ : ρ ∈ outflowBoundary D.Ω D.a) :
    ContinuousOn (fun σbar ↦ rescaledLambda D lam σbar ρ) (Set.Icc 0 1) ∧
    ContinuousOn (fun σbar ↦ rescaledG D g σbar ρ) (Set.Icc 0 1) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ rescaledF D f p.1 ρ p.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
  set T : ℝ := transitTime D.Ω D.a ρ
  have hT : 0 < T := transitTime_pos_of_outflow D hρ
  obtain ⟨hlam, hg, hf⟩ := continuousOn_transformedCoeffs hcoeff hρ
  have hscale := mapsTo_mul_Icc hT
  have hpair : Set.MapsTo (fun p : ℝ × ℝ ↦ (T * p.1, T * p.2))
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1) (Set.Icc 0 T ×ˢ Set.Icc 0 T) :=
    fun _ hp ↦ ⟨hscale hp.1, hscale hp.2⟩
  have hcont_pair : Continuous (fun p : ℝ × ℝ ↦ (T * p.1, T * p.2)) :=
    (continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd)
  exact ⟨(continuousOn_const.mul
      (hlam.comp (continuous_const.mul continuous_id).continuousOn hscale)).congr fun _ _ ↦ rfl,
    (continuousOn_const.mul
      (hg.comp (continuous_const.mul continuous_id).continuousOn hscale)).congr fun _ _ ↦ rfl,
    (continuousOn_const.mul (hf.comp hcont_pair.continuousOn hpair)).congr fun _ _ ↦ rfl⟩

/-- **Interval normalization (Eqs. (31)–(32))**: if $u$ solves the reduced
1D system Eqs. (15)–(16), then on every leaf $\rho \in \Gamma^-$ the normalized
state $\bar{v}(\bar{\sigma}, \rho, \bar{t}) = u(T(\rho)\bar{\sigma}, \rho, T(\rho)\bar{t})$
belongs to $C([0, 1] \times [0, +\infty)) \cap C^1((0, 1) \times (0, +\infty))$ and solves the
rescaled PDE Eq. (31) on $(0, 1) \times (0, +\infty)$ with boundary condition
Eq. (32) at $\bar{\sigma} = 1$. -/
theorem rescaledCharState_pde_and_bc {D : NonTrappingDomain n}
    {lam g : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ}
    {v₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu : SatisfiesReducedSystem D lam g f U v₀ u)
    {ρ : EuclideanSpace ℝ (Fin n)} (hρ : ρ ∈ outflowBoundary D.Ω D.a) :
    ContinuousOn (Function.uncurry fun σbar tbar ↦ normalizedCharState D u σbar ρ tbar)
      (Set.Icc 0 1 ×ˢ Set.Ici 0) ∧
    ContDiffOn ℝ 1 (Function.uncurry fun σbar tbar ↦ normalizedCharState D u σbar ρ tbar)
      (Set.Ioo 0 1 ×ˢ Set.Ioi 0) ∧
    (∀ σbar ∈ Set.Ioo (0 : ℝ) 1, ∀ tbar ∈ Set.Ioi (0 : ℝ),
      deriv (fun τbar ↦ normalizedCharState D u σbar ρ τbar) tbar =
        deriv (fun ybar ↦ normalizedCharState D u ybar ρ tbar) σbar +
          rescaledLambda D lam σbar ρ * normalizedCharState D u σbar ρ tbar +
          rescaledG D g σbar ρ * normalizedCharState D u 0 ρ tbar +
          ∫ ybar in (0 : ℝ)..σbar,
            rescaledF D f σbar ρ ybar * normalizedCharState D u ybar ρ tbar) ∧
    (∀ tbar ∈ Set.Ici (0 : ℝ),
      normalizedCharState D u 1 ρ tbar =
        U (fun y ↦ charRecoveredState D u y (transitTime D.Ω D.a ρ * tbar))
          (charFlow D.a (transitTime D.Ω D.a ρ) ρ)) := by
  set T : ℝ := transitTime D.Ω D.a ρ
  have hT : 0 < T := transitTime_pos_of_outflow D hρ
  have hmap_cont : Continuous (fun p : ℝ × ℝ ↦ (T * p.1, T * p.2)) :=
    (continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd)
  have hmap_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (T * p.1, T * p.2)) :=
    (contDiff_const.mul contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hmaps : Set.MapsTo (fun p : ℝ × ℝ ↦ (T * p.1, T * p.2))
        (Set.Icc 0 1 ×ˢ Set.Ici 0) (Set.Icc 0 T ×ˢ Set.Ici 0) := fun p hp ↦
      ⟨mapsTo_mul_Icc hT hp.1, mul_nonneg hT.le (Set.mem_Ici.mp hp.2)⟩
    exact ((hu.continuousOn_leaf ρ hρ).comp hmap_cont.continuousOn hmaps).congr fun _ _ ↦ rfl
  · have hmaps : Set.MapsTo (fun p : ℝ × ℝ ↦ (T * p.1, T * p.2))
        (Set.Ioo 0 1 ×ˢ Set.Ioi 0) (Set.Ioo 0 T ×ˢ Set.Ioi 0) := fun p hp ↦
      ⟨mapsTo_mul_Ioo hT hp.1, mul_pos hT (Set.mem_Ioi.mp hp.2)⟩
    exact ((hu.contDiffOn_leaf ρ hρ).comp hmap_cd.contDiffOn hmaps).congr fun _ _ ↦ rfl
  · intro σbar hσbar tbar htbar
    have hσ : T * σbar ∈ Set.Ioo 0 T := mapsTo_mul_Ioo hT hσbar
    have ht : T * tbar ∈ Set.Ioi 0 := Set.mem_Ioi.mpr (mul_pos hT (Set.mem_Ioi.mp htbar))
    have hdt_u : DifferentiableAt ℝ (fun τ ↦ u (T * σbar) ρ τ) (T * tbar) :=
      differentiableAt_snd_of_contDiffOn isOpen_Ioo isOpen_Ioi (hu.contDiffOn_leaf ρ hρ) hσ ht
    have hds_u : DifferentiableAt ℝ (fun s ↦ u s ρ (T * tbar)) (T * σbar) :=
      differentiableAt_fst_of_contDiffOn isOpen_Ioo isOpen_Ioi (hu.contDiffOn_leaf ρ hρ) hσ ht
    have hdt_bar : deriv (fun τbar ↦ normalizedCharState D u σbar ρ τbar) tbar =
        T * deriv (fun τ ↦ u (T * σbar) ρ τ) (T * tbar) := by
      have hlin : HasDerivAt (fun τbar : ℝ ↦ T * τbar) T tbar := by
        simpa using (hasDerivAt_id' tbar).const_mul T
      exact (hdt_u.hasDerivAt.comp tbar hlin).deriv.trans (mul_comm _ _)
    have hds_bar : deriv (fun ybar ↦ normalizedCharState D u ybar ρ tbar) σbar =
        T * deriv (fun s ↦ u s ρ (T * tbar)) (T * σbar) := by
      have hlin : HasDerivAt (fun ybar : ℝ ↦ T * ybar) T σbar := by
        simpa using (hasDerivAt_id' σbar).const_mul T
      exact (hds_u.hasDerivAt.comp σbar hlin).deriv.trans (mul_comm _ _)
    have hint_bar :
        (∫ ybar in (0 : ℝ)..σbar,
          rescaledF D f σbar ρ ybar * normalizedCharState D u ybar ρ tbar) =
        T * ∫ σ' in (0 : ℝ)..(T * σbar),
          transformedF D f (T * σbar) ρ σ' * u σ' ρ (T * tbar) := by
      have hrew :
          (∫ ybar in (0 : ℝ)..σbar,
            rescaledF D f σbar ρ ybar * normalizedCharState D u ybar ρ tbar) =
          T ^ 2 * ∫ ybar in (0 : ℝ)..σbar,
            transformedF D f (T * σbar) ρ (T * ybar) * u (T * ybar) ρ (T * tbar) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun ybar _ ↦ ?_
        simp only [rescaledF_def, normalizedCharState_def]; ring
      rw [hrew, intervalIntegral.integral_comp_mul_left
        (fun σ' ↦ transformedF D f (T * σbar) ρ σ' * u σ' ρ (T * tbar)) hT.ne']
      simp only [mul_zero, smul_eq_mul]; field_simp [hT.ne']
    rw [hdt_bar, hu.pde ρ hρ (T * σbar) hσ (T * tbar) ht, reducedPdeRhs_def, hds_bar,
      rescaledLambda_def, rescaledG_def, normalizedCharState_def, normalizedCharState_def,
      hint_bar, mul_zero]
    ring
  · intro tbar htbar
    simpa [normalizedCharState_def] using
      hu.bc ρ hρ (T * tbar) (mul_nonneg hT.le (Set.mem_Ici.mp htbar))

end IntervalNormalization

/-! ### 2. Reaction Absorption (Eqs. (33)–(36)) -/

section ReactionAbsorption

variable {n : ℕ}

/-- The exponential integrating-factor exponent
$\Lambda(\bar{\sigma}, \rho) = \int_0^{\bar{\sigma}} \bar{\lambda}(\xi, \rho)\,d\xi$
(Eq. (33)). -/
@[nolint defsWithUnderscore]
def reactionExponent (D : NonTrappingDomain n) (lam : EuclideanSpace ℝ (Fin n) → ℝ)
    (σbar : ℝ) (ρ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ ξ in (0 : ℝ)..σbar, rescaledLambda D lam ξ ρ

/-- Definitional unfolding of `reactionExponent`. -/
theorem reactionExponent_def (D : NonTrappingDomain n) (lam : EuclideanSpace ℝ (Fin n) → ℝ)
    (σbar : ℝ) (ρ : EuclideanSpace ℝ (Fin n)) :
    reactionExponent D lam σbar ρ = ∫ ξ in (0 : ℝ)..σbar, rescaledLambda D lam ξ ρ := by
  rw [reactionExponent]

/-- At $\bar{\sigma} = 0$, $\Lambda(0, \rho) = 0$. -/
@[simp]
theorem reactionExponent_zero (D : NonTrappingDomain n)
    (lam : EuclideanSpace ℝ (Fin n) → ℝ) (ρ : EuclideanSpace ℝ (Fin n)) :
    reactionExponent D lam 0 ρ = 0 := by
  rw [reactionExponent_def, intervalIntegral.integral_same]

/-- The reaction-absorbed normalized state
$w(\bar{\sigma}, \rho, \bar{t}) = e^{\Lambda(\bar{\sigma}, \rho)}\,
\bar{v}(\bar{\sigma}, \rho, \bar{t})$ (Eq. (34)). -/
@[nolint defsWithUnderscore]
def absorbedCharState (D : NonTrappingDomain n) (lam : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (σbar : ℝ) (ρ : EuclideanSpace ℝ (Fin n)) (tbar : ℝ) : ℝ :=
  Real.exp (reactionExponent D lam σbar ρ) * normalizedCharState D u σbar ρ tbar

/-- Definitional unfolding of `absorbedCharState`. -/
theorem absorbedCharState_def (D : NonTrappingDomain n) (lam : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (σbar : ℝ) (ρ : EuclideanSpace ℝ (Fin n)) (tbar : ℝ) :
    absorbedCharState D lam u σbar ρ tbar =
      Real.exp (reactionExponent D lam σbar ρ) * normalizedCharState D u σbar ρ tbar := by
  rw [absorbedCharState]

/-- Un-rescaling and un-absorbing a normalized reaction-free state $w(\bar{\sigma}, \rho, \bar{t})$
back to physical characteristic coordinates
$u(\sigma, \rho, t) = e^{-\Lambda(\sigma / T(\rho), \rho)}\,
w(\sigma / T(\rho), \rho, t / T(\rho))$. -/
@[nolint defsWithUnderscore]
def unabsorbedCharState (D : NonTrappingDomain n) (lam : EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → ℝ)
    (σ : ℝ) (ρ : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  Real.exp (-reactionExponent D lam (σ / transitTime D.Ω D.a ρ) ρ) *
    w ρ (σ / transitTime D.Ω D.a ρ) (t / transitTime D.Ω D.a ρ)

/-- Definitional unfolding of `unabsorbedCharState`. -/
theorem unabsorbedCharState_def (D : NonTrappingDomain n) (lam : EuclideanSpace ℝ (Fin n) → ℝ)
    (w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → ℝ)
    (σ : ℝ) (ρ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    unabsorbedCharState D lam w σ ρ t =
      Real.exp (-reactionExponent D lam (σ / transitTime D.Ω D.a ρ) ρ) *
        w ρ (σ / transitTime D.Ω D.a ρ) (t / transitTime D.Ω D.a ρ) := by
  rw [unabsorbedCharState]

/-- Absorbed recirculation coefficient
$G(\bar{\sigma}, \rho) = \bar{g}(\bar{\sigma}, \rho)\,e^{\Lambda(\bar{\sigma}, \rho)}$. -/
@[nolint defsWithUnderscore]
def absorbedG (D : NonTrappingDomain n) (lam g : EuclideanSpace ℝ (Fin n) → ℝ)
    (σbar : ℝ) (ρ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  rescaledG D g σbar ρ * Real.exp (reactionExponent D lam σbar ρ)

/-- Definitional unfolding of `absorbedG`. -/
theorem absorbedG_def (D : NonTrappingDomain n) (lam g : EuclideanSpace ℝ (Fin n) → ℝ)
    (σbar : ℝ) (ρ : EuclideanSpace ℝ (Fin n)) :
    absorbedG D lam g σbar ρ =
      rescaledG D g σbar ρ * Real.exp (reactionExponent D lam σbar ρ) := by
  rw [absorbedG]

/-- Absorbed nonlocal kernel
$F(\bar{\sigma}, \rho, \bar{y}) = \bar{f}(\bar{\sigma}, \rho, \bar{y})\,
e^{\Lambda(\bar{\sigma}, \rho) - \Lambda(\bar{y}, \rho)}$. -/
@[nolint defsWithUnderscore]
def absorbedF (D : NonTrappingDomain n) (lam : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (σbar : ℝ) (ρ : EuclideanSpace ℝ (Fin n)) (ybar : ℝ) : ℝ :=
  rescaledF D f σbar ρ ybar *
    Real.exp (reactionExponent D lam σbar ρ - reactionExponent D lam ybar ρ)

/-- Definitional unfolding of `absorbedF`. -/
theorem absorbedF_def (D : NonTrappingDomain n) (lam : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (σbar : ℝ) (ρ : EuclideanSpace ℝ (Fin n)) (ybar : ℝ) :
    absorbedF D lam f σbar ρ ybar =
      rescaledF D f σbar ρ ybar *
        Real.exp (reactionExponent D lam σbar ρ - reactionExponent D lam ybar ρ) := by
  rw [absorbedF]

/-- Under Assumption 4, the absorbed coefficients $G(\cdot, \rho)$ and
$F(\cdot, \rho, \cdot)$ are continuous on $[0, 1]$ and $\mathcal{T}$, respectively, for every
$\rho \in \Gamma^-$. -/
theorem continuousOn_absorbedCoeffs {D : NonTrappingDomain n}
    {lam g : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hcoeff : ContinuityAlongCharacteristics D lam g f)
    {ρ : EuclideanSpace ℝ (Fin n)} (hρ : ρ ∈ outflowBoundary D.Ω D.a) :
    ContinuousOn (fun s ↦ absorbedG D lam g s ρ) (Set.Icc 0 1) ∧
    ContinuousOn (Function.uncurry fun s y ↦ absorbedF D lam f s ρ y)
      BacksteppingKernel.backsteppingTriangle := by
  obtain ⟨hlam, hg, hf⟩ := continuousOn_rescaledCoeffs hcoeff hρ
  have hΛ : ContinuousOn (fun s ↦ reactionExponent D lam s ρ) (Set.Icc 0 1) :=
    continuousOn_integral_Icc hlam
  refine ⟨(hg.mul (Real.continuous_exp.comp_continuousOn hΛ)).congr fun _ _ ↦ rfl, ?_⟩
  have hΛ1 : ContinuousOn (fun p : ℝ × ℝ ↦ reactionExponent D lam p.1 ρ)
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := hΛ.comp continuousOn_fst fun _ hp ↦ hp.1
  have hΛ2 : ContinuousOn (fun p : ℝ × ℝ ↦ reactionExponent D lam p.2 ρ)
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := hΛ.comp continuousOn_snd fun _ hp ↦ hp.2
  exact ((hf.mul (Real.continuous_exp.comp_continuousOn (hΛ1.sub hΛ2))).congr
    fun _ _ ↦ rfl).mono BacksteppingKernel.backsteppingTriangle_subset_unitSquare

/-- **Reaction absorption (Eqs. (35)–(36))**: under Assumption 4, if $u$
solves Eqs. (15)–(16), then on every leaf $\rho \in \Gamma^-$ the absorbed state
$w(\bar{\sigma}, \rho, \bar{t}) = e^{\Lambda(\bar{\sigma}, \rho)}\bar{v}(\bar{\sigma}, \rho,
\bar{t})$ satisfies `BacksteppingKernel.IsNormalizedHyperbolicSol` for the reaction-free
normalized PDE Eqs. (35)–(36). -/
theorem isNormalizedHyperbolicSol_absorbedCharState {D : NonTrappingDomain n}
    {lam g : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ}
    {v₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hcoeff : ContinuityAlongCharacteristics D lam g f)
    (hu : SatisfiesReducedSystem D lam g f U v₀ u)
    {ρ : EuclideanSpace ℝ (Fin n)} (hρ : ρ ∈ outflowBoundary D.Ω D.a) :
    BacksteppingKernel.IsNormalizedHyperbolicSol
      (fun s ↦ absorbedG D lam g s ρ)
      (fun s y ↦ absorbedF D lam f s ρ y)
      (fun s ↦ Real.exp (reactionExponent D lam s ρ) *
        v₀ (charFlow D.a (transitTime D.Ω D.a ρ * s) ρ))
      (fun tbar ↦ Real.exp (reactionExponent D lam 1 ρ) *
        U (fun y ↦ charRecoveredState D u y (transitTime D.Ω D.a ρ * tbar))
          (charFlow D.a (transitTime D.Ω D.a ρ) ρ))
      (fun σbar tbar ↦ absorbedCharState D lam u σbar ρ tbar) := by
  set T : ℝ := transitTime D.Ω D.a ρ
  have hT : 0 < T := transitTime_pos_of_outflow D hρ
  obtain ⟨hlam, _, _⟩ := continuousOn_rescaledCoeffs hcoeff hρ
  obtain ⟨hv_cont, hv_c1, hv_pde, hv_bc⟩ := rescaledCharState_pde_and_bc hu hρ
  have hΛ_cont : ContinuousOn (fun s ↦ reactionExponent D lam s ρ) (Set.Icc 0 1) :=
    continuousOn_integral_Icc hlam
  have hexp_cd : ContDiffOn ℝ 1
      (fun p : ℝ × ℝ ↦ Real.exp (reactionExponent D lam p.1 ρ))
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ)) :=
    ((contDiffOn_integral_Ioo hlam).comp contDiff_fst.contDiffOn
      fun (p : ℝ × ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ)) ↦ hp.1).exp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hexp_cont : ContinuousOn
        (fun p : ℝ × ℝ ↦ Real.exp (reactionExponent D lam p.1 ρ)) (Set.Icc 0 1 ×ˢ Set.Ici 0) :=
      Real.continuous_exp.comp_continuousOn (hΛ_cont.comp continuousOn_fst fun _ hp ↦ hp.1)
    exact (hexp_cont.mul hv_cont).congr fun _ _ ↦ rfl
  · exact (hexp_cd.mul hv_c1).congr fun _ _ ↦ rfl
  · intro σbar (hσbar : σbar ∈ Set.Ioo (0 : ℝ) 1) tbar (htbar : tbar ∈ Set.Ioi (0 : ℝ))
    have hdt_v : DifferentiableAt ℝ (fun τ ↦ normalizedCharState D u σbar ρ τ) tbar :=
      differentiableAt_snd_of_contDiffOn isOpen_Ioo isOpen_Ioi hv_c1 hσbar htbar
    have hds_v : DifferentiableAt ℝ (fun s ↦ normalizedCharState D u s ρ tbar) σbar :=
      differentiableAt_fst_of_contDiffOn isOpen_Ioo isOpen_Ioi hv_c1 hσbar htbar
    have hdt_w : deriv (fun τ ↦ absorbedCharState D lam u σbar ρ τ) tbar =
        Real.exp (reactionExponent D lam σbar ρ) *
          deriv (fun τ ↦ normalizedCharState D u σbar ρ τ) tbar := by
      simp only [absorbedCharState_def, deriv_const_mul _ hdt_v]
    have hds_w : deriv (fun s ↦ absorbedCharState D lam u s ρ tbar) σbar =
        (rescaledLambda D lam σbar ρ * Real.exp (reactionExponent D lam σbar ρ)) *
          normalizedCharState D u σbar ρ tbar +
        Real.exp (reactionExponent D lam σbar ρ) *
          deriv (fun s ↦ normalizedCharState D u s ρ tbar) σbar := by
      have hexp_d : HasDerivAt (fun s ↦ Real.exp (reactionExponent D lam s ρ))
          (Real.exp (reactionExponent D lam σbar ρ) * rescaledLambda D lam σbar ρ) σbar :=
        (Real.hasDerivAt_exp _).comp σbar (hasDerivAt_integral_Ioo hlam hσbar)
      simp only [absorbedCharState_def]
      rw [(hexp_d.fun_mul hds_v.hasDerivAt).deriv]; ring
    have hint_w :
        (∫ ybar in (0 : ℝ)..σbar,
          absorbedF D lam f σbar ρ ybar * absorbedCharState D lam u ybar ρ tbar) =
        Real.exp (reactionExponent D lam σbar ρ) *
          ∫ ybar in (0 : ℝ)..σbar,
            rescaledF D f σbar ρ ybar * normalizedCharState D u ybar ρ tbar := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun ybar _ ↦ ?_
      simp only [absorbedF_def, absorbedCharState_def]
      calc (rescaledF D f σbar ρ ybar *
              Real.exp (reactionExponent D lam σbar ρ - reactionExponent D lam ybar ρ)) *
            (Real.exp (reactionExponent D lam ybar ρ) * normalizedCharState D u ybar ρ tbar)
          = rescaledF D f σbar ρ ybar *
              (Real.exp (reactionExponent D lam σbar ρ - reactionExponent D lam ybar ρ) *
                Real.exp (reactionExponent D lam ybar ρ)) *
              normalizedCharState D u ybar ρ tbar := by ring
        _ = Real.exp (reactionExponent D lam σbar ρ) *
              (rescaledF D f σbar ρ ybar * normalizedCharState D u ybar ρ tbar) := by
            rw [exp_sub_mul_exp]; ring
    dsimp only
    rw [hdt_w, hv_pde σbar hσbar tbar htbar, hds_w, absorbedG_def, absorbedCharState_def,
      reactionExponent_zero, Real.exp_zero, one_mul, hint_w]
    ring
  · intro tbar htbar
    dsimp only
    rw [absorbedCharState_def, hv_bc tbar htbar]
  · intro σbar (hσbar : σbar ∈ Set.Icc (0 : ℝ) 1)
    dsimp only
    rw [absorbedCharState_def, normalizedCharState_def, mul_zero]
    exact congrArg (Real.exp (reactionExponent D lam σbar ρ) * ·)
      (hu.ic ρ hρ (T * σbar) (mapsTo_mul_Icc hT hσbar))

/-- **Converse reduction from normalized hyperbolic solutions**: if $w(\rho, \cdot, \cdot)$ solves
the reaction-free normalized system Eqs. (35)–(36) on every leaf $\rho \in \Gamma^-$,
then $u = \mathrm{unabsorbedCharState}(w)$ solves the reduced 1D continuum system
Eqs. (15)–(16) (`SatisfiesReducedSystem`). -/
theorem satisfiesReducedSystem_of_normalizedHyperbolicSol {D : NonTrappingDomain n}
    {lam g : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ}
    {v₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → ℝ}
    (hcoeff : ContinuityAlongCharacteristics D lam g f)
    (hw : ∀ ρ ∈ outflowBoundary D.Ω D.a,
      BacksteppingKernel.IsNormalizedHyperbolicSol
        (fun s ↦ absorbedG D lam g s ρ)
        (fun s y ↦ absorbedF D lam f s ρ y)
        (fun s ↦ Real.exp (reactionExponent D lam s ρ) *
          v₀ (charFlow D.a (transitTime D.Ω D.a ρ * s) ρ))
        (fun tbar ↦ Real.exp (reactionExponent D lam 1 ρ) *
          U (fun y ↦ charRecoveredState D (unabsorbedCharState D lam w) y
            (transitTime D.Ω D.a ρ * tbar))
            (charFlow D.a (transitTime D.Ω D.a ρ) ρ))
        (w ρ)) :
    SatisfiesReducedSystem D lam g f U v₀ (unabsorbedCharState D lam w) where
  continuousOn_leaf ρ hρ := by
    set T : ℝ := transitTime D.Ω D.a ρ
    have hT : 0 < T := transitTime_pos_of_outflow D hρ
    obtain ⟨hlam, _, _⟩ := continuousOn_rescaledCoeffs hcoeff hρ
    have hmap_cont : Continuous (fun p : ℝ × ℝ ↦ (p.1 / T, p.2 / T)) :=
      (continuous_fst.div_const T).prodMk (continuous_snd.div_const T)
    have hmaps : Set.MapsTo (fun p : ℝ × ℝ ↦ (p.1 / T, p.2 / T))
        (Set.Icc 0 T ×ˢ Set.Ici 0) (Set.Icc 0 1 ×ˢ Set.Ici 0) := fun p hp ↦
      ⟨mapsTo_div_Icc hT hp.1, div_nonneg (Set.mem_Ici.mp hp.2) hT.le⟩
    have hexp_cont : ContinuousOn
        (fun p : ℝ × ℝ ↦ Real.exp (-reactionExponent D lam (p.1 / T) ρ))
        (Set.Icc 0 T ×ˢ Set.Ici 0) :=
      Real.continuous_exp.comp_continuousOn
        (((continuousOn_integral_Icc hlam).comp
          (continuous_fst.div_const T).continuousOn fun _ hp ↦ (hmaps hp).1).neg)
    exact (hexp_cont.mul ((hw ρ hρ).1.comp hmap_cont.continuousOn hmaps)).congr fun _ _ ↦ rfl
  contDiffOn_leaf ρ hρ := by
    set T : ℝ := transitTime D.Ω D.a ρ
    have hT : 0 < T := transitTime_pos_of_outflow D hρ
    obtain ⟨hlam, _, _⟩ := continuousOn_rescaledCoeffs hcoeff hρ
    have hmap_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (p.1 / T, p.2 / T)) :=
      (contDiff_fst.div_const T).prodMk (contDiff_snd.div_const T)
    have hmaps : Set.MapsTo (fun p : ℝ × ℝ ↦ (p.1 / T, p.2 / T))
        (Set.Ioo (0 : ℝ) T ×ˢ Set.Ioi (0 : ℝ)) (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ)) :=
      fun p hp ↦ ⟨mapsTo_div_Ioo hT hp.1, div_pos (Set.mem_Ioi.mp hp.2) hT⟩
    have hexp_cd : ContDiffOn ℝ 1
        (fun p : ℝ × ℝ ↦ Real.exp (-reactionExponent D lam (p.1 / T) ρ))
        (Set.Ioo (0 : ℝ) T ×ˢ Set.Ioi (0 : ℝ)) :=
      (((contDiffOn_integral_Ioo hlam).comp
        (contDiff_fst.div_const T).contDiffOn
        fun (p : ℝ × ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) T ×ˢ Set.Ioi (0 : ℝ)) ↦ (hmaps hp).1).neg).exp
    exact (hexp_cd.mul ((hw ρ hρ).2.1.comp hmap_cd.contDiffOn hmaps)).congr fun _ _ ↦ rfl
  pde ρ hρ σ (hσ : σ ∈ Set.Ioo (0 : ℝ) (transitTime D.Ω D.a ρ))
      t (ht : t ∈ Set.Ioi (0 : ℝ)) := by
    set T : ℝ := transitTime D.Ω D.a ρ
    have hT : 0 < T := transitTime_pos_of_outflow D hρ
    obtain ⟨hlam, _, _⟩ := continuousOn_rescaledCoeffs hcoeff hρ
    have hσbar : σ / T ∈ Set.Ioo (0 : ℝ) 1 := mapsTo_div_Ioo hT hσ
    have htbar : t / T ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (div_pos (Set.mem_Ioi.mp ht) hT)
    have hdt_w : DifferentiableAt ℝ (fun τbar ↦ w ρ (σ / T) τbar) (t / T) :=
      differentiableAt_snd_of_contDiffOn isOpen_Ioo isOpen_Ioi (hw ρ hρ).2.1 hσbar htbar
    have hds_w : DifferentiableAt ℝ (fun ybar ↦ w ρ ybar (t / T)) (σ / T) :=
      differentiableAt_fst_of_contDiffOn isOpen_Ioo isOpen_Ioi (hw ρ hρ).2.1 hσbar htbar
    have hdt_u : deriv (fun τ ↦ unabsorbedCharState D lam w σ ρ τ) t =
        Real.exp (-reactionExponent D lam (σ / T) ρ) *
          deriv (fun τbar ↦ w ρ (σ / T) τbar) (t / T) * T⁻¹ := by
      have hlin : HasDerivAt (fun τ : ℝ ↦ τ / T) T⁻¹ t := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id' t).mul_const T⁻¹
      exact ((hdt_w.hasDerivAt.comp t hlin).const_mul
        (Real.exp (-reactionExponent D lam (σ / T) ρ))).deriv.trans (mul_assoc _ _ _).symm
    have hds_u : deriv (fun s ↦ unabsorbedCharState D lam w s ρ t) σ =
        -transformedLambda D lam σ ρ * unabsorbedCharState D lam w σ ρ t +
          Real.exp (-reactionExponent D lam (σ / T) ρ) *
            deriv (fun ybar ↦ w ρ ybar (t / T)) (σ / T) * T⁻¹ := by
      have hlin : HasDerivAt (fun s : ℝ ↦ s / T) T⁻¹ σ := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id' σ).mul_const T⁻¹
      have hΛ_comp : HasDerivAt (fun s ↦ reactionExponent D lam (s / T) ρ)
          (rescaledLambda D lam (σ / T) ρ * T⁻¹) σ :=
        HasDerivAt.comp (h₂ := fun x ↦ reactionExponent D lam x ρ) σ
          (hasDerivAt_integral_Ioo hlam hσbar) hlin
      have hexp_d : HasDerivAt (fun s ↦ Real.exp (-reactionExponent D lam (s / T) ρ))
          (Real.exp (-reactionExponent D lam (σ / T) ρ) *
            (-(rescaledLambda D lam (σ / T) ρ * T⁻¹))) σ :=
        (Real.hasDerivAt_exp _).comp σ hΛ_comp.fun_neg
      have hw_comp : HasDerivAt (fun s ↦ w ρ (s / T) (t / T))
          (deriv (fun ybar ↦ w ρ ybar (t / T)) (σ / T) * T⁻¹) σ :=
        HasDerivAt.comp (h₂ := fun ybar ↦ w ρ ybar (t / T)) σ hds_w.hasDerivAt hlin
      have hlam_eq : rescaledLambda D lam (σ / T) ρ * T⁻¹ = transformedLambda D lam σ ρ := by
        rw [rescaledLambda_def]
        change (T * transformedLambda D lam (T * (σ / T)) ρ) * T⁻¹ = transformedLambda D lam σ ρ
        rw [mul_div_cancel₀ _ hT.ne', mul_comm T, mul_assoc, mul_inv_cancel₀ hT.ne', mul_one]
      have hprod : deriv (fun s ↦ unabsorbedCharState D lam w s ρ t) σ =
          (Real.exp (-reactionExponent D lam (σ / T) ρ) *
            (-(rescaledLambda D lam (σ / T) ρ * T⁻¹))) * w ρ (σ / T) (t / T) +
          Real.exp (-reactionExponent D lam (σ / T) ρ) *
            (deriv (fun ybar ↦ w ρ ybar (t / T)) (σ / T) * T⁻¹) :=
        (hexp_d.fun_mul hw_comp).deriv
      rw [hprod, unabsorbedCharState_def, ← hlam_eq]
      ring
    have hg_term : Real.exp (-reactionExponent D lam (σ / T) ρ) *
        (absorbedG D lam g (σ / T) ρ * w ρ 0 (t / T)) * T⁻¹ =
        transformedG D g σ ρ * unabsorbedCharState D lam w 0 ρ t := by
      simp only [absorbedG_def, rescaledG_def, unabsorbedCharState_def, zero_div,
        reactionExponent_zero, neg_zero, Real.exp_zero, one_mul, T]
      rw [mul_div_cancel₀ _ hT.ne']
      calc Real.exp (-reactionExponent D lam (σ / T) ρ) *
              (T * transformedG D g σ ρ * Real.exp (reactionExponent D lam (σ / T) ρ) *
                w ρ 0 (t / T)) * T⁻¹
          = (T * T⁻¹) * (Real.exp (-reactionExponent D lam (σ / T) ρ) *
              Real.exp (reactionExponent D lam (σ / T) ρ)) *
              (transformedG D g σ ρ * w ρ 0 (t / T)) := by ring
        _ = transformedG D g σ ρ * w ρ 0 (t / T) := by
            rw [mul_inv_cancel₀ hT.ne', exp_neg_mul_exp]; ring
    have hf_term : Real.exp (-reactionExponent D lam (σ / T) ρ) *
        (∫ ybar in (0 : ℝ)..(σ / T), absorbedF D lam f (σ / T) ρ ybar * w ρ ybar (t / T)) * T⁻¹ =
        ∫ σ' in (0 : ℝ)..σ, transformedF D f σ ρ σ' * unabsorbedCharState D lam w σ' ρ t := by
      have hsub := intervalIntegral.integral_comp_mul_right
        (fun σ' ↦ transformedF D f σ ρ σ' * unabsorbedCharState D lam w σ' ρ t) hT.ne'
        (a := 0) (b := σ / T)
      rw [zero_mul, div_mul_cancel₀ _ hT.ne', smul_eq_mul] at hsub
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const]
      have hcongr' :
          (∫ ybar in (0 : ℝ)..(σ / T),
            Real.exp (-reactionExponent D lam (σ / T) ρ) *
              (absorbedF D lam f (σ / T) ρ ybar * w ρ ybar (t / T)) * T⁻¹) =
          ∫ ybar in (0 : ℝ)..(σ / T),
            T * (transformedF D f σ ρ (ybar * T) *
              unabsorbedCharState D lam w (ybar * T) ρ t) := by
        refine intervalIntegral.integral_congr fun ybar _ ↦ ?_
        simp only [absorbedF_def, rescaledF_def, unabsorbedCharState_def]
        rw [mul_div_cancel₀ _ hT.ne', mul_div_cancel_right₀ _ hT.ne', mul_comm T ybar]
        calc Real.exp (-reactionExponent D lam (σ / T) ρ) *
                (T ^ 2 * transformedF D f σ ρ (ybar * T) *
                  Real.exp (reactionExponent D lam (σ / T) ρ - reactionExponent D lam ybar ρ) *
                  w ρ ybar (t / T)) * T⁻¹
            = (T ^ 2 * T⁻¹) * (Real.exp (-reactionExponent D lam (σ / T) ρ) *
                Real.exp (reactionExponent D lam (σ / T) ρ - reactionExponent D lam ybar ρ)) *
                (transformedF D f σ ρ (ybar * T) * w ρ ybar (t / T)) := by ring
          _ = T * (transformedF D f σ ρ (ybar * T) *
                (Real.exp (-reactionExponent D lam ybar ρ) * w ρ ybar (t / T))) := by
              rw [exp_neg_mul_exp_sub]; field_simp [hT.ne']
      rw [hcongr', intervalIntegral.integral_const_mul, hsub, ← mul_assoc,
        mul_inv_cancel₀ hT.ne', one_mul]
    rw [hdt_u, (hw ρ hρ).2.2.1 (σ / T) hσbar (t / T) htbar, reducedPdeRhs_def, hds_u]
    calc Real.exp (-reactionExponent D lam (σ / T) ρ) *
            (deriv (fun ybar ↦ w ρ ybar (t / T)) (σ / T) +
              absorbedG D lam g (σ / T) ρ * w ρ 0 (t / T) +
              ∫ ybar in (0 : ℝ)..(σ / T),
                absorbedF D lam f (σ / T) ρ ybar * w ρ ybar (t / T)) * T⁻¹
        = Real.exp (-reactionExponent D lam (σ / T) ρ) *
            deriv (fun ybar ↦ w ρ ybar (t / T)) (σ / T) * T⁻¹ +
          Real.exp (-reactionExponent D lam (σ / T) ρ) *
            (absorbedG D lam g (σ / T) ρ * w ρ 0 (t / T)) * T⁻¹ +
          Real.exp (-reactionExponent D lam (σ / T) ρ) *
            (∫ ybar in (0 : ℝ)..(σ / T),
              absorbedF D lam f (σ / T) ρ ybar * w ρ ybar (t / T)) * T⁻¹ := by ring
      _ = Real.exp (-reactionExponent D lam (σ / T) ρ) *
            deriv (fun ybar ↦ w ρ ybar (t / T)) (σ / T) * T⁻¹ +
          transformedG D g σ ρ * unabsorbedCharState D lam w 0 ρ t +
          ∫ σ' in (0 : ℝ)..σ,
            transformedF D f σ ρ σ' * unabsorbedCharState D lam w σ' ρ t := by
        rw [hg_term, hf_term]
      _ = -transformedLambda D lam σ ρ * unabsorbedCharState D lam w σ ρ t +
            Real.exp (-reactionExponent D lam (σ / T) ρ) *
              deriv (fun ybar ↦ w ρ ybar (t / T)) (σ / T) * T⁻¹ +
          transformedLambda D lam σ ρ * unabsorbedCharState D lam w σ ρ t +
          transformedG D g σ ρ * unabsorbedCharState D lam w 0 ρ t +
          ∫ σ' in (0 : ℝ)..σ,
            transformedF D f σ ρ σ' * unabsorbedCharState D lam w σ' ρ t := by ring
  bc ρ hρ t ht := by
    set T : ℝ := transitTime D.Ω D.a ρ
    have hT : 0 < T := transitTime_pos_of_outflow D hρ
    have hbc := (hw ρ hρ).2.2.2.1 (t / T) (div_nonneg (Set.mem_Ici.mp ht) hT.le)
    rw [unabsorbedCharState_def]
    change Real.exp (-reactionExponent D lam (T / T) ρ) * w ρ (T / T) (t / T) = _
    rw [div_self hT.ne', hbc]
    dsimp only
    rw [mul_div_cancel₀ _ hT.ne', ← mul_assoc, exp_neg_mul_exp, one_mul]
  ic ρ hρ σ hσ := by
    set T : ℝ := transitTime D.Ω D.a ρ
    have hT : 0 < T := transitTime_pos_of_outflow D hρ
    have hic := (hw ρ hρ).2.2.2.2 (σ / T) (mapsTo_div_Icc hT hσ)
    rw [unabsorbedCharState_def, zero_div, hic]
    change Real.exp (-reactionExponent D lam (σ / T) ρ) *
        (Real.exp (reactionExponent D lam (σ / T) ρ) * v₀ (charFlow D.a (T * (σ / T)) ρ)) = _
    rw [mul_div_cancel₀ _ hT.ne', ← mul_assoc, exp_neg_mul_exp, one_mul]

end ReactionAbsorption

/-! ### 3. Leafwise Backstepping Kernel, Target System, and Feedback Law
(Eqs. (37)–(47)) -/

section BacksteppingKernelAndFeedback

variable {n : ℕ}

/-- Leafwise $C^1$ regularity of the PDE coefficients $\lambda$, $g$, $f$, and velocity $a$ along
every characteristic curve $\sigma \mapsto \phi(\sigma; \rho)$ ($\rho \in \Gamma^-$,
$\sigma \in [0, \tau^+(\rho)]$). -/
@[nolint defsWithUnderscore]
def C1CoefficientsAlongCharacteristics (D : NonTrappingDomain n)
    (lam g : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ ρ ∈ outflowBoundary D.Ω D.a,
    ContDiffOn ℝ 1 (fun σ : ℝ ↦ lam (charFlow D.a σ ρ)) (Set.Icc 0 (entryTime D.Ω D.a ρ)) ∧
    ContDiffOn ℝ 1 (fun σ : ℝ ↦ g (charFlow D.a σ ρ)) (Set.Icc 0 (entryTime D.Ω D.a ρ)) ∧
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ f (charFlow D.a p.1 ρ) (charFlow D.a p.2 ρ))
      (Set.Icc 0 (entryTime D.Ω D.a ρ) ×ˢ Set.Icc 0 (entryTime D.Ω D.a ρ)) ∧
    ContDiffOn ℝ 1 (fun σ : ℝ ↦ D.a (charFlow D.a σ ρ)) (Set.Icc 0 (entryTime D.Ω D.a ρ))

/-- Definitional unfolding of `C1CoefficientsAlongCharacteristics`. -/
theorem c1CoefficientsAlongCharacteristics_def (D : NonTrappingDomain n)
    (lam g : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) :
    C1CoefficientsAlongCharacteristics D lam g f =
      (∀ ρ ∈ outflowBoundary D.Ω D.a,
        ContDiffOn ℝ 1 (fun σ : ℝ ↦ lam (charFlow D.a σ ρ)) (Set.Icc 0 (entryTime D.Ω D.a ρ)) ∧
        ContDiffOn ℝ 1 (fun σ : ℝ ↦ g (charFlow D.a σ ρ)) (Set.Icc 0 (entryTime D.Ω D.a ρ)) ∧
        ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ f (charFlow D.a p.1 ρ) (charFlow D.a p.2 ρ))
          (Set.Icc 0 (entryTime D.Ω D.a ρ) ×ˢ Set.Icc 0 (entryTime D.Ω D.a ρ)) ∧
        ContDiffOn ℝ 1 (fun σ : ℝ ↦ D.a (charFlow D.a σ ρ))
          (Set.Icc 0 (entryTime D.Ω D.a ρ))) := by
  rw [C1CoefficientsAlongCharacteristics]

/-- Leafwise $C^1$ regularity along characteristics implies Assumption 4. -/
theorem C1CoefficientsAlongCharacteristics.continuityAlongCharacteristics
    {D : NonTrappingDomain n}
    {lam g : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hcoeff : C1CoefficientsAlongCharacteristics D lam g f) :
    ContinuityAlongCharacteristics D lam g f := by
  rw [continuityAlongCharacteristics_def]
  intro ρ hρ
  obtain ⟨hlam, hg, hf, _⟩ := hcoeff ρ hρ
  exact ⟨hlam.continuousOn, hg.continuousOn, hf.continuousOn⟩

/-- Sufficient condition for `C1CoefficientsAlongCharacteristics`: if $a, \lambda, g \in
C^1(\bar{\Omega})$ and $f \in C^1(\bar{\Omega} \times \bar{\Omega})$, then they are $C^1$ along
every characteristic leaf. -/
theorem c1CoefficientsAlongCharacteristics_of_contDiffOn {D : NonTrappingDomain n}
    {lam g : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (ha : ContDiffOn ℝ 1 D.a (closure D.Ω))
    (hlam : ContDiffOn ℝ 1 lam (closure D.Ω))
    (hg : ContDiffOn ℝ 1 g (closure D.Ω))
    (hf : ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ f p.1 p.2)
      (closure D.Ω ×ˢ closure D.Ω)) :
    C1CoefficientsAlongCharacteristics D lam g f := by
  intro ρ hρ
  have hρ' := outflowBoundary_mem_closure_sub_tangential D hρ
  have hmaps : Set.MapsTo (fun σ : ℝ ↦ charFlow D.a σ ρ)
      (Set.Icc 0 (entryTime D.Ω D.a ρ)) (closure D.Ω) := by
    intro σ hσ
    have hσ' : σ ∈ Set.Icc (exitTime D.Ω D.a ρ) (entryTime D.Ω D.a ρ) := by
      rwa [exitTime_eq_zero_of_mem_outflowBoundary D hρ]
    exact (charFlow_mem_closure_sub_tangential D hρ' hσ').1
  have hflow_cd : ContDiff ℝ 1 (fun σ : ℝ ↦ charFlow D.a σ ρ) := by
    simp only [charFlow_def]
    rw [contDiff_one_iff_deriv]
    refine ⟨fun s ↦ ODE.differentiableAt_odeFlow_fst D.ha ρ s, ?_⟩
    have hderiv : deriv (fun s : ℝ ↦ ODE.odeFlow D.a s ρ) =
        fun s : ℝ ↦ D.a (ODE.odeFlow D.a s ρ) :=
      funext fun s ↦ (ODE.hasDerivAt_odeFlow D.ha ρ s).deriv
    rw [hderiv]
    exact D.ha.continuous.comp (ODE.continuous_odeFlow_fst D.ha ρ)
  have hpair_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (charFlow D.a p.1 ρ, charFlow D.a p.2 ρ)) :=
    (hflow_cd.comp contDiff_fst).prodMk (hflow_cd.comp contDiff_snd)
  have hpair_maps : Set.MapsTo (fun p : ℝ × ℝ ↦ (charFlow D.a p.1 ρ, charFlow D.a p.2 ρ))
      (Set.Icc 0 (entryTime D.Ω D.a ρ) ×ˢ Set.Icc 0 (entryTime D.Ω D.a ρ))
      (closure D.Ω ×ˢ closure D.Ω) :=
    fun _ hp ↦ ⟨hmaps hp.1, hmaps hp.2⟩
  exact ⟨hlam.comp hflow_cd.contDiffOn hmaps, hg.comp hflow_cd.contDiffOn hmaps,
    hf.comp hpair_cd.contDiffOn hpair_maps, ha.comp hflow_cd.contDiffOn hmaps⟩

/-- Under `C1CoefficientsAlongCharacteristics`, the absorbed coefficients $G(\cdot, \rho)$ and
$F(\cdot, \rho, \cdot)$ belong to $C^1([0, 1])$ and $C^1(\mathcal{T})$, respectively, for
every $\rho \in \Gamma^-$. -/
theorem contDiffOn_absorbedCoeffs {D : NonTrappingDomain n}
    {lam g : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hcoeff : C1CoefficientsAlongCharacteristics D lam g f)
    {ρ : EuclideanSpace ℝ (Fin n)} (hρ : ρ ∈ outflowBoundary D.Ω D.a) :
    ContDiffOn ℝ 1 (fun s ↦ absorbedG D lam g s ρ) (Set.Icc 0 1) ∧
    ContDiffOn ℝ 1 (Function.uncurry fun s y ↦ absorbedF D lam f s ρ y)
      BacksteppingKernel.backsteppingTriangle := by
  set T : ℝ := transitTime D.Ω D.a ρ
  have hT : 0 < T := transitTime_pos_of_outflow D hρ
  have hρ' := outflowBoundary_mem_closure_sub_tangential D hρ
  obtain ⟨hlam, hg, hf, ha⟩ := hcoeff ρ hρ
  rw [← transitTime_eq_entryTime_of_mem_outflowBoundary D hρ] at hlam hg hf ha
  have ha_ne : ∀ σ ∈ Set.Icc 0 T, D.a (charFlow D.a σ ρ) ≠ 0 := by
    intro σ hσ
    have hσ' : σ ∈ Set.Icc (exitTime D.Ω D.a ρ) (entryTime D.Ω D.a ρ) := by
      rwa [exitTime_eq_zero_of_mem_outflowBoundary D hρ,
        ← transitTime_eq_entryTime_of_mem_outflowBoundary D hρ]
    exact a_apply_ne_zero_of_mem D (charFlow_mem_closure_sub_tangential D hρ' hσ')
  have hspeed : ContDiffOn ℝ 1 (fun σ ↦ ‖D.a (charFlow D.a σ ρ)‖) (Set.Icc 0 T) :=
    contDiffOn_norm_of_ne_zero ha ha_ne
  have hscale := mapsTo_mul_Icc hT
  have hlam_bar : ContDiffOn ℝ 1 (fun s ↦ rescaledLambda D lam s ρ) (Set.Icc 0 1) :=
    (contDiffOn_const.mul (hlam.comp (contDiff_const.mul contDiff_id).contDiffOn hscale)).congr
      fun s _ ↦ by simp only [rescaledLambda_def, transformedLambda_def, T]; rfl
  have hg_bar : ContDiffOn ℝ 1 (fun s ↦ rescaledG D g s ρ) (Set.Icc 0 1) :=
    (contDiffOn_const.mul (hg.comp (contDiff_const.mul contDiff_id).contDiffOn hscale)).congr
      fun s _ ↦ by simp only [rescaledG_def, transformedG_def, T]; rfl
  have hf_trans : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ transformedF D f p.1 ρ p.2)
      (Set.Icc 0 T ×ˢ Set.Icc 0 T) :=
    (hf.mul (hspeed.comp contDiff_snd.contDiffOn fun _ hp ↦ hp.2)).congr
      fun p _ ↦ by simp only [transformedF_def]; rfl
  have hpair_maps : Set.MapsTo (fun p : ℝ × ℝ ↦ (T * p.1, T * p.2))
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1) (Set.Icc 0 T ×ˢ Set.Icc 0 T) :=
    fun _ hp ↦ ⟨hscale hp.1, hscale hp.2⟩
  have hpair_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (T * p.1, T * p.2)) :=
    (contDiff_const.mul contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)
  have hf_bar : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ rescaledF D f p.1 ρ p.2)
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
    (contDiffOn_const.mul (hf_trans.comp hpair_cd.contDiffOn hpair_maps)).congr
      fun p _ ↦ by simp only [rescaledF_def, T]; rfl
  have hΛ : ContDiffOn ℝ 1 (fun s ↦ reactionExponent D lam s ρ) (Set.Icc 0 1) :=
    contDiffOn_integral_Icc hlam_bar
  refine ⟨(hg_bar.mul hΛ.exp).congr fun _ _ ↦ rfl, ?_⟩
  have hΛ1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ reactionExponent D lam p.1 ρ)
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := hΛ.comp contDiff_fst.contDiffOn fun _ hp ↦ hp.1
  have hΛ2 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ reactionExponent D lam p.2 ρ)
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := hΛ.comp contDiff_snd.contDiffOn fun _ hp ↦ hp.2
  exact ((hf_bar.mul (hΛ1.sub hΛ2).exp).congr fun _ _ ↦ rfl).mono
    BacksteppingKernel.backsteppingTriangle_subset_unitSquare

/-- The **leafwise backstepping kernel** $k(\bar{\sigma}, \bar{y}; \rho)$ on
$\mathcal{T} = \{(\bar{\sigma}, \bar{y}) : 0 \le \bar{y} \le \bar{\sigma} \le 1\}$ associated to
the normalized absorbed coefficients $(G(\cdot, \rho), F(\cdot, \rho, \cdot))$
(Eqs. (40)–(41)). -/
@[nolint defsWithUnderscore]
def leafBacksteppingKernel (D : NonTrappingDomain n)
    (lam g : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (ρ : EuclideanSpace ℝ (Fin n)) (p : ℝ × ℝ) : ℝ :=
  BacksteppingKernel.backsteppingKernel
    (fun s ↦ absorbedG D lam g s ρ)
    (fun s y ↦ absorbedF D lam f s ρ y) p

/-- Definitional unfolding of `leafBacksteppingKernel`. -/
theorem leafBacksteppingKernel_def (D : NonTrappingDomain n)
    (lam g : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (ρ : EuclideanSpace ℝ (Fin n)) (p : ℝ × ℝ) :
    leafBacksteppingKernel D lam g f ρ p =
      BacksteppingKernel.backsteppingKernel
        (fun s ↦ absorbedG D lam g s ρ)
        (fun s y ↦ absorbedF D lam f s ρ y) p := by
  rw [leafBacksteppingKernel]

/-- Under `C1CoefficientsAlongCharacteristics`, the leafwise backstepping kernel
$k(\cdot, \cdot; \rho)$ belongs to $C^1(\mathcal{T})$ for every $\rho \in \Gamma^-$. -/
theorem contDiffOn_leafBacksteppingKernel {D : NonTrappingDomain n}
    {lam g : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hcoeff : C1CoefficientsAlongCharacteristics D lam g f)
    {ρ : EuclideanSpace ℝ (Fin n)} (hρ : ρ ∈ outflowBoundary D.Ω D.a) :
    ContDiffOn ℝ 1 (leafBacksteppingKernel D lam g f ρ)
      BacksteppingKernel.backsteppingTriangle := by
  obtain ⟨hG, hF⟩ := contDiffOn_absorbedCoeffs hcoeff hρ
  exact BacksteppingKernel.contDiffOn_backsteppingKernel hG hF

/-- **Goursat kernel PDE (Eq. (40))**: on $\mathrm{int}(\mathcal{T})$,
$\partial_{\bar{\sigma}} k + \partial_{\bar{y}} k =
\int_{\bar{y}}^{\bar{\sigma}} k(\bar{\sigma}, \xi; \rho) F(\xi, \rho, \bar{y})\,d\xi -
F(\bar{\sigma}, \rho, \bar{y})$. -/
theorem leafBacksteppingKernel_goursat_pde {D : NonTrappingDomain n}
    {lam g : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hcoeff : C1CoefficientsAlongCharacteristics D lam g f)
    {ρ : EuclideanSpace ℝ (Fin n)} (hρ : ρ ∈ outflowBoundary D.Ω D.a)
    {p : ℝ × ℝ} (hp : p ∈ interior BacksteppingKernel.backsteppingTriangle) :
    deriv (fun σ' ↦ leafBacksteppingKernel D lam g f ρ (σ', p.2)) p.1 +
      deriv (fun y' ↦ leafBacksteppingKernel D lam g f ρ (p.1, y')) p.2 =
      (∫ ξ in p.2..p.1,
        leafBacksteppingKernel D lam g f ρ (p.1, ξ) * absorbedF D lam f ξ ρ p.2) -
        absorbedF D lam f p.1 ρ p.2 := by
  obtain ⟨hG, hF⟩ := contDiffOn_absorbedCoeffs hcoeff hρ
  exact BacksteppingKernel.backsteppingKernel_goursat_pde hG hF hp

/-- **Kernel boundary condition (Eq. (41))**: along $\bar{y} = 0$,
$k(\bar{\sigma}, 0; \rho) = \int_0^{\bar{\sigma}} k(\bar{\sigma}, \bar{y}; \rho)
G(\bar{y}, \rho)\,d\bar{y} - G(\bar{\sigma}, \rho)$. -/
theorem leafBacksteppingKernel_zero_snd {D : NonTrappingDomain n}
    {lam g : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hcoeff : ContinuityAlongCharacteristics D lam g f)
    {ρ : EuclideanSpace ℝ (Fin n)} (hρ : ρ ∈ outflowBoundary D.Ω D.a)
    {σbar : ℝ} (hσbar : σbar ∈ Set.Icc (0 : ℝ) 1) :
    leafBacksteppingKernel D lam g f ρ (σbar, 0) =
      (∫ ybar in (0 : ℝ)..σbar,
        leafBacksteppingKernel D lam g f ρ (σbar, ybar) * absorbedG D lam g ybar ρ) -
        absorbedG D lam g σbar ρ := by
  obtain ⟨hG, hF⟩ := continuousOn_absorbedCoeffs hcoeff hρ
  exact BacksteppingKernel.backsteppingKernel_zero_snd hG hF hσbar

/-- The **leafwise backstepping target state**
$\bar{w}(\bar{\sigma}, \rho, \bar{t}) = w(\bar{\sigma}, \rho, \bar{t}) -
\int_0^{\bar{\sigma}} k(\bar{\sigma}, \bar{y}; \rho)\,w(\bar{y}, \rho, \bar{t})\,d\bar{y}$
(Eqs. (37)–(38)). -/
@[nolint defsWithUnderscore]
def leafTargetState (D : NonTrappingDomain n)
    (lam g : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (σbar : ℝ) (ρ : EuclideanSpace ℝ (Fin n)) (tbar : ℝ) : ℝ :=
  BacksteppingKernel.backsteppingTransform (leafBacksteppingKernel D lam g f ρ)
    (fun s τ ↦ absorbedCharState D lam u s ρ τ) σbar tbar

/-- Definitional unfolding of `leafTargetState`. -/
theorem leafTargetState_def (D : NonTrappingDomain n)
    (lam g : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (σbar : ℝ) (ρ : EuclideanSpace ℝ (Fin n)) (tbar : ℝ) :
    leafTargetState D lam g f u σbar ρ tbar =
      BacksteppingKernel.backsteppingTransform (leafBacksteppingKernel D lam g f ρ)
        (fun s τ ↦ absorbedCharState D lam u s ρ τ) σbar tbar := by
  rw [leafTargetState]

/-- **Characteristic feedback gain** along each leaf $\rho \in \Gamma^-$:
$K(\sigma; \rho) := \frac{1}{T(\rho)}\,k(1, \sigma/T(\rho); \rho)\,
e^{\Lambda(\sigma / T(\rho), \rho) - \Lambda(1, \rho)}$. -/
@[nolint defsWithUnderscore]
def charFeedbackGain (D : NonTrappingDomain n)
    (lam g : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (σ : ℝ) (ρ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / transitTime D.Ω D.a ρ) *
    leafBacksteppingKernel D lam g f ρ (1, σ / transitTime D.Ω D.a ρ) *
    Real.exp (reactionExponent D lam (σ / transitTime D.Ω D.a ρ) ρ -
      reactionExponent D lam 1 ρ)

/-- Definitional unfolding of `charFeedbackGain`. -/
theorem charFeedbackGain_def (D : NonTrappingDomain n)
    (lam g : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (σ : ℝ) (ρ : EuclideanSpace ℝ (Fin n)) :
    charFeedbackGain D lam g f σ ρ =
      (1 / transitTime D.Ω D.a ρ) *
        leafBacksteppingKernel D lam g f ρ (1, σ / transitTime D.Ω D.a ρ) *
        Real.exp (reactionExponent D lam (σ / transitTime D.Ω D.a ρ) ρ -
          reactionExponent D lam 1 ρ) := by
  rw [charFeedbackGain]

/-- **Physical-space backstepping feedback kernel** (Eq. (47)):
$\mathcal{K}(z, y) = K(\sigma(y); \rho(z)) / |a(y)|$. -/
@[nolint defsWithUnderscore]
def physicalFeedbackKernel (D : NonTrappingDomain n)
    (lam g : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (z y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  charFeedbackGain D lam g f (timeToExit D.Ω D.a y) (recirculationPoint D.Ω D.a z) /
    ‖D.a y‖

/-- Definitional unfolding of `physicalFeedbackKernel`. -/
theorem physicalFeedbackKernel_def (D : NonTrappingDomain n)
    (lam g : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (z y : EuclideanSpace ℝ (Fin n)) :
    physicalFeedbackKernel D lam g f z y =
      charFeedbackGain D lam g f (timeToExit D.Ω D.a y) (recirculationPoint D.Ω D.a z) /
        ‖D.a y‖ := by
  rw [physicalFeedbackKernel]

/-- **Backstepping boundary feedback law** (Eqs. (44)–(46)):
$U(v, z) = \int_0^{T(\rho(z))} K(\sigma; \rho(z))\,v(\phi(\sigma; \rho(z)))\,d\sigma$. -/
@[nolint defsWithUnderscore]
def backsteppingFeedbackLaw (D : NonTrappingDomain n)
    (lam g : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ σ in (0 : ℝ)..transitTime D.Ω D.a (recirculationPoint D.Ω D.a z),
    charFeedbackGain D lam g f σ (recirculationPoint D.Ω D.a z) *
      v (charFlow D.a σ (recirculationPoint D.Ω D.a z))

/-- Definitional unfolding of `backsteppingFeedbackLaw`. -/
theorem backsteppingFeedbackLaw_def (D : NonTrappingDomain n)
    (lam g : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    backsteppingFeedbackLaw D lam g f v z =
      ∫ σ in (0 : ℝ)..transitTime D.Ω D.a (recirculationPoint D.Ω D.a z),
        charFeedbackGain D lam g f σ (recirculationPoint D.Ω D.a z) *
          v (charFlow D.a σ (recirculationPoint D.Ω D.a z)) := by
  rw [backsteppingFeedbackLaw]

/-- **Arc-length representation of the feedback law (Eq. (44) ↔
Eq. (46))**: for every inflow point $z \in \Gamma^+$,
$U(v, z) = \int_{\tau^-(z)}^0 \mathcal{K}(z, \phi(s; z))\,v(\phi(s; z))\,|a(\phi(s; z))|\,ds$. -/
theorem backsteppingFeedbackLaw_eq_arcLength (D : NonTrappingDomain n)
    (lam g : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (v : EuclideanSpace ℝ (Fin n) → ℝ)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ inflowBoundary D.Ω D.a) :
    backsteppingFeedbackLaw D lam g f v z =
      ∫ s in (exitTime D.Ω D.a z)..0,
        physicalFeedbackKernel D lam g f z (charFlow D.a s z) *
          v (charFlow D.a s z) * ‖D.a (charFlow D.a s z)‖ := by
  have hz' := inflowBoundary_mem_closure_sub_tangential D hz
  set ρ : EuclideanSpace ℝ (Fin n) := recirculationPoint D.Ω D.a z
  have hρ : ρ ∈ outflowBoundary D.Ω D.a := recirculationPoint_mem_outflowBoundary D hz'
  have hρ' := outflowBoundary_mem_closure_sub_tangential D hρ
  set T : ℝ := transitTime D.Ω D.a ρ
  have hT_eq : T = -exitTime D.Ω D.a z := by
    dsimp [T, ρ]
    rw [transitTime_recirculationPoint D hz', transitTime_def,
      entryTime_eq_zero_of_mem_inflowBoundary D hz, zero_sub]
  have hz_flow : z = charFlow D.a T ρ := by
    have htime : timeToExit D.Ω D.a z = T := by rw [timeToExit_def, ← hT_eq]
    rw [← htime]; exact (charFlow_timeToExit_recirculationPoint D z).symm
  have hcongr :
      (∫ s in (exitTime D.Ω D.a z)..0,
        physicalFeedbackKernel D lam g f z (charFlow D.a s z) *
          v (charFlow D.a s z) * ‖D.a (charFlow D.a s z)‖) =
      ∫ s in (exitTime D.Ω D.a z)..0,
        charFeedbackGain D lam g f (s + T) ρ * v (charFlow D.a (s + T) ρ) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le (exitTime_nonpos D hz')] at hs
    have hsT : s + T ∈ Set.Icc 0 T := ⟨by linarith [hs.1, hT_eq], by linarith [hs.2]⟩
    have hy_eq : charFlow D.a s z = charFlow D.a (s + T) ρ := by
      simp only [hz_flow, charFlow_def, ← ODE.odeFlow_add D.ha]
    have hsT' : s + T ∈ Set.Icc (exitTime D.Ω D.a ρ) (entryTime D.Ω D.a ρ) := by
      rwa [exitTime_eq_zero_of_mem_outflowBoundary D hρ,
        ← transitTime_eq_entryTime_of_mem_outflowBoundary D hρ]
    have ha_ne : ‖D.a (charFlow D.a s z)‖ ≠ 0 := by
      rw [hy_eq]
      exact norm_ne_zero_iff.mpr
        (a_apply_ne_zero_of_mem D (charFlow_mem_closure_sub_tangential D hρ' hsT'))
    rw [physicalFeedbackKernel_def, hy_eq, timeToExit_charFlow D hρ hsT]
    change (charFeedbackGain D lam g f (s + T) ρ / ‖D.a (charFlow D.a (s + T) ρ)‖) *
        v (charFlow D.a (s + T) ρ) * ‖D.a (charFlow D.a (s + T) ρ)‖ =
      charFeedbackGain D lam g f (s + T) ρ * v (charFlow D.a (s + T) ρ)
    rw [← hy_eq, mul_right_comm, div_mul_cancel₀ _ ha_ne]
  rw [hcongr, intervalIntegral.integral_comp_add_right
    (fun σ : ℝ ↦ charFeedbackGain D lam g f σ ρ * v (charFlow D.a σ ρ)) T,
    backsteppingFeedbackLaw_def]
  have hlow : exitTime D.Ω D.a z + T = 0 := by linarith [hT_eq]
  rw [hlow, zero_add]

/-- The feedback functional $U(v, z)$ depends only on the values of $v$ on
$\bar{\Omega} \setminus \Gamma^o$. -/
theorem backsteppingFeedbackLaw_congr (D : NonTrappingDomain n)
    (lam g : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    {v₁ v₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ∀ y ∈ closure D.Ω \ tangentialBoundary D.Ω D.a, v₁ y = v₂ y)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ inflowBoundary D.Ω D.a) :
    backsteppingFeedbackLaw D lam g f v₁ z = backsteppingFeedbackLaw D lam g f v₂ z := by
  have hz' := inflowBoundary_mem_closure_sub_tangential D hz
  set ρ : EuclideanSpace ℝ (Fin n) := recirculationPoint D.Ω D.a z
  have hρ : ρ ∈ outflowBoundary D.Ω D.a := recirculationPoint_mem_outflowBoundary D hz'
  have hρ' := outflowBoundary_mem_closure_sub_tangential D hρ
  rw [backsteppingFeedbackLaw_def, backsteppingFeedbackLaw_def]
  refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
  rw [Set.uIcc_of_le (transitTime_pos_of_outflow D hρ).le] at hσ
  have hσ' : σ ∈ Set.Icc (exitTime D.Ω D.a ρ) (entryTime D.Ω D.a ρ) := by
    rwa [exitTime_eq_zero_of_mem_outflowBoundary D hρ,
      ← transitTime_eq_entryTime_of_mem_outflowBoundary D hρ]
  rw [hv _ (charFlow_mem_closure_sub_tangential D hρ' hσ')]

private lemma backsteppingFeedbackLaw_leaf_eq_exp_mul (D : NonTrappingDomain n)
    (lam g : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (v : EuclideanSpace ℝ (Fin n) → ℝ)
    {ρ : EuclideanSpace ℝ (Fin n)} (hρ : ρ ∈ outflowBoundary D.Ω D.a) :
    backsteppingFeedbackLaw D lam g f v (charFlow D.a (transitTime D.Ω D.a ρ) ρ) =
      Real.exp (-reactionExponent D lam 1 ρ) *
        ∫ ybar in (0 : ℝ)..1,
          leafBacksteppingKernel D lam g f ρ (1, ybar) *
            (Real.exp (reactionExponent D lam ybar ρ) *
              v (charFlow D.a (transitTime D.Ω D.a ρ * ybar) ρ)) := by
  set T : ℝ := transitTime D.Ω D.a ρ
  have hT : 0 < T := transitTime_pos_of_outflow D hρ
  rw [backsteppingFeedbackLaw_def, recirculationPoint_charFlow D hρ ⟨hT.le, le_rfl⟩]
  have hsub := intervalIntegral.integral_comp_mul_left
    (fun σ ↦ charFeedbackGain D lam g f σ ρ * v (charFlow D.a σ ρ)) hT.ne' (a := 0) (b := 1)
  rw [mul_zero, mul_one, smul_eq_mul] at hsub
  have hgain_int :
      (∫ σ in (0 : ℝ)..T, charFeedbackGain D lam g f σ ρ * v (charFlow D.a σ ρ)) =
      T * ∫ ybar in (0 : ℝ)..1,
        charFeedbackGain D lam g f (T * ybar) ρ * v (charFlow D.a (T * ybar) ρ) := by
    rw [hsub]; field_simp [hT.ne']
  rw [hgain_int, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun ybar _ ↦ ?_
  simp only [charFeedbackGain_def, T]
  rw [mul_div_cancel_left₀ _ hT.ne']
  have hexp_eq :
      Real.exp (reactionExponent D lam ybar ρ - reactionExponent D lam 1 ρ) =
      Real.exp (-reactionExponent D lam 1 ρ) * Real.exp (reactionExponent D lam ybar ρ) := by
    rw [← Real.exp_add]; congr 1; ring
  have hTT : T * (1 / T) = 1 := by field_simp [hT.ne']
  calc T * ((1 / T) * leafBacksteppingKernel D lam g f ρ (1, ybar) *
            Real.exp (reactionExponent D lam ybar ρ - reactionExponent D lam 1 ρ) *
            v (charFlow D.a (T * ybar) ρ))
      = (T * (1 / T)) * leafBacksteppingKernel D lam g f ρ (1, ybar) *
          (Real.exp (-reactionExponent D lam 1 ρ) * Real.exp (reactionExponent D lam ybar ρ)) *
          v (charFlow D.a (T * ybar) ρ) := by rw [hexp_eq]; ring
    _ = Real.exp (-reactionExponent D lam 1 ρ) *
          (leafBacksteppingKernel D lam g f ρ (1, ybar) *
            (Real.exp (reactionExponent D lam ybar ρ) * v (charFlow D.a (T * ybar) ρ))) := by
        rw [hTT]; ring

/-- **Boundary feedback equivalence (Eq. (42) ↔ Eq. (43) ↔
Eq. (44))**: along any characteristic leaf $\rho \in \Gamma^-$, the physical
boundary condition $u(T(\rho), \rho, t) = U(u \circ \Psi(\cdot, t), \phi(T(\rho); \rho))$ is
equivalent to the normalized backstepping boundary feedback condition
$w(1, \rho, t / T(\rho)) = \mathcal{B}_{k(\cdot,\cdot;\rho)}(w(\cdot, \rho, \cdot))(t / T(\rho))$.
-/
theorem backsteppingFeedbackLaw_iff_normalizedFeedback {D : NonTrappingDomain n}
    {lam g : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {ρ : EuclideanSpace ℝ (Fin n)} (hρ : ρ ∈ outflowBoundary D.Ω D.a) (t : ℝ) :
    u (transitTime D.Ω D.a ρ) ρ t =
      backsteppingFeedbackLaw D lam g f
        (fun y ↦ charRecoveredState D u y t)
        (charFlow D.a (transitTime D.Ω D.a ρ) ρ) ↔
    absorbedCharState D lam u 1 ρ (t / transitTime D.Ω D.a ρ) =
      BacksteppingKernel.backsteppingFeedbackBdry (leafBacksteppingKernel D lam g f ρ)
        (fun s τ ↦ absorbedCharState D lam u s ρ τ) (t / transitTime D.Ω D.a ρ) := by
  set T : ℝ := transitTime D.Ω D.a ρ
  have hT : 0 < T := transitTime_pos_of_outflow D hρ
  have hlaw_eq :
      backsteppingFeedbackLaw D lam g f (fun y ↦ charRecoveredState D u y t)
        (charFlow D.a T ρ) =
      Real.exp (-reactionExponent D lam 1 ρ) *
        BacksteppingKernel.backsteppingFeedbackBdry (leafBacksteppingKernel D lam g f ρ)
          (fun s τ ↦ absorbedCharState D lam u s ρ τ) (t / T) := by
    rw [backsteppingFeedbackLaw_leaf_eq_exp_mul D lam g f _ hρ,
      BacksteppingKernel.backsteppingFeedbackBdry_apply]
    congr 1
    refine intervalIntegral.integral_congr fun ybar hybar ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hybar
    have hrec_u := charTransformedState_charRecoveredState D u hρ (mapsTo_mul_Icc hT hybar) t
    rw [charTransformedState_def] at hrec_u
    simp only [absorbedCharState_def, normalizedCharState_def, T]
    rw [hrec_u, mul_div_cancel₀ _ hT.ne']
  rw [hlaw_eq, absorbedCharState_def, normalizedCharState_def]
  change u T ρ t = Real.exp (-reactionExponent D lam 1 ρ) *
      BacksteppingKernel.backsteppingFeedbackBdry (leafBacksteppingKernel D lam g f ρ)
        (fun s τ ↦ absorbedCharState D lam u s ρ τ) (t / T) ↔
    Real.exp (reactionExponent D lam 1 ρ) * u (T * 1) ρ (T * (t / T)) =
      BacksteppingKernel.backsteppingFeedbackBdry (leafBacksteppingKernel D lam g f ρ)
        (fun s τ ↦ absorbedCharState D lam u s ρ τ) (t / T)
  rw [mul_one, mul_div_cancel₀ _ hT.ne']
  exact ⟨fun h ↦ by rw [h, ← mul_assoc, exp_mul_exp_neg, one_mul],
    fun h ↦ by rw [← h, ← mul_assoc, exp_neg_mul_exp, one_mul]⟩

end BacksteppingKernelAndFeedback

end Papers.arxiv_2605_25217

end
