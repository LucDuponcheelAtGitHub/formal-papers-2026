module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junda Ying, Zhiwei Zeng, Peijie Zhou, Lei
   Zhang, "Dynamic Generalized Gromov-Wasserstein Optimal Transport", arXiv:2609.20008 (v2),
   https://arxiv.org/abs/2609.20008. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2609_20008.StaticAndDynamicOT
public import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Integral
import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Endpoint

/-!
# Dynamic Generalized Gromov–Wasserstein Optimal Transport: Static, Dynamic, and BB Forms

This module formalizes Section 4.1 (Static and Dynamic form of quadratic-form optimal transport)
and Appendix A.1 (proof of the equivalence between static and dynamic QOT and the Benamou–Brenier
lower bound) of Junda Ying, Zhiwei Zeng, Peijie Zhou, and Lei Zhang, *Dynamic Generalized
Gromov-Wasserstein Optimal Transport* (`arXiv:2609.20008v2`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2609.20008».IsTravellingPairCurve`,
  `Papers.«arxiv-2609.20008».pairCurveAction`, `Papers.«arxiv-2609.20008».realPairCurveAction`,
  `Papers.«arxiv-2609.20008».pathAction`, `Papers.«arxiv-2609.20008».realPathAction`,
  `Papers.«arxiv-2609.20008».travellingPairMeasurePath`: travelling pair curves, path action
  functional $\mathcal{A}(z, z')$, and the Dirac measure-path representation solving
  `TauCeti.IsContinuityEquation`.
* `Papers.«arxiv-2609.20008».qotStatic`, `Papers.«arxiv-2609.20008».realQOTStatic`,
  `Papers.«arxiv-2609.20008».IsTravellingPairFamily`, `Papers.«arxiv-2609.20008».qotDynamic`,
  `Papers.«arxiv-2609.20008».IsAdmissibleBBFlow`, `Papers.«arxiv-2609.20008».qotBB`:
  the static form $\mathrm{QOT}_S$, dynamic form $\mathrm{QOT}_D$, and Benamou–Brenier fluid
  dynamics form $\mathrm{QOT}_{BB}$ over narrowly continuous solutions of
  `TauCeti.IsContinuityEquation`.
* `Papers.«arxiv-2609.20008».IsMeasurableLagrangian`,
  `Papers.«arxiv-2609.20008».HasOptimalTravellingPair`,
  `Papers.«arxiv-2609.20008».IsVelocityConvexLagrangian`,
  `Papers.«arxiv-2609.20008».IsVelocityCoerciveLagrangian`,
  `Papers.«arxiv-2609.20008».measurable_pathAction_of_hasOptimalTravellingPair`:
  measurability, optimality, velocity convexity, and velocity coercivity hypotheses for QOT
  Lagrangians.
* `Papers.«arxiv-2609.20008».qotStatic_le_qotDynamic`,
  `Papers.«arxiv-2609.20008».qotStatic_eq_qotDynamic`,
  `Papers.«arxiv-2609.20008».qotBB_le_qotDynamic`,
  `Papers.«arxiv-2609.20008».qotBB_le_qotStatic`,
  `Papers.«arxiv-2609.20008».qotStatic_eq_qotDynamic_and_ge_qotBB`: equivalence of static and
  dynamic QOT and upper bound over the BB-form for velocity-convex, velocity-coercive Lagrangians.

## Source correspondence

* Section 4.1 & Appendix A.1 (`\label{sec:dynamic QOT}`, Equations `\ref{eq:travelling pair}`,
  `\ref{eq:static QOT}`, `\ref{eq:dynamic QOT}`, `\ref{eq:BB QOT}`,
  Theorem 4.1 `\label{thm:static dynamic equivalence}`) ↔
  `pathAction`, `qotStatic`, `qotDynamic`, `qotBB`, `qotStatic_eq_qotDynamic`,
  `qotBB_le_qotDynamic`, `qotStatic_eq_qotDynamic_and_ge_qotBB`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Papers.arxiv_2609_20008

/-! ### Section 4.1 & Appendix A.1: Path Action, Static QOT, Dynamic QOT, and BB-Form -/

section DynamicQOT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A pair of `C¹` trajectories `(x, y)` on `ℝ → E` is a **travelling pair curve** for the
endpoint pairs `z = (x₀, x₁)` and `z' = (y₀, y₁)` if `x 0 = x₀`, `x 1 = x₁`, `y 0 = y₀`, and
`y 1 = y₁`. -/
@[expose]
def IsTravellingPairCurve (z z' : E × E) (x y : ℝ → E) : Prop :=
  ContDiff ℝ 1 x ∧ ContDiff ℝ 1 y ∧ x 0 = z.1 ∧ x 1 = z.2 ∧ y 0 = z'.1 ∧ y 1 = z'.2

@[grind =]
theorem isTravellingPairCurve_iff (z z' : E × E) (x y : ℝ → E) :
    IsTravellingPairCurve z z' x y ↔
      ContDiff ℝ 1 x ∧ ContDiff ℝ 1 y ∧ x 0 = z.1 ∧ x 1 = z.2 ∧ y 0 = z'.1 ∧ y 1 = z'.2 :=
  Iff.rfl

/-- Pairs of travelling Dirac segments always form a valid `IsTravellingPairCurve`. -/
theorem isTravellingPairCurve_travellingDirac (z z' : E × E) :
    IsTravellingPairCurve z z' (travellingDirac z.1 z.2) (travellingDirac z'.1 z'.2) :=
  ⟨contDiff_travellingDirac z.1 z.2, contDiff_travellingDirac z'.1 z'.2,
    travellingDirac_zero z.1 z.2, travellingDirac_one z.1 z.2,
    travellingDirac_zero z'.1 z'.2, travellingDirac_one z'.1 z'.2⟩

/-- The `ℝ≥0∞`-valued action of a pair curve `(x, y)` under `L : ℝ → E → E → E → E → ℝ≥0∞`. -/
@[expose]
def pairCurveAction (L : ℝ → E → E → E → E → ℝ≥0∞) (x y : ℝ → E) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ioo (0 : ℝ) 1, L t (x t) (y t) (deriv x t) (deriv y t)

@[grind =]
theorem pairCurveAction_def (L : ℝ → E → E → E → E → ℝ≥0∞) (x y : ℝ → E) :
    pairCurveAction L x y =
      ∫⁻ t in Set.Ioo (0 : ℝ) 1, L t (x t) (y t) (deriv x t) (deriv y t) := rfl

/-- The real-valued Bochner action of a pair curve `(x, y)` under `L : ℝ → E → E → E → E → ℝ`. -/
@[expose]
def realPairCurveAction (L : ℝ → E → E → E → E → ℝ) (x y : ℝ → E) : ℝ :=
  ∫ t in (0 : ℝ)..1, L t (x t) (y t) (deriv x t) (deriv y t)

@[grind =]
theorem realPairCurveAction_def (L : ℝ → E → E → E → E → ℝ) (x y : ℝ → E) :
    realPairCurveAction L x y =
      ∫ t in (0 : ℝ)..1, L t (x t) (y t) (deriv x t) (deriv y t) := rfl

/-- The path action $\mathcal{A}(z, z')$, defined as the infimum of `pairCurveAction L x y` over
all travelling pair curves connecting `z = (x₀, x₁)` and `z' = (y₀, y₁)`. -/
@[expose]
def pathAction (L : ℝ → E → E → E → E → ℝ≥0∞) (z z' : E × E) : ℝ≥0∞ :=
  ⨅ (x : ℝ → E) (y : ℝ → E) (_ : IsTravellingPairCurve z z' x y), pairCurveAction L x y

@[grind =]
theorem pathAction_def (L : ℝ → E → E → E → E → ℝ≥0∞) (z z' : E × E) :
    pathAction L z z' =
      ⨅ (x : ℝ → E) (y : ℝ → E) (_ : IsTravellingPairCurve z z' x y), pairCurveAction L x y :=
  rfl

/-- Every travelling pair curve bounds `pathAction L z z'` from above by its `pairCurveAction`. -/
theorem pathAction_le_pairCurveAction {L : ℝ → E → E → E → E → ℝ≥0∞} {z z' : E × E}
    {x y : ℝ → E} (h : IsTravellingPairCurve z z' x y) :
    pathAction L z z' ≤ pairCurveAction L x y := iInf₂_le x y |>.trans (iInf_le _ h)

/-- A lower bound valid for every travelling pair curve bounds `pathAction L z z'` from below. -/
theorem le_pathAction {L : ℝ → E → E → E → E → ℝ≥0∞} {z z' : E × E} {a : ℝ≥0∞}
    (h : ∀ x y, IsTravellingPairCurve z z' x y → a ≤ pairCurveAction L x y) :
    a ≤ pathAction L z z' := le_iInf₂ fun x y ↦ le_iInf (h x y)

/-- The real-valued path action $\mathcal{A}(z, z')$ for a real Lagrangian `L`. -/
@[expose]
def realPathAction (L : ℝ → E → E → E → E → ℝ) (z z' : E × E) : ℝ :=
  sInf ((fun p : (ℝ → E) × (ℝ → E) ↦ realPairCurveAction L p.1 p.2) ''
    {p | IsTravellingPairCurve z z' p.1 p.2})

@[grind =]
theorem realPathAction_def (L : ℝ → E → E → E → E → ℝ) (z z' : E × E) :
    realPathAction L z z' =
      sInf ((fun p : (ℝ → E) × (ℝ → E) ↦ realPairCurveAction L p.1 p.2) ''
        {p | IsTravellingPairCurve z z' p.1 p.2}) := rfl

/-- Every travelling pair curve bounds `realPathAction L z z'` from above when bounded below. -/
theorem realPathAction_le_of_isTravellingPairCurve {L : ℝ → E → E → E → E → ℝ}
    {z z' : E × E} {x y : ℝ → E} (h : IsTravellingPairCurve z z' x y)
    (hbdd : BddBelow ((fun p : (ℝ → E) × (ℝ → E) ↦ realPairCurveAction L p.1 p.2) ''
      {p | IsTravellingPairCurve z z' p.1 p.2})) :
    realPathAction L z z' ≤ realPairCurveAction L x y := csInf_le hbdd ⟨(x, y), h, rfl⟩

/-! ### Conditional Travelling Pair Measure Path -/

variable [MeasurableSpace E]

/-- The conditional Dirac measure path $\pi_t(\cdot \mid z, z') = \delta_{(x_t, y_t)}$ on `E × E`
associated to a travelling pair `(x, y)`. -/
def travellingPairMeasurePath (x y : ℝ → E) (t : ℝ) : Measure (E × E) := Measure.dirac (x t, y t)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[grind =]
theorem travellingPairMeasurePath_def (x y : ℝ → E) (t : ℝ) :
    travellingPairMeasurePath x y t = Measure.dirac (x t, y t) := (rfl)

/-- At `t = 0`, the travelling pair measure path satisfies $\pi_0 = \delta_{(x_0, y_0)}$. -/
theorem travellingPairMeasurePath_zero {z z' : E × E} {x y : ℝ → E}
    (h : IsTravellingPairCurve z z' x y) :
    travellingPairMeasurePath x y 0 = Measure.dirac (z.1, z'.1) := by
  rw [travellingPairMeasurePath_def, h.2.2.1, h.2.2.2.2.1]

/-- At `t = 1`, the travelling pair measure path satisfies $\pi_1 = \delta_{(x_1, y_1)}$. -/
theorem travellingPairMeasurePath_one {z z' : E × E} {x y : ℝ → E}
    (h : IsTravellingPairCurve z z' x y) :
    travellingPairMeasurePath x y 1 = Measure.dirac (z.2, z'.2) := by
  rw [travellingPairMeasurePath_def, h.2.2.2.1, h.2.2.2.2.2]

/-- Integrating the Lagrangian against `travellingPairMeasurePath x y t` along a velocity pair
`(u₁, u₂)` agreeing with `(deriv x t, deriv y t)` at `(x t, y t)` reproduces
`pairCurveAction L x y`. -/
theorem lintegral_travellingPairMeasurePath_eq_pairCurveAction [MeasurableSingletonClass E]
    (L : ℝ → E → E → E → E → ℝ≥0∞) (x y : ℝ → E) (u₁ u₂ : ℝ → E × E → E)
    (hu : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      u₁ t (x t, y t) = deriv x t ∧ u₂ t (x t, y t) = deriv y t) :
    (∫⁻ t in Set.Ioo (0 : ℝ) 1,
        ∫⁻ p, L t p.1 p.2 (u₁ t p) (u₂ t p) ∂(travellingPairMeasurePath x y t)) =
      pairCurveAction L x y := by
  rw [pairCurveAction_def]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  rw [travellingPairMeasurePath_def, lintegral_dirac, (hu t ht).1, (hu t ht).2]

/-- The conditional Dirac measure path `travellingPairMeasurePath x y` solves the two-particle
continuity equation on `(0, 1)` for any jointly measurable conditional velocity pair `(u₁, u₂)`
matching `(deriv x t, deriv y t)` along `(x t, y t)`. -/
theorem isContinuityEquation_travellingPairMeasurePath [FiniteDimensional ℝ E] [BorelSpace E]
    {z z' : E × E} {x y : ℝ → E} (h : IsTravellingPairCurve z z' x y)
    {u₁ u₂ : ℝ → E × E → E} (hu₁ : Measurable (Function.uncurry u₁))
    (hu₂ : Measurable (Function.uncurry u₂))
    (hu : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      u₁ t (x t, y t) = deriv x t ∧ u₂ t (x t, y t) = deriv y t) :
    TauCeti.IsContinuityEquation (travellingPairMeasurePath x y)
      (fun t p ↦ (u₁ t p, u₂ t p)) 0 1 := by
  have hxy : ContDiff ℝ 1 (fun t ↦ (x t, y t)) := h.1.prodMk h.2.1
  refine TauCeti.isContinuityEquation_dirac hxy.continuous.measurable
    hxy.contDiffOn.absolutelyContinuousOnInterval (hu₁.prodMk hu₂)
    (ae_of_all _ fun t ht ↦ ?_)
  rw [(hu t ht).1, (hu t ht).2]
  exact ((h.1.differentiable one_ne_zero t).hasDerivAt).prodMk
    ((h.2.1.differentiable one_ne_zero t).hasDerivAt)

/-! ### Static QOT, Dynamic QOT, and BB-Form Definitions -/

/-- `EReal`-valued static QOT functional `realQOTStatic A μ₀ μ₁` for a pairwise path action
`A : (E × E) → (E × E) → ℝ`, used by downstream tractable-Lagrangian specializations. -/
def realQOTStatic (A : (E × E) → (E × E) → ℝ) (μ₀ μ₁ : Measure E) : EReal :=
  realGeneralStaticQOT (fun x₀ x₁ y₀ y₁ ↦ A (x₀, x₁) (y₀, y₁)) μ₀ μ₁

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[grind =]
theorem realQOTStatic_def (A : (E × E) → (E × E) → ℝ) (μ₀ μ₁ : Measure E) :
    realQOTStatic A μ₀ μ₁ =
      realGeneralStaticQOT (fun x₀ x₁ y₀ y₁ ↦ A (x₀, x₁) (y₀, y₁)) μ₀ μ₁ := (rfl)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Every `SFinite` coupling `γ` with `γ.prod γ`-integrable cost `A` bounds
`realQOTStatic A μ₀ μ₁` from above. -/
theorem realQOTStatic_le_of_isCoupling {A : (E × E) → (E × E) → ℝ} {μ₀ μ₁ : Measure E}
    {γ : Measure (E × E)} (hγ : TauCeti.IsCoupling γ μ₀ μ₁) [SFinite γ]
    (hint : Integrable (fun q : (E × E) × (E × E) ↦ A q.1 q.2) (γ.prod γ)) :
    realQOTStatic A μ₀ μ₁ ≤ ((∫ q, A q.1 q.2 ∂(γ.prod γ) : ℝ) : EReal) :=
  realGeneralStaticQOT_le_of_isCoupling (C := fun x₀ x₁ y₀ y₁ ↦ A (x₀, x₁) (y₀, y₁)) hγ hint

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A lower bound valid for every `SFinite` coupling with `γ.prod γ`-integrable cost `A` bounds
`realQOTStatic A μ₀ μ₁` from below. -/
theorem le_realQOTStatic {A : (E × E) → (E × E) → ℝ} {μ₀ μ₁ : Measure E} {a : EReal}
    (h : ∀ γ, TauCeti.IsCoupling γ μ₀ μ₁ → SFinite γ →
      Integrable (fun q : (E × E) × (E × E) ↦ A q.1 q.2) (γ.prod γ) →
      a ≤ ((∫ q, A q.1 q.2 ∂(γ.prod γ) : ℝ) : EReal)) :
    a ≤ realQOTStatic A μ₀ μ₁ :=
  le_realGeneralStaticQOT (C := fun x₀ x₁ y₀ y₁ ↦ A (x₀, x₁) (y₀, y₁)) h

/-- **Static QOT** ($\mathrm{QOT}_S(\mu_0, \mu_1)$): the infimum over couplings `γ ∈ Π(μ₀, μ₁)` of
`∫⁻ q, pathAction L q.1 q.2 ∂(γ.prod γ)`. -/
@[expose]
def qotStatic (L : ℝ → E → E → E → E → ℝ≥0∞) (μ₀ μ₁ : Measure E) : ℝ≥0∞ :=
  ⨅ (γ : Measure (E × E)) (_ : TauCeti.IsCoupling γ μ₀ μ₁),
    ∫⁻ q : (E × E) × (E × E), pathAction L q.1 q.2 ∂(γ.prod γ)

@[grind =]
theorem qotStatic_def (L : ℝ → E → E → E → E → ℝ≥0∞) (μ₀ μ₁ : Measure E) :
    qotStatic L μ₀ μ₁ =
      ⨅ (γ : Measure (E × E)) (_ : TauCeti.IsCoupling γ μ₀ μ₁),
        ∫⁻ q : (E × E) × (E × E), pathAction L q.1 q.2 ∂(γ.prod γ) := rfl

/-- `qotStatic` is `generalStaticQOT` with cost `(x₀, x₁, y₀, y₁) ↦ pathAction L (x₀, x₁)
(y₀, y₁)`. -/
theorem qotStatic_eq_generalStaticQOT (L : ℝ → E → E → E → E → ℝ≥0∞) (μ₀ μ₁ : Measure E) :
    qotStatic L μ₀ μ₁ =
      generalStaticQOT (fun x₀ x₁ y₀ y₁ ↦ pathAction L (x₀, x₁) (y₀, y₁)) μ₀ μ₁ := (rfl)

/-- Every coupling `γ` bounds `qotStatic L μ₀ μ₁` from above. -/
theorem qotStatic_le {L : ℝ → E → E → E → E → ℝ≥0∞} {μ₀ μ₁ : Measure E}
    {γ : Measure (E × E)} (hγ : TauCeti.IsCoupling γ μ₀ μ₁) :
    qotStatic L μ₀ μ₁ ≤ ∫⁻ q : (E × E) × (E × E), pathAction L q.1 q.2 ∂(γ.prod γ) :=
  iInf₂_le γ hγ

/-- A lower bound valid for every coupling bounds `qotStatic L μ₀ μ₁` from below. -/
theorem le_qotStatic {L : ℝ → E → E → E → E → ℝ≥0∞} {μ₀ μ₁ : Measure E} {a : ℝ≥0∞}
    (h : ∀ γ, TauCeti.IsCoupling γ μ₀ μ₁ →
      a ≤ ∫⁻ q : (E × E) × (E × E), pathAction L q.1 q.2 ∂(γ.prod γ)) :
    a ≤ qotStatic L μ₀ μ₁ := le_iInf₂ h

/-- A jointly measurable family of travelling pair curves `(x, y)` indexed by endpoint pairs
`q = (z, z') ∈ (E × E) × (E × E)`. -/
@[expose]
def IsTravellingPairFamily (x y : (E × E) × (E × E) → ℝ → E) : Prop :=
  Measurable (Function.uncurry x) ∧ Measurable (Function.uncurry y) ∧
    ∀ q, IsTravellingPairCurve q.1 q.2 (x q) (y q)

@[grind =]
theorem isTravellingPairFamily_iff (x y : (E × E) × (E × E) → ℝ → E) :
    IsTravellingPairFamily x y ↔
      Measurable (Function.uncurry x) ∧ Measurable (Function.uncurry y) ∧
        ∀ q, IsTravellingPairCurve q.1 q.2 (x q) (y q) := Iff.rfl

/-- The canonical linear travelling-Dirac pair family
`q ↦ (travellingDirac q.1.1 q.1.2, travellingDirac q.2.1 q.2.2)` is an `IsTravellingPairFamily`. -/
theorem isTravellingPairFamily_travellingDirac [BorelSpace E] [SecondCountableTopology E] :
    IsTravellingPairFamily
      (fun q : (E × E) × (E × E) ↦ travellingDirac q.1.1 q.1.2)
      (fun q : (E × E) × (E × E) ↦ travellingDirac q.2.1 q.2.2) := by
  refine ⟨?_, ?_, fun q ↦ isTravellingPairCurve_travellingDirac q.1 q.2⟩
  · exact Continuous.measurable (by
      change Continuous fun p : ((E × E) × (E × E)) × ℝ ↦
        (1 - p.2) • p.1.1.1 + p.2 • p.1.1.2
      fun_prop)
  · exact Continuous.measurable (by
      change Continuous fun p : ((E × E) × (E × E)) × ℝ ↦
        (1 - p.2) • p.1.2.1 + p.2 • p.1.2.2
      fun_prop)

/-- **Dynamic QOT** ($\mathrm{QOT}_D(\mu_0, \mu_1)$): the infimum over all couplings
`γ ∈ Π(μ₀, μ₁)` and all measurable travelling pair families `(x, y)` of the integrated Lagrangian
action over `(0, 1)` and `γ.prod γ`. -/
def qotDynamic (L : ℝ → E → E → E → E → ℝ≥0∞) (μ₀ μ₁ : Measure E) : ℝ≥0∞ :=
  ⨅ (γ : Measure (E × E)) (_ : TauCeti.IsCoupling γ μ₀ μ₁)
    (x : (E × E) × (E × E) → ℝ → E) (y : (E × E) × (E × E) → ℝ → E)
    (_ : IsTravellingPairFamily x y),
    ∫⁻ t in Set.Ioo (0 : ℝ) 1,
      ∫⁻ q, L t (x q t) (y q t) (deriv (x q) t) (deriv (y q) t) ∂(γ.prod γ)

@[grind =]
theorem qotDynamic_def (L : ℝ → E → E → E → E → ℝ≥0∞) (μ₀ μ₁ : Measure E) :
    qotDynamic L μ₀ μ₁ =
      ⨅ (γ : Measure (E × E)) (_ : TauCeti.IsCoupling γ μ₀ μ₁)
        (x : (E × E) × (E × E) → ℝ → E) (y : (E × E) × (E × E) → ℝ → E)
        (_ : IsTravellingPairFamily x y),
        ∫⁻ t in Set.Ioo (0 : ℝ) 1,
          ∫⁻ q, L t (x q t) (y q t) (deriv (x q) t) (deriv (y q) t) ∂(γ.prod γ) := (rfl)

/-- Every coupling `γ` and travelling pair family `(x, y)` bounds `qotDynamic L μ₀ μ₁` above. -/
theorem qotDynamic_le {L : ℝ → E → E → E → E → ℝ≥0∞} {μ₀ μ₁ : Measure E}
    {γ : Measure (E × E)} (hγ : TauCeti.IsCoupling γ μ₀ μ₁)
    {x y : (E × E) × (E × E) → ℝ → E} (hxy : IsTravellingPairFamily x y) :
    qotDynamic L μ₀ μ₁ ≤
      ∫⁻ t in Set.Ioo (0 : ℝ) 1,
        ∫⁻ q, L t (x q t) (y q t) (deriv (x q) t) (deriv (y q) t) ∂(γ.prod γ) :=
  iInf₂_le γ hγ |>.trans (iInf₂_le x y |>.trans (iInf_le _ hxy))

/-- A lower bound valid for every coupling and travelling pair family bounds `qotDynamic L μ₀ μ₁`
from below. -/
theorem le_qotDynamic {L : ℝ → E → E → E → E → ℝ≥0∞} {μ₀ μ₁ : Measure E} {a : ℝ≥0∞}
    (h : ∀ γ, TauCeti.IsCoupling γ μ₀ μ₁ → ∀ x y, IsTravellingPairFamily x y →
      a ≤ ∫⁻ t in Set.Ioo (0 : ℝ) 1,
        ∫⁻ q, L t (x q t) (y q t) (deriv (x q) t) (deriv (y q) t) ∂(γ.prod γ)) :
    a ≤ qotDynamic L μ₀ μ₁ :=
  le_iInf₂ fun γ hγ ↦ le_iInf₂ fun x y ↦ le_iInf (h γ hγ x y)

/-- The regular conditional velocity distribution kernel of a travelling pair family `(x, y)` under
a finite two-particle plan `P` on `(0, 1) × ((E × E) × (E × E))`. -/
@[expose]
def conditionalVelocityKernel [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (P : Measure ((E × E) × (E × E))) [IsFiniteMeasure P]
    (x y : (E × E) × (E × E) → ℝ → E) : Kernel (ℝ × (E × E)) (E × E) :=
  ProbabilityTheory.condDistrib
    (fun r : ℝ × ((E × E) × (E × E)) ↦ (deriv (x r.2) r.1, deriv (y r.2) r.1))
    (fun r : ℝ × ((E × E) × (E × E)) ↦ (r.1, (x r.2 r.1, y r.2 r.1)))
    ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod P)

instance instIsMarkovKernelConditionalVelocityKernel [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E] (P : Measure ((E × E) × (E × E))) [IsFiniteMeasure P]
    (x y : (E × E) × (E × E) → ℝ → E) :
    IsMarkovKernel (conditionalVelocityKernel P x y) := by
  unfold conditionalVelocityKernel
  infer_instance

/-- An admissible two-particle Benamou–Brenier flow `(π, u₁, u₂)` connecting `μ₀ ⊗ μ₀` at `t = 0`
to `μ₁ ⊗ μ₁` at `t = 1`: `(π, (u₁, u₂))` solves the distributional two-particle continuity
equation `TauCeti.IsContinuityEquation` on `(0, 1)`, is narrowly continuous as a curve of finite
measures on `[0, 1]`, and matches the product boundary laws. -/
structure IsAdmissibleBBFlow [FiniteDimensional ℝ E] [BorelSpace E]
    (μ₀ μ₁ : Measure E) (π : ℝ → Measure (E × E)) (u₁ u₂ : ℝ → E × E → E) : Prop where
  /-- The two-particle flow `(π, (u₁, u₂))` solves the continuity equation on `(0, 1)`. -/
  continuity_eq : TauCeti.IsContinuityEquation π (fun t p ↦ (u₁ t p, u₂ t p)) 0 1
  /-- The flow is narrowly continuous on `[0, 1]` as a curve of finite measures on `E × E`. -/
  narrow_continuous : ∃ ν : ℝ → FiniteMeasure (E × E),
    ContinuousOn ν (Set.Icc 0 1) ∧ ∀ t ∈ Set.Icc 0 1, (ν t : Measure (E × E)) = π t
  /-- Initial boundary condition $\pi_0 = \mu_0 \otimes \mu_0$. -/
  init_eq : π 0 = μ₀.prod μ₀
  /-- Terminal boundary condition $\pi_1 = \mu_1 \otimes \mu_1$. -/
  term_eq : π 1 = μ₁.prod μ₁

section IsAdmissibleBBFlowAPI

variable [FiniteDimensional ℝ E] [BorelSpace E]

/-- Measurability of the flow slices `t ↦ π t` of an admissible BB flow. -/
theorem IsAdmissibleBBFlow.measurable_flow {μ₀ μ₁ : Measure E} {π : ℝ → Measure (E × E)}
    {u₁ u₂ : ℝ → E × E → E} (h : IsAdmissibleBBFlow μ₀ μ₁ π u₁ u₂) : Measurable π :=
  h.continuity_eq.measurable

/-- Joint measurability of the paired velocity field `(t, p) ↦ (u₁ t p, u₂ t p)`. -/
theorem IsAdmissibleBBFlow.measurable_velocity {μ₀ μ₁ : Measure E} {π : ℝ → Measure (E × E)}
    {u₁ u₂ : ℝ → E × E → E} (h : IsAdmissibleBBFlow μ₀ μ₁ π u₁ u₂) :
    Measurable (Function.uncurry fun t p ↦ (u₁ t p, u₂ t p)) :=
  h.continuity_eq.measurable_velocity

/-- Joint measurability of the first velocity component `u₁`. -/
theorem IsAdmissibleBBFlow.measurable_u₁ {μ₀ μ₁ : Measure E} {π : ℝ → Measure (E × E)}
    {u₁ u₂ : ℝ → E × E → E} (h : IsAdmissibleBBFlow μ₀ μ₁ π u₁ u₂) :
    Measurable (Function.uncurry u₁) :=
  measurable_fst.comp h.continuity_eq.measurable_velocity

/-- Joint measurability of the second velocity component `u₂`. -/
theorem IsAdmissibleBBFlow.measurable_u₂ {μ₀ μ₁ : Measure E} {π : ℝ → Measure (E × E)}
    {u₁ u₂ : ℝ → E × E → E} (h : IsAdmissibleBBFlow μ₀ μ₁ π u₁ u₂) :
    Measurable (Function.uncurry u₂) :=
  measurable_snd.comp h.continuity_eq.measurable_velocity

/-- Every time slice `π t` (`t ∈ [0, 1]`) of an admissible BB flow is a finite measure. -/
theorem IsAdmissibleBBFlow.isFiniteMeasure_of_mem_Icc {μ₀ μ₁ : Measure E}
    {π : ℝ → Measure (E × E)} {u₁ u₂ : ℝ → E × E → E} (h : IsAdmissibleBBFlow μ₀ μ₁ π u₁ u₂)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : IsFiniteMeasure (π t) := by
  obtain ⟨ν, -, hν_eq⟩ := h.narrow_continuous
  rw [← hν_eq t ht]
  infer_instance

/-- Total mass of an admissible BB flow is conserved along `[0, 1]`. -/
theorem IsAdmissibleBBFlow.measure_univ_eq_of_mem_Icc {μ₀ μ₁ : Measure E}
    {π : ℝ → Measure (E × E)} {u₁ u₂ : ℝ → E × E → E} (h : IsAdmissibleBBFlow μ₀ μ₁ π u₁ u₂)
    {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    π t Set.univ = π s Set.univ := by
  obtain ⟨ν, hcont, hν_eq⟩ := h.narrow_continuous
  classical
  let ν' : ℝ → FiniteMeasure (E × E) :=
    fun r ↦ if r ∈ Set.Icc (0 : ℝ) 1 then ν r else 0
  have hν'_eq : ∀ r ∈ Set.Icc (0 : ℝ) 1, (ν' r : Measure (E × E)) = π r := fun r hr ↦ by
    simp only [ν', hr, ↓reduceIte, hν_eq r hr]
  have hcont' : ContinuousOn ν' (Set.Icc (0 : ℝ) 1) :=
    hcont.congr fun r hr ↦ by simp only [ν', hr, ↓reduceIte]
  have hmeas' : Measurable fun r ↦ (ν' r : Measure (E × E)) := by
    have hpw : (fun r ↦ (ν' r : Measure (E × E))) = (Set.Icc (0 : ℝ) 1).piecewise π 0 := by
      ext1 r
      by_cases hr : r ∈ Set.Icc (0 : ℝ) 1
      · simp [Set.piecewise_eq_of_mem, hr, hν'_eq r hr]
      · rw [Set.piecewise_eq_of_notMem _ _ _ hr, Pi.zero_apply]
        dsimp only [ν']
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr), FiniteMeasure.toMeasure_zero]
    rw [hpw]
    exact h.continuity_eq.measurable.piecewise measurableSet_Icc measurable_const
  have hce' : TauCeti.IsContinuityEquation (fun r ↦ (ν' r : Measure (E × E)))
      (fun r p ↦ (u₁ r p, u₂ r p)) 0 1 := by
    refine ⟨hmeas', h.continuity_eq.measurable_velocity, ?_, ?_, ?_⟩
    · have hcon :
          (∫⁻ r in Set.Ioo (0 : ℝ) 1, (ν' r : Measure (E × E)) Set.univ) =
            ∫⁻ r in Set.Ioo (0 : ℝ) 1, π r Set.univ :=
        setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by
          rw [hν'_eq r (Set.Ioo_subset_Icc_self hr)]
      rw [hcon]
      exact h.continuity_eq.lintegral_measure_univ_lt_top
    · have hcon :
          (∫⁻ r in Set.Ioo (0 : ℝ) 1,
              ∫⁻ p, ‖(u₁ r p, u₂ r p)‖ₑ ∂(ν' r : Measure (E × E))) =
            ∫⁻ r in Set.Ioo (0 : ℝ) 1, ∫⁻ p, ‖(u₁ r p, u₂ r p)‖ₑ ∂(π r) :=
        setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by
          rw [hν'_eq r (Set.Ioo_subset_Icc_self hr)]
      rw [hcon]
      exact h.continuity_eq.lintegral_lintegral_enorm_lt_top
    · intro φ hφ hφc hφs
      have hcon :
          (∫ r in Set.Ioo (0 : ℝ) 1,
              ∫ p, fderiv ℝ φ (r, p) (1, (u₁ r p, u₂ r p)) ∂(ν' r : Measure (E × E))) =
            ∫ r in Set.Ioo (0 : ℝ) 1, ∫ p, fderiv ℝ φ (r, p) (1, (u₁ r p, u₂ r p)) ∂(π r) :=
        setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by
          rw [hν'_eq r (Set.Ioo_subset_Icc_self hr)]
      rw [hcon]
      exact h.continuity_eq.integral_integral_fderiv_eq_zero hφ hφc hφs
  rw [← hν'_eq t ht, ← hν'_eq s hs]
  exact hce'.measure_univ_eq hcont' hs ht

end IsAdmissibleBBFlowAPI

/-- **BB-form of QOT** ($\mathrm{QOT}_{BB}(\mu_0, \mu_1)$): the infimum of the two-particle
population action over all admissible BB flows `(π, u₁, u₂)`. -/
def qotBB [FiniteDimensional ℝ E] [BorelSpace E]
    (L : ℝ → E → E → E → E → ℝ≥0∞) (μ₀ μ₁ : Measure E) : ℝ≥0∞ :=
  ⨅ (π : ℝ → Measure (E × E)) (u₁ : ℝ → E × E → E) (u₂ : ℝ → E × E → E)
    (_ : IsAdmissibleBBFlow μ₀ μ₁ π u₁ u₂),
    ∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ p, L t p.1 p.2 (u₁ t p) (u₂ t p) ∂(π t)

@[grind =]
theorem qotBB_def [FiniteDimensional ℝ E] [BorelSpace E]
    (L : ℝ → E → E → E → E → ℝ≥0∞) (μ₀ μ₁ : Measure E) :
    qotBB L μ₀ μ₁ =
      ⨅ (π : ℝ → Measure (E × E)) (u₁ : ℝ → E × E → E) (u₂ : ℝ → E × E → E)
        (_ : IsAdmissibleBBFlow μ₀ μ₁ π u₁ u₂),
        ∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ p, L t p.1 p.2 (u₁ t p) (u₂ t p) ∂(π t) := (rfl)

/-- Every admissible BB flow `(π, u₁, u₂)` bounds `qotBB L μ₀ μ₁` from above. -/
theorem qotBB_le [FiniteDimensional ℝ E] [BorelSpace E]
    {L : ℝ → E → E → E → E → ℝ≥0∞} {μ₀ μ₁ : Measure E}
    {π : ℝ → Measure (E × E)} {u₁ u₂ : ℝ → E × E → E}
    (h : IsAdmissibleBBFlow μ₀ μ₁ π u₁ u₂) :
    qotBB L μ₀ μ₁ ≤
      ∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ p, L t p.1 p.2 (u₁ t p) (u₂ t p) ∂(π t) :=
  iInf₂_le π u₁ |>.trans (iInf₂_le u₂ h)

/-- A lower bound valid for every admissible BB flow bounds `qotBB L μ₀ μ₁` from below. -/
theorem le_qotBB [FiniteDimensional ℝ E] [BorelSpace E]
    {L : ℝ → E → E → E → E → ℝ≥0∞} {μ₀ μ₁ : Measure E} {a : ℝ≥0∞}
    (h : ∀ π u₁ u₂, IsAdmissibleBBFlow μ₀ μ₁ π u₁ u₂ →
      a ≤ ∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ p, L t p.1 p.2 (u₁ t p) (u₂ t p) ∂(π t)) :
    a ≤ qotBB L μ₀ μ₁ :=
  le_iInf₂ fun π u₁ ↦ le_iInf₂ (h π u₁)

/-! ### Equivalence of Static and Dynamic QOT and Lower Bound by BB-Form -/

section Theorem41

variable [BorelSpace E] [SecondCountableTopology E]

/-- For a family of `C¹` curves `x : Ω → ℝ → E` that is jointly measurable, the time-derivative map
`(q, t) ↦ deriv (x q) t` is jointly measurable as the pointwise limit of difference quotients. -/
private lemma measurable_uncurry_deriv_of_contDiff {Ω : Type*} [MeasurableSpace Ω]
    {x : Ω → ℝ → E} (hx : Measurable (Function.uncurry x))
    (hxc : ∀ q, ContDiff ℝ 1 (x q)) :
    Measurable (Function.uncurry fun q : Ω ↦ deriv (x q)) := by
  let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let F : ℕ → Ω × ℝ → E := fun n p ↦ (δ n)⁻¹ • (x p.1 (p.2 + δ n) - x p.1 p.2)
  have hFm (n : ℕ) : Measurable (F n) := by
    have h1 : Measurable fun p : Ω × ℝ ↦ x p.1 (p.2 + δ n) :=
      hx.comp (measurable_fst.prodMk (measurable_snd.add measurable_const))
    exact (h1.sub hx).const_smul (δ n)⁻¹
  have hFlim (p : Ω × ℝ) :
      Tendsto (fun n ↦ F n p) atTop (𝓝 (deriv (x p.1) p.2)) := by
    have hd : HasDerivAt (x p.1) (deriv (x p.1) p.2) p.2 :=
      ((hxc p.1).differentiable one_ne_zero p.2).hasDerivAt
    have hsl : Tendsto (fun h : ℝ ↦ h⁻¹ • (x p.1 (p.2 + h) - x p.1 p.2))
        (𝓝[≠] 0) (𝓝 (deriv (x p.1) p.2)) := by
      simpa [slope_def_module] using hd.tendsto_slope_zero
    have hδ : Tendsto δ atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        tendsto_one_div_add_atTop_nhds_zero_nat
        (.of_forall fun n ↦ one_div_ne_zero (by positivity : (n : ℝ) + 1 ≠ 0))
    exact hsl.comp hδ
  exact measurable_of_tendsto_metrizable hFm (tendsto_pi_nhds.mpr hFlim)

/-- A Lagrangian `L` is **jointly measurable** on `ℝ × E × E × E × E`. -/
@[expose]
def IsMeasurableLagrangian (L : ℝ → E → E → E → E → ℝ≥0∞) : Prop :=
  Measurable fun w : ℝ × E × E × E × E ↦ L w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] in
@[grind =]
theorem isMeasurableLagrangian_iff (L : ℝ → E → E → E → E → ℝ≥0∞) :
    IsMeasurableLagrangian L ↔
      Measurable fun w : ℝ × E × E × E × E ↦ L w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2 :=
  Iff.rfl

/-- A Lagrangian `L` admits an **optimal travelling pair family** if there exists a measurable
travelling pair family `(x, y)` attaining `pathAction L q.1 q.2` at every endpoint pair `q`. -/
@[expose]
def HasOptimalTravellingPair (L : ℝ → E → E → E → E → ℝ≥0∞) : Prop :=
  ∃ x y : (E × E) × (E × E) → ℝ → E,
    IsTravellingPairFamily x y ∧ ∀ q, pairCurveAction L (x q) (y q) = pathAction L q.1 q.2

omit [BorelSpace E] [SecondCountableTopology E] in
@[grind =]
theorem hasOptimalTravellingPair_iff (L : ℝ → E → E → E → E → ℝ≥0∞) :
    HasOptimalTravellingPair L ↔
      ∃ x y : (E × E) × (E × E) → ℝ → E,
        IsTravellingPairFamily x y ∧
          ∀ q, pairCurveAction L (x q) (y q) = pathAction L q.1 q.2 :=
  Iff.rfl

/-- For any jointly measurable Lagrangian `L` and any travelling pair family `(x, y)`, the dynamic
integrand `(t, q) ↦ L t (x q t) (y q t) (deriv (x q) t) (deriv (y q) t)` is jointly measurable. -/
private lemma measurable_dynamic_integrand {L : ℝ → E → E → E → E → ℝ≥0∞}
    (hL : IsMeasurableLagrangian L) {x y : (E × E) × (E × E) → ℝ → E}
    (hxy : IsTravellingPairFamily x y) :
    Measurable fun r : ℝ × ((E × E) × (E × E)) ↦
      L r.1 (x r.2 r.1) (y r.2 r.1) (deriv (x r.2) r.1) (deriv (y r.2) r.1) := by
  have hx' : Measurable fun r : ℝ × ((E × E) × (E × E)) ↦ x r.2 r.1 :=
    hxy.1.comp measurable_swap
  have hy' : Measurable fun r : ℝ × ((E × E) × (E × E)) ↦ y r.2 r.1 :=
    hxy.2.1.comp measurable_swap
  have hdx : Measurable fun r : ℝ × ((E × E) × (E × E)) ↦ deriv (x r.2) r.1 :=
    (measurable_uncurry_deriv_of_contDiff hxy.1 fun q ↦ (hxy.2.2 q).1).comp measurable_swap
  have hdy : Measurable fun r : ℝ × ((E × E) × (E × E)) ↦ deriv (y r.2) r.1 :=
    (measurable_uncurry_deriv_of_contDiff hxy.2.1 fun q ↦ (hxy.2.2 q).2.1).comp measurable_swap
  exact hL.comp (measurable_fst.prodMk (hx'.prodMk (hy'.prodMk (hdx.prodMk hdy))))

/-- When `L` is jointly measurable and admits an optimal travelling pair family, `pathAction L` is
jointly measurable on `(E × E) × (E × E)`. -/
theorem measurable_pathAction_of_hasOptimalTravellingPair {L : ℝ → E → E → E → E → ℝ≥0∞}
    (hL : IsMeasurableLagrangian L) (hopt : HasOptimalTravellingPair L) :
    Measurable (fun q : (E × E) × (E × E) ↦ pathAction L q.1 q.2) := by
  obtain ⟨x, y, hxy, hact⟩ := hopt
  have heq : (fun q : (E × E) × (E × E) ↦ pathAction L q.1 q.2) =
      fun q ↦ ∫⁻ t in Set.Ioo (0 : ℝ) 1,
        L t (x q t) (y q t) (deriv (x q) t) (deriv (y q) t) := by
    ext q
    rw [← hact q, pairCurveAction_def]
  rw [heq]
  exact (measurable_dynamic_integrand hL hxy).lintegral_prod_left'

/-- **Static QOT is bounded above by Dynamic QOT** ($\mathrm{QOT}_S(\mu_0, \mu_1) \le
\mathrm{QOT}_D(\mu_0, \mu_1)$) for every measurable Lagrangian `L` and finite source measure
`μ₀`. -/
theorem qotStatic_le_qotDynamic {L : ℝ → E → E → E → E → ℝ≥0∞} (hL : IsMeasurableLagrangian L)
    (μ₀ : Measure E) [IsFiniteMeasure μ₀] (μ₁ : Measure E) :
    qotStatic L μ₀ μ₁ ≤ qotDynamic L μ₀ μ₁ := by
  refine le_qotDynamic fun γ hγ x y hxy ↦ ?_
  have : IsFiniteMeasure γ := hγ.isFiniteMeasure
  have hmeas := measurable_dynamic_integrand hL hxy
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  refine (qotStatic_le hγ).trans (lintegral_mono fun q ↦ ?_)
  exact pathAction_le_pairCurveAction (hxy.2.2 q)

/-- **Equivalence of Static QOT and Dynamic QOT** ($\mathrm{QOT}_S(\mu_0, \mu_1) =
\mathrm{QOT}_D(\mu_0, \mu_1)$) whenever `L` is jointly measurable and admits an optimal travelling
pair family. -/
theorem qotStatic_eq_qotDynamic {L : ℝ → E → E → E → E → ℝ≥0∞} (hL : IsMeasurableLagrangian L)
    (hopt : HasOptimalTravellingPair L) (μ₀ : Measure E) [IsFiniteMeasure μ₀] (μ₁ : Measure E) :
    qotStatic L μ₀ μ₁ = qotDynamic L μ₀ μ₁ := by
  refine le_antisymm (qotStatic_le_qotDynamic hL μ₀ μ₁) (le_qotStatic fun γ hγ ↦ ?_)
  have : IsFiniteMeasure γ := hγ.isFiniteMeasure
  obtain ⟨x, y, hxy, hact⟩ := hopt
  have hmeas := measurable_dynamic_integrand hL hxy
  calc qotDynamic L μ₀ μ₁
      ≤ ∫⁻ t in Set.Ioo (0 : ℝ) 1,
          ∫⁻ q, L t (x q t) (y q t) (deriv (x q) t) (deriv (y q) t) ∂(γ.prod γ) :=
        qotDynamic_le hγ hxy
    _ = ∫⁻ q, pairCurveAction L (x q) (y q) ∂(γ.prod γ) := by
        rw [lintegral_lintegral_swap hmeas.aemeasurable]
        rfl
    _ = ∫⁻ q, pathAction L q.1 q.2 ∂(γ.prod γ) := by
        simp_rw [hact]

/-- Pointwise `ℝ≥0∞`-valued Jensen inequality for a probability measure `μ` on `E × E` with
integrable identity and a continuous, velocity-convex, non-negative function `g : E × E → ℝ`. -/
private lemma ennreal_jensen_of_convexOn [CompleteSpace E] {μ : Measure (E × E)}
    [IsProbabilityMeasure μ] {g : E × E → ℝ} (hgc : Continuous g) (hg : ConvexOn ℝ Set.univ g)
    (hgn : ∀ v, 0 ≤ g v) (hidi : Integrable (fun v : E × E ↦ v) μ) :
    ENNReal.ofReal (g (∫ v, v ∂μ)) ≤ ∫⁻ v, ENNReal.ofReal (g v) ∂μ := by
  by_cases hgi : Integrable g μ
  · have hj := hg.map_integral_le hgc.continuousOn isClosed_univ
      (ae_of_all _ fun _ ↦ trivial) hidi hgi
    rw [← ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ hgn)]
    exact ENNReal.ofReal_le_ofReal hj
  · have htop : ∫⁻ v, ENNReal.ofReal (g v) ∂μ = ⊤ := by
      by_contra hne
      apply hgi
      refine ⟨hgc.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      have heq : (fun v ↦ ‖g v‖ₑ) = fun v ↦ ENNReal.ofReal (g v) := by
        ext v
        exact Real.eNorm_eq_ofReal (hgn v)
      rw [heq]
      exact Ne.lt_top hne
    rw [htop]
    exact le_top

/-- A Lagrangian `L : ℝ → E → E → E → E → ℝ≥0∞` is **velocity-convex** if it is the
`ENNReal.ofReal` lift of a jointly measurable, non-negative real Lagrangian `L₀` that is continuous
and convex in `(v₁, v₂)` for each `(t, x, y)`. -/
@[expose]
def IsVelocityConvexLagrangian (L : ℝ → E → E → E → E → ℝ≥0∞) : Prop :=
  ∃ L₀ : ℝ → E → E → E → E → ℝ,
    (∀ t x y v₁ v₂, L t x y v₁ v₂ = ENNReal.ofReal (L₀ t x y v₁ v₂)) ∧
    Measurable (fun w : ℝ × E × E × E × E ↦ L₀ w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2) ∧
    (∀ t x y, Continuous (fun v : E × E ↦ L₀ t x y v.1 v.2)) ∧
    (∀ t x y, ConvexOn ℝ Set.univ (fun v : E × E ↦ L₀ t x y v.1 v.2)) ∧
    (∀ t x y v₁ v₂, 0 ≤ L₀ t x y v₁ v₂)

omit [BorelSpace E] [SecondCountableTopology E] in
/-- Any velocity-convex Lagrangian is jointly measurable (`IsMeasurableLagrangian`). -/
theorem IsVelocityConvexLagrangian.isMeasurableLagrangian {L : ℝ → E → E → E → E → ℝ≥0∞}
    (h : IsVelocityConvexLagrangian L) : IsMeasurableLagrangian L := by
  obtain ⟨L₀, hL, hmeas, -, -, -⟩ := h
  rw [isMeasurableLagrangian_iff]
  have heq : (fun w : ℝ × E × E × E × E ↦ L w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2) =
      fun w ↦ ENNReal.ofReal (L₀ w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2) := by
    ext w
    exact hL _ _ _ _ _
  rw [heq]
  exact hmeas.ennreal_ofReal

omit [BorelSpace E] [SecondCountableTopology E] in
/-- A Lagrangian `L : ℝ → E → E → E → E → ℝ≥0∞` is **velocity-coercive** if the paired velocity
norm is linearly controlled by `L`, i.e. `‖(v₁, v₂)‖ₑ ≤ c * L t x y v₁ v₂ + C` for finite
constants `c, C : ℝ≥0∞`. -/
@[expose]
def IsVelocityCoerciveLagrangian (L : ℝ → E → E → E → E → ℝ≥0∞) : Prop :=
  ∃ c C : ℝ≥0∞, c ≠ ∞ ∧ C ≠ ∞ ∧ ∀ t x y v₁ v₂, ‖(v₁, v₂)‖ₑ ≤ c * L t x y v₁ v₂ + C

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
@[grind =]
theorem isVelocityCoerciveLagrangian_iff (L : ℝ → E → E → E → E → ℝ≥0∞) :
    IsVelocityCoerciveLagrangian L ↔
      ∃ c C : ℝ≥0∞, c ≠ ∞ ∧ C ≠ ∞ ∧ ∀ t x y v₁ v₂, ‖(v₁, v₂)‖ₑ ≤ c * L t x y v₁ v₂ + C :=
  Iff.rfl

section BBTheorem41

variable [FiniteDimensional ℝ E]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Narrow continuity of a curve `t ↦ P.map (fun q ↦ (x q t, y q t))` of finite measures for any
finite measure `P` and family of continuous trajectories `(x, y)`. -/
private lemma continuous_finiteMeasure_map_travellingPair {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {x y : Ω → ℝ → E}
    (hx : Measurable (Function.uncurry x)) (hy : Measurable (Function.uncurry y))
    (hxc : ∀ q, Continuous (x q)) (hyc : ∀ q, Continuous (y q)) :
    let ν : ℝ → FiniteMeasure (E × E) := fun t ↦
      ⟨P.map (fun q ↦ (x q t, y q t)),
        Measure.isFiniteMeasure_map P (fun q ↦ (x q t, y q t))⟩
    Continuous ν := by
  intro ν
  rw [FiniteMeasure.continuous_iff_forall_continuous_integral]
  intro f
  have hmap (t : ℝ) :
      (∫ p, f p ∂((ν t : FiniteMeasure (E × E)) : Measure (E × E))) =
        ∫ q, f (x q t, y q t) ∂P := by
    have hΓt : Measurable fun q ↦ (x q t, y q t) :=
      (hx.comp measurable_prodMk_right).prodMk (hy.comp measurable_prodMk_right)
    exact integral_map hΓt.aemeasurable f.continuous.aestronglyMeasurable
  simp_rw [hmap]
  refine continuous_of_dominated (bound := fun _ ↦ ‖f‖)
    (fun t ↦ f.continuous.comp_aestronglyMeasurable
      (((hx.comp measurable_prodMk_right).prodMk
        (hy.comp measurable_prodMk_right)).aestronglyMeasurable))
    (fun t ↦ .of_forall fun q ↦ f.norm_coe_le_norm _) (integrable_const _) ?_
  exact .of_forall fun q ↦ f.continuous.comp ((hxc q).prodMk (hyc q))

/-- When the travelling pair family `(x, y)` has finite expected velocity length on `(0, 1) × P`,
the conditional-mean BB flow `π t = P.map (fun q ↦ (x q t, y q t))` solves the distributional
two-particle continuity equation `TauCeti.IsContinuityEquation` on `(0, 1)`. -/
theorem isContinuityEquation_of_isTravellingPairFamily
    (P : Measure ((E × E) × (E × E))) [IsFiniteMeasure P]
    {x y : (E × E) × (E × E) → ℝ → E} (hxy : IsTravellingPairFamily x y)
    (hint : ∫⁻ q, (∫⁻ t in Set.Ioo (0 : ℝ) 1,
      ‖(deriv (x q) t, deriv (y q) t)‖ₑ) ∂P < ∞) :
    let κ := conditionalVelocityKernel P x y
    let u₁ : ℝ → E × E → E := fun t p ↦ (∫ v : E × E, v ∂(κ (t, p))).1
    let u₂ : ℝ → E × E → E := fun t p ↦ (∫ v : E × E, v ∂(κ (t, p))).2
    TauCeti.IsContinuityEquation (fun t ↦ P.map (fun q ↦ (x q t, y q t)))
      (fun t p ↦ (u₁ t p, u₂ t p)) 0 1 := by
  let ν := (volume.restrict (Set.Ioo (0 : ℝ) 1)).prod P
  let G : ℝ × ((E × E) × (E × E)) → ℝ × (E × E) := fun r ↦ (r.1, (x r.2 r.1, y r.2 r.1))
  let W : ℝ × ((E × E) × (E × E)) → E × E := fun r ↦ (deriv (x r.2) r.1, deriv (y r.2) r.1)
  have hΓ : Measurable (Function.uncurry fun q : (E × E) × (E × E) ↦ fun t ↦ (x q t, y q t)) :=
    hxy.1.prodMk hxy.2.1
  have hV : Measurable (Function.uncurry fun q : (E × E) × (E × E) ↦
      fun t ↦ (deriv (x q) t, deriv (y q) t)) :=
    (measurable_uncurry_deriv_of_contDiff hxy.1 fun q ↦ (hxy.2.2 q).1).prodMk
      (measurable_uncurry_deriv_of_contDiff hxy.2.1 fun q ↦ (hxy.2.2 q).2.1)
  obtain ⟨v, hce, hv, -⟩ := TauCeti.exists_isContinuityEquation_map P
    (γ := fun q t ↦ (x q t, y q t)) (V := fun q t ↦ (deriv (x q) t, deriv (y q) t))
    (a := 0) (b := 1) hΓ hV
    (.of_forall fun q ↦ ((hxy.2.2 q).1.prodMk (hxy.2.2 q).2.1).contDiffOn
      |>.absolutelyContinuousOnInterval)
    (.of_forall fun q ↦ .of_forall fun t _ ↦
      (((hxy.2.2 q).1.differentiable one_ne_zero t).hasDerivAt).prodMk
        (((hxy.2.2 q).2.1.differentiable one_ne_zero t).hasDerivAt))
    hint
  have hG : Measurable G := measurable_fst.prodMk (hΓ.comp measurable_swap)
  have hW : Measurable W := hV.comp measurable_swap
  have hWint : Integrable W ν := by
    refine ⟨hW.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hW.eNorm.aemeasurable,
      lintegral_lintegral_swap hW.eNorm.aemeasurable]
    exact hint
  have hu : StronglyMeasurable fun z : ℝ × (E × E) ↦
      ∫ w : E × E, w ∂(conditionalVelocityKernel P x y z) :=
    (measurable_snd (α := ℝ × (E × E))).stronglyMeasurable.integral_condDistrib
  have hae : (fun r : ℝ × ((E × E) × (E × E)) ↦ v r.1 (x r.2 r.1, y r.2 r.1)) =ᵐ[ν]
      fun r ↦ ∫ w : E × E, w ∂(conditionalVelocityKernel P x y (G r)) := by
    rw [hv]
    exact ProbabilityTheory.condExp_ae_eq_integral_condDistrib' hG hWint
  have hae_t : ∀ᵐ t, t ∈ Set.Ioo (0 : ℝ) 1 →
      v t =ᵐ[P.map (fun q ↦ (x q t, y q t))]
        fun p ↦ ∫ w : E × E, w ∂(conditionalVelocityKernel P x y (t, p)) := by
    rw [← ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [Measure.ae_ae_of_ae_prod hae] with t ht
    have hΓt : Measurable fun q : (E × E) × (E × E) ↦ (x q t, y q t) :=
      hΓ.comp measurable_prodMk_right
    have hvt : Measurable (v t) := hce.measurable_velocity.comp measurable_prodMk_left
    have hut : Measurable fun p : E × E ↦
        ∫ w : E × E, w ∂(conditionalVelocityKernel P x y (t, p)) :=
      hu.measurable.comp measurable_prodMk_left
    exact (ae_map_iff hΓt.aemeasurable (measurableSet_eq_fun hvt hut)).2 ht
  exact hce.congr hu.measurable hae_t

/-- Every coupling `γ` of `μ₀` and `μ₁` and travelling pair family `(x, y)` with finite expected
velocity length generates an admissible two-particle BB flow
`π t = (γ.prod γ).map (fun q ↦ (x q t, y q t))` with conditional-mean velocity `(u₁, u₂)`. -/
theorem exists_isAdmissibleBBFlow_of_isTravellingPairFamily {μ₀ μ₁ : Measure E}
    [IsFiniteMeasure μ₀] {γ : Measure (E × E)} (hγ : TauCeti.IsCoupling γ μ₀ μ₁)
    {x y : (E × E) × (E × E) → ℝ → E} (hxy : IsTravellingPairFamily x y)
    (hint : ∫⁻ q, (∫⁻ t in Set.Ioo (0 : ℝ) 1,
      ‖(deriv (x q) t, deriv (y q) t)‖ₑ) ∂(γ.prod γ) < ∞) :
    let P := γ.prod γ
    let hP : IsFiniteMeasure P := by
      have : IsFiniteMeasure γ := hγ.isFiniteMeasure
      infer_instance
    let κ := @conditionalVelocityKernel E _ _ _ _ _ _ P hP x y
    let u₁ : ℝ → E × E → E := fun t p ↦ (∫ v : E × E, v ∂(κ (t, p))).1
    let u₂ : ℝ → E × E → E := fun t p ↦ (∫ v : E × E, v ∂(κ (t, p))).2
    IsAdmissibleBBFlow μ₀ μ₁ (fun t ↦ P.map (fun q ↦ (x q t, y q t))) u₁ u₂ := by
  have : IsFiniteMeasure γ := hγ.isFiniteMeasure
  let P := γ.prod γ
  have hce := isContinuityEquation_of_isTravellingPairFamily P hxy hint
  have hν_cont := continuous_finiteMeasure_map_travellingPair P hxy.1 hxy.2.1
    (fun q ↦ (hxy.2.2 q).1.continuous) (fun q ↦ (hxy.2.2 q).2.1.continuous)
  have h0 : P.map (fun q ↦ (x q 0, y q 0)) = μ₀.prod μ₀ := by
    have heq : (fun q : (E × E) × (E × E) ↦ (x q 0, y q 0)) =
        Prod.map Prod.fst Prod.fst := by
      ext q <;> [exact (hxy.2.2 q).2.2.1; exact (hxy.2.2 q).2.2.2.2.1]
    rw [heq, ← Measure.map_prod_map γ γ measurable_fst measurable_fst]
    exact congrArg₂ Measure.prod hγ.fst_eq hγ.fst_eq
  have h1 : P.map (fun q ↦ (x q 1, y q 1)) = μ₁.prod μ₁ := by
    have heq : (fun q : (E × E) × (E × E) ↦ (x q 1, y q 1)) =
        Prod.map Prod.snd Prod.snd := by
      ext q <;> [exact (hxy.2.2 q).2.2.2.1; exact (hxy.2.2 q).2.2.2.2.2]
    rw [heq, ← Measure.map_prod_map γ γ measurable_snd measurable_snd]
    exact congrArg₂ Measure.prod hγ.snd_eq hγ.snd_eq
  exact ⟨hce, ⟨_, hν_cont.continuousOn, fun _ _ ↦ rfl⟩, h0, h1⟩

/-- **Dynamic QOT bounds the BB-form from above** ($\mathrm{QOT}_{BB}(\mu_0, \mu_1) \le
\mathrm{QOT}_D(\mu_0, \mu_1)$) for any velocity-convex, velocity-coercive Lagrangian `L` by
Jensen's inequality on the conditional velocity distribution. -/
theorem qotBB_le_qotDynamic {L : ℝ → E → E → E → E → ℝ≥0∞}
    (hconv : IsVelocityConvexLagrangian L) (hcoerc : IsVelocityCoerciveLagrangian L)
    (μ₀ : Measure E) [IsFiniteMeasure μ₀] (μ₁ : Measure E) :
    qotBB L μ₀ μ₁ ≤ qotDynamic L μ₀ μ₁ := by
  have hL : IsMeasurableLagrangian L := hconv.isMeasurableLagrangian
  obtain ⟨L₀, hL₀, _, hcont, hcvx, hnonneg⟩ := hconv
  obtain ⟨c, C, hc_top, hC_top, hcoerc_le⟩ := hcoerc
  refine le_qotDynamic fun γ hγ x y hxy ↦ ?_
  have : IsFiniteMeasure γ := hγ.isFiniteMeasure
  let P := γ.prod γ
  by_cases hact_top :
      (∫⁻ t in Set.Ioo (0 : ℝ) 1,
        ∫⁻ q, L t (x q t) (y q t) (deriv (x q) t) (deriv (y q) t) ∂P) = ⊤
  · rw [hact_top]; exact le_top
  have hact_lt :
      (∫⁻ t in Set.Ioo (0 : ℝ) 1,
        ∫⁻ q, L t (x q t) (y q t) (deriv (x q) t) (deriv (y q) t) ∂P) < ∞ :=
    lt_top_iff_ne_top.mpr hact_top
  have hL_meas := measurable_dynamic_integrand hL hxy
  have hhint : ∫⁻ q, (∫⁻ t in Set.Ioo (0 : ℝ) 1,
      ‖(deriv (x q) t, deriv (y q) t)‖ₑ) ∂P < ∞ := by
    have hpt (q : (E × E) × (E × E)) (t : ℝ) :
        ‖(deriv (x q) t, deriv (y q) t)‖ₑ ≤
          c * L t (x q t) (y q t) (deriv (x q) t) (deriv (y q) t) + C :=
      hcoerc_le t (x q t) (y q t) (deriv (x q) t) (deriv (y q) t)
    have h_mono :
        (∫⁻ q, (∫⁻ t in Set.Ioo (0 : ℝ) 1, ‖(deriv (x q) t, deriv (y q) t)‖ₑ) ∂P) ≤
          ∫⁻ q, (∫⁻ t in Set.Ioo (0 : ℝ) 1,
            (c * L t (x q t) (y q t) (deriv (x q) t) (deriv (y q) t) + C)) ∂P :=
      lintegral_mono fun q ↦ setLIntegral_mono' measurableSet_Ioo fun t _ ↦ hpt q t
    have h_swap := lintegral_lintegral_swap (μ := volume.restrict (Set.Ioo (0 : ℝ) 1)) (ν := P)
      (f := fun t q ↦ c * L t (x q t) (y q t) (deriv (x q) t) (deriv (y q) t) + C)
      ((hL_meas.const_mul c).add_const C).aemeasurable
    have h_const_t (t : ℝ) :
        (∫⁻ q, (c * L t (x q t) (y q t) (deriv (x q) t) (deriv (y q) t) + C) ∂P) =
          (∫⁻ q, c * L t (x q t) (y q t) (deriv (x q) t) (deriv (y q) t) ∂P) +
            C * P Set.univ := by
      rw [lintegral_add_right _ measurable_const, lintegral_const]
    have h_mul_q (t : ℝ) :
        (∫⁻ q, c * L t (x q t) (y q t) (deriv (x q) t) (deriv (y q) t) ∂P) =
          c * ∫⁻ q, L t (x q t) (y q t) (deriv (x q) t) (deriv (y q) t) ∂P :=
      lintegral_const_mul' c _ hc_top
    refine h_mono.trans_lt ?_
    rw [← h_swap]
    simp_rw [h_const_t, h_mul_q]
    rw [lintegral_add_right _ measurable_const, lintegral_const_mul' c _ hc_top, lintegral_const,
      Measure.restrict_apply_univ]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top hc_top.lt_top hact_lt,
      ENNReal.mul_lt_top (ENNReal.mul_lt_top hC_top.lt_top (measure_lt_top P Set.univ))
        measure_Ioo_lt_top⟩
  let ν := (volume.restrict (Set.Ioo (0 : ℝ) 1)).prod P
  let G : ℝ × ((E × E) × (E × E)) → ℝ × (E × E) := fun r ↦ (r.1, (x r.2 r.1, y r.2 r.1))
  let W : ℝ × ((E × E) × (E × E)) → E × E := fun r ↦ (deriv (x r.2) r.1, deriv (y r.2) r.1)
  let κ := conditionalVelocityKernel P x y
  let u₁ : ℝ → E × E → E := fun t p ↦ (∫ v : E × E, v ∂(κ (t, p))).1
  let u₂ : ℝ → E × E → E := fun t p ↦ (∫ v : E × E, v ∂(κ (t, p))).2
  have hadm : IsAdmissibleBBFlow μ₀ μ₁ (fun t ↦ P.map (fun q ↦ (x q t, y q t))) u₁ u₂ :=
    exists_isAdmissibleBBFlow_of_isTravellingPairFamily hγ hxy hhint
  have hΓ : Measurable (Function.uncurry fun q : (E × E) × (E × E) ↦ fun t ↦ (x q t, y q t)) :=
    hxy.1.prodMk hxy.2.1
  have hV : Measurable (Function.uncurry fun q : (E × E) × (E × E) ↦
      fun t ↦ (deriv (x q) t, deriv (y q) t)) :=
    (measurable_uncurry_deriv_of_contDiff hxy.1 fun q ↦ (hxy.2.2 q).1).prodMk
      (measurable_uncurry_deriv_of_contDiff hxy.2.1 fun q ↦ (hxy.2.2 q).2.1)
  have hG : Measurable G := measurable_fst.prodMk (hΓ.comp measurable_swap)
  have hW : Measurable W := hV.comp measurable_swap
  have hu : Measurable fun z : ℝ × (E × E) ↦ ∫ v : E × E, v ∂(κ z) :=
    ((measurable_snd (α := ℝ × (E × E))).stronglyMeasurable.integral_condDistrib).measurable
  have hF : Measurable fun w : (ℝ × (E × E)) × (E × E) ↦
      L w.1.1 w.1.2.1 w.1.2.2 w.2.1 w.2.2 :=
    hL.comp (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk
      (measurable_fst.snd.snd.prodMk (measurable_snd.fst.prodMk measurable_snd.snd))))
  have hFu : Measurable fun z : ℝ × (E × E) ↦
      L z.1 z.2.1 z.2.2 (u₁ z.1 z.2) (u₂ z.1 z.2) :=
    hF.comp (measurable_id.prodMk hu)
  have hΓt (t : ℝ) : Measurable fun q : (E × E) × (E × E) ↦ (x q t, y q t) :=
    hΓ.comp measurable_prodMk_right
  have hae_int : ∀ᵐ z ∂(ν.map G), Integrable (fun v : E × E ↦ v) (κ z) := by
    have hcomp_lt : ∫⁻ z, (∫⁻ v : E × E, ‖v‖ₑ ∂(κ z)) ∂(ν.map G) < ∞ := by
      have h1 : ∫⁻ z, (∫⁻ v : E × E, ‖v‖ₑ ∂(κ z)) ∂(ν.map G) =
          ∫⁻ w : (ℝ × (E × E)) × (E × E), ‖w.2‖ₑ ∂((ν.map G) ⊗ₘ κ) :=
        (Measure.lintegral_compProd measurable_snd.eNorm).symm
      rw [h1]
      unfold κ conditionalVelocityKernel
      rw [ProbabilityTheory.compProd_map_condDistrib hG.aemeasurable hW.aemeasurable,
        lintegral_map measurable_snd.eNorm (hG.prodMk hW),
        lintegral_prod _ hW.eNorm.aemeasurable,
        lintegral_lintegral_swap hW.eNorm.aemeasurable]
      exact hhint
    have hmeas_int : AEMeasurable (fun z ↦ ∫⁻ v : E × E, ‖v‖ₑ ∂(κ z)) (ν.map G) :=
      measurable_id.eNorm.lintegral_kernel.aemeasurable
    filter_upwards [ae_lt_top' hmeas_int hcomp_lt.ne] with z hz
    exact ⟨measurable_id.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.2 hz⟩
  calc qotBB L μ₀ μ₁
      ≤ ∫⁻ t in Set.Ioo (0 : ℝ) 1,
          ∫⁻ p, L t p.1 p.2 (u₁ t p) (u₂ t p) ∂(P.map (fun q ↦ (x q t, y q t))) :=
        qotBB_le hadm
    _ = ∫⁻ t in Set.Ioo (0 : ℝ) 1,
          ∫⁻ q, L t (x q t) (y q t) (u₁ t (x q t, y q t)) (u₂ t (x q t, y q t)) ∂P := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
        exact lintegral_map (hFu.comp measurable_prodMk_left) (hΓt t)
    _ = ∫⁻ r, L (G r).1 (G r).2.1 (G r).2.2 (u₁ (G r).1 (G r).2) (u₂ (G r).1 (G r).2) ∂ν :=
        (lintegral_prod _ (hFu.comp hG).aemeasurable).symm
    _ = ∫⁻ z, L z.1 z.2.1 z.2.2 (u₁ z.1 z.2) (u₂ z.1 z.2) ∂(ν.map G) :=
        (lintegral_map hFu hG).symm
    _ ≤ ∫⁻ z, (∫⁻ v : E × E, L z.1 z.2.1 z.2.2 v.1 v.2 ∂(κ z)) ∂(ν.map G) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae_int] with z hz
        have hj := ennreal_jensen_of_convexOn (μ := κ z)
          (g := fun v : E × E ↦ L₀ z.1 z.2.1 z.2.2 v.1 v.2)
          (hcont z.1 z.2.1 z.2.2) (hcvx z.1 z.2.1 z.2.2)
          (fun v ↦ hnonneg z.1 z.2.1 z.2.2 v.1 v.2) hz
        simpa only [u₁, u₂, ← hL₀] using hj
    _ = ∫⁻ w : (ℝ × (E × E)) × (E × E),
          L w.1.1 w.1.2.1 w.1.2.2 w.2.1 w.2.2 ∂((ν.map G) ⊗ₘ κ) :=
        (Measure.lintegral_compProd hF).symm
    _ = ∫⁻ w : (ℝ × (E × E)) × (E × E),
          L w.1.1 w.1.2.1 w.1.2.2 w.2.1 w.2.2 ∂(ν.map (fun r ↦ (G r, W r))) := by
        unfold κ conditionalVelocityKernel
        rw [ProbabilityTheory.compProd_map_condDistrib hG.aemeasurable hW.aemeasurable]
    _ = ∫⁻ r, L (G r).1 (G r).2.1 (G r).2.2 (W r).1 (W r).2 ∂ν :=
        lintegral_map hF (hG.prodMk hW)
    _ = ∫⁻ t in Set.Ioo (0 : ℝ) 1,
          ∫⁻ q, L t (x q t) (y q t) (deriv (x q) t) (deriv (y q) t) ∂P :=
        lintegral_prod _ (hF.comp (hG.prodMk hW)).aemeasurable

/-- **Static QOT bounds the BB-form from above** ($\mathrm{QOT}_{BB}(\mu_0, \mu_1) \le
\mathrm{QOT}_S(\mu_0, \mu_1)$) when `L` is velocity-convex, velocity-coercive, and admits an
optimal travelling pair family. -/
theorem qotBB_le_qotStatic {L : ℝ → E → E → E → E → ℝ≥0∞}
    (hconv : IsVelocityConvexLagrangian L) (hcoerc : IsVelocityCoerciveLagrangian L)
    (hopt : HasOptimalTravellingPair L) (μ₀ : Measure E) [IsFiniteMeasure μ₀] (μ₁ : Measure E) :
    qotBB L μ₀ μ₁ ≤ qotStatic L μ₀ μ₁ := by
  rw [qotStatic_eq_qotDynamic hconv.isMeasurableLagrangian hopt μ₀ μ₁]
  exact qotBB_le_qotDynamic hconv hcoerc μ₀ μ₁

/-- **Equivalence of Static and Dynamic QOT and Lower Bound by the BB-Form**
($\mathrm{QOT}_S(\mu_0, \mu_1) = \mathrm{QOT}_D(\mu_0, \mu_1) \ge \mathrm{QOT}_{BB}(\mu_0, \mu_1)$)
for a velocity-convex, velocity-coercive Lagrangian `L` admitting an optimal travelling pair
family. -/
theorem qotStatic_eq_qotDynamic_and_ge_qotBB {L : ℝ → E → E → E → E → ℝ≥0∞}
    (hconv : IsVelocityConvexLagrangian L) (hcoerc : IsVelocityCoerciveLagrangian L)
    (hopt : HasOptimalTravellingPair L) (μ₀ : Measure E) [IsFiniteMeasure μ₀] (μ₁ : Measure E) :
    qotStatic L μ₀ μ₁ = qotDynamic L μ₀ μ₁ ∧ qotBB L μ₀ μ₁ ≤ qotStatic L μ₀ μ₁ :=
  ⟨qotStatic_eq_qotDynamic hconv.isMeasurableLagrangian hopt μ₀ μ₁,
    qotBB_le_qotStatic hconv hcoerc hopt μ₀ μ₁⟩

end BBTheorem41

end Theorem41

end DynamicQOT

end Papers.arxiv_2609_20008
