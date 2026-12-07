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

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Coupling
public import TauCeti.MeasureTheory.OptimalTransport.GromovWasserstein.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.BenamouBrenier

/-!
# Static OT, General Static QOT, Dynamic OT (Benamou–Brenier), and Travelling Dirac

This module formalizes Section 3 (Preliminaries) of Junda Ying, Zhiwei Zeng, Peijie Zhou, and
Lei Zhang, *Dynamic Generalized Gromov-Wasserstein Optimal Transport* (`arXiv:2609.20008v2`), under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2609.20008».staticOTCost`, `Papers.«arxiv-2609.20008».staticOT`,
  `Papers.«arxiv-2609.20008».realStaticOTCost`, `Papers.«arxiv-2609.20008».realStaticOT`:
  Kantorovich static optimal transport cost and infimum over `TauCeti.IsCoupling`, together with
  `Papers.«arxiv-2609.20008».staticOT_edist_sq_eq_wassersteinEDist_sq` linking quadratic static OT
  to `(TauCeti.wassersteinEDist 2 μ₀ μ₁) ^ (2 : ℝ)`.
* `Papers.«arxiv-2609.20008».generalStaticQOTCost`, `Papers.«arxiv-2609.20008».generalStaticQOT`,
  `Papers.«arxiv-2609.20008».realGeneralStaticQOTCost`,
  `Papers.«arxiv-2609.20008».realGeneralStaticQOT`: static quadratic-form optimal transport (QOT)
  over tensor product couplings `γ.prod γ`.
* `Papers.«arxiv-2609.20008».gwCost`, `Papers.«arxiv-2609.20008».gwECost`,
  `Papers.«arxiv-2609.20008».realGWOT`, `Papers.«arxiv-2609.20008».generalStaticQOTCost_gwECost`,
  `Papers.«arxiv-2609.20008».generalStaticQOT_gwECost`: specialization of general static QOT to
  Gromov–Wasserstein optimal transport, recovering
  `(TauCeti.gromovWassersteinEDist 2 μ₀ dist μ₁ dist) ^ (2 : ℝ)`.
* `Papers.«arxiv-2609.20008».generalStaticQOTCost_add_split`,
  `Papers.«arxiv-2609.20008».generalStaticQOT_add_split`,
  `Papers.«arxiv-2609.20008».realGeneralStaticQOTCost_add_split`: reduction of general static QOT
  with additive cost `f x y + g x' y'` to standard static OT with cost `f + g`.
* `Papers.«arxiv-2609.20008».dynamicOT`,
  `Papers.«arxiv-2609.20008».dynamicOT_eq_half_wassersteinEDist_sq`,
  `Papers.«arxiv-2609.20008».dynamicOT_eq_staticOT`: Benamou–Brenier dynamic optimal transport
  over narrowly continuous solutions of `TauCeti.IsContinuityEquation`, identifying it with
  `(1 / 2) * W_2^2` and quadratic `staticOT`.
* `Papers.«arxiv-2609.20008».travellingDirac`,
  `Papers.«arxiv-2609.20008».travellingDirac_kineticAction`,
  `Papers.«arxiv-2609.20008».kineticAction_eq_travellingDirac_add_sq_sub`,
  `Papers.«arxiv-2609.20008».travellingDirac_kineticAction_le`,
  `Papers.«arxiv-2609.20008».isLeast_travellingDirac_kineticAction`,
  `Papers.«arxiv-2609.20008».isContinuityEquation_travellingDirac`: displacement interpolation
  between two points, exact kinetic-energy optimality via the inner-product identity, and its
  Dirac continuity equation.

## Source correspondence

* Section 3 (`\label{sec:preliminaries}`, Equations `\ref{eq:static OT}`,
  `\ref{eq:general static QOT}`, `\ref{eq:dynamic OT}`, `\ref{eq:Dirac OT}`) ↔
  `staticOT`, `generalStaticQOT`, `generalStaticQOT_gwECost`, `generalStaticQOT_add_split`,
  `dynamicOT`, `dynamicOT_eq_half_wassersteinEDist_sq`, `dynamicOT_eq_staticOT`, `travellingDirac`,
  `travellingDirac_kineticAction_le`, `isContinuityEquation_travellingDirac`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2609_20008

/-! ### Section 3: Preliminaries — Static OT and General Static QOT -/

section StaticOT

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The static optimal transport cost of a coupling `γ` on `X × Y` against `C : X → Y → ℝ≥0∞`. -/
def staticOTCost (C : X → Y → ℝ≥0∞) (γ : Measure (X × Y)) : ℝ≥0∞ := ∫⁻ p, C p.1 p.2 ∂γ

@[grind =]
theorem staticOTCost_def (C : X → Y → ℝ≥0∞) (γ : Measure (X × Y)) :
    staticOTCost C γ = ∫⁻ p, C p.1 p.2 ∂γ := (rfl)

/-- The static optimal transport value between `μ₀` and `μ₁` for cost `C : X → Y → ℝ≥0∞`. -/
def staticOT (C : X → Y → ℝ≥0∞) (μ₀ : Measure X) (μ₁ : Measure Y) : ℝ≥0∞ :=
  ⨅ (γ : Measure (X × Y)) (_ : TauCeti.IsCoupling γ μ₀ μ₁), staticOTCost C γ

@[grind =]
theorem staticOT_def (C : X → Y → ℝ≥0∞) (μ₀ : Measure X) (μ₁ : Measure Y) :
    staticOT C μ₀ μ₁ =
      ⨅ (γ : Measure (X × Y)) (_ : TauCeti.IsCoupling γ μ₀ μ₁), staticOTCost C γ := (rfl)

/-- `staticOT` coincides with `TauCeti.transportCost` for the uncurried cost `p ↦ C p.1 p.2`. -/
theorem staticOT_eq_transportCost (C : X → Y → ℝ≥0∞) (μ₀ : Measure X) (μ₁ : Measure Y) :
    staticOT C μ₀ μ₁ = TauCeti.transportCost (fun p : X × Y ↦ C p.1 p.2) μ₀ μ₁ := by
  rw [staticOT_def, TauCeti.transportCost_def]; rfl

/-- Every coupling `γ` of `μ₀` and `μ₁` bounds `staticOT C μ₀ μ₁` from above. -/
theorem staticOT_le {C : X → Y → ℝ≥0∞} {μ₀ : Measure X} {μ₁ : Measure Y}
    {γ : Measure (X × Y)} (hγ : TauCeti.IsCoupling γ μ₀ μ₁) :
    staticOT C μ₀ μ₁ ≤ staticOTCost C γ := iInf₂_le γ hγ

/-- A lower bound valid for every coupling of `μ₀` and `μ₁` bounds `staticOT C μ₀ μ₁` below. -/
theorem le_staticOT {C : X → Y → ℝ≥0∞} {μ₀ : Measure X} {μ₁ : Measure Y} {a : ℝ≥0∞}
    (h : ∀ γ, TauCeti.IsCoupling γ μ₀ μ₁ → a ≤ staticOTCost C γ) :
    a ≤ staticOT C μ₀ μ₁ := le_iInf₂ h

/-- Scaling a nonnegative cost kernel `C` by a finite positive constant `c : ℝ≥0∞` scales
`staticOT C μ₀ μ₁` by `c`. -/
theorem staticOT_const_mul {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc_top : c ≠ ∞)
    (C : X → Y → ℝ≥0∞) (μ₀ : Measure X) (μ₁ : Measure Y) :
    staticOT (fun x y ↦ c * C x y) μ₀ μ₁ = c * staticOT C μ₀ μ₁ := by
  simp only [staticOT_def, staticOTCost_def]
  have hcost (γ : Measure (X × Y)) :
      (∫⁻ p, c * C p.1 p.2 ∂γ) = c * ∫⁻ p, C p.1 p.2 ∂γ :=
    lintegral_const_mul' c (fun p : X × Y ↦ C p.1 p.2) hc_top
  simp_rw [hcost, ← ENNReal.mul_iInf_of_ne hc0 hc_top]

/-- When the cost is `edist x y ^ 2`, `staticOT` equals `TauCeti.wassersteinEDist 2 μ₀ μ₁ ^ 2`. -/
theorem staticOT_edist_sq_eq_wassersteinEDist_sq [EDist X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (μ₀ μ₁ : Measure X) :
    staticOT (fun x y ↦ edist x y ^ (2 : ℝ)) μ₀ μ₁ =
      TauCeti.wassersteinEDist 2 μ₀ μ₁ ^ (2 : ℝ) := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := rfl
  rw [staticOT_eq_transportCost, ← h2,
    TauCeti.wassersteinEDist_rpow_eq_transportCost hd two_ne_zero ENNReal.ofNat_ne_top]

/-- The real-valued static optimal transport cost of a coupling `γ` against `C : X → Y → ℝ`. -/
@[expose]
def realStaticOTCost (C : X → Y → ℝ) (γ : Measure (X × Y)) : ℝ := ∫ p, C p.1 p.2 ∂γ

@[grind =]
theorem realStaticOTCost_def (C : X → Y → ℝ) (γ : Measure (X × Y)) :
    realStaticOTCost C γ = ∫ p, C p.1 p.2 ∂γ := (rfl)

/-- The `EReal`-valued static optimal transport value between `μ₀` and `μ₁` for `C : X → Y → ℝ`,
taken as an infimum over `C`-integrable couplings. -/
def realStaticOT (C : X → Y → ℝ) (μ₀ : Measure X) (μ₁ : Measure Y) : EReal :=
  ⨅ (γ : Measure (X × Y)) (_ : TauCeti.IsCoupling γ μ₀ μ₁)
    (_ : Integrable (fun p : X × Y ↦ C p.1 p.2) γ),
    (realStaticOTCost C γ : EReal)

@[grind =]
theorem realStaticOT_def (C : X → Y → ℝ) (μ₀ : Measure X) (μ₁ : Measure Y) :
    realStaticOT C μ₀ μ₁ =
      ⨅ (γ : Measure (X × Y)) (_ : TauCeti.IsCoupling γ μ₀ μ₁)
        (_ : Integrable (fun p : X × Y ↦ C p.1 p.2) γ),
        (realStaticOTCost C γ : EReal) := (rfl)

/-- Every `C`-integrable coupling `γ` of `μ₀` and `μ₁` bounds `realStaticOT C μ₀ μ₁`
from above. -/
theorem realStaticOT_le_of_isCoupling {C : X → Y → ℝ} {μ₀ : Measure X} {μ₁ : Measure Y}
    {γ : Measure (X × Y)} (hγ : TauCeti.IsCoupling γ μ₀ μ₁)
    (hint : Integrable (fun p : X × Y ↦ C p.1 p.2) γ) :
    realStaticOT C μ₀ μ₁ ≤ (realStaticOTCost C γ : EReal) :=
  iInf₂_le_of_le γ hγ (iInf_le _ hint)

/-- A lower bound valid for every `C`-integrable coupling of `μ₀` and `μ₁` bounds
`realStaticOT C μ₀ μ₁` from below. -/
theorem le_realStaticOT {C : X → Y → ℝ} {μ₀ : Measure X} {μ₁ : Measure Y} {a : EReal}
    (h : ∀ γ, TauCeti.IsCoupling γ μ₀ μ₁ → Integrable (fun p : X × Y ↦ C p.1 p.2) γ →
      a ≤ (realStaticOTCost C γ : EReal)) :
    a ≤ realStaticOT C μ₀ μ₁ :=
  le_iInf fun γ ↦ le_iInf fun hγ ↦ le_iInf fun hint ↦ h γ hγ hint

/-! ### General Static Quadratic-Form Optimal Transport (QOT) -/

/-- The general static QOT cost of a coupling `γ` on `X × Y` against `C : X → Y → X → Y → ℝ≥0∞`. -/
@[expose]
def generalStaticQOTCost (C : X → Y → X → Y → ℝ≥0∞) (γ : Measure (X × Y)) : ℝ≥0∞ :=
  ∫⁻ q, C q.1.1 q.1.2 q.2.1 q.2.2 ∂(γ.prod γ)

@[grind =]
theorem generalStaticQOTCost_def (C : X → Y → X → Y → ℝ≥0∞) (γ : Measure (X × Y)) :
    generalStaticQOTCost C γ = ∫⁻ q, C q.1.1 q.1.2 q.2.1 q.2.2 ∂(γ.prod γ) := rfl

/-- The general static QOT value between `μ₀` and `μ₁` over couplings `TauCeti.IsCoupling`. -/
@[expose]
def generalStaticQOT (C : X → Y → X → Y → ℝ≥0∞) (μ₀ : Measure X) (μ₁ : Measure Y) : ℝ≥0∞ :=
  ⨅ (γ : Measure (X × Y)) (_ : TauCeti.IsCoupling γ μ₀ μ₁), generalStaticQOTCost C γ

@[grind =]
theorem generalStaticQOT_def (C : X → Y → X → Y → ℝ≥0∞) (μ₀ : Measure X) (μ₁ : Measure Y) :
    generalStaticQOT C μ₀ μ₁ =
      ⨅ (γ : Measure (X × Y)) (_ : TauCeti.IsCoupling γ μ₀ μ₁), generalStaticQOTCost C γ := rfl

/-- Every coupling `γ` of `μ₀` and `μ₁` bounds `generalStaticQOT C μ₀ μ₁` from above. -/
theorem generalStaticQOT_le {C : X → Y → X → Y → ℝ≥0∞} {μ₀ : Measure X} {μ₁ : Measure Y}
    {γ : Measure (X × Y)} (hγ : TauCeti.IsCoupling γ μ₀ μ₁) :
    generalStaticQOT C μ₀ μ₁ ≤ generalStaticQOTCost C γ := iInf₂_le γ hγ

/-- A lower bound valid for every coupling bounds `generalStaticQOT C μ₀ μ₁` from below. -/
theorem le_generalStaticQOT {C : X → Y → X → Y → ℝ≥0∞} {μ₀ : Measure X} {μ₁ : Measure Y}
    {a : ℝ≥0∞} (h : ∀ γ, TauCeti.IsCoupling γ μ₀ μ₁ → a ≤ generalStaticQOTCost C γ) :
    a ≤ generalStaticQOT C μ₀ μ₁ := le_iInf₂ h

/-- The real-valued general static QOT cost of a coupling `γ` against `C : X → Y → X → Y → ℝ`. -/
@[expose]
def realGeneralStaticQOTCost (C : X → Y → X → Y → ℝ) (γ : Measure (X × Y)) : ℝ :=
  ∫ q, C q.1.1 q.1.2 q.2.1 q.2.2 ∂(γ.prod γ)

@[grind =]
theorem realGeneralStaticQOTCost_def (C : X → Y → X → Y → ℝ) (γ : Measure (X × Y)) :
    realGeneralStaticQOTCost C γ = ∫ q, C q.1.1 q.1.2 q.2.1 q.2.2 ∂(γ.prod γ) := (rfl)

/-- The `EReal`-valued general static QOT value between `μ₀` and `μ₁`, taken as an infimum over
`SFinite` couplings `γ` for which `C` is `γ.prod γ`-integrable. -/
@[expose]
def realGeneralStaticQOT (C : X → Y → X → Y → ℝ) (μ₀ : Measure X) (μ₁ : Measure Y) : EReal :=
  ⨅ (γ : Measure (X × Y)) (_ : TauCeti.IsCoupling γ μ₀ μ₁) (_ : SFinite γ)
    (_ : Integrable (fun q : (X × Y) × (X × Y) ↦ C q.1.1 q.1.2 q.2.1 q.2.2) (γ.prod γ)),
    (realGeneralStaticQOTCost C γ : EReal)

@[grind =]
theorem realGeneralStaticQOT_def (C : X → Y → X → Y → ℝ) (μ₀ : Measure X) (μ₁ : Measure Y) :
    realGeneralStaticQOT C μ₀ μ₁ =
      ⨅ (γ : Measure (X × Y)) (_ : TauCeti.IsCoupling γ μ₀ μ₁) (_ : SFinite γ)
        (_ : Integrable (fun q : (X × Y) × (X × Y) ↦ C q.1.1 q.1.2 q.2.1 q.2.2) (γ.prod γ)),
        (realGeneralStaticQOTCost C γ : EReal) := (rfl)

/-- Every `SFinite` coupling `γ` with `γ.prod γ`-integrable cost `C` bounds
`realGeneralStaticQOT C μ₀ μ₁` from above. -/
theorem realGeneralStaticQOT_le_of_isCoupling {C : X → Y → X → Y → ℝ}
    {μ₀ : Measure X} {μ₁ : Measure Y} {γ : Measure (X × Y)} (hγ : TauCeti.IsCoupling γ μ₀ μ₁)
    [SFinite γ]
    (hint : Integrable (fun q : (X × Y) × (X × Y) ↦ C q.1.1 q.1.2 q.2.1 q.2.2) (γ.prod γ)) :
    realGeneralStaticQOT C μ₀ μ₁ ≤ (realGeneralStaticQOTCost C γ : EReal) :=
  iInf₂_le_of_le γ hγ (iInf₂_le (inferInstance : SFinite γ) hint)

/-- A lower bound valid for every `SFinite` coupling with `γ.prod γ`-integrable cost `C` bounds
`realGeneralStaticQOT C μ₀ μ₁` from below. -/
theorem le_realGeneralStaticQOT {C : X → Y → X → Y → ℝ} {μ₀ : Measure X} {μ₁ : Measure Y}
    {a : EReal}
    (h : ∀ γ, TauCeti.IsCoupling γ μ₀ μ₁ → SFinite γ →
      Integrable (fun q : (X × Y) × (X × Y) ↦ C q.1.1 q.1.2 q.2.1 q.2.2) (γ.prod γ) →
      a ≤ (realGeneralStaticQOTCost C γ : EReal)) :
    a ≤ realGeneralStaticQOT C μ₀ μ₁ :=
  le_iInf fun γ ↦ le_iInf fun hγ ↦ le_iInf fun hsfin ↦ le_iInf fun hint ↦ h γ hγ hsfin hint

/-! ### Gromov–Wasserstein Reduction and Additive Cost Reduction -/

/-- The real-valued quadratic Gromov–Wasserstein distortion kernel `(dist x x' - dist y y') ^ 2`. -/
def gwCost [PseudoMetricSpace X] [PseudoMetricSpace Y] (x : X) (y : Y) (x' : X) (y' : Y) : ℝ :=
  (dist x x' - dist y y') ^ 2

omit [MeasurableSpace X] [MeasurableSpace Y] in
@[grind =]
theorem gwCost_def [PseudoMetricSpace X] [PseudoMetricSpace Y] (x : X) (y : Y) (x' : X) (y' : Y) :
    gwCost x y x' y' = (dist x x' - dist y y') ^ 2 := (rfl)

/-- The `ℝ≥0∞`-valued quadratic Gromov–Wasserstein distortion kernel
`edist (dist x x') (dist y y') ^ (2 : ℝ)`. -/
def gwECost [PseudoMetricSpace X] [PseudoMetricSpace Y] (x : X) (y : Y) (x' : X) (y' : Y) : ℝ≥0∞ :=
  edist (dist x x') (dist y y') ^ (2 : ℝ)

omit [MeasurableSpace X] [MeasurableSpace Y] in
@[grind =]
theorem gwECost_def [PseudoMetricSpace X] [PseudoMetricSpace Y] (x : X) (y : Y) (x' : X) (y' : Y) :
    gwECost x y x' y' = edist (dist x x') (dist y y') ^ (2 : ℝ) := (rfl)

omit [MeasurableSpace X] [MeasurableSpace Y] in
/-- `gwECost` is the `ENNReal.ofReal` lift of `gwCost`. -/
theorem gwECost_eq_ofReal_gwCost [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (x : X) (y : Y) (x' : X) (y' : Y) :
    gwECost x y x' y' = ENNReal.ofReal (gwCost x y x' y') := by
  rw [gwECost_def, gwCost_def, edist_dist, Real.dist_eq,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two, Real.rpow_two, sq_abs]

/-- The `EReal`-valued static Gromov–Wasserstein optimal transport functional. -/
def realGWOT [PseudoMetricSpace X] [PseudoMetricSpace Y] (μ₀ : Measure X) (μ₁ : Measure Y) :
    EReal :=
  realGeneralStaticQOT gwCost μ₀ μ₁

@[grind =]
theorem realGWOT_def [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (μ₀ : Measure X) (μ₁ : Measure Y) :
    realGWOT μ₀ μ₁ = realGeneralStaticQOT gwCost μ₀ μ₁ := (rfl)

/-- Evaluating `generalStaticQOTCost` at `gwECost` recovers the squared `2`-Gromov–Wasserstein
distortion `TauCeti.gromovWassersteinDistortion 2` of the metric distance kernels. -/
theorem generalStaticQOTCost_gwECost [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (γ : Measure (X × Y))
    (hm : AEMeasurable
      (fun q : (X × Y) × (X × Y) ↦ edist (dist q.1.1 q.2.1) (dist q.1.2 q.2.2)) (γ.prod γ)) :
    generalStaticQOTCost gwECost γ =
      TauCeti.gromovWassersteinDistortion 2
        (fun p : X × X ↦ dist p.1 p.2) (fun p : Y × Y ↦ dist p.1 p.2) γ ^ (2 : ℝ) := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := rfl
  rw [TauCeti.gromovWassersteinDistortion_def, ← h2,
    TauCeti.eLpNorm_rpow_eq_lintegral two_ne_zero ENNReal.ofNat_ne_top hm]; rfl

/-- Choosing `C(x, y, x', y') = |d_X(x, x') - d_Y(y, y')|^2` in `generalStaticQOT` recovers the
squared `2`-Gromov–Wasserstein distance `TauCeti.gromovWassersteinEDist 2`. -/
theorem generalStaticQOT_gwECost [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (μ₀ : Measure X) [SigmaFinite μ₀] (μ₁ : Measure Y)
    (hX : AEStronglyMeasurable (fun p : X × X ↦ dist p.1 p.2) (μ₀.prod μ₀))
    (hY : AEStronglyMeasurable (fun p : Y × Y ↦ dist p.1 p.2) (μ₁.prod μ₁)) :
    generalStaticQOT gwECost μ₀ μ₁ =
      TauCeti.gromovWassersteinEDist 2 μ₀ (fun p : X × X ↦ dist p.1 p.2)
        μ₁ (fun p : Y × Y ↦ dist p.1 p.2) ^ (2 : ℝ) := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := rfl
  rw [← h2, TauCeti.gromovWassersteinEDist_rpow two_ne_zero ENNReal.ofNat_ne_top hX hY]; rfl

/-- For a probability coupling `γ` and an additive quadratic cost `f(x, y) + g(x', y')` in `ℝ≥0∞`,
`generalStaticQOTCost` reduces to `staticOTCost` with cost `f + g`. -/
theorem generalStaticQOTCost_add_split {f g : X → Y → ℝ≥0∞} (γ : Measure (X × Y))
    [IsProbabilityMeasure γ]
    (hf : AEMeasurable (fun p : X × Y ↦ f p.1 p.2) γ)
    (hg : AEMeasurable (fun p : X × Y ↦ g p.1 p.2) γ) :
    generalStaticQOTCost (fun x y x' y' ↦ f x y + g x' y') γ =
      staticOTCost (fun x y ↦ f x y + g x y) γ := by
  have hprod : TauCeti.IsCoupling (γ.prod γ) γ γ := TauCeti.isCoupling_prod γ γ
  have hf1 : AEMeasurable (fun q : (X × Y) × (X × Y) ↦ f q.1.1 q.1.2) (γ.prod γ) :=
    hf.comp_quasiMeasurePreserving hprod.measurePreserving_fst.quasiMeasurePreserving
  rw [generalStaticQOTCost_def, staticOTCost_def, lintegral_add_left' hf1,
    hprod.lintegral_comp_fst hf, hprod.lintegral_comp_snd hg, ← lintegral_add_left' hf]

/-- Choosing an additive quadratic cost `f(x, y) + g(x', y')` in `generalStaticQOT` for a
probability measure `μ₀` reduces to standard `staticOT` with cost `f + g`. -/
theorem generalStaticQOT_add_split {f g : X → Y → ℝ≥0∞} (μ₀ : Measure X) [IsProbabilityMeasure μ₀]
    (μ₁ : Measure Y) (hf : Measurable (fun p : X × Y ↦ f p.1 p.2))
    (hg : Measurable (fun p : X × Y ↦ g p.1 p.2)) :
    generalStaticQOT (fun x y x' y' ↦ f x y + g x' y') μ₀ μ₁ =
      staticOT (fun x y ↦ f x y + g x y) μ₀ μ₁ := by
  simp only [generalStaticQOT_def, staticOT_def]
  refine iInf_congr fun γ ↦ iInf_congr fun hγ ↦ ?_
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  exact generalStaticQOTCost_add_split γ hf.aemeasurable hg.aemeasurable

/-- For a probability coupling `γ` and real-valued integrable functions `f, g : X → Y → ℝ`,
`realGeneralStaticQOTCost` with cost `f(x, y) + g(x', y')` reduces to `realStaticOTCost`. -/
theorem realGeneralStaticQOTCost_add_split {f g : X → Y → ℝ} (γ : Measure (X × Y))
    [IsProbabilityMeasure γ]
    (hf : Integrable (fun p : X × Y ↦ f p.1 p.2) γ)
    (hg : Integrable (fun p : X × Y ↦ g p.1 p.2) γ) :
    realGeneralStaticQOTCost (fun x y x' y' ↦ f x y + g x' y') γ =
      realStaticOTCost (fun x y ↦ f x y + g x y) γ := by
  have hprod : TauCeti.IsCoupling (γ.prod γ) γ γ := TauCeti.isCoupling_prod γ γ
  rw [realGeneralStaticQOTCost_def, realStaticOTCost_def,
    integral_add (hprod.integrable_comp_fst hf) (hprod.integrable_comp_snd hg),
    hprod.integral_comp_fst hf.1, hprod.integral_comp_snd hg.1, ← integral_add hf hg]

end StaticOT

/-! ### Section 3: Dynamic Optimal Transport (Benamou–Brenier Form, Eq. (3)) -/

section DynamicOT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- **Dynamic optimal transport** (Benamou–Brenier formulation):
the infimum of the kinetic action $\frac{1}{2} \int_0^1 \int \|v_t(x)\|^2 \, \mathrm{d}\nu_t(x) \,
\mathrm{d}t$ over narrowly continuous curves `ν : ℝ → FiniteMeasure E` on `[0, 1]` solving
`TauCeti.IsContinuityEquation (fun t ↦ (ν t : Measure E)) v 0 1` with `(ν 0 : Measure E) = μ₀`
and `(ν 1 : Measure E) = μ₁`. -/
def dynamicOT (μ₀ μ₁ : Measure E) : ℝ≥0∞ :=
  sInf {A : ℝ≥0∞ | ∃ (ν : ℝ → FiniteMeasure E) (v : ℝ → E → E),
    TauCeti.IsContinuityEquation (fun t ↦ (ν t : Measure E)) v 0 1 ∧
      ContinuousOn ν (Set.Icc 0 1) ∧
      (ν 0 : Measure E) = μ₀ ∧ (ν 1 : Measure E) = μ₁ ∧
      (1 / 2 : ℝ≥0∞) *
        ∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ x, ‖v t x‖ₑ ^ (2 : ℝ) ∂(ν t : Measure E) = A}

@[grind =]
theorem dynamicOT_def (μ₀ μ₁ : Measure E) :
    dynamicOT μ₀ μ₁ =
      sInf {A : ℝ≥0∞ | ∃ (ν : ℝ → FiniteMeasure E) (v : ℝ → E → E),
        TauCeti.IsContinuityEquation (fun t ↦ (ν t : Measure E)) v 0 1 ∧
          ContinuousOn ν (Set.Icc 0 1) ∧
          (ν 0 : Measure E) = μ₀ ∧ (ν 1 : Measure E) = μ₁ ∧
          (1 / 2 : ℝ≥0∞) *
            ∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ x, ‖v t x‖ₑ ^ (2 : ℝ) ∂(ν t : Measure E) = A} := (rfl)

private lemma one_half_ennreal_ne_zero : (1 / 2 : ℝ≥0∞) ≠ 0 := by norm_num

private lemma one_half_ennreal_ne_top : (1 / 2 : ℝ≥0∞) ≠ ∞ := by norm_num

/-- **Benamou–Brenier equivalence (`dynamicOT = (1 / 2) * W_2^2`)**: for any probability measures
`μ₀` and `μ₁` on a finite-dimensional real normed space `E`, `dynamicOT μ₀ μ₁` equals
`(1 / 2 : ℝ≥0∞) * TauCeti.wassersteinEDist 2 μ₀ μ₁ ^ (2 : ℝ)`. -/
theorem dynamicOT_eq_half_wassersteinEDist_sq (μ₀ μ₁ : Measure E)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] :
    dynamicOT μ₀ μ₁ = (1 / 2 : ℝ≥0∞) * TauCeti.wassersteinEDist 2 μ₀ μ₁ ^ (2 : ℝ) := by
  have h2_toReal : (2 : ℝ≥0∞).toReal = 2 := rfl
  have hbb := TauCeti.wassersteinEDist_rpow_eq_sInf_lintegral_isContinuityEquation
    (μ₀ := μ₀) (μ₁ := μ₁) (p := 2) one_le_two ENNReal.ofNat_ne_top
  rw [h2_toReal] at hbb
  set S : Set ℝ≥0∞ := {B | ∃ (ν : ℝ → FiniteMeasure E) (v : ℝ → E → E),
    TauCeti.IsContinuityEquation (fun t ↦ (ν t : Measure E)) v 0 1 ∧
      ContinuousOn ν (Set.Icc 0 1) ∧ (ν 0 : Measure E) = μ₀ ∧ (ν 1 : Measure E) = μ₁ ∧
      ∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ x, ‖v t x‖ₑ ^ (2 : ℝ) ∂(ν t : Measure E) = B}
  have hset : {A : ℝ≥0∞ | ∃ (ν : ℝ → FiniteMeasure E) (v : ℝ → E → E),
      TauCeti.IsContinuityEquation (fun t ↦ (ν t : Measure E)) v 0 1 ∧
        ContinuousOn ν (Set.Icc 0 1) ∧ (ν 0 : Measure E) = μ₀ ∧ (ν 1 : Measure E) = μ₁ ∧
        (1 / 2 : ℝ≥0∞) *
          ∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ x, ‖v t x‖ₑ ^ (2 : ℝ) ∂(ν t : Measure E) = A} =
      (fun B : ℝ≥0∞ ↦ (1 / 2 : ℝ≥0∞) * B) '' S := by
    ext A
    constructor
    · rintro ⟨ν, v, hce, hcont, h0, h1, rfl⟩
      exact ⟨_, ⟨ν, v, hce, hcont, h0, h1, rfl⟩, rfl⟩
    · rintro ⟨B, ⟨ν, v, hce, hcont, h0, h1, rfl⟩, rfl⟩
      exact ⟨ν, v, hce, hcont, h0, h1, rfl⟩
  rw [dynamicOT_def, hset, hbb]
  refine le_antisymm ?_ ?_
  · rw [mul_comm (1 / 2 : ℝ≥0∞),
      ← ENNReal.div_le_iff one_half_ennreal_ne_zero one_half_ennreal_ne_top]
    refine le_sInf fun B hB ↦ ?_
    rw [ENNReal.div_le_iff one_half_ennreal_ne_zero one_half_ennreal_ne_top, mul_comm]
    exact sInf_le ⟨B, hB, rfl⟩
  · refine le_sInf ?_
    rintro _ ⟨B, hB, rfl⟩
    exact mul_le_mul_right (sInf_le hB) (1 / 2 : ℝ≥0∞)

/-- **Static–dynamic OT equivalence** with half-squared-distance cost `(1 / 2) ‖x - y‖²`: for
probability measures `μ₀` and `μ₁` on a finite-dimensional real normed space `E`, `dynamicOT μ₀ μ₁`
equals `staticOT` with quadratic cost `fun x y ↦ (1 / 2 : ℝ≥0∞) * edist x y ^ (2 : ℝ)`. -/
theorem dynamicOT_eq_staticOT (μ₀ μ₁ : Measure E)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] :
    dynamicOT μ₀ μ₁ = staticOT (fun x y : E ↦ (1 / 2 : ℝ≥0∞) * edist x y ^ (2 : ℝ)) μ₀ μ₁ := by
  rw [dynamicOT_eq_half_wassersteinEDist_sq μ₀ μ₁,
    ← staticOT_edist_sq_eq_wassersteinEDist_sq measurable_edist μ₀ μ₁,
    staticOT_const_mul one_half_ennreal_ne_zero one_half_ennreal_ne_top]

end DynamicOT

/-! ### Section 3: Travelling Dirac and Dynamic OT Between Dirac Measures -/

section TravellingDirac

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The displacement interpolation (travelling Dirac path) `x_t = (1 - t) • x₀ + t • x₁`. -/
@[expose]
def travellingDirac (x₀ x₁ : E) (t : ℝ) : E := (1 - t) • x₀ + t • x₁

@[grind =]
theorem travellingDirac_def (x₀ x₁ : E) (t : ℝ) :
    travellingDirac x₀ x₁ t = (1 - t) • x₀ + t • x₁ := rfl

@[simp]
theorem travellingDirac_zero (x₀ x₁ : E) : travellingDirac x₀ x₁ 0 = x₀ := by simp [travellingDirac]

@[simp]
theorem travellingDirac_one (x₀ x₁ : E) : travellingDirac x₀ x₁ 1 = x₁ := by simp [travellingDirac]

/-- Affine rearrangement `travellingDirac x₀ x₁ t = x₀ + t • (x₁ - x₀)`. -/
theorem travellingDirac_eq_add_smul_sub (x₀ x₁ : E) (t : ℝ) :
    travellingDirac x₀ x₁ t = x₀ + t • (x₁ - x₀) := by
  rw [travellingDirac_def, sub_smul, one_smul, smul_sub]; abel

/-- The time derivative of `travellingDirac x₀ x₁` at every `t : ℝ` is `x₁ - x₀`. -/
theorem hasDerivAt_travellingDirac (x₀ x₁ : E) (t : ℝ) :
    HasDerivAt (travellingDirac x₀ x₁) (x₁ - x₀) t := by
  unfold travellingDirac
  exact ((((hasDerivAt_id' t).const_sub 1).smul_const x₀).add
    ((hasDerivAt_id' t).smul_const x₁)).congr_deriv (by simp [neg_add_eq_sub])

@[simp]
theorem deriv_travellingDirac (x₀ x₁ : E) (t : ℝ) :
    deriv (travellingDirac x₀ x₁) t = x₁ - x₀ :=
  (hasDerivAt_travellingDirac x₀ x₁ t).deriv

/-- `travellingDirac x₀ x₁` is smooth (`ContDiff ℝ n`). -/
theorem contDiff_travellingDirac (x₀ x₁ : E) {n : WithTop ℕ∞} :
    ContDiff ℝ n (travellingDirac x₀ x₁) :=
  ((contDiff_const.sub contDiff_id).smul contDiff_const).add (contDiff_id.smul contDiff_const)

/-- The kinetic action `(1 / 2) * ∫₀¹ ‖deriv (travellingDirac x₀ x₁) t‖² dt` is
`(1 / 2) * ‖x₁ - x₀‖²`. -/
theorem travellingDirac_kineticAction (x₀ x₁ : E) :
    (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, ‖deriv (travellingDirac x₀ x₁) t‖ ^ 2) =
      (1 / 2 : ℝ) * ‖x₁ - x₀‖ ^ 2 := by simp

/-- The moving Dirac measure `t ↦ Measure.dirac (travellingDirac x₀ x₁ t)` solves the continuity
equation `TauCeti.IsContinuityEquation` on `(0, 1)` with constant velocity `x₁ - x₀`. -/
theorem isContinuityEquation_travellingDirac [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (x₀ x₁ : E) :
    TauCeti.IsContinuityEquation (fun t ↦ Measure.dirac (travellingDirac x₀ x₁ t))
      (fun _ _ ↦ x₁ - x₀) 0 1 := by
  have hc : ContDiff ℝ 1 (travellingDirac x₀ x₁) := contDiff_travellingDirac x₀ x₁
  exact TauCeti.isContinuityEquation_dirac hc.continuous.measurable
    hc.contDiffOn.absolutelyContinuousOnInterval measurable_const
    (.of_forall fun t _ ↦ hasDerivAt_travellingDirac x₀ x₁ t)

end TravellingDirac

section TravellingDiracOptimality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Exact kinetic-energy decomposition for curves connecting `x₀` to `x₁`.** For any `C¹` curve
`x : ℝ → E` in a real inner product space with `x 0 = x₀` and `x 1 = x₁`, its kinetic action
decomposes as `(1 / 2) ‖x₁ - x₀‖² + (1 / 2) ∫₀¹ ‖deriv x t - (x₁ - x₀)‖² dt`. -/
theorem kineticAction_eq_travellingDirac_add_sq_sub {x : ℝ → E} {x₀ x₁ : E}
    (hx : ContDiff ℝ 1 x) (hx0 : x 0 = x₀) (hx1 : x 1 = x₁) :
    (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, ‖deriv x t‖ ^ 2) =
      (1 / 2 : ℝ) * ‖x₁ - x₀‖ ^ 2 +
        (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, ‖deriv x t - (x₁ - x₀)‖ ^ 2) := by
  have hderiv_cont : Continuous (deriv x) :=
    (hx.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hinner_FTC : ∫ t in (0 : ℝ)..1, inner ℝ (deriv x t) (x₁ - x₀) = ‖x₁ - x₀‖ ^ 2 := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s ↦ inner ℝ (x s) (x₁ - x₀)) (inner ℝ (deriv x t) (x₁ - x₀)) t := by
      intro t _
      have hxt : HasDerivAt x (deriv x t) t := (hx.differentiable one_ne_zero t).hasDerivAt
      simpa using hxt.inner ℝ (hasDerivAt_const t (x₁ - x₀))
    have hint : IntervalIntegrable (fun t ↦ inner ℝ (deriv x t) (x₁ - x₀)) volume 0 1 :=
      (hderiv_cont.inner continuous_const).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, hx1, hx0,
      ← inner_sub_left, real_inner_self_eq_norm_sq]
  have h1 : IntervalIntegrable (fun t ↦ ‖deriv x t‖ ^ 2) volume 0 1 :=
    (hderiv_cont.norm.pow 2).intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun t ↦ 2 * inner ℝ (deriv x t) (x₁ - x₀)) volume 0 1 :=
    (continuous_const.mul (hderiv_cont.inner continuous_const)).intervalIntegrable 0 1
  have h3 : IntervalIntegrable (fun _ : ℝ ↦ ‖x₁ - x₀‖ ^ 2) volume 0 1 :=
    intervalIntegrable_const
  have h_expand : (∫ t in (0 : ℝ)..1, ‖deriv x t - (x₁ - x₀)‖ ^ 2) =
      (∫ t in (0 : ℝ)..1, ‖deriv x t‖ ^ 2) - ‖x₁ - x₀‖ ^ 2 := by
    have hpt : (fun t ↦ ‖deriv x t - (x₁ - x₀)‖ ^ 2) =
        fun t ↦ (‖deriv x t‖ ^ 2 - 2 * inner ℝ (deriv x t) (x₁ - x₀)) + ‖x₁ - x₀‖ ^ 2 := by
      ext t
      rw [norm_sub_sq_real]
    rw [hpt, intervalIntegral.integral_add (h1.sub h2) h3,
      intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, hinner_FTC]
    simp only [sub_zero, one_smul]
    ring
  rw [h_expand]
  ring

/-- **Optimality of the travelling Dirac path.** Among all `C¹` curves `x : ℝ → E` with `x 0 = x₀`
and `x 1 = x₁`, `travellingDirac x₀ x₁` minimizes the kinetic action
`(1 / 2) * ∫₀¹ ‖deriv x t‖² dt`, with minimum value `(1 / 2) * ‖x₁ - x₀‖²`. -/
theorem travellingDirac_kineticAction_le {x : ℝ → E} {x₀ x₁ : E}
    (hx : ContDiff ℝ 1 x) (hx0 : x 0 = x₀) (hx1 : x 1 = x₁) :
    (1 / 2 : ℝ) * ‖x₁ - x₀‖ ^ 2 ≤ (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, ‖deriv x t‖ ^ 2) := by
  rw [kineticAction_eq_travellingDirac_add_sq_sub hx hx0 hx1]
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..1, ‖deriv x t - (x₁ - x₀)‖ ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  linarith

/-- The travelling Dirac kinetic action `(1 / 2) * ‖x₁ - x₀‖²` is the least value of the kinetic
action over all `C¹` curves connecting `x₀` to `x₁`. -/
theorem isLeast_travellingDirac_kineticAction (x₀ x₁ : E) :
    IsLeast ((fun x : ℝ → E ↦ (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, ‖deriv x t‖ ^ 2) ''
        {x | ContDiff ℝ 1 x ∧ x 0 = x₀ ∧ x 1 = x₁})
      ((1 / 2 : ℝ) * ‖x₁ - x₀‖ ^ 2) := by
  refine ⟨⟨travellingDirac x₀ x₁,
    ⟨contDiff_travellingDirac x₀ x₁, travellingDirac_zero x₀ x₁, travellingDirac_one x₀ x₁⟩,
    travellingDirac_kineticAction x₀ x₁⟩, ?_⟩
  rintro _ ⟨x, ⟨hx, hx0, hx1⟩, rfl⟩
  exact travellingDirac_kineticAction_le hx hx0 hx1

end TravellingDiracOptimality

end Papers.arxiv_2609_20008
