module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Ali Farzin, Yuen-Man Pun, Philipp
   Braun, Iman Shames, "Spherical-Design Oracles for Zeroth-Order Optimisation: Deterministic,
   Variance-Free Gradient Estimation", arXiv:2610.24373v1, https://arxiv.org/abs/2610.24373v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SphericalDesign.Basic
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.Calculus.Taylor
import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList

/-!
# Core Definitions, Standing Assumptions, Spherical Designs, and Taylor Remainders

Foundational definitions and analytic infrastructure for `arXiv:2610.24373v1`
(*"Spherical-Design Oracles for Zeroth-Order Optimisation: Deterministic, Variance-Free
Gradient Estimation"*):

1. **Standing assumptions and smooth regions**: `fStar`, `IsSmoothObjective` (`ass:smooth`),
   `sublevelSet`, `smoothRegion` (`\mathcal{M}`), `derivBound` (`M_j`), `HasFiniteDerivBounds`
   (`ass:finite-M-base`, `ass:finite-M`), and coercivity compactness (`L646`).
2. **Finite-difference and gradient oracles**: `centralDiff`, `forwardDiff`, `designOracle`
   (`eq:base-oracle`), `forwardDesignOracle`, `higherOrderOracle` (`eq:ho-oracle`),
   `gaussianOracle`, `gaussianBatchMeasure`, and `sphereOracle`.
3. **Spherical designs on `ℝ^d`**: `IsSphericalDesignVec` (`def:design`) and its equivalence
   `isSphericalDesignVec_iff_quadrature` with `Quadrature.IsSphericalDesign`.
4. **Directional Taylor remainders**: iterated directional derivative formula along affine lines
   and Lagrange-remainder identities for central, forward, and higher-order differences.

## Main declarations

* `Papers.arxiv_2610_24373.IsSmoothObjective`, `Papers.arxiv_2610_24373.sublevelSet`,
  `Papers.arxiv_2610_24373.smoothRegion`, `Papers.arxiv_2610_24373.derivBound`,
  `Papers.arxiv_2610_24373.HasFiniteDerivBounds`.
* `Papers.arxiv_2610_24373.centralDiff`, `Papers.arxiv_2610_24373.forwardDiff`,
  `Papers.arxiv_2610_24373.designOracle`, `Papers.arxiv_2610_24373.forwardDesignOracle`,
  `Papers.arxiv_2610_24373.higherOrderOracle`, `Papers.arxiv_2610_24373.gaussianOracle`,
  `Papers.arxiv_2610_24373.sphereOracle`.
* `Papers.arxiv_2610_24373.IsSphericalDesignVec`,
  `Papers.arxiv_2610_24373.isSphericalDesignVec_iff_quadrature`.
* `Papers.arxiv_2610_24373.centralDiff_taylor_third`,
  `Papers.arxiv_2610_24373.centralDiff_taylor_fifth`,
  `Papers.arxiv_2610_24373.taylor_lagrange_line`.

## Source correspondence

* `v2_MP_sphere.tex`:
  `\label{ass:smooth}`, `\label{eq:cdiff-error}`.

## Formalization notes

None in this module; see `Papers/arxiv_2610_24373/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric MvPolynomial ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ContDiff RealInnerProductSpace Topology

namespace Papers.arxiv_2610_24373

/-! ### 1. Standing Objective Assumptions, Sublevel Regions, and Derivative Bounds -/

section ObjectiveAndRegions

variable {d : ℕ}

/-- Infimal objective value `f^\star = \inf_{x \in \mathbb{R}^d} f(x)`. -/
def fStar (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  sInf (Set.range f)

theorem fStar_def (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    fStar f = sInf (Set.range f) := by
  rfl

theorem fStar_le {f : EuclideanSpace ℝ (Fin d) → ℝ} (hbdd : BddBelow (Set.range f))
    (x : EuclideanSpace ℝ (Fin d)) : fStar f ≤ f x :=
  csInf_le hbdd ⟨x, rfl⟩

/-- Smoothness objective predicate: `f : \mathbb{R}^d \to \mathbb{R}` is `C^p` (`p \ge 2`),
bounded below, and has `L`-Lipschitz gradient. -/
def IsSmoothObjective (p : ℕ) (L : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  2 ≤ p ∧ ContDiff ℝ p f ∧ BddBelow (Set.range f) ∧
    TauCeti.HasLipschitzGrad L f (gradient f)

theorem isSmoothObjective_def (p : ℕ) (L : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsSmoothObjective p L f =
      (2 ≤ p ∧ ContDiff ℝ p f ∧ BddBelow (Set.range f) ∧
        TauCeti.HasLipschitzGrad L f (gradient f)) := by
  rfl

@[simp]
theorem isSmoothObjective_iff {p : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsSmoothObjective p L f ↔
      2 ≤ p ∧ ContDiff ℝ p f ∧ BddBelow (Set.range f) ∧
        TauCeti.HasLipschitzGrad L f (gradient f) :=
  Iff.rfl

theorem isSmoothObjective_of_lipschitz_grad {p : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hp : 2 ≤ p) (hf : ContDiff ℝ p f)
    (hbdd : BddBelow (Set.range f)) (hL : 0 ≤ L)
    (hlip : ∀ x y : EuclideanSpace ℝ (Fin d), ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖) :
    IsSmoothObjective p L f := by
  refine ⟨hp, hf, hbdd, hL, fun x ↦ ?_, hlip⟩
  have hp0 : p ≠ 0 := by omega
  have hdiff : DifferentiableAt ℝ f x :=
    (hf.differentiable (by exact_mod_cast hp0)).differentiableAt
  refine hdiff.hasGradientAt.hasFDerivAt.congr_fderiv ?_
  ext v
  simp

namespace IsSmoothObjective

variable {p : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}

theorem two_le (h : IsSmoothObjective p L f) : 2 ≤ p := h.1

theorem contDiff (h : IsSmoothObjective p L f) : ContDiff ℝ p f := h.2.1

theorem contDiff_of_le (h : IsSmoothObjective p L f) {m : ℕ} (hm : m ≤ p) :
    ContDiff ℝ m f :=
  h.contDiff.of_le (by exact_mod_cast hm)

theorem differentiable (h : IsSmoothObjective p L f) : Differentiable ℝ f := by
  have hp0 : p ≠ 0 := by have := h.two_le; omega
  exact h.contDiff.differentiable (by exact_mod_cast hp0)

theorem hasGradientAt (h : IsSmoothObjective p L f) (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt f (gradient f x) x :=
  (h.differentiable x).hasGradientAt

theorem bddBelow (h : IsSmoothObjective p L f) : BddBelow (Set.range f) := h.2.2.1

theorem hasLipschitzGrad (h : IsSmoothObjective p L f) :
    TauCeti.HasLipschitzGrad L f (gradient f) :=
  h.2.2.2

theorem nonneg_L (h : IsSmoothObjective p L f) : 0 ≤ L := h.hasLipschitzGrad.nonneg

theorem lipschitz_grad (h : IsSmoothObjective p L f) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖ :=
  h.hasLipschitzGrad.lipschitz x y

theorem fStar_le (h : IsSmoothObjective p L f) (x : EuclideanSpace ℝ (Fin d)) :
    fStar f ≤ f x :=
  Papers.arxiv_2610_24373.fStar_le h.bddBelow x

end IsSmoothObjective

/-- Sublevel set `\{y \in \mathbb{R}^d : f(y) \le f(x_0) + \Delta_0\}`. -/
def sublevelSet (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (Δ₀ : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | f y ≤ f x₀ + Δ₀}

theorem sublevelSet_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (Δ₀ : ℝ) :
    sublevelSet f x₀ Δ₀ = {y | f y ≤ f x₀ + Δ₀} := by
  rfl

@[simp]
theorem mem_sublevelSet_iff {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ y : EuclideanSpace ℝ (Fin d)} {Δ₀ : ℝ} :
    y ∈ sublevelSet f x₀ Δ₀ ↔ f y ≤ f x₀ + Δ₀ :=
  Iff.rfl

theorem mem_sublevelSet_self {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (x₀ : EuclideanSpace ℝ (Fin d)) {Δ₀ : ℝ} (hΔ : 0 ≤ Δ₀) :
    x₀ ∈ sublevelSet f x₀ Δ₀ := by
  simp [hΔ]

theorem sublevelSet_nonempty {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (x₀ : EuclideanSpace ℝ (Fin d)) {Δ₀ : ℝ} (hΔ : 0 ≤ Δ₀) :
    (sublevelSet f x₀ Δ₀).Nonempty :=
  ⟨x₀, mem_sublevelSet_self x₀ hΔ⟩

/-- Closed `r`-thickening `\mathcal{M}(x_0, \Delta_0, r)` of `sublevelSet f x₀ Δ₀`. -/
def smoothRegion (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (Δ₀ r : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | Metric.infDist x (sublevelSet f x₀ Δ₀) ≤ r}

theorem smoothRegion_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (Δ₀ r : ℝ) :
    smoothRegion f x₀ Δ₀ r = {x | Metric.infDist x (sublevelSet f x₀ Δ₀) ≤ r} := by
  rfl

@[simp]
theorem mem_smoothRegion_iff {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ x : EuclideanSpace ℝ (Fin d)} {Δ₀ r : ℝ} :
    x ∈ smoothRegion f x₀ Δ₀ r ↔ Metric.infDist x (sublevelSet f x₀ Δ₀) ≤ r :=
  Iff.rfl

theorem sublevelSet_subset_smoothRegion {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {Δ₀ r : ℝ} (hr : 0 ≤ r) :
    sublevelSet f x₀ Δ₀ ⊆ smoothRegion f x₀ Δ₀ r := by
  intro y hy
  rw [mem_smoothRegion_iff, Metric.infDist_zero_of_mem hy]
  exact hr

theorem mem_smoothRegion_self {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (x₀ : EuclideanSpace ℝ (Fin d)) {Δ₀ r : ℝ} (hΔ : 0 ≤ Δ₀) (hr : 0 ≤ r) :
    x₀ ∈ smoothRegion f x₀ Δ₀ r :=
  sublevelSet_subset_smoothRegion hr (mem_sublevelSet_self x₀ hΔ)

theorem smoothRegion_mono_margin {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {Δ₁ Δ₂ r : ℝ} (hΔ₁ : 0 ≤ Δ₁) (hle : Δ₁ ≤ Δ₂) :
    smoothRegion f x₀ Δ₁ r ⊆ smoothRegion f x₀ Δ₂ r := by
  intro x hx
  have hsub : sublevelSet f x₀ Δ₁ ⊆ sublevelSet f x₀ Δ₂ := fun y hy ↦ by
    simp only [mem_sublevelSet_iff] at hy ⊢
    linarith
  have hinf := Metric.infDist_le_infDist_of_subset hsub (sublevelSet_nonempty x₀ hΔ₁) (x := x)
  exact hinf.trans hx

theorem smoothRegion_mono_radius {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {Δ₀ r₁ r₂ : ℝ} (hle : r₁ ≤ r₂) :
    smoothRegion f x₀ Δ₀ r₁ ⊆ smoothRegion f x₀ Δ₀ r₂ :=
  fun _ hx ↦ hx.trans hle

theorem add_mem_smoothRegion_of_mem_sublevelSet {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ y v : EuclideanSpace ℝ (Fin d)} {Δ₀ r : ℝ}
    (hy : y ∈ sublevelSet f x₀ Δ₀) (hv : ‖v‖ ≤ r) :
    y + v ∈ smoothRegion f x₀ Δ₀ r := by
  rw [mem_smoothRegion_iff]
  have hle : Metric.infDist (y + v) (sublevelSet f x₀ Δ₀) ≤ dist (y + v) y :=
    Metric.infDist_le_dist_of_mem hy
  rw [dist_eq_norm, add_sub_cancel_left] at hle
  exact hle.trans hv

theorem add_mem_smoothRegion_add {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ x v : EuclideanSpace ℝ (Fin d)} {Δ₀ r₁ r₂ : ℝ}
    (hx : x ∈ smoothRegion f x₀ Δ₀ r₁) (hv : ‖v‖ ≤ r₂) :
    x + v ∈ smoothRegion f x₀ Δ₀ (r₁ + r₂) := by
  rw [mem_smoothRegion_iff] at hx ⊢
  have htri : Metric.infDist (x + v) (sublevelSet f x₀ Δ₀) ≤
      Metric.infDist x (sublevelSet f x₀ Δ₀) + dist (x + v) x :=
    Metric.infDist_le_infDist_add_dist
  rw [dist_eq_norm, add_sub_cancel_left] at htri
  linarith

/-- Higher-order derivative supremum
`M_j(x_0, \Delta_0, r) = \sup_{x \in \mathcal{M}} \Vert D^j f(x)\Vert`. -/
def derivBound (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (Δ₀ r : ℝ) (j : ℕ) : ℝ :=
  sSup ((fun x ↦ ‖iteratedFDeriv ℝ j f x‖) '' smoothRegion f x₀ Δ₀ r)

theorem derivBound_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (Δ₀ r : ℝ) (j : ℕ) :
    derivBound f x₀ Δ₀ r j =
      sSup ((fun x ↦ ‖iteratedFDeriv ℝ j f x‖) '' smoothRegion f x₀ Δ₀ r) := by
  rfl

/-- Local finiteness of higher-order derivative norms of orders `2 \le j \le p` on
`\mathcal{M}(x_0, \Delta_0, r)`. -/
def HasFiniteDerivBounds (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (Δ₀ r : ℝ) (p : ℕ) : Prop :=
  ∀ j : ℕ, 2 ≤ j → j ≤ p →
    BddAbove ((fun x ↦ ‖iteratedFDeriv ℝ j f x‖) '' smoothRegion f x₀ Δ₀ r)

theorem hasFiniteDerivBounds_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (Δ₀ r : ℝ) (p : ℕ) :
    HasFiniteDerivBounds f x₀ Δ₀ r p =
      (∀ j : ℕ, 2 ≤ j → j ≤ p →
        BddAbove ((fun x ↦ ‖iteratedFDeriv ℝ j f x‖) '' smoothRegion f x₀ Δ₀ r)) := by
  rfl

@[simp]
theorem hasFiniteDerivBounds_iff {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {Δ₀ r : ℝ} {p : ℕ} :
    HasFiniteDerivBounds f x₀ Δ₀ r p ↔
      ∀ j : ℕ, 2 ≤ j → j ≤ p →
        BddAbove ((fun x ↦ ‖iteratedFDeriv ℝ j f x‖) '' smoothRegion f x₀ Δ₀ r) :=
  Iff.rfl

theorem HasFiniteDerivBounds.of_le_order {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {Δ₀ r : ℝ} {p q : ℕ}
    (h : HasFiniteDerivBounds f x₀ Δ₀ r p) (hqp : q ≤ p) :
    HasFiniteDerivBounds f x₀ Δ₀ r q :=
  fun j hj₂ hjq ↦ h j hj₂ (hjq.trans hqp)

theorem HasFiniteDerivBounds.mono_radius {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {Δ₀ r₁ r₂ : ℝ} {p : ℕ}
    (h : HasFiniteDerivBounds f x₀ Δ₀ r₂ p) (hle : r₁ ≤ r₂) :
    HasFiniteDerivBounds f x₀ Δ₀ r₁ p :=
  fun j hj₂ hjp ↦ (h j hj₂ hjp).mono (Set.image_mono (smoothRegion_mono_radius hle))

theorem HasFiniteDerivBounds.mono_margin {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {Δ₁ Δ₂ r : ℝ} {p : ℕ}
    (h : HasFiniteDerivBounds f x₀ Δ₂ r p) (hΔ₁ : 0 ≤ Δ₁) (hle : Δ₁ ≤ Δ₂) :
    HasFiniteDerivBounds f x₀ Δ₁ r p :=
  fun j hj₂ hjp ↦ (h j hj₂ hjp).mono (Set.image_mono (smoothRegion_mono_margin hΔ₁ hle))

theorem derivBound_nonneg (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (Δ₀ r : ℝ) (j : ℕ) :
    0 ≤ derivBound f x₀ Δ₀ r j :=
  Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ norm_nonneg _

theorem norm_iteratedFDeriv_le_derivBound {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ x : EuclideanSpace ℝ (Fin d)} {Δ₀ r : ℝ} {p j : ℕ}
    (hfin : HasFiniteDerivBounds f x₀ Δ₀ r p) (hj₂ : 2 ≤ j) (hjp : j ≤ p)
    (hx : x ∈ smoothRegion f x₀ Δ₀ r) :
    ‖iteratedFDeriv ℝ j f x‖ ≤ derivBound f x₀ Δ₀ r j :=
  le_csSup (hfin j hj₂ hjp) ⟨x, hx, rfl⟩

theorem derivBound_mono_margin {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {Δ₁ Δ₂ r : ℝ} {p j : ℕ}
    (hΔ₁ : 0 ≤ Δ₁) (hle : Δ₁ ≤ Δ₂) (hr : 0 ≤ r)
    (hfin : HasFiniteDerivBounds f x₀ Δ₂ r p) (hj₂ : 2 ≤ j) (hjp : j ≤ p) :
    derivBound f x₀ Δ₁ r j ≤ derivBound f x₀ Δ₂ r j := by
  refine csSup_le_csSup (hfin j hj₂ hjp) ?_ ?_
  · exact ⟨‖iteratedFDeriv ℝ j f x₀‖, x₀, mem_smoothRegion_self x₀ hΔ₁ hr, rfl⟩
  · exact Set.image_mono (smoothRegion_mono_margin hΔ₁ hle)

theorem derivBound_mono_radius {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {Δ₀ r₁ r₂ : ℝ} {p j : ℕ}
    (hΔ : 0 ≤ Δ₀) (hr₁ : 0 ≤ r₁) (hle : r₁ ≤ r₂)
    (hfin : HasFiniteDerivBounds f x₀ Δ₀ r₂ p) (hj₂ : 2 ≤ j) (hjp : j ≤ p) :
    derivBound f x₀ Δ₀ r₁ j ≤ derivBound f x₀ Δ₀ r₂ j := by
  refine csSup_le_csSup (hfin j hj₂ hjp) ?_ ?_
  · exact ⟨‖iteratedFDeriv ℝ j f x₀‖, x₀, mem_smoothRegion_self x₀ hΔ hr₁, rfl⟩
  · exact Set.image_mono (smoothRegion_mono_radius hle)

/-- Coercive continuous objectives have compact thickened sublevel regions
`\mathcal{M}(x_0, \Delta_0, r)` for all `0 \le \Delta_0` and `r`. -/
theorem isCompact_smoothRegion_of_tendsto_cocompact {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f) (hcoerc : Tendsto f (cocompact (EuclideanSpace ℝ (Fin d))) atTop)
    (x₀ : EuclideanSpace ℝ (Fin d)) {Δ₀ : ℝ} (hΔ : 0 ≤ Δ₀) (r : ℝ) :
    IsCompact (smoothRegion f x₀ Δ₀ r) := by
  have hsub_closed : IsClosed (sublevelSet f x₀ Δ₀) := isClosed_Iic.preimage hf_cont
  have hsub_bdd : Bornology.IsBounded (sublevelSet f x₀ Δ₀) := by
    obtain ⟨K, hK_cpt, hK_mem⟩ :=
      (hasBasis_cocompact.tendsto_iff atTop_basis).mp hcoerc (f x₀ + Δ₀ + 1) trivial
    rw [isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin d))]
    obtain ⟨R, hR⟩ := hK_cpt.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
    refine ⟨max R 0, fun y hy ↦ ?_⟩
    by_contra hnot
    have hyK : y ∉ K := fun hyk ↦
      hnot (closedBall_subset_closedBall (le_max_left R 0) (hR hyk))
    have hgt := hK_mem y hyK
    simp only [mem_sublevelSet_iff, mem_Ici] at hy hgt
    linarith
  have hsub_cpt : IsCompact (sublevelSet f x₀ Δ₀) :=
    Metric.isCompact_of_isClosed_isBounded hsub_closed hsub_bdd
  have hreg_closed : IsClosed (smoothRegion f x₀ Δ₀ r) :=
    isClosed_Iic.preimage (Metric.continuous_infDist_pt (sublevelSet f x₀ Δ₀))
  obtain ⟨R, hR⟩ := hsub_cpt.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  have hreg_bdd : Bornology.IsBounded (smoothRegion f x₀ Δ₀ r) := by
    rw [isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin d))]
    refine ⟨max (R + r + 1) 0, fun x hx ↦ ?_⟩
    obtain ⟨y, hy, hdist⟩ :=
      Metric.exists_mem_closure_infDist_eq_dist (sublevelSet_nonempty x₀ hΔ) x
    rw [hsub_closed.closure_eq] at hy
    have hxy : dist x y ≤ r := by
      rw [← hdist]
      exact hx
    have hyR : dist y 0 ≤ R := hR hy
    have hx0 : dist x 0 ≤ R + r + 1 := (dist_triangle x y 0).trans (by linarith)
    exact mem_closedBall.mpr (hx0.trans (le_max_left _ _))
  exact Metric.isCompact_of_isClosed_isBounded hreg_closed hreg_bdd

/-- Coercive `C^p` objectives satisfy `HasFiniteDerivBounds` for every `x_0`,
`\Delta_0 \ge 0`, and `r`. -/
theorem hasFiniteDerivBounds_of_tendsto_cocompact {p : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ p f) (hcoerc : Tendsto f (cocompact (EuclideanSpace ℝ (Fin d))) atTop)
    (x₀ : EuclideanSpace ℝ (Fin d)) {Δ₀ : ℝ} (hΔ : 0 ≤ Δ₀) (r : ℝ) :
    HasFiniteDerivBounds f x₀ Δ₀ r p := by
  intro j _ hjp
  have hK := isCompact_smoothRegion_of_tendsto_cocompact hf.continuous hcoerc x₀ hΔ r
  have hcont : Continuous (fun x ↦ ‖iteratedFDeriv ℝ j f x‖) :=
    (hf.continuous_iteratedFDeriv (by exact_mod_cast hjp)).norm
  exact hK.bddAbove_image hcont.continuousOn

end ObjectiveAndRegions

/-! ### 2. Finite Differences and Deterministic / Randomised Gradient Oracles -/

section Oracles

variable {d : ℕ}

/-- Central finite-difference slope `(f(x + \mu u) - f(x - \mu u)) / (2 \mu)`. -/
def centralDiff (f : EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℝ)
    (x u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (f (x + μ • u) - f (x - μ • u)) / (2 * μ)

theorem centralDiff_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℝ)
    (x u : EuclideanSpace ℝ (Fin d)) :
    centralDiff f μ x u = (f (x + μ • u) - f (x - μ • u)) / (2 * μ) := by
  rfl

@[simp]
theorem centralDiff_zero_radius (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x u : EuclideanSpace ℝ (Fin d)) : centralDiff f 0 x u = 0 := by
  simp [centralDiff_def]

@[simp]
theorem centralDiff_neg_dir (f : EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℝ)
    (x u : EuclideanSpace ℝ (Fin d)) :
    centralDiff f μ x (-u) = -centralDiff f μ x u := by
  simp only [centralDiff_def, smul_neg, ← sub_eq_add_neg, sub_neg_eq_add]
  rw [← neg_div, neg_sub]

theorem centralDiff_neg_fun (f : EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℝ)
    (x u : EuclideanSpace ℝ (Fin d)) :
    centralDiff (-f) μ x u = -centralDiff f μ x u := by
  simp only [centralDiff_def, Pi.neg_apply]
  ring

/-- Forward finite-difference slope `(f(x + \mu u) - f(x)) / \mu`. -/
def forwardDiff (f : EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℝ)
    (x u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (f (x + μ • u) - f x) / μ

theorem forwardDiff_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℝ)
    (x u : EuclideanSpace ℝ (Fin d)) :
    forwardDiff f μ x u = (f (x + μ • u) - f x) / μ := by
  rfl

@[simp]
theorem forwardDiff_zero_radius (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x u : EuclideanSpace ℝ (Fin d)) : forwardDiff f 0 x u = 0 := by
  simp [forwardDiff_def]

/-- Central-difference spherical-design gradient oracle `\widehat{g}(x)`. -/
def designOracle {N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ((d : ℝ) / (N : ℝ)) • ∑ i : Fin N, centralDiff f μ x (u i) • u i

theorem designOracle_def {N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    designOracle u f μ x =
      ((d : ℝ) / (N : ℝ)) • ∑ i : Fin N, centralDiff f μ x (u i) • u i := by
  rfl

theorem designOracle_eq {N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    designOracle u f μ x =
      ((d : ℝ) / (2 * (N : ℝ) * μ)) •
        ∑ i : Fin N, (f (x + μ • u i) - f (x - μ • u i)) • u i := by
  rw [designOracle_def]
  simp_rw [centralDiff_def, div_eq_inv_mul, mul_smul, ← Finset.smul_sum, smul_smul]
  congr 1
  ring

@[simp]
theorem designOracle_zero_radius {N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    designOracle u f 0 x = 0 := by
  simp [designOracle_def]

/-- Forward-difference spherical-design gradient oracle. -/
def forwardDesignOracle {N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ((d : ℝ) / (N : ℝ)) • ∑ i : Fin N, forwardDiff f μ x (u i) • u i

theorem forwardDesignOracle_def {N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    forwardDesignOracle u f μ x =
      ((d : ℝ) / (N : ℝ)) • ∑ i : Fin N, forwardDiff f μ x (u i) • u i := by
  rfl

@[simp]
theorem forwardDesignOracle_zero_radius {N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    forwardDesignOracle u f 0 x = 0 := by
  simp [forwardDesignOracle_def]

/-- Higher-order radial-stencil spherical-design gradient oracle `\widehat{g}^{(p)}(x)`. -/
def higherOrderOracle {N R : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin d))
    (ρ c : Fin R → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ((d : ℝ) / ((N : ℝ) * μ)) •
    ∑ i : Fin N, ∑ r : Fin R, (c r * f (x + (μ * ρ r) • u i)) • u i

theorem higherOrderOracle_def {N R : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin d))
    (ρ c : Fin R → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    higherOrderOracle u ρ c f μ x =
      ((d : ℝ) / ((N : ℝ) * μ)) •
        ∑ i : Fin N, ∑ r : Fin R, (c r * f (x + (μ * ρ r) • u i)) • u i := by
  rfl

@[simp]
theorem higherOrderOracle_zero_radius {N R : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin d))
    (ρ c : Fin R → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    higherOrderOracle u ρ c f 0 x = 0 := by
  simp [higherOrderOracle_def]

/-- Specializing `higherOrderOracle` to the `2`-point symmetric stencil `\rho = \pm 1`,
`c = \pm 1/2` recovers `designOracle`. -/
theorem higherOrderOracle_centralDiff_eq {N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    higherOrderOracle u ![1, -1] ![2⁻¹, -2⁻¹] f μ x = designOracle u f μ x := by
  rw [higherOrderOracle_def, designOracle_eq]
  have hsum (i : Fin N) :
      (∑ r : Fin 2, (![2⁻¹, -2⁻¹] r * f (x + (μ * ![1, -1] r) • u i)) • u i) =
        (2⁻¹ : ℝ) • ((f (x + μ • u i) - f (x - μ • u i)) • u i) := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_neg_one,
      neg_smul, ← sub_eq_add_neg, smul_smul, ← add_smul]
    congr 1
    ring
  simp_rw [hsum, ← Finset.smul_sum, smul_smul]
  congr 1
  ring

/-- Central-difference Gaussian zeroth-order gradient oracle for `m` directions
`u : Fin m → \mathbb{R}^d`. -/
def gaussianOracle {m : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (u : Fin m → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (m : ℝ)⁻¹ • ∑ j : Fin m, centralDiff f μ x (u j) • u j

theorem gaussianOracle_def {m : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (u : Fin m → EuclideanSpace ℝ (Fin d)) :
    gaussianOracle f μ x u = (m : ℝ)⁻¹ • ∑ j : Fin m, centralDiff f μ x (u j) • u j := by
  rfl

@[simp]
theorem gaussianOracle_zero_radius {m : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (u : Fin m → EuclideanSpace ℝ (Fin d)) :
    gaussianOracle f 0 x u = 0 := by
  simp [gaussianOracle_def]

/-- Product probability measure of `m` i.i.d. standard Gaussian directions
`\mathcal{N}(0, I_d)` in `\mathbb{R}^d`. -/
def gaussianBatchMeasure (d m : ℕ) : Measure (Fin m → EuclideanSpace ℝ (Fin d)) :=
  Measure.pi (fun _ : Fin m ↦ ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)))

theorem gaussianBatchMeasure_def (d m : ℕ) :
    gaussianBatchMeasure d m =
      Measure.pi (fun _ : Fin m ↦ ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  rfl

instance instIsProbabilityMeasureGaussianBatchMeasure (d m : ℕ) :
    IsProbabilityMeasure (gaussianBatchMeasure d m) := by
  rw [gaussianBatchMeasure_def]
  infer_instance

/-- Central-difference unit-sphere zeroth-order gradient oracle for `m`
directions `u : Fin m → \mathbb{S}^{d-1}`. -/
def sphereOracle {m : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin d))
    (u : Fin m → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    EuclideanSpace ℝ (Fin d) :=
  ((d : ℝ) / (m : ℝ)) •
    ∑ j : Fin m, centralDiff f μ x (u j : EuclideanSpace ℝ (Fin d)) •
      (u j : EuclideanSpace ℝ (Fin d))

theorem sphereOracle_def {m : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin d))
    (u : Fin m → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    sphereOracle f μ x u =
      ((d : ℝ) / (m : ℝ)) •
        ∑ j : Fin m, centralDiff f μ x (u j : EuclideanSpace ℝ (Fin d)) •
          (u j : EuclideanSpace ℝ (Fin d)) := by
  rfl

@[simp]
theorem sphereOracle_zero_radius {m : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d))
    (u : Fin m → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    sphereOracle f 0 x u = 0 := by
  simp [sphereOracle_def]

end Oracles

/-! ### 3. Spherical `t`-Designs on `ℝ^d` and Bridge to `Quadrature.IsSphericalDesign` -/

section SphericalDesign

/-- Spherical `t`-design predicate: `u : Fin N → \mathbb{R}^d` (`d \ge 1`,
`N \ge 1`, `\Vert u_i\Vert = 1`) if equal-weight averaging over `u` matches the normalized uniform
sphere integral `\int_{\mathbb{S}^{d-1}} P(v)\,d\sigma(v)` for every polynomial `P` of total
degree at most `t`. -/
def IsSphericalDesignVec {d N : ℕ} (t : ℕ) (u : Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  1 ≤ d ∧ 1 ≤ N ∧ (∀ i : Fin N, ‖u i‖ = 1) ∧
    ∀ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ t →
      (N : ℝ)⁻¹ * ∑ i : Fin N, MvPolynomial.eval (fun j ↦ u i j) P =
        ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          MvPolynomial.eval (fun j ↦ (v : EuclideanSpace ℝ (Fin d)) j) P
            ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))

theorem isSphericalDesignVec_def {d N : ℕ} (t : ℕ) (u : Fin N → EuclideanSpace ℝ (Fin d)) :
    IsSphericalDesignVec t u =
      (1 ≤ d ∧ 1 ≤ N ∧ (∀ i : Fin N, ‖u i‖ = 1) ∧
        ∀ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ t →
          (N : ℝ)⁻¹ * ∑ i : Fin N, MvPolynomial.eval (fun j ↦ u i j) P =
            ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
              MvPolynomial.eval (fun j ↦ (v : EuclideanSpace ℝ (Fin d)) j) P
                ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) := by
  rfl

@[simp]
theorem isSphericalDesignVec_iff {d N : ℕ} {t : ℕ}
    {u : Fin N → EuclideanSpace ℝ (Fin d)} :
    IsSphericalDesignVec t u ↔
      1 ≤ d ∧ 1 ≤ N ∧ (∀ i : Fin N, ‖u i‖ = 1) ∧
        ∀ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ t →
          (N : ℝ)⁻¹ * ∑ i : Fin N, MvPolynomial.eval (fun j ↦ u i j) P =
            ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
              MvPolynomial.eval (fun j ↦ (v : EuclideanSpace ℝ (Fin d)) j) P
                ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) :=
  Iff.rfl

namespace IsSphericalDesignVec

variable {d N t : ℕ} {u : Fin N → EuclideanSpace ℝ (Fin d)}

theorem one_le_dim (h : IsSphericalDesignVec t u) : 1 ≤ d := h.1

theorem one_le_card (h : IsSphericalDesignVec t u) : 1 ≤ N := h.2.1

theorem norm_eq_one (h : IsSphericalDesignVec t u) (i : Fin N) : ‖u i‖ = 1 := h.2.2.1 i

theorem mem_sphere (h : IsSphericalDesignVec t u) (i : Fin N) :
    u i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  mem_sphere_zero_iff_norm.mpr (h.norm_eq_one i)

theorem integral_eq_avg (h : IsSphericalDesignVec t u) (P : MvPolynomial (Fin d) ℝ)
    (hP : P.totalDegree ≤ t) :
    ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        MvPolynomial.eval (fun j ↦ (v : EuclideanSpace ℝ (Fin d)) j) P
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) =
      (N : ℝ)⁻¹ * ∑ i : Fin N, MvPolynomial.eval (fun j ↦ u i j) P :=
  (h.2.2.2 P hP).symm

theorem mono (h : IsSphericalDesignVec t u) {s : ℕ} (hst : s ≤ t) :
    IsSphericalDesignVec s u :=
  ⟨h.1, h.2.1, h.2.2.1, fun P hP ↦ h.2.2.2 P (hP.trans hst)⟩

end IsSphericalDesignVec

/-- Equivalence between `IsSphericalDesignVec` on `\mathbb{R}^d` (`d \ge 1`) and
`Quadrature.IsSphericalDesign (d - 1)` under the canonical coordinate transport
`Fin d \simeq Fin ((d - 1) + 1)`. -/
theorem isSphericalDesignVec_iff_quadrature {d N t : ℕ} (hd : 1 ≤ d)
    {u : Fin N → EuclideanSpace ℝ (Fin d)} (hu : ∀ i : Fin N, ‖u i‖ = 1) :
    IsSphericalDesignVec t u ↔
      Quadrature.IsSphericalDesign (d - 1) t (fun i : Fin N ↦
        ⟨LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (by omega : d = d - 1 + 1)) (u i),
          mem_sphere_zero_iff_norm.mpr (by simp [hu i])⟩) := by
  let e : Fin d ≃ Fin (d - 1 + 1) := finCongr (by omega)
  let L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d - 1 + 1)) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  let S_map : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → Quadrature.UnitSphere (d - 1) :=
    Subtype.map L fun x hx ↦ by simpa using hx
  have hS_cont : Continuous S_map :=
    (L.continuous.comp continuous_subtype_val).subtype_mk _
  have hS_map :
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map S_map =
        Quadrature.sphereProbMeasure (d - 1) := by
    rw [Quadrature.sphereProbMeasure_def]
    exact L.map_uniformSphereMeasure
  constructor
  · intro hdes
    rw [Quadrature.isSphericalDesign_iff]
    refine ⟨hdes.one_le_card, fun Q hQ ↦ ?_⟩
    let P : MvPolynomial (Fin d) ℝ := MvPolynomial.rename e.symm Q
    have hP_deg : P.totalDegree ≤ t :=
      (MvPolynomial.totalDegree_rename_le e.symm Q).trans hQ
    have hPQ_eval (x : EuclideanSpace ℝ (Fin d)) :
        MvPolynomial.eval (fun j ↦ x j) P = MvPolynomial.eval (fun k ↦ (L x) k) Q := by
      rw [MvPolynomial.eval_rename]
      congr 1
    have hint_eq :
        ∫ y, MvPolynomial.sphereEval Q y ∂(Quadrature.sphereProbMeasure (d - 1)) =
          ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            MvPolynomial.eval (fun j ↦ (v : EuclideanSpace ℝ (Fin d)) j) P
              ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
      rw [← hS_map, integral_map hS_cont.measurable.aemeasurable
        ((MvPolynomial.sphereEval Q).continuous.aestronglyMeasurable)]
      refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
      dsimp only
      rw [MvPolynomial.sphereEval_apply, hPQ_eval (v : EuclideanSpace ℝ (Fin d))]
      rfl
    rw [hint_eq, ← hdes.2.2.2 P hP_deg]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MvPolynomial.sphereEval_apply, hPQ_eval (u i)]
  · intro hquad
    rw [Quadrature.isSphericalDesign_iff] at hquad
    refine ⟨hd, hquad.1, hu, fun P hP ↦ ?_⟩
    let Q : MvPolynomial (Fin (d - 1 + 1)) ℝ := MvPolynomial.rename e P
    have hQ_deg : Q.totalDegree ≤ t :=
      (MvPolynomial.totalDegree_rename_le e P).trans hP
    have hQP_eval (x : EuclideanSpace ℝ (Fin d)) :
        MvPolynomial.eval (fun k ↦ (L x) k) Q = MvPolynomial.eval (fun j ↦ x j) P := by
      rw [MvPolynomial.eval_rename]
      congr 1
    have hint_eq :
        ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            MvPolynomial.eval (fun j ↦ (v : EuclideanSpace ℝ (Fin d)) j) P
              ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) =
          ∫ y, MvPolynomial.sphereEval Q y ∂(Quadrature.sphereProbMeasure (d - 1)) := by
      rw [← hS_map, integral_map hS_cont.measurable.aemeasurable
        ((MvPolynomial.sphereEval Q).continuous.aestronglyMeasurable)]
      refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
      dsimp only
      rw [MvPolynomial.sphereEval_apply]
      exact (hQP_eval (v : EuclideanSpace ℝ (Fin d))).symm
    rw [hint_eq, hquad.2 Q hQ_deg]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MvPolynomial.sphereEval_apply]
    exact (hQP_eval (u i)).symm

end SphericalDesign

/-! ### 4. Directional Iterated Derivatives and Taylor–Lagrange Remainder Lemmas -/

section TaylorLine

variable {d : ℕ}

/-- Along any affine line `s \mapsto x + s \cdot u`, the `k`-th univariate iterated derivative of
`s \mapsto f(x + s \cdot u)` equals the `k`-th Fréchet derivative of `f` evaluated at
`(u, \dots, u)`. -/
theorem iteratedDeriv_line_eq_iteratedFDeriv {n k : ℕ} (hkn : k ≤ n)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ n f)
    (x u : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ f (x + t • u)) s =
      iteratedFDeriv ℝ k f (x + s • u) (fun _ ↦ u) := by
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) u
  have hφ : ∀ t : ℝ, HasFDerivAt (fun r : ℝ ↦ x + r • u) L t := fun t ↦ by
    simpa [L, ContinuousLinearMap.smulRight_apply] using
      ((hasFDerivAt_id t).smul_const u).const_add x
  have hfk : ContDiff ℝ k (fun r : ℝ ↦ f (x + r • u)) :=
    (hf.of_le (by exact_mod_cast hkn)).comp (by fun_prop)
  rw [iteratedDeriv_eq_iteratedFDeriv,
    ← TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv hfk (fun _ : Fin k ↦ (1 : ℝ)) s]
  change TauCeti.iteratedFDerivAlong ℝ (List.ofFn (fun _ : Fin k ↦ (1 : ℝ)))
      (fun r ↦ f (x + r • u)) s = _
  rw [TauCeti.iteratedFDerivAlong_comp_of_hasFDerivAt hφ hf
      (List.ofFn (fun _ : Fin k ↦ (1 : ℝ))) (by simp [hkn]) s]
  have hlist :
      (List.ofFn (fun _ : Fin k ↦ (1 : ℝ))).map L = List.ofFn (fun _ : Fin k ↦ u) := by
    simp [L]
  rw [hlist, TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv (hf.of_le (by exact_mod_cast hkn))]

/-- Finite-order Lagrange Taylor remainder along `s \mapsto f(x + s \cdot u)` for nonzero step
`t \ne 0` and `1 \le p`. -/
theorem taylor_lagrange_line {p : ℕ} (hp : 1 ≤ p)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ p f)
    (x u : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : t ≠ 0) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      f (x + t • u) =
        (∑ k ∈ Finset.range p,
          (t ^ k / (Nat.factorial k : ℝ)) * iteratedFDeriv ℝ k f x (fun _ ↦ u)) +
        (t ^ p / (Nat.factorial p : ℝ)) * iteratedFDeriv ℝ p f (x + (θ * t) • u) (fun _ ↦ u) := by
  let g : ℝ → ℝ := fun s ↦ f (x + s • u)
  have hg : ContDiff ℝ p g := hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hg_on : ContDiffOn ℝ ((p - 1 : ℕ) + 1) g (Set.uIcc 0 t) := by
    rw [show ((p - 1 : ℕ) + 1 : WithTop ℕ∞) = (p : WithTop ℕ∞) by norm_cast; omega]
    exact hg.contDiffOn
  obtain ⟨ξ, hξ, hrem⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (f := g) (x₀ := 0) (x := t) (n := p - 1)
      ht.symm hg_on
  rw [show p - 1 + 1 = p by omega] at hrem
  have hsub : f (x + t • u) =
      taylorWithinEval g (p - 1) (Set.uIcc 0 t) 0 t +
        iteratedDeriv p g ξ * (t - 0) ^ p / (Nat.factorial p : ℝ) := by
    change g t = _
    linarith [hrem]
  have hu : UniqueDiffOn ℝ (Set.uIcc 0 t) := uniqueDiffOn_uIcc ht.symm
  have htay : taylorWithinEval g (p - 1) (Set.uIcc 0 t) 0 t =
      ∑ k ∈ Finset.range p,
        (t ^ k / (Nat.factorial k : ℝ)) * iteratedFDeriv ℝ k f x (fun _ ↦ u) := by
    rw [taylor_within_apply, show p - 1 + 1 = p by omega]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < p := Finset.mem_range.mp hk
    have hderiv_within :
        iteratedDerivWithin k g (Set.uIcc 0 t) 0 = iteratedDeriv k g 0 := by
      rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDerivWithin_eq_iteratedFDerivWithin,
        iteratedFDerivWithin_eq_iteratedFDeriv hu (hg.of_le (by exact_mod_cast hk_lt.le)).contDiffAt
          (Set.left_mem_uIcc)]
    rw [hderiv_within, iteratedDeriv_line_eq_iteratedFDeriv hk_lt.le hf x u 0, zero_smul, add_zero,
      sub_zero, smul_eq_mul, div_eq_inv_mul]
  rw [htay, iteratedDeriv_line_eq_iteratedFDeriv le_rfl hf x u ξ, sub_zero] at hsub
  have hθ : ξ / t ∈ Set.Ioo (0 : ℝ) 1 := by
    rcases lt_or_gt_of_ne ht with ht_neg | ht_pos
    · rw [Set.uIoo_of_ge ht_neg.le] at hξ
      exact ⟨div_pos_of_neg_of_neg hξ.2 ht_neg, (div_lt_one_of_neg ht_neg).mpr hξ.1⟩
    · rw [Set.uIoo_of_le ht_pos.le] at hξ
      exact ⟨div_pos hξ.1 ht_pos, (div_lt_one ht_pos).mpr hξ.2⟩
  refine ⟨ξ / t, hθ, ?_⟩
  rw [div_mul_cancel₀ _ ht]
  convert hsub using 2
  ring

private lemma line_fderiv1 {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Differentiable ℝ f)
    (x u : EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ 1 f x (fun _ ↦ u) = ⟪gradient f x, u⟫ := by
  have hg : HasGradientAt f (gradient f x) x := (hf x).hasGradientAt
  have hf_fderiv : fderiv ℝ f x = innerSL ℝ (gradient f x) :=
    (hasGradientAt_iff_hasFDerivAt.mp hg).fderiv
  rw [iteratedFDeriv_one_apply, hf_fderiv, innerSL_apply_apply]

private lemma line_fderiv0 {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (x u : EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ 0 f x (fun _ ↦ u) = f x := by
  simp [iteratedFDeriv_zero_apply]

private lemma taylor_sum_three (c : ℕ → ℝ) (t : ℝ) :
    ∑ k ∈ Finset.range 3, (t ^ k / (Nat.factorial k : ℝ)) * c k =
      c 0 + t * c 1 + (t ^ 2 / 2) * c 2 := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [Nat.factorial]

private lemma taylor_sum_five (c : ℕ → ℝ) (t : ℝ) :
    ∑ k ∈ Finset.range 5, (t ^ k / (Nat.factorial k : ℝ)) * c k =
      c 0 + t * c 1 + (t ^ 2 / 2) * c 2 + (t ^ 3 / 6) * c 3 + (t ^ 4 / 24) * c 4 := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [Nat.factorial]

/-- Central-difference third-order Lagrange remainder: for `f \in C^3` and `\mu > 0`, there
exists `\xi \in (-\mu, \mu)`
with `D_\mu f(x; u) = \langle \nabla f(x), u\rangle + \frac{\mu^2}{6} D^3 f(x + \xi u)[u,u,u]`. -/
theorem centralDiff_taylor_third {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 3 f) (x u : EuclideanSpace ℝ (Fin d)) {μ : ℝ} (hμ : 0 < μ) :
    ∃ ξ ∈ Set.Ioo (-μ) μ,
      centralDiff f μ x u =
        ⟪gradient f x, u⟫ +
          (μ ^ 2 / 6) * iteratedFDeriv ℝ 3 f (x + ξ • u) (fun _ ↦ u) := by
  have hf_diff : Differentiable ℝ f := hf.differentiable (by norm_num)
  obtain ⟨θ₁, hθ₁, hplus⟩ := taylor_lagrange_line (p := 3) (by norm_num) hf x u hμ.ne'
  obtain ⟨θ₂, hθ₂, hminus⟩ :=
    taylor_lagrange_line (p := 3) (by norm_num) hf x u (neg_ne_zero.mpr hμ.ne')
  rw [taylor_sum_three, line_fderiv0, line_fderiv1 hf_diff] at hplus hminus
  have hdiff_eq :
      centralDiff f μ x u - ⟪gradient f x, u⟫ =
        (μ ^ 2 / 6) *
          ((iteratedFDeriv ℝ 3 f (x + (θ₁ * μ) • u) (fun _ ↦ u) +
            iteratedFDeriv ℝ 3 f (x + (θ₂ * -μ) • u) (fun _ ↦ u)) / 2) := by
    rw [neg_smul, ← sub_eq_add_neg] at hminus
    rw [centralDiff_def, hplus, hminus]
    norm_num [Nat.factorial]
    have hμne : μ ≠ 0 := hμ.ne'
    field_simp
    ring
  let φ : ℝ → ℝ := fun s ↦ iteratedFDeriv ℝ 3 f (x + s • u) (fun _ ↦ u)
  have hφ_cont : Continuous φ :=
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin d)) ℝ
      (fun _ ↦ u)).continuous.comp
      ((hf.continuous_iteratedFDeriv (m := 3) le_rfl).comp
        (continuous_const.add (continuous_id.smul continuous_const))))
  set a := θ₂ * -μ
  set b := θ₁ * μ
  have ha_mem : a ∈ Set.Ioo (-μ) 0 := ⟨by nlinarith [hθ₂.2], by nlinarith [hθ₂.1]⟩
  have hb_mem : b ∈ Set.Ioo 0 μ := ⟨by nlinarith [hθ₁.1], by nlinarith [hθ₁.2]⟩
  have hmid : (φ b + φ a) / 2 ∈ Set.uIcc (φ a) (φ b) := by
    rcases le_total (φ a) (φ b) with hle | hle
    · rw [Set.uIcc_of_le hle]; exact ⟨by linarith, by linarith⟩
    · rw [Set.uIcc_of_ge hle]; exact ⟨by linarith, by linarith⟩
  obtain ⟨ξ, hξ_uIcc, hξ_eq⟩ := intermediate_value_uIcc hφ_cont.continuousOn hmid
  have hξ_mem : ξ ∈ Set.Ioo (-μ) μ := by
    rw [Set.uIcc_of_le (ha_mem.2.le.trans hb_mem.1.le)] at hξ_uIcc
    exact ⟨lt_of_lt_of_le ha_mem.1 hξ_uIcc.1, lt_of_le_of_lt hξ_uIcc.2 hb_mem.2⟩
  refine ⟨ξ, hξ_mem, ?_⟩
  dsimp only [φ] at hξ_eq
  rw [← hξ_eq] at hdiff_eq
  linarith [hdiff_eq]

/-- Central-difference fifth-order Lagrange remainder: for `f \in C^5` and
`\mu > 0`, there exists `\theta \in (-\mu, \mu)` with
`D_\mu f(x; u) = \langle \nabla f(x), u\rangle + \frac{\mu^2}{6} D^3 f(x)[u^{\otimes 3}] +
\frac{\mu^4}{120} D^5 f(x + \theta u)[u^{\otimes 5}]`. -/
theorem centralDiff_taylor_fifth {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 5 f) (x u : EuclideanSpace ℝ (Fin d)) {μ : ℝ} (hμ : 0 < μ) :
    ∃ θ ∈ Set.Ioo (-μ) μ,
      centralDiff f μ x u =
        ⟪gradient f x, u⟫ +
          (μ ^ 2 / 6) * iteratedFDeriv ℝ 3 f x (fun _ ↦ u) +
          (μ ^ 4 / 120) * iteratedFDeriv ℝ 5 f (x + θ • u) (fun _ ↦ u) := by
  have hf_diff : Differentiable ℝ f := hf.differentiable (by norm_num)
  obtain ⟨θ₁, hθ₁, hplus⟩ := taylor_lagrange_line (p := 5) (by norm_num) hf x u hμ.ne'
  obtain ⟨θ₂, hθ₂, hminus⟩ :=
    taylor_lagrange_line (p := 5) (by norm_num) hf x u (neg_ne_zero.mpr hμ.ne')
  rw [taylor_sum_five, line_fderiv0, line_fderiv1 hf_diff] at hplus hminus
  have hdiff_eq :
      centralDiff f μ x u -
          (⟪gradient f x, u⟫ + (μ ^ 2 / 6) * iteratedFDeriv ℝ 3 f x (fun _ ↦ u)) =
        (μ ^ 4 / 120) *
          ((iteratedFDeriv ℝ 5 f (x + (θ₁ * μ) • u) (fun _ ↦ u) +
            iteratedFDeriv ℝ 5 f (x + (θ₂ * -μ) • u) (fun _ ↦ u)) / 2) := by
    rw [neg_smul, ← sub_eq_add_neg] at hminus
    rw [centralDiff_def, hplus, hminus]
    norm_num [Nat.factorial]
    have hμne : μ ≠ 0 := hμ.ne'
    field_simp
    ring
  let φ : ℝ → ℝ := fun s ↦ iteratedFDeriv ℝ 5 f (x + s • u) (fun _ ↦ u)
  have hφ_cont : Continuous φ :=
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 5 ↦ EuclideanSpace ℝ (Fin d)) ℝ
      (fun _ ↦ u)).continuous.comp
      ((hf.continuous_iteratedFDeriv (m := 5) le_rfl).comp
        (continuous_const.add (continuous_id.smul continuous_const))))
  set a := θ₂ * -μ
  set b := θ₁ * μ
  have ha_mem : a ∈ Set.Ioo (-μ) 0 := ⟨by nlinarith [hθ₂.2], by nlinarith [hθ₂.1]⟩
  have hb_mem : b ∈ Set.Ioo 0 μ := ⟨by nlinarith [hθ₁.1], by nlinarith [hθ₁.2]⟩
  have hmid : (φ b + φ a) / 2 ∈ Set.uIcc (φ a) (φ b) := by
    rcases le_total (φ a) (φ b) with hle | hle
    · rw [Set.uIcc_of_le hle]; exact ⟨by linarith, by linarith⟩
    · rw [Set.uIcc_of_ge hle]; exact ⟨by linarith, by linarith⟩
  obtain ⟨ξ, hξ_uIcc, hξ_eq⟩ := intermediate_value_uIcc hφ_cont.continuousOn hmid
  have hξ_mem : ξ ∈ Set.Ioo (-μ) μ := by
    rw [Set.uIcc_of_le (ha_mem.2.le.trans hb_mem.1.le)] at hξ_uIcc
    exact ⟨lt_of_lt_of_le ha_mem.1 hξ_uIcc.1, lt_of_le_of_lt hξ_uIcc.2 hb_mem.2⟩
  refine ⟨ξ, hξ_mem, ?_⟩
  dsimp only [φ] at hξ_eq
  rw [← hξ_eq] at hdiff_eq
  linarith [hdiff_eq]

/-- Pointwise third-order central-difference error bound: if
`\Vert D^3 f(x + s u)\Vert \le M_3` for all `s \in (-\mu, \mu)`, then
`\vert D_\mu f(x; u) - \langle \nabla f(x), u\rangle\vert \le`
`\frac{\mu^2}{6} M_3 \Vert u\Vert^3`. -/
theorem centralDiff_sub_inner_le {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 3 f) (x u : EuclideanSpace ℝ (Fin d)) {μ M₃ : ℝ} (hμ : 0 < μ)
    (hM₃ : ∀ s ∈ Set.Ioo (-μ) μ, ‖iteratedFDeriv ℝ 3 f (x + s • u)‖ ≤ M₃) :
    |centralDiff f μ x u - ⟪gradient f x, u⟫| ≤ (μ ^ 2 / 6) * M₃ * ‖u‖ ^ 3 := by
  obtain ⟨ξ, hξ, hrem⟩ := centralDiff_taylor_third hf x u hμ
  have hsub : centralDiff f μ x u - ⟪gradient f x, u⟫ =
      (μ ^ 2 / 6) * iteratedFDeriv ℝ 3 f (x + ξ • u) (fun _ ↦ u) := by
    linarith
  rw [hsub, abs_mul, abs_of_nonneg (by positivity)]
  have hop : |iteratedFDeriv ℝ 3 f (x + ξ • u) (fun _ ↦ u)| ≤ M₃ * ‖u‖ ^ 3 := by
    calc |iteratedFDeriv ℝ 3 f (x + ξ • u) (fun _ ↦ u)|
        = ‖iteratedFDeriv ℝ 3 f (x + ξ • u) (fun _ ↦ u)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖iteratedFDeriv ℝ 3 f (x + ξ • u)‖ * ∏ _ : Fin 3, ‖u‖ :=
          (iteratedFDeriv ℝ 3 f (x + ξ • u)).le_opNorm _
      _ = ‖iteratedFDeriv ℝ 3 f (x + ξ • u)‖ * ‖u‖ ^ 3 := by simp
      _ ≤ M₃ * ‖u‖ ^ 3 := mul_le_mul_of_nonneg_right (hM₃ ξ hξ) (by positivity)
  calc (μ ^ 2 / 6) * |iteratedFDeriv ℝ 3 f (x + ξ • u) (fun _ ↦ u)|
      ≤ (μ ^ 2 / 6) * (M₃ * ‖u‖ ^ 3) := mul_le_mul_of_nonneg_left hop (by positivity)
    _ = (μ ^ 2 / 6) * M₃ * ‖u‖ ^ 3 := by ring

/-- Forward-difference second-order Taylor remainder: for `f \in C^3` and `\mu > 0`, there
exists `\xi \in (0, \mu)`
with `forwardDiff f \mu x u = \langle \nabla f(x), u\rangle + \frac{\mu}{2} D^2 f(x)[u,u] +
\frac{\mu^2}{6} D^3 f(x + \xi u)[u,u,u]`. -/
theorem forwardDiff_taylor_second {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 3 f) (x u : EuclideanSpace ℝ (Fin d)) {μ : ℝ} (hμ : 0 < μ) :
    ∃ ξ ∈ Set.Ioo (0 : ℝ) μ,
      forwardDiff f μ x u =
        ⟪gradient f x, u⟫ +
          (μ / 2) * iteratedFDeriv ℝ 2 f x (fun _ ↦ u) +
          (μ ^ 2 / 6) * iteratedFDeriv ℝ 3 f (x + ξ • u) (fun _ ↦ u) := by
  have hf_diff : Differentiable ℝ f := hf.differentiable (by norm_num)
  obtain ⟨θ, hθ, hplus⟩ := taylor_lagrange_line (p := 3) (by norm_num) hf x u hμ.ne'
  rw [taylor_sum_three, line_fderiv0, line_fderiv1 hf_diff] at hplus
  refine ⟨θ * μ, ⟨mul_pos hθ.1 hμ, (mul_lt_iff_lt_one_left hμ).mpr hθ.2⟩, ?_⟩
  rw [forwardDiff_def, hplus, mul_comm θ μ]
  norm_num [Nat.factorial]
  have hμne : μ ≠ 0 := hμ.ne'
  field_simp
  ring

end TaylorLine

end Papers.arxiv_2610_24373

end
