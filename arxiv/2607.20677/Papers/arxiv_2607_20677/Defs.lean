module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Russell Luke, Titus Pinta, Qinyu Yan,
   "First-Order Analysis of Optimization in Uniformly Convex Metric Spaces: Directional
   Subderivatives and Basic Descent", arXiv:2607.20677 (v1), https://arxiv.org/abs/2607.20677.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Metric.UniformlyConvex
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

import Mathlib.Topology.Order.LiminfLimsup

/-!
# Core Definitions for Optimization in Uniformly Convex Metric Spaces

Core objects and elementary properties for `arXiv:2607.20677v1` (*First-Order Analysis of
Optimization in Uniformly Convex Metric Spaces: Directional Subderivatives and Basic Descent*
by D. Russell Luke, Titus Pinta, and Qinyu Yan), formalized under standard Lean axioms inside
`namespace Papers.arxiv_2607_20677`:

- Global, constrained, and local minimizer sets (`argmin`, `argminOn`, `minValOn`,
  `IsLocalMinimizer`) and extended-real embedding `ofRealFn`.
- Geodesic sub- and superslopes (`geodesicSubslope`, `geodesicSuperslope`), directional sub-
  and superderivatives (`dirSubderiv`, `dirSuperderiv`), directional subdifferentiability and
  superdifferentiability (`IsDirSubdiffAt`, `IsDirSuperdiffAt`), normalized directional sub- and
  superderivatives (`normDirSubderiv`, `normDirSuperderiv`), directional differentiability
  (`IsDirDiffAt`), radial directional differentiability (`HasRadialDirDerivAt`), and finite
  directional and normalized directional derivatives (`dirDeriv`, `normDirDeriv`), together with
  the elementary chain of inequalities (Eq. (11)).
- Basic descent sets (`descentSetOn`, `descentSet`, `smoothDescentSetOn`), Basic Descent sequences
  (`IsBDSequenceOn`, `IsBDSequence`, `ConvergesFinitelyOn`, `ConvergesFinitely`), geodesic $C^1$
  regularity and local uniform Lipschitz gradients (`IsGeodesicallyC1Along`, `IsGeodesicallyC1On`,
  `HasLocalUniformLipschitzGradOn`, `IsLocallyLSmoothOn`), steepness (`steepness`,
  `steepnessReal`), the Polyak-Łojasiewicz property (`IsPolyakLojasiewiczOn`), sufficient decrease
  and iterate stability (`IsSufficientDecreaseSeq`, `IsStableBDSeq`, `IsStepSquareBoundSeq`), and
  Section 4 step scaling intervals and approximate steepest-descent errors (`stepAlpha`,
  `stepBeta`, `feasibleStepInterval`, `admissibleStepInterval`, `IsSteepestDescentStep`,
  `IsRelApproxSteepestStep`, `steepestAbsError`).

## Main declarations

- **Minimizers & embedding**: `Papers.arxiv_2607_20677.ofRealFn`,
  `Papers.arxiv_2607_20677.argminOn`, `Papers.arxiv_2607_20677.argmin`,
  `Papers.arxiv_2607_20677.minValOn`, `Papers.arxiv_2607_20677.IsLocalMinimizer`.
- **Directional subderivatives & slopes**: `Papers.arxiv_2607_20677.diffQuotient`,
  `Papers.arxiv_2607_20677.geodesicSubslope`, `Papers.arxiv_2607_20677.geodesicSuperslope`,
  `Papers.arxiv_2607_20677.dirSubderiv`, `Papers.arxiv_2607_20677.dirSuperderiv`,
  `Papers.arxiv_2607_20677.IsDirSubdiffAt`, `Papers.arxiv_2607_20677.IsDirSuperdiffAt`,
  `Papers.arxiv_2607_20677.normDirSubderiv`, `Papers.arxiv_2607_20677.normDirSuperderiv`,
  `Papers.arxiv_2607_20677.IsDirDiffAt`, `Papers.arxiv_2607_20677.HasRadialDirDerivAt`,
  `Papers.arxiv_2607_20677.dirDeriv`, `Papers.arxiv_2607_20677.normDirDeriv`,
  `Papers.arxiv_2607_20677.elementary_deriv_chain`.
- **Basic descent, smoothness & steepness**: `Papers.arxiv_2607_20677.descentSetOn`,
  `Papers.arxiv_2607_20677.descentSet`, `Papers.arxiv_2607_20677.smoothDescentSetOn`,
  `Papers.arxiv_2607_20677.IsBDSequenceOn`, `Papers.arxiv_2607_20677.IsBDSequence`,
  `Papers.arxiv_2607_20677.ConvergesFinitelyOn`, `Papers.arxiv_2607_20677.ConvergesFinitely`,
  `Papers.arxiv_2607_20677.IsGeodesicallyC1Along`,
  `Papers.arxiv_2607_20677.IsGeodesicallyC1On`,
  `Papers.arxiv_2607_20677.HasLocalUniformLipschitzGradOn`,
  `Papers.arxiv_2607_20677.IsLocallyLSmoothOn`, `Papers.arxiv_2607_20677.steepness`,
  `Papers.arxiv_2607_20677.steepnessReal`, `Papers.arxiv_2607_20677.IsPolyakLojasiewiczOn`,
  `Papers.arxiv_2607_20677.IsSufficientDecreaseSeq`,
  `Papers.arxiv_2607_20677.IsStableBDSeq`, `Papers.arxiv_2607_20677.IsStepSquareBoundSeq`,
  `Papers.arxiv_2607_20677.stepAlpha`, `Papers.arxiv_2607_20677.stepBeta`,
  `Papers.arxiv_2607_20677.feasibleStepInterval`,
  `Papers.arxiv_2607_20677.admissibleStepInterval`,
  `Papers.arxiv_2607_20677.IsSteepestDescentStep`,
  `Papers.arxiv_2607_20677.IsRelApproxSteepestStep`,
  `Papers.arxiv_2607_20677.steepestAbsError`.

## Source correspondence

In `LukPinYan_arxiv.tex` (`arXiv:2607.20677v1`):
- Eq. (1) & lines 184–185: `ofRealFn`, `argminOn`, `argmin`, `minValOn`,
  `IsLocalMinimizer`.
- Algorithm 1 & Eq. (20): `descentSetOn`, `descentSet`, `IsBDSequenceOn`,
  `IsBDSequence`, `ConvergesFinitelyOn`, `ConvergesFinitely`.
- Definition 2.1: `geodesicSubslope`, `geodesicSuperslope`,
  `dirSubderiv`, `dirSuperderiv`, `IsDirSubdiffAt`, `IsDirSuperdiffAt`, `normDirSubderiv`,
  `normDirSuperderiv`, `IsDirDiffAt`, `HasRadialDirDerivAt`, `dirDeriv`, `normDirDeriv`.
- Eq. (11): `dirSubderiv_le_geodesicSubslope`,
  `geodesicSubslope_le_geodesicSuperslope`, `geodesicSuperslope_le_dirSuperderiv`,
  `elementary_deriv_chain`.
- Eq. (22) & Eq. (24): `IsGeodesicallyC1Along`,
  `IsGeodesicallyC1On`, `HasLocalUniformLipschitzGradOn`, `IsLocallyLSmoothOn`.
- Definition 3.8, Assumption 3.9: `steepness`, `steepnessReal`,
  `IsPolyakLojasiewiczOn`, `IsSufficientDecreaseSeq`, `IsStableBDSeq`, `IsStepSquareBoundSeq`.
- Eq. (36), Eq. (42):
  `smoothDescentSetOn`, `stepAlpha`, `stepBeta`, `feasibleStepInterval`, `admissibleStepInterval`,
  `IsSteepestDescentStep`, `IsRelApproxSteepestStep`, `steepestAbsError`.

## Formalization notes

None in the core definitions of this module; statement-level refinements in downstream theorems are
documented under `## Formalization Notes` in `Papers/arxiv_2607_20677/README.md`.
-/

public section

namespace Papers.arxiv_2607_20677

open Filter Metric Set
open scoped Topology ENNReal

/-! ### 1. Extended-Real Embedding and Minimizer Sets -/

section Minimizers

/-- Coerce a finite-valued function `f : G → ℝ` to `G → WithTop ℝ`. -/
def ofRealFn {G : Type*} (f : G → ℝ) : G → WithTop ℝ := fun x ↦ (f x : WithTop ℝ)

theorem ofRealFn_def {G : Type*} (f : G → ℝ) :
    ofRealFn f = fun x ↦ (f x : WithTop ℝ) := by rfl

@[simp] theorem ofRealFn_apply {G : Type*} (f : G → ℝ) (x : G) :
    ofRealFn f x = (f x : WithTop ℝ) := by rfl

@[simp] theorem effDom_ofRealFn {G : Type*} (f : G → ℝ) :
    effDom (ofRealFn f) = univ := by
  ext x
  simp [ofRealFn_apply]

theorem isProperFn_ofRealFn {G : Type*} [Nonempty G] (f : G → ℝ) :
    IsProperFn (ofRealFn f) := by
  rw [isProperFn_iff, effDom_ofRealFn]
  exact univ_nonempty

@[simp] theorem lowerLevelSet_ofRealFn {G : Type*} (f : G → ℝ) (α : ℝ) :
    lowerLevelSet (ofRealFn f) α = {x | f x ≤ α} := by
  ext x
  simp [ofRealFn_apply]

/-- The set `argmin_U(f)` of finite-valued minimizers of `f : G → WithTop ℝ` on `U ⊆ G`. -/
def argminOn {G : Type*} (U : Set G) (f : G → WithTop ℝ) : Set G :=
  {x ∈ U ∩ effDom f | ∀ y ∈ U, f x ≤ f y}

theorem argminOn_def {G : Type*} (U : Set G) (f : G → WithTop ℝ) :
    argminOn U f = {x ∈ U ∩ effDom f | ∀ y ∈ U, f x ≤ f y} := by rfl

theorem mem_argminOn_iff {G : Type*} {U : Set G} {f : G → WithTop ℝ} {x : G} :
    x ∈ argminOn U f ↔ (x ∈ U ∧ x ∈ effDom f) ∧ ∀ y ∈ U, f x ≤ f y := by rfl

/-- Characterization of `argminOn` for a finite-valued function `ofRealFn f`. -/
theorem mem_argminOn_ofRealFn_iff {G : Type*} {U : Set G} {f : G → ℝ} {x : G} :
    x ∈ argminOn U (ofRealFn f) ↔ x ∈ U ∧ ∀ y ∈ U, f x ≤ f y := by
  simp [mem_argminOn_iff]

/-- The set `argmin_G(f)` of global finite-valued minimizers of `f : G → WithTop ℝ`. -/
def argmin {G : Type*} (f : G → WithTop ℝ) : Set G :=
  argminOn univ f

theorem argmin_def {G : Type*} (f : G → WithTop ℝ) :
    argmin f = argminOn univ f := by rfl

theorem mem_argmin_iff {G : Type*} {f : G → WithTop ℝ} {x : G} :
    x ∈ argmin f ↔ x ∈ effDom f ∧ ∀ y : G, f x ≤ f y := by
  simp [argmin_def, mem_argminOn_iff]

/-- Characterization of `argmin` for a finite-valued function `ofRealFn f`. -/
theorem mem_argmin_ofRealFn_iff {G : Type*} {f : G → ℝ} {x : G} :
    x ∈ argmin (ofRealFn f) ↔ ∀ y : G, f x ≤ f y := by
  simp [argmin_def, mem_argminOn_iff]

/-- The infimum `inf_{x ∈ U} f(x)` of a real-valued function `f : G → ℝ` on `U` (equal to the
attained minimum value `min_U(f)` whenever `argminOn U (ofRealFn f)` is nonempty). -/
noncomputable def minValOn {G : Type*} (U : Set G) (f : G → ℝ) : ℝ :=
  sInf (f '' U)

theorem minValOn_def {G : Type*} (U : Set G) (f : G → ℝ) :
    minValOn U f = sInf (f '' U) := by rfl

/-- When `xStar ∈ argminOn U (ofRealFn f)`, `minValOn U f` equals `f xStar`. -/
theorem minValOn_eq_of_mem_argminOn {G : Type*} {U : Set G} {f : G → ℝ} {xStar : G}
    (hx : xStar ∈ argminOn U (ofRealFn f)) :
    minValOn U f = f xStar := by
  rw [mem_argminOn_ofRealFn_iff] at hx
  rw [minValOn_def]
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨f xStar, mem_image_of_mem f hx.1⟩ ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    exact hx.2 y hy
  · intro w hw
    exact ⟨f xStar, mem_image_of_mem f hx.1, hw⟩

/-- When `argminOn U (ofRealFn f)` is nonempty, `minValOn U f ≤ f y` for every `y ∈ U`. -/
theorem minValOn_le_of_mem {G : Type*} {U : Set G} {f : G → ℝ}
    (harg : (argminOn U (ofRealFn f)).Nonempty) {y : G} (hy : y ∈ U) :
    minValOn U f ≤ f y := by
  obtain ⟨xStar, hx⟩ := harg
  rw [minValOn_eq_of_mem_argminOn hx]
  exact (mem_argminOn_ofRealFn_iff.1 hx).2 y hy

/-- A point `xBar ∈ dom(f)` is a *local minimizer* of `f : G → WithTop ℝ` if there exists `r > 0`
such that `f xBar ≤ f y` for all `y` in the closed ball `B_r(xBar)`. -/
def IsLocalMinimizer {G : Type*} [MetricSpace G] (f : G → WithTop ℝ) (xBar : G) : Prop :=
  xBar ∈ effDom f ∧ ∃ r > 0, ∀ y ∈ closedBall xBar r, f xBar ≤ f y

theorem isLocalMinimizer_def {G : Type*} [MetricSpace G] (f : G → WithTop ℝ) (xBar : G) :
    IsLocalMinimizer f xBar =
      (xBar ∈ effDom f ∧ ∃ r > 0, ∀ y ∈ closedBall xBar r, f xBar ≤ f y) := by rfl

theorem isLocalMinimizer_iff {G : Type*} [MetricSpace G] {f : G → WithTop ℝ} {xBar : G} :
    IsLocalMinimizer f xBar ↔
      xBar ∈ effDom f ∧ ∃ r > 0, ∀ y ∈ closedBall xBar r, f xBar ≤ f y := by rfl

/-- Every global minimizer in `argmin f` is a local minimizer. -/
theorem mem_argmin_imp_isLocalMinimizer {G : Type*} [MetricSpace G] {f : G → WithTop ℝ} {xBar : G}
    (hx : xBar ∈ argmin f) : IsLocalMinimizer f xBar := by
  rw [mem_argmin_iff] at hx
  exact ⟨hx.1, 1, one_pos, fun y _ ↦ hx.2 y⟩

end Minimizers

/-! ### 2. Geodesic Slopes and Directional Sub- and Superderivatives -/

section DirectionalDerivatives

variable {G : Type*} [MetricSpace G] [IsUniquelyGeodesicSpace G]

/-- Difference quotient `((f (γ t)).toEReal - (f x).toEReal) / t` in `EReal` along a centered
geodesic `γ : CenteredGeodesic G x` at step `t : ℝ`. -/
noncomputable def diffQuotient (f : G → WithTop ℝ) (x : G) (γ : CenteredGeodesic G x)
    (t : ℝ) : EReal :=
  ((f (γ t)).toEReal - (f x).toEReal) / (t : EReal)

theorem diffQuotient_def (f : G → WithTop ℝ) (x : G) (γ : CenteredGeodesic G x) :
    diffQuotient f x γ = fun t ↦ ((f (γ t)).toEReal - (f x).toEReal) / (t : EReal) := by rfl

@[simp] theorem diffQuotient_apply (f : G → WithTop ℝ) (x : G) (γ : CenteredGeodesic G x)
    (t : ℝ) :
    diffQuotient f x γ t = ((f (γ t)).toEReal - (f x).toEReal) / (t : EReal) := by rfl

/-- Difference quotient of `ofRealFn f` as a coerced real quotient. -/
theorem diffQuotient_ofRealFn (f : G → ℝ) (x : G) (γ : CenteredGeodesic G x) (t : ℝ) :
    diffQuotient (ofRealFn f) x γ t = (((f (γ t) - f x) / t : ℝ) : EReal) := by
  rw [diffQuotient_apply, ofRealFn_apply, ofRealFn_apply, WithTop.toEReal_coe,
    WithTop.toEReal_coe, ← EReal.coe_sub, EReal.coe_div (f (γ t) - f x) t]

/-- The *geodesic subslope* `S⁻ f(x)[γ] := liminf_{t ↘ 0} (f(γ(t)) - f(x)) / t` in `EReal`. -/
noncomputable def geodesicSubslope (f : G → WithTop ℝ) (x : G)
    (γ : CenteredGeodesic G x) : EReal :=
  liminf (diffQuotient f x γ) (𝓝[>] (0 : ℝ))

theorem geodesicSubslope_def (f : G → WithTop ℝ) (x : G) (γ : CenteredGeodesic G x) :
    geodesicSubslope f x γ = liminf (diffQuotient f x γ) (𝓝[>] (0 : ℝ)) := by rfl

/-- The *geodesic superslope* `S⁺ f(x)[γ] := limsup_{t ↘ 0} (f(γ(t)) - f(x)) / t` in `EReal`. -/
noncomputable def geodesicSuperslope (f : G → WithTop ℝ) (x : G)
    (γ : CenteredGeodesic G x) : EReal :=
  limsup (diffQuotient f x γ) (𝓝[>] (0 : ℝ))

theorem geodesicSuperslope_def (f : G → WithTop ℝ) (x : G) (γ : CenteredGeodesic G x) :
    geodesicSuperslope f x γ = limsup (diffQuotient f x γ) (𝓝[>] (0 : ℝ)) := by rfl

/-- The *directional subderivative* `d⁻ f(x)[γ] := liminf_{η → γ} S⁻ f(x)[η]` in `EReal`. -/
noncomputable def dirSubderiv (f : G → WithTop ℝ) (x : G)
    (γ : CenteredGeodesic G x) : EReal :=
  liminf (geodesicSubslope f x) (𝓝 γ)

theorem dirSubderiv_def (f : G → WithTop ℝ) (x : G) (γ : CenteredGeodesic G x) :
    dirSubderiv f x γ = liminf (geodesicSubslope f x) (𝓝 γ) := by rfl

/-- The *directional superderivative* `d⁺ f(x)[γ] := limsup_{η → γ} S⁺ f(x)[η]` in `EReal`. -/
noncomputable def dirSuperderiv (f : G → WithTop ℝ) (x : G)
    (γ : CenteredGeodesic G x) : EReal :=
  limsup (geodesicSuperslope f x) (𝓝 γ)

theorem dirSuperderiv_def (f : G → WithTop ℝ) (x : G) (γ : CenteredGeodesic G x) :
    dirSuperderiv f x γ = limsup (geodesicSuperslope f x) (𝓝 γ) := by rfl

/-- `f` is *directionally subdifferentiable* at `x ∈ dom(f)` in direction `γ` if `d⁻ f(x)[γ]` and
`S⁻ f(x)[γ]` are finite and equal. -/
def IsDirSubdiffAt (f : G → WithTop ℝ) (x : G) (γ : CenteredGeodesic G x) : Prop :=
  x ∈ effDom f ∧ dirSubderiv f x γ = geodesicSubslope f x γ ∧
    dirSubderiv f x γ ≠ ⊥ ∧ dirSubderiv f x γ ≠ ⊤

theorem isDirSubdiffAt_iff {f : G → WithTop ℝ} {x : G} {γ : CenteredGeodesic G x} :
    IsDirSubdiffAt f x γ ↔
      x ∈ effDom f ∧ dirSubderiv f x γ = geodesicSubslope f x γ ∧
        dirSubderiv f x γ ≠ ⊥ ∧ dirSubderiv f x γ ≠ ⊤ := by rfl

/-- `f` is *directionally superdifferentiable* at `x ∈ dom(f)` in direction `γ` if `d⁺ f(x)[γ]` and
`S⁺ f(x)[γ]` are finite and equal. -/
def IsDirSuperdiffAt (f : G → WithTop ℝ) (x : G) (γ : CenteredGeodesic G x) : Prop :=
  x ∈ effDom f ∧ dirSuperderiv f x γ = geodesicSuperslope f x γ ∧
    dirSuperderiv f x γ ≠ ⊥ ∧ dirSuperderiv f x γ ≠ ⊤

theorem isDirSuperdiffAt_iff {f : G → WithTop ℝ} {x : G} {γ : CenteredGeodesic G x} :
    IsDirSuperdiffAt f x γ ↔
      x ∈ effDom f ∧ dirSuperderiv f x γ = geodesicSuperslope f x γ ∧
        dirSuperderiv f x γ ≠ ⊥ ∧ dirSuperderiv f x γ ≠ ⊤ := by rfl

/-- The *normalized directional subderivative* `D⁻ f(x)[γ] := d⁻ f(x)[γ] / d(γ(0), γ(1))` in
`EReal`. -/
noncomputable def normDirSubderiv (f : G → WithTop ℝ) (x : G)
    (γ : CenteredGeodesic G x) : EReal :=
  dirSubderiv f x γ / (dist (γ 0) (γ 1) : EReal)

theorem normDirSubderiv_def (f : G → WithTop ℝ) (x : G) (γ : CenteredGeodesic G x) :
    normDirSubderiv f x γ = dirSubderiv f x γ / (dist (γ 0) (γ 1) : EReal) := by rfl

/-- The *normalized directional superderivative* `D⁺ f(x)[γ] := d⁺ f(x)[γ] / d(γ(0), γ(1))` in
`EReal`. -/
noncomputable def normDirSuperderiv (f : G → WithTop ℝ) (x : G)
    (γ : CenteredGeodesic G x) : EReal :=
  dirSuperderiv f x γ / (dist (γ 0) (γ 1) : EReal)

theorem normDirSuperderiv_def (f : G → WithTop ℝ) (x : G) (γ : CenteredGeodesic G x) :
    normDirSuperderiv f x γ = dirSuperderiv f x γ / (dist (γ 0) (γ 1) : EReal) := by rfl

/-- `f` is *directionally differentiable* at `x ∈ dom(f)` in direction `γ` if `d⁺ f(x)[γ]` and
`d⁻ f(x)[γ]` coincide and are finite. -/
def IsDirDiffAt (f : G → WithTop ℝ) (x : G) (γ : CenteredGeodesic G x) : Prop :=
  x ∈ effDom f ∧ dirSuperderiv f x γ = dirSubderiv f x γ ∧
    dirSubderiv f x γ ≠ ⊥ ∧ dirSubderiv f x γ ≠ ⊤

theorem isDirDiffAt_iff {f : G → WithTop ℝ} {x : G} {γ : CenteredGeodesic G x} :
    IsDirDiffAt f x γ ↔
      x ∈ effDom f ∧ dirSuperderiv f x γ = dirSubderiv f x γ ∧
        dirSubderiv f x γ ≠ ⊥ ∧ dirSubderiv f x γ ≠ ⊤ := by rfl

/-- `f` is *radially directionally differentiable* at `x ∈ dom(f)` along `γ` if the one-sided
geodesic slopes `S⁺ f(x)[γ]` and `S⁻ f(x)[γ]` coincide and are finite. -/
def HasRadialDirDerivAt (f : G → WithTop ℝ) (x : G) (γ : CenteredGeodesic G x) : Prop :=
  x ∈ effDom f ∧ geodesicSuperslope f x γ = geodesicSubslope f x γ ∧
    geodesicSubslope f x γ ≠ ⊥ ∧ geodesicSubslope f x γ ≠ ⊤

theorem hasRadialDirDerivAt_iff {f : G → WithTop ℝ} {x : G}
    {γ : CenteredGeodesic G x} :
    HasRadialDirDerivAt f x γ ↔
      x ∈ effDom f ∧ geodesicSuperslope f x γ = geodesicSubslope f x γ ∧
        geodesicSubslope f x γ ≠ ⊥ ∧ geodesicSubslope f x γ ≠ ⊤ := by rfl

/-- The finite *directional derivative* `df(x)[γ] ∈ ℝ` (extracted from `S⁻ f(x)[γ]`, which equals
`S⁺ f(x)[γ]` when radially differentiable and equals `d⁻ f(x)[γ] = d⁺ f(x)[γ]` when directionally
differentiable). -/
noncomputable def dirDeriv (f : G → WithTop ℝ) (x : G) (γ : CenteredGeodesic G x) : ℝ :=
  (geodesicSubslope f x γ).toReal

theorem dirDeriv_def (f : G → WithTop ℝ) (x : G) (γ : CenteredGeodesic G x) :
    dirDeriv f x γ = (geodesicSubslope f x γ).toReal := by rfl

/-- The finite *normalized directional derivative* `Df(x)[γ] := df(x)[γ] / d(γ(0), γ(1)) ∈ ℝ`. -/
noncomputable def normDirDeriv (f : G → WithTop ℝ) (x : G) (γ : CenteredGeodesic G x) : ℝ :=
  dirDeriv f x γ / dist (γ 0) (γ 1)

theorem normDirDeriv_def (f : G → WithTop ℝ) (x : G) (γ : CenteredGeodesic G x) :
    normDirDeriv f x γ = dirDeriv f x γ / dist (γ 0) (γ 1) := by rfl

/-- First inequality of Eq. (11): `d⁻ f(x)[γ] ≤ S⁻ f(x)[γ]`. -/
theorem dirSubderiv_le_geodesicSubslope (f : G → WithTop ℝ) (x : G)
    (γ : CenteredGeodesic G x) :
    dirSubderiv f x γ ≤ geodesicSubslope f x γ := by
  rw [dirSubderiv_def, liminf_eq]
  exact sSup_le fun _ ha ↦ ha.self_of_nhds

/-- Second inequality of Eq. (11): `S⁻ f(x)[γ] ≤ S⁺ f(x)[γ]`. -/
theorem geodesicSubslope_le_geodesicSuperslope (f : G → WithTop ℝ) (x : G)
    (γ : CenteredGeodesic G x) :
    geodesicSubslope f x γ ≤ geodesicSuperslope f x γ := by
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  exact liminf_le_limsup

/-- Third inequality of Eq. (11): `S⁺ f(x)[γ] ≤ d⁺ f(x)[γ]`. -/
theorem geodesicSuperslope_le_dirSuperderiv (f : G → WithTop ℝ) (x : G)
    (γ : CenteredGeodesic G x) :
    geodesicSuperslope f x γ ≤ dirSuperderiv f x γ := by
  rw [dirSuperderiv_def, limsup_eq]
  exact le_sInf fun _ ha ↦ ha.self_of_nhds

/-- Full elementary chain (Eq. (11)):
`d⁻ f(x)[γ] ≤ S⁻ f(x)[γ] ≤ S⁺ f(x)[γ] ≤ d⁺ f(x)[γ]`. -/
theorem elementary_deriv_chain (f : G → WithTop ℝ) (x : G) (γ : CenteredGeodesic G x) :
    dirSubderiv f x γ ≤ geodesicSubslope f x γ ∧
      geodesicSubslope f x γ ≤ geodesicSuperslope f x γ ∧
      geodesicSuperslope f x γ ≤ dirSuperderiv f x γ :=
  ⟨dirSubderiv_le_geodesicSubslope f x γ,
    geodesicSubslope_le_geodesicSuperslope f x γ,
    geodesicSuperslope_le_dirSuperderiv f x γ⟩

/-- `dirSubderiv f x γ ≤ dirSuperderiv f x γ` for all `x` and `γ`. -/
theorem dirSubderiv_le_dirSuperderiv (f : G → WithTop ℝ) (x : G)
    (γ : CenteredGeodesic G x) :
    dirSubderiv f x γ ≤ dirSuperderiv f x γ :=
  (dirSubderiv_le_geodesicSubslope f x γ).trans
    ((geodesicSubslope_le_geodesicSuperslope f x γ).trans
      (geodesicSuperslope_le_dirSuperderiv f x γ))

/-- Under `HasRadialDirDerivAt f x γ`, `geodesicSubslope f x γ = (dirDeriv f x γ : EReal)`. -/
theorem HasRadialDirDerivAt.geodesicSubslope_eq {f : G → WithTop ℝ} {x : G}
    {γ : CenteredGeodesic G x} (h : HasRadialDirDerivAt f x γ) :
    geodesicSubslope f x γ = (dirDeriv f x γ : EReal) :=
  (EReal.coe_toReal h.2.2.2 h.2.2.1).symm

/-- Under `HasRadialDirDerivAt f x γ`, `geodesicSuperslope f x γ = (dirDeriv f x γ : EReal)`. -/
theorem HasRadialDirDerivAt.geodesicSuperslope_eq {f : G → WithTop ℝ} {x : G}
    {γ : CenteredGeodesic G x} (h : HasRadialDirDerivAt f x γ) :
    geodesicSuperslope f x γ = (dirDeriv f x γ : EReal) :=
  h.2.1.trans h.geodesicSubslope_eq

/-- Directional differentiability implies radial directional differentiability. -/
theorem IsDirDiffAt.hasRadialDirDerivAt {f : G → WithTop ℝ} {x : G}
    {γ : CenteredGeodesic G x} (h : IsDirDiffAt f x γ) :
    HasRadialDirDerivAt f x γ := by
  have hchain := elementary_deriv_chain f x γ
  have hsub : geodesicSubslope f x γ = dirSubderiv f x γ :=
    le_antisymm (hchain.2.1.trans (hchain.2.2.trans h.2.1.le)) hchain.1
  have hsup : geodesicSuperslope f x γ = dirSubderiv f x γ :=
    le_antisymm (hchain.2.2.trans h.2.1.le) (hsub ▸ hchain.2.1)
  exact ⟨h.1, hsup.trans hsub.symm, hsub ▸ h.2.2.1, hsub ▸ h.2.2.2⟩

/-- Under `IsDirDiffAt f x γ`, `dirSubderiv f x γ = (dirDeriv f x γ : EReal)`. -/
theorem IsDirDiffAt.dirSubderiv_eq {f : G → WithTop ℝ} {x : G}
    {γ : CenteredGeodesic G x} (h : IsDirDiffAt f x γ) :
    dirSubderiv f x γ = (dirDeriv f x γ : EReal) := by
  have hchain := elementary_deriv_chain f x γ
  have hsub : dirSubderiv f x γ = geodesicSubslope f x γ :=
    le_antisymm hchain.1 (hchain.2.1.trans (hchain.2.2.trans h.2.1.le))
  exact hsub.trans h.hasRadialDirDerivAt.geodesicSubslope_eq

/-- Under `IsDirDiffAt f x γ`, `dirSuperderiv f x γ = (dirDeriv f x γ : EReal)`. -/
theorem IsDirDiffAt.dirSuperderiv_eq {f : G → WithTop ℝ} {x : G}
    {γ : CenteredGeodesic G x} (h : IsDirDiffAt f x γ) :
    dirSuperderiv f x γ = (dirDeriv f x γ : EReal) :=
  h.2.1.trans h.dirSubderiv_eq

/-- Under `IsDirDiffAt f x γ`, `IsDirSubdiffAt f x γ` holds. -/
theorem IsDirDiffAt.isDirSubdiffAt {f : G → WithTop ℝ} {x : G}
    {γ : CenteredGeodesic G x} (h : IsDirDiffAt f x γ) :
    IsDirSubdiffAt f x γ :=
  ⟨h.1, h.dirSubderiv_eq.trans h.hasRadialDirDerivAt.geodesicSubslope_eq.symm, h.2.2.1, h.2.2.2⟩

/-- Under `IsDirDiffAt f x γ`, `IsDirSuperdiffAt f x γ` holds. -/
theorem IsDirDiffAt.isDirSuperdiffAt {f : G → WithTop ℝ} {x : G}
    {γ : CenteredGeodesic G x} (h : IsDirDiffAt f x γ) :
    IsDirSuperdiffAt f x γ :=
  ⟨h.1, h.dirSuperderiv_eq.trans h.hasRadialDirDerivAt.geodesicSuperslope_eq.symm,
    h.2.1 ▸ h.2.2.1, h.2.1 ▸ h.2.2.2⟩

/-- Under `IsDirDiffAt f x γ`, `normDirSubderiv f x γ = (normDirDeriv f x γ : EReal)`. -/
theorem IsDirDiffAt.normDirSubderiv_eq {f : G → WithTop ℝ} {x : G}
    {γ : CenteredGeodesic G x} (h : IsDirDiffAt f x γ) :
    normDirSubderiv f x γ = (normDirDeriv f x γ : EReal) := by
  rw [normDirSubderiv_def, normDirDeriv_def, h.dirSubderiv_eq, EReal.coe_div]

/-- Under `IsDirDiffAt f x γ`, `normDirSuperderiv f x γ = (normDirDeriv f x γ : EReal)`. -/
theorem IsDirDiffAt.normDirSuperderiv_eq {f : G → WithTop ℝ} {x : G}
    {γ : CenteredGeodesic G x} (h : IsDirDiffAt f x γ) :
    normDirSuperderiv f x γ = (normDirDeriv f x γ : EReal) := by
  rw [normDirSuperderiv_def, normDirDeriv_def, h.dirSuperderiv_eq, EReal.coe_div]

end DirectionalDerivatives

/-! ### 3. Basic Descent Sequences, Geodesic Smoothness, Steepness, and Step Intervals -/

section BasicDescent

variable {G : Type*} [MetricSpace G] [IsUniquelyGeodesicSpace G]

/-- Constrained descent set `{y ∈ U \ {x} | D⁻ f(x)[γ_{[x,y]}] < 0}` on `U ⊆ G`. -/
def descentSetOn (U : Set G) (f : G → WithTop ℝ) (x : G) : Set G :=
  {y ∈ U | y ≠ x ∧ normDirSubderiv f x (CenteredGeodesic.ofEndpoint x y) < 0}

theorem descentSetOn_def (U : Set G) (f : G → WithTop ℝ) (x : G) :
    descentSetOn U f x =
      {y ∈ U | y ≠ x ∧ normDirSubderiv f x (CenteredGeodesic.ofEndpoint x y) < 0} := by rfl

theorem mem_descentSetOn_iff {U : Set G} {f : G → WithTop ℝ} {x y : G} :
    y ∈ descentSetOn U f x ↔
      y ∈ U ∧ y ≠ x ∧ normDirSubderiv f x (CenteredGeodesic.ofEndpoint x y) < 0 := by rfl

/-- Global descent set `\mathcal{D}(x) := {y ∈ G \ {x} | D⁻ f(x)[γ_{[x,y]}] < 0}`
(Eq. (20)). -/
def descentSet (f : G → WithTop ℝ) (x : G) : Set G :=
  descentSetOn univ f x

theorem descentSet_def (f : G → WithTop ℝ) (x : G) :
    descentSet f x = descentSetOn univ f x := by rfl

theorem mem_descentSet_iff {f : G → WithTop ℝ} {x y : G} :
    y ∈ descentSet f x ↔
      y ≠ x ∧ normDirSubderiv f x (CenteredGeodesic.ofEndpoint x y) < 0 := by
  simp [descentSet_def, mem_descentSetOn_iff]

/-- Smooth constrained descent set `\mathcal{D}(x) := {y ∈ U \ {x} | Df(x)[γ_{[x,y]}] < 0}`
used in Section 4. -/
def smoothDescentSetOn (U : Set G) (f : G → ℝ) (x : G) : Set G :=
  {y ∈ U | y ≠ x ∧ normDirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) < 0}

theorem smoothDescentSetOn_def (U : Set G) (f : G → ℝ) (x : G) :
    smoothDescentSetOn U f x =
      {y ∈ U | y ≠ x ∧ normDirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) < 0} := by rfl

theorem mem_smoothDescentSetOn_iff {U : Set G} {f : G → ℝ} {x y : G} :
    y ∈ smoothDescentSetOn U f x ↔
      y ∈ U ∧ y ≠ x ∧ normDirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) < 0 := by rfl

/-- `(x^k)` is generated by the Basic Descent (BD) method restricted to `U`
with descent directions `y^k` and step scalings `λ_k`: at each step `k`, if `descentSetOn U f (x k)`
is nonempty then `y k ∈ descentSetOn U f (x k)`, `λ_k ∈ (0, 1]`, and
`x (k + 1) = uniqueGeodesic (x k) (y k) (lam k)`; if `descentSetOn U f (x k) = ∅`, the method
terminates and keeps `x (k + 1) = x k`. -/
def IsBDSequenceOn (U : Set G) (f : G → WithTop ℝ) (x y : ℕ → G) (lam : ℕ → ℝ) : Prop :=
  ∀ k : ℕ,
    (y k ∈ descentSetOn U f (x k) ∧ lam k ∈ Ioc (0 : ℝ) 1 ∧
      x (k + 1) = uniqueGeodesic (x k) (y k) (lam k)) ∨
    (descentSetOn U f (x k) = ∅ ∧ x (k + 1) = x k)

theorem isBDSequenceOn_iff {U : Set G} {f : G → WithTop ℝ} {x y : ℕ → G} {lam : ℕ → ℝ} :
    IsBDSequenceOn U f x y lam ↔
      ∀ k : ℕ,
        (y k ∈ descentSetOn U f (x k) ∧ lam k ∈ Ioc (0 : ℝ) 1 ∧
          x (k + 1) = uniqueGeodesic (x k) (y k) (lam k)) ∨
        (descentSetOn U f (x k) = ∅ ∧ x (k + 1) = x k) := by rfl

/-- Unconstrained Basic Descent sequence (Algorithm 1 on `G`). -/
def IsBDSequence (f : G → WithTop ℝ) (x y : ℕ → G) (lam : ℕ → ℝ) : Prop :=
  IsBDSequenceOn univ f x y lam

theorem isBDSequence_iff {f : G → WithTop ℝ} {x y : ℕ → G} {lam : ℕ → ℝ} :
    IsBDSequence f x y lam ↔ IsBDSequenceOn univ f x y lam := by rfl

end BasicDescent

section FiniteConvergence

/-- Finite convergence of a sequence `(x^k)` to `xBar ∈ U`. -/
def ConvergesFinitelyOn {G : Type*} (U : Set G) (x : ℕ → G) (xBar : G) : Prop :=
  xBar ∈ U ∧ ∃ K : ℕ, ∀ k ≥ K, x k = xBar

theorem convergesFinitelyOn_iff {G : Type*} {U : Set G} {x : ℕ → G} {xBar : G} :
    ConvergesFinitelyOn U x xBar ↔ xBar ∈ U ∧ ∃ K : ℕ, ∀ k ≥ K, x k = xBar := by rfl

/-- Finite convergence of a sequence `(x^k)` to `xBar : G`. -/
def ConvergesFinitely {G : Type*} (x : ℕ → G) (xBar : G) : Prop :=
  ∃ K : ℕ, ∀ k ≥ K, x k = xBar

@[simp] theorem convergesFinitely_iff {G : Type*} {x : ℕ → G} {xBar : G} :
    ConvergesFinitely x xBar ↔ ∃ K : ℕ, ∀ k ≥ K, x k = xBar := by rfl

end FiniteConvergence

section SmoothnessAndSteepness

variable {G : Type*} [MetricSpace G] [IsUniquelyGeodesicSpace G]

/-- `f ∈ C¹(γ)`: the composition `t ↦ f (γ t)` is continuously differentiable on `[0, 1]`. -/
def IsGeodesicallyC1Along (f : G → ℝ) {x : G} (γ : CenteredGeodesic G x) : Prop :=
  ContDiffOn ℝ 1 (fun t ↦ f (γ t)) (Icc 0 1)

@[simp] theorem isGeodesicallyC1Along_iff {f : G → ℝ} {x : G} {γ : CenteredGeodesic G x} :
    IsGeodesicallyC1Along f γ ↔ ContDiffOn ℝ 1 (fun t ↦ f (γ t)) (Icc 0 1) := by rfl

/-- `f ∈ C¹(U)`: `f` is continuous on `U` and `C¹` along every nontrivial geodesic segment with
endpoints in `U`. -/
def IsGeodesicallyC1On (U : Set G) (f : G → ℝ) : Prop :=
  ContinuousOn f U ∧
    ∀ x ∈ U, ∀ y ∈ U, x ≠ y → IsGeodesicallyC1Along f (CenteredGeodesic.ofEndpoint x y)

theorem isGeodesicallyC1On_iff {U : Set G} {f : G → ℝ} :
    IsGeodesicallyC1On U f ↔
      ContinuousOn f U ∧
        ∀ x ∈ U, ∀ y ∈ U, x ≠ y → IsGeodesicallyC1Along f (CenteredGeodesic.ofEndpoint x y) := by
  rfl

/-- `f` has *local uniform Lipschitz gradient along geodesics* on `U` with constant `L > 0`
(Eq. (22)). -/
def HasLocalUniformLipschitzGradOn (U : Set G) (L : ℝ) (f : G → ℝ) : Prop :=
  0 < L ∧ IsGeodesicallyC1On U f ∧
    ∀ x ∈ U, ∀ y ∈ U, ∀ t ∈ Ico (0 : ℝ) 1, ∀ s ∈ Ico (0 : ℝ) 1,
      |normDirDeriv (ofRealFn f) (uniqueGeodesic x y t)
          (CenteredGeodesic.ofEndpoint (uniqueGeodesic x y t) y) -
        normDirDeriv (ofRealFn f) (uniqueGeodesic x y s)
          (CenteredGeodesic.ofEndpoint (uniqueGeodesic x y s) y)| ≤
        L * dist (uniqueGeodesic x y t) (uniqueGeodesic x y s)

theorem hasLocalUniformLipschitzGradOn_iff {U : Set G} {L : ℝ} {f : G → ℝ} :
    HasLocalUniformLipschitzGradOn U L f ↔
      0 < L ∧ IsGeodesicallyC1On U f ∧
        ∀ x ∈ U, ∀ y ∈ U, ∀ t ∈ Ico (0 : ℝ) 1, ∀ s ∈ Ico (0 : ℝ) 1,
          |normDirDeriv (ofRealFn f) (uniqueGeodesic x y t)
              (CenteredGeodesic.ofEndpoint (uniqueGeodesic x y t) y) -
            normDirDeriv (ofRealFn f) (uniqueGeodesic x y s)
              (CenteredGeodesic.ofEndpoint (uniqueGeodesic x y s) y)| ≤
            L * dist (uniqueGeodesic x y t) (uniqueGeodesic x y s) := by rfl

/-- `f` is *locally `L`-smooth* on `U` (Eq. (24)). -/
def IsLocallyLSmoothOn (U : Set G) (L : ℝ) (f : G → ℝ) : Prop :=
  0 < L ∧ ∀ x ∈ U, ∀ y ∈ U,
    f y - f x ≤ dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) + L / 2 * dist x y ^ 2

theorem isLocallyLSmoothOn_iff {U : Set G} {L : ℝ} {f : G → ℝ} :
    IsLocallyLSmoothOn U L f ↔
      0 < L ∧ ∀ x ∈ U, ∀ y ∈ U,
        f y - f x ≤
          dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) + L / 2 * dist x y ^ 2 := by
  rfl

/-- The extended-nonnegative-real *steepness*
`|D|f(x) := sup_{γ ∈ G_x^\circ} |D⁺ f(x)[γ]|` in `ℝ≥0∞`. -/
noncomputable def steepness (f : G → ℝ) (x : G) : ℝ≥0∞ :=
  ⨆ γ ∈ CenteredGeodesic.nontrivialSet x, (normDirSuperderiv (ofRealFn f) x γ).abs

theorem steepness_def (f : G → ℝ) (x : G) :
    steepness f x =
      ⨆ γ ∈ CenteredGeodesic.nontrivialSet x, (normDirSuperderiv (ofRealFn f) x γ).abs := by rfl

/-- Real-valued extraction `(steepness f x).toReal` of the steepness at points where
`steepness f x ≠ ⊤`. -/
noncomputable def steepnessReal (f : G → ℝ) (x : G) : ℝ :=
  (steepness f x).toReal

theorem steepnessReal_def (f : G → ℝ) (x : G) :
    steepnessReal f x = (steepness f x).toReal := by rfl

@[simp] theorem steepnessReal_nonneg (f : G → ℝ) (x : G) :
    0 ≤ steepnessReal f x :=
  ENNReal.toReal_nonneg

/-- Polyak-Łojasiewicz (PŁ) property of `f` on `U` at `xStar` with exponent `p` and constant `C > 0`
(Eq. (28)). Stated in `ℝ≥0∞` so `|D|f(x) = +∞` is handled without totalization loss. -/
def IsPolyakLojasiewiczOn (U : Set G) (p C : ℝ) (f : G → ℝ) (xStar : G) : Prop :=
  0 < C ∧ ∀ x ∈ U, ENNReal.ofReal (C * (f x - f xStar)) ≤ steepness f x ^ (2 / (p - 1))

theorem isPolyakLojasiewiczOn_iff {U : Set G} {p C : ℝ} {f : G → ℝ} {xStar : G} :
    IsPolyakLojasiewiczOn U p C f xStar ↔
      0 < C ∧ ∀ x ∈ U, ENNReal.ofReal (C * (f x - f xStar)) ≤ steepness f x ^ (2 / (p - 1)) := by
  rfl

/-- Sufficient decrease condition (Eq. (8)) relative to steepness:
`f(x^{k+1}) - f(x^k) ≤ -(1/δ) |D|f(x^k)^{2/(p-1)}` with finite steepness at each iterate. -/
def IsSufficientDecreaseSeq (p δ : ℝ) (f : G → ℝ) (x : ℕ → G) : Prop :=
  0 < δ ∧ ∀ k : ℕ, steepness f (x k) ≠ ⊤ ∧
    f (x (k + 1)) - f (x k) ≤ -(1 / δ) * steepnessReal f (x k) ^ (2 / (p - 1))

theorem isSufficientDecreaseSeq_iff {p δ : ℝ} {f : G → ℝ} {x : ℕ → G} :
    IsSufficientDecreaseSeq p δ f x ↔
      0 < δ ∧ ∀ k : ℕ, steepness f (x k) ≠ ⊤ ∧
        f (x (k + 1)) - f (x k) ≤ -(1 / δ) * steepnessReal f (x k) ^ (2 / (p - 1)) := by rfl

/-- Iterate stability condition (Eq. (9)):
`d(x^{k+1}, x^k) ≤ (1/√δ) |D|f(x^k)^{1/(p-1)}` in `ℝ≥0∞`. -/
def IsStableBDSeq (p δ : ℝ) (f : G → ℝ) (x : ℕ → G) : Prop :=
  0 < δ ∧ ∀ k : ℕ,
    ENNReal.ofReal (dist (x (k + 1)) (x k)) ≤
      ENNReal.ofReal (1 / Real.sqrt δ) * steepness f (x k) ^ (1 / (p - 1))

theorem isStableBDSeq_iff {p δ : ℝ} {f : G → ℝ} {x : ℕ → G} :
    IsStableBDSeq p δ f x ↔
      0 < δ ∧ ∀ k : ℕ,
        ENNReal.ofReal (dist (x (k + 1)) (x k)) ≤
          ENNReal.ofReal (1 / Real.sqrt δ) * steepness f (x k) ^ (1 / (p - 1)) := by rfl

/-- Squared step-length bound (Eq. (29)):
`d(x^k, x^{k+1})^2 ≤ (1/δ) |D|f(x^k)^{2/(p-1)}` in `ℝ≥0∞`. -/
def IsStepSquareBoundSeq (p δ : ℝ) (f : G → ℝ) (x : ℕ → G) : Prop :=
  0 < δ ∧ ∀ k : ℕ,
    ENNReal.ofReal (dist (x k) (x (k + 1)) ^ 2) ≤
      ENNReal.ofReal (1 / δ) * steepness f (x k) ^ (2 / (p - 1))

theorem isStepSquareBoundSeq_iff {p δ : ℝ} {f : G → ℝ} {x : ℕ → G} :
    IsStepSquareBoundSeq p δ f x ↔
      0 < δ ∧ ∀ k : ℕ,
        ENNReal.ofReal (dist (x k) (x (k + 1)) ^ 2) ≤
          ENNReal.ofReal (1 / δ) * steepness f (x k) ^ (2 / (p - 1)) := by rfl

/-- Lower step-scaling bound `α(x, y) := -((2 + L)/(2δ)) |D|f(x)^{2/(p-1)} / df(x)[γ_{[x,y]}]`
(Eq. (36)). -/
noncomputable def stepAlpha (p L δ : ℝ) (f : G → ℝ) (x y : G) : ℝ :=
  -((2 + L) / (2 * δ)) *
    (steepnessReal f x ^ (2 / (p - 1)) / dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y))

theorem stepAlpha_def (p L δ : ℝ) (f : G → ℝ) (x y : G) :
    stepAlpha p L δ f x y =
      -((2 + L) / (2 * δ)) *
        (steepnessReal f x ^ (2 / (p - 1)) /
          dirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y)) := by rfl

/-- Upper step-scaling bound `β(x, y) := |D|f(x)^{1/(p-1)} / (√δ d(x, y))`
(Eq. (36)). -/
noncomputable def stepBeta (p δ : ℝ) (f : G → ℝ) (x y : G) : ℝ :=
  steepnessReal f x ^ (1 / (p - 1)) / (Real.sqrt δ * dist x y)

theorem stepBeta_def (p δ : ℝ) (f : G → ℝ) (x y : G) :
    stepBeta p δ f x y = steepnessReal f x ^ (1 / (p - 1)) / (Real.sqrt δ * dist x y) := by rfl

/-- Feasible step-scaling interval `I_fea := [α(x, y), β(x, y)]` (Eq. (36)). -/
noncomputable def feasibleStepInterval (p L δ : ℝ) (f : G → ℝ) (x y : G) : Set ℝ :=
  Icc (stepAlpha p L δ f x y) (stepBeta p δ f x y)

theorem feasibleStepInterval_def (p L δ : ℝ) (f : G → ℝ) (x y : G) :
    feasibleStepInterval p L δ f x y = Icc (stepAlpha p L δ f x y) (stepBeta p δ f x y) := by rfl

theorem mem_feasibleStepInterval_iff {p L δ : ℝ} {f : G → ℝ} {x y : G} {lam : ℝ} :
    lam ∈ feasibleStepInterval p L δ f x y ↔
      stepAlpha p L δ f x y ≤ lam ∧ lam ≤ stepBeta p δ f x y := by rfl

/-- Admissible step-scaling interval `I_ad := (0, 1] ∩ [α(x, y), β(x, y)]`
(Eq. (10)). -/
noncomputable def admissibleStepInterval (p L δ : ℝ) (f : G → ℝ) (x y : G) : Set ℝ :=
  Ioc (0 : ℝ) 1 ∩ feasibleStepInterval p L δ f x y

theorem admissibleStepInterval_def (p L δ : ℝ) (f : G → ℝ) (x y : G) :
    admissibleStepInterval p L δ f x y =
      Ioc (0 : ℝ) 1 ∩ feasibleStepInterval p L δ f x y := by rfl

theorem mem_admissibleStepInterval_iff {p L δ : ℝ} {f : G → ℝ} {x y : G} {lam : ℝ} :
    lam ∈ admissibleStepInterval p L δ f x y ↔
      (0 < lam ∧ lam ≤ 1) ∧ stepAlpha p L δ f x y ≤ lam ∧ lam ≤ stepBeta p δ f x y := by rfl

/-- `y` is a *steepest descent step* from `x` at radius `ρ` (Eq. (39)(b)):
`d(x, y) = ρ`, `|D|f(x) < +∞`, and `Df(x)[γ_{[x,y]}] = -|D|f(x)`. -/
def IsSteepestDescentStep (f : G → ℝ) (x y : G) (ρ : ℝ) : Prop :=
  dist x y = ρ ∧ steepness f x ≠ ⊤ ∧
    normDirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) = -steepnessReal f x

theorem isSteepestDescentStep_iff {f : G → ℝ} {x y : G} {ρ : ℝ} :
    IsSteepestDescentStep f x y ρ ↔
      dist x y = ρ ∧ steepness f x ≠ ⊤ ∧
        normDirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) = -steepnessReal f x := by
  rfl

/-- `y` is a *relative approximate steepest descent step* from `x` with rate `r` at radius `ρ`
(Eq. (41)). -/
def IsRelApproxSteepestStep (f : G → ℝ) (x y : G) (r ρ : ℝ) : Prop :=
  dist x y = ρ ∧ steepness f x ≠ ⊤ ∧
    normDirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) = -r * steepnessReal f x

theorem isRelApproxSteepestStep_iff {f : G → ℝ} {x y : G} {r ρ : ℝ} :
    IsRelApproxSteepestStep f x y r ρ ↔
      dist x y = ρ ∧ steepness f x ≠ ⊤ ∧
        normDirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) = -r * steepnessReal f x := by
  rfl

/-- Absolute steepest-descent error `ε := Df(x)[γ_{[x,y]}] + |D|f(x)` (Eq. (42)). -/
noncomputable def steepestAbsError (f : G → ℝ) (x y : G) : ℝ :=
  normDirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) + steepnessReal f x

theorem steepestAbsError_def (f : G → ℝ) (x y : G) :
    steepestAbsError f x y =
      normDirDeriv (ofRealFn f) x (CenteredGeodesic.ofEndpoint x y) + steepnessReal f x := by rfl

end SmoothnessAndSteepness

end Papers.arxiv_2607_20677
