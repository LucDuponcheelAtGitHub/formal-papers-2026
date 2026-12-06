module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehvish Sultan, Amjad Husssain, Babar
   Sultan, Tariq Mahmood, "Atomic decomposition of anisotropic Herz-Amalgam spaces and
   boundedness of sublinear operators", arXiv:2607.01260, https://arxiv.org/abs/2607.01260.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.HerzSpace.Anisotropic
public import PaperLib.Analysis.HerzSpace.Basic
public import PaperLib.Analysis.HerzSpace.WienerAmalgam

import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Anisotropic Weighted Herz-Amalgam Spaces: Core Definitions

This module formalizes the foundational definitions of homogeneous anisotropic weighted
Herz-Amalgam spaces $\dot{K}(L^p_w, L^q_v)_t(E)$, central
$(\alpha, (L^p_w, L^q_v)_t)$-blocks, off-support anisotropic kernel size bounds, and
bounded sublinear operators on weighted amalgam spaces, together with their evaluation,
congruence, monotonicity, homogeneity, and Minkowski/quasi-triangle APIs.

## Main declarations

* `Papers.arxiv_2607_01260.eAnisoHerzAmalgamNorm`: extended homogeneous anisotropic weighted
  Herz-Amalgam quasi-seminorm in `ℝ≥0∞`.
* `Papers.arxiv_2607_01260.MemAnisoHerzAmalgam`: membership predicate for
  $\dot{K}(L^p_w, L^q_v)_t(E)$.
* `Papers.arxiv_2607_01260.anisoHerzAmalgamNorm`: real-valued homogeneous anisotropic weighted
  Herz-Amalgam quasi-seminorm.
* `Papers.arxiv_2607_01260.IsCentralBlock`: central $(\alpha, (L^p_w, L^q_v)_t)$-block
  supported in an anisotropic dilation ball $B_l = A^l(\Delta)$.
* `Papers.arxiv_2607_01260.HasAnisoKernelDecay`,
  `Papers.arxiv_2607_01260.IsAmalgamBounded`,
  `Papers.arxiv_2607_01260.IsSublinearSeriesOp`: operator regularity and off-support
  anisotropic kernel decay predicates.

## Source correspondence

* `article__23_.tex`: Section 2 Definition 2.1 (lines
  298--304), Section 3 Definition 3.1 (lines 391--397), and Section 4 Theorem 4.1 (Equation
  `(4.1)`, lines 499--507).

## Formalization notes

* In Section 2 Definition 2.1 (`article__23_.tex:300`), the space is written with a global
  membership clause `f ∈ (L^p_w, L^q_v)_t`; however, for `α > 0` an `\ell^r` central-block series
  satisfying Theorem 3.2 need not lie in `(L^p_w, L^q_v)_t` (see
  `Papers.arxiv_2607_01260.exists_counterexample_centralBlock_decomp_not_memWeightedAmalgam`).
  `MemAnisoHerzAmalgam` therefore omits the global `(L^p_w, L^q_v)_t` clause so Theorem 3.2
  holds faithfully, while Theorem 4.1 explicitly retains `MemWeightedAmalgam μ w v p q t g`.
* In Section 3 Definition 3.1 (lines 395--396), item `(ii)` duplicates item `(i)` while omitting
  the norm bound `‖a‖_{(L^p_w, L^q_v)_t} ≤ b^{-l α}`; `IsCentralBlock` uses the active
  definition `(i)` employed in Theorem 3.2 and Theorem 4.1.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

public section

namespace Papers.arxiv_2607_01260

section CoreDefinitions

variable {E F F' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]

/-- The extended homogeneous anisotropic weighted Herz-Amalgam quasi-seminorm
`‖f‖_{\dot{K}(L^p_w, L^q_v)_t(E)}` in `[0, ∞]`, combining radial shell weights `b^{k α}`
(`b = |det A|`) with the weighted Wiener amalgam quasi-seminorm on anisotropic shells
`A.shell k = B_k \ B_{k-1}`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def eAnisoHerzAmalgamNorm [TopologicalSpace F] [ENorm F] [Zero F]
    (A : ExpansiveDilation E) (μ : Measure E) (w v : E → ℝ≥0∞)
    (α : ℝ) (p q r : ℝ≥0∞) (t : ℝ) (f : E → F) : ℝ≥0∞ :=
  eSeqLpNorm r fun k : ℤ ↦
    ENNReal.ofReal (A.base ^ ((k : ℝ) * α)) *
      eWeightedAmalgamNorm μ w v p q t ((A.shell k).indicator f)

/-- Membership in the homogeneous anisotropic weighted Herz-Amalgam space
`\dot{K}(L^p_w, L^q_v)_t(E)`. -/
@[expose, nolint defsWithUnderscore]
def MemAnisoHerzAmalgam [TopologicalSpace F] [ENorm F] [Zero F]
    (A : ExpansiveDilation E) (μ : Measure E) (w v : E → ℝ≥0∞)
    (α : ℝ) (p q r : ℝ≥0∞) (t : ℝ) (f : E → F) : Prop :=
  AEStronglyMeasurable f (μ.withDensity w) ∧
    eAnisoHerzAmalgamNorm A μ w v α p q r t f < ∞

/-- The real-valued homogeneous anisotropic weighted Herz-Amalgam quasi-seminorm. -/
@[expose, nolint defsWithUnderscore]
noncomputable def anisoHerzAmalgamNorm [TopologicalSpace F] [ENorm F] [Zero F]
    (A : ExpansiveDilation E) (μ : Measure E) (w v : E → ℝ≥0∞)
    (α : ℝ) (p q r : ℝ≥0∞) (t : ℝ) (f : E → F) : ℝ :=
  (eAnisoHerzAmalgamNorm A μ w v α p q r t f).toReal

/-- A function `a : E → F` is a central `(α, (L^p_w, L^q_v)_t)`-block of scale `l : ℤ` if it is
`μ.withDensity w`-a.e. strongly measurable, supported in `A.ball l`, and satisfies
`‖a‖_{(L^p_w, L^q_v)_t} ≤ b^{-l α}`. -/
@[expose, nolint defsWithUnderscore]
def IsCentralBlock [TopologicalSpace F] [ENorm F] [Zero F]
    (A : ExpansiveDilation E) (μ : Measure E) (w v : E → ℝ≥0∞)
    (α : ℝ) (p q : ℝ≥0∞) (t : ℝ) (l : ℤ) (a : E → F) : Prop :=
  AEStronglyMeasurable a (μ.withDensity w) ∧
    Function.support a ⊆ A.ball l ∧
    eWeightedAmalgamNorm μ w v p q t a ≤ ENNReal.ofReal (A.base ^ (-(l : ℝ) * α))

/-- Off-support anisotropic kernel decay condition for an operator `T` with constant `C₀ : ℝ≥0`:
for every compactly supported function `g ∈ (L^p_w, L^q_v)_t` and every
`x ∉ closure (Function.support g)`,
`‖T g x‖ₑ ≤ C₀ * ∫⁻ y, ‖g y‖ₑ / ENNReal.ofReal (A.quasiNorm (x - y)) ∂μ`. -/
@[expose, nolint defsWithUnderscore]
def HasAnisoKernelDecay [TopologicalSpace F] [ENorm F] [Zero F] [ENorm F']
    (A : ExpansiveDilation E) (μ : Measure E) (w v : E → ℝ≥0∞) (p q : ℝ≥0∞) (t : ℝ)
    (T : (E → F) → (E → F')) (C₀ : ℝ≥0) : Prop :=
  ∀ (g : E → F), MemWeightedAmalgam μ w v p q t g → HasCompactSupport g →
    ∀ x ∉ closure (Function.support g),
      ‖T g x‖ₑ ≤ C₀ * ∫⁻ y, ‖g y‖ₑ / ENNReal.ofReal (A.quasiNorm (x - y)) ∂μ

/-- Boundedness of an operator `T` on the weighted Wiener amalgam space `(L^p_w, L^q_v)_t` with
operator bound `C_T : ℝ≥0`. -/
@[expose, nolint defsWithUnderscore]
def IsAmalgamBounded [TopologicalSpace F] [ENorm F] [TopologicalSpace F'] [ENorm F']
    (μ : Measure E) (w v : E → ℝ≥0∞) (p q : ℝ≥0∞) (t : ℝ)
    (T : (E → F) → (E → F')) (C_T : ℝ≥0) : Prop :=
  ∀ g : E → F, MemWeightedAmalgam μ w v p q t g →
    AEStronglyMeasurable (T g) (μ.withDensity w) ∧
      eWeightedAmalgamNorm μ w v p q t (T g) ≤ C_T * eWeightedAmalgamNorm μ w v p q t g

/-- Homogeneity and countable series subadditivity on disjointly supported weighted-amalgam
decompositions for a sublinear operator `T`. -/
@[expose, nolint defsWithUnderscore]
def IsSublinearSeriesOp [NormedAddCommGroup F] [NormedSpace ℝ F] [ENorm F']
    (μ : Measure E) (w v : E → ℝ≥0∞) (p q : ℝ≥0∞) (t : ℝ)
    (T : (E → F) → (E → F')) : Prop :=
  (∀ (c : ℝ) (h : E → F) (x : E), ‖T (c • h) x‖ₑ ≤ ENNReal.ofReal |c| * ‖T h x‖ₑ) ∧
    (∀ (g : E → F) (u : ℤ → E → F),
      MemWeightedAmalgam μ w v p q t g →
      (∀ j : ℤ, MemWeightedAmalgam μ w v p q t (u j)) →
      (∀ᵐ x ∂(μ.withDensity w), g x = ∑' j : ℤ, u j x) →
      Pairwise (fun i j ↦ Disjoint (Function.support (u i)) (Function.support (u j))) →
      ∀ᵐ x ∂(μ.withDensity w), ‖T g x‖ₑ ≤ ∑' j : ℤ, ‖T (u j) x‖ₑ)

end CoreDefinitions

section BasicAPI

variable {E F F' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]

theorem eAnisoHerzAmalgamNorm_def [TopologicalSpace F] [ENorm F] [Zero F]
    (A : ExpansiveDilation E) (μ : Measure E) (w v : E → ℝ≥0∞)
    (α : ℝ) (p q r : ℝ≥0∞) (t : ℝ) (f : E → F) :
    eAnisoHerzAmalgamNorm A μ w v α p q r t f =
      eSeqLpNorm r fun k : ℤ ↦
        ENNReal.ofReal (A.base ^ ((k : ℝ) * α)) *
          eWeightedAmalgamNorm μ w v p q t ((A.shell k).indicator f) :=
  rfl

@[simp, grind =]
theorem memAnisoHerzAmalgam_iff [TopologicalSpace F] [ENorm F] [Zero F]
    (A : ExpansiveDilation E) (μ : Measure E) (w v : E → ℝ≥0∞)
    (α : ℝ) (p q r : ℝ≥0∞) (t : ℝ) (f : E → F) :
    MemAnisoHerzAmalgam A μ w v α p q r t f ↔
      AEStronglyMeasurable f (μ.withDensity w) ∧
        eAnisoHerzAmalgamNorm A μ w v α p q r t f < ∞ :=
  Iff.rfl

theorem anisoHerzAmalgamNorm_def [TopologicalSpace F] [ENorm F] [Zero F]
    (A : ExpansiveDilation E) (μ : Measure E) (w v : E → ℝ≥0∞)
    (α : ℝ) (p q r : ℝ≥0∞) (t : ℝ) (f : E → F) :
    anisoHerzAmalgamNorm A μ w v α p q r t f =
      (eAnisoHerzAmalgamNorm A μ w v α p q r t f).toReal :=
  rfl

theorem anisoHerzAmalgamNorm_nonneg [TopologicalSpace F] [ENorm F] [Zero F]
    (A : ExpansiveDilation E) (μ : Measure E) (w v : E → ℝ≥0∞)
    (α : ℝ) (p q r : ℝ≥0∞) (t : ℝ) (f : E → F) :
    0 ≤ anisoHerzAmalgamNorm A μ w v α p q r t f :=
  ENNReal.toReal_nonneg

@[simp, grind =]
theorem eAnisoHerzAmalgamNorm_exponent_zero [TopologicalSpace F] [ENorm F] [Zero F]
    (A : ExpansiveDilation E) (μ : Measure E) (w v : E → ℝ≥0∞)
    (α : ℝ) (p q : ℝ≥0∞) (t : ℝ) (f : E → F) :
    eAnisoHerzAmalgamNorm A μ w v α p q 0 t f = 0 := by
  simp [eAnisoHerzAmalgamNorm_def]

@[simp, grind =]
theorem eAnisoHerzAmalgamNorm_exponent_top [TopologicalSpace F] [ENorm F] [Zero F]
    (A : ExpansiveDilation E) (μ : Measure E) (w v : E → ℝ≥0∞)
    (α : ℝ) (p q : ℝ≥0∞) (t : ℝ) (f : E → F) :
    eAnisoHerzAmalgamNorm A μ w v α p q ∞ t f =
      ⨆ k : ℤ, ENNReal.ofReal (A.base ^ ((k : ℝ) * α)) *
        eWeightedAmalgamNorm μ w v p q t ((A.shell k).indicator f) := by
  simp [eAnisoHerzAmalgamNorm_def]

theorem eAnisoHerzAmalgamNorm_eq_tsum [TopologicalSpace F] [ENorm F] [Zero F]
    {r : ℝ≥0∞} (hr0 : r ≠ 0) (hr : r ≠ ∞)
    (A : ExpansiveDilation E) (μ : Measure E) (w v : E → ℝ≥0∞)
    (α : ℝ) (p q : ℝ≥0∞) (t : ℝ) (f : E → F) :
    eAnisoHerzAmalgamNorm A μ w v α p q r t f =
      (∑' k : ℤ, (ENNReal.ofReal (A.base ^ ((k : ℝ) * α)) *
        eWeightedAmalgamNorm μ w v p q t ((A.shell k).indicator f)) ^ r.toReal) ^
          (1 / r.toReal) := by
  simp [eAnisoHerzAmalgamNorm_def, eSeqLpNorm_eq_tsum hr0 hr]

@[simp, grind =]
theorem eAnisoHerzAmalgamNorm_zero [TopologicalSpace F] [ENormedAddMonoid F]
    (A : ExpansiveDilation E) (μ : Measure E) (w v : E → ℝ≥0∞)
    (α : ℝ) (p q r : ℝ≥0∞) (t : ℝ) :
    eAnisoHerzAmalgamNorm A μ w v α p q r t (0 : E → F) = 0 := by
  have hind : ∀ k : ℤ, (A.shell k).indicator (0 : E → F) = 0 := fun k ↦ by
    ext x
    simp
  by_cases hr0 : r = 0
  · subst hr0; simp
  by_cases hr_top : r = ∞
  · subst hr_top; simp [hind]
  rw [eAnisoHerzAmalgamNorm_eq_tsum hr0 hr_top]
  have hrr : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_top
  simp [hind, hrr]

@[simp, grind =]
theorem anisoHerzAmalgamNorm_zero [TopologicalSpace F] [ENormedAddMonoid F]
    (A : ExpansiveDilation E) (μ : Measure E) (w v : E → ℝ≥0∞)
    (α : ℝ) (p q r : ℝ≥0∞) (t : ℝ) :
    anisoHerzAmalgamNorm A μ w v α p q r t (0 : E → F) = 0 := by
  simp [anisoHerzAmalgamNorm_def]

theorem memAnisoHerzAmalgam_zero [TopologicalSpace F] [ENormedAddMonoid F]
    (A : ExpansiveDilation E) (μ : Measure E) (w v : E → ℝ≥0∞)
    (α : ℝ) (p q r : ℝ≥0∞) (t : ℝ) :
    MemAnisoHerzAmalgam A μ w v α p q r t (0 : E → F) := by
  simp [aestronglyMeasurable_zero]

theorem eAnisoHerzAmalgamNorm_congr_ae [TopologicalSpace F] [ENorm F] [Zero F]
    (A : ExpansiveDilation E) {μ : Measure E} {w : E → ℝ≥0∞} (v : E → ℝ≥0∞)
    (α : ℝ) (p q r : ℝ≥0∞) (t : ℝ) {f g : E → F}
    (hfg : f =ᵐ[μ.withDensity w] g) :
    eAnisoHerzAmalgamNorm A μ w v α p q r t f =
      eAnisoHerzAmalgamNorm A μ w v α p q r t g := by
  simp only [eAnisoHerzAmalgamNorm_def]
  congr 1 with k
  congr 1
  refine eWeightedAmalgamNorm_congr_ae v ?_
  filter_upwards [hfg] with x hx
  by_cases hxk : x ∈ A.shell k <;> simp [hxk, hx]

theorem eAnisoHerzAmalgamNorm_mono_ae [BorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup F] [NormedAddCommGroup F']
    (A : ExpansiveDilation E) {μ : Measure E} [SigmaFinite μ]
    {w : E → ℝ≥0∞} (hw : Measurable w) (v : E → ℝ≥0∞)
    (α : ℝ) (p q r : ℝ≥0∞) (t : ℝ) {f : E → F} {g : E → F'}
    (hf : AEStronglyMeasurable f μ)
    (h : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ ‖g x‖ₑ) :
    eAnisoHerzAmalgamNorm A μ w v α p q r t f ≤
      eAnisoHerzAmalgamNorm A μ w v α p q r t g := by
  simp only [eAnisoHerzAmalgamNorm_def]
  refine eFamLpNorm_mono fun k ↦ mul_le_mul_right ?_ _
  refine eWeightedAmalgamNorm_mono_ae hw v (hf.indicator (A.measurableSet_shell k)) ?_
  filter_upwards [withDensity_absolutelyContinuous μ w h] with x hx
  by_cases hxk : x ∈ A.shell k
  · simp [hxk, hx]
  · simp [hxk]

theorem eAnisoHerzAmalgamNorm_const_smul {𝕜 : Type*} [NormedDivisionRing 𝕜]
    [NormedAddCommGroup F] [Module 𝕜 F] [NormSMulClass 𝕜 F]
    (A : ExpansiveDilation E) (μ : Measure E) (w v : E → ℝ≥0∞)
    (α : ℝ) (p q r : ℝ≥0∞) (t : ℝ) (c : 𝕜) (f : E → F) :
    eAnisoHerzAmalgamNorm A μ w v α p q r t (c • f) =
      (if r = 0 then 0 else ‖c‖ₑ) * eAnisoHerzAmalgamNorm A μ w v α p q r t f := by
  have hterm :
      (fun k : ℤ ↦ ENNReal.ofReal (A.base ^ ((k : ℝ) * α)) *
        eWeightedAmalgamNorm μ w v p q t ((A.shell k).indicator (c • f))) =
      fun k : ℤ ↦ ‖c‖ₑ * (ENNReal.ofReal (A.base ^ ((k : ℝ) * α)) *
        eWeightedAmalgamNorm μ w v p q t ((A.shell k).indicator f)) := by
    ext k
    have hind : (A.shell k).indicator (c • f) = c • (A.shell k).indicator f := by
      ext x
      by_cases hx : x ∈ A.shell k <;> simp [hx]
    rw [hind, eWeightedAmalgamNorm_const_smul, mul_left_comm]
  rw [eAnisoHerzAmalgamNorm_def, eAnisoHerzAmalgamNorm_def, hterm]
  have hseq : ∀ u : ℤ → ℝ≥0∞, eSeqLpNorm r u = eFamLpNorm r u := fun _ ↦ rfl
  rw [hseq, hseq]
  exact eFamLpNorm_const_mul r ‖c‖ₑ _

theorem eAnisoHerzAmalgamNorm_add_le [BorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup F]
    (A : ExpansiveDilation E) {μ : Measure E} [SigmaFinite μ]
    {w : E → ℝ≥0∞} (hw : Measurable w) (v : E → ℝ≥0∞)
    (α : ℝ) {p q r : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (t : ℝ) {f g : E → F}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eAnisoHerzAmalgamNorm A μ w v α p q r t (f + g) ≤
      eAnisoHerzAmalgamNorm A μ w v α p q r t f +
        eAnisoHerzAmalgamNorm A μ w v α p q r t g := by
  simp only [eAnisoHerzAmalgamNorm_def]
  calc
    eSeqLpNorm r (fun k : ℤ ↦ ENNReal.ofReal (A.base ^ ((k : ℝ) * α)) *
        eWeightedAmalgamNorm μ w v p q t ((A.shell k).indicator (f + g)))
      ≤ eSeqLpNorm r (fun k : ℤ ↦
          ENNReal.ofReal (A.base ^ ((k : ℝ) * α)) *
            eWeightedAmalgamNorm μ w v p q t ((A.shell k).indicator f) +
          ENNReal.ofReal (A.base ^ ((k : ℝ) * α)) *
            eWeightedAmalgamNorm μ w v p q t ((A.shell k).indicator g)) := by
        refine eFamLpNorm_mono fun k ↦ ?_
        have hind : (A.shell k).indicator (f + g) =
            (A.shell k).indicator f + (A.shell k).indicator g := by
          ext x
          by_cases hx : x ∈ A.shell k <;> simp [hx]
        rw [hind, ← mul_add]
        refine mul_le_mul_right ?_ _
        exact eWeightedAmalgamNorm_add_le μ hw v hp hq t
          (hf.indicator (A.measurableSet_shell k))
          (hg.indicator (A.measurableSet_shell k))
    _ ≤ eSeqLpNorm r _ + eSeqLpNorm r _ := eFamLpNorm_add_le hr _ _

theorem isCentralBlock_iff [TopologicalSpace F] [ENorm F] [Zero F]
    (A : ExpansiveDilation E) (μ : Measure E) (w v : E → ℝ≥0∞)
    (α : ℝ) (p q : ℝ≥0∞) (t : ℝ) (l : ℤ) (a : E → F) :
    IsCentralBlock A μ w v α p q t l a ↔
      AEStronglyMeasurable a (μ.withDensity w) ∧
        Function.support a ⊆ A.ball l ∧
        eWeightedAmalgamNorm μ w v p q t a ≤ ENNReal.ofReal (A.base ^ (-(l : ℝ) * α)) :=
  Iff.rfl

theorem IsCentralBlock.zero [TopologicalSpace F] [ENormedAddMonoid F]
    (A : ExpansiveDilation E) (μ : Measure E) (w v : E → ℝ≥0∞)
    (α : ℝ) (p q : ℝ≥0∞) (t : ℝ) (l : ℤ) :
    IsCentralBlock A μ w v α p q t l (0 : E → F) := by
  refine ⟨aestronglyMeasurable_zero, ?_, ?_⟩
  · simp
  · simp

theorem IsCentralBlock.aestronglyMeasurable [TopologicalSpace F] [ENorm F] [Zero F]
    {A : ExpansiveDilation E} {μ : Measure E} {w v : E → ℝ≥0∞}
    {α : ℝ} {p q : ℝ≥0∞} {t : ℝ} {l : ℤ} {a : E → F}
    (ha : IsCentralBlock A μ w v α p q t l a) :
    AEStronglyMeasurable a (μ.withDensity w) :=
  ha.1

theorem IsCentralBlock.support_subset [TopologicalSpace F] [ENorm F] [Zero F]
    {A : ExpansiveDilation E} {μ : Measure E} {w v : E → ℝ≥0∞}
    {α : ℝ} {p q : ℝ≥0∞} {t : ℝ} {l : ℤ} {a : E → F}
    (ha : IsCentralBlock A μ w v α p q t l a) :
    Function.support a ⊆ A.ball l :=
  ha.2.1

theorem IsCentralBlock.eWeightedAmalgamNorm_le [TopologicalSpace F] [ENorm F] [Zero F]
    {A : ExpansiveDilation E} {μ : Measure E} {w v : E → ℝ≥0∞}
    {α : ℝ} {p q : ℝ≥0∞} {t : ℝ} {l : ℤ} {a : E → F}
    (ha : IsCentralBlock A μ w v α p q t l a) :
    eWeightedAmalgamNorm μ w v p q t a ≤ ENNReal.ofReal (A.base ^ (-(l : ℝ) * α)) :=
  ha.2.2

end BasicAPI

section Measurability

lemma absolutelyContinuous_withDensity_of_ae_pos {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {w : E → ℝ≥0∞} (hw : Measurable w) (hw_pos : ∀ᵐ x ∂μ, 0 < w x) :
    μ ≪ μ.withDensity w := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hzero ↦ ?_
  rw [withDensity_apply w hs, lintegral_eq_zero_iff' (hw.aemeasurable.restrict)] at hzero
  have hzero' : ∀ᵐ x ∂μ, x ∈ s → w x = 0 := (ae_restrict_iff' hs).mp hzero
  have hnot : ∀ᵐ x ∂μ, x ∉ s := by
    filter_upwards [hw_pos, hzero'] with x hpos hz hxs
    exact hpos.ne' (hz hxs)
  simpa using ae_iff.mp hnot

lemma aestronglyMeasurable_of_withDensity_pos {E F : Type*} [MeasurableSpace E]
    [TopologicalSpace F] {μ : Measure E} {w : E → ℝ≥0∞} (hw : Measurable w)
    (hw_pos : ∀ᵐ x ∂μ, 0 < w x) {f : E → F} (hf : AEStronglyMeasurable f (μ.withDensity w)) :
    AEStronglyMeasurable f μ :=
  hf.mono_ac (absolutelyContinuous_withDensity_of_ae_pos hw hw_pos)

private lemma lt_essSup_iff_pos_aux {α : Type*} [MeasurableSpace α] (μ' : Measure α)
    (g : α → ℝ≥0∞) (c : ℝ≥0∞) :
    c < essSup g μ' ↔ 0 < μ' {y | c < g y} := by
  rw [pos_iff_ne_zero, ne_eq]
  constructor
  · intro hc h0
    rw [essSup_eq_sInf] at hc
    exact not_le_of_gt hc (sInf_le h0)
  · intro hne
    by_contra! hle
    apply hne
    exact measure_mono_null (fun y (hy : c < g y) ↦ lt_of_le_of_lt hle hy) (meas_essSup_lt (f := g))

private lemma measurable_eLpNormEssSup_restrict_ball_aux {E F : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [ENorm F]
    (ν : Measure E) (t : ℝ) (f : E → F) :
    Measurable (fun x : E ↦ eLpNormEssSup f (ν.restrict (Metric.ball x t))) := by
  refine LowerSemicontinuous.measurable ?_
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro c
  rw [Metric.isOpen_iff]
  intro x₀ hx₀
  simp only [Set.mem_preimage, Set.mem_Ioi, eLpNormEssSup_eq_essSup_eNorm,
    lt_essSup_iff_pos_aux] at hx₀
  let A : Set E := {y | c < ‖f y‖ₑ}
  have hpos₀ : 0 < ν (A ∩ Metric.ball x₀ t) := by
    rwa [Measure.restrict_apply' measurableSet_ball] at hx₀
  have hunion : A ∩ Metric.ball x₀ t = ⋃ n : ℕ, (A ∩ Metric.ball x₀ (t - 1 / ((n : ℝ) + 1))) := by
    ext y
    simp only [Set.mem_inter_iff, Metric.mem_ball, Set.mem_iUnion]
    constructor
    · rintro ⟨hyA, hyt⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hyt)
      refine ⟨n, hyA, ?_⟩
      linarith
    · rintro ⟨n, hyA, hyn⟩
      refine ⟨hyA, ?_⟩
      have hpos_n : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  have hex : ∃ n : ℕ, 0 < ν (A ∩ Metric.ball x₀ (t - 1 / ((n : ℝ) + 1))) := by
    by_contra! hzero
    rw [hunion] at hpos₀
    have hnull : ν (⋃ n : ℕ, (A ∩ Metric.ball x₀ (t - 1 / ((n : ℝ) + 1)))) = 0 :=
      measure_iUnion_null fun n ↦ le_antisymm (hzero n) bot_le
    exact hpos₀.ne' hnull
  obtain ⟨n, hn⟩ := hex
  refine ⟨1 / ((n : ℝ) + 1), by positivity, fun x hx ↦ ?_⟩
  simp only [Set.mem_preimage, Set.mem_Ioi, eLpNormEssSup_eq_essSup_eNorm,
    lt_essSup_iff_pos_aux, Measure.restrict_apply' measurableSet_ball]
  refine hn.trans_le (measure_mono ?_)
  rintro y ⟨hyA, hyb⟩
  refine ⟨hyA, ?_⟩
  rw [Metric.mem_ball] at hx hyb ⊢
  calc dist y x ≤ dist y x₀ + dist x₀ x := dist_triangle y x₀ x
    _ < (t - 1 / ((n : ℝ) + 1)) + 1 / ((n : ℝ) + 1) :=
        add_lt_add hyb (dist_comm x x₀ ▸ hx)
    _ = t := sub_add_cancel t _

private lemma aemeasurable_weightedLocalLpAvg_finite_aux {E F : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    [TopologicalSpace F] [ContinuousENorm F] {μ : Measure E} [SigmaFinite μ] {w : E → ℝ≥0∞}
    (hw : Measurable w) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞) (t : ℝ)
    {f : E → F} (hf : AEStronglyMeasurable f μ) :
    AEMeasurable (weightedLocalLpAvg μ w p t f) μ := by
  let S : Set (E × E) := {z : E × E | dist z.1 z.2 < t}
  have hS : MeasurableSet S := measurableSet_lt measurable_dist measurable_const
  have hw_meas : Measurable (fun x : E ↦ μ.withDensity w (Metric.ball x t)) := by
    have heq : (fun x : E ↦ μ.withDensity w (Metric.ball x t)) =
        fun x : E ↦ ∫⁻ y, S.indicator (fun z : E × E ↦ w z.2) (x, y) ∂μ := by
      ext x
      rw [withDensity_apply w measurableSet_ball, ← lintegral_indicator measurableSet_ball]
      congr 1; ext y
      by_cases hy : y ∈ Metric.ball x t
      · have hxy : (x, y) ∈ S := by simpa [S, Metric.mem_ball, dist_comm] using hy
        simp [hy, hxy]
      · have hxy : (x, y) ∉ S := by simpa [S, Metric.mem_ball, dist_comm] using hy
        simp [hy, hxy]
    rw [heq]
    exact (hw.comp measurable_snd).indicator hS |>.lintegral_prod_right'
  have hnorm_aem :
      AEMeasurable (fun x : E ↦ eLpNorm f p ((μ.withDensity w).restrict (Metric.ball x t))) μ := by
    have hfn : AEMeasurable (fun y : E ↦ w y * ‖f y‖ₑ ^ p.toReal) μ :=
      hw.aemeasurable.mul (hf.eNorm.pow_const p.toReal)
    have hprod : AEMeasurable (S.indicator (fun z : E × E ↦ w z.2 * ‖f z.2‖ₑ ^ p.toReal))
        (μ.prod μ) :=
      hfn.comp_snd.indicator hS
    have hint_aem :
        AEMeasurable (fun x : E ↦
          ∫⁻ y, S.indicator (fun z : E × E ↦ w z.2 * ‖f z.2‖ₑ ^ p.toReal) (x, y) ∂μ) μ :=
      hprod.lintegral_prod_right'
    have heq :
        (fun x : E ↦ eLpNorm f p ((μ.withDensity w).restrict (Metric.ball x t))) =
          fun x : E ↦
            (∫⁻ y, S.indicator (fun z : E × E ↦ w z.2 * ‖f z.2‖ₑ ^ p.toReal) (x, y) ∂μ) ^
              (1 / p.toReal) := by
      ext x
      have hf_w : AEStronglyMeasurable f ((μ.withDensity w).restrict (Metric.ball x t)) :=
        (hf.mono_ac (withDensity_absolutelyContinuous μ w)).restrict
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hf_w]
      congr 1
      have hset :
          ∫⁻ y in Metric.ball x t, ‖f y‖ₑ ^ p.toReal ∂(μ.withDensity w) =
            ∫⁻ y in Metric.ball x t, w y * ‖f y‖ₑ ^ p.toReal ∂μ :=
        setLIntegral_withDensity_eq_lintegral_mul₀ hw.aemeasurable
          (hf.eNorm.pow_const p.toReal) measurableSet_ball
      rw [hset, ← lintegral_indicator measurableSet_ball]
      congr 1; ext y
      by_cases hy : y ∈ Metric.ball x t
      · have hxy : (x, y) ∈ S := by simpa [S, Metric.mem_ball, dist_comm] using hy
        simp [hy, hxy]
      · have hxy : (x, y) ∉ S := by simpa [S, Metric.mem_ball, dist_comm] using hy
        simp [hy, hxy]
    rw [heq]
    exact hint_aem.pow_const (1 / p.toReal)
  exact (hw_meas.pow_const (-1 / p.toReal)).aemeasurable.mul hnorm_aem

lemma aemeasurable_weightedLocalLpAvg {E F : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    [TopologicalSpace F] [ContinuousENorm F] {μ : Measure E} [SigmaFinite μ] {w : E → ℝ≥0∞}
    (hw : Measurable w) (p : ℝ≥0∞) (t : ℝ) {f : E → F} (hf : AEStronglyMeasurable f μ) :
    AEMeasurable (weightedLocalLpAvg μ w p t f) μ := by
  by_cases hp0 : p = 0
  · subst hp0
    have h0 : weightedLocalLpAvg μ w 0 t f = 0 := by
      ext x
      have hf_w : AEStronglyMeasurable f ((μ.withDensity w).restrict (Metric.ball x t)) :=
        (hf.mono_ac (withDensity_absolutelyContinuous μ w)).restrict
      simp [weightedLocalLpAvg_apply, eLpNorm_exponent_zero hf_w]
    rw [h0]
    exact aemeasurable_const
  by_cases hp_top : p = ∞
  · subst hp_top
    have heq :
        weightedLocalLpAvg μ w ∞ t f =
          fun x : E ↦ eLpNormEssSup f ((μ.withDensity w).restrict (Metric.ball x t)) := by
      ext x
      have hf_w : AEStronglyMeasurable f ((μ.withDensity w).restrict (Metric.ball x t)) :=
        (hf.mono_ac (withDensity_absolutelyContinuous μ w)).restrict
      simp [weightedLocalLpAvg_apply, eLpNorm_exponent_top hf_w]
    rw [heq]
    exact (measurable_eLpNormEssSup_restrict_ball_aux (μ.withDensity w) t f).aemeasurable
  exact aemeasurable_weightedLocalLpAvg_finite_aux hw hp0 hp_top t hf

lemma aestronglyMeasurable_weightedLocalLpAvg {E F : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    [TopologicalSpace F] [ContinuousENorm F] {μ : Measure E} [SigmaFinite μ] {w : E → ℝ≥0∞}
    (hw : Measurable w) (v : E → ℝ≥0∞) (p : ℝ≥0∞) (t : ℝ) {f : E → F}
    (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (weightedLocalLpAvg μ w p t f) (μ.withDensity v) :=
  ((aemeasurable_weightedLocalLpAvg hw p t hf).mono_ac
    (withDensity_absolutelyContinuous μ v)).aestronglyMeasurable

end Measurability

end Papers.arxiv_2607_01260
