module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joe Kamimoto, Hiromichi Mizuno, Toshihiro
   Nose, "Analytic continuation of local zeta functions to a slit complex plane: the
   one-dimensional case", arXiv:2608.07972, https://arxiv.org/abs/2608.07972. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Support

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Basic Carriers for One-Dimensional Local Zeta Functions

This module formalizes the foundational analytic objects of Section 1 and the integral
splitting setup of Section 3 in Joe Kamimoto, Hiromichi Mizuno, and Toshihiro Nose,
*Analytic continuation of local zeta functions to a slit complex plane: the one-dimensional
case* (`arXiv:2608.07972`, `KMN260808.tex`).

## Main declarations

* `Papers.arxiv_2608_07972.rightHalfPlane` and `rightHalfPlaneENN`: open half-planes
  $\{s \in \mathbb{C} : \mathrm{Re}(s) > -a\}$ for finite $a \in \mathbb{R}$ and extended
  thresholds $c \in [0, \infty]$.
* `Papers.arxiv_2608_07972.slitPlaneAt` and `slitPlaneENN`: complex planes cut along the
  closed negative ray $(-\infty, -a]$ (and $\mathbb{C}$ when $c = \infty$).
* `Papers.arxiv_2608_07972.SlitContinuable` and `SlitContinuableENN`: existence of a
  holomorphic extension from the convergence half-plane to the cut complex plane.
* `Papers.arxiv_2608_07972.localZeta`, `localZetaND`, and `oneSidedLocalZeta`: the local
  zeta integrals $Z_\phi(s; f)$ on $\mathbb{R}$ and $\mathbb{R}^n$, and the one-sided integral
  $\mathcal{Z}(s)$ on $(0, \infty)$.
* `Papers.arxiv_2608_07972.logCanonicalThreshold`: the log canonical threshold $c_0(f) \in
  [0, \infty]$ defined via local $L^1$ integrability of $|f|^{-c}$ near the origin.
* `Papers.arxiv_2608_07972.logCanonicalThreshold_eq_top_of_ne_zero` and
  `localZeta_differentiable_of_ne_zero`: when $f(0) \neq 0$, $c_0(f) = \infty$ and $Z_\phi(s; f)$
  is an entire function when $\mathrm{supp}(\phi)$ avoids zeros of $f$.
* `Papers.arxiv_2608_07972.logCanonicalThreshold_id`: $c_0(x \mapsto x) = 1$.
* `Papers.arxiv_2608_07972.localZeta_differentiableOn_rightHalfPlane` and
  `oneSidedLocalZeta_differentiableOn_rightHalfPlane`: holomorphy of $Z_\phi(s; f)$ and
  $\mathcal{Z}(s)$ on $\mathrm{Re}(s) > -c$ under integrability of $|f|^{-c}$.
* `Papers.arxiv_2608_07972.localZeta_eq_oneSided_add_neg`: two-sided decomposition into
  positive and negative half-line integrals.

## Source correspondence

* Equation `eqn:1.1` (`KMN260808.tex:160-163`): `localZetaND`, `localZeta`,
  `localZeta_eq_localZetaND_one`.
* Convergence half-plane holomorphy (`KMN260808.tex:171-183`, `819-822`):
  `localZeta_differentiableOn_rightHalfPlane`,
  `oneSidedLocalZeta_differentiableOn_rightHalfPlane`.
* Unlabelled threshold display (`KMN260808.tex:174-179`): `logCanonicalThreshold`,
  `logCanonicalThreshold_id`.
* Section 1 nonvanishing remark (`KMN260808.tex:206-208`):
  `logCanonicalThreshold_eq_top_of_ne_zero`, `localZeta_differentiable_of_ne_zero`.
* Equation `eqn:3.1` (`KMN260808.tex:814-816`) and equation `eqn:3.4` (`KMN260808.tex:868-872`):
  `oneSidedLocalZeta`, `localZeta_eq_oneSided_add_neg`.

## Formalization Notes

None in the definitions and basic convergence properties formalized in this file; see
`README.md#formalization-notes` for the downstream slit-continuation claims.
-/

public section

namespace Papers.arxiv_2608_07972

open MeasureTheory Complex Filter Set
open scoped Topology ENNReal NNReal

/-! ### Half-planes and slit complex planes -/

/-- The open right half-plane $\{s \in \mathbb{C} : \mathrm{Re}(s) > -a\}$. -/
def rightHalfPlane (a : ℝ) : Set ℂ :=
  {s : ℂ | -a < s.re}

theorem rightHalfPlane_def (a : ℝ) :
    rightHalfPlane a = {s : ℂ | -a < s.re} := by rfl

@[simp]
theorem mem_rightHalfPlane_iff {a : ℝ} {s : ℂ} :
    s ∈ rightHalfPlane a ↔ -a < s.re := by rfl

/-- The half-plane `rightHalfPlane a` is open in `ℂ`. -/
theorem isOpen_rightHalfPlane (a : ℝ) : IsOpen (rightHalfPlane a) :=
  isOpen_lt continuous_const Complex.continuous_re

/-- The open right half-plane $\{s \in \mathbb{C} : \mathrm{Re}(s) > -c\}$ for an extended
threshold $c \in [0, \infty]$, equal to $\mathbb{C}$ when $c = \infty$. -/
def rightHalfPlaneENN (c : ℝ≥0∞) : Set ℂ :=
  {s : ℂ | -(c : EReal) < (s.re : EReal)}

theorem rightHalfPlaneENN_def (c : ℝ≥0∞) :
    rightHalfPlaneENN c = {s : ℂ | -(c : EReal) < (s.re : EReal)} := by rfl

@[simp]
theorem mem_rightHalfPlaneENN_iff {c : ℝ≥0∞} {s : ℂ} :
    s ∈ rightHalfPlaneENN c ↔ -(c : EReal) < (s.re : EReal) := by rfl

/-- For a nonnegative real threshold, `rightHalfPlaneENN` agrees with `rightHalfPlane`. -/
theorem rightHalfPlaneENN_ofReal {a : ℝ} (ha : 0 ≤ a) :
    rightHalfPlaneENN (ENNReal.ofReal a) = rightHalfPlane a := by
  ext s
  simp only [mem_rightHalfPlaneENN_iff, mem_rightHalfPlane_iff, EReal.coe_ennreal_ofReal,
    max_eq_left ha, ← EReal.coe_neg, EReal.coe_lt_coe_iff]

@[simp]
theorem rightHalfPlaneENN_zero :
    rightHalfPlaneENN 0 = rightHalfPlane 0 := by
  simpa using rightHalfPlaneENN_ofReal le_rfl

@[simp]
theorem rightHalfPlaneENN_top :
    rightHalfPlaneENN ⊤ = Set.univ := by
  ext s
  simp [rightHalfPlaneENN]

/-- The extended right half-plane `rightHalfPlaneENN c` is open in `ℂ`. -/
theorem isOpen_rightHalfPlaneENN (c : ℝ≥0∞) : IsOpen (rightHalfPlaneENN c) := by
  cases c with
  | top => simp [isOpen_univ]
  | coe c₀ =>
    have h : rightHalfPlaneENN (c₀ : ℝ≥0∞) = rightHalfPlane (c₀ : ℝ) := by
      simpa using rightHalfPlaneENN_ofReal c₀.coe_nonneg
    rw [h]
    exact isOpen_rightHalfPlane c₀

/-- The complex plane cut along $(-\infty, -a]$, defined via translation of `Complex.slitPlane`. -/
def slitPlaneAt (a : ℝ) : Set ℂ :=
  {s : ℂ | s + (a : ℂ) ∈ Complex.slitPlane}

theorem slitPlaneAt_def (a : ℝ) :
    slitPlaneAt a = {s : ℂ | s + (a : ℂ) ∈ Complex.slitPlane} := by rfl

@[simp]
theorem mem_slitPlaneAt_iff {a : ℝ} {s : ℂ} :
    s ∈ slitPlaneAt a ↔ -a < s.re ∨ s.im ≠ 0 := by
  change s + (a : ℂ) ∈ Complex.slitPlane ↔ -a < s.re ∨ s.im ≠ 0
  rw [Complex.mem_slitPlane_iff]
  simp only [add_re, ofReal_re, add_im, ofReal_im, add_zero]
  constructor <;> intro h
  · exact h.imp (fun h1 ↦ by linarith) id
  · exact h.imp (fun h1 ↦ by linarith) id

@[simp]
theorem slitPlaneAt_zero : slitPlaneAt 0 = Complex.slitPlane := by
  ext s
  simp [slitPlaneAt]

/-- `slitPlaneAt a` is literally the complement in `ℂ` of the closed real ray $(-\infty, -a]$. -/
theorem slitPlaneAt_eq_compl_ray (a : ℝ) :
    slitPlaneAt a = ((fun t : ℝ ↦ (t : ℂ)) '' Set.Iic (-a))ᶜ := by
  ext s
  rw [mem_slitPlaneAt_iff, mem_compl_iff, mem_image]
  constructor
  · rintro (hre | him) ⟨t, ht, rfl⟩
    · simp only [ofReal_re] at hre
      linarith [mem_Iic.mp ht]
    · exact him (ofReal_im t)
  · intro h
    by_cases him : s.im = 0
    · left
      by_contra! hle
      apply h
      refine ⟨s.re, mem_Iic.mpr hle, ?_⟩
      exact Complex.ext rfl him.symm
    · exact Or.inr him

/-- The cut plane `slitPlaneAt a` is open in `ℂ`. -/
theorem isOpen_slitPlaneAt (a : ℝ) : IsOpen (slitPlaneAt a) :=
  Complex.isOpen_slitPlane.preimage (continuous_id.add continuous_const)

/-- The convergence half-plane is contained in the corresponding cut complex plane. -/
theorem rightHalfPlane_subset_slitPlaneAt (a : ℝ) :
    rightHalfPlane a ⊆ slitPlaneAt a :=
  fun _ hs ↦ mem_slitPlaneAt_iff.mpr (Or.inl hs)

/-- The complex plane cut along $(-\infty, -c]$ for an extended threshold $c \in [0, \infty]$,
equal to $\mathbb{C}$ when $c = \infty$. -/
def slitPlaneENN (c : ℝ≥0∞) : Set ℂ :=
  {s : ℂ | -(c : EReal) < (s.re : EReal) ∨ s.im ≠ 0}

theorem slitPlaneENN_def (c : ℝ≥0∞) :
    slitPlaneENN c = {s : ℂ | -(c : EReal) < (s.re : EReal) ∨ s.im ≠ 0} := by rfl

@[simp]
theorem mem_slitPlaneENN_iff {c : ℝ≥0∞} {s : ℂ} :
    s ∈ slitPlaneENN c ↔ -(c : EReal) < (s.re : EReal) ∨ s.im ≠ 0 := by rfl

/-- For a nonnegative real threshold, `slitPlaneENN` agrees with `slitPlaneAt`. -/
theorem slitPlaneENN_ofReal {a : ℝ} (ha : 0 ≤ a) :
    slitPlaneENN (ENNReal.ofReal a) = slitPlaneAt a := by
  ext s
  simp only [mem_slitPlaneENN_iff, mem_slitPlaneAt_iff, EReal.coe_ennreal_ofReal,
    max_eq_left ha, ← EReal.coe_neg, EReal.coe_lt_coe_iff]

@[simp]
theorem slitPlaneENN_zero : slitPlaneENN 0 = Complex.slitPlane := by
  rw [← ENNReal.ofReal_zero, slitPlaneENN_ofReal le_rfl, slitPlaneAt_zero]

@[simp]
theorem slitPlaneENN_top : slitPlaneENN ⊤ = Set.univ := by
  ext s
  simp [slitPlaneENN]

/-- The extended cut plane `slitPlaneENN c` is open in `ℂ`. -/
theorem isOpen_slitPlaneENN (c : ℝ≥0∞) : IsOpen (slitPlaneENN c) := by
  have h : slitPlaneENN c = rightHalfPlaneENN c ∪ {s : ℂ | s.im ≠ 0} := by
    ext s
    rfl
  rw [h]
  exact (isOpen_rightHalfPlaneENN c).union (isOpen_ne.preimage Complex.continuous_im)

/-- `rightHalfPlaneENN c` is contained in `slitPlaneENN c`. -/
theorem rightHalfPlaneENN_subset_slitPlaneENN (c : ℝ≥0∞) :
    rightHalfPlaneENN c ⊆ slitPlaneENN c :=
  fun _ hs ↦ Or.inl hs

/-- `Complex.slitPlane` is contained in `slitPlaneENN c` for every $c \in [0, \infty]$. -/
theorem slitPlane_subset_slitPlaneENN (c : ℝ≥0∞) :
    Complex.slitPlane ⊆ slitPlaneENN c := by
  intro s hs
  rw [Complex.mem_slitPlane_iff] at hs
  rcases hs with hre | him
  · left
    have hnonpos : -(c : EReal) ≤ 0 := by
      cases c with
      | top => simp
      | coe c₀ =>
        change -((c₀ : ℝ) : EReal) ≤ ((0 : ℝ) : EReal)
        rw [← EReal.coe_neg, EReal.coe_le_coe_iff]
        exact neg_nonpos.mpr c₀.coe_nonneg
    exact lt_of_le_of_lt hnonpos (EReal.coe_pos.mpr hre)
  · exact Or.inr him

/-- The union of `rightHalfPlaneENN c` and `Complex.slitPlane` equals `slitPlaneENN c`. -/
theorem rightHalfPlaneENN_union_slitPlane (c : ℝ≥0∞) :
    rightHalfPlaneENN c ∪ Complex.slitPlane = slitPlaneENN c := by
  apply Subset.antisymm
  · exact union_subset (rightHalfPlaneENN_subset_slitPlaneENN c) (slitPlane_subset_slitPlaneENN c)
  · intro s hs
    rcases hs with hre | him
    · exact Or.inl hre
    · exact Or.inr (Complex.mem_slitPlane_iff.mpr (Or.inr him))

/-! ### Holomorphic continuation predicates -/

/-- A function $F : \mathbb{C} \to \mathbb{C}$ is holomorphically continuable to
$\mathbb{C} \setminus (-\infty, -a]$ if there exists a complex-differentiable function on
`slitPlaneAt a` agreeing with $F$ on `rightHalfPlane a`. -/
def SlitContinuable (F : ℂ → ℂ) (a : ℝ) : Prop :=
  ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (slitPlaneAt a) ∧ Set.EqOn G F (rightHalfPlane a)

@[simp]
theorem slitContinuable_iff {F : ℂ → ℂ} {a : ℝ} :
    SlitContinuable F a ↔
      ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (slitPlaneAt a) ∧ Set.EqOn G F (rightHalfPlane a) := by
  rfl

/-- Extended-threshold version of `SlitContinuable` over `slitPlaneENN c` and
`rightHalfPlaneENN c`. -/
def SlitContinuableENN (F : ℂ → ℂ) (c : ℝ≥0∞) : Prop :=
  ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (slitPlaneENN c) ∧ Set.EqOn G F (rightHalfPlaneENN c)

@[simp]
theorem slitContinuableENN_iff {F : ℂ → ℂ} {c : ℝ≥0∞} :
    SlitContinuableENN F c ↔
      ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (slitPlaneENN c) ∧ Set.EqOn G F (rightHalfPlaneENN c) := by
  rfl

/-- For finite $a \ge 0$, `SlitContinuableENN` at `ENNReal.ofReal a` coincides with
`SlitContinuable` at $a$. -/
theorem slitContinuableENN_ofReal {F : ℂ → ℂ} {a : ℝ} (ha : 0 ≤ a) :
    SlitContinuableENN F (ENNReal.ofReal a) ↔ SlitContinuable F a := by
  simp only [slitContinuableENN_iff, slitContinuable_iff, slitPlaneENN_ofReal ha,
    rightHalfPlaneENN_ofReal ha]

/-! ### Local zeta functions and log canonical threshold -/

/-- The $n$-dimensional local zeta function
$Z_\phi(s; f) = \int_{\mathbb{R}^n} |f(x)|^s \phi(x)\,dx$. -/
noncomputable def localZetaND (n : ℕ) (φ f : (Fin n → ℝ) → ℝ) (s : ℂ) : ℂ :=
  ∫ x : Fin n → ℝ, Complex.ofReal (|f x|) ^ s * Complex.ofReal (φ x)

theorem localZetaND_def (n : ℕ) (φ f : (Fin n → ℝ) → ℝ) (s : ℂ) :
    localZetaND n φ f s =
      ∫ x : Fin n → ℝ, Complex.ofReal (|f x|) ^ s * Complex.ofReal (φ x) := by rfl

/-- The one-dimensional local zeta function
$Z_\phi(s; f) = \int_{\mathbb{R}} |f(x)|^s \phi(x)\,dx$. -/
noncomputable def localZeta (φ f : ℝ → ℝ) (s : ℂ) : ℂ :=
  ∫ x : ℝ, Complex.ofReal (|f x|) ^ s * Complex.ofReal (φ x)

theorem localZeta_def (φ f : ℝ → ℝ) (s : ℂ) :
    localZeta φ f s = ∫ x : ℝ, Complex.ofReal (|f x|) ^ s * Complex.ofReal (φ x) := by rfl

/-- The one-dimensional `localZeta` agrees with `localZetaND 1` under evaluation at `0 : Fin 1`. -/
theorem localZeta_eq_localZetaND_one (φ f : ℝ → ℝ) (s : ℂ) :
    localZeta φ f s = localZetaND 1 (fun x ↦ φ (x 0)) (fun x ↦ f (x 0)) s := by
  rw [localZeta_def, localZetaND_def]
  have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ) volume volume :=
    MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  exact (hmp.integral_comp'
    (fun y : ℝ ↦ Complex.ofReal (|f y|) ^ s * Complex.ofReal (φ y))).symm

/-- The one-sided local zeta function
$\mathcal{Z}(s) = \int_0^\infty |f(x)|^s \phi(x)\,dx$. -/
noncomputable def oneSidedLocalZeta (φ f : ℝ → ℝ) (s : ℂ) : ℂ :=
  ∫ x : ℝ in Set.Ioi 0, Complex.ofReal (|f x|) ^ s * Complex.ofReal (φ x)

theorem oneSidedLocalZeta_def (φ f : ℝ → ℝ) (s : ℂ) :
    oneSidedLocalZeta φ f s =
      ∫ x : ℝ in Set.Ioi 0, Complex.ofReal (|f x|) ^ s * Complex.ofReal (φ x) := by rfl

/-- When the integrand $|f(x)|^s \phi(x)$ is integrable on $\mathbb{R}$, the two-sided local zeta
function splits into the sum of positive and negative half-line integrals. -/
theorem localZeta_eq_oneSided_add_neg {φ f : ℝ → ℝ} {s : ℂ}
    (hint : Integrable (fun x : ℝ ↦ Complex.ofReal (|f x|) ^ s * Complex.ofReal (φ x)) volume) :
    localZeta φ f s =
      oneSidedLocalZeta φ f s +
        oneSidedLocalZeta (fun x ↦ φ (-x)) (fun x ↦ f (-x)) s := by
  rw [localZeta_def, oneSidedLocalZeta_def, oneSidedLocalZeta_def]
  have hsplit := integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hint
  rw [← hsplit, compl_Ioi, Measure.restrict_congr_set Iio_ae_eq_Iic.symm]
  congr 1
  have hneg := integral_neg_eq_self
    (Set.indicator (Set.Ioi (0 : ℝ))
      (fun y : ℝ ↦ Complex.ofReal (|f (-y)|) ^ s * Complex.ofReal (φ (-y)))) volume
  rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi]
  convert hneg using 2
  ext x
  by_cases hx : x < 0
  · have hnx : 0 < -x := neg_pos.mpr hx
    simp [hx, hnx]
  · have hnx : ¬ (0 < -x) := by linarith
    simp [hx, hnx]

/-- The log canonical threshold (or extendibility exponent) of $f : \mathbb{R} \to \mathbb{R}$ at
the origin, taking values in $[0, \infty]$:
$c_0(f) = \sup\{c \ge 0 : |f|^{-c} \in L^1(U) \text{ for some } U \in \mathcal{N}(0)\}$.
Using the extended nonnegative lower Lebesgue integral ensures $|0|^{-c} = \infty$ for $c > 0$,
avoiding real division-by-zero conventions. -/
noncomputable def logCanonicalThreshold (f : ℝ → ℝ) : ℝ≥0∞ :=
  sSup {c : ℝ≥0∞ | ∃ c₀ : ℝ≥0, c = c₀ ∧
    ∃ U ∈ 𝓝 (0 : ℝ), ∫⁻ x in U, (ENNReal.ofReal |f x|) ^ (-(c₀ : ℝ)) ∂volume < ⊤}

theorem logCanonicalThreshold_def (f : ℝ → ℝ) :
    logCanonicalThreshold f =
      sSup {c : ℝ≥0∞ | ∃ c₀ : ℝ≥0, c = c₀ ∧
        ∃ U ∈ 𝓝 (0 : ℝ), ∫⁻ x in U, (ENNReal.ofReal |f x|) ^ (-(c₀ : ℝ)) ∂volume < ⊤} := by rfl

/-- If $f$ is continuous at $0$ and $f(0) \neq 0$, then $c_0(f) = \infty$. -/
theorem logCanonicalThreshold_eq_top_of_ne_zero {f : ℝ → ℝ}
    (hcont : ContinuousAt f 0) (hne : f 0 ≠ 0) :
    logCanonicalThreshold f = ⊤ := by
  rw [logCanonicalThreshold_def]
  refine ENNReal.eq_top_of_forall_nnreal_le fun c₀ ↦ le_sSup ?_
  have hpos : 0 < |f 0| / 2 := half_pos (abs_pos.mpr hne)
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ), |f 0| / 2 < |f x| :=
    hcont.abs.eventually (lt_mem_nhds (half_lt_self (abs_pos.mpr hne)))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨c₀, rfl, Set.Ioo (-δ) δ, Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ, ?_⟩
  set C : ℝ≥0∞ := ENNReal.ofReal ((|f 0| / 2) ^ (-(c₀ : ℝ)))
  have hle : ∫⁻ x in Set.Ioo (-δ) δ, (ENNReal.ofReal |f x|) ^ (-(c₀ : ℝ)) ∂volume ≤
      ∫⁻ _ in Set.Ioo (-δ) δ, C ∂volume := by
    refine setLIntegral_mono' measurableSet_Ioo fun x hx ↦ ?_
    have hdx : dist x 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact hx
    have hfx : |f 0| / 2 < |f x| := hball hdx
    have hfx_pos : 0 < |f x| := lt_trans hpos hfx
    rw [ENNReal.ofReal_rpow_of_pos hfx_pos]
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_nonpos hpos hfx.le (neg_nonpos.mpr c₀.coe_nonneg))
  refine lt_of_le_of_lt hle ?_
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- The log canonical threshold of the identity function $x \mapsto x$ on $\mathbb{R}$ is $1$. -/
theorem logCanonicalThreshold_id :
    logCanonicalThreshold (fun x : ℝ ↦ x) = 1 := by
  rw [logCanonicalThreshold_def]
  apply le_antisymm
  · refine sSup_le ?_
    rintro _ ⟨c₀, rfl, U, hU, hint⟩
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hU
    have hIoo : Set.Ioo (0 : ℝ) δ ⊆ U := fun x hx ↦ by
      apply hsub
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx.1]
      exact hx.2
    have hlt : ∫⁻ x in Set.Ioo (0 : ℝ) δ, ENNReal.ofReal (x ^ (-(c₀ : ℝ))) ∂volume < ⊤ := by
      refine lt_of_le_of_lt ?_ hint
      calc
        ∫⁻ x in Set.Ioo (0 : ℝ) δ, ENNReal.ofReal (x ^ (-(c₀ : ℝ))) ∂volume
          = ∫⁻ x in Set.Ioo (0 : ℝ) δ, (ENNReal.ofReal |x|) ^ (-(c₀ : ℝ)) ∂volume := by
            refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
            rw [abs_of_pos hx.1, ENNReal.ofReal_rpow_of_pos hx.1]
        _ ≤ ∫⁻ x in U, (ENNReal.ofReal |x|) ^ (-(c₀ : ℝ)) ∂volume :=
            lintegral_mono_set hIoo
    have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (-(c₀ : ℝ))) (Set.Ioo 0 δ) :=
      continuousOn_id.rpow_const fun x hx ↦ Or.inl (ne_of_gt hx.1)
    have haesm : AEStronglyMeasurable (fun x : ℝ ↦ x ^ (-(c₀ : ℝ)))
        (volume.restrict (Set.Ioo 0 δ)) :=
      hcont.aestronglyMeasurable measurableSet_Ioo
    have hfin : HasFiniteIntegral (fun x : ℝ ↦ x ^ (-(c₀ : ℝ)))
        (volume.restrict (Set.Ioo 0 δ)) := by
      rw [HasFiniteIntegral]
      refine lt_of_le_of_lt (lintegral_mono_ae ?_) hlt
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg hx.1.le _)]
    have hint_rpow : IntegrableOn (fun x : ℝ ↦ x ^ (-(c₀ : ℝ))) (Set.Ioo 0 δ) volume :=
      ⟨haesm, hfin⟩
    have hc : -1 < -(c₀ : ℝ) := (intervalIntegral.integrableOn_Ioo_rpow_iff hδ).mp hint_rpow
    have hc1 : (c₀ : ℝ) ≤ 1 := by linarith
    exact_mod_cast hc1
  · refine le_of_forall_lt fun r hr ↦ ?_
    cases r with
    | top => exact absurd hr (not_lt_of_ge le_top)
    | coe c₀ =>
      have hc₀ : (c₀ : ℝ) < 1 := by exact_mod_cast hr
      have hmid_nn : 0 ≤ ((c₀ : ℝ) + 1) / 2 := by
        have := c₀.coe_nonneg
        linarith
      let m : ℝ≥0 := ⟨((c₀ : ℝ) + 1) / 2, hmid_nn⟩
      refine lt_sSup_iff.mpr ⟨(m : ℝ≥0∞), ?_, ?_⟩
      · refine ⟨m, rfl, Set.Ioo (-1) 1, Ioo_mem_nhds (by norm_num) (by norm_num), ?_⟩
        have hm_lt : -(1 : ℝ) < -(m : ℝ) := by
          change -1 < -(((c₀ : ℝ) + 1) / 2)
          linarith
        have hpos_int : IntegrableOn (fun x : ℝ ↦ x ^ (-(m : ℝ))) (Set.Ioo 0 1) volume :=
          (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr hm_lt
        have hneg_int : IntegrableOn (fun x : ℝ ↦ |x| ^ (-(m : ℝ))) (Set.Ioo (-1) 0) volume := by
          have h1 : IntegrableOn (fun x : ℝ ↦ (-x) ^ (-(m : ℝ))) (Set.Ioo (-1) 0) volume := by
            have := MeasureTheory.IntegrableOn.comp_neg hpos_int
            simpa [neg_Ioo] using this
          refine h1.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
          rw [abs_of_neg hx.2]
        have hunion : Set.Ioo (-1 : ℝ) 1 = Set.Ioo (-1) 0 ∪ {0} ∪ Set.Ioo 0 1 := by
          ext x
          simp only [mem_Ioo, mem_union, mem_singleton_iff]
          constructor
          · intro ⟨h1, h2⟩
            rcases lt_trichotomy x 0 with hlt | rfl | hgt
            · exact Or.inl (Or.inl ⟨h1, hlt⟩)
            · exact Or.inl (Or.inr rfl)
            · exact Or.inr ⟨hgt, h2⟩
          · rintro ((⟨h1, h2⟩ | rfl) | ⟨h1, h2⟩) <;> constructor <;> linarith
        rw [hunion]
        refine lt_of_le_of_lt (lintegral_union_le _ _ _) (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
        · refine lt_of_le_of_lt (lintegral_union_le _ _ _) (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
          · have h_eq : ∫⁻ x in Set.Ioo (-1 : ℝ) 0, (ENNReal.ofReal |x|) ^ (-(m : ℝ)) ∂volume =
                ∫⁻ x in Set.Ioo (-1 : ℝ) 0, ENNReal.ofReal (|x| ^ (-(m : ℝ))) ∂volume := by
              refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
              exact ENNReal.ofReal_rpow_of_pos (abs_pos.mpr (ne_of_lt hx.2))
            rw [h_eq]
            refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioo fun x _ ↦ ?_)
              hneg_int.hasFiniteIntegral
            rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg x) _)]
          · simp
        · have h_eq : ∫⁻ x in Set.Ioo (0 : ℝ) 1, (ENNReal.ofReal |x|) ^ (-(m : ℝ)) ∂volume =
              ∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ (-(m : ℝ))) ∂volume := by
            refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
            rw [abs_of_pos hx.1, ENNReal.ofReal_rpow_of_pos hx.1]
          rw [h_eq]
          refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioo fun x hx ↦ ?_)
            hpos_int.hasFiniteIntegral
          rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg hx.1.le _)]
      · have hlt_m : (c₀ : ℝ) < (m : ℝ) := by
          change (c₀ : ℝ) < ((c₀ : ℝ) + 1) / 2
          linarith
        exact_mod_cast hlt_m

/-! ### Parametric holomorphy of local zeta integrals -/

private lemma rpow_mul_abs_log_le {t η M : ℝ} (ht : 0 < t) (htM : t ≤ M)
    (hη : 0 < η) (hM1 : 1 ≤ M) :
    t ^ η * |Real.log t| ≤ M ^ (2 * η) / η := by
  rcases le_or_gt t 1 with ht1 | ht1
  · have hu_pos : 0 < (t ^ η)⁻¹ := inv_pos.mpr (Real.rpow_pos_of_pos ht η)
    have hlog_le : Real.log ((t ^ η)⁻¹) ≤ (t ^ η)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos hu_pos
    have hlog_eq : Real.log ((t ^ η)⁻¹) = -η * Real.log t := by
      rw [Real.log_inv, Real.log_rpow ht]
      ring
    have hlog_nonpos : Real.log t ≤ 0 := Real.log_nonpos ht.le ht1
    have habs : |Real.log t| = -Real.log t := abs_of_nonpos hlog_nonpos
    have hprod : t ^ η * (η * (-Real.log t)) ≤ 1 := by
      have h1 : η * (-Real.log t) ≤ (t ^ η)⁻¹ := by linarith
      calc
        t ^ η * (η * (-Real.log t)) ≤ t ^ η * (t ^ η)⁻¹ :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos ht η).le
        _ = 1 := mul_inv_cancel₀ (ne_of_gt (Real.rpow_pos_of_pos ht η))
    have hbound1 : t ^ η * |Real.log t| ≤ 1 / η := by
      rw [habs, le_div_iff₀ hη]
      linarith
    refine hbound1.trans (div_le_div_of_nonneg_right ?_ hη.le)
    exact Real.one_le_rpow hM1 (by positivity)
  · have hlog_pos : 0 < Real.log t := Real.log_pos ht1
    have habs : |Real.log t| = Real.log t := abs_of_pos hlog_pos
    have hlog_le : Real.log t ≤ t ^ η / η := by
      have hsub := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht η)
      rw [Real.log_rpow ht] at hsub
      rw [le_div_iff₀ hη, mul_comm]
      linarith
    rw [habs]
    calc
      t ^ η * Real.log t ≤ t ^ η * (t ^ η / η) :=
        mul_le_mul_of_nonneg_left hlog_le (Real.rpow_pos_of_pos ht η).le
      _ = t ^ (2 * η) / η := by
        rw [← mul_div_assoc, ← Real.rpow_add ht]
        ring_nf
      _ ≤ M ^ (2 * η) / η :=
        div_le_div_of_nonneg_right
          (Real.rpow_le_rpow ht.le htM (by positivity)) hη.le

private lemma differentiableOn_setIntegral_abs_cpow {φ f : ℝ → ℝ} {S : Set ℝ} {c : ℝ}
    (_hS : MeasurableSet S) (hf_cont : ContinuousOn f (tsupport φ)) (hφ_cont : Continuous φ)
    (hφ_supp : HasCompactSupport φ)
    (hf_ne : ∀ᵐ x ∂volume.restrict S, x ∈ tsupport φ → f x ≠ 0)
    (hc_int : IntegrableOn (fun x : ℝ ↦ |f x| ^ (-c)) (S ∩ tsupport φ) volume) :
    DifferentiableOn ℂ
      (fun s : ℂ ↦ ∫ x in S, Complex.ofReal (|f x|) ^ s * Complex.ofReal (φ x))
      (rightHalfPlane c) := by
  intro s₀ hs₀
  rw [mem_rightHalfPlane_iff] at hs₀
  refine DifferentiableAt.differentiableWithinAt ?_
  set K := tsupport φ
  have hK_comp : IsCompact K := hφ_supp
  have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℝ, ∀ x ∈ K, |f x| ≤ M₀ := by
    rcases K.eq_empty_or_nonempty with hK0 | hKne
    · refine ⟨1, fun x hx ↦ ?_⟩
      simp [hK0] at hx
    · obtain ⟨x₀, _, hmax⟩ := hK_comp.exists_isMaxOn hKne hf_cont.abs
      exact ⟨|f x₀|, fun x hx ↦ hmax hx⟩
  set M : ℝ := max 1 M₀
  have hM1 : 1 ≤ M := le_max_left 1 M₀
  have hf_le_M : ∀ x ∈ K, |f x| ≤ M := fun x hx ↦ (hM₀ x hx).trans (le_max_right 1 M₀)
  obtain ⟨Bφ, hBφ⟩ : ∃ Bφ : ℝ, 0 ≤ Bφ ∧ ∀ x, |φ x| ≤ Bφ := by
    obtain ⟨C, hC⟩ := hφ_supp.exists_bound_of_continuous hφ_cont
    exact ⟨max 0 C, le_max_left 0 C, fun x ↦ (hC x).trans (le_max_right 0 C)⟩
  set η : ℝ := (s₀.re + c) / 3
  have hη : 0 < η := by dsimp [η]; linarith
  let F : ℂ → ℝ → ℂ := fun z x ↦ Complex.ofReal (|f x|) ^ z * Complex.ofReal (φ x)
  let F' : ℂ → ℝ → ℂ := fun z x ↦
    Complex.ofReal (|f x|) ^ z * Complex.ofReal (Real.log (|f x|)) * Complex.ofReal (φ x)
  set C_dom : ℝ := M ^ (2 * η) / η * (1 + M ^ (s₀.re + c + η)) * Bφ
  let bound : ℝ → ℝ := Set.indicator K (fun x ↦ C_dom * |f x| ^ (-c))
  have hmeas_diff : MeasurableSet (K \ {x | f x = 0}) := by
    have hclosed : IsClosed (K ∩ {x | f x = 0}) :=
      hf_cont.preimage_isClosed_of_isClosed hK_comp.isClosed isClosed_singleton
    have hdiff_eq : K \ {x | f x = 0} = K \ (K ∩ {x | f x = 0}) := by ext; simp +contextual
    rw [hdiff_eq]
    exact hK_meas.diff hclosed.measurableSet
  have hcont_abs : ContinuousOn (fun y : ℝ ↦ |f y|) (K \ {y | f y = 0}) :=
    hf_cont.abs.mono Set.sdiff_subset
  have hcont_ofReal_abs : ContinuousOn (fun y : ℝ ↦ Complex.ofReal (|f y|))
      (K \ {y | f y = 0}) :=
    Complex.continuous_ofReal.comp_continuousOn hcont_abs
  have hF_meas : ∀ᶠ z in 𝓝 s₀, AEStronglyMeasurable (F z) (volume.restrict S) := by
    refine Eventually.of_forall fun z ↦ ?_
    have hcont_pos : ContinuousOn (F z) (K \ {x | f x = 0}) := by
      refine (hcont_ofReal_abs.cpow_const fun y hy ↦ ?_).mul
        (Complex.continuous_ofReal.comp hφ_cont).continuousOn
      exact Or.inl (Complex.ofReal_re _ ▸ abs_pos.mpr hy.2)
    have hae_eq : Set.indicator (K \ {x | f x = 0}) (F z) =ᵐ[volume.restrict S] F z := by
      filter_upwards [hf_ne] with x hxne
      by_cases hxK : x ∈ K
      · have hxKd : x ∈ K \ {y | f y = 0} := ⟨hxK, hxne hxK⟩
        simp [hxKd]
      · have hxKd : x ∉ K \ {y | f y = 0} := fun h ↦ hxK h.1
        have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hxK
        simp [F, hxKd, hφ0]
    have hind_meas : AEStronglyMeasurable (Set.indicator (K \ {x | f x = 0}) (F z)) volume :=
      (aestronglyMeasurable_indicator_iff hmeas_diff).mpr
        (hcont_pos.aestronglyMeasurable hmeas_diff)
    exact (hind_meas.mono_measure Measure.restrict_le_self).congr hae_eq
  have hF_int : Integrable (F s₀) (volume.restrict S) := by
    have hbound_s0 : Integrable (Set.indicator K
        (fun x ↦ (M ^ (s₀.re + c) * Bφ) * |f x| ^ (-c))) (volume.restrict S) := by
      rw [integrable_indicator_iff hK_meas]
      have hint_inter : IntegrableOn (fun x : ℝ ↦ (M ^ (s₀.re + c) * Bφ) * |f x| ^ (-c))
          (K ∩ S) volume := by
        rw [Set.inter_comm]
        exact hc_int.const_mul _
      rwa [IntegrableOn, Measure.restrict_restrict hK_meas]
    refine hbound_s0.mono' hF_meas.self_of_nhds ?_
    filter_upwards [hf_ne] with x hxne
    by_cases hxK : x ∈ K
    · have hfx : 0 < |f x| := abs_pos.mpr (hxne hxK)
      simp only [F, hxK, indicator_of_mem, Complex.norm_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos hfx, Complex.norm_real, Real.norm_eq_abs]
      have hsplit : |f x| ^ s₀.re = |f x| ^ (s₀.re + c) * |f x| ^ (-c) := by
        rw [← Real.rpow_add hfx]
        congr 1
        ring
      rw [hsplit]
      have h1 : |f x| ^ (s₀.re + c) ≤ M ^ (s₀.re + c) :=
        Real.rpow_le_rpow hfx.le (hf_le_M x hxK) (by linarith)
      calc
        |f x| ^ (s₀.re + c) * |f x| ^ (-c) * |φ x|
          = (|f x| ^ (s₀.re + c) * |φ x|) * |f x| ^ (-c) := by ring
        _ ≤ (M ^ (s₀.re + c) * Bφ) * |f x| ^ (-c) := by
            gcongr
            exact hBφ.2 x
    · have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hxK
      simp [F, hxK, hφ0]
  have hF'_meas : AEStronglyMeasurable (F' s₀) (volume.restrict S) := by
    have hcont_pos : ContinuousOn (F' s₀) (K \ {x | f x = 0}) := by
      have hc1 : ContinuousOn (fun y : ℝ ↦ Complex.ofReal (|f y|) ^ s₀) (K \ {y | f y = 0}) :=
        hcont_ofReal_abs.cpow_const fun y hy ↦ Or.inl (Complex.ofReal_re _ ▸ abs_pos.mpr hy.2)
      have hc2 : ContinuousOn (fun y : ℝ ↦ Complex.ofReal (Real.log (|f y|)))
          (K \ {y | f y = 0}) :=
        Complex.continuous_ofReal.comp_continuousOn
          (hcont_abs.log fun y hy ↦ abs_ne_zero.mpr hy.2)
      exact (hc1.mul hc2).mul (Complex.continuous_ofReal.comp hφ_cont).continuousOn
    have hae_eq : Set.indicator (K \ {x | f x = 0}) (F' s₀) =ᵐ[volume.restrict S] F' s₀ := by
      filter_upwards [hf_ne] with x hxne
      by_cases hxK : x ∈ K
      · have hxKd : x ∈ K \ {y | f y = 0} := ⟨hxK, hxne hxK⟩
        simp [hxKd]
      · have hxKd : x ∉ K \ {y | f y = 0} := fun h ↦ hxK h.1
        have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hxK
        simp [F', hxKd, hφ0]
    have hind_meas : AEStronglyMeasurable (Set.indicator (K \ {x | f x = 0}) (F' s₀)) volume :=
      (aestronglyMeasurable_indicator_iff hmeas_diff).mpr
        (hcont_pos.aestronglyMeasurable hmeas_diff)
    exact (hind_meas.mono_measure Measure.restrict_le_self).congr hae_eq
  have hbound_int : Integrable bound (volume.restrict S) := by
    dsimp [bound]
    rw [integrable_indicator_iff hK_meas]
    have hint_inter : IntegrableOn (fun x : ℝ ↦ C_dom * |f x| ^ (-c)) (K ∩ S) volume := by
      rw [Set.inter_comm]
      exact hc_int.const_mul C_dom
    rwa [IntegrableOn, Measure.restrict_restrict hK_meas]
  have hF'_le : ∀ᵐ x ∂volume.restrict S, ∀ z ∈ Metric.ball s₀ η, ‖F' z x‖ ≤ bound x := by
    filter_upwards [hf_ne] with x hxne z hz
    by_cases hxK : x ∈ K
    · have hfx : 0 < |f x| := abs_pos.mpr (hxne hxK)
      simp only [F', bound, hxK, indicator_of_mem, Complex.norm_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos hfx, Complex.norm_real, Real.norm_eq_abs]
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hz_re1 : s₀.re - η ≤ z.re := by
        have := (Complex.abs_re_le_norm (z - s₀)).trans hz.le
        rw [sub_re, abs_le] at this
        linarith
      have hz_re2 : z.re ≤ s₀.re + η := by
        have := (Complex.abs_re_le_norm (z - s₀)).trans hz.le
        rw [sub_re, abs_le] at this
        linarith
      have hlog_bd := rpow_mul_abs_log_le hfx (hf_le_M x hxK) hη hM1
      have hrem_pos : 0 ≤ z.re + c - η := by
        have : s₀.re + c = 3 * η := by dsimp [η]; ring
        linarith
      have hrem_ub : z.re + c - η ≤ s₀.re + c + η := by linarith
      have hrpow_rem : |f x| ^ (z.re + c - η) ≤ 1 + M ^ (s₀.re + c + η) := by
        rcases le_or_gt |f x| 1 with h1 | h1
        · have : |f x| ^ (z.re + c - η) ≤ 1 := Real.rpow_le_one hfx.le h1 hrem_pos
          have hMpos : 0 ≤ M ^ (s₀.re + c + η) := Real.rpow_nonneg (by linarith) _
          linarith
        · have hle1 : |f x| ^ (z.re + c - η) ≤ |f x| ^ (s₀.re + c + η) :=
            Real.rpow_le_rpow_of_exponent_le h1.le hrem_ub
          have hle2 : |f x| ^ (s₀.re + c + η) ≤ M ^ (s₀.re + c + η) :=
            Real.rpow_le_rpow hfx.le (hf_le_M x hxK) (by linarith)
          linarith
      have hexp_split : |f x| ^ z.re = |f x| ^ (-c) * |f x| ^ η * |f x| ^ (z.re + c - η) := by
        rw [← Real.rpow_add hfx, ← Real.rpow_add hfx]
        congr 1
        ring
      rw [hexp_split]
      have hnonneg1 : 0 ≤ M ^ (2 * η) / η := by positivity
      have hnonneg2 : 0 ≤ 1 + M ^ (s₀.re + c + η) := by
        have : 0 ≤ M ^ (s₀.re + c + η) := Real.rpow_nonneg (by linarith) _
        linarith
      have hprod1 : (|f x| ^ η * |Real.log (|f x|)|) * |f x| ^ (z.re + c - η) ≤
          (M ^ (2 * η) / η) * (1 + M ^ (s₀.re + c + η)) :=
        mul_le_mul hlog_bd hrpow_rem (Real.rpow_nonneg hfx.le _) hnonneg1
      have hprod2 : (|f x| ^ η * |Real.log (|f x|)|) * |f x| ^ (z.re + c - η) * |φ x| ≤
          (M ^ (2 * η) / η) * (1 + M ^ (s₀.re + c + η)) * Bφ :=
        mul_le_mul hprod1 (hBφ.2 x) (abs_nonneg _) (mul_nonneg hnonneg1 hnonneg2)
      calc
        |f x| ^ (-c) * |f x| ^ η * |f x| ^ (z.re + c - η) * |Real.log (|f x|)| * |φ x|
          = ((|f x| ^ η * |Real.log (|f x|)|) * |f x| ^ (z.re + c - η) * |φ x|) *
              |f x| ^ (-c) := by ring
        _ ≤ ((M ^ (2 * η) / η) * (1 + M ^ (s₀.re + c + η)) * Bφ) * |f x| ^ (-c) :=
            mul_le_mul_of_nonneg_right hprod2 (Real.rpow_nonneg hfx.le _)
        _ = C_dom * |f x| ^ (-c) := rfl
    · have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hxK
      simp [F', bound, hxK, hφ0]
  have h_deriv : ∀ᵐ x ∂volume.restrict S, ∀ z ∈ Metric.ball s₀ η,
      HasDerivAt (fun w ↦ F w x) (F' z x) z := by
    filter_upwards [hf_ne] with x hxne z _
    by_cases hxK : x ∈ K
    · have hfx : 0 < |f x| := abs_pos.mpr (hxne hxK)
      have hfx_c : Complex.ofReal (|f x|) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hfx)
      have hd := (hasDerivAt_id' z).const_cpow (Or.inl hfx_c)
      rw [← Complex.ofReal_log hfx.le, mul_one] at hd
      exact hd.mul_const (Complex.ofReal (φ x))
    · have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hxK
      have heq : (fun w ↦ F w x) = fun _ ↦ 0 := by ext w; simp [F, hφ0]
      rw [heq]
      have hF'0 : F' z x = 0 := by simp [F', hφ0]
      rw [hF'0]
      exact hasDerivAt_const z 0
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ hη)
    hF_meas hF_int hF'_meas hF'_le hbound_int h_deriv).2.differentiableAt

/-- On any half-plane `rightHalfPlane c` where $|f|^{-c}$ is integrable over $\mathrm{supp}(\phi)$
and $f$ vanishes at most on a null set within $\mathrm{supp}(\phi)$, the local zeta function
$Z_\phi(s; f)$ is holomorphic. -/
theorem localZeta_differentiableOn_rightHalfPlane {φ f : ℝ → ℝ} {c : ℝ}
    (hf_cont : ContinuousOn f (tsupport φ)) (hφ_cont : Continuous φ)
    (hφ_supp : HasCompactSupport φ)
    (hf_ne : ∀ᵐ x ∂volume, x ∈ tsupport φ → f x ≠ 0)
    (hc_int : IntegrableOn (fun x : ℝ ↦ |f x| ^ (-c)) (tsupport φ) volume) :
    DifferentiableOn ℂ (localZeta φ f) (rightHalfPlane c) := by
  have heq : localZeta φ f =
      fun s ↦ ∫ x in Set.univ, Complex.ofReal (|f x|) ^ s * Complex.ofReal (φ x) := by
    ext s
    rw [localZeta_def, Measure.restrict_univ]
  rw [heq]
  refine differentiableOn_setIntegral_abs_cpow MeasurableSet.univ hf_cont hφ_cont hφ_supp ?_ ?_
  · rwa [Measure.restrict_univ]
  · rwa [Set.univ_inter]

/-- On any half-plane `rightHalfPlane c` where $|f|^{-c}$ is integrable over
$(0, \infty) \cap \mathrm{supp}(\phi)$ and $f$ is a.e. nonzero there, the one-sided local zeta
function $\mathcal{Z}(s)$ is holomorphic. -/
theorem oneSidedLocalZeta_differentiableOn_rightHalfPlane {φ f : ℝ → ℝ} {c : ℝ}
    (hf_cont : ContinuousOn f (tsupport φ)) (hφ_cont : Continuous φ)
    (hφ_supp : HasCompactSupport φ)
    (hf_ne : ∀ᵐ x ∂volume.restrict (Set.Ioi 0), x ∈ tsupport φ → f x ≠ 0)
    (hc_int : IntegrableOn (fun x : ℝ ↦ |f x| ^ (-c)) (Set.Ioi 0 ∩ tsupport φ) volume) :
    DifferentiableOn ℂ (oneSidedLocalZeta φ f) (rightHalfPlane c) :=
  differentiableOn_setIntegral_abs_cpow measurableSet_Ioi hf_cont hφ_cont hφ_supp hf_ne hc_int

/-- When $f$ is continuous and nonvanishing throughout the compact support of $\phi$, the local
zeta function $Z_\phi(s; f)$ is an entire holomorphic function on $\mathbb{C}$. -/
theorem localZeta_differentiable_of_ne_zero {φ f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (tsupport φ)) (hφ_cont : Continuous φ)
    (hφ_supp : HasCompactSupport φ) (hf_ne : ∀ x ∈ tsupport φ, f x ≠ 0) :
    Differentiable ℂ (localZeta φ f) := by
  intro s
  set c : ℝ := -s.re + 1
  have hs_mem : s ∈ rightHalfPlane c := by
    rw [mem_rightHalfPlane_iff]
    dsimp [c]
    linarith
  have hc_cont : ContinuousOn (fun x : ℝ ↦ |f x| ^ (-c)) (tsupport φ) :=
    hf_cont.abs.rpow_const fun x hx ↦ Or.inl (abs_ne_zero.mpr (hf_ne x hx))
  have hc_int : IntegrableOn (fun x : ℝ ↦ |f x| ^ (-c)) (tsupport φ) volume :=
    hc_cont.integrableOn_compact hφ_supp
  exact (localZeta_differentiableOn_rightHalfPlane hf_cont hφ_cont hφ_supp
    (Eventually.of_forall hf_ne) hc_int).differentiableAt
    ((isOpen_rightHalfPlane c).mem_nhds hs_mem)

end Papers.arxiv_2608_07972
