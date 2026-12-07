module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Clerico,
   "Borel selection of dominating hyperplanes", arXiv:2603.19973 (v2),
   https://arxiv.org/abs/2603.19973. Original paper copyright (c) 2026
   Eugenio Clerico, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import PaperLib.MeasureTheory.Constructions.MeasurableSelection
public import PaperLib.MeasureTheory.MeasurableSpace.Semianalytic.Basic
public import PaperLib.MeasureTheory.MeasurableSpace.Semianalytic.NovikovSeparation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.Normed.Module.Convex
import Papers.arxiv_2603_19973.LinearSelection

/-!
# Borel Selection of Subgradients

This module formalizes Section 6 of Eugenio Clerico, *Borel selection of dominating hyperplanes*
(`arXiv:2603.19973v2`), under standard Lean axioms over `PaperLib.MeasureTheory.Semianalytic`,
`PaperLib.MeasureTheory.Constructions.MeasurableSelection`,
`TauCeti.Analysis.Convex.Subdifferential`, and `Papers.arxiv_2603_19973.LinearSelection`.

In convex and variational analysis, classical measurable subgradient selection theorems rely on the
normal-integrand framework (lower semicontinuity of fibers together with epigraphical Borel
measurability), which need not be preserved under operations such as projection or marginalization.
In finite dimensions, Borel selection of dominating linear functionals provides a direct route to
Borel measurable subgradient selectors in semi-analytic settings without assuming normal-integrand
structure or Effros measurability of the subdifferential correspondence.

Given a standard Borel space $X$ and a lower semi-analytic function
$g : X \times \mathbb{R}^n \to \mathbb{R}$ satisfying $g(x, 0) = 0$ and having nonempty
subdifferential $\partial_y g(x, 0)$ at the origin for every $x \in X$, any subgradient
$p_0(x) \in \partial_y g(x, 0)$ witnesses the linear domination $-g(x, y) \le \langle -p_0(x), y
\rangle$ for the upper semi-analytic function $f = -g$. Whole-space Borel linear functional
selection yields a Borel measurable map $A : X \to \mathbb{R}^n$ with
$-g(x, y) \le \langle A(x), y \rangle$ everywhere, so $p = -A$ is a Borel measurable selector of
$x \mapsto \partial_y g(x, 0)$. Because `TauCeti.subdifferential` is defined directly by the global
affine minorant inequality without requiring convexity, the theorem holds for arbitrary lower
semi-analytic functions and specializes immediately to parameter-dependent convex sections.

Translating along a Borel measurable base-point map $y_0 : X \to \mathbb{R}^n$ for which
$x \mapsto g(x, y_0(x))$ is Borel measurable via
$\tilde{g}(x, y) = g(x, y + y_0(x)) - g(x, y_0(x))$ yields Borel measurable subgradient selectors
$p(x) \in \partial_y g(x, y_0(x))$, packaged also as everywhere measurable selections via
`MeasureTheory.IsEverywhereMeasurableSelection`.

Finally, we analyze the concrete two-dimensional parametric Euclidean cone family
`Papers.arxiv_2603_19973.coanalyticCone2D` given on $\mathbb{R} \times \mathbb{R}^2$ by
$(x, y) \mapsto (\mathbf{1}_C(x) + 1) \lVert y \rVert$ for an arbitrary subset $C \subseteq
\mathbb{R}$. Whenever $C$ is coanalytic (`MeasureTheory.IsBorelCoanalytic C`, without requiring $C$
to be Borel measurable), `coanalyticCone2D C` simultaneously satisfies joint lower
semi-analyticity, sectionwise convexity on $\mathbb{R}^2$, vanishing at the origin, and the exact
subdifferential formula $\partial_y g(x, 0) = \overline{B}(0, \mathbf{1}_C(x) + 1)$, which is both
nonempty and genuinely multi-valued (containing distinct unit vectors $e_0$ and $-e_0$).

## Main declarations

- `Papers.arxiv_2603_19973.exists_measurable_mem_subdifferential_zero_of_lowerSemianalytic`:
  Borel measurable subgradient selection at the origin for lower semi-analytic
  $g : X \times \mathbb{R}^n \to \mathbb{R}$ with $g(x, 0) = 0$.
- `Papers.arxiv_2603_19973.exists_measurable_mem_subdifferential_of_lowerSemianalytic`: Borel
  measurable subgradient selection along a Borel base-point map $y_0 : X \to \mathbb{R}^n$ with
  Borel measurable value $x \mapsto g(x, y_0(x))$.
- `Papers.arxiv_2603_19973.exists_everywhereMeasurableSelection_subdifferential`:
  correspondence-level formulation producing an `IsEverywhereMeasurableSelection` of the
  subdifferential map $x \mapsto \partial_y g(x, y_0(x))$.
- `Papers.arxiv_2603_19973.coanalyticCone2D`,
  `Papers.arxiv_2603_19973.coanalyticCone2D_def`,
  `Papers.arxiv_2603_19973.coanalyticCone2D_apply`: two-dimensional parametric Euclidean cone
  family $(x, y) \mapsto (\mathbf{1}_C(x) + 1) \lVert y \rVert$ on $\mathbb{R} \times \mathbb{R}^2$.
- `Papers.arxiv_2603_19973.lowerSemianalytic_coanalyticCone2D`,
  `Papers.arxiv_2603_19973.convexOn_coanalyticCone2D`,
  `Papers.arxiv_2603_19973.coanalyticCone2D_zero`,
  `Papers.arxiv_2603_19973.subdifferential_coanalyticCone2D_zero`,
  `Papers.arxiv_2603_19973.subdifferential_coanalyticCone2D_zero_nonempty`,
  `Papers.arxiv_2603_19973.single_and_neg_single_mem_subdifferential_coanalyticCone2D_zero`:
  joint verification of lower semi-analyticity (for any coanalytic $C \subseteq \mathbb{R}$),
  sectionwise convexity, origin vanishing, exact closed-ball subdifferential characterization,
  nonemptiness, and multi-valuedness on `Papers.arxiv_2603_19973.coanalyticCone2D`.
- `Papers.arxiv_2603_19973.exists_measurable_mem_subdifferential_coanalyticCone2D`,
  `Papers.arxiv_2603_19973.exists_measurable_mem_subdifferential_coanalyticCone2D_Iic`,
  `Papers.arxiv_2603_19973.exists_everywhereMeasurableSelection_shifted_coanalyticCone2D_Iic`:
  concrete two-dimensional Borel subgradient selection witnesses for arbitrary coanalytic
  $C \subseteq \mathbb{R}$, unconditionally at $C = (-\infty, 0]$, and along a non-constant Borel
  base-point map $y_0(x) = x e_0$.

## Source correspondence

Source file: `papero.tex` (`arXiv:2603.19973v2`)

- Section 6 (`Subgradient selection`, lines 219–235):
  - Borel subgradient selection at the origin (`\label{cor:subgradient}`, lines 227–233):
    `Papers.arxiv_2603_19973.exists_measurable_mem_subdifferential_zero_of_lowerSemianalytic`.
  - Shifted Borel base-point relaxation remark (line 234):
    `Papers.arxiv_2603_19973.exists_measurable_mem_subdifferential_of_lowerSemianalytic`,
    `Papers.arxiv_2603_19973.exists_everywhereMeasurableSelection_subdifferential`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_19973

open MeasureTheory PaperLib.MeasureTheory

section SubgradientSelection

private lemma mem_subdifferential_zero_iff_forall_inner_le
    {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf0 : f 0 = 0)
    {p : EuclideanSpace ℝ (Fin n)} :
    p ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun y ↦ (f y : EReal)) 0 ↔
      ∀ y : EuclideanSpace ℝ (Fin n), inner ℝ p y ≤ f y := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  refine forall_congr' fun y ↦ ?_
  rw [hf0, zero_add, sub_zero, innerₗ_apply_apply, real_inner_comm]

/-- **Borel subgradient selection at the origin**: if $X$ is a standard Borel space and
$g : X \times \mathbb{R}^n \to \mathbb{R}$ is lower semi-analytic with $g(x, 0) = 0$ and nonempty
subdifferential $\partial_y g(x, 0)$ at $0$ for every $x \in X$, then there exists a Borel
measurable map $p : X \to \mathbb{R}^n$ such that $p(x) \in \partial_y g(x, 0)$ for all $x \in X$.

Because `TauCeti.subdifferential` is defined by the global affine minorant inequality for arbitrary
functions without requiring convexity, this theorem holds for general lower semi-analytic functions
and specializes directly to parameter-dependent convex sections. -/
theorem exists_measurable_mem_subdifferential_zero_of_lowerSemianalytic
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {n : ℕ}
    {g : X × EuclideanSpace ℝ (Fin n) → ℝ} (hg : LowerSemianalytic g)
    (hzero : ∀ x : X, g (x, 0) = 0)
    (hne : ∀ x : X,
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun y ↦ (g (x, y) : EReal)) 0).Nonempty) :
    ∃ p : X → EuclideanSpace ℝ (Fin n),
      Measurable p ∧ ∀ x : X,
        p x ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (fun y ↦ (g (x, y) : EReal)) 0 := by
  choose p₀ hp₀ using hne
  have hdom : ∀ (x : X) (y : EuclideanSpace ℝ (Fin n)), -g (x, y) ≤ inner ℝ (-p₀ x) y := by
    intro x y
    have hle := (mem_subdifferential_zero_iff_forall_inner_le (hzero x)).mp (hp₀ x) y
    rw [inner_neg_left]
    linarith
  obtain ⟨A, hA_meas, hA_dom⟩ :=
    exists_measurable_linear_dom_univ_of_upperSemianalytic hg.neg_real ⟨fun x ↦ -p₀ x, hdom⟩
  refine ⟨fun x ↦ -A x, hA_meas.neg, fun x ↦ ?_⟩
  refine (mem_subdifferential_zero_iff_forall_inner_le (hzero x)).mpr fun y ↦ ?_
  have hle : -g (x, y) ≤ inner ℝ (A x) y := hA_dom x y
  rw [inner_neg_left]
  linarith

private lemma mem_subdifferential_shift_zero_iff
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (y₀ p : EuclideanSpace ℝ (Fin n)) :
    p ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun y ↦ ((f (y + y₀) - f y₀ : ℝ) : EReal)) 0 ↔
      p ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun y ↦ (f y : EReal)) y₀ := by
  rw [TauCeti.mem_subdifferential_coe_iff, TauCeti.mem_subdifferential_coe_iff]
  constructor
  · intro h z
    have hz := h (z - y₀)
    rw [zero_add, sub_self, zero_add, sub_zero, sub_add_cancel] at hz
    linarith
  · intro h y
    have hy := h (y + y₀)
    rw [add_sub_cancel_right] at hy
    rw [zero_add, sub_self, zero_add, sub_zero]
    linarith

/-- **Borel subgradient selection along a Borel base-point map**: if $X$ is a standard Borel space,
$g : X \times \mathbb{R}^n \to \mathbb{R}$ is lower semi-analytic, $y_0 : X \to \mathbb{R}^n$ is
Borel measurable, $x \mapsto g(x, y_0(x))$ is Borel measurable, and the subdifferential
$\partial_y g(x, y_0(x))$ is nonempty for every $x \in X$, then there exists a Borel measurable map
$p : X \to \mathbb{R}^n$ such that $p(x) \in \partial_y g(x, y_0(x))$ for all $x \in X$.

As `TauCeti.subdifferential` applies to arbitrary functions without requiring convexity, no
sectionwise convexity assumption is needed, and the result specializes directly to convex
sections. -/
theorem exists_measurable_mem_subdifferential_of_lowerSemianalytic
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {n : ℕ}
    {g : X × EuclideanSpace ℝ (Fin n) → ℝ} (hg : LowerSemianalytic g)
    {y₀ : X → EuclideanSpace ℝ (Fin n)} (hy₀ : Measurable y₀)
    (hgy₀ : Measurable (fun x : X ↦ g (x, y₀ x)))
    (hne : ∀ x : X,
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun y ↦ (g (x, y) : EReal)) (y₀ x)).Nonempty) :
    ∃ p : X → EuclideanSpace ℝ (Fin n),
      Measurable p ∧ ∀ x : X,
        p x ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (fun y ↦ (g (x, y) : EReal)) (y₀ x) := by
  let g_tilde : X × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun q ↦ g (q.1, q.2 + y₀ q.1) - g (q.1, y₀ q.1)
  have hshift_meas : Measurable (fun q : X × EuclideanSpace ℝ (Fin n) ↦ (q.1, q.2 + y₀ q.1)) :=
    measurable_fst.prodMk (measurable_snd.add (hy₀.comp measurable_fst))
  have hg_shift :
      LowerSemianalytic (fun q : X × EuclideanSpace ℝ (Fin n) ↦ g (q.1, q.2 + y₀ q.1)) :=
    hg.comp_measurable hshift_meas
  have hgy₀_usa : UpperSemianalytic (fun q : X × EuclideanSpace ℝ (Fin n) ↦ g (q.1, y₀ q.1)) :=
    (hgy₀.comp measurable_fst).upperSemianalytic
  have hg_tilde : LowerSemianalytic g_tilde := hg_shift.sub hgy₀_usa
  have hzero_tilde : ∀ x : X, g_tilde (x, 0) = 0 := fun x ↦ by
    simp [g_tilde]
  have hne_tilde : ∀ x : X,
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun y ↦ (g_tilde (x, y) : EReal)) 0).Nonempty := by
    intro x
    obtain ⟨p₀, hp₀⟩ := hne x
    exact ⟨p₀, (mem_subdifferential_shift_zero_iff (fun y ↦ g (x, y)) (y₀ x) p₀).mpr hp₀⟩
  obtain ⟨p, hp_meas, hp_mem⟩ :=
    exists_measurable_mem_subdifferential_zero_of_lowerSemianalytic hg_tilde hzero_tilde hne_tilde
  exact ⟨p, hp_meas, fun x ↦
    (mem_subdifferential_shift_zero_iff (fun y ↦ g (x, y)) (y₀ x) (p x)).mp (hp_mem x)⟩

/-- **Everywhere measurable selection of the subdifferential correspondence**: under the hypotheses
of `Papers.arxiv_2603_19973.exists_measurable_mem_subdifferential_of_lowerSemianalytic`, the
set-valued map $x \mapsto \partial_y g(x, y_0(x))$ admits an everywhere Borel measurable selector
(`MeasureTheory.IsEverywhereMeasurableSelection`). -/
theorem exists_everywhereMeasurableSelection_subdifferential
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {n : ℕ}
    {g : X × EuclideanSpace ℝ (Fin n) → ℝ} (hg : LowerSemianalytic g)
    {y₀ : X → EuclideanSpace ℝ (Fin n)} (hy₀ : Measurable y₀)
    (hgy₀ : Measurable (fun x : X ↦ g (x, y₀ x)))
    (hne : ∀ x : X,
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun y ↦ (g (x, y) : EReal)) (y₀ x)).Nonempty) :
    ∃ p : X → EuclideanSpace ℝ (Fin n),
      IsEverywhereMeasurableSelection
        (fun x ↦ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (fun y ↦ (g (x, y) : EReal)) (y₀ x)) p := by
  obtain ⟨p, hp_meas, hp_mem⟩ :=
    exists_measurable_mem_subdifferential_of_lowerSemianalytic hg hy₀ hgy₀ hne
  exact ⟨p, isEverywhereMeasurableSelection_iff.mpr ⟨hp_meas, hp_mem⟩⟩

end SubgradientSelection

section ConcreteWitnesses

/-- Parametric two-dimensional Euclidean cone family on $\mathbb{R} \times \mathbb{R}^2$ with
opening slope $\mathbf{1}_C(x) + 1 \in \{1, 2\}$ controlled by a subset $C \subseteq \mathbb{R}$:
$$\mathrm{coanalyticCone2D}_C(x, y) = (\mathbf{1}_C(x) + 1) \lVert y \rVert.$$ -/
@[expose] noncomputable def coanalyticCone2D (C : Set ℝ)
    (q : ℝ × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (C.indicator (1 : ℝ → ℝ) q.1 + 1) * ‖q.2‖

/-- Definitional formula for `Papers.arxiv_2603_19973.coanalyticCone2D`. -/
lemma coanalyticCone2D_def (C : Set ℝ) :
    coanalyticCone2D C = fun q ↦ (C.indicator (1 : ℝ → ℝ) q.1 + 1) * ‖q.2‖ :=
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2603_19973.coanalyticCone2D`. -/
@[simp, grind =]
lemma coanalyticCone2D_apply (C : Set ℝ) (q : ℝ × EuclideanSpace ℝ (Fin 2)) :
    coanalyticCone2D C q = (C.indicator (1 : ℝ → ℝ) q.1 + 1) * ‖q.2‖ :=
  rfl

private lemma one_le_indicator_one_add_one (C : Set ℝ) (x : ℝ) :
    (1 : ℝ) ≤ C.indicator (1 : ℝ → ℝ) x + 1 := by
  by_cases hx : x ∈ C <;> simp [hx]

/-- For every coanalytic subset $C \subseteq \mathbb{R}$ (`MeasureTheory.IsBorelCoanalytic C`,
without requiring Borel measurability of $C$), `Papers.arxiv_2603_19973.coanalyticCone2D C` is
jointly lower semi-analytic on $\mathbb{R} \times \mathbb{R}^2$. -/
theorem lowerSemianalytic_coanalyticCone2D {C : Set ℝ} (hC : IsBorelCoanalytic C) :
    LowerSemianalytic (coanalyticCone2D C) := by
  have hind : LowerSemianalytic
      (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ C.indicator (1 : ℝ → ℝ) q.1) :=
    (lowerSemianalytic_indicator_one_iff.mpr hC).comp_measurable measurable_fst
  have hslope : LowerSemianalytic
      (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ C.indicator (1 : ℝ → ℝ) q.1 + 1) :=
    hind.add (lowerSemianalytic_const 1)
  convert hslope.mul_nonneg_of_measurable
    (continuous_norm.measurable.comp measurable_snd) (fun q ↦ norm_nonneg q.2) using 1
  ext q
  simp [mul_comm]

/-- For every subset $C \subseteq \mathbb{R}$ and every parameter $x \in \mathbb{R}$, the section
$y \mapsto \mathrm{coanalyticCone2D}_C(x, y)$ is convex on $\mathbb{R}^2$. -/
theorem convexOn_coanalyticCone2D (C : Set ℝ) (x : ℝ) :
    ConvexOn ℝ Set.univ (fun y ↦ coanalyticCone2D C (x, y)) :=
  (convexOn_univ_norm (E := EuclideanSpace ℝ (Fin 2))).smul
    (zero_le_one.trans (one_le_indicator_one_add_one C x))

/-- Every section of `Papers.arxiv_2603_19973.coanalyticCone2D C` vanishes at the origin $0 \in
\mathbb{R}^2$. -/
theorem coanalyticCone2D_zero (C : Set ℝ) (x : ℝ) :
    coanalyticCone2D C (x, 0) = 0 := by
  simp

/-- Exact characterization of the subdifferential of `Papers.arxiv_2603_19973.coanalyticCone2D C`
at the origin: for every $C \subseteq \mathbb{R}$ and $x \in \mathbb{R}$, the subdifferential of
$y \mapsto \mathrm{coanalyticCone2D}_C(x, y)$ at $0 \in \mathbb{R}^2$ equals the closed Euclidean
ball $\overline{B}(0, \mathbf{1}_C(x) + 1)$. -/
theorem subdifferential_coanalyticCone2D_zero (C : Set ℝ) (x : ℝ) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun y ↦ (coanalyticCone2D C (x, y) : EReal)) 0 =
    Metric.closedBall 0 (C.indicator (1 : ℝ → ℝ) x + 1) := by
  let r : ℝ := C.indicator (1 : ℝ → ℝ) x + 1
  have hr_nonneg : 0 ≤ r := zero_le_one.trans (one_le_indicator_one_add_one C x)
  ext p
  rw [mem_subdifferential_zero_iff_forall_inner_le (coanalyticCone2D_zero C x),
    Metric.mem_closedBall, dist_zero_right]
  constructor
  · intro hp
    by_cases hp0 : p = 0
    · simpa [hp0] using hr_nonneg
    · have hnorm_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp0
      have hself : inner ℝ p p ≤ r * ‖p‖ := by
        simpa [r] using hp p
      rw [real_inner_self_eq_norm_mul_norm] at hself
      exact le_of_mul_le_mul_right hself hnorm_pos
  · intro hp y
    calc
      inner ℝ p y ≤ ‖p‖ * ‖y‖ := real_inner_le_norm p y
      _ ≤ r * ‖y‖ := mul_le_mul_of_nonneg_right hp (norm_nonneg y)
      _ = coanalyticCone2D C (x, y) := rfl

/-- For every subset $C \subseteq \mathbb{R}$ and $x \in \mathbb{R}$, the subdifferential of
$y \mapsto \mathrm{coanalyticCone2D}_C(x, y)$ at $0 \in \mathbb{R}^2$ is nonempty, witnessed by
$0 \in \partial_y \mathrm{coanalyticCone2D}_C(x, 0)$. -/
theorem subdifferential_coanalyticCone2D_zero_nonempty (C : Set ℝ) (x : ℝ) :
    (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun y ↦ (coanalyticCone2D C (x, y) : EReal)) 0).Nonempty := by
  refine ⟨0, ?_⟩
  rw [subdifferential_coanalyticCone2D_zero]
  exact Metric.mem_closedBall_self (zero_le_one.trans (one_le_indicator_one_add_one C x))

/-- The subdifferential of `Papers.arxiv_2603_19973.coanalyticCone2D C` at $0 \in \mathbb{R}^2$ is
genuinely multi-valued for every $C \subseteq \mathbb{R}$ and $x \in \mathbb{R}$: both opposite
standard basis vectors $e_0$ and $-e_0$ belong to $\partial_y \mathrm{coanalyticCone2D}_C(x, 0)$ and
are distinct. -/
theorem single_and_neg_single_mem_subdifferential_coanalyticCone2D_zero
    (C : Set ℝ) (x : ℝ) :
    EuclideanSpace.single 0 1 ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun y ↦ (coanalyticCone2D C (x, y) : EReal)) 0 ∧
    -EuclideanSpace.single 0 1 ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun y ↦ (coanalyticCone2D C (x, y) : EReal)) 0 ∧
    (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) ≠ -EuclideanSpace.single 0 1 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [e₀]
    nlinarith [norm_nonneg e₀]
  have hr : (1 : ℝ) ≤ C.indicator (1 : ℝ → ℝ) x + 1 := one_le_indicator_one_add_one C x
  refine ⟨?_, ?_, ?_⟩
  · rw [subdifferential_coanalyticCone2D_zero, Metric.mem_closedBall, dist_zero_right]
    exact he₀_norm.le.trans hr
  · rw [subdifferential_coanalyticCone2D_zero, Metric.mem_closedBall, dist_zero_right, norm_neg]
    exact he₀_norm.le.trans hr
  · intro heq
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) heq
    simp at h0
    norm_num at h0

/-- **Joint two-dimensional Borel subgradient selection on coanalytic cones**: for any coanalytic
subset $C \subseteq \mathbb{R}$ (`MeasureTheory.IsBorelCoanalytic C`), the non-smooth convex cone
family `Papers.arxiv_2603_19973.coanalyticCone2D C` admits a Borel measurable subgradient selector
at the origin across all $x \in \mathbb{R}$. -/
theorem exists_measurable_mem_subdifferential_coanalyticCone2D
    {C : Set ℝ} (hC : IsBorelCoanalytic C) :
    ∃ p : ℝ → EuclideanSpace ℝ (Fin 2),
      Measurable p ∧ ∀ x : ℝ,
        p x ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (fun y ↦ (coanalyticCone2D C (x, y) : EReal)) 0 :=
  exists_measurable_mem_subdifferential_zero_of_lowerSemianalytic
    (lowerSemianalytic_coanalyticCone2D hC) (coanalyticCone2D_zero C)
    (subdifferential_coanalyticCone2D_zero_nonempty C)

/-- Unconditional concrete two-dimensional Borel subgradient selection witness on
$\mathbb{R} \times \mathbb{R}^2$ for `Papers.arxiv_2603_19973.coanalyticCone2D` specialized to
$C = (-\infty, 0]$. -/
theorem exists_measurable_mem_subdifferential_coanalyticCone2D_Iic :
    ∃ p : ℝ → EuclideanSpace ℝ (Fin 2),
      Measurable p ∧ ∀ x : ℝ,
        p x ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (fun y ↦ (coanalyticCone2D (Set.Iic (0 : ℝ)) (x, y) : EReal)) 0 :=
  exists_measurable_mem_subdifferential_coanalyticCone2D
    isClosed_Iic.measurableSet.isBorelCoanalytic

/-- Unconditional concrete two-dimensional witness for
`Papers.arxiv_2603_19973.exists_everywhereMeasurableSelection_subdifferential` along the
non-constant Borel base-point curve $y_0(x) = x e_0 \in \mathbb{R}^2$ for the translated cone
family $(x, y) \mapsto \mathrm{coanalyticCone2D}_{(-\infty, 0]}(x, y - x e_0)$. -/
theorem exists_everywhereMeasurableSelection_shifted_coanalyticCone2D_Iic :
    ∃ p : ℝ → EuclideanSpace ℝ (Fin 2),
      IsEverywhereMeasurableSelection
        (fun x ↦ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (fun y ↦ (coanalyticCone2D (Set.Iic (0 : ℝ))
            (x, y - x • EuclideanSpace.single 0 1) : EReal))
          (x • EuclideanSpace.single 0 1)) p := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let y₀ : ℝ → EuclideanSpace ℝ (Fin 2) := fun x ↦ x • e₀
  have hy₀_meas : Measurable y₀ := (continuous_id.smul continuous_const).measurable
  have hsub_meas : Measurable
      (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ (q.1, q.2 - y₀ q.1)) :=
    measurable_fst.prodMk (measurable_snd.sub (hy₀_meas.comp measurable_fst))
  have hg_lsa : LowerSemianalytic
      (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        coanalyticCone2D (Set.Iic (0 : ℝ)) (q.1, q.2 - y₀ q.1)) :=
    (lowerSemianalytic_coanalyticCone2D
      isClosed_Iic.measurableSet.isBorelCoanalytic).comp_measurable hsub_meas
  have hgy₀_meas : Measurable
      (fun x : ℝ ↦ coanalyticCone2D (Set.Iic (0 : ℝ)) (x, y₀ x - y₀ x)) := by
    simp
  refine exists_everywhereMeasurableSelection_subdifferential hg_lsa hy₀_meas hgy₀_meas fun x ↦ ?_
  refine ⟨0, ?_⟩
  rw [TauCeti.mem_subdifferential_coe_iff]
  intro y
  dsimp only [y₀, e₀]
  rw [sub_self, coanalyticCone2D_zero, zero_add, innerₗ_apply_apply, inner_zero_right,
    coanalyticCone2D_apply]
  exact mul_nonneg
    (zero_le_one.trans (one_le_indicator_one_add_one (Set.Iic (0 : ℝ)) x))
    (norm_nonneg _)

end ConcreteWitnesses

end Papers.arxiv_2603_19973
