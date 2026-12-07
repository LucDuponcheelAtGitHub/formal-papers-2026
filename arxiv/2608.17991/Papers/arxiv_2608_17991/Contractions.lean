module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Megha Pandey, Pavjeet Singh, Saurabh Kumar
   Katiyar, Tanmoy Som, "Generalized multivariate Fractal Interpolation Function and
   $\alpha$-Fractal Function", arXiv:2608.17991v1, https://arxiv.org/abs/2608.17991. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson
public import PaperLib.Topology.FixedPoint.ComparisonFunction
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Nonlinear Contractions, Concave Rakotch Envelopes, Jensen's Inequality, and Matkowski Attractors

This module formalizes the nonlinear contraction theory, concave control envelopes, integral
Jensen inequalities, concrete contraction witnesses and counterexamples, and the Matkowski iterated
function system attractor theorem from the preliminaries of Pandey, Singh, Katiyar, and Som
(`arXiv:2608.17991v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_17991.graphSet`, `Papers.arxiv_2608_17991.isCompact_graphSet`,
  `Papers.arxiv_2608_17991.graphCompacts`: set-theoretic and `NonemptyCompacts`-bundled graph
  $\mathcal{G}(h) = \{(x, h(x)) : x \in X\}$ of a map $h : X \to Y$.
- `Papers.arxiv_2608_17991.IsGeneralPhiContraction`,
  `Papers.arxiv_2608_17991.IsMatkowskiContraction`,
  `Papers.arxiv_2608_17991.IsRakotchControl`,
  `Papers.arxiv_2608_17991.IsRakotchContractionWith`,
  `Papers.arxiv_2608_17991.IsRakotchContraction`: general $\varphi$-contractions, Matkowski
  contractions, Rakotch control functions, and Rakotch contractions, together with the
  Banach-to-Rakotch bridge `Papers.arxiv_2608_17991.ContractingWith.isRakotchContraction`.
- `Papers.arxiv_2608_17991.isRakotchControl_of_concaveOn`,
  `Papers.arxiv_2608_17991.exists_concave_rakotchControl_ge`,
  `Papers.arxiv_2608_17991.isRakotchContraction_iff_exists_strictMonoOn_concaveOn`,
  `Papers.arxiv_2608_17991.exists_common_concave_rakotchControl`,
  `Papers.arxiv_2608_17991.IsRakotchContraction.isMatkowskiContraction`: the Jachymski–Jóźwik
  characterization of Rakotch contractions via strictly increasing concave control functions
  satisfying $\varphi(t) < t$ for $t > 0$, uniform finite-family concave Rakotch envelopes, and
  the inclusion of Rakotch contractions in Matkowski contractions.
- `Papers.arxiv_2608_17991.doubleDivMap`, `Papers.arxiv_2608_17991.invAddOneMap`,
  `Papers.arxiv_2608_17991.sqDivAddOnePhi`, `Papers.arxiv_2608_17991.sqDivAddOneMap`,
  `Papers.arxiv_2608_17991.MaxUltrametricNat`, `Papers.arxiv_2608_17991.predUltrametricMap`:
  concrete rational maps on $[0, \infty)$ and the complete ultrametric separation witness showing
  that Matkowski contractions strictly generalize Rakotch contractions.
- `Papers.arxiv_2608_17991.jensen_integral_le_of_convexOn`,
  `Papers.arxiv_2608_17991.integral_le_jensen_of_concaveOn`,
  `Papers.arxiv_2608_17991.integral_comp_le_of_concave_rakotch`: integral Jensen inequalities on
  $[0, \infty)$ for probability measures, including automatic integrability under concave Rakotch
  envelopes.
- `Papers.arxiv_2608_17991.matkowskiHutchinsonOp`,
  `Papers.arxiv_2608_17991.exists_isPhiContraction_matkowskiHutchinsonOp`,
  `Papers.arxiv_2608_17991.existsUnique_attractor_of_isMatkowskiContraction`,
  `Papers.arxiv_2608_17991.matkowskiAttractor`,
  `Papers.arxiv_2608_17991.tendsto_iterate_matkowskiHutchinsonOp`: Strobin's attractor theorem
  for finite Matkowski iterated function systems on complete metric spaces.

## Source correspondence

- Section 2.2, graph definition (Definition 1 and Eq. (1), lines 216–221): `graphSet`,
  `isCompact_graphSet`, `graphCompacts`.
- Section 2.2, contraction definitions (lines 223–238): `IsGeneralPhiContraction`,
  `IsMatkowskiContraction`, `IsRakotchControl`, `IsRakotchContractionWith`,
  `IsRakotchContraction`.
- Section 2.2, Rakotch-to-Matkowski and concave characterization (Remarks 1–2, lines 239–245):
  `IsRakotchContraction.isMatkowskiContraction`,
  `isRakotchContraction_iff_exists_strictMonoOn_concaveOn`,
  `exists_common_concave_rakotchControl`, `doubleDivMap`.
- Section 2.2, rational and non-Rakotch examples (lines 247–265): `invAddOneMap`,
  `sqDivAddOnePhi`, `sqDivAddOneMap`, `MaxUltrametricNat`, `predUltrametricMap`.
- Section 2.2, Jensen's inequality (Definition 5 and Eq. (2), lines 266–273):
  `jensen_integral_le_of_convexOn`, `integral_le_jensen_of_concaveOn`,
  `integral_comp_le_of_concave_rakotch`.
- Section 2.2, Matkowski IFS attractor theorem (Theorem 2.1, lines 275–280):
  `matkowskiHutchinsonOp`, `existsUnique_attractor_of_isMatkowskiContraction`,
  `matkowskiAttractor`, `tendsto_iterate_matkowskiHutchinsonOp`.

## Formalization Notes

- In Section 2.2 (Remark 2, lines 242–245 of `arXiv:2608.17991v1`), the characterization
  citing Jachymski–Jóźwik (2007, Theorem 1) omits the contractive condition $\varphi(t) < t$ for
  $t > 0$; `doubleDivMap` ($x \mapsto 2x / (1 + x)$ on $[0, \infty)$) satisfies the unguarded
  statement with strictly increasing concave $\varphi(t) = 2t / (1 + t)$ while having two distinct
  fixed points $0$ and $1$. Including $\forall t > 0,\, \varphi(t) < t$ restores equivalence
  (`isRakotchContraction_iff_exists_strictMonoOn_concaveOn`).
- In Section 2.2 (Example 2, lines 258–265 of `arXiv:2608.17991v1`), $\varphi(t) = t^2 / (1 + t)$
  is indeed a Matkowski comparison function whose slope $\varphi(t)/t$ is strictly increasing on
  $(0, \infty)$ (`isComparisonFunction_sqDivAddOnePhi`, `not_isRakotchControl_sqDivAddOnePhi`),
  whereas the Euclidean map $f(x) = x^2 / (1 + x)$ on $[0, \infty)$ does not satisfy
  $|f(x) - f(y)| \le \varphi(|x - y|)$ (for instance at $x = 2, y = 1$) and is not a Matkowski
  contraction (`not_isMatkowskiContraction_sqDivAddOneMap`). The intended strict separation between
  Matkowski and Rakotch contractions on complete metric spaces is established via
  `predUltrametricMap` on `MaxUltrametricNat`.
-/

public section

namespace Papers.arxiv_2608_17991

/-! ### 1. Graph of a Function -/

section GraphOfFunction

/-- The graph $\mathcal{G}(h) = \{(x, y) \in X \times Y : y = h(x)\}$ of a function
$h : X \to Y$. -/
def graphSet {X Y : Type*} (h : X → Y) : Set (X × Y) := {p | p.2 = h p.1}

/-- Unfolding identity for `graphSet`. -/
lemma graphSet_def {X Y : Type*} (h : X → Y) : graphSet h = {p | p.2 = h p.1} := by rfl

/-- Membership characterization for `graphSet`. -/
@[simp, grind =]
lemma mem_graphSet_iff {X Y : Type*} {h : X → Y} {p : X × Y} :
    p ∈ graphSet h ↔ p.2 = h p.1 := by rfl

/-- For every $x \in X$, the pair $(x, h(x))$ belongs to `graphSet h`. -/
lemma pair_mem_graphSet {X Y : Type*} (h : X → Y) (x : X) : (x, h x) ∈ graphSet h := by rfl

/-- `graphSet h` coincides with the range of the graph embedding $x \mapsto (x, h(x))$. -/
theorem graphSet_eq_range_graphMap {X Y : Type*} (h : X → Y) :
    graphSet h = Set.range (fun x ↦ (x, h x)) := by
  ext ⟨x, y⟩; simp [eq_comm]

/-- When $X$ is nonempty, the graph `graphSet h` is nonempty. -/
theorem graphSet_nonempty {X Y : Type*} [Nonempty X] (h : X → Y) : (graphSet h).Nonempty := by
  rw [graphSet_eq_range_graphMap]; exact Set.range_nonempty _

/-- The graph of a continuous map from a compact topological space $X$ into $Y$ is compact in
$X \times Y$. -/
theorem isCompact_graphSet {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] {h : X → Y} (hh : Continuous h) : IsCompact (graphSet h) := by
  rw [graphSet_eq_range_graphMap]; exact isCompact_range (continuous_id.prodMk hh)

/-- The graph of a continuous map $h : X \to Y$ on a nonempty compact space $X$, bundled as an
element of `TopologicalSpace.NonemptyCompacts (X × Y)`. -/
noncomputable def graphCompacts {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [TopologicalSpace Y] {h : X → Y} (hh : Continuous h) :
    TopologicalSpace.NonemptyCompacts (X × Y) where
  carrier := graphSet h
  isCompact' := isCompact_graphSet hh
  nonempty' := graphSet_nonempty h

/-- Unfolding identity for `graphCompacts`. -/
lemma graphCompacts_def {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [TopologicalSpace Y] {h : X → Y} (hh : Continuous h) :
    graphCompacts hh = ⟨⟨graphSet h, isCompact_graphSet hh⟩, graphSet_nonempty h⟩ := by rfl

/-- Coercing `graphCompacts hh` to `Set (X × Y)` recovers `graphSet h`. -/
@[simp, norm_cast, grind =]
lemma coe_graphCompacts {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [TopologicalSpace Y] {h : X → Y} (hh : Continuous h) :
    (graphCompacts hh : Set (X × Y)) = graphSet h := by rfl

/-- Membership characterization for `graphCompacts`. -/
@[simp, grind =]
lemma mem_graphCompacts_iff {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [TopologicalSpace Y] {h : X → Y} (hh : Continuous h) {p : X × Y} :
    p ∈ graphCompacts hh ↔ p.2 = h p.1 := by rfl

end GraphOfFunction

/-! ### 2. General $\varphi$-Contractions, Matkowski Contractions, and Rakotch Contractions -/

section ContractionDefinitions

open scoped NNReal

/-- A self-map $f : X \to X$ on a pseudometric space is a general $\varphi$-contraction if
$\varphi$ maps $[0, \infty)$ into $[0, \infty)$ and $d(f(x), f(y)) \le \varphi(d(x, y))$ for all
$x, y \in X$. -/
def IsGeneralPhiContraction {X : Type*} [PseudoMetricSpace X] (φ : ℝ → ℝ) (f : X → X) : Prop :=
  Set.MapsTo φ (Set.Ici 0) (Set.Ici 0) ∧ ∀ x y : X, dist (f x) (f y) ≤ φ (dist x y)

/-- Unfolding identity for `IsGeneralPhiContraction`. -/
lemma isGeneralPhiContraction_def {X : Type*} [PseudoMetricSpace X] (φ : ℝ → ℝ) (f : X → X) :
    IsGeneralPhiContraction φ f =
      (Set.MapsTo φ (Set.Ici 0) (Set.Ici 0) ∧ ∀ x y : X, dist (f x) (f y) ≤ φ (dist x y)) := by
  rfl

/-- Unfolding characterization of `IsGeneralPhiContraction`. -/
@[simp, grind =]
lemma isGeneralPhiContraction_iff {X : Type*} [PseudoMetricSpace X] {φ : ℝ → ℝ} {f : X → X} :
    IsGeneralPhiContraction φ f ↔
      Set.MapsTo φ (Set.Ici 0) (Set.Ici 0) ∧ ∀ x y : X, dist (f x) (f y) ≤ φ (dist x y) := by
  rfl

/-- The control function of a general $\varphi$-contraction maps $[0, \infty)$ to $[0, \infty)$. -/
lemma IsGeneralPhiContraction.mapsTo {X : Type*} [PseudoMetricSpace X] {φ : ℝ → ℝ} {f : X → X}
    (h : IsGeneralPhiContraction φ f) : Set.MapsTo φ (Set.Ici 0) (Set.Ici 0) := h.1

/-- Distance inequality $d(f(x), f(y)) \le \varphi(d(x, y))$ for a general $\varphi$-contraction.
-/
lemma IsGeneralPhiContraction.dist_le {X : Type*} [PseudoMetricSpace X] {φ : ℝ → ℝ} {f : X → X}
    (h : IsGeneralPhiContraction φ f) (x y : X) : dist (f x) (f y) ≤ φ (dist x y) := h.2 x y

/-- A self-map $f : X \to X$ on a pseudometric space is a Matkowski contraction if it is a
Matkowski $\varphi$-contraction for some Matkowski–Rus comparison function $\varphi$. -/
def IsMatkowskiContraction {X : Type*} [PseudoMetricSpace X] (f : X → X) : Prop :=
  ∃ φ : ℝ → ℝ, IsPhiContraction φ f

/-- Unfolding identity for `IsMatkowskiContraction`. -/
lemma isMatkowskiContraction_def {X : Type*} [PseudoMetricSpace X] (f : X → X) :
    IsMatkowskiContraction f = ∃ φ : ℝ → ℝ, IsPhiContraction φ f := by rfl

/-- Unfolding characterization of `IsMatkowskiContraction`. -/
@[simp, grind =]
lemma isMatkowskiContraction_iff {X : Type*} [PseudoMetricSpace X] {f : X → X} :
    IsMatkowskiContraction f ↔ ∃ φ : ℝ → ℝ, IsPhiContraction φ f := by rfl

/-- Every Matkowski $\varphi$-contraction is a general $\varphi$-contraction. -/
theorem IsPhiContraction.isGeneralPhiContraction {X : Type*} [PseudoMetricSpace X] {φ : ℝ → ℝ}
    {f : X → X} (h : _root_.IsPhiContraction φ f) : IsGeneralPhiContraction φ f :=
  ⟨h.1.mapsTo, h.2⟩

/-- Every Matkowski $\varphi$-contraction satisfies `IsMatkowskiContraction`. -/
theorem IsPhiContraction.isMatkowskiContraction {X : Type*} [PseudoMetricSpace X] {φ : ℝ → ℝ}
    {f : X → X} (h : _root_.IsPhiContraction φ f) : IsMatkowskiContraction f := ⟨φ, h⟩

/-- Every Matkowski contraction is continuous. -/
theorem IsMatkowskiContraction.continuous {X : Type*} [PseudoMetricSpace X] {f : X → X}
    (hf : IsMatkowskiContraction f) : Continuous f :=
  let ⟨_, hφ⟩ := hf; hφ.continuous

/-- Every Matkowski contraction on a nonempty complete metric space admits a unique fixed point. -/
theorem IsMatkowskiContraction.existsUnique_fixedPt {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {f : X → X} (hf : IsMatkowskiContraction f) : ∃! x : X, Function.IsFixedPt f x :=
  let ⟨_, hφ⟩ := hf; hφ.existsUnique_fixedPt

/-- A function $\varphi : \mathbb{R} \to \mathbb{R}$ is a Rakotch control function if it maps
$[0, \infty)$ into $[0, \infty)$, satisfies $\varphi(t) / t < 1$ for every $t > 0$, and has
nonincreasing slope $t \mapsto \varphi(t) / t$ on $(0, \infty)$. -/
def IsRakotchControl (φ : ℝ → ℝ) : Prop :=
  Set.MapsTo φ (Set.Ici 0) (Set.Ici 0) ∧
    (∀ t > 0, φ t / t < 1) ∧ AntitoneOn (fun t ↦ φ t / t) (Set.Ioi 0)

/-- Unfolding identity for `IsRakotchControl`. -/
lemma isRakotchControl_def (φ : ℝ → ℝ) :
    IsRakotchControl φ = (Set.MapsTo φ (Set.Ici 0) (Set.Ici 0) ∧
      (∀ t > 0, φ t / t < 1) ∧ AntitoneOn (fun t ↦ φ t / t) (Set.Ioi 0)) := by rfl

/-- Unfolding characterization of `IsRakotchControl`. -/
@[simp, grind =]
lemma isRakotchControl_iff {φ : ℝ → ℝ} :
    IsRakotchControl φ ↔ Set.MapsTo φ (Set.Ici 0) (Set.Ici 0) ∧
      (∀ t > 0, φ t / t < 1) ∧ AntitoneOn (fun t ↦ φ t / t) (Set.Ioi 0) := by rfl

/-- Every Rakotch control function maps $[0, \infty)$ into $[0, \infty)$. -/
lemma IsRakotchControl.mapsTo {φ : ℝ → ℝ} (hφ : IsRakotchControl φ) :
    Set.MapsTo φ (Set.Ici 0) (Set.Ici 0) := hφ.1

/-- Every Rakotch control function takes nonnegative values on $[0, \infty)$. -/
lemma IsRakotchControl.apply_nonneg {φ : ℝ → ℝ} (hφ : IsRakotchControl φ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ φ t := hφ.1 ht

/-- Every Rakotch control function satisfies $\varphi(t) / t < 1$ for all $t > 0$. -/
lemma IsRakotchControl.div_lt_one {φ : ℝ → ℝ} (hφ : IsRakotchControl φ) {t : ℝ} (ht : 0 < t) :
    φ t / t < 1 := hφ.2.1 t ht

/-- The quotient $t \mapsto \varphi(t) / t$ of a Rakotch control function is nonincreasing on
$(0, \infty)$. -/
lemma IsRakotchControl.antitoneOn_div {φ : ℝ → ℝ} (hφ : IsRakotchControl φ) :
    AntitoneOn (fun t ↦ φ t / t) (Set.Ioi 0) := hφ.2.2

/-- Every Rakotch control function satisfies $\varphi(t) < t$ for all $t > 0$. -/
theorem IsRakotchControl.apply_lt_self {φ : ℝ → ℝ} (hφ : IsRakotchControl φ) {t : ℝ}
    (ht : 0 < t) : φ t < t :=
  (_root_.div_lt_one ht).mp (hφ.div_lt_one ht)

/-- A self-map $f : X \to X$ on a pseudometric space is a Rakotch contraction with control function
$\varphi$ if $\varphi$ is a Rakotch control function and $d(f(x), f(y)) \le \varphi(d(x, y))$ for
all $x, y \in X$. -/
def IsRakotchContractionWith {X : Type*} [PseudoMetricSpace X] (φ : ℝ → ℝ) (f : X → X) : Prop :=
  IsRakotchControl φ ∧ ∀ x y : X, dist (f x) (f y) ≤ φ (dist x y)

/-- Unfolding identity for `IsRakotchContractionWith`. -/
lemma isRakotchContractionWith_def {X : Type*} [PseudoMetricSpace X] (φ : ℝ → ℝ) (f : X → X) :
    IsRakotchContractionWith φ f =
      (IsRakotchControl φ ∧ ∀ x y : X, dist (f x) (f y) ≤ φ (dist x y)) := by rfl

/-- Unfolding characterization of `IsRakotchContractionWith`. -/
@[simp, grind =]
lemma isRakotchContractionWith_iff {X : Type*} [PseudoMetricSpace X] {φ : ℝ → ℝ} {f : X → X} :
    IsRakotchContractionWith φ f ↔
      IsRakotchControl φ ∧ ∀ x y : X, dist (f x) (f y) ≤ φ (dist x y) := by rfl

/-- Every Rakotch contraction with control function $\varphi$ is a general $\varphi$-contraction. -/
theorem IsRakotchContractionWith.isGeneralPhiContraction {X : Type*} [PseudoMetricSpace X]
    {φ : ℝ → ℝ} {f : X → X} (h : IsRakotchContractionWith φ f) : IsGeneralPhiContraction φ f :=
  ⟨h.1.mapsTo, h.2⟩

/-- A self-map $f : X \to X$ on a pseudometric space is a Rakotch contraction if it satisfies
`IsRakotchContractionWith φ f` for some Rakotch control function $\varphi$. -/
def IsRakotchContraction {X : Type*} [PseudoMetricSpace X] (f : X → X) : Prop :=
  ∃ φ : ℝ → ℝ, IsRakotchContractionWith φ f

/-- Unfolding identity for `IsRakotchContraction`. -/
lemma isRakotchContraction_def {X : Type*} [PseudoMetricSpace X] (f : X → X) :
    IsRakotchContraction f = ∃ φ : ℝ → ℝ, IsRakotchContractionWith φ f := by rfl

/-- Unfolding characterization of `IsRakotchContraction`. -/
@[simp, grind =]
lemma isRakotchContraction_iff {X : Type*} [PseudoMetricSpace X] {f : X → X} :
    IsRakotchContraction f ↔ ∃ φ : ℝ → ℝ, IsRakotchContractionWith φ f := by rfl

/-- Every map satisfying `IsRakotchContractionWith φ f` is a Rakotch contraction. -/
theorem IsRakotchContractionWith.isRakotchContraction {X : Type*} [PseudoMetricSpace X]
    {φ : ℝ → ℝ} {f : X → X} (h : IsRakotchContractionWith φ f) : IsRakotchContraction f := ⟨φ, h⟩

/-- For $0 \le c < 1$, the linear scaling function $t \mapsto c t$ is a Rakotch control function. -/
theorem isRakotchControl_const_mul {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    IsRakotchControl (fun t ↦ c * t) := by
  refine ⟨fun t ht ↦ mul_nonneg hc0 ht, fun t ht ↦ ?_, fun s hs t ht _ ↦ ?_⟩
  · rwa [mul_div_cancel_right₀ c ht.ne']
  · simp [mul_div_cancel_right₀ c hs.ne', mul_div_cancel_right₀ c ht.ne']

/-- Every $K$-Lipschitz self-map with $K < 1$ on a pseudometric space is a Rakotch contraction
with linear control function $t \mapsto K t$. -/
theorem isRakotchContraction_of_lipschitzWith {X : Type*} [PseudoMetricSpace X] {K : ℝ≥0}
    {f : X → X} (hK : K < 1) (hf : LipschitzWith K f) : IsRakotchContraction f :=
  ⟨fun t ↦ (K : ℝ) * t, isRakotchControl_const_mul K.coe_nonneg (NNReal.coe_lt_one.mpr hK),
    fun x y ↦ hf.dist_le_mul x y⟩

/-- Every Banach contraction (`ContractingWith K f`) on a metric space is a Rakotch contraction. -/
theorem ContractingWith.isRakotchContraction {X : Type*} [MetricSpace X] {K : ℝ≥0} {f : X → X}
    (hf : _root_.ContractingWith K f) : IsRakotchContraction f :=
  isRakotchContraction_of_lipschitzWith hf.1 hf.2

end ContractionDefinitions

/-! ### 3. Concave Rakotch Envelopes, Jachymski–Jóźwik Characterization, and Counterexample -/

section ConcaveRakotchCharacterization

open Set Filter

/-- Any nonnegative concave function $\varphi$ on $[0, \infty)$ satisfying $\varphi(t) < t$ for
all $t > 0$ vanishes at $0$. -/
theorem map_zero_of_concaveOn_lt_self {φ : ℝ → ℝ} (hmaps : MapsTo φ (Ici 0) (Ici 0))
    (hconc : ConcaveOn ℝ (Ici 0) φ) (hlt : ∀ t > 0, φ t < t) : φ 0 = 0 := by
  have h0 : 0 ≤ φ 0 := hmaps (le_refl 0)
  by_contra hne
  have hpos : 0 < φ 0 := lt_of_le_of_ne h0 (Ne.symm hne)
  have hmid := @hconc.2 0 (le_refl 0) (φ 0) hpos.le (1 / 2) (1 / 2)
    (by positivity) (by positivity) (by norm_num)
  simp only [smul_eq_mul, mul_zero, zero_add] at hmid
  have hφ_nonneg : 0 ≤ φ (φ 0) := hmaps hpos.le
  have hlt_half : φ (1 / 2 * φ 0) < 1 / 2 * φ 0 := hlt _ (by positivity)
  linarith

/-- Any function $\varphi : \mathbb{R} \to \mathbb{R}$ mapping $[0, \infty)$ into $[0, \infty)$
that is concave on $[0, \infty)$ and satisfies $\varphi(t) < t$ for all $t > 0$ is a Rakotch
control function. -/
theorem isRakotchControl_of_concaveOn {φ : ℝ → ℝ} (hmaps : MapsTo φ (Ici 0) (Ici 0))
    (hconc : ConcaveOn ℝ (Ici 0) φ) (hlt : ∀ t > 0, φ t < t) : IsRakotchControl φ := by
  refine ⟨hmaps, fun t ht ↦ (_root_.div_lt_one ht).mpr (hlt t ht),
    fun s (hs : 0 < s) t (ht : 0 < t) hst ↦ ?_⟩
  have hb0 : 0 ≤ s / t := div_nonneg hs.le ht.le
  have hb1 : s / t ≤ 1 := (_root_.div_le_one ht).mpr hst
  have ha0 : 0 ≤ 1 - s / t := sub_nonneg.mpr hb1
  have hconv := @hconc.2 0 (le_refl 0) t ht.le (1 - s / t) (s / t)
    ha0 hb0 (sub_add_cancel 1 (s / t))
  simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ s ht.ne'] at hconv
  have h_le : s / t * φ t ≤ φ s := by linarith [mul_nonneg ha0 (hmaps (le_refl 0))]
  rw [div_le_div_iff₀ ht hs]
  have hmul := mul_le_mul_of_nonneg_right h_le ht.le
  have h_lhs : s / t * φ t * t = φ t * s := by field_simp
  linarith

private lemma isComparisonFunction_of_continuousOn_lt_self {φ : ℝ → ℝ}
    (hmaps : MapsTo φ (Ici 0) (Ici 0)) (hmono : MonotoneOn φ (Ici 0))
    (hcont : ContinuousOn φ (Ici 0)) (h0 : φ 0 = 0) (hlt : ∀ t > 0, φ t < t) :
    IsComparisonFunction φ := by
  refine ⟨hmaps, hmono, fun t ht ↦ ?_⟩
  let u : ℕ → ℝ := fun n ↦ (φ^[n]) t
  have hu_nn : ∀ n, 0 ≤ u n := fun n ↦ (hmaps.iterate n) ht.le
  have hu_anti : Antitone u := antitone_nat_of_succ_le fun n ↦ by
    rw [show u (n + 1) = φ (u n) from Function.iterate_succ_apply' φ n t]
    rcases eq_or_lt_of_le (hu_nn n) with hzero | hpos
    · rw [← hzero, h0]
    · exact (hlt _ hpos).le
  have hbdd : BddBelow (range u) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hu_nn n⟩
  have htend : Tendsto u atTop (nhds (⨅ n, u n)) := tendsto_atTop_ciInf hu_anti hbdd
  have hL_nn : 0 ≤ ⨅ n, u n := le_ciInf hu_nn
  have htend_within : Tendsto u atTop (nhdsWithin (⨅ n, u n) (Ici 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u htend (Eventually.of_forall hu_nn)
  have htend_img : Tendsto (fun n ↦ φ (u n)) atTop (nhds (φ (⨅ n, u n))) :=
    (hcont (⨅ n, u n) hL_nn).tendsto.comp htend_within
  have htend_shift : Tendsto (fun n ↦ φ (u n)) atTop (nhds (⨅ n, u n)) := by
    have heq : (fun n ↦ φ (u n)) = fun n ↦ u (n + 1) :=
      funext fun n ↦ (Function.iterate_succ_apply' φ n t).symm
    exact heq ▸ (tendsto_add_atTop_iff_nat 1).mpr htend
  have hfix : φ (⨅ n, u n) = ⨅ n, u n := tendsto_nhds_unique htend_img htend_shift
  have hL_zero : (⨅ n, u n) = 0 := by
    rcases eq_or_lt_of_le hL_nn with hzero | hpos
    · exact hzero.symm
    · exact absurd hfix (hlt _ hpos).ne
  exact hL_zero ▸ htend

private noncomputable def rakotchSlopeAux (β : ℝ → ℝ) (s : ℝ) : ℝ :=
  if 0 < s then (1 + β s) / 2 else 1

private noncomputable def rakotchIntegralEnvelope (β : ℝ → ℝ) (t : ℝ) : ℝ :=
  if 0 ≤ t then ∫ s in (0 : ℝ)..t, rakotchSlopeAux β s else 0

private lemma rakotchSlopeAux_bounds {β : ℝ → ℝ} (hβ0 : ∀ s > 0, 0 ≤ β s)
    (hβ1 : ∀ s > 0, β s < 1) (s : ℝ) :
    1 / 2 ≤ rakotchSlopeAux β s ∧ rakotchSlopeAux β s ≤ 1 := by
  unfold rakotchSlopeAux
  split_ifs with hs
  · exact ⟨by linarith [hβ0 s hs], by linarith [hβ1 s hs]⟩
  · exact ⟨by norm_num, le_rfl⟩

private lemma antitone_rakotchSlopeAux {β : ℝ → ℝ} (hβ0 : ∀ s > 0, 0 ≤ β s)
    (hβ1 : ∀ s > 0, β s < 1) (hβ_anti : AntitoneOn β (Ioi 0)) :
    Antitone (rakotchSlopeAux β) := by
  intro x y hxy
  by_cases hx : 0 < x
  · have hy : 0 < y := lt_of_lt_of_le hx hxy
    simp only [rakotchSlopeAux, hx, hy, ↓reduceIte]
    linarith [hβ_anti hx hy hxy]
  · simpa only [rakotchSlopeAux, hx, ↓reduceIte] using (rakotchSlopeAux_bounds hβ0 hβ1 y).2

private lemma rakotchIntegralEnvelope_sub_bounds {β : ℝ → ℝ} (hβ0 : ∀ s > 0, 0 ≤ β s)
    (hβ1 : ∀ s > 0, β s < 1) (hβ_anti : AntitoneOn β (Ioi 0)) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    (y - x) * rakotchSlopeAux β y ≤
        rakotchIntegralEnvelope β y - rakotchIntegralEnvelope β x ∧
      rakotchIntegralEnvelope β y - rakotchIntegralEnvelope β x ≤
        (y - x) * rakotchSlopeAux β x := by
  have hy : 0 ≤ y := le_trans hx hxy
  have hanti := antitone_rakotchSlopeAux hβ0 hβ1 hβ_anti
  have hdiff : rakotchIntegralEnvelope β y - rakotchIntegralEnvelope β x =
      ∫ s in x..y, rakotchSlopeAux β s := by
    simp only [rakotchIntegralEnvelope, hx, hy, ↓reduceIte]
    exact intervalIntegral.integral_interval_sub_left hanti.intervalIntegrable
      hanti.intervalIntegrable
  rw [hdiff]
  refine ⟨?_, ?_⟩
  · calc (y - x) * rakotchSlopeAux β y = ∫ _ in x..y, rakotchSlopeAux β y := by simp
      _ ≤ ∫ s in x..y, rakotchSlopeAux β s :=
        intervalIntegral.integral_mono_on hxy intervalIntegrable_const
          hanti.intervalIntegrable fun s hs ↦ hanti hs.2
  · calc (∫ s in x..y, rakotchSlopeAux β s) ≤ ∫ _ in x..y, rakotchSlopeAux β x :=
        intervalIntegral.integral_mono_on hxy hanti.intervalIntegrable
          intervalIntegrable_const fun s hs ↦ hanti hs.1
      _ = (y - x) * rakotchSlopeAux β x := by simp

private theorem exists_concave_rakotchControl_of_slope {β : ℝ → ℝ} (hβ0 : ∀ s > 0, 0 ≤ β s)
    (hβ1 : ∀ s > 0, β s < 1) (hβ_anti : AntitoneOn β (Ioi 0)) :
    ∃ Φ : ℝ → ℝ, Φ 0 = 0 ∧ Continuous Φ ∧ MapsTo Φ (Ici 0) (Ici 0) ∧
      StrictMonoOn Φ (Ici 0) ∧ ConcaveOn ℝ (Ici 0) Φ ∧ IsRakotchControl Φ ∧
      IsComparisonFunction Φ ∧ ∀ t > 0, β t * t ≤ Φ t := by
  let Φ := rakotchIntegralEnvelope β
  have hΦ0 : Φ 0 = 0 := by simp [Φ, rakotchIntegralEnvelope]
  have hΦ_neg : ∀ t ≤ 0, Φ t = 0 := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · exact hΦ0
    · simp [Φ, rakotchIntegralEnvelope, not_le.mpr hlt]
  have hsub : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y →
      (y - x) * rakotchSlopeAux β y ≤ Φ y - Φ x ∧ Φ y - Φ x ≤ (y - x) * rakotchSlopeAux β x :=
    fun hx hxy ↦ rakotchIntegralEnvelope_sub_bounds hβ0 hβ1 hβ_anti hx hxy
  have hmaps : MapsTo Φ (Ici 0) (Ici 0) := fun t (ht : 0 ≤ t) ↦ by
    have h0 := (hsub le_rfl ht).1
    have h_half := (rakotchSlopeAux_bounds hβ0 hβ1 t).1
    rw [mem_Ici]
    linarith [mul_nonneg (sub_nonneg.mpr ht) (by linarith : 0 ≤ rakotchSlopeAux β t)]
  have hsmono : StrictMonoOn Φ (Ici 0) := fun x (hx : 0 ≤ x) y (_ : 0 ≤ y) hxy ↦ by
    have hlo := (hsub hx hxy.le).1
    have h_half := (rakotchSlopeAux_bounds hβ0 hβ1 y).1
    have hpos : 0 < (y - x) * (1 / 2) := mul_pos (sub_pos.mpr hxy) (by norm_num)
    have hprod : (y - x) * (1 / 2) ≤ (y - x) * rakotchSlopeAux β y :=
      mul_le_mul_of_nonneg_left h_half (sub_nonneg.mpr hxy.le)
    linarith
  have hmono_all : Monotone Φ := fun x y hxy ↦ by
    by_cases hy : y ≤ 0
    · simp [hΦ_neg x (le_trans hxy hy), hΦ_neg y hy]
    · have hy0 : 0 ≤ y := le_of_not_ge hy
      by_cases hx : x ≤ 0
      · rw [hΦ_neg x hx]; exact hmaps hy0
      · exact hsmono.monotoneOn (le_of_not_ge hx) hy0 hxy
  have hlip : LipschitzWith 1 Φ := LipschitzWith.of_dist_le_mul fun x y ↦ by
    wlog hxy : x ≤ y generalizing x y
    · simpa [dist_comm] using this y x (le_of_not_ge hxy)
    rw [NNReal.coe_one, one_mul, dist_comm (Φ x) (Φ y), dist_comm x y, Real.dist_eq, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr (hmono_all hxy)), abs_of_nonneg (sub_nonneg.mpr hxy)]
    by_cases hy : y ≤ 0
    · rw [hΦ_neg x (le_trans hxy hy), hΦ_neg y hy]; linarith
    · have hy0 : 0 ≤ y := le_of_not_ge hy
      by_cases hx : x ≤ 0
      · rw [hΦ_neg x hx]
        have hhi := (hsub le_rfl hy0).2
        have hb0 : rakotchSlopeAux β 0 = 1 := by simp [rakotchSlopeAux]
        rw [hb0, sub_zero, mul_one, hΦ0, sub_zero] at hhi
        linarith
      · have hhi := (hsub (le_of_not_ge hx) hxy).2
        have hb1 := (rakotchSlopeAux_bounds hβ0 hβ1 x).2
        linarith [mul_le_mul_of_nonneg_left hb1 (sub_nonneg.mpr hxy)]
  have hconc : ConcaveOn ℝ (Ici 0) Φ := by
    refine ⟨convex_Ici 0, fun x (hx : 0 ≤ x) y (hy : 0 ≤ y) a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    wlog hxy : x ≤ y generalizing x y a b
    · simpa [add_comm] using this y hy x hx b a hb ha (add_comm a b ▸ hab) (le_of_not_ge hxy)
    set z := a * x + b * y
    have hzx : z - x = b * (y - x) := by
      calc a * x + b * y - x = a * x + b * y - (a + b) * x := by rw [hab, one_mul]
        _ = b * (y - x) := by ring
    have hyz : y - z = a * (y - x) := by
      calc y - (a * x + b * y) = (a + b) * y - (a * x + b * y) := by rw [hab, one_mul]
        _ = a * (y - x) := by ring
    have hxz : x ≤ z := by linarith [mul_nonneg hb (sub_nonneg.mpr hxy)]
    have hzy : z ≤ y := by linarith [mul_nonneg ha (sub_nonneg.mpr hxy)]
    have h1 := mul_le_mul_of_nonneg_left (hsub hx hxz).1 ha
    have h2 := mul_le_mul_of_nonneg_left (hsub (le_trans hx hxz) hzy).2 hb
    have hbal : a * ((z - x) * rakotchSlopeAux β z) - b * ((y - z) * rakotchSlopeAux β z) = 0 := by
      rw [hzx, hyz]; ring
    have hcomb : Φ z - (a * Φ x + b * Φ y) = a * (Φ z - Φ x) - b * (Φ y - Φ z) := by
      calc Φ z - (a * Φ x + b * Φ y) = (a + b) * Φ z - (a * Φ x + b * Φ y) := by rw [hab, one_mul]
        _ = a * (Φ z - Φ x) - b * (Φ y - Φ z) := by ring
    linarith
  have hlt_self : ∀ t > 0, Φ t < t := fun t ht ↦ by
    have hhalf_pos : 0 < t / 2 := half_pos ht
    have h1 := (hsub le_rfl hhalf_pos.le).2
    have h2 := (hsub hhalf_pos.le (half_le_self ht.le)).2
    have hb0 : rakotchSlopeAux β 0 = 1 := by simp [rakotchSlopeAux]
    rw [hb0, sub_zero, mul_one, hΦ0, sub_zero] at h1
    have hbh : rakotchSlopeAux β (t / 2) < 1 := by
      simp only [rakotchSlopeAux, hhalf_pos, ↓reduceIte]
      linarith [hβ1 (t / 2) hhalf_pos]
    have hmul : (t - t / 2) * rakotchSlopeAux β (t / 2) < t / 2 := by nlinarith
    linarith
  have hrak : IsRakotchControl Φ := isRakotchControl_of_concaveOn hmaps hconc hlt_self
  have hcomp : IsComparisonFunction Φ :=
    isComparisonFunction_of_continuousOn_lt_self hmaps hsmono.monotoneOn
      hlip.continuous.continuousOn hΦ0 hlt_self
  have hge : ∀ t > 0, β t * t ≤ Φ t := fun t ht ↦ by
    have hlo := (hsub le_rfl ht.le).1
    have hbt : β t ≤ rakotchSlopeAux β t := by
      simp only [rakotchSlopeAux, ht, ↓reduceIte]; linarith [hβ1 t ht]
    linarith [mul_le_mul_of_nonneg_left hbt ht.le]
  exact ⟨Φ, hΦ0, hlip.continuous, hmaps, hsmono, hconc, hrak, hcomp, hge⟩

/-- Every Rakotch control function $\varphi$ admits a continuous, strictly increasing, concave
envelope $\Phi$ on $[0, \infty)$ with $\Phi(0) = 0$ that is both a Rakotch control function and a
Matkowski–Rus comparison function and dominates $\varphi$ on $(0, \infty)$. -/
theorem exists_concave_rakotchControl_ge {φ : ℝ → ℝ} (hφ : IsRakotchControl φ) :
    ∃ Φ : ℝ → ℝ, Φ 0 = 0 ∧ Continuous Φ ∧ MapsTo Φ (Ici 0) (Ici 0) ∧
      StrictMonoOn Φ (Ici 0) ∧ ConcaveOn ℝ (Ici 0) Φ ∧ IsRakotchControl Φ ∧
      IsComparisonFunction Φ ∧ ∀ t > 0, φ t ≤ Φ t := by
  obtain ⟨Φ, hΦ0, hcont, hmaps, hsmono, hconc, hrak, hcomp, hge⟩ :=
    exists_concave_rakotchControl_of_slope (β := fun s ↦ φ s / s)
      (fun s hs ↦ div_nonneg (hφ.apply_nonneg hs.le) hs.le)
      (fun s hs ↦ hφ.div_lt_one hs) hφ.antitoneOn_div
  refine ⟨Φ, hΦ0, hcont, hmaps, hsmono, hconc, hrak, hcomp, fun t ht ↦ ?_⟩
  have h := hge t ht
  rwa [div_mul_cancel₀ (φ t) ht.ne'] at h

/-- **Jachymski–Jóźwik Characterization of Rakotch Contractions**: a self-map $f : X \to X$ on a
metric space is a Rakotch contraction if and only if it is a general $\varphi$-contraction for
some function $\varphi$ mapping $[0, \infty)$ into $[0, \infty)$ that is strictly increasing and
concave on $[0, \infty)$ and satisfies $\varphi(t) < t$ for all $t > 0$. -/
theorem isRakotchContraction_iff_exists_strictMonoOn_concaveOn {X : Type*} [MetricSpace X]
    {f : X → X} :
    IsRakotchContraction f ↔
      ∃ φ : ℝ → ℝ, MapsTo φ (Ici 0) (Ici 0) ∧ StrictMonoOn φ (Ici 0) ∧
        ConcaveOn ℝ (Ici 0) φ ∧ (∀ t > 0, φ t < t) ∧ IsGeneralPhiContraction φ f := by
  constructor
  · rintro ⟨φ, hφ_ctrl, hφ_dist⟩
    obtain ⟨Φ, hΦ0, _, hmaps, hsmono, hconc, hrak, _, hge⟩ :=
      exists_concave_rakotchControl_ge hφ_ctrl
    refine ⟨Φ, hmaps, hsmono, hconc, fun t ht ↦ hrak.apply_lt_self ht, hmaps, fun x y ↦ ?_⟩
    rcases eq_or_ne x y with rfl | hne
    · simp [hΦ0]
    · exact le_trans (hφ_dist x y) (hge (dist x y) (dist_pos.mpr hne))
  · rintro ⟨φ, hmaps, _, hconc, hlt, _, hdist⟩
    exact ⟨φ, isRakotchControl_of_concaveOn hmaps hconc hlt, hdist⟩

/-- **Uniform Finite-Family Concave Rakotch Envelope**: for any finite family $\omega : \iota \to X
\to X$ of Rakotch contractions on a metric space $X$, there exists a single continuous function
$\Phi : \mathbb{R} \to \mathbb{R}$ with $\Phi(0) = 0$ that is strictly increasing and concave on
$[0, \infty)$, satisfies both `IsRakotchControl Φ` and `IsComparisonFunction Φ`, and serves
simultaneously as a Rakotch and Matkowski control function for every branch $\omega_i$. -/
theorem exists_common_concave_rakotchControl {ι X : Type*} [MetricSpace X] [Finite ι]
    {ω : ι → X → X} (hω : ∀ i, IsRakotchContraction (ω i)) :
    ∃ Φ : ℝ → ℝ, Φ 0 = 0 ∧ Continuous Φ ∧ MapsTo Φ (Ici 0) (Ici 0) ∧
      StrictMonoOn Φ (Ici 0) ∧ ConcaveOn ℝ (Ici 0) Φ ∧ IsRakotchControl Φ ∧
      IsComparisonFunction Φ ∧
      ∀ i, IsRakotchContractionWith Φ (ω i) ∧ IsPhiContraction Φ (ω i) := by
  rcases isEmpty_or_nonempty ι with hempty | hne
  · obtain ⟨Φ, hΦ0, hcont, hmaps, hsmono, hconc, hrak, hcomp, _⟩ :=
      exists_concave_rakotchControl_of_slope (β := fun _ ↦ 0)
        (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_lt_one) antitoneOn_const
    exact ⟨Φ, hΦ0, hcont, hmaps, hsmono, hconc, hrak, hcomp, fun i ↦ hempty.elim i⟩
  · let _ : Fintype ι := Fintype.ofFinite ι
    let _ : Nonempty ι := hne
    choose φ hφ using hω
    let β : ℝ → ℝ := fun s ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ φ i s / s)
    obtain ⟨i₀⟩ := hne
    have hβ0 : ∀ s > 0, 0 ≤ β s := fun s hs ↦
      le_trans (div_nonneg ((hφ i₀).1.apply_nonneg hs.le) hs.le)
        (Finset.le_sup' (f := fun i ↦ φ i s / s) (Finset.mem_univ i₀))
    have hβ1 : ∀ s > 0, β s < 1 := fun s hs ↦
      (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ (hφ i).1.div_lt_one hs
    have hβ_anti : AntitoneOn β (Ioi 0) := fun s hs t ht hst ↦
      Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦
        le_trans ((hφ i).1.antitoneOn_div hs ht hst)
          (Finset.le_sup' (f := fun j ↦ φ j s / s) (Finset.mem_univ i))
    obtain ⟨Φ, hΦ0, hcont, hmaps, hsmono, hconc, hrak, hcomp, hge⟩ :=
      exists_concave_rakotchControl_of_slope hβ0 hβ1 hβ_anti
    have hdist : ∀ i (x y : X), dist (ω i x) (ω i y) ≤ Φ (dist x y) := fun i x y ↦ by
      rcases eq_or_ne x y with rfl | hxy
      · simp [hΦ0]
      · have hd : 0 < dist x y := dist_pos.mpr hxy
        calc dist (ω i x) (ω i y)
            ≤ φ i (dist x y) := (hφ i).2 x y
          _ = (φ i (dist x y) / dist x y) * dist x y := (div_mul_cancel₀ _ hd.ne').symm
          _ ≤ β (dist x y) * dist x y :=
            mul_le_mul_of_nonneg_right
              (Finset.le_sup' (f := fun j ↦ φ j (dist x y) / dist x y) (Finset.mem_univ i)) hd.le
          _ ≤ Φ (dist x y) := hge (dist x y) hd
    exact ⟨Φ, hΦ0, hcont, hmaps, hsmono, hconc, hrak, hcomp,
      fun i ↦ ⟨⟨hrak, hdist i⟩, ⟨hcomp, hdist i⟩⟩⟩

/-- Every Rakotch contraction on a metric space is a Matkowski contraction. -/
theorem IsRakotchContraction.isMatkowskiContraction {X : Type*} [MetricSpace X] {f : X → X}
    (hf : IsRakotchContraction f) : IsMatkowskiContraction f := by
  obtain ⟨Φ, _, _, _, _, _, _, _, hω⟩ :=
    exists_common_concave_rakotchControl (ι := Unit) (ω := fun _ ↦ f) (fun _ ↦ hf)
  exact ⟨Φ, (hω ()).2⟩

/-- **Rakotch's Fixed-Point Theorem**: every Rakotch contraction on a nonempty complete metric
space admits a unique fixed point. -/
theorem IsRakotchContraction.existsUnique_fixedPt {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {f : X → X} (hf : IsRakotchContraction f) :
    ∃! x : X, Function.IsFixedPt f x :=
  hf.isMatkowskiContraction.existsUnique_fixedPt

/-- Rational function $\varphi(t) = 2t / (1 + t)$ demonstrating the necessity of the contractive
bound $\varphi(t) < t$ ($t > 0$) in the concave characterization of Rakotch contractions. -/
noncomputable def doubleDivPhi (t : ℝ) : ℝ := 2 * t / (1 + t)

/-- Unfolding identity for `doubleDivPhi`. -/
lemma doubleDivPhi_def : doubleDivPhi = fun t : ℝ ↦ 2 * t / (1 + t) := by rfl

/-- Evaluation formula for `doubleDivPhi`. -/
@[simp, grind =]
lemma doubleDivPhi_apply (t : ℝ) : doubleDivPhi t = 2 * t / (1 + t) := by rfl

/-- Self-map $x \mapsto 2x / (1 + x)$ on $[0, \infty)$ having two distinct fixed points $0$ and
$1$. -/
noncomputable def doubleDivMap (x : Ici (0 : ℝ)) : Ici (0 : ℝ) :=
  ⟨2 * (x : ℝ) / (1 + (x : ℝ)), by rw [mem_Ici]; have hx : (0 : ℝ) ≤ x := x.2; positivity⟩

/-- Unfolding identity for `doubleDivMap`. -/
lemma doubleDivMap_def (x : Ici (0 : ℝ)) :
    doubleDivMap x =
      ⟨2 * (x : ℝ) / (1 + (x : ℝ)), by rw [mem_Ici]; have hx : (0 : ℝ) ≤ x := x.2; positivity⟩ := by
  rfl

/-- Coercion of `doubleDivMap x` to $\mathbb{R}$. -/
@[simp, norm_cast, grind =]
lemma coe_doubleDivMap (x : Ici (0 : ℝ)) :
    (doubleDivMap x : ℝ) = 2 * (x : ℝ) / (1 + (x : ℝ)) := by rfl

/-- `doubleDivPhi` maps $[0, \infty)$ into $[0, \infty)$. -/
theorem mapsTo_doubleDivPhi : MapsTo doubleDivPhi (Ici 0) (Ici 0) :=
  fun _ (ht : 0 ≤ _) ↦ by rw [mem_Ici, doubleDivPhi_apply]; positivity

/-- `doubleDivPhi` is strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn_doubleDivPhi : StrictMonoOn doubleDivPhi (Ici 0) := by
  intro x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy
  rw [doubleDivPhi_apply, doubleDivPhi_apply, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- `doubleDivPhi` is concave on $[0, \infty)$. -/
theorem concaveOn_doubleDivPhi : ConcaveOn ℝ (Ici 0) doubleDivPhi := by
  refine ⟨convex_Ici 0, fun x (hx : 0 ≤ x) y (hy : 0 ≤ y) a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, doubleDivPhi_apply]
  have hx1 : 0 < 1 + x := by positivity
  have hy1 : 0 < 1 + y := by positivity
  have hz1 : 0 < 1 + (a * x + b * y) := by positivity
  suffices h : 0 ≤ 2 * (a * x + b * y) / (1 + (a * x + b * y)) -
      (a * (2 * x / (1 + x)) + b * (2 * y / (1 + y))) by linarith
  have h_id : 2 * (a * x + b * y) / (1 + (a * x + b * y)) -
      (a * (2 * x / (1 + x)) + b * (2 * y / (1 + y))) =
      2 * a * b * (x - y) ^ 2 / ((1 + x) * (1 + y) * (1 + (a * x + b * y))) := by
    field_simp
    calc (a * x + b * y) * (1 + x) * (1 + y) -
          (1 + (a * x + b * y)) * (a * x * (1 + y) + b * y * (1 + x))
        = (a + b) * (a * x + b * y) * (1 + x) * (1 + y) -
          ((a + b) + (a * x + b * y)) * (a * x * (1 + y) + b * y * (1 + x)) := by rw [hab]; ring
      _ = a * b * (x - y) ^ 2 := by ring
  rw [h_id]
  exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) hb) (sq_nonneg _)) (by positivity)

/-- `doubleDivMap` is a general $\varphi$-contraction with control function `doubleDivPhi`. -/
theorem isGeneralPhiContraction_doubleDivPhi_doubleDivMap :
    IsGeneralPhiContraction doubleDivPhi doubleDivMap := by
  refine ⟨mapsTo_doubleDivPhi, fun x y ↦ ?_⟩
  have hx : (0 : ℝ) ≤ x := x.2
  have hy : (0 : ℝ) ≤ y := y.2
  have hx1 : 0 < 1 + (x : ℝ) := by positivity
  have hy1 : 0 < 1 + (y : ℝ) := by positivity
  rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq, coe_doubleDivMap,
    coe_doubleDivMap, doubleDivPhi_apply]
  have hdiff : |2 * (x : ℝ) / (1 + (x : ℝ)) - 2 * (y : ℝ) / (1 + (y : ℝ))| =
      2 * |(x : ℝ) - (y : ℝ)| / ((1 + (x : ℝ)) * (1 + (y : ℝ))) := by
    rw [div_sub_div _ _ hx1.ne' hy1.ne', abs_div, abs_of_pos (mul_pos hx1 hy1)]
    have hnum : 2 * (x : ℝ) * (1 + (y : ℝ)) - (1 + (x : ℝ)) * (2 * (y : ℝ)) =
        2 * ((x : ℝ) - (y : ℝ)) := by ring
    rw [hnum, abs_mul, abs_of_pos two_pos]
  rw [hdiff]
  have hsum : |(x : ℝ) - (y : ℝ)| ≤ (x : ℝ) + (y : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)

/-- `doubleDivMap` is not a Matkowski contraction on $[0, \infty)$ because both $0$ and $1$ are
fixed points. -/
theorem not_isMatkowskiContraction_doubleDivMap : ¬ IsMatkowskiContraction doubleDivMap := by
  rintro ⟨φ, hφ⟩
  let p₀ : Ici (0 : ℝ) := ⟨0, le_rfl⟩
  let p₁ : Ici (0 : ℝ) := ⟨1, zero_le_one⟩
  have hne : p₀ ≠ p₁ := fun h ↦ zero_ne_one (congr_arg Subtype.val h)
  have hfp₀ : doubleDivMap p₀ = p₀ := by ext; norm_num
  have hfp₁ : doubleDivMap p₁ = p₁ := by ext; norm_num
  have hlt := hφ.dist_lt_of_ne hne
  rw [hfp₀, hfp₁] at hlt
  exact lt_irrefl _ hlt

/-- `doubleDivMap` is not a Rakotch contraction on $[0, \infty)$, showing that
$\forall t > 0,\, \varphi(t) < t$ cannot be omitted from the concave characterization of Rakotch
contractions. -/
theorem not_isRakotchContraction_doubleDivMap : ¬ IsRakotchContraction doubleDivMap :=
  fun h ↦ not_isMatkowskiContraction_doubleDivMap h.isMatkowskiContraction

end ConcaveRakotchCharacterization

/-! ### 4. Rational Contraction Witnesses and Complete-Metric Separation -/

section ConcreteExamplesAndSeparation

open Set

/-- The rational self-map $f(x) = 1 / (1 + x)$ on $[0, \infty)$. -/
noncomputable def invAddOneMap (x : Ici (0 : ℝ)) : Ici (0 : ℝ) :=
  ⟨1 / (1 + (x : ℝ)), by rw [mem_Ici]; have hx : (0 : ℝ) ≤ x := x.2; positivity⟩

/-- Unfolding identity for `invAddOneMap`. -/
lemma invAddOneMap_def (x : Ici (0 : ℝ)) :
    invAddOneMap x =
      ⟨1 / (1 + (x : ℝ)), by rw [mem_Ici]; have hx : (0 : ℝ) ≤ x := x.2; positivity⟩ := by rfl

/-- Coercion of `invAddOneMap x` to $\mathbb{R}$. -/
@[simp, norm_cast, grind =]
lemma coe_invAddOneMap (x : Ici (0 : ℝ)) : (invAddOneMap x : ℝ) = 1 / (1 + (x : ℝ)) := by rfl

/-- The canonical rational comparison function $\varphi_1(t) = t / (t + 1)$ is a Rakotch control
function. -/
theorem isRakotchControl_ratComparison : IsRakotchControl ratComparison := by
  refine ⟨isComparisonFunction_ratComparison.mapsTo, fun t ht ↦ ?_,
    fun s (hs : 0 < s) t (ht : 0 < t) hst ↦ ?_⟩
  · have h_eq : ratComparison t / t = 1 / (t + 1) := by rw [ratComparison_apply]; field_simp
    rw [h_eq, _root_.div_lt_one (by positivity)]
    linarith
  · have h_eq : ∀ u > (0 : ℝ), ratComparison u / u = 1 / (u + 1) := fun u hu ↦ by
      rw [ratComparison_apply]; field_simp
    dsimp only
    rw [h_eq s hs, h_eq t ht]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- Distance contraction bound $d(f(x), f(y)) \le d(x, y) / (d(x, y) + 1)$ for `invAddOneMap`. -/
theorem dist_invAddOneMap_le (x y : Ici (0 : ℝ)) :
    dist (invAddOneMap x) (invAddOneMap y) ≤ ratComparison (dist x y) := by
  have hx : (0 : ℝ) ≤ x := x.2
  have hy : (0 : ℝ) ≤ y := y.2
  have hx1 : 0 < 1 + (x : ℝ) := by positivity
  have hy1 : 0 < 1 + (y : ℝ) := by positivity
  rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq, coe_invAddOneMap,
    coe_invAddOneMap, ratComparison_apply]
  have hdiff : |1 / (1 + (x : ℝ)) - 1 / (1 + (y : ℝ))| =
      |(x : ℝ) - (y : ℝ)| / ((1 + (x : ℝ)) * (1 + (y : ℝ))) := by
    rw [div_sub_div _ _ hx1.ne' hy1.ne', abs_div, abs_of_pos (mul_pos hx1 hy1)]
    have hnum : 1 * (1 + (y : ℝ)) - (1 + (x : ℝ)) * 1 = -((x : ℝ) - (y : ℝ)) := by ring
    rw [hnum, abs_neg]
  rw [hdiff]
  have hsum : |(x : ℝ) - (y : ℝ)| ≤ (x : ℝ) + (y : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by nlinarith)

/-- `invAddOneMap` is a Rakotch contraction with control function `ratComparison`. -/
theorem isRakotchContractionWith_ratComparison_invAddOneMap :
    IsRakotchContractionWith ratComparison invAddOneMap :=
  ⟨isRakotchControl_ratComparison, dist_invAddOneMap_le⟩

/-- `invAddOneMap` is a Matkowski $\varphi$-contraction with comparison function `ratComparison`. -/
theorem isPhiContraction_ratComparison_invAddOneMap :
    IsPhiContraction ratComparison invAddOneMap :=
  ⟨isComparisonFunction_ratComparison, dist_invAddOneMap_le⟩

/-- `invAddOneMap` is a Rakotch contraction on $[0, \infty)$. -/
theorem isRakotchContraction_invAddOneMap : IsRakotchContraction invAddOneMap :=
  isRakotchContractionWith_ratComparison_invAddOneMap.isRakotchContraction

/-- `invAddOneMap` is a Matkowski contraction on $[0, \infty)$. -/
theorem isMatkowskiContraction_invAddOneMap : IsMatkowskiContraction invAddOneMap :=
  ⟨ratComparison, isPhiContraction_ratComparison_invAddOneMap⟩

/-- Rational comparison function $\varphi(t) = t^2 / (1 + t)$ for $t \ge 0$ (extended by $0$ on
$(-\infty, 0)$). -/
noncomputable def sqDivAddOnePhi (t : ℝ) : ℝ := if 0 ≤ t then t ^ 2 / (1 + t) else 0

/-- Unfolding identity for `sqDivAddOnePhi`. -/
lemma sqDivAddOnePhi_def : sqDivAddOnePhi = fun t : ℝ ↦ if 0 ≤ t then t ^ 2 / (1 + t) else 0 := by
  rfl

/-- Evaluation of `sqDivAddOnePhi` on $[0, \infty)$. -/
@[simp, grind =]
lemma sqDivAddOnePhi_of_nonneg {t : ℝ} (ht : 0 ≤ t) : sqDivAddOnePhi t = t ^ 2 / (1 + t) := by
  simp [sqDivAddOnePhi, ht]

/-- Evaluation of `sqDivAddOnePhi` on $(-\infty, 0)$. -/
@[simp, grind =]
lemma sqDivAddOnePhi_of_neg {t : ℝ} (ht : t < 0) : sqDivAddOnePhi t = 0 := by
  simp [sqDivAddOnePhi, not_le.mpr ht]

/-- `sqDivAddOnePhi` satisfies $\varphi(t) < t$ for every $t > 0$. -/
theorem sqDivAddOnePhi_lt_self {t : ℝ} (ht : 0 < t) : sqDivAddOnePhi t < t := by
  rw [sqDivAddOnePhi_of_nonneg ht.le, div_lt_iff₀ (by positivity)]
  nlinarith

/-- `sqDivAddOnePhi` is a Matkowski–Rus comparison function. -/
theorem isComparisonFunction_sqDivAddOnePhi : IsComparisonFunction sqDivAddOnePhi := by
  have hmaps : MapsTo sqDivAddOnePhi (Ici 0) (Ici 0) := fun t (ht : 0 ≤ t) ↦ by
    rw [mem_Ici, sqDivAddOnePhi_of_nonneg ht]; positivity
  have hmono : MonotoneOn sqDivAddOnePhi (Ici 0) := fun x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy ↦ by
    rw [sqDivAddOnePhi_of_nonneg hx, sqDivAddOnePhi_of_nonneg hy,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hdiff : y ^ 2 * (1 + x) - x ^ 2 * (1 + y) = (y - x) * (x + y + x * y) := by ring
    nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (by positivity : 0 ≤ x + y + x * y)]
  have hcont : ContinuousOn sqDivAddOnePhi (Ici 0) :=
    ((continuousOn_pow 2).div (continuousOn_const.add continuousOn_id)
      fun t (ht : 0 ≤ t) ↦ ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one ht)).congr
      fun t (ht : 0 ≤ t) ↦ sqDivAddOnePhi_of_nonneg ht
  exact isComparisonFunction_of_continuousOn_lt_self hmaps hmono hcont (by simp)
    fun _ ht ↦ sqDivAddOnePhi_lt_self ht

/-- The quotient $t \mapsto \mathrm{sqDivAddOnePhi}(t) / t = t / (1 + t)$ is strictly increasing on
$(0, \infty)$. -/
theorem strictMonoOn_sqDivAddOnePhi_div : StrictMonoOn (fun t ↦ sqDivAddOnePhi t / t) (Ioi 0) := by
  intro s (hs : 0 < s) t (ht : 0 < t) hst
  have h_eq : ∀ u > (0 : ℝ), sqDivAddOnePhi u / u = u / (1 + u) := fun u hu ↦ by
    rw [sqDivAddOnePhi_of_nonneg hu.le]; field_simp
  dsimp only
  rw [h_eq s hs, h_eq t ht, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- `sqDivAddOnePhi` is not a Rakotch control function because its slope $t \mapsto t / (1 + t)$ is
strictly increasing on $(0, \infty)$. -/
theorem not_isRakotchControl_sqDivAddOnePhi : ¬ IsRakotchControl sqDivAddOnePhi := fun h ↦
  (h.antitoneOn_div (show (0 : ℝ) < 1 by norm_num) (show (0 : ℝ) < 2 by norm_num)
    (by norm_num)).not_gt
    (strictMonoOn_sqDivAddOnePhi_div (show (0 : ℝ) < 1 by norm_num)
      (show (0 : ℝ) < 2 by norm_num) (by norm_num))

/-- The rational self-map $f(x) = x^2 / (1 + x)$ on $[0, \infty)$. -/
noncomputable def sqDivAddOneMap (x : Ici (0 : ℝ)) : Ici (0 : ℝ) :=
  ⟨(x : ℝ) ^ 2 / (1 + (x : ℝ)), by rw [mem_Ici]; have hx : (0 : ℝ) ≤ x := x.2; positivity⟩

/-- Unfolding identity for `sqDivAddOneMap`. -/
lemma sqDivAddOneMap_def (x : Ici (0 : ℝ)) :
    sqDivAddOneMap x =
      ⟨(x : ℝ) ^ 2 / (1 + (x : ℝ)),
        by rw [mem_Ici]; have hx : (0 : ℝ) ≤ x := x.2; positivity⟩ := by
  rfl

/-- Coercion of `sqDivAddOneMap x` to $\mathbb{R}$. -/
@[simp, norm_cast, grind =]
lemma coe_sqDivAddOneMap (x : Ici (0 : ℝ)) :
    (sqDivAddOneMap x : ℝ) = (x : ℝ) ^ 2 / (1 + (x : ℝ)) := by rfl

/-- Explicit witness at $x = 2, y = 1$ refuting $d(f(x), f(y)) \le \varphi(d(x, y))$ for
$f(x) = x^2 / (1 + x)$ and $\varphi(t) = t^2 / (1 + t)$ on $[0, \infty)$:
$d(f(2), f(1)) = 5 / 6 > 1 / 2 = \varphi(d(2, 1))$. -/
theorem sqDivAddOnePhi_lt_dist_sqDivAddOneMap_two_one :
    sqDivAddOnePhi (dist (⟨2, by norm_num⟩ : Ici (0 : ℝ)) ⟨1, by norm_num⟩) <
      dist (sqDivAddOneMap ⟨2, by norm_num⟩) (sqDivAddOneMap ⟨1, by norm_num⟩) := by
  norm_num [Subtype.dist_eq, Real.dist_eq, sqDivAddOnePhi, sqDivAddOneMap]

/-- `sqDivAddOneMap` is not a general $\varphi$-contraction for `sqDivAddOnePhi`. -/
theorem not_isGeneralPhiContraction_sqDivAddOnePhi_sqDivAddOneMap :
    ¬ IsGeneralPhiContraction sqDivAddOnePhi sqDivAddOneMap :=
  fun h ↦ (h.2 ⟨2, by norm_num⟩ ⟨1, by norm_num⟩).not_gt
    sqDivAddOnePhi_lt_dist_sqDivAddOneMap_two_one

/-- `sqDivAddOneMap` ($x \mapsto x^2 / (1 + x)$ on $[0, \infty)$) is not a Matkowski contraction
for any comparison function $\varphi$, since unit-distance pairs $(x + 1, x)$ have image distances
$1 - 1 / ((x + 1)(x + 2))$ arbitrarily close to $1$. -/
theorem not_isMatkowskiContraction_sqDivAddOneMap : ¬ IsMatkowskiContraction sqDivAddOneMap := by
  rintro ⟨φ, hφ_comp, hφ_dist⟩
  have hδ : 0 < 1 - φ 1 := sub_pos.mpr (hφ_comp.apply_lt_self zero_lt_one)
  let x : ℝ := 1 / (1 - φ 1)
  have hx : 0 ≤ x := by positivity
  let p : Ici (0 : ℝ) := ⟨x + 1, by rw [mem_Ici]; positivity⟩
  let q : Ici (0 : ℝ) := ⟨x, hx⟩
  have hpq_dist : dist p q = 1 := by simp [p, q, Subtype.dist_eq]
  have hbound := hpq_dist ▸ hφ_dist p q
  have h1 : 0 < 1 + x := by positivity
  have h2 : 0 < 2 + x := by positivity
  have hdiff : (sqDivAddOneMap p : ℝ) - (sqDivAddOneMap q : ℝ) = 1 - 1 / ((1 + x) * (2 + x)) := by
    simp only [p, q, coe_sqDivAddOneMap]
    have hden : 1 + (x + 1) = 2 + x := by ring
    rw [hden]; field_simp; ring
  have hpos_diff : 0 ≤ 1 - 1 / ((1 + x) * (2 + x)) := by
    have hdiv : 1 / ((1 + x) * (2 + x)) ≤ 1 :=
      (_root_.div_le_one (by positivity)).mpr (by nlinarith)
    linarith
  have himg : dist (sqDivAddOneMap p) (sqDivAddOneMap q) = 1 - 1 / ((1 + x) * (2 + x)) := by
    rw [Subtype.dist_eq, Real.dist_eq, hdiff, abs_of_nonneg hpos_diff]
  rw [himg] at hbound
  have hinv_lt : 1 / ((1 + x) * (2 + x)) < 1 - φ 1 := by
    rw [← one_div_one_div (1 - φ 1)]
    exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
  linarith

/-- Natural numbers equipped with the complete ultrametric $d(a, b) = 0$ for $a = b$ and
$d(a, b) = \max(a, b)$ for $a \ne b$, used to separate Matkowski contractions from Rakotch
contractions on complete metric spaces. -/
@[ext]
structure MaxUltrametricNat where
  /-- Underlying natural number coordinate. -/
  val : ℕ
  deriving DecidableEq

/-- `MaxUltrametricNat` is inhabited by $0$. -/
instance : Nonempty MaxUltrametricNat := ⟨⟨0⟩⟩

/-- Complete ultrametric space structure on `MaxUltrametricNat` with distance $\max(a, b)$ between
distinct points. -/
noncomputable instance : MetricSpace MaxUltrametricNat where
  dist a b := if a = b then 0 else (max a.val b.val : ℝ)
  dist_self _ := by simp
  dist_comm a b := by
    by_cases h : a = b
    · subst h; rfl
    · simp [h, Ne.symm h, max_comm]
  dist_triangle a b c := by
    by_cases hac : a = c
    · subst hac
      have h1 : 0 ≤ (if a = b then (0 : ℝ) else (max a.val b.val : ℝ)) := by
        split_ifs <;> positivity
      have h2 : 0 ≤ (if b = a then (0 : ℝ) else (max b.val a.val : ℝ)) := by
        split_ifs <;> positivity
      simpa using add_nonneg h1 h2
    · by_cases hab : a = b
      · subst hab; simp [hac]
      · by_cases hbc : b = c
        · subst hbc; simp [hab]
        · simp only [hac, hab, hbc, ↓reduceIte]
          exact_mod_cast (by omega : max a.val c.val ≤ max a.val b.val + max b.val c.val)
  eq_of_dist_eq_zero {a b} h := by
    by_contra hab
    simp only [hab, ↓reduceIte] at h
    have hval : a.val ≠ b.val := mt MaxUltrametricNat.ext hab
    have hpos : (1 : ℝ) ≤ (max a.val b.val : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ max a.val b.val)
    linarith

/-- Distance formula on `MaxUltrametricNat`. -/
lemma MaxUltrametricNat.dist_eq (a b : MaxUltrametricNat) :
    dist a b = if a = b then 0 else (max a.val b.val : ℝ) := by rfl

/-- Distinct points of `MaxUltrametricNat` lie at distance at least $1$, so every Cauchy sequence
is eventually constant and `MaxUltrametricNat` is complete. -/
instance : CompleteSpace MaxUltrametricNat := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu 1 zero_lt_one
  refine ⟨u N, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have hlt := hN n hn N le_rfl
  by_contra hne
  have hne' : u n ≠ u N := Ne.symm hne
  simp only [MaxUltrametricNat.dist_eq, hne', ↓reduceIte] at hlt
  have hval : (u n).val ≠ (u N).val := mt MaxUltrametricNat.ext hne'
  have hge1 : (1 : ℝ) ≤ max ((u n).val : ℝ) ((u N).val : ℝ) := by norm_cast; omega
  linarith

/-- Predecessor map $a \mapsto \max(a - 1, 0)$ on `MaxUltrametricNat`. -/
def predUltrametricMap (a : MaxUltrametricNat) : MaxUltrametricNat := ⟨a.val - 1⟩

/-- Unfolding identity for `predUltrametricMap`. -/
lemma predUltrametricMap_def (a : MaxUltrametricNat) : predUltrametricMap a = ⟨a.val - 1⟩ := by rfl

/-- Coordinate evaluation of `predUltrametricMap`. -/
@[simp, grind =]
lemma val_predUltrametricMap (a : MaxUltrametricNat) :
    (predUltrametricMap a).val = a.val - 1 := by rfl

/-- `predUltrametricMap` on `MaxUltrametricNat` is a Matkowski $\varphi$-contraction with
comparison function `piecewiseLinearComparison (1 / 2) (1 / 2)`. -/
theorem isPhiContraction_predUltrametricMap :
    IsPhiContraction (piecewiseLinearComparison (1 / 2) (1 / 2)) predUltrametricMap := by
  have hcomp : IsComparisonFunction (piecewiseLinearComparison (1 / 2) (1 / 2)) :=
    isComparisonFunction_piecewiseLinearComparison (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  refine ⟨hcomp, fun a b ↦ ?_⟩
  by_cases hpred : predUltrametricMap a = predUltrametricMap b
  · rw [hpred, dist_self]; exact hcomp.apply_nonneg dist_nonneg
  · have hab : a ≠ b := fun h ↦ hpred (congr_arg predUltrametricMap h)
    have hval : a.val - 1 ≠ b.val - 1 := fun h ↦ hpred (MaxUltrametricNat.ext h)
    have hdist_ab : dist a b = max (a.val : ℝ) (b.val : ℝ) := by
      simp [MaxUltrametricNat.dist_eq, hab]
    have hgt1 : 1 < dist a b := by rw [hdist_ab]; norm_cast; omega
    rw [piecewiseLinearComparison_of_gt_one hgt1, hdist_ab]
    simp only [MaxUltrametricNat.dist_eq, hpred, ↓reduceIte, val_predUltrametricMap]
    have hreal : max ((a.val - 1 : ℕ) : ℝ) ((b.val - 1 : ℕ) : ℝ) + 1 =
        max (a.val : ℝ) (b.val : ℝ) := by norm_cast; omega
    linarith

/-- `predUltrametricMap` is a Matkowski contraction on the complete metric space
`MaxUltrametricNat`. -/
theorem isMatkowskiContraction_predUltrametricMap : IsMatkowskiContraction predUltrametricMap :=
  ⟨piecewiseLinearComparison (1 / 2) (1 / 2), isPhiContraction_predUltrametricMap⟩

/-- `predUltrametricMap` is not a Rakotch contraction on `MaxUltrametricNat`, establishing strict
separation between Matkowski and Rakotch contractions on nonempty complete metric spaces. -/
theorem not_isRakotchContraction_predUltrametricMap :
    ¬ IsRakotchContraction predUltrametricMap := by
  rintro ⟨φ, hφ_ctrl, hφ_dist⟩
  have hgap : 0 < 1 - φ 2 / 2 := sub_pos.mpr (hφ_ctrl.div_lt_one two_pos)
  obtain ⟨N, hN⟩ := exists_nat_gt (max 2 (1 / (1 - φ 2 / 2)))
  have hN2_real : (2 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
  have hN2 : 2 < N := by exact_mod_cast hN2_real
  have hN_gt : 1 / (1 - φ 2 / 2) < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
  let a : MaxUltrametricNat := ⟨N⟩
  let b : MaxUltrametricNat := ⟨0⟩
  have hab : a ≠ b := fun h ↦ by
    have := congr_arg MaxUltrametricNat.val h; simp [a, b] at this; omega
  have hpred_ne : predUltrametricMap a ≠ predUltrametricMap b := fun h ↦ by
    have := congr_arg MaxUltrametricNat.val h; simp [a, b] at this; omega
  have hdist_ab : dist a b = (N : ℝ) := by simp [MaxUltrametricNat.dist_eq, hab, a, b]
  have hdist_pred : dist (predUltrametricMap a) (predUltrametricMap b) = (N : ℝ) - 1 := by
    simp only [MaxUltrametricNat.dist_eq, hpred_ne, ↓reduceIte, val_predUltrametricMap, a, b,
      Nat.zero_sub]
    have hreal : max ((N - 1 : ℕ) : ℝ) ((0 : ℕ) : ℝ) + 1 = (N : ℝ) := by norm_cast; omega
    linarith
  have hle_φ : (N : ℝ) - 1 ≤ φ N := by have h := hφ_dist a b; rwa [hdist_ab, hdist_pred] at h
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hanti : φ N / (N : ℝ) ≤ φ 2 / 2 :=
    hφ_ctrl.antitoneOn_div (show (2 : ℝ) ∈ Ioi 0 by norm_num) (mem_Ioi.mpr hN_pos) hN2_real.le
  have hdiv_le : ((N : ℝ) - 1) / (N : ℝ) ≤ φ 2 / 2 :=
    le_trans (div_le_div_of_nonneg_right hle_φ hN_pos.le) hanti
  have h_one_sub : 1 - 1 / (N : ℝ) = ((N : ℝ) - 1) / (N : ℝ) := by field_simp
  have hinv_lt : 1 / (N : ℝ) < 1 - φ 2 / 2 := by
    simpa only [one_div_one_div] using one_div_lt_one_div_of_lt (by positivity) hN_gt
  linarith

end ConcreteExamplesAndSeparation

/-! ### 5. Integral Jensen Inequalities on $[0, \infty)$ -/

section JensenInequality

open MeasureTheory Set

/-- **Jensen's Inequality (Convex Form on $[0, \infty)$)**: if $\varphi : \mathbb{R} \to
\mathbb{R}$ is convex on $[0, \infty)$, $\mu$ is a probability measure, and $f : \alpha \to
\mathbb{R}$ is a nonnegative $\mu$-integrable function such that $\varphi \circ f$ is
$\mu$-integrable, then $\varphi\bigl(\int f\, d\mu\bigr) \le \int \varphi(f(s))\, d\mu(s)$. -/
theorem jensen_integral_le_of_convexOn {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {φ : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici 0) φ)
    {f : α → ℝ} (hf_nonneg : ∀ s, 0 ≤ f s)
    (hf_int : Integrable f μ) (hφf_int : Integrable (fun s ↦ φ (f s)) μ) :
    φ (∫ s, f s ∂μ) ≤ ∫ s, φ (f s) ∂μ := by
  let m : ℝ := ∫ s, f s ∂μ
  have hm : 0 ≤ m := integral_nonneg hf_nonneg
  rcases eq_or_lt_of_le hm with hm0 | hm_pos
  · have hf0 : f =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hf_nonneg hf_int).mp hm0.symm
    have hφ0 : ∀ᵐ s ∂μ, φ (f s) = φ 0 := hf0.mono fun _ hs ↦ congrArg φ hs
    change φ m ≤ ∫ s, φ (f s) ∂μ
    rw [← hm0, integral_eq_const hφ0]
  · let S : Set ℝ := (fun z ↦ (φ z - φ m) / (z - m)) '' Ioi m
    have hS_ne : S.Nonempty := ⟨_, ⟨m + 1, lt_add_one m, rfl⟩⟩
    have hS_bdd : BddBelow S := by
      refine ⟨(φ m - φ 0) / (m - 0), ?_⟩
      rintro _ ⟨z, hz : m < z, rfl⟩
      exact hconv.slope_mono_adjacent (le_refl (0 : ℝ)) (lt_trans hm_pos hz).le hm_pos hz
    let c : ℝ := sInf S
    have hsupp : ∀ t : ℝ, 0 ≤ t → φ m + c * (t - m) ≤ φ t := fun t ht ↦ by
      rcases lt_trichotomy t m with htm | rfl | hmt
      · have hle_c : (φ m - φ t) / (m - t) ≤ c := by
          refine le_csInf hS_ne ?_
          rintro _ ⟨z, hz : m < z, rfl⟩
          exact hconv.slope_mono_adjacent ht (lt_trans hm_pos hz).le htm hz
        have hmul : φ m - φ t ≤ c * (m - t) := (div_le_iff₀ (sub_pos.mpr htm)).mp hle_c
        linarith
      · simp
      · have hc_le : c ≤ (φ t - φ m) / (t - m) := csInf_le hS_bdd ⟨t, hmt, rfl⟩
        have hmul : c * (t - m) ≤ φ t - φ m := (le_div_iff₀ (sub_pos.mpr hmt)).mp hc_le
        linarith
    have hsub_int : Integrable (fun s ↦ f s - m) μ := hf_int.sub (integrable_const m)
    let g : α → ℝ := fun s ↦ φ m + c * (f s - m)
    have hg_int : Integrable g μ := (integrable_const (φ m)).add (hsub_int.const_mul c)
    have h_int_le : (∫ s, g s ∂μ) ≤ ∫ s, φ (f s) ∂μ :=
      integral_mono hg_int hφf_int fun s ↦ hsupp (f s) (hf_nonneg s)
    have h_int_g : (∫ s, g s ∂μ) = φ m := by
      simp only [g]
      rw [integral_add (integrable_const (φ m)) (hsub_int.const_mul c),
        integral_const_mul, integral_sub hf_int (integrable_const m), integral_const,
        integral_const]
      simp [m]
    exact h_int_g ▸ h_int_le

/-- **Jensen's Inequality (Concave Form on $[0, \infty)$)**: if $\varphi : \mathbb{R} \to
\mathbb{R}$ is concave on $[0, \infty)$, $\mu$ is a probability measure, and $f : \alpha \to
\mathbb{R}$ is a nonnegative $\mu$-integrable function such that $\varphi \circ f$ is
$\mu$-integrable, then $\int \varphi(f(s))\, d\mu(s) \le \varphi\bigl(\int f\, d\mu\bigr)$. -/
theorem integral_le_jensen_of_concaveOn {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {φ : ℝ → ℝ} (hconc : ConcaveOn ℝ (Ici 0) φ)
    {f : α → ℝ} (hf_nonneg : ∀ s, 0 ≤ f s)
    (hf_int : Integrable f μ) (hφf_int : Integrable (fun s ↦ φ (f s)) μ) :
    (∫ s, φ (f s) ∂μ) ≤ φ (∫ s, f s ∂μ) := by
  have h := jensen_integral_le_of_convexOn hconc.neg hf_nonneg hf_int hφf_int.neg
  simp only [Pi.neg_apply, integral_neg] at h
  linarith

/-- For any continuous concave Rakotch envelope $\Phi : \mathbb{R} \to \mathbb{R}$ mapping
$[0, \infty)$ into $[0, \infty)$ with $\Phi(t) < t$ for $t > 0$, and any probability measure $\mu$
and nonnegative $\mu$-integrable function $f$, the composition $s \mapsto \Phi(f(s))$ is
automatically $\mu$-integrable and satisfies
$\int \Phi(f(s))\, d\mu(s) \le \Phi\bigl(\int f(s)\, d\mu(s)\bigr)$. -/
theorem integral_comp_le_of_concave_rakotch {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {Φ : ℝ → ℝ} (hcont : Continuous Φ)
    (hmaps : MapsTo Φ (Ici 0) (Ici 0)) (hconc : ConcaveOn ℝ (Ici 0) Φ)
    (hlt : ∀ t > 0, Φ t < t) {f : α → ℝ} (hf_nonneg : ∀ s, 0 ≤ f s)
    (hf_int : Integrable f μ) :
    Integrable (fun s ↦ Φ (f s)) μ ∧ (∫ s, Φ (f s) ∂μ) ≤ Φ (∫ s, f s ∂μ) := by
  have hΦ0 : Φ 0 = 0 := map_zero_of_concaveOn_lt_self hmaps hconc hlt
  have hΦf_int : Integrable (fun s ↦ Φ (f s)) μ := by
    refine hf_int.mono' (hcont.comp_aestronglyMeasurable hf_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hmaps (hf_nonneg s))]
    rcases eq_or_lt_of_le (hf_nonneg s) with hzero | hpos
    · simp [← hzero, hΦ0]
    · exact (hlt (f s) hpos).le
  exact ⟨hΦf_int, integral_le_jensen_of_concaveOn hconc hf_nonneg hf_int hΦf_int⟩

end JensenInequality

/-! ### 6. Strobin's Attractor Theorem for Matkowski Iterated Function Systems -/

section MatkowskiAttractorTheorem

open Set Filter TopologicalSpace

/-- The Hutchinson union operator $\mathcal{W}(A) = \bigcup_{i \in \iota} \omega_i(A)$ on
`TopologicalSpace.NonemptyCompacts Y` associated with a finite nonempty family of continuous
self-maps $\omega : \iota \to Y \to Y$. -/
noncomputable def matkowskiHutchinsonOp {ι Y : Type*} [MetricSpace Y] [Finite ι] [Nonempty ι]
    (ω : ι → Y → Y) (hcont : ∀ i, Continuous (ω i)) :
    NonemptyCompacts Y → NonemptyCompacts Y :=
  Dynamics.hutchinsonOp ω hcont

/-- Unfolding identity for `matkowskiHutchinsonOp`. -/
lemma matkowskiHutchinsonOp_def {ι Y : Type*} [MetricSpace Y] [Finite ι] [Nonempty ι]
    (ω : ι → Y → Y) (hcont : ∀ i, Continuous (ω i)) :
    matkowskiHutchinsonOp ω hcont = Dynamics.hutchinsonOp ω hcont := by rfl

/-- Coercing `matkowskiHutchinsonOp ω hcont A` to `Set Y` gives $\bigcup_{i \in \iota} \omega_i(A)$.
-/
@[simp, norm_cast, grind =]
lemma coe_matkowskiHutchinsonOp {ι Y : Type*} [MetricSpace Y] [Finite ι] [Nonempty ι]
    (ω : ι → Y → Y) (hcont : ∀ i, Continuous (ω i)) (A : NonemptyCompacts Y) :
    (matkowskiHutchinsonOp ω hcont A : Set Y) = ⋃ i, ω i '' (A : Set Y) := by rfl

/-- Pointwise supremum of a finite nonempty family of Matkowski–Rus comparison functions is again a
Matkowski–Rus comparison function. -/
theorem isComparisonFunction_sup'_of_finite {ι : Type*} [Fintype ι] [Nonempty ι]
    {φ : ι → ℝ → ℝ} (hφ : ∀ i, IsComparisonFunction (φ i)) :
    IsComparisonFunction (fun t ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ φ i t)) := by
  let Φ : ℝ → ℝ := fun t ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ φ i t)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hmaps : MapsTo Φ (Ici 0) (Ici 0) := fun t (ht : 0 ≤ t) ↦
    le_trans ((hφ i₀).apply_nonneg ht)
      (Finset.le_sup' (f := fun i ↦ φ i t) (Finset.mem_univ i₀))
  have hmono : MonotoneOn Φ (Ici 0) := fun x hx y hy hxy ↦
    Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦
      le_trans ((hφ i).monotoneOn hx hy hxy)
        (Finset.le_sup' (f := fun j ↦ φ j y) (Finset.mem_univ i))
  refine ⟨hmaps, hmono, fun t ht ↦ ?_⟩
  let u : ℕ → ℝ := fun n ↦ (Φ^[n]) t
  have hu_nn : ∀ n, 0 ≤ u n := fun n ↦ (hmaps.iterate n) ht.le
  have hu_anti : Antitone u := antitone_nat_of_succ_le fun n ↦ by
    simp only [u, Function.iterate_succ_apply']
    exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ (hφ i).apply_le_self (hu_nn n)
  have hbdd : BddBelow (range u) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hu_nn n⟩
  have htend : Tendsto u atTop (nhds (⨅ n, u n)) := tendsto_atTop_ciInf hu_anti hbdd
  have hL_nn : 0 ≤ ⨅ n, u n := le_ciInf hu_nn
  have hex_step : ∀ n : ℕ, ∃ i : ι, u (n + 1) = φ i (u n) := fun n ↦ by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ φ i (u n))
    refine ⟨i, ?_⟩
    simpa only [u, Function.iterate_succ_apply'] using hi
  choose idx hidx using hex_step
  have hex_inf : ∃ i : ι, ∀ m : ℕ, ∃ n ≥ m, idx n = i := by
    by_contra! hfin
    choose M hM using hfin
    let N := Finset.univ.sup M
    exact hM (idx N) N (Finset.le_sup (Finset.mem_univ (idx N))) rfl
  obtain ⟨i_star, hi_star⟩ := hex_inf
  have hdom : ∀ k : ℕ, ∃ m : ℕ, u m ≤ ((φ i_star)^[k]) t := fun k ↦ by
    induction k with
    | zero => exact ⟨0, le_rfl⟩
    | succ k ih =>
      obtain ⟨m, hm⟩ := ih
      obtain ⟨n, hnm, hn_eq⟩ := hi_star m
      refine ⟨n + 1, ?_⟩
      rw [hidx n, hn_eq, Function.iterate_succ_apply']
      exact (hφ i_star).monotoneOn (hu_nn n) ((hφ i_star).iterate_nonneg k ht.le)
        (le_trans (hu_anti hnm) hm)
  have hL_le : ∀ k : ℕ, (⨅ n, u n) ≤ ((φ i_star)^[k]) t := fun k ↦ by
    obtain ⟨m, hm⟩ := hdom k
    exact le_trans (ciInf_le hbdd m) hm
  have hL_nonpos : (⨅ n, u n) ≤ 0 :=
    ge_of_tendsto ((hφ i_star).tendsto_iterate_of_pos ht) (Eventually.of_forall hL_le)
  exact le_antisymm hL_nonpos hL_nn ▸ htend

/-- If every branch $\omega_i$ of a finite nonempty IFS on a metric space $Y$ is a Matkowski
$\Phi$-contraction for a common comparison function $\Phi$, then `matkowskiHutchinsonOp` is a
Matkowski $\Phi$-contraction on `NonemptyCompacts Y` with respect to the Hausdorff metric. -/
theorem isPhiContraction_matkowskiHutchinsonOp_of_common {ι Y : Type*} [MetricSpace Y]
    [Finite ι] [Nonempty ι] {Φ : ℝ → ℝ} {ω : ι → Y → Y}
    (hΦ : IsComparisonFunction Φ) (hω : ∀ i, IsPhiContraction Φ (ω i)) :
    IsPhiContraction Φ (matkowskiHutchinsonOp ω (fun i ↦ (hω i).continuous)) := by
  refine ⟨hΦ, fun A B ↦ ?_⟩
  have haux : ∀ P Q : NonemptyCompacts Y,
      ∀ p ∈ (matkowskiHutchinsonOp ω (fun i ↦ (hω i).continuous) P : Set Y),
      ∃ q ∈ (matkowskiHutchinsonOp ω (fun i ↦ (hω i).continuous) Q : Set Y),
        dist p q ≤ Φ (dist P Q) := by
    intro P Q p hp
    rw [coe_matkowskiHutchinsonOp, mem_iUnion] at hp
    obtain ⟨i, a, ha, rfl⟩ := hp
    obtain ⟨b, hb, h_inf⟩ := Q.isCompact.exists_infDist_eq_dist Q.nonempty a
    have hab_le : dist a b ≤ dist P Q := by
      rw [← h_inf, TopologicalSpace.NonemptyCompacts.dist_eq]
      exact Metric.infDist_le_hausdorffDist_of_mem ha (edist_ne_top P Q)
    refine ⟨ω i b, mem_iUnion.mpr ⟨i, b, hb, rfl⟩, ?_⟩
    exact le_trans ((hω i).dist_le a b) (hΦ.monotoneOn dist_nonneg dist_nonneg hab_le)
  rw [TopologicalSpace.NonemptyCompacts.dist_eq]
  refine Metric.hausdorffDist_le_of_mem_dist (hΦ.apply_nonneg dist_nonneg) (haux A B) fun q hq ↦ ?_
  obtain ⟨p, hp, hpq⟩ := haux B A q hq
  exact ⟨p, hp, dist_comm B A ▸ hpq⟩

/-- For any finite nonempty family $\omega : \iota \to Y \to Y$ of Matkowski contractions on a
metric space $Y$, there exists a comparison function $\Phi$ such that `matkowskiHutchinsonOp` is a
Matkowski $\Phi$-contraction on `NonemptyCompacts Y`. -/
theorem exists_isPhiContraction_matkowskiHutchinsonOp {ι Y : Type*} [MetricSpace Y]
    [Finite ι] [Nonempty ι] {ω : ι → Y → Y} (hω : ∀ i, IsMatkowskiContraction (ω i)) :
    ∃ Φ : ℝ → ℝ, IsPhiContraction Φ
      (matkowskiHutchinsonOp ω (fun i ↦ (hω i).continuous)) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hω' : ∀ i, ∃ φ, IsPhiContraction φ (ω i) := hω
  choose φ hφ using hω'
  let Φ : ℝ → ℝ := fun t ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ φ i t)
  have hΦ : IsComparisonFunction Φ := isComparisonFunction_sup'_of_finite fun i ↦ (hφ i).1
  have hωΦ : ∀ i, IsPhiContraction Φ (ω i) := fun i ↦
    ⟨hΦ, fun x y ↦ le_trans ((hφ i).2 x y)
      (Finset.le_sup' (f := fun j ↦ φ j (dist x y)) (Finset.mem_univ i))⟩
  exact ⟨Φ, isPhiContraction_matkowskiHutchinsonOp_of_common hΦ hωΦ⟩

/-- **Strobin's Matkowski IFS Attractor Theorem**: for any finite nonempty family
$\omega : \iota \to Y \to Y$ of Matkowski contractions on a nonempty complete metric space $Y$,
there exists a unique nonempty compact subset $G \in \mathcal{K}(Y)$ satisfying
$G = \bigcup_{i \in \iota} \omega_i(G)$. -/
theorem existsUnique_attractor_of_isMatkowskiContraction {ι Y : Type*} [MetricSpace Y]
    [CompleteSpace Y] [Nonempty Y] [Finite ι] [Nonempty ι] {ω : ι → Y → Y}
    (hω : ∀ i, IsMatkowskiContraction (ω i)) :
    ∃! G : NonemptyCompacts Y, (G : Set Y) = ⋃ i, ω i '' (G : Set Y) := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  let _ : Nonempty (NonemptyCompacts Y) := ⟨{y₀}⟩
  obtain ⟨Φ, hΦ_op⟩ := exists_isPhiContraction_matkowskiHutchinsonOp hω
  obtain ⟨G, hG_fp, hG_uniq⟩ := hΦ_op.existsUnique_fixedPt
  refine ⟨G, (congr_arg SetLike.coe hG_fp).symm, fun H hH ↦
    hG_uniq H (NonemptyCompacts.ext hH.symm)⟩

/-- The unique nonempty compact attractor $G \in \mathcal{K}(Y)$ of a finite nonempty Matkowski
iterated function system $\omega : \iota \to Y \to Y$ on a nonempty complete metric space $Y$. -/
noncomputable def matkowskiAttractor {ι Y : Type*} [MetricSpace Y] [CompleteSpace Y] [Nonempty Y]
    [Finite ι] [Nonempty ι] {ω : ι → Y → Y} (hω : ∀ i, IsMatkowskiContraction (ω i)) :
    NonemptyCompacts Y :=
  (existsUnique_attractor_of_isMatkowskiContraction hω).choose

/-- Unfolding identity for `matkowskiAttractor`. -/
lemma matkowskiAttractor_def {ι Y : Type*} [MetricSpace Y] [CompleteSpace Y] [Nonempty Y]
    [Finite ι] [Nonempty ι] {ω : ι → Y → Y} (hω : ∀ i, IsMatkowskiContraction (ω i)) :
    matkowskiAttractor hω = (existsUnique_attractor_of_isMatkowskiContraction hω).choose := by rfl

/-- Set-level self-covering identity $G = \bigcup_{i \in \iota} \omega_i(G)$ for
`matkowskiAttractor`. -/
theorem coe_matkowskiAttractor_eq_iUnion {ι Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    [Nonempty Y] [Finite ι] [Nonempty ι] {ω : ι → Y → Y}
    (hω : ∀ i, IsMatkowskiContraction (ω i)) :
    (matkowskiAttractor hω : Set Y) = ⋃ i, ω i '' (matkowskiAttractor hω : Set Y) :=
  (existsUnique_attractor_of_isMatkowskiContraction hω).choose_spec.1

/-- Uniqueness characterization of `matkowskiAttractor`: any nonempty compact set $G$ satisfying
$G = \bigcup_{i \in \iota} \omega_i(G)$ equals `matkowskiAttractor hω`. -/
theorem eq_matkowskiAttractor_of_eq_iUnion {ι Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    [Nonempty Y] [Finite ι] [Nonempty ι] {ω : ι → Y → Y}
    (hω : ∀ i, IsMatkowskiContraction (ω i)) {G : NonemptyCompacts Y}
    (hG : (G : Set Y) = ⋃ i, ω i '' (G : Set Y)) :
    G = matkowskiAttractor hω :=
  (existsUnique_attractor_of_isMatkowskiContraction hω).choose_spec.2 G hG

/-- `matkowskiAttractor hω` is a fixed point of `matkowskiHutchinsonOp`. -/
@[simp, grind =]
theorem matkowskiHutchinsonOp_matkowskiAttractor {ι Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    [Nonempty Y] [Finite ι] [Nonempty ι] {ω : ι → Y → Y}
    (hω : ∀ i, IsMatkowskiContraction (ω i)) :
    matkowskiHutchinsonOp ω (fun i ↦ (hω i).continuous) (matkowskiAttractor hω) =
      matkowskiAttractor hω :=
  NonemptyCompacts.ext (coe_matkowskiAttractor_eq_iUnion hω).symm

/-- Global Hausdorff convergence of Hutchinson iterates: for every initial nonempty compact set
$A \in \mathcal{K}(Y)$, the iterates $\mathcal{W}^{[n]}(A)$ converge to `matkowskiAttractor hω` in
`NonemptyCompacts Y`. -/
theorem tendsto_iterate_matkowskiHutchinsonOp {ι Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    [Nonempty Y] [Finite ι] [Nonempty ι] {ω : ι → Y → Y}
    (hω : ∀ i, IsMatkowskiContraction (ω i)) (A : NonemptyCompacts Y) :
    Tendsto (fun n ↦ (matkowskiHutchinsonOp ω (fun i ↦ (hω i).continuous))^[n] A)
      atTop (nhds (matkowskiAttractor hω)) := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  let _ : Nonempty (NonemptyCompacts Y) := ⟨{y₀}⟩
  obtain ⟨Φ, hΦ_op⟩ := exists_isPhiContraction_matkowskiHutchinsonOp hω
  have h_eq : matkowskiAttractor hω = hΦ_op.fixedPoint :=
    hΦ_op.eq_fixedPoint_of_isFixedPt (matkowskiHutchinsonOp_matkowskiAttractor hω)
  exact h_eq ▸ hΦ_op.tendsto_iterate A

/-- Explicit Hausdorff-metric convergence
$\lim_{n \to \infty} d_{\mathrm{H}}(\mathcal{W}^{[n]}(A), G) = 0$ for every initial nonempty
compact set $A \in \mathcal{K}(Y)$. -/
theorem tendsto_hausdorffDist_iterate_matkowskiHutchinsonOp {ι Y : Type*} [MetricSpace Y]
    [CompleteSpace Y] [Nonempty Y] [Finite ι] [Nonempty ι] {ω : ι → Y → Y}
    (hω : ∀ i, IsMatkowskiContraction (ω i)) (A : NonemptyCompacts Y) :
    Tendsto (fun n ↦ Metric.hausdorffDist
      (((matkowskiHutchinsonOp ω (fun i ↦ (hω i).continuous))^[n] A : NonemptyCompacts Y) : Set Y)
      (matkowskiAttractor hω : Set Y)) atTop (nhds 0) :=
  tendsto_iff_dist_tendsto_zero.mp (tendsto_iterate_matkowskiHutchinsonOp hω A)

/-- Existence and uniqueness of the nonempty compact attractor for a finite nonempty family of
Rakotch contractions on a nonempty complete metric space. -/
theorem existsUnique_attractor_of_isRakotchContraction {ι Y : Type*} [MetricSpace Y]
    [CompleteSpace Y] [Nonempty Y] [Finite ι] [Nonempty ι] {ω : ι → Y → Y}
    (hω : ∀ i, IsRakotchContraction (ω i)) :
    ∃! G : NonemptyCompacts Y, (G : Set Y) = ⋃ i, ω i '' (G : Set Y) :=
  existsUnique_attractor_of_isMatkowskiContraction fun i ↦ (hω i).isMatkowskiContraction

end MatkowskiAttractorTheorem

end Papers.arxiv_2608_17991
