module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Rubén Aylwin and José Pinto,
"A Multilevel Interacting Particle System Method for the estimation of Failure Probabilities",
arXiv:2608.27275 (v1), https://arxiv.org/abs/2608.27275.
Original paper copyright (c) 2026 Rubén Aylwin and José Pinto, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Parametric Operator Equations, Failure Indicators, and Multilevel Regularity

This module formalizes the continuous parametric problem, failure probability representation,
Bochner square-integrability, multilevel discrete approximation assumptions, and threshold
probability regularity from Rubén Aylwin and José Pinto, *A Multilevel Interacting Particle System
Method for the estimation of Failure Probabilities* (`arXiv:2608.27275v1`, Sections 1.2, 2.1, 2.2,
and Assumption 5 of Section 3.1):

1. **Parametric operator equations and solution maps**: unique solvability of a parametric operator
   equation $\mathcal{N} : \mathcal{P} \times \mathcal{H} \to \mathcal{M}'$ valued in the continuous
   dual `StrongDual ℝ M` (`IsUniquelySolvableOperatorEq`), its canonical solution
   map $u : \mathcal{P} \to \mathcal{H}$ (`operatorSolutionMap`), and its
   existence-and-uniqueness characterization (`operatorSolutionMap_spec`,
   `eq_operatorSolutionMap_of_eq_zero`,
   `operatorSolutionMap_unique`).
2. **Failure regions, quantities of interest, and failure indicators**: the sublevel failure set
   $\mathcal{O} = \{v \in \mathcal{H} \mid g(v) < 0\}$ (`failureOpenSet`), the
   composite quantity of interest $\mathcal{G} = g \circ u$ (`compositeQoI`), and
   the failure indicator $\mathbb{H}_{\mathcal{G}} = \mathbf{1}_{(-\infty, 0)} \circ \mathcal{G}$
   (`failureIndicator`), together with algebraic sign and $L^p$ properties and
   integral identities expressing $\mu(\{y \mid u(y) \in \mathcal{O}\})$ and
   $\mu(\{y \mid \mathcal{G}(y) < 0\})$.
3. **Bochner $L^2$ integrability of bounded parametric solutions**: uniform norm bounds on a
   measurable map $u : \mathcal{P} \to \mathcal{H}$ into a separable real Hilbert space and linear
   growth bounds $|g(v)| \le C_g \|v\|$ on a continuous functional $g : \mathcal{H} \to \mathbb{R}$
   imply $u \in L^2(\mathcal{P}, \mu; \mathcal{H})$ and
   $g \circ u \in L^2(\mathcal{P}, \mu; \mathbb{R})$
   (`memLp_solution_and_compositeQoI`,
   `memLp_operatorSolutionMap_and_compositeQoI`).
4. **Multilevel discretization and threshold regularity**: dense finite-dimensional subspace
   hierarchies $\{\mathcal{H}_\ell\}_{\ell \in \mathbb{N}}$
   (`IsDenseFiniteDimHierarchy`), level-$\ell$ discrete solution maps
   (`IsLevelDiscreteSolution`), geometric QoI approximation rates and level work
   bounds (`HasQoIApproxRate`, `HasLevelWorkBound`,
   `HasMultilevelApproxAndWork`), and linear probability decay near the critical
   threshold (`HasThresholdRegularity`) with its closed-band decay consequence
   (`measureReal_abs_le_of_hasThresholdRegularity`).

## Main declarations

- `IsUniquelySolvableOperatorEq`,
  `isUniquelySolvableOperatorEq_iff`,
  `operatorSolutionMap`,
  `operatorSolutionMap_spec`,
  `eq_operatorSolutionMap_of_eq_zero`,
  `operatorSolutionMap_unique`
- `failureOpenSet`, `failureOpenSet_def`,
  `mem_failureOpenSet`, `isOpen_failureOpenSet`,
  `compositeQoI`, `compositeQoI_def`,
  `compositeQoI_apply`, `measurable_compositeQoI`,
  `continuous_compositeQoI`
- `failureIndicator`, `failureIndicator_def`,
  `failureIndicator_eq_ite`, `failureIndicator_of_lt`,
  `failureIndicator_of_nonneg`, `failureIndicator_nonneg`,
  `failureIndicator_le_one`, `abs_failureIndicator_le_one`,
  `sq_failureIndicator`, `sq_failureIndicator_sub_eq_abs`,
  `abs_failureIndicator_sub_le_one`,
  `failureIndicator_sub_eq_zero_of_same_sign`,
  `abs_le_of_failureIndicator_ne`,
  `measurable_failureIndicator`, `memLp_failureIndicator`,
  `integrable_failureIndicator`,
  `failureIndicator_compositeQoI_eq`
- `measureReal_preimage_failureOpenSet_eq_integral`,
  `measureReal_lt_zero_eq_integral_failureIndicator`,
  `measureReal_preimage_failureOpenSet_eq_compositeQoI`
- `abs_compositeQoI_le`,
  `memLp_solution_and_compositeQoI`,
  `memLp_operatorSolutionMap_and_compositeQoI`
- `IsDenseFiniteDimHierarchy`,
  `isDenseFiniteDimHierarchy_iff`,
  `IsLevelDiscreteSolution`,
  `isLevelDiscreteSolution_iff`,
  `HasQoIApproxRate`, `hasQoIApproxRate_iff`,
  `tendsto_of_hasQoIApproxRate`,
  `HasLevelWorkBound`, `hasLevelWorkBound_iff`,
  `HasMultilevelApproxAndWork`,
  `hasMultilevelApproxAndWork_iff`,
  `HasThresholdRegularity`, `hasThresholdRegularity_iff`,
  `measureReal_abs_le_of_hasThresholdRegularity`

## Source correspondence

- `article_arx.tex` (`arXiv:2608.27275v1`, Section 2.1, Section 2.2, Section 3.1):
  - Eq. (1), Eq. (2), Eq. (3):
    `IsUniquelySolvableOperatorEq`, `operatorSolutionMap`,
    `operatorSolutionMap_spec`,
    `eq_operatorSolutionMap_of_eq_zero`,
    `operatorSolutionMap_unique`.
  - Eq. (5), Eq. (6), Eq. (9), Eq. (11), Eq. (12):
    `failureOpenSet`, `isOpen_failureOpenSet`,
    `compositeQoI`, `failureIndicator`,
    `failureIndicator_compositeQoI_eq`,
    `measureReal_preimage_failureOpenSet_eq_integral`,
    `measureReal_lt_zero_eq_integral_failureIndicator`,
    `measureReal_preimage_failureOpenSet_eq_compositeQoI`.
  - Eqs. (5), (9), and Proposition 1 (lines 233--246):
    `abs_compositeQoI_le`,
    `memLp_solution_and_compositeQoI`,
    `memLp_operatorSolutionMap_and_compositeQoI`.
- `article_arx.tex`:
  - Eq. (13), Eq. (14):
    `IsDenseFiniteDimHierarchy`, `IsLevelDiscreteSolution`.
  - Assumption 2 (lines 270--280):
    `HasQoIApproxRate`, `tendsto_of_hasQoIApproxRate`,
    `HasLevelWorkBound`, `HasMultilevelApproxAndWork`.
- `article_arx.tex`:
  - Assumption 5 (Eq. (17), lines 325--333):
    `HasThresholdRegularity`,
    `measureReal_abs_le_of_hasThresholdRegularity`.

## Formalization Notes

None.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Papers.arxiv_2608_27275

open ProbabilityTheory

/-! ### Parametric operator equation and canonical solution map -/

section OperatorEquation

/-- Unique solvability of a parametric operator equation
$\mathcal{N} : \mathcal{P} \times \mathcal{H} \to \mathcal{M}'$: for every parameter
$y \in \mathcal{P}$, there exists a unique state $v \in \mathcal{H}$ such that
$\mathcal{N}(y, v) = 0$ in the continuous dual `StrongDual ℝ M`. -/
def IsUniquelySolvableOperatorEq {P H M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    (op : P → H → StrongDual ℝ M) : Prop :=
  ∀ y : P, ∃! v : H, op y v = 0

/-- Definitional characterization of `IsUniquelySolvableOperatorEq`. -/
@[simp, grind =]
lemma isUniquelySolvableOperatorEq_iff {P H M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {op : P → H → StrongDual ℝ M} :
    IsUniquelySolvableOperatorEq op ↔ ∀ y : P, ∃! v : H, op y v = 0 :=
  Iff.rfl

/-- Canonical solution map $u : \mathcal{P} \to \mathcal{H}$ associated with a uniquely solvable
parametric operator equation $\mathcal{N}(y, v) = 0$. -/
noncomputable def operatorSolutionMap {P H M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {op : P → H → StrongDual ℝ M} (hop : IsUniquelySolvableOperatorEq op) (y : P) : H :=
  (hop y).choose

/-- For every parameter $y \in \mathcal{P}$, `operatorSolutionMap hop y` solves the operator
equation `op y v = 0`. -/
theorem operatorSolutionMap_spec {P H M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {op : P → H → StrongDual ℝ M} (hop : IsUniquelySolvableOperatorEq op) (y : P) :
    op y (operatorSolutionMap hop y) = 0 :=
  (hop y).choose_spec.1

/-- Any state $v \in \mathcal{H}$ solving `op y v = 0` equals `operatorSolutionMap hop y`. -/
theorem eq_operatorSolutionMap_of_eq_zero {P H M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {op : P → H → StrongDual ℝ M} (hop : IsUniquelySolvableOperatorEq op) {y : P} {v : H}
    (hv : op y v = 0) : v = operatorSolutionMap hop y :=
  (hop y).choose_spec.2 v hv

/-- A state $v \in \mathcal{H}$ solves `op y v = 0` if and only if
`v = operatorSolutionMap hop y`. -/
theorem operatorSolutionMap_unique {P H M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {op : P → H → StrongDual ℝ M} (hop : IsUniquelySolvableOperatorEq op) {y : P} {v : H} :
    op y v = 0 ↔ v = operatorSolutionMap hop y :=
  ⟨eq_operatorSolutionMap_of_eq_zero hop, fun hv ↦ hv ▸ operatorSolutionMap_spec hop y⟩

end OperatorEquation

/-! ### Failure region, composite QoI, and failure indicator -/

section FailureIndicator

/-- Sublevel failure set $\mathcal{O} = \{v \in \mathcal{H} \mid g(v) < 0\}$ associated with a
real-valued functional $g : \mathcal{H} \to \mathbb{R}$. -/
def failureOpenSet {H : Type*} (g : H → ℝ) : Set H :=
  {v : H | g v < 0}

/-- Set-builder unfolding formula for `failureOpenSet`. -/
lemma failureOpenSet_def {H : Type*} (g : H → ℝ) :
    failureOpenSet g = {v : H | g v < 0} := by
  rfl

/-- Membership characterization for `failureOpenSet`. -/
@[simp, grind =]
lemma mem_failureOpenSet {H : Type*} {g : H → ℝ} {v : H} :
    v ∈ failureOpenSet g ↔ g v < 0 :=
  Iff.rfl

/-- If $g : \mathcal{H} \to \mathbb{R}$ is continuous, then `failureOpenSet g` is an open subset
of $\mathcal{H}$. -/
theorem isOpen_failureOpenSet {H : Type*} [TopologicalSpace H] {g : H → ℝ} (hg : Continuous g) :
    IsOpen (failureOpenSet g) :=
  isOpen_lt hg continuous_const

/-- Composite quantity of interest $\mathcal{G} = g \circ u : \mathcal{P} \to \mathbb{R}$ obtained
by evaluating a functional $g : \mathcal{H} \to \mathbb{R}$ along a state map
$u : \mathcal{P} \to \mathcal{H}$. -/
def compositeQoI {P H : Type*} (g : H → ℝ) (u : P → H) (y : P) : ℝ :=
  g (u y)

/-- Function-level composition identity for `compositeQoI`. -/
lemma compositeQoI_def {P H : Type*} (g : H → ℝ) (u : P → H) :
    compositeQoI g u = g ∘ u := by
  rfl

/-- Pointwise evaluation formula for `compositeQoI`. -/
@[simp, grind =]
lemma compositeQoI_apply {P H : Type*} (g : H → ℝ) (u : P → H) (y : P) :
    compositeQoI g u y = g (u y) := by
  rfl

/-- Measurability of `compositeQoI g u` for continuous $g$ and measurable $u$. -/
lemma measurable_compositeQoI {P H : Type*} [MeasurableSpace P] [TopologicalSpace H]
    [MeasurableSpace H] [OpensMeasurableSpace H] {g : H → ℝ} (hg : Continuous g)
    {u : P → H} (hu : Measurable u) :
    Measurable (compositeQoI g u) :=
  hg.measurable.comp hu

/-- Continuity of `compositeQoI g u` for continuous $g$ and continuous $u$. -/
lemma continuous_compositeQoI {P H : Type*} [TopologicalSpace P] [TopologicalSpace H]
    {g : H → ℝ} (hg : Continuous g) {u : P → H} (hu : Continuous u) :
    Continuous (compositeQoI g u) :=
  hg.comp hu

/-- Failure indicator $\mathbb{H}_G(y) = \mathbf{1}_{\{z \mid G(z) < 0\}}(y)$ taking value $1$ when
$G(y) < 0$ and $0$ when $0 \le G(y)$. -/
noncomputable def failureIndicator {P : Type*} (G : P → ℝ) (y : P) : ℝ :=
  {z : P | G z < 0}.indicator 1 y

/-- Function-level indicator representation of `failureIndicator`. -/
lemma failureIndicator_def {P : Type*} (G : P → ℝ) :
    failureIndicator G = {z : P | G z < 0}.indicator 1 := by
  rfl

/-- Conditional `if`-`then`-`else` representation of `failureIndicator`. -/
lemma failureIndicator_eq_ite {P : Type*} (G : P → ℝ) (y : P) :
    failureIndicator G y = if G y < 0 then 1 else 0 := by
  simp [failureIndicator, Set.indicator_apply]

/-- `failureIndicator G y` evaluates to $1$ when $G(y) < 0$. -/
@[simp]
lemma failureIndicator_of_lt {P : Type*} {G : P → ℝ} {y : P} (hy : G y < 0) :
    failureIndicator G y = 1 := by
  simpa [failureIndicator] using Set.indicator_of_mem hy (1 : P → ℝ)

/-- `failureIndicator G y` evaluates to $0$ when $0 \le G(y)$. -/
@[simp]
lemma failureIndicator_of_nonneg {P : Type*} {G : P → ℝ} {y : P} (hy : 0 ≤ G y) :
    failureIndicator G y = 0 := by
  simpa [failureIndicator] using
    Set.indicator_of_notMem (show y ∉ {z : P | G z < 0} from not_lt.mpr hy) (1 : P → ℝ)

/-- Pointwise nonnegativity $0 \le \mathbb{H}_G(y)$ of `failureIndicator`. -/
lemma failureIndicator_nonneg {P : Type*} (G : P → ℝ) (y : P) :
    0 ≤ failureIndicator G y := by
  rw [failureIndicator_eq_ite]
  split_ifs <;> norm_num

/-- Pointwise upper bound $\mathbb{H}_G(y) \le 1$ of `failureIndicator`. -/
lemma failureIndicator_le_one {P : Type*} (G : P → ℝ) (y : P) :
    failureIndicator G y ≤ 1 := by
  rw [failureIndicator_eq_ite]
  split_ifs <;> norm_num

/-- Pointwise absolute-value bound $|\mathbb{H}_G(y)| \le 1$. -/
lemma abs_failureIndicator_le_one {P : Type*} (G : P → ℝ) (y : P) :
    |failureIndicator G y| ≤ 1 :=
  abs_le.mpr ⟨by linarith [failureIndicator_nonneg G y], failureIndicator_le_one G y⟩

/-- Idempotence $\mathbb{H}_G(y)^2 = \mathbb{H}_G(y)$ of the $\{0, 1\}$-valued failure indicator. -/
@[simp]
lemma sq_failureIndicator {P : Type*} (G : P → ℝ) (y : P) :
    failureIndicator G y ^ 2 = failureIndicator G y := by
  rw [failureIndicator_eq_ite]
  split_ifs <;> norm_num

/-- Because $\mathbb{H}_{G_1}(y) - \mathbb{H}_{G_2}(y) \in \{-1, 0, 1\}$, its square equals its
absolute value. -/
lemma sq_failureIndicator_sub_eq_abs {P : Type*} (G₁ G₂ : P → ℝ) (y : P) :
    (failureIndicator G₁ y - failureIndicator G₂ y) ^ 2 =
      |failureIndicator G₁ y - failureIndicator G₂ y| := by
  rw [failureIndicator_eq_ite G₁ y, failureIndicator_eq_ite G₂ y]
  split_ifs <;> norm_num

/-- Pointwise bound $|\mathbb{H}_{G_1}(y) - \mathbb{H}_{G_2}(y)| \le 1$ on the difference of two
failure indicators. -/
lemma abs_failureIndicator_sub_le_one {P : Type*} (G₁ G₂ : P → ℝ) (y : P) :
    |failureIndicator G₁ y - failureIndicator G₂ y| ≤ 1 := by
  rw [failureIndicator_eq_ite G₁ y, failureIndicator_eq_ite G₂ y]
  split_ifs <;> norm_num

/-- If $G_1(y)$ and $G_2(y)$ both lie in $(-\infty, 0)$ or both lie in $[0, \infty)$, then their
failure indicators agree. -/
lemma failureIndicator_sub_eq_zero_of_same_sign {P : Type*} {G₁ G₂ : P → ℝ} {y : P}
    (h : (G₁ y < 0 ∧ G₂ y < 0) ∨ (0 ≤ G₁ y ∧ 0 ≤ G₂ y)) :
    failureIndicator G₁ y - failureIndicator G₂ y = 0 := by
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp [h₁, h₂]

/-- Whenever $|G_1(y) - G_2(y)| \le B$ and $\mathbb{H}_{G_1}(y) \ne \mathbb{H}_{G_2}(y)$, $G_1(y)$
and $G_2(y)$ lie on opposite sides of $0$, forcing $|G_1(y)| \le B$. -/
lemma abs_le_of_failureIndicator_ne {P : Type*} {G₁ G₂ : P → ℝ} {B : ℝ} {y : P}
    (herr : |G₁ y - G₂ y| ≤ B) (hne : failureIndicator G₁ y ≠ failureIndicator G₂ y) :
    |G₁ y| ≤ B := by
  rcases lt_or_ge (G₁ y) 0 with h₁ | h₁ <;> rcases lt_or_ge (G₂ y) 0 with h₂ | h₂
  · exact False.elim (hne (by simp [h₁, h₂]))
  · rw [abs_of_neg h₁]
    linarith [(abs_le.mp herr).1]
  · rw [abs_of_nonneg h₁]
    linarith [(abs_le.mp herr).2]
  · exact False.elim (hne (by simp [h₁, h₂]))

/-- Measurability of `failureIndicator G` for any measurable real-valued map $G$. -/
lemma measurable_failureIndicator {P : Type*} [MeasurableSpace P] {G : P → ℝ}
    (hG : Measurable G) :
    Measurable (failureIndicator G) :=
  measurable_const.indicator (measurableSet_lt hG measurable_const)

/-- On a finite measure space, `failureIndicator G` belongs to $L^p(\mu)$ for every
$p \in [0, \infty]$. -/
lemma memLp_failureIndicator {P : Type*} [MeasurableSpace P] {μ : Measure P} [IsFiniteMeasure μ]
    {G : P → ℝ} (hG : Measurable G) (p : ℝ≥0∞) :
    MemLp (failureIndicator G) p μ :=
  MemLp.of_bound (measurable_failureIndicator hG).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun y ↦ by simpa using abs_failureIndicator_le_one G y)

/-- On a finite measure space, `failureIndicator G` is Bochner integrable for any measurable
$G : \mathcal{P} \to \mathbb{R}$. -/
lemma integrable_failureIndicator {P : Type*} [MeasurableSpace P] {μ : Measure P}
    [IsFiniteMeasure μ] {G : P → ℝ} (hG : Measurable G) :
    Integrable (failureIndicator G) μ :=
  memLp_one_iff_integrable.mp (memLp_failureIndicator hG 1)

/-- Compatibility between `failureIndicator`, `compositeQoI`, and the indicator of
`failureOpenSet`: $\mathbb{H}_{g \circ u} = \mathbf{1}_{\mathcal{O}} \circ u$. -/
theorem failureIndicator_compositeQoI_eq {P H : Type*} (g : H → ℝ) (u : P → H) :
    failureIndicator (compositeQoI g u) = (failureOpenSet g).indicator 1 ∘ u := by
  ext y
  rcases lt_or_ge (compositeQoI g u y) 0 with h | h
  · rw [failureIndicator_of_lt h, Function.comp_apply,
      Set.indicator_of_mem (show u y ∈ failureOpenSet g from h), Pi.one_apply]
  · rw [failureIndicator_of_nonneg h, Function.comp_apply,
      Set.indicator_of_notMem (show u y ∉ failureOpenSet g from not_lt.mpr h)]

/-- Integral representation of the failure sublevel measure
$\mu(\{y \in \mathcal{P} \mid u(y) \in \mathcal{O}\}) = \int_{\mathcal{P}}
\mathbf{1}_{\mathcal{O}}(u(y))\,\mathrm{d}\mu(y)$. -/
theorem measureReal_preimage_failureOpenSet_eq_integral {P H : Type*} [MeasurableSpace P]
    [TopologicalSpace H] [MeasurableSpace H] [OpensMeasurableSpace H]
    (μ : Measure P) {u : P → H} (hu : Measurable u)
    {g : H → ℝ} (hg : Continuous g) :
    μ.real {y : P | u y ∈ failureOpenSet g} =
      ∫ y, (failureOpenSet g).indicator 1 (u y) ∂μ := by
  have hmeas : MeasurableSet {y : P | u y ∈ failureOpenSet g} :=
    hu (isOpen_failureOpenSet hg).measurableSet
  have hind : (fun y : P ↦ (failureOpenSet g).indicator (1 : H → ℝ) (u y)) =
      {y : P | u y ∈ failureOpenSet g}.indicator 1 := by
    classical
    ext y
    simp [Set.indicator_apply]
  rw [hind, integral_indicator_one hmeas]

/-- Integral representation of the sublevel measure
$\mu(\{y \in \mathcal{P} \mid G(y) < 0\}) =
\int_{\mathcal{P}} \mathbb{H}_G(y)\,\mathrm{d}\mu(y)$. -/
theorem measureReal_lt_zero_eq_integral_failureIndicator {P : Type*} [MeasurableSpace P]
    (μ : Measure P) {G : P → ℝ} (hG : Measurable G) :
    μ.real {y : P | G y < 0} = ∫ y, failureIndicator G y ∂μ := by
  rw [failureIndicator_def, integral_indicator_one (measurableSet_lt hG measurable_const)]

/-- Equivalence between the state-space failure measure $\mu(\{y \mid u(y) \in \mathcal{O}\})$
and the composite-QoI failure indicator integral
$\int_{\mathcal{P}} \mathbb{H}_{g \circ u}(y)\,\mathrm{d}\mu(y)$. -/
theorem measureReal_preimage_failureOpenSet_eq_compositeQoI {P H : Type*} [MeasurableSpace P]
    [TopologicalSpace H] [MeasurableSpace H] [OpensMeasurableSpace H]
    (μ : Measure P) {u : P → H} (hu : Measurable u)
    {g : H → ℝ} (hg : Continuous g) :
    μ.real {y : P | u y ∈ failureOpenSet g} =
      ∫ y, failureIndicator (compositeQoI g u) y ∂μ := by
  rw [measureReal_preimage_failureOpenSet_eq_integral μ hu hg, failureIndicator_compositeQoI_eq]
  rfl

end FailureIndicator

/-! ### Bochner square-integrability of bounded solutions and composite QoIs -/

section BochnerIntegrability

/-- Pointwise uniform bound $|(g \circ u)(y)| \le C_g C_u$ from $\|u(y)\| \le C_u$, $0 \le C_g$,
and $|g(v)| \le C_g \|v\|$. -/
lemma abs_compositeQoI_le {P H : Type*} [SeminormedAddCommGroup H]
    {u : P → H} {Cu : ℝ} (hu_bound : ∀ y : P, ‖u y‖ ≤ Cu)
    {g : H → ℝ} {Cg : ℝ} (hCg : 0 ≤ Cg) (hg_bound : ∀ v : H, |g v| ≤ Cg * ‖v‖) (y : P) :
    |compositeQoI g u y| ≤ Cg * Cu :=
  (hg_bound (u y)).trans (mul_le_mul_of_nonneg_left (hu_bound y) hCg)

/-- On a probability space $(\mathcal{P}, \mu)$, a measurable uniformly bounded state map
$u : \mathcal{P} \to \mathcal{H}$ into a separable normed space $\mathcal{H}$ (in particular any
separable Hilbert or Banach space) and a continuous linearly bounded functional
$g : \mathcal{H} \to \mathbb{R}$ satisfy $u \in L^2(\mathcal{P}, \mu; \mathcal{H})$ and
$g \circ u \in L^2(\mathcal{P}, \mu; \mathbb{R})$. -/
theorem memLp_solution_and_compositeQoI {P H : Type*} [MeasurableSpace P]
    {μ : Measure P} [IsProbabilityMeasure μ]
    [NormedAddCommGroup H] [TopologicalSpace.SeparableSpace H]
    [MeasurableSpace H] [OpensMeasurableSpace H]
    {u : P → H} (hu_meas : Measurable u) {Cu : ℝ} (hu_bound : ∀ y : P, ‖u y‖ ≤ Cu)
    {g : H → ℝ} (hg_cont : Continuous g) {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hg_bound : ∀ v : H, |g v| ≤ Cg * ‖v‖) :
    MemLp u 2 μ ∧ MemLp (compositeQoI g u) 2 μ := by
  refine ⟨MemLp.of_bound hu_meas.aestronglyMeasurable Cu (Filter.Eventually.of_forall hu_bound), ?_⟩
  refine MemLp.of_bound (measurable_compositeQoI hg_cont hu_meas).aestronglyMeasurable (Cg * Cu) ?_
  exact Filter.Eventually.of_forall fun y ↦ by
    simpa [Real.norm_eq_abs] using abs_compositeQoI_le hu_bound hCg hg_bound y

/-- Specialization of `memLp_solution_and_compositeQoI` to the canonical solution
map `operatorSolutionMap hop` of a uniquely solvable parametric operator equation. -/
theorem memLp_operatorSolutionMap_and_compositeQoI {P H M : Type*} [MeasurableSpace P]
    {μ : Measure P} [IsProbabilityMeasure μ]
    [NormedAddCommGroup H] [TopologicalSpace.SeparableSpace H]
    [MeasurableSpace H] [OpensMeasurableSpace H]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {op : P → H → StrongDual ℝ M} (hop : IsUniquelySolvableOperatorEq op)
    (hu_meas : Measurable (operatorSolutionMap hop))
    {Cu : ℝ} (hu_bound : ∀ y : P, ‖operatorSolutionMap hop y‖ ≤ Cu)
    {g : H → ℝ} (hg_cont : Continuous g) {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hg_bound : ∀ v : H, |g v| ≤ Cg * ‖v‖) :
    MemLp (operatorSolutionMap hop) 2 μ ∧
      MemLp (compositeQoI g (operatorSolutionMap hop)) 2 μ :=
  memLp_solution_and_compositeQoI hu_meas hu_bound hg_cont hCg hg_bound

end BochnerIntegrability

/-! ### Multilevel discrete approximation hierarchy and threshold regularity -/

section MultilevelAssumptions

/-- A sequence of subspaces $\{\mathcal{H}_\ell\}_{\ell \in \mathbb{N}}$ of a real inner product
space $\mathcal{H}$ forms a dense finite-dimensional hierarchy if each $\mathcal{H}_\ell$ is
finite-dimensional and $\bigcup_{\ell \in \mathbb{N}} \mathcal{H}_\ell$ is dense in
$\mathcal{H}$. -/
def IsDenseFiniteDimHierarchy {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (HSub : ℕ → Submodule ℝ H) : Prop :=
  (∀ ℓ : ℕ, FiniteDimensional ℝ (HSub ℓ)) ∧ Dense (⋃ ℓ : ℕ, (HSub ℓ : Set H))

/-- Definitional characterization of `IsDenseFiniteDimHierarchy`. -/
@[grind =]
lemma isDenseFiniteDimHierarchy_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {HSub : ℕ → Submodule ℝ H} :
    IsDenseFiniteDimHierarchy HSub ↔
      (∀ ℓ : ℕ, FiniteDimensional ℝ (HSub ℓ)) ∧ Dense (⋃ ℓ : ℕ, (HSub ℓ : Set H)) :=
  Iff.rfl

/-- Approximate state maps $\{u_\ell : \mathcal{P} \to \mathcal{H}\}_{\ell \in \mathbb{N}}$ are
subordinate to $\{\mathcal{H}_\ell\}_{\ell \in \mathbb{N}}$ if $u_\ell(y) \in \mathcal{H}_\ell$ for
every level $\ell \in \mathbb{N}$ and parameter $y \in \mathcal{P}$. -/
def IsLevelDiscreteSolution {P H : Type*} [AddCommMonoid H] [Module ℝ H]
    (HSub : ℕ → Submodule ℝ H) (uApprox : ℕ → P → H) : Prop :=
  ∀ (ℓ : ℕ) (y : P), uApprox ℓ y ∈ HSub ℓ

/-- Definitional characterization of `IsLevelDiscreteSolution`. -/
@[simp, grind =]
lemma isLevelDiscreteSolution_iff {P H : Type*} [AddCommMonoid H] [Module ℝ H]
    {HSub : ℕ → Submodule ℝ H} {uApprox : ℕ → P → H} :
    IsLevelDiscreteSolution HSub uApprox ↔ ∀ (ℓ : ℕ) (y : P), uApprox ℓ y ∈ HSub ℓ :=
  Iff.rfl

/-- Uniform geometric QoI approximation rate $|G(y) - G_\ell(y)| \le C_G \alpha^{q \ell}$ across
all levels $\ell \in \mathbb{N}$ and parameters $y \in \mathcal{P}$, with $C_G > 0$,
$\alpha \in (0, 1)$, and $q > 0$. -/
def HasQoIApproxRate {P : Type*} (G : P → ℝ) (GApprox : ℕ → P → ℝ) (CG α q : ℝ) : Prop :=
  0 < CG ∧ 0 < α ∧ α < 1 ∧ 0 < q ∧
    ∀ (ℓ : ℕ) (y : P), |G y - GApprox ℓ y| ≤ CG * α ^ (q * (ℓ : ℝ))

/-- Definitional characterization of `HasQoIApproxRate`. -/
@[grind =]
lemma hasQoIApproxRate_iff {P : Type*} {G : P → ℝ} {GApprox : ℕ → P → ℝ} {CG α q : ℝ} :
    HasQoIApproxRate G GApprox CG α q ↔
      0 < CG ∧ 0 < α ∧ α < 1 ∧ 0 < q ∧
        ∀ (ℓ : ℕ) (y : P), |G y - GApprox ℓ y| ≤ CG * α ^ (q * (ℓ : ℝ)) :=
  Iff.rfl

/-- Under `HasQoIApproxRate G GApprox CG α q`, the discrete approximations $G_\ell(y)$ converge
pointwise to $G(y)$ as $\ell \to \infty$. -/
theorem tendsto_of_hasQoIApproxRate {P : Type*} {G : P → ℝ} {GApprox : ℕ → P → ℝ}
    {CG α q : ℝ} (h : HasQoIApproxRate G GApprox CG α q) (y : P) :
    Filter.Tendsto (fun ℓ : ℕ ↦ GApprox ℓ y) Filter.atTop (nhds (G y)) := by
  rcases h with ⟨_, hα0, hα1, hq, hbound⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hr_nonneg : 0 ≤ α ^ q := Real.rpow_nonneg hα0.le q
  have hr_lt_one : α ^ q < 1 := Real.rpow_lt_one hα0.le hα1 hq
  have hpow : Filter.Tendsto (fun ℓ : ℕ ↦ CG * (α ^ q) ^ ℓ) Filter.atTop (nhds 0) := by
    simpa [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt_one).const_mul CG
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun ℓ ↦ ?_) hpow
  rw [Real.norm_eq_abs, abs_sub_comm, ← Real.rpow_natCast (α ^ q) ℓ, ← Real.rpow_mul hα0.le]
  exact hbound ℓ y

/-- Computational cost growth assumption on positive, monotonically increasing per-sample level
costs $W_\ell > 0$ satisfying $W_\ell \le C_W \alpha^{-r \ell}$ with $r > 0$ and $C_W > 0$. -/
def HasLevelWorkBound (W : ℕ → ℝ) (α r : ℝ) : Prop :=
  (∀ ℓ : ℕ, 0 < W ℓ) ∧ Monotone W ∧ 0 < r ∧
    ∃ CW > 0, ∀ ℓ : ℕ, W ℓ ≤ CW * α ^ (-r * (ℓ : ℝ))

/-- Definitional characterization of `HasLevelWorkBound`. -/
@[grind =]
lemma hasLevelWorkBound_iff {W : ℕ → ℝ} {α r : ℝ} :
    HasLevelWorkBound W α r ↔
      (∀ ℓ : ℕ, 0 < W ℓ) ∧ Monotone W ∧ 0 < r ∧
        ∃ CW > 0, ∀ ℓ : ℕ, W ℓ ≤ CW * α ^ (-r * (ℓ : ℝ)) :=
  Iff.rfl

/-- Combined multilevel QoI approximation rate and per-sample computational work growth bound. -/
def HasMultilevelApproxAndWork {P : Type*} (G : P → ℝ) (GApprox : ℕ → P → ℝ)
    (W : ℕ → ℝ) (CG α q r : ℝ) : Prop :=
  HasQoIApproxRate G GApprox CG α q ∧ HasLevelWorkBound W α r

/-- Definitional characterization of `HasMultilevelApproxAndWork`. -/
@[grind =]
lemma hasMultilevelApproxAndWork_iff {P : Type*} {G : P → ℝ} {GApprox : ℕ → P → ℝ}
    {W : ℕ → ℝ} {CG α q r : ℝ} :
    HasMultilevelApproxAndWork G GApprox W CG α q r ↔
      HasQoIApproxRate G GApprox CG α q ∧ HasLevelWorkBound W α r :=
  Iff.rfl

/-- Linear probability decay condition $\mu(\{y \mid G(y) \in (-\varepsilon, \varepsilon)\}) \le
C_{\mathrm{reg}} \varepsilon$ for all $\varepsilon \in (0, \varepsilon_0)$, paired with the
coarse-level accuracy condition $C_G < \varepsilon_0$. -/
def HasThresholdRegularity {P : Type*} [MeasurableSpace P] (μ : Measure P) (G : P → ℝ)
    (ε₀ CG : ℝ) : Prop :=
  0 < ε₀ ∧ CG < ε₀ ∧
    ∃ Creg > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → μ.real {y : P | G y ∈ Set.Ioo (-ε) ε} ≤ Creg * ε

/-- Definitional characterization of `HasThresholdRegularity`. -/
@[grind =]
lemma hasThresholdRegularity_iff {P : Type*} [MeasurableSpace P] {μ : Measure P} {G : P → ℝ}
    {ε₀ CG : ℝ} :
    HasThresholdRegularity μ G ε₀ CG ↔
      0 < ε₀ ∧ CG < ε₀ ∧
        ∃ Creg > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
          μ.real {y : P | G y ∈ Set.Ioo (-ε) ε} ≤ Creg * ε :=
  Iff.rfl

/-- Under `HasThresholdRegularity μ G ε₀ CG` on a finite measure space, the measure of the closed
threshold band $\{y \mid |G(y)| \le C_G \alpha^{q \ell}\}$ decays geometrically at rate
$O(\alpha^{q \ell})$. -/
theorem measureReal_abs_le_of_hasThresholdRegularity {P : Type*} [MeasurableSpace P]
    (μ : Measure P) [IsFiniteMeasure μ] {G : P → ℝ} {ε₀ CG α q : ℝ}
    (hCG : 0 < CG) (hα0 : 0 < α) (hα1 : α < 1) (hq : 0 < q)
    (hreg : HasThresholdRegularity μ G ε₀ CG) :
    ∃ C > 0, ∀ ℓ : ℕ,
      μ.real {y : P | |G y| ≤ CG * α ^ (q * (ℓ : ℝ))} ≤ C * α ^ (q * (ℓ : ℝ)) := by
  rcases hreg with ⟨hε₀, hCG_lt, Creg, hCreg_pos, hCreg⟩
  let mid : ℝ := (CG + ε₀) / 2
  have hmid_pos : 0 < mid := by
    dsimp [mid]
    linarith
  have hCG_lt_mid : CG < mid := by
    dsimp [mid]
    linarith
  have hmid_lt_ε₀ : mid < ε₀ := by
    dsimp [mid]
    linarith
  refine ⟨Creg * mid, mul_pos hCreg_pos hmid_pos, fun ℓ ↦ ?_⟩
  let r : ℝ := α ^ (q * (ℓ : ℝ))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hα0 _
  have hr_le_one : r ≤ 1 :=
    Real.rpow_le_one hα0.le hα1.le (mul_nonneg hq.le (Nat.cast_nonneg ℓ))
  have hε_pos : 0 < mid * r := mul_pos hmid_pos hr_pos
  have hε_lt : mid * r < ε₀ :=
    (mul_le_of_le_one_right hmid_pos.le hr_le_one).trans_lt hmid_lt_ε₀
  have hsub : {y : P | |G y| ≤ CG * r} ⊆ {y : P | G y ∈ Set.Ioo (-(mid * r)) (mid * r)} := by
    intro y hy
    have hlt : |G y| < mid * r :=
      lt_of_le_of_lt hy (mul_lt_mul_of_pos_right hCG_lt_mid hr_pos)
    exact abs_lt.mp hlt
  have hmono : μ.real {y : P | |G y| ≤ CG * r} ≤
      μ.real {y : P | G y ∈ Set.Ioo (-(mid * r)) (mid * r)} :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)
  exact hmono.trans ((hCreg (mid * r) hε_pos hε_lt).trans_eq (mul_assoc Creg mid r).symm)

end MultilevelAssumptions

end Papers.arxiv_2608_27275
