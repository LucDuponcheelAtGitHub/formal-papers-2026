module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liam P. McGuinness, "Genuine certifiable
   randomness from a black-box", arXiv:2603.00401 (v3), https://arxiv.org/abs/2603.00401.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Metric.AntipodalSpace
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Papers.arxiv_2603_00401.Defs

/-!
# Antipodal Metric Spaces and the Unit Antipodal Phase Circle

This module re-exports the abstract antipodal metric space theory and concrete unit antipodal phase
circle `Metric.AntipodalCircle` from `PaperLib.Geometry.Metric.AntipodalSpace` under the paper
namespace `Papers.arxiv_2603_00401`, establishes the canonical equivalence
`phaseCircleEquivAddCircle : PhaseCircle ≃ AddCircle (2 : ℝ)` with Mathlib's additive circle of
period $2$, and proves the circular arc-length counterexample `not_isAntipodalSpace_phaseCircleArc`
for `arXiv:2603.00401v3` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2603_00401.IsAntipodalPair`, `Papers.arxiv_2603_00401.IsAntipodePoint`,
  `Papers.arxiv_2603_00401.IsAntipodalSpace`: antipodal pairs, antipode points, and antipodal
  spaces satisfying $d(x, y)^2 = d(x, z)^2 + d(y, z)^2$ for all $z$.
- `Papers.arxiv_2603_00401.IsAntipodalPair.unique`,
  `Papers.arxiv_2603_00401.IsAntipodalSpace.antipode`,
  `Papers.arxiv_2603_00401.IsAntipodalSpace.isometry_antipode`: uniqueness of antipodes in a
  metric space and the canonical isometric antipode involution `antipode : M → M`.
- `Papers.arxiv_2603_00401.IsAntipodalPair.ediam_univ_eq` and
  `Papers.arxiv_2603_00401.IsAntipodalPair.diam_univ_eq`: every antipodal pair in an antipodal
  pseudo-metric space achieves both the extended metric diameter `Metric.ediam Set.univ` and the
  real metric diameter `Metric.diam Set.univ`.
- `Papers.arxiv_2603_00401.antipodalDist`, `Papers.arxiv_2603_00401.phaseAntipode`,
  `Papers.arxiv_2603_00401.PhaseCircle`,
  `Papers.arxiv_2603_00401.phaseCircleEquivAddCircle`,
  `Papers.arxiv_2603_00401.isAntipodalSpace_phaseCircle`,
  `Papers.arxiv_2603_00401.diam_phaseCircle`: the unit antipodal phase pseudo-metric
  $\mathrm{d}^\circ(\theta_1, \theta_2) = |\sin(\pi(\theta_1 - \theta_2)/2)|$, the antipode
  involution $\theta \mapsto (\theta + 1) \bmod 2$ on $[0, 2)$, the unit-diameter antipodal
  metric space `PhaseCircle` (`Metric.AntipodalCircle`), and its canonical equivalence with
  `AddCircle (2 : ℝ)`.

## Source correspondence

- Glossary Definition 9 (Distance metric and metric space, `\label{item:D1}`–`\label{item:D4}`,
  lines 699–711 of `arXiv:2603.00401v3`), Definition 10 (Metric diameter, lines 713–717),
  Definition 11 (Antipodal metric space and antipode points, lines
  720–724), and Remark 2 (Antipodal metric spaces, lines 726–728):
  `IsAntipodalPair`, `IsAntipodePoint`, `IsAntipodalSpace`,
  `IsAntipodalPair.dist_eq_of_isAntipodalPair`, `IsAntipodalPair.unique`,
  `IsAntipodalSpace.antipode`, `IsAntipodalSpace.isometry_antipode`,
  `IsAntipodalPair.ediam_univ_eq`, `IsAntipodalPair.diam_univ_eq`.
- Definition 3 and phase-circle geometry (`Fig. 1c`, lines 308, 353–365 of `arXiv:2603.00401v3`):
  `antipodalDist`, `phaseAntipode`, `PhaseCircle`, `phaseCircleEquivAddCircle`,
  `isAntipodalSpace_phaseCircle`, `ediam_phaseCircle`, `diam_phaseCircle`. See
  `Papers/arxiv_2603_00401/README.md` (`## Formalization Notes`) for the comparison between the
  chordal metric `antipodalDist` and the circular arc-length metric `circleArcDist`.
-/

public section

namespace Papers.arxiv_2603_00401

/-! ### 1. Abstract Antipodal Metric Spaces and Diameter Properties -/

/-- Two points `x` and `y` in a space equipped with a distance function form an antipodal pair if
$d(x, y)^2 = d(x, z)^2 + d(y, z)^2$ for every point $z$ in the space. -/
abbrev IsAntipodalPair {M : Type*} [Dist M] (x y : M) : Prop :=
  Metric.IsAntipodalPair x y

/-- Definitional equality characterizing `IsAntipodalPair`. -/
theorem isAntipodalPair_def {M : Type*} [Dist M] (x y : M) :
    IsAntipodalPair x y = ∀ z : M, dist x y ^ 2 = dist x z ^ 2 + dist y z ^ 2 :=
  Metric.isAntipodalPair_def x y

/-- Logical characterization of `IsAntipodalPair`. -/
theorem isAntipodalPair_iff {M : Type*} [Dist M] {x y : M} :
    IsAntipodalPair x y ↔ ∀ z : M, dist x y ^ 2 = dist x z ^ 2 + dist y z ^ 2 :=
  Metric.isAntipodalPair_iff

/-- A point `x` is an antipode point if there exists a point `y` such that `{x, y}` is an
antipodal pair. -/
abbrev IsAntipodePoint {M : Type*} [Dist M] (x : M) : Prop :=
  Metric.IsAntipodePoint x

/-- Definitional equality characterizing `IsAntipodePoint`. -/
theorem isAntipodePoint_def {M : Type*} [Dist M] (x : M) :
    IsAntipodePoint x = ∃ y : M, IsAntipodalPair x y :=
  Metric.isAntipodePoint_def x

/-- Logical characterization of `IsAntipodePoint`. -/
theorem isAntipodePoint_iff {M : Type*} [Dist M] {x : M} :
    IsAntipodePoint x ↔ ∃ y : M, IsAntipodalPair x y :=
  Metric.isAntipodePoint_iff

/-- A space with a distance function is an antipodal space if every point is an antipode point. -/
abbrev IsAntipodalSpace (M : Type*) [Dist M] : Prop :=
  Metric.IsAntipodalSpace M

/-- Definitional equality characterizing `IsAntipodalSpace`. -/
theorem isAntipodalSpace_def (M : Type*) [Dist M] :
    IsAntipodalSpace M = ∀ x : M, IsAntipodePoint x :=
  Metric.isAntipodalSpace_def M

/-- Logical characterization of `IsAntipodalSpace`. -/
theorem isAntipodalSpace_iff {M : Type*} [Dist M] :
    IsAntipodalSpace M ↔ ∀ x : M, IsAntipodePoint x :=
  Metric.isAntipodalSpace_iff

/-- In a pseudo-metric space, the antipodal pair relation is symmetric. -/
theorem IsAntipodalPair.symm {M : Type*} [PseudoMetricSpace M] {x y : M}
    (h : IsAntipodalPair x y) : IsAntipodalPair y x :=
  Metric.IsAntipodalPair.symm h

/-- Symmetry equivalence for antipodal pairs in a pseudo-metric space. -/
theorem isAntipodalPair_comm {M : Type*} [PseudoMetricSpace M] {x y : M} :
    IsAntipodalPair x y ↔ IsAntipodalPair y x :=
  Metric.isAntipodalPair_comm

/-- The first member of an antipodal pair is an antipode point. -/
theorem IsAntipodalPair.isAntipodePoint_left {M : Type*} [Dist M] {x y : M}
    (h : IsAntipodalPair x y) : IsAntipodePoint x :=
  Metric.IsAntipodalPair.isAntipodePoint_left h

/-- The second member of an antipodal pair in a pseudo-metric space is an antipode point. -/
theorem IsAntipodalPair.isAntipodePoint_right {M : Type*} [PseudoMetricSpace M] {x y : M}
    (h : IsAntipodalPair x y) : IsAntipodePoint y :=
  Metric.IsAntipodalPair.isAntipodePoint_right h

/-- For any antipodal pair `{x, y}` and any point `z`, the distance `dist x z` is bounded above by
`dist x y`. -/
theorem IsAntipodalPair.dist_le {M : Type*} [PseudoMetricSpace M] {x y : M}
    (h : IsAntipodalPair x y) (z : M) : dist x z ≤ dist x y :=
  Metric.IsAntipodalPair.dist_le h z

/-- Any two antipodal pairs `{x, y}` and `{u, v}` in a pseudo-metric space have equal distances
`dist x y = dist u v`. -/
theorem IsAntipodalPair.dist_eq_of_isAntipodalPair {M : Type*} [PseudoMetricSpace M]
    {x y u v : M} (hxy : IsAntipodalPair x y) (huv : IsAntipodalPair u v) :
    dist x y = dist u v :=
  Metric.IsAntipodalPair.dist_eq_of_isAntipodalPair hxy huv

/-- For any two antipodal pairs `{x, x'}` and `{y, y'}` in a pseudo-metric space,
`dist x' y' = dist x y`. -/
theorem IsAntipodalPair.dist_antipode_eq {M : Type*} [PseudoMetricSpace M]
    {x x' y y' : M} (hx : IsAntipodalPair x x') (hy : IsAntipodalPair y y') :
    dist x' y' = dist x y :=
  Metric.IsAntipodalPair.dist_antipode_eq hx hy

/-- In a metric space, the antipode of any point is unique. -/
theorem IsAntipodalPair.unique {M : Type*} [MetricSpace M] {x y y' : M}
    (hy : IsAntipodalPair x y) (hy' : IsAntipodalPair x y') : y = y' :=
  Metric.IsAntipodalPair.unique hy hy'

/-- The canonical antipode map on an antipodal metric space, sending each `x` to its unique
antipode partner. -/
noncomputable abbrev IsAntipodalSpace.antipode {M : Type*} [MetricSpace M]
    (hM : IsAntipodalSpace M) (x : M) : M :=
  Metric.IsAntipodalSpace.antipode hM x

/-- Every point and its canonical antipode form an antipodal pair. -/
theorem IsAntipodalSpace.isAntipodalPair_antipode {M : Type*} [MetricSpace M]
    (hM : IsAntipodalSpace M) (x : M) :
    IsAntipodalPair x (hM.antipode x) :=
  Metric.IsAntipodalSpace.isAntipodalPair_antipode hM x

/-- Characterization of the canonical antipode map via the antipodal pair relation. -/
theorem IsAntipodalSpace.antipode_eq_iff {M : Type*} [MetricSpace M]
    (hM : IsAntipodalSpace M) {x y : M} :
    hM.antipode x = y ↔ IsAntipodalPair x y :=
  Metric.IsAntipodalSpace.antipode_eq_iff hM

/-- The canonical antipode map on an antipodal metric space is an involution. -/
theorem IsAntipodalSpace.antipode_antipode {M : Type*} [MetricSpace M]
    (hM : IsAntipodalSpace M) (x : M) :
    hM.antipode (hM.antipode x) = x :=
  Metric.IsAntipodalSpace.antipode_antipode hM x

/-- The canonical antipode map on an antipodal metric space is an isometry. -/
theorem IsAntipodalSpace.isometry_antipode {M : Type*} [MetricSpace M]
    (hM : IsAntipodalSpace M) : Isometry hM.antipode :=
  Metric.IsAntipodalSpace.isometry_antipode hM

/-- In an antipodal pseudo-metric space, the distance between any two points `u` and `v` is bounded
above by the distance between any antipodal pair `{x, y}`. -/
theorem IsAntipodalPair.dist_le_of_isAntipodalSpace {M : Type*} [PseudoMetricSpace M]
    (hM : IsAntipodalSpace M) {x y : M} (hxy : IsAntipodalPair x y) (u v : M) :
    dist u v ≤ dist x y :=
  Metric.IsAntipodalPair.dist_le_of_isAntipodalSpace hM hxy u v

/-- Every antipodal pseudo-metric space is bounded. -/
theorem IsAntipodalSpace.isBounded_univ {M : Type*} [PseudoMetricSpace M]
    (hM : IsAntipodalSpace M) : Bornology.IsBounded (Set.univ : Set M) :=
  Metric.IsAntipodalSpace.isBounded_univ hM

/-- Every antipodal pair in an antipodal pseudo-metric space realizes the extended metric diameter
`Metric.ediam (Set.univ : Set M)` in `ℝ≥0∞`. -/
theorem IsAntipodalPair.ediam_univ_eq {M : Type*} [PseudoMetricSpace M]
    (hM : IsAntipodalSpace M) {x y : M} (hxy : IsAntipodalPair x y) :
    Metric.ediam (Set.univ : Set M) = edist x y :=
  Metric.IsAntipodalPair.ediam_univ_eq hM hxy

/-- Every antipodal pair in an antipodal pseudo-metric space realizes the real metric diameter of
the space. -/
theorem IsAntipodalPair.diam_univ_eq {M : Type*} [PseudoMetricSpace M]
    (hM : IsAntipodalSpace M) {x y : M} (hxy : IsAntipodalPair x y) :
    Metric.diam (Set.univ : Set M) = dist x y :=
  Metric.IsAntipodalPair.diam_univ_eq hM hxy

/-! ### 2. Concrete Unit Antipodal Phase Metric, Antipode Map, and `AddCircle 2` Bridge -/

/-- The unit antipodal phase pseudo-metric on $\mathbb{R}$,
$\mathrm{d}^\circ(\theta_1, \theta_2) = |\sin(\pi(\theta_1 - \theta_2)/2)|$. -/
noncomputable abbrev antipodalDist (θ₁ θ₂ : ℝ) : ℝ :=
  Metric.antipodalPhaseDist θ₁ θ₂

/-- Definitional equality for `antipodalDist`. -/
theorem antipodalDist_def (θ₁ θ₂ : ℝ) :
    antipodalDist θ₁ θ₂ = |Real.sin (Real.pi * (θ₁ - θ₂) / 2)| :=
  Metric.antipodalPhaseDist_def θ₁ θ₂

/-- The antipodal distance from any phase to itself is zero. -/
theorem antipodalDist_self (θ : ℝ) : antipodalDist θ θ = 0 :=
  Metric.antipodalPhaseDist_self θ

/-- The antipodal phase distance is symmetric. -/
theorem antipodalDist_comm (θ₁ θ₂ : ℝ) : antipodalDist θ₁ θ₂ = antipodalDist θ₂ θ₁ :=
  Metric.antipodalPhaseDist_comm θ₁ θ₂

/-- The antipodal phase distance is non-negative. -/
theorem antipodalDist_nonneg (θ₁ θ₂ : ℝ) : 0 ≤ antipodalDist θ₁ θ₂ :=
  Metric.antipodalPhaseDist_nonneg θ₁ θ₂

/-- The antipodal phase distance is bounded above by $1$. -/
theorem antipodalDist_le_one (θ₁ θ₂ : ℝ) : antipodalDist θ₁ θ₂ ≤ 1 :=
  Metric.antipodalPhaseDist_le_one θ₁ θ₂

/-- The antipodal phase distance is continuous on `ℝ × ℝ`. -/
theorem continuous_antipodalDist : Continuous (fun p : ℝ × ℝ ↦ antipodalDist p.1 p.2) :=
  Metric.continuous_antipodalPhaseDist

/-- The antipodal phase distance satisfies the triangle inequality on $\mathbb{R}$. -/
theorem antipodalDist_triangle (θ₁ θ₂ θ₃ : ℝ) :
    antipodalDist θ₁ θ₃ ≤ antipodalDist θ₁ θ₂ + antipodalDist θ₂ θ₃ :=
  Metric.antipodalPhaseDist_triangle θ₁ θ₂ θ₃

/-- The square of the antipodal phase distance equals $\sin^2(\pi(\theta_1 - \theta_2)/2)$. -/
theorem antipodalDist_sq (θ₁ θ₂ : ℝ) :
    antipodalDist θ₁ θ₂ ^ 2 = Real.sin (Real.pi * (θ₁ - θ₂) / 2) ^ 2 :=
  Metric.antipodalPhaseDist_sq θ₁ θ₂

/-- The antipodal phase distance is periodic of period $2$ in its second argument. -/
theorem antipodalDist_add_two_right (θ₁ θ₂ : ℝ) :
    antipodalDist θ₁ (θ₂ + 2) = antipodalDist θ₁ θ₂ :=
  Metric.antipodalPhaseDist_add_two_right θ₁ θ₂

/-- The antipodal phase distance is invariant under subtracting $2$ from its second argument. -/
theorem antipodalDist_sub_two_right (θ₁ θ₂ : ℝ) :
    antipodalDist θ₁ (θ₂ - 2) = antipodalDist θ₁ θ₂ :=
  Metric.antipodalPhaseDist_sub_two_right θ₁ θ₂

/-- The antipodal phase distance is periodic of period $2$ in its first argument. -/
theorem antipodalDist_add_two_left (θ₁ θ₂ : ℝ) :
    antipodalDist (θ₁ + 2) θ₂ = antipodalDist θ₁ θ₂ :=
  Metric.antipodalPhaseDist_add_two_left θ₁ θ₂

/-- The antipodal phase distance is invariant under subtracting $2$ from its first argument. -/
theorem antipodalDist_sub_two_left (θ₁ θ₂ : ℝ) :
    antipodalDist (θ₁ - 2) θ₂ = antipodalDist θ₁ θ₂ :=
  Metric.antipodalPhaseDist_sub_two_left θ₁ θ₂

/-- On the half-open interval $[0, 2)$, the antipodal phase distance vanishes if and only if the
two phases are equal. -/
theorem antipodalDist_eq_zero_iff_of_mem_Ico {θ₁ θ₂ : ℝ}
    (h₁ : θ₁ ∈ Set.Ico (0 : ℝ) 2) (h₂ : θ₂ ∈ Set.Ico (0 : ℝ) 2) :
    antipodalDist θ₁ θ₂ = 0 ↔ θ₁ = θ₂ :=
  Metric.antipodalPhaseDist_eq_zero_iff_of_mem_Ico h₁ h₂

/-- The antipodal partner map $\theta \mapsto (\theta + 1) \bmod 2$ on $[0, 2)$, defined as
$\theta + 1$ for $\theta < 1$ and $\theta - 1$ for $\theta \geq 1$. -/
noncomputable abbrev phaseAntipode (θ : ℝ) : ℝ :=
  Metric.phaseAntipode θ

/-- Definitional equality for `phaseAntipode`. -/
theorem phaseAntipode_def (θ : ℝ) :
    phaseAntipode θ = if θ < 1 then θ + 1 else θ - 1 :=
  Metric.phaseAntipode_def θ

/-- For $\theta < 1$, `phaseAntipode θ = θ + 1`. -/
theorem phaseAntipode_of_lt_one {θ : ℝ} (h : θ < 1) : phaseAntipode θ = θ + 1 :=
  Metric.phaseAntipode_of_lt_one h

/-- For $\theta \geq 1$, `phaseAntipode θ = θ - 1`. -/
theorem phaseAntipode_of_one_le {θ : ℝ} (h : 1 ≤ θ) : phaseAntipode θ = θ - 1 :=
  Metric.phaseAntipode_of_one_le h

/-- `phaseAntipode` has no fixed points on `ℝ`. -/
theorem phaseAntipode_ne_self (θ : ℝ) : phaseAntipode θ ≠ θ :=
  Metric.phaseAntipode_ne_self θ

/-- The antipode map `phaseAntipode` preserves the phase interval $[0, 2)$. -/
theorem phaseAntipode_mem_Ico {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 2) :
    phaseAntipode θ ∈ Set.Ico (0 : ℝ) 2 :=
  Metric.phaseAntipode_mem_Ico hθ

/-- The antipode map `phaseAntipode` is an involution on $[0, 2)$. -/
theorem phaseAntipode_involutive {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 2) :
    phaseAntipode (phaseAntipode θ) = θ :=
  Metric.phaseAntipode_involutive hθ

/-- On $[0, 2)$, `phaseAntipode θ < 1` holds if and only if `1 ≤ θ`. -/
theorem phaseAntipode_lt_one_iff {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 2) :
    phaseAntipode θ < 1 ↔ 1 ≤ θ :=
  Metric.phaseAntipode_lt_one_iff hθ

/-- The antipodal distance between any phase $\theta$ and its antipode `phaseAntipode θ` is $1$. -/
theorem antipodalDist_phaseAntipode (θ : ℝ) : antipodalDist θ (phaseAntipode θ) = 1 :=
  Metric.antipodalPhaseDist_phaseAntipode θ

/-- Shifting the first argument of `antipodalDist` by $+1$ replaces $|\sin|$ by $|\cos|$. -/
theorem antipodalDist_add_one_left (θ z : ℝ) :
    antipodalDist (θ + 1) z = |Real.cos (Real.pi * (θ - z) / 2)| :=
  Metric.antipodalPhaseDist_add_one_left θ z

/-- Shifting the first argument of `antipodalDist` by $-1$ replaces $|\sin|$ by $|\cos|$. -/
theorem antipodalDist_sub_one_left (θ z : ℝ) :
    antipodalDist (θ - 1) z = |Real.cos (Real.pi * (θ - z) / 2)| :=
  Metric.antipodalPhaseDist_sub_one_left θ z

/-- Applying `phaseAntipode` to the first argument of `antipodalDist` replaces $|\sin|$ by
$|\cos|$. -/
theorem antipodalDist_phaseAntipode_left (θ z : ℝ) :
    antipodalDist (phaseAntipode θ) z = |Real.cos (Real.pi * (θ - z) / 2)| :=
  Metric.antipodalPhaseDist_phaseAntipode_left θ z

/-- Pythagorean antipodal identity for $\theta$ and $\theta + 1$:
$\mathrm{d}^\circ(\theta, z)^2 + \mathrm{d}^\circ(\theta + 1, z)^2 = 1$. -/
theorem antipodalDist_sq_add_add_one_sq (θ z : ℝ) :
    antipodalDist θ z ^ 2 + antipodalDist (θ + 1) z ^ 2 = 1 :=
  Metric.antipodalPhaseDist_sq_add_add_one_sq θ z

/-- Pythagorean antipodal identity for $\theta$ and `phaseAntipode θ`:
$\mathrm{d}^\circ(\theta, z)^2 + \mathrm{d}^\circ(\mathrm{phaseAntipode}(\theta), z)^2 = 1$. -/
theorem antipodalDist_sq_add_phaseAntipode_sq (θ z : ℝ) :
    antipodalDist θ z ^ 2 + antipodalDist (phaseAntipode θ) z ^ 2 = 1 :=
  Metric.antipodalPhaseDist_sq_add_phaseAntipode_sq θ z

/-- Pythagorean antipodal identity in the second argument:
$\mathrm{d}^\circ(\theta, r)^2 + \mathrm{d}^\circ(\theta, \mathrm{phaseAntipode}(r))^2 = 1$. -/
theorem antipodalDist_sq_add_phaseAntipode_right_sq (θ r : ℝ) :
    antipodalDist θ r ^ 2 + antipodalDist θ (phaseAntipode r) ^ 2 = 1 :=
  Metric.antipodalPhaseDist_sq_add_phaseAntipode_right_sq θ r

/-- The phase space $[0, 2)$ equipped with the unit antipodal distance metric `antipodalDist`,
re-exporting `Metric.AntipodalCircle`. -/
abbrev PhaseCircle : Type := Metric.AntipodalCircle

/-- Constructor for `PhaseCircle`. -/
abbrev PhaseCircle.mk (θ : ℝ) (hθ : θ ∈ Set.Ico (0 : ℝ) 2) : PhaseCircle :=
  Metric.AntipodalCircle.mk θ hθ

/-- Extensionality for `PhaseCircle`. -/
theorem PhaseCircle.ext {x y : PhaseCircle} (h : x.val = y.val) : x = y :=
  Metric.AntipodalCircle.ext h

/-- Coordinate extraction for `PhaseCircle.mk`. -/
theorem PhaseCircle.val_mk (θ : ℝ) (hθ : θ ∈ Set.Ico (0 : ℝ) 2) :
    (PhaseCircle.mk θ hθ).val = θ :=
  Metric.AntipodalCircle.val_mk θ hθ

/-- Distance formula on `PhaseCircle`. -/
theorem PhaseCircle.dist_eq (x y : PhaseCircle) : dist x y = antipodalDist x.val y.val :=
  Metric.AntipodalCircle.dist_eq x y

/-- The antipode involution on `PhaseCircle`. -/
noncomputable abbrev PhaseCircle.antipode (x : PhaseCircle) : PhaseCircle :=
  Metric.AntipodalCircle.antipode x

/-- Coordinate formula for `PhaseCircle.antipode`. -/
theorem PhaseCircle.antipode_val (x : PhaseCircle) :
    (PhaseCircle.antipode x).val = phaseAntipode x.val :=
  Metric.AntipodalCircle.antipode_val x

/-- `PhaseCircle.antipode` is an involution. -/
theorem PhaseCircle.antipode_antipode (x : PhaseCircle) :
    x.antipode.antipode = x :=
  Metric.AntipodalCircle.antipode_antipode x

/-- Every point `x : PhaseCircle` and its antipode `x.antipode` form an antipodal pair at distance
$1$. -/
theorem isAntipodalPair_phaseCircle_antipode (x : PhaseCircle) :
    IsAntipodalPair x x.antipode :=
  Metric.isAntipodalPair_antipodalCircle_antipode x

/-- `PhaseCircle` equipped with `antipodalDist` is an antipodal metric space. -/
theorem isAntipodalSpace_phaseCircle : IsAntipodalSpace PhaseCircle :=
  Metric.isAntipodalSpace_antipodalCircle

/-- The canonical antipode map `isAntipodalSpace_phaseCircle.antipode` coincides with
`PhaseCircle.antipode`. -/
theorem isAntipodalSpace_phaseCircle_antipode_eq (x : PhaseCircle) :
    isAntipodalSpace_phaseCircle.antipode x = x.antipode :=
  Metric.isAntipodalSpace_antipodalCircle_antipode_eq x

/-- The extended metric diameter of `PhaseCircle` under `antipodalDist` is $1$. -/
theorem ediam_phaseCircle : Metric.ediam (Set.univ : Set PhaseCircle) = 1 :=
  Metric.ediam_antipodalCircle

/-- The real metric diameter of `PhaseCircle` under `antipodalDist` is $1$. -/
theorem diam_phaseCircle : Metric.diam (Set.univ : Set PhaseCircle) = 1 :=
  Metric.diam_antipodalCircle

/-- Canonical bijection between `PhaseCircle` (`[0, 2)`) and Mathlib's additive circle
`AddCircle (2 : ℝ) = ℝ ⧸ ℤ ∙ 2`, constructed from `QuotientAddGroup.equivIcoMod`. -/
noncomputable def phaseCircleEquivAddCircle : PhaseCircle ≃ AddCircle (2 : ℝ) where
  toFun x := (x.val : AddCircle (2 : ℝ))
  invFun y :=
    let z := QuotientAddGroup.equivIcoMod (two_pos : (0 : ℝ) < 2) (0 : ℝ) y
    PhaseCircle.mk z.1 (by simpa [zero_add] using z.2)
  left_inv x := by
    apply PhaseCircle.ext
    change (QuotientAddGroup.equivIcoMod (two_pos : (0 : ℝ) < 2) (0 : ℝ)
      (x.val : AddCircle (2 : ℝ))).1 = x.val
    rw [QuotientAddGroup.equivIcoMod_coe]
    exact (toIcoMod_eq_self (two_pos : (0 : ℝ) < 2)).mpr (by simpa [zero_add] using x.val_mem_Ico)
  right_inv y := by
    exact (QuotientAddGroup.equivIcoMod (two_pos : (0 : ℝ) < 2) (0 : ℝ)).symm_apply_apply y

/-- Forward map of `phaseCircleEquivAddCircle` sends `x : PhaseCircle` to its quotient class in
`AddCircle (2 : ℝ)`. -/
@[simp, grind =]
theorem phaseCircleEquivAddCircle_apply (x : PhaseCircle) :
    phaseCircleEquivAddCircle x = (x.val : AddCircle (2 : ℝ)) := by
  rfl

/-- Inverse map of `phaseCircleEquivAddCircle` sends `y : AddCircle (2 : ℝ)` to its canonical
representative in `[0, 2)` via `QuotientAddGroup.equivIcoMod`. -/
@[simp, grind =]
theorem phaseCircleEquivAddCircle_symm_apply (y : AddCircle (2 : ℝ)) :
    (phaseCircleEquivAddCircle.symm y).val =
      (QuotientAddGroup.equivIcoMod (two_pos : (0 : ℝ) < 2) (0 : ℝ) y).val := by
  rfl

/-- Under `phaseCircleEquivAddCircle`, the antipode involution `PhaseCircle.antipode` corresponds to
half-period translation by `1` on `AddCircle (2 : ℝ)`. -/
theorem phaseCircleEquivAddCircle_antipode (x : PhaseCircle) :
    phaseCircleEquivAddCircle x.antipode =
      phaseCircleEquivAddCircle x + ((1 : ℝ) : AddCircle (2 : ℝ)) := by
  rw [phaseCircleEquivAddCircle_apply, phaseCircleEquivAddCircle_apply, PhaseCircle.antipode_val,
    phaseAntipode_def]
  split_ifs with hlt
  · rw [AddCircle.coe_add]
  · have hsub : x.val - 1 = x.val + 1 - 2 := by ring
    rw [hsub, AddCircle.coe_sub, AddCircle.coe_add, AddCircle.coe_period, sub_zero]

/-- For every positive scale `r > 0`, the shortest circular arc-length metric `PhaseCircleArc r`
(`circleArcDist r`) is not an antipodal metric space in the sense of Definition 11
(`IsAntipodalSpace`), witnessing the divergence between the arc-length description in Fig. 1c /
line 353 and the chordal metric `antipodalDist` in line 365 / Definition 11 of `arXiv:2603.00401v3`.
-/
theorem not_isAntipodalSpace_phaseCircleArc {r : ℝ} (hr : 0 < r) :
    ¬ IsAntipodalSpace (PhaseCircleArc r) := by
  intro h
  rw [isAntipodalSpace_iff] at h
  let x₀ : PhaseCircleArc r := ⟨0, ⟨le_rfl, by norm_num⟩⟩
  have hx₀ : x₀.val = 0 := rfl
  obtain ⟨y, hy⟩ := (isAntipodePoint_iff).mp (h x₀)
  rw [isAntipodalPair_iff] at hy
  have hy0 : 0 ≤ y.val := y.val_mem_Ico.1
  have hy2 : y.val < 2 := y.val_mem_Ico.2
  rcases eq_or_lt_of_le hy0 with hy_zero | hy_pos
  · let z : PhaseCircleArc r := ⟨1, ⟨by norm_num, by norm_num⟩⟩
    have hzval : z.val = 1 := rfl
    have hz := hy z
    have hdxy : dist x₀ y = 0 := by
      rw [PhaseCircleArc.dist_eq, circleArcDist_def, hx₀, ← hy_zero]
      norm_num
    have hdxz : dist x₀ z = r := by
      rw [PhaseCircleArc.dist_eq, circleArcDist_def, hx₀, hzval]
      norm_num
    have hdyz : dist y z = r := by
      rw [PhaseCircleArc.dist_eq, circleArcDist_def, ← hy_zero, hzval]
      norm_num
    rw [hdxy, hdxz, hdyz] at hz
    nlinarith [sq_pos_of_pos hr]
  · rcases le_or_gt y.val 1 with hy_le | hy_gt
    · let z : PhaseCircleArc r := ⟨y.val / 2, ⟨by linarith, by linarith⟩⟩
      have hzval : z.val = y.val / 2 := rfl
      have hz := hy z
      have hdxy : dist x₀ y = r * y.val := by
        rw [PhaseCircleArc.dist_eq, circleArcDist_def, hx₀, zero_sub, abs_neg, abs_of_pos hy_pos,
          min_eq_left (by linarith)]
      have hdxz : dist x₀ z = r * (y.val / 2) := by
        rw [PhaseCircleArc.dist_eq, circleArcDist_def, hx₀, hzval, zero_sub, abs_neg,
          abs_of_pos (by linarith), min_eq_left (by linarith)]
      have hdyz : dist y z = r * (y.val / 2) := by
        rw [PhaseCircleArc.dist_eq, circleArcDist_def, hzval]
        have hsub : y.val - y.val / 2 = y.val / 2 := by ring
        rw [hsub, abs_of_pos (by linarith), min_eq_left (by linarith)]
      rw [hdxy, hdxz, hdyz] at hz
      nlinarith [sq_pos_of_pos (mul_pos hr hy_pos)]
    · let z : PhaseCircleArc r := ⟨(y.val + 2) / 2, ⟨by linarith, by linarith⟩⟩
      have hzval : z.val = (y.val + 2) / 2 := rfl
      have hz := hy z
      have hdxy : dist x₀ y = r * (2 - y.val) := by
        rw [PhaseCircleArc.dist_eq, circleArcDist_def, hx₀, zero_sub, abs_neg, abs_of_pos hy_pos,
          min_eq_right (by linarith)]
      have hdxz : dist x₀ z = r * ((2 - y.val) / 2) := by
        rw [PhaseCircleArc.dist_eq, circleArcDist_def, hx₀, hzval, zero_sub, abs_neg,
          abs_of_pos (by linarith), min_eq_right (by linarith)]
        ring
      have hdyz : dist y z = r * ((2 - y.val) / 2) := by
        rw [PhaseCircleArc.dist_eq, circleArcDist_def, hzval]
        have hsub : y.val - (y.val + 2) / 2 = -((2 - y.val) / 2) := by ring
        rw [hsub, abs_neg, abs_of_pos (by linarith), min_eq_left (by linarith)]
      rw [hdxy, hdxz, hdyz] at hz
      nlinarith [sq_pos_of_pos (mul_pos hr (sub_pos.mpr hy2))]

end Papers.arxiv_2603_00401
