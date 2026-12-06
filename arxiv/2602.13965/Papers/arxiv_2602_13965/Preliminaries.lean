module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tien-Son Pham, "The local minimality of
   differentiable functions", arXiv:2602.13965, https://arxiv.org/abs/2602.13965v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.LimitingSumRule
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Preliminaries and Subdifferentials on Euclidean Space

This module formalizes Section 2 of Tien-Son Pham, *"The local minimality of differentiable
functions"*, `arXiv:2602.13965v1`, under standard Lean axioms on `EuclideanSpace ℝ (Fin n)`.
Taylor polynomials, horn-neighbourhoods, `Σ`-flat perturbations, and Lemma 3.1
are formalized in `Papers.arxiv_2602_13965.TaylorFlatness`.

## Main declarations

- **Set distance, local closedness, and extended-real functions**:
  - `Papers.arxiv_2602_13965.edistToSet`, `edistToSet_empty`, `edistToSet_of_nonempty`,
    `infDist_eq_sInf_norm_sub_of_nonempty`: extended-real distance `dist(x, Ω)` taking value `⊤`
    on `∅` and agreeing with `Metric.infDist x Ω` on nonempty sets `Ω`.
  - `Papers.arxiv_2602_13965.IsLocallyClosedAt`, `isLocallyClosedAt_iff_exists_closedBall`:
    local closedness of `Ω ⊆ ℝ^n` at `x`.
  - `Papers.arxiv_2602_13965.effectiveDomain`, `Papers.arxiv_2602_13965.IsProperExtended`,
    `lowerSemicontinuous_iff_forall_le_liminf`: effective domain, properness, and `liminf`
    characterization of lower semicontinuity on `ℝ^n → EReal`.
- **Fréchet and Mordukhovich limiting subdifferentials on `ℝ^n`**:
  - `Papers.arxiv_2602_13965.frechetSubdiffRn`, `Papers.arxiv_2602_13965.limitingSubdiffRn`,
    `Papers.arxiv_2602_13965.frechetSubdiffReal`,
    `Papers.arxiv_2602_13965.limitingSubdiffReal`: primal Euclidean Fréchet and limiting
    subdifferentials bridging `VariationalAnalysis.innerFrechetSubdiff` and
    `VariationalAnalysis.innerLimitingSubdiff`, with `liminf` difference-quotient and sequential
    cluster-point characterizations (`mem_frechetSubdiffRn_iff_liminf`,
    `mem_frechetSubdiffReal_iff_liminf`, `mem_limitingSubdiffRn_iff_exists_seq`,
    `mem_limitingSubdiffRn_iff_mapClusterPt`).
  - `Papers.arxiv_2602_13965.frechetSubdiffReal_eq_singleton_gradient_of_contDiffAt`,
    `Papers.arxiv_2602_13965.limitingSubdiffReal_eq_singleton_gradient_of_contDiffAt`:
    collapse to `{gradient f x}` for `C¹` functions.
  - `Papers.arxiv_2602_13965.exists_mem_ball_frechetSubdiffRn_nonempty`,
    `Papers.arxiv_2602_13965.effectiveDomain_subset_closure_frechetSubdiffRn_nonempty`:
    density of points with nonempty Fréchet (and limiting) subdifferential in `effectiveDomain f`.
  - `Papers.arxiv_2602_13965.limitingSubdiffReal_norm_sub`: exact formula for
    `∂‖· - xBar‖(x)` (`closedBall 0 1` at `x = xBar`, `{‖x - xBar‖⁻¹ • (x - xBar)}` for
    `x ≠ xBar`).
  - `Papers.arxiv_2602_13965.zero_mem_limitingSubdiffReal_of_isLocalMinOn`,
    `Papers.arxiv_2602_13965.zero_mem_limitingSubdiffReal_of_isLocalMin`: Fermat optimality rule
    on open subsets `U ⊆ ℝ^n` and on `ℝ^n`.
  - `Papers.arxiv_2602_13965.limitingSubdiffReal_sum_subset`,
    `Papers.arxiv_2602_13965.limitingSubdiffReal_add_subset`,
    `Papers.arxiv_2602_13965.limitingSubdiffReal_add_of_contDiffAt`: finite and binary limiting
    subdifferential sum rules under local lower semicontinuity around `xBar` and local
    Lipschitzness of all but one summand, together with the explicit `ℝ^n` (`n ≥ 1`) counterexample
    `exists_counterexample_sum_rule_pointwise_lsc` showing pointwise lower semicontinuity at `xBar`
    alone is insufficient.

## Source correspondence

- Section 2.1 (lines 122–137): `edistToSet`, `IsLocallyClosedAt`, `effectiveDomain`,
  `IsProperExtended`, `lowerSemicontinuous_iff_forall_le_liminf`.
- Section 2.2, Definition 2.1 & Remark 2.2 (lines 143–158): `frechetSubdiffRn`,
  `limitingSubdiffRn`, `frechetSubdiffReal`, `limitingSubdiffReal`,
  `mem_frechetSubdiffRn_iff_liminf`, `mem_limitingSubdiffRn_iff_mapClusterPt`,
  `frechetSubdiffReal_eq_singleton_gradient_of_contDiffAt`,
  `limitingSubdiffReal_eq_singleton_gradient_of_contDiffAt`,
  `exists_mem_ball_frechetSubdiffRn_nonempty`,
  `effectiveDomain_subset_closure_frechetSubdiffRn_nonempty`.
- Section 2.2, Lemma 2.3 (lines 163–172): `limitingSubdiffReal_norm_sub_self`,
  `limitingSubdiffReal_norm_sub_of_ne`, `limitingSubdiffReal_norm_sub`.
- Section 2.2, Lemma 2.4 (lines 174–176):
  `zero_mem_limitingSubdiffReal_of_isLocalMinOn`, `zero_mem_limitingSubdiffReal_of_isLocalMin`,
  `zero_mem_limitingSubdiffRn_extend_of_isLocalMin`.
- Section 2.2, Lemma 2.5 (lines 178–183): `limitingSubdiffReal_sum_subset`,
  `limitingSubdiffReal_sum_subset_of_exists`, `limitingSubdiffReal_add_subset`,
  `limitingSubdiffReal_add_of_contDiffAt`.

## Formalization Notes

- **Lemma 2.5 (line 179, `arXiv:2602.13965v1`)**: The statement assumes each
  `f_i` is *"lower semicontinuous at `\overline{x}`"* rather than lower semicontinuous in a
  neighbourhood of `\overline{x}` (contrasting *"at `\overline{x}`"* with *"around
  `\overline{x}`"* in the same sentence). Pointwise lower semicontinuity at `\overline{x}` alone
  does not imply the sum rule: `exists_counterexample_sum_rule_pointwise_lsc` exhibits functions
  `f₁, f₂ : ℝ^n → ℝ` (`n ≥ 1`) with `f₁` continuous at `0` and `f₂` locally Lipschitz at `0` such
  that `0 ∈ ∂(f₁ + f₂)(0)` while `∂f₁(0) = ∅`. Strengthening the hypothesis on the non-Lipschitz
  summand to lower semicontinuity on a neighbourhood of `\overline{x}` restores the inclusion
  (`limitingSubdiffReal_sum_subset`), and holds in all applications in Section 3 (where the
  summands are `C^r` around `\overline{x}`).
-/

public section

open Filter Set Asymptotics
open scoped Topology NNReal Pointwise InnerProductSpace ContDiff ENNReal

namespace Papers.arxiv_2602_13965

/-! ### Private Helpers -/

private lemma toDual_eq_innerSL {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (g : H) : InnerProductSpace.toDual ℝ H g = innerSL ℝ g := by
  ext v; rfl

/-! ### Section 2.1: Set Distance, Local Closedness, and Extended-Real Functions -/

/-- Extended-real distance `dist(x, Ω) = ⨅ y ∈ Ω, ‖x - y‖` from `x : EuclideanSpace ℝ (Fin n)` to
`Ω ⊆ EuclideanSpace ℝ (Fin n)`, taking value `⊤` when `Ω = ∅`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def edistToSet {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  ⨅ y ∈ Ω, ENNReal.ofReal ‖x - y‖

/-- Definitional unfolding of `edistToSet`. -/
theorem edistToSet_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    edistToSet x Ω = ⨅ y ∈ Ω, ENNReal.ofReal ‖x - y‖ := rfl

/-- `edistToSet` coincides with `Metric.infEDist` on `EuclideanSpace ℝ (Fin n)`. -/
theorem edistToSet_eq_infEDist {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    edistToSet x Ω = Metric.infEDist x Ω := by
  rw [edistToSet_def, Metric.infEDist]
  congr with y
  simp [edist_dist, dist_eq_norm]

/-- On the empty set, `edistToSet x ∅ = ⊤`. -/
@[simp, grind =]
theorem edistToSet_empty {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    edistToSet x ∅ = ⊤ := by
  rw [edistToSet_eq_infEDist, Metric.infEDist_empty]

/-- On a nonempty set `Ω`, `edistToSet x Ω` equals `ENNReal.ofReal (Metric.infDist x Ω)`. -/
@[simp, grind =]
theorem edistToSet_of_nonempty {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : Ω.Nonempty) :
    edistToSet x Ω = ENNReal.ofReal (Metric.infDist x Ω) := by
  rw [edistToSet_eq_infEDist, Metric.infDist, ENNReal.ofReal_toReal (Metric.infEDist_ne_top hΩ)]

/-- On a nonempty set `Ω`, `Metric.infDist x Ω` equals `sInf ((fun y ↦ ‖x - y‖) '' Ω)`. -/
@[simp, grind =]
theorem infDist_eq_sInf_norm_sub_of_nonempty {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : Ω.Nonempty) :
    Metric.infDist x Ω = sInf ((fun y ↦ ‖x - y‖) '' Ω) := by
  have heq : (fun y ↦ ‖x - y‖) '' Ω = (dist x ·) '' Ω := by
    ext r; simp [dist_eq_norm]
  rw [heq, ← (Metric.isGLB_infDist hΩ).csInf_eq (hΩ.image _)]

/-- A set `Ω ⊆ EuclideanSpace ℝ (Fin n)` is locally closed at `x` if `Ω ∩ V` is closed for some
closed neighbourhood `V` of `x`. -/
@[nolint defsWithUnderscore]
def IsLocallyClosedAt {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ V ∈ 𝓝 x, IsClosed V ∧ IsClosed (Ω ∩ V)

/-- Definitional unfolding of `IsLocallyClosedAt`. -/
theorem isLocallyClosedAt_def {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    IsLocallyClosedAt Ω x ↔ ∃ V ∈ 𝓝 x, IsClosed V ∧ IsClosed (Ω ∩ V) := Iff.rfl

/-- Membership-style iff unfolding for `IsLocallyClosedAt`. -/
@[simp, grind =]
theorem isLocallyClosedAt_iff {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} :
    IsLocallyClosedAt Ω x ↔ ∃ V ∈ 𝓝 x, IsClosed V ∧ IsClosed (Ω ∩ V) := Iff.rfl

/-- Equivalence between `IsLocallyClosedAt Ω x` and closedness of `Ω ∩ Metric.closedBall x r` for
some radius `r > 0`. -/
theorem isLocallyClosedAt_iff_exists_closedBall {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} :
    IsLocallyClosedAt Ω x ↔ ∃ r > (0 : ℝ), IsClosed (Ω ∩ Metric.closedBall x r) := by
  constructor
  · rintro ⟨V, hV, _, hΩV⟩
    obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.1 hV
    refine ⟨r₀ / 2, half_pos hr₀, ?_⟩
    have hsub : Metric.closedBall x (r₀ / 2) ⊆ V :=
      (Metric.closedBall_subset_ball (half_lt_self hr₀)).trans hball
    have hinter : Ω ∩ Metric.closedBall x (r₀ / 2) =
        (Ω ∩ V) ∩ Metric.closedBall x (r₀ / 2) := by
      ext y
      exact ⟨fun ⟨hyΩ, hyB⟩ ↦ ⟨⟨hyΩ, hsub hyB⟩, hyB⟩, fun ⟨⟨hyΩ, _⟩, hyB⟩ ↦ ⟨hyΩ, hyB⟩⟩
    rw [hinter]
    exact hΩV.inter Metric.isClosed_closedBall
  · rintro ⟨r, hr, hcl⟩
    exact ⟨Metric.closedBall x r, Metric.closedBall_mem_nhds x hr, Metric.isClosed_closedBall, hcl⟩

/-- Every globally closed set `Ω` is locally closed at every point `x`. -/
theorem IsLocallyClosedAt.of_isClosed {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsClosed Ω) (x : EuclideanSpace ℝ (Fin n)) :
    IsLocallyClosedAt Ω x :=
  ⟨Set.univ, univ_mem, isClosed_univ, by simpa using hΩ⟩

/-- Effective domain `{x | f x < ⊤}` of an extended-real function `f : ℝ^n → EReal`. -/
@[expose, nolint defsWithUnderscore]
def effectiveDomain {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | f x < ⊤}

/-- Definitional unfolding of `effectiveDomain`. -/
theorem effectiveDomain_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal) :
    effectiveDomain f = {x | f x < ⊤} := rfl

/-- Membership characterization for `effectiveDomain`. -/
@[simp, grind =]
theorem mem_effectiveDomain_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ effectiveDomain f ↔ f x < ⊤ := Iff.rfl

/-- An extended-real function `f : ℝ^n → EReal` taking values in `ℝ ∪ {∞}` (`∀ x, f x ≠ ⊥`) is
proper if its effective domain is nonempty. -/
@[nolint defsWithUnderscore]
def IsProperExtended {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal) : Prop :=
  (∀ x, f x ≠ ⊥) ∧ (effectiveDomain f).Nonempty

/-- Definitional unfolding of `IsProperExtended`. -/
theorem isProperExtended_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal) :
    IsProperExtended f ↔ (∀ x, f x ≠ ⊥) ∧ (effectiveDomain f).Nonempty := Iff.rfl

/-- Equivalence characterization for `IsProperExtended`. -/
@[simp, grind =]
theorem isProperExtended_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal} :
    IsProperExtended f ↔ (∀ x, f x ≠ ⊥) ∧ (effectiveDomain f).Nonempty := Iff.rfl

/-- Equivalence between Mathlib's `LowerSemicontinuous f` and the pointwise `liminf` inequality
`∀ x, f x ≤ liminf f (𝓝 x)` for extended-real functions on `ℝ^n`. -/
theorem lowerSemicontinuous_iff_forall_le_liminf {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EReal} :
    LowerSemicontinuous f ↔ ∀ x, f x ≤ Filter.liminf f (𝓝 x) :=
  lowerSemicontinuous_iff_le_liminf

/-! ### Section 2.2: Fréchet and Limiting Subdifferentials on Euclidean Space -/

/-- Primal Fréchet subdifferential `widehat{∂} f(x)` of `f : ℝ^n → EReal` at `x`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def frechetSubdiffRn {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal)
    (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  VariationalAnalysis.innerFrechetSubdiff f x

/-- Definitional unfolding of `frechetSubdiffRn`. -/
theorem frechetSubdiffRn_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal)
    (x : EuclideanSpace ℝ (Fin n)) :
    frechetSubdiffRn f x = VariationalAnalysis.innerFrechetSubdiff f x := rfl

/-- Membership characterization for `frechetSubdiffRn`. -/
@[simp, grind =]
theorem mem_frechetSubdiffRn_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal}
    {x v : EuclideanSpace ℝ (Fin n)} :
    v ∈ frechetSubdiffRn f x ↔ v ∈ VariationalAnalysis.innerFrechetSubdiff f x := Iff.rfl

/-- Outside `effectiveDomain f`, `frechetSubdiffRn f x` is empty. -/
theorem frechetSubdiffRn_of_notMem_effectiveDomain {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EReal} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ effectiveDomain f) :
    frechetSubdiffRn f x = ∅ := by
  have htop : f x = ⊤ := top_unique (not_lt.1 hx)
  refine eq_empty_of_forall_notMem fun v hv ↦ ?_
  exact (VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos.1 hv).2.1 htop

/-- Primal Mordukhovich limiting subdifferential `∂ f(x)` of `f : ℝ^n → EReal` at `x`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def limitingSubdiffRn {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal)
    (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  VariationalAnalysis.innerLimitingSubdiff f x

/-- Definitional unfolding of `limitingSubdiffRn`. -/
theorem limitingSubdiffRn_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal)
    (x : EuclideanSpace ℝ (Fin n)) :
    limitingSubdiffRn f x = VariationalAnalysis.innerLimitingSubdiff f x := rfl

/-- Membership characterization for `limitingSubdiffRn`. -/
@[simp, grind =]
theorem mem_limitingSubdiffRn_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal}
    {x v : EuclideanSpace ℝ (Fin n)} :
    v ∈ limitingSubdiffRn f x ↔ v ∈ VariationalAnalysis.innerLimitingSubdiff f x := Iff.rfl

/-- Every Fréchet subgradient belongs to the limiting subdifferential. -/
theorem frechetSubdiffRn_subset_limitingSubdiffRn {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EReal) (x : EuclideanSpace ℝ (Fin n)) :
    frechetSubdiffRn f x ⊆ limitingSubdiffRn f x :=
  VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff f x

/-- Primal Fréchet subdifferential of a real-valued function `f : ℝ^n → ℝ` at `x`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def frechetSubdiffReal {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  frechetSubdiffRn (fun y ↦ (f y : EReal)) x

/-- Definitional unfolding of `frechetSubdiffReal`. -/
theorem frechetSubdiffReal_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    frechetSubdiffReal f x = frechetSubdiffRn (fun y ↦ (f y : EReal)) x := rfl

/-- Membership characterization for `frechetSubdiffReal`. -/
@[simp, grind =]
theorem mem_frechetSubdiffReal_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x v : EuclideanSpace ℝ (Fin n)} :
    v ∈ frechetSubdiffReal f x ↔
      v ∈ VariationalAnalysis.innerFrechetSubdiff (fun y ↦ (f y : EReal)) x := Iff.rfl

/-- Primal Mordukhovich limiting subdifferential of a real-valued function `f : ℝ^n → ℝ` at `x`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def limitingSubdiffReal {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  limitingSubdiffRn (fun y ↦ (f y : EReal)) x

/-- Definitional unfolding of `limitingSubdiffReal`. -/
theorem limitingSubdiffReal_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    limitingSubdiffReal f x = limitingSubdiffRn (fun y ↦ (f y : EReal)) x := rfl

/-- Membership characterization for `limitingSubdiffReal`. -/
@[simp, grind =]
theorem mem_limitingSubdiffReal_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x v : EuclideanSpace ℝ (Fin n)} :
    v ∈ limitingSubdiffReal f x ↔
      v ∈ VariationalAnalysis.innerLimitingSubdiff (fun y ↦ (f y : EReal)) x := Iff.rfl

/-- Inclusion of `frechetSubdiffReal` in `limitingSubdiffReal`. -/
theorem frechetSubdiffReal_subset_limitingSubdiffReal {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    frechetSubdiffReal f x ⊆ limitingSubdiffReal f x :=
  frechetSubdiffRn_subset_limitingSubdiffRn _ x

/-- Local neighbourhood invariance of `frechetSubdiffRn`. -/
theorem frechetSubdiffRn_congr_nhds {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → EReal}
    {x : EuclideanSpace ℝ (Fin n)} (hfg : f =ᶠ[𝓝 x] g) :
    frechetSubdiffRn f x = frechetSubdiffRn g x := by
  ext v
  simp only [mem_frechetSubdiffRn_iff, VariationalAnalysis.mem_innerFrechetSubdiff_iff,
    VariationalAnalysis.mem_frechetSubdiff_iff, hfg.eq_of_nhds]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦
    eventually_congr (hfg.mono fun _ hy ↦ by rw [hy])

/-- Local neighbourhood invariance of `limitingSubdiffRn`. -/
theorem limitingSubdiffRn_congr_nhds {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → EReal}
    {x : EuclideanSpace ℝ (Fin n)} (hfg : f =ᶠ[𝓝 x] g) :
    limitingSubdiffRn f x = limitingSubdiffRn g x :=
  VariationalAnalysis.innerLimitingSubdiff_congr_nhds hfg

/-- Local neighbourhood invariance of `frechetSubdiffReal`. -/
theorem frechetSubdiffReal_congr_nhds {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hfg : f =ᶠ[𝓝 x] g) :
    frechetSubdiffReal f x = frechetSubdiffReal g x :=
  frechetSubdiffRn_congr_nhds (hfg.mono fun _ hy ↦ congrArg Real.toEReal hy)

/-- Local neighbourhood invariance of `limitingSubdiffReal`. -/
theorem limitingSubdiffReal_congr_nhds {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hfg : f =ᶠ[𝓝 x] g) :
    limitingSubdiffReal f x = limitingSubdiffReal g x :=
  limitingSubdiffRn_congr_nhds (hfg.mono fun _ hy ↦ congrArg Real.toEReal hy)

/-- Difference-quotient `liminf` characterization of `frechetSubdiffRn` for extended-real functions
`f : ℝ^n → EReal` avoiding `⊥`. -/
theorem mem_frechetSubdiffRn_iff_liminf {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal}
    {x v : EuclideanSpace ℝ (Fin n)} (hf_bot : ∀ y, f y ≠ ⊥) :
    v ∈ frechetSubdiffRn f x ↔
      x ∈ effectiveDomain f ∧
        (0 : EReal) ≤ Filter.liminf
          (fun y ↦ ((‖y - x‖⁻¹ : ℝ) : EReal) *
            (f y - (((f x).toReal + ⟪v, y - x⟫_ℝ : ℝ) : EReal))) (𝓝[≠] x) := by
  rw [mem_frechetSubdiffRn_iff, VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos,
    mem_effectiveDomain_iff]
  refine ⟨fun ⟨_, htop, hball⟩ ↦ ⟨lt_top_iff_ne_top.2 htop, ?_⟩, fun ⟨hlt, hlim⟩ ↦ ?_⟩
  · refine (le_liminf_iff (by isBoundedDefault) (by isBoundedDefault)).2 fun a ha ↦ ?_
    obtain ⟨ε, hε0, haε⟩ : ∃ ε < (0 : ℝ), a ≤ (ε : EReal) := by
      cases a using EReal.rec with
      | bot => exact ⟨-1, by norm_num, bot_le⟩
      | top => exact False.elim (lt_irrefl _ (ha.trans_le le_top))
      | coe r => exact ⟨r, EReal.coe_lt_coe_iff.1 ha, le_rfl⟩
    obtain ⟨δ, hδ, hd⟩ := hball (-ε / 2) (by linarith)
    refine eventually_nhdsWithin_iff.2 ?_
    filter_upwards [Metric.ball_mem_nhds x hδ] with y hy hyx
    have hpos : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx)
    have h1 := hd y (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
    cases hfy : f y with
    | bot => exact False.elim (hf_bot y hfy)
    | top =>
      rw [EReal.top_sub_coe, EReal.coe_mul_top_of_pos (inv_pos.2 hpos)]
      exact lt_of_le_of_lt haε (EReal.coe_lt_top _)
    | coe r =>
      have h1' : (((f x).toReal + ⟪v, y - x⟫_ℝ - (-ε / 2) * ‖y - x‖ : ℝ) : EReal) ≤
          (r : EReal) := by
        simpa [hfy] using h1
      rw [EReal.coe_le_coe_iff] at h1'
      rw [← EReal.coe_sub, ← EReal.coe_mul]
      refine lt_of_le_of_lt haε (EReal.coe_lt_coe_iff.2 ?_)
      have hsub : (ε / 2) * ‖y - x‖ ≤ r - ((f x).toReal + ⟪v, y - x⟫_ℝ) := by linarith
      have hm := mul_le_mul_of_nonneg_left hsub (inv_pos.2 hpos).le
      have hcancel : ‖y - x‖⁻¹ * ((ε / 2) * ‖y - x‖) = ε / 2 := by field_simp [hpos.ne']
      linarith
  · refine ⟨hf_bot x, lt_top_iff_ne_top.1 hlt, fun ε hε ↦ ?_⟩
    have hlt0 : ((-ε : ℝ) : EReal) < (0 : EReal) := EReal.coe_lt_coe_iff.2 (by linarith)
    have hev := eventually_lt_of_lt_liminf (hlt0.trans_le hlim) (by isBoundedDefault)
    rw [eventually_nhdsWithin_iff] at hev
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hev
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    rcases eq_or_ne y x with rfl | hyx
    · simp [EReal.coe_toReal (lt_top_iff_ne_top.1 hlt) (hf_bot y)]
    · have hpos : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx)
      have h1 := hball (Metric.mem_ball.2 (by rwa [dist_eq_norm])) hyx
      cases hfy : f y with
      | bot => exact False.elim (hf_bot y hfy)
      | top => exact le_top
      | coe r =>
        rw [hfy, ← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_lt_coe_iff] at h1
        rw [EReal.coe_le_coe_iff]
        have hm := mul_lt_mul_of_pos_left h1 hpos
        have hcancel : ‖y - x‖ * (‖y - x‖⁻¹ * (r - ((f x).toReal + ⟪v, y - x⟫_ℝ))) =
            r - ((f x).toReal + ⟪v, y - x⟫_ℝ) := by
          field_simp [hpos.ne']
        linarith

/-- Difference-quotient `liminf` characterization of `frechetSubdiffReal` for `f : ℝ^n → ℝ`. -/
theorem mem_frechetSubdiffReal_iff_liminf {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x v : EuclideanSpace ℝ (Fin n)} :
    v ∈ frechetSubdiffReal f x ↔
      (0 : EReal) ≤ Filter.liminf
        (fun y ↦ (((f y - f x - ⟪v, y - x⟫_ℝ) / ‖y - x‖ : ℝ) : EReal)) (𝓝[≠] x) := by
  have hf_bot : ∀ y, ((f y : EReal)) ≠ ⊥ := fun y ↦ EReal.coe_ne_bot _
  rw [frechetSubdiffReal_def, mem_frechetSubdiffRn_iff_liminf hf_bot]
  simp only [mem_effectiveDomain_iff, EReal.coe_lt_top, true_and, EReal.toReal_coe]
  refine iff_of_eq (congrArg (0 ≤ Filter.liminf · (𝓝[≠] x)) ?_)
  funext y
  rw [← EReal.coe_sub, ← EReal.coe_mul]
  congr 1
  rw [div_eq_inv_mul]
  ring

/-- Sequential characterization of `limitingSubdiffRn`: `v ∈ limitingSubdiffRn f x` iff `f x` is
finite and there exist `u_k → x` with `(f (u_k)).toReal → (f x).toReal` and `d_k ∈ ∂̂ f(u_k)`
converging to `v`. -/
theorem mem_limitingSubdiffRn_iff_exists_seq {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal}
    {x v : EuclideanSpace ℝ (Fin n)} :
    v ∈ limitingSubdiffRn f x ↔ f x ≠ ⊥ ∧ f x ≠ ⊤ ∧
      ∃ (u d : ℕ → EuclideanSpace ℝ (Fin n)), (∀ k, d k ∈ frechetSubdiffRn f (u k)) ∧
        Tendsto u atTop (𝓝 x) ∧ Tendsto (fun k ↦ (f (u k)).toReal) atTop (𝓝 (f x).toReal) ∧
        Tendsto d atTop (𝓝 v) :=
  VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq

/-- Cluster-point characterization of `limitingSubdiffRn`: `v ∈ limitingSubdiffRn f x` iff `f x` is
finite and `v` is a cluster point (`MapClusterPt v atTop d`) of a sequence
`d k ∈ frechetSubdiffRn f (u k)` with `u k → x` and `(f (u k)).toReal → (f x).toReal`. -/
theorem mem_limitingSubdiffRn_iff_mapClusterPt {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal}
    {x v : EuclideanSpace ℝ (Fin n)} :
    v ∈ limitingSubdiffRn f x ↔ f x ≠ ⊥ ∧ f x ≠ ⊤ ∧
      ∃ (u d : ℕ → EuclideanSpace ℝ (Fin n)), (∀ k, d k ∈ frechetSubdiffRn f (u k)) ∧
        Tendsto u atTop (𝓝 x) ∧ Tendsto (fun k ↦ (f (u k)).toReal) atTop (𝓝 (f x).toReal) ∧
        MapClusterPt v atTop d := by
  rw [mem_limitingSubdiffRn_iff_exists_seq]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨u, d, hmem, hu, hval, hd⟩
    exact ⟨u, d, hmem, hu, hval, hd.mapClusterPt⟩
  · rintro ⟨u, d, hmem, hu, hval, hcl⟩
    obtain ⟨φ, hφ_mono, hφ_lim⟩ := hcl.tendsto_subseq
    exact ⟨u ∘ φ, d ∘ φ, fun k ↦ hmem (φ k), hu.comp hφ_mono.tendsto_atTop,
      hval.comp hφ_mono.tendsto_atTop, hφ_lim⟩

/-- If `f : ℝ^n → ℝ` is `C¹` at `x`, then `frechetSubdiffReal f x = {gradient f x}`. -/
theorem frechetSubdiffReal_eq_singleton_gradient_of_contDiffAt {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 1 f x) :
    frechetSubdiffReal f x = {gradient f x} := by
  ext v
  rw [mem_frechetSubdiffReal_iff, VariationalAnalysis.mem_innerFrechetSubdiff_iff,
    (hf.differentiableAt one_ne_zero).hasFDerivAt.frechetSubdiff_coe_eq_singleton,
    mem_singleton_iff, mem_singleton_iff, ← toDual_eq_innerSL, ← toDual_gradient]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective.eq_iff

/-- If `f : ℝ^n → ℝ` is `C¹` at `x`, then `limitingSubdiffReal f x = {gradient f x}`. -/
theorem limitingSubdiffReal_eq_singleton_gradient_of_contDiffAt {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 1 f x) :
    limitingSubdiffReal f x = {gradient f x} := by
  ext v
  rw [mem_limitingSubdiffReal_iff, VariationalAnalysis.mem_innerLimitingSubdiff_iff,
    VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt hf,
    mem_singleton_iff, mem_singleton_iff, ← toDual_eq_innerSL, ← toDual_gradient]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective.eq_iff

/-- Subdifferential density in `effectiveDomain f`: for any lower semicontinuous function
`f : ℝ^n → EReal` avoiding `⊥`, every `ε`-ball around a point `x ∈ effectiveDomain f` contains
a point `y ∈ effectiveDomain f` at which `frechetSubdiffRn f y` (and hence `limitingSubdiffRn f y`)
is nonempty. -/
theorem exists_mem_ball_frechetSubdiffRn_nonempty {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EReal} (hf : LowerSemicontinuous f)
    (hf_bot : ∀ z, f z ≠ ⊥) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ effectiveDomain f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ Metric.ball x ε ∩ effectiveDomain f, (frechetSubdiffRn f y).Nonempty := by
  have hx_top : f x ≠ ⊤ := lt_top_iff_ne_top.1 hx
  let r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  let K : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall x r
  have hK_cpt : IsCompact K := isCompact_closedBall x r
  have hbelow : ∃ m : ℝ, ∀ z ∈ K, (m : EReal) ≤ f z := by
    have hK_ne : K.Nonempty := ⟨x, Metric.mem_closedBall_self hr.le⟩
    obtain ⟨z₀, _, hz₀_min⟩ := (hf.lowerSemicontinuousOn K).exists_isMinOn hK_ne hK_cpt
    cases hz0 : f z₀ with
    | bot => exact False.elim (hf_bot z₀ hz0)
    | top => exact ⟨(f x).toReal, fun z hz ↦ by
        have h1 := hz₀_min hz
        rw [hz0] at h1
        exact le_trans le_top h1⟩
    | coe m₀ => exact ⟨m₀, fun z hz ↦ by simpa [hz0] using hz₀_min hz⟩
  obtain ⟨m, hm⟩ := hbelow
  let C : ℝ := max 1 (((f x).toReal - m + 1) / r ^ 2)
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let φ : EuclideanSpace ℝ (Fin n) → EReal := fun z ↦ f z + ((C * ‖z - x‖ ^ 2 : ℝ) : EReal)
  have hφ_lsc : LowerSemicontinuous φ := by
    intro z a ha
    change a < f z + ((C * ‖z - x‖ ^ 2 : ℝ) : EReal) at ha
    rcases eq_or_ne (f z) ⊤ with htop | hntop
    · cases a using EReal.rec with
      | bot =>
        refine Eventually.of_forall fun w ↦ ?_
        change (⊥ : EReal) < f w + ((C * ‖w - x‖ ^ 2 : ℝ) : EReal)
        cases hfw : f w with
        | bot => exact False.elim (hf_bot w hfw)
        | top => rw [EReal.top_add_coe]; exact bot_lt_iff_ne_bot.2 top_ne_bot
        | coe s => rw [← EReal.coe_add]; exact EReal.bot_lt_coe _
      | top => rw [htop, EReal.top_add_coe] at ha; exact False.elim (lt_irrefl _ ha)
      | coe a₀ =>
        let M : ℝ := a₀ + 1 - C * ‖z - x‖ ^ 2
        have hM : (M : EReal) < f z := by rw [htop]; exact EReal.coe_lt_top M
        have hq_cont : Continuous (fun w : EuclideanSpace ℝ (Fin n) ↦ C * ‖w - x‖ ^ 2) :=
          continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)
        filter_upwards [hf z (M : EReal) hM,
          hq_cont.continuousAt.tendsto.eventually
            (Ioi_mem_nhds (sub_lt_self (C * ‖z - x‖ ^ 2) zero_lt_one))] with w hwf hwq
        change (a₀ : EReal) < f w + ((C * ‖w - x‖ ^ 2 : ℝ) : EReal)
        cases hfw : f w with
        | bot => rw [hfw] at hwf; exact False.elim ((EReal.bot_lt_coe M).not_ge hwf.le)
        | top => rw [EReal.top_add_coe]; exact EReal.coe_lt_top a₀
        | coe s =>
          have hwf' : M < s := EReal.coe_lt_coe_iff.1 (by rwa [hfw] at hwf)
          rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
          have hwq' : C * ‖z - x‖ ^ 2 - 1 < C * ‖w - x‖ ^ 2 := hwq
          dsimp [M] at hwf'; linarith
    · have hfz_eq : f z = ((f z).toReal : EReal) := (EReal.coe_toReal hntop (hf_bot z)).symm
      obtain ⟨b, hab, hb⟩ : ∃ b : ℝ, a < (b : EReal) ∧ b < (f z).toReal + C * ‖z - x‖ ^ 2 := by
        cases a using EReal.rec with
        | bot => exact ⟨(f z).toReal + C * ‖z - x‖ ^ 2 - 1, EReal.bot_lt_coe _, by linarith⟩
        | top => rw [hfz_eq, ← EReal.coe_add] at ha; exact False.elim (not_top_lt ha)
        | coe a₀ =>
          rw [hfz_eq, ← EReal.coe_add, EReal.coe_lt_coe_iff] at ha
          exact ⟨(a₀ + ((f z).toReal + C * ‖z - x‖ ^ 2)) / 2,
            EReal.coe_lt_coe_iff.2 (by linarith), by linarith⟩
      let τ : ℝ := ((f z).toReal + C * ‖z - x‖ ^ 2 - b) / 2
      have hτ : 0 < τ := by dsimp [τ]; linarith
      have hf_lt : (((f z).toReal - τ : ℝ) : EReal) < f z := by
        conv_rhs => rw [hfz_eq]
        rw [EReal.coe_lt_coe_iff]; linarith
      have hq_cont : Continuous (fun w : EuclideanSpace ℝ (Fin n) ↦ C * ‖w - x‖ ^ 2) :=
        continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)
      filter_upwards [hf z _ hf_lt,
        hq_cont.continuousAt.tendsto.eventually
          (Ioi_mem_nhds (sub_lt_self (C * ‖z - x‖ ^ 2) hτ))] with w hwf hwq
      change a < f w + ((C * ‖w - x‖ ^ 2 : ℝ) : EReal)
      cases hfw : f w with
      | bot => rw [hfw] at hwf; exact False.elim ((EReal.bot_lt_coe _).not_ge hwf.le)
      | top => rw [EReal.top_add_coe]; exact hab.trans (EReal.coe_lt_top b)
      | coe s =>
        have hwf' : (f z).toReal - τ < s := EReal.coe_lt_coe_iff.1 (by rwa [hfw] at hwf)
        have hwq' : C * ‖z - x‖ ^ 2 - τ < C * ‖w - x‖ ^ 2 := hwq
        exact hab.trans (EReal.coe_lt_coe_iff.2 (by dsimp [τ] at *; linarith))
  obtain ⟨y, hyK, hy_min⟩ :=
    (hφ_lsc.lowerSemicontinuousOn K).exists_isMinOn ⟨x, Metric.mem_closedBall_self hr.le⟩ hK_cpt
  have hy_x : φ y ≤ φ x := hy_min (Metric.mem_closedBall_self hr.le)
  have hfx_eq : φ x = ((f x).toReal : EReal) := by
    simp [φ, EReal.coe_toReal hx_top (hf_bot x)]
  have hy_top : f y ≠ ⊤ := fun htop ↦ by
    have hle : f y + ((C * ‖y - x‖ ^ 2 : ℝ) : EReal) ≤ ((f x).toReal : EReal) :=
      hy_x.trans_eq hfx_eq
    rw [htop, EReal.top_add_coe] at hle
    exact EReal.coe_ne_top _ (top_le_iff.1 hle)
  have hy_dom : y ∈ effectiveDomain f := mem_effectiveDomain_iff.2 (lt_top_iff_ne_top.2 hy_top)
  have hy_lt : ‖y - x‖ < r := by
    by_contra! hge
    have hCr : (f x).toReal + 1 ≤ m + C * ‖y - x‖ ^ 2 := by
      have hCr1 : ((f x).toReal - m + 1) / r ^ 2 ≤ C := le_max_right _ _
      have hCr2 : (f x).toReal - m + 1 ≤ C * r ^ 2 :=
        (div_le_iff₀ (pow_pos hr 2)).1 hCr1
      have hsq : r ^ 2 ≤ ‖y - x‖ ^ 2 := by nlinarith
      nlinarith
    have hle1 : ((f x).toReal + 1 : ℝ) ≤ (f y).toReal + C * ‖y - x‖ ^ 2 := by
      have hm' : m ≤ (f y).toReal := by
        have hmy := hm y hyK
        rwa [← EReal.coe_toReal hy_top (hf_bot y), EReal.coe_le_coe_iff] at hmy
      linarith
    have hle2 : (f y).toReal + C * ‖y - x‖ ^ 2 ≤ (f x).toReal := by
      have h1 : f y + ((C * ‖y - x‖ ^ 2 : ℝ) : EReal) ≤ ((f x).toReal : EReal) :=
        hy_x.trans_eq hfx_eq
      rw [← EReal.coe_toReal hy_top (hf_bot y), ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
      exact h1
    linarith
  have hy_ball : y ∈ Metric.ball x ε :=
    Metric.mem_ball.2 (by rw [dist_eq_norm]; exact hy_lt.trans (half_lt_self hε))
  refine ⟨y, ⟨hy_ball, hy_dom⟩, -(2 * C) • (y - x), ?_⟩
  rw [mem_frechetSubdiffRn_iff, VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos]
  refine ⟨hf_bot y, hy_top, fun τ hτ ↦ ?_⟩
  let δ : ℝ := min (r - ‖y - x‖) (τ / (C + 1))
  have hδ : 0 < δ := lt_min (sub_pos.2 hy_lt) (div_pos hτ (by positivity))
  refine ⟨δ, hδ, fun z hz ↦ ?_⟩
  have hzK : z ∈ K := Metric.mem_closedBall.2 <| by
    rw [dist_eq_norm]
    linarith [norm_sub_le_norm_sub_add_norm_sub z y x, hz.le.trans (min_le_left _ _)]
  have hmin_z : φ y ≤ φ z := hy_min hzK
  cases hfz : f z with
  | bot => exact False.elim (hf_bot z hfz)
  | top => exact le_top
  | coe s =>
    have hmin_z' : ((f y).toReal + C * ‖y - x‖ ^ 2 : ℝ) ≤ s + C * ‖z - x‖ ^ 2 := by
      have h1 : f y + ((C * ‖y - x‖ ^ 2 : ℝ) : EReal) ≤
          (s : EReal) + ((C * ‖z - x‖ ^ 2 : ℝ) : EReal) := by
        simpa [φ, hfz] using hmin_z
      rw [← EReal.coe_toReal hy_top (hf_bot y), ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at h1
      exact h1
    rw [EReal.coe_le_coe_iff]
    have hnorm_sq : ‖z - x‖ ^ 2 = ‖y - x‖ ^ 2 + 2 * ⟪y - x, z - y⟫_ℝ + ‖z - y‖ ^ 2 := by
      have hsplit : z - x = (y - x) + (z - y) := by abel
      rw [hsplit, norm_add_sq_real]
    have hq_err : C * ‖z - y‖ ^ 2 ≤ τ * ‖z - y‖ := by
      have hC_lt : C * ‖z - y‖ ≤ τ := calc
        C * ‖z - y‖ ≤ (C + 1) * ‖z - y‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ ≤ (C + 1) * (τ / (C + 1)) :=
          mul_le_mul_of_nonneg_left (hz.le.trans (min_le_right _ _)) (by positivity)
        _ = τ := mul_div_cancel₀ _ (by positivity)
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hC_lt (norm_nonneg _)
    have hlin : ⟪-(2 * C) • (y - x), z - y⟫_ℝ = -(2 * C * ⟪y - x, z - y⟫_ℝ) := by
      rw [real_inner_smul_left]; ring
    rw [hnorm_sq] at hmin_z'
    rw [hlin]
    nlinarith

/-- For any lower semicontinuous function `f : ℝ^n → EReal` avoiding `⊥`,
`effectiveDomain f ⊆ closure {y | (frechetSubdiffRn f y).Nonempty}`. -/
theorem effectiveDomain_subset_closure_frechetSubdiffRn_nonempty {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EReal} (hf : LowerSemicontinuous f)
    (hf_bot : ∀ z, f z ≠ ⊥) :
    effectiveDomain f ⊆ closure {y | (frechetSubdiffRn f y).Nonempty} := by
  intro x hx
  refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
  obtain ⟨y, ⟨hy_ball, _⟩, hy_ne⟩ := exists_mem_ball_frechetSubdiffRn_nonempty hf hf_bot hx hε
  exact ⟨y, hy_ne, by simpa [dist_comm] using Metric.mem_ball.1 hy_ball⟩

/-- Limiting subdifferential density: for any lower semicontinuous function `f : ℝ^n → EReal`
avoiding `⊥`, `effectiveDomain f ⊆ closure {y | (limitingSubdiffRn f y).Nonempty}`. -/
theorem effectiveDomain_subset_closure_limitingSubdiffRn_nonempty {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EReal} (hf : LowerSemicontinuous f)
    (hf_bot : ∀ z, f z ≠ ⊥) :
    effectiveDomain f ⊆ closure {y | (limitingSubdiffRn f y).Nonempty} :=
  (effectiveDomain_subset_closure_frechetSubdiffRn_nonempty hf hf_bot).trans <|
    closure_mono fun _ ⟨v, hv⟩ ↦ ⟨v, frechetSubdiffRn_subset_limitingSubdiffRn f _ hv⟩

/-- Diagonal limiting subdifferential of the Euclidean distance to `xBar`: at `x = xBar`,
`limitingSubdiffReal (fun y ↦ ‖y - xBar‖) xBar = Metric.closedBall 0 1`. -/
theorem limitingSubdiffReal_norm_sub_self {n : ℕ} (xBar : EuclideanSpace ℝ (Fin n)) :
    limitingSubdiffReal (fun y ↦ ‖y - xBar‖) xBar =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  VariationalAnalysis.innerLimitingSubdiff_norm_sub_self_eq_closedBall xBar

/-- Off-diagonal limiting subdifferential of the Euclidean distance to `xBar`: at `x ≠ xBar`,
`limitingSubdiffReal (fun y ↦ ‖y - xBar‖) x = {‖x - xBar‖⁻¹ • (x - xBar)}`. -/
theorem limitingSubdiffReal_norm_sub_of_ne {n : ℕ} {xBar x : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ xBar) :
    limitingSubdiffReal (fun y ↦ ‖y - xBar‖) x = {‖x - xBar‖⁻¹ • (x - xBar)} := by
  have hne : x - xBar ≠ 0 := sub_ne_zero.2 hx
  have hcd : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - xBar‖) x :=
    (contDiffAt_norm (𝕜 := ℝ) hne).comp x (contDiffAt_id.sub contDiffAt_const)
  rw [limitingSubdiffReal_eq_singleton_gradient_of_contDiffAt hcd]
  have hpos : 0 < ‖x - xBar‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hne)
  have hsqrt : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.sqrt (‖y - xBar‖ ^ 2))
      (innerSL ℝ (‖x - xBar‖⁻¹ • (x - xBar))) x := by
    refine ((Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt x
      ((hasStrictFDerivAt_norm_sq (x - xBar)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).sub_const xBar))).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_apply,
      innerSL_apply_apply, real_inner_smul_left, smul_eq_mul, Real.sqrt_sq (norm_nonneg _)]
    ring
  have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - xBar‖)
      (innerSL ℝ (‖x - xBar‖⁻¹ • (x - xBar))) x := by
    convert hsqrt using 1
    funext y
    exact (Real.sqrt_sq (norm_nonneg _)).symm
  have hgrad : HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - xBar‖)
      (‖x - xBar‖⁻¹ • (x - xBar)) x := by
    rwa [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL]
  rw [hgrad.gradient]

/-- Exact piecewise formula for `∂‖· - xBar‖(x)` on `ℝ^n`. -/
theorem limitingSubdiffReal_norm_sub {n : ℕ} (xBar x : EuclideanSpace ℝ (Fin n)) :
    limitingSubdiffReal (fun y ↦ ‖y - xBar‖) x =
      if x = xBar then Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1
      else {‖x - xBar‖⁻¹ • (x - xBar)} := by
  split_ifs with h
  · subst h; exact limitingSubdiffReal_norm_sub_self x
  · exact limitingSubdiffReal_norm_sub_of_ne h

/-- Open-domain Fermat optimality rule: if `U ⊆ ℝ^n` is open, `xBar ∈ U`, and `f : ℝ^n → ℝ`
achieves a local minimum on `U` at `xBar`, then `0 ∈ limitingSubdiffReal f xBar`. -/
theorem zero_mem_limitingSubdiffReal_of_isLocalMinOn {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)} (hU : IsOpen U) (hxBar : xBar ∈ U)
    (hmin : IsLocalMinOn f U xBar) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ limitingSubdiffReal f xBar := by
  have hmin_e : IsLocalMin (fun z ↦ (f z : EReal)) xBar := by
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin
    rw [IsLocalMin, IsMinFilter]
    filter_upwards [hU.mem_nhds hxBar, hmin] with y hyU hy
    exact EReal.coe_le_coe_iff.2 (hy hyU)
  rw [mem_limitingSubdiffReal_iff, VariationalAnalysis.mem_innerLimitingSubdiff_iff, map_zero]
  exact VariationalAnalysis.zero_mem_limitingSubdiff_of_isLocalMin
    (φ := fun z ↦ (f z : EReal)) (EReal.coe_ne_bot _) (EReal.coe_ne_top _) hmin_e

/-- Unconstrained Fermat optimality rule: if `xBar` is a local minimum of `f : ℝ^n → ℝ`, then
`0 ∈ limitingSubdiffReal f xBar`. -/
theorem zero_mem_limitingSubdiffReal_of_isLocalMin {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xBar : EuclideanSpace ℝ (Fin n)}
    (hmin : IsLocalMin f xBar) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ limitingSubdiffReal f xBar :=
  zero_mem_limitingSubdiffReal_of_isLocalMinOn isOpen_univ (mem_univ xBar)
    (hmin.isLocalMinOn Set.univ)

/-- Subtype-domain Fermat optimality rule: for a function `f : U → ℝ` defined on an open set
`U ⊆ ℝ^n` attaining a local minimum at `xBar ∈ U`, extending `f` by `⊤` outside `U` gives
`0 ∈ limitingSubdiffRn (fun y ↦ if h : y ∈ U then (f ⟨y, h⟩ : EReal) else ⊤) xBar`. -/
theorem zero_mem_limitingSubdiffRn_extend_of_isLocalMin {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {f : U → ℝ} {xBar : EuclideanSpace ℝ (Fin n)}
    (hU : IsOpen U) (hxBar : xBar ∈ U) (hmin : IsLocalMin f ⟨xBar, hxBar⟩) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈
      limitingSubdiffRn
        (fun y ↦ by classical exact if h : y ∈ U then (f ⟨y, h⟩ : EReal) else ⊤)
        xBar := by
  classical
  let φ : EuclideanSpace ℝ (Fin n) → EReal :=
    fun y ↦ if h : y ∈ U then (f ⟨y, h⟩ : EReal) else ⊤
  have hbot : φ xBar ≠ ⊥ := by simp [φ, hxBar]
  have htop : φ xBar ≠ ⊤ := by simp [φ, hxBar]
  have hmin_φ : IsLocalMin φ xBar := by
    rw [IsLocalMin, IsMinFilter, Filter.Eventually, nhds_subtype_eq_comap] at hmin
    obtain ⟨s, hs, hs_sub⟩ := Filter.mem_comap.1 hmin
    rw [IsLocalMin, IsMinFilter]
    filter_upwards [hU.mem_nhds hxBar, hs] with y hyU hys
    have hle : f ⟨xBar, hxBar⟩ ≤ f ⟨y, hyU⟩ := hs_sub hys
    have hx_val : φ xBar = (f ⟨xBar, hxBar⟩ : EReal) := dite_eq_left hxBar
    have hy_val : φ y = (f ⟨y, hyU⟩ : EReal) := dite_eq_left hyU
    change φ xBar ≤ φ y
    rw [hx_val, hy_val, EReal.coe_le_coe_iff]
    exact hle
  rw [mem_limitingSubdiffRn_iff, VariationalAnalysis.mem_innerLimitingSubdiff_iff, map_zero]
  exact VariationalAnalysis.zero_mem_limitingSubdiff_of_isLocalMin hbot htop hmin_φ

private lemma isLocallyLowerSemicontinuousAt_coe_of_nhds {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {xBar : EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : U ∈ 𝓝 xBar)
    (hg : LowerSemicontinuousOn g U) :
    VariationalAnalysis.IsLocallyLowerSemicontinuousAt (fun z ↦ (g z : EReal)) xBar := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, r / 2, half_pos hr, fun α _ ↦ ?_⟩
  have hcb_sub : Metric.closedBall xBar (r / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  rw [show {v : EuclideanSpace ℝ (Fin n) | ‖v - xBar‖ ≤ r / 2 ∧ (g v : EReal) ≤ (α : EReal)} =
      Metric.closedBall xBar (r / 2) ∩ {v ∈ U | g v ≤ α} by
    ext v
    simp only [mem_ofPred_eq, mem_inter_iff, Metric.mem_closedBall, dist_eq_norm,
      EReal.coe_le_coe_iff]
    exact ⟨fun ⟨hvB, hgv⟩ ↦ ⟨hvB, hcb_sub hvB, hgv⟩, fun ⟨hvB, _, hgv⟩ ↦ ⟨hvB, hgv⟩⟩]
  rw [isSeqClosed_iff_isClosed.symm]
  intro u v hu hlim
  have hv_cb : v ∈ Metric.closedBall xBar (r / 2) :=
    Metric.isClosed_closedBall.mem_of_tendsto hlim (Eventually.of_forall fun k ↦ (hu k).1)
  refine ⟨hv_cb, hcb_sub hv_cb, ?_⟩
  have hu_le : ∀ k, g (u k) ≤ α := fun k ↦ (hu k).2.2
  have hv_lsc := hg v (hcb_sub hv_cb)
  by_contra! hgt
  obtain ⟨γ, hvγ, hγα⟩ : ∃ γ : ℝ, α < γ ∧ γ < g v := ⟨(α + g v) / 2, by linarith, by linarith⟩
  have hev : ∀ᶠ y in 𝓝[U] v, γ < g y := hv_lsc γ hγα
  have hlim_U : Tendsto u atTop (𝓝[U] v) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun k ↦ (hu k).2.1⟩
  obtain ⟨k, hk⟩ := (hlim_U.eventually hev).exists
  linarith [hu_le k]

/-- Finite limiting subdifferential sum rule: for `m : ℕ`, if `f l₀` is lower
semicontinuous on a neighbourhood of `xBar` and every `f l` (`l ≠ l₀`) is locally Lipschitz around
`xBar`, then `∂(∑ l, f l)(xBar) ⊆ ∑ l, ∂(f l)(xBar)`. -/
theorem limitingSubdiffReal_sum_subset {n m : ℕ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {xBar : EuclideanSpace ℝ (Fin n)} (l₀ : Fin m)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : U ∈ 𝓝 xBar)
    (hlsc : LowerSemicontinuousOn (f l₀) U)
    (hlip : ∀ l ≠ l₀, VariationalAnalysis.IsLocallyLipschitzAt (f l) xBar) :
    limitingSubdiffReal (fun z ↦ ∑ l : Fin m, f l z) xBar ⊆
      ∑ l : Fin m, limitingSubdiffReal (f l) xBar := by
  have hsub := VariationalAnalysis.innerLimitingSubdiff_sum_ereal_subset l₀
    (f := fun l z ↦ (f l z : EReal))
    (isLocallyLowerSemicontinuousAt_coe_of_nhds hU hlsc)
    (fun l hl ↦ ⟨f l, hlip l hl, Eventually.of_forall fun _ ↦ rfl⟩)
  intro v hv
  have hfun : (fun z ↦ ∑ l : Fin m, (f l z : EReal)) =
      fun z ↦ ((∑ l : Fin m, f l z : ℝ) : EReal) := by
    funext z
    induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  change v ∈ VariationalAnalysis.innerLimitingSubdiff
      (fun z ↦ ((∑ l : Fin m, f l z : ℝ) : EReal)) xBar at hv
  rw [← hfun] at hv
  exact hsub hv

/-- Existential-index finite limiting subdifferential sum rule: if each `f l` is locally lower
semicontinuous around `xBar` and all but one summand are locally Lipschitz at `xBar`, then
`∂(∑ l, f l)(xBar) ⊆ ∑ l, ∂(f l)(xBar)`. -/
theorem limitingSubdiffReal_sum_subset_of_exists {n m : ℕ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {xBar : EuclideanSpace ℝ (Fin n)}
    (hlsc : ∀ l, ∃ U ∈ 𝓝 xBar, LowerSemicontinuousOn (f l) U)
    (hlip : ∃ l₀ : Fin m, ∀ l ≠ l₀, VariationalAnalysis.IsLocallyLipschitzAt (f l) xBar) :
    limitingSubdiffReal (fun z ↦ ∑ l : Fin m, f l z) xBar ⊆
      ∑ l : Fin m, limitingSubdiffReal (f l) xBar := by
  obtain ⟨l₀, hl₀⟩ := hlip
  obtain ⟨U, hU, hUlsc⟩ := hlsc l₀
  exact limitingSubdiffReal_sum_subset l₀ hU hUlsc hl₀

/-- Binary limiting subdifferential sum rule: if `f₁` is lower semicontinuous on a neighbourhood
of `xBar` and `f₂` is locally Lipschitz at `xBar`, then
`∂(f₁ + f₂)(xBar) ⊆ ∂f₁(xBar) + ∂f₂(xBar)`. -/
theorem limitingSubdiffReal_add_subset {n : ℕ} {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : U ∈ 𝓝 xBar)
    (hlsc : LowerSemicontinuousOn f₁ U) (hlip : VariationalAnalysis.IsLocallyLipschitzAt f₂ xBar) :
    limitingSubdiffReal (fun z ↦ f₁ z + f₂ z) xBar ⊆
      limitingSubdiffReal f₁ xBar + limitingSubdiffReal f₂ xBar :=
  VariationalAnalysis.innerLimitingSubdiff_add_coe_subset_of_isLocallyLowerSemicontinuousAt
    (isLocallyLowerSemicontinuousAt_coe_of_nhds hU hlsc) hlip

/-- Smooth binary specialization of the limiting sum rule: if `f` is `C¹` at `xBar`, then
`∂(f + g)(xBar) = {gradient f xBar} + ∂g(xBar)`. -/
theorem limitingSubdiffReal_add_of_contDiffAt {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 1 f xBar) :
    limitingSubdiffReal (fun z ↦ f z + g z) xBar =
      ({gradient f xBar} : Set (EuclideanSpace ℝ (Fin n))) + limitingSubdiffReal g xBar := by
  ext v
  simp only [Set.mem_add, Set.mem_singleton_iff, exists_eq_left]
  rw [mem_limitingSubdiffReal_iff, VariationalAnalysis.mem_innerLimitingSubdiff_iff]
  have heq : (fun z ↦ ((f z + g z : ℝ) : EReal)) = fun z ↦ (g z : EReal) + (f z : EReal) := by
    funext z; simp [add_comm]
  rw [heq, VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt hf]
  constructor
  · intro hv
    refine ⟨v - gradient f xBar, ?_, add_sub_cancel _ _⟩
    rw [mem_limitingSubdiffReal_iff, VariationalAnalysis.mem_innerLimitingSubdiff_iff, map_sub,
      ← toDual_eq_innerSL, ← toDual_eq_innerSL, toDual_gradient]
    simpa [toDual_eq_innerSL] using hv
  · rintro ⟨w, hw, rfl⟩
    rw [mem_limitingSubdiffReal_iff, VariationalAnalysis.mem_innerLimitingSubdiff_iff] at hw
    rw [map_add, ← toDual_eq_innerSL (gradient f xBar), toDual_gradient, sub_eq_add_neg, add_assoc]
    simpa [toDual_eq_innerSL] using hw

/-- Counterexample showing that pointwise lower semicontinuity (in fact continuity) of `f₁` at
`xBar = 0` alone, without lower semicontinuity on a neighbourhood of `0`, does not suffice for the
limiting subdifferential sum rule on `EuclideanSpace ℝ (Fin n)` for any `n ≥ 1`. -/
theorem exists_counterexample_sum_rule_pointwise_lsc (n : ℕ) (hn : 0 < n) :
    ∃ f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ,
      LowerSemicontinuousAt f₁ 0 ∧
      VariationalAnalysis.IsLocallyLipschitzAt f₂ 0 ∧
      LowerSemicontinuous f₂ ∧
      (0 : EuclideanSpace ℝ (Fin n)) ∈ limitingSubdiffReal (fun x ↦ f₁ x + f₂ x) 0 ∧
      (0 : EuclideanSpace ℝ (Fin n)) ∉ limitingSubdiffReal f₁ 0 + limitingSubdiffReal f₂ 0 := by
  let i0 : Fin n := ⟨0, hn⟩
  let v2 : Fin 2 → ℝ := ![1, Real.sqrt 2]
  have hv2_li : LinearIndependent ℚ v2 := by
    rw [linearIndependent_fin2]
    refine ⟨?_, fun a ha ↦ irrational_sqrt_two ?_⟩
    · simp [v2]
    · have ha' : (a : ℝ) * Real.sqrt 2 = 1 := by
        simpa [v2, Rat.smul_def] using ha
      have ha0 : (a : ℝ) ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at ha'; norm_num at ha'
      have hsq : Real.sqrt 2 = ((a⁻¹ : ℚ) : ℝ) := by
        push_cast
        have h1 : (a : ℝ)⁻¹ * ((a : ℝ) * Real.sqrt 2) = (a : ℝ)⁻¹ * 1 :=
          congrArg ((a : ℝ)⁻¹ * ·) ha'
        rw [← mul_assoc, inv_mul_cancel₀ ha0, one_mul, mul_one] at h1
        exact h1
      exact ⟨a⁻¹, hsq.symm⟩
  let s2 : Set ℝ := Set.range v2
  have hs2_li : LinearIndepOn ℚ id s2 := hv2_li.linearIndepOn_id
  let B := Module.Basis.extend hs2_li
  let j0 : hs2_li.extend (Set.subset_univ _) := ⟨1, hs2_li.subset_extend _ ⟨0, rfl⟩⟩
  let j1 : hs2_li.extend (Set.subset_univ _) := ⟨Real.sqrt 2, hs2_li.subset_extend _ ⟨1, rfl⟩⟩
  have hj0 : B j0 = 1 := Module.Basis.extend_apply_self hs2_li j0
  have hj1 : B j1 = Real.sqrt 2 := Module.Basis.extend_apply_self hs2_li j1
  let H : ℝ →ₗ[ℚ] ℝ := by
    classical
    exact B.constr ℚ (fun j ↦ if j = j0 then (1 : ℝ) else 0)
  have hH_one : H 1 = 1 := by
    classical
    dsimp [H]
    rw [← hj0, Module.Basis.constr_basis]
    simp
  have hH_sqrt2 : H (Real.sqrt 2) = 0 := by
    classical
    have hj_ne : j1 ≠ j0 := fun h ↦ by
      have hval : (Real.sqrt 2 : ℝ) = 1 := congrArg Subtype.val h
      have hsq := congrArg (fun t : ℝ ↦ t ^ 2) hval
      norm_num at hsq
    dsimp [H]
    rw [← hj1, Module.Basis.constr_basis]
    simp [hj_ne]
  have hH_unb : ∀ x : ℝ, ∀ M : ℝ, ∀ ε > (0 : ℝ), ∃ y : ℝ, y ≠ x ∧ |y - x| < ε ∧ M < |H y| := by
    intro x M ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (max (1 / ε) (|H x| + max M 0 + 3))
    have hk_pos : (0 : ℝ) < (k : ℝ) :=
      lt_of_lt_of_le (by positivity) (le_trans (le_max_left _ _) hk.le)
    let m : ℤ := Int.floor ((k : ℝ) ^ 2 * Real.sqrt 2)
    let q : ℚ := (m : ℚ) / (k : ℚ)
    let δ : ℝ := (q : ℝ) - (k : ℝ) * Real.sqrt 2
    have hm_lo : (k : ℝ) ^ 2 * Real.sqrt 2 - 1 < (m : ℝ) := Int.sub_one_lt_floor _
    have hm_hi : (m : ℝ) ≤ (k : ℝ) ^ 2 * Real.sqrt 2 := Int.floor_le _
    have hq_cast : (q : ℝ) = (m : ℝ) / (k : ℝ) := by simp [q]
    have hδ_ne : δ ≠ 0 := by
      intro h0
      have heq : (q : ℝ) = (k : ℝ) * Real.sqrt 2 := sub_eq_zero.1 h0
      have hrat : ((q / (k : ℚ) : ℚ) : ℝ) = Real.sqrt 2 := by
        push_cast
        rw [heq, mul_div_cancel_left₀ _ hk_pos.ne']
      exact irrational_sqrt_two ⟨q / (k : ℚ), hrat⟩
    have hδ_lt_eps : |δ| < ε := by
      have h1 : -(1 / (k : ℝ)) < δ := by
        dsimp [δ]
        rw [hq_cast, div_sub' hk_pos.ne', lt_div_iff₀ hk_pos]
        have hlt : -1 < (m : ℝ) - (k : ℝ) * Real.sqrt 2 * (k : ℝ) := by nlinarith [hm_lo]
        have hneg : -(1 / (k : ℝ)) * (k : ℝ) = -1 := by field_simp [hk_pos.ne']
        linarith
      have h2 : δ ≤ 0 := by
        dsimp [δ]
        rw [hq_cast, sub_nonpos, div_le_iff₀ hk_pos]
        nlinarith [hm_hi]
      rw [abs_of_nonpos h2]
      have hk_inv : 1 / (k : ℝ) < ε := by
        have h1e : 1 / ε < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk
        rw [one_div_lt hk_pos hε]
        simpa [one_div] using h1e
      linarith
    have hHδ : H δ = (q : ℝ) := by
      have hrat_mul : ∀ (r : ℚ) (z : ℝ), H ((r : ℝ) * z) = (r : ℝ) * H z := fun r z ↦ by
        change H (r • z) = r • H z
        exact H.map_smul r z
      have hsub : δ = ((q : ℝ) * (1 : ℝ)) - (((k : ℚ) : ℝ) * Real.sqrt 2) := by
        simp [δ]
      rw [hsub, H.map_sub, hrat_mul q 1, hrat_mul (k : ℚ) (Real.sqrt 2), hH_one, hH_sqrt2]
      ring
    have hHδ_big : |H x| + M + 1 < |H δ| := by
      have hq_ge : (k : ℝ) * Real.sqrt 2 - 1 / (k : ℝ) < (q : ℝ) := by
        rw [hq_cast]
        have hlt := div_lt_div_of_pos_right hm_lo hk_pos
        rw [sub_div] at hlt
        rwa [show (k : ℝ) ^ 2 * Real.sqrt 2 / (k : ℝ) = (k : ℝ) * Real.sqrt 2 by
          field_simp [hk_pos.ne']] at hlt
      have hk_big : |H x| + max M 0 + 3 < (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk
      have hk_ge1 : (1 : ℝ) < (k : ℝ) :=
        lt_of_le_of_lt (by linarith [abs_nonneg (H x), le_max_right M 0]) hk_big
      have hsqrt2_ge1 : (1 : ℝ) < Real.sqrt 2 :=
        Real.lt_sqrt_of_sq_lt (by norm_num)
      have hinv_le1 : 1 / (k : ℝ) < 1 := (div_lt_one hk_pos).2 hk_ge1
      have hq_pos : 0 < (q : ℝ) := by nlinarith
      rw [hHδ, abs_of_pos hq_pos]
      have hleM : M ≤ max M 0 := le_max_left M 0
      nlinarith
    refine ⟨x + δ, by simp [hδ_ne], by simpa [sub_add_cancel_left] using hδ_lt_eps, ?_⟩
    rw [H.map_add]
    have htri := abs_sub_abs_le_abs_sub (H δ) (-H x)
    rw [abs_neg, sub_neg_eq_add, add_comm (H δ) (H x)] at htri
    linarith [htri, hHδ_big]
  let u : ℝ → ℝ := fun t ↦ -(2 / Real.pi) * Real.arctan |H t|
  have hu_gt : ∀ t, -1 < u t := fun t ↦ by
    dsimp [u]
    have hlt : Real.arctan |H t| < Real.pi / 2 := Real.arctan_lt_pi_div_two _
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith [show (2 / Real.pi) * (Real.pi / 2) = 1 by field_simp [hpi.ne']]
  have hu_le : ∀ t, u t ≤ 0 := fun t ↦ by
    dsimp [u]
    have h0 : 0 ≤ Real.arctan |H t| := Real.arctan_nonneg.2 (abs_nonneg _)
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith [show 0 ≤ 2 / Real.pi by positivity]
  have hu_dense :
      ∀ x : ℝ, ∀ η > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ y : ℝ, y ≠ x ∧ |y - x| < ε ∧ u y < -1 + η := by
    intro x η hη ε hε
    let M : ℝ := Real.tan (Real.pi / 2 - min (Real.pi / 4) (Real.pi * η / 4))
    obtain ⟨y, hyx, hy_dist, hy_H⟩ := hH_unb x M ε hε
    refine ⟨y, hyx, hy_dist, ?_⟩
    let δθ : ℝ := min (Real.pi / 4) (Real.pi * η / 4)
    have hδθ_pos : 0 < δθ := lt_min (by positivity) (by positivity)
    have hδθ_lt : δθ < Real.pi / 2 :=
      (min_le_left _ _).trans_lt (by linarith [Real.pi_pos])
    have htan_lt : Real.pi / 2 - δθ < Real.arctan |H y| := by
      have h1 : Real.arctan (Real.tan (Real.pi / 2 - δθ)) = Real.pi / 2 - δθ :=
        Real.arctan_tan (by linarith) (by linarith [Real.pi_pos])
      rw [← h1]
      exact Real.arctan_strictMono hy_H
    have hpi : 0 < Real.pi := Real.pi_pos
    have hmul : (2 / Real.pi) * (Real.pi / 2 - δθ) = 1 - 2 * δθ / Real.pi := by
      field_simp [hpi.ne']
    have hδ_le : δθ ≤ Real.pi * η / 4 := min_le_right _ _
    have h2 : 2 * δθ / Real.pi ≤ η / 2 := by
      rw [div_le_iff₀ hpi]
      linarith
    dsimp [u]
    nlinarith [show 0 < 2 / Real.pi by positivity]
  let f₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ -‖x‖ + ‖x‖ ^ 2 * u (x i0)
  let f₂ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ‖x‖ + ‖x‖ ^ 2
  refine ⟨f₁, f₂, ?_, ?_, ?_, ?_, ?_⟩
  · have hf1_0 : f₁ 0 = 0 := by simp [f₁]
    have hcont : ContinuousAt f₁ 0 := by
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨min (1 / 2) (ε / 2), lt_min (by norm_num) (half_pos hε), fun x hx ↦ ?_⟩
      rw [dist_zero_right] at hx
      rw [hf1_0, Real.dist_eq, sub_zero]
      have hx1 : ‖x‖ < 1 / 2 := hx.trans_le (min_le_left _ _)
      have hx2 : ‖x‖ < ε / 2 := hx.trans_le (min_le_right _ _)
      have hu_bd : |u (x i0)| ≤ 1 := abs_le.2 ⟨(hu_gt _).le, (hu_le _).trans zero_le_one⟩
      have h1 : |f₁ x| ≤ ‖x‖ + ‖x‖ ^ 2 := by
        dsimp [f₁]
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg, abs_of_nonneg (norm_nonneg _), abs_mul, abs_of_nonneg (sq_nonneg _)]
        nlinarith [sq_nonneg ‖x‖]
      nlinarith [norm_nonneg x]
    exact hcont.lowerSemicontinuousAt
  · refine VariationalAnalysis.IsLocallyLipschitzWithAt.isLocallyLipschitzAt (K := 3) ?_
    refine ⟨by norm_num, Metric.ball 0 1, Metric.ball_mem_nhds 0 zero_lt_one, fun x hx y hy ↦ ?_⟩
    rw [Metric.mem_ball, dist_zero_right] at hx hy
    have h1 : |‖x‖ - ‖y‖| ≤ ‖x - y‖ := abs_norm_sub_norm_le x y
    have h2 : |‖x‖ ^ 2 - ‖y‖ ^ 2| ≤ 2 * ‖x - y‖ := by
      have hsq : ‖x‖ ^ 2 - ‖y‖ ^ 2 = (‖x‖ + ‖y‖) * (‖x‖ - ‖y‖) := by ring
      rw [hsq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact mul_le_mul (by linarith) h1 (abs_nonneg _) (by positivity)
    have h3 : |f₂ x - f₂ y| ≤ 3 * ‖x - y‖ := by
      dsimp [f₂]
      have hsub : ‖x‖ + ‖x‖ ^ 2 - (‖y‖ + ‖y‖ ^ 2) = (‖x‖ - ‖y‖) + (‖x‖ ^ 2 - ‖y‖ ^ 2) := by ring
      rw [hsub]
      exact (abs_add_le _ _).trans (by linarith)
    simpa [Real.dist_eq, dist_eq_norm] using h3
  · exact (continuous_norm.add (continuous_norm.pow 2)).lowerSemicontinuous
  · refine zero_mem_limitingSubdiffReal_of_isLocalMin ?_
    refine Filter.Eventually.of_forall fun x ↦ ?_
    change f₁ 0 + f₂ 0 ≤ f₁ x + f₂ x
    have h0 : f₁ 0 + f₂ 0 = 0 := by simp [f₁, f₂]
    have hx : f₁ x + f₂ x = ‖x‖ ^ 2 * (1 + u (x i0)) := by dsimp [f₁, f₂]; ring
    rw [h0, hx]
    exact mul_nonneg (sq_nonneg _) (by linarith [hu_gt (x i0)])
  · have hfre_empty : ∀ z : EuclideanSpace ℝ (Fin n), frechetSubdiffReal f₁ z = ∅ := by
      intro z
      refine eq_empty_of_forall_notMem fun v hv ↦ ?_
      rw [mem_frechetSubdiffReal_iff, VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos]
        at hv
      rcases hv with ⟨_, _, hball⟩
      by_cases hz : z = 0
      · subst hz
        obtain ⟨δ, hδ, hd⟩ := hball (1 / 2) (by norm_num)
        let r : ℝ := min (1 / 4) (δ / 2)
        have hr : 0 < r := lt_min (by norm_num) (half_pos hδ)
        let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i0 1
        have he0_norm : ‖e0‖ = 1 := by
          simp [e0, EuclideanSpace.single, PiLp.norm_single]
        let sign : ℝ := if 0 ≤ v i0 then 1 else -1
        have hsign_abs : |sign| = 1 := by
          dsimp [sign]; split_ifs <;> norm_num
        let y : EuclideanSpace ℝ (Fin n) := (sign * r) • e0
        have hy_norm : ‖y‖ = r := by
          simp only [y, norm_smul, Real.norm_eq_abs, abs_mul, he0_norm, mul_one,
            abs_of_pos hr, hsign_abs, one_mul]
        have hy_lt : ‖y - 0‖ < δ := by
          rw [sub_zero, hy_norm]
          exact (min_le_right (1 / 4 : ℝ) (δ / 2)).trans_lt (half_lt_self hδ)
        have h1 := hd y hy_lt
        rw [EReal.toReal_coe, EReal.coe_le_coe_iff] at h1
        have hf1_0 : f₁ 0 = 0 := by simp [f₁]
        have hinner : ⟪v, y - 0⟫_ℝ = sign * r * v i0 := by
          simp only [y, e0, sub_zero, real_inner_smul_right, EuclideanSpace.inner_single_right,
            starRingEnd_apply, star_trivial]
          ring
        have hsign_ge : 0 ≤ sign * v i0 := by
          dsimp [sign]
          split_ifs with h
          · simp [h]
          · push Not at h; linarith
        have hf1_y : f₁ y ≤ -r := by
          dsimp [f₁]
          rw [hy_norm]
          nlinarith [hu_le (y i0), sq_nonneg r]
        rw [hf1_0, sub_zero, hy_norm] at h1
        rw [sub_zero] at hinner
        rw [hinner] at h1
        nlinarith [show 0 ≤ sign * r * v i0 by nlinarith]
      · have hpos_z : 0 < ‖z‖ := norm_pos_iff.2 hz
        let η : ℝ := (1 + u (z i0)) / 2
        have hη : 0 < η := by dsimp [η]; linarith [hu_gt (z i0)]
        have hgap : 0 < ‖z‖ ^ 2 * η := mul_pos (pow_pos hpos_z 2) hη
        obtain ⟨δ, hδ, hd⟩ := hball 1 zero_lt_one
        let εy : ℝ := min 1 (min (δ / 2) (‖z‖ ^ 2 * η / (4 * (‖z‖ + 1 + ‖v‖ + 1))))
        have hεy : 0 < εy := lt_min zero_lt_one (lt_min (half_pos hδ) (by positivity))
        obtain ⟨y0, _, hy0_dist, hy0_u⟩ := hu_dense (z i0) η hη εy hεy
        let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i0 1
        have he0_norm : ‖e0‖ = 1 := by
          simp [e0, EuclideanSpace.single, PiLp.norm_single]
        let y : EuclideanSpace ℝ (Fin n) := z + (y0 - z i0) • e0
        have hy_i0 : y i0 = y0 := by
          simp [y, e0]
        have hy_z_norm : ‖y - z‖ = |y0 - z i0| := by
          rw [show y - z = (y0 - z i0) • e0 by dsimp [y]; abel, norm_smul, Real.norm_eq_abs,
            he0_norm, mul_one]
        have hy_lt : ‖y - z‖ < δ := by
          rw [hy_z_norm]
          have h1' : |y0 - z i0| < min (δ / 2) (‖z‖ ^ 2 * η / (4 * (‖z‖ + 1 + ‖v‖ + 1))) :=
            lt_of_lt_of_le hy0_dist (min_le_right _ _)
          have h2' : min (δ / 2) (‖z‖ ^ 2 * η / (4 * (‖z‖ + 1 + ‖v‖ + 1))) ≤ δ / 2 :=
            min_le_left _ _
          linarith [half_lt_self hδ]
        have h1 := hd y hy_lt
        rw [EReal.toReal_coe, EReal.coe_le_coe_iff] at h1
        have hy_le1 : ‖y - z‖ ≤ 1 := by
          rw [hy_z_norm]; exact hy0_dist.le.trans (min_le_left _ _)
        have hnorm_diff : |‖y‖ - ‖z‖| ≤ ‖y - z‖ := abs_norm_sub_norm_le y z
        have hsq_diff : |‖y‖ ^ 2 - ‖z‖ ^ 2| ≤ (2 * ‖z‖ + 1) * ‖y - z‖ := by
          have heq : ‖y‖ ^ 2 - ‖z‖ ^ 2 = (‖y‖ + ‖z‖) * (‖y‖ - ‖z‖) := by ring
          rw [heq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
          have hyz : ‖y‖ ≤ ‖z‖ + 1 := by linarith [(abs_le.1 hnorm_diff).2]
          exact mul_le_mul (by linarith) hnorm_diff (abs_nonneg _) (by positivity)
        have hf1_diff : f₁ y - f₁ z ≤
            -‖z‖ ^ 2 * η + (2 * ‖z‖ + 2) * ‖y - z‖ := by
          dsimp [f₁]
          rw [hy_i0]
          have hterm1 : -‖y‖ - -‖z‖ ≤ ‖y - z‖ := by linarith [(abs_le.1 hnorm_diff).1]
          have hterm2 : ‖y‖ ^ 2 * u y0 - ‖z‖ ^ 2 * u (z i0) =
              (‖y‖ ^ 2 - ‖z‖ ^ 2) * u y0 + ‖z‖ ^ 2 * (u y0 - u (z i0)) := by ring
          have hu_bd : |u y0| ≤ 1 := abs_le.2 ⟨(hu_gt _).le, (hu_le _).trans zero_le_one⟩
          have hpart1 : (‖y‖ ^ 2 - ‖z‖ ^ 2) * u y0 ≤ (2 * ‖z‖ + 1) * ‖y - z‖ := by
            calc (‖y‖ ^ 2 - ‖z‖ ^ 2) * u y0 ≤ |(‖y‖ ^ 2 - ‖z‖ ^ 2) * u y0| := le_abs_self _
              _ = |‖y‖ ^ 2 - ‖z‖ ^ 2| * |u y0| := abs_mul _ _
              _ ≤ ((2 * ‖z‖ + 1) * ‖y - z‖) * 1 :=
                  mul_le_mul hsq_diff hu_bd (abs_nonneg _) (by positivity)
              _ = (2 * ‖z‖ + 1) * ‖y - z‖ := mul_one _
          have hpart2 : ‖z‖ ^ 2 * (u y0 - u (z i0)) ≤ -‖z‖ ^ 2 * η := by
            have hu_diff : u y0 - u (z i0) ≤ -η := by dsimp [η] at hy0_u ⊢; linarith
            calc ‖z‖ ^ 2 * (u y0 - u (z i0)) ≤ ‖z‖ ^ 2 * (-η) :=
                mul_le_mul_of_nonneg_left hu_diff (sq_nonneg _)
              _ = -‖z‖ ^ 2 * η := by ring
          linarith
        have hy_small : ‖y - z‖ ≤ ‖z‖ ^ 2 * η / (4 * (‖z‖ + 1 + ‖v‖ + 1)) := by
          rw [hy_z_norm]
          exact hy0_dist.le.trans ((min_le_right _ _).trans (min_le_right _ _))
        have hcomb : (2 * ‖z‖ + 2 + ‖v‖ + 1) * ‖y - z‖ ≤
            (3 * (‖z‖ + 1 + ‖v‖ + 1)) * (‖z‖ ^ 2 * η / (4 * (‖z‖ + 1 + ‖v‖ + 1))) := by
          refine mul_le_mul (by linarith [norm_nonneg z, norm_nonneg v]) hy_small
            (norm_nonneg _) (by positivity)
        have hnum : (3 * (‖z‖ + 1 + ‖v‖ + 1)) * (‖z‖ ^ 2 * η / (4 * (‖z‖ + 1 + ‖v‖ + 1))) =
            (3 / 4 : ℝ) * (‖z‖ ^ 2 * η) := by
          have hpos_den : 0 < ‖z‖ + 1 + ‖v‖ + 1 := by positivity
          field_simp [hpos_den.ne']
        have hinner_bd : -‖v‖ * ‖y - z‖ ≤ ⟪v, y - z⟫_ℝ := by
          have hcs := abs_real_inner_le_norm v (y - z)
          linarith [(abs_le.1 hcs).1]
        have h1' : ⟪v, y - z⟫_ℝ - 1 * ‖y - z‖ ≤ f₁ y - f₁ z := by linarith
        have h2' : -(‖v‖ + 1) * ‖y - z‖ ≤ f₁ y - f₁ z := by linarith
        have h3' : -‖z‖ ^ 2 * η + (2 * ‖z‖ + 2 + ‖v‖ + 1) * ‖y - z‖ ≥ 0 := by linarith
        linarith
    have hlim_empty : limitingSubdiffReal f₁ 0 = ∅ := by
      refine eq_empty_of_forall_notMem fun v hv ↦ ?_
      change v ∈ limitingSubdiffReal f₁ 0 at hv
      rw [limitingSubdiffReal_def, mem_limitingSubdiffRn_iff_exists_seq] at hv
      rcases hv with ⟨_, _, u, d, hmem, _⟩
      have h0 := hmem 0
      rw [show frechetSubdiffRn (fun y ↦ (f₁ y : EReal)) (u 0) = frechetSubdiffReal f₁ (u 0)
        from rfl, hfre_empty (u 0)] at h0
      exact h0
    simp [hlim_empty]

end Papers.arxiv_2602_13965
