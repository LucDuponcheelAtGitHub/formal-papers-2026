module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Jakubowski, "Càdlàguity and
   compactness in submetric spaces", arXiv:2609.33841, https://arxiv.org/abs/2609.33841v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Metrizable.Submetrizable
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Topology.Separation.CompletelyRegular

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Submetric Spaces and the Topological Separation Hierarchy

This module formalizes Section 2 of Adam Jakubowski, *Càdlàguity and
compactness in submetric spaces* (`arXiv:2609.33841v1`), establishing the basic metric-compatibility
characterizations of submetric spaces, the construction of compatible metrics from countable
point-separating families of continuous functions, the general inclusions among metrizable (`MS`),
submetric (`SS`), completely regular (`CR`), and Hausdorff (`HS`) spaces, and the three strictness
counterexamples (the weak topology on a separable infinite-dimensional real Hilbert space, the
Smirnov deleted-sequence space, and the Tychonoff cube $[0, 1]^{[0, 1]}$).

## Main declarations

- `Papers.arxiv_2609_33841.IsCompatibleMetric`: compatibility of a metric $d$ on $X$ with a
  topological space structure $t_X$ ($\tau_d \subseteq \tau$, i.e.
  `tX ≤ d.toUniformSpace.toTopologicalSpace`).
- `Papers.arxiv_2609_33841.isCompatibleMetric_iff_forall_continuous_dist`: equivalence between
  $\tau_d \subseteq \tau$ and separate continuity $x \mapsto d(x, x_0)$ for every $x_0 \in X$.
- `Papers.arxiv_2609_33841.isSubmetrizableSpace_iff_exists_isCompatibleMetric`: equivalence with
  `TopologicalSpace.IsSubmetrizableSpace`.
- `Papers.arxiv_2609_33841.separatingFamilyMetric`,
  `Papers.arxiv_2609_33841.isSubmetrizableSpace_of_countable_separating`: construction of a
  compatible metric from a countable point-separating family of continuous real-valued functions.
- `Papers.arxiv_2609_33841.SeparableHilbertSpace`,
  `Papers.arxiv_2609_33841.SeparableHilbertWeak`,
  `Papers.arxiv_2609_33841.isSubmetrizableSpace_separableHilbertWeak`,
  `Papers.arxiv_2609_33841.completelyRegularSpace_separableHilbertWeak`,
  `Papers.arxiv_2609_33841.not_metrizableSpace_separableHilbertWeak`: Example 2.3
  showing `MS ⊊ SS ∩ CR`.
- `Papers.arxiv_2609_33841.smirnovZ`, `Papers.arxiv_2609_33841.smirnovTopology`,
  `Papers.arxiv_2609_33841.SmirnovReal`,
  `Papers.arxiv_2609_33841.isSubmetrizableSpace_smirnovReal`,
  `Papers.arxiv_2609_33841.t2Space_smirnovReal`,
  `Papers.arxiv_2609_33841.not_regularSpace_smirnovReal`,
  `Papers.arxiv_2609_33841.not_completelyRegularSpace_smirnovReal`: Example 2.4
  showing `SS ∩ CR ⊊ SS` and `CR ⊊ HS`.
- `Papers.arxiv_2609_33841.TychonoffCube`,
  `Papers.arxiv_2609_33841.compactSpace_tychonoffCube`,
  `Papers.arxiv_2609_33841.t2Space_tychonoffCube`,
  `Papers.arxiv_2609_33841.completelyRegularSpace_tychonoffCube`,
  `Papers.arxiv_2609_33841.not_isSubmetrizableSpace_tychonoffCube`: Example 2.5
  showing `SS ∩ CR ⊊ CR` and `SS ⊊ HS`.

## Source correspondence

- Section 2 (`Definitions 2.1–2.2`, `Cadlaguity_ArXiv.tex:145–151`):
  `Papers.arxiv_2609_33841.IsCompatibleMetric`,
  `Papers.arxiv_2609_33841.isCompatibleMetric_iff_forall_continuous_dist`,
  `Papers.arxiv_2609_33841.isSubmetrizableSpace_iff_exists_isCompatibleMetric`.
- Eq. (2) (`Cadlaguity_ArXiv.tex:159–162`): `Papers.arxiv_2609_33841.separatingFamilyMetric`,
  `Papers.arxiv_2609_33841.isCompatibleMetric_separatingFamilyMetric`,
  `Papers.arxiv_2609_33841.isSubmetrizableSpace_of_countable_separating`.
- Example 2.3 (`Cadlaguity_ArXiv.tex:210–214`): `Papers.arxiv_2609_33841.SeparableHilbertSpace`,
  `Papers.arxiv_2609_33841.SeparableHilbertWeak`,
  `Papers.arxiv_2609_33841.isSubmetrizableSpace_separableHilbertWeak`,
  `Papers.arxiv_2609_33841.completelyRegularSpace_separableHilbertWeak`,
  `Papers.arxiv_2609_33841.not_metrizableSpace_separableHilbertWeak`.
- Example 2.4 (`Cadlaguity_ArXiv.tex:216–227`): `Papers.arxiv_2609_33841.smirnovZ`,
  `Papers.arxiv_2609_33841.smirnovTopology`, `Papers.arxiv_2609_33841.SmirnovReal`,
  `Papers.arxiv_2609_33841.isSubmetrizableSpace_smirnovReal`,
  `Papers.arxiv_2609_33841.t2Space_smirnovReal`,
  `Papers.arxiv_2609_33841.not_regularSpace_smirnovReal`,
  `Papers.arxiv_2609_33841.not_completelyRegularSpace_smirnovReal`.
- Example 2.5 (`Cadlaguity_ArXiv.tex:229–231`): `Papers.arxiv_2609_33841.TychonoffCube`,
  `Papers.arxiv_2609_33841.compactSpace_tychonoffCube`,
  `Papers.arxiv_2609_33841.t2Space_tychonoffCube`,
  `Papers.arxiv_2609_33841.completelyRegularSpace_tychonoffCube`,
  `Papers.arxiv_2609_33841.not_isSubmetrizableSpace_tychonoffCube`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_33841

open Filter TopologicalSpace
open scoped Topology NNReal

section SubmetricDefinitions

variable {X : Type*} [tX : TopologicalSpace X]

/-- A metric `d` on a topological space `(X, tX)` is *compatible* with `tX` if the metric
topology `d.toUniformSpace.toTopologicalSpace` is coarser than `tX` (`tX ≤ τ_d`). -/
@[nolint defsWithUnderscore]
def IsCompatibleMetric (d : MetricSpace X) : Prop :=
  tX ≤ d.toUniformSpace.toTopologicalSpace

/-- Explicit unfolding of `IsCompatibleMetric`. -/
lemma isCompatibleMetric_def (d : MetricSpace X) :
    IsCompatibleMetric d ↔ tX ≤ d.toUniformSpace.toTopologicalSpace :=
  Iff.rfl

/-- A metric `d` is compatible with `tX` if and only if its distance function is continuous on
`X × X`. -/
theorem isCompatibleMetric_iff_continuous_dist (d : MetricSpace X) :
    IsCompatibleMetric d ↔ Continuous (fun p : X × X ↦ @dist X d.toDist p.1 p.2) :=
  (isContinuousPseudometric_iff_le d.toPseudoMetricSpace).symm

/-- A metric `d` is compatible with `tX` if and only if for every `x₀ : X`, the single-variable
function `x ↦ d(x, x₀)` is continuous with respect to `tX`. -/
theorem isCompatibleMetric_iff_forall_continuous_dist (d : MetricSpace X) :
    IsCompatibleMetric d ↔ ∀ x₀ : X, Continuous (fun x : X ↦ @dist X d.toDist x x₀) := by
  rw [isCompatibleMetric_iff_continuous_dist]
  refine ⟨fun hcont x₀ ↦ hcont.comp (continuous_id.prodMk continuous_const), fun hsep ↦ ?_⟩
  rw [continuous_iff_continuousAt]
  intro ⟨x₀, y₀⟩
  have h1_tendsto : Tendsto (fun x : X ↦ @dist X d.toDist x x₀) (𝓝 x₀)
      (𝓝 (@dist X d.toDist x₀ x₀)) := (hsep x₀).continuousAt
  have h2_tendsto : Tendsto (fun y : X ↦ @dist X d.toDist y y₀) (𝓝 y₀)
      (𝓝 (@dist X d.toDist y₀ y₀)) := (hsep y₀).continuousAt
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hx₀ := Metric.tendsto_nhds.mp h1_tendsto (ε / 2) (half_pos hε)
  have hy₀ := Metric.tendsto_nhds.mp h2_tendsto (ε / 2) (half_pos hε)
  rw [Filter.eventually_iff_exists_mem] at hx₀ hy₀
  rcases hx₀ with ⟨U, hU, hU_bound⟩
  rcases hy₀ with ⟨V, hV, hV_bound⟩
  rw [Filter.eventually_iff_exists_mem]
  refine ⟨U ×ˢ V, prod_mem_nhds hU hV, fun ⟨x, y⟩ ⟨hxU, hyV⟩ ↦ ?_⟩
  have h1 : @dist X d.toDist x x₀ < ε / 2 := by
    simpa [@dist_self X d.toPseudoMetricSpace x₀] using hU_bound x hxU
  have h2 : @dist X d.toDist y y₀ < ε / 2 := by
    simpa [@dist_self X d.toPseudoMetricSpace y₀] using hV_bound y hyV
  have htri1 : @dist X d.toDist x y ≤ @dist X d.toDist x x₀ + @dist X d.toDist x₀ y₀ +
      @dist X d.toDist y₀ y :=
    le_trans (@dist_triangle X d.toPseudoMetricSpace x y₀ y)
      (add_le_add_left (@dist_triangle X d.toPseudoMetricSpace x x₀ y₀) _)
  have htri2 : @dist X d.toDist x₀ y₀ ≤ @dist X d.toDist x₀ x + @dist X d.toDist x y +
      @dist X d.toDist y y₀ :=
    le_trans (@dist_triangle X d.toPseudoMetricSpace x₀ y y₀)
      (add_le_add_left (@dist_triangle X d.toPseudoMetricSpace x₀ x y) _)
  rw [Real.dist_eq, abs_lt]
  constructor
  · have := @dist_comm X d.toPseudoMetricSpace x₀ x
    linarith
  · have := @dist_comm X d.toPseudoMetricSpace y₀ y
    linarith

variable (X) in
/-- A topological space `(X, tX)` is submetrizable if and only if it admits a compatible metric. -/
theorem isSubmetrizableSpace_iff_exists_isCompatibleMetric :
    IsSubmetrizableSpace X ↔ ∃ d : MetricSpace X, IsCompatibleMetric d := by
  simp_rw [isCompatibleMetric_iff_continuous_dist]
  exact isSubmetrizableSpace_iff_exists_continuous_metric X

end SubmetricDefinitions

section SeparatingFamilyMetric

variable {X : Type*}

private noncomputable def boundedTerm (f : ℕ → X → ℝ) (n : ℕ) (x y : X) : ℝ :=
  (1 / 2 : ℝ) ^ (n + 1) * (|f n x - f n y| / (1 + |f n x - f n y|))

private lemma boundedTerm_nonneg (f : ℕ → X → ℝ) (n : ℕ) (x y : X) :
    0 ≤ boundedTerm f n x y := by
  unfold boundedTerm
  positivity

private lemma boundedTerm_le_pow (f : ℕ → X → ℝ) (n : ℕ) (x y : X) :
    boundedTerm f n x y ≤ (1 / 2 : ℝ) ^ (n + 1) := by
  unfold boundedTerm
  have h1 : |f n x - f n y| / (1 + |f n x - f n y|) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [abs_nonneg (f n x - f n y)]
  exact mul_le_of_le_one_right (by positivity) h1

private lemma summable_boundedTerm (f : ℕ → X → ℝ) (x y : X) :
    Summable (fun n ↦ boundedTerm f n x y) := by
  refine Summable.of_nonneg_of_le (fun n ↦ boundedTerm_nonneg f n x y)
    (fun n ↦ boundedTerm_le_pow f n x y) ?_
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
    (add_left_injective 1)

private lemma boundedTerm_self (f : ℕ → X → ℝ) (n : ℕ) (x : X) :
    boundedTerm f n x x = 0 := by
  simp [boundedTerm]

private lemma boundedTerm_comm (f : ℕ → X → ℝ) (n : ℕ) (x y : X) :
    boundedTerm f n x y = boundedTerm f n y x := by
  simp [boundedTerm, abs_sub_comm]

private lemma boundedTerm_triangle (f : ℕ → X → ℝ) (n : ℕ) (x y z : X) :
    boundedTerm f n x z ≤ boundedTerm f n x y + boundedTerm f n y z := by
  unfold boundedTerm
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set a := |f n x - f n y|
  set b := |f n y - f n z|
  set c := |f n x - f n z|
  have ha : 0 ≤ a := abs_nonneg _
  have hb : 0 ≤ b := abs_nonneg _
  have hc : 0 ≤ c := abs_nonneg _
  have hab : c ≤ a + b := abs_sub_le (f n x) (f n y) (f n z)
  have hmono : c / (1 + c) ≤ (a + b) / (1 + (a + b)) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hsub : (a + b) / (1 + (a + b)) ≤ a / (1 + a) + b / (1 + b) := by
    rw [div_add_div _ _ (by linarith) (by linarith),
      div_le_div_iff₀ (by linarith) (by positivity)]
    have hid : (a + b) * ((1 + a) * (1 + b)) + (2 * a * b + a ^ 2 * b + a * b ^ 2) =
        (a * (1 + b) + (1 + a) * b) * (1 + (a + b)) := by ring
    have hpos_rem : 0 ≤ 2 * a * b + a ^ 2 * b + a * b ^ 2 := by positivity
    linarith
  exact hmono.trans hsub

private noncomputable def separatingFamilyDist (f : ℕ → X → ℝ) (x y : X) : ℝ :=
  ∑' n : ℕ, boundedTerm f n x y

/-- Given a sequence `f : ℕ → X → ℝ` separating points of `X`, `separatingFamilyMetric f hsep`
is the compatible bounded metric
$d(x, y) = \sum_{n=0}^{\infty} 2^{-(n+1)} \frac{|f_n(x) - f_n(y)|}{1 + |f_n(x) - f_n(y)|}$. -/
@[instance_reducible, nolint defsWithUnderscore]
noncomputable def separatingFamilyMetric {X : Type*} (f : ℕ → X → ℝ)
    (hsep : ∀ ⦃x y : X⦄, (∀ n : ℕ, f n x = f n y) → x = y) : MetricSpace X where
  dist := separatingFamilyDist f
  dist_self x := by simp [separatingFamilyDist, boundedTerm_self]
  dist_comm x y := by simp [separatingFamilyDist, boundedTerm_comm]
  dist_triangle x y z := by
    unfold separatingFamilyDist
    rw [← (summable_boundedTerm f x y).tsum_add (summable_boundedTerm f y z)]
    exact Summable.tsum_le_tsum (fun n ↦ boundedTerm_triangle f n x y z)
      (summable_boundedTerm f x z)
      ((summable_boundedTerm f x y).add (summable_boundedTerm f y z))
  eq_of_dist_eq_zero {x y} hxy := by
    refine hsep fun n ↦ ?_
    have hle : boundedTerm f n x y ≤ separatingFamilyDist f x y :=
      (summable_boundedTerm f x y).le_tsum n (fun k _ ↦ boundedTerm_nonneg f k x y)
    have hge : 0 ≤ boundedTerm f n x y := boundedTerm_nonneg f n x y
    have hzero : boundedTerm f n x y = 0 := by linarith
    unfold boundedTerm at hzero
    rcases mul_eq_zero.mp hzero with hpow | hdiv
    · exfalso
      have : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
      linarith
    · rw [div_eq_zero_iff] at hdiv
      rcases hdiv with habs | hden
      · exact sub_eq_zero.mp (abs_eq_zero.mp habs)
      · exfalso
        have : 0 ≤ |f n x - f n y| := abs_nonneg _
        linarith

/-- If every `f n : X → ℝ` is continuous on `(X, tX)` and the sequence `{f n}` separates points,
then `separatingFamilyMetric f hsep` is a compatible metric on `(X, tX)`. -/
theorem isCompatibleMetric_separatingFamilyMetric {X : Type*} [TopologicalSpace X]
    (f : ℕ → X → ℝ) (hcont : ∀ n : ℕ, Continuous (f n))
    (hsep : ∀ ⦃x y : X⦄, (∀ n : ℕ, f n x = f n y) → x = y) :
    IsCompatibleMetric (separatingFamilyMetric f hsep) := by
  rw [isCompatibleMetric_iff_continuous_dist]
  change Continuous (fun p : X × X ↦ ∑' n : ℕ, boundedTerm f n p.1 p.2)
  rw [continuous_iff_continuousAt]
  intro p₀
  let S : ℕ → X × X → ℝ := fun k p ↦ ∑ n ∈ Finset.range k, boundedTerm f n p.1 p.2
  have hS_cont : ∀ k : ℕ, Continuous (S k) := by
    have hterm : ∀ n : ℕ, Continuous (fun p : X × X ↦ boundedTerm f n p.1 p.2) := by
      intro n
      have hdiff : Continuous (fun p : X × X ↦ |f n p.1 - f n p.2|) :=
        ((hcont n).comp continuous_fst |>.sub ((hcont n).comp continuous_snd)).abs
      exact continuous_const.mul (hdiff.div (continuous_const.add hdiff)
        (fun p ↦ by linarith [abs_nonneg (f n p.1 - f n p.2)]))
    intro k
    induction k with
    | zero => simp [S, continuous_const]
    | succ k ih =>
      have heq : S (k + 1) = fun p ↦ S k p + boundedTerm f k p.1 p.2 := by
        ext p
        exact Finset.sum_range_succ (fun n ↦ boundedTerm f n p.1 p.2) k
      rw [heq]
      exact ih.add (hterm k)
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < ε / 3 by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  have htail : ∀ p : X × X,
      |(∑' n : ℕ, boundedTerm f n p.1 p.2) - S N p| ≤ (1 / 2 : ℝ) ^ N := by
    intro p
    have hsum := (summable_boundedTerm f p.1 p.2).sum_add_tsum_nat_add N
    have hdiff_eq : (∑' n : ℕ, boundedTerm f n p.1 p.2) - S N p =
        ∑' k : ℕ, boundedTerm f (k + N) p.1 p.2 := by
      dsimp only [S]
      linarith
    rw [hdiff_eq, abs_of_nonneg (tsum_nonneg fun k ↦ boundedTerm_nonneg f (k + N) p.1 p.2)]
    have hgeom : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + N + 1)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
        (fun a b (hab : a + N + 1 = b + N + 1) ↦ by omega)
    refine (Summable.tsum_le_tsum (fun k ↦ boundedTerm_le_pow f (k + N) p.1 p.2)
      ((summable_boundedTerm f p.1 p.2).comp_injective (add_left_injective N)) hgeom).trans ?_
    have hshift : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + N + 1)) =
        (1 / 2 : ℝ) ^ (N + 1) * ∑' k : ℕ, (1 / 2 : ℝ) ^ k := by
      rw [← tsum_mul_left]
      congr 1 with k
      rw [← pow_add]
      ring_nf
    rw [hshift, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring_nf
    exact le_rfl
  have hSN_tendsto : Tendsto (S N) (𝓝 p₀) (𝓝 (S N p₀)) := (hS_cont N).continuousAt
  have hS_ev := Metric.tendsto_nhds.mp hSN_tendsto (ε / 3) (by positivity)
  refine hS_ev.mono fun p hp ↦ ?_
  rw [Real.dist_eq] at hp ⊢
  have htri : |(∑' n : ℕ, boundedTerm f n p.1 p.2) - (∑' n : ℕ, boundedTerm f n p₀.1 p₀.2)| ≤
      |(∑' n : ℕ, boundedTerm f n p.1 p.2) - S N p| + |S N p - S N p₀| +
        |S N p₀ - (∑' n : ℕ, boundedTerm f n p₀.1 p₀.2)| := by
    calc |(∑' n : ℕ, boundedTerm f n p.1 p.2) - (∑' n : ℕ, boundedTerm f n p₀.1 p₀.2)|
        = |((∑' n : ℕ, boundedTerm f n p.1 p.2) - S N p) + (S N p - S N p₀) +
            (S N p₀ - (∑' n : ℕ, boundedTerm f n p₀.1 p₀.2))| := by ring_nf
      _ ≤ |((∑' n : ℕ, boundedTerm f n p.1 p.2) - S N p) + (S N p - S N p₀)| +
            |S N p₀ - (∑' n : ℕ, boundedTerm f n p₀.1 p₀.2)| := abs_add_le _ _
      _ ≤ |(∑' n : ℕ, boundedTerm f n p.1 p.2) - S N p| + |S N p - S N p₀| +
            |S N p₀ - (∑' n : ℕ, boundedTerm f n p₀.1 p₀.2)| :=
          add_le_add (abs_add_le _ _) le_rfl
  have htail0 : |S N p₀ - (∑' n : ℕ, boundedTerm f n p₀.1 p₀.2)| ≤ (1 / 2 : ℝ) ^ N := by
    rw [abs_sub_comm]; exact htail p₀
  linarith [htail p]

/-- Any topological space admitting a countable point-separating family of continuous real-valued
functions is submetrizable. -/
theorem isSubmetrizableSpace_of_countable_separating {X : Type*} [TopologicalSpace X]
    (f : ℕ → X → ℝ) (hcont : ∀ n : ℕ, Continuous (f n))
    (hsep : ∀ ⦃x y : X⦄, (∀ n : ℕ, f n x = f n y) → x = y) :
    IsSubmetrizableSpace X :=
  (isSubmetrizableSpace_iff_exists_isCompatibleMetric X).mpr
    ⟨separatingFamilyMetric f hsep, isCompatibleMetric_separatingFamilyMetric f hcont hsep⟩

end SeparatingFamilyMetric

section GeneralHierarchy

/-- Every metrizable space is both submetrizable and completely regular. -/
theorem isSubmetrizableSpace_and_completelyRegularSpace_of_metrizableSpace
    (X : Type*) [TopologicalSpace X] [MetrizableSpace X] :
    IsSubmetrizableSpace X ∧ CompletelyRegularSpace X := by
  refine ⟨isSubmetrizableSpace_of_metrizableSpace X, ?_⟩
  let m : MetricSpace X := metrizableSpaceMetric X
  refine @CompletelyRegularSpace.mk X _ fun x K hK hxK ↦ ?_
  have hopen : @IsOpen X m.toUniformSpace.toTopologicalSpace Kᶜ := hK.isOpen_compl
  rcases @Metric.isOpen_iff X m.toPseudoMetricSpace Kᶜ |>.mp hopen x hxK with ⟨r, hr, hball⟩
  let g : X → ℝ := fun y ↦ min 1 (@dist X m.toDist y x / r)
  have hdist_cont : Continuous (fun y : X ↦ @dist X m.toDist y x) := by
    let : MetricSpace X := m
    exact continuous_id.dist continuous_const
  have hg_cont : Continuous g := continuous_const.min (hdist_cont.div_const r)
  have hg_mem : ∀ y : X, g y ∈ Set.Icc (0 : ℝ) 1 := fun y ↦
    ⟨le_min zero_le_one (div_nonneg (@dist_nonneg X m.toPseudoMetricSpace y x) hr.le),
     min_le_left _ _⟩
  let f : X → unitInterval := fun y ↦ ⟨g y, hg_mem y⟩
  refine ⟨f, hg_cont.subtype_mk hg_mem, ?_, fun y hy ↦ ?_⟩
  · ext
    simp [f, g]
  · ext
    have hnot_ball : y ∉ @Metric.ball X m.toPseudoMetricSpace x r := fun hmem ↦ hball hmem hy
    rw [@Metric.mem_ball X m.toPseudoMetricSpace, not_lt] at hnot_ball
    have hge : 1 ≤ @dist X m.toDist y x / r := (one_le_div hr).mpr hnot_ball
    exact min_eq_left hge

/-- Every submetrizable space is Hausdorff. -/
theorem t2Space_of_isSubmetrizableSpace {X : Type*} [TopologicalSpace X]
    (hX : IsSubmetrizableSpace X) : T2Space X :=
  hX.t2Space

/-- Every completely regular $T_1$ space (Tychonoff space) is Hausdorff. -/
theorem t2Space_of_completelyRegularSpace_of_t1Space (X : Type*) [TopologicalSpace X]
    [CompletelyRegularSpace X] [T1Space X] : T2Space X :=
  inferInstance

end GeneralHierarchy

section ExampleHilbertWeak

/-- The separable infinite-dimensional real Hilbert space $\ell^2(\mathbb{N}, \mathbb{R})$. -/
@[nolint defsWithUnderscore]
abbrev SeparableHilbertSpace : Type :=
  lp (fun _ : ℕ ↦ ℝ) 2

/-- The separable infinite-dimensional real Hilbert space equipped with the weak topology
(realized canonically via `WeakDual ℝ SeparableHilbertSpace` under Riesz representation). -/
@[nolint defsWithUnderscore]
abbrev SeparableHilbertWeak : Type :=
  WeakDual ℝ SeparableHilbertSpace

/-- Example 2.3: the weak topology on a separable infinite-dimensional real Hilbert
space is submetrizable. -/
theorem isSubmetrizableSpace_separableHilbertWeak :
    IsSubmetrizableSpace SeparableHilbertWeak := by
  let gs : ℕ → SeparableHilbertWeak → ℝ :=
    fun n φ ↦ φ (lp.single (2 : ENNReal) n (1 : ℝ))
  refine isSubmetrizableSpace_of_countable_separating gs
    (fun n ↦ WeakBilin.eval_continuous _ _) (fun φ ψ hxy ↦ ?_)
  refine DFunLike.ext φ ψ fun x ↦ ?_
  have hzero : φ - ψ = 0 := by
    let v : SeparableHilbertSpace :=
      (InnerProductSpace.toDual ℝ SeparableHilbertSpace).symm (WeakDual.toStrongDual (φ - ψ))
    have hv : v = 0 := by
      ext n
      have hcoord : (φ - ψ) (lp.single (2 : ENNReal) n (1 : ℝ)) = 0 := sub_eq_zero.mpr (hxy n)
      have hinner : inner ℝ (lp.single (2 : ENNReal) n (1 : ℝ)) v = 0 := by
        have hdual : InnerProductSpace.toDual ℝ SeparableHilbertSpace v =
            WeakDual.toStrongDual (φ - ψ) :=
          (InnerProductSpace.toDual ℝ SeparableHilbertSpace).apply_symm_apply _
        have h1 : (InnerProductSpace.toDual ℝ SeparableHilbertSpace v)
            (lp.single (2 : ENNReal) n (1 : ℝ)) =
            (φ - ψ) (lp.single (2 : ENNReal) n (1 : ℝ)) :=
          congrArg (fun f : StrongDual ℝ SeparableHilbertSpace ↦
            f (lp.single (2 : ENNReal) n (1 : ℝ))) hdual
        rw [InnerProductSpace.toDual_apply_apply, real_inner_comm] at h1
        exact h1.trans hcoord
      have hlp : inner ℝ (lp.single (2 : ENNReal) n (1 : ℝ)) v = v n := by
        rw [lp.inner_single_left]
        simp
      rw [← hlp, hinner]
      rfl
    have hstrong : WeakDual.toStrongDual (φ - ψ) = 0 := by
      have h1 : InnerProductSpace.toDual ℝ SeparableHilbertSpace v =
          WeakDual.toStrongDual (φ - ψ) :=
        (InnerProductSpace.toDual ℝ SeparableHilbertSpace).apply_symm_apply _
      rw [← h1, hv, map_zero]
    have hzero_eq : WeakDual.toStrongDual (φ - ψ) = WeakDual.toStrongDual 0 := by
      rw [hstrong, map_zero]
    exact WeakDual.toStrongDual.injective hzero_eq
  exact sub_eq_zero.mp (congrArg (fun f : SeparableHilbertWeak ↦ f x) hzero)

/-- Example 2.3: the weak topology on a separable infinite-dimensional real Hilbert
space is completely regular. -/
theorem completelyRegularSpace_separableHilbertWeak :
    CompletelyRegularSpace SeparableHilbertWeak :=
  DFunLike.coe_injective.isEmbedding_induced.completelyRegularSpace

/-- Example 2.3: the weak topology on a separable infinite-dimensional real Hilbert
space is not metrizable. -/
theorem not_metrizableSpace_separableHilbertWeak :
    ¬ MetrizableSpace SeparableHilbertWeak := by
  intro hmet
  have hfc : FirstCountableTopology SeparableHilbertWeak := inferInstance
  rcases (nhds_basis_opens (0 : SeparableHilbertWeak)).exists_antitone_subbasis with
    ⟨U, hU_open, hU_basis⟩
  have hnhds : ∀ n : ℕ, ∃ (S : Finset SeparableHilbertSpace) (ε : ℝ),
      0 < ε ∧ ∀ φ : SeparableHilbertWeak, (∀ y ∈ S, |φ y| < ε) → φ ∈ U n := by
    intro n
    have hmemU : U n ∈ @nhds SeparableHilbertWeak
        (TopologicalSpace.induced ((↑) : SeparableHilbertWeak → SeparableHilbertSpace → ℝ)
          Pi.topologicalSpace) 0 :=
      (hU_open n).2.mem_nhds (hU_open n).1
    rw [nhds_induced] at hmemU
    rcases Filter.mem_comap.mp hmemU with ⟨V, hV_nhds, hV_sub⟩
    rw [nhds_pi, Filter.mem_pi] at hV_nhds
    rcases hV_nhds with ⟨I, hI_fin, u, hu_nhds, hI_sub⟩
    let S : Finset SeparableHilbertSpace := hI_fin.toFinset
    have hpos : ∀ y : SeparableHilbertSpace,
        ∃ ε > 0, y ∈ S → Metric.ball (0 : ℝ) ε ⊆ u y := by
      intro y
      by_cases hy : y ∈ S
      · rcases Metric.nhds_basis_ball.mem_iff.mp (hu_nhds y) with ⟨ε, hε, hsub⟩
        exact ⟨ε, hε, fun _ ↦ hsub⟩
      · exact ⟨1, zero_lt_one, fun h ↦ absurd h hy⟩
    choose ε hε_pos hε_sub using hpos
    by_cases hS : S.Nonempty
    · let ε₀ := S.inf' hS ε
      have hε₀ : 0 < ε₀ := (Finset.lt_inf'_iff hS).mpr fun y _ ↦ hε_pos y
      refine ⟨S, ε₀, hε₀, fun φ hφ ↦ hV_sub (hI_sub fun y hyI ↦ ?_)⟩
      have hyS : y ∈ S := hI_fin.mem_toFinset.mpr hyI
      refine hε_sub y hyS ?_
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact lt_of_lt_of_le (hφ y hyS) (Finset.inf'_le ε hyS)
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      refine ⟨∅, 1, zero_lt_one, fun φ _ ↦ hV_sub (hI_sub fun y hyI ↦ ?_)⟩
      have hyS : y ∈ S := hI_fin.mem_toFinset.mpr hyI
      simp [hS] at hyS
  choose S ε hε_pos hS_sub using hnhds
  have hperp : ∀ n : ℕ, ∃ v : SeparableHilbertSpace,
      ‖v‖ = (n : ℝ) + 1 ∧ ∀ k ≤ n, ∀ y ∈ S k, inner ℝ v y = 0 := by
    intro n
    let F : Set SeparableHilbertSpace :=
      ⋃ k ∈ Finset.range (n + 1), (S k : Set SeparableHilbertSpace)
    have hF_fin : F.Finite :=
      (Finset.finite_toSet _).biUnion fun k _ ↦ Finset.finite_toSet (S k)
    let W : Submodule ℝ SeparableHilbertSpace := Submodule.span ℝ F
    have hW_fd : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ hF_fin
    have hW_ne_top : W ≠ ⊤ := by
      intro htop
      have hfd : FiniteDimensional ℝ SeparableHilbertSpace :=
        (LinearEquiv.ofTop W htop).finiteDimensional
      let m : ℕ := Module.finrank ℝ SeparableHilbertSpace
      have hlin : LinearIndependent ℝ
          (fun i : Fin (m + 1) ↦ (lp.single (2 : ENNReal) (i : ℕ) (1 : ℝ) :
            SeparableHilbertSpace)) := by
        rw [Fintype.linearIndependent_iff]
        intro g hg i
        have happly := congrArg
          (fun x : SeparableHilbertSpace ↦ inner ℝ (lp.single (2 : ENNReal) (i : ℕ) (1 : ℝ)) x) hg
        rw [inner_sum, inner_zero_right] at happly
        simp_rw [inner_smul_right, lp.inner_single_left] at happly
        rw [Finset.sum_eq_single i] at happly
        · simpa using happly
        · intro j _ hji
          have hne : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hji.symm
          simp [lp.single_apply, hne]
        · intro hi_notMem
          exact absurd (Finset.mem_univ i) hi_notMem
      have hle := hlin.fintype_card_le_finrank
      simp [m] at hle
    have hW_orth_ne_bot : Wᗮ ≠ ⊥ := by
      intro hbot
      have hcompl : IsCompl W Wᗮ := Submodule.isCompl_orthogonal W
      rw [hbot] at hcompl
      exact hW_ne_top (by simpa using hcompl.codisjoint.eq_top)
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hW_orth_ne_bot with ⟨u, huW, hu0⟩
    have hunorm : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    let c : ℝ := ((n : ℝ) + 1) / ‖u‖
    refine ⟨c • u, ?_, fun k hk y hy ↦ ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hunorm.ne']
    · have hyF : y ∈ F := Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hy
      have hyW : y ∈ W := Submodule.subset_span hyF
      rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm,
        Submodule.inner_right_of_mem_orthogonal hyW huW, mul_zero]
  choose v hv_norm hv_orth using hperp
  let φ : ℕ → SeparableHilbertWeak :=
    fun n ↦ WeakDual.toStrongDual.symm (InnerProductSpace.toDual ℝ SeparableHilbertSpace (v n))
  have hφ_tendsto : Tendsto φ atTop (𝓝 0) := by
    refine hU_basis.tendsto_right_iff.mpr fun k _ ↦ ?_
    rw [Filter.eventually_atTop]
    refine ⟨k, fun n hn ↦ hS_sub k (φ n) fun y hy ↦ ?_⟩
    have hval : φ n y = 0 := by
      change (InnerProductSpace.toDual ℝ SeparableHilbertSpace (v n)) y = 0
      rw [InnerProductSpace.toDual_apply_apply, hv_orth n k hn y hy]
    rw [hval, abs_zero]
    exact hε_pos k
  have hbdd_eval : ∀ y : SeparableHilbertSpace,
      ∃ C : ℝ, ∀ n : ℕ, ‖WeakDual.toStrongDual (φ n) y‖ ≤ C := by
    intro y
    have hy_tendsto : Tendsto (fun n ↦ φ n y) atTop (𝓝 ((0 : SeparableHilbertWeak) y)) :=
      (WeakBilin.eval_continuous _ y).tendsto 0 |>.comp hφ_tendsto
    obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp
      (Metric.isBounded_range_of_tendsto (fun n ↦ φ n y) hy_tendsto)
    refine ⟨max C 0, fun n ↦ ?_⟩
    have hmem := hC ⟨n, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left C 0)
  obtain ⟨R, hR⟩ := banach_steinhaus hbdd_eval
  specialize hR (Nat.ceil (max R 0) + 1)
  have hnorm : ‖WeakDual.toStrongDual (φ (Nat.ceil (max R 0) + 1))‖ =
      ((Nat.ceil (max R 0) + 1 : ℕ) : ℝ) + 1 := by
    change ‖InnerProductSpace.toDual ℝ SeparableHilbertSpace (v _)‖ = _
    rw [LinearIsometryEquiv.norm_map, hv_norm]
  have hle : max R 0 ≤ (Nat.ceil (max R 0) : ℝ) := Nat.le_ceil (max R 0)
  have hmax : R ≤ max R 0 := le_max_left R 0
  push_cast at hnorm
  linarith

end ExampleHilbertWeak

section ExampleSmirnov

/-- The deleted sequence $Z = \{1 / (n + 1) \mid n \in \mathbb{N}\} \subset \mathbb{R}$ in
Smirnov's space (Example 2.4). -/
@[nolint defsWithUnderscore]
def smirnovZ : Set ℝ :=
  {x : ℝ | ∃ n : ℕ, x = 1 / ((n : ℝ) + 1)}

/-- Membership characterization for `smirnovZ`. -/
lemma mem_smirnovZ_iff {x : ℝ} :
    x ∈ smirnovZ ↔ ∃ n : ℕ, x = 1 / ((n : ℝ) + 1) :=
  Iff.rfl

/-- `0` does not belong to `smirnovZ`. -/
lemma zero_notMem_smirnovZ : (0 : ℝ) ∉ smirnovZ := by
  rintro ⟨n, hn⟩
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

/-- Smirnov's deleted-sequence topology on `ℝ`: a set `U` is open iff every `x ∈ U` has a
Euclidean neighborhood contained in `U` (for `x ≠ 0`) or contained in `U ∪ smirnovZ` (for
`x = 0`). -/
@[instance_reducible, nolint defsWithUnderscore]
def smirnovTopology : TopologicalSpace ℝ where
  IsOpen U :=
    ∀ x ∈ U, ∃ ε > 0, ∀ y : ℝ, |y - x| < ε → (x = 0 → y ∉ smirnovZ) → y ∈ U
  isOpen_univ x _ := ⟨1, zero_lt_one, fun _ _ _ ↦ trivial⟩
  isOpen_inter U V hU hV x hx := by
    rcases hU x hx.1 with ⟨ε₁, hε₁, h1⟩
    rcases hV x hx.2 with ⟨ε₂, hε₂, h2⟩
    exact ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun y hy hZ ↦
      ⟨h1 y (lt_of_lt_of_le hy (min_le_left _ _)) hZ,
       h2 y (lt_of_lt_of_le hy (min_le_right _ _)) hZ⟩⟩
  isOpen_sUnion S hS x hx := by
    rcases Set.mem_sUnion.mp hx with ⟨U, hUS, hxU⟩
    rcases hS U hUS x hxU with ⟨ε, hε, hsub⟩
    exact ⟨ε, hε, fun y hy hZ ↦ Set.mem_sUnion.mpr ⟨U, hUS, hsub y hy hZ⟩⟩

/-- Type synonym for `ℝ` equipped with `smirnovTopology`. -/
@[nolint defsWithUnderscore]
abbrev SmirnovReal : Type := ℝ

/-- Explicit characterization of open sets in `smirnovTopology`. -/
lemma isOpen_smirnovTopology_iff {U : Set ℝ} :
    @IsOpen SmirnovReal smirnovTopology U ↔
      ∀ x ∈ U, ∃ ε > 0, ∀ y : ℝ, |y - x| < ε → (x = 0 → y ∉ smirnovZ) → y ∈ U := by
  unfold smirnovTopology
  rfl

/-- The Smirnov topology is finer than the Euclidean topology on `ℝ`
(`smirnovTopology ≤ Euclidean`). -/
theorem smirnovTopology_le_euclidean :
    smirnovTopology ≤ (inferInstance : TopologicalSpace ℝ) := by
  intro U hU x hx
  rcases Metric.isOpen_iff.mp hU x hx with ⟨ε, hε, hball⟩
  exact ⟨ε, hε, fun y hy _ ↦ hball (by simpa [Metric.mem_ball, Real.dist_eq] using hy)⟩

/-- Example 2.4: the Smirnov space is submetrizable. -/
theorem isSubmetrizableSpace_smirnovReal :
    @IsSubmetrizableSpace SmirnovReal smirnovTopology := by
  rw [@isSubmetrizableSpace_iff_exists_coarser_metrizable SmirnovReal smirnovTopology]
  exact ⟨(inferInstance : TopologicalSpace ℝ), smirnovTopology_le_euclidean, inferInstance⟩

/-- Example 2.4: the Smirnov space is Hausdorff. -/
theorem t2Space_smirnovReal : @T2Space SmirnovReal smirnovTopology :=
  @IsSubmetrizableSpace.t2Space SmirnovReal smirnovTopology isSubmetrizableSpace_smirnovReal

/-- In `SmirnovReal`, the set `smirnovZ` is closed. -/
theorem isClosed_smirnovZ : @IsClosed SmirnovReal smirnovTopology smirnovZ := by
  rw [← @isOpen_compl_iff SmirnovReal smirnovZ smirnovTopology]
  intro x hx
  by_cases hx0 : x = 0
  · refine ⟨1, zero_lt_one, fun y _ hZ ↦ hZ hx0⟩
  · have hiso : ∃ ε > 0, ∀ y : ℝ, |y - x| < ε → y ∉ smirnovZ := by
      by_cases hneg : x < 0
      · exact ⟨-x, neg_pos.mpr hneg, fun y hy ⟨n, hn⟩ ↦ by
          rw [abs_lt] at hy
          have : 0 < y := by rw [hn]; positivity
          linarith⟩
      · push Not at hneg
        have hpos : 0 < x := lt_of_le_of_ne hneg (Ne.symm hx0)
        obtain ⟨N, hN⟩ := exists_nat_gt (2 / x)
        let F : Finset ℝ := (Finset.range (N + 1)).image (fun n : ℕ ↦ 1 / ((n : ℝ) + 1))
        have hxF : x ∉ F := by
          simp only [F, Finset.mem_image, Finset.mem_range]
          rintro ⟨n, _, rfl⟩
          exact hx ⟨n, rfl⟩
        have hF : F.Nonempty :=
          ⟨1, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by norm_num⟩⟩
        let δ₁ := F.inf' hF (fun z ↦ |z - x|)
        have hδ₁ : 0 < δ₁ := (Finset.lt_inf'_iff hF).mpr fun z hz ↦
          abs_pos.mpr (sub_ne_zero.mpr (fun hzx ↦ hxF (hzx ▸ hz)))
        refine ⟨min δ₁ (x / 2), lt_min hδ₁ (half_pos hpos), fun y hy ⟨n, hn⟩ ↦ ?_⟩
        by_cases hn_le : n ≤ N
        · have hyF : y ∈ F := Finset.mem_image.mpr
            ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le hn_le), hn.symm⟩
          have hle : δ₁ ≤ |y - x| := Finset.inf'_le (fun z ↦ |z - x|) hyF
          linarith [lt_of_lt_of_le hy (min_le_left _ _)]
        · push Not at hn_le
          have hy_small : y < x / 2 := by
            rw [hn]
            have hn1 : (2 / x) < (n : ℝ) + 1 := by
              have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_of_lt hn_le)
              linarith
            rw [div_lt_iff₀ (by positivity)]
            have hmul : 2 < ((n : ℝ) + 1) * x := (div_lt_iff₀ hpos).mp hn1
            linarith
          rw [abs_lt] at hy
          have hlow : -(x / 2) < y - x :=
            lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hy.1
          linarith
    rcases hiso with ⟨ε, hε, hsub⟩
    exact ⟨ε, hε, fun y hy _ ↦ hsub y hy⟩

/-- Example 2.4: the Smirnov space is not regular. -/
theorem not_regularSpace_smirnovReal : ¬ @RegularSpace SmirnovReal smirnovTopology := by
  let : TopologicalSpace SmirnovReal := smirnovTopology
  intro hreg
  have h0_notMem : (0 : SmirnovReal) ∉ smirnovZ := zero_notMem_smirnovZ
  rcases Filter.disjoint_iff.mp (hreg.regular isClosed_smirnovZ h0_notMem) with
    ⟨U, hU_nhds, V, hV_nhds, hdisj⟩
  rw [mem_nhds_iff] at hV_nhds
  rcases hV_nhds with ⟨W, hWV, hW_open, h0W⟩
  change smirnovTopology.IsOpen W at hW_open
  rcases hW_open 0 h0W with ⟨ε, hε, hW_ball⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  let z : ℝ := 1 / ((N : ℝ) + 1)
  have hzZ : z ∈ smirnovZ := ⟨N, rfl⟩
  have hUz_nhds : U ∈ 𝓝 (z : SmirnovReal) := mem_nhdsSet_iff_forall.mp hU_nhds z hzZ
  rw [mem_nhds_iff] at hUz_nhds
  rcases hUz_nhds with ⟨Uz, hUz_sub, hUz_open, hzUz⟩
  change smirnovTopology.IsOpen Uz at hUz_open
  rcases hUz_open z hzUz with ⟨δ, hδ, hU_ball⟩
  have hz_ne0 : z ≠ 0 := by unfold z; positivity
  have hz_lt_ε : z < ε := by
    unfold z
    rw [div_lt_iff₀ (by positivity)]
    have hN1 : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
    linarith
  let η : ℝ := min (δ / 2) ((ε - z) / 2)
  have hη_pos : 0 < η := lt_min (half_pos hδ) (half_pos (sub_pos.mpr hz_lt_ε))
  have hex_y : ∃ y : ℝ, z < y ∧ y < z + η ∧ y ∉ smirnovZ := by
    let Zabove : Finset ℝ := (Finset.range N).image (fun n : ℕ ↦ 1 / ((n : ℝ) + 1))
    let cand : Finset ℝ := (Finset.range (N + 1)).image (fun k : ℕ ↦ z + η / ((k : ℝ) + 2))
    have hcand_card : cand.card = N + 1 := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_range (N + 1)
      · intro a b hab
        have h1 : η / ((a : ℝ) + 2) = η / ((b : ℝ) + 2) := add_left_cancel hab
        have h2 : (a : ℝ) + 2 = (b : ℝ) + 2 := by
          have ha : (0 : ℝ) < (a : ℝ) + 2 := by positivity
          have hb : (0 : ℝ) < (b : ℝ) + 2 := by positivity
          rw [div_eq_div_iff ha.ne' hb.ne'] at h1
          exact mul_left_cancel₀ hη_pos.ne' h1.symm
        exact Nat.cast_injective (add_right_cancel h2)
    have hZ_card : Zabove.card ≤ N := (Finset.card_image_le).trans (Finset.card_range N).le
    have hdiff_nonempty : (cand \ Zabove).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : cand ⊆ Zabove := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have hle := Finset.card_le_card hsub
      omega
    rcases hdiff_nonempty with ⟨y, hy_mem⟩
    rw [Finset.mem_sdiff, Finset.mem_image] at hy_mem
    rcases hy_mem with ⟨⟨k, _, rfl⟩, hy_not_Zabove⟩
    have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hk_gt_one : (1 : ℝ) < (k : ℝ) + 2 := by
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    refine ⟨z + η / ((k : ℝ) + 2), by linarith [div_pos hη_pos hk_pos], ?_, ?_⟩
    · have : η / ((k : ℝ) + 2) < η := (div_lt_iff₀ hk_pos).mpr (by nlinarith)
      linarith
    · rintro ⟨n, hn⟩
      have hgt_z : (1 / ((N : ℝ) + 1)) < 1 / ((n : ℝ) + 1) := by
        rw [← hn]; unfold z; linarith [div_pos hη_pos hk_pos]
      have hprod : 1 * ((n : ℝ) + 1) < 1 * ((N : ℝ) + 1) :=
        (div_lt_div_iff₀ (by positivity) (by positivity)).mp hgt_z
      simp only [one_mul] at hprod
      have hn_lt : n < N := (Nat.cast_lt (α := ℝ)).mp (by linarith)
      exact hy_not_Zabove (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn_lt, hn.symm⟩)
  rcases hex_y with ⟨y, hy_gt, hy_lt, hy_notZ⟩
  have hyU : y ∈ U := by
    refine hUz_sub (hU_ball y ?_ (fun h0 ↦ absurd h0 hz_ne0))
    rw [abs_lt]
    have : η ≤ δ / 2 := min_le_left _ _
    constructor <;> linarith
  have hyW : y ∈ W := by
    have hz_pos : 0 < z := by unfold z; positivity
    refine hW_ball y ?_ (fun _ ↦ hy_notZ)
    rw [sub_zero, abs_of_pos (by linarith)]
    have : η ≤ (ε - z) / 2 := min_le_right _ _
    linarith
  exact Set.disjoint_left.mp hdisj hyU (hWV hyW)

/-- Example 2.4: the Smirnov space is not completely regular. -/
theorem not_completelyRegularSpace_smirnovReal :
    ¬ @CompletelyRegularSpace SmirnovReal smirnovTopology := by
  intro hcr
  let : TopologicalSpace SmirnovReal := smirnovTopology
  let : CompletelyRegularSpace SmirnovReal := hcr
  exact not_regularSpace_smirnovReal inferInstance

end ExampleSmirnov

section ExampleTychonoff

/-- The Tychonoff cube $[0, 1]^{[0, 1]}$ of weight continuum (Example 2.5). -/
@[nolint defsWithUnderscore]
abbrev TychonoffCube : Type :=
  Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1

/-- Example 2.5: the Tychonoff cube $[0, 1]^{[0, 1]}$ is compact. -/
theorem compactSpace_tychonoffCube : CompactSpace TychonoffCube :=
  inferInstance

/-- Example 2.5: the Tychonoff cube $[0, 1]^{[0, 1]}$ is Hausdorff. -/
theorem t2Space_tychonoffCube : T2Space TychonoffCube :=
  inferInstance

/-- Example 2.5: the Tychonoff cube $[0, 1]^{[0, 1]}$ is completely regular. -/
theorem completelyRegularSpace_tychonoffCube : CompletelyRegularSpace TychonoffCube :=
  inferInstance

/-- Example 2.5: the Tychonoff cube $[0, 1]^{[0, 1]}$ is not submetrizable. -/
theorem not_isSubmetrizableSpace_tychonoffCube : ¬ IsSubmetrizableSpace TychonoffCube := by
  intro hsub
  have hmet : MetrizableSpace TychonoffCube := hsub.metrizableSpace_of_compactSpace
  have hfc : FirstCountableTopology TychonoffCube := inferInstance
  let x₀ : TychonoffCube := fun _ ↦ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  rcases (nhds_basis_opens x₀).exists_antitone_subbasis with ⟨U, hU_open, hU_basis⟩
  have hfin : ∀ n : ℕ, ∃ S : Finset (Set.Icc (0 : ℝ) 1),
      ∀ f : TychonoffCube, (∀ t ∈ S, f t = x₀ t) → f ∈ U n := by
    intro n
    have hopenU : IsOpen (U n) := (hU_open n).2
    rcases isOpen_pi_iff.mp hopenU x₀ (hU_open n).1 with ⟨S, u, hu_nhds, hsub_pi⟩
    refine ⟨S, fun f hf ↦ hsub_pi fun t ht ↦ ?_⟩
    rw [hf t ht]
    exact (hu_nhds t ht).2
  choose S hS using hfin
  let C : Set (Set.Icc (0 : ℝ) 1) := ⋃ n : ℕ, (S n : Set (Set.Icc (0 : ℝ) 1))
  have hC_count : C.Countable := Set.countable_iUnion fun n ↦ Finset.countable_toSet (S n)
  have hI_uncount : ¬ (Set.univ : Set (Set.Icc (0 : ℝ) 1)).Countable := by
    rw [Set.countable_univ_iff]
    intro hcount
    have hle : Cardinal.mk (Set.Icc (0 : ℝ) 1) ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
    have hcard : Cardinal.mk (Set.Icc (0 : ℝ) 1) = Cardinal.continuum :=
      Cardinal.mk_Icc_real zero_lt_one
    have hlt : Cardinal.aleph0 < Cardinal.continuum := Cardinal.aleph0_lt_continuum
    rw [hcard] at hle
    exact not_le_of_gt hlt hle
  obtain ⟨t₀, ht₀_notMem⟩ : ∃ t₀ : Set.Icc (0 : ℝ) 1, t₀ ∉ C := by
    by_contra hall
    push Not at hall
    exact hI_uncount (hC_count.mono fun t _ ↦ hall t)
  classical
  let f₀ : TychonoffCube := fun t ↦
    if t = t₀ then ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ else x₀ t
  have hW_open : IsOpen {f : TychonoffCube | f t₀ ≠ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩} :=
    isOpen_ne.preimage (continuous_apply t₀)
  have hx₀W : x₀ ∈ {f : TychonoffCube | f t₀ ≠ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩} := by
    simp [x₀]
  rcases hU_basis.mem_iff.mp (hW_open.mem_nhds hx₀W) with ⟨n, hn_sub⟩
  have hf₀_mem : f₀ ∈ U n := by
    refine hS n f₀ fun t ht ↦ ?_
    have ht_ne : t ≠ t₀ := fun h ↦ ht₀_notMem (Set.mem_iUnion.mpr ⟨n, h ▸ ht⟩)
    simp [f₀, ht_ne]
  have hf₀W := hn_sub hf₀_mem
  simp [f₀] at hf₀W

end ExampleTychonoff

end Papers.arxiv_2609_33841
