module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Korsky, "Sharp Antipode-Neighbor
   Bounds in Every Dimension", arXiv:2610.14037v1, https://arxiv.org/abs/2610.14037v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerKernel
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2610_14037.CommonDirections
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Sharpness Examples, Distance-Level Nullity, and U-Statistic SLLN

This module formalizes the Sharpness subsection (Section 1, `\label{eq:spherical-sharpness}`)
of Samuel Korsky's *Sharp Antipode-Neighbor Bounds in Every Dimension* (`arXiv:2610.14037`), in
standard Lean axioms:

1. **One-dimensional sharpness**: the balanced two-point probability measure `sharpOneDimMeasure`
   and finite two-point set `sharpOneDimFinset` on `{-1 / 2, 1 / 2}` in `EuclideanSpace ℝ (Fin 1)`
   have support diameter `1` and satisfy `neighborMeasure sharpOneDimMeasure ε = 1 / 2`,
   `antipodeMeasure sharpOneDimMeasure ε = 1 / 2`, `neighborCount sharpOneDimFinset ε = 2`, and
   `antipodeCount sharpOneDimFinset ε = 2` for every `0 < ε < 1`.
2. **Higher-dimensional spherical sharpness (`d ≥ 2`)**: the normalized surface measure
   `sharpSphereMeasure d` on the sphere of radius `1 / 2` in `EuclideanSpace ℝ (Fin d)` has
   compact support of diameter `1`, satisfies the two-sided asymptotics
   `neighborMeasure (sharpSphereMeasure d) ε ≍ ε ^ (d - 1)` and
   `antipodeMeasure (sharpSphereMeasure d) ε ≍ ε ^ (((d : ℝ) - 1) / 2)`, and shows that the
   exponent `((d : ℝ) - 1) / 2` is optimal.
3. **Distance-level set nullity**: for `d ≥ 2`, every inner-product level set on `S^{d-1}` has
   zero `uniformSphereMeasure`, and every distance-level set `{q | dist q.1 q.2 = r}` has
   `(sharpSphereMeasure d).prod (sharpSphereMeasure d)` measure zero.
4. **Almost-sure distinctness, U-statistic SLLN, and finite point-set optimality**: for i.i.d.
   samples from `sharpSphereMeasure d`, the sequence points are almost surely pairwise distinct,
   the normalized neighbor and antipode counts `neighborCount P_n ε / n ^ 2` and
   `antipodeCount P_n ε / n ^ 2` converge almost surely to
   `neighborMeasure (sharpSphereMeasure d) ε` and `antipodeMeasure (sharpSphereMeasure d) ε`, and
   finite point sets achieve the optimal asymptotic scaling for every `0 < ε < 1`.

## Main declarations

- `sharpOneDimFinset`, `diam_sharpOneDimFinset`, `neighborCount_sharpOneDimFinset_eq_two`,
  `antipodeCount_sharpOneDimFinset_eq_two`, `sharpOneDimMeasure`,
  `isProbabilityMeasure_sharpOneDimMeasure`, `support_sharpOneDimMeasure`,
  `isCompact_support_sharpOneDimMeasure`, `diam_support_sharpOneDimMeasure`,
  `neighborMeasure_sharpOneDimMeasure_eq_half`, `antipodeMeasure_sharpOneDimMeasure_eq_half`.
- `sharpSphereMeasure`, `isProbabilityMeasure_sharpSphereMeasure`, `support_sharpSphereMeasure`,
  `isCompact_support_sharpSphereMeasure`, `diam_support_sharpSphereMeasure`,
  `dist_half_unitSphere_eq_sin_half_angle`, `sharpSphereMeasure_neighbor_asymptotics`,
  `sharpSphereMeasure_antipode_asymptotics`, `sharpSphereMeasure_exponent_optimal`.
- `uniformSphereMeasure_inner_eq_const_eq_zero`, `sharpSphereMeasure_prod_dist_eq_zero`.
- `ae_pairwise_distinct_infinitePi_sharpSphereMeasure`, `ae_tendsto_neighborCount_div_sq`,
  `ae_tendsto_antipodeCount_div_sq`, `exists_finset_sharp_antipode_neighbor`.

## Source correspondence

- `Antipodes_3.tex`, Section 1, subsection *Sharpness*
  (lines 121–169, `\label{eq:spherical-sharpness}`).
-/

@[expose] public section

noncomputable section

open Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2610_14037

/-! ### One-Dimensional Sharpness (`d = 1`) -/

section OneDimSharpness

private lemma dist_single_fin_one (x y : ℝ) :
    dist (EuclideanSpace.single (0 : Fin 1) x) (EuclideanSpace.single (0 : Fin 1) y) =
      |x - y| := by
  rw [EuclideanSpace.dist_eq, Finset.univ_unique, Finset.sum_singleton, Real.dist_eq,
    Real.sqrt_sq_eq_abs]
  simp

private lemma single_neg_half_ne_pos_half :
    EuclideanSpace.single (0 : Fin 1) (-1 / 2 : ℝ) ≠
      EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ) := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
  simp only [PiLp.single_apply, ↓reduceIte] at h0
  norm_num at h0

private lemma dist_neg_half_pos_half :
    dist (EuclideanSpace.single (0 : Fin 1) (-1 / 2 : ℝ))
      (EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ)) = 1 := by
  rw [dist_single_fin_one]
  norm_num

private lemma dist_pos_half_neg_half :
    dist (EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ))
      (EuclideanSpace.single (0 : Fin 1) (-1 / 2 : ℝ)) = 1 := by
  rw [dist_comm, dist_neg_half_pos_half]

/-- Two-point finite set `{-1 / 2, 1 / 2}` in `EuclideanSpace ℝ (Fin 1)` achieving sharpness in
dimension `1`. -/
noncomputable def sharpOneDimFinset : Finset (EuclideanSpace ℝ (Fin 1)) :=
  {EuclideanSpace.single 0 (-1 / 2 : ℝ), EuclideanSpace.single 0 (1 / 2 : ℝ)}

/-- Definitional unfolding of `sharpOneDimFinset`. -/
theorem sharpOneDimFinset_def :
    sharpOneDimFinset =
      {EuclideanSpace.single 0 (-1 / 2 : ℝ), EuclideanSpace.single 0 (1 / 2 : ℝ)} :=
  (rfl)

/-- `sharpOneDimFinset` is nonempty. -/
theorem sharpOneDimFinset_nonempty : sharpOneDimFinset.Nonempty := by
  rw [sharpOneDimFinset_def]
  exact Finset.insert_nonempty _ _

/-- `sharpOneDimFinset` has cardinality `2`. -/
theorem sharpOneDimFinset_card : sharpOneDimFinset.card = 2 := by
  rw [sharpOneDimFinset_def]
  exact Finset.card_pair single_neg_half_ne_pos_half

/-- The diameter of `sharpOneDimFinset` in `EuclideanSpace ℝ (Fin 1)` is `1`. -/
theorem diam_sharpOneDimFinset :
    Metric.diam (sharpOneDimFinset : Set (EuclideanSpace ℝ (Fin 1))) = 1 := by
  let a : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-1 / 2 : ℝ)
  let b : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2 : ℝ)
  have hab : dist a b = 1 := dist_neg_half_pos_half
  have hba : dist b a = 1 := dist_pos_half_neg_half
  have hset : (sharpOneDimFinset : Set (EuclideanSpace ℝ (Fin 1))) = {a, b} := by
    rw [sharpOneDimFinset_def, Finset.coe_insert, Finset.coe_singleton]
  rw [hset]
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le zero_le_one fun x hx y hy ↦ ?_
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · simp
    · rw [Set.mem_singleton_iff.mp hy, hab]
    · rw [Set.mem_singleton_iff.mp hx, hba]
    · rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy, dist_self]; norm_num
  · have hbdd : Bornology.IsBounded ({a, b} : Set (EuclideanSpace ℝ (Fin 1))) :=
      ((Set.finite_singleton b).insert a).isBounded
    exact hab.symm.le.trans (Metric.dist_le_diam_of_mem hbdd (by simp) (by simp))

/-- For every `0 < ε < 1`, `sharpOneDimFinset` has exactly `2` ordered `ε`-neighbor pairs (the
two diagonal pairs). -/
theorem neighborCount_sharpOneDimFinset_eq_two {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    neighborCount sharpOneDimFinset ε = 2 := by
  classical
  let a : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-1 / 2 : ℝ)
  let b : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2 : ℝ)
  rw [neighborCount_eq_card, sharpOneDimFinset_def]
  change ((({a, b} : Finset _) ×ˢ ({a, b} : Finset _)).filter (fun q ↦ dist q.1 q.2 ≤ ε)).card = 2
  have hfilter :
      (({a, b} : Finset _) ×ˢ ({a, b} : Finset _)).filter (fun q ↦ dist q.1 q.2 ≤ ε) =
        {(a, a), (b, b)} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hq1, hq2⟩, hdist⟩
      rcases hq1 with h1 | h1 <;> rcases hq2 with h2 | h2
      · exact Or.inl (Prod.ext h1 h2)
      · rw [h1, h2, dist_neg_half_pos_half] at hdist; linarith
      · rw [h1, h2, dist_pos_half_neg_half] at hdist; linarith
      · exact Or.inr (Prod.ext h1 h2)
    · rintro (rfl | rfl)
      · exact ⟨⟨Or.inl rfl, Or.inl rfl⟩, by simpa using hε0.le⟩
      · exact ⟨⟨Or.inr rfl, Or.inr rfl⟩, by simpa using hε0.le⟩
  rw [hfilter, Finset.card_pair]
  intro h
  exact single_neg_half_ne_pos_half (congrArg Prod.fst h)

/-- For every `0 < ε < 1`, `sharpOneDimFinset` has exactly `2` ordered `(1 - ε)`-antipode pairs
(the two off-diagonal pairs). -/
theorem antipodeCount_sharpOneDimFinset_eq_two {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    antipodeCount sharpOneDimFinset ε = 2 := by
  classical
  let a : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-1 / 2 : ℝ)
  let b : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2 : ℝ)
  rw [antipodeCount_eq_card, sharpOneDimFinset_def]
  change ((({a, b} : Finset _) ×ˢ ({a, b} : Finset _)).filter
      (fun q ↦ 1 - ε ≤ dist q.1 q.2)).card = 2
  have hfilter :
      (({a, b} : Finset _) ×ˢ ({a, b} : Finset _)).filter (fun q ↦ 1 - ε ≤ dist q.1 q.2) =
        {(a, b), (b, a)} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hq1, hq2⟩, hdist⟩
      rcases hq1 with h1 | h1 <;> rcases hq2 with h2 | h2
      · rw [h1, h2, dist_self] at hdist; linarith
      · exact Or.inl (Prod.ext h1 h2)
      · exact Or.inr (Prod.ext h1 h2)
      · rw [h1, h2, dist_self] at hdist; linarith
    · rintro (rfl | rfl)
      · exact ⟨⟨Or.inl rfl, Or.inr rfl⟩, by rw [dist_neg_half_pos_half]; linarith⟩
      · exact ⟨⟨Or.inr rfl, Or.inl rfl⟩, by rw [dist_pos_half_neg_half]; linarith⟩
  rw [hfilter, Finset.card_pair]
  intro h
  exact single_neg_half_ne_pos_half (congrArg Prod.fst h)

/-- Balanced two-point probability measure `(1 / 2) • (δ_{-1/2} + δ_{1/2})` on
`EuclideanSpace ℝ (Fin 1)` witnessing sharpness in dimension `1`. -/
noncomputable def sharpOneDimMeasure : Measure (EuclideanSpace ℝ (Fin 1)) :=
  (1 / 2 : ℝ≥0∞) •
    (Measure.dirac (EuclideanSpace.single 0 (-1 / 2 : ℝ)) +
      Measure.dirac (EuclideanSpace.single 0 (1 / 2 : ℝ)))

/-- Definitional unfolding of `sharpOneDimMeasure`. -/
theorem sharpOneDimMeasure_def :
    sharpOneDimMeasure =
      (1 / 2 : ℝ≥0∞) •
        (Measure.dirac (EuclideanSpace.single 0 (-1 / 2 : ℝ)) +
          Measure.dirac (EuclideanSpace.single 0 (1 / 2 : ℝ))) :=
  (rfl)

/-- `sharpOneDimMeasure` equals `(1 / 2 : ℝ≥0∞) • countingMeasure sharpOneDimFinset`. -/
theorem sharpOneDimMeasure_eq_smul_countingMeasure :
    sharpOneDimMeasure = (1 / 2 : ℝ≥0∞) • countingMeasure sharpOneDimFinset := by
  rw [sharpOneDimMeasure_def, countingMeasure_def, sharpOneDimFinset_def,
    Finset.sum_pair single_neg_half_ne_pos_half]

/-- `sharpOneDimMeasure` is a probability measure. -/
instance isProbabilityMeasure_sharpOneDimMeasure :
    IsProbabilityMeasure sharpOneDimMeasure := by
  refine ⟨?_⟩
  rw [sharpOneDimMeasure_def, smul_apply, smul_eq_mul, add_apply, measure_univ, measure_univ,
    ← two_mul, mul_one, one_div]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

private lemma support_dirac_eq_singleton {α : Type*} [TopologicalSpace α] [T1Space α]
    [MeasurableSpace α] [OpensMeasurableSpace α] (a : α) :
    (Measure.dirac a).support = ({a} : Set α) := by
  ext x
  rw [Measure.mem_support_iff_forall, Set.mem_singleton_iff]
  constructor
  · intro hx
    by_contra hxa
    have hopen : IsOpen ({a}ᶜ : Set α) := isClosed_singleton.isOpen_compl
    have hpos := hx ({a}ᶜ) (hopen.mem_nhds hxa)
    rw [Measure.dirac_apply' a hopen.measurableSet, Set.indicator_of_notMem (by simp)] at hpos
    exact lt_irrefl _ hpos
  · rintro rfl U hU
    simp [Measure.dirac_apply_of_mem (mem_of_mem_nhds hU)]

/-- The topological support of `sharpOneDimMeasure` is the two-point set `{-1 / 2, 1 / 2}`. -/
theorem support_sharpOneDimMeasure :
    sharpOneDimMeasure.support =
      {EuclideanSpace.single 0 (-1 / 2 : ℝ), EuclideanSpace.single 0 (1 / 2 : ℝ)} := by
  rw [sharpOneDimMeasure_def,
    Measure.support_smul_measure _ _ (by norm_num : (1 / 2 : ℝ≥0∞) ≠ 0),
    Measure.support_add, support_dirac_eq_singleton, support_dirac_eq_singleton,
    Set.singleton_union]

/-- The topological support of `sharpOneDimMeasure` is compact. -/
theorem isCompact_support_sharpOneDimMeasure :
    IsCompact sharpOneDimMeasure.support := by
  rw [support_sharpOneDimMeasure]
  exact isCompact_singleton.insert _

/-- The diameter of the topological support of `sharpOneDimMeasure` is `1`. -/
theorem diam_support_sharpOneDimMeasure :
    Metric.diam sharpOneDimMeasure.support = 1 := by
  rw [support_sharpOneDimMeasure, ← Finset.coe_singleton, ← Finset.coe_insert,
    ← sharpOneDimFinset_def, diam_sharpOneDimFinset]

/-- For every `0 < ε < 1`, `neighborMeasure sharpOneDimMeasure ε = 1 / 2`. -/
theorem neighborMeasure_sharpOneDimMeasure_eq_half {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    neighborMeasure sharpOneDimMeasure ε = 1 / 2 := by
  rw [sharpOneDimMeasure_eq_smul_countingMeasure, neighborMeasure_smul,
    neighborMeasure_countingMeasure, neighborCount_sharpOneDimFinset_eq_two hε0 hε1]
  norm_num

/-- For every `0 < ε < 1`, `antipodeMeasure sharpOneDimMeasure ε = 1 / 2`. -/
theorem antipodeMeasure_sharpOneDimMeasure_eq_half {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    antipodeMeasure sharpOneDimMeasure ε = 1 / 2 := by
  rw [sharpOneDimMeasure_eq_smul_countingMeasure, antipodeMeasure_smul,
    antipodeMeasure_countingMeasure, antipodeCount_sharpOneDimFinset_eq_two hε0 hε1]
  norm_num

end OneDimSharpness

/-! ### Spherical Measure Sharpness (`d ≥ 2`) -/

section SphereSharpness

/-- Normalized surface measure on the sphere of radius `1 / 2` centered at `0` in
`EuclideanSpace ℝ (Fin d)`, realized as the pushforward of
`TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))` under `u ↦ (1 / 2) • u`. -/
noncomputable def sharpSphereMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map
    (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      (1 / 2 : ℝ) • (u : EuclideanSpace ℝ (Fin d)))

/-- Definitional unfolding of `sharpSphereMeasure`. -/
theorem sharpSphereMeasure_def (d : ℕ) :
    sharpSphereMeasure d =
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map
        (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          (1 / 2 : ℝ) • (u : EuclideanSpace ℝ (Fin d))) :=
  (rfl)

/-- For `d ≥ 2`, `sharpSphereMeasure d` is a probability measure. -/
theorem isProbabilityMeasure_sharpSphereMeasure {d : ℕ} (hd : 2 ≤ d) :
    IsProbabilityMeasure (sharpSphereMeasure d) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have := TauCeti.Probability.isProbabilityMeasure_uniformSphereMeasure
    (E := EuclideanSpace ℝ (Fin d))
  rw [sharpSphereMeasure_def]
  infer_instance

/-- The topological support of `sharpSphereMeasure d` is the Euclidean sphere of radius `1 / 2`
centered at `0`. -/
theorem support_sharpSphereMeasure (d : ℕ) :
    (sharpSphereMeasure d).support = Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) := by
  let E := EuclideanSpace ℝ (Fin d)
  let f : Metric.sphere (0 : E) 1 → E := fun u ↦ (1 / 2 : ℝ) • (u : E)
  have hf_cont : Continuous f := by fun_prop
  have hrange : Set.range f = Metric.sphere (0 : E) (1 / 2) := by
    ext y
    simp only [Set.mem_range, Metric.mem_sphere, dist_zero_right, f]
    constructor
    · rintro ⟨u, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_eq_of_mem_sphere u, mul_one]
    · intro hy
      refine ⟨⟨(2 : ℝ) • y, ?_⟩, ?_⟩
      · rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
          hy]
        norm_num
      · rw [← mul_smul]; norm_num
  rw [sharpSphereMeasure_def, Measure.support_map_eq_closure_range
    (TauCeti.Probability.uniformSphereMeasure E)
    TauCeti.Probability.support_uniformSphereMeasure hf_cont, hrange,
    Metric.isClosed_sphere.closure_eq]

/-- The topological support of `sharpSphereMeasure d` is compact. -/
theorem isCompact_support_sharpSphereMeasure (d : ℕ) :
    IsCompact (sharpSphereMeasure d).support := by
  rw [support_sharpSphereMeasure]
  exact isCompact_sphere 0 (1 / 2)

/-- For `d ≥ 2`, the diameter of the topological support of `sharpSphereMeasure d` is `1`. -/
theorem diam_support_sharpSphereMeasure {d : ℕ} (hd : 2 ≤ d) :
    Metric.diam (sharpSphereMeasure d).support = 1 := by
  rw [support_sharpSphereMeasure]
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le zero_le_one fun x hx y hy ↦ ?_
    rw [Metric.mem_sphere, dist_zero_right] at hx hy
    calc
      dist x y ≤ dist x 0 + dist 0 y := dist_triangle x 0 y
      _ = ‖x‖ + ‖y‖ := by rw [dist_zero_right, dist_zero_left]
      _ = 1 := by linarith
  · let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
    let p : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • e₀
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have hp_mem : p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
        he₀, mul_one]
    have hnp_mem : -p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) := by
      rw [Metric.mem_sphere, dist_zero_right, norm_neg, norm_smul,
        Real.norm_of_nonneg (by positivity), he₀, mul_one]
    have hdist : dist p (-p) = 1 := by
      rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ p, norm_smul,
        Real.norm_of_nonneg (by positivity)]
      dsimp only [p]
      rw [norm_smul, Real.norm_of_nonneg (by positivity), he₀]
      norm_num
    exact hdist.symm.le.trans (Metric.dist_le_diam_of_mem
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)).isBounded hp_mem hnp_mem)

/-- For unit vectors `x, y ∈ S^{d-1}`, the distance between `(1 / 2) • x` and `(1 / 2) • y`
equals `sin (angle x y / 2)`. -/
theorem dist_half_unitSphere_eq_sin_half_angle {d : ℕ}
    (x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    dist ((1 / 2 : ℝ) • (x : EuclideanSpace ℝ (Fin d)))
        ((1 / 2 : ℝ) • (y : EuclideanSpace ℝ (Fin d))) =
      Real.sin (InnerProductGeometry.angle (x : EuclideanSpace ℝ (Fin d))
        (y : EuclideanSpace ℝ (Fin d)) / 2) := by
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity),
    InnerProductGeometry.norm_sub_eq_two_mul_sin_half_angle
      (norm_eq_of_mem_sphere x) (norm_eq_of_mem_sphere y)]
  ring

private lemma sharpSphereMeasure_prod_apply_eq_lintegral {d : ℕ} (hd : 2 ≤ d)
    {S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) :
    ((sharpSphereMeasure d).prod (sharpSphereMeasure d)) S =
      ∫⁻ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
          {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
            ((1 / 2 : ℝ) • (x : EuclideanSpace ℝ (Fin d)),
              (1 / 2 : ℝ) • (y : EuclideanSpace ℝ (Fin d))) ∈ S}
        ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) := by
  let E := EuclideanSpace ℝ (Fin d)
  let σ := TauCeti.Probability.uniformSphereMeasure E
  let f : Metric.sphere (0 : E) 1 → E := fun u ↦ (1 / 2 : ℝ) • (u : E)
  have hf_meas : Measurable f := (by fun_prop : Continuous f).measurable
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have := TauCeti.Probability.isProbabilityMeasure_uniformSphereMeasure (E := E)
  rw [sharpSphereMeasure_def, Measure.map_prod_map σ σ hf_meas hf_meas,
    Measure.map_apply (hf_meas.prodMap hf_meas) hS,
    Measure.prod_apply (hS.preimage (hf_meas.prodMap hf_meas))]
  rfl

private lemma sharpSphereMeasure_prod_real_between {d : ℕ} (hd : 2 ≤ d)
    {S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S)
    {l u : ℝ} (hl : 0 ≤ l)
    (hfib : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      l ≤ (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real
        {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
          ((1 / 2 : ℝ) • (x : EuclideanSpace ℝ (Fin d)),
            (1 / 2 : ℝ) • (y : EuclideanSpace ℝ (Fin d))) ∈ S} ∧
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real
        {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
          ((1 / 2 : ℝ) • (x : EuclideanSpace ℝ (Fin d)),
            (1 / 2 : ℝ) • (y : EuclideanSpace ℝ (Fin d))) ∈ S} ≤ u) :
    l ≤ ((sharpSphereMeasure d).prod (sharpSphereMeasure d)).real S ∧
      ((sharpSphereMeasure d).prod (sharpSphereMeasure d)).real S ≤ u := by
  let E := EuclideanSpace ℝ (Fin d)
  let σ := TauCeti.Probability.uniformSphereMeasure E
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hσ_prob : IsProbabilityMeasure σ :=
    TauCeti.Probability.isProbabilityMeasure_uniformSphereMeasure (E := E)
  have hsharp_prob : IsProbabilityMeasure (sharpSphereMeasure d) :=
    isProbabilityMeasure_sharpSphereMeasure hd
  let x₀ : Metric.sphere (0 : E) 1 := ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by
    rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_single, norm_one]⟩
  have hu : 0 ≤ u := hl.trans ((hfib x₀).1.trans (hfib x₀).2)
  have hlow_enn : ENNReal.ofReal l ≤ ((sharpSphereMeasure d).prod (sharpSphereMeasure d)) S := by
    rw [sharpSphereMeasure_prod_apply_eq_lintegral hd hS]
    calc
      ENNReal.ofReal l
          = ∫⁻ _ : Metric.sphere (0 : E) 1, ENNReal.ofReal l ∂σ := by
            rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ x : Metric.sphere (0 : E) 1,
            σ {y : Metric.sphere (0 : E) 1 |
              ((1 / 2 : ℝ) • (x : E), (1 / 2 : ℝ) • (y : E)) ∈ S} ∂σ := by
            refine lintegral_mono fun x ↦ ?_
            rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top σ _)]
            exact (hfib x).1
  have hhigh_enn : ((sharpSphereMeasure d).prod (sharpSphereMeasure d)) S ≤ ENNReal.ofReal u := by
    rw [sharpSphereMeasure_prod_apply_eq_lintegral hd hS]
    calc
      ∫⁻ x : Metric.sphere (0 : E) 1,
          σ {y : Metric.sphere (0 : E) 1 |
            ((1 / 2 : ℝ) • (x : E), (1 / 2 : ℝ) • (y : E)) ∈ S} ∂σ
          ≤ ∫⁻ _ : Metric.sphere (0 : E) 1, ENNReal.ofReal u ∂σ := by
            refine lintegral_mono fun x ↦ ?_
            rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top σ _) hu]
            exact (hfib x).2
      _ = ENNReal.ofReal u := by rw [lintegral_const, measure_univ, mul_one]
  refine ⟨?_, ?_⟩
  · have h := ENNReal.toReal_mono (measure_ne_top _ _) hlow_enn
    rwa [ENNReal.toReal_ofReal hl] at h
  · have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hhigh_enn
    rwa [ENNReal.toReal_ofReal hu] at h

private lemma dist_half_unitSphere_sq_eq {d : ℕ}
    (x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    dist ((1 / 2 : ℝ) • (x : EuclideanSpace ℝ (Fin d)))
        ((1 / 2 : ℝ) • (y : EuclideanSpace ℝ (Fin d))) ^ 2 =
      (1 - ⟪(x : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫) / 2 := by
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
    ← dist_eq_norm, ← Subtype.dist_eq, Metric.dist_sq_unitSphere_eq x y]
  ring

private lemma dist_half_unitSphere_le_iff_mem_cap {d : ℕ}
    (x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    dist ((1 / 2 : ℝ) • (x : EuclideanSpace ℝ (Fin d)))
        ((1 / 2 : ℝ) • (y : EuclideanSpace ℝ (Fin d))) ≤ ε ↔
      y ∈ Metric.closedSphericalCap (x : EuclideanSpace ℝ (Fin d))
        (Real.cos (2 * Real.arcsin ε)) := by
  rw [Metric.mem_closedSphericalCap, real_inner_comm]
  have hcos : Real.cos (2 * Real.arcsin ε) = 1 - 2 * ε ^ 2 := by
    have h := Real.cos_two_mul' (Real.arcsin ε)
    have hsq : Real.sin (Real.arcsin ε) ^ 2 + Real.cos (Real.arcsin ε) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq _
    rw [Real.sin_arcsin (by linarith) hε1] at h hsq
    linarith
  rw [← sq_le_sq₀ dist_nonneg hε0, dist_half_unitSphere_sq_eq, hcos]
  constructor <;> intro h <;> linarith

private lemma le_dist_half_unitSphere_iff_mem_neg_cap {d : ℕ}
    (x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    1 - ε ≤ dist ((1 / 2 : ℝ) • (x : EuclideanSpace ℝ (Fin d)))
        ((1 / 2 : ℝ) • (y : EuclideanSpace ℝ (Fin d))) ↔
      y ∈ Metric.closedSphericalCap (-(x : EuclideanSpace ℝ (Fin d)))
        (Real.cos (2 * Real.arccos (1 - ε))) := by
  rw [Metric.mem_closedSphericalCap, inner_neg_right, real_inner_comm]
  have hcos : Real.cos (2 * Real.arccos (1 - ε)) = 2 * (1 - ε) ^ 2 - 1 := by
    rw [Real.cos_two_mul, Real.cos_arccos (by linarith) (by linarith)]
  rw [← sq_le_sq₀ (by linarith) dist_nonneg, dist_half_unitSphere_sq_eq, hcos]
  constructor <;> intro h <;> linarith

/-- Two-sided `ε ^ (d - 1)` asymptotics for `neighborMeasure (sharpSphereMeasure d) ε` in
dimension `d ≥ 2`. -/
theorem sharpSphereMeasure_neighbor_asymptotics {d : ℕ} (hd : 2 ≤ d) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      c₁ * ε ^ (d - 1) ≤ neighborMeasure (sharpSphereMeasure d) ε ∧
        neighborMeasure (sharpSphereMeasure d) ε ≤ c₂ * ε ^ (d - 1) := by
  obtain ⟨b₁, hb₁, b₂, hb₂, hcap⟩ :=
    MeasureTheory.uniformSphereMeasure_real_closedSphericalCap_bounds hd
  refine ⟨b₁ * (2 : ℝ) ^ (d - 1), by positivity, b₂ * Real.pi ^ (d - 1), by positivity, ?_⟩
  intro ε hε0 hε1
  let r : ℝ := 2 * Real.arcsin ε
  have ha0 : 0 ≤ Real.arcsin ε := Real.arcsin_nonneg.mpr hε0.le
  have ha_pi : Real.arcsin ε ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two ε
  have hr_mem : r ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
  have hsin_eq : Real.sin (Real.arcsin ε) = ε := Real.sin_arcsin (by linarith) hε1.le
  have hr_low : 2 * ε ≤ r := by
    have hsin : Real.sin (Real.arcsin ε) ≤ Real.arcsin ε := Real.sin_le ha0
    rw [hsin_eq] at hsin
    dsimp only [r]; linarith
  have hr_high : r ≤ Real.pi * ε := by
    have hjor : 2 / Real.pi * Real.arcsin ε ≤ Real.sin (Real.arcsin ε) :=
      Real.mul_le_sin ha0 ha_pi
    rw [hsin_eq] at hjor
    have hmul := mul_le_mul_of_nonneg_left hjor Real.pi_pos.le
    rw [← mul_assoc, mul_div_cancel₀ _ Real.pi_pos.ne'] at hmul
    exact hmul
  have hS : MeasurableSet
      {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | dist q.1 q.2 ≤ ε} :=
    (isClosed_le continuous_dist continuous_const).measurableSet
  have hbounds := sharpSphereMeasure_prod_real_between hd hS
    (mul_nonneg hb₁.le (pow_nonneg hr_mem.1 _)) fun x ↦ by
      have hset :
          {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
            ((1 / 2 : ℝ) • (x : EuclideanSpace ℝ (Fin d)),
              (1 / 2 : ℝ) • (y : EuclideanSpace ℝ (Fin d))) ∈
              {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
                dist q.1 q.2 ≤ ε}} =
            Metric.closedSphericalCap (x : EuclideanSpace ℝ (Fin d)) (Real.cos r) := by
        ext y
        exact dist_half_unitSphere_le_iff_mem_cap x y hε0.le hε1.le
      rw [hset]
      exact hcap x hr_mem
  rw [← neighborMeasure_def] at hbounds
  have hpow_low : (2 : ℝ) ^ (d - 1) * ε ^ (d - 1) ≤ r ^ (d - 1) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hr_low _
  have hpow_high : r ^ (d - 1) ≤ Real.pi ^ (d - 1) * ε ^ (d - 1) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hr_mem.1 hr_high _
  refine ⟨?_, ?_⟩
  · calc
      b₁ * (2 : ℝ) ^ (d - 1) * ε ^ (d - 1)
          = b₁ * ((2 : ℝ) ^ (d - 1) * ε ^ (d - 1)) := by ring
      _ ≤ b₁ * r ^ (d - 1) := mul_le_mul_of_nonneg_left hpow_low hb₁.le
      _ ≤ neighborMeasure (sharpSphereMeasure d) ε := hbounds.1
  · calc
      neighborMeasure (sharpSphereMeasure d) ε
          ≤ b₂ * r ^ (d - 1) := hbounds.2
      _ ≤ b₂ * (Real.pi ^ (d - 1) * ε ^ (d - 1)) := mul_le_mul_of_nonneg_left hpow_high hb₂.le
      _ = b₂ * Real.pi ^ (d - 1) * ε ^ (d - 1) := by ring

/-- Two-sided `ε ^ (((d : ℝ) - 1) / 2)` asymptotics for `antipodeMeasure (sharpSphereMeasure d) ε`
in dimension `d ≥ 2`. -/
theorem sharpSphereMeasure_antipode_asymptotics {d : ℕ} (hd : 2 ≤ d) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      c₁ * ε ^ (((d : ℝ) - 1) / 2) ≤ antipodeMeasure (sharpSphereMeasure d) ε ∧
        antipodeMeasure (sharpSphereMeasure d) ε ≤ c₂ * ε ^ (((d : ℝ) - 1) / 2) := by
  obtain ⟨b₁, hb₁, b₂, hb₂, hcap⟩ :=
    MeasureTheory.uniformSphereMeasure_real_closedSphericalCap_bounds hd
  refine ⟨b₁ * (2 * Real.sqrt 2) ^ (d - 1), by positivity,
    b₂ * (Real.pi * Real.sqrt 2) ^ (d - 1), by positivity, ?_⟩
  intro ε hε0 hε1
  let r : ℝ := 2 * Real.arccos (1 - ε)
  have ha0 : 0 ≤ Real.arccos (1 - ε) := Real.arccos_nonneg (1 - ε)
  have ha_pi : Real.arccos (1 - ε) ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr (by linarith)
  have hr_mem : r ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
  let φ : ℝ := Real.arccos (1 - ε) / 2
  have hφ0 : 0 ≤ φ := by dsimp only [φ]; linarith
  have hφ_pi : φ ≤ Real.pi / 2 := by dsimp only [φ]; linarith [Real.pi_pos]
  have hsin_φ0 : 0 ≤ Real.sin φ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hφ0 (hφ_pi.trans (half_le_self Real.pi_pos.le))
  have hsin_sq : Real.sin φ ^ 2 = ε / 2 := by
    have hcos := Real.cos_two_mul' φ
    have hsq := Real.sin_sq_add_cos_sq φ
    have h2φ : 2 * φ = Real.arccos (1 - ε) := by dsimp only [φ]; ring
    rw [h2φ, Real.cos_arccos (by linarith) (by linarith)] at hcos
    linarith
  have hsin_val : Real.sin φ = Real.sqrt ε / Real.sqrt 2 := by
    rw [← Real.sqrt_div hε0.le, ← Real.sqrt_sq hsin_φ0, hsin_sq]
  have hr_low : 2 * Real.sqrt 2 * Real.sqrt ε ≤ r := by
    have hsin : Real.sin φ ≤ φ := Real.sin_le hφ0
    rw [hsin_val] at hsin
    have h1 := mul_le_mul_of_nonneg_left hsin (by positivity : 0 ≤ 2 * Real.sqrt 2)
    have hmul_lhs : 2 * Real.sqrt 2 * (Real.sqrt ε / Real.sqrt 2) = 2 * Real.sqrt ε := by
      field_simp [(Real.sqrt_pos.mpr two_pos).ne']
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg 2)
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    calc
      2 * Real.sqrt 2 * Real.sqrt ε
          = Real.sqrt 2 * (2 * Real.sqrt ε) := by ring
      _ = Real.sqrt 2 * (2 * Real.sqrt 2 * (Real.sqrt ε / Real.sqrt 2)) := by rw [hmul_lhs]
      _ ≤ Real.sqrt 2 * (2 * Real.sqrt 2 * φ) := h2
      _ = 2 * (Real.sqrt 2 * Real.sqrt 2) * φ := by ring
      _ = 2 * Real.arccos (1 - ε) := by rw [hsq2]; dsimp only [φ]; ring
  have hr_high : r ≤ Real.pi * Real.sqrt 2 * Real.sqrt ε := by
    have hjor : 2 / Real.pi * φ ≤ Real.sin φ := Real.mul_le_sin hφ0 hφ_pi
    rw [hsin_val] at hjor
    have hmul := mul_le_mul_of_nonneg_left hjor Real.pi_pos.le
    rw [← mul_assoc, mul_div_cancel₀ _ Real.pi_pos.ne'] at hmul
    have h2 : Real.arccos (1 - ε) ≤ Real.pi * (Real.sqrt ε / Real.sqrt 2) := by
      dsimp only [φ] at hmul; linarith
    have hsq2 : (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 := by
      rw [div_eq_iff (Real.sqrt_pos.mpr two_pos).ne', Real.mul_self_sqrt zero_le_two]
    calc
      r = 2 * Real.arccos (1 - ε) := rfl
      _ ≤ 2 * (Real.pi * (Real.sqrt ε / Real.sqrt 2)) :=
            mul_le_mul_of_nonneg_left h2 zero_le_two
      _ = Real.pi * (2 / Real.sqrt 2) * Real.sqrt ε := by ring
      _ = Real.pi * Real.sqrt 2 * Real.sqrt ε := by rw [hsq2]
  have hS : MeasurableSet
      {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | 1 - ε ≤ dist q.1 q.2} :=
    (isClosed_le continuous_const continuous_dist).measurableSet
  have hbounds := sharpSphereMeasure_prod_real_between hd hS
    (mul_nonneg hb₁.le (pow_nonneg hr_mem.1 _)) fun x ↦ by
      have hset :
          {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
            ((1 / 2 : ℝ) • (x : EuclideanSpace ℝ (Fin d)),
              (1 / 2 : ℝ) • (y : EuclideanSpace ℝ (Fin d))) ∈
              {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
                1 - ε ≤ dist q.1 q.2}} =
            Metric.closedSphericalCap (-(x : EuclideanSpace ℝ (Fin d))) (Real.cos r) := by
        ext y
        exact le_dist_half_unitSphere_iff_mem_neg_cap x y hε0.le hε1.le
      rw [hset]
      exact hcap (-x) hr_mem
  rw [← antipodeMeasure_def] at hbounds
  have hsqrt_pow : Real.sqrt ε ^ (d - 1) = ε ^ (((d : ℝ) - 1) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ (d - 1), ← Real.rpow_mul hε0.le,
      Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    congr 1; ring
  have hpow_low : (2 * Real.sqrt 2) ^ (d - 1) * ε ^ (((d : ℝ) - 1) / 2) ≤ r ^ (d - 1) := by
    rw [← hsqrt_pow, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) hr_low _
  have hpow_high : r ^ (d - 1) ≤ (Real.pi * Real.sqrt 2) ^ (d - 1) * ε ^ (((d : ℝ) - 1) / 2) := by
    rw [← hsqrt_pow, ← mul_pow]; exact pow_le_pow_left₀ hr_mem.1 hr_high _
  refine ⟨?_, ?_⟩
  · calc
      b₁ * (2 * Real.sqrt 2) ^ (d - 1) * ε ^ (((d : ℝ) - 1) / 2)
          = b₁ * ((2 * Real.sqrt 2) ^ (d - 1) * ε ^ (((d : ℝ) - 1) / 2)) := by ring
      _ ≤ b₁ * r ^ (d - 1) := mul_le_mul_of_nonneg_left hpow_low hb₁.le
      _ ≤ antipodeMeasure (sharpSphereMeasure d) ε := hbounds.1
  · calc
      antipodeMeasure (sharpSphereMeasure d) ε
          ≤ b₂ * r ^ (d - 1) := hbounds.2
      _ ≤ b₂ * ((Real.pi * Real.sqrt 2) ^ (d - 1) * ε ^ (((d : ℝ) - 1) / 2)) :=
            mul_le_mul_of_nonneg_left hpow_high hb₂.le
      _ = b₂ * (Real.pi * Real.sqrt 2) ^ (d - 1) * ε ^ (((d : ℝ) - 1) / 2) := by ring

/-- Optimality of the exponent `((d : ℝ) - 1) / 2` in every dimension `d ≥ 2`: no strictly smaller
exponent `α < ((d : ℝ) - 1) / 2` can satisfy a uniform bound
`C * ε ^ α * antipodeMeasure (sharpSphereMeasure d) ε ≤ neighborMeasure (sharpSphereMeasure d) ε`
for all `0 < ε < 1`. -/
theorem sharpSphereMeasure_exponent_optimal {d : ℕ} (hd : 2 ≤ d) {α : ℝ}
    (hα : α < ((d : ℝ) - 1) / 2) :
    ¬ ∃ C > (0 : ℝ), ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      C * ε ^ α * antipodeMeasure (sharpSphereMeasure d) ε ≤
        neighborMeasure (sharpSphereMeasure d) ε := by
  rintro ⟨C, hC, hbound⟩
  obtain ⟨a₁, ha₁, _, _, hA⟩ := sharpSphereMeasure_antipode_asymptotics hd
  obtain ⟨_, _, b₂, hb₂, hN⟩ := sharpSphereMeasure_neighbor_asymptotics hd
  let δ : ℝ := ((d : ℝ) - 1) / 2 - α
  have hδ : 0 < δ := sub_pos.mpr hα
  let t : ℝ := C * a₁ / (2 * b₂)
  have ht : 0 < t := by positivity
  let ε : ℝ := min (1 / 2 : ℝ) (t ^ (1 / δ))
  have hε0 : 0 < ε := lt_min (by norm_num) (Real.rpow_pos_of_pos ht _)
  have hε1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hpowN : ε ^ (d - 1) = ε ^ ((d : ℝ) - 1) := by
    rw [← Real.rpow_natCast ε (d - 1), Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have hpow_split : ε ^ ((d : ℝ) - 1) = ε ^ δ * ε ^ (α + ((d : ℝ) - 1) / 2) := by
    rw [← Real.rpow_add hε0]; congr 1; dsimp only [δ]; ring
  have hchain : (C * a₁) * ε ^ (α + ((d : ℝ) - 1) / 2) ≤
      (b₂ * ε ^ δ) * ε ^ (α + ((d : ℝ) - 1) / 2) := by
    have hmul : C * ε ^ α * (a₁ * ε ^ (((d : ℝ) - 1) / 2)) ≤
        C * ε ^ α * antipodeMeasure (sharpSphereMeasure d) ε :=
      mul_le_mul_of_nonneg_left (hA hε0 hε1).1 (mul_nonneg hC.le (Real.rpow_nonneg hε0.le _))
    calc
      (C * a₁) * ε ^ (α + ((d : ℝ) - 1) / 2)
          = C * ε ^ α * (a₁ * ε ^ (((d : ℝ) - 1) / 2)) := by rw [Real.rpow_add hε0]; ring
      _ ≤ C * ε ^ α * antipodeMeasure (sharpSphereMeasure d) ε := hmul
      _ ≤ neighborMeasure (sharpSphereMeasure d) ε := hbound hε0 hε1
      _ ≤ b₂ * ε ^ (d - 1) := (hN hε0 hε1).2
      _ = (b₂ * ε ^ δ) * ε ^ (α + ((d : ℝ) - 1) / 2) := by rw [hpowN, hpow_split]; ring
  have hle_div : C * a₁ ≤ b₂ * ε ^ δ :=
    le_of_mul_le_mul_right hchain (Real.rpow_pos_of_pos hε0 _)
  have hε_rpow : ε ^ δ ≤ t :=
    (Real.rpow_le_rpow hε0.le (min_le_right _ _) hδ.le).trans_eq (by
      rw [one_div, Real.rpow_inv_rpow ht.le hδ.ne'])
  have hcontr : C * a₁ ≤ C * a₁ / 2 :=
    hle_div.trans ((mul_le_mul_of_nonneg_left hε_rpow hb₂.le).trans_eq (by
      dsimp only [t]; field_simp [hb₂.ne']))
  linarith [mul_pos hC ha₁]

end SphereSharpness

/-! ### Distance-Level Set Nullity -/

section DistanceLevelNullity

/-- In dimension `d ≥ 2`, every inner-product level set `{y ∈ S^{d-1} | ⟪x, y⟫ = t}` around a
unit vector `x` has uniform sphere measure zero (for any real `t`). -/
theorem uniformSphereMeasure_inner_eq_const_eq_zero {d : ℕ} (hd : 2 ≤ d)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (t : ℝ) :
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
      {y | ⟪(x : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫ = t} = 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  have hmeas : Measurable (fun y : Metric.sphere (0 : E) 1 ↦ ⟪(x : E), (y : E)⟫) := by fun_prop
  have hset : {y : Metric.sphere (0 : E) 1 | ⟪(x : E), (y : E)⟫ = t} =
      (fun y : Metric.sphere (0 : E) 1 ↦ ⟪(x : E), (y : E)⟫) ⁻¹' {t} := rfl
  have hfinrank : 2 ≤ Module.finrank ℝ E := by
    simpa [E, finrank_euclideanSpace_fin] using hd
  rw [hset, ← Measure.map_apply hmeas (measurableSet_singleton t),
    TauCeti.Probability.map_inner_uniformSphereMeasure hfinrank (x : E),
    norm_eq_of_mem_sphere x, Measure.map_apply (by fun_prop) (measurableSet_singleton t)]
  have hpre : (fun z : ℝ ↦ (1 : ℝ) * (-1 + 2 * z)) ⁻¹' {t} = {(t + 1) / 2} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, one_mul]
    constructor <;> intro hz <;> linarith
  rw [hpre, TauCeti.Probability.betaMeasure_eq_withDensity_ofReal,
    withDensity_apply _ (measurableSet_singleton _), Measure.restrict_singleton,
    measure_singleton, zero_smul, lintegral_zero_measure]

/-- For `d ≥ 2` and every `r : ℝ`, the distance-level set `{(x, y) | dist x y = r}` has
product measure zero under `(sharpSphereMeasure d).prod (sharpSphereMeasure d)`. -/
theorem sharpSphereMeasure_prod_dist_eq_zero {d : ℕ} (hd : 2 ≤ d) (r : ℝ) :
    ((sharpSphereMeasure d).prod (sharpSphereMeasure d))
      {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | dist q.1 q.2 = r} = 0 := by
  have hS : MeasurableSet
      {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | dist q.1 q.2 = r} :=
    (isClosed_eq continuous_dist continuous_const).measurableSet
  rw [sharpSphereMeasure_prod_apply_eq_lintegral hd hS]
  have hzero : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
        {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
          ((1 / 2 : ℝ) • (x : EuclideanSpace ℝ (Fin d)),
            (1 / 2 : ℝ) • (y : EuclideanSpace ℝ (Fin d))) ∈
            {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | dist q.1 q.2 = r}} =
        0 := by
    intro x
    have hsub :
        {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
          ((1 / 2 : ℝ) • (x : EuclideanSpace ℝ (Fin d)),
            (1 / 2 : ℝ) • (y : EuclideanSpace ℝ (Fin d))) ∈
            {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | dist q.1 q.2 = r}} ⊆
          {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
            ⟪(x : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫ =
              1 - 2 * r ^ 2} := by
      intro y hy
      change dist ((1 / 2 : ℝ) • (x : EuclideanSpace ℝ (Fin d)))
          ((1 / 2 : ℝ) • (y : EuclideanSpace ℝ (Fin d))) = r at hy
      have hsq := congrArg (fun z : ℝ ↦ z ^ 2) hy
      rw [dist_half_unitSphere_sq_eq] at hsq
      change ⟪(x : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫ = 1 - 2 * r ^ 2
      linarith
    exact nonpos_iff_eq_zero.mp ((measure_mono hsub).trans_eq
      (uniformSphereMeasure_inner_eq_const_eq_zero hd x (1 - 2 * r ^ 2)))
  simp_rw [hzero]
  simp

end DistanceLevelNullity

/-! ### Almost-Sure Distinctness, U-Statistic SLLN, and Finite Optimality -/

section UStatSLLN

/-- For `d ≥ 2`, an i.i.d. sequence drawn from `sharpSphereMeasure d` has pairwise distinct
entries almost surely. -/
theorem ae_pairwise_distinct_infinitePi_sharpSphereMeasure {d : ℕ} (hd : 2 ≤ d) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ sharpSphereMeasure d),
      ∀ i j : ℕ, i ≠ j → ω i ≠ ω j := by
  let μ := sharpSphereMeasure d
  let P := Measure.infinitePi fun _ : ℕ ↦ μ
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_sharpSphereMeasure hd
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  by_cases hij : i = j
  · exact ae_of_all P fun _ hne ↦ (hne hij).elim
  · have hmeas : Measurable (fun ω : ℕ → EuclideanSpace ℝ (Fin d) ↦ (ω i, ω j)) := by fun_prop
    have hS : MeasurableSet
        {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | dist q.1 q.2 = 0} :=
      (isClosed_eq continuous_dist continuous_const).measurableSet
    have hnull : P {ω | ω i = ω j} = 0 := by
      have hpre : {ω : ℕ → EuclideanSpace ℝ (Fin d) | ω i = ω j} =
          (fun ω ↦ (ω i, ω j)) ⁻¹'
            {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | dist q.1 q.2 = 0} := by
        ext ω; simp [dist_eq_zero]
      rw [hpre, ← Measure.map_apply hmeas hS, Measure.infinitePi_map_eval_prod hij]
      exact sharpSphereMeasure_prod_dist_eq_zero hd 0
    have hset : {ω : ℕ → EuclideanSpace ℝ (Fin d) | ¬ (i ≠ j → ω i ≠ ω j)} =
        {ω | ω i = ω j} := by
      ext ω; simp [hij]
    rw [ae_iff, hset]
    exact hnull

private lemma sum_ite_eq_self (n : ℕ) :
    (∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, if a = b then (1 : ℝ) else 0) = n := by
  calc
    (∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, if a = b then (1 : ℝ) else 0)
        = ∑ a ∈ Finset.range n, (1 : ℝ) := Finset.sum_congr rfl fun a ha ↦ by
            simp [Finset.sum_ite_eq, ha]
    _ = n := by simp

private lemma ite_or_le_add (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P ∨ Q then (1 : ℝ) else 0) ≤ (if P then 1 else 0) + (if Q then 1 else 0) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

private lemma sum_four_bad_le (n : ℕ) :
    (∑ i₁ ∈ Finset.range n, ∑ j₁ ∈ Finset.range n, ∑ i₂ ∈ Finset.range n,
      ∑ j₂ ∈ Finset.range n,
        if i₁ = j₁ ∨ i₂ = j₂ ∨ i₁ = i₂ ∨ i₁ = j₂ ∨ j₁ = i₂ ∨ j₁ = j₂
        then (1 : ℝ) else 0) ≤ 6 * (n : ℝ) ^ 3 := by
  have hind_le : ∀ i₁ j₁ i₂ j₂ : ℕ,
      (if i₁ = j₁ ∨ i₂ = j₂ ∨ i₁ = i₂ ∨ i₁ = j₂ ∨ j₁ = i₂ ∨ j₁ = j₂
        then (1 : ℝ) else 0) ≤
        (if i₁ = j₁ then (1 : ℝ) else 0) + (if i₂ = j₂ then (1 : ℝ) else 0) +
        (if i₁ = i₂ then (1 : ℝ) else 0) + (if i₁ = j₂ then (1 : ℝ) else 0) +
        (if j₁ = i₂ then (1 : ℝ) else 0) + (if j₁ = j₂ then (1 : ℝ) else 0) := by
    intro i₁ j₁ i₂ j₂
    have h1 := ite_or_le_add (i₁ = j₁) (i₂ = j₂ ∨ i₁ = i₂ ∨ i₁ = j₂ ∨ j₁ = i₂ ∨ j₁ = j₂)
    have h2 := ite_or_le_add (i₂ = j₂) (i₁ = i₂ ∨ i₁ = j₂ ∨ j₁ = i₂ ∨ j₁ = j₂)
    have h3 := ite_or_le_add (i₁ = i₂) (i₁ = j₂ ∨ j₁ = i₂ ∨ j₁ = j₂)
    have h4 := ite_or_le_add (i₁ = j₂) (j₁ = i₂ ∨ j₁ = j₂)
    have h5 := ite_or_le_add (j₁ = i₂) (j₁ = j₂)
    linarith
  have hsum_le :
      (∑ i₁ ∈ Finset.range n, ∑ j₁ ∈ Finset.range n, ∑ i₂ ∈ Finset.range n,
        ∑ j₂ ∈ Finset.range n,
          if i₁ = j₁ ∨ i₂ = j₂ ∨ i₁ = i₂ ∨ i₁ = j₂ ∨ j₁ = i₂ ∨ j₁ = j₂
          then (1 : ℝ) else 0) ≤
        (∑ i₁ ∈ Finset.range n, ∑ j₁ ∈ Finset.range n, ∑ _i₂ ∈ Finset.range n,
          ∑ _j₂ ∈ Finset.range n, (if i₁ = j₁ then (1 : ℝ) else 0)) +
        (∑ _i₁ ∈ Finset.range n, ∑ _j₁ ∈ Finset.range n, ∑ i₂ ∈ Finset.range n,
          ∑ j₂ ∈ Finset.range n, (if i₂ = j₂ then (1 : ℝ) else 0)) +
        (∑ i₁ ∈ Finset.range n, ∑ _j₁ ∈ Finset.range n, ∑ i₂ ∈ Finset.range n,
          ∑ _j₂ ∈ Finset.range n, (if i₁ = i₂ then (1 : ℝ) else 0)) +
        (∑ i₁ ∈ Finset.range n, ∑ _j₁ ∈ Finset.range n, ∑ _i₂ ∈ Finset.range n,
          ∑ j₂ ∈ Finset.range n, (if i₁ = j₂ then (1 : ℝ) else 0)) +
        (∑ _i₁ ∈ Finset.range n, ∑ j₁ ∈ Finset.range n, ∑ i₂ ∈ Finset.range n,
          ∑ _j₂ ∈ Finset.range n, (if j₁ = i₂ then (1 : ℝ) else 0)) +
        (∑ _i₁ ∈ Finset.range n, ∑ j₁ ∈ Finset.range n, ∑ _i₂ ∈ Finset.range n,
          ∑ j₂ ∈ Finset.range n, (if j₁ = j₂ then (1 : ℝ) else 0)) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i₁ _ ↦ Finset.sum_le_sum fun j₁ _ ↦
      Finset.sum_le_sum fun i₂ _ ↦ Finset.sum_le_sum fun j₂ _ ↦ hind_le i₁ j₁ i₂ j₂
  have hs1 : (∑ i₁ ∈ Finset.range n, ∑ j₁ ∈ Finset.range n, ∑ _i₂ ∈ Finset.range n,
      ∑ _j₂ ∈ Finset.range n, (if i₁ = j₁ then (1 : ℝ) else 0)) = (n : ℝ) ^ 3 := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum,
      sum_ite_eq_self]; ring
  have hs2 : (∑ _i₁ ∈ Finset.range n, ∑ _j₁ ∈ Finset.range n, ∑ i₂ ∈ Finset.range n,
      ∑ j₂ ∈ Finset.range n, (if i₂ = j₂ then (1 : ℝ) else 0)) = (n : ℝ) ^ 3 := by
    simp only [sum_ite_eq_self, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hs3 : (∑ i₁ ∈ Finset.range n, ∑ _j₁ ∈ Finset.range n, ∑ i₂ ∈ Finset.range n,
      ∑ _j₂ ∈ Finset.range n, (if i₁ = i₂ then (1 : ℝ) else 0)) = (n : ℝ) ^ 3 := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum,
      sum_ite_eq_self]; ring
  have hs4 : (∑ i₁ ∈ Finset.range n, ∑ _j₁ ∈ Finset.range n, ∑ _i₂ ∈ Finset.range n,
      ∑ j₂ ∈ Finset.range n, (if i₁ = j₂ then (1 : ℝ) else 0)) = (n : ℝ) ^ 3 := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum,
      sum_ite_eq_self]; ring
  have hs5 : (∑ _i₁ ∈ Finset.range n, ∑ j₁ ∈ Finset.range n, ∑ i₂ ∈ Finset.range n,
      ∑ _j₂ ∈ Finset.range n, (if j₁ = i₂ then (1 : ℝ) else 0)) = (n : ℝ) ^ 3 := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum,
      sum_ite_eq_self]; ring
  have hs6 : (∑ _i₁ ∈ Finset.range n, ∑ j₁ ∈ Finset.range n, ∑ _i₂ ∈ Finset.range n,
      ∑ j₂ ∈ Finset.range n, (if j₁ = j₂ then (1 : ℝ) else 0)) = (n : ℝ) ^ 3 := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum,
      sum_ite_eq_self]; ring
  linarith

private lemma integral_uStat_sq_sub_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (K : α → α → ℝ)
    (hK_meas : Measurable (Function.uncurry K))
    (hK_bounds : ∀ x y, K x y ∈ Set.Icc (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n) :
    let P := Measure.infinitePi fun _ : ℕ ↦ μ
    let p := ∫ q, K q.1 q.2 ∂(μ.prod μ)
    let V (m : ℕ) (ω : ℕ → α) :=
      (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, K (ω i) (ω j)) / (m : ℝ) ^ 2
    ∫ ω, (V n ω - p) ^ 2 ∂P ≤ 6 / (n : ℝ) := by
  intro P p V
  have hp_int : Integrable (fun q : α × α ↦ K q.1 q.2) (μ.prod μ) :=
    Integrable.of_bound hK_meas.aestronglyMeasurable 1 (ae_of_all _ fun q ↦ by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [(hK_bounds q.1 q.2).1], (hK_bounds q.1 q.2).2⟩)
  have hp_nonneg : 0 ≤ p := integral_nonneg fun q ↦ (hK_bounds q.1 q.2).1
  have hp_le_one : p ≤ 1 :=
    (integral_mono hp_int (integrable_const 1) fun q ↦ (hK_bounds q.1 q.2).2).trans_eq (by simp)
  let F (i j : ℕ) (ω : ℕ → α) : ℝ := K (ω i) (ω j) - p
  have hF_meas : ∀ i j, Measurable (F i j) := fun i j ↦ by
    refine Measurable.sub ?_ measurable_const
    change Measurable (Function.uncurry K ∘ fun ω : ℕ → α ↦ (ω i, ω j))
    exact hK_meas.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
  have hF_bd : ∀ i j ω, |F i j ω| ≤ 1 := fun i j ω ↦ by
    rw [abs_le]
    exact ⟨by linarith [(hK_bounds (ω i) (ω j)).1, hp_le_one],
      by linarith [(hK_bounds (ω i) (ω j)).2, hp_nonneg]⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hV_sub_eq : ∀ ω, V n ω - p =
      (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, F i j ω) / (n : ℝ) ^ 2 := by
    intro ω; dsimp only [V, F]
    have hconst : ∑ _i ∈ Finset.range n, ∑ _j ∈ Finset.range n, p = (n : ℝ) ^ 2 * p := by
      simp [Finset.sum_const, nsmul_eq_mul]; ring
    simp_rw [Finset.sum_sub_distrib]
    rw [hconst, sub_div, mul_div_cancel_left₀ _ (pow_ne_zero 2 hn_pos.ne')]
  have hsq_eq : ∀ ω, (V n ω - p) ^ 2 =
      (∑ i₁ ∈ Finset.range n, ∑ j₁ ∈ Finset.range n, ∑ i₂ ∈ Finset.range n,
        ∑ j₂ ∈ Finset.range n, F i₁ j₁ ω * F i₂ j₂ ω) / (n : ℝ) ^ 4 := by
    intro ω
    rw [hV_sub_eq, div_pow, ← pow_mul, show 2 * 2 = 4 by rfl, sq, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun i₁ _ ↦ ?_; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₂ _ ↦ ?_; rw [Finset.mul_sum]
  have hprod_int : ∀ i₁ j₁ i₂ j₂, Integrable (fun ω ↦ F i₁ j₁ ω * F i₂ j₂ ω) P :=
    fun i₁ j₁ i₂ j₂ ↦ Integrable.of_bound
      ((hF_meas i₁ j₁).mul (hF_meas i₂ j₂)).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (hF_bd i₁ j₁ ω) (hF_bd i₂ j₂ ω) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul 1))
  have hiid : iIndepFun (fun i (ω : ℕ → α) ↦ ω i) P :=
    iIndepFun_infinitePi (fun _ ↦ measurable_id)
  have hmean_zero : ∀ {i j}, i ≠ j → ∫ ω, F i j ω ∂P = 0 := by
    intro i j hij
    have hmap : P.map (fun ω : ℕ → α ↦ (ω i, ω j)) = μ.prod μ :=
      Measure.infinitePi_map_eval_prod hij
    have hint_sub : Integrable (fun q : α × α ↦ K q.1 q.2 - p) (μ.prod μ) :=
      hp_int.sub (integrable_const p)
    have heq : ∫ ω, F i j ω ∂P = ∫ q, (K q.1 q.2 - p) ∂(μ.prod μ) := by
      rw [← hmap]
      exact (integral_map ((measurable_pi_apply i).prodMk (measurable_pi_apply j)).aemeasurable
        (by rw [hmap]; exact hint_sub.aestronglyMeasurable)).symm
    rw [heq, integral_sub hp_int (integrable_const p)]; simp [p]
  have hind_zero : ∀ i₁ j₁ i₂ j₂,
      i₁ ≠ j₁ → i₂ ≠ j₂ → i₁ ≠ i₂ → i₁ ≠ j₂ → j₁ ≠ i₂ → j₁ ≠ j₂ →
      ∫ ω, F i₁ j₁ ω * F i₂ j₂ ω ∂P = 0 := by
    intro i₁ j₁ i₂ j₂ h1 h2 h3 h4 h5 h6
    have hind : IndepFun (fun ω : ℕ → α ↦ (ω i₁, ω j₁))
        (fun ω : ℕ → α ↦ (ω i₂, ω j₂)) P :=
      Kernel.iIndepFun.indepFun_prodMk_prodMk hiid (fun i ↦ measurable_pi_apply i)
        i₁ j₁ i₂ j₂ h3 h4 h5 h6
    have hφ : Measurable (fun q : α × α ↦ K q.1 q.2 - p) := by
      change Measurable (fun q : α × α ↦ Function.uncurry K q - p)
      exact hK_meas.sub measurable_const
    have hindF : IndepFun (F i₁ j₁) (F i₂ j₂) P := hind.comp hφ hφ
    have hmul := hindF.integral_fun_mul_eq_mul_integral
      (hF_meas i₁ j₁).aestronglyMeasurable (hF_meas i₂ j₂).aestronglyMeasurable
    change ∫ ω, F i₁ j₁ ω * F i₂ j₂ ω ∂P = (∫ ω, F i₁ j₁ ω ∂P) * ∫ ω, F i₂ j₂ ω ∂P at hmul
    rw [hmul, hmean_zero h1, hmean_zero h2, mul_zero]
  have hterm_le : ∀ i₁ j₁ i₂ j₂,
      ∫ ω, F i₁ j₁ ω * F i₂ j₂ ω ∂P ≤
        if i₁ = j₁ ∨ i₂ = j₂ ∨ i₁ = i₂ ∨ i₁ = j₂ ∨ j₁ = i₂ ∨ j₁ = j₂
        then (1 : ℝ) else 0 := by
    intro i₁ j₁ i₂ j₂
    by_cases hbad : i₁ = j₁ ∨ i₂ = j₂ ∨ i₁ = i₂ ∨ i₁ = j₂ ∨ j₁ = i₂ ∨ j₁ = j₂
    · simp only [hbad, ↓reduceIte]
      calc
        ∫ ω, F i₁ j₁ ω * F i₂ j₂ ω ∂P ≤ ∫ _ : ℕ → α, (1 : ℝ) ∂P :=
          integral_mono (hprod_int i₁ j₁ i₂ j₂) (integrable_const 1) fun ω ↦
            (le_abs_self _).trans (by
              rw [abs_mul]
              exact (mul_le_mul (hF_bd i₁ j₁ ω) (hF_bd i₂ j₂ ω) (abs_nonneg _)
                zero_le_one).trans_eq (one_mul 1))
        _ = 1 := by simp
    · simp only [hbad, ↓reduceIte]
      push Not at hbad
      rw [hind_zero i₁ j₁ i₂ j₂ hbad.1 hbad.2.1 hbad.2.2.1 hbad.2.2.2.1
        hbad.2.2.2.2.1 hbad.2.2.2.2.2]
  have hint_expand : ∫ ω, (V n ω - p) ^ 2 ∂P =
      (∑ i₁ ∈ Finset.range n, ∑ j₁ ∈ Finset.range n, ∑ i₂ ∈ Finset.range n,
        ∑ j₂ ∈ Finset.range n, ∫ ω, F i₁ j₁ ω * F i₂ j₂ ω ∂P) / (n : ℝ) ^ 4 := by
    simp_rw [hsq_eq, integral_div]; congr 1
    rw [integral_finsetSum _ fun i₁ _ ↦ integrable_finsetSum _ fun j₁ _ ↦
      integrable_finsetSum _ fun i₂ _ ↦ integrable_finsetSum _ fun j₂ _ ↦
        hprod_int i₁ j₁ i₂ j₂]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [integral_finsetSum _ fun j₁ _ ↦ integrable_finsetSum _ fun i₂ _ ↦
      integrable_finsetSum _ fun j₂ _ ↦ hprod_int i₁ j₁ i₂ j₂]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [integral_finsetSum _ fun i₂ _ ↦ integrable_finsetSum _ fun j₂ _ ↦
      hprod_int i₁ j₁ i₂ j₂]
    refine Finset.sum_congr rfl fun i₂ _ ↦
      integral_finsetSum _ fun j₂ _ ↦ hprod_int i₁ j₁ i₂ j₂
  rw [hint_expand]
  calc
    (∑ i₁ ∈ Finset.range n, ∑ j₁ ∈ Finset.range n, ∑ i₂ ∈ Finset.range n,
        ∑ j₂ ∈ Finset.range n, ∫ ω, F i₁ j₁ ω * F i₂ j₂ ω ∂P) / (n : ℝ) ^ 4
        ≤ (∑ i₁ ∈ Finset.range n, ∑ j₁ ∈ Finset.range n, ∑ i₂ ∈ Finset.range n,
            ∑ j₂ ∈ Finset.range n,
              if i₁ = j₁ ∨ i₂ = j₂ ∨ i₁ = i₂ ∨ i₁ = j₂ ∨ j₁ = i₂ ∨ j₁ = j₂
              then (1 : ℝ) else 0) / (n : ℝ) ^ 4 :=
          div_le_div_of_nonneg_right
            (Finset.sum_le_sum fun i₁ _ ↦ Finset.sum_le_sum fun j₁ _ ↦
              Finset.sum_le_sum fun i₂ _ ↦ Finset.sum_le_sum fun j₂ _ ↦
                hterm_le i₁ j₁ i₂ j₂) (by positivity)
    _ ≤ (6 * (n : ℝ) ^ 3) / (n : ℝ) ^ 4 :=
          div_le_div_of_nonneg_right (sum_four_bad_le n) (by positivity)
    _ = 6 / (n : ℝ) := by field_simp [hn_pos.ne']

private lemma ae_tendsto_uStat_symm {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (K : α → α → ℝ)
    (hK_meas : Measurable (Function.uncurry K))
    (hK_bounds : ∀ x y, K x y ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ μ),
      Filter.Tendsto
        (fun n : ℕ ↦
          (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, K (ω i) (ω j)) / (n : ℝ) ^ 2)
        Filter.atTop (nhds (∫ q, K q.1 q.2 ∂(μ.prod μ))) := by
  let P := Measure.infinitePi fun _ : ℕ ↦ μ
  let p := ∫ q, K q.1 q.2 ∂(μ.prod μ)
  let V (n : ℕ) (ω : ℕ → α) : ℝ :=
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, K (ω i) (ω j)) / (n : ℝ) ^ 2
  have hV_meas : ∀ n, Measurable (V n) := fun n ↦
    (Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
      hK_meas.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))).div_const _
  have hV_bounds : ∀ n ω, V n ω ∈ Set.Icc (0 : ℝ) 1 := by
    intro n ω
    by_cases hn : n = 0
    · subst hn; simp [V]
    · have hsum_nn : 0 ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, K (ω i) (ω j) :=
        Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ (hK_bounds (ω i) (ω j)).1
      have hsum_le : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, K (ω i) (ω j) ≤ (n : ℝ) ^ 2 :=
        (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          (hK_bounds (ω i) (ω j)).2).trans_eq (by
            simp [Finset.sum_const, nsmul_eq_mul]; ring)
      exact ⟨div_nonneg hsum_nn (by positivity), (div_le_one (by positivity)).mpr hsum_le⟩
  have hp_int : Integrable (fun q : α × α ↦ K q.1 q.2) (μ.prod μ) :=
    Integrable.of_bound hK_meas.aestronglyMeasurable 1 (ae_of_all _ fun q ↦ by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [(hK_bounds q.1 q.2).1], (hK_bounds q.1 q.2).2⟩)
  have hp_bounds : p ∈ Set.Icc (0 : ℝ) 1 := ⟨integral_nonneg fun q ↦ (hK_bounds q.1 q.2).1,
    (integral_mono hp_int (integrable_const 1) fun q ↦ (hK_bounds q.1 q.2).2).trans_eq
      (by simp)⟩
  have hsubseq_m : ∀ m : ℕ, ∀ᵐ ω ∂P, ∀ᶠ k in Filter.atTop,
      |V ((k + 1) ^ 2) ω - p| < 1 / ((m : ℝ) + 1) := by
    intro m
    let δ : ℝ := 1 / ((m : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    let s : ℕ → Set (ℕ → α) := fun k ↦ {ω | δ ≤ |V ((k + 1) ^ 2) ω - p|}
    have hs_bound : ∀ k : ℕ, P (s k) ≤ ENNReal.ofReal (6 / (δ ^ 2 * ((k : ℝ) + 1) ^ 2)) := by
      intro k
      let n := (k + 1) ^ 2
      have hn : 1 ≤ n := one_le_pow₀ (Nat.succ_pos k)
      have hsq_int : Integrable (fun ω ↦ (V n ω - p) ^ 2) P :=
        Integrable.of_bound (((hV_meas n).sub measurable_const).pow_const 2).aestronglyMeasurable
          1 (ae_of_all _ fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr
              ⟨by linarith [(hV_bounds n ω).1, hp_bounds.2],
               by linarith [(hV_bounds n ω).2, hp_bounds.1]⟩))
      have hs_meas : MeasurableSet (s k) :=
        measurableSet_le measurable_const
          (continuous_abs.measurable.comp ((hV_meas n).sub measurable_const))
      have hmarkov : δ ^ 2 * P.real (s k) ≤ ∫ ω, (V n ω - p) ^ 2 ∂P :=
        calc
          δ ^ 2 * P.real (s k) = ∫ _ in s k, δ ^ 2 ∂P := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ ∫ ω in s k, (V n ω - p) ^ 2 ∂P := setIntegral_mono_on
            (integrableOn_const (hs := measure_ne_top P _)) hsq_int.integrableOn hs_meas
            fun ω hω ↦ by
              dsimp only [n]
              simpa only [sq_abs] using pow_le_pow_left₀ hδ.le hω 2
          _ ≤ ∫ ω, (V n ω - p) ^ 2 ∂P :=
            setIntegral_le_integral hsq_int (ae_of_all _ fun _ ↦ sq_nonneg _)
      have hvar := integral_uStat_sq_sub_le μ K hK_meas hK_bounds hn
      have hcast : (n : ℝ) = ((k : ℝ) + 1) ^ 2 := by dsimp only [n]; push_cast; ring
      rw [hcast] at hvar
      have hreal_le : P.real (s k) ≤ 6 / (δ ^ 2 * ((k : ℝ) + 1) ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        have hmul := hmarkov.trans hvar
        have h1 : δ ^ 2 * P.real (s k) * ((k : ℝ) + 1) ^ 2 ≤
            6 / ((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 1) ^ 2 :=
          mul_le_mul_of_nonneg_right hmul (by positivity)
        rw [div_mul_cancel₀ _ (by positivity)] at h1
        linarith [show δ ^ 2 * ((k : ℝ) + 1) ^ 2 * P.real (s k) =
          δ ^ 2 * P.real (s k) * ((k : ℝ) + 1) ^ 2 by ring]
      rw [← ENNReal.ofReal_toReal (measure_ne_top P (s k))]
      exact ENNReal.ofReal_le_ofReal hreal_le
    have hsumm : Summable (fun k : ℕ ↦ 6 / (δ ^ 2 * ((k : ℝ) + 1) ^ 2)) := by
      have hbase : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) := by
        simpa only [one_div] using Real.summable_nat_pow_inv.mpr one_lt_two
      have hshift : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
        simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hbase
      convert hshift.mul_left (6 / δ ^ 2) using 1
      ext k; field_simp
    have htsum_ne_top : (∑' k : ℕ, P (s k)) ≠ ∞ :=
      ne_top_of_le_ne_top hsumm.tsum_ofReal_ne_top (tsum_le_tsum hs_bound)
    filter_upwards [ae_eventually_notMem htsum_ne_top] with ω hω
    refine hω.mono fun k hk ↦ ?_
    change ¬ δ ≤ |V ((k + 1) ^ 2) ω - p| at hk
    exact not_le.mp hk
  have hsubseq : ∀ᵐ ω ∂P, Filter.Tendsto (fun k : ℕ ↦ V ((k + 1) ^ 2) ω) Filter.atTop (nhds p) := by
    filter_upwards [ae_all_iff.mpr hsubseq_m] with ω hω
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hω m)
    exact ⟨K, fun k hk ↦ by rw [Real.dist_eq]; exact (hK k hk).trans hm⟩
  filter_upwards [hsubseq] with ω hω
  have hdiff_bound : ∀ {m n : ℕ}, 1 ≤ m → m ≤ n →
      |V n ω - V m ω| ≤ ((n : ℝ) ^ 2 - (m : ℝ) ^ 2) / (n : ℝ) ^ 2 := by
    intro m n hm hmn
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    let S (r : ℕ) : ℝ := ∑ i ∈ Finset.range r, ∑ j ∈ Finset.range r, K (ω i) (ω j)
    have hSm_nn : 0 ≤ S m :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ (hK_bounds (ω i) (ω j)).1
    have hSm_le : S m ≤ (m : ℝ) ^ 2 :=
      (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        (hK_bounds (ω i) (ω j)).2).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul]; ring)
    have hSdiff_nn : 0 ≤ S n - S m := sub_nonneg.mpr <|
      (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn)
        fun j _ _ ↦ (hK_bounds (ω i) (ω j)).1).trans <|
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn)
        fun i _ _ ↦ Finset.sum_nonneg fun j _ ↦ (hK_bounds (ω i) (ω j)).1
    have hSdiff_le : S n - S m ≤ (n : ℝ) ^ 2 - (m : ℝ) ^ 2 := by
      let A : Finset (ℕ × ℕ) := Finset.range n ×ˢ Finset.range n
      let B : Finset (ℕ × ℕ) := Finset.range m ×ˢ Finset.range m
      have hBA : B ⊆ A := Finset.product_subset_product (Finset.range_mono hmn)
        (Finset.range_mono hmn)
      have hSn_eq : S n = ∑ q ∈ A, K (ω q.1) (ω q.2) := by
        dsimp only [S, A]; rw [Finset.sum_product]
      have hSm_eq : S m = ∑ q ∈ B, K (ω q.1) (ω q.2) := by
        dsimp only [S, B]; rw [Finset.sum_product]
      rw [hSn_eq, hSm_eq, ← Finset.sum_sdiff hBA, add_sub_cancel_right]
      calc
        ∑ q ∈ A \ B, K (ω q.1) (ω q.2)
            ≤ ∑ _q ∈ A \ B, (1 : ℝ) := Finset.sum_le_sum fun q _ ↦ (hK_bounds (ω q.1) (ω q.2)).2
        _ = (A.card : ℝ) - (B.card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one,
                Finset.card_sdiff_of_subset hBA, Nat.cast_sub (Finset.card_le_card hBA)]
        _ = (n : ℝ) ^ 2 - (m : ℝ) ^ 2 := by simp [A, B, Finset.card_product, sq]
    let a : ℝ := (S n - S m) / (n : ℝ) ^ 2
    let b : ℝ := (S m / (m : ℝ) ^ 2) * (((n : ℝ) ^ 2 - (m : ℝ) ^ 2) / (n : ℝ) ^ 2)
    let Bbound : ℝ := ((n : ℝ) ^ 2 - (m : ℝ) ^ 2) / (n : ℝ) ^ 2
    have hV_diff : V n ω - V m ω = a - b := by
      dsimp only [V, S, a, b]; field_simp [hm_pos.ne', hn_pos.ne']; ring
    have ha0 : 0 ≤ a := div_nonneg hSdiff_nn (by positivity)
    have haB : a ≤ Bbound := div_le_div_of_nonneg_right hSdiff_le (by positivity)
    have hB0 : 0 ≤ Bbound :=
      div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hm_pos.le (by exact_mod_cast hmn) 2))
        (by positivity)
    have hb0 : 0 ≤ b := mul_nonneg (div_nonneg hSm_nn (by positivity)) hB0
    have hbB : b ≤ Bbound :=
      (mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hSm_le) hB0).trans_eq
        (one_mul _)
    rw [hV_diff, abs_le]; exact ⟨by linarith, by linarith⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hω (ε / 2) (half_pos hε)
  obtain ⟨M₀, hM₀⟩ := exists_nat_one_div_lt (by positivity : (0 : ℝ) < ε / 16)
  let N₀ : ℕ := max (K₀ + 1) (M₀ + 1) ^ 2
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n :=
    le_trans (Nat.one_le_pow 2 (max (K₀ + 1) (M₀ + 1)) (lt_of_lt_of_le (Nat.succ_pos _)
      (le_max_left _ _))) hn
  let s : ℕ := Nat.sqrt n
  have hs1 : 1 ≤ s := Nat.le_sqrt.mpr (by simpa using hn1)
  have hs_le_n : s ^ 2 ≤ n := by rw [sq]; exact Nat.sqrt_le n
  have hn_lt_succ : n < (s + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt n
  have hs_ge_max : max (K₀ + 1) (M₀ + 1) ≤ s := Nat.le_sqrt.mpr (by rw [← sq]; exact hn)
  have h1 : |V (s ^ 2) ω - p| < ε / 2 := by
    have hsucc : (s - 1 + 1) ^ 2 = s ^ 2 := by rw [Nat.sub_add_cancel hs1]
    have hd := hK₀ (s - 1) (by have : K₀ + 1 ≤ s := le_trans (le_max_left _ _) hs_ge_max; omega)
    rwa [hsucc, Real.dist_eq] at hd
  have h2 : |V n ω - V (s ^ 2) ω| ≤ 8 / (s : ℝ) := by
    have hdiff := hdiff_bound (m := s ^ 2) (n := n) (one_le_pow₀ hs1) hs_le_n
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
    have hdiff_nat : n - s ^ 2 ≤ 2 * s + 1 := by
      have : (s + 1) ^ 2 = s ^ 2 + 2 * s + 1 := by ring
      omega
    have hdiff_real : (n : ℝ) - ((s ^ 2 : ℕ) : ℝ) ≤ 4 * (s : ℝ) := by
      have h1' : ((n - s ^ 2 : ℕ) : ℝ) ≤ ((2 * s + 1 : ℕ) : ℝ) := by exact_mod_cast hdiff_nat
      rw [Nat.cast_sub hs_le_n] at h1'
      push_cast at h1' ⊢
      have hs1_r : (1 : ℝ) ≤ s := by exact_mod_cast hs1
      linarith
    have hsum_real : (n : ℝ) + ((s ^ 2 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      have hle : ((s ^ 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hs_le_n
      linarith
    have hprod_le : (n : ℝ) ^ 2 - ((s ^ 2 : ℕ) : ℝ) ^ 2 ≤ 8 * (s : ℝ) * (n : ℝ) := by
      have hfac : (n : ℝ) ^ 2 - ((s ^ 2 : ℕ) : ℝ) ^ 2 =
          ((n : ℝ) - ((s ^ 2 : ℕ) : ℝ)) * ((n : ℝ) + ((s ^ 2 : ℕ) : ℝ)) := by ring
      rw [hfac]
      exact (mul_le_mul hdiff_real hsum_real (by positivity) (by positivity)).trans_eq (by ring)
    have hs2_le : (s : ℝ) ^ 2 ≤ n := by exact_mod_cast hs_le_n
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    calc
      |V n ω - V (s ^ 2) ω|
          ≤ ((n : ℝ) ^ 2 - ((s ^ 2 : ℕ) : ℝ) ^ 2) / (n : ℝ) ^ 2 := hdiff
      _ ≤ (8 * (s : ℝ) * (n : ℝ)) / (n : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right hprod_le (by positivity)
      _ = 8 * (s : ℝ) / (n : ℝ) := by field_simp [hn_pos.ne']
      _ ≤ 8 * (s : ℝ) / (s : ℝ) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hs2_le
      _ = 8 / (s : ℝ) := by field_simp [hs_pos.ne']
  have h8_lt : 8 / (s : ℝ) < ε / 2 := by
    have hM_le : (M₀ : ℝ) + 1 ≤ s := by
      exact_mod_cast le_trans (le_max_right (K₀ + 1) (M₀ + 1)) hs_ge_max
    have hinv : 1 / (s : ℝ) ≤ 1 / ((M₀ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hM_le
    calc
      8 / (s : ℝ) = 8 * (1 / (s : ℝ)) := by ring
      _ ≤ 8 * (1 / ((M₀ : ℝ) + 1)) := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ < 8 * (ε / 16) := mul_lt_mul_of_pos_left hM₀ (by positivity)
      _ = ε / 2 := by ring
  change |V n ω - p| < ε
  exact (abs_sub_le (V n ω) (V (s ^ 2) ω) p).trans_lt (by linarith)

private lemma card_filter_image_product {α : Type*} [DecidableEq α]
    (s : Finset ℕ) (ω : ℕ → α) (hω : Function.Injective ω)
    (R : α × α → Prop) [DecidablePred R] :
    (((s.image ω ×ˢ s.image ω).filter R).card : ℝ) =
      ∑ i ∈ s, ∑ j ∈ s, if R (ω i, ω j) then (1 : ℝ) else 0 := by
  classical
  let f : ℕ × ℕ → α × α := fun p ↦ (ω p.1, ω p.2)
  have hf_inj : Function.Injective f := hω.prodMap hω
  have hset : (s.image ω ×ˢ s.image ω).filter R =
      ((s ×ˢ s).filter (fun p : ℕ × ℕ ↦ R (ω p.1, ω p.2))).image f := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.exists, f]
    constructor
    · rintro ⟨⟨⟨i, hi, hi_eq⟩, ⟨j, hj, hj_eq⟩⟩, hR⟩
      exact ⟨i, j, ⟨⟨hi, hj⟩, by rwa [hi_eq, hj_eq]⟩, Prod.ext hi_eq hj_eq⟩
    · rintro ⟨i, j, ⟨⟨hi, hj⟩, hR⟩, hij_eq⟩
      exact ⟨⟨⟨i, hi, congrArg Prod.fst hij_eq⟩, ⟨j, hj, congrArg Prod.snd hij_eq⟩⟩,
        by rwa [← hij_eq]⟩
  rw [hset, Finset.card_image_of_injective _ hf_inj, Finset.card_filter, Nat.cast_sum,
    Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

/-- Strong law of large numbers for the normalized neighbor count of i.i.d. samples from
`sharpSphereMeasure d` (`d ≥ 2`): for every `ε : ℝ`,
`neighborCount ((Finset.range n).image ω) ε / n ^ 2 → neighborMeasure (sharpSphereMeasure d) ε`
almost surely. -/
theorem ae_tendsto_neighborCount_div_sq {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ sharpSphereMeasure d),
      Filter.Tendsto
        (fun n : ℕ ↦ (neighborCount ((Finset.range n).image ω) ε : ℝ) / (n : ℝ) ^ 2)
        Filter.atTop (nhds (neighborMeasure (sharpSphereMeasure d) ε)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ := sharpSphereMeasure d
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_sharpSphereMeasure hd
  let S : Set (E × E) := {q | dist q.1 q.2 ≤ ε}
  have hS : MeasurableSet S := (isClosed_le continuous_dist continuous_const).measurableSet
  let K : E → E → ℝ := fun x y ↦ S.indicator (fun _ ↦ (1 : ℝ)) (x, y)
  have hK_meas : Measurable (Function.uncurry K) := measurable_const.indicator hS
  have hK_bounds : ∀ x y, K x y ∈ Set.Icc (0 : ℝ) 1 := fun x y ↦ by
    dsimp only [K]; by_cases h : (x, y) ∈ S <;> simp [h]
  have hp_eq : ∫ q, K q.1 q.2 ∂(μ.prod μ) = neighborMeasure μ ε := by
    change ∫ q, S.indicator 1 q ∂(μ.prod μ) = _
    rw [integral_indicator_one hS, ← neighborMeasure_def]
  have hu := ae_tendsto_uStat_symm μ K hK_meas hK_bounds
  rw [hp_eq] at hu
  filter_upwards [hu, ae_pairwise_distinct_infinitePi_sharpSphereMeasure hd] with ω hω_u hω_dist
  have hω_inj : Function.Injective ω := fun i j hij ↦ by
    by_contra hne; exact hω_dist i j hne hij
  have heq : (fun n : ℕ ↦ (neighborCount ((Finset.range n).image ω) ε : ℝ) / (n : ℝ) ^ 2) =
      fun n : ℕ ↦ (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, K (ω i) (ω j)) / (n : ℝ) ^ 2 := by
    classical
    ext n; congr 1; rw [neighborCount_eq_card]
    convert card_filter_image_product (Finset.range n) ω hω_inj
      (fun q : E × E ↦ dist q.1 q.2 ≤ ε) using 4 with i _ j _
    simp [K, S, Set.indicator_apply]
  rw [heq]; exact hω_u

/-- Strong law of large numbers for the normalized antipode count of i.i.d. samples from
`sharpSphereMeasure d` (`d ≥ 2`): for every `ε : ℝ`,
`antipodeCount ((Finset.range n).image ω) ε / n ^ 2 → antipodeMeasure (sharpSphereMeasure d) ε`
almost surely. -/
theorem ae_tendsto_antipodeCount_div_sq {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ sharpSphereMeasure d),
      Filter.Tendsto
        (fun n : ℕ ↦ (antipodeCount ((Finset.range n).image ω) ε : ℝ) / (n : ℝ) ^ 2)
        Filter.atTop (nhds (antipodeMeasure (sharpSphereMeasure d) ε)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ := sharpSphereMeasure d
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_sharpSphereMeasure hd
  let S : Set (E × E) := {q | 1 - ε ≤ dist q.1 q.2}
  have hS : MeasurableSet S := (isClosed_le continuous_const continuous_dist).measurableSet
  let K : E → E → ℝ := fun x y ↦ S.indicator (fun _ ↦ (1 : ℝ)) (x, y)
  have hK_meas : Measurable (Function.uncurry K) := measurable_const.indicator hS
  have hK_bounds : ∀ x y, K x y ∈ Set.Icc (0 : ℝ) 1 := fun x y ↦ by
    dsimp only [K]; by_cases h : (x, y) ∈ S <;> simp [h]
  have hp_eq : ∫ q, K q.1 q.2 ∂(μ.prod μ) = antipodeMeasure μ ε := by
    change ∫ q, S.indicator 1 q ∂(μ.prod μ) = _
    rw [integral_indicator_one hS, ← antipodeMeasure_def]
  have hu := ae_tendsto_uStat_symm μ K hK_meas hK_bounds
  rw [hp_eq] at hu
  filter_upwards [hu, ae_pairwise_distinct_infinitePi_sharpSphereMeasure hd] with ω hω_u hω_dist
  have hω_inj : Function.Injective ω := fun i j hij ↦ by
    by_contra hne; exact hω_dist i j hne hij
  have heq : (fun n : ℕ ↦ (antipodeCount ((Finset.range n).image ω) ε : ℝ) / (n : ℝ) ^ 2) =
      fun n : ℕ ↦ (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, K (ω i) (ω j)) / (n : ℝ) ^ 2 := by
    classical
    ext n; congr 1; rw [antipodeCount_eq_card]
    convert card_filter_image_product (Finset.range n) ω hω_inj
      (fun q : E × E ↦ 1 - ε ≤ dist q.1 q.2) using 4 with i _ j _
    simp [K, S, Set.indicator_apply]
  rw [heq]; exact hω_u

private lemma ae_mem_support_infinitePi {α : Type*} [TopologicalSpace α]
    [SecondCountableTopology α] [MeasurableSpace α] [OpensMeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ μ), ∀ i : ℕ, ω i ∈ μ.support := by
  let P := Measure.infinitePi fun _ : ℕ ↦ μ
  rw [ae_all_iff]
  intro i
  have hnull : P {ω : ℕ → α | ω i ∉ μ.support} = 0 := by
    have hpre : {ω : ℕ → α | ω i ∉ μ.support} = (fun ω ↦ ω i) ⁻¹' (μ.support)ᶜ := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply i)
      Measure.isClosed_support.isOpen_compl.measurableSet, Measure.infinitePi_map_eval]
    exact Measure.measure_compl_support
  rw [ae_iff]
  simpa using hnull

/-- Finite point-set optimality in dimension `d ≥ 2`: there exist constants `c₁, c₂ > 0`
depending only on `d` such that for every `0 < ε < 1`, there is a nonempty finite subset `P` of
`EuclideanSpace ℝ (Fin d)` with `diam P ≤ 1`, `0 < antipodeCount P ε`,
`neighborCount P ε ≤ c₂ * ε ^ (d - 1) * P.card ^ 2`, and
`c₁ * ε ^ (((d : ℝ) - 1) / 2) * P.card ^ 2 ≤ antipodeCount P ε`. -/
theorem exists_finset_sharp_antipode_neighbor {d : ℕ} (hd : 2 ≤ d) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      ∃ P : Finset (EuclideanSpace ℝ (Fin d)),
        P.Nonempty ∧ Metric.diam (P : Set (EuclideanSpace ℝ (Fin d))) ≤ 1 ∧
        0 < antipodeCount P ε ∧
        (neighborCount P ε : ℝ) ≤ c₂ * ε ^ (d - 1) * (P.card : ℝ) ^ 2 ∧
        c₁ * ε ^ (((d : ℝ) - 1) / 2) * (P.card : ℝ) ^ 2 ≤ (antipodeCount P ε : ℝ) := by
  obtain ⟨a₁, ha₁, _, _, hA⟩ := sharpSphereMeasure_antipode_asymptotics hd
  obtain ⟨_, _, b₂, hb₂, hN⟩ := sharpSphereMeasure_neighbor_asymptotics hd
  refine ⟨a₁ / 2, by positivity, 2 * b₂, by positivity, ?_⟩
  intro ε hε0 hε1
  let μ := sharpSphereMeasure d
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_sharpSphereMeasure hd
  let Pμ := Measure.infinitePi fun _ : ℕ ↦ μ
  have hae : ∀ᵐ ω ∂Pμ,
      (∀ i j : ℕ, i ≠ j → ω i ≠ ω j) ∧
      (∀ i : ℕ, ω i ∈ μ.support) ∧
      Filter.Tendsto
        (fun n : ℕ ↦ (neighborCount ((Finset.range n).image ω) ε : ℝ) / (n : ℝ) ^ 2)
        Filter.atTop (nhds (neighborMeasure μ ε)) ∧
      Filter.Tendsto
        (fun n : ℕ ↦ (antipodeCount ((Finset.range n).image ω) ε : ℝ) / (n : ℝ) ^ 2)
        Filter.atTop (nhds (antipodeMeasure μ ε)) := by
    filter_upwards [ae_pairwise_distinct_infinitePi_sharpSphereMeasure hd,
      ae_mem_support_infinitePi μ,
      ae_tendsto_neighborCount_div_sq hd ε,
      ae_tendsto_antipodeCount_div_sq hd ε] with ω h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨ω, hω_dist, hω_supp, hω_N, hω_A⟩ := hae.exists
  have hN_lt : neighborMeasure μ ε < 2 * b₂ * ε ^ (d - 1) := by
    have hb_pos : 0 < b₂ * ε ^ (d - 1) := mul_pos hb₂ (pow_pos hε0 _)
    linarith [(hN hε0 hε1).2]
  have hA_gt : (a₁ / 2) * ε ^ (((d : ℝ) - 1) / 2) < antipodeMeasure μ ε := by
    have ha_pos : 0 < a₁ * ε ^ (((d : ℝ) - 1) / 2) := mul_pos ha₁ (Real.rpow_pos_of_pos hε0 _)
    linarith [(hA hε0 hε1).1]
  have hev_N := hω_N.eventually (gt_mem_nhds hN_lt)
  have hev_A := hω_A.eventually (lt_mem_nhds hA_gt)
  have hev_1 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ n := Filter.eventually_ge_atTop 1
  obtain ⟨n, ⟨hn1, hnN⟩, hnA⟩ := ((hev_1.and hev_N).and hev_A).exists
  have hω_inj : Function.Injective ω := fun i j hij ↦ by
    by_contra hne; exact hω_dist i j hne hij
  let P : Finset (EuclideanSpace ℝ (Fin d)) := (Finset.range n).image ω
  have hcard : P.card = n := by
    dsimp only [P]; rw [Finset.card_image_of_injective _ hω_inj, Finset.card_range]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hP_ne : P.Nonempty := by rw [← Finset.card_pos, hcard]; exact hn1
  have hP_diam : Metric.diam (P : Set (EuclideanSpace ℝ (Fin d))) ≤ 1 := by
    have hsub : (P : Set (EuclideanSpace ℝ (Fin d))) ⊆ μ.support := by
      intro x hx
      simp only [P, Finset.coe_image, Set.mem_image] at hx
      rcases hx with ⟨i, _, rfl⟩; exact hω_supp i
    calc
      Metric.diam (P : Set (EuclideanSpace ℝ (Fin d))) ≤ Metric.diam μ.support :=
        Metric.diam_mono hsub (isCompact_support_sharpSphereMeasure d).isBounded
      _ = 1 := diam_support_sharpSphereMeasure hd
  have hN_bound : (neighborCount P ε : ℝ) ≤ 2 * b₂ * ε ^ (d - 1) * (P.card : ℝ) ^ 2 := by
    rw [hcard]; exact ((div_lt_iff₀ (by positivity)).mp hnN).le
  have hA_bound : (a₁ / 2) * ε ^ (((d : ℝ) - 1) / 2) * (P.card : ℝ) ^ 2 ≤
      (antipodeCount P ε : ℝ) := by
    rw [hcard]; exact ((lt_div_iff₀ (by positivity)).mp hnA).le
  have hA_pos : 0 < antipodeCount P ε := by
    have hpos_r : 0 < (a₁ / 2) * ε ^ (((d : ℝ) - 1) / 2) * (P.card : ℝ) ^ 2 := by
      rw [hcard]; positivity [Real.rpow_pos_of_pos hε0 (((d : ℝ) - 1) / 2)]
    exact_mod_cast (hpos_r.trans_le hA_bound)
  exact ⟨P, hP_ne, hP_diam, hA_pos, hN_bound, hA_bound⟩

end UStatSLLN

end Papers.arxiv_2610_14037
