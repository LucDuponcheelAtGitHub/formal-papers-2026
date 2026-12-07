module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew F. Dixon, "Calibrating Semantic
   Uncertainty from Observable Language-Model Probabilities", arXiv:2607.17447 (v2),
   https://arxiv.org/abs/2607.17447v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StatisticalMechanics.DobrushinRetraction
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_2607_17447.LogRatioGeometry
public import Papers.arxiv_2607_17447.Setup

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Total-Variation Bridge and Lexical Presentation Stability

This module formalizes the probability-scaled total-variation supremum characterization, simplex
total-variation equivalence, and presentation stability theorems of Matthew F. Dixon, *Calibrating
Semantic Uncertainty from Observable Language-Model Probabilities* (`arXiv:2607.17447v2`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_17447.probTvDist_eq_sSup`: supremum-over-events characterization of
  `ProbabilityTheory.probTvDist`.
* `Papers.arxiv_2607_17447.simplexMeasure`, `simplexMeasure_def`,
  `isProbabilityMeasure_simplexMeasure`, `simplexMeasure_real_apply`,
  `simplexMeasure_real_apply_of_nonneg`, `Papers.arxiv_2607_17447.simplexTVDist`,
  `simplexTVDist_def`, `simplexTVDist_nonneg`, `simplexTVDist_comm`, `simplexTVDist_eq_probTvDist`:
  discrete measure associated with a simplex vector and equivalence between $\frac{1}{2}\|\cdot\|_1$
  (`EuclideanSpace.l1Norm`) and `ProbabilityTheory.probTvDist` on `Optimization.stdSimplex`.
* `Papers.arxiv_2607_17447.stability_semantic_coarsening_measure`,
  `Papers.arxiv_2607_17447.stability_semantic_coarsening`,
  `Papers.arxiv_2607_17447.stability_after_calibration`: total-variation stability of normalized
  lexical compositions under continuation-law perturbations and Lipschitz calibration maps.

## Source correspondence

Correspondence with `arXiv:2607.17447v2` (`main.tex`):
* Section 4.2 (Supremum definition of total variation): `probTvDist_eq_sSup`, `simplexTVDist`,
  `simplexTVDist_eq_probTvDist`.
* `thm:perturb` — `stability_semantic_coarsening`, `stability_semantic_coarsening_measure`.
* `cor:calibrated-perturbation` — `stability_after_calibration`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace Papers.arxiv_2607_17447

/-! ### Total variation bridge and simplex total variation distance -/

/-- Supremum characterization of `ProbabilityTheory.probTvDist` for probability measures:
$d_{\mathrm{TV}}(\mu, \nu) = \sup_{A} |\mu(A) - \nu(A)|$ over measurable sets $A$. -/
theorem probTvDist_eq_sSup {𝓧 : Type*} [MeasurableSpace 𝓧]
    (μ ν : Measure 𝓧) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ProbabilityTheory.probTvDist μ ν =
      sSup { d : ℝ | ∃ A : Set 𝓧, MeasurableSet A ∧ d = |μ.real A - ν.real A| } := by
  let S : Set ℝ := { d : ℝ | ∃ A : Set 𝓧, MeasurableSet A ∧ d = |μ.real A - ν.real A| }
  have h0 : (0 : ℝ) ∈ S := ⟨∅, MeasurableSet.empty, by simp⟩
  have hbdd : BddAbove S := ⟨ProbabilityTheory.probTvDist μ ν, by
    rintro d ⟨A, hA, rfl⟩
    exact ProbabilityTheory.abs_measureReal_sub_le_probTvDist μ ν hA⟩
  apply le_antisymm
  · rw [ProbabilityTheory.probTvDist_eq_iSup_abs_measureReal_sub]
    refine ciSup_le fun A ↦ ?_
    by_cases hA : MeasurableSet A
    · simpa [ciSup_pos hA] using le_csSup hbdd ⟨A, hA, rfl⟩
    · simpa [hA] using le_csSup hbdd h0
  · refine csSup_le ⟨0, h0⟩ ?_
    rintro d ⟨A, hA, rfl⟩
    exact ProbabilityTheory.abs_measureReal_sub_le_probTvDist μ ν hA

/-- Finite discrete measure on `𝒳` associated with a vector `p : EuclideanSpace ℝ 𝒳`. -/
def simplexMeasure {𝒳 : Type*} [MeasurableSpace 𝒳]
    (p : EuclideanSpace ℝ 𝒳) : Measure 𝒳 :=
  Measure.sum (fun x : 𝒳 ↦ ENNReal.ofReal (p x) • Measure.dirac x)

/-- Defining equation of `simplexMeasure`. -/
theorem simplexMeasure_def {𝒳 : Type*} [MeasurableSpace 𝒳]
    (p : EuclideanSpace ℝ 𝒳) :
    simplexMeasure p = Measure.sum (fun x : 𝒳 ↦ ENNReal.ofReal (p x) • Measure.dirac x) := by
  rfl

/-- For any vector `p` in `Optimization.stdSimplex 𝒳`, `simplexMeasure p` is a probability
measure. -/
theorem isProbabilityMeasure_simplexMeasure {𝒳 : Type*} [Fintype 𝒳] [MeasurableSpace 𝒳]
    {p : EuclideanSpace ℝ 𝒳} (hp : p ∈ Optimization.stdSimplex 𝒳) :
    IsProbabilityMeasure (simplexMeasure p) := by
  rw [Optimization.mem_stdSimplex_iff] at hp
  refine ⟨?_⟩
  rw [simplexMeasure_def, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hp.1 x, hp.2, ENNReal.ofReal_one]

/-- Real-valued measure of a subset `A` under `simplexMeasure p`. -/
theorem simplexMeasure_real_apply {𝒳 : Type*} [Fintype 𝒳] [MeasurableSpace 𝒳]
    [DiscreteMeasurableSpace 𝒳] (p : EuclideanSpace ℝ 𝒳) (A : Set 𝒳) :
    (simplexMeasure p).real A = ∑ x : 𝒳, A.indicator (fun x ↦ max (p x) 0) x := by
  rw [measureReal_def, simplexMeasure_def, Measure.sum_apply _ MeasurableSet.of_discrete,
    tsum_fintype]
  simp_rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete]
  rw [ENNReal.toReal_sum (fun x _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (by by_cases hx : x ∈ A <;> simp [hx]))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ A
  · simp [hx, ENNReal.toReal_ofReal']
  · simp [hx]

/-- Real-valued measure of a subset `A` under `simplexMeasure p` when `p` has nonnegative
coordinates. -/
theorem simplexMeasure_real_apply_of_nonneg {𝒳 : Type*} [Fintype 𝒳] [MeasurableSpace 𝒳]
    [DiscreteMeasurableSpace 𝒳] {p : EuclideanSpace ℝ 𝒳} (hp : ∀ x, 0 ≤ p x) (A : Set 𝒳) :
    (simplexMeasure p).real A = ∑ x : 𝒳, A.indicator p x := by
  rw [simplexMeasure_real_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ A
  · simp [hx, max_eq_left (hp x)]
  · simp [hx]

/-- Total variation distance on the simplex, defined as $\frac{1}{2} \|p - q\|_1$. -/
def simplexTVDist {𝒳 : Type*} [Fintype 𝒳] (p q : EuclideanSpace ℝ 𝒳) : ℝ :=
  (1 / 2 : ℝ) * EuclideanSpace.l1Norm (p - q)

/-- Defining equation of `simplexTVDist`. -/
theorem simplexTVDist_def {𝒳 : Type*} [Fintype 𝒳] (p q : EuclideanSpace ℝ 𝒳) :
    simplexTVDist p q = (1 / 2 : ℝ) * EuclideanSpace.l1Norm (p - q) := by
  rfl

/-- `simplexTVDist` is nonnegative. -/
theorem simplexTVDist_nonneg {𝒳 : Type*} [Fintype 𝒳] (p q : EuclideanSpace ℝ 𝒳) :
    0 ≤ simplexTVDist p q := by
  rw [simplexTVDist_def]
  exact mul_nonneg (by norm_num) (EuclideanSpace.l1Norm_nonneg (p - q))

/-- Symmetry of `simplexTVDist`. -/
theorem simplexTVDist_comm {𝒳 : Type*} [Fintype 𝒳] (p q : EuclideanSpace ℝ 𝒳) :
    simplexTVDist p q = simplexTVDist q p := by
  rw [simplexTVDist_def, simplexTVDist_def, ← EuclideanSpace.l1Norm_neg (p - q), neg_sub]

/-- Equivalence between `simplexTVDist p q` and
`ProbabilityTheory.probTvDist (simplexMeasure p) (simplexMeasure q)` for probability vectors
`p, q ∈ Optimization.stdSimplex 𝒳` on a discrete finite state space. -/
theorem simplexTVDist_eq_probTvDist {𝒳 : Type*} [Fintype 𝒳] [MeasurableSpace 𝒳]
    [DiscreteMeasurableSpace 𝒳] {p q : EuclideanSpace ℝ 𝒳}
    (hp : p ∈ Optimization.stdSimplex 𝒳) (hq : q ∈ Optimization.stdSimplex 𝒳) :
    simplexTVDist p q = ProbabilityTheory.probTvDist (simplexMeasure p) (simplexMeasure q) := by
  have hp_prob : IsProbabilityMeasure (simplexMeasure p) := isProbabilityMeasure_simplexMeasure hp
  have hq_prob : IsProbabilityMeasure (simplexMeasure q) := isProbabilityMeasure_simplexMeasure hq
  rw [Optimization.mem_stdSimplex_iff] at hp hq
  have hdiff_apply (A : Set 𝒳) :
      (simplexMeasure p).real A - (simplexMeasure q).real A =
        ∑ x : 𝒳, A.indicator (fun x ↦ p x - q x) x := by
    rw [simplexMeasure_real_apply_of_nonneg hp.1 A, simplexMeasure_real_apply_of_nonneg hq.1 A,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ A <;> simp [hx]
  have hsum_zero : ∑ x : 𝒳, (p x - q x) = 0 := by
    rw [Finset.sum_sub_distrib, hp.2, hq.2, sub_self]
  apply le_antisymm
  · let A : Set 𝒳 := {x : 𝒳 | q x ≤ p x}
    have hpt (x : 𝒳) :
        2 * A.indicator (fun y ↦ p y - q y) x - (p x - q x) = |p x - q x| := by
      by_cases hx : x ∈ A
      · have hle : q x ≤ p x := hx
        rw [Set.indicator_of_mem hx, abs_of_nonneg (sub_nonneg.mpr hle)]
        ring
      · have hlt : p x < q x := not_le.mp hx
        rw [Set.indicator_of_notMem hx, abs_of_neg (sub_neg.mpr hlt)]
        ring
    have hl1 : EuclideanSpace.l1Norm (p - q) =
        2 * ((simplexMeasure p).real A - (simplexMeasure q).real A) := by
      rw [EuclideanSpace.l1Norm_def]
      calc
        ∑ x : 𝒳, |(p - q) x| =
            ∑ x : 𝒳, (2 * A.indicator (fun y ↦ p y - q y) x - (p x - q x)) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [PiLp.sub_apply, hpt x]
        _ = 2 * (∑ x : 𝒳, A.indicator (fun y ↦ p y - q y) x) - ∑ x : 𝒳, (p x - q x) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        _ = 2 * ((simplexMeasure p).real A - (simplexMeasure q).real A) := by
          rw [hdiff_apply A, hsum_zero, sub_zero]
    have hnonneg : 0 ≤ (simplexMeasure p).real A - (simplexMeasure q).real A := by
      have hl1_nonneg : 0 ≤ EuclideanSpace.l1Norm (p - q) := EuclideanSpace.l1Norm_nonneg (p - q)
      linarith
    rw [simplexTVDist_def, hl1, ← mul_assoc, one_div_mul_cancel (by norm_num), one_mul,
      ← abs_of_nonneg hnonneg]
    exact ProbabilityTheory.abs_measureReal_sub_le_probTvDist (simplexMeasure p) (simplexMeasure q)
      MeasurableSet.of_discrete
  · rw [probTvDist_eq_sSup]
    refine csSup_le ⟨0, ∅, MeasurableSet.empty, by simp⟩ ?_
    rintro d ⟨A, _, rfl⟩
    have hset_le (B : Set 𝒳) :
        |(simplexMeasure p).real B - (simplexMeasure q).real B| ≤
          ∑ x : 𝒳, B.indicator (fun x ↦ |p x - q x|) x := by
      rw [hdiff_apply B]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
      by_cases hx : x ∈ B <;> simp [hx]
    have h1 := hset_le A
    have h2 : |(simplexMeasure p).real A - (simplexMeasure q).real A| ≤
        ∑ x : 𝒳, Aᶜ.indicator (fun x ↦ |p x - q x|) x := by
      have hcomp :
          (simplexMeasure p).real Aᶜ - (simplexMeasure q).real Aᶜ =
            -((simplexMeasure p).real A - (simplexMeasure q).real A) := by
        rw [measureReal_compl MeasurableSet.of_discrete,
          measureReal_compl MeasurableSet.of_discrete]
        simp only [measureReal_def, measure_univ, ENNReal.toReal_one]
        ring
      have h2' := hset_le Aᶜ
      rwa [hcomp, abs_neg] at h2'
    have hadd :
        2 * |(simplexMeasure p).real A - (simplexMeasure q).real A| ≤
          EuclideanSpace.l1Norm (p - q) := by
      rw [EuclideanSpace.l1Norm_def]
      calc
        2 * |(simplexMeasure p).real A - (simplexMeasure q).real A| ≤
            (∑ x : 𝒳, A.indicator (fun x ↦ |p x - q x|) x) +
              ∑ x : 𝒳, Aᶜ.indicator (fun x ↦ |p x - q x|) x := by linarith
        _ = ∑ x : 𝒳, |(p - q) x| := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp [PiLp.sub_apply]
    rw [simplexTVDist_def]
    linarith

/-! ### Stability of semantic coarsening and calibrated posteriors under perturbation -/

private lemma measurableSet_image_some {𝒳 : Type*} [MeasurableSpace 𝒳]
    [DiscreteMeasurableSpace 𝒳] (S : Set 𝒳) :
    MeasurableSet (some '' S : Set (Option 𝒳)) :=
  Option.measurableEmbedding_some.measurableSet_image.mpr MeasurableSet.of_discrete

private lemma lexicalComposition_mem_stdSimplex_of_pos {𝒞 ℛ 𝒳 : Type*}
    [MeasurableSpace 𝒞] [MeasurableSpace ℛ] [Fintype 𝒳]
    (Q : Kernel 𝒞 ℛ) (φ : ℛ → Option 𝒳) {c : 𝒞} (hpos : 0 < expressedMass Q φ c) :
    lexicalComposition Q φ c ∈ Optimization.stdSimplex 𝒳 := by
  rw [Optimization.mem_stdSimplex_iff]
  exact ⟨lexicalComposition_nonneg Q φ c,
    sum_lexicalComposition Q φ ((mem_posExpressedDomain_iff Q φ c).mpr hpos)⟩

private lemma semanticPushforward_real_image_some {𝒞 ℛ 𝒳 : Type*}
    [MeasurableSpace 𝒞] [MeasurableSpace ℛ] [Fintype 𝒳] [MeasurableSpace 𝒳]
    [DiscreteMeasurableSpace 𝒳]
    (Q : Kernel 𝒞 ℛ) [IsMarkovKernel Q] (φ : ℛ → Option 𝒳) (hφ : Measurable φ)
    (c : 𝒞) (S : Set 𝒳) :
    (semanticPushforward Q φ hφ c).real (some '' S) =
      ∑ x : 𝒳, S.indicator (stateMass Q φ c) x := by
  classical
  have hunion : (some '' S : Set (Option 𝒳)) =
      ⋃ x ∈ Finset.univ.filter (· ∈ S), ({some x} : Set (Option 𝒳)) := by
    ext y
    simp only [Set.mem_image, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ.filter (· ∈ S))
      (fun x : 𝒳 ↦ ({some x} : Set (Option 𝒳))) :=
    fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr (fun h ↦ hxy (Option.some.inj h))
  have hmeas : ∀ x ∈ Finset.univ.filter (· ∈ S),
      MeasurableSet ({some x} : Set (Option 𝒳)) := by
    intro x _
    simpa using Option.measurableEmbedding_some.measurableSet_image.mpr
      (MeasurableSet.of_discrete (s := ({x} : Set 𝒳)))
  rw [measureReal_def, hunion, measure_biUnion_finset hdisj hmeas,
    ENNReal.toReal_sum (fun x _ ↦ measure_ne_top _ _)]
  simp_rw [← stateMass_eq_semanticPushforward Q φ hφ c, Set.indicator_apply, ← Finset.sum_filter]

private lemma semanticPushforward_real_range_some {𝒞 ℛ 𝒳 : Type*}
    [MeasurableSpace 𝒞] [MeasurableSpace ℛ] [Fintype 𝒳] [MeasurableSpace 𝒳]
    [DiscreteMeasurableSpace 𝒳]
    (Q : Kernel 𝒞 ℛ) [IsMarkovKernel Q] (φ : ℛ → Option 𝒳) (hφ : Measurable φ) (c : 𝒞) :
    (semanticPushforward Q φ hφ c).real (Set.range some) = expressedMass Q φ c := by
  have h := semanticPushforward_real_image_some Q φ hφ c Set.univ
  simpa [expressedMass_def] using h

private lemma simplexMeasure_lexicalComposition_real_eq {𝒞 ℛ 𝒳 : Type*}
    [MeasurableSpace 𝒞] [MeasurableSpace ℛ] [Fintype 𝒳] [MeasurableSpace 𝒳]
    [DiscreteMeasurableSpace 𝒳]
    (Q : Kernel 𝒞 ℛ) [IsMarkovKernel Q] (φ : ℛ → Option 𝒳) (hφ : Measurable φ)
    (c : 𝒞) (S : Set 𝒳) :
    (simplexMeasure (lexicalComposition Q φ c)).real S =
      (semanticPushforward Q φ hφ c).real (some '' S) / expressedMass Q φ c := by
  rw [simplexMeasure_real_apply_of_nonneg (lexicalComposition_nonneg Q φ c) S,
     semanticPushforward_real_image_some Q φ hφ c S, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ S
  · simp [hx, lexicalComposition_apply]
  · simp [hx]

/-- Measure-level stability of semantic coarsening under continuation-law perturbations:
when the same measurable semantic map $\phi$ is used for $Q(\cdot \mid c)$ and $Q'(\cdot \mid c')$
and both expressed masses satisfy $M, M' \ge m_0 > 0$, the total variation distance between the
induced state measures is bounded by
$\min\{1, 2 d_{\mathrm{TV}}(Q(\cdot \mid c), Q'(\cdot \mid c')) / m_0\}$. -/
theorem stability_semantic_coarsening_measure {𝒞 𝒞' ℛ 𝒳 : Type*}
    [MeasurableSpace 𝒞] [MeasurableSpace 𝒞'] [MeasurableSpace ℛ]
    [Fintype 𝒳] [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳]
    (Q : Kernel 𝒞 ℛ) (Q' : Kernel 𝒞' ℛ) [IsMarkovKernel Q] [IsMarkovKernel Q']
    (φ : ℛ → Option 𝒳) (hφ : Measurable φ) (c : 𝒞) (c' : 𝒞')
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hM : m₀ ≤ expressedMass Q φ c)
    (hM' : m₀ ≤ expressedMass Q' φ c') :
    ProbabilityTheory.probTvDist (simplexMeasure (lexicalComposition Q φ c))
      (simplexMeasure (lexicalComposition Q' φ c')) ≤
      min 1 (2 * ProbabilityTheory.probTvDist (Q c) (Q' c') / m₀) := by
  have hM_pos : 0 < expressedMass Q φ c := hm₀.trans_le hM
  have hM'_pos : 0 < expressedMass Q' φ c' := hm₀.trans_le hM'
  have hp_prob : IsProbabilityMeasure (simplexMeasure (lexicalComposition Q φ c)) :=
    isProbabilityMeasure_simplexMeasure (lexicalComposition_mem_stdSimplex_of_pos Q φ hM_pos)
  have hp'_prob : IsProbabilityMeasure (simplexMeasure (lexicalComposition Q' φ c')) :=
    isProbabilityMeasure_simplexMeasure (lexicalComposition_mem_stdSimplex_of_pos Q' φ hM'_pos)
  refine le_min (ProbabilityTheory.probTvDist_le_one _ _) ?_
  rw [probTvDist_eq_sSup]
  refine csSup_le ⟨0, ∅, MeasurableSet.empty, by simp⟩ ?_
  rintro d ⟨S, _, rfl⟩
  set R := semanticPushforward Q φ hφ c
  set R' := semanticPushforward Q' φ hφ c'
  set M := expressedMass Q φ c
  set M' := expressedMass Q' φ c'
  set A : Set (Option 𝒳) := some '' S
  set E : Set (Option 𝒳) := Set.range some
  have hA_meas : MeasurableSet A := measurableSet_image_some S
  have hE_meas : MeasurableSet E := Option.measurableEmbedding_some.measurableSet_range
  have hR_le : |R.real A - R'.real A| ≤ ProbabilityTheory.probTvDist R R' :=
    ProbabilityTheory.abs_measureReal_sub_le_probTvDist R R' hA_meas
  have hM_eq : R.real E = M := semanticPushforward_real_range_some Q φ hφ c
  have hM'_eq : R'.real E = M' := semanticPushforward_real_range_some Q' φ hφ c'
  have hM_diff : |M' - M| ≤ ProbabilityTheory.probTvDist R R' := by
    rw [abs_sub_comm, ← hM_eq, ← hM'_eq]
    exact ProbabilityTheory.abs_measureReal_sub_le_probTvDist R R' hE_meas
  have hR'A_nonneg : 0 ≤ R'.real A := measureReal_nonneg
  have hR'A_le : R'.real A ≤ M' := by
    rw [← hM'_eq]
    exact measureReal_mono (Set.image_subset_range some S)
  rw [simplexMeasure_lexicalComposition_real_eq Q φ hφ c S,
    simplexMeasure_lexicalComposition_real_eq Q' φ hφ c' S]
  change |R.real A / M - R'.real A / M'| ≤ 2 * ProbabilityTheory.probTvDist (Q c) (Q' c') / m₀
  have hsplit : R.real A / M - R'.real A / M' =
      (R.real A - R'.real A) / M + R'.real A * (1 / M - 1 / M') := by
    field_simp [hM_pos.ne', hM'_pos.ne']
    ring
  have hinv : 1 / M - 1 / M' = (M' - M) / (M * M') := by
    field_simp [hM_pos.ne', hM'_pos.ne']
  have hpush : ProbabilityTheory.probTvDist R R' ≤ ProbabilityTheory.probTvDist (Q c) (Q' c') := by
    rw [show R = (Q c).map φ from semanticPushforward_apply Q φ hφ c,
      show R' = (Q' c').map φ from semanticPushforward_apply Q' φ hφ c']
    exact ProbabilityTheory.probTvDist_map_le hφ (Q c) (Q' c')
  calc
    |R.real A / M - R'.real A / M'| =
        |(R.real A - R'.real A) / M + R'.real A * (1 / M - 1 / M')| := by rw [hsplit]
    _ ≤ |(R.real A - R'.real A) / M| + |R'.real A * (1 / M - 1 / M')| := abs_add_le _ _
    _ = |R.real A - R'.real A| / M + R'.real A * (|M' - M| / (M * M')) := by
      rw [abs_div, abs_of_pos hM_pos, abs_mul, abs_of_nonneg hR'A_nonneg, hinv, abs_div,
        abs_of_pos (mul_pos hM_pos hM'_pos)]
    _ ≤ ProbabilityTheory.probTvDist R R' / M +
          M' * (ProbabilityTheory.probTvDist R R' / (M * M')) := by
      refine add_le_add (div_le_div_of_nonneg_right hR_le hM_pos.le) ?_
      exact mul_le_mul hR'A_le (div_le_div_of_nonneg_right hM_diff (mul_pos hM_pos hM'_pos).le)
        (div_nonneg (abs_nonneg _) (mul_pos hM_pos hM'_pos).le) hM'_pos.le
    _ = 2 * ProbabilityTheory.probTvDist R R' / M := by
      field_simp [hM_pos.ne', hM'_pos.ne']
      ring
    _ ≤ 2 * ProbabilityTheory.probTvDist R R' / m₀ :=
      div_le_div_of_nonneg_left
        (mul_nonneg (by norm_num) (ProbabilityTheory.probTvDist_nonneg R R')) hm₀ hM
    _ ≤ 2 * ProbabilityTheory.probTvDist (Q c) (Q' c') / m₀ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpush (by norm_num)) hm₀.le

/-- Stability of semantic coarsening under continuation-law perturbations:
when the same measurable semantic map $\phi$ is used for $Q(\cdot \mid c)$ and $Q'(\cdot \mid c')$
and both expressed masses satisfy $M, M' \ge m_0 > 0$,
$d_{\mathrm{TV}}(\boldsymbol{p}(c), \boldsymbol{p}'(c')) \le
\min\{1, 2 d_{\mathrm{TV}}(Q(\cdot \mid c), Q'(\cdot \mid c')) / m_0\}$. -/
theorem stability_semantic_coarsening {𝒞 𝒞' ℛ 𝒳 : Type*}
    [MeasurableSpace 𝒞] [MeasurableSpace 𝒞'] [MeasurableSpace ℛ]
    [Fintype 𝒳] [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳]
    (Q : Kernel 𝒞 ℛ) (Q' : Kernel 𝒞' ℛ) [IsMarkovKernel Q] [IsMarkovKernel Q']
    (φ : ℛ → Option 𝒳) (hφ : Measurable φ) (c : 𝒞) (c' : 𝒞')
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hM : m₀ ≤ expressedMass Q φ c)
    (hM' : m₀ ≤ expressedMass Q' φ c') :
    simplexTVDist (lexicalComposition Q φ c) (lexicalComposition Q' φ c') ≤
      min 1 (2 * ProbabilityTheory.probTvDist (Q c) (Q' c') / m₀) := by
  have hM_pos : 0 < expressedMass Q φ c := hm₀.trans_le hM
  have hM'_pos : 0 < expressedMass Q' φ c' := hm₀.trans_le hM'
  rw [simplexTVDist_eq_probTvDist
    (lexicalComposition_mem_stdSimplex_of_pos Q φ hM_pos)
    (lexicalComposition_mem_stdSimplex_of_pos Q' φ hM'_pos)]
  exact stability_semantic_coarsening_measure Q Q' φ hφ c c' hm₀ hM hM'

/-- Stability after calibration: if a calibration map $\psi$ is $L_\psi$-Lipschitz with respect
to `simplexTVDist` on an operating domain $P_{\mathrm{op}}$ containing both lexical compositions
$\boldsymbol{p}(c)$ and $\boldsymbol{p}'(c')$, and both expressed masses satisfy
$M, M' \ge m_0 > 0$, then
$\mathrm{dist}(\psi(\boldsymbol{p}(c)), \psi(\boldsymbol{p}'(c'))) \le
\frac{2 L_\psi}{m_0} d_{\mathrm{TV}}(Q(\cdot \mid c), Q'(\cdot \mid c'))$. -/
theorem stability_after_calibration {𝒞 𝒞' ℛ 𝒳 «Π» : Type*}
    [MeasurableSpace 𝒞] [MeasurableSpace 𝒞'] [MeasurableSpace ℛ]
    [Fintype 𝒳] [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳] [PseudoMetricSpace «Π»]
    (Q : Kernel 𝒞 ℛ) (Q' : Kernel 𝒞' ℛ) [IsMarkovKernel Q] [IsMarkovKernel Q']
    (φ : ℛ → Option 𝒳) (hφ : Measurable φ) (c : 𝒞) (c' : 𝒞')
    (P_op : Set (EuclideanSpace ℝ 𝒳)) (ψ : EuclideanSpace ℝ 𝒳 → «Π»)
    {L_ψ : ℝ} (hL : 0 ≤ L_ψ)
    (hLip : ∀ a ∈ P_op, ∀ b ∈ P_op, dist (ψ a) (ψ b) ≤ L_ψ * simplexTVDist a b)
    (hp : lexicalComposition Q φ c ∈ P_op) (hp' : lexicalComposition Q' φ c' ∈ P_op)
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hM : m₀ ≤ expressedMass Q φ c)
    (hM' : m₀ ≤ expressedMass Q' φ c') :
    dist (ψ (lexicalComposition Q φ c)) (ψ (lexicalComposition Q' φ c')) ≤
      (2 * L_ψ / m₀) * ProbabilityTheory.probTvDist (Q c) (Q' c') := by
  have hcoarsen :
      simplexTVDist (lexicalComposition Q φ c) (lexicalComposition Q' φ c') ≤
        2 * ProbabilityTheory.probTvDist (Q c) (Q' c') / m₀ :=
    (stability_semantic_coarsening Q Q' φ hφ c c' hm₀ hM hM').trans (min_le_right _ _)
  calc
    dist (ψ (lexicalComposition Q φ c)) (ψ (lexicalComposition Q' φ c')) ≤
        L_ψ * simplexTVDist (lexicalComposition Q φ c) (lexicalComposition Q' φ c') :=
      hLip (lexicalComposition Q φ c) hp (lexicalComposition Q' φ c') hp'
    _ ≤ L_ψ * (2 * ProbabilityTheory.probTvDist (Q c) (Q' c') / m₀) :=
      mul_le_mul_of_nonneg_left hcoarsen hL
    _ = (2 * L_ψ / m₀) * ProbabilityTheory.probTvDist (Q c) (Q' c') := by ring

end Papers.arxiv_2607_17447

end
