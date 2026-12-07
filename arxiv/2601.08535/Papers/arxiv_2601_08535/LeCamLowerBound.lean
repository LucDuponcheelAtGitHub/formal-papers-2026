module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haricharan Balasundaram, Andrew Thangaraj,
   "Distribution Estimation with Side Information", arXiv:2601.08535 (v2),
   https://arxiv.org/abs/2601.08535. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2601_08535.IIDRisk
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

/-!
# Section III-A & Section VI-B: Le Cam Two-Point Lower Bound for Local Side Information

Formalization of the dimension-independent Le Cam two-point minimax lower bound of Section III-A
(Theorem III.2, eq. (15)) and its Section VI-B proof (eqs. (28)–(31)) from Haricharan
Balasundaram and Andrew Thangaraj, *"Distribution Estimation with Side Information"*
(`arXiv:2601.08535v2`), on canonical `PaperLib`, `TauCeti`, and `Mathlib` carriers
(`MeasureTheory.tvDist`, `InformationTheory.hellingerAffinity`, `InformationTheory.discreteKLDiv`).

## Main declarations

* `Papers.arxiv_2601_08535.sampleMeasure`,
  `Papers.arxiv_2601_08535.sampleMeasure_real_singleton`,
  `Papers.arxiv_2601_08535.one_sub_half_tvDist_sampleMeasure_eq_sum_min`,
  `Papers.arxiv_2601_08535.half_tvDist_sampleMeasure_eq_one_sub_sum_min`,
  `Papers.arxiv_2601_08535.hellingerAffinity_pmf_eq_sum_sqrt`: product sample measure bridges.
* `Papers.arxiv_2601_08535.add_estimatorL2Risk_ge_lecam`,
  `Papers.arxiv_2601_08535.worstCaseL2Risk_ge_lecam_two_point`,
  `Papers.arxiv_2601_08535.minimaxL2Risk_ge_lecam_two_point`,
  `Papers.arxiv_2601_08535.one_sub_half_tvDist_sampleMeasure_ge_half_exp_neg_mul_discreteKLDiv`,
  `Papers.arxiv_2601_08535.minimaxL2Risk_ge_lecam_kl`: Lemma VI.1 and
  Bretagnolle–Huber / product-KL bridge (eq. (35)).
* `Papers.arxiv_2601_08535.exists_mass_rearrangement`,
  `Papers.arxiv_2601_08535.exists_mass_rearrangement_lt`,
  `Papers.arxiv_2601_08535.exists_mass_rearrangement_lt_of_probSimplexInt`,
  `Papers.arxiv_2601_08535.twoPointPerturb`,
  `Papers.arxiv_2601_08535.discreteKLDiv_twoPointPerturb_le`,
  `Papers.arxiv_2601_08535.discreteKLDiv_twoPointPerturb_le_div`,
  `Papers.arxiv_2601_08535.minimaxL2Risk_ge_tau_sq_mul_exp`,
  `Papers.arxiv_2601_08535.minimaxL2Risk_ge_lecam`,
  `Papers.arxiv_2601_08535.minimaxL2Risk_open_ge_lecam`: Lemma VI.2, perturbations
  (eqs. (32)–(34)), and Theorem III.2 (eq. (15)) on closed and open local simplex balls.

## Source correspondence

* `main.tex`: Section III-A (lines 167–175, eq. (15))
  and Section VI-B (lines 351–413, eqs. (31)–(35)).
-/

public section

open scoped BigOperators ENNReal
open Convex ProbabilityTheory InformationTheory MeasureTheory

namespace Papers.arxiv_2601_08535

/-! ### 1. Sample Product Measure, Total Variation, and Hellinger Bridges -/

section SampleMeasureBridges

/-- The i.i.d. $n$-sample product probability measure on `Fin n → Fin d` induced by
`p ∈ probSimplex (Fin d)`. -/
noncomputable def sampleMeasure {d : ℕ} {p : EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ probSimplex (Fin d)) (n : ℕ) : Measure (Fin n → Fin d) :=
  Measure.pi fun _ : Fin n ↦ (mem_probSimplex_iff_isProbDist.mp hp).toPMF.toMeasure

/-- Unfolding formula for `sampleMeasure`. -/
lemma sampleMeasure_def {d : ℕ} {p : EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ probSimplex (Fin d)) (n : ℕ) :
    sampleMeasure hp n =
      Measure.pi fun _ : Fin n ↦ (mem_probSimplex_iff_isProbDist.mp hp).toPMF.toMeasure := by rfl

/-- `sampleMeasure hp n` is a probability measure. -/
lemma isProbabilityMeasure_sampleMeasure {d : ℕ} {p : EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ probSimplex (Fin d)) (n : ℕ) : IsProbabilityMeasure (sampleMeasure hp n) := by
  rw [sampleMeasure_def]; infer_instance

/-- The real singleton mass of `sampleMeasure hp n` at `x` equals `sampleProb p x`. -/
lemma sampleMeasure_real_singleton {d n : ℕ} {p : EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ probSimplex (Fin d)) (x : Fin n → Fin d) :
    (sampleMeasure hp n).real {x} = sampleProb p x := by
  rw [sampleMeasure_def, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod,
    sampleProb_eq_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact (mem_probSimplex_iff_isProbDist.mp hp).toReal_toPMF_apply (x k)

/-- Exact finite-sum formula for Hellinger affinity on a finite measurable space with measurable
singletons. -/
private lemma hellingerAffinity_eq_sum_sqrt {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ ν : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    hellingerAffinity μ ν = ∑ x : α, √(μ.real {x} * ν.real {x}) := by
  have hac (ρ : Measure α) : ρ ≪ Measure.count := fun s hs ↦ by
    have h0 : s = ∅ := by
      by_contra hne
      obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
      have h1 : (1 : ℝ≥0∞) ≤ Measure.count s := by
        simpa using (Measure.count_singleton x).symm.trans_le
          (measure_mono (Set.singleton_subset_iff.mpr hx))
      rw [hs] at h1; exact absurd h1 (by simp)
    simp [h0]
  have hrn (ρ : Measure α) [IsFiniteMeasure ρ] (x : α) :
      (ρ.rnDeriv Measure.count x).toReal = ρ.real {x} := by
    have h2 : ρ {x} = ∫⁻ y in {x}, ρ.rnDeriv Measure.count y ∂Measure.count := by
      rw [Measure.setLIntegral_rnDeriv (hac ρ)]
    rw [lintegral_singleton, Measure.count_singleton, mul_one] at h2
    rw [measureReal_def, h2]
  rw [hellingerAffinity_eq_integral_of_ac (hac μ) (hac ν), integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [smul_eq_mul, measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_mul,
    hrn μ x, hrn ν x]

/-- Complement Scheffé identity: `1 - tvDist / 2` (i.e. `1 - d_TV`) of sample measures equals
`∑ x, min (sampleProb p x) (sampleProb q x)`. -/
lemma one_sub_half_tvDist_sampleMeasure_eq_sum_min {d n : ℕ} {p q : EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ probSimplex (Fin d)) (hq : q ∈ probSimplex (Fin d)) :
    1 - tvDist (sampleMeasure hp n) (sampleMeasure hq n) / 2 =
      ∑ x : Fin n → Fin d, min (sampleProb p x) (sampleProb q x) := by
  have := isProbabilityMeasure_sampleMeasure hp n
  have := isProbabilityMeasure_sampleMeasure hq n
  rw [tvDist_eq_tsum_abs_singleton, tsum_fintype]
  simp_rw [sampleMeasure_real_singleton]
  have habs : ∀ x : Fin n → Fin d,
      |sampleProb p x - sampleProb q x| =
        sampleProb p x + sampleProb q x - 2 * min (sampleProb p x) (sampleProb q x) := fun x ↦ by
    rcases le_total (sampleProb p x) (sampleProb q x) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]; ring
  simp_rw [habs, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_sampleProb hp, sum_sampleProb hq]
  ring

/-- Scheffé identity for `sampleMeasure`: normalized total variation `tvDist / 2` equals
`1 - ∑ x, min (sampleProb p x) (sampleProb q x)`. -/
lemma half_tvDist_sampleMeasure_eq_one_sub_sum_min {d n : ℕ} {p q : EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ probSimplex (Fin d)) (hq : q ∈ probSimplex (Fin d)) :
    tvDist (sampleMeasure hp n) (sampleMeasure hq n) / 2 =
      1 - ∑ x : Fin n → Fin d, min (sampleProb p x) (sampleProb q x) := by
  linarith [one_sub_half_tvDist_sampleMeasure_eq_sum_min (n := n) hp hq]

/-- Hellinger affinity between single-sample PMF measures of `p, q ∈ probSimplex (Fin d)` equals
`∑ i, √(p i * q i)`. -/
lemma hellingerAffinity_pmf_eq_sum_sqrt {d : ℕ} {p q : EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ probSimplex (Fin d)) (hq : q ∈ probSimplex (Fin d)) :
    hellingerAffinity (mem_probSimplex_iff_isProbDist.mp hp).toPMF.toMeasure
      (mem_probSimplex_iff_isProbDist.mp hq).toPMF.toMeasure = ∑ i : Fin d, √(p i * q i) := by
  rw [hellingerAffinity_eq_sum_sqrt]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [measureReal_def, measureReal_def,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    (mem_probSimplex_iff_isProbDist.mp hp).toReal_toPMF_apply i,
    (mem_probSimplex_iff_isProbDist.mp hq).toReal_toPMF_apply i]

/-- Tensorization of Hellinger affinity for `sampleMeasure`. -/
lemma hellingerAffinity_sampleMeasure {d n : ℕ} {p q : EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ probSimplex (Fin d)) (hq : q ∈ probSimplex (Fin d)) :
    hellingerAffinity (sampleMeasure hp n) (sampleMeasure hq n) =
      (hellingerAffinity (mem_probSimplex_iff_isProbDist.mp hp).toPMF.toMeasure
        (mem_probSimplex_iff_isProbDist.mp hq).toPMF.toMeasure) ^ n := by
  have := isProbabilityMeasure_sampleMeasure hp n
  have := isProbabilityMeasure_sampleMeasure hq n
  rw [hellingerAffinity_eq_sum_sqrt, hellingerAffinity_pmf_eq_sum_sqrt hp hq]
  have hprod : ∀ x : Fin n → Fin d,
      √((sampleMeasure hp n).real {x} * (sampleMeasure hq n).real {x}) =
        ∏ k : Fin n, √(p (x k) * q (x k)) := fun x ↦ by
    rw [sampleMeasure_real_singleton, sampleMeasure_real_singleton, sampleProb_eq_prod,
      sampleProb_eq_prod, ← Finset.prod_mul_distrib,
      Real.sqrt_prod _ fun k _ ↦ mul_nonneg (coord_nonneg_of_mem_probSimplex hp (x k))
        (coord_nonneg_of_mem_probSimplex hq (x k))]
  simp_rw [hprod]
  exact (Fintype.sum_pow (f := fun i : Fin d ↦ √(p i * q i)) n).symm

end SampleMeasureBridges

/-! ### 2. Le Cam Two-Point Bound and KL / Hellinger Bridge -/

section LeCamAndKL

/-- Pointwise two-point risk sum lower bound for any `p, q ∈ probSimplex (Fin d)` and any
estimator `πhat`. -/
theorem add_estimatorL2Risk_ge_lecam {d n : ℕ} {p q : EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ probSimplex (Fin d)) (hq : q ∈ probSimplex (Fin d))
    (πhat : (Fin n → Fin d) → EuclideanSpace ℝ (Fin d)) :
    estimatorL2Risk p πhat + estimatorL2Risk q πhat ≥
      dist p q ^ 2 * (1 - tvDist (sampleMeasure hp n) (sampleMeasure hq n) / 2) / 2 := by
  rw [estimatorL2Risk_def, estimatorL2Risk_def, iidExpect_def, iidExpect_def,
    ← Finset.sum_add_distrib, one_sub_half_tvDist_sampleMeasure_eq_sum_min hp hq]
  rw [show dist p q ^ 2 * (∑ x : Fin n → Fin d, min (sampleProb p x) (sampleProb q x)) / 2 =
      ∑ x : Fin n → Fin d, min (sampleProb p x) (sampleProb q x) * (dist p q ^ 2 / 2) by
    rw [← Finset.sum_mul]; ring]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  have htri : dist p q ^ 2 / 2 ≤ dist p (πhat x) ^ 2 + dist q (πhat x) ^ 2 := by
    have h2 := dist_sq_le_two_mul_add p (πhat x) q; rw [dist_comm (πhat x) q] at h2; linarith
  calc min (sampleProb p x) (sampleProb q x) * (dist p q ^ 2 / 2)
      ≤ min (sampleProb p x) (sampleProb q x) * dist p (πhat x) ^ 2 +
          min (sampleProb p x) (sampleProb q x) * dist q (πhat x) ^ 2 := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left htri
          (le_min (sampleProb_nonneg hp x) (sampleProb_nonneg hq x))
    _ ≤ sampleProb p x * dist p (πhat x) ^ 2 + sampleProb q x * dist q (πhat x) ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))

/-- Fixed-estimator Le Cam two-point lower bound on `worstCaseL2Risk S πhat` for any
`S ⊆ probSimplex (Fin d)` and `p, q ∈ S`. -/
theorem worstCaseL2Risk_ge_lecam_two_point {d n : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : S ⊆ probSimplex (Fin d)) {p q : EuclideanSpace ℝ (Fin d)} (hp : p ∈ S) (hq : q ∈ S)
    (πhat : (Fin n → Fin d) → EuclideanSpace ℝ (Fin d)) :
    worstCaseL2Risk S πhat ≥
      dist p q ^ 2 *
        (1 - tvDist (sampleMeasure (hS hp) n) (sampleMeasure (hS hq) n) / 2) / 4 := by
  linarith [estimatorL2Risk_le_worstCaseL2Risk hS hp πhat,
    estimatorL2Risk_le_worstCaseL2Risk hS hq πhat,
    add_estimatorL2Risk_ge_lecam (hS hp) (hS hq) πhat]

/-- Le Cam two-point lower bound on `minimaxL2Risk S` for any `S ⊆ probSimplex (Fin d)` and
`p, q ∈ S`. -/
theorem minimaxL2Risk_ge_lecam_two_point {d n : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : S ⊆ probSimplex (Fin d)) {p q : EuclideanSpace ℝ (Fin d)} (hp : p ∈ S) (hq : q ∈ S) :
    minimaxL2Risk (n := n) S ≥
      dist p q ^ 2 *
        (1 - tvDist (sampleMeasure (hS hp) n) (sampleMeasure (hS hq) n) / 2) / 4 :=
  le_minimaxL2Risk (worstCaseL2Risk_ge_lecam_two_point hS hp hq)

/-- Information inequality `Real.exp (-(1 / 2) * discreteKLDiv p.ofLp q.ofLp) ≤ hellingerAffinity`
connecting discrete Kullback–Leibler divergence and Hellinger affinity. -/
lemma exp_neg_half_discreteKLDiv_le_hellingerAffinity {d : ℕ}
    {p q : EuclideanSpace ℝ (Fin d)} (hp : p ∈ probSimplex (Fin d))
    (hq : q ∈ probSimplex (Fin d)) (hpq : ∀ i, 0 < p i → 0 < q i) :
    Real.exp (-(1 / 2 : ℝ) * discreteKLDiv p.ofLp q.ofLp) ≤
      hellingerAffinity (mem_probSimplex_iff_isProbDist.mp hp).toPMF.toMeasure
        (mem_probSimplex_iff_isProbDist.mp hq).toPMF.toMeasure := by
  rw [hellingerAffinity_pmf_eq_sum_sqrt hp hq]
  set S : ℝ := discreteKLDiv p.ofLp q.ofLp
  have hterm : ∀ i : Fin d,
      p i * (1 + (-(1 / 2 : ℝ) * Real.log (p i / q i) + (1 / 2 : ℝ) * S)) ≤
        √(p i * q i) * Real.exp ((1 / 2 : ℝ) * S) := fun i ↦ by
    by_cases hpi0 : p i = 0
    · simp [hpi0]
    · have hpi : 0 < p i := lt_of_le_of_ne (coord_nonneg_of_mem_probSimplex hp i) (Ne.symm hpi0)
      have hqi : 0 < q i := hpq i hpi
      let u := -(1 / 2 : ℝ) * Real.log (p i / q i) + (1 / 2 : ℝ) * S
      refine (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp u] :
        1 + u ≤ Real.exp u) hpi.le).trans_eq ?_
      dsimp [u]; rw [Real.exp_add, ← mul_assoc]; congr 1
      have hsqrt_pos : 0 < √(p i * q i) := Real.sqrt_pos.mpr (mul_pos hpi hqi)
      conv_lhs => arg 1; rw [← Real.exp_log hpi]
      rw [← Real.exp_add, ← Real.exp_log hsqrt_pos, Real.log_sqrt (mul_pos hpi hqi).le,
        Real.log_mul hpi.ne' hqi.ne', Real.log_div hpi.ne' hqi.ne']
      congr 1; ring
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) ↦ hterm i
  have hLHS :
      (∑ i : Fin d, p i * (1 + (-(1 / 2 : ℝ) * Real.log (p i / q i) + (1 / 2 : ℝ) * S))) = 1 := by
    simp_rw [show ∀ i : Fin d,
        p i * (1 + (-(1 / 2 : ℝ) * Real.log (p i / q i) + (1 / 2 : ℝ) * S)) =
          p i - (1 / 2 : ℝ) * (p.ofLp i * Real.log (p.ofLp i / q.ofLp i)) +
            (1 / 2 : ℝ) * S * p i from fun _ ↦ by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_eq_one_of_mem_probSimplex hp, ← discreteKLDiv_eq_sum]
    dsimp [S]; ring
  rw [hLHS, ← Finset.sum_mul] at hsum
  have hmul := mul_le_mul_of_nonneg_right hsum (Real.exp_nonneg (-(1 / 2 : ℝ) * S))
  rw [one_mul, mul_assoc, ← Real.exp_add] at hmul
  simpa [show (1 / 2 : ℝ) * S + -(1 / 2 : ℝ) * S = 0 by ring] using hmul

/-- Product-measure Bretagnolle–Huber / Bhattacharyya lower bound:
`1 - tvDist (sampleMeasure hp n) (sampleMeasure hq n) / 2 ≥
(1 / 2) * Real.exp (-n * discreteKLDiv p.ofLp q.ofLp)`. -/
theorem one_sub_half_tvDist_sampleMeasure_ge_half_exp_neg_mul_discreteKLDiv {d n : ℕ}
    {p q : EuclideanSpace ℝ (Fin d)} (hp : p ∈ probSimplex (Fin d))
    (hq : q ∈ probSimplex (Fin d)) (hpq : ∀ i, 0 < p i → 0 < q i) :
    1 - tvDist (sampleMeasure hp n) (sampleMeasure hq n) / 2 ≥
      (1 / 2 : ℝ) * Real.exp (-(n : ℝ) * discreteKLDiv p.ofLp q.ofLp) := by
  have := isProbabilityMeasure_sampleMeasure hp n
  have := isProbabilityMeasure_sampleMeasure hq n
  have htv := tvDist_sq_le_four_mul_one_sub_sq_hellingerAffinity
    (sampleMeasure hp n) (sampleMeasure hq n)
  rw [hellingerAffinity_sampleMeasure hp hq] at htv
  have hpow := pow_le_pow_left₀ (Real.exp_nonneg _)
    (exp_neg_half_discreteKLDiv_le_hellingerAffinity hp hq hpq) n
  have hsq := pow_le_pow_left₀ (pow_nonneg (Real.exp_nonneg _) n) hpow 2
  rw [← pow_mul, ← Real.exp_nat_mul,
    show (n * 2 : ℕ) * (-(1 / 2 : ℝ) * discreteKLDiv p.ofLp q.ofLp) =
      -(n : ℝ) * discreteKLDiv p.ofLp q.ofLp by push_cast; ring] at hsq
  have htv0 : 0 ≤ tvDist (sampleMeasure hp n) (sampleMeasure hq n) := tvDist_nonneg
  have htv2 : tvDist (sampleMeasure hp n) (sampleMeasure hq n) ≤ 2 := by
    have hle := tvDist_le_add (μ := sampleMeasure hp n) (ν := sampleMeasure hq n)
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one] at hle
    linarith
  nlinarith

/-- KL-form Le Cam two-point minimax lower bound on `minimaxL2Risk S` for any
`S ⊆ probSimplex (Fin d)` and `p, q ∈ S` with `supp(p) ⊆ supp(q)`. -/
theorem minimaxL2Risk_ge_lecam_kl {d n : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : S ⊆ probSimplex (Fin d)) {p q : EuclideanSpace ℝ (Fin d)} (hp : p ∈ S) (hq : q ∈ S)
    (hpq : ∀ i, 0 < p i → 0 < q i) :
    minimaxL2Risk (n := n) S ≥
      dist p q ^ 2 / 8 * Real.exp (-(n : ℝ) * discreteKLDiv p.ofLp q.ofLp) := by
  have hbh := one_sub_half_tvDist_sampleMeasure_ge_half_exp_neg_mul_discreteKLDiv
    (n := n) (hS hp) (hS hq) hpq
  linarith [minimaxL2Risk_ge_lecam_two_point (n := n) hS hp hq,
    mul_le_mul_of_nonneg_left hbh (sq_nonneg (dist p q))]

end LeCamAndKL

/-! ### 3. Mass Rearrangement, Two-Point Perturbations, and Dimension-Independent Lower Bound -/

section MassRearrangementAndLowerBound

/-- For nonnegative weights `u k ≥ 0`, `∑ k, u k ^ 2 ≤ (∑ k, u k) ^ 2`. -/
lemma sum_sq_le_sq_sum_of_nonneg {d : ℕ} {u : Fin d → ℝ} (hu : ∀ k, 0 ≤ u k) :
    ∑ k : Fin d, u k ^ 2 ≤ (∑ k : Fin d, u k) ^ 2 := by
  induction d with
  | zero => simp
  | succ m ih =>
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, add_sq]
      have h1 := ih (u := fun k : Fin m ↦ u k.castSucc) (fun k ↦ hu k.castSucc)
      have h2 : 0 ≤ ∑ k : Fin m, u k.castSucc := Finset.sum_nonneg fun k _ ↦ hu k.castSucc
      nlinarith [hu (Fin.last m)]

private lemma sum_eq_add_of_support_two {d : ℕ} {i j : Fin d} (hij : i ≠ j)
    (g : Fin d → ℝ) (hg : ∀ k, k ≠ i → k ≠ j → g k = 0) :
    ∑ k : Fin d, g k = g i + g j := by
  have h1 : g = fun k ↦ (if k = i then g i else 0) + (if k = j then g j else 0) := by
    ext k; by_cases hki : k = i
    · subst hki; simp [hij]
    · by_cases hkj : k = j
      · subst hkj; simp [hij.symm]
      · simp [hki, hkj, hg k hki hkj]
  conv_lhs => rw [h1]
  rw [Finset.sum_add_distrib]; simp

private lemma mass_rearrangement_aux {d : ℕ}
    {π₀ : EuclideanSpace ℝ (Fin d)} (hπ₀ : π₀ ∈ probSimplex (Fin d))
    {i j : Fin d} (hij : i ≠ j) {t' : ℝ} (ht'_nonneg : 0 ≤ t') (h2t'_lt_one : 2 * t' < 1) :
    ∃ π₀' ∈ probSimplex (Fin d),
      t' ≤ π₀' i ∧ t' ≤ π₀' j ∧
      (∀ k, k ≠ i → k ≠ j → (1 - ((max (t' - π₀ i) 0 + max (t' - π₀ j) 0) /
        (1 - 2 * t' + (max (t' - π₀ i) 0 + max (t' - π₀ j) 0)))) * π₀ k = π₀' k ∧
        (max (t' - π₀ i) 0 + max (t' - π₀ j) 0) /
          (1 - 2 * t' + (max (t' - π₀ i) 0 + max (t' - π₀ j) 0)) < 1) ∧
      dist π₀' π₀ ^ 2 ≤
        max (t' - π₀ i) 0 ^ 2 + max (t' - π₀ j) 0 ^ 2 +
          (max (t' - π₀ i) 0 + max (t' - π₀ j) 0) ^ 2 := by
  let a : Fin d → ℝ := fun k ↦ if k = i ∨ k = j then max (t' - π₀ k) 0 else 0
  let avail : Fin d → ℝ := fun k ↦ if k = i ∨ k = j then max (π₀ k - t') 0 else π₀ k
  have ha_nonneg : ∀ k, 0 ≤ a k := fun k ↦ by dsimp [a]; split_ifs <;> positivity
  have havail_nonneg : ∀ k, 0 ≤ avail k := fun k ↦ by
    dsimp [avail]
    split_ifs <;> [exact le_max_right _ _; exact coord_nonneg_of_mem_probSimplex hπ₀ k]
  have ha_mul_avail : ∀ k, a k * avail k = 0 := fun k ↦ by
    dsimp [a, avail]; split_ifs
    · rcases le_total (π₀ k) t' with hle | hle <;> simp [max_eq_right (sub_nonpos.mpr hle)]
    · exact zero_mul _
  have hsum_a : ∑ k : Fin d, a k = a i + a j :=
    sum_eq_add_of_support_two hij a fun k hki hkj ↦ by simp [a, hki, hkj]
  have havail_sub : ∀ k : Fin d,
      avail k - π₀ k = a k - (if k = i then t' else 0) - (if k = j then t' else 0) := fun k ↦ by
    have hmax_id (x : ℝ) : max (x - t') 0 - x = max (t' - x) 0 - t' := by
      rcases le_total x t' with hle | hle
      · rw [max_eq_right (sub_nonpos.mpr hle), max_eq_left (sub_nonneg.mpr hle)]; ring
      · rw [max_eq_left (sub_nonneg.mpr hle), max_eq_right (sub_nonpos.mpr hle)]; ring
    by_cases hki : k = i
    · subst hki; simp [avail, a, hij, hmax_id]
    · by_cases hkj : k = j
      · subst hkj; simp [avail, a, hij.symm, hmax_id]
      · simp [avail, a, hki, hkj]
  have hsum_avail : ∑ k : Fin d, avail k = 1 - 2 * t' + (a i + a j) := by
    have h1 : ∑ k : Fin d, (avail k - π₀ k) = (∑ k : Fin d, a k) - t' - t' := by
      simp [havail_sub, Finset.sum_sub_distrib]
    rw [Finset.sum_sub_distrib, sum_eq_one_of_mem_probSimplex hπ₀, hsum_a] at h1; linarith
  let S : ℝ := ∑ k : Fin d, avail k
  have hS_pos : 0 < S := by dsimp [S]; linarith [ha_nonneg i, ha_nonneg j]
  let r : ℝ := (a i + a j) / S
  have hr_nonneg : 0 ≤ r := div_nonneg (add_nonneg (ha_nonneg i) (ha_nonneg j)) hS_pos.le
  have hr_lt_one : r < 1 := by dsimp [r, S]; rw [div_lt_one hS_pos]; linarith
  have hrS : r * S = a i + a j := div_mul_cancel₀ (a i + a j) hS_pos.ne'
  let π₀' : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun k ↦ π₀ k + a k - r * avail k
  have hπ₀'_apply : ∀ k, π₀' k = π₀ k + a k - r * avail k := fun _ ↦ rfl
  have hπ₀'_coord : ∀ k, k = i ∨ k = j → t' ≤ π₀' k := fun k hk ↦ by
    have h1 := havail_sub k
    have h2 : (if k = i then t' else 0) + (if k = j then t' else 0) = t' := by
      rcases hk with rfl | rfl
      · simp [hij]
      · simp [hij.symm]
    linarith [hπ₀'_apply k, mul_nonneg (sub_nonneg.mpr hr_lt_one.le) (havail_nonneg k)]
  have hπ₀'_prob : π₀' ∈ probSimplex (Fin d) := by
    rw [mem_probSimplex_iff]; refine ⟨fun k ↦ ?_, ?_⟩
    · by_cases hki : k = i
      · exact ht'_nonneg.trans (hπ₀'_coord k (.inl hki))
      · by_cases hkj : k = j
        · exact ht'_nonneg.trans (hπ₀'_coord k (.inr hkj))
        · rw [hπ₀'_apply]; dsimp [a, avail]; simp only [hki, hkj, or_self, ↓reduceIte, add_zero]
          nlinarith [coord_nonneg_of_mem_probSimplex hπ₀ k]
    · simp_rw [hπ₀'_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_eq_one_of_mem_probSimplex hπ₀, hsum_a]
      dsimp [S] at hrS; linarith
  have hother : ∀ k, k ≠ i → k ≠ j →
      (1 - ((max (t' - π₀ i) 0 + max (t' - π₀ j) 0) /
        (1 - 2 * t' + (max (t' - π₀ i) 0 + max (t' - π₀ j) 0)))) * π₀ k = π₀' k ∧
      (max (t' - π₀ i) 0 + max (t' - π₀ j) 0) /
        (1 - 2 * t' + (max (t' - π₀ i) 0 + max (t' - π₀ j) 0)) < 1 := fun k hki hkj ↦ by
    have hai : a i = max (t' - π₀ i) 0 := by simp [a]
    have haj : a j = max (t' - π₀ j) 0 := by simp [a]
    have hr_eq : (max (t' - π₀ i) 0 + max (t' - π₀ j) 0) /
        (1 - 2 * t' + (max (t' - π₀ i) 0 + max (t' - π₀ j) 0)) = r := by
      dsimp [r, S]; rw [hsum_avail, ← hai, ← haj]
    rw [hr_eq]
    refine ⟨?_, hr_lt_one⟩
    rw [hπ₀'_apply]
    dsimp [a, avail]
    simp only [hki, hkj, or_self, ↓reduceIte, add_zero]
    ring
  have hdist : dist π₀' π₀ ^ 2 ≤ a i ^ 2 + a j ^ 2 + (a i + a j) ^ 2 := by
    rw [dist_sq_eq_sum_sq_sub]
    have hpoint (k : Fin d) : (π₀' k - π₀ k) ^ 2 = a k ^ 2 + (r * avail k) ^ 2 := by
      rw [hπ₀'_apply]; linear_combination -2 * r * ha_mul_avail k
    simp_rw [hpoint, Finset.sum_add_distrib]
    have hsum_a_sq : ∑ k : Fin d, a k ^ 2 = a i ^ 2 + a j ^ 2 :=
      sum_eq_add_of_support_two hij (fun k ↦ a k ^ 2) fun k hki hkj ↦ by simp [a, hki, hkj]
    have hsum_ravail_sq : ∑ k : Fin d, (r * avail k) ^ 2 ≤ (a i + a j) ^ 2 :=
      (sum_sq_le_sq_sum_of_nonneg fun k ↦ mul_nonneg hr_nonneg (havail_nonneg k)).trans_eq
        (by rw [← Finset.mul_sum, hrS])
    linarith
  have hai : a i = max (t' - π₀ i) 0 := by simp [a]
  have haj : a j = max (t' - π₀ j) 0 := by simp [a]
  rw [hai, haj] at hdist
  exact ⟨π₀', hπ₀'_prob, hπ₀'_coord i (.inl rfl), hπ₀'_coord j (.inr rfl), hother, hdist⟩

/-- Mass rearrangement lemma: for `d ≥ 2`, `π₀ ∈ probSimplex (Fin d)`, and `0 ≤ Δ ≤ 1`, there
exist `π₀' ∈ probSimplex (Fin d)` and distinct coordinates `i ≠ j` with
`dist π₀' π₀ ^ 2 ≤ Δ ^ 2 / 2`, `Δ / √12 ≤ π₀' i`, and `Δ / √12 ≤ π₀' j`. -/
theorem exists_mass_rearrangement {d : ℕ} (hd : 2 ≤ d)
    {π₀ : EuclideanSpace ℝ (Fin d)} (hπ₀ : π₀ ∈ probSimplex (Fin d))
    {Δ : ℝ} (hΔ₀ : 0 ≤ Δ) (hΔ₁ : Δ ≤ 1) :
    ∃ (π₀' : EuclideanSpace ℝ (Fin d)) (i j : Fin d),
      i ≠ j ∧ π₀' ∈ probSimplex (Fin d) ∧ dist π₀' π₀ ^ 2 ≤ Δ ^ 2 / 2 ∧
      Δ / √12 ≤ π₀' i ∧ Δ / √12 ≤ π₀' j := by
  let i : Fin d := ⟨0, by omega⟩; let j : Fin d := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  let t : ℝ := Δ / √12
  have hsqrt12_gt_two : (2 : ℝ) < √12 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have ht_nonneg : 0 ≤ t := div_nonneg hΔ₀ (Real.sqrt_nonneg 12)
  have h2t_lt_one : 2 * t < 1 := by
    dsimp [t]; rw [← mul_div_assoc, div_lt_one (by linarith)]; linarith
  obtain ⟨π₀', hπ₀'_prob, hπ₀'_i, hπ₀'_j, _, hdist⟩ :=
    mass_rearrangement_aux hπ₀ hij ht_nonneg h2t_lt_one
  have hai_nonneg : 0 ≤ max (t - π₀ i) 0 := le_max_right _ _
  have haj_nonneg : 0 ≤ max (t - π₀ j) 0 := le_max_right _ _
  have hai_le : max (t - π₀ i) 0 ≤ t :=
    max_le (sub_le_self t (coord_nonneg_of_mem_probSimplex hπ₀ i)) ht_nonneg
  have haj_le : max (t - π₀ j) 0 ≤ t :=
    max_le (sub_le_self t (coord_nonneg_of_mem_probSimplex hπ₀ j)) ht_nonneg
  have ht_sq : 6 * t ^ 2 = Δ ^ 2 / 2 := by
    dsimp [t]; rw [div_pow, Real.sq_sqrt (by norm_num)]; ring
  have hdist' : dist π₀' π₀ ^ 2 ≤ Δ ^ 2 / 2 := by
    nlinarith [hai_nonneg, haj_nonneg, hai_le, haj_le]
  exact ⟨π₀', i, j, hij, hπ₀'_prob, hdist', hπ₀'_i, hπ₀'_j⟩

/-- Strict closed-simplex mass rearrangement lemma: for `d ≥ 2`, `π₀ ∈ probSimplex (Fin d)`, and
`0 < Δ ≤ 1`, there exist `π₀' ∈ probSimplex (Fin d)` and distinct coordinates `i ≠ j` with
`dist π₀' π₀ ^ 2 ≤ Δ ^ 2 / 2`, `Δ / √12 < π₀' i`, and `Δ / √12 < π₀' j`. -/
theorem exists_mass_rearrangement_lt {d : ℕ} (hd : 2 ≤ d)
    {π₀ : EuclideanSpace ℝ (Fin d)} (hπ₀ : π₀ ∈ probSimplex (Fin d))
    {Δ : ℝ} (hΔ₀ : 0 < Δ) (hΔ₁ : Δ ≤ 1) :
    ∃ (π₀' : EuclideanSpace ℝ (Fin d)) (i j : Fin d),
      i ≠ j ∧ π₀' ∈ probSimplex (Fin d) ∧ dist π₀' π₀ ^ 2 ≤ Δ ^ 2 / 2 ∧
      Δ / √12 < π₀' i ∧ Δ / √12 < π₀' j := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ π₀ Finset.univ_nonempty
  have hi₀_pos : 0 < π₀ i₀ := by
    have hsum_le : (1 : ℝ) ≤ (d : ℝ) * π₀ i₀ := by
      rw [← sum_eq_one_of_mem_probSimplex hπ₀]
      calc ∑ k : Fin d, π₀ k ≤ ∑ _k : Fin d, π₀ i₀ :=
          Finset.sum_le_sum fun k _ ↦ hi₀_max k (Finset.mem_univ k)
        _ = (d : ℝ) * π₀ i₀ := by simp
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    nlinarith
  let t : ℝ := Δ / √12
  have hsqrt12_gt_two : (2 : ℝ) < √12 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have ht_pos : 0 < t := div_pos hΔ₀ (Real.sqrt_pos.mpr (by norm_num))
  have h2t_lt_one : 2 * t < 1 := by
    dsimp [t]; rw [← mul_div_assoc, div_lt_one (by linarith)]; linarith
  have ht_sq : 6 * t ^ 2 = Δ ^ 2 / 2 := by
    dsimp [t]; rw [div_pow, Real.sq_sqrt (by norm_num)]; ring
  by_cases hsecond : ∃ j : Fin d, j ≠ i₀ ∧ 0 < π₀ j
  · obtain ⟨j, hji₀, hj_pos⟩ := hsecond
    let ε : ℝ := min (min (π₀ i₀) (π₀ j)) ((1 - 2 * t) / 4)
    have hε_pos : 0 < ε := lt_min (lt_min hi₀_pos hj_pos) (by linarith)
    have hε_le_i₀ : ε ≤ π₀ i₀ := (min_le_left _ _).trans (min_le_left _ _)
    have hε_le_j : ε ≤ π₀ j := (min_le_left _ _).trans (min_le_right _ _)
    have hε_le_gap : ε ≤ (1 - 2 * t) / 4 := min_le_right _ _
    let t' : ℝ := t + ε
    have ht_lt_t' : t < t' := by dsimp [t']; linarith
    have h2t'_lt_one : 2 * t' < 1 := by dsimp [t']; linarith
    obtain ⟨π₀', hπ₀'_prob, hπ₀'_i₀, hπ₀'_j, _, hdist⟩ :=
      mass_rearrangement_aux hπ₀ hji₀.symm (by linarith) h2t'_lt_one
    have hai₀_nonneg : 0 ≤ max (t' - π₀ i₀) 0 := le_max_right _ _
    have haj_nonneg : 0 ≤ max (t' - π₀ j) 0 := le_max_right _ _
    have hai₀_le : max (t' - π₀ i₀) 0 ≤ t :=
      max_le (by dsimp [t']; linarith) ht_pos.le
    have haj_le : max (t' - π₀ j) 0 ≤ t :=
      max_le (by dsimp [t']; linarith) ht_pos.le
    have hai₀_sq : max (t' - π₀ i₀) 0 ^ 2 ≤ t ^ 2 := by nlinarith
    have haj_sq : max (t' - π₀ j) 0 ^ 2 ≤ t ^ 2 := by nlinarith
    have haij_prod : max (t' - π₀ i₀) 0 * max (t' - π₀ j) 0 ≤ t ^ 2 := by nlinarith
    have hdist' : dist π₀' π₀ ^ 2 ≤ Δ ^ 2 / 2 := by linarith
    exact ⟨π₀', i₀, j, hji₀.symm, hπ₀'_prob, hdist',
      ht_lt_t'.trans_le hπ₀'_i₀, ht_lt_t'.trans_le hπ₀'_j⟩
  · push Not at hsecond
    have hk_zero : ∀ k : Fin d, k ≠ i₀ → π₀ k = 0 := fun k hki₀ ↦
      le_antisymm (hsecond k hki₀) (coord_nonneg_of_mem_probSimplex hπ₀ k)
    have hi₀_eq_one : π₀ i₀ = 1 := by
      have h1 := sum_eq_one_of_mem_probSimplex hπ₀
      rw [← Finset.add_sum_erase Finset.univ (fun k ↦ π₀ k) (Finset.mem_univ i₀)] at h1
      have hrest : ∑ k ∈ Finset.univ.erase i₀, π₀ k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ hk_zero k (Finset.ne_of_mem_erase hk)
      linarith
    obtain ⟨j, hji₀⟩ := exists_ne i₀
    let ε : ℝ := min (t / 2) ((1 - 2 * t) / 4)
    have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
    have hε_le_half : ε ≤ t / 2 := min_le_left _ _
    have hε_le_gap : ε ≤ (1 - 2 * t) / 4 := min_le_right _ _
    let t' : ℝ := t + ε
    have ht_lt_t' : t < t' := by dsimp [t']; linarith
    have h2t'_lt_one : 2 * t' < 1 := by dsimp [t']; linarith
    obtain ⟨π₀', hπ₀'_prob, hπ₀'_i₀, hπ₀'_j, _, hdist⟩ :=
      mass_rearrangement_aux hπ₀ hji₀.symm (by linarith) h2t'_lt_one
    have hai₀_eq_zero : max (t' - π₀ i₀) 0 = 0 := by
      rw [hi₀_eq_one, max_eq_right (by linarith)]
    have haj_nonneg : 0 ≤ max (t' - π₀ j) 0 := le_max_right _ _
    have haj_le : max (t' - π₀ j) 0 ≤ (3 / 2 : ℝ) * t :=
      max_le (by rw [hk_zero j hji₀]; dsimp [t']; linarith) (by positivity)
    have haj_sq : max (t' - π₀ j) 0 ^ 2 ≤ (9 / 4 : ℝ) * t ^ 2 := by nlinarith
    have ht_sq_nonneg : 0 ≤ t ^ 2 := sq_nonneg t
    have hdist' : dist π₀' π₀ ^ 2 ≤ Δ ^ 2 / 2 := by
      rw [hai₀_eq_zero] at hdist
      linarith
    exact ⟨π₀', i₀, j, hji₀.symm, hπ₀'_prob, hdist',
      ht_lt_t'.trans_le hπ₀'_i₀, ht_lt_t'.trans_le hπ₀'_j⟩

/-- Strict open-simplex mass rearrangement lemma: for `d ≥ 2`, `π₀ ∈ probSimplexInt (Fin d)`,
and `0 ≤ Δ ≤ 1`, there exist `π₀' ∈ probSimplexInt (Fin d)` and distinct coordinates `i ≠ j`
with `dist π₀' π₀ ^ 2 ≤ Δ ^ 2 / 2`, `Δ / √12 < π₀' i`, and `Δ / √12 < π₀' j`. -/
theorem exists_mass_rearrangement_lt_of_probSimplexInt {d : ℕ} (hd : 2 ≤ d)
    {π₀ : EuclideanSpace ℝ (Fin d)} (hπ₀ : π₀ ∈ probSimplexInt (Fin d))
    {Δ : ℝ} (hΔ₀ : 0 ≤ Δ) (hΔ₁ : Δ ≤ 1) :
    ∃ (π₀' : EuclideanSpace ℝ (Fin d)) (i j : Fin d),
      i ≠ j ∧ π₀' ∈ probSimplexInt (Fin d) ∧ dist π₀' π₀ ^ 2 ≤ Δ ^ 2 / 2 ∧
      Δ / √12 < π₀' i ∧ Δ / √12 < π₀' j := by
  have hπ₀p : π₀ ∈ probSimplex (Fin d) := probSimplexInt_subset_probSimplex (Fin d) hπ₀
  have hπ₀_pos : ∀ k : Fin d, 0 < π₀ k := (mem_probSimplexInt_iff.mp hπ₀).2
  let i : Fin d := ⟨0, by omega⟩; let j : Fin d := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  let t : ℝ := Δ / √12
  have hsqrt12_gt_two : (2 : ℝ) < √12 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have ht_nonneg : 0 ≤ t := div_nonneg hΔ₀ (Real.sqrt_nonneg 12)
  have h2t_lt_one : 2 * t < 1 := by
    dsimp [t]; rw [← mul_div_assoc, div_lt_one (by linarith)]; linarith
  let ε : ℝ := min (min (π₀ i) (π₀ j)) ((1 - 2 * t) / 4)
  have hε_pos : 0 < ε := lt_min (lt_min (hπ₀_pos i) (hπ₀_pos j)) (by linarith)
  have hε_le_i : ε ≤ π₀ i := (min_le_left _ _).trans (min_le_left _ _)
  have hε_le_j : ε ≤ π₀ j := (min_le_left _ _).trans (min_le_right _ _)
  have hε_le_gap : ε ≤ (1 - 2 * t) / 4 := min_le_right _ _
  let t' : ℝ := t + ε
  have ht_lt_t' : t < t' := by dsimp [t']; linarith
  have h2t'_lt_one : 2 * t' < 1 := by dsimp [t']; linarith
  obtain ⟨π₀', hπ₀'_prob, hπ₀'_i, hπ₀'_j, hother, hdist⟩ :=
    mass_rearrangement_aux hπ₀p hij (by linarith) h2t'_lt_one
  have hπ₀'_pos : ∀ k : Fin d, 0 < π₀' k := fun k ↦ by
    by_cases hki : k = i
    · subst hki; exact (lt_of_le_of_lt ht_nonneg ht_lt_t').trans_le hπ₀'_i
    · by_cases hkj : k = j
      · subst hkj; exact (lt_of_le_of_lt ht_nonneg ht_lt_t').trans_le hπ₀'_j
      · obtain ⟨hscale, hr_lt_one⟩ := hother k hki hkj
        rw [← hscale]
        exact mul_pos (sub_pos.mpr hr_lt_one) (hπ₀_pos k)
  have hπ₀'_mem : π₀' ∈ probSimplexInt (Fin d) :=
    mem_probSimplexInt_iff.mpr ⟨hπ₀'_prob, hπ₀'_pos⟩
  have hai_nonneg : 0 ≤ max (t' - π₀ i) 0 := le_max_right _ _
  have haj_nonneg : 0 ≤ max (t' - π₀ j) 0 := le_max_right _ _
  have hai_le : max (t' - π₀ i) 0 ≤ t :=
    max_le (by dsimp [t']; linarith) ht_nonneg
  have haj_le : max (t' - π₀ j) 0 ≤ t :=
    max_le (by dsimp [t']; linarith) ht_nonneg
  have ht_sq : 6 * t ^ 2 = Δ ^ 2 / 2 := by
    dsimp [t]; rw [div_pow, Real.sq_sqrt (by norm_num)]; ring
  have hdist' : dist π₀' π₀ ^ 2 ≤ Δ ^ 2 / 2 := by
    nlinarith [hai_nonneg, haj_nonneg, hai_le, haj_le]
  exact ⟨π₀', i, j, hij, hπ₀'_mem, hdist', ht_lt_t'.trans_le hπ₀'_i,
    ht_lt_t'.trans_le hπ₀'_j⟩

/-- Two-point coordinate perturbation `p + τ (e_i - e_j)` in `EuclideanSpace ℝ (Fin d)`. -/
def twoPointPerturb {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) (i j : Fin d) (τ : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun k ↦ p k + (if k = i then τ else 0) - (if k = j then τ else 0)

/-- Unfolding formula for `twoPointPerturb`. -/
lemma twoPointPerturb_def {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) (i j : Fin d) (τ : ℝ) :
    twoPointPerturb p i j τ =
      WithLp.toLp 2 fun k ↦ p k + (if k = i then τ else 0) - (if k = j then τ else 0) := by rfl

/-- Coordinate evaluation of `twoPointPerturb`. -/
@[simp, grind =]
lemma twoPointPerturb_apply {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) (i j : Fin d) (τ : ℝ)
    (k : Fin d) :
    twoPointPerturb p i j τ k = p k + (if k = i then τ else 0) - (if k = j then τ else 0) := by rfl

/-- At `k = i` (with `i ≠ j`), `twoPointPerturb p i j τ i = p i + τ`. -/
lemma twoPointPerturb_self_left {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) {i j : Fin d}
    (hij : i ≠ j) (τ : ℝ) : twoPointPerturb p i j τ i = p i + τ := by simp [hij]

/-- At `k = j` (with `i ≠ j`), `twoPointPerturb p i j τ j = p j - τ`. -/
lemma twoPointPerturb_self_right {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) {i j : Fin d}
    (hij : i ≠ j) (τ : ℝ) : twoPointPerturb p i j τ j = p j - τ := by simp [hij.symm]

/-- At `k ∉ {i, j}`, `twoPointPerturb p i j τ k = p k`. -/
lemma twoPointPerturb_of_ne {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) {i j k : Fin d}
    (hki : k ≠ i) (hkj : k ≠ j) (τ : ℝ) : twoPointPerturb p i j τ k = p k := by simp [hki, hkj]

/-- Perturbing by `τ = 0` leaves `p` unchanged. -/
@[simp, grind =]
lemma twoPointPerturb_zero {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    twoPointPerturb p i j 0 = p := by ext k; simp

/-- When `p ∈ probSimplex (Fin d)`, `i ≠ j`, `-p i ≤ τ`, and `τ ≤ p j`,
`twoPointPerturb p i j τ ∈ probSimplex (Fin d)`. -/
lemma twoPointPerturb_mem_probSimplex {d : ℕ} {p : EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ probSimplex (Fin d)) {i j : Fin d} (hij : i ≠ j)
    {τ : ℝ} (hi : -p i ≤ τ) (hj : τ ≤ p j) :
    twoPointPerturb p i j τ ∈ probSimplex (Fin d) := by
  rw [mem_probSimplex_iff]; refine ⟨fun k ↦ ?_, ?_⟩
  · by_cases hki : k = i
    · subst hki; rw [twoPointPerturb_self_left p hij]; linarith
    · by_cases hkj : k = j
      · subst hkj; rw [twoPointPerturb_self_right p hij]; linarith
      · rw [twoPointPerturb_of_ne p hki hkj]; exact coord_nonneg_of_mem_probSimplex hp k
  · simp only [twoPointPerturb_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      sum_eq_one_of_mem_probSimplex hp, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring

/-- For `i ≠ j`, `dist (twoPointPerturb p i j τ) p ^ 2 = 2 * τ ^ 2`. -/
lemma dist_sq_twoPointPerturb_self {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) {i j : Fin d}
    (hij : i ≠ j) (τ : ℝ) : dist (twoPointPerturb p i j τ) p ^ 2 = 2 * τ ^ 2 := by
  rw [dist_sq_eq_sum_sq_sub, sum_eq_add_of_support_two hij _ fun k hki hkj ↦ by simp [hki, hkj]]
  simp [hij, hij.symm]; ring

/-- If `i ≠ j`, `0 ≤ Δ`, `dist p π₀ ^ 2 ≤ Δ ^ 2 / 2`, and `|τ| ≤ Δ / √32`, then
`twoPointPerturb p i j τ ∈ Metric.closedBall π₀ Δ`. -/
lemma twoPointPerturb_mem_closedBall {d : ℕ} {p π₀ : EuclideanSpace ℝ (Fin d)}
    {i j : Fin d} (hij : i ≠ j) {Δ τ : ℝ} (hΔ : 0 ≤ Δ)
    (hdist : dist p π₀ ^ 2 ≤ Δ ^ 2 / 2) (hτ : |τ| ≤ Δ / √32) :
    twoPointPerturb p i j τ ∈ Metric.closedBall π₀ Δ := by
  rw [Metric.mem_closedBall]
  have h1 : dist (twoPointPerturb p i j τ) p ≤ Δ / 4 := by
    rw [← Real.sqrt_sq dist_nonneg, ← Real.sqrt_sq (by positivity : 0 ≤ Δ / 4)]
    refine Real.sqrt_le_sqrt ?_
    rw [dist_sq_twoPointPerturb_self p hij]
    have hτ2 : τ ^ 2 ≤ (Δ / √32) ^ 2 := by
      rw [← sq_abs τ]; exact pow_le_pow_left₀ (abs_nonneg τ) hτ 2
    rw [div_pow, Real.sq_sqrt (by norm_num)] at hτ2; linarith
  have h2 : dist p π₀ ≤ (3 / 4 : ℝ) * Δ := by
    rw [← Real.sqrt_sq dist_nonneg, ← Real.sqrt_sq (by positivity : 0 ≤ (3 / 4 : ℝ) * Δ)]
    exact Real.sqrt_le_sqrt (hdist.trans (by nlinarith [sq_nonneg Δ]))
  linarith [dist_triangle (twoPointPerturb p i j τ) p π₀]

/-- Combined simplex and closed-ball membership for `twoPointPerturb p i j τ`. -/
lemma twoPointPerturb_mem_probSimplex_inter_closedBall {d : ℕ}
    {p π₀ : EuclideanSpace ℝ (Fin d)} (hp : p ∈ probSimplex (Fin d)) {i j : Fin d}
    (hij : i ≠ j) {Δ τ : ℝ} (hΔ : 0 ≤ Δ) (hdist : dist p π₀ ^ 2 ≤ Δ ^ 2 / 2)
    (hpi : Δ / √12 ≤ p i) (hpj : Δ / √12 ≤ p j) (hτ : |τ| ≤ Δ / √32) :
    twoPointPerturb p i j τ ∈ probSimplex (Fin d) ∩ Metric.closedBall π₀ Δ := by
  have hdiv_le : Δ / √32 ≤ Δ / √12 :=
    div_le_div_of_nonneg_left hΔ (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_le_sqrt (by norm_num))
  have hτ_bounds := abs_le.mp (hτ.trans hdiv_le)
  exact ⟨twoPointPerturb_mem_probSimplex hp hij (by linarith) (by linarith),
    twoPointPerturb_mem_closedBall hij hΔ hdist hτ⟩

/-- For `i ≠ j`, `dist (twoPointPerturb p i j τ) (twoPointPerturb p i j (-τ)) ^ 2 = 8 * τ ^ 2`. -/
lemma dist_sq_twoPointPerturb_neg {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) {i j : Fin d}
    (hij : i ≠ j) (τ : ℝ) :
    dist (twoPointPerturb p i j τ) (twoPointPerturb p i j (-τ)) ^ 2 = 8 * τ ^ 2 := by
  rw [dist_sq_eq_sum_sq_sub, sum_eq_add_of_support_two hij _ fun k hki hkj ↦ by simp [hki, hkj]]
  simp [hij, hij.symm]; ring

/-- KL divergence upper bound for symmetric two-point perturbations: for `i ≠ j`, `0 ≤ τ`,
`τ < p i`, and `τ < p j`,
`discreteKLDiv (twoPointPerturb p i j τ).ofLp (twoPointPerturb p i j (-τ)).ofLp ≤
4 * τ ^ 2 * (1 / (p i - τ) + 1 / (p j - τ))`. -/
theorem discreteKLDiv_twoPointPerturb_le {d : ℕ} (p : EuclideanSpace ℝ (Fin d))
    {i j : Fin d} (hij : i ≠ j) {τ : ℝ} (hτ : 0 ≤ τ) (hpi : τ < p i) (hpj : τ < p j) :
    discreteKLDiv (twoPointPerturb p i j τ).ofLp (twoPointPerturb p i j (-τ)).ofLp ≤
      4 * τ ^ 2 * (1 / (p i - τ) + 1 / (p j - τ)) := by
  rw [discreteKLDiv_eq_sum]
  let f : Fin d → ℝ := fun k ↦
    twoPointPerturb p i j τ k *
      Real.log (twoPointPerturb p i j τ k / twoPointPerturb p i j (-τ) k)
  have hf_split : ∑ k : Fin d, f k = f i + f j :=
    sum_eq_add_of_support_two hij f fun k hki hkj ↦ by
      simp only [f, twoPointPerturb_of_ne p hki hkj]; by_cases hpk : p k = 0 <;> simp [hpk]
  change ∑ k : Fin d, f k ≤ 4 * τ ^ 2 * (1 / (p i - τ) + 1 / (p j - τ))
  rw [hf_split]
  have hpi_sub : 0 < p i - τ := sub_pos.mpr hpi; have hpi_add : 0 < p i + τ := by linarith
  have hpj_sub : 0 < p j - τ := sub_pos.mpr hpj; have hpj_add : 0 < p j + τ := by linarith
  have hfi : f i ≤ 2 * τ + 4 * τ ^ 2 / (p i - τ) := by
    simp only [f, twoPointPerturb_self_left p hij]
    rw [show p i + -τ = p i - τ by ring]
    have hmul := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hpi_add hpi_sub)) hpi_add.le
    have halg : (p i + τ) * ((p i + τ) / (p i - τ) - 1) = 2 * τ + 4 * τ ^ 2 / (p i - τ) := by
      field_simp [hpi_sub.ne']; ring
    linarith
  have hfj : f j ≤ -2 * τ + 4 * τ ^ 2 / (p j - τ) := by
    simp only [f, twoPointPerturb_self_right p hij]
    rw [show p j - -τ = p j + τ by ring]
    have hmul := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hpj_sub hpj_add)) hpj_sub.le
    have halg : (p j - τ) * ((p j - τ) / (p j + τ) - 1) = -2 * τ + 4 * τ ^ 2 / (p j + τ) := by
      field_simp [hpj_add.ne']; ring
    have hdiv_le : 4 * τ ^ 2 / (p j + τ) ≤ 4 * τ ^ 2 / (p j - τ) :=
      div_le_div_of_nonneg_left (by positivity) hpj_sub (by linarith)
    linarith
  linarith [show 4 * τ ^ 2 / (p i - τ) + 4 * τ ^ 2 / (p j - τ) =
      4 * τ ^ 2 * (1 / (p i - τ) + 1 / (p j - τ)) by ring]

/-- Arithmetic margin bound `1 / 10 ≤ 1 / √12 - 1 / √32`. -/
lemma one_div_sqrt_twelve_sub_one_div_sqrt_thirty_two_ge :
    (1 / 10 : ℝ) ≤ 1 / √12 - 1 / √32 := by
  have h12 : √12 ≤ (7 / 2 : ℝ) := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h32 : (11 / 2 : ℝ) ≤ √32 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have h12_inv : (2 / 7 : ℝ) ≤ 1 / √12 :=
    (div_le_div_iff₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num))).mpr (by linarith)
  have h32_inv : 1 / √32 ≤ (2 / 11 : ℝ) :=
    (div_le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)).mpr (by linarith)
  linarith

private lemma delta_div_ten_le {Δ : ℝ} (hΔ : 0 ≤ Δ) : Δ / 10 ≤ Δ / √12 - Δ / √32 := by
  have := mul_le_mul_of_nonneg_left one_div_sqrt_twelve_sub_one_div_sqrt_thirty_two_ge hΔ
  linarith [div_eq_mul_one_div Δ 10, div_eq_mul_one_div Δ √12, div_eq_mul_one_div Δ √32]

/-- Simplified KL divergence upper bound for two-point perturbations: when `0 < Δ`,
`Δ / √12 ≤ p i`, `Δ / √12 ≤ p j`, and `0 ≤ τ ≤ Δ / √32`,
`discreteKLDiv (twoPointPerturb p i j τ).ofLp (twoPointPerturb p i j (-τ)).ofLp ≤
τ ^ 2 * (80 / Δ)`. -/
theorem discreteKLDiv_twoPointPerturb_le_div {d : ℕ} (p : EuclideanSpace ℝ (Fin d))
    {i j : Fin d} (hij : i ≠ j) {Δ τ : ℝ} (hΔ : 0 < Δ)
    (hpi : Δ / √12 ≤ p i) (hpj : Δ / √12 ≤ p j) (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ Δ / √32) :
    discreteKLDiv (twoPointPerturb p i j τ).ofLp (twoPointPerturb p i j (-τ)).ofLp ≤
      τ ^ 2 * (80 / Δ) := by
  have hΔ_margin := delta_div_ten_le hΔ.le
  have hΔ10_pos : 0 < Δ / 10 := by positivity
  have hinv_i : 1 / (p i - τ) ≤ 10 / Δ := by
    simpa [one_div_div] using one_div_le_one_div_of_le hΔ10_pos (by linarith : Δ / 10 ≤ p i - τ)
  have hinv_j : 1 / (p j - τ) ≤ 10 / Δ := by
    simpa [one_div_div] using one_div_le_one_div_of_le hΔ10_pos (by linarith : Δ / 10 ≤ p j - τ)
  calc
    discreteKLDiv (twoPointPerturb p i j τ).ofLp (twoPointPerturb p i j (-τ)).ofLp
      ≤ 4 * τ ^ 2 * (1 / (p i - τ) + 1 / (p j - τ)) :=
        discreteKLDiv_twoPointPerturb_le p hij hτ₀ (by linarith) (by linarith)
    _ ≤ 4 * τ ^ 2 * (10 / Δ + 10 / Δ) :=
        mul_le_mul_of_nonneg_left (add_le_add hinv_i hinv_j) (by positivity)
    _ = τ ^ 2 * (80 / Δ) := by ring

/-- Parametric Le Cam minimax lower bound on the closed local ball: for `d ≥ 2`,
`π₀ ∈ probSimplex (Fin d)`, `0 < Δ ≤ 1`, and `0 ≤ τ ≤ Δ / √32`,
`minimaxL2Risk (probSimplex (Fin d) ∩ Metric.closedBall π₀ Δ) ≥
τ ^ 2 * Real.exp (-n * τ ^ 2 * (80 / Δ))`. -/
theorem minimaxL2Risk_ge_tau_sq_mul_exp {d n : ℕ} (hd : 2 ≤ d)
    {π₀ : EuclideanSpace ℝ (Fin d)} (hπ₀ : π₀ ∈ probSimplex (Fin d))
    {Δ τ : ℝ} (hΔ₀ : 0 < Δ) (hΔ₁ : Δ ≤ 1) (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ Δ / √32) :
    minimaxL2Risk (n := n) (probSimplex (Fin d) ∩ Metric.closedBall π₀ Δ) ≥
      τ ^ 2 * Real.exp (-(n : ℝ) * τ ^ 2 * (80 / Δ)) := by
  obtain ⟨π₀', i, j, hij, hπ₀', hdist, hpi, hpj⟩ :=
    exists_mass_rearrangement hd hπ₀ hΔ₀.le hΔ₁
  have hτ_abs : |τ| ≤ Δ / √32 := by rw [abs_of_nonneg hτ₀]; exact hτ₁
  have hp_mem := twoPointPerturb_mem_probSimplex_inter_closedBall hπ₀' hij hΔ₀.le hdist
    hpi hpj hτ_abs (π₀ := π₀)
  have hq_mem := twoPointPerturb_mem_probSimplex_inter_closedBall hπ₀' hij hΔ₀.le hdist
    hpi hpj (by rwa [abs_neg]) (π₀ := π₀)
  have hΔ_margin := delta_div_ten_le hΔ₀.le
  have hpq_pos : ∀ k : Fin d,
      0 < twoPointPerturb π₀' i j τ k → 0 < twoPointPerturb π₀' i j (-τ) k := fun k hk ↦ by
    by_cases hki : k = i
    · subst hki; rw [twoPointPerturb_self_left π₀' hij]; linarith
    · by_cases hkj : k = j
      · subst hkj; rw [twoPointPerturb_self_right π₀' hij]; linarith
      · rw [twoPointPerturb_of_ne π₀' hki hkj] at hk ⊢; exact hk
  have hkl_bridge := minimaxL2Risk_ge_lecam_kl (n := n) Set.inter_subset_left hp_mem hq_mem hpq_pos
  rw [dist_sq_twoPointPerturb_neg π₀' hij τ] at hkl_bridge
  have hexp_ge := Real.exp_le_exp.mpr (by
    have hkl_ub := discreteKLDiv_twoPointPerturb_le_div π₀' hij hΔ₀ hpi hpj hτ₀ hτ₁
    nlinarith [mul_le_mul_of_nonneg_left hkl_ub (Nat.cast_nonneg n)] :
    -(n : ℝ) * τ ^ 2 * (80 / Δ) ≤ -(n : ℝ) *
      discreteKLDiv (twoPointPerturb π₀' i j τ).ofLp (twoPointPerturb π₀' i j (-τ)).ofLp)
  linarith [mul_le_mul_of_nonneg_left hexp_ge (sq_nonneg τ)]

/-- Dimension-independent Le Cam minimax lower bound on the closed local ball: for `d ≥ 2`,
`n > 0`, `π₀ ∈ probSimplex (Fin d)`, and `0 ≤ Δ ≤ 1`,
`minimaxL2Risk (probSimplex (Fin d) ∩ Metric.closedBall π₀ Δ) ≥
min (Δ ^ 2 / 32) (Δ / (100 * n)) * Real.exp (-(4 / 5))`. -/
theorem minimaxL2Risk_ge_lecam {d n : ℕ} (hd : 2 ≤ d) (hn : 0 < n)
    {π₀ : EuclideanSpace ℝ (Fin d)} (hπ₀ : π₀ ∈ probSimplex (Fin d))
    {Δ : ℝ} (hΔ₀ : 0 ≤ Δ) (hΔ₁ : Δ ≤ 1) :
    minimaxL2Risk (n := n) (probSimplex (Fin d) ∩ Metric.closedBall π₀ Δ) ≥
      min (Δ ^ 2 / 32) (Δ / (100 * (n : ℝ))) * Real.exp (-(4 / 5 : ℝ)) := by
  rcases eq_or_lt_of_le hΔ₀ with rfl | hΔ_pos
  · simpa using minimaxL2Risk_nonneg (n := n)
      (S := probSimplex (Fin d) ∩ Metric.closedBall π₀ 0) Set.inter_subset_left
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    let τ : ℝ := min (Δ / √32) ((1 / 10 : ℝ) * √(Δ / (n : ℝ)))
    have hmain := minimaxL2Risk_ge_tau_sq_mul_exp (n := n) (τ := τ) hd hπ₀ hΔ_pos hΔ₁
      (le_min (by positivity) (by positivity)) (min_le_left _ _)
    have hτ_sq_eq : τ ^ 2 = min (Δ ^ 2 / 32) (Δ / (100 * (n : ℝ))) := by
      have h1 : (Δ / √32) ^ 2 = Δ ^ 2 / 32 := by rw [div_pow, Real.sq_sqrt (by norm_num)]
      have h2 : ((1 / 10 : ℝ) * √(Δ / (n : ℝ))) ^ 2 = Δ / (100 * (n : ℝ)) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      rcases le_total (Δ / √32) ((1 / 10 : ℝ) * √(Δ / (n : ℝ))) with hle | hle
      · rw [← h1, ← h2, min_eq_left (pow_le_pow_left₀ (by positivity) hle 2)]
        dsimp [τ]; rw [min_eq_left hle]
      · rw [← h1, ← h2, min_eq_right (pow_le_pow_left₀ (by positivity) hle 2)]
        dsimp [τ]; rw [min_eq_right hle]
    have hexp_le : (n : ℝ) * τ ^ 2 * (80 / Δ) ≤ (4 / 5 : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hτ_sq_eq ▸ min_le_right _ _) hn_pos.le)
        (by positivity : 0 ≤ 80 / Δ)
      have hsimp : (n : ℝ) * (Δ / (100 * (n : ℝ))) * (80 / Δ) = (4 / 5 : ℝ) := by
        field_simp [hn_pos.ne', hΔ_pos.ne']; ring
      linarith
    calc min (Δ ^ 2 / 32) (Δ / (100 * (n : ℝ))) * Real.exp (-(4 / 5 : ℝ))
        = τ ^ 2 * Real.exp (-(4 / 5 : ℝ)) := by rw [hτ_sq_eq]
      _ ≤ τ ^ 2 * Real.exp (-(n : ℝ) * τ ^ 2 * (80 / Δ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (sq_nonneg τ)
      _ ≤ minimaxL2Risk (n := n) (probSimplex (Fin d) ∩ Metric.closedBall π₀ Δ) := hmain

/-- Dimension-independent Le Cam minimax lower bound on the open-simplex local ball: for `d ≥ 2`,
`n > 0`, `π₀ ∈ probSimplex (Fin d)`, and `0 ≤ Δ ≤ 1`,
`minimaxL2Risk (probSimplexInt (Fin d) ∩ Metric.closedBall π₀ Δ) ≥
min (Δ ^ 2 / 32) (Δ / (100 * n)) * Real.exp (-(4 / 5))`. -/
theorem minimaxL2Risk_open_ge_lecam {d n : ℕ} (hd : 2 ≤ d) (hn : 0 < n)
    {π₀ : EuclideanSpace ℝ (Fin d)} (hπ₀ : π₀ ∈ probSimplex (Fin d))
    {Δ : ℝ} (hΔ₀ : 0 ≤ Δ) (hΔ₁ : Δ ≤ 1) :
    minimaxL2Risk (n := n) (probSimplexInt (Fin d) ∩ Metric.closedBall π₀ Δ) ≥
      min (Δ ^ 2 / 32) (Δ / (100 * (n : ℝ))) * Real.exp (-(4 / 5 : ℝ)) := by
  rw [minimaxL2Risk_probSimplexInt_eq_probSimplex hπ₀ hΔ₀]
  exact minimaxL2Risk_ge_lecam hd hn hπ₀ hΔ₀ hΔ₁

end MassRearrangementAndLowerBound

end Papers.arxiv_2601_08535
