module
/-
Source paper attribution (adapted work):
Authors: Jinglong Zhao
Title: "Optimal Control Variates for Survey Sampling and Causal Inference"
Source: arXiv:2608.15333 (v2), https://arxiv.org/abs/2608.15333v2
Copyright: Copyright (c) 2026 Jinglong Zhao. Retained under CC BY 4.0.
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided on an "AS IS" and "AS AVAILABLE" basis without
  warranties or conditions of any kind (see Section 5 of CC BY 4.0).
Adaptation notice: This Lean 4 file is an AI-generated formalization adapted from the
  source paper above. Modifications: translated informal mathematical definitions,
  statements, and proofs into Lean 4 syntax, types, and proof terms.
Non-endorsement: Nothing in this adaptation constitutes or implies permission to assert
  or imply that the original author(s) or licensor endorse, sponsor, or are connected
  with this adaptation or its use.
-/

public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import PaperLib.Probability.SteinMethod.ExchangeablePair.NormalBound
public import Mathlib.Probability.Moments.Variance
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence

import PaperLib.Probability.SteinMethod.NormalEquation.Regularity
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Dependency Neighborhoods, Multilinear Moment Bounds, and Stein Normal Approximation

This module formalizes dependency neighborhoods for collections of random variables,
combinatorial multilinear moment bounds (bilinear, quadratic, trilinear, and fourth-order product
expectations) under dependency-neighborhood sparsity, and the `1`-Wasserstein central limit theorem
for dependency neighborhoods via Charles Stein's normal equation (`arXiv:2608.15333v2`) under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_15333.HasDependencyNeighborhoods`: dependency neighborhood structure on a
  family of random variables `W : ι → Ω → α` with neighborhoods `N : ι → Finset ι`.
* `Papers.arxiv_2608_15333.HasDependencyNeighborhoods.comp`,
  `Papers.arxiv_2608_15333.HasDependencyNeighborhoods.of_iIndepFun`,
  `Papers.arxiv_2608_15333.HasDependencyNeighborhoods.indepFun_of_not_mem`,
  `Papers.arxiv_2608_15333.HasDependencyNeighborhoods.indepFun_prod_of_disjoint`,
  `Papers.arxiv_2608_15333.HasDependencyNeighborhoods.integral_mul_eq_zero_of_not_mem`,
  `Papers.arxiv_2608_15333.HasDependencyNeighborhoods.integral_mul_prod_eq_zero_of_not_mem`:
  invariance under coordinatewise measurable transformations, instantiation from mutual
  independence, and vanishing of factorized cross-moments outside a dependency neighborhood.
* `Papers.arxiv_2608_15333.HasDependencyNeighborhoods.sum_abs_integral_mul_le`,
  `Papers.arxiv_2608_15333.HasDependencyNeighborhoods.abs_integral_bilinear_le`,
  `Papers.arxiv_2608_15333.HasDependencyNeighborhoods.integral_linear_sq_le`,
  `Papers.arxiv_2608_15333.HasDependencyNeighborhoods.abs_integral_trilinear_le`,
  `Papers.arxiv_2608_15333.HasDependencyNeighborhoods.integral_quadrilinear_sq_mul_sq_le`:
  combinatorial multilinear moment bounds under bounded dependency-neighborhood degree.
* `Papers.arxiv_2608_15333.wassersteinEDist_dependencyNeighborhood_clt`,
  `Papers.arxiv_2608_15333.tendstoInDistribution_of_wassersteinEDist_one_le`:
  Ross's `1`-Wasserstein normal approximation bound under dependency neighborhoods and its weak
  convergence corollary.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2608.15333v2`):
* Definition 1 (`main.tex:310`):
  `Papers.arxiv_2608_15333.HasDependencyNeighborhoods`.
* Lemma EC.2 (`main.tex:2201`):
  `Papers.arxiv_2608_15333.wassersteinEDist_dependencyNeighborhood_clt`,
  `Papers.arxiv_2608_15333.tendstoInDistribution_of_wassersteinEDist_one_le`.
* Combinatorial moment bounds used in Theorems 1, 3, and EC.1:
  `Papers.arxiv_2608_15333.HasDependencyNeighborhoods.sum_abs_integral_mul_le`,
  `Papers.arxiv_2608_15333.HasDependencyNeighborhoods.abs_integral_bilinear_le`,
  `Papers.arxiv_2608_15333.HasDependencyNeighborhoods.integral_linear_sq_le`,
  `Papers.arxiv_2608_15333.HasDependencyNeighborhoods.abs_integral_trilinear_le`,
  `Papers.arxiv_2608_15333.HasDependencyNeighborhoods.integral_quadrilinear_sq_mul_sq_le`.

## Formalization notes

* Definition 1 states singleton neighborhood independence
  `W_i ⊥ {W_j}_{j ∉ N_i}` alone, whereas Lemma EC.2 (`main.tex:2201`, citing
  Ross 2011) and the asymptotic normality claims of Theorems 1, 3, and EC.1 also require reflexive
  symmetric neighborhoods and pairwise neighborhood independence
  `(W_i, W_j) ⊥ {W_k}_{k ∉ N_i ∪ N_j}` (`indep_pair_compl`); see
  `Papers/arxiv_2608_15333/README.md` (`## Formalization Notes`) and
  `exists_singletonIndep_not_clt_counterexample` in `ControlVariateAsymptotics.lean`.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2608_15333

/-! ### 1. Dependency Neighborhoods and Factorized Cross-Moment Vanishing -/

/-- A collection of random variables `{W_i}_{i ∈ ι}` on `(Ω, P)` has dependency neighborhoods
`N : ι → Finset ι` if each `W_i` is measurable, `i ∈ N i`, `N` is symmetric (`j ∈ N i ↔ i ∈ N j`),
each `W_i` is independent of `{W_j}_{j ∉ N i}`, and each pair `(W_i, W_j)` is independent of
`{W_k}_{k ∉ N i ∪ N j}`. -/
structure HasDependencyNeighborhoods {Ω ι α : Type*} [MeasurableSpace Ω]
    [DecidableEq ι] [MeasurableSpace α] (P : Measure Ω) (W : ι → Ω → α)
    (N : ι → Finset ι) : Prop where
  measurable : ∀ i, Measurable (W i)
  self_mem : ∀ i, i ∈ N i
  symm : ∀ i j, j ∈ N i ↔ i ∈ N j
  indep_compl : ∀ i, IndepFun (W i) (fun ω (j : {j : ι // j ∉ N i}) ↦ W j.1 ω) P
  indep_pair_compl : ∀ i j,
    IndepFun (fun ω ↦ (W i ω, W j ω))
      (fun ω (k : {k : ι // k ∉ N i ∪ N j}) ↦ W k.1 ω) P

namespace HasDependencyNeighborhoods

variable {Ω ι α β : Type*} [MeasurableSpace Ω] [DecidableEq ι]
  [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω}
  {W : ι → Ω → α} {N : ι → Finset ι}

/-- Coordinatewise composition of random variables with measurable functions preserves
`HasDependencyNeighborhoods` with the same neighborhood structure `N`. -/
theorem comp (h : HasDependencyNeighborhoods P W N) {g : ι → α → β}
    (hg : ∀ i, Measurable (g i)) :
    HasDependencyNeighborhoods P (fun i ω ↦ g i (W i ω)) N where
  measurable i := (hg i).comp (h.measurable i)
  self_mem := h.self_mem
  symm := h.symm
  indep_compl i :=
    (h.indep_compl i).comp (hg i)
      (measurable_pi_iff.mpr fun (j : {j : ι // j ∉ N i}) ↦
        (hg j.1).comp (measurable_pi_apply j))
  indep_pair_compl i j :=
    (h.indep_pair_compl i j).comp ((hg i).prodMap (hg j))
      (measurable_pi_iff.mpr fun (k : {k : ι // k ∉ N i ∪ N j}) ↦
        (hg k.1).comp (measurable_pi_apply k))

/-- Any mutually independent family of measurable random variables has singleton dependency
neighborhoods `N i = {i}`. -/
theorem of_iIndepFun (hindep : iIndepFun W P) (hmeas : ∀ i, Measurable (W i)) :
    HasDependencyNeighborhoods P W (fun i ↦ {i}) where
  measurable := hmeas
  self_mem i := Finset.mem_singleton_self i
  symm i j := by simp only [Finset.mem_singleton, eq_comm]
  indep_compl i := by
    have hdisj : Disjoint ({i} : Set ι) {j : ι | j ∉ ({i} : Finset ι)} :=
      Set.disjoint_left.mpr fun x hx hnx ↦ hnx (Finset.mem_singleton.mpr hx)
    have hset := hindep.indepFun_set ({i} : Set ι) {j : ι | j ∉ ({i} : Finset ι)} hdisj hmeas
    exact hset.comp (measurable_pi_apply (⟨i, Set.mem_singleton i⟩ : ({i} : Set ι))) measurable_id
  indep_pair_compl i j := by
    have hdisj : Disjoint ({i, j} : Set ι) {k : ι | k ∉ ({i} ∪ {j} : Finset ι)} :=
      Set.disjoint_left.mpr fun x hx hnx ↦ hnx (by
        simp only [Finset.mem_union, Finset.mem_singleton]
        exact hx)
    have hset :=
      hindep.indepFun_set ({i, j} : Set ι) {k : ι | k ∉ ({i} ∪ {j} : Finset ι)} hdisj hmeas
    exact hset.comp
      ((measurable_pi_apply (⟨i, Or.inl rfl⟩ : ({i, j} : Set ι))).prodMk
        (measurable_pi_apply (⟨j, Or.inr rfl⟩ : ({i, j} : Set ι))))
      measurable_id

/-- If `j ∉ N i`, then `W i` and `W j` are independent. -/
theorem indepFun_of_not_mem (h : HasDependencyNeighborhoods P W N) {i j : ι} (hj : j ∉ N i) :
    IndepFun (W i) (W j) P :=
  (h.indep_compl i).comp measurable_id (measurable_pi_apply (⟨j, hj⟩ : {k : ι // k ∉ N i}))

/-- If `k ∉ N i ∪ N j` and `l ∉ N i ∪ N j`, then `(W i, W j)` and `(W k, W l)` are independent. -/
theorem indepFun_prod_of_disjoint (h : HasDependencyNeighborhoods P W N) {i j k l : ι}
    (hk : k ∉ N i ∪ N j) (hl : l ∉ N i ∪ N j) :
    IndepFun (fun ω ↦ (W i ω, W j ω)) (fun ω ↦ (W k ω, W l ω)) P :=
  (h.indep_pair_compl i j).comp measurable_id
    ((measurable_pi_apply (⟨k, hk⟩ : {m : ι // m ∉ N i ∪ N j})).prodMk
      (measurable_pi_apply (⟨l, hl⟩ : {m : ι // m ∉ N i ∪ N j})))

/-- If `ξ` has dependency neighborhoods `N`, `∫ ω, ξ i ω ∂P = 0`, and `j ∉ N i`, then
`∫ ω, ξ i ω * ξ j ω ∂P = 0`. -/
theorem integral_mul_eq_zero_of_not_mem {ξ : ι → Ω → ℝ}
    (h : HasDependencyNeighborhoods P ξ N) {i j : ι}
    (hmean : ∫ ω, ξ i ω ∂P = 0) (hj : j ∉ N i) :
    ∫ ω, ξ i ω * ξ j ω ∂P = 0 := by
  rw [(h.indepFun_of_not_mem hj).integral_fun_mul_eq_mul_integral
    (h.measurable i).aestronglyMeasurable (h.measurable j).aestronglyMeasurable, hmean, zero_mul]

/-- If `ξ` has dependency neighborhoods `N`, `∫ ω, ξ u ω ∂P = 0`, and every index `idx a` (`a ∈ s`)
lies outside `N u`, then `ξ u` is independent of `∏ a ∈ s, ξ (idx a)` and
`∫ ω, ξ u ω * (∏ a ∈ s, ξ (idx a) ω) ∂P = 0`. -/
theorem integral_mul_prod_eq_zero_of_not_mem {γ : Type*} {ξ : ι → Ω → ℝ}
    (h : HasDependencyNeighborhoods P ξ N) {u : ι} (hmean : ∫ ω, ξ u ω ∂P = 0)
    (s : Finset γ) (idx : γ → ι) (hs : ∀ a ∈ s, idx a ∉ N u) :
    ∫ ω, ξ u ω * (∏ a ∈ s, ξ (idx a) ω) ∂P = 0 := by
  let φ : ({j : ι // j ∉ N u} → ℝ) → ℝ :=
    fun f ↦ ∏ a ∈ s.attach, f ⟨idx a.1, hs a.1 a.2⟩
  have hφ_meas : Measurable φ :=
    Finset.measurable_prod s.attach fun a _ ↦
      measurable_pi_apply (⟨idx a.1, hs a.1 a.2⟩ : {j : ι // j ∉ N u})
  have hindep : IndepFun (ξ u) (fun ω ↦ ∏ a ∈ s, ξ (idx a) ω) P := by
    have hcomp := (h.indep_compl u).comp measurable_id hφ_meas
    refine hcomp.congr EventuallyEq.rfl (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Function.comp_def, φ]
    exact Finset.prod_attach s fun a ↦ ξ (idx a) ω
  have hprod_meas : Measurable (fun ω ↦ ∏ a ∈ s, ξ (idx a) ω) :=
    Finset.measurable_prod s fun a _ ↦ h.measurable (idx a)
  rw [hindep.integral_fun_mul_eq_mul_integral (h.measurable u).aestronglyMeasurable
    hprod_meas.aestronglyMeasurable, hmean, zero_mul]

/-! ### 2. Combinatorial Multilinear Moment Bounds under Dependency Neighborhoods -/

section MultilinearBounds

variable {ξ : ι → Ω → ℝ} {D : ℝ}

private lemma abs_mul_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]; exact (mul_le_mul ha hb (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)

private lemma integrable_mul_of_bdd_one [IsProbabilityMeasure P]
    (h : HasDependencyNeighborhoods P ξ N) (hbdd : ∀ i ω, |ξ i ω| ≤ 1) (i j : ι) :
    Integrable (fun ω ↦ ξ i ω * ξ j ω) P :=
  Integrable.of_bound ((h.measurable i).mul (h.measurable j)).aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ by
      simp only [Real.norm_eq_abs]; exact abs_mul_le_one (hbdd i ω) (hbdd j ω))

omit [DecidableEq ι] in
private lemma abs_integral_mul_le_one [IsProbabilityMeasure P]
    (hbdd : ∀ i ω, |ξ i ω| ≤ 1) (i j : ι) :
    |∫ ω, ξ i ω * ξ j ω ∂P| ≤ 1 := by
  refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (integrable_const (1 : ℝ)) (Eventually.of_forall fun ω ↦ ?_)).trans (by simp [probReal_univ])
  simp only [Real.norm_eq_abs]; exact abs_mul_le_one (hbdd i ω) (hbdd j ω)

/-- Under `HasDependencyNeighborhoods P ξ N` with `|ξ i ω| ≤ 1`, `∫ ω, ξ i ω ∂P = 0`, and
`((N i).card : ℝ) ≤ D`, the sum of absolute pairwise covariances satisfies
`∑ i : ι, ∑ j : ι, |∫ ω, ξ i ω * ξ j ω ∂P| ≤ (Fintype.card ι : ℝ) * D`. -/
theorem sum_abs_integral_mul_le [Fintype ι] [IsProbabilityMeasure P]
    (h : HasDependencyNeighborhoods P ξ N)
    (hmean : ∀ i, ∫ ω, ξ i ω ∂P = 0) (hbdd : ∀ i ω, |ξ i ω| ≤ 1)
    (hcard : ∀ i, ((N i).card : ℝ) ≤ D) :
    ∑ i : ι, ∑ j : ι, |∫ ω, ξ i ω * ξ j ω ∂P| ≤ (Fintype.card ι : ℝ) * D := by
  have hrow (i : ι) : ∑ j : ι, |∫ ω, ξ i ω * ξ j ω ∂P| ≤ D := by
    have hsub : ∑ j : ι, |∫ ω, ξ i ω * ξ j ω ∂P| = ∑ j ∈ N i, |∫ ω, ξ i ω * ξ j ω ∂P| := by
      refine (Finset.sum_subset (Finset.subset_univ (N i)) fun j _ hj ↦ ?_).symm
      rw [h.integral_mul_eq_zero_of_not_mem (hmean i) hj, abs_zero]
    rw [hsub]
    calc ∑ j ∈ N i, |∫ ω, ξ i ω * ξ j ω ∂P|
        ≤ ∑ _j ∈ N i, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ abs_integral_mul_le_one hbdd i j
      _ = ((N i).card : ℝ) := by simp
      _ ≤ D := hcard i
  calc ∑ i : ι, ∑ j : ι, |∫ ω, ξ i ω * ξ j ω ∂P|
      ≤ ∑ _i : ι, D := Finset.sum_le_sum fun i _ ↦ hrow i
    _ = (Fintype.card ι : ℝ) * D := by simp

/-- Bilinear expectation bound under dependency neighborhoods: if `|u i| ≤ U` and `|v i| ≤ V`, then
`|∫ ω, (∑ i, u i * ξ i ω) * (∑ j, v j * ξ j ω) ∂P| ≤ (Fintype.card ι : ℝ) * D * U * V`. -/
theorem abs_integral_bilinear_le [Fintype ι] [IsProbabilityMeasure P]
    (h : HasDependencyNeighborhoods P ξ N)
    (hmean : ∀ i, ∫ ω, ξ i ω ∂P = 0) (hbdd : ∀ i ω, |ξ i ω| ≤ 1)
    (hcard : ∀ i, ((N i).card : ℝ) ≤ D) {u v : ι → ℝ} {U V : ℝ}
    (hu : ∀ i, |u i| ≤ U) (hv : ∀ i, |v i| ≤ V) :
    |∫ ω, (∑ i, u i * ξ i ω) * (∑ j, v j * ξ j ω) ∂P| ≤
      (Fintype.card ι : ℝ) * D * U * V := by
  rcases isEmpty_or_nonempty ι with h_empty | h_ne
  · simp [Fintype.card_eq_zero]
  · obtain ⟨i₀⟩ := h_ne
    have hU : 0 ≤ U := (abs_nonneg _).trans (hu i₀)
    have hV : 0 ≤ V := (abs_nonneg _).trans (hv i₀)
    have hexp (ω : Ω) : (∑ i, u i * ξ i ω) * (∑ j, v j * ξ j ω) =
        ∑ i : ι, ∑ j : ι, (u i * v j) * (ξ i ω * ξ j ω) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hexp]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (integrable_mul_of_bdd_one h hbdd i j).const_mul (u i * v j)]
    calc |∑ i : ι, ∫ ω, ∑ j : ι, (u i * v j) * (ξ i ω * ξ j ω) ∂P|
        ≤ ∑ i : ι, |∫ ω, ∑ j : ι, (u i * v j) * (ξ i ω * ξ j ω) ∂P| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : ι, ∑ j : ι, U * V * |∫ ω, ξ i ω * ξ j ω ∂P| := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [integral_finsetSum _ fun j _ ↦
            (integrable_mul_of_bdd_one h hbdd i j).const_mul (u i * v j)]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [integral_const_mul, abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (hu i) (hv j) (abs_nonneg _) hU) (abs_nonneg _)
      _ = U * V * ∑ i : ι, ∑ j : ι, |∫ ω, ξ i ω * ξ j ω ∂P| := by simp_rw [← Finset.mul_sum]
      _ ≤ U * V * ((Fintype.card ι : ℝ) * D) :=
          mul_le_mul_of_nonneg_left (h.sum_abs_integral_mul_le hmean hbdd hcard) (mul_nonneg hU hV)
      _ = (Fintype.card ι : ℝ) * D * U * V := by ring

/-- Second moment bound for a linear combination `∑ i, u i * ξ i ω` under dependency neighborhoods:
if `|u i| ≤ U`, then `∫ ω, (∑ i, u i * ξ i ω) ^ 2 ∂P ≤ (Fintype.card ι : ℝ) * D * U ^ 2`. -/
theorem integral_linear_sq_le [Fintype ι] [IsProbabilityMeasure P]
    (h : HasDependencyNeighborhoods P ξ N)
    (hmean : ∀ i, ∫ ω, ξ i ω ∂P = 0) (hbdd : ∀ i ω, |ξ i ω| ≤ 1)
    (hcard : ∀ i, ((N i).card : ℝ) ≤ D) {u : ι → ℝ} {U : ℝ} (hu : ∀ i, |u i| ≤ U) :
    ∫ ω, (∑ i, u i * ξ i ω) ^ 2 ∂P ≤ (Fintype.card ι : ℝ) * D * U ^ 2 := by
  simp_rw [sq]
  exact ((le_abs_self _).trans (h.abs_integral_bilinear_le hmean hbdd hcard hu hu)).trans_eq
    (by ring)

private lemma integrable_triple_of_bdd_one [IsProbabilityMeasure P]
    (h : HasDependencyNeighborhoods P ξ N) (hbdd : ∀ i ω, |ξ i ω| ≤ 1) (i j k : ι) :
    Integrable (fun ω ↦ ξ i ω * ξ j ω * ξ k ω) P :=
  Integrable.of_bound
    (((h.measurable i).mul (h.measurable j)).mul (h.measurable k)).aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ by
      simp only [Real.norm_eq_abs]
      exact abs_mul_le_one (abs_mul_le_one (hbdd i ω) (hbdd j ω)) (hbdd k ω))

omit [DecidableEq ι] in
private lemma abs_integral_triple_le_one [IsProbabilityMeasure P]
    (hbdd : ∀ i ω, |ξ i ω| ≤ 1) (i j k : ι) :
    |∫ ω, ξ i ω * ξ j ω * ξ k ω ∂P| ≤ 1 := by
  refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (integrable_const (1 : ℝ)) (Eventually.of_forall fun ω ↦ ?_)).trans (by simp [probReal_univ])
  simp only [Real.norm_eq_abs]
  exact abs_mul_le_one (abs_mul_le_one (hbdd i ω) (hbdd j ω)) (hbdd k ω)

private lemma integral_triple_eq_zero_of_not_mem (h : HasDependencyNeighborhoods P ξ N)
    (hmean : ∀ i, ∫ ω, ξ i ω ∂P = 0) {i j k : ι} (hj : j ∉ N i) (hk : k ∉ N i) :
    ∫ ω, ξ i ω * ξ j ω * ξ k ω ∂P = 0 := by
  have hprod := h.integral_mul_prod_eq_zero_of_not_mem (hmean i) (Finset.univ : Finset (Fin 2))
    ![j, k] (fun a _ ↦ by fin_cases a <;> assumption)
  refine (integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)).trans hprod
  rw [Fin.prod_univ_two]; simp [mul_assoc]

private lemma sum_abs_integral_triple_le [Fintype ι] [IsProbabilityMeasure P]
    (h : HasDependencyNeighborhoods P ξ N)
    (hmean : ∀ i, ∫ ω, ξ i ω ∂P = 0) (hbdd : ∀ i ω, |ξ i ω| ≤ 1)
    (hcard : ∀ i, ((N i).card : ℝ) ≤ D) :
    ∑ i : ι, ∑ j : ι, ∑ k : ι, |∫ ω, ξ i ω * ξ j ω * ξ k ω ∂P| ≤
      4 * (Fintype.card ι : ℝ) * D ^ 2 := by
  rcases isEmpty_or_nonempty ι with h_empty | h_ne
  · simp [Fintype.card_eq_zero]
  · obtain ⟨i₀⟩ := h_ne
    have hD : 0 ≤ D := (Nat.cast_nonneg _).trans (hcard i₀)
    have hpt (i j k : ι) : |∫ ω, ξ i ω * ξ j ω * ξ k ω ∂P| ≤
        (if j ∈ N i then if k ∈ N i ∪ N j then (1 : ℝ) else 0 else 0) +
          (if k ∈ N i then if j ∈ N k then (1 : ℝ) else 0 else 0) := by
      by_cases hji : j ∈ N i
      · by_cases hk : k ∈ N i ∪ N j
        · rw [ite_eq_left hji, ite_eq_left hk]
          linarith [abs_integral_triple_le_one (P := P) hbdd i j k,
            show (0 : ℝ) ≤ if k ∈ N i then if j ∈ N k then 1 else 0 else 0 by
              split_ifs <;> norm_num]
        · have hik : i ∉ N k :=
            fun h1 ↦ hk (Finset.mem_union_left _ ((h.symm i k).mpr h1))
          have hjk : j ∉ N k :=
            fun h2 ↦ hk (Finset.mem_union_right _ ((h.symm j k).mpr h2))
          have hzero : ∫ ω, ξ i ω * ξ j ω * ξ k ω ∂P = 0 := by
            rw [show (fun ω ↦ ξ i ω * ξ j ω * ξ k ω) = (fun ω ↦ ξ k ω * ξ i ω * ξ j ω) by
              ext ω; ring]
            exact integral_triple_eq_zero_of_not_mem h hmean hik hjk
          rw [hzero, abs_zero]; positivity
      · by_cases hki : k ∈ N i
        · by_cases hjk : j ∈ N k
          · rw [ite_eq_right hji, ite_eq_left hki, ite_eq_left hjk, zero_add]
            exact abs_integral_triple_le_one hbdd i j k
          · have hij : i ∉ N j := fun h1 ↦ hji ((h.symm i j).mpr h1)
            have hkj : k ∉ N j := fun h2 ↦ hjk ((h.symm k j).mpr h2)
            have hzero : ∫ ω, ξ i ω * ξ j ω * ξ k ω ∂P = 0 := by
              rw [show (fun ω ↦ ξ i ω * ξ j ω * ξ k ω) = (fun ω ↦ ξ j ω * ξ i ω * ξ k ω) by
                ext ω; ring]
              exact integral_triple_eq_zero_of_not_mem h hmean hij hkj
            rw [hzero, abs_zero]; positivity
        · rw [integral_triple_eq_zero_of_not_mem h hmean hji hki, abs_zero]; positivity
    have hrow (i : ι) : ∑ j : ι, ∑ k : ι, |∫ ω, ξ i ω * ξ j ω * ξ k ω ∂P| ≤ 4 * D ^ 2 := by
      have h1 : ∑ j : ι, ∑ k : ι,
          (if j ∈ N i then if k ∈ N i ∪ N j then (1 : ℝ) else 0 else 0) ≤ 2 * D ^ 2 := by
        have h_eq : ∑ j : ι, ∑ k : ι,
            (if j ∈ N i then if k ∈ N i ∪ N j then (1 : ℝ) else 0 else 0) =
            ∑ j ∈ N i, ((N i ∪ N j).card : ℝ) := by
          refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
            (by rw [Finset.sum_ite_mem, Finset.univ_inter])
          split_ifs with hji
          · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
          · simp
        rw [h_eq]
        calc ∑ j ∈ N i, ((N i ∪ N j).card : ℝ)
            ≤ ∑ _j ∈ N i, (2 * D) := Finset.sum_le_sum fun j _ ↦ by
              have hle : ((N i ∪ N j).card : ℝ) ≤ ((N i).card : ℝ) + ((N j).card : ℝ) := by
                exact_mod_cast Finset.card_union_le (N i) (N j)
              linarith [hcard i, hcard j]
          _ = ((N i).card : ℝ) * (2 * D) := by simp only [Finset.sum_const, nsmul_eq_mul]
          _ ≤ D * (2 * D) := mul_le_mul_of_nonneg_right (hcard i) (by positivity)
          _ = 2 * D ^ 2 := by ring
      have h2 : ∑ j : ι, ∑ k : ι,
          (if k ∈ N i then if j ∈ N k then (1 : ℝ) else 0 else 0) ≤ D ^ 2 := by
        rw [Finset.sum_comm]
        have h_eq : ∑ k : ι, ∑ j : ι,
            (if k ∈ N i then if j ∈ N k then (1 : ℝ) else 0 else 0) =
            ∑ k ∈ N i, ((N k).card : ℝ) := by
          refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans
            (by rw [Finset.sum_ite_mem, Finset.univ_inter])
          split_ifs with hki
          · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
          · simp
        rw [h_eq]
        calc ∑ k ∈ N i, ((N k).card : ℝ)
            ≤ ∑ _k ∈ N i, D := Finset.sum_le_sum fun k _ ↦ hcard k
          _ = ((N i).card : ℝ) * D := by simp only [Finset.sum_const, nsmul_eq_mul]
          _ ≤ D * D := mul_le_mul_of_nonneg_right (hcard i) hD
          _ = D ^ 2 := by ring
      calc ∑ j : ι, ∑ k : ι, |∫ ω, ξ i ω * ξ j ω * ξ k ω ∂P|
          ≤ ∑ j : ι, ∑ k : ι,
              ((if j ∈ N i then if k ∈ N i ∪ N j then (1 : ℝ) else 0 else 0) +
                (if k ∈ N i then if j ∈ N k then (1 : ℝ) else 0 else 0)) :=
            Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ hpt i j k
        _ = (∑ j : ι, ∑ k : ι, (if j ∈ N i then if k ∈ N i ∪ N j then (1 : ℝ) else 0 else 0)) +
              (∑ j : ι, ∑ k : ι, (if k ∈ N i then if j ∈ N k then (1 : ℝ) else 0 else 0)) := by
            simp_rw [Finset.sum_add_distrib]
        _ ≤ 2 * D ^ 2 + D ^ 2 := add_le_add h1 h2
        _ ≤ 4 * D ^ 2 := by nlinarith [sq_nonneg D]
    calc ∑ i : ι, ∑ j : ι, ∑ k : ι, |∫ ω, ξ i ω * ξ j ω * ξ k ω ∂P|
        ≤ ∑ _i : ι, (4 * D ^ 2) := Finset.sum_le_sum fun i _ ↦ hrow i
      _ = 4 * (Fintype.card ι : ℝ) * D ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- Trilinear expectation bound under dependency neighborhoods: if `|u i| ≤ U`, `|v i| ≤ V`, and
`|w i| ≤ W`, then
`|∫ ω, (∑ i, u i * ξ i ω) * (∑ j, v j * ξ j ω) * (∑ k, w k * ξ k ω) ∂P| ≤
  4 * (Fintype.card ι : ℝ) * D ^ 2 * U * V * W`. -/
theorem abs_integral_trilinear_le [Fintype ι] [IsProbabilityMeasure P]
    (h : HasDependencyNeighborhoods P ξ N)
    (hmean : ∀ i, ∫ ω, ξ i ω ∂P = 0) (hbdd : ∀ i ω, |ξ i ω| ≤ 1)
    (hcard : ∀ i, ((N i).card : ℝ) ≤ D) {u v w : ι → ℝ} {U V W : ℝ}
    (hu : ∀ i, |u i| ≤ U) (hv : ∀ i, |v i| ≤ V) (hw : ∀ i, |w i| ≤ W) :
    |∫ ω, (∑ i, u i * ξ i ω) * (∑ j, v j * ξ j ω) * (∑ k, w k * ξ k ω) ∂P| ≤
      4 * (Fintype.card ι : ℝ) * D ^ 2 * U * V * W := by
  rcases isEmpty_or_nonempty ι with h_empty | h_ne
  · simp [Fintype.card_eq_zero]
  · obtain ⟨i₀⟩ := h_ne
    have hU : 0 ≤ U := (abs_nonneg _).trans (hu i₀)
    have hV : 0 ≤ V := (abs_nonneg _).trans (hv i₀)
    have hW : 0 ≤ W := (abs_nonneg _).trans (hw i₀)
    have hexp (ω : Ω) :
        (∑ i, u i * ξ i ω) * (∑ j, v j * ξ j ω) * (∑ k, w k * ξ k ω) =
          ∑ i : ι, ∑ j : ι, ∑ k : ι, (u i * v j * w k) * (ξ i ω * ξ j ω * ξ k ω) := by
      rw [mul_assoc, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [hexp]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun k _ ↦
        (integrable_triple_of_bdd_one h hbdd i j k).const_mul (u i * v j * w k)]
    calc |∑ i : ι, ∫ ω, ∑ j : ι, ∑ k : ι, (u i * v j * w k) * (ξ i ω * ξ j ω * ξ k ω) ∂P|
        ≤ ∑ i : ι, |∫ ω, ∑ j : ι, ∑ k : ι, (u i * v j * w k) * (ξ i ω * ξ j ω * ξ k ω) ∂P| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : ι, ∑ j : ι, ∑ k : ι, U * V * W * |∫ ω, ξ i ω * ξ j ω * ξ k ω ∂P| := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
            (integrable_triple_of_bdd_one h hbdd i j k).const_mul (u i * v j * w k)]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [integral_finsetSum _ fun k _ ↦
            (integrable_triple_of_bdd_one h hbdd i j k).const_mul (u i * v j * w k)]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
          rw [integral_const_mul, abs_mul, abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul (hu i) (hv j) (abs_nonneg _) hU)
              (hw k) (abs_nonneg _) (mul_nonneg hU hV)) (abs_nonneg _)
      _ = U * V * W * ∑ i : ι, ∑ j : ι, ∑ k : ι, |∫ ω, ξ i ω * ξ j ω * ξ k ω ∂P| := by
          simp_rw [← Finset.mul_sum]
      _ ≤ U * V * W * (4 * (Fintype.card ι : ℝ) * D ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_abs_integral_triple_le h hmean hbdd hcard)
            (mul_nonneg (mul_nonneg hU hV) hW)
      _ = 4 * (Fintype.card ι : ℝ) * D ^ 2 * U * V * W := by ring

private lemma integrable_quadruple_of_bdd_one [IsProbabilityMeasure P]
    (h : HasDependencyNeighborhoods P ξ N) (hbdd : ∀ i ω, |ξ i ω| ≤ 1) (i j k l : ι) :
    Integrable (fun ω ↦ ξ i ω * ξ j ω * ξ k ω * ξ l ω) P :=
  Integrable.of_bound
    ((((h.measurable i).mul (h.measurable j)).mul (h.measurable k)).mul
      (h.measurable l)).aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ by
      simp only [Real.norm_eq_abs]
      exact abs_mul_le_one
        (abs_mul_le_one (abs_mul_le_one (hbdd i ω) (hbdd j ω)) (hbdd k ω)) (hbdd l ω))

omit [DecidableEq ι] in
private lemma abs_integral_quadruple_le_one [IsProbabilityMeasure P]
    (hbdd : ∀ i ω, |ξ i ω| ≤ 1) (i j k l : ι) :
    |∫ ω, ξ i ω * ξ j ω * ξ k ω * ξ l ω ∂P| ≤ 1 := by
  refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (integrable_const (1 : ℝ)) (Eventually.of_forall fun ω ↦ ?_)).trans (by simp [probReal_univ])
  simp only [Real.norm_eq_abs]
  exact abs_mul_le_one
    (abs_mul_le_one (abs_mul_le_one (hbdd i ω) (hbdd j ω)) (hbdd k ω)) (hbdd l ω)

private lemma integral_quadruple_eq_zero_of_not_mem (h : HasDependencyNeighborhoods P ξ N)
    (hmean : ∀ i, ∫ ω, ξ i ω ∂P = 0) {i j k l : ι}
    (hj : j ∉ N i) (hk : k ∉ N i) (hl : l ∉ N i) :
    ∫ ω, ξ i ω * ξ j ω * ξ k ω * ξ l ω ∂P = 0 := by
  have hprod := h.integral_mul_prod_eq_zero_of_not_mem (hmean i) (Finset.univ : Finset (Fin 3))
    ![j, k, l] (fun a _ ↦ by fin_cases a <;> assumption)
  refine (integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)).trans hprod
  rw [Fin.prod_univ_three]; simp [mul_assoc]

private lemma sum_quadruple_indicator_le [Fintype ι]
    (hcard : ∀ i, ((N i).card : ℝ) ≤ D) (hD : 0 ≤ D) :
    ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
      (if j ∈ N i then if l ∈ N i ∪ N j ∪ N k then (1 : ℝ) else 0 else 0) ≤
        3 * (Fintype.card ι : ℝ) ^ 2 * D ^ 2 := by
  have hinner (i j k : ι) :
      ∑ l : ι, (if l ∈ N i ∪ N j ∪ N k then (1 : ℝ) else 0) ≤ 3 * D := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h1 : ((N i ∪ N j ∪ N k).card : ℝ) ≤ ((N i ∪ N j).card : ℝ) + ((N k).card : ℝ) := by
      exact_mod_cast Finset.card_union_le (N i ∪ N j) (N k)
    have h2 : ((N i ∪ N j).card : ℝ) ≤ ((N i).card : ℝ) + ((N j).card : ℝ) := by
      exact_mod_cast Finset.card_union_le (N i) (N j)
    linarith [hcard i, hcard j, hcard k]
  have hrow (i : ι) :
      ∑ j : ι, ∑ k : ι, ∑ l : ι,
        (if j ∈ N i then if l ∈ N i ∪ N j ∪ N k then (1 : ℝ) else 0 else 0) ≤
          3 * (Fintype.card ι : ℝ) * D ^ 2 := by
    have h_eq : ∑ j : ι, ∑ k : ι, ∑ l : ι,
        (if j ∈ N i then if l ∈ N i ∪ N j ∪ N k then (1 : ℝ) else 0 else 0) =
        ∑ j ∈ N i, ∑ k : ι, ∑ l : ι, (if l ∈ N i ∪ N j ∪ N k then (1 : ℝ) else 0) := by
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
        (by rw [Finset.sum_ite_mem, Finset.univ_inter])
      split_ifs with hji <;> simp
    rw [h_eq]
    calc ∑ j ∈ N i, ∑ k : ι, ∑ l : ι, (if l ∈ N i ∪ N j ∪ N k then (1 : ℝ) else 0)
        ≤ ∑ _j ∈ N i, ∑ _k : ι, (3 * D) :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ hinner i j k
      _ = ((N i).card : ℝ) * ((Fintype.card ι : ℝ) * (3 * D)) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ D * ((Fintype.card ι : ℝ) * (3 * D)) :=
          mul_le_mul_of_nonneg_right (hcard i) (by positivity)
      _ = 3 * (Fintype.card ι : ℝ) * D ^ 2 := by ring
  calc ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
        (if j ∈ N i then if l ∈ N i ∪ N j ∪ N k then (1 : ℝ) else 0 else 0)
      ≤ ∑ _i : ι, (3 * (Fintype.card ι : ℝ) * D ^ 2) := Finset.sum_le_sum fun i _ ↦ hrow i
    _ = 3 * (Fintype.card ι : ℝ) ^ 2 * D ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

private lemma sum_abs_integral_quadruple_le [Fintype ι] [IsProbabilityMeasure P]
    (h : HasDependencyNeighborhoods P ξ N)
    (hmean : ∀ i, ∫ ω, ξ i ω ∂P = 0) (hbdd : ∀ i ω, |ξ i ω| ≤ 1)
    (hcard : ∀ i, ((N i).card : ℝ) ≤ D) :
    ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, |∫ ω, ξ i ω * ξ j ω * ξ k ω * ξ l ω ∂P| ≤
      9 * (Fintype.card ι : ℝ) ^ 2 * D ^ 2 := by
  rcases isEmpty_or_nonempty ι with h_empty | h_ne
  · simp [Fintype.card_eq_zero]
  · obtain ⟨i₀⟩ := h_ne
    have hD : 0 ≤ D := (Nat.cast_nonneg _).trans (hcard i₀)
    let I (i j k l : ι) : ℝ :=
      if j ∈ N i then if l ∈ N i ∪ N j ∪ N k then (1 : ℝ) else 0 else 0
    have hI_nonneg (i j k l : ι) : 0 ≤ I i j k l := by dsimp only [I]; split_ifs <;> norm_num
    have hvanish_l (i j k l : ι) (hl : l ∉ N i ∪ N j ∪ N k) :
        ∫ ω, ξ i ω * ξ j ω * ξ k ω * ξ l ω ∂P = 0 := by
      have hil : i ∉ N l := fun h1 ↦ hl (Finset.mem_union_left _
        (Finset.mem_union_left _ ((h.symm i l).mpr h1)))
      have hjl : j ∉ N l := fun h1 ↦ hl (Finset.mem_union_left _
        (Finset.mem_union_right _ ((h.symm j l).mpr h1)))
      have hkl : k ∉ N l := fun h1 ↦ hl (Finset.mem_union_right _ ((h.symm k l).mpr h1))
      rw [show (fun ω ↦ ξ i ω * ξ j ω * ξ k ω * ξ l ω) =
          (fun ω ↦ ξ l ω * ξ i ω * ξ j ω * ξ k ω) by ext ω; ring]
      exact integral_quadruple_eq_zero_of_not_mem h hmean hil hjl hkl
    have hpt (i j k l : ι) : |∫ ω, ξ i ω * ξ j ω * ξ k ω * ξ l ω ∂P| ≤
        I i j k l + I i k j l + I i l k j := by
      by_cases hji : j ∈ N i
      · by_cases hl : l ∈ N i ∪ N j ∪ N k
        · have h1 : I i j k l = 1 := by dsimp only [I]; rw [ite_eq_left hji, ite_eq_left hl]
          linarith [abs_integral_quadruple_le_one (P := P) hbdd i j k l,
            hI_nonneg i k j l, hI_nonneg i l k j]
        · rw [hvanish_l i j k l hl, abs_zero]
          linarith [hI_nonneg i j k l, hI_nonneg i k j l, hI_nonneg i l k j]
      · by_cases hki : k ∈ N i
        · by_cases hl : l ∈ N i ∪ N k ∪ N j
          · have h2 : I i k j l = 1 := by dsimp only [I]; rw [ite_eq_left hki, ite_eq_left hl]
            linarith [abs_integral_quadruple_le_one (P := P) hbdd i j k l,
              hI_nonneg i j k l, hI_nonneg i l k j]
          · have hl' : l ∉ N i ∪ N j ∪ N k := fun hmem ↦ hl (by
              simp only [Finset.mem_union] at hmem ⊢; tauto)
            rw [hvanish_l i j k l hl', abs_zero]
            linarith [hI_nonneg i j k l, hI_nonneg i k j l, hI_nonneg i l k j]
        · by_cases hli : l ∈ N i
          · by_cases hj : j ∈ N i ∪ N l ∪ N k
            · have h3 : I i l k j = 1 := by dsimp only [I]; rw [ite_eq_left hli, ite_eq_left hj]
              linarith [abs_integral_quadruple_le_one (P := P) hbdd i j k l,
                hI_nonneg i j k l, hI_nonneg i k j l]
            · have hzero : ∫ ω, ξ i ω * ξ j ω * ξ k ω * ξ l ω ∂P = 0 := by
                rw [show (fun ω ↦ ξ i ω * ξ j ω * ξ k ω * ξ l ω) =
                    (fun ω ↦ ξ i ω * ξ l ω * ξ k ω * ξ j ω) by ext ω; ring]
                exact hvanish_l i l k j hj
              rw [hzero, abs_zero]
              linarith [hI_nonneg i j k l, hI_nonneg i k j l, hI_nonneg i l k j]
          · rw [integral_quadruple_eq_zero_of_not_mem h hmean hji hki hli, abs_zero]
            linarith [hI_nonneg i j k l, hI_nonneg i k j l, hI_nonneg i l k j]
    have hsum1 := sum_quadruple_indicator_le (N := N) hcard hD
    have hsum2 : ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, I i k j l =
        ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, I i j k l :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    have hsum3 : ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, I i l k j =
        ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, I i j k l := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      exact (Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm).trans Finset.sum_comm
    calc ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, |∫ ω, ξ i ω * ξ j ω * ξ k ω * ξ l ω ∂P|
        ≤ ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, (I i j k l + I i k j l + I i l k j) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ hpt i j k l
      _ = (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, I i j k l) +
            (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, I i k j l) +
            (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, I i l k j) := by
          simp_rw [Finset.sum_add_distrib]
      _ ≤ 9 * (Fintype.card ι : ℝ) ^ 2 * D ^ 2 := by rw [hsum2, hsum3]; linarith

/-- Fourth-order product-of-squares moment bound under dependency neighborhoods: if `|v i| ≤ V` and
`|w i| ≤ W`, then
`∫ ω, (∑ i, v i * ξ i ω) ^ 2 * (∑ k, w k * ξ k ω) ^ 2 ∂P ≤
  9 * (Fintype.card ι : ℝ) ^ 2 * D ^ 2 * V ^ 2 * W ^ 2`. -/
theorem integral_quadrilinear_sq_mul_sq_le [Fintype ι] [IsProbabilityMeasure P]
    (h : HasDependencyNeighborhoods P ξ N)
    (hmean : ∀ i, ∫ ω, ξ i ω ∂P = 0) (hbdd : ∀ i ω, |ξ i ω| ≤ 1)
    (hcard : ∀ i, ((N i).card : ℝ) ≤ D) {v w : ι → ℝ} {V W : ℝ}
    (hv : ∀ i, |v i| ≤ V) (hw : ∀ i, |w i| ≤ W) :
    ∫ ω, (∑ i, v i * ξ i ω) ^ 2 * (∑ k, w k * ξ k ω) ^ 2 ∂P ≤
      9 * (Fintype.card ι : ℝ) ^ 2 * D ^ 2 * V ^ 2 * W ^ 2 := by
  rcases isEmpty_or_nonempty ι with h_empty | h_ne
  · simp [Fintype.card_eq_zero]
  · obtain ⟨i₀⟩ := h_ne
    have hV : 0 ≤ V := (abs_nonneg _).trans (hv i₀)
    have hW : 0 ≤ W := (abs_nonneg _).trans (hw i₀)
    have hexp (ω : Ω) :
        (∑ i, v i * ξ i ω) ^ 2 * (∑ k, w k * ξ k ω) ^ 2 =
          ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
            (v i * v j * w k * w l) * (ξ i ω * ξ j ω * ξ k ω * ξ l ω) := by
      rw [sq, sq, mul_assoc, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    simp_rw [hexp]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦
        (integrable_quadruple_of_bdd_one h hbdd i j k l).const_mul (v i * v j * w k * w l)]
    refine (le_abs_self _).trans ?_
    calc |∑ i : ι, ∫ ω, ∑ j : ι, ∑ k : ι, ∑ l : ι,
            (v i * v j * w k * w l) * (ξ i ω * ξ j ω * ξ k ω * ξ l ω) ∂P|
        ≤ ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
            V ^ 2 * W ^ 2 * |∫ ω, ξ i ω * ξ j ω * ξ k ω * ξ l ω ∂P| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
            integrable_finsetSum _ fun l _ ↦
              (integrable_quadruple_of_bdd_one h hbdd i j k l).const_mul (v i * v j * w k * w l)]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦
            (integrable_quadruple_of_bdd_one h hbdd i j k l).const_mul (v i * v j * w k * w l)]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
          rw [integral_finsetSum _ fun l _ ↦
            (integrable_quadruple_of_bdd_one h hbdd i j k l).const_mul (v i * v j * w k * w l)]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
          rw [integral_const_mul, abs_mul, abs_mul, abs_mul, abs_mul]
          have hvw : |v i| * |v j| * |w k| * |w l| ≤ V ^ 2 * W ^ 2 := by
            calc |v i| * |v j| * |w k| * |w l|
                ≤ V * V * W * W :=
                  mul_le_mul (mul_le_mul (mul_le_mul (hv i) (hv j) (abs_nonneg _) hV)
                    (hw k) (abs_nonneg _) (mul_nonneg hV hV))
                    (hw l) (abs_nonneg _) (mul_nonneg (mul_nonneg hV hV) hW)
              _ = V ^ 2 * W ^ 2 := by ring
          exact mul_le_mul_of_nonneg_right hvw (abs_nonneg _)
      _ = V ^ 2 * W ^ 2 *
            ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, |∫ ω, ξ i ω * ξ j ω * ξ k ω * ξ l ω ∂P| := by
          simp_rw [← Finset.mul_sum]
      _ ≤ V ^ 2 * W ^ 2 * (9 * (Fintype.card ι : ℝ) ^ 2 * D ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_abs_integral_quadruple_le h hmean hbdd hcard)
            (by positivity)
      _ = 9 * (Fintype.card ι : ℝ) ^ 2 * D ^ 2 * V ^ 2 * W ^ 2 := by ring

end MultilinearBounds

end HasDependencyNeighborhoods

/-! ### 3. Stein Normal Approximation under Dependency Neighborhoods -/

section SteinDependencyNeighborhoodCLT

private lemma abs_sub_sub_mul_deriv_le_mul_sq {f : ℝ → ℝ} {C : ℝ}
    (hf : ContDiff ℝ 1 f) (hC : ∀ u v, |deriv f u - deriv f v| ≤ C * |u - v|) (x y : ℝ) :
    |f y - f x - (y - x) * deriv f x| ≤ (C / 2) * (y - x) ^ 2 := by
  have hbound (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
      ε * (f y - f x - (y - x) * deriv f x) ≤ (C / 2) * (y - x) ^ 2 := by
    let ψ : ℝ → ℝ := fun u ↦ (C / 2) * (u - x) ^ 2 - ε * (f u - f x - (u - x) * deriv f x)
    have hψ_hd : ∀ u, HasDerivAt ψ (C * (u - x) - ε * (deriv f u - deriv f x)) u := fun u ↦ by
      have hd1 : HasDerivAt (fun s : ℝ ↦ (C / 2) * (s - x) ^ 2) (C * (u - x)) u :=
        ((((hasDerivAt_id' u).sub_const x).pow 2).const_mul (C / 2)).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun s : ℝ ↦ f s - f x - (s - x) * deriv f x)
          (deriv f u - deriv f x) u :=
        (((hf.differentiable_one u).hasDerivAt.sub_const (f x)).sub
          (((hasDerivAt_id' u).sub_const x).mul_const (deriv f x))).congr_deriv (by ring)
      exact hd1.sub (hd2.const_mul ε)
    have hε_abs : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
    rcases le_total x y with hxy | hyx
    · have hm := monotoneOn_of_deriv_nonneg (convex_Ici x)
        (Differentiable.continuous fun s ↦ (hψ_hd s).differentiableAt).continuousOn
        (fun s _ ↦ (hψ_hd s).differentiableAt.differentiableWithinAt)
        fun s hs ↦ by
          rw [interior_Ici] at hs; rw [(hψ_hd s).deriv]
          have hstep := hC s x; rw [abs_of_pos (sub_pos.mpr hs)] at hstep
          have h1 : |ε * (deriv f s - deriv f x)| ≤ C * (s - x) := by
            rw [abs_mul, hε_abs, one_mul]; exact hstep
          linarith [le_abs_self (ε * (deriv f s - deriv f x))]
      have h0 : ψ x ≤ ψ y := hm self_mem_Ici hxy hxy
      dsimp only [ψ] at h0; linarith
    · have hm := antitoneOn_of_deriv_nonpos (convex_Iic x)
        (Differentiable.continuous fun s ↦ (hψ_hd s).differentiableAt).continuousOn
        (fun s _ ↦ (hψ_hd s).differentiableAt.differentiableWithinAt)
        fun s hs ↦ by
          rw [interior_Iic] at hs; rw [(hψ_hd s).deriv]
          have hstep := hC s x; rw [abs_of_neg (sub_neg.mpr hs)] at hstep
          have h1 : |ε * (deriv f s - deriv f x)| ≤ -(C * (s - x)) := by
            rw [abs_mul, hε_abs, one_mul]; linarith
          linarith [neg_abs_le (ε * (deriv f s - deriv f x))]
      have h0 : ψ x ≤ ψ y := hm hyx self_mem_Iic hyx
      dsimp only [ψ] at h0; linarith
  exact abs_le.mpr ⟨by linarith [hbound (-1) (Or.inr rfl)], by linarith [hbound 1 (Or.inl rfl)]⟩

private lemma wassersteinEDist_one_map_gaussianReal_le_of_forall_lipschitzWith {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ}
    (hW : Measurable W) (hW_int : Integrable W P) {C : ℝ}
    (hC : ∀ h : ℝ → ℝ, LipschitzWith 1 h →
      |∫ x, h (W x) ∂P - ∫ z, h z ∂gaussianReal 0 1| ≤ C) :
    TauCeti.wassersteinEDist 1 (P.map W) (gaussianReal 0 1) ≤ ENNReal.ofReal C := by
  have hprob_W : IsProbabilityMeasure (P.map W) :=
    ⟨by rw [Measure.map_apply hW MeasurableSet.univ]; simp⟩
  have hmom_W : TauCeti.HasFiniteMoment 1 (P.map W) := by
    rw [TauCeti.hasFiniteMoment_map_iff_memLp_edist hW.aemeasurable 0]
    exact (memLp_congr_eNorm (measurable_edist_left.comp hW).aestronglyMeasurable
      hW_int.aestronglyMeasurable
      (.of_forall fun x ↦ by simp [eDist_eq_eNorm_sub])).2 (memLp_one_iff_integrable.mpr hW_int)
  have hγ_int : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
  have hmom_γ : TauCeti.HasFiniteMoment 1 (gaussianReal 0 1) := by
    rw [TauCeti.hasFiniteMoment_iff_memLp_edist (x := (0 : ℝ))
      measurable_edist_right.aestronglyMeasurable]
    exact (memLp_congr_eNorm measurable_edist_right.aestronglyMeasurable
      hγ_int.aestronglyMeasurable
      (.of_forall fun x ↦ by simp [edist_comm, eDist_eq_eNorm_sub])).2
      (memLp_one_iff_integrable.mpr hγ_int)
  rw [TauCeti.wassersteinEDist_one_eq_iSup hmom_W hmom_γ]
  refine iSup₂_le fun h hh ↦ ENNReal.ofReal_le_ofReal ?_
  rw [integral_map hW.aemeasurable hh.continuous.aestronglyMeasurable]
  exact (le_abs_self _).trans (hC h hh)

private lemma normalSteinSol_lipschitzWith_one_bounds {g : ℝ → ℝ} (hg : LipschitzWith 1 g) :
    ContDiff ℝ 1 (normalSteinSol g) ∧
      Measurable (normalSteinSol g) ∧
      Measurable (deriv (normalSteinSol g)) ∧
      (∀ u, |normalSteinSol g u| ≤ 1) ∧
      (∀ u, |deriv (normalSteinSol g) u| ≤ sqrt (2 / π)) ∧
      (∀ u v, |deriv (normalSteinSol g) u - deriv (normalSteinSol g) v| ≤ 2 * |u - v|) := by
  have hc1 := contDiff_one_normalSteinSol_of_lipschitzWith hg
  refine ⟨hc1, hc1.continuous.measurable, (hc1.continuous_deriv le_rfl).measurable,
    fun u ↦ by simpa only [NNReal.coe_one] using abs_normalSteinSol_le_of_lipschitzWith hg u,
    fun u ↦ by
      simpa only [NNReal.coe_one, mul_one] using
        abs_deriv_normalSteinSol_le_sqrt_two_div_pi_of_lipschitzWith hg u,
    fun u v ↦ by
      simpa only [NNReal.coe_one, mul_one] using
        abs_deriv_normalSteinSol_sub_le_of_lipschitzWith hg u v⟩

private lemma integral_sub_gaussianReal_eq_normalSteinSol {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ} (hW : Measurable W)
    (hW_int : Integrable W P) {g : ℝ → ℝ} (hg : LipschitzWith 1 g) :
    ∫ x, g (W x) ∂P - ∫ z, g z ∂gaussianReal 0 1 =
      ∫ x, (deriv (normalSteinSol g) (W x) - W x * normalSteinSol g (W x)) ∂P := by
  let f : ℝ → ℝ := normalSteinSol g
  have hgW_int : Integrable (fun x ↦ g (W x)) P := by
    refine ((integrable_const |g 0|).add (hW_int.norm.const_mul 1)).mono'
      (hg.continuous.measurable.comp hW).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    have hlip := hg.dist_le_mul (W x) 0
    simp only [Real.dist_eq, sub_zero, NNReal.coe_one, one_mul] at hlip
    simp only [Pi.add_apply, Real.norm_eq_abs, one_mul]
    linarith [abs_sub_abs_le_abs_sub (g (W x)) (g 0)]
  calc ∫ x, g (W x) ∂P - ∫ z, g z ∂gaussianReal 0 1
      = ∫ x, (g (W x) - ∫ z, g z ∂gaussianReal 0 1) ∂P := by
        rw [integral_sub hgW_int (integrable_const _), integral_const]; simp [probReal_univ]
    _ = ∫ x, normalSteinOp f (W x) ∂P :=
        integral_congr_ae (Eventually.of_forall fun x ↦
          (normalSteinOp_normalSteinSol_of_lipschitzWith hg (W x)).symm)
    _ = ∫ x, (deriv f (W x) - W x * f (W x)) ∂P := by simp only [normalSteinOp_apply]

private lemma sum_mem_N_outer_le {ι : Type*} [Fintype ι] {N : ι → Finset ι} {d_n : ℝ}
    (hcard : ∀ i, ((N i).card : ℝ) ≤ d_n) {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    ∑ i : ι, ∑ _j ∈ N i, f i ≤ d_n * ∑ i : ι, f i := by
  calc ∑ i : ι, ∑ _j ∈ N i, f i
      = ∑ i : ι, ((N i).card : ℝ) * f i := by simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i : ι, d_n * f i :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hcard i) (hf i)
    _ = d_n * ∑ i : ι, f i := (Finset.mul_sum _ _ _).symm

private lemma sum_mem_N_inner_eq {ι : Type*} [Fintype ι] {N : ι → Finset ι}
    (hsym : ∀ i j, j ∈ N i ↔ i ∈ N j) (g : ι → ℝ) :
    ∑ i : ι, ∑ j ∈ N i, g j = ∑ j : ι, ∑ _i ∈ N j, g j := by
  classical
  calc ∑ i : ι, ∑ j ∈ N i, g j
      = ∑ i : ι, ∑ j : ι, if j ∈ N i then g j else 0 := by
        refine Finset.sum_congr rfl fun _i _ ↦ ?_
        rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ = ∑ j : ι, ∑ i : ι, if i ∈ N j then g j else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [hsym i j]
    _ = ∑ j : ι, ∑ _i ∈ N j, g j := by
        refine Finset.sum_congr rfl fun _j _ ↦ ?_
        rw [Finset.sum_ite_mem, Finset.univ_inter]

private lemma sum_mem_N_inner_le {ι : Type*} [Fintype ι] {N : ι → Finset ι}
    {d_n : ℝ} (hsym : ∀ i j, j ∈ N i ↔ i ∈ N j) (hcard : ∀ i, ((N i).card : ℝ) ≤ d_n)
    {g : ι → ℝ} (hg : ∀ j, 0 ≤ g j) :
    ∑ i : ι, ∑ j ∈ N i, g j ≤ d_n * ∑ j : ι, g j := by
  rw [sum_mem_N_inner_eq hsym]; exact sum_mem_N_outer_le hcard hg

private lemma integral_abs_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : Ω → ℝ} (hU : Integrable U P)
    (hU2 : Integrable (fun ω ↦ (U ω) ^ 2) P) :
    ∫ ω, |U ω| ∂P ≤ Real.sqrt (∫ ω, (U ω) ^ 2 ∂P) := by
  let c : ℝ := ∫ ω, |U ω| ∂P
  have hU_abs : Integrable (fun ω ↦ |U ω|) P := by simpa only [Real.norm_eq_abs] using hU.norm
  have hpt (ω : Ω) : 2 * c * |U ω| - c ^ 2 ≤ (U ω) ^ 2 := by
    linarith [sq_nonneg (|U ω| - c), sq_abs (U ω)]
  have hint : Integrable (fun ω ↦ 2 * c * |U ω| - c ^ 2) P :=
    (hU_abs.const_mul (2 * c)).sub (integrable_const (c ^ 2))
  have hle := integral_mono hint hU2 hpt
  rw [integral_sub (hU_abs.const_mul (2 * c)) (integrable_const (c ^ 2)),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hle
  change 2 * c * c - c ^ 2 ≤ ∫ ω, (U ω) ^ 2 ∂P at hle
  exact Real.le_sqrt_of_sq_le (by linarith)

private lemma memLp_two_mul_of_memLp_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 4 P) (hg : MemLp g 4 P) :
    MemLp (fun ω ↦ f ω * g ω) 2 P :=
  hf.mul hg (hpqr := ⟨by
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl (by norm_num)), ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero (by norm_num), one_mul]⟩)

private lemma memLp_finset_sum' {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℝ≥0∞} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, MemLp (f i) p P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_var_V_dependencyNeighborhood_le {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ι → Ω → ℝ} {N : ι → Finset ι} {d_n : ℝ}
    (hdep : HasDependencyNeighborhoods P ξ N)
    (hmean : ∀ i, ∫ ω, ξ i ω ∂P = 0) (h4 : ∀ i, MemLp (ξ i) 4 P)
    (hcard : ∀ i, ((N i).card : ℝ) ≤ d_n) (hd : 0 ≤ d_n) :
    ∫ ω, ((∑ i : ι, ∑ j ∈ N i, ξ i ω * ξ j ω) - ∫ ω', (∑ i : ι, ξ i ω') ^ 2 ∂P) ^ 2 ∂P ≤
      13 * d_n ^ 3 * ∑ i : ι, ∫ ω, (ξ i ω) ^ 4 ∂P := by
  have hint_mul (i j : ι) : Integrable (fun ω ↦ ξ i ω * ξ j ω) P :=
    (memLp_two_mul_of_memLp_four (h4 i) (h4 j)).integrable one_le_two
  have hint_pow4 (i : ι) : Integrable (fun ω ↦ (ξ i ω) ^ 4) P :=
    ((memLp_two_mul_of_memLp_four (h4 i) (h4 i)).integrable_mul
      (memLp_two_mul_of_memLp_four (h4 i) (h4 i))).congr
      (Eventually.of_forall fun ω ↦ by dsimp only [Pi.mul_apply]; ring)
  let c (i j : ι) : ℝ := ∫ ω, ξ i ω * ξ j ω ∂P
  have hint_Y_mul (i j k l : ι) :
      Integrable (fun ω ↦ (ξ i ω * ξ j ω - c i j) * (ξ k ω * ξ l ω - c k l)) P :=
    ((memLp_two_mul_of_memLp_four (h4 i) (h4 j)).sub (memLp_const (c i j))).integrable_mul
      ((memLp_two_mul_of_memLp_four (h4 k) (h4 l)).sub (memLp_const (c k l)))
  have hint_Y_sq (i j : ι) : Integrable (fun ω ↦ (ξ i ω * ξ j ω - c i j) ^ 2) P :=
    (hint_Y_mul i j i j).congr (Eventually.of_forall fun ω ↦ (sq _).symm)
  have hV_mean : ∫ ω, (∑ i : ι, ξ i ω) ^ 2 ∂P = ∑ i : ι, ∑ j ∈ N i, c i j := by
    have hexp (ω : Ω) : (∑ i : ι, ξ i ω) ^ 2 = ∑ i : ι, ∑ j : ι, ξ i ω * ξ j ω := by
      rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    simp_rw [hexp]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_mul i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hint_mul i j]
    refine (Finset.sum_subset (Finset.subset_univ (N i)) fun j _ hj ↦ ?_).symm
    exact hdep.integral_mul_eq_zero_of_not_mem (hmean i) hj
  have hV_sub (ω : Ω) :
      (∑ i : ι, ∑ j ∈ N i, ξ i ω * ξ j ω) - ∫ ω', (∑ i : ι, ξ i ω') ^ 2 ∂P =
        ∑ i : ι, ∑ j ∈ N i, (ξ i ω * ξ j ω - c i j) := by
    rw [hV_mean, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_sub_distrib _ _).symm
  simp_rw [hV_sub]
  have hexp_sq (ω : Ω) :
      (∑ i : ι, ∑ j ∈ N i, (ξ i ω * ξ j ω - c i j)) ^ 2 =
        ∑ i : ι, ∑ j ∈ N i, ∑ k : ι, ∑ l ∈ N k,
          (ξ i ω * ξ j ω - c i j) * (ξ k ω * ξ l ω - c k l) := by
    rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _
  simp_rw [hexp_sq]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hint_Y_mul i j k l]
  have hint_sum_inner (i : ι) :
      ∫ ω, ∑ j ∈ N i, ∑ k : ι, ∑ l ∈ N k,
        (ξ i ω * ξ j ω - c i j) * (ξ k ω * ξ l ω - c k l) ∂P =
      ∑ j ∈ N i, ∑ k : ι, ∑ l ∈ N k,
        ∫ ω, (ξ i ω * ξ j ω - c i j) * (ξ k ω * ξ l ω - c k l) ∂P := by
    rw [integral_finsetSum (N i) fun j _ ↦
      integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hint_Y_mul i j k l]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hint_Y_mul i j k l]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact integral_finsetSum (N k) fun l _ ↦ hint_Y_mul i j k l
  simp_rw [hint_sum_inner]
  let Q (i j : ι) : ℝ := ∫ ω, (ξ i ω * ξ j ω - c i j) ^ 2 ∂P
  let m₄ (i : ι) : ℝ := ∫ ω, (ξ i ω) ^ 4 ∂P
  have hm₄_nonneg (i : ι) : 0 ≤ m₄ i := integral_nonneg fun _ ↦ by positivity
  have hQ_le (i j : ι) : Q i j ≤ (m₄ i + m₄ j) / 2 := by
    have hpt (ω : Ω) :
        (ξ i ω * ξ j ω - c i j) ^ 2 ≤
          ((ξ i ω) ^ 4 + (ξ j ω) ^ 4) / 2 - 2 * c i j * (ξ i ω * ξ j ω) + (c i j) ^ 2 := by
      linarith [sq_nonneg ((ξ i ω) ^ 2 - (ξ j ω) ^ 2)]
    have hint_1 : Integrable (fun ω ↦ ((ξ i ω) ^ 4 + (ξ j ω) ^ 4) / 2) P :=
      ((hint_pow4 i).add (hint_pow4 j)).div_const 2
    have hint_2 : Integrable (fun ω ↦ 2 * c i j * (ξ i ω * ξ j ω)) P :=
      (hint_mul i j).const_mul (2 * c i j)
    have hint_12 :
        Integrable (fun ω ↦ ((ξ i ω) ^ 4 + (ξ j ω) ^ 4) / 2 - 2 * c i j * (ξ i ω * ξ j ω)) P :=
      hint_1.sub hint_2
    have hint_rhs :
        Integrable (fun ω ↦
          ((ξ i ω) ^ 4 + (ξ j ω) ^ 4) / 2 - 2 * c i j * (ξ i ω * ξ j ω) + (c i j) ^ 2) P :=
      hint_12.add (integrable_const ((c i j) ^ 2))
    have hle := integral_mono (hint_Y_sq i j) hint_rhs hpt
    rw [integral_add hint_12 (integrable_const ((c i j) ^ 2)), integral_sub hint_1 hint_2,
      integral_div 2, integral_add (hint_pow4 i) (hint_pow4 j),
      integral_const_mul, integral_const, probReal_univ, one_smul] at hle
    change Q i j ≤ (m₄ i + m₄ j) / 2 - 2 * c i j * c i j + (c i j) ^ 2 at hle
    nlinarith [sq_nonneg (c i j)]
  let act (i j k l : ι) : Prop := k ∈ N i ∪ N j ∨ l ∈ N i ∪ N j
  have hact_symm (i j k l : ι) : act i j k l ↔ act k l i j := by
    simp only [act, Finset.mem_union, hdep.symm i k, hdep.symm j k, hdep.symm i l, hdep.symm j l]
    tauto
  have hcov_le (i j k l : ι) :
      ∫ ω, (ξ i ω * ξ j ω - c i j) * (ξ k ω * ξ l ω - c k l) ∂P ≤
        (if act i j k l then Q i j else 0) / 2 + (if act k l i j then Q k l else 0) / 2 := by
    by_cases hact : act i j k l
    · have hact' : act k l i j := (hact_symm i j k l).mp hact
      rw [ite_eq_left hact, ite_eq_left hact']
      have hpt (ω : Ω) :
          (ξ i ω * ξ j ω - c i j) * (ξ k ω * ξ l ω - c k l) ≤
            ((ξ i ω * ξ j ω - c i j) ^ 2 + (ξ k ω * ξ l ω - c k l) ^ 2) / 2 := by
        linarith [sq_nonneg ((ξ i ω * ξ j ω - c i j) - (ξ k ω * ξ l ω - c k l))]
      have hint_Y_add :
          Integrable (fun ω ↦ (ξ i ω * ξ j ω - c i j) ^ 2 + (ξ k ω * ξ l ω - c k l) ^ 2) P :=
        (hint_Y_sq i j).add (hint_Y_sq k l)
      have hle := integral_mono (hint_Y_mul i j k l) (hint_Y_add.div_const 2) hpt
      rw [integral_div 2, integral_add (hint_Y_sq i j) (hint_Y_sq k l)] at hle
      change ∫ ω, (ξ i ω * ξ j ω - c i j) * (ξ k ω * ξ l ω - c k l) ∂P ≤
        (Q i j + Q k l) / 2 at hle
      linarith
    · have hact' : ¬ act k l i j := fun h' ↦ hact ((hact_symm i j k l).mpr h')
      rw [ite_eq_right hact, ite_eq_right hact', zero_div, add_zero]
      have hk : k ∉ N i ∪ N j := fun h1 ↦ hact (Or.inl h1)
      have hl : l ∉ N i ∪ N j := fun h2 ↦ hact (Or.inr h2)
      have hind : IndepFun (fun ω ↦ ξ i ω * ξ j ω - c i j)
          (fun ω ↦ ξ k ω * ξ l ω - c k l) P :=
        (hdep.indepFun_prod_of_disjoint hk hl).comp
          (φ := fun p : ℝ × ℝ ↦ p.1 * p.2 - c i j)
          (ψ := fun p : ℝ × ℝ ↦ p.1 * p.2 - c k l)
          ((measurable_fst.mul measurable_snd).sub measurable_const)
          ((measurable_fst.mul measurable_snd).sub measurable_const)
      rw [hind.integral_fun_mul_eq_mul_integral
        (((hdep.measurable i).mul (hdep.measurable j)).sub measurable_const).aestronglyMeasurable
        (((hdep.measurable k).mul (hdep.measurable l)).sub measurable_const).aestronglyMeasurable]
      have hmean_Y : ∫ ω, (ξ i ω * ξ j ω - c i j) ∂P = 0 := by
        rw [integral_sub (hint_mul i j) (integrable_const (c i j)),
          integral_const, probReal_univ, one_smul]
        exact sub_self (c i j)
      rw [hmean_Y, zero_mul]
  have hcount (i j : ι) :
      ∑ k : ι, ∑ l ∈ N k, (if act i j k l then (1 : ℝ) else 0) ≤ 4 * d_n ^ 2 := by
    let g (x : ι) : ℝ := if x ∈ N i ∪ N j then 1 else 0
    have hg_nn (x : ι) : 0 ≤ g x := by dsimp only [g]; split_ifs <;> norm_num
    have hg_sum : ∑ x : ι, g x ≤ 2 * d_n := by
      dsimp only [g]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hle : ((N i ∪ N j).card : ℝ) ≤ ((N i).card : ℝ) + ((N j).card : ℝ) := by
        exact_mod_cast Finset.card_union_le (N i) (N j)
      linarith [hcard i, hcard j]
    have hpt (k l : ι) : (if act i j k l then (1 : ℝ) else 0) ≤ g k + g l := by
      dsimp only [act, g]; split_ifs <;> first | tauto | norm_num
    calc ∑ k : ι, ∑ l ∈ N k, (if act i j k l then (1 : ℝ) else 0)
        ≤ ∑ k : ι, ∑ l ∈ N k, (g k + g l) :=
          Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ hpt k l
      _ = (∑ k : ι, ∑ _l ∈ N k, g k) + (∑ k : ι, ∑ l ∈ N k, g l) := by
          simp_rw [Finset.sum_add_distrib]
      _ ≤ d_n * (∑ k : ι, g k) + d_n * (∑ l : ι, g l) :=
          add_le_add (sum_mem_N_outer_le hcard hg_nn)
            (sum_mem_N_inner_le hdep.symm hcard hg_nn)
      _ ≤ d_n * (2 * d_n) + d_n * (2 * d_n) :=
          add_le_add (mul_le_mul_of_nonneg_left hg_sum hd) (mul_le_mul_of_nonneg_left hg_sum hd)
      _ = 4 * d_n ^ 2 := by ring
  have hsym_sum :
      ∑ i : ι, ∑ j ∈ N i, ∑ k : ι, ∑ l ∈ N k, (if act k l i j then Q k l else 0) / 2 =
        ∑ i : ι, ∑ j ∈ N i, ∑ k : ι, ∑ l ∈ N k, (if act i j k l then Q i j else 0) / 2 := by
    calc ∑ i : ι, ∑ j ∈ N i, ∑ k : ι, ∑ l ∈ N k, (if act k l i j then Q k l else 0) / 2
        = ∑ i : ι, ∑ k : ι, ∑ j ∈ N i, ∑ l ∈ N k, (if act k l i j then Q k l else 0) / 2 :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ k : ι, ∑ i : ι, ∑ j ∈ N i, ∑ l ∈ N k, (if act k l i j then Q k l else 0) / 2 :=
          Finset.sum_comm
      _ = ∑ k : ι, ∑ i : ι, ∑ l ∈ N k, ∑ j ∈ N i, (if act k l i j then Q k l else 0) / 2 :=
          Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ k : ι, ∑ l ∈ N k, ∑ i : ι, ∑ j ∈ N i, (if act k l i j then Q k l else 0) / 2 :=
          Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
  calc ∑ i : ι, ∑ j ∈ N i, ∑ k : ι, ∑ l ∈ N k,
          ∫ ω, (ξ i ω * ξ j ω - c i j) * (ξ k ω * ξ l ω - c k l) ∂P
      ≤ ∑ i : ι, ∑ j ∈ N i, ∑ k : ι, ∑ l ∈ N k,
          ((if act i j k l then Q i j else 0) / 2 + (if act k l i j then Q k l else 0) / 2) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ hcov_le i j k l
    _ = ∑ i : ι, ∑ j ∈ N i, ∑ k : ι, ∑ l ∈ N k, (if act i j k l then Q i j else 0) := by
        simp_rw [Finset.sum_add_distrib]; rw [hsym_sum, ← two_mul]; simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    _ = ∑ i : ι, ∑ j ∈ N i, Q i j * (∑ k : ι, ∑ l ∈ N k, if act i j k l then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        split_ifs <;> ring
    _ ≤ ∑ i : ι, ∑ j ∈ N i, ((m₄ i + m₄ j) / 2) * (4 * d_n ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          mul_le_mul (hQ_le i j) (hcount i j)
            (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦ by split_ifs <;> norm_num)
            (by positivity)
    _ = 2 * d_n ^ 2 * ((∑ i : ι, ∑ _j ∈ N i, m₄ i) + (∑ i : ι, ∑ j ∈ N i, m₄ j)) := by
        have hpull :
            ∑ i : ι, ∑ j ∈ N i, ((m₄ i + m₄ j) / 2) * (4 * d_n ^ 2) =
              ∑ i : ι, ∑ j ∈ N i, (2 * d_n ^ 2 * m₄ i + 2 * d_n ^ 2 * m₄ j) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hpull]; simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    _ ≤ 2 * d_n ^ 2 * (d_n * (∑ i : ι, m₄ i) + d_n * (∑ j : ι, m₄ j)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (sum_mem_N_outer_le hcard hm₄_nonneg)
            (sum_mem_N_inner_le hdep.symm hcard hm₄_nonneg))
          (by positivity)
    _ = 4 * d_n ^ 3 * ∑ i : ι, m₄ i := by ring
    _ ≤ 13 * d_n ^ 3 * ∑ i : ι, m₄ i := by
        have hsum_nn : 0 ≤ ∑ i : ι, m₄ i := Finset.sum_nonneg fun i _ ↦ hm₄_nonneg i
        nlinarith [pow_nonneg hd 3]

/-- **Dependency neighborhood `1`-Wasserstein central limit theorem** (Ross 2011):
if `ξ : ι → Ω → ℝ` is a family of centered random variables with finite fourth moments
(`MemLp (ξ i) 4 P`) and dependency neighborhoods `N : ι → Finset ι` of size
`((N i).card : ℝ) ≤ d_n`, `σ_n = √(∫ ω, (∑ i, ξ i ω) ^ 2 ∂P) > 0`, and
`S_n ω = (∑ i, ξ i ω) / σ_n`, then the `1`-Wasserstein distance between `P.map S_n` and
`gaussianReal 0 1` is bounded by
`d_n ^ 2 / σ_n ^ 3 * ∑ i, ∫ ω, |ξ i ω| ^ 3 ∂P +
  √26 * d_n ^ (3 / 2) / (√π * σ_n ^ 2) * √(∑ i, ∫ ω, (ξ i ω) ^ 4 ∂P)`. -/
theorem wassersteinEDist_dependencyNeighborhood_clt {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ι → Ω → ℝ} {N : ι → Finset ι} {d_n : ℝ}
    (hdep : HasDependencyNeighborhoods P ξ N)
    (hmean : ∀ i, ∫ ω, ξ i ω ∂P = 0) (h4 : ∀ i, MemLp (ξ i) 4 P)
    (hcard : ∀ i, ((N i).card : ℝ) ≤ d_n)
    (hσ : 0 < Real.sqrt (∫ ω, (∑ i, ξ i ω) ^ 2 ∂P)) :
    let σ_n := Real.sqrt (∫ ω, (∑ i, ξ i ω) ^ 2 ∂P)
    let S_n := fun ω ↦ (∑ i, ξ i ω) / σ_n
    TauCeti.wassersteinEDist 1 (P.map S_n) (gaussianReal 0 1) ≤
      ENNReal.ofReal (d_n ^ 2 / σ_n ^ 3 * ∑ i : ι, ∫ ω, |ξ i ω| ^ 3 ∂P +
        Real.sqrt 26 * d_n ^ ((3 : ℝ) / 2) / (Real.sqrt Real.pi * σ_n ^ 2) *
          Real.sqrt (∑ i : ι, ∫ ω, (ξ i ω) ^ 4 ∂P)) := by
  intro σ_n S_n
  have h_ne : Nonempty ι := by
    by_contra h_empty; rw [not_nonempty_iff] at h_empty
    exact hσ.ne' (by simp)
  obtain ⟨i₀⟩ := h_ne
  have hd : 0 ≤ d_n := (Nat.cast_nonneg _).trans (hcard i₀)
  have hS_meas : Measurable S_n :=
    (Finset.measurable_sum Finset.univ fun i _ ↦ hdep.measurable i).div_const σ_n
  have hint_ξ (i : ι) : Integrable (ξ i) P :=
    (h4 i).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 4)
  have hS_int : Integrable S_n P :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hint_ξ i).div_const σ_n
  refine wassersteinEDist_one_map_gaussianReal_le_of_forall_lipschitzWith hS_meas hS_int
    fun g hg ↦ ?_
  rw [integral_sub_gaussianReal_eq_normalSteinSol hS_meas hS_int hg]
  let f : ℝ → ℝ := normalSteinSol g
  obtain ⟨hf_c1, hf_meas, hdf_meas, hf_bdd, hdf_bdd, hdf_lip⟩ :=
    normalSteinSol_lipschitzWith_one_bounds hg
  let S_not (i : ι) (ω : Ω) : ℝ := (∑ j ∈ Finset.univ.filter (· ∉ N i), ξ j ω) / σ_n
  let R (i : ι) (ω : Ω) : ℝ :=
    f (S_n ω) - f (S_not i ω) - (S_n ω - S_not i ω) * deriv f (S_n ω)
  let V (ω : Ω) : ℝ := ∑ i : ι, ∑ j ∈ N i, ξ i ω * ξ j ω
  have hS_sub (i : ι) (ω : Ω) : S_n ω - S_not i ω = (∑ j ∈ N i, ξ j ω) / σ_n := by
    dsimp only [S_n, S_not]; rw [← sub_div]; congr 1
    have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ N i) (fun j ↦ ξ j ω)).symm
    have hfilt : Finset.univ.filter (· ∈ N i) = N i := by ext j; simp
    rw [hfilt] at hpart; linarith
  have hR_le (i : ι) (ω : Ω) : |R i ω| ≤ d_n / σ_n ^ 2 * ∑ j ∈ N i, (ξ j ω) ^ 2 := by
    have h1 := abs_sub_sub_mul_deriv_le_mul_sq hf_c1 hdf_lip (S_n ω) (S_not i ω)
    have hneg : f (S_not i ω) - f (S_n ω) - (S_not i ω - S_n ω) * deriv f (S_n ω) = -R i ω := by
      dsimp only [R]; ring
    rw [hneg, abs_neg] at h1
    have hcs : (∑ j ∈ N i, ξ j ω) ^ 2 ≤ ((N i).card : ℝ) * ∑ j ∈ N i, (ξ j ω) ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq (N i) (fun _ ↦ (1 : ℝ)) (fun j ↦ ξ j ω)
    have hsq : (S_not i ω - S_n ω) ^ 2 = (∑ j ∈ N i, ξ j ω) ^ 2 / σ_n ^ 2 := by
      rw [← neg_sub (S_n ω) (S_not i ω), neg_sq, hS_sub, div_pow]
    calc |R i ω|
        ≤ (2 / 2) * (S_not i ω - S_n ω) ^ 2 := h1
      _ = (∑ j ∈ N i, ξ j ω) ^ 2 / σ_n ^ 2 := by rw [hsq]; ring
      _ ≤ (((N i).card : ℝ) * ∑ j ∈ N i, (ξ j ω) ^ 2) / σ_n ^ 2 :=
          div_le_div_of_nonneg_right hcs (sq_nonneg σ_n)
      _ ≤ (d_n * ∑ j ∈ N i, (ξ j ω) ^ 2) / σ_n ^ 2 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hcard i) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
            (sq_nonneg σ_n)
      _ = d_n / σ_n ^ 2 * ∑ j ∈ N i, (ξ j ω) ^ 2 := by ring
  have hV_lp : MemLp V 2 P :=
    memLp_finset_sum' Finset.univ fun i _ ↦
      memLp_finset_sum' (N i) fun j _ ↦ memLp_two_mul_of_memLp_four (h4 i) (h4 j)
  have hint_V : Integrable V P := hV_lp.integrable one_le_two
  have hint_T1 : Integrable (fun ω ↦ deriv f (S_n ω) * (1 - V ω / σ_n ^ 2)) P :=
    ((integrable_const (1 : ℝ)).sub (hint_V.div_const (σ_n ^ 2))).bdd_mul
      (hdf_meas.comp hS_meas).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hdf_bdd (S_n ω)))
  have hS_not_meas (i : ι) : Measurable (S_not i) :=
    (Finset.measurable_sum _ fun j _ ↦ hdep.measurable j).div_const σ_n
  have hint_ξf_not (i : ι) : Integrable (fun ω ↦ ξ i ω * f (S_not i ω)) P :=
    ((hint_ξ i).bdd_mul (hf_meas.comp (hS_not_meas i)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hf_bdd (S_not i ω)))).congr
      (Eventually.of_forall fun ω ↦ mul_comm _ _)
  have hzero_ξf_not (i : ι) : ∫ ω, ξ i ω * f (S_not i ω) ∂P = 0 := by
    let φ : ({j : ι // j ∉ N i} → ℝ) → ℝ :=
      fun h ↦ f ((∑ j : {j : ι // j ∉ N i}, h j) / σ_n)
    have hφ_meas : Measurable φ :=
      hf_meas.comp ((Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j).div_const σ_n)
    have hind : IndepFun (ξ i) (fun ω ↦ f (S_not i ω)) P := by
      refine ((hdep.indep_compl i).comp measurable_id hφ_meas).congr EventuallyEq.rfl
        (Eventually.of_forall fun ω ↦ ?_)
      dsimp only [Function.comp_def, φ, S_not]; congr 2
      exact (Finset.sum_subtype (Finset.univ.filter (· ∉ N i))
        (fun _ ↦ Finset.mem_filter_univ _) (fun j ↦ ξ j ω)).symm
    rw [hind.integral_fun_mul_eq_mul_integral (hdep.measurable i).aestronglyMeasurable
      (hf_meas.comp (hS_not_meas i)).aestronglyMeasurable, hmean i, zero_mul]
  have hint_ξR (i : ι) : Integrable (fun ω ↦ ξ i ω * R i ω) P := by
    have hint_abs_sq (j : ι) : Integrable (fun ω ↦ |ξ i ω| * (ξ j ω) ^ 2) P :=
      ((memLp_two_mul_of_memLp_four (h4 i).abs (h4 j)).integrable_mul
        ((h4 j).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4))).congr
        (Eventually.of_forall fun ω ↦ by simp only [Pi.mul_apply, Pi.abs_apply]; ring)
    have hint_dom : Integrable (fun ω ↦ d_n / σ_n ^ 2 * ∑ j ∈ N i, |ξ i ω| * (ξ j ω) ^ 2) P :=
      (integrable_finsetSum (N i) fun j _ ↦ hint_abs_sq j).const_mul (d_n / σ_n ^ 2)
    refine hint_dom.mono' ((hdep.measurable i).mul
      (((hf_meas.comp hS_meas).sub (hf_meas.comp (hS_not_meas i))).sub
        ((hS_meas.sub (hS_not_meas i)).mul (hdf_meas.comp hS_meas)))).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    refine (mul_le_mul_of_nonneg_left (hR_le i ω) (abs_nonneg _)).trans_eq ?_
    rw [← mul_assoc, mul_comm |ξ i ω|, mul_assoc, Finset.mul_sum, Finset.mul_sum]
  have hdecomp :
      ∫ ω, (deriv f (S_n ω) - S_n ω * f (S_n ω)) ∂P =
        (∫ ω, deriv f (S_n ω) * (1 - V ω / σ_n ^ 2) ∂P) -
          (1 / σ_n) * ∑ i : ι, ∫ ω, ξ i ω * R i ω ∂P := by
    have hpt (ω : Ω) :
        deriv f (S_n ω) - S_n ω * f (S_n ω) =
          (deriv f (S_n ω) * (1 - V ω / σ_n ^ 2) -
            (1 / σ_n) * ∑ i : ι, ξ i ω * f (S_not i ω)) -
            (1 / σ_n) * ∑ i : ι, ξ i ω * R i ω := by
      have hV_eq : V ω = ∑ i : ι, ξ i ω * ((S_n ω - S_not i ω) * σ_n) := by
        dsimp only [V]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hS_sub i ω, div_mul_cancel₀ _ hσ.ne', Finset.mul_sum]
      have hSn_eq : S_n ω * f (S_n ω) = (1 / σ_n) * ∑ i : ι, ξ i ω * f (S_n ω) := by
        dsimp only [S_n]; rw [← Finset.sum_mul]; ring
      have hsum_R :
          ∑ i : ι, ξ i ω * R i ω =
            (∑ i : ι, ξ i ω * f (S_n ω)) - (∑ i : ι, ξ i ω * f (S_not i ω)) -
              deriv f (S_n ω) * ∑ i : ι, ξ i ω * (S_n ω - S_not i ω) := by
        dsimp only [R]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hV_div : V ω / σ_n ^ 2 = (1 / σ_n) * ∑ i : ι, ξ i ω * (S_n ω - S_not i ω) := by
        rw [hV_eq, div_eq_inv_mul, one_div, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hne : σ_n ≠ 0 := hσ.ne'; field_simp [hne]
      rw [hSn_eq, hV_div, hsum_R]; ring
    simp_rw [hpt]
    have hint_fnot : Integrable (fun ω ↦ (1 / σ_n) * ∑ i : ι, ξ i ω * f (S_not i ω)) P :=
      (integrable_finsetSum _ fun i _ ↦ hint_ξf_not i).const_mul (1 / σ_n)
    have hint_diff :
        Integrable (fun ω ↦ deriv f (S_n ω) * (1 - V ω / σ_n ^ 2) -
          (1 / σ_n) * ∑ i : ι, ξ i ω * f (S_not i ω)) P :=
      hint_T1.sub hint_fnot
    have hint_Rsum : Integrable (fun ω ↦ (1 / σ_n) * ∑ i : ι, ξ i ω * R i ω) P :=
      (integrable_finsetSum _ fun i _ ↦ hint_ξR i).const_mul (1 / σ_n)
    rw [integral_sub hint_diff hint_Rsum, integral_sub hint_T1 hint_fnot,
      integral_const_mul, integral_finsetSum _ fun i _ ↦ hint_ξf_not i,
      integral_const_mul, integral_finsetSum _ fun i _ ↦ hint_ξR i]
    simp_rw [hzero_ξf_not, Finset.sum_const_zero, mul_zero, sub_zero]
  rw [hdecomp]
  have hint_abs3 (i : ι) : Integrable (fun ω ↦ |ξ i ω| ^ 3) P :=
    ((memLp_two_mul_of_memLp_four (h4 i).abs (h4 i).abs).integrable_mul
      ((h4 i).abs.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4))).congr
      (Eventually.of_forall fun ω ↦ by simp only [Pi.mul_apply, Pi.abs_apply]; ring)
  let m₃ (i : ι) : ℝ := ∫ ω, |ξ i ω| ^ 3 ∂P
  have hm₃_nn (i : ι) : 0 ≤ m₃ i := integral_nonneg fun _ ↦ by positivity
  have hT2_le :
      |(1 / σ_n) * ∑ i : ι, ∫ ω, ξ i ω * R i ω ∂P| ≤
        d_n ^ 2 / σ_n ^ 3 * ∑ i : ι, m₃ i := by
    have hrow (i : ι) :
        |∫ ω, ξ i ω * R i ω ∂P| ≤
          d_n / σ_n ^ 2 * ∑ j ∈ N i, (m₃ i + 2 * m₃ j) / 3 := by
      have hpt (ω : Ω) :
          |ξ i ω * R i ω| ≤
            d_n / σ_n ^ 2 * ∑ j ∈ N i, (|ξ i ω| ^ 3 + 2 * |ξ j ω| ^ 3) / 3 := by
        rw [abs_mul]
        calc |ξ i ω| * |R i ω|
            ≤ |ξ i ω| * (d_n / σ_n ^ 2 * ∑ j ∈ N i, (ξ j ω) ^ 2) :=
              mul_le_mul_of_nonneg_left (hR_le i ω) (abs_nonneg _)
          _ = d_n / σ_n ^ 2 * ∑ j ∈ N i, |ξ i ω| * (ξ j ω) ^ 2 := by
              rw [← mul_left_comm, Finset.mul_sum]
          _ ≤ d_n / σ_n ^ 2 * ∑ j ∈ N i, (|ξ i ω| ^ 3 + 2 * |ξ j ω| ^ 3) / 3 := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
                (div_nonneg hd (sq_nonneg σ_n))
              have hnn : 0 ≤ (|ξ i ω| - |ξ j ω|) ^ 2 * (|ξ i ω| + 2 * |ξ j ω|) :=
                mul_nonneg (sq_nonneg _) (by positivity)
              rw [← sq_abs (ξ j ω)]; linarith
      have hint_j (j : ι) :
          Integrable (fun ω ↦ (|ξ i ω| ^ 3 + 2 * |ξ j ω| ^ 3) / 3) P :=
        ((hint_abs3 i).add ((hint_abs3 j).const_mul 2)).div_const 3
      have hint_rhs :
          Integrable (fun ω ↦
            d_n / σ_n ^ 2 * ∑ j ∈ N i, (|ξ i ω| ^ 3 + 2 * |ξ j ω| ^ 3) / 3) P :=
        (integrable_finsetSum (N i) fun j _ ↦ hint_j j).const_mul (d_n / σ_n ^ 2)
      refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans ?_
      have hle := integral_mono (hint_ξR i).norm hint_rhs fun ω ↦ by
        dsimp only; rw [Real.norm_eq_abs]; exact hpt ω
      rw [integral_const_mul, integral_finsetSum (N i) fun j _ ↦ hint_j j] at hle
      refine hle.trans_eq (congrArg (d_n / σ_n ^ 2 * ·) (Finset.sum_congr rfl fun j _ ↦ ?_))
      have hint_2j : Integrable (fun ω ↦ 2 * |ξ j ω| ^ 3) P := (hint_abs3 j).const_mul 2
      rw [integral_div 3, integral_add (hint_abs3 i) hint_2j, integral_const_mul]
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hσ)]
    calc (1 / σ_n) * |∑ i : ι, ∫ ω, ξ i ω * R i ω ∂P|
        ≤ (1 / σ_n) * ∑ i : ι, |∫ ω, ξ i ω * R i ω ∂P| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (one_div_nonneg.mpr hσ.le)
      _ ≤ (1 / σ_n) * ∑ i : ι, (d_n / σ_n ^ 2 * ∑ j ∈ N i, (m₃ i + 2 * m₃ j) / 3) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hrow i)
            (one_div_nonneg.mpr hσ.le)
      _ = d_n / (3 * σ_n ^ 3) *
            ((∑ i : ι, ∑ _j ∈ N i, m₃ i) + 2 * (∑ i : ι, ∑ j ∈ N i, m₃ j)) := by
          rw [← Finset.mul_sum]
          have hsum_eq :
              ∑ i : ι, ∑ j ∈ N i, (m₃ i + 2 * m₃ j) / 3 =
                (1 / 3) * ((∑ i : ι, ∑ _j ∈ N i, m₃ i) + 2 * (∑ i : ι, ∑ j ∈ N i, m₃ j)) := by
            calc ∑ i : ι, ∑ j ∈ N i, (m₃ i + 2 * m₃ j) / 3
                = ∑ i : ι, ∑ j ∈ N i, ((1 / 3) * m₃ i + (2 / 3) * m₃ j) :=
                  Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
              _ = (1 / 3) * (∑ i : ι, ∑ _j ∈ N i, m₃ i) +
                    (2 / 3) * (∑ i : ι, ∑ j ∈ N i, m₃ j) := by
                  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
              _ = (1 / 3) * ((∑ i : ι, ∑ _j ∈ N i, m₃ i) + 2 * (∑ i : ι, ∑ j ∈ N i, m₃ j)) := by
                  ring
          rw [hsum_eq]; ring
      _ ≤ d_n / (3 * σ_n ^ 3) * (d_n * (∑ i : ι, m₃ i) + 2 * (d_n * (∑ j : ι, m₃ j))) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (sum_mem_N_outer_le hcard hm₃_nn)
              (mul_le_mul_of_nonneg_left (sum_mem_N_inner_le hdep.symm hcard hm₃_nn) zero_le_two))
            (div_nonneg hd (by positivity))
      _ = d_n ^ 2 / σ_n ^ 3 * ∑ i : ι, m₃ i := by ring
  have hσ_sq : σ_n ^ 2 = ∫ ω, (∑ i : ι, ξ i ω) ^ 2 ∂P :=
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hint_V_sub : Integrable (fun ω ↦ V ω - σ_n ^ 2) P :=
    hint_V.sub (integrable_const (σ_n ^ 2))
  have hint_V_sub_sq : Integrable (fun ω ↦ (V ω - σ_n ^ 2) ^ 2) P :=
    (hV_lp.sub (memLp_const (σ_n ^ 2))).integrable_sq
  have hT1_le :
      |∫ ω, deriv f (S_n ω) * (1 - V ω / σ_n ^ 2) ∂P| ≤
        Real.sqrt 26 * d_n ^ ((3 : ℝ) / 2) / (Real.sqrt Real.pi * σ_n ^ 2) *
          Real.sqrt (∑ i : ι, ∫ ω, (ξ i ω) ^ 4 ∂P) := by
    have hpt (ω : Ω) :
        |deriv f (S_n ω) * (1 - V ω / σ_n ^ 2)| ≤
          sqrt (2 / π) / σ_n ^ 2 * |V ω - σ_n ^ 2| := by
      have h1 : 1 - V ω / σ_n ^ 2 = -(V ω - σ_n ^ 2) / σ_n ^ 2 := by
        rw [neg_sub, sub_div, div_self (sq_pos_of_pos hσ).ne']
      rw [abs_mul, h1, abs_div, abs_neg, abs_of_pos (sq_pos_of_pos hσ)]
      calc |deriv f (S_n ω)| * (|V ω - σ_n ^ 2| / σ_n ^ 2)
          ≤ sqrt (2 / π) * (|V ω - σ_n ^ 2| / σ_n ^ 2) :=
            mul_le_mul_of_nonneg_right (hdf_bdd (S_n ω)) (by positivity)
        _ = sqrt (2 / π) / σ_n ^ 2 * |V ω - σ_n ^ 2| := by ring
    refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans ?_
    have hle1 := integral_mono hint_T1.norm
      (hint_V_sub.norm.const_mul (sqrt (2 / π) / σ_n ^ 2)) fun ω ↦ by
        dsimp only; simp only [Real.norm_eq_abs]; exact hpt ω
    rw [integral_const_mul] at hle1
    have hle2 : ∫ ω, ‖V ω - σ_n ^ 2‖ ∂P ≤ Real.sqrt (∫ ω, (V ω - σ_n ^ 2) ^ 2 ∂P) := by
      simpa only [Real.norm_eq_abs] using
        integral_abs_le_sqrt_integral_sq hint_V_sub hint_V_sub_sq
    have hle3 : ∫ ω, (V ω - σ_n ^ 2) ^ 2 ∂P ≤
        13 * d_n ^ 3 * ∑ i : ι, ∫ ω, (ξ i ω) ^ 4 ∂P := by
      rw [hσ_sq]
      exact integral_var_V_dependencyNeighborhood_le hdep hmean h4 hcard hd
    have hd_rpow : Real.sqrt (d_n ^ 3) = d_n ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast d_n 3, ← Real.rpow_mul hd]; norm_num
    calc ∫ ω, ‖deriv f (S_n ω) * (1 - V ω / σ_n ^ 2)‖ ∂P
        ≤ sqrt (2 / π) / σ_n ^ 2 * Real.sqrt (∫ ω, (V ω - σ_n ^ 2) ^ 2 ∂P) :=
          hle1.trans (mul_le_mul_of_nonneg_left hle2 (by positivity))
      _ ≤ sqrt (2 / π) / σ_n ^ 2 * Real.sqrt (13 * d_n ^ 3 * ∑ i : ι, ∫ ω, (ξ i ω) ^ 4 ∂P) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle3) (by positivity)
      _ = Real.sqrt 26 * d_n ^ ((3 : ℝ) / 2) / (Real.sqrt Real.pi * σ_n ^ 2) *
            Real.sqrt (∑ i : ι, ∫ ω, (ξ i ω) ^ 4 ∂P) := by
          rw [Real.sqrt_div zero_le_two, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 13 * d_n ^ 3),
            Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 13), hd_rpow]
          have h26 : Real.sqrt 2 * Real.sqrt 13 = Real.sqrt 26 := by
            rw [← Real.sqrt_mul zero_le_two]; norm_num
          calc Real.sqrt 2 / Real.sqrt π / σ_n ^ 2 *
                (Real.sqrt 13 * d_n ^ ((3 : ℝ) / 2) * Real.sqrt (∑ i : ι, ∫ ω, (ξ i ω) ^ 4 ∂P))
              = (Real.sqrt 2 * Real.sqrt 13) * d_n ^ ((3 : ℝ) / 2) /
                  (Real.sqrt π * σ_n ^ 2) * Real.sqrt (∑ i : ι, ∫ ω, (ξ i ω) ^ 4 ∂P) := by ring
            _ = Real.sqrt 26 * d_n ^ ((3 : ℝ) / 2) / (Real.sqrt π * σ_n ^ 2) *
                  Real.sqrt (∑ i : ι, ∫ ω, (ξ i ω) ^ 4 ∂P) := by rw [h26]
  refine (abs_sub _ _).trans ?_
  linarith

/-- If `S n : Ω n → ℝ` is measurable for each `n` and the `1`-Wasserstein distance between
`(P n).map (S n)` and `gaussianReal 0 1` is eventually bounded by `ENNReal.ofReal (b n)` with
`Tendsto b atTop (𝓝 0)`, then `S` converges in distribution to `gaussianReal 0 1`. -/
theorem tendstoInDistribution_of_wassersteinEDist_one_le
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {S : (n : ℕ) → Ω n → ℝ} {b : ℕ → ℝ}
    (hS : ∀ n, Measurable (S n))
    (hb : ∀ᶠ n in atTop,
      TauCeti.wassersteinEDist 1 ((P n).map (S n)) (gaussianReal 0 1) ≤ ENNReal.ofReal (b n))
    (hb_lim : Tendsto b atTop (𝓝 0)) :
    TendstoInDistribution S atTop (id : ℝ → ℝ) P (gaussianReal 0 1) where
  forall_aemeasurable n := (hS n).aemeasurable
  aemeasurable_limit := aemeasurable_id
  tendsto := by
    let μs (n : ℕ) : ProbabilityMeasure ℝ :=
      ⟨(P n).map (S n), ⟨by rw [Measure.map_apply (hS n) MeasurableSet.univ]; simp⟩⟩
    let μ : ProbabilityMeasure ℝ :=
      ⟨(gaussianReal 0 1).map (id : ℝ → ℝ),
        ⟨by rw [Measure.map_apply measurable_id MeasurableSet.univ]; simp⟩⟩
    have hLP_lim : Tendsto (fun n ↦ LevyProkhorov.ofMeasure (μs n)) atTop
        (𝓝 (LevyProkhorov.ofMeasure μ)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hε2 : 0 < (ε / 2) ^ 2 := sq_pos_of_pos (half_pos hε)
      filter_upwards [hb, hb_lim.eventually (gt_mem_nhds hε2)] with n hn hbn
      have hW : TauCeti.wassersteinEDist 1 (μs n : Measure ℝ) (μ : Measure ℝ) <
          ENNReal.ofReal (ε / 2) * ENNReal.ofReal (ε / 2) := by
        rw [← ENNReal.ofReal_mul (half_pos hε).le, ← sq]
        have hμ : (μ : Measure ℝ) = gaussianReal 0 1 := by simp [μ]
        rw [hμ]
        exact hn.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε2).mpr hbn)
      have hLP := TauCeti.levyProkhorovEDist_le_of_wassersteinEDist_lt_mul_self
        measurable_edist le_rfl hW
      rw [LevyProkhorov.dist_probabilityMeasure_def, levyProkhorovDist]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hLP).trans_lt <| by
        simpa only [ENNReal.toReal_ofReal (half_pos hε).le] using half_lt_self hε
    exact (LevyProkhorov.continuous_toMeasure_probabilityMeasure.tendsto _).comp hLP_lim

end SteinDependencyNeighborhoodCLT

end Papers.arxiv_2608_15333
