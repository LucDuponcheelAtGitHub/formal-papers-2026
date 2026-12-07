module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haricharan Balasundaram, Andrew Thangaraj,
   "Distribution Estimation with Side Information", arXiv:2601.08535 (v2),
   https://arxiv.org/abs/2601.08535. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2601_08535.SimplexCounts
public import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution
public import PaperLib.Statistics.HighDimensional.MinimaxRisk
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Section II-A: i.i.d. Product Law, Expectation, and Minimax Squared $\ell_2$ Risk

This module formalizes the i.i.d. product sample law, expectation calculus, and minimax squared
$\ell_2$ risk definitions of Section II-A in Haricharan Balasundaram and Andrew Thangaraj,
*"Distribution Estimation with Side Information"* (`arXiv:2601.08535v2`, eqs. (1)–(2), lines
61–66):

* i.i.d. product sample law `sampleProb π`, expectation `iidExpect π f`, product factorization
  via `ProbabilityTheory.prodTypeDist`, `otherTypeDist`, `extendProfile`, and variance identities.
* Pointwise squared $\ell_2$ risk `estimatorL2Risk`, worst-case risk `worstCaseL2Risk`, minimax
  risk `minimaxL2Risk`, equivalence between open-simplex and closed-simplex local balls, and
  equivalence with canonical randomized Markov-kernel `ProbabilityTheory.minimaxRisk`
  (`Mathlib.Probability.Decision.Risk.Defs`, `PaperLib.Statistics.HighDimensional.MinimaxRisk`).

## Main declarations

* `Papers.arxiv_2601_08535.sampleProb`, `Papers.arxiv_2601_08535.iidExpect`,
  `Papers.arxiv_2601_08535.iidExpect_mul_of_update_eq`,
  `Papers.arxiv_2601_08535.iidExpect_symbolCount`,
  `Papers.arxiv_2601_08535.iidExpect_setCount`,
  `Papers.arxiv_2601_08535.iidExpect_sq_symbolCount_sub`.
* `Papers.arxiv_2601_08535.estimatorL2Risk`, `Papers.arxiv_2601_08535.worstCaseL2Risk`,
  `Papers.arxiv_2601_08535.minimaxL2Risk`,
  `Papers.arxiv_2601_08535.minimaxL2Risk_probSimplexInt_eq_probSimplex`,
  `Papers.arxiv_2601_08535.sampleKernel`, `Papers.arxiv_2601_08535.sqL2Loss`,
  `Papers.arxiv_2601_08535.minimaxRisk_sampleKernel_eq_ofReal_minimaxL2Risk`,
  `Papers.arxiv_2601_08535.exists_intendedDomain_iidRisk_witness`.

## Source correspondence

* `main.tex`, Section II-A (eqs. (1)–(2), lines 61–66).
-/

public section

open scoped BigOperators ENNReal
open Convex ProbabilityTheory MeasureTheory

namespace Papers.arxiv_2601_08535

section IIDExpectationAndRisk

/-- i.i.d. sample probability $\pi^{\otimes n}(x) = \prod_{k=1}^n \pi_{x_k}$, defined directly
as `ProbabilityTheory.prodTypeDist (fun _ ↦ π.ofLp)`. -/
def sampleProb {d n : ℕ} (π : EuclideanSpace ℝ (Fin d)) (x : Fin n → Fin d) : ℝ :=
  prodTypeDist (fun _ : Fin n ↦ π.ofLp) x

/-- Unfolding formula for `sampleProb`. -/
lemma sampleProb_def {d n : ℕ} (π : EuclideanSpace ℝ (Fin d)) (x : Fin n → Fin d) :
    sampleProb π x = prodTypeDist (fun _ : Fin n ↦ π.ofLp) x := by rfl

/-- Product expression `sampleProb π x = ∏ k : Fin n, π (x k)`. -/
lemma sampleProb_eq_prod {d n : ℕ} (π : EuclideanSpace ℝ (Fin d)) (x : Fin n → Fin d) :
    sampleProb π x = ∏ k : Fin n, π (x k) := by rfl

/-- If `π ∈ probSimplex (Fin d)`, `0 ≤ sampleProb π x`. -/
lemma sampleProb_nonneg {d n : ℕ} {π : EuclideanSpace ℝ (Fin d)}
    (hπ : π ∈ probSimplex (Fin d)) (x : Fin n → Fin d) : 0 ≤ sampleProb π x :=
  prodTypeDist_nonneg (fun _ i ↦ coord_nonneg_of_mem_probSimplex hπ i) x

/-- If `π ∈ probSimplex (Fin d)`, `∑ x, sampleProb π x = 1`. -/
lemma sum_sampleProb {d n : ℕ} {π : EuclideanSpace ℝ (Fin d)}
    (hπ : π ∈ probSimplex (Fin d)) :
    ∑ x : Fin n → Fin d, sampleProb π x = 1 :=
  sum_prodTypeDist (fun _ ↦ mem_probSimplex_iff_isProbDist.mp hπ)

/-- If `π ∈ probSimplex (Fin d)`, `IsProbDist (sampleProb (n := n) π)`. -/
lemma isProbDist_sampleProb {d n : ℕ} {π : EuclideanSpace ℝ (Fin d)}
    (hπ : π ∈ probSimplex (Fin d)) : IsProbDist (sampleProb (n := n) π) :=
  isProbDist_prodTypeDist (fun _ ↦ mem_probSimplex_iff_isProbDist.mp hπ)

/-- If `π ∈ probSimplex (Fin d)`, `sampleProb π x ≤ 1`. -/
lemma sampleProb_le_one {d n : ℕ} {π : EuclideanSpace ℝ (Fin d)}
    (hπ : π ∈ probSimplex (Fin d)) (x : Fin n → Fin d) : sampleProb π x ≤ 1 :=
  (isProbDist_sampleProb hπ).le_one x

/-- Factorization of `sampleProb` under `Fin.cons`. -/
lemma sampleProb_cons {d n : ℕ} (π : EuclideanSpace ℝ (Fin d)) (a : Fin d)
    (y : Fin n → Fin d) : sampleProb π (Fin.cons a y) = π a * sampleProb π y := by
  simp [sampleProb_eq_prod, Fin.prod_univ_succ]

/-- Expectation $\mathbb{E}_\pi[f(X^n)] = \sum_{x \in [d]^n} \pi^{\otimes n}(x)\,f(x)$ under
i.i.d. sampling from `π`. -/
def iidExpect {d n : ℕ} (π : EuclideanSpace ℝ (Fin d)) (f : (Fin n → Fin d) → ℝ) : ℝ :=
  ∑ x : Fin n → Fin d, sampleProb π x * f x

/-- Unfolding formula for `iidExpect`. -/
lemma iidExpect_def {d n : ℕ} (π : EuclideanSpace ℝ (Fin d)) (f : (Fin n → Fin d) → ℝ) :
    iidExpect π f = ∑ x : Fin n → Fin d, sampleProb π x * f x := by rfl

/-- `iidExpect π (fun _ ↦ 0) = 0`. -/
@[simp, grind =]
lemma iidExpect_zero {d n : ℕ} (π : EuclideanSpace ℝ (Fin d)) :
    iidExpect (n := n) π (fun _ ↦ 0) = 0 := by
  simp [iidExpect_def]

/-- Under `π ∈ probSimplex (Fin d)`, `iidExpect π (fun _ ↦ c) = c`. -/
lemma iidExpect_const {d n : ℕ} {π : EuclideanSpace ℝ (Fin d)}
    (hπ : π ∈ probSimplex (Fin d)) (c : ℝ) : iidExpect (n := n) π (fun _ ↦ c) = c := by
  simp [iidExpect_def, ← Finset.sum_mul, sum_sampleProb hπ]

/-- Additivity of `iidExpect`. -/
lemma iidExpect_add {d n : ℕ} (π : EuclideanSpace ℝ (Fin d))
    (f g : (Fin n → Fin d) → ℝ) :
    iidExpect π (fun x ↦ f x + g x) = iidExpect π f + iidExpect π g := by
  simp only [iidExpect_def, mul_add, Finset.sum_add_distrib]

/-- Subtractivity of `iidExpect`. -/
lemma iidExpect_sub {d n : ℕ} (π : EuclideanSpace ℝ (Fin d))
    (f g : (Fin n → Fin d) → ℝ) :
    iidExpect π (fun x ↦ f x - g x) = iidExpect π f - iidExpect π g := by
  simp only [iidExpect_def, mul_sub, Finset.sum_sub_distrib]

/-- Right scalar homogeneity of `iidExpect`. -/
lemma iidExpect_mul_const {d n : ℕ} (π : EuclideanSpace ℝ (Fin d))
    (f : (Fin n → Fin d) → ℝ) (c : ℝ) :
    iidExpect π (fun x ↦ f x * c) = iidExpect π f * c := by
  simp only [iidExpect_def, ← mul_assoc, ← Finset.sum_mul]

/-- Left scalar homogeneity of `iidExpect`. -/
lemma iidExpect_const_mul {d n : ℕ} (π : EuclideanSpace ℝ (Fin d))
    (c : ℝ) (f : (Fin n → Fin d) → ℝ) :
    iidExpect π (fun x ↦ c * f x) = c * iidExpect π f := by
  simp only [iidExpect_def, mul_left_comm (sampleProb π _), ← Finset.mul_sum]

/-- Linearity of `iidExpect` over finite sums. -/
lemma iidExpect_sum {d n : ℕ} {ι : Type*} (π : EuclideanSpace ℝ (Fin d))
    (s : Finset ι) (f : ι → (Fin n → Fin d) → ℝ) :
    iidExpect π (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, iidExpect π (f i) := by
  simp only [iidExpect_def, Finset.mul_sum]; exact Finset.sum_comm

/-- Nonnegativity of `iidExpect` for nonnegative functions. -/
lemma iidExpect_nonneg {d n : ℕ} {π : EuclideanSpace ℝ (Fin d)}
    (hπ : π ∈ probSimplex (Fin d)) {f : (Fin n → Fin d) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ iidExpect π f :=
  Finset.sum_nonneg fun x _ ↦ mul_nonneg (sampleProb_nonneg hπ x) (hf x)

/-- Monotonicity of `iidExpect`. -/
lemma iidExpect_mono {d n : ℕ} {π : EuclideanSpace ℝ (Fin d)}
    (hπ : π ∈ probSimplex (Fin d)) {f g : (Fin n → Fin d) → ℝ} (hfg : ∀ x, f x ≤ g x) :
    iidExpect π f ≤ iidExpect π g :=
  Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hfg x) (sampleProb_nonneg hπ x)

/-- Fubini decomposition of `iidExpect` on `Fin (n + 1) → Fin d` via `Fin.cons`. -/
lemma iidExpect_succ {d n : ℕ} (π : EuclideanSpace ℝ (Fin d))
    (F : (Fin (n + 1) → Fin d) → ℝ) :
    iidExpect π F =
      iidExpect π (fun y : Fin n → Fin d ↦ ∑ a : Fin d, π a * F (Fin.cons a y)) := by
  rw [iidExpect_def, ← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Fin d)).sum_comp,
    Fintype.sum_prod_type, Finset.sum_comm]
  simp only [iidExpect_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  change sampleProb π (Fin.cons a y) * F (Fin.cons a y) =
    sampleProb π y * (π a * F (Fin.cons a y))
  rw [sampleProb_cons]; ring

/-- Factoring $\mathbb{E}_\pi[h(X_k)\,g(X^n)] = (\sum_a \pi_a h(a))\,\mathbb{E}_\pi[g(X^n)]$
when $g$ does not depend on coordinate $k$. -/
lemma iidExpect_mul_of_update_eq {d n : ℕ} {π : EuclideanSpace ℝ (Fin d)}
    (hπ : π ∈ probSimplex (Fin d)) (k : Fin n) (h : Fin d → ℝ)
    {g : (Fin n → Fin d) → ℝ}
    (hg : ∀ (x : Fin n → Fin d) (a : Fin d), g (Function.update x k a) = g x) :
    iidExpect π (fun x ↦ h (x k) * g x) = (∑ a : Fin d, π a * h a) * iidExpect π g := by
  let F : Fin n → Fin d → ℝ := fun _ ↦ π.ofLp
  have hsplit : ∀ φ : (Fin n → Fin d) → ℝ,
      iidExpect π φ = ∑ a : Fin d, ∑ θo : OtherTypes (fun _ : Fin n ↦ Fin d) k,
        π a * otherTypeDist F k θo * φ (extendProfile k a θo) := by
    intro φ; rw [iidExpect_def, sum_typeProfile_eq_sum_otherTypes k]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun θo _ ↦ ?_
    rw [sampleProb_def, prodTypeDist_extendProfile]
  rw [hsplit (fun x ↦ h (x k) * g x), Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hsplit g]
  have hinv : ∀ (b : Fin d) (θo : OtherTypes (fun _ : Fin n ↦ Fin d) k),
      g (extendProfile k b θo) = g (extendProfile k a θo) := by
    intro b θo
    have hup : extendProfile k b θo = Function.update (extendProfile k a θo) k b := by
      rw [← extendProfile_restrictOther_eq_update, restrictOther_extendProfile]
    rw [hup, hg]
  have hsum_g :
      (∑ b : Fin d, ∑ θo : OtherTypes (fun _ : Fin n ↦ Fin d) k,
        π b * otherTypeDist F k θo * g (extendProfile k b θo)) =
      ∑ θo : OtherTypes (fun _ : Fin n ↦ Fin d) k,
        otherTypeDist F k θo * g (extendProfile k a θo) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun θo _ ↦ ?_
    have h1 : (∑ b : Fin d, π b * otherTypeDist F k θo * g (extendProfile k b θo)) =
        (∑ b : Fin d, π b) * (otherTypeDist F k θo * g (extendProfile k a θo)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hinv b θo, mul_assoc]
    rw [h1, sum_eq_one_of_mem_probSimplex hπ, one_mul]
  rw [hsum_g, Finset.mul_sum]
  refine Finset.sum_congr rfl fun θo _ ↦ ?_
  rw [extendProfile_self]; ring

/-- Single-coordinate marginal expectation `iidExpect π (fun x ↦ h (x k)) = ∑ a, π a * h a`. -/
lemma iidExpect_coord {d n : ℕ} {π : EuclideanSpace ℝ (Fin d)}
    (hπ : π ∈ probSimplex (Fin d)) (k : Fin n) (h : Fin d → ℝ) :
    iidExpect π (fun x ↦ h (x k)) = ∑ a : Fin d, π a * h a := by
  have h1 := iidExpect_mul_of_update_eq hπ k h (g := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl)
  simpa [iidExpect_const hπ] using h1

/-- `iidExpect π (fun x ↦ if x k = i then 1 else 0) = π i`. -/
lemma iidExpect_indicator_eq {d n : ℕ} {π : EuclideanSpace ℝ (Fin d)}
    (hπ : π ∈ probSimplex (Fin d)) (k : Fin n) (i : Fin d) :
    iidExpect π (fun x ↦ if x k = i then (1 : ℝ) else 0) = π i := by
  rw [iidExpect_coord hπ k (fun a ↦ if a = i then (1 : ℝ) else 0)]; simp

/-- `iidExpect π (fun x ↦ if x k ≠ i then 1 else 0) = 1 - π i`. -/
lemma iidExpect_indicator_ne {d n : ℕ} {π : EuclideanSpace ℝ (Fin d)}
    (hπ : π ∈ probSimplex (Fin d)) (k : Fin n) (i : Fin d) :
    iidExpect π (fun x ↦ if x k ≠ i then (1 : ℝ) else 0) = 1 - π i := by
  have h1 : (fun x : Fin n → Fin d ↦ if x k ≠ i then (1 : ℝ) else 0) =
      fun x ↦ 1 - if x k = i then (1 : ℝ) else 0 := by
    ext x; by_cases h : x k = i <;> simp [h]
  rw [h1, iidExpect_sub, iidExpect_const hπ, iidExpect_indicator_eq hπ]

/-- `iidExpect π (fun x ↦ if x k ∈ S then 1 else 0) = subsetMass π S`. -/
lemma iidExpect_indicator_mem {d n : ℕ} {π : EuclideanSpace ℝ (Fin d)}
    (hπ : π ∈ probSimplex (Fin d)) (k : Fin n) (S : Finset (Fin d)) :
    iidExpect π (fun x ↦ if x k ∈ S then (1 : ℝ) else 0) = subsetMass π S := by
  rw [iidExpect_coord hπ k (fun a ↦ if a ∈ S then (1 : ℝ) else 0), subsetMass_def]; simp

/-- `iidExpect π (fun x ↦ (symbolCount i x : ℝ)) = n * π i`. -/
lemma iidExpect_symbolCount {d n : ℕ} {π : EuclideanSpace ℝ (Fin d)}
    (hπ : π ∈ probSimplex (Fin d)) (i : Fin d) :
    iidExpect π (fun x : Fin n → Fin d ↦ (symbolCount i x : ℝ)) = (n : ℝ) * π i := by
  have hcast : (fun x : Fin n → Fin d ↦ (symbolCount i x : ℝ)) =
      fun x ↦ ∑ k : Fin n, if x k = i then (1 : ℝ) else 0 := by
    ext x; simp [symbolCount_eq_sum_ite]
  rw [hcast, iidExpect_sum]; simp [iidExpect_indicator_eq hπ]

/-- `iidExpect π (fun x ↦ (setCount S x : ℝ)) = n * subsetMass π S`. -/
lemma iidExpect_setCount {d n : ℕ} {π : EuclideanSpace ℝ (Fin d)}
    (hπ : π ∈ probSimplex (Fin d)) (S : Finset (Fin d)) :
    iidExpect π (fun x : Fin n → Fin d ↦ (setCount S x : ℝ)) = (n : ℝ) * subsetMass π S := by
  have hcast : (fun x : Fin n → Fin d ↦ (setCount S x : ℝ)) =
      fun x ↦ ∑ k : Fin n, if x k ∈ S then (1 : ℝ) else 0 := by
    ext x; simp [setCount_eq_sum_ite]
  rw [hcast, iidExpect_sum]; simp [iidExpect_indicator_mem hπ]

/-- Variance of binomial symbol count:
`iidExpect π (fun x ↦ (symbolCount i x - n * π i) ^ 2) = n * π i * (1 - π i)`. -/
lemma iidExpect_sq_symbolCount_sub {d n : ℕ} {π : EuclideanSpace ℝ (Fin d)}
    (hπ : π ∈ probSimplex (Fin d)) (i : Fin d) :
    iidExpect π (fun x : Fin n → Fin d ↦ ((symbolCount i x : ℝ) - (n : ℝ) * π i) ^ 2) =
      (n : ℝ) * π i * (1 - π i) := by
  let δ : Fin n → (Fin n → Fin d) → ℝ := fun k x ↦ (if x k = i then (1 : ℝ) else 0) - π i
  have hδ_mean : ∀ k : Fin n, iidExpect π (δ k) = 0 := fun k ↦ by
    simp [δ, iidExpect_sub, iidExpect_indicator_eq hπ, iidExpect_const hπ]
  have hδ_orth : ∀ {k m : Fin n}, k ≠ m → iidExpect π (fun x ↦ δ k x * δ m x) = 0 := by
    intro k m hkm
    have hinv : ∀ (x : Fin n → Fin d) (a : Fin d), δ m (Function.update x k a) = δ m x :=
      fun x a ↦ by simp [δ, Function.update_of_ne hkm.symm]
    have hfac := iidExpect_mul_of_update_eq hπ k
      (fun a ↦ (if a = i then (1 : ℝ) else 0) - π i) hinv
    change iidExpect π (fun x ↦ ((if x k = i then (1 : ℝ) else 0) - π i) * δ m x) = 0
    rw [hfac, hδ_mean m, mul_zero]
  have hδ_sq : ∀ k : Fin n, iidExpect π (fun x ↦ δ k x * δ k x) = π i * (1 - π i) := by
    intro k
    have hpoint : (fun x : Fin n → Fin d ↦ δ k x * δ k x) =
        fun x ↦ (1 - 2 * π i) * (if x k = i then (1 : ℝ) else 0) + π i ^ 2 := by
      ext x; dsimp [δ]; by_cases h : x k = i <;> simp [h] <;> ring
    rw [hpoint, iidExpect_add, iidExpect_const_mul, iidExpect_indicator_eq hπ,
      iidExpect_const hπ]; ring
  have hsum_δ : ∀ x : Fin n → Fin d,
      ((symbolCount i x : ℝ) - (n : ℝ) * π i) ^ 2 =
        ∑ k : Fin n, ∑ m : Fin n, δ k x * δ m x := by
    intro x
    have h1 : (symbolCount i x : ℝ) - (n : ℝ) * π i = ∑ k : Fin n, δ k x := by
      simp [δ, symbolCount_eq_sum_ite, Finset.sum_sub_distrib]
    rw [h1, sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _
  simp_rw [hsum_δ, iidExpect_sum]
  have hinner : ∀ k : Fin n,
      (∑ m : Fin n, iidExpect π (fun x ↦ δ k x * δ m x)) = π i * (1 - π i) := by
    intro k
    rw [Finset.sum_eq_single k]
    · exact hδ_sq k
    · intro m _ hmk; exact hδ_orth hmk.symm
    · intro hk; exact absurd (Finset.mem_univ k) hk
  simp [hinner, mul_assoc]

/-- Bias–variance identity for `iidExpect`. -/
lemma iidExpect_sq_eq_var_add_sq {d n : ℕ} {π : EuclideanSpace ℝ (Fin d)}
    (hπ : π ∈ probSimplex (Fin d)) (f : (Fin n → Fin d) → ℝ) :
    iidExpect π (fun x ↦ f x ^ 2) =
      iidExpect π (fun x ↦ (f x - iidExpect π f) ^ 2) + iidExpect π f ^ 2 := by
  have hpoint : (fun x : Fin n → Fin d ↦ (f x - iidExpect π f) ^ 2) =
      fun x ↦ f x ^ 2 - (2 * iidExpect π f * f x - iidExpect π f ^ 2) := by ext x; ring
  rw [hpoint, iidExpect_sub, iidExpect_sub, iidExpect_const_mul, iidExpect_const hπ]; ring

/-- Pointwise squared $\ell_2$ risk $\mathbb{E}_\pi[\|\pi - \hat\pi(X^n)\|^2]$. -/
noncomputable def estimatorL2Risk {d n : ℕ} (π : EuclideanSpace ℝ (Fin d))
    (πhat : (Fin n → Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  iidExpect π (fun x ↦ dist π (πhat x) ^ 2)

/-- Unfolding formula for `estimatorL2Risk`. -/
lemma estimatorL2Risk_def {d n : ℕ} (π : EuclideanSpace ℝ (Fin d))
    (πhat : (Fin n → Fin d) → EuclideanSpace ℝ (Fin d)) :
    estimatorL2Risk π πhat = iidExpect π (fun x ↦ dist π (πhat x) ^ 2) := by rfl

/-- Pointwise squared $\ell_2$ risk is nonnegative on `probSimplex (Fin d)`. -/
lemma estimatorL2Risk_nonneg {d n : ℕ} {π : EuclideanSpace ℝ (Fin d)}
    (hπ : π ∈ probSimplex (Fin d)) (πhat : (Fin n → Fin d) → EuclideanSpace ℝ (Fin d)) :
    0 ≤ estimatorL2Risk π πhat :=
  iidExpect_nonneg hπ fun x ↦ sq_nonneg (dist π (πhat x))

/-- Worst-case squared $\ell_2$ risk $R(S, \hat\pi) = \sup_{\pi \in S}
\mathbb{E}_\pi[\|\pi - \hat\pi(X^n)\|^2]$. -/
noncomputable def worstCaseL2Risk {d n : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (πhat : (Fin n → Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup ((fun π ↦ estimatorL2Risk π πhat) '' S)

/-- Unfolding formula for `worstCaseL2Risk`. -/
lemma worstCaseL2Risk_def {d n : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (πhat : (Fin n → Fin d) → EuclideanSpace ℝ (Fin d)) :
    worstCaseL2Risk S πhat = sSup ((fun π ↦ estimatorL2Risk π πhat) '' S) := by rfl

/-- Boundedness above of the risk image on any `S ⊆ probSimplex (Fin d)`. -/
lemma bddAbove_estimatorL2Risk_image {d n : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : S ⊆ probSimplex (Fin d)) (πhat : (Fin n → Fin d) → EuclideanSpace ℝ (Fin d)) :
    BddAbove ((fun π ↦ estimatorL2Risk π πhat) '' S) := by
  refine ⟨∑ x : Fin n → Fin d, ∑ i : Fin d, (1 + |πhat x i|) ^ 2, ?_⟩
  rintro _ ⟨π, hπS, rfl⟩
  have hπ := hS hπS
  refine Finset.sum_le_sum fun x _ ↦ ?_
  calc
    sampleProb π x * dist π (πhat x) ^ 2
      ≤ 1 * dist π (πhat x) ^ 2 :=
        mul_le_mul_of_nonneg_right (sampleProb_le_one hπ x) (sq_nonneg _)
    _ = ∑ i : Fin d, (π i - πhat x i) ^ 2 := by rw [one_mul, dist_sq_eq_sum_sq_sub]
    _ ≤ ∑ i : Fin d, (1 + |πhat x i|) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h1 : |π i - πhat x i| ≤ 1 + |πhat x i| := by
          calc
            |π i - πhat x i| ≤ |π i| + |πhat x i| := abs_sub _ _
            _ = π i + |πhat x i| := by rw [abs_of_nonneg (coord_nonneg_of_mem_probSimplex hπ i)]
            _ ≤ 1 + |πhat x i| := by linarith [coord_le_one_of_mem_probSimplex hπ i]
        rw [← sq_abs (π i - πhat x i)]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2

/-- For `π ∈ S ⊆ probSimplex (Fin d)`, `estimatorL2Risk π πhat ≤ worstCaseL2Risk S πhat`. -/
lemma estimatorL2Risk_le_worstCaseL2Risk {d n : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : S ⊆ probSimplex (Fin d)) {π : EuclideanSpace ℝ (Fin d)} (hπS : π ∈ S)
    (πhat : (Fin n → Fin d) → EuclideanSpace ℝ (Fin d)) :
    estimatorL2Risk π πhat ≤ worstCaseL2Risk S πhat :=
  le_csSup (bddAbove_estimatorL2Risk_image hS πhat) (Set.mem_image_of_mem _ hπS)

/-- Characterization `worstCaseL2Risk S πhat ≤ B ↔ ∀ π ∈ S, estimatorL2Risk π πhat ≤ B`. -/
lemma worstCaseL2Risk_le_iff {d n : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : S ⊆ probSimplex (Fin d)) (hne : S.Nonempty)
    {πhat : (Fin n → Fin d) → EuclideanSpace ℝ (Fin d)} {B : ℝ} :
    worstCaseL2Risk S πhat ≤ B ↔ ∀ π ∈ S, estimatorL2Risk π πhat ≤ B := by
  rw [worstCaseL2Risk_def,
    csSup_le_iff (bddAbove_estimatorL2Risk_image hS πhat) (hne.image _),
    Set.forall_mem_image]

/-- Nonnegativity of `worstCaseL2Risk` on `S ⊆ probSimplex (Fin d)`. -/
lemma worstCaseL2Risk_nonneg {d n : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : S ⊆ probSimplex (Fin d)) (πhat : (Fin n → Fin d) → EuclideanSpace ℝ (Fin d)) :
    0 ≤ worstCaseL2Risk S πhat := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨π, hπS⟩
  · simp [worstCaseL2Risk_def]
  · exact (estimatorL2Risk_nonneg (hS hπS) πhat).trans
      (estimatorL2Risk_le_worstCaseL2Risk hS hπS πhat)

/-- Monotonicity of `worstCaseL2Risk` in `S`. -/
lemma worstCaseL2Risk_mono {d n : ℕ} {S₁ S₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hS₁₂ : S₁ ⊆ S₂) (hS₂ : S₂ ⊆ probSimplex (Fin d))
    (hne₁ : S₁.Nonempty) (πhat : (Fin n → Fin d) → EuclideanSpace ℝ (Fin d)) :
    worstCaseL2Risk S₁ πhat ≤ worstCaseL2Risk S₂ πhat := by
  rw [worstCaseL2Risk_le_iff (hS₁₂.trans hS₂) hne₁]
  exact fun π hπ ↦ estimatorL2Risk_le_worstCaseL2Risk hS₂ (hS₁₂ hπ) πhat

/-- Minimax squared $\ell_2$ risk $R^*(S) = \inf_{\hat\pi} R(S, \hat\pi)$. -/
noncomputable def minimaxL2Risk {d n : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sInf (Set.range (worstCaseL2Risk (n := n) S))

/-- Unfolding formula for `minimaxL2Risk`. -/
lemma minimaxL2Risk_def {d n : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) :
    minimaxL2Risk (n := n) S = sInf (Set.range (worstCaseL2Risk (n := n) S)) := by rfl

/-- Lower boundedness of `Set.range (worstCaseL2Risk S)`. -/
lemma bddBelow_range_worstCaseL2Risk {d n : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : S ⊆ probSimplex (Fin d)) : BddBelow (Set.range (worstCaseL2Risk (n := n) S)) := by
  refine ⟨0, ?_⟩; rintro _ ⟨πhat, rfl⟩; exact worstCaseL2Risk_nonneg hS πhat

/-- For `S ⊆ probSimplex (Fin d)`, `minimaxL2Risk S ≤ worstCaseL2Risk S πhat`. -/
lemma minimaxL2Risk_le_worstCaseL2Risk {d n : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : S ⊆ probSimplex (Fin d)) (πhat : (Fin n → Fin d) → EuclideanSpace ℝ (Fin d)) :
    minimaxL2Risk (n := n) S ≤ worstCaseL2Risk S πhat :=
  csInf_le (bddBelow_range_worstCaseL2Risk hS) (Set.mem_range_self πhat)

/-- `B ≤ minimaxL2Risk S` if `B ≤ worstCaseL2Risk S πhat` for every estimator `πhat`. -/
lemma le_minimaxL2Risk {d n : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))} {B : ℝ}
    (hB : ∀ πhat : (Fin n → Fin d) → EuclideanSpace ℝ (Fin d), B ≤ worstCaseL2Risk S πhat) :
    B ≤ minimaxL2Risk (n := n) S :=
  le_csInf (Set.range_nonempty _) (Set.forall_mem_range.mpr hB)

/-- Characterization `B ≤ minimaxL2Risk S ↔ ∀ πhat, B ≤ worstCaseL2Risk S πhat`. -/
lemma le_minimaxL2Risk_iff {d n : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : S ⊆ probSimplex (Fin d)) {B : ℝ} :
    B ≤ minimaxL2Risk (n := n) S ↔
      ∀ πhat : (Fin n → Fin d) → EuclideanSpace ℝ (Fin d), B ≤ worstCaseL2Risk S πhat := by
  rw [minimaxL2Risk_def,
    le_csInf_iff (bddBelow_range_worstCaseL2Risk hS) (Set.range_nonempty _),
    Set.forall_mem_range]

/-- Nonnegativity of `minimaxL2Risk` on `S ⊆ probSimplex (Fin d)`. -/
lemma minimaxL2Risk_nonneg {d n : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : S ⊆ probSimplex (Fin d)) : 0 ≤ minimaxL2Risk (n := n) S :=
  le_minimaxL2Risk (worstCaseL2Risk_nonneg hS)

/-- Monotonicity of `minimaxL2Risk` in `S` when `S₁` is nonempty. -/
lemma minimaxL2Risk_mono {d n : ℕ} {S₁ S₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hS₁₂ : S₁ ⊆ S₂) (hS₂ : S₂ ⊆ probSimplex (Fin d)) (hne₁ : S₁.Nonempty) :
    minimaxL2Risk (n := n) S₁ ≤ minimaxL2Risk (n := n) S₂ :=
  le_minimaxL2Risk fun πhat ↦
    (minimaxL2Risk_le_worstCaseL2Risk (hS₁₂.trans hS₂) πhat).trans
      (worstCaseL2Risk_mono hS₁₂ hS₂ hne₁ πhat)

/-- Continuity of `estimatorL2Risk · πhat` on `EuclideanSpace ℝ (Fin d)`. -/
lemma continuous_estimatorL2Risk {d n : ℕ}
    (πhat : (Fin n → Fin d) → EuclideanSpace ℝ (Fin d)) :
    Continuous (fun π : EuclideanSpace ℝ (Fin d) ↦ estimatorL2Risk (n := n) π πhat) := by
  simp only [estimatorL2Risk_def, iidExpect_def, sampleProb_eq_prod]
  fun_prop

/-- For `π₀ ∈ probSimplex (Fin d)` and `0 < Δ`, the open-simplex local ball
`probSimplexInt (Fin d) ∩ Metric.closedBall π₀ Δ` has the same worst-case risk as the
closed-simplex local ball `probSimplex (Fin d) ∩ Metric.closedBall π₀ Δ` for every estimator. -/
lemma worstCaseL2Risk_probSimplexInt_eq_probSimplex_of_pos {d n : ℕ}
    {π₀ : EuclideanSpace ℝ (Fin d)} (hπ₀ : π₀ ∈ probSimplex (Fin d)) {Δ : ℝ} (hΔ : 0 < Δ)
    (πhat : (Fin n → Fin d) → EuclideanSpace ℝ (Fin d)) :
    worstCaseL2Risk (n := n) (probSimplexInt (Fin d) ∩ Metric.closedBall π₀ Δ) πhat =
      worstCaseL2Risk (n := n) (probSimplex (Fin d) ∩ Metric.closedBall π₀ Δ) πhat := by
  have : Nonempty (Fin d) := (mem_probSimplex_iff_isProbDist.mp hπ₀).nonempty
  have hsub : probSimplexInt (Fin d) ∩ Metric.closedBall π₀ Δ ⊆
      probSimplex (Fin d) ∩ Metric.closedBall π₀ Δ :=
    Set.inter_subset_inter_left _ (probSimplexInt_subset_probSimplex (Fin d))
  have hS_closed : probSimplex (Fin d) ∩ Metric.closedBall π₀ Δ ⊆ probSimplex (Fin d) :=
    Set.inter_subset_left
  have hS_open : probSimplexInt (Fin d) ∩ Metric.closedBall π₀ Δ ⊆ probSimplex (Fin d) :=
    hsub.trans hS_closed
  let b : EuclideanSpace ℝ (Fin d) := simplexBarycenter (Fin d)
  have hb_int : b ∈ probSimplexInt (Fin d) := simplexBarycenter_mem_probSimplexInt
  let s : ℝ := min (1 / 2 : ℝ) (Δ / (dist b π₀ + 1))
  have hs_pos : 0 < s :=
    lt_min (by norm_num) (div_pos hΔ (by linarith [dist_nonneg (x := b) (y := π₀)]))
  have hs_le_one : s ≤ 1 := (min_le_left _ _).trans (by norm_num)
  let q : EuclideanSpace ℝ (Fin d) := (1 - s) • π₀ + s • b
  have hq_int : q ∈ probSimplexInt (Fin d) := by
    rw [mem_probSimplexInt_iff, mem_probSimplex_iff]
    refine ⟨⟨fun i ↦ add_nonneg (mul_nonneg (sub_nonneg.mpr hs_le_one)
      (coord_nonneg_of_mem_probSimplex hπ₀ i))
      (mul_nonneg hs_pos.le (coord_pos_of_mem_probSimplexInt hb_int i).le), ?_⟩, fun i ↦ ?_⟩
    · simp only [q, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, sum_eq_one_of_mem_probSimplex hπ₀,
        sum_eq_one_of_mem_probSimplex (probSimplexInt_subset_probSimplex (Fin d) hb_int)]
      ring
    · have h1 : 0 ≤ (1 - s) * π₀ i :=
        mul_nonneg (sub_nonneg.mpr hs_le_one) (coord_nonneg_of_mem_probSimplex hπ₀ i)
      have h2 : 0 < s * b i := mul_pos hs_pos (coord_pos_of_mem_probSimplexInt hb_int i)
      simpa [q] using add_pos_of_nonneg_of_pos h1 h2
  have hq_ball : q ∈ Metric.closedBall π₀ Δ := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hq_sub : q - π₀ = s • (b - π₀) := by
      ext i; simp only [q, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hq_sub, norm_smul, Real.norm_of_nonneg hs_pos.le, ← dist_eq_norm]
    have hpos_d : 0 < dist b π₀ + 1 := by linarith [dist_nonneg (x := b) (y := π₀)]
    have hs_div : s ≤ Δ / (dist b π₀ + 1) := min_le_right _ _
    have hmul : s * (dist b π₀ + 1) ≤ Δ := (le_div_iff₀ hpos_d).mp hs_div
    nlinarith [hs_pos]
  have hne_open : (probSimplexInt (Fin d) ∩ Metric.closedBall π₀ Δ).Nonempty :=
    ⟨q, hq_int, hq_ball⟩
  refine le_antisymm
    (worstCaseL2Risk_mono hsub hS_closed hne_open πhat) ?_
  have hne_closed : (probSimplex (Fin d) ∩ Metric.closedBall π₀ Δ).Nonempty :=
    ⟨π₀, hπ₀, Metric.mem_closedBall_self hΔ.le⟩
  rw [worstCaseL2Risk_le_iff hS_closed hne_closed]
  intro π hπ
  have hseq_mem : ∀ k : ℕ,
      (1 - ((k : ℝ) + 2)⁻¹) • π + ((k : ℝ) + 2)⁻¹ • q ∈
        probSimplexInt (Fin d) ∩ Metric.closedBall π₀ Δ := by
    intro k
    have ht_pos : 0 < ((k : ℝ) + 2)⁻¹ := by positivity
    have ht_le : ((k : ℝ) + 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    refine ⟨?_, ?_⟩
    · rw [mem_probSimplexInt_iff, mem_probSimplex_iff]
      refine ⟨⟨fun i ↦ add_nonneg (mul_nonneg (sub_nonneg.mpr ht_le)
        (coord_nonneg_of_mem_probSimplex hπ.1 i))
        (mul_nonneg ht_pos.le (coord_pos_of_mem_probSimplexInt hq_int i).le), ?_⟩, fun i ↦ ?_⟩
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, sum_eq_one_of_mem_probSimplex hπ.1,
          sum_eq_one_of_mem_probSimplex (probSimplexInt_subset_probSimplex (Fin d) hq_int)]
        ring
      · have h1 : 0 ≤ (1 - ((k : ℝ) + 2)⁻¹) * π i :=
          mul_nonneg (sub_nonneg.mpr ht_le) (coord_nonneg_of_mem_probSimplex hπ.1 i)
        have h2 : 0 < ((k : ℝ) + 2)⁻¹ * q i :=
          mul_pos ht_pos (coord_pos_of_mem_probSimplexInt hq_int i)
        simpa using add_pos_of_nonneg_of_pos h1 h2
    · exact convex_closedBall π₀ Δ hπ.2 hq_ball (sub_nonneg.mpr ht_le) ht_pos.le (by ring)
  have htend_t : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp
      (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have htend_seq : Filter.Tendsto
      (fun k : ℕ ↦ (1 - ((k : ℝ) + 2)⁻¹) • π + ((k : ℝ) + 2)⁻¹ • q)
      Filter.atTop (nhds π) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ)).sub htend_t).smul
      (tendsto_const_nhds (x := π))).add (htend_t.smul (tendsto_const_nhds (x := q)))
    simpa using h1
  have htend_risk :=
    ((continuous_estimatorL2Risk (n := n) πhat).continuousAt.tendsto).comp htend_seq
  exact le_of_tendsto htend_risk (Filter.Eventually.of_forall fun k ↦
    estimatorL2Risk_le_worstCaseL2Risk hS_open (hseq_mem k) πhat)

/-- For every `π₀ ∈ probSimplex (Fin d)` and `Δ ≥ 0`, the minimax risk on the open-simplex local
ball `probSimplexInt (Fin d) ∩ Metric.closedBall π₀ Δ` equals the minimax risk on the
closed-simplex local ball `probSimplex (Fin d) ∩ Metric.closedBall π₀ Δ`. -/
lemma minimaxL2Risk_probSimplexInt_eq_probSimplex {d n : ℕ}
    {π₀ : EuclideanSpace ℝ (Fin d)} (hπ₀ : π₀ ∈ probSimplex (Fin d)) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    minimaxL2Risk (n := n) (probSimplexInt (Fin d) ∩ Metric.closedBall π₀ Δ) =
      minimaxL2Risk (n := n) (probSimplex (Fin d) ∩ Metric.closedBall π₀ Δ) := by
  rcases eq_or_lt_of_le hΔ with rfl | hΔ_pos
  · have hS_open : probSimplexInt (Fin d) ∩ Metric.closedBall π₀ 0 ⊆ probSimplex (Fin d) :=
      (Set.inter_subset_inter_left _ (probSimplexInt_subset_probSimplex (Fin d))).trans
        Set.inter_subset_left
    have hS_closed : probSimplex (Fin d) ∩ Metric.closedBall π₀ 0 ⊆ probSimplex (Fin d) :=
      Set.inter_subset_left
    have hopen_zero :
        minimaxL2Risk (n := n) (probSimplexInt (Fin d) ∩ Metric.closedBall π₀ 0) = 0 := by
      refine le_antisymm ?_ (minimaxL2Risk_nonneg hS_open)
      refine (minimaxL2Risk_le_worstCaseL2Risk hS_open (fun _ ↦ π₀)).trans (le_of_eq ?_)
      by_cases hπ₀_int : π₀ ∈ probSimplexInt (Fin d)
      · have hset : probSimplexInt (Fin d) ∩ Metric.closedBall π₀ 0 = {π₀} := by
          ext π; simp [hπ₀_int]
        rw [worstCaseL2Risk_def, hset, Set.image_singleton, csSup_singleton, estimatorL2Risk_def]
        simp
      · have hset : probSimplexInt (Fin d) ∩ Metric.closedBall π₀ 0 = ∅ := by
          ext π; simp only [Set.mem_inter_iff, Metric.mem_closedBall, dist_le_zero,
            Set.mem_empty_iff_false, iff_false, not_and]
          intro h1 h2; exact hπ₀_int (h2 ▸ h1)
        rw [worstCaseL2Risk_def, hset, Set.image_empty, Real.sSup_empty]
    have hclosed_zero :
        minimaxL2Risk (n := n) (probSimplex (Fin d) ∩ Metric.closedBall π₀ 0) = 0 := by
      refine le_antisymm ?_ (minimaxL2Risk_nonneg hS_closed)
      refine (minimaxL2Risk_le_worstCaseL2Risk hS_closed (fun _ ↦ π₀)).trans (le_of_eq ?_)
      have hset : probSimplex (Fin d) ∩ Metric.closedBall π₀ 0 = {π₀} := by
        ext π; simp [hπ₀]
      rw [worstCaseL2Risk_def, hset, Set.image_singleton, csSup_singleton, estimatorL2Risk_def]
      simp
    rw [hopen_zero, hclosed_zero]
  · simp only [minimaxL2Risk_def]
    congr 1; ext y
    simp only [Set.mem_range, worstCaseL2Risk_probSimplexInt_eq_probSimplex_of_pos hπ₀ hΔ_pos]

end IIDExpectationAndRisk

/-! ### 3. Randomized Markov-Kernel Minimax Bridge -/

section RandomizedMinimaxBridge

/-- Canonical data-generating Markov kernel `Kernel S (Fin n → Fin d)` sending `π ∈ S` to the
i.i.d. product sample measure on `Fin n → Fin d`. -/
noncomputable def sampleKernel {d n : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : S ⊆ probSimplex (Fin d)) : Kernel (↥S) (Fin n → Fin d) :=
  Kernel.mk (fun π : ↥S ↦ (isProbDist_sampleProb (n := n) (hS π.2)).toPMF.toMeasure) <| by
    refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
    classical
    have hfun : (fun π : ↥S ↦
        (isProbDist_sampleProb (n := n) (hS π.2)).toPMF.toMeasure s) =
        fun π : ↥S ↦ ∑ x : Fin n → Fin d,
          if x ∈ s then ENNReal.ofReal (sampleProb π.1 x) else 0 := by
      ext π
      rw [PMF.toMeasure_apply_fintype]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x ∈ s
      · simp [Set.indicator, hx, IsProbDist.toPMF_apply]
      · simp [Set.indicator, hx]
    rw [hfun]
    refine Finset.measurable_sum Finset.univ fun x _ ↦ ?_
    by_cases hx : x ∈ s
    · simp only [hx, ↓reduceIte]
      have hcont : Continuous (fun π : ↥S ↦ sampleProb π.1 x) := by
        simp only [sampleProb_eq_prod]
        have hcont_s : ∀ t : Finset (Fin n),
            Continuous (fun π : ↥S ↦ ∏ k ∈ t, π.1 (x k)) := fun t ↦ by
          induction t using Finset.induction_on with
          | empty => simpa using continuous_const
          | @insert k t hkt ih =>
              simp_rw [Finset.prod_insert hkt]
              exact ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) (x k)).comp
                continuous_subtype_val).mul ih
        exact hcont_s Finset.univ
      exact ENNReal.continuous_ofReal.measurable.comp hcont.measurable
    · simp only [hx, ↓reduceIte]; exact measurable_const

/-- `sampleKernel hS` is a Markov kernel. -/
scoped instance isMarkovKernel_sampleKernel {d n : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : S ⊆ probSimplex (Fin d)) : IsMarkovKernel (sampleKernel (n := n) hS) :=
  ⟨fun π ↦ by
    change IsProbabilityMeasure ((isProbDist_sampleProb (n := n) (hS π.2)).toPMF.toMeasure)
    infer_instance⟩

/-- Evaluation of `sampleKernel hS` on a singleton `{x}` equals `ENNReal.ofReal (sampleProb π.1 x)`.
-/
lemma sampleKernel_apply_singleton {d n : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : S ⊆ probSimplex (Fin d)) (π : ↥S) (x : Fin n → Fin d) :
    sampleKernel (n := n) hS π {x} = ENNReal.ofReal (sampleProb π.1 x) := by
  change (isProbDist_sampleProb (n := n) (hS π.2)).toPMF.toMeasure {x} = _
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact (isProbDist_sampleProb (n := n) (hS π.2)).toPMF_apply x

/-- Canonical squared $\ell_2$ loss `sqL2Loss S π y = ENNReal.ofReal (dist π.1 y ^ 2)`. -/
noncomputable def sqL2Loss {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) (π : ↥S)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ENNReal.ofReal (dist π.1 y ^ 2)

/-- Measurability of `sqL2Loss S π`. -/
lemma measurable_sqL2Loss {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) (π : ↥S) :
    Measurable (sqL2Loss S π) :=
  (ENNReal.continuous_ofReal.comp ((continuous_const.dist continuous_id).pow 2)).measurable

/-- Parameter risk of a Markov-kernel estimator `κ` expressed as a finite sum over samples. -/
lemma estimatorRisk_sampleKernel_eq_sum {d n : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : S ⊆ probSimplex (Fin d)) (κ : Kernel (Fin n → Fin d) (EuclideanSpace ℝ (Fin d)))
    (π : ↥S) :
    estimatorRisk (sqL2Loss S) (sampleKernel (n := n) hS) κ π =
      ∑ x : Fin n → Fin d, ENNReal.ofReal (sampleProb π.1 x) *
        ∫⁻ y, ENNReal.ofReal (dist π.1 y ^ 2) ∂(κ x) := by
  rw [estimatorRisk_def, Kernel.lintegral_comp κ (sampleKernel hS) π (measurable_sqL2Loss S π),
    lintegral_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [sampleKernel_apply_singleton, mul_comm]; rfl

/-- Parameter risk of a deterministic estimator `πhat` under `ProbabilityTheory.estimatorRisk`
matches `ENNReal.ofReal (estimatorL2Risk π.1 πhat)`. -/
theorem estimatorRisk_sampleKernel_deterministic {d n : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : S ⊆ probSimplex (Fin d)) (πhat : (Fin n → Fin d) → EuclideanSpace ℝ (Fin d))
    (π : ↥S) :
    estimatorRisk (sqL2Loss S) (sampleKernel (n := n) hS)
        (Kernel.deterministic πhat (measurable_of_finite πhat)) π =
      ENNReal.ofReal (estimatorL2Risk π.1 πhat) := by
  rw [estimatorRisk_sampleKernel_eq_sum, estimatorL2Risk_def, iidExpect_def]
  have hterm : ∀ x : Fin n → Fin d,
      ENNReal.ofReal (sampleProb π.1 x) *
          (∫⁻ y, ENNReal.ofReal (dist π.1 y ^ 2)
            ∂Kernel.deterministic πhat (measurable_of_finite πhat) x) =
        ENNReal.ofReal (sampleProb π.1 x * dist π.1 (πhat x) ^ 2) := fun x ↦ by
    rw [Kernel.deterministic_apply]
    change ENNReal.ofReal (sampleProb π.1 x) *
        (∫⁻ y, sqL2Loss S π y ∂Measure.dirac (πhat x)) = _
    rw [lintegral_dirac' _ (measurable_sqL2Loss S π), sqL2Loss,
      ENNReal.ofReal_mul (sampleProb_nonneg (hS π.2) x)]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦
    mul_nonneg (sampleProb_nonneg (hS π.2) x) (sq_nonneg _)]

private lemma integrable_sq_dist_of_lintegral_lt_top {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (π : EuclideanSpace ℝ (Fin d))
    (hfin : ∫⁻ y, ENNReal.ofReal (dist π y ^ 2) ∂μ < ⊤) :
    Integrable (fun y ↦ dist π y ^ 2) μ := by
  have hm : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ dist π y ^ 2) :=
    (continuous_const.dist continuous_id).pow 2 |>.measurable
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simpa [Real.norm_of_nonneg (sq_nonneg (dist π _)), ← ofReal_norm] using hfin

private lemma integrable_coord_of_lintegral_lt_top {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (π₁ : EuclideanSpace ℝ (Fin d)) (hfin : ∫⁻ y, ENNReal.ofReal (dist π₁ y ^ 2) ∂μ < ⊤)
    (i : Fin d) : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) μ := by
  have hsq : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ dist π₁ y ^ 2) μ :=
    integrable_sq_dist_of_lintegral_lt_top π₁ hfin
  have hbound : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      1 + 2 * (π₁ i) ^ 2 + 2 * dist π₁ y ^ 2) μ :=
    ((integrable_const _).add (hsq.const_mul 2))
  refine hbound.mono'
    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y ↦ ?_)
  have h1 : ‖y i‖ ≤ 1 + (y i) ^ 2 := by
    rw [Real.norm_eq_abs]; cases abs_cases (y i) <;> nlinarith [sq_nonneg (|y i| - 1)]
  have h2 : (y i) ^ 2 ≤ 2 * (π₁ i) ^ 2 + 2 * (π₁ i - y i) ^ 2 := by
    nlinarith [sq_nonneg (2 * π₁ i - y i)]
  have h3 : (π₁ i - y i) ^ 2 ≤ dist π₁ y ^ 2 := by
    rw [dist_sq_eq_sum_sq_sub]
    exact Finset.single_le_sum (f := fun j : Fin d ↦ (π₁ j - y j) ^ 2)
      (fun j _ ↦ sq_nonneg (π₁ j - y j)) (Finset.mem_univ i)
  linarith

private lemma dist_sq_integral_le_integral_dist_sq {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {π₁ π : EuclideanSpace ℝ (Fin d)}
    (hfin₁ : ∫⁻ y, ENNReal.ofReal (dist π₁ y ^ 2) ∂μ < ⊤)
    (hfin : ∫⁻ y, ENNReal.ofReal (dist π y ^ 2) ∂μ < ⊤) :
    dist π (WithLp.toLp 2 (fun i : Fin d ↦ ∫ y, y i ∂μ)) ^ 2 ≤ ∫ y, dist π y ^ 2 ∂μ := by
  let pmean : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i : Fin d ↦ ∫ y, y i ∂μ)
  have hsq : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ dist π y ^ 2) μ :=
    integrable_sq_dist_of_lintegral_lt_top π hfin
  have hint_coord : ∀ i : Fin d, Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) μ :=
    integrable_coord_of_lintegral_lt_top π₁ hfin₁
  have hcoord_sq : ∀ i : Fin d,
      Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ (π i - y i) ^ 2) μ := fun i ↦ by
    refine hsq.mono'
      (((continuous_const.sub
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)).pow 2).measurable.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), dist_sq_eq_sum_sq_sub]
    exact Finset.single_le_sum (f := fun j : Fin d ↦ (π j - y j) ^ 2)
      (fun j _ ↦ sq_nonneg (π j - y j)) (Finset.mem_univ i)
  have hle_i : ∀ i : Fin d, (π i - pmean i) ^ 2 ≤ ∫ y, (π i - y i) ^ 2 ∂μ := fun i ↦ by
    have hlin1 : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
        (π i - pmean i) ^ 2 + 2 * (π i - pmean i) * (pmean i - y i)) μ :=
      (integrable_const _).add (((integrable_const _).sub (hint_coord i)).const_mul _)
    have hlin2 : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ (pmean i - y i) ^ 2) μ := by
      have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ (pmean i - y i) ^ 2) =
          fun y ↦ (π i - y i) ^ 2 -
            ((π i - pmean i) ^ 2 + 2 * (π i - pmean i) * (pmean i - y i)) := by ext y; ring
      rw [heq]; exact (hcoord_sq i).sub hlin1
    have hsum : (fun y : EuclideanSpace ℝ (Fin d) ↦ (π i - y i) ^ 2) =
        fun y ↦ ((π i - pmean i) ^ 2 + 2 * (π i - pmean i) * (pmean i - y i)) +
          (pmean i - y i) ^ 2 := by ext y; ring
    have hint_diff : ∫ y, (pmean i - y i) ∂μ = 0 := by
      rw [integral_sub (integrable_const _) (hint_coord i), integral_const, probReal_univ,
        one_smul]
      exact sub_self _
    have hlin_zero : ∫ y, ((π i - pmean i) ^ 2 + 2 * (π i - pmean i) * (pmean i - y i)) ∂μ =
        (π i - pmean i) ^ 2 := by
      have hmul : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
          (2 * (π i - pmean i)) * (pmean i - y i)) μ :=
        ((integrable_const _).sub (hint_coord i)).const_mul _
      have heq_f : (fun y : EuclideanSpace ℝ (Fin d) ↦
          (π i - pmean i) ^ 2 + 2 * (π i - pmean i) * (pmean i - y i)) =
          fun y ↦ (π i - pmean i) ^ 2 + (2 * (π i - pmean i)) * (pmean i - y i) := by
        ext y; ring
      rw [heq_f, integral_add (integrable_const _) hmul, integral_const, probReal_univ, one_smul,
        integral_const_mul, hint_diff, mul_zero, add_zero]
    rw [hsum, integral_add hlin1 hlin2, hlin_zero]
    exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _)
  rw [dist_sq_eq_sum_sq_sub]
  calc ∑ i : Fin d, (π i - pmean i) ^ 2
      ≤ ∑ i : Fin d, ∫ y, (π i - y i) ^ 2 ∂μ := Finset.sum_le_sum fun i _ ↦ hle_i i
    _ = ∫ y, (∑ i : Fin d, (π i - y i) ^ 2) ∂μ :=
        (integral_finsetSum Finset.univ fun i _ ↦ hcoord_sq i).symm
    _ = ∫ y, dist π y ^ 2 ∂μ := by simp_rw [← dist_sq_eq_sum_sq_sub]

/-- Canonical randomized Markov-kernel minimax risk `ProbabilityTheory.minimaxRisk` equals
`ENNReal.ofReal (minimaxL2Risk S)` for any `S ⊆ probSimplex (Fin d)`. -/
theorem minimaxRisk_sampleKernel_eq_ofReal_minimaxL2Risk {d n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : S ⊆ probSimplex (Fin d)) :
    minimaxRisk (sqL2Loss S) (sampleKernel (n := n) hS) =
      ENNReal.ofReal (minimaxL2Risk (n := n) S) := by
  refine le_antisymm ?_ ?_
  · have hle : ∀ πhat : (Fin n → Fin d) → EuclideanSpace ℝ (Fin d),
        minimaxRisk (sqL2Loss S) (sampleKernel (n := n) hS) ≤
          ENNReal.ofReal (worstCaseL2Risk (n := n) S πhat) := fun πhat ↦ by
      refine (minimaxRisk_le_iSup_estimatorRisk (sqL2Loss S) (sampleKernel (n := n) hS)
        (Kernel.deterministic πhat (measurable_of_finite πhat))).trans ?_
      refine iSup_le fun π ↦ ?_
      rw [estimatorRisk_sampleKernel_deterministic]
      exact ENNReal.ofReal_le_ofReal (estimatorL2Risk_le_worstCaseL2Risk hS π.2 πhat)
    have hne : (minimaxRisk (sqL2Loss S) (sampleKernel (n := n) hS)) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle (fun _ ↦ 0))
    rw [← ENNReal.ofReal_toReal hne]
    refine ENNReal.ofReal_le_ofReal (le_minimaxL2Risk fun πhat ↦ ?_)
    have hle' := hle πhat
    exact ENNReal.toReal_le_of_le_ofReal (worstCaseL2Risk_nonneg hS πhat) hle'
  · rcases S.eq_empty_or_nonempty with rfl | hne
    · have h0 : minimaxL2Risk (n := n) (∅ : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
        refine le_antisymm ?_ (minimaxL2Risk_nonneg (Set.empty_subset _))
        refine (minimaxL2Risk_le_worstCaseL2Risk (Set.empty_subset _) (fun _ ↦ 0)).trans_eq ?_
        simp [worstCaseL2Risk_def]
      rw [h0, ENNReal.ofReal_zero]; exact bot_le
    · rw [le_minimaxRisk_iff]
      intro κ hκ
      by_cases htop : (⨆ π : ↥S, estimatorRisk (sqL2Loss S) (sampleKernel (n := n) hS) κ π) = ⊤
      · rw [htop]; exact le_top
      · have hfin_all : ∀ (π : ↥S) (x : Fin n → Fin d),
            0 < sampleProb π.1 x → ∫⁻ y, ENNReal.ofReal (dist π.1 y ^ 2) ∂(κ x) < ⊤ := by
          intro π x hx
          have hπ_lt : estimatorRisk (sqL2Loss S) (sampleKernel (n := n) hS) κ π < ⊤ :=
            lt_of_le_of_lt (le_iSup _ π) (lt_top_iff_ne_top.mpr htop)
          rw [estimatorRisk_sampleKernel_eq_sum] at hπ_lt
          have hx_lt : ENNReal.ofReal (sampleProb π.1 x) *
              ∫⁻ y, ENNReal.ofReal (dist π.1 y ^ 2) ∂(κ x) < ⊤ :=
            lt_of_le_of_lt
              (Finset.single_le_sum
                (f := fun y : Fin n → Fin d ↦ ENNReal.ofReal (sampleProb π.1 y) *
                  ∫⁻ z, ENNReal.ofReal (dist π.1 z ^ 2) ∂(κ y))
                (fun _ _ ↦ bot_le) (Finset.mem_univ x))
              hπ_lt
          rcases ENNReal.mul_lt_top_iff.mp hx_lt with h | h | h
          · exact h.2
          · exact absurd (by simpa [ENNReal.ofReal_eq_zero] using h) hx.not_ge
          · rw [h]; exact ENNReal.zero_lt_top
        classical
        let πhat : (Fin n → Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦
          if ∃ π₁ : ↥S, 0 < sampleProb π₁.1 x then
            WithLp.toLp 2 (fun i : Fin d ↦ ∫ y, y i ∂(κ x))
          else 0
        have hle_risk : ∀ π : ↥S,
            ENNReal.ofReal (estimatorL2Risk (n := n) π.1 πhat) ≤
              estimatorRisk (sqL2Loss S) (sampleKernel (n := n) hS) κ π := fun π ↦ by
          rw [estimatorRisk_sampleKernel_eq_sum, estimatorL2Risk_def, iidExpect_def,
            ENNReal.ofReal_sum_of_nonneg fun x _ ↦
              mul_nonneg (sampleProb_nonneg (hS π.2) x) (sq_nonneg _)]
          refine Finset.sum_le_sum fun x _ ↦ ?_
          rw [ENNReal.ofReal_mul (sampleProb_nonneg (hS π.2) x)]
          by_cases hx : sampleProb π.1 x = 0
          · simp [hx]
          · have hx_pos : 0 < sampleProb π.1 x :=
              lt_of_le_of_ne (sampleProb_nonneg (hS π.2) x) (Ne.symm hx)
            have hex : ∃ π₁ : ↥S, 0 < sampleProb π₁.1 x := ⟨π, hx_pos⟩
            have hπhat_x : πhat x = WithLp.toLp 2 (fun i : Fin d ↦ ∫ y, y i ∂(κ x)) := by
              dsimp [πhat]; split_ifs; rfl
            have hfin_π : ∫⁻ y, ENNReal.ofReal (dist π.1 y ^ 2) ∂(κ x) < ⊤ := hfin_all π x hx_pos
            have hκx : IsProbabilityMeasure (κ x) := hκ.isProbabilityMeasure x
            have hle_int : dist π.1 (πhat x) ^ 2 ≤ ∫ y, dist π.1 y ^ 2 ∂(κ x) := by
              rw [hπhat_x]
              exact dist_sq_integral_le_integral_dist_sq hfin_π hfin_π
            have hofReal : ENNReal.ofReal (dist π.1 (πhat x) ^ 2) ≤
                ∫⁻ y, ENNReal.ofReal (dist π.1 y ^ 2) ∂(κ x) := by
              refine (ENNReal.ofReal_le_ofReal hle_int).trans_eq ?_
              exact ofReal_integral_eq_lintegral_ofReal
                (integrable_sq_dist_of_lintegral_lt_top π.1 hfin_π)
                (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
            gcongr
        have hwc : ENNReal.ofReal (worstCaseL2Risk (n := n) S πhat) ≤
            ⨆ π : ↥S, estimatorRisk (sqL2Loss S) (sampleKernel (n := n) hS) κ π := by
          have hwc_le : worstCaseL2Risk (n := n) S πhat ≤
              (⨆ π : ↥S, estimatorRisk (sqL2Loss S) (sampleKernel (n := n) hS) κ π).toReal := by
            rw [worstCaseL2Risk_le_iff hS hne]
            intro π hπS
            have h1 := hle_risk ⟨π, hπS⟩
            have h2 := h1.trans (le_iSup _ (⟨π, hπS⟩ : ↥S))
            exact ENNReal.ofReal_le_iff_le_toReal htop |>.mp h2
          exact (ENNReal.ofReal_le_ofReal hwc_le).trans_eq (ENNReal.ofReal_toReal htop)
        exact (ENNReal.ofReal_le_ofReal (minimaxL2Risk_le_worstCaseL2Risk hS πhat)).trans hwc

/-- Explicit intended-domain joint non-vacuity witness for Section II-A: on `d = 2`, `n = 2`,
non-uniform interior center `π₀ = (1 / 4, 3 / 4)`, and radius `Δ = 1 / 4`, the open local ball
`S = probSimplexInt (Fin 2) ∩ Metric.closedBall π₀ (1 / 4)` contains `π₀` and
`π₁ = (5 / 16, 11 / 16)`, yields `0 < minimaxL2Risk (n := 2) S`, matches
`ProbabilityTheory.minimaxRisk`, and gives positive constant-barycenter risk at `π₀`. -/
theorem exists_intendedDomain_iidRisk_witness :
    let π₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 4 : ℝ), 3 / 4]
    let π₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(5 / 16 : ℝ), 11 / 16]
    let S : Set (EuclideanSpace ℝ (Fin 2)) := probSimplexInt (Fin 2) ∩ Metric.closedBall π₀ (1 / 4)
    π₀ ∈ probSimplexInt (Fin 2) ∧ π₀ ∈ S ∧ π₁ ∈ S ∧ π₀ ≠ simplexBarycenter (Fin 2) ∧
      0 < estimatorL2Risk (n := 2) π₀ (fun _ ↦ simplexBarycenter (Fin 2)) ∧
      0 < minimaxL2Risk (n := 2) S ∧
      minimaxRisk (sqL2Loss S) (sampleKernel (n := 2)
          (Set.inter_subset_left.trans (probSimplexInt_subset_probSimplex (Fin 2)))) =
        ENNReal.ofReal (minimaxL2Risk (n := 2) S) := by
  intro π₀ π₁ S
  have hS : S ⊆ probSimplex (Fin 2) :=
    Set.inter_subset_left.trans (probSimplexInt_subset_probSimplex (Fin 2))
  have hπ₀_int : π₀ ∈ probSimplexInt (Fin 2) := mem_probSimplexInt_iff.mpr
    ⟨mem_probSimplex_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num [π₀],
      by simp [π₀, Fin.sum_univ_two]; norm_num⟩, fun i ↦ by fin_cases i <;> norm_num [π₀]⟩
  have hπ₁_int : π₁ ∈ probSimplexInt (Fin 2) := mem_probSimplexInt_iff.mpr
    ⟨mem_probSimplex_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num [π₁],
      by simp [π₁, Fin.sum_univ_two]; norm_num⟩, fun i ↦ by fin_cases i <;> norm_num [π₁]⟩
  have hdist_sq : dist π₀ π₁ ^ 2 = (1 / 128 : ℝ) := by
    rw [dist_sq_eq_sum_sq_sub, Fin.sum_univ_two]; simp [π₀, π₁]; norm_num
  have hπ₀_S : π₀ ∈ S := ⟨hπ₀_int, Metric.mem_closedBall_self (by norm_num)⟩
  have hπ₁_S : π₁ ∈ S := ⟨hπ₁_int, Metric.mem_closedBall.mpr (dist_comm π₁ π₀ ▸
    le_of_sq_le_sq (by rw [hdist_sq]; norm_num) (by norm_num))⟩
  have hne : π₀ ≠ simplexBarycenter (Fin 2) := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [π₀, simplexBarycenter_apply] at h0
  have hmin_pos : 0 < minimaxL2Risk (n := 2) S := by
    let x0 : Fin 2 → Fin 2 := fun _ ↦ 0
    have hp0 : (1 / 16 : ℝ) ≤ sampleProb π₀ x0 := by simp [sampleProb_eq_prod, x0, π₀]; norm_num
    have hp1 : (1 / 16 : ℝ) ≤ sampleProb π₁ x0 := by simp [sampleProb_eq_prod, x0, π₁]; norm_num
    refine (by norm_num : (0 : ℝ) < 1 / 8192).trans_le (le_minimaxL2Risk fun πhat ↦ ?_)
    have he : ∀ p ∈ S, sampleProb p x0 * dist p (πhat x0) ^ 2 ≤ estimatorL2Risk (n := 2) p πhat :=
      fun p hp ↦ Finset.single_le_sum (f := fun x : Fin 2 → Fin 2 ↦
        sampleProb p x * dist p (πhat x) ^ 2)
        (fun x _ ↦ mul_nonneg (sampleProb_nonneg (hS hp) x) (sq_nonneg _)) (Finset.mem_univ x0)
    have h2 := dist_sq_le_two_mul_add π₀ (πhat x0) π₁; rw [dist_comm (πhat x0) π₁] at h2
    linarith [mul_le_mul_of_nonneg_right hp0 (sq_nonneg (dist π₀ (πhat x0))),
      mul_le_mul_of_nonneg_right hp1 (sq_nonneg (dist π₁ (πhat x0))),
      he π₀ hπ₀_S, he π₁ hπ₁_S, estimatorL2Risk_le_worstCaseL2Risk hS hπ₀_S πhat,
      estimatorL2Risk_le_worstCaseL2Risk hS hπ₁_S πhat]
  exact ⟨hπ₀_int, hπ₀_S, hπ₁_S, hne,
    by rw [estimatorL2Risk_def, iidExpect_const (hS hπ₀_S)]; exact pow_pos (dist_pos.mpr hne) 2,
    hmin_pos, minimaxRisk_sampleKernel_eq_ofReal_minimaxL2Risk hS⟩

end RandomizedMinimaxBridge

end Papers.arxiv_2601_08535
