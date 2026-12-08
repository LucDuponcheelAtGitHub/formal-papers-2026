module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Burgin, Anastasios Fragkos, David
   Kruzel, Michael Lacey, Amelia Stokolosa, "Reasonable bounds for Restricted Polynomial
   Progressions in $\mathbb F^n_p$", arXiv:2610.12831, https://arxiv.org/abs/2610.12831.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.Pi

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Discrete Complex $L^2(\pi)$, $\rho$-Noise Operator, and Efron--Stein Decomposition

Complex finite-PMF $L^2(\pi)$ (`ProbabilityTheory.pmfExpectC`, `pmfInner`, `pmfNormSq`),
$\rho$-noise kernels and operators (`rhoCorrelatedPMF`, `noiseOp1`, `noiseOp`, `noiseStability`),
Efron--Stein decomposition (`coordRestriction`, `coordCondExp`, `efronSteinProj`,
`efronSteinLowWeight`), stability bounds, embedding invariance, and `Fin 2 → Bool` witnesses.
Proved from standard Lean axioms. Source: `EfronSteinNoise.tex` (`\label{sec:efron-stein-noise}`).
-/

public section
noncomputable section
open Finset
open scoped BigOperators ENNReal
namespace ProbabilityTheory

/-! ### 1. Complex Finite PMF $L^2(\pi)$ Primitives -/
private lemma sum_pmf_toReal_eq_one {α : Type*} [Fintype α] (π : PMF α) :
    ∑ x : α, (π x).toReal = 1 := by
  simpa only [← PMF.toProbDist_apply] using π.isProbDist_toProbDist.sum_eq_one
section BasicPMF
variable {α : Type*} [Fintype α]
/-- Expectation of $f : \alpha \to \mathbb{C}$ under a finite PMF $\pi$. -/
def pmfExpectC (π : PMF α) (f : α → ℂ) : ℂ := ∑ x : α, ((π x).toReal : ℂ) * f x

/-- Definitional unfolding of `ProbabilityTheory.pmfExpectC`. -/
lemma pmfExpectC_def (π : PMF α) (f : α → ℂ) :
    pmfExpectC π f = ∑ x : α, ((π x).toReal : ℂ) * f x := by rfl

/-- Expectation of a constant complex function equals the constant. -/
@[simp] lemma pmfExpectC_const (π : PMF α) (c : ℂ) : pmfExpectC π (fun _ ↦ c) = c := by
  rw [pmfExpectC_def, ← sum_mul, ← Complex.ofReal_sum, sum_pmf_toReal_eq_one π]; simp

/-- Additivity of `ProbabilityTheory.pmfExpectC`. -/
lemma pmfExpectC_add (π : PMF α) (f g : α → ℂ) :
    pmfExpectC π (f + g) = pmfExpectC π f + pmfExpectC π g := by
  simp only [pmfExpectC_def, Pi.add_apply, mul_add, sum_add_distrib]

/-- Subtraction linearity of `ProbabilityTheory.pmfExpectC`. -/
lemma pmfExpectC_sub (π : PMF α) (f g : α → ℂ) :
    pmfExpectC π (f - g) = pmfExpectC π f - pmfExpectC π g := by
  simp only [pmfExpectC_def, Pi.sub_apply, mul_sub, sum_sub_distrib]

/-- Negation linearity of `ProbabilityTheory.pmfExpectC`. -/
lemma pmfExpectC_neg (π : PMF α) (f : α → ℂ) : pmfExpectC π (-f) = -pmfExpectC π f := by
  simp only [pmfExpectC_def, Pi.neg_apply, mul_neg, sum_neg_distrib]

/-- Scalar multiplication linearity of `ProbabilityTheory.pmfExpectC`. -/
lemma pmfExpectC_smul (π : PMF α) (c : ℂ) (f : α → ℂ) :
    pmfExpectC π (c • f) = c * pmfExpectC π f := by
  simp only [pmfExpectC_def, Pi.smul_apply, smul_eq_mul, mul_sum, mul_left_comm]

private lemma pmfExpectC_sum {β : Type*} (π : PMF α) (s : Finset β) (f : β → α → ℂ) :
    pmfExpectC π (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, pmfExpectC π (f i) := by
  simp only [pmfExpectC_def, mul_sum]; exact sum_comm

/-- Pushforward formula for `ProbabilityTheory.pmfExpectC` under `PMF.map`. -/
lemma pmfExpectC_map {β : Type*} [Fintype β] (π : PMF α) (g : α → β) (f : β → ℂ) :
    pmfExpectC (π.map g) f = pmfExpectC π (fun x ↦ f (g x)) := by
  classical
  rw [pmfExpectC_def, pmfExpectC_def]; simp only [PMF.map_apply, tsum_fintype]
  trans ∑ y : β, ∑ x : α, (if y = g x then ((π x).toReal : ℂ) * f y else 0)
  · refine sum_congr rfl fun y _ ↦ ?_
    rw [ENNReal.toReal_sum fun x _ ↦ by split_ifs; exacts [π.apply_ne_top x, by simp],
      Complex.ofReal_sum, sum_mul]; exact sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  · rw [sum_comm]; exact sum_congr rfl fun x _ ↦ by simp

/-- Uniform norm bound for `ProbabilityTheory.pmfExpectC`. -/
lemma norm_pmfExpectC_le_of_le (π : PMF α) {f : α → ℂ} {M : ℝ} (hf : ∀ x, ‖f x‖ ≤ M) :
    ‖pmfExpectC π f‖ ≤ M := by
  rw [pmfExpectC_def]; refine (norm_sum_le _ _).trans ?_
  simp_rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact ((sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hf x) ENNReal.toReal_nonneg).trans_eq
    (by rw [← sum_mul, sum_pmf_toReal_eq_one π, one_mul]))

/-- Pointwise $1$-boundedness implies $\|\mathbb{E}_\pi[f]\| \le 1$. -/
lemma norm_pmfExpectC_le_one (π : PMF α) {f : α → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖pmfExpectC π f‖ ≤ 1 := norm_pmfExpectC_le_of_le π hf

/-- Complex $L^2(\pi)$ inner product $\sum_x \pi(x)\overline{f(x)}g(x)$. -/
def pmfInner (π : PMF α) (f g : α → ℂ) : ℂ :=
  ∑ x : α, ((π x).toReal : ℂ) * (starRingEnd ℂ (f x) * g x)

/-- Definitional unfolding of `ProbabilityTheory.pmfInner`. -/
lemma pmfInner_def (π : PMF α) (f g : α → ℂ) :
    pmfInner π f g = ∑ x : α, ((π x).toReal : ℂ) * (starRingEnd ℂ (f x) * g x) := by rfl

/-- Additivity of `ProbabilityTheory.pmfInner` in the left argument. -/
lemma pmfInner_add_left (π : PMF α) (f₁ f₂ g : α → ℂ) :
    pmfInner π (f₁ + f₂) g = pmfInner π f₁ g + pmfInner π f₂ g := by
  simp only [pmfInner_def, Pi.add_apply, map_add, add_mul, mul_add, sum_add_distrib]

/-- Additivity of `ProbabilityTheory.pmfInner` in the right argument. -/
lemma pmfInner_add_right (π : PMF α) (f g₁ g₂ : α → ℂ) :
    pmfInner π f (g₁ + g₂) = pmfInner π f g₁ + pmfInner π f g₂ := by
  simp only [pmfInner_def, Pi.add_apply, mul_add, sum_add_distrib]

/-- Conjugate-linearity of `ProbabilityTheory.pmfInner` in the left argument. -/
lemma pmfInner_smul_left (π : PMF α) (c : ℂ) (f g : α → ℂ) :
    pmfInner π (c • f) g = starRingEnd ℂ c * pmfInner π f g := by
  simp only [pmfInner_def, Pi.smul_apply, smul_eq_mul, map_mul, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

/-- Linearity of `ProbabilityTheory.pmfInner` in the right argument. -/
lemma pmfInner_smul_right (π : PMF α) (c : ℂ) (f g : α → ℂ) :
    pmfInner π f (c • g) = c * pmfInner π f g := by
  simp only [pmfInner_def, Pi.smul_apply, smul_eq_mul, mul_sum, mul_left_comm]

/-- Conjugate symmetry of `ProbabilityTheory.pmfInner`. -/
lemma pmfInner_conj_symm (π : PMF α) (f g : α → ℂ) :
    pmfInner π g f = starRingEnd ℂ (pmfInner π f g) := by
  simp only [pmfInner_def, map_sum, map_mul, Complex.conj_ofReal, RingHomCompTriple.comp_apply,
    RingHom.id_apply]; exact sum_congr rfl fun _ _ ↦ by ring

/-- Squared $L^2(\pi)$ norm $\sum_x \pi(x)\,\|f(x)\|^2$ on a finite type $\alpha$. -/
def pmfNormSq (π : PMF α) (f : α → ℂ) : ℝ := ∑ x : α, (π x).toReal * ‖f x‖ ^ 2

/-- Definitional unfolding of `ProbabilityTheory.pmfNormSq`. -/
lemma pmfNormSq_def (π : PMF α) (f : α → ℂ) :
    pmfNormSq π f = ∑ x : α, (π x).toReal * ‖f x‖ ^ 2 := by rfl

/-- Self inner product equals the complex cast of `ProbabilityTheory.pmfNormSq`. -/
lemma pmfInner_self (π : PMF α) (f : α → ℂ) : pmfInner π f f = (pmfNormSq π f : ℂ) := by
  rw [pmfInner_def, pmfNormSq_def, Complex.ofReal_sum]; refine sum_congr rfl fun x _ ↦ ?_
  rw [Complex.ofReal_mul, mul_comm (starRingEnd ℂ (f x)), Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- Real part of the self inner product equals `ProbabilityTheory.pmfNormSq`. -/
lemma pmfInner_self_re (π : PMF α) (f : α → ℂ) : (pmfInner π f f).re = pmfNormSq π f := by
  rw [pmfInner_self, Complex.ofReal_re]

/-- Nonnegativity of `ProbabilityTheory.pmfNormSq`. -/
lemma pmfNormSq_nonneg (π : PMF α) (f : α → ℂ) : 0 ≤ pmfNormSq π f :=
  sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

/-- Uniform pointwise norm bound implies a squared $L^2(\pi)$ norm bound. -/
lemma pmfNormSq_le_of_norm_le (π : PMF α) {f : α → ℂ} {M : ℝ} (hf : ∀ x, ‖f x‖ ≤ M) :
    pmfNormSq π f ≤ M ^ 2 := by
  rw [pmfNormSq_def]; exact ((sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (sq_le_sq'
    (by linarith [norm_nonneg (f x), hf x]) (hf x)) ENNReal.toReal_nonneg).trans_eq
    (by rw [← sum_mul, sum_pmf_toReal_eq_one π, one_mul]))

/-- If $f$ is $1$-bounded pointwise, then its squared $L^2(\pi)$ norm is at most $1$. -/
lemma pmfNormSq_le_one (π : PMF α) {f : α → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) : pmfNormSq π f ≤ 1 := by
  simpa only [one_pow] using pmfNormSq_le_of_norm_le π hf

/-- Pythagorean identity: $\|f\|_2^2 = \|\mathbb{E}[f]\|^2 + \|f - \mathbb{E}[f]\|_2^2$. -/
lemma pmfNormSq_sub_pmfExpectC_eq (π : PMF α) (f : α → ℂ) :
    pmfNormSq π f = ‖pmfExpectC π f‖ ^ 2 + pmfNormSq π (f - fun _ ↦ pmfExpectC π f) := by
  let μ := pmfExpectC π f; let g := f - fun _ ↦ μ
  have h1 : pmfInner π (fun _ ↦ μ) (fun _ ↦ μ) = (‖μ‖ ^ 2 : ℂ) := by
    rw [pmfInner_self, pmfNormSq_def, ← sum_mul, sum_pmf_toReal_eq_one π, one_mul]; simp
  have h2 : pmfInner π (fun _ ↦ μ) g = 0 := by
    rw [← mul_zero (starRingEnd ℂ μ), ← show pmfExpectC π g = 0 by simp [g, μ, pmfExpectC_sub]]
    simp only [pmfInner_def, pmfExpectC_def, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
  have hself : pmfInner π f f = (‖μ‖ ^ 2 : ℂ) + (pmfNormSq π g : ℂ) := by
    rw [show f = (fun _ ↦ μ) + g from by ext x; simp [g], pmfInner_add_left, pmfInner_add_right,
      pmfInner_add_right, h1, h2, pmfInner_conj_symm, h2, map_zero, pmfInner_self]; ring
  simpa only [pmfInner_self_re, Complex.add_re, ← Complex.ofReal_pow, Complex.ofReal_re] using
    congrArg Complex.re hself

/-- Centering $f$ at its expectation does not increase its squared $L^2(\pi)$ norm. -/
lemma pmfNormSq_sub_pmfExpectC_le (π : PMF α) (f : α → ℂ) :
    pmfNormSq π (f - fun _ ↦ pmfExpectC π f) ≤ pmfNormSq π f := by
  linarith [pmfNormSq_sub_pmfExpectC_eq π f, sq_nonneg ‖pmfExpectC π f‖]

/-- Subtracting the mean minimizes the squared $L^2(\pi)$ distance to constant functions. -/
lemma pmfNormSq_sub_const_le (π : PMF α) (f : α → ℂ) (c : ℂ) :
    pmfNormSq π (f - fun _ ↦ pmfExpectC π f) ≤ pmfNormSq π (f - fun _ ↦ c) := by
  simpa only [show (f - fun _ : α ↦ c) - (fun _ : α ↦ pmfExpectC π (f - fun _ : α ↦ c)) =
    f - fun _ : α ↦ pmfExpectC π f from by ext x; simp [pmfExpectC_sub]] using
    pmfNormSq_sub_pmfExpectC_le π (f - fun _ : α ↦ c)
end BasicPMF
/-- Product-distribution Fubini factorization along a single coordinate. -/
lemma pmfExpectC_prodPMF_extendProfile {ι : Type*} {Θ : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ j, Fintype (Θ j)] (P : ∀ j, PMF (Θ j)) (i : ι) (f : (∀ j, Θ j) → ℂ) :
    pmfExpectC (prodPMF P) f = pmfExpectC (P i) (fun θi ↦ pmfExpectC
      (prodPMF fun j : {j : ι // j ≠ i} ↦ P j.1) (fun θo ↦ f (extendProfile i θi θo))) := by
  rw [pmfExpectC_def, ← (Equiv.piSplitAt i Θ).symm.sum_comp, Fintype.sum_prod_type,
    pmfExpectC_def]; refine sum_congr rfl fun θi _ ↦ ?_; rw [pmfExpectC_def, mul_sum]
  refine sum_congr rfl fun θo _ ↦ ?_
  rw [show (Equiv.piSplitAt i Θ).symm (θi, θo) = extendProfile i θi θo from rfl,
    ← PMF.toProbDist_apply, toProbDist_prodPMF, prodTypeDist_extendProfile]
  simp [PMF.toProbDist_apply, otherTypeDist_apply, mul_assoc]

private def splitSubsetEquiv {ι Ω : Type*} [DecidableEq ι] (S : Finset ι) :
    (S → Ω) × ({i : ι // i ∉ S} → Ω) ≃ (ι → Ω) where
  toFun p i := if hi : i ∈ S then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩
  invFun x := (fun i ↦ x i.1, fun j ↦ x j.1)
  left_inv p := by ext i <;> simp [i.2]
  right_inv x := by ext i; by_cases hi : i ∈ S <;> simp [hi]

/-- Product-distribution Fubini factorization splitting `ι` into `S` and its complement. -/
lemma pmfExpectC_prodPMF_split {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]
    (P : ι → PMF Ω) (S : Finset ι) (f : (ι → Ω) → ℂ) :
    pmfExpectC (prodPMF P) f = pmfExpectC (prodPMF fun j : {i : ι // i ∉ S} ↦ P j.1)
      (fun u ↦ pmfExpectC (prodPMF fun i : S ↦ P i.1)
        (fun v ↦ f (fun k ↦ if hk : k ∈ S then v ⟨k, hk⟩ else u ⟨k, hk⟩))) := by
  rw [pmfExpectC_def, ← (splitSubsetEquiv S).sum_comp, Fintype.sum_prod_type, sum_comm,
    pmfExpectC_def]; refine sum_congr rfl fun u _ ↦ ?_; rw [pmfExpectC_def, mul_sum]
  refine sum_congr rfl fun v _ ↦ ?_
  have hm : (prodPMF P (splitSubsetEquiv S (v, u))).toReal =
      (prodPMF (fun i : S ↦ P i.1) v).toReal *
        (prodPMF (fun j : {i : ι // i ∉ S} ↦ P j.1) u).toReal := by
    simp only [toReal_prodPMF_apply, ← prod_filter_mul_prod_filter_not univ (fun i ↦ i ∈ S)]
    rw [show univ.filter (fun i : ι ↦ i ∈ S) = S from by ext; simp,
      show univ.filter (fun i : ι ↦ ¬ i ∈ S) = Sᶜ from by ext; simp, ← prod_coe_sort,
      prod_subtype Sᶜ (p := fun i ↦ i ∉ S) (fun _ ↦ by simp)]
    congr 1 <;> exact prod_congr rfl fun k _ ↦ by simp [splitSubsetEquiv, k.2]
  dsimp [splitSubsetEquiv] at hm ⊢; rw [hm, Complex.ofReal_mul]; ring

private lemma pmfExpectC_prodPMF_equiv {ι₁ ι₂ Ω : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] [Fintype Ω] (e : ι₁ ≃ ι₂) (P : ι₂ → PMF Ω)
    (g : (ι₁ → Ω) → ℂ) : pmfExpectC (prodPMF P) (fun y ↦ g (fun i ↦ y (e i))) =
      pmfExpectC (prodPMF fun i : ι₁ ↦ P (e i)) g := by
  let ePi : (ι₁ → Ω) ≃ (ι₂ → Ω) := ⟨fun x i ↦ x (e.symm i), fun y i ↦ y (e i),
    fun _ ↦ funext fun _ ↦ by simp, fun _ ↦ funext fun _ ↦ by simp⟩
  rw [pmfExpectC_def, pmfExpectC_def, ← ePi.sum_comp]; refine sum_congr rfl fun x _ ↦ ?_
  rw [toReal_prodPMF_apply, toReal_prodPMF_apply, (Fintype.prod_equiv e (fun i ↦
    (P (e i) (x i)).toReal) (fun j ↦ (P j (ePi x j)).toReal) fun i ↦ by simp [ePi]).symm,
    show (fun i ↦ ePi x (e i)) = x from funext fun _ ↦ by simp [ePi]]

private lemma pmfExpectC_prodPMF_equiv' {ι₁ ι₂ Ω : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] [Fintype Ω] (e : ι₁ ≃ ι₂) (P : ι₂ → PMF Ω)
    (f : (ι₂ → Ω) → ℂ) : pmfExpectC (prodPMF P) f =
      pmfExpectC (prodPMF fun i : ι₁ ↦ P (e i)) (fun x ↦ f (fun j ↦ x (e.symm j))) := by
  rw [← pmfExpectC_prodPMF_equiv e P]; congr 1; ext y; congr 1; ext j; simp

private lemma pmfExpectC_prodPMF_isEmpty {ι Ω : Type*} [Fintype ι] [IsEmpty ι] [DecidableEq ι]
    [Fintype Ω] (P : ι → PMF Ω) (f : (ι → Ω) → ℂ) (x : ι → Ω) :
    pmfExpectC (prodPMF P) f = f x := by
  rw [pmfExpectC_def, Fintype.sum_eq_single x fun _ h ↦ absurd (Subsingleton.elim _ x) h]; simp

/-! ### 2. $\rho$-Correlated PMF, Noise Operator, and Noise Stability -/
/-- Bernoulli coin on `Bool` returning `true` with probability $\rho \in [0, 1]$. -/
def rhoCoinPMF (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b ↦ if b then ENNReal.ofReal ρ else ENNReal.ofReal (1 - ρ))
    (by rw [Fintype.sum_bool]; simp only [↓reduceIte, Bool.false_eq_true,
      ← ENNReal.ofReal_add hρ₀ (sub_nonneg.mpr hρ₁), add_sub_cancel, ENNReal.ofReal_one])

/-- Definitional unfolding of `ProbabilityTheory.rhoCoinPMF`. -/
lemma rhoCoinPMF_def (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) : ⇑(rhoCoinPMF ρ hρ₀ hρ₁) =
    fun b ↦ if b then ENNReal.ofReal ρ else ENNReal.ofReal (1 - ρ) := by
  funext b; simp [rhoCoinPMF]

/-- Evaluation of `ProbabilityTheory.rhoCoinPMF` at `true`. -/
@[simp, grind =] lemma rhoCoinPMF_apply_true (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    rhoCoinPMF ρ hρ₀ hρ₁ true = ENNReal.ofReal ρ := by simp [rhoCoinPMF_def]

/-- Evaluation of `ProbabilityTheory.rhoCoinPMF` at `false`. -/
@[simp, grind =] lemma rhoCoinPMF_apply_false (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    rhoCoinPMF ρ hρ₀ hρ₁ false = ENNReal.ofReal (1 - ρ) := by simp [rhoCoinPMF_def]

/-- The $\rho$-correlated transition kernel on $(\Omega, \pi)$ starting from $x \in \Omega$. -/
def rhoCorrelatedPMF {Ω : Type*} (π : PMF Ω) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (x : Ω) :
    PMF Ω := (rhoCoinPMF ρ hρ₀ hρ₁).bind fun b ↦ if b then PMF.pure x else π

/-- Definitional unfolding of `ProbabilityTheory.rhoCorrelatedPMF`. -/
lemma rhoCorrelatedPMF_def {Ω : Type*} (π : PMF Ω) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (x : Ω) :
    rhoCorrelatedPMF π hρ₀ hρ₁ x =
      (rhoCoinPMF ρ hρ₀ hρ₁).bind fun b ↦ if b then PMF.pure x else π := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.rhoCorrelatedPMF`. -/
@[simp, grind =] lemma rhoCorrelatedPMF_apply {Ω : Type*} [DecidableEq Ω] (π : PMF Ω) {ρ : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (x y : Ω) : rhoCorrelatedPMF π hρ₀ hρ₁ x y =
      (if y = x then ENNReal.ofReal ρ else 0) + ENNReal.ofReal (1 - ρ) * π y := by
  rw [rhoCorrelatedPMF_def, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp only [rhoCoinPMF_apply_true, rhoCoinPMF_apply_false, ↓reduceIte, Bool.false_eq_true,
    PMF.pure_apply]; by_cases hyx : y = x <;> simp [hyx]

/-- Real-valued pointwise mass of `ProbabilityTheory.rhoCorrelatedPMF`. -/
@[grind =] lemma toReal_rhoCorrelatedPMF_apply {Ω : Type*} [DecidableEq Ω] (π : PMF Ω)
    {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (x y : Ω) : (rhoCorrelatedPMF π hρ₀ hρ₁ x y).toReal =
      (if y = x then ρ else 0) + (1 - ρ) * (π y).toReal := by
  rw [rhoCorrelatedPMF_apply, ENNReal.toReal_add (by split_ifs <;> simp)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (π.apply_ne_top y)),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hρ₁)]
  congr 1; split_ifs; exacts [ENNReal.toReal_ofReal hρ₀, by simp]

/-- Single-coordinate $\rho$-noise operator $N_\rho f(x) = \mathbb{E}_{y \sim_\rho x}[f(y)]$. -/
def noiseOp1 {Ω : Type*} [Fintype Ω] (π : PMF Ω) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (f : Ω → ℂ) (x : Ω) : ℂ := pmfExpectC (rhoCorrelatedPMF π hρ₀ hρ₁ x) f

/-- Definitional unfolding of `ProbabilityTheory.noiseOp1`. -/
lemma noiseOp1_def {Ω : Type*} [Fintype Ω] (π : PMF Ω) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (f : Ω → ℂ) : noiseOp1 π hρ₀ hρ₁ f =
      fun x ↦ pmfExpectC (rhoCorrelatedPMF π hρ₀ hρ₁ x) f := by rfl

/-- Explicit formula: $N_\rho f(x) = \rho f(x) + (1 - \rho) \mathbb{E}_\pi[f]$. -/
@[simp, grind =] lemma noiseOp1_apply {Ω : Type*} [Fintype Ω] (π : PMF Ω) {ρ : ℝ} (hρ₀ : 0 ≤ ρ)
    (hρ₁ : ρ ≤ 1) (f : Ω → ℂ) (x : Ω) :
    noiseOp1 π hρ₀ hρ₁ f x = (ρ : ℂ) * f x + (1 - (ρ : ℂ)) * pmfExpectC π f := by
  let _ := Classical.decEq Ω; rw [noiseOp1_def]; dsimp only
  simp only [pmfExpectC_def, toReal_rhoCorrelatedPMF_apply]
  trans ∑ y : Ω, ((if y = x then (ρ : ℂ) * f y else 0) +
      (1 - (ρ : ℂ)) * (((π y).toReal : ℂ) * f y))
  · refine sum_congr rfl fun y _ ↦ ?_; by_cases h : y = x <;> simp [h] <;> ring
  · simp [sum_add_distrib, ← mul_sum]
section TensorNoise
variable {ι Ω : Type*} [Fintype ι] [Fintype Ω]
/-- Tensor-product $\rho$-noise operator on $(\iota \to \Omega) \to \mathbb{C}$. -/
def noiseOp (π : PMF Ω) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (f : (ι → Ω) → ℂ) (x : ι → Ω) :
    ℂ :=
  let _ : DecidableEq ι := Classical.typeDecidableEq ι
  pmfExpectC (prodPMF fun i ↦ rhoCorrelatedPMF π hρ₀ hρ₁ (x i)) f

/-- Definitional unfolding of `ProbabilityTheory.noiseOp`. -/
lemma noiseOp_def [DecidableEq ι] (π : PMF Ω) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (f : (ι → Ω) → ℂ) : noiseOp π hρ₀ hρ₁ f =
      fun x ↦ pmfExpectC (prodPMF fun i ↦ rhoCorrelatedPMF π hρ₀ hρ₁ (x i)) f := by
  obtain rfl : ‹DecidableEq ι› = Classical.typeDecidableEq ι := Subsingleton.elim _ _; rfl

/-- Pointwise evaluation of `ProbabilityTheory.noiseOp`. -/
@[grind =] lemma noiseOp_apply [DecidableEq ι] (π : PMF Ω) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (f : (ι → Ω) → ℂ) (x : ι → Ω) : noiseOp π hρ₀ hρ₁ f x =
      pmfExpectC (prodPMF fun i ↦ rhoCorrelatedPMF π hρ₀ hρ₁ (x i)) f := by rw [noiseOp_def]

/-- Additivity of `ProbabilityTheory.noiseOp`. -/
lemma noiseOp_add (π : PMF Ω) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (f g : (ι → Ω) → ℂ) :
    noiseOp π hρ₀ hρ₁ (f + g) = noiseOp π hρ₀ hρ₁ f + noiseOp π hρ₀ hρ₁ g := by
  let _ := Classical.decEq ι; ext x; simp only [Pi.add_apply, noiseOp_apply, pmfExpectC_add]

/-- Subtraction linearity of `ProbabilityTheory.noiseOp`. -/
lemma noiseOp_sub (π : PMF Ω) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (f g : (ι → Ω) → ℂ) :
    noiseOp π hρ₀ hρ₁ (f - g) = noiseOp π hρ₀ hρ₁ f - noiseOp π hρ₀ hρ₁ g := by
  let _ := Classical.decEq ι; ext x; simp only [Pi.sub_apply, noiseOp_apply, pmfExpectC_sub]

/-- Scalar multiplication linearity of `ProbabilityTheory.noiseOp`. -/
lemma noiseOp_smul (π : PMF Ω) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (c : ℂ) (f : (ι → Ω) → ℂ) :
    noiseOp π hρ₀ hρ₁ (c • f) = c • noiseOp π hρ₀ hρ₁ f := by
  let _ := Classical.decEq ι; ext x; simp [noiseOp_apply, pmfExpectC_smul]

/-- Constant functions are fixed by `ProbabilityTheory.noiseOp`. -/
@[simp] lemma noiseOp_const (π : PMF Ω) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (c : ℂ)
    (x : ι → Ω) : noiseOp π hρ₀ hρ₁ (fun _ ↦ c) x = c := by
  let _ := Classical.decEq ι; rw [noiseOp_apply, pmfExpectC_const]

private lemma noiseOp_sum {β : Type*} (π : PMF Ω) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (s : Finset β) (f : β → (ι → Ω) → ℂ) (x : ι → Ω) :
    noiseOp π hρ₀ hρ₁ (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, noiseOp π hρ₀ hρ₁ (f i) x := by
  let _ := Classical.decEq ι; rw [noiseOp_apply, pmfExpectC_sum]; rfl

/-- Noise stability $\mathrm{Stab}_\rho(f) = \mathrm{Re}\,\langle f, N_\rho f \rangle$. -/
def noiseStability (π : PMF Ω) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (f : (ι → Ω) → ℂ) : ℝ :=
  let _ : DecidableEq ι := Classical.typeDecidableEq ι
  (pmfInner (prodPMF fun _ : ι ↦ π) f (noiseOp π hρ₀ hρ₁ f)).re

/-- Definitional unfolding of `ProbabilityTheory.noiseStability`. -/
lemma noiseStability_def [DecidableEq ι] (π : PMF Ω) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (f : (ι → Ω) → ℂ) : noiseStability π hρ₀ hρ₁ f =
      (pmfInner (prodPMF fun _ : ι ↦ π) f (noiseOp π hρ₀ hρ₁ f)).re := by
  obtain rfl : ‹DecidableEq ι› = Classical.typeDecidableEq ι := Subsingleton.elim _ _; rfl
end TensorNoise

/-! ### 3. Coordinate Restrictions, Conditional Expectations, and Efron--Stein Decomposition -/
/-- Restricting $f : (\iota \to \Omega) \to \alpha$ to free coordinates $S$ given frozen $u$. -/
def coordRestriction {ι Ω α : Type*} [DecidableEq ι] (S : Finset ι) (f : (ι → Ω) → α)
    (u : {i : ι // i ∉ S} → Ω) (v : S → Ω) : α :=
  f (fun i ↦ if hi : i ∈ S then v ⟨i, hi⟩ else u ⟨i, hi⟩)

/-- Definitional unfolding of `ProbabilityTheory.coordRestriction`. -/
lemma coordRestriction_def {ι Ω α : Type*} [DecidableEq ι] (S : Finset ι) (f : (ι → Ω) → α)
    (u : {i : ι // i ∉ S} → Ω) : coordRestriction S f u =
      fun v ↦ f (fun i ↦ if hi : i ∈ S then v ⟨i, hi⟩ else u ⟨i, hi⟩) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.coordRestriction`. -/
@[simp, grind =] lemma coordRestriction_apply {ι Ω α : Type*} [DecidableEq ι] (S : Finset ι)
    (f : (ι → Ω) → α) (u : {i : ι // i ∉ S} → Ω) (v : S → Ω) :
    coordRestriction S f u v = f (fun i ↦ if hi : i ∈ S then v ⟨i, hi⟩ else u ⟨i, hi⟩) := by rfl

private def noiseOpSubset {ι Ω : Type*} [DecidableEq ι] [Fintype Ω] (π : PMF Ω) {ρ : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (U : Finset ι) (f : (ι → Ω) → ℂ) (x : ι → Ω) : ℂ :=
  pmfExpectC (prodPMF fun i : U ↦ rhoCorrelatedPMF π hρ₀ hρ₁ (x i.1))
    (fun v ↦ f (fun k ↦ if hk : k ∈ U then v ⟨k, hk⟩ else x k))
section CondExpAndProj
variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]
/-- Conditional expectation $\mathbb{E}[f(y) \mid y|_{S'} = x|_{S'}]$. -/
def coordCondExp (π : PMF Ω) (S' : Finset ι) (f : (ι → Ω) → ℂ) (x : ι → Ω) : ℂ :=
  pmfExpectC (prodPMF fun _ : {i : ι // i ∉ S'} ↦ π)
    (fun y ↦ f (fun i ↦ if hi : i ∈ S' then x i else y ⟨i, hi⟩))

/-- Definitional unfolding of `ProbabilityTheory.coordCondExp`. -/
lemma coordCondExp_def (π : PMF Ω) (S' : Finset ι) (f : (ι → Ω) → ℂ) :
    coordCondExp π S' f = fun x ↦ pmfExpectC (prodPMF fun _ : {i : ι // i ∉ S'} ↦ π)
      (fun y ↦ f (fun i ↦ if hi : i ∈ S' then x i else y ⟨i, hi⟩)) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.coordCondExp`. -/
@[grind =] lemma coordCondExp_apply (π : PMF Ω) (S' : Finset ι) (f : (ι → Ω) → ℂ)
    (x : ι → Ω) : coordCondExp π S' f x = pmfExpectC (prodPMF fun _ : {i : ι // i ∉ S'} ↦ π)
      (fun y ↦ f (fun i ↦ if hi : i ∈ S' then x i else y ⟨i, hi⟩)) := by rfl

/-- Conditioning on all coordinates leaves $f$ unchanged. -/
@[simp] lemma coordCondExp_univ (π : PMF Ω) (f : (ι → Ω) → ℂ) (x : ι → Ω) :
    coordCondExp π univ f x = f x := by
  have : IsEmpty {i : ι // i ∉ (univ : Finset ι)} := ⟨fun i ↦ i.2 (mem_univ i.1)⟩
  rw [coordCondExp_apply, pmfExpectC_prodPMF_isEmpty _ _ (fun j ↦ x j.1)]; congr 1; ext; simp

/-- Conditioning on the empty set equals the full product expectation. -/
@[simp] lemma coordCondExp_empty (π : PMF Ω) (f : (ι → Ω) → ℂ) (x : ι → Ω) :
    coordCondExp π ∅ f x = pmfExpectC (prodPMF fun _ : ι ↦ π) f := by
  let e : {i : ι // i ∉ (∅ : Finset ι)} ≃ ι :=
    ⟨fun j ↦ j.1, fun i ↦ ⟨i, notMem_empty i⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [coordCondExp_apply, pmfExpectC_prodPMF_equiv' e]
  exact congrArg (pmfExpectC _) (funext fun _ ↦ congrArg f (funext fun _ ↦ by simp [e]))

/-- Additivity of `ProbabilityTheory.coordCondExp`. -/
lemma coordCondExp_add (π : PMF Ω) (S' : Finset ι) (f g : (ι → Ω) → ℂ) :
    coordCondExp π S' (f + g) = coordCondExp π S' f + coordCondExp π S' g := by
  ext x; exact pmfExpectC_add _ _ _

/-- Scalar multiplication linearity of `ProbabilityTheory.coordCondExp`. -/
lemma coordCondExp_smul (π : PMF Ω) (S' : Finset ι) (c : ℂ) (f : (ι → Ω) → ℂ) :
    coordCondExp π S' (c • f) = c • coordCondExp π S' f := by ext x; exact pmfExpectC_smul _ c _

/-- Constant functions are fixed by `ProbabilityTheory.coordCondExp`. -/
@[simp] lemma coordCondExp_const (π : PMF Ω) (S' : Finset ι) (c : ℂ) (x : ι → Ω) :
    coordCondExp π S' (fun _ ↦ c) x = c := by rw [coordCondExp_apply, pmfExpectC_const]

/-- Conditioning on $S^c$ agrees with expectation over $S$ of the coordinate restriction. -/
lemma coordCondExp_compl_eq_pmfExpectC_coordRestriction (π : PMF Ω) (S : Finset ι)
    (f : (ι → Ω) → ℂ) (x : ι → Ω) : coordCondExp π Sᶜ f x =
      pmfExpectC (prodPMF fun _ : S ↦ π) (coordRestriction S f (fun j ↦ x j.1)) := by
  let e : {i : ι // i ∉ Sᶜ} ≃ S :=
    ⟨fun j ↦ ⟨j.1, by simpa using j.2⟩, fun i ↦ ⟨i.1, by simp [i.2]⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [coordCondExp_apply, pmfExpectC_prodPMF_equiv' e]
  refine congrArg (pmfExpectC _) (funext fun v ↦ ?_); simp only [coordRestriction_apply]
  exact congrArg f (funext fun i ↦ by by_cases hi : i ∈ S <;> simp [hi, e])

/-- If $x$ and $y$ agree on $S'$, then `coordCondExp π S' f x = coordCondExp π S' f y`. -/
lemma coordCondExp_eq_of_agrees_on (π : PMF Ω) (S' : Finset ι) (f : (ι → Ω) → ℂ) {x y : ι → Ω}
    (hxy : ∀ i ∈ S', x i = y i) : coordCondExp π S' f x = coordCondExp π S' f y := by
  rw [coordCondExp_apply, coordCondExp_apply]
  congr 1; ext z; congr 1; ext i; by_cases hi : i ∈ S' <;> simp [hi, hxy]

/-- If $f$ depends only on coordinates in $S'$, then `coordCondExp π S' f x = f x`. -/
lemma coordCondExp_eq_of_dependsOn (π : PMF Ω) (S' : Finset ι) (f : (ι → Ω) → ℂ)
    (hf : ∀ x y, (∀ i ∈ S', x i = y i) → f x = f y) (x : ι → Ω) :
    coordCondExp π S' f x = f x := by
  rw [coordCondExp_apply, show (fun z : {i : ι // i ∉ S'} → Ω ↦ f (fun i ↦
    if hi : i ∈ S' then x i else z ⟨i, hi⟩)) = fun _ ↦ f x from funext fun _ ↦
      hf _ _ fun _ hi ↦ by simp [hi], pmfExpectC_const]

/-- Full-product expectation is preserved by `ProbabilityTheory.coordCondExp`. -/
lemma pmfExpectC_coordCondExp (π : PMF Ω) (S' : Finset ι) (f : (ι → Ω) → ℂ) : pmfExpectC
    (prodPMF fun _ : ι ↦ π) (coordCondExp π S' f) = pmfExpectC (prodPMF fun _ : ι ↦ π) f := by
  rw [pmfExpectC_prodPMF_split (fun _ : ι ↦ π) S']
  have hin (u : {i : ι // i ∉ S'} → Ω) : pmfExpectC (prodPMF fun _ : S' ↦ π) (fun v ↦
      coordCondExp π S' f fun k ↦ if hk : k ∈ S' then v ⟨k, hk⟩ else u ⟨k, hk⟩) =
      pmfExpectC (prodPMF fun _ : ι ↦ π) f := by
    rw [pmfExpectC_prodPMF_split (fun _ : ι ↦ π) S' f]
    simp only [pmfExpectC_def, coordCondExp_apply, mul_sum]; rw [sum_comm]
    refine sum_congr rfl fun y _ ↦ sum_congr rfl fun v _ ↦ ?_
    rw [mul_left_comm]; congr 2; congr 1; ext k; by_cases h : k ∈ S' <;> simp [h]
  simp_rw [hin, pmfExpectC_const]

/-- Tower property: `coordCondExp π T (coordCondExp π S f) = coordCondExp π (T ∩ S) f`. -/
lemma coordCondExp_comp (π : PMF Ω) (T S : Finset ι) (f : (ι → Ω) → ℂ) :
    coordCondExp π T (coordCondExp π S f) = coordCondExp π (T ∩ S) f := by
  ext x; rw [coordCondExp_apply, coordCondExp_apply]
  let A : Finset {i : ι // i ∉ T} := univ.filter fun i ↦ i.1 ∈ S
  let B : Finset {k : ι // k ∉ T ∩ S} := univ.filter fun k ↦ k.1 ∉ S
  rw [pmfExpectC_prodPMF_split (fun _ : {i : ι // i ∉ T} ↦ π) A]
  have hL (u : {k : {i : ι // i ∉ T} // k ∉ A} → Ω) (v : A → Ω) : coordCondExp π S f (fun k ↦
      if hkT : k ∈ T then x k else if hkA : (⟨k, hkT⟩ : {i : ι // i ∉ T}) ∈ A then
        v ⟨⟨k, hkT⟩, hkA⟩ else u ⟨⟨k, hkT⟩, hkA⟩) =
      pmfExpectC (prodPMF fun _ : {j : ι // j ∉ S} ↦ π) fun y ↦ f fun k ↦ if hkS : k ∈ S then
        (if hkT : k ∈ T then x k else v ⟨⟨k, hkT⟩, mem_filter.mpr ⟨mem_univ _, hkS⟩⟩)
        else y ⟨k, hkS⟩ := by
    rw [coordCondExp_apply]; congr 1; ext y; congr 1; ext k
    by_cases hkS : k ∈ S; · by_cases hkT : k ∈ T <;> simp [hkS, hkT, A]
    · simp [hkS]
  simp_rw [hL, pmfExpectC_const, pmfExpectC_prodPMF_split (fun _ : {k : ι // k ∉ T ∩ S} ↦ π) B]
  let eOut : A ≃ {k : {k : ι // k ∉ T ∩ S} // k ∉ B} := ⟨fun i ↦ ⟨⟨i.1.1, fun hk ↦
    i.1.2 (mem_inter.mp hk).1⟩, by simpa [B] using (mem_filter.mp i.2).2⟩, fun j ↦
    ⟨⟨j.1.1, fun hkT ↦ j.1.2 (mem_inter.mpr ⟨hkT, by simpa [B] using j.2⟩)⟩,
    mem_filter.mpr ⟨mem_univ _, by simpa [B] using j.2⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eIn : {j : ι // j ∉ S} ≃ B := ⟨fun j ↦ ⟨⟨j.1, fun hk ↦ j.2 (mem_inter.mp hk).2⟩,
    mem_filter.mpr ⟨mem_univ _, j.2⟩⟩, fun k ↦ ⟨k.1.1, (mem_filter.mp k.2).2⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩; symm; rw [pmfExpectC_prodPMF_equiv' eOut (fun _ ↦ π)]
  simp_rw [pmfExpectC_prodPMF_equiv' eIn (fun _ ↦ π)]
  congr 1; ext v; congr 1; ext y; congr 1; ext k; by_cases hkS : k ∈ S
  · by_cases hkT : k ∈ T; · simp [hkS, hkT]
    · simp only [hkS, hkT, show k ∉ T ∩ S from fun h ↦ hkT (mem_inter.mp h).1, ↓reduceDIte,
        show (⟨k, _⟩ : {k : ι // k ∉ T ∩ S}) ∉ B by simp [B, hkS]]; rfl
  · simp only [hkS, show k ∉ T ∩ S from fun h ↦ hkS (mem_inter.mp h).2, ↓reduceDIte,
      show (⟨k, _⟩ : {k : ι // k ∉ T ∩ S}) ∈ B from mem_filter.mpr ⟨mem_univ _, hkS⟩]; rfl

/-- Idempotence of `ProbabilityTheory.coordCondExp`. -/
lemma coordCondExp_idem (π : PMF Ω) (S : Finset ι) (f : (ι → Ω) → ℂ) :
    coordCondExp π S (coordCondExp π S f) = coordCondExp π S f := by
  rw [coordCondExp_comp, inter_self]

/-- The Efron--Stein orthogonal projection $f^{=S}$. -/
def efronSteinProj (π : PMF Ω) (S : Finset ι) (f : (ι → Ω) → ℂ) (x : ι → Ω) : ℂ :=
  ∑ S' ∈ S.powerset, ((-1 : ℤ) ^ (S.card - S'.card) : ℂ) * coordCondExp π S' f x

/-- Definitional unfolding of `ProbabilityTheory.efronSteinProj`. -/
lemma efronSteinProj_def (π : PMF Ω) (S : Finset ι) (f : (ι → Ω) → ℂ) :
    efronSteinProj π S f = fun x ↦ ∑ S' ∈ S.powerset,
      ((-1 : ℤ) ^ (S.card - S'.card) : ℂ) * coordCondExp π S' f x := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.efronSteinProj`. -/
@[grind =] lemma efronSteinProj_apply (π : PMF Ω) (S : Finset ι) (f : (ι → Ω) → ℂ)
    (x : ι → Ω) : efronSteinProj π S f x = ∑ S' ∈ S.powerset,
      ((-1 : ℤ) ^ (S.card - S'.card) : ℂ) * coordCondExp π S' f x := by rfl

/-- The degree-$0$ Efron--Stein component $f^{=\emptyset}$ equals $\mathbb{E}[f]$. -/
@[simp] lemma efronSteinProj_empty (π : PMF Ω) (f : (ι → Ω) → ℂ) (x : ι → Ω) :
    efronSteinProj π ∅ f x = pmfExpectC (prodPMF fun _ : ι ↦ π) f := by
  simp [efronSteinProj_apply]

/-- Additivity of `ProbabilityTheory.efronSteinProj`. -/
lemma efronSteinProj_add (π : PMF Ω) (S : Finset ι) (f g : (ι → Ω) → ℂ) :
    efronSteinProj π S (f + g) = efronSteinProj π S f + efronSteinProj π S g := by
  ext x; simp [efronSteinProj_apply, coordCondExp_add, mul_add, sum_add_distrib]

/-- Subtraction linearity of `ProbabilityTheory.efronSteinProj`. -/
lemma efronSteinProj_sub (π : PMF Ω) (S : Finset ι) (f g : (ι → Ω) → ℂ) :
    efronSteinProj π S (f - g) = efronSteinProj π S f - efronSteinProj π S g := by
  ext x; simp only [efronSteinProj_apply, Pi.sub_apply, coordCondExp_apply, ← sum_sub_distrib]
  refine sum_congr rfl fun S' _ ↦ ?_; rw [← mul_sub, ← pmfExpectC_sub]; rfl

/-- Scalar multiplication linearity of `ProbabilityTheory.efronSteinProj`. -/
lemma efronSteinProj_smul (π : PMF Ω) (S : Finset ι) (c : ℂ) (f : (ι → Ω) → ℂ) :
    efronSteinProj π S (c • f) = c • efronSteinProj π S f := by
  ext x; simp only [efronSteinProj_apply, Pi.smul_apply, smul_eq_mul, coordCondExp_smul,
    mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring

private lemma sum_powerset_insert {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    {j : α} {U : Finset α} (hj : j ∉ U) (F : Finset α → M) : ∑ R ∈ (insert j U).powerset, F R =
      ∑ R ∈ U.powerset, F (insert j R) + ∑ R ∈ U.powerset, F R := by
  rw [powerset_insert, sum_union, add_comm]
  · congr 1; exact sum_image fun R₁ h₁ R₂ h₂ h ↦ by
      simpa [erase_insert fun hm ↦ hj (mem_powerset.mp h₁ hm),
        erase_insert fun hm ↦ hj (mem_powerset.mp h₂ hm)] using congrArg (·.erase j) h
  · rw [disjoint_left]; intro R hR himg
    rcases mem_image.mp himg with ⟨T, _, rfl⟩; exact hj (mem_powerset.mp hR (mem_insert_self j T))

private lemma sum_powerset_alt_eq_zero {α : Type*} [DecidableEq α] {S : Finset α} {j : α}
    (hjS : j ∈ S) (G : Finset α → ℂ) (hG : ∀ R ∈ (S.erase j).powerset, G (insert j R) = G R) :
    ∑ S' ∈ S.powerset, ((-1 : ℤ) ^ (S.card - S'.card) : ℂ) * G S' = 0 := by
  have hj_er : j ∉ S.erase j := notMem_erase j S
  rw [← insert_erase hjS, sum_powerset_insert hj_er, ← neg_eq_iff_add_eq_zero, ← sum_neg_distrib]
  refine sum_congr rfl fun R hR ↦ ?_; have hjR : j ∉ R := fun hm ↦ hj_er (mem_powerset.mp hR hm)
  rw [hG R hR, card_insert_of_notMem hjR, card_insert_of_notMem hj_er, Nat.succ_sub_succ,
    Nat.succ_sub (card_le_card (mem_powerset.mp hR)), pow_succ']; simp [Int.cast_neg]

/-- Any nonempty Efron--Stein projection vanishes on constant functions. -/
@[simp] lemma efronSteinProj_const_of_ne_empty (π : PMF Ω) {S : Finset ι} (hS : S ≠ ∅) (c : ℂ)
    (x : ι → Ω) : efronSteinProj π S (fun _ ↦ c) x = 0 := by
  rcases nonempty_iff_ne_empty.mpr hS with ⟨j, hjS⟩
  rw [efronSteinProj_apply]; simp only [coordCondExp_const]
  exact sum_powerset_alt_eq_zero hjS (fun _ ↦ c) fun _ _ ↦ rfl

/-- If $x$ and $y$ agree on $S$, then `efronSteinProj π S f x = efronSteinProj π S f y`. -/
lemma efronSteinProj_eq_of_agrees_on (π : PMF Ω) (S : Finset ι) (f : (ι → Ω) → ℂ) {x y : ι → Ω}
    (hxy : ∀ i ∈ S, x i = y i) : efronSteinProj π S f x = efronSteinProj π S f y := by
  rw [efronSteinProj_apply, efronSteinProj_apply]; exact sum_congr rfl fun S' hS' ↦ congrArg _
    (coordCondExp_eq_of_agrees_on π S' f fun i hi ↦ hxy i (mem_powerset.mp hS' hi))

/-- Möbius inversion: $\mathbb{E}[f \mid y|_S = x|_S] = \sum_{T \subseteq S} f^{=T}(x)$. -/
lemma coordCondExp_eq_sum_efronSteinProj (π : PMF Ω) (S : Finset ι) (f : (ι → Ω) → ℂ)
    (x : ι → Ω) : coordCondExp π S f x = ∑ T ∈ S.powerset, efronSteinProj π T f x := by
  symm; simp only [efronSteinProj_apply]
  trans ∑ T ∈ S.powerset, ∑ S' ∈ S.powerset,
      if S' ⊆ T then ((-1 : ℤ) ^ (T.card - S'.card) : ℂ) * coordCondExp π S' f x else 0
  · refine sum_congr rfl fun T hT ↦ ?_; rw [← sum_filter]; refine sum_congr ?_ fun _ _ ↦ rfl
    ext S'; simp only [mem_powerset, mem_filter]
    exact ⟨fun h ↦ ⟨h.trans (mem_powerset.mp hT), h⟩, fun h ↦ h.2⟩
  · rw [sum_comm, sum_eq_single S _ (by simp)]
    · rw [sum_eq_single S (fun T hT hne ↦ by simp [show ¬ S ⊆ T from fun h ↦
        hne (Subset.antisymm (mem_powerset.mp hT) h)]) (by simp)]; simp
    · intro S' hS' hne
      rcases not_subset.mp fun h ↦ hne (Subset.antisymm (mem_powerset.mp hS') h) with
        ⟨j, hjS, hj'⟩
      have hj_er : j ∉ S.erase j := notMem_erase j S
      rw [← insert_erase hjS, sum_powerset_insert hj_er, ← sum_add_distrib]
      refine sum_eq_zero fun R hR ↦ ?_; have hjR : j ∉ R := fun hm ↦ hj_er (mem_powerset.mp hR hm)
      by_cases hSR : S' ⊆ R
      · simp only [hSR.trans (subset_insert j R), hSR, ↓reduceIte, card_insert_of_notMem hjR,
          Nat.succ_sub (card_le_card hSR), pow_succ', Int.cast_neg, Int.cast_one]; ring
      · simp [show ¬ S' ⊆ insert j R from fun h ↦ hSR fun i hi ↦
          (mem_insert.mp (h hi)).resolve_left fun heq ↦ hj' (heq ▸ hi), hSR]

/-- Complete Efron--Stein decomposition: $f(x) = \sum_{S \subseteq \iota} f^{=S}(x)$. -/
lemma sum_efronSteinProj (π : PMF Ω) (f : (ι → Ω) → ℂ) (x : ι → Ω) :
    ∑ S : Finset ι, efronSteinProj π S f x = f x := by
  rw [show (univ : Finset (Finset ι)) = (univ : Finset ι).powerset from by ext; simp,
    ← coordCondExp_eq_sum_efronSteinProj, coordCondExp_univ]

private lemma coordCondExp_efronSteinProj_eq_zero_of_not_subset (π : PMF Ω) {S T : Finset ι}
    (hST : ¬ S ⊆ T) (f : (ι → Ω) → ℂ) (x : ι → Ω) :
    coordCondExp π T (efronSteinProj π S f) x = 0 := by
  rcases not_subset.mp hST with ⟨j, hjS, hjT⟩
  rw [show coordCondExp π T (efronSteinProj π S f) x = ∑ S' ∈ S.powerset,
      ((-1 : ℤ) ^ (S.card - S'.card) : ℂ) * coordCondExp π (T ∩ S') f x from by
    rw [efronSteinProj_def, coordCondExp_apply, pmfExpectC_sum]
    refine sum_congr rfl fun S' _ ↦ ?_
    change coordCondExp π T ((((-1 : ℤ) ^ (S.card - S'.card) : ℂ)) • coordCondExp π S' f) x = _
    rw [coordCondExp_smul, Pi.smul_apply, smul_eq_mul, coordCondExp_comp]]
  refine sum_powerset_alt_eq_zero hjS (fun R ↦ coordCondExp π (T ∩ R) f x) fun R _ ↦ ?_
  rw [show T ∩ insert j R = T ∩ R from by ext k; simp only [mem_inter, mem_insert]; exact
    ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.resolve_left fun h ↦ hjT (h ▸ h1)⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, Or.inr h2⟩⟩]

/-- Pairwise $L^2(\pi^{\otimes \iota})$ orthogonality of distinct Efron--Stein projections. -/
lemma pmfInner_efronSteinProj_eq_zero (π : PMF Ω) {S T : Finset ι} (hST : S ≠ T)
    (f g : (ι → Ω) → ℂ) :
    pmfInner (prodPMF fun _ : ι ↦ π) (efronSteinProj π S f) (efronSteinProj π T g) = 0 := by
  have haux (A B : Finset ι) (u v : (ι → Ω) → ℂ) (hBA : ¬ B ⊆ A) :
      pmfInner (prodPMF fun _ : ι ↦ π) (efronSteinProj π A u) (efronSteinProj π B v) = 0 := by
    rw [pmfInner_def]; change pmfExpectC _ _ = 0; rw [← pmfExpectC_coordCondExp π A]
    have h0 (x) : coordCondExp π A (fun y ↦
        starRingEnd ℂ (efronSteinProj π A u y) * efronSteinProj π B v y) x = 0 := by
      rw [show coordCondExp π A (fun y ↦ starRingEnd ℂ (efronSteinProj π A u y) *
          efronSteinProj π B v y) x = starRingEnd ℂ (efronSteinProj π A u x) *
          coordCondExp π A (efronSteinProj π B v) x from by
        rw [coordCondExp_apply, coordCondExp_apply, ← pmfExpectC_smul]
        refine congrArg (pmfExpectC _) (funext fun y ↦ ?_); simp only [Pi.smul_apply, smul_eq_mul]
        rw [efronSteinProj_eq_of_agrees_on π A u (y := x) fun i hi ↦ by simp [hi]],
        coordCondExp_efronSteinProj_eq_zero_of_not_subset π hBA, mul_zero]
    rw [funext h0, pmfExpectC_const]
  by_cases hTS : T ⊆ S
  · exact (pmfInner_conj_symm _ _ _).trans
      (by rw [haux T S g f fun h ↦ hST (Subset.antisymm h hTS), map_zero])
  · exact haux S T f g hTS

private lemma pmfInner_sum_efronSteinProj (π : PMF Ω) (𝒯 : Finset (Finset ι))
    (a b : Finset ι → ℂ) (f : (ι → Ω) → ℂ) :
    pmfInner (prodPMF fun _ : ι ↦ π) (fun x ↦ ∑ S ∈ 𝒯, a S * efronSteinProj π S f x)
      (fun x ↦ ∑ T ∈ 𝒯, b T * efronSteinProj π T f x) = ∑ S ∈ 𝒯, starRingEnd ℂ (a S) * b S *
        (pmfNormSq (prodPMF fun _ : ι ↦ π) (efronSteinProj π S f) : ℂ) := by
  rw [show ∀ g : (ι → Ω) → ℂ, pmfInner (prodPMF fun _ : ι ↦ π) (fun x ↦ ∑ S ∈ 𝒯, a S *
      efronSteinProj π S f x) g = ∑ S ∈ 𝒯, pmfInner (prodPMF fun _ : ι ↦ π)
      (a S • efronSteinProj π S f) g from fun g ↦ by
    simp only [pmfInner_def, map_sum, sum_mul, mul_sum, Pi.smul_apply, smul_eq_mul]
    exact sum_comm]; refine sum_congr rfl fun S hS ↦ ?_
  rw [show pmfInner (prodPMF fun _ : ι ↦ π) (a S • efronSteinProj π S f) (fun x ↦ ∑ T ∈ 𝒯,
      b T * efronSteinProj π T f x) = ∑ T ∈ 𝒯, pmfInner (prodPMF fun _ : ι ↦ π)
      (a S • efronSteinProj π S f) (b T • efronSteinProj π T f) from by
    simp only [pmfInner_def, mul_sum, Pi.smul_apply, smul_eq_mul]; exact sum_comm,
    sum_eq_single S _ fun hm ↦ absurd hS hm]
  · rw [pmfInner_smul_left, pmfInner_smul_right, pmfInner_self]; ring
  · intro T _ hTS; rw [pmfInner_smul_left, pmfInner_smul_right,
      pmfInner_efronSteinProj_eq_zero π hTS.symm, mul_zero, mul_zero]

/-- Orthogonal Parseval decomposition: $\|f\|_2^2 = \sum_{S \subseteq \iota} \|f^{=S}\|_2^2$. -/
lemma pmfNormSq_eq_sum_efronSteinProj (π : PMF Ω) (f : (ι → Ω) → ℂ) :
    pmfNormSq (prodPMF fun _ : ι ↦ π) f =
      ∑ S : Finset ι, pmfNormSq (prodPMF fun _ : ι ↦ π) (efronSteinProj π S f) := by
  have h := congrArg Complex.re (pmfInner_sum_efronSteinProj π univ (fun _ ↦ 1) (fun _ ↦ 1) f)
  rw [← show f = fun x ↦ ∑ S : Finset ι, (1 : ℂ) * efronSteinProj π S f x from
    funext fun x ↦ by simp [sum_efronSteinProj], pmfInner_self_re] at h; simpa using h

/-- Parseval identity: $\|\mathbb{E}[f \mid y|_S]\|_2^2 = \sum_{T \subseteq S} \|f^{=T}\|_2^2$. -/
lemma pmfNormSq_coordCondExp (π : PMF Ω) (S : Finset ι) (f : (ι → Ω) → ℂ) :
    pmfNormSq (prodPMF fun _ : ι ↦ π) (coordCondExp π S f) =
      ∑ T ∈ S.powerset, pmfNormSq (prodPMF fun _ : ι ↦ π) (efronSteinProj π T f) := by
  have h := congrArg Complex.re (pmfInner_sum_efronSteinProj π S.powerset 1 1 f)
  simp only [Pi.one_apply, starRingEnd_apply, star_one, one_mul, Complex.re_sum,
    Complex.ofReal_re] at h
  rwa [funext fun x ↦ (coordCondExp_eq_sum_efronSteinProj π S f x).symm, pmfInner_self_re] at h

private lemma coordCondExp_compl_singleton (π : PMF Ω) (j : ι) (F : (ι → Ω) → ℂ) (x : ι → Ω) :
    coordCondExp π {j}ᶜ F x = pmfExpectC π (fun a ↦ F (Function.update x j a)) := by
  rw [coordCondExp_apply, pmfExpectC_def, pmfExpectC_def]
  let _ : Unique {i : ι // i ∉ ({j}ᶜ : Finset ι)} :=
    ⟨⟨⟨j, by simp⟩⟩, fun i ↦ Subtype.ext (by simpa using i.2)⟩
  let e : Ω ≃ ({i : ι // i ∉ ({j}ᶜ : Finset ι)} → Ω) := ⟨fun a _ ↦ a, fun y ↦ y default,
    fun _ ↦ rfl, fun y ↦ funext fun i ↦ congrArg y (Unique.eq_default i).symm⟩
  rw [← e.sum_comp]; refine sum_congr rfl fun a _ ↦ ?_
  rw [toReal_prodPMF_apply, Fintype.prod_unique]; congr 2; ext k; by_cases hkj : k = j
  · subst hkj; simp [e, Function.update_self]
  · simp [hkj]

private lemma noiseOpSubset_insert (π : PMF Ω) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    {j : ι} {U : Finset ι} (hj : j ∉ U) (f : (ι → Ω) → ℂ) (x : ι → Ω) :
    noiseOpSubset π hρ₀ hρ₁ (insert j U) f x = (ρ : ℂ) * noiseOpSubset π hρ₀ hρ₁ U f x +
      (1 - (ρ : ℂ)) * coordCondExp π {j}ᶜ (noiseOpSubset π hρ₀ hρ₁ U f) x := by
  let jS : ↥(insert j U) := ⟨j, mem_insert_self j U⟩
  rw [noiseOpSubset, pmfExpectC_prodPMF_extendProfile (Θ := fun _ ↦ Ω) _ jS]
  let eU : ↥U ≃ {i : ↥(insert j U) // i ≠ jS} :=
    ⟨fun i ↦ ⟨⟨i.1, mem_insert_of_mem i.2⟩, fun h ↦ by
      have h1 : i.1 = j := congrArg Subtype.val h; exact hj (h1 ▸ i.2)⟩,
     fun i ↦ ⟨i.1.1, (mem_insert.mp i.1.2).resolve_left fun h ↦ i.2 (Subtype.ext h)⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  simp_rw [show ∀ a : Ω, pmfExpectC (prodPMF fun i : {i : ↥(insert j U) // i ≠ jS} ↦
      rhoCorrelatedPMF π hρ₀ hρ₁ (x i.1.1)) (fun θo ↦ f fun k ↦ if hk : k ∈ insert j U then
        @extendProfile _ (fun _ ↦ Ω) _ jS a θo ⟨k, hk⟩ else x k) =
      noiseOpSubset π hρ₀ hρ₁ U f (Function.update x j a) from fun a ↦ by
    rw [pmfExpectC_prodPMF_equiv' eU, noiseOpSubset, show (fun i : ↥U ↦ rhoCorrelatedPMF π hρ₀ hρ₁
      (x (eU i).1.1)) = fun i : ↥U ↦ rhoCorrelatedPMF π hρ₀ hρ₁ (Function.update x j a i.1) from
      funext fun i ↦ by simp [eU, Function.update_of_ne (show i.1 ≠ j from fun h ↦ hj (h ▸ i.2))]]
    refine congrArg (pmfExpectC _) (funext fun θo ↦ congrArg f (funext fun k ↦ ?_))
    by_cases hkj : k = j
    · subst hkj; simp only [mem_insert_self, ↓reduceDIte, Function.update_self, hj]
      exact extendProfile_self (Θ := fun _ ↦ Ω) jS a _
    · by_cases hkU : k ∈ U
      · simp only [mem_insert_of_mem hkU, hkU, ↓reduceDIte]
        exact extendProfile_ne (Θ := fun _ ↦ Ω) (fun h ↦ hkj (congrArg Subtype.val h)) a _
      · simp [show k ∉ insert j U by simp [hkj, hkU], hkU, Function.update_of_ne hkj]]
  change noiseOp1 π hρ₀ hρ₁
    (fun a ↦ noiseOpSubset π hρ₀ hρ₁ U f (Function.update x j a)) (x j) = _
  rw [noiseOp1_apply, Function.update_eq_self, coordCondExp_compl_singleton]

private lemma noiseOpSubset_efronSteinProj (π : PMF Ω) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (U S : Finset ι) (f : (ι → Ω) → ℂ) (x : ι → Ω) :
    noiseOpSubset π hρ₀ hρ₁ U (efronSteinProj π S f) x =
      ((ρ : ℂ) ^ (U ∩ S).card) * efronSteinProj π S f x := by
  induction U using Finset.induction generalizing x with
  | empty =>
      have : IsEmpty (∅ : Finset ι) := ⟨fun i ↦ notMem_empty i.1 i.2⟩; rw [noiseOpSubset,
        pmfExpectC_prodPMF_isEmpty _ _ (fun i ↦ x i.1), empty_inter, card_empty, pow_zero,
        one_mul]; exact congrArg (efronSteinProj π S f) (funext fun k ↦ by simp)
  | @insert j U hj ih =>
      rw [noiseOpSubset_insert π hρ₀ hρ₁ hj]; simp_rw [funext ih]
      rw [show (fun y ↦ ((ρ : ℂ) ^ (U ∩ S).card) * efronSteinProj π S f y) =
          ((ρ : ℂ) ^ (U ∩ S).card) • efronSteinProj π S f from rfl,
        coordCondExp_smul, Pi.smul_apply, smul_eq_mul]; by_cases hjS : j ∈ S
      · rw [coordCondExp_efronSteinProj_eq_zero_of_not_subset π
          (fun h ↦ (mem_compl.mp (h hjS)) (mem_singleton_self j)), mul_zero, mul_zero, add_zero,
          insert_inter_of_mem hjS, card_insert_of_notMem fun h ↦ hj (mem_inter.mp h).1,
          pow_succ']; ring
      · rw [coordCondExp_eq_of_dependsOn π {j}ᶜ _ (fun _ _ hyz ↦ efronSteinProj_eq_of_agrees_on π
          S f fun i hi ↦ hyz i (mem_compl.mpr fun h ↦ hjS (mem_singleton.mp h ▸ hi))) x,
          insert_inter_of_notMem hjS]; ring

/-- Eigenvalue action of $N_\rho$: $N_\rho f^{=S} = \rho^{|S|} f^{=S}$. -/
theorem noiseOp_efronSteinProj (π : PMF Ω) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (S : Finset ι)
    (f : (ι → Ω) → ℂ) (x : ι → Ω) : noiseOp π hρ₀ hρ₁ (efronSteinProj π S f) x =
      ((ρ ^ S.card : ℝ) : ℂ) * efronSteinProj π S f x := by
  have huniv (g : (ι → Ω) → ℂ) : noiseOpSubset π hρ₀ hρ₁ univ g x = noiseOp π hρ₀ hρ₁ g x := by
    let e : ι ≃ (univ : Finset ι) :=
      ⟨fun i ↦ ⟨i, mem_univ i⟩, fun j ↦ j.1, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [noiseOpSubset, noiseOp_apply]
    exact (congrArg (pmfExpectC _) (funext fun v ↦ congrArg g
      (funext fun k ↦ by simp [e]))).trans (pmfExpectC_prodPMF_equiv e _ g)
  rw [← huniv, noiseOpSubset_efronSteinProj, univ_inter, Complex.ofReal_pow]

/-- Action of $N_\rho$ on `coordCondExp`: $\sum_{T \subseteq S} \rho^{|T|} f^{=T}$. -/
theorem noiseOp_coordCondExp (π : PMF Ω) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (S : Finset ι)
    (f : (ι → Ω) → ℂ) (x : ι → Ω) : noiseOp π hρ₀ hρ₁ (coordCondExp π S f) x =
      ∑ T ∈ S.powerset, ((ρ ^ T.card : ℝ) : ℂ) * efronSteinProj π T f x := by
  rw [show coordCondExp π S f = fun y ↦ ∑ T ∈ S.powerset, efronSteinProj π T f y from
    funext fun y ↦ coordCondExp_eq_sum_efronSteinProj π S f y, noiseOp_sum]
  exact sum_congr rfl fun T _ ↦ noiseOp_efronSteinProj π hρ₀ hρ₁ T f x

/-- Spectral formula: $\mathrm{Stab}_\rho(f) = \sum_S \rho^{|S|} \|f^{=S}\|_2^2$. -/
theorem noiseStability_eq_sum_efronSteinProj (π : PMF Ω) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (f : (ι → Ω) → ℂ) : noiseStability π hρ₀ hρ₁ f =
      ∑ S : Finset ι, ρ ^ S.card * pmfNormSq (prodPMF fun _ : ι ↦ π) (efronSteinProj π S f) := by
  rw [noiseStability_def, show noiseOp π hρ₀ hρ₁ f = fun x ↦ ∑ T : Finset ι,
      ((ρ ^ T.card : ℝ) : ℂ) * efronSteinProj π T f x from funext fun x ↦ by
    conv_lhs => rw [show f = fun x ↦ ∑ S : Finset ι, efronSteinProj π S f x from
      funext fun x ↦ (sum_efronSteinProj π f x).symm]
    rw [noiseOp_sum]; exact sum_congr rfl fun T _ ↦ noiseOp_efronSteinProj π hρ₀ hρ₁ T f x]
  have h := congrArg Complex.re
    (pmfInner_sum_efronSteinProj π univ 1 (fun T ↦ ((ρ ^ T.card : ℝ) : ℂ)) f)
  simp only [Pi.one_apply, starRingEnd_apply, star_one, one_mul, ← Complex.ofReal_mul,
    Complex.re_sum, Complex.ofReal_re] at h
  rwa [funext fun x ↦ sum_efronSteinProj π f x] at h
end CondExpAndProj
/-- Monotonicity of noise stability in $\rho \in [0, 1]$. -/
theorem noiseStability_mono {ι Ω : Type*} [Fintype ι] [Fintype Ω] (π : PMF Ω)
    {ρ₁ ρ₂ : ℝ} (hρ₁₀ : 0 ≤ ρ₁) (hρ₁₁ : ρ₁ ≤ 1) (hρ₂₀ : 0 ≤ ρ₂) (hρ₂₁ : ρ₂ ≤ 1)
    (hρ : ρ₁ ≤ ρ₂) (f : (ι → Ω) → ℂ) :
    noiseStability π hρ₁₀ hρ₁₁ f ≤ noiseStability π hρ₂₀ hρ₂₁ f := by
  classical
  rw [noiseStability_eq_sum_efronSteinProj, noiseStability_eq_sum_efronSteinProj]
  exact sum_le_sum fun S _ ↦ mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hρ₁₀ hρ S.card) (pmfNormSq_nonneg _ _)

/-! ### 4. Degree-Truncated Efron--Stein Weights and Stability-to-Low-Weight Inequality -/
section LowDegreeWeight
variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]
/-- Efron--Stein weight at degree $\le d$: $W_{\le d}(f) = \sum_{|S| \le d} \|f^{=S}\|_2^2$. -/
def efronSteinLowWeight (π : PMF Ω) (d : ℕ) (f : (ι → Ω) → ℂ) : ℝ :=
  ∑ S ∈ (univ : Finset (Finset ι)).filter (fun S ↦ S.card ≤ d),
    pmfNormSq (prodPMF fun _ : ι ↦ π) (efronSteinProj π S f)

/-- Definitional unfolding of `ProbabilityTheory.efronSteinLowWeight`. -/
lemma efronSteinLowWeight_def (π : PMF Ω) (d : ℕ) (f : (ι → Ω) → ℂ) :
    efronSteinLowWeight π d f = ∑ S ∈ (univ : Finset (Finset ι)).filter (fun S ↦ S.card ≤ d),
      pmfNormSq (prodPMF fun _ : ι ↦ π) (efronSteinProj π S f) := by rfl

/-- Nonnegativity of `ProbabilityTheory.efronSteinLowWeight`. -/
lemma efronSteinLowWeight_nonneg (π : PMF Ω) (d : ℕ) (f : (ι → Ω) → ℂ) :
    0 ≤ efronSteinLowWeight π d f := sum_nonneg fun _ _ ↦ pmfNormSq_nonneg _ _

private lemma efronSteinProj_sub_const_empty (π : PMF Ω) (f : (ι → Ω) → ℂ) :
    efronSteinProj π ∅ (f - fun _ ↦ pmfExpectC (prodPMF fun _ : ι ↦ π) f) = 0 := by
  ext x; simp [efronSteinProj_empty, pmfExpectC_sub]

private lemma efronSteinProj_sub_const_ne (π : PMF Ω) {S : Finset ι} (hS : S ≠ ∅)
    (f : (ι → Ω) → ℂ) (c : ℂ) : efronSteinProj π S (f - fun _ ↦ c) = efronSteinProj π S f := by
  ext x; simp [efronSteinProj_sub, efronSteinProj_const_of_ne_empty π hS]

/-- Centering $f$ gives $W_{\le d}(f - \mathbb{E}[f]) = \sum_{0 < |S| \le d} \|f^{=S}\|_2^2$. -/
lemma efronSteinLowWeight_sub_expect (π : PMF Ω) (d : ℕ) (f : (ι → Ω) → ℂ) :
    efronSteinLowWeight π d (f - fun _ ↦ pmfExpectC (prodPMF fun _ : ι ↦ π) f) =
      ∑ S ∈ (univ : Finset (Finset ι)).filter (fun S ↦ 0 < S.card ∧ S.card ≤ d),
        pmfNormSq (prodPMF fun _ : ι ↦ π) (efronSteinProj π S f) := by
  rw [efronSteinLowWeight_def, show (univ : Finset (Finset ι)).filter (fun S ↦ S.card ≤ d) =
    insert ∅ ((univ : Finset (Finset ι)).filter (fun S ↦ 0 < S.card ∧ S.card ≤ d)) from by
    ext S; by_cases hS : S = ∅ <;> simp [hS, card_pos, nonempty_iff_ne_empty],
    sum_insert (by simp), efronSteinProj_sub_const_empty,
    show pmfNormSq (prodPMF fun _ : ι ↦ π) 0 = 0 by simp [pmfNormSq_def], zero_add]
  exact sum_congr rfl fun S hS ↦ by rw [efronSteinProj_sub_const_ne π
    (nonempty_iff_ne_empty.mp (card_pos.mp (mem_filter.mp hS).2.1))]

/-- Upper bound on noise stability of $f - \mathbb{E}[f]$ via low-degree weight. -/
theorem noiseStability_sub_expect_le (π : PMF Ω) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (d : ℕ) (f : (ι → Ω) → ℂ) :
    noiseStability π hρ₀ hρ₁ (f - fun _ ↦ pmfExpectC (prodPMF fun _ : ι ↦ π) f) ≤
      efronSteinLowWeight π d (f - fun _ ↦ pmfExpectC (prodPMF fun _ : ι ↦ π) f) + ρ ^ (d + 1) *
        pmfNormSq (prodPMF fun _ : ι ↦ π) (f - fun _ ↦ pmfExpectC (prodPMF fun _ : ι ↦ π) f) := by
  rw [noiseStability_eq_sum_efronSteinProj,
    ← sum_filter_add_sum_filter_not univ (fun S : Finset ι ↦ S.card ≤ d), efronSteinLowWeight_def]
  refine add_le_add (sum_le_sum fun S _ ↦ mul_le_of_le_one_left (pmfNormSq_nonneg _ _)
    (pow_le_one₀ hρ₀ hρ₁)) ((sum_le_sum fun S hS ↦ mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hρ₀ hρ₁ (Nat.lt_of_not_ge (mem_filter.mp hS).2))
      (pmfNormSq_nonneg _ _)).trans ?_); rw [← mul_sum, pmfNormSq_eq_sum_efronSteinProj]
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    fun _ _ _ ↦ pmfNormSq_nonneg _ _) (pow_nonneg hρ₀ _)

/-- High $(1-\delta)$-stability yields $W_{\le d}(f-\mathbb{E}[f]) \ge \delta/2$. -/
theorem efronSteinLowWeight_ge_of_noiseStability (π : PMF Ω) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    {d : ℕ} (hd : (1 / δ) * Real.log (2 / δ) ≤ (d : ℝ)) {f : (ι → Ω) → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    (hstab : δ < noiseStability π (sub_nonneg.mpr hδ₁) (sub_le_self _ hδ₀.le)
      (f - fun _ ↦ pmfExpectC (prodPMF fun _ : ι ↦ π) f)) :
    δ / 2 ≤ efronSteinLowWeight π d (f - fun _ ↦ pmfExpectC (prodPMF fun _ : ι ↦ π) f) := by
  let πn := prodPMF fun _ : ι ↦ π
  have h0 : 0 ≤ 1 - δ := sub_nonneg.mpr hδ₁; have h1 : 1 - δ ≤ 1 := sub_le_self _ hδ₀.le
  have hm : Real.log (2 / δ) ≤ (d : ℝ) * δ := by
    have := mul_le_mul_of_nonneg_right hd hδ₀.le
    rwa [one_div, mul_right_comm, inv_mul_cancel₀ hδ₀.ne', one_mul] at this
  have hpow : (1 - δ) ^ (d + 1) ≤ δ / 2 := calc
    (1 - δ) ^ (d + 1) ≤ (1 - δ) ^ d := pow_le_pow_of_le_one h0 h1 (Nat.le_succ d)
    _ ≤ Real.exp (-δ) ^ d := pow_le_pow_left₀ h0 (by linarith [Real.add_one_le_exp (-δ)]) d
    _ = Real.exp (-(d : ℝ) * δ) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-Real.log (2 / δ)) := Real.exp_le_exp.mpr (by linarith)
    _ = δ / 2 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have h2 : (1 - δ) ^ (d + 1) * pmfNormSq πn (f - fun _ ↦ pmfExpectC πn f) ≤ δ / 2 :=
    ((mul_le_mul_of_nonneg_left ((pmfNormSq_sub_pmfExpectC_le πn f).trans
      (pmfNormSq_le_one πn hf)) (pow_nonneg h0 _)).trans_eq (mul_one _)).trans hpow
  linarith [noiseStability_sub_expect_le π h0 h1 d f, h2]
end LowDegreeWeight

/-! ### 5. Coordinate-Embedding and Padding Invariance -/
private lemma pmfExpectC_prodPMF_comp_emb_gen {ι ι' Ω : Type*} [Fintype ι] [Fintype ι']
    [DecidableEq ι] [DecidableEq ι'] [Fintype Ω] (P : ι' → PMF Ω) (e : ι ↪ ι')
    (f : (ι → Ω) → ℂ) : pmfExpectC (prodPMF P) (fun y ↦ f (fun i ↦ y (e i))) =
      pmfExpectC (prodPMF fun i : ι ↦ P (e i)) f := by
  let S : Finset ι' := univ.image e; rw [pmfExpectC_prodPMF_split P S]
  let eS : ι ≃ S := Equiv.ofBijective (fun i ↦ ⟨e i, mem_image_of_mem e (mem_univ i)⟩)
    ⟨fun _ _ h ↦ e.injective (congrArg Subtype.val h), fun j ↦ by
      rcases mem_image.mp j.2 with ⟨i, _, hi⟩; exact ⟨i, Subtype.ext hi⟩⟩
  simp_rw [show ∀ (u : {j : ι' // j ∉ S} → Ω), pmfExpectC (prodPMF fun j : S ↦ P j.1)
    (fun v ↦ f (fun i ↦ if hi : e i ∈ S then v ⟨e i, hi⟩ else u ⟨e i, hi⟩)) =
    pmfExpectC (prodPMF fun i : ι ↦ P (e i)) f from fun u ↦ by
      rw [show (fun v : ↥S → Ω ↦ f (fun i ↦ if hi : e i ∈ S then v ⟨e i, hi⟩ else _)) =
        fun v ↦ f (fun i ↦ v (eS i)) from funext fun v ↦ congrArg f (funext fun i ↦ by
          split_ifs with hi; exacts [rfl, absurd (mem_image_of_mem e (mem_univ i)) hi])]
      exact pmfExpectC_prodPMF_equiv eS (fun j : S ↦ P j.1) f, pmfExpectC_const]
section EmbCommon
variable {ι ι' Ω : Type*} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype Ω]
/-- Coordinate-embedding invariance for `ProbabilityTheory.pmfExpectC`. -/
lemma pmfExpectC_prodPMF_comp_emb (π : PMF Ω) (e : ι ↪ ι') (f : (ι → Ω) → ℂ) :
    pmfExpectC (prodPMF fun _ : ι' ↦ π) (fun y ↦ f (fun i ↦ y (e i))) =
      pmfExpectC (prodPMF fun _ : ι ↦ π) f := pmfExpectC_prodPMF_comp_emb_gen _ e f

/-- Coordinate-embedding invariance for `ProbabilityTheory.pmfInner`. -/
lemma pmfInner_prodPMF_comp_emb (π : PMF Ω) (e : ι ↪ ι') (f g : (ι → Ω) → ℂ) :
    pmfInner (prodPMF fun _ : ι' ↦ π) (fun y ↦ f (fun i ↦ y (e i)))
      (fun y ↦ g (fun i ↦ y (e i))) = pmfInner (prodPMF fun _ : ι ↦ π) f g :=
  pmfExpectC_prodPMF_comp_emb π e (fun x ↦ starRingEnd ℂ (f x) * g x)

/-- Coordinate-embedding invariance for `ProbabilityTheory.pmfNormSq`. -/
lemma pmfNormSq_prodPMF_comp_emb (π : PMF Ω) (e : ι ↪ ι') (f : (ι → Ω) → ℂ) :
    pmfNormSq (prodPMF fun _ : ι' ↦ π) (fun y ↦ f (fun i ↦ y (e i))) =
      pmfNormSq (prodPMF fun _ : ι ↦ π) f := by
  simpa only [pmfInner_self, Complex.ofReal_re] using
    congrArg Complex.re (pmfInner_prodPMF_comp_emb π e f f)

/-- Coordinate-embedding invariance for conditional expectations. -/
lemma coordCondExp_comp_emb (π : PMF Ω) (e : ι ↪ ι') (S' : Finset ι')
    (f : (ι → Ω) → ℂ) (y : ι' → Ω) : coordCondExp π S' (fun z ↦ f (fun i ↦ z (e i))) y =
      coordCondExp π (S'.preimage e (e.injective.injOn)) f (fun i ↦ y (e i)) := by
  let T := S'.preimage e (e.injective.injOn)
  let A : Finset {j : ι' // j ∉ S'} := univ.filter fun j ↦ j.1 ∈ Set.range e
  rw [coordCondExp_apply, pmfExpectC_prodPMF_split (fun _ : {j : ι' // j ∉ S'} ↦ π) A]
  let eA : {i : ι // i ∉ T} ≃ A := Equiv.ofBijective (fun i ↦ ⟨⟨e i.1, fun hm ↦
    i.2 (mem_preimage.mpr hm)⟩, mem_filter.mpr ⟨mem_univ _, ⟨i.1, rfl⟩⟩⟩) ⟨fun _ _ h ↦
      Subtype.ext (e.injective (congrArg (fun z ↦ z.1.1) h)), fun j ↦ by
        rcases (mem_filter.mp j.2).2 with ⟨i, hi⟩
        exact ⟨⟨i, fun hm ↦ j.1.2 (hi ▸ mem_preimage.mp hm)⟩, Subtype.ext (Subtype.ext hi)⟩⟩
  simp_rw [show ∀ (u : {j : {j : ι' // j ∉ S'} // j ∉ A} → Ω), pmfExpectC (prodPMF fun _ : A ↦ π)
    (fun v ↦ f (fun i ↦ if hi : e i ∈ S' then y (e i) else if hiA :
      (⟨e i, hi⟩ : {j : ι' // j ∉ S'}) ∈ A then v ⟨⟨e i, hi⟩, hiA⟩
      else u ⟨⟨e i, hi⟩, hiA⟩)) = coordCondExp π T f (fun i ↦ y (e i)) from fun u ↦ by
    rw [coordCondExp_apply, ← pmfExpectC_prodPMF_equiv eA (fun _ : A ↦ π)
      (fun z ↦ f (fun i ↦ if hi : i ∈ T then y (e i) else z ⟨i, hi⟩))]
    congr 1; ext v; congr 1; ext i; by_cases h1 : e i ∈ S' <;> simp [h1, T, A]; rfl,
    pmfExpectC_const]; rfl

/-- Efron--Stein projections along mapped subsets are preserved under coordinate embeddings. -/
lemma efronSteinProj_comp_emb_map (π : PMF Ω) (e : ι ↪ ι') (S : Finset ι)
    (f : (ι → Ω) → ℂ) (y : ι' → Ω) : efronSteinProj π (S.map e) (fun z ↦ f (fun i ↦ z (e i))) y =
      efronSteinProj π S f (fun i ↦ y (e i)) := by
  have hpow : (S.map e).powerset = S.powerset.image (Finset.map e) := by
    ext T'; simp only [mem_powerset, mem_image]; constructor
    · intro hT'; refine ⟨T'.preimage e e.injective.injOn, fun i hi ↦ ?_, ?_⟩
      · rcases mem_map.mp (hT' (mem_preimage.mp hi)) with ⟨j, hj, he⟩; exact e.injective he ▸ hj
      · ext j; simp only [mem_map, mem_preimage]
        exact ⟨fun ⟨i, hi, he⟩ ↦ he ▸ hi, fun hj ↦ by
          rcases mem_map.mp (hT' hj) with ⟨i, _, rfl⟩; exact ⟨i, hj, rfl⟩⟩
    · rintro ⟨T, hT, rfl⟩; exact map_subset_map.mpr hT
  rw [efronSteinProj_apply, efronSteinProj_apply, hpow, sum_image fun _ _ _ _ h ↦ map_inj.mp h]
  refine sum_congr rfl fun T _ ↦ ?_; rw [card_map, card_map, coordCondExp_comp_emb,
    show (T.map e).preimage e e.injective.injOn = T from by ext; simp]
end EmbCommon
/-- Efron--Stein projections on subsets touching padded coordinates vanish identically. -/
lemma efronSteinProj_comp_emb_eq_zero {ι ι' Ω : Type*} [Fintype ι'] [DecidableEq ι'] [Fintype Ω]
    (π : PMF Ω) (e : ι ↪ ι') {S' : Finset ι'} (hS' : ∃ j ∈ S', j ∉ Set.range e)
    (f : (ι → Ω) → ℂ) (y : ι' → Ω) :
    efronSteinProj π S' (fun z ↦ f (fun i ↦ z (e i))) y = 0 := by
  classical
  have : Finite ι := Finite.of_injective e e.injective; let _ : Fintype ι := Fintype.ofFinite ι
  rcases hS' with ⟨j, hjS', hjr⟩; rw [efronSteinProj_apply]
  refine sum_powerset_alt_eq_zero hjS' (fun R ↦ coordCondExp π R (fun z ↦ f (fun i ↦
    z (e i))) y) fun R _ ↦ ?_
  have hpre : (insert j R).preimage e e.injective.injOn = R.preimage e e.injective.injOn := by
    ext i; simp only [mem_preimage, mem_insert]
    exact ⟨fun h ↦ h.resolve_left fun hq ↦ hjr ⟨i, hq⟩, Or.inr⟩
  rw [coordCondExp_comp_emb, coordCondExp_comp_emb, hpre]

/-- Coordinate-embedding invariance of `ProbabilityTheory.noiseOp`. -/
theorem noiseOp_comp_emb {ι ι' Ω : Type*} [Fintype ι] [Fintype ι'] [Fintype Ω]
    (π : PMF Ω) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (e : ι ↪ ι') (f : (ι → Ω) → ℂ)
    (y : ι' → Ω) : noiseOp π hρ₀ hρ₁ (fun z ↦ f (fun i ↦ z (e i))) y =
      noiseOp π hρ₀ hρ₁ f (fun i ↦ y (e i)) := by
  classical
  rw [noiseOp_apply, noiseOp_apply]; exact pmfExpectC_prodPMF_comp_emb_gen _ e f

/-- Coordinate-embedding invariance of `ProbabilityTheory.noiseStability`. -/
theorem noiseStability_comp_emb {ι ι' Ω : Type*} [Fintype ι] [Fintype ι'] [Fintype Ω]
    (π : PMF Ω) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (e : ι ↪ ι') (f : (ι → Ω) → ℂ) :
    noiseStability π hρ₀ hρ₁ (fun z ↦ f (fun i ↦ z (e i))) = noiseStability π hρ₀ hρ₁ f := by
  classical
  rw [noiseStability_def, noiseStability_def, show noiseOp π hρ₀ hρ₁ (fun z ↦
    f (fun i ↦ z (e i))) = fun y ↦ noiseOp π hρ₀ hρ₁ f (fun i ↦ y (e i)) from
      funext fun y ↦ noiseOp_comp_emb _ _ _ _ _ y, pmfInner_prodPMF_comp_emb]

/-- `Fin.castLE` padding invariance for `ProbabilityTheory.pmfExpectC`. -/
lemma pmfExpectC_prodPMF_castLE {n m : ℕ} {Ω : Type*} [Fintype Ω] (π : PMF Ω) (hnm : n ≤ m)
    (f : (Fin n → Ω) → ℂ) : pmfExpectC (prodPMF fun _ : Fin m ↦ π) (fun y ↦
      f (fun i ↦ y (Fin.castLE hnm i))) = pmfExpectC (prodPMF fun _ : Fin n ↦ π) f :=
  pmfExpectC_prodPMF_comp_emb π (Fin.castLEEmb hnm) f

/-- `Fin.castLE` padding invariance for `ProbabilityTheory.efronSteinProj`. -/
lemma efronSteinProj_castLE {n m : ℕ} {Ω : Type*} [Fintype Ω] (π : PMF Ω) (hnm : n ≤ m)
    (S : Finset (Fin n)) (f : (Fin n → Ω) → ℂ) (y : Fin m → Ω) : efronSteinProj π
      (S.map (Fin.castLEEmb hnm)) (fun z ↦ f (fun i ↦ z (Fin.castLE hnm i))) y =
      efronSteinProj π S f (fun i ↦ y (Fin.castLE hnm i)) :=
  efronSteinProj_comp_emb_map π (Fin.castLEEmb hnm) S f y

/-- `Fin.castLE` padding invariance for `ProbabilityTheory.noiseStability`. -/
theorem noiseStability_castLE {n m : ℕ} {Ω : Type*} [Fintype Ω] (π : PMF Ω) {ρ : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hnm : n ≤ m) (f : (Fin n → Ω) → ℂ) :
    noiseStability π hρ₀ hρ₁ (fun z ↦ f (fun i ↦ z (Fin.castLE hnm i))) =
      noiseStability π hρ₀ hρ₁ f := noiseStability_comp_emb π hρ₀ hρ₁ (Fin.castLEEmb hnm) f

/-! ### 6. Concrete Non-Vacuity Witnesses on `Fin 2 → Bool` -/
private def fairCoinPMF : PMF Bool := PMF.ofFintype (fun _ : Bool ↦ (1 / 2 : ℝ≥0∞))
  (by rw [Fintype.sum_bool, one_div]; exact ENNReal.inv_two_add_inv_two)

private lemma sum_fin2_bool {M : Type*} [AddCommMonoid M] (g : (Fin 2 → Bool) → M) :
    (∑ x : Fin 2 → Bool, g x) =
      g ![true, true] + g ![true, false] + g ![false, true] + g ![false, false] := by
  let e : Bool × Bool ≃ (Fin 2 → Bool) := ⟨fun p ↦ ![p.1, p.2], fun x ↦ (x 0, x 1),
    fun ⟨_, _⟩ ↦ by ext <;> rfl, fun _ ↦ funext fun i ↦ by fin_cases i <;> rfl⟩
  rw [← e.sum_comp, Fintype.sum_prod_type]; simp [e]; abel

private lemma fin2_fair_toReal (x : Fin 2 → Bool) :
    ((prodPMF fun _ : Fin 2 ↦ fairCoinPMF) x).toReal = 1 / 4 := by
  simp [fairCoinPMF]; norm_num

private lemma fin2_fair_expect (g : (Fin 2 → Bool) → ℂ) :
    pmfExpectC (prodPMF fun _ : Fin 2 ↦ fairCoinPMF) g = (1 / 4 : ℂ) *
      (g ![true, true] + g ![true, false] + g ![false, true] + g ![false, false]) := by
  rw [pmfExpectC_def]; simp_rw [fin2_fair_toReal, ← mul_sum, sum_fin2_bool]; norm_num

private lemma fin2_fair_normSq (g : (Fin 2 → Bool) → ℂ) :
    pmfNormSq (prodPMF fun _ : Fin 2 ↦ fairCoinPMF) g = (1 / 4 : ℝ) *
      (‖g ![true, true]‖ ^ 2 + ‖g ![true, false]‖ ^ 2 +
        ‖g ![false, true]‖ ^ 2 + ‖g ![false, false]‖ ^ 2) := by
  rw [pmfNormSq_def]; simp_rw [fin2_fair_toReal, ← mul_sum, sum_fin2_bool]

private lemma sum_finset_fin2 {M : Type*} [AddCommMonoid M] (F : Finset (Fin 2) → M) :
    (∑ S : Finset (Fin 2), F S) = F ∅ + F {0} + F {1} + F {0, 1} := by
  rw [show (univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} from by decide,
    sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)]; simp [add_assoc]

/-- Non-vacuity witness on `Fin 2 → Bool` for $f(x) = \mathbf{1}_{x_0 \wedge x_1}$. -/
theorem exists_nontrivial_efronSteinNoise_witness :
    ∃ (π : PMF Bool) (f : (Fin 2 → Bool) → ℂ), Nontrivial (Fin 2) ∧ Nontrivial Bool ∧
      (∀ x, ‖f x‖ ≤ 1) ∧ pmfExpectC (prodPMF fun _ : Fin 2 ↦ π) f = 1 / 4 ∧
      (∀ S, pmfNormSq (prodPMF fun _ : Fin 2 ↦ π) (efronSteinProj π S f) = 1 / 16) ∧
      efronSteinLowWeight π 1 (f - fun _ ↦ pmfExpectC (prodPMF fun _ : Fin 2 ↦ π) f) = 1 / 8 ∧
      noiseStability π (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
        (f - fun _ ↦ pmfExpectC (prodPMF fun _ : Fin 2 ↦ π) f) = 5 / 64 := by
  let f : (Fin 2 → Bool) → ℂ := fun x ↦ if x 0 && x 1 then 1 else 0
  have hf1 : ∀ x, ‖f x‖ ≤ 1 := fun x ↦ by dsimp [f]; split_ifs <;> norm_num
  have hE : pmfExpectC (prodPMF fun _ : Fin 2 ↦ fairCoinPMF) f = 1 / 4 := by
    rw [fin2_fair_expect]; simp [f]
  have hproj (k : Fin 2) (x : Fin 2 → Bool) :
      efronSteinProj fairCoinPMF {k} f x = if x k then (1 / 4 : ℂ) else (-1 / 4 : ℂ) := by
    rw [efronSteinProj_apply, show ({k} : Finset (Fin 2)).powerset = {∅, {k}} from by
      ext S; simp [subset_singleton_iff], sum_pair (empty_ne_singleton k), coordCondExp_empty, hE,
      show coordCondExp fairCoinPMF {k} f x = (1 / 2 : ℂ) * f (Function.update x (1 - k) true) +
        (1 / 2 : ℂ) * f (Function.update x (1 - k) false) from by
        rw [show ({k} : Finset (Fin 2)) = ({1 - k} : Finset (Fin 2))ᶜ from by revert k; decide,
          coordCondExp_compl_singleton, pmfExpectC_def, Fintype.sum_bool]; simp [fairCoinPMF]]
    fin_cases k <;> [cases hx : x 0; cases hx : x 1] <;> norm_num [f, hx]
  have h0n : pmfNormSq (prodPMF fun _ : Fin 2 ↦ fairCoinPMF) (efronSteinProj fairCoinPMF ∅ f) =
      1 / 16 := by simp only [efronSteinProj_empty, hE, fin2_fair_normSq]; norm_num
  have hkn (k : Fin 2) : pmfNormSq (prodPMF fun _ : Fin 2 ↦ fairCoinPMF)
      (efronSteinProj fairCoinPMF {k} f) = 1 / 16 := by
    rw [fin2_fair_normSq]; simp_rw [hproj k]; fin_cases k <;> norm_num
  have h12n : pmfNormSq (prodPMF fun _ : Fin 2 ↦ fairCoinPMF)
      (efronSteinProj fairCoinPMF {0, 1} f) = 1 / 16 := by
    have hp := pmfNormSq_eq_sum_efronSteinProj fairCoinPMF f
    rw [show pmfNormSq (prodPMF fun _ : Fin 2 ↦ fairCoinPMF) f = 1 / 4 from by
      rw [fin2_fair_normSq]; simp [f], sum_finset_fin2, h0n, hkn 0, hkn 1] at hp; linarith
  refine ⟨fairCoinPMF, f, inferInstance, inferInstance, hf1, hE, fun S ↦ ?_, ?_, ?_⟩
  · rcases (by revert S; decide : S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {0, 1}) with
      rfl | rfl | rfl | rfl; exacts [h0n, hkn 0, hkn 1, h12n]
  · rw [efronSteinLowWeight_sub_expect, show (univ : Finset (Finset (Fin 2))).filter
      (fun S ↦ 0 < S.card ∧ S.card ≤ 1) = {{0}, {1}} from by decide,
      sum_pair (by decide), hkn 0, hkn 1]; norm_num
  · rw [noiseStability_eq_sum_efronSteinProj, sum_finset_fin2, efronSteinProj_sub_const_empty,
      efronSteinProj_sub_const_ne fairCoinPMF (by decide), efronSteinProj_sub_const_ne fairCoinPMF
      (by decide), efronSteinProj_sub_const_ne fairCoinPMF (by decide), hkn 0, hkn 1, h12n]
    norm_num [pmfNormSq_def]

/-- Non-vacuity witness on `Fin 2 → Bool` for `efronSteinLowWeight_ge_of_noiseStability`. -/
theorem exists_efronSteinLowWeight_stability_witness :
    ∃ (π : PMF Bool) (f : (Fin 2 → Bool) → ℂ), Nontrivial (Fin 2) ∧ Nontrivial Bool ∧
      (∀ x, ‖f x‖ ≤ 1) ∧ (1 / 8 : ℝ) < noiseStability π (by norm_num : (0 : ℝ) ≤ 1 - 1 / 8)
        (by norm_num : (1 - 1 / 8 : ℝ) ≤ 1)
        (f - fun _ ↦ pmfExpectC (prodPMF fun _ : Fin 2 ↦ π) f) ∧
      (1 / (1 / 8 : ℝ)) * Real.log (2 / (1 / 8 : ℝ)) ≤ (32 : ℝ) ∧ (1 / 8 : ℝ) / 2 ≤
        efronSteinLowWeight π 32 (f - fun _ ↦ pmfExpectC (prodPMF fun _ : Fin 2 ↦ π) f) := by
  let f : (Fin 2 → Bool) → ℂ := fun x ↦ if x 0 then 1 else 0
  have hf1 : ∀ x, ‖f x‖ ≤ 1 := fun x ↦ by dsimp [f]; split_ifs <;> norm_num
  have hE : pmfExpectC (prodPMF fun _ : Fin 2 ↦ fairCoinPMF) f = 1 / 2 := by
    rw [fin2_fair_expect]; simp [f]; norm_num
  let g := f - fun _ ↦ pmfExpectC (prodPMF fun _ : Fin 2 ↦ fairCoinPMF) f
  have hgv (x) : g x = if x 0 then (1 / 2 : ℂ) else (-1 / 2 : ℂ) := by
    simp only [g, Pi.sub_apply, hE]; cases hx0 : x 0 <;> norm_num [f, hx0]
  have hg0 := efronSteinProj_sub_const_empty fairCoinPMF f
  let emb : Fin 1 ↪ Fin 2 := ⟨fun _ ↦ 0, fun a b _ ↦ Subsingleton.elim a b⟩
  let f₁ : (Fin 1 → Bool) → ℂ := fun z ↦ if z 0 then 1 / 2 else -1 / 2
  have hz (S : Finset (Fin 2)) (h1 : (1 : Fin 2) ∈ S) : efronSteinProj fairCoinPMF S g = 0 := by
    ext y; rw [show g = fun z ↦ f₁ (fun i ↦ z (emb i)) from funext hgv]
    exact efronSteinProj_comp_emb_eq_zero fairCoinPMF emb
      ⟨1, h1, fun ⟨_, hi⟩ ↦ Fin.zero_ne_one hi⟩ f₁ y
  have hg1 : efronSteinProj fairCoinPMF {0} g = g := by
    ext x; have ht := sum_efronSteinProj fairCoinPMF g x
    rw [sum_finset_fin2, hg0, hz {1} (by simp), hz {0, 1} (by simp)] at ht
    simpa only [Pi.zero_apply, zero_add, add_zero] using ht
  have hstab : (1 / 8 : ℝ) < noiseStability fairCoinPMF (by norm_num : (0 : ℝ) ≤ 1 - 1 / 8)
      (by norm_num : (1 - 1 / 8 : ℝ) ≤ 1) g := by
    rw [noiseStability_eq_sum_efronSteinProj, sum_finset_fin2, hg0, hg1, hz {1} (by simp),
      hz {0, 1} (by simp), fin2_fair_normSq g]; simp_rw [hgv]; norm_num [pmfNormSq_def]
  have hlog : (1 / (1 / 8 : ℝ)) * Real.log (2 / (1 / 8 : ℝ)) ≤ (32 : ℝ) := by
    have hp : (2 : ℝ) ^ 4 < (Real.exp 1) ^ 4 := pow_lt_pow_left₀
      (by linarith [Real.add_one_lt_exp one_ne_zero]) (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at hp; norm_num at hp
    have h16 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hp
    rw [show (2 : ℝ) / (1 / 8) = 16 by norm_num]; linarith
  exact ⟨fairCoinPMF, f, inferInstance, inferInstance, hf1, hstab, hlog,
    efronSteinLowWeight_ge_of_noiseStability fairCoinPMF (by norm_num) (by norm_num)
      hlog hf1 hstab⟩

end ProbabilityTheory
