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
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Statistics.HighDimensional.MinimaxRisk
public import Mathlib.InformationTheory.Hamming
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Section III-A & Section VI-C: Assouad Uniform-Center Minimax Lower Bound

Formalization of Theorem III.3 (eq. (16), lines 177–181) and its
Section VI-C proof (Lemma VI.3 eqs. (32)–(36), lines 414–465) of
Haricharan Balasundaram and Andrew Thangaraj, *"Distribution Estimation with Side Information"*
(`arXiv:2601.08535v2`), on canonical `PaperLib` and `Mathlib` carriers
(`Convex.simplexBarycenter (Fin d)`, `EuclideanSpace ℝ (Fin d)`, `Convex.probSimplex`,
`Convex.probSimplexInt`, `Metric.closedBall`, `minimaxL2Risk`, `ProbabilityTheory.hypercubeFlip`,
`hammingDist`, and `InformationTheory.discreteKLDiv`).

## Main declarations

* `Papers.arxiv_2601_08535.norm_sq_simplexBarycenter`,
  `Papers.arxiv_2601_08535.norm_simplexBarycenter`, `Papers.arxiv_2601_08535.boolSign`,
  `Papers.arxiv_2601_08535.hypercubeFlipEquiv`,
  `Papers.arxiv_2601_08535.cast_hammingDist_eq_sum`.
* `Papers.arxiv_2601_08535.exp_neg_half_discreteKLDiv_le_sum_sqrt_mul`,
  `Papers.arxiv_2601_08535.sum_sqrt_sampleProb_mul`,
  `Papers.arxiv_2601_08535.sq_sum_sqrt_mul_le_mul_two_sub`,
  `Papers.arxiv_2601_08535.half_exp_neg_mul_discreteKLDiv_le_sum_min_sampleProb`,
  `Papers.arxiv_2601_08535.worstCaseL2Risk_ge_assouad`,
  `Papers.arxiv_2601_08535.minimaxL2Risk_ge_assouad`: Lemma VI.3.
* `Papers.arxiv_2601_08535.uniformAssouadFamily`,
  `Papers.arxiv_2601_08535.finPairEmbedding`, `Papers.arxiv_2601_08535.finPairEquiv`,
  `Papers.arxiv_2601_08535.uniformAssouadFamily_mem_probSimplexInt`,
  `Papers.arxiv_2601_08535.uniformAssouadFamily_mem_probSimplex`,
  `Papers.arxiv_2601_08535.dist_sq_uniformAssouadFamily_barycenter`,
  `Papers.arxiv_2601_08535.dist_uniformAssouadFamily_barycenter_le`,
  `Papers.arxiv_2601_08535.uniformAssouadCoordLoss`,
  `Papers.arxiv_2601_08535.dist_sq_add_dist_sq_uniformAssouadFamily_ge`,
  `Papers.arxiv_2601_08535.discreteKLDiv_uniformAssouadFamily_hypercubeFlip_le`: eqs. (38)–(39).
* `Papers.arxiv_2601_08535.minimaxL2Risk_open_simplexBarycenter_ge_of_tau`,
  `Papers.arxiv_2601_08535.minimaxL2Risk_simplexBarycenter_ge_of_tau`,
  `Papers.arxiv_2601_08535.minimaxL2Risk_open_simplexBarycenter_ge`,
  `Papers.arxiv_2601_08535.minimaxL2Risk_simplexBarycenter_ge`: eq. (40) and Theorem III.3
  (eq. (16)), valid for all `2 ≤ d` and `d ≤ n` (both even and odd
  dimension `d`).

## Source correspondence

* `main.tex`: Section III-A (lines 177–181, eq. (16))
  and Section VI-C (lines 414–465, eqs. (36)–(40)).
-/

public section

open scoped BigOperators
open Convex ProbabilityTheory InformationTheory

namespace Papers.arxiv_2601_08535

/-! ### 1. Simplex Barycenter Norm and Hypercube Coordinates -/

section UniformAndHypercube

/-- Squared Euclidean norm `‖simplexBarycenter (Fin d)‖ ^ 2 = (d : ℝ)⁻¹`. -/
lemma norm_sq_simplexBarycenter (d : ℕ) :
    ‖simplexBarycenter (Fin d)‖ ^ 2 = (d : ℝ)⁻¹ := by
  rw [norm_sq_eq_sum_sq]
  simp only [simplexBarycenter_apply, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'; field_simp

/-- Euclidean norm `‖simplexBarycenter (Fin d)‖ = (√(d : ℝ))⁻¹`. -/
lemma norm_simplexBarycenter (d : ℕ) :
    ‖simplexBarycenter (Fin d)‖ = (√(d : ℝ))⁻¹ := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_simplexBarycenter, Real.sqrt_inv]

/-- Sign map `Bool → {-1, +1} ⊂ ℝ` sending `true` to `1` and `false` to `-1`. -/
def boolSign (b : Bool) : ℝ := if b then 1 else -1
/-- Unfolding formula for `boolSign`. -/
lemma boolSign_def (b : Bool) : boolSign b = if b then 1 else -1 := by rfl
/-- `boolSign true = 1`. -/
@[simp, grind =] lemma boolSign_true : boolSign true = 1 := by rfl
/-- `boolSign false = -1`. -/
@[simp, grind =] lemma boolSign_false : boolSign false = -1 := by rfl
/-- `boolSign b ^ 2 = 1` for every `b : Bool`. -/
@[simp, grind =] lemma boolSign_sq (b : Bool) : boolSign b ^ 2 = 1 := by
  cases b <;> norm_num [boolSign]
/-- `|boolSign b| = 1` for every `b : Bool`. -/
@[simp, grind =] lemma abs_boolSign (b : Bool) : |boolSign b| = 1 := by
  cases b <;> norm_num [boolSign]
/-- Negating a Boolean flips the sign of `boolSign`. -/
@[simp, grind =] lemma boolSign_not (b : Bool) : boolSign (!b) = -boolSign b := by
  cases b <;> norm_num [boolSign]

/-- Coordinate flip `v ↦ hypercubeFlip v r` as a self-inverse equivalence on `Fin l → Bool`. -/
def hypercubeFlipEquiv {l : ℕ} (r : Fin l) : (Fin l → Bool) ≃ (Fin l → Bool) where
  toFun v := hypercubeFlip v r
  invFun v := hypercubeFlip v r
  left_inv v := hypercubeFlip_involutive r v
  right_inv v := hypercubeFlip_involutive r v

/-- Application formula for `hypercubeFlipEquiv`. -/
@[simp, grind =] lemma hypercubeFlipEquiv_apply {l : ℕ} (r : Fin l) (v : Fin l → Bool) :
    hypercubeFlipEquiv r v = hypercubeFlip v r := by rfl

/-- Expressing `(hammingDist v v' : ℝ)` as a sum of indicator values over coordinates. -/
lemma cast_hammingDist_eq_sum {l : ℕ} (v v' : Fin l → Bool) :
    (hammingDist v v' : ℝ) = ∑ r : Fin l, if v r ≠ v' r then (1 : ℝ) else 0 := by
  rw [hammingDist, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> simp

end UniformAndHypercube

/-! ### 2. Hellinger Affinity, Bretagnolle–Huber Bound, and Assouad's Lemma -/

section AssouadLemma

/-- For `a, b > 0`, `a * Real.exp (-(1 / 2) * Real.log (a / b)) = √(a * b)`. -/
lemma mul_exp_neg_half_log_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * Real.exp (-(1 / 2 : ℝ) * Real.log (a / b)) = √(a * b) := by
  rw [← sq_eq_sq₀ (mul_nonneg ha.le (Real.exp_nonneg _)) (Real.sqrt_nonneg _), mul_pow,
    ← Real.exp_nat_mul, Real.sq_sqrt (mul_nonneg ha.le hb.le),
    show (2 : ℕ) * (-(1 / 2 : ℝ) * Real.log (a / b)) = -Real.log (a / b) by ring,
    Real.exp_neg, Real.exp_log (div_pos ha hb)]
  field_simp

/-- Hellinger affinity lower bound via discrete KL divergence for `p ∈ probSimplex (Fin d)`
and strictly positive `p, q : EuclideanSpace ℝ (Fin d)`. -/
lemma exp_neg_half_discreteKLDiv_le_sum_sqrt_mul {d : ℕ}
    {p q : EuclideanSpace ℝ (Fin d)} (hp : p ∈ probSimplex (Fin d))
    (hp_pos : ∀ i, 0 < p i) (hq_pos : ∀ i, 0 < q i) :
    Real.exp (-(1 / 2 : ℝ) * discreteKLDiv p.ofLp q.ofLp) ≤ ∑ i : Fin d, √(p i * q i) := by
  set K : ℝ := discreteKLDiv p.ofLp q.ofLp
  have hK : K = ∑ i : Fin d, p i * Real.log (p i / q i) := discreteKLDiv_eq_sum p.ofLp q.ofLp
  have hsum : (∑ i : Fin d, p i * (1 + (-(1 / 2 : ℝ) * Real.log (p i / q i) + (1 / 2 : ℝ) * K))) ≤
      ∑ i : Fin d, p i * Real.exp (-(1 / 2 : ℝ) * Real.log (p i / q i) + (1 / 2 : ℝ) * K) :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ) * Real.log (p i / q i) + (1 / 2 : ℝ) * K)])
      (coord_nonneg_of_mem_probSimplex hp i)
  rw [show (∑ i : Fin d, p i * (1 + (-(1 / 2 : ℝ) * Real.log (p i / q i) + (1 / 2 : ℝ) * K))) =
      1 by simp_rw [show ∀ i : Fin d, p i * (1 + (-(1 / 2 : ℝ) * Real.log (p i / q i) +
        (1 / 2 : ℝ) * K)) = p i - (1 / 2 : ℝ) * (p i * Real.log (p i / q i)) +
        p i * ((1 / 2 : ℝ) * K) from fun _ ↦ by ring, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        sum_eq_one_of_mem_probSimplex hp, ← hK]; ring,
    show (∑ i : Fin d, p i * Real.exp (-(1 / 2 : ℝ) * Real.log (p i / q i) + (1 / 2 : ℝ) * K)) =
      (∑ i : Fin d, √(p i * q i)) * Real.exp ((1 / 2 : ℝ) * K) by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.exp_add, ← mul_assoc, mul_exp_neg_half_log_div (hp_pos i) (hq_pos i)]] at hsum
  have hmul := mul_le_mul_of_nonneg_right hsum (Real.exp_nonneg (-(1 / 2 : ℝ) * K))
  rw [one_mul, mul_assoc, ← Real.exp_add] at hmul
  simpa [show (1 / 2 : ℝ) * K + -(1 / 2 : ℝ) * K = 0 by ring] using hmul

/-- Tensorization of Hellinger affinity under `n`-sample i.i.d. product laws. -/
lemma sum_sqrt_sampleProb_mul {d n : ℕ} {p q : EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ probSimplex (Fin d)) (hq : q ∈ probSimplex (Fin d)) :
    (∑ x : Fin n → Fin d, √(sampleProb p x * sampleProb q x)) =
      (∑ i : Fin d, √(p i * q i)) ^ n := by
  have hterm : ∀ x : Fin n → Fin d,
      √(sampleProb p x * sampleProb q x) = ∏ k : Fin n, √(p (x k) * q (x k)) := fun x ↦ by
    rw [sampleProb_eq_prod, sampleProb_eq_prod, ← Finset.prod_mul_distrib,
      Real.sqrt_prod _ fun k _ ↦ mul_nonneg (coord_nonneg_of_mem_probSimplex hp (x k))
        (coord_nonneg_of_mem_probSimplex hq (x k))]
  simp_rw [hterm]; exact (Fintype.sum_pow (f := fun i : Fin d ↦ √(p i * q i)) n).symm

/-- Cauchy–Schwarz inequality between Hellinger affinity and the overlap mass
`M = ∑ x, min (P x) (Q x)` of two finite probability distributions `P, Q`. -/
lemma sq_sum_sqrt_mul_le_mul_two_sub {ι : Type*} [Fintype ι] {P Q : ι → ℝ}
    (hP : IsProbDist P) (hQ : IsProbDist Q) :
    (∑ x : ι, √(P x * Q x)) ^ 2 ≤
      (∑ x : ι, min (P x) (Q x)) * (2 - ∑ x : ι, min (P x) (Q x)) := by
  have hpt : ∀ x : ι, √(P x * Q x) = √(min (P x) (Q x)) * √(max (P x) (Q x)) := fun x ↦ by
    have hmm : min (P x) (Q x) * max (P x) (Q x) = P x * Q x := by
      rcases le_total (P x) (Q x) with h | h
      · rw [min_eq_left h, max_eq_right h]
      · rw [min_eq_right h, max_eq_left h, mul_comm]
    rw [← hmm, Real.sqrt_mul (le_min (hP.nonneg x) (hQ.nonneg x))]
  simp_rw [hpt]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun x : ι ↦ √(min (P x) (Q x))) (fun x : ι ↦ √(max (P x) (Q x)))
  have hadd : (∑ x : ι, min (P x) (Q x)) + (∑ x : ι, max (P x) (Q x)) = 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun x _ ↦ min_add_max (P x) (Q x)),
      Finset.sum_add_distrib, hP.sum_eq_one, hQ.sum_eq_one]; norm_num
  rw [Finset.sum_congr rfl (fun x _ ↦ Real.sq_sqrt (le_min (hP.nonneg x) (hQ.nonneg x))),
    Finset.sum_congr rfl (fun x _ ↦ Real.sq_sqrt (le_trans (hP.nonneg x) (le_max_left _ _))),
    show (∑ x : ι, max (P x) (Q x)) = 2 - ∑ x : ι, min (P x) (Q x) by linarith] at hcs
  exact hcs

/-- Bretagnolle–Huber overlap bound for `n`-sample product laws. -/
lemma half_exp_neg_mul_discreteKLDiv_le_sum_min_sampleProb {d n : ℕ}
    {p q : EuclideanSpace ℝ (Fin d)} (hp : p ∈ probSimplex (Fin d))
    (hq : q ∈ probSimplex (Fin d)) (hp_pos : ∀ i, 0 < p i) (hq_pos : ∀ i, 0 < q i)
    {B : ℝ} (hkl : discreteKLDiv p.ofLp q.ofLp ≤ B) :
    (1 / 2 : ℝ) * Real.exp (-(n : ℝ) * B) ≤
      ∑ x : Fin n → Fin d, min (sampleProb p x) (sampleProb q x) := by
  have hP := isProbDist_sampleProb (n := n) hp; have hQ := isProbDist_sampleProb (n := n) hq
  have hM : 0 ≤ ∑ x : Fin n → Fin d, min (sampleProb p x) (sampleProb q x) :=
    Finset.sum_nonneg fun x _ ↦ le_min (hP.nonneg x) (hQ.nonneg x)
  have hle_two : (∑ x : Fin n → Fin d, √(sampleProb p x * sampleProb q x)) ^ 2 ≤
      2 * ∑ x : Fin n → Fin d, min (sampleProb p x) (sampleProb q x) := by
    nlinarith [sq_sum_sqrt_mul_le_mul_two_sub hP hQ]
  have hpow : (Real.exp (-(1 / 2 : ℝ) * B)) ^ n ≤ (∑ i : Fin d, √(p i * q i)) ^ n :=
    pow_le_pow_left₀ (Real.exp_nonneg _) ((Real.exp_le_exp.mpr (by linarith)).trans
      (exp_neg_half_discreteKLDiv_le_sum_sqrt_mul hp hp_pos hq_pos)) n
  rw [← sum_sqrt_sampleProb_mul hp hq] at hpow
  have hsq := pow_le_pow_left₀ (pow_nonneg (Real.exp_nonneg _) n) hpow 2
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul,
    show (2 : ℕ) * ((n : ℝ) * (-(1 / 2 : ℝ) * B)) = -(n : ℝ) * B by ring] at hsq
  linarith

/-- Assouad's hypercube lower bound on worst-case squared $\ell_2$-risk for a family
`θ : (Fin l → Bool) → EuclideanSpace ℝ (Fin d)` inside `S ⊆ probSimplex (Fin d)`. -/
theorem worstCaseL2Risk_ge_assouad {d n l : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : S ⊆ probSimplex (Fin d)) (θ : (Fin l → Bool) → EuclideanSpace ℝ (Fin d))
    (hθ_mem : ∀ v, θ v ∈ S) (hθ_pos : ∀ v i, 0 < θ v i)
    (Lcoord : Fin l → Bool → EuclideanSpace ℝ (Fin d) → ℝ)
    (hL_decomp : ∀ v a, ∑ r : Fin l, Lcoord r (v r) a ≤ dist (θ v) a ^ 2)
    (hL_nonneg : ∀ r b a, 0 ≤ Lcoord r b a)
    {lam B : ℝ} (hL_sep : ∀ r a, lam ≤ Lcoord r false a + Lcoord r true a)
    (hkl : ∀ v (r : Fin l), discreteKLDiv (θ v).ofLp (θ (hypercubeFlip v r)).ofLp ≤ B)
    (πhat : (Fin n → Fin d) → EuclideanSpace ℝ (Fin d)) :
    ((l : ℝ) * lam / 4) * Real.exp (-(n : ℝ) * B) ≤ worstCaseL2Risk (n := n) S πhat := by
  have hθ_prob : ∀ v, θ v ∈ probSimplex (Fin d) := fun v ↦ hS (hθ_mem v)
  let f : Fin l → (Fin l → Bool) → ℝ :=
    fun r v ↦ ∑ x : Fin n → Fin d, sampleProb (θ v) x * Lcoord r (v r) (πhat x)
  have hpair : ∀ (r : Fin l) (v : Fin l → Bool),
      ((1 / 2 : ℝ) * Real.exp (-(n : ℝ) * B)) * max lam 0 ≤ f r v + f r (hypercubeFlip v r) := by
    intro r v
    have hbh := half_exp_neg_mul_discreteKLDiv_le_sum_min_sampleProb (n := n)
      (hθ_prob v) (hθ_prob (hypercubeFlip v r)) (hθ_pos v) (hθ_pos (hypercubeFlip v r)) (hkl v r)
    refine (mul_le_mul_of_nonneg_right hbh (le_max_right lam 0)).trans ?_
    dsimp [f]; rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ ↦ ?_; rw [hypercubeFlip_self]
    have hsep_x : max lam 0 ≤ Lcoord r (v r) (πhat x) + Lcoord r (!v r) (πhat x) :=
      max_le (by cases v r <;> [simpa using hL_sep r (πhat x);
        (rw [add_comm]; simpa using hL_sep r (πhat x))])
        (add_nonneg (hL_nonneg r (v r) (πhat x)) (hL_nonneg r (!v r) (πhat x)))
    have h1 := mul_le_mul_of_nonneg_left hsep_x
      (le_min (sampleProb_nonneg (hθ_prob v) x) (sampleProb_nonneg (hθ_prob (hypercubeFlip v r)) x))
    rw [mul_add] at h1
    exact h1.trans (add_le_add
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (hL_nonneg r (v r) (πhat x)))
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (hL_nonneg r (!v r) (πhat x))))
  have hcoord : ∀ r : Fin l,
      (2 : ℝ) ^ l * ((max lam 0 / 4) * Real.exp (-(n : ℝ) * B)) ≤ ∑ v : Fin l → Bool, f r v := by
    intro r
    have hflip : (∑ v : Fin l → Bool, f r (hypercubeFlip v r)) = ∑ v : Fin l → Bool, f r v :=
      Equiv.sum_comp (hypercubeFlipEquiv r) (f r)
    have hsum_pair := Finset.sum_le_sum fun v (_ : v ∈ (Finset.univ : Finset (Fin l → Bool))) ↦
      hpair r v
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
      Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
      Finset.sum_add_distrib, hflip] at hsum_pair; linarith
  have h1 : (∑ r : Fin l, ∑ v : Fin l → Bool, f r v) ≤
      ∑ v : Fin l → Bool, estimatorL2Risk (n := n) (θ v) πhat := by
    rw [Finset.sum_comm]; refine Finset.sum_le_sum fun v _ ↦ ?_
    dsimp [f]; rw [Finset.sum_comm, estimatorL2Risk_def, iidExpect_def]
    refine Finset.sum_le_sum fun x _ ↦ ?_; rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hL_decomp v (πhat x)) (sampleProb_nonneg (hθ_prob v) x)
  have h2 := Finset.sum_le_sum fun r (_ : r ∈ (Finset.univ : Finset (Fin l))) ↦ hcoord r
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  have hsum_wc := Finset.sum_le_sum fun v (_ : v ∈ (Finset.univ : Finset (Fin l → Bool))) ↦
    estimatorL2Risk_le_worstCaseL2Risk hS (hθ_mem v) πhat
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
    Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hsum_wc
  have hmax_le : ((l : ℝ) * max lam 0 / 4) * Real.exp (-(n : ℝ) * B) ≤
      worstCaseL2Risk (n := n) S πhat := by
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 ^ l)
    rw [show (2 : ℝ) ^ l * (((l : ℝ) * max lam 0 / 4) * Real.exp (-(n : ℝ) * B)) =
      (l : ℝ) * ((2 : ℝ) ^ l * ((max lam 0 / 4) * Real.exp (-(n : ℝ) * B))) by ring]
    exact h2.trans (h1.trans hsum_wc)
  refine (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)).trans hmax_le
  have := mul_le_mul_of_nonneg_left (le_max_left lam 0) (Nat.cast_nonneg l); linarith

/-- Assouad's Lemma lower bound on the minimax squared $\ell_2$-risk `minimaxL2Risk S`. -/
theorem minimaxL2Risk_ge_assouad {d n l : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : S ⊆ probSimplex (Fin d)) (θ : (Fin l → Bool) → EuclideanSpace ℝ (Fin d))
    (hθ_mem : ∀ v, θ v ∈ S) (hθ_pos : ∀ v i, 0 < θ v i)
    (Lcoord : Fin l → Bool → EuclideanSpace ℝ (Fin d) → ℝ)
    (hL_decomp : ∀ v a, ∑ r : Fin l, Lcoord r (v r) a ≤ dist (θ v) a ^ 2)
    (hL_nonneg : ∀ r b a, 0 ≤ Lcoord r b a)
    {lam B : ℝ} (hL_sep : ∀ r a, lam ≤ Lcoord r false a + Lcoord r true a)
    (hkl : ∀ v (r : Fin l), discreteKLDiv (θ v).ofLp (θ (hypercubeFlip v r)).ofLp ≤ B) :
    ((l : ℝ) * lam / 4) * Real.exp (-(n : ℝ) * B) ≤ minimaxL2Risk (n := n) S :=
  le_minimaxL2Risk fun πhat ↦
    worstCaseL2Risk_ge_assouad hS θ hθ_mem hθ_pos Lcoord hL_decomp hL_nonneg hL_sep hkl πhat

end AssouadLemma

/-! ### 3. Assouad Perturbation Family around the Barycenter and Uniform Lower Bound -/

section UniformLowerBound

/-- Hypercube perturbation family around `simplexBarycenter (Fin d)`: for `v : Fin l → Bool`,
block `r = i / 2 < l` has coordinates `d⁻¹ + τ * boolSign (v r)` at `2 * r` and
`d⁻¹ - τ * boolSign (v r)` at `2 * r + 1`. -/
noncomputable def uniformAssouadFamily {l d : ℕ} (τ : ℝ) (v : Fin l → Bool) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦
    (d : ℝ)⁻¹ + (if h : i.val / 2 < l then
      (if i.val % 2 = 0 then 1 else -1) * τ * boolSign (v ⟨i.val / 2, h⟩) else 0)
/-- Unfolding formula for `uniformAssouadFamily`. -/
lemma uniformAssouadFamily_def {l d : ℕ} (τ : ℝ) (v : Fin l → Bool) :
    uniformAssouadFamily (d := d) τ v = WithLp.toLp 2 (fun i : Fin d ↦
      (d : ℝ)⁻¹ + (if h : i.val / 2 < l then
        (if i.val % 2 = 0 then 1 else -1) * τ * boolSign (v ⟨i.val / 2, h⟩) else 0)) := by rfl
/-- Coordinate evaluation of `uniformAssouadFamily`. -/
@[simp, grind =] lemma uniformAssouadFamily_apply {l d : ℕ} (τ : ℝ) (v : Fin l → Bool)
    (i : Fin d) :
    uniformAssouadFamily τ v i =
      (d : ℝ)⁻¹ + (if h : i.val / 2 < l then
        (if i.val % 2 = 0 then 1 else -1) * τ * boolSign (v ⟨i.val / 2, h⟩) else 0) := by rfl

/-- Embedding `(r, b) ↦ 2 * r + (if b then 1 else 0)` from `Fin l × Bool` into `Fin d`
when `2 * l ≤ d`. -/
def finPairEmbedding {l d : ℕ} (hld : 2 * l ≤ d) : Fin l × Bool ↪ Fin d where
  toFun p :=
    ⟨2 * p.1.val + if p.2 then 1 else 0, by have := p.1.isLt; cases p.2 <;> dsimp <;> omega⟩
  inj' p₁ p₂ h := by
    rcases p₁ with ⟨⟨r₁, hr₁⟩, b₁⟩; rcases p₂ with ⟨⟨r₂, hr₂⟩, b₂⟩
    have hv := congrArg Fin.val h; dsimp at hv
    cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hv
    · have : r₁ = r₂ := by omega
      subst this; rfl
    · omega
    · omega
    · have : r₁ = r₂ := by omega
      subst this; rfl

@[simp]
lemma finPairEmbedding_val {l d : ℕ} (hld : 2 * l ≤ d) (p : Fin l × Bool) :
    (finPairEmbedding hld p).val = 2 * p.1.val + if p.2 then 1 else 0 := by rfl

/-- Equivalence `(r, b) ↦ 2 * r + (if b then 1 else 0)` between `Fin l × Bool` and `Fin d`
when `d = 2 * l`. -/
def finPairEquiv {l d : ℕ} (hd : d = 2 * l) : Fin l × Bool ≃ Fin d where
  toFun p := finPairEmbedding hd.ge p
  invFun i := (⟨i.val / 2, by have := i.isLt; omega⟩, decide (i.val % 2 = 1))
  left_inv p := by
    rcases p with ⟨⟨r, hr⟩, b⟩
    cases b
    · exact Prod.ext (Fin.ext (by simp)) (by simp)
    · exact Prod.ext (Fin.ext (by simp; omega)) (by simp)
  right_inv i := by
    ext; rw [finPairEmbedding_val]
    by_cases h : i.val % 2 = 1 <;> (simp [h]; omega)

/-- Value of `uniformAssouadFamily` at `finPairEmbedding hld (r, false)`. -/
lemma uniformAssouadFamily_finPairEmbedding_false {l d : ℕ} (hld : 2 * l ≤ d)
    (τ : ℝ) (v : Fin l → Bool) (r : Fin l) :
    uniformAssouadFamily τ v (finPairEmbedding hld (r, false)) =
      (d : ℝ)⁻¹ + τ * boolSign (v r) := by
  rw [uniformAssouadFamily_apply, finPairEmbedding_val]
  simp

/-- Value of `uniformAssouadFamily` at `finPairEmbedding hld (r, true)`. -/
lemma uniformAssouadFamily_finPairEmbedding_true {l d : ℕ} (hld : 2 * l ≤ d)
    (τ : ℝ) (v : Fin l → Bool) (r : Fin l) :
    uniformAssouadFamily τ v (finPairEmbedding hld (r, true)) = (d : ℝ)⁻¹ - τ * boolSign (v r) := by
  have hr : (2 * r.val + 1) / 2 < l := by omega
  have hfin : (⟨(2 * r.val + 1) / 2, hr⟩ : Fin l) = r := Fin.ext (by dsimp; omega)
  rw [uniformAssouadFamily_apply, finPairEmbedding_val]
  simp only [↓reduceIte, hr, ↓reduceDIte, show (2 * r.val + 1) % 2 = 1 by omega, one_ne_zero, hfin]
  ring

/-- Value of `uniformAssouadFamily` on unpaired coordinates `¬ i.val / 2 < l`. -/
lemma uniformAssouadFamily_of_not_div_two_lt {l d : ℕ} (τ : ℝ) (v : Fin l → Bool)
    {i : Fin d} (hi : ¬ i.val / 2 < l) : uniformAssouadFamily τ v i = (d : ℝ)⁻¹ := by
  simp [uniformAssouadFamily_apply, hi]

private lemma finPairEmbedding_mem_filter {l d : ℕ} (hld : 2 * l ≤ d) :
    Finset.univ.map (finPairEmbedding hld) = Finset.univ.filter fun i : Fin d ↦ i.val / 2 < l := by
  ext i
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, Prod.exists,
    Bool.exists_bool]
  constructor
  · rintro ⟨r, rfl | rfl⟩
    · rw [finPairEmbedding_val]; simp
    · rw [finPairEmbedding_val]; simp; omega
  · intro hi
    by_cases hpar : i.val % 2 = 0
    · refine ⟨⟨i.val / 2, hi⟩, Or.inl ?_⟩
      ext; rw [finPairEmbedding_val]; simp; omega
    · refine ⟨⟨i.val / 2, hi⟩, Or.inr ?_⟩
      ext; rw [finPairEmbedding_val]; simp; omega

/-- Splitting a sum over `Fin d` into paired coordinates `finPairEmbedding hld (r, false / true)`
plus unpaired tail coordinates `¬ i.val / 2 < l`. -/
lemma sum_fin_eq_sum_pair_add {l d : ℕ} (hld : 2 * l ≤ d) (f : Fin d → ℝ) :
    (∑ i : Fin d, f i) =
      (∑ r : Fin l, (f (finPairEmbedding hld (r, false)) +
        f (finPairEmbedding hld (r, true)))) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ ¬ i.val / 2 < l), f i := by
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin d))
    (fun i : Fin d ↦ i.val / 2 < l) f).symm
  rw [hsplit, ← finPairEmbedding_mem_filter hld, Finset.sum_map, Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Fintype.sum_bool, add_comm]

/-- For `2 * l ≤ d` with `0 < l`, the coordinates of `uniformAssouadFamily τ v` sum to `1`. -/
lemma sum_uniformAssouadFamily {l d : ℕ} (hld : 2 * l ≤ d) (hl : 0 < l) (τ : ℝ)
    (v : Fin l → Bool) : (∑ i : Fin d, uniformAssouadFamily τ v i) = 1 := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsplit : (∑ i : Fin d, uniformAssouadFamily τ v i) =
      (∑ _i : Fin d, (d : ℝ)⁻¹) +
        ∑ i : Fin d, (uniformAssouadFamily τ v i - (d : ℝ)⁻¹) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hconst : (∑ _i : Fin d, (d : ℝ)⁻¹) = 1 := by
    simp [Finset.sum_const, Fintype.card_fin, hd0]
  have hpert : (∑ i : Fin d, (uniformAssouadFamily τ v i - (d : ℝ)⁻¹)) = 0 := by
    rw [sum_fin_eq_sum_pair_add hld]
    have hp : (∑ r : Fin l,
        ((uniformAssouadFamily τ v (finPairEmbedding hld (r, false)) - (d : ℝ)⁻¹) +
          (uniformAssouadFamily τ v (finPairEmbedding hld (r, true)) - (d : ℝ)⁻¹))) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by
        rw [uniformAssouadFamily_finPairEmbedding_false, uniformAssouadFamily_finPairEmbedding_true]
        ring
    have htail : (∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ ¬ i.val / 2 < l),
        (uniformAssouadFamily τ v i - (d : ℝ)⁻¹)) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [uniformAssouadFamily_of_not_div_two_lt τ v (Finset.mem_filter.mp hi).2, sub_self]
    rw [hp, htail, add_zero]
  rw [hsplit, hconst, hpert, add_zero]

private lemma inv_sub_abs_le_uniformAssouadFamily {l d : ℕ} (τ : ℝ)
    (v : Fin l → Bool) (i : Fin d) : (d : ℝ)⁻¹ - |τ| ≤ uniformAssouadFamily τ v i := by
  rw [uniformAssouadFamily_apply]
  by_cases hi : i.val / 2 < l
  · simp only [hi, ↓reduceDIte]
    have h1 : -|τ| ≤ (if i.val % 2 = 0 then (1 : ℝ) else -1) * τ *
        boolSign (v ⟨i.val / 2, hi⟩) := by
      split_ifs <;> cases v ⟨i.val / 2, hi⟩ <;> simp only [boolSign_false, boolSign_true] <;>
        linarith [neg_abs_le τ, le_abs_self τ]
    linarith
  · simp only [hi, ↓reduceDIte]; linarith [abs_nonneg τ]

/-- For `2 * l ≤ d` (`0 < l`) and `|τ| < d⁻¹`, `uniformAssouadFamily τ v ∈ probSimplexInt`. -/
lemma uniformAssouadFamily_mem_probSimplexInt {l d : ℕ} (hld : 2 * l ≤ d) (hl : 0 < l)
    {τ : ℝ} (hτ : |τ| < (d : ℝ)⁻¹) (v : Fin l → Bool) :
    uniformAssouadFamily (d := d) τ v ∈ probSimplexInt (Fin d) :=
  have hpos : ∀ i : Fin d, 0 < uniformAssouadFamily τ v i := fun i ↦
    lt_of_lt_of_le (sub_pos.mpr hτ) (inv_sub_abs_le_uniformAssouadFamily τ v i)
  mem_probSimplexInt_iff.mpr
    ⟨mem_probSimplex_iff.mpr ⟨fun i ↦ (hpos i).le, sum_uniformAssouadFamily hld hl τ v⟩, hpos⟩

/-- For `2 * l ≤ d` (`0 < l`) and `|τ| ≤ d⁻¹`, `uniformAssouadFamily τ v ∈ probSimplex`. -/
lemma uniformAssouadFamily_mem_probSimplex {l d : ℕ} (hld : 2 * l ≤ d) (hl : 0 < l)
    {τ : ℝ} (hτ : |τ| ≤ (d : ℝ)⁻¹) (v : Fin l → Bool) :
    uniformAssouadFamily (d := d) τ v ∈ probSimplex (Fin d) :=
  mem_probSimplex_iff.mpr
    ⟨fun i ↦ (sub_nonneg.mpr hτ).trans (inv_sub_abs_le_uniformAssouadFamily τ v i),
      sum_uniformAssouadFamily hld hl τ v⟩

/-- Squared Euclidean distance from `uniformAssouadFamily τ v` to `simplexBarycenter (Fin d)` when
`2 * l ≤ d`. -/
lemma dist_sq_uniformAssouadFamily_barycenter {l d : ℕ} (hld : 2 * l ≤ d) (τ : ℝ)
    (v : Fin l → Bool) :
    dist (uniformAssouadFamily τ v) (simplexBarycenter (Fin d)) ^ 2 = (2 * (l : ℝ)) * τ ^ 2 := by
  rw [dist_sq_eq_sum_sq_sub, sum_fin_eq_sum_pair_add hld]
  have hpair : (∑ r : Fin l,
      ((uniformAssouadFamily τ v (finPairEmbedding hld (r, false)) -
          simplexBarycenter (Fin d) (finPairEmbedding hld (r, false))) ^ 2 +
        (uniformAssouadFamily τ v (finPairEmbedding hld (r, true)) -
          simplexBarycenter (Fin d) (finPairEmbedding hld (r, true))) ^ 2)) =
      (2 * (l : ℝ)) * τ ^ 2 := by
    simp only [uniformAssouadFamily_finPairEmbedding_false,
      uniformAssouadFamily_finPairEmbedding_true, simplexBarycenter_apply, Fintype.card_fin,
      add_sub_cancel_left, sub_sub_cancel_left, mul_pow, boolSign_sq, mul_one, neg_sq,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have htail : (∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ ¬ i.val / 2 < l),
      (uniformAssouadFamily τ v i - simplexBarycenter (Fin d) i) ^ 2) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [uniformAssouadFamily_of_not_div_two_lt τ v (Finset.mem_filter.mp hi).2,
        simplexBarycenter_apply, Fintype.card_fin, sub_self, sq, zero_mul]
  rw [hpair, htail, add_zero]

/-- Euclidean distance bound `dist (uniformAssouadFamily τ v) (simplexBarycenter (Fin d)) ≤ Δ`. -/
lemma dist_uniformAssouadFamily_barycenter_le {l d : ℕ} (hld : 2 * l ≤ d) (hl : 0 < l)
    {τ Δ : ℝ} (hτ₀ : 0 ≤ τ) (hτΔ : τ ≤ Δ / √(2 * (l : ℝ))) (v : Fin l → Bool) :
    dist (uniformAssouadFamily τ v) (simplexBarycenter (Fin d)) ≤ Δ := by
  have hs : 0 < √(2 * (l : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hmul : √(2 * (l : ℝ)) * τ ≤ Δ :=
    (mul_le_mul_of_nonneg_left hτΔ hs.le).trans_eq (mul_div_cancel₀ _ hs.ne')
  refine le_of_sq_le_sq ?_ ((mul_nonneg hs.le hτ₀).trans hmul)
  rw [dist_sq_uniformAssouadFamily_barycenter hld]
  simpa [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * (l : ℝ))] using
    pow_le_pow_left₀ (mul_nonneg hs.le hτ₀) hmul 2

/-- Block-`r` coordinate squared loss decomposition for `uniformAssouadFamily` when `2 * l ≤ d`. -/
noncomputable def uniformAssouadCoordLoss {l d : ℕ} (hld : 2 * l ≤ d) (τ : ℝ)
    (r : Fin l) (b : Bool) (a : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((d : ℝ)⁻¹ + τ * boolSign b - a (finPairEmbedding hld (r, false))) ^ 2 +
    ((d : ℝ)⁻¹ - τ * boolSign b - a (finPairEmbedding hld (r, true))) ^ 2

/-- Unfolding formula for `uniformAssouadCoordLoss`. -/
lemma uniformAssouadCoordLoss_def {l d : ℕ} (hld : 2 * l ≤ d) (τ : ℝ)
    (r : Fin l) (b : Bool) (a : EuclideanSpace ℝ (Fin d)) :
    uniformAssouadCoordLoss hld τ r b a =
      ((d : ℝ)⁻¹ + τ * boolSign b - a (finPairEmbedding hld (r, false))) ^ 2 +
        ((d : ℝ)⁻¹ - τ * boolSign b - a (finPairEmbedding hld (r, true))) ^ 2 := by rfl

/-- The block-`r` coordinate loss is nonnegative. -/
lemma uniformAssouadCoordLoss_nonneg {l d : ℕ} (hld : 2 * l ≤ d) (τ : ℝ)
    (r : Fin l) (b : Bool) (a : EuclideanSpace ℝ (Fin d)) :
    0 ≤ uniformAssouadCoordLoss hld τ r b a := add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Blockwise lower bound
`∑ r, uniformAssouadCoordLoss hld τ r (v r) a ≤ dist (uniformAssouadFamily τ v) a ^ 2`. -/
lemma sum_uniformAssouadCoordLoss_le_dist_sq {l d : ℕ} (hld : 2 * l ≤ d) (τ : ℝ)
    (v : Fin l → Bool) (a : EuclideanSpace ℝ (Fin d)) :
    (∑ r : Fin l, uniformAssouadCoordLoss hld τ r (v r) a) ≤
      dist (uniformAssouadFamily τ v) a ^ 2 := by
  rw [dist_sq_eq_sum_sq_sub, sum_fin_eq_sum_pair_add hld]
  refine le_add_of_le_of_nonneg (le_of_eq (Finset.sum_congr rfl fun r _ ↦ ?_))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [uniformAssouadCoordLoss_def, uniformAssouadFamily_finPairEmbedding_false,
    uniformAssouadFamily_finPairEmbedding_true]

/-- Pairwise coordinate separation for `uniformAssouadCoordLoss`. -/
lemma four_mul_sq_le_add_uniformAssouadCoordLoss {l d : ℕ} (hld : 2 * l ≤ d) (τ : ℝ)
    (r : Fin l) (a : EuclideanSpace ℝ (Fin d)) :
    4 * τ ^ 2 ≤
      uniformAssouadCoordLoss hld τ r false a + uniformAssouadCoordLoss hld τ r true a := by
  dsimp [uniformAssouadCoordLoss, boolSign]
  linarith [sq_nonneg ((d : ℝ)⁻¹ - a (finPairEmbedding hld (r, false))),
    sq_nonneg ((d : ℝ)⁻¹ - a (finPairEmbedding hld (r, true)))]

/-- Lower bound on the sum of squared distances from `uniformAssouadFamily τ v` and
`uniformAssouadFamily τ v'` to any `a` in terms of `hammingDist v v'`. -/
lemma dist_sq_add_dist_sq_uniformAssouadFamily_ge {l d : ℕ} (hld : 2 * l ≤ d) (τ : ℝ)
    (v v' : Fin l → Bool) (a : EuclideanSpace ℝ (Fin d)) :
    (hammingDist v v' : ℝ) * (4 * τ ^ 2) ≤
      dist (uniformAssouadFamily τ v) a ^ 2 + dist (uniformAssouadFamily τ v') a ^ 2 := by
  refine le_trans ?_ (add_le_add (sum_uniformAssouadCoordLoss_le_dist_sq hld τ v a)
    (sum_uniformAssouadCoordLoss_le_dist_sq hld τ v' a))
  rw [← Finset.sum_add_distrib, cast_hammingDist_eq_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  by_cases h : v r = v' r
  · simpa [h] using add_nonneg (uniformAssouadCoordLoss_nonneg hld τ r (v' r) a)
      (uniformAssouadCoordLoss_nonneg hld τ r (v' r) a)
  · simp only [ne_eq, h, not_false_eq_true, ↓reduceIte, one_mul]
    cases hvr : v r <;> cases hvr' : v' r <;> try exact absurd (hvr.trans hvr'.symm) h
    · exact four_mul_sq_le_add_uniformAssouadCoordLoss hld τ r a
    · rw [add_comm]; exact four_mul_sq_le_add_uniformAssouadCoordLoss hld τ r a

/-- For `0 ≤ x ≤ 1 / 2`, `Real.log ((1 + x) / (1 - x)) ≤ 4 * x`. -/
lemma log_one_add_div_one_sub_le {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1 / 2) :
    Real.log ((1 + x) / (1 - x)) ≤ 4 * x := by
  have h1 : 0 < 1 - x := by linarith
  refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) h1)).trans ?_
  rw [div_sub_one h1.ne', div_le_iff₀ h1]; nlinarith

private lemma two_mul_log_le_sub_inv {t : ℝ} (ht : 1 ≤ t) :
    2 * Real.log t ≤ t - t⁻¹ := by
  let f : ℝ → ℝ := fun u ↦ u - u⁻¹ - 2 * Real.log u
  have hf_cont : ContinuousOn f (Set.Ici 1) :=
    (continuousOn_id.sub (continuousOn_id.inv₀ fun u hu ↦
      ne_of_gt (lt_of_lt_of_le zero_lt_one (Set.mem_Ici.mp hu)))).sub
      (continuousOn_const.mul (Real.continuousOn_log.mono fun u hu ↦
        ne_of_gt (lt_of_lt_of_le zero_lt_one (Set.mem_Ici.mp hu))))
  have hderiv : ∀ u ∈ interior (Set.Ici (1 : ℝ)),
      HasDerivAt f (1 + u⁻¹ ^ 2 - 2 * u⁻¹) u := fun u hu ↦ by
    rw [interior_Ici] at hu
    have hu0 : u ≠ 0 := ne_of_gt (lt_trans zero_lt_one (Set.mem_Ioi.mp hu))
    have hinv := (hasDerivAt_id' u).fun_sub (hasDerivAt_inv hu0)
    have hlog := (Real.hasDerivAt_log hu0).const_mul 2
    simpa [f, sub_neg_eq_add, inv_pow] using hinv.fun_sub hlog
  have hf_diff : DifferentiableOn ℝ f (interior (Set.Ici (1 : ℝ))) := fun u hu ↦
    (hderiv u hu).differentiableAt.differentiableWithinAt
  have hf_nonneg : ∀ u ∈ interior (Set.Ici (1 : ℝ)), 0 ≤ deriv f u := fun u hu ↦ by
    rw [(hderiv u hu).deriv]
    nlinarith [sq_nonneg (1 - u⁻¹)]
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ici (1 : ℝ)) hf_cont hf_diff hf_nonneg
  have h1 := hmono (by simp : (1 : ℝ) ∈ Set.Ici (1 : ℝ)) ht ht
  have hf1 : f 1 = 0 := by simp [f]
  linarith

/-- Sharp logarithmic bound for Assouad's hypercube KL estimate: for `0 ≤ x` with
`x ^ 2 ≤ 7 / 16`, `Real.log ((1 + x) / (1 - x)) ≤ (8 / 3) * x`. -/
lemma log_one_add_div_one_sub_le_eight_thirds {x : ℝ} (hx₀ : 0 ≤ x) (hxsq : x ^ 2 ≤ 7 / 16) :
    Real.log ((1 + x) / (1 - x)) ≤ (8 / 3) * x := by
  have hx_lt : x < 1 := by nlinarith
  have h1mx_pos : 0 < 1 - x := by linarith
  have h1px_pos : 0 < 1 + x := by linarith
  let t : ℝ := √((1 + x) / (1 - x))
  have ht_ge1 : 1 ≤ t := Real.one_le_sqrt.mpr ((one_le_div h1mx_pos).mpr (by linarith))
  have ht_pos : 0 < t := by linarith
  have ht_sq : t ^ 2 = (1 + x) / (1 - x) := Real.sq_sqrt (div_nonneg h1px_pos.le h1mx_pos.le)
  have hlog : Real.log ((1 + x) / (1 - x)) ≤ t - t⁻¹ := by
    rw [← ht_sq, Real.log_pow, Nat.cast_ofNat]; exact two_mul_log_le_sub_inv ht_ge1
  have hdiff_nn : 0 ≤ t - t⁻¹ := sub_nonneg.mpr ((inv_le_one_of_one_le₀ ht_ge1).trans ht_ge1)
  have hdiff_sq : (t - t⁻¹) ^ 2 = 4 * x ^ 2 / (1 - x ^ 2) := by
    rw [sub_sq, inv_pow, ht_sq, mul_assoc 2 t t⁻¹, mul_inv_cancel₀ ht_pos.ne']
    have h1mx2 : 1 - x ^ 2 ≠ 0 := by nlinarith
    field_simp [h1mx_pos.ne', h1px_pos.ne', h1mx2]; ring
  have hdiff_le : (t - t⁻¹) ^ 2 ≤ ((8 / 3 : ℝ) * x) ^ 2 := by
    rw [hdiff_sq]
    have hden : (9 / 16 : ℝ) ≤ 1 - x ^ 2 := by linarith
    refine (div_le_div_of_nonneg_left (by positivity) (by norm_num) hden).trans (le_of_eq (by ring))
  exact hlog.trans ((abs_le_of_sq_le_sq' hdiff_le (by positivity)).2)

/-- For `2 * l ≤ d` with `0 < l`, `0 ≤ τ`, and `(d * τ) ^ 2 ≤ 7 / 16`, the discrete KL divergence
between adjacent hypercube perturbations is at most `(16 / 3) * d * τ ^ 2`. -/
lemma discreteKLDiv_uniformAssouadFamily_hypercubeFlip_le {l d : ℕ} (hld : 2 * l ≤ d)
    (hl : 0 < l) {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτd : ((d : ℝ) * τ) ^ 2 ≤ 7 / 16)
    (v : Fin l → Bool) (r : Fin l) :
    discreteKLDiv (uniformAssouadFamily (d := d) τ v).ofLp
        (uniformAssouadFamily (d := d) τ (hypercubeFlip v r)).ofLp ≤
      (16 / 3 : ℝ) * (d : ℝ) * τ ^ 2 := by
  have hdR_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hdτ_lt : (d : ℝ) * τ < 1 := by nlinarith [mul_nonneg hdR_pos.le hτ₀]
  have hτ_lt : τ < (d : ℝ)⁻¹ := by
    rw [← one_div, lt_div_iff₀ hdR_pos, mul_comm]; exact hdτ_lt
  rw [discreteKLDiv_eq_sum]
  change (∑ i : Fin d, uniformAssouadFamily τ v i *
    Real.log (uniformAssouadFamily τ v i /
      uniformAssouadFamily τ (hypercubeFlip v r) i)) ≤ (16 / 3 : ℝ) * (d : ℝ) * τ ^ 2
  rw [sum_fin_eq_sum_pair_add hld]
  have htail : (∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ ¬ i.val / 2 < l),
      uniformAssouadFamily τ v i * Real.log (uniformAssouadFamily τ v i /
        uniformAssouadFamily τ (hypercubeFlip v r) i)) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hi' := (Finset.mem_filter.mp hi).2
      rw [uniformAssouadFamily_of_not_div_two_lt τ v hi',
        uniformAssouadFamily_of_not_div_two_lt τ (hypercubeFlip v r) hi',
        div_self (inv_ne_zero hdR_pos.ne'), Real.log_one, mul_zero]
  rw [htail, add_zero, Finset.sum_eq_single r]
  · rw [uniformAssouadFamily_finPairEmbedding_false, uniformAssouadFamily_finPairEmbedding_true,
      uniformAssouadFamily_finPairEmbedding_false, uniformAssouadFamily_finPairEmbedding_true,
      hypercubeFlip_self]
    have hlog_inv : Real.log (((d : ℝ)⁻¹ - τ) / ((d : ℝ)⁻¹ + τ)) =
        -Real.log (((d : ℝ)⁻¹ + τ) / ((d : ℝ)⁻¹ - τ)) := by rw [← Real.log_inv, inv_div]
    have hratio : ((d : ℝ)⁻¹ + τ) / ((d : ℝ)⁻¹ - τ) =
        (1 + (d : ℝ) * τ) / (1 - (d : ℝ) * τ) := by have := hdR_pos.ne'; field_simp
    refine le_trans (le_of_eq ?_)
      (show 2 * τ * Real.log ((1 + (d : ℝ) * τ) / (1 - (d : ℝ) * τ)) ≤
          (16 / 3 : ℝ) * (d : ℝ) * τ ^ 2 from by
        nlinarith [mul_le_mul_of_nonneg_left
          (log_one_add_div_one_sub_le_eight_thirds (mul_nonneg hdR_pos.le hτ₀) hτd)
          (by positivity : 0 ≤ 2 * τ)])
    cases v r <;> (simp only [Bool.not_false, Bool.not_true, boolSign_false, boolSign_true,
      mul_neg, mul_one, ← sub_eq_add_neg, sub_neg_eq_add]; rw [hlog_inv, hratio]; ring)
  · intro s _ hsr
    rw [uniformAssouadFamily_finPairEmbedding_false, uniformAssouadFamily_finPairEmbedding_true,
      uniformAssouadFamily_finPairEmbedding_false, uniformAssouadFamily_finPairEmbedding_true,
      hypercubeFlip_of_ne v hsr,
      div_self (by cases v s <;> simp <;> linarith),
      div_self (by cases v s <;> simp <;> linarith), Real.log_one]; ring
  · exact fun hr ↦ absurd (Finset.mem_univ r) hr

/-- Parametric Assouad minimax lower bound around `simplexBarycenter (Fin d)` on the open
simplex for any `2 * l ≤ d`, `0 < l`. -/
theorem minimaxL2Risk_open_simplexBarycenter_ge_of_tau {l d n : ℕ}
    (hld : 2 * l ≤ d) (hl : 0 < l) {τ Δ : ℝ} (hτ₀ : 0 ≤ τ)
    (hτΔ : τ ≤ Δ / √(2 * (l : ℝ))) (hτd : ((d : ℝ) * τ) ^ 2 ≤ 7 / 16) :
    (l : ℝ) * τ ^ 2 * Real.exp (-(16 / 3 : ℝ) * (n : ℝ) * (d : ℝ) * τ ^ 2) ≤
      minimaxL2Risk (n := n)
        (probSimplexInt (Fin d) ∩ Metric.closedBall (simplexBarycenter (Fin d)) Δ) := by
  have hdR_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hdτ_lt : (d : ℝ) * τ < 1 := by nlinarith [mul_nonneg hdR_pos.le hτ₀]
  have hτ_abs : |τ| < (d : ℝ)⁻¹ := by
    rw [abs_of_nonneg hτ₀, ← one_div, lt_div_iff₀ hdR_pos, mul_comm]; exact hdτ_lt
  have hS : probSimplexInt (Fin d) ∩ Metric.closedBall (simplexBarycenter (Fin d)) Δ ⊆
      probSimplex (Fin d) :=
    fun _ h ↦ probSimplexInt_subset_probSimplex _ h.1
  have hθ_mem : ∀ v : Fin l → Bool, uniformAssouadFamily (d := d) τ v ∈
      probSimplexInt (Fin d) ∩ Metric.closedBall (simplexBarycenter (Fin d)) Δ := fun v ↦
    ⟨uniformAssouadFamily_mem_probSimplexInt hld hl hτ_abs v,
      Metric.mem_closedBall.mpr (dist_uniformAssouadFamily_barycenter_le hld hl hτ₀ hτΔ v)⟩
  rw [show (l : ℝ) * τ ^ 2 * Real.exp (-(16 / 3 : ℝ) * (n : ℝ) * (d : ℝ) * τ ^ 2) =
      ((l : ℝ) * (4 * τ ^ 2) / 4) * Real.exp (-(n : ℝ) * ((16 / 3 : ℝ) * (d : ℝ) * τ ^ 2)) by
    ring_nf]
  exact minimaxL2Risk_ge_assouad (n := n) hS (uniformAssouadFamily (d := d) τ) hθ_mem
    (fun v i ↦ coord_pos_of_mem_probSimplexInt (hθ_mem v).1 i) (uniformAssouadCoordLoss hld τ)
    (fun v a ↦ sum_uniformAssouadCoordLoss_le_dist_sq hld τ v a)
    (uniformAssouadCoordLoss_nonneg hld τ) (four_mul_sq_le_add_uniformAssouadCoordLoss hld τ)
    (discreteKLDiv_uniformAssouadFamily_hypercubeFlip_le hld hl hτ₀ hτd)

/-- Parametric Assouad minimax lower bound around `simplexBarycenter (Fin d)` on the closed
simplex for any `2 * l ≤ d`, `0 < l`. -/
theorem minimaxL2Risk_simplexBarycenter_ge_of_tau {l d n : ℕ}
    (hld : 2 * l ≤ d) (hl : 0 < l) {τ Δ : ℝ} (hτ₀ : 0 ≤ τ)
    (hτΔ : τ ≤ Δ / √(2 * (l : ℝ))) (hτd : ((d : ℝ) * τ) ^ 2 ≤ 7 / 16) :
    (l : ℝ) * τ ^ 2 * Real.exp (-(16 / 3 : ℝ) * (n : ℝ) * (d : ℝ) * τ ^ 2) ≤
      minimaxL2Risk (n := n)
        (probSimplex (Fin d) ∩ Metric.closedBall (simplexBarycenter (Fin d)) Δ) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hs : 0 < √(2 * (l : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hΔ₀ : 0 ≤ Δ := (mul_nonneg hs.le hτ₀).trans
    ((mul_le_mul_of_nonneg_left hτΔ hs.le).trans_eq (mul_div_cancel₀ _ hs.ne'))
  rw [← minimaxL2Risk_probSimplexInt_eq_probSimplex simplexBarycenter_mem_probSimplex hΔ₀]
  exact minimaxL2Risk_open_simplexBarycenter_ge_of_tau hld hl hτ₀ hτΔ hτd

/-- Uniform-center Assouad minimax lower bound (Theorem III.3, eq. (16))
on the open simplex: for all `d ≥ 2`, `n ≥ d`, and `Δ ≥ 0`,
`min (Δ ^ 2) (1 / n) * (Real.exp (-2) / 8)` bounds `minimaxL2Risk` from below. -/
theorem minimaxL2Risk_open_simplexBarycenter_ge {d n : ℕ}
    (hd : 2 ≤ d) (hnd : d ≤ n) {Δ : ℝ} (hΔ₀ : 0 ≤ Δ) :
    min (Δ ^ 2) (1 / (n : ℝ)) * (Real.exp (-2) / 8) ≤
      minimaxL2Risk (n := n)
        (probSimplexInt (Fin d) ∩ Metric.closedBall (simplexBarycenter (Fin d)) Δ) := by
  let l : ℕ := d / 2
  have hld : 2 * l ≤ d := by dsimp [l]; omega
  have hl : 0 < l := by dsimp [l]; omega
  have hd3l : d ≤ 3 * l := by dsimp [l]; omega
  have hlR_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hdR_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hnR_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hdR_le3l : (d : ℝ) ≤ 3 * (l : ℝ) := by exact_mod_cast hd3l
  have hdR_le_n : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnd
  let M : ℝ := min (Δ ^ 2) (1 / (n : ℝ))
  have hM_nn : 0 ≤ M := le_min (sq_nonneg Δ) (by positivity)
  have hnM : (n : ℝ) * M ≤ 1 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hnR_pos.le).trans_eq
      (mul_one_div_cancel hnR_pos.ne')
  have hdM : (d : ℝ) * M ≤ 1 :=
    (mul_le_mul_of_nonneg_right hdR_le_n hM_nn).trans hnM
  let τ : ℝ := √(M / (8 * (l : ℝ)))
  have hτ_sq : τ ^ 2 = M / (8 * (l : ℝ)) := Real.sq_sqrt (by positivity)
  have hτΔ : τ ≤ Δ / √(2 * (l : ℝ)) := by
    have h1 : M / (8 * (l : ℝ)) ≤ Δ ^ 2 / (2 * (l : ℝ)) :=
      (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)).trans
        (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg Δ])
    exact (Real.sqrt_le_sqrt h1).trans_eq
      (by rw [Real.sqrt_div (sq_nonneg Δ), Real.sqrt_sq hΔ₀])
  have hτd : ((d : ℝ) * τ) ^ 2 ≤ 7 / 16 := by
    rw [mul_pow, hτ_sq, show (d : ℝ) ^ 2 * (M / (8 * (l : ℝ))) =
        ((d : ℝ) / (8 * (l : ℝ))) * ((d : ℝ) * M) by ring]
    have hdl_le : (d : ℝ) / (8 * (l : ℝ)) ≤ 3 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    exact (mul_le_mul hdl_le hdM (mul_nonneg hdR_pos.le hM_nn) (by norm_num)).trans (by norm_num)
  have hexp : Real.exp (-2) ≤ Real.exp (-(16 / 3 : ℝ) * (n : ℝ) * (d : ℝ) * τ ^ 2) := by
    refine Real.exp_le_exp.mpr ?_
    rw [hτ_sq, show -(16 / 3 : ℝ) * (n : ℝ) * (d : ℝ) * (M / (8 * (l : ℝ))) =
        -((2 / 3 : ℝ) * ((d : ℝ) / (l : ℝ))) * ((n : ℝ) * M) by
      have := hlR_pos.ne'; field_simp; ring]
    have hdl_le3 : (d : ℝ) / (l : ℝ) ≤ 3 := (div_le_iff₀ hlR_pos).mpr hdR_le3l
    have h23 : (2 / 3 : ℝ) * ((d : ℝ) / (l : ℝ)) ≤ 2 := by linarith
    nlinarith [mul_nonneg hnR_pos.le hM_nn]
  have hcoeff : (l : ℝ) * τ ^ 2 = M / 8 := by
    rw [hτ_sq]; have := hlR_pos.ne'; field_simp
  calc M * (Real.exp (-2) / 8) = (M / 8) * Real.exp (-2) := by ring
    _ ≤ (l : ℝ) * τ ^ 2 * Real.exp (-(16 / 3 : ℝ) * (n : ℝ) * (d : ℝ) * τ ^ 2) := by
        rw [hcoeff]; exact mul_le_mul_of_nonneg_left hexp (by positivity)
    _ ≤ _ := minimaxL2Risk_open_simplexBarycenter_ge_of_tau hld hl (Real.sqrt_nonneg _) hτΔ hτd

/-- Uniform-center Assouad minimax lower bound (Theorem III.3, eq. (16))
on the closed simplex: for all `d ≥ 2`, `n ≥ d`, and `Δ ≥ 0`,
`min (Δ ^ 2) (1 / n) * (Real.exp (-2) / 8)` bounds `minimaxL2Risk` from below. -/
theorem minimaxL2Risk_simplexBarycenter_ge {d n : ℕ}
    (hd : 2 ≤ d) (hnd : d ≤ n) {Δ : ℝ} (hΔ₀ : 0 ≤ Δ) :
    min (Δ ^ 2) (1 / (n : ℝ)) * (Real.exp (-2) / 8) ≤
      minimaxL2Risk (n := n)
        (probSimplex (Fin d) ∩ Metric.closedBall (simplexBarycenter (Fin d)) Δ) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  rw [← minimaxL2Risk_probSimplexInt_eq_probSimplex simplexBarycenter_mem_probSimplex hΔ₀]
  exact minimaxL2Risk_open_simplexBarycenter_ge hd hnd hΔ₀

end UniformLowerBound

end Papers.arxiv_2601_08535
