module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haricharan Balasundaram, Andrew Thangaraj,
   "Distribution Estimation with Side Information", arXiv:2601.08535 (v2),
   https://arxiv.org/abs/2601.08535. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2601_08535.SqrtCoordinates
public import Papers.arxiv_2601_08535.LeCamLowerBound
public import Papers.arxiv_2601_08535.AssouadUniformBound

/-!
# Section III-A & Section VI-D: Square-Root-Coordinate Minimax Lower Bound

This module formalizes the second half of Section VI-D (lines 519–544)
and Theorem III.4 (eq. (17), lines 185–191) of Haricharan
Balasundaram and Andrew Thangaraj, *"Distribution Estimation with Side Information"*
(`arXiv:2601.08535v2`), on canonical `PaperLib` and `Mathlib` carriers
(`EuclideanSpace ℝ (Fin d)`, `Convex.probSimplex`, `Convex.probSimplexInt`,
`Convex.simplexBarycenter`, `Metric.closedBall`, `MeasureTheory.tvDist`, `sampleMeasure`,
and `minimaxL2Risk`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2601_08535.dist_sq_sqCoordPerturb_neg`,
  `Papers.arxiv_2601_08535.sum_sqrt_sqCoordPerturb_mul_ge`,
  `Papers.arxiv_2601_08535.one_sub_nat_mul_le_one_sub_pow`,
  `Papers.arxiv_2601_08535.half_tvDist_sampleMeasure_sqCoordPerturb_le`,
  `Papers.arxiv_2601_08535.one_sub_half_tvDist_sampleMeasure_sqCoordPerturb_ge`: symmetric
  square-root-coordinate separation identity and $n$-sample Hellinger/TV upper bound.
* `Papers.arxiv_2601_08535.two_point_bayes_dist_sq_le`,
  `Papers.arxiv_2601_08535.sum_sqrt_mul_sq_le_two_mul_sum_div`,
  `Papers.arxiv_2601_08535.minimaxL2Risk_ge_two_point_hellinger_sq`: sharp Hellinger-affinity
  two-point minimax squared $\ell_2$-risk lower bound.
* `Papers.arxiv_2601_08535.minimaxL2Risk_ge_gen_of_tau`,
  `Papers.arxiv_2601_08535.sq_min_of_nonneg`,
  `Papers.arxiv_2601_08535.minimaxL2Risk_ge_gen_lower_bound`,
  `Papers.arxiv_2601_08535.minimaxL2Risk_open_ge_gen_lower_bound`: literal verbatim Theorem III.4
  (eq. (17)) on closed and open local simplex balls.
* `Papers.arxiv_2601_08535.exists_counterexample_section_vid_tv_and_lecam_step`,
  `Papers.arxiv_2601_08535.exists_intendedDomain_localModel_witness`: Section VI-D counterexample
  to the intermediate TV/Le Cam proof steps and intended-domain joint non-vacuity witness.

## Source correspondence

* `main.tex`: Theorem III.4 (eq. (17), lines 185–191) and Section VI-D (lines 519–544).

## Formalization notes

* **Section VI-D intermediate steps (lines 526, 534–536, 541) vs. Theorem III.4
  (eq. (17), line 187)**:
  Theorem III.4 itself holds **verbatim** with $\min(\Delta^2 / 12, 1 / (4 n))$, proved cleanly via
  the sharp Cauchy–Schwarz / Hellinger-affinity two-point lower bound
  (`minimaxL2Risk_ge_two_point_hellinger_sq`) at $\tau = \min(\Delta/\sqrt{12}, 1/(2\sqrt{n}))$.
  However, the Section VI-D proof argument contains three discrepancies: line 526 drops the
  $1/(1+\tau^2)^2$ normalization factor from
  $\|\pi^{(g)} - \pi^{(-g)}\|^2 = \frac{16\tau^2}{(1+\tau^2)^2} g^T W g$; lines 534–536 use a
  factor-2 faulty Hellinger/TV step yielding $d_{\mathrm{TV}} \le \sqrt{n}\tau$ instead of
  $d_{\mathrm{TV}} \le 2\sqrt{n}\tau$; and line 541 substitutes
  $\tau = \min(\Delta/\sqrt{12}, 1/(2\sqrt{n}))$ into the TV Le Cam bound to write
  $2\tau^2 \frac{1-\|\pi^{(0)}\|^2}{d-1}(1 - \sqrt{n}\tau)$.
  `exists_counterexample_section_vid_tv_and_lecam_step` refutes these Section VI-D intermediate
  TV/Le Cam steps on $d = 2, \pi^{(0)} = \mathrm{Unif}[2], \Delta = 1$ (at $n = 1$ and $n = 3$),
  while `minimaxL2Risk_ge_gen_lower_bound` and `minimaxL2Risk_open_ge_gen_lower_bound` prove
  Theorem III.4 verbatim.
-/

public section

open scoped BigOperators
open Convex ProbabilityTheory MeasureTheory

namespace Papers.arxiv_2601_08535

section GeneralLowerBound

/-- Negating the perturbation direction preserves probability-simplex membership of
`sqCoordPerturb`. -/
lemma sqCoordPerturb_neg_mem_probSimplex {d : ℕ} {π₀ g : EuclideanSpace ℝ (Fin d)}
    (hπ₀ : π₀ ∈ probSimplex (Fin d)) (horth : ∑ i : Fin d, g i * sqrtCoord π₀ i = 0)
    (hg : ‖g‖ ^ 2 = 1) (τ : ℝ) : sqCoordPerturb π₀ (-g) τ ∈ probSimplex (Fin d) :=
  sqCoordPerturb_mem_probSimplex hπ₀
    (by simp only [PiLp.neg_apply, neg_mul, Finset.sum_neg_distrib, horth, neg_zero])
    (by simpa [norm_neg] using hg) τ

/-- Squared Euclidean separation between opposite square-root-coordinate perturbations
`sqCoordPerturb π₀ g τ` and `sqCoordPerturb π₀ (-g) τ`. -/
theorem dist_sq_sqCoordPerturb_neg {d : ℕ} {π₀ : EuclideanSpace ℝ (Fin d)}
    (hπ₀ : π₀ ∈ probSimplex (Fin d)) (g : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    dist (sqCoordPerturb π₀ g τ) (sqCoordPerturb π₀ (-g) τ) ^ 2 =
      (16 * τ ^ 2 / (1 + τ ^ 2) ^ 2) * diagWeightedQuad π₀ g := by
  rw [dist_sq_eq_sum_sq_sub, diagWeightedQuad_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sqCoordPerturb_apply, sqCoordPerturb_apply, PiLp.neg_apply, ← sub_div, div_pow,
    div_mul_eq_mul_div, ← sqrtCoord_apply π₀ i, ← sq_sqrtCoord hπ₀ i]
  congr 1; ring

/-- Single-sample Hellinger affinity lower bound between opposite square-root-coordinate
perturbations. -/
theorem sum_sqrt_sqCoordPerturb_mul_ge {d : ℕ} {π₀ g : EuclideanSpace ℝ (Fin d)}
    (hπ₀ : π₀ ∈ probSimplex (Fin d)) (hg : ‖g‖ ^ 2 = 1) (τ : ℝ) :
    1 - 2 * τ ^ 2 / (1 + τ ^ 2) ≤
      ∑ i : Fin d, √(sqCoordPerturb π₀ g τ i * sqCoordPerturb π₀ (-g) τ i) := by
  have hpos : 0 < 1 + τ ^ 2 := by positivity
  have hpoint : ∀ i : Fin d,
      (π₀ i - τ ^ 2 * g i ^ 2) / (1 + τ ^ 2) ≤
        √(sqCoordPerturb π₀ g τ i * sqCoordPerturb π₀ (-g) τ i) := by
    intro i
    rw [sqCoordPerturb_apply, sqCoordPerturb_apply, PiLp.neg_apply]
    have hprod :
        ((√(π₀ i) + τ * g i) ^ 2 / (1 + τ ^ 2)) *
            ((√(π₀ i) + τ * -g i) ^ 2 / (1 + τ ^ 2)) =
          ((√(π₀ i) ^ 2 - τ ^ 2 * g i ^ 2) / (1 + τ ^ 2)) ^ 2 := by
      rw [div_pow, div_mul_div_comm, sq (1 + τ ^ 2)]; congr 1; ring
    rw [hprod, Real.sqrt_sq_eq_abs, ← sqrtCoord_apply π₀ i, sq_sqrtCoord hπ₀ i]
    exact le_abs_self _
  refine (le_of_eq ?_).trans (Finset.sum_le_sum fun i _ ↦ hpoint i)
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_eq_one_of_mem_probSimplex hπ₀, ← norm_sq_eq_sum_sq g, hg]
  field_simp; ring

/-- Bernoulli's inequality `1 - m * x ≤ (1 - x) ^ m` for `x ≤ 1` and `m : ℕ`. -/
lemma one_sub_nat_mul_le_one_sub_pow {x : ℝ} (hx₁ : x ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * x ≤ (1 - x) ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      have h1 := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 - x)
      have h2 : 0 ≤ (k : ℝ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg k) (sq_nonneg x)
      linarith

/-- Total-variation upper bound `tvDist / 2 ≤ 2 * √n * τ` between `n`-sample i.i.d. laws of
opposite square-root-coordinate perturbations for `0 ≤ τ ≤ 1`. -/
theorem half_tvDist_sampleMeasure_sqCoordPerturb_le {d n : ℕ}
    {π₀ g : EuclideanSpace ℝ (Fin d)} (hπ₀ : π₀ ∈ probSimplex (Fin d))
    (horth : ∑ i : Fin d, g i * sqrtCoord π₀ i = 0) (hg : ‖g‖ ^ 2 = 1)
    {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) :
    tvDist
        (sampleMeasure (sqCoordPerturb_mem_probSimplex hπ₀ horth hg τ) n)
        (sampleMeasure (sqCoordPerturb_neg_mem_probSimplex hπ₀ horth hg τ) n) / 2 ≤
      2 * √(n : ℝ) * τ := by
  let p := sqCoordPerturb π₀ g τ
  let q := sqCoordPerturb π₀ (-g) τ
  have hp : p ∈ probSimplex (Fin d) := sqCoordPerturb_mem_probSimplex hπ₀ horth hg τ
  have hq : q ∈ probSimplex (Fin d) := sqCoordPerturb_neg_mem_probSimplex hπ₀ horth hg τ
  rw [half_tvDist_sampleMeasure_eq_one_sub_sum_min hp hq]
  have hcs := sq_sum_sqrt_mul_le_mul_two_sub (isProbDist_sampleProb (n := n) hp)
    (isProbDist_sampleProb (n := n) hq)
  set M : ℝ := ∑ x : Fin n → Fin d, min (sampleProb p x) (sampleProb q x)
  have htv_sq :
      (1 - M) ^ 2 ≤ 1 - (∑ x : Fin n → Fin d, √(sampleProb p x * sampleProb q x)) ^ 2 := by
    nlinarith
  let x : ℝ := 2 * τ ^ 2 / (1 + τ ^ 2)
  have hx₁ : x ≤ 1 := by dsimp [x]; rw [div_le_one (by positivity)]; nlinarith
  have haff := sum_sqrt_sqCoordPerturb_mul_ge hπ₀ hg τ
  have hpow : (1 - x) ^ (2 * n) ≤ (∑ i : Fin d, √(p i * q i)) ^ (2 * n) :=
    pow_le_pow_left₀ (by linarith) haff (2 * n)
  have hbern := one_sub_nat_mul_le_one_sub_pow hx₁ (2 * n)
  have hprod_sq :
      (∑ x : Fin n → Fin d, √(sampleProb p x * sampleProb q x)) ^ 2 =
        (∑ i : Fin d, √(p i * q i)) ^ (2 * n) := by
    rw [sum_sqrt_sampleProb_mul hp hq, ← pow_mul, mul_comm]
  have hsq_le : (1 - M) ^ 2 ≤ (2 * √(n : ℝ) * τ) ^ 2 := by
    have h1 : (1 - M) ^ 2 ≤ ((2 * n : ℕ) : ℝ) * x := by
      linarith [htv_sq, hpow, hbern, hprod_sq]
    refine h1.trans ?_
    dsimp [x]
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    have hle1 : 2 * (n : ℝ) * (2 * τ ^ 2 / (1 + τ ^ 2)) ≤ 2 * (n : ℝ) * (2 * τ ^ 2 / 1) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by positivity) one_pos (by linarith [sq_nonneg τ]))
        (by positivity)
    linarith
  exact (abs_le_of_sq_le_sq' hsq_le (by positivity)).2

/-- Complement total-variation lower bound `1 - 2 * √n * τ ≤ 1 - tvDist / 2` for `n`-sample
i.i.d. laws of opposite square-root-coordinate perturbations. -/
theorem one_sub_half_tvDist_sampleMeasure_sqCoordPerturb_ge {d n : ℕ}
    {π₀ g : EuclideanSpace ℝ (Fin d)} (hπ₀ : π₀ ∈ probSimplex (Fin d))
    (horth : ∑ i : Fin d, g i * sqrtCoord π₀ i = 0) (hg : ‖g‖ ^ 2 = 1)
    {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) :
    1 - 2 * √(n : ℝ) * τ ≤
      1 - tvDist
        (sampleMeasure (sqCoordPerturb_mem_probSimplex hπ₀ horth hg τ) n)
        (sampleMeasure (sqCoordPerturb_neg_mem_probSimplex hπ₀ horth hg τ) n) / 2 :=
  sub_le_sub_left (half_tvDist_sampleMeasure_sqCoordPerturb_le hπ₀ horth hg hτ₀ hτ₁) 1

/-- Parametric Le Cam two-point lower bound along opposite square-root-coordinate perturbations
for any `0 ≤ τ ≤ Δ / √12`. -/
theorem minimaxL2Risk_ge_gen_of_tau {d n : ℕ} {π₀ g : EuclideanSpace ℝ (Fin d)}
    (hπ₀ : π₀ ∈ probSimplex (Fin d)) (hg : ‖g‖ ^ 2 = 1)
    (horth : ∑ i : Fin d, g i * sqrtCoord π₀ i = 0)
    {τ Δ : ℝ} (hτ₀ : 0 ≤ τ) (hτΔ : τ ≤ Δ / √12) :
    ((16 * τ ^ 2 / (1 + τ ^ 2) ^ 2 / 4) * diagWeightedQuad π₀ g) *
        (1 - tvDist
          (sampleMeasure (sqCoordPerturb_mem_probSimplex hπ₀ horth hg τ) n)
          (sampleMeasure (sqCoordPerturb_neg_mem_probSimplex hπ₀ horth hg τ) n) / 2) ≤
      minimaxL2Risk (n := n) (probSimplex (Fin d) ∩ Metric.closedBall π₀ Δ) := by
  have hg_neg : ‖-g‖ ^ 2 = 1 := by simpa [norm_neg] using hg
  have hS : probSimplex (Fin d) ∩ Metric.closedBall π₀ Δ ⊆ probSimplex (Fin d) :=
    Set.inter_subset_left
  have hpS : sqCoordPerturb π₀ g τ ∈ probSimplex (Fin d) ∩ Metric.closedBall π₀ Δ :=
    ⟨sqCoordPerturb_mem_probSimplex hπ₀ horth hg τ,
      sqCoordPerturb_mem_closedBall hπ₀ hg hτ₀ hτΔ⟩
  have hqS : sqCoordPerturb π₀ (-g) τ ∈ probSimplex (Fin d) ∩ Metric.closedBall π₀ Δ :=
    ⟨sqCoordPerturb_neg_mem_probSimplex hπ₀ horth hg τ,
      sqCoordPerturb_mem_closedBall hπ₀ hg_neg hτ₀ hτΔ⟩
  have hlecam := minimaxL2Risk_ge_lecam_two_point (n := n) hS hpS hqS
  rw [dist_sq_sqCoordPerturb_neg hπ₀ g τ] at hlecam
  exact (le_of_eq (by ring)).trans hlecam

/-- Pointwise two-point Bayes squared-distance inequality: for `a ≥ 0`, `b ≥ 0`, and
`p, q, y ∈ EuclideanSpace ℝ (Fin d)`,
`(a * b / (a + b)) * dist p q ^ 2 ≤ a * dist p y ^ 2 + b * dist q y ^ 2`. -/
lemma two_point_bayes_dist_sq_le {d : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (p q y : EuclideanSpace ℝ (Fin d)) :
    (a * b / (a + b)) * dist p q ^ 2 ≤ a * dist p y ^ 2 + b * dist q y ^ 2 := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hab | hab
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0]
  · rw [div_mul_eq_mul_div, div_le_iff₀ hab]
    simp only [dist_sq_eq_sum_sq_sub, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    linarith [sq_nonneg (a * (p i - y i) + b * (q i - y i))]

/-- Cauchy–Schwarz inequality from Hellinger affinity to `(∑ x, P x * Q x / (P x + Q x))`:
for two finite probability distributions `P, Q`,
`(∑ x, √(P x * Q x)) ^ 2 ≤ 2 * ∑ x, P x * Q x / (P x + Q x)`. -/
lemma sum_sqrt_mul_sq_le_two_mul_sum_div {ι : Type*} [Fintype ι] {P Q : ι → ℝ}
    (hP : IsProbDist P) (hQ : IsProbDist Q) :
    (∑ x : ι, √(P x * Q x)) ^ 2 ≤ 2 * ∑ x : ι, P x * Q x / (P x + Q x) := by
  have hpt : ∀ x : ι, √(P x * Q x) = √(P x * Q x / (P x + Q x)) * √(P x + Q x) := fun x ↦ by
    rcases eq_or_lt_of_le (add_nonneg (hP.nonneg x) (hQ.nonneg x)) with h0 | hpos
    · have hPx : P x = 0 := by linarith [hP.nonneg x, hQ.nonneg x]
      have hQx : Q x = 0 := by linarith [hP.nonneg x, hQ.nonneg x]
      simp [hPx, hQx]
    · rw [← Real.sqrt_mul (div_nonneg (mul_nonneg (hP.nonneg x) (hQ.nonneg x)) hpos.le),
        div_mul_cancel₀ _ hpos.ne']
  simp_rw [hpt]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι))
    (fun x ↦ √(P x * Q x / (P x + Q x))) (fun x ↦ √(P x + Q x))
  have hsq1 : (∑ x : ι, √(P x * Q x / (P x + Q x)) ^ 2) =
      ∑ x : ι, P x * Q x / (P x + Q x) :=
    Finset.sum_congr rfl fun x _ ↦
      Real.sq_sqrt (div_nonneg (mul_nonneg (hP.nonneg x) (hQ.nonneg x))
        (add_nonneg (hP.nonneg x) (hQ.nonneg x)))
  have hsq2 : (∑ x : ι, √(P x + Q x) ^ 2) = 2 := by
    rw [Finset.sum_congr rfl fun x _ ↦ Real.sq_sqrt (add_nonneg (hP.nonneg x) (hQ.nonneg x)),
      Finset.sum_add_distrib, hP.sum_eq_one, hQ.sum_eq_one]; norm_num
  rw [hsq1, hsq2] at hcs
  linarith

/-- Sharp two-point Hellinger-affinity minimax lower bound: for any `p, q ∈ S ⊆ probSimplex`,
`(dist p q ^ 2 / 4) * (∑ i, √(p i * q i)) ^ (2 * n) ≤ minimaxL2Risk (n := n) S`. -/
theorem minimaxL2Risk_ge_two_point_hellinger_sq {d n : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : S ⊆ probSimplex (Fin d)) {p q : EuclideanSpace ℝ (Fin d)} (hpS : p ∈ S) (hqS : q ∈ S) :
    (dist p q ^ 2 / 4) * (∑ i : Fin d, √(p i * q i)) ^ (2 * n) ≤ minimaxL2Risk (n := n) S := by
  refine le_minimaxL2Risk fun πhat ↦ ?_
  have hp := hS hpS
  have hq := hS hqS
  have hP := isProbDist_sampleProb (n := n) hp
  have hQ := isProbDist_sampleProb (n := n) hq
  have hwc := add_le_add (estimatorL2Risk_le_worstCaseL2Risk hS hpS πhat)
    (estimatorL2Risk_le_worstCaseL2Risk hS hqS πhat)
  have hsum : dist p q ^ 2 *
      (∑ x : Fin n → Fin d, sampleProb p x * sampleProb q x / (sampleProb p x + sampleProb q x)) ≤
      estimatorL2Risk (n := n) p πhat + estimatorL2Risk (n := n) q πhat := by
    rw [estimatorL2Risk_def, estimatorL2Risk_def, iidExpect_def, iidExpect_def,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [mul_comm (dist p q ^ 2)]
    exact two_point_bayes_dist_sq_le (hP.nonneg x) (hQ.nonneg x) p q (πhat x)
  have hcs := sum_sqrt_mul_sq_le_two_mul_sum_div hP hQ
  have hprod : (∑ x : Fin n → Fin d, √(sampleProb p x * sampleProb q x)) ^ 2 =
      (∑ i : Fin d, √(p i * q i)) ^ (2 * n) := by
    rw [sum_sqrt_sampleProb_mul hp hq, ← pow_mul, mul_comm]
  rw [hprod] at hcs
  have hmid : (dist p q ^ 2 / 2) * (∑ i : Fin d, √(p i * q i)) ^ (2 * n) ≤
      2 * worstCaseL2Risk (n := n) S πhat := by
    have hmul := mul_le_mul_of_nonneg_left hcs (sq_nonneg (dist p q))
    nlinarith [hwc, hsum]
  linarith

/-- Squaring distributes over `min a b` for nonnegative reals `a, b`. -/
lemma sq_min_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min a b ^ 2 = min (a ^ 2) (b ^ 2) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (pow_le_pow_left₀ ha h 2)]
  · rw [min_eq_right h, min_eq_right (pow_le_pow_left₀ hb h 2)]

/-- Literal Theorem III.4 (eq. (17)) on the closed local ball around
`π₀`: for `d ≥ 2`, `n > 0`, `π₀ ∈ probSimplex (Fin d)`, and `0 ≤ Δ ≤ 1`,
`((1 - ‖π₀‖ ^ 2) / (d - 1)) * min (Δ ^ 2 / 12) (1 / (4 * n)) ≤ minimaxL2Risk`. -/
theorem minimaxL2Risk_ge_gen_lower_bound {d n : ℕ} (hd : 2 ≤ d) (hn : 0 < n)
    {π₀ : EuclideanSpace ℝ (Fin d)} (hπ₀ : π₀ ∈ probSimplex (Fin d))
    {Δ : ℝ} (hΔ₀ : 0 ≤ Δ) (hΔ₁ : Δ ≤ 1) :
    ((1 - ‖π₀‖ ^ 2) / ((d : ℝ) - 1)) * min (Δ ^ 2 / 12) (1 / (4 * (n : ℝ))) ≤
      minimaxL2Risk (n := n) (probSimplex (Fin d) ∩ Metric.closedBall π₀ Δ) := by
  obtain ⟨g, hg, horth, hgW⟩ := exists_unit_orth_diagWeightedQuad_ge hd hπ₀
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt12 : (0 : ℝ) < √12 := Real.sqrt_pos.mpr (by norm_num)
  let τ : ℝ := min (Δ / √12) (1 / (2 * √(n : ℝ)))
  have hτ₀ : 0 ≤ τ := le_min (div_nonneg hΔ₀ hsqrt12.le) (by positivity)
  have hτΔ : τ ≤ Δ / √12 := min_le_left _ _
  have hτ_le_inv12 : τ ≤ 1 / √12 := hτΔ.trans (div_le_div_of_nonneg_right hΔ₁ hsqrt12.le)
  have hu_le : τ ^ 2 ≤ 1 / 12 := by
    have hsq := pow_le_pow_left₀ hτ₀ hτ_le_inv12 2
    rwa [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at hsq
  have hu_eq : τ ^ 2 = min (Δ ^ 2 / 12) (1 / (4 * (n : ℝ))) := by
    dsimp [τ]
    rw [sq_min_of_nonneg (div_nonneg hΔ₀ hsqrt12.le) (by positivity),
      div_pow, Real.sq_sqrt (by norm_num), div_pow, one_pow, mul_pow,
      Real.sq_sqrt hn_pos.le, show (2 : ℝ) ^ 2 * (n : ℝ) = 4 * (n : ℝ) by ring]
  have hnu : (n : ℝ) * τ ^ 2 ≤ 1 / 4 := by
    have hτn : τ ^ 2 ≤ 1 / (4 * (n : ℝ)) := by rw [hu_eq]; exact min_le_right _ _
    exact (mul_le_mul_of_nonneg_left hτn hn_pos.le).trans_eq
      (by field_simp [hn_pos.ne'])
  have hg_neg : ‖-g‖ ^ 2 = 1 := by simpa [norm_neg] using hg
  have hpS : sqCoordPerturb π₀ g τ ∈ probSimplex (Fin d) ∩ Metric.closedBall π₀ Δ :=
    ⟨sqCoordPerturb_mem_probSimplex hπ₀ horth hg τ,
      sqCoordPerturb_mem_closedBall hπ₀ hg hτ₀ hτΔ⟩
  have hqS : sqCoordPerturb π₀ (-g) τ ∈ probSimplex (Fin d) ∩ Metric.closedBall π₀ Δ :=
    ⟨sqCoordPerturb_neg_mem_probSimplex hπ₀ horth hg τ,
      sqCoordPerturb_mem_closedBall hπ₀ hg_neg hτ₀ hτΔ⟩
  have htwo := minimaxL2Risk_ge_two_point_hellinger_sq (n := n) Set.inter_subset_left hpS hqS
  rw [dist_sq_sqCoordPerturb_neg hπ₀ g τ] at htwo
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd; linarith
  have hW_nonneg : 0 ≤ (1 - ‖π₀‖ ^ 2) / ((d : ℝ) - 1) :=
    div_nonneg (sub_nonneg.mpr (norm_sq_le_one_of_mem_probSimplex hπ₀)) hd1_pos.le
  have hdist_ge : ((576 / 169 : ℝ) * τ ^ 2) * ((1 - ‖π₀‖ ^ 2) / ((d : ℝ) - 1)) ≤
      (16 * τ ^ 2 / (1 + τ ^ 2) ^ 2 * diagWeightedQuad π₀ g) / 4 := by
    have hdenom : (1 + τ ^ 2) ^ 2 ≤ 169 / 144 := by nlinarith [hu_le, sq_nonneg τ]
    have h576 : (576 / 169 : ℝ) * τ ^ 2 ≤ 4 * τ ^ 2 / (1 + τ ^ 2) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg τ]
    rw [show (16 * τ ^ 2 / (1 + τ ^ 2) ^ 2 * diagWeightedQuad π₀ g) / 4 =
        (4 * τ ^ 2 / (1 + τ ^ 2) ^ 2) * diagWeightedQuad π₀ g by ring]
    exact mul_le_mul h576 hgW hW_nonneg (by positivity)
  have h1mu_pos : 0 < 1 - τ ^ 2 := by linarith
  have h1pu_pos : 0 < 1 + τ ^ 2 := by positivity
  have hexp_inv : (1 + τ ^ 2) / (1 - τ ^ 2) ≤ Real.exp (2 * τ ^ 2 / (1 - τ ^ 2)) := by
    calc (1 + τ ^ 2) / (1 - τ ^ 2) = 2 * τ ^ 2 / (1 - τ ^ 2) + 1 := by
          field_simp [h1mu_pos.ne']; ring
      _ ≤ Real.exp (2 * τ ^ 2 / (1 - τ ^ 2)) := Real.add_one_le_exp _
  have hratio_ge : Real.exp (-(2 * τ ^ 2 / (1 - τ ^ 2))) ≤ (1 - τ ^ 2) / (1 + τ ^ 2) := by
    rw [Real.exp_neg, show (1 - τ ^ 2) / (1 + τ ^ 2) = ((1 + τ ^ 2) / (1 - τ ^ 2))⁻¹ from by
      rw [inv_div]]
    exact inv_anti₀ (div_pos h1pu_pos h1mu_pos) hexp_inv
  have haff_ge : (1 - τ ^ 2) / (1 + τ ^ 2) ≤
      ∑ i : Fin d, √(sqCoordPerturb π₀ g τ i * sqCoordPerturb π₀ (-g) τ i) := by
    have h1 := sum_sqrt_sqCoordPerturb_mul_ge hπ₀ hg τ
    have heq : 1 - 2 * τ ^ 2 / (1 + τ ^ 2) = (1 - τ ^ 2) / (1 + τ ^ 2) := by
      field_simp [h1pu_pos.ne']; ring
    linarith
  have hpow_ge : (19 / 22 : ℝ) ^ 8 ≤
      (∑ i : Fin d, √(sqCoordPerturb π₀ g τ i * sqCoordPerturb π₀ (-g) τ i)) ^ (2 * n) := by
    have h19 : (19 / 22 : ℝ) ^ 8 ≤ Real.exp (-(12 / 11 : ℝ)) := by
      have hstep := Real.add_one_le_exp (-(3 / 22 : ℝ))
      norm_num at hstep
      have hpow8 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 19 / 22) hstep 8
      rwa [← Real.exp_nat_mul, show (8 : ℕ) * -(3 / 22 : ℝ) = -(12 / 11 : ℝ) by norm_num] at hpow8
    have hexp_le : Real.exp (-(12 / 11 : ℝ)) ≤
        Real.exp (((2 * n : ℕ) : ℝ) * -(2 * τ ^ 2 / (1 - τ ^ 2))) := by
      refine Real.exp_le_exp.mpr ?_
      have hden11 : (11 / 12 : ℝ) ≤ 1 - τ ^ 2 := by linarith
      have hquot : 4 * (n : ℝ) * τ ^ 2 / (1 - τ ^ 2) ≤ 12 / 11 := by
        rw [div_le_iff₀ h1mu_pos]; nlinarith
      rw [Nat.cast_mul, Nat.cast_ofNat]
      linarith [show (2 * (n : ℝ)) * -(2 * τ ^ 2 / (1 - τ ^ 2)) =
        -(4 * (n : ℝ) * τ ^ 2 / (1 - τ ^ 2)) by ring]
    have hexp_pow : Real.exp (((2 * n : ℕ) : ℝ) * -(2 * τ ^ 2 / (1 - τ ^ 2))) ≤
        ((1 - τ ^ 2) / (1 + τ ^ 2)) ^ (2 * n) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_nonneg _) hratio_ge (2 * n)
    have hpow_aff := pow_le_pow_left₀ (div_nonneg h1mu_pos.le h1pu_pos.le) haff_ge (2 * n)
    exact h19.trans (hexp_le.trans (hexp_pow.trans hpow_aff))
  have hprod_ge : ((1 - ‖π₀‖ ^ 2) / ((d : ℝ) - 1)) * τ ^ 2 ≤
      (16 * τ ^ 2 / (1 + τ ^ 2) ^ 2 * diagWeightedQuad π₀ g) / 4 *
        (∑ i : Fin d, √(sqCoordPerturb π₀ g τ i * sqCoordPerturb π₀ (-g) τ i)) ^ (2 * n) := by
    have hconst_ge1 : (1 : ℝ) ≤ (576 / 169 : ℝ) * (19 / 22 : ℝ) ^ 8 := by norm_num
    have hWu_nonneg : 0 ≤ ((1 - ‖π₀‖ ^ 2) / ((d : ℝ) - 1)) * τ ^ 2 :=
      mul_nonneg hW_nonneg (sq_nonneg τ)
    have hdist_nn : 0 ≤ (16 * τ ^ 2 / (1 + τ ^ 2) ^ 2 * diagWeightedQuad π₀ g) / 4 :=
      (mul_nonneg (by positivity) hW_nonneg).trans hdist_ge
    calc ((1 - ‖π₀‖ ^ 2) / ((d : ℝ) - 1)) * τ ^ 2
      _ ≤ ((576 / 169 : ℝ) * (19 / 22 : ℝ) ^ 8) *
            (((1 - ‖π₀‖ ^ 2) / ((d : ℝ) - 1)) * τ ^ 2) := by nlinarith
      _ = (((576 / 169 : ℝ) * τ ^ 2) * ((1 - ‖π₀‖ ^ 2) / ((d : ℝ) - 1))) * (19 / 22 : ℝ) ^ 8 := by
            ring
      _ ≤ _ := mul_le_mul hdist_ge hpow_ge (by positivity) hdist_nn
  rw [← hu_eq]
  exact hprod_ge.trans htwo

/-- Literal Theorem III.4 (eq. (17)) on the open-simplex local ball
around `π₀`: for `d ≥ 2`, `n > 0`, `π₀ ∈ probSimplex (Fin d)`, and `0 ≤ Δ ≤ 1`,
`((1 - ‖π₀‖ ^ 2) / (d - 1)) * min (Δ ^ 2 / 12) (1 / (4 * n)) ≤ minimaxL2Risk`. -/
theorem minimaxL2Risk_open_ge_gen_lower_bound {d n : ℕ} (hd : 2 ≤ d) (hn : 0 < n)
    {π₀ : EuclideanSpace ℝ (Fin d)} (hπ₀ : π₀ ∈ probSimplex (Fin d))
    {Δ : ℝ} (hΔ₀ : 0 ≤ Δ) (hΔ₁ : Δ ≤ 1) :
    ((1 - ‖π₀‖ ^ 2) / ((d : ℝ) - 1)) * min (Δ ^ 2 / 12) (1 / (4 * (n : ℝ))) ≤
      minimaxL2Risk (n := n) (probSimplexInt (Fin d) ∩ Metric.closedBall π₀ Δ) := by
  rw [minimaxL2Risk_probSimplexInt_eq_probSimplex hπ₀ hΔ₀]
  exact minimaxL2Risk_ge_gen_lower_bound hd hn hπ₀ hΔ₀ hΔ₁

private lemma sum_fin_succ_fun {n d : ℕ} (F : (Fin (n + 1) → Fin d) → ℝ) :
    (∑ x : Fin (n + 1) → Fin d, F x) =
      ∑ a : Fin d, ∑ y : Fin n → Fin d, F (Fin.cons a y) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Fin d)).sum_comp, Fintype.sum_prod_type]; rfl

/-- Counterexample on `d = 2`, `π₀ = simplexBarycenter (Fin 2)`, `Δ = 1`, and
`τ = min (Δ / √12) (1 / (2 * √3))` showing that the intermediate proof steps of Section VI-D fail:
`dist p q ^ 2` falls strictly below `16 * τ ^ 2 * ((1 - ‖π₀‖ ^ 2) / (2 - 1))`, `tvDist / 2` at
`n = 1` strictly exceeds `√1 * τ`, and the `n = 3` TV Le Cam two-point quantity falls strictly
below both `2 * τ ^ 2 * ((1 - ‖π₀‖ ^ 2) / (2 - 1)) * (1 - √3 * τ)` and
`((1 - ‖π₀‖ ^ 2) / (2 - 1)) * min (Δ ^ 2 / 12) (1 / (4 * 3))` (whereas Theorem III.4 itself holds
verbatim via `minimaxL2Risk_ge_gen_lower_bound`). -/
theorem exists_counterexample_section_vid_tv_and_lecam_step :
    let π₀ : EuclideanSpace ℝ (Fin 2) := simplexBarycenter (Fin 2)
    let g : EuclideanSpace ℝ (Fin 2) := householderOrthBasis π₀ 0
    let Δ : ℝ := 1
    let τ : ℝ := min (Δ / √12) (1 / (2 * √(3 : ℝ)))
    let p : EuclideanSpace ℝ (Fin 2) := sqCoordPerturb π₀ g τ
    let q : EuclideanSpace ℝ (Fin 2) := sqCoordPerturb π₀ (-g) τ
    π₀ ∈ probSimplexInt (Fin 2) ∧ 0 < Δ ∧ Δ ≤ 1 ∧ ‖g‖ ^ 2 = 1 ∧
      (∑ i : Fin 2, g i * sqrtCoord π₀ i = 0) ∧
      diagWeightedQuad π₀ g = (1 - ‖π₀‖ ^ 2) / ((2 : ℝ) - 1) ∧
      dist p q ^ 2 < 16 * τ ^ 2 * ((1 - ‖π₀‖ ^ 2) / ((2 : ℝ) - 1)) ∧
      (∃ (hp : p ∈ probSimplex (Fin 2)) (hq : q ∈ probSimplex (Fin 2)),
        √(1 : ℝ) * τ < tvDist (sampleMeasure hp 1) (sampleMeasure hq 1) / 2 ∧
        (dist p q ^ 2 / 4) * (1 - tvDist (sampleMeasure hp 3) (sampleMeasure hq 3) / 2) <
          2 * τ ^ 2 * ((1 - ‖π₀‖ ^ 2) / ((2 : ℝ) - 1)) * (1 - √(3 : ℝ) * τ) ∧
        (dist p q ^ 2 / 4) * (1 - tvDist (sampleMeasure hp 3) (sampleMeasure hq 3) / 2) <
          ((1 - ‖π₀‖ ^ 2) / ((2 : ℝ) - 1)) * min (Δ ^ 2 / 12) (1 / (4 * (3 : ℝ)))) := by
  intro π₀ g Δ τ p q
  have hint : π₀ ∈ probSimplexInt (Fin 2) := simplexBarycenter_mem_probSimplexInt
  have hπ₀ : π₀ ∈ probSimplex (Fin 2) := simplexBarycenter_mem_probSimplex
  have hnorm_π₀ : ‖π₀‖ ^ 2 = 1 / 2 := by
    simpa [π₀, one_div] using norm_sq_simplexBarycenter 2
  have hg : ‖g‖ ^ 2 = 1 := norm_sq_householderOrthBasis hπ₀ 0
  have horth : ∑ i : Fin 2, g i * sqrtCoord π₀ i = 0 :=
    sum_householderOrthBasis_mul_sqrtCoord hπ₀ 0
  have hgW : diagWeightedQuad π₀ g = 1 / 2 := by
    have hsum := sum_diagWeightedQuad_householderOrthBasis (by decide) hπ₀
    rw [Fin.sum_univ_one, hnorm_π₀] at hsum; linarith
  have h2sqrt3 : 2 * √(3 : ℝ) = √12 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (by norm_num)]; norm_num
  have hsqrt12_lt : √12 < 7 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hτ_eq : τ = 1 / √12 := by dsimp [τ, Δ]; rw [h2sqrt3, min_self]
  have hτ_sq : τ ^ 2 = 1 / 12 := by rw [hτ_eq, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hsqrt3_τ : √(3 : ℝ) * τ = 1 / 2 := by
    rw [hτ_eq, ← h2sqrt3]; have : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num); field_simp
  have hdist : dist p q ^ 2 = 96 / 169 := by
    dsimp [p, q]; rw [dist_sq_sqCoordPerturb_neg hπ₀ g τ, hτ_sq, hgW]; norm_num
  have hπ₀_0 : π₀ 0 = 1 / 2 := by simp [π₀, one_div]
  have hπ₀_1 : π₀ 1 = 1 / 2 := by simp [π₀, one_div]
  have hg0 : g 0 = -√(1 / 2) := by
    dsimp [g]; rw [householderOrthBasis_apply]
    change (if (0 : Fin 2) = 1 then 1 else 0) -
        √(π₀ 1) / (1 + √(π₀ 0)) * (√(π₀ 0) + if (0 : Fin 2) = 0 then 1 else 0) = -√(1 / 2)
    rw [hπ₀_0, hπ₀_1]
    have hpos : 0 < 1 + √(1 / 2 : ℝ) := by positivity
    simp only [Fin.reduceEq, ite_false, ite_true]
    field_simp [hpos.ne']; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hg1 : g 1 = √(1 / 2) := by
    dsimp [g]; rw [householderOrthBasis_apply]
    change (if (1 : Fin 2) = 1 then 1 else 0) -
        √(π₀ 1) / (1 + √(π₀ 0)) * (√(π₀ 1) + if (1 : Fin 2) = 0 then 1 else 0) = √(1 / 2)
    rw [hπ₀_0, hπ₀_1]
    have hpos : 0 < 1 + √(1 / 2 : ℝ) := by positivity
    simp only [Fin.reduceEq, ite_true, ite_false]
    field_simp [hpos.ne']; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hτ_pos : 0 < τ := by rw [hτ_eq]; positivity
  have hhalf : √(1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hp0 : p 0 = 1 / 2 - (12 / 13) * τ := by
    dsimp [p]; rw [sqCoordPerturb_apply, hπ₀_0, hg0, hτ_sq]
    linear_combination ((1 - τ) ^ 2 / (1 + 1 / 12)) * hhalf + (6 / 13 : ℝ) * hτ_sq
  have hq0 : q 0 = 1 / 2 + (12 / 13) * τ := by
    dsimp [q]; rw [sqCoordPerturb_apply, PiLp.neg_apply, hπ₀_0, hg0, hτ_sq]
    linear_combination ((1 + τ) ^ 2 / (1 + 1 / 12)) * hhalf + (6 / 13 : ℝ) * hτ_sq
  have hp1 : p 1 = 1 / 2 + (12 / 13) * τ := by
    dsimp [p]; rw [sqCoordPerturb_apply, hπ₀_1, hg1, hτ_sq]
    linear_combination ((1 + τ) ^ 2 / (1 + 1 / 12)) * hhalf + (6 / 13 : ℝ) * hτ_sq
  have hq1 : q 1 = 1 / 2 - (12 / 13) * τ := by
    dsimp [q]; rw [sqCoordPerturb_apply, PiLp.neg_apply, hπ₀_1, hg1, hτ_sq]
    linear_combination ((1 - τ) ^ 2 / (1 + 1 / 12)) * hhalf + (6 / 13 : ℝ) * hτ_sq
  have hle1 : 1 / 2 - (12 / 13) * τ ≤ 1 / 2 + (12 / 13) * τ := by linarith
  have hmin1 : (∑ x : Fin 1 → Fin 2, min (sampleProb p x) (sampleProb q x)) =
      1 - (24 / 13) * τ := by
    rw [sum_fin_succ_fun]
    simp only [Fintype.sum_unique, Fin.sum_univ_two, sampleProb_eq_prod,
      Fin.prod_univ_one, Fin.cons_zero, hp0, hq0, hp1, hq1, min_eq_left hle1, min_eq_right hle1]
    ring
  have hmin3 : (∑ x : Fin 3 → Fin 2, min (sampleProb p x) (sampleProb q x)) =
      1 - (5508 / 2197) * τ := by
    set u : ℝ := 1 / 2 - (12 / 13) * τ
    set v : ℝ := 1 / 2 + (12 / 13) * τ
    have hu : 0 ≤ u := by dsimp [u]; nlinarith [hτ_sq]
    have huv : u ≤ v := hle1
    have hm3 : u * (u * u) ≤ v * (v * v) :=
      mul_le_mul huv (mul_le_mul huv huv hu (by linarith)) (mul_nonneg hu hu) (by linarith)
    have hm21 : u * (u * v) ≤ u * (v * v) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right huv (by linarith)) hu
    simp_rw [sum_fin_succ_fun]
    simp only [Fintype.sum_unique, Fin.sum_univ_two, sampleProb_eq_prod, Fin.prod_univ_succ,
      Fin.prod_univ_zero, mul_one, Fin.cons_zero, Fin.cons_succ,
      show p 0 = u from hp0, show q 0 = v from hq0, show p 1 = v from hp1, show q 1 = u from hq1,
      mul_comm v u, mul_left_comm v u u, mul_left_comm v u v,
      min_eq_left hm3, min_eq_right hm3, min_eq_left hm21, min_eq_right hm21]
    dsimp [u, v]; linear_combination (6912 / 2197 : ℝ) * τ * hτ_sq
  have hτ_gt : (2 / 7 : ℝ) < τ := by
    rw [hτ_eq, div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hp : p ∈ probSimplex (Fin 2) := sqCoordPerturb_mem_probSimplex hπ₀ horth hg τ
  have hq : q ∈ probSimplex (Fin 2) := sqCoordPerturb_neg_mem_probSimplex hπ₀ horth hg τ
  refine ⟨hint, by norm_num, by norm_num, hg, horth, by rw [hgW, hnorm_π₀]; norm_num, ?_,
    hp, hq, ?_, ?_, ?_⟩
  · rw [hdist, hτ_sq, hnorm_π₀]; norm_num
  · rw [half_tvDist_sampleMeasure_eq_one_sub_sum_min hp hq, hmin1, Real.sqrt_one, one_mul]; linarith
  · rw [one_sub_half_tvDist_sampleMeasure_eq_sum_min hp hq, hdist, hmin3, hτ_sq, hnorm_π₀,
      hsqrt3_τ]
    linarith
  · dsimp [Δ]; rw [one_sub_half_tvDist_sampleMeasure_eq_sum_min hp hq, hdist, hmin3, hnorm_π₀]
    norm_num; linarith

/-- Joint intended-domain non-vacuity witness: on odd dimension `d = 3`, `n = 4`,
`π₀ = simplexBarycenter (Fin 3)`, and `Δ = 1 / 2`, all hypotheses of the Assouad uniform-center
bound (`minimaxL2Risk_open_simplexBarycenter_ge`) and the general square-root-coordinate minimax
lower bound (`minimaxL2Risk_ge_gen_lower_bound`) hold simultaneously and yield strictly positive
minimax squared $\ell_2$-risk on both the open and closed local balls. -/
theorem exists_intendedDomain_localModel_witness :
    let d : ℕ := 3
    let n : ℕ := 4
    let π₀ : EuclideanSpace ℝ (Fin d) := simplexBarycenter (Fin d)
    let Δ : ℝ := 1 / 2
    2 ≤ d ∧ d ≤ n ∧ 0 < n ∧
      π₀ ∈ probSimplexInt (Fin d) ∧ 0 < Δ ∧ Δ ≤ ‖π₀‖ ∧ ‖π₀‖ ^ 2 < 1 ∧
      0 < min (Δ ^ 2) (1 / (n : ℝ)) * (Real.exp (-2) / 8) ∧
      0 < ((1 - ‖π₀‖ ^ 2) / ((d : ℝ) - 1)) * min (Δ ^ 2 / 12) (1 / (4 * (n : ℝ))) ∧
      0 < minimaxL2Risk (n := n) (probSimplexInt (Fin d) ∩ Metric.closedBall π₀ Δ) ∧
      0 < minimaxL2Risk (n := n) (probSimplex (Fin d) ∩ Metric.closedBall π₀ Δ) := by
  dsimp
  have hint : simplexBarycenter (Fin 3) ∈ probSimplexInt (Fin 3) :=
    simplexBarycenter_mem_probSimplexInt
  have hsq : ‖simplexBarycenter (Fin 3)‖ ^ 2 = 1 / 3 := by
    simpa [one_div] using norm_sq_simplexBarycenter 3
  have hnorm_ge : (1 / 2 : ℝ) ≤ ‖simplexBarycenter (Fin 3)‖ := by
    have hsq_le : (1 / 2 : ℝ) ^ 2 ≤ ‖simplexBarycenter (Fin 3)‖ ^ 2 := by rw [hsq]; norm_num
    exact (le_of_sq_le_sq hsq_le (norm_nonneg _))
  have hpos_unif : 0 < min ((1 / 2 : ℝ) ^ 2) (1 / (4 : ℝ)) * (Real.exp (-2) / 8) := by
    have : min ((1 / 2 : ℝ) ^ 2) (1 / (4 : ℝ)) = 1 / 4 := by norm_num
    rw [this]; positivity
  have hpos_gen :
      0 < ((1 - ‖simplexBarycenter (Fin 3)‖ ^ 2) / ((3 : ℝ) - 1)) *
        min ((1 / 2 : ℝ) ^ 2 / 12) (1 / (4 * (4 : ℝ))) := by
    rw [hsq]; norm_num
  have hlb_open := minimaxL2Risk_open_simplexBarycenter_ge (d := 3) (n := 4) (by decide)
    (by decide) (Δ := 1 / 2) (by norm_num)
  have hlb_closed := minimaxL2Risk_simplexBarycenter_ge (d := 3) (n := 4) (by decide)
    (by decide) (Δ := 1 / 2) (by norm_num)
  refine ⟨by decide, by decide, by decide, hint, by norm_num, hnorm_ge, ?_, hpos_unif,
    hpos_gen, hpos_unif.trans_le hlb_open, hpos_unif.trans_le hlb_closed⟩
  rw [hsq]; norm_num

end GeneralLowerBound

end Papers.arxiv_2601_08535
