module

public import Papers.openai_math_332_metric_markov_cotype.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.Independence.Integration

/-!
# Geometric and Cesàro Endpoint Costs

Formalization of Section 4 (Lemma 4.1, Eqs. (4.1)–(4.4), `main.tex:375-446`) of OpenAI,
*"Metric Markov Cotype Two of `ℓ₁`"* (October 5, 2026).

## Main definitions

- `IsStationaryMarkovChain`: finite-dimensional cylinder distribution of a time-homogeneous
  stationary Markov chain on `Fin n` with initial law `π` and transition matrix `A`.
- `stepSqDisp`: the stationary `s`-step expected squared displacement
  `D(s) = ∑_{i, j} π_i (A^s)_{ij} d(x_i, x_j)²` (`main.tex:401`).

## Main results

- `stepSqDisp_geom_summable`: convergence of the geometric mixture `∑' s, p * q^s * D(s)`.
- `stepSqDisp_geom_le_cesaro`: matrix-level form of Lemma 4.1 with constant `28`
  (`main.tex:391-395`).
- `geom_endpoint_sq_dist_le_cesaro`: Lemma 4.1, Eq. (4.1) (`main.tex:385-396`) for a stationary
  Markov chain `(X_s)` and an independent geometric random variable `S`.
-/

open scoped BigOperators ENNReal
open Filter MeasureTheory ProbabilityTheory

namespace Papers.openai_math_332_metric_markov_cotype

public section

/-- A process `X : ℕ → Ω → Fin n` is a stationary Markov chain with initial probability vector `π`
and stochastic transition matrix `A` if every `X s` is measurable and all finite-dimensional
cylinder probabilities are given by `π (f 0) * ∏ r, A (f r) (f (r + 1))`. -/
def IsStationaryMarkovChain {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (π : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (X : ℕ → Ω → Fin n) : Prop :=
  IsProbVec π ∧ IsStochasticMatrix A ∧ IsStationary π A ∧
    (∀ s, Measurable (X s)) ∧
    ∀ (k : ℕ) (f : Fin (k + 1) → Fin n),
      μ {ω | ∀ r : Fin (k + 1), X r.val ω = f r} =
        ENNReal.ofReal (π (f 0) * ∏ r : Fin k, A (f r.castSucc) (f r.succ))

/-- The stationary `s`-step expected squared displacement
`D(s) = ∑_{i, j} π_i (A^s)_{ij} d(x_i, x_j)²` (`main.tex:401`). -/
@[expose]
def stepSqDisp {n : ℕ} {X : Type*} [PseudoMetricSpace X]
    (π : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → X) (s : ℕ) : ℝ :=
  ∑ i, ∑ j, π i * (A ^ s) i j * dist (x i) (x j) ^ 2

theorem stepSqDisp_eq {n : ℕ} {X : Type*} [PseudoMetricSpace X]
    (π : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → X) (s : ℕ) :
    stepSqDisp π A x s = ∑ i, ∑ j, π i * (A ^ s) i j * dist (x i) (x j) ^ 2 := by rfl

theorem stepSqDisp_nonneg {n : ℕ} {X : Type*} [PseudoMetricSpace X]
    {π : Fin n → ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hπ : IsProbVec π) (hA : IsStochasticMatrix A) (x : Fin n → X) (s : ℕ) :
    0 ≤ stepSqDisp π A x s :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (mul_nonneg (hπ.nonneg i) ((hA.pow s).nonneg i j)) (sq_nonneg _)

@[simp]
theorem stepSqDisp_zero {n : ℕ} {X : Type*} [PseudoMetricSpace X]
    (π : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → X) :
    stepSqDisp π A x 0 = 0 := by
  simp only [stepSqDisp, pow_zero, Matrix.one_apply]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hij : i = j <;> simp [hij]

private lemma stepSqDisp_le_max {n : ℕ} {X : Type*} [PseudoMetricSpace X]
    {π : Fin n → ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hπ : IsProbVec π) (hA : IsStochasticMatrix A) (x : Fin n → X) (s : ℕ) :
    stepSqDisp π A x s ≤ ∑ i, ∑ j, dist (x i) (x j) ^ 2 := by
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have h1 : π i * (A ^ s) i j ≤ 1 :=
    (mul_le_mul_of_nonneg_left ((hA.pow s).le_one i j) (hπ.nonneg i)).trans
      (by simpa using hπ.le_one i)
  nlinarith [sq_nonneg (dist (x i) (x j))]

/-- Subadditivity `√D(r + s) ≤ √D(r) + √D(s)` (Eq. (4.2), `main.tex:406-409`). -/
theorem sqrt_stepSqDisp_add_le {n : ℕ} {X : Type*} [PseudoMetricSpace X]
    {π : Fin n → ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hπ : IsProbVec π) (hA : IsStochasticMatrix A) (hstat : IsStationary π A)
    (x : Fin n → X) (r s : ℕ) :
    Real.sqrt (stepSqDisp π A x (r + s)) ≤
      Real.sqrt (stepSqDisp π A x r) + Real.sqrt (stepSqDisp π A x s) := by
  have hr_nn : 0 ≤ stepSqDisp π A x r := stepSqDisp_nonneg hπ hA x r
  have hs_nn : 0 ≤ stepSqDisp π A x s := stepSqDisp_nonneg hπ hA x s
  set w : Fin n × Fin n × Fin n → ℝ := fun t ↦
    π t.fst * (A ^ r) t.fst t.snd.fst * (A ^ s) t.snd.fst t.snd.snd
  have hw_nn : ∀ t, 0 ≤ w t := fun t ↦
    mul_nonneg (mul_nonneg (hπ.nonneg _) ((hA.pow r).nonneg _ _)) ((hA.pow s).nonneg _ _)
  set a : Fin n × Fin n × Fin n → ℝ := fun t ↦ dist (x t.fst) (x t.snd.fst)
  set b : Fin n × Fin n × Fin n → ℝ := fun t ↦ dist (x t.snd.fst) (x t.snd.snd)
  have hDr : ∑ t, w t * a t ^ 2 = stepSqDisp π A x r := by
    simp only [Fintype.sum_prod_type, w, a, stepSqDisp]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, (hA.pow s).row_sum k, mul_one]
  have hDs : ∑ t, w t * b t ^ 2 = stepSqDisp π A x s := by
    simp only [Fintype.sum_prod_type, w, b, stepSqDisp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [← Finset.sum_mul, hstat.pow r k]
  have hDrs : stepSqDisp π A x (r + s) ≤ ∑ t, w t * (a t + b t) ^ 2 := by
    simp only [stepSqDisp, pow_add, Matrix.mul_apply, Fintype.sum_prod_type, w, a, b]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
    have htri : dist (x i) (x k) ≤ dist (x i) (x j) + dist (x j) (x k) := dist_triangle _ _ _
    have hsq : dist (x i) (x k) ^ 2 ≤ (dist (x i) (x j) + dist (x j) (x k)) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg htri 2
    have hwn : 0 ≤ π i * (A ^ r) i j * (A ^ s) j k :=
      mul_nonneg (mul_nonneg (hπ.nonneg i) ((hA.pow r).nonneg i j)) ((hA.pow s).nonneg j k)
    nlinarith
  have hcs_sq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n × Fin n))
    (fun t ↦ Real.sqrt (w t) * a t) (fun t ↦ Real.sqrt (w t) * b t)
  have hcs_l : ∑ t, (Real.sqrt (w t) * a t) * (Real.sqrt (w t) * b t) = ∑ t, w t * a t * b t :=
    Finset.sum_congr rfl fun t _ ↦ by
      calc (Real.sqrt (w t) * a t) * (Real.sqrt (w t) * b t)
          = (Real.sqrt (w t) * Real.sqrt (w t)) * a t * b t := by ring
        _ = w t * a t * b t := by rw [Real.mul_self_sqrt (hw_nn t)]
  have hcs_r1 : ∑ t, (Real.sqrt (w t) * a t) ^ 2 = stepSqDisp π A x r := by
    rw [← hDr]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [mul_pow, Real.sq_sqrt (hw_nn t)]
  have hcs_r2 : ∑ t, (Real.sqrt (w t) * b t) ^ 2 = stepSqDisp π A x s := by
    rw [← hDs]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [mul_pow, Real.sq_sqrt (hw_nn t)]
  rw [hcs_l, hcs_r1, hcs_r2] at hcs_sq
  have hcs : ∑ t, w t * a t * b t ≤
      Real.sqrt (stepSqDisp π A x r) * Real.sqrt (stepSqDisp π A x s) := by
    rw [← Real.sqrt_mul hr_nn]
    exact Real.le_sqrt_of_sq_le hcs_sq
  refine Real.sqrt_le_iff.2 ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  have hexp : ∑ t, w t * (a t + b t) ^ 2 =
      stepSqDisp π A x r + 2 * ∑ t, w t * a t * b t + stepSqDisp π A x s := by
    rw [← hDr, ← hDs, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  nlinarith [Real.sq_sqrt hr_nn, Real.sq_sqrt hs_nn]

private lemma geom_tsum_one {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∑' s : ℕ, (1 - q) * q ^ s = 1 := by
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
  field_simp [sub_ne_zero.2 hq1.ne']

private lemma geom_tsum_nat_sq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun s : ℕ ↦ (1 - q) * q ^ s * (s : ℝ) ^ 2) ∧
      ∑' s : ℕ, (1 - q) * q ^ s * (s : ℝ) ^ 2 = q * (1 + q) / (1 - q) ^ 2 := by
  have hqnorm : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hq0]
  have h0 : Summable (fun s : ℕ ↦ q ^ s) := summable_geometric_of_lt_one hq0 hq1
  have h1 : Summable (fun s : ℕ ↦ (s : ℝ) * q ^ s) := by
    simpa [mul_comm] using summable_pow_mul_geometric_of_norm_lt_one 1 hqnorm
  have h2 : Summable (fun s : ℕ ↦ (s : ℝ) ^ 2 * q ^ s) :=
    summable_pow_mul_geometric_of_norm_lt_one 2 hqnorm
  have hs0 : ∑' s : ℕ, q ^ s = (1 - q)⁻¹ := tsum_geometric_of_lt_one hq0 hq1
  have hs1 : ∑' s : ℕ, (s : ℝ) * q ^ s = q / (1 - q) ^ 2 := by
    have hshift := h1.tsum_eq_zero_add
    have hsplit : ∑' s : ℕ, ((s + 1 : ℕ) : ℝ) * q ^ (s + 1) =
        q * ∑' s : ℕ, (s : ℝ) * q ^ s + q * ∑' s : ℕ, q ^ s := by
      rw [← tsum_mul_left, ← tsum_mul_left, ← (h1.mul_left q).tsum_add (h0.mul_left q)]
      exact tsum_congr fun s ↦ by push_cast; ring
    simp only [Nat.cast_zero, zero_mul, zero_add] at hshift
    have hne : 1 - q ≠ 0 := sub_ne_zero.2 hq1.ne'
    have heq : (1 - q) * ∑' s : ℕ, (s : ℝ) * q ^ s = q * (1 - q)⁻¹ := by
      rw [hsplit, hs0] at hshift
      linarith
    field_simp [hne] at heq ⊢
    linarith
  have hs2 : ∑' s : ℕ, (s : ℝ) ^ 2 * q ^ s = q * (1 + q) / (1 - q) ^ 3 := by
    have hshift := h2.tsum_eq_zero_add
    have hsplit : ∑' s : ℕ, ((s + 1 : ℕ) : ℝ) ^ 2 * q ^ (s + 1) =
        q * ∑' s : ℕ, (s : ℝ) ^ 2 * q ^ s +
          2 * q * ∑' s : ℕ, (s : ℝ) * q ^ s +
          q * ∑' s : ℕ, q ^ s := by
      rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
        ← (h2.mul_left q).tsum_add (h1.mul_left (2 * q)),
        ← ((h2.mul_left q).add (h1.mul_left (2 * q))).tsum_add (h0.mul_left q)]
      exact tsum_congr fun s ↦ by push_cast; ring
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      zero_add] at hshift
    have hne : 1 - q ≠ 0 := sub_ne_zero.2 hq1.ne'
    have heq : (1 - q) * ∑' s : ℕ, (s : ℝ) ^ 2 * q ^ s =
        2 * q * (q / (1 - q) ^ 2) + q * (1 - q)⁻¹ := by
      rw [hsplit, hs1, hs0] at hshift
      linarith
    field_simp [hne] at heq ⊢
    linarith
  refine ⟨(h2.mul_left (1 - q)).congr fun s ↦ by ring, ?_⟩
  have hre : (fun s : ℕ ↦ (1 - q) * q ^ s * (s : ℝ) ^ 2) =
      fun s : ℕ ↦ (1 - q) * ((s : ℝ) ^ 2 * q ^ s) := funext fun s ↦ by ring
  have hne : 1 - q ≠ 0 := sub_ne_zero.2 hq1.ne'
  rw [hre, tsum_mul_left, hs2]
  field_simp [hne]

/-- Summability of the geometric endpoint distance mixture. -/
theorem stepSqDisp_geom_summable {n : ℕ} {X : Type*} [PseudoMetricSpace X]
    {π : Fin n → ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hπ : IsProbVec π) (hA : IsStochasticMatrix A) (x : Fin n → X) (t : ℕ) :
    let p : ℝ := 1 / ((t : ℝ) + 1)
    let q : ℝ := 1 - p
    Summable fun s : ℕ ↦ p * q ^ s * stepSqDisp π A x s := by
  intro p q
  have ht1 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hp : 0 ≤ p := by positivity
  have hq0 : 0 ≤ q := by dsimp [q, p]; rw [sub_nonneg, div_le_one ht1]; linarith
  have hq1 : q < 1 := by dsimp [q, p]; linarith [div_pos zero_lt_one ht1]
  set M : ℝ := ∑ i, ∑ j, dist (x i) (x j) ^ 2
  refine Summable.of_nonneg_of_le
    (fun s ↦ mul_nonneg (mul_nonneg hp (pow_nonneg hq0 s)) (stepSqDisp_nonneg hπ hA x s))
    (fun s ↦ mul_le_mul_of_nonneg_left (stepSqDisp_le_max hπ hA x s)
      (mul_nonneg hp (pow_nonneg hq0 s)))
    (((summable_geometric_of_lt_one hq0 hq1).mul_left p).mul_right M)

/-- Matrix-level form of **Lemma 4.1** (Eq. (4.1), `main.tex:385-396`): the geometric endpoint cost
with `p = 1 / (t + 1)` and `q = 1 - p` is at most `28` times the Cesàro average over
`1 ≤ s ≤ t`. -/
theorem stepSqDisp_geom_le_cesaro {n t : ℕ} {X : Type*} [PseudoMetricSpace X]
    (ht : 1 ≤ t) {π : Fin n → ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hπ : IsProbVec π) (hA : IsStochasticMatrix A) (hstat : IsStationary π A)
    (x : Fin n → X) :
    let p : ℝ := 1 / ((t : ℝ) + 1)
    let q : ℝ := 1 - p
    ∑' s : ℕ, p * q ^ s * stepSqDisp π A x s ≤
      (28 / (t : ℝ)) * ∑ s ∈ Finset.Icc 1 t, stepSqDisp π A x s := by
  intro p q
  set D : ℕ → ℝ := stepSqDisp π A x
  set W : ℝ := (1 / (t : ℝ)) * ∑ s ∈ Finset.Icc 1 t, D s
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by linarith
  have hp_pos : 0 < p := div_pos zero_lt_one ht1_pos
  have hp_eq : p = 1 - q := by dsimp [q]; ring
  have hq_eq : q = (t : ℝ) / ((t : ℝ) + 1) := by dsimp [q, p]; field_simp [ht1_pos.ne']; ring
  have hq0 : 0 ≤ q := by rw [hq_eq]; positivity
  have hq1 : q < 1 := by dsimp [q]; linarith
  have hD_nn : ∀ s, 0 ≤ D s := stepSqDisp_nonneg hπ hA x
  have hD0 : D 0 = 0 := stepSqDisp_zero π A x
  have hsum_range : ∑ r ∈ Finset.range t, D r ≤ (t : ℝ) * W := by
    dsimp only [W]
    rw [← mul_assoc, mul_one_div_cancel ht_pos.ne', one_mul]
    have hsub : Finset.range t \ {0} ⊆ Finset.Icc 1 t := by
      intro r hr
      simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton, Finset.mem_Icc] at hr ⊢
      omega
    have hzero : (0 : ℕ) ∈ Finset.range t := Finset.mem_range.2 ht
    rw [← Finset.sum_sdiff (Finset.singleton_subset_iff.2 hzero), Finset.sum_singleton, hD0,
      add_zero]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ ↦ hD_nn r
  -- Eq. (4.3): D(t) ≤ 4 W
  have hDt : D t ≤ 4 * W := by
    have hpair : ∀ r ∈ Finset.Icc 1 t, D t ≤ 2 * D r + 2 * D (t - r) := by
      intro r hr
      have hrt : r ≤ t := (Finset.mem_Icc.1 hr).right
      have hsub := sqrt_stepSqDisp_add_le hπ hA hstat x r (t - r)
      rw [Nat.add_sub_of_le hrt] at hsub
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsub 2
      rw [Real.sq_sqrt (hD_nn t)] at hsq
      nlinarith [sq_nonneg (Real.sqrt (D r) - Real.sqrt (D (t - r))),
        Real.sq_sqrt (hD_nn r), Real.sq_sqrt (hD_nn (t - r))]
    have hsum := Finset.sum_le_sum hpair
    simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hrev_sum : ∑ r ∈ Finset.Icc 1 t, D (t - r) = ∑ r ∈ Finset.range t, D r := by
      refine Finset.sum_nbij (fun r ↦ t - r) ?_ ?_ ?_ fun _ _ ↦ rfl
      · intro r hr
        simp only [Finset.mem_Icc, Finset.mem_range] at hr ⊢
        omega
      · intro r₁ hr₁ r₂ hr₂ heq
        simp only [Finset.coe_Icc, Set.mem_Icc] at hr₁ hr₂
        dsimp only at heq
        omega
      · intro u hu
        simp only [Finset.coe_range, Set.mem_Iio] at hu
        exact ⟨t - u, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by dsimp only; omega⟩
    rw [hrev_sum] at hsum
    have hIcc_eq : ∑ r ∈ Finset.Icc 1 t, D r = (t : ℝ) * W := by
      dsimp only [W]; field_simp [ht_pos.ne']
    nlinarith [hIcc_eq, hsum_range]
  -- Eq. (4.4): D(j * t + r) ≤ 2 * j ^ 2 * D(t) + 2 * D(r)
  have hblocks : ∀ s : ℕ, D s ≤ 2 * ((s / t : ℕ) : ℝ) ^ 2 * D t + 2 * D (s % t) := by
    intro s
    have hind : ∀ j : ℕ, Real.sqrt (D (j * t + s % t)) ≤
        (j : ℝ) * Real.sqrt (D t) + Real.sqrt (D (s % t)) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
          have hstep := sqrt_stepSqDisp_add_le hπ hA hstat x (j * t + s % t) t
          have heq : (j + 1) * t + s % t = j * t + s % t + t := by ring
          rw [heq]
          push_cast
          linarith
    have hmod : (s / t) * t + s % t = s := by
      simpa [mul_comm] using Nat.div_add_mod s t
    have hle := hind (s / t)
    rw [hmod] at hle
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    rw [Real.sq_sqrt (hD_nn s)] at hsq
    have h1 : (((s / t : ℕ) : ℝ) * Real.sqrt (D t)) ^ 2 = ((s / t : ℕ) : ℝ) ^ 2 * D t := by
      rw [mul_pow, Real.sq_sqrt (hD_nn t)]
    nlinarith [sq_nonneg (((s / t : ℕ) : ℝ) * Real.sqrt (D t) - Real.sqrt (D (s % t))),
      Real.sq_sqrt (hD_nn (s % t)), h1]
  have hsq_geom := geom_tsum_nat_sq hq0 hq1
  rw [← hp_eq] at hsq_geom
  have hES2_le : ∑' s : ℕ, p * q ^ s * ((s / t : ℕ) : ℝ) ^ 2 ≤ 3 := by
    have hdiv_le : ∀ s : ℕ, ((s / t : ℕ) : ℝ) ^ 2 ≤ (s : ℝ) ^ 2 / (t : ℝ) ^ 2 := by
      intro s
      have h1 : ((s / t : ℕ) : ℝ) ≤ (s : ℝ) / (t : ℝ) := by
        rw [le_div_iff₀ ht_pos]
        exact_mod_cast Nat.div_mul_le_self s t
      have h2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
      rwa [div_pow] at h2
    have hbd_sum : Summable fun s : ℕ ↦ (1 / (t : ℝ) ^ 2) * (p * q ^ s * (s : ℝ) ^ 2) :=
      hsq_geom.left.mul_left _
    have hterm_le : ∀ s : ℕ, p * q ^ s * ((s / t : ℕ) : ℝ) ^ 2 ≤
        (1 / (t : ℝ) ^ 2) * (p * q ^ s * (s : ℝ) ^ 2) := fun s ↦ by
      have hwt : 0 ≤ p * q ^ s := mul_nonneg hp_pos.le (pow_nonneg hq0 s)
      have := mul_le_mul_of_nonneg_left (hdiv_le s) hwt
      linarith [show p * q ^ s * ((s : ℝ) ^ 2 / (t : ℝ) ^ 2) =
        (1 / (t : ℝ) ^ 2) * (p * q ^ s * (s : ℝ) ^ 2) by ring]
    have hsum_j : Summable fun s : ℕ ↦ p * q ^ s * ((s / t : ℕ) : ℝ) ^ 2 :=
      Summable.of_nonneg_of_le (fun s ↦ by positivity) hterm_le hbd_sum
    calc ∑' s : ℕ, p * q ^ s * ((s / t : ℕ) : ℝ) ^ 2
        ≤ ∑' s : ℕ, (1 / (t : ℝ) ^ 2) * (p * q ^ s * (s : ℝ) ^ 2) :=
          hsum_j.tsum_le_tsum hterm_le hbd_sum
      _ = (q * (1 + q) / (1 - q) ^ 2) / (t : ℝ) ^ 2 := by
          rw [tsum_mul_left, hsq_geom.right]
          ring
      _ = (2 * (t : ℝ) ^ 2 + (t : ℝ)) / (t : ℝ) ^ 2 := by
          rw [← hp_eq, hq_eq]
          dsimp only [p]
          field_simp [ht_pos.ne', ht1_pos.ne']
          ring
      _ ≤ 3 := by
          rw [div_le_iff₀ (pow_pos ht_pos 2)]
          have ht1_le : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
          nlinarith
  have hqt_le : q ^ t ≤ 1 / 2 := by
    have hq_pos : 0 < q := by rw [hq_eq]; positivity
    have hbern : (2 : ℝ) ≤ (1 + 1 / (t : ℝ)) ^ t := by
      have hgt : (-2 : ℝ) ≤ 1 / (t : ℝ) := by linarith [div_pos zero_lt_one ht_pos]
      have h := one_add_mul_le_pow hgt t
      rw [mul_one_div_cancel ht_pos.ne'] at h
      linarith
    have hinv : 1 + 1 / (t : ℝ) = q⁻¹ := by
      rw [hq_eq]
      field_simp [ht_pos.ne', ht1_pos.ne']
    rw [hinv, inv_pow] at hbern
    have hqp : 0 < q ^ t := pow_pos hq_pos t
    rw [le_inv_comm₀ zero_lt_two hqp] at hbern
    simpa [one_div] using hbern
  have hDR_sum : Summable fun s : ℕ ↦ p * q ^ s * D (s % t) := by
    set M : ℝ := ∑ r ∈ Finset.range t, D r
    refine Summable.of_nonneg_of_le (fun s ↦ mul_nonneg (by positivity) (hD_nn _))
      (fun s ↦ mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun r _ ↦ hD_nn r) (Finset.mem_range.2 (Nat.mod_lt s ht)))
        (by positivity))
      (((summable_geometric_of_lt_one hq0 hq1).mul_left p).mul_right M)
  have hDR_le : ∑' s : ℕ, p * q ^ s * D (s % t) ≤ 2 * W := by
    have hdecomp : ∀ r ∈ Finset.range t,
        ∑' j : ℕ, p * q ^ (j * t + r) * D r = (p * q ^ r / (1 - q ^ t)) * D r := by
      intro r _
      have hrew : (fun j : ℕ ↦ p * q ^ (j * t + r) * D r) =
          fun j : ℕ ↦ (p * q ^ r * D r) * (q ^ t) ^ j := funext fun j ↦ by
        rw [pow_add, pow_mul]
        ring
      rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (pow_nonneg hq0 t) (by linarith)]
      ring
    have heq_sum : ∑' s : ℕ, p * q ^ s * D (s % t) =
        ∑ r ∈ Finset.range t, ∑' j : ℕ, p * q ^ (j * t + r) * D r := by
      let e : ℕ × Fin t ≃ ℕ :=
        { toFun pr := pr.fst * t + pr.snd.val
          invFun s := (s / t, ⟨s % t, Nat.mod_lt s ht⟩)
          left_inv pr := by
            ext
            · dsimp only
              rw [Nat.mul_comm, Nat.mul_add_div ht, Nat.div_eq_of_lt pr.snd.isLt, add_zero]
            · dsimp only
              rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt pr.snd.isLt]
          right_inv s := by simpa [mul_comm] using Nat.div_add_mod s t }
      rw [← e.tsum_eq]
      have hsum_e : Summable fun pr : ℕ × Fin t ↦ p * q ^ (e pr) * D (e pr % t) :=
        hDR_sum.comp_injective e.injective
      have hcomm : ∑' (j : ℕ) (r : Fin t), p * q ^ (e (j, r)) * D (e (j, r) % t) =
          ∑' (r : Fin t) (j : ℕ), p * q ^ (e (j, r)) * D (e (j, r) % t) :=
        (Summable.tsum_comm (f := fun j r ↦ p * q ^ (e (j, r)) * D (e (j, r) % t)) hsum_e).symm
      rw [hsum_e.tsum_prod' (fun j ↦ hsum_e.comp_injective (Prod.mk_right_injective j)),
        hcomm, tsum_fintype, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun r _ ↦ tsum_congr fun j ↦ ?_
      simp [e, Nat.mod_eq_of_lt r.isLt]
    rw [heq_sum, Finset.sum_congr rfl hdecomp]
    calc ∑ r ∈ Finset.range t, (p * q ^ r / (1 - q ^ t)) * D r
        ≤ ∑ r ∈ Finset.range t, (2 / (t : ℝ)) * D r := by
          refine Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right ?_ (hD_nn r)
          have hnum : p * q ^ r ≤ p := mul_le_of_le_one_right hp_pos.le (pow_le_one₀ hq0 hq1.le)
          have hden : (1 : ℝ) / 2 ≤ 1 - q ^ t := by linarith
          have h1 : p * q ^ r / (1 - q ^ t) ≤ p / (1 / 2) :=
            div_le_div₀ hp_pos.le hnum (by norm_num) hden
          have h2 : p / (1 / 2) = 2 / ((t : ℝ) + 1) := by dsimp [p]; ring
          have h3 : 2 / ((t : ℝ) + 1) ≤ 2 / (t : ℝ) :=
            div_le_div_of_nonneg_left zero_le_two ht_pos (by linarith)
          linarith
      _ = (2 / (t : ℝ)) * ∑ r ∈ Finset.range t, D r := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 / (t : ℝ)) * ((t : ℝ) * W) := mul_le_mul_of_nonneg_left hsum_range (by positivity)
      _ = 2 * W := by field_simp [ht_pos.ne']
  have hsum_j : Summable fun s : ℕ ↦ p * q ^ s * ((s / t : ℕ) : ℝ) ^ 2 := by
    refine Summable.of_nonneg_of_le (fun s ↦ by positivity) (fun s ↦ ?_)
      (hsq_geom.left.mul_left (1 / (t : ℝ) ^ 2))
    have h1 : ((s / t : ℕ) : ℝ) ≤ (s : ℝ) / (t : ℝ) :=
      (le_div_iff₀ ht_pos).2 (by exact_mod_cast Nat.div_mul_le_self s t)
    have h2 : ((s / t : ℕ) : ℝ) ^ 2 ≤ (s : ℝ) ^ 2 / (t : ℝ) ^ 2 := by
      simpa [div_pow] using pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
    have := mul_le_mul_of_nonneg_left h2 (mul_nonneg hp_pos.le (pow_nonneg hq0 s))
    linarith [show p * q ^ s * ((s : ℝ) ^ 2 / (t : ℝ) ^ 2) =
      (1 / (t : ℝ) ^ 2) * (p * q ^ s * (s : ℝ) ^ 2) by ring]
  have hRHS_sum : Summable fun s : ℕ ↦
      (2 * D t) * (p * q ^ s * ((s / t : ℕ) : ℝ) ^ 2) + 2 * (p * q ^ s * D (s % t)) :=
    (hsum_j.mul_left (2 * D t)).add (hDR_sum.mul_left 2)
  have hpt : ∀ s : ℕ, p * q ^ s * D s ≤
      (2 * D t) * (p * q ^ s * ((s / t : ℕ) : ℝ) ^ 2) + 2 * (p * q ^ s * D (s % t)) := fun s ↦ by
    have := mul_le_mul_of_nonneg_left (hblocks s) (mul_nonneg hp_pos.le (pow_nonneg hq0 s))
    linarith
  have hmain := (stepSqDisp_geom_summable hπ hA x t).tsum_le_tsum hpt hRHS_sum
  rw [(hsum_j.mul_left (2 * D t)).tsum_add (hDR_sum.mul_left 2), tsum_mul_left, tsum_mul_left]
    at hmain
  have hW_nn : 0 ≤ W := mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ ↦ hD_nn s)
  have h28 : (28 / (t : ℝ)) * ∑ s ∈ Finset.Icc 1 t, D s = 28 * W := by dsimp [W]; ring
  rw [h28]
  nlinarith [hD_nn t]

private lemma stationaryMarkovChain_marginal_pair {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {π : Fin n → ℝ} {A : Matrix (Fin n) (Fin n) ℝ} {X : ℕ → Ω → Fin n}
    (hX : IsStationaryMarkovChain μ π A X) (s : ℕ) (i j : Fin n) :
    μ {ω | X 0 ω = i ∧ X s ω = j} = ENNReal.ofReal (π i * (A ^ s) i j) := by
  obtain ⟨hπ, hA, _, hmeas, hcyl⟩ := hX
  let S : Finset (Fin (s + 1) → Fin n) :=
    Finset.univ.filter fun f ↦ f 0 = i ∧ f (Fin.last s) = j
  have hset : {ω | X 0 ω = i ∧ X s ω = j} =
      ⋃ f ∈ S, {ω | ∀ r : Fin (s + 1), X r.val ω = f r} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h0, hs⟩
      exact ⟨fun r ↦ X r.val ω, ⟨h0, hs⟩, fun _ ↦ rfl⟩
    · rintro ⟨f, ⟨h0, hs⟩, hf⟩
      exact ⟨(hf 0).trans h0, (hf (Fin.last s)).trans hs⟩
  have hdisj : Set.PairwiseDisjoint (S : Set (Fin (s + 1) → Fin n))
      fun f ↦ {ω | ∀ r : Fin (s + 1), X r.val ω = f r} := by
    intro f _ g _ hfg
    rw [Function.onFun, Set.disjoint_left]
    intro ω hf hg
    exact hfg (funext fun r ↦ (hf r).symm.trans (hg r))
  have hms : ∀ f : Fin (s + 1) → Fin n,
      MeasurableSet {ω | ∀ r : Fin (s + 1), X r.val ω = f r} := fun f ↦ by
    have : {ω | ∀ r : Fin (s + 1), X r.val ω = f r} = ⋂ r : Fin (s + 1), X r.val ⁻¹' {f r} := by
      ext ω; simp
    rw [this]
    exact MeasurableSet.iInter fun r ↦ hmeas r.val (MeasurableSet.singleton (f r))
  rw [hset, measure_biUnion_finset hdisj fun f _ ↦ hms f]
  have hterm : ∀ f ∈ S, μ {ω | ∀ r : Fin (s + 1), X r.val ω = f r} =
      ENNReal.ofReal (π (f 0) * ∏ r : Fin s, A (f r.castSucc) (f r.succ)) :=
    fun f _ ↦ hcyl s f
  rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg]
  · congr 1
    clear hset hdisj hms hterm hcyl hmeas
    induction s generalizing j with
    | zero =>
        simp only [pow_zero, Matrix.one_apply, Finset.univ_eq_empty, Finset.prod_empty, mul_one, S]
        by_cases hij : i = j
        · subst hij
          have hcard : Finset.univ.filter (fun f : Fin 1 → Fin n ↦ f 0 = i) =
              {fun _ ↦ i} := by ext f; simp [funext_iff, Fin.forall_fin_one]
          simp [hcard]
        · have hempty : Finset.univ.filter (fun f : Fin 1 → Fin n ↦ f 0 = i ∧ f 0 = j) = ∅ := by
            ext f
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            rintro ⟨h1, h2⟩
            exact hij (h1.symm.trans h2)
          simp only [hij, ↓reduceIte, mul_zero]
          simpa using congrArg (fun s : Finset (Fin 1 → Fin n) ↦ ∑ f ∈ s, π (f 0)) hempty
    | succ s ih =>
        rw [pow_succ, Matrix.mul_apply, Finset.mul_sum]
        have hstep : ∀ k : Fin n, π i * ((A ^ s) i k * A k j) =
            (∑ g ∈ Finset.univ.filter (fun g : Fin (s + 1) → Fin n ↦ g 0 = i ∧ g (Fin.last s) = k),
              π (g 0) * ∏ r : Fin s, A (g r.castSucc) (g r.succ)) * A k j := by
          intro k
          rw [← mul_assoc, ← ih k]
        simp_rw [hstep, Finset.sum_mul]
        rw [Finset.sum_sigma']
        refine Finset.sum_nbij
          (fun f : Fin (s + 2) → Fin n ↦
            (⟨f (Fin.last s).castSucc, fun r ↦ f r.castSucc⟩ : Σ _ : Fin n, Fin (s + 1) → Fin n))
          ?_ ?_ ?_ ?_
        · intro f hf
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hf
          simp [hf.left]
        · intro f₁ hf₁ f₂ hf₂ heq
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, S] at hf₁ hf₂
          have hhead : (fun r : Fin (s + 1) ↦ f₁ r.castSucc) = fun r ↦ f₂ r.castSucc :=
            eq_of_heq (Sigma.ext_iff.1 heq).right
          funext r
          refine Fin.lastCases ?_ (fun q ↦ congrFun hhead q) r
          exact hf₁.right.trans hf₂.right.symm
        · intro p hp
          simp only [Finset.coe_sigma, Finset.coe_univ, Finset.coe_filter, Finset.mem_univ,
            true_and, Set.mem_sigma_iff, Set.mem_ofPred_eq] at hp
          refine ⟨Fin.snoc p.snd j, ?_, ?_⟩
          · dsimp only [S]
            rw [Finset.mem_coe, Finset.mem_filter]
            exact ⟨Finset.mem_univ _, by simp [hp.right.left], by simp⟩
          · refine Sigma.ext ?_ ?_
            · simp [Fin.snoc_castSucc, hp.right]
            · refine heq_of_eq (funext fun r ↦ ?_)
              simp [Fin.snoc_castSucc]
        · intro f hf
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hf
          rw [Fin.prod_univ_castSucc]
          simp [hf.right, mul_assoc]
  · intro f _
    exact mul_nonneg (hπ.nonneg _) (Finset.prod_nonneg fun r _ ↦ hA.nonneg _ _)

private lemma integral_sq_dist_stationaryMarkov {n : ℕ} {X : Type*} [PseudoMetricSpace X]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {π : Fin n → ℝ} {A : Matrix (Fin n) (Fin n) ℝ} {Y : ℕ → Ω → Fin n}
    (hY : IsStationaryMarkovChain μ π A Y) (x : Fin n → X) (s : ℕ) :
    ∫ ω, dist (x (Y s ω)) (x (Y 0 ω)) ^ 2 ∂μ = stepSqDisp π A x s := by
  let p : Ω → Fin n × Fin n := fun ω ↦ (Y 0 ω, Y s ω)
  have hp_meas : Measurable p := (hY.right.right.right.left 0).prodMk (hY.right.right.right.left s)
  let g : Fin n × Fin n → ℝ := fun ab ↦ dist (x ab.snd) (x ab.fst) ^ 2
  have hchg : ∫ ω, g (p ω) ∂μ = ∫ ab, g ab ∂(μ.map p) :=
    (integral_map hp_meas.aemeasurable (Measurable.of_discrete.aestronglyMeasurable)).symm
  change ∫ ω, g (p ω) ∂μ = _
  rw [hchg, integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [measureReal_def, Measure.map_apply hp_meas (MeasurableSet.singleton (i, j))]
  have hpre : p ⁻¹' {(i, j)} = {ω | Y 0 ω = i ∧ Y s ω = j} := by ext ω; simp [p, Prod.ext_iff]
  rw [hpre, stationaryMarkovChain_marginal_pair hY s i j,
    ENNReal.toReal_ofReal (mul_nonneg (hY.left.nonneg i) ((hY.right.left.pow s).nonneg i j)),
    smul_eq_mul]
  simp [g, dist_comm]

/-- **Lemma 4.1** (Eq. (4.1), `main.tex:385-396`): Let `(Y_s)_{s ≥ 0}` be a stationary Markov chain
on `Fin n` and let `x : Fin n → X` take values in a pseudometric space. For `t ≥ 1`,
`p = 1 / (t + 1)`, `q = 1 - p`, and `S : Ω → ℕ` independent of the chain with
`μ {S = s} = p * q^s`, `dist (x (Y (S ω) ω)) (x (Y 0 ω)) ^ 2` is integrable and satisfies
`𝔼 d(x_{Y_S}, x_{Y_0})² ≤ (28 / t) * ∑_{s=1}^t 𝔼 d(x_{Y_s}, x_{Y_0})²`. -/
theorem geom_endpoint_sq_dist_le_cesaro {n t : ℕ} {X : Type*} [PseudoMetricSpace X]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ht : 1 ≤ t) {π : Fin n → ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    {Y : ℕ → Ω → Fin n} (hY : IsStationaryMarkovChain μ π A Y)
    {S : Ω → ℕ} (hSMeas : Measurable S)
    (hIndep : IndepFun S (fun ω s ↦ Y s ω) μ)
    (hGeom : ∀ s : ℕ, μ {ω | S ω = s} =
      ENNReal.ofReal ((1 / ((t : ℝ) + 1)) * (1 - 1 / ((t : ℝ) + 1)) ^ s))
    (x : Fin n → X) :
    Integrable (fun ω ↦ dist (x (Y (S ω) ω)) (x (Y 0 ω)) ^ 2) μ ∧
      ∫ ω, dist (x (Y (S ω) ω)) (x (Y 0 ω)) ^ 2 ∂μ ≤
        (28 / (t : ℝ)) * ∑ s ∈ Finset.Icc 1 t, ∫ ω, dist (x (Y s ω)) (x (Y 0 ω)) ^ 2 ∂μ := by
  set p : ℝ := 1 / ((t : ℝ) + 1)
  set q : ℝ := 1 - p
  have ht1 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hp : 0 ≤ p := by positivity
  have hq0 : 0 ≤ q := by dsimp [q, p]; rw [sub_nonneg, div_le_one ht1]; linarith
  have hq1 : q < 1 := by dsimp [q, p]; linarith [div_pos zero_lt_one ht1]
  let f : Ω → ℝ := fun ω ↦ dist (x (Y (S ω) ω)) (x (Y 0 ω)) ^ 2
  have hYmeas : ∀ s, Measurable (Y s) := hY.right.right.right.left
  have hf_meas : Measurable f := by
    have heval : Measurable fun pr : ℕ × (ℕ → Fin n) ↦
        dist (x (pr.snd pr.fst)) (x (pr.snd 0)) ^ 2 :=
      measurable_from_prod_countable_right fun s ↦ by
        change Measurable ((fun ab : Fin n × Fin n ↦ dist (x ab.fst) (x ab.snd) ^ 2) ∘
          fun y : ℕ → Fin n ↦ (y s, y 0))
        exact Measurable.of_discrete.comp ((measurable_pi_apply s).prodMk (measurable_pi_apply 0))
    exact heval.comp (hSMeas.prodMk (measurable_pi_iff.2 hYmeas))
  set M : ℝ := ∑ i, ∑ j, dist (x i) (x j) ^ 2
  have hf_int : Integrable f μ := Integrable.of_bound hf_meas.aestronglyMeasurable M
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hinner : dist (x (Y (S ω) ω)) (x (Y 0 ω)) ^ 2 ≤
          ∑ j : Fin n, dist (x (Y (S ω) ω)) (x j) ^ 2 :=
        Finset.single_le_sum (f := fun j ↦ dist (x (Y (S ω) ω)) (x j) ^ 2)
          (fun j _ ↦ sq_nonneg _) (Finset.mem_univ (Y 0 ω))
      exact hinner.trans (Finset.single_le_sum
        (f := fun i ↦ ∑ j : Fin n, dist (x i) (x j) ^ 2)
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _) (Finset.mem_univ (Y (S ω) ω))))
  have hunion : (Set.univ : Set Ω) = ⋃ s : ℕ, {ω | S ω = s} := by ext ω; simp
  have hdisj : Pairwise fun s₁ s₂ : ℕ ↦ Disjoint {ω | S ω = s₁} {ω | S ω = s₂} := by
    intro s₁ s₂ hne
    rw [Set.disjoint_left]
    intro ω h1 h2
    exact hne (h1.symm.trans h2)
  have hset_int : ∀ s : ℕ, ∫ ω in {ω | S ω = s}, f ω ∂μ = p * q ^ s * stepSqDisp π A x s := by
    intro s
    have heq : Set.EqOn f (fun ω ↦ dist (x (Y s ω)) (x (Y 0 ω)) ^ 2) (S ⁻¹' {s}) :=
      fun ω hω ↦ by simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω; simp [f, hω]
    change ∫ ω in S ⁻¹' {s}, f ω ∂μ = _
    rw [setIntegral_congr_fun (hSMeas (MeasurableSet.singleton s)) heq,
      ← integral_indicator (hSMeas (MeasurableSet.singleton s))]
    have hind_eq : Set.indicator (S ⁻¹' {s}) (fun ω ↦ dist (x (Y s ω)) (x (Y 0 ω)) ^ 2) =
        (fun ω ↦ ({s} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) (S ω)) *
          (fun ω ↦ dist (x (Y s ω)) (x (Y 0 ω)) ^ 2) := by
      ext ω
      by_cases hω : S ω = s <;> simp [hω]
    rw [hind_eq]
    have hcomp_indep : IndepFun
        (fun ω ↦ ({s} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) (S ω))
        (fun ω ↦ dist (x (Y s ω)) (x (Y 0 ω)) ^ 2) μ :=
      hIndep.comp (φ := ({s} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)))
        (ψ := fun path : ℕ → Fin n ↦ dist (x (path s)) (x (path 0)) ^ 2)
        (measurable_const.indicator (MeasurableSet.singleton s))
        (by
          change Measurable ((fun ab : Fin n × Fin n ↦ dist (x ab.fst) (x ab.snd) ^ 2) ∘
            fun path : ℕ → Fin n ↦ (path s, path 0))
          exact Measurable.of_discrete.comp
            ((measurable_pi_apply s).prodMk (measurable_pi_apply 0)))
    have hsm1 : AEStronglyMeasurable
        (fun ω ↦ ({s} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) (S ω)) μ :=
      ((measurable_const.indicator (MeasurableSet.singleton s)).comp hSMeas).aestronglyMeasurable
    have hsm2 : AEStronglyMeasurable (fun ω ↦ dist (x (Y s ω)) (x (Y 0 ω)) ^ 2) μ := by
      have hm : Measurable ((fun ab : Fin n × Fin n ↦ dist (x ab.fst) (x ab.snd) ^ 2) ∘
          fun ω ↦ (Y s ω, Y 0 ω)) :=
        Measurable.of_discrete.comp ((hYmeas s).prodMk (hYmeas 0))
      exact hm.aestronglyMeasurable
    have hmul_int := hcomp_indep.integral_fun_mul_eq_mul_integral hsm1 hsm2
    simp only [Pi.mul_apply]
    rw [hmul_int]
    have hleft : ∫ ω, ({s} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) (S ω) ∂μ = p * q ^ s := by
      have h1 : ∫ ω, ({s} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) (S ω) ∂μ =
          ∫ ω, (S ⁻¹' {s}).indicator (1 : Ω → ℝ) ω ∂μ :=
        integral_congr_ae (Eventually.of_forall fun ω ↦ by by_cases hω : S ω = s <;> simp [hω])
      rw [h1, integral_indicator_one (hSMeas (MeasurableSet.singleton s)), measureReal_def]
      change (μ {ω | S ω = s}).toReal = p * q ^ s
      rw [hGeom s, ENNReal.toReal_ofReal (mul_nonneg hp (pow_nonneg hq0 s))]
    rw [hleft, integral_sq_dist_stationaryMarkov hY x s]
  have hf_eq : ∫ ω, f ω ∂μ = ∑' s : ℕ, p * q ^ s * stepSqDisp π A x s := by
    have hunion' : (Set.univ : Set Ω) = ⋃ s : ℕ, S ⁻¹' {s} := hunion
    have hdisj' : Pairwise fun s₁ s₂ : ℕ ↦ Disjoint (S ⁻¹' {s₁}) (S ⁻¹' {s₂}) := hdisj
    rw [← setIntegral_univ, hunion',
      integral_iUnion (fun s ↦ hSMeas (MeasurableSet.singleton s)) hdisj' hf_int.integrableOn]
    exact tsum_congr hset_int
  refine ⟨hf_int, ?_⟩
  rw [hf_eq]
  simp_rw [integral_sq_dist_stationaryMarkov hY x]
  exact stepSqDisp_geom_le_cesaro ht hY.left hY.right.left hY.right.right.left x

end

end Papers.openai_math_332_metric_markov_cotype
