module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Verreault, "Almost sure upper bound
   for sums of random multiplicative functions and critical chaos", arXiv:2608.21354 (v2),
   https://arxiv.org/abs/2608.21354. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Multiplicative.Random.SmoothFiltrations
public import PaperLib.Probability.Martingale.StoppedSubgaussian
public import PaperLib.Probability.Martingale.VectorDoob
public import Mathlib.NumberTheory.PrimeCounting
import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import PaperLib.NumberTheory.Sieve.LinearFormSieve
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import PaperLib.NumberTheory.SmoothNumbers.Rankin
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Probabilistic and Arithmetic Preliminaries (Sections 2.1–2.3)

This module formalizes Sections 2.1–2.3 of William Verreault, *"Almost sure upper bound for sums
of random multiplicative functions and critical chaos"* (`arXiv:2608.21354v2`), under standard Lean
axioms:

* Iterated natural logarithms `log2`, `log3`, and `iterLog` with basic monotonicity, positivity,
  and divergence API;
* Lemma 2.1 (`lemma_subgaussian`): stopped Hoeffding-type subgaussian tail bound for complex
  martingales with conditionally symmetric sign or uniform unit-circle increments;
* Lemma 2.2 (`lemma_vector_doob` and `lemma_vector_doob_integral`): weighted `ℓ²`-valued Doob
  maximal inequality in `L^{2r}` with explicit `O(√r)` constant;
* Lemma 2.3 (`lemma_arithmetic` and its components): Mertens' second theorem and Euler-product
  asymptotics, Brun–Titchmarsh short-interval reciprocal-prime upper bound, and Rankin's smooth
  number counting estimate.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2608_21354

/-! ### Section 2.1: Iterated logarithms -/

/-- The doubly iterated natural logarithm `log (log x)`. -/
noncomputable def log2 (x : ℝ) : ℝ :=
  Real.log (Real.log x)

/-- Unapplied definitional equation for `log2`. -/
theorem log2_def : log2 = fun x : ℝ ↦ Real.log (Real.log x) := by rfl

/-- Evaluation of `log2`. -/
@[simp]
theorem log2_apply (x : ℝ) : log2 x = Real.log (Real.log x) := by rfl

/-- The triply iterated natural logarithm `log (log (log x))`. -/
noncomputable def log3 (x : ℝ) : ℝ :=
  Real.log (log2 x)

/-- Unapplied definitional equation for `log3`. -/
theorem log3_def : log3 = fun x : ℝ ↦ Real.log (log2 x) := by rfl

/-- Evaluation of `log3`. -/
@[simp]
theorem log3_apply (x : ℝ) : log3 x = Real.log (log2 x) := by rfl

/-- The `k`-th iterate of the natural logarithm (`iterLog 0 x = x`,
`iterLog (k + 1) x = Real.log (iterLog k x)`). -/
noncomputable def iterLog : ℕ → ℝ → ℝ
  | 0, x => x
  | k + 1, x => Real.log (iterLog k x)

/-- Base case of `iterLog`. -/
@[simp]
theorem iterLog_zero (x : ℝ) : iterLog 0 x = x := by rfl

/-- Recursive step of `iterLog`. -/
@[simp]
theorem iterLog_succ (k : ℕ) (x : ℝ) : iterLog (k + 1) x = Real.log (iterLog k x) := by rfl

/-- First iterated logarithm equals `Real.log`. -/
theorem iterLog_one (x : ℝ) : iterLog 1 x = Real.log x := by rfl

/-- Second iterated logarithm equals `log2`. -/
theorem iterLog_two (x : ℝ) : iterLog 2 x = log2 x := by rfl

/-- Third iterated logarithm equals `log3`. -/
theorem iterLog_three (x : ℝ) : iterLog 3 x = log3 x := by rfl

/-- `log2 x > 0` for `x > e`. -/
theorem log2_pos {x : ℝ} (hx : Real.exp 1 < x) : 0 < log2 x := by
  rw [log2_apply]
  exact Real.log_pos (by rwa [Real.lt_log_iff_exp_lt ((Real.exp_pos 1).trans hx)])

/-- `log2 x ≥ 0` for `x ≥ e`. -/
theorem log2_nonneg {x : ℝ} (hx : Real.exp 1 ≤ x) : 0 ≤ log2 x := by
  rw [log2_apply]
  exact Real.log_nonneg (by rwa [Real.le_log_iff_exp_le ((Real.exp_pos 1).trans_le hx)])

/-- `log2 x > 0` for `x ≥ 3`. -/
theorem log2_pos_of_three_le {x : ℝ} (hx : 3 ≤ x) : 0 < log2 x :=
  log2_pos (lt_of_lt_of_le (Real.exp_one_lt_d9.trans (by norm_num)) hx)

/-- Monotonicity of `log2` on `(1, ∞)`. -/
theorem log2_mono {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) : log2 x ≤ log2 y := by
  rw [log2_apply, log2_apply]
  exact Real.log_le_log (Real.log_pos hx) (Real.log_le_log (zero_lt_one.trans hx) hxy)

/-- `log3 x > 0` for `x > exp (exp 1)`. -/
theorem log3_pos {x : ℝ} (hx : Real.exp (Real.exp 1) < x) : 0 < log3 x := by
  rw [log3_apply]
  have h1 : Real.exp 1 < Real.log x :=
    (Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans hx)).mpr hx
  have h2 : 1 < log2 x := by
    rw [log2_apply]
    exact (Real.lt_log_iff_exp_lt ((Real.exp_pos 1).trans h1)).mpr h1
  exact Real.log_pos h2

/-- `log3 x ≥ 0` for `x ≥ exp (exp 1)`. -/
theorem log3_nonneg {x : ℝ} (hx : Real.exp (Real.exp 1) ≤ x) : 0 ≤ log3 x := by
  rw [log3_apply]
  have h1 : Real.exp 1 ≤ Real.log x :=
    (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hx)).mpr hx
  have h2 : 1 ≤ log2 x := by
    rw [log2_apply]
    exact (Real.le_log_iff_exp_le ((Real.exp_pos 1).trans_le h1)).mpr h1
  exact Real.log_nonneg h2

/-- Monotonicity of `log3` on `(e, ∞)`. -/
theorem log3_mono {x y : ℝ} (hx : Real.exp 1 < x) (hxy : x ≤ y) : log3 x ≤ log3 y := by
  rw [log3_apply, log3_apply]
  have hx1 : 1 < x := (Real.one_lt_exp_iff.mpr zero_lt_one).trans hx
  exact Real.log_le_log (log2_pos hx) (log2_mono hx1 hxy)

/-- Monotonicity of `iterLog k` when all intermediate iterates at `x` are positive. -/
theorem iterLog_mono_of_pos {k : ℕ} {x y : ℝ}
    (hpos : ∀ j < k, 0 < iterLog j x) (hxy : x ≤ y) : iterLog k x ≤ iterLog k y := by
  induction k with
  | zero => exact hxy
  | succ k ih =>
    rw [iterLog_succ, iterLog_succ]
    exact Real.log_le_log (hpos k (Nat.lt_succ_self k))
      (ih (fun j hj ↦ hpos j (Nat.lt_succ_of_lt hj)))

/-- Every iterate `iterLog k` tends to `+∞` as `x → +∞`. -/
theorem tendsto_iterLog_atTop (k : ℕ) : Tendsto (iterLog k) atTop atTop := by
  induction k with
  | zero => exact tendsto_id
  | succ k ih => exact Real.tendsto_log_atTop.comp ih

/-- Every iterate `iterLog k x` is eventually greater than any given real constant `c`. -/
theorem eventually_iterLog_gt (k : ℕ) (c : ℝ) : ∀ᶠ x in atTop, c < iterLog k x :=
  (tendsto_iterLog_atTop k).eventually (eventually_gt_atTop c)

/-- Every iterate `iterLog k x` is eventually positive. -/
theorem eventually_iterLog_pos (k : ℕ) : ∀ᶠ x in atTop, 0 < iterLog k x :=
  eventually_iterLog_gt k 0

/-! ### Section 2.2: Probabilistic tools (Lemmas 2.1 and 2.2) -/

/-- **Stopped subgaussian tail bound.** For a filtration `(𝒢_k)` and complex random variables
`ξ_k` (`𝒢_k`-measurable, conditionally symmetric sign or uniform on the unit circle given
`𝒢_{k-1}`) and `a_k` (`𝒢_{k-1}`-measurable), the partial sum `S_N = ∑_{k=1}^N ξ_k a_k` and
predictable variance `V_N = ∑_{k=1}^N |a_k|^2` satisfy
`P(|S_N| > t, V_N ≤ v) ≤ 2 exp(-t^2 / (10 v))` for all `t, v > 0`. -/
theorem lemma_subgaussian {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {𝒢 : Filtration ℕ mΩ} {ξ a : ℕ → Ω → ℂ} {N : ℕ} {t v : ℝ}
    (hξ_meas : ∀ k ∈ Finset.Icc 1 N, StronglyMeasurable[𝒢 k] (ξ k))
    (hξ_law : ∀ k ∈ Finset.Icc 1 N,
      IsCondSymmetricSign (𝒢 (k - 1)) (ξ k) μ ∨ IsCondUniformUnitCircle (𝒢 (k - 1)) (ξ k) μ)
    (ha_meas : ∀ k ∈ Finset.Icc 1 N, StronglyMeasurable[𝒢 (k - 1)] (a k))
    (ht : 0 < t) (hv : 0 < v) :
    μ.real {ω | t < ‖∑ k ∈ Finset.Icc 1 N, ξ k ω * a k ω‖ ∧
        ∑ k ∈ Finset.Icc 1 N, ‖a k ω‖ ^ 2 ≤ v} ≤
      2 * Real.exp (-t ^ 2 / (10 * v)) :=
  ProbabilityTheory.measureReal_norm_sum_Icc_gt_of_condSign_or_unitCircle
    hξ_meas hξ_law ha_meas ht hv

/-- **Vector-valued (`ℓ²`) Doob maximal inequality.** For a finite measure `μ`, filtration `(𝒢_k)`,
exponent `r > 1`, finite family `(X_m)_{m ∈ s}` in `L^{2r}(μ)`, nonnegative weights `w_m ≥ 0`,
and horizon `N`,
`‖(∑_{m ∈ s} w_m sup_{0 ≤ k ≤ N} |E[X_m | 𝒢_k]|^2)^{1/2}‖_{L^{2r}}`
`≤ 2 √r ‖(∑_{m ∈ s} w_m |X_m|^2)^{1/2}‖_{L^{2r}}`. -/
theorem lemma_vector_doob {Ω ι : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {𝒢 : Filtration ℕ mΩ} {r : ℝ} (hr : 1 < r) (s : Finset ι)
    {w : ι → ℝ} (hw : ∀ m ∈ s, 0 ≤ w m) (N : ℕ) {X : ι → Ω → ℂ}
    (hX : ∀ m ∈ s, MemLp (X m) (ENNReal.ofReal (2 * r)) μ) :
    eLpNorm (fun ω ↦
        √(∑ m ∈ s, w m * (partialSups (fun k ω' ↦ ‖μ[X m | 𝒢 k] ω'‖) N ω) ^ 2))
      (ENNReal.ofReal (2 * r)) μ ≤
      ENNReal.ofReal (2 * √r) *
        eLpNorm (fun ω ↦ √(∑ m ∈ s, w m * ‖X m ω‖ ^ 2)) (ENNReal.ofReal (2 * r)) μ :=
  ProbabilityTheory.eLpNorm_sqrt_sum_mul_sq_partialSups_condExp_le hr s hw N hX

/-- **Vector-valued (`ℓ²`) Doob maximal inequality (integral moment form).** Under the hypotheses
of `lemma_vector_doob`,
`∫ (∑_{m ∈ s} w_m sup_{0 ≤ k ≤ N} |E[X_m | 𝒢_k]|^2)^r dμ`
`≤ (4 r)^r ∫ (∑_{m ∈ s} w_m |X_m|^2)^r dμ`. -/
theorem lemma_vector_doob_integral {Ω ι : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {𝒢 : Filtration ℕ mΩ} {r : ℝ} (hr : 1 < r) (s : Finset ι)
    {w : ι → ℝ} (hw : ∀ m ∈ s, 0 ≤ w m) (N : ℕ) {X : ι → Ω → ℂ}
    (hX : ∀ m ∈ s, MemLp (X m) (ENNReal.ofReal (2 * r)) μ) :
    ∫ ω, (∑ m ∈ s, w m * (partialSups (fun k ω' ↦ ‖μ[X m | 𝒢 k] ω'‖) N ω) ^ 2) ^ r ∂μ ≤
      (4 * r) ^ r * ∫ ω, (∑ m ∈ s, w m * ‖X m ω‖ ^ 2) ^ r ∂μ :=
  ProbabilityTheory.integral_rpow_sum_mul_sq_partialSups_condExp_le hr s hw N hX

/-! ### Section 2.3: Number theoretic tools (Lemma 2.3) -/

private lemma one_le_log_of_three_le {y : ℝ} (hy : 3 ≤ y) : 1 ≤ Real.log y := by
  have he : Real.exp 1 ≤ y := le_trans (Real.exp_one_lt_d9.le.trans (by norm_num)) hy
  exact (Real.le_log_iff_exp_le (by linarith)).mpr he

/-- **Mertens' second theorem (uniform error on `y ≥ 3`).** There exists an absolute constant
`C > 0` such that `|∑_{p ≤ y} 1 / p - log (log y)| ≤ C` for all `y ≥ 3`. -/
theorem lemma_arithmetic_mertens_sum :
    ∃ C > 0, ∀ y ≥ (3 : ℝ),
      |∑ p ∈ Nat.primesLE ⌊y⌋₊, (1 / (p : ℝ)) - Real.log (Real.log y)| ≤ C := by
  refine ⟨15 + |EulerProduct.meisselMertensConstant| + 1, by positivity, fun y hy ↦ ?_⟩
  have hlog1 : 1 ≤ Real.log y := one_le_log_of_three_le hy
  have hmm := EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le
    (by linarith : 2 ≤ y)
  rw [EulerProduct.mertensSecondSum_eq] at hmm
  have hdiv : 15 / Real.log y ≤ 15 := div_le_self (by norm_num) hlog1
  have htri : |∑ p ∈ Nat.primesLE ⌊y⌋₊, (1 / (p : ℝ)) - Real.log (Real.log y)| ≤
      |∑ p ∈ Nat.primesLE ⌊y⌋₊, (1 / (p : ℝ)) - Real.log (Real.log y) -
        EulerProduct.meisselMertensConstant| + |EulerProduct.meisselMertensConstant| := by
    have h := abs_add_le
      (∑ p ∈ Nat.primesLE ⌊y⌋₊, (1 / (p : ℝ)) - Real.log (Real.log y) -
        EulerProduct.meisselMertensConstant)
      EulerProduct.meisselMertensConstant
    simpa only [sub_add_cancel] using h
  linarith

private lemma sub_sq_le_log_one_add {u : ℝ} (hu : 0 ≤ u) : u - u ^ 2 ≤ Real.log (1 + u) := by
  have h1u : 0 < 1 + u := by linarith
  have hlog : 1 - (1 + u)⁻¹ ≤ Real.log (1 + u) := Real.one_sub_inv_le_log_of_pos h1u
  have halg : u - u ^ 2 ≤ 1 - (1 + u)⁻¹ := by
    have hdiff : 1 - (1 + u)⁻¹ - (u - u ^ 2) = u ^ 3 / (1 + u) := by
      field_simp [h1u.ne']
      ring
    have hnn : 0 ≤ u ^ 3 / (1 + u) := div_nonneg (pow_nonneg hu 3) h1u.le
    linarith
  exact halg.trans hlog

/-- **Mertens Euler product `∏_{p ≤ y} (1 + 1 / p) ≍ log y`.** There exist absolute constants
`c₁, C₁ > 0` such that `c₁ log y ≤ ∏_{p ≤ y} (1 + 1 / p) ≤ C₁ log y` for all `y ≥ 3`. -/
theorem lemma_arithmetic_prod_one_add_inv :
    ∃ c₁ > 0, ∃ C₁ > 0, ∀ y ≥ (3 : ℝ),
      c₁ * Real.log y ≤ (∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 + 1 / (p : ℝ))) ∧
        (∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 + 1 / (p : ℝ))) ≤ C₁ * Real.log y := by
  obtain ⟨M, hM, hMert⟩ := lemma_arithmetic_mertens_sum
  set S₂ : ℝ := ∑' p : ℕ, if p.Prime then 1 / (p : ℝ) ^ 2 else 0
  have hS₂_nn : 0 ≤ S₂ := tsum_nonneg fun p ↦ by split_ifs <;> positivity
  refine ⟨Real.exp (-(M + S₂)), Real.exp_pos _, Real.exp M, Real.exp_pos _, fun y hy ↦ ?_⟩
  have hlog_pos : 0 < Real.log y := zero_lt_one.trans_le (one_le_log_of_three_le hy)
  have hterm_pos : ∀ p ∈ Nat.primesLE ⌊y⌋₊, 0 < (1 : ℝ) + 1 / (p : ℝ) := fun p _ ↦ by positivity
  have hprod_pos : 0 < ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 + 1 / (p : ℝ)) :=
    Finset.prod_pos hterm_pos
  have hlog_prod : Real.log (∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 + 1 / (p : ℝ))) =
      ∑ p ∈ Nat.primesLE ⌊y⌋₊, Real.log (1 + 1 / (p : ℝ)) :=
    Real.log_prod fun p hp ↦ (hterm_pos p hp).ne'
  have hsum_ub : ∑ p ∈ Nat.primesLE ⌊y⌋₊, Real.log (1 + 1 / (p : ℝ)) ≤
      ∑ p ∈ Nat.primesLE ⌊y⌋₊, (1 / (p : ℝ)) :=
    Finset.sum_le_sum fun p hp ↦ by
      have h := Real.log_le_sub_one_of_pos (hterm_pos p hp)
      linarith
  have hsum_sq_le : ∑ p ∈ Nat.primesLE ⌊y⌋₊, (1 / (p : ℝ) ^ 2) ≤ S₂ := by
    have heq : ∑ p ∈ Nat.primesLE ⌊y⌋₊, (1 / (p : ℝ) ^ 2) =
        ∑ p ∈ Nat.primesLE ⌊y⌋₊, (if p.Prime then 1 / (p : ℝ) ^ 2 else 0) :=
      Finset.sum_congr rfl fun p hp ↦ by
        rw [ite_eq_left_iff.mpr fun hnp ↦ (hnp (Nat.prime_of_mem_primesLE hp)).elim]
    rw [heq]
    exact EulerProduct.summable_prime_one_div_sq.sum_le_tsum (Nat.primesLE ⌊y⌋₊)
      fun p _ ↦ by split_ifs <;> positivity
  have hsum_lb : (∑ p ∈ Nat.primesLE ⌊y⌋₊, (1 / (p : ℝ))) - S₂ ≤
      ∑ p ∈ Nat.primesLE ⌊y⌋₊, Real.log (1 + 1 / (p : ℝ)) := by
    have hterm : ∑ p ∈ Nat.primesLE ⌊y⌋₊, (1 / (p : ℝ) - 1 / (p : ℝ) ^ 2) ≤
        ∑ p ∈ Nat.primesLE ⌊y⌋₊, Real.log (1 + 1 / (p : ℝ)) :=
      Finset.sum_le_sum fun p _ ↦ by
        have h := sub_sq_le_log_one_add (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ))
        simpa only [one_div, inv_pow] using h
    rw [Finset.sum_sub_distrib] at hterm
    linarith
  have hm := abs_le.mp (hMert y hy)
  have hlog_lb : Real.log (Real.log y) - (M + S₂) ≤
      Real.log (∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 + 1 / (p : ℝ))) := by
    rw [hlog_prod]; linarith
  have hlog_ub : Real.log (∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 + 1 / (p : ℝ))) ≤
      Real.log (Real.log y) + M := by
    rw [hlog_prod]; linarith
  constructor
  · calc Real.exp (-(M + S₂)) * Real.log y
        = Real.exp (Real.log (Real.log y) - (M + S₂)) := by
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hlog_pos, mul_comm]
      _ ≤ Real.exp (Real.log (∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 + 1 / (p : ℝ)))) :=
          Real.exp_le_exp.mpr hlog_lb
      _ = ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 + 1 / (p : ℝ)) := Real.exp_log hprod_pos
  · calc ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 + 1 / (p : ℝ))
        = Real.exp (Real.log (∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 + 1 / (p : ℝ)))) :=
          (Real.exp_log hprod_pos).symm
      _ ≤ Real.exp (Real.log (Real.log y) + M) := Real.exp_le_exp.mpr hlog_ub
      _ = Real.exp M * Real.log y := by
          rw [Real.exp_add, Real.exp_log hlog_pos, mul_comm]

/-- **Mertens Euler product `∏_{p ≤ y} (1 - 1 / p)⁻¹ ≍ log y`.** There exist absolute constants
`c₂, C₂ > 0` such that `c₂ log y ≤ ∏_{p ≤ y} (1 - 1 / p)⁻¹ ≤ C₂ log y` for all `y ≥ 3`. -/
theorem lemma_arithmetic_prod_inv_one_sub_inv :
    ∃ c₂ > 0, ∃ C₂ > 0, ∀ y ≥ (3 : ℝ),
      c₂ * Real.log y ≤ (∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - 1 / (p : ℝ))⁻¹) ∧
        (∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - 1 / (p : ℝ))⁻¹) ≤ C₂ * Real.log y := by
  obtain ⟨M, hM, hMert⟩ := lemma_arithmetic_mertens_sum
  set D : ℝ := ∑' p : ℕ, EulerProduct.primeLogDefect p
  have hD_nn : 0 ≤ D := tsum_nonneg EulerProduct.primeLogDefect_nonneg
  refine ⟨Real.exp (-M), Real.exp_pos _, Real.exp (M + D), Real.exp_pos _, fun y hy ↦ ?_⟩
  have hlog_pos : 0 < Real.log y := zero_lt_one.trans_le (one_le_log_of_three_le hy)
  have hsub_pos : ∀ p ∈ Nat.primesLE ⌊y⌋₊, 0 < (1 : ℝ) - 1 / (p : ℝ) := fun p hp ↦ by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
    have hinv : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  have hterm_pos : ∀ p ∈ Nat.primesLE ⌊y⌋₊, 0 < ((1 : ℝ) - 1 / (p : ℝ))⁻¹ :=
    fun p hp ↦ inv_pos.mpr (hsub_pos p hp)
  have hprod_pos : 0 < ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - 1 / (p : ℝ))⁻¹ :=
    Finset.prod_pos hterm_pos
  have hlog_prod : Real.log (∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - 1 / (p : ℝ))⁻¹) =
      (∑ p ∈ Nat.primesLE ⌊y⌋₊, (1 / (p : ℝ))) +
        ∑ p ∈ Nat.primesLE ⌊y⌋₊, EulerProduct.primeLogDefect p := by
    rw [Real.log_prod fun p hp ↦ (hterm_pos p hp).ne', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Real.log_inv, EulerProduct.primeLogDefect_apply_of_prime (Nat.prime_of_mem_primesLE hp)]
    ring
  have hdef_nn : 0 ≤ ∑ p ∈ Nat.primesLE ⌊y⌋₊, EulerProduct.primeLogDefect p :=
    Finset.sum_nonneg fun p _ ↦ EulerProduct.primeLogDefect_nonneg p
  have hdef_le : ∑ p ∈ Nat.primesLE ⌊y⌋₊, EulerProduct.primeLogDefect p ≤ D :=
    EulerProduct.summable_primeLogDefect.sum_le_tsum (Nat.primesLE ⌊y⌋₊)
      fun p _ ↦ EulerProduct.primeLogDefect_nonneg p
  have hm := abs_le.mp (hMert y hy)
  have hlog_lb : Real.log (Real.log y) - M ≤
      Real.log (∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - 1 / (p : ℝ))⁻¹) := by
    rw [hlog_prod]; linarith
  have hlog_ub : Real.log (∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - 1 / (p : ℝ))⁻¹) ≤
      Real.log (Real.log y) + (M + D) := by
    rw [hlog_prod]; linarith
  constructor
  · calc Real.exp (-M) * Real.log y
        = Real.exp (Real.log (Real.log y) - M) := by
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hlog_pos, mul_comm]
      _ ≤ Real.exp (Real.log (∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - 1 / (p : ℝ))⁻¹)) :=
          Real.exp_le_exp.mpr hlog_lb
      _ = ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - 1 / (p : ℝ))⁻¹ := Real.exp_log hprod_pos
  · calc ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - 1 / (p : ℝ))⁻¹
        = Real.exp (Real.log (∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - 1 / (p : ℝ))⁻¹)) :=
          (Real.exp_log hprod_pos).symm
      _ ≤ Real.exp (Real.log (Real.log y) + (M + D)) := Real.exp_le_exp.mpr hlog_ub
      _ = Real.exp (M + D) * Real.log y := by
          rw [Real.exp_add, Real.exp_log hlog_pos, mul_comm]

/-- **Short-interval reciprocal prime sum via Brun–Titchmarsh.** There exist absolute constants
`C > 0` and `B₀ ≥ 16` such that for all `b ≥ B₀` and `2 ≤ H ≤ √b`,
`H ∑_{b / (1 + 1 / H) < p ≤ b} 1 / p ≤ C / log b`. -/
theorem lemma_arithmetic_short_interval_prime_sum :
    ∃ C > 0, ∃ B₀ ≥ (16 : ℝ), ∀ b ≥ B₀, ∀ H : ℝ, 2 ≤ H → H ≤ Real.sqrt b →
      H * (∑ p ∈ (Nat.primesLE ⌊b⌋₊).filter (fun p : ℕ ↦ b / (1 + 1 / H) < (p : ℝ)),
        (1 / (p : ℝ))) ≤ C / Real.log b := by
  refine ⟨96, by norm_num, 16, le_rfl, fun b hb H hH2 hHsqrt ↦ ?_⟩
  have hb_pos : 0 < b := by linarith
  have hH_pos : 0 < H := by linarith
  have hsqrt_ge4 : 4 ≤ Real.sqrt b := by
    have h := Real.sqrt_le_sqrt hb
    rwa [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)] at h
  have hsqrt_sq : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb_pos.le
  have hlogb_pos : 0 < Real.log b := Real.log_pos (by linarith)
  have h1H_pos : 0 < 1 + 1 / H := by positivity
  have h1H_le : 1 + 1 / H ≤ 3 / 2 := by
    have : 1 / H ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hH2
    linarith
  have hlower_b : 2 / 3 * b ≤ b / (1 + 1 / H) := by
    rw [le_div_iff₀ h1H_pos]
    nlinarith
  set M : ℕ := ⌊b / (1 + 1 / H)⌋₊
  set h : ℝ := b - (M : ℝ)
  have hM_le : (M : ℝ) ≤ b / (1 + 1 / H) := Nat.floor_le (div_nonneg hb_pos.le h1H_pos.le)
  have hM_gt : b / (1 + 1 / H) < (M : ℝ) + 1 := Nat.lt_floor_add_one _
  have hsub_eq : b - b / (1 + 1 / H) = b / (H + 1) := by
    have hH1 : H + 1 ≠ 0 := by linarith
    field_simp [hH_pos.ne', h1H_pos.ne', hH1]
    ring
  have hh_ge_div : b / (H + 1) ≤ h := by
    change b / (H + 1) ≤ b - (M : ℝ)
    linarith [hM_le, hsub_eq]
  have hh_ge_half_sqrt : Real.sqrt b / 2 ≤ h := by
    have h1 : Real.sqrt b / 2 ≤ b / (H + 1) := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by linarith : (0 : ℝ) < H + 1)]
      nlinarith [hsqrt_sq, hHsqrt, hsqrt_ge4]
    exact h1.trans hh_ge_div
  have hh_ge2 : 2 ≤ h := by linarith
  have hh_gt1 : 1 < h := by linarith
  have hlogh_pos : 0 < Real.log h := Real.log_pos hh_gt1
  have hlogh_ge : Real.log b / 4 ≤ Real.log h := by
    have hh4 : b ≤ h ^ 4 := by
      have hsq : b / 4 ≤ h ^ 2 := by
        have h1 : (Real.sqrt b / 2) ^ 2 ≤ h ^ 2 := by nlinarith
        have h2 : (Real.sqrt b / 2) ^ 2 = b / 4 := by rw [div_pow, hsqrt_sq]; norm_num
        linarith
      nlinarith
    have hlog4 := Real.log_le_log hb_pos hh4
    rw [Real.log_pow] at hlog4
    push_cast at hlog4
    linarith
  have hh_le : h ≤ 2 * b / H := by
    have h1 : h ≤ b / (H + 1) + 1 := by
      change b - (M : ℝ) ≤ b / (H + 1) + 1
      linarith [hM_gt, hsub_eq]
    have h2 : b / (H + 1) ≤ b / H :=
      div_le_div_of_nonneg_left hb_pos.le hH_pos (by linarith)
    have h3 : 1 ≤ b / H := by
      rw [one_le_div hH_pos]
      nlinarith [hHsqrt, hsqrt_ge4, hsqrt_sq]
    linarith [show b / H + b / H = 2 * b / H by ring]
  set S : Finset ℕ := (Nat.primesLE ⌊b⌋₊).filter (fun p : ℕ ↦ b / (1 + 1 / H) < (p : ℝ))
  have hcard_le : S.card ≤ Int.linearFormsPrimeCount 1 (fun _ ↦ ((1 : ℕ) : ℤ))
      (fun _ ↦ (M : ℤ)) h := by
    rw [Int.linearFormsPrimeCount_def]
    refine Finset.card_le_card_of_injOn (fun p ↦ p - M) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
    · rw [Finset.mem_coe] at hp
      rcases Finset.mem_filter.mp hp with ⟨hp_le, hp_gt⟩
      have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp_le
      have hp_le_b : (p : ℝ) ≤ b :=
        (Nat.le_floor_iff hb_pos.le).mp (Nat.le_of_mem_primesLE hp_le)
      have hMp : M < p := by
        have : (M : ℝ) < (p : ℝ) := lt_of_le_of_lt hM_le hp_gt
        exact_mod_cast this
      have hsub_le_h : ((p - M : ℕ) : ℝ) ≤ h := by
        rw [Nat.cast_sub hMp.le]
        change (p : ℝ) - (M : ℝ) ≤ b - (M : ℝ)
        linarith
      dsimp only
      rw [Finset.mem_coe, Int.mem_linearFormsPrimeFinset_iff]
      refine ⟨⟨by omega, Nat.le_floor hsub_le_h⟩, fun _ ↦ ⟨p, hp_prime, ?_⟩⟩
      simp only [Nat.cast_one, one_mul, Nat.cast_sub hMp.le]
      ring
    · rw [Finset.mem_coe] at hp₁ hp₂
      dsimp only at heq
      have hM1 : M < p₁ := by
        have : (M : ℝ) < (p₁ : ℝ) := lt_of_le_of_lt hM_le (Finset.mem_filter.mp hp₁).2
        exact_mod_cast this
      have hM2 : M < p₂ := by
        have : (M : ℝ) < (p₂ : ℝ) := lt_of_le_of_lt hM_le (Finset.mem_filter.mp hp₂).2
        exact_mod_cast this
      omega
  have hbt := Int.linearFormsPrimeCount_one_le_mul_div_totient_mul_div_log
    (q := 1) le_rfl (M : ℤ) hh_gt1
  simp only [Nat.totient_one, Nat.cast_one, div_one, mul_one] at hbt
  have hcard_real : (S.card : ℝ) ≤ 64 * b / (H * Real.log b) := by
    have h1 : (S.card : ℝ) ≤ 8 * (h / Real.log h) :=
      (Nat.cast_le (α := ℝ).mpr hcard_le).trans hbt
    have h2 : h / Real.log h ≤ (2 * b / H) / (Real.log b / 4) :=
      div_le_div₀ (by positivity) hh_le (by positivity) hlogh_ge
    have h3 : 8 * ((2 * b / H) / (Real.log b / 4)) = 64 * b / (H * Real.log b) := by
      field_simp [hH_pos.ne', hlogb_pos.ne']
      ring
    linarith
  have hsum_le : ∑ p ∈ S, (1 / (p : ℝ)) ≤ (S.card : ℝ) * (3 / (2 * b)) := by
    calc ∑ p ∈ S, (1 / (p : ℝ))
        ≤ ∑ _p ∈ S, (3 / (2 * b)) := Finset.sum_le_sum fun p hp ↦ by
          have hpgt : 2 / 3 * b < (p : ℝ) := lt_of_le_of_lt hlower_b (Finset.mem_filter.mp hp).2
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          linarith
      _ = (S.card : ℝ) * (3 / (2 * b)) := by simp [Finset.sum_const, nsmul_eq_mul]
  calc H * ∑ p ∈ S, (1 / (p : ℝ))
      ≤ H * ((S.card : ℝ) * (3 / (2 * b))) := mul_le_mul_of_nonneg_left hsum_le hH_pos.le
    _ ≤ H * ((64 * b / (H * Real.log b)) * (3 / (2 * b))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_real (by positivity)) hH_pos.le
    _ = 96 / Real.log b := by
        field_simp [hb_pos.ne', hH_pos.ne', hlogb_pos.ne']
        ring

private lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
    exact Real.exp_one_lt_d9.le.trans (by norm_num)
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

/-- **Rankin's smooth-number upper bound.** There exist absolute constants `C, C₀ > 0` such that
for all `z ≥ 1` and `y ≥ 2`,
`#{n ≤ z : P(n) ≤ y} ≤ C₀ z (log y)^C exp(-log z / (2 log y))`. -/
theorem lemma_arithmetic_smooth_count :
    ∃ C > (0 : ℝ), ∃ C₀ > 0, ∀ z ≥ (1 : ℝ), ∀ y ≥ (2 : ℝ),
      (((Finset.Icc 1 ⌊z⌋₊).filter
        (fun n ↦ (RandomMultiplicative.largestPrimeFactor n : ℝ) ≤ y)).card : ℝ) ≤
        C₀ * z * (Real.log y) ^ C * Real.exp (-(Real.log z) / (2 * Real.log y)) := by
  have htwo_rpow_lt : (2 : ℝ) ^ (-(1 / 4 : ℝ)) < 1 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))
  have hbase_pos : 0 < 1 - (2 : ℝ) ^ (-(1 / 4 : ℝ)) := sub_pos.mpr htwo_rpow_lt
  set α : ℝ := (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹
  have hα_ge1 : 1 ≤ α := by
    refine (one_le_inv₀ hbase_pos).mpr ?_
    have : 0 < (2 : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C₁ : ℝ := α ^ 9 / (Real.log 2) ^ (2 : ℝ)
  set C₀ : ℝ := max C₁ (Real.exp 18)
  have hC₁_pos : 0 < C₁ := by positivity
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le hC₁_pos (le_max_left _ _)
  refine ⟨2, by norm_num, C₀, hC₀_pos, fun z hz y hy ↦ ?_⟩
  rw [RandomMultiplicative.filter_largestPrimeFactor_le_eq_smoothUpToReal z (by linarith)]
  have hz_pos : 0 < z := by linarith
  have hlogy_pos : 0 < Real.log y := lt_of_lt_of_le hlog2_pos (Real.log_le_log (by norm_num) hy)
  set σ : ℝ := 1 - 1 / (2 * Real.log y)
  have hσ_ge_quarter : 1 / 4 ≤ σ := by
    have hlog2_gt : (2 / 3 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have hlogy_gt : (2 / 3 : ℝ) < Real.log y :=
      hlog2_gt.trans_le (Real.log_le_log (by norm_num) hy)
    have hdiv_lt : 1 / (2 * Real.log y) ≤ 3 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    change 1 / 4 ≤ 1 - 1 / (2 * Real.log y)
    linarith
  have hσ_pos : 0 < σ := by linarith
  have hrankin := Nat.card_smoothUpToReal_le hz_pos.le (by linarith : 0 ≤ y) hσ_pos
  have hzσ : z ^ σ = z * Real.exp (-(Real.log z) / (2 * Real.log y)) := by
    rw [Real.rpow_def_of_pos hz_pos]
    have hexp : Real.log z * σ = Real.log z + -(Real.log z) / (2 * Real.log y) := by
      change Real.log z * (1 - 1 / (2 * Real.log y)) = _
      ring
    rw [hexp, Real.exp_add, Real.exp_log hz_pos]
  have hprod_bound :
      ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - (p : ℝ) ^ (-σ))⁻¹ ≤ C₀ * (Real.log y) ^ (2 : ℝ) := by
    by_cases hye : y < Real.exp 2
    · have hy_lt9 : y < 9 := by
        have he2 : Real.exp 2 < 9 := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
          have h1 := Real.exp_one_lt_d9
          have hpos := Real.exp_pos 1
          nlinarith
        linarith
      have hcard_le9 : (Nat.primesLE ⌊y⌋₊).card ≤ 9 := by
        have hsub : Nat.primesLE ⌊y⌋₊ ⊆ Finset.range 9 := fun p hp ↦ by
          rw [Finset.mem_range]
          have hpy : (p : ℝ) ≤ y :=
            (Nat.le_floor_iff (by linarith)).mp (Nat.le_of_mem_primesLE hp)
          have hp9 : (p : ℝ) < 9 := lt_of_le_of_lt hpy hy_lt9
          exact_mod_cast hp9
        exact (Finset.card_le_card hsub).trans (by simp)
      have hterm_le : ∀ p ∈ Nat.primesLE ⌊y⌋₊, (1 - (p : ℝ) ^ (-σ))⁻¹ ≤ α := fun p hp ↦ by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
        have hpr1 : (p : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-σ) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
        have hpr2 : (2 : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        exact inv_anti₀ hbase_pos (by linarith)
      have hprod_le : ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - (p : ℝ) ^ (-σ))⁻¹ ≤ α ^ 9 := by
        calc ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - (p : ℝ) ^ (-σ))⁻¹
            ≤ ∏ _p ∈ Nat.primesLE ⌊y⌋₊, α :=
              Finset.prod_le_prod₀ (fun p hp ↦ by
                have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
                  exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
                have hpr : (p : ℝ) ^ (-σ) < 1 := by
                  rw [Real.rpow_neg (by linarith)]
                  exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith) hσ_pos)
                exact inv_nonneg.mpr (by linarith)) hterm_le
          _ = α ^ (Nat.primesLE ⌊y⌋₊).card := by simp
          _ ≤ α ^ 9 := pow_le_pow_right₀ hα_ge1 hcard_le9
      have hlog_sq : (Real.log 2) ^ (2 : ℝ) ≤ (Real.log y) ^ (2 : ℝ) :=
        Real.rpow_le_rpow hlog2_pos.le (Real.log_le_log (by norm_num) hy) (by norm_num)
      calc ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - (p : ℝ) ^ (-σ))⁻¹
          ≤ α ^ 9 := hprod_le
        _ = C₁ * (Real.log 2) ^ (2 : ℝ) := by
            dsimp only [C₁]
            field_simp [(Real.rpow_pos_of_pos hlog2_pos (2 : ℝ)).ne']
        _ ≤ C₁ * (Real.log y) ^ (2 : ℝ) := mul_le_mul_of_nonneg_left hlog_sq hC₁_pos.le
        _ ≤ C₀ * (Real.log y) ^ (2 : ℝ) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hlogy_pos.le _)
    · push Not at hye
      have hlogy_ge2 : 2 ≤ Real.log y :=
        (Real.le_log_iff_exp_le (by linarith)).mpr hye
      have hσ_ge : 3 / 4 ≤ σ := by
        have hdiv : 1 / (2 * Real.log y) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        change 3 / 4 ≤ 1 - 1 / (2 * Real.log y)
        linarith
      have hexp_bound := Nat.prod_primesLE_inv_one_sub_rpow_neg_le_exp y hσ_ge
      have hsum_le : ∑ p ∈ Nat.primesLE ⌊y⌋₊, (p : ℝ) ^ (-σ) ≤
          2 * ∑ p ∈ Nat.primesLE ⌊y⌋₊, (p : ℝ)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hp_pos : (0 : ℝ) < (p : ℝ) := by
          exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos
        have hpy : (p : ℝ) ≤ y :=
          (Nat.le_floor_iff (by linarith)).mp (Nat.le_of_mem_primesLE hp)
        have hsplit : (p : ℝ) ^ (-σ) = (p : ℝ)⁻¹ * (p : ℝ) ^ (1 / (2 * Real.log y)) := by
          have hex : -σ = (-1 : ℝ) + 1 / (2 * Real.log y) := by
            change -(1 - 1 / (2 * Real.log y)) = _
            ring
          rw [hex, Real.rpow_add hp_pos, Real.rpow_neg_one]
        have hpow_le : (p : ℝ) ^ (1 / (2 * Real.log y)) ≤ 2 := by
          have h1 : (p : ℝ) ^ (1 / (2 * Real.log y)) ≤ y ^ (1 / (2 * Real.log y)) :=
            Real.rpow_le_rpow hp_pos.le hpy (by positivity)
          have h2 : y ^ (1 / (2 * Real.log y)) = Real.exp (1 / 2 : ℝ) := by
            rw [Real.rpow_def_of_pos (by linarith)]
            congr 1
            field_simp [hlogy_pos.ne']
          exact (h1.trans_eq h2).trans exp_half_le_two
        rw [hsplit, mul_comm]
        exact mul_le_mul_of_nonneg_right hpow_le (inv_nonneg.mpr hp_pos.le)
      have hmert := Nat.sum_primesLE_floor_inv_le hy
      have hexp_arg : (∑ p ∈ Nat.primesLE ⌊y⌋₊, (p : ℝ) ^ (-σ)) + 6 ≤
          18 + 2 * Real.log (Real.log y) := by linarith
      calc ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - (p : ℝ) ^ (-σ))⁻¹
          ≤ Real.exp ((∑ p ∈ Nat.primesLE ⌊y⌋₊, (p : ℝ) ^ (-σ)) + 6) := hexp_bound
        _ ≤ Real.exp (18 + 2 * Real.log (Real.log y)) := Real.exp_le_exp.mpr hexp_arg
        _ = Real.exp 18 * (Real.log y) ^ (2 : ℝ) := by
            rw [Real.exp_add, Real.rpow_def_of_pos hlogy_pos, mul_comm (Real.log (Real.log y)) 2]
        _ ≤ C₀ * (Real.log y) ^ (2 : ℝ) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hlogy_pos.le _)
  calc ((Nat.smoothUpToReal z y).card : ℝ)
      ≤ z ^ σ * ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - (p : ℝ) ^ (-σ))⁻¹ := hrankin
    _ ≤ z ^ σ * (C₀ * (Real.log y) ^ (2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hprod_bound (Real.rpow_nonneg hz_pos.le _)
    _ = C₀ * z * (Real.log y) ^ (2 : ℝ) * Real.exp (-(Real.log z) / (2 * Real.log y)) := by
        rw [hzσ]; ring

/-- **Arithmetic estimates (Lemma 2.3).** Bundled statement combining Mertens' second theorem
and Euler-product asymptotics (part (i)), the short-interval reciprocal prime sum via
Brun–Titchmarsh (part (ii)), and Rankin's smooth-number upper bound (part (iii)). -/
theorem lemma_arithmetic :
    (∃ C > 0, ∀ y ≥ (3 : ℝ),
        |∑ p ∈ Nat.primesLE ⌊y⌋₊, (1 / (p : ℝ)) - Real.log (Real.log y)| ≤ C) ∧
    (∃ c₁ > 0, ∃ C₁ > 0, ∀ y ≥ (3 : ℝ),
        c₁ * Real.log y ≤ (∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 + 1 / (p : ℝ))) ∧
          (∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 + 1 / (p : ℝ))) ≤ C₁ * Real.log y) ∧
    (∃ c₂ > 0, ∃ C₂ > 0, ∀ y ≥ (3 : ℝ),
        c₂ * Real.log y ≤ (∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - 1 / (p : ℝ))⁻¹) ∧
          (∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - 1 / (p : ℝ))⁻¹) ≤ C₂ * Real.log y) ∧
    (∃ C > 0, ∃ B₀ ≥ (16 : ℝ), ∀ b ≥ B₀, ∀ H : ℝ, 2 ≤ H → H ≤ Real.sqrt b →
        H * (∑ p ∈ (Nat.primesLE ⌊b⌋₊).filter (fun p : ℕ ↦ b / (1 + 1 / H) < (p : ℝ)),
          (1 / (p : ℝ))) ≤ C / Real.log b) ∧
    (∃ C > (0 : ℝ), ∃ C₀ > 0, ∀ z ≥ (1 : ℝ), ∀ y ≥ (2 : ℝ),
        (((Finset.Icc 1 ⌊z⌋₊).filter
          (fun n ↦ (RandomMultiplicative.largestPrimeFactor n : ℝ) ≤ y)).card : ℝ) ≤
          C₀ * z * (Real.log y) ^ C * Real.exp (-(Real.log z) / (2 * Real.log y))) :=
  ⟨lemma_arithmetic_mertens_sum, lemma_arithmetic_prod_one_add_inv,
    lemma_arithmetic_prod_inv_one_sub_inv, lemma_arithmetic_short_interval_prime_sum,
    lemma_arithmetic_smooth_count⟩

end Papers.arxiv_2608_21354
