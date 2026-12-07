module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alois Schiessl, "A fixed point iteration
   method for the arctangent with any odd order of convergence based on sine and cosine",
   arXiv:2605.06698 (v2), https://arxiv.org/abs/2605.06698v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_06698.FixedPointMap
public import Papers.arxiv_2605_06698.ConvergenceOrder
public import PaperLib.Analysis.SpecialFunctions.MachinFormula
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Practical Computation, Machin-Like Formulas, and Quintic $\pi/4$ Evaluation

Formalization of Section 3 of Alois Schiessl,
*"A fixed point iteration method for the arctangent with any odd order of convergence based on
sine and cosine"* (`arXiv:2605.06698v2`).

## Main declarations

- `Papers.arxiv_2605_06698.eventually_dist_succ_lt`,
  `Papers.arxiv_2605_06698.exists_dist_succ_lt`: asymptotic validity and finite termination of
  the stopping criterion $|x_{n+1} - x_n| < \varepsilon$ for any convergent fixed-point sequence.
- `Papers.arxiv_2605_06698.unitFractionRatio`,
  `Papers.arxiv_2605_06698.unitFractionFixedPointMap`, and
  `Papers.arxiv_2605_06698.unitFractionFixedPointMap_iterate_eq`: integer-cleared unit-fraction
  specialization $t = 1/q$ ($q \in \mathbb{N}_{>0}$) and agreement of its iterates with
  `fixedPointSeq`.
- `Papers.arxiv_2605_06698.tendsto_machin_combination`,
  `Papers.arxiv_2605_06698.tendsto_isMachinRelation_combination`, and
  `Papers.arxiv_2605_06698.tendsto_isMachinRelation_fixedPoint`: convergence of integer linear
  combinations of fixed-point iterates to $\pi/4$ for any `Real.IsMachinRelation`.
- `Papers.arxiv_2605_06698.isMachinRelation_one_term`,
  `Papers.arxiv_2605_06698.isMachinRelation_one_term_unique`,
  `Papers.arxiv_2605_06698.machin_one_term`: the unique 1-term Machin-like formula
  $\pi/4 = \arctan(1)$ and proof of uniqueness among 1-term integer-reciprocal formulas.
- `Papers.arxiv_2605_06698.isMachinRelation_euler`, `Papers.arxiv_2605_06698.euler_two_term`,
  `Papers.arxiv_2605_06698.isMachinRelation_hermann`,
  `Papers.arxiv_2605_06698.hermann_two_term`,
  `Papers.arxiv_2605_06698.hutton_from_euler_hermann`,
  `Papers.arxiv_2605_06698.isMachinRelation_hutton`,
  `Papers.arxiv_2605_06698.hutton_two_term`,
  `Papers.arxiv_2605_06698.isMachinRelation_machin`, and
  `Papers.arxiv_2605_06698.machin_two_term`: Störmer's four 2-term Machin-like formulas for
  $\pi/4$ (reusing `Real.IsMachinRelation`, `Real.isMachinRelation_euler`, and
  `Real.isMachinRelation_machin` from `PaperLib.Analysis.SpecialFunctions.MachinFormula`),
  together with their explicit fixed-point operators.
- `Papers.arxiv_2605_06698.pi_div_four_quintic_step_bound`: quintic contraction bound
  $|T_{1,2}(x) - \pi/4| \le |x - \pi/4|^5$ for $|x - \pi/4| \le 1/4$.
- `Papers.arxiv_2605_06698.pi_div_four_eight_steps_precision`,
  `Papers.arxiv_2605_06698.pi_div_four_eight_steps_stopping_criterion`: certification that
  starting from $x_0 = 0.7853981633975$, eight iterations of $T_{1,2}$ approximate $\pi/4$ to
  well over one million decimal digits ($< 10^{-1000000}$) and satisfy the stopping criterion
  $|x_8 - x_7| < 10^{-1000000}$.

## Source correspondence

- Section 3 (`fixedpoint_arctan.tex`, lines 540–588 / 1427–1474): iteration sequence and
  termination criterion $|x_{n+1} - x_n| < \varepsilon$.
- Section 3.1 (`fixedpoint_arctan.tex`, lines 589–609 / 1475–1506): Machin-like identities and
  unit-fraction specialization $t = 1/q$.
- Section 3.1.1 (`fixedpoint_arctan.tex`, lines 610–626 / 1507–1523): unique 1-term formula
  $\pi/4 = \arctan(1)$ ($q = 1$).
- Section 3.1.2 (`fixedpoint_arctan.tex`, lines 627–719 / 1524–1618): Störmer's four 2-term
  formulas (Euler, Hermann, Hutton, Machin) and explicit operators for $q \in \{2,3,7,5,239\}$.
- Section 3.2 (`fixedpoint_arctan.tex`, lines 720–871 / 1619–1794): quintic ($q = 1, P = 2$)
  computation of over one million digits of $\pi/4$ in 8 steps from $x_0 = 0.7853981633975$.

## Formalization Notes

None in this module (see `HigherDerivatives.lean` and `README.md#formalization-notes` for the
$k = 0$ index bound in
Theorem (b)).

## Formalization notes

- Following the paper's 1-indexed convention $q \in \mathbb{N} = \{1, 2, \dots\}$ for unit
  fractions $t = 1/q$ (`fixedpoint_arctan.tex`, lines 592 and 1483), positivity is stated
  explicitly as `0 < q`.
- Minor typographical slips occur in intermediate displays in `fixedpoint_arctan.tex`: English
  line 655 prints `\sin(x_{n-})` for `\sin(x_n)`, and the German translation prints
  $q\sin x_n + \cos x_n$ (line 1502), $x_n + \sum$ (line 1519), and $-\frac{1}{3}(\dots)^3$
  (line 1670) where the surrounding displays and English text (lines 607, 623, and 770) have the
  correct signs.
-/

public section

namespace Papers.arxiv_2605_06698

open Finset Filter Real Topology

/-! ### Section 3.0: Stopping criterion -/

/-- If the fixed-point iteration sequence $x_n = T_{t,P}^n(x_0)$ converges to $L$, then for every
$\varepsilon > 0$ the stopping criterion $|x_{n+1} - x_n| < \varepsilon$ holds for all
sufficiently large $n$. -/
theorem eventually_dist_succ_lt {t : ℝ} {P : ℕ} {x₀ L ε : ℝ}
    (hconv : Tendsto (fixedPointSeq t P x₀) atTop (𝓝 L)) (hε : 0 < ε) :
    ∀ᶠ n in atTop, |fixedPointSeq t P x₀ (n + 1) - fixedPointSeq t P x₀ n| < ε := by
  have hsucc : Tendsto (fun n ↦ fixedPointSeq t P x₀ (n + 1)) atTop (𝓝 L) :=
    (tendsto_add_atTop_iff_nat 1).2 hconv
  have hdiff :
      Tendsto (fun n ↦ fixedPointSeq t P x₀ (n + 1) - fixedPointSeq t P x₀ n)
        atTop (𝓝 (L - L)) :=
    hsucc.sub hconv
  rw [sub_self] at hdiff
  have habs :
      Tendsto (fun n ↦ |fixedPointSeq t P x₀ (n + 1) - fixedPointSeq t P x₀ n|)
        atTop (𝓝 0) := by
    simpa [Real.norm_eq_abs] using hdiff.norm
  exact habs.eventually (Iio_mem_nhds hε)

/-- Under the hypotheses of `eventually_dist_succ_lt`, the stopping criterion
$|x_{n+1} - x_n| < \varepsilon$ is satisfied in finitely many iterations. -/
theorem exists_dist_succ_lt {t : ℝ} {P : ℕ} {x₀ L ε : ℝ}
    (hconv : Tendsto (fixedPointSeq t P x₀) atTop (𝓝 L)) (hε : 0 < ε) :
    ∃ n : ℕ, |fixedPointSeq t P x₀ (n + 1) - fixedPointSeq t P x₀ n| < ε :=
  (eventually_dist_succ_lt hconv hε).exists

/-! ### Section 3.1: Unit-fraction specialization $t = 1/q$ and Machin-like combinations -/

/-- Integer-cleared trigonometric quotient for $t = 1/q$ ($q \in \mathbb{N}$):
$$f_{1/q}(x) = \frac{q\sin(x) - \cos(x)}{q\cos(x) + \sin(x)}.$$ -/
noncomputable def unitFractionRatio (q : ℕ) (x : ℝ) : ℝ :=
  (q * Real.sin x - Real.cos x) / (q * Real.cos x + Real.sin x)

/-- Unit-fraction fixed-point operator for $\arctan(1/q)$ ($q \in \mathbb{N}$, $P \in \mathbb{N}$):
$$T_{1/q, P}(x) = x - \sum_{k=1}^{P} \frac{(-1)^{k-1}}{2k-1}
  \left(\frac{q\sin(x) - \cos(x)}{q\cos(x) + \sin(x)}\right)^{2k-1}.$$ -/
noncomputable def unitFractionFixedPointMap (q P : ℕ) (x : ℝ) : ℝ :=
  x - ∑ k ∈ Finset.Icc 1 P,
    ((-1 : ℝ) ^ (k - 1) / (2 * k - 1 : ℝ)) * unitFractionRatio q x ^ (2 * k - 1)

lemma unitFractionRatio_def (q : ℕ) (x : ℝ) :
    unitFractionRatio q x = (q * Real.sin x - Real.cos x) / (q * Real.cos x + Real.sin x) :=
  (rfl)

lemma unitFractionFixedPointMap_def (q P : ℕ) (x : ℝ) :
    unitFractionFixedPointMap q P x =
      x - ∑ k ∈ Finset.Icc 1 P,
        ((-1 : ℝ) ^ (k - 1) / (2 * k - 1 : ℝ)) * unitFractionRatio q x ^ (2 * k - 1) :=
  (rfl)

/-- For every positive integer $q > 0$, clearing the denominator $q$ identifies
`unitFractionRatio q x` with `innerRatio (1 / q) x`. -/
theorem unitFractionRatio_eq {q : ℕ} (hq : 0 < q) (x : ℝ) :
    unitFractionRatio q x = innerRatio (1 / (q : ℝ)) x := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
  rw [unitFractionRatio_def, innerRatio_def]
  field_simp [hq0]

/-- For every positive integer $q > 0$, `unitFractionFixedPointMap q P` agrees pointwise with
`fixedPointMap (1 / q) P`. -/
theorem unitFractionFixedPointMap_eq {q : ℕ} (hq : 0 < q) (P : ℕ) (x : ℝ) :
    unitFractionFixedPointMap q P x = fixedPointMap (1 / (q : ℝ)) P x := by
  rw [unitFractionFixedPointMap_def, fixedPointMap_def]
  simp_rw [unitFractionRatio_eq hq]

/-- For every $q > 0$, iterates of `unitFractionFixedPointMap q P` coincide with `fixedPointSeq`
at parameter $t = 1/q$. -/
theorem unitFractionFixedPointMap_iterate_eq {q : ℕ} (hq : 0 < q) (P : ℕ) (x₀ : ℝ) (n : ℕ) :
    (unitFractionFixedPointMap q P)^[n] x₀ = fixedPointSeq (1 / (q : ℝ)) P x₀ n := by
  have hfun : unitFractionFixedPointMap q P = fixedPointMap (1 / (q : ℝ)) P :=
    funext (unitFractionFixedPointMap_eq hq P)
  rw [hfun, fixedPointSeq_apply]

/-- Fixed-point property at $\arctan(1/q)$ for every $q > 0$:
$T_{1/q, P}(\arctan(1/q)) = \arctan(1/q)$. -/
theorem unitFractionFixedPointMap_arctan {q : ℕ} (hq : 0 < q) (P : ℕ) :
    unitFractionFixedPointMap q P (Real.arctan (1 / (q : ℝ))) = Real.arctan (1 / (q : ℝ)) := by
  rw [unitFractionFixedPointMap_eq hq, fixedPointMap_arctan]

@[simp]
theorem unitFractionFixedPointMap_arctan_inv {q : ℕ} (hq : 0 < q) (P : ℕ) :
    unitFractionFixedPointMap q P (Real.arctan (q : ℝ)⁻¹) = Real.arctan (q : ℝ)⁻¹ := by
  simpa only [one_div] using unitFractionFixedPointMap_arctan hq P

/-- Given a Machin-like representation
$\frac{\pi}{4} = \sum_{i \in s} a_i \arctan(1 / b_i)$ with integer weights $a_i \in \mathbb{Z}$
and sequences $x_i(n) \to \arctan(1 / b_i)$, the linear combination
$\sum_{i \in s} a_i x_i(n)$ converges to $\pi / 4$. -/
theorem tendsto_machin_combination {ι : Type*} (s : Finset ι) (a : ι → ℤ) (b : ι → ℕ)
    (x : ι → ℕ → ℝ)
    (hmachin : Real.pi / 4 = ∑ i ∈ s, (a i : ℝ) * Real.arctan (1 / (b i : ℝ)))
    (hconv : ∀ i ∈ s, Tendsto (x i) atTop (𝓝 (Real.arctan (1 / (b i : ℝ))))) :
    Tendsto (fun n ↦ ∑ i ∈ s, (a i : ℝ) * x i n) atTop (𝓝 (Real.pi / 4)) := by
  classical
  suffices h :
      Tendsto (fun n ↦ ∑ i ∈ s, (a i : ℝ) * x i n) atTop
        (𝓝 (∑ i ∈ s, (a i : ℝ) * Real.arctan (1 / (b i : ℝ)))) by
    rwa [← hmachin] at h
  clear hmachin
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact ((hconv i (Finset.mem_insert_self i s)).const_mul (a i : ℝ)).add
      (ih fun j hj ↦ hconv j (Finset.mem_insert_of_mem hj))

/-- Version of `tendsto_machin_combination` on `Real.IsMachinRelation` from
`PaperLib.Analysis.SpecialFunctions.MachinFormula`. -/
theorem tendsto_isMachinRelation_combination {ι : Type*} [Fintype ι]
    {a : ι → ℤ} {b : ι → ℕ} (hmachin : Real.IsMachinRelation a b) (x : ι → ℕ → ℝ)
    (hconv : ∀ i, Tendsto (x i) atTop (𝓝 (Real.arctan (1 / (b i : ℝ))))) :
    Tendsto (fun n ↦ ∑ i, (a i : ℝ) * x i n) atTop (𝓝 (Real.pi / 4)) :=
  tendsto_machin_combination Finset.univ a b x hmachin.sum_eq_pi_div_four.symm fun i _ ↦ hconv i

/-- For any Machin-like relation `Real.IsMachinRelation a b` and $P \ge 1$, there exist
neighborhood radii $\delta_i > 0$ around $\arctan(1/b_i)$ such that iterating the unit-fraction
operators $T_{1/b_i, P}$ from any starting tuple $x_0$ in $\prod_i \overline{B}(\arctan(1/b_i),
\delta_i)$ produces componentwise convergence of exact order $2P + 1$ and converges linearly in
combination $\sum_i a_i T_{1/b_i,P}^{[n]}(x_{0,i}) \to \pi/4$. -/
theorem tendsto_isMachinRelation_fixedPoint {ι : Type*} [Fintype ι]
    {a : ι → ℤ} {b : ι → ℕ} (hmachin : Real.IsMachinRelation a b) {P : ℕ} (hP : 1 ≤ P) :
    ∃ δ : ι → ℝ, (∀ i, 0 < δ i) ∧
      ∀ x₀ : ι → ℝ, (∀ i, x₀ i ∈ Metric.closedBall (Real.arctan (1 / (b i : ℝ))) (δ i)) →
        (∀ i,
          Tendsto (fun n ↦ (unitFractionFixedPointMap (b i) P)^[n] (x₀ i)) atTop
            (𝓝 (Real.arctan (1 / (b i : ℝ))))) ∧
        (∀ i, x₀ i ≠ Real.arctan (1 / (b i : ℝ)) →
          Tendsto
            (fun n ↦
              ((unitFractionFixedPointMap (b i) P)^[n + 1] (x₀ i) -
                Real.arctan (1 / (b i : ℝ))) /
              ((unitFractionFixedPointMap (b i) P)^[n] (x₀ i) -
                Real.arctan (1 / (b i : ℝ))) ^ (2 * P + 1))
            atTop (𝓝 ((-1 : ℝ) ^ P / (2 * P + 1 : ℝ)))) ∧
        Tendsto
          (fun n ↦ ∑ i, (a i : ℝ) * (unitFractionFixedPointMap (b i) P)^[n] (x₀ i))
          atTop (𝓝 (Real.pi / 4)) := by
  have hterm :
      ∀ i : ι, ∃ δi : ℝ, 0 < δi ∧
        ∀ x₀i ∈ Metric.closedBall (Real.arctan (1 / (b i : ℝ))) δi,
          Tendsto (fixedPointSeq (1 / (b i : ℝ)) P x₀i) atTop
            (𝓝 (Real.arctan (1 / (b i : ℝ)))) ∧
          (x₀i ≠ Real.arctan (1 / (b i : ℝ)) →
            Tendsto
              (fun n ↦
                (fixedPointSeq (1 / (b i : ℝ)) P x₀i (n + 1) -
                  Real.arctan (1 / (b i : ℝ))) /
                (fixedPointSeq (1 / (b i : ℝ)) P x₀i n -
                  Real.arctan (1 / (b i : ℝ))) ^ (2 * P + 1))
              atTop (𝓝 ((-1 : ℝ) ^ P / (2 * P + 1 : ℝ)))) := by
    intro i
    have hbi : (0 : ℝ) < 1 / (b i : ℝ) := one_div_pos.2 (Nat.cast_pos.2 (hmachin.pos i))
    obtain ⟨δi, hδi, _, hprop⟩ := theorem_c_convergence_order hbi hP
    exact ⟨δi, hδi, fun x₀i hx₀i ↦
      ⟨(hprop x₀i hx₀i).2.1, fun hne ↦ ((hprop x₀i hx₀i).2.2 hne).2.1⟩⟩
  choose δ hδ_pos hδ_prop using hterm
  refine ⟨δ, hδ_pos, fun x₀ hx₀ ↦ ?_⟩
  have hconv :
      ∀ i, Tendsto (fun n ↦ (unitFractionFixedPointMap (b i) P)^[n] (x₀ i)) atTop
        (𝓝 (Real.arctan (1 / (b i : ℝ)))) := by
    intro i
    simpa only [unitFractionFixedPointMap_iterate_eq (hmachin.pos i) P (x₀ i)] using
      (hδ_prop i (x₀ i) (hx₀ i)).1
  have hord :
      ∀ i, x₀ i ≠ Real.arctan (1 / (b i : ℝ)) →
        Tendsto
          (fun n ↦
            ((unitFractionFixedPointMap (b i) P)^[n + 1] (x₀ i) -
              Real.arctan (1 / (b i : ℝ))) /
            ((unitFractionFixedPointMap (b i) P)^[n] (x₀ i) -
              Real.arctan (1 / (b i : ℝ))) ^ (2 * P + 1))
          atTop (𝓝 ((-1 : ℝ) ^ P / (2 * P + 1 : ℝ))) := by
    intro i hne
    simpa only [unitFractionFixedPointMap_iterate_eq (hmachin.pos i) P (x₀ i)] using
      (hδ_prop i (x₀ i) (hx₀ i)).2 hne
  exact ⟨hconv, hord, tendsto_isMachinRelation_combination hmachin _ hconv⟩

/-! ### Section 3.1.1: 1-Term formula ($q = 1$) -/

private def gaussPowPair (b : ℕ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 =>
    let p := gaussPowPair b n
    ((b : ℤ) * p.1 - p.2, p.1 + (b : ℤ) * p.2)

private lemma gaussPowPair_complex (b n : ℕ) :
    ((b : ℂ) + Complex.I) ^ n =
      ((gaussPowPair b n).1 : ℂ) + ((gaussPowPair b n).2 : ℂ) * Complex.I := by
  induction n with
  | zero => simp [gaussPowPair]
  | succ n ih =>
    rw [pow_succ, ih, gaussPowPair]
    dsimp only
    push_cast
    calc
      (((gaussPowPair b n).1 : ℂ) + ((gaussPowPair b n).2 : ℂ) * Complex.I) *
          ((b : ℂ) + Complex.I)
        = (b : ℂ) * ((gaussPowPair b n).1 : ℂ) - ((gaussPowPair b n).2 : ℂ) +
            (((gaussPowPair b n).1 : ℂ) + (b : ℂ) * ((gaussPowPair b n).2 : ℂ)) * Complex.I +
            ((gaussPowPair b n).2 : ℂ) * (Complex.I ^ 2 + 1) := by ring
      _ = ((b : ℂ) * ((gaussPowPair b n).1 : ℂ) - ((gaussPowPair b n).2 : ℂ)) +
            (((gaussPowPair b n).1 : ℂ) + (b : ℂ) * ((gaussPowPair b n).2 : ℂ)) * Complex.I := by
          rw [Complex.I_sq]
          ring

private lemma gaussPowPair_sq_sum (b n : ℕ) :
    (gaussPowPair b n).1 ^ 2 + (gaussPowPair b n).2 ^ 2 = ((b : ℤ) ^ 2 + 1) ^ n := by
  induction n with
  | zero => simp [gaussPowPair]
  | succ n ih =>
    rw [gaussPowPair]
    dsimp only
    calc
      ((b : ℤ) * (gaussPowPair b n).1 - (gaussPowPair b n).2) ^ 2 +
          ((gaussPowPair b n).1 + (b : ℤ) * (gaussPowPair b n).2) ^ 2
        = ((b : ℤ) ^ 2 + 1) * ((gaussPowPair b n).1 ^ 2 + (gaussPowPair b n).2 ^ 2) := by ring
      _ = ((b : ℤ) ^ 2 + 1) ^ n * ((b : ℤ) ^ 2 + 1) := by rw [ih, mul_comm]
      _ = ((b : ℤ) ^ 2 + 1) ^ (n + 1) := (pow_succ _ _).symm

private lemma dvd_gaussPowPair_eval_sub (b : ℕ) {p : ℤ} (hp : p ∣ (b : ℤ) ^ 2 + 1) (n : ℕ) :
    p ∣ (gaussPowPair b n).1 + (b : ℤ) * (gaussPowPair b n).2 - (2 * (b : ℤ)) ^ n := by
  induction n with
  | zero => simp [gaussPowPair]
  | succ n ih =>
    rw [gaussPowPair, pow_succ]
    dsimp only
    have hsplit :
        ((b : ℤ) * (gaussPowPair b n).1 - (gaussPowPair b n).2 +
            (b : ℤ) * ((gaussPowPair b n).1 + (b : ℤ) * (gaussPowPair b n).2) -
            (2 * (b : ℤ)) ^ n * (2 * (b : ℤ))) =
          (2 * (b : ℤ)) *
            ((gaussPowPair b n).1 + (b : ℤ) * (gaussPowPair b n).2 - (2 * (b : ℤ)) ^ n) -
            ((b : ℤ) ^ 2 + 1) * (gaussPowPair b n).2 := by
      ring
    rw [hsplit]
    exact dvd_sub (dvd_mul_of_dvd_right ih _) (dvd_mul_of_dvd_left hp _)

/-- The unique 1-term Machin-like formula: $\pi / 4 = \arctan(1)$. -/
theorem machin_one_term : Real.pi / 4 = Real.arctan 1 :=
  Real.arctan_one.symm

/-- `Real.IsMachinRelation` instance for the 1-term formula $\pi / 4 = \arctan(1)$. -/
theorem isMachinRelation_one_term : Real.IsMachinRelation ![1] ![1] := by
  rw [Real.isMachinRelation_iff]
  refine ⟨fun i ↦ by fin_cases i; norm_num, ?_⟩
  simp [Real.arctan_one]

/-- **Uniqueness of the 1-term Machin-like formula**: $\pi / 4 = \arctan(1)$ is the unique
1-term Machin-like identity $a \arctan(1 / b) = \pi / 4$ with $a \in \mathbb{Z}$ and
$b \in \mathbb{N}_{>0}$. -/
theorem isMachinRelation_one_term_unique {a : ℤ} {b : ℕ}
    (h : Real.IsMachinRelation (![a] : Fin 1 → ℤ) (![b] : Fin 1 → ℕ)) :
    a = 1 ∧ b = 1 := by
  have hb_pos : 0 < b := by simpa using h.pos 0
  have hsum : (a : ℝ) * Real.arctan (1 / (b : ℝ)) = Real.pi / 4 := by
    simpa using h.sum_eq_pi_div_four
  have ha_pos : 0 < a := by
    have harctan_pos : 0 < Real.arctan (1 / (b : ℝ)) :=
      Real.arctan_pos.2 (one_div_pos.2 (Nat.cast_pos.2 hb_pos))
    have hpi_pos : 0 < Real.pi / 4 := by positivity
    by_contra ha_le
    have ha_nonpos : (a : ℝ) ≤ 0 := Int.cast_nonpos.2 (not_lt.1 ha_le)
    nlinarith
  set m : ℕ := a.toNat
  have hm_cast : (m : ℤ) = a := Int.toNat_of_nonneg ha_pos.le
  have hm_pos : 0 < m := by omega
  have hb_eq_one : b = 1 := by
    by_contra hb_ne
    have hb2 : 2 ≤ b := by omega
    have hunit :
        (((b : ℂ) + Complex.I) / (‖(b : ℂ) + Complex.I‖ : ℂ)) ^ (m : ℤ) =
          ((1 : ℂ) + Complex.I) / (‖(1 : ℂ) + Complex.I‖ : ℂ) := by
      have hL := Real.exp_I_mul_sum_arctan_one_div (a := ![a]) (b := ![b])
        (fun i ↦ by fin_cases i; exact hb_pos)
      have hR := Real.complex_unitPhase_add_I_eq_exp_arctan (x := 1) zero_lt_one
      simp only [Fin.sum_univ_one, Matrix.cons_val_zero, Fin.prod_univ_one] at hL
      have hL' :
          Complex.exp (Complex.I * (((a : ℝ) * Real.arctan (1 / (b : ℝ)) : ℝ) : ℂ)) =
            (((b : ℂ) + Complex.I) / (‖(b : ℂ) + Complex.I‖ : ℂ)) ^ a := by
        simpa using hL
      rw [hsum] at hL'
      simp only [Complex.ofReal_one, one_div, inv_one, Real.arctan_one] at hR
      rw [hm_cast]
      exact hL'.symm.trans hR.symm
    rw [zpow_natCast, div_pow] at hunit
    have hb_norm_ne : (‖(b : ℂ) + Complex.I‖ : ℂ) ^ m ≠ 0 := by
      refine pow_ne_zero m (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 ?_))
      intro h0
      have him := congrArg Complex.im h0
      norm_num at him
    have h1_norm_ne : (‖(1 : ℂ) + Complex.I‖ : ℂ) ≠ 0 := by
      refine Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 ?_)
      intro h0
      have him := congrArg Complex.im h0
      norm_num at him
    have hcross :
        ((b : ℂ) + Complex.I) ^ m * (‖(1 : ℂ) + Complex.I‖ : ℂ) =
          ((1 : ℂ) + Complex.I) * (‖(b : ℂ) + Complex.I‖ : ℂ) ^ m :=
      (div_eq_div_iff hb_norm_ne h1_norm_ne).1 hunit
    rw [gaussPowPair_complex b m, ← Complex.ofReal_pow] at hcross
    have hc_eq :
        (((gaussPowPair b m).1 : ℂ) + ((gaussPowPair b m).2 : ℂ) * Complex.I) *
            (‖(1 : ℂ) + Complex.I‖ : ℂ) =
          ((((gaussPowPair b m).1 : ℝ) * ‖(1 : ℂ) + Complex.I‖ : ℝ) : ℂ) +
            ((((gaussPowPair b m).2 : ℝ) * ‖(1 : ℂ) + Complex.I‖ : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    have hr_eq :
        ((1 : ℂ) + Complex.I) * ((‖(b : ℂ) + Complex.I‖ ^ m : ℝ) : ℂ) =
          ((‖(b : ℂ) + Complex.I‖ ^ m : ℝ) : ℂ) +
            ((‖(b : ℂ) + Complex.I‖ ^ m : ℝ) : ℂ) * Complex.I := by
      ring
    rw [hc_eq, hr_eq] at hcross
    have hre' :
        ((gaussPowPair b m).1 : ℝ) * ‖(1 : ℂ) + Complex.I‖ = ‖(b : ℂ) + Complex.I‖ ^ m := by
      have hre := congrArg Complex.re hcross
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im] at hre
      linarith
    have him' :
        ((gaussPowPair b m).2 : ℝ) * ‖(1 : ℂ) + Complex.I‖ = ‖(b : ℂ) + Complex.I‖ ^ m := by
      have him := congrArg Complex.im hcross
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im] at him
      linarith
    have h1_norm_pos : 0 < ‖(1 : ℂ) + Complex.I‖ := by
      refine norm_pos_iff.2 fun h0 ↦ ?_
      have h0im := congrArg Complex.im h0
      norm_num at h0im
    have hre_im : (gaussPowPair b m).1 = (gaussPowPair b m).2 :=
      Int.cast_injective (mul_right_cancel₀ h1_norm_pos.ne' (hre'.trans him'.symm))
    set u : ℤ := (gaussPowPair b m).1
    have hnorm_sq : 2 * u ^ 2 = ((b : ℤ) ^ 2 + 1) ^ m := by
      have hs := gaussPowPair_sq_sum b m
      rw [← hre_im] at hs
      linarith
    rcases Nat.even_or_odd b with ⟨k, hk⟩ | ⟨k, hk⟩
    · have heven : Even (2 * u ^ 2) := ⟨u ^ 2, by ring⟩
      have hodd_base : Odd ((b : ℤ) ^ 2 + 1) := by
        have hbk : (b : ℤ) = 2 * (k : ℤ) := by exact_mod_cast (by omega : b = 2 * k)
        refine ⟨2 * (k : ℤ) ^ 2, ?_⟩
        rw [hbk]
        ring
      have hodd_pow : Odd (((b : ℤ) ^ 2 + 1) ^ m) := hodd_base.pow
      rw [← hnorm_sq] at hodd_pow
      exact (Int.not_even_iff_odd.2 hodd_pow) heven
    · set M : ℕ := (b ^ 2 + 1) / 2
      have hM_eq : 2 * M = b ^ 2 + 1 := by
        have hk2 : b ^ 2 + 1 = 2 * (2 * k ^ 2 + 2 * k + 1) := by
          rw [hk]
          ring
        omega
      have hM_odd : M % 2 = 1 := by
        have hk2 : b ^ 2 + 1 = 2 * (2 * k ^ 2 + 2 * k + 1) := by
          rw [hk]
          ring
        have hMeq' : M = 2 * k ^ 2 + 2 * k + 1 := by omega
        omega
      have hk_pos : 1 ≤ k := by omega
      have hM_gt : 1 < M := by
        have : 3 ≤ b := by omega
        nlinarith
      set p : ℕ := M.minFac
      have hp_prime : Nat.Prime p := Nat.minFac_prime hM_gt.ne'
      have hp_dvd_M : p ∣ M := Nat.minFac_dvd M
      have hp_ne_two : p ≠ 2 := by
        intro hp2
        rw [hp2] at hp_dvd_M
        omega
      have hp_dvd_b2 : (p : ℤ) ∣ (b : ℤ) ^ 2 + 1 := by
        have hp_nat : p ∣ b ^ 2 + 1 := hM_eq ▸ dvd_mul_of_dvd_right hp_dvd_M 2
        exact_mod_cast hp_nat
      have hp_dvd_2u2_nat : p ∣ 2 * u.natAbs ^ 2 := by
        have hnat_eq : 2 * u.natAbs ^ 2 = (b ^ 2 + 1) ^ m := by
          have hcast : ((2 * u.natAbs ^ 2 : ℕ) : ℤ) = (((b ^ 2 + 1) ^ m : ℕ) : ℤ) := by
            push_cast
            rw [sq_abs, hnorm_sq]
          exact Int.ofNat.inj hcast
        rw [hnat_eq]
        exact dvd_pow (hM_eq ▸ dvd_mul_of_dvd_right hp_dvd_M 2) hm_pos.ne'
      have hp_dvd_u : (p : ℤ) ∣ u := by
        have hp_nat : p ∣ u.natAbs := by
          rcases hp_prime.dvd_mul.1 hp_dvd_2u2_nat with hp2 | hpu2
          · exact False.elim (hp_ne_two ((Nat.dvd_prime Nat.prime_two).1 hp2 |>.resolve_left
              hp_prime.ne_one))
          · exact hp_prime.dvd_of_dvd_pow hpu2
        exact Int.natCast_dvd.2 hp_nat
      have hp_dvd_eval : (p : ℤ) ∣ (gaussPowPair b m).1 + (b : ℤ) * (gaussPowPair b m).2 := by
        rw [← hre_im]
        change (p : ℤ) ∣ u + (b : ℤ) * u
        have hfac : u + (b : ℤ) * u = u * (1 + (b : ℤ)) := by ring
        rw [hfac]
        exact dvd_mul_of_dvd_left hp_dvd_u _
      have hp_dvd_2bm : (p : ℤ) ∣ (2 * (b : ℤ)) ^ m := by
        have hdiff := dvd_gaussPowPair_eval_sub b hp_dvd_b2 m
        have hsub' := dvd_sub hp_dvd_eval hdiff
        simpa using hsub'
      have hp_dvd_2b_nat : p ∣ 2 * b :=
        hp_prime.dvd_of_dvd_pow (by exact_mod_cast hp_dvd_2bm)
      have hp_dvd_b : p ∣ b := by
        rcases hp_prime.dvd_mul.1 hp_dvd_2b_nat with hp2 | hpb
        · exact False.elim (hp_ne_two ((Nat.dvd_prime Nat.prime_two).1 hp2 |>.resolve_left
            hp_prime.ne_one))
        · exact hpb
      have hp_dvd_one : p ∣ 1 := by
        have hpb2 : p ∣ b ^ 2 := dvd_pow hp_dvd_b (by norm_num)
        have hpb2_add : p ∣ b ^ 2 + 1 := by exact_mod_cast hp_dvd_b2
        exact (Nat.dvd_add_right hpb2).1 hpb2_add
      exact hp_prime.not_dvd_one hp_dvd_one
  subst hb_eq_one
  rw [Nat.cast_one, div_one, Real.arctan_one] at hsum
  have ha_eq : (a : ℝ) = 1 := by
    have hpi_ne : Real.pi / 4 ≠ 0 := by positivity
    have hmul : (a : ℝ) * (Real.pi / 4) = 1 * (Real.pi / 4) := by linarith
    exact mul_right_cancel₀ hpi_ne hmul
  exact ⟨by exact_mod_cast ha_eq, rfl⟩

/-- Specialization of the trigonometric quotient at $q = 1$:
$$f_1(x) = \frac{\sin(x) - \cos(x)}{\sin(x) + \cos(x)}.$$ -/
theorem unitFractionRatio_one (x : ℝ) :
    unitFractionRatio 1 x = (Real.sin x - Real.cos x) / (Real.sin x + Real.cos x) := by
  rw [unitFractionRatio_def]
  simp [add_comm]

/-- Specialization of the fixed-point operator at $q = 1$:
$$T_{1, P}(x) = x - \sum_{k=1}^{P} \frac{(-1)^{k-1}}{2k-1}
  \left(\frac{\sin(x) - \cos(x)}{\sin(x) + \cos(x)}\right)^{2k-1}.$$ -/
theorem unitFractionFixedPointMap_one (P : ℕ) (x : ℝ) :
    unitFractionFixedPointMap 1 P x =
      x - ∑ k ∈ Finset.Icc 1 P,
        ((-1 : ℝ) ^ (k - 1) / (2 * k - 1 : ℝ)) *
          ((Real.sin x - Real.cos x) / (Real.sin x + Real.cos x)) ^ (2 * k - 1) := by
  rw [unitFractionFixedPointMap_def]
  simp_rw [unitFractionRatio_one]

/-! ### Section 3.1.2: Störmer's four 2-Term Machin-like formulas -/

/-- `Real.IsMachinRelation` instance for Euler's 2-term formula (reused from
`PaperLib.Analysis.SpecialFunctions.MachinFormula`). -/
theorem isMachinRelation_euler : Real.IsMachinRelation ![1, 1] ![2, 3] :=
  Real.isMachinRelation_euler

/-- Euler's 2-term Machin-like formula (1738):
$$\frac{\pi}{4} = \arctan\left(\frac{1}{2}\right) + \arctan\left(\frac{1}{3}\right).$$ -/
theorem euler_two_term : Real.pi / 4 = Real.arctan (1 / 2) + Real.arctan (1 / 3) := by
  have hsum := Real.isMachinRelation_euler.sum_eq_pi_div_four
  norm_num [Fin.sum_univ_two] at hsum
  exact hsum.symm

/-- Hermann's 2-term Machin-like formula (1706):
$$\frac{\pi}{4} = 2\arctan\left(\frac{1}{2}\right) - \arctan\left(\frac{1}{7}\right).$$ -/
theorem hermann_two_term : Real.pi / 4 = 2 * Real.arctan (1 / 2) - Real.arctan (1 / 7) := by
  have h1 : 2 * Real.arctan (1 / 2) = Real.arctan (4 / 3) := by
    have hsum := Real.arctan_add (by norm_num : (1 / 2 : ℝ) * (1 / 2) < 1)
    norm_num at hsum
    linarith
  have h2 : Real.pi / 4 + Real.arctan (1 / 7) = Real.arctan (4 / 3) := by
    rw [← Real.arctan_one, Real.arctan_add (by norm_num : (1 : ℝ) * (1 / 7) < 1)]
    norm_num
  linarith

/-- `Real.IsMachinRelation` instance for Hermann's 2-term formula. -/
theorem isMachinRelation_hermann : Real.IsMachinRelation ![2, -1] ![2, 7] := by
  rw [Real.isMachinRelation_iff]
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, ?_⟩
  norm_num [Fin.sum_univ_two]
  linarith [hermann_two_term]

/-- Linear derivation of Hutton's formula from Euler's and Hermann's formulas:
$2(\arctan(1/2) + \arctan(1/3)) - (2\arctan(1/2) - \arctan(1/7)) =
2\arctan(1/3) + \arctan(1/7)$. -/
theorem hutton_from_euler_hermann
    (heuler : Real.pi / 4 = Real.arctan (1 / 2) + Real.arctan (1 / 3))
    (hhermann : Real.pi / 4 = 2 * Real.arctan (1 / 2) - Real.arctan (1 / 7)) :
    Real.pi / 4 = 2 * Real.arctan (1 / 3) + Real.arctan (1 / 7) := by
  linarith

/-- Hutton's 2-term Machin-like formula (1776):
$$\frac{\pi}{4} = 2\arctan\left(\frac{1}{3}\right) + \arctan\left(\frac{1}{7}\right).$$ -/
theorem hutton_two_term : Real.pi / 4 = 2 * Real.arctan (1 / 3) + Real.arctan (1 / 7) :=
  hutton_from_euler_hermann euler_two_term hermann_two_term

/-- `Real.IsMachinRelation` instance for Hutton's 2-term formula. -/
theorem isMachinRelation_hutton : Real.IsMachinRelation ![2, 1] ![3, 7] := by
  rw [Real.isMachinRelation_iff]
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, ?_⟩
  norm_num [Fin.sum_univ_two]
  linarith [hutton_two_term]

/-- `Real.IsMachinRelation` instance for Machin's 2-term formula (reused from
`PaperLib.Analysis.SpecialFunctions.MachinFormula`). -/
theorem isMachinRelation_machin : Real.IsMachinRelation ![4, -1] ![5, 239] :=
  Real.isMachinRelation_machin

/-- Machin's 2-term formula (1706):
$$\frac{\pi}{4} = 4\arctan\left(\frac{1}{5}\right) - \arctan\left(\frac{1}{239}\right).$$ -/
theorem machin_two_term : Real.pi / 4 = 4 * Real.arctan (1 / 5) - Real.arctan (1 / 239) := by
  have hsum := Real.isMachinRelation_machin.sum_eq_pi_div_four
  norm_num [Fin.sum_univ_two] at hsum
  linarith

/-- Explicit fixed-point operator for $\arctan(1/2)$ ($q = 2$). -/
theorem unitFractionFixedPointMap_two (P : ℕ) (x : ℝ) :
    unitFractionFixedPointMap 2 P x =
      x - ∑ k ∈ Finset.Icc 1 P,
        ((-1 : ℝ) ^ (k - 1) / (2 * k - 1 : ℝ)) *
          ((2 * Real.sin x - Real.cos x) / (2 * Real.cos x + Real.sin x)) ^ (2 * k - 1) := by
  rw [unitFractionFixedPointMap_def, unitFractionRatio_def]
  norm_num

/-- Explicit fixed-point operator for $\arctan(1/3)$ ($q = 3$). -/
theorem unitFractionFixedPointMap_three (P : ℕ) (x : ℝ) :
    unitFractionFixedPointMap 3 P x =
      x - ∑ k ∈ Finset.Icc 1 P,
        ((-1 : ℝ) ^ (k - 1) / (2 * k - 1 : ℝ)) *
          ((3 * Real.sin x - Real.cos x) / (3 * Real.cos x + Real.sin x)) ^ (2 * k - 1) := by
  rw [unitFractionFixedPointMap_def, unitFractionRatio_def]
  norm_num

/-- Explicit fixed-point operator for $\arctan(1/7)$ ($q = 7$). -/
theorem unitFractionFixedPointMap_seven (P : ℕ) (x : ℝ) :
    unitFractionFixedPointMap 7 P x =
      x - ∑ k ∈ Finset.Icc 1 P,
        ((-1 : ℝ) ^ (k - 1) / (2 * k - 1 : ℝ)) *
          ((7 * Real.sin x - Real.cos x) / (7 * Real.cos x + Real.sin x)) ^ (2 * k - 1) := by
  rw [unitFractionFixedPointMap_def, unitFractionRatio_def]
  norm_num

/-- Explicit fixed-point operator for $\arctan(1/5)$ ($q = 5$). -/
theorem unitFractionFixedPointMap_five (P : ℕ) (x : ℝ) :
    unitFractionFixedPointMap 5 P x =
      x - ∑ k ∈ Finset.Icc 1 P,
        ((-1 : ℝ) ^ (k - 1) / (2 * k - 1 : ℝ)) *
          ((5 * Real.sin x - Real.cos x) / (5 * Real.cos x + Real.sin x)) ^ (2 * k - 1) := by
  rw [unitFractionFixedPointMap_def, unitFractionRatio_def]
  norm_num

/-- Explicit fixed-point operator for $\arctan(1/239)$ ($q = 239$). -/
theorem unitFractionFixedPointMap_239 (P : ℕ) (x : ℝ) :
    unitFractionFixedPointMap 239 P x =
      x - ∑ k ∈ Finset.Icc 1 P,
        ((-1 : ℝ) ^ (k - 1) / (2 * k - 1 : ℝ)) *
          ((239 * Real.sin x - Real.cos x) / (239 * Real.cos x + Real.sin x)) ^ (2 * k - 1) := by
  rw [unitFractionFixedPointMap_def, unitFractionRatio_def]
  norm_num

/-! ### Section 3.2: Quintic ($q = 1, P = 2$) computation of $\pi/4$ -/

/-- Explicit expanded formula for $T_{1,2}(x)$ ($q = 1$, $P = 2$, convergence order $5$):
$$T_{1,2}(x) = x - \frac{\sin(x) - \cos(x)}{\sin(x) + \cos(x)}
  + \frac{1}{3}\left(\frac{\sin(x) - \cos(x)}{\sin(x) + \cos(x)}\right)^3.$$ -/
theorem unitFractionFixedPointMap_one_two (x : ℝ) :
    unitFractionFixedPointMap 1 2 x =
      x - (Real.sin x - Real.cos x) / (Real.sin x + Real.cos x) +
        (1 / 3) * ((Real.sin x - Real.cos x) / (Real.sin x + Real.cos x)) ^ 3 := by
  rw [unitFractionFixedPointMap_one]
  have hIcc : (Finset.Icc 1 2 : Finset ℕ) = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide)]
  norm_num
  ring

private lemma cos_ge_three_fourths {y : ℝ} (hy : |y| ≤ 1 / 4) : (3 / 4 : ℝ) ≤ Real.cos y := by
  have h1 : |y| ≤ 1 := by linarith
  have hcb := (abs_le.mp (Real.cos_bound h1)).1
  have hy2 : y ^ 2 ≤ 1 / 16 := by
    have hsq : |y| ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith [abs_nonneg y]
    rw [sq_abs] at hsq
    linarith
  have hy4 : |y| ^ 4 ≤ 1 / 256 := by
    have : |y| ^ 2 ≤ 1 / 16 := by nlinarith [abs_nonneg y]
    nlinarith [sq_nonneg (|y| ^ 2), abs_nonneg y]
  linarith

private lemma tan_pow_four_le {y : ℝ} (hy : |y| ≤ 1 / 4) :
    Real.tan y ^ 4 ≤ 5 * y ^ 4 := by
  have hcos : (3 / 4 : ℝ) ≤ Real.cos y := cos_ge_three_fourths hy
  have hcos_pos : 0 < Real.cos y := by linarith
  have hsin : |Real.sin y| ≤ |y| := Real.abs_sin_le_abs
  have htan_abs : |Real.tan y| ≤ (4 / 3) * |y| := by
    rw [Real.tan_eq_sin_div_cos, abs_div, abs_of_pos hcos_pos]
    calc
      |Real.sin y| / Real.cos y ≤ |y| / Real.cos y :=
        div_le_div_of_nonneg_right hsin hcos_pos.le
      _ ≤ |y| / (3 / 4) :=
        div_le_div_of_nonneg_left (abs_nonneg y) (by norm_num) hcos
      _ = (4 / 3) * |y| := by ring
  have hpow : |Real.tan y| ^ 4 ≤ ((4 / 3) * |y|) ^ 4 :=
    pow_le_pow_left₀ (abs_nonneg _) htan_abs 4
  have htan4 : Real.tan y ^ 4 = |Real.tan y| ^ 4 := by
    calc
      Real.tan y ^ 4 = (Real.tan y ^ 2) ^ 2 := by ring
      _ = (|Real.tan y| ^ 2) ^ 2 := by rw [sq_abs]
      _ = |Real.tan y| ^ 4 := by ring
  have hy4 : y ^ 4 = |y| ^ 4 := by
    calc
      y ^ 4 = (y ^ 2) ^ 2 := by ring
      _ = (|y| ^ 2) ^ 2 := by rw [sq_abs]
      _ = |y| ^ 4 := by ring
  rw [htan4, hy4]
  nlinarith [pow_nonneg (abs_nonneg y) 4]

private lemma quintic_error_hasDerivAt {y : ℝ} (hy : |y| ≤ 1 / 4) :
    HasDerivAt (fun z ↦ z - Real.tan z + (1 / 3) * Real.tan z ^ 3) (Real.tan y ^ 4) y := by
  have hcos_pos : 0 < Real.cos y := by linarith [cos_ge_three_fourths hy]
  have htan0 : HasDerivAt Real.tan (1 / Real.cos y ^ 2) y :=
    Real.hasDerivAt_tan hcos_pos.ne'
  have hsec : 1 / Real.cos y ^ 2 = 1 + Real.tan y ^ 2 := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hcos_pos.ne']
    nlinarith [Real.sin_sq_add_cos_sq y]
  have htan : HasDerivAt Real.tan (1 + Real.tan y ^ 2) y := hsec ▸ htan0
  have hφ :
      HasDerivAt (fun z ↦ z - Real.tan z + (1 / 3) * Real.tan z ^ 3)
        (1 - (1 + Real.tan y ^ 2) + (1 / 3) * (3 * Real.tan y ^ 2 * (1 + Real.tan y ^ 2))) y :=
    ((hasDerivAt_id y).fun_sub htan).fun_add ((htan.fun_pow 3).const_mul (1 / 3))
  refine hφ.congr_deriv ?_
  ring

private lemma quintic_error_bound {e : ℝ} (he : |e| ≤ 1 / 4) :
    |e - Real.tan e + (1 / 3) * Real.tan e ^ 3| ≤ |e| ^ 5 := by
  let D : Set ℝ := Set.Icc (-1 / 4) (1 / 4)
  let φ : ℝ → ℝ := fun y ↦ y - Real.tan y + (1 / 3) * Real.tan y ^ 3
  let g : ℝ → ℝ := fun y ↦ y ^ 5 - φ y
  have hD_conv : Convex ℝ D := convex_Icc (-1 / 4) (1 / 4)
  have hmem : ∀ y ∈ D, |y| ≤ 1 / 4 := fun y hy ↦ abs_le.2 ⟨by linarith [hy.1], hy.2⟩
  have hφ_deriv : ∀ y ∈ D, HasDerivAt φ (Real.tan y ^ 4) y :=
    fun y hy ↦ quintic_error_hasDerivAt (hmem y hy)
  have hg_deriv : ∀ y ∈ D, HasDerivAt g (5 * y ^ 4 - Real.tan y ^ 4) y := by
    intro y hy
    have hpow : HasDerivAt (fun z : ℝ ↦ z ^ 5) (5 * y ^ 4) y := by
      simpa using (hasDerivAt_id y).fun_pow 5
    exact hpow.fun_sub (hφ_deriv y hy)
  have hφ_mono : MonotoneOn φ D := by
    refine monotoneOn_of_deriv_nonneg hD_conv
      (fun y hy ↦ (hφ_deriv y hy).continuousAt.continuousWithinAt)
      (fun y hy ↦ (hφ_deriv y (interior_subset hy)).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ ?_)
    have hyD : y ∈ D := interior_subset hy
    rw [(hφ_deriv y hyD).deriv]
    positivity
  have hg_mono : MonotoneOn g D := by
    refine monotoneOn_of_deriv_nonneg hD_conv
      (fun y hy ↦ (hg_deriv y hy).continuousAt.continuousWithinAt)
      (fun y hy ↦ (hg_deriv y (interior_subset hy)).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ ?_)
    have hyD : y ∈ D := interior_subset hy
    rw [(hg_deriv y hyD).deriv]
    linarith [tan_pow_four_le (hmem y hyD)]
  have h0D : (0 : ℝ) ∈ D := ⟨by norm_num, by norm_num⟩
  have heD : e ∈ D := ⟨by linarith [(abs_le.mp he).1], (abs_le.mp he).2⟩
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hg0 : g 0 = 0 := by simp [g, hφ0]
  rcases le_total 0 e with he_nonneg | he_nonpos
  · have h1 : 0 ≤ φ e := hφ0 ▸ hφ_mono h0D heD he_nonneg
    have h2 : 0 ≤ e ^ 5 - φ e := hg0 ▸ hg_mono h0D heD he_nonneg
    rw [abs_of_nonneg h1, abs_of_nonneg he_nonneg]
    linarith
  · have h1 : φ e ≤ 0 := hφ0 ▸ hφ_mono heD h0D he_nonpos
    have h2 : e ^ 5 - φ e ≤ 0 := hg0 ▸ hg_mono heD h0D he_nonpos
    have he5 : |e| ^ 5 = -(e ^ 5) := by
      rw [abs_of_nonpos he_nonpos]
      ring
    rw [abs_of_nonpos h1, he5]
    linarith

/-- **Quintic convergence bound ($q = 1, P = 2$)**: whenever $|x - \pi/4| \le 1/4$, one step of
$T_{1,2}$ contracts the error by at least the fifth power:
$$|T_{1,2}(x) - \pi/4| \le |x - \pi/4|^5.$$ -/
theorem pi_div_four_quintic_step_bound {x : ℝ} (hx : |x - Real.pi / 4| ≤ 1 / 4) :
    |unitFractionFixedPointMap 1 2 x - Real.pi / 4| ≤ |x - Real.pi / 4| ^ 5 := by
  have h_eq :
      unitFractionFixedPointMap 1 2 x - Real.pi / 4 =
        (x - Real.pi / 4) - Real.tan (x - Real.pi / 4) +
          (1 / 3) * Real.tan (x - Real.pi / 4) ^ 3 := by
    have htan : (Real.sin x - Real.cos x) / (Real.sin x + Real.cos x) =
        Real.tan (x - Real.pi / 4) := by
      calc
        (Real.sin x - Real.cos x) / (Real.sin x + Real.cos x)
          = unitFractionRatio 1 x := (unitFractionRatio_one x).symm
        _ = innerRatio 1 x := by
          simpa using unitFractionRatio_eq (by omega : 0 < 1) x
        _ = Real.tan (x - Real.arctan 1) := innerRatio_eq_tan_sub_arctan 1 x
        _ = Real.tan (x - Real.pi / 4) := by rw [Real.arctan_one]
    rw [unitFractionFixedPointMap_one_two, htan]
    ring
  rw [h_eq]
  exact quintic_error_bound hx

/-- The starting value $x_0 = 0.7853981633975$ from Section 3.2 approximates $\pi/4$ to
strictly better than $10^{-13}$. -/
theorem pi_div_four_init_error :
    |(7853981633975 : ℝ) / 10 ^ 13 - Real.pi / 4| < (10 : ℝ)⁻¹ ^ 13 := by
  have hgt : (3.14159265358979323846 : ℝ) < Real.pi := Real.pi_gt_d20
  have hlt : Real.pi < (3.14159265358979323847 : ℝ) := Real.pi_lt_d20
  rw [abs_lt]
  constructor <;> linarith

/-- Inductive error propagation for $k$ iterations of $T_{1,2}$ starting from any $x_0$ with
$|x_0 - \pi/4| \le 1/4$:
$$|T_{1,2}^k(x_0) - \pi/4| \le |x_0 - \pi/4|^{5^k}.$$ -/
theorem pi_div_four_quintic_iterate_bound {x₀ : ℝ} (hx₀ : |x₀ - Real.pi / 4| ≤ 1 / 4) (k : ℕ) :
    |(unitFractionFixedPointMap 1 2)^[k] x₀ - Real.pi / 4| ≤ |x₀ - Real.pi / 4| ^ (5 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hr_nonneg : 0 ≤ |x₀ - Real.pi / 4| := abs_nonneg _
    have hr_le_one : |x₀ - Real.pi / 4| ≤ 1 := by linarith
    have hk_in : |(unitFractionFixedPointMap 1 2)^[k] x₀ - Real.pi / 4| ≤ 1 / 4 := by
      calc
        |(unitFractionFixedPointMap 1 2)^[k] x₀ - Real.pi / 4|
          ≤ |x₀ - Real.pi / 4| ^ (5 ^ k) := ih
        _ ≤ |x₀ - Real.pi / 4| ^ 1 :=
          pow_le_pow_of_le_one hr_nonneg hr_le_one (Nat.one_le_pow k 5 (by omega))
        _ = |x₀ - Real.pi / 4| := pow_one _
        _ ≤ 1 / 4 := hx₀
    calc
      |unitFractionFixedPointMap 1 2 ((unitFractionFixedPointMap 1 2)^[k] x₀) - Real.pi / 4|
        ≤ |(unitFractionFixedPointMap 1 2)^[k] x₀ - Real.pi / 4| ^ 5 :=
          pi_div_four_quintic_step_bound hk_in
      _ ≤ (|x₀ - Real.pi / 4| ^ (5 ^ k)) ^ 5 :=
          pow_le_pow_left₀ (abs_nonneg _) ih 5
      _ = |x₀ - Real.pi / 4| ^ (5 ^ (k + 1)) := by
          rw [← pow_mul, pow_succ]

private lemma inv_ten_pow_million :
    (10 : ℝ)⁻¹ ^ (10 ^ 6) = (10 : ℝ) ^ (-1000000 : ℝ) := by
  have hexp : (10 ^ 6 : ℕ) = 1000000 := by decide
  rw [hexp, inv_pow, ← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_neg (by norm_num)]

/-- **One-million-digit certification (Section 3.2)**: starting from $x_0 = 0.7853981633975$,
eight iterations of $T_{1,2}$ approximate $\pi/4$ to strictly better than $10^{-1000000}$
(in fact, strictly better than $10^{-13 \cdot 5^8}$). -/
theorem pi_div_four_eight_steps_precision :
    |(unitFractionFixedPointMap 1 2)^[8] ((7853981633975 : ℝ) / 10 ^ 13) - Real.pi / 4| <
      (10 : ℝ) ^ (-1000000 : ℝ) := by
  set x₀ : ℝ := (7853981633975 : ℝ) / 10 ^ 13
  have hinit : |x₀ - Real.pi / 4| < (10 : ℝ)⁻¹ ^ 13 := pi_div_four_init_error
  have hquarter : |x₀ - Real.pi / 4| ≤ 1 / 4 := by
    have h13 : ((10 : ℝ)⁻¹ ^ 13) ≤ 1 / 4 := by norm_num
    linarith
  have hiter := pi_div_four_quintic_iterate_bound hquarter 8
  have hpow_lt : |x₀ - Real.pi / 4| ^ (5 ^ 8) < ((10 : ℝ)⁻¹ ^ 13) ^ (5 ^ 8) :=
    pow_lt_pow_left₀ hinit (abs_nonneg _) (by decide)
  have hpow_eq : ((10 : ℝ)⁻¹ ^ 13) ^ (5 ^ 8) = (10 : ℝ)⁻¹ ^ (13 * 5 ^ 8) := by
    rw [← pow_mul]
  have hmono : (10 : ℝ)⁻¹ ^ (13 * 5 ^ 8) ≤ (10 : ℝ)⁻¹ ^ (10 ^ 6) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide)
  rw [hpow_eq] at hpow_lt
  rw [← inv_ten_pow_million]
  exact lt_of_le_of_lt hiter (lt_of_lt_of_le hpow_lt hmono)

/-- **One-million-digit stopping criterion (Section 3.2)**: starting from
$x_0 = 0.7853981633975$, the step difference after eight iterations of $T_{1,2}$ satisfies the
termination test $|x_8 - x_7| < 10^{-1000000}$. -/
theorem pi_div_four_eight_steps_stopping_criterion :
    |(unitFractionFixedPointMap 1 2)^[8] ((7853981633975 : ℝ) / 10 ^ 13) -
      (unitFractionFixedPointMap 1 2)^[7] ((7853981633975 : ℝ) / 10 ^ 13)| <
      (10 : ℝ) ^ (-1000000 : ℝ) := by
  set x₀ : ℝ := (7853981633975 : ℝ) / 10 ^ 13
  have hinit : |x₀ - Real.pi / 4| < (10 : ℝ)⁻¹ ^ 13 := pi_div_four_init_error
  have hquarter : |x₀ - Real.pi / 4| ≤ 1 / 4 := by
    have h13 : ((10 : ℝ)⁻¹ ^ 13) ≤ 1 / 4 := by norm_num
    linarith
  have hiter7 := pi_div_four_quintic_iterate_bound hquarter 7
  have hiter8 := pi_div_four_quintic_iterate_bound hquarter 8
  have hpow7_lt : |x₀ - Real.pi / 4| ^ (5 ^ 7) < ((10 : ℝ)⁻¹ ^ 13) ^ (5 ^ 7) :=
    pow_lt_pow_left₀ hinit (abs_nonneg _) (by decide)
  have hpow8_lt : |x₀ - Real.pi / 4| ^ (5 ^ 8) < ((10 : ℝ)⁻¹ ^ 13) ^ (5 ^ 8) :=
    pow_lt_pow_left₀ hinit (abs_nonneg _) (by decide)
  have hmono7 : (10 : ℝ)⁻¹ ^ (13 * 5 ^ 7) ≤ (10 : ℝ)⁻¹ ^ (10 ^ 6 + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide)
  have hmono8 : (10 : ℝ)⁻¹ ^ (13 * 5 ^ 8) ≤ (10 : ℝ)⁻¹ ^ (10 ^ 6 + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide)
  have hb7 : |(unitFractionFixedPointMap 1 2)^[7] x₀ - Real.pi / 4| <
      (10 : ℝ)⁻¹ ^ (10 ^ 6 + 1) := by
    rw [← pow_mul] at hpow7_lt
    exact lt_of_le_of_lt hiter7 (lt_of_lt_of_le hpow7_lt hmono7)
  have hb8 : |(unitFractionFixedPointMap 1 2)^[8] x₀ - Real.pi / 4| <
      (10 : ℝ)⁻¹ ^ (10 ^ 6 + 1) := by
    rw [← pow_mul] at hpow8_lt
    exact lt_of_le_of_lt hiter8 (lt_of_lt_of_le hpow8_lt hmono8)
  have htri :
      |(unitFractionFixedPointMap 1 2)^[8] x₀ - (unitFractionFixedPointMap 1 2)^[7] x₀| ≤
        |(unitFractionFixedPointMap 1 2)^[8] x₀ - Real.pi / 4| +
          |(unitFractionFixedPointMap 1 2)^[7] x₀ - Real.pi / 4| := by
    have heq :
        (unitFractionFixedPointMap 1 2)^[8] x₀ - (unitFractionFixedPointMap 1 2)^[7] x₀ =
          ((unitFractionFixedPointMap 1 2)^[8] x₀ - Real.pi / 4) -
            ((unitFractionFixedPointMap 1 2)^[7] x₀ - Real.pi / 4) := by
      ring
    rw [heq]
    exact abs_sub _ _
  have hstep :
      (10 : ℝ)⁻¹ ^ (10 ^ 6 + 1) + (10 : ℝ)⁻¹ ^ (10 ^ 6 + 1) ≤ (10 : ℝ)⁻¹ ^ (10 ^ 6) := by
    have hpow : (10 : ℝ)⁻¹ ^ (10 ^ 6 + 1) = (10 : ℝ)⁻¹ ^ (10 ^ 6) * (10 : ℝ)⁻¹ :=
      pow_succ (10 : ℝ)⁻¹ (10 ^ 6)
    have hnonneg : (0 : ℝ) ≤ (10 : ℝ)⁻¹ ^ (10 ^ 6) := by positivity
    rw [hpow, ← two_mul, mul_left_comm]
    exact mul_le_of_le_one_right hnonneg (by norm_num)
  rw [← inv_ten_pow_million]
  exact lt_of_le_of_lt htri (lt_of_lt_of_le (add_lt_add hb8 hb7) hstep)

end Papers.arxiv_2605_06698
