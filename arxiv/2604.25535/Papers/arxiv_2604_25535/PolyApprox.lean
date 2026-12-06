module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walid Hachem, "The SK model with a sparse
   variance profile: free energy and AMP-based magnetization estimation at high temperature",
   arXiv:2604.25535 (v2), https://arxiv.org/abs/2604.25535. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25535.Algorithms

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Pseudo-Lipschitz Functions, Gaussian Polynomial Approximation, and Polynomial State Evolution

Algebraic and regularity properties of the pseudo-Lipschitz test function class $\mathrm{PL}$,
simultaneous Gaussian $L^2$ polynomial approximation of $\mathrm{Tanh}$ and $\mathrm{Tanh}'$
(**Lemma 9**), comparison between the polynomial state-evolution variances
$\check{q}^l$ and the TAP overlap iterates $q^l$ (**Lemma 10**), and a genuine
counterexample documenting the omitted square exponent in displayed Equation (18).

## Main declarations

- `Papers.arxiv_2604_25535.Polynomial.isPseudoLipschitz`, `isPseudoLipschitz_skTanh`,
  `isPseudoLipschitz_skTanhDeriv`, `isPseudoLipschitz_poly_sub_skTanh_sq`: closure and membership
  properties for `IsPseudoLipschitz`.
- `Papers.arxiv_2604_25535.lemma_approx`: **Lemma 9**: simultaneous uniform
  Gaussian $L^2$ approximation of `skTanh h` and `skTanhDeriv h` by a polynomial $p$ and its
  derivative $p'$ with $p(0) = \mathrm{Tanh}(0)$.
- `Papers.arxiv_2604_25535.norm_qIter_le_log_two`, `norm_cqIter_le_one_and_sub_qIter_le`,
  `lemma_qcq`: **Lemma 10**: uniform bounds $\|q^l\|_\infty \le \log 2$,
  $\|\check{q}^l\|_\infty \le 1$, and $\|\check{q}^l - q^l\|_\infty \le 10 \sqrt{e}$.
- `Papers.arxiv_2604_25535.cqIterUnsquaredLiteral`, `cqIterUnsquaredLiteral_counterexample`:
  literal unsquared recursion from displayed Equation (18) and genuine $n = 2$
  counterexample showing negativity and failure of Lemma 10 without the square.

## Source correspondence

- Walid Hachem, *The SK model with a sparse variance profile: free energy and AMP-based
  magnetization estimation at high temperature*, `arXiv:2604.25535v2`, Section 2.3:
  - Class $\mathrm{PL}$ (`arxiv.tex`, lines 1154--1164): `IsPseudoLipschitz` API.
  - Lemma 9 (`arxiv.tex`, lines 1175--1211): `lemma_approx`.
  - Lemma 10 (`arxiv.tex`, lines 1222--1262): `lemma_qcq`.

## Formalization Notes

- Displayed Equation (18) (`arxiv.tex`, lines 1215--1218) writes
  $\check{q}^{l+1} = t S \mathbb{E} f(\widecheck{X}^l)$ without a square, whereas Lemma 10's proof
  (lines 1255, 1257) and Proposition 13's proof (line 1472) use
  $\check{q}^{l+1} = t S \mathbb{E}[f(\widecheck{X}^l)^2]$. Theorem
  `cqIterUnsquaredLiteral_counterexample` proves on a $2 \times 2$ variance profile that the literal
  unsquared formula takes strictly negative values at $l = 1$ when $h = -1$ and violates
  $\|\check{q}^1 - q^1\|_\infty \le 10 \sqrt{e}$.
-/

public section

namespace Papers.arxiv_2604_25535

open MeasureTheory ProbabilityTheory Filter Matrix Polynomial
open scoped Topology ENNReal NNReal BigOperators

/-! ### Algebraic closure and Gaussian integrability of `IsPseudoLipschitz` -/

@[simp]
theorem isPseudoLipschitz_iff {φ : ℝ → ℝ} :
    IsPseudoLipschitz φ ↔
      Continuous φ ∧ ∃ C > 0, ∃ a : ℕ, 0 < a ∧
        ∀ x y : ℝ, |φ x - φ y| ≤ C * |x - y| * (1 + |x| ^ a + |y| ^ a) := by
  rw [isPseudoLipschitz_def]

theorem IsPseudoLipschitz.continuous {φ : ℝ → ℝ} (hφ : IsPseudoLipschitz φ) : Continuous φ :=
  (isPseudoLipschitz_iff.mp hφ).1

theorem IsPseudoLipschitz.measurable {φ : ℝ → ℝ} (hφ : IsPseudoLipschitz φ) : Measurable φ :=
  hφ.continuous.measurable

private lemma pow_le_one_add_pow {z : ℝ} (hz : 0 ≤ z) {a d : ℕ} (had : a ≤ d) :
    z ^ a ≤ 1 + z ^ d := by
  by_cases h1 : z ≤ 1
  · linarith [pow_le_one₀ hz h1 (n := a), pow_nonneg hz d]
  · push Not at h1
    linarith [pow_le_pow_right₀ h1.le had]

private lemma one_add_abs_pow_le_three_mul {a d : ℕ} (had : a ≤ d) (x y : ℝ) :
    1 + |x| ^ a + |y| ^ a ≤ 3 * (1 + |x| ^ d + |y| ^ d) := by
  linarith [pow_le_one_add_pow (abs_nonneg x) had, pow_le_one_add_pow (abs_nonneg y) had,
    pow_nonneg (abs_nonneg x) d, pow_nonneg (abs_nonneg y) d]

private lemma abs_pow_mul_abs_pow_le (u v : ℕ) (x y : ℝ) :
    |x| ^ u * |y| ^ v ≤ |x| ^ (u + v) + |y| ^ (u + v) := by
  rcases le_total |x| |y| with hxy | hxy
  · linarith [pow_nonneg (abs_nonneg x) (u + v), show |x| ^ u * |y| ^ v ≤ |y| ^ (u + v) from
      (pow_add |y| u v).symm ▸ mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg x) hxy u) (pow_nonneg (abs_nonneg y) v)]
  · linarith [pow_nonneg (abs_nonneg y) (u + v), show |x| ^ u * |y| ^ v ≤ |x| ^ (u + v) from
      (pow_add |x| u v).symm ▸ mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg y) hxy v) (pow_nonneg (abs_nonneg x) u)]

/-- Polynomial growth bound $|\varphi(x)| \le B (1 + |x|^b)$ for every $\varphi \in \mathrm{PL}$. -/
theorem IsPseudoLipschitz.exists_bound {φ : ℝ → ℝ} (hφ : IsPseudoLipschitz φ) :
    ∃ B > 0, ∃ b : ℕ, 0 < b ∧ ∀ x : ℝ, |φ x| ≤ B * (1 + |x| ^ b) := by
  obtain ⟨_, C, hC, a, ha, hlip⟩ := isPseudoLipschitz_iff.mp hφ
  refine ⟨|φ 0| + 2 * C + 1, by positivity, a + 1, by omega, fun x ↦ ?_⟩
  have h0 := hlip x 0
  rw [sub_zero, abs_zero, zero_pow ha.ne', add_zero] at h0
  have hx1 : |x| ≤ 1 + |x| ^ (a + 1) := by
    simpa using pow_le_one_add_pow (abs_nonneg x) (by omega : 1 ≤ a + 1)
  have hxa : |x| * |x| ^ a = |x| ^ (a + 1) := by rw [← pow_succ']
  have htri : |φ x| ≤ |φ 0| + |φ x - φ 0| := by
    simpa [add_sub_cancel] using abs_add_le (φ 0) (φ x - φ 0)
  nlinarith [abs_nonneg (φ 0), pow_nonneg (abs_nonneg x) (a + 1)]

/-- Every globally Lipschitz function belongs to $\mathrm{PL}$. -/
theorem IsPseudoLipschitz.of_lipschitzWith {K : ℝ≥0} {φ : ℝ → ℝ} (hφ : LipschitzWith K φ) :
    IsPseudoLipschitz φ := by
  rw [isPseudoLipschitz_iff]
  refine ⟨hφ.continuous, (K : ℝ) + 1, by positivity, 1, zero_lt_one, fun x y ↦ ?_⟩
  have hd : |φ x - φ y| ≤ (K : ℝ) * |x - y| := by
    simpa [Real.dist_eq] using hφ.dist_le_mul x y
  calc |φ x - φ y|
      ≤ ((K : ℝ) + 1) * |x - y| * 1 := by nlinarith [abs_nonneg (x - y)]
    _ ≤ ((K : ℝ) + 1) * |x - y| * (1 + |x| ^ 1 + |y| ^ 1) :=
        mul_le_mul_of_nonneg_left (by linarith [abs_nonneg x, abs_nonneg y]) (by positivity)

theorem isPseudoLipschitz_const (c : ℝ) : IsPseudoLipschitz (fun _ ↦ c) :=
  IsPseudoLipschitz.of_lipschitzWith (LipschitzWith.of_dist_le_mul (K := 0) fun _ _ ↦ by simp)

theorem isPseudoLipschitz_id : IsPseudoLipschitz id :=
  IsPseudoLipschitz.of_lipschitzWith LipschitzWith.id

theorem IsPseudoLipschitz.neg {φ : ℝ → ℝ} (hφ : IsPseudoLipschitz φ) :
    IsPseudoLipschitz (fun x ↦ -φ x) := by
  obtain ⟨hcont, C, hC, a, ha, hlip⟩ := isPseudoLipschitz_iff.mp hφ
  exact isPseudoLipschitz_iff.mpr ⟨hcont.neg, C, hC, a, ha, fun x y ↦ by
    simpa only [neg_sub_neg, abs_sub_comm (φ y) (φ x)] using hlip x y⟩

theorem IsPseudoLipschitz.const_mul {φ : ℝ → ℝ} (hφ : IsPseudoLipschitz φ) (c : ℝ) :
    IsPseudoLipschitz (fun x ↦ c * φ x) := by
  obtain ⟨hcont, C, hC, a, ha, hlip⟩ := isPseudoLipschitz_iff.mp hφ
  refine isPseudoLipschitz_iff.mpr
    ⟨continuous_const.mul hcont, (|c| + 1) * C, by positivity, a, ha, fun x y ↦ ?_⟩
  rw [← mul_sub, abs_mul]
  calc |c| * |φ x - φ y|
      ≤ |c| * (C * |x - y| * (1 + |x| ^ a + |y| ^ a)) :=
        mul_le_mul_of_nonneg_left (hlip x y) (abs_nonneg c)
    _ ≤ ((|c| + 1) * C) * |x - y| * (1 + |x| ^ a + |y| ^ a) := by
        have hpos : 0 ≤ C * |x - y| * (1 + |x| ^ a + |y| ^ a) := by positivity
        nlinarith

theorem IsPseudoLipschitz.add {φ ψ : ℝ → ℝ}
    (hφ : IsPseudoLipschitz φ) (hψ : IsPseudoLipschitz ψ) :
    IsPseudoLipschitz (fun x ↦ φ x + ψ x) := by
  obtain ⟨hc1, C₁, hC₁, a₁, ha₁, hlip₁⟩ := isPseudoLipschitz_iff.mp hφ
  obtain ⟨hc2, C₂, hC₂, a₂, _, hlip₂⟩ := isPseudoLipschitz_iff.mp hψ
  refine isPseudoLipschitz_iff.mpr ⟨hc1.add hc2, 3 * (C₁ + C₂), by positivity,
    max a₁ a₂, lt_of_lt_of_le ha₁ (le_max_left _ _), fun x y ↦ ?_⟩
  have htri : |(φ x + ψ x) - (φ y + ψ y)| ≤ |φ x - φ y| + |ψ x - ψ y| := by
    have heq : (φ x + ψ x) - (φ y + ψ y) = (φ x - φ y) + (ψ x - ψ y) := by ring
    exact heq ▸ abs_add_le _ _
  have hb₁ := one_add_abs_pow_le_three_mul (le_max_left a₁ a₂) x y
  have hb₂ := one_add_abs_pow_le_three_mul (le_max_right a₁ a₂) x y
  calc |(φ x + ψ x) - (φ y + ψ y)|
      ≤ C₁ * |x - y| * (1 + |x| ^ a₁ + |y| ^ a₁) +
          C₂ * |x - y| * (1 + |x| ^ a₂ + |y| ^ a₂) :=
        htri.trans (add_le_add (hlip₁ x y) (hlip₂ x y))
    _ ≤ C₁ * |x - y| * (3 * (1 + |x| ^ max a₁ a₂ + |y| ^ max a₁ a₂)) +
          C₂ * |x - y| * (3 * (1 + |x| ^ max a₁ a₂ + |y| ^ max a₁ a₂)) := by gcongr
    _ = 3 * (C₁ + C₂) * |x - y| * (1 + |x| ^ max a₁ a₂ + |y| ^ max a₁ a₂) := by ring

theorem IsPseudoLipschitz.sub {φ ψ : ℝ → ℝ}
    (hφ : IsPseudoLipschitz φ) (hψ : IsPseudoLipschitz ψ) :
    IsPseudoLipschitz (fun x ↦ φ x - ψ x) := by
  simpa [sub_eq_add_neg] using hφ.add hψ.neg

private lemma prod_one_add_pow_le {a b D : ℕ} (haD : a + b ≤ D) (x y : ℝ) :
    (1 + |x| ^ a + |y| ^ a) * (1 + |x| ^ b) ≤ 12 * (1 + |x| ^ D + |y| ^ D) := by
  have h1 := pow_le_one_add_pow (abs_nonneg x) (le_trans (Nat.le_add_right a b) haD)
  have h2 := pow_le_one_add_pow (abs_nonneg y) (le_trans (Nat.le_add_right a b) haD)
  have h3 := pow_le_one_add_pow (abs_nonneg x) (le_trans (Nat.le_add_left b a) haD)
  have h4 : |x| ^ a * |x| ^ b ≤ 1 + |x| ^ D := by
    rw [← pow_add]; exact pow_le_one_add_pow (abs_nonneg x) haD
  have h5 : |y| ^ a * |x| ^ b ≤ 2 + |x| ^ D + |y| ^ D := by
    calc |y| ^ a * |x| ^ b
        ≤ |y| ^ (a + b) + |x| ^ (a + b) := abs_pow_mul_abs_pow_le a b y x
      _ ≤ (1 + |y| ^ D) + (1 + |x| ^ D) :=
          add_le_add (pow_le_one_add_pow (abs_nonneg y) haD)
            (pow_le_one_add_pow (abs_nonneg x) haD)
      _ = 2 + |x| ^ D + |y| ^ D := by ring
  nlinarith [pow_nonneg (abs_nonneg x) D, pow_nonneg (abs_nonneg y) D]

theorem IsPseudoLipschitz.mul {φ ψ : ℝ → ℝ}
    (hφ : IsPseudoLipschitz φ) (hψ : IsPseudoLipschitz ψ) :
    IsPseudoLipschitz (fun x ↦ φ x * ψ x) := by
  obtain ⟨B₁, hB₁, b₁, _, hbd₁⟩ := hφ.exists_bound
  obtain ⟨B₂, hB₂, b₂, _, hbd₂⟩ := hψ.exists_bound
  obtain ⟨hc1, C₁, hC₁, a₁, ha₁, hlip₁⟩ := isPseudoLipschitz_iff.mp hφ
  obtain ⟨hc2, C₂, hC₂, a₂, _, hlip₂⟩ := isPseudoLipschitz_iff.mp hψ
  let D : ℕ := max (a₁ + b₂) (a₂ + b₁)
  have hD : 0 < D := lt_of_lt_of_le (by omega : 0 < a₁ + b₂) (le_max_left _ _)
  refine isPseudoLipschitz_iff.mpr
    ⟨hc1.mul hc2, 12 * (C₁ * B₂ + B₁ * C₂), by positivity, D, hD, fun x y ↦ ?_⟩
  have htri : |φ x * ψ x - φ y * ψ y| ≤ |φ x - φ y| * |ψ x| + |φ y| * |ψ x - ψ y| := by
    have heq : φ x * ψ x - φ y * ψ y = (φ x - φ y) * ψ x + φ y * (ψ x - ψ y) := by ring
    exact heq ▸ (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
  have hterm1 := prod_one_add_pow_le (le_max_left (a₁ + b₂) (a₂ + b₁)) x y
  have hterm2 : (1 + |y| ^ b₁) * (1 + |x| ^ a₂ + |y| ^ a₂) ≤ 12 * (1 + |x| ^ D + |y| ^ D) := by
    have hswap := prod_one_add_pow_le (le_max_right (a₁ + b₂) (a₂ + b₁)) y x
    linarith
  calc |φ x * ψ x - φ y * ψ y|
      ≤ (C₁ * |x - y| * (1 + |x| ^ a₁ + |y| ^ a₁)) * (B₂ * (1 + |x| ^ b₂)) +
          (B₁ * (1 + |y| ^ b₁)) * (C₂ * |x - y| * (1 + |x| ^ a₂ + |y| ^ a₂)) :=
        htri.trans (add_le_add
          (mul_le_mul (hlip₁ x y) (hbd₂ x) (abs_nonneg _) (by positivity))
          (mul_le_mul (hbd₁ y) (hlip₂ x y) (abs_nonneg _) (by positivity)))
    _ = C₁ * B₂ * |x - y| * ((1 + |x| ^ a₁ + |y| ^ a₁) * (1 + |x| ^ b₂)) +
          B₁ * C₂ * |x - y| * ((1 + |y| ^ b₁) * (1 + |x| ^ a₂ + |y| ^ a₂)) := by ring
    _ ≤ C₁ * B₂ * |x - y| * (12 * (1 + |x| ^ D + |y| ^ D)) +
          B₁ * C₂ * |x - y| * (12 * (1 + |x| ^ D + |y| ^ D)) :=
        add_le_add (mul_le_mul_of_nonneg_left hterm1 (by positivity))
          (mul_le_mul_of_nonneg_left hterm2 (by positivity))
    _ = 12 * (C₁ * B₂ + B₁ * C₂) * |x - y| * (1 + |x| ^ D + |y| ^ D) := by ring

theorem IsPseudoLipschitz.pow {φ : ℝ → ℝ} (hφ : IsPseudoLipschitz φ) (m : ℕ) :
    IsPseudoLipschitz (fun x ↦ φ x ^ m) := by
  induction m with
  | zero => simpa using isPseudoLipschitz_const 1
  | succ m ih =>
      have heq : (fun x ↦ φ x ^ (m + 1)) = fun x ↦ φ x ^ m * φ x := by
        ext x; exact pow_succ (φ x) m
      exact heq ▸ ih.mul hφ

theorem IsPseudoLipschitz.sq {φ : ℝ → ℝ} (hφ : IsPseudoLipschitz φ) :
    IsPseudoLipschitz (fun x ↦ φ x ^ 2) :=
  hφ.pow 2

/-- Every real polynomial belongs to $\mathrm{PL}$ (`arxiv.tex`, line 1161). -/
theorem Polynomial.isPseudoLipschitz (f : Polynomial ℝ) :
    IsPseudoLipschitz (fun x ↦ f.eval x) := by
  have hsum : (fun x ↦ f.eval x) =
      fun x ↦ ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * x ^ i := by
    ext x; exact f.eval_eq_sum_range x
  rw [hsum]
  have hfin : ∀ s : Finset ℕ, IsPseudoLipschitz (fun x : ℝ ↦ ∑ i ∈ s, f.coeff i * x ^ i) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simpa using isPseudoLipschitz_const 0
    | cons i s hi ih =>
        have heq : (fun x : ℝ ↦ ∑ j ∈ Finset.cons i s hi, f.coeff j * x ^ j) =
            fun x ↦ f.coeff i * x ^ i + ∑ j ∈ s, f.coeff j * x ^ j := by
          ext x; exact Finset.sum_cons hi
        exact heq ▸ ((isPseudoLipschitz_id.pow i).const_mul (f.coeff i)).add ih
  exact hfin (Finset.range (f.natDegree + 1))

/-- `skTanhDeriv h` is globally $2$-Lipschitz. -/
theorem lipschitzWith_skTanhDeriv (h : ℝ) : LipschitzWith 2 (skTanhDeriv h) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [Real.dist_eq, skTanhDeriv_eq_one_sub_sq, NNReal.coe_ofNat]
  have heq : (1 - skTanh h x ^ 2) - (1 - skTanh h y ^ 2) =
      (skTanh h y + skTanh h x) * (skTanh h y - skTanh h x) := by ring
  rw [heq, abs_mul, abs_sub_comm (skTanh h y) (skTanh h x)]
  have hsum : |skTanh h y + skTanh h x| ≤ 2 :=
    (abs_add_le _ _).trans (by linarith [abs_skTanh_le_one h y, abs_skTanh_le_one h x])
  exact mul_le_mul hsum (abs_skTanh_sub_le h x y) (abs_nonneg _) zero_le_two

/-- `skTanh h` belongs to $\mathrm{PL}$ (`arxiv.tex`, line 1162). -/
theorem isPseudoLipschitz_skTanh (h : ℝ) : IsPseudoLipschitz (skTanh h) :=
  IsPseudoLipschitz.of_lipschitzWith (lipschitzWith_skTanh h)

/-- `skTanhDeriv h` belongs to $\mathrm{PL}$ (`arxiv.tex`, line 1162). -/
theorem isPseudoLipschitz_skTanhDeriv (h : ℝ) : IsPseudoLipschitz (skTanhDeriv h) :=
  IsPseudoLipschitz.of_lipschitzWith (lipschitzWith_skTanhDeriv h)

/-- For any polynomial $f$, $x \mapsto (f(x) - \mathrm{Tanh}(x))^2$ belongs to $\mathrm{PL}$. -/
theorem isPseudoLipschitz_poly_sub_skTanh_sq (f : Polynomial ℝ) (h : ℝ) :
    IsPseudoLipschitz (fun x ↦ (f.eval x - skTanh h x) ^ 2) :=
  ((Polynomial.isPseudoLipschitz f).sub (isPseudoLipschitz_skTanh h)).sq

/-- Every absolute power $|x|^m$ is integrable under any Gaussian measure `gaussianReal μ v`. -/
theorem integrable_abs_pow_gaussianReal (μ : ℝ) (v : ℝ≥0) (m : ℕ) :
    Integrable (fun x : ℝ ↦ |x| ^ m) (gaussianReal μ v) := by
  have hexp : Integrable
      (fun x : ℝ ↦ (m.factorial : ℝ) * (Real.exp (1 * x) + Real.exp ((-1) * x)))
      (gaussianReal μ v) :=
    ((integrable_exp_mul_gaussianReal (μ := μ) (v := v) 1).add
      (integrable_exp_mul_gaussianReal (μ := μ) (v := v) (-1))).const_mul (m.factorial : ℝ)
  refine hexp.mono' ((continuous_abs.pow m).measurable.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg x) m)]
  have hfac : |x| ^ m ≤ (m.factorial : ℝ) * Real.exp |x| := by
    have hdiv := Real.pow_div_factorial_le_exp |x| (abs_nonneg x) m
    have hpos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
    rwa [div_le_iff₀ hpos, mul_comm] at hdiv
  have habs_exp : Real.exp |x| ≤ Real.exp (1 * x) + Real.exp ((-1) * x) := by
    simp only [one_mul, neg_mul]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-x)]
    · rw [abs_of_nonpos hx]; linarith [Real.exp_pos x]
  exact hfac.trans (mul_le_mul_of_nonneg_left habs_exp (Nat.cast_nonneg m.factorial))

/-- Every $\varphi \in \mathrm{PL}$ composed with an affine map is integrable under
`gaussianReal μ v`. -/
theorem IsPseudoLipschitz.integrable_comp_affine_gaussianReal {φ : ℝ → ℝ}
    (hφ : IsPseudoLipschitz φ) (a b : ℝ) (μ : ℝ) (v : ℝ≥0) :
    Integrable (fun ξ : ℝ ↦ φ (a + b * ξ)) (gaussianReal μ v) := by
  obtain ⟨B, hB, d, _, hbd⟩ := hφ.exists_bound
  let C : ℝ := B * (1 + (2 : ℝ) ^ d * (|a| ^ d + |b| ^ d))
  have hint : Integrable (fun ξ : ℝ ↦ C * (1 + |ξ| ^ d)) (gaussianReal μ v) :=
    ((integrable_const 1).add (integrable_abs_pow_gaussianReal μ v d)).const_mul C
  refine hint.mono'
    ((hφ.measurable.comp (measurable_const.add
      (measurable_const.mul measurable_id))).aestronglyMeasurable)
    (Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_eq_abs]
  have h1 : |a + b * ξ| ≤ 2 * max |a| (|b| * |ξ|) := by
    calc |a + b * ξ| ≤ |a| + |b| * |ξ| := (abs_add_le _ _).trans_eq (by rw [abs_mul])
      _ ≤ max |a| (|b| * |ξ|) + max |a| (|b| * |ξ|) :=
          add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * max |a| (|b| * |ξ|) := by ring
  have h2 : |a + b * ξ| ^ d ≤ (2 : ℝ) ^ d * (|a| ^ d + |b| ^ d * |ξ| ^ d) := by
    calc |a + b * ξ| ^ d
        ≤ (2 * max |a| (|b| * |ξ|)) ^ d := pow_le_pow_left₀ (abs_nonneg _) h1 d
      _ = (2 : ℝ) ^ d * (max |a| (|b| * |ξ|)) ^ d := mul_pow _ _ _
      _ ≤ (2 : ℝ) ^ d * (|a| ^ d + (|b| * |ξ|) ^ d) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rcases le_total |a| (|b| * |ξ|) with hle | hle
          · rw [max_eq_right hle]; linarith [pow_nonneg (abs_nonneg a) d]
          · rw [max_eq_left hle]
            linarith [pow_nonneg (mul_nonneg (abs_nonneg b) (abs_nonneg ξ)) d]
      _ = (2 : ℝ) ^ d * (|a| ^ d + |b| ^ d * |ξ| ^ d) := by rw [mul_pow]
  have h3 : 1 ≤ 1 + |ξ| ^ d := by linarith [pow_nonneg (abs_nonneg ξ) d]
  have h4 : |ξ| ^ d ≤ 1 + |ξ| ^ d := by linarith
  calc |φ (a + b * ξ)|
      ≤ B * (1 + |a + b * ξ| ^ d) := hbd _
    _ ≤ B * (1 + (2 : ℝ) ^ d * (|a| ^ d + |b| ^ d * |ξ| ^ d)) :=
        mul_le_mul_of_nonneg_left (by linarith) hB.le
    _ ≤ B * ((1 + |ξ| ^ d) +
          (2 : ℝ) ^ d * (|a| ^ d * (1 + |ξ| ^ d) + |b| ^ d * (1 + |ξ| ^ d))) := by
        refine mul_le_mul_of_nonneg_left ?_ hB.le
        have ha_t := le_mul_of_one_le_right (pow_nonneg (abs_nonneg a) d) h3
        have hb_t := mul_le_mul_of_nonneg_left h4 (pow_nonneg (abs_nonneg b) d)
        have hab := mul_le_mul_of_nonneg_left (add_le_add ha_t hb_t)
          (by positivity : 0 ≤ (2 : ℝ) ^ d)
        linarith
    _ = C * (1 + |ξ| ^ d) := by simp only [C]; ring

/-! ### Lemma 9: simultaneous Gaussian $L^2$ polynomial approximation -/

private noncomputable def clampThreeFourths (y : ℝ) : ℝ :=
  max (-(3 / 4 : ℝ)) (min (3 / 4 : ℝ) y)

private lemma continuous_clampThreeFourths : Continuous clampThreeFourths :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma clampThreeFourths_eq_of_abs_le {y : ℝ} (hy : |y| ≤ 3 / 4) :
    clampThreeFourths y = y := by
  rw [abs_le] at hy
  simp [clampThreeFourths, min_eq_right hy.2, max_eq_right hy.1]

private lemma sq_clampThreeFourths_le (y : ℝ) : clampThreeFourths y ^ 2 ≤ 9 / 16 := by
  have hle : |clampThreeFourths y| ≤ 3 / 4 :=
    abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) hle 2).trans_eq (by norm_num)

private noncomputable def tentCutoff (L y : ℝ) : ℝ :=
  max 0 (min 1 (1 + L * (1 / 2 - |y|)))

private lemma continuous_tentCutoff (L : ℝ) : Continuous (tentCutoff L) :=
  continuous_const.max (continuous_const.min
    (continuous_const.add (continuous_const.mul (continuous_const.sub continuous_abs))))

private lemma tentCutoff_nonneg (L y : ℝ) : 0 ≤ tentCutoff L y := le_max_left _ _

private lemma tentCutoff_le_one (L y : ℝ) : tentCutoff L y ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma tentCutoff_eq_one {L y : ℝ} (hL : 0 ≤ L) (hy : |y| ≤ 1 / 2) :
    tentCutoff L y = 1 := by
  have h1 : 1 ≤ 1 + L * (1 / 2 - |y|) := by nlinarith
  rw [tentCutoff, min_eq_left h1, max_eq_right zero_le_one]

private lemma tentCutoff_eq_zero {L y : ℝ} (hL : 0 < L) (hy : 1 / 2 + 1 / L ≤ |y|) :
    tentCutoff L y = 0 := by
  have h1 : L * (1 / 2 - |y|) ≤ -1 := by
    have hsub : 1 / 2 - |y| ≤ -(1 / L) := by linarith
    calc L * (1 / 2 - |y|) ≤ L * (-(1 / L)) := mul_le_mul_of_nonneg_left hsub hL.le
      _ = -1 := by field_simp [hL.ne']
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

private noncomputable def approxTarget (h L y : ℝ) : ℝ :=
  tentCutoff L y *
    (L / Real.sqrt (1 - clampThreeFourths y ^ 2) *
      skTanhDeriv h (L * Real.arcsin (clampThreeFourths y)))

private lemma continuous_approxTarget (h L : ℝ) : Continuous (approxTarget h L) := by
  refine (continuous_tentCutoff L).mul ((continuous_const.div ?_ ?_).mul
    ((continuous_skTanhDeriv h).comp
      (continuous_const.mul (Real.continuous_arcsin.comp continuous_clampThreeFourths))))
  · exact (continuous_const.sub (continuous_clampThreeFourths.pow 2)).sqrt
  · intro y
    exact (Real.sqrt_pos.mpr (by linarith [sq_clampThreeFourths_le y])).ne'

private lemma approxTarget_nonneg (h : ℝ) {L : ℝ} (hL : 0 ≤ L) (y : ℝ) :
    0 ≤ approxTarget h L y :=
  mul_nonneg (tentCutoff_nonneg L y)
    (mul_nonneg (div_nonneg hL (Real.sqrt_nonneg _)) (skTanhDeriv_pos h _).le)

private lemma approxTarget_le_two_mul (h : ℝ) {L : ℝ} (hL : 0 ≤ L) (y : ℝ) :
    approxTarget h L y ≤ 2 * L := by
  have hsqrt : (1 / 2 : ℝ) ≤ Real.sqrt (1 - clampThreeFourths y ^ 2) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_le_sqrt (by linarith [sq_clampThreeFourths_le y])
  have hdiv : L / Real.sqrt (1 - clampThreeFourths y ^ 2) ≤ 2 * L := by
    have hinv := div_le_div_of_nonneg_left hL (by positivity : (0 : ℝ) < 1 / 2) hsqrt
    linarith
  calc approxTarget h L y
      ≤ 1 * (2 * L * 1) :=
        mul_le_mul (tentCutoff_le_one L y)
          (mul_le_mul hdiv (skTanhDeriv_le_one h _) (skTanhDeriv_pos h _).le (by positivity))
          (mul_nonneg (div_nonneg hL (Real.sqrt_nonneg _)) (skTanhDeriv_pos h _).le) zero_le_one
    _ = 2 * L := by ring

private lemma approxTarget_eq_of_abs_le_half (h : ℝ) {L y : ℝ} (hL : 0 ≤ L) (hy : |y| ≤ 1 / 2) :
    approxTarget h L y =
      L / Real.sqrt (1 - y ^ 2) * skTanhDeriv h (L * Real.arcsin y) := by
  have hy34 : |y| ≤ 3 / 4 := hy.trans (by norm_num)
  simp [approxTarget, tentCutoff_eq_one hL hy, clampThreeFourths_eq_of_abs_le hy34]

private lemma integral_approxTarget_eq_sub_of_abs_le_half (h : ℝ) {L z : ℝ}
    (hL : 0 ≤ L) (hz : |z| ≤ 1 / 2) :
    (∫ y in (0 : ℝ)..z, approxTarget h L y) = skTanh h (L * Real.arcsin z) - skTanh h 0 := by
  have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) z,
      HasDerivAt (fun t : ℝ ↦ skTanh h (L * Real.arcsin t)) (approxTarget h L y) y := by
    intro y hy
    have hy_abs : |y| ≤ 1 / 2 := by
      rcases Set.mem_uIcc.mp hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        (rw [abs_le] at hz ⊢; constructor <;> linarith)
    have hne1 : y ≠ -1 := by rw [abs_le] at hy_abs; linarith
    have hne2 : y ≠ 1 := by rw [abs_le] at hy_abs; linarith
    have hd := (hasDerivAt_skTanh h (L * Real.arcsin y)).comp y
      ((Real.hasDerivAt_arcsin hne1 hne2).const_mul L)
    change HasDerivAt (fun t : ℝ ↦ skTanh h (L * Real.arcsin t)) _ y at hd
    convert hd using 1
    rw [approxTarget_eq_of_abs_le_half h hL hy_abs]
    ring
  have hsim : skTanh h (L * Real.arcsin 0) = skTanh h 0 := by simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_approxTarget h L).intervalIntegrable 0 z), hsim]

private lemma abs_integral_approxTarget_le_four (h : ℝ) {L z : ℝ}
    (hL : 4 ≤ L) (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    |∫ y in (0 : ℝ)..z, approxTarget h L y| ≤ 4 := by
  have hL0 : 0 < L := by linarith
  have hinv_pos : 0 < 1 / L := one_div_pos.mpr hL0
  have hinv_le : 1 / L ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hL
  have hcont := continuous_approxTarget h L
  have hnonneg : ∀ y : ℝ, 0 ≤ approxTarget h L y := approxTarget_nonneg h hL0.le
  have hhalf_pos : ∫ y in (0 : ℝ)..(1 : ℝ), approxTarget h L y ≤ 4 := by
    have h12 : (1 / 2 : ℝ) + 1 / L ≤ 1 := by linarith
    rw [← intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable 0 (1 / 2)) (hcont.intervalIntegrable (1 / 2) 1),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable (1 / 2) (1 / 2 + 1 / L))
          (hcont.intervalIntegrable (1 / 2 + 1 / L) 1)]
    have p1 : ∫ y in (0 : ℝ)..(1 / 2 : ℝ), approxTarget h L y ≤ 2 := by
      rw [integral_approxTarget_eq_sub_of_abs_le_half h hL0.le (by norm_num)]
      linarith [abs_le.mp (abs_skTanh_le_one h (L * Real.arcsin (1 / 2))),
        abs_le.mp (abs_skTanh_le_one h 0)]
    have p2 : ∫ y in (1 / 2 : ℝ)..(1 / 2 + 1 / L), approxTarget h L y ≤ 2 :=
      (intervalIntegral.integral_mono_on (by linarith) (hcont.intervalIntegrable _ _)
        intervalIntegrable_const (fun y _ ↦ approxTarget_le_two_mul h hL0.le y)).trans_eq
        (by rw [intervalIntegral.integral_const, smul_eq_mul]; field_simp [hL0.ne']; ring)
    have p3 : ∫ y in (1 / 2 + 1 / L)..(1 : ℝ), approxTarget h L y = 0 := by
      refine (intervalIntegral.integral_congr fun y hy ↦ ?_).trans intervalIntegral.integral_zero
      rw [Set.uIcc_of_le h12] at hy
      simp [approxTarget, tentCutoff_eq_zero hL0 (hy.1.trans (le_abs_self y))]
    linarith
  have hhalf_neg : ∫ y in (-1 : ℝ)..(0 : ℝ), approxTarget h L y ≤ 4 := by
    have h12 : (-1 : ℝ) ≤ -(1 / 2 + 1 / L) := by linarith
    rw [← intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable (-1) (-(1 / 2))) (hcont.intervalIntegrable (-(1 / 2)) 0),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable (-1) (-(1 / 2 + 1 / L)))
          (hcont.intervalIntegrable (-(1 / 2 + 1 / L)) (-(1 / 2)))]
    have p1 : ∫ y in (-1 : ℝ)..(-(1 / 2 + 1 / L)), approxTarget h L y = 0 := by
      refine (intervalIntegral.integral_congr fun y hy ↦ ?_).trans intervalIntegral.integral_zero
      rw [Set.uIcc_of_le h12] at hy
      simp [approxTarget, tentCutoff_eq_zero hL0
        ((by linarith [hy.2] : 1 / 2 + 1 / L ≤ -y).trans (neg_le_abs y))]
    have p2 : ∫ y in (-(1 / 2 + 1 / L))..(-(1 / 2 : ℝ)), approxTarget h L y ≤ 2 :=
      (intervalIntegral.integral_mono_on (by linarith) (hcont.intervalIntegrable _ _)
        intervalIntegrable_const (fun y _ ↦ approxTarget_le_two_mul h hL0.le y)).trans_eq
        (by rw [intervalIntegral.integral_const, smul_eq_mul]; field_simp [hL0.ne']; ring)
    have p3 : ∫ y in (-(1 / 2 : ℝ))..(0 : ℝ), approxTarget h L y ≤ 2 := by
      rw [intervalIntegral.integral_symm,
        integral_approxTarget_eq_sub_of_abs_le_half h hL0.le (by norm_num)]
      linarith [abs_le.mp (abs_skTanh_le_one h (L * Real.arcsin (-(1 / 2)))),
        abs_le.mp (abs_skTanh_le_one h 0)]
    linarith
  rcases le_total 0 z with hz0 | hz0
  · rw [abs_of_nonneg (intervalIntegral.integral_nonneg hz0 fun y _ ↦ hnonneg y)]
    have hrem := intervalIntegral.integral_nonneg (μ := volume) hz.2 fun y _ ↦ hnonneg y
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 z) (hcont.intervalIntegrable (μ := volume) z 1)]
  · rw [intervalIntegral.integral_symm, abs_neg,
      abs_of_nonneg (intervalIntegral.integral_nonneg hz0 fun y _ ↦ hnonneg y)]
    have hrem := intervalIntegral.integral_nonneg (μ := volume) hz.1 fun y _ ↦ hnonneg y
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) (-1) z) (hcont.intervalIntegrable (μ := volume) z 0)]

private lemma eval_sum_finset {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (z : ℝ) :
    (∑ i ∈ s, f i).eval z = ∑ i ∈ s, (f i).eval z := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih => rw [Finset.sum_cons hi, eval_add, ih, Finset.sum_cons hi]

private lemma continuous_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x : ℝ ↦ ∑ i ∈ s, f i x) := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons i s hi ih =>
      have heq : (fun x : ℝ ↦ ∑ j ∈ Finset.cons i s hi, f j x) =
          fun x ↦ f i x + ∑ j ∈ s, f j x := funext fun _ ↦ Finset.sum_cons hi
      exact heq ▸ (hf i (Finset.mem_cons_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))

private lemma polynomial_hasDerivAt (P : Polynomial ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ P.eval s) (P.derivative.eval t) t := by
  have heq : (fun s : ℝ ↦ P.eval s) =
      fun s ↦ ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * s ^ i :=
    funext P.eval_eq_sum_range
  rw [heq]
  convert HasDerivAt.fun_sum (u := Finset.range (P.natDegree + 1))
    (fun i _ ↦ (hasDerivAt_pow i t).const_mul (P.coeff i)) using 1
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow, derivative_sum, eval_sum_finset]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases i with _ | i <;> simp

private noncomputable def polyAntideriv (c₀ : ℝ) (Q : Polynomial ℝ) : Polynomial ℝ :=
  C c₀ + ∑ i ∈ Finset.range (Q.natDegree + 1), C (Q.coeff i / ((i : ℝ) + 1)) * X ^ (i + 1)

private lemma polyAntideriv_eval_zero (c₀ : ℝ) (Q : Polynomial ℝ) :
    (polyAntideriv c₀ Q).eval 0 = c₀ := by simp [polyAntideriv, eval_sum_finset]

private lemma polyAntideriv_derivative (c₀ : ℝ) (Q : Polynomial ℝ) :
    (polyAntideriv c₀ Q).derivative = Q := by
  rw [polyAntideriv, derivative_add, derivative_C, zero_add, derivative_sum]
  conv_rhs => rw [Q.as_sum_range_C_mul_X_pow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [derivative_C_mul_X_pow]
  have hne : ((i : ℝ) + 1) ≠ 0 := by positivity
  ext k; simp [div_mul_cancel₀ _ hne]

private lemma polyAntideriv_eval_eq_integral (c₀ : ℝ) (Q : Polynomial ℝ) (z : ℝ) :
    (polyAntideriv c₀ Q).eval z = c₀ + ∫ t in (0 : ℝ)..z, Q.eval t := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) z,
      HasDerivAt (fun s ↦ (polyAntideriv c₀ Q).eval s) (Q.eval t) t := fun t _ ↦ by
    simpa [polyAntideriv_derivative] using polynomial_hasDerivAt (polyAntideriv c₀ Q) t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Q.continuous.intervalIntegrable 0 z),
    polyAntideriv_eval_zero]; ring

private noncomputable def sinTaylorPoly (L : ℝ) (K : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (K + 1),
    C ((-1 : ℝ) ^ j / (((2 * j + 1).factorial : ℕ) : ℝ) / L ^ (2 * j + 1)) * X ^ (2 * j + 1)

private lemma sinTaylorPoly_eval_zero (L : ℝ) (K : ℕ) :
    (sinTaylorPoly L K).eval 0 = 0 := by simp [sinTaylorPoly, eval_sum_finset]

private noncomputable def expRem (N : ℕ) (r : ℝ) : ℝ :=
  Real.exp r - ∑ m ∈ Finset.range N, r ^ m / (m.factorial : ℝ)

private lemma expRem_nonneg (N : ℕ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ expRem N r := by
  rw [expRem, sub_nonneg]; exact Real.sum_le_exp_of_nonneg hr N

private lemma expRem_le_exp (N : ℕ) {r : ℝ} (hr : 0 ≤ r) : expRem N r ≤ Real.exp r := by
  rw [expRem]
  linarith [Finset.sum_nonneg fun m (_ : m ∈ Finset.range N) ↦
    div_nonneg (pow_nonneg hr m) (Nat.cast_nonneg (m.factorial))]

private lemma expRem_succ_le (N : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    expRem (N + 1) r ≤ expRem N r := by
  simp only [expRem, Finset.sum_range_succ]
  linarith [div_nonneg (pow_nonneg hr N) (Nat.cast_nonneg N.factorial)]

private lemma expRem_mono (N : ℕ) : MonotoneOn (expRem N) (Set.Ici 0) := by
  induction N with
  | zero =>
      intro a _ b _ hab; simp only [expRem, Finset.range_zero, Finset.sum_empty, sub_zero]
      exact Real.exp_le_exp.mpr hab
  | succ N _ =>
      intro a ha b _ hab
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · have hderiv : ∀ x : ℝ, HasDerivAt (expRem (N + 1)) (expRem N x) x := fun x ↦ by
          have hsum_d : HasDerivAt
              (fun t : ℝ ↦ ∑ m ∈ Finset.range (N + 1), t ^ m / (m.factorial : ℝ))
              (∑ m ∈ Finset.range N, x ^ m / (m.factorial : ℝ)) x := by
            simp_rw [Finset.sum_range_succ']
            simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
            have hd0 := HasDerivAt.fun_sum (u := Finset.range N) fun m _ ↦
              ((hasDerivAt_pow (m + 1) x).div_const (((m + 1).factorial : ℕ) : ℝ))
            convert hd0.add_const (1 : ℝ) using 1
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
            have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
            have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
            push_cast; field_simp [hm1, hmf]
          exact (Real.hasDerivAt_exp x).sub hsum_d
        have hcont : ContinuousOn (expRem (N + 1)) (Set.Icc a b) :=
          (continuous_iff_continuousAt.mpr fun x ↦ (hderiv x).continuousAt).continuousOn
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (expRem (N + 1)) (expRem N)
          hlt hcont (fun x _ ↦ hderiv x)
        have hpos := expRem_nonneg N ((Set.mem_Ici.mp ha).trans hc.1.le)
        rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hslope
        linarith [mul_nonneg hpos (sub_nonneg.mpr hab)]

private lemma tendsto_expRem_zero (r : ℝ) :
    Tendsto (fun N : ℕ ↦ expRem N r) atTop (𝓝 0) := by
  have hsum : HasSum (fun m : ℕ ↦ r ^ m / (m.factorial : ℝ)) (Real.exp r) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (Real.summable_pow_div_factorial r).hasSum
  simpa [expRem, sub_self] using (tendsto_const_nhds (x := Real.exp r)).sub hsum.tendsto_sum_nat

private lemma sum_range_two_mul {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    ∑ m ∈ Finset.range (2 * n), f m =
      (∑ j ∈ Finset.range n, f (2 * j)) + ∑ j ∈ Finset.range n, f (2 * j + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ, Finset.sum_range_succ]; abel

private lemma abs_sinTaylorPoly_sub_sin_le {L : ℝ} (hL : 0 < L) (K : ℕ) (x : ℝ) :
    |(sinTaylorPoly L K).eval x - Real.sin (x / L)| ≤ expRem (2 * K + 2) (|x| / L) := by
  set z : ℝ := x / L
  have hz_abs : |z| = |x| / L := by simp [z, abs_div, abs_of_pos hL]
  have him_sum : (∑ m ∈ Finset.range (2 * (K + 1)),
      (Complex.I * (z : ℂ)) ^ m / (m.factorial : ℂ)).im = (sinTaylorPoly L K).eval x := by
    rw [Complex.im_sum, sum_range_two_mul]
    have heven : ∑ j ∈ Finset.range (K + 1),
        ((Complex.I * (z : ℂ)) ^ (2 * j) / ((2 * j).factorial : ℂ)).im = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [mul_pow, pow_mul, Complex.I_sq]; norm_cast
    have hodd : ∑ j ∈ Finset.range (K + 1),
        ((Complex.I * (z : ℂ)) ^ (2 * j + 1) / ((2 * j + 1).factorial : ℂ)).im =
          (sinTaylorPoly L K).eval x := by
      rw [sinTaylorPoly, eval_sum_finset]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [eval_mul, eval_C, eval_pow, eval_X]
      rw [pow_succ, mul_pow, pow_mul, Complex.I_sq]
      have hre : ((-1 : ℂ) ^ j * (z : ℂ) ^ (2 * j) * (Complex.I * (z : ℂ)) /
          ((2 * j + 1).factorial : ℂ)) =
          (((-1 : ℝ) ^ j * z ^ (2 * j + 1) / (((2 * j + 1).factorial : ℕ) : ℝ) : ℝ) : ℂ) *
            Complex.I := by rw [pow_succ z (2 * j)]; push_cast; ring
      rw [hre, Complex.mul_I_im, Complex.ofReal_re]; simp only [z, div_pow]; ring
    rw [heven, zero_add, hodd]
  have him_exp : (Complex.exp (Complex.I * (z : ℂ))).im = Real.sin z := by
    rw [mul_comm, Complex.exp_mul_I]; simp [Complex.sin_ofReal_re]
  calc |(sinTaylorPoly L K).eval x - Real.sin z|
      = |((Complex.exp (Complex.I * (z : ℂ)) - ∑ m ∈ Finset.range (2 * K + 2),
          (Complex.I * (z : ℂ)) ^ m / (m.factorial : ℂ))).im| := by
        rw [Complex.sub_im, him_exp, show 2 * K + 2 = 2 * (K + 1) by ring, him_sum, abs_sub_comm]
    _ ≤ ‖Complex.exp (Complex.I * (z : ℂ)) - ∑ m ∈ Finset.range (2 * K + 2),
          (Complex.I * (z : ℂ)) ^ m / (m.factorial : ℂ)‖ := Complex.abs_im_le_norm _
    _ ≤ expRem (2 * K + 2) (|x| / L) := by
        have hb := Complex.norm_exp_sub_sum_le_exp_norm_sub_sum (Complex.I * (z : ℂ)) (2 * K + 2)
        rwa [show ‖Complex.I * (z : ℂ)‖ = |x| / L by simp [hz_abs]] at hb

private lemma abs_sinTaylorPoly_deriv_sub_cos_le {L : ℝ} (hL : 0 < L) (K : ℕ) (x : ℝ) :
    |(sinTaylorPoly L K).derivative.eval x - (1 / L) * Real.cos (x / L)| ≤
      (1 / L) * expRem (2 * K + 1) (|x| / L) := by
  set z : ℝ := x / L
  have hz_abs : |z| = |x| / L := by simp [z, abs_div, abs_of_pos hL]
  have hderiv_eval : (sinTaylorPoly L K).derivative.eval x =
      (1 / L) * ∑ j ∈ Finset.range (K + 1),
        (-1 : ℝ) ^ j * z ^ (2 * j) / (((2 * j).factorial : ℕ) : ℝ) := by
    rw [sinTaylorPoly, derivative_sum, eval_sum_finset, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [derivative_C_mul_X_pow]
    simp only [Nat.add_sub_cancel, eval_mul, eval_C, eval_pow, eval_X]
    rw [Nat.factorial_succ, Nat.cast_mul]
    have h1 : (((2 * j + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    have h2 : (((2 * j).factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    simp only [z, div_pow, pow_succ L (2 * j)]; field_simp [h1, h2, hL.ne']
  have hre_sum : (∑ m ∈ Finset.range (2 * K + 1),
      (Complex.I * (z : ℂ)) ^ m / (m.factorial : ℂ)).re =
      ∑ j ∈ Finset.range (K + 1),
        (-1 : ℝ) ^ j * z ^ (2 * j) / (((2 * j).factorial : ℕ) : ℝ) := by
    rw [Finset.sum_range_succ, Complex.add_re, Complex.re_sum, sum_range_two_mul]
    have hodd : ∑ j ∈ Finset.range K,
        ((Complex.I * (z : ℂ)) ^ (2 * j + 1) / ((2 * j + 1).factorial : ℂ)).re = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [pow_succ, mul_pow, pow_mul, Complex.I_sq]
      have hre : ((-1 : ℂ) ^ j * (z : ℂ) ^ (2 * j) * (Complex.I * (z : ℂ)) /
          ((2 * j + 1).factorial : ℂ)) =
          (((-1 : ℝ) ^ j * z ^ (2 * j + 1) / (((2 * j + 1).factorial : ℕ) : ℝ) : ℝ) : ℂ) *
            Complex.I := by rw [pow_succ z (2 * j)]; push_cast; ring
      rw [hre, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
    have heven_term : ∀ j : ℕ,
        ((Complex.I * (z : ℂ)) ^ (2 * j) / ((2 * j).factorial : ℂ)).re =
          (-1 : ℝ) ^ j * z ^ (2 * j) / (((2 * j).factorial : ℕ) : ℝ) := fun j ↦ by
      rw [mul_pow, pow_mul, Complex.I_sq]
      have hc : ((-1 : ℂ) ^ j * (z : ℂ) ^ (2 * j) / ((2 * j).factorial : ℂ)) =
          (((-1 : ℝ) ^ j * z ^ (2 * j) / (((2 * j).factorial : ℕ) : ℝ) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hc, Complex.ofReal_re]
    rw [hodd, add_zero, Finset.sum_range_succ]; simp [heven_term]
  have hre_exp : (Complex.exp (Complex.I * (z : ℂ))).re = Real.cos z := by
    rw [mul_comm, Complex.exp_mul_I]; simp [Complex.cos_ofReal_re]
  rw [hderiv_eval, ← mul_sub, abs_mul, abs_of_pos (one_div_pos.mpr hL)]
  refine mul_le_mul_of_nonneg_left ?_ (one_div_pos.mpr hL).le
  calc |(∑ j ∈ Finset.range (K + 1),
          (-1 : ℝ) ^ j * z ^ (2 * j) / (((2 * j).factorial : ℕ) : ℝ)) - Real.cos z|
      = |(Complex.exp (Complex.I * (z : ℂ)) - ∑ m ∈ Finset.range (2 * K + 1),
          (Complex.I * (z : ℂ)) ^ m / (m.factorial : ℂ)).re| := by
        rw [Complex.sub_re, hre_exp, hre_sum, abs_sub_comm]
    _ ≤ ‖Complex.exp (Complex.I * (z : ℂ)) - ∑ m ∈ Finset.range (2 * K + 1),
          (Complex.I * (z : ℂ)) ^ m / (m.factorial : ℂ)‖ := Complex.abs_re_le_norm _
    _ ≤ expRem (2 * K + 1) (|x| / L) := by
        have hb := Complex.norm_exp_sub_sum_le_exp_norm_sub_sum (Complex.I * (z : ℂ)) (2 * K + 1)
        rwa [show ‖Complex.I * (z : ℂ)‖ = |x| / L by simp [hz_abs]] at hb

private lemma integrable_exp_abs_mul_gaussianReal (A : ℝ) :
    Integrable (fun ξ : ℝ ↦ Real.exp (A * |ξ|)) (gaussianReal 0 1) := by
  have hdom : Integrable (fun ξ : ℝ ↦ Real.exp (A * ξ) + Real.exp ((-A) * ξ))
      (gaussianReal 0 1) :=
    (integrable_exp_mul_gaussianReal A).add (integrable_exp_mul_gaussianReal (-A))
  refine hdom.mono' (Real.continuous_exp.comp (continuous_const.mul continuous_abs)
    |>.measurable.aestronglyMeasurable) (Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rcases le_total 0 ξ with hξ | hξ
  · rw [abs_of_nonneg hξ]; linarith [Real.exp_pos ((-A) * ξ)]
  · rw [abs_of_nonpos hξ, mul_neg, ← neg_mul]; linarith [Real.exp_pos (A * ξ)]

private lemma tendsto_integral_expRem_envelope {a B : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B) (d : ℕ) :
    Tendsto
      (fun K : ℕ ↦ ∫ ξ,
        (B * expRem (2 * K + 1) (a * |ξ|) * (1 + Real.exp (a * |ξ|)) ^ d) ^ 2 ∂gaussianReal 0 1)
      atTop (𝓝 0) ∧
    ∀ K : ℕ, Integrable
      (fun ξ ↦ (B * expRem (2 * K + 1) (a * |ξ|) * (1 + Real.exp (a * |ξ|)) ^ d) ^ 2)
      (gaussianReal 0 1) := by
  let env : ℕ → ℝ → ℝ := fun K ξ ↦
    (B * expRem (2 * K + 1) (a * |ξ|) * (1 + Real.exp (a * |ξ|)) ^ d) ^ 2
  let dom : ℝ → ℝ := fun ξ ↦
    (B * (2 : ℝ) ^ (d + 1)) ^ 2 * Real.exp ((2 * (d + 1) : ℕ) * a * |ξ|)
  have hdom_int : Integrable dom (gaussianReal 0 1) := by
    have heq : dom = fun ξ ↦
        (B * (2 : ℝ) ^ (d + 1)) ^ 2 * Real.exp ((((2 * (d + 1) : ℕ) : ℝ) * a) * |ξ|) := by
      ext ξ; simp only [dom, mul_assoc]
    rw [heq]
    exact (integrable_exp_abs_mul_gaussianReal _).const_mul _
  have hcont_exp : Continuous fun ξ : ℝ ↦ Real.exp (a * |ξ|) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_abs)
  have hcont_env : ∀ K : ℕ, Continuous (env K) := fun K ↦
    (((continuous_const.mul (hcont_exp.sub (continuous_sum_finset _ fun m _ ↦
      (((continuous_const.mul continuous_abs).pow m).div_const _)))).mul
      ((continuous_const.add hcont_exp).pow d)).pow 2)
  have hpt_dom : ∀ K : ℕ, ∀ ξ : ℝ, env K ξ ≤ dom ξ := by
    intro K ξ
    have hr0 : 0 ≤ a * |ξ| := mul_nonneg ha (abs_nonneg ξ)
    have hrem := expRem_le_exp (2 * K + 1) hr0
    have h1 : 1 + Real.exp (a * |ξ|) ≤ 2 * Real.exp (a * |ξ|) := by
      linarith [Real.one_le_exp hr0]
    have hbase : B * expRem (2 * K + 1) (a * |ξ|) * (1 + Real.exp (a * |ξ|)) ^ d ≤
        B * (2 : ℝ) ^ (d + 1) * (Real.exp (a * |ξ|)) ^ (d + 1) := by
      calc B * expRem (2 * K + 1) (a * |ξ|) * (1 + Real.exp (a * |ξ|)) ^ d
          ≤ B * (2 * Real.exp (a * |ξ|)) * (2 * Real.exp (a * |ξ|)) ^ d :=
            mul_le_mul (mul_le_mul_of_nonneg_left
                (hrem.trans (by linarith [Real.exp_pos (a * |ξ|)])) hB)
              (pow_le_pow_left₀ (by positivity) h1 d) (by positivity) (by positivity)
        _ = B * (2 : ℝ) ^ (d + 1) * (Real.exp (a * |ξ|)) ^ (d + 1) := by
            rw [mul_pow, pow_succ', pow_succ']; ring
    have hsq := pow_le_pow_left₀
      (mul_nonneg (mul_nonneg hB (expRem_nonneg _ hr0)) (by positivity)) hbase 2
    calc env K ξ
        ≤ (B * (2 : ℝ) ^ (d + 1)) ^ 2 * ((Real.exp (a * |ξ|)) ^ (d + 1)) ^ 2 := by
          simpa [env, mul_pow] using hsq
      _ = dom ξ := by
          rw [← pow_mul, ← Real.exp_nat_mul]
          simp only [dom]; congr 2; push_cast; ring
  refine ⟨?_, fun K ↦ hdom_int.mono' (hcont_env K).measurable.aestronglyMeasurable
    (Eventually.of_forall fun ξ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt_dom K ξ)⟩
  suffices Tendsto (fun K : ℕ ↦ ∫ ξ, env K ξ ∂gaussianReal 0 1) atTop
      (𝓝 (∫ _ξ : ℝ, (0 : ℝ) ∂gaussianReal 0 1)) by simpa [env] using this
  refine tendsto_integral_of_dominated_convergence dom
    (fun K ↦ (hcont_env K).measurable.aestronglyMeasurable) hdom_int
    (fun K ↦ Eventually.of_forall fun ξ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt_dom K ξ)
    (Eventually.of_forall fun ξ ↦ ?_)
  have hidx : Tendsto (fun K : ℕ ↦ 2 * K + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun K hK ↦ by omega⟩
  simpa [env] using
    ((tendsto_const_nhds.mul ((tendsto_expRem_zero (a * |ξ|)).comp hidx)).mul
      tendsto_const_nhds).pow 2

/-- **Lemma 9** (`arxiv.tex`, lines 1175--1211): For every $h \in \mathbb{R}$,
$C > 0$, and $e > 0$, there exists a real polynomial $p$ with $p(0) = \mathrm{Tanh}(0)$ such that
both $\sup_{\alpha \in [0, C]} \mathbb{E}[(p(\alpha \xi) - \mathrm{Tanh}(\alpha \xi))^2] \le e$
and $\sup_{\alpha \in [0, C]} \mathbb{E}[(p'(\alpha \xi) - \mathrm{Tanh}'(\alpha \xi))^2] \le e$
under $\xi \sim \mathcal{N}(0, 1)$. -/
theorem lemma_approx (h : ℝ) {C : ℝ} (hC : 0 < C) {e : ℝ} (he : 0 < e) :
    ∃ p : Polynomial ℝ,
      p.eval 0 = skTanh h 0 ∧
      (∀ α ∈ Set.Icc 0 C,
        ∫ ξ, (p.eval (α * ξ) - skTanh h (α * ξ)) ^ 2 ∂gaussianReal 0 1 ≤ e) ∧
      (∀ α ∈ Set.Icc 0 C,
        ∫ ξ, (p.derivative.eval (α * ξ) - skTanhDeriv h (α * ξ)) ^ 2
          ∂gaussianReal 0 1 ≤ e) := by
  let M : ℝ := max 2 (24 * C / Real.sqrt e)
  have hM2 : 2 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := by linarith
  let L : ℝ := 2 * M
  have hL4 : 4 ≤ L := by simp only [L]; linarith
  have hL_pos : 0 < L := by linarith
  have htail_val : 64 * C ^ 2 / M ^ 2 ≤ e / 8 := by
    have hM_ge : 24 * C / Real.sqrt e ≤ M := le_max_right _ _
    have hsq := pow_le_pow_left₀ (by positivity) hM_ge 2
    rw [div_pow, Real.sq_sqrt he.le, div_le_iff₀ he] at hsq
    rw [div_le_iff₀ (sq_pos_of_pos hM_pos)]
    have h1 : 576 * C ^ 2 ≤ e * M ^ 2 := by nlinarith
    have h2 : (e / 8) * M ^ 2 = (e * M ^ 2) / 8 := by ring
    rw [h2]; linarith [sq_nonneg C]
  let δ₀ : ℝ := Real.sqrt (e / 8)
  have hδ₀_pos : 0 < δ₀ := Real.sqrt_pos.mpr (by positivity)
  let η : ℝ := min 1 (δ₀ / (L + 1))
  have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hδ₀_pos (by positivity))
  have hη_le_one : η ≤ 1 := min_le_left _ _
  have hη_le_δ₀ : η ≤ δ₀ := (min_le_right _ _).trans (div_le_self hδ₀_pos.le (by linarith))
  obtain ⟨Q, hQ⟩ := exists_polynomial_near_of_continuousOn (-1) 1 (approxTarget h L)
    (continuous_approxTarget h L).continuousOn η hη_pos
  let U : Polynomial ℝ := polyAntideriv (skTanh h 0) Q
  let G : ℝ → ℝ := fun x ↦ U.eval (Real.sin (x / L))
  let F : ℝ → ℝ := fun x ↦ (1 / L) * Real.cos (x / L) * Q.eval (Real.sin (x / L))
  have hQ_bound : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |Q.eval y| ≤ 2 * L + 1 := fun y hy ↦ by
    have hnear := abs_le.mp (hQ y hy).le
    exact abs_le.mpr ⟨by linarith [approxTarget_nonneg h hL_pos.le y],
      by linarith [approxTarget_le_two_mul h hL_pos.le y]⟩
  have hG_bound : ∀ x : ℝ, |G x| ≤ 6 := by
    intro x
    let z := Real.sin (x / L)
    have hz : z ∈ Set.Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
    have heval : G x = skTanh h 0 + ∫ t in (0 : ℝ)..z, Q.eval t :=
      polyAntideriv_eval_eq_integral (skTanh h 0) Q z
    have hsplit : (∫ t in (0 : ℝ)..z, Q.eval t) =
        (∫ t in (0 : ℝ)..z, approxTarget h L t) +
        (∫ t in (0 : ℝ)..z, (Q.eval t - approxTarget h L t)) := by
      calc (∫ t in (0 : ℝ)..z, Q.eval t)
          = ∫ t in (0 : ℝ)..z, (approxTarget h L t + (Q.eval t - approxTarget h L t)) :=
            intervalIntegral.integral_congr fun t _ ↦ by ring
        _ = (∫ t in (0 : ℝ)..z, approxTarget h L t) +
              (∫ t in (0 : ℝ)..z, (Q.eval t - approxTarget h L t)) :=
            intervalIntegral.integral_add ((continuous_approxTarget h L).intervalIntegrable 0 z)
              ((Q.continuous.sub (continuous_approxTarget h L)).intervalIntegrable 0 z)
    have herr : |∫ t in (0 : ℝ)..z, (Q.eval t - approxTarget h L t)| ≤ 1 := by
      have hz_abs : |z - 0| ≤ 1 := by rw [sub_zero, abs_le]; exact hz
      have hni : ‖∫ t in (0 : ℝ)..z, (Q.eval t - approxTarget h L t)‖ ≤ η * |z - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
        rcases Set.mem_uIoc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          exact (hQ t ⟨by linarith [hz.1], by linarith [hz.2]⟩).le
      rw [Real.norm_eq_abs] at hni
      exact hni.trans ((mul_le_mul hη_le_one hz_abs (abs_nonneg _) zero_le_one).trans_eq
        (one_mul 1))
    rw [heval, hsplit]
    exact ((abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))).trans
      (by linarith [abs_skTanh_le_one h 0, abs_integral_approxTarget_le_four h hL4 hz])
  have hF_bound : ∀ x : ℝ, |F x| ≤ 3 := by
    intro x
    have hz : Real.sin (x / L) ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
    simp only [F]
    rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hL_pos)]
    calc (1 / L) * |Real.cos (x / L)| * |Q.eval (Real.sin (x / L))|
        ≤ (1 / L) * 1 * (2 * L + 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity))
            (hQ_bound _ hz) (abs_nonneg _) (by positivity)
      _ = 2 + 1 / L := by field_simp [hL_pos.ne']
      _ ≤ 3 := by linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) hL4]
  have hG_acc : ∀ x : ℝ, |x| ≤ M → |G x - skTanh h x| ≤ δ₀ := by
    intro x hx
    have hxL : |x / L| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hL_pos, div_le_iff₀ hL_pos]; simp only [L]; linarith
    have hz_half : |Real.sin (x / L)| ≤ 1 / 2 := Real.abs_sin_le_abs.trans hxL
    have hxpi : -(Real.pi / 2) ≤ x / L ∧ x / L ≤ Real.pi / 2 := by
      rw [abs_le] at hxL; exact ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩
    have harcsin : L * Real.arcsin (Real.sin (x / L)) = x := by
      rw [Real.arcsin_sin hxpi.1 hxpi.2, mul_div_cancel₀ _ hL_pos.ne']
    have heval : G x = skTanh h 0 + ∫ t in (0 : ℝ)..Real.sin (x / L), Q.eval t :=
      polyAntideriv_eval_eq_integral (skTanh h 0) Q _
    have htanh : skTanh h x =
        skTanh h 0 + ∫ t in (0 : ℝ)..Real.sin (x / L), approxTarget h L t := by
      rw [integral_approxTarget_eq_sub_of_abs_le_half h hL_pos.le hz_half, harcsin]; ring
    have hsub0 : G x - skTanh h x =
        (∫ t in (0 : ℝ)..Real.sin (x / L), Q.eval t) -
          ∫ t in (0 : ℝ)..Real.sin (x / L), approxTarget h L t := by
      rw [heval, htanh]; ring
    have hsub : G x - skTanh h x =
        ∫ t in (0 : ℝ)..Real.sin (x / L), (Q.eval t - approxTarget h L t) := by
      rw [hsub0, ← intervalIntegral.integral_sub (Q.continuous.intervalIntegrable _ _)
        ((continuous_approxTarget h L).intervalIntegrable _ _)]
    rw [hsub]
    have hni : ‖∫ t in (0 : ℝ)..Real.sin (x / L), (Q.eval t - approxTarget h L t)‖ ≤
        η * |Real.sin (x / L) - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
      have hz_bd := abs_le.mp hz_half
      rcases Set.mem_uIoc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact (hQ t ⟨by linarith, by linarith⟩).le
    rw [Real.norm_eq_abs, sub_zero] at hni
    have hz1 : |Real.sin (x / L)| ≤ 1 := hz_half.trans (by norm_num)
    refine hni.trans ((mul_le_mul_of_nonneg_left hz1 hη_pos.le).trans ?_)
    linarith
  have hF_acc : ∀ x : ℝ, |x| ≤ M → |F x - skTanhDeriv h x| ≤ δ₀ := by
    intro x hx
    have hxL : |x / L| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hL_pos, div_le_iff₀ hL_pos]; simp only [L]; linarith
    have hz_half : |Real.sin (x / L)| ≤ 1 / 2 := Real.abs_sin_le_abs.trans hxL
    have hxpi : -(Real.pi / 2) ≤ x / L ∧ x / L ≤ Real.pi / 2 := by
      rw [abs_le] at hxL; exact ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩
    have harcsin : Real.arcsin (Real.sin (x / L)) = x / L := Real.arcsin_sin hxpi.1 hxpi.2
    have hcos_pos : 0 < Real.cos (x / L) := by
      refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩ <;>
        (rw [abs_le] at hxL; linarith [Real.two_le_pi])
    have htarget : approxTarget h L (Real.sin (x / L)) =
        L / Real.cos (x / L) * skTanhDeriv h x := by
      rw [approxTarget_eq_of_abs_le_half h hL_pos.le hz_half, ← Real.cos_arcsin, harcsin,
        mul_div_cancel₀ _ hL_pos.ne']
    have hdiff : F x - skTanhDeriv h x =
        (Real.cos (x / L) / L) *
          (Q.eval (Real.sin (x / L)) - approxTarget h L (Real.sin (x / L))) := by
      simp only [F, htarget]; field_simp [hL_pos.ne', hcos_pos.ne']
    rw [hdiff, abs_mul, abs_div, abs_of_pos hcos_pos, abs_of_pos hL_pos]
    have hz_mem : Real.sin (x / L) ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
    calc Real.cos (x / L) / L *
            |Q.eval (Real.sin (x / L)) - approxTarget h L (Real.sin (x / L))|
        ≤ (1 / L) * η := mul_le_mul
          (div_le_div_of_nonneg_right (Real.cos_le_one _) hL_pos.le)
          (hQ _ hz_mem).le (abs_nonneg _) (by positivity)
      _ ≤ 1 * η := mul_le_mul_of_nonneg_right
          ((one_div_le_one_div_of_le zero_lt_one (by linarith)).trans_eq (by norm_num)) hη_pos.le
      _ ≤ δ₀ := by linarith
  have hcutoff_int : ∀ (g₁ g₂ : ℝ → ℝ) (α : ℝ), α ∈ Set.Icc 0 C →
      Continuous g₁ → Continuous g₂ →
      (∀ x, |g₁ x| ≤ 6) → (∀ x, |g₂ x| ≤ 1) →
      (∀ x, |x| ≤ M → |g₁ x - g₂ x| ≤ δ₀) →
      Integrable (fun ξ : ℝ ↦ (g₁ (α * ξ) - g₂ (α * ξ)) ^ 2) (gaussianReal 0 1) ∧
        ∫ ξ, (g₁ (α * ξ) - g₂ (α * ξ)) ^ 2 ∂gaussianReal 0 1 ≤ e / 4 := by
    intro g₁ g₂ α hα hc₁ hc₂ hb₁ hb₂ hacc
    have hξ2 : Integrable (fun ξ : ℝ ↦ ξ ^ 2) (gaussianReal 0 1) :=
      (integrable_abs_pow_gaussianReal 0 1 2).congr
        (Eventually.of_forall fun ξ ↦ by simp [sq_abs])
    have hint_dom : Integrable (fun ξ : ℝ ↦ δ₀ ^ 2 + (64 * C ^ 2 / M ^ 2) * ξ ^ 2)
        (gaussianReal 0 1) := (integrable_const _).add (hξ2.const_mul _)
    have hpt : ∀ ξ : ℝ, (g₁ (α * ξ) - g₂ (α * ξ)) ^ 2 ≤
        δ₀ ^ 2 + (64 * C ^ 2 / M ^ 2) * ξ ^ 2 := by
      intro ξ
      by_cases hle : |α * ξ| ≤ M
      · have h1 : (g₁ (α * ξ) - g₂ (α * ξ)) ^ 2 ≤ δ₀ ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hacc _ hle) 2
        linarith [mul_nonneg (by positivity : 0 ≤ 64 * C ^ 2 / M ^ 2) (sq_nonneg ξ)]
      · push Not at hle
        have hCξ : M ≤ C * |ξ| := hle.le.trans (by
          rw [abs_mul, abs_of_nonneg hα.1]
          exact mul_le_mul_of_nonneg_right hα.2 (abs_nonneg ξ))
        have h1 : 1 ≤ (C ^ 2 / M ^ 2) * ξ ^ 2 := by
          rw [div_mul_eq_mul_div, one_le_div (sq_pos_of_pos hM_pos)]
          simpa [mul_pow, sq_abs] using pow_le_pow_left₀ hM_pos.le hCξ 2
        have h7 : |g₁ (α * ξ) - g₂ (α * ξ)| ≤ 7 :=
          (abs_sub _ _).trans (by linarith [hb₁ (α * ξ), hb₂ (α * ξ)])
        have h49 : (g₁ (α * ξ) - g₂ (α * ξ)) ^ 2 ≤ 64 := by
          have := pow_le_pow_left₀ (abs_nonneg _) h7 2; rw [sq_abs] at this; linarith
        calc (g₁ (α * ξ) - g₂ (α * ξ)) ^ 2
            ≤ 64 * ((C ^ 2 / M ^ 2) * ξ ^ 2) :=
              (by linarith : _ ≤ (64 : ℝ) * 1).trans
                (mul_le_mul_of_nonneg_left h1 (by positivity))
          _ ≤ δ₀ ^ 2 + (64 * C ^ 2 / M ^ 2) * ξ ^ 2 := by
              linarith [sq_nonneg δ₀,
                show 64 * (C ^ 2 / M ^ 2 * ξ ^ 2) = 64 * C ^ 2 / M ^ 2 * ξ ^ 2 by ring]
    have hcont : Continuous fun ξ : ℝ ↦ (g₁ (α * ξ) - g₂ (α * ξ)) ^ 2 :=
      ((hc₁.comp (continuous_const.mul continuous_id)).sub
        (hc₂.comp (continuous_const.mul continuous_id))).pow 2
    have hint_g : Integrable (fun ξ : ℝ ↦ (g₁ (α * ξ) - g₂ (α * ξ)) ^ 2) (gaussianReal 0 1) :=
      hint_dom.mono' hcont.measurable.aestronglyMeasurable (Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt ξ)
    refine ⟨hint_g, (integral_mono hint_g hint_dom hpt).trans ?_⟩
    have hsq_int : ∫ ξ : ℝ, ξ ^ 2 ∂gaussianReal 0 1 = 1 := by
      simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
    rw [integral_add (integrable_const _) (hξ2.const_mul _), integral_const, probReal_univ,
      one_smul, integral_const_mul, hsq_int, mul_one]
    have hδ_sq : δ₀ ^ 2 = e / 8 := Real.sq_sqrt (by positivity)
    linarith
  -- Step 4: Unified Taylor truncation envelope for both U(SK) - G and (U(SK))' - F.
  obtain ⟨_, CU, hCU, aU, _, hlipU⟩ := isPseudoLipschitz_iff.mp (Polynomial.isPseudoLipschitz U)
  obtain ⟨_, CQ, hCQ, aQ, _, hlipQ⟩ := isPseudoLipschitz_iff.mp (Polynomial.isPseudoLipschitz Q)
  let D : ℕ := max aU (aQ + 1)
  let B : ℝ := 3 * CU + 3 * (1 / L) * CQ + (2 * L + 1) * (1 / L)
  have hB_pos : 0 ≤ B := by positivity
  obtain ⟨htend_env, henv_int⟩ := tendsto_integral_expRem_envelope
    (a := C / L) (B := B) (by positivity) hB_pos D
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (htend_env.eventually (ge_mem_nhds (by positivity : 0 < e / 4)))
  let SK : Polynomial ℝ := sinTaylorPoly L K
  let p : Polynomial ℝ := U.comp SK
  have hp0 : p.eval 0 = skTanh h 0 := by
    simp [p, SK, eval_comp, sinTaylorPoly_eval_zero, U, polyAntideriv_eval_zero]
  have hp_deriv : p.derivative = (Q.comp SK) * SK.derivative := by
    simp [p, derivative_comp, U, polyAntideriv_derivative, mul_comm]
  have hcontG : Continuous G := U.continuous.comp (Real.continuous_sin.comp
    (continuous_id.div_const L))
  have hcontF : Continuous F :=
    (continuous_const.mul (Real.continuous_cos.comp (continuous_id.div_const L))).mul
      (Q.continuous.comp (Real.continuous_sin.comp (continuous_id.div_const L)))
  have hSK_err : ∀ (α : ℝ), α ∈ Set.Icc 0 C → ∀ ξ : ℝ,
      |SK.eval (α * ξ) - Real.sin (α * ξ / L)| ≤ expRem (2 * K + 1) ((C / L) * |ξ|) ∧
      |SK.derivative.eval (α * ξ) - (1 / L) * Real.cos (α * ξ / L)| ≤
        (1 / L) * expRem (2 * K + 1) ((C / L) * |ξ|) ∧
      |SK.eval (α * ξ)| ≤ 1 + Real.exp ((C / L) * |ξ|) := by
    intro α hα ξ
    set r := (C / L) * |ξ|
    have hr0 : 0 ≤ r := by positivity
    have hax0 : 0 ≤ |α * ξ| / L := div_nonneg (abs_nonneg _) hL_pos.le
    have hr_le : |α * ξ| / L ≤ r := by
      rw [abs_mul, abs_of_nonneg hα.1]
      calc α * |ξ| / L ≤ C * |ξ| / L :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hα.2 (abs_nonneg ξ)) hL_pos.le
        _ = r := by simp only [r]; ring
    have hs_err : |SK.eval (α * ξ) - Real.sin (α * ξ / L)| ≤ expRem (2 * K + 1) r :=
      (abs_sinTaylorPoly_sub_sin_le hL_pos K (α * ξ)).trans
        ((expRem_mono (2 * K + 2) (Set.mem_Ici.mpr hax0) (Set.mem_Ici.mpr hr0) hr_le).trans
          (expRem_succ_le (2 * K + 1) hr0))
    have hc_err : |SK.derivative.eval (α * ξ) - (1 / L) * Real.cos (α * ξ / L)| ≤
        (1 / L) * expRem (2 * K + 1) r :=
      (abs_sinTaylorPoly_deriv_sub_cos_le hL_pos K (α * ξ)).trans
        (mul_le_mul_of_nonneg_left
          (expRem_mono (2 * K + 1) (Set.mem_Ici.mpr hax0) (Set.mem_Ici.mpr hr0) hr_le)
          (one_div_pos.mpr hL_pos).le)
    have htri : |SK.eval (α * ξ)| ≤
        |Real.sin (α * ξ / L)| + |SK.eval (α * ξ) - Real.sin (α * ξ / L)| := by
      simpa [add_sub_cancel] using
        abs_add_le (Real.sin (α * ξ / L)) (SK.eval (α * ξ) - Real.sin (α * ξ / L))
    exact ⟨hs_err, hc_err, htri.trans (add_le_add (Real.abs_sin_le_one _)
      (hs_err.trans (expRem_le_exp _ hr0)))⟩
  have hcombine : ∀ (f₁ f₂ g : ℝ → ℝ) (α : ℝ),
      Continuous f₁ → Continuous f₂ →
      Integrable (fun ξ : ℝ ↦ (f₁ (α * ξ) - g (α * ξ)) ^ 2) (gaussianReal 0 1) →
      Integrable (fun ξ : ℝ ↦ (f₂ (α * ξ) - g (α * ξ)) ^ 2) (gaussianReal 0 1) →
      (∫ ξ, (f₂ (α * ξ) - g (α * ξ)) ^ 2 ∂gaussianReal 0 1 ≤ e / 4) →
      (∀ ξ : ℝ, (f₁ (α * ξ) - f₂ (α * ξ)) ^ 2 ≤
        (B * expRem (2 * K + 1) ((C / L) * |ξ|) * (1 + Real.exp ((C / L) * |ξ|)) ^ D) ^ 2) →
      ∫ ξ, (f₁ (α * ξ) - g (α * ξ)) ^ 2 ∂gaussianReal 0 1 ≤ e := by
    intro f₁ f₂ g α hcf₁ hcf₂ hf₁g hf₂g hf₂g_le hpt
    have hf₁₂ : Integrable (fun ξ : ℝ ↦ (f₁ (α * ξ) - f₂ (α * ξ)) ^ 2) (gaussianReal 0 1) :=
      (henv_int K).mono' (((hcf₁.comp (continuous_const.mul continuous_id)).sub
        (hcf₂.comp (continuous_const.mul continuous_id))).pow 2).measurable.aestronglyMeasurable
        (Eventually.of_forall fun ξ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt ξ)
    calc ∫ ξ, (f₁ (α * ξ) - g (α * ξ)) ^ 2 ∂gaussianReal 0 1
        ≤ ∫ ξ, (2 * (f₁ (α * ξ) - f₂ (α * ξ)) ^ 2 +
            2 * (f₂ (α * ξ) - g (α * ξ)) ^ 2) ∂gaussianReal 0 1 :=
          integral_mono hf₁g ((hf₁₂.const_mul 2).add (hf₂g.const_mul 2)) fun ξ ↦ by
            nlinarith [sq_nonneg ((f₁ (α * ξ) - f₂ (α * ξ)) - (f₂ (α * ξ) - g (α * ξ)))]
      _ = 2 * (∫ ξ, (f₁ (α * ξ) - f₂ (α * ξ)) ^ 2 ∂gaussianReal 0 1) +
            2 * (∫ ξ, (f₂ (α * ξ) - g (α * ξ)) ^ 2 ∂gaussianReal 0 1) := by
          rw [integral_add (hf₁₂.const_mul 2) (hf₂g.const_mul 2),
            integral_const_mul, integral_const_mul]
      _ ≤ 2 * (e / 4) + 2 * (e / 4) := add_le_add
          (mul_le_mul_of_nonneg_left ((integral_mono hf₁₂ (henv_int K) hpt).trans (hK K le_rfl))
            zero_le_two)
          (mul_le_mul_of_nonneg_left hf₂g_le zero_le_two)
      _ = e := by ring
  refine ⟨p, hp0, fun α hα ↦ ?_, fun α hα ↦ ?_⟩
  · obtain ⟨hGt_int, hGt_le⟩ := hcutoff_int G (skTanh h) α hα hcontG (continuous_skTanh h)
      hG_bound (abs_skTanh_le_one h) hG_acc
    have hp_int : Integrable (fun ξ : ℝ ↦ (p.eval (α * ξ) - skTanh h (α * ξ)) ^ 2)
        (gaussianReal 0 1) := by
      simpa [zero_add] using
        (isPseudoLipschitz_poly_sub_skTanh_sq p h).integrable_comp_affine_gaussianReal 0 α 0 1
    refine hcombine (fun x ↦ p.eval x) G (skTanh h) α p.continuous hcontG hp_int hGt_int hGt_le
      fun ξ ↦ ?_
    obtain ⟨hsin_err, _, hSK_abs⟩ := hSK_err α hα ξ
    set r := (C / L) * |ξ|
    have hr0 : 0 ≤ r := by positivity
    have h1E : 1 ≤ 1 + Real.exp r := by linarith [Real.exp_pos r]
    have hpow_le : 1 + |SK.eval (α * ξ)| ^ aU + |Real.sin (α * ξ / L)| ^ aU ≤
        3 * (1 + Real.exp r) ^ D := by
      linarith [pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one (α * ξ / L)) (n := aU),
        (pow_le_pow_left₀ (abs_nonneg _) hSK_abs aU).trans
          (pow_le_pow_right₀ h1E (le_max_left aU (aQ + 1))),
        one_le_pow₀ h1E (n := D)]
    have habs : |p.eval (α * ξ) - G (α * ξ)| ≤
        B * expRem (2 * K + 1) r * (1 + Real.exp r) ^ D := by
      simp only [p, G, eval_comp]
      refine (hlipU _ _).trans ((mul_le_mul (mul_le_mul_of_nonneg_left hsin_err hCU.le) hpow_le
        (by positivity) (mul_nonneg hCU.le (expRem_nonneg _ hr0))).trans ?_)
      have hrest : 0 ≤ 3 * (1 / L) * CQ + (2 * L + 1) * (1 / L) := by positivity
      have hB_ge : 3 * CU ≤ B := by simp only [B]; linarith
      nlinarith [mul_nonneg (expRem_nonneg (2 * K + 1) hr0)
        (by positivity : 0 ≤ (1 + Real.exp r) ^ D)]
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  · obtain ⟨hFt_int, hFt_le⟩ := hcutoff_int F (skTanhDeriv h) α hα hcontF
      (continuous_skTanhDeriv h) (fun x ↦ (hF_bound x).trans (by norm_num))
      (abs_skTanhDeriv_le_one h) hF_acc
    have hp_int : Integrable (fun ξ : ℝ ↦ (p.derivative.eval (α * ξ) - skTanhDeriv h (α * ξ)) ^ 2)
        (gaussianReal 0 1) := by
      simpa [zero_add] using
        (((Polynomial.isPseudoLipschitz p.derivative).sub
          (isPseudoLipschitz_skTanhDeriv h)).sq).integrable_comp_affine_gaussianReal 0 α 0 1
    refine hcombine (fun x ↦ p.derivative.eval x) F (skTanhDeriv h) α p.derivative.continuous
      hcontF hp_int hFt_int hFt_le fun ξ ↦ ?_
    obtain ⟨hsin_err, hcos_err, hSK_abs⟩ := hSK_err α hα ξ
    set r := (C / L) * |ξ|
    have hr0 : 0 ≤ r := by positivity
    have h1E : 1 ≤ 1 + Real.exp r := by linarith [Real.exp_pos r]
    have hSKd_abs : |SK.derivative.eval (α * ξ)| ≤ (1 / L) * (1 + Real.exp r) := by
      have htri : |SK.derivative.eval (α * ξ)| ≤ |(1 / L) * Real.cos (α * ξ / L)| +
          |SK.derivative.eval (α * ξ) - (1 / L) * Real.cos (α * ξ / L)| := by
        simpa [add_sub_cancel] using abs_add_le ((1 / L) * Real.cos (α * ξ / L))
          (SK.derivative.eval (α * ξ) - (1 / L) * Real.cos (α * ξ / L))
      have h1 : |(1 / L) * Real.cos (α * ξ / L)| ≤ 1 / L := by
        rw [abs_mul, abs_of_pos (one_div_pos.mpr hL_pos)]
        exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
      linarith [hcos_err.trans (mul_le_mul_of_nonneg_left (expRem_le_exp _ hr0) (by positivity))]
    have hQ_sin : |Q.eval (Real.sin (α * ξ / L))| ≤ 2 * L + 1 :=
      hQ_bound _ ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
    have hQ_diff : |Q.eval (SK.eval (α * ξ)) - Q.eval (Real.sin (α * ξ / L))| ≤
        3 * CQ * expRem (2 * K + 1) r * (1 + Real.exp r) ^ aQ := by
      have hpow_q : 1 + |SK.eval (α * ξ)| ^ aQ + |Real.sin (α * ξ / L)| ^ aQ ≤
          3 * (1 + Real.exp r) ^ aQ := by
        linarith [pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one (α * ξ / L)) (n := aQ),
          pow_le_pow_left₀ (abs_nonneg _) hSK_abs aQ, one_le_pow₀ h1E (n := aQ)]
      exact (hlipQ _ _).trans ((mul_le_mul (mul_le_mul_of_nonneg_left hsin_err hCQ.le)
        hpow_q (by positivity) (mul_nonneg hCQ.le (expRem_nonneg _ hr0))).trans_eq (by ring))
    have habs : |p.derivative.eval (α * ξ) - F (α * ξ)| ≤
        B * expRem (2 * K + 1) r * (1 + Real.exp r) ^ D := by
      rw [hp_deriv]
      simp only [F, eval_mul, eval_comp]
      have hsplit : Q.eval (SK.eval (α * ξ)) * SK.derivative.eval (α * ξ) -
          (1 / L) * Real.cos (α * ξ / L) * Q.eval (Real.sin (α * ξ / L)) =
          SK.derivative.eval (α * ξ) *
            (Q.eval (SK.eval (α * ξ)) - Q.eval (Real.sin (α * ξ / L))) +
          Q.eval (Real.sin (α * ξ / L)) *
            (SK.derivative.eval (α * ξ) - (1 / L) * Real.cos (α * ξ / L)) := by ring
      rw [hsplit]
      have t1 : |SK.derivative.eval (α * ξ) *
          (Q.eval (SK.eval (α * ξ)) - Q.eval (Real.sin (α * ξ / L)))| ≤
          3 * (1 / L) * CQ * expRem (2 * K + 1) r * (1 + Real.exp r) ^ D := by
        rw [abs_mul]
        refine (mul_le_mul hSKd_abs hQ_diff (abs_nonneg _) (by positivity)).trans ?_
        have heq : ((1 / L) * (1 + Real.exp r)) *
            (3 * CQ * expRem (2 * K + 1) r * (1 + Real.exp r) ^ aQ) =
            3 * (1 / L) * CQ * expRem (2 * K + 1) r * (1 + Real.exp r) ^ (aQ + 1) := by
          rw [pow_succ']; ring
        exact heq.le.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ h1E (le_max_right aU (aQ + 1)))
          (mul_nonneg (by positivity) (expRem_nonneg _ hr0)))
      have t2 : |Q.eval (Real.sin (α * ξ / L)) *
          (SK.derivative.eval (α * ξ) - (1 / L) * Real.cos (α * ξ / L))| ≤
          (2 * L + 1) * (1 / L) * expRem (2 * K + 1) r * (1 + Real.exp r) ^ D := by
        rw [abs_mul]
        refine (mul_le_mul hQ_sin hcos_err (abs_nonneg _) (by positivity)).trans ?_
        have hle := mul_le_mul_of_nonneg_left (one_le_pow₀ h1E (n := D))
          (mul_nonneg (by positivity : 0 ≤ 2 * L + 1)
            (mul_nonneg (by positivity : 0 ≤ 1 / L) (expRem_nonneg (2 * K + 1) hr0)))
        linarith [show (2 * L + 1) * (1 / L * expRem (2 * K + 1) r) * (1 + Real.exp r) ^ D =
          (2 * L + 1) * (1 / L) * expRem (2 * K + 1) r * (1 + Real.exp r) ^ D by ring]
      refine (abs_add_le _ _).trans ((add_le_add t1 t2).trans ?_)
      have hCU0 : 0 ≤ 3 * CU * expRem (2 * K + 1) r * (1 + Real.exp r) ^ D :=
        mul_nonneg (mul_nonneg (by positivity) (expRem_nonneg _ hr0)) (by positivity)
      simp only [B]; linarith
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2

/-! ### Lemma 10: comparison between $\check{q}^l$ and $q^l$ -/

private lemma sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {g : Ω → ℝ} (hg : Integrable g μ)
    (hg2 : Integrable (fun ω ↦ g ω ^ 2) μ) :
    (∫ ω, g ω ∂μ) ^ 2 ≤ ∫ ω, g ω ^ 2 ∂μ := by
  let c : ℝ := ∫ ω, g ω ∂μ
  have hnonneg : 0 ≤ ∫ ω, (g ω - c) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : (fun ω ↦ (g ω - c) ^ 2) = fun ω ↦ g ω ^ 2 - 2 * c * g ω + c ^ 2 := by
    ext ω; ring
  have hint1 : Integrable (fun ω ↦ g ω ^ 2 - 2 * c * g ω) μ := hg2.sub (hg.const_mul _)
  rw [hexp, integral_add hint1 (integrable_const _), integral_sub hg2 (hg.const_mul _),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hnonneg
  change 0 ≤ (∫ ω, g ω ^ 2 ∂μ) - 2 * c * c + c ^ 2 at hnonneg
  linarith

/-- Uniform bound $\|q^l\|_\infty \le \log 2$ on the TAP overlap iterates $q^l$ initialized at $0$
when $t \ge 0$ and $t \lvert\!\lvert\!\lvert S \rvert\!\rvert\!\rvert \le \log 2$
(`arxiv.tex`, lines 1224--1225, 1239--1240). -/
theorem norm_qIter_le_log_two {n : ℕ} {t : ℝ} (ht : 0 ≤ t) (h : ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS_norm : t * rowSumNorm S ≤ Real.log 2) (l : ℕ) :
    ‖qIter t h S 0 l‖ ≤ Real.log 2 := by
  induction l with
  | zero => rw [qIter_zero, norm_zero]; exact (Real.log_pos one_lt_two).le
  | succ l _ => rw [qIter_succ]; exact (norm_qIterStep_le ht S _).trans hS_norm

private lemma abs_integral_poly_sq_sub_skTanh_sq_le (h : ℝ) {e : ℝ} (he : 0 < e)
    (he_small : Real.sqrt e ≤ (1 - Real.log 2) / 10) {p : Polynomial ℝ}
    (hp : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      ∫ ξ, (p.eval (α * ξ) - skTanh h (α * ξ)) ^ 2 ∂gaussianReal 0 1 ≤ e)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    |(∫ ξ, p.eval (α * ξ) ^ 2 ∂gaussianReal 0 1) -
        ∫ ξ, skTanh h (α * ξ) ^ 2 ∂gaussianReal 0 1| ≤ 3 * Real.sqrt e := by
  have hp_sq_int : Integrable (fun ξ : ℝ ↦ p.eval (α * ξ) ^ 2) (gaussianReal 0 1) := by
    simpa [zero_add] using
      (Polynomial.isPseudoLipschitz p).sq.integrable_comp_affine_gaussianReal 0 α 0 1
  have ht_sq_int : Integrable (fun ξ : ℝ ↦ skTanh h (α * ξ) ^ 2) (gaussianReal 0 1) := by
    simpa [zero_add] using
      (isPseudoLipschitz_skTanh h).sq.integrable_comp_affine_gaussianReal 0 α 0 1
  have hdiff_sq_int : Integrable (fun ξ : ℝ ↦ (p.eval (α * ξ) - skTanh h (α * ξ)) ^ 2)
      (gaussianReal 0 1) := by
    simpa [zero_add] using
      (isPseudoLipschitz_poly_sub_skTanh_sq p h).integrable_comp_affine_gaussianReal 0 α 0 1
  have hdiff_abs_int : Integrable (fun ξ : ℝ ↦ |p.eval (α * ξ) - skTanh h (α * ξ)|)
      (gaussianReal 0 1) := by
    have hdom := (integrable_const (1 : ℝ)).add hdiff_sq_int
    have hc : Continuous fun ξ : ℝ ↦ |p.eval (α * ξ) - skTanh h (α * ξ)| :=
      ((p.continuous.comp (continuous_const.mul continuous_id)).sub
        ((continuous_skTanh h).comp (continuous_const.mul continuous_id))).abs
    refine hdom.mono' hc.measurable.aestronglyMeasurable (Eventually.of_forall fun ξ ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_abs]
    nlinarith [sq_nonneg (|p.eval (α * ξ) - skTanh h (α * ξ)| - 1),
      sq_abs (p.eval (α * ξ) - skTanh h (α * ξ))]
  have hcs : ∫ ξ, |p.eval (α * ξ) - skTanh h (α * ξ)| ∂gaussianReal 0 1 ≤ Real.sqrt e := by
    have hsq := sq_integral_le_integral_sq (gaussianReal 0 1) hdiff_abs_int
      (by simpa [sq_abs] using hdiff_sq_int)
    exact Real.le_sqrt_of_sq_le (hsq.trans (by simpa [sq_abs] using hp α hα))
  have he_le_sqrt : e ≤ Real.sqrt e := by
    have hsqrt_le_one : Real.sqrt e ≤ 1 := he_small.trans (by linarith [Real.log_pos one_lt_two])
    calc e = Real.sqrt e * Real.sqrt e := (Real.mul_self_sqrt he.le).symm
      _ ≤ 1 * Real.sqrt e := mul_le_mul_of_nonneg_right hsqrt_le_one (Real.sqrt_nonneg e)
      _ = Real.sqrt e := one_mul _
  rw [← integral_sub hp_sq_int ht_sq_int]
  calc |∫ ξ, (p.eval (α * ξ) ^ 2 - skTanh h (α * ξ) ^ 2) ∂gaussianReal 0 1|
      ≤ ∫ ξ, |p.eval (α * ξ) ^ 2 - skTanh h (α * ξ) ^ 2| ∂gaussianReal 0 1 :=
        abs_integral_le_integral_abs
    _ ≤ ∫ ξ, (2 * |p.eval (α * ξ) - skTanh h (α * ξ)| +
          (p.eval (α * ξ) - skTanh h (α * ξ)) ^ 2) ∂gaussianReal 0 1 := by
        refine integral_mono (hp_sq_int.sub ht_sq_int).abs
          ((hdiff_abs_int.const_mul 2).add hdiff_sq_int) fun ξ ↦ ?_
        have hid : p.eval (α * ξ) ^ 2 - skTanh h (α * ξ) ^ 2 =
            2 * skTanh h (α * ξ) * (p.eval (α * ξ) - skTanh h (α * ξ)) +
              (p.eval (α * ξ) - skTanh h (α * ξ)) ^ 2 := by ring
        rw [hid]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos zero_lt_two,
          abs_of_nonneg (sq_nonneg (p.eval (α * ξ) - skTanh h (α * ξ)))]
        nlinarith [abs_skTanh_le_one h (α * ξ), abs_nonneg (p.eval (α * ξ) - skTanh h (α * ξ))]
    _ = 2 * (∫ ξ, |p.eval (α * ξ) - skTanh h (α * ξ)| ∂gaussianReal 0 1) +
          ∫ ξ, (p.eval (α * ξ) - skTanh h (α * ξ)) ^ 2 ∂gaussianReal 0 1 := by
        rw [integral_add (hdiff_abs_int.const_mul 2) hdiff_sq_int, integral_const_mul]
    _ ≤ 2 * Real.sqrt e + e := add_le_add (mul_le_mul_of_nonneg_left hcs zero_le_two) (hp α hα)
    _ ≤ 3 * Real.sqrt e := by linarith

/-- Single-matrix version of **Lemma 10** (`arxiv.tex`, lines 1222--1262):
when $t \ge 0$, $S$ has nonnegative entries, and $t \lvert\!\lvert\!\lvert S \rvert\!\rvert\!\rvert
\le \log 2$, any polynomial $p$ satisfying $\sup_{\alpha \in [0, 1]}
\mathbb{E}[(p(\alpha \xi) - \mathrm{Tanh}(\alpha \xi))^2] \le e$ yields $\check{q}^l \ge 0$,
$\|\check{q}^l\|_\infty \le 1$, and $\|\check{q}^l - q^l\|_\infty \le 10 \sqrt{e}$ for all $l$. -/
theorem norm_cqIter_le_one_and_sub_qIter_le {n : ℕ} {t h : ℝ} (ht : 0 ≤ t)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : ∀ i j : Fin n, 0 ≤ S i j)
    (hS_norm : t * rowSumNorm S ≤ Real.log 2) {e : ℝ} (he : 0 < e)
    (he_small : Real.sqrt e ≤ (1 - Real.log 2) / 10) {p : Polynomial ℝ}
    (hp : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      ∫ ξ, (p.eval (α * ξ) - skTanh h (α * ξ)) ^ 2 ∂gaussianReal 0 1 ≤ e) (l : ℕ) :
    (∀ i : Fin n, 0 ≤ cqIter t S p l i) ∧
      ‖cqIter t S p l‖ ≤ 1 ∧ ‖cqIter t S p l - qIter t h S 0 l‖ ≤ 10 * Real.sqrt e := by
  refine ⟨fun i ↦ cqIter_nonneg ht hS p l i, ?_⟩
  induction l with
  | zero =>
      simp only [cqIter_zero, qIter_zero, sub_self, norm_zero, zero_le_one, true_and]
      positivity
  | succ l ih =>
      have h13 : 13 * Real.log 2 ≤ 10 := by linarith [Real.log_two_lt_d9]
      let diffVec : Fin n → ℝ := fun j ↦
        (∫ ξ, p.eval (Real.sqrt (cqIter t S p l j) * ξ) ^ 2 ∂gaussianReal 0 1) -
          skOverlapFun h (qIter t h S 0 l j)
      have hdiff_eq : cqIter t S p (l + 1) - qIter t h S 0 (l + 1) = t • (S *ᵥ diffVec) := by
        ext i
        simp only [Pi.sub_apply, cqIter_succ, qIter_succ, cqIterStep_apply, qIterStep_apply,
          Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, diffVec]
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
      have hdiff_norm : ‖diffVec‖ ≤ 13 * Real.sqrt e := by
        rw [pi_norm_le_iff_of_nonneg (by positivity)]
        intro j
        rw [Real.norm_eq_abs]
        have hn1 : |cqIter t S p l j| ≤ ‖cqIter t S p l‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm (cqIter t S p l) j
        have hα_mem : Real.sqrt (cqIter t S p l j) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr ((le_abs_self _).trans (hn1.trans ih.1))⟩
        have hpart1 : |(∫ ξ, p.eval (Real.sqrt (cqIter t S p l j) * ξ) ^ 2 ∂gaussianReal 0 1) -
            skOverlapFun h (cqIter t S p l j)| ≤ 3 * Real.sqrt e := by
          rw [skOverlapFun_def]
          exact abs_integral_poly_sq_sub_skTanh_sq_le h he he_small hp hα_mem
        have hn2 : |cqIter t S p l j - qIter t h S 0 l j| ≤
            ‖cqIter t S p l - qIter t h S 0 l‖ := by
          simpa [Real.norm_eq_abs] using
            norm_le_pi_norm (cqIter t S p l - qIter t h S 0 l) j
        have hpart2 : |skOverlapFun h (cqIter t S p l j) - skOverlapFun h (qIter t h S 0 l j)| ≤
            10 * Real.sqrt e :=
          (abs_skOverlapFun_sub_le h _ _).trans (hn2.trans ih.2)
        have htri : |diffVec j| ≤
            |(∫ ξ, p.eval (Real.sqrt (cqIter t S p l j) * ξ) ^ 2 ∂gaussianReal 0 1) -
                skOverlapFun h (cqIter t S p l j)| +
              |skOverlapFun h (cqIter t S p l j) - skOverlapFun h (qIter t h S 0 l j)| := by
          simp only [diffVec]
          simpa [sub_add_sub_cancel] using abs_add_le
            ((∫ ξ, p.eval (Real.sqrt (cqIter t S p l j) * ξ) ^ 2 ∂gaussianReal 0 1) -
              skOverlapFun h (cqIter t S p l j))
            (skOverlapFun h (cqIter t S p l j) - skOverlapFun h (qIter t h S 0 l j))
        linarith
      have hsub_bound : ‖cqIter t S p (l + 1) - qIter t h S 0 (l + 1)‖ ≤ 10 * Real.sqrt e := by
        rw [hdiff_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
        calc t * ‖S *ᵥ diffVec‖
            ≤ (t * rowSumNorm S) * ‖diffVec‖ := by
              have := mul_le_mul_of_nonneg_left (norm_mulVec_le_rowSumNorm S diffVec) ht
              linarith
          _ ≤ Real.log 2 * (13 * Real.sqrt e) :=
              mul_le_mul hS_norm hdiff_norm (norm_nonneg _) (Real.log_pos one_lt_two).le
          _ = (13 * Real.log 2) * Real.sqrt e := by ring
          _ ≤ 10 * Real.sqrt e := mul_le_mul_of_nonneg_right h13 (Real.sqrt_nonneg e)
      refine ⟨?_, hsub_bound⟩
      have hq_next := norm_qIter_le_log_two ht h hS_norm (l + 1)
      have htri : ‖cqIter t S p (l + 1)‖ ≤
          ‖qIter t h S 0 (l + 1)‖ + ‖cqIter t S p (l + 1) - qIter t h S 0 (l + 1)‖ := by
        simpa [add_sub_cancel] using
          norm_add_le (qIter t h S 0 (l + 1)) (cqIter t S p (l + 1) - qIter t h S 0 (l + 1))
      linarith

/-- **Lemma 10** (`arxiv.tex`, lines 1222--1262): Under Assumptions 1 and 2, for every $n > 0$ and
$l \in \mathbb{N}$:
(1) $\|q^{(n), l}\|_\infty \le \log 2$;
(2) for any $e > 0$ with $\sqrt{e} \le (1 - \log 2) / 10$ and any polynomial $p$ satisfying
$p(0) = \mathrm{Tanh}(0)$ and
$\sup_{\alpha \in [0, 1]} \mathbb{E}[(p(\alpha \xi) - \mathrm{Tanh}(\alpha \xi))^2] \le e$,
$\check{q}^{(n), 1} = q^{(n), 1}$, $\check{q}^{(n), l} \ge 0$,
$\|\check{q}^{(n), l}\|_\infty \le 1$, and $\|\check{q}^{(n), l} - q^{(n), l}\|_\infty \le 10
\sqrt{e}$. -/
theorem lemma_qcq {S : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ} {K : ℕ → ℝ} {Cs t : ℝ}
    (hK : SatisfiesAssK S K Cs) (ht : SatisfiesAssHT t S) (h : ℝ) {e : ℝ} (he : 0 < e)
    (he_small : Real.sqrt e ≤ (1 - Real.log 2) / 10) {p : Polynomial ℝ}
    (hp0 : p.eval 0 = skTanh h 0)
    (hp : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      ∫ ξ, (p.eval (α * ξ) - skTanh h (α * ξ)) ^ 2 ∂gaussianReal 0 1 ≤ e)
    {n : ℕ} (hn : 0 < n) (l : ℕ) :
    ‖qIter t h (S n) 0 l‖ ≤ Real.log 2 ∧
      cqIter t (S n) p 1 = qIter t h (S n) 0 1 ∧
      (∀ i : Fin n, 0 ≤ cqIter t (S n) p l i) ∧
      ‖cqIter t (S n) p l‖ ≤ 1 ∧
      ‖cqIter t (S n) p l - qIter t h (S n) 0 l‖ ≤ 10 * Real.sqrt e := by
  have hS_norm := (mul_rowSumNorm_lt_log_two hK ht.toNonneg hn).le
  have hS_nonneg := (hK.isVarianceProfile hn).nonneg
  have h1 : cqIter t (S n) p 1 = qIter t h (S n) 0 1 := by
    ext i
    simp [cqIter_succ, cqIter_zero, cqIterStep_apply, qIter_succ, qIter_zero, qIterStep_apply,
      skOverlapFun_zero, hp0]
  exact ⟨norm_qIter_le_log_two ht.pos.le h hS_norm l, h1,
    norm_cqIter_le_one_and_sub_qIter_le ht.pos.le hS_nonneg hS_norm he he_small hp l⟩

/-! ### Literal unsquared recursion in displayed Equation (18) -/

/-- One step of the literal unsquared recursion $\check{q} \mapsto t S \mathbb{E} f(\widecheck{X})$
written in displayed Equation (18) (`arxiv.tex`, lines 1215--1218). -/
noncomputable def cqIterUnsquaredLiteralStep {n : ℕ} (t : ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (f : Polynomial ℝ) (q : Fin n → ℝ) : Fin n → ℝ :=
  t • (S *ᵥ fun j ↦ ∫ ξ, f.eval (Real.sqrt (q j) * ξ) ∂gaussianReal 0 1)

/-- Literal unsquared sequence $\check{q}^0_{\mathrm{lit}} = 0$,
$\check{q}^{l+1}_{\mathrm{lit}} = t S \mathbb{E} f(\widecheck{X}^l_{\mathrm{lit}})$ from displayed
Equation (18) (`arxiv.tex`, lines 1215--1218). -/
noncomputable def cqIterUnsquaredLiteral {n : ℕ} (t : ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (f : Polynomial ℝ) : ℕ → Fin n → ℝ
  | 0 => 0
  | l + 1 => cqIterUnsquaredLiteralStep t S f (cqIterUnsquaredLiteral t S f l)

@[simp]
theorem cqIterUnsquaredLiteral_zero {n : ℕ} (t : ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (f : Polynomial ℝ) :
    cqIterUnsquaredLiteral t S f 0 = 0 := by rfl

@[simp]
theorem cqIterUnsquaredLiteral_succ {n : ℕ} (t : ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (f : Polynomial ℝ) (l : ℕ) :
    cqIterUnsquaredLiteral t S f (l + 1) =
      cqIterUnsquaredLiteralStep t S f (cqIterUnsquaredLiteral t S f l) := by rfl

/-- Genuine $2 \times 2$ variance-profile counterexample for the literal unsquared formula in
displayed Equation (18) (`arxiv.tex`, lines 1215--1218): for $n = 2$,
$S = \frac{1}{2}\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$, $t = 1/2$
($t \lvert\!\lvert\!\lvert S \rvert\!\rvert\!\rvert = 1/4 < \log 2$), and $h = -1$, at $e = 10^{-4}$
($\sqrt{e} = 1/100 \le (1 - \log 2)/10$) EVERY polynomial $p$ satisfying $p(0) = \mathrm{Tanh}(0)$
produces negative entries in `cqIterUnsquaredLiteral` at $l = 1$ (violating $\mathbb{R}_+^n$
membership) and violates $\|\check{q}^1_{\mathrm{lit}} - q^1\|_\infty \le 10 \sqrt{e}$. -/
theorem cqIterUnsquaredLiteral_counterexample :
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else (1 / 2 : ℝ)
    let t : ℝ := 1 / 2
    let h : ℝ := -1
    let e : ℝ := (1 / 100 : ℝ) ^ 2
    IsVarianceProfile S ∧
      0 < t ∧ t * rowSumNorm S < Real.log 2 ∧
      0 < e ∧ Real.sqrt e ≤ (1 - Real.log 2) / 10 ∧
      ∀ p : Polynomial ℝ, p.eval 0 = skTanh h 0 →
        cqIterUnsquaredLiteral t S p 1 0 < 0 ∧
        ¬ (‖cqIterUnsquaredLiteral t S p 1 - qIter t h S 0 1‖ ≤ 10 * Real.sqrt e) := by
  intro S t h e
  have hVP : IsVarianceProfile S := by
    refine isVarianceProfile_iff.mpr ⟨?_, fun i j ↦ ?_, fun i ↦ by simp [S]⟩
    · ext i j; simp only [Matrix.transpose_apply, S, Matrix.of_apply, eq_comm]
    · simp only [S, Matrix.of_apply]; split_ifs <;> norm_num
  have hrow : rowSumNorm S ≤ 1 / 2 := by
    rw [rowSumNorm_le_iff S (by norm_num)]
    intro i; fin_cases i <;> simp [S, Fin.sum_univ_two]
  have hlog_lb : (1 / 2 : ℝ) < Real.log 2 := by
    have hexp_half : Real.exp (1 / 2) < 2 := by
      have hsq : Real.exp (1 / 2) ^ 2 < 2 ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2)]
    exact (Real.log_exp (1 / 2)).symm.trans_lt (Real.log_lt_log (Real.exp_pos _) hexp_half)
  have ht_norm : t * rowSumNorm S < Real.log 2 := by
    change (1 / 2 : ℝ) * rowSumNorm S < Real.log 2
    linarith [rowSumNorm_nonneg S]
  have hsqrt_e : Real.sqrt e = 1 / 100 := Real.sqrt_sq (by positivity)
  have he_small : Real.sqrt e ≤ (1 - Real.log 2) / 10 := by
    rw [hsqrt_e]; linarith [Real.log_two_lt_d9]
  refine ⟨hVP, by norm_num, ht_norm, by positivity, he_small, fun p hp0 ↦ ?_⟩
  have htanh_neg : skTanh h 0 < -(1 / 2) := by
    rw [skTanh_apply, show (0 : ℝ) + h = -1 by simp [h],
      Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, neg_neg]
    have hexp1_gt : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hprod : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
    have hinv_lt : Real.exp (-1) < 1 / 2 := by nlinarith [Real.exp_pos (-1)]
    rw [div_lt_iff₀ (by positivity : 0 < (Real.exp (-1) + Real.exp 1) / 2)]
    linarith
  have hlit_val : cqIterUnsquaredLiteral t S p 1 0 = (1 / 4 : ℝ) * skTanh h 0 := by
    simp only [cqIterUnsquaredLiteral_succ, cqIterUnsquaredLiteral_zero,
      cqIterUnsquaredLiteralStep, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Pi.zero_apply, Real.sqrt_zero, zero_mul, integral_const, probReal_univ, hp0,
      Fin.sum_univ_two, S, t, Matrix.of_apply]
    norm_num; ring
  have hq_val : qIter t h S 0 1 0 = (1 / 4 : ℝ) * skTanh h 0 ^ 2 := by
    simp only [qIter_succ, qIter_zero, qIterStep_apply, Pi.zero_apply,
      skOverlapFun_zero, Fin.sum_univ_two, S, t, Matrix.of_apply]
    norm_num; ring
  refine ⟨by rw [hlit_val]; linarith, fun hle ↦ ?_⟩
  have h0_le : |cqIterUnsquaredLiteral t S p 1 0 - qIter t h S 0 1 0| ≤ 10 * Real.sqrt e := by
    refine le_trans ?_ hle
    simpa [Real.norm_eq_abs] using
      norm_le_pi_norm (cqIterUnsquaredLiteral t S p 1 - qIter t h S 0 1) (0 : Fin 2)
  rw [hlit_val, hq_val, hsqrt_e, abs_le] at h0_le
  linarith [sq_nonneg (skTanh h 0)]

end Papers.arxiv_2604_25535
