module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from:
   Moses Charikar, Prasanna Ramakrishnan, Kangning Wang,
   "An Exposition of Five Candidates Suffice for a Majority",
   arXiv:2606.14666 (v2), https://arxiv.org/abs/2606.14666.
   Original paper copyright (c) 2026 Moses Charikar, Prasanna Ramakrishnan, Kangning Wang,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Stability Recurrence and Optimal Constant (`arXiv:2606.14666`)

Formalization under standard Lean axioms of the recursive stability constant $c^*$, alternating
Taylor bounds on $\exp(-x)$, the recurrence sequence $\alpha_{\mathrm{rec}}$, and its upper bound
$\alpha_{\mathrm{rec}}(k) \le c^* / k$ from Section 3 of Moses Charikar, Prasanna Ramakrishnan,
and Kangning Wang, *An Exposition of Five Candidates Suffice for a Majority* (`arXiv:2606.14666v2`,
`main.tex`, lines 399–415).

## Main declarations

- **Optimal stability constant**:
  - `Papers.arxiv_2606_14666.exists_uStar`, `Papers.arxiv_2606_14666.uStar`,
    `Papers.arxiv_2606_14666.uStar_mem_Icc`,
    `Papers.arxiv_2606_14666.exp_uStar_sub_one`: the unique root
    $u^* \in [3.51286, 3.51287]$ of $\exp(u - 1) = u^2$.
  - `Papers.arxiv_2606_14666.optimalStabilityConst`,
    `Papers.arxiv_2606_14666.optimalStabilityConst_gt`,
    `Papers.arxiv_2606_14666.optimalStabilityConst_lt`: the optimal constant
    $c^* = (u^*)^2 / (u^* - 1) \in (4.9108, 4.91085)$.
- **Alternating Taylor bounds on $\exp(-x)$**:
  - `Papers.arxiv_2606_14666.sum_range_even_le_exp_neg`,
    `Papers.arxiv_2606_14666.exp_neg_le_sum_range_odd`: even lower and odd upper partial-sum
    bounds for $\exp(-x)$ on $[0, \infty)$.
  - `Papers.arxiv_2606_14666.one_sub_exp_neg_le`,
    `Papers.arxiv_2606_14666.exp_neg_le_inv_poly4`,
    `Papers.arxiv_2606_14666.poly5_le_exp_neg`,
    `Papers.arxiv_2606_14666.exp_le_one_add_add_sq`: explicit polynomial bounds derived from the
    alternating Taylor series.
- **Recurrence sequence and sharp upper bound**:
  - `Papers.arxiv_2606_14666.alphaRec`, `Papers.arxiv_2606_14666.alphaRec_zero`,
    `Papers.arxiv_2606_14666.alphaRec_succ`, `Papers.arxiv_2606_14666.alphaRec_nonneg`,
    `Papers.arxiv_2606_14666.alphaRec_le_one`, `Papers.arxiv_2606_14666.alphaRec_le`,
    `Papers.arxiv_2606_14666.alphaRec_antitone`: the recurrence sequence $\alpha_{\mathrm{rec}}(0)
    = 1$, $\alpha_{\mathrm{rec}}(k) = \inf_{1 \le \ell \le k,\, t \in [0, 1]} (1 - t +
    \alpha_{\mathrm{rec}}(k - \ell) t^\ell)$.
  - `Papers.arxiv_2606_14666.alphaRec_le_optimalStabilityConst_div`,
    `Papers.arxiv_2606_14666.nat_mul_alphaRec_le`: sharp upper bound
    $k \cdot \alpha_{\mathrm{rec}}(k) \le c^*$ for all $k \ge 1$.

## Source correspondence

- Section 3 (`main.tex`, lines 399–415, `thm:apx-stable` and proof sketch):
  `Papers.arxiv_2606_14666.uStar`, `Papers.arxiv_2606_14666.optimalStabilityConst`,
  `Papers.arxiv_2606_14666.alphaRec`,
  `Papers.arxiv_2606_14666.alphaRec_le_optimalStabilityConst_div`,
  `Papers.arxiv_2606_14666.nat_mul_alphaRec_le`.

## Formalization notes

- For the upper bound $c^* \in (4.9108, 4.91085)$, see `RecurrenceLowerBound.lean` and
  `README.md#formalization-notes` for the proof-sketch constant note at line 414.
-/

@[expose] public section

namespace Papers.arxiv_2606_14666

section OptimalConstant

private lemma exp_add_two_mul_lt_sq :
    Real.exp (351286 / 100000 - 1) < (351286 / 100000 : ℝ) ^ 2 := by
  have hexp_split :
      Real.exp (351286 / 100000 - 1) = Real.exp 1 ^ 2 * Real.exp (51286 / 100000) := by
    rw [show (351286 / 100000 - 1 : ℝ) = (1 + 1) + 51286 / 100000 by norm_num,
      Real.exp_add, Real.exp_add, sq]
  have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he_sq : Real.exp 1 ^ 2 < 2.7182818286 ^ 2 := by nlinarith [Real.exp_pos 1]
  have hx_ub :
      Real.exp (51286 / 100000) ≤
        (∑ m ∈ Finset.range 8, (51286 / 100000 : ℝ) ^ m / m.factorial) +
          (51286 / 100000 : ℝ) ^ 8 * (8 + 1) / (Nat.factorial 8 * 8) :=
    Real.exp_bound' (by norm_num) (by norm_num) (by decide)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hx_ub
  norm_num at hx_ub
  rw [hexp_split]
  nlinarith [sq_nonneg (Real.exp 1), Real.exp_pos (51286 / 100000)]

private lemma sq_lt_exp_add_two_mul :
    (351287 / 100000 : ℝ) ^ 2 < Real.exp (351287 / 100000 - 1) := by
  have hexp_split :
      Real.exp (351287 / 100000 - 1) = Real.exp 1 ^ 2 * Real.exp (51287 / 100000) := by
    rw [show (351287 / 100000 - 1 : ℝ) = (1 + 1) + 51287 / 100000 by norm_num,
      Real.exp_add, Real.exp_add, sq]
  have h1 : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
  have he_sq : 2.7182818283 ^ 2 < Real.exp 1 ^ 2 := by nlinarith
  have hx_lb :
      ∑ m ∈ Finset.range 8, (51287 / 100000 : ℝ) ^ m / m.factorial ≤
        Real.exp (51287 / 100000) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 8
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hx_lb
  norm_num at hx_lb
  rw [hexp_split]
  nlinarith

/-- Existence of a root $u^* \in [3.51286, 3.51287]$ of $\exp(u - 1) = u^2$. -/
theorem exists_uStar :
    ∃ u ∈ Set.Icc (351286 / 100000 : ℝ) (351287 / 100000), Real.exp (u - 1) = u ^ 2 := by
  let f : ℝ → ℝ := fun u ↦ Real.exp (u - 1) - u ^ 2
  have hcont : ContinuousOn f (Set.Icc (351286 / 100000) (351287 / 100000)) :=
    Continuous.continuousOn (by fun_prop)
  obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc
    (by norm_num : (351286 / 100000 : ℝ) ≤ 351287 / 100000) hcont
    ⟨sub_nonpos.mpr exp_add_two_mul_lt_sq.le, sub_nonneg.mpr sq_lt_exp_add_two_mul.le⟩
  exact ⟨u, hu_mem, sub_eq_zero.mp hu_eq⟩

/-- The fixed-point constant $u^* \in [3.51286, 3.51287]$ satisfying $\exp(u^* - 1) = (u^*)^2$. -/
noncomputable def uStar : ℝ := Classical.choose exists_uStar

/-- Interval enclosure $u^* \in [3.51286, 3.51287]$. -/
theorem uStar_mem_Icc : uStar ∈ Set.Icc (351286 / 100000 : ℝ) (351287 / 100000) :=
  (Classical.choose_spec exists_uStar).1

/-- Defining transcendental identity $\exp(u^* - 1) = (u^*)^2$. -/
theorem exp_uStar_sub_one : Real.exp (uStar - 1) = uStar ^ 2 :=
  (Classical.choose_spec exists_uStar).2

private lemma uStar_lower : (351286 / 100000 : ℝ) ≤ uStar := uStar_mem_Icc.1
private lemma uStar_upper : uStar ≤ (351287 / 100000 : ℝ) := uStar_mem_Icc.2
private lemma uStar_sub_one_pos : 0 < uStar - 1 := by linarith [uStar_lower]

/-- The optimal asymptotic stability constant $c^* = (u^*)^2 / (u^* - 1) = 4.91081496\ldots$. -/
noncomputable def optimalStabilityConst : ℝ := uStar ^ 2 / (uStar - 1)

/-- Definitional unfolding of `optimalStabilityConst`. -/
lemma optimalStabilityConst_def : optimalStabilityConst = uStar ^ 2 / (uStar - 1) := rfl

private lemma sq_div_sub_one_mono {u v : ℝ} (hv : 3 ≤ v) (hvu : v ≤ u) :
    v ^ 2 / (v - 1) ≤ u ^ 2 / (u - 1) := by
  have hv1 : 0 < v - 1 := by linarith
  have hu1 : 0 < u - 1 := by linarith
  rw [div_le_div_iff₀ hv1 hu1]
  have hprod : 0 ≤ (u - v) * ((u - 1) * (v - 1) - 1) :=
    mul_nonneg (sub_nonneg.mpr hvu) (by nlinarith)
  linarith

/-- Strict lower bound $4.9108 < c^*$. -/
theorem optimalStabilityConst_gt : (49108 / 10000 : ℝ) < optimalStabilityConst := by
  have hmono := sq_div_sub_one_mono (by norm_num) uStar_lower
  have hnum : (49108 / 10000 : ℝ) < (351286 / 100000 : ℝ) ^ 2 / (351286 / 100000 - 1) := by
    norm_num
  exact lt_of_lt_of_le hnum hmono

/-- Upper bound $c^* < 4.91085$. -/
theorem optimalStabilityConst_lt : optimalStabilityConst < (491085 / 100000 : ℝ) := by
  have hmono := sq_div_sub_one_mono (by linarith [uStar_lower]) uStar_upper
  have hnum : (351287 / 100000 : ℝ) ^ 2 / (351287 / 100000 - 1) < (491085 / 100000 : ℝ) := by
    norm_num
  exact lt_of_le_of_lt hmono hnum

end OptimalConstant

section AlternatingTaylor

private noncomputable def negExpTaylor (m : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range m, (-x) ^ i / i.factorial

private lemma hasDerivAt_negExpTaylor_succ (m : ℕ) (x : ℝ) :
    HasDerivAt (negExpTaylor (m + 1)) (-negExpTaylor m x) x := by
  have hfun :
      negExpTaylor (m + 1) =
        fun y : ℝ ↦ (1 : ℝ) + ∑ i ∈ Finset.range m, (-y) ^ (i + 1) / (i + 1).factorial := by
    ext y
    unfold negExpTaylor
    rw [Finset.sum_range_succ', add_comm]
    simp
  rw [hfun]
  have hsum :
      HasDerivAt (fun y : ℝ ↦ ∑ i ∈ Finset.range m, (-y) ^ (i + 1) / (i + 1).factorial)
        (∑ i ∈ Finset.range m, -((-x) ^ i / i.factorial)) x := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hpow : HasDerivAt (fun y : ℝ ↦ (-y) ^ (i + 1)) ((i + 1 : ℝ) * (-x) ^ i * (-1)) x := by
      convert (hasDerivAt_neg x).pow (i + 1) using 1
      simp only [Nat.add_sub_cancel]
      push_cast
      ring
    convert hpow.div_const ((i + 1).factorial : ℝ) using 1
    have hfact : ((i + 1).factorial : ℝ) = (i + 1 : ℝ) * (i.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ i
    rw [hfact]
    have hi1 : (i + 1 : ℝ) ≠ 0 := by positivity
    field_simp
  simpa [negExpTaylor, Finset.sum_neg_distrib] using hsum.const_add (1 : ℝ)

private lemma alt_taylor_nonneg (m : ℕ) :
    ∀ x : ℝ, 0 ≤ x → 0 ≤ (-1 : ℝ) ^ m * (Real.exp (-x) - negExpTaylor m x) := by
  induction m with
  | zero =>
    intro x _
    simp [negExpTaylor, Real.exp_nonneg]
  | succ m ih =>
    intro x hx
    let h : ℝ → ℝ := fun y ↦ (-1 : ℝ) ^ (m + 1) * (Real.exp (-y) - negExpTaylor (m + 1) y)
    have hderiv :
        ∀ y : ℝ, HasDerivAt h ((-1 : ℝ) ^ m * (Real.exp (-y) - negExpTaylor m y)) y := by
      intro y
      have hexp : HasDerivAt (fun z : ℝ ↦ Real.exp (-z)) (-Real.exp (-y)) y := by
        convert (Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y) using 1
        · rfl
        · ring
      have hsub := hexp.sub (hasDerivAt_negExpTaylor_succ m y)
      convert hsub.const_mul ((-1 : ℝ) ^ (m + 1)) using 1
      ring
    have hmono : MonotoneOn h (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact Continuous.continuousOn
          (continuous_iff_continuousAt.mpr fun y ↦ (hderiv y).continuousAt)
      · exact fun y _ ↦ (hderiv y).differentiableAt.differentiableWithinAt
      · intro y hy
        rw [interior_Ici] at hy
        rw [(hderiv y).deriv]
        exact ih y hy.le
    have h0 : h 0 = 0 := by
      simp [h, negExpTaylor, Finset.sum_range_succ']
    have hle := hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) hx hx
    simpa [h, h0] using hle

/-- Even partial sums of the alternating Taylor series bound $\exp(-x)$ from below on
$[0, \infty)$. -/
theorem sum_range_even_le_exp_neg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ i ∈ Finset.range (2 * n), (-x) ^ i / i.factorial ≤ Real.exp (-x) := by
  have h := alt_taylor_nonneg (2 * n) x hx
  have hpow : (-1 : ℝ) ^ (2 * n) = 1 := by simp [pow_mul]
  rw [hpow, one_mul, sub_nonneg] at h
  exact h

/-- Odd partial sums of the alternating Taylor series bound $\exp(-x)$ from above on
$[0, \infty)$. -/
theorem exp_neg_le_sum_range_odd (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ ∑ i ∈ Finset.range (2 * n + 1), (-x) ^ i / i.factorial := by
  have h := alt_taylor_nonneg (2 * n + 1) x hx
  have hpow : (-1 : ℝ) ^ (2 * n + 1) = -1 := by simp [pow_succ, pow_mul]
  rw [hpow] at h
  linarith [show negExpTaylor (2 * n + 1) x =
    ∑ i ∈ Finset.range (2 * n + 1), (-x) ^ i / i.factorial from rfl]

/-- Cubic upper bound $1 - \exp(-x) \le x - x^2 / 2 + x^3 / 6$ for $x \ge 0$. -/
theorem one_sub_exp_neg_le {x : ℝ} (hx : 0 ≤ x) :
    1 - Real.exp (-x) ≤ x - x ^ 2 / 2 + x ^ 3 / 6 := by
  have h := sum_range_even_le_exp_neg 2 hx
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  linarith

/-- Rational upper bound $\exp(-x) \le (1 + x + x^2 / 2 + x^3 / 6 + x^4 / 24)^{-1}$ for
$x \ge 0$. -/
theorem exp_neg_le_inv_poly4 {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 / (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24) := by
  have h := Real.sum_le_exp_of_nonneg hx 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  have hpoly : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 ≤ Real.exp x := by linarith
  have hpos : 0 < 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 := by positivity
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ hpos hpoly

/-- Degree-5 polynomial lower bound on $\exp(-y)$ for $y \ge 0$. -/
theorem poly5_le_exp_neg {y : ℝ} (hy : 0 ≤ y) :
    1 - y + y ^ 2 / 2 - y ^ 3 / 6 + y ^ 4 / 24 - y ^ 5 / 120 ≤ Real.exp (-y) := by
  have h := sum_range_even_le_exp_neg 3 hy
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  linarith

/-- Quadratic upper bound $\exp(z) \le 1 + z + z^2$ for $z \in [0, 1]$. -/
theorem exp_le_one_add_add_sq {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    Real.exp z ≤ 1 + z + z ^ 2 := by
  have h := Real.exp_bound' hz0 hz1 (by decide : 0 < 3)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  nlinarith [sq_nonneg z]

end AlternatingTaylor

section RecurrenceDef

/-- The recursive stability sequence $\alpha_{\mathrm{rec}} : \mathbb{N} \to \mathbb{R}$
defined by $\alpha_{\mathrm{rec}}(0) = 1$ and
$\alpha_{\mathrm{rec}}(k) = \inf_{1 \le \ell \le k,\, t \in [0, 1]}
  (1 - t + \alpha_{\mathrm{rec}}(k - \ell) t^\ell)$ for $k \ge 1$. -/
noncomputable def alphaRec : ℕ → ℝ :=
  WellFounded.fix Nat.lt_wfRel.wf fun
    | 0, _ => 1
    | m + 1, f =>
      sInf {x : ℝ | ∃ ℓ : ℕ, ∃ hℓ : ℓ ∈ Finset.Icc 1 (m + 1), ∃ t ∈ Set.Icc (0 : ℝ) 1,
        x = 1 - t + f (m + 1 - ℓ) (Nat.sub_lt (Nat.succ_pos m) (Finset.mem_Icc.mp hℓ).1) * t ^ ℓ}

/-- Base value $\alpha_{\mathrm{rec}}(0) = 1$. -/
@[simp]
theorem alphaRec_zero : alphaRec 0 = 1 := by
  rw [alphaRec, WellFounded.fix_eq]

/-- Successor recurrence formula for $\alpha_{\mathrm{rec}}(k + 1)$. -/
theorem alphaRec_succ (k : ℕ) :
    alphaRec (k + 1) =
      sInf {x : ℝ | ∃ ℓ ∈ Finset.Icc 1 (k + 1), ∃ t ∈ Set.Icc (0 : ℝ) 1,
        x = 1 - t + alphaRec (k + 1 - ℓ) * t ^ ℓ} := by
  rw [alphaRec, WellFounded.fix_eq]
  refine congrArg sInf (Set.ext fun x ↦ ?_)
  constructor <;> rintro ⟨ℓ, hℓ, t, ht, rfl⟩ <;> exact ⟨ℓ, hℓ, t, ht, rfl⟩

private lemma alphaRec_bounds (k : ℕ) : 0 ≤ alphaRec k ∧ alphaRec k ≤ 1 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp
    | succ m =>
      let S : Set ℝ :=
        {x : ℝ | ∃ ℓ ∈ Finset.Icc 1 (m + 1), ∃ t ∈ Set.Icc (0 : ℝ) 1,
          x = 1 - t + alphaRec (m + 1 - ℓ) * t ^ ℓ}
      have hS_ne : S.Nonempty :=
        ⟨1, 1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos m⟩, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩
      have hterm_nn : ∀ x ∈ S, 0 ≤ x := by
        rintro x ⟨ℓ, hℓ, t, ht, rfl⟩
        have ha0 : 0 ≤ alphaRec (m + 1 - ℓ) :=
          (ih (m + 1 - ℓ) (by have h1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1; omega)).1
        have ht0 : 0 ≤ t := ht.1
        have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
        positivity
      rw [alphaRec_succ]
      exact ⟨le_csInf hS_ne hterm_nn, csInf_le ⟨0, hterm_nn⟩
        ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos m⟩, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩⟩

/-- Nonnegativity $\alpha_{\mathrm{rec}}(k) \ge 0$ for all $k \in \mathbb{N}$. -/
theorem alphaRec_nonneg (k : ℕ) : 0 ≤ alphaRec k := (alphaRec_bounds k).1

/-- Unit upper bound $\alpha_{\mathrm{rec}}(k) \le 1$ for all $k \in \mathbb{N}$. -/
theorem alphaRec_le_one (k : ℕ) : alphaRec k ≤ 1 := (alphaRec_bounds k).2

/-- Upper-bound characterization of the recurrence infimum for all $k \ge 1$,
$1 \le \ell \le k$, and $t \in [0, 1]$. -/
theorem alphaRec_le (k : ℕ) (hk : 1 ≤ k) (ℓ : ℕ) (hℓ : ℓ ∈ Finset.Icc 1 k)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    alphaRec k ≤ 1 - t + alphaRec (k - ℓ) * t ^ ℓ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [alphaRec_succ]
  refine csInf_le ⟨0, ?_⟩ ⟨ℓ, hℓ, t, ht, rfl⟩
  rintro x ⟨ℓ', _, t', ht', rfl⟩
  have ha0 : 0 ≤ alphaRec (m + 1 - ℓ') := alphaRec_nonneg _
  have ht0 : 0 ≤ t' := ht'.1
  have ht1 : 0 ≤ 1 - t' := sub_nonneg.mpr ht'.2
  positivity

/-- Monotonicity (antitonicity) of $\alpha_{\mathrm{rec}}$ on $\mathbb{N}$. -/
theorem alphaRec_antitone : Antitone alphaRec := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have h := alphaRec_le (k + 1) (Nat.succ_pos k) 1
    (Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos k⟩) 1 ⟨zero_le_one, le_rfl⟩
  simpa using h

end RecurrenceDef

section UpperBound

private lemma upper_step_index_bounds {k : ℕ} (hk : 3 ≤ k) :
    let θ := (uStar - 1) / uStar
    let ℓ := Int.toNat ⌊θ * k + 1 / 2⌋
    2 ≤ ℓ ∧ ℓ ≤ k - 1 ∧ |uStar * ℓ - (uStar - 1) * k| ≤ uStar / 2 := by
  intro θ ℓ
  have hu_pos : 0 < uStar := by linarith [uStar_lower]
  have hθ_lb : 715 / 1000 < θ := by rw [lt_div_iff₀ hu_pos]; nlinarith [uStar_lower, uStar_upper]
  have hθ_ub : θ < 716 / 1000 := by rw [div_lt_iff₀ hu_pos]; nlinarith [uStar_lower, uStar_upper]
  have hk_real : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hfloor_ge : (2 : ℤ) ≤ ⌊θ * k + 1 / 2⌋ := by rw [Int.le_floor]; norm_num; nlinarith
  have hfloor_lt : ⌊θ * k + 1 / 2⌋ < (k : ℤ) := by
    rw [Int.floor_lt]; simp only [Int.cast_natCast]
    have hmul := mul_le_mul_of_nonneg_right hθ_ub.le (by positivity : (0 : ℝ) ≤ k)
    linarith [show (1 / 2 : ℝ) < (284 / 1000 : ℝ) * k by linarith]
  have hℓ2 : 2 ≤ ℓ := by omega
  have hℓk : ℓ ≤ k - 1 := by omega
  have hℓ_cast : (ℓ : ℝ) = (⌊θ * k + 1 / 2⌋ : ℝ) := by
    have h0 : 0 ≤ ⌊θ * k + 1 / 2⌋ := by omega
    exact_mod_cast Int.toNat_of_nonneg h0
  have herr_θ : |(ℓ : ℝ) - θ * k| ≤ 1 / 2 := by
    rw [abs_le, hℓ_cast]
    exact ⟨by linarith [Int.lt_floor_add_one (θ * k + 1 / 2)],
      by linarith [Int.floor_le (θ * k + 1 / 2)]⟩
  have herr_u : |uStar * ℓ - (uStar - 1) * k| ≤ uStar / 2 := by
    have heq : uStar * ℓ - (uStar - 1) * k = uStar * ((ℓ : ℝ) - θ * k) := by
      dsimp [θ]; field_simp [hu_pos.ne']
    rw [heq, abs_mul, abs_of_pos hu_pos]
    nlinarith
  exact ⟨hℓ2, hℓk, herr_u⟩

private lemma upper_step_alg_ineq {k ℓ : ℕ} (hℓ2 : 2 ≤ ℓ) (hℓk : ℓ ≤ k - 1)
    (herr : |uStar * ℓ - (uStar - 1) * k| ≤ uStar / 2) :
    let x := (uStar - 1) / ℓ
    x - x ^ 2 / 2 + x ^ 3 / 6 + 1 / ((uStar - 1) * (k - ℓ)) ≤ optimalStabilityConst / k := by
  intro x
  have hℓ_pos : (0 : ℝ) < ℓ := by positivity
  have hcast_sub : ((k - ℓ : ℕ) : ℝ) = (k : ℝ) - (ℓ : ℝ) := Nat.cast_sub (by omega)
  have hsub_ge1 : (1 : ℝ) ≤ (k : ℝ) - (ℓ : ℝ) := by
    rw [← hcast_sub]
    exact_mod_cast (show 1 ≤ k - ℓ by omega)
  have hkl_pos : (0 : ℝ) < (k : ℝ) - (ℓ : ℝ) := by linarith
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hu1_pos : 0 < uStar - 1 := uStar_sub_one_pos
  have hid :
      (uStar - 1) / ℓ + 1 / ((uStar - 1) * ((k : ℝ) - ℓ)) - optimalStabilityConst / k =
        (uStar * ℓ - (uStar - 1) * k) ^ 2 / (ℓ * ((k : ℝ) - ℓ) * (uStar - 1) * k) := by
    rw [optimalStabilityConst]
    field_simp [hℓ_pos.ne', hkl_pos.ne', hu1_pos.ne', hk_pos.ne']
    ring
  have hquad :
      (uStar * ℓ - (uStar - 1) * k) ^ 2 / (ℓ * ((k : ℝ) - ℓ) * (uStar - 1) * k) ≤
        x ^ 2 / 2 - x ^ 3 / 6 := by
    rw [← sub_nonneg]
    have hdenom_pos : 0 < (ℓ : ℝ) ^ 2 * (uStar - 1) := mul_pos (sq_pos_of_pos hℓ_pos) hu1_pos
    suffices hmul :
        0 ≤ ((x ^ 2 / 2 - x ^ 3 / 6) -
          (uStar * ℓ - (uStar - 1) * k) ^ 2 / (ℓ * ((k : ℝ) - ℓ) * (uStar - 1) * k)) *
          ((ℓ : ℝ) ^ 2 * (uStar - 1)) from
      nonneg_of_mul_nonneg_left hmul hdenom_pos
    have hfactor :
        ((x ^ 2 / 2 - x ^ 3 / 6) -
          (uStar * ℓ - (uStar - 1) * k) ^ 2 / (ℓ * ((k : ℝ) - ℓ) * (uStar - 1) * k)) *
          ((ℓ : ℝ) ^ 2 * (uStar - 1)) =
          ((uStar - 1) ^ 3 / 2 - (uStar - 1) ^ 4 / (6 * ℓ)) -
            (ℓ / (((k : ℝ) - ℓ) * k)) * (uStar * ℓ - (uStar - 1) * k) ^ 2 := by
      dsimp [x]
      field_simp [hℓ_pos.ne', hkl_pos.ne', hu1_pos.ne', hk_pos.ne']
    rw [hfactor]
    have hℓ_ge2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ2
    have hratio_le1 : (ℓ : ℝ) / (((k : ℝ) - (ℓ : ℝ)) * k) ≤ 1 := by
      rw [div_le_one (mul_pos hkl_pos hk_pos)]
      nlinarith
    have herr_sq : (uStar * ℓ - (uStar - 1) * k) ^ 2 ≤ uStar ^ 2 / 4 := by
      have habs := pow_le_pow_left₀ (abs_nonneg _) herr 2
      rw [sq_abs] at habs
      linarith
    have hterm1 :
        (ℓ / (((k : ℝ) - (ℓ : ℝ)) * k)) * (uStar * ℓ - (uStar - 1) * k) ^ 2 ≤ uStar ^ 2 / 4 := by
      calc
        (ℓ / (((k : ℝ) - (ℓ : ℝ)) * k)) * (uStar * ℓ - (uStar - 1) * k) ^ 2
            ≤ 1 * (uStar ^ 2 / 4) :=
          mul_le_mul hratio_le1 herr_sq (sq_nonneg _) zero_le_one
        _ = uStar ^ 2 / 4 := one_mul _
    have hdiv : (uStar - 1) ^ 4 / (6 * ℓ) ≤ (uStar - 1) ^ 4 / 12 := by
      gcongr
      linarith
    have hu1_ge : (251 / 100 : ℝ) ≤ uStar - 1 := by linarith [uStar_lower]
    have hu1_le : uStar - 1 ≤ 252 / 100 := by linarith [uStar_upper]
    have hu_ge : (351 / 100 : ℝ) ≤ uStar := by linarith [uStar_lower]
    have hu_le : uStar ≤ 352 / 100 := by linarith [uStar_upper]
    have h1 : (251 / 100 : ℝ) ^ 3 / 2 ≤ (uStar - 1) ^ 3 / 2 := by gcongr
    have h2 : (uStar - 1) ^ 4 / 12 ≤ (252 / 100 : ℝ) ^ 4 / 12 := by gcongr
    have h3 : uStar ^ 2 / 4 ≤ (352 / 100 : ℝ) ^ 2 / 4 := by gcongr
    linarith
  linarith

/-- Sharp upper bound $\alpha_{\mathrm{rec}}(k) \le c^* / k$ for all $k \ge 1$. -/
theorem alphaRec_le_optimalStabilityConst_div (k : ℕ) (hk : 1 ≤ k) :
    alphaRec k ≤ optimalStabilityConst / k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases lt_trichotomy k 2 with hk1 | rfl | hk3
    · have hk_eq : k = 1 := by omega
      subst hk_eq
      simp only [Nat.cast_one, div_one]
      exact (alphaRec_le_one 1).trans (by linarith [optimalStabilityConst_gt])
    · have h2 := alphaRec_le 2 (by decide) 2 (Finset.mem_Icc.mpr ⟨by decide, le_rfl⟩)
        (1 / 2) ⟨by norm_num, by norm_num⟩
      have h2_bound : alphaRec 2 ≤ 3 / 4 := by linarith [alphaRec_zero]
      have hc2 : (3 / 4 : ℝ) ≤ optimalStabilityConst / 2 := by linarith [optimalStabilityConst_gt]
      simpa using h2_bound.trans hc2
    · obtain ⟨hℓ2, hℓk, herr⟩ := upper_step_index_bounds hk3
      set θ := (uStar - 1) / uStar
      set ℓ := Int.toNat ⌊θ * k + 1 / 2⌋
      have hℓ_mem : ℓ ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      set x := (uStar - 1) / ℓ
      set t := Real.exp (-x)
      have hx_pos : 0 < x := div_pos uStar_sub_one_pos (by positivity)
      have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨(Real.exp_pos (-x)).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx_pos.le)⟩
      have hrec := alphaRec_le k hk ℓ hℓ_mem t ht_mem
      have hIH := ih (k - ℓ) (by omega) (by omega)
      have ht_pow : t ^ ℓ = 1 / uStar ^ 2 := by
        have hℓ_ne : (ℓ : ℝ) ≠ 0 := by positivity
        rw [← Real.exp_nat_mul]
        have hexp_arg : (ℓ : ℝ) * (-x) = -(uStar - 1) := by
          dsimp [x]
          field_simp [hℓ_ne]
        rw [hexp_arg, Real.exp_neg, exp_uStar_sub_one, one_div]
      have hcast_sub : ((k - ℓ : ℕ) : ℝ) = (k : ℝ) - (ℓ : ℝ) := Nat.cast_sub (by omega)
      rw [hcast_sub] at hIH
      have hterm_prod : alphaRec (k - ℓ) * t ^ ℓ ≤ 1 / ((uStar - 1) * ((k : ℝ) - ℓ)) := by
        have ht_pow_nonneg : 0 ≤ t ^ ℓ := pow_nonneg ht_mem.1 ℓ
        calc
          alphaRec (k - ℓ) * t ^ ℓ ≤ (optimalStabilityConst / ((k : ℝ) - ℓ)) * t ^ ℓ :=
            mul_le_mul_of_nonneg_right hIH ht_pow_nonneg
          _ = (uStar ^ 2 / (uStar - 1) / ((k : ℝ) - ℓ)) * (1 / uStar ^ 2) := by
            rw [optimalStabilityConst, ht_pow]
          _ = 1 / ((uStar - 1) * ((k : ℝ) - ℓ)) := by
            have hu_ne : uStar ≠ 0 := by linarith [uStar_lower]
            have hu1_ne : uStar - 1 ≠ 0 := uStar_sub_one_pos.ne'
            have hkl_pos : (0 : ℝ) < ((k - ℓ : ℕ) : ℝ) := by
              have : 1 ≤ k - ℓ := by omega
              positivity
            have hkl_ne : (k : ℝ) - (ℓ : ℝ) ≠ 0 := by linarith
            field_simp
      have hone_sub : 1 - t ≤ x - x ^ 2 / 2 + x ^ 3 / 6 := one_sub_exp_neg_le hx_pos.le
      have halg := upper_step_alg_ineq hℓ2 hℓk herr
      linarith

/-- Linear form of the sharp upper bound: $k \cdot \alpha_{\mathrm{rec}}(k) \le c^*$ for all
$k \ge 1$. -/
theorem nat_mul_alphaRec_le (k : ℕ) (hk : 1 ≤ k) :
    (k : ℝ) * alphaRec k ≤ optimalStabilityConst := by
  have hk_pos : (0 : ℝ) < k := by positivity
  rw [mul_comm, ← le_div_iff₀ hk_pos]
  exact alphaRec_le_optimalStabilityConst_div k hk

end UpperBound

end Papers.arxiv_2606_14666
