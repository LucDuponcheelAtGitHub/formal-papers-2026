module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sophia Li, Shannon Starr, "About the
   Cramér Large Deviation Property for Bell Polynomials", arXiv:2609.06281,
   https://arxiv.org/abs/2609.06281. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2609_06281.RateRegimes

/-!
# Appendix A: The Cramér Argument for the Distribution Function

This module formalizes Appendix A of Sophia Li and Shannon Starr, *About the Cramér Large Deviation
Property for Bell Polynomials* (`arXiv:2609.06281v2`, `BellPolynomialDraft06.tex:1002-1116`):

* The $k$-fold tilted probability mass function $\mu_n^{(k)}(r) = \frac{Q_{k, n} r^n}{F(r)^k}$
  (`pmfMuK`), its agreement $\mu_n^{(1)}(r) = \mu_n(r)$ (`pmfMuK_one`), its normalization
  $\sum_{n = 0}^\infty \mu_n^{(k)}(r) = 1$ (`tsum_pmfMuK`), and its convolution recurrence
  $\mu_n^{(k + 1)}(r) = \sum_{(m, j) \in \mathrm{antidiagonal}(n)} \mu_m(r) \mu_j^{(k)}(r)$
  (`pmfMuK_succ_eq_sum_antidiagonal`).
* The cumulative distribution function
  $\mathcal{D}^{(k)}(x, r) = \sum_{n \le x} \mu_n^{(k)}(r)$ (`cdfDK`), its monotonicity,
  and the upper and lower Chernoff tail bounds (`one_sub_cdfDK_le`, `cdfDK_le`).
* **Lemma A.1 (`BellPolynomialDraft06.tex:1028-1046`)**: logarithmic upper bounds on
  $\mathcal{D}^{(k)}(k \mathcal{M}(s), r)$ for $s \in (0, r)$ (`div_log_cdfDK_le_of_lt`), on
  $1 - \mathcal{D}^{(k)}(k \mathcal{M}(s), r)$ for $s \in (r, R)$
  (`div_log_one_sub_cdfDK_le_of_gt`),
  and on $1 - \mathcal{D}^{(k)}(x, r)$ for $x > k \mathcal{M}(R)$ when $\mathcal{M}(R) < \infty$
  (`div_log_one_sub_cdfDK_le_of_gt_meanMAtRadius`, together with a counterexample
  `exists_div_log_one_sub_cdfDK_gt_unbound_s` to the printed unbound variable $s$ in line 1043).
* First and second moments of $\mu^{(k)}(r)$:
  $\sum_{n = k}^\infty n \mu_n^{(k)}(r) = r \frac{d}{dr} \ln(F(r)^k) = k \mathcal{M}(r)$
  (`tsum_mul_pmfMuK_eq`) and
  $\sum_{n = k}^\infty (n - k \mathcal{M}(r))^2 \mu_n^{(k)}(r) = (r \frac{d}{dr})^2 \ln(F(r)^k) =
  k \mathcal{V}(r)$ (`tsum_sub_sq_mul_pmfMuK_eq`).
* The Chebyshev window lower bounds (`cdfDK_add_sub_cdfDK_sub_ge`,
  `cdfDK_add_sqrt_sub_cdfDK_sub_sqrt_ge_half`) and exponential change-of-measure lower bounds
  (`cdfDK_window_ge_of_lt`, `one_sub_cdfDK_sub_sqrt_ge_of_lt`, `cdfDK_add_sqrt_ge_of_gt`).
* **Theorem A.2 (`BellPolynomialDraft06.tex:1102-1116`)**: exact asymptotic Cramér rate for the
  distribution function as $k \to \infty$ in both regimes $s \in (0, r)$
  (`tendsto_div_log_cdfDK_atTop`) and $s \in (r, R)$ (`tendsto_div_log_one_sub_cdfDK_atTop`),
  together with a counterexample (`exists_div_log_cdfDK_ne_of_fixed_k`) demonstrating that the
  omitted $\lim_{k \to \infty}$ in the display equations of Theorem A.2 is required.
-/

namespace Papers.arxiv_2609_06281

open Filter Topology
open scoped ENNReal Topology

public section

/-! ### Higher-order tilted PMF $\mu_n^{(k)}(r)$ and CDF $\mathcal{D}^{(k)}(x, r)$ -/

/-- The $k$-fold tilted probability mass function (`BellPolynomialDraft06.tex:1009-1013`):
$$\mu_n^{(k)}(r) = \frac{Q_{k, n} r^n}{F(r)^k}.$$
(In line 1011, the numerator is printed with $r^k$, which is repaired to $r^n$ so that
$\sum_{n = k}^\infty \mu_n^{(k)}(r) = 1$ and $\mu_n^{(1)}(r) = \mu_n(r)$ as stated in line 1013.) -/
noncomputable def pmfMuK (w : ℕ → ℕ) (k : ℕ) (r : ℝ) (n : ℕ) : ℝ :=
  (Q w k n * r ^ n) / (genFun w r) ^ k

/-- Definitional unfolding of `pmfMuK`. -/
theorem pmfMuK_apply (w : ℕ → ℕ) (k : ℕ) (r : ℝ) (n : ℕ) :
    pmfMuK w k r n = (Q w k n * r ^ n) / (genFun w r) ^ k := by rfl

/-- Consistency $\mu_n^{(1)}(r) = \mu_n(r)$ for $n \ge 1$ (`BellPolynomialDraft06.tex:1013`). -/
theorem pmfMuK_one (w : ℕ → ℕ) (r : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    pmfMuK w 1 r n = pmfMu w r n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [pmfMuK_apply, pow_one, pmfMu_succ]

/-- Counterexample to the literal exponent $r^k$ in `BellPolynomialDraft06.tex:1011`:
for any combinatorial sequence $w$, $r \in (0, R)$ with $r \ne 1$, and $(k, n) = (1, 2)$,
the literal expression $\frac{Q_{1, 2} r^1}{F(r)^1}$ does not equal $\mu_2(r) =
\frac{Q_{1, 2} r^2}{F(r)}$, violating the consistency identity $\mu_n^{(1)}(r) = \mu_n(r)$ stated
at `BellPolynomialDraft06.tex:1013`. -/
theorem printed_pow_k_ne_pmfMu_two {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) {r : ℝ}
    (hr0 : 0 < r) (hrR : ENNReal.ofReal r < convRadius w) (hr1 : r ≠ 1) :
    (Q w 1 2 * r ^ 1) / (genFun w r) ^ 1 ≠ pmfMu w r 2 := by
  rw [← pmfMuK_one w r (by decide : 1 ≤ 2), pmfMuK_apply]
  have hQ : Q w 1 2 ≠ 0 := ne_of_gt (Q_pos hw le_rfl (by decide))
  have hF : genFun w r ≠ 0 := ne_of_gt (genFun_pos hw hr0 hrR)
  have hr_ne : r ≠ 0 := ne_of_gt hr0
  intro hEq
  have hmul : Q w 1 2 * r ^ 1 = Q w 1 2 * r ^ 2 :=
    (div_left_inj₀ (pow_ne_zero 1 hF)).1 hEq
  have hr_sq : r * 1 = r * r := by
    have := mul_left_cancel₀ hQ hmul
    simpa [sq] using this
  exact hr1 (mul_left_cancel₀ hr_ne hr_sq.symm)

/-- Vanishing $\mu_n^{(k)}(r) = 0$ for $n < k$ (`BellPolynomialDraft06.tex:1009`). -/
@[simp, grind =]
theorem pmfMuK_eq_zero_of_lt (w : ℕ → ℕ) {k n : ℕ} (h : n < k) (r : ℝ) :
    pmfMuK w k r n = 0 := by
  simp [pmfMuK_apply, Q_eq_zero_of_lt w h]

/-- Nonnegativity $\mu_n^{(k)}(r) \ge 0$ for $r \ge 0$. -/
theorem pmfMuK_nonneg (w : ℕ → ℕ) (k : ℕ) {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    0 ≤ pmfMuK w k r n := by
  rw [pmfMuK_apply]
  exact div_nonneg (mul_nonneg (Q_nonneg w k n) (pow_nonneg hr n))
    (pow_nonneg (genFun_nonneg w hr) k)

/-- Strict positivity $\mu_n^{(k)}(r) > 0$ for $1 \le k \le n$ and $r \in (0, R)$. -/
theorem pmfMuK_pos {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {r : ℝ} (hr0 : 0 < r) (hrR : ENNReal.ofReal r < convRadius w) :
    0 < pmfMuK w k r n := by
  rw [pmfMuK_apply]
  exact div_pos (mul_pos (Q_pos hw hk hkn) (pow_pos hr0 n))
    (pow_pos (genFun_pos hw hr0 hrR) k)

/-- Normalization $\sum_{n = 0}^\infty \mu_n^{(k)}(r) = 1$ for $r \in (0, R)$. -/
theorem hasSum_pmfMuK {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) (k : ℕ) {r : ℝ}
    (hr0 : 0 < r) (hrR : ENNReal.ofReal r < convRadius w) :
    HasSum (pmfMuK w k r) 1 := by
  have hF : 0 < (genFun w r) ^ k := pow_pos (genFun_pos hw hr0 hrR) k
  have hsum :=
    (hasSum_Q_mul_pow w hr0.le (summableGenFun_of_lt_convRadius w hr0.le hrR) k).div_const
      ((genFun w r) ^ k)
  rw [div_self (ne_of_gt hF)] at hsum
  exact hsum

/-- Summability of $\mu_n^{(k)}(r)$ for $r \in (0, R)$. -/
theorem summable_pmfMuK {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) (k : ℕ) {r : ℝ}
    (hr0 : 0 < r) (hrR : ENNReal.ofReal r < convRadius w) :
    Summable (pmfMuK w k r) :=
  (hasSum_pmfMuK hw k hr0 hrR).summable

/-- Total sum $\sum_{n = 0}^\infty \mu_n^{(k)}(r) = 1$ for $r \in (0, R)$. -/
theorem tsum_pmfMuK {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) (k : ℕ) {r : ℝ}
    (hr0 : 0 < r) (hrR : ENNReal.ofReal r < convRadius w) :
    (∑' n : ℕ, pmfMuK w k r n) = 1 :=
  (hasSum_pmfMuK hw k hr0 hrR).tsum_eq

/-- Exponential tilting identity relating $\mu_n^{(k)}(s)$ and $\mu_n^{(k)}(r)$
(`BellPolynomialDraft06.tex:1072-1076`):
$$\mu_n^{(k)}(s) = \left(\frac{s}{r}\right)^n \frac{F(r)^k}{F(s)^k} \mu_n^{(k)}(r).$$ -/
theorem pmfMuK_eq_mul_pmfMuK {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) (k : ℕ)
    {r s : ℝ} (hr0 : 0 < r) (hrR : ENNReal.ofReal r < convRadius w)
    (hs0 : 0 < s) (hsR : ENNReal.ofReal s < convRadius w) (n : ℕ) :
    pmfMuK w k s n = (s / r) ^ n * ((genFun w r) ^ k / (genFun w s) ^ k) * pmfMuK w k r n := by
  have hr_ne : r ^ n ≠ 0 := ne_of_gt (pow_pos hr0 n)
  have hFr_ne : (genFun w r) ^ k ≠ 0 := ne_of_gt (pow_pos (genFun_pos hw hr0 hrR) k)
  have hFs_ne : (genFun w s) ^ k ≠ 0 := ne_of_gt (pow_pos (genFun_pos hw hs0 hsR) k)
  rw [pmfMuK_apply, pmfMuK_apply, div_pow]
  field_simp [hr_ne, hFr_ne, hFs_ne]

/-- The cumulative distribution function (`BellPolynomialDraft06.tex:1014-1017`):
$$\mathcal{D}^{(k)}(x, r) = \sum_{n = 0}^\infty \mathbf{1}_{(-\infty, x]}(n) \mu_n^{(k)}(r).$$
(In line 1016, the indicator argument is printed as $\mathbf{1}_{(-\infty, x]}(k)$, which is
repaired to the summation index $n$ so that the tail bounds in lines 1020 and 1024 and Lemma A.1
hold.) -/
noncomputable def cdfDK (w : ℕ → ℕ) (k : ℕ) (x r : ℝ) : ℝ :=
  ∑' n : ℕ, if (n : ℝ) ≤ x then pmfMuK w k r n else 0

/-- Definitional unfolding of `cdfDK`. -/
theorem cdfDK_def (w : ℕ → ℕ) (k : ℕ) (x r : ℝ) :
    cdfDK w k x r = ∑' n : ℕ, if (n : ℝ) ≤ x then pmfMuK w k r n else 0 := by rfl

/-- Counterexample to the literal indicator argument $\mathbf{1}_{(-\infty, x]}(k)$ in
`BellPolynomialDraft06.tex:1016`: for $k \le x$ and $r \in (0, R)$, weighting by the
$n$-independent indicator $\mathbf{1}_{(-\infty, x]}(k)$ yields total mass $1$ rather than
$\mathcal{D}^{(k)}(x, r) < 1$. -/
theorem tsum_printed_indicator_k_pmfMuK_eq_one {w : ℕ → ℕ} (hw : IsCombinatorialSeq w)
    (k : ℕ) {x r : ℝ} (hkx : (k : ℝ) ≤ x) (hr0 : 0 < r) (hrR : ENNReal.ofReal r < convRadius w) :
    (∑' n : ℕ, if (k : ℝ) ≤ x then pmfMuK w k r n else 0) = 1 := by
  simp only [hkx, ↓reduceIte, tsum_pmfMuK hw k hr0 hrR]

/-- Summability of the indicator-weighted series for $\mathcal{D}^{(k)}(x, r)$. -/
theorem summable_cdfDK_term {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) (k : ℕ) (x : ℝ)
    {r : ℝ} (hr0 : 0 < r) (hrR : ENNReal.ofReal r < convRadius w) :
    Summable (fun n : ℕ ↦ if (n : ℝ) ≤ x then pmfMuK w k r n else 0) := by
  refine Summable.of_nonneg_of_le
    (fun n ↦ by split_ifs <;> [exact pmfMuK_nonneg w k hr0.le n; exact le_rfl])
    (fun n ↦ by split_ifs <;> [exact le_rfl; exact pmfMuK_nonneg w k hr0.le n])
    (summable_pmfMuK hw k hr0 hrR)

/-- Summability of the complementary tail series for $1 - \mathcal{D}^{(k)}(x, r)$. -/
theorem summable_one_sub_cdfDK_term {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) (k : ℕ) (x : ℝ)
    {r : ℝ} (hr0 : 0 < r) (hrR : ENNReal.ofReal r < convRadius w) :
    Summable (fun n : ℕ ↦ if x < (n : ℝ) then pmfMuK w k r n else 0) := by
  refine Summable.of_nonneg_of_le
    (fun n ↦ by split_ifs <;> [exact pmfMuK_nonneg w k hr0.le n; exact le_rfl])
    (fun n ↦ by split_ifs <;> [exact le_rfl; exact pmfMuK_nonneg w k hr0.le n])
    (summable_pmfMuK hw k hr0 hrR)

/-- Complementary tail representation $1 - \mathcal{D}^{(k)}(x, r) =
\sum_{n > x} \mu_n^{(k)}(r)$. -/
theorem one_sub_cdfDK_eq_tsum {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) (k : ℕ) (x : ℝ)
    {r : ℝ} (hr0 : 0 < r) (hrR : ENNReal.ofReal r < convRadius w) :
    1 - cdfDK w k x r = ∑' n : ℕ, if x < (n : ℝ) then pmfMuK w k r n else 0 := by
  rw [cdfDK_def, ← tsum_pmfMuK hw k hr0 hrR,
    ← (summable_pmfMuK hw k hr0 hrR).tsum_sub (summable_cdfDK_term hw k x hr0 hrR)]
  refine tsum_congr fun n ↦ ?_
  by_cases h : (n : ℝ) ≤ x
  · have hnot : ¬ (x < (n : ℝ)) := not_lt.2 h
    simp [h, hnot]
  · have hlt : x < (n : ℝ) := not_le.1 h
    simp [h, hlt]

/-- Bounds $0 \le \mathcal{D}^{(k)}(x, r) \le 1$ for $r \in (0, R)$. -/
theorem cdfDK_bounds {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) (k : ℕ) (x : ℝ)
    {r : ℝ} (hr0 : 0 < r) (hrR : ENNReal.ofReal r < convRadius w) :
    0 ≤ cdfDK w k x r ∧ cdfDK w k x r ≤ 1 := by
  refine ⟨?_, ?_⟩
  · rw [cdfDK_def]
    exact tsum_nonneg fun n ↦ by split_ifs <;> [exact pmfMuK_nonneg w k hr0.le n; exact le_rfl]
  · have htail : 0 ≤ 1 - cdfDK w k x r := by
      rw [one_sub_cdfDK_eq_tsum hw k x hr0 hrR]
      exact tsum_nonneg fun n ↦ by split_ifs <;> [exact pmfMuK_nonneg w k hr0.le n; exact le_rfl]
    linarith

/-- Monotonicity of $x \mapsto \mathcal{D}^{(k)}(x, r)$. -/
theorem cdfDK_mono {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) (k : ℕ)
    {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂) {r : ℝ} (hr0 : 0 < r) (hrR : ENNReal.ofReal r < convRadius w) :
    cdfDK w k x₁ r ≤ cdfDK w k x₂ r := by
  rw [cdfDK_def, cdfDK_def]
  refine Summable.tsum_le_tsum (fun n ↦ ?_)
    (summable_cdfDK_term hw k x₁ hr0 hrR) (summable_cdfDK_term hw k x₂ hr0 hrR)
  by_cases h1 : (n : ℝ) ≤ x₁
  · have h2 : (n : ℝ) ≤ x₂ := le_trans h1 hx
    simp [h1, h2]
  · simp only [h1, ↓reduceIte]
    split_ifs
    · exact pmfMuK_nonneg w k hr0.le n
    · exact le_rfl

/-- Difference of CDF values over an interval $(a, b]$:
$$\mathcal{D}^{(k)}(b, r) - \mathcal{D}^{(k)}(a, r) =
  \sum_{a < n \le b} \mu_n^{(k)}(r).$$ -/
theorem cdfDK_sub_cdfDK_eq_tsum {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) (k : ℕ)
    {a b : ℝ} (hab : a ≤ b) {r : ℝ} (hr0 : 0 < r) (hrR : ENNReal.ofReal r < convRadius w) :
    cdfDK w k b r - cdfDK w k a r =
      ∑' n : ℕ, if a < (n : ℝ) ∧ (n : ℝ) ≤ b then pmfMuK w k r n else 0 := by
  rw [cdfDK_def, cdfDK_def,
    ← (summable_cdfDK_term hw k b hr0 hrR).tsum_sub (summable_cdfDK_term hw k a hr0 hrR)]
  refine tsum_congr fun n ↦ ?_
  by_cases h1 : (n : ℝ) ≤ a
  · have h2 : (n : ℝ) ≤ b := le_trans h1 hab
    have hnot : ¬ (a < (n : ℝ)) := not_lt.2 h1
    simp [h1, h2, hnot]
  · have hgt : a < (n : ℝ) := not_le.1 h1
    by_cases h2 : (n : ℝ) ≤ b
    · simp [h1, h2, hgt]
    · simp [h1, h2]

/-! ### Chernoff tail bounds and Lemma A.1 -/

/-- Upper tail Chernoff bound (`BellPolynomialDraft06.tex:1018-1021`):
for $r \in (0, R)$ and $t > 0$ such that $r e^t < R$,
$$1 - \mathcal{D}^{(k)}(x, r) \le \frac{F(r e^t)^k}{e^{x t} F(r)^k}.$$ -/
theorem one_sub_cdfDK_le {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) (k : ℕ) (x : ℝ)
    {r t : ℝ} (hr0 : 0 < r) (hrR : ENNReal.ofReal r < convRadius w)
    (ht : 0 < t) (hrtR : ENNReal.ofReal (r * Real.exp t) < convRadius w) :
    1 - cdfDK w k x r ≤
      (genFun w (r * Real.exp t)) ^ k / (Real.exp (x * t) * (genFun w r) ^ k) := by
  have hrt0 : 0 ≤ r * Real.exp t := mul_nonneg hr0.le (Real.exp_pos t).le
  have hsum_rt := hasSum_Q_mul_pow w hrt0 (summableGenFun_of_lt_convRadius w hrt0 hrtR) k
  have hF_pos : 0 < (genFun w r) ^ k := pow_pos (genFun_pos hw hr0 hrR) k
  rw [one_sub_cdfDK_eq_tsum hw k x hr0 hrR]
  calc
    (∑' n : ℕ, if x < (n : ℝ) then pmfMuK w k r n else 0)
        ≤ ∑' n : ℕ, (Real.exp (-x * t) / (genFun w r) ^ k) *
            (Q w k n * (r * Real.exp t) ^ n) := by
      refine Summable.tsum_le_tsum (fun n ↦ ?_)
        (summable_one_sub_cdfDK_term hw k x hr0 hrR)
        (hsum_rt.summable.mul_left _)
      by_cases h : x < (n : ℝ)
      · simp only [h, ↓reduceIte, pmfMuK_apply, mul_pow, ← Real.exp_nat_mul]
        have hexp_le : 1 ≤ Real.exp (-x * t) * Real.exp ((n : ℝ) * t) := by
          rw [← Real.exp_add, Real.one_le_exp_iff]
          nlinarith
        have hnonneg : 0 ≤ (Q w k n * r ^ n) / (genFun w r) ^ k :=
          div_nonneg (mul_nonneg (Q_nonneg w k n) (pow_nonneg hr0.le n)) hF_pos.le
        calc
          (Q w k n * r ^ n) / (genFun w r) ^ k
              ≤ ((Q w k n * r ^ n) / (genFun w r) ^ k) *
                  (Real.exp (-x * t) * Real.exp ((n : ℝ) * t)) :=
            le_mul_of_one_le_right hnonneg hexp_le
          _ = (Real.exp (-x * t) / (genFun w r) ^ k) *
                (Q w k n * (r ^ n * Real.exp ((n : ℝ) * t))) := by ring
      · simp only [h, ↓reduceIte]
        exact mul_nonneg (div_nonneg (Real.exp_pos _).le hF_pos.le)
          (mul_nonneg (Q_nonneg w k n) (pow_nonneg hrt0 n))
    _ = (Real.exp (-x * t) / (genFun w r) ^ k) *
          (∑' n : ℕ, Q w k n * (r * Real.exp t) ^ n) := tsum_mul_left
    _ = (genFun w (r * Real.exp t)) ^ k / (Real.exp (x * t) * (genFun w r) ^ k) := by
      rw [hsum_rt.tsum_eq, show -x * t = -(x * t) by ring, Real.exp_neg]
      ring

/-- Lower tail Chernoff bound (`BellPolynomialDraft06.tex:1022-1025`):
for $r \in (0, R)$ and $t > 0$,
$$\mathcal{D}^{(k)}(x, r) \le \frac{F(r e^{-t})^k}{e^{-x t} F(r)^k}.$$ -/
theorem cdfDK_le {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) (k : ℕ) (x : ℝ)
    {r t : ℝ} (hr0 : 0 < r) (hrR : ENNReal.ofReal r < convRadius w) (ht : 0 < t) :
    cdfDK w k x r ≤
      (genFun w (r * Real.exp (-t))) ^ k / (Real.exp (-x * t) * (genFun w r) ^ k) := by
  have hrt0 : 0 ≤ r * Real.exp (-t) := mul_nonneg hr0.le (Real.exp_pos (-t)).le
  have hrt_le : r * Real.exp (-t) ≤ r :=
    mul_le_of_le_one_right hr0.le (Real.exp_le_one_iff.2 (by linarith))
  have hrtR : ENNReal.ofReal (r * Real.exp (-t)) < convRadius w :=
    lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hrt_le) hrR
  have hsum_rt := hasSum_Q_mul_pow w hrt0 (summableGenFun_of_lt_convRadius w hrt0 hrtR) k
  have hF_pos : 0 < (genFun w r) ^ k := pow_pos (genFun_pos hw hr0 hrR) k
  rw [cdfDK_def]
  calc
    (∑' n : ℕ, if (n : ℝ) ≤ x then pmfMuK w k r n else 0)
        ≤ ∑' n : ℕ, (Real.exp (x * t) / (genFun w r) ^ k) *
            (Q w k n * (r * Real.exp (-t)) ^ n) := by
      refine Summable.tsum_le_tsum (fun n ↦ ?_)
        (summable_cdfDK_term hw k x hr0 hrR)
        (hsum_rt.summable.mul_left _)
      by_cases h : (n : ℝ) ≤ x
      · simp only [h, ↓reduceIte, pmfMuK_apply, mul_pow, ← Real.exp_nat_mul]
        have hexp_le : 1 ≤ Real.exp (x * t) * Real.exp ((n : ℝ) * (-t)) := by
          rw [← Real.exp_add, Real.one_le_exp_iff]
          nlinarith
        have hnonneg : 0 ≤ (Q w k n * r ^ n) / (genFun w r) ^ k :=
          div_nonneg (mul_nonneg (Q_nonneg w k n) (pow_nonneg hr0.le n)) hF_pos.le
        calc
          (Q w k n * r ^ n) / (genFun w r) ^ k
              ≤ ((Q w k n * r ^ n) / (genFun w r) ^ k) *
                  (Real.exp (x * t) * Real.exp ((n : ℝ) * (-t))) :=
            le_mul_of_one_le_right hnonneg hexp_le
          _ = (Real.exp (x * t) / (genFun w r) ^ k) *
                (Q w k n * (r ^ n * Real.exp ((n : ℝ) * (-t)))) := by ring
      · simp only [h, ↓reduceIte]
        exact mul_nonneg (div_nonneg (Real.exp_pos _).le hF_pos.le)
          (mul_nonneg (Q_nonneg w k n) (pow_nonneg hrt0 n))
    _ = (Real.exp (x * t) / (genFun w r) ^ k) *
          (∑' n : ℕ, Q w k n * (r * Real.exp (-t)) ^ n) := tsum_mul_left
    _ = (genFun w (r * Real.exp (-t))) ^ k / (Real.exp (-x * t) * (genFun w r) ^ k) := by
      rw [hsum_rt.tsum_eq, show x * t = -(-x * t) by ring, Real.exp_neg]
      ring

/-- Strict positivity $\mathcal{D}^{(k)}(x, r) > 0$ whenever $x \ge k \ge 1$ and $r \in (0, R)$. -/
theorem cdfDK_pos_of_ge {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) {k : ℕ} (hk : 1 ≤ k)
    {x : ℝ} (hkx : (k : ℝ) ≤ x) {r : ℝ} (hr0 : 0 < r) (hrR : ENNReal.ofReal r < convRadius w) :
    0 < cdfDK w k x r := by
  rw [cdfDK_def]
  have hterm : 0 < (if (k : ℝ) ≤ x then pmfMuK w k r k else 0) := by
    simp only [hkx, ↓reduceIte]
    exact pmfMuK_pos hw hk le_rfl hr0 hrR
  exact lt_of_lt_of_le hterm
    (Summable.le_tsum (summable_cdfDK_term hw k x hr0 hrR) k
      fun n _ ↦ by split_ifs <;> [exact pmfMuK_nonneg w k hr0.le n; exact le_rfl])

/-- Strict positivity $1 - \mathcal{D}^{(k)}(x, r) > 0$ for every $k \ge 1$, $x \in \mathbb{R}$,
and $r \in (0, R)$. -/
theorem one_sub_cdfDK_pos {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) {k : ℕ} (hk : 1 ≤ k)
    (x : ℝ) {r : ℝ} (hr0 : 0 < r) (hrR : ENNReal.ofReal r < convRadius w) :
    0 < 1 - cdfDK w k x r := by
  rw [one_sub_cdfDK_eq_tsum hw k x hr0 hrR]
  obtain ⟨m, hm⟩ := exists_nat_gt (max x (k : ℝ))
  have hxm : x < (m : ℝ) := lt_of_le_of_lt (le_max_left x (k : ℝ)) hm
  have hkm : k ≤ m := by
    have : (k : ℝ) < (m : ℝ) := lt_of_le_of_lt (le_max_right x (k : ℝ)) hm
    exact_mod_cast this.le
  have hterm : 0 < (if x < (m : ℝ) then pmfMuK w k r m else 0) := by
    simp only [hxm, ↓reduceIte]
    exact pmfMuK_pos hw hk hkm hr0 hrR
  exact lt_of_lt_of_le hterm
    (Summable.le_tsum (summable_one_sub_cdfDK_term hw k x hr0 hrR) m
      fun n _ ↦ by split_ifs <;> [exact pmfMuK_nonneg w k hr0.le n; exact le_rfl])

/-- **Lemma A.1 (Bullet 1, `BellPolynomialDraft06.tex:1031-1035`)**:
For $r \in (0, R)$, $s \in (0, r)$, and $k \ge 1$,
$$\frac{1}{k} \ln\left(\mathcal{D}^{(k)}(k \mathcal{M}(s), r)\right) \le
  \ln\left(\frac{F(s)}{F(r)}\right) - \mathcal{M}(s) \ln\left(\frac{s}{r}\right).$$ -/
theorem div_log_cdfDK_le_of_lt {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) {k : ℕ} (hk : 1 ≤ k)
    {r s : ℝ} (hs0 : 0 < s) (hsr : s < r) (hrR : ENNReal.ofReal r < convRadius w) :
    Real.log (cdfDK w k ((k : ℝ) * meanM w s) r) / (k : ℝ) ≤
      Real.log (genFun w s / genFun w r) - meanM w s * Real.log (s / r) := by
  have hr0 : 0 < r := lt_trans hs0 hsr
  have hsR : ENNReal.ofReal s < convRadius w :=
    lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hsr.le) hrR
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.2 (by omega)
  have hMs : 1 < meanM w s := one_lt_meanM hw hs0 hsR
  have hkx : (k : ℝ) ≤ (k : ℝ) * meanM w s := le_mul_of_one_le_right hk_pos.le hMs.le
  have hD_pos : 0 < cdfDK w k ((k : ℝ) * meanM w s) r := cdfDK_pos_of_ge hw hk hkx hr0 hrR
  set t : ℝ := Real.log (r / s)
  have ht_pos : 0 < t := Real.log_pos ((one_lt_div hs0).2 hsr)
  have hrt_eq : r * Real.exp (-t) = s := by
    have h1 : -t = Real.log (s / r) := by
      dsimp [t]
      rw [← Real.log_inv, inv_div]
    rw [h1, Real.exp_log (div_pos hs0 hr0), mul_div_cancel₀ _ (ne_of_gt hr0)]
  have hbound := cdfDK_le hw k ((k : ℝ) * meanM w s) hr0 hrR ht_pos
  rw [hrt_eq] at hbound
  have hFs_pos : 0 < genFun w s := genFun_pos hw hs0 hsR
  have hFr_pos : 0 < genFun w r := genFun_pos hw hr0 hrR
  have hlog := Real.log_le_log hD_pos hbound
  rw [Real.log_div (ne_of_gt (pow_pos hFs_pos k))
      (ne_of_gt (mul_pos (Real.exp_pos _) (pow_pos hFr_pos k))),
    Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt (pow_pos hFr_pos k)),
    Real.log_exp, Real.log_pow, Real.log_pow] at hlog
  have hdiv := (div_le_div_iff_of_pos_right hk_pos).2 hlog
  have hlog_sr : Real.log (s / r) = -t := by
    dsimp [t]
    rw [← Real.log_inv, inv_div]
  rw [Real.log_div (ne_of_gt hFs_pos) (ne_of_gt hFr_pos), hlog_sr]
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  have hsimp :
      ((k : ℝ) * Real.log (genFun w s) -
        (-((k : ℝ) * meanM w s) * t + (k : ℝ) * Real.log (genFun w r))) / (k : ℝ) =
      Real.log (genFun w s) - Real.log (genFun w r) - meanM w s * (-t) := by
    field_simp [hk_ne]
    ring
  linarith

/-- **Lemma A.1 (Bullet 2, `BellPolynomialDraft06.tex:1036-1040`)**:
For $r \in (0, R)$, $s \in (r, R)$, and $k \ge 1$,
$$\frac{1}{k} \ln\left(1 - \mathcal{D}^{(k)}(k \mathcal{M}(s), r)\right) \le
  \ln\left(\frac{F(s)}{F(r)}\right) - \mathcal{M}(s) \ln\left(\frac{s}{r}\right).$$ -/
theorem div_log_one_sub_cdfDK_le_of_gt {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) {k : ℕ}
    (hk : 1 ≤ k) {r s : ℝ} (hr0 : 0 < r) (hrs : r < s)
    (hsR : ENNReal.ofReal s < convRadius w) :
    Real.log (1 - cdfDK w k ((k : ℝ) * meanM w s) r) / (k : ℝ) ≤
      Real.log (genFun w s / genFun w r) - meanM w s * Real.log (s / r) := by
  have hs0 : 0 < s := lt_trans hr0 hrs
  have hrR : ENNReal.ofReal r < convRadius w :=
    lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hrs.le) hsR
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.2 (by omega)
  have hD_pos : 0 < 1 - cdfDK w k ((k : ℝ) * meanM w s) r :=
    one_sub_cdfDK_pos hw hk ((k : ℝ) * meanM w s) hr0 hrR
  set t : ℝ := Real.log (s / r)
  have ht_pos : 0 < t := Real.log_pos ((one_lt_div hr0).2 hrs)
  have hrt_eq : r * Real.exp t = s := by
    dsimp [t]
    rw [Real.exp_log (div_pos hs0 hr0), mul_div_cancel₀ _ (ne_of_gt hr0)]
  have hrtR : ENNReal.ofReal (r * Real.exp t) < convRadius w := by
    rw [hrt_eq]; exact hsR
  have hbound := one_sub_cdfDK_le hw k ((k : ℝ) * meanM w s) hr0 hrR ht_pos hrtR
  rw [hrt_eq] at hbound
  have hFs_pos : 0 < genFun w s := genFun_pos hw hs0 hsR
  have hFr_pos : 0 < genFun w r := genFun_pos hw hr0 hrR
  have hlog := Real.log_le_log hD_pos hbound
  rw [Real.log_div (ne_of_gt (pow_pos hFs_pos k))
      (ne_of_gt (mul_pos (Real.exp_pos _) (pow_pos hFr_pos k))),
    Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt (pow_pos hFr_pos k)),
    Real.log_exp, Real.log_pow, Real.log_pow] at hlog
  have hdiv := (div_le_div_iff_of_pos_right hk_pos).2 hlog
  rw [Real.log_div (ne_of_gt hFs_pos) (ne_of_gt hFr_pos)]
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  have hsimp :
      ((k : ℝ) * Real.log (genFun w s) -
        ((k : ℝ) * meanM w s * t + (k : ℝ) * Real.log (genFun w r))) / (k : ℝ) =
      Real.log (genFun w s) - Real.log (genFun w r) - meanM w s * t := by
    field_simp [hk_ne]
    ring
  linarith

/-- **Lemma A.1 (Bullet 3, repaired, `BellPolynomialDraft06.tex:1041-1044`)**:
When $R < \infty$ and $F(R) < \infty$ (which holds whenever $\mathcal{M}(R) < \infty$ by
Lemma 3.1), for any $r \in (0, R)$, $k \ge 1$, and $x \in \mathbb{R}$,
$$\frac{1}{k} \ln\left(1 - \mathcal{D}^{(k)}(x, r)\right) \le
  \ln\left(\frac{F(R)}{F(r)}\right) - \frac{x}{k} \ln\left(\frac{R}{r}\right).$$
(In line 1043, the last logarithm is printed as $\ln(s / r)$ with an unbound variable $s$, which is
repaired here to $\ln(R / r)$ matching $\ln(F(R) / F(r))$.) -/
theorem div_log_one_sub_cdfDK_le_of_summableGenFun_radius {w : ℕ → ℕ}
    (hw : IsCombinatorialSeq w) {k : ℕ} (hk : 1 ≤ k)
    (hR_top : convRadius w ≠ ⊤)
    (hsumR : SummableGenFun w (convRadius w).toReal)
    {r : ℝ} (hr0 : 0 < r) (hrR : ENNReal.ofReal r < convRadius w) (x : ℝ) :
    Real.log (1 - cdfDK w k x r) / (k : ℝ) ≤
      Real.log (genFun w (convRadius w).toReal / genFun w r) -
        (x / (k : ℝ)) * Real.log ((convRadius w).toReal / r) := by
  set R : ℝ := (convRadius w).toReal
  have hhrR : r < R := (ENNReal.ofReal_lt_iff_lt_toReal hr0.le hR_top).1 hrR
  have hR0 : 0 < R := lt_trans hr0 hhrR
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.2 (by omega)
  have hD_pos : 0 < 1 - cdfDK w k x r := one_sub_cdfDK_pos hw hk x hr0 hrR
  have hsum_R := hasSum_Q_mul_pow w hR0.le hsumR k
  have hFr_pos : 0 < genFun w r := genFun_pos hw hr0 hrR
  have hFR_pos : 0 < genFun w R := by
    have h1 := Q_one_mul_pow_le_genFun w hR0.le hsumR 0
    have hQ : 0 < Q w 1 1 * R := mul_pos (Q_pos hw le_rfl le_rfl) hR0
    simp only [zero_add, pow_one] at h1
    exact lt_of_lt_of_le hQ h1
  set t : ℝ := Real.log (R / r)
  have ht_pos : 0 < t := Real.log_pos ((one_lt_div hr0).2 hhrR)
  have hrt_eq : r * Real.exp t = R := by
    dsimp [t]
    rw [Real.exp_log (div_pos hR0 hr0), mul_div_cancel₀ _ (ne_of_gt hr0)]
  have hbound :
      1 - cdfDK w k x r ≤ (genFun w R) ^ k / (Real.exp (x * t) * (genFun w r) ^ k) := by
    rw [one_sub_cdfDK_eq_tsum hw k x hr0 hrR]
    calc
      (∑' n : ℕ, if x < (n : ℝ) then pmfMuK w k r n else 0)
          ≤ ∑' n : ℕ, (Real.exp (-x * t) / (genFun w r) ^ k) * (Q w k n * R ^ n) := by
        refine Summable.tsum_le_tsum (fun n ↦ ?_)
          (summable_one_sub_cdfDK_term hw k x hr0 hrR)
          (hsum_R.summable.mul_left _)
        by_cases h : x < (n : ℝ)
        · simp only [h, ↓reduceIte, pmfMuK_apply, ← hrt_eq, mul_pow, ← Real.exp_nat_mul]
          have hexp_le : 1 ≤ Real.exp (-x * t) * Real.exp ((n : ℝ) * t) := by
            rw [← Real.exp_add, Real.one_le_exp_iff]
            nlinarith
          have hnonneg : 0 ≤ (Q w k n * r ^ n) / (genFun w r) ^ k :=
            div_nonneg (mul_nonneg (Q_nonneg w k n) (pow_nonneg hr0.le n)) (pow_pos hFr_pos k).le
          calc
            (Q w k n * r ^ n) / (genFun w r) ^ k
                ≤ ((Q w k n * r ^ n) / (genFun w r) ^ k) *
                    (Real.exp (-x * t) * Real.exp ((n : ℝ) * t)) :=
              le_mul_of_one_le_right hnonneg hexp_le
            _ = (Real.exp (-x * t) / (genFun w r) ^ k) *
                  (Q w k n * (r ^ n * Real.exp ((n : ℝ) * t))) := by ring
        · simp only [h, ↓reduceIte]
          exact mul_nonneg (div_nonneg (Real.exp_pos _).le (pow_pos hFr_pos k).le)
            (mul_nonneg (Q_nonneg w k n) (pow_nonneg hR0.le n))
      _ = (Real.exp (-x * t) / (genFun w r) ^ k) * (∑' n : ℕ, Q w k n * R ^ n) := tsum_mul_left
      _ = (genFun w R) ^ k / (Real.exp (x * t) * (genFun w r) ^ k) := by
        rw [hsum_R.tsum_eq, show -x * t = -(x * t) by ring, Real.exp_neg]
        ring
  have hlog := Real.log_le_log hD_pos hbound
  rw [Real.log_div (ne_of_gt (pow_pos hFR_pos k))
      (ne_of_gt (mul_pos (Real.exp_pos _) (pow_pos hFr_pos k))),
    Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt (pow_pos hFr_pos k)),
    Real.log_exp, Real.log_pow, Real.log_pow] at hlog
  have hdiv := (div_le_div_iff_of_pos_right hk_pos).2 hlog
  rw [Real.log_div (ne_of_gt hFR_pos) (ne_of_gt hFr_pos)]
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  have hsimp :
      ((k : ℝ) * Real.log (genFun w R) - (x * t + (k : ℝ) * Real.log (genFun w r))) / (k : ℝ) =
      Real.log (genFun w R) - Real.log (genFun w r) - (x / (k : ℝ)) * t := by
    field_simp [hk_ne]
    ring
  linarith

/-- **Lemma A.1 (Bullet 3 under $\mathcal{M}(R) < \infty$, repaired,
`BellPolynomialDraft06.tex:1041-1044`)**:
When $\mathcal{M}(R) < \infty$, Lemma 3.1 and monotone convergence yield $R < \infty$ and
$F(R) < \infty$, so for every $r \in (0, R)$, $k \ge 1$, and $x \in \mathbb{R}$ (in particular for
$x > k \mathcal{M}(R)$),
$$\frac{1}{k} \ln\left(1 - \mathcal{D}^{(k)}(x, r)\right) \le
  \ln\left(\frac{F(R)}{F(r)}\right) - \frac{x}{k} \ln\left(\frac{R}{r}\right).$$ -/
theorem div_log_one_sub_cdfDK_le_of_gt_meanMAtRadius {w : ℕ → ℕ}
    (hw : IsCombinatorialSeq w) {k : ℕ} (hk : 1 ≤ k)
    (hM : meanMAtRadius w < ⊤)
    {r : ℝ} (hr0 : 0 < r) (hrR : ENNReal.ofReal r < convRadius w) (x : ℝ) :
    Real.log (1 - cdfDK w k x r) / (k : ℝ) ≤
      Real.log (genFun w (convRadius w).toReal / genFun w r) -
        (x / (k : ℝ)) * Real.log ((convRadius w).toReal / r) := by
  have hR_pos : 0 < convRadius w := lt_of_le_of_lt bot_le hrR
  have hR_lt_top : convRadius w < ⊤ := convRadius_lt_top_of_meanMAtRadius_lt_top hw hM
  have hsumR : SummableGenFun w (convRadius w).toReal :=
    summableGenFun_toReal_convRadius_of_meanMAtRadius_lt_top hw hR_pos hM
  exact div_log_one_sub_cdfDK_le_of_summableGenFun_radius hw hk (ne_of_lt hR_lt_top) hsumR hr0 hrR x

/-- Counterexample to the literal unbound variable $s$ in Lemma A.1 Bullet 3
(`BellPolynomialDraft06.tex:1043`):
for every sequence $w$, $r > 0$, $k \ge 1$, and $x > 0$,
there exists $s > R$ such that the literal right-hand side
$\ln(F(R) / F(r)) - \frac{x}{k} \ln(s / r)$ is strictly smaller than
$\frac{1}{k} \ln(1 - \mathcal{D}^{(k)}(x, r))$. -/
theorem exists_div_log_one_sub_cdfDK_gt_unbound_s (w : ℕ → ℕ)
    {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr0 : 0 < r) {x : ℝ} (hx : 0 < x) :
    ∃ s : ℝ, (convRadius w).toReal < s ∧
      Real.log (genFun w (convRadius w).toReal / genFun w r) -
          (x / (k : ℝ)) * Real.log (s / r) <
        Real.log (1 - cdfDK w k x r) / (k : ℝ) := by
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.2 (by omega)
  have hxk_pos : 0 < x / (k : ℝ) := div_pos hx hk_pos
  set L : ℝ := Real.log (1 - cdfDK w k x r) / (k : ℝ)
  set A : ℝ := Real.log (genFun w (convRadius w).toReal / genFun w r)
  set M : ℝ := max ((convRadius w).toReal / r) (Real.exp ((A - L + 1) / (x / (k : ℝ))))
  refine ⟨r * (M + 1), ?_, ?_⟩
  · have h1 : (convRadius w).toReal / r < M + 1 :=
      lt_of_le_of_lt (le_max_left _ _) (lt_add_one M)
    have := (div_lt_iff₀ hr0).1 h1
    linarith
  · have hM_pos : 0 < M + 1 :=
      lt_of_lt_of_le (Real.exp_pos _)
        (le_trans (le_max_right _ _) (le_add_of_nonneg_right zero_le_one))
    rw [mul_div_cancel_left₀ (M + 1) (ne_of_gt hr0)]
    have hexp_lt : Real.exp ((A - L + 1) / (x / (k : ℝ))) < M + 1 :=
      lt_of_le_of_lt (le_max_right _ _) (lt_add_one M)
    have hlog_lt : (A - L + 1) / (x / (k : ℝ)) < Real.log (M + 1) := by
      rw [← Real.log_exp ((A - L + 1) / (x / (k : ℝ)))]
      exact Real.log_lt_log (Real.exp_pos _) hexp_lt
    have hmul := (div_lt_iff₀ hxk_pos).1 hlog_lt
    linarith

/-! ### Mean and variance of $\mu^{(k)}(r)$ and Chebyshev window bounds -/

/-- General Cauchy product identity for non-negative summable series. -/
private lemma hasSum_cauchy_antidiagonal_nonneg {f g : ℕ → ℝ}
    (hf0 : ∀ n, 0 ≤ f n) (hg0 : ∀ n, 0 ≤ g n)
    {a b : ℝ} (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun n : ℕ ↦ ∑ x ∈ Finset.antidiagonal n, f x.1 * g x.2) (a * b) := by
  have hprod : Summable (fun p : ℕ × ℕ ↦ f p.1 * g p.2) := by
    rw [summable_prod_of_nonneg (fun p ↦ mul_nonneg (hf0 p.1) (hg0 p.2))]
    refine ⟨fun x ↦ hg.summable.mul_left (f x), ?_⟩
    have htsum : (fun x ↦ ∑' y, f x * g y) = fun x ↦ f x * ∑' y, g y :=
      funext fun x ↦ tsum_mul_left
    rw [htsum]
    exact hf.summable.mul_right (∑' y, g y)
  have hanti_sum : Summable (fun n ↦ ∑ ij ∈ Finset.antidiagonal n, f ij.1 * g ij.2) :=
    summable_sum_mul_antidiagonal_of_summable_mul hprod
  have hanti_eq := hf.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal hg.summable hprod
  rw [hf.tsum_eq, hg.tsum_eq] at hanti_eq
  rw [hanti_eq]
  exact hanti_sum.hasSum

/-- Discrete convolution recurrence for the $k$-fold tilted PMF:
$$\mu_n^{(k + 1)}(r) = \sum_{(m, j) \in \mathrm{antidiagonal}(n)} \mu_m(r) \mu_j^{(k)}(r).$$ -/
theorem pmfMuK_succ_eq_sum_antidiagonal (w : ℕ → ℕ) (k : ℕ) (r : ℝ) (n : ℕ) :
    pmfMuK w (k + 1) r n =
      ∑ x ∈ Finset.antidiagonal n, pmfMu w r x.1 * pmfMuK w k r x.2 := by
  have hQ_conv : Q w (k + 1) n = ∑ x ∈ Finset.antidiagonal n, Q w 1 x.1 * Q w k x.2 := by
    rw [Q_def, Nat.add_comm k 1, ordBellPoly_add n 1 k,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Q_def, ← Q_def]
  have hpmf1 : ∀ m : ℕ, pmfMu w r m = (Q w 1 m * r ^ m) / genFun w r := by
    intro m
    rcases m with _ | m
    · simp
    · exact pmfMu_succ w r m
  rw [pmfMuK_apply, hQ_conv, pow_succ', Finset.sum_mul, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Finset.mem_antidiagonal] at hx
  rw [hpmf1 x.1, pmfMuK_apply, ← hx, pow_add]
  ring

/-- Summability of $n^p \mu_n^{(k)}(r)$ for every $p, k \in \mathbb{N}$ and $r \in (0, R)$. -/
theorem summable_pow_mul_pmfMuK {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) (k p : ℕ)
    {r : ℝ} (hr0 : 0 < r) (hrR : ENNReal.ofReal r < convRadius w) :
    Summable (fun n : ℕ ↦ (n : ℝ) ^ p * pmfMuK w k r n) := by
  obtain ⟨r₁, hrr₁, hr₁R, _⟩ := exists_gt_lt_convRadius w hr0.le hrR
  have hr₁0 : 0 < r₁ := lt_trans hr0 hrr₁
  set q : ℝ := r / r₁
  have hq0 : 0 < q := div_pos hr0 hr₁0
  have hq1 : q < 1 := (div_lt_one hr₁0).2 hrr₁
  have hgeom : Summable (fun n : ℕ ↦ (n : ℝ) ^ p * q ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one p (by rw [Real.norm_of_nonneg hq0.le]; exact hq1)
  have hF₁_pos : 0 < (genFun w r₁) ^ k := pow_pos (genFun_pos hw hr₁0 hr₁R) k
  have hFr_pos : 0 < (genFun w r) ^ k := pow_pos (genFun_pos hw hr0 hrR) k
  set C : ℝ := (genFun w r₁) ^ k / (genFun w r) ^ k
  refine Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (pow_nonneg (Nat.cast_nonneg n) p) (pmfMuK_nonneg w k hr0.le n))
    (fun n ↦ ?_) (hgeom.mul_left C)
  have hQ_le := Q_le_genFun_pow_div_pow w hr₁0 hr₁R k n
  have hr_eq : r ^ n = q ^ n * r₁ ^ n := by
    dsimp [q]
    rw [div_pow, div_mul_cancel₀ _ (ne_of_gt (pow_pos hr₁0 n))]
  have hmu_le : pmfMuK w k r n ≤ C * q ^ n := by
    rw [pmfMuK_apply, hr_eq]
    calc
      (Q w k n * (q ^ n * r₁ ^ n)) / (genFun w r) ^ k
          ≤ (((genFun w r₁) ^ k / r₁ ^ n) * (q ^ n * r₁ ^ n)) / (genFun w r) ^ k := by
        refine div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hQ_le
            (mul_nonneg (pow_nonneg hq0.le n) (pow_nonneg hr₁0.le n)))
          hFr_pos.le
      _ = C * q ^ n := by
        dsimp [C]
        have hr₁n_ne : r₁ ^ n ≠ 0 := ne_of_gt (pow_pos hr₁0 n)
        field_simp [hr₁n_ne]
  calc
    (n : ℝ) ^ p * pmfMuK w k r n ≤ (n : ℝ) ^ p * (C * q ^ n) :=
      mul_le_mul_of_nonneg_left hmu_le (pow_nonneg (Nat.cast_nonneg n) p)
    _ = C * ((n : ℝ) ^ p * q ^ n) := by ring

/-- First moment of $\mu^{(k)}(r)$ (`BellPolynomialDraft06.tex:1053-1056`):
for $r \in (0, R)$ and $k \in \mathbb{N}$,
$$\sum_{n = 0}^\infty n \mu_n^{(k)}(r) = k \mathcal{M}(r) =
  r \frac{d}{dr}\left(\ln(F(r)^k)\right).$$ -/
theorem tsum_mul_pmfMuK_eq {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) (k : ℕ)
    {r : ℝ} (hr0 : 0 < r) (hrR : ENNReal.ofReal r < convRadius w) :
    (∑' n : ℕ, (n : ℝ) * pmfMuK w k r n) = (k : ℝ) * meanM w r ∧
      r * deriv (fun s : ℝ ↦ Real.log ((genFun w s) ^ k)) r = (k : ℝ) * meanM w r := by
  refine ⟨?_, ?_⟩
  · induction k with
    | zero =>
      simp only [Nat.cast_zero, zero_mul]
      convert tsum_zero with n
      rcases n with _ | n
      · simp
      · simp [pmfMuK_apply, Q_zero_succ]
    | succ k ih =>
      have h1 : HasSum (fun m : ℕ ↦ (m : ℝ) * pmfMu w r m) (meanM w r) := by
        have hshift :
            HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * pmfMu w r (n + 1))
              (meanM w r - ∑ i ∈ Finset.range 1, (i : ℝ) * pmfMu w r i) := by
          simp only [Finset.sum_range_one, CharP.cast_eq_zero, zero_mul, sub_zero, meanM_def]
          exact (summable_mul_pmfMu w hr0.le hrR).hasSum
        exact (hasSum_nat_add_iff' (f := fun m : ℕ ↦ (m : ℝ) * pmfMu w r m) 1).1 hshift
      have h1_pmf : HasSum (pmfMu w r) 1 := by
        have hshift :
            HasSum (fun n : ℕ ↦ pmfMu w r (n + 1))
              (1 - ∑ i ∈ Finset.range 1, pmfMu w r i) := by
          simp only [Finset.sum_range_one, pmfMu_zero, sub_zero]
          exact hasSum_pmfMu hw hr0 hrR
        exact (hasSum_nat_add_iff' (f := pmfMu w r) 1).1 hshift
      have hk_pmf : HasSum (pmfMuK w k r) 1 := hasSum_pmfMuK hw k hr0 hrR
      have hk_mean : HasSum (fun j : ℕ ↦ (j : ℝ) * pmfMuK w k r j) ((k : ℝ) * meanM w r) := by
        rw [← ih]
        have hsum := (summable_pow_mul_pmfMuK hw k 1 hr0 hrR).hasSum
        simpa only [pow_one] using hsum
      have hc1 := hasSum_cauchy_antidiagonal_nonneg
        (fun m ↦ mul_nonneg (Nat.cast_nonneg m) (pmfMu_nonneg w hr0.le m))
        (fun j ↦ pmfMuK_nonneg w k hr0.le j) h1 hk_pmf
      have hc2 := hasSum_cauchy_antidiagonal_nonneg
        (fun m ↦ pmfMu_nonneg w hr0.le m)
        (fun j ↦ mul_nonneg (Nat.cast_nonneg j) (pmfMuK_nonneg w k hr0.le j)) h1_pmf hk_mean
      have hadd := hc1.add hc2
      have hsum_eq :
          (fun n : ℕ ↦
            (∑ x ∈ Finset.antidiagonal n, ((x.1 : ℝ) * pmfMu w r x.1) * pmfMuK w k r x.2) +
              (∑ x ∈ Finset.antidiagonal n, pmfMu w r x.1 * ((x.2 : ℝ) * pmfMuK w k r x.2))) =
          (fun n : ℕ ↦ (n : ℝ) * pmfMuK w (k + 1) r n) := by
        ext n
        rw [← Finset.sum_add_distrib, pmfMuK_succ_eq_sum_antidiagonal, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [Finset.mem_antidiagonal] at hx
        have hcast : (n : ℝ) = (x.1 : ℝ) + (x.2 : ℝ) := by exact_mod_cast hx.symm
        rw [hcast]
        ring
      rw [hsum_eq] at hadd
      rw [hadd.tsum_eq, Nat.cast_add, Nat.cast_one]
      ring
  · have hF_pos : 0 < genFun w r := genFun_pos hw hr0 hrR
    have hF_deriv : HasDerivAt (genFun w) (deriv (genFun w) r) r :=
      (hasDerivAt_genFun w hr0 hrR).differentiableAt.hasDerivAt
    have hderiv :
        HasDerivAt (fun s : ℝ ↦ Real.log ((genFun w s) ^ k))
          ((k : ℝ) * deriv (genFun w) r / genFun w r) r := by
      have h1 :
          HasDerivAt (fun s : ℝ ↦ (k : ℝ) * Real.log (genFun w s))
            ((k : ℝ) * (deriv (genFun w) r / genFun w r)) r :=
        (hF_deriv.log (ne_of_gt hF_pos)).const_mul (k : ℝ)
      have hev :
          (fun s : ℝ ↦ (k : ℝ) * Real.log (genFun w s)) =ᶠ[𝓝 r]
            (fun s : ℝ ↦ Real.log ((genFun w s) ^ k)) :=
        Eventually.of_forall fun s ↦ (Real.log_pow (genFun w s) k).symm
      exact (h1.congr_of_eventuallyEq hev.symm).congr_deriv (by ring)
    rw [hderiv.deriv, meanM_eq_mul_deriv_div w hr0 hrR]
    ring

/-- Second moment of $\mu^{(k)}(r)$:
$$\sum_{n = 0}^\infty n^2 \mu_n^{(k)}(r) = k \mathcal{V}(r) + (k \mathcal{M}(r))^2.$$ -/
theorem tsum_sq_mul_pmfMuK_eq {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) (k : ℕ)
    {r : ℝ} (hr0 : 0 < r) (hrR : ENNReal.ofReal r < convRadius w) :
    (∑' n : ℕ, (n : ℝ) ^ 2 * pmfMuK w k r n) =
      (k : ℝ) * varV w r + ((k : ℝ) * meanM w r) ^ 2 := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, sq, add_zero]
    convert tsum_zero with n
    rcases n with _ | n
    · simp
    · simp [pmfMuK_apply, Q_zero_succ]
  | succ k ih =>
    have h1_pmf : HasSum (pmfMu w r) 1 := by
      have hshift :
          HasSum (fun n : ℕ ↦ pmfMu w r (n + 1))
            (1 - ∑ i ∈ Finset.range 1, pmfMu w r i) := by
        simp only [Finset.sum_range_one, pmfMu_zero, sub_zero]
        exact hasSum_pmfMu hw hr0 hrR
      exact (hasSum_nat_add_iff' (f := pmfMu w r) 1).1 hshift
    have h1_mean : HasSum (fun m : ℕ ↦ (m : ℝ) * pmfMu w r m) (meanM w r) := by
      have hshift :
          HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * pmfMu w r (n + 1))
            (meanM w r - ∑ i ∈ Finset.range 1, (i : ℝ) * pmfMu w r i) := by
        simp only [Finset.sum_range_one, CharP.cast_eq_zero, zero_mul, sub_zero, meanM_def]
        exact (summable_mul_pmfMu w hr0.le hrR).hasSum
      exact (hasSum_nat_add_iff' (f := fun m : ℕ ↦ (m : ℝ) * pmfMu w r m) 1).1 hshift
    have h1_sq : HasSum (fun m : ℕ ↦ (m : ℝ) ^ 2 * pmfMu w r m) (varV w r + (meanM w r) ^ 2) := by
      have hV := varV_eq_tsum_sq_sub_meanM_sq hw hr0 hrR
      have hshift :
          HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ 2 * pmfMu w r (n + 1))
            ((varV w r + (meanM w r) ^ 2) - ∑ i ∈ Finset.range 1, (i : ℝ) ^ 2 * pmfMu w r i) := by
        simp only [Finset.sum_range_one, CharP.cast_eq_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, zero_mul, sub_zero]
        have hsum := (summable_pow_mul_pmfMu w 2 hr0.le hrR).hasSum
        have heq :
            (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * pmfMu w r (n + 1)) =
              varV w r + (meanM w r) ^ 2 := by linarith
        rwa [heq] at hsum
      exact (hasSum_nat_add_iff' (f := fun m : ℕ ↦ (m : ℝ) ^ 2 * pmfMu w r m) 1).1 hshift
    have hk_pmf : HasSum (pmfMuK w k r) 1 := hasSum_pmfMuK hw k hr0 hrR
    have hk_mean : HasSum (fun j : ℕ ↦ (j : ℝ) * pmfMuK w k r j) ((k : ℝ) * meanM w r) := by
      rw [← (tsum_mul_pmfMuK_eq hw k hr0 hrR).1]
      have hsum := (summable_pow_mul_pmfMuK hw k 1 hr0 hrR).hasSum
      simpa only [pow_one] using hsum
    have hk_sq :
        HasSum (fun j : ℕ ↦ (j : ℝ) ^ 2 * pmfMuK w k r j)
          ((k : ℝ) * varV w r + ((k : ℝ) * meanM w r) ^ 2) := by
      rw [← ih]
      exact (summable_pow_mul_pmfMuK hw k 2 hr0 hrR).hasSum
    have hc1 := hasSum_cauchy_antidiagonal_nonneg
      (fun m ↦ mul_nonneg (sq_nonneg _) (pmfMu_nonneg w hr0.le m))
      (fun j ↦ pmfMuK_nonneg w k hr0.le j) h1_sq hk_pmf
    have hc2 := (hasSum_cauchy_antidiagonal_nonneg
      (fun m ↦ mul_nonneg (Nat.cast_nonneg m) (pmfMu_nonneg w hr0.le m))
      (fun j ↦ mul_nonneg (Nat.cast_nonneg j) (pmfMuK_nonneg w k hr0.le j))
      h1_mean hk_mean).mul_left 2
    have hc3 := hasSum_cauchy_antidiagonal_nonneg
      (fun m ↦ pmfMu_nonneg w hr0.le m)
      (fun j ↦ mul_nonneg (sq_nonneg _) (pmfMuK_nonneg w k hr0.le j)) h1_pmf hk_sq
    have hadd := (hc1.add hc2).add hc3
    have hsum_eq :
        (fun n : ℕ ↦
          ((∑ x ∈ Finset.antidiagonal n, ((x.1 : ℝ) ^ 2 * pmfMu w r x.1) * pmfMuK w k r x.2) +
            2 * (∑ x ∈ Finset.antidiagonal n,
              ((x.1 : ℝ) * pmfMu w r x.1) * ((x.2 : ℝ) * pmfMuK w k r x.2))) +
            (∑ x ∈ Finset.antidiagonal n, pmfMu w r x.1 * ((x.2 : ℝ) ^ 2 * pmfMuK w k r x.2))) =
        (fun n : ℕ ↦ (n : ℝ) ^ 2 * pmfMuK w (k + 1) r n) := by
      ext n
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        pmfMuK_succ_eq_sum_antidiagonal, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finset.mem_antidiagonal] at hx
      have hcast : (n : ℝ) = (x.1 : ℝ) + (x.2 : ℝ) := by exact_mod_cast hx.symm
      rw [hcast]
      ring
    rw [hsum_eq] at hadd
    rw [hadd.tsum_eq, Nat.cast_add, Nat.cast_one]
    ring

/-- Centered variance of $\mu^{(k)}(r)$ (`BellPolynomialDraft06.tex:1058-1061`):
for $r \in (0, R)$ and $k \in \mathbb{N}$,
$$\sum_{n = 0}^\infty (n - k \mathcal{M}(r))^2 \mu_n^{(k)}(r) = k \mathcal{V}(r) =
  r \frac{d}{dr}\left(k \mathcal{M}(r)\right).$$ -/
theorem tsum_sub_sq_mul_pmfMuK_eq {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) (k : ℕ)
    {r : ℝ} (hr0 : 0 < r) (hrR : ENNReal.ofReal r < convRadius w) :
    (∑' n : ℕ, ((n : ℝ) - (k : ℝ) * meanM w r) ^ 2 * pmfMuK w k r n) = (k : ℝ) * varV w r ∧
      r * deriv (fun s : ℝ ↦ (k : ℝ) * meanM w s) r = (k : ℝ) * varV w r := by
  refine ⟨?_, ?_⟩
  · have h0 := summable_pmfMuK hw k hr0 hrR
    have h1 : Summable (fun n : ℕ ↦ (n : ℝ) * pmfMuK w k r n) := by
      simpa using summable_pow_mul_pmfMuK hw k 1 hr0 hrR
    have h2 := summable_pow_mul_pmfMuK hw k 2 hr0 hrR
    have hcomb :
        (fun n : ℕ ↦ ((n : ℝ) - (k : ℝ) * meanM w r) ^ 2 * pmfMuK w k r n) =
        (fun n : ℕ ↦
          ((n : ℝ) ^ 2 * pmfMuK w k r n -
            (2 * ((k : ℝ) * meanM w r)) * ((n : ℝ) * pmfMuK w k r n)) +
          ((k : ℝ) * meanM w r) ^ 2 * pmfMuK w k r n) := by
      ext n; ring
    rw [hcomb, (h2.sub (h1.mul_left _)).tsum_add (h0.mul_left _),
      h2.tsum_sub (h1.mul_left _), tsum_mul_left, tsum_mul_left,
      tsum_sq_mul_pmfMuK_eq hw k hr0 hrR, (tsum_mul_pmfMuK_eq hw k hr0 hrR).1,
      tsum_pmfMuK hw k hr0 hrR]
    ring
  · have hderiv := (hasDerivAt_meanM hw hr0 hrR).const_mul (k : ℝ)
    rw [hderiv.deriv]
    have hr_ne : r ≠ 0 := ne_of_gt hr0
    field_simp [hr_ne]

/-- Summability of the centered variance series $\sum_n (n - k \mathcal{M}(r))^2 \mu_n^{(k)}(r)$. -/
theorem summable_sub_sq_mul_pmfMuK {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) (k : ℕ)
    {r : ℝ} (hr0 : 0 < r) (hrR : ENNReal.ofReal r < convRadius w) :
    Summable (fun n : ℕ ↦ ((n : ℝ) - (k : ℝ) * meanM w r) ^ 2 * pmfMuK w k r n) := by
  have h0 := summable_pmfMuK hw k hr0 hrR
  have h1 : Summable (fun n : ℕ ↦ (n : ℝ) * pmfMuK w k r n) := by
    simpa using summable_pow_mul_pmfMuK hw k 1 hr0 hrR
  have h2 := summable_pow_mul_pmfMuK hw k 2 hr0 hrR
  refine ((h2.sub (h1.mul_left (2 * ((k : ℝ) * meanM w r)))).add
    (h0.mul_left (((k : ℝ) * meanM w r) ^ 2))).congr fun n ↦ by ring

private lemma summable_window_pmfMuK {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) (k : ℕ)
    (a b : ℝ) {r : ℝ} (hr0 : 0 < r) (hrR : ENNReal.ofReal r < convRadius w) :
    Summable (fun n : ℕ ↦ if a < (n : ℝ) ∧ (n : ℝ) ≤ b then pmfMuK w k r n else 0) := by
  refine Summable.of_nonneg_of_le
    (fun n ↦ by split_ifs <;> [exact pmfMuK_nonneg w k hr0.le n; exact le_rfl])
    (fun n ↦ by split_ifs <;> [exact le_rfl; exact pmfMuK_nonneg w k hr0.le n])
    (summable_pmfMuK hw k hr0 hrR)

/-- Chebyshev window inequality (`BellPolynomialDraft06.tex:1062-1066`):
for $r \in (0, R)$, $k \ge 1$, and $a > 0$,
$$\mathcal{D}^{(k)}\left(k \mathcal{M}(r) + \sqrt{k} a, r\right) -
  \mathcal{D}^{(k)}\left(k \mathcal{M}(r) - \sqrt{k} a, r\right) \ge
  1 - \frac{\mathcal{V}(r)}{a^2}.$$ -/
theorem cdfDK_add_sub_cdfDK_sub_ge {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) {k : ℕ}
    (hk : 1 ≤ k) {r : ℝ} (hr0 : 0 < r) (hrR : ENNReal.ofReal r < convRadius w)
    {a : ℝ} (ha : 0 < a) :
    1 - varV w r / a ^ 2 ≤
      cdfDK w k ((k : ℝ) * meanM w r + Real.sqrt (k : ℝ) * a) r -
        cdfDK w k ((k : ℝ) * meanM w r - Real.sqrt (k : ℝ) * a) r := by
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.2 (by omega)
  have hka_pos : 0 < (k : ℝ) * a ^ 2 := mul_pos hk_pos (sq_pos_of_pos ha)
  set low : ℝ := (k : ℝ) * meanM w r - Real.sqrt (k : ℝ) * a
  set high : ℝ := (k : ℝ) * meanM w r + Real.sqrt (k : ℝ) * a
  have hlow_le_high : low ≤ high := by
    have : 0 ≤ Real.sqrt (k : ℝ) * a := mul_nonneg (Real.sqrt_nonneg _) ha.le
    dsimp [low, high]; linarith
  rw [cdfDK_sub_cdfDK_eq_tsum hw k hlow_le_high hr0 hrR]
  have hwin_sum := summable_window_pmfMuK hw k low high hr0 hrR
  have hcomp_eq :
      1 - (∑' n : ℕ, if low < (n : ℝ) ∧ (n : ℝ) ≤ high then pmfMuK w k r n else 0) =
        ∑' n : ℕ, if ¬ (low < (n : ℝ) ∧ (n : ℝ) ≤ high) then pmfMuK w k r n else 0 := by
    rw [← tsum_pmfMuK hw k hr0 hrR, ← (summable_pmfMuK hw k hr0 hrR).tsum_sub hwin_sum]
    refine tsum_congr fun n ↦ ?_
    by_cases h : low < (n : ℝ) ∧ (n : ℝ) ≤ high <;> simp [h]
  have hcomp_sum :
      Summable (fun n : ℕ ↦ if ¬ (low < (n : ℝ) ∧ (n : ℝ) ≤ high) then pmfMuK w k r n else 0) := by
    refine Summable.of_nonneg_of_le
      (fun n ↦ by
        split_ifs
        · exact le_rfl
        · exact pmfMuK_nonneg w k hr0.le n)
      (fun n ↦ by
        split_ifs
        · exact pmfMuK_nonneg w k hr0.le n
        · exact le_rfl)
      (summable_pmfMuK hw k hr0 hrR)
  have hcomp_le :
      (∑' n : ℕ, if ¬ (low < (n : ℝ) ∧ (n : ℝ) ≤ high) then pmfMuK w k r n else 0) ≤
        varV w r / a ^ 2 := by
    calc
      (∑' n : ℕ, if ¬ (low < (n : ℝ) ∧ (n : ℝ) ≤ high) then pmfMuK w k r n else 0)
          ≤ ∑' n : ℕ, (1 / ((k : ℝ) * a ^ 2)) *
              (((n : ℝ) - (k : ℝ) * meanM w r) ^ 2 * pmfMuK w k r n) := by
        refine Summable.tsum_le_tsum (fun n ↦ ?_) hcomp_sum
          ((summable_sub_sq_mul_pmfMuK hw k hr0 hrR).mul_left _)
        split_ifs with h
        · exact mul_nonneg (one_div_nonneg.2 hka_pos.le)
            (mul_nonneg (sq_nonneg _) (pmfMuK_nonneg w k hr0.le n))
        · have hsq_ge : (k : ℝ) * a ^ 2 ≤ ((n : ℝ) - (k : ℝ) * meanM w r) ^ 2 := by
            have hka_eq : (Real.sqrt (k : ℝ) * a) ^ 2 = (k : ℝ) * a ^ 2 := by
              rw [mul_pow, Real.sq_sqrt hk_pos.le]
            rw [← hka_eq]
            have h0 : 0 ≤ Real.sqrt (k : ℝ) * a := mul_nonneg (Real.sqrt_nonneg _) ha.le
            by_cases h1 : low < (n : ℝ)
            · have h2 : high < (n : ℝ) := not_le.1 fun hle ↦ h ⟨h1, hle⟩
              have hdiff : Real.sqrt (k : ℝ) * a ≤ (n : ℝ) - (k : ℝ) * meanM w r := by
                dsimp [high] at h2; linarith
              nlinarith
            · have hle : (n : ℝ) ≤ low := not_lt.1 h1
              have hdiff : Real.sqrt (k : ℝ) * a ≤ (k : ℝ) * meanM w r - (n : ℝ) := by
                dsimp [low] at hle; linarith
              nlinarith
          have h1 : 1 ≤ (1 / ((k : ℝ) * a ^ 2)) * ((n : ℝ) - (k : ℝ) * meanM w r) ^ 2 := by
            rw [one_div, ← div_eq_inv_mul]
            exact (one_le_div hka_pos).2 hsq_ge
          calc
            pmfMuK w k r n = 1 * pmfMuK w k r n := (one_mul _).symm
            _ ≤ ((1 / ((k : ℝ) * a ^ 2)) * ((n : ℝ) - (k : ℝ) * meanM w r) ^ 2) *
                  pmfMuK w k r n :=
              mul_le_mul_of_nonneg_right h1 (pmfMuK_nonneg w k hr0.le n)
            _ = (1 / ((k : ℝ) * a ^ 2)) *
                  (((n : ℝ) - (k : ℝ) * meanM w r) ^ 2 * pmfMuK w k r n) := by ring
      _ = (1 / ((k : ℝ) * a ^ 2)) *
            (∑' n : ℕ, ((n : ℝ) - (k : ℝ) * meanM w r) ^ 2 * pmfMuK w k r n) := tsum_mul_left
      _ = varV w r / a ^ 2 := by
        rw [(tsum_sub_sq_mul_pmfMuK_eq hw k hr0 hrR).1]
        have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
        have ha_ne : a ≠ 0 := ne_of_gt ha
        field_simp [hk_ne, ha_ne]
  linarith

/-- Specialization of Chebyshev's window bound to $a = \sqrt{2 \mathcal{V}(r)}$
(`BellPolynomialDraft06.tex:1067-1071`):
$$\mathcal{D}^{(k)}\left(k \mathcal{M}(r) + \sqrt{2 k \mathcal{V}(r)}, r\right) -
  \mathcal{D}^{(k)}\left(k \mathcal{M}(r) - \sqrt{2 k \mathcal{V}(r)}, r\right) \ge
  \frac{1}{2}.$$ -/
theorem cdfDK_add_sqrt_sub_cdfDK_sub_sqrt_ge_half {w : ℕ → ℕ} (hw : IsCombinatorialSeq w)
    {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr0 : 0 < r) (hrR : ENNReal.ofReal r < convRadius w) :
    (1 / 2 : ℝ) ≤
      cdfDK w k ((k : ℝ) * meanM w r + Real.sqrt (2 * (k : ℝ) * varV w r)) r -
        cdfDK w k ((k : ℝ) * meanM w r - Real.sqrt (2 * (k : ℝ) * varV w r)) r := by
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.2 (by omega)
  have hV_pos : 0 < varV w r := varV_pos hw hr0 hrR
  set a : ℝ := Real.sqrt (2 * varV w r)
  have ha_pos : 0 < a := Real.sqrt_pos.2 (mul_pos zero_lt_two hV_pos)
  have hcheb := cdfDK_add_sub_cdfDK_sub_ge hw hk hr0 hrR ha_pos
  have ha_sq : a ^ 2 = 2 * varV w r := Real.sq_sqrt (mul_pos zero_lt_two hV_pos).le
  have hsqrt_eq : Real.sqrt (k : ℝ) * a = Real.sqrt (2 * (k : ℝ) * varV w r) := by
    dsimp [a]
    rw [← Real.sqrt_mul hk_pos.le, show (k : ℝ) * (2 * varV w r) = 2 * (k : ℝ) * varV w r by ring]
  have hhalf : 1 - varV w r / a ^ 2 = 1 / 2 := by
    rw [ha_sq]
    have hV_ne : varV w r ≠ 0 := ne_of_gt hV_pos
    field_simp [hV_ne]
    ring
  rw [hhalf, hsqrt_eq] at hcheb
  exact hcheb

/-- Exponential change-of-measure lower bound for $0 < s < r < R$
(`BellPolynomialDraft06.tex:1072-1077`):
$$\mathcal{D}^{(k)}\left(k \mathcal{M}(r) + \sqrt{2 k \mathcal{V}(r)}, s\right) -
  \mathcal{D}^{(k)}\left(k \mathcal{M}(r) - \sqrt{2 k \mathcal{V}(r)}, s\right) \ge
  \frac{1}{2} \left(\frac{s}{r}\right)^{k \mathcal{M}(r) + \sqrt{2 k \mathcal{V}(r)}}
    \frac{F(r)^k}{F(s)^k}.$$ -/
theorem cdfDK_window_ge_of_lt {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) {k : ℕ} (hk : 1 ≤ k)
    {r s : ℝ} (hs0 : 0 < s) (hsr : s < r) (hrR : ENNReal.ofReal r < convRadius w) :
    (1 / 2 : ℝ) * (s / r) ^ ((k : ℝ) * meanM w r + Real.sqrt (2 * (k : ℝ) * varV w r)) *
        ((genFun w r) ^ k / (genFun w s) ^ k) ≤
      cdfDK w k ((k : ℝ) * meanM w r + Real.sqrt (2 * (k : ℝ) * varV w r)) s -
        cdfDK w k ((k : ℝ) * meanM w r - Real.sqrt (2 * (k : ℝ) * varV w r)) s := by
  have hr0 : 0 < r := lt_trans hs0 hsr
  have hsR : ENNReal.ofReal s < convRadius w :=
    lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hsr.le) hrR
  set low : ℝ := (k : ℝ) * meanM w r - Real.sqrt (2 * (k : ℝ) * varV w r)
  set high : ℝ := (k : ℝ) * meanM w r + Real.sqrt (2 * (k : ℝ) * varV w r)
  have hlow_le_high : low ≤ high := by
    have : 0 ≤ Real.sqrt (2 * (k : ℝ) * varV w r) := Real.sqrt_nonneg _
    dsimp [low, high]; linarith
  have hcheb := cdfDK_add_sqrt_sub_cdfDK_sub_sqrt_ge_half hw hk hr0 hrR
  rw [cdfDK_sub_cdfDK_eq_tsum hw k hlow_le_high hr0 hrR] at hcheb
  rw [cdfDK_sub_cdfDK_eq_tsum hw k hlow_le_high hs0 hsR]
  set C : ℝ := (s / r) ^ high * ((genFun w r) ^ k / (genFun w s) ^ k)
  have hsr_pos : 0 < s / r := div_pos hs0 hr0
  have hsr_le_one : s / r ≤ 1 := (div_le_one hr0).2 hsr.le
  have hC_pos : 0 < C :=
    mul_pos (Real.rpow_pos_of_pos hsr_pos high)
      (div_pos (pow_pos (genFun_pos hw hr0 hrR) k) (pow_pos (genFun_pos hw hs0 hsR) k))
  have hwin_r := summable_window_pmfMuK hw k low high hr0 hrR
  have hwin_s := summable_window_pmfMuK hw k low high hs0 hsR
  calc
    (1 / 2 : ℝ) * (s / r) ^ high * ((genFun w r) ^ k / (genFun w s) ^ k)
        = C * (1 / 2 : ℝ) := by dsimp [C]; ring
    _ ≤ C * (∑' n : ℕ, if low < (n : ℝ) ∧ (n : ℝ) ≤ high then pmfMuK w k r n else 0) :=
      mul_le_mul_of_nonneg_left hcheb hC_pos.le
    _ = ∑' n : ℕ, C * (if low < (n : ℝ) ∧ (n : ℝ) ≤ high then pmfMuK w k r n else 0) :=
      tsum_mul_left.symm
    _ ≤ ∑' n : ℕ, if low < (n : ℝ) ∧ (n : ℝ) ≤ high then pmfMuK w k s n else 0 := by
      refine Summable.tsum_le_tsum (fun n ↦ ?_) (hwin_r.mul_left C) hwin_s
      split_ifs with h
      · rw [pmfMuK_eq_mul_pmfMuK hw k hr0 hrR hs0 hsR n]
        dsimp [C]
        have hpow : (s / r) ^ high ≤ (s / r) ^ n := by
          rw [← Real.rpow_natCast (s / r) n]
          exact Real.rpow_le_rpow_of_exponent_ge hsr_pos hsr_le_one h.2
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hpow
            (div_nonneg (pow_pos (genFun_pos hw hr0 hrR) k).le
              (pow_pos (genFun_pos hw hs0 hsR) k).le))
          (pmfMuK_nonneg w k hr0.le n)
      · simp

/-- Tail corollary for $0 < s < r < R$ (`BellPolynomialDraft06.tex:1078-1082`):
$$1 - \mathcal{D}^{(k)}\left(k \mathcal{M}(r) - \sqrt{2 k \mathcal{V}(r)}, s\right) \ge
  \frac{1}{2} \left(\frac{s}{r}\right)^{k \mathcal{M}(r) + \sqrt{2 k \mathcal{V}(r)}}
    \frac{F(r)^k}{F(s)^k}.$$ -/
theorem one_sub_cdfDK_sub_sqrt_ge_of_lt {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) {k : ℕ}
    (hk : 1 ≤ k) {r s : ℝ} (hs0 : 0 < s) (hsr : s < r)
    (hrR : ENNReal.ofReal r < convRadius w) :
    (1 / 2 : ℝ) * (s / r) ^ ((k : ℝ) * meanM w r + Real.sqrt (2 * (k : ℝ) * varV w r)) *
        ((genFun w r) ^ k / (genFun w s) ^ k) ≤
      1 - cdfDK w k ((k : ℝ) * meanM w r - Real.sqrt (2 * (k : ℝ) * varV w r)) s := by
  have hsR : ENNReal.ofReal s < convRadius w :=
    lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hsr.le) hrR
  have h1 := cdfDK_window_ge_of_lt hw hk hs0 hsr hrR
  have h2 := (cdfDK_bounds hw k ((k : ℝ) * meanM w r + Real.sqrt (2 * (k : ℝ) * varV w r))
    hs0 hsR).2
  linarith

/-- Symmetric lower tail bound for $0 < r < s < R$ (`BellPolynomialDraft06.tex:1099`):
$$\mathcal{D}^{(k)}\left(k \mathcal{M}(r) + \sqrt{2 k \mathcal{V}(r)}, s\right) \ge
  \frac{1}{2} \left(\frac{s}{r}\right)^{k \mathcal{M}(r) - \sqrt{2 k \mathcal{V}(r)}}
    \frac{F(r)^k}{F(s)^k}.$$ -/
theorem cdfDK_add_sqrt_ge_of_gt {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) {k : ℕ}
    (hk : 1 ≤ k) {r s : ℝ} (hr0 : 0 < r) (hrs : r < s)
    (hsR : ENNReal.ofReal s < convRadius w) :
    (1 / 2 : ℝ) * (s / r) ^ ((k : ℝ) * meanM w r - Real.sqrt (2 * (k : ℝ) * varV w r)) *
        ((genFun w r) ^ k / (genFun w s) ^ k) ≤
      cdfDK w k ((k : ℝ) * meanM w r + Real.sqrt (2 * (k : ℝ) * varV w r)) s := by
  have hs0 : 0 < s := lt_trans hr0 hrs
  have hrR : ENNReal.ofReal r < convRadius w :=
    lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hrs.le) hsR
  set low : ℝ := (k : ℝ) * meanM w r - Real.sqrt (2 * (k : ℝ) * varV w r)
  set high : ℝ := (k : ℝ) * meanM w r + Real.sqrt (2 * (k : ℝ) * varV w r)
  have hlow_le_high : low ≤ high := by
    have : 0 ≤ Real.sqrt (2 * (k : ℝ) * varV w r) := Real.sqrt_nonneg _
    dsimp [low, high]; linarith
  have hcheb := cdfDK_add_sqrt_sub_cdfDK_sub_sqrt_ge_half hw hk hr0 hrR
  rw [cdfDK_sub_cdfDK_eq_tsum hw k hlow_le_high hr0 hrR] at hcheb
  have hlow_nonneg : 0 ≤ cdfDK w k low s := (cdfDK_bounds hw k low hs0 hsR).1
  have hsub_le : cdfDK w k high s - cdfDK w k low s ≤ cdfDK w k high s := by linarith
  refine le_trans ?_ hsub_le
  rw [cdfDK_sub_cdfDK_eq_tsum hw k hlow_le_high hs0 hsR]
  set C : ℝ := (s / r) ^ low * ((genFun w r) ^ k / (genFun w s) ^ k)
  have hsr_ge_one : 1 ≤ s / r := (one_le_div hr0).2 hrs.le
  have hC_pos : 0 < C :=
    mul_pos (Real.rpow_pos_of_pos (div_pos hs0 hr0) low)
      (div_pos (pow_pos (genFun_pos hw hr0 hrR) k) (pow_pos (genFun_pos hw hs0 hsR) k))
  have hwin_r := summable_window_pmfMuK hw k low high hr0 hrR
  have hwin_s := summable_window_pmfMuK hw k low high hs0 hsR
  calc
    (1 / 2 : ℝ) * (s / r) ^ low * ((genFun w r) ^ k / (genFun w s) ^ k)
        = C * (1 / 2 : ℝ) := by dsimp [C]; ring
    _ ≤ C * (∑' n : ℕ, if low < (n : ℝ) ∧ (n : ℝ) ≤ high then pmfMuK w k r n else 0) :=
      mul_le_mul_of_nonneg_left hcheb hC_pos.le
    _ = ∑' n : ℕ, C * (if low < (n : ℝ) ∧ (n : ℝ) ≤ high then pmfMuK w k r n else 0) :=
      tsum_mul_left.symm
    _ ≤ ∑' n : ℕ, if low < (n : ℝ) ∧ (n : ℝ) ≤ high then pmfMuK w k s n else 0 := by
      refine Summable.tsum_le_tsum (fun n ↦ ?_) (hwin_r.mul_left C) hwin_s
      split_ifs with h
      · rw [pmfMuK_eq_mul_pmfMuK hw k hr0 hrR hs0 hsR n]
        dsimp [C]
        have hpow : (s / r) ^ low ≤ (s / r) ^ n := by
          rw [← Real.rpow_natCast (s / r) n]
          exact Real.rpow_le_rpow_of_exponent_le hsr_ge_one h.1.le
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hpow
            (div_nonneg (pow_pos (genFun_pos hw hr0 hrR) k).le
              (pow_pos (genFun_pos hw hs0 hsR) k).le))
          (pmfMuK_nonneg w k hr0.le n)
      · simp

/-! ### Theorem A.2: Asymptotic Cramér theorem for $\mathcal{D}^{(k)}$ -/

private lemma tendsto_sqrt_div_atTop (c : ℝ) :
    Tendsto (fun k : ℕ ↦ Real.sqrt (c * (k : ℝ)) / (k : ℝ)) atTop (𝓝 0) := by
  by_cases hc : 0 < c
  · have hlim : Tendsto (fun k : ℕ ↦ Real.sqrt (c / (k : ℝ))) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [Real.sqrt_zero] at hlim
    refine hlim.congr' ?_
    refine (eventually_gt_atTop 0).mono fun k hk ↦ ?_
    dsimp only
    have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.2 hk
    have hk_sqrt : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) :=
      Real.mul_self_sqrt hk_pos.le
    have hk_sqrt_ne : Real.sqrt (k : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hk_pos)
    rw [Real.sqrt_div hc.le, Real.sqrt_mul hc.le]
    nth_rw 3 [← hk_sqrt]
    field_simp [hk_sqrt_ne]
  · have hc_le : c ≤ 0 := not_lt.1 hc
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun k _ ↦ ?_)
    dsimp only
    have h0 : c * (k : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc_le (Nat.cast_nonneg k)
    rw [Real.sqrt_eq_zero_of_nonpos h0, zero_div]

/-- **Theorem A.2 (Bullet 1, `BellPolynomialDraft06.tex:1105-1109`)**:
For $r \in (0, R)$ and $s \in (0, r)$,
$$\lim_{k \to \infty} \frac{1}{k} \ln\left(\mathcal{D}^{(k)}(k \mathcal{M}(s), r)\right) =
  \ln\left(\frac{F(s)}{F(r)}\right) - \mathcal{M}(s) \ln\left(\frac{s}{r}\right).$$ -/
theorem tendsto_div_log_cdfDK_atTop {w : ℕ → ℕ} (hw : IsCombinatorialSeq w)
    {r s : ℝ} (hs0 : 0 < s) (hsr : s < r) (hrR : ENNReal.ofReal r < convRadius w) :
    Tendsto (fun k : ℕ ↦ Real.log (cdfDK w k ((k : ℝ) * meanM w s) r) / (k : ℝ)) atTop
      (𝓝 (Real.log (genFun w s / genFun w r) - meanM w s * Real.log (s / r))) := by
  have hr0 : 0 < r := lt_trans hs0 hsr
  have hsR : ENNReal.ofReal s < convRadius w :=
    lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hsr.le) hrR
  set L : ℝ → ℝ := fun q ↦ Real.log (genFun w q / genFun w r) - meanM w q * Real.log (q / r)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hL_cont : ContinuousAt L s := by
    have hFs_ne : genFun w s ≠ 0 := ne_of_gt (genFun_pos hw hs0 hsR)
    have hFr_ne : genFun w r ≠ 0 := ne_of_gt (genFun_pos hw hr0 hrR)
    have hsr_ne : s / r ≠ 0 := ne_of_gt (div_pos hs0 hr0)
    have hF_cont : ContinuousAt (genFun w) s := (hasDerivAt_genFun w hs0 hsR).continuousAt
    have hM_cont : ContinuousAt (meanM w) s := (hasDerivAt_meanM hw hs0 hsR).continuousAt
    have h1 : ContinuousAt (fun q ↦ Real.log (genFun w q / genFun w r)) s :=
      (hF_cont.div_const (genFun w r)).log (div_ne_zero hFs_ne hFr_ne)
    have h2 : ContinuousAt (fun q ↦ meanM w q * Real.log (q / r)) s :=
      hM_cont.mul ((continuousAt_id.div_const r).log hsr_ne)
    exact h1.sub h2
  have hL_nhds : ∀ᶠ q in 𝓝 s, dist (L q) (L s) < ε / 2 :=
    hL_cont.eventually (Metric.ball_mem_nhds (L s) (half_pos hε))
  have hq_mem : ∀ᶠ q in 𝓝[<] s, 0 < q ∧ q < s ∧ dist (L q) (L s) < ε / 2 :=
    (eventually_nhdsWithin_of_eventually_nhds
      ((eventually_gt_nhds hs0).and hL_nhds)).and self_mem_nhdsWithin |>.mono
      fun q ⟨⟨hq0, hdist⟩, hqs⟩ ↦ ⟨hq0, hqs, hdist⟩
  obtain ⟨q, hq0, hqs, hq_dist⟩ := hq_mem.exists
  have hqr : q < r := lt_trans hqs hsr
  have hqR : ENNReal.ofReal q < convRadius w :=
    lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hqs.le) hsR
  have hMq_lt_Ms : meanM w q < meanM w s :=
    strictMonoOn_meanM hw ⟨hq0, hqR⟩ ⟨hs0, hsR⟩ hqs
  have hsqrt_lim := tendsto_sqrt_div_atTop (2 * varV w q)
  have hwin_ev :
      ∀ᶠ k : ℕ in atTop, Real.sqrt (2 * varV w q * (k : ℝ)) / (k : ℝ) < meanM w s - meanM w q :=
    hsqrt_lim.eventually (eventually_lt_nhds (sub_pos.2 hMq_lt_Ms))
  have htail_lim :
      Tendsto (fun k : ℕ ↦
        Real.log (1 / 2) / (k : ℝ) +
          (Real.sqrt (2 * varV w q * (k : ℝ)) / (k : ℝ)) * Real.log (q / r))
        atTop (𝓝 0) := by
    simpa using
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add
        (hsqrt_lim.mul_const (Real.log (q / r)))
  have htail_ev :
      ∀ᶠ k : ℕ in atTop,
        -ε / 2 <
          Real.log (1 / 2) / (k : ℝ) +
            (Real.sqrt (2 * varV w q * (k : ℝ)) / (k : ℝ)) * Real.log (q / r) :=
    htail_lim.eventually (eventually_gt_nhds (by linarith))
  refine ((eventually_ge_atTop 1).and (hwin_ev.and htail_ev)).mono
    fun k ⟨hk1, hwin, htail⟩ ↦ ?_
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.2 (by omega)
  have hup := div_log_cdfDK_le_of_lt hw hk1 hs0 hsr hrR
  have hq_le_s :
      (k : ℝ) * meanM w q + Real.sqrt (2 * (k : ℝ) * varV w q) ≤ (k : ℝ) * meanM w s := by
    have h1 := (div_lt_iff₀ hk_pos).1 hwin
    have h2 : Real.sqrt (2 * (k : ℝ) * varV w q) = Real.sqrt (2 * varV w q * (k : ℝ)) := by
      congr 1; ring
    linarith
  have hcdf_mono := cdfDK_mono hw k hq_le_s hr0 hrR
  have hlow_bound := (cdfDK_add_sqrt_ge_of_gt hw hk1 hq0 hqr hrR).trans hcdf_mono
  have hFq_pos : 0 < genFun w q := genFun_pos hw hq0 hqR
  have hFr_pos : 0 < genFun w r := genFun_pos hw hr0 hrR
  have hrq_pos : 0 < r / q := div_pos hr0 hq0
  have hlhs_pos :
      0 < (1 / 2 : ℝ) * (r / q) ^ ((k : ℝ) * meanM w q - Real.sqrt (2 * (k : ℝ) * varV w q)) *
        ((genFun w q) ^ k / (genFun w r) ^ k) :=
    mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hrq_pos _))
      (div_pos (pow_pos hFq_pos k) (pow_pos hFr_pos k))
  have hlog_low := Real.log_le_log hlhs_pos hlow_bound
  rw [Real.log_mul (ne_of_gt (mul_pos (by norm_num) (Real.rpow_pos_of_pos hrq_pos _)))
      (ne_of_gt (div_pos (pow_pos hFq_pos k) (pow_pos hFr_pos k))),
    Real.log_mul (by norm_num) (ne_of_gt (Real.rpow_pos_of_pos hrq_pos _)),
    Real.log_rpow hrq_pos,
    Real.log_div (ne_of_gt (pow_pos hFq_pos k)) (ne_of_gt (pow_pos hFr_pos k)),
    Real.log_pow, Real.log_pow] at hlog_low
  have hdiv_low := (div_le_div_iff_of_pos_right hk_pos).2 hlog_low
  have hlog_rq : Real.log (r / q) = -Real.log (q / r) := by
    rw [← Real.log_inv, inv_div]
  have hsqrt_swap : Real.sqrt (2 * (k : ℝ) * varV w q) = Real.sqrt (2 * varV w q * (k : ℝ)) := by
    congr 1; ring
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  have hsimp_low :
      (Real.log (1 / 2) +
          ((k : ℝ) * meanM w q - Real.sqrt (2 * (k : ℝ) * varV w q)) * Real.log (r / q) +
          ((k : ℝ) * Real.log (genFun w q) - (k : ℝ) * Real.log (genFun w r))) / (k : ℝ) =
        L q +
          (Real.log (1 / 2) / (k : ℝ) +
            (Real.sqrt (2 * varV w q * (k : ℝ)) / (k : ℝ)) * Real.log (q / r)) := by
    dsimp [L]
    rw [Real.log_div (ne_of_gt hFq_pos) (ne_of_gt hFr_pos), hlog_rq, hsqrt_swap]
    field_simp [hk_ne]
    ring
  rw [hsimp_low] at hdiv_low
  rw [Real.dist_eq, abs_lt] at hq_dist ⊢
  constructor <;> linarith

/-- **Theorem A.2 (Bullet 2, `BellPolynomialDraft06.tex:1110-1115`)**:
For $r \in (0, R)$ and $s \in (r, R)$,
$$\lim_{k \to \infty} \frac{1}{k} \ln\left(1 - \mathcal{D}^{(k)}(k \mathcal{M}(s), r)\right) =
  \ln\left(\frac{F(s)}{F(r)}\right) - \mathcal{M}(s) \ln\left(\frac{s}{r}\right).$$ -/
theorem tendsto_div_log_one_sub_cdfDK_atTop {w : ℕ → ℕ} (hw : IsCombinatorialSeq w)
    {r s : ℝ} (hr0 : 0 < r) (hrs : r < s) (hsR : ENNReal.ofReal s < convRadius w) :
    Tendsto (fun k : ℕ ↦ Real.log (1 - cdfDK w k ((k : ℝ) * meanM w s) r) / (k : ℝ)) atTop
      (𝓝 (Real.log (genFun w s / genFun w r) - meanM w s * Real.log (s / r))) := by
  have hs0 : 0 < s := lt_trans hr0 hrs
  have hrR : ENNReal.ofReal r < convRadius w :=
    lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hrs.le) hsR
  obtain ⟨r₂, hsr₂, hr₂R, _⟩ := exists_gt_lt_convRadius w hs0.le hsR
  set L : ℝ → ℝ := fun q ↦ Real.log (genFun w q / genFun w r) - meanM w q * Real.log (q / r)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hL_cont : ContinuousAt L s := by
    have hFs_ne : genFun w s ≠ 0 := ne_of_gt (genFun_pos hw hs0 hsR)
    have hFr_ne : genFun w r ≠ 0 := ne_of_gt (genFun_pos hw hr0 hrR)
    have hsr_ne : s / r ≠ 0 := ne_of_gt (div_pos hs0 hr0)
    have hF_cont : ContinuousAt (genFun w) s := (hasDerivAt_genFun w hs0 hsR).continuousAt
    have hM_cont : ContinuousAt (meanM w) s := (hasDerivAt_meanM hw hs0 hsR).continuousAt
    have h1 : ContinuousAt (fun q ↦ Real.log (genFun w q / genFun w r)) s :=
      (hF_cont.div_const (genFun w r)).log (div_ne_zero hFs_ne hFr_ne)
    have h2 : ContinuousAt (fun q ↦ meanM w q * Real.log (q / r)) s :=
      hM_cont.mul ((continuousAt_id.div_const r).log hsr_ne)
    exact h1.sub h2
  have hL_nhds : ∀ᶠ q in 𝓝 s, dist (L q) (L s) < ε / 2 :=
    hL_cont.eventually (Metric.ball_mem_nhds (L s) (half_pos hε))
  have hgt_s : ∀ᶠ q in 𝓝[>] s, s < q := self_mem_nhdsWithin
  have hq_mem : ∀ᶠ q in 𝓝[>] s, s < q ∧ q < r₂ ∧ dist (L q) (L s) < ε / 2 :=
    hgt_s.and
      (eventually_nhdsWithin_of_eventually_nhds ((eventually_lt_nhds hsr₂).and hL_nhds))
  obtain ⟨q, hsq, ⟨hqr₂, hq_dist⟩⟩ := hq_mem.exists
  have hq0 : 0 < q := lt_trans hs0 hsq
  have hrq : r < q := lt_trans hrs hsq
  have hqR : ENNReal.ofReal q < convRadius w :=
    lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hqr₂.le) hr₂R
  have hMs_lt_Mq : meanM w s < meanM w q :=
    strictMonoOn_meanM hw ⟨hs0, hsR⟩ ⟨hq0, hqR⟩ hsq
  have hsqrt_lim := tendsto_sqrt_div_atTop (2 * varV w q)
  have hwin_ev :
      ∀ᶠ k : ℕ in atTop, Real.sqrt (2 * varV w q * (k : ℝ)) / (k : ℝ) < meanM w q - meanM w s :=
    hsqrt_lim.eventually (eventually_lt_nhds (sub_pos.2 hMs_lt_Mq))
  have htail_lim :
      Tendsto (fun k : ℕ ↦
        Real.log (1 / 2) / (k : ℝ) -
          (Real.sqrt (2 * varV w q * (k : ℝ)) / (k : ℝ)) * Real.log (q / r))
        atTop (𝓝 0) := by
    simpa using
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).sub
        (hsqrt_lim.mul_const (Real.log (q / r)))
  have htail_ev :
      ∀ᶠ k : ℕ in atTop,
        -ε / 2 <
          Real.log (1 / 2) / (k : ℝ) -
            (Real.sqrt (2 * varV w q * (k : ℝ)) / (k : ℝ)) * Real.log (q / r) :=
    htail_lim.eventually (eventually_gt_nhds (by linarith))
  refine ((eventually_ge_atTop 1).and (hwin_ev.and htail_ev)).mono
    fun k ⟨hk1, hwin, htail⟩ ↦ ?_
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.2 (by omega)
  have hup := div_log_one_sub_cdfDK_le_of_gt hw hk1 hr0 hrs hsR
  have hs_le_q :
      (k : ℝ) * meanM w s ≤ (k : ℝ) * meanM w q - Real.sqrt (2 * (k : ℝ) * varV w q) := by
    have h1 := (div_lt_iff₀ hk_pos).1 hwin
    have h2 : Real.sqrt (2 * (k : ℝ) * varV w q) = Real.sqrt (2 * varV w q * (k : ℝ)) := by
      congr 1; ring
    linarith
  have hcdf_mono := cdfDK_mono hw k hs_le_q hr0 hrR
  have htail_mono :
      1 - cdfDK w k ((k : ℝ) * meanM w q - Real.sqrt (2 * (k : ℝ) * varV w q)) r ≤
        1 - cdfDK w k ((k : ℝ) * meanM w s) r := by linarith
  have hlow_bound := (one_sub_cdfDK_sub_sqrt_ge_of_lt hw hk1 hr0 hrq hqR).trans htail_mono
  have hFq_pos : 0 < genFun w q := genFun_pos hw hq0 hqR
  have hFr_pos : 0 < genFun w r := genFun_pos hw hr0 hrR
  have hrq_pos : 0 < r / q := div_pos hr0 hq0
  have hlhs_pos :
      0 < (1 / 2 : ℝ) * (r / q) ^ ((k : ℝ) * meanM w q + Real.sqrt (2 * (k : ℝ) * varV w q)) *
        ((genFun w q) ^ k / (genFun w r) ^ k) :=
    mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hrq_pos _))
      (div_pos (pow_pos hFq_pos k) (pow_pos hFr_pos k))
  have hlog_low := Real.log_le_log hlhs_pos hlow_bound
  rw [Real.log_mul (ne_of_gt (mul_pos (by norm_num) (Real.rpow_pos_of_pos hrq_pos _)))
      (ne_of_gt (div_pos (pow_pos hFq_pos k) (pow_pos hFr_pos k))),
    Real.log_mul (by norm_num) (ne_of_gt (Real.rpow_pos_of_pos hrq_pos _)),
    Real.log_rpow hrq_pos,
    Real.log_div (ne_of_gt (pow_pos hFq_pos k)) (ne_of_gt (pow_pos hFr_pos k)),
    Real.log_pow, Real.log_pow] at hlog_low
  have hdiv_low := (div_le_div_iff_of_pos_right hk_pos).2 hlog_low
  have hlog_rq : Real.log (r / q) = -Real.log (q / r) := by
    rw [← Real.log_inv, inv_div]
  have hsqrt_swap : Real.sqrt (2 * (k : ℝ) * varV w q) = Real.sqrt (2 * varV w q * (k : ℝ)) := by
    congr 1; ring
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  have hsimp_low :
      (Real.log (1 / 2) +
          ((k : ℝ) * meanM w q + Real.sqrt (2 * (k : ℝ) * varV w q)) * Real.log (r / q) +
          ((k : ℝ) * Real.log (genFun w q) - (k : ℝ) * Real.log (genFun w r))) / (k : ℝ) =
        L q +
          (Real.log (1 / 2) / (k : ℝ) -
            (Real.sqrt (2 * varV w q * (k : ℝ)) / (k : ℝ)) * Real.log (q / r)) := by
    dsimp [L]
    rw [Real.log_div (ne_of_gt hFq_pos) (ne_of_gt hFr_pos), hlog_rq, hsqrt_swap]
    field_simp [hk_ne]
    ring
  rw [hsimp_low] at hdiv_low
  rw [Real.dist_eq, abs_lt] at hq_dist ⊢
  constructor <;> linarith

/-- Counterexample to the literal fixed-$k$ non-limit equality in Theorem A.2
(`BellPolynomialDraft06.tex:1108`):
for every combinatorial sequence $w$ with $R > 0$, $r \in (0, R)$, and $k \ge 1$, there exists
$s \in (0, r)$ such that
$$\frac{1}{k} \ln\left(\mathcal{D}^{(k)}(k \mathcal{M}(s), r)\right) \ne
  \ln\left(\frac{F(s)}{F(r)}\right) - \mathcal{M}(s) \ln\left(\frac{s}{r}\right),$$
confirming that the display equations in Theorem A.2 hold as the $k \to \infty$ limit
(`tendsto_div_log_cdfDK_atTop`, `tendsto_div_log_one_sub_cdfDK_atTop`) rather than at finite $k$. -/
theorem exists_div_log_cdfDK_ne_of_fixed_k {w : ℕ → ℕ} (hw : IsCombinatorialSeq w)
    {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr0 : 0 < r) (hrR : ENNReal.ofReal r < convRadius w) :
    ∃ s : ℝ, 0 < s ∧ s < r ∧
      Real.log (cdfDK w k ((k : ℝ) * meanM w s) r) / (k : ℝ) ≠
        Real.log (genFun w s / genFun w r) - meanM w s * Real.log (s / r) := by
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.2 (by omega)
  have hMr : 1 < meanM w r := one_lt_meanM hw hr0 hrR
  have hkx : (k : ℝ) ≤ (k : ℝ) * meanM w r := le_mul_of_one_le_right hk_pos.le hMr.le
  have hDr_pos : 0 < cdfDK w k ((k : ℝ) * meanM w r) r := cdfDK_pos_of_ge hw hk hkx hr0 hrR
  have hDr_lt_one : cdfDK w k ((k : ℝ) * meanM w r) r < 1 := by
    have := one_sub_cdfDK_pos hw hk ((k : ℝ) * meanM w r) hr0 hrR
    linarith
  set c : ℝ := Real.log (cdfDK w k ((k : ℝ) * meanM w r) r) / (k : ℝ)
  have hc_neg : c < 0 := div_neg_of_neg_of_pos (Real.log_neg hDr_pos hDr_lt_one) hk_pos
  set L : ℝ → ℝ := fun s ↦ Real.log (genFun w s / genFun w r) - meanM w s * Real.log (s / r)
  have hLr : L r = 0 := by
    dsimp [L]
    rw [div_self (ne_of_gt (genFun_pos hw hr0 hrR)), div_self (ne_of_gt hr0),
      Real.log_one, mul_zero, sub_self]
  have hL_cont : ContinuousAt L r := by
    have hFr_ne : genFun w r ≠ 0 := ne_of_gt (genFun_pos hw hr0 hrR)
    have hF_cont : ContinuousAt (genFun w) r := (hasDerivAt_genFun w hr0 hrR).continuousAt
    have hM_cont : ContinuousAt (meanM w) r := (hasDerivAt_meanM hw hr0 hrR).continuousAt
    have h1 : ContinuousAt (fun s ↦ Real.log (genFun w s / genFun w r)) r :=
      (hF_cont.div_const (genFun w r)).log (div_ne_zero hFr_ne hFr_ne)
    have h2 : ContinuousAt (fun s ↦ meanM w s * Real.log (s / r)) r :=
      hM_cont.mul ((continuousAt_id.div_const r).log (div_ne_zero (ne_of_gt hr0) (ne_of_gt hr0)))
    exact h1.sub h2
  have hL_gt : ∀ᶠ s in 𝓝 r, c < L s := by
    rw [← hLr] at hc_neg
    exact hL_cont.eventually (eventually_gt_nhds hc_neg)
  have hs_mem : ∀ᶠ s in 𝓝[<] r, 0 < s ∧ s < r ∧ c < L s :=
    (eventually_nhdsWithin_of_eventually_nhds
      ((eventually_gt_nhds hr0).and hL_gt)).and self_mem_nhdsWithin |>.mono
      fun s ⟨⟨hs0, hLs⟩, hsr⟩ ↦ ⟨hs0, hsr, hLs⟩
  obtain ⟨s, hs0, hsr, hc_lt_Ls⟩ := hs_mem.exists
  have hsR : ENNReal.ofReal s < convRadius w :=
    lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hsr.le) hrR
  have hMs_le_Mr : (k : ℝ) * meanM w s ≤ (k : ℝ) * meanM w r :=
    mul_le_mul_of_nonneg_left
      ((strictMonoOn_meanM hw ⟨hs0, hsR⟩ ⟨hr0, hrR⟩ hsr).le) hk_pos.le
  have hDs_pos : 0 < cdfDK w k ((k : ℝ) * meanM w s) r :=
    cdfDK_pos_of_ge hw hk (le_mul_of_one_le_right hk_pos.le (one_lt_meanM hw hs0 hsR).le) hr0 hrR
  have hDs_le_Dr : cdfDK w k ((k : ℝ) * meanM w s) r ≤ cdfDK w k ((k : ℝ) * meanM w r) r :=
    cdfDK_mono hw k hMs_le_Mr hr0 hrR
  have hlog_le :
      Real.log (cdfDK w k ((k : ℝ) * meanM w s) r) / (k : ℝ) ≤ c :=
    (div_le_div_iff_of_pos_right hk_pos).2 (Real.log_le_log hDs_pos hDs_le_Dr)
  exact ⟨s, hs0, hsr, ne_of_lt (lt_of_le_of_lt hlog_le hc_lt_Ls)⟩

end

end Papers.arxiv_2609_06281
