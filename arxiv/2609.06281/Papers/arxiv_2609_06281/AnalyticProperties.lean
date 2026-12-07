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

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Papers.arxiv_2609_06281.Defs

/-!
# Elementary Analytic Properties of the Tilted Distribution, Mean, and Variance

This module formalizes the first part of Section 3 ("Elementary analytic properties of
$\mathcal{G}$", `BellPolynomialDraft06.tex:191-262`) of Sophia Li and Shannon Starr, *About the
Cramér Large Deviation Property for Bell Polynomials* (`arXiv:2609.06281v2`).

## Main declarations

- `Papers.arxiv_2609_06281.pmfMu`: the tilted first-row probability mass function
  $\mu_n(r) = \frac{Q_{1, n} r^n}{F(r)}$ (`BellPolynomialDraft06.tex:197`), with positivity and
  normalization $\sum_{n = 1}^\infty \mu_n(r) = 1$ (`hasSum_pmfMu`, `tsum_pmfMu`).
- `Papers.arxiv_2609_06281.meanM`: the mean function
  $\mathcal{M}(r) = \sum_{n = 1}^\infty n \mu_n(r)$ and its logarithmic-derivative identity
  $\mathcal{M}(r) = \frac{r F'(r)}{F(r)}$ (`meanM_eq_mul_deriv_div`, `one_lt_meanM`,
  `strictMonoOn_genFun`).
- `Papers.arxiv_2609_06281.varV`: the variance function
  $\mathcal{V}(r) = \sum_{n = 1}^\infty (n - \mathcal{M}(r))^2 \mu_n(r) =
  \sum_{n = 1}^\infty n^2 \mu_n(r) - \mathcal{M}(r)^2 = r \mathcal{M}'(r)$
  (`varV_eq_tsum_sq_sub_meanM_sq`, `varV_eq_mul_deriv_meanM`, `varV_pos`, `strictMonoOn_meanM`).
- `Papers.arxiv_2609_06281.deriv_rateL_eq`,
  `Papers.arxiv_2609_06281.rateL_unique_min_of_meanM_eq`: derivative
  $\frac{\partial}{\partial r} \mathcal{L}(r, \kappa) = \frac{1}{r}(\kappa \mathcal{M}(r) - 1)$
  and unique minimization at $r = \rho(\kappa)$ when $\mathcal{M}(\rho(\kappa)) = 1 / \kappa$.
- `Papers.arxiv_2609_06281.hasDerivAt_log_genFun_exp`,
  `Papers.arxiv_2609_06281.hasDerivAt_meanM_exp`: logarithmic derivatives with respect to
  $t = \ln r$ (`BellPolynomialDraft06.tex:239-240`).
- `Papers.arxiv_2609_06281.tendsto_meanM_atTop_of_convRadius_eq_top`,
  `Papers.arxiv_2609_06281.tendsto_meanM_atTop_of_tendsto_genFun_atTop`: Lemma 3.1
  (`BellPolynomialDraft06.tex:241-262`).
-/

public section

namespace Papers.arxiv_2609_06281

open Finset Filter Topology
open scoped ENNReal

/-! ### Tilted first-row probability mass function $\mu_n(r)$ -/

/-- Nonnegativity $F(r) \ge 0$ for $r \ge 0$. -/
theorem genFun_nonneg (w : ℕ → ℕ) {r : ℝ} (hr0 : 0 ≤ r) : 0 ≤ genFun w r := by
  rw [genFun_def]
  exact tsum_nonneg fun m ↦ mul_nonneg (Q_nonneg w 1 (m + 1)) (pow_nonneg hr0 (m + 1))

/-- The tilted first-row probability mass function (`BellPolynomialDraft06.tex:197`):
$$\mu_n(r) = \frac{Q_{1, n} r^n}{\sum_{m = 1}^\infty Q_{1, m} r^m} = \frac{Q_{1, n} r^n}{F(r)}$$
for $n \ge 1$ (with $\mu_0(r) = 0$). -/
noncomputable def pmfMu (w : ℕ → ℕ) (r : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else Q w 1 n * r ^ n / genFun w r

/-- Definitional unfolding of `pmfMu`. -/
theorem pmfMu_def (w : ℕ → ℕ) (r : ℝ) (n : ℕ) :
    pmfMu w r n = if n = 0 then 0 else Q w 1 n * r ^ n / genFun w r := by rfl

/-- Boundary convention $\mu_0(r) = 0$. -/
@[simp, grind =]
theorem pmfMu_zero (w : ℕ → ℕ) (r : ℝ) : pmfMu w r 0 = 0 := by
  simp [pmfMu_def]

/-- Evaluation $\mu_n(r) = \frac{Q_{1, n} r^n}{F(r)}$ for $n \ge 1$. -/
theorem pmfMu_of_one_le (w : ℕ → ℕ) (r : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    pmfMu w r n = Q w 1 n * r ^ n / genFun w r := by
  have hn0 : n ≠ 0 := by omega
  simp [pmfMu_def, hn0]

/-- Shifted evaluation $\mu_{n + 1}(r) = \frac{Q_{1, n + 1} r^{n + 1}}{F(r)}$. -/
@[simp, grind =]
theorem pmfMu_succ (w : ℕ → ℕ) (r : ℝ) (n : ℕ) :
    pmfMu w r (n + 1) = Q w 1 (n + 1) * r ^ (n + 1) / genFun w r := by
  simp [pmfMu_def]

/-- Nonnegativity $\mu_n(r) \ge 0$ for $r \ge 0$. -/
theorem pmfMu_nonneg (w : ℕ → ℕ) {r : ℝ} (hr0 : 0 ≤ r) (n : ℕ) : 0 ≤ pmfMu w r n := by
  rcases n with _ | n
  · simp
  · rw [pmfMu_succ]
    exact div_nonneg (mul_nonneg (Q_nonneg w 1 (n + 1)) (pow_nonneg hr0 _)) (genFun_nonneg w hr0)

/-- Strict positivity $\mu_n(r) > 0$ for $n \ge 1$ and $r \in (0, R)$ when $w$ is a combinatorial
sequence. -/
theorem pmfMu_pos {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) {r : ℝ} (hr0 : 0 < r)
    (hrR : ENNReal.ofReal r < convRadius w) {n : ℕ} (hn : 1 ≤ n) :
    0 < pmfMu w r n := by
  rw [pmfMu_of_one_le w r hn]
  exact div_pos (mul_pos (Q_pos hw le_rfl hn) (pow_pos hr0 n)) (genFun_pos hw hr0 hrR)

/-- Normalization $\sum_{n = 1}^\infty \mu_n(r) = 1$ for $r \in (0, R)$
(`BellPolynomialDraft06.tex:195-198`). -/
theorem hasSum_pmfMu {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) {r : ℝ} (hr0 : 0 < r)
    (hrR : ENNReal.ofReal r < convRadius w) :
    HasSum (fun n : ℕ ↦ pmfMu w r (n + 1)) 1 := by
  have hsum : Summable (fun n : ℕ ↦ Q w 1 (n + 1) * r ^ (n + 1)) :=
    (summableGenFun_iff w r).1 (summableGenFun_of_lt_convRadius w hr0.le hrR)
  have hhas : HasSum (fun n : ℕ ↦ Q w 1 (n + 1) * r ^ (n + 1)) (genFun w r) := by
    rw [genFun_def]
    exact hsum.hasSum
  have hF : genFun w r ≠ 0 := ne_of_gt (genFun_pos hw hr0 hrR)
  have hdiv := hhas.div_const (genFun w r)
  rw [div_self hF] at hdiv
  simpa [pmfMu_succ] using hdiv

/-- Summability of $\mu_{n + 1}(r)$ for $r \in (0, R)$. -/
theorem summable_pmfMu {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) {r : ℝ} (hr0 : 0 < r)
    (hrR : ENNReal.ofReal r < convRadius w) :
    Summable (fun n : ℕ ↦ pmfMu w r (n + 1)) :=
  (hasSum_pmfMu hw hr0 hrR).summable

/-- Total mass identity $\sum_{n = 1}^\infty \mu_n(r) = 1$ for $r \in (0, R)$. -/
theorem tsum_pmfMu {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) {r : ℝ} (hr0 : 0 < r)
    (hrR : ENNReal.ofReal r < convRadius w) :
    (∑' n : ℕ, pmfMu w r (n + 1)) = 1 :=
  (hasSum_pmfMu hw hr0 hrR).tsum_eq

/-! ### Moment summability and derivatives inside $(0, R)$ -/

/-- For every $r \ge 0$ with $\mathrm{ofReal}\,r < R$, there exists $r_1 > r$ with
$\mathrm{ofReal}\,r_1 < R$ and `SummableGenFun w r₁`. -/
theorem exists_gt_lt_convRadius (w : ℕ → ℕ) {r : ℝ} (hr0 : 0 ≤ r)
    (hrR : ENNReal.ofReal r < convRadius w) :
    ∃ r₁ : ℝ, r < r₁ ∧ ENNReal.ofReal r₁ < convRadius w ∧ SummableGenFun w r₁ := by
  obtain ⟨y, hr_lt_y, hy_lt_R⟩ := exists_between hrR
  have hy_ne_top : y ≠ ⊤ := ne_top_of_lt hy_lt_R
  have hy_pos : 0 < y.toReal := by
    have h0 : (0 : ℝ≥0∞) < y := lt_of_le_of_lt zero_le hr_lt_y
    exact ENNReal.toReal_pos (ne_of_gt h0) hy_ne_top
  refine ⟨y.toReal, ?_, ?_, ?_⟩
  · have h1 : (ENNReal.ofReal r).toReal < y.toReal :=
      ENNReal.toReal_strict_mono hy_ne_top hr_lt_y
    rwa [ENNReal.toReal_ofReal hr0] at h1
  · rwa [ENNReal.ofReal_toReal hy_ne_top]
  · refine summableGenFun_of_lt_convRadius w hy_pos.le ?_
    rwa [ENNReal.ofReal_toReal hy_ne_top]

/-- Single-term upper bound $Q_{1, n + 1} r^{n + 1} \le F(r)$ when `SummableGenFun w r` holds. -/
theorem Q_one_mul_pow_le_genFun (w : ℕ → ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hsum : SummableGenFun w r)
    (n : ℕ) :
    Q w 1 (n + 1) * r ^ (n + 1) ≤ genFun w r := by
  have hs : Summable (fun m : ℕ ↦ Q w 1 (m + 1) * r ^ (m + 1)) :=
    (summableGenFun_iff w r).1 hsum
  rw [genFun_def]
  exact hs.le_tsum n fun m _ ↦ mul_nonneg (Q_nonneg w 1 (m + 1)) (pow_nonneg hr0 _)

/-- Partial-sum upper bound $\sum_{n < N} Q_{1, n + 1} r^{n + 1} \le F(r)$ when
`SummableGenFun w r` holds. -/
theorem sum_Q_one_mul_pow_le_genFun (w : ℕ → ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hsum : SummableGenFun w r)
    (N : ℕ) :
    (∑ n ∈ Finset.range N, Q w 1 (n + 1) * r ^ (n + 1)) ≤ genFun w r := by
  have hs : Summable (fun m : ℕ ↦ Q w 1 (m + 1) * r ^ (m + 1)) :=
    (summableGenFun_iff w r).1 hsum
  rw [genFun_def]
  exact hs.sum_le_tsum (Finset.range N) fun m _ ↦
    mul_nonneg (Q_nonneg w 1 (m + 1)) (pow_nonneg hr0 _)

/-- Inside the open disk of convergence $[0, R)$, every polynomial moment
$\sum_{n = 1}^\infty n^k Q_{1, n} r^n$ converges. -/
theorem summable_pow_mul_Q_one_mul_pow (w : ℕ → ℕ) (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r)
    (hrR : ENNReal.ofReal r < convRadius w) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ k * (Q w 1 (n + 1) * r ^ (n + 1))) := by
  obtain ⟨r₁, hrr₁, _, hsum₁⟩ := exists_gt_lt_convRadius w hr0 hrR
  have hr₁0 : 0 < r₁ := lt_of_le_of_lt hr0 hrr₁
  have hq0 : 0 ≤ r / r₁ := div_nonneg hr0 hr₁0.le
  have hq1 : ‖r / r₁‖ < 1 := by
    rw [Real.norm_of_nonneg hq0, div_lt_one hr₁0]
    exact hrr₁
  have hgeom : Summable (fun n : ℕ ↦ (n : ℝ) ^ k * (r / r₁) ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one k hq1
  have hgeom_shift : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ k * (r / r₁) ^ (n + 1)) := by
    rw [← summable_nat_add_iff 1] at hgeom
    simpa using hgeom
  refine Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (pow_nonneg (Nat.cast_nonneg _) k)
      (mul_nonneg (Q_nonneg w 1 (n + 1)) (pow_nonneg hr0 _)))
    (fun n ↦ ?_) (hgeom_shift.mul_left (genFun w r₁))
  have hle_F : Q w 1 (n + 1) * r₁ ^ (n + 1) ≤ genFun w r₁ :=
    Q_one_mul_pow_le_genFun w hr₁0.le hsum₁ n
  have hpow : r ^ (n + 1) = r₁ ^ (n + 1) * (r / r₁) ^ (n + 1) := by
    rw [← mul_pow, mul_div_cancel₀ r (ne_of_gt hr₁0)]
  calc
    ((n + 1 : ℕ) : ℝ) ^ k * (Q w 1 (n + 1) * r ^ (n + 1))
        = (Q w 1 (n + 1) * r₁ ^ (n + 1)) *
            (((n + 1 : ℕ) : ℝ) ^ k * (r / r₁) ^ (n + 1)) := by
      rw [hpow]; ring
    _ ≤ genFun w r₁ * (((n + 1 : ℕ) : ℝ) ^ k * (r / r₁) ^ (n + 1)) :=
      mul_le_mul_of_nonneg_right hle_F
        (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) k) (pow_nonneg hq0 _))

/-- Inside $[0, R)$, every polynomial moment $\sum_{n = 1}^\infty n^k \mu_n(r)$ converges. -/
theorem summable_pow_mul_pmfMu (w : ℕ → ℕ) (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r)
    (hrR : ENNReal.ofReal r < convRadius w) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ k * pmfMu w r (n + 1)) := by
  have h := (summable_pow_mul_Q_one_mul_pow w k hr0 hrR).div_const (genFun w r)
  refine h.congr fun n ↦ ?_
  rw [pmfMu_succ, mul_div_assoc]

/-- First-moment summability $\sum_{n = 1}^\infty n \mu_n(r) < \infty$ for $r \in [0, R)$. -/
theorem summable_mul_pmfMu (w : ℕ → ℕ) {r : ℝ} (hr0 : 0 ≤ r)
    (hrR : ENNReal.ofReal r < convRadius w) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * pmfMu w r (n + 1)) := by
  simpa using summable_pow_mul_pmfMu w 1 hr0 hrR

/-- Second-moment summability $\sum_{n = 1}^\infty n^2 \mu_n(r) < \infty$ for $r \in [0, R)$. -/
theorem summable_sq_mul_pmfMu (w : ℕ → ℕ) {r : ℝ} (hr0 : 0 ≤ r)
    (hrR : ENNReal.ofReal r < convRadius w) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ 2 * pmfMu w r (n + 1)) :=
  summable_pow_mul_pmfMu w 2 hr0 hrR

/-- Summability of the term-by-term derivative series $\sum_{n = 1}^\infty n Q_{1, n} r^{n - 1}$
for $r \in [0, R)$. -/
theorem summable_deriv_genFun_series (w : ℕ → ℕ) {r : ℝ} (hr0 : 0 ≤ r)
    (hrR : ENNReal.ofReal r < convRadius w) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * Q w 1 (n + 1) * r ^ n) := by
  obtain ⟨r₁, hrr₁, hr₁R, _⟩ := exists_gt_lt_convRadius w hr0 hrR
  have hr₁0 : 0 < r₁ := lt_of_le_of_lt hr0 hrr₁
  have h1 := (summable_pow_mul_Q_one_mul_pow w 1 hr₁0.le hr₁R).div_const r₁
  refine Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Q_nonneg w 1 (n + 1))) (pow_nonneg hr0 n))
    (fun n ↦ ?_) h1
  have hEq :
      (((n + 1 : ℕ) : ℝ) ^ 1 * (Q w 1 (n + 1) * r₁ ^ (n + 1))) / r₁ =
        ((n + 1 : ℕ) : ℝ) * Q w 1 (n + 1) * r₁ ^ n := by
    rw [pow_one, pow_succ, ← mul_assoc, ← mul_assoc, mul_div_cancel_right₀ _ (ne_of_gt hr₁0)]
  rw [hEq]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hrr₁.le n)
    (mul_nonneg (Nat.cast_nonneg _) (Q_nonneg w 1 (n + 1)))

/-- Term-by-term differentiability of the generating function $F(r)$ on $(0, R)$:
$$F'(r) = \sum_{n = 1}^\infty n Q_{1, n} r^{n - 1}.$$ -/
theorem hasDerivAt_genFun (w : ℕ → ℕ) {r : ℝ} (hr0 : 0 < r)
    (hrR : ENNReal.ofReal r < convRadius w) :
    HasDerivAt (genFun w) (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * Q w 1 (n + 1) * r ^ n) r := by
  obtain ⟨r₁, hrr₁, hr₁R, _⟩ := exists_gt_lt_convRadius w hr0.le hrR
  have hr₁0 : 0 < r₁ := lt_of_lt_of_le hr0 hrr₁.le
  have hu : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * Q w 1 (n + 1) * r₁ ^ n) :=
    summable_deriv_genFun_series w hr₁0.le hr₁R
  have hmem : r ∈ Set.Ioo (0 : ℝ) r₁ := ⟨hr0, hrr₁⟩
  have hfn : genFun w = fun z : ℝ ↦ ∑' n : ℕ, Q w 1 (n + 1) * z ^ (n + 1) := by
    ext z; exact genFun_def w z
  rw [hfn]
  refine hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (g := fun n z ↦ Q w 1 (n + 1) * z ^ (n + 1))
    (g' := fun n z ↦ ((n + 1 : ℕ) : ℝ) * Q w 1 (n + 1) * z ^ n)
    (fun n y _ ↦ ?_) (fun n y hy ↦ ?_) hmem
    ((summableGenFun_iff w r).1 (summableGenFun_of_lt_convRadius w hr0.le hrR)) hmem
  · have hpow : HasDerivAt (fun z : ℝ ↦ z ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * y ^ n) y := by
      simpa using hasDerivAt_pow (n + 1) y
    convert hpow.const_mul (Q w 1 (n + 1)) using 1
    ring
  · have hy0 : 0 ≤ y := hy.1.le
    have hnonneg : 0 ≤ ((n + 1 : ℕ) : ℝ) * Q w 1 (n + 1) * y ^ n :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Q_nonneg w 1 (n + 1))) (pow_nonneg hy0 n)
    rw [Real.norm_of_nonneg hnonneg]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0 hy.2.le n)
      (mul_nonneg (Nat.cast_nonneg _) (Q_nonneg w 1 (n + 1)))

/-- Formula for `deriv (genFun w) r` on $(0, R)$. -/
theorem deriv_genFun (w : ℕ → ℕ) {r : ℝ} (hr0 : 0 < r)
    (hrR : ENNReal.ofReal r < convRadius w) :
    deriv (genFun w) r = ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * Q w 1 (n + 1) * r ^ n :=
  (hasDerivAt_genFun w hr0 hrR).deriv

/-- Strict positivity $F'(r) > 0$ on $(0, R)$ when $w$ is a combinatorial sequence. -/
theorem deriv_genFun_pos {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) {r : ℝ} (hr0 : 0 < r)
    (hrR : ENNReal.ofReal r < convRadius w) :
    0 < deriv (genFun w) r := by
  rw [deriv_genFun w hr0 hrR]
  have hsum := summable_deriv_genFun_series w hr0.le hrR
  have h0 : 0 < ((0 + 1 : ℕ) : ℝ) * Q w 1 (0 + 1) * r ^ 0 := by
    simp only [Nat.zero_add, Nat.cast_one, one_mul, pow_zero, mul_one]
    exact Q_pos hw le_rfl le_rfl
  exact lt_of_lt_of_le h0 (hsum.le_tsum 0 fun m _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Q_nonneg w 1 (m + 1))) (pow_nonneg hr0.le m))

/-! ### Mean function $\mathcal{M}(r)$ -/

/-- The mean function $\mathcal{M}(r) = \sum_{n = 1}^\infty n \mu_n(r)$
(`BellPolynomialDraft06.tex:200-205`). -/
noncomputable def meanM (w : ℕ → ℕ) (r : ℝ) : ℝ :=
  ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * pmfMu w r (n + 1)

/-- Definitional unfolding of `meanM`. -/
theorem meanM_def (w : ℕ → ℕ) (r : ℝ) :
    meanM w r = ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * pmfMu w r (n + 1) := by rfl

/-- Logarithmic-derivative representation $\mathcal{M}(r) = \frac{r F'(r)}{F(r)}$ for $r \in (0, R)$
(`BellPolynomialDraft06.tex:201-205`). -/
theorem meanM_eq_mul_deriv_div (w : ℕ → ℕ) {r : ℝ} (hr0 : 0 < r)
    (hrR : ENNReal.ofReal r < convRadius w) :
    meanM w r = r * deriv (genFun w) r / genFun w r := by
  rw [meanM_def, deriv_genFun w hr0 hrR, ← tsum_mul_left, ← tsum_div_const]
  refine tsum_congr fun n ↦ ?_
  rw [pmfMu_succ, pow_succ]
  ring

/-- Identity $r F'(r) = \mathcal{M}(r) F(r)$ for $r \in (0, R)$ when $w$ is a combinatorial
sequence. -/
theorem mul_deriv_genFun_eq_meanM_mul {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) {r : ℝ}
    (hr0 : 0 < r) (hrR : ENNReal.ofReal r < convRadius w) :
    r * deriv (genFun w) r = meanM w r * genFun w r := by
  have hF : genFun w r ≠ 0 := ne_of_gt (genFun_pos hw hr0 hrR)
  rw [meanM_eq_mul_deriv_div w hr0 hrR, div_mul_cancel₀ _ hF]

/-- For every combinatorial sequence $w$ and $r \in (0, R)$, $\mathcal{M}(r) > 1$. -/
theorem one_lt_meanM {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) {r : ℝ} (hr0 : 0 < r)
    (hrR : ENNReal.ofReal r < convRadius w) :
    1 < meanM w r := by
  rw [meanM_def, ← tsum_pmfMu hw hr0 hrR]
  have hsum1 := summable_pmfMu hw hr0 hrR
  have hsumM := summable_mul_pmfMu w hr0.le hrR
  refine Summable.tsum_lt_tsum_of_nonneg (i := 1) (fun n ↦ pmfMu_nonneg w hr0.le (n + 1))
    (fun n ↦ ?_) ?_ hsumM
  · have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    simpa using mul_le_mul_of_nonneg_right hn1 (pmfMu_nonneg w hr0.le (n + 1))
  · have hmu2 : 0 < pmfMu w r 2 := pmfMu_pos hw hr0 hrR (by omega)
    have hcast : ((1 + 1 : ℕ) : ℝ) = 2 := by norm_num
    rw [hcast]
    linarith

/-- Strict positivity $\mathcal{M}(r) > 0$ on $(0, R)$ (`BellPolynomialDraft06.tex:207`). -/
theorem meanM_pos {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) {r : ℝ} (hr0 : 0 < r)
    (hrR : ENNReal.ofReal r < convRadius w) :
    0 < meanM w r :=
  lt_trans zero_lt_one (one_lt_meanM hw hr0 hrR)

/-- Strict monotonicity of $F(r)$ on $[0, R)$ (`BellPolynomialDraft06.tex:207`). -/
theorem strictMonoOn_genFun {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) :
    StrictMonoOn (genFun w) { r : ℝ | 0 ≤ r ∧ ENNReal.ofReal r < convRadius w } := by
  rintro r₁ ⟨hr₁0, _⟩ r₂ ⟨hr₂0, hr₂R⟩ hlt
  have hsum₂ : Summable (fun n : ℕ ↦ Q w 1 (n + 1) * r₂ ^ (n + 1)) :=
    (summableGenFun_iff w r₂).1 (summableGenFun_of_lt_convRadius w hr₂0 hr₂R)
  rw [genFun_def, genFun_def]
  refine Summable.tsum_lt_tsum_of_nonneg (i := 0)
    (fun n ↦ mul_nonneg (Q_nonneg w 1 (n + 1)) (pow_nonneg hr₁0 (n + 1)))
    (fun n ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₁0 hlt.le (n + 1))
      (Q_nonneg w 1 (n + 1)))
    ?_ hsum₂
  simp only [Nat.zero_add, pow_one]
  exact mul_lt_mul_of_pos_left hlt (Q_pos hw le_rfl le_rfl)

/-! ### Variance function $\mathcal{V}(r)$ and monotonicity of $\mathcal{M}(r)$ -/

/-- The variance function (`BellPolynomialDraft06.tex:210-215, 442`):
$$\mathcal{V}(r) = \sum_{n = 1}^\infty (n - \mathcal{M}(r))^2 \mu_n(r).$$ -/
noncomputable def varV (w : ℕ → ℕ) (r : ℝ) : ℝ :=
  ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) - meanM w r) ^ 2 * pmfMu w r (n + 1)

/-- Definitional unfolding of `varV`. -/
theorem varV_def (w : ℕ → ℕ) (r : ℝ) :
    varV w r = ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) - meanM w r) ^ 2 * pmfMu w r (n + 1) := by rfl

/-- Summability of the variance series $\sum_{n = 1}^\infty (n - \mathcal{M}(r))^2 \mu_n(r)$
for $r \in [0, R)$. -/
theorem summable_varV_series (w : ℕ → ℕ) {r : ℝ} (hr0 : 0 ≤ r)
    (hrR : ENNReal.ofReal r < convRadius w) :
    Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) - meanM w r) ^ 2 * pmfMu w r (n + 1)) := by
  have h2 := summable_sq_mul_pmfMu w hr0 hrR
  have h1 := (summable_mul_pmfMu w hr0 hrR).mul_left (2 * meanM w r)
  have h0 : Summable (fun n : ℕ ↦ (meanM w r) ^ 2 * pmfMu w r (n + 1)) := by
    simpa using (summable_pow_mul_pmfMu w 0 hr0 hrR).mul_left ((meanM w r) ^ 2)
  refine ((h2.sub h1).add h0).congr fun n ↦ ?_
  ring

/-- Second-moment decomposition (`BellPolynomialDraft06.tex:214`):
$$\mathcal{V}(r) =
  \sum_{n = 1}^\infty n^2 \mu_n(r) - \left(\sum_{n = 1}^\infty n \mu_n(r)\right)^2.$$ -/
theorem varV_eq_tsum_sq_sub_meanM_sq {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) {r : ℝ}
    (hr0 : 0 < r) (hrR : ENNReal.ofReal r < convRadius w) :
    varV w r =
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * pmfMu w r (n + 1)) - (meanM w r) ^ 2 := by
  have h2 := summable_sq_mul_pmfMu w hr0.le hrR
  have h1 := summable_mul_pmfMu w hr0.le hrR
  have h0 := summable_pmfMu hw hr0 hrR
  have h1' : Summable (fun n : ℕ ↦ (2 * meanM w r) * (((n + 1 : ℕ) : ℝ) * pmfMu w r (n + 1))) :=
    h1.mul_left (2 * meanM w r)
  have h0' : Summable (fun n : ℕ ↦ (meanM w r) ^ 2 * pmfMu w r (n + 1)) :=
    h0.mul_left ((meanM w r) ^ 2)
  rw [varV_def]
  have hcongr :
      (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) - meanM w r) ^ 2 * pmfMu w r (n + 1)) =
        fun n : ℕ ↦
          (((n + 1 : ℕ) : ℝ) ^ 2 * pmfMu w r (n + 1) -
            (2 * meanM w r) * (((n + 1 : ℕ) : ℝ) * pmfMu w r (n + 1))) +
          (meanM w r) ^ 2 * pmfMu w r (n + 1) := by
    ext n; ring
  rw [hcongr, (h2.sub h1').tsum_add h0', h2.tsum_sub h1', h1.tsum_mul_left, h0.tsum_mul_left,
    tsum_pmfMu hw hr0 hrR, ← meanM_def]
  ring

/-- Strict positivity $\mathcal{V}(r) > 0$ on $(0, R)$ (`BellPolynomialDraft06.tex:216-217`). -/
theorem varV_pos {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) {r : ℝ} (hr0 : 0 < r)
    (hrR : ENNReal.ofReal r < convRadius w) :
    0 < varV w r := by
  rw [varV_def]
  have hsum := summable_varV_series w hr0.le hrR
  have hM : 1 < meanM w r := one_lt_meanM hw hr0 hrR
  have h0 : 0 < (((0 + 1 : ℕ) : ℝ) - meanM w r) ^ 2 * pmfMu w r (0 + 1) := by
    simp only [Nat.zero_add, Nat.cast_one]
    exact mul_pos (sq_pos_of_ne_zero (by linarith)) (pmfMu_pos hw hr0 hrR le_rfl)
  exact lt_of_lt_of_le h0
    (hsum.le_tsum 0 fun m _ ↦ mul_nonneg (sq_nonneg _) (pmfMu_nonneg w hr0.le (m + 1)))

/-- Differentiability of $r \mapsto r F'(r) = \sum_{n = 1}^\infty n Q_{1, n} r^n$ on $(0, R)$, with
derivative $\frac{1}{r} \sum_{n = 1}^\infty n^2 Q_{1, n} r^n$. -/
theorem hasDerivAt_mul_deriv_genFun (w : ℕ → ℕ) {r : ℝ} (hr0 : 0 < r)
    (hrR : ENNReal.ofReal r < convRadius w) :
    HasDerivAt (fun s : ℝ ↦ ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * (Q w 1 (n + 1) * s ^ (n + 1)))
      ((∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * (Q w 1 (n + 1) * r ^ (n + 1))) / r) r := by
  obtain ⟨r₁, hrr₁, hr₁R, _⟩ := exists_gt_lt_convRadius w hr0.le hrR
  have hr₁0 : 0 < r₁ := lt_of_lt_of_le hr0 hrr₁.le
  have hr₁_ne : r₁ ≠ 0 := ne_of_gt hr₁0
  have hr_ne : r ≠ 0 := ne_of_gt hr0
  have hu :
      Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ 2 * Q w 1 (n + 1) * r₁ ^ n) := by
    have h2 := (summable_pow_mul_Q_one_mul_pow w 2 hr₁0.le hr₁R).div_const r₁
    refine h2.congr fun n ↦ ?_
    rw [pow_succ]
    field_simp [hr₁_ne]
    ring
  have hmem : r ∈ Set.Ioo (0 : ℝ) r₁ := ⟨hr0, hrr₁⟩
  have htsum := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (g := fun n s ↦ ((n + 1 : ℕ) : ℝ) * (Q w 1 (n + 1) * s ^ (n + 1)))
    (g' := fun n s ↦ ((n + 1 : ℕ) : ℝ) ^ 2 * Q w 1 (n + 1) * s ^ n)
    (fun n y _ ↦ ?_) (fun n y hy ↦ ?_) hmem
    (by simpa using summable_pow_mul_Q_one_mul_pow w 1 hr0.le hrR) hmem
  · convert htsum using 1
    rw [← tsum_div_const]
    refine tsum_congr fun n ↦ ?_
    rw [pow_succ]
    field_simp [hr_ne]
    ring
  · have hpow : HasDerivAt (fun z : ℝ ↦ z ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * y ^ n) y := by
      simpa using hasDerivAt_pow (n + 1) y
    convert hpow.const_mul (((n + 1 : ℕ) : ℝ) * Q w 1 (n + 1)) using 1
    · ext z; ring
    · ring
  · have hy0 : 0 ≤ y := hy.1.le
    have hnonneg : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * Q w 1 (n + 1) * y ^ n :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (Q_nonneg w 1 (n + 1))) (pow_nonneg hy0 n)
    rw [Real.norm_of_nonneg hnonneg]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0 hy.2.le n)
      (mul_nonneg (sq_nonneg _) (Q_nonneg w 1 (n + 1)))

/-- Differentiability of $\mathcal{M}(r)$ on $(0, R)$ with derivative $\mathcal{V}(r) / r$
(`BellPolynomialDraft06.tex:210-215`). -/
theorem hasDerivAt_meanM {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) {r : ℝ} (hr0 : 0 < r)
    (hrR : ENNReal.ofReal r < convRadius w) :
    HasDerivAt (meanM w) (varV w r / r) r := by
  have hF : HasDerivAt (genFun w) (deriv (genFun w) r) r :=
    (hasDerivAt_genFun w hr0 hrR).congr_deriv (deriv_genFun w hr0 hrR).symm
  have hN := hasDerivAt_mul_deriv_genFun w hr0 hrR
  have hF_ne : genFun w r ≠ 0 := ne_of_gt (genFun_pos hw hr0 hrR)
  have hquot :
      HasDerivAt
        (fun s : ℝ ↦
          (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * (Q w 1 (n + 1) * s ^ (n + 1))) / genFun w s)
        (((∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * (Q w 1 (n + 1) * r ^ (n + 1))) / r * genFun w r -
          (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * (Q w 1 (n + 1) * r ^ (n + 1))) * deriv (genFun w) r) /
          (genFun w r) ^ 2) r :=
    hN.div hF hF_ne
  have heq_fun :
      (fun s : ℝ ↦ (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * (Q w 1 (n + 1) * s ^ (n + 1))) / genFun w s) =
        meanM w := by
    ext s
    rw [meanM_def, ← tsum_div_const]
    refine tsum_congr fun n ↦ ?_
    rw [pmfMu_succ, mul_div_assoc]
  rw [heq_fun] at hquot
  refine hquot.congr_deriv ?_
  have hN_val :
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * (Q w 1 (n + 1) * r ^ (n + 1))) =
        meanM w r * genFun w r := by
    have h1 := congrFun heq_fun r
    rw [← h1, div_mul_cancel₀ _ hF_ne]
  have hN'_val :
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * (Q w 1 (n + 1) * r ^ (n + 1))) =
        (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * pmfMu w r (n + 1)) * genFun w r := by
    rw [← tsum_mul_right]
    refine tsum_congr fun n ↦ ?_
    rw [pmfMu_succ, mul_assoc, div_mul_cancel₀ _ hF_ne]
  have hF'_val : deriv (genFun w) r = meanM w r * genFun w r / r := by
    have h2 := mul_deriv_genFun_eq_meanM_mul hw hr0 hrR
    exact eq_div_of_mul_eq (ne_of_gt hr0) (by linarith)
  rw [varV_eq_tsum_sq_sub_meanM_sq hw hr0 hrR, hN_val, hN'_val, hF'_val]
  have hr_ne : r ≠ 0 := ne_of_gt hr0
  field_simp [hF_ne, hr_ne]

/-- Formula $\mathcal{V}(r) = r \frac{d}{dr} \mathcal{M}(r)$ for $r \in (0, R)$
(`BellPolynomialDraft06.tex:210`). -/
theorem varV_eq_mul_deriv_meanM {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) {r : ℝ}
    (hr0 : 0 < r) (hrR : ENNReal.ofReal r < convRadius w) :
    varV w r = r * deriv (meanM w) r := by
  rw [(hasDerivAt_meanM hw hr0 hrR).deriv, mul_div_cancel₀ _ (ne_of_gt hr0)]

/-- Strict positivity $\mathcal{M}'(r) > 0$ on $(0, R)$. -/
theorem deriv_meanM_pos {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) {r : ℝ} (hr0 : 0 < r)
    (hrR : ENNReal.ofReal r < convRadius w) :
    0 < deriv (meanM w) r := by
  rw [(hasDerivAt_meanM hw hr0 hrR).deriv]
  exact div_pos (varV_pos hw hr0 hrR) hr0

/-- Strict monotonicity of $\mathcal{M}(r)$ on $(0, R)$ (`BellPolynomialDraft06.tex:218`). -/
theorem strictMonoOn_meanM {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) :
    StrictMonoOn (meanM w) { r : ℝ | 0 < r ∧ ENNReal.ofReal r < convRadius w } := by
  have hconv : Convex ℝ { r : ℝ | 0 < r ∧ ENNReal.ofReal r < convRadius w } := by
    rintro x ⟨hx0, hxR⟩ y ⟨hy0, hyR⟩ a b ha hb hab
    have hpos : 0 < a * x + b * y := by
      rcases lt_or_eq_of_le ha with ha' | rfl
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx0) (mul_nonneg hb hy0.le)
      · rw [zero_add] at hab; subst hab
        simpa using hy0
    refine ⟨hpos, ?_⟩
    have hle : a * x + b * y ≤ max x y := by
      calc
        a * x + b * y ≤ a * max x y + b * max x y :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left x y) ha)
            (mul_le_mul_of_nonneg_left (le_max_right x y) hb)
        _ = (a + b) * max x y := by ring
        _ = max x y := by rw [hab, one_mul]
    have hmax_lt : ENNReal.ofReal (max x y) < convRadius w := by
      rcases le_total x y with hxy | hyx
      · rwa [max_eq_right hxy]
      · rwa [max_eq_left hyx]
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hle) hmax_lt
  refine strictMonoOn_of_deriv_pos hconv (fun r hr ↦ ?_) (fun r hr ↦ ?_)
  · exact (hasDerivAt_meanM hw hr.1 hr.2).continuousAt.continuousWithinAt
  · obtain ⟨hr0, hrR⟩ := interior_subset hr
    exact deriv_meanM_pos hw hr0 hrR

/-! ### Derivative and minimization of $\mathcal{L}(r, \kappa)$ and log-convexity in $t$ -/

/-- Derivative of $\mathcal{L}(r, \kappa)$ with respect to $r \in (0, R)$
(`BellPolynomialDraft06.tex:222, 226`):
$$\frac{\partial}{\partial r} \mathcal{L}(r, \kappa) =
  \kappa \frac{F'(r)}{F(r)} - \frac{1}{r} = \frac{1}{r}(\kappa \mathcal{M}(r) - 1).$$ -/
theorem hasDerivAt_rateL {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) (κ : ℝ) {r : ℝ}
    (hr0 : 0 < r) (hrR : ENNReal.ofReal r < convRadius w) :
    HasDerivAt (fun s ↦ rateL w s κ) ((1 / r) * (κ * meanM w r - 1)) r := by
  have hF_pos : 0 < genFun w r := genFun_pos hw hr0 hrR
  have hlogF : HasDerivAt (fun s ↦ Real.log (genFun w s)) (deriv (genFun w) r / genFun w r) r :=
    ((hasDerivAt_genFun w hr0 hrR).congr_deriv (deriv_genFun w hr0 hrR).symm).log
      (ne_of_gt hF_pos)
  have hlogr : HasDerivAt Real.log (r⁻¹) r := Real.hasDerivAt_log (ne_of_gt hr0)
  have hdiff :
      HasDerivAt (fun s ↦ rateL w s κ) (κ * (deriv (genFun w) r / genFun w r) - r⁻¹) r := by
    have h1 := (hlogF.const_mul κ).sub hlogr
    have hfn : ((fun y ↦ κ * Real.log (genFun w y)) - Real.log) = (fun s ↦ rateL w s κ) := by
      ext s; exact (rateL_apply w s κ).symm
    rwa [hfn] at h1
  refine hdiff.congr_deriv ?_
  rw [meanM_eq_mul_deriv_div w hr0 hrR]
  have hr_ne : r ≠ 0 := ne_of_gt hr0
  have hF_ne : genFun w r ≠ 0 := ne_of_gt hF_pos
  field_simp [hr_ne, hF_ne]

/-- Formula for `deriv (fun s ↦ rateL w s κ) r` on $(0, R)$ (`BellPolynomialDraft06.tex:226`). -/
theorem deriv_rateL_eq {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) (κ : ℝ) {r : ℝ}
    (hr0 : 0 < r) (hrR : ENNReal.ofReal r < convRadius w) :
    deriv (fun s ↦ rateL w s κ) r = (1 / r) * (κ * meanM w r - 1) :=
  (hasDerivAt_rateL hw κ hr0 hrR).deriv

/-- When $\mathcal{M}(\rho) = 1 / \kappa$, $\frac{\partial}{\partial r} \mathcal{L}(r, \kappa) < 0$
for $r \in (0, \rho)$ and $> 0$ for $r \in (\rho, R)$ (`BellPolynomialDraft06.tex:229-230`). -/
theorem deriv_rateL_sign_of_meanM_eq {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) {κ ρ : ℝ}
    (hκ : 0 < κ) (hρ0 : 0 < ρ) (hρR : ENNReal.ofReal ρ < convRadius w) (hM : meanM w ρ = 1 / κ) :
    (∀ r ∈ Set.Ioo 0 ρ, deriv (fun s ↦ rateL w s κ) r < 0) ∧
      (∀ r, ρ < r → ENNReal.ofReal r < convRadius w → 0 < deriv (fun s ↦ rateL w s κ) r) := by
  have hκM : κ * meanM w ρ = 1 := by rw [hM, mul_one_div_cancel (ne_of_gt hκ)]
  refine ⟨fun r hr ↦ ?_, fun r hρr hrR ↦ ?_⟩
  · have hrR : ENNReal.ofReal r < convRadius w :=
      lt_trans ((ENNReal.ofReal_lt_ofReal_iff hρ0).2 hr.2) hρR
    rw [deriv_rateL_eq hw κ hr.1 hrR]
    have hlt : meanM w r < meanM w ρ :=
      strictMonoOn_meanM hw ⟨hr.1, hrR⟩ ⟨hρ0, hρR⟩ hr.2
    have hneg : κ * meanM w r - 1 < 0 := by
      have := mul_lt_mul_of_pos_left hlt hκ
      linarith
    exact mul_neg_of_pos_of_neg (one_div_pos.2 hr.1) hneg
  · have hr0 : 0 < r := lt_trans hρ0 hρr
    rw [deriv_rateL_eq hw κ hr0 hrR]
    have hgt : meanM w ρ < meanM w r :=
      strictMonoOn_meanM hw ⟨hρ0, hρR⟩ ⟨hr0, hrR⟩ hρr
    have hpos : 0 < κ * meanM w r - 1 := by
      have := mul_lt_mul_of_pos_left hgt hκ
      linarith
    exact mul_pos (one_div_pos.2 hr0) hpos

/-- If $\mathcal{M}(\rho) = 1 / \kappa$ for $\rho \in (0, R)$, then $r = \rho$ is the unique
minimizer of $\mathcal{L}(\cdot, \kappa)$ on $(0, R)$ (`BellPolynomialDraft06.tex:228-232`). -/
theorem rateL_unique_min_of_meanM_eq {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) {κ r ρ : ℝ}
    (hκ : 0 < κ) (hr0 : 0 < r) (hrR : ENNReal.ofReal r < convRadius w)
    (hρ0 : 0 < ρ) (hρR : ENNReal.ofReal ρ < convRadius w) (hM : meanM w ρ = 1 / κ) :
    rateL w ρ κ ≤ rateL w r κ ∧ (rateL w r κ = rateL w ρ κ ↔ r = ρ) := by
  obtain ⟨hneg, hpos⟩ := deriv_rateL_sign_of_meanM_eq hw hκ hρ0 hρR hM
  have hstrict_left : StrictAntiOn (fun s ↦ rateL w s κ) (Set.Ioc 0 ρ) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 ρ) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · have hsR : ENNReal.ofReal s < convRadius w :=
        lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hs.2) hρR
      exact (hasDerivAt_rateL hw κ hs.1 hsR).continuousAt.continuousWithinAt
    · rw [interior_Ioc] at hs
      exact hneg s hs
  rcases lt_trichotomy r ρ with hrlt | rfl | hrgt
  · have hlt : rateL w ρ κ < rateL w r κ :=
      hstrict_left ⟨hr0, hrlt.le⟩ ⟨hρ0, le_rfl⟩ hrlt
    exact ⟨hlt.le, ⟨fun h ↦ absurd h (ne_of_gt hlt), fun h ↦ absurd h (ne_of_lt hrlt)⟩⟩
  · exact ⟨le_rfl, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
  · have hstrict_right : StrictMonoOn (fun s ↦ rateL w s κ) (Set.Icc ρ r) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc ρ r) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · have hs0 : 0 < s := lt_of_lt_of_le hρ0 hs.1
        have hsR : ENNReal.ofReal s < convRadius w :=
          lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hs.2) hrR
        exact (hasDerivAt_rateL hw κ hs0 hsR).continuousAt.continuousWithinAt
      · rw [interior_Icc] at hs
        have hsR : ENNReal.ofReal s < convRadius w :=
          lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hs.2.le) hrR
        exact hpos s hs.1 hsR
    have hlt : rateL w ρ κ < rateL w r κ :=
      hstrict_right ⟨le_rfl, hrgt.le⟩ ⟨hrgt.le, le_rfl⟩ hrgt
    exact ⟨hlt.le, ⟨fun h ↦ absurd h (ne_of_gt hlt), fun h ↦ absurd h (ne_of_gt hrgt)⟩⟩

/-- First logarithmic derivative in $t = \ln r$:
$\frac{d}{dt} \ln(F(e^t)) = \mathcal{M}(e^t)$ (`BellPolynomialDraft06.tex:239`). -/
theorem hasDerivAt_log_genFun_exp {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) {t : ℝ}
    (ht : ENNReal.ofReal (Real.exp t) < convRadius w) :
    HasDerivAt (fun s ↦ Real.log (genFun w (Real.exp s))) (meanM w (Real.exp t)) t := by
  have hexp_pos : 0 < Real.exp t := Real.exp_pos t
  have hF_pos : 0 < genFun w (Real.exp t) := genFun_pos hw hexp_pos ht
  have hF : HasDerivAt (genFun w) (deriv (genFun w) (Real.exp t)) (Real.exp t) :=
    (hasDerivAt_genFun w hexp_pos ht).congr_deriv (deriv_genFun w hexp_pos ht).symm
  have hcomp := (hF.comp t (Real.hasDerivAt_exp t)).log (ne_of_gt hF_pos)
  refine hcomp.congr_deriv ?_
  dsimp only [Function.comp]
  rw [meanM_eq_mul_deriv_div w hexp_pos ht, mul_comm (deriv (genFun w) (Real.exp t))]

/-- Second logarithmic derivative in $t = \ln r$:
$\frac{d}{dt} \mathcal{M}(e^t) = \mathcal{V}(e^t) > 0$ (`BellPolynomialDraft06.tex:239`). -/
theorem hasDerivAt_meanM_exp {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) {t : ℝ}
    (ht : ENNReal.ofReal (Real.exp t) < convRadius w) :
    HasDerivAt (fun s ↦ meanM w (Real.exp s)) (varV w (Real.exp t)) t := by
  have hexp_pos : 0 < Real.exp t := Real.exp_pos t
  have hM := hasDerivAt_meanM hw hexp_pos ht
  have hcomp := hM.comp t (Real.hasDerivAt_exp t)
  refine hcomp.congr_deriv ?_
  exact div_mul_cancel₀ (varV w (Real.exp t)) (ne_of_gt hexp_pos)

/-! ### Lemma 3.1: Boundary behavior $\lim_{r \to R^-} \mathcal{M}(r) = \infty$ -/

/-- Chebyshev inequality for the partial mass $\sum_{n = 1}^N \mu_n(e^T)$
(`BellPolynomialDraft06.tex:247-251`): for $t < T$ with $e^T < R$,
$$\sum_{n = 1}^N \mu_n(e^T) \le \exp\left(N(T - t) + \ln(F(e^t)) - \ln(F(e^T))\right).$$ -/
theorem sum_pmfMu_exp_le {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) (N : ℕ) {t T : ℝ}
    (htT : t ≤ T) (hTR : ENNReal.ofReal (Real.exp T) < convRadius w) :
    (∑ n ∈ Finset.range N, pmfMu w (Real.exp T) (n + 1)) ≤
      Real.exp ((N : ℝ) * (T - t)) * (genFun w (Real.exp t) / genFun w (Real.exp T)) := by
  have htR : ENNReal.ofReal (Real.exp t) < convRadius w :=
    lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 htT)) hTR
  have hsum_t : SummableGenFun w (Real.exp t) :=
    summableGenFun_of_lt_convRadius w (Real.exp_pos t).le htR
  have hFT_pos : 0 < genFun w (Real.exp T) := genFun_pos hw (Real.exp_pos T) hTR
  calc
    (∑ n ∈ Finset.range N, pmfMu w (Real.exp T) (n + 1))
        = (∑ n ∈ Finset.range N, Q w 1 (n + 1) * (Real.exp T) ^ (n + 1)) /
            genFun w (Real.exp T) := by
      simp only [pmfMu_succ, div_eq_mul_inv, ← Finset.sum_mul]
    _ ≤ (∑ n ∈ Finset.range N,
          Real.exp ((N : ℝ) * (T - t)) * (Q w 1 (n + 1) * (Real.exp t) ^ (n + 1))) /
          genFun w (Real.exp T) := by
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun n hn ↦ ?_) hFT_pos.le
      have hnN : ((n + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (Finset.mem_range.1 hn)
      have hexp :
          (Real.exp T) ^ (n + 1) ≤ Real.exp ((N : ℝ) * (T - t)) * (Real.exp t) ^ (n + 1) := by
        rw [← Real.exp_nat_mul T, ← Real.exp_nat_mul t, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have hdiff : 0 ≤ T - t := sub_nonneg.2 htT
        have hmul := mul_le_mul_of_nonneg_right hnN hdiff
        linarith
      calc
        Q w 1 (n + 1) * (Real.exp T) ^ (n + 1)
            ≤ Q w 1 (n + 1) * (Real.exp ((N : ℝ) * (T - t)) * (Real.exp t) ^ (n + 1)) :=
          mul_le_mul_of_nonneg_left hexp (Q_nonneg w 1 (n + 1))
        _ = Real.exp ((N : ℝ) * (T - t)) * (Q w 1 (n + 1) * (Real.exp t) ^ (n + 1)) := by ring
    _ = Real.exp ((N : ℝ) * (T - t)) *
          ((∑ n ∈ Finset.range N, Q w 1 (n + 1) * (Real.exp t) ^ (n + 1)) /
            genFun w (Real.exp T)) := by
      rw [← Finset.mul_sum, mul_div_assoc]
    _ ≤ Real.exp ((N : ℝ) * (T - t)) * (genFun w (Real.exp t) / genFun w (Real.exp T)) := by
      refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hFT_pos.le)
        (Real.exp_pos _).le
      exact sum_Q_one_mul_pow_le_genFun w (Real.exp_pos t).le hsum_t N

/-- Lower bound $\mathcal{M}(r) \ge (N + 1) (1 - \sum_{n = 1}^N \mu_n(r))$ for $r \in (0, R)$
(`BellPolynomialDraft06.tex:258`). -/
theorem mul_one_sub_sum_pmfMu_le_meanM {w : ℕ → ℕ} (hw : IsCombinatorialSeq w) (N : ℕ)
    {r : ℝ} (hr0 : 0 < r) (hrR : ENNReal.ofReal r < convRadius w) :
    ((N + 1 : ℕ) : ℝ) * (1 - ∑ n ∈ Finset.range N, pmfMu w r (n + 1)) ≤ meanM w r := by
  have hsum_mu := summable_pmfMu hw hr0 hrR
  have hsum_M := summable_mul_pmfMu w hr0.le hrR
  have htail_mu :
      1 - ∑ n ∈ Finset.range N, pmfMu w r (n + 1) = ∑' n : ℕ, pmfMu w r (n + N + 1) := by
    have hsplit := hsum_mu.sum_add_tsum_nat_add N
    rw [tsum_pmfMu hw hr0 hrR] at hsplit
    have hcongr : (∑' n : ℕ, pmfMu w r (n + N + 1)) = ∑' n : ℕ, pmfMu w r (n + N + 1) := rfl
    linarith
  have hsplit_M := hsum_M.sum_add_tsum_nat_add N
  rw [meanM_def, ← hsplit_M, htail_mu, ← tsum_mul_left]
  have hnonneg_head : 0 ≤ ∑ i ∈ Finset.range N, ((i + 1 : ℕ) : ℝ) * pmfMu w r (i + 1) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (pmfMu_nonneg w hr0.le (i + 1))
  have hle_tail :
      (∑' n : ℕ, ((N + 1 : ℕ) : ℝ) * pmfMu w r (n + N + 1)) ≤
        ∑' n : ℕ, ((n + N + 1 : ℕ) : ℝ) * pmfMu w r (n + N + 1) := by
    refine Summable.tsum_le_tsum (fun n ↦ ?_)
      ((hsum_mu.comp_injective (add_left_injective N)).mul_left ((N + 1 : ℕ) : ℝ))
      (hsum_M.comp_injective (add_left_injective N))
    have hn : ((N + 1 : ℕ) : ℝ) ≤ ((n + N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    exact mul_le_mul_of_nonneg_right hn (pmfMu_nonneg w hr0.le (n + N + 1))
  linarith

/-- **Lemma 3.1 (`BellPolynomialDraft06.tex:241-259`)**:
If $R = \infty$, then $\lim_{r \to \infty} \mathcal{M}(r) = \infty$. -/
theorem tendsto_meanM_atTop_of_convRadius_eq_top {w : ℕ → ℕ} (hw : IsCombinatorialSeq w)
    (hR : convRadius w = ⊤) :
    Tendsto (meanM w) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  obtain ⟨N, hNb⟩ := exists_nat_gt (max b 0)
  have hN_pos : 0 < ((N + 1 : ℕ) : ℝ) := by positivity
  have hQ_pos : 0 < Q w 1 (N + 1) := Q_pos hw le_rfl (Nat.succ_pos N)
  have hrR : ∀ r : ℝ, ENNReal.ofReal r < convRadius w := fun r ↦ by
    rw [hR]; exact ENNReal.ofReal_lt_top
  have hF1_pos : 0 < genFun w 1 := genFun_pos hw zero_lt_one (hrR 1)
  set C : ℝ := ((N + 1 : ℕ) : ℝ) * genFun w 1 / Q w 1 (N + 1)
  refine ⟨max 2 C, fun r hr ↦ ?_⟩
  have hr2 : 2 ≤ r := le_trans (le_max_left 2 C) hr
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_two hr2
  have hrC : C ≤ r := le_trans (le_max_right 2 C) hr
  have hT_pos : 0 < Real.log r := Real.log_pos (by linarith)
  have hsum_le :
      (∑ n ∈ Finset.range N, pmfMu w r (n + 1)) ≤ 1 / ((N + 1 : ℕ) : ℝ) := by
    have hcheb := sum_pmfMu_exp_le hw N (t := 0) (T := Real.log r) hT_pos.le (hrR _)
    rw [Real.exp_zero, Real.exp_log hr0, sub_zero] at hcheb
    have hFr_ge : Q w 1 (N + 1) * r ^ (N + 1) ≤ genFun w r :=
      Q_one_mul_pow_le_genFun w hr0.le (summableGenFun_of_lt_convRadius w hr0.le (hrR r)) N
    have hexp_pow : Real.exp ((N : ℝ) * Real.log r) = r ^ N := by
      rw [Real.exp_nat_mul, Real.exp_log hr0]
    rw [hexp_pow] at hcheb
    have hbound :
        r ^ N * (genFun w 1 / genFun w r) ≤ genFun w 1 / (Q w 1 (N + 1) * r) := by
      have h1 :
          r ^ N * (genFun w 1 / genFun w r) ≤
            r ^ N * (genFun w 1 / (Q w 1 (N + 1) * r ^ (N + 1))) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left hF1_pos.le
            (mul_pos hQ_pos (pow_pos hr0 (N + 1))) hFr_ge)
          (pow_nonneg hr0.le N)
      refine h1.trans_eq ?_
      have hr_ne : r ≠ 0 := ne_of_gt hr0
      have hQ_ne : Q w 1 (N + 1) ≠ 0 := ne_of_gt hQ_pos
      rw [pow_succ]
      field_simp [hr_ne, hQ_ne]
    refine (hcheb.trans hbound).trans ?_
    rw [div_le_div_iff₀ (mul_pos hQ_pos hr0) hN_pos, one_mul]
    have hC_le : ((N + 1 : ℕ) : ℝ) * genFun w 1 ≤ r * Q w 1 (N + 1) :=
      (div_le_iff₀ hQ_pos).1 hrC
    linarith
  have hM_ge := mul_one_sub_sum_pmfMu_le_meanM hw N hr0 (hrR r)
  have hM_ge' : (N : ℝ) ≤ meanM w r := by
    have h1 :
        (N : ℝ) = ((N + 1 : ℕ) : ℝ) * (1 - 1 / ((N + 1 : ℕ) : ℝ)) := by
      have hN_ne : ((N + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hN_pos
      push_cast
      field_simp [hN_ne]
      ring
    have h2 :
        ((N + 1 : ℕ) : ℝ) * (1 - 1 / ((N + 1 : ℕ) : ℝ)) ≤
          ((N + 1 : ℕ) : ℝ) * (1 - ∑ n ∈ Finset.range N, pmfMu w r (n + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) hN_pos.le
    linarith
  have hb_lt_N : b < (N : ℝ) := lt_of_le_of_lt (le_max_left b 0) hNb
  linarith

/-- Finite-radius counterpart of Lemma 3.1 (`BellPolynomialDraft06.tex:260-262`):
if $R < \infty$ and $\lim_{r \to R^-} F(r) = \infty$, then
$\lim_{r \to R^-} \mathcal{M}(r) = \infty$. -/
theorem tendsto_meanM_atTop_of_tendsto_genFun_atTop {w : ℕ → ℕ} (hw : IsCombinatorialSeq w)
    {R₀ : ℝ} (hR₀ : 0 < R₀) (hR : convRadius w = ENNReal.ofReal R₀)
    (hF : Tendsto (genFun w) (𝓝[<] R₀) atTop) :
    Tendsto (meanM w) (𝓝[<] R₀) atTop := by
  rw [Filter.tendsto_atTop]
  intro b
  obtain ⟨N, hNb⟩ := exists_nat_gt (max b 0)
  have hN_pos : 0 < ((N + 1 : ℕ) : ℝ) := by positivity
  set r₀ : ℝ := R₀ / 2
  have hr₀_pos : 0 < r₀ := half_pos hR₀
  have hr₀_lt : r₀ < R₀ := half_lt_self hR₀
  set S₀ : ℝ := ∑ n ∈ Finset.range N, Q w 1 (n + 1) * R₀ ^ (n + 1)
  have hF_large : ∀ᶠ r in 𝓝[<] R₀, ((N + 1 : ℕ) : ℝ) * S₀ ≤ genFun w r :=
    hF.eventually_ge_atTop (((N + 1 : ℕ) : ℝ) * S₀)
  have hr_window : ∀ᶠ r in 𝓝[<] R₀, r₀ < r ∧ r < R₀ :=
    (eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds hr₀_lt)).and self_mem_nhdsWithin
  refine (hF_large.and hr_window).mono fun r ⟨hFr, hr_gt, hr_lt⟩ ↦ ?_
  have hr0 : 0 < r := lt_trans hr₀_pos hr_gt
  have hrR : ENNReal.ofReal r < convRadius w := by
    rw [hR]
    exact (ENNReal.ofReal_lt_ofReal_iff hR₀).2 hr_lt
  have hFr_pos : 0 < genFun w r := genFun_pos hw hr0 hrR
  have hsum_le :
      (∑ n ∈ Finset.range N, pmfMu w r (n + 1)) ≤ 1 / ((N + 1 : ℕ) : ℝ) := by
    have hnum_le :
        (∑ n ∈ Finset.range N, Q w 1 (n + 1) * r ^ (n + 1)) ≤ S₀ :=
      Finset.sum_le_sum fun n _ ↦
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0.le hr_lt.le (n + 1))
          (Q_nonneg w 1 (n + 1))
    calc
      (∑ n ∈ Finset.range N, pmfMu w r (n + 1))
          = (∑ n ∈ Finset.range N, Q w 1 (n + 1) * r ^ (n + 1)) / genFun w r := by
        simp only [pmfMu_succ, div_eq_mul_inv, ← Finset.sum_mul]
      _ ≤ S₀ / genFun w r := div_le_div_of_nonneg_right hnum_le hFr_pos.le
      _ ≤ 1 / ((N + 1 : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ hFr_pos hN_pos, one_mul, mul_comm]
        exact hFr
  have hM_ge := mul_one_sub_sum_pmfMu_le_meanM hw N hr0 hrR
  have h1 :
      (N : ℝ) = ((N + 1 : ℕ) : ℝ) * (1 - 1 / ((N + 1 : ℕ) : ℝ)) := by
    have hN_ne : ((N + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hN_pos
    push_cast
    field_simp [hN_ne]
    ring
  have h2 :
      ((N + 1 : ℕ) : ℝ) * (1 - 1 / ((N + 1 : ℕ) : ℝ)) ≤
        ((N + 1 : ℕ) : ℝ) * (1 - ∑ n ∈ Finset.range N, pmfMu w r (n + 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) hN_pos.le
  have hb_lt_N : b < (N : ℝ) := lt_of_le_of_lt (le_max_left b 0) hNb
  linarith

end Papers.arxiv_2609_06281
