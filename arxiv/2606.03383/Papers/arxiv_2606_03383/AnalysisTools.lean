module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Kaiser, Tobias Sutter, "A Recursive
   Domain- and Objective-Adaptive Frank-Wolfe Algorithm", arXiv:2606.03383 (v2),
   https://arxiv.org/abs/2606.03383. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_03383.Assumptions
public import Papers.arxiv_2606_03383.MeasurableSelection
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Analytical Preliminaries, Generalized Balls, and Wills' Theorem (Sections 3.2, 3.4 & B.2)

Formalizes `PRO:generalInductionBound` (recursive step-size bound), `LEM:convexDistance`
(convexity of point-to-set distance), `LEM:generalizedBall` (common sublevel sets and
measurability), Wills' boundary Hausdorff-distance theorem (`[Theorem 20]{wills2007hausdorff}`),
and `REM:exampleSublevelSetAndDistanceBound` from Kaiser–Sutter (`arXiv:2606.03383`).
-/

public section

noncomputable section

namespace Papers.arxiv_2606_03383

open MeasureTheory Set TopologicalSpace Filter
open scoped Topology Pointwise RealInnerProductSpace ENNReal

section GeneralInductionBound

/-- `EQ:induction2`: key step-size inequality
$\lambda_n^r (1 - \tfrac{1}{2}\lambda_n) \le \lambda_{n+1}^r$ for all $n \in \mathbb{N}_0$ and
$r \in [0, 1]$. -/
theorem fwStepSize_rpow_mul_le (n : ℕ) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    (fwStepSize n) ^ r * (1 - (1 / 2 : ℝ) * fwStepSize n) ≤ (fwStepSize (n + 1)) ^ r := by
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hn3 : (0 : ℝ) < (n : ℝ) + 3 := by positivity
  have hhalf : 1 - (1 / 2 : ℝ) * fwStepSize n = ((n : ℝ) + 1) / ((n : ℝ) + 2) := by
    rw [fwStepSize_eq]; field_simp; ring
  have hfrac : ((n : ℝ) + 1) / ((n : ℝ) + 2) ≤ ((n : ℝ) + 2) / ((n : ℝ) + 3) :=
    (div_le_div_iff₀ hn2 hn3).mpr (by nlinarith)
  have hrpow : ((n : ℝ) + 2) / ((n : ℝ) + 3) ≤ (((n : ℝ) + 2) / ((n : ℝ) + 3)) ^ r := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (div_pos hn2 hn3)
      ((div_le_one hn3).mpr (by linarith)) hr.2
  have hstep : (fwStepSize n) ^ r * (((n : ℝ) + 2) / ((n : ℝ) + 3)) ^ r =
      (fwStepSize (n + 1)) ^ r := by
    rw [← Real.mul_rpow (fwStepSize_pos n).le (div_pos hn2 hn3).le]
    congr 1; rw [fwStepSize_eq, fwStepSize_eq]; push_cast; field_simp; ring
  rw [hhalf, ← hstep]
  exact mul_le_mul_of_nonneg_left (hfrac.trans hrpow) (Real.rpow_nonneg (fwStepSize_pos n).le r)

/-- Shared induction engine for `PRO:generalInductionBound`: if $0 \le A_1$, $2 A_1 \le B$, the
bound holds at $m_0$, and the linear-step recurrence holds for all $n \ge m_0$, then
$T_n \le B \lambda_n^r + A_2$ for all $n \ge m_0$. -/
theorem generalInductionBound_of_base {T : ℕ → ℝ} {r A₁ A₂ B : ℝ} {m₀ : ℕ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hA₁ : 0 ≤ A₁) (hB : 2 * A₁ ≤ B)
    (hbase : T m₀ ≤ B * (fwStepSize m₀) ^ r + A₂)
    (hrec : ∀ n, m₀ ≤ n →
      T (n + 1) ≤ (1 - fwStepSize n) * T n + A₁ * (fwStepSize n) ^ (1 + r) + A₂ * fwStepSize n) :
    ∀ n, m₀ ≤ n → T n ≤ B * (fwStepSize n) ^ r + A₂ := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact hbase
  | succ k hk ih =>
    have h1ml : 0 ≤ 1 - fwStepSize k := sub_nonneg.mpr (fwStepSize_le_one k)
    have hB0 : 0 ≤ B := by linarith
    have hrpow_add : (fwStepSize k) ^ (1 + r) = fwStepSize k * (fwStepSize k) ^ r := by
      rw [Real.rpow_add (fwStepSize_pos k), Real.rpow_one]
    have hnonneg : 0 ≤ fwStepSize k * (fwStepSize k) ^ r := by
      exact mul_nonneg (fwStepSize_pos k).le (Real.rpow_nonneg (fwStepSize_pos k).le r)
    have hmul_le : A₁ * (fwStepSize k) ^ (1 + r) ≤
        B * (fwStepSize k) ^ r * ((1 / 2 : ℝ) * fwStepSize k) := by
      rw [hrpow_add]; nlinarith
    calc T (k + 1)
        ≤ (1 - fwStepSize k) * T k + A₁ * (fwStepSize k) ^ (1 + r) + A₂ * fwStepSize k :=
          hrec k hk
      _ ≤ (1 - fwStepSize k) * (B * (fwStepSize k) ^ r + A₂) +
            B * (fwStepSize k) ^ r * ((1 / 2 : ℝ) * fwStepSize k) + A₂ * fwStepSize k := by
          linarith [mul_le_mul_of_nonneg_left ih h1ml]
      _ = B * ((fwStepSize k) ^ r * (1 - (1 / 2 : ℝ) * fwStepSize k)) + A₂ := by ring
      _ ≤ B * (fwStepSize (k + 1)) ^ r + A₂ := by
          linarith [mul_le_mul_of_nonneg_left (fwStepSize_rpow_mul_le k hr) hB0]

private lemma fwStepSize_le_rpow (n : ℕ) {r : ℝ} (hr : r ≤ 1) :
    fwStepSize n ≤ (fwStepSize n) ^ r := by
  simpa [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_ge (fwStepSize_pos n) (fwStepSize_le_one n) hr

/-- `PRO:generalInductionBound` (general $m \in \mathbb{N}_0$, covering all $n \ge m + 1$):
allows $A_1, A_2 \ge 0$ (strictly generalizing $A_1, A_2 > 0$). -/
theorem generalInductionBound {T : ℕ → ℝ} {r A₁ A₂ : ℝ} {m : ℕ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (hrec : ∀ n, m ≤ n →
      T (n + 1) ≤ (1 - fwStepSize n) * T n + A₁ * (fwStepSize n) ^ (1 + r) + A₂ * fwStepSize n) :
    ∀ n, m + 1 ≤ n → T n ≤ ((m : ℝ) + 3) * max |T m| A₁ * (fwStepSize n) ^ r + A₂ := by
  let B : ℝ := ((m : ℝ) + 3) * max |T m| A₁
  have hM0 : 0 ≤ max |T m| A₁ := le_trans hA₁ (le_max_right _ _)
  have hB : 2 * A₁ ≤ B := by
    have hm3 : (2 : ℝ) ≤ (m : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have : A₁ ≤ max |T m| A₁ := le_max_right _ _
    dsimp only [B]; nlinarith
  have hbase : T (m + 1) ≤ B * (fwStepSize (m + 1)) ^ r + A₂ := by
    have hlm_le := fwStepSize_le_one m
    have h1ml : 0 ≤ 1 - fwStepSize m := sub_nonneg.mpr hlm_le
    have hterm1 : (1 - fwStepSize m) * T m ≤ max |T m| A₁ := by
      have h1 := mul_le_mul_of_nonneg_left (le_abs_self (T m)) h1ml
      have h2 := mul_le_mul_of_nonneg_right (by linarith [fwStepSize_pos m] : 1 - fwStepSize m ≤ 1)
        (abs_nonneg (T m))
      linarith [le_max_left |T m| A₁]
    have hterm2 : A₁ * (fwStepSize m) ^ (1 + r) ≤ max |T m| A₁ :=
      (mul_le_of_le_one_right hA₁
        (Real.rpow_le_one (fwStepSize_pos m).le hlm_le (by linarith [hr.1]))).trans
        (le_max_right _ _)
    have hterm3 : A₂ * fwStepSize m ≤ A₂ := mul_le_of_le_one_right hA₂ hlm_le
    have hm3_mul : (2 : ℝ) ≤ ((m : ℝ) + 3) * (fwStepSize (m + 1)) ^ r := by
      have heq : ((m : ℝ) + 3) * fwStepSize (m + 1) = 2 := by
        rw [fwStepSize_eq]; push_cast; field_simp; ring
      rw [← heq]
      exact mul_le_mul_of_nonneg_left (fwStepSize_le_rpow (m + 1) hr.2) (by positivity)
    have hmul := mul_le_mul_of_nonneg_right hm3_mul hM0
    dsimp only [B]; linarith [hrec m le_rfl]
  exact generalInductionBound_of_base hr hA₁ hB hbase (fun n hn ↦ hrec n (Nat.le_of_succ_le hn))

/-- Extension of `generalInductionBound` to all $n \ge m$ (including the initial index $n = m$). -/
theorem generalInductionBound_ge {T : ℕ → ℝ} {r A₁ A₂ : ℝ} {m : ℕ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (hrec : ∀ n, m ≤ n →
      T (n + 1) ≤ (1 - fwStepSize n) * T n + A₁ * (fwStepSize n) ^ (1 + r) + A₂ * fwStepSize n) :
    ∀ n, m ≤ n → T n ≤ ((m : ℝ) + 3) * max |T m| A₁ * (fwStepSize n) ^ r + A₂ := by
  intro n hn
  rcases eq_or_lt_of_le hn with rfl | hlt
  · have hM0 : 0 ≤ max |T m| A₁ := le_trans hA₁ (le_max_right _ _)
    have hcoeff : (1 : ℝ) ≤ ((m : ℝ) + 3) * (fwStepSize m) ^ r := by
      have h1 : (1 : ℝ) ≤ ((m : ℝ) + 3) * fwStepSize m := by
        rw [fwStepSize_eq, mul_div_assoc', one_le_div (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) m]
      exact h1.trans (mul_le_mul_of_nonneg_left (fwStepSize_le_rpow m hr.2) (by positivity))
    have hTm : T m ≤ max |T m| A₁ := (le_abs_self _).trans (le_max_left _ _)
    nlinarith
  · exact generalInductionBound hr hA₁ hA₂ hrec n hlt

/-- `PRO:generalInductionBound` ($m = 0$ special case): if the recurrence holds for all
$n \in \mathbb{N}_0$, then $T_n \le 2 A_1 \lambda_n^r + A_2$ for all $n \ge 1$. -/
theorem generalInductionBound_zero {T : ℕ → ℝ} {r A₁ A₂ : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hA₁ : 0 ≤ A₁)
    (hrec : ∀ n : ℕ,
      T (n + 1) ≤ (1 - fwStepSize n) * T n + A₁ * (fwStepSize n) ^ (1 + r) + A₂ * fwStepSize n) :
    ∀ n, 1 ≤ n → T n ≤ 2 * A₁ * (fwStepSize n) ^ r + A₂ := by
  have hbase : T 1 ≤ 2 * A₁ * (fwStepSize 1) ^ r + A₂ := by
    have h0 := hrec 0
    rw [fwStepSize_zero, sub_self, zero_mul, zero_add, Real.one_rpow, mul_one, mul_one] at h0
    have hl1_eq : fwStepSize 1 = 2 / 3 := by rw [fwStepSize_eq]; norm_num
    nlinarith [fwStepSize_le_rpow 1 hr.2]
  exact generalInductionBound_of_base hr hA₁ le_rfl hbase (fun n _ ↦ hrec n)

/-- Shifted $m = 1$ corollary of `generalInductionBound_ge` for recurrences holding for all
$n \ge 1$ (used when Assumption 4 starts at $n = 1$). -/
theorem generalInductionBound_one {T : ℕ → ℝ} {r A₁ A₂ : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (hrec : ∀ n, 1 ≤ n →
      T (n + 1) ≤ (1 - fwStepSize n) * T n + A₁ * (fwStepSize n) ^ (1 + r) + A₂ * fwStepSize n) :
    ∀ n, 1 ≤ n → T n ≤ 4 * max |T 1| A₁ * (fwStepSize n) ^ r + A₂ := by
  intro n hn
  have h := generalInductionBound_ge (m := 1) hr hA₁ hA₂ hrec n hn
  have h4 : ((1 : ℕ) : ℝ) + 3 = 4 := by norm_num
  rwa [h4] at h

/-- For every $r > 0$, $\lambda_n^r \to 0$ as $n \to \infty$. -/
theorem tendsto_fwStepSize_rpow_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ (fwStepSize n) ^ r) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ fwStepSize n) atTop (𝓝 0) := by
    have hden : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hinv : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) + 2)⁻¹) atTop (𝓝 (2 * 0)) :=
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hden)
    simpa [fwStepSize_eq, div_eq_mul_inv] using hinv
  have hcomp : Tendsto (fun n : ℕ ↦ (fwStepSize n) ^ r) atTop (𝓝 ((0 : ℝ) ^ r)) :=
    ((Real.continuous_rpow_const hr.le).tendsto 0).comp hlim
  rwa [Real.zero_rpow hr.ne'] at hcomp

/-- Asymptotic tail corollary of `generalInductionBound`: under the recurrence for $n \ge m$ with
$r \in (0, 1]$, $T_n \le A_2 + \varepsilon$ eventually for every $\varepsilon > 0$. -/
theorem generalInductionBound_eventually_le {T : ℕ → ℝ} {r A₁ A₂ : ℝ} {m : ℕ}
    (hr : r ∈ Set.Ioc (0 : ℝ) 1) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (hrec : ∀ n, m ≤ n →
      T (n + 1) ≤ (1 - fwStepSize n) * T n + A₁ * (fwStepSize n) ^ (1 + r) + A₂ * fwStepSize n)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, T n ≤ A₂ + ε := by
  have hbd := generalInductionBound ⟨hr.1.le, hr.2⟩ hA₁ hA₂ hrec
  let B : ℝ := ((m : ℝ) + 3) * max |T m| A₁
  have hlim : Tendsto (fun n : ℕ ↦ B * (fwStepSize n) ^ r + A₂) atTop (𝓝 (B * 0 + A₂)) :=
    (tendsto_const_nhds.mul (tendsto_fwStepSize_rpow_zero hr.1)).add tendsto_const_nhds
  rw [mul_zero, zero_add] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds (by linarith : A₂ < A₂ + ε)),
    eventually_ge_atTop (m + 1)] with n hn hnm
  exact (hbd n hnm).trans hn.le

end GeneralInductionBound

section ConvexDistance

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- `LEM:convexDistance`: for any convex set $K \subseteq H$ and compact convex body
$D \in \mathscr{D}$, the point-to-set distance $x \mapsto h(x, D)$ is convex on $K$. -/
theorem convexOn_infDist_convexBody {K : Set H} (hK : Convex ℝ K) (D : ConvexBody H) :
    ConvexOn ℝ K (fun x ↦ Metric.infDist x (D : Set H)) := by
  refine ⟨hK, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  obtain ⟨y₁, hy₁, hxy₁⟩ := D.isCompact.exists_infDist_eq_dist D.nonempty x₁
  obtain ⟨y₂, hy₂, hxy₂⟩ := D.isCompact.exists_infDist_eq_dist D.nonempty x₂
  calc Metric.infDist (a • x₁ + b • x₂) (D : Set H)
      ≤ dist (a • x₁ + b • x₂) (a • y₁ + b • y₂) :=
        Metric.infDist_le_dist_of_mem (D.convex hy₁ hy₂ ha hb hab)
    _ = ‖a • (x₁ - y₁) + b • (x₂ - y₂)‖ := by rw [dist_eq_norm]; congr 1; module
    _ ≤ ‖a • (x₁ - y₁)‖ + ‖b • (x₂ - y₂)‖ := norm_add_le _ _
    _ = a • Metric.infDist x₁ (D : Set H) + b • Metric.infDist x₂ (D : Set H) := by
        simp [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, ← dist_eq_norm,
          hxy₁, hxy₂]

/-- Pointwise convex-combination inequality for distance to a convex body $D$. -/
theorem infDist_convex_comb_le (D : ConvexBody H) (x s : H) {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    Metric.infDist ((1 - l) • x + l • s) (D : Set H) ≤
      (1 - l) * Metric.infDist x (D : Set H) + l * Metric.infDist s (D : Set H) := by
  simpa [smul_eq_mul] using
    (convexOn_infDist_convexBody convex_univ D).2 (mem_univ x) (mem_univ s)
      (sub_nonneg.mpr hl1) hl0 (sub_add_cancel 1 l)

/-- One-step Frank-Wolfe distance recursion: if $s \in D'$ and $\lambda \in [0, 1]$, then
$h((1 - \lambda)x + \lambda s, D) \le (1 - \lambda) h(x, D) + \lambda d_H(D', D)$. -/
theorem infDist_step_le_hausdorffDist (D D' : ConvexBody H) (x : H) {s : H} (hs : s ∈ D')
    {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    Metric.infDist ((1 - l) • x + l • s) (D : Set H) ≤
      (1 - l) * Metric.infDist x (D : Set H) + l * dist D' D := by
  have hed : Metric.hausdorffEDist (D' : Set H) (D : Set H) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded D'.nonempty D.nonempty
      D'.isCompact.isBounded D.isCompact.isBounded
  have hsD : Metric.infDist s (D : Set H) ≤ dist D' D := by
    rw [← hausdorffDist_convexBody_eq_dist]
    exact Metric.infDist_le_hausdorffDist_of_mem hs hed
  exact (infDist_convex_comb_le D x s hl0 hl1).trans (by gcongr)

/-- Increment form of `infDist_step_le_hausdorffDist` for $x + \lambda (s - x)$. -/
theorem infDist_add_smul_sub_le_hausdorffDist (D D' : ConvexBody H) (x : H) {s : H} (hs : s ∈ D')
    {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    Metric.infDist (x + l • (s - x)) (D : Set H) ≤
      (1 - l) * Metric.infDist x (D : Set H) + l * dist D' D := by
  rw [show x + l • (s - x) = (1 - l) • x + l • s by module]
  exact infDist_step_le_hausdorffDist D D' x hs hl0 hl1

end ConvexDistance

section GeneralizedBall

/-- Common sublevel set $\mathbb{S}(y, \rho) = \{x \in A \mid \forall i,\ g_i(y, x) \le \rho\}$
from Section 3.4 of Kaiser–Sutter (`arXiv:2606.03383`). -/
def commonSublevelSet {H : Type*} {k : ℕ} (A : Set H) (g : Fin k → H → H → ℝ) (y : H) (ρ : ℝ) :
    Set H :=
  {x ∈ A | ∀ i : Fin k, g i y x ≤ ρ}

/-- Unfolding lemma for `commonSublevelSet`. -/
theorem commonSublevelSet_def {H : Type*} {k : ℕ} (A : Set H) (g : Fin k → H → H → ℝ) (y : H)
    (ρ : ℝ) :
    commonSublevelSet A g y ρ = {x ∈ A | ∀ i : Fin k, g i y x ≤ ρ} := by rfl

/-- Membership characterization for `commonSublevelSet`. -/
@[simp]
theorem mem_commonSublevelSet_iff {H : Type*} {k : ℕ} {A : Set H} {g : Fin k → H → H → ℝ} {y : H}
    {ρ : ℝ} {x : H} :
    x ∈ commonSublevelSet A g y ρ ↔ x ∈ A ∧ ∀ i : Fin k, g i y x ≤ ρ := by rfl

/-- `LEM:generalizedBall` (nonemptiness): if $y \in A$, $\rho \ge 0$, and $g_i(y, y) \le 0$ for all
$i$, then $\mathbb{S}(y, \rho)$ is nonempty. -/
theorem nonempty_commonSublevelSet {H : Type*} {k : ℕ} {A : Set H} {g : Fin k → H → H → ℝ} {y : H}
    {ρ : ℝ} (hy : y ∈ A) (hρ : 0 ≤ ρ) (hdiag : ∀ i : Fin k, g i y y ≤ 0) :
    (commonSublevelSet A g y ρ).Nonempty :=
  ⟨y, hy, fun i ↦ (hdiag i).trans hρ⟩

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

omit [NormedSpace ℝ H] in
/-- Coercivity bridge: `Tendsto f (cocompact H ⊓ 𝓟 A) atTop` implies norm-growth coercivity
`∀ M, ∃ R, ∀ x ∈ A, R < ‖x‖ → M < f x` in any `ProperSpace H`. -/
theorem coercive_of_tendsto_cocompact [ProperSpace H] {A : Set H} {f : H → ℝ}
    (hf : Tendsto f (cocompact H ⊓ 𝓟 A) atTop) :
    ∀ M : ℝ, ∃ R : ℝ, ∀ x ∈ A, R < ‖x‖ → M < f x := by
  intro M
  have hmem : f ⁻¹' Set.Ioi M ∈ Bornology.cobounded H ⊓ 𝓟 A := by
    rw [Metric.cobounded_eq_cocompact]; exact hf (Ioi_mem_atTop M)
  obtain ⟨S, hS, T, hT, hST⟩ := Filter.mem_inf_iff.mp hmem
  obtain ⟨R, -, hRS⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : H)).mem_iff.mp hS
  refine ⟨R, fun x hxA hxR ↦ ?_⟩
  have hx : x ∈ S ∩ T :=
    ⟨hRS (by simpa [Metric.mem_closedBall, dist_zero_right] using hxR),
      Filter.mem_principal.mp hT hxA⟩
  rw [← hST] at hx
  exact hx

/-- `LEM:generalizedBall` (convexity): if $A$ is convex and each $x \mapsto g_i(y, x)$ is convex on
$A$, then $\mathbb{S}(y, \rho)$ is convex. -/
theorem convex_commonSublevelSet {k : ℕ} {A : Set H} {g : Fin k → H → H → ℝ} {y : H} {ρ : ℝ}
    (hA : Convex ℝ A) (hconv : ∀ i : Fin k, ConvexOn ℝ A (g i y)) :
    Convex ℝ (commonSublevelSet A g y ρ) := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  refine ⟨hA hx₁.1 hx₂.1 ha hb hab, fun i ↦ ?_⟩
  calc g i y (a • x₁ + b • x₂)
      ≤ a * g i y x₁ + b * g i y x₂ := by
        simpa [smul_eq_mul] using (hconv i).2 hx₁.1 hx₂.1 ha hb hab
    _ ≤ a * ρ + b * ρ :=
        add_le_add (mul_le_mul_of_nonneg_left (hx₁.2 i) ha) (mul_le_mul_of_nonneg_left (hx₂.2 i) hb)
    _ = ρ := by linear_combination ρ * hab

omit [NormedSpace ℝ H] in
/-- `LEM:generalizedBall` (closedness): if $A$ is closed and each $x \mapsto g_i(y, x)$ is
continuous on $A$, then $\mathbb{S}(y, \rho)$ is closed. -/
theorem isClosed_commonSublevelSet {k : ℕ} {A : Set H} {g : Fin k → H → H → ℝ} {y : H} {ρ : ℝ}
    (hA : IsClosed A) (hcont : ∀ i : Fin k, ContinuousOn (g i y) A) :
    IsClosed (commonSublevelSet A g y ρ) := by
  have heq : commonSublevelSet A g y ρ = A ∩ ⋂ i : Fin k, (A ∩ (g i y) ⁻¹' Set.Iic ρ) := by
    ext x; simp only [mem_commonSublevelSet_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_preimage, Set.mem_Iic]
    exact ⟨fun ⟨hxA, h⟩ ↦ ⟨hxA, fun i ↦ ⟨hxA, h i⟩⟩, fun ⟨hxA, h⟩ ↦ ⟨hxA, fun i ↦ (h i).2⟩⟩
  rw [heq]
  exact hA.inter (isClosed_iInter fun i ↦ (hcont i).preimage_isClosed_of_isClosed hA isClosed_Iic)

/-- `LEM:generalizedBall` (compactness): in a finite-dimensional real normed space, coercivity of
$g_0(y, \cdot)$ on $A$ makes $\mathbb{S}(y, \rho)$ compact. -/
theorem isCompact_commonSublevelSet [FiniteDimensional ℝ H] {k : ℕ} [NeZero k]
    {A : Set H} {g : Fin k → H → H → ℝ} {y : H} {ρ : ℝ}
    (hA : IsClosed A) (hcont : ∀ i : Fin k, ContinuousOn (g i y) A)
    (hcoerc : ∀ M : ℝ, ∃ R : ℝ, ∀ x ∈ A, R < ‖x‖ → M < g 0 y x) :
    IsCompact (commonSublevelSet A g y ρ) := by
  obtain ⟨R, hR⟩ := hcoerc ρ
  refine (isCompact_closedBall (0 : H) R).of_isClosed_subset
    (isClosed_commonSublevelSet hA hcont) fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt; push Not at hlt; linarith [hR x hx.1 hlt, hx.2 0]

/-- `LEM:generalizedBall` (part 1): packages the common sublevel set $\mathbb{S}(y, \rho)$ as a
`ConvexBody H`. -/
def commonSublevelBody [FiniteDimensional ℝ H] {k : ℕ} [NeZero k]
    {A : Set H} {g : Fin k → H → H → ℝ} {y : H} {ρ : ℝ}
    (hA_cl : IsClosed A) (hA_conv : Convex ℝ A) (hy : y ∈ A) (hρ : 0 ≤ ρ)
    (hdiag : ∀ i : Fin k, g i y y ≤ 0)
    (hconv : ∀ i : Fin k, ConvexOn ℝ A (g i y))
    (hcont : ∀ i : Fin k, ContinuousOn (g i y) A)
    (hcoerc : ∀ M : ℝ, ∃ R : ℝ, ∀ x ∈ A, R < ‖x‖ → M < g 0 y x) : ConvexBody H where
  carrier := commonSublevelSet A g y ρ
  convex' := convex_commonSublevelSet hA_conv hconv
  isCompact' := isCompact_commonSublevelSet hA_cl hcont hcoerc
  nonempty' := nonempty_commonSublevelSet hy hρ hdiag

/-- Carrier of `commonSublevelBody`. -/
@[simp]
theorem coe_commonSublevelBody [FiniteDimensional ℝ H] {k : ℕ} [NeZero k]
    {A : Set H} {g : Fin k → H → H → ℝ} {y : H} {ρ : ℝ}
    (hA_cl : IsClosed A) (hA_conv : Convex ℝ A) (hy : y ∈ A) (hρ : 0 ≤ ρ)
    (hdiag : ∀ i : Fin k, g i y y ≤ 0)
    (hconv : ∀ i : Fin k, ConvexOn ℝ A (g i y))
    (hcont : ∀ i : Fin k, ContinuousOn (g i y) A)
    (hcoerc : ∀ M : ℝ, ∃ R : ℝ, ∀ x ∈ A, R < ‖x‖ → M < g 0 y x) :
    ((commonSublevelBody hA_cl hA_conv hy hρ hdiag hconv hcont hcoerc : ConvexBody H) : Set H) =
      commonSublevelSet A g y ρ := by rfl

private lemma isWeaklyMeasurable_image_subtypeVal {Ω X : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] {A : Set X} {ψ : Ω → Set A} (hψ : IsWeaklyMeasurable ψ) :
    IsWeaklyMeasurable (fun ω ↦ Subtype.val '' ψ ω) := by
  rw [isWeaklyMeasurable_iff]
  intro U hU
  have heq : lowerInverse (fun ω ↦ Subtype.val '' ψ ω) U =
      lowerInverse ψ (Subtype.val ⁻¹' U) := by
    ext ω; simp only [mem_lowerInverse_iff, Set.Nonempty, Set.mem_inter_iff, Set.mem_image,
      Set.mem_preimage]
    exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, haU⟩ ↦ ⟨a, ha, haU⟩, fun ⟨a, ha, haU⟩ ↦ ⟨a.1, ⟨a, ha, rfl⟩, haU⟩⟩
  rw [heq]; exact (isWeaklyMeasurable_iff.mp hψ) _ (hU.preimage continuous_subtype_val)

/-- `LEM:generalizedBall` (part 2, general closed convex $A \subseteq H$, valid for all
$\rho(\omega) \ge 0$ including $\rho(\omega) = 0$): the random common sublevel body
$\omega \mapsto \mathbb{S}(\mathbf{Y}(\omega), \mathbf{P}(\omega)) \in \mathscr{D}$ is Borel
measurable. -/
theorem measurable_commonSublevelBody {Ω : Type*} [MeasurableSpace Ω]
    [FiniteDimensional ℝ H] [MeasurableSpace (ConvexBody H)] [BorelSpace (ConvexBody H)]
    {k : ℕ} [NeZero k] {A : Set H} {g : Fin k → H → H → ℝ} {Y : Ω → H} {ρ : Ω → ℝ}
    (hA_cl : IsClosed A) (hA_conv : Convex ℝ A)
    (hY_mem : ∀ ω, Y ω ∈ A) (hρ_nn : ∀ ω, 0 ≤ ρ ω) (hρ_meas : Measurable ρ)
    (hg_meas : ∀ i : Fin k, ∀ x ∈ A, Measurable (fun ω ↦ g i (Y ω) x))
    (hg_diag : ∀ i : Fin k, ∀ ω, g i (Y ω) (Y ω) ≤ 0)
    (hg_conv : ∀ i : Fin k, ∀ ω, ConvexOn ℝ A (g i (Y ω)))
    (hg_cont : ∀ i : Fin k, ∀ ω, ContinuousOn (g i (Y ω)) A)
    (hg_coerc : ∀ ω, ∀ M : ℝ, ∃ R : ℝ, ∀ x ∈ A, R < ‖x‖ → M < g 0 (Y ω) x) :
    Measurable (fun ω ↦ commonSublevelBody hA_cl hA_conv (hY_mem ω) (hρ_nn ω)
      (fun i ↦ hg_diag i ω) (fun i ↦ hg_conv i ω) (fun i ↦ hg_cont i ω) (hg_coerc ω)) := by
  rw [measurable_convexBody_iff_isClosedMeasurable]
  let φ : Fin k → ℕ → Ω → Set H := fun i m ω ↦
    {x ∈ A | g i (Y ω) x < ρ ω + ((m : ℝ) + 1)⁻¹}
  have hφ_weak : ∀ i m, IsWeaklyMeasurable (φ i m) := fun i m ↦ by
    let f : Ω → A → ℝ := fun ω x ↦ g i (Y ω) x.1 - (ρ ω + ((m : ℝ) + 1)⁻¹)
    have hf_car : IsCaratheodory f := isCaratheodory_iff.mpr
      ⟨fun x ↦ (hg_meas i x.1 x.2).sub (hρ_meas.add measurable_const),
        fun ω ↦ ((hg_cont i ω).domRestrict).sub continuous_const⟩
    have hval : φ i m = fun ω ↦ Subtype.val '' {x : A | f ω x ∈ Set.Iio (0 : ℝ)} := by
      funext ω; ext x
      simp only [φ, f, Set.mem_image, Set.mem_ofPred_eq, Set.mem_Iio, sub_lt_zero, Subtype.exists]
      exact ⟨fun ⟨hxA, hlt⟩ ↦ ⟨x, hxA, hlt, rfl⟩, fun ⟨_, hxA, hlt, rfl⟩ ↦ ⟨hxA, hlt⟩⟩
    rw [hval]
    exact isWeaklyMeasurable_image_subtypeVal
      (isWeaklyMeasurable_preimage_open_of_isCaratheodory hf_car isOpen_Iio)
  have hcl_sub : ∀ i m ω, closure (φ i m ω) ⊆
      {x ∈ A | g i (Y ω) x ≤ ρ ω + ((m : ℝ) + 1)⁻¹} := fun i m ω ↦
    ((hg_cont i ω).preimage_isClosed_of_isClosed hA_cl isClosed_Iic).closure_subset_iff.mpr
      fun _ hx ↦ ⟨hx.1, hx.2.le⟩
  let idx : ℕ → Fin k × ℕ := fun n ↦ (⟨n % k, Nat.mod_lt n (NeZero.pos k)⟩, n / k)
  have hidx_surj : Function.Surjective idx := fun ⟨i, m⟩ ↦ by
    refine ⟨k * m + i.1, Prod.ext ?_ ?_⟩
    · ext; simp [idx, Nat.mod_eq_of_lt i.2]
    · simp only [idx]; rw [Nat.mul_add_div (NeZero.pos k), Nat.div_eq_of_lt i.2, add_zero]
  have hidx0 : idx 0 = (0, 0) := Prod.ext (Fin.ext (Nat.zero_mod k)) (Nat.zero_div k)
  have hEq : (fun ω ↦ ((commonSublevelBody hA_cl hA_conv (hY_mem ω) (hρ_nn ω)
        (fun i ↦ hg_diag i ω) (fun i ↦ hg_conv i ω) (fun i ↦ hg_cont i ω)
        (hg_coerc ω) : ConvexBody H) : Set H)) =
      (fun ω ↦ ⋂ n : ℕ, closure (φ (idx n).1 (idx n).2 ω)) := by
    funext ω; ext x
    simp only [coe_commonSublevelBody, mem_commonSublevelSet_iff, Set.mem_iInter]
    constructor
    · rintro ⟨hxA, hle⟩ n
      refine subset_closure ⟨hxA, by linarith [hle (idx n).1,
        show (0 : ℝ) < (((idx n).2 : ℝ) + 1)⁻¹ by positivity]⟩
    · intro hx
      have hx0 : x ∈ closure (φ 0 0 ω) := by simpa [hidx0] using hx 0
      refine ⟨(hcl_sub 0 0 ω hx0).1, fun i ↦ ?_⟩
      by_contra hgt; push Not at hgt
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
      obtain ⟨n, hn⟩ := hidx_surj (i, m)
      have hxm : x ∈ closure (φ i m ω) := by simpa [hn] using hx n
      rw [one_div] at hm; linarith [(hcl_sub i m ω hxm).2]
  rw [hEq]
  refine isClosedMeasurable_iInter_of_isWeaklyMeasurable_of_isClosed_properSpace
    (fun n ↦ isWeaklyMeasurable_closure_iff.mpr (hφ_weak (idx n).1 (idx n).2))
    (fun _ _ ↦ isClosed_closure) fun ω ↦ ⟨0, ?_⟩
  rw [hidx0]
  obtain ⟨R, hR⟩ := hg_coerc ω (ρ ω + 1)
  refine (isCompact_closedBall (0 : H) R).of_isClosed_subset isClosed_closure fun x hx ↦ ?_
  have hx' := hcl_sub 0 0 ω hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt; push Not at hlt
  have h1 : (((0 : ℕ) : ℝ) + 1)⁻¹ = 1 := by norm_num
  linarith [hR x hx'.1 hlt, hx'.2]

/-- `LEM:generalizedBall` (Carathéodory form on $H$): when $A = H$ and each $g_i : H \times H \to
\mathbb{R}$ is Carathéodory, $\omega \mapsto \mathbb{S}(\mathbf{Y}(\omega), \mathbf{P}(\omega))$ is
Borel measurable. -/
theorem measurable_commonSublevelBody_of_isCaratheodory {Ω : Type*} [MeasurableSpace Ω]
    [FiniteDimensional ℝ H] [MeasurableSpace H]
    [MeasurableSpace (ConvexBody H)] [BorelSpace (ConvexBody H)]
    {k : ℕ} [NeZero k] {g : Fin k → H → H → ℝ} {Y : Ω → H} {ρ : Ω → ℝ}
    (hY : Measurable Y) (hρ_nn : ∀ ω, 0 ≤ ρ ω) (hρ : Measurable ρ)
    (hg_car : ∀ i : Fin k, IsCaratheodory (g i))
    (hg_diag : ∀ i : Fin k, ∀ y : H, g i y y ≤ 0)
    (hg_conv : ∀ i : Fin k, ∀ y : H, ConvexOn ℝ Set.univ (g i y))
    (hg_coerc : ∀ y : H, ∀ M : ℝ, ∃ R : ℝ, ∀ x : H, R < ‖x‖ → M < g 0 y x) :
    Measurable (fun ω ↦ commonSublevelBody isClosed_univ convex_univ (mem_univ (Y ω)) (hρ_nn ω)
      (fun i ↦ hg_diag i (Y ω)) (fun i ↦ hg_conv i (Y ω))
      (fun i ↦ (isCaratheodory_iff.mp (hg_car i)).2 (Y ω) |>.continuousOn)
      (fun M ↦ let ⟨R, hR⟩ := hg_coerc (Y ω) M; ⟨R, fun x _ hx ↦ hR x hx⟩)) :=
  measurable_commonSublevelBody isClosed_univ convex_univ (fun _ ↦ mem_univ _) hρ_nn hρ
    (fun i x _ ↦ ((isCaratheodory_iff.mp (hg_car i)).1 x).comp hY)
    (fun i ω ↦ hg_diag i (Y ω)) (fun i ω ↦ hg_conv i (Y ω))
    (fun i ω ↦ ((isCaratheodory_iff.mp (hg_car i)).2 (Y ω)).continuousOn)
    (fun ω M ↦ let ⟨R, hR⟩ := hg_coerc (Y ω) M; ⟨R, fun x _ hx ↦ hR x hx⟩)

/-- `LEM:generalizedBall` (closed-convex-domain continuous form, e.g. $A = \mathbb{S}_+^d$ in
`LEM:gelbrichBallSublevelSet`): if each $g_i$ is separately continuous on $A$, then
$\omega \mapsto \mathbb{S}(\mathbf{Y}(\omega), \mathbf{P}(\omega))$ is Borel measurable. -/
theorem measurable_commonSublevelBody_of_continuousOn {Ω : Type*} [MeasurableSpace Ω]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    [MeasurableSpace (ConvexBody H)] [BorelSpace (ConvexBody H)]
    {k : ℕ} [NeZero k] {A : Set H} {g : Fin k → H → H → ℝ} {Y : Ω → H} {ρ : Ω → ℝ}
    (hA_cl : IsClosed A) (hA_conv : Convex ℝ A)
    (hY : Measurable Y) (hY_mem : ∀ ω, Y ω ∈ A) (hρ_nn : ∀ ω, 0 ≤ ρ ω) (hρ : Measurable ρ)
    (hg_cont_fst : ∀ i : Fin k, ∀ x ∈ A, ContinuousOn (fun y ↦ g i y x) A)
    (hg_cont_snd : ∀ i : Fin k, ∀ y ∈ A, ContinuousOn (g i y) A)
    (hg_diag : ∀ i : Fin k, ∀ y ∈ A, g i y y ≤ 0)
    (hg_conv : ∀ i : Fin k, ∀ y ∈ A, ConvexOn ℝ A (g i y))
    (hg_coerc : ∀ y ∈ A, ∀ M : ℝ, ∃ R : ℝ, ∀ x ∈ A, R < ‖x‖ → M < g 0 y x) :
    Measurable (fun ω ↦ commonSublevelBody hA_cl hA_conv (hY_mem ω) (hρ_nn ω)
      (fun i ↦ hg_diag i (Y ω) (hY_mem ω)) (fun i ↦ hg_conv i (Y ω) (hY_mem ω))
      (fun i ↦ hg_cont_snd i (Y ω) (hY_mem ω)) (hg_coerc (Y ω) (hY_mem ω))) :=
  measurable_commonSublevelBody hA_cl hA_conv hY_mem hρ_nn hρ
    (fun i x hxA ↦ by
      have hYsub : Measurable (fun ω ↦ (⟨Y ω, hY_mem ω⟩ : A)) := hY.subtype_mk
      exact ((hg_cont_fst i x hxA).domRestrict.measurable).comp hYsub)
    (fun i ω ↦ hg_diag i (Y ω) (hY_mem ω)) (fun i ω ↦ hg_conv i (Y ω) (hY_mem ω))
    (fun i ω ↦ hg_cont_snd i (Y ω) (hY_mem ω)) (fun ω ↦ hg_coerc (Y ω) (hY_mem ω))

end GeneralizedBall

section WillsTheoremAndNormSublevel

section WillsTheorem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- In any nontrivial real inner product space, the frontier of a `ConvexBody H` is nonempty. -/
theorem nonempty_frontier_convexBody [Nontrivial H] (K : ConvexBody H) :
    (frontier (K : Set H)).Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  intro hemp
  rcases frontier_eq_empty_iff.mp hemp with hK_empty | hK_univ
  · exact K.nonempty.ne_empty hK_empty
  · obtain ⟨R, hR⟩ := K.isCompact.isBounded.subset_closedBall (0 : H)
    obtain ⟨v, hv⟩ := exists_ne (0 : H)
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hw_mem : ((max R 0 + 1) / ‖v‖) • v ∈ Metric.closedBall (0 : H) R :=
      hR (by rw [hK_univ]; trivial)
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hv_pos.ne'] at hw_mem
    linarith [le_max_left R 0]

private lemma isCompact_frontier_convexBody (K : ConvexBody H) :
    IsCompact (frontier (K : Set H)) :=
  K.isCompact.of_isClosed_subset isClosed_frontier
    (by rw [K.isClosed.frontier_eq]; exact sdiff_subset)

/-- First-order variational inequality for a nearest point $y \in L$ of a convex set $L$ to $x$:
$\langle z - y \mid x - y \rangle \le 0$ for every $z \in L$. -/
theorem inner_sub_le_zero_of_infDist_eq_dist {L : Set H} (hL : Convex ℝ L) {x y : H}
    (hy : y ∈ L) (hmin : Metric.infDist x L = dist x y) {z : H} (hz : z ∈ L) :
    ⟪z - y, x - y⟫ ≤ 0 := by
  by_contra hlt; push Not at hlt
  let t : ℝ := min 1 (⟪z - y, x - y⟫ / (‖z - y‖ ^ 2 + 1))
  have ht0 : 0 < t := lt_min zero_lt_one (div_pos hlt (by positivity))
  have hwL : (1 - t) • y + t • z ∈ L :=
    hL hy hz (sub_nonneg.mpr (min_le_left _ _)) ht0.le (sub_add_cancel 1 t)
  have hdist : ‖x - y‖ ≤ ‖(x - y) - t • (z - y)‖ := by
    rw [show (x - y) - t • (z - y) = x - ((1 - t) • y + t • z) by module, ← dist_eq_norm,
      ← dist_eq_norm, ← hmin]
    exact Metric.infDist_le_dist_of_mem hwL
  have hsq : ‖x - y‖ ^ 2 ≤ ‖(x - y) - t • (z - y)‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdist 2
  rw [norm_sub_sq_real (x - y) (t • (z - y)), real_inner_smul_right,
    real_inner_comm (z - y) (x - y), norm_smul, Real.norm_of_nonneg ht0.le, mul_pow] at hsq
  have h2 : 2 * ⟪z - y, x - y⟫ ≤ t * ‖z - y‖ ^ 2 := by nlinarith
  have ht_ub : t * ‖z - y‖ ^ 2 ≤ ⟪z - y, x - y⟫ := calc
    t * ‖z - y‖ ^ 2 ≤ (⟪z - y, x - y⟫ / (‖z - y‖ ^ 2 + 1)) * ‖z - y‖ ^ 2 := by
        gcongr; exact min_le_right _ _
    _ ≤ (⟪z - y, x - y⟫ / (‖z - y‖ ^ 2 + 1)) * (‖z - y‖ ^ 2 + 1) := by gcongr; linarith
    _ = ⟪z - y, x - y⟫ := div_mul_cancel₀ _ (by positivity)
  linarith

/-- Supporting unit outward normal at any boundary point $u \in \partial K$ of a `ConvexBody H`
in a finite-dimensional real inner product space. -/
theorem exists_supporting_unit_normal_of_mem_frontier [FiniteDimensional ℝ H]
    (K : ConvexBody H) {u : H} (hu : u ∈ frontier (K : Set H)) :
    ∃ e : H, ‖e‖ = 1 ∧ ∀ x ∈ (K : Set H), ⟪x - u, e⟫ ≤ 0 := by
  have huK : u ∈ (K : Set H) := by rw [K.isClosed.frontier_eq] at hu; exact hu.1
  have hw_ex : ∀ n : ℕ, ∃ w : H, w ∈ Metric.ball u ((n : ℝ) + 1)⁻¹ ∧ w ∉ (K : Set H) := fun n ↦ by
    by_contra hall; push Not at hall
    exact hu.2 (mem_interior.mpr ⟨Metric.ball u ((n : ℝ) + 1)⁻¹, hall, Metric.isOpen_ball,
      Metric.mem_ball_self (by positivity)⟩)
  choose w hw_ball hw_nK using hw_ex
  choose y hyK hy_min using fun n ↦ K.isCompact.exists_infDist_eq_dist K.nonempty (w n)
  have hwy_pos : ∀ n : ℕ, 0 < ‖w n - y n‖ := fun n ↦
    norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hw_nK n (h ▸ hyK n))
  let eSeq : ℕ → H := fun n ↦ ‖w n - y n‖⁻¹ • (w n - y n)
  have he_sph : ∀ n : ℕ, eSeq n ∈ Metric.sphere (0 : H) 1 := fun n ↦ by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (hwy_pos n).ne']
  obtain ⟨e, he_mem, sub, hsub, he_lim⟩ := (isCompact_sphere (0 : H) 1).tendsto_subseq he_sph
  refine ⟨e, by simpa [Metric.mem_sphere, dist_zero_right] using he_mem, fun x hxK ↦ ?_⟩
  have hy_lim : Tendsto (fun k ↦ y (sub k)) atTop (𝓝 u) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hε)
    filter_upwards [eventually_ge_atTop N] with k hk
    have hsub_ge : (N : ℝ) ≤ (sub k : ℝ) := by exact_mod_cast hk.trans (hsub.id_le k)
    have hinv_le : ((sub k : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity) (by linarith)
    have hwu : dist (w (sub k)) u < ((sub k : ℝ) + 1)⁻¹ := Metric.mem_ball.mp (hw_ball (sub k))
    have hwy : dist (y (sub k)) (w (sub k)) ≤ dist (w (sub k)) u := by
      rw [dist_comm, ← hy_min (sub k)]; exact Metric.infDist_le_dist_of_mem huK
    rw [one_div] at hN; linarith [dist_triangle (y (sub k)) (w (sub k)) u]
  refine le_of_tendsto ((tendsto_const_nhds.sub hy_lim).inner he_lim)
    (Eventually.of_forall fun k ↦ ?_)
  dsimp only [Function.comp_apply, eSeq]; rw [real_inner_smul_right]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (hwy_pos (sub k)).le)
    (inner_sub_le_zero_of_infDist_eq_dist K.convex (hyK (sub k)) (hy_min (sub k)) hxK)

private lemma ball_infDist_frontier_subset {L : Set H} (hL : IsClosed L) {u : H} (hu : u ∈ L) :
    Metric.ball u (Metric.infDist u (frontier L)) ⊆ L := by
  intro w hw; by_contra hwL
  have hwu_pos : 0 < ‖w - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hwL (h ▸ hu))
  let γ : ℝ → H := fun t ↦ u + t • (w - u)
  let T : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ γ ⁻¹' L
  have hT_ne : T.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa [γ] using hu⟩
  have hT_bdd : BddAbove T := ⟨1, fun _ ht ↦ ht.1.2⟩
  let t₀ := sSup T
  have ht₀ : t₀ ∈ T := (isClosed_Icc.inter (hL.preimage (by fun_prop))).csSup_mem hT_ne hT_bdd
  have ht₀_lt : t₀ < 1 := lt_of_le_of_ne ht₀.1.2 fun h ↦ hwL (by simpa [γ, h] using ht₀.2)
  have hfr : γ t₀ ∈ frontier L := by
    rw [hL.frontier_eq]; refine ⟨ht₀.2, fun hint ↦ ?_⟩
    obtain ⟨δ, hδpos, hδL⟩ := Metric.isOpen_iff.mp isOpen_interior (γ t₀) hint
    let t₁ := min 1 (t₀ + δ / (2 * ‖w - u‖))
    have ht₁_gt : t₀ < t₁ := lt_min ht₀_lt (by linarith [show 0 < δ / (2 * ‖w - u‖) by positivity])
    have ht₁_mem : γ t₁ ∈ Metric.ball (γ t₀) δ := by
      rw [Metric.mem_ball, dist_eq_norm, show γ t₁ - γ t₀ = (t₁ - t₀) • (w - u) by
        dsimp only [γ]; module, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht₁_gt.le)]
      calc (t₁ - t₀) * ‖w - u‖ ≤ (δ / (2 * ‖w - u‖)) * ‖w - u‖ := by
              gcongr; linarith [min_le_right (1 : ℝ) (t₀ + δ / (2 * ‖w - u‖))]
        _ = δ / 2 := by field_simp
        _ < δ := half_lt_self hδpos
    exact not_lt_of_ge (le_csSup hT_bdd ⟨⟨ht₀.1.1.trans ht₁_gt.le, min_le_left _ _⟩,
      show γ t₁ ∈ L from interior_subset (hδL ht₁_mem)⟩) ht₁_gt
  have hle : Metric.infDist u (frontier L) ≤ dist u (γ t₀) := Metric.infDist_le_dist_of_mem hfr
  have hd : dist u (γ t₀) = t₀ * dist w u := by
    rw [dist_eq_norm, dist_eq_norm, show u - γ t₀ = -(t₀ • (w - u)) by dsimp only [γ]; module,
      norm_neg, norm_smul, Real.norm_of_nonneg ht₀.1.1]
  have hlt : t₀ * dist w u < Metric.infDist u (frontier L) :=
    (mul_le_of_le_one_left dist_nonneg ht₀.1.2).trans_lt (Metric.mem_ball.mp hw)
  linarith

/-- Wills' Theorem (`[Theorem 20]{wills2007hausdorff}`): in a nontrivial finite-dimensional real
inner product space, the Hausdorff distance between two convex bodies equals the Hausdorff distance
between their boundaries. -/
theorem hausdorffDist_eq_hausdorffDist_frontier [FiniteDimensional ℝ H] [Nontrivial H]
    (K L : ConvexBody H) :
    Metric.hausdorffDist (K : Set H) (L : Set H) =
      Metric.hausdorffDist (frontier (K : Set H)) (frontier (L : Set H)) := by
  have hdir1 : ∀ A B : ConvexBody H, ∀ x ∈ (A : Set H),
      Metric.infDist x (B : Set H) ≤
        Metric.hausdorffDist (frontier (A : Set H)) (frontier (B : Set H)) := fun A B x hxA ↦ by
    by_cases hxB : x ∈ (B : Set H)
    · rw [Metric.infDist_zero_of_mem hxB]; exact Metric.hausdorffDist_nonneg
    · obtain ⟨y, hyB, hxy⟩ := B.isCompact.exists_infDist_eq_dist B.nonempty x
      have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hxB (h ▸ hyB))
      let ray : ℝ → H := fun t ↦ y + t • (x - y)
      let S : Set ℝ := Set.Ici (1 : ℝ) ∩ ray ⁻¹' (A : Set H)
      have hS_ne : S.Nonempty := ⟨1, le_rfl, by simpa [ray] using hxA⟩
      have hS_bdd : BddAbove S := by
        obtain ⟨R, hR⟩ := A.isCompact.isBounded.subset_closedBall y
        refine ⟨R / ‖x - y‖, fun t ht ↦ ?_⟩
        have ht1 : 1 ≤ t := ht.1
        have hmem : dist (ray t) y ≤ R := Metric.mem_closedBall.mp (hR ht.2)
        rw [dist_eq_norm, show ray t - y = t • (x - y) by dsimp only [ray]; abel, norm_smul,
          Real.norm_of_nonneg (by linarith)] at hmem
        exact (le_div_iff₀ hxy_pos).mpr hmem
      let t₀ := sSup S
      have ht₀ : t₀ ∈ S := (isClosed_Ici.inter (A.isClosed.preimage (by fun_prop))).csSup_mem
        hS_ne hS_bdd
      have ht₀_ge : 1 ≤ t₀ := ht₀.1
      let u := ray t₀
      have hu_fr : u ∈ frontier (A : Set H) := by
        rw [A.isClosed.frontier_eq]; refine ⟨ht₀.2, fun hint ↦ ?_⟩
        obtain ⟨δ, hδpos, hδA⟩ := Metric.isOpen_iff.mp isOpen_interior u hint
        let ε := δ / (2 * ‖x - y‖)
        have hεpos : 0 < ε := by positivity
        have hball : ray (t₀ + ε) ∈ Metric.ball u δ := by
          rw [Metric.mem_ball, dist_eq_norm, show ray (t₀ + ε) - u = ε • (x - y) by
            dsimp only [u, ray]; module, norm_smul, Real.norm_of_nonneg hεpos.le]
          dsimp only [ε]; have : δ / (2 * ‖x - y‖) * ‖x - y‖ = δ / 2 := by field_simp
          linarith
        linarith [le_csSup hS_bdd ⟨show 1 ≤ t₀ + ε by linarith,
          show ray (t₀ + ε) ∈ (A : Set H) from interior_subset (hδA hball)⟩]
      have hinf_le : Metric.infDist x (B : Set H) ≤ Metric.infDist u (B : Set H) := by
        have hle_u : dist u y ≤ Metric.infDist u (B : Set H) :=
          (Metric.le_infDist B.nonempty).mpr fun z hzB ↦ by
            have hvar := inner_sub_le_zero_of_infDist_eq_dist B.convex hyB hxy hzB
            have hsq : ‖u - y‖ ^ 2 ≤ ‖u - z‖ ^ 2 := by
              rw [show u - z = (u - y) - (z - y) by abel, norm_sub_sq_real (u - y) (z - y),
                show u - y = t₀ • (x - y) by dsimp only [u, ray]; abel, real_inner_smul_left,
                real_inner_comm (z - y) (x - y)]
              nlinarith [sq_nonneg ‖z - y‖]
            rw [dist_eq_norm, dist_eq_norm]; nlinarith [norm_nonneg (u - y), norm_nonneg (u - z)]
        have hxu : dist x y ≤ dist u y := by
          rw [dist_eq_norm, dist_eq_norm, show u - y = t₀ • (x - y) by dsimp only [u, ray]; abel,
            norm_smul, Real.norm_of_nonneg (by linarith)]
          nlinarith [norm_nonneg (x - y)]
        linarith [hxy]
      have hfr_sub : Metric.infDist u (B : Set H) ≤ Metric.infDist u (frontier (B : Set H)) :=
        Metric.infDist_le_infDist_of_subset (by rw [B.isClosed.frontier_eq]; exact sdiff_subset)
          (nonempty_frontier_convexBody B)
      have hed : Metric.hausdorffEDist (frontier (A : Set H)) (frontier (B : Set H)) ≠ ⊤ :=
        Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (nonempty_frontier_convexBody A)
          (nonempty_frontier_convexBody B) (isCompact_frontier_convexBody A).isBounded
          (isCompact_frontier_convexBody B).isBounded
      exact (hinf_le.trans hfr_sub).trans (Metric.infDist_le_hausdorffDist_of_mem hu_fr hed)
  have hdir2 : ∀ A B : ConvexBody H, ∀ u ∈ frontier (A : Set H),
      Metric.infDist u (frontier (B : Set H)) ≤ Metric.hausdorffDist (A : Set H) (B : Set H) := by
    intro A B u huA
    have hedAB : Metric.hausdorffEDist (A : Set H) (B : Set H) ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded A.nonempty B.nonempty
        A.isCompact.isBounded B.isCompact.isBounded
    have huA_mem : u ∈ (A : Set H) := by rw [A.isClosed.frontier_eq] at huA; exact huA.1
    by_cases huB : u ∈ (B : Set H)
    · by_cases huBfr : u ∈ frontier (B : Set H)
      · rw [Metric.infDist_zero_of_mem huBfr]; exact Metric.hausdorffDist_nonneg
      · obtain ⟨e, he_norm, he_supp⟩ := exists_supporting_unit_normal_of_mem_frontier A huA
        refine le_of_forall_lt_imp_le_of_dense fun t ht ↦ ?_
        by_cases ht0 : t ≤ 0
        · exact ht0.trans Metric.hausdorffDist_nonneg
        · push Not at ht0
          let p := u + t • e
          have hpB : p ∈ (B : Set H) := ball_infDist_frontier_subset B.isClosed huB (by
            rw [Metric.mem_ball, dist_eq_norm, show p - u = t • e by dsimp only [p]; abel,
              norm_smul, Real.norm_of_nonneg ht0.le, he_norm, mul_one]; exact ht)
          have ht_le : t ≤ Metric.infDist p (A : Set H) :=
            (Metric.le_infDist A.nonempty).mpr fun x hxA ↦ by
              have h1 : ⟪p - x, e⟫ = t + ⟪u - x, e⟫ := by
                rw [show p - x = t • e + (u - x) by dsimp only [p]; abel, inner_add_left,
                  real_inner_smul_left, real_inner_self_eq_norm_sq, he_norm, one_pow, mul_one]
              have h2 : 0 ≤ ⟪u - x, e⟫ := by
                rw [show u - x = -(x - u) by abel, inner_neg_left]; linarith [he_supp x hxA]
              have h3 : ⟪p - x, e⟫ ≤ ‖p - x‖ := by
                simpa [he_norm] using real_inner_le_norm (p - x) e
              rw [dist_eq_norm]; linarith
          have hinf_le := Metric.infDist_le_hausdorffDist_of_mem hpB
            (by rwa [Metric.hausdorffEDist_comm])
          rw [Metric.hausdorffDist_comm] at hinf_le
          exact ht_le.trans hinf_le
    · obtain ⟨y, hyB, huy⟩ := B.isCompact.exists_infDist_eq_dist B.nonempty u
      have hy_fr : y ∈ frontier (B : Set H) := by
        rw [B.isClosed.frontier_eq]; refine ⟨hyB, fun hint ↦ ?_⟩
        obtain ⟨δ, hδpos, hδB⟩ := Metric.isOpen_iff.mp isOpen_interior y hint
        have huy_pos : 0 < ‖u - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ huB (h ▸ hyB))
        let t := min (1 / 2 : ℝ) (δ / (2 * ‖u - y‖))
        have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
        let w := y + t • (u - y)
        have hwB : w ∈ (B : Set H) := interior_subset (hδB (by
          rw [Metric.mem_ball, dist_eq_norm, show w - y = t • (u - y) by dsimp only [w]; abel,
            norm_smul, Real.norm_of_nonneg ht0.le]
          calc t * ‖u - y‖ ≤ (δ / (2 * ‖u - y‖)) * ‖u - y‖ := by gcongr; exact min_le_right _ _
            _ = δ / 2 := by field_simp
            _ < δ := half_lt_self hδpos))
        have hdw : dist u w < dist u y := by
          have h1mt : 0 ≤ 1 - t := by
            linarith [min_le_left (1 / 2 : ℝ) (δ / (2 * ‖u - y‖))]
          rw [dist_eq_norm, dist_eq_norm,
            show u - w = (1 - t) • (u - y) by dsimp only [w]; module,
            norm_smul, Real.norm_of_nonneg h1mt]
          nlinarith
        linarith [Metric.infDist_le_dist_of_mem (x := u) hwB]
      exact (huy ▸ Metric.infDist_le_dist_of_mem hy_fr).trans
        (Metric.infDist_le_hausdorffDist_of_mem huA_mem hedAB)
  apply le_antisymm
  · exact Metric.hausdorffDist_le_of_infDist Metric.hausdorffDist_nonneg
      (hdir1 K L) (fun y hy ↦ by rw [Metric.hausdorffDist_comm]; exact hdir1 L K y hy)
  · exact Metric.hausdorffDist_le_of_infDist Metric.hausdorffDist_nonneg
      (hdir2 K L) (fun y hy ↦ by rw [Metric.hausdorffDist_comm]; exact hdir2 L K y hy)

end WillsTheorem

section NormSublevelExample

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Finite-dimensional norm equivalence for a finite family of definite `Seminorm ℝ H` maps. -/
theorem exists_norm_equiv_constants_of_finiteDimensional [FiniteDimensional ℝ H]
    {k : ℕ} [NeZero k] (N : Fin k → Seminorm ℝ H)
    (hdef : ∀ i : Fin k, ∀ v : H, N i v = 0 → v = 0) :
    ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧ ∀ i : Fin k, ∀ v : H, m * ‖v‖ ≤ N i v ∧ N i v ≤ M * ‖v‖ := by
  by_cases hsub : Subsingleton H
  · refine ⟨1, 1, zero_lt_one, le_rfl, fun i v ↦ ?_⟩
    rw [Subsingleton.elim v 0]; simp
  · have : Nontrivial H := not_subsingleton_iff_nontrivial.mp hsub
    have hsph_ne : (Metric.sphere (0 : H) 1).Nonempty := by
      obtain ⟨v, hv⟩ := exists_ne (0 : H)
      exact ⟨‖v‖⁻¹ • v, by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩
    choose umin humin_mem humin using fun i ↦
      (isCompact_sphere (0 : H) 1).exists_isMinOn hsph_ne
        (N i).continuous_of_finiteDimensional.continuousOn
    choose umax humax_mem humax using fun i ↦
      (isCompact_sphere (0 : H) 1).exists_isMaxOn hsph_ne
        (N i).continuous_of_finiteDimensional.continuousOn
    let m := Finset.univ.inf' Finset.univ_nonempty (fun i : Fin k ↦ N i (umin i))
    let M := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin k ↦ N i (umax i))
    have hm_pos : 0 < m := by
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun i : Fin k ↦ N i (umin i))
      rw [show m = N i (umin i) from hi]
      refine lt_of_le_of_ne (apply_nonneg (N i) _) fun hzero ↦ ?_
      have hnorm : ‖umin i‖ = 1 := by
        simpa [Metric.mem_sphere, dist_zero_right] using humin_mem i
      simp [hdef i (umin i) hzero.symm] at hnorm
    have hmM : m ≤ M := by
      have h1 : m ≤ N 0 (umin 0) :=
        Finset.inf'_le (fun i : Fin k ↦ N i (umin i)) (Finset.mem_univ (0 : Fin k))
      have h2 : N 0 (umin 0) ≤ N 0 (umax 0) := humax 0 (humin_mem 0)
      have h3 : N 0 (umax 0) ≤ M :=
        Finset.le_sup' (fun i : Fin k ↦ N i (umax i)) (Finset.mem_univ (0 : Fin k))
      exact (h1.trans h2).trans h3
    refine ⟨m, M, hm_pos, hmM, fun i v ↦ ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let w : H := ‖v‖⁻¹ • v
      have hw_mem : w ∈ Metric.sphere (0 : H) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
          inv_mul_cancel₀ hv_pos.ne']
      have hNw : N i w = ‖v‖⁻¹ * N i v := by
        dsimp only [w]; rw [map_smul_eq_mul, Real.norm_of_nonneg (by positivity)]
      have hlo : m ≤ ‖v‖⁻¹ * N i v :=
        hNw ▸ (Finset.inf'_le _ (Finset.mem_univ i)).trans (humin i hw_mem)
      have hhi : ‖v‖⁻¹ * N i v ≤ M :=
        hNw ▸ (humax i hw_mem).trans
          (Finset.le_sup' (fun j : Fin k ↦ N j (umax j)) (Finset.mem_univ i))
      exact ⟨by linarith [(le_inv_mul_iff₀ hv_pos).mp hlo],
        by linarith [(inv_mul_le_iff₀ hv_pos).mp hhi]⟩

/-- `REM:exampleSublevelSetAndDistanceBound` (part 1): the induced metric $g(y, x) = N(x - y)$ of
an equivalent norm $N$ on $H$ is Carathéodory, vanishes on the diagonal, is convex in $x$, and is
coercive in $x$. -/
theorem normMetric_generalizedBall_props [MeasurableSpace H] [BorelSpace H]
    (N : Seminorm ℝ H) {m M : ℝ} (hm : 0 < m)
    (heq : ∀ v : H, m * ‖v‖ ≤ N v ∧ N v ≤ M * ‖v‖) :
    IsCaratheodory (fun y x : H ↦ N (x - y)) ∧
    (∀ y : H, N (y - y) ≤ 0) ∧
    (∀ y : H, ConvexOn ℝ Set.univ (fun x : H ↦ N (x - y))) ∧
    (∀ y : H, ∀ B : ℝ, ∃ R : ℝ, ∀ x : H, R < ‖x‖ → B < N (x - y)) := by
  have hcontN : Continuous N := by
    refine Metric.continuous_iff.mpr fun x ε hε ↦ ?_
    let K : ℝ := max M 0 + 1
    have hKpos : 0 < K := by dsimp only [K]; linarith [le_max_right M 0]
    refine ⟨ε / K, div_pos hε hKpos, fun y hy ↦ ?_⟩
    rw [Real.dist_eq, abs_lt]
    have h1 : N y - N x ≤ N (y - x) := by
      have := map_add_le_add N (y - x) x; rw [sub_add_cancel] at this; linarith
    have h2 : N x - N y ≤ N (y - x) := by
      have := map_add_le_add N (x - y) y
      rw [sub_add_cancel, ← neg_sub y x, map_neg_eq_map] at this; linarith
    have hNle : N (y - x) < ε := calc
      N (y - x) ≤ M * ‖y - x‖ := (heq (y - x)).2
      _ ≤ K * ‖y - x‖ := mul_le_mul_of_nonneg_right
          (by dsimp only [K]; linarith [le_max_left M 0]) (norm_nonneg _)
      _ < K * (ε / K) := mul_lt_mul_of_pos_left
          (by simpa [Metric.mem_ball, dist_eq_norm] using hy) hKpos
      _ = ε := mul_div_cancel₀ ε hKpos.ne'
    exact ⟨by linarith, by linarith⟩
  refine ⟨isCaratheodory_iff.mpr
      ⟨fun x ↦ (hcontN.comp (continuous_const.sub continuous_id)).measurable,
        fun y ↦ hcontN.comp (continuous_id.sub continuous_const)⟩,
    fun y ↦ by simp, fun y ↦ ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩, fun y B ↦ ?_⟩
  · have hdecomp : a • x₁ + b • x₂ - y = a • (x₁ - y) + b • (x₂ - y) := by
      calc a • x₁ + b • x₂ - y = a • x₁ + b • x₂ - (a + b) • y := by rw [hab, one_smul]
        _ = a • (x₁ - y) + b • (x₂ - y) := by module
    calc N (a • x₁ + b • x₂ - y)
        ≤ N (a • (x₁ - y)) + N (b • (x₂ - y)) := hdecomp ▸ map_add_le_add N _ _
      _ = a • N (x₁ - y) + b • N (x₂ - y) := by
          simp [map_smul_eq_mul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  · refine ⟨‖y‖ + max B 0 / m, fun x hx ↦ ?_⟩
    have hmul : max B 0 < m * (‖x‖ - ‖y‖) := by
      calc max B 0 = m * (max B 0 / m) := (mul_div_cancel₀ _ hm.ne').symm
        _ < m * (‖x‖ - ‖y‖) := mul_lt_mul_of_pos_left (by linarith) hm
    exact (le_max_left B 0).trans_lt (hmul.trans_le
      ((mul_le_mul_of_nonneg_left (norm_sub_norm_le x y) hm.le).trans (heq (x - y)).1))

/-- `REM:exampleSublevelSetAndDistanceBound` (part 2): for $k \ge 1$ equivalent norms
$m \|v\| \le N_i(v) \le M \|v\|$ ($0 < m$), the Hausdorff distance between common sublevel sets
satisfies $d_H(\mathbb{S}(y_1, \rho_1), \mathbb{S}(y_2, \rho_2)) \le
\frac{M}{m}\|y_1 - y_2\| + \frac{1}{m}|\rho_1 - \rho_2|$ for all $y_1, y_2 \in H$ and
$\rho_1, \rho_2 \ge 0$. -/
theorem hausdorffDist_normSublevelSet_le {k : ℕ} [NeZero k] (N : Fin k → Seminorm ℝ H)
    {m M : ℝ} (hm : 0 < m) (heq : ∀ i : Fin k, ∀ v : H, m * ‖v‖ ≤ N i v ∧ N i v ≤ M * ‖v‖)
    (y₁ y₂ : H) {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂) :
    Metric.hausdorffDist
      (commonSublevelSet Set.univ (fun i y x ↦ N i (x - y)) y₁ ρ₁)
      (commonSublevelSet Set.univ (fun i y x ↦ N i (x - y)) y₂ ρ₂) ≤
      (M / m) * ‖y₁ - y₂‖ + (1 / m) * |ρ₁ - ρ₂| := by
  have hbound : ∀ (a b : H) (ra rb : ℝ), 0 ≤ ra → 0 ≤ rb →
      ∀ x₁ ∈ commonSublevelSet Set.univ (fun i y x ↦ N i (x - y)) a ra,
        Metric.infDist x₁ (commonSublevelSet Set.univ (fun i y x ↦ N i (x - y)) b rb) ≤
          (M / m) * ‖a - b‖ + (1 / m) * |ra - rb| := by
    intro a b ra rb _ hrb x₁ hx₁
    let r := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin k ↦ N i (x₁ - a))
    have hr_le : r ≤ ra := Finset.sup'_le _ _ fun i _ ↦ hx₁.2 i
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i : Fin k ↦ N i (x₁ - a))
    by_cases hcase : r ≤ rb
    · let x₂ := b + (x₁ - a)
      have hx₂ : x₂ ∈ commonSublevelSet Set.univ (fun i y x ↦ N i (x - y)) b rb := by
        refine ⟨mem_univ _, fun i ↦ ?_⟩
        dsimp only; rw [show x₂ - b = x₁ - a by dsimp only [x₂]; abel]
        exact (Finset.le_sup' (fun j : Fin k ↦ N j (x₁ - a)) (Finset.mem_univ i)).trans hcase
      have hMm : ‖a - b‖ ≤ (M / m) * ‖a - b‖ := by
        have h1 : m * ‖a - b‖ ≤ M * ‖a - b‖ := (heq 0 (a - b)).1.trans (heq 0 (a - b)).2
        calc ‖a - b‖ = (m * ‖a - b‖) / m := by field_simp
          _ ≤ (M * ‖a - b‖) / m := div_le_div_of_nonneg_right h1 hm.le
          _ = (M / m) * ‖a - b‖ := by ring
      have hdist : dist x₁ x₂ = ‖a - b‖ := by
        rw [dist_eq_norm, show x₁ - x₂ = a - b by dsimp only [x₂]; abel]
      have hpos : 0 ≤ (1 / m) * |ra - rb| := by positivity
      linarith [Metric.infDist_le_dist_of_mem (x := x₁) hx₂]
    · push Not at hcase
      have hr_pos : 0 < r := lt_of_le_of_lt hrb hcase
      let x₂ := b + (rb / r) • (x₁ - a)
      have hx₂ : x₂ ∈ commonSublevelSet Set.univ (fun i y x ↦ N i (x - y)) b rb := by
        refine ⟨mem_univ _, fun i ↦ ?_⟩
        dsimp only
        rw [show x₂ - b = (rb / r) • (x₁ - a) by dsimp only [x₂]; abel, map_smul_eq_mul,
          Real.norm_of_nonneg (div_nonneg hrb hr_pos.le)]
        calc (rb / r) * N i (x₁ - a)
            ≤ (rb / r) * r := mul_le_mul_of_nonneg_left
              (Finset.le_sup' (fun j : Fin k ↦ N j (x₁ - a)) (Finset.mem_univ i))
              (div_nonneg hrb hr_pos.le)
          _ = rb := div_mul_cancel₀ rb hr_pos.ne'
      have hNi₀ : N i₀ (x₁ - x₂) ≤ M * ‖a - b‖ + |ra - rb| := by
        have hdiff : x₁ - x₂ = (a - b) + (1 - rb / r) • (x₁ - a) := by dsimp only [x₂]; module
        have h1m : 0 ≤ 1 - rb / r := sub_nonneg.mpr ((div_le_one hr_pos).mpr hcase.le)
        calc N i₀ (x₁ - x₂)
            ≤ N i₀ (a - b) + N i₀ ((1 - rb / r) • (x₁ - a)) := hdiff ▸ map_add_le_add (N i₀) _ _
          _ = N i₀ (a - b) + (1 - rb / r) * r := by
              rw [map_smul_eq_mul, Real.norm_of_nonneg h1m, ← hi₀]
          _ = N i₀ (a - b) + (r - rb) := by congr 1; field_simp
          _ ≤ M * ‖a - b‖ + |ra - rb| := by linarith [(heq i₀ (a - b)).2, le_abs_self (ra - rb)]
      have hnorm : ‖x₁ - x₂‖ ≤ (M / m) * ‖a - b‖ + (1 / m) * |ra - rb| := calc
        ‖x₁ - x₂‖ = (m * ‖x₁ - x₂‖) / m := by field_simp
        _ ≤ (M * ‖a - b‖ + |ra - rb|) / m :=
            div_le_div_of_nonneg_right ((heq i₀ (x₁ - x₂)).1.trans hNi₀) hm.le
        _ = (M / m) * ‖a - b‖ + (1 / m) * |ra - rb| := by ring
      exact (Metric.infDist_le_dist_of_mem hx₂).trans (by rwa [dist_eq_norm])
  have hrhs_nn : 0 ≤ (M / m) * ‖y₁ - y₂‖ + (1 / m) * |ρ₁ - ρ₂| := by
    have h1 : 0 ≤ M * ‖y₁ - y₂‖ := le_trans (mul_nonneg hm.le (norm_nonneg _))
      ((heq 0 (y₁ - y₂)).1.trans (heq 0 (y₁ - y₂)).2)
    have h2 : 0 ≤ (M / m) * ‖y₁ - y₂‖ := by
      rw [show (M / m) * ‖y₁ - y₂‖ = (M * ‖y₁ - y₂‖) / m by ring]; exact div_nonneg h1 hm.le
    linarith [show 0 ≤ (1 / m) * |ρ₁ - ρ₂| by positivity]
  refine Metric.hausdorffDist_le_of_infDist hrhs_nn (hbound y₁ y₂ ρ₁ ρ₂ hρ₁ hρ₂) fun x₂ hx₂ ↦ ?_
  have h := hbound y₂ y₁ ρ₂ ρ₁ hρ₂ hρ₁ x₂ hx₂
  rwa [norm_sub_rev, abs_sub_comm] at h

end NormSublevelExample

end WillsTheoremAndNormSublevel

end Papers.arxiv_2606_03383
