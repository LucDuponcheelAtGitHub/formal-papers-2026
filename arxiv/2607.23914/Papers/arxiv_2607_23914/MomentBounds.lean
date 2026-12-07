module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apratim Dey, "The Phase Transition in
   Online PCA Depends on $n/d\log(d)$, not $n/d$", arXiv:2607.23914 (v2),
   https://arxiv.org/abs/2607.23914. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23914.Defs
public import Papers.arxiv_2607_23914.FiltrationAndProb
public import Papers.arxiv_2607_23914.ComponentIndependence
public import Papers.arxiv_2607_23914.SphereInitLimit
public import Papers.arxiv_2607_23914.MainRecursion
public import Papers.arxiv_2607_23914.SphericalRecursion

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.Integration


/-!
# Uniform Overlap Moment Bounds (`lemma:uniform_bounds_rho`)

Uniform second-, fourth-, and third-moment bounds for the overlap sequence $\rho_k$ (both for
$\alpha > 0$ and repaired uniformly in $k$ for $\alpha < 0$) for ordinary and spherical Oja's
algorithm in Apratim Dey, *The Phase Transition in Online PCA Depends on $n/d\log(d)$, not $n/d$*
(`arXiv:2607.23914v2`).

## Main declarations

* `ojaOverlap_sq_moment_bound_pos_alpha`, `ojaOverlap_pow_four_moment_bound_pos_alpha`,
  `lemma_uniform_bounds_rho_pos_alpha` (and spherical counterparts): uniform-in-$(d, k)$ moment
  bounds for $\alpha > 0$.
* `ojaOverlap_sq_moment_bound_neg_alpha`, `lemma_uniform_bounds_rho_neg_alpha` (and spherical
  counterparts): repaired uniform-in-$k$ moment bounds $O(1/d)$ and $O(1/d^{3/2})$ for
  $\alpha < 0$ ($d > 4|\alpha|$).

## Source correspondence

* `sections/proofs.tex` (`lemma:uniform_bounds_rho`, lines 106-138).

## Formalization Notes

In `arXiv:2607.23914v2` (`sections/proofs.tex`, `lemma:uniform_bounds_rho`), the bound
$\mathbb{E}|\rho_k|^3 \le C \exp(3\alpha k / d) / d^{3/2}$ fails for $\alpha < 0$ uniformly in $k$
due to persistent $O(1/d)$ noise (counterexample in `Counterexamples.lean`). Here
`lemma_uniform_bounds_rho_pos_alpha` proves the exponential bound for $\alpha > 0$, while
`lemma_uniform_bounds_rho_neg_alpha` proves the repaired uniform bound $C / d^{3/2}$ for
$\alpha < 0$ ($d > 4|\alpha|$), which still yields `thm:alpha0`.
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2607_23914

universe u

/-! ### 1. Elementary Algebraic, Recurrence, and Martingale Helpers -/

private lemma add_three_sq_le (x y z : ℝ) : (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]

private lemma add_three_pow_four_le (x y z : ℝ) :
    (x + y + z) ^ 4 ≤ 27 * (x ^ 4 + y ^ 4 + z ^ 4) := by
  nlinarith [pow_le_pow_left₀ (sq_nonneg (x + y + z)) (add_three_sq_le x y z) 2,
    add_three_sq_le (x ^ 2) (y ^ 2) (z ^ 2), show ((x + y + z) ^ 2) ^ 2 = (x + y + z) ^ 4 by ring,
    show (x ^ 2) ^ 2 = x ^ 4 by ring, show (y ^ 2) ^ 2 = y ^ 4 by ring,
    show (z ^ 2) ^ 2 = z ^ 4 by ring]

theorem one_add_div_pow_le_exp {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (k : ℕ) :
    (1 + a / d) ^ k ≤ Real.exp (a * (k : ℝ) / d) := by
  have h1 : 1 + a / d ≤ Real.exp (a / d) := by linarith [Real.add_one_le_exp (a / d)]
  exact (pow_le_pow_left₀ (by positivity) h1 k).trans_eq (by
    rw [← Real.exp_nat_mul]; congr 1; ring)

private lemma affine_rec_pos {a : ℕ → ℝ} {r b : ℝ} (hr : 1 < r) (hb : 0 ≤ b)
    (hstep : ∀ k, a (k + 1) ≤ r * a k + b) (k : ℕ) : a k ≤ r ^ k * (a 0 + b / (r - 1)) := by
  have hr1 : 0 < r - 1 := by linarith
  have h : ∀ m, a m + b / (r - 1) ≤ r ^ m * (a 0 + b / (r - 1)) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      calc a (m + 1) + b / (r - 1) ≤ r * a m + b + b / (r - 1) := by linarith [hstep m]
        _ = r * (a m + b / (r - 1)) := by field_simp [hr1.ne']; ring
        _ ≤ r * (r ^ m * (a 0 + b / (r - 1))) := mul_le_mul_of_nonneg_left ih (by linarith)
        _ = r ^ (m + 1) * (a 0 + b / (r - 1)) := by rw [pow_succ']; ring
  linarith [h k, div_nonneg hb hr1.le]

private lemma affine_rec_neg {a : ℕ → ℝ} {r b B : ℝ} (hr0 : 0 ≤ r) (h0 : a 0 ≤ B)
    (hb : b ≤ (1 - r) * B) (hstep : ∀ k, a (k + 1) ≤ r * a k + b) (k : ℕ) : a k ≤ B := by
  induction k with
  | zero => exact h0
  | succ k ih => linarith [hstep k, mul_le_mul_of_nonneg_left ih hr0]

private lemma fourth_rec_pos {μ₄ : ℕ → ℝ} {α d K₂ C₁ C₂ : ℝ} (hα : 0 < α) (hd : 0 < d)
    (hK₂ : 0 ≤ K₂) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (h0 : μ₄ 0 ≤ 3 / d ^ 2)
    (hstep : ∀ k, μ₄ (k + 1) ≤ (1 + 4 * α / d) * μ₄ k +
      C₁ * (K₂ * (1 + 2 * α / d) ^ k / d) / d ^ 2 + C₂ / d ^ 3) (k : ℕ) :
    μ₄ k ≤ (3 + C₁ * K₂ / (2 * α) + C₂ / (4 * α)) * (1 + 4 * α / d) ^ k / d ^ 2 := by
  set r₂ := 1 + 2 * α / d; set r₄ := 1 + 4 * α / d
  set B := C₁ * K₂ / (2 * α); set D := C₂ / (4 * α); set A := 3 + B + D
  have hmain : ∀ m, μ₄ m + B * r₂ ^ m / d ^ 2 + D / d ^ 2 ≤ A * r₄ ^ m / d ^ 2 := fun m ↦ by
    induction m with
    | zero =>
      simp only [pow_zero, mul_one]; dsimp [A]
      linarith [show (3 + B + D) / d ^ 2 = 3 / d ^ 2 + B / d ^ 2 + D / d ^ 2 by ring]
    | succ m ih =>
      have hB : B * (r₂ - r₄) + C₁ * K₂ / d = 0 := by
        dsimp [B, r₂, r₄]; field_simp [hα.ne', hd.ne']; ring
      have hD : D * (1 - r₄) + C₂ / d = 0 := by dsimp [D, r₄]; field_simp [hα.ne', hd.ne']; ring
      have hid : r₄ * μ₄ m + C₁ * (K₂ * r₂ ^ m / d) / d ^ 2 + C₂ / d ^ 3 + B * r₂ ^ (m + 1) / d ^ 2
          + D / d ^ 2 = r₄ * (μ₄ m + B * r₂ ^ m / d ^ 2 + D / d ^ 2) +
            (B * (r₂ - r₄) + C₁ * K₂ / d) * r₂ ^ m / d ^ 2 + (D * (1 - r₄) + C₂ / d) / d ^ 2 := by
        rw [pow_succ']; ring
      calc μ₄ (m + 1) + B * r₂ ^ (m + 1) / d ^ 2 + D / d ^ 2
          ≤ r₄ * μ₄ m + C₁ * (K₂ * r₂ ^ m / d) / d ^ 2 + C₂ / d ^ 3 + B * r₂ ^ (m + 1) / d ^ 2 +
              D / d ^ 2 := by linarith [hstep m]
        _ = r₄ * (μ₄ m + B * r₂ ^ m / d ^ 2 + D / d ^ 2) := by rw [hid, hB, hD]; ring
        _ ≤ r₄ * (A * r₄ ^ m / d ^ 2) := mul_le_mul_of_nonneg_left ih (by dsimp [r₄]; positivity)
        _ = A * r₄ ^ (m + 1) / d ^ 2 := by rw [pow_succ']; ring
  linarith [hmain k, show 0 ≤ B * r₂ ^ k / d ^ 2 by dsimp [B, r₂]; positivity,
    show 0 ≤ D / d ^ 2 by dsimp [D]; positivity]

theorem sum_exp_range_le {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∑ k ∈ Finset.range n, Real.exp (a * (k : ℝ)) ≤ Real.exp (a * (n : ℝ)) / a := by
  have heq : ∑ k ∈ Finset.range n, Real.exp (a * (k : ℝ)) =
      ∑ k ∈ Finset.range n, (Real.exp a) ^ k :=
    Finset.sum_congr rfl fun k _ ↦ by rw [← Real.exp_nat_mul, mul_comm]
  rw [heq, geom_sum_eq (ne_of_gt (Real.one_lt_exp_iff.mpr ha))]
  exact (div_le_div_of_nonneg_right (by rw [← Real.exp_nat_mul, mul_comm]; linarith)
    (by linarith [Real.add_one_le_exp a])).trans
    (div_le_div_of_nonneg_left (Real.exp_pos _).le ha (by linarith [Real.add_one_le_exp a]))

theorem integrable_pow_of_abs_le_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f) (hb : ∀ ω, |f ω| ≤ 1) (m : ℕ) :
    Integrable (fun ω ↦ f ω ^ m) P :=
  Integrable.of_bound (hf.pow_const m).aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs, abs_pow]
    simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hb ω) m)

private lemma integral_abs_cube_le_of_pow_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} {A : ℝ} (hA : 0 < A) (hf_m : Measurable f)
    (hf4 : Integrable (fun ω ↦ f ω ^ 4) P) (hbd : ∫ ω, f ω ^ 4 ∂P ≤ A) :
    ∫ ω, |f ω| ^ 3 ∂P ≤ A ^ ((3 : ℝ) / 4) := by
  set t := A ^ ((1 : ℝ) / 4); have ht : 0 < t := Real.rpow_pos_of_pos hA _
  have ht3 : t ^ 3 = A ^ ((3 : ℝ) / 4) := by
    dsimp only [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul hA.le]; norm_num
  have ht4 : t ^ 4 = A := by
    dsimp only [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul hA.le]; norm_num
  have hdom : Integrable (fun ω ↦ (3 / 4) * (f ω ^ 4 / t) + (1 / 4) * t ^ 3) P :=
    ((hf4.div_const t).const_mul (3 / 4)).add (integrable_const _)
  have hpt : ∀ ω, |f ω| ^ 3 ≤ (3 / 4) * (f ω ^ 4 / t) + (1 / 4) * t ^ 3 := fun ω ↦ by
    rw [show f ω ^ 4 = |f ω| ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
    have hfac : 0 ≤ (|f ω| - t) ^ 2 * (3 * |f ω| ^ 2 + 2 * |f ω| * t + t ^ 2) := by positivity
    have hid : 4 * t * ((3 / 4) * (|f ω| ^ 4 / t) + (1 / 4) * t ^ 3 - |f ω| ^ 3) =
        (|f ω| - t) ^ 2 * (3 * |f ω| ^ 2 + 2 * |f ω| * t + t ^ 2) := by field_simp [ht.ne']; ring
    nlinarith
  have hf3 : Integrable (fun ω ↦ |f ω| ^ 3) P :=
    hdom.mono' ((continuous_abs.measurable.comp hf_m).pow_const 3).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) 3)]; exact hpt ω)
  have hle : ∫ ω, |f ω| ^ 3 ∂P ≤ (3 / 4) * ((∫ ω, f ω ^ 4 ∂P) / t) + (1 / 4) * t ^ 3 :=
    (integral_mono hf3 hdom hpt).trans_eq (by
      rw [integral_add ((hf4.div_const t).const_mul (3 / 4)) (integrable_const _),
        integral_const_mul, integral_div, integral_const, probReal_univ, one_smul])
  have hAt : A / t = t ^ 3 := (div_eq_iff ht.ne').mpr (by rw [← ht4]; ring)
  have hle2 : (3 / 4) * ((∫ ω, f ω ^ 4 ∂P) / t) + (1 / 4) * t ^ 3 ≤
      (3 / 4) * (A / t) + (1 / 4) * t ^ 3 := by gcongr
  rw [hAt] at hle2; linarith [ht3]

private lemma integral_mul_eq_zero_of_sq_integrable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {Y W : Ω → ℝ}
    (hY_m : Measurable[m] Y) (hY2 : Integrable (fun ω ↦ Y ω ^ 2) P)
    (hW_m : Measurable[mΩ] W) (hW2 : Integrable (fun ω ↦ W ω ^ 2) P)
    (horth : ∀ Z : Ω → ℝ, Measurable[m] Z → (∃ B, ∀ ω, |Z ω| ≤ B) → ∫ ω, Z ω * W ω ∂P = 0) :
    Integrable (fun ω ↦ Y ω * W ω) P ∧ ∫ ω, Y ω * W ω ∂P = 0 := by
  have hY_meas : Measurable[mΩ] Y := hY_m.mono hm le_rfl
  have hdom : Integrable (fun ω ↦ (Y ω ^ 2 + W ω ^ 2) / 2) P := (hY2.add hW2).div_const 2
  refine ⟨hdom.mono' (hY_meas.mul hW_m).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_nonneg (|Y ω| - |W ω|), sq_abs (Y ω), sq_abs (W ω)]), ?_⟩
  let f : ℕ → Ω → ℝ := fun n ω ↦ max (-(n : ℝ)) (min (n : ℝ) (Y ω)) * W ω
  have hclamp : ∀ (n : ℕ) (x : ℝ), |max (-(n : ℝ)) (min (n : ℝ) x)| ≤ |x| := fun n x ↦
    abs_le.mpr ⟨le_max_of_le_right (le_min (by linarith [Nat.cast_nonneg (α := ℝ) n, abs_nonneg x])
      (neg_abs_le x)), max_le (by linarith [Nat.cast_nonneg (α := ℝ) n, abs_nonneg x])
      ((min_le_right _ _).trans (le_abs_self x))⟩
  have hf_meas : ∀ n, @AEStronglyMeasurable Ω ℝ _ mΩ _ (f n) P := fun n ↦
    (((@measurable_const _ _ _ mΩ _).max
      ((@measurable_const _ _ _ mΩ _).min hY_meas)).mul hW_m).aestronglyMeasurable
  have hf_bd : ∀ n, ∀ᵐ ω ∂P, ‖f n ω‖ ≤ (Y ω ^ 2 + W ω ^ 2) / 2 := fun n ↦
    Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      have := mul_le_mul_of_nonneg_right (hclamp n (Y ω)) (abs_nonneg (W ω))
      nlinarith [sq_nonneg (|Y ω| - |W ω|), sq_abs (Y ω), sq_abs (W ω)]
  have hf_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ f n ω) atTop (𝓝 (Y ω * W ω)) :=
    Eventually.of_forall fun ω ↦ by
      obtain ⟨N, hN⟩ := exists_nat_gt |Y ω|; refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have hle : |Y ω| ≤ (n : ℝ) := le_trans hN.le (by exact_mod_cast hn)
      simp only [f, min_eq_right ((le_abs_self _).trans hle),
        max_eq_right (show -(n : ℝ) ≤ Y ω by linarith [neg_abs_le (Y ω)])]
  have h0 : ∀ n, ∫ ω, f n ω ∂P = 0 := fun n ↦ horth (fun ω ↦ max (-(n : ℝ)) (min (n : ℝ) (Y ω)))
    ((@measurable_const _ _ _ m _).max ((@measurable_const _ _ _ m _).min hY_m))
    ⟨(n : ℝ), fun ω ↦ abs_le.mpr ⟨le_max_left _ _,
      max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (min_le_left _ _)⟩⟩
  have ht := tendsto_integral_of_dominated_convergence (fun ω ↦ (Y ω ^ 2 + W ω ^ 2) / 2)
    hf_meas hdom hf_bd hf_lim
  simp_rw [h0] at ht; exact tendsto_nhds_unique ht tendsto_const_nhds

theorem integral_sq_sum_martingale_eq {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    (ℱ : Filtration ℕ mΩ) (S : ℕ → Ω → ℝ) (w : ℕ → ℝ) (hS_F : ∀ k, Measurable[ℱ (k + 1)] (S k))
    (hS2 : ∀ k, Integrable (fun ω ↦ S k ω ^ 2) P)
    (horth : ∀ k (Z : Ω → ℝ), Measurable[ℱ k] Z → (∃ B, ∀ ω, |Z ω| ≤ B) → ∫ ω, Z ω * S k ω ∂P = 0)
    (n : ℕ) :
    Integrable (fun ω ↦ (∑ k ∈ Finset.range n, w k * S k ω) ^ 2) P ∧
    ∫ ω, (∑ k ∈ Finset.range n, w k * S k ω) ^ 2 ∂P =
      ∑ k ∈ Finset.range n, w k ^ 2 * ∫ ω, S k ω ^ 2 ∂P := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hY_F : Measurable[ℱ n] (fun ω ↦ ∑ k ∈ Finset.range n, w k * S k ω) := by
      let _ : MeasurableSpace Ω := ℱ n
      exact Finset.measurable_sum (Finset.range n) fun k hk ↦
        ((hS_F k).mono (ℱ.mono (Finset.mem_range.mp hk)) le_rfl).const_mul (w k)
    obtain ⟨hcr_i, hcr_0⟩ := integral_mul_eq_zero_of_sq_integrable (ℱ.le n) hY_F ih.1
      ((hS_F n).mono (ℱ.le (n + 1)) le_rfl) (hS2 n) (horth n)
    have h2c := hcr_i.const_mul (2 * w n); have ht_i := (hS2 n).const_mul (w n ^ 2)
    have hexp : (fun ω ↦ (∑ k ∈ Finset.range (n + 1), w k * S k ω) ^ 2) = fun ω ↦
        (∑ k ∈ Finset.range n, w k * S k ω) ^ 2 +
          (2 * w n) * ((∑ k ∈ Finset.range n, w k * S k ω) * S n ω) + w n ^ 2 * S n ω ^ 2 :=
      funext fun ω ↦ by rw [Finset.sum_range_succ]; ring
    rw [hexp]; refine ⟨(ih.1.add h2c).add ht_i, ?_⟩
    have s1 := integral_add (ih.1.add h2c) ht_i; have s2 := integral_add ih.1 h2c
    simp only [Pi.add_apply] at s1 s2
    rw [s1, s2, integral_const_mul, hcr_0, mul_zero, add_zero, integral_const_mul, ih.2,
      Finset.sum_range_succ]

/-! ### 2. Unified One-Step Moment Recursions and Overlap Moment Bounds -/

private lemma step_sq_ptwise {r m R qm qr α β d : ℝ} (hβ : 0 < β) (hd1 : 1 ≤ d) (hr : |r| ≤ 1)
    (hm : |m| ≤ qm) (hR : |R| ≤ qr) :
    ((1 + α / d) * r - β * r ^ 3 / d + m / d + R / d ^ 2) ^ 2 ≤
      (1 + 2 * α / d) * r ^ 2 + (2 / d) * (r * m) +
        (3 * (|α| + β) ^ 2 + 3 * qm ^ 2 + 2 * qr + 3 * qr ^ 2) / d ^ 2 := by
  have hd : 0 < d := by linarith
  have hr2 : r ^ 2 ≤ 1 := by nlinarith [sq_abs r, abs_nonneg r]
  have hdrift : |r * (α - β * r ^ 2)| ≤ |α| + β := by
    rw [abs_mul]
    have hsub : |α - β * r ^ 2| ≤ |α| + β := (abs_sub _ _).trans (by
      rw [abs_mul, abs_of_pos hβ, abs_of_nonneg (sq_nonneg r)]
      linarith [mul_le_of_le_one_right hβ.le hr2])
    exact (mul_le_mul hr hsub (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hRd : |R / d| ≤ qr := by
    rw [abs_div, abs_of_pos hd]; exact (div_le_self (abs_nonneg _) hd1).trans hR
  set u := r * (α - β * r ^ 2) + m + R / d
  have hu2 : u ^ 2 ≤ 3 * ((|α| + β) ^ 2 + qm ^ 2 + qr ^ 2) := by
    have ha := pow_le_pow_left₀ (abs_nonneg _) hdrift 2
    have hb := pow_le_pow_left₀ (abs_nonneg _) hm 2
    have hc := pow_le_pow_left₀ (abs_nonneg _) hRd 2
    rw [sq_abs] at ha hb hc; linarith [add_three_sq_le (r * (α - β * r ^ 2)) m (R / d)]
  have hrR : 2 * r * R ≤ 2 * qr := by
    have h1 : r * R ≤ |r| * |R| := (le_abs_self _).trans (by rw [abs_mul])
    linarith [mul_le_mul hr hR (abs_nonneg _) zero_le_one]
  have hβ4 : 0 ≤ 2 * β * r ^ 4 / d := by positivity
  have hexp : ((1 + α / d) * r - β * r ^ 3 / d + m / d + R / d ^ 2) ^ 2 =
      (1 + 2 * α / d) * r ^ 2 - 2 * β * r ^ 4 / d + (2 / d) * (r * m) +
        (2 * r * R + u ^ 2) / d ^ 2 := by dsimp only [u]; field_simp [hd.ne']; ring
  rw [hexp]
  have hdiv := div_le_div_of_nonneg_right
    (show 2 * r * R + u ^ 2 ≤ 3 * (|α| + β) ^ 2 + 3 * qm ^ 2 + 2 * qr + 3 * qr ^ 2 by linarith)
    (sq_nonneg d)
  linarith

private lemma step_pow_four_ptwise {r m R qm qr α β d : ℝ} (hβ : 0 < β) (hd1 : 1 ≤ d)
    (hr : |r| ≤ 1) (hm : |m| ≤ qm) (hR : |R| ≤ qr) :
    ((1 + α / d) * r - β * r ^ 3 / d + m / d + R / d ^ 2) ^ 4 ≤
      (1 + 4 * α / d) * r ^ 4 + (4 / d) * (r ^ 3 * m) +
        (18 * (|α| + β) ^ 2 * r ^ 2 + 18 * (r ^ 2 * qm ^ 2) + 4 * (r ^ 2 * qr)) / d ^ 2 +
        (4 + 135 * (|α| + β) ^ 4 + 135 * qm ^ 4 + 135 * qr ^ 4 + 18 * qr ^ 2) / d ^ 3 := by
  have hd : 0 < d := by linarith
  have hr2 : r ^ 2 ≤ 1 := by nlinarith [sq_abs r, abs_nonneg r]
  have hdrift : |r * (α - β * r ^ 2)| ≤ |α| + β := by
    rw [abs_mul]
    have hsub : |α - β * r ^ 2| ≤ |α| + β := (abs_sub _ _).trans (by
      rw [abs_mul, abs_of_pos hβ, abs_of_nonneg (sq_nonneg r)]
      linarith [mul_le_of_le_one_right hβ.le hr2])
    exact (mul_le_mul hr hsub (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hRd : |R / d| ≤ qr := by
    rw [abs_div, abs_of_pos hd]; exact (div_le_self (abs_nonneg _) hd1).trans hR
  set v := r * (α - β * r ^ 2) + m + R / d
  have hv4 : v ^ 4 ≤ 27 * ((|α| + β) ^ 4 + qm ^ 4 + qr ^ 4) := by
    rw [show v ^ 4 = |v| ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
    have hv_abs : |v| ≤ (|α| + β) + qm + qr :=
      (abs_add_le _ _).trans (by linarith [abs_add_le (r * (α - β * r ^ 2)) m])
    exact (pow_le_pow_left₀ (abs_nonneg _) hv_abs 4).trans (add_three_pow_four_le _ _ _)
  have hv2 : v ^ 2 ≤ 3 * ((|α| + β) ^ 2 + qm ^ 2 + qr ^ 2 / d ^ 2) := by
    have ha := pow_le_pow_left₀ (abs_nonneg _) hdrift 2
    have hb := pow_le_pow_left₀ (abs_nonneg _) hm 2
    have hc : (R / d) ^ 2 ≤ qr ^ 2 / d ^ 2 := by rw [div_pow, ← sq_abs R]; gcongr
    rw [sq_abs] at ha hb; linarith [add_three_sq_le (r * (α - β * r ^ 2)) m (R / d)]
  have hr3R : 4 * r ^ 3 * R ≤ 4 * (r ^ 2 * qr) := by
    have h1 : r ^ 3 * R ≤ r ^ 2 * |r| * |R| := (le_abs_self _).trans_eq (by
      rw [abs_mul, show r ^ 3 = r ^ 2 * r by ring, abs_mul, abs_of_nonneg (sq_nonneg r)])
    have h2 : r ^ 2 * |r| * |R| ≤ r ^ 2 * 1 * qr := by gcongr
    linarith
  have h6r2v2 : 6 * r ^ 2 * v ^ 2 / d ^ 2 ≤
      (18 * (|α| + β) ^ 2 * r ^ 2 + 18 * (r ^ 2 * qm ^ 2)) / d ^ 2 + 18 * qr ^ 2 / d ^ 3 := by
    have h1 : 6 * r ^ 2 * v ^ 2 ≤ 18 * (|α| + β) ^ 2 * r ^ 2 + 18 * (r ^ 2 * qm ^ 2) +
        18 * r ^ 2 * qr ^ 2 / d ^ 2 :=
      (mul_le_mul_of_nonneg_left hv2 (by positivity : 0 ≤ 6 * r ^ 2)).trans_eq (by ring)
    have hlast : 18 * r ^ 2 * qr ^ 2 / d ^ 4 ≤ 18 * qr ^ 2 / d ^ 3 :=
      (by gcongr : 18 * r ^ 2 * qr ^ 2 / d ^ 4 ≤ 18 * 1 * qr ^ 2 / d ^ 4).trans (by
        rw [mul_one]; exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ hd1 (by norm_num)))
    have hdiv := div_le_div_of_nonneg_right h1 (sq_nonneg d)
    linarith [show (18 * (|α| + β) ^ 2 * r ^ 2 + 18 * (r ^ 2 * qm ^ 2) +
        18 * r ^ 2 * qr ^ 2 / d ^ 2) / d ^ 2 =
      (18 * (|α| + β) ^ 2 * r ^ 2 + 18 * (r ^ 2 * qm ^ 2)) / d ^ 2 +
        18 * r ^ 2 * qr ^ 2 / d ^ 4 by ring]
  have h4rv3 : 4 * r * v ^ 3 / d ^ 3 + v ^ 4 / d ^ 4 ≤ (4 + 5 * v ^ 4) / d ^ 3 := by
    have hc : r * v ^ 3 ≤ 1 + v ^ 4 := by
      have h1 : r * v ^ 3 ≤ |r| * |v| ^ 3 := (le_abs_self _).trans_eq (by rw [abs_mul, abs_pow])
      have h2 : |r| * |v| ^ 3 ≤ 1 * |v| ^ 3 := by gcongr
      have h3 : |v| ^ 3 ≤ 1 + |v| ^ 4 := by
        by_cases h : |v| ≤ 1
        · linarith [show |v| ^ 3 ≤ 1 by
            simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) h 3,
            pow_nonneg (abs_nonneg v) 4]
        · nlinarith [pow_nonneg (abs_nonneg v) 2, pow_nonneg (abs_nonneg v) 3]
      have h4eq : v ^ 4 = |v| ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
      linarith
    have hv4d : v ^ 4 / d ^ 4 ≤ v ^ 4 / d ^ 3 := div_le_div_of_nonneg_left (by positivity)
      (by positivity) (pow_le_pow_right₀ hd1 (by norm_num))
    have h1 := div_le_div_of_nonneg_right (show 4 * r * v ^ 3 ≤ 4 + 4 * v ^ 4 by linarith)
      (by positivity : 0 ≤ d ^ 3)
    linarith [show (4 + 5 * v ^ 4) / d ^ 3 = (4 + 4 * v ^ 4) / d ^ 3 + v ^ 4 / d ^ 3 by ring]
  have hβ6 : 0 ≤ 4 * β * r ^ 6 / d := by positivity
  have hexp : ((1 + α / d) * r - β * r ^ 3 / d + m / d + R / d ^ 2) ^ 4 =
      (1 + 4 * α / d) * r ^ 4 - 4 * β * r ^ 6 / d + (4 / d) * (r ^ 3 * m) +
        4 * r ^ 3 * R / d ^ 2 + 6 * r ^ 2 * v ^ 2 / d ^ 2 +
        4 * r * v ^ 3 / d ^ 3 + v ^ 4 / d ^ 4 := by dsimp only [v]; field_simp [hd.ne']; ring
  rw [hexp]
  have h4R_div : 4 * r ^ 3 * R / d ^ 2 ≤ 4 * (r ^ 2 * qr) / d ^ 2 := by gcongr
  have hv4_div : (4 + 5 * v ^ 4) / d ^ 3 + 18 * qr ^ 2 / d ^ 3 ≤
      (4 + 135 * (|α| + β) ^ 4 + 135 * qm ^ 4 + 135 * qr ^ 4 + 18 * qr ^ 2) / d ^ 3 := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  linarith [show (18 * (|α| + β) ^ 2 * r ^ 2 + 18 * (r ^ 2 * qm ^ 2) + 4 * (r ^ 2 * qr)) / d ^ 2 =
    (18 * (|α| + β) ^ 2 * r ^ 2 + 18 * (r ^ 2 * qm ^ 2)) / d ^ 2 + 4 * (r ^ 2 * qr) / d ^ 2 by ring]

private lemma step_moments_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {d : ℕ} (hd : 2 ≤ d)
    {α β CM2 CM4 CR1 CR2 CR4 : ℝ} (hβ : 0 < β) {ρ M R QM QR : ℕ → Ω → ℝ}
    (hρ_F : ∀ k, Measurable[ℱ k] (ρ k)) (hρ_le : ∀ k ω, |ρ k ω| ≤ 1)
    (hM_m : ∀ k, Measurable[mΩ] (M k))
    (hM_env : ∀ k ω, |M k ω| ≤ QM k ω) (hR_env : ∀ k ω, |R k ω| ≤ QR k ω)
    (hrec : ∀ k ω, ρ (k + 1) ω = (1 + α / (d : ℝ)) * ρ k ω - β * ρ k ω ^ 3 / (d : ℝ) +
      M k ω / (d : ℝ) + R k ω / (d : ℝ) ^ 2)
    (horth : ∀ k (Z : Ω → ℝ), Measurable[ℱ k] Z → (∃ B, ∀ ω, |Z ω| ≤ B) → ∫ ω, Z ω * M k ω ∂P = 0)
    (hind_QM : ∀ k, IndepFun (fun ω ↦ ρ k ω ^ 2) (fun ω ↦ QM k ω ^ 2) P)
    (hind_QR : ∀ k, IndepFun (fun ω ↦ ρ k ω ^ 2) (QR k) P)
    (hQM2 : ∀ k, Integrable (fun ω ↦ QM k ω ^ 2) P ∧ ∫ ω, QM k ω ^ 2 ∂P ≤ CM2)
    (hQM4 : ∀ k, Integrable (fun ω ↦ QM k ω ^ 4) P ∧ ∫ ω, QM k ω ^ 4 ∂P ≤ CM4)
    (hQR1 : ∀ k, Integrable (QR k) P ∧ ∫ ω, QR k ω ∂P ≤ CR1)
    (hQR2 : ∀ k, Integrable (fun ω ↦ QR k ω ^ 2) P ∧ ∫ ω, QR k ω ^ 2 ∂P ≤ CR2)
    (hQR4 : ∀ k, Integrable (fun ω ↦ QR k ω ^ 4) P ∧ ∫ ω, QR k ω ^ 4 ∂P ≤ CR4) (k : ℕ) :
    (∫ ω, ρ (k + 1) ω ^ 2 ∂P ≤ (1 + 2 * α / (d : ℝ)) * (∫ ω, ρ k ω ^ 2 ∂P) +
      (3 * (|α| + β) ^ 2 + 3 * CM2 + 2 * CR1 + 3 * CR2) / (d : ℝ) ^ 2) ∧
    (∫ ω, ρ (k + 1) ω ^ 4 ∂P ≤ (1 + 4 * α / (d : ℝ)) * (∫ ω, ρ k ω ^ 4 ∂P) +
      (18 * (|α| + β) ^ 2 + 18 * CM2 + 4 * CR1) * (∫ ω, ρ k ω ^ 2 ∂P) / (d : ℝ) ^ 2 +
      (4 + 135 * ((|α| + β) ^ 4 + CM4 + CR4) + 18 * CR2) / (d : ℝ) ^ 3) := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hρ_m : ∀ j, Measurable[mΩ] (ρ j) := fun j ↦ (hρ_F j).mono (ℱ.le j) le_rfl
  have hρ2 : ∀ j, Integrable (fun ω ↦ ρ j ω ^ 2) P :=
    fun j ↦ integrable_pow_of_abs_le_one (hρ_m j) (hρ_le j) 2
  have hρ4 : ∀ j, Integrable (fun ω ↦ ρ j ω ^ 4) P :=
    fun j ↦ integrable_pow_of_abs_le_one (hρ_m j) (hρ_le j) 4
  have hmulM_i : ∀ m, Integrable (fun ω ↦ ρ k ω ^ m * M k ω) P := fun m ↦
    ((integrable_const (1 : ℝ)).add (hQM2 k).1).mono'
      (((hρ_m k).pow_const m).mul (hM_m k)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, Pi.add_apply]
        have hrm : |ρ k ω| ^ m ≤ 1 := by
          simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hρ_le k ω) m
        have := mul_le_mul hrm (hM_env k ω) (abs_nonneg _) zero_le_one
        nlinarith [sq_nonneg (QM k ω - 1), (abs_nonneg (M k ω)).trans (hM_env k ω)])
  constructor
  · have hρM_0 : ∫ ω, ρ k ω * M k ω ∂P = 0 := horth k (ρ k) (hρ_F k) ⟨1, hρ_le k⟩
    have h1i := (hρ2 k).const_mul (1 + 2 * α / (d : ℝ))
    have h2i : Integrable (fun ω ↦ (2 / (d : ℝ)) * (ρ k ω * M k ω)) P :=
      (by simpa only [pow_one] using hmulM_i 1 : Integrable (fun ω ↦ ρ k ω * M k ω) P).const_mul _
    have hci : Integrable (fun _ : Ω ↦ 3 * (|α| + β) ^ 2) P := integrable_const _
    have hqi := (hQM2 k).1.const_mul 3; have hr1i := (hQR1 k).1.const_mul 2
    have hr2i := (hQR2 k).1.const_mul 3; have hnum := ((hci.add hqi).add hr1i).add hr2i
    have hint := integral_mono (hρ2 (k + 1)) ((h1i.add h2i).add (hnum.div_const ((d : ℝ) ^ 2)))
      fun ω ↦ by rw [hrec k ω]; exact step_sq_ptwise hβ hd1 (hρ_le k ω) (hM_env k ω) (hR_env k ω)
    have s1 := integral_add ((hci.add hqi).add hr1i) hr2i
    have s2 := integral_add (hci.add hqi) hr1i; have s3 := integral_add hci hqi
    have t1 := integral_add (h1i.add h2i) (hnum.div_const ((d : ℝ) ^ 2))
    have t2 := integral_add h1i h2i; simp only [Pi.add_apply] at hint s1 s2 s3 t1 t2
    rw [t1, t2, integral_const_mul, integral_const_mul, hρM_0, mul_zero, add_zero, integral_div,
      s1, s2, s3, integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
      integral_const_mul] at hint
    have hfin := div_le_div_of_nonneg_right (show 3 * (|α| + β) ^ 2 + 3 * (∫ ω, QM k ω ^ 2 ∂P) +
      2 * (∫ ω, QR k ω ∂P) + 3 * (∫ ω, QR k ω ^ 2 ∂P) ≤
      3 * (|α| + β) ^ 2 + 3 * CM2 + 2 * CR1 + 3 * CR2 by linarith [(hQM2 k).2, (hQR1 k).2,
        (hQR2 k).2]) (sq_nonneg (d : ℝ))
    linarith [hint, hfin]
  · have hρ3M_0 : ∫ ω, ρ k ω ^ 3 * M k ω ∂P = 0 :=
      horth k (fun ω ↦ ρ k ω ^ 3) ((hρ_F k).pow_const 3) ⟨1, fun ω ↦ by
        rw [abs_pow]; simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hρ_le k ω) 3⟩
    have hρ2QM_eq := (hind_QM k).integral_fun_mul_eq_mul_integral (hρ2 k).aestronglyMeasurable
      (hQM2 k).1.aestronglyMeasurable
    have hρ2QR_eq := (hind_QR k).integral_fun_mul_eq_mul_integral (hρ2 k).aestronglyMeasurable
      (hQR1 k).1.aestronglyMeasurable
    have g2a := (hρ2 k).const_mul (18 * (|α| + β) ^ 2)
    have g2b := ((hind_QM k).integrable_mul (hρ2 k) (hQM2 k).1).const_mul 18
    have g2c := ((hind_QR k).integrable_mul (hρ2 k) (hQR1 k).1).const_mul 4
    have g3a : Integrable (fun _ : Ω ↦ 4 + 135 * (|α| + β) ^ 4) P := integrable_const _
    have g3b := (hQM4 k).1.const_mul 135; have g3c := (hQR4 k).1.const_mul 135
    have g3d := (hQR2 k).1.const_mul 18
    have hg2 := (g2a.add g2b).add g2c; have hg3 := ((g3a.add g3b).add g3c).add g3d
    have f1i := (hρ4 k).const_mul (1 + 4 * α / (d : ℝ))
    have f2i := (hmulM_i 3).const_mul (4 / (d : ℝ))
    have hint := integral_mono (hρ4 (k + 1))
      (((f1i.add f2i).add (hg2.div_const ((d : ℝ) ^ 2))).add (hg3.div_const ((d : ℝ) ^ 3)))
      fun ω ↦ by
        rw [hrec k ω]; exact step_pow_four_ptwise hβ hd1 (hρ_le k ω) (hM_env k ω) (hR_env k ω)
    have t1 := integral_add ((f1i.add f2i).add (hg2.div_const ((d : ℝ) ^ 2)))
      (hg3.div_const ((d : ℝ) ^ 3))
    have t2 := integral_add (f1i.add f2i) (hg2.div_const ((d : ℝ) ^ 2))
    have t3 := integral_add f1i f2i
    have u1 := integral_add (g2a.add g2b) g2c; have u2 := integral_add g2a g2b
    have v1 := integral_add ((g3a.add g3b).add g3c) g3d
    have v2 := integral_add (g3a.add g3b) g3c; have v3 := integral_add g3a g3b
    simp only [Pi.add_apply, Pi.mul_apply] at hint t1 t2 t3 u1 u2 v1 v2 v3
    rw [t1, t2, t3, integral_const_mul, integral_const_mul, hρ3M_0, mul_zero, add_zero,
      integral_div, integral_div, u1, u2, v1, v2, v3, integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, hρ2QM_eq, hρ2QR_eq] at hint
    have hb2_eq : 18 * (|α| + β) ^ 2 * (∫ ω, ρ k ω ^ 2 ∂P) +
        18 * ((∫ ω, ρ k ω ^ 2 ∂P) * ∫ ω, QM k ω ^ 2 ∂P) +
        4 * ((∫ ω, ρ k ω ^ 2 ∂P) * ∫ ω, QR k ω ∂P) =
        (18 * (|α| + β) ^ 2 + 18 * (∫ ω, QM k ω ^ 2 ∂P) + 4 * (∫ ω, QR k ω ∂P)) *
          (∫ ω, ρ k ω ^ 2 ∂P) := by ring
    have hb2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show 18 * (|α| + β) ^ 2 + 18 * (∫ ω, QM k ω ^ 2 ∂P) + 4 * (∫ ω, QR k ω ∂P) ≤
        18 * (|α| + β) ^ 2 + 18 * CM2 + 4 * CR1 by linarith [(hQM2 k).2, (hQR1 k).2])
      (integral_nonneg (μ := P) fun ω ↦ sq_nonneg (ρ k ω))) (sq_nonneg (d : ℝ))
    have hb3 := div_le_div_of_nonneg_right (show 4 + 135 * (|α| + β) ^ 4 +
      135 * (∫ ω, QM k ω ^ 4 ∂P) + 135 * (∫ ω, QR k ω ^ 4 ∂P) + 18 * (∫ ω, QR k ω ^ 2 ∂P) ≤
      4 + 135 * ((|α| + β) ^ 4 + CM4 + CR4) + 18 * CR2 by
        linarith [(hQM4 k).2, (hQR2 k).2, (hQR4 k).2]) (pow_nonneg hd_pos.le 3)
    rw [hb2_eq] at hint; linarith [hint, hb2, hb3]

private lemma measurable_overlap_sf (sph : Bool) {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (δ : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d)) {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hv : Measurable vHat₀) (hX : ∀ j, Measurable (X j))
    (k : ℕ) : Measurable[streamingFiltration vHat₀ X hv hX k] (fun ω ↦
      if sph then sphericalOjaOverlap δ v₀ (vHat₀ ω) (fun j ↦ X j ω) k
      else ojaOverlap δ v₀ (vHat₀ ω) (fun j ↦ X j ω) k) := by
  have hm_iter : Measurable[streamingFiltration vHat₀ X hv hX k] (fun ω ↦
      if sph then sphericalOjaIterate δ (vHat₀ ω) (fun j ↦ X j ω) k
      else ojaIterate δ (vHat₀ ω) (fun j ↦ X j ω) k) := by
    cases sph
    · simpa only [Bool.false_eq_true, ↓reduceIte] using
        measurable_ojaIterate_streamingFiltration δ vHat₀ X hv hX k
    · simpa only [↓reduceIte] using
        measurable_sphericalOjaIterate_streamingFiltration δ vHat₀ X hv hX k
  have hEq : (fun ω ↦ if sph then sphericalOjaOverlap δ v₀ (vHat₀ ω) (fun j ↦ X j ω) k
      else ojaOverlap δ v₀ (vHat₀ ω) (fun j ↦ X j ω) k) = fun ω ↦
      ⟪((if sph then sphericalOjaIterate δ (vHat₀ ω) (fun j ↦ X j ω) k
        else ojaIterate δ (vHat₀ ω) (fun j ↦ X j ω) k :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : EuclideanSpace ℝ (Fin d)), v₀⟫ := by
    ext ω; cases sph <;> simp only [Bool.false_eq_true, ↓reduceIte, ojaOverlap_def,
      sphericalOjaOverlap_def]
  rw [hEq]
  let _ : MeasurableSpace Ω := streamingFiltration vHat₀ X hv hX k
  exact continuous_inner.measurable.comp
    ((continuous_subtype_val.measurable.comp hm_iter).prodMk measurable_const)

private lemma abs_variant_overlap_le_one (sph : Bool) {d : ℕ} (δ : ℝ)
    {v₀ : EuclideanSpace ℝ (Fin d)} (hv₀ : ‖v₀‖ = 1)
    (vHat₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (X : ℕ → EuclideanSpace ℝ (Fin d))
    (k : ℕ) : |if sph then sphericalOjaOverlap δ v₀ vHat₀ X k else ojaOverlap δ v₀ vHat₀ X k| ≤ 1 :=
  by cases sph
     · exact abs_ojaOverlap_le_one δ hv₀ vHat₀ X k
     · exact abs_sphericalOjaOverlap_le_one δ hv₀ vHat₀ X k

private lemma init_variant_moments (sph : Bool) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} (hd : 2 ≤ d) (δ : ℝ) {v₀ : EuclideanSpace ℝ (Fin d)}
    (hv₀ : ‖v₀‖ = 1) {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hvl : HasLaw vHat₀ (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    (∫ ω, (if sph then sphericalOjaOverlap δ v₀ (vHat₀ ω) (fun j ↦ X j ω) 0
      else ojaOverlap δ v₀ (vHat₀ ω) (fun j ↦ X j ω) 0) ^ 2 ∂P = 1 / (d : ℝ)) ∧
    (∫ ω, (if sph then sphericalOjaOverlap δ v₀ (vHat₀ ω) (fun j ↦ X j ω) 0
      else ojaOverlap δ v₀ (vHat₀ ω) (fun j ↦ X j ω) 0) ^ 4 ∂P ≤ 3 / (d : ℝ) ^ 2) := by
  cases sph
  · exact ⟨by simpa only [Bool.false_eq_true, ↓reduceIte, ojaOverlap_def, ojaIterate_zero] using
        integral_sq_init_overlap hd hv₀ hvl,
      by simpa only [Bool.false_eq_true, ↓reduceIte, ojaOverlap_def, ojaIterate_zero] using
        integral_pow_four_init_overlap_le hd hv₀ hvl⟩
  · exact ⟨by simpa only [↓reduceIte, sphericalOjaOverlap_def, sphericalOjaIterate_zero] using
        integral_sq_init_overlap hd hv₀ hvl,
      by simpa only [↓reduceIte, sphericalOjaOverlap_def, sphericalOjaIterate_zero] using
        integral_pow_four_init_overlap_le hd hv₀ hvl⟩

theorem measurable_sphericalOjaMartingaleEnv (θ δ : ℝ) :
    Measurable fun p : ℝ × ℝ × ℝ ↦ sphericalOjaMartingaleEnv θ δ p.1 p.2.1 p.2.2 := by
  have hEq : (fun p : ℝ × ℝ × ℝ ↦ sphericalOjaMartingaleEnv θ δ p.1 p.2.1 p.2.2) =
      fun p ↦ |δ| * (p.1 ^ 2 + p.1 * p.2.1 + (p.1 + p.2.1) ^ 2 + 2 * (θ ^ 2 + 1)) +
        δ ^ 2 * ((p.1 + p.2.1) ^ 2 * p.2.2 + (θ ^ 2 + 1)) / 2 :=
    funext fun p ↦ sphericalOjaMartingaleEnv_def θ δ p.1 p.2.1 p.2.2
  rw [hEq]; fun_prop

private lemma measurable_sphericalOjaRemainderEnv (θ δ : ℝ) :
    Measurable fun p : ℝ × ℝ × ℝ ↦ sphericalOjaRemainderEnv θ δ p.1 p.2.1 p.2.2 := by
  have hEq : (fun p : ℝ × ℝ × ℝ ↦ sphericalOjaRemainderEnv θ δ p.1 p.2.1 p.2.2) =
      fun p ↦ δ ^ 2 / 2 * (p.1 + p.2.1) ^ 2 * (p.1 ^ 2 + p.2.1 ^ 2) + δ ^ 2 * (θ ^ 2 + 1) +
        |δ| ^ 3 / 2 * (p.1 + p.2.1) ^ 3 * (2 * p.1 + p.2.1) * (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2) +
        (1 + |δ| * (p.1 + p.2.1) * (2 * p.1 + p.2.1)) *
          (δ ^ 4 * (p.1 + p.2.1) ^ 4 * (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2) ^ 2) :=
    funext fun p ↦ sphericalOjaRemainderEnv_def θ δ p.1 p.2.1 p.2.2
  rw [hEq]; fun_prop

private lemma variant_step_bounds (sph : Bool) {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ) :
    ∃ C₀ > 0, ∃ C₁ > 0, ∃ C₂ > 0,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
        (_hd : 2 ≤ d) {v₀ : EuclideanSpace ℝ (Fin d)}, ‖v₀‖ = 1 →
        ∀ {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
          {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}, Measurable vHat₀ → (∀ j, Measurable (X j)) →
        iIndepFun X P → IndepFun vHat₀ (fun ω j ↦ X j ω) P →
        (∀ j, HasLaw (X j) (multivariateGaussian 0 (spikedCov θ v₀)) P) → ∀ k : ℕ,
        let ρ := fun j ω ↦ if sph then sphericalOjaOverlap δ v₀ (vHat₀ ω) (fun i ↦ X i ω) j
          else ojaOverlap δ v₀ (vHat₀ ω) (fun i ↦ X i ω) j
        (∫ ω, ρ (k + 1) ω ^ 2 ∂P ≤
          (1 + 2 * alpha θ δ / (d : ℝ)) * (∫ ω, ρ k ω ^ 2 ∂P) + C₀ / (d : ℝ) ^ 2) ∧
        (∫ ω, ρ (k + 1) ω ^ 4 ∂P ≤
          (1 + 4 * alpha θ δ / (d : ℝ)) * (∫ ω, ρ k ω ^ 4 ∂P) +
          C₁ * (∫ ω, ρ k ω ^ 2 ∂P) / (d : ℝ) ^ 2 + C₂ / (d : ℝ) ^ 3) := by
  cases sph
  · obtain ⟨CM2, hCM2p, hCM2⟩ := ojaMartingaleEnv_moment_bound.{u} θ δ 2
    obtain ⟨CM4, hCM4p, hCM4⟩ := ojaMartingaleEnv_moment_bound.{u} θ δ 4
    obtain ⟨CR1, hCR1p, hCR1⟩ := ojaRemainderEnv_moment_bound.{u} θ δ 1
    obtain ⟨CR2, hCR2p, hCR2⟩ := ojaRemainderEnv_moment_bound.{u} θ δ 2
    obtain ⟨CR4, hCR4p, hCR4⟩ := ojaRemainderEnv_moment_bound.{u} θ δ 4
    refine ⟨3 * (|alpha θ δ| + beta θ δ) ^ 2 + 3 * CM2 + 2 * CR1 + 3 * CR2, by positivity,
      18 * (|alpha θ δ| + beta θ δ) ^ 2 + 18 * CM2 + 4 * CR1, by positivity,
      4 + 135 * ((|alpha θ δ| + beta θ δ) ^ 4 + CM4 + CR4) + 18 * CR2, by positivity, ?_⟩
    intro Ω _ P _ d hd v₀ hv₀ vHat₀ X hvm hXm hXi hv0i hXl k
    let ℱ := streamingFiltration vHat₀ X hvm hXm
    have hq : Measurable fun q : ℝ × ℝ × ℝ ↦ (|q.1|, |q.2.1|, q.2.2 / (d : ℝ)) := by fun_prop
    exact step_moments_le (ℱ := ℱ) hd (beta_pos hθ hδ)
      (fun j ↦ measurable_overlap_sf false δ v₀ hvm hXm j)
      (fun j ω ↦ abs_ojaOverlap_le_one δ hv₀ _ _ j)
      (fun j ↦ (measurable_ojaMartingaleDiff hd θ δ v₀ hvm hXm j).mono (ℱ.le _) le_rfl)
      (fun j ω ↦ abs_ojaMartingaleDiff_le hd θ δ hv₀ _ (X j ω))
      (fun j ω ↦ abs_ojaRemainder_le hd θ hδ.le hv₀ _ (X j ω))
      (fun j ω ↦ ojaOverlap_main_recursion hd θ δ v₀ (vHat₀ ω) (fun i ↦ X i ω) j)
      (fun j Z hZm hZb ↦ integral_mul_ojaMartingaleDiff_eq_zero hd θ δ hv₀ hvm hXm hXi hv0i
        (hXl j) hZm hZb)
      (fun j ↦ (indepFun_past_triple hd θ hv₀ hvm hXm hXi hv0i (hXl j)
        (measurable_ojaIterate_streamingFiltration δ vHat₀ X hvm hXm j)
        ((measurable_overlap_sf false δ v₀ hvm hXm j).pow_const 2)).comp
          measurable_id (((measurable_ojaMartingaleEnv θ δ).comp hq).pow_const 2))
      (fun j ↦ (indepFun_past_triple hd θ hv₀ hvm hXm hXi hv0i (hXl j)
        (measurable_ojaIterate_streamingFiltration δ vHat₀ X hvm hXm j)
        ((measurable_overlap_sf false δ v₀ hvm hXm j).pow_const 2)).comp
          measurable_id ((measurable_ojaRemainderEnv θ δ).comp hq))
      (fun j ↦ hCM2 hd hv₀ hvm hXm hXi hv0i j (hXl j))
      (fun j ↦ hCM4 hd hv₀ hvm hXm hXi hv0i j (hXl j))
      (fun j ↦ by simpa only [pow_one] using hCR1 hd hv₀ hvm hXm hXi hv0i j (hXl j))
      (fun j ↦ hCR2 hd hv₀ hvm hXm hXi hv0i j (hXl j))
      (fun j ↦ hCR4 hd hv₀ hvm hXm hXi hv0i j (hXl j)) k
  · obtain ⟨CM2, hCM2p, hCM2⟩ := sphericalOjaMartingaleEnv_moment_bound.{u} θ δ 2
    obtain ⟨CM4, hCM4p, hCM4⟩ := sphericalOjaMartingaleEnv_moment_bound.{u} θ δ 4
    obtain ⟨CR1, hCR1p, hCR1⟩ := sphericalOjaRemainderEnv_moment_bound.{u} θ δ 1
    obtain ⟨CR2, hCR2p, hCR2⟩ := sphericalOjaRemainderEnv_moment_bound.{u} θ δ 2
    obtain ⟨CR4, hCR4p, hCR4⟩ := sphericalOjaRemainderEnv_moment_bound.{u} θ δ 4
    refine ⟨3 * (|alpha θ δ| + beta θ δ) ^ 2 + 3 * CM2 + 2 * CR1 + 3 * CR2, by positivity,
      18 * (|alpha θ δ| + beta θ δ) ^ 2 + 18 * CM2 + 4 * CR1, by positivity,
      4 + 135 * ((|alpha θ δ| + beta θ δ) ^ 4 + CM4 + CR4) + 18 * CR2, by positivity, ?_⟩
    intro Ω _ P _ d hd v₀ hv₀ vHat₀ X hvm hXm hXi hv0i hXl k
    let ℱ := streamingFiltration vHat₀ X hvm hXm
    have hq : Measurable fun q : ℝ × ℝ × ℝ ↦ (|q.1|, |q.2.1|, q.2.2 / (d : ℝ)) := by fun_prop
    exact step_moments_le (ℱ := ℱ) hd (beta_pos hθ hδ)
      (fun j ↦ measurable_overlap_sf true δ v₀ hvm hXm j)
      (fun j ω ↦ abs_sphericalOjaOverlap_le_one δ hv₀ _ _ j)
      (fun j ↦ (measurable_sphericalOjaMartingaleDiff hd θ δ v₀ hvm hXm j).mono (ℱ.le _) le_rfl)
      (fun j ω ↦ abs_sphericalOjaMartingaleDiff_le hd θ δ hv₀ _ (X j ω))
      (fun j ω ↦ abs_sphericalOjaRemainder_le hd θ δ hv₀ _ (X j ω))
      (fun j ω ↦ sphericalOjaOverlap_main_recursion hd θ δ v₀ (vHat₀ ω) (fun i ↦ X i ω) j)
      (fun j Z hZm hZb ↦ integral_mul_sphericalOjaMartingaleDiff_eq_zero hd θ δ hv₀ hvm hXm hXi
        hv0i (hXl j) hZm hZb)
      (fun j ↦ (indepFun_past_triple hd θ hv₀ hvm hXm hXi hv0i (hXl j)
        (measurable_sphericalOjaIterate_streamingFiltration δ vHat₀ X hvm hXm j)
        ((measurable_overlap_sf true δ v₀ hvm hXm j).pow_const 2)).comp
          measurable_id (((measurable_sphericalOjaMartingaleEnv θ δ).comp hq).pow_const 2))
      (fun j ↦ (indepFun_past_triple hd θ hv₀ hvm hXm hXi hv0i (hXl j)
        (measurable_sphericalOjaIterate_streamingFiltration δ vHat₀ X hvm hXm j)
        ((measurable_overlap_sf true δ v₀ hvm hXm j).pow_const 2)).comp
          measurable_id ((measurable_sphericalOjaRemainderEnv θ δ).comp hq))
      (fun j ↦ hCM2 hd hv₀ hvm hXm hXi hv0i (hXl j))
      (fun j ↦ hCM4 hd hv₀ hvm hXm hXi hv0i (hXl j))
      (fun j ↦ by simpa only [pow_one] using hCR1 hd hv₀ hvm hXm hXi hv0i (hXl j))
      (fun j ↦ hCR2 hd hv₀ hvm hXm hXi hv0i (hXl j))
      (fun j ↦ hCR4 hd hv₀ hvm hXm hXi hv0i (hXl j)) k

private lemma variant_moments_pos (sph : Bool) {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ)
    (hδ2 : δ < 2 * θ ^ 2) :
    ∃ K₂ > 0, ∃ K₄ > 0,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
        (_hd : 2 ≤ d) {v₀ : EuclideanSpace ℝ (Fin d)}, ‖v₀‖ = 1 →
        ∀ {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
          {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}, Measurable vHat₀ →
        HasLaw vHat₀ (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P → (∀ j, Measurable (X j)) →
        iIndepFun X P → IndepFun vHat₀ (fun ω j ↦ X j ω) P →
        (∀ j, HasLaw (X j) (multivariateGaussian 0 (spikedCov θ v₀)) P) → ∀ k : ℕ,
        let ρ := fun j ω ↦ if sph then sphericalOjaOverlap δ v₀ (vHat₀ ω) (fun i ↦ X i ω) j
          else ojaOverlap δ v₀ (vHat₀ ω) (fun i ↦ X i ω) j
        (∫ ω, ρ k ω ^ 2 ∂P ≤ K₂ * Real.exp (2 * alpha θ δ * (k : ℝ) / (d : ℝ)) / (d : ℝ)) ∧
        (∫ ω, ρ k ω ^ 4 ∂P ≤ K₄ * Real.exp (4 * alpha θ δ * (k : ℝ) / (d : ℝ)) / (d : ℝ) ^ 2) ∧
        (∫ ω, |ρ k ω| ^ 3 ∂P ≤
          K₄ ^ ((3 : ℝ) / 4) * Real.exp (3 * alpha θ δ * (k : ℝ) / (d : ℝ)) /
            (d : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hα := alpha_pos hδ hδ2
  obtain ⟨C₀, hC₀, C₁, hC₁, C₂, hC₂, hstep⟩ := variant_step_bounds.{u} sph hθ hδ
  set K₂ := 1 + C₀ / (2 * alpha θ δ)
  set K₄ := 3 + C₁ * K₂ / (2 * alpha θ δ) + C₂ / (4 * alpha θ δ)
  have hK₂ : 0 < K₂ := by dsimp [K₂]; positivity
  have hK₄ : 0 < K₄ := by dsimp [K₄]; positivity
  refine ⟨K₂, hK₂, K₄, hK₄, ?_⟩
  intro Ω _ P _ d hd v₀ hv₀ vHat₀ X hvm hvl hXm hXi hv0i hXl k
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  let ρ := fun j ω ↦ if sph then sphericalOjaOverlap δ v₀ (vHat₀ ω) (fun i ↦ X i ω) j
    else ojaOverlap δ v₀ (vHat₀ ω) (fun i ↦ X i ω) j
  have hρ_m : Measurable (ρ k) := (measurable_overlap_sf sph δ v₀ hvm hXm k).mono
    ((streamingFiltration vHat₀ X hvm hXm).le k) le_rfl
  obtain ⟨h0₂, h0₄⟩ := init_variant_moments sph hd δ hv₀ hvl X
  have h2_lin : ∀ j, ∫ ω, ρ j ω ^ 2 ∂P ≤ K₂ * (1 + 2 * alpha θ δ / (d : ℝ)) ^ j / (d : ℝ) :=
    fun j ↦ by
      have h := affine_rec_pos (a := fun m ↦ ∫ ω, ρ m ω ^ 2 ∂P) (r := 1 + 2 * alpha θ δ / (d : ℝ))
        (b := C₀ / (d : ℝ) ^ 2) (by linarith [div_pos (mul_pos two_pos hα) hd_pos]) (by positivity)
        (fun m ↦ (hstep hd hv₀ hvm hXm hXi hv0i hXl m).1) j
      rw [h0₂] at h
      exact h.trans_eq (by dsimp [K₂]; field_simp [hα.ne', hd_pos.ne']; ring)
  have h2_exp : ∫ ω, ρ k ω ^ 2 ∂P ≤ K₂ * Real.exp (2 * alpha θ δ * (k : ℝ) / (d : ℝ)) / (d : ℝ) :=
    (h2_lin k).trans (by have := one_add_div_pow_le_exp (mul_pos two_pos hα) hd_pos k; gcongr)
  have h4_lin : ∫ ω, ρ k ω ^ 4 ∂P ≤ K₄ * (1 + 4 * alpha θ δ / (d : ℝ)) ^ k / (d : ℝ) ^ 2 :=
    fourth_rec_pos (μ₄ := fun m ↦ ∫ ω, ρ m ω ^ 4 ∂P) hα hd_pos hK₂.le hC₁.le hC₂.le h0₄
      (fun j ↦ (hstep hd hv₀ hvm hXm hXi hv0i hXl j).2.trans (by
        have hm : C₁ * (∫ ω, ρ j ω ^ 2 ∂P) / (d : ℝ) ^ 2 ≤
            C₁ * (K₂ * (1 + 2 * alpha θ δ / (d : ℝ)) ^ j / (d : ℝ)) / (d : ℝ) ^ 2 := by
          have := h2_lin j; gcongr
        linarith)) k
  have h4_exp : ∫ ω, ρ k ω ^ 4 ∂P ≤
      K₄ * Real.exp (4 * alpha θ δ * (k : ℝ) / (d : ℝ)) / (d : ℝ) ^ 2 :=
    h4_lin.trans (by
      have := one_add_div_pow_le_exp (mul_pos (by norm_num : (0 : ℝ) < 4) hα) hd_pos k; gcongr)
  refine ⟨h2_exp, h4_exp, (integral_abs_cube_le_of_pow_four (by positivity) hρ_m
    (integrable_pow_of_abs_le_one hρ_m (fun ω ↦ abs_variant_overlap_le_one sph δ hv₀ _ _ k) 4)
    h4_exp).trans_eq ?_⟩
  rw [Real.div_rpow (by positivity) (sq_nonneg _), Real.mul_rpow hK₄.le (Real.exp_pos _).le,
    ← Real.exp_mul, ← Real.rpow_natCast (d : ℝ) 2, ← Real.rpow_mul hd_pos.le]
  congr 1
  · congr 1; congr 1; ring
  · norm_num

private lemma variant_moments_neg (sph : Bool) {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ)
    (hδ2 : 2 * θ ^ 2 < δ) :
    ∃ K₂ > 0, ∃ K₃ > 0,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
        (_hd : 2 ≤ d) {v₀ : EuclideanSpace ℝ (Fin d)}, ‖v₀‖ = 1 →
        ∀ {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
          {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}, Measurable vHat₀ →
        HasLaw vHat₀ (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P → (∀ j, Measurable (X j)) →
        iIndepFun X P → IndepFun vHat₀ (fun ω j ↦ X j ω) P →
        (∀ j, HasLaw (X j) (multivariateGaussian 0 (spikedCov θ v₀)) P) →
        let ρ := fun j ω ↦ if sph then sphericalOjaOverlap δ v₀ (vHat₀ ω) (fun i ↦ X i ω) j
          else ojaOverlap δ v₀ (vHat₀ ω) (fun i ↦ X i ω) j
        (2 * |alpha θ δ| < (d : ℝ) → ∀ k : ℕ, ∫ ω, ρ k ω ^ 2 ∂P ≤ K₂ / (d : ℝ)) ∧
        (4 * |alpha θ δ| < (d : ℝ) → ∀ k : ℕ,
          ∫ ω, |ρ k ω| ^ 3 ∂P ≤ K₃ / (d : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hα := alpha_neg hδ hδ2; have hαa : 0 < |alpha θ δ| := abs_pos.mpr hα.ne
  obtain ⟨C₀, hC₀, C₁, hC₁, C₂, hC₂, hstep⟩ := variant_step_bounds.{u} sph hθ hδ
  set K₂ := 1 + C₀ / (2 * |alpha θ δ|); set C₄ := 3 + (C₁ * K₂ + C₂) / (4 * |alpha θ δ|)
  have hK₂ : 0 < K₂ := by dsimp [K₂]; positivity
  have hC₄ : 0 < C₄ := by dsimp [C₄]; positivity
  refine ⟨K₂, hK₂, C₄ ^ ((3 : ℝ) / 4), Real.rpow_pos_of_pos hC₄ _, ?_⟩
  intro Ω _ P _ d hd v₀ hv₀ vHat₀ X hvm hvl hXm hXi hv0i hXl
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  let ρ := fun j ω ↦ if sph then sphericalOjaOverlap δ v₀ (vHat₀ ω) (fun i ↦ X i ω) j
    else ojaOverlap δ v₀ (vHat₀ ω) (fun i ↦ X i ω) j
  obtain ⟨h0₂, h0₄⟩ := init_variant_moments sph hd δ hv₀ hvl X
  have h2_bd : 2 * |alpha θ δ| < (d : ℝ) → ∀ k, ∫ ω, ρ k ω ^ 2 ∂P ≤ K₂ / (d : ℝ) := fun hdα k ↦ by
    have h1r : 1 - (1 + 2 * alpha θ δ / (d : ℝ)) = 2 * |alpha θ δ| / (d : ℝ) := by
      rw [abs_of_neg hα]; ring
    refine affine_rec_neg (a := fun m ↦ ∫ ω, ρ m ω ^ 2 ∂P) (r := 1 + 2 * alpha θ δ / (d : ℝ))
      (b := C₀ / (d : ℝ) ^ 2) (B := K₂ / (d : ℝ))
      (by linarith [(div_lt_one hd_pos).mpr hdα])
      (by rw [h0₂]; gcongr; dsimp [K₂]; linarith [div_pos hC₀ (mul_pos two_pos hαa)])
      (by
        rw [h1r, show 2 * |alpha θ δ| / (d : ℝ) * (K₂ / (d : ℝ)) =
          (2 * |alpha θ δ| + C₀) / (d : ℝ) ^ 2 by dsimp [K₂]; field_simp [hαa.ne', hd_pos.ne']]
        exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _))
      (fun m ↦ (hstep hd hv₀ hvm hXm hXi hv0i hXl m).1) k
  refine ⟨h2_bd, fun hdα k ↦ ?_⟩
  have hρ_m : Measurable (ρ k) := (measurable_overlap_sf sph δ v₀ hvm hXm k).mono
    ((streamingFiltration vHat₀ X hvm hXm).le k) le_rfl
  have h1r : 1 - (1 + 4 * alpha θ δ / (d : ℝ)) = 4 * |alpha θ δ| / (d : ℝ) := by
    rw [abs_of_neg hα]; ring
  have h4 : ∫ ω, ρ k ω ^ 4 ∂P ≤ C₄ / (d : ℝ) ^ 2 :=
    affine_rec_neg (a := fun m ↦ ∫ ω, ρ m ω ^ 4 ∂P) (r := 1 + 4 * alpha θ δ / (d : ℝ))
      (b := (C₁ * K₂ + C₂) / (d : ℝ) ^ 3) (B := C₄ / (d : ℝ) ^ 2)
      (by linarith [(div_lt_one hd_pos).mpr hdα])
      (h0₄.trans (div_le_div_of_nonneg_right (by
        have : 0 < (C₁ * K₂ + C₂) / (4 * |alpha θ δ|) := by positivity
        dsimp [C₄]; linarith) (sq_nonneg _)))
      (by
        rw [h1r, show 4 * |alpha θ δ| / (d : ℝ) * (C₄ / (d : ℝ) ^ 2) =
          (12 * |alpha θ δ| + (C₁ * K₂ + C₂)) / (d : ℝ) ^ 3 by
            dsimp [C₄]; field_simp [hαa.ne', hd_pos.ne']; ring]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity))
      (fun j ↦ (hstep hd hv₀ hvm hXm hXi hv0i hXl j).2.trans (by
        have h2j := h2_bd (by linarith) j
        have hm : C₁ * (∫ ω, ρ j ω ^ 2 ∂P) / (d : ℝ) ^ 2 ≤ C₁ * (K₂ / (d : ℝ)) / (d : ℝ) ^ 2 := by
          gcongr
        linarith [show C₁ * (K₂ / (d : ℝ)) / (d : ℝ) ^ 2 + C₂ / (d : ℝ) ^ 3 =
          (C₁ * K₂ + C₂) / (d : ℝ) ^ 3 by ring])) k
  refine (integral_abs_cube_le_of_pow_four (div_pos hC₄ (sq_pos_of_pos hd_pos)) hρ_m
    (integrable_pow_of_abs_le_one hρ_m (fun ω ↦ abs_variant_overlap_le_one sph δ hv₀ _ _ k) 4)
    h4).trans_eq ?_
  rw [Real.div_rpow hC₄.le (sq_nonneg _), ← Real.rpow_natCast (d : ℝ) 2,
    ← Real.rpow_mul hd_pos.le]; congr 1; norm_num

/-- Uniform second-moment bound for ordinary Oja when $\alpha > 0$:
$\mathbb{E}[\rho_k^2] \le C \exp(2\alpha k / d) / d$. -/
theorem ojaOverlap_sq_moment_bound_pos_alpha {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ)
    (hδ2 : δ < 2 * θ ^ 2) :
    ∃ C > 0, ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
      (_hd : 2 ≤ d) {v₀ : EuclideanSpace ℝ (Fin d)}, ‖v₀‖ = 1 →
      ∀ {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
        {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}, Measurable vHat₀ →
      HasLaw vHat₀ (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P → (∀ j, Measurable (X j)) →
      iIndepFun X P → IndepFun vHat₀ (fun ω j ↦ X j ω) P →
      (∀ j, HasLaw (X j) (multivariateGaussian 0 (spikedCov θ v₀)) P) → ∀ k : ℕ,
      ∫ ω, ojaOverlap δ v₀ (vHat₀ ω) (fun j ↦ X j ω) k ^ 2 ∂P ≤
        C * Real.exp (2 * alpha θ δ * (k : ℝ) / (d : ℝ)) / (d : ℝ) := by
  obtain ⟨K₂, hK₂, _, _, h⟩ := variant_moments_pos.{u} false hθ hδ hδ2
  refine ⟨K₂, hK₂, ?_⟩
  intro Ω _ P _ d hd v₀ hv₀ vHat₀ X hvm hvl hXm hXi hv0i hXl k
  exact (h hd hv₀ hvm hvl hXm hXi hv0i hXl k).1

/-- Uniform second-moment bound for spherical Oja when $\alpha > 0$:
$\mathbb{E}[(\rho_k^{\mathrm{sph}})^2] \le C \exp(2\alpha k / d) / d$. -/
theorem sphericalOjaOverlap_sq_moment_bound_pos_alpha {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ)
    (hδ2 : δ < 2 * θ ^ 2) :
    ∃ C > 0, ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
      (_hd : 2 ≤ d) {v₀ : EuclideanSpace ℝ (Fin d)}, ‖v₀‖ = 1 →
      ∀ {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
        {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}, Measurable vHat₀ →
      HasLaw vHat₀ (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P → (∀ j, Measurable (X j)) →
      iIndepFun X P → IndepFun vHat₀ (fun ω j ↦ X j ω) P →
      (∀ j, HasLaw (X j) (multivariateGaussian 0 (spikedCov θ v₀)) P) → ∀ k : ℕ,
      ∫ ω, sphericalOjaOverlap δ v₀ (vHat₀ ω) (fun j ↦ X j ω) k ^ 2 ∂P ≤
        C * Real.exp (2 * alpha θ δ * (k : ℝ) / (d : ℝ)) / (d : ℝ) := by
  obtain ⟨K₂, hK₂, _, _, h⟩ := variant_moments_pos.{u} true hθ hδ hδ2
  refine ⟨K₂, hK₂, ?_⟩
  intro Ω _ P _ d hd v₀ hv₀ vHat₀ X hvm hvl hXm hXi hv0i hXl k
  exact (h hd hv₀ hvm hvl hXm hXi hv0i hXl k).1

/-- Uniform fourth-moment bound for ordinary Oja when $\alpha > 0$:
$\mathbb{E}[\rho_k^4] \le C \exp(4\alpha k / d) / d^2$. -/
theorem ojaOverlap_pow_four_moment_bound_pos_alpha {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ)
    (hδ2 : δ < 2 * θ ^ 2) :
    ∃ C > 0, ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
      (_hd : 2 ≤ d) {v₀ : EuclideanSpace ℝ (Fin d)}, ‖v₀‖ = 1 →
      ∀ {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
        {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}, Measurable vHat₀ →
      HasLaw vHat₀ (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P → (∀ j, Measurable (X j)) →
      iIndepFun X P → IndepFun vHat₀ (fun ω j ↦ X j ω) P →
      (∀ j, HasLaw (X j) (multivariateGaussian 0 (spikedCov θ v₀)) P) → ∀ k : ℕ,
      ∫ ω, ojaOverlap δ v₀ (vHat₀ ω) (fun j ↦ X j ω) k ^ 4 ∂P ≤
        C * Real.exp (4 * alpha θ δ * (k : ℝ) / (d : ℝ)) / (d : ℝ) ^ 2 := by
  obtain ⟨_, _, K₄, hK₄, h⟩ := variant_moments_pos.{u} false hθ hδ hδ2
  refine ⟨K₄, hK₄, ?_⟩
  intro Ω _ P _ d hd v₀ hv₀ vHat₀ X hvm hvl hXm hXi hv0i hXl k
  exact (h hd hv₀ hvm hvl hXm hXi hv0i hXl k).2.1

/-- Uniform fourth-moment bound for spherical Oja when $\alpha > 0$:
$\mathbb{E}[(\rho_k^{\mathrm{sph}})^4] \le C \exp(4\alpha k / d) / d^2$. -/
theorem sphericalOjaOverlap_pow_four_moment_bound_pos_alpha {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ)
    (hδ2 : δ < 2 * θ ^ 2) :
    ∃ C > 0, ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
      (_hd : 2 ≤ d) {v₀ : EuclideanSpace ℝ (Fin d)}, ‖v₀‖ = 1 →
      ∀ {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
        {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}, Measurable vHat₀ →
      HasLaw vHat₀ (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P → (∀ j, Measurable (X j)) →
      iIndepFun X P → IndepFun vHat₀ (fun ω j ↦ X j ω) P →
      (∀ j, HasLaw (X j) (multivariateGaussian 0 (spikedCov θ v₀)) P) → ∀ k : ℕ,
      ∫ ω, sphericalOjaOverlap δ v₀ (vHat₀ ω) (fun j ↦ X j ω) k ^ 4 ∂P ≤
        C * Real.exp (4 * alpha θ δ * (k : ℝ) / (d : ℝ)) / (d : ℝ) ^ 2 := by
  obtain ⟨_, _, K₄, hK₄, h⟩ := variant_moments_pos.{u} true hθ hδ hδ2
  refine ⟨K₄, hK₄, ?_⟩
  intro Ω _ P _ d hd v₀ hv₀ vHat₀ X hvm hvl hXm hXi hv0i hXl k
  exact (h hd hv₀ hvm hvl hXm hXi hv0i hXl k).2.1

/-- Formalization of `lemma:uniform_bounds_rho` (`sections/proofs.tex:106-138`) in the
positive-drift regime $\alpha > 0$: $\mathbb{E}|\rho_k|^3 \le C \exp(3\alpha k / d) / d^{3/2}$. -/
theorem lemma_uniform_bounds_rho_pos_alpha {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ)
    (hδ2 : δ < 2 * θ ^ 2) :
    ∃ C > 0, ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
      (_hd : 2 ≤ d) {v₀ : EuclideanSpace ℝ (Fin d)}, ‖v₀‖ = 1 →
      ∀ {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
        {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}, Measurable vHat₀ →
      HasLaw vHat₀ (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P → (∀ j, Measurable (X j)) →
      iIndepFun X P → IndepFun vHat₀ (fun ω j ↦ X j ω) P →
      (∀ j, HasLaw (X j) (multivariateGaussian 0 (spikedCov θ v₀)) P) → ∀ k : ℕ,
      ∫ ω, |ojaOverlap δ v₀ (vHat₀ ω) (fun j ↦ X j ω) k| ^ 3 ∂P ≤
        C * Real.exp (3 * alpha θ δ * (k : ℝ) / (d : ℝ)) / (d : ℝ) ^ ((3 : ℝ) / 2) := by
  obtain ⟨_, _, K₄, hK₄, h⟩ := variant_moments_pos.{u} false hθ hδ hδ2
  refine ⟨K₄ ^ ((3 : ℝ) / 4), Real.rpow_pos_of_pos hK₄ _, ?_⟩
  intro Ω _ P _ d hd v₀ hv₀ vHat₀ X hvm hvl hXm hXi hv0i hXl k
  exact (h hd hv₀ hvm hvl hXm hXi hv0i hXl k).2.2

/-- Spherical counterpart of `lemma:uniform_bounds_rho` for $\alpha > 0$:
$\mathbb{E}|\rho_k^{\mathrm{sph}}|^3 \le C \exp(3\alpha k / d) / d^{3/2}$. -/
theorem spherical_uniform_bounds_rho_pos_alpha {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ)
    (hδ2 : δ < 2 * θ ^ 2) :
    ∃ C > 0, ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
      (_hd : 2 ≤ d) {v₀ : EuclideanSpace ℝ (Fin d)}, ‖v₀‖ = 1 →
      ∀ {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
        {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}, Measurable vHat₀ →
      HasLaw vHat₀ (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P → (∀ j, Measurable (X j)) →
      iIndepFun X P → IndepFun vHat₀ (fun ω j ↦ X j ω) P →
      (∀ j, HasLaw (X j) (multivariateGaussian 0 (spikedCov θ v₀)) P) → ∀ k : ℕ,
      ∫ ω, |sphericalOjaOverlap δ v₀ (vHat₀ ω) (fun j ↦ X j ω) k| ^ 3 ∂P ≤
        C * Real.exp (3 * alpha θ δ * (k : ℝ) / (d : ℝ)) / (d : ℝ) ^ ((3 : ℝ) / 2) := by
  obtain ⟨_, _, K₄, hK₄, h⟩ := variant_moments_pos.{u} true hθ hδ hδ2
  refine ⟨K₄ ^ ((3 : ℝ) / 4), Real.rpow_pos_of_pos hK₄ _, ?_⟩
  intro Ω _ P _ d hd v₀ hv₀ vHat₀ X hvm hvl hXm hXi hv0i hXl k
  exact (h hd hv₀ hvm hvl hXm hXi hv0i hXl k).2.2

/-- Repaired uniform second-moment bound for ordinary Oja when $\alpha < 0$ ($d > 2|\alpha|$):
$\mathbb{E}[\rho_k^2] \le C / d$ uniformly in all $k \in \mathbb{N}$. -/
theorem ojaOverlap_sq_moment_bound_neg_alpha {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ)
    (hδ2 : 2 * θ ^ 2 < δ) :
    ∃ C > 0, ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
      (_hd : 2 ≤ d), 2 * |alpha θ δ| < (d : ℝ) → ∀ {v₀ : EuclideanSpace ℝ (Fin d)}, ‖v₀‖ = 1 →
      ∀ {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
        {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}, Measurable vHat₀ →
      HasLaw vHat₀ (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P → (∀ j, Measurable (X j)) →
      iIndepFun X P → IndepFun vHat₀ (fun ω j ↦ X j ω) P →
      (∀ j, HasLaw (X j) (multivariateGaussian 0 (spikedCov θ v₀)) P) → ∀ k : ℕ,
      ∫ ω, ojaOverlap δ v₀ (vHat₀ ω) (fun j ↦ X j ω) k ^ 2 ∂P ≤ C / (d : ℝ) := by
  obtain ⟨K₂, hK₂, _, _, h⟩ := variant_moments_neg.{u} false hθ hδ hδ2
  refine ⟨K₂, hK₂, ?_⟩
  intro Ω _ P _ d hd hdα v₀ hv₀ vHat₀ X hvm hvl hXm hXi hv0i hXl k
  exact (h hd hv₀ hvm hvl hXm hXi hv0i hXl).1 hdα k

/-- Repaired uniform second-moment bound for spherical Oja when $\alpha < 0$ ($d > 2|\alpha|$):
$\mathbb{E}[(\rho_k^{\mathrm{sph}})^2] \le C / d$ uniformly in all $k \in \mathbb{N}$. -/
theorem sphericalOjaOverlap_sq_moment_bound_neg_alpha {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ)
    (hδ2 : 2 * θ ^ 2 < δ) :
    ∃ C > 0, ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
      (_hd : 2 ≤ d), 2 * |alpha θ δ| < (d : ℝ) → ∀ {v₀ : EuclideanSpace ℝ (Fin d)}, ‖v₀‖ = 1 →
      ∀ {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
        {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}, Measurable vHat₀ →
      HasLaw vHat₀ (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P → (∀ j, Measurable (X j)) →
      iIndepFun X P → IndepFun vHat₀ (fun ω j ↦ X j ω) P →
      (∀ j, HasLaw (X j) (multivariateGaussian 0 (spikedCov θ v₀)) P) → ∀ k : ℕ,
      ∫ ω, sphericalOjaOverlap δ v₀ (vHat₀ ω) (fun j ↦ X j ω) k ^ 2 ∂P ≤ C / (d : ℝ) := by
  obtain ⟨K₂, hK₂, _, _, h⟩ := variant_moments_neg.{u} true hθ hδ hδ2
  refine ⟨K₂, hK₂, ?_⟩
  intro Ω _ P _ d hd hdα v₀ hv₀ vHat₀ X hvm hvl hXm hXi hv0i hXl k
  exact (h hd hv₀ hvm hvl hXm hXi hv0i hXl).1 hdα k

/-- Repaired third-moment bound for `lemma:uniform_bounds_rho` when $\alpha < 0$ ($d > 4|\alpha|$):
$\mathbb{E}|\rho_k|^3 \le C / d^{3/2}$ uniformly in all $k \in \mathbb{N}$. -/
theorem lemma_uniform_bounds_rho_neg_alpha {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ)
    (hδ2 : 2 * θ ^ 2 < δ) :
    ∃ C > 0, ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
      (_hd : 2 ≤ d), 4 * |alpha θ δ| < (d : ℝ) → ∀ {v₀ : EuclideanSpace ℝ (Fin d)}, ‖v₀‖ = 1 →
      ∀ {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
        {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}, Measurable vHat₀ →
      HasLaw vHat₀ (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P → (∀ j, Measurable (X j)) →
      iIndepFun X P → IndepFun vHat₀ (fun ω j ↦ X j ω) P →
      (∀ j, HasLaw (X j) (multivariateGaussian 0 (spikedCov θ v₀)) P) → ∀ k : ℕ,
      ∫ ω, |ojaOverlap δ v₀ (vHat₀ ω) (fun j ↦ X j ω) k| ^ 3 ∂P ≤ C / (d : ℝ) ^ ((3 : ℝ) / 2) := by
  obtain ⟨_, _, K₃, hK₃, h⟩ := variant_moments_neg.{u} false hθ hδ hδ2
  refine ⟨K₃, hK₃, ?_⟩
  intro Ω _ P _ d hd hdα v₀ hv₀ vHat₀ X hvm hvl hXm hXi hv0i hXl k
  exact (h hd hv₀ hvm hvl hXm hXi hv0i hXl).2 hdα k

/-- Spherical counterpart of the repaired negative-drift third-moment bound
($\alpha < 0$, $d > 4|\alpha|$): $\mathbb{E}|\rho_k^{\mathrm{sph}}|^3 \le C / d^{3/2}$. -/
theorem spherical_uniform_bounds_rho_neg_alpha {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ)
    (hδ2 : 2 * θ ^ 2 < δ) :
    ∃ C > 0, ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
      (_hd : 2 ≤ d), 4 * |alpha θ δ| < (d : ℝ) → ∀ {v₀ : EuclideanSpace ℝ (Fin d)}, ‖v₀‖ = 1 →
      ∀ {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
        {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}, Measurable vHat₀ →
      HasLaw vHat₀ (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P → (∀ j, Measurable (X j)) →
      iIndepFun X P → IndepFun vHat₀ (fun ω j ↦ X j ω) P →
      (∀ j, HasLaw (X j) (multivariateGaussian 0 (spikedCov θ v₀)) P) → ∀ k : ℕ,
      ∫ ω, |sphericalOjaOverlap δ v₀ (vHat₀ ω) (fun j ↦ X j ω) k| ^ 3 ∂P ≤
        C / (d : ℝ) ^ ((3 : ℝ) / 2) := by
  obtain ⟨_, _, K₃, hK₃, h⟩ := variant_moments_neg.{u} true hθ hδ hδ2
  refine ⟨K₃, hK₃, ?_⟩
  intro Ω _ P _ d hd hdα v₀ hv₀ vHat₀ X hvm hvl hXm hXi hv0i hXl k
  exact (h hd hv₀ hvm hvl hXm hXi hv0i hXl).2 hdα k

end Papers.arxiv_2607_23914
