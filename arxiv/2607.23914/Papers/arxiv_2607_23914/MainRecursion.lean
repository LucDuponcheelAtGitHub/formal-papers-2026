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
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Main Recursion for Ordinary Oja's Algorithm

Exact one-step and unfolded overlap recursions, martingale difference decomposition,
past-independent polynomial envelopes, dimension-uniform moments of all orders, and zero
conditional expectation for Apratim Dey,
*The Phase Transition in Online PCA Depends on $n/d\log(d)$, not $n/d$* (`arXiv:2607.23914v2`).

## Main declarations

* `ojaMartingaleDiff`, `ojaSimpleMartingaleDiff`, `ojaRemainder`: exact centered martingale
  difference $M_k$, simplified increment $\tilde M_k = \delta A_k C_k$, and remainder $R_k$.
* `ojaOverlap_main_recursion`, `ojaOverlap_unfolded`, `ojaOverlap_unfolded_zero`: exact one-step
  (`eqn:recursion_final`) and unfolded (`eqn:recursion_rho_unfolded_final`) recursions.
* `ojaMartingaleEnv`, `ojaMartingaleDiffSubEnv`, `ojaRemainderEnv`, `abs_ojaMartingaleDiff_le`,
  `abs_ojaMartingaleDiff_sub_simple_le`, `abs_ojaRemainder_le`: past-independent polynomial
  envelopes for $|M_k|$, $|M_k - \tilde M_k| / |\rho_k|$, and $|R_k|$.
* `exists_poly_moment_bound`, `ojaMartingaleEnv_moment_bound`,
  `ojaMartingaleDiffSubEnv_moment_bound`, `ojaRemainderEnv_moment_bound`,
  `ojaMartingaleDiff_moment_bound`, `ojaRemainder_moment_bound`: uniform-in-$(d,k)$ moments.
* `measurable_ojaMartingaleDiff`, `measurable_ojaSimpleMartingaleDiff`, `measurable_ojaRemainder`,
  `integral_mul_ojaSimpleMartingaleDiff_eq_zero`, `integral_mul_ojaMartingaleDiff_eq_zero`,
  `integral_mul_ojaMartingaleDiff_sub_simple_eq_zero`, `condExp_ojaMartingaleDiff_eq_zero`,
  `lemma_main_recursion`: full formalization of `lemma:main_recursion`.

## Source correspondence

* `sections/main_results.tex` (`lemma:main_recursion`, `eqn:recursion_final`,
  `eqn:recursion_rho_unfolded_final`), `sections/proofs.tex` (Proof of `lemma:main_recursion`,
  `eqn:martingale_def`, `ineq:Sk_bound`).

## Formalization Notes

None in the statements of this module. The centering factor $(d - 2) / d$ in the last term of
`ojaMartingaleDiff` absorbs the $O(1/d^2)$ difference between $\mathbb{E}[\|D_k\|^2/d] = (d-2)/d$
and $1$ into `ojaRemainder` so that $\mathbb{E}[M_k \mid \mathcal{F}_k] = 0$ holds identically.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace MeasureTheory

namespace Papers.arxiv_2607_23914

/-! ### 1. Martingale Difference, Remainder, and Exact Recursions -/

/-- Exact centered martingale difference $M_k$ at iterate $u \in \mathbb{S}^{d-1}$ and sample
$x \in \mathbb{R}^d$, with $\mathbb{E}[\|D_k\|^2 / d] = (d - 2) / d$ centered identically. -/
noncomputable def ojaMartingaleDiff {d : ℕ} (hd : 2 ≤ d) (θ δ : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  let r := ⟪(u : EuclideanSpace ℝ (Fin d)), v₀⟫
  let e := orthoUnitVec hd v₀ u
  let A := ⟪x, v₀⟫
  let C := ⟪x, e⟫
  let B := ⟪x, (u : EuclideanSpace ℝ (Fin d))⟫
  let Dsq := ‖projOrtho v₀ e x‖ ^ 2
  δ * r * (A ^ 2 - (θ ^ 2 + 1)) + δ * Real.sqrt (1 - r ^ 2) * A * C
    - δ * r * (B ^ 2 - (θ ^ 2 * r ^ 2 + 1))
    - δ ^ 2 * r * (B ^ 2 * (Dsq / (d : ℝ)) - (((d : ℝ) - 2) / (d : ℝ)) * (θ ^ 2 * r ^ 2 + 1)) / 2

theorem ojaMartingaleDiff_def {d : ℕ} (hd : 2 ≤ d) (θ δ : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d)) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    ojaMartingaleDiff hd θ δ v₀ u x =
      δ * ⟪(u : EuclideanSpace ℝ (Fin d)), v₀⟫ * (⟪x, v₀⟫ ^ 2 - (θ ^ 2 + 1)) +
        δ * Real.sqrt (1 - ⟪(u : EuclideanSpace ℝ (Fin d)), v₀⟫ ^ 2) *
          ⟪x, v₀⟫ * ⟪x, orthoUnitVec hd v₀ u⟫ -
        δ * ⟪(u : EuclideanSpace ℝ (Fin d)), v₀⟫ *
          (⟪x, (u : EuclideanSpace ℝ (Fin d))⟫ ^ 2 -
            (θ ^ 2 * ⟪(u : EuclideanSpace ℝ (Fin d)), v₀⟫ ^ 2 + 1)) -
        δ ^ 2 * ⟪(u : EuclideanSpace ℝ (Fin d)), v₀⟫ *
          (⟪x, (u : EuclideanSpace ℝ (Fin d))⟫ ^ 2 *
              (‖projOrtho v₀ (orthoUnitVec hd v₀ u) x‖ ^ 2 / (d : ℝ)) -
            (((d : ℝ) - 2) / (d : ℝ)) *
              (θ ^ 2 * ⟪(u : EuclideanSpace ℝ (Fin d)), v₀⟫ ^ 2 + 1)) / 2 := by rfl

/-- Simplified leading martingale difference $\tilde M_k = \delta A_k C_k$. -/
noncomputable def ojaSimpleMartingaleDiff {d : ℕ} (hd : 2 ≤ d) (δ : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d)) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  δ * ⟪x, v₀⟫ * ⟪x, orthoUnitVec hd v₀ u⟫

theorem ojaSimpleMartingaleDiff_def {d : ℕ} (hd : 2 ≤ d) (δ : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d)) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    ojaSimpleMartingaleDiff hd δ v₀ u x = δ * ⟪x, v₀⟫ * ⟪x, orthoUnitVec hd v₀ u⟫ := by rfl

/-- Scaled $O(1/d^2)$ remainder $R_k$ in the one-step overlap recursion for ordinary Oja. -/
noncomputable def ojaRemainder {d : ℕ} (hd : 2 ≤ d) (θ δ : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d)) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  let r := ⟪(u : EuclideanSpace ℝ (Fin d)), v₀⟫
  let rNext := ⟪(ojaStep δ u x : EuclideanSpace ℝ (Fin d)), v₀⟫
  (d : ℝ) ^ 2 * (rNext - ((1 + alpha θ δ / (d : ℝ)) * r -
    beta θ δ * r ^ 3 / (d : ℝ) + ojaMartingaleDiff hd θ δ v₀ u x / (d : ℝ)))

theorem ojaRemainder_def {d : ℕ} (hd : 2 ≤ d) (θ δ : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d)) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    ojaRemainder hd θ δ v₀ u x =
      (d : ℝ) ^ 2 *
        (⟪(ojaStep δ u x : EuclideanSpace ℝ (Fin d)), v₀⟫ -
          ((1 + alpha θ δ / (d : ℝ)) * ⟪(u : EuclideanSpace ℝ (Fin d)), v₀⟫ -
            beta θ δ * ⟪(u : EuclideanSpace ℝ (Fin d)), v₀⟫ ^ 3 / (d : ℝ) +
            ojaMartingaleDiff hd θ δ v₀ u x / (d : ℝ))) := by rfl

/-- Exact one-step overlap recursion (`eqn:recursion_final`) for ordinary Oja's algorithm. -/
theorem ojaOverlap_main_recursion {d : ℕ} (hd : 2 ≤ d) (θ δ : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d)) (vHat₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (X : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    ojaOverlap δ v₀ vHat₀ X (k + 1) =
      (1 + alpha θ δ / (d : ℝ)) * ojaOverlap δ v₀ vHat₀ X k -
        beta θ δ * ojaOverlap δ v₀ vHat₀ X k ^ 3 / (d : ℝ) +
        ojaMartingaleDiff hd θ δ v₀ (ojaIterate δ vHat₀ X k) (X k) / (d : ℝ) +
        ojaRemainder hd θ δ v₀ (ojaIterate δ vHat₀ X k) (X k) / (d : ℝ) ^ 2 := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [ojaRemainder_def, ojaOverlap_def, ojaIterate_succ, ← ojaOverlap_def]
  field_simp [hd_ne]
  ring

/-- Exact unfolded overlap recursion (`eqn:recursion_rho_unfolded_final`) from `m` to `n`. -/
theorem ojaOverlap_unfolded {d : ℕ} (hd : 2 ≤ d) (θ δ : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d)) (vHat₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (X : ℕ → EuclideanSpace ℝ (Fin d)) {m n : ℕ} (hmn : m ≤ n) :
    ojaOverlap δ v₀ vHat₀ X n =
      (1 + alpha θ δ / (d : ℝ)) ^ (n - m) * ojaOverlap δ v₀ vHat₀ X m -
        (beta θ δ / (d : ℝ)) * ∑ k ∈ Finset.Ico m n,
          (1 + alpha θ δ / (d : ℝ)) ^ (n - 1 - k) * ojaOverlap δ v₀ vHat₀ X k ^ 3 +
        (1 / (d : ℝ)) * ∑ k ∈ Finset.Ico m n,
          (1 + alpha θ δ / (d : ℝ)) ^ (n - 1 - k) *
            ojaMartingaleDiff hd θ δ v₀ (ojaIterate δ vHat₀ X k) (X k) +
        (1 / (d : ℝ) ^ 2) * ∑ k ∈ Finset.Ico m n,
          (1 + alpha θ δ / (d : ℝ)) ^ (n - 1 - k) *
            ojaRemainder hd θ δ v₀ (ojaIterate δ vHat₀ X k) (X k) := by
  let c : ℝ := 1 + alpha θ δ / (d : ℝ)
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    have hpow : c * c ^ (n - m) = c ^ (n + 1 - m) := by rw [Nat.succ_sub hmn, pow_succ']
    have hsum : ∀ f : ℕ → ℝ,
        c * (∑ k ∈ Finset.Ico m n, c ^ (n - 1 - k) * f k) + f n =
          ∑ k ∈ Finset.Ico m (n + 1), c ^ (n + 1 - 1 - k) * f k := fun f ↦ by
      rw [Finset.sum_Ico_succ_top hmn, Finset.mul_sum, Nat.add_sub_cancel, Nat.sub_self,
        pow_zero, one_mul]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k < n := (Finset.mem_Ico.mp hk).2
      rw [show n - k = (n - 1 - k) + 1 by omega, pow_succ', mul_assoc]
    rw [ojaOverlap_main_recursion hd θ δ v₀ vHat₀ X n]
    rw (occs := .pos [1]) [ih]
    change c * _ - _ + _ + _ = _
    rw [← hpow, ← hsum (fun k ↦ ojaOverlap δ v₀ vHat₀ X k ^ 3),
      ← hsum (fun k ↦ ojaMartingaleDiff hd θ δ v₀ (ojaIterate δ vHat₀ X k) (X k)),
      ← hsum (fun k ↦ ojaRemainder hd θ δ v₀ (ojaIterate δ vHat₀ X k) (X k))]
    ring

/-- Specialization of `ojaOverlap_unfolded` starting from $m = 0$ over `Finset.range n`. -/
theorem ojaOverlap_unfolded_zero {d : ℕ} (hd : 2 ≤ d) (θ δ : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d)) (vHat₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (X : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    ojaOverlap δ v₀ vHat₀ X n =
      (1 + alpha θ δ / (d : ℝ)) ^ n * ojaOverlap δ v₀ vHat₀ X 0 -
        (beta θ δ / (d : ℝ)) * ∑ k ∈ Finset.range n,
          (1 + alpha θ δ / (d : ℝ)) ^ (n - 1 - k) * ojaOverlap δ v₀ vHat₀ X k ^ 3 +
        (1 / (d : ℝ)) * ∑ k ∈ Finset.range n,
          (1 + alpha θ δ / (d : ℝ)) ^ (n - 1 - k) *
            ojaMartingaleDiff hd θ δ v₀ (ojaIterate δ vHat₀ X k) (X k) +
        (1 / (d : ℝ) ^ 2) * ∑ k ∈ Finset.range n,
          (1 + alpha θ δ / (d : ℝ)) ^ (n - 1 - k) *
            ojaRemainder hd θ δ v₀ (ojaIterate δ vHat₀ X k) (X k) := by
  simpa only [Nat.sub_zero, Nat.Ico_zero_eq_range] using
    ojaOverlap_unfolded hd θ δ v₀ vHat₀ X (Nat.zero_le n)

/-! ### 2. Elementary Expansion and Past-Independent Polynomial Envelopes -/

private lemma abs_inv_sqrt_one_add_sub_le {x : ℝ} (hx : 0 ≤ x) :
    |1 / Real.sqrt (1 + x) - (1 - x / 2)| ≤ (3 / 8) * x ^ 2 := by
  set s : ℝ := Real.sqrt (1 + x)
  have hs_sq : s ^ 2 = 1 + x := Real.sq_sqrt (by linarith)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hlo : 1 - x / 2 ≤ 1 / s := by
    rw [le_div_iff₀ hs_pos]
    by_cases hx2 : x ≤ 2
    · have : ((1 - x / 2) * s) ^ 2 = 1 - x ^ 2 * (3 - x) / 4 := by
        calc ((1 - x / 2) * s) ^ 2 = (1 - x / 2) ^ 2 * s ^ 2 := by ring
          _ = (1 - x / 2) ^ 2 * (1 + x) := by rw [hs_sq]
          _ = 1 - x ^ 2 * (3 - x) / 4 := by ring
      nlinarith [sq_nonneg x]
    · nlinarith
  have hhi : 1 / s ≤ 1 - x / 2 + (3 / 8) * x ^ 2 := by
    rw [div_le_iff₀ hs_pos]
    set p : ℝ := 1 - x / 2 + (3 / 8) * x ^ 2
    have hp_pos : 0 < p := by
      have : p = (3 / 8) * (x - 2 / 3) ^ 2 + 5 / 6 := by dsimp [p]; ring
      nlinarith [sq_nonneg (x - 2 / 3)]
    have : (p * s) ^ 2 - 1 = x ^ 3 / 64 * ((3 * x - 5 / 2) ^ 2 + 135 / 4) := by
      calc (p * s) ^ 2 - 1 = p ^ 2 * s ^ 2 - 1 := by ring
        _ = p ^ 2 * (1 + x) - 1 := by rw [hs_sq]
        _ = x ^ 3 / 64 * ((3 * x - 5 / 2) ^ 2 + 135 / 4) := by dsimp [p]; ring
    have hnn : 0 ≤ x ^ 3 / 64 * ((3 * x - 5 / 2) ^ 2 + 135 / 4) := by positivity
    nlinarith [mul_pos hp_pos hs_pos]
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]; linarith

private lemma abs_sqrt_one_sub_sq_sub_one_le {r : ℝ} (hr : |r| ≤ 1) :
    |Real.sqrt (1 - r ^ 2) - 1| ≤ |r| := by
  have hr2 : r ^ 2 ≤ 1 := by nlinarith [sq_abs r, abs_nonneg r]
  have hs_le : Real.sqrt (1 - r ^ 2) ≤ 1 := by rw [Real.sqrt_le_one]; nlinarith [sq_nonneg r]
  have hsq : Real.sqrt (1 - r ^ 2) ^ 2 = 1 - r ^ 2 := Real.sq_sqrt (by linarith)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs_le)]
  nlinarith [Real.sqrt_nonneg (1 - r ^ 2), sq_abs r, abs_nonneg r]

private lemma abs_inner_sphere_le_one {d : ℕ} {v₀ : EuclideanSpace ℝ (Fin d)} (hv₀ : ‖v₀‖ = 1)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    |⟪(u : EuclideanSpace ℝ (Fin d)), v₀⟫| ≤ 1 := by
  have hu : ‖(u : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
  simpa [hu, hv₀] using abs_real_inner_le_norm (u : EuclideanSpace ℝ (Fin d)) v₀

/-- Past-independent nonnegative polynomial envelope dominating `|ojaMartingaleDiff|` as a
function of `(θ, δ, |A_k|, |C_k|, ‖D_k‖^2 / d)`. -/
noncomputable def ojaMartingaleEnv (θ δ a c dsqDiv : ℝ) : ℝ :=
  |δ| * (2 * a ^ 2 + c ^ 2 + a * c + 2 * (θ ^ 2 + 1)) +
    (δ ^ 2 / 2) * ((a ^ 2 + c ^ 2) * dsqDiv + (θ ^ 2 + 1))

theorem ojaMartingaleEnv_def (θ δ a c dsqDiv : ℝ) :
    ojaMartingaleEnv θ δ a c dsqDiv =
      |δ| * (2 * a ^ 2 + c ^ 2 + a * c + 2 * (θ ^ 2 + 1)) +
        (δ ^ 2 / 2) * ((a ^ 2 + c ^ 2) * dsqDiv + (θ ^ 2 + 1)) := by rfl

/-- Nonnegativity of `ojaMartingaleEnv` on nonnegative component magnitudes. -/
theorem ojaMartingaleEnv_nonneg (θ δ : ℝ) {a c dsqDiv : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ dsqDiv) :
    0 ≤ ojaMartingaleEnv θ δ a c dsqDiv := by
  rw [ojaMartingaleEnv_def]; positivity

/-- Measurability of `ojaMartingaleEnv` in the triple `(a, c, dsqDiv)`. -/
theorem measurable_ojaMartingaleEnv (θ δ : ℝ) :
    Measurable fun p : ℝ × ℝ × ℝ ↦ ojaMartingaleEnv θ δ p.1 p.2.1 p.2.2 := by
  change Measurable fun p : ℝ × ℝ × ℝ ↦
    |δ| * (2 * p.1 ^ 2 + p.2.1 ^ 2 + p.1 * p.2.1 + 2 * (θ ^ 2 + 1)) +
      (δ ^ 2 / 2) * ((p.1 ^ 2 + p.2.1 ^ 2) * p.2.2 + (θ ^ 2 + 1))
  fun_prop

/-- Past-independent nonnegative polynomial envelope dominating
`|ojaMartingaleDiff - ojaSimpleMartingaleDiff| / |ρ_k|`. -/
noncomputable def ojaMartingaleDiffSubEnv (θ δ a c dsqDiv : ℝ) : ℝ :=
  ojaMartingaleEnv θ δ a c dsqDiv

theorem ojaMartingaleDiffSubEnv_def (θ δ a c dsqDiv : ℝ) :
    ojaMartingaleDiffSubEnv θ δ a c dsqDiv = ojaMartingaleEnv θ δ a c dsqDiv := by rfl

/-- Nonnegativity of `ojaMartingaleDiffSubEnv` on nonnegative component magnitudes. -/
theorem ojaMartingaleDiffSubEnv_nonneg (θ δ : ℝ) {a c dsqDiv : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ dsqDiv) :
    0 ≤ ojaMartingaleDiffSubEnv θ δ a c dsqDiv :=
  ojaMartingaleEnv_nonneg θ δ ha hc hd

/-- Measurability of `ojaMartingaleDiffSubEnv` in the triple `(a, c, dsqDiv)`. -/
theorem measurable_ojaMartingaleDiffSubEnv (θ δ : ℝ) :
    Measurable fun p : ℝ × ℝ × ℝ ↦ ojaMartingaleDiffSubEnv θ δ p.1 p.2.1 p.2.2 :=
  measurable_ojaMartingaleEnv θ δ

/-- Past-independent nonnegative polynomial envelope dominating `|ojaRemainder|` uniformly in
`d ≥ 2` and `u ∈ 𝕊^{d-1}`, as a function of `(θ, δ, |A_k|, |C_k|, ‖D_k‖^2 / d)`. -/
noncomputable def ojaRemainderEnv (θ δ a c dsqDiv : ℝ) : ℝ :=
  let s := a ^ 2 + c ^ 2
  let W := 2 * |δ| * s + δ ^ 2 * s * (s + dsqDiv)
  (δ ^ 2 / 2) * s ^ 2 + δ ^ 2 * (θ ^ 2 + 1) +
    (|δ| / 2) * (a * (a + c)) * W +
    (1 + |δ| * (a * (a + c))) * ((3 / 8) * W ^ 2)

theorem ojaRemainderEnv_def (θ δ a c dsqDiv : ℝ) :
    ojaRemainderEnv θ δ a c dsqDiv =
      (δ ^ 2 / 2) * (a ^ 2 + c ^ 2) ^ 2 + δ ^ 2 * (θ ^ 2 + 1) +
        (|δ| / 2) * (a * (a + c)) *
          (2 * |δ| * (a ^ 2 + c ^ 2) + δ ^ 2 * (a ^ 2 + c ^ 2) * (a ^ 2 + c ^ 2 + dsqDiv)) +
        (1 + |δ| * (a * (a + c))) *
          ((3 / 8) * (2 * |δ| * (a ^ 2 + c ^ 2) +
            δ ^ 2 * (a ^ 2 + c ^ 2) * (a ^ 2 + c ^ 2 + dsqDiv)) ^ 2) := by rfl

/-- Nonnegativity of `ojaRemainderEnv` on nonnegative component magnitudes. -/
theorem ojaRemainderEnv_nonneg (θ δ : ℝ) {a c dsqDiv : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ dsqDiv) :
    0 ≤ ojaRemainderEnv θ δ a c dsqDiv := by
  rw [ojaRemainderEnv_def]; positivity

/-- Measurability of `ojaRemainderEnv` in the triple `(a, c, dsqDiv)`. -/
theorem measurable_ojaRemainderEnv (θ δ : ℝ) :
    Measurable fun p : ℝ × ℝ × ℝ ↦ ojaRemainderEnv θ δ p.1 p.2.1 p.2.2 := by
  change Measurable fun p : ℝ × ℝ × ℝ ↦
    (δ ^ 2 / 2) * (p.1 ^ 2 + p.2.1 ^ 2) ^ 2 + δ ^ 2 * (θ ^ 2 + 1) +
      (|δ| / 2) * (p.1 * (p.1 + p.2.1)) *
        (2 * |δ| * (p.1 ^ 2 + p.2.1 ^ 2) +
          δ ^ 2 * (p.1 ^ 2 + p.2.1 ^ 2) * (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2)) +
      (1 + |δ| * (p.1 * (p.1 + p.2.1))) *
        ((3 / 8) * (2 * |δ| * (p.1 ^ 2 + p.2.1 ^ 2) +
          δ ^ 2 * (p.1 ^ 2 + p.2.1 ^ 2) * (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2)) ^ 2)
  fun_prop

private lemma real_B_bounds {r A C B s : ℝ} (hr : |r| ≤ 1) (hs_nn : 0 ≤ s)
    (hs_sq : s ^ 2 = 1 - r ^ 2) (hB : B = r * A + s * C) :
    |B| ≤ |A| + |C| ∧ B ^ 2 ≤ |A| ^ 2 + |C| ^ 2 := by
  have hs_le : s ≤ 1 := by nlinarith [sq_nonneg r, sq_nonneg (s - 1)]
  refine ⟨?_, ?_⟩
  · calc |B| ≤ |r * A| + |s * C| := by rw [hB]; exact abs_add_le _ _
      _ = |r| * |A| + s * |C| := by rw [abs_mul, abs_mul, abs_of_nonneg hs_nn]
      _ ≤ 1 * |A| + 1 * |C| := by gcongr
      _ = |A| + |C| := by ring
  · have hlag : (r * A + s * C) ^ 2 + (s * A - r * C) ^ 2 = (r ^ 2 + s ^ 2) * (A ^ 2 + C ^ 2) :=
      by ring
    rw [← hB, hs_sq] at hlag
    rw [sq_abs, sq_abs]
    nlinarith [sq_nonneg (s * A - r * C)]

private lemma sphere_overlap_sq_le_one {d : ℕ} {v₀ : EuclideanSpace ℝ (Fin d)} (hv₀ : ‖v₀‖ = 1)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ⟪(u : EuclideanSpace ℝ (Fin d)), v₀⟫ ^ 2 ≤ 1 := by
  have hr := abs_inner_sphere_le_one hv₀ u
  nlinarith [sq_abs ⟪(u : EuclideanSpace ℝ (Fin d)), v₀⟫,
    abs_nonneg ⟪(u : EuclideanSpace ℝ (Fin d)), v₀⟫]

private lemma sphere_B_sq_le {d : ℕ} (hd : 2 ≤ d) {v₀ : EuclideanSpace ℝ (Fin d)} (hv₀ : ‖v₀‖ = 1)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪x, (u : EuclideanSpace ℝ (Fin d))⟫ ^ 2 ≤
      |⟪x, v₀⟫| ^ 2 + |⟪x, orthoUnitVec hd v₀ u⟫| ^ 2 :=
  (real_B_bounds (abs_inner_sphere_le_one hv₀ u) (Real.sqrt_nonneg _)
    (Real.sq_sqrt (by linarith [sphere_overlap_sq_le_one hv₀ u]))
    (inner_sphere_decomp hd hv₀ u x)).2

private lemma abs_martingale_split_real {dR : ℝ} (θ δ : ℝ) {r A C B Dsq c b : ℝ} (hd : 2 ≤ dR)
    (hr : |r| ≤ 1) (hB2 : B ^ 2 ≤ |A| ^ 2 + |C| ^ 2) (hD : 0 ≤ Dsq)
    (hrb : |r| ≤ b) (hcb : |c| ≤ b) :
    |δ * r * (A ^ 2 - (θ ^ 2 + 1)) + δ * c * A * C - δ * r * (B ^ 2 - (θ ^ 2 * r ^ 2 + 1)) -
        δ ^ 2 * r * (B ^ 2 * (Dsq / dR) - ((dR - 2) / dR) * (θ ^ 2 * r ^ 2 + 1)) / 2| ≤
      b * ojaMartingaleEnv θ δ |A| |C| (Dsq / dR) := by
  have hd_pos : 0 < dR := by linarith
  have hr2 : r ^ 2 ≤ 1 := by nlinarith [sq_abs r, abs_nonneg r]
  have hD_nn : 0 ≤ Dsq / dR := div_nonneg hD hd_pos.le
  have hdm_nn : 0 ≤ (dR - 2) / dR := div_nonneg (by linarith) hd_pos.le
  have hdm_le : (dR - 2) / dR ≤ 1 := by rw [div_le_one hd_pos]; linarith
  have hθr : θ ^ 2 * r ^ 2 + 1 ≤ θ ^ 2 + 1 := by linarith [mul_le_of_le_one_right (sq_nonneg θ) hr2]
  have h1 : |A ^ 2 - (θ ^ 2 + 1)| ≤ |A| ^ 2 + (θ ^ 2 + 1) := by
    calc |A ^ 2 - (θ ^ 2 + 1)| ≤ |A ^ 2| + |θ ^ 2 + 1| := abs_sub _ _
      _ = |A| ^ 2 + (θ ^ 2 + 1) := by
          rw [abs_of_nonneg (sq_nonneg A), sq_abs, abs_of_nonneg (by positivity)]
  have h2 : |B ^ 2 - (θ ^ 2 * r ^ 2 + 1)| ≤ (|A| ^ 2 + |C| ^ 2) + (θ ^ 2 + 1) := by
    calc |B ^ 2 - (θ ^ 2 * r ^ 2 + 1)| ≤ |B ^ 2| + |θ ^ 2 * r ^ 2 + 1| := abs_sub _ _
      _ = B ^ 2 + (θ ^ 2 * r ^ 2 + 1) := by
          rw [abs_of_nonneg (sq_nonneg B), abs_of_nonneg (by positivity)]
      _ ≤ (|A| ^ 2 + |C| ^ 2) + (θ ^ 2 + 1) := by linarith
  have h3 : |B ^ 2 * (Dsq / dR) - ((dR - 2) / dR) * (θ ^ 2 * r ^ 2 + 1)| ≤
      (|A| ^ 2 + |C| ^ 2) * (Dsq / dR) + (θ ^ 2 + 1) := by
    calc |B ^ 2 * (Dsq / dR) - ((dR - 2) / dR) * (θ ^ 2 * r ^ 2 + 1)|
        ≤ |B ^ 2 * (Dsq / dR)| + |((dR - 2) / dR) * (θ ^ 2 * r ^ 2 + 1)| := abs_sub _ _
      _ = B ^ 2 * (Dsq / dR) + ((dR - 2) / dR) * (θ ^ 2 * r ^ 2 + 1) := by
          rw [abs_of_nonneg (mul_nonneg (sq_nonneg B) hD_nn),
            abs_of_nonneg (mul_nonneg hdm_nn (by positivity))]
      _ ≤ (|A| ^ 2 + |C| ^ 2) * (Dsq / dR) + 1 * (θ ^ 2 + 1) := by gcongr
      _ = (|A| ^ 2 + |C| ^ 2) * (Dsq / dR) + (θ ^ 2 + 1) := by ring
  set t1 := A ^ 2 - (θ ^ 2 + 1)
  set t2 := B ^ 2 - (θ ^ 2 * r ^ 2 + 1)
  set t3 := B ^ 2 * (Dsq / dR) - ((dR - 2) / dR) * (θ ^ 2 * r ^ 2 + 1)
  set E0 := |δ| * (2 * |A| ^ 2 + |C| ^ 2 + 2 * (θ ^ 2 + 1)) +
    (δ ^ 2 / 2) * ((|A| ^ 2 + |C| ^ 2) * (Dsq / dR) + (θ ^ 2 + 1))
  have hE0_nn : 0 ≤ E0 := by dsimp only [E0]; positivity
  have hcore : |δ * r * t1 - δ * r * t2 - δ ^ 2 * r * t3 / 2| ≤ b * E0 := by
    have hfac : δ * r * t1 - δ * r * t2 - δ ^ 2 * r * t3 / 2 =
        r * (δ * t1 - δ * t2 - (δ ^ 2 / 2) * t3) := by ring
    rw [hfac, abs_mul]
    refine (mul_le_mul_of_nonneg_left ?_ (abs_nonneg r)).trans
      (mul_le_mul_of_nonneg_right hrb hE0_nn)
    have ha := abs_sub (δ * t1 - δ * t2) ((δ ^ 2 / 2) * t3)
    have hb := abs_sub (δ * t1) (δ * t2)
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ δ ^ 2 / 2)] at ha
    rw [abs_mul, abs_mul] at hb
    have hm1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg δ)
    have hm2 := mul_le_mul_of_nonneg_left h2 (abs_nonneg δ)
    have hm3 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ δ ^ 2 / 2)
    dsimp only [E0]; linarith
  have hAC : |δ * c * A * C| ≤ b * (|δ| * (|A| * |C|)) := by
    rw [abs_mul, abs_mul, abs_mul]
    have : |δ| * |c| * |A| * |C| ≤ |δ| * b * |A| * |C| := by gcongr
    linarith
  have hsplit : δ * r * t1 + δ * c * A * C - δ * r * t2 - δ ^ 2 * r * t3 / 2 =
      (δ * r * t1 - δ * r * t2 - δ ^ 2 * r * t3 / 2) + δ * c * A * C := by ring
  rw [hsplit]
  calc |(δ * r * t1 - δ * r * t2 - δ ^ 2 * r * t3 / 2) + δ * c * A * C|
      ≤ |δ * r * t1 - δ * r * t2 - δ ^ 2 * r * t3 / 2| + |δ * c * A * C| := abs_add_le _ _
    _ ≤ b * E0 + b * (|δ| * (|A| * |C|)) := add_le_add hcore hAC
    _ = b * ojaMartingaleEnv θ δ |A| |C| (Dsq / dR) := by
        dsimp only [E0]; rw [ojaMartingaleEnv_def]; ring

/-- Pointwise past-independent envelope bound for `|ojaMartingaleDiff|`. -/
theorem abs_ojaMartingaleDiff_le {d : ℕ} (hd : 2 ≤ d) (θ δ : ℝ)
    {v₀ : EuclideanSpace ℝ (Fin d)} (hv₀ : ‖v₀‖ = 1)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (x : EuclideanSpace ℝ (Fin d)) :
    |ojaMartingaleDiff hd θ δ v₀ u x| ≤
      ojaMartingaleEnv θ δ |⟪x, v₀⟫| |⟪x, orthoUnitVec hd v₀ u⟫|
        (‖projOrtho v₀ (orthoUnitVec hd v₀ u) x‖ ^ 2 / (d : ℝ)) := by
  have hr := abs_inner_sphere_le_one hv₀ u
  have hs : |Real.sqrt (1 - ⟪(u : EuclideanSpace ℝ (Fin d)), v₀⟫ ^ 2)| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
    nlinarith [sq_nonneg ⟪(u : EuclideanSpace ℝ (Fin d)), v₀⟫]
  rw [ojaMartingaleDiff_def]
  simpa only [one_mul] using abs_martingale_split_real θ δ (by exact_mod_cast hd : (2 : ℝ) ≤ d)
    hr (sphere_B_sq_le hd hv₀ u x) (sq_nonneg _) hr hs

/-- Pointwise factorized envelope bound for `|M_k - \tilde M_k|`, pulling out `|\rho_k|`
(`ineq:Sk_bound`). -/
theorem abs_ojaMartingaleDiff_sub_simple_le {d : ℕ} (hd : 2 ≤ d) (θ δ : ℝ)
    {v₀ : EuclideanSpace ℝ (Fin d)} (hv₀ : ‖v₀‖ = 1)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (x : EuclideanSpace ℝ (Fin d)) :
    |ojaMartingaleDiff hd θ δ v₀ u x - ojaSimpleMartingaleDiff hd δ v₀ u x| ≤
      |⟪(u : EuclideanSpace ℝ (Fin d)), v₀⟫| *
        ojaMartingaleDiffSubEnv θ δ |⟪x, v₀⟫| |⟪x, orthoUnitVec hd v₀ u⟫|
          (‖projOrtho v₀ (orthoUnitVec hd v₀ u) x‖ ^ 2 / (d : ℝ)) := by
  have hr := abs_inner_sphere_le_one hv₀ u
  have hsub : ojaMartingaleDiff hd θ δ v₀ u x - ojaSimpleMartingaleDiff hd δ v₀ u x =
      δ * ⟪(u : EuclideanSpace ℝ (Fin d)), v₀⟫ * (⟪x, v₀⟫ ^ 2 - (θ ^ 2 + 1)) +
        δ * (Real.sqrt (1 - ⟪(u : EuclideanSpace ℝ (Fin d)), v₀⟫ ^ 2) - 1) *
          ⟪x, v₀⟫ * ⟪x, orthoUnitVec hd v₀ u⟫ -
        δ * ⟪(u : EuclideanSpace ℝ (Fin d)), v₀⟫ *
          (⟪x, (u : EuclideanSpace ℝ (Fin d))⟫ ^ 2 -
            (θ ^ 2 * ⟪(u : EuclideanSpace ℝ (Fin d)), v₀⟫ ^ 2 + 1)) -
        δ ^ 2 * ⟪(u : EuclideanSpace ℝ (Fin d)), v₀⟫ *
          (⟪x, (u : EuclideanSpace ℝ (Fin d))⟫ ^ 2 *
              (‖projOrtho v₀ (orthoUnitVec hd v₀ u) x‖ ^ 2 / (d : ℝ)) -
            (((d : ℝ) - 2) / (d : ℝ)) *
              (θ ^ 2 * ⟪(u : EuclideanSpace ℝ (Fin d)), v₀⟫ ^ 2 + 1)) / 2 := by
    rw [ojaMartingaleDiff_def, ojaSimpleMartingaleDiff_def]; ring
  rw [hsub, ojaMartingaleDiffSubEnv_def]
  exact abs_martingale_split_real θ δ (by exact_mod_cast hd : (2 : ℝ) ≤ d) hr
    (sphere_B_sq_le hd hv₀ u x) (sq_nonneg _) le_rfl (abs_sqrt_one_sub_sq_sub_one_le hr)

private lemma abs_ojaRemainder_real {dR θ δ r A C B Dsq s : ℝ} (hd : 2 ≤ dR) (hδ : 0 ≤ δ)
    (hr : |r| ≤ 1) (hs_nn : 0 ≤ s) (hs_sq : s ^ 2 = 1 - r ^ 2) (hB : B = r * A + s * C)
    (hD : 0 ≤ Dsq) :
    let w := 2 * (δ / dR) * B ^ 2 + (δ / dR) ^ 2 * B ^ 2 * (A ^ 2 + C ^ 2 + Dsq)
    |dR ^ 2 * ((r + (δ / dR) * A * B) / Real.sqrt (1 + w) -
      ((1 + δ * (θ ^ 2 - δ / 2) / dR) * r - δ * θ ^ 2 * (1 + δ / 2) * r ^ 3 / dR +
        (δ * r * (A ^ 2 - (θ ^ 2 + 1)) + δ * s * A * C - δ * r * (B ^ 2 - (θ ^ 2 * r ^ 2 + 1)) -
          δ ^ 2 * r * (B ^ 2 * (Dsq / dR) - ((dR - 2) / dR) * (θ ^ 2 * r ^ 2 + 1)) / 2) /
        dR))| ≤
      ojaRemainderEnv θ δ |A| |C| (Dsq / dR) := by
  intro w
  have hd_pos : 0 < dR := by linarith
  have hd_ne : dR ≠ 0 := hd_pos.ne'
  have hr2 : r ^ 2 ≤ 1 := by nlinarith [sq_abs r, abs_nonneg r]
  obtain ⟨hB_abs, hB2⟩ := real_B_bounds hr hs_nn hs_sq hB
  have hw_nn : 0 ≤ w := by dsimp [w]; positivity
  set err : ℝ := 1 / Real.sqrt (1 + w) - (1 - w / 2)
  have herr : |err| ≤ (3 / 8) * w ^ 2 := abs_inv_sqrt_one_add_sub_le hw_nn
  have hdiv : (r + (δ / dR) * A * B) / Real.sqrt (1 + w) =
      (r + (δ / dR) * A * B) * (1 - w / 2 + err) := by dsimp [err]; ring
  have halg : dR ^ 2 * ((r + (δ / dR) * A * B) * (1 - w / 2 + err) -
      ((1 + δ * (θ ^ 2 - δ / 2) / dR) * r - δ * θ ^ 2 * (1 + δ / 2) * r ^ 3 / dR +
        (δ * r * (A ^ 2 - (θ ^ 2 + 1)) + δ * s * A * C - δ * r * (B ^ 2 - (θ ^ 2 * r ^ 2 + 1)) -
          δ ^ 2 * r * (B ^ 2 * (Dsq / dR) - ((dR - 2) / dR) * (θ ^ 2 * r ^ 2 + 1)) / 2) / dR)) =
      -(δ ^ 2 / 2) * r * B ^ 2 * (A ^ 2 + C ^ 2) + δ ^ 2 * r * (θ ^ 2 * r ^ 2 + 1) -
        (δ / 2) * (A * B) * (dR * w) + (r + (δ / dR) * (A * B)) * (dR ^ 2 * err) := by
    dsimp only [w]; field_simp [hd_ne]; rw [hB]; ring
  set q : ℝ := |A| ^ 2 + |C| ^ 2
  set W : ℝ := 2 * |δ| * q + δ ^ 2 * q * (q + Dsq / dR)
  have hd_abs : |δ| = δ := abs_of_nonneg hδ
  have hq_nn : 0 ≤ q := by positivity
  have hq_eq : A ^ 2 + C ^ 2 = q := by simp [q, sq_abs]
  have hD_nn : 0 ≤ Dsq / dR := div_nonneg hD hd_pos.le
  have hdw_nn : 0 ≤ dR * w := mul_nonneg hd_pos.le hw_nn
  have hdw_le : dR * w ≤ W := by
    have hdw_eq : dR * w = 2 * δ * B ^ 2 + δ ^ 2 * B ^ 2 * ((A ^ 2 + C ^ 2) / dR + Dsq / dR) := by
      dsimp only [w]; field_simp [hd_ne]
    have hq_div : (A ^ 2 + C ^ 2) / dR ≤ q := by rw [hq_eq]; exact div_le_self hq_nn (by linarith)
    have hsum_nn : 0 ≤ (A ^ 2 + C ^ 2) / dR + Dsq / dR :=
      add_nonneg (div_nonneg (by positivity) hd_pos.le) hD_nn
    rw [hdw_eq]; dsimp only [W]; rw [hd_abs]
    have h1 : 2 * δ * B ^ 2 ≤ 2 * δ * q := by gcongr
    have h2 : δ ^ 2 * B ^ 2 * ((A ^ 2 + C ^ 2) / dR + Dsq / dR) ≤ δ ^ 2 * q * (q + Dsq / dR) := by
      gcongr
    linarith
  have hAB : |A * B| ≤ |A| * (|A| + |C|) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hB_abs (abs_nonneg A)
  have ht1 : |-(δ ^ 2 / 2) * r * B ^ 2 * (A ^ 2 + C ^ 2)| ≤ (δ ^ 2 / 2) * q ^ 2 := by
    rw [hq_eq, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ δ ^ 2 / 2),
      abs_of_nonneg (sq_nonneg B), abs_of_nonneg hq_nn]
    have : δ ^ 2 / 2 * |r| * B ^ 2 * q ≤ δ ^ 2 / 2 * 1 * q * q := by gcongr
    linarith
  have ht2 : |δ ^ 2 * r * (θ ^ 2 * r ^ 2 + 1)| ≤ δ ^ 2 * (θ ^ 2 + 1) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg δ),
      abs_of_nonneg (by positivity : 0 ≤ θ ^ 2 * r ^ 2 + 1)]
    have hθr : θ ^ 2 * r ^ 2 + 1 ≤ θ ^ 2 + 1 := by
      linarith [mul_le_of_le_one_right (sq_nonneg θ) hr2]
    have : δ ^ 2 * |r| * (θ ^ 2 * r ^ 2 + 1) ≤ δ ^ 2 * 1 * (θ ^ 2 + 1) := by gcongr
    linarith
  have ht3 : |(δ / 2) * (A * B) * (dR * w)| ≤ (|δ| / 2) * (|A| * (|A| + |C|)) * W := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ δ / 2), abs_of_nonneg hdw_nn, hd_abs]
    gcongr
  have ht4 : |(r + (δ / dR) * (A * B)) * (dR ^ 2 * err)| ≤
      (1 + |δ| * (|A| * (|A| + |C|))) * ((3 / 8) * W ^ 2) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg dR)]
    have hleft : |r + (δ / dR) * (A * B)| ≤ 1 + |δ| * (|A| * (|A| + |C|)) := by
      have hdiv_le : δ / dR ≤ |δ| := by rw [hd_abs]; exact div_le_self hδ (by linarith)
      calc |r + (δ / dR) * (A * B)| ≤ |r| + |(δ / dR) * (A * B)| := abs_add_le _ _
        _ = |r| + (δ / dR) * |A * B| := by rw [abs_mul, abs_of_nonneg (div_nonneg hδ hd_pos.le)]
        _ ≤ 1 + |δ| * (|A| * (|A| + |C|)) := by gcongr
    have hright : dR ^ 2 * |err| ≤ (3 / 8) * W ^ 2 := by
      calc dR ^ 2 * |err| ≤ dR ^ 2 * ((3 / 8) * w ^ 2) := by gcongr
        _ = (3 / 8) * (dR * w) ^ 2 := by ring
        _ ≤ (3 / 8) * W ^ 2 := by gcongr
    gcongr
  rw [hdiv, halg, ojaRemainderEnv_def]
  have h1 := abs_add_le (-(δ ^ 2 / 2) * r * B ^ 2 * (A ^ 2 + C ^ 2) +
    δ ^ 2 * r * (θ ^ 2 * r ^ 2 + 1) - (δ / 2) * (A * B) * (dR * w))
    ((r + (δ / dR) * (A * B)) * (dR ^ 2 * err))
  have h2 := abs_sub (-(δ ^ 2 / 2) * r * B ^ 2 * (A ^ 2 + C ^ 2) +
    δ ^ 2 * r * (θ ^ 2 * r ^ 2 + 1)) ((δ / 2) * (A * B) * (dR * w))
  have h3 := abs_add_le (-(δ ^ 2 / 2) * r * B ^ 2 * (A ^ 2 + C ^ 2))
    (δ ^ 2 * r * (θ ^ 2 * r ^ 2 + 1))
  linarith

/-- Pointwise past-independent envelope bound for `|ojaRemainder|` uniformly in `d ≥ 2`. -/
theorem abs_ojaRemainder_le {d : ℕ} (hd : 2 ≤ d) (θ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    {v₀ : EuclideanSpace ℝ (Fin d)} (hv₀ : ‖v₀‖ = 1)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (x : EuclideanSpace ℝ (Fin d)) :
    |ojaRemainder hd θ δ v₀ u x| ≤
      ojaRemainderEnv θ δ |⟪x, v₀⟫| |⟪x, orthoUnitVec hd v₀ u⟫|
        (‖projOrtho v₀ (orthoUnitVec hd v₀ u) x‖ ^ 2 / (d : ℝ)) := by
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hnext : ⟪(ojaStep δ u x : EuclideanSpace ℝ (Fin d)), v₀⟫ =
      (⟪(u : EuclideanSpace ℝ (Fin d)), v₀⟫ +
        (δ / (d : ℝ)) * ⟪x, v₀⟫ * ⟪x, (u : EuclideanSpace ℝ (Fin d))⟫) /
      Real.sqrt (1 + 2 * (δ / (d : ℝ)) * ⟪x, (u : EuclideanSpace ℝ (Fin d))⟫ ^ 2 +
        (δ / (d : ℝ)) ^ 2 * ⟪x, (u : EuclideanSpace ℝ (Fin d))⟫ ^ 2 * ‖x‖ ^ 2) := by
    simpa only [ojaOverlap_def, ojaIterate_zero, ojaIterate_succ] using
      ojaOverlap_succ hδ v₀ u (fun _ ↦ x) 0
  have hnorm_x := norm_sq_decomp_ortho hv₀ (norm_orthoUnitVec hd v₀ u)
    (inner_orthoUnitVec_eq_zero hd hv₀ u) x
  rw [ojaRemainder_def, hnext, hnorm_x, ojaMartingaleDiff_def, alpha_def, beta_def]
  have hadd : 1 + 2 * (δ / (d : ℝ)) * ⟪x, (u : EuclideanSpace ℝ (Fin d))⟫ ^ 2 +
      (δ / (d : ℝ)) ^ 2 * ⟪x, (u : EuclideanSpace ℝ (Fin d))⟫ ^ 2 *
        (⟪x, v₀⟫ ^ 2 + ⟪x, orthoUnitVec hd v₀ u⟫ ^ 2 +
          ‖projOrtho v₀ (orthoUnitVec hd v₀ u) x‖ ^ 2) =
      1 + (2 * (δ / (d : ℝ)) * ⟪x, (u : EuclideanSpace ℝ (Fin d))⟫ ^ 2 +
        (δ / (d : ℝ)) ^ 2 * ⟪x, (u : EuclideanSpace ℝ (Fin d))⟫ ^ 2 *
          (⟪x, v₀⟫ ^ 2 + ⟪x, orthoUnitVec hd v₀ u⟫ ^ 2 +
            ‖projOrtho v₀ (orthoUnitVec hd v₀ u) x‖ ^ 2)) := by ring
  rw [hadd]
  exact abs_ojaRemainder_real hd_ge2 hδ (abs_inner_sphere_le_one hv₀ u) (Real.sqrt_nonneg _)
    (Real.sq_sqrt (by linarith [sphere_overlap_sq_le_one hv₀ u]))
    (inner_sphere_decomp hd hv₀ u x) (sq_nonneg _)

/-! ### 3. Measurability and Uniform-in-$(d, k)$ Moment Bounds -/

private lemma measurable_ojaMartingaleDiff_pair {d : ℕ} (hd : 2 ≤ d) (θ δ : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d)) :
    Measurable fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
      EuclideanSpace ℝ (Fin d) ↦ ojaMartingaleDiff hd θ δ v₀ p.1 p.2 := by
  have he : Measurable fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
      EuclideanSpace ℝ (Fin d) ↦ orthoUnitVec hd v₀ p.1 :=
    (measurable_orthoUnitVec hd v₀).comp measurable_fst
  have hA : Measurable fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
      EuclideanSpace ℝ (Fin d) ↦ ⟪p.2, v₀⟫ := by fun_prop
  have hC : Measurable fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
      EuclideanSpace ℝ (Fin d) ↦ ⟪p.2, orthoUnitVec hd v₀ p.1⟫ :=
    continuous_inner.measurable.comp (measurable_snd.prodMk he)
  have hproj : Measurable fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
      EuclideanSpace ℝ (Fin d) ↦ projOrtho v₀ (orthoUnitVec hd v₀ p.1) p.2 := by
    rw [show (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
        EuclideanSpace ℝ (Fin d) ↦ projOrtho v₀ (orthoUnitVec hd v₀ p.1) p.2) =
        fun p ↦ p.2 - ⟪p.2, v₀⟫ • v₀ -
          ⟪p.2, orthoUnitVec hd v₀ p.1⟫ • orthoUnitVec hd v₀ p.1 from
      funext fun p ↦ projOrtho_def v₀ _ p.2]
    fun_prop
  have hEq : (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
      EuclideanSpace ℝ (Fin d) ↦ ojaMartingaleDiff hd θ δ v₀ p.1 p.2) =
      fun p ↦ δ * ⟪(p.1 : EuclideanSpace ℝ (Fin d)), v₀⟫ * (⟪p.2, v₀⟫ ^ 2 - (θ ^ 2 + 1)) +
        δ * Real.sqrt (1 - ⟪(p.1 : EuclideanSpace ℝ (Fin d)), v₀⟫ ^ 2) *
          ⟪p.2, v₀⟫ * ⟪p.2, orthoUnitVec hd v₀ p.1⟫ -
        δ * ⟪(p.1 : EuclideanSpace ℝ (Fin d)), v₀⟫ *
          (⟪p.2, (p.1 : EuclideanSpace ℝ (Fin d))⟫ ^ 2 -
            (θ ^ 2 * ⟪(p.1 : EuclideanSpace ℝ (Fin d)), v₀⟫ ^ 2 + 1)) -
        δ ^ 2 * ⟪(p.1 : EuclideanSpace ℝ (Fin d)), v₀⟫ *
          (⟪p.2, (p.1 : EuclideanSpace ℝ (Fin d))⟫ ^ 2 *
              (‖projOrtho v₀ (orthoUnitVec hd v₀ p.1) p.2‖ ^ 2 / (d : ℝ)) -
            (((d : ℝ) - 2) / (d : ℝ)) *
              (θ ^ 2 * ⟪(p.1 : EuclideanSpace ℝ (Fin d)), v₀⟫ ^ 2 + 1)) / 2 :=
    funext fun p ↦ ojaMartingaleDiff_def hd θ δ v₀ p.1 p.2
  rw [hEq]
  fun_prop

private lemma measurable_ojaRemainder_pair {d : ℕ} (hd : 2 ≤ d) (θ δ : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d)) :
    Measurable fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
      EuclideanSpace ℝ (Fin d) ↦ ojaRemainder hd θ δ v₀ p.1 p.2 := by
  have hstep : Measurable fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
      EuclideanSpace ℝ (Fin d) ↦ ojaStep δ p.1 p.2 := measurable_ojaStep δ
  have hM := measurable_ojaMartingaleDiff_pair hd θ δ v₀
  have hEq : (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
      EuclideanSpace ℝ (Fin d) ↦ ojaRemainder hd θ δ v₀ p.1 p.2) =
      fun p ↦ (d : ℝ) ^ 2 *
        (⟪(ojaStep δ p.1 p.2 : EuclideanSpace ℝ (Fin d)), v₀⟫ -
          ((1 + alpha θ δ / (d : ℝ)) * ⟪(p.1 : EuclideanSpace ℝ (Fin d)), v₀⟫ -
            beta θ δ * ⟪(p.1 : EuclideanSpace ℝ (Fin d)), v₀⟫ ^ 3 / (d : ℝ) +
            ojaMartingaleDiff hd θ δ v₀ p.1 p.2 / (d : ℝ))) :=
    funext fun p ↦ ojaRemainder_def hd θ δ v₀ p.1 p.2
  rw [hEq]
  fun_prop

section Measurability

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
  {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
  {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}

private lemma measurable_ojaIterate_prod_sample (δ : ℝ)
    (hvHat₀_meas : Measurable vHat₀) (hX_meas : ∀ j, Measurable (X j)) (k : ℕ) :
    Measurable[streamingFiltration vHat₀ X hvHat₀_meas hX_meas (k + 1)]
      (fun ω ↦ (ojaIterate δ (vHat₀ ω) (fun j ↦ X j ω) k, X k ω)) :=
  ((measurable_ojaIterate_streamingFiltration δ vHat₀ X hvHat₀_meas hX_meas k).mono
    ((streamingFiltration vHat₀ X hvHat₀_meas hX_meas).mono (Nat.le_succ k)) le_rfl).prodMk
    (measurable_sample_streamingFiltration vHat₀ X hvHat₀_meas hX_meas (Nat.lt_succ_self k))

/-- Adaptedness of the martingale difference $M_k$ to $\mathcal{F}_{k+1}$. -/
theorem measurable_ojaMartingaleDiff (hd : 2 ≤ d) (θ δ : ℝ) (v₀ : EuclideanSpace ℝ (Fin d))
    (hvHat₀_meas : Measurable vHat₀) (hX_meas : ∀ j, Measurable (X j)) (k : ℕ) :
    Measurable[streamingFiltration vHat₀ X hvHat₀_meas hX_meas (k + 1)]
      (fun ω ↦ ojaMartingaleDiff hd θ δ v₀
        (ojaIterate δ (vHat₀ ω) (fun j ↦ X j ω) k) (X k ω)) := by
  simpa only [Function.comp_def] using
    (measurable_ojaMartingaleDiff_pair hd θ δ v₀).comp
      (measurable_ojaIterate_prod_sample δ hvHat₀_meas hX_meas k)

/-- Adaptedness of the simplified martingale difference $\tilde M_k$ to $\mathcal{F}_{k+1}$. -/
theorem measurable_ojaSimpleMartingaleDiff (hd : 2 ≤ d) (δ : ℝ) (v₀ : EuclideanSpace ℝ (Fin d))
    (hvHat₀_meas : Measurable vHat₀) (hX_meas : ∀ j, Measurable (X j)) (k : ℕ) :
    Measurable[streamingFiltration vHat₀ X hvHat₀_meas hX_meas (k + 1)]
      (fun ω ↦ ojaSimpleMartingaleDiff hd δ v₀
        (ojaIterate δ (vHat₀ ω) (fun j ↦ X j ω) k) (X k ω)) := by
  have hpair : Measurable fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
      EuclideanSpace ℝ (Fin d) ↦ ojaSimpleMartingaleDiff hd δ v₀ p.1 p.2 := by
    have he : Measurable fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
        EuclideanSpace ℝ (Fin d) ↦ orthoUnitVec hd v₀ p.1 :=
      (measurable_orthoUnitVec hd v₀).comp measurable_fst
    change Measurable fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
      EuclideanSpace ℝ (Fin d) ↦ δ * ⟪p.2, v₀⟫ * ⟪p.2, orthoUnitVec hd v₀ p.1⟫
    fun_prop
  simpa only [Function.comp_def] using
    hpair.comp (measurable_ojaIterate_prod_sample δ hvHat₀_meas hX_meas k)

/-- Adaptedness of the remainder $R_k$ to $\mathcal{F}_{k+1}$. -/
theorem measurable_ojaRemainder (hd : 2 ≤ d) (θ δ : ℝ) (v₀ : EuclideanSpace ℝ (Fin d))
    (hvHat₀_meas : Measurable vHat₀) (hX_meas : ∀ j, Measurable (X j)) (k : ℕ) :
    Measurable[streamingFiltration vHat₀ X hvHat₀_meas hX_meas (k + 1)]
      (fun ω ↦ ojaRemainder hd θ δ v₀
        (ojaIterate δ (vHat₀ ω) (fun j ↦ X j ω) k) (X k ω)) := by
  simpa only [Function.comp_def] using
    (measurable_ojaRemainder_pair hd θ δ v₀).comp
      (measurable_ojaIterate_prod_sample δ hvHat₀_meas hX_meas k)

end Measurability

private lemma isProbabilityMeasure_chiSquared_sub_two {d : ℕ} (hd : 2 ≤ d) :
    IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - 2)) :=
  TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (by
    have h2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith)

private lemma isProbabilityMeasure_orthoComponentLaw {d : ℕ} (hd : 2 ≤ d) (θ : ℝ) :
    IsProbabilityMeasure (orthoComponentLaw d θ) := by
  rw [orthoComponentLaw_def]
  have _ := isProbabilityMeasure_chiSquared_sub_two hd
  infer_instance

private lemma abs_add_pow_le (x y : ℝ) (j : ℕ) : |x + y| ^ j ≤ 2 ^ j * (|x| ^ j + |y| ^ j) := by
  have h1 : |x + y| ≤ 2 * max |x| |y| := by
    calc |x + y| ≤ |x| + |y| := abs_add_le x y
      _ ≤ max |x| |y| + max |x| |y| := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * max |x| |y| := by ring
  have h2 : max |x| |y| ^ j ≤ |x| ^ j + |y| ^ j := by
    rcases le_total |x| |y| with h | h
    · rw [max_eq_right h]; linarith [pow_nonneg (abs_nonneg x) j]
    · rw [max_eq_left h]; linarith [pow_nonneg (abs_nonneg y) j]
  calc |x + y| ^ j ≤ (2 * max |x| |y|) ^ j := pow_le_pow_left₀ (abs_nonneg _) h1 j
    _ = 2 ^ j * max |x| |y| ^ j := mul_pow 2 (max |x| |y|) j
    _ ≤ 2 ^ j * (|x| ^ j + |y| ^ j) := mul_le_mul_of_nonneg_left h2 (by positivity)

private lemma abs_mul_pow_le (x y : ℝ) (j : ℕ) : |x * y| ^ j ≤ |x| ^ (2 * j) + |y| ^ (2 * j) := by
  rw [abs_mul, mul_pow, show 2 * j = j * 2 by ring, pow_mul, pow_mul]
  nlinarith [sq_nonneg (|x| ^ j - |y| ^ j), pow_nonneg (abs_nonneg x) j,
    pow_nonneg (abs_nonneg y) j]

/-- Closure predicate for functions `F : ℝ → ℝ → ℝ → ℝ` having uniform-in-$d$ polynomial moments
of all orders when evaluated at `(|q.1|, |q.2.1|, q.2.2 / d)` under `orthoComponentLaw d θ`. -/
private def HasUniformMoments (θ : ℝ) (F : ℝ → ℝ → ℝ → ℝ) : Prop :=
  Measurable (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) ∧
  ∀ j : ℕ, ∃ C > 0, ∀ d : ℕ, 2 ≤ d →
    Integrable (fun q : ℝ × ℝ × ℝ ↦ |F |q.1| |q.2.1| (q.2.2 / (d : ℝ))| ^ j)
      (orthoComponentLaw d θ) ∧
    ∫ q, |F |q.1| |q.2.1| (q.2.2 / (d : ℝ))| ^ j ∂orthoComponentLaw d θ ≤ C

private lemma hasUniformMoments_const (θ k : ℝ) : HasUniformMoments θ (fun _ _ _ ↦ k) := by
  refine ⟨measurable_const, fun j ↦ ⟨|k| ^ j + 1, by positivity, fun d hd ↦ ?_⟩⟩
  have _ := isProbabilityMeasure_orthoComponentLaw hd θ
  exact ⟨integrable_const _, by rw [integral_const, probReal_univ, one_smul]; linarith⟩

private lemma hasUniformMoments_fst (θ : ℝ) : HasUniformMoments θ (fun a _ _ ↦ a) := by
  refine ⟨measurable_fst, fun j ↦ ?_⟩
  have hnn : 0 ≤ ∫ x, |x| ^ j ∂gaussianReal 0 (spikeVar θ) :=
    integral_nonneg fun x ↦ pow_nonneg (abs_nonneg x) j
  refine ⟨(∫ x, |x| ^ j ∂gaussianReal 0 (spikeVar θ)) + 1, by linarith, fun d hd ↦ ?_⟩
  have _ := isProbabilityMeasure_chiSquared_sub_two hd
  rw [orthoComponentLaw_def]
  have hEq : (fun q : ℝ × ℝ × ℝ ↦ |(|q.1|)| ^ j) = fun q ↦ |q.1| ^ j :=
    funext fun q ↦ by simp only [abs_abs]
  rw [hEq]
  refine ⟨(integral_abs_pow_gaussianReal_bound (spikeVar θ) j).comp_fst _, ?_⟩
  rw [integral_fun_fst (f := fun x : ℝ ↦ |x| ^ j), probReal_univ, one_smul]; linarith

private lemma hasUniformMoments_snd_fst (θ : ℝ) : HasUniformMoments θ (fun _ c _ ↦ c) := by
  refine ⟨measurable_fst.comp measurable_snd, fun j ↦ ?_⟩
  have hnn : 0 ≤ ∫ x, |x| ^ j ∂gaussianReal 0 1 :=
    integral_nonneg fun x ↦ pow_nonneg (abs_nonneg x) j
  refine ⟨(∫ x, |x| ^ j ∂gaussianReal 0 1) + 1, by linarith, fun d hd ↦ ?_⟩
  have _ := isProbabilityMeasure_chiSquared_sub_two hd
  rw [orthoComponentLaw_def]
  have hEq : (fun q : ℝ × ℝ × ℝ ↦ |(|q.2.1|)| ^ j) = fun q ↦ |q.2.1| ^ j :=
    funext fun q ↦ by simp only [abs_abs]
  rw [hEq]
  refine ⟨((integral_abs_pow_gaussianReal_bound 1 j).comp_fst _).comp_snd _, ?_⟩
  rw [integral_fun_snd (f := fun p : ℝ × ℝ ↦ |p.1| ^ j), probReal_univ, one_smul,
    integral_fun_fst (f := fun x : ℝ ↦ |x| ^ j), probReal_univ, one_smul]
  linarith

private lemma hasUniformMoments_snd_snd (θ : ℝ) : HasUniformMoments θ (fun _ _ z ↦ z) := by
  refine ⟨measurable_snd.comp measurable_snd, fun j ↦ ?_⟩
  obtain ⟨C, hC_pos, hC⟩ := integral_abs_pow_chiSquared_div_le j
  refine ⟨C, hC_pos, fun d hd ↦ ?_⟩
  have _ := isProbabilityMeasure_chiSquared_sub_two hd
  obtain ⟨hint_raw, hbd⟩ := hC d hd
  have hint_abs : Integrable (fun z : ℝ ↦ |z / (d : ℝ)| ^ j)
      (TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - 2)) := by
    simpa only [Real.norm_eq_abs, abs_pow] using hint_raw.norm
  rw [orthoComponentLaw_def]
  dsimp only
  refine ⟨(hint_abs.comp_snd _).comp_snd _, ?_⟩
  rw [integral_fun_snd (f := fun p : ℝ × ℝ ↦ |p.2 / (d : ℝ)| ^ j), probReal_univ, one_smul,
    integral_fun_snd (f := fun z : ℝ ↦ |z / (d : ℝ)| ^ j), probReal_univ, one_smul]
  exact hbd

private lemma HasUniformMoments.add {θ : ℝ} {F G : ℝ → ℝ → ℝ → ℝ}
    (hF : HasUniformMoments θ F) (hG : HasUniformMoments θ G) :
    HasUniformMoments θ (fun a c z ↦ F a c z + G a c z) := by
  refine ⟨hF.1.add hG.1, fun j ↦ ?_⟩
  obtain ⟨CF, hCF_pos, hCF⟩ := hF.2 j
  obtain ⟨CG, hCG_pos, hCG⟩ := hG.2 j
  refine ⟨2 ^ j * (CF + CG), by positivity, fun d hd ↦ ?_⟩
  obtain ⟨hFi, hFb⟩ := hCF d hd
  obtain ⟨hGi, hGb⟩ := hCG d hd
  have hmeas : Measurable fun q : ℝ × ℝ × ℝ ↦
      |F |q.1| |q.2.1| (q.2.2 / (d : ℝ)) + G |q.1| |q.2.1| (q.2.2 / (d : ℝ))| ^ j := by
    have hq : Measurable fun q : ℝ × ℝ × ℝ ↦ (|q.1|, |q.2.1|, q.2.2 / (d : ℝ)) := by fun_prop
    exact (continuous_abs.measurable.comp ((hF.1.add hG.1).comp hq)).pow_const j
  have hdom : Integrable (fun q : ℝ × ℝ × ℝ ↦
      2 ^ j * (|F |q.1| |q.2.1| (q.2.2 / (d : ℝ))| ^ j +
        |G |q.1| |q.2.1| (q.2.2 / (d : ℝ))| ^ j)) (orthoComponentLaw d θ) :=
    (hFi.add hGi).const_mul (2 ^ j)
  have hle : ∀ q : ℝ × ℝ × ℝ,
      |F |q.1| |q.2.1| (q.2.2 / (d : ℝ)) + G |q.1| |q.2.1| (q.2.2 / (d : ℝ))| ^ j ≤
        2 ^ j * (|F |q.1| |q.2.1| (q.2.2 / (d : ℝ))| ^ j +
          |G |q.1| |q.2.1| (q.2.2 / (d : ℝ))| ^ j) := fun q ↦ abs_add_pow_le _ _ j
  have hint := hdom.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun q ↦ by
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) j)]; exact hle q)
  refine ⟨hint, (integral_mono hint hdom hle).trans ?_⟩
  rw [integral_const_mul, integral_add hFi hGi]
  gcongr

private lemma HasUniformMoments.mul {θ : ℝ} {F G : ℝ → ℝ → ℝ → ℝ}
    (hF : HasUniformMoments θ F) (hG : HasUniformMoments θ G) :
    HasUniformMoments θ (fun a c z ↦ F a c z * G a c z) := by
  refine ⟨hF.1.mul hG.1, fun j ↦ ?_⟩
  obtain ⟨CF, hCF_pos, hCF⟩ := hF.2 (2 * j)
  obtain ⟨CG, hCG_pos, hCG⟩ := hG.2 (2 * j)
  refine ⟨CF + CG, by linarith, fun d hd ↦ ?_⟩
  obtain ⟨hFi, hFb⟩ := hCF d hd
  obtain ⟨hGi, hGb⟩ := hCG d hd
  have hmeas : Measurable fun q : ℝ × ℝ × ℝ ↦
      |F |q.1| |q.2.1| (q.2.2 / (d : ℝ)) * G |q.1| |q.2.1| (q.2.2 / (d : ℝ))| ^ j := by
    have hq : Measurable fun q : ℝ × ℝ × ℝ ↦ (|q.1|, |q.2.1|, q.2.2 / (d : ℝ)) := by fun_prop
    exact (continuous_abs.measurable.comp ((hF.1.mul hG.1).comp hq)).pow_const j
  have hdom : Integrable (fun q : ℝ × ℝ × ℝ ↦
      |F |q.1| |q.2.1| (q.2.2 / (d : ℝ))| ^ (2 * j) +
        |G |q.1| |q.2.1| (q.2.2 / (d : ℝ))| ^ (2 * j)) (orthoComponentLaw d θ) := hFi.add hGi
  have hle : ∀ q : ℝ × ℝ × ℝ,
      |F |q.1| |q.2.1| (q.2.2 / (d : ℝ)) * G |q.1| |q.2.1| (q.2.2 / (d : ℝ))| ^ j ≤
        |F |q.1| |q.2.1| (q.2.2 / (d : ℝ))| ^ (2 * j) +
          |G |q.1| |q.2.1| (q.2.2 / (d : ℝ))| ^ (2 * j) := fun q ↦ abs_mul_pow_le _ _ j
  have hint := hdom.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun q ↦ by
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) j)]; exact hle q)
  refine ⟨hint, (integral_mono hint hdom hle).trans ?_⟩
  rw [integral_add hFi hGi]
  exact add_le_add hFb hGb

private lemma HasUniformMoments.pow {θ : ℝ} {F : ℝ → ℝ → ℝ → ℝ}
    (hF : HasUniformMoments θ F) (m : ℕ) :
    HasUniformMoments θ (fun a c z ↦ F a c z ^ m) := by
  refine ⟨hF.1.pow_const m, fun j ↦ ?_⟩
  obtain ⟨C, hC_pos, hC⟩ := hF.2 (m * j)
  refine ⟨C, hC_pos, fun d hd ↦ ?_⟩
  have hEq : (fun q : ℝ × ℝ × ℝ ↦ |F |q.1| |q.2.1| (q.2.2 / (d : ℝ)) ^ m| ^ j) =
      fun q ↦ |F |q.1| |q.2.1| (q.2.2 / (d : ℝ))| ^ (m * j) :=
    funext fun q ↦ by rw [abs_pow, ← pow_mul]
  rw [hEq]
  exact hC d hd

/-- Uniform-in-$d$ integrability and moment bound for any monomial $|a|^p |c|^q |z / d|^m$ under
`orthoComponentLaw d θ`. -/
theorem exists_poly_moment_bound (θ : ℝ) (p q m : ℕ) :
    ∃ C > 0, ∀ d : ℕ, 2 ≤ d →
      Integrable (fun t : ℝ × ℝ × ℝ ↦ |t.1| ^ p * |t.2.1| ^ q * |t.2.2 / (d : ℝ)| ^ m)
        (orthoComponentLaw d θ) ∧
      ∫ t, |t.1| ^ p * |t.2.1| ^ q * |t.2.2 / (d : ℝ)| ^ m ∂orthoComponentLaw d θ ≤ C := by
  have hm : HasUniformMoments θ (fun a c z ↦ a ^ p * c ^ q * z ^ m) :=
    (((hasUniformMoments_fst θ).pow p).mul ((hasUniformMoments_snd_fst θ).pow q)).mul
      ((hasUniformMoments_snd_snd θ).pow m)
  obtain ⟨C, hC_pos, hC⟩ := hm.2 1
  refine ⟨C, hC_pos, fun d hd ↦ ?_⟩
  have hEq : (fun t : ℝ × ℝ × ℝ ↦ |(|t.1| ^ p * |t.2.1| ^ q * (t.2.2 / (d : ℝ)) ^ m)| ^ 1) =
      fun t ↦ |t.1| ^ p * |t.2.1| ^ q * |t.2.2 / (d : ℝ)| ^ m := funext fun t ↦ by
    rw [pow_one, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow, abs_abs, abs_abs]
  simpa only [hEq] using hC d hd

private lemma hasUniformMoments_ojaMartingaleEnv (θ δ : ℝ) :
    HasUniformMoments θ (ojaMartingaleEnv θ δ) := by
  have hA := hasUniformMoments_fst θ
  have hC := hasUniformMoments_snd_fst θ
  have hD := hasUniformMoments_snd_snd θ
  have h1 := (((hasUniformMoments_const θ 2).mul (hA.pow 2)).add (hC.pow 2)).add (hA.mul hC)
  have h2 := h1.add (hasUniformMoments_const θ (2 * (θ ^ 2 + 1)))
  have h3 := (((hA.pow 2).add (hC.pow 2)).mul hD).add (hasUniformMoments_const θ (θ ^ 2 + 1))
  exact ((hasUniformMoments_const θ |δ|).mul h2).add
    ((hasUniformMoments_const θ (δ ^ 2 / 2)).mul h3)

private lemma hasUniformMoments_ojaRemainderEnv (θ δ : ℝ) :
    HasUniformMoments θ (ojaRemainderEnv θ δ) := by
  have hA := hasUniformMoments_fst θ
  have hC := hasUniformMoments_snd_fst θ
  have hD := hasUniformMoments_snd_snd θ
  have hs := (hA.pow 2).add (hC.pow 2)
  have hW := ((hasUniformMoments_const θ (2 * |δ|)).mul hs).add
    (((hasUniformMoments_const θ (δ ^ 2)).mul hs).mul (hs.add hD))
  have hAC := hA.mul (hA.add hC)
  have ht1 := (hasUniformMoments_const θ (δ ^ 2 / 2)).mul (hs.pow 2)
  have ht2 := hasUniformMoments_const θ (δ ^ 2 * (θ ^ 2 + 1))
  have ht3 := ((hasUniformMoments_const θ (|δ| / 2)).mul hAC).mul hW
  have ht4 := ((hasUniformMoments_const θ 1).add ((hasUniformMoments_const θ |δ|).mul hAC)).mul
    ((hasUniformMoments_const θ (3 / 8)).mul (hW.pow 2))
  exact ((ht1.add ht2).add ht3).add ht4

private lemma HasUniformMoments.moment_bound_oja.{u} {θ : ℝ} {F : ℝ → ℝ → ℝ → ℝ}
    (hF : HasUniformMoments θ F) (hF_nn : ∀ {a c z}, 0 ≤ a → 0 ≤ c → 0 ≤ z → 0 ≤ F a c z)
    (δ : ℝ) (j : ℕ) :
    ∃ C > 0, ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {d : ℕ} (hd : 2 ≤ d) {v₀ : EuclideanSpace ℝ (Fin d)}, ‖v₀‖ = 1 →
      ∀ {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
        {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)},
      Measurable vHat₀ → (∀ i, Measurable (X i)) → iIndepFun X P →
      IndepFun vHat₀ (fun ω i ↦ X i ω) P →
      ∀ k, HasLaw (X k) (multivariateGaussian 0 (spikedCov θ v₀)) P →
      Integrable (fun ω ↦ F |⟪X k ω, v₀⟫|
        |⟪X k ω, orthoUnitVec hd v₀ (ojaIterate δ (vHat₀ ω) (fun i ↦ X i ω) k)⟫|
        (‖projOrtho v₀ (orthoUnitVec hd v₀ (ojaIterate δ (vHat₀ ω) (fun i ↦ X i ω) k))
          (X k ω)‖ ^ 2 / (d : ℝ)) ^ j) P ∧
      ∫ ω, F |⟪X k ω, v₀⟫|
        |⟪X k ω, orthoUnitVec hd v₀ (ojaIterate δ (vHat₀ ω) (fun i ↦ X i ω) k)⟫|
        (‖projOrtho v₀ (orthoUnitVec hd v₀ (ojaIterate δ (vHat₀ ω) (fun i ↦ X i ω) k))
          (X k ω)‖ ^ 2 / (d : ℝ)) ^ j ∂P ≤ C := by
  obtain ⟨C, hC_pos, hC⟩ := hF.2 j
  refine ⟨C, hC_pos, fun {Ω} _ {P} _ {d} hd {v₀} hv₀ {vHat₀} {X} hvHat₀_meas hX_meas hX_indep
      hv₀_indep k hXk_law ↦ ?_⟩
  have hu := measurable_ojaIterate_streamingFiltration δ vHat₀ X hvHat₀_meas hX_meas k
  have hT_law := (lemma_Xk_components_indep_joint hd θ hv₀ hvHat₀_meas hX_meas hX_indep hv₀_indep
    hXk_law hu).2
  obtain ⟨hint_law, hbd_law⟩ := hC d hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  let g : ℝ × ℝ × ℝ → ℝ := fun q ↦ |F |q.1| |q.2.1| (q.2.2 / (d : ℝ))| ^ j
  have hg_meas : Measurable g := by
    have hq : Measurable fun q : ℝ × ℝ × ℝ ↦ (|q.1|, |q.2.1|, q.2.2 / (d : ℝ)) := by fun_prop
    exact (continuous_abs.measurable.comp (hF.1.comp hq)).pow_const j
  have hEq : (fun ω ↦ F |⟪X k ω, v₀⟫|
      |⟪X k ω, orthoUnitVec hd v₀ (ojaIterate δ (vHat₀ ω) (fun i ↦ X i ω) k)⟫|
      (‖projOrtho v₀ (orthoUnitVec hd v₀ (ojaIterate δ (vHat₀ ω) (fun i ↦ X i ω) k))
        (X k ω)‖ ^ 2 / (d : ℝ)) ^ j) =
      g ∘ fun ω ↦ (⟪X k ω, v₀⟫,
        ⟪X k ω, orthoUnitVec hd v₀ (ojaIterate δ (vHat₀ ω) (fun i ↦ X i ω) k)⟫,
        ‖projOrtho v₀ (orthoUnitVec hd v₀ (ojaIterate δ (vHat₀ ω) (fun i ↦ X i ω) k))
          (X k ω)‖ ^ 2) := funext fun ω ↦ by
    simp only [Function.comp_apply, g,
      abs_of_nonneg (hF_nn (abs_nonneg _) (abs_nonneg _) (div_nonneg (sq_nonneg _) hd_pos.le))]
  rw [hEq]
  refine ⟨hT_law.integrable_fun_comp hint_law, ?_⟩
  rw [hT_law.integral_comp hg_meas.aestronglyMeasurable]
  exact hbd_law

/-- Uniform-in-$(d, k)$ moment bounds of all orders for `ojaMartingaleEnv`. -/
theorem ojaMartingaleEnv_moment_bound.{u} (θ δ : ℝ) (j : ℕ) :
    ∃ C > 0, ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {d : ℕ} (hd : 2 ≤ d) {v₀ : EuclideanSpace ℝ (Fin d)}, ‖v₀‖ = 1 →
      ∀ {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
        {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)},
      Measurable vHat₀ → (∀ i, Measurable (X i)) → iIndepFun X P →
      IndepFun vHat₀ (fun ω i ↦ X i ω) P →
      ∀ k, HasLaw (X k) (multivariateGaussian 0 (spikedCov θ v₀)) P →
      Integrable (fun ω ↦ ojaMartingaleEnv θ δ |⟪X k ω, v₀⟫|
        |⟪X k ω, orthoUnitVec hd v₀ (ojaIterate δ (vHat₀ ω) (fun i ↦ X i ω) k)⟫|
        (‖projOrtho v₀ (orthoUnitVec hd v₀ (ojaIterate δ (vHat₀ ω) (fun i ↦ X i ω) k))
          (X k ω)‖ ^ 2 / (d : ℝ)) ^ j) P ∧
      ∫ ω, ojaMartingaleEnv θ δ |⟪X k ω, v₀⟫|
        |⟪X k ω, orthoUnitVec hd v₀ (ojaIterate δ (vHat₀ ω) (fun i ↦ X i ω) k)⟫|
        (‖projOrtho v₀ (orthoUnitVec hd v₀ (ojaIterate δ (vHat₀ ω) (fun i ↦ X i ω) k))
          (X k ω)‖ ^ 2 / (d : ℝ)) ^ j ∂P ≤ C :=
  (hasUniformMoments_ojaMartingaleEnv θ δ).moment_bound_oja
    (fun ha hc hd ↦ ojaMartingaleEnv_nonneg θ δ ha hc hd) δ j

/-- Uniform-in-$(d, k)$ moment bounds of all orders for `ojaMartingaleDiffSubEnv`. -/
theorem ojaMartingaleDiffSubEnv_moment_bound.{u} (θ δ : ℝ) (j : ℕ) :
    ∃ C > 0, ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {d : ℕ} (hd : 2 ≤ d) {v₀ : EuclideanSpace ℝ (Fin d)}, ‖v₀‖ = 1 →
      ∀ {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
        {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)},
      Measurable vHat₀ → (∀ i, Measurable (X i)) → iIndepFun X P →
      IndepFun vHat₀ (fun ω i ↦ X i ω) P →
      ∀ k, HasLaw (X k) (multivariateGaussian 0 (spikedCov θ v₀)) P →
      Integrable (fun ω ↦ ojaMartingaleDiffSubEnv θ δ |⟪X k ω, v₀⟫|
        |⟪X k ω, orthoUnitVec hd v₀ (ojaIterate δ (vHat₀ ω) (fun i ↦ X i ω) k)⟫|
        (‖projOrtho v₀ (orthoUnitVec hd v₀ (ojaIterate δ (vHat₀ ω) (fun i ↦ X i ω) k))
          (X k ω)‖ ^ 2 / (d : ℝ)) ^ j) P ∧
      ∫ ω, ojaMartingaleDiffSubEnv θ δ |⟪X k ω, v₀⟫|
        |⟪X k ω, orthoUnitVec hd v₀ (ojaIterate δ (vHat₀ ω) (fun i ↦ X i ω) k)⟫|
        (‖projOrtho v₀ (orthoUnitVec hd v₀ (ojaIterate δ (vHat₀ ω) (fun i ↦ X i ω) k))
          (X k ω)‖ ^ 2 / (d : ℝ)) ^ j ∂P ≤ C :=
  ojaMartingaleEnv_moment_bound θ δ j

/-- Uniform-in-$(d, k)$ moment bounds of all orders for `ojaRemainderEnv`. -/
theorem ojaRemainderEnv_moment_bound.{u} (θ δ : ℝ) (j : ℕ) :
    ∃ C > 0, ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {d : ℕ} (hd : 2 ≤ d) {v₀ : EuclideanSpace ℝ (Fin d)}, ‖v₀‖ = 1 →
      ∀ {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
        {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)},
      Measurable vHat₀ → (∀ i, Measurable (X i)) → iIndepFun X P →
      IndepFun vHat₀ (fun ω i ↦ X i ω) P →
      ∀ k, HasLaw (X k) (multivariateGaussian 0 (spikedCov θ v₀)) P →
      Integrable (fun ω ↦ ojaRemainderEnv θ δ |⟪X k ω, v₀⟫|
        |⟪X k ω, orthoUnitVec hd v₀ (ojaIterate δ (vHat₀ ω) (fun i ↦ X i ω) k)⟫|
        (‖projOrtho v₀ (orthoUnitVec hd v₀ (ojaIterate δ (vHat₀ ω) (fun i ↦ X i ω) k))
          (X k ω)‖ ^ 2 / (d : ℝ)) ^ j) P ∧
      ∫ ω, ojaRemainderEnv θ δ |⟪X k ω, v₀⟫|
        |⟪X k ω, orthoUnitVec hd v₀ (ojaIterate δ (vHat₀ ω) (fun i ↦ X i ω) k)⟫|
        (‖projOrtho v₀ (orthoUnitVec hd v₀ (ojaIterate δ (vHat₀ ω) (fun i ↦ X i ω) k))
          (X k ω)‖ ^ 2 / (d : ℝ)) ^ j ∂P ≤ C :=
  (hasUniformMoments_ojaRemainderEnv θ δ).moment_bound_oja
    (fun ha hc hd ↦ ojaRemainderEnv_nonneg θ δ ha hc hd) δ j

private lemma moment_bound_of_abs_le_env {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} {C : ℝ} {j : ℕ} (hf_meas : Measurable f) (hg_int : Integrable (fun ω ↦ g ω ^ j) P)
    (hg_bd : ∫ ω, g ω ^ j ∂P ≤ C) (hle : ∀ ω, |f ω| ≤ g ω) :
    Integrable (fun ω ↦ |f ω| ^ j) P ∧ ∫ ω, |f ω| ^ j ∂P ≤ C := by
  have hpow : ∀ ω, |f ω| ^ j ≤ g ω ^ j := fun ω ↦ pow_le_pow_left₀ (abs_nonneg _) (hle ω) j
  have hf_pow : Measurable fun ω ↦ |f ω| ^ j :=
    (continuous_abs.measurable.comp hf_meas).pow_const j
  have hint := hg_int.mono' hf_pow.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) j)]; exact hpow ω)
  exact ⟨hint, (integral_mono hint hg_int hpow).trans hg_bd⟩

/-- Uniform-in-$(d, k)$ moment bounds of all orders for the martingale difference $M_k$. -/
theorem ojaMartingaleDiff_moment_bound.{u} (θ δ : ℝ) (j : ℕ) :
    ∃ C > 0, ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {d : ℕ} (hd : 2 ≤ d) {v₀ : EuclideanSpace ℝ (Fin d)}, ‖v₀‖ = 1 →
      ∀ {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
        {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)},
      Measurable vHat₀ → (∀ i, Measurable (X i)) → iIndepFun X P →
      IndepFun vHat₀ (fun ω i ↦ X i ω) P →
      ∀ k, HasLaw (X k) (multivariateGaussian 0 (spikedCov θ v₀)) P →
      Integrable (fun ω ↦ |ojaMartingaleDiff hd θ δ v₀
        (ojaIterate δ (vHat₀ ω) (fun i ↦ X i ω) k) (X k ω)| ^ j) P ∧
      ∫ ω, |ojaMartingaleDiff hd θ δ v₀
        (ojaIterate δ (vHat₀ ω) (fun i ↦ X i ω) k) (X k ω)| ^ j ∂P ≤ C := by
  obtain ⟨C, hC_pos, hC⟩ := ojaMartingaleEnv_moment_bound.{u} θ δ j
  refine ⟨C, hC_pos, fun {Ω} _ {P} _ {d} hd {v₀} hv₀ {vHat₀} {X} hvHat₀_meas hX_meas hX_indep
      hv₀_indep k hXk_law ↦ ?_⟩
  obtain ⟨hEnv_int, hEnv_bd⟩ := hC hd hv₀ hvHat₀_meas hX_meas hX_indep hv₀_indep k hXk_law
  exact moment_bound_of_abs_le_env
    ((measurable_ojaMartingaleDiff hd θ δ v₀ hvHat₀_meas hX_meas k).mono
      ((streamingFiltration vHat₀ X hvHat₀_meas hX_meas).le (k + 1)) le_rfl)
    hEnv_int hEnv_bd (fun ω ↦ abs_ojaMartingaleDiff_le hd θ δ hv₀ _ _)

/-- Uniform-in-$(d, k)$ moment bounds of all orders for the remainder $R_k$. -/
theorem ojaRemainder_moment_bound.{u} (θ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (j : ℕ) :
    ∃ C > 0, ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {d : ℕ} (hd : 2 ≤ d) {v₀ : EuclideanSpace ℝ (Fin d)}, ‖v₀‖ = 1 →
      ∀ {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
        {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)},
      Measurable vHat₀ → (∀ i, Measurable (X i)) → iIndepFun X P →
      IndepFun vHat₀ (fun ω i ↦ X i ω) P →
      ∀ k, HasLaw (X k) (multivariateGaussian 0 (spikedCov θ v₀)) P →
      Integrable (fun ω ↦ |ojaRemainder hd θ δ v₀
        (ojaIterate δ (vHat₀ ω) (fun i ↦ X i ω) k) (X k ω)| ^ j) P ∧
      ∫ ω, |ojaRemainder hd θ δ v₀
        (ojaIterate δ (vHat₀ ω) (fun i ↦ X i ω) k) (X k ω)| ^ j ∂P ≤ C := by
  obtain ⟨C, hC_pos, hC⟩ := ojaRemainderEnv_moment_bound.{u} θ δ j
  refine ⟨C, hC_pos, fun {Ω} _ {P} _ {d} hd {v₀} hv₀ {vHat₀} {X} hvHat₀_meas hX_meas hX_indep
      hv₀_indep k hXk_law ↦ ?_⟩
  obtain ⟨hEnv_int, hEnv_bd⟩ := hC hd hv₀ hvHat₀_meas hX_meas hX_indep hv₀_indep k hXk_law
  exact moment_bound_of_abs_le_env
    ((measurable_ojaRemainder hd θ δ v₀ hvHat₀_meas hX_meas k).mono
      ((streamingFiltration vHat₀ X hvHat₀_meas hX_meas).le (k + 1)) le_rfl)
    hEnv_int hEnv_bd (fun ω ↦ abs_ojaRemainder_le hd θ hδ hv₀ _ _)

/-! ### 4. Martingale Difference Property, Orthogonality, and `lemma_main_recursion` -/

private lemma integral_orthoComponentLaw_sub_zero {d : ℕ} (hd : 2 ≤ d) (θ : ℝ)
    {f₁ f₂ f₃ : ℝ → ℝ} {c : ℝ}
    (hf₁ : Integrable f₁ (gaussianReal 0 (spikeVar θ)))
    (hf₂ : Integrable f₂ (gaussianReal 0 1))
    (hf₃ : Integrable f₃ (TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - 2)))
    (hc : (∫ a, f₁ a ∂gaussianReal 0 (spikeVar θ)) * (∫ x, f₂ x ∂gaussianReal 0 1) *
      (∫ z, f₃ z ∂TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - 2)) = c) :
    Integrable (fun q : ℝ × ℝ × ℝ ↦ f₁ q.1 * f₂ q.2.1 * f₃ q.2.2 - c) (orthoComponentLaw d θ) ∧
    ∫ q : ℝ × ℝ × ℝ, (f₁ q.1 * f₂ q.2.1 * f₃ q.2.2 - c) ∂orthoComponentLaw d θ = 0 := by
  have _ := isProbabilityMeasure_chiSquared_sub_two hd
  have _ := isProbabilityMeasure_orthoComponentLaw hd θ
  have hprod : Integrable (fun q : ℝ × ℝ × ℝ ↦ f₁ q.1 * f₂ q.2.1 * f₃ q.2.2)
      (orthoComponentLaw d θ) := by
    rw [orthoComponentLaw_def]
    have hEq : (fun q : ℝ × ℝ × ℝ ↦ f₁ q.1 * f₂ q.2.1 * f₃ q.2.2) =
        fun q ↦ f₁ q.1 * (f₂ q.2.1 * f₃ q.2.2) := funext fun q ↦ by ring
    rw [hEq]
    exact hf₁.mul_prod (hf₂.mul_prod hf₃)
  refine ⟨hprod.sub (integrable_const c), ?_⟩
  rw [integral_sub hprod (integrable_const c), integral_const, probReal_univ, one_smul,
    orthoComponentLaw_def]
  have hEq : (fun q : ℝ × ℝ × ℝ ↦ f₁ q.1 * f₂ q.2.1 * f₃ q.2.2) =
      fun q ↦ f₁ q.1 * (f₂ q.2.1 * f₃ q.2.2) := funext fun q ↦ by ring
  rw [hEq, integral_prod_mul f₁ (fun p : ℝ × ℝ ↦ f₂ p.1 * f₃ p.2), integral_prod_mul f₂ f₃,
    ← mul_assoc, hc, sub_self]

private lemma integrable_and_integral_sum6 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f₁ f₂ f₃ f₄ f₅ f₆ : Ω → ℝ}
    (h₁ : Integrable f₁ P ∧ ∫ ω, f₁ ω ∂P = 0) (h₂ : Integrable f₂ P ∧ ∫ ω, f₂ ω ∂P = 0)
    (h₃ : Integrable f₃ P ∧ ∫ ω, f₃ ω ∂P = 0) (h₄ : Integrable f₄ P ∧ ∫ ω, f₄ ω ∂P = 0)
    (h₅ : Integrable f₅ P ∧ ∫ ω, f₅ ω ∂P = 0) (h₆ : Integrable f₆ P ∧ ∫ ω, f₆ ω ∂P = 0) :
    Integrable (fun ω ↦ f₁ ω + f₂ ω + f₃ ω + f₄ ω + f₅ ω + f₆ ω) P ∧
    ∫ ω, (f₁ ω + f₂ ω + f₃ ω + f₄ ω + f₅ ω + f₆ ω) ∂P = 0 := by
  have i12 : Integrable (fun ω ↦ f₁ ω + f₂ ω) P := h₁.1.add h₂.1
  have i13 : Integrable (fun ω ↦ f₁ ω + f₂ ω + f₃ ω) P := i12.add h₃.1
  have i14 : Integrable (fun ω ↦ f₁ ω + f₂ ω + f₃ ω + f₄ ω) P := i13.add h₄.1
  have i15 : Integrable (fun ω ↦ f₁ ω + f₂ ω + f₃ ω + f₄ ω + f₅ ω) P := i14.add h₅.1
  refine ⟨i15.add h₆.1, ?_⟩
  rw [integral_add i15 h₆.1, integral_add i14 h₅.1, integral_add i13 h₄.1,
    integral_add i12 h₃.1, integral_add h₁.1 h₂.1, h₁.2, h₂.2, h₃.2, h₄.2, h₅.2, h₆.2]
  ring

section Martingale

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {d : ℕ} {v₀ : EuclideanSpace ℝ (Fin d)}
  {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
  {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}

private lemma integral_past_mul_zero_mean (hd : 2 ≤ d) (θ : ℝ) (hv₀ : ‖v₀‖ = 1)
    (hvHat₀_meas : Measurable vHat₀) (hX_meas : ∀ j, Measurable (X j))
    (hX_indep : iIndepFun X P) (hv₀_indep : IndepFun vHat₀ (fun ω j ↦ X j ω) P)
    {k : ℕ} (hXk_law : HasLaw (X k) (multivariateGaussian 0 (spikedCov θ v₀)) P)
    {u : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hu : Measurable[streamingFiltration vHat₀ X hvHat₀_meas hX_meas k] u)
    {Z : Ω → ℝ} (hZ_meas : Measurable[streamingFiltration vHat₀ X hvHat₀_meas hX_meas k] Z)
    (hZ_bdd : ∃ M, ∀ ω, |Z ω| ≤ M)
    {h : ℝ × ℝ × ℝ → ℝ} (hh_meas : Measurable h)
    (hh_int : Integrable h (orthoComponentLaw d θ))
    (hh_zero : ∫ q, h q ∂orthoComponentLaw d θ = 0) :
    Integrable (fun ω ↦ Z ω * h (⟪X k ω, v₀⟫, ⟪X k ω, orthoUnitVec hd v₀ (u ω)⟫,
      ‖projOrtho v₀ (orthoUnitVec hd v₀ (u ω)) (X k ω)‖ ^ 2)) P ∧
    ∫ ω, Z ω * h (⟪X k ω, v₀⟫, ⟪X k ω, orthoUnitVec hd v₀ (u ω)⟫,
      ‖projOrtho v₀ (orthoUnitVec hd v₀ (u ω)) (X k ω)‖ ^ 2) ∂P = 0 := by
  have hT_law := (lemma_Xk_components_indep_joint hd θ hv₀ hvHat₀_meas hX_meas hX_indep hv₀_indep
    hXk_law hu).2
  have hZ_indep : IndepFun Z (fun ω ↦ h (⟪X k ω, v₀⟫, ⟪X k ω, orthoUnitVec hd v₀ (u ω)⟫,
      ‖projOrtho v₀ (orthoUnitVec hd v₀ (u ω)) (X k ω)‖ ^ 2)) P :=
    (indepFun_past_triple hd θ hv₀ hvHat₀_meas hX_meas hX_indep hv₀_indep hXk_law hu hZ_meas).comp
      measurable_id hh_meas
  obtain ⟨M, hM⟩ := hZ_bdd
  have hZ_int : Integrable Z P := Integrable.of_bound
    ((hZ_meas.mono ((streamingFiltration vHat₀ X hvHat₀_meas hX_meas).le k) le_rfl)
      |>.aestronglyMeasurable) M (Filter.Eventually.of_forall fun ω ↦ by
      simpa only [Real.norm_eq_abs] using hM ω)
  have hhT_int := hT_law.integrable_fun_comp hh_int
  have hhT_zero : ∫ ω, h (⟪X k ω, v₀⟫, ⟪X k ω, orthoUnitVec hd v₀ (u ω)⟫,
      ‖projOrtho v₀ (orthoUnitVec hd v₀ (u ω)) (X k ω)‖ ^ 2) ∂P = 0 := by
    simpa only [Function.comp_def, hh_zero] using hT_law.integral_comp hh_meas.aestronglyMeasurable
  refine ⟨hZ_indep.integrable_mul hZ_int hhT_int, ?_⟩
  rw [hZ_indep.integral_fun_mul_eq_mul_integral hZ_int.aestronglyMeasurable
    hhT_int.aestronglyMeasurable, hhT_zero, mul_zero]

private lemma integrable_and_integral_mul_ojaSimpleMartingaleDiff_eq_zero (hd : 2 ≤ d) (θ δ : ℝ)
    (hv₀ : ‖v₀‖ = 1) (hvHat₀_meas : Measurable vHat₀) (hX_meas : ∀ j, Measurable (X j))
    (hX_indep : iIndepFun X P) (hv₀_indep : IndepFun vHat₀ (fun ω j ↦ X j ω) P)
    {k : ℕ} (hXk_law : HasLaw (X k) (multivariateGaussian 0 (spikedCov θ v₀)) P)
    {Z : Ω → ℝ} (hZ_meas : Measurable[streamingFiltration vHat₀ X hvHat₀_meas hX_meas k] Z)
    (hZ_bdd : ∃ M, ∀ ω, |Z ω| ≤ M) :
    Integrable (fun ω ↦ Z ω * ojaSimpleMartingaleDiff hd δ v₀
      (ojaIterate δ (vHat₀ ω) (fun j ↦ X j ω) k) (X k ω)) P ∧
    ∫ ω, Z ω * ojaSimpleMartingaleDiff hd δ v₀
      (ojaIterate δ (vHat₀ ω) (fun j ↦ X j ω) k) (X k ω) ∂P = 0 := by
  have _ := isProbabilityMeasure_chiSquared_sub_two hd
  have hA1 : Integrable (fun a : ℝ ↦ a) (gaussianReal 0 (spikeVar θ)) := by
    simpa only [pow_one] using TauCeti.integrable_pow_gaussianReal 0 (spikeVar θ) 1
  have hC1 : Integrable (fun c : ℝ ↦ c) (gaussianReal 0 1) := by
    simpa only [pow_one] using TauCeti.integrable_pow_gaussianReal 0 1 1
  have h2 := integral_orthoComponentLaw_sub_zero hd θ hA1 hC1 (integrable_const (1 : ℝ))
    (by rw [integral_id_gaussianReal, integral_id_gaussianReal]; ring : _ = (0 : ℝ))
  obtain ⟨M, hM⟩ := hZ_bdd
  have hres := integral_past_mul_zero_mean hd θ hv₀ hvHat₀_meas hX_meas hX_indep hv₀_indep
    hXk_law (measurable_ojaIterate_streamingFiltration δ vHat₀ X hvHat₀_meas hX_meas k)
    (hZ_meas.const_mul δ)
    ⟨|δ| * max M 0, fun ω ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((hM ω).trans (le_max_left _ _)) (abs_nonneg δ)⟩
    (by fun_prop) h2.1 h2.2
  have hEq : (fun ω ↦ Z ω * ojaSimpleMartingaleDiff hd δ v₀
      (ojaIterate δ (vHat₀ ω) (fun j ↦ X j ω) k) (X k ω)) =
      fun ω ↦ (δ * Z ω) * (⟪X k ω, v₀⟫ *
        ⟪X k ω, orthoUnitVec hd v₀ (ojaIterate δ (vHat₀ ω) (fun j ↦ X j ω) k)⟫ * 1 - 0) :=
    funext fun ω ↦ by rw [ojaSimpleMartingaleDiff_def]; ring
  rwa [hEq]

/-- Orthogonality of $\tilde M_k = \delta A_k C_k$ to any bounded $\mathcal{F}_k$-measurable
random variable $Z$. -/
theorem integral_mul_ojaSimpleMartingaleDiff_eq_zero (hd : 2 ≤ d) (θ δ : ℝ) (hv₀ : ‖v₀‖ = 1)
    (hvHat₀_meas : Measurable vHat₀) (hX_meas : ∀ j, Measurable (X j))
    (hX_indep : iIndepFun X P) (hv₀_indep : IndepFun vHat₀ (fun ω j ↦ X j ω) P)
    {k : ℕ} (hXk_law : HasLaw (X k) (multivariateGaussian 0 (spikedCov θ v₀)) P)
    {Z : Ω → ℝ} (hZ_meas : Measurable[streamingFiltration vHat₀ X hvHat₀_meas hX_meas k] Z)
    (hZ_bdd : ∃ M, ∀ ω, |Z ω| ≤ M) :
    ∫ ω, Z ω * ojaSimpleMartingaleDiff hd δ v₀
      (ojaIterate δ (vHat₀ ω) (fun j ↦ X j ω) k) (X k ω) ∂P = 0 :=
  (integrable_and_integral_mul_ojaSimpleMartingaleDiff_eq_zero hd θ δ hv₀ hvHat₀_meas hX_meas
    hX_indep hv₀_indep hXk_law hZ_meas hZ_bdd).2

private lemma integrable_and_integral_mul_ojaMartingaleDiff_eq_zero (hd : 2 ≤ d) (θ δ : ℝ)
    (hv₀ : ‖v₀‖ = 1) (hvHat₀_meas : Measurable vHat₀) (hX_meas : ∀ j, Measurable (X j))
    (hX_indep : iIndepFun X P) (hv₀_indep : IndepFun vHat₀ (fun ω j ↦ X j ω) P)
    {k : ℕ} (hXk_law : HasLaw (X k) (multivariateGaussian 0 (spikedCov θ v₀)) P)
    {Z : Ω → ℝ} (hZ_meas : Measurable[streamingFiltration vHat₀ X hvHat₀_meas hX_meas k] Z)
    (hZ_bdd : ∃ M, ∀ ω, |Z ω| ≤ M) :
    Integrable (fun ω ↦ Z ω * ojaMartingaleDiff hd θ δ v₀
      (ojaIterate δ (vHat₀ ω) (fun j ↦ X j ω) k) (X k ω)) P ∧
    ∫ ω, Z ω * ojaMartingaleDiff hd θ δ v₀
      (ojaIterate δ (vHat₀ ω) (fun j ↦ X j ω) k) (X k ω) ∂P = 0 := by
  have _ := isProbabilityMeasure_chiSquared_sub_two hd
  have _ := isProbabilityMeasure_orthoComponentLaw hd θ
  let u := fun ω ↦ ojaIterate δ (vHat₀ ω) (fun j ↦ X j ω) k
  have hu := measurable_ojaIterate_streamingFiltration δ vHat₀ X hvHat₀_meas hX_meas k
  let r : Ω → ℝ := fun ω ↦ ⟪(u ω : EuclideanSpace ℝ (Fin d)), v₀⟫
  have hr_m : Measurable[streamingFiltration vHat₀ X hvHat₀_meas hX_meas k] r :=
    continuous_inner.measurable.comp
      ((continuous_subtype_val.measurable.comp hu).prodMk measurable_const)
  have hs_m : Measurable[streamingFiltration vHat₀ X hvHat₀_meas hX_meas k]
      (fun ω ↦ Real.sqrt (1 - r ω ^ 2)) :=
    Real.continuous_sqrt.measurable.comp (measurable_const.sub (hr_m.pow_const 2))
  have hr_le : ∀ ω, |r ω| ≤ 1 := fun ω ↦ abs_inner_sphere_le_one hv₀ (u ω)
  have hs_le : ∀ ω, |Real.sqrt (1 - r ω ^ 2)| ≤ 1 := fun ω ↦ by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]; nlinarith [sq_nonneg (r ω)]
  have h1r2 : ∀ ω, |1 - r ω ^ 2| ≤ 1 := fun ω ↦ by
    have : r ω ^ 2 ≤ 1 := by nlinarith [hr_le ω, sq_abs (r ω), abs_nonneg (r ω)]
    rw [abs_of_nonneg (by linarith)]; linarith [sq_nonneg (r ω)]
  have h12r2 : ∀ ω, |1 - 2 * r ω ^ 2| ≤ 1 := fun ω ↦ by
    have : r ω ^ 2 ≤ 1 := by nlinarith [hr_le ω, sq_abs (r ω), abs_nonneg (r ω)]
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (r ω)]
  obtain ⟨M₀, hM₀⟩ := hZ_bdd
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right M₀ 0
  have hM : ∀ ω, |Z ω| ≤ M := fun ω ↦ (hM₀ ω).trans (le_max_left M₀ 0)
  have hA1 : Integrable (fun a : ℝ ↦ a) (gaussianReal 0 (spikeVar θ)) := by
    simpa only [pow_one] using TauCeti.integrable_pow_gaussianReal 0 (spikeVar θ) 1
  have hA2 := TauCeti.integrable_pow_gaussianReal 0 (spikeVar θ) 2
  have hC1 : Integrable (fun c : ℝ ↦ c) (gaussianReal 0 1) := by
    simpa only [pow_one] using TauCeti.integrable_pow_gaussianReal 0 1 1
  have hC2 := TauCeti.integrable_pow_gaussianReal 0 1 2
  have hD1 : Integrable (fun z : ℝ ↦ z / (d : ℝ))
      (TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - 2)) := by
    obtain ⟨_, _, hC⟩ := integral_abs_pow_chiSquared_div_le 1
    simpa only [pow_one] using (hC d hd).1
  have hD1_int : ∫ z, z / (d : ℝ) ∂TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - 2) =
      ((d : ℝ) - 2) / (d : ℝ) := by
    have h2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    rw [integral_div, TauCeti.Probability.integral_id_chiSquaredMeasure (by linarith)]
  have h1A : ∫ _ : ℝ, (1 : ℝ) ∂gaussianReal 0 (spikeVar θ) = 1 := by
    rw [integral_const, probReal_univ, one_smul]
  have h1C : ∫ _ : ℝ, (1 : ℝ) ∂gaussianReal 0 1 = 1 := by
    rw [integral_const, probReal_univ, one_smul]
  have h1D : ∫ _ : ℝ, (1 : ℝ) ∂TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - 2) = 1 := by
    rw [integral_const, probReal_univ, one_smul]
  have hA2v : ∫ a : ℝ, a ^ 2 ∂gaussianReal 0 (spikeVar θ) = θ ^ 2 + 1 := by
    rw [TauCeti.Probability.integral_sq_gaussianReal, coe_spikeVar, zero_pow two_ne_zero, add_zero]
  have hC2v : ∫ c : ℝ, c ^ 2 ∂gaussianReal 0 1 = 1 := by
    rw [TauCeti.Probability.integral_sq_gaussianReal]; norm_num
  have hmk : ∀ (g : Ω → ℝ) (B : ℝ) {h : ℝ × ℝ × ℝ → ℝ},
      Measurable[streamingFiltration vHat₀ X hvHat₀_meas hX_meas k] g →
      (∀ ω, |g ω| ≤ B) → Measurable h → Integrable h (orthoComponentLaw d θ) →
      ∫ q, h q ∂orthoComponentLaw d θ = 0 →
      Integrable (fun ω ↦ (Z ω * g ω) * h (⟪X k ω, v₀⟫, ⟪X k ω, orthoUnitVec hd v₀ (u ω)⟫,
        ‖projOrtho v₀ (orthoUnitVec hd v₀ (u ω)) (X k ω)‖ ^ 2)) P ∧
      ∫ ω, (Z ω * g ω) * h (⟪X k ω, v₀⟫, ⟪X k ω, orthoUnitVec hd v₀ (u ω)⟫,
        ‖projOrtho v₀ (orthoUnitVec hd v₀ (u ω)) (X k ω)‖ ^ 2) ∂P = 0 := by
    intro g B h hg_m hg_b hh_m hh_i hh_z
    exact integral_past_mul_zero_mean hd θ hv₀ hvHat₀_meas hX_meas hX_indep hv₀_indep hXk_law hu
      (hZ_meas.mul hg_m)
      ⟨M * max B 0, fun ω ↦ by
        change |Z ω * g ω| ≤ M * max B 0
        rw [abs_mul]
        exact mul_le_mul (hM ω) ((hg_b ω).trans (le_max_left B 0)) (abs_nonneg _) hM_nn⟩
      hh_m hh_i hh_z
  have hh₁ := integral_orthoComponentLaw_sub_zero hd θ hA2 (integrable_const (1 : ℝ))
    (integrable_const (1 : ℝ)) (by rw [hA2v, h1C, h1D]; ring : _ = θ ^ 2 + 1)
  have hh₂ := integral_orthoComponentLaw_sub_zero hd θ hA1 hC1 (integrable_const (1 : ℝ))
    (by rw [integral_id_gaussianReal, integral_id_gaussianReal]; ring : _ = (0 : ℝ))
  have hh₃ := integral_orthoComponentLaw_sub_zero hd θ (integrable_const (1 : ℝ)) hC2
    (integrable_const (1 : ℝ)) (by rw [h1A, hC2v, h1D]; ring : _ = (1 : ℝ))
  have hh₄ := integral_orthoComponentLaw_sub_zero hd θ hA2 (integrable_const (1 : ℝ)) hD1
    (by rw [hA2v, h1C, hD1_int]; ring : _ = (((d : ℝ) - 2) / (d : ℝ)) * (θ ^ 2 + 1))
  have hh₅ := integral_orthoComponentLaw_sub_zero hd θ hA1 hC1 hD1
    (by rw [integral_id_gaussianReal, integral_id_gaussianReal]; ring : _ = (0 : ℝ))
  have hh₆ := integral_orthoComponentLaw_sub_zero hd θ (integrable_const (1 : ℝ)) hC2 hD1
    (by rw [h1A, hC2v, hD1_int]; ring : _ = ((d : ℝ) - 2) / (d : ℝ))
  have ht₁ := hmk (fun ω ↦ δ * r ω * (1 - r ω ^ 2)) |δ|
    ((hr_m.const_mul δ).mul (measurable_const.sub (hr_m.pow_const 2)))
    (fun ω ↦ by
      rw [abs_mul, abs_mul]
      have : |δ| * |r ω| * |1 - r ω ^ 2| ≤ |δ| * 1 * 1 := by
        gcongr
        · exact hr_le ω
        · exact h1r2 ω
      linarith) (by fun_prop) hh₁.1 hh₁.2
  have ht₂ := hmk (fun ω ↦ δ * Real.sqrt (1 - r ω ^ 2) * (1 - 2 * r ω ^ 2)) |δ|
    ((hs_m.const_mul δ).mul (measurable_const.sub ((hr_m.pow_const 2).const_mul 2)))
    (fun ω ↦ by
      rw [abs_mul, abs_mul]
      have : |δ| * |Real.sqrt (1 - r ω ^ 2)| * |1 - 2 * r ω ^ 2| ≤ |δ| * 1 * 1 := by
        gcongr
        · exact hs_le ω
        · exact h12r2 ω
      linarith) (by fun_prop) hh₂.1 hh₂.2
  have ht₃ := hmk (fun ω ↦ -(δ * r ω * (1 - r ω ^ 2))) |δ|
    (((hr_m.const_mul δ).mul (measurable_const.sub (hr_m.pow_const 2))).neg)
    (fun ω ↦ by
      rw [abs_neg, abs_mul, abs_mul]
      have : |δ| * |r ω| * |1 - r ω ^ 2| ≤ |δ| * 1 * 1 := by
        gcongr
        · exact hr_le ω
        · exact h1r2 ω
      linarith) (by fun_prop) hh₃.1 hh₃.2
  have ht₄ := hmk (fun ω ↦ -(δ ^ 2 / 2) * r ω ^ 3) (δ ^ 2 / 2)
    ((hr_m.pow_const 3).const_mul (-(δ ^ 2 / 2)))
    (fun ω ↦ by
      rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ δ ^ 2 / 2), abs_pow]
      have hr3 : |r ω| ^ 3 ≤ 1 := by
        simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hr_le ω) 3
      have : δ ^ 2 / 2 * |r ω| ^ 3 ≤ δ ^ 2 / 2 * 1 := by gcongr
      linarith) (by fun_prop) hh₄.1 hh₄.2
  have ht₅ := hmk (fun ω ↦ -(δ ^ 2) * r ω ^ 2 * Real.sqrt (1 - r ω ^ 2)) (δ ^ 2)
    (((hr_m.pow_const 2).const_mul (-(δ ^ 2))).mul hs_m)
    (fun ω ↦ by
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg δ), abs_pow]
      have hr2 : |r ω| ^ 2 ≤ 1 := by
        simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hr_le ω) 2
      have : δ ^ 2 * |r ω| ^ 2 * |Real.sqrt (1 - r ω ^ 2)| ≤ δ ^ 2 * 1 * 1 := by
        gcongr; exact hs_le ω
      linarith) (by fun_prop) hh₅.1 hh₅.2
  have ht₆ := hmk (fun ω ↦ -(δ ^ 2 / 2) * r ω * (1 - r ω ^ 2)) (δ ^ 2 / 2)
    ((hr_m.const_mul (-(δ ^ 2 / 2))).mul (measurable_const.sub (hr_m.pow_const 2)))
    (fun ω ↦ by
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ δ ^ 2 / 2)]
      have : δ ^ 2 / 2 * |r ω| * |1 - r ω ^ 2| ≤ δ ^ 2 / 2 * 1 * 1 := by
        gcongr
        · exact hr_le ω
        · exact h1r2 ω
      linarith) (by fun_prop) hh₆.1 hh₆.2
  have hdecomp : (fun ω ↦ Z ω * ojaMartingaleDiff hd θ δ v₀ (u ω) (X k ω)) = fun ω ↦
      ((((Z ω * (δ * r ω * (1 - r ω ^ 2)) * (⟪X k ω, v₀⟫ ^ 2 * 1 * 1 - (θ ^ 2 + 1)) +
        Z ω * (δ * Real.sqrt (1 - r ω ^ 2) * (1 - 2 * r ω ^ 2)) *
          (⟪X k ω, v₀⟫ * ⟪X k ω, orthoUnitVec hd v₀ (u ω)⟫ * 1 - 0)) +
        Z ω * -(δ * r ω * (1 - r ω ^ 2)) *
          (1 * ⟪X k ω, orthoUnitVec hd v₀ (u ω)⟫ ^ 2 * 1 - 1)) +
        Z ω * (-(δ ^ 2 / 2) * r ω ^ 3) *
          (⟪X k ω, v₀⟫ ^ 2 * 1 * (‖projOrtho v₀ (orthoUnitVec hd v₀ (u ω)) (X k ω)‖ ^ 2 / (d : ℝ)) -
            (((d : ℝ) - 2) / (d : ℝ)) * (θ ^ 2 + 1))) +
        Z ω * (-(δ ^ 2) * r ω ^ 2 * Real.sqrt (1 - r ω ^ 2)) *
          (⟪X k ω, v₀⟫ * ⟪X k ω, orthoUnitVec hd v₀ (u ω)⟫ *
            (‖projOrtho v₀ (orthoUnitVec hd v₀ (u ω)) (X k ω)‖ ^ 2 / (d : ℝ)) - 0)) +
        Z ω * (-(δ ^ 2 / 2) * r ω * (1 - r ω ^ 2)) *
          (1 * ⟪X k ω, orthoUnitVec hd v₀ (u ω)⟫ ^ 2 *
            (‖projOrtho v₀ (orthoUnitVec hd v₀ (u ω)) (X k ω)‖ ^ 2 / (d : ℝ)) -
            ((d : ℝ) - 2) / (d : ℝ)) := by
    funext ω
    rw [ojaMartingaleDiff_def]
    have hB := inner_sphere_decomp hd hv₀ (u ω) (X k ω)
    have hsq : Real.sqrt (1 - r ω ^ 2) ^ 2 = 1 - r ω ^ 2 :=
      Real.sq_sqrt (by nlinarith [hr_le ω, sq_abs (r ω), abs_nonneg (r ω)])
    dsimp only [r] at hsq ⊢
    rw [hB]
    linear_combination
      -(Z ω * δ * ⟪(u ω : EuclideanSpace ℝ (Fin d)), v₀⟫ *
        ⟪X k ω, orthoUnitVec hd v₀ (u ω)⟫ ^ 2 *
        (1 + δ * ‖projOrtho v₀ (orthoUnitVec hd v₀ (u ω)) (X k ω)‖ ^ 2 / (2 * (d : ℝ)))) * hsq
  change Integrable (fun ω ↦ Z ω * ojaMartingaleDiff hd θ δ v₀ (u ω) (X k ω)) P ∧
    ∫ ω, Z ω * ojaMartingaleDiff hd θ δ v₀ (u ω) (X k ω) ∂P = 0
  rw [hdecomp]
  exact integrable_and_integral_sum6 ht₁ ht₂ ht₃ ht₄ ht₅ ht₆

/-- Orthogonality of $M_k$ to any bounded $\mathcal{F}_k$-measurable random variable $Z$. -/
theorem integral_mul_ojaMartingaleDiff_eq_zero (hd : 2 ≤ d) (θ δ : ℝ) (hv₀ : ‖v₀‖ = 1)
    (hvHat₀_meas : Measurable vHat₀) (hX_meas : ∀ j, Measurable (X j))
    (hX_indep : iIndepFun X P) (hv₀_indep : IndepFun vHat₀ (fun ω j ↦ X j ω) P)
    {k : ℕ} (hXk_law : HasLaw (X k) (multivariateGaussian 0 (spikedCov θ v₀)) P)
    {Z : Ω → ℝ} (hZ_meas : Measurable[streamingFiltration vHat₀ X hvHat₀_meas hX_meas k] Z)
    (hZ_bdd : ∃ M, ∀ ω, |Z ω| ≤ M) :
    ∫ ω, Z ω * ojaMartingaleDiff hd θ δ v₀
      (ojaIterate δ (vHat₀ ω) (fun j ↦ X j ω) k) (X k ω) ∂P = 0 :=
  (integrable_and_integral_mul_ojaMartingaleDiff_eq_zero hd θ δ hv₀ hvHat₀_meas hX_meas hX_indep
    hv₀_indep hXk_law hZ_meas hZ_bdd).2

/-- Orthogonality of $S_k = M_k - \tilde M_k$ to any bounded $\mathcal{F}_k$-measurable random
variable $Z$. -/
theorem integral_mul_ojaMartingaleDiff_sub_simple_eq_zero (hd : 2 ≤ d) (θ δ : ℝ) (hv₀ : ‖v₀‖ = 1)
    (hvHat₀_meas : Measurable vHat₀) (hX_meas : ∀ j, Measurable (X j))
    (hX_indep : iIndepFun X P) (hv₀_indep : IndepFun vHat₀ (fun ω j ↦ X j ω) P)
    {k : ℕ} (hXk_law : HasLaw (X k) (multivariateGaussian 0 (spikedCov θ v₀)) P)
    {Z : Ω → ℝ} (hZ_meas : Measurable[streamingFiltration vHat₀ X hvHat₀_meas hX_meas k] Z)
    (hZ_bdd : ∃ M, ∀ ω, |Z ω| ≤ M) :
    ∫ ω, Z ω * (ojaMartingaleDiff hd θ δ v₀ (ojaIterate δ (vHat₀ ω) (fun j ↦ X j ω) k) (X k ω) -
      ojaSimpleMartingaleDiff hd δ v₀ (ojaIterate δ (vHat₀ ω) (fun j ↦ X j ω) k) (X k ω)) ∂P =
      0 := by
  have hZM := integrable_and_integral_mul_ojaMartingaleDiff_eq_zero hd θ δ hv₀ hvHat₀_meas hX_meas
    hX_indep hv₀_indep hXk_law hZ_meas hZ_bdd
  have hZS := integrable_and_integral_mul_ojaSimpleMartingaleDiff_eq_zero hd θ δ hv₀ hvHat₀_meas
    hX_meas hX_indep hv₀_indep hXk_law hZ_meas hZ_bdd
  have hEq : (fun ω ↦ Z ω * (ojaMartingaleDiff hd θ δ v₀
        (ojaIterate δ (vHat₀ ω) (fun j ↦ X j ω) k) (X k ω) -
      ojaSimpleMartingaleDiff hd δ v₀
        (ojaIterate δ (vHat₀ ω) (fun j ↦ X j ω) k) (X k ω))) =
      fun ω ↦ Z ω * ojaMartingaleDiff hd θ δ v₀
          (ojaIterate δ (vHat₀ ω) (fun j ↦ X j ω) k) (X k ω) -
        Z ω * ojaSimpleMartingaleDiff hd δ v₀
          (ojaIterate δ (vHat₀ ω) (fun j ↦ X j ω) k) (X k ω) := funext fun ω ↦ by ring
  rw [hEq, integral_sub hZM.1 hZS.1, hZM.2, hZS.2, sub_self]

/-- Martingale difference property $\mathbb{E}[M_k \mid \mathcal{F}_k] = 0$ almost surely. -/
theorem condExp_ojaMartingaleDiff_eq_zero (hd : 2 ≤ d) (θ δ : ℝ) (hv₀ : ‖v₀‖ = 1)
    (hvHat₀_meas : Measurable vHat₀) (hX_meas : ∀ j, Measurable (X j))
    (hX_indep : iIndepFun X P) (hv₀_indep : IndepFun vHat₀ (fun ω j ↦ X j ω) P)
    {k : ℕ} (hXk_law : HasLaw (X k) (multivariateGaussian 0 (spikedCov θ v₀)) P) :
    P[fun ω ↦ ojaMartingaleDiff hd θ δ v₀
      (ojaIterate δ (vHat₀ ω) (fun j ↦ X j ω) k) (X k ω) |
      streamingFiltration vHat₀ X hvHat₀_meas hX_meas k] =ᵐ[P] 0 := by
  let ℱ := streamingFiltration vHat₀ X hvHat₀_meas hX_meas
  have hM_int : Integrable (fun ω ↦ ojaMartingaleDiff hd θ δ v₀
      (ojaIterate δ (vHat₀ ω) (fun j ↦ X j ω) k) (X k ω)) P := by
    have h1 := (integrable_and_integral_mul_ojaMartingaleDiff_eq_zero hd θ δ hv₀ hvHat₀_meas
      hX_meas hX_indep hv₀_indep hXk_law (Z := fun _ ↦ (1 : ℝ)) measurable_const
      ⟨1, fun _ ↦ by norm_num⟩).1
    simpa only [one_mul] using h1
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le k) hM_int
    (fun s _ _ ↦ integrableOn_zero) (fun s hs _ ↦ ?_) aestronglyMeasurable_zero).symm
  rw [integral_zero]
  symm
  rw [← integral_indicator (ℱ.le k s hs)]
  classical
  have hEq : s.indicator (fun ω ↦ ojaMartingaleDiff hd θ δ v₀
      (ojaIterate δ (vHat₀ ω) (fun j ↦ X j ω) k) (X k ω)) =
      fun ω ↦ s.indicator (fun _ ↦ (1 : ℝ)) ω * ojaMartingaleDiff hd θ δ v₀
        (ojaIterate δ (vHat₀ ω) (fun j ↦ X j ω) k) (X k ω) :=
    funext fun ω ↦ by by_cases hω : ω ∈ s <;> simp [hω]
  rw [hEq]
  refine integral_mul_ojaMartingaleDiff_eq_zero hd θ δ hv₀ hvHat₀_meas hX_meas hX_indep hv₀_indep
    hXk_law (measurable_const.indicator hs) ⟨1, fun ω ↦ ?_⟩
  by_cases hω : ω ∈ s <;> simp [hω]

end Martingale

/-- Complete formalization of `lemma:main_recursion` (`sections/main_results.tex:57-68`):
exact one-step overlap recursion, exact unfolded recursion, $\mathcal{F}_{k+1}$-adaptedness and
zero conditional expectation $\mathbb{E}[M_k \mid \mathcal{F}_k] = 0$, and dimension- and
step-uniform moment bounds $\sup_k (\mathbb{E}|M_k|^j + \mathbb{E}|R_k|^j) \le C_j$ of all
orders. -/
theorem lemma_main_recursion.{u} (θ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (∀ {d : ℕ} (hd : 2 ≤ d) (v₀ : EuclideanSpace ℝ (Fin d))
        (vHat₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
        (X : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ),
      ojaOverlap δ v₀ vHat₀ X (k + 1) =
        (1 + alpha θ δ / (d : ℝ)) * ojaOverlap δ v₀ vHat₀ X k -
          beta θ δ * ojaOverlap δ v₀ vHat₀ X k ^ 3 / (d : ℝ) +
          ojaMartingaleDiff hd θ δ v₀ (ojaIterate δ vHat₀ X k) (X k) / (d : ℝ) +
          ojaRemainder hd θ δ v₀ (ojaIterate δ vHat₀ X k) (X k) / (d : ℝ) ^ 2) ∧
    (∀ {d : ℕ} (hd : 2 ≤ d) (v₀ : EuclideanSpace ℝ (Fin d))
        (vHat₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
        (X : ℕ → EuclideanSpace ℝ (Fin d)) {m n : ℕ}, m ≤ n →
      ojaOverlap δ v₀ vHat₀ X n =
        (1 + alpha θ δ / (d : ℝ)) ^ (n - m) * ojaOverlap δ v₀ vHat₀ X m -
          (beta θ δ / (d : ℝ)) * ∑ k ∈ Finset.Ico m n,
            (1 + alpha θ δ / (d : ℝ)) ^ (n - 1 - k) * ojaOverlap δ v₀ vHat₀ X k ^ 3 +
          (1 / (d : ℝ)) * ∑ k ∈ Finset.Ico m n,
            (1 + alpha θ δ / (d : ℝ)) ^ (n - 1 - k) *
              ojaMartingaleDiff hd θ δ v₀ (ojaIterate δ vHat₀ X k) (X k) +
          (1 / (d : ℝ) ^ 2) * ∑ k ∈ Finset.Ico m n,
            (1 + alpha θ δ / (d : ℝ)) ^ (n - 1 - k) *
              ojaRemainder hd θ δ v₀ (ojaIterate δ vHat₀ X k) (X k)) ∧
    (∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {d : ℕ} (hd : 2 ≤ d) {v₀ : EuclideanSpace ℝ (Fin d)}, ‖v₀‖ = 1 →
        ∀ {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
          {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
          (hvHat₀_meas : Measurable vHat₀) (hX_meas : ∀ i, Measurable (X i)),
        iIndepFun X P → IndepFun vHat₀ (fun ω i ↦ X i ω) P →
        (∀ i, HasLaw (X i) (multivariateGaussian 0 (spikedCov θ v₀)) P) → ∀ k : ℕ,
      Measurable[streamingFiltration vHat₀ X hvHat₀_meas hX_meas (k + 1)]
          (fun ω ↦ ojaMartingaleDiff hd θ δ v₀
            (ojaIterate δ (vHat₀ ω) (fun i ↦ X i ω) k) (X k ω)) ∧
      Measurable[streamingFiltration vHat₀ X hvHat₀_meas hX_meas (k + 1)]
          (fun ω ↦ ojaRemainder hd θ δ v₀
            (ojaIterate δ (vHat₀ ω) (fun i ↦ X i ω) k) (X k ω)) ∧
      P[fun ω ↦ ojaMartingaleDiff hd θ δ v₀
          (ojaIterate δ (vHat₀ ω) (fun i ↦ X i ω) k) (X k ω) |
        streamingFiltration vHat₀ X hvHat₀_meas hX_meas k] =ᵐ[P] 0) ∧
    (∀ j : ℕ, ∃ C > 0,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {d : ℕ} (hd : 2 ≤ d) {v₀ : EuclideanSpace ℝ (Fin d)}, ‖v₀‖ = 1 →
        ∀ {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
          {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)},
        Measurable vHat₀ → (∀ i, Measurable (X i)) → iIndepFun X P →
        IndepFun vHat₀ (fun ω i ↦ X i ω) P →
        (∀ i, HasLaw (X i) (multivariateGaussian 0 (spikedCov θ v₀)) P) → ∀ k : ℕ,
        Integrable (fun ω ↦ |ojaMartingaleDiff hd θ δ v₀
          (ojaIterate δ (vHat₀ ω) (fun i ↦ X i ω) k) (X k ω)| ^ j) P ∧
        Integrable (fun ω ↦ |ojaRemainder hd θ δ v₀
          (ojaIterate δ (vHat₀ ω) (fun i ↦ X i ω) k) (X k ω)| ^ j) P ∧
        (∫ ω, |ojaMartingaleDiff hd θ δ v₀
          (ojaIterate δ (vHat₀ ω) (fun i ↦ X i ω) k) (X k ω)| ^ j ∂P) +
        (∫ ω, |ojaRemainder hd θ δ v₀
          (ojaIterate δ (vHat₀ ω) (fun i ↦ X i ω) k) (X k ω)| ^ j ∂P) ≤ C) := by
  refine ⟨fun hd v₀ vHat₀ X k ↦ ojaOverlap_main_recursion hd θ δ v₀ vHat₀ X k,
    fun hd v₀ vHat₀ X _ _ hmn ↦ ojaOverlap_unfolded hd θ δ v₀ vHat₀ X hmn, ?_, ?_⟩
  · intro Ω _ P _ d hd v₀ hv₀ vHat₀ X hvHat₀_meas hX_meas hX_indep hv₀_indep hX_law k
    exact ⟨measurable_ojaMartingaleDiff hd θ δ v₀ hvHat₀_meas hX_meas k,
      measurable_ojaRemainder hd θ δ v₀ hvHat₀_meas hX_meas k,
      condExp_ojaMartingaleDiff_eq_zero hd θ δ hv₀ hvHat₀_meas hX_meas hX_indep hv₀_indep
        (hX_law k)⟩
  · intro j
    obtain ⟨CM, hCM_pos, hCM⟩ := ojaMartingaleDiff_moment_bound.{u} θ δ j
    obtain ⟨CR, hCR_pos, hCR⟩ := ojaRemainder_moment_bound.{u} θ hδ j
    refine ⟨CM + CR, by linarith, ?_⟩
    intro Ω _ P _ d hd v₀ hv₀ vHat₀ X hvHat₀_meas hX_meas hX_indep hv₀_indep hX_law k
    obtain ⟨hMi, hMb⟩ := hCM hd hv₀ hvHat₀_meas hX_meas hX_indep hv₀_indep k (hX_law k)
    obtain ⟨hRi, hRb⟩ := hCR hd hv₀ hvHat₀_meas hX_meas hX_indep hv₀_indep k (hX_law k)
    exact ⟨hMi, hRi, add_le_add hMb hRb⟩

end Papers.arxiv_2607_23914
