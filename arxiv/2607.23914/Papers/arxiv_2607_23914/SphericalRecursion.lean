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
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Spherical Oja Overlap Recursion, Envelopes, Martingale Property, and Uniform Moments

One-step and repaired unfolded overlap recursions, past-independent polynomial envelopes,
uniform-in-$(d, k)$ moment bounds of all orders, and the streaming martingale difference property
for spherical Oja's algorithm in Apratim Dey, *The Phase Transition in Online PCA Depends on
$n/d\log(d)$, not $n/d$* (`arXiv:2607.23914v2`).

## Main declarations

* `sphericalOjaMartingaleDiff`, `sphericalOjaSimpleMartingaleDiff`, `sphericalOjaRemainder`:
  exact centered martingale difference $M_k^{\mathrm{sph}}$, simplified leading term
  $\tilde M_k^{\mathrm{sph}} = \delta A_k C_k^{\mathrm{sph}}$, and rescaled $O(1/d^2)$ remainder
  $R_k^{\mathrm{sph}}$.
* `sphericalOjaOverlap_main_recursion`, `sphericalOjaOverlap_unfolded`,
  `sphericalOjaOverlap_unfolded_zero`: exact one-step recursion (`eqn:BAGJ_rho_recursion`) and
  repaired unfolded recursion (`eqn:BAGJ_rho_recursion_unfolded`) with $c_d^{n - 1 - k}$ weights.
* `sphericalOjaMartingaleEnv`, `sphericalOjaMartingaleDiffSubEnv`, `sphericalOjaRemainderEnv`,
  `abs_sphericalOjaMartingaleDiff_le`, `abs_sphericalOjaMartingaleDiff_sub_simple_le`,
  `abs_sphericalOjaRemainder_le`: past-independent polynomial envelopes on $(|A|, |C|, D^2 / d)$.
* `measurable_sphericalOjaMartingaleDiff`, `measurable_sphericalOjaRemainder`,
  `sphericalOjaMartingaleEnv_moment_bound`, `sphericalOjaMartingaleDiffSubEnv_moment_bound`,
  `sphericalOjaRemainderEnv_moment_bound`, `sphericalOjaMartingaleDiff_moment_bound`,
  `sphericalOjaRemainder_moment_bound`: adaptedness and uniform-in-$(d, k)$ moment bounds.
* `condExp_sphericalOjaMartingaleDiff_eq_zero`,
  `integral_mul_sphericalOjaMartingaleDiff_eq_zero`,
  `integral_mul_sphericalOjaMartingaleDiff_sub_simple_eq_zero`, `lemma_BAGJ_recursion`:
  martingale difference property, bounded-past orthogonality, and `lemma:BAGJ_recursion`.

## Source correspondence

* `sections/proofs.tex` (`lemma:BAGJ_recursion`, `eqn:BAGJ_rho_recursion`,
  `eqn:BAGJ_rho_recursion_unfolded`, and the spherical martingale expansion in `thm:BAGJ`).

## Formalization Notes

In `arXiv:2607.23914v2` (`sections/proofs.tex`, `eqn:BAGJ_rho_recursion_unfolded`), the unfolded
remainder sum omits the geometric factor $c_d^{n - k}$. `sphericalOjaOverlap_unfolded`,
`sphericalOjaOverlap_unfolded_zero`, and `lemma_BAGJ_recursion` establish the repaired identity
with exact weight $c_d^{n - 1 - k}$ (zero-based indexing), and `sphericalOjaMartingaleDiff`
retains the exact $\chi^2_{d-2}/d$ centering factor $(d - 2) / d$ so that
$\mathbb{E}[M_k^{\mathrm{sph}} \mid \mathcal{F}_k] = 0$ holds identically for all $d \ge 2$ with
uniformly bounded remainder moments.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2607_23914

/-! ### 1. Exact Definitions for Spherical Oja Recursion -/

/-- Exact centered martingale difference increment $M_k^{\mathrm{sph}}$ for spherical Oja's
algorithm, chosen so that $\mathbb{E}[M_k^{\mathrm{sph}} \mid \mathcal{F}_k] = 0$ holds
identically for all $d \ge 2$. -/
noncomputable def sphericalOjaMartingaleDiff {d : ℕ} (hd : 2 ≤ d) (θ δ : ℝ)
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
    - δ ^ 2 * r *
        (B ^ 2 * (Dsq / (d : ℝ)) - (((d : ℝ) - 2) / (d : ℝ)) * (θ ^ 2 * r ^ 2 + 1)) / 2

theorem sphericalOjaMartingaleDiff_def {d : ℕ} (hd : 2 ≤ d) (θ δ : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    sphericalOjaMartingaleDiff hd θ δ v₀ u x =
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

/-- Leading simplified martingale difference increment
$\tilde M_k^{\mathrm{sph}} = \delta A_k C_k^{\mathrm{sph}}$ for spherical Oja's algorithm. -/
noncomputable def sphericalOjaSimpleMartingaleDiff {d : ℕ} (hd : 2 ≤ d) (δ : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  δ * ⟪x, v₀⟫ * ⟪x, orthoUnitVec hd v₀ u⟫

theorem sphericalOjaSimpleMartingaleDiff_def {d : ℕ} (hd : 2 ≤ d) (δ : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    sphericalOjaSimpleMartingaleDiff hd δ v₀ u x =
      δ * ⟪x, v₀⟫ * ⟪x, orthoUnitVec hd v₀ u⟫ := by rfl

/-- Rescaled $O(1/d^2)$ remainder $R_k^{\mathrm{sph}}$ in the one-step spherical Oja overlap
recursion. -/
noncomputable def sphericalOjaRemainder {d : ℕ} (hd : 2 ≤ d) (θ δ : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  let r := ⟪(u : EuclideanSpace ℝ (Fin d)), v₀⟫
  let rNext := ⟪(sphericalOjaStep δ u x : EuclideanSpace ℝ (Fin d)), v₀⟫
  (d : ℝ) ^ 2 * (rNext - ((1 + alpha θ δ / (d : ℝ)) * r -
    beta θ δ * r ^ 3 / (d : ℝ) + sphericalOjaMartingaleDiff hd θ δ v₀ u x / (d : ℝ)))

theorem sphericalOjaRemainder_def {d : ℕ} (hd : 2 ≤ d) (θ δ : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    sphericalOjaRemainder hd θ δ v₀ u x =
      (d : ℝ) ^ 2 *
        (⟪(sphericalOjaStep δ u x : EuclideanSpace ℝ (Fin d)), v₀⟫ -
          ((1 + alpha θ δ / (d : ℝ)) * ⟪(u : EuclideanSpace ℝ (Fin d)), v₀⟫ -
            beta θ δ * ⟪(u : EuclideanSpace ℝ (Fin d)), v₀⟫ ^ 3 / (d : ℝ) +
            sphericalOjaMartingaleDiff hd θ δ v₀ u x / (d : ℝ))) := by rfl

/-! ### 2. Exact One-Step and Repaired Unfolded Recursions -/

/-- Exact one-step overlap recursion (`eqn:BAGJ_rho_recursion`) for spherical Oja's algorithm. -/
theorem sphericalOjaOverlap_main_recursion {d : ℕ} (hd : 2 ≤ d) (θ δ : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d))
    (vHat₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (X : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    sphericalOjaOverlap δ v₀ vHat₀ X (k + 1) =
      (1 + alpha θ δ / (d : ℝ)) * sphericalOjaOverlap δ v₀ vHat₀ X k -
        beta θ δ * (sphericalOjaOverlap δ v₀ vHat₀ X k) ^ 3 / (d : ℝ) +
        sphericalOjaMartingaleDiff hd θ δ v₀ (sphericalOjaIterate δ vHat₀ X k) (X k) / (d : ℝ) +
        sphericalOjaRemainder hd θ δ v₀ (sphericalOjaIterate δ vHat₀ X k) (X k) / (d : ℝ) ^ 2 := by
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  rw [sphericalOjaOverlap_def, sphericalOjaIterate_succ, sphericalOjaRemainder_def,
    ← sphericalOjaOverlap_def]
  field_simp [hd_ne]
  ring

private lemma unfold_linear_recursion (y b : ℕ → ℝ) (c : ℝ)
    (hstep : ∀ k, y (k + 1) = c * y k + b k) {m n : ℕ} (hmn : m ≤ n) :
    y n = c ^ (n - m) * y m + ∑ k ∈ Finset.Ico m n, c ^ (n - 1 - k) * b k := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [hstep n, ih, mul_add, ← mul_assoc, ← pow_succ', Nat.succ_sub hmn, Finset.mul_sum,
      Finset.sum_Ico_succ_top hmn, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul, add_assoc]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k < n := (Finset.mem_Ico.mp hk).2
    rw [← mul_assoc, ← pow_succ', show n - 1 - k + 1 = n - k by omega]

/-- Repaired unfolded overlap recursion (`eqn:BAGJ_rho_recursion_unfolded`) for spherical Oja
over any interval $[m, n)$, carrying the exact $c_d^{n - 1 - k}$ weight on the remainder sum. -/
theorem sphericalOjaOverlap_unfolded {d : ℕ} (hd : 2 ≤ d) (θ δ : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d))
    (vHat₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (X : ℕ → EuclideanSpace ℝ (Fin d)) {m n : ℕ} (hmn : m ≤ n) :
    let c := 1 + alpha θ δ / (d : ℝ)
    sphericalOjaOverlap δ v₀ vHat₀ X n =
      c ^ (n - m) * sphericalOjaOverlap δ v₀ vHat₀ X m -
        (beta θ δ / (d : ℝ)) *
          ∑ k ∈ Finset.Ico m n,
            c ^ (n - 1 - k) * (sphericalOjaOverlap δ v₀ vHat₀ X k) ^ 3 +
        (1 / (d : ℝ)) *
          ∑ k ∈ Finset.Ico m n,
            c ^ (n - 1 - k) *
              sphericalOjaMartingaleDiff hd θ δ v₀ (sphericalOjaIterate δ vHat₀ X k) (X k) +
        (1 / (d : ℝ) ^ 2) *
          ∑ k ∈ Finset.Ico m n,
            c ^ (n - 1 - k) *
              sphericalOjaRemainder hd θ δ v₀ (sphericalOjaIterate δ vHat₀ X k) (X k) := by
  dsimp only
  set c : ℝ := 1 + alpha θ δ / (d : ℝ)
  set y : ℕ → ℝ := sphericalOjaOverlap δ v₀ vHat₀ X
  set M : ℕ → ℝ := fun k ↦
    sphericalOjaMartingaleDiff hd θ δ v₀ (sphericalOjaIterate δ vHat₀ X k) (X k)
  set R : ℕ → ℝ := fun k ↦
    sphericalOjaRemainder hd θ δ v₀ (sphericalOjaIterate δ vHat₀ X k) (X k)
  have hstep : ∀ k, y (k + 1) =
      c * y k + (-(beta θ δ / (d : ℝ)) * y k ^ 3 + (1 / (d : ℝ)) * M k +
        (1 / (d : ℝ) ^ 2) * R k) := fun k ↦ by
    have hrec := sphericalOjaOverlap_main_recursion hd θ δ v₀ vHat₀ X k
    dsimp only [c, y, M, R]
    linarith [show beta θ δ * y k ^ 3 / (d : ℝ) = (beta θ δ / (d : ℝ)) * y k ^ 3 by ring,
      show M k / (d : ℝ) = (1 / (d : ℝ)) * M k by ring,
      show R k / (d : ℝ) ^ 2 = (1 / (d : ℝ) ^ 2) * R k by ring]
  rw [unfold_linear_recursion y _ c hstep hmn,
    Finset.sum_congr rfl fun k _ ↦ show c ^ (n - 1 - k) *
        (-(beta θ δ / (d : ℝ)) * y k ^ 3 + (1 / (d : ℝ)) * M k + (1 / (d : ℝ) ^ 2) * R k) =
      -(beta θ δ / (d : ℝ)) * (c ^ (n - 1 - k) * y k ^ 3) +
        (1 / (d : ℝ)) * (c ^ (n - 1 - k) * M k) +
        (1 / (d : ℝ) ^ 2) * (c ^ (n - 1 - k) * R k) by ring,
    Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- Repaired unfolded spherical Oja overlap recursion from step $0$ to $n$ over `Finset.range n`. -/
theorem sphericalOjaOverlap_unfolded_zero {d : ℕ} (hd : 2 ≤ d) (θ δ : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d))
    (vHat₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (X : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    let c := 1 + alpha θ δ / (d : ℝ)
    sphericalOjaOverlap δ v₀ vHat₀ X n =
      c ^ n * sphericalOjaOverlap δ v₀ vHat₀ X 0 -
        (beta θ δ / (d : ℝ)) *
          ∑ k ∈ Finset.range n,
            c ^ (n - 1 - k) * (sphericalOjaOverlap δ v₀ vHat₀ X k) ^ 3 +
        (1 / (d : ℝ)) *
          ∑ k ∈ Finset.range n,
            c ^ (n - 1 - k) *
              sphericalOjaMartingaleDiff hd θ δ v₀ (sphericalOjaIterate δ vHat₀ X k) (X k) +
        (1 / (d : ℝ) ^ 2) *
          ∑ k ∈ Finset.range n,
            c ^ (n - 1 - k) *
              sphericalOjaRemainder hd θ δ v₀ (sphericalOjaIterate δ vHat₀ X k) (X k) := by
  simpa only [Nat.Ico_zero_eq_range, Nat.sub_zero] using
    sphericalOjaOverlap_unfolded hd θ δ v₀ vHat₀ X (Nat.zero_le n)

/-! ### 3. Pointwise Polynomial Envelopes Independent of Past Overlap -/

/-- Nonnegative polynomial envelope for `|sphericalOjaMartingaleDiff|` depending only on
`(|A|, |C|, Dsq / d)` and independent of the past overlap $\rho$ and dimension $d \ge 2$. -/
noncomputable def sphericalOjaMartingaleEnv (θ δ a c dsqDiv : ℝ) : ℝ :=
  |δ| * (a ^ 2 + a * c + (a + c) ^ 2 + 2 * (θ ^ 2 + 1)) +
    δ ^ 2 * ((a + c) ^ 2 * dsqDiv + (θ ^ 2 + 1)) / 2

theorem sphericalOjaMartingaleEnv_def (θ δ a c dsqDiv : ℝ) :
    sphericalOjaMartingaleEnv θ δ a c dsqDiv =
      |δ| * (a ^ 2 + a * c + (a + c) ^ 2 + 2 * (θ ^ 2 + 1)) +
        δ ^ 2 * ((a + c) ^ 2 * dsqDiv + (θ ^ 2 + 1)) / 2 := by rfl

/-- Nonnegativity of `sphericalOjaMartingaleEnv` on nonnegative arguments. -/
theorem sphericalOjaMartingaleEnv_nonneg (θ δ : ℝ) {a c dsqDiv : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hz : 0 ≤ dsqDiv) :
    0 ≤ sphericalOjaMartingaleEnv θ δ a c dsqDiv := by
  rw [sphericalOjaMartingaleEnv_def]; positivity

/-- Nonnegative polynomial envelope for
`|sphericalOjaMartingaleDiff - sphericalOjaSimpleMartingaleDiff| / |ρ|`, independent of the
past overlap $\rho$ and dimension $d \ge 2$. -/
noncomputable def sphericalOjaMartingaleDiffSubEnv (θ δ a c dsqDiv : ℝ) : ℝ :=
  |δ| * (a ^ 2 + a * c + (a + c) ^ 2 + 2 * (θ ^ 2 + 1)) +
    δ ^ 2 * ((a + c) ^ 2 * dsqDiv + (θ ^ 2 + 1)) / 2

theorem sphericalOjaMartingaleDiffSubEnv_def (θ δ a c dsqDiv : ℝ) :
    sphericalOjaMartingaleDiffSubEnv θ δ a c dsqDiv =
      |δ| * (a ^ 2 + a * c + (a + c) ^ 2 + 2 * (θ ^ 2 + 1)) +
        δ ^ 2 * ((a + c) ^ 2 * dsqDiv + (θ ^ 2 + 1)) / 2 := by rfl

/-- Nonnegativity of `sphericalOjaMartingaleDiffSubEnv` on nonnegative arguments. -/
theorem sphericalOjaMartingaleDiffSubEnv_nonneg (θ δ : ℝ) {a c dsqDiv : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hz : 0 ≤ dsqDiv) :
    0 ≤ sphericalOjaMartingaleDiffSubEnv θ δ a c dsqDiv := by
  rw [sphericalOjaMartingaleDiffSubEnv_def]; positivity

/-- Nonnegative polynomial envelope for `|sphericalOjaRemainder|` depending only on
`(|A|, |C|, Dsq / d)` and independent of the past overlap $\rho$ and dimension $d \ge 2$. -/
noncomputable def sphericalOjaRemainderEnv (θ δ a c dsqDiv : ℝ) : ℝ :=
  δ ^ 2 / 2 * (a + c) ^ 2 * (a ^ 2 + c ^ 2) +
    δ ^ 2 * (θ ^ 2 + 1) +
    |δ| ^ 3 / 2 * (a + c) ^ 3 * (2 * a + c) * (a ^ 2 + c ^ 2 + dsqDiv) +
    (1 + |δ| * (a + c) * (2 * a + c)) *
      (δ ^ 4 * (a + c) ^ 4 * (a ^ 2 + c ^ 2 + dsqDiv) ^ 2)

theorem sphericalOjaRemainderEnv_def (θ δ a c dsqDiv : ℝ) :
    sphericalOjaRemainderEnv θ δ a c dsqDiv =
      δ ^ 2 / 2 * (a + c) ^ 2 * (a ^ 2 + c ^ 2) +
        δ ^ 2 * (θ ^ 2 + 1) +
        |δ| ^ 3 / 2 * (a + c) ^ 3 * (2 * a + c) * (a ^ 2 + c ^ 2 + dsqDiv) +
        (1 + |δ| * (a + c) * (2 * a + c)) *
          (δ ^ 4 * (a + c) ^ 4 * (a ^ 2 + c ^ 2 + dsqDiv) ^ 2) := by rfl

/-- Nonnegativity of `sphericalOjaRemainderEnv` on nonnegative arguments. -/
theorem sphericalOjaRemainderEnv_nonneg (θ δ : ℝ) {a c dsqDiv : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hz : 0 ≤ dsqDiv) :
    0 ≤ sphericalOjaRemainderEnv θ δ a c dsqDiv := by
  rw [sphericalOjaRemainderEnv_def]; positivity

private lemma abs_four_add_le (x1 x2 x3 x4 : ℝ) :
    |x1 + x2 + x3 + x4| ≤ |x1| + |x2| + |x3| + |x4| :=
  calc |x1 + x2 + x3 + x4| ≤ |x1 + x2 + x3| + |x4| := abs_add_le _ _
    _ ≤ |x1 + x2| + |x3| + |x4| := by gcongr; exact abs_add_le _ _
    _ ≤ |x1| + |x2| + |x3| + |x4| := by gcongr; exact abs_add_le _ _

private lemma abs_inv_sqrt_one_add_sub_le {x : ℝ} (hx : 0 ≤ x) :
    |1 / Real.sqrt (1 + x) - (1 - x / 2)| ≤ x ^ 2 := by
  set s : ℝ := Real.sqrt (1 + x)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = 1 + x := Real.sq_sqrt (by linarith)
  have hlow : 1 - x / 2 ≤ 1 / s := by
    rw [le_div_iff₀ hs_pos]
    by_cases hx2 : x ≤ 2
    · have hsq : ((1 - x / 2) * s) ^ 2 ≤ 1 ^ 2 := by
        rw [mul_pow, hs_sq]
        nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 3 - x by linarith)]
      nlinarith [mul_nonneg (show 0 ≤ 1 - x / 2 by linarith) hs_pos.le]
    · nlinarith [hs_pos]
  have hhigh : 1 / s ≤ 1 - x / 2 + x ^ 2 := by
    rw [div_le_iff₀ hs_pos]
    have hpos_poly : 0 ≤ 1 - x / 2 + x ^ 2 := by nlinarith [sq_nonneg (x - 1 / 4)]
    have hsq : 1 ^ 2 ≤ ((1 - x / 2 + x ^ 2) * s) ^ 2 := by
      rw [mul_pow, hs_sq]
      have hdiff : (1 - x / 2 + x ^ 2) ^ 2 * (1 + x) - 1 =
          (5 / 4) * x ^ 2 + (5 / 4) * x ^ 3 + x ^ 5 := by ring
      linarith [show 0 ≤ (5 / 4) * x ^ 2 + (5 / 4) * x ^ 3 + x ^ 5 by positivity]
    nlinarith [mul_nonneg hpos_poly hs_pos.le]
  rw [abs_of_nonneg (sub_nonneg.mpr hlow)]
  linarith

private lemma abs_inner_sphere_le_one {d : ℕ} {v₀ : EuclideanSpace ℝ (Fin d)} (hv₀ : ‖v₀‖ = 1)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    |⟪(u : EuclideanSpace ℝ (Fin d)), v₀⟫| ≤ 1 := by
  have hu : ‖(u : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
  simpa only [hu, hv₀, mul_one] using abs_real_inner_le_norm (u : EuclideanSpace ℝ (Fin d)) v₀

private lemma sqrt_one_sub_sq_le_one (r : ℝ) : Real.sqrt (1 - r ^ 2) ≤ 1 := by
  simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show 1 - r ^ 2 ≤ 1 by linarith [sq_nonneg r])

private lemma abs_sqrt_one_sub_sq_sub_one_le {r : ℝ} (hr : |r| ≤ 1) :
    |Real.sqrt (1 - r ^ 2) - 1| ≤ |r| := by
  have hr2 : r ^ 2 ≤ 1 := by nlinarith [sq_abs r, abs_nonneg r]
  have hs_nn : 0 ≤ Real.sqrt (1 - r ^ 2) := Real.sqrt_nonneg _
  have hs_le : Real.sqrt (1 - r ^ 2) ≤ 1 := sqrt_one_sub_sq_le_one r
  have hs_sq : Real.sqrt (1 - r ^ 2) ^ 2 = 1 - r ^ 2 := Real.sq_sqrt (by linarith)
  rw [abs_of_nonpos (sub_nonpos.mpr hs_le), neg_sub]
  have hprod : (1 - Real.sqrt (1 - r ^ 2)) * (1 + Real.sqrt (1 - r ^ 2)) = r ^ 2 := by
    nlinarith [hs_sq]
  have hle_r2 : 1 - Real.sqrt (1 - r ^ 2) ≤ r ^ 2 := by nlinarith [hs_nn, hs_le, hprod]
  nlinarith [sq_abs r, abs_nonneg r]

private lemma abs_inner_proj_le_add {d : ℕ} (hd : 2 ≤ d) {v₀ : EuclideanSpace ℝ (Fin d)}
    (hv₀ : ‖v₀‖ = 1) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    |⟪x, (u : EuclideanSpace ℝ (Fin d))⟫| ≤ |⟪x, v₀⟫| + |⟪x, orthoUnitVec hd v₀ u⟫| := by
  have hr := abs_inner_sphere_le_one hv₀ u
  have hs := sqrt_one_sub_sq_le_one ⟪(u : EuclideanSpace ℝ (Fin d)), v₀⟫
  rw [inner_sphere_decomp hd hv₀ u x]
  calc _ ≤ |⟪(u : EuclideanSpace ℝ (Fin d)), v₀⟫| * |⟪x, v₀⟫| +
            Real.sqrt (1 - ⟪(u : EuclideanSpace ℝ (Fin d)), v₀⟫ ^ 2) *
              |⟪x, orthoUnitVec hd v₀ u⟫| := by
          simpa only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] using
            abs_add_le (⟪(u : EuclideanSpace ℝ (Fin d)), v₀⟫ * ⟪x, v₀⟫)
              (Real.sqrt (1 - ⟪(u : EuclideanSpace ℝ (Fin d)), v₀⟫ ^ 2) *
                ⟪x, orthoUnitVec hd v₀ u⟫)
    _ ≤ 1 * |⟪x, v₀⟫| + 1 * |⟪x, orthoUnitVec hd v₀ u⟫| := by gcongr
    _ = |⟪x, v₀⟫| + |⟪x, orthoUnitVec hd v₀ u⟫| := by ring

private lemma inner_sphericalOjaStep_eq {d : ℕ} (δ : ℝ) (v₀ : EuclideanSpace ℝ (Fin d))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪(sphericalOjaStep δ u x : EuclideanSpace ℝ (Fin d)), v₀⟫ =
      (⟪(u : EuclideanSpace ℝ (Fin d)), v₀⟫ +
        (δ / (d : ℝ)) * ⟪x, (u : EuclideanSpace ℝ (Fin d))⟫ *
          (⟪x, v₀⟫ - ⟪x, (u : EuclideanSpace ℝ (Fin d))⟫ *
            ⟪(u : EuclideanSpace ℝ (Fin d)), v₀⟫)) /
      Real.sqrt (1 + (δ / (d : ℝ)) ^ 2 * ⟪x, (u : EuclideanSpace ℝ (Fin d))⟫ ^ 2 *
        (‖x‖ ^ 2 - ⟪x, (u : EuclideanSpace ℝ (Fin d))⟫ ^ 2)) := by
  rw [sphericalOjaStep_coe, inner_smul_left, RCLike.conj_to_real, ← div_eq_inv_mul,
    ← Real.sqrt_sq (norm_nonneg (sphericalOjaUnnormStep δ u x)),
    norm_sq_sphericalOjaUnnormStep, sphericalOjaUnnormStep_def, sphericalGradLoss_def,
    inner_sub_left, inner_smul_left, inner_add_left, inner_neg_left, inner_smul_left,
    inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real, RCLike.conj_to_real,
    real_inner_comm (u : EuclideanSpace ℝ (Fin d)) x]
  congr 1; ring

private lemma abs_martingale_core_le {d θ δ r c2 A C B z ρb : ℝ}
    (hd : 2 ≤ d) (hr1 : |r| ≤ 1) (hrb : |r| ≤ ρb) (hc2b : |c2| ≤ ρb)
    (hB : |B| ≤ |A| + |C|) (hz : 0 ≤ z) :
    |δ * r * (A ^ 2 - (θ ^ 2 + 1)) + δ * c2 * A * C -
      δ * r * (B ^ 2 - (θ ^ 2 * r ^ 2 + 1)) -
      δ ^ 2 * r * (B ^ 2 * z - ((d - 2) / d) * (θ ^ 2 * r ^ 2 + 1)) / 2| ≤
      ρb * (|δ| * (|A| ^ 2 + |A| * |C| + (|A| + |C|) ^ 2 + 2 * (θ ^ 2 + 1)) +
        δ ^ 2 * ((|A| + |C|) ^ 2 * z + (θ ^ 2 + 1)) / 2) := by
  have hd_pos : 0 < d := by linarith
  have hρb_nn : 0 ≤ ρb := le_trans (abs_nonneg r) hrb
  have hfrac_nn : 0 ≤ (d - 2) / d := div_nonneg (by linarith) hd_pos.le
  have hfrac_le : (d - 2) / d ≤ 1 := (div_le_one hd_pos).mpr (by linarith)
  have hr2 : r ^ 2 ≤ 1 := by nlinarith [sq_abs r, abs_nonneg r]
  have hth_nn : 0 ≤ θ ^ 2 * r ^ 2 + 1 := by positivity
  have hth_le : θ ^ 2 * r ^ 2 + 1 ≤ θ ^ 2 + 1 := by
    linarith [mul_le_mul_of_nonneg_left hr2 (sq_nonneg θ)]
  have hB2 : B ^ 2 ≤ (|A| + |C|) ^ 2 := by
    nlinarith [sq_abs B, abs_nonneg B, abs_nonneg A, abs_nonneg C]
  have h1 : |A ^ 2 - (θ ^ 2 + 1)| ≤ |A| ^ 2 + (θ ^ 2 + 1) :=
    calc |A ^ 2 - (θ ^ 2 + 1)| ≤ |A ^ 2| + |θ ^ 2 + 1| := abs_sub _ _
      _ = |A| ^ 2 + (θ ^ 2 + 1) := by
          rw [abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ θ ^ 2 + 1)]
  have h3 : |B ^ 2 - (θ ^ 2 * r ^ 2 + 1)| ≤ (|A| + |C|) ^ 2 + (θ ^ 2 + 1) :=
    calc |B ^ 2 - (θ ^ 2 * r ^ 2 + 1)| ≤ |B ^ 2| + |θ ^ 2 * r ^ 2 + 1| := abs_sub _ _
      _ = B ^ 2 + (θ ^ 2 * r ^ 2 + 1) := by
          rw [abs_of_nonneg (sq_nonneg B), abs_of_nonneg hth_nn]
      _ ≤ (|A| + |C|) ^ 2 + (θ ^ 2 + 1) := add_le_add hB2 hth_le
  have h4 : |B ^ 2 * z - ((d - 2) / d) * (θ ^ 2 * r ^ 2 + 1)| ≤
      (|A| + |C|) ^ 2 * z + (θ ^ 2 + 1) :=
    calc |B ^ 2 * z - ((d - 2) / d) * (θ ^ 2 * r ^ 2 + 1)|
        ≤ |B ^ 2 * z| + |((d - 2) / d) * (θ ^ 2 * r ^ 2 + 1)| := abs_sub _ _
      _ = B ^ 2 * z + ((d - 2) / d) * (θ ^ 2 * r ^ 2 + 1) := by
          rw [abs_of_nonneg (mul_nonneg (sq_nonneg B) hz),
            abs_of_nonneg (mul_nonneg hfrac_nn hth_nn)]
      _ ≤ (|A| + |C|) ^ 2 * z + 1 * (θ ^ 2 + 1) := by gcongr
      _ = (|A| + |C|) ^ 2 * z + (θ ^ 2 + 1) := by ring
  have ht1 : |δ * r * (A ^ 2 - (θ ^ 2 + 1))| ≤ ρb * (|δ| * (|A| ^ 2 + (θ ^ 2 + 1))) := by
    rw [abs_mul, abs_mul]
    calc |δ| * |r| * |A ^ 2 - (θ ^ 2 + 1)| ≤ |δ| * ρb * (|A| ^ 2 + (θ ^ 2 + 1)) := by gcongr
      _ = _ := by ring
  have ht2 : |δ * c2 * A * C| ≤ ρb * (|δ| * (|A| * |C|)) := by
    rw [abs_mul, abs_mul, abs_mul]
    calc |δ| * |c2| * |A| * |C| ≤ |δ| * ρb * |A| * |C| := by gcongr
      _ = _ := by ring
  have ht3 : |-(δ * r * (B ^ 2 - (θ ^ 2 * r ^ 2 + 1)))| ≤
      ρb * (|δ| * ((|A| + |C|) ^ 2 + (θ ^ 2 + 1))) := by
    rw [abs_neg, abs_mul, abs_mul]
    calc |δ| * |r| * |B ^ 2 - (θ ^ 2 * r ^ 2 + 1)|
        ≤ |δ| * ρb * ((|A| + |C|) ^ 2 + (θ ^ 2 + 1)) := by gcongr
      _ = _ := by ring
  have ht4 : |-(δ ^ 2 * r * (B ^ 2 * z - ((d - 2) / d) * (θ ^ 2 * r ^ 2 + 1)) / 2)| ≤
      ρb * (δ ^ 2 * ((|A| + |C|) ^ 2 * z + (θ ^ 2 + 1)) / 2) := by
    rw [abs_neg, abs_div, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg δ),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc δ ^ 2 * |r| * |B ^ 2 * z - ((d - 2) / d) * (θ ^ 2 * r ^ 2 + 1)| / 2
        ≤ δ ^ 2 * ρb * ((|A| + |C|) ^ 2 * z + (θ ^ 2 + 1)) / 2 := by gcongr
      _ = _ := by ring
  have hsum := abs_four_add_le (δ * r * (A ^ 2 - (θ ^ 2 + 1))) (δ * c2 * A * C)
    (-(δ * r * (B ^ 2 - (θ ^ 2 * r ^ 2 + 1))))
    (-(δ ^ 2 * r * (B ^ 2 * z - ((d - 2) / d) * (θ ^ 2 * r ^ 2 + 1)) / 2))
  have hrew : δ * r * (A ^ 2 - (θ ^ 2 + 1)) + δ * c2 * A * C -
      δ * r * (B ^ 2 - (θ ^ 2 * r ^ 2 + 1)) -
      δ ^ 2 * r * (B ^ 2 * z - ((d - 2) / d) * (θ ^ 2 * r ^ 2 + 1)) / 2 =
      δ * r * (A ^ 2 - (θ ^ 2 + 1)) + δ * c2 * A * C +
        -(δ * r * (B ^ 2 - (θ ^ 2 * r ^ 2 + 1))) +
        -(δ ^ 2 * r * (B ^ 2 * z - ((d - 2) / d) * (θ ^ 2 * r ^ 2 + 1)) / 2) := by ring
  rw [hrew]; linarith

/-- Pointwise past-independent envelope bound for `|sphericalOjaMartingaleDiff|`. -/
theorem abs_sphericalOjaMartingaleDiff_le {d : ℕ} (hd : 2 ≤ d) (θ δ : ℝ)
    {v₀ : EuclideanSpace ℝ (Fin d)} (hv₀ : ‖v₀‖ = 1)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    |sphericalOjaMartingaleDiff hd θ δ v₀ u x| ≤
      sphericalOjaMartingaleEnv θ δ |⟪x, v₀⟫| |⟪x, orthoUnitVec hd v₀ u⟫|
        (‖projOrtho v₀ (orthoUnitVec hd v₀ u) x‖ ^ 2 / (d : ℝ)) := by
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hr := abs_inner_sphere_le_one hv₀ u
  have hs : |Real.sqrt (1 - ⟪(u : EuclideanSpace ℝ (Fin d)), v₀⟫ ^ 2)| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact sqrt_one_sub_sq_le_one _
  rw [sphericalOjaMartingaleDiff_def, sphericalOjaMartingaleEnv_def]
  simpa only [one_mul] using abs_martingale_core_le hd_real hr hr hs
    (abs_inner_proj_le_add hd hv₀ u x) (div_nonneg (sq_nonneg _) (by linarith))

/-- Pointwise past-independent envelope bound for
`|sphericalOjaMartingaleDiff - sphericalOjaSimpleMartingaleDiff|` with an explicit factor of
$|\rho|$. -/
theorem abs_sphericalOjaMartingaleDiff_sub_simple_le {d : ℕ} (hd : 2 ≤ d) (θ δ : ℝ)
    {v₀ : EuclideanSpace ℝ (Fin d)} (hv₀ : ‖v₀‖ = 1)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    |sphericalOjaMartingaleDiff hd θ δ v₀ u x -
        sphericalOjaSimpleMartingaleDiff hd δ v₀ u x| ≤
      |⟪(u : EuclideanSpace ℝ (Fin d)), v₀⟫| *
        sphericalOjaMartingaleDiffSubEnv θ δ |⟪x, v₀⟫| |⟪x, orthoUnitVec hd v₀ u⟫|
          (‖projOrtho v₀ (orthoUnitVec hd v₀ u) x‖ ^ 2 / (d : ℝ)) := by
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hr := abs_inner_sphere_le_one hv₀ u
  have hdiff : sphericalOjaMartingaleDiff hd θ δ v₀ u x -
      sphericalOjaSimpleMartingaleDiff hd δ v₀ u x =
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
    rw [sphericalOjaMartingaleDiff_def, sphericalOjaSimpleMartingaleDiff_def]; ring
  rw [hdiff, sphericalOjaMartingaleDiffSubEnv_def]
  exact abs_martingale_core_le hd_real hr le_rfl (abs_sqrt_one_sub_sq_sub_one_le hr)
    (abs_inner_proj_le_add hd hv₀ u x) (div_nonneg (sq_nonneg _) (by linarith))

private lemma remainder_ident_real {d θ δ r s A C B Dsq uNorm err : ℝ}
    (hd : d ≠ 0) (hB_eq : B = r * A + s * C)
    (huNorm : uNorm = (δ / d) ^ 2 * B ^ 2 * (A ^ 2 + C ^ 2 + Dsq - B ^ 2)) :
    d ^ 2 * ((r + (δ / d) * B * (A - B * r)) * (1 - uNorm / 2 + err) -
      ((1 + δ * (θ ^ 2 - δ / 2) / d) * r - δ * θ ^ 2 * (1 + δ / 2) * r ^ 3 / d +
        (δ * r * (A ^ 2 - (θ ^ 2 + 1)) + δ * s * A * C -
          δ * r * (B ^ 2 - (θ ^ 2 * r ^ 2 + 1)) -
          δ ^ 2 * r * (B ^ 2 * (Dsq / d) - ((d - 2) / d) * (θ ^ 2 * r ^ 2 + 1)) / 2) / d)) =
      -(δ ^ 2 / 2) * r * B ^ 2 * (A ^ 2 + C ^ 2 - B ^ 2) +
        δ ^ 2 * r * (θ ^ 2 * r ^ 2 + 1) +
        (-(δ / 2) * (B * (A - B * r)) * (d * uNorm)) +
        (r + (δ / d) * (B * (A - B * r))) * (d ^ 2 * err) := by
  have hBA : B * A = r * A ^ 2 + s * A * C := by rw [hB_eq]; ring
  have hBdiff : B * (A - B * r) = r * A ^ 2 + s * A * C - B ^ 2 * r := by rw [← hBA]; ring
  have hnum : r + (δ / d) * B * (A - B * r) =
      r + (δ / d) * (r * A ^ 2 + s * A * C - B ^ 2 * r) := by rw [← hBA]; ring
  rw [hnum, hBdiff, huNorm]
  field_simp [hd]
  ring

private lemma abs_remainder_core_le {d θ δ r s A C B Dsq : ℝ}
    (hd : 2 ≤ d) (hr : |r| ≤ 1) (hs : s ^ 2 = 1 - r ^ 2)
    (hB_eq : B = r * A + s * C) (hB : |B| ≤ |A| + |C|) (hDsq : 0 ≤ Dsq) :
    let uNorm := (δ / d) ^ 2 * B ^ 2 * (A ^ 2 + C ^ 2 + Dsq - B ^ 2)
    |d ^ 2 * ((r + (δ / d) * B * (A - B * r)) / Real.sqrt (1 + uNorm) -
      ((1 + δ * (θ ^ 2 - δ / 2) / d) * r - δ * θ ^ 2 * (1 + δ / 2) * r ^ 3 / d +
        (δ * r * (A ^ 2 - (θ ^ 2 + 1)) + δ * s * A * C -
          δ * r * (B ^ 2 - (θ ^ 2 * r ^ 2 + 1)) -
          δ ^ 2 * r * (B ^ 2 * (Dsq / d) - ((d - 2) / d) * (θ ^ 2 * r ^ 2 + 1)) / 2) / d))| ≤
      sphericalOjaRemainderEnv θ δ |A| |C| (Dsq / d) := by
  dsimp only
  have hd_pos : 0 < d := by linarith
  have hd_ne : d ≠ 0 := hd_pos.ne'
  have hd1 : 1 ≤ d := by linarith
  have hr2 : r ^ 2 ≤ 1 := by nlinarith [sq_abs r, abs_nonneg r]
  have hth_nn : 0 ≤ θ ^ 2 * r ^ 2 + 1 := by positivity
  have hth_le : θ ^ 2 * r ^ 2 + 1 ≤ θ ^ 2 + 1 := by
    linarith [mul_le_mul_of_nonneg_left hr2 (sq_nonneg θ)]
  have hB2 : B ^ 2 ≤ (|A| + |C|) ^ 2 := by
    nlinarith [sq_abs B, abs_nonneg B, abs_nonneg A, abs_nonneg C]
  have hAC_nn : 0 ≤ A ^ 2 + C ^ 2 - B ^ 2 := by
    have : A ^ 2 + C ^ 2 - B ^ 2 = (s * A - r * C) ^ 2 := by
      rw [hB_eq]; linear_combination -(A ^ 2 + C ^ 2) * hs
    rw [this]; exact sq_nonneg _
  have hAC_le : A ^ 2 + C ^ 2 - B ^ 2 ≤ |A| ^ 2 + |C| ^ 2 := by
    nlinarith [sq_abs A, sq_abs C, sq_nonneg B]
  set z : ℝ := Dsq / d
  set uNorm : ℝ := (δ / d) ^ 2 * B ^ 2 * (A ^ 2 + C ^ 2 + Dsq - B ^ 2)
  set err : ℝ := 1 / Real.sqrt (1 + uNorm) - (1 - uNorm / 2)
  have huNorm_nn : 0 ≤ uNorm :=
    mul_nonneg (by positivity) (by linarith : 0 ≤ A ^ 2 + C ^ 2 + Dsq - B ^ 2)
  have herr : |err| ≤ uNorm ^ 2 := abs_inv_sqrt_one_add_sub_le huNorm_nn
  have hdu_nn : 0 ≤ d * uNorm := mul_nonneg hd_pos.le huNorm_nn
  have hz_nn : 0 ≤ z := div_nonneg hDsq hd_pos.le
  have hdu_le : d * uNorm ≤ δ ^ 2 * (|A| + |C|) ^ 2 * (|A| ^ 2 + |C| ^ 2 + z) := by
    have hdu_eq : d * uNorm = δ ^ 2 * B ^ 2 * ((A ^ 2 + C ^ 2 - B ^ 2) / d + z) := by
      dsimp only [uNorm, z]; field_simp [hd_ne]; ring
    have hdiv : (A ^ 2 + C ^ 2 - B ^ 2) / d ≤ |A| ^ 2 + |C| ^ 2 :=
      (div_le_self hAC_nn hd1).trans hAC_le
    rw [hdu_eq]; gcongr
  have hABr : |B * (A - B * r)| ≤ (|A| + |C|) * (2 * |A| + |C|) := by
    rw [abs_mul]
    have hsub : |A - B * r| ≤ 2 * |A| + |C| :=
      calc |A - B * r| ≤ |A| + |B| * |r| := by simpa only [abs_mul] using abs_sub A (B * r)
        _ ≤ |A| + (|A| + |C|) * 1 := by gcongr
        _ = 2 * |A| + |C| := by ring
    gcongr
  have ht1 : |-(δ ^ 2 / 2) * r * B ^ 2 * (A ^ 2 + C ^ 2 - B ^ 2)| ≤
      δ ^ 2 / 2 * (|A| + |C|) ^ 2 * (|A| ^ 2 + |C| ^ 2) := by
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ δ ^ 2 / 2),
      abs_of_nonneg (sq_nonneg B), abs_of_nonneg hAC_nn]
    calc δ ^ 2 / 2 * |r| * B ^ 2 * (A ^ 2 + C ^ 2 - B ^ 2)
        ≤ δ ^ 2 / 2 * 1 * (|A| + |C|) ^ 2 * (|A| ^ 2 + |C| ^ 2) := by gcongr
      _ = _ := by ring
  have ht2 : |δ ^ 2 * r * (θ ^ 2 * r ^ 2 + 1)| ≤ δ ^ 2 * (θ ^ 2 + 1) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg δ), abs_of_nonneg hth_nn]
    calc δ ^ 2 * |r| * (θ ^ 2 * r ^ 2 + 1) ≤ δ ^ 2 * 1 * (θ ^ 2 + 1) := by gcongr
      _ = _ := by ring
  have ht3 : |-(δ / 2) * (B * (A - B * r)) * (d * uNorm)| ≤
      |δ| ^ 3 / 2 * (|A| + |C|) ^ 3 * (2 * |A| + |C|) * (|A| ^ 2 + |C| ^ 2 + z) := by
    rw [abs_mul, abs_mul, abs_neg, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_nonneg hdu_nn]
    calc |δ| / 2 * |B * (A - B * r)| * (d * uNorm)
        ≤ |δ| / 2 * ((|A| + |C|) * (2 * |A| + |C|)) *
            (δ ^ 2 * (|A| + |C|) ^ 2 * (|A| ^ 2 + |C| ^ 2 + z)) := by gcongr
      _ = _ := by rw [← sq_abs δ]; ring
  have ht4 : |(r + (δ / d) * (B * (A - B * r))) * (d ^ 2 * err)| ≤
      (1 + |δ| * (|A| + |C|) * (2 * |A| + |C|)) *
        (δ ^ 4 * (|A| + |C|) ^ 4 * (|A| ^ 2 + |C| ^ 2 + z) ^ 2) := by
    rw [abs_mul]
    have hδd : |δ / d| ≤ |δ| := by
      rw [abs_div, abs_of_pos hd_pos]; exact div_le_self (abs_nonneg δ) hd1
    have hleft : |r + (δ / d) * (B * (A - B * r))| ≤
        1 + |δ| * (|A| + |C|) * (2 * |A| + |C|) :=
      calc |r + (δ / d) * (B * (A - B * r))|
          ≤ |r| + |δ / d| * |B * (A - B * r)| := by
            simpa only [abs_mul] using abs_add_le r ((δ / d) * (B * (A - B * r)))
        _ ≤ 1 + |δ| * ((|A| + |C|) * (2 * |A| + |C|)) := by gcongr
        _ = _ := by ring
    have hright : |d ^ 2 * err| ≤
        δ ^ 4 * (|A| + |C|) ^ 4 * (|A| ^ 2 + |C| ^ 2 + z) ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg d)]
      calc d ^ 2 * |err| ≤ d ^ 2 * uNorm ^ 2 := by gcongr
        _ = (d * uNorm) ^ 2 := by ring
        _ ≤ (δ ^ 2 * (|A| + |C|) ^ 2 * (|A| ^ 2 + |C| ^ 2 + z)) ^ 2 :=
            pow_le_pow_left₀ hdu_nn hdu_le 2
        _ = _ := by ring
    gcongr
  have hsqrt : (r + (δ / d) * B * (A - B * r)) / Real.sqrt (1 + uNorm) =
      (r + (δ / d) * B * (A - B * r)) * (1 - uNorm / 2 + err) := by
    rw [div_eq_mul_one_div]; dsimp only [err]; ring
  rw [hsqrt, remainder_ident_real hd_ne hB_eq rfl, sphericalOjaRemainderEnv_def]
  have hsum := abs_four_add_le (-(δ ^ 2 / 2) * r * B ^ 2 * (A ^ 2 + C ^ 2 - B ^ 2))
    (δ ^ 2 * r * (θ ^ 2 * r ^ 2 + 1)) (-(δ / 2) * (B * (A - B * r)) * (d * uNorm))
    ((r + (δ / d) * (B * (A - B * r))) * (d ^ 2 * err))
  linarith

/-- Pointwise past-independent envelope bound for `|sphericalOjaRemainder|`, uniform in the past
overlap $\rho \in [-1, 1]$ and dimension $d \ge 2$. -/
theorem abs_sphericalOjaRemainder_le {d : ℕ} (hd : 2 ≤ d) (θ δ : ℝ)
    {v₀ : EuclideanSpace ℝ (Fin d)} (hv₀ : ‖v₀‖ = 1)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    |sphericalOjaRemainder hd θ δ v₀ u x| ≤
      sphericalOjaRemainderEnv θ δ |⟪x, v₀⟫| |⟪x, orthoUnitVec hd v₀ u⟫|
        (‖projOrtho v₀ (orthoUnitVec hd v₀ u) x‖ ^ 2 / (d : ℝ)) := by
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hr := abs_inner_sphere_le_one hv₀ u
  have hs : Real.sqrt (1 - ⟪(u : EuclideanSpace ℝ (Fin d)), v₀⟫ ^ 2) ^ 2 =
      1 - ⟪(u : EuclideanSpace ℝ (Fin d)), v₀⟫ ^ 2 :=
    Real.sq_sqrt (by
      nlinarith [sq_abs ⟪(u : EuclideanSpace ℝ (Fin d)), v₀⟫,
        abs_nonneg ⟪(u : EuclideanSpace ℝ (Fin d)), v₀⟫])
  have hnorm_sq := norm_sq_decomp_ortho hv₀ (norm_orthoUnitVec hd v₀ u)
    (inner_orthoUnitVec_eq_zero hd hv₀ u) x
  rw [sphericalOjaRemainder_def, inner_sphericalOjaStep_eq, sphericalOjaMartingaleDiff_def,
    alpha_def, beta_def, hnorm_sq]
  exact abs_remainder_core_le hd_real hr hs (inner_sphere_decomp hd hv₀ u x)
    (abs_inner_proj_le_add hd hv₀ u x) (sq_nonneg _)

/-! ### 4. Measurability and Uniform-in-$(d, k)$ Moment Bounds -/

private lemma measurable_ortho_triple_pair {d : ℕ} (hd : 2 ≤ d) (v₀ : EuclideanSpace ℝ (Fin d)) :
    Measurable fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
        EuclideanSpace ℝ (Fin d) ↦
      (⟪p.2, v₀⟫, ⟪p.2, orthoUnitVec hd v₀ p.1⟫,
        ‖projOrtho v₀ (orthoUnitVec hd v₀ p.1) p.2‖ ^ 2) := by
  have he : Measurable fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
      EuclideanSpace ℝ (Fin d) ↦ orthoUnitVec hd v₀ p.1 :=
    (measurable_orthoUnitVec hd v₀).comp measurable_fst
  have hA : Measurable fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
      EuclideanSpace ℝ (Fin d) ↦ ⟪p.2, v₀⟫ :=
    continuous_inner.measurable.comp (measurable_snd.prodMk measurable_const)
  have hC : Measurable fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
      EuclideanSpace ℝ (Fin d) ↦ ⟪p.2, orthoUnitVec hd v₀ p.1⟫ :=
    continuous_inner.measurable.comp (measurable_snd.prodMk he)
  have hproj : Measurable fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
      EuclideanSpace ℝ (Fin d) ↦ projOrtho v₀ (orthoUnitVec hd v₀ p.1) p.2 := by
    have hEq : (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
        EuclideanSpace ℝ (Fin d) ↦ projOrtho v₀ (orthoUnitVec hd v₀ p.1) p.2) =
        fun p ↦ p.2 - ⟪p.2, v₀⟫ • v₀ - ⟪p.2, orthoUnitVec hd v₀ p.1⟫ •
          orthoUnitVec hd v₀ p.1 := funext fun p ↦ projOrtho_def v₀ _ p.2
    rw [hEq]; exact (measurable_snd.sub (hA.smul measurable_const)).sub (hC.smul he)
  exact hA.prodMk (hC.prodMk ((measurable_norm.comp hproj).pow_const 2))

private lemma measurable_sphericalOjaMartingaleDiff_pair {d : ℕ} (hd : 2 ≤ d) (θ δ : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d)) :
    Measurable fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
        EuclideanSpace ℝ (Fin d) ↦
      sphericalOjaMartingaleDiff hd θ δ v₀ p.1 p.2 := by
  have ht := measurable_ortho_triple_pair hd v₀
  have hu := continuous_subtype_val.measurable.comp
    (measurable_fst : Measurable fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
      EuclideanSpace ℝ (Fin d) ↦ p.1)
  have hr := (continuous_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))).measurable.comp
    (hu.prodMk (measurable_const (a := v₀)))
  have hB := (continuous_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))).measurable.comp
    (measurable_snd.prodMk hu)
  have hA := measurable_fst.comp ht
  have hC := (measurable_fst.comp measurable_snd).comp ht
  have hDsq := (measurable_snd.comp measurable_snd).comp ht
  have hEq : (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
      EuclideanSpace ℝ (Fin d) ↦ sphericalOjaMartingaleDiff hd θ δ v₀ p.1 p.2) =
      fun p ↦
        δ * ⟪(p.1 : EuclideanSpace ℝ (Fin d)), v₀⟫ * (⟪p.2, v₀⟫ ^ 2 - (θ ^ 2 + 1)) +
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
    funext fun p ↦ sphericalOjaMartingaleDiff_def hd θ δ v₀ p.1 p.2
  rw [hEq]; fun_prop

private lemma measurable_sphericalOjaRemainder_pair {d : ℕ} (hd : 2 ≤ d) (θ δ : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d)) :
    Measurable fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
        EuclideanSpace ℝ (Fin d) ↦
      sphericalOjaRemainder hd θ δ v₀ p.1 p.2 := by
  have hu := continuous_subtype_val.measurable.comp
    (measurable_fst : Measurable fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
      EuclideanSpace ℝ (Fin d) ↦ p.1)
  have hr := (continuous_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))).measurable.comp
    (hu.prodMk (measurable_const (a := v₀)))
  have hnext := (continuous_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))).measurable.comp
    ((continuous_subtype_val.measurable.comp (measurable_sphericalOjaStep δ)).prodMk
      (measurable_const (a := v₀)))
  have hM := measurable_sphericalOjaMartingaleDiff_pair hd θ δ v₀
  have hEq : (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
      EuclideanSpace ℝ (Fin d) ↦ sphericalOjaRemainder hd θ δ v₀ p.1 p.2) =
      fun p ↦ (d : ℝ) ^ 2 *
        (⟪(sphericalOjaStep δ p.1 p.2 : EuclideanSpace ℝ (Fin d)), v₀⟫ -
          ((1 + alpha θ δ / (d : ℝ)) * ⟪(p.1 : EuclideanSpace ℝ (Fin d)), v₀⟫ -
            beta θ δ * ⟪(p.1 : EuclideanSpace ℝ (Fin d)), v₀⟫ ^ 3 / (d : ℝ) +
            sphericalOjaMartingaleDiff hd θ δ v₀ p.1 p.2 / (d : ℝ))) :=
    funext fun p ↦ sphericalOjaRemainder_def hd θ δ v₀ p.1 p.2
  rw [hEq]; fun_prop

/-- Adaptedness of `sphericalOjaMartingaleDiff` to $\mathcal{F}_{k+1}$. -/
theorem measurable_sphericalOjaMartingaleDiff {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (hd : 2 ≤ d)
    (θ δ : ℝ) (v₀ : EuclideanSpace ℝ (Fin d))
    {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hvHat₀_meas : Measurable vHat₀) (hX_meas : ∀ j, Measurable (X j)) (k : ℕ) :
    Measurable[streamingFiltration vHat₀ X hvHat₀_meas hX_meas (k + 1)]
      (fun ω ↦ sphericalOjaMartingaleDiff hd θ δ v₀
        (sphericalOjaIterate δ (vHat₀ ω) (fun j ↦ X j ω) k) (X k ω)) := by
  have hu :=
    (measurable_sphericalOjaIterate_streamingFiltration δ vHat₀ X hvHat₀_meas hX_meas k).mono
      ((streamingFiltration vHat₀ X hvHat₀_meas hX_meas).mono (Nat.le_succ k)) le_rfl
  have hXk := measurable_sample_streamingFiltration vHat₀ X hvHat₀_meas hX_meas (Nat.lt_succ_self k)
  simpa only [Function.comp_def] using
    (measurable_sphericalOjaMartingaleDiff_pair hd θ δ v₀).comp (hu.prodMk hXk)

/-- Adaptedness of `sphericalOjaRemainder` to $\mathcal{F}_{k+1}$. -/
theorem measurable_sphericalOjaRemainder {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (hd : 2 ≤ d)
    (θ δ : ℝ) (v₀ : EuclideanSpace ℝ (Fin d))
    {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hvHat₀_meas : Measurable vHat₀) (hX_meas : ∀ j, Measurable (X j)) (k : ℕ) :
    Measurable[streamingFiltration vHat₀ X hvHat₀_meas hX_meas (k + 1)]
      (fun ω ↦ sphericalOjaRemainder hd θ δ v₀
        (sphericalOjaIterate δ (vHat₀ ω) (fun j ↦ X j ω) k) (X k ω)) := by
  have hu :=
    (measurable_sphericalOjaIterate_streamingFiltration δ vHat₀ X hvHat₀_meas hX_meas k).mono
      ((streamingFiltration vHat₀ X hvHat₀_meas hX_meas).mono (Nat.le_succ k)) le_rfl
  have hXk := measurable_sample_streamingFiltration vHat₀ X hvHat₀_meas hX_meas (Nat.lt_succ_self k)
  simpa only [Function.comp_def] using
    (measurable_sphericalOjaRemainder_pair hd θ δ v₀).comp (hu.prodMk hXk)

private lemma add_pow_le_two_pow_mul {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (m : ℕ) :
    (u + v) ^ m ≤ (2 : ℝ) ^ m * (u ^ m + v ^ m) := by
  rcases le_total u v with h | h
  · calc (u + v) ^ m ≤ (2 * v) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
      _ = (2 : ℝ) ^ m * v ^ m := mul_pow 2 v m
      _ ≤ (2 : ℝ) ^ m * (u ^ m + v ^ m) := by gcongr; linarith [pow_nonneg hu m]
  · calc (u + v) ^ m ≤ (2 * u) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
      _ = (2 : ℝ) ^ m * u ^ m := mul_pow 2 u m
      _ ≤ (2 : ℝ) ^ m * (u ^ m + v ^ m) := by gcongr; linarith [pow_nonneg hv m]

private lemma add_four_pow_le {x1 x2 x3 x4 : ℝ}
    (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) (h4 : 0 ≤ x4) (m : ℕ) :
    (x1 + x2 + x3 + x4) ^ m ≤ (4 : ℝ) ^ m * (x1 ^ m + x2 ^ m + x3 ^ m + x4 ^ m) := by
  have h12 := add_pow_le_two_pow_mul h1 h2 m
  have h34 := add_pow_le_two_pow_mul h3 h4 m
  have hall := add_pow_le_two_pow_mul (add_nonneg h1 h2) (add_nonneg h3 h4) m
  have hfour : (2 : ℝ) ^ m * (2 : ℝ) ^ m = (4 : ℝ) ^ m := by rw [← mul_pow]; norm_num
  rw [show x1 + x2 + x3 + x4 = (x1 + x2) + (x3 + x4) by ring]
  calc ((x1 + x2) + (x3 + x4)) ^ m
      ≤ (2 : ℝ) ^ m * ((x1 + x2) ^ m + (x3 + x4) ^ m) := hall
    _ ≤ (2 : ℝ) ^ m * ((2 : ℝ) ^ m * (x1 ^ m + x2 ^ m) + (2 : ℝ) ^ m * (x3 ^ m + x4 ^ m)) := by
        gcongr
    _ = (2 : ℝ) ^ m * (2 : ℝ) ^ m * (x1 ^ m + x2 ^ m + x3 ^ m + x4 ^ m) := by ring
    _ = (4 : ℝ) ^ m * (x1 ^ m + x2 ^ m + x3 ^ m + x4 ^ m) := by rw [hfour]

private lemma sphericalOjaMartingaleEnv_le_base (θ δ : ℝ) {a c z : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hz : 0 ≤ z) :
    sphericalOjaMartingaleEnv θ δ a c z ≤
      (|δ| * (3 + 2 * (θ ^ 2 + 1)) + δ ^ 2 * (1 + (θ ^ 2 + 1)) / 2) *
        (1 + a + c + z) ^ 3 := by
  set S : ℝ := 1 + a + c + z
  have hS : 1 ≤ S := by dsimp only [S]; linarith
  have haS : a ≤ S := by dsimp only [S]; linarith
  have hcS : c ≤ S := by dsimp only [S]; linarith
  have hzS : z ≤ S := by dsimp only [S]; linarith
  have hacS : a + c ≤ S := by dsimp only [S]; linarith
  have hS2_le_S3 : S ^ 2 ≤ S ^ 3 := pow_le_pow_right₀ hS (by norm_num)
  have h1S3 : 1 ≤ S ^ 3 := one_le_pow₀ hS
  have ha2 : a ^ 2 ≤ S ^ 3 := (pow_le_pow_left₀ ha haS 2).trans hS2_le_S3
  have hac : a * c ≤ S ^ 3 :=
    (mul_le_mul haS hcS hc (by linarith)).trans (by simpa only [sq] using hS2_le_S3)
  have hac2 : (a + c) ^ 2 ≤ S ^ 3 := (pow_le_pow_left₀ (add_nonneg ha hc) hacS 2).trans hS2_le_S3
  have hac2z : (a + c) ^ 2 * z ≤ S ^ 3 := by
    calc (a + c) ^ 2 * z ≤ S ^ 2 * S := by gcongr
      _ = S ^ 3 := by ring
  rw [sphericalOjaMartingaleEnv_def]
  have h1 : a ^ 2 + a * c + (a + c) ^ 2 + 2 * (θ ^ 2 + 1) ≤ (3 + 2 * (θ ^ 2 + 1)) * S ^ 3 := by
    nlinarith [sq_nonneg θ]
  have h2 : (a + c) ^ 2 * z + (θ ^ 2 + 1) ≤ (1 + (θ ^ 2 + 1)) * S ^ 3 := by nlinarith [sq_nonneg θ]
  have hp1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg δ)
  have hp2 : δ ^ 2 * ((a + c) ^ 2 * z + (θ ^ 2 + 1)) / 2 ≤
      δ ^ 2 * ((1 + (θ ^ 2 + 1)) * S ^ 3) / 2 := by gcongr
  linarith

private lemma sphericalOjaRemainderEnv_le_base (θ δ : ℝ) {a c z : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hz : 0 ≤ z) :
    sphericalOjaRemainderEnv θ δ a c z ≤
      (δ ^ 2 / 2 + δ ^ 2 * (θ ^ 2 + 1) + 2 * |δ| ^ 3 + 4 * (1 + 2 * |δ|) * δ ^ 4) *
        (1 + a + c + z) ^ 10 := by
  set S : ℝ := 1 + a + c + z
  have hS : 1 ≤ S := by dsimp only [S]; linarith
  have hacS : a + c ≤ S := by dsimp only [S]; linarith
  have h2acS : 2 * a + c ≤ 2 * S := by dsimp only [S]; linarith
  have ha2c2 : a ^ 2 + c ^ 2 ≤ S ^ 2 :=
    (show a ^ 2 + c ^ 2 ≤ (a + c) ^ 2 by nlinarith).trans
      (pow_le_pow_left₀ (add_nonneg ha hc) hacS 2)
  have hsum2 : a ^ 2 + c ^ 2 + z ≤ 2 * S ^ 2 := by
    have hzS2 : z ≤ S ^ 2 := (show z ≤ S by dsimp only [S]; linarith).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ hS (by norm_num : 1 ≤ 2))
    linarith
  have ht1 : δ ^ 2 / 2 * (a + c) ^ 2 * (a ^ 2 + c ^ 2) ≤ (δ ^ 2 / 2) * S ^ 10 :=
    calc δ ^ 2 / 2 * (a + c) ^ 2 * (a ^ 2 + c ^ 2)
        ≤ δ ^ 2 / 2 * S ^ 2 * S ^ 2 := by gcongr
      _ = δ ^ 2 / 2 * S ^ 4 := by ring
      _ ≤ δ ^ 2 / 2 * S ^ 10 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hS (by norm_num)) (by positivity)
  have ht2 : δ ^ 2 * (θ ^ 2 + 1) ≤ (δ ^ 2 * (θ ^ 2 + 1)) * S ^ 10 := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (one_le_pow₀ hS (n := 10)) (by positivity : 0 ≤ δ ^ 2 * (θ ^ 2 + 1))
  have ht3 : |δ| ^ 3 / 2 * (a + c) ^ 3 * (2 * a + c) * (a ^ 2 + c ^ 2 + z) ≤
      (2 * |δ| ^ 3) * S ^ 10 :=
    calc |δ| ^ 3 / 2 * (a + c) ^ 3 * (2 * a + c) * (a ^ 2 + c ^ 2 + z)
        ≤ |δ| ^ 3 / 2 * S ^ 3 * (2 * S) * (2 * S ^ 2) := by gcongr
      _ = 2 * |δ| ^ 3 * S ^ 6 := by ring
      _ ≤ 2 * |δ| ^ 3 * S ^ 10 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hS (by norm_num)) (by positivity)
  have ht4 : (1 + |δ| * (a + c) * (2 * a + c)) *
      (δ ^ 4 * (a + c) ^ 4 * (a ^ 2 + c ^ 2 + z) ^ 2) ≤
      (4 * (1 + 2 * |δ|) * δ ^ 4) * S ^ 10 := by
    have hleft : 1 + |δ| * (a + c) * (2 * a + c) ≤ (1 + 2 * |δ|) * S ^ 2 := by
      have hprod : (a + c) * (2 * a + c) ≤ 2 * S ^ 2 :=
        calc (a + c) * (2 * a + c) ≤ S * (2 * S) := by gcongr
          _ = 2 * S ^ 2 := by ring
      have h1S2 : 1 ≤ S ^ 2 := one_le_pow₀ hS
      have hm := mul_le_mul_of_nonneg_left hprod (abs_nonneg δ)
      linarith
    have hright : δ ^ 4 * (a + c) ^ 4 * (a ^ 2 + c ^ 2 + z) ^ 2 ≤ 4 * δ ^ 4 * S ^ 8 :=
      calc δ ^ 4 * (a + c) ^ 4 * (a ^ 2 + c ^ 2 + z) ^ 2
          ≤ δ ^ 4 * S ^ 4 * (2 * S ^ 2) ^ 2 := by gcongr
        _ = 4 * δ ^ 4 * S ^ 8 := by ring
    calc _ ≤ ((1 + 2 * |δ|) * S ^ 2) * (4 * δ ^ 4 * S ^ 8) := by gcongr
      _ = (4 * (1 + 2 * |δ|) * δ ^ 4) * S ^ 10 := by ring
  rw [sphericalOjaRemainderEnv_def]; linarith

universe u

private lemma moment_bound_of_le_base (θ : ℝ) {K : ℝ} (hK : 0 ≤ K) (N j : ℕ) :
    ∃ C > 0, ∀ {d : ℕ} (hd : 2 ≤ d) {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {v₀ : EuclideanSpace ℝ (Fin d)}, ‖v₀‖ = 1 →
      ∀ {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
        {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
        (hvHat₀_meas : Measurable vHat₀) (hX_meas : ∀ m, Measurable (X m)),
        iIndepFun X P → IndepFun vHat₀ (fun ω m ↦ X m ω) P →
        ∀ {k : ℕ}, HasLaw (X k) (multivariateGaussian 0 (spikedCov θ v₀)) P →
        ∀ {uVec : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1},
          Measurable[streamingFiltration vHat₀ X hvHat₀_meas hX_meas k] uVec →
          ∀ {f : Ω → ℝ}, Measurable f →
            (∀ ω, |f ω| ≤ K * (1 + |⟪X k ω, v₀⟫| + |⟪X k ω, orthoUnitVec hd v₀ (uVec ω)⟫| +
              ‖projOrtho v₀ (orthoUnitVec hd v₀ (uVec ω)) (X k ω)‖ ^ 2 / (d : ℝ)) ^ N) →
            Integrable (fun ω ↦ |f ω| ^ j) P ∧ ∫ ω, |f ω| ^ j ∂P ≤ C := by
  set m : ℕ := N * j
  obtain ⟨Cχ, hCχ_pos, hCχ⟩ := integral_abs_pow_chiSquared_div_le m
  set mA : ℝ := ∫ x, |x| ^ m ∂gaussianReal 0 (spikeVar θ)
  set mC : ℝ := ∫ x, |x| ^ m ∂gaussianReal 0 1
  have hmA_nn : 0 ≤ mA := integral_nonneg fun x ↦ pow_nonneg (abs_nonneg x) m
  have hmC_nn : 0 ≤ mC := integral_nonneg fun x ↦ pow_nonneg (abs_nonneg x) m
  refine ⟨K ^ j * (4 : ℝ) ^ m * (1 + mA + mC + Cχ) + 1, by positivity, ?_⟩
  intro d hd Ω _ P _ v₀ hv₀ vHat₀ X hvHat₀_meas hX_meas hX_indep hv₀_indep k hXk_law uVec hu f
    hf_meas hf_le
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  set A : Ω → ℝ := fun ω ↦ ⟪X k ω, v₀⟫
  set Cfun : Ω → ℝ := fun ω ↦ ⟪X k ω, orthoUnitVec hd v₀ (uVec ω)⟫
  set Dsq : Ω → ℝ := fun ω ↦ ‖projOrtho v₀ (orthoUnitVec hd v₀ (uVec ω)) (X k ω)‖ ^ 2
  have hA_law := hasLaw_compA hd θ hv₀ hvHat₀_meas hX_meas hX_indep hv₀_indep hXk_law hu
  have hC_law := hasLaw_compC hd θ hv₀ hvHat₀_meas hX_meas hX_indep hv₀_indep hXk_law hu
  have hD_law := hasLaw_compD_norm_sq hd θ hv₀ hvHat₀_meas hX_meas hX_indep hv₀_indep hXk_law hu
  have hAm_int := hA_law.integrable_fun_comp (integral_abs_pow_gaussianReal_bound (spikeVar θ) m)
  have hCm_int := hC_law.integrable_fun_comp (integral_abs_pow_gaussianReal_bound 1 m)
  have hDχ_abs_int : Integrable (fun ω ↦ |Dsq ω / (d : ℝ)| ^ m) P := by
    have hEq : (fun ω ↦ |Dsq ω / (d : ℝ)| ^ m) = fun ω ↦ ‖(Dsq ω / (d : ℝ)) ^ m‖ :=
      funext fun ω ↦ by rw [Real.norm_eq_abs, abs_pow]
    exact hEq ▸ (hD_law.integrable_fun_comp (hCχ d hd).1).norm
  have hAm_eq : ∫ ω, |A ω| ^ m ∂P = mA :=
    hA_law.integral_comp (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ |x| ^ m) _)
  have hCm_eq : ∫ ω, |Cfun ω| ^ m ∂P = mC :=
    hC_law.integral_comp (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ |x| ^ m) _)
  have hDm_eq : ∫ ω, |Dsq ω / (d : ℝ)| ^ m ∂P =
      ∫ x, |x / (d : ℝ)| ^ m ∂TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - 2) :=
    hD_law.integral_comp (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ |x / (d : ℝ)| ^ m) _)
  have h1A_int : Integrable (fun ω ↦ (1 : ℝ) + |A ω| ^ m) P := (integrable_const 1).add hAm_int
  have h1AC_int : Integrable (fun ω ↦ (1 : ℝ) + |A ω| ^ m + |Cfun ω| ^ m) P := h1A_int.add hCm_int
  have h1ACD_int : Integrable (fun ω ↦ (1 : ℝ) + |A ω| ^ m + |Cfun ω| ^ m + |Dsq ω / (d : ℝ)| ^ m)
      P := h1AC_int.add hDχ_abs_int
  set G : Ω → ℝ := fun ω ↦
    K ^ j * (4 : ℝ) ^ m * ((1 : ℝ) + |A ω| ^ m + |Cfun ω| ^ m + |Dsq ω / (d : ℝ)| ^ m)
  have hG_int : Integrable G P := h1ACD_int.const_mul _
  have hpt : ∀ ω, |f ω| ^ j ≤ G ω := fun ω ↦ by
    have hz_nn : 0 ≤ Dsq ω / (d : ℝ) := div_nonneg (sq_nonneg _) hd_pos.le
    calc |f ω| ^ j ≤ (K * (1 + |A ω| + |Cfun ω| + Dsq ω / (d : ℝ)) ^ N) ^ j :=
          pow_le_pow_left₀ (abs_nonneg _) (hf_le ω) j
      _ = K ^ j * (1 + |A ω| + |Cfun ω| + Dsq ω / (d : ℝ)) ^ m := by rw [mul_pow, ← pow_mul]
      _ ≤ K ^ j * ((4 : ℝ) ^ m *
            (1 ^ m + |A ω| ^ m + |Cfun ω| ^ m + (Dsq ω / (d : ℝ)) ^ m)) := by
          gcongr; exact add_four_pow_le zero_le_one (abs_nonneg _) (abs_nonneg _) hz_nn m
      _ = G ω := by dsimp only [G]; rw [one_pow, abs_of_nonneg hz_nn]; ring
  have hf_int : Integrable (fun ω ↦ |f ω| ^ j) P :=
    hG_int.mono' ((continuous_abs.measurable.comp hf_meas).pow_const j).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) j)]; exact hpt ω)
  refine ⟨hf_int, ?_⟩
  have hint_le : ∫ ω, |f ω| ^ j ∂P ≤ ∫ ω, G ω ∂P := integral_mono hf_int hG_int hpt
  have hG_eval : ∫ ω, G ω ∂P = K ^ j * (4 : ℝ) ^ m *
      (1 + mA + mC +
        ∫ x, |x / (d : ℝ)| ^ m ∂TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - 2)) := by
    dsimp only [G]
    rw [integral_const_mul, integral_add h1AC_int hDχ_abs_int, integral_add h1A_int hCm_int,
      integral_add (integrable_const 1) hAm_int, integral_const, probReal_univ, one_smul,
      hAm_eq, hCm_eq, hDm_eq]
  have hDχ_le := (hCχ d hd).2
  have hmul_le : K ^ j * (4 : ℝ) ^ m *
      (1 + mA + mC +
        ∫ x, |x / (d : ℝ)| ^ m ∂TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - 2)) ≤
      K ^ j * (4 : ℝ) ^ m * (1 + mA + mC + Cχ) := by gcongr
  linarith

private lemma env_moment_bound_helper (θ δ : ℝ) {K : ℝ} (hK : 0 ≤ K) (N j : ℕ)
    (env : ℝ → ℝ → ℝ → ℝ)
    (henv_nn : ∀ {a c z}, 0 ≤ a → 0 ≤ c → 0 ≤ z → 0 ≤ env a c z)
    (henv_le : ∀ {a c z}, 0 ≤ a → 0 ≤ c → 0 ≤ z → env a c z ≤ K * (1 + a + c + z) ^ N)
    (henv_meas : ∀ d : ℕ, Measurable fun p : ℝ × ℝ × ℝ ↦ env |p.1| |p.2.1| (p.2.2 / (d : ℝ))) :
    ∃ C > 0, ∀ {d : ℕ} (hd : 2 ≤ d) {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {v₀ : EuclideanSpace ℝ (Fin d)}, ‖v₀‖ = 1 →
      ∀ {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
        {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)},
        Measurable vHat₀ → (∀ m, Measurable (X m)) →
        iIndepFun X P → IndepFun vHat₀ (fun ω m ↦ X m ω) P →
        ∀ {k : ℕ}, HasLaw (X k) (multivariateGaussian 0 (spikedCov θ v₀)) P →
        let e ω := orthoUnitVec hd v₀ (sphericalOjaIterate δ (vHat₀ ω) (fun m ↦ X m ω) k)
        Integrable (fun ω ↦
          env |⟪X k ω, v₀⟫| |⟪X k ω, e ω⟫| (‖projOrtho v₀ (e ω) (X k ω)‖ ^ 2 / (d : ℝ)) ^ j) P ∧
        ∫ ω, env |⟪X k ω, v₀⟫| |⟪X k ω, e ω⟫|
          (‖projOrtho v₀ (e ω) (X k ω)‖ ^ 2 / (d : ℝ)) ^ j ∂P ≤ C := by
  obtain ⟨C, hC_pos, hC⟩ := moment_bound_of_le_base.{u} θ hK N j
  refine ⟨C, hC_pos, fun {d} hd {Ω} _ {P} _ {v₀} hv₀ {vHat₀} {X} hvHat₀_meas hX_meas hX_indep
      hv₀_indep {k} hXk_law ↦ ?_⟩
  dsimp only
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hu_F := measurable_sphericalOjaIterate_streamingFiltration δ vHat₀ X hvHat₀_meas hX_meas k
  have hu := hu_F.mono ((streamingFiltration vHat₀ X hvHat₀_meas hX_meas).le k) le_rfl
  set uVec := fun ω ↦ sphericalOjaIterate δ (vHat₀ ω) (fun m ↦ X m ω) k
  set e := fun ω ↦ orthoUnitVec hd v₀ (uVec ω)
  have hf_meas : Measurable fun ω ↦
      env |⟪X k ω, v₀⟫| |⟪X k ω, e ω⟫| (‖projOrtho v₀ (e ω) (X k ω)‖ ^ 2 / (d : ℝ)) :=
    (henv_meas d).comp ((measurable_ortho_triple_pair hd v₀).comp (hu.prodMk (hX_meas k)))
  have hnn : ∀ ω,
      0 ≤ env |⟪X k ω, v₀⟫| |⟪X k ω, e ω⟫| (‖projOrtho v₀ (e ω) (X k ω)‖ ^ 2 / (d : ℝ)) :=
    fun ω ↦ henv_nn (abs_nonneg _) (abs_nonneg _) (div_nonneg (sq_nonneg _) hd_pos.le)
  have hres := hC hd hv₀ hvHat₀_meas hX_meas hX_indep hv₀_indep hXk_law hu_F hf_meas (fun ω ↦ by
    rw [abs_of_nonneg (hnn ω)]
    exact henv_le (abs_nonneg _) (abs_nonneg _) (div_nonneg (sq_nonneg _) hd_pos.le))
  simpa only [abs_of_nonneg (hnn _)] using hres

/-- Uniform-in-$(d, k)$ moment bounds of all orders for `sphericalOjaMartingaleEnv`. -/
theorem sphericalOjaMartingaleEnv_moment_bound (θ δ : ℝ) (j : ℕ) :
    ∃ C > 0, ∀ {d : ℕ} (hd : 2 ≤ d) {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {v₀ : EuclideanSpace ℝ (Fin d)}, ‖v₀‖ = 1 →
      ∀ {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
        {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)},
        Measurable vHat₀ → (∀ m, Measurable (X m)) →
        iIndepFun X P → IndepFun vHat₀ (fun ω m ↦ X m ω) P →
        ∀ {k : ℕ}, HasLaw (X k) (multivariateGaussian 0 (spikedCov θ v₀)) P →
        let e ω := orthoUnitVec hd v₀ (sphericalOjaIterate δ (vHat₀ ω) (fun m ↦ X m ω) k)
        Integrable (fun ω ↦
          sphericalOjaMartingaleEnv θ δ |⟪X k ω, v₀⟫| |⟪X k ω, e ω⟫|
            (‖projOrtho v₀ (e ω) (X k ω)‖ ^ 2 / (d : ℝ)) ^ j) P ∧
        ∫ ω, sphericalOjaMartingaleEnv θ δ |⟪X k ω, v₀⟫| |⟪X k ω, e ω⟫|
          (‖projOrtho v₀ (e ω) (X k ω)‖ ^ 2 / (d : ℝ)) ^ j ∂P ≤ C :=
  env_moment_bound_helper.{u} θ δ
    (by positivity : 0 ≤ |δ| * (3 + 2 * (θ ^ 2 + 1)) + δ ^ 2 * (1 + (θ ^ 2 + 1)) / 2) 3 j
    (sphericalOjaMartingaleEnv θ δ) (fun ha hc hz ↦ sphericalOjaMartingaleEnv_nonneg θ δ ha hc hz)
    (fun ha hc hz ↦ sphericalOjaMartingaleEnv_le_base θ δ ha hc hz) (fun d ↦ by
      have hEq : (fun p : ℝ × ℝ × ℝ ↦
          sphericalOjaMartingaleEnv θ δ |p.1| |p.2.1| (p.2.2 / (d : ℝ))) =
          fun p ↦ |δ| * (|p.1| ^ 2 + |p.1| * |p.2.1| + (|p.1| + |p.2.1|) ^ 2 + 2 * (θ ^ 2 + 1)) +
            δ ^ 2 * ((|p.1| + |p.2.1|) ^ 2 * (p.2.2 / (d : ℝ)) + (θ ^ 2 + 1)) / 2 :=
        funext fun p ↦ sphericalOjaMartingaleEnv_def θ δ _ _ _
      rw [hEq]; fun_prop)

/-- Uniform-in-$(d, k)$ moment bounds of all orders for `sphericalOjaMartingaleDiffSubEnv`. -/
theorem sphericalOjaMartingaleDiffSubEnv_moment_bound (θ δ : ℝ) (j : ℕ) :
    ∃ C > 0, ∀ {d : ℕ} (hd : 2 ≤ d) {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {v₀ : EuclideanSpace ℝ (Fin d)}, ‖v₀‖ = 1 →
      ∀ {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
        {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)},
        Measurable vHat₀ → (∀ m, Measurable (X m)) →
        iIndepFun X P → IndepFun vHat₀ (fun ω m ↦ X m ω) P →
        ∀ {k : ℕ}, HasLaw (X k) (multivariateGaussian 0 (spikedCov θ v₀)) P →
        let e ω := orthoUnitVec hd v₀ (sphericalOjaIterate δ (vHat₀ ω) (fun m ↦ X m ω) k)
        Integrable (fun ω ↦
          sphericalOjaMartingaleDiffSubEnv θ δ |⟪X k ω, v₀⟫| |⟪X k ω, e ω⟫|
            (‖projOrtho v₀ (e ω) (X k ω)‖ ^ 2 / (d : ℝ)) ^ j) P ∧
        ∫ ω, sphericalOjaMartingaleDiffSubEnv θ δ |⟪X k ω, v₀⟫| |⟪X k ω, e ω⟫|
          (‖projOrtho v₀ (e ω) (X k ω)‖ ^ 2 / (d : ℝ)) ^ j ∂P ≤ C := by
  simpa only [sphericalOjaMartingaleDiffSubEnv_def, ← sphericalOjaMartingaleEnv_def] using
    sphericalOjaMartingaleEnv_moment_bound.{u} θ δ j

/-- Uniform-in-$(d, k)$ moment bounds of all orders for `sphericalOjaRemainderEnv`. -/
theorem sphericalOjaRemainderEnv_moment_bound (θ δ : ℝ) (j : ℕ) :
    ∃ C > 0, ∀ {d : ℕ} (hd : 2 ≤ d) {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {v₀ : EuclideanSpace ℝ (Fin d)}, ‖v₀‖ = 1 →
      ∀ {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
        {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)},
        Measurable vHat₀ → (∀ m, Measurable (X m)) →
        iIndepFun X P → IndepFun vHat₀ (fun ω m ↦ X m ω) P →
        ∀ {k : ℕ}, HasLaw (X k) (multivariateGaussian 0 (spikedCov θ v₀)) P →
        let e ω := orthoUnitVec hd v₀ (sphericalOjaIterate δ (vHat₀ ω) (fun m ↦ X m ω) k)
        Integrable (fun ω ↦
          sphericalOjaRemainderEnv θ δ |⟪X k ω, v₀⟫| |⟪X k ω, e ω⟫|
            (‖projOrtho v₀ (e ω) (X k ω)‖ ^ 2 / (d : ℝ)) ^ j) P ∧
        ∫ ω, sphericalOjaRemainderEnv θ δ |⟪X k ω, v₀⟫| |⟪X k ω, e ω⟫|
          (‖projOrtho v₀ (e ω) (X k ω)‖ ^ 2 / (d : ℝ)) ^ j ∂P ≤ C :=
  env_moment_bound_helper.{u} θ δ
    (by positivity : 0 ≤ δ ^ 2 / 2 + δ ^ 2 * (θ ^ 2 + 1) + 2 * |δ| ^ 3 +
      4 * (1 + 2 * |δ|) * δ ^ 4) 10 j
    (sphericalOjaRemainderEnv θ δ) (fun ha hc hz ↦ sphericalOjaRemainderEnv_nonneg θ δ ha hc hz)
    (fun ha hc hz ↦ sphericalOjaRemainderEnv_le_base θ δ ha hc hz) (fun d ↦ by
      have hEq : (fun p : ℝ × ℝ × ℝ ↦
          sphericalOjaRemainderEnv θ δ |p.1| |p.2.1| (p.2.2 / (d : ℝ))) =
          fun p ↦ δ ^ 2 / 2 * (|p.1| + |p.2.1|) ^ 2 * (|p.1| ^ 2 + |p.2.1| ^ 2) +
            δ ^ 2 * (θ ^ 2 + 1) +
            |δ| ^ 3 / 2 * (|p.1| + |p.2.1|) ^ 3 * (2 * |p.1| + |p.2.1|) *
              (|p.1| ^ 2 + |p.2.1| ^ 2 + p.2.2 / (d : ℝ)) +
            (1 + |δ| * (|p.1| + |p.2.1|) * (2 * |p.1| + |p.2.1|)) *
              (δ ^ 4 * (|p.1| + |p.2.1|) ^ 4 *
                (|p.1| ^ 2 + |p.2.1| ^ 2 + p.2.2 / (d : ℝ)) ^ 2) :=
        funext fun p ↦ sphericalOjaRemainderEnv_def θ δ _ _ _
      rw [hEq]; fun_prop)

/-- Uniform-in-$(d, k)$ moment bounds of all orders for `sphericalOjaMartingaleDiff`. -/
theorem sphericalOjaMartingaleDiff_moment_bound (θ δ : ℝ) (j : ℕ) :
    ∃ C > 0, ∀ {d : ℕ} (hd : 2 ≤ d) {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {v₀ : EuclideanSpace ℝ (Fin d)}, ‖v₀‖ = 1 →
      ∀ {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
        {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)},
        Measurable vHat₀ → (∀ m, Measurable (X m)) →
        iIndepFun X P → IndepFun vHat₀ (fun ω m ↦ X m ω) P →
        ∀ {k : ℕ}, HasLaw (X k) (multivariateGaussian 0 (spikedCov θ v₀)) P →
        Integrable (fun ω ↦
          |sphericalOjaMartingaleDiff hd θ δ v₀
            (sphericalOjaIterate δ (vHat₀ ω) (fun m ↦ X m ω) k) (X k ω)| ^ j) P ∧
        ∫ ω, |sphericalOjaMartingaleDiff hd θ δ v₀
          (sphericalOjaIterate δ (vHat₀ ω) (fun m ↦ X m ω) k) (X k ω)| ^ j ∂P ≤ C := by
  obtain ⟨C, hC_pos, hC⟩ := moment_bound_of_le_base.{u} θ
    (by positivity : 0 ≤ |δ| * (3 + 2 * (θ ^ 2 + 1)) + δ ^ 2 * (1 + (θ ^ 2 + 1)) / 2) 3 j
  refine ⟨C, hC_pos, fun {d} hd {Ω} _ {P} _ {v₀} hv₀ {vHat₀} {X} hvHat₀_meas hX_meas hX_indep
      hv₀_indep {k} hXk_law ↦
    hC hd hv₀ hvHat₀_meas hX_meas hX_indep hv₀_indep hXk_law
      (measurable_sphericalOjaIterate_streamingFiltration δ vHat₀ X hvHat₀_meas hX_meas k)
      ((measurable_sphericalOjaMartingaleDiff hd θ δ v₀ hvHat₀_meas hX_meas k).mono
        ((streamingFiltration vHat₀ X hvHat₀_meas hX_meas).le (k + 1)) le_rfl)
      (fun ω ↦ (abs_sphericalOjaMartingaleDiff_le hd θ δ hv₀ _ (X k ω)).trans
        (sphericalOjaMartingaleEnv_le_base θ δ (abs_nonneg _) (abs_nonneg _)
          (div_nonneg (sq_nonneg _) (Nat.cast_nonneg d))))⟩

/-- Uniform-in-$(d, k)$ moment bounds of all orders for `sphericalOjaRemainder`. -/
theorem sphericalOjaRemainder_moment_bound (θ δ : ℝ) (j : ℕ) :
    ∃ C > 0, ∀ {d : ℕ} (hd : 2 ≤ d) {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {v₀ : EuclideanSpace ℝ (Fin d)}, ‖v₀‖ = 1 →
      ∀ {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
        {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)},
        Measurable vHat₀ → (∀ m, Measurable (X m)) →
        iIndepFun X P → IndepFun vHat₀ (fun ω m ↦ X m ω) P →
        ∀ {k : ℕ}, HasLaw (X k) (multivariateGaussian 0 (spikedCov θ v₀)) P →
        Integrable (fun ω ↦
          |sphericalOjaRemainder hd θ δ v₀
            (sphericalOjaIterate δ (vHat₀ ω) (fun m ↦ X m ω) k) (X k ω)| ^ j) P ∧
        ∫ ω, |sphericalOjaRemainder hd θ δ v₀
          (sphericalOjaIterate δ (vHat₀ ω) (fun m ↦ X m ω) k) (X k ω)| ^ j ∂P ≤ C := by
  obtain ⟨C, hC_pos, hC⟩ := moment_bound_of_le_base.{u} θ
    (by positivity : 0 ≤ δ ^ 2 / 2 + δ ^ 2 * (θ ^ 2 + 1) + 2 * |δ| ^ 3 +
      4 * (1 + 2 * |δ|) * δ ^ 4) 10 j
  refine ⟨C, hC_pos, fun {d} hd {Ω} _ {P} _ {v₀} hv₀ {vHat₀} {X} hvHat₀_meas hX_meas hX_indep
      hv₀_indep {k} hXk_law ↦
    hC hd hv₀ hvHat₀_meas hX_meas hX_indep hv₀_indep hXk_law
      (measurable_sphericalOjaIterate_streamingFiltration δ vHat₀ X hvHat₀_meas hX_meas k)
      ((measurable_sphericalOjaRemainder hd θ δ v₀ hvHat₀_meas hX_meas k).mono
        ((streamingFiltration vHat₀ X hvHat₀_meas hX_meas).le (k + 1)) le_rfl)
      (fun ω ↦ (abs_sphericalOjaRemainder_le hd θ δ hv₀ _ (X k ω)).trans
        (sphericalOjaRemainderEnv_le_base θ δ (abs_nonneg _) (abs_nonneg _)
          (div_nonneg (sq_nonneg _) (Nat.cast_nonneg d))))⟩

/-! ### 5. Martingale Difference Property, Bounded-Past Orthogonality, and `lemma:BAGJ_recursion` -/

private lemma isProbabilityMeasure_chiSq_sub_two {d : ℕ} (hd : 2 ≤ d) :
    IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - 2)) :=
  TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure
    (by linarith [show (2 : ℝ) ≤ (d : ℝ) by exact_mod_cast hd])

private lemma integrable_div_chiSq {d : ℕ} (hd : 2 ≤ d) :
    Integrable (fun y : ℝ ↦ y / (d : ℝ))
      (TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - 2)) := by
  obtain ⟨_, _, hC⟩ := integral_abs_pow_chiSquared_div_le 1
  simpa only [pow_one] using (hC d hd).1

private lemma integral_div_chiSq {d : ℕ} (hd : 2 ≤ d) :
    ∫ y : ℝ, y / (d : ℝ) ∂TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - 2) =
      ((d : ℝ) - 2) / (d : ℝ) := by
  rw [integral_div, TauCeti.Probability.integral_id_chiSquaredMeasure
    (by linarith [show (2 : ℝ) ≤ (d : ℝ) by exact_mod_cast hd])]

private lemma integral_sum_six_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {t₁ t₂ t₃ t₄ t₅ t₆ : Ω → ℝ}
    (h₁ : Integrable t₁ P ∧ ∫ ω, t₁ ω ∂P = 0) (h₂ : Integrable t₂ P ∧ ∫ ω, t₂ ω ∂P = 0)
    (h₃ : Integrable t₃ P ∧ ∫ ω, t₃ ω ∂P = 0) (h₄ : Integrable t₄ P ∧ ∫ ω, t₄ ω ∂P = 0)
    (h₅ : Integrable t₅ P ∧ ∫ ω, t₅ ω ∂P = 0) (h₆ : Integrable t₆ P ∧ ∫ ω, t₆ ω ∂P = 0) :
    ∫ ω, (t₁ ω + t₂ ω + t₃ ω + t₄ ω + t₅ ω + t₆ ω) ∂P = 0 := by
  have i12 : Integrable (fun ω ↦ t₁ ω + t₂ ω) P := h₁.1.add h₂.1
  have i13 : Integrable (fun ω ↦ t₁ ω + t₂ ω + t₃ ω) P := i12.add h₃.1
  have i14 : Integrable (fun ω ↦ t₁ ω + t₂ ω + t₃ ω + t₄ ω) P := i13.add h₄.1
  have i15 : Integrable (fun ω ↦ t₁ ω + t₂ ω + t₃ ω + t₄ ω + t₅ ω) P := i14.add h₅.1
  rw [integral_add i15 h₆.1, integral_add i14 h₅.1, integral_add i13 h₄.1,
    integral_add i12 h₃.1, integral_add h₁.1 h₂.1, h₁.2, h₂.2, h₃.2, h₄.2, h₅.2, h₆.2]; ring

private lemma martingale_decomp_real {d θ δ r s A C B Dsq : ℝ}
    (hs : s ^ 2 = 1 - r ^ 2) (hB : B = r * A + s * C) :
    δ * r * (A ^ 2 - (θ ^ 2 + 1)) + δ * s * A * C -
      δ * r * (B ^ 2 - (θ ^ 2 * r ^ 2 + 1)) -
      δ ^ 2 * r * (B ^ 2 * (Dsq / d) - ((d - 2) / d) * (θ ^ 2 * r ^ 2 + 1)) / 2 =
      (δ * r * (1 - r ^ 2)) * (A ^ 2 * (1 * 1) - (θ ^ 2 + 1)) +
        (δ * s * (1 - 2 * r ^ 2)) * (A * (C * 1) - 0) +
        (-(δ * r * (1 - r ^ 2))) * (1 * (C ^ 2 * 1) - 1) +
        (-(δ ^ 2 / 2 * r ^ 3)) * (A ^ 2 * (1 * (Dsq / d)) - ((d - 2) / d) * (θ ^ 2 + 1)) +
        (-(δ ^ 2 * r ^ 2 * s)) * (A * (C * (Dsq / d)) - 0) +
        (-(δ ^ 2 / 2 * r * (1 - r ^ 2))) * (1 * (C ^ 2 * (Dsq / d)) - (d - 2) / d) := by
  have hB2 : B ^ 2 = r ^ 2 * A ^ 2 + 2 * r * s * A * C + (1 - r ^ 2) * C ^ 2 := by
    rw [hB]; linear_combination C ^ 2 * hs
  rw [hB2]; ring

section MartingaleStep

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {d : ℕ} (hd : 2 ≤ d) (θ δ : ℝ)
  {v₀ : EuclideanSpace ℝ (Fin d)} (hv₀ : ‖v₀‖ = 1)
  {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
  {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
  (hvHat₀_meas : Measurable vHat₀) (hX_meas : ∀ m, Measurable (X m))
  (hX_indep : iIndepFun X P) (hv₀_indep : IndepFun vHat₀ (fun ω m ↦ X m ω) P)
  {k : ℕ} (hXk_law : HasLaw (X k) (multivariateGaussian 0 (spikedCov θ v₀)) P)

include hv₀ hvHat₀_meas hX_meas hX_indep hv₀_indep hXk_law

private lemma integrable_sphericalOjaMartingaleDiff :
    Integrable (fun ω ↦ sphericalOjaMartingaleDiff hd θ δ v₀
      (sphericalOjaIterate δ (vHat₀ ω) (fun m ↦ X m ω) k) (X k ω)) P := by
  obtain ⟨_, _, hM1_all⟩ := sphericalOjaMartingaleDiff_moment_bound θ δ 1
  have h1 := (hM1_all hd hv₀ hvHat₀_meas hX_meas hX_indep hv₀_indep hXk_law).1
  have hmeas := (measurable_sphericalOjaMartingaleDiff hd θ δ v₀ hvHat₀_meas hX_meas k).mono
    ((streamingFiltration vHat₀ X hvHat₀_meas hX_meas).le (k + 1)) le_rfl
  exact h1.mono' hmeas.aestronglyMeasurable
    (Eventually.of_forall fun _ ↦ by simp only [Real.norm_eq_abs, pow_one, le_refl])

private lemma integral_mul_triple_sub_eq_zero
    {g : Ω → ℝ} (hg_F : Measurable[streamingFiltration vHat₀ X hvHat₀_meas hX_meas k] g)
    (hg_bdd : ∃ M : ℝ, ∀ ω, |g ω| ≤ M)
    {f₁ f₂ f₃ : ℝ → ℝ} (hf₁_m : Measurable f₁) (hf₂_m : Measurable f₂) (hf₃_m : Measurable f₃)
    (hf₁ : Integrable f₁ (gaussianReal 0 (spikeVar θ)))
    (hf₂ : Integrable f₂ (gaussianReal 0 1))
    (hf₃ : Integrable f₃ (TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - 2))) (c : ℝ)
    (hval : (∫ a, f₁ a ∂gaussianReal 0 (spikeVar θ)) *
      ((∫ b, f₂ b ∂gaussianReal 0 1) *
        (∫ y, f₃ y ∂TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - 2))) = c) :
    let uVec ω := sphericalOjaIterate δ (vHat₀ ω) (fun m ↦ X m ω) k
    Integrable (fun ω ↦ g ω * (f₁ ⟪X k ω, v₀⟫ * (f₂ ⟪X k ω, orthoUnitVec hd v₀ (uVec ω)⟫ *
      f₃ (‖projOrtho v₀ (orthoUnitVec hd v₀ (uVec ω)) (X k ω)‖ ^ 2)) - c)) P ∧
    ∫ ω, g ω * (f₁ ⟪X k ω, v₀⟫ * (f₂ ⟪X k ω, orthoUnitVec hd v₀ (uVec ω)⟫ *
      f₃ (‖projOrtho v₀ (orthoUnitVec hd v₀ (uVec ω)) (X k ω)‖ ^ 2)) - c) ∂P = 0 := by
  dsimp only
  have _ := isProbabilityMeasure_chiSq_sub_two hd
  have _ : IsProbabilityMeasure (orthoComponentLaw d θ) := by
    rw [orthoComponentLaw_def]; infer_instance
  let h : ℝ × ℝ × ℝ → ℝ := fun p ↦ f₁ p.1 * (f₂ p.2.1 * f₃ p.2.2) - c
  have hh_meas : Measurable h :=
    ((hf₁_m.comp measurable_fst).mul ((hf₂_m.comp (measurable_fst.comp measurable_snd)).mul
      (hf₃_m.comp (measurable_snd.comp measurable_snd)))).sub measurable_const
  have hprod_int : Integrable (fun p : ℝ × ℝ × ℝ ↦ f₁ p.1 * (f₂ p.2.1 * f₃ p.2.2))
      (orthoComponentLaw d θ) := by
    rw [orthoComponentLaw_def]; exact hf₁.smul_prod (hf₂.smul_prod hf₃)
  have hh_zero : ∫ p, h p ∂orthoComponentLaw d θ = 0 := by
    dsimp only [h]
    rw [integral_sub hprod_int (integrable_const c), integral_const, probReal_univ, one_smul,
      orthoComponentLaw_def, integral_prod_mul f₁ (fun q : ℝ × ℝ ↦ f₂ q.1 * f₃ q.2),
      integral_prod_mul f₂ f₃, hval, sub_self]
  obtain ⟨M, hM⟩ := hg_bdd
  have hg_m := hg_F.mono ((streamingFiltration vHat₀ X hvHat₀_meas hX_meas).le k) le_rfl
  have hg_int : Integrable g P := Integrable.of_bound hg_m.aestronglyMeasurable M
    (Eventually.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hM ω)
  have hu := measurable_sphericalOjaIterate_streamingFiltration δ vHat₀ X hvHat₀_meas hX_meas k
  set e := fun ω ↦ orthoUnitVec hd v₀ (sphericalOjaIterate δ (vHat₀ ω) (fun m ↦ X m ω) k)
  set T : Ω → ℝ × ℝ × ℝ := fun ω ↦ (⟪X k ω, v₀⟫, ⟪X k ω, e ω⟫, ‖projOrtho v₀ (e ω) (X k ω)‖ ^ 2)
  have hT_law := (lemma_Xk_components_indep_joint hd θ hv₀ hvHat₀_meas hX_meas hX_indep
    hv₀_indep hXk_law hu).2
  have hhT_int : Integrable (fun ω ↦ h (T ω)) P :=
    hT_law.integrable_fun_comp (hprod_int.sub (integrable_const c))
  have hind : IndepFun g (fun ω ↦ h (T ω)) P :=
    (indepFun_past_triple hd θ hv₀ hvHat₀_meas hX_meas hX_indep hv₀_indep hXk_law hu
      hg_F).comp measurable_id hh_meas
  refine ⟨hind.integrable_mul hg_int hhT_int, ?_⟩
  have hcomp : ∫ ω, h (T ω) ∂P = ∫ p, h p ∂orthoComponentLaw d θ :=
    hT_law.integral_comp hh_meas.aestronglyMeasurable
  have hmul := hind.integral_fun_mul_eq_mul_integral hg_int.aestronglyMeasurable
    hhT_int.aestronglyMeasurable
  rw [hcomp, hh_zero, mul_zero] at hmul
  exact hmul

/-- Bounded-past orthogonality for spherical Oja's martingale difference: for every bounded
$\mathcal{F}_k$-measurable random variable $Z$, $\mathbb{E}[Z M_k^{\mathrm{sph}}] = 0$. -/
theorem integral_mul_sphericalOjaMartingaleDiff_eq_zero
    {Z : Ω → ℝ} (hZ_F : Measurable[streamingFiltration vHat₀ X hvHat₀_meas hX_meas k] Z)
    (hZ_bdd : ∃ M : ℝ, ∀ ω, |Z ω| ≤ M) :
    ∫ ω, Z ω * sphericalOjaMartingaleDiff hd θ δ v₀
      (sphericalOjaIterate δ (vHat₀ ω) (fun m ↦ X m ω) k) (X k ω) ∂P = 0 := by
  have _ := isProbabilityMeasure_chiSq_sub_two hd
  obtain ⟨Mz, hMz⟩ := hZ_bdd
  have hMz_nn : 0 ≤ Mz := by
    obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
    exact le_trans (abs_nonneg (Z ω₀)) (hMz ω₀)
  set ℱ := streamingFiltration vHat₀ X hvHat₀_meas hX_meas
  set uVec := fun ω ↦ sphericalOjaIterate δ (vHat₀ ω) (fun m ↦ X m ω) k
  have hu : Measurable[ℱ k] uVec :=
    measurable_sphericalOjaIterate_streamingFiltration δ vHat₀ X hvHat₀_meas hX_meas k
  set r : Ω → ℝ := fun ω ↦ ⟪(uVec ω : EuclideanSpace ℝ (Fin d)), v₀⟫
  set s : Ω → ℝ := fun ω ↦ Real.sqrt (1 - r ω ^ 2)
  have hr_F : Measurable[ℱ k] r :=
    continuous_inner.measurable.comp
      ((continuous_subtype_val.measurable.comp hu).prodMk measurable_const)
  have hs_F : Measurable[ℱ k] s :=
    Real.continuous_sqrt.measurable.comp (measurable_const.sub (hr_F.pow_const 2))
  have hr_le : ∀ ω, |r ω| ≤ 1 := fun ω ↦ abs_inner_sphere_le_one hv₀ (uVec ω)
  have hs_le : ∀ ω, |s ω| ≤ 1 := fun ω ↦ by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact sqrt_one_sub_sq_le_one (r ω)
  have h1r2_le : ∀ ω, |1 - r ω ^ 2| ≤ 1 := fun ω ↦ by
    have : r ω ^ 2 ≤ 1 := by nlinarith [sq_abs (r ω), abs_nonneg (r ω), hr_le ω]
    rw [abs_of_nonneg (by linarith)]; linarith [sq_nonneg (r ω)]
  have h12r2_le : ∀ ω, |1 - 2 * r ω ^ 2| ≤ 1 := fun ω ↦ by
    have : r ω ^ 2 ≤ 1 := by nlinarith [sq_abs (r ω), abs_nonneg (r ω), hr_le ω]
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (r ω)]
  have hA1 : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 (spikeVar θ)) := by
    simpa only [pow_one] using TauCeti.integrable_pow_gaussianReal 0 (spikeVar θ) 1
  have hA2 := TauCeti.integrable_pow_gaussianReal 0 (spikeVar θ) 2
  have hC1 : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) := by
    simpa only [pow_one] using TauCeti.integrable_pow_gaussianReal 0 1 1
  have hC2 := TauCeti.integrable_pow_gaussianReal 0 1 2
  have hD := integrable_div_chiSq hd
  have hA2v : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 (spikeVar θ) = θ ^ 2 + 1 := by
    simp [TauCeti.Probability.integral_sq_gaussianReal]
  have hC2v : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    simp [TauCeti.Probability.integral_sq_gaussianReal]
  have h1vA : ∫ _ : ℝ, (1 : ℝ) ∂gaussianReal 0 (spikeVar θ) = 1 := by simp
  have h1vC : ∫ _ : ℝ, (1 : ℝ) ∂gaussianReal 0 1 = 1 := by simp
  have h1vD : ∫ _ : ℝ, (1 : ℝ) ∂TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - 2) = 1 := by simp
  have hmul_bdd : ∀ {a : Ω → ℝ} {Ma : ℝ}, 0 ≤ Ma → (∀ ω, |a ω| ≤ Ma) →
      ∃ M, ∀ ω, |Z ω * a ω| ≤ M := fun {a Ma} _ ha ↦
    ⟨Mz * Ma, fun ω ↦ by rw [abs_mul]; exact mul_le_mul (hMz ω) (ha ω) (abs_nonneg _) hMz_nn⟩
  have hmk := fun (a : Ω → ℝ) {Ma : ℝ} (hMa : 0 ≤ Ma) (haF : Measurable[ℱ k] a)
      (ha : ∀ ω, |a ω| ≤ Ma) {f₁ f₂ f₃ : ℝ → ℝ} (hf₁m : Measurable f₁) (hf₂m : Measurable f₂)
      (hf₃m : Measurable f₃) (hf₁ : Integrable f₁ (gaussianReal 0 (spikeVar θ)))
      (hf₂ : Integrable f₂ (gaussianReal 0 1))
      (hf₃ : Integrable f₃ (TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - 2))) (c : ℝ) hval ↦
    integral_mul_triple_sub_eq_zero hd θ δ hv₀ hvHat₀_meas hX_meas hX_indep hv₀_indep hXk_law
      (g := fun ω ↦ Z ω * a ω) (hZ_F.mul haF) (hmul_bdd hMa ha) hf₁m hf₂m hf₃m hf₁ hf₂ hf₃ c hval
  have hrr_le : ∀ ω, |δ * r ω * (1 - r ω ^ 2)| ≤ |δ| := fun ω ↦ by
    rw [abs_mul, abs_mul]
    calc |δ| * |r ω| * |1 - r ω ^ 2| ≤ |δ| * 1 * 1 := by
          gcongr
          · exact hr_le ω
          · exact h1r2_le ω
      _ = |δ| := by ring
  have hss_le : ∀ ω, |δ * s ω * (1 - 2 * r ω ^ 2)| ≤ |δ| := fun ω ↦ by
    rw [abs_mul, abs_mul]
    calc |δ| * |s ω| * |1 - 2 * r ω ^ 2| ≤ |δ| * 1 * 1 := by
          gcongr
          · exact hs_le ω
          · exact h12r2_le ω
      _ = |δ| := by ring
  have hr3_le : ∀ ω, |-(δ ^ 2 / 2 * r ω ^ 3)| ≤ δ ^ 2 / 2 := fun ω ↦ by
    rw [abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ δ ^ 2 / 2), abs_pow]
    have h3 : |r ω| ^ 3 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hr_le ω) 3
    linarith [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ δ ^ 2 / 2)]
  have hr2s_le : ∀ ω, |-(δ ^ 2 * r ω ^ 2 * s ω)| ≤ δ ^ 2 := fun ω ↦ by
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg δ), abs_pow]
    have h2 : |r ω| ^ 2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hr_le ω) 2
    calc δ ^ 2 * |r ω| ^ 2 * |s ω| ≤ δ ^ 2 * 1 * 1 := by gcongr; exact hs_le ω
      _ = δ ^ 2 := by ring
  have hr1r_le : ∀ ω, |-(δ ^ 2 / 2 * r ω * (1 - r ω ^ 2))| ≤ δ ^ 2 / 2 := fun ω ↦ by
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ δ ^ 2 / 2)]
    calc δ ^ 2 / 2 * |r ω| * |1 - r ω ^ 2| ≤ δ ^ 2 / 2 * 1 * 1 := by
          gcongr
          · exact hr_le ω
          · exact h1r2_le ω
      _ = δ ^ 2 / 2 := by ring
  have ht1 := hmk (fun ω ↦ δ * r ω * (1 - r ω ^ 2)) (abs_nonneg δ)
    ((hr_F.const_mul δ).mul (measurable_const.sub (hr_F.pow_const 2)))
    hrr_le (by fun_prop) measurable_const measurable_const hA2 (integrable_const 1)
    (integrable_const 1) (θ ^ 2 + 1) (by rw [hA2v, h1vC, h1vD]; ring)
  have ht2 := hmk (fun ω ↦ δ * s ω * (1 - 2 * r ω ^ 2)) (abs_nonneg δ)
    ((hs_F.const_mul δ).mul (measurable_const.sub ((hr_F.pow_const 2).const_mul 2))) hss_le
    (by fun_prop : Measurable fun x : ℝ ↦ x) (by fun_prop : Measurable fun x : ℝ ↦ x)
    measurable_const hA1 hC1 (integrable_const 1) 0 (by rw [integral_id_gaussianReal, zero_mul])
  have ht3 := hmk (fun ω ↦ -(δ * r ω * (1 - r ω ^ 2))) (abs_nonneg δ)
    ((hr_F.const_mul δ).mul (measurable_const.sub (hr_F.pow_const 2))).neg
    (fun ω ↦ by rw [abs_neg]; exact hrr_le ω) measurable_const (by fun_prop) measurable_const
    (integrable_const 1) hC2 (integrable_const 1) 1 (by rw [h1vA, hC2v, h1vD]; ring)
  have ht4 := hmk (fun ω ↦ -(δ ^ 2 / 2 * r ω ^ 3)) (by positivity)
    ((hr_F.pow_const 3).const_mul (δ ^ 2 / 2)).neg hr3_le (by fun_prop) measurable_const
    (by fun_prop) hA2 (integrable_const 1) hD ((((d : ℝ) - 2) / (d : ℝ)) * (θ ^ 2 + 1))
    (by rw [hA2v, h1vC, integral_div_chiSq hd]; ring)
  have ht5 := hmk (fun ω ↦ -(δ ^ 2 * r ω ^ 2 * s ω)) (sq_nonneg δ)
    (((hr_F.pow_const 2).const_mul (δ ^ 2)).mul hs_F).neg hr2s_le
    (by fun_prop : Measurable fun x : ℝ ↦ x) (by fun_prop : Measurable fun x : ℝ ↦ x) (by fun_prop)
    hA1 hC1 hD 0 (by rw [integral_id_gaussianReal, zero_mul])
  have ht6 := hmk (fun ω ↦ -(δ ^ 2 / 2 * r ω * (1 - r ω ^ 2))) (by positivity)
    (((hr_F.const_mul (δ ^ 2 / 2)).mul (measurable_const.sub (hr_F.pow_const 2)))).neg hr1r_le
    measurable_const (by fun_prop) (by fun_prop) (integrable_const 1) hC2 hD
    (((d : ℝ) - 2) / (d : ℝ)) (by rw [h1vA, hC2v, integral_div_chiSq hd]; ring)
  set A : Ω → ℝ := fun ω ↦ ⟪X k ω, v₀⟫
  set Cfun : Ω → ℝ := fun ω ↦ ⟪X k ω, orthoUnitVec hd v₀ (uVec ω)⟫
  set Dz : Ω → ℝ := fun ω ↦ ‖projOrtho v₀ (orthoUnitVec hd v₀ (uVec ω)) (X k ω)‖ ^ 2 / (d : ℝ)
  have hrew : (fun ω ↦ Z ω * sphericalOjaMartingaleDiff hd θ δ v₀ (uVec ω) (X k ω)) = fun ω ↦
      Z ω * (δ * r ω * (1 - r ω ^ 2)) * (A ω ^ 2 * (1 * 1) - (θ ^ 2 + 1)) +
      Z ω * (δ * s ω * (1 - 2 * r ω ^ 2)) * (A ω * (Cfun ω * 1) - 0) +
      Z ω * (-(δ * r ω * (1 - r ω ^ 2))) * (1 * (Cfun ω ^ 2 * 1) - 1) +
      Z ω * (-(δ ^ 2 / 2 * r ω ^ 3)) *
        (A ω ^ 2 * (1 * Dz ω) - (((d : ℝ) - 2) / (d : ℝ)) * (θ ^ 2 + 1)) +
      Z ω * (-(δ ^ 2 * r ω ^ 2 * s ω)) * (A ω * (Cfun ω * Dz ω) - 0) +
      Z ω * (-(δ ^ 2 / 2 * r ω * (1 - r ω ^ 2))) *
        (1 * (Cfun ω ^ 2 * Dz ω) - ((d : ℝ) - 2) / (d : ℝ)) :=
    funext fun ω ↦ by
      have hs_sq : s ω ^ 2 = 1 - r ω ^ 2 :=
        Real.sq_sqrt (by nlinarith [sq_abs (r ω), abs_nonneg (r ω), hr_le ω])
      rw [sphericalOjaMartingaleDiff_def,
        martingale_decomp_real hs_sq (inner_sphere_decomp hd hv₀ (uVec ω) (X k ω))]
      dsimp only [r, s, A, Cfun, Dz]; ring
  rw [hrew]
  exact integral_sum_six_eq_zero ht1 ht2 ht3 ht4 ht5 ht6

/-- Bounded-past orthogonality for the martingale difference error
$S_k^{\mathrm{sph}} = M_k^{\mathrm{sph}} - \tilde M_k^{\mathrm{sph}}$: for every bounded
$\mathcal{F}_k$-measurable random variable $Z$,
$\mathbb{E}[Z (M_k^{\mathrm{sph}} - \tilde M_k^{\mathrm{sph}})] = 0$. -/
theorem integral_mul_sphericalOjaMartingaleDiff_sub_simple_eq_zero
    {Z : Ω → ℝ} (hZ_F : Measurable[streamingFiltration vHat₀ X hvHat₀_meas hX_meas k] Z)
    (hZ_bdd : ∃ M : ℝ, ∀ ω, |Z ω| ≤ M) :
    ∫ ω, Z ω *
      (sphericalOjaMartingaleDiff hd θ δ v₀
          (sphericalOjaIterate δ (vHat₀ ω) (fun m ↦ X m ω) k) (X k ω) -
        sphericalOjaSimpleMartingaleDiff hd δ v₀
          (sphericalOjaIterate δ (vHat₀ ω) (fun m ↦ X m ω) k) (X k ω)) ∂P = 0 := by
  have _ := isProbabilityMeasure_chiSq_sub_two hd
  obtain ⟨Mz, hMz⟩ := hZ_bdd
  have hM1_int := integrable_sphericalOjaMartingaleDiff hd θ δ hv₀ hvHat₀_meas hX_meas hX_indep
    hv₀_indep hXk_law
  have hZ_meas := hZ_F.mono ((streamingFiltration vHat₀ X hvHat₀_meas hX_meas).le k) le_rfl
  set uVec := fun ω ↦ sphericalOjaIterate δ (vHat₀ ω) (fun m ↦ X m ω) k
  have hZM_int : Integrable (fun ω ↦
      Z ω * sphericalOjaMartingaleDiff hd θ δ v₀ (uVec ω) (X k ω)) P :=
    (hM1_int.norm.const_mul Mz).mono'
      (hZ_meas.aestronglyMeasurable.mul hM1_int.aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hMz ω) (abs_nonneg _))
  have hA1 : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 (spikeVar θ)) := by
    simpa only [pow_one] using TauCeti.integrable_pow_gaussianReal 0 (spikeVar θ) 1
  have hC1 : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) := by
    simpa only [pow_one] using TauCeti.integrable_pow_gaussianReal 0 1 1
  have hsimple := integral_mul_triple_sub_eq_zero hd θ δ hv₀ hvHat₀_meas hX_meas hX_indep hv₀_indep
    hXk_law (hZ_F.mul_const δ)
    ⟨Mz * |δ|, fun ω ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hMz ω) (abs_nonneg δ)⟩
    (by fun_prop : Measurable fun x : ℝ ↦ x) (by fun_prop : Measurable fun x : ℝ ↦ x)
    measurable_const hA1 hC1 (integrable_const 1) 0 (by rw [integral_id_gaussianReal, zero_mul])
  have hZMs_eq : (fun ω ↦ Z ω * sphericalOjaSimpleMartingaleDiff hd δ v₀ (uVec ω) (X k ω)) =
      fun ω ↦ (Z ω * δ) * (⟪X k ω, v₀⟫ * (⟪X k ω, orthoUnitVec hd v₀ (uVec ω)⟫ * 1) - 0) :=
    funext fun ω ↦ by rw [sphericalOjaSimpleMartingaleDiff_def]; ring
  have hsub_eq : (fun ω ↦ Z ω * (sphericalOjaMartingaleDiff hd θ δ v₀ (uVec ω) (X k ω) -
      sphericalOjaSimpleMartingaleDiff hd δ v₀ (uVec ω) (X k ω))) =
      fun ω ↦ Z ω * sphericalOjaMartingaleDiff hd θ δ v₀ (uVec ω) (X k ω) -
        Z ω * sphericalOjaSimpleMartingaleDiff hd δ v₀ (uVec ω) (X k ω) := funext fun ω ↦ by ring
  rw [hsub_eq, integral_sub hZM_int (hZMs_eq ▸ hsimple.1),
    integral_mul_sphericalOjaMartingaleDiff_eq_zero hd θ δ hv₀ hvHat₀_meas hX_meas hX_indep
      hv₀_indep hXk_law hZ_F ⟨Mz, hMz⟩, hZMs_eq, hsimple.2, sub_self]

/-- Martingale difference property $\mathbb{E}[M_k^{\mathrm{sph}} \mid \mathcal{F}_k] = 0$ a.s.
for spherical Oja's algorithm relative to the streaming filtration $\mathcal{F}_k$. -/
theorem condExp_sphericalOjaMartingaleDiff_eq_zero :
    P[fun ω ↦ sphericalOjaMartingaleDiff hd θ δ v₀
        (sphericalOjaIterate δ (vHat₀ ω) (fun m ↦ X m ω) k) (X k ω) |
        streamingFiltration vHat₀ X hvHat₀_meas hX_meas k] =ᵐ[P] 0 := by
  set ℱ := streamingFiltration vHat₀ X hvHat₀_meas hX_meas
  have hM_int := integrable_sphericalOjaMartingaleDiff hd θ δ hv₀ hvHat₀_meas hX_meas hX_indep
    hv₀_indep hXk_law
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le k) hM_int
    (fun _ _ _ ↦ integrableOn_zero) (fun s hs _ ↦ ?_) aestronglyMeasurable_zero
  simp only [Pi.zero_apply, integral_zero]
  symm; rw [← integral_indicator ((ℱ.le k) s hs)]
  have hind_eq : (fun ω ↦ s.indicator (fun ω ↦ sphericalOjaMartingaleDiff hd θ δ v₀
      (sphericalOjaIterate δ (vHat₀ ω) (fun m ↦ X m ω) k) (X k ω)) ω) =
      fun ω ↦ s.indicator (fun _ ↦ (1 : ℝ)) ω * sphericalOjaMartingaleDiff hd θ δ v₀
        (sphericalOjaIterate δ (vHat₀ ω) (fun m ↦ X m ω) k) (X k ω) :=
    funext fun ω ↦ by by_cases hω : ω ∈ s <;> simp [hω]
  rw [hind_eq]
  exact integral_mul_sphericalOjaMartingaleDiff_eq_zero hd θ δ hv₀ hvHat₀_meas hX_meas hX_indep
    hv₀_indep hXk_law ((@measurable_const _ _ _ (ℱ k) (1 : ℝ)).indicator hs)
    ⟨1, fun ω ↦ by by_cases hω : ω ∈ s <;> simp [hω]⟩

end MartingaleStep

/-- Packaged formalization of `lemma:BAGJ_recursion` (with the repaired geometric weight
$c_d^{n - 1 - k}$ in `eqn:BAGJ_rho_recursion_unfolded`): spherical Oja's overlap sequence
satisfies the exact one-step recursion, the repaired unfolded recursion, $\mathcal{F}_{k+1}$
adaptedness, $\mathbb{E}[M_k^{\mathrm{sph}} \mid \mathcal{F}_k] = 0$, and uniformly bounded
moments of all orders for both $M_k^{\mathrm{sph}}$ and $R_k^{\mathrm{sph}}$. -/
theorem lemma_BAGJ_recursion {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (hd : 2 ≤ d) (θ δ : ℝ)
    {v₀ : EuclideanSpace ℝ (Fin d)} (hv₀ : ‖v₀‖ = 1)
    {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hvHat₀_meas : Measurable vHat₀) (hX_meas : ∀ m, Measurable (X m))
    (hX_indep : iIndepFun X P) (hv₀_indep : IndepFun vHat₀ (fun ω m ↦ X m ω) P)
    (hX_law : ∀ k, HasLaw (X k) (multivariateGaussian 0 (spikedCov θ v₀)) P) :
    let ℱ := streamingFiltration vHat₀ X hvHat₀_meas hX_meas
    let c := 1 + alpha θ δ / (d : ℝ)
    let M : ℕ → Ω → ℝ := fun k ω ↦ sphericalOjaMartingaleDiff hd θ δ v₀
      (sphericalOjaIterate δ (vHat₀ ω) (fun m ↦ X m ω) k) (X k ω)
    let R : ℕ → Ω → ℝ := fun k ω ↦ sphericalOjaRemainder hd θ δ v₀
      (sphericalOjaIterate δ (vHat₀ ω) (fun m ↦ X m ω) k) (X k ω)
    (∀ k ω, sphericalOjaOverlap δ v₀ (vHat₀ ω) (fun m ↦ X m ω) (k + 1) =
        c * sphericalOjaOverlap δ v₀ (vHat₀ ω) (fun m ↦ X m ω) k -
          beta θ δ * sphericalOjaOverlap δ v₀ (vHat₀ ω) (fun m ↦ X m ω) k ^ 3 / (d : ℝ) +
          M k ω / (d : ℝ) + R k ω / (d : ℝ) ^ 2) ∧
    (∀ n ω, sphericalOjaOverlap δ v₀ (vHat₀ ω) (fun m ↦ X m ω) n =
        c ^ n * sphericalOjaOverlap δ v₀ (vHat₀ ω) (fun m ↦ X m ω) 0 -
          (beta θ δ / (d : ℝ)) * ∑ k ∈ Finset.range n,
            c ^ (n - 1 - k) * sphericalOjaOverlap δ v₀ (vHat₀ ω) (fun m ↦ X m ω) k ^ 3 +
          (1 / (d : ℝ)) * ∑ k ∈ Finset.range n, c ^ (n - 1 - k) * M k ω +
          (1 / (d : ℝ) ^ 2) * ∑ k ∈ Finset.range n, c ^ (n - 1 - k) * R k ω) ∧
    (∀ k, Measurable[ℱ (k + 1)] (M k) ∧ Measurable[ℱ (k + 1)] (R k)) ∧
    (∀ k, P[M k | ℱ k] =ᵐ[P] 0) ∧
    (∀ j : ℕ, ∃ C > 0, ∀ k : ℕ, Integrable (fun ω ↦ |M k ω| ^ j) P ∧
      Integrable (fun ω ↦ |R k ω| ^ j) P ∧ ∫ ω, |M k ω| ^ j ∂P + ∫ ω, |R k ω| ^ j ∂P ≤ C) := by
  dsimp only
  refine ⟨fun k ω ↦ sphericalOjaOverlap_main_recursion hd θ δ v₀ (vHat₀ ω) (fun m ↦ X m ω) k,
    fun n ω ↦ sphericalOjaOverlap_unfolded_zero hd θ δ v₀ (vHat₀ ω) (fun m ↦ X m ω) n,
    fun k ↦ ⟨measurable_sphericalOjaMartingaleDiff hd θ δ v₀ hvHat₀_meas hX_meas k,
      measurable_sphericalOjaRemainder hd θ δ v₀ hvHat₀_meas hX_meas k⟩,
    fun k ↦ condExp_sphericalOjaMartingaleDiff_eq_zero hd θ δ hv₀ hvHat₀_meas hX_meas hX_indep
      hv₀_indep (hX_law k), fun j ↦ ?_⟩
  obtain ⟨CM, hCM_pos, hCM⟩ := sphericalOjaMartingaleDiff_moment_bound θ δ j
  obtain ⟨CR, hCR_pos, hCR⟩ := sphericalOjaRemainder_moment_bound θ δ j
  refine ⟨CM + CR, by linarith, fun k ↦ ?_⟩
  obtain ⟨hM_int, hM_le⟩ := hCM hd hv₀ hvHat₀_meas hX_meas hX_indep hv₀_indep (hX_law k)
  obtain ⟨hR_int, hR_le⟩ := hCR hd hv₀ hvHat₀_meas hX_meas hX_indep hv₀_indep (hX_law k)
  exact ⟨hM_int, hR_int, by linarith⟩

end Papers.arxiv_2607_23914
