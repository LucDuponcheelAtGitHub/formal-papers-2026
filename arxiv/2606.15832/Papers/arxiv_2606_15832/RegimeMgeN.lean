module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Sokolov, Laurent Condat, Peter
   Richtárik, "SILAGE: Memory-Efficient, Full-Gradient-Free Nonconvex Optimization for Nested
   Finite Sums", arXiv:2606.15832 (v2), https://arxiv.org/abs/2606.15832v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_15832.Auxiliary

/-!
# Convergence and Complexity of SILAGE in the `m ≥ n` Regime

Lyapunov analysis, conditional estimator variance recursions, nonconvex stationarity convergence,
oracle complexity bounds under arbitrary and exact initialization, and Polyak–Łojasiewicz linear
convergence for SILAGE in the `m ≥ n` regime (`arXiv:2606.15832v2`) under standard Lean axioms.

## Main declarations

* Potentials: `lyapunovMgeNVal`, `lyapunovMgeN`, `lyapunovMgeN_zero`, `lyapunovMgeNVal_nonneg`,
  `lyapunovMgeN_nonneg`, `lyapunovMgeNVal_exact_init`, `lyapunovPLMgeNVal`.
* Variance recursions: `silage_mge_n_comp_error`, `silage_mge_n_avg_comp_error`,
  `silage_mge_n_global_error`, `silage_mge_n_avg_comp_error_integral`,
  `silage_mge_n_global_error_integral`.
* Nonconvex & PL convergence: `silage_mge_n_lyapunov_step`, `silage_mge_n_convergence_general`,
  `silage_mge_n_convergence`, `silage_mge_n_pl_general`, `silage_mge_n_pl`.
* Complexity: `stepsizeMgeNMax`, `stepsizeMgeNMax_pos`, `inv_stepsizeMgeNMax_le`,
  `stepsizeMgeNMax_ratio_eq`, `alg1StepGradCost`, `integral_alg1StepGradCost`,
  `integral_alg1StepGradCost_le`, `integral_alg1StepGradCost_balanced_le`,
  `silage_mge_n_complexity_arbitrary_init`, `silage_mge_n_complexity_balanced_coin`,
  `silage_mge_n_complexity_exact_init`.

## Source correspondence

From `arXiv_SILAGE.tex` (`arXiv:2606.15832v2`):
* `\label{lem:silage_variance_bounds}`: `silage_mge_n_comp_error`, `silage_mge_n_avg_comp_error`,
  `silage_mge_n_global_error`, `silage_mge_n_avg_comp_error_integral`,
  `silage_mge_n_global_error_integral`.
* `\label{theo1}`, `\label{eq:80y0f9u0df}`: `lyapunovMgeNVal`, `lyapunovMgeN`,
  `silage_mge_n_lyapunov_step`, `silage_mge_n_convergence_general`, `silage_mge_n_convergence`.
* `\label{cor:silage_mge_n_arbitrary_init}`, `\label{eq:n8fy0dy80fd}`: `stepsizeMgeNMax`,
  `inv_stepsizeMgeNMax_le`, `stepsizeMgeNMax_ratio_eq`, `alg1StepGradCost`,
  `integral_alg1StepGradCost`, `integral_alg1StepGradCost_le`,
  `integral_alg1StepGradCost_balanced_le`, `lyapunovMgeNVal_exact_init`,
  `silage_mge_n_complexity_arbitrary_init`, `silage_mge_n_complexity_balanced_coin`,
  `silage_mge_n_complexity_exact_init`.
* `\label{theo:silage_pl}`, `\label{eq:silage_pl_rate}`: `lyapunovPLMgeNVal`,
  `silage_mge_n_pl_general`, `silage_mge_n_pl`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2606_15832

open Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Nonconvex Lyapunov function and initialization properties -/

/-- Nonconvex Lyapunov potential value `Ψ(x, g)` for SILAGE in the `m ≥ n` regime. -/
def lyapunovMgeNVal {d n m : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (finf γ p : ℝ) (x : EuclideanSpace ℝ (Fin d)) (g : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  avgObj fij x - finf + (γ * (n : ℝ) / (4 * p)) * ‖tableAvg g - gradient (avgObj fij) x‖ ^ 2 +
    (γ / (4 * (n : ℝ) * p)) * ∑ i : Fin n, ‖g i - gradient (groupObj fij i) x‖ ^ 2

theorem lyapunovMgeNVal_def {d n m : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (finf γ p : ℝ) : lyapunovMgeNVal fij finf γ p = fun x g ↦
      avgObj fij x - finf + (γ * (n : ℝ) / (4 * p)) * ‖tableAvg g - gradient (avgObj fij) x‖ ^ 2 +
        (γ / (4 * (n : ℝ) * p)) * ∑ i : Fin n, ‖g i - gradient (groupObj fij i) x‖ ^ 2 := by rfl

@[simp] theorem lyapunovMgeNVal_apply {d n m : ℕ}
    (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (finf γ p : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (g : Fin n → EuclideanSpace ℝ (Fin d)) :
    lyapunovMgeNVal fij finf γ p x g =
      avgObj fij x - finf + (γ * (n : ℝ) / (4 * p)) * ‖tableAvg g - gradient (avgObj fij) x‖ ^ 2 +
        (γ / (4 * (n : ℝ) * p)) * ∑ i : Fin n, ‖g i - gradient (groupObj fij i) x‖ ^ 2 := by rfl

/-- Trajectory Lyapunov sequence `Ψ^t` evaluated along `alg1Run` in the `m ≥ n` regime. -/
def lyapunovMgeN {d n m : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (finf γ p : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Alg1StepDraw n m) (t : ℕ) : ℝ :=
  lyapunovMgeNVal fij finf γ p (alg1IterX fij γ x₀ g₀ ξ t) (alg1IterTable fij γ x₀ g₀ ξ t)

theorem lyapunovMgeN_def {d n m : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (finf γ p : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    lyapunovMgeN fij finf γ p x₀ g₀ = fun ξ t ↦ lyapunovMgeNVal fij finf γ p
      (alg1IterX fij γ x₀ g₀ ξ t) (alg1IterTable fij γ x₀ g₀ ξ t) := by rfl

@[simp]
theorem lyapunovMgeN_apply {d n m : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (finf γ p : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Alg1StepDraw n m) (t : ℕ) :
    lyapunovMgeN fij finf γ p x₀ g₀ ξ t = lyapunovMgeNVal fij finf γ p
      (alg1IterX fij γ x₀ g₀ ξ t) (alg1IterTable fij γ x₀ g₀ ξ t) := by rfl

/-- Initial value `Ψ^0` of `lyapunovMgeN` equals `lyapunovMgeNVal fij finf γ p x₀ g₀`. -/
theorem lyapunovMgeN_zero {d n m : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (finf γ p : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Alg1StepDraw n m) :
    lyapunovMgeN fij finf γ p x₀ g₀ ξ 0 = lyapunovMgeNVal fij finf γ p x₀ g₀ := by
  rw [lyapunovMgeN_apply, alg1IterX_zero, alg1IterTable_zero]

/-- Nonnegativity of `lyapunovMgeNVal` under `IsLowerBounded fij finf`, `0 ≤ γ`, and `0 ≤ p`. -/
theorem lyapunovMgeNVal_nonneg {d n m : ℕ} {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {finf γ p : ℝ} (hlow : IsLowerBounded fij finf) (hγ : 0 ≤ γ) (hp : 0 ≤ p)
    (x : EuclideanSpace ℝ (Fin d)) (g : Fin n → EuclideanSpace ℝ (Fin d)) :
    0 ≤ lyapunovMgeNVal fij finf γ p x g := by
  rw [lyapunovMgeNVal_apply]
  refine add_nonneg (add_nonneg (sub_nonneg.mpr (isLowerBounded_iff.mp hlow x)) ?_) ?_ <;>
    positivity

/-- Nonnegativity of `lyapunovMgeN` at every iteration `t`. -/
theorem lyapunovMgeN_nonneg {d n m : ℕ} {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {finf γ p : ℝ} (hlow : IsLowerBounded fij finf) (hγ : 0 ≤ γ) (hp : 0 ≤ p)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Alg1StepDraw n m) (t : ℕ) : 0 ≤ lyapunovMgeN fij finf γ p x₀ g₀ ξ t := by
  rw [lyapunovMgeN_apply]; exact lyapunovMgeNVal_nonneg hlow hγ hp _ _

/-- Exact group-gradient initialization `g₀ = fun i ↦ ∇f_i(x₀)` collapses `lyapunovMgeNVal` to
`avgObj fij x₀ - finf`. -/
theorem lyapunovMgeNVal_exact_init {d n m : ℕ}
    {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff : ∀ i j, Differentiable ℝ (fij i j)) (finf γ p : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    {g₀ : Fin n → EuclideanSpace ℝ (Fin d)} (hg₀ : g₀ = fun i ↦ gradient (groupObj fij i) x₀) :
    tableAvg g₀ = gradient (avgObj fij) x₀ ∧
      lyapunovMgeNVal fij finf γ p x₀ g₀ = avgObj fij x₀ - finf := by
  have havg : tableAvg g₀ = gradient (avgObj fij) x₀ := by
    rw [hg₀, tableAvg_apply, gradient_avgObj hdiff x₀]
  exact ⟨havg, by rw [lyapunovMgeNVal_apply, havg, sub_self, hg₀]; simp⟩

/-! ### Conditional and unconditional estimator variance bounds -/

private lemma sum_alg1StepPMF_eq {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (F : Alg1StepDraw n m → ℝ) :
    ∑ s : Alg1StepDraw n m, (alg1StepPMF hn hm hp0 hp1 s).toReal * F s =
      p * ((n : ℝ)⁻¹ * ∑ iAnc : Fin n, ((m : ℝ) ^ n)⁻¹ * ∑ j : Fin n → Fin m, F (true, iAnc, j)) +
      (1 - p) * ((n : ℝ)⁻¹ * ∑ iAnc : Fin n,
        ((m : ℝ) ^ n)⁻¹ * ∑ j : Fin n → Fin m, F (false, iAnc, j)) := by
  simp_rw [toReal_alg1StepPMF_apply hn hm hp0 hp1]; rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, Fintype.sum_prod_type]
  congr 1 <;> simp_rw [mul_assoc, ← Finset.mul_sum]

private lemma sum_comp_grad_diff_zero {d n m : ℕ} (hm : 0 < m) {fij : Fin n → Fin m → E d → ℝ}
    (hdiff : ∀ i j, Differentiable ℝ (fij i j)) (x xNext : E d) (i : Fin n) :
    ∑ u : Fin m, (gradient (fij i u) xNext - gradient (groupObj fij i) xNext -
        gradient (fij i u) x + gradient (groupObj fij i) x) = 0 := by
  simp only [sum_add_distrib, sum_sub_distrib, sum_gradient_comp hm hdiff i xNext,
    sum_gradient_comp hm hdiff i x, sum_const, card_univ, Fintype.card_fin]
  simp_rw [← Nat.cast_smul_eq_nsmul ℝ]; abel

private lemma sum_ite_ne_const {n : ℕ} (i : Fin n) (c : ℝ) :
    ∑ k : Fin n, (if i = k then (0 : ℝ) else c) = ((n : ℝ) - 1) * c := by
  have h : ∀ k : Fin n, (if i = k then (0 : ℝ) else c) = c - if i = k then c else 0 := fun k ↦ by
    split_ifs <;> ring
  simp_rw [h]; rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp; ring

private lemma step_comp_error_eq {d n m : ℕ} (hn : 0 < n) (hm : 0 < m) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) {fij : Fin n → Fin m → E d → ℝ} (hdiff : ∀ i j, Differentiable ℝ (fij i j))
    (x xNext : E d) (g : Fin n → E d) (i : Fin n) :
    ∑ s : Alg1StepDraw n m, (alg1StepPMF hn hm hp0 hp1 s).toReal *
        ‖alg1NextTable fij x xNext g s i - gradient (groupObj fij i) xNext‖ ^ 2 =
      (1 - p / (n : ℝ)) * ‖g i - gradient (groupObj fij i) x‖ ^ 2 +
      (1 - p / (n : ℝ)) * ((m : ℝ)⁻¹ * ∑ j : Fin m,
        ‖gradient (fij i j) xNext - gradient (groupObj fij i) xNext -
          gradient (fij i j) x + gradient (groupObj fij i) x‖ ^ 2) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  let e := g i - gradient (groupObj fij i) x
  let ξ := fun u : Fin m ↦ gradient (fij i u) xNext - gradient (groupObj fij i) xNext -
    gradient (fij i u) x + gradient (groupObj fij i) x
  have hrec : ∀ u, g i + (gradient (fij i u) xNext - gradient (fij i u) x) -
      gradient (groupObj fij i) xNext = e + ξ u := fun u ↦ by simp only [e, ξ]; abel
  have hcoord : ((m : ℝ) ^ n)⁻¹ * ∑ j : Fin n → Fin m, ‖e + ξ (j i)‖ ^ 2 =
      ‖e‖ ^ 2 + (m : ℝ)⁻¹ * ∑ u : Fin m, ‖ξ u‖ ^ 2 := by
    have h1 := avg_fun_fin_coord hm i (fun u ↦ ‖e + ξ u‖ ^ 2); simp only [smul_eq_mul] at h1
    rw [h1]; simp_rw [norm_add_sq_real e]
    rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_sum, ← inner_sum, sum_comp_grad_diff_zero hm hdiff x xNext i, inner_zero_right,
      mul_zero, add_zero, mul_add, inv_mul_cancel_left₀ hm0]
  let err := fun s : Alg1StepDraw n m ↦
    alg1NextTable fij x xNext g s i - gradient (groupObj fij i) xNext
  change ∑ s, (alg1StepPMF hn hm hp0 hp1 s).toReal * ‖err s‖ ^ 2 = _
  rw [sum_alg1StepPMF_eq hn hm hp0 hp1]
  have htrue : ∑ iAnc : Fin n, ((m : ℝ) ^ n)⁻¹ * ∑ j : Fin n → Fin m, ‖err (true, iAnc, j)‖ ^ 2 =
      ((n : ℝ) - 1) * (‖e‖ ^ 2 + (m : ℝ)⁻¹ * ∑ u : Fin m, ‖ξ u‖ ^ 2) := by
    have hinter : ∀ iAnc : Fin n, ((m : ℝ) ^ n)⁻¹ * ∑ j : Fin n → Fin m,
        ‖err (true, iAnc, j)‖ ^ 2 =
          if i = iAnc then 0 else ‖e‖ ^ 2 + (m : ℝ)⁻¹ * ∑ u : Fin m, ‖ξ u‖ ^ 2 := fun iAnc ↦ by
      by_cases hi : i = iAnc
      · simp [err, alg1NextTable_apply, hi]
      · simp only [err, alg1NextTable_apply, true_and, hi, ↓reduceIte, hrec, hcoord]
    rw [sum_congr rfl fun iAnc _ ↦ hinter iAnc, sum_ite_ne_const i]
  have hfalse : ∑ iAnc : Fin n, ((m : ℝ) ^ n)⁻¹ * ∑ j : Fin n → Fin m,
        ‖err (false, iAnc, j)‖ ^ 2 =
      (n : ℝ) * (‖e‖ ^ 2 + (m : ℝ)⁻¹ * ∑ u : Fin m, ‖ξ u‖ ^ 2) := by
    simp only [err, alg1NextTable_apply, Bool.false_eq_true, false_and, ↓reduceIte, hrec, hcoord,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [htrue, hfalse]; dsimp only [e, ξ]; field_simp [hn0]; ring

private lemma sum_norm_avg_sub_inv_smul_sq {d n : ℕ} (hn : 0 < n) (e : Fin n → E d) :
    ∑ k : Fin n, ‖((n : ℝ)⁻¹ • ∑ i : Fin n, e i) - (n : ℝ)⁻¹ • e k‖ ^ 2 =
      ((n : ℝ) - 2) * ‖(n : ℝ)⁻¹ • ∑ i : Fin n, e i‖ ^ 2 +
        ((n : ℝ) ^ 2)⁻¹ * ∑ k : Fin n, ‖e k‖ ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let ebar : E d := (n : ℝ)⁻¹ • ∑ i : Fin n, e i
  have hsum_e : ∑ k : Fin n, e k = (n : ℝ) • ebar := by
    simp only [ebar, smul_smul, mul_inv_cancel₀ hn0, one_smul]
  have hexp : ∀ k : Fin n, ‖ebar - (n : ℝ)⁻¹ • e k‖ ^ 2 =
      ‖ebar‖ ^ 2 - 2 * (n : ℝ)⁻¹ * ⟪ebar, e k⟫_ℝ + ((n : ℝ) ^ 2)⁻¹ * ‖e k‖ ^ 2 := fun k ↦ by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul (n : ℝ)⁻¹ (e k),
      Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)), mul_pow, inv_pow]; ring
  change ∑ k : Fin n, ‖ebar - (n : ℝ)⁻¹ • e k‖ ^ 2 =
    ((n : ℝ) - 2) * ‖ebar‖ ^ 2 + ((n : ℝ) ^ 2)⁻¹ * ∑ k : Fin n, ‖e k‖ ^ 2
  simp_rw [hexp]; rw [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum, ← inner_sum, hsum_e, real_inner_smul_right,
    real_inner_self_eq_norm_sq, ← mul_sum]; field_simp [hn0]

private lemma step_global_error_eq {d n m : ℕ} (hn : 0 < n) (hm : 0 < m) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) {fij : Fin n → Fin m → E d → ℝ} (hdiff : ∀ i j, Differentiable ℝ (fij i j))
    (x xNext : E d) (g : Fin n → E d) :
    ∑ s : Alg1StepDraw n m, (alg1StepPMF hn hm hp0 hp1 s).toReal *
        ‖tableAvg (alg1NextTable fij x xNext g s) - gradient (avgObj fij) xNext‖ ^ 2 =
      (1 - 2 * p / (n : ℝ)) * ‖tableAvg g - gradient (avgObj fij) x‖ ^ 2 +
      (p / (n : ℝ) ^ 3) * (∑ i : Fin n, ‖g i - gradient (groupObj fij i) x‖ ^ 2) +
      (((n : ℝ) - p) / (n : ℝ) ^ 2) * (((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ u : Fin m,
        ‖gradient (fij i u) xNext - gradient (groupObj fij i) xNext -
          gradient (fij i u) x + gradient (groupObj fij i) x‖ ^ 2) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let e : Fin n → E d := fun i ↦ g i - gradient (groupObj fij i) x
  let ebar : E d := tableAvg g - gradient (avgObj fij) x
  let ξ : Fin n → Fin m → E d := fun i u ↦ gradient (fij i u) xNext -
    gradient (groupObj fij i) xNext - gradient (fij i u) x + gradient (groupObj fij i) x
  let err : Alg1StepDraw n m → E d := fun s ↦
    tableAvg (alg1NextTable fij x xNext g s) - gradient (avgObj fij) xNext
  have hebar : (n : ℝ)⁻¹ • ∑ i : Fin n, e i = ebar := by
    simp only [e, ebar, sum_sub_distrib, smul_sub, tableAvg_apply, gradient_avgObj hdiff x]
  have hzero_ξ : ∀ i : Fin n, ∑ u : Fin m, (n : ℝ)⁻¹ • ξ i u = 0 := fun i ↦ by
    rw [← smul_sum, sum_comp_grad_diff_zero hm hdiff x xNext i, smul_zero]
  have hnorm_ξ : ∀ i u, ‖(n : ℝ)⁻¹ • ξ i u‖ ^ 2 = ((n : ℝ) ^ 2)⁻¹ * ‖ξ i u‖ ^ 2 := fun i u ↦ by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)), mul_pow, inv_pow]
  have hfalse_vec : ∀ iAnc j, err (false, iAnc, j) =
      ebar + ∑ i : Fin n, (n : ℝ)⁻¹ • ξ i (j i) := fun iAnc j ↦ by
    dsimp only [err]
    rw [tableAvg_apply, gradient_avgObj hdiff xNext, ← smul_sub, ← sum_sub_distrib]
    have hterm : ∀ i, alg1NextTable fij x xNext g (false, iAnc, j) i -
        gradient (groupObj fij i) xNext = e i + ξ i (j i) := fun i ↦ by
      simp only [alg1NextTable_apply, Bool.false_eq_true, false_and, ↓reduceIte, e, ξ]; abel
    simp_rw [hterm, sum_add_distrib, smul_add, hebar, smul_sum]
  have hfalse_avg : ∑ iAnc : Fin n, ((m : ℝ) ^ n)⁻¹ * ∑ j : Fin n → Fin m,
      ‖err (false, iAnc, j)‖ ^ 2 = (n : ℝ) * (‖ebar‖ ^ 2 +
        ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, (m : ℝ)⁻¹ * ∑ u : Fin m, ‖ξ i u‖ ^ 2) := by
    simp_rw [hfalse_vec,
      avg_fun_fin_centered_sum_norm_sq hm ebar (fun i u ↦ (n : ℝ)⁻¹ • ξ i u) hzero_ξ, hnorm_ξ]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; congr 2; simp_rw [mul_sum]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun u _ ↦ by ring
  have htrue_vec : ∀ iAnc j, err (true, iAnc, j) = (ebar - (n : ℝ)⁻¹ • e iAnc) +
      ∑ i : Fin n, (if i = iAnc then 0 else (n : ℝ)⁻¹ • ξ i (j i)) := fun iAnc j ↦ by
    dsimp only [err]
    rw [tableAvg_apply, gradient_avgObj hdiff xNext, ← smul_sub, ← sum_sub_distrib]
    have hterm : ∀ i, alg1NextTable fij x xNext g (true, iAnc, j) i -
        gradient (groupObj fij i) xNext =
          (e i - if i = iAnc then e i else 0) + (if i = iAnc then 0 else ξ i (j i)) := fun i ↦ by
      by_cases hi : i = iAnc
      · simp [alg1NextTable_apply, hi]
      · simp only [alg1NextTable_apply, true_and, hi, ↓reduceIte, e, ξ]; abel
    simp_rw [hterm]; rw [sum_add_distrib, smul_add]; congr 1
    · rw [sum_sub_distrib, smul_sub, hebar]; simp
    · rw [smul_sum]; exact sum_congr rfl fun i _ ↦ by by_cases hi : i = iAnc <;> simp [hi]
  have htrue_j : ∀ iAnc : Fin n,
      ((m : ℝ) ^ n)⁻¹ * ∑ j : Fin n → Fin m, ‖err (true, iAnc, j)‖ ^ 2 =
        ‖ebar - (n : ℝ)⁻¹ • e iAnc‖ ^ 2 + ∑ i : Fin n,
          (if i = iAnc then 0 else ((n : ℝ) ^ 2)⁻¹ * ((m : ℝ)⁻¹ * ∑ u : Fin m, ‖ξ i u‖ ^ 2)) :=
    fun iAnc ↦ by
      simp_rw [htrue_vec iAnc]
      have hzero_anc : ∀ i : Fin n,
          ∑ u : Fin m, (if i = iAnc then 0 else (n : ℝ)⁻¹ • ξ i u) = 0 := fun i ↦ by
        by_cases hi : i = iAnc <;> simp [hi, hzero_ξ i]
      rw [avg_fun_fin_centered_sum_norm_sq hm (ebar - (n : ℝ)⁻¹ • e iAnc) _ hzero_anc]; congr 1
      refine sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i = iAnc
      · simp [hi]
      · simp only [hi, ↓reduceIte, hnorm_ξ, ← mul_sum]; ring
  have htrue_sum : ∑ iAnc : Fin n, ((m : ℝ) ^ n)⁻¹ * ∑ j : Fin n → Fin m,
        ‖err (true, iAnc, j)‖ ^ 2 =
      (((n : ℝ) - 2) * ‖ebar‖ ^ 2 + ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ‖e i‖ ^ 2) + ((n : ℝ) - 1) *
        (((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, (m : ℝ)⁻¹ * ∑ u : Fin m, ‖ξ i u‖ ^ 2) := by
    simp_rw [htrue_j]; rw [sum_add_distrib, ← hebar, sum_norm_avg_sub_inv_smul_sq hn e]
    congr 1; rw [sum_comm]; simp_rw [sum_ite_ne_const, ← mul_sum]
  change ∑ s, (alg1StepPMF hn hm hp0 hp1 s).toReal * ‖err s‖ ^ 2 = _
  rw [sum_alg1StepPMF_eq hn hm hp0 hp1, htrue_sum, hfalse_avg]
  dsimp only [ebar, e, ξ]; simp_rw [← mul_sum, mul_inv_rev]; field_simp [hn0]; ring

private lemma condExp_step_eq {d n m : ℕ} (hn : 0 < n) (hm : 0 < m) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (fij : Fin n → Fin m → E d → ℝ) (γ : ℝ) (x₀ : E d) (g₀ : Fin n → E d) (t : ℕ)
    (Ψ : E d → (Fin n → E d) → ℝ) :
    (alg1TrajMeasure hn hm hp0 hp1)[fun ξ ↦
        Ψ (alg1IterX fij γ x₀ g₀ ξ (t + 1)) (alg1IterTable fij γ x₀ g₀ ξ (t + 1)) |
        alg1Filtration fij γ x₀ g₀ t] =ᵐ[alg1TrajMeasure hn hm hp0 hp1] fun ξ ↦
      ∑ s : Alg1StepDraw n m, (alg1StepPMF hn hm hp0 hp1 s).toReal *
        Ψ (alg1IterX fij γ x₀ g₀ ξ (t + 1)) (alg1NextTable fij (alg1IterX fij γ x₀ g₀ ξ t)
          (alg1IterX fij γ x₀ g₀ ξ (t + 1)) (alg1IterTable fij γ x₀ g₀ ξ t) s) := by
  let Φ := fun x g s ↦ Ψ (x - γ • tableAvg g) (alg1NextTable fij x (x - γ • tableAvg g) g s)
  have hfun : (fun ξ ↦
        Ψ (alg1IterX fij γ x₀ g₀ ξ (t + 1)) (alg1IterTable fij γ x₀ g₀ ξ (t + 1))) =
      fun ξ ↦ Φ (alg1IterX fij γ x₀ g₀ ξ t) (alg1IterTable fij γ x₀ g₀ ξ t) (ξ t) := by
    ext ξ; simp only [Φ, alg1IterTable_succ, alg1IterX_succ, alg1IterEst_eq_tableAvg]
  rw [hfun]; filter_upwards [condExp_alg1Step hn hm hp0 hp1 fij γ x₀ g₀ Φ t] with ξ hξ
  simpa only [Φ, smul_eq_mul, ← alg1IterEst_eq_tableAvg, ← alg1IterX_succ] using hξ

/-- Component-wise conditional error identity for SILAGE in the `m ≥ n` regime. -/
theorem silage_mge_n_comp_error {d n m : ℕ} (hn : 0 < n) (hm : 0 < m) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff : ∀ i j, Differentiable ℝ (fij i j)) (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (g₀ : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) (t : ℕ) :
    (alg1TrajMeasure hn hm hp0 hp1)[fun ξ ↦ ‖alg1IterTable fij γ x₀ g₀ ξ (t + 1) i -
        gradient (groupObj fij i) (alg1IterX fij γ x₀ g₀ ξ (t + 1))‖ ^ 2 |
        alg1Filtration fij γ x₀ g₀ t] =ᵐ[alg1TrajMeasure hn hm hp0 hp1] fun ξ ↦
      (1 - p / (n : ℝ)) * ‖alg1IterTable fij γ x₀ g₀ ξ t i -
        gradient (groupObj fij i) (alg1IterX fij γ x₀ g₀ ξ t)‖ ^ 2 +
      (1 - p / (n : ℝ)) * ((m : ℝ)⁻¹ * ∑ j : Fin m,
        ‖gradient (fij i j) (alg1IterX fij γ x₀ g₀ ξ (t + 1)) -
          gradient (groupObj fij i) (alg1IterX fij γ x₀ g₀ ξ (t + 1)) -
          gradient (fij i j) (alg1IterX fij γ x₀ g₀ ξ t) +
          gradient (groupObj fij i) (alg1IterX fij γ x₀ g₀ ξ t)‖ ^ 2) := by
  filter_upwards [condExp_step_eq hn hm hp0 hp1 fij γ x₀ g₀ t
    (fun xNext gNext ↦ ‖gNext i - gradient (groupObj fij i) xNext‖ ^ 2)] with ξ hξ
  exact hξ.trans (step_comp_error_eq hn hm hp0 hp1 hdiff _ _ _ i)

/-- Average component conditional error bound for SILAGE (`m ≥ n` regime) under within-group
`δ₂`-similarity. -/
theorem silage_mge_n_avg_comp_error {d n m : ℕ} (hn : 0 < n) (hm : 0 < m) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff : ∀ i j, Differentiable ℝ (fij i j)) {δ₂ : ℝ} (hδ₂ : IsWithinGroupSimilar fij δ₂)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    (alg1TrajMeasure hn hm hp0 hp1)[fun ξ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
        ‖alg1IterTable fij γ x₀ g₀ ξ (t + 1) i -
          gradient (groupObj fij i) (alg1IterX fij γ x₀ g₀ ξ (t + 1))‖ ^ 2 |
        alg1Filtration fij γ x₀ g₀ t] ≤ᵐ[alg1TrajMeasure hn hm hp0 hp1] fun ξ ↦
      (1 - p / (n : ℝ)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖alg1IterTable fij γ x₀ g₀ ξ t i -
          gradient (groupObj fij i) (alg1IterX fij γ x₀ g₀ ξ t)‖ ^ 2) +
      (1 - p / (n : ℝ)) * δ₂ ^ 2 *
        ‖alg1IterX fij γ x₀ g₀ ξ (t + 1) - alg1IterX fij γ x₀ g₀ ξ t‖ ^ 2 := by
  filter_upwards [condExp_step_eq hn hm hp0 hp1 fij γ x₀ g₀ t (fun xNext gNext ↦
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gNext i - gradient (groupObj fij i) xNext‖ ^ 2)] with ξ hξ
  rw [hξ]; set x := alg1IterX fij γ x₀ g₀ ξ t; set xNext := alg1IterX fij γ x₀ g₀ ξ (t + 1)
  set g := alg1IterTable fij γ x₀ g₀ ξ t
  have hswap : ∑ s : Alg1StepDraw n m, (alg1StepPMF hn hm hp0 hp1 s).toReal * ((n : ℝ)⁻¹ *
        ∑ i : Fin n, ‖alg1NextTable fij x xNext g s i - gradient (groupObj fij i) xNext‖ ^ 2) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ s : Alg1StepDraw n m, (alg1StepPMF hn hm hp0 hp1 s).toReal *
        ‖alg1NextTable fij x xNext g s i - gradient (groupObj fij i) xNext‖ ^ 2 := by
    simp_rw [← mul_assoc, mul_sum]; rw [sum_comm]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun s _ ↦ by ring
  rw [hswap]; simp_rw [step_comp_error_eq hn hm hp0 hp1 hdiff x xNext g]
  rw [sum_add_distrib, mul_add]
  have h1 : (n : ℝ)⁻¹ * ∑ i : Fin n, (1 - p / (n : ℝ)) * ‖g i - gradient (groupObj fij i) x‖ ^ 2 =
      (1 - p / (n : ℝ)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i - gradient (groupObj fij i) x‖ ^ 2) := by
    rw [← mul_sum]; ring
  have h2 : (n : ℝ)⁻¹ * ∑ i : Fin n, (1 - p / (n : ℝ)) * ((m : ℝ)⁻¹ * ∑ j : Fin m,
        ‖gradient (fij i j) xNext - gradient (groupObj fij i) xNext -
          gradient (fij i j) x + gradient (groupObj fij i) x‖ ^ 2) =
      (1 - p / (n : ℝ)) * (((n : ℝ) * (m : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin m,
        ‖gradient (fij i j) xNext - gradient (groupObj fij i) xNext -
          gradient (fij i j) x + gradient (groupObj fij i) x‖ ^ 2) := by
    simp_rw [← mul_sum, mul_inv_rev]; ring
  rw [h1, h2]; have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpn : p / (n : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (hp1.trans hn1)
  nlinarith [(isWithinGroupSimilar_iff.mp hδ₂).2 xNext x]

/-- Global estimator conditional error bound for SILAGE (`m ≥ n` regime) under within-group
`δ₂`-similarity. -/
theorem silage_mge_n_global_error {d n m : ℕ} (hn : 0 < n) (hm : 0 < m) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff : ∀ i j, Differentiable ℝ (fij i j)) {δ₂ : ℝ} (hδ₂ : IsWithinGroupSimilar fij δ₂)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    (alg1TrajMeasure hn hm hp0 hp1)[fun ξ ↦ ‖alg1IterEst fij γ x₀ g₀ ξ (t + 1) -
        gradient (avgObj fij) (alg1IterX fij γ x₀ g₀ ξ (t + 1))‖ ^ 2 |
        alg1Filtration fij γ x₀ g₀ t] ≤ᵐ[alg1TrajMeasure hn hm hp0 hp1] fun ξ ↦
      (1 - 2 * p / (n : ℝ)) * ‖alg1IterEst fij γ x₀ g₀ ξ t -
        gradient (avgObj fij) (alg1IterX fij γ x₀ g₀ ξ t)‖ ^ 2 +
      (p / (n : ℝ) ^ 3) * (∑ i : Fin n, ‖alg1IterTable fij γ x₀ g₀ ξ t i -
        gradient (groupObj fij i) (alg1IterX fij γ x₀ g₀ ξ t)‖ ^ 2) +
      (((n : ℝ) - p) / (n : ℝ) ^ 2) * δ₂ ^ 2 *
        ‖alg1IterX fij γ x₀ g₀ ξ (t + 1) - alg1IterX fij γ x₀ g₀ ξ t‖ ^ 2 := by
  simp_rw [alg1IterEst_eq_tableAvg]
  filter_upwards [condExp_step_eq hn hm hp0 hp1 fij γ x₀ g₀ t
    (fun xNext gNext ↦ ‖tableAvg gNext - gradient (avgObj fij) xNext‖ ^ 2)] with ξ hξ
  rw [hξ, step_global_error_eq hn hm hp0 hp1 hdiff]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hcoeff_nn : 0 ≤ ((n : ℝ) - p) / (n : ℝ) ^ 2 := div_nonneg (by linarith) (sq_nonneg _)
  nlinarith [(isWithinGroupSimilar_iff.mp hδ₂).2
    (alg1IterX fij γ x₀ g₀ ξ (t + 1)) (alg1IterX fij γ x₀ g₀ ξ t)]

private lemma int_avgObj {d n m : ℕ} (hn : 0 < n) (hm : 0 < m) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (fij : Fin n → Fin m → E d → ℝ) (γ : ℝ) (x₀ : E d) (g₀ : Fin n → E d) (t : ℕ) :
    Integrable (fun ξ ↦ avgObj fij (alg1IterX fij γ x₀ g₀ ξ t)) (alg1TrajMeasure hn hm hp0 hp1) :=
  integrable_alg1Iter hn hm hp0 hp1 fij γ x₀ g₀ (fun x _ ↦ avgObj fij x) t

private lemma int_gradSq {d n m : ℕ} (hn : 0 < n) (hm : 0 < m) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (fij : Fin n → Fin m → E d → ℝ) (γ : ℝ) (x₀ : E d) (g₀ : Fin n → E d) (t : ℕ) :
    Integrable (fun ξ ↦ ‖gradient (avgObj fij) (alg1IterX fij γ x₀ g₀ ξ t)‖ ^ 2)
      (alg1TrajMeasure hn hm hp0 hp1) :=
  integrable_alg1Iter hn hm hp0 hp1 fij γ x₀ g₀ (fun x _ ↦ ‖gradient (avgObj fij) x‖ ^ 2) t

private lemma integral_lin4_iter {d n m : ℕ} (hn : 0 < n) (hm : 0 < m) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (fij : Fin n → Fin m → E d → ℝ) (γ : ℝ) (x₀ : E d) (g₀ : Fin n → E d) (t : ℕ)
    (c₁ c₂ c₃ c₄ : ℝ) (ψ₁ ψ₂ ψ₃ ψ₄ : E d → (Fin n → E d) → ℝ) :
    ∫ ξ, (c₁ * ψ₁ (alg1IterX fij γ x₀ g₀ ξ t) (alg1IterTable fij γ x₀ g₀ ξ t) +
        c₂ * ψ₂ (alg1IterX fij γ x₀ g₀ ξ t) (alg1IterTable fij γ x₀ g₀ ξ t) +
        c₃ * ψ₃ (alg1IterX fij γ x₀ g₀ ξ t) (alg1IterTable fij γ x₀ g₀ ξ t) +
        c₄ * ψ₄ (alg1IterX fij γ x₀ g₀ ξ t) (alg1IterTable fij γ x₀ g₀ ξ t))
        ∂(alg1TrajMeasure hn hm hp0 hp1) =
      c₁ * (∫ ξ, ψ₁ (alg1IterX fij γ x₀ g₀ ξ t) (alg1IterTable fij γ x₀ g₀ ξ t)
        ∂(alg1TrajMeasure hn hm hp0 hp1)) +
      c₂ * (∫ ξ, ψ₂ (alg1IterX fij γ x₀ g₀ ξ t) (alg1IterTable fij γ x₀ g₀ ξ t)
        ∂(alg1TrajMeasure hn hm hp0 hp1)) +
      c₃ * (∫ ξ, ψ₃ (alg1IterX fij γ x₀ g₀ ξ t) (alg1IterTable fij γ x₀ g₀ ξ t)
        ∂(alg1TrajMeasure hn hm hp0 hp1)) +
      c₄ * (∫ ξ, ψ₄ (alg1IterX fij γ x₀ g₀ ξ t) (alg1IterTable fij γ x₀ g₀ ξ t)
        ∂(alg1TrajMeasure hn hm hp0 hp1)) := by
  have h1 := (integrable_alg1Iter hn hm hp0 hp1 fij γ x₀ g₀ ψ₁ t).const_mul c₁
  have h2 := (integrable_alg1Iter hn hm hp0 hp1 fij γ x₀ g₀ ψ₂ t).const_mul c₂
  have h3 := (integrable_alg1Iter hn hm hp0 hp1 fij γ x₀ g₀ ψ₃ t).const_mul c₃
  have h4 := (integrable_alg1Iter hn hm hp0 hp1 fij γ x₀ g₀ ψ₄ t).const_mul c₄
  have h12 : Integrable (fun ξ ↦ c₁ * ψ₁ (alg1IterX fij γ x₀ g₀ ξ t)
      (alg1IterTable fij γ x₀ g₀ ξ t) + c₂ * ψ₂ (alg1IterX fij γ x₀ g₀ ξ t)
      (alg1IterTable fij γ x₀ g₀ ξ t)) (alg1TrajMeasure hn hm hp0 hp1) := h1.add h2
  have h123 : Integrable (fun ξ ↦ c₁ * ψ₁ (alg1IterX fij γ x₀ g₀ ξ t)
      (alg1IterTable fij γ x₀ g₀ ξ t) + c₂ * ψ₂ (alg1IterX fij γ x₀ g₀ ξ t)
      (alg1IterTable fij γ x₀ g₀ ξ t) + c₃ * ψ₃ (alg1IterX fij γ x₀ g₀ ξ t)
      (alg1IterTable fij γ x₀ g₀ ξ t)) (alg1TrajMeasure hn hm hp0 hp1) := h12.add h3
  rw [integral_add h123 h4, integral_add h12 h3, integral_add h1 h2,
    integral_const_mul c₁, integral_const_mul c₂, integral_const_mul c₃, integral_const_mul c₄]

/-- Unconditional expectation bound for the average table error in the `m ≥ n` regime. -/
theorem silage_mge_n_avg_comp_error_integral {d n m : ℕ} (hn : 0 < n) (hm : 0 < m) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff : ∀ i j, Differentiable ℝ (fij i j)) {δ₂ : ℝ} (hδ₂ : IsWithinGroupSimilar fij δ₂)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ∫ ξ, ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖alg1IterTable fij γ x₀ g₀ ξ (t + 1) i -
          gradient (groupObj fij i) (alg1IterX fij γ x₀ g₀ ξ (t + 1))‖ ^ 2)
        ∂(alg1TrajMeasure hn hm hp0 hp1) ≤
      (1 - p / (n : ℝ)) * (∫ ξ, ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖alg1IterTable fij γ x₀ g₀ ξ t i -
          gradient (groupObj fij i) (alg1IterX fij γ x₀ g₀ ξ t)‖ ^ 2)
        ∂(alg1TrajMeasure hn hm hp0 hp1)) +
      (1 - p / (n : ℝ)) * δ₂ ^ 2 * (∫ ξ, ‖alg1IterX fij γ x₀ g₀ ξ (t + 1) -
        alg1IterX fij γ x₀ g₀ ξ t‖ ^ 2 ∂(alg1TrajMeasure hn hm hp0 hp1)) := by
  let zf : E d → (Fin n → E d) → ℝ := fun _ _ ↦ 0
  let ψ₁ := fun x (g : Fin n → E d) ↦ (n : ℝ)⁻¹ * ∑ i, ‖g i - gradient (groupObj fij i) x‖ ^ 2
  let ψ₂ := fun x (g : Fin n → E d) ↦ ‖(x - γ • tableAvg g) - x‖ ^ 2
  rw [← integral_condExp ((alg1Filtration fij γ x₀ g₀).le t)]
  refine (integral_mono_ae integrable_condExp (integrable_alg1Iter hn hm hp0 hp1 fij γ x₀ g₀
    (fun x g ↦ (1 - p / (n : ℝ)) * ψ₁ x g + ((1 - p / (n : ℝ)) * δ₂ ^ 2) * ψ₂ x g +
      0 * zf x g + 0 * zf x g) t) ?_).trans_eq ?_
  · filter_upwards [silage_mge_n_avg_comp_error hn hm hp0 hp1 hdiff hδ₂ γ x₀ g₀ t] with ξ hξ
    simpa only [ψ₁, ψ₂, zf, alg1IterX_succ, alg1IterEst_eq_tableAvg, zero_mul, add_zero] using hξ
  · rw [integral_lin4_iter hn hm hp0 hp1 fij γ x₀ g₀ t]
    simp only [ψ₁, ψ₂, zf, ← alg1IterEst_eq_tableAvg, ← alg1IterX_succ, zero_mul, add_zero]

/-- Unconditional expectation bound for the global estimator error in the `m ≥ n` regime. -/
theorem silage_mge_n_global_error_integral {d n m : ℕ} (hn : 0 < n) (hm : 0 < m) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff : ∀ i j, Differentiable ℝ (fij i j)) {δ₂ : ℝ} (hδ₂ : IsWithinGroupSimilar fij δ₂)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ∫ ξ, ‖alg1IterEst fij γ x₀ g₀ ξ (t + 1) -
        gradient (avgObj fij) (alg1IterX fij γ x₀ g₀ ξ (t + 1))‖ ^ 2
        ∂(alg1TrajMeasure hn hm hp0 hp1) ≤
      (1 - 2 * p / (n : ℝ)) * (∫ ξ, ‖alg1IterEst fij γ x₀ g₀ ξ t -
          gradient (avgObj fij) (alg1IterX fij γ x₀ g₀ ξ t)‖ ^ 2
        ∂(alg1TrajMeasure hn hm hp0 hp1)) +
      (p / (n : ℝ) ^ 3) * (∫ ξ, (∑ i : Fin n, ‖alg1IterTable fij γ x₀ g₀ ξ t i -
          gradient (groupObj fij i) (alg1IterX fij γ x₀ g₀ ξ t)‖ ^ 2)
        ∂(alg1TrajMeasure hn hm hp0 hp1)) +
      (((n : ℝ) - p) / (n : ℝ) ^ 2) * δ₂ ^ 2 * (∫ ξ, ‖alg1IterX fij γ x₀ g₀ ξ (t + 1) -
        alg1IterX fij γ x₀ g₀ ξ t‖ ^ 2 ∂(alg1TrajMeasure hn hm hp0 hp1)) := by
  let zf : E d → (Fin n → E d) → ℝ := fun _ _ ↦ 0
  let ψ₁ := fun x (g : Fin n → E d) ↦ ‖tableAvg g - gradient (avgObj fij) x‖ ^ 2
  let ψ₂ := fun x (g : Fin n → E d) ↦ ∑ i : Fin n, ‖g i - gradient (groupObj fij i) x‖ ^ 2
  let ψ₃ := fun x (g : Fin n → E d) ↦ ‖(x - γ • tableAvg g) - x‖ ^ 2
  rw [← integral_condExp ((alg1Filtration fij γ x₀ g₀).le t)]
  refine (integral_mono_ae integrable_condExp (integrable_alg1Iter hn hm hp0 hp1 fij γ x₀ g₀
    (fun x g ↦ (1 - 2 * p / (n : ℝ)) * ψ₁ x g + (p / (n : ℝ) ^ 3) * ψ₂ x g +
      ((((n : ℝ) - p) / (n : ℝ) ^ 2) * δ₂ ^ 2) * ψ₃ x g + 0 * zf x g) t) ?_).trans_eq ?_
  · filter_upwards [silage_mge_n_global_error hn hm hp0 hp1 hdiff hδ₂ γ x₀ g₀ t] with ξ hξ
    simpa only [ψ₁, ψ₂, ψ₃, zf, alg1IterX_succ, alg1IterEst_eq_tableAvg, zero_mul,
      add_zero] using hξ
  · rw [integral_lin4_iter hn hm hp0 hp1 fij γ x₀ g₀ t]
    simp only [ψ₁, ψ₂, ψ₃, zf, ← alg1IterEst_eq_tableAvg, ← alg1IterX_succ, zero_mul, add_zero]

/-! ### Nonconvex Lyapunov recursion and convergence -/

private lemma inexact_descent_alg1_integral {d n m : ℕ} (hn : 0 < n) (hm : 0 < m) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {fij : Fin n → Fin m → E d → ℝ} {L γ : ℝ}
    (hsmooth : IsAvgSmooth fij L) (hγ0 : 0 < γ) (x₀ : E d) (g₀ : Fin n → E d) (t : ℕ) :
    ∫ ξ, avgObj fij (alg1IterX fij γ x₀ g₀ ξ (t + 1)) ∂(alg1TrajMeasure hn hm hp0 hp1) ≤
      (∫ ξ, avgObj fij (alg1IterX fij γ x₀ g₀ ξ t) ∂(alg1TrajMeasure hn hm hp0 hp1)) +
      (γ / 2) * (∫ ξ, ‖alg1IterEst fij γ x₀ g₀ ξ t -
          gradient (avgObj fij) (alg1IterX fij γ x₀ g₀ ξ t)‖ ^ 2
        ∂(alg1TrajMeasure hn hm hp0 hp1)) -
      (γ / 2) * (∫ ξ, ‖gradient (avgObj fij) (alg1IterX fij γ x₀ g₀ ξ t)‖ ^ 2
        ∂(alg1TrajMeasure hn hm hp0 hp1)) +
      (L / 2 - 1 / (2 * γ)) * (∫ ξ, ‖alg1IterX fij γ x₀ g₀ ξ (t + 1) -
        alg1IterX fij γ x₀ g₀ ξ t‖ ^ 2 ∂(alg1TrajMeasure hn hm hp0 hp1)) := by
  let ψ₁ := fun x (_ : Fin n → E d) ↦ avgObj fij x
  let ψ₂ := fun x (g : Fin n → E d) ↦ ‖tableAvg g - gradient (avgObj fij) x‖ ^ 2
  let ψ₃ := fun x (_ : Fin n → E d) ↦ ‖gradient (avgObj fij) x‖ ^ 2
  let ψ₄ := fun x (g : Fin n → E d) ↦ ‖(x - γ • tableAvg g) - x‖ ^ 2
  refine (integral_mono (int_avgObj hn hm hp0 hp1 fij γ x₀ g₀ (t + 1))
    (integrable_alg1Iter hn hm hp0 hp1 fij γ x₀ g₀ (fun x g ↦ 1 * ψ₁ x g + (γ / 2) * ψ₂ x g +
      (-(γ / 2)) * ψ₃ x g + (L / 2 - 1 / (2 * γ)) * ψ₄ x g) t) fun ξ ↦ ?_).trans_eq ?_
  · have hd := inexact_descent (isAvgSmooth_iff.mp hsmooth) hγ0
      (alg1IterX fij γ x₀ g₀ ξ t) (alg1IterEst fij γ x₀ g₀ ξ t)
    rw [alg1IterX_succ]; dsimp only [ψ₁, ψ₂, ψ₃, ψ₄]; rw [← alg1IterEst_eq_tableAvg]; linarith
  · rw [integral_lin4_iter hn hm hp0 hp1 fij γ x₀ g₀ t]
    dsimp only [ψ₁, ψ₂, ψ₃, ψ₄]; simp_rw [← alg1IterEst_eq_tableAvg, ← alg1IterX_succ]; ring

/-- One-step expected Lyapunov recursion for SILAGE in the `m ≥ n` regime. -/
theorem silage_mge_n_lyapunov_step {d n m : ℕ} (hn : 0 < n) (hm : 0 < m) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p ≤ 1) {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ} (finf : ℝ) {L δ₂ γ : ℝ}
    (hγ0 : 0 < γ) (hsmooth : IsAvgSmooth fij L) (hδ₂ : IsWithinGroupSimilar fij δ₂)
    (hdiff : ∀ i j, Differentiable ℝ (fij i j)) (x₀ : EuclideanSpace ℝ (Fin d))
    (g₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ∫ ξ, lyapunovMgeN fij finf γ p x₀ g₀ ξ (t + 1) ∂(alg1TrajMeasure hn hm hp0.le hp1) ≤
      (∫ ξ, lyapunovMgeN fij finf γ p x₀ g₀ ξ t ∂(alg1TrajMeasure hn hm hp0.le hp1)) -
      (γ / 2) * (∫ ξ, ‖gradient (avgObj fij) (alg1IterX fij γ x₀ g₀ ξ t)‖ ^ 2
        ∂(alg1TrajMeasure hn hm hp0.le hp1)) +
      (L / 2 - 1 / (2 * γ) + (γ * ((n : ℝ) - p) / (2 * (n : ℝ) * p)) * δ₂ ^ 2) *
        (∫ ξ, ‖alg1IterX fij γ x₀ g₀ ξ (t + 1) - alg1IterX fij γ x₀ g₀ ξ t‖ ^ 2
          ∂(alg1TrajMeasure hn hm hp0.le hp1)) := by
  let P := alg1TrajMeasure hn hm hp0.le hp1
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hp_ne : p ≠ 0 := hp0.ne'
  have hlyap : ∀ k, ∫ ξ, lyapunovMgeN fij finf γ p x₀ g₀ ξ k ∂P =
      ((∫ ξ, avgObj fij (alg1IterX fij γ x₀ g₀ ξ k) ∂P) - finf) +
      (γ * (n : ℝ) / (4 * p)) * (∫ ξ, ‖alg1IterEst fij γ x₀ g₀ ξ k -
        gradient (avgObj fij) (alg1IterX fij γ x₀ g₀ ξ k)‖ ^ 2 ∂P) +
      (γ / (4 * (n : ℝ) * p)) * (∫ ξ, (∑ i : Fin n, ‖alg1IterTable fij γ x₀ g₀ ξ k i -
        gradient (groupObj fij i) (alg1IterX fij γ x₀ g₀ ξ k)‖ ^ 2) ∂P) := fun k ↦ by
    have h := integral_lin4_iter hn hm hp0.le hp1 fij γ x₀ g₀ k 1 (γ * (n : ℝ) / (4 * p))
      (γ / (4 * (n : ℝ) * p)) 0 (fun x _ ↦ avgObj fij x - finf)
      (fun x g ↦ ‖tableAvg g - gradient (avgObj fij) x‖ ^ 2)
      (fun x g ↦ ∑ i : Fin n, ‖g i - gradient (groupObj fij i) x‖ ^ 2) (fun _ _ ↦ 0)
    rw [integral_sub (int_avgObj hn hm hp0.le hp1 fij γ x₀ g₀ k) (integrable_const finf),
      integral_const, probReal_univ, one_smul] at h
    simpa only [lyapunovMgeN_apply, lyapunovMgeNVal_apply, alg1IterEst_eq_tableAvg, one_mul,
      zero_mul, add_zero] using h
  have hdesc := inexact_descent_alg1_integral hn hm hp0.le hp1 hsmooth hγ0 x₀ g₀ t
  have hglob := silage_mge_n_global_error_integral hn hm hp0.le hp1 hdiff hδ₂ γ x₀ g₀ t
  have havg := silage_mge_n_avg_comp_error_integral hn hm hp0.le hp1 hdiff hδ₂ γ x₀ g₀ t
  have hsum : ∫ ξ, (∑ i : Fin n, ‖alg1IterTable fij γ x₀ g₀ ξ (t + 1) i -
        gradient (groupObj fij i) (alg1IterX fij γ x₀ g₀ ξ (t + 1))‖ ^ 2) ∂P ≤
      (1 - p / (n : ℝ)) * (∫ ξ, (∑ i : Fin n, ‖alg1IterTable fij γ x₀ g₀ ξ t i -
        gradient (groupObj fij i) (alg1IterX fij γ x₀ g₀ ξ t)‖ ^ 2) ∂P) +
      (n : ℝ) * (1 - p / (n : ℝ)) * δ₂ ^ 2 *
        (∫ ξ, ‖alg1IterX fij γ x₀ g₀ ξ (t + 1) - alg1IterX fij γ x₀ g₀ ξ t‖ ^ 2 ∂P) := by
    have hmul := mul_le_mul_of_nonneg_left havg (Nat.cast_nonneg n)
    rw [← integral_const_mul] at hmul
    simp_rw [mul_inv_cancel_left₀ hn0] at hmul; rw [integral_const_mul] at hmul
    exact hmul.trans_eq (by dsimp only [P]; field_simp [hn0])
  have hglob_s := mul_le_mul_of_nonneg_left hglob (by positivity : 0 ≤ γ * (n : ℝ) / (4 * p))
  have hsum_s := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ γ / (4 * (n : ℝ) * p))
  rw [hlyap (t + 1), hlyap t]; dsimp only [P] at hsum_s ⊢
  refine (add_le_add (add_le_add (sub_le_sub_right hdesc finf) hglob_s) hsum_s).trans_eq ?_
  field_simp [hn0, hp_ne, hγ0.ne']; ring

private lemma step_coeff_nonpos_of_mul_le_one {L δ₂ r γ : ℝ} (hL : 0 ≤ L) (hδ₂ : 0 ≤ δ₂)
    (hr : 0 ≤ r) (hγ0 : 0 < γ) (hγ : γ * (L + δ₂ * Real.sqrt r) ≤ 1) :
    L / 2 - 1 / (2 * γ) + (γ / 2) * r * δ₂ ^ 2 ≤ 0 := by
  have hprod_le : γ * (δ₂ * Real.sqrt r) ≤ 1 := by nlinarith [mul_nonneg hγ0.le hL]
  have hquad : δ₂ ^ 2 * r * γ ^ 2 + L * γ ≤ 1 := by
    calc δ₂ ^ 2 * r * γ ^ 2 + L * γ
        = (γ * (δ₂ * Real.sqrt r)) * (γ * (δ₂ * Real.sqrt r)) + L * γ := by
          conv_lhs => rw [← Real.sq_sqrt hr]
          ring
      _ ≤ 1 * (γ * (δ₂ * Real.sqrt r)) + L * γ := by
          nlinarith [mul_nonneg hγ0.le (mul_nonneg hδ₂ (Real.sqrt_nonneg r)), hprod_le]
      _ = γ * (L + δ₂ * Real.sqrt r) := by ring
      _ ≤ 1 := hγ
  have hnum : (L / 2 - 1 / (2 * γ) + (γ / 2) * r * δ₂ ^ 2) * (2 * γ) =
      δ₂ ^ 2 * r * γ ^ 2 + L * γ - 1 := by field_simp [hγ0.ne']; ring
  nlinarith [hquad, hnum, hγ0]

/-- Cleared-denominator nonconvex stationarity guarantee for SILAGE in the `m ≥ n` regime,
holding for all `L ≥ 0` whenever `γ * (L + δ₂ * √((n - p) / (n * p))) ≤ 1`. -/
theorem silage_mge_n_convergence_general {d n m : ℕ} (hn : 0 < n) (hm : 0 < m) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {finf L δ₂ γ : ℝ} (hlow : IsLowerBounded fij finf) (hsmooth : IsAvgSmooth fij L)
    (hδ₂ : IsWithinGroupSimilar fij δ₂) (hdiff : ∀ i j, Differentiable ℝ (fij i j)) (hγ0 : 0 < γ)
    (hγ : γ * (L + δ₂ * Real.sqrt (((n : ℝ) - p) / ((n : ℝ) * p))) ≤ 1)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    ∫ ω, ‖gradient (avgObj fij) (alg1OutX fij γ x₀ g₀ T ω)‖ ^ 2
        ∂(alg1OutMeasure hn hm hp0.le hp1 T) ≤
      2 * lyapunovMgeNVal fij finf γ p x₀ g₀ / (γ * ((T : ℝ) + 1)) := by
  let P := alg1TrajMeasure hn hm hp0.le hp1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hr_nn : 0 ≤ ((n : ℝ) - p) / ((n : ℝ) * p) := div_nonneg (by linarith) (by positivity)
  have hcoeff_le :
      L / 2 - 1 / (2 * γ) + (γ * ((n : ℝ) - p) / (2 * (n : ℝ) * p)) * δ₂ ^ 2 ≤ 0 := by
    have h := step_coeff_nonpos_of_mul_le_one (isAvgSmooth_iff_lipschitz.mp hsmooth).1
      (isWithinGroupSimilar_iff.mp hδ₂).1 hr_nn hγ0 hγ
    rwa [show (γ / 2) * (((n : ℝ) - p) / ((n : ℝ) * p)) * δ₂ ^ 2 =
      (γ * ((n : ℝ) - p) / (2 * (n : ℝ) * p)) * δ₂ ^ 2 by ring] at h
  let M : ℕ → ℝ := fun t ↦ ∫ ξ, lyapunovMgeN fij finf γ p x₀ g₀ ξ t ∂P
  let G : ℕ → ℝ := fun t ↦ ∫ ξ, ‖gradient (avgObj fij) (alg1IterX fij γ x₀ g₀ ξ t)‖ ^ 2 ∂P
  have hstep : ∀ t : ℕ, (γ / 2) * G t ≤ M t - M (t + 1) := fun t ↦ by
    have hlyap := silage_mge_n_lyapunov_step hn hm hp0 hp1 finf hγ0 hsmooth hδ₂ hdiff x₀ g₀ t
    have hdrop := mul_nonpos_of_nonpos_of_nonneg hcoeff_le (integral_nonneg (μ := P) fun ξ ↦
      sq_nonneg ‖alg1IterX fij γ x₀ g₀ ξ (t + 1) - alg1IterX fij γ x₀ g₀ ξ t‖)
    dsimp only [M, G, P] at hdrop ⊢; linarith
  have htele : ∀ K : ℕ, (γ / 2) * ∑ t ∈ Finset.range K, G t ≤ M 0 - M K := fun K ↦ by
    induction K with
    | zero => simp
    | succ K ih => rw [Finset.sum_range_succ, mul_add]; linarith [hstep K]
  have hM0 : M 0 = lyapunovMgeNVal fij finf γ p x₀ g₀ := by
    dsimp only [M]; simp_rw [lyapunovMgeN_zero]; rw [integral_const]; simp
  have hMT_nn : 0 ≤ M (T + 1) :=
    integral_nonneg fun ξ ↦ lyapunovMgeN_nonneg hlow hγ0.le hp0.le x₀ g₀ ξ (T + 1)
  have hsum_le : (γ / 2) * ∑ t ∈ Finset.range (T + 1), G t ≤ lyapunovMgeNVal fij finf γ p x₀ g₀ :=
    by linarith [htele (T + 1), hM0, hMT_nn]
  rw [integral_alg1OutMeasure hn hm hp0.le hp1 fij γ x₀ g₀ T
    (fun x ↦ ‖gradient (avgObj fij) x‖ ^ 2)]
  have hT_pos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
  rw [le_div_iff₀ (mul_pos hγ0 hT_pos)]
  have hcancel : (((T : ℝ) + 1)⁻¹ * ∑ t ∈ Finset.range (T + 1), G t) * (γ * ((T : ℝ) + 1)) =
      2 * ((γ / 2) * ∑ t ∈ Finset.range (T + 1), G t) := by field_simp [hT_pos.ne']
  dsimp only [G, P] at hcancel hsum_le; linarith

/-- Nonconvex convergence of SILAGE in the `m ≥ n` regime under lower-boundedness, `L`-smoothness
(`L > 0`), within-group `δ₂`-similarity, and `0 < γ ≤ (L + δ₂ * √((n - p) / (n * p)))⁻¹`. -/
theorem silage_mge_n_convergence {d n m : ℕ} (hn : 0 < n) (hmn : n ≤ m) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p ≤ 1) {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {finf L δ₂ γ : ℝ}
    (hL : 0 < L) (hlow : IsLowerBounded fij finf) (hsmooth : IsAvgSmooth fij L)
    (hδ₂ : IsWithinGroupSimilar fij δ₂) (hdiff : ∀ i j, Differentiable ℝ (fij i j)) (hγ0 : 0 < γ)
    (hγ : γ ≤ (L + δ₂ * Real.sqrt (((n : ℝ) - p) / ((n : ℝ) * p)))⁻¹)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    ∫ ω, ‖gradient (avgObj fij) (alg1OutX fij γ x₀ g₀ T ω)‖ ^ 2
        ∂(alg1OutMeasure hn (hn.trans_le hmn) hp0.le hp1 T) ≤
      2 * lyapunovMgeNVal fij finf γ p x₀ g₀ / (γ * ((T : ℝ) + 1)) := by
  have hden_pos : 0 < L + δ₂ * Real.sqrt (((n : ℝ) - p) / ((n : ℝ) * p)) :=
    add_pos_of_pos_of_nonneg hL (mul_nonneg (isWithinGroupSimilar_iff.mp hδ₂).1
      (Real.sqrt_nonneg _))
  rw [← one_div] at hγ
  exact silage_mge_n_convergence_general hn (hn.trans_le hmn) hp0 hp1 hlow hsmooth hδ₂ hdiff
    hγ0 ((le_div_iff₀ hden_pos).mp hγ) x₀ g₀ T

/-! ### Stepsize schedules and component-gradient evaluation complexity -/

/-- Largest admissible nonconvex stepsize `(L + δ₂ * √((n - p) / (n * p)))⁻¹` for SILAGE in the
`m ≥ n` regime. -/
def stepsizeMgeNMax (L δ₂ : ℝ) (n : ℕ) (p : ℝ) : ℝ :=
  (L + δ₂ * Real.sqrt (((n : ℝ) - p) / ((n : ℝ) * p)))⁻¹

theorem stepsizeMgeNMax_def : stepsizeMgeNMax = fun L δ₂ (n : ℕ) p ↦
    (L + δ₂ * Real.sqrt (((n : ℝ) - p) / ((n : ℝ) * p)))⁻¹ := by rfl

@[simp] theorem stepsizeMgeNMax_apply (L δ₂ : ℝ) (n : ℕ) (p : ℝ) :
    stepsizeMgeNMax L δ₂ n p = (L + δ₂ * Real.sqrt (((n : ℝ) - p) / ((n : ℝ) * p)))⁻¹ := by rfl

/-- Positivity of `stepsizeMgeNMax L δ₂ n p` when `0 < L` and `0 ≤ δ₂`. -/
theorem stepsizeMgeNMax_pos {L δ₂ : ℝ} (hL : 0 < L) (hδ₂ : 0 ≤ δ₂) (n : ℕ) (p : ℝ) :
    0 < stepsizeMgeNMax L δ₂ n p := by
  rw [stepsizeMgeNMax_apply]
  exact inv_pos.mpr (add_pos_of_pos_of_nonneg hL (mul_nonneg hδ₂ (Real.sqrt_nonneg _)))

/-- Upper bound `(stepsizeMgeNMax L δ₂ n p)⁻¹ ≤ L + δ₂ / √p` for `0 < n`, `0 < p`, `0 ≤ δ₂`. -/
theorem inv_stepsizeMgeNMax_le {L δ₂ : ℝ} {n : ℕ} {p : ℝ} (hn : 0 < n) (hp : 0 < p)
    (hδ₂ : 0 ≤ δ₂) : (stepsizeMgeNMax L δ₂ n p)⁻¹ ≤ L + δ₂ / Real.sqrt p := by
  rw [stepsizeMgeNMax_apply, inv_inv]; have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsub : (n : ℝ) - p ≤ (n : ℝ) := by linarith
  have hfrac : ((n : ℝ) - p) / ((n : ℝ) * p) ≤ p⁻¹ :=
    (div_le_div_of_nonneg_right hsub (by positivity)).trans_eq (by field_simp [hn0.ne'])
  have hsqrt : Real.sqrt (((n : ℝ) - p) / ((n : ℝ) * p)) ≤ (Real.sqrt p)⁻¹ :=
    (Real.sqrt_le_sqrt hfrac).trans_eq (Real.sqrt_inv p)
  have hmul : δ₂ * Real.sqrt (((n : ℝ) - p) / ((n : ℝ) * p)) ≤ δ₂ / Real.sqrt p := by
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hsqrt hδ₂
  linarith

/-- Closed form of `stepsizeMgeNMax` at `p = n / m` (`0 < n ≤ m`). -/
theorem stepsizeMgeNMax_ratio_eq (L δ₂ : ℝ) {n m : ℕ} (hn : 0 < n) (hmn : n ≤ m) :
    stepsizeMgeNMax L δ₂ n ((n : ℝ) / (m : ℝ)) =
      (L + δ₂ * Real.sqrt (((m : ℝ) - 1) / (n : ℝ)))⁻¹ := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn.trans_le hmn).ne'
  rw [stepsizeMgeNMax_apply]; congr 3; field_simp [hn0, hm0]

/-- Per-iteration component-gradient evaluation count of SILAGE in the `m ≥ n` regime. -/
def alg1StepGradCost (n m : ℕ) (s : Alg1StepDraw n m) : ℕ :=
  if s.1 = true then m + 2 * (n - 1) else 2 * n

theorem alg1StepGradCost_def (n m : ℕ) :
    alg1StepGradCost n m = fun s ↦ if s.1 = true then m + 2 * (n - 1) else 2 * n := by rfl

@[simp] theorem alg1StepGradCost_apply (n m : ℕ) (s : Alg1StepDraw n m) :
    alg1StepGradCost n m s = if s.1 = true then m + 2 * (n - 1) else 2 * n := by rfl

/-- Exact expected per-iteration component-gradient evaluation count `2 * n + p * m - 2 * p`. -/
theorem integral_alg1StepGradCost {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) : ∫ s, (alg1StepGradCost n m s : ℝ) ∂(alg1StepPMF hn hm hp0 hp1).toMeasure =
      2 * (n : ℝ) + p * (m : ℝ) - 2 * p := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hm_pow_ne : (m : ℝ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hm.ne')
  rw [PMF.integral_eq_sum]; simp_rw [smul_eq_mul]; rw [sum_alg1StepPMF_eq hn hm hp0 hp1]
  simp only [alg1StepGradCost_apply, ↓reduceIte, Bool.false_eq_true, sum_const, card_univ,
    Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_sub hn, Nat.cast_one]; field_simp [hn0, hm_pow_ne]; ring

/-- General upper bound `𝔼[alg1StepGradCost] ≤ 2 * (n + p * m)` on per-iteration evaluations. -/
theorem integral_alg1StepGradCost_le {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) : ∫ s, (alg1StepGradCost n m s : ℝ) ∂(alg1StepPMF hn hm hp0 hp1).toMeasure ≤
      2 * ((n : ℝ) + p * (m : ℝ)) := by
  rw [integral_alg1StepGradCost hn hm hp0 hp1]; linarith [mul_nonneg hp0 (Nat.cast_nonneg m)]

/-- At the balanced coin probability `p = n / m` (`0 < n ≤ m`), `𝔼[alg1StepGradCost] ≤ 3 * n`. -/
theorem integral_alg1StepGradCost_balanced_le {n m : ℕ} (hn : 0 < n) (hmn : n ≤ m) :
    ∫ s, (alg1StepGradCost n m s : ℝ)
        ∂(alg1StepPMF hn (hn.trans_le hmn) (div_nonneg n.cast_nonneg m.cast_nonneg)
          ((div_le_one (Nat.cast_pos.mpr (hn.trans_le hmn))).mpr
            (Nat.cast_le.mpr hmn))).toMeasure ≤ 3 * (n : ℝ) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn.trans_le hmn).ne'
  rw [integral_alg1StepGradCost]
  linarith [div_mul_cancel₀ (n : ℝ) hm0,
    div_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

/-- Iteration and per-step oracle complexity of SILAGE (`m ≥ n` regime) with arbitrary initial
table `g₀` and general coin probability `p ∈ (0, 1]`. -/
theorem silage_mge_n_complexity_arbitrary_init {d n m : ℕ} (hn : 0 < n) (hmn : n ≤ m) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {finf L δ₂ ε : ℝ} (hL : 0 < L) (hε : 0 < ε) (hlow : IsLowerBounded fij finf)
    (hsmooth : IsAvgSmooth fij L) (hδ₂ : IsWithinGroupSimilar fij δ₂)
    (hdiff : ∀ i j, Differentiable ℝ (fij i j)) (x₀ : EuclideanSpace ℝ (Fin d))
    (g₀ : Fin n → EuclideanSpace ℝ (Fin d)) {T : ℕ}
    (hT : 2 * (L + δ₂ / Real.sqrt p) *
        lyapunovMgeNVal fij finf (stepsizeMgeNMax L δ₂ n p) p x₀ g₀ / ε ≤ (T : ℝ) + 1) :
    ∫ ω, ‖gradient (avgObj fij) (alg1OutX fij (stepsizeMgeNMax L δ₂ n p) x₀ g₀ T ω)‖ ^ 2
        ∂(alg1OutMeasure hn (hn.trans_le hmn) hp0.le hp1 T) ≤ ε ∧
      ∫ s, (alg1StepGradCost n m s : ℝ)
          ∂(alg1StepPMF hn (hn.trans_le hmn) hp0.le hp1).toMeasure ≤
        2 * ((n : ℝ) + p * (m : ℝ)) := by
  set γ := stepsizeMgeNMax L δ₂ n p; set Ψ₀ := lyapunovMgeNVal fij finf γ p x₀ g₀
  have hδ₂0 : 0 ≤ δ₂ := (isWithinGroupSimilar_iff.mp hδ₂).1
  have hγ0 : 0 < γ := stepsizeMgeNMax_pos hL hδ₂0 n p
  have hΨ₀_nn : 0 ≤ Ψ₀ := lyapunovMgeNVal_nonneg hlow hγ0.le hp0.le x₀ g₀
  have hconv := silage_mge_n_convergence hn hmn hp0 hp1 hL hlow hsmooth hδ₂ hdiff
    hγ0 (by rw [← stepsizeMgeNMax_apply]) x₀ g₀ T
  have hinv : γ⁻¹ ≤ L + δ₂ / Real.sqrt p := inv_stepsizeMgeNMax_le hn hp0 hδ₂0
  have hT_pos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
  have h2 : 2 * γ⁻¹ * Ψ₀ ≤ ((T : ℝ) + 1) * ε :=
    (by nlinarith [hinv, hΨ₀_nn] : 2 * γ⁻¹ * Ψ₀ ≤ 2 * (L + δ₂ / Real.sqrt p) * Ψ₀).trans
      ((div_le_iff₀ hε).mp hT)
  have hstat : 2 * Ψ₀ / (γ * ((T : ℝ) + 1)) ≤ ε := by
    rw [div_le_iff₀ (mul_pos hγ0 hT_pos)]
    linarith [mul_le_mul_of_nonneg_left h2 hγ0.le,
      show γ * (2 * γ⁻¹ * Ψ₀) = 2 * Ψ₀ by field_simp [hγ0.ne']]
  exact ⟨hconv.trans hstat, integral_alg1StepGradCost_le hn (hn.trans_le hmn) hp0.le hp1⟩

/-- Post-initialization oracle complexity of SILAGE (`m ≥ n` regime) at the balanced coin
probability `p = n / m` with arbitrary initial table `g₀`. -/
theorem silage_mge_n_complexity_balanced_coin {d n m : ℕ} (hn : 0 < n) (hmn : n ≤ m)
    {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {finf L δ₂ ε : ℝ} (hL : 0 < L)
    (hε : 0 < ε) (hlow : IsLowerBounded fij finf) (hsmooth : IsAvgSmooth fij L)
    (hδ₂ : IsWithinGroupSimilar fij δ₂) (hdiff : ∀ i j, Differentiable ℝ (fij i j))
    (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    let p : ℝ := (n : ℝ) / (m : ℝ); let γ : ℝ := stepsizeMgeNMax L δ₂ n p
    let Ψ₀ : ℝ := lyapunovMgeNVal fij finf γ p x₀ g₀
    let T : ℕ := ⌊2 * (L + δ₂ * Real.sqrt ((m : ℝ) / (n : ℝ))) * Ψ₀ / ε⌋₊
    ∫ ω, ‖gradient (avgObj fij) (alg1OutX fij γ x₀ g₀ T ω)‖ ^ 2
        ∂(alg1OutMeasure hn (hn.trans_le hmn) (div_nonneg n.cast_nonneg m.cast_nonneg)
          ((div_le_one (Nat.cast_pos.mpr (hn.trans_le hmn))).mpr (Nat.cast_le.mpr hmn)) T) ≤ ε ∧
      ((T : ℝ) + 1) * ∫ s, (alg1StepGradCost n m s : ℝ)
          ∂(alg1StepPMF hn (hn.trans_le hmn) (div_nonneg n.cast_nonneg m.cast_nonneg)
            ((div_le_one (Nat.cast_pos.mpr (hn.trans_le hmn))).mpr
              (Nat.cast_le.mpr hmn))).toMeasure ≤
        6 * ((n : ℝ) * L + Real.sqrt ((n : ℝ) * (m : ℝ)) * δ₂) * Ψ₀ / ε + 3 * (n : ℝ) := by
  dsimp only; set p : ℝ := (n : ℝ) / (m : ℝ); set γ : ℝ := stepsizeMgeNMax L δ₂ n p
  set Ψ₀ : ℝ := lyapunovMgeNVal fij finf γ p x₀ g₀
  set K : ℝ := 2 * (L + δ₂ * Real.sqrt ((m : ℝ) / (n : ℝ))) * Ψ₀ / ε; set T : ℕ := ⌊K⌋₊
  have hm : 0 < m := hn.trans_le hmn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hp0 : 0 < p := div_pos hn_pos hm_pos
  have hp1 : p ≤ 1 := (div_le_one hm_pos).mpr (Nat.cast_le.mpr hmn)
  have hδ₂0 : 0 ≤ δ₂ := (isWithinGroupSimilar_iff.mp hδ₂).1
  have hΨ₀_nn : 0 ≤ Ψ₀ :=
    lyapunovMgeNVal_nonneg hlow (stepsizeMgeNMax_pos hL hδ₂0 n p).le hp0.le x₀ g₀
  have hsqrt_p : δ₂ / Real.sqrt p = δ₂ * Real.sqrt ((m : ℝ) / (n : ℝ)) := by
    rw [div_eq_mul_inv, ← Real.sqrt_inv, show p⁻¹ = (m : ℝ) / (n : ℝ) by dsimp [p]; rw [inv_div]]
  have hT_low : 2 * (L + δ₂ / Real.sqrt p) * Ψ₀ / ε ≤ (T : ℝ) + 1 := by
    rw [hsqrt_p]; exact (Nat.lt_floor_add_one K).le
  have hstat := (silage_mge_n_complexity_arbitrary_init hn hmn hp0 hp1 hL hε
    hlow hsmooth hδ₂ hdiff x₀ g₀ hT_low).1
  have hT_up : (T : ℝ) + 1 ≤ K + 1 := by linarith [Nat.floor_le (by positivity : 0 ≤ K)]
  have hprod : ((T : ℝ) + 1) * ∫ s, (alg1StepGradCost n m s : ℝ)
        ∂(alg1StepPMF hn hm hp0.le hp1).toMeasure ≤ (K + 1) * (3 * (n : ℝ)) :=
    mul_le_mul hT_up (integral_alg1StepGradCost_balanced_le hn hmn)
      (integral_nonneg fun _ ↦ Nat.cast_nonneg _) (by positivity)
  have hn_sqrt : (n : ℝ) * Real.sqrt ((m : ℝ) / (n : ℝ)) = Real.sqrt ((n : ℝ) * (m : ℝ)) := by
    calc (n : ℝ) * Real.sqrt ((m : ℝ) / (n : ℝ))
        = Real.sqrt ((n : ℝ) ^ 2) * Real.sqrt ((m : ℝ) / (n : ℝ)) :=
          congrArg (· * _) (Real.sqrt_sq hn_pos.le).symm
      _ = Real.sqrt ((n : ℝ) ^ 2 * ((m : ℝ) / (n : ℝ))) :=
          (Real.sqrt_mul (sq_nonneg (n : ℝ)) _).symm
      _ = Real.sqrt ((n : ℝ) * (m : ℝ)) := by congr 1; field_simp [hn_pos.ne']
  refine ⟨hstat, hprod.trans_eq ?_⟩; dsimp only [K]
  have hmul_n : (n : ℝ) * (L + δ₂ * Real.sqrt ((m : ℝ) / (n : ℝ))) =
      (n : ℝ) * L + Real.sqrt ((n : ℝ) * (m : ℝ)) * δ₂ := by rw [mul_add, ← hn_sqrt]; ring
  calc (2 * (L + δ₂ * Real.sqrt ((m : ℝ) / (n : ℝ))) * Ψ₀ / ε + 1) * (3 * (n : ℝ))
      = 6 * ((n : ℝ) * (L + δ₂ * Real.sqrt ((m : ℝ) / (n : ℝ)))) * Ψ₀ / ε +
          3 * (n : ℝ) := by field_simp [hε.ne']; ring
    _ = 6 * ((n : ℝ) * L + Real.sqrt ((n : ℝ) * (m : ℝ)) * δ₂) * Ψ₀ / ε +
          3 * (n : ℝ) := by rw [hmul_n]

/-- Total component-gradient complexity of SILAGE (`m ≥ n` regime) under exact group-gradient
initialization `g₀ = fun i ↦ ∇f_i(x₀)` and balanced coin probability `p = n / m`, including
initialization cost `n * m`. -/
theorem silage_mge_n_complexity_exact_init {d n m : ℕ} (hn : 0 < n) (hmn : n ≤ m)
    {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {finf L δ₂ ε : ℝ} (hL : 0 < L)
    (hε : 0 < ε) (hlow : IsLowerBounded fij finf) (hsmooth : IsAvgSmooth fij L)
    (hδ₂ : IsWithinGroupSimilar fij δ₂) (hdiff : ∀ i j, Differentiable ℝ (fij i j))
    (x₀ : EuclideanSpace ℝ (Fin d)) {g₀ : Fin n → EuclideanSpace ℝ (Fin d)}
    (hg₀ : g₀ = fun i ↦ gradient (groupObj fij i) x₀) :
    let p : ℝ := (n : ℝ) / (m : ℝ); let γ : ℝ := stepsizeMgeNMax L δ₂ n p
    let Δ₀ : ℝ := avgObj fij x₀ - finf
    let T : ℕ := ⌊2 * (L + δ₂ * Real.sqrt ((m : ℝ) / (n : ℝ))) * Δ₀ / ε⌋₊
    ∫ ω, ‖gradient (avgObj fij) (alg1OutX fij γ x₀ g₀ T ω)‖ ^ 2
        ∂(alg1OutMeasure hn (hn.trans_le hmn) (div_nonneg n.cast_nonneg m.cast_nonneg)
          ((div_le_one (Nat.cast_pos.mpr (hn.trans_le hmn))).mpr (Nat.cast_le.mpr hmn)) T) ≤ ε ∧
      (n * m : ℝ) + ((T : ℝ) + 1) * ∫ s, (alg1StepGradCost n m s : ℝ)
          ∂(alg1StepPMF hn (hn.trans_le hmn) (div_nonneg n.cast_nonneg m.cast_nonneg)
            ((div_le_one (Nat.cast_pos.mpr (hn.trans_le hmn))).mpr
              (Nat.cast_le.mpr hmn))).toMeasure ≤
        (n * m : ℝ) + 6 * ((n : ℝ) * L + Real.sqrt ((n : ℝ) * (m : ℝ)) * δ₂) * Δ₀ / ε +
          3 * (n : ℝ) := by
  dsimp only
  have hexact := (lyapunovMgeNVal_exact_init hdiff finf
    (stepsizeMgeNMax L δ₂ n ((n : ℝ) / (m : ℝ))) ((n : ℝ) / (m : ℝ)) x₀ hg₀).2
  have hbal := silage_mge_n_complexity_balanced_coin hn hmn hL hε hlow hsmooth hδ₂ hdiff x₀ g₀
  dsimp only at hbal; rw [hexact] at hbal; exact ⟨hbal.1, by linarith [hbal.2]⟩

/-! ### Linear convergence under the Polyak–Łojasiewicz condition -/

/-- Initial Polyak–Łojasiewicz Lyapunov potential `Ψ_PL^0` for SILAGE in the `m ≥ n` regime. -/
def lyapunovPLMgeNVal {d n m : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ p : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (avgObj fij x₀ - ⨅ y, avgObj fij y) +
    (γ * (n : ℝ) / (3 * p)) * ‖tableAvg g₀ - gradient (avgObj fij) x₀‖ ^ 2 +
    (2 * γ / (3 * p)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖g₀ i - gradient (groupObj fij i) x₀‖ ^ 2)

theorem lyapunovPLMgeNVal_def {d n m : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ p : ℝ) : lyapunovPLMgeNVal fij γ p = fun x₀ g₀ ↦ (avgObj fij x₀ - ⨅ y, avgObj fij y) +
      (γ * (n : ℝ) / (3 * p)) * ‖tableAvg g₀ - gradient (avgObj fij) x₀‖ ^ 2 +
      (2 * γ / (3 * p)) * ((n : ℝ)⁻¹ * ∑ i, ‖g₀ i - gradient (groupObj fij i) x₀‖ ^ 2) := by rfl

@[simp] theorem lyapunovPLMgeNVal_apply {d n m : ℕ}
    (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (γ p : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    lyapunovPLMgeNVal fij γ p x₀ g₀ = (avgObj fij x₀ - ⨅ y, avgObj fij y) +
      (γ * (n : ℝ) / (3 * p)) * ‖tableAvg g₀ - gradient (avgObj fij) x₀‖ ^ 2 +
      (2 * γ / (3 * p)) * ((n : ℝ)⁻¹ * ∑ i, ‖g₀ i - gradient (groupObj fij i) x₀‖ ^ 2) := by rfl

/-- Cleared-denominator Polyak–Łojasiewicz linear convergence of SILAGE (`m ≥ n` regime), valid
for all `L ≥ 0` under `γ * (L + δ₂ * √(2 * (n - p) / (n * p))) ≤ 1` and `γ ≤ p / (2 * μ * n)`. -/
theorem silage_mge_n_pl_general {d n m : ℕ} (hn : 0 < n) (hm : 0 < m) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p ≤ 1) {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L δ₂ μ γ : ℝ}
    (hsmooth : IsAvgSmooth fij L) (hδ₂ : IsWithinGroupSimilar fij δ₂) (hPL : IsAvgPL fij μ)
    (hdiff : ∀ i j, Differentiable ℝ (fij i j)) (hγ0 : 0 < γ)
    (hγ1 : γ * (L + δ₂ * Real.sqrt (2 * ((n : ℝ) - p) / ((n : ℝ) * p))) ≤ 1)
    (hγ2 : γ ≤ p / (2 * μ * (n : ℝ))) (x₀ : EuclideanSpace ℝ (Fin d))
    (g₀ : Fin n → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    ∫ ξ, (avgObj fij (alg1IterX fij γ x₀ g₀ ξ T) - ⨅ y, avgObj fij y)
        ∂(alg1TrajMeasure hn hm hp0.le hp1) ≤
      (1 - γ * μ) ^ T * lyapunovPLMgeNVal fij γ p x₀ g₀ := by
  let P := alg1TrajMeasure hn hm hp0.le hp1
  obtain ⟨_, hμ, _⟩ := isAvgPL_iff.mp hPL
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp_ne : p ≠ 0 := hp0.ne'
  have hγμ_half : γ * μ ≤ p / (2 * (n : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_right hγ2 hμ.le
    rwa [show (p / (2 * μ * (n : ℝ))) * μ = p / (2 * (n : ℝ)) by field_simp [hμ.ne', hn0]] at hmul
  have hγμ_lt : γ < 1 / μ := by
    refine (lt_div_iff₀ hμ).mpr ?_
    have hp_le_n : p / (2 * (n : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  let Eglob : ℕ → ℝ := fun t ↦
    ∫ ξ, ‖alg1IterEst fij γ x₀ g₀ ξ t - gradient (avgObj fij) (alg1IterX fij γ x₀ g₀ ξ t)‖ ^ 2 ∂P
  let Eavg : ℕ → ℝ := fun t ↦ ∫ ξ, ((n : ℝ)⁻¹ * ∑ i : Fin n,
    ‖alg1IterTable fij γ x₀ g₀ ξ t i - gradient (groupObj fij i) (alg1IterX fij γ x₀ g₀ ξ t)‖ ^ 2)
    ∂P
  let Ψ : ℕ → ℝ := fun t ↦ ((n : ℝ) / (3 * p)) * Eglob t + (2 / (3 * p)) * Eavg t
  have hEglob_nn : ∀ t, 0 ≤ Eglob t := fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hEavg_nn : ∀ t, 0 ≤ Eavg t := fun _ ↦ integral_nonneg fun _ ↦
    mul_nonneg (inv_nonneg.mpr hn_pos.le) (sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hΨ_nn : ∀ t, 0 ≤ Ψ t := fun t ↦ by
    have := hEglob_nn t; have := hEavg_nn t; dsimp only [Ψ]; positivity
  have hr_nn : 0 ≤ 2 * ((n : ℝ) - p) / ((n : ℝ) * p) := div_nonneg (by linarith) (by positivity)
  have hstep_coeff :
      L / 2 - 1 / (2 * γ) + (γ * ((n : ℝ) - p) / ((n : ℝ) * p)) * δ₂ ^ 2 ≤ 0 := by
    have h := step_coeff_nonpos_of_mul_le_one (isAvgSmooth_iff_lipschitz.mp hsmooth).1
      (isWithinGroupSimilar_iff.mp hδ₂).1 hr_nn hγ0 hγ1
    rwa [show (γ / 2) * (2 * ((n : ℝ) - p) / ((n : ℝ) * p)) * δ₂ ^ 2 =
      (γ * ((n : ℝ) - p) / ((n : ℝ) * p)) * δ₂ ^ 2 by ring] at h
  have hrec : ∀ t, (∫ ξ, avgObj fij (alg1IterX fij γ x₀ g₀ ξ (t + 1)) ∂P) + γ * Ψ (t + 1) ≤
      (∫ ξ, avgObj fij (alg1IterX fij γ x₀ g₀ ξ t) ∂P) -
        (γ / 2) * (∫ ξ, ‖gradient (avgObj fij) (alg1IterX fij γ x₀ g₀ ξ t)‖ ^ 2 ∂P) +
        (1 - γ * μ) * γ * Ψ t + γ * 0 := fun t ↦ by
    have hdesc := inexact_descent_alg1_integral hn hm hp0.le hp1 hsmooth hγ0 x₀ g₀ t
    have hglob_raw := silage_mge_n_global_error_integral hn hm hp0.le hp1 hdiff hδ₂ γ x₀ g₀ t
    have havg_step := silage_mge_n_avg_comp_error_integral hn hm hp0.le hp1 hdiff hδ₂ γ x₀ g₀ t
    have hsum_eq : (∫ ξ, (∑ i : Fin n, ‖alg1IterTable fij γ x₀ g₀ ξ t i -
        gradient (groupObj fij i) (alg1IterX fij γ x₀ g₀ ξ t)‖ ^ 2) ∂P) = (n : ℝ) * Eavg t := by
      dsimp only [Eavg]; rw [integral_const_mul, mul_inv_cancel_left₀ hn0]
    have hglob_step : Eglob (t + 1) ≤ (1 - 2 * p / (n : ℝ)) * Eglob t +
        (p / (n : ℝ) ^ 2) * Eavg t + (((n : ℝ) - p) / (n : ℝ) ^ 2) * δ₂ ^ 2 *
          (∫ ξ, ‖alg1IterX fij γ x₀ g₀ ξ (t + 1) - alg1IterX fij γ x₀ g₀ ξ t‖ ^ 2 ∂P) := by
      dsimp only [P] at hsum_eq; rw [hsum_eq] at hglob_raw
      have hmid : (p / (n : ℝ) ^ 3) * ((n : ℝ) * Eavg t) = (p / (n : ℝ) ^ 2) * Eavg t := by
        field_simp [hn0]
      dsimp only [Eglob, P]; linarith
    let ν := γ * (n : ℝ) / (3 * p); let ρ := 2 * γ / (3 * p)
    have hν_nn : 0 ≤ ν := by positivity
    have hρ_nn : 0 ≤ ρ := by positivity
    have h1 := mul_le_mul_of_nonneg_left hglob_step hν_nn
    have h2 := mul_le_mul_of_nonneg_left havg_step hρ_nn
    have hEstep_nn : 0 ≤
        ∫ ξ, ‖alg1IterX fij γ x₀ g₀ ξ (t + 1) - alg1IterX fij γ x₀ g₀ ξ t‖ ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hc_glob : γ / 2 + ν * (1 - 2 * p / (n : ℝ)) ≤ (1 - γ * μ) * ν := by
      have hid1 : γ / 2 + ν * (1 - 2 * p / (n : ℝ)) = ν - γ / 6 := by
        dsimp only [ν]; field_simp [hn0, hp_ne]; ring
      have hid3 : (p / (2 * (n : ℝ))) * ν = γ / 6 := by
        dsimp only [ν]; field_simp [hn0, hp_ne]; ring
      linarith [mul_le_mul_of_nonneg_right hγμ_half hν_nn]
    have hc_avg : ν * (p / (n : ℝ) ^ 2) + ρ * (1 - p / (n : ℝ)) ≤ (1 - γ * μ) * ρ := by
      rw [show ν * (p / (n : ℝ) ^ 2) + ρ * (1 - p / (n : ℝ)) = (1 - p / (2 * (n : ℝ))) * ρ by
        dsimp only [ν, ρ]; field_simp [hn0, hp_ne]; ring]
      exact mul_le_mul_of_nonneg_right (by linarith) hρ_nn
    have hc_step : (L / 2 - 1 / (2 * γ)) + ν * (((n : ℝ) - p) / (n : ℝ) ^ 2) * δ₂ ^ 2 +
        ρ * (1 - p / (n : ℝ)) * δ₂ ^ 2 ≤ 0 := by
      rwa [show (L / 2 - 1 / (2 * γ)) + ν * (((n : ℝ) - p) / (n : ℝ) ^ 2) * δ₂ ^ 2 +
        ρ * (1 - p / (n : ℝ)) * δ₂ ^ 2 =
        L / 2 - 1 / (2 * γ) + (γ * ((n : ℝ) - p) / ((n : ℝ) * p)) * δ₂ ^ 2 by
        dsimp only [ν, ρ]; field_simp [hn0, hp_ne]; ring]
    rw [show γ * Ψ (t + 1) = ν * Eglob (t + 1) + ρ * Eavg (t + 1) by dsimp only [Ψ, ν, ρ]; ring,
      show (1 - γ * μ) * γ * Ψ t = (1 - γ * μ) * (ν * Eglob t + ρ * Eavg t) by
        dsimp only [Ψ, ν, ρ]; ring]
    have hEg := hEglob_nn t; have hEa := hEavg_nn t
    dsimp only [Eglob, Eavg, P] at h1 h2 hEg hEa hEstep_nn ⊢; nlinarith
  have hmain := good_recursion_pl hPL hΨ_nn le_rfl hγ0 hγμ_lt
    (x := fun t ξ ↦ alg1IterX fij γ x₀ g₀ ξ t) (x₀ := x₀) (fun ξ ↦ alg1IterX_zero fij γ x₀ g₀ ξ)
    (fun t ↦ int_avgObj hn hm hp0.le hp1 fij γ x₀ g₀ t)
    (fun t ↦ int_gradSq hn hm hp0.le hp1 fij γ x₀ g₀ t) hrec T
  have hinit : (avgObj fij x₀ - ⨅ y, avgObj fij y) + γ * Ψ 0 =
      lyapunovPLMgeNVal fij γ p x₀ g₀ := by
    dsimp only [Ψ, Eglob, Eavg]
    simp_rw [alg1IterX_zero, alg1IterTable_zero, alg1IterEst_zero, integral_const]
    simp only [probReal_univ, one_smul, lyapunovPLMgeNVal_apply]; ring
  rwa [hinit, zero_div, add_zero] at hmain

/-- Linear convergence of SILAGE in the `m ≥ n` regime under the global Polyak–Łojasiewicz
condition (`IsAvgPL fij μ`), `L`-smoothness (`L > 0`), within-group `δ₂`-similarity, and stepsize
`0 < γ ≤ min ((L + δ₂ * √(2 * (n - p) / (n * p)))⁻¹) (p / (2 * μ * n))`. -/
theorem silage_mge_n_pl {d n m : ℕ} (hn : 0 < n) (hm : 0 < m) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L δ₂ μ γ : ℝ} (hL : 0 < L)
    (hsmooth : IsAvgSmooth fij L) (hδ₂ : IsWithinGroupSimilar fij δ₂) (hPL : IsAvgPL fij μ)
    (hdiff : ∀ i j, Differentiable ℝ (fij i j)) (hγ0 : 0 < γ)
    (hγ : γ ≤ min ((L + δ₂ * Real.sqrt (2 * ((n : ℝ) - p) / ((n : ℝ) * p)))⁻¹)
      (p / (2 * μ * (n : ℝ))))
    (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    ∫ ξ, (avgObj fij (alg1IterX fij γ x₀ g₀ ξ T) - ⨅ y, avgObj fij y)
        ∂(alg1TrajMeasure hn hm hp0.le hp1) ≤
      (1 - γ * μ) ^ T * lyapunovPLMgeNVal fij γ p x₀ g₀ := by
  have hden_pos : 0 < L + δ₂ * Real.sqrt (2 * ((n : ℝ) - p) / ((n : ℝ) * p)) :=
    add_pos_of_pos_of_nonneg hL (mul_nonneg (isWithinGroupSimilar_iff.mp hδ₂).1
      (Real.sqrt_nonneg _))
  have hγ1_inv : γ ≤ (L + δ₂ * Real.sqrt (2 * ((n : ℝ) - p) / ((n : ℝ) * p)))⁻¹ :=
    hγ.trans (min_le_left _ _)
  rw [← one_div] at hγ1_inv
  exact silage_mge_n_pl_general hn hm hp0 hp1 hsmooth hδ₂ hPL hdiff hγ0
    ((le_div_iff₀ hden_pos).mp hγ1_inv) (hγ.trans (min_le_right _ _)) x₀ g₀ T

end Papers.arxiv_2606_15832
