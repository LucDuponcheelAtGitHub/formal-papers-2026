module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Inês Aniceto, Paolo Arnaudo, Alex
   Ratcliffe, Michał Spaliński, "Analytic approaches to perturbations of strongly coupled
   Yang-Mills plasma", arXiv:2606.12529 (v2), https://arxiv.org/abs/2606.12529. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.GevreyBorel.DirectionalBorel
public import PaperLib.Analysis.Asymptotics.GevreyBorel.BorelSummation
public import PaperLib.Analysis.SpecialFunctions.Airy
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.RpowLaplace
import Mathlib.Tactic

/-!
# Borel-Laplace Resummation, Logarithmic Stokes Discontinuity, and Airy Transseries

Formalization of Section 5.1 and Appendix F of `arXiv:2606.12529v2` under standard Lean axioms:
1. **Section 5.1**: Shifted Borel transform `shiftedBorelTransform`, compatibility with
   `Asymptotics.borelTransform` / `PowerSeries.borelTransform`, Gevrey-1 convergence on
   `‖ξ‖ < A⁻¹`, directional Borel-Laplace resummation `paperBorelLaplace`, logarithmic Stokes
   discontinuity (`tendsto_paperBorelLaplace_log_stokes`), and transseries `Disc` identities.
2. **Appendix F**: Complex and real Airy ODE, transseries coefficients `airyTransCoeff`,
   all-orders ODE cancellation and partial-sum remainder, Gevrey-1 bound (`A = 4/3`), Taylor
   recursion `b_{ℓ+2} = ℓ b_{ℓ-1} + κ₀ b_ℓ` and uniform convergence, normalized `Ai_R`, and
   iterated `(d/dκ)^ℓ` Borel-Laplace derivative identity.

## Source correspondence
- `article.tex` (`arXiv:2606.12529v2`): `\label{boreltransform}`, `\label{eq:recursion-k0}`.
-/

namespace Papers.arxiv_2606_12529

open Complex Filter Finset MeasureTheory Set
open scoped Topology BigOperators ENNReal

public section

/-! ### Section 5.1: Shifted Borel Transform -/

/-- Shifted Borel transform summand `a_n ξ^{n - μ - 1} / Γ(n - μ)`. -/
noncomputable def shiftedBorelTerm (μ : ℂ) (a : ℕ → ℂ) (n : ℕ) (ξ : ℂ) : ℂ :=
  a n * ξ ^ ((n : ℂ) - μ - 1) / Complex.Gamma ((n : ℂ) - μ)
theorem shiftedBorelTerm_def : shiftedBorelTerm = fun (μ : ℂ) (a : ℕ → ℂ) (n : ℕ) (ξ : ℂ) ↦
    a n * ξ ^ ((n : ℂ) - μ - 1) / Complex.Gamma ((n : ℂ) - μ) := by rfl
@[simp] theorem shiftedBorelTerm_apply (μ : ℂ) (a : ℕ → ℂ) (n : ℕ) (ξ : ℂ) :
    shiftedBorelTerm μ a n ξ = a n * ξ ^ ((n : ℂ) - μ - 1) / Complex.Gamma ((n : ℂ) - μ) := by rfl

/-- Shifted Borel transform `ℬ[F](ξ) = ∑_{n=0}^∞ a_n ξ^{n - μ - 1} / Γ(n - μ)`. -/
noncomputable def shiftedBorelTransform (μ : ℂ) (a : ℕ → ℂ) (ξ : ℂ) : ℂ :=
  ∑' n : ℕ, shiftedBorelTerm μ a n ξ
theorem shiftedBorelTransform_def : shiftedBorelTransform = fun (μ : ℂ) (a : ℕ → ℂ) (ξ : ℂ) ↦
    ∑' n : ℕ, shiftedBorelTerm μ a n ξ := by rfl
@[simp] theorem shiftedBorelTransform_apply (μ : ℂ) (a : ℕ → ℂ) (ξ : ℂ) :
    shiftedBorelTransform μ a ξ = ∑' n : ℕ, shiftedBorelTerm μ a n ξ := by rfl

/-- At `μ = -1`, `shiftedBorelTerm (-1) a n ξ` coincides with `a_n ξ^n / n!`. -/
theorem shiftedBorelTerm_neg_one (a : ℕ → ℂ) (n : ℕ) (ξ : ℂ) :
    shiftedBorelTerm (-1) a n ξ = a n * ξ ^ n / (n.factorial : ℂ) := by
  rw [shiftedBorelTerm_apply, show (n : ℂ) - (-1 : ℂ) - 1 = n by ring,
    show (n : ℂ) - (-1 : ℂ) = n + 1 by ring, Complex.cpow_natCast, Complex.Gamma_nat_eq_factorial]

theorem shiftedBorelTransform_neg_one_ofReal (a : ℕ → ℂ) (ξ : ℝ) :
    shiftedBorelTransform (-1) a (ξ : ℂ) = Asymptotics.borelTransform a ξ :=
  (tsum_congr fun n ↦ by
    rw [shiftedBorelTerm_neg_one, Complex.real_smul]; push_cast; ring).trans
    (Asymptotics.borelTransform_apply a ξ).symm

theorem shiftedBorelTransform_neg_one_eq_borelTransformℂ (a : ℕ → ℂ) (ξ : ℂ) :
    shiftedBorelTransform (-1) a ξ = Asymptotics.borelTransformℂ a ξ :=
  (tsum_congr fun n ↦ by rw [shiftedBorelTerm_neg_one]; ring).trans
    (Asymptotics.borelTransformℂ_apply a ξ).symm

theorem shiftedBorelTransform_neg_one_eq_evalAt (a : ℕ → ℂ) (ξ : ℂ) :
    shiftedBorelTransform (-1) a ξ = (PowerSeries.borelTransform (PowerSeries.mk a)).evalAt ξ :=
  (tsum_congr fun n ↦ by
    rw [shiftedBorelTerm_neg_one, PowerSeries.coeff_borelTransform_eq_div, PowerSeries.coeff_mk,
      smul_eq_mul]; ring).trans (PowerSeries.evalAt_def _ _).symm

theorem shiftedBorelTerm_add (μ : ℂ) (a b : ℕ → ℂ) (n : ℕ) (ξ : ℂ) :
    shiftedBorelTerm μ (a + b) n ξ = shiftedBorelTerm μ a n ξ + shiftedBorelTerm μ b n ξ := by
  simp only [shiftedBorelTerm_apply, Pi.add_apply]; ring

theorem shiftedBorelTerm_const_mul (μ c : ℂ) (a : ℕ → ℂ) (n : ℕ) (ξ : ℂ) :
    shiftedBorelTerm μ (fun k ↦ c * a k) n ξ = c * shiftedBorelTerm μ a n ξ := by
  simp only [shiftedBorelTerm_apply]; ring

theorem shiftedBorelTransform_const_mul (μ c : ℂ) (a : ℕ → ℂ) (ξ : ℂ) :
    shiftedBorelTransform μ (fun k ↦ c * a k) ξ = c * shiftedBorelTransform μ a ξ := by
  rw [shiftedBorelTransform_apply, shiftedBorelTransform_apply, ← tsum_mul_left]
  exact tsum_congr fun n ↦ shiftedBorelTerm_const_mul μ c a n ξ

theorem shiftedBorelTransform_add_of_summable {μ : ℂ} {a b : ℕ → ℂ} {ξ : ℂ}
    (ha : Summable (fun n ↦ shiftedBorelTerm μ a n ξ))
    (hb : Summable (fun n ↦ shiftedBorelTerm μ b n ξ)) :
    shiftedBorelTransform μ (a + b) ξ =
      shiftedBorelTransform μ a ξ + shiftedBorelTransform μ b ξ := by
  rw [shiftedBorelTransform_apply, shiftedBorelTransform_apply, shiftedBorelTransform_apply,
    ← ha.tsum_add hb]
  exact tsum_congr fun n ↦ shiftedBorelTerm_add μ a b n ξ

private lemma norm_shiftedBorelTerm_neg_one_le {a : ℕ → ℂ} {C A : ℝ}
    (ha : ∀ n : ℕ, ‖a n‖ ≤ C * A ^ n * (n.factorial : ℝ)) (n : ℕ) (ξ : ℂ) :
    ‖shiftedBorelTerm (-1) a n ξ‖ ≤ C * (A * ‖ξ‖) ^ n := by
  rw [shiftedBorelTerm_neg_one, norm_div, norm_mul, norm_pow, Complex.norm_natCast]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (ha n) (by positivity))
    (by positivity)).trans_eq ?_
  rw [mul_pow]; field_simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero]

/-- Gevrey-1 convergence and geometric bound for `shiftedBorelTransform (-1)` on `‖ξ‖ < A⁻¹`. -/
theorem summable_norm_shiftedBorelTerm_neg_one_of_bound {a : ℕ → ℂ} {C A : ℝ} {ξ : ℂ}
    (hA : 0 < A) (ha : ∀ n : ℕ, ‖a n‖ ≤ C * A ^ n * (n.factorial : ℝ)) (hξ : ‖ξ‖ < A⁻¹) :
    Summable (fun n : ℕ ↦ ‖shiftedBorelTerm (-1) a n ξ‖) ∧
      ‖shiftedBorelTransform (-1) a ξ‖ ≤ C / (1 - A * ‖ξ‖) := by
  have hlt : A * ‖ξ‖ < 1 := (mul_lt_mul_of_pos_left hξ hA).trans_eq (mul_inv_cancel₀ hA.ne')
  have hg : Summable (fun n : ℕ ↦ C * (A * ‖ξ‖) ^ n) :=
    (summable_geometric_of_lt_one (by positivity) hlt).mul_left C
  have hs := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ norm_shiftedBorelTerm_neg_one_le ha n ξ) hg
  refine ⟨hs, (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum
    (fun n ↦ norm_shiftedBorelTerm_neg_one_le ha n ξ) hg).trans_eq ?_)⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hlt, div_eq_mul_inv]

private lemma norm_gamma_shift_ge_factorial (N₀ : ℕ) (μ : ℂ) (hN₀ : ‖μ‖ + 1 ≤ N₀) (m : ℕ) :
    (m.factorial : ℝ) * ‖Complex.Gamma ((N₀ : ℂ) - μ)‖ ≤
      ‖Complex.Gamma (((N₀ + m : ℕ) : ℂ) - μ)‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have htri := norm_sub_norm_le ((N₀ + m : ℕ) : ℂ) μ; rw [Complex.norm_natCast] at htri
    have hstep : (m + 1 : ℝ) ≤ ‖((N₀ + m : ℕ) : ℂ) - μ‖ := by push_cast at htri ⊢; linarith
    have hnz : ((N₀ + m : ℕ) : ℂ) - μ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hstep; linarith
    rw [show ((N₀ + (m + 1) : ℕ) : ℂ) - μ = ((N₀ + m : ℕ) : ℂ) - μ + 1 by push_cast; ring,
      Complex.Gamma_add_one _ hnz, norm_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, mul_assoc]
    exact mul_le_mul hstep ih (by positivity) (norm_nonneg _)

private lemma factorial_add_le_pow_mul_factorial (N₀ m : ℕ) :
    ((N₀ + m).factorial : ℝ) ≤ (N₀ + m : ℝ) ^ N₀ * (m.factorial : ℝ) := by
  induction N₀ with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_right_comm, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      pow_succ', mul_assoc]
    exact mul_le_mul (by push_cast; linarith) (ih.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by push_cast; linarith) k) (by positivity)))
      (by positivity) (by positivity)

/-- General Gevrey-1 convergence of `shiftedBorelTransform μ a ξ` on `‖ξ‖ < A⁻¹`. -/
theorem summable_norm_shiftedBorelTerm_of_bound (μ : ℂ) {a : ℕ → ℂ} {C A : ℝ} {ξ : ℂ}
    (hA : 0 < A) (ha : ∀ n : ℕ, ‖a n‖ ≤ C * A ^ n * (n.factorial : ℝ)) (hξ : ‖ξ‖ < A⁻¹) :
    Summable (fun n : ℕ ↦ ‖shiftedBorelTerm μ a n ξ‖) := by
  by_cases hξ0 : ξ = 0
  · subst hξ0; let N₀ := Nat.ceil (‖μ‖ + 2); have := Nat.le_ceil (‖μ‖ + 2)
    rw [← summable_nat_add_iff N₀]; refine summable_zero.congr fun m ↦ Eq.symm ?_
    have hne : (m : ℂ) + (N₀ : ℂ) - μ - 1 ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0; simp at hre; linarith [Complex.re_le_norm μ]
    simp [shiftedBorelTerm_apply, Complex.zero_cpow hne]
  · let N₀ := Nat.ceil (‖μ‖ + 1); have hN₀ : ‖μ‖ + 1 ≤ (N₀ : ℝ) := Nat.le_ceil _
    have hG : 0 < ‖Complex.Gamma ((N₀ : ℂ) - μ)‖ := norm_pos_iff.mpr
      (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith [Complex.re_le_norm μ]))
    let r := A * ‖ξ‖
    have hr1 : r < 1 := (mul_lt_mul_of_pos_left hξ hA).trans_eq (mul_inv_cancel₀ hA.ne')
    have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (ha 0)
    let D := C * A ^ N₀ * ‖ξ ^ ((N₀ : ℂ) - μ - 1)‖ / ‖Complex.Gamma ((N₀ : ℂ) - μ)‖
    have hrn : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg (by positivity)]
    have hg_sum : Summable (fun m : ℕ ↦ D * (N₀ + m : ℝ) ^ N₀ * r ^ m) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
        (((summable_geometric_of_lt_one (by positivity) hr1).mul_left
          (D * (2 * (N₀ : ℝ)) ^ N₀)).add ((summable_pow_mul_geometric_of_norm_lt_one N₀
            hrn).mul_left (D * 2 ^ N₀)))
      have hpow : (N₀ + m : ℝ) ^ N₀ ≤ (2 * (N₀ : ℝ)) ^ N₀ + 2 ^ N₀ * (m : ℝ) ^ N₀ := by
        rcases le_total (N₀ : ℝ) m with h | h
        · exact ((pow_le_pow_left₀ (by positivity) (by linarith) N₀).trans_eq
            (mul_pow 2 _ _)).trans (le_add_of_nonneg_left (by positivity))
        · exact (pow_le_pow_left₀ (by positivity) (by linarith) N₀).trans
            (le_add_of_nonneg_right (by positivity))
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity))
        (by positivity)).trans_eq (by ring)
    rw [← summable_nat_add_iff N₀]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hg_sum
    have hexp : ξ ^ (((N₀ + m : ℕ) : ℂ) - μ - 1) = ξ ^ ((N₀ : ℂ) - μ - 1) * ξ ^ m := by
      rw [show ((N₀ + m : ℕ) : ℂ) - μ - 1 = ((N₀ : ℂ) - μ - 1) + m by push_cast; ring,
        Complex.cpow_add _ _ hξ0, Complex.cpow_natCast]
    have hnum : ‖a (N₀ + m)‖ * ‖ξ ^ (((N₀ + m : ℕ) : ℂ) - μ - 1)‖ ≤ C * A ^ N₀ *
        (N₀ + m : ℝ) ^ N₀ * (m.factorial : ℝ) * ‖ξ ^ ((N₀ : ℂ) - μ - 1)‖ * r ^ m := by
      have h1 := (ha (N₀ + m)).trans (mul_le_mul_of_nonneg_left
        (factorial_add_le_pow_mul_factorial N₀ m) (by positivity))
      rw [hexp, norm_mul, norm_pow]
      exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq
        (by rw [pow_add, mul_pow]; ring)
    rw [add_comm m N₀, shiftedBorelTerm_apply, norm_div, norm_mul]
    exact (div_le_div₀ (by positivity) hnum (by positivity)
      (norm_gamma_shift_ge_factorial N₀ μ hN₀ m)).trans_eq
      (by dsimp [D]; field_simp [Nat.cast_ne_zero.mpr m.factorial_ne_zero, hG.ne'])

theorem summable_shiftedBorelTerm_of_bound (μ : ℂ) {a : ℕ → ℂ} {C A : ℝ} {ξ : ℂ}
    (hA : 0 < A) (ha : ∀ n : ℕ, ‖a n‖ ≤ C * A ^ n * (n.factorial : ℝ)) (hξ : ‖ξ‖ < A⁻¹) :
    Summable (fun n : ℕ ↦ shiftedBorelTerm μ a n ξ) :=
  (summable_norm_shiftedBorelTerm_of_bound μ hA ha hξ).of_norm

theorem shiftedBorelTransform_add_of_bound (μ : ℂ) {a b : ℕ → ℂ} {C₁ C₂ A₁ A₂ : ℝ} {ξ : ℂ}
    (hA₁ : 0 < A₁) (ha : ∀ n : ℕ, ‖a n‖ ≤ C₁ * A₁ ^ n * (n.factorial : ℝ)) (hξ₁ : ‖ξ‖ < A₁⁻¹)
    (hA₂ : 0 < A₂) (hb : ∀ n : ℕ, ‖b n‖ ≤ C₂ * A₂ ^ n * (n.factorial : ℝ)) (hξ₂ : ‖ξ‖ < A₂⁻¹) :
    shiftedBorelTransform μ (a + b) ξ =
      shiftedBorelTransform μ a ξ + shiftedBorelTransform μ b ξ :=
  shiftedBorelTransform_add_of_summable (summable_shiftedBorelTerm_of_bound μ hA₁ ha hξ₁)
    (summable_shiftedBorelTerm_of_bound μ hA₂ hb hξ₂)

/-! ### Section 5.1: Lateral Borel-Laplace Resummation -/

private lemma cexp_neg_I_mul (α : ℝ) :
    Complex.exp (-Complex.I * (α : ℂ)) = Complex.exp (((-α : ℝ) : ℂ) * Complex.I) := by
  congr 1; push_cast; ring

private lemma integrableOn_exp_neg_mul_of_bound {g : ℝ → ℂ} {w : ℂ} {M σ : ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hbd : ∀ t : ℝ, 0 ≤ t → ‖g t‖ ≤ M * Real.exp (σ * t)) (hw : σ < w.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-w * (t : ℂ)) * g t) (Ioi 0) volume := by
  have hM0 : 0 ≤ M := by simpa using (norm_nonneg _).trans (hbd 0 le_rfl)
  refine ((integrableOn_exp_mul_Ioi (neg_neg_of_pos (sub_pos.mpr hw)) 0).const_mul M).mono'
    ((by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (-w * (t : ℂ))).aestronglyMeasurable.mul hg) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [norm_mul, Complex.norm_exp,
    show (-w * (t : ℂ)).re = -w.re * t by rw [Complex.re_mul_ofReal, Complex.neg_re]]
  exact (mul_le_mul_of_nonneg_left (hbd t ht.le) (Real.exp_pos _).le).trans_eq
    (by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring)

private lemma integrableOn_mul_exp_neg (c r : ℝ) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ c * t * Real.exp (-(r * t))) (Ioi 0) volume :=
  IntegrableOn.congr_fun ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := r)
    zero_lt_two hr).const_mul c) (fun t _ ↦ by
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, mul_assoc]) measurableSet_Ioi

/-- Directional Borel-Laplace resummation along ray `-θ`. -/
noncomputable def paperBorelLaplace (B : ℂ → ℂ) (θ : ℝ) (x : ℂ) : ℂ :=
  Complex.exp (-Complex.I * (θ : ℂ)) * ∫ t in Set.Ioi (0 : ℝ),
    Complex.exp (-x * (t : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))) *
      B ((t : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)))
theorem paperBorelLaplace_def : paperBorelLaplace = fun (B : ℂ → ℂ) (θ : ℝ) (x : ℂ) ↦
    Complex.exp (-Complex.I * (θ : ℂ)) * ∫ t in Set.Ioi (0 : ℝ),
      Complex.exp (-x * (t : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))) *
        B ((t : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))) := by rfl
@[simp] theorem paperBorelLaplace_apply (B : ℂ → ℂ) (θ : ℝ) (x : ℂ) :
    paperBorelLaplace B θ x = Complex.exp (-Complex.I * (θ : ℂ)) *
      ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-x * (t : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))) *
        B ((t : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))) := by rfl

theorem paperBorelLaplace_eq_inv_mul_directionalBorelSum (B : ℂ → ℂ) (θ : ℝ) {x : ℂ}
    (hx : x ≠ 0) :
    paperBorelLaplace B θ x = x⁻¹ * Asymptotics.directionalBorelSum B (-θ) x⁻¹ := by
  rw [paperBorelLaplace_apply, Asymptotics.directionalBorelSum_apply, smul_eq_mul,
    ← cexp_neg_I_mul θ]
  have hI : ∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (-x * (t : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))) *
          B ((t : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))) =
      ∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (-((t : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) / x⁻¹)) *
          B ((t : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      rw [div_inv_eq_mul, show -x * (t : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) =
        -((t : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) * x) by ring]
  rw [hI, div_inv_eq_mul, ← mul_assoc, ← mul_assoc]; congr 1; field_simp [hx]

theorem mul_paperBorelLaplace_eq_directionalBorelSum (B : ℂ → ℂ) (θ : ℝ) {x : ℂ} (hx : x ≠ 0) :
    x * paperBorelLaplace B θ x = Asymptotics.directionalBorelSum B (-θ) x⁻¹ := by
  rw [paperBorelLaplace_eq_inv_mul_directionalBorelSum B θ hx, ← mul_assoc,
    mul_inv_cancel₀ hx, one_mul]

/-- Bochner integrability on `(0, ∞)` of the `paperBorelLaplace` integrand. -/
theorem integrableOn_paperBorelLaplace_integrand {B : ℂ → ℂ} {θ M σ : ℝ} {x : ℂ}
    (hB_meas : AEStronglyMeasurable
      (fun t : ℝ ↦ B ((t : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)))) (volume.restrict (Ioi 0)))
    (hB_exp : ∀ t : ℝ, 0 ≤ t →
      ‖B ((t : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)))‖ ≤ M * Real.exp (σ * t))
    (hx_re : σ < (x * Complex.exp (-Complex.I * (θ : ℂ))).re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-x * (t : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))) *
      B ((t : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)))) (Ioi 0) volume :=
  (integrableOn_exp_neg_mul_of_bound hB_meas hB_exp hx_re).congr_fun
    (fun t _ ↦ by rw [show -x * (t : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) =
      -(x * Complex.exp (-Complex.I * (θ : ℂ))) * (t : ℂ) by ring]) measurableSet_Ioi

/-- Holomorphy of `paperBorelLaplace B θ` on `{x : ℂ | σ < (x * exp(-iθ)).re}`. -/
theorem differentiableOn_paperBorelLaplace {B : ℂ → ℂ} {θ M σ : ℝ}
    (hB_meas : AEStronglyMeasurable
      (fun t : ℝ ↦ B ((t : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)))) (volume.restrict (Ioi 0)))
    (hB_exp : ∀ t : ℝ, 0 ≤ t →
      ‖B ((t : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)))‖ ≤ M * Real.exp (σ * t)) :
    DifferentiableOn ℂ (paperBorelLaplace B θ)
      {x : ℂ | σ < (x * Complex.exp (-Complex.I * (θ : ℂ))).re} := by
  let u := Complex.exp (-Complex.I * (θ : ℂ))
  have hu : ‖u‖ = 1 := by
    dsimp [u]; rw [cexp_neg_I_mul]; exact Complex.norm_exp_ofReal_mul_I (-θ)
  have hM0 : 0 ≤ M := by simpa using (norm_nonneg _).trans (hB_exp 0 le_rfl)
  intro x₀ hx₀
  let r := ((x₀ * u).re - σ) / 2; have hr : 0 < r := half_pos (sub_pos.mpr hx₀)
  let F' : ℂ → ℝ → ℂ := fun x t ↦ -((t : ℂ) * u) * Complex.exp (-x * (t : ℂ) * u) * B ((t : ℂ) * u)
  have hbd : ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ x ∈ Metric.ball x₀ r,
      ‖F' x t‖ ≤ M * t * Real.exp (-(r * t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) x hx
    have hd : |((x - x₀) * u).re| < r := (Complex.abs_re_le_norm _).trans_lt
      (by simpa [norm_mul, hu] using mem_ball_iff_norm.mp hx)
    have hre_gt : σ + r < (x * u).re := by
      have : ((x - x₀) * u).re = (x * u).re - (x₀ * u).re := by rw [sub_mul, Complex.sub_re]
      linarith [(abs_lt.mp hd).1, show σ + r = (x₀ * u).re - r by dsimp [r]; ring]
    have hre : (-x * (t : ℂ) * u).re = -(x * u).re * t := by
      rw [show -x * (t : ℂ) * u = -(x * u) * (t : ℂ) by ring,
        Complex.re_mul_ofReal, Complex.neg_re]
    have hexp : Real.exp (-(x * u).re * t) * Real.exp (σ * t) ≤ Real.exp (-(r * t)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [ht.le])
    dsimp [F']; rw [norm_mul, norm_mul, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht, hu, mul_one, Complex.norm_exp, hre]
    exact (mul_le_mul_of_nonneg_left (hB_exp t ht.le) (by positivity)).trans
      (by rw [show t * Real.exp (-(x * u).re * t) * (M * Real.exp (σ * t)) =
        M * t * (Real.exp (-(x * u).re * t) * Real.exp (σ * t)) by ring]; gcongr)
  exact ((hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds x₀ hr)
    (Eventually.of_forall fun x ↦ (by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (-x * (t : ℂ) * u)).aestronglyMeasurable.mul hB_meas)
    (integrableOn_paperBorelLaplace_integrand hB_meas hB_exp hx₀)
    ((by fun_prop : Continuous fun t : ℝ ↦
      -((t : ℂ) * u) * Complex.exp (-x₀ * (t : ℂ) * u)).aestronglyMeasurable.mul hB_meas)
    hbd (integrableOn_mul_exp_neg M r hr) (Eventually.of_forall fun t x _ ↦
      ((((hasDerivAt_id' x).neg.mul_const (t : ℂ)).mul_const u).cexp.mul_const
        (B ((t : ℂ) * u))).congr_deriv (by dsimp [F']; ring))).2.const_mul
    u).differentiableAt.differentiableWithinAt

theorem paperBorelLaplace_add {B₁ B₂ : ℂ → ℂ} {θ : ℝ} {x : ℂ}
    (h₁ : IntegrableOn (fun t : ℝ ↦
      Complex.exp (-x * (t : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))) *
        B₁ ((t : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)))) (Ioi 0))
    (h₂ : IntegrableOn (fun t : ℝ ↦
      Complex.exp (-x * (t : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))) *
        B₂ ((t : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)))) (Ioi 0)) :
    paperBorelLaplace (B₁ + B₂) θ x = paperBorelLaplace B₁ θ x + paperBorelLaplace B₂ θ x := by
  simp only [paperBorelLaplace_apply, Pi.add_apply, mul_add]; rw [integral_add h₁ h₂, mul_add]

theorem paperBorelLaplace_const_mul (c : ℂ) (B : ℂ → ℂ) (θ : ℝ) (x : ℂ) :
    paperBorelLaplace (fun ξ ↦ c * B ξ) θ x = c * paperBorelLaplace B θ x := by
  simp only [paperBorelLaplace_apply]
  rw [show (fun t : ℝ ↦ Complex.exp (-x * (t : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))) *
      (c * B ((t : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))))) = fun t : ℝ ↦
      c * (Complex.exp (-x * (t : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))) *
        B ((t : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)))) from funext fun _ ↦ by ring,
    integral_const_mul]; ring

theorem paperBorelLaplace_eq_of_analytic_sector {B : ℂ → ℂ} {U : Set ℂ} {θ₁ θ₂ M σ : ℝ} {x : ℂ}
    (hθ : θ₁ ≤ θ₂) (hU_open : IsOpen U)
    (hsector : ∀ t : ℝ, 0 ≤ t → ∀ α ∈ Icc (-θ₂) (-θ₁),
      (t : ℂ) * Complex.exp ((α : ℂ) * Complex.I) ∈ U)
    (hB_diff : DifferentiableOn ℂ B U)
    (hB_exp : ∀ t : ℝ, 0 ≤ t → ∀ α ∈ Icc (-θ₂) (-θ₁),
      ‖B ((t : ℂ) * Complex.exp ((α : ℂ) * Complex.I))‖ ≤ M * Real.exp (σ * t))
    (hx₀ : x ≠ 0)
    (hx_re : ∀ α ∈ Icc (-θ₂) (-θ₁), σ < (x * Complex.exp ((α : ℂ) * Complex.I)).re) :
    paperBorelLaplace B θ₁ x = paperBorelLaplace B θ₂ x := by
  rw [paperBorelLaplace_eq_inv_mul_directionalBorelSum B θ₁ hx₀,
    paperBorelLaplace_eq_inv_mul_directionalBorelSum B θ₂ hx₀]
  congr 1; symm
  refine Asymptotics.directionalBorelSum_eq_of_analytic_sector (neg_le_neg hθ) hU_open
    hsector hB_diff hB_exp (inv_ne_zero hx₀) fun α hα ↦ ?_
  simpa [div_inv_eq_mul, mul_comm x] using hx_re α hα

theorem paperBorelLaplace_lateral_eq_of_analytic_sector {B : ℂ → ℂ} {U : Set ℂ} {θ ε M σ : ℝ}
    {x : ℂ} (hε : 0 ≤ ε) (hU_open : IsOpen U)
    (hsector : ∀ t : ℝ, 0 ≤ t → ∀ α ∈ Icc (-(θ + ε)) (-(θ - ε)),
      (t : ℂ) * Complex.exp ((α : ℂ) * Complex.I) ∈ U)
    (hB_diff : DifferentiableOn ℂ B U)
    (hB_exp : ∀ t : ℝ, 0 ≤ t → ∀ α ∈ Icc (-(θ + ε)) (-(θ - ε)),
      ‖B ((t : ℂ) * Complex.exp ((α : ℂ) * Complex.I))‖ ≤ M * Real.exp (σ * t))
    (hx₀ : x ≠ 0)
    (hx_re : ∀ α ∈ Icc (-(θ + ε)) (-(θ - ε)), σ < (x * Complex.exp ((α : ℂ) * Complex.I)).re) :
    paperBorelLaplace B (θ + ε) x = paperBorelLaplace B (θ - ε) x :=
  (paperBorelLaplace_eq_of_analytic_sector (by linarith : θ - ε ≤ θ + ε) hU_open hsector
    hB_diff hB_exp hx₀ hx_re).symm


/-! ### Section 5.1: Logarithmic Borel Singularity, Stokes Jump, and Formal Transseries -/

/-- Logarithmic Borel-plane singularity model near `ξ_* = r_* u` along ray direction `u`:
`B_log(ξ) = (1 / (2πi)) B_G(ξ - ξ_*) log(-u⁻¹ (ξ - ξ_*)) + reg(ξ)` (line 1077). -/
noncomputable def logBorelModel (u ξStar : ℂ) (B_G reg : ℂ → ℂ) (ξ : ℂ) : ℂ :=
  (1 / (2 * Real.pi * Complex.I)) * B_G (ξ - ξStar) * Complex.log (-u⁻¹ * (ξ - ξStar)) + reg ξ
theorem logBorelModel_def : logBorelModel = fun u ξStar B_G reg ξ ↦
    (1 / (2 * Real.pi * Complex.I)) * B_G (ξ - ξStar) * Complex.log (-u⁻¹ * (ξ - ξStar)) +
      reg ξ := by rfl
@[simp] theorem logBorelModel_apply (u ξStar : ℂ) (B_G reg : ℂ → ℂ) (ξ : ℂ) :
    logBorelModel u ξStar B_G reg ξ = (1 / (2 * Real.pi * Complex.I)) * B_G (ξ - ξStar) *
    Complex.log (-u⁻¹ * (ξ - ξStar)) + reg ξ := by rfl

private noncomputable def logSingPart (u ξStar : ℂ) (B_G : ℂ → ℂ) (ξ : ℂ) : ℂ :=
  (1 / (2 * Real.pi * Complex.I)) * B_G (ξ - ξStar) * Complex.log (-u⁻¹ * (ξ - ξStar))

private noncomputable def logRayDom (rStar M_G δre t : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * M_G * (Real.exp (-δre * t) * (Real.pi + |Real.log rStar| + rStar + t) +
    if t ≤ 2 * rStar then |Real.log (|t - rStar|)| else 0)

private lemma norm_sub_exp_ge_abs_sub {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (η : ℝ) :
    |t - r| ≤ ‖(r : ℂ) - (t : ℂ) * Complex.exp ((η : ℂ) * Complex.I)‖ := by
  have hsq : ‖(r : ℂ) - (t : ℂ) * Complex.exp ((η : ℂ) * Complex.I)‖ ^ 2 =
      r ^ 2 - 2 * r * t * Real.cos η + t ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    nlinarith [Real.sin_sq_add_cos_sq η]
  exact abs_le_of_sq_le_sq
    (by rw [hsq]; nlinarith [mul_nonneg hr ht, Real.cos_le_one η]) (norm_nonneg _)

private lemma clog_sub_neg_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    Complex.log z = Complex.log (-z) + Real.pi * Complex.I := by
  have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  have hm := (Complex.log_mul_eq_add_log_iff (by norm_num : (-1 : ℂ) ≠ 0)
    (neg_ne_zero.mpr hz0)).mpr (by rw [Complex.arg_neg_one]; exact
      ⟨by linarith [Real.pi_pos, Complex.neg_pi_lt_arg (-z)],
       by linarith [Complex.arg_neg_iff.mpr (by rw [Complex.neg_im]; linarith : (-z).im < 0)]⟩)
  rw [show (-1 : ℂ) * (-z) = z by ring, Complex.log_neg_one] at hm; rw [hm, add_comm]

private lemma clog_sub_neg_of_im_neg {z : ℂ} (hz : z.im < 0) :
    Complex.log z = Complex.log (-z) - Real.pi * Complex.I := by
  have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  have hm := (Complex.log_mul_eq_add_log_iff (by norm_num : (-1 : ℂ) ≠ 0) hz0).mpr (by
    rw [Complex.arg_neg_one]; exact ⟨by linarith [Real.pi_pos, Complex.neg_pi_lt_arg z],
      by linarith [Complex.arg_neg_iff.mpr hz]⟩)
  rw [show (-1 : ℂ) * z = -z by ring, Complex.log_neg_one] at hm; linear_combination -hm

private lemma tendsto_clog_ray_diff_gt {r t : ℝ} (ht : r < t) (hr : 0 < r) :
    Tendsto (fun ε : ℝ ↦ Complex.log ((r : ℂ) - (t : ℂ) * Complex.exp (((-ε : ℝ) : ℂ) *
        Complex.I)) - Complex.log ((r : ℂ) - (t : ℂ) * Complex.exp ((ε : ℂ) * Complex.I)))
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * Real.pi * Complex.I)) := by
  have hcont :=
    _root_.continuousAt_clog (x := ((t - r : ℝ) : ℂ)) (Or.inl (by simp [sub_pos.mpr ht]))
  have ht_lim (c : ℝ) : Tendsto (fun ε : ℝ ↦
      (t : ℂ) * Complex.exp (((c * ε : ℝ) : ℂ) * Complex.I) - (r : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 ((t - r : ℝ) : ℂ)) := by
    simpa [Complex.ofReal_sub] using ((by fun_prop : Continuous fun ε : ℝ ↦ (t : ℂ) *
      Complex.exp (((c * ε : ℝ) : ℂ) * Complex.I) - (r : ℂ)).tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun ε : ℝ ↦
      (Complex.log ((t : ℂ) * Complex.exp (((-ε : ℝ) : ℂ) * Complex.I) - (r : ℂ)) +
        Real.pi * Complex.I) -
      (Complex.log ((t : ℂ) * Complex.exp ((ε : ℂ) * Complex.I) - (r : ℂ)) -
        Real.pi * Complex.I)) (𝓝[>] (0 : ℝ)) (𝓝 (2 * Real.pi * Complex.I)) := by
    rw [show (2 * Real.pi * Complex.I : ℂ) = (Complex.log ((t - r : ℝ) : ℂ) + Real.pi * Complex.I) -
      (Complex.log ((t - r : ℝ) : ℂ) - Real.pi * Complex.I) by ring]
    exact ((hcont.tendsto.comp (by simpa using ht_lim (-1))).add tendsto_const_nhds).sub
      ((hcont.tendsto.comp (by simpa using ht_lim 1)).sub tendsto_const_nhds)
  refine hlim.congr' (Eventually.mono (Ioo_mem_nhdsGT Real.pi_pos) fun ε hε ↦ ?_)
  have hsin := Real.sin_pos_of_pos_of_lt_pi hε.1 hε.2
  have him1 : 0 < ((r : ℂ) - (t : ℂ) * Complex.exp (((-ε : ℝ) : ℂ) * Complex.I)).im := by
    rw [Complex.sub_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_im, Complex.ofReal_re,
      Complex.exp_ofReal_mul_I_im, Real.sin_neg]; nlinarith [mul_pos (hr.trans ht) hsin]
  have him2 : ((r : ℂ) - (t : ℂ) * Complex.exp ((ε : ℂ) * Complex.I)).im < 0 := by
    rw [Complex.sub_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_im, Complex.ofReal_re,
      Complex.exp_ofReal_mul_I_im]; nlinarith [mul_pos (hr.trans ht) hsin]
  dsimp only; rw [clog_sub_neg_of_im_pos him1, clog_sub_neg_of_im_neg him2]; simp [neg_sub]

private lemma integrableOn_abs_log_abs_sub (r : ℝ) :
    IntegrableOn (fun t : ℝ ↦ |Real.log (|t - r|)|) (Ioc 0 (2 * r)) volume := by
  by_cases hr : 0 ≤ r
  · have ht : IntervalIntegrable (fun t : ℝ ↦ Real.log (t - r)) volume 0 (2 * r) := by
      rw [two_mul]; simpa [show (0 : ℝ) - r = -r by ring, show r + r - r = r by ring] using
        (intervalIntegral.intervalIntegrable_log' (a := -r) (b := r)).comp_sub_right r
    exact ht.abs.1.congr_fun (fun t _ ↦ by simp [Real.log_abs]) measurableSet_Ioc
  · rw [Set.Ioc_eq_empty (by linarith)]; exact integrableOn_empty

private lemma norm_clog_ray_le {r t : ℝ} (ht : 0 < t) (htne : t ≠ r) (hr : 0 < r) (η : ℝ) :
    ‖Complex.log ((r : ℂ) - (t : ℂ) * Complex.exp ((η : ℂ) * Complex.I))‖ ≤
      Real.pi + |Real.log r| + r + t + (if t ≤ 2 * r then |Real.log (|t - r|)| else 0) := by
  let w : ℂ := (r : ℂ) - (t : ℂ) * Complex.exp ((η : ℂ) * Complex.I)
  have hw_lo : |t - r| ≤ ‖w‖ := norm_sub_exp_ge_abs_sub hr.le ht.le η
  have htr : 0 < |t - r| := abs_pos.mpr (sub_ne_zero.mpr htne)
  have hw_pos : 0 < ‖w‖ := htr.trans_le hw_lo
  have hw_hi : ‖w‖ ≤ r + t := (norm_sub_le _ _).trans_eq (by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_real,
      Real.norm_of_nonneg ht.le, Complex.norm_exp_ofReal_mul_I, mul_one])
  have hlog : ‖Complex.log w‖ ≤ |Real.log ‖w‖| + Real.pi := by
    have hri := (Complex.re_add_im (Complex.log w)).symm; rw [Complex.log_re, Complex.log_im] at hri
    exact (hri ▸ norm_add_le _ _).trans (by
      simpa [Complex.norm_real, Real.norm_eq_abs] using Complex.abs_arg_le_pi w)
  have hrl : |Real.log ‖w‖| ≤
      |Real.log r| + r + t + (if t ≤ 2 * r then |Real.log (|t - r|)| else 0) := by
    rcases le_or_gt 1 ‖w‖ with hw1 | hw1
    · rw [abs_of_nonneg (Real.log_nonneg hw1)]
      have : 0 ≤ |Real.log r| + (if t ≤ 2 * r then |Real.log (|t - r|)| else 0) := by
        split_ifs <;> positivity
      linarith [Real.log_le_sub_one_of_pos hw_pos]
    · rw [abs_of_neg (Real.log_neg hw_pos hw1)]
      by_cases ht2 : t ≤ 2 * r
      · rw [ite_eq_left_iff.mpr fun h ↦ (h ht2).elim]
        have : -Real.log ‖w‖ ≤ |Real.log (|t - r|)| := by
          rw [abs_of_neg ((Real.log_le_log htr hw_lo).trans_lt (Real.log_neg hw_pos hw1))]
          linarith [Real.log_le_log htr hw_lo]
        linarith [show 0 ≤ |Real.log r| + r + t by positivity]
      · rw [ite_eq_right_iff.mpr fun h ↦ (ht2 h).elim]
        have htr_r : r < |t - r| := by rw [abs_of_pos (by linarith)]; linarith
        have : -Real.log ‖w‖ ≤ |Real.log r| := by
          rw [abs_of_neg ((Real.log_le_log hr (htr_r.le.trans hw_lo)).trans_lt
            (Real.log_neg hw_pos hw1))]
          linarith [Real.log_le_log hr (htr_r.le.trans hw_lo)]
        linarith [show 0 ≤ r + t by positivity]
  linarith

private lemma log_ray_arg_eq (θ rStar t η : ℝ) :
    -(Complex.exp (-Complex.I * (θ : ℂ)))⁻¹ *
        ((t : ℂ) * Complex.exp (-Complex.I * ((θ + η : ℝ) : ℂ)) -
          (rStar : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))) =
      (rStar : ℂ) - (t : ℂ) * Complex.exp (((-η : ℝ) : ℂ) * Complex.I) := by
  have h1 := inv_mul_cancel₀ (Complex.exp_ne_zero (-Complex.I * (θ : ℂ)))
  have h2 : (Complex.exp (-Complex.I * (θ : ℂ)))⁻¹ *
      Complex.exp (-Complex.I * ((θ + η : ℝ) : ℂ)) = Complex.exp (((-η : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_neg, ← Complex.exp_add]; congr 2; push_cast; ring
  linear_combination (rStar : ℂ) * h1 - (t : ℂ) * h2

private lemma log_ray_integrable_and_bound {θ rStar ε₀ M_G σ δre : ℝ} {U_G : Set ℂ}
    {B_G : ℂ → ℂ} {x : ℂ} (hrStar : 0 < rStar) (hδre : 0 < δre) (hMG0 : 0 ≤ M_G)
    (hsec_G : ∀ t : ℝ, 0 ≤ t → ∀ α ∈ Icc (-(θ + ε₀)) (-(θ - ε₀)),
      (t : ℂ) * Complex.exp ((α : ℂ) * Complex.I) -
        (rStar : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) ∈ U_G)
    (hBG_diff : DifferentiableOn ℂ B_G U_G)
    (hBG_exp : ∀ t : ℝ, 0 ≤ t → ∀ α ∈ Icc (-(θ + ε₀)) (-(θ - ε₀)),
      ‖B_G ((t : ℂ) * Complex.exp ((α : ℂ) * Complex.I) -
        (rStar : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)))‖ ≤ M_G * Real.exp (σ * t))
    (hbound_int : IntegrableOn (logRayDom rStar M_G δre) (Ioi (0 : ℝ)) volume)
    {η : ℝ} (hη_ne : 0 < |η|) (hη_pi : |η| < Real.pi)
    (hη_mem : -(θ + η) ∈ Icc (-(θ + ε₀)) (-(θ - ε₀)))
    (hre_bd : σ + δre < (x * Complex.exp (((-(θ + η) : ℝ) : ℂ) * Complex.I)).re) :
    let u := Complex.exp (-Complex.I * (θ : ℂ)); let ξStar := (rStar : ℂ) * u
    let uη := Complex.exp (-Complex.I * ((θ + η : ℝ) : ℂ))
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-x * (t : ℂ) * uη) *
      logSingPart u ξStar B_G ((t : ℂ) * uη)) (Ioi (0 : ℝ)) volume ∧
    ∀ᵐ t : ℝ ∂volume.restrict (Ioi (0 : ℝ)),
      ‖uη * Complex.exp (-x * (t : ℂ) * uη) * logSingPart u ξStar B_G ((t : ℂ) * uη)‖ ≤
        logRayDom rStar M_G δre t := by
  intro u ξStar uη
  have huη_eq : uη = Complex.exp (((-(θ + η) : ℝ) : ℂ) * Complex.I) := cexp_neg_I_mul (θ + η)
  have huη_norm : ‖uη‖ = 1 := by rw [huη_eq]; exact Complex.norm_exp_ofReal_mul_I _
  have hlog_cont : ContinuousOn (fun t : ℝ ↦
      Complex.log (-u⁻¹ * ((t : ℂ) * uη - ξStar))) (Ioi (0 : ℝ)) := fun t (ht : 0 < t) ↦ by
    simp_rw [show ∀ s : ℝ, -u⁻¹ * ((s : ℂ) * uη - ξStar) =
      (rStar : ℂ) - (s : ℂ) * Complex.exp (((-η : ℝ) : ℂ) * Complex.I) from
      fun s ↦ log_ray_arg_eq θ rStar s η]
    have hsin : Real.sin (-η) ≠ 0 := by
      have hsp := (Real.sin_pos_of_pos_of_lt_pi hη_ne hη_pi).ne'
      rcases lt_or_gt_of_ne (abs_pos.mp hη_ne) with hlt | hgt
      · rwa [abs_of_neg hlt] at hsp
      · rw [Real.sin_neg, abs_of_pos hgt] at *; exact neg_ne_zero.mpr hsp
    have hsp : (rStar : ℂ) - (t : ℂ) * Complex.exp (((-η : ℝ) : ℂ) * Complex.I) ∈
        Complex.slitPlane := Or.inr (by
      rw [Complex.sub_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_im, Complex.ofReal_re,
        Complex.exp_ofReal_mul_I_im, zero_mul, add_zero, zero_sub, neg_ne_zero]
      exact mul_ne_zero ht.ne' hsin)
    exact ((_root_.continuousAt_clog hsp).comp (x := t) (by fun_prop : Continuous fun s : ℝ ↦
      (rStar : ℂ) - (s : ℂ) * Complex.exp
        (((-η : ℝ) : ℂ) * Complex.I)).continuousAt).continuousWithinAt
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ Complex.exp (-x * (t : ℂ) * uη) *
      logSingPart u ξStar B_G ((t : ℂ) * uη)) (volume.restrict (Ioi (0 : ℝ))) :=
    (((by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-x * (t : ℂ) * uη) *
      (1 / (2 * Real.pi * Complex.I))).aestronglyMeasurable.mul
      ((hBG_diff.continuousOn.comp (by fun_prop : Continuous fun t : ℝ ↦
        (t : ℂ) * uη - ξStar).continuousOn fun t (ht : t ∈ Ioi (0 : ℝ)) ↦ by
        rw [huη_eq]; exact hsec_G t (mem_Ioi.mp ht).le (-(θ + η)) hη_mem).aestronglyMeasurable
        measurableSet_Ioi)).mul (hlog_cont.aestronglyMeasurable measurableSet_Ioi)).congr
      (Eventually.of_forall fun t ↦ by dsimp [logSingPart]; ring)
  have hbd : ∀ᵐ t : ℝ ∂volume.restrict (Ioi (0 : ℝ)),
      ‖Complex.exp (-x * (t : ℂ) * uη) * logSingPart u ξStar B_G ((t : ℂ) * uη)‖ ≤
        logRayDom rStar M_G δre t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      (ae_iff.mpr (by simp) : ∀ᵐ t : ℝ ∂volume.restrict (Ioi (0 : ℝ)), t ≠ rStar)]
      with t (ht : 0 < t) htne
    let β := (x * Complex.exp (((-(θ + η) : ℝ) : ℂ) * Complex.I)).re
    have hre_c : (-x * (t : ℂ) * uη).re = -β * t := by
      rw [huη_eq, show -x * (t : ℂ) * Complex.exp (((-(θ + η) : ℝ) : ℂ) * Complex.I) =
        -(x * Complex.exp (((-(θ + η) : ℝ) : ℂ) * Complex.I)) * (t : ℂ) by ring,
        Complex.re_mul_ofReal, Complex.neg_re]
    have hBG_bd : ‖B_G ((t : ℂ) * uη - ξStar)‖ ≤ M_G * Real.exp (σ * t) := by
      simpa [huη_eq, ξStar, u] using hBG_exp t ht.le (-(θ + η)) hη_mem
    have hlog_bd := (log_ray_arg_eq θ rStar t η).symm ▸ norm_clog_ray_le ht htne hrStar (-η)
    have hc_norm : ‖1 / (2 * (Real.pi : ℂ) * Complex.I)‖ = 1 / (2 * Real.pi) := by
      rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have hexp_le : Real.exp (-β * t) * (M_G * Real.exp (σ * t)) ≤ M_G * Real.exp (-δre * t) := by
      rw [mul_left_comm, ← Real.exp_add]; exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [ht.le, hre_bd])) hMG0
    have hexp_le1 : Real.exp (-δre * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hδre, ht.le])
    have hite0 : 0 ≤ (if t ≤ 2 * rStar then |Real.log (|t - rStar|)| else 0) := by
      split_ifs <;> positivity
    rw [show ‖Complex.exp (-x * (t : ℂ) * uη) * logSingPart u ξStar B_G ((t : ℂ) * uη)‖ =
        (1 / (2 * Real.pi)) * (Real.exp (-β * t) * ‖B_G ((t : ℂ) * uη - ξStar)‖) *
          ‖Complex.log (-u⁻¹ * ((t : ℂ) * uη - ξStar))‖ by
        dsimp [logSingPart]; simp only [norm_mul, Complex.norm_exp, hre_c, hc_norm]; ring]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hBG_bd
      (Real.exp_pos _).le).trans hexp_le) (by positivity))
      hlog_bd (norm_nonneg _) (by positivity)).trans ?_
    rw [show (1 / (2 * Real.pi)) * (M_G * Real.exp (-δre * t)) * (Real.pi + |Real.log rStar| +
        rStar + t + (if t ≤ 2 * rStar then |Real.log (|t - rStar|)| else 0)) =
      (1 / (2 * Real.pi)) * M_G * (Real.exp (-δre * t) *
        (Real.pi + |Real.log rStar| + rStar + t) +
        Real.exp (-δre * t) * (if t ≤ 2 * rStar then |Real.log (|t - rStar|)| else 0)) by ring]
    dsimp [logRayDom]; gcongr; exact mul_le_of_le_one_left hite0 hexp_le1
  refine ⟨hbound_int.mono' hmeas hbd, hbd.mono fun t ht ↦ ?_⟩
  rwa [mul_assoc uη, norm_mul uη, huη_norm, one_mul]

/-- **Rigorous logarithmic Stokes discontinuity theorem** (lines 1075–1082). -/
theorem tendsto_paperBorelLaplace_log_stokes {θ rStar ε₀ M_reg M_G σ : ℝ}
    {U_reg U_G : Set ℂ} {B_G reg : ℂ → ℂ} {x : ℂ}
    (hrStar : 0 < rStar) (hε₀ : 0 < ε₀) (hε₀pi : ε₀ < Real.pi / 2) (hU_reg : IsOpen U_reg)
    (hsec_reg : ∀ t : ℝ, 0 ≤ t → ∀ α ∈ Icc (-(θ + ε₀)) (-(θ - ε₀)),
      (t : ℂ) * Complex.exp ((α : ℂ) * Complex.I) ∈ U_reg)
    (hreg_diff : DifferentiableOn ℂ reg U_reg)
    (hreg_exp : ∀ t : ℝ, 0 ≤ t → ∀ α ∈ Icc (-(θ + ε₀)) (-(θ - ε₀)),
      ‖reg ((t : ℂ) * Complex.exp ((α : ℂ) * Complex.I))‖ ≤ M_reg * Real.exp (σ * t))
    (hU_G : IsOpen U_G)
    (hsec_G : ∀ t : ℝ, 0 ≤ t → ∀ α ∈ Icc (-(θ + ε₀)) (-(θ - ε₀)),
      (t : ℂ) * Complex.exp ((α : ℂ) * Complex.I) -
        (rStar : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) ∈ U_G)
    (hBG_diff : DifferentiableOn ℂ B_G U_G)
    (hBG_exp : ∀ t : ℝ, 0 ≤ t → ∀ α ∈ Icc (-(θ + ε₀)) (-(θ - ε₀)),
      ‖B_G ((t : ℂ) * Complex.exp ((α : ℂ) * Complex.I) -
        (rStar : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)))‖ ≤ M_G * Real.exp (σ * t))
    (hx₀ : x ≠ 0) (hx_re : σ < (x * Complex.exp (-Complex.I * (θ : ℂ))).re) :
    let u := Complex.exp (-Complex.I * (θ : ℂ)); let ξStar := (rStar : ℂ) * u
    Tendsto (fun ε : ℝ ↦ paperBorelLaplace (logBorelModel u ξStar B_G reg) (θ + ε) x -
        paperBorelLaplace (logBorelModel u ξStar B_G reg) (θ - ε) x)
      (𝓝[>] (0 : ℝ)) (𝓝 (Complex.exp (-x * ξStar) * paperBorelLaplace B_G θ x)) ∧
    Tendsto (fun ε : ℝ ↦ paperBorelLaplace (logBorelModel u ξStar B_G reg) (θ - ε) x -
        paperBorelLaplace (logBorelModel u ξStar B_G reg) (θ + ε) x)
      (𝓝[>] (0 : ℝ)) (𝓝 (-Complex.exp (-x * ξStar) * paperBorelLaplace B_G θ x)) := by
  intro u ξStar
  let δre : ℝ := ((x * u).re - σ) / 2; have hδre : 0 < δre := half_pos (sub_pos.mpr hx_re)
  have hnhds : {α : ℝ | σ + δre < (x * Complex.exp ((α : ℂ) * Complex.I)).re} ∈ 𝓝 (-θ) :=
    ((by fun_prop : ContinuousAt (fun α : ℝ ↦
      (x * Complex.exp ((α : ℂ) * Complex.I)).re) (-θ)).preimage_mem_nhds
      (Ioi_mem_nhds (by rw [← cexp_neg_I_mul]; dsimp [δre]; linarith)))
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  let δ := min ε₀ (δ₁ / 2); have hδ : 0 < δ := lt_min hε₀ (half_pos hδ₁)
  have hδ_le : δ ≤ ε₀ := min_le_left _ _
  have hre_unif : ∀ α ∈ Icc (-(θ + δ)) (-(θ - δ)),
      σ + δre < (x * Complex.exp ((α : ℂ) * Complex.I)).re := fun α hα ↦
    hball (Metric.mem_ball.mpr (by rw [Real.dist_eq, abs_lt]; constructor <;>
      linarith [hα.1, hα.2, min_le_right ε₀ (δ₁ / 2)]))
  have hMG0 : 0 ≤ M_G := by
    simpa using (norm_nonneg _).trans (hBG_exp 0 le_rfl (-θ) ⟨by linarith, by linarith⟩)
  have hbound_int : IntegrableOn (logRayDom rStar M_G δre) (Ioi (0 : ℝ)) volume := by
    have h1 := integrableOn_exp_mul_Ioi (neg_neg_of_pos hδre) 0
    have h2 : IntegrableOn (fun t : ℝ ↦ t * Real.exp (-δre * t)) (Ioi 0) volume :=
      (integrableOn_mul_exp_neg 1 δre hδre).congr_fun
        (fun t _ ↦ by dsimp only; rw [one_mul, neg_mul]) measurableSet_Ioi
    have h3 : IntegrableOn (fun t : ℝ ↦ if t ≤ 2 * rStar then |Real.log (|t - rStar|)| else 0)
        (Ioi (0 : ℝ)) volume := by
      rw [← Ioc_union_Ioi_eq_Ioi (by linarith : (0 : ℝ) ≤ 2 * rStar)]
      exact ((integrableOn_abs_log_abs_sub rStar).congr_fun
        (fun t ht ↦ (ite_eq_left_iff.mpr fun h ↦ (h ht.2).elim).symm) measurableSet_Ioc).union
        ((integrableOn_zero (μ := volume) (s := Ioi (2 * rStar))).congr_fun (fun t ht ↦
          (ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt ht)).symm) measurableSet_Ioi)
    exact IntegrableOn.congr_fun ((((h1.const_mul (Real.pi + |Real.log rStar| + rStar)).add
      h2).add h3).const_mul ((1 / (2 * Real.pi)) * M_G))
      (fun t _ ↦ by dsimp [logRayDom]; ring) measurableSet_Ioi
  let u_of : ℝ → ℂ := fun α ↦ Complex.exp (-Complex.I * (α : ℂ))
  let B_sing : ℂ → ℂ := logSingPart u ξStar B_G
  have hray {η : ℝ} (h0 : 0 < |η|) (hlt : |η| < δ) :=
    log_ray_integrable_and_bound hrStar hδre hMG0 hsec_G hBG_diff hBG_exp hbound_int h0
      (by linarith) ⟨by linarith [(abs_lt.mp hlt).2], by linarith [(abs_lt.mp hlt).1]⟩
      (hre_unif _ ⟨by linarith [(abs_lt.mp hlt).2], by linarith [(abs_lt.mp hlt).1]⟩)
  have hray_pm {ε : ℝ} (hε : ε ∈ Ioo 0 δ) :=
    And.intro (hray (abs_pos.mpr hε.1.ne') (by rw [abs_of_pos hε.1]; exact hε.2)) (by
      have h2 := hray (abs_pos.mpr (neg_ne_zero.mpr hε.1.ne'))
        (by rw [abs_neg, abs_of_pos hε.1]; exact hε.2)
      rwa [show θ + -ε = θ - ε by ring] at h2)
  let F : ℝ → ℝ → ℂ := fun ε t ↦
    u_of (θ + ε) * Complex.exp (-x * (t : ℂ) * u_of (θ + ε)) * B_sing ((t : ℂ) * u_of (θ + ε)) -
    u_of (θ - ε) * Complex.exp (-x * (t : ℂ) * u_of (θ - ε)) * B_sing ((t : ℂ) * u_of (θ - ε))
  let F_lim : ℝ → ℂ := fun t ↦
    if rStar < t then u * Complex.exp (-x * (t : ℂ) * u) * B_G ((t : ℂ) * u - ξStar) else 0
  have hF_lim_eq : Complex.exp (-x * ξStar) * paperBorelLaplace B_G θ x =
      ∫ t in Ioi (0 : ℝ), F_lim t := by
    have hmeas_ray : AEStronglyMeasurable (fun s : ℝ ↦ B_G ((s : ℂ) * u))
        (volume.restrict (Ioi (0 : ℝ))) :=
      (hBG_diff.continuousOn.comp (by fun_prop : Continuous fun s : ℝ ↦ (s : ℂ) * u).continuousOn
        fun s (hs : s ∈ Ioi (0 : ℝ)) ↦ by
          have := hsec_G (s + rStar) (by linarith [mem_Ioi.mp hs]) (-θ) ⟨by linarith, by linarith⟩
          rwa [show ((s + rStar : ℝ) : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) - ξStar =
            (s : ℂ) * u by dsimp [u, ξStar]; rw [cexp_neg_I_mul]; push_cast; ring] at this)
        |>.aestronglyMeasurable measurableSet_Ioi
    have hexp_ray : ∀ s : ℝ, 0 ≤ s →
        ‖B_G ((s : ℂ) * u)‖ ≤ (M_G * Real.exp (σ * rStar)) * Real.exp (σ * s) := fun s _ ↦ by
      have hb := hBG_exp (s + rStar) (by linarith) (-θ) ⟨by linarith, by linarith⟩
      rw [show ((s + rStar : ℝ) : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) - ξStar =
        (s : ℂ) * u by dsimp [u, ξStar]; rw [cexp_neg_I_mul]; push_cast; ring,
        mul_add, add_comm (σ * s), Real.exp_add] at hb
      exact hb.trans_eq (mul_assoc _ _ _).symm
    have hint_s : IntegrableOn (fun s : ℝ ↦ Complex.exp (-x * (s : ℂ) * u) * B_G ((s : ℂ) * u))
        (Ioi 0) volume := by
      simpa [u] using integrableOn_paperBorelLaplace_integrand (θ := θ)
        (by simpa [u] using hmeas_ray) (by simpa [u] using hexp_ray) hx_re
    have hrew : (fun s : ℝ ↦ u * Complex.exp (-x * ((s + rStar : ℝ) : ℂ) * u) *
        B_G (((s + rStar : ℝ) : ℂ) * u - ξStar)) = fun s : ℝ ↦ (Complex.exp (-x * ξStar) * u) *
        (Complex.exp (-x * (s : ℂ) * u) * B_G ((s : ℂ) * u)) := by
      ext s; rw [show ((s + rStar : ℝ) : ℂ) * u - ξStar = (s : ℂ) * u by
        dsimp [ξStar]; push_cast; ring, show -x * ((s + rStar : ℝ) : ℂ) * u =
        (-x * ξStar) + (-x * (s : ℂ) * u) by dsimp [ξStar]; push_cast; ring, Complex.exp_add]; ring
    have hmp := measurePreserving_add_right (volume : Measure ℝ) rStar
    have hemb := (MeasurableEquiv.addRight rStar).measurableEmbedding
    have hpre : (fun s : ℝ ↦ s + rStar) ⁻¹' Ioi rStar = Ioi (0 : ℝ) := by ext s; simp
    let g : ℝ → ℂ := fun t ↦ u * Complex.exp (-x * (t : ℂ) * u) * B_G ((t : ℂ) * u - ξStar)
    have hint_r : IntegrableOn g (Ioi rStar) volume := (hmp.integrableOn_comp_preimage hemb).mp
      (hpre ▸ IntegrableOn.congr_fun (hint_s.const_mul (Complex.exp (-x * ξStar) * u))
        (fun s _ ↦ (congrFun hrew s).symm) measurableSet_Ioi)
    have hshift_eq : ∫ t in Ioi rStar, g t =
      Complex.exp (-x * ξStar) * paperBorelLaplace B_G θ x := by
      have hi := hmp.setIntegral_preimage_emb hemb g (Ioi rStar)
      rw [hpre] at hi; rw [← hi, show (fun s ↦ g (s + rStar)) = _ from hrew, integral_const_mul,
        paperBorelLaplace_apply]; dsimp only [u]; rw [mul_assoc]
    have hIoc : ∫ t in Ioc 0 rStar, (if rStar < t then g t else (0 : ℂ)) = 0 := by
      rw [setIntegral_congr_fun measurableSet_Ioc fun t ht ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge ht.2)]
      simp
    have hIoi : ∫ t in Ioi rStar, (if rStar < t then g t else (0 : ℂ)) = ∫ t in Ioi rStar, g t :=
      setIntegral_congr_fun measurableSet_Ioi fun t (ht : rStar < t) ↦
        ite_eq_left_iff.mpr fun h ↦ (h ht).elim
    rw [← Ioc_union_Ioi_eq_Ioi hrStar.le, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi ((integrableOn_zero (μ := volume) (s := Ioc 0 rStar)).congr_fun
        (fun t ht ↦ (ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge ht.2)).symm)
        measurableSet_Ioc) (hint_r.congr_fun (fun t (ht : rStar < t) ↦
          (ite_eq_left_iff.mpr fun h ↦ (h ht).elim).symm) measurableSet_Ioi),
      hIoc, hIoi, hshift_eq, zero_add]
  have hF_tendsto : Tendsto (fun ε : ℝ ↦ ∫ t in Ioi (0 : ℝ), F ε t)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in Ioi (0 : ℝ), F_lim t)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t ↦ 2 * logRayDom rStar M_G δre t) ?_ ?_ (hbound_int.const_mul 2) ?_
    · filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
      exact (((hray_pm hε).1.1.const_mul (u_of (θ + ε))).aestronglyMeasurable.sub
        ((hray_pm hε).2.1.const_mul (u_of (θ - ε))).aestronglyMeasurable).congr
        (Eventually.of_forall fun t ↦ by dsimp [F, B_sing, u_of]; ring)
    · filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
      filter_upwards [(hray_pm hε).1.2, (hray_pm hε).2.2] with t ht1 ht2
      exact (norm_sub_le _ _).trans (by dsimp [u_of] at ht1 ht2 ⊢; linarith)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi,
        (ae_iff.mpr (by simp) : ∀ᵐ t : ℝ ∂volume.restrict (Ioi (0 : ℝ)), t ≠ rStar)]
        with t (ht : 0 < t) htne
      have hG_cont : ContinuousAt B_G ((t : ℂ) * u - ξStar) :=
        hBG_diff.continuousOn.continuousAt (hU_G.mem_nhds (by
          have := hsec_G t ht.le (-θ) ⟨by linarith, by linarith⟩; rwa [← cexp_neg_I_mul] at this))
      let C_ray : ℝ → ℂ := fun α ↦ u_of α * Complex.exp (-x * (t : ℂ) * u_of α) *
        ((1 / (2 * Real.pi * Complex.I)) * B_G ((t : ℂ) * u_of α - ξStar))
      have hC_cont : ContinuousAt C_ray θ := by
        have hu_c : ContinuousAt u_of θ := (by fun_prop : Continuous u_of).continuousAt
        exact (hu_c.mul ((hu_c.const_mul (-x * (t : ℂ))).cexp)).mul ((hG_cont.comp
          (f := fun α : ℝ ↦ (t : ℂ) * u_of α - ξStar)
          ((hu_c.const_mul (t : ℂ)).sub_const ξStar)).const_mul _)
      have he1 : Tendsto (fun ε : ℝ ↦ C_ray (θ + ε)) (𝓝[>] (0 : ℝ)) (𝓝 (C_ray θ)) :=
        hC_cont.tendsto.comp (((continuousAt_const.add continuousAt_id :
          ContinuousAt (fun ε : ℝ ↦ θ + ε) 0).tendsto.mono_left nhdsWithin_le_nhds).trans
          (by simp))
      have he2 : Tendsto (fun ε : ℝ ↦ C_ray (θ - ε)) (𝓝[>] (0 : ℝ)) (𝓝 (C_ray θ)) :=
        hC_cont.tendsto.comp (((continuousAt_const.sub continuousAt_id :
          ContinuousAt (fun ε : ℝ ↦ θ - ε) 0).tendsto.mono_left nhdsWithin_le_nhds).trans
          (by simp))
      have ha1 (ε : ℝ) : -u⁻¹ * ((t : ℂ) * u_of (θ + ε) - ξStar) =
          (rStar : ℂ) - (t : ℂ) * Complex.exp (((-ε : ℝ) : ℂ) * Complex.I) := by
        simpa [u, ξStar, u_of] using log_ray_arg_eq θ rStar t ε
      have ha2 (ε : ℝ) : -u⁻¹ * ((t : ℂ) * u_of (θ - ε) - ξStar) =
          (rStar : ℂ) - (t : ℂ) * Complex.exp ((ε : ℂ) * Complex.I) := by
        simpa [u, ξStar, u_of, sub_eq_add_neg] using log_ray_arg_eq θ rStar t (-ε)
      rcases lt_or_gt_of_ne htne with hlt | hgt
      · rw [show F_lim t = 0 by dsimp [F_lim]; exact ite_eq_right_iff.mpr fun h ↦ by linarith]
        have hcc := _root_.continuousAt_clog (x := ((rStar - t : ℝ) : ℂ))
          (Or.inl (by simp [sub_pos.mpr hlt]))
        have hc_lim (c : ℝ) : Tendsto (fun ε : ℝ ↦ Complex.log
            ((rStar : ℂ) - (t : ℂ) * Complex.exp (((c * ε : ℝ) : ℂ) * Complex.I)))
            (𝓝[>] (0 : ℝ)) (𝓝 (Complex.log ((rStar - t : ℝ) : ℂ))) := by
          have harg_c : ContinuousAt (fun ε : ℝ ↦
              (rStar : ℂ) - (t : ℂ) * Complex.exp (((c * ε : ℝ) : ℂ) * Complex.I)) 0 := by
            fun_prop
          exact hcc.tendsto.comp ((harg_c.tendsto.mono_left nhdsWithin_le_nhds).trans
            (by simp [Complex.ofReal_sub]))
        have hc1 : Tendsto (fun ε : ℝ ↦ Complex.log (-u⁻¹ * ((t : ℂ) * u_of (θ + ε) - ξStar)))
            (𝓝[>] (0 : ℝ)) (𝓝 (Complex.log ((rStar - t : ℝ) : ℂ))) := by
          simp_rw [ha1]; simpa using hc_lim (-1)
        have hc2 : Tendsto (fun ε : ℝ ↦ Complex.log (-u⁻¹ * ((t : ℂ) * u_of (θ - ε) - ξStar)))
            (𝓝[>] (0 : ℝ)) (𝓝 (Complex.log ((rStar - t : ℝ) : ℂ))) := by
          simp_rw [ha2]; simpa using hc_lim 1
        simpa [F, B_sing, logSingPart, C_ray, mul_assoc] using (he1.mul hc1).sub (he2.mul hc2)
      · rw [show F_lim t = u * Complex.exp (-x * (t : ℂ) * u) * B_G ((t : ℂ) * u - ξStar) by
          dsimp [F_lim]; exact ite_eq_left_iff.mpr fun h ↦ (h hgt).elim]
        let L₁ := fun ε ↦ Complex.log (-u⁻¹ * ((t : ℂ) * u_of (θ + ε) - ξStar))
        let L₂ := fun ε ↦ Complex.log (-u⁻¹ * ((t : ℂ) * u_of (θ - ε) - ξStar))
        have hdiff_L : Tendsto (fun ε ↦ L₁ ε - L₂ ε) (𝓝[>] (0 : ℝ))
            (𝓝 (2 * Real.pi * Complex.I)) := by
          simpa [L₁, L₂, ha1, ha2] using tendsto_clog_ray_diff_gt hgt hrStar
        let M_L := Real.pi + |Real.log rStar| + rStar + t +
          (if t ≤ 2 * rStar then |Real.log (|t - rStar|)| else 0)
        have hzero_AB : Tendsto (fun ε ↦ (C_ray (θ + ε) - C_ray (θ - ε)) * L₂ ε)
            (𝓝[>] (0 : ℝ)) (𝓝 0) :=
          tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero
            (f := fun ε : ℝ ↦ ‖(C_ray (θ + ε) - C_ray (θ - ε)) * L₂ ε‖)
            (fun _ ↦ norm_nonneg _)
            (fun ε ↦ (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left
              ((congrArg (fun z ↦ ‖Complex.log z‖) (ha2 ε)).trans_le
                (norm_clog_ray_le ht htne hrStar ε)) (norm_nonneg _)))
            (by have h0 := (he1.sub he2).norm.mul_const M_L
                rwa [sub_self, norm_zero, zero_mul] at h0))
        have hlim_eq : C_ray θ * (2 * Real.pi * Complex.I) =
            u * Complex.exp (-x * (t : ℂ) * u) * B_G ((t : ℂ) * u - ξStar) := by
          have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
            simp [Real.pi_ne_zero, Complex.I_ne_zero]
          have hcr : C_ray θ = u * Complex.exp (-x * (t : ℂ) * u) * B_G ((t : ℂ) * u - ξStar) *
              (1 / (2 * Real.pi * Complex.I)) := by
            dsimp [C_ray, u_of]
            change u * Complex.exp (-x * (t : ℂ) * u) *
              ((1 / (2 * Real.pi * Complex.I)) * B_G ((t : ℂ) * u - ξStar)) = _; ring
          rw [hcr, mul_assoc, one_div_mul_cancel hpi, mul_one]
        have halg (ε : ℝ) : F ε t =
            C_ray (θ + ε) * (L₁ ε - L₂ ε) + (C_ray (θ + ε) - C_ray (θ - ε)) * L₂ ε := by
          dsimp [F, B_sing, logSingPart, C_ray, L₁, L₂]; ring
        simp_rw [halg, ← hlim_eq]; simpa [add_zero] using (he1.mul hdiff_L).add hzero_AB
  have hev_eq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      paperBorelLaplace (logBorelModel u ξStar B_G reg) (θ + ε) x -
        paperBorelLaplace (logBorelModel u ξStar B_G reg) (θ - ε) x =
      ∫ t in Ioi (0 : ℝ), F ε t := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    have hreg_int (η : ℝ) (hmem : -(θ + η) ∈ Icc (-(θ + ε₀)) (-(θ - ε₀)))
        (hre : σ + δre < (x * Complex.exp (((-(θ + η) : ℝ) : ℂ) * Complex.I)).re) :
        IntegrableOn (fun t : ℝ ↦ Complex.exp (-x * (t : ℂ) * u_of (θ + η)) *
          reg ((t : ℂ) * u_of (θ + η))) (Ioi (0 : ℝ)) volume :=
      integrableOn_paperBorelLaplace_integrand (θ := θ + η) (M := M_reg) (σ := σ)
        ((hreg_diff.continuousOn.comp (by fun_prop : Continuous fun t : ℝ ↦
          (t : ℂ) * u_of (θ + η)).continuousOn fun t ht ↦ by
            dsimp [u_of]; rw [cexp_neg_I_mul]; exact hsec_reg t (mem_Ioi.mp ht).le _ hmem)
          |>.aestronglyMeasurable measurableSet_Ioi)
        (fun t ht ↦ by rw [cexp_neg_I_mul]; exact hreg_exp t ht _ hmem)
        (by rw [cexp_neg_I_mul]; exact (show σ < σ + δre by linarith).trans hre)
    have hreg_int1 := hreg_int ε ⟨by linarith [hε.2, hδ_le], by linarith [hε.1, hε.2, hδ_le]⟩
      (hre_unif _ ⟨by linarith [hε.2], by linarith [hε.1, hε.2]⟩)
    have hreg_int2 := by
      have h0 := hreg_int (-ε) ⟨by linarith [hε.1, hε.2, hδ_le], by linarith [hε.2, hδ_le]⟩
        (hre_unif _ ⟨by linarith [hε.1, hε.2], by linarith [hε.2]⟩)
      rwa [show θ + -ε = θ - ε by ring] at h0
    have hint1' := (hray_pm hε).1.1; have hint2' := (hray_pm hε).2.1
    have hreg_cancel := paperBorelLaplace_lateral_eq_of_analytic_sector hε.1.le hU_reg
      (fun t ht α hα ↦ hsec_reg t ht α
        ⟨by linarith [hα.1, hε.2, hδ_le], by linarith [hα.2, hε.2, hδ_le]⟩)
      hreg_diff (fun t ht α hα ↦ hreg_exp t ht α
        ⟨by linarith [hα.1, hε.2, hδ_le], by linarith [hα.2, hε.2, hδ_le]⟩)
      hx₀ (fun α hα ↦ (show σ < σ + δre by linarith).trans
        (hre_unif α ⟨by linarith [hα.1, hε.2], by linarith [hα.2, hε.2]⟩))
    have hsplit : logBorelModel u ξStar B_G reg = B_sing + reg := by
      ext ξ; simp [B_sing, logSingPart]
    rw [hsplit, paperBorelLaplace_add hint1' hreg_int1, paperBorelLaplace_add hint2' hreg_int2,
      hreg_cancel, add_sub_add_right_eq_sub, paperBorelLaplace_apply, paperBorelLaplace_apply,
      ← integral_const_mul, ← integral_const_mul, ← integral_sub (hint1'.const_mul _)
        (hint2'.const_mul _)]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp [F, B_sing, u_of]; ring
  have h1 : Tendsto (fun ε : ℝ ↦
      paperBorelLaplace (logBorelModel u ξStar B_G reg) (θ + ε) x -
        paperBorelLaplace (logBorelModel u ξStar B_G reg) (θ - ε) x)
      (𝓝[>] (0 : ℝ)) (𝓝 (Complex.exp (-x * ξStar) * paperBorelLaplace B_G θ x)) := by
    rw [hF_lim_eq]; exact hF_tendsto.congr' (hev_eq.mono fun _ h ↦ h.symm)
  exact ⟨h1, by simpa [neg_sub, neg_mul] using h1.neg⟩

/-- Formal two-parameter transseries. -/
abbrev TwoParamTransseries := ℕ → ℕ → PowerSeries ℂ

/-- Abstract Stokes-automorphism discontinuity identity (`\label{transseries}`, line 1102). -/
private theorem stokes_disc_identity {T R : Type*} [AddCommGroup T] [Module ℂ T]
    [AddCommGroup R] [Module ℂ R] (S_minus : T →ₗ[ℂ] R) (stokes : T →ₗ[ℂ] T) (F : T) :
    (S_minus.comp stokes) F = S_minus F - S_minus (((LinearMap.id : T →ₗ[ℂ] T) - stokes) F) := by
  simp

/-- Shift-by-one operator on `TwoParamTransseries` (`m ↦ m + 1`). -/
noncomputable def transseriesShiftOne : TwoParamTransseries →ₗ[ℂ] TwoParamTransseries where
  toFun F m k := match m with | 0 => 0 | m' + 1 => F m' k
  map_add' _ _ := by ext m k; cases m <;> simp
  map_smul' _ _ := by ext m k; cases m <;> simp
@[simp] theorem transseriesShiftOne_zero (F : TwoParamTransseries) (k : ℕ) :
    transseriesShiftOne F 0 k = 0 := by rfl
@[simp] theorem transseriesShiftOne_succ (F : TwoParamTransseries) (m k : ℕ) :
    transseriesShiftOne F (m + 1) k = F m k := by rfl

theorem twoParamTransseries_disc_identity {R : Type*} [AddCommGroup R] [Module ℂ R]
    (S_minus : TwoParamTransseries →ₗ[ℂ] R) (c : ℂ) (F : TwoParamTransseries) :
    S_minus (((LinearMap.id : TwoParamTransseries →ₗ[ℂ] TwoParamTransseries) +
        c • transseriesShiftOne) F) = S_minus F - S_minus ((-c • transseriesShiftOne) F) := by
  have h := stokes_disc_identity S_minus
    ((LinearMap.id : TwoParamTransseries →ₗ[ℂ] TwoParamTransseries) + c • transseriesShiftOne) F
  rwa [show (LinearMap.id : TwoParamTransseries →ₗ[ℂ] TwoParamTransseries) -
    ((LinearMap.id : TwoParamTransseries →ₗ[ℂ] TwoParamTransseries) + c • transseriesShiftOne) =
      -c • transseriesShiftOne by ext m k; simp] at h

private theorem linear_twoParam_disc_identity {R : Type*} [AddCommGroup R] [Module ℂ R]
    (S_minus : ℂ × ℂ →ₗ[ℂ] R) (S₁ σ₁ σ₂ : ℂ) :
    S_minus (σ₁ + S₁ * σ₂, σ₂) = S_minus (σ₁, σ₂) - S_minus (-S₁ * σ₂, 0) := by
  rw [show (σ₁ + S₁ * σ₂, σ₂) = (σ₁, σ₂) - (-S₁ * σ₂, 0) by ext <;> simp, map_sub]

/-! ### Appendix F: Airy ODE, Transseries Coefficients, Taylor Recursion, & Borel Derivative -/

theorem airyAi_ode (κ : ℂ) : deriv (deriv TauCeti.airyAi) κ - κ * TauCeti.airyAi κ = 0 :=
  sub_eq_zero.mpr (TauCeti.deriv_deriv_airyAi κ)
theorem airyBi_ode (κ : ℂ) : deriv (deriv TauCeti.airyBi) κ - κ * TauCeti.airyBi κ = 0 :=
  sub_eq_zero.mpr (TauCeti.deriv_deriv_airyBi κ)
theorem real_airyAi_ode (x : ℝ) : deriv (deriv Real.airyAi) x - x * Real.airyAi x = 0 :=
  sub_eq_zero.mpr (Real.deriv_deriv_airyAi x)
theorem real_airyBi_ode (x : ℝ) : deriv (deriv Real.airyBi) x - x * Real.airyBi x = 0 :=
  sub_eq_zero.mpr (Real.deriv_deriv_airyBi x)

theorem airyTransseriesSol_ode (σ₁ σ₂ κ : ℂ) :
    deriv (deriv (fun w ↦ σ₁ * TauCeti.airyAi w + σ₂ * TauCeti.airyBi w)) κ -
      κ * (σ₁ * TauCeti.airyAi κ + σ₂ * TauCeti.airyBi κ) = 0 := by
  have hZ : deriv (fun w ↦ σ₁ * TauCeti.airyAi w + σ₂ * TauCeti.airyBi w) = fun w ↦
      σ₁ * deriv TauCeti.airyAi w + σ₂ * deriv TauCeti.airyBi w := funext fun w ↦
    (((TauCeti.differentiable_airyAi w).hasDerivAt.const_mul σ₁).add
      ((TauCeti.differentiable_airyBi w).hasDerivAt.const_mul σ₂)).deriv
  have h2 : deriv (fun w ↦ σ₁ * deriv TauCeti.airyAi w + σ₂ * deriv TauCeti.airyBi w) κ =
      σ₁ * deriv (deriv TauCeti.airyAi) κ + σ₂ * deriv (deriv TauCeti.airyBi) κ :=
    (((TauCeti.analyticOnNhd_airyAi.deriv κ (mem_univ κ)).differentiableAt.hasDerivAt.const_mul
      σ₁).add ((TauCeti.analyticOnNhd_airyBi.deriv κ
        (mem_univ κ)).differentiableAt.hasDerivAt.const_mul σ₂)).deriv
  rw [hZ, h2, TauCeti.deriv_deriv_airyAi, TauCeti.deriv_deriv_airyBi]; ring

/-- Airy instanton action `A = 4/3`. -/
noncomputable def airyA : ℂ := 4 / 3
theorem airyA_def : airyA = (4 / 3 : ℂ) := by rfl

/-- Airy formal transseries coefficients `a_n = (1/(2π)) A^{-n} Γ(n + 5/6) Γ(n + 1/6) / n!`. -/
noncomputable def airyTransCoeff (n : ℕ) : ℂ := (1 / (2 * Real.pi : ℂ)) * airyA ^ (-(n : ℤ)) *
  Complex.Gamma ((n : ℂ) + 5 / 6) * Complex.Gamma ((n : ℂ) + 1 / 6) / (n.factorial : ℂ)
theorem airyTransCoeff_def : airyTransCoeff = fun n : ℕ ↦ (1 / (2 * Real.pi : ℂ)) *
    airyA ^ (-(n : ℤ)) * Complex.Gamma ((n : ℂ) + 5 / 6) *
    Complex.Gamma ((n : ℂ) + 1 / 6) / (n.factorial : ℂ) := by rfl
@[simp] theorem airyTransCoeff_apply (n : ℕ) : airyTransCoeff n = (1 / (2 * Real.pi : ℂ)) *
    airyA ^ (-(n : ℤ)) * Complex.Gamma ((n : ℂ) + 5 / 6) *
    Complex.Gamma ((n : ℂ) + 1 / 6) / (n.factorial : ℂ) := by rfl

/-- Sector-rescaled Airy transseries coefficient `σ^n a_n` (`σ ∈ {±1}`). -/
noncomputable def airySectorCoeff (σ : ℂ) (n : ℕ) : ℂ := σ ^ n * airyTransCoeff n
theorem airySectorCoeff_def : airySectorCoeff = fun σ n ↦ σ ^ n * airyTransCoeff n := by rfl
@[simp] theorem airySectorCoeff_apply (σ : ℂ) (n : ℕ) :
    airySectorCoeff σ n = σ ^ n * airyTransCoeff n := by rfl

theorem airyTransCoeff_zero : airyTransCoeff 0 = 1 := by
  rw [airyTransCoeff_apply]; simp only [Nat.cast_zero, neg_zero, zpow_zero, mul_one, zero_add,
    Nat.factorial_zero, Nat.cast_one, div_one]
  have href := Complex.Gamma_mul_Gamma_one_sub (1 / 6 : ℂ)
  rw [show 1 - (1 / 6 : ℂ) = 5 / 6 by norm_num,
    show (Real.pi : ℂ) * (1 / 6 : ℂ) = ((Real.pi / 6 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_sin, Real.sin_pi_div_six] at href
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [mul_assoc (1 / (2 * (Real.pi : ℂ))), mul_comm (Complex.Gamma (5 / 6 : ℂ)), href]
  field_simp [hpi]; push_cast; ring

theorem airyTransCoeff_succ (n : ℕ) : airyTransCoeff (n + 1) =
    airyTransCoeff n * ((36 * (n : ℂ) ^ 2 + 36 * (n : ℂ) + 5) / (48 * ((n : ℂ) + 1))) := by
  rw [airyTransCoeff_apply, airyTransCoeff_apply, airyA_def]
  have hA : (4 / 3 : ℂ) ^ (-((n + 1 : ℕ) : ℤ)) = (3 / 4 : ℂ) * (4 / 3 : ℂ) ^ (-(n : ℤ)) := by
    rw [Nat.cast_succ, neg_add, zpow_add₀ (by norm_num : (4 / 3 : ℂ) ≠ 0), zpow_neg_one]
    norm_num [mul_comm]
  have hg (c : ℂ) (_ : 0 < c.re) :
      Complex.Gamma (((n + 1 : ℕ) : ℂ) + c) = ((n : ℂ) + c) * Complex.Gamma ((n : ℂ) + c) := by
    rw [show (((n + 1 : ℕ) : ℂ) + c) = ((n : ℂ) + c) + 1 by push_cast; ring]
    exact Complex.Gamma_add_one _ fun h0 ↦ by
      have hre := congrArg Complex.re h0; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hfac : (((n + 1).factorial : ℕ) : ℂ) = ((n : ℂ) + 1) * (n.factorial : ℂ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [hA, hg (5 / 6 : ℂ) (by norm_num), hg (1 / 6 : ℂ) (by norm_num), hfac]
  field_simp [Nat.cast_add_one_ne_zero n, Nat.cast_ne_zero.mpr n.factorial_ne_zero]; ring

theorem airyTransCoeff_ode_cancellation {σ : ℂ} (hσ : σ = -1 ∨ σ = 1) (n : ℕ) :
    -3 * σ * ((n : ℂ) + 1) * airySectorCoeff σ (n + 1) +
      ((36 * (n : ℂ) ^ 2 + 36 * (n : ℂ) + 5) / 16) * airySectorCoeff σ n = 0 := by
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  rw [airySectorCoeff_apply, airySectorCoeff_apply, airyTransCoeff_succ, pow_succ]
  have hn1 : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
  rw [show -3 * σ * ((n : ℂ) + 1) * (σ ^ n * σ * (airyTransCoeff n *
      ((36 * (n : ℂ) ^ 2 + 36 * (n : ℂ) + 5) / (48 * ((n : ℂ) + 1))))) +
      ((36 * (n : ℂ) ^ 2 + 36 * (n : ℂ) + 5) / 16) * (σ ^ n * airyTransCoeff n) =
    (-3 * σ ^ 2 * ((n : ℂ) + 1) * ((36 * (n : ℂ) ^ 2 + 36 * (n : ℂ) + 5) /
      (48 * ((n : ℂ) + 1))) + (36 * (n : ℂ) ^ 2 + 36 * (n : ℂ) + 5) / 16) *
      (σ ^ n * airyTransCoeff n) by ring, hσ2]
  field_simp [hn1]; ring

/-- Truncated Airy asymptotic transseries sector `Z_σ^{(N)}(κ)`. -/
noncomputable def airyPartialSum (σ : ℂ) (N : ℕ) (κ : ℂ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ) ^ (1 / 2 : ℂ))) * κ ^ (-1 / 4 : ℂ) *
    Complex.exp (σ / 2 * airyA * κ ^ (3 / 2 : ℂ)) *
    ∑ n ∈ Finset.range N, airySectorCoeff σ n * κ ^ (-(3 : ℂ) / 2 * n)
theorem airyPartialSum_def : airyPartialSum = fun σ N κ ↦ (1 / (2 * (Real.pi : ℂ) ^ (1 / 2 : ℂ))) *
    κ ^ (-1 / 4 : ℂ) * Complex.exp (σ / 2 * airyA * κ ^ (3 / 2 : ℂ)) *
    ∑ n ∈ Finset.range N, airySectorCoeff σ n * κ ^ (-(3 : ℂ) / 2 * n) := by rfl
@[simp] theorem airyPartialSum_apply (σ : ℂ) (N : ℕ) (κ : ℂ) : airyPartialSum σ N κ =
    (1 / (2 * (Real.pi : ℂ) ^ (1 / 2 : ℂ))) * κ ^ (-1 / 4 : ℂ) *
    Complex.exp (σ / 2 * airyA * κ ^ (3 / 2 : ℂ)) *
    ∑ n ∈ Finset.range N, airySectorCoeff σ n * κ ^ (-(3 : ℂ) / 2 * n) := by rfl

private lemma hasDerivAt_airy_exp {κ σ : ℂ} (hκ : κ ∈ Complex.slitPlane) :
    HasDerivAt (fun w : ℂ ↦ Complex.exp (σ / 2 * airyA * w ^ (3 / 2 : ℂ)))
      (σ * κ ^ (1 / 2 : ℂ) * Complex.exp (σ / 2 * airyA * κ ^ (3 / 2 : ℂ))) κ :=
  ((((Complex.hasStrictDerivAt_cpow_const hκ (c := (3 / 2 : ℂ))).hasDerivAt.congr_deriv
    (by rw [show (3 / 2 : ℂ) - 1 = 1 / 2 by norm_num])).const_mul
    (σ / 2 * airyA)).cexp).congr_deriv (by rw [airyA_def]; ring)

private lemma hasDerivAt_airy_monomial {κ σ : ℂ} (hκ : κ ∈ Complex.slitPlane) (n : ℕ) :
    let E : ℂ → ℂ := fun w ↦ Complex.exp (σ / 2 * airyA * w ^ (3 / 2 : ℂ))
    HasDerivAt (fun w ↦ w ^ (-1 / 4 - (3 : ℂ) / 2 * n) * E w)
      (((-1 / 4 - (3 : ℂ) / 2 * n) * κ ^ (-1 / 4 - (3 : ℂ) / 2 * n - 1) +
        σ * κ ^ (-1 / 4 - (3 : ℂ) / 2 * n + 1 / 2)) * E κ) κ := by
  intro E; refine (((Complex.hasStrictDerivAt_cpow_const hκ
    (c := -1 / 4 - (3 : ℂ) / 2 * n)).hasDerivAt).mul (hasDerivAt_airy_exp hκ)).congr_deriv ?_
  linear_combination σ * E κ *
    (Complex.cpow_add (-1 / 4 - (3 : ℂ) / 2 * n) (1 / 2 : ℂ) (Complex.slitPlane_ne_zero hκ)).symm

private lemma hasDerivAt_airy_monomial_second {κ σ : ℂ} (hκ : κ ∈ Complex.slitPlane)
    (hσ : σ = -1 ∨ σ = 1) (n : ℕ) :
    let E : ℂ → ℂ := fun w ↦ Complex.exp (σ / 2 * airyA * w ^ (3 / 2 : ℂ))
    HasDerivAt (fun w ↦ ((-1 / 4 - (3 : ℂ) / 2 * n) * w ^ (-1 / 4 - (3 : ℂ) / 2 * n - 1) +
        σ * w ^ (-1 / 4 - (3 : ℂ) / 2 * n + 1 / 2)) * E w)
      ((κ * κ ^ (-1 / 4 - (3 : ℂ) / 2 * n) + (-3 * σ * (n : ℂ)) *
        κ ^ (-1 / 4 - (3 : ℂ) / 2 * n - 1 / 2) + ((36 * (n : ℂ) ^ 2 + 36 * (n : ℂ) + 5) / 16) *
        κ ^ (-1 / 4 - (3 : ℂ) / 2 * n - 2)) * E κ) κ := by
  intro E; have hκ0 := Complex.slitPlane_ne_zero hκ
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let p : ℂ := -1 / 4 - (3 : ℂ) / 2 * n
  have hp1 := (Complex.hasStrictDerivAt_cpow_const hκ (c := p - 1)).hasDerivAt.congr_deriv
    (by rw [show p - 1 - 1 = p - 2 by ring])
  have hp2 := (Complex.hasStrictDerivAt_cpow_const hκ (c := p + 1 / 2)).hasDerivAt.congr_deriv
    (by rw [show p + (1 / 2 : ℂ) - 1 = p - 1 / 2 by ring])
  have hc1 : κ ^ (p - 1) * κ ^ (1 / 2 : ℂ) = κ ^ (p - 1 / 2) := by
    rw [← Complex.cpow_add _ _ hκ0]; congr 1; ring
  have hc2 : κ ^ (p + 1 / 2) * κ ^ (1 / 2 : ℂ) = κ * κ ^ p := by
    rw [← Complex.cpow_add _ _ hκ0, show p + 1 / 2 + 1 / 2 = 1 + p by ring,
      Complex.cpow_add _ _ hκ0, Complex.cpow_one]
  refine (((hp1.const_mul p).add (hp2.const_mul σ)).mul (hasDerivAt_airy_exp hκ)).congr_deriv ?_
  dsimp only [E, Pi.add_apply]
  rw [show (p * ((p - 1) * κ ^ (p - 2)) + σ * ((p + 1 / 2) * κ ^ (p - 1 / 2))) * E κ +
      (p * κ ^ (p - 1) + σ * κ ^ (p + 1 / 2)) * (σ * κ ^ (1 / 2 : ℂ) * E κ) =
    (σ ^ 2 * (κ ^ (p + 1 / 2) * κ ^ (1 / 2 : ℂ)) + (σ * (p + 1 / 2) + σ * p) * κ ^ (p - 1 / 2) +
      p * (p - 1) * κ ^ (p - 2)) * E κ by rw [← hc1]; ring, hσ2, one_mul, hc2,
    show σ * (p + 1 / 2) + σ * p = -3 * σ * (n : ℂ) by dsimp [p]; ring,
    show p * (p - 1) = (36 * (n : ℂ) ^ 2 + 36 * (n : ℂ) + 5) / 16 by dsimp [p]; ring]

/-- Finite-order Airy ODE remainder for `airyPartialSum σ (N + 1)`. -/
theorem airyPartialSum_ode_remainder {σ : ℂ} (hσ : σ = -1 ∨ σ = 1) (N : ℕ) {κ : ℂ}
    (hκ : κ ∈ Complex.slitPlane) :
    deriv (deriv (airyPartialSum σ (N + 1))) κ - κ * airyPartialSum σ (N + 1) κ =
      (1 / (2 * (Real.pi : ℂ) ^ (1 / 2 : ℂ))) * airySectorCoeff σ N *
        ((36 * (N : ℂ) ^ 2 + 36 * (N : ℂ) + 5) / 16) *
        κ ^ (-1 / 4 - (3 : ℂ) / 2 * N - 2) * Complex.exp (σ / 2 * airyA * κ ^ (3 / 2 : ℂ)) := by
  let c₀ : ℂ := 1 / (2 * (Real.pi : ℂ) ^ (1 / 2 : ℂ))
  let E : ℂ → ℂ := fun w ↦ Complex.exp (σ / 2 * airyA * w ^ (3 / 2 : ℂ))
  let φ : ℕ → ℂ → ℂ := fun n w ↦ w ^ (-1 / 4 - (3 : ℂ) / 2 * n) * E w
  let ψ : ℕ → ℂ → ℂ := fun n w ↦ ((-1 / 4 - (3 : ℂ) / 2 * n) *
    w ^ (-1 / 4 - (3 : ℂ) / 2 * n - 1) + σ * w ^ (-1 / 4 - (3 : ℂ) / 2 * n + 1 / 2)) * E w
  have heq : ∀ w ∈ Complex.slitPlane, airyPartialSum σ (N + 1) w =
      c₀ * ∑ n ∈ Finset.range (N + 1), airySectorCoeff σ n * φ n w := fun w hw ↦ by
    rw [airyPartialSum_apply, mul_assoc c₀, mul_assoc c₀, Finset.mul_sum]
    refine congrArg (c₀ * ·) (Finset.sum_congr rfl fun n _ ↦ ?_)
    have hpow : w ^ (-1 / 4 : ℂ) * w ^ (-(3 : ℂ) / 2 * n) = w ^ (-1 / 4 - (3 : ℂ) / 2 * n) := by
      rw [← Complex.cpow_add _ _ (Complex.slitPlane_ne_zero hw)]; congr 1; ring
    dsimp [φ]; linear_combination airySectorCoeff σ n * E w * hpow
  have hd1 : ∀ w ∈ Complex.slitPlane, deriv (airyPartialSum σ (N + 1)) w =
      c₀ * ∑ n ∈ Finset.range (N + 1), airySectorCoeff σ n * ψ n w := fun w hw ↦
    (((HasDerivAt.fun_sum fun n _ ↦ (hasDerivAt_airy_monomial hw n).const_mul _).const_mul
      c₀).congr_of_eventuallyEq (Filter.eventually_of_mem
        (Complex.isOpen_slitPlane.mem_nhds hw) fun z hz ↦ heq z hz)).deriv
  have hd2 := ((HasDerivAt.fun_sum fun n _ ↦
    (hasDerivAt_airy_monomial_second hκ hσ n).const_mul (airySectorCoeff σ n)).const_mul
    c₀).congr_of_eventuallyEq (Filter.eventually_of_mem
      (Complex.isOpen_slitPlane.mem_nhds hκ) fun z hz ↦ hd1 z hz)
  let q : ℕ → ℂ := fun n ↦ (36 * (n : ℂ) ^ 2 + 36 * (n : ℂ) + 5) / 16
  rw [hd2.deriv, heq κ hκ, mul_left_comm κ c₀, ← mul_sub]
  have hs : (∑ n ∈ Finset.range (N + 1), airySectorCoeff σ n *
      ((κ * κ ^ (-1 / 4 - (3 : ℂ) / 2 * n) + (-3 * σ * (n : ℂ)) *
        κ ^ (-1 / 4 - (3 : ℂ) / 2 * n - 1 / 2) + q n * κ ^ (-1 / 4 - (3 : ℂ) / 2 * n - 2)) *
        E κ)) - κ * ∑ n ∈ Finset.range (N + 1), airySectorCoeff σ n * φ n κ =
      (∑ n ∈ Finset.range (N + 1), airySectorCoeff σ n * (-3 * σ * (n : ℂ)) *
        κ ^ (-1 / 4 - (3 : ℂ) / 2 * n - 1 / 2) * E κ) +
      (∑ n ∈ Finset.range (N + 1), airySectorCoeff σ n * q n *
        κ ^ (-1 / 4 - (3 : ℂ) / 2 * n - 2) * E κ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by dsimp [φ, q]; ring
  rw [hs, Finset.sum_range_succ']; simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
  have hzero : ∑ n ∈ Finset.range N, (airySectorCoeff σ (n + 1) * (-3 * σ * ((n + 1 : ℕ) : ℂ)) *
      κ ^ (-1 / 4 - (3 : ℂ) / 2 * ((n + 1 : ℕ) : ℂ) - 1 / 2) * E κ +
      airySectorCoeff σ n * q n * κ ^ (-1 / 4 - (3 : ℂ) / 2 * n - 2) * E κ) = 0 :=
    Finset.sum_eq_zero fun n _ ↦ by
      push_cast; rw [show -1 / 4 - (3 : ℂ) / 2 * ((n : ℂ) + 1) - 1 / 2 =
        -1 / 4 - (3 : ℂ) / 2 * n - 2 by ring]
      dsimp [q]; linear_combination κ ^ (-1 / 4 - (3 : ℂ) / 2 * n - 2) * E κ *
        airyTransCoeff_ode_cancellation hσ n
  rw [Finset.sum_range_succ, ← add_assoc, ← Finset.sum_add_distrib, hzero, zero_add]
  dsimp [c₀, E, q]; ring

private noncomputable def airyTransCoeffReal (n : ℕ) : ℝ := (1 / (2 * Real.pi)) *
  (4 / 3 : ℝ) ^ (-(n : ℤ)) * Real.Gamma ((n : ℝ) + 5 / 6) *
  Real.Gamma ((n : ℝ) + 1 / 6) / (n.factorial : ℝ)

private lemma airyTransCoeff_eq_ofReal (n : ℕ) : airyTransCoeff n = (airyTransCoeffReal n : ℂ) := by
  rw [airyTransCoeff_apply, airyTransCoeffReal, airyA_def]
  have hg (c : ℝ) : Complex.Gamma ((n : ℂ) + (c : ℂ)) = (Real.Gamma ((n : ℝ) + c) : ℂ) := by
    simpa [Complex.ofReal_add] using Complex.Gamma_ofReal ((n : ℝ) + c)
  rw [show (4 / 3 : ℂ) ^ (-(n : ℤ)) = (((4 / 3 : ℝ) ^ (-(n : ℤ)) : ℝ) : ℂ) by push_cast; rfl,
    show (5 / 6 : ℂ) = ((5 / 6 : ℝ) : ℂ) by norm_num,
    show (1 / 6 : ℂ) = ((1 / 6 : ℝ) : ℂ) by norm_num, hg (5 / 6), hg (1 / 6)]
  push_cast; rfl

/-- Sharp Gevrey-1 bound `‖a_n‖ ≤ (3/4)^n n!` (`A = 4/3`). -/
theorem norm_airyTransCoeff_le (n : ℕ) :
    ‖airyTransCoeff n‖ ≤ (3 / 4 : ℝ) ^ n * (n.factorial : ℝ) := by
  have hpos : 0 ≤ airyTransCoeffReal n := by
    dsimp [airyTransCoeffReal]
    have h1 := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 5 / 6)
    have h2 := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1 / 6); positivity
  have hbound : ∀ m : ℕ, airyTransCoeffReal m ≤ (3 / 4 : ℝ) ^ m * (m.factorial : ℝ) := by
    intro m; induction m with
    | zero =>
      have h0 := congrArg Complex.re airyTransCoeff_zero
      rw [airyTransCoeff_eq_ofReal 0, Complex.ofReal_re, Complex.one_re] at h0; simp [h0]
    | succ m ih =>
      have hsucc := congrArg Complex.re (airyTransCoeff_succ m)
      rw [airyTransCoeff_eq_ofReal (m + 1), airyTransCoeff_eq_ofReal m,
        show (36 * (m : ℂ) ^ 2 + 36 * (m : ℂ) + 5) / (48 * ((m : ℂ) + 1)) =
          (((36 * (m : ℝ) ^ 2 + 36 * (m : ℝ) + 5) / (48 * ((m : ℝ) + 1)) : ℝ) : ℂ) by
          push_cast; rfl, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re] at hsucc
      have hpoly : (36 * (m : ℝ) ^ 2 + 36 * (m : ℝ) + 5) / (48 * ((m : ℝ) + 1)) ≤
          (3 / 4 : ℝ) * ((m : ℝ) + 1) := by
        rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (m : ℝ)]
      rw [hsucc]; exact (mul_le_mul ih hpoly (by positivity) (by positivity)).trans_eq
        (by rw [pow_succ', Nat.factorial_succ]; push_cast; ring)
  rw [airyTransCoeff_eq_ofReal, Complex.norm_real, Real.norm_of_nonneg hpos]; exact hbound n

theorem isGevreySeries_airyTransCoeff : Asymptotics.IsGevreySeries 1 airyTransCoeff :=
  ⟨1, zero_lt_one, 3 / 4, by norm_num,
    fun n ↦ by simpa [Real.rpow_one] using norm_airyTransCoeff_le n⟩

theorem le_radius_borelTransform_airyTransCoeff :
    (4 / 3 : ℝ≥0∞) ≤ (PowerSeries.borelTransform (PowerSeries.mk airyTransCoeff)).radius := by
  have h := PowerSeries.ofReal_inv_le_radius_borelTransform_of_bound (K := ℂ)
    (f := PowerSeries.mk airyTransCoeff) (C := 1) (A := 3 / 4) (by norm_num) fun n ↦ by
      simpa using norm_airyTransCoeff_le n
  rwa [show (3 / 4 : ℝ)⁻¹ = (4 / 3 : ℝ) by norm_num, ENNReal.ofReal_div_of_pos (by norm_num),
    show ENNReal.ofReal 4 = 4 by norm_num, show ENNReal.ofReal 3 = 3 by norm_num] at h

/-- Taylor coefficients `b_ℓ^{(0)} = (d^ℓ Ai / dκ^ℓ)|_{κ₀}`. -/
noncomputable def airyTaylorCoeff (κ₀ : ℂ) (ℓ : ℕ) : ℂ := iteratedDeriv ℓ TauCeti.airyAi κ₀
theorem airyTaylorCoeff_def :
    airyTaylorCoeff = fun κ₀ ℓ ↦ iteratedDeriv ℓ TauCeti.airyAi κ₀ := by rfl
@[simp] theorem airyTaylorCoeff_apply (κ₀ : ℂ) (ℓ : ℕ) :
    airyTaylorCoeff κ₀ ℓ = iteratedDeriv ℓ TauCeti.airyAi κ₀ := by rfl

theorem airyTaylorCoeff_two (κ₀ : ℂ) : airyTaylorCoeff κ₀ 2 = κ₀ * airyTaylorCoeff κ₀ 0 := by
  simpa [airyTaylorCoeff_apply, iteratedDeriv_succ, iteratedDeriv_zero] using
    TauCeti.deriv_deriv_airyAi κ₀

/-- Airy Taylor-coefficient recurrence `\label{eq:recursion-k0}`:
`b_{ℓ+2} = ℓ b_{ℓ-1} + κ₀ b_ℓ` for all `ℓ ≥ 1`. -/
theorem airyTaylorCoeff_recur (κ₀ : ℂ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : airyTaylorCoeff κ₀ (ℓ + 2) =
    (ℓ : ℂ) * airyTaylorCoeff κ₀ (ℓ - 1) + κ₀ * airyTaylorCoeff κ₀ ℓ := by
  simp only [airyTaylorCoeff_apply]
  have hiter : iteratedDeriv (ℓ + 2) TauCeti.airyAi κ₀ =
      iteratedDeriv ℓ (id * TauCeti.airyAi) κ₀ := by
    rw [iteratedDeriv_eq_iterate, Function.iterate_add_apply,
      show deriv^[2] TauCeti.airyAi = id * TauCeti.airyAi from funext TauCeti.deriv_deriv_airyAi,
      ← iteratedDeriv_eq_iterate]
  rw [hiter, iteratedDeriv_mul contDiffAt_id
    ((TauCeti.contDiff_airyAi.of_le (by simp)).contDiffAt (x := κ₀)),
    Finset.sum_range_succ', show ℓ = (ℓ - 1) + 1 by omega, Finset.sum_range_succ']
  have hrest : ∑ x ∈ Finset.range (ℓ - 1),
      ((ℓ - 1 + 1 : ℕ).choose (x + 1 + 1) : ℂ) * iteratedDeriv (x + 1 + 1) (id : ℂ → ℂ) κ₀ *
        iteratedDeriv (ℓ - 1 + 1 - (x + 1 + 1)) TauCeti.airyAi κ₀ = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by
      have h0 : iteratedDeriv (x + 1 + 1) (id : ℂ → ℂ) κ₀ = 0 := by
        rw [iteratedDeriv_eq_iterate, show x + 1 + 1 = x + 2 by ring,
          Function.iterate_add_apply, show deriv^[2] (id : ℂ → ℂ) = 0 from funext fun _ ↦ by simp]
        simp [← iteratedDeriv_eq_iterate]
      rw [h0]; ring
  rw [hrest]; simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, one_mul,
    iteratedDeriv_zero, iteratedDeriv_one, deriv_id, id_eq, zero_add]
  rw [show ℓ - 1 + 1 = ℓ by omega, Nat.sub_zero, Nat.sub_one]; ring

theorem airyAi_hasSum_taylorSeries (κ₀ κ : ℂ) :
    HasSum (fun ℓ : ℕ ↦ airyTaylorCoeff κ₀ ℓ / (ℓ.factorial : ℂ) * (κ - κ₀) ^ ℓ)
      (TauCeti.airyAi κ) :=
  (Complex.hasSum_taylorSeries_of_entire TauCeti.differentiable_airyAi κ₀ κ).congr_fun fun ℓ ↦ by
    simp only [smul_eq_mul, airyTaylorCoeff_apply]; ring

theorem deriv_airyAi_hasSum_taylorSeries (κ₀ κ : ℂ) :
    HasSum (fun ℓ : ℕ ↦ airyTaylorCoeff κ₀ (ℓ + 1) / (ℓ.factorial : ℂ) * (κ - κ₀) ^ ℓ)
      (deriv TauCeti.airyAi κ) :=
  (Complex.hasSum_taylorSeries_of_entire (fun z ↦ (TauCeti.analyticOnNhd_airyAi.deriv z
    (mem_univ z)).differentiableAt) κ₀ κ).congr_fun fun ℓ ↦ by
    simp only [smul_eq_mul, airyTaylorCoeff_apply, iteratedDeriv_succ']; ring

private lemma tendstoUniformlyOn_entire_taylor {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (κ₀ : ℂ) (R : ℝ) : TendstoUniformlyOn
      (fun M ε ↦ ∑ ℓ ∈ Finset.range M, iteratedDeriv ℓ f κ₀ / (ℓ.factorial : ℂ) * ε ^ ℓ)
      (fun ε ↦ f (κ₀ + ε)) atTop (Metric.closedBall (0 : ℂ) R) := by
  by_cases hR : R < 0
  · rw [Metric.closedBall_eq_empty.mpr hR]; exact tendstoUniformlyOn_empty
  · push Not at hR
    let R1 : ℝ := R + 1; have hR1 : 0 < R1 := by linarith
    let t : ℕ → ℂ := fun ℓ ↦ iteratedDeriv ℓ f κ₀ / (ℓ.factorial : ℂ) * (R1 : ℂ) ^ ℓ
    have hs : HasSum t (f (κ₀ + (R1 : ℂ))) :=
      (Complex.hasSum_taylorSeries_of_entire hf κ₀ (κ₀ + (R1 : ℂ))).congr_fun fun ℓ ↦ by
        simp only [t, smul_eq_mul, add_sub_cancel_left]; ring
    obtain ⟨N, hN⟩ := ((by simpa using hs.summable.tendsto_atTop_zero.norm :
      Tendsto (fun ℓ ↦ ‖t ℓ‖) atTop (𝓝 0)).eventually
      (gt_mem_nhds zero_lt_one)).exists_forall_of_atTop
    let C : ℝ := 1 + ∑ j ∈ Finset.range N, ‖t j‖
    have hbd (ℓ : ℕ) : ‖t ℓ‖ ≤ C := by
      by_cases hℓ : N ≤ ℓ
      · linarith [hN ℓ hℓ, Finset.sum_nonneg (s := Finset.range N) fun j _ ↦ norm_nonneg (t j)]
      · linarith [Finset.single_le_sum (s := Finset.range N) (fun j _ ↦ norm_nonneg (t j))
          (Finset.mem_range.mpr (lt_of_not_ge hℓ))]
    have hgeom : Summable (fun ℓ : ℕ ↦ C * (R / R1) ^ ℓ) := (summable_geometric_of_lt_one
      (by positivity) ((div_lt_one hR1).mpr (by linarith))).mul_left C
    refine (tendstoUniformlyOn_tsum_nat (f := fun ℓ ε ↦
      iteratedDeriv ℓ f κ₀ / (ℓ.factorial : ℂ) * ε ^ ℓ) hgeom fun ℓ ε hε ↦ ?_).congr_right
      fun ε _ ↦ ((Complex.hasSum_taylorSeries_of_entire hf κ₀ (κ₀ + ε)).congr_fun
        fun ℓ ↦ by simp only [smul_eq_mul, add_sub_cancel_left]; ring).tsum_eq
    rw [Metric.mem_closedBall, dist_zero_right] at hε
    have hcoef : ‖iteratedDeriv ℓ f κ₀ / (ℓ.factorial : ℂ)‖ * R1 ^ ℓ ≤ C := by
      simpa [t, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR1.le] using hbd ℓ
    rw [norm_mul, norm_pow]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hε ℓ)
      (norm_nonneg _)).trans ?_
    rw [show ‖iteratedDeriv ℓ f κ₀ / (ℓ.factorial : ℂ)‖ * R ^ ℓ =
      (‖iteratedDeriv ℓ f κ₀ / (ℓ.factorial : ℂ)‖ * R1 ^ ℓ) * (R / R1) ^ ℓ by
        rw [div_pow]; field_simp [(pow_pos hR1 ℓ).ne']]
    exact mul_le_mul_of_nonneg_right hcoef (by positivity)

theorem tendstoUniformlyOn_airyAi_taylorPartialSum (κ₀ : ℂ) (R : ℝ) :
    TendstoUniformlyOn
      (fun M ε ↦ ∑ ℓ ∈ Finset.range M, airyTaylorCoeff κ₀ ℓ / (ℓ.factorial : ℂ) * ε ^ ℓ)
      (fun ε ↦ TauCeti.airyAi (κ₀ + ε)) atTop (Metric.closedBall (0 : ℂ) R) := by
  simpa [airyTaylorCoeff_apply] using
    tendstoUniformlyOn_entire_taylor TauCeti.differentiable_airyAi κ₀ R

theorem tendstoUniformlyOn_deriv_airyAi_taylorPartialSum (κ₀ : ℂ) (R : ℝ) :
    TendstoUniformlyOn
      (fun M ε ↦ ∑ ℓ ∈ Finset.range M, airyTaylorCoeff κ₀ (ℓ + 1) / (ℓ.factorial : ℂ) * ε ^ ℓ)
      (fun ε ↦ deriv TauCeti.airyAi (κ₀ + ε)) atTop (Metric.closedBall (0 : ℂ) R) := by
  simpa [airyTaylorCoeff_apply, iteratedDeriv_succ'] using tendstoUniformlyOn_entire_taylor
    (fun z ↦ (TauCeti.analyticOnNhd_airyAi.deriv z (mem_univ z)).differentiableAt) κ₀ R

/-- Normalized Airy function `Ai_R(κ) = 2 √π κ^{1/4} e^{(2/3) κ^{3/2}} Ai(κ)`. -/
noncomputable def airyNormalized (κ : ℂ) : ℂ := 2 * (Real.pi : ℂ) ^ (1 / 2 : ℂ) *
  κ ^ (1 / 4 : ℂ) * Complex.exp ((2 / 3 : ℂ) * κ ^ (3 / 2 : ℂ)) * TauCeti.airyAi κ
theorem airyNormalized_def : airyNormalized = fun κ ↦ 2 * (Real.pi : ℂ) ^ (1 / 2 : ℂ) *
    κ ^ (1 / 4 : ℂ) * Complex.exp ((2 / 3 : ℂ) * κ ^ (3 / 2 : ℂ)) * TauCeti.airyAi κ := by rfl
@[simp] theorem airyNormalized_apply (κ : ℂ) : airyNormalized κ = 2 * (Real.pi : ℂ) ^ (1 / 2 : ℂ) *
    κ ^ (1 / 4 : ℂ) * Complex.exp ((2 / 3 : ℂ) * κ ^ (3 / 2 : ℂ)) * TauCeti.airyAi κ := by rfl

theorem airyNormalized_eq_airyA (κ : ℂ) : airyNormalized κ = 2 * (Real.pi : ℂ) ^ (1 / 2 : ℂ) *
    κ ^ (1 / 4 : ℂ) * Complex.exp ((1 / 2 : ℂ) * airyA * κ ^ (3 / 2 : ℂ)) * TauCeti.airyAi κ := by
  rw [airyNormalized_apply, airyA_def, show (1 / 2 : ℂ) * (4 / 3 : ℂ) = 2 / 3 by norm_num]

theorem differentiableOn_airyNormalized_slitPlane :
    DifferentiableOn ℂ airyNormalized Complex.slitPlane := fun κ hκ ↦
  (((((Complex.hasStrictDerivAt_cpow_const hκ (c := (1 / 4 : ℂ))).hasDerivAt.differentiableAt
    |>.const_mul (2 * (Real.pi : ℂ) ^ (1 / 2 : ℂ))).mul
    (((Complex.hasStrictDerivAt_cpow_const hκ (c := (3 / 2 : ℂ))).hasDerivAt.differentiableAt
      |>.const_mul (2 / 3 : ℂ)).cexp)).mul
    (TauCeti.differentiable_airyAi κ))).differentiableWithinAt

/-- Borel-Laplace ray integral in `κ^{3/2}` along direction `u` (line 2701). -/
noncomputable def airyRayLaplace (B : ℂ → ℂ) (u κ : ℂ) : ℂ :=
  ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-κ ^ (3 / 2 : ℂ) * (t : ℂ) * u) * B ((t : ℂ) * u)
theorem airyRayLaplace_def : airyRayLaplace = fun B u κ ↦ ∫ t in Set.Ioi (0 : ℝ),
    Complex.exp (-κ ^ (3 / 2 : ℂ) * (t : ℂ) * u) * B ((t : ℂ) * u) := by rfl
@[simp] theorem airyRayLaplace_apply (B : ℂ → ℂ) (u κ : ℂ) : airyRayLaplace B u κ =
    ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-κ ^ (3 / 2 : ℂ) * (t : ℂ) * u) *
    B ((t : ℂ) * u) := by rfl

/-- Differentiation under the integral sign for `airyRayLaplace B u` (`\label{app:Airy}`,
line 2708). -/
theorem hasDerivAt_airyRayLaplace {B : ℂ → ℂ} {u κ₀ : ℂ} {M σ : ℝ}
    (hκ₀ : κ₀ ∈ Complex.slitPlane)
    (hB_meas : AEStronglyMeasurable (fun t : ℝ ↦ B ((t : ℂ) * u)) (volume.restrict (Ioi 0)))
    (hB_exp : ∀ t : ℝ, 0 ≤ t → ‖B ((t : ℂ) * u)‖ ≤ M * Real.exp (σ * t))
    (hκ₀_re : σ < (κ₀ ^ (3 / 2 : ℂ) * u).re) : HasDerivAt (airyRayLaplace B u)
      (-(3 / 2 : ℂ) * κ₀ ^ (1 / 2 : ℂ) * airyRayLaplace (fun ξ ↦ ξ * B ξ) u κ₀) κ₀ := by
  let δ : ℝ := ((κ₀ ^ (3 / 2 : ℂ) * u).re - σ) / 2; have hδ : 0 < δ := half_pos (sub_pos.mpr hκ₀_re)
  have hM0 : 0 ≤ M := by simpa using (norm_nonneg _).trans (hB_exp 0 le_rfl)
  let C₁ : ℝ := ‖-(3 / 2 : ℂ) * κ₀ ^ (1 / 2 : ℂ)‖ + 1
  let S : Set ℂ := {w : ℂ | w ∈ Complex.slitPlane ∧ σ + δ < (w ^ (3 / 2 : ℂ) * u).re ∧
    ‖-(3 / 2 : ℂ) * w ^ (1 / 2 : ℂ)‖ < C₁}
  have hS_open : IsOpen S := by
    have h1 : IsOpen {w : ℂ | w ∈ Complex.slitPlane ∧ σ + δ < (w ^ (3 / 2 : ℂ) * u).re} :=
      (Complex.continuous_re.comp_continuousOn ((continuousOn_id.cpow_const
        (b := (3 / 2 : ℂ)) fun _ hw ↦ hw).mul continuousOn_const)).isOpen_inter_preimage
        Complex.isOpen_slitPlane (isOpen_Ioi (a := σ + δ))
    have h2 : IsOpen {w : ℂ | w ∈ Complex.slitPlane ∧ ‖-(3 / 2 : ℂ) * w ^ (1 / 2 : ℂ)‖ < C₁} :=
      (continuous_norm.comp_continuousOn (continuousOn_const.mul
        (continuousOn_id.cpow_const (b := (1 / 2 : ℂ)) fun _ hw ↦ hw))).isOpen_inter_preimage
        Complex.isOpen_slitPlane (isOpen_Iio (a := C₁))
    convert h1.inter h2 using 1; ext w; simp only [S, mem_inter_iff, mem_ofPred_eq]; tauto
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hS_open κ₀
    ⟨hκ₀, by dsimp [δ]; linarith, by dsimp [C₁]; linarith⟩
  let F : ℂ → ℝ → ℂ := fun w t ↦ Complex.exp (-w ^ (3 / 2 : ℂ) * (t : ℂ) * u) * B ((t : ℂ) * u)
  let F' : ℂ → ℝ → ℂ := fun w t ↦ -(3 / 2 : ℂ) * w ^ (1 / 2 : ℂ) * ((t : ℂ) * u) * F w t
  have hF_int : Integrable (F κ₀) (volume.restrict (Ioi 0)) :=
    (integrableOn_exp_neg_mul_of_bound hB_meas hB_exp hκ₀_re).congr_fun
      (fun t _ ↦ by dsimp [F]; congr 2; ring) measurableSet_Ioi
  have h_bound : ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ w ∈ Metric.ball κ₀ r,
      ‖F' w t‖ ≤ C₁ * ‖u‖ * M * t * Real.exp (-(δ * t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) w hw
    have hwS := hball hw
    have hre : (-w ^ (3 / 2 : ℂ) * (t : ℂ) * u).re = -(w ^ (3 / 2 : ℂ) * u).re * t := by
      rw [show -w ^ (3 / 2 : ℂ) * (t : ℂ) * u = -(w ^ (3 / 2 : ℂ) * u) * (t : ℂ) by ring,
        Complex.re_mul_ofReal, Complex.neg_re]
    have hexp : Real.exp (-(w ^ (3 / 2 : ℂ) * u).re * t) * Real.exp (σ * t) ≤
        Real.exp (-(δ * t)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [ht.le, hwS.2.1])
    dsimp [F', F]; rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_exp, hre,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, ← norm_mul (-(3 / 2 : ℂ))]
    calc _ ≤ C₁ * (t * ‖u‖) * (Real.exp (-(w ^ (3 / 2 : ℂ) * u).re * t) *
          (M * Real.exp (σ * t))) := by gcongr; exacts [hwS.2.2.le, hB_exp t ht.le]
      _ = C₁ * ‖u‖ * M * t * (Real.exp (-(w ^ (3 / 2 : ℂ) * u).re * t) * Real.exp (σ * t)) := by
          ring
      _ ≤ _ := by gcongr
  have h_diff : ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ w ∈ Metric.ball κ₀ r,
      HasDerivAt (F · t) (F' w t) w := Eventually.of_forall fun t w hw ↦ by
    have h32 : HasDerivAt (fun z : ℂ ↦ z ^ (3 / 2 : ℂ)) ((3 / 2 : ℂ) * w ^ (1 / 2 : ℂ)) w :=
      (Complex.hasStrictDerivAt_cpow_const (hball hw).1 (c := (3 / 2 : ℂ))).hasDerivAt.congr_deriv
        (by rw [show (3 / 2 : ℂ) - 1 = 1 / 2 by norm_num])
    exact (((h32.neg.mul_const (t : ℂ)).mul_const u).cexp.mul_const (B ((t : ℂ) * u))).congr_deriv
      (by dsimp [F', F]; ring)
  have hint_eq : ∫ t in Ioi (0 : ℝ), F' κ₀ t =
      -(3 / 2 : ℂ) * κ₀ ^ (1 / 2 : ℂ) * airyRayLaplace (fun ξ ↦ ξ * B ξ) u κ₀ := by
    rw [airyRayLaplace_apply, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp [F', F]; ring
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds κ₀ hr)
    (Eventually.of_forall fun w ↦ (by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (-w ^ (3 / 2 : ℂ) * (t : ℂ) * u)).aestronglyMeasurable.mul hB_meas) hF_int
    (((by fun_prop : Continuous fun t : ℝ ↦ -(3 / 2 : ℂ) * κ₀ ^ (1 / 2 : ℂ) * ((t : ℂ) * u) *
      Complex.exp (-κ₀ ^ (3 / 2 : ℂ) * (t : ℂ) * u)).aestronglyMeasurable.mul hB_meas).congr
      (Eventually.of_forall fun t ↦ by dsimp [F', F]; ring))
    h_bound (integrableOn_mul_exp_neg (C₁ * ‖u‖ * M) δ hδ) h_diff).2
  rw [hint_eq] at hres; simpa [airyRayLaplace_def, F] using hres

theorem differentiableOn_airyRayLaplace {B : ℂ → ℂ} {u : ℂ} {M σ : ℝ}
    (hB_meas : AEStronglyMeasurable (fun t : ℝ ↦ B ((t : ℂ) * u)) (volume.restrict (Ioi 0)))
    (hB_exp : ∀ t : ℝ, 0 ≤ t → ‖B ((t : ℂ) * u)‖ ≤ M * Real.exp (σ * t)) :
    DifferentiableOn ℂ (airyRayLaplace B u)
      {w : ℂ | w ∈ Complex.slitPlane ∧ σ < (w ^ (3 / 2 : ℂ) * u).re} := fun _ hw ↦
  (hasDerivAt_airyRayLaplace hw.1 hB_meas hB_exp hw.2).differentiableAt.differentiableWithinAt

theorem deriv_airyRayLaplace {B : ℂ → ℂ} {u κ₀ : ℂ} {M σ : ℝ}
    (hκ₀ : κ₀ ∈ Complex.slitPlane)
    (hB_meas : AEStronglyMeasurable (fun t : ℝ ↦ B ((t : ℂ) * u)) (volume.restrict (Ioi 0)))
    (hB_exp : ∀ t : ℝ, 0 ≤ t → ‖B ((t : ℂ) * u)‖ ≤ M * Real.exp (σ * t))
    (hκ₀_re : σ < (κ₀ ^ (3 / 2 : ℂ) * u).re) : deriv (airyRayLaplace B u) κ₀ =
      -(3 / 2 : ℂ) * κ₀ ^ (1 / 2 : ℂ) * airyRayLaplace (fun ξ ↦ ξ * B ξ) u κ₀ :=
  (hasDerivAt_airyRayLaplace hκ₀ hB_meas hB_exp hκ₀_re).deriv

/-- Iterated `(d/dκ)^{ℓ+1}` Borel-Laplace derivative formula (`\label{app:Airy}`, line 2708). -/
theorem iteratedDeriv_airyRayLaplace_succ {B : ℂ → ℂ} {u κ₀ : ℂ} {M σ : ℝ} (ℓ : ℕ)
    (hκ₀ : κ₀ ∈ Complex.slitPlane)
    (hB_meas : AEStronglyMeasurable (fun t : ℝ ↦ B ((t : ℂ) * u)) (volume.restrict (Ioi 0)))
    (hB_exp : ∀ t : ℝ, 0 ≤ t → ‖B ((t : ℂ) * u)‖ ≤ M * Real.exp (σ * t))
    (hκ₀_re : σ < (κ₀ ^ (3 / 2 : ℂ) * u).re) :
    iteratedDeriv (ℓ + 1) (fun w ↦ u * airyRayLaplace B u w) κ₀ = -(3 / 2 : ℂ) *
      iteratedDeriv ℓ (fun w ↦ w ^ (1 / 2 : ℂ) * (u * airyRayLaplace (fun ξ ↦ ξ * B ξ) u w))
        κ₀ := by
  have hS_open : IsOpen {w : ℂ | w ∈ Complex.slitPlane ∧ σ < (w ^ (3 / 2 : ℂ) * u).re} :=
    (Complex.continuous_re.comp_continuousOn ((continuousOn_id.cpow_const (b := (3 / 2 : ℂ))
      fun _ hw ↦ hw).mul continuousOn_const)).isOpen_inter_preimage Complex.isOpen_slitPlane
      (isOpen_Ioi (a := σ))
  have hloc : deriv (fun w ↦ u * airyRayLaplace B u w) =ᶠ[𝓝 κ₀] fun w ↦
      -(3 / 2 : ℂ) * (w ^ (1 / 2 : ℂ) * (u * airyRayLaplace (fun ξ ↦ ξ * B ξ) u w)) :=
    Filter.eventually_of_mem (hS_open.mem_nhds ⟨hκ₀, hκ₀_re⟩) fun w hw ↦ by
      rw [((hasDerivAt_airyRayLaplace hw.1 hB_meas hB_exp hw.2).const_mul u).deriv]; ring
  rw [iteratedDeriv_succ', hloc.iteratedDeriv_eq, iteratedDeriv_const_mul_field]

end

end Papers.arxiv_2606_12529
