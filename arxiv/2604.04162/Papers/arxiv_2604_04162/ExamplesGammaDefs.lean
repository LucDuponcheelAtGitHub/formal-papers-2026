module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Fontinha, Jorge Buescu, Jaouen
   Ramalho, "Laplace measure transitions and ghosts for meromorphic functions",
   arXiv:2604.04162, https://arxiv.org/abs/2604.04162. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric

/-!
# Gamma Quotient Example (`ex:gamma`): Definitions and Contiguous Identities

Definitions of `gammaQuotient`, `gammaBaseFn`, `gammaLeftCoeff`, `gammaRightCoeff`, `gammaLeftFn`,
`gammaRightFn`, complex Euler integral representation for `Complex.kummerM`, and contiguous
recurrences from Example 5.4 (L792–834) of Fontinha–Buescu–Ramalho
(`arXiv:2604.04162`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2604_04162

open Filter MeasureTheory Set
open scoped Interval Topology Nat Polynomial

/-! ### 1. Definitions (`ex:gamma`, L799–834) -/

/-- The meromorphic Gamma quotient $\Gamma(a : b ;\, s) = \Gamma(s)\Gamma(a - s)/\Gamma(b - s)$.
-/
noncomputable def gammaQuotient (a b s : ℂ) : ℂ :=
  Complex.Gamma s * Complex.Gamma (a - s) / Complex.Gamma (b - s)

/-- Function-level unfolding of `gammaQuotient`. -/
theorem gammaQuotient_def (a b : ℂ) : gammaQuotient a b = fun s : ℂ ↦
    Complex.Gamma s * Complex.Gamma (a - s) / Complex.Gamma (b - s) := by rfl

/-- Pointwise evaluation of `gammaQuotient`. -/
@[simp, grind =] theorem gammaQuotient_apply (a b s : ℂ) : gammaQuotient a b s =
    Complex.Gamma s * Complex.Gamma (a - s) / Complex.Gamma (b - s) := by rfl

/-- Central determining function $f_0(t) = \frac{\Gamma(a)}{\Gamma(b)} {}_1F_1(a; b; -e^{-t})$ on
$\Omega_{0, \mathrm{Re}\,a}$. -/
noncomputable def gammaBaseFn (a b : ℂ) (t : ℝ) : ℂ :=
  (Complex.Gamma a / Complex.Gamma b) * Complex.kummerM a b (-(Real.exp (-t) : ℂ))

/-- Function-level unfolding of `gammaBaseFn`. -/
theorem gammaBaseFn_def (a b : ℂ) : gammaBaseFn a b = fun t : ℝ ↦
    (Complex.Gamma a / Complex.Gamma b) * Complex.kummerM a b (-(Real.exp (-t) : ℂ)) := by rfl

/-- Pointwise evaluation of `gammaBaseFn`. -/
@[simp, grind =] theorem gammaBaseFn_apply (a b : ℂ) (t : ℝ) : gammaBaseFn a b t =
    (Complex.Gamma a / Complex.Gamma b) * Complex.kummerM a b (-(Real.exp (-t) : ℂ)) := by rfl

/-- Residue coefficient of $\Gamma(a : b ;\, s)$ at $s = -j$:
$\frac{(-1)^j}{j!} \frac{\Gamma(a + j)}{\Gamma(b + j)}$. -/
noncomputable def gammaLeftCoeff (a b : ℂ) (j : ℕ) : ℂ :=
  ((-1 : ℂ) ^ j / (j.factorial : ℂ)) * (Complex.Gamma (a + j) / Complex.Gamma (b + j))

/-- Function-level unfolding of `gammaLeftCoeff`. -/
theorem gammaLeftCoeff_def (a b : ℂ) : gammaLeftCoeff a b = fun j : ℕ ↦
    ((-1 : ℂ) ^ j / (j.factorial : ℂ)) * (Complex.Gamma (a + j) / Complex.Gamma (b + j)) := by rfl

/-- Pointwise evaluation of `gammaLeftCoeff`. -/
@[simp, grind =] theorem gammaLeftCoeff_apply (a b : ℂ) (j : ℕ) : gammaLeftCoeff a b j =
    ((-1 : ℂ) ^ j / (j.factorial : ℂ)) * (Complex.Gamma (a + j) / Complex.Gamma (b + j)) := by rfl

/-- Residue coefficient of $\Gamma(a : b ;\, s)$ at $s = a + j$:
$\frac{(-1)^{j+1}}{j!} \frac{\Gamma(a + j)}{\Gamma(b - a - j)}$. -/
noncomputable def gammaRightCoeff (a b : ℂ) (j : ℕ) : ℂ :=
  ((-1 : ℂ) ^ (j + 1) / (j.factorial : ℂ)) * (Complex.Gamma (a + j) / Complex.Gamma (b - a - j))

/-- Function-level unfolding of `gammaRightCoeff`. -/
theorem gammaRightCoeff_def (a b : ℂ) : gammaRightCoeff a b = fun j : ℕ ↦
    ((-1 : ℂ) ^ (j + 1) / (j.factorial : ℂ)) *
      (Complex.Gamma (a + j) / Complex.Gamma (b - a - j)) := by rfl

/-- Pointwise evaluation of `gammaRightCoeff`. -/
@[simp, grind =] theorem gammaRightCoeff_apply (a b : ℂ) (j : ℕ) : gammaRightCoeff a b j =
    ((-1 : ℂ) ^ (j + 1) / (j.factorial : ℂ)) *
      (Complex.Gamma (a + j) / Complex.Gamma (b - a - j)) := by rfl

/-- Shifted determining function $f_{-n}(t)$ on $\Omega_{-n, -n + 1}$. -/
noncomputable def gammaLeftFn (a b : ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  gammaBaseFn a b t - ∑ j ∈ Finset.range n, gammaLeftCoeff a b j * Complex.exp (-(j : ℂ) * t)

/-- Function-level unfolding of `gammaLeftFn`. -/
theorem gammaLeftFn_def (a b : ℂ) (n : ℕ) : gammaLeftFn a b n = fun t : ℝ ↦ gammaBaseFn a b t -
    ∑ j ∈ Finset.range n, gammaLeftCoeff a b j * Complex.exp (-(j : ℂ) * t) := by rfl

/-- Pointwise evaluation of `gammaLeftFn`. -/
@[simp, grind =] theorem gammaLeftFn_apply (a b : ℂ) (n : ℕ) (t : ℝ) : gammaLeftFn a b n t =
    gammaBaseFn a b t -
      ∑ j ∈ Finset.range n, gammaLeftCoeff a b j * Complex.exp (-(j : ℂ) * t) := by rfl

/-- Shifted determining function $f_n(t)$ on $\Omega_{\mathrm{Re}\,a + n - 1, \mathrm{Re}\,a + n}$.
-/
noncomputable def gammaRightFn (a b : ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  gammaBaseFn a b t + ∑ j ∈ Finset.range n, gammaRightCoeff a b j * Complex.exp ((a + j) * t)

/-- Function-level unfolding of `gammaRightFn`. -/
theorem gammaRightFn_def (a b : ℂ) (n : ℕ) : gammaRightFn a b n = fun t : ℝ ↦ gammaBaseFn a b t +
    ∑ j ∈ Finset.range n, gammaRightCoeff a b j * Complex.exp ((a + j) * t) := by rfl

/-- Pointwise evaluation of `gammaRightFn`. -/
@[simp, grind =] theorem gammaRightFn_apply (a b : ℂ) (n : ℕ) (t : ℝ) : gammaRightFn a b n t =
    gammaBaseFn a b t +
      ∑ j ∈ Finset.range n, gammaRightCoeff a b j * Complex.exp ((a + j) * t) := by rfl

/-- At `n = 0`, `gammaLeftFn a b 0` agrees with `gammaBaseFn a b`. -/
@[simp] theorem gammaLeftFn_zero (a b : ℂ) : gammaLeftFn a b 0 = gammaBaseFn a b := by ext; simp

/-- At `n = 0`, `gammaRightFn a b 0` agrees with `gammaBaseFn a b`. -/
@[simp] theorem gammaRightFn_zero (a b : ℂ) : gammaRightFn a b 0 = gammaBaseFn a b := by ext; simp

/-! ### Private Algebraic, Continuity, and Integral Helpers -/

private lemma add_nat_ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) (n : ℕ) : z + n ≠ 0 := fun h ↦ by
  have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma re_pos_ne_zero {z : ℂ} (hz : 0 < z.re) : z ≠ 0 := fun h ↦ by simp [h] at hz

private lemma re_pos_Gamma_ne_zero {z : ℂ} (hz : 0 < z.re) : Complex.Gamma z ≠ 0 :=
  Complex.Gamma_ne_zero fun k hk ↦ add_nat_ne_zero_of_re_pos hz k (by linear_combination hk)


/-- For `∀ n : ℕ, b + n ≠ 0` (in particular `0 < b.re`), `gammaBaseFn a b t` equals
`Complex.Gamma a * Complex.regularizedHGFun {a} {b} (-(Real.exp (-t) : ℂ))`. -/
theorem gammaBaseFn_eq_Gamma_mul_regularizedHGFun (a : ℂ) {b : ℂ}
    (hb : ∀ n : ℕ, b + n ≠ 0) (t : ℝ) :
    gammaBaseFn a b t =
      Complex.Gamma a * Complex.regularizedHGFun {a} {b} (-(Real.exp (-t) : ℂ)) := by
  have hGb : Complex.Gamma b ≠ 0 :=
    Complex.Gamma_ne_zero fun k hk ↦ hb k (by linear_combination hk)
  rw [gammaBaseFn_apply, Complex.kummerM_eq_Gamma_mul_regularizedHGFun a hb]; field_simp [hGb]

/-- Continuity of `gammaBaseFn a b` on `ℝ` for arbitrary `a, b : ℂ`. -/
theorem continuous_gammaBaseFn (a b : ℂ) : Continuous (gammaBaseFn a b) := by
  by_cases hb : ∀ n : ℕ, b + n ≠ 0
  · rw [funext (gammaBaseFn_eq_Gamma_mul_regularizedHGFun a hb)]
    exact continuous_const.mul ((continuousOn_univ.mp
      (Complex.analyticOnNhd_regularizedHGFun_singleton a b).continuousOn).comp (by fun_prop))
  · push Not at hb; obtain ⟨n, hn⟩ := hb
    have hGb := (Complex.Gamma_eq_zero_iff b).mpr ⟨n, by linear_combination hn⟩
    exact (by ext; simp [gammaBaseFn_apply, hGb] : gammaBaseFn a b = fun _ ↦ 0) ▸ continuous_const

/-- Local integrability of `gammaBaseFn a b` on `ℝ`. -/
theorem locallyIntegrable_gammaBaseFn (a b : ℂ) : LocallyIntegrable (gammaBaseFn a b) volume :=
  (continuous_gammaBaseFn a b).locallyIntegrable

/-- Continuity of `gammaLeftFn a b n` on `ℝ`. -/
theorem continuous_gammaLeftFn (a b : ℂ) (n : ℕ) : Continuous (gammaLeftFn a b n) :=
  gammaLeftFn_def a b n ▸
    (continuous_gammaBaseFn a b).sub (continuous_finsetSum _ fun _ _ ↦ by fun_prop)

/-- Local integrability of `gammaLeftFn a b n` on `ℝ`. -/
theorem locallyIntegrable_gammaLeftFn (a b : ℂ) (n : ℕ) :
    LocallyIntegrable (gammaLeftFn a b n) volume :=
  (continuous_gammaLeftFn a b n).locallyIntegrable

/-- Continuity of `gammaRightFn a b n` on `ℝ`. -/
theorem continuous_gammaRightFn (a b : ℂ) (n : ℕ) : Continuous (gammaRightFn a b n) :=
  gammaRightFn_def a b n ▸
    (continuous_gammaBaseFn a b).add (continuous_finsetSum _ fun _ _ ↦ by fun_prop)

/-- Local integrability of `gammaRightFn a b n` on `ℝ`. -/
theorem locallyIntegrable_gammaRightFn (a b : ℂ) (n : ℕ) :
    LocallyIntegrable (gammaRightFn a b n) volume :=
  (continuous_gammaRightFn a b n).locallyIntegrable

/-! ### 2. Complex Euler Integral, Contiguous Extension & Central Strip Laplace Rep -/

/-- Complex Euler Beta integral representation for `Complex.regularizedHGFun {a} {b} z`
valid for all `a, b : ℂ` with `0 < a.re` and `a.re < b.re`. -/
theorem regularizedHGFun_singleton_eq_euler_integral_complex {a b : ℂ}
    (ha : 0 < a.re) (hab : a.re < b.re) (z : ℂ) :
    Complex.regularizedHGFun {a} {b} z = (Complex.Gamma a * Complex.Gamma (b - a))⁻¹ *
      ∫ u in (0 : ℝ)..1,
        Complex.exp (z * u) * (u : ℂ) ^ (a - 1) * (1 - (u : ℂ)) ^ (b - a - 1) := by
  have hba : 0 < (b - a).re := by simp [hab]
  have h_ae : ∀ᵐ u ∂volume, u ∈ Ι (0 : ℝ) 1 → u ∈ Ioo (0 : ℝ) 1 := by
    rw [Set.uIoc_of_le zero_le_one]
    filter_upwards [ae_iff.mpr (show volume {u : ℝ | ¬ u ≠ 1} = 0 by simp)] with u hu1 hu
    exact ⟨hu.1, lt_of_le_of_ne hu.2 hu1⟩
  let w : ℝ → ℂ := fun u ↦ (u : ℂ) ^ (a - 1) * (1 - (u : ℂ)) ^ (b - a - 1)
  have hw_int : IntervalIntegrable w volume 0 1 := Complex.betaIntegral_convergent ha hba
  let F : ℕ → ℝ → ℂ := fun n u ↦ (z ^ n / (n ! : ℂ)) * ((u : ℂ) ^ n * w u)
  let B : ℕ → ℝ → ℝ := fun n u ↦ ‖z ^ n / (n ! : ℂ)‖ * ‖w u‖
  have hF_meas (n : ℕ) : AEStronglyMeasurable (F n) (volume.restrict (Ι (0 : ℝ) 1)) :=
    ((Continuous.aestronglyMeasurable
        (by fun_prop : Continuous fun u : ℝ ↦ (z ^ n / (n ! : ℂ)) * (u : ℂ) ^ n)).mul
      (by rw [Set.uIoc_of_le zero_le_one]
          exact hw_int.1.aestronglyMeasurable)).congr
      (ae_of_all _ fun u ↦ by simp [F, mul_assoc])
  have hsum := intervalIntegral.hasSum_integral_of_dominated_convergence B hF_meas
    (fun n ↦ by
      filter_upwards [h_ae] with u hu hmem; obtain ⟨hu0, hu1⟩ := hu hmem
      have hp : ‖(u : ℂ) ^ n‖ ≤ 1 := by
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hu0.le]
        exact pow_le_one₀ hu0.le hu1.le
      dsimp only [F, B]; rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hp) (norm_nonneg _))
    (Eventually.of_forall fun u _ ↦
      ((Real.summable_pow_div_factorial ‖z‖).congr
        (g := fun n : ℕ ↦ ‖z ^ n / (n ! : ℂ)‖)
        fun n ↦ by simp [norm_pow]).mul_right (‖w u‖))
    (by rw [show (fun u ↦ ∑' n, B n u) = fun u ↦ (∑' n, ‖z ^ n / (n ! : ℂ)‖) * ‖w u‖ from
          funext fun _ ↦ tsum_mul_right]; exact hw_int.norm.const_mul _)
    (by filter_upwards [h_ae] with u _ _
        have hexp : HasSum (fun n : ℕ ↦ (z * u) ^ n / (n ! : ℂ)) (Complex.exp (z * u)) := by
          rw [Complex.exp_eq_exp_ℂ]
          simpa only [div_eq_inv_mul, smul_eq_mul] using
            NormedSpace.expSeries_div_hasSum_exp (z * u)
        exact (hexp.mul_right (w u)).congr_fun fun n ↦ by dsimp only [F]; rw [mul_pow]; ring)
  have hGa := re_pos_Gamma_ne_zero ha; have hGba := re_pos_Gamma_ne_zero hba
  have hres := (Complex.hasSum_regularizedHGFun (a := {a}) (b := {b}) (by simp) z).unique
    ((hsum.mul_left (Complex.Gamma a * Complex.Gamma (b - a))⁻¹).congr_fun fun n ↦ by
      have hGbn := re_pos_Gamma_ne_zero (z := b + n)
        (by simp; linarith [Nat.cast_nonneg (α := ℝ) n])
      have hint_n :
          ∫ u in (0 : ℝ)..1, (u : ℂ) ^ n * w u = Complex.betaIntegral (a + n) (b - a) := by
        rw [Complex.betaIntegral]; refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [h_ae] with u hu hmem; dsimp only [w]
        rw [← mul_assoc, ← Complex.cpow_natCast (u : ℂ) n,
          ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (hu hmem).1.ne')]; congr 2; ring
      have hbg := Complex.Gamma_mul_Gamma_eq_betaIntegral
        (by simp; linarith [Nat.cast_nonneg (α := ℝ) n] : 0 < (a + n).re) hba
      rw [show a + (n : ℂ) + (b - a) = b + n by ring] at hbg
      have hpoch : Complex.Gamma (a + n) = (ascPochhammer ℂ n).eval a * Complex.Gamma a :=
        (div_eq_iff hGa).mp (Complex.Gamma_add_nat_div_Gamma_eq a fun k hk ↦
          add_nat_ne_zero_of_re_pos ha k (by linear_combination hk))
      dsimp only [F]; rw [intervalIntegral.integral_const_mul, hint_n,
        eq_div_of_mul_eq hGbn ((mul_comm _ _).trans hbg.symm), hpoch, Complex.regularizedHGFunCoeff]
      simp only [Multiset.prod_singleton, Multiset.map_singleton]; field_simp [hGa, hGba, hGbn])
  simpa only [w, ← mul_assoc] using hres

/-- Complex Euler integral representation for `Complex.kummerM a b z` valid for all `a, b : ℂ`
with `0 < a.re` and `a.re < b.re`. -/
theorem kummerM_eq_euler_integral_complex {a b : ℂ} (ha : 0 < a.re) (hab : a.re < b.re) (z : ℂ) :
    Complex.kummerM a b z = (Complex.Gamma b / (Complex.Gamma a * Complex.Gamma (b - a))) *
      ∫ u in (0 : ℝ)..1,
        Complex.exp (z * u) * (u : ℂ) ^ (a - 1) * (1 - (u : ℂ)) ^ (b - a - 1) := by
  rw [Complex.kummerM_eq_Gamma_mul_regularizedHGFun a
    (fun n ↦ add_nat_ne_zero_of_re_pos (ha.trans hab) n) z,
    regularizedHGFun_singleton_eq_euler_integral_complex ha hab z]; ring

private lemma hasSum_mul_pow_shift_left (g : ℕ → ℂ) (z S : ℂ)
    (hg : HasSum (fun m : ℕ ↦ g m * z ^ m) S) :
    HasSum (fun n : ℕ ↦ if n = 0 then 0 else g (n - 1) * z ^ n) (z * S) := by
  rw [← hasSum_nat_add_iff' 1]; simp only [Finset.range_one, Finset.sum_singleton, ↓reduceIte,
    sub_zero, Nat.add_one_ne_zero, Nat.add_sub_cancel]
  exact (hg.mul_left z).congr_fun fun m ↦ by rw [pow_succ]; ring

private lemma eval_ascPochhammer_succ_left (n : ℕ) (a : ℂ) :
    (ascPochhammer ℂ (n + 1)).eval a = a * (ascPochhammer ℂ n).eval (a + 1) := by
  have hp : (Polynomial.X + 1 : ℂ[X]) = (Polynomial.X + 1 : ℕ[X]).map (algebraMap ℕ ℂ) := by simp
  rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, hp,
    ascPochhammer_eval_comp]; simp

/-- Contiguous identity for `Complex.regularizedHGFun` valid for all `a, b, z : ℂ`. -/
theorem regularizedHGFun_singleton_contiguous (a b z : ℂ) :
    Complex.regularizedHGFun {a} {b} z = b * Complex.regularizedHGFun {a} {b + 1} z +
      z * a * Complex.regularizedHGFun {a + 1} {b + 2} z := by
  have hsum := ((Complex.hasSum_regularizedHGFun (a := {a}) (b := {b + 1}) (by simp) z).mul_left
    b).add (hasSum_mul_pow_shift_left (fun m ↦ a * Complex.regularizedHGFunCoeff {a + 1} {b + 2} m)
      z (a * Complex.regularizedHGFun {a + 1} {b + 2} z)
      (((Complex.hasSum_regularizedHGFun (a := {a + 1}) (b := {b + 2}) (by simp) z).mul_left
        a).congr_fun fun m ↦ by ring))
  rw [← mul_assoc z a _] at hsum
  refine (Complex.hasSum_regularizedHGFun (a := {a}) (b := {b}) (by simp) z).unique
    (hsum.congr_fun fun n ↦ ?_)
  cases n with
  | zero =>
    simp [Complex.regularizedHGFunCoeff,
      Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one b]
  | succ m =>
    have hm1 : ((m : ℂ) + 1) ≠ 0 := by norm_cast
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Complex.regularizedHGFunCoeff,
      Multiset.map_singleton, Multiset.prod_singleton, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one, div_eq_mul_inv, mul_inv]
    rw [show b + 1 + ((m : ℂ) + 1) = b + ((m : ℂ) + 1) + 1 by ring,
      show b + 2 + (m : ℂ) = b + ((m : ℂ) + 1) + 1 by ring, eval_ascPochhammer_succ_left,
      Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (b + ((m : ℂ) + 1))]
    field_simp [hm1]

/-- Contiguous raising identity for `Complex.regularizedHGFun`. -/
theorem regularizedHGFun_singleton_add_mul (a b z : ℂ) :
    Complex.regularizedHGFun {a} {b} z + z * Complex.regularizedHGFun {a + 1} {b + 1} z =
      Complex.regularizedHGFun {a + 1} {b} z := by
  have hsum := (Complex.hasSum_regularizedHGFun (a := {a}) (b := {b}) (by simp) z).add
    (hasSum_mul_pow_shift_left (fun m ↦ Complex.regularizedHGFunCoeff {a + 1} {b + 1} m) z _
      (Complex.hasSum_regularizedHGFun (a := {a + 1}) (b := {b + 1}) (by simp) z))
  refine ((Complex.hasSum_regularizedHGFun (a := {a + 1}) (b := {b}) (by simp) z).unique
    (hsum.congr_fun fun n ↦ ?_)).symm
  cases n with
  | zero => simp [Complex.regularizedHGFunCoeff]
  | succ m =>
    have hm1 : ((m : ℂ) + 1) ≠ 0 := by norm_cast
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Complex.regularizedHGFunCoeff,
      Multiset.map_singleton, Multiset.prod_singleton, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one, div_eq_mul_inv, mul_inv]
    rw [show b + 1 + (m : ℂ) = b + ((m : ℂ) + 1) by ring,
      eval_ascPochhammer_succ_left m a, ascPochhammer_succ_eval]; field_simp [hm1]; ring

/-- Contiguous recurrence for `gammaBaseFn` valid for all `0 < a.re`, `0 < b.re`. -/
theorem gammaBaseFn_contiguous {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) (t : ℝ) :
    gammaBaseFn a b t =
      b * gammaBaseFn a (b + 1) t - Real.exp (-t) * gammaBaseFn (a + 1) (b + 2) t := by
  rw [gammaBaseFn_eq_Gamma_mul_regularizedHGFun a (fun n ↦ add_nat_ne_zero_of_re_pos hb n) t,
    gammaBaseFn_eq_Gamma_mul_regularizedHGFun a
      (fun n ↦ add_nat_ne_zero_of_re_pos (by simp; linarith) n) t,
    gammaBaseFn_eq_Gamma_mul_regularizedHGFun (a + 1)
      (fun n ↦ add_nat_ne_zero_of_re_pos (by simp; linarith) n) t,
    regularizedHGFun_singleton_contiguous a b (-(Real.exp (-t) : ℂ)),
    Complex.Gamma_add_one a (re_pos_ne_zero ha)]; ring

/-- Contiguous recurrence for `gammaRightFn` valid for all `0 < a.re`, `0 < b.re` and `n : ℕ`. -/
theorem gammaRightFn_contiguous {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) (n : ℕ) (t : ℝ) :
    gammaRightFn a b n t =
      b * gammaRightFn a (b + 1) n t - Real.exp (-t) * gammaRightFn (a + 1) (b + 2) n t := by
  simp only [gammaRightFn_apply, gammaBaseFn_contiguous ha hb t, mul_add, Finset.mul_sum]
  have hsum : ∀ j ∈ Finset.range n, gammaRightCoeff a b j * Complex.exp ((a + j) * t) =
      b * (gammaRightCoeff a (b + 1) j * Complex.exp ((a + j) * t)) - (Real.exp (-t) : ℂ) *
        (gammaRightCoeff (a + 1) (b + 2) j * Complex.exp ((a + 1 + j) * t)) := fun j _ ↦ by
    have hexp : (Real.exp (-t) : ℂ) * Complex.exp ((a + 1 + j) * t) =
        Complex.exp ((a + j) * t) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [mul_left_comm (Real.exp (-t) : ℂ), hexp]
    simp only [gammaRightCoeff_apply, div_eq_mul_inv, show b + 1 - a - j = b - a - j + 1 by ring,
      show b + 2 - (a + 1) - j = b - a - j + 1 by ring, show a + 1 + (j : ℂ) = a + j + 1 by ring,
      Complex.Gamma_add_one (a + j) (add_nat_ne_zero_of_re_pos ha j),
      Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (b - a - j)]; ring
  rw [Finset.sum_congr rfl hsum, Finset.sum_sub_distrib]; ring


end Papers.arxiv_2604_04162
