module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: SeungJu Lee, "The Hardy-Littlewood
   asymptotic for prime pairs of fixed even difference from a uniform zeta-ratios conjecture",
   arXiv:2610.32672, https://arxiv.org/abs/2610.32672. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_32672.Defs

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.Analysis.Complex.Rectangle
import TauCeti.Analysis.Contour.Argument.Rectangle.Basic
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Zero-Free Band, Zero-Count Bound, and Differentiated Zeta-Ratios Mean (§2)

Formalization of Section 2 (`\label{sec:ratios}`) of SeungJu Lee, *The Hardy--Littlewood
asymptotic for prime pairs of fixed even difference from a uniform zeta-ratios conjecture*
(`arXiv:2610.32672`):

1. **Euler product & main factor (`(2.1)`--`(2.2)`)**: `ratioEulerProduct_multipliable`,
   `ratioMainFactor_eq_one_of_eta`, and `ratioMainFactor_swapped_eq_zero_of_eta`.
2. **Zero-free band (`Lemma \ref{lem:zeros}`, `(2.7)`)**: `riemannZeta_ne_zero_of_ratios` on
   `35/64 ≤ Re s ≤ 37/64` from `ZetaRatiosHypothesis ϑ ν`.
3. **Log-derivative bound (`Lemma \ref{lem:zeros}`, `(2.8)`)**:
   `exists_norm_logDeriv_riemannZeta_sigma0_le` (`‖(ζ'/ζ)(σ_0 + i v)‖ ≤ C (log(2 + |v|))^2`).
4. **Zero-count bound (`Lemma \ref{lem:zeros}`, `(2.9)`)**: `exists_zeroCountAbove_sigma0_le`
   (`N_>(σ_0, T) ≤ C T^{ϑ + ε}`) via Cauchy's integral formula and the rectangular argument
   principle.
5. **Differentiated two-ratio mean (`Lemma \ref{lem:logderivative}`, `(2.11)`--`(2.13)`)**:
   `vonMangoldtSqDirichletSeries` `D(z)`, `primePairEulerProduct` `A(z)`,
   `ratiosConstantFactor` `C(z)`, and `exists_norm_logDeriv_mean_sub_le`.

## Source correspondence

- `prime_pairs_fixed_even_difference.tex`, Section 2
  (`\label{sec:ratios}`, `Lemma \ref{lem:zeros}`, `Lemma \ref{lem:logderivative}`,
  `(2.1)`--`(2.13)`).

## Formalization notes

None.
-/

public section

open Complex Real Filter Set Finset MeasureTheory Metric Topology
open scoped ArithmeticFunction.vonMangoldt BigOperators ComplexOrder

namespace Papers.arxiv_2610_32672

/-! ### Section 1: Euler Product and Main Factor Properties (`(2.1)`--`(2.2)`) -/

/-- Definitional unfolding of `ratioEulerFactor`. -/
theorem ratioEulerFactor_def (α β γ δ : ℂ) (p : Nat.Primes) : ratioEulerFactor α β γ δ p =
      let P : ℂ := (p : ℕ)
      ((1 - P ^ (-1 - γ - δ)) * (1 - P ^ (-1 - β - γ) - P ^ (-1 - α - δ) + P ^ (-1 - γ - δ))) /
        ((1 - P ^ (-1 - β - γ)) * (1 - P ^ (-1 - α - δ))) := rfl

private lemma summable_primes_rpow_neg {s : ℝ} (hs : 1 < s) :
    Summable (fun p : Nat.Primes ↦ ((p : ℕ) : ℝ) ^ (-s)) :=
  (Real.summable_nat_rpow.mpr (by linarith)).comp_injective Subtype.val_injective
private lemma prod_norm_le_prod {ι : Type*} (S : Finset ι) {f : ι → ℂ} {m : ι → ℝ}
    (hf : ∀ i ∈ S, ‖f i‖ ≤ m i) : ∏ i ∈ S, ‖f i‖ ≤ ∏ i ∈ S, m i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hf a (mem_insert_self a s)) (ih fun i hi ↦ hf i (mem_insert_of_mem hi))
        (prod_nonneg fun _ _ ↦ norm_nonneg _) ((norm_nonneg _).trans (hf a (mem_insert_self a s)))
private lemma norm_prime_cpow_le {p : Nat.Primes} {s : ℂ} {σ : ℝ} (hσ : σ ≤ s.re) :
    ‖((p : ℕ) : ℂ) ^ (-s)‖ ≤ ((p : ℕ) : ℝ) ^ (-σ) := by
  rw [show (((p : ℕ) : ℂ)) = (((p : ℕ) : ℝ) : ℂ) by simp,
    Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr p.prop.pos), Complex.neg_re]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.prop.one_lt.le) (by linarith)
private lemma norm_prime_cpow_lt_one {p : Nat.Primes} {s : ℂ} (hs : 0 < s.re) :
    ‖((p : ℕ) : ℂ) ^ (-s)‖ < 1 := by
  rw [show (((p : ℕ) : ℂ)) = (((p : ℕ) : ℝ) : ℂ) by simp,
    Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr p.prop.pos), Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.prop.one_lt) (by linarith)
private lemma one_sub_prime_cpow_ne_zero {p : Nat.Primes} {s : ℂ} (hs : 0 < s.re) :
    1 - ((p : ℕ) : ℂ) ^ (-s) ≠ 0 := fun h0 ↦
  (norm_prime_cpow_lt_one (p := p) hs).ne' (by rw [← sub_eq_zero.mp h0, norm_one])
private lemma one_fourth_le_norm_one_sub_prime_cpow {p : Nat.Primes} {s : ℂ}
    (hs : (127 / 128 : ℝ) ≤ s.re) : (1 / 4 : ℝ) ≤ ‖1 - ((p : ℕ) : ℂ) ^ (-s)‖ := by
  have hsq : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (3 / 4 : ℝ) ^ 2 := by
    rw [← Real.rpow_add (by norm_num), show -(1 / 2 : ℝ) + -(1 / 2) = -1 by norm_num,
      Real.rpow_neg_one]; norm_num
  have hnorm : ‖((p : ℕ) : ℂ) ^ (-s)‖ ≤ 3 / 4 := (norm_prime_cpow_le hs).trans
    ((Real.rpow_le_rpow_of_nonpos (by norm_num)
      (by exact_mod_cast p.prop.two_le : (2 : ℝ) ≤ (p : ℕ))
      (by norm_num : (-(127 / 128 : ℝ)) ≤ 0)).trans ((Real.rpow_le_rpow_of_exponent_le
      (by norm_num) (by norm_num : (-(127 / 128 : ℝ)) ≤ -(1 / 2))).trans (by
        nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(1 / 2 : ℝ))])))
  have htri := norm_add_le (1 - ((p : ℕ) : ℂ) ^ (-s)) (((p : ℕ) : ℂ) ^ (-s))
  rw [sub_add_cancel, norm_one] at htri; linarith
private lemma norm_ratioEulerFactor_sub_one_le {α β γ δ : ℂ} {σ : ℝ} (hσ : (127 / 128 : ℝ) ≤ σ)
    (hβγ : σ ≤ (1 + β + γ).re) (hαδ : σ ≤ (1 + α + δ).re) (hγδ : σ ≤ (1 + γ + δ).re)
    (p : Nat.Primes) : ‖ratioEulerFactor α β γ δ p - 1‖ ≤ 64 * ((p : ℕ) : ℝ) ^ (-2 * σ) := by
  rw [ratioEulerFactor_def]; dsimp only
  rw [show (-1 - β - γ : ℂ) = -(1 + β + γ) by ring, show (-1 - α - δ : ℂ) = -(1 + α + δ) by ring,
    show (-1 - γ - δ : ℂ) = -(1 + γ + δ) by ring]
  set u : ℂ := ((p : ℕ) : ℂ) ^ (-(1 + β + γ)); set v : ℂ := ((p : ℕ) : ℂ) ^ (-(1 + α + δ))
  set w : ℂ := ((p : ℕ) : ℂ) ^ (-(1 + γ + δ))
  have hu1 : 1 - u ≠ 0 := one_sub_prime_cpow_ne_zero (s := 1 + β + γ) (by linarith)
  have hv1 : 1 - v ≠ 0 := one_sub_prime_cpow_ne_zero (s := 1 + α + δ) (by linarith)
  rw [show ((1 - w) * (1 - u - v + w)) / ((1 - u) * (1 - v)) - 1 =
      (u * w + v * w - u * v - w ^ 2) / ((1 - u) * (1 - v)) by
        field_simp [hu1, hv1]; ring, norm_div, norm_mul]
  have hu : ‖u‖ ≤ ((p : ℕ) : ℝ) ^ (-σ) := norm_prime_cpow_le hβγ
  have hv : ‖v‖ ≤ ((p : ℕ) : ℝ) ^ (-σ) := norm_prime_cpow_le hαδ
  have hw : ‖w‖ ≤ ((p : ℕ) : ℝ) ^ (-σ) := norm_prime_cpow_le hγδ
  have hsq : ((p : ℕ) : ℝ) ^ (-σ) * ((p : ℕ) : ℝ) ^ (-σ) = ((p : ℕ) : ℝ) ^ (-2 * σ) := by
    rw [← Real.rpow_add (Nat.cast_pos.mpr p.prop.pos)]; ring_nf
  have hnum : ‖u * w + v * w - u * v - w ^ 2‖ ≤ 4 * ((p : ℕ) : ℝ) ^ (-2 * σ) := by
    have h1 := norm_sub_le (u * w + v * w - u * v) (w ^ 2)
    have h2 := norm_sub_le (u * w + v * w) (u * v); have h3 := norm_add_le (u * w) (v * w)
    have hnn := Real.rpow_nonneg (Nat.cast_nonneg (p : ℕ)) (-σ)
    have := mul_le_mul hu hw (norm_nonneg _) hnn; have := mul_le_mul hv hw (norm_nonneg _) hnn
    have := mul_le_mul hu hv (norm_nonneg _) hnn; have := mul_le_mul hw hw (norm_nonneg _) hnn
    simp only [norm_mul, sq] at h1 h2 h3 ⊢; linarith
  have hden : (1 / 16 : ℝ) ≤ ‖1 - u‖ * ‖1 - v‖ := by
    have := one_fourth_le_norm_one_sub_prime_cpow (p := p) (hσ.trans hβγ)
    have := one_fourth_le_norm_one_sub_prime_cpow (p := p) (hσ.trans hαδ); nlinarith
  exact (div_le_div₀ (by positivity) hnum (by norm_num) hden).trans_eq (by ring)

/-- The two-over-two zeta-ratios Euler product `ratioEulerProduct α β γ δ` converges
unconditionally (`Multipliable`) whenever `Re (1 + β + γ) ≥ 1`, `Re (1 + α + δ) ≥ 1`,
and `Re (1 + γ + δ) ≥ 1`. -/
theorem ratioEulerProduct_multipliable {α β γ δ : ℂ}
    (hβγ : 1 ≤ (1 + β + γ).re) (hαδ : 1 ≤ (1 + α + δ).re) (hγδ : 1 ≤ (1 + γ + δ).re) :
    Multipliable (ratioEulerFactor α β γ δ) := by
  simpa using multipliable_one_add_of_summable
    (((summable_primes_rpow_neg (by norm_num : (1 : ℝ) < 2)).mul_left 64).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun p ↦
        (norm_ratioEulerFactor_sub_one_le (by norm_num) hβγ hαδ hγδ p).trans_eq (by ring_nf))

/-- At `β = γ = δ = eta`, each local Euler factor `ratioEulerFactor α eta eta eta p` equals `1`
whenever `0 < (1 + α + eta).re`. -/
theorem ratioEulerFactor_eq_one_of_eta {α : ℂ} (hα : 0 < (1 + α + eta).re) (p : Nat.Primes) :
    ratioEulerFactor α eta eta eta p = 1 := by
  rw [ratioEulerFactor_def]; dsimp only
  have h1 : 1 - (p : ℂ) ^ (-1 - (eta : ℂ) - (eta : ℂ)) ≠ 0 := by
    rw [show -1 - (eta : ℂ) - (eta : ℂ) = -(1 + (eta : ℂ) + (eta : ℂ)) by ring]
    exact one_sub_prime_cpow_ne_zero (s := 1 + (eta : ℂ) + (eta : ℂ)) (by simp [eta_def]; norm_num)
  have h2 : 1 - (p : ℂ) ^ (-1 - α - (eta : ℂ)) ≠ 0 := by
    rw [show -1 - α - (eta : ℂ) = -(1 + α + (eta : ℂ)) by ring]
    exact one_sub_prime_cpow_ne_zero (s := 1 + α + eta) hα
  field_simp [h1, h2]; ring

/-- At `β = γ = δ = eta`, `ratioEulerProduct α eta eta eta = 1`
whenever `0 < (1 + α + eta).re`. -/
theorem ratioEulerProduct_eq_one_of_eta {α : ℂ} (hα : 0 < (1 + α + eta).re) :
    ratioEulerProduct α eta eta eta = 1 := by
  rw [ratioEulerProduct_def]; simp_rw [ratioEulerFactor_eq_one_of_eta hα]; exact tprod_one

private lemma ne_one_of_re_ne {z : ℂ} (hz : z.re ≠ 1) : z ≠ 1 := fun h ↦ hz (by rw [h, one_re])

/-- Exact specialization `(2.2)` at `β = γ = δ = eta`: `ratioMainFactor α eta eta eta = 1`
for `1 < (1 + α + eta).re`. -/
theorem ratioMainFactor_eq_one_of_eta {α : ℂ} (hα : 1 < (1 + α + eta).re) :
    ratioMainFactor α eta eta eta = 1 := by
  have hs2 : 1 < (1 + (eta : ℂ) + (eta : ℂ)).re := by simp [eta_def]; norm_num
  rw [ratioMainFactor_def, ratioEulerProduct_eq_one_of_eta (zero_lt_one.trans hα), mul_one,
    invRiemannZetaCont_of_ne_one (ne_one_of_re_ne hα.ne'),
    invRiemannZetaCont_of_ne_one (ne_one_of_re_ne hs2.ne')]
  field_simp [riemannZeta_ne_zero_of_one_le_re hα.le, riemannZeta_ne_zero_of_one_le_re hs2.le]

/-- Exact swapped specialization at `β = γ = δ = eta`: `ratioMainFactor (-eta) (-α) eta eta = 0`
for all `α : ℂ` because `invRiemannZetaCont (1 + (-eta) + eta) = invRiemannZetaCont 1 = 0`. -/
@[simp]
theorem ratioMainFactor_swapped_eq_zero_of_eta (α : ℂ) :
    ratioMainFactor (-eta) (-α) eta eta = 0 := by
  rw [ratioMainFactor_def, show (1 : ℂ) + -(eta : ℂ) + (eta : ℂ) = 1 by ring,
    invRiemannZetaCont_one]; ring

private lemma abs_re_sub_lt {z c : ℂ} {r : ℝ} (hz : z ∈ Metric.ball c r) : |z.re - c.re| < r :=
  (Complex.abs_re_le_norm (z - c)).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
private lemma eta_ball_re {c z : ℂ} {R : ℝ} (hc : c.re = eta) (hR : 2 * R ≤ 1 / 128)
    (hz : z ∈ Metric.ball c (2 * R)) : (7 / 128 : ℝ) < z.re ∧ z.re < 9 / 128 := by
  have h := abs_lt.mp (hc ▸ (abs_re_sub_lt hz).trans_le hR); rw [eta_def] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩
private lemma eta_closedBand_lo {z : ℂ} (hz : |z.re - eta| ≤ 1 / 128) : (3 / 64 : ℝ) ≤ z.re := by
  have := (abs_le.mp hz).1; rw [eta_def] at this; linarith
private lemma eta_closedBand_hi {z : ℂ} (hz : |z.re - eta| ≤ 1 / 128) : z.re ≤ 5 / 64 := by
  have := (abs_le.mp hz).2; rw [eta_def] at this; linarith
private lemma eta_re_bounds {c : ℂ} (hc : c.re = eta) : (3 / 64 : ℝ) ≤ c.re ∧ c.re ≤ 5 / 64 :=
  ⟨eta_closedBand_lo (by simp [hc]), eta_closedBand_hi (by simp [hc])⟩
private lemma mem_ball_of_cl {c z : ℂ} {R : ℝ} (hR : 0 < R) (hz : z ∈ Metric.closedBall c R) :
    z ∈ Metric.ball c (2 * R) := by rw [Metric.mem_closedBall] at hz; rw [Metric.mem_ball]; linarith
private lemma diffContOnCl_of_two_mul {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball c (2 * R))) : DiffContOnCl ℂ f (Metric.ball c R) :=
  ⟨hf.mono (Metric.ball_subset_ball (by linarith)), hf.continuousOn.mono
    (by rw [closure_ball _ hR.ne']; exact fun _ hz ↦ mem_ball_of_cl hR hz)⟩
private lemma evEq_ball {f g : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (h : ∀ z ∈ Metric.ball c (2 * R), f z = g z) : f =ᶠ[𝓝 c] g := by
  filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity : 0 < 2 * R))]
    with z hz; exact h z hz
private lemma diffAt_ball {f : ℂ → ℂ} {c z : ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball c r)) (hz : z ∈ Metric.ball c r) :
    DifferentiableAt ℂ f z := (hf z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
private lemma add_ofReal_mul_I_ne_one {c : ℂ} (hc : c.re ≠ 1) (t : ℝ) : c + (t : ℂ) * I ≠ 1 :=
  ne_one_of_re_ne (by simpa using hc)
private lemma sub_ofReal_mul_I_ne_one {c : ℂ} (hc : c.re ≠ 1) (t : ℝ) : c - (t : ℂ) * I ≠ 1 :=
  ne_one_of_re_ne (by simpa using hc)
private lemma cont_zeta_add (c : ℂ) (hc : c.re ≠ 1) :
    Continuous (fun t : ℝ ↦ riemannZeta (c + (t : ℂ) * I)) :=
  differentiableOn_riemannZeta.continuousOn.comp_continuous (by fun_prop)
    (add_ofReal_mul_I_ne_one hc)
private lemma cont_zeta_sub (c : ℂ) (hc : c.re ≠ 1) :
    Continuous (fun t : ℝ ↦ riemannZeta (c - (t : ℂ) * I)) :=
  differentiableOn_riemannZeta.continuousOn.comp_continuous (by fun_prop)
    (sub_ofReal_mul_I_ne_one hc)
private lemma differentiableAt_logDeriv_zeta {s : ℂ} (hs1 : s ≠ 1) (hζ : riemannZeta s ≠ 0) :
    DifferentiableAt ℂ (logDeriv riemannZeta) s :=
  ((differentiableOn_riemannZeta.deriv isOpen_ne).differentiableAt (isOpen_ne.mem_nhds hs1)).div
    (differentiableAt_riemannZeta hs1) hζ
private lemma hasDerivAt_const_add_add (c d z : ℂ) : HasDerivAt (fun w : ℂ ↦ c + w + d) 1 z := by
  simpa using ((hasDerivAt_id z).const_add c).add_const d
private lemma diffAt_cpow_shift {c : ℂ} (hc : c ≠ 0) {g : ℂ → ℂ} {g' z : ℂ}
    (hg : HasDerivAt g g' z) : DifferentiableAt ℂ (fun w ↦ c ^ g w) z :=
  (((hasDerivAt_id (g z)).const_cpow (Or.inl hc)).comp z hg).differentiableAt
private lemma continuousOn_uncurry_mul_div {U : Set ℂ} {a b : ℝ} {f₁ f₂ : ℂ × ℝ → ℂ} {g : ℝ → ℂ}
    (hf₁ : ContinuousOn f₁ (U ×ˢ Set.uIcc a b)) (hf₂ : ContinuousOn f₂ (U ×ˢ Set.uIcc a b))
    (hg : Continuous g) (hg0 : ∀ t, g t ≠ 0) :
    ContinuousOn (fun z t ↦ f₁ (z, t) * f₂ (z, t) / g t).uncurry (U ×ˢ Set.uIcc a b) :=
  fun p hp ↦ ((hf₁ p hp).mul (hf₂ p hp)).div
    ((hg.comp continuous_snd).continuousAt.continuousWithinAt) (hg0 p.2)

/-! ### Section 2: Zero-Free Band `35/64 ≤ Re s ≤ 37/64` (`Lemma \ref{lem:zeros}`, `(2.7)`) -/

private lemma exists_real_shift_riemannZeta_ne_zero (γ₀ : ℝ) : ∃ a : ℝ,
    (3 / 64 : ℝ) ≤ a ∧ a ≤ 5 / 64 ∧ riemannZeta ((1 / 2 : ℂ) + a + γ₀ * I) ≠ 0 := by
  let f : ℝ → ℂ := fun x ↦ (1 / 2 : ℂ) + x + γ₀ * I
  have hf_inj : Function.Injective f := fun _ _ h ↦ by
    have := congrArg Complex.re h; simp only [f, add_re, ofReal_re, mul_re, I_re, mul_zero,
      ofReal_im, I_im, mul_one, sub_self, add_zero, one_re, div_ofNat_re] at this; linarith
  have hfin : (Complex.reProdIm (Icc (1 / 2 : ℝ) 1) (Icc γ₀ γ₀) ∩ riemannZetaZeros).Finite :=
    (isCompact_Icc.reProdIm isCompact_Icc).inter_riemannZetaZeros_finite
  obtain ⟨a, ha, hnot⟩ := ((Icc_infinite (by norm_num : (3 / 64 : ℝ) < 5 / 64)).sdiff
    (hfin.preimage hf_inj.injOn)).nonempty
  refine ⟨a, ha.1, ha.2, fun hζ ↦ hnot ⟨?_, hζ⟩⟩
  rw [Complex.mem_reProdIm, show (f a).re = 1 / 2 + a by simp [f], show (f a).im = γ₀ by simp [f]]
  exact ⟨⟨by linarith [ha.1], by linarith [ha.2]⟩, le_rfl, le_rfl⟩

private lemma not_intervalIntegrable_zetaRatioIntegrand_of_zero {a d γ₀ U : ℝ}
    (hγ₀_pos : 0 < γ₀) (hγ₀_lt : γ₀ < U) (ha_hi : a ≤ 5 / 64) (hd_hi : d ≤ 5 / 64)
    (ha_ne : riemannZeta ((1 / 2 : ℂ) + a + γ₀ * I) ≠ 0)
    (hd_zero : riemannZeta ((1 / 2 : ℂ) + d + γ₀ * I) = 0) :
    ¬ IntervalIntegrable (zetaRatioIntegrand a a d d) volume 0 U := by
  intro hint; let g_num : ℝ → ℂ := fun t ↦ riemannZeta ((1 / 2 : ℂ) + a + t * I) *
    riemannZeta ((1 / 2 : ℂ) + a - t * I); let g_den : ℝ → ℂ := fun t ↦ (1 / 2 : ℂ) + d + t * I
  obtain ⟨C₁, _, h_den_bd⟩ := (((differentiableAt_riemannZeta
    (add_ofReal_mul_I_ne_one (by simp; linarith) γ₀)).restrictScalars ℝ).comp γ₀
      (((Complex.ofRealCLM.hasDerivAt (x := γ₀)).mul_const I).const_add
        ((1 / 2 : ℂ) + d)).differentiableAt).isBigO_sub.exists_pos
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.nhds_basis_ball.mem_iff.mp
    (Asymptotics.isBigOWith_iff.mp h_den_bd)
  have hnum_ne : g_num γ₀ ≠ 0 := mul_ne_zero ha_ne (by
    rw [show (1 / 2 : ℂ) + a - γ₀ * I = starRingEnd ℂ ((1 / 2 : ℂ) + a + γ₀ * I) by
      apply Complex.ext <;> simp, riemannZeta_conj]; exact star_ne_zero.mpr ha_ne)
  set c₀ : ℝ := ‖g_num γ₀‖ / 2; have hc₀_pos : 0 < c₀ := half_pos (norm_pos_iff.mpr hnum_ne)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.nhds_basis_ball.mem_iff.mp (by
    filter_upwards [((cont_zeta_add _ (by simp; linarith)).mul
      (cont_zeta_sub _ (by simp; linarith))).continuousAt (ball_mem_nhds (g_num γ₀) hc₀_pos)]
      with t ht
    rw [Set.mem_preimage, mem_ball, dist_eq_norm, norm_sub_rev] at ht
    simp only [Pi.mul_apply] at ht
    have := norm_add_le (g_num t) (g_num γ₀ - g_num t); rw [add_sub_cancel] at this
    dsimp only [c₀] at ht ⊢; linarith : ∀ᶠ t in 𝓝 γ₀, c₀ ≤ ‖g_num t‖)
  have hz₀_ne1 : g_den γ₀ ≠ 1 := ne_one_of_re_ne (by simp [g_den]; linarith)
  have hζ_iso : ∀ᶠ z in 𝓝[≠] (g_den γ₀), riemannZeta z ≠ 0 := by
    have han := differentiableOn_riemannZeta.analyticOnNhd isOpen_ne
    rcases (han (g_den γ₀) hz₀_ne1).eventually_eq_zero_or_eventually_ne_zero with h0 | hne
    · exfalso; exact riemannZeta_ne_zero_of_one_le_re (by norm_num : (1 : ℝ) ≤ (2 : ℂ).re)
        (han.eqOn_zero_of_preconnected_of_frequently_eq_zero
          (isConnected_compl_singleton_of_one_lt_rank (E := ℂ) (by simp) (1 : ℂ)).isPreconnected
          hz₀_ne1 (h0.filter_mono nhdsWithin_le_nhds).frequently
          (mem_compl_singleton_iff.mpr (by norm_num : (2 : ℂ) ≠ 1)))
    · exact hne
  obtain ⟨δ₃, hδ₃_pos, hδ₃⟩ := Metric.nhdsWithin_basis_ball.mem_iff.mp
    ((tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((by dsimp only [g_den]; fun_prop : Continuous g_den).tendsto γ₀ |>.mono_left
        nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun t ht h_eq ↦
          mem_compl_singleton_iff.mp ht (by
            have him := congrArg Complex.im h_eq; simpa [g_den] using him))).eventually hζ_iso)
  set δ : ℝ := min (min δ₁ δ₂) (min δ₃ ((U - γ₀) / 2))
  have hδ_pos : 0 < δ := by have : 0 < U - γ₀ := sub_pos.mpr hγ₀_lt; positivity
  have hsub_u : Set.Ioo γ₀ (γ₀ + δ) ⊆ Set.Ioc 0 U := Set.Ioo_subset_Ioc_self.trans
    (Set.Ioc_subset_Ioc hγ₀_pos.le (by
      linarith [min_le_right (min δ₁ δ₂) (min δ₃ ((U - γ₀) / 2)), min_le_right δ₃ ((U - γ₀) / 2)]))
  have hshift : IntegrableOn (fun t : ℝ ↦ (t - γ₀) ^ (-2 : ℝ)) (Ioo γ₀ (γ₀ + δ)) := by
    refine ((hint.1.mono_set hsub_u).norm.const_mul ((C₁ ^ 2 + 1) / c₀)).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hdist : dist t γ₀ < δ := by
      rw [Real.dist_eq, abs_of_pos (by linarith [ht.1])]; linarith [ht.2]
    have h1 : ‖riemannZeta (g_den t)‖ ≤ C₁ * |t - γ₀| := by
      have h := @hδ₁ t (mem_ball.mpr (hdist.trans_le ((min_le_left _ _).trans (min_le_left _ _))))
      change ‖riemannZeta (g_den t) - riemannZeta (g_den γ₀)‖ ≤ C₁ * ‖t - γ₀‖ at h
      dsimp only [g_den] at h ⊢; rwa [hd_zero, sub_zero, Real.norm_eq_abs] at h
    have h2 : c₀ ≤ ‖g_num t‖ := @hδ₂ t (mem_ball.mpr
      (hdist.trans_le ((min_le_left _ _).trans (min_le_right _ _))))
    have hzt : riemannZeta (g_den t) ≠ 0 := @hδ₃ t ⟨mem_ball.mpr
      (hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _))), ne_of_gt ht.1⟩
    have hconj : (1 / 2 : ℂ) + d - t * I = starRingEnd ℂ (g_den t) := by
      apply Complex.ext <;> simp [g_den]
    have hden_prod : ‖riemannZeta (g_den t) * riemannZeta ((1 / 2 : ℂ) + d - t * I)‖ ≤
        (C₁ ^ 2 + 1) * (t - γ₀) ^ 2 := by
      rw [hconj, riemannZeta_conj, norm_mul, norm_conj, ← sq]
      have hsq1 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rw [mul_pow, sq_abs] at hsq1; have : 0 ≤ (t - γ₀) ^ 2 := sq_nonneg _; nlinarith
    have hden_pos : 0 < ‖riemannZeta (g_den t) * riemannZeta ((1 / 2 : ℂ) + d - t * I)‖ := by
      rw [hconj, riemannZeta_conj]; exact norm_pos_iff.mpr (mul_ne_zero hzt (star_ne_zero.mpr hzt))
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith [ht.1]) _),
      Real.rpow_neg_eq_inv_rpow, Real.rpow_two, inv_pow, inv_eq_one_div,
      show ‖zetaRatioIntegrand a a d d t‖ = ‖g_num t‖ /
        ‖riemannZeta (g_den t) * riemannZeta ((1 / 2 : ℂ) + d - t * I)‖ by
        change ‖(g_num t) / (riemannZeta (g_den t) * riemannZeta ((1 / 2 : ℂ) + d - t * I))‖ = _
        rw [norm_div], div_mul_div_comm,
      div_le_div_iff₀ (pow_pos (sub_pos.mpr ht.1) 2) (mul_pos hc₀_pos hden_pos), one_mul]
    nlinarith [sq_nonneg C₁, norm_nonneg (g_num t)]
  have h0δ : IntegrableOn (fun x : ℝ ↦ x ^ (-2 : ℝ)) (Ioo 0 δ) := by
    rw [← (measurePreserving_add_right volume (-γ₀)).integrableOn_comp_preimage
      (Homeomorph.addRight (-γ₀)).measurableEmbedding, show (fun x ↦ x + (-γ₀)) ⁻¹' Ioo 0 δ =
        Ioo γ₀ (γ₀ + δ) from Set.ext fun x ↦ ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩,
          fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩⟩]
    exact hshift.congr_fun (fun t _ ↦ by simp [sub_eq_add_neg]) measurableSet_Ioo
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff hδ_pos] at h0δ; linarith

/-- **`Lemma \ref{lem:zeros}`, `(2.7)`**: `ZetaRatiosHypothesis ϑ ν` implies `riemannZeta s ≠ 0`
in the vertical band `35 / 64 ≤ Re s ≤ 37 / 64`. -/
theorem riemannZeta_ne_zero_of_ratios {ϑ ν : ℝ} (hrat : ZetaRatiosHypothesis ϑ ν) {s : ℂ}
    (hre_lo : (35 / 64 : ℝ) ≤ s.re) (hre_hi : s.re ≤ 37 / 64) : riemannZeta s ≠ 0 := by
  intro hζ; let d : ℝ := s.re - 1 / 2; let γ₀ : ℝ := |s.im|
  have him_ne : s.im ≠ 0 := fun him0 ↦ (TauCeti.riemannZeta_lt_zero (by linarith) (by linarith)).ne
    ((Complex.ext rfl him0 : s = (s.re : ℂ)) ▸ hζ)
  have hd_zero : riemannZeta ((1 / 2 : ℂ) + d + γ₀ * I) = 0 := by
    rcases le_or_gt 0 s.im with hnn | hneg
    · rwa [show (1 / 2 : ℂ) + d + γ₀ * I = s by
        apply Complex.ext <;> simp [d, γ₀, abs_of_nonneg hnn]]
    · rw [show (1 / 2 : ℂ) + d + γ₀ * I = starRingEnd ℂ s by
        apply Complex.ext <;> simp [d, γ₀, abs_of_neg hneg], riemannZeta_conj, hζ, map_zero]
  obtain ⟨a, ha_lo, ha_hi, ha_ne⟩ := exists_real_shift_riemannZeta_ne_zero γ₀
  obtain ⟨_, U₀, _, hU₀, hbound⟩ := hrat 1 zero_lt_one; set U : ℝ := max U₀ (γ₀ + 1)
  have hU_nn : 0 ≤ U ^ ν := Real.rpow_nonneg (by linarith [hU₀, le_max_left U₀ (γ₀ + 1)]) ν
  have hd_lo : (3 / 64 : ℝ) ≤ ((d : ℂ)).re := by simp only [ofReal_re]; dsimp only [d]; linarith
  have hd_hi : ((d : ℂ)).re ≤ 5 / 64 := by simp only [ofReal_re]; dsimp only [d]; linarith
  exact not_intervalIntegrable_zetaRatioIntegrand_of_zero (abs_pos.mpr him_ne)
    (by linarith [le_max_right U₀ (γ₀ + 1)]) ha_hi (by dsimp [d]; linarith) ha_ne hd_zero
    (hbound U (le_max_left _ _) a a d d (by simpa using ha_lo) (by simpa using ha_hi)
      (by simpa using ha_lo) (by simpa using ha_hi) hd_lo hd_hi hd_lo hd_hi
      (by simpa using hU_nn) (by simpa using hU_nn) (by simpa using hU_nn) (by simpa using hU_nn)).1

/-! ### Section 3: Logarithmic-Derivative Bound on `Re s = σ_0` (`(2.8)`) -/

/-- **`Lemma \ref{lem:zeros}`, `(2.8)`**: `ZetaRatiosHypothesis ϑ ν` implies
`‖logDeriv riemannZeta (σ_0 + i v)‖ ≤ C (log (2 + |v|))^2` uniformly for all `v : ℝ`. -/
theorem exists_norm_logDeriv_riemannZeta_sigma0_le {ϑ ν : ℝ} (hrat : ZetaRatiosHypothesis ϑ ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ,
      ‖logDeriv riemannZeta ((sigma0 : ℂ) + v * I)‖ ≤ C * (Real.log (2 + |v|)) ^ 2 := by
  obtain ⟨C₁, _, hpf⟩ := RiemannZeta.exists_norm_logDeriv_riemannZeta_sub_sum_le
  obtain ⟨C₂, _, hcnt⟩ := RiemannZeta.exists_sum_zetaZeroOrder_closedBall_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨(C₁ + 16 / (7 * Real.log 2) + 64 * C₂) / Real.log 2, by positivity, fun v ↦ ?_⟩
  set s : ℂ := (sigma0 : ℂ) + v * I; set c : ℂ := (2 : ℂ) + v * I
  have hs_re : s.re = 9 / 16 := by simp [s]
  have hs_ball : s ∈ closedBall c 3 := by
    rw [mem_closedBall, dist_eq_norm, show s - c = ((-23 / 16 : ℝ) : ℂ) by
      apply Complex.ext <;> simp [s, c]; norm_num, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> norm_num
  have h1 := hpf v s hs_ball (ne_one_of_re_ne (by linarith))
    (riemannZeta_ne_zero_of_ratios hrat (by linarith) (by linarith))
  have hinv : ‖(s - 1)⁻¹‖ ≤ 16 / 7 := by
    rw [norm_inv]; have habs := Complex.abs_re_le_norm (s - 1); rw [sub_re, hs_re, one_re] at habs
    exact (inv_anti₀ (by norm_num : (0 : ℝ) < 7 / 16) (by linarith)).trans_eq (by norm_num)
  let Z := ∑ ρ ∈ RiemannZeta.zetaZerosInClosedBall c 4, (RiemannZeta.zetaZeroOrder ρ : ℂ) / (s - ρ)
  have hsum_bd : ‖Z‖ ≤ 64 * C₂ * Real.log (|v| + 2) := (norm_sum_le _ _).trans
    ((Finset.sum_le_sum (g := fun ρ ↦ (RiemannZeta.zetaZeroOrder ρ : ℝ) * 64) fun ρ hρ ↦ by
      have hζ₁ := (RiemannZeta.mem_zetaZerosInClosedBall.mp hρ).2
      have hζρ := (RiemannZeta.riemannZeta₁_eq_zero_iff
        (fun h ↦ by rw [h, riemannZeta₁_one] at hζ₁; exact one_ne_zero hζ₁)).mp hζ₁
      have hdist : (1 / 64 : ℝ) ≤ ‖s - ρ‖ := by
        have habs := Complex.abs_re_le_norm (s - ρ); rw [sub_re, hs_re] at habs
        by_cases hlo : (35 / 64 : ℝ) ≤ ρ.re
        · have := lt_of_not_ge fun hle ↦ riemannZeta_ne_zero_of_ratios hrat hlo hle hζρ
          rw [abs_of_neg (by linarith)] at habs; linarith
        · push Not at hlo; rw [abs_of_nonneg (by linarith)] at habs; linarith
      rw [norm_div, Complex.norm_natCast]; exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
        (by norm_num) hdist).trans_eq (by field_simp)).trans (by
      rw [← Finset.sum_mul, ← Nat.cast_sum]
      exact (mul_le_mul_of_nonneg_right (hcnt v) (by norm_num : (0 : ℝ) ≤ 64)).trans_eq (by ring)))
  rw [add_comm (|v|) 2] at h1 hsum_bd
  have hlog_ge : Real.log 2 ≤ Real.log (2 + |v|) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg v])
  have h1_le : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log (2 + |v|) := by
    rw [one_div_mul_eq_div, one_le_div hlog2]; exact hlog_ge
  have h_lin : ‖logDeriv riemannZeta s‖ ≤
      (C₁ + 16 / (7 * Real.log 2) + 64 * C₂) * Real.log (2 + |v|) := by
    have hna := norm_add_le ((logDeriv riemannZeta s + (s - 1)⁻¹ - Z) - (s - 1)⁻¹) Z
    have hns := norm_sub_le (logDeriv riemannZeta s + (s - 1)⁻¹ - Z) (s - 1)⁻¹
    have h16 := mul_le_mul_of_nonneg_left h1_le (by norm_num : (0 : ℝ) ≤ 16 / 7)
    rw [show logDeriv riemannZeta s =
      (logDeriv riemannZeta s + (s - 1)⁻¹ - Z) - (s - 1)⁻¹ + Z by ring]
    linarith [show (16 / 7 : ℝ) * (1 / Real.log 2 * Real.log (2 + |v|)) =
      (16 / (7 * Real.log 2)) * Real.log (2 + |v|) by ring]
  exact h_lin.trans ((mul_le_mul_of_nonneg_left (by
    nlinarith [mul_le_mul_of_nonneg_right h1_le (hlog2.trans_le hlog_ge).le] :
    Real.log (2 + |v|) ≤ (1 / Real.log 2) * (Real.log (2 + |v|)) ^ 2)
      (by positivity)).trans_eq (by ring))

/-! ### Section 4: Zero-Count Bound `N_>(σ_0, T) ≪_ε T^{ϑ + ε}` (`(2.9)`) -/

private lemma hasDerivAt_intervalIntegral_complex {U : Set ℂ} (hU : IsOpen U) {a b : ℝ}
    {F F' : ℂ → ℝ → ℂ} (hF_cont : ContinuousOn F.uncurry (U ×ˢ uIcc a b))
    (hF_deriv : ∀ z ∈ U, ∀ t ∈ uIcc a b, HasDerivAt (fun w ↦ F w t) (F' z t) z)
    (hF'_cont : ContinuousOn F'.uncurry (U ×ˢ uIcc a b)) {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    HasDerivAt (fun z ↦ ∫ t in a..b, F z t) (∫ t in a..b, F' z₀ t) z₀ := by
  have hfderiv : ContinuousOn (fun p : ℂ × ℝ ↦ fderiv ℂ (fun w ↦ F w p.2) p.1) (U ×ˢ uIcc a b) :=
    (hF'_cont.smul (continuousOn_const (c := ContinuousLinearMap.id ℂ ℂ))).congr fun p hp ↦ by
      rw [(hF_deriv p.1 hp.1 p.2 hp.2).hasFDerivAt.fderiv]; ext; simp [Function.uncurry]
  have hd := (intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (μ := volume)
    (hU.mem_nhds hz₀) hF_cont (fun t ht z hz ↦
      (hF_deriv z hz t ht).differentiableAt.differentiableWithinAt) hfderiv).hasDerivAt
  have hint : IntervalIntegrable (fun t ↦ fderiv ℂ (fun w ↦ F w t) z₀) volume a b :=
    (hfderiv.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht ↦ ⟨hz₀, ht⟩)).intervalIntegrable
  have hval : (∫ t in a..b, fderiv ℂ (fun w ↦ F w t) z₀) 1 = ∫ t in a..b, F' z₀ t := by
    simp only [intervalIntegral, sub_apply, ContinuousLinearMap.integral_apply hint.1 1,
      ContinuousLinearMap.integral_apply hint.2 1]
    congr 1 <;> refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    · rw [(hF_deriv z₀ hz₀ t (uIoc_subset_uIcc (Ioc_subset_uIoc ht))).hasFDerivAt.fderiv]
      simp [ContinuousLinearMap.toSpanSingleton_apply]
    · rw [(hF_deriv z₀ hz₀ t (uIoc_subset_uIcc (Ioc_subset_uIoc' ht))).hasFDerivAt.fderiv]
      simp [ContinuousLinearMap.toSpanSingleton_apply]
  rwa [← hval]

private lemma hasDerivAt_zetaRatio_shift_integral {U_set : Set ℂ} (hU : IsOpen U_set) {U : ℝ}
    {g : ℂ → ℝ → ℂ} {k den : ℝ → ℂ} (hg_c : Continuous g.uncurry)
    (hg_d : ∀ z ∈ U_set, ∀ t, HasDerivAt (fun w ↦ g w t) 1 z)
    (hg_ne1 : ∀ z ∈ U_set, ∀ t, g z t ≠ 1) (hk : Continuous k)
    (hden_c : Continuous den) (hden_ne : ∀ t, den t ≠ 0) {z₀ : ℂ} (hz₀ : z₀ ∈ U_set) :
    HasDerivAt (fun z ↦ ∫ t in (0 : ℝ)..U, riemannZeta (g z t) * k t / den t)
      (∫ t in (0 : ℝ)..U, deriv riemannZeta (g z₀ t) * k t / den t) z₀ :=
  hasDerivAt_intervalIntegral_complex hU (F := fun z t ↦ riemannZeta (g z t) * k t / den t)
    (F' := fun z t ↦ deriv riemannZeta (g z t) * k t / den t)
    (continuousOn_uncurry_mul_div (differentiableOn_riemannZeta.continuousOn.comp
      hg_c.continuousOn fun p hp ↦ hg_ne1 p.1 hp.1 p.2)
      (hk.continuousOn.comp continuous_snd.continuousOn (fun _ _ ↦ mem_univ _)) hden_c hden_ne)
    (fun w hw t _ ↦ by simpa only [Function.comp_def, mul_one] using
      (((differentiableAt_riemannZeta (hg_ne1 w hw t)).hasDerivAt.comp w (hg_d w hw t)).mul_const
        (k t)).div_const (den t))
    (continuousOn_uncurry_mul_div ((differentiableOn_riemannZeta.deriv isOpen_ne).continuousOn.comp
      hg_c.continuousOn fun p hp ↦ hg_ne1 p.1 hp.1 p.2)
      (hk.continuousOn.comp continuous_snd.continuousOn (fun _ _ ↦ mem_univ _)) hden_c hden_ne)
    hz₀

private lemma exists_norm_integral_logDeriv_sigma0_le {ϑ ν : ℝ} (hν : 0 < ν)
    (hrat : ZetaRatiosHypothesis ϑ ν) {ε : ℝ} (hε : 0 < ε) : ∃ C U₁ : ℝ,
      0 < C ∧ 2 ≤ U₁ ∧ ∀ U : ℝ, U₁ ≤ U →
        ‖∫ t in (0 : ℝ)..U, logDeriv riemannZeta ((sigma0 : ℂ) + t * I)‖ ≤ C * U ^ (ϑ + ε) := by
  obtain ⟨C₀, U₀, hC₀, hU₀, hbound⟩ := hrat ε hε
  set U₁ : ℝ := max (max U₀ 2) ((128 : ℝ) ^ (1 / ν) + 1)
  refine ⟨128 * C₀, U₁, by positivity, (le_max_right _ _).trans (le_max_left _ _), fun U hU ↦ ?_⟩
  have hU_rpow : (1 / 128 : ℝ) ≤ U ^ ν := by
    have hp := Real.rpow_le_rpow (by positivity) (show (128 : ℝ) ^ (1 / ν) ≤ U by
      linarith [(le_max_right (max U₀ 2) ((128 : ℝ) ^ (1 / ν) + 1)).trans hU]) hν.le
    rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hν.ne', Real.rpow_one] at hp
    exact (by norm_num : (1 / 128 : ℝ) ≤ 128).trans hp
  set G : ℂ → ℂ := fun α ↦ (∫ t in (0 : ℝ)..U,
    riemannZeta ((1 / 2 : ℂ) + α + t * I) / riemannZeta ((sigma0 : ℂ) + t * I)) - U
  have hG_bd : ∀ α ∈ closedBall (eta : ℂ) (1 / 128), ‖G α‖ ≤ C₀ * U ^ (ϑ + ε) := fun α hα ↦ by
    rw [mem_closedBall, dist_eq_norm] at hα
    have hα_d : |α.re - eta| ≤ 1 / 128 :=
      (Complex.abs_re_le_norm (α - (eta : ℂ))).trans (by simpa using hα)
    have hα_im : |α.im| ≤ U ^ ν := ((by simpa using Complex.abs_im_le_norm (α - (eta : ℂ)) :
      |α.im| ≤ ‖α - (eta : ℂ)‖).trans hα).trans hU_rpow
    have hη_im : |(eta : ℂ).im| ≤ U ^ ν := by simpa using (by linarith : 0 ≤ U ^ ν)
    have hη := eta_re_bounds (c := (eta : ℂ)) (by simp)
    have hmain := (hbound U (((le_max_left _ _).trans (le_max_left _ _)).trans hU) α eta eta eta
      (eta_closedBand_lo hα_d) (eta_closedBand_hi hα_d) hη.1 hη.2 hη.1 hη.2 hη.1 hη.2
      hα_im hη_im hη_im hη_im).2
    change ‖(∫ t in (0 : ℝ)..U, zetaRatioIntegrand α eta eta eta t) -
        ((U : ℂ) * ratioMainFactor α eta eta eta +
          ∫ t in (0 : ℝ)..U,
            (((t : ℂ) / (2 * (Real.pi : ℂ))) ^ (-α - (eta : ℂ))) *
              ratioMainFactor (-eta) (-α) eta eta)‖ ≤
      C₀ * U ^ (ϑ + ε) at hmain
    rw [ratioMainFactor_eq_one_of_eta
        (by have := eta_closedBand_lo hα_d; simp [eta_def] at *; linarith),
      ratioMainFactor_swapped_eq_zero_of_eta] at hmain
    simp only [mul_one, mul_zero, intervalIntegral.integral_zero, add_zero] at hmain
    rwa [intervalIntegral.integral_congr fun t _ ↦ by
      change (riemannZeta ((1 / 2 : ℂ) + α + t * I) * riemannZeta ((1 / 2 : ℂ) + eta - t * I)) /
        (riemannZeta ((1 / 2 : ℂ) + eta + t * I) * riemannZeta ((1 / 2 : ℂ) + eta - t * I)) = _
      rw [show (1 / 2 : ℂ) + eta + t * I = (sigma0 : ℂ) + t * I by rw [sigma0_def]; push_cast; ring,
        mul_div_mul_right _ _ (riemannZeta_ne_zero_of_ratios hrat (s := (1 / 2 : ℂ) + eta - t * I)
          (by simp [eta_def]; norm_num) (by simp [eta_def]; norm_num))]] at hmain
  have hG_hd : ∀ α₀ ∈ ball (eta : ℂ) (1 / 64), HasDerivAt G
      (∫ t in (0 : ℝ)..U, deriv riemannZeta ((1 / 2 : ℂ) + α₀ + t * I) /
        riemannZeta ((sigma0 : ℂ) + t * I)) α₀ := fun α₀ hα₀ ↦
    (((hasDerivAt_zetaRatio_shift_integral (g := fun w t ↦ (1 / 2 : ℂ) + w + t * I) (U := U)
      (k := fun _ ↦ (1 : ℂ)) isOpen_ball (by fun_prop)
      (fun w _ t ↦ hasDerivAt_const_add_add (1 / 2 : ℂ) (t * I) w)
      (fun α hα t ↦ add_ofReal_mul_I_ne_one (fun h ↦ by
        have := (abs_lt.mp (abs_re_sub_lt hα)).2; simp [eta_def] at *; linarith) t)
      continuous_const (cont_zeta_add (sigma0 : ℂ) (by simp; norm_num))
      (fun _ ↦ riemannZeta_ne_zero_of_ratios hrat (by simp; norm_num) (by simp; norm_num))
      hα₀).sub_const (U : ℂ)).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
        dsimp only [G]; simp only [mul_one])).congr_deriv
      (intervalIntegral.integral_congr fun t _ ↦ by simp only [mul_one])
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := (eta : ℂ)) (R := 1 / 128)
    (C := C₀ * U ^ (ϑ + ε)) (by norm_num) (diffContOnCl_of_two_mul (by norm_num) (by
      rw [show ball (eta : ℂ) (2 * (1 / 128)) = ball (eta : ℂ) (1 / 64) by norm_num]
      exact fun α hα ↦ (hG_hd α hα).differentiableAt.differentiableWithinAt))
    (fun α hα ↦ hG_bd α (sphere_subset_closedBall hα))
  rw [(hG_hd eta (mem_ball_self (by norm_num))).deriv,
    show (∫ t in (0 : ℝ)..U, deriv riemannZeta ((1 / 2 : ℂ) + eta + t * I) /
        riemannZeta ((sigma0 : ℂ) + t * I)) =
      ∫ t in (0 : ℝ)..U, logDeriv riemannZeta ((sigma0 : ℂ) + t * I) from
      intervalIntegral.integral_congr fun t _ ↦ by
        rw [show (1 / 2 : ℂ) + eta + t * I = (sigma0 : ℂ) + t * I by
          rw [sigma0_def]; push_cast; ring, logDeriv_apply]] at hcauchy
  exact hcauchy.trans_eq (by ring)

private noncomputable def rightLineAntideriv (t : ℝ) : ℂ := ∑' n : ℕ, if 2 ≤ n then
    ((Λ n : ℂ) / (((n : ℝ) : ℂ) ^ (2 : ℂ) * (Real.log n : ℂ) * I)) *
      ((n : ℝ) : ℂ) ^ (-(t : ℂ) * I) else 0
private lemma exists_bound_integral_logDeriv_two_add : ∃ M₂ : ℝ, 0 < M₂ ∧ ∀ a b : ℝ,
      ‖∫ t in a..b, logDeriv riemannZeta ((2 : ℂ) + t * I)‖ ≤ M₂ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let u : ℕ → ℝ := fun n ↦ (1 / Real.log 2) * ‖LSeries.term (fun k ↦ (Λ k : ℂ)) (3 / 2 : ℝ) n‖
  have hu_sum : Summable u :=
    (ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num)).norm.mul_left (1 / Real.log 2)
  let F : ℕ → ℂ → ℂ := fun n w ↦ if 2 ≤ n then
    ((Λ n : ℂ) / (((n : ℝ) : ℂ) ^ (2 : ℂ) * (Real.log n : ℂ) * I)) * ((n : ℝ) : ℂ) ^ (-w * I)
    else 0
  let F' : ℕ → ℂ → ℂ :=
    fun n w ↦ if 2 ≤ n then -LSeries.term (fun k ↦ (Λ k : ℂ)) (2 + w * I) n else 0
  have hF_bd : ∀ (n : ℕ) (w : ℂ), w ∈ {z : ℂ | z.im < 1 / 2} → ‖F n w‖ ≤ u n := fun n w hw ↦ by
    dsimp only [F, u]; rw [mem_ofPred_eq] at hw; split_ifs with hn
    · have hn_pos : (0 : ℝ) < n := by positivity
      have hlog_n : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
      rw [LSeries.term_of_ne_zero (by omega)]; simp only [norm_mul, norm_div, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Complex.norm_I, mul_one,
        Real.norm_of_nonneg (hlog2.trans_le hlog_n).le, show ((n : ℂ)) = ((n : ℝ) : ℂ) by simp,
        Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, re_ofNat, ofReal_re]
      have hexp : (-w * I).re ≤ (1 / 2 : ℝ) := by
        simp only [neg_mul, neg_re, mul_re, I_re, mul_zero, I_im, mul_one, zero_sub, neg_neg]
        linarith
      refine ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast (by omega : 1 ≤ n)) hexp) (by positivity)).trans_eq ?_).trans
        (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hlog2 hlog_n) (by positivity))
      rw [div_eq_mul_inv, mul_inv, ← div_eq_mul_inv,
        show (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) ^ (2 : ℝ) * ((n : ℝ) ^ (1 / 2 : ℝ))⁻¹ by
          rw [← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos]; norm_num]; field_simp
    · simp only [norm_zero]; exact mul_nonneg (by positivity) (norm_nonneg _)
  have hF_diff : ∀ n : ℕ, DifferentiableOn ℂ (F n) {z : ℂ | z.im < 1 / 2} := fun n w _ ↦ by
    dsimp only [F]; split_ifs with hn
    · exact ((diffAt_cpow_shift (Complex.ofReal_ne_zero.mpr (by positivity : (0 : ℝ) < n).ne')
        (by simpa using (hasDerivAt_id w).neg.mul_const I :
          HasDerivAt (fun z : ℂ ↦ -z * I) (-I) w)).const_mul _).differentiableWithinAt
    · exact (differentiableAt_const (0 : ℂ)).differentiableWithinAt
  have hF_deriv_eq : ∀ (n : ℕ) (w : ℂ), deriv (F n) w = F' n w := fun n w ↦ by
    dsimp only [F, F']; split_ifs with hn
    · have hn_pos : (0 : ℝ) < n := by positivity
      have hn0 : ((n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
      have hlog_ne : (Real.log n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
        (hlog2.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hn))).ne'
      have hcpow : HasDerivAt (fun z : ℂ ↦ ((n : ℝ) : ℂ) ^ (-z * I))
          (((n : ℝ) : ℂ) ^ (-w * I) * (Real.log n : ℂ) * (-I)) w := by
        simpa [Complex.ofReal_log hn_pos.le, Function.comp_def] using
          ((hasDerivAt_id (-w * I)).const_cpow (Or.inl hn0)).comp w
            (by simpa using (hasDerivAt_id w).neg.mul_const I :
              HasDerivAt (fun z : ℂ ↦ -z * I) (-I) w)
      rw [(hcpow.const_mul _).deriv, LSeries.term_of_ne_zero (by omega),
        show (n : ℂ) = ((n : ℝ) : ℂ) by simp, Complex.cpow_add _ _ hn0,
        show -w * I = -(w * I) by ring, Complex.cpow_neg]
      field_simp [Complex.cpow_ne_zero_iff.mpr (Or.inl hn0), hlog_ne]
    · exact deriv_const w (0 : ℂ)
  have hopen : IsOpen {z : ℂ | z.im < 1 / 2} := isOpen_lt continuous_im continuous_const
  have hderiv_real : ∀ t : ℝ,
      HasDerivAt rightLineAntideriv (logDeriv riemannZeta ((2 : ℂ) + t * I)) t := fun t ↦ by
    have ht_mem : (t : ℂ) ∈ {z : ℂ | z.im < 1 / 2} := by simp
    have hsum_d := Complex.hasSum_deriv_of_summable_norm hu_sum hF_diff hopen hF_bd ht_mem
    simp_rw [hF_deriv_eq] at hsum_d
    have hlogd : logDeriv riemannZeta ((2 : ℂ) + t * I) = ∑' n : ℕ, F' n (t : ℂ) := by
      rw [logDeriv_apply, ← neg_neg (deriv _ _ / _), ← neg_div,
        ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (by simp)]
      change -(∑' n : ℕ, LSeries.term (fun k ↦ (Λ k : ℂ)) ((2 : ℂ) + t * I) n) = _
      rw [← tsum_neg]; refine tsum_congr fun n ↦ ?_; dsimp only [F']; split_ifs with hn; · rfl
      · interval_cases n <;> simp [ArithmeticFunction.vonMangoldt_apply_one]
    have hd := ((Complex.differentiableOn_tsum_of_summable_norm hu_sum hF_diff hopen
      hF_bd).differentiableAt (hopen.mem_nhds ht_mem)).hasDerivAt
    rw [← hsum_d.tsum_eq, ← hlogd] at hd
    exact (hd.comp t Complex.ofRealCLM.hasDerivAt).congr_deriv (mul_one _)
  refine ⟨2 * (∑' n : ℕ, u n) + 1, by positivity, fun a b ↦ ?_⟩
  have hbound_t : ∀ t : ℝ, ‖rightLineAntideriv t‖ ≤ ∑' n : ℕ, u n := fun t ↦
    (norm_tsum_le_tsum_norm (hu_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ hF_bd n (t : ℂ) (by simp)))).trans
      ((hu_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun n ↦ hF_bd n (t : ℂ) (by simp))).tsum_le_tsum
          (fun n ↦ hF_bd n (t : ℂ) (by simp)) hu_sum)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv_real t)
    ((Continuous.intervalIntegrable (ContinuousOn.comp_continuous (s := {z : ℂ | 1 < z.re})
      (fun z hz ↦ (differentiableAt_logDeriv_zeta
        (ne_one_of_re_ne (by simp only [mem_ofPred_eq] at hz; linarith))
        (riemannZeta_ne_zero_of_one_le_re
          (by simp only [mem_ofPred_eq] at hz; exact hz.le))).continuousAt.continuousWithinAt)
      (by fun_prop) (fun t ↦ by simp)) a b))]
  linarith [norm_sub_le (rightLineAntideriv b) (rightLineAntideriv a), hbound_t b, hbound_t a]
private lemma intervalIntegrable_logDeriv_sigma0 {ϑ ν : ℝ} (hrat : ZetaRatiosHypothesis ϑ ν)
    (a b : ℝ) : IntervalIntegrable (fun y : ℝ ↦ logDeriv riemannZeta ((sigma0 : ℂ) + y * I))
      volume a b :=
  ((show DifferentiableOn ℂ (logDeriv riemannZeta)
      {z : ℂ | (35 / 64 : ℝ) < z.re ∧ z.re < 37 / 64} from fun z hs ↦
    (differentiableAt_logDeriv_zeta (ne_one_of_re_ne (z := z)
      (by linarith [(show z.re < 37 / 64 from hs.2)]))
      (riemannZeta_ne_zero_of_ratios hrat hs.1.le hs.2.le)).differentiableWithinAt
    ).continuousOn.comp_continuous (by fun_prop) fun y ↦ by
      simp [sigma0_eq]; constructor <;> norm_num).intervalIntegrable a b

private lemma zeroCountAbove_sub_le_of_good_heights {ϑ ν : ℝ}
    (hrat : ZetaRatiosHypothesis ϑ ν) {T t₀ T' : ℝ} (hT : 4 ≤ T)
    (ht₀_lo : 2 ≤ t₀) (ht₀_hi : t₀ ≤ 3) (hT'_lo : T ≤ T') (hT'_hi : T' ≤ T + 1)
    (ht₀_no_zero : ∀ s : ℂ, riemannZeta s = 0 → |s.im| ≠ t₀)
    (hT'_no_zero : ∀ s : ℂ, riemannZeta s = 0 → |s.im| ≠ T') :
    2 * Real.pi * ((zeroCountAbove sigma0 T : ℝ) - (zeroCountAbove sigma0 t₀ : ℝ)) ≤
      ‖∫ x : ℝ in sigma0..2, logDeriv riemannZeta ((x : ℂ) + t₀ * I)‖ +
      ‖∫ x : ℝ in sigma0..2, logDeriv riemannZeta ((x : ℂ) + T' * I)‖ +
      ‖∫ y : ℝ in t₀..T', logDeriv riemannZeta ((2 : ℂ) + y * I)‖ +
      ‖∫ y : ℝ in t₀..T', logDeriv riemannZeta ((sigma0 : ℂ) + y * I)‖ := by
  classical
  let z : ℂ := (sigma0 : ℂ) + t₀ * I; let w : ℂ := (2 : ℂ) + T' * I
  have hre_le : z.re ≤ w.re := by simp [z, w, sigma0_eq]; norm_num
  have him_le : z.im ≤ w.im := by simp [z, w]; linarith
  let U_open : Set ℂ := {s : ℂ | 0 < s.re ∧ 0 < s.im ∧ s.im < T + 2}
  have hU_open : IsOpen U_open := (isOpen_lt continuous_const continuous_re).inter
    ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const))
  have hRU : Complex.Rectangle z w ⊆ U_open := fun s hs ↦ by
    dsimp only [Complex.Rectangle] at hs; rw [Complex.mem_reProdIm, uIcc_of_le hre_le,
      uIcc_of_le him_le, Set.mem_Icc, Set.mem_Icc] at hs
    simp only [z, w, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, re_ofNat, add_im, mul_im, im_ofNat, zero_add, sigma0_eq] at hs
    exact ⟨by linarith [hs.1.1], by linarith [hs.2.1], by linarith [hs.2.2, hT'_hi]⟩
  have hζ_an : AnalyticOnNhd ℂ riemannZeta U_open := fun s hs ↦
    differentiableOn_riemannZeta.analyticOnNhd isOpen_ne s fun h1 ↦ by
      rw [h1, mem_ofPred_eq, one_im] at hs; linarith [hs.2.1]
  have hfr_ne : ∀ s ∈ frontier (Complex.Rectangle z w), riemannZeta s ≠ 0 := by
    intro s hs hζ; rw [Complex.frontier_rectangle] at hs; rcases hs with hs1 | hs2
    · rw [Complex.mem_reProdIm, mem_insert_iff, mem_singleton_iff] at hs1
      simp only [z, w, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        add_zero, zero_add, im_ofNat] at hs1
      rcases hs1.2 with h | h
      · exact ht₀_no_zero s hζ (h ▸ abs_of_pos (by linarith))
      · exact hT'_no_zero s hζ (h ▸ abs_of_pos (by linarith))
    · rw [Complex.mem_reProdIm, mem_insert_iff, mem_singleton_iff] at hs2
      simp only [z, w, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, re_ofNat, sigma0_eq] at hs2
      rcases hs2.1 with hσ | h2
      · exact riemannZeta_ne_zero_of_ratios hrat (by linarith) (by linarith) hζ
      · exact riemannZeta_ne_zero_of_one_le_re (by linarith) hζ
  have harg := TauCeti.Contour.argumentPrinciple_rectBoundary_of_analyticOnNhd
    hre_le him_le hU_open hRU hζ_an (fun x hx hζ ↦ by
      rw [RiemannZeta.mem_zetaZerosInBox, abs_of_pos hx.2.1]
      exact ⟨hζ, hx.1.le, le_of_not_gt fun h1 ↦ riemannZeta_ne_zero_of_one_le_re h1.le hζ,
        hx.2.2.le⟩) hfr_ne
  rw [Complex.integral_rectBoundary fun s hs ↦ (differentiableAt_logDeriv_zeta (fun h ↦ by
      have hmem := hRU ((Complex.isClosed_rectangle z w).frontier_subset hs)
      rw [h, mem_ofPred_eq, one_im] at hmem; linarith [hmem.2.1])
      (hfr_ne s hs)).continuousAt.continuousWithinAt] at harg
  simp only [z, w, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero, add_im, mul_im, zero_add, re_ofNat, im_ofNat] at harg
  let B_T := (RiemannZeta.zetaZerosInBox sigma0 T).filter (fun ρ ↦ sigma0 < ρ.re ∧ 0 < ρ.im)
  let B_t₀ := (RiemannZeta.zetaZerosInBox sigma0 t₀).filter (fun ρ ↦ sigma0 < ρ.re ∧ 0 < ρ.im)
  let B_rect := (RiemannZeta.zetaZerosInBox 0 (T + 2)).filter (fun ρ ↦ ρ ∈ Complex.Rectangle z w)
  have hsub_fin : B_T ⊆ B_t₀ ∪ B_rect := fun ρ hρ ↦ by
    rw [Finset.mem_filter, RiemannZeta.mem_zetaZerosInBox] at hρ
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases le_or_gt ρ.im t₀ with hle | hgt
    · exact Or.inl ⟨RiemannZeta.mem_zetaZerosInBox.mpr
        ⟨hρ.1.1, hρ.1.2.1, hρ.1.2.2.1, (abs_of_pos hρ.2.2).symm ▸ hle⟩, hρ.2⟩
    · refine Or.inr ⟨RiemannZeta.mem_zetaZerosInBox.mpr ⟨hρ.1.1,
        (by rw [sigma0_eq]; norm_num : (0 : ℝ) ≤ sigma0).trans hρ.1.2.1,
        hρ.1.2.2.1, hρ.1.2.2.2.trans (by linarith)⟩, ?_⟩
      dsimp only [Complex.Rectangle]; rw [Complex.mem_reProdIm, uIcc_of_le hre_le,
        uIcc_of_le him_le, Set.mem_Icc, Set.mem_Icc]; simp [z, w]
      exact ⟨⟨by rw [sigma0_eq] at hρ; linarith, hρ.1.2.2.1.trans (by norm_num)⟩,
        ⟨hgt.le, (abs_of_pos hρ.2.2 ▸ hρ.1.2.2.2).trans hT'_lo⟩⟩
  have hord_eq : ∀ ρ ∈ B_rect, RiemannZeta.zetaZeroOrder ρ = analyticOrderNatAt riemannZeta ρ :=
    fun ρ hρ ↦ by
      have hmem_U := hRU (Finset.mem_filter.mp hρ).2
      have hρ1 : ρ ≠ 1 := fun h ↦ by rw [h, mem_ofPred_eq, one_im] at hmem_U; linarith [hmem_U.2.1]
      have hfn : riemannZeta₁ =ᶠ[𝓝 ρ] ((fun u : ℂ ↦ u - 1) * riemannZeta) := by
        filter_upwards [isOpen_ne.mem_nhds hρ1] with u hu; simp only [Pi.mul_apply]
        rw [riemannZeta_eq_inv_sub_mul hu, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hu),
          one_mul]
      have hlin : AnalyticAt ℂ (fun u : ℂ ↦ u - 1) ρ :=
        (analyticAt_id (𝕜 := ℂ)).sub analyticAt_const
      change analyticOrderNatAt riemannZeta₁ ρ = _
      rw [analyticOrderNatAt, analyticOrderNatAt, analyticOrderAt_congr hfn,
        analyticOrderAt_mul hlin (hζ_an ρ hmem_U),
        hlin.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hρ1), zero_add]
  have hnat_sum : zeroCountAbove sigma0 T ≤
      zeroCountAbove sigma0 t₀ + ∑ ρ ∈ B_rect, analyticOrderNatAt riemannZeta ρ := by
    rw [zeroCountAbove_def, zeroCountAbove_def,
      ← Finset.sum_congr rfl (g := analyticOrderNatAt riemannZeta) hord_eq]
    change ∑ ρ ∈ B_T, RiemannZeta.zetaZeroOrder ρ ≤
      ∑ ρ ∈ B_t₀, RiemannZeta.zetaZeroOrder ρ + ∑ ρ ∈ B_rect, RiemannZeta.zetaZeroOrder ρ
    have := Finset.sum_union_inter (s₁ := B_t₀) (s₂ := B_rect) (f := RiemannZeta.zetaZeroOrder)
    have := Finset.sum_le_sum_of_subset (f := RiemannZeta.zetaZeroOrder) hsub_fin; omega
  have h1 := congrArg norm harg
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    Complex.norm_I, mul_one, show ‖(2 : ℂ)‖ = 2 by norm_num, ← Nat.cast_sum, Complex.norm_natCast,
    Nat.cast_sum] at h1
  set I_bot := ∫ x : ℝ in sigma0..2, logDeriv riemannZeta ((x : ℂ) + t₀ * I)
  set I_top := ∫ x : ℝ in sigma0..2, logDeriv riemannZeta ((x : ℂ) + T' * I)
  set I_rt := ∫ y : ℝ in t₀..T', logDeriv riemannZeta ((2 : ℂ) + y * I)
  set I_lt := ∫ y : ℝ in t₀..T', logDeriv riemannZeta ((sigma0 : ℂ) + y * I)
  have h2 := norm_sub_le (I_bot - I_top + I • I_rt) (I • I_lt)
  have h3 := norm_add_le (I_bot - I_top) (I • I_rt); have h4 := norm_sub_le I_bot I_top
  rw [norm_smul, Complex.norm_I, one_mul] at h2 h3
  have hcount : (zeroCountAbove sigma0 T : ℝ) ≤ (zeroCountAbove sigma0 t₀ : ℝ) +
      ∑ ρ ∈ B_rect, (analyticOrderNatAt riemannZeta ρ : ℝ) := by exact_mod_cast hnat_sum
  dsimp only [B_rect, z, w] at hcount h1
  simp only [Complex.ofReal_ofNat] at h1
  change ‖I_bot - I_top + I • I_rt - I • I_lt‖ = _ at h1
  nlinarith [Real.pi_pos]

/-- **`Lemma \ref{lem:zeros}`, `(2.9)`**: `ZetaRatiosHypothesis ϑ ν` implies
`N_>(σ_0, T) ≤ C T^{ϑ + ε}` for all `T ≥ 2` and `ε > 0`. -/
theorem exists_zeroCountAbove_sigma0_le {ϑ ν : ℝ} (hϑ : 0 ≤ ϑ) (hν : 0 < ν)
    (hrat : ZetaRatiosHypothesis ϑ ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → (zeroCountAbove sigma0 T : ℝ) ≤ C * T ^ (ϑ + ε) := by
  obtain ⟨C₁, U₁, _, _, hleft_int⟩ := exists_norm_integral_logDeriv_sigma0_le hν hrat hε
  obtain ⟨Ch, _, hhoriz⟩ := RiemannZeta.exists_good_height_and_logDeriv_bound
  obtain ⟨M₂, _, hright_int⟩ := exists_bound_integral_logDeriv_two_add
  obtain ⟨t₀, ht₀_lo, ht₀_hi, ht₀_no_zero, ht₀_bd⟩ := hhoriz 2 le_rfl
  let T_thresh : ℝ := max 4 U₁
  let A₀ : ℝ := 2 * Real.pi * (zeroCountAbove sigma0 t₀ : ℝ) +
    (2 - sigma0) * (Ch * (Real.log 2) ^ 2) + M₂ +
    ‖∫ t in (0 : ℝ)..t₀, logDeriv riemannZeta ((sigma0 : ℂ) + t * I)‖
  let K_large : ℝ :=
    (A₀ / (2 : ℝ) ^ (ϑ + ε) + (2 - sigma0) * Ch * (2 / ε) ^ 2 + C₁ * (2 : ℝ) ^ (ϑ + ε) + 1) /
      (2 * Real.pi)
  let K_small : ℝ := (zeroCountAbove sigma0 T_thresh : ℝ) / (2 : ℝ) ^ (ϑ + ε) + 1
  refine ⟨max K_large K_small, lt_of_lt_of_le (by positivity) (le_max_right _ _), fun T hT ↦ ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_two hT
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (ϑ + ε) := by positivity
  have hpow_ge2 : (2 : ℝ) ^ (ϑ + ε) ≤ T ^ (ϑ + ε) :=
    Real.rpow_le_rpow (by norm_num) hT (by positivity)
  by_cases hT_le : T ≤ T_thresh
  · refine (Nat.cast_le.mpr (zeroCountAbove_mono_right hT_le)).trans ?_
    rw [← div_mul_cancel₀ (zeroCountAbove sigma0 T_thresh : ℝ) h2pos.ne']
    exact mul_le_mul ((by dsimp only [K_small]; linarith :
      (zeroCountAbove sigma0 T_thresh : ℝ) / (2 : ℝ) ^ (ϑ + ε) ≤ K_small).trans
        (le_max_right _ _)) hpow_ge2 (by positivity) (by positivity)
  · push Not at hT_le; obtain ⟨T', hT'_lo, hT'_hi, hT'_no_zero, hT'_bd⟩ := hhoriz T hT
    have hσ_le2 : sigma0 ≤ 2 := by rw [sigma0_eq]; norm_num
    have hhoriz_bd : ∀ y B : ℝ, (∀ x : ℝ, 9 / 16 ≤ x → x ≤ 2 →
        ‖logDeriv riemannZeta ((x : ℂ) + y * I)‖ ≤ B) →
        ‖∫ x : ℝ in sigma0..2, logDeriv riemannZeta ((x : ℂ) + y * I)‖ ≤ (2 - sigma0) * B :=
      fun y B hB ↦ (intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ by
        rw [uIoc_of_le hσ_le2, Set.mem_Ioc] at hx
        exact hB x (by rw [sigma0_eq] at hx; linarith [hx.1]) hx.2).trans_eq
          (by rw [abs_of_nonneg (by linarith [hσ_le2])]; ring)
    have hbot_bd := hhoriz_bd t₀ (Ch * (Real.log 2) ^ 2)
      fun x _ _ ↦ (ht₀_bd x (by linarith) (by linarith)).1
    have htop_bd := hhoriz_bd T' (Ch * (Real.log T) ^ 2)
      fun x _ _ ↦ (hT'_bd x (by linarith) (by linarith)).1
    have hleft_bd : ‖∫ y : ℝ in t₀..T', logDeriv riemannZeta ((sigma0 : ℂ) + y * I)‖ ≤
        ‖∫ t in (0 : ℝ)..t₀, logDeriv riemannZeta ((sigma0 : ℂ) + t * I)‖ +
          C₁ * (2 : ℝ) ^ (ϑ + ε) * T ^ (ϑ + ε) := by
      rw [eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_logDeriv_sigma0 hrat 0 t₀)
        (intervalIntegrable_logDeriv_sigma0 hrat t₀ T'))]
      have hT'_bd' := hleft_int T' (((le_max_right 4 U₁).trans hT_le.le).trans hT'_lo)
      have hpow_T' : (T') ^ (ϑ + ε) ≤ (2 : ℝ) ^ (ϑ + ε) * T ^ (ϑ + ε) :=
        (Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)).trans_eq
          (Real.mul_rpow (by norm_num) hT_pos.le)
      have htri := norm_sub_le
        (∫ y : ℝ in (0 : ℝ)..T', logDeriv riemannZeta ((sigma0 : ℂ) + y * I))
        (∫ y : ℝ in (0 : ℝ)..t₀, logDeriv riemannZeta ((sigma0 : ℂ) + y * I))
      nlinarith
    have hrect := zeroCountAbove_sub_le_of_good_heights hrat ((le_max_left 4 U₁).trans hT_le.le)
      ht₀_lo (by linarith) hT'_lo hT'_hi ht₀_no_zero hT'_no_zero
    have hright_bd := hright_int t₀ T'
    have hlog_sq : (Real.log T) ^ 2 ≤ (2 / ε) ^ 2 * T ^ (ϑ + ε) :=
      (pow_le_pow_left₀ (Real.log_nonneg (by linarith))
        (Real.log_le_rpow_div hT_pos.le (half_pos hε)) 2).trans
        ((by rw [div_pow, ← Real.rpow_natCast (T ^ (ε / 2)) 2, ← Real.rpow_mul hT_pos.le,
          show ε / 2 * ((2 : ℕ) : ℝ) = ε by push_cast; ring, div_eq_mul_inv, mul_comm]
             field_simp : (T ^ (ε / 2) / (ε / 2)) ^ 2 = (2 / ε) ^ 2 * T ^ ε).trans_le
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (by positivity)))
    have hlog_term := mul_le_mul_of_nonneg_left hlog_sq
      (by rw [sigma0_eq]; positivity : 0 ≤ (2 - sigma0) * Ch)
    have hconst_term : A₀ ≤ (A₀ / (2 : ℝ) ^ (ϑ + ε)) * T ^ (ϑ + ε) := by
      have hnn : 0 ≤ A₀ := by dsimp only [A₀]; rw [sigma0_eq]; positivity
      conv_lhs => rw [← div_mul_cancel₀ A₀ h2pos.ne']
      exact mul_le_mul_of_nonneg_left hpow_ge2 (by positivity)
    have hK_le : 2 * Real.pi * K_large =
        A₀ / (2 : ℝ) ^ (ϑ + ε) + (2 - sigma0) * Ch * (2 / ε) ^ 2 + C₁ * (2 : ℝ) ^ (ϑ + ε) + 1 :=
      mul_div_cancel₀ _ (by positivity : (2 * Real.pi) ≠ 0)
    have hK_mul := mul_le_mul_of_nonneg_left (le_max_left K_large K_small)
      (by positivity : 0 ≤ 2 * Real.pi)
    refine le_of_mul_le_mul_left (((by dsimp only [A₀] at hconst_term ⊢; linarith) :
      2 * Real.pi * (zeroCountAbove sigma0 T : ℝ) ≤
        ((2 - sigma0) * Ch * (2 / ε) ^ 2 + C₁ * (2 : ℝ) ^ (ϑ + ε) + A₀ / (2 : ℝ) ^ (ϑ + ε)) *
          T ^ (ϑ + ε)).trans ?_) (by positivity)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hT_pos.le (ϑ + ε))


end Papers.arxiv_2610_32672
