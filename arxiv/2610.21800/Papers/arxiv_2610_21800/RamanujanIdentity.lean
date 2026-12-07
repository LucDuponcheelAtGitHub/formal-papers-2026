module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diksha Rani Bansal, "A number field
   extension of Ramanujan's identity and its integral representation via the generalized Riemann
   Xi-function", arXiv:2610.21800, https://arxiv.org/abs/2610.21800v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_21800.LambdaResidueSeries
public import Papers.arxiv_2610_21800.LaurentAndDirichlet

import PaperLib.NumberTheory.ClassFieldHecke.HeckeIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Number Field Extension of Ramanujan's Identity (Theorem 2.1 and Corollary 2.2)

This module proves Theorem 2.1 and Corollary 2.2 of Bansal (`arXiv:2610.21800`) under standard
Lean axioms:
1. Term-by-term integral interchange on $\mathrm{Re}(s) = 1 + \delta$ and absolute convergence of
   the $G_K$ series (`summable_numberFieldG_series`, `verticalLineIntegral_integrandG_eq_tsum`).
2. Higher-order residue formula at $s = 1$ (order $r_2 + 2$) and vertical contour shift from
   $\mathrm{Re}(s) = 1/2$ to $\mathrm{Re}(s) = 1 + \delta$ (`residueTermG_eq_iteratedDeriv`,
   `verticalLineIntegral_integrandG_half_eq`).
3. Critical-line algebraic identity and Titchmarsh integral evaluation proving **Theorem 2.1**
   (`numberField_ramanujan_identity`).
4. Specialization to $\mathbb{Q}$ proving **Corollary 2.2** (`numberFieldG_rat_eq`,
   `ramanujan_lost_notebook_identity`).

## Main declarations

* `Papers.arxiv_2610_21800.summable_numberFieldG_series`
* `Papers.arxiv_2610_21800.verticalLineIntegral_integrandG_eq_tsum`
* `Papers.arxiv_2610_21800.residueTermG_eq_iteratedDeriv`
* `Papers.arxiv_2610_21800.numberField_ramanujan_identity`
* `Papers.arxiv_2610_21800.numberFieldG_rat_eq`
* `Papers.arxiv_2610_21800.ramanujan_lost_notebook_identity`

## Source correspondence

* `Number_field_extension_of_Ramanujan_id._Bansal.tex` (`arXiv:2610.21800v2`):
  - Eq. (4.3) (`...:568`): `summable_numberFieldG_series`,
    `verticalLineIntegral_integrandG_eq_tsum`
  - Eq. (4.2) (`...:554`) and Eq. (2.1) (`...:303`): `residueTermG_eq_iteratedDeriv`,
    `verticalLineIntegral_integrandG_half_eq`
  - Theorem 2.1 (`...:301–315`): `numberField_ramanujan_identity`
  - Corollary 2.2 (`...:317–319`), Eq. (1.2) (`...:115`): `numberFieldG_rat_eq`,
    `ramanujan_lost_notebook_identity`
-/

public section

noncomputable section

open Complex Filter MeasureTheory NumberField NumberField.Hecke NumberField.InfinitePlace Set
  TauCeti.Contour Topology
open scoped BigOperators Nat Real

namespace Papers.arxiv_2610_21800

/-! ### Part 1: Integral Interchange on $\mathrm{Re}(s) = 1 + \delta$ -/

private lemma one_add_delta_ne_int {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∀ k : ℤ, (1 + δ : ℝ) ≠ (k : ℝ) := fun k hk ↦ by
  have h1 : (1 : ℤ) < k := by exact_mod_cast (show (1 : ℝ) < (k : ℝ) by linarith)
  have h2 : k < (2 : ℤ) := by exact_mod_cast (show (k : ℝ) < 2 by linarith)
  omega

private lemma integrable_lambdaKernel_line (K : Type*) [Field K] [NumberField K]
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Integrable (fun t : ℝ ↦
      dedekindZetaCont K (1 - (((1 + δ : ℝ) : ℂ) + (t : ℂ) * I)) /
        Complex.sin ((Real.pi : ℂ) * (((1 + δ : ℝ) : ℂ) + (t : ℂ) * I)) ^
          Module.finrank ℚ K) := by
  have hint := integrable_lambdaIntegrand K (one_add_delta_ne_int hδ0 hδ1)
    (y := (1 : ℂ)) (by simp)
  simpa only [Complex.one_cpow, mul_one] using hint

private lemma norm_nat_mul_pos_cpow_neg_line {x δ : ℝ} (hx : 0 < x) (m : ℕ) (t : ℝ) :
    ‖(((m + 1 : ℕ) : ℂ) * (x : ℂ)) ^ (-(((1 + δ : ℝ) : ℂ) + (t : ℂ) * I))‖ =
      ((m + 1 : ℕ) : ℝ) ^ (-(1 + δ)) * x ^ (-(1 + δ)) := by
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hmx_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) * x := mul_pos hm_pos hx
  rw [show (((m + 1 : ℕ) : ℂ) * (x : ℂ)) = ((((m + 1 : ℕ) : ℝ) * x : ℝ) : ℂ) by
      push_cast; rfl,
    Complex.norm_cpow_eq_rpow_re_of_pos hmx_pos,
    show (-(((1 + δ : ℝ) : ℂ) + (t : ℂ) * I)).re = -(1 + δ) by simp,
    Real.mul_rpow hm_pos.le hx.le]

/-- Absolute convergence of the series $\sum_{m=1}^{\infty} \mathtt{a}_K(m) \lambda_K(m x)$
appearing in $G_K(x)$ for $0 < \delta < 1$ and $x > 0$. -/
theorem summable_numberFieldG_series (K : Type*) [Field K] [NumberField K]
    {x δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hx : 0 < x) :
    Summable (fun m : ℕ ↦
      (idealNormCount K (m + 1) : ℂ) *
        numberFieldLambda K (((m + 1 : ℕ) : ℂ) * (x : ℂ)) δ) := by
  have hK0 := integrable_lambdaKernel_line K hδ0 hδ1
  set I0 : ℝ := ∫ t : ℝ, ‖dedekindZetaCont K (1 - (((1 + δ : ℝ) : ℂ) + (t : ℂ) * I)) /
    Complex.sin ((Real.pi : ℂ) * (((1 + δ : ℝ) : ℂ) + (t : ℂ) * I)) ^ Module.finrank ℚ K‖
  have hsum_dir : Summable (fun m : ℕ ↦
      (idealNormCount K (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-(1 + δ))) := by
    simpa only [idealDivisorCount_one] using
      summable_idealDivisorCount_mul_rpow K 1 (σ := 1 + δ) (by linarith)
  refine Summable.of_norm_bounded
    (g := fun m : ℕ ↦
      (1 / (2 * Real.pi) * (x ^ (-(1 + δ)) * I0)) *
        ((idealNormCount K (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-(1 + δ))))
    (hsum_dir.mul_left _) fun m ↦ ?_
  rw [numberFieldLambda_def, verticalLineIntegral_def, norm_mul, norm_mul,
    Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hint_bd :
      ‖∫ t : ℝ,
          dedekindZetaCont K (1 - (((1 + δ : ℝ) : ℂ) + (t : ℂ) * I)) /
            Complex.sin ((Real.pi : ℂ) * (((1 + δ : ℝ) : ℂ) + (t : ℂ) * I)) ^
              Module.finrank ℚ K *
            (((m + 1 : ℕ) : ℂ) * (x : ℂ)) ^ (-(((1 + δ : ℝ) : ℂ) + (t : ℂ) * I))‖ ≤
        ((m + 1 : ℕ) : ℝ) ^ (-(1 + δ)) * x ^ (-(1 + δ)) * I0 := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    have hpt : (fun t : ℝ ↦
        ‖dedekindZetaCont K (1 - (((1 + δ : ℝ) : ℂ) + (t : ℂ) * I)) /
          Complex.sin ((Real.pi : ℂ) * (((1 + δ : ℝ) : ℂ) + (t : ℂ) * I)) ^
            Module.finrank ℚ K *
          (((m + 1 : ℕ) : ℂ) * (x : ℂ)) ^ (-(((1 + δ : ℝ) : ℂ) + (t : ℂ) * I))‖) =
        fun t : ℝ ↦
          (((m + 1 : ℕ) : ℝ) ^ (-(1 + δ)) * x ^ (-(1 + δ))) *
            ‖dedekindZetaCont K (1 - (((1 + δ : ℝ) : ℂ) + (t : ℂ) * I)) /
              Complex.sin ((Real.pi : ℂ) * (((1 + δ : ℝ) : ℂ) + (t : ℂ) * I)) ^
                Module.finrank ℚ K‖ := by
      funext t
      rw [norm_mul, norm_nat_mul_pos_cpow_neg_line hx m t, mul_comm]
    rw [hpt, integral_const_mul]
  calc (idealNormCount K (m + 1) : ℝ) * ((1 / (2 * Real.pi)) * ‖∫ t : ℝ, _‖)
      ≤ (idealNormCount K (m + 1) : ℝ) *
          ((1 / (2 * Real.pi)) * (((m + 1 : ℕ) : ℝ) ^ (-(1 + δ)) * x ^ (-(1 + δ)) * I0)) := by
        gcongr
    _ = (1 / (2 * Real.pi) * (x ^ (-(1 + δ)) * I0)) *
          ((idealNormCount K (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-(1 + δ))) := by ring

private lemma ofReal_div_cpow_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z : ℂ) :
    ((a * b⁻¹ : ℝ) : ℂ) ^ (-z) = (a : ℂ) ^ (-z) * (b : ℂ) ^ z := by
  have hab : 0 < a * b⁻¹ := mul_pos ha (inv_pos.mpr hb)
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hab.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hb.ne'),
    ← Complex.exp_add, ← Complex.ofReal_log hab.le, ← Complex.ofReal_log ha.le,
    ← Complex.ofReal_log hb.le, Real.log_mul ha.ne' (inv_pos.mpr hb).ne', Real.log_inv]
  push_cast; ring_nf

/-- Term-by-term integral interchange on $\mathrm{Re}(s) = 1 + \delta$ (Eq. (4.3),
`Number_field_extension_of_Ramanujan_id._Bansal.tex:568`): for $0 < \delta < 1$ and $y > 0$,
$$\frac{1}{2\pi i} \int_{(1+\delta)} \frac{\zeta_K(s)\zeta_K(1-s)}{\sin^d(\pi s)} y^s\,ds =
\sum_{m=1}^{\infty} \mathtt{a}_K(m) \lambda_K(m / y).$$ -/
theorem verticalLineIntegral_integrandG_eq_tsum (K : Type*) [Field K] [NumberField K]
    {y δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hy : 0 < y) :
    verticalLineIntegral (1 + δ) (fun s ↦
        dedekindZetaCont K s * dedekindZetaCont K (1 - s) /
          Complex.sin ((Real.pi : ℂ) * s) ^ Module.finrank ℚ K * (y : ℂ) ^ s) =
      ∑' m : ℕ, (idealNormCount K (m + 1) : ℂ) *
        numberFieldLambda K (((m + 1 : ℕ) : ℂ) * ((y⁻¹ : ℝ) : ℂ)) δ := by
  have hc := one_add_delta_ne_int hδ0 hδ1
  have hy_inv : 0 < y⁻¹ := inv_pos.mpr hy
  set s : ℝ → ℂ := fun t ↦ ((1 + δ : ℝ) : ℂ) + (t : ℂ) * I
  set K0 : ℝ → ℂ := fun t ↦
    dedekindZetaCont K (1 - s t) / Complex.sin ((Real.pi : ℂ) * s t) ^ Module.finrank ℚ K
  set f : ℕ → ℝ → ℂ := fun m t ↦
    (idealNormCount K (m + 1) : ℂ) *
      (K0 t * (((m + 1 : ℕ) : ℂ) * ((y⁻¹ : ℝ) : ℂ)) ^ (-s t))
  have hK0_int : Integrable K0 := integrable_lambdaKernel_line K hδ0 hδ1
  have hmeas : ∀ m : ℕ, AEStronglyMeasurable (f m) volume := fun m ↦ by
    have h1 := integrable_lambdaIntegrand K hc
      (y := (((m + 1 : ℕ) : ℂ) * ((y⁻¹ : ℝ) : ℂ))) (by
        rw [show (((m + 1 : ℕ) : ℂ) * ((y⁻¹ : ℝ) : ℂ)) =
          ((((m + 1 : ℕ) : ℝ) * y⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
        positivity)
    exact (h1.const_mul (idealNormCount K (m + 1) : ℂ)).aestronglyMeasurable
  have hlint_fin : (∑' m : ℕ, ∫⁻ t : ℝ, ‖f m t‖ₑ ∂volume) ≠ ⊤ := by
    have hK0_ne : (∫⁻ t : ℝ, ‖K0 t‖ₑ ∂volume) ≠ ⊤ := hK0_int.2.ne
    have hterm_lint (m : ℕ) :
        (∫⁻ t : ℝ, ‖f m t‖ₑ ∂volume) =
          ENNReal.ofReal ((idealNormCount K (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-(1 + δ)) *
            (y⁻¹) ^ (-(1 + δ))) * ∫⁻ t : ℝ, ‖K0 t‖ₑ ∂volume := by
      have hpt : (fun t : ℝ ↦ ‖f m t‖ₑ) = fun t : ℝ ↦
          ENNReal.ofReal ((idealNormCount K (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-(1 + δ)) *
            (y⁻¹) ^ (-(1 + δ))) * ‖K0 t‖ₑ := by
        funext t
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        dsimp only [f]
        rw [norm_mul, norm_mul, Complex.norm_natCast,
          norm_nat_mul_pos_cpow_neg_line hy_inv m t]
        ring
      rw [hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    simp_rw [hterm_lint, ENNReal.tsum_mul_right]
    have hsum_dir : Summable (fun m : ℕ ↦
        (idealNormCount K (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-(1 + δ)) *
          (y⁻¹) ^ (-(1 + δ))) := by
      simpa only [idealDivisorCount_one] using
        (summable_idealDivisorCount_mul_rpow K 1 (σ := 1 + δ) (by linarith)).mul_right _
    have htsum_ne : (∑' m : ℕ,
        ENNReal.ofReal ((idealNormCount K (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-(1 + δ)) *
          (y⁻¹) ^ (-(1 + δ)))) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_dir]
      exact ENNReal.ofReal_ne_top
    exact ENNReal.mul_ne_top htsum_ne hK0_ne
  have hpoint (t : ℝ) :
      dedekindZetaCont K (s t) * dedekindZetaCont K (1 - s t) /
          Complex.sin ((Real.pi : ℂ) * s t) ^ Module.finrank ℚ K * (y : ℂ) ^ (s t) =
        ∑' m : ℕ, f m t := by
    have hre : 1 < (s t).re := by simp [s, hδ0]
    have hζ := (dedekindZetaCont_eq_tsum_idealNormCount K hre).2
    rw [show dedekindZetaCont K (s t) * dedekindZetaCont K (1 - s t) /
        Complex.sin ((Real.pi : ℂ) * s t) ^ Module.finrank ℚ K * (y : ℂ) ^ (s t) =
        dedekindZetaCont K (s t) * (K0 t * (y : ℂ) ^ (s t)) by dsimp only [K0]; ring,
      hζ, ← tsum_mul_right]
    refine tsum_congr fun m ↦ ?_
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hpow : (((m + 1 : ℕ) : ℂ) * ((y⁻¹ : ℝ) : ℂ)) ^ (-s t) =
        (((m + 1 : ℕ) : ℂ) ^ (s t))⁻¹ * (y : ℂ) ^ (s t) := by
      have h1 := ofReal_div_cpow_pos hm_pos hy (s t)
      rw [show ((((m + 1 : ℕ) : ℝ) * y⁻¹ : ℝ) : ℂ) =
          (((m + 1 : ℕ) : ℂ) * ((y⁻¹ : ℝ) : ℂ)) by push_cast; rfl,
        show ((((m + 1 : ℕ) : ℝ) : ℂ)) = ((m + 1 : ℕ) : ℂ) by norm_cast] at h1
      rw [h1, Complex.cpow_neg]
    dsimp only [f]
    rw [hpow, div_eq_mul_inv]; ring
  rw [verticalLineIntegral_def]
  simp_rw [show ∀ t : ℝ, dedekindZetaCont K (((1 + δ : ℝ) : ℂ) + (t : ℂ) * I) *
      dedekindZetaCont K (1 - (((1 + δ : ℝ) : ℂ) + (t : ℂ) * I)) /
        Complex.sin ((Real.pi : ℂ) * (((1 + δ : ℝ) : ℂ) + (t : ℂ) * I)) ^
          Module.finrank ℚ K *
        (y : ℂ) ^ (((1 + δ : ℝ) : ℂ) + (t : ℂ) * I) = ∑' m : ℕ, f m t from hpoint,
    MeasureTheory.integral_tsum hmeas hlint_fin, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  rw [numberFieldLambda_def, verticalLineIntegral_def]
  dsimp only [f, K0, s]
  rw [integral_const_mul]; ring

/-! ### Part 2: Pole at $s = 1$ and Contour Shift from $\mathrm{Re}(s) = 1/2$ to $1 + \delta$ -/

private def invSinDslopeOne (s : ℂ) : ℂ :=
  (dslope (fun w ↦ Complex.sin ((Real.pi : ℂ) * w)) 1 s)⁻¹

private lemma invSinDslopeOne_apply_of_ne {s : ℂ} (hs : s ≠ 1) :
    invSinDslopeOne s = (s - 1) / Complex.sin ((Real.pi : ℂ) * s) := by
  rw [invSinDslopeOne, dslope_of_ne _ hs, slope_def_field,
    show Complex.sin ((Real.pi : ℂ) * 1) = 0 by simp [Complex.sin_pi],
    sub_zero, inv_div]

private lemma invSinDslopeOne_self :
    invSinDslopeOne 1 = (-(Real.pi : ℂ))⁻¹ := by
  rw [invSinDslopeOne, dslope_same]
  have hd : HasDerivAt (fun w : ℂ ↦ Complex.sin ((Real.pi : ℂ) * w))
      (Complex.cos ((Real.pi : ℂ) * 1) * (Real.pi : ℂ)) 1 := by
    simpa [Function.comp_def, mul_one] using
      (Complex.hasDerivAt_sin ((Real.pi : ℂ) * 1)).comp
        (1 : ℂ) ((hasDerivAt_id (1 : ℂ)).const_mul (Real.pi : ℂ))
  rw [hd.deriv, mul_one, Complex.cos_pi]; ring

private lemma differentiableOn_invSinDslopeOne :
    DifferentiableOn ℂ invSinDslopeOne {s : ℂ | (0 : ℝ) < s.re ∧ s.re < 2} := by
  have hsin_ent : DifferentiableOn ℂ (fun w ↦ Complex.sin ((Real.pi : ℂ) * w)) univ :=
    (Complex.differentiable_sin.comp
      ((differentiable_const _).mul differentiable_id)).differentiableOn
  refine (((Complex.differentiableOn_dslope Filter.univ_mem).mpr hsin_ent).mono
    (subset_univ _)).inv fun s hs ↦ ?_
  by_cases hs1 : s = 1
  · subst hs1
    have hval := invSinDslopeOne_self
    rw [invSinDslopeOne] at hval
    have hne : -(Real.pi : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    intro h0; rw [h0, inv_zero] at hval; exact inv_ne_zero hne hval.symm
  · rw [dslope_of_ne _ hs1, slope_def_field,
      show Complex.sin ((Real.pi : ℂ) * 1) = 0 by simp [Complex.sin_pi], sub_zero]
    refine div_ne_zero (fun h0 ↦ ?_) (sub_ne_zero.mpr hs1)
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h0
    have hsk : s = (k : ℂ) :=
      mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (by rw [hk]; ring)
    have hre : s.re = (k : ℝ) := by simp [hsk]
    have hlo : (0 : ℤ) < k := by exact_mod_cast (hre ▸ hs.1)
    have hhi : k < (2 : ℤ) := by exact_mod_cast (hre ▸ hs.2)
    exact hs1 (by rw [hsk]; exact_mod_cast (by omega : k = 1))

private lemma integrandG_pole_one_holo (K : Type*) [Field K] [NumberField K]
    {x : ℂ} (hx : x ≠ 0) :
    ∃ gG : ℂ → ℂ,
      DifferentiableOn ℂ gG {s : ℂ | (0 : ℝ) < s.re ∧ s.re < 2} ∧
      ∀ s : ℂ, (0 : ℝ) < s.re → s.re < 2 → s ≠ 1 →
        gG s / (s - 1) ^ (nrComplexPlaces K + 2) =
          dedekindZetaCont K s * dedekindZetaCont K (1 - s) /
            Complex.sin ((Real.pi : ℂ) * s) ^ Module.finrank ℚ K * x ^ s := by
  let φR : ℂ → ℂ := dslope (fun w ↦ (Complex.Gammaℝ w)⁻¹) 0
  let φC : ℂ → ℂ := dslope (fun w ↦ (Complex.Gammaℂ w)⁻¹) 0
  let ψ : ℂ → ℂ := fun w ↦ w * completedDedekindZeta₀ K w -
    (2 * zetaKernelConst K : ℂ) + (2 * zetaKernelConst K : ℂ) * w / (w - 1)
  let gG : ℂ → ℂ := fun s ↦ dedekindZetaMulSubOne K s *
    ((absDiscr K : ℂ) ^ (-(1 - s) / 2) *
      (-1 : ℂ) ^ (nrRealPlaces K + nrComplexPlaces K - 1) *
      φR (1 - s) ^ nrRealPlaces K * φC (1 - s) ^ nrComplexPlaces K *
      ψ (1 - s) * invSinDslopeOne s ^ Module.finrank ℚ K) * x ^ s
  have hd := finrank_eq_nrRealPlaces_add_two_mul_nrComplexPlaces K
  have hr12 : 1 ≤ nrRealPlaces K + nrComplexPlaces K := by
    have := Module.finrank_pos (R := ℚ) (M := K); omega
  have hD0 : (absDiscr K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (absDiscr_pos K).ne'
  refine ⟨gG, ?_, fun s hs0 _ hs1 ↦ ?_⟩
  · have h1sub : Differentiable ℂ (fun s : ℂ ↦ (1 : ℂ) - s) :=
      (differentiable_const _).sub differentiable_id
    have hD_diff : Differentiable ℂ (fun s : ℂ ↦ (absDiscr K : ℂ) ^ (-(1 - s) / 2)) := by
      rw [show (fun s : ℂ ↦ (absDiscr K : ℂ) ^ (-(1 - s) / 2)) =
          fun s : ℂ ↦ Complex.exp (Complex.log (absDiscr K : ℂ) * (-(1 - s) / 2)) from
        funext fun s ↦ Complex.cpow_def_of_ne_zero hD0 _]
      exact ((differentiable_const _).mul (h1sub.neg.div_const 2)).cexp
    have hφR : Differentiable ℂ φR := differentiableOn_univ.mp
      ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
        Complex.differentiable_Gammaℝ_inv.differentiableOn)
    have hφC : Differentiable ℂ φC := differentiableOn_univ.mp
      ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
        Complex.differentiable_Gammaℂ_inv.differentiableOn)
    have hψ : DifferentiableOn ℂ (fun s ↦ ψ (1 - s)) {s : ℂ | (0 : ℝ) < s.re ∧ s.re < 2} := by
      refine ((h1sub.mul
        (NumberField.Hecke.differentiable_completedDedekindZeta₀.comp h1sub)).sub
        (differentiable_const _)).differentiableOn.add
        (((differentiable_const _).mul h1sub).differentiableOn.div
          (h1sub.sub (differentiable_const _)).differentiableOn fun s hs h0 ↦ ?_)
      have := congrArg Complex.re h0; simp at this; linarith [hs.1]
    have hζ1 : DifferentiableOn ℂ (dedekindZetaMulSubOne K)
        {s : ℂ | (0 : ℝ) < s.re ∧ s.re < 2} :=
      NumberField.Hecke.differentiableOn_dedekindZetaMulSubOne.mono fun s hs ↦ hs.1
    have hsin_d : DifferentiableOn ℂ (fun s ↦ invSinDslopeOne s ^ Module.finrank ℚ K)
        {s : ℂ | (0 : ℝ) < s.re ∧ s.re < 2} :=
      differentiableOn_invSinDslopeOne.pow (Module.finrank ℚ K)
    have hx_diff : Differentiable ℂ (fun s : ℂ ↦ x ^ s) := by
      rw [show (fun s : ℂ ↦ x ^ s) = fun s ↦ Complex.exp (Complex.log x * s) from
        funext fun s ↦ Complex.cpow_def_of_ne_zero hx s]
      exact ((differentiable_const _).mul differentiable_id).cexp
    exact (hζ1.mul ((((((hD_diff.differentiableOn.mul (differentiableOn_const _)).mul
      ((hφR.comp h1sub).pow _).differentiableOn).mul
      ((hφC.comp h1sub).pow _).differentiableOn).mul hψ).mul hsin_d))).mul
      hx_diff.differentiableOn
  · have hs_ne0 : s ≠ 0 := fun h ↦ hs0.ne' (by simp [h])
    have hw0 : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs1.symm
    have hw1 : (1 : ℂ) - s ≠ 1 := fun h ↦ hs_ne0 (by linear_combination -h)
    have hφR_eq : (Complex.Gammaℝ (1 - s))⁻¹ = (1 - s) * φR (1 - s) := by
      dsimp [φR]; rw [dslope_of_ne _ hw0, slope_def_field, sub_zero,
        show (Complex.Gammaℝ 0)⁻¹ = 0 by
          rw [Complex.Gammaℝ_def, zero_div, Complex.Gamma_zero, mul_zero, inv_zero],
        sub_zero, mul_div_cancel₀ _ hw0]
    have hφC_eq : (Complex.Gammaℂ (1 - s))⁻¹ = (1 - s) * φC (1 - s) := by
      dsimp [φC]; rw [dslope_of_ne _ hw0, slope_def_field, sub_zero,
        show (Complex.Gammaℂ 0)⁻¹ = 0 by
          rw [Complex.Gammaℂ_def, Complex.Gamma_zero, mul_zero, inv_zero],
        sub_zero, mul_div_cancel₀ _ hw0]
    have hψ_eq : (1 - s) * completedDedekindZeta K (1 - s) = ψ (1 - s) := by
      dsimp [ψ]; rw [completedDedekindZeta_eq_add_poles]
      field_simp [hw0, sub_ne_zero.mpr hw1]
    have hζ_eq : dedekindZetaCont K (1 - s) =
        (absDiscr K : ℂ) ^ (-(1 - s) / 2) * (1 - s) ^ (nrRealPlaces K + nrComplexPlaces K - 1) *
          φR (1 - s) ^ nrRealPlaces K * φC (1 - s) ^ nrComplexPlaces K * ψ (1 - s) := by
      rw [dedekindZetaCont_def, ← absDiscr_def, hφR_eq, hφC_eq, mul_pow, mul_pow]
      have hp : (1 - s) ^ nrRealPlaces K * (1 - s) ^ nrComplexPlaces K =
          (1 - s) ^ (nrRealPlaces K + nrComplexPlaces K - 1) * (1 - s) := by
        rw [← pow_add, ← pow_succ, Nat.sub_add_cancel hr12]
      calc (absDiscr K : ℂ) ^ (-(1 - s) / 2) *
            ((1 - s) ^ nrRealPlaces K * φR (1 - s) ^ nrRealPlaces K) *
            ((1 - s) ^ nrComplexPlaces K * φC (1 - s) ^ nrComplexPlaces K) *
            completedDedekindZeta K (1 - s)
          = (absDiscr K : ℂ) ^ (-(1 - s) / 2) *
              ((1 - s) ^ nrRealPlaces K * (1 - s) ^ nrComplexPlaces K) *
              φR (1 - s) ^ nrRealPlaces K * φC (1 - s) ^ nrComplexPlaces K *
              completedDedekindZeta K (1 - s) := by ring
        _ = (absDiscr K : ℂ) ^ (-(1 - s) / 2) *
              (1 - s) ^ (nrRealPlaces K + nrComplexPlaces K - 1) *
              φR (1 - s) ^ nrRealPlaces K * φC (1 - s) ^ nrComplexPlaces K *
              ((1 - s) * completedDedekindZeta K (1 - s)) := by rw [hp]; ring
        _ = _ := by rw [hψ_eq]
    have hd_split : Module.finrank ℚ K =
        (nrRealPlaces K + nrComplexPlaces K - 1) + (nrComplexPlaces K + 1) := by omega
    dsimp only [gG]
    rw [NumberField.Hecke.dedekindZetaMulSubOne_eq_mul (K := K) hs_ne0 hs1,
      hζ_eq, invSinDslopeOne_apply_of_ne hs1, div_pow,
      show (1 - s) ^ (nrRealPlaces K + nrComplexPlaces K - 1) =
        (-1 : ℂ) ^ (nrRealPlaces K + nrComplexPlaces K - 1) *
          (s - 1) ^ (nrRealPlaces K + nrComplexPlaces K - 1) by
        rw [← mul_pow]; congr 1; ring,
      show (s - 1) ^ Module.finrank ℚ K =
        (s - 1) ^ (nrRealPlaces K + nrComplexPlaces K - 1) *
          (s - 1) ^ (nrComplexPlaces K + 1) by
        rw [← pow_add, hd_split],
      pow_succ (s - 1) (nrComplexPlaces K + 1)]
    have hsub0 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    field_simp [hsub0, pow_ne_zero (nrComplexPlaces K + 1) hsub0]

/-- Explicit `iteratedDeriv` representation of the residue $\mathcal{R}_1^{(r_2 + 2)}(x)$ at
$s = 1$ appearing in Theorem 2.1. -/
theorem residueTermG_eq_iteratedDeriv (K : Type*) [Field K] [NumberField K]
    {x : ℂ} (hx : x ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 1 ∧
      (∀ᶠ s in 𝓝[≠] (1 : ℂ), g s = (s - 1) ^ (nrComplexPlaces K + 2) *
        (dedekindZetaCont K s * dedekindZetaCont K (1 - s) /
          Complex.sin ((Real.pi : ℂ) * s) ^ Module.finrank ℚ K * x ^ s)) ∧
      residueTermG K x =
        ((nrComplexPlaces K + 1).factorial : ℂ)⁻¹ *
          iteratedDeriv (nrComplexPlaces K + 1) g 1 := by
  obtain ⟨gG, hdiff, heq⟩ := integrandG_pole_one_holo K hx
  have hopen := isOpen_re_strip 0 2
  have h1mem : (1 : ℂ) ∈ {s : ℂ | (0 : ℝ) < s.re ∧ s.re < 2} := by simp
  have han : AnalyticAt ℂ gG 1 := (hdiff.analyticOnNhd hopen) 1 h1mem
  have hcongr : (fun s ↦ dedekindZetaCont K s * dedekindZetaCont K (1 - s) /
        Complex.sin ((Real.pi : ℂ) * s) ^ Module.finrank ℚ K * x ^ s) =ᶠ[𝓝[≠] (1 : ℂ)]
      fun s ↦ gG s / (s - 1) ^ (nrComplexPlaces K + 1 + 1) := by
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds h1mem), self_mem_nhdsWithin] with
      s hs hne
    exact (heq s hs.1 hs.2 hne).symm
  refine ⟨gG, han, ?_, ?_⟩
  · filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds h1mem), self_mem_nhdsWithin] with
      s hs hne
    rw [← heq s hs.1 hs.2 hne, mul_div_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hne))]
  · rw [residueTermG_def, TauCeti.Contour.residue_congr_nhdsNE hcongr,
      TauCeti.Contour.residue_div_sub_pow_of_analyticAt han (nrComplexPlaces K + 1), div_eq_inv_mul]

/-- Contour shift of the $G_K$-integrand from $\mathrm{Re}(s) = 1/2$ to
$\mathrm{Re}(s) = 1 + \delta$ across the pole of order $r_2 + 2$ at $s = 1$, together with
vertical integrability on $\mathrm{Re}(s) = 1/2$ (Eq. (4.2) and Eq. (4.3),
`Number_field_extension_of_Ramanujan_id._Bansal.tex:554–570`). -/
theorem verticalLineIntegral_integrandG_half_eq (K : Type*) [Field K] [NumberField K]
    {y δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hy : 0 < y) :
    Integrable (fun t : ℝ ↦
        dedekindZetaCont K ((1 / 2 : ℂ) + (t : ℂ) * I) *
          dedekindZetaCont K (1 - ((1 / 2 : ℂ) + (t : ℂ) * I)) /
          Complex.sin ((Real.pi : ℂ) * ((1 / 2 : ℂ) + (t : ℂ) * I)) ^ Module.finrank ℚ K *
          (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) ∧
      verticalLineIntegral (1 / 2) (fun s ↦
          dedekindZetaCont K s * dedekindZetaCont K (1 - s) /
            Complex.sin ((Real.pi : ℂ) * s) ^ Module.finrank ℚ K * (y : ℂ) ^ s) =
        (∑' m : ℕ, (idealNormCount K (m + 1) : ℂ) *
            numberFieldLambda K (((m + 1 : ℕ) : ℂ) * ((y⁻¹ : ℝ) : ℂ)) δ) -
          residueTermG K (y : ℂ) := by
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  obtain ⟨gG, hdiff, heq⟩ := integrandG_pole_one_holo K hy0
  set ε : ℝ := min (1 / 4) ((1 - δ) / 2)
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 4 := min_le_left _ _
  have hε2 : ε ≤ (1 - δ) / 2 := min_le_right _ _
  have hdiff_sub : DifferentiableOn ℂ gG
      {s : ℂ | (1 / 2 : ℝ) - ε < s.re ∧ s.re < (1 + δ) + ε} :=
    hdiff.mono fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨B, T₀, hB, hT₀, hdec⟩ := exists_norm_integrandG_le_strip K (1 / 2) (1 + δ) hy
  have hsh := vertical_contour_shift_pole (a := 1 / 2) (b := 1 + δ) (ε := ε) (s₀ := 1)
    (m := nrComplexPlaces K + 2) (by omega) hε (by norm_num) (by simp; linarith) hdiff_sub
    ⟨B, T₀, hB, by simpa using hT₀, fun σ t hσ ht ↦ by
      have hne : ((σ : ℂ) + (t : ℂ) * I) ≠ 1 := fun h ↦ by
        have him : t = 0 := by simpa using congrArg Complex.im h
        subst him; simp at ht; linarith
      rw [heq _ (by simp; linarith [hσ.1]) (by simp; linarith [hσ.2]) hne]
      exact hdec σ t hσ ht⟩
  have hline (c : ℝ) (hlo : 0 < c) (hhi : c < 2) (hne : c ≠ 1) :
      (fun t : ℝ ↦ gG ((c : ℂ) + (t : ℂ) * I) /
          (((c : ℂ) + (t : ℂ) * I) - 1) ^ (nrComplexPlaces K + 2)) =
        fun t : ℝ ↦
          dedekindZetaCont K ((c : ℂ) + (t : ℂ) * I) *
            dedekindZetaCont K (1 - ((c : ℂ) + (t : ℂ) * I)) /
            Complex.sin ((Real.pi : ℂ) * ((c : ℂ) + (t : ℂ) * I)) ^ Module.finrank ℚ K *
            (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) := by
    funext t
    exact heq _ (by simpa using hlo) (by simpa using hhi)
      (fun h ↦ hne (by simpa using congrArg Complex.re h))
  have hopen := isOpen_re_strip 0 2
  have h1mem : (1 : ℂ) ∈ {s : ℂ | (0 : ℝ) < s.re ∧ s.re < 2} := by simp
  have hres_eq : TauCeti.Contour.residue
      (fun s ↦ gG s / (s - 1) ^ (nrComplexPlaces K + 2)) 1 = residueTermG K (y : ℂ) := by
    rw [residueTermG_def]
    refine TauCeti.Contour.residue_congr_nhdsNE ?_
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds h1mem), self_mem_nhdsWithin] with
      s hs hne
    exact heq s hs.1 hs.2 hne
  refine ⟨?_, ?_⟩
  · have hint_half := hsh.2.1
    rw [hline (1 / 2) (by norm_num) (by norm_num) (by norm_num)] at hint_half
    simpa only [show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by push_cast; rfl] using hint_half
  · have hv := hsh.2.2
    rw [hres_eq, verticalLineIntegral_def, verticalLineIntegral_def,
      hline (1 + δ) (by linarith) (by linarith) (by linarith),
      hline (1 / 2) (by norm_num) (by norm_num) (by norm_num)] at hv
    have hv' :
        verticalLineIntegral (1 + δ) (fun s ↦
            dedekindZetaCont K s * dedekindZetaCont K (1 - s) /
              Complex.sin ((Real.pi : ℂ) * s) ^ Module.finrank ℚ K * (y : ℂ) ^ s) =
          residueTermG K (y : ℂ) +
            verticalLineIntegral (1 / 2) (fun s ↦
              dedekindZetaCont K s * dedekindZetaCont K (1 - s) /
                Complex.sin ((Real.pi : ℂ) * s) ^ Module.finrank ℚ K * (y : ℂ) ^ s) := by
      simpa only [verticalLineIntegral_def] using hv
    rw [verticalLineIntegral_integrandG_eq_tsum K hδ0 hδ1 hy] at hv'
    linear_combination -hv'

/-! ### Part 3: Critical-Line Algebra and Theorem 2.1 -/

private def ramF (K : Type*) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  entireXi K s * (s * (1 - s)) ^ (nrRealPlaces K + nrComplexPlaces K) / (s * (1 - s)) ^ 2 *
    (Complex.Gamma ((s - 1) / 2) * Complex.Gamma (-s / 2)) ^ nrRealPlaces K *
    (Complex.Gamma (s - 1) * Complex.Gamma (-s)) ^ nrComplexPlaces K

private lemma ramF_even (K : Type*) [Field K] [NumberField K] (t : ℝ) :
    ramF K (1 / 2 - (t : ℂ) * I) = ramF K (1 / 2 + (t : ℂ) * I) := by
  set s : ℂ := 1 / 2 + (t : ℂ) * I
  have h1s : 1 / 2 - (t : ℂ) * I = 1 - s := by dsimp [s]; ring
  rw [h1s, ramF, ramF, entireXi_one_sub]
  rw [show (1 - s) * (1 - (1 - s)) = s * (1 - s) by ring,
    show ((1 - s) - 1) / 2 = -s / 2 by ring,
    show -(1 - s) / 2 = (s - 1) / 2 by ring,
    show (1 - s) - 1 = -s by ring,
    show -(1 - s) = s - 1 by ring,
    mul_comm (Complex.Gamma (-s / 2)), mul_comm (Complex.Gamma (-s))]

private lemma mul_conj_eq_norm_sq (z : ℂ) :
    z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma ramF_eval_half (K : Type*) [Field K] [NumberField K] (t : ℝ) :
    ramF K ((1 / 2 : ℂ) + ((t / 2 : ℝ) : ℂ) * I) *
        generalizedRiemannXi K ((t / 2 : ℝ) : ℂ) =
      (((2 : ℝ) ^ (4 - 2 * (nrRealPlaces K : ℤ) - 2 * (nrComplexPlaces K : ℤ)) *
        (‖generalizedRiemannXi K ((t / 2 : ℝ) : ℂ) *
            Complex.Gamma ((-1 + (t : ℂ) * I) / 4) ^ nrRealPlaces K *
            Complex.Gamma ((-1 + (t : ℂ) * I) / 2) ^ nrComplexPlaces K‖ ^ 2 /
          (1 + t ^ 2) ^ (2 - (nrRealPlaces K : ℤ) - (nrComplexPlaces K : ℤ))) : ℝ) : ℂ) := by
  set s : ℂ := (1 / 2 : ℂ) + ((t / 2 : ℝ) : ℂ) * I
  set r₁ := nrRealPlaces K
  set r₂ := nrComplexPlaces K
  have hs1s : s * (1 - s) = (((1 + t ^ 2) / 4 : ℝ) : ℂ) := by
    dsimp only [s]; push_cast
    calc ((1 / 2 : ℂ) + (t : ℂ) / 2 * I) * (1 - ((1 / 2 : ℂ) + (t : ℂ) / 2 * I))
        = (1 / 4 : ℂ) - ((t : ℂ) ^ 2 / 4) * (I * I) := by ring
      _ = ((1 + (t : ℂ) ^ 2) / 4) := by rw [Complex.I_mul_I]; ring
  have hrat_real : (((1 + t ^ 2) / 4 : ℝ) ^ (r₁ + r₂) / ((1 + t ^ 2) / 4 : ℝ) ^ 2) =
      (2 : ℝ) ^ (4 - 2 * (r₁ : ℤ) - 2 * (r₂ : ℤ)) /
        (1 + t ^ 2) ^ (2 - (r₁ : ℤ) - (r₂ : ℤ)) := by
    have ht1 : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
    have h4 : (4 : ℝ) ≠ 0 := by norm_num
    rw [div_pow, div_pow, div_div_div_comm, div_eq_mul_inv, inv_div,
      show (4 : ℝ) ^ 2 / (4 : ℝ) ^ (r₁ + r₂) = (2 : ℝ) ^ (4 - 2 * (r₁ : ℤ) - 2 * (r₂ : ℤ)) by
        rw [← zpow_natCast (4 : ℝ) 2, ← zpow_natCast (4 : ℝ) (r₁ + r₂), ← zpow_sub₀ h4,
          show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_mul]
        congr 1; push_cast; ring,
      show (1 + t ^ 2) ^ (r₁ + r₂) / (1 + t ^ 2) ^ 2 =
          ((1 + t ^ 2) ^ (2 - (r₁ : ℤ) - (r₂ : ℤ)))⁻¹ by
        rw [← zpow_natCast (1 + t ^ 2) (r₁ + r₂), ← zpow_natCast (1 + t ^ 2) 2,
          ← zpow_sub₀ ht1, ← zpow_neg]
        congr 1; push_cast; ring,
      div_eq_mul_inv, mul_comm]
  have hxi_sq : entireXi K s * generalizedRiemannXi K ((t / 2 : ℝ) : ℂ) =
      ((‖generalizedRiemannXi K ((t / 2 : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    rw [← generalizedRiemannXi_def]
    have him : (generalizedRiemannXi K ((t / 2 : ℝ) : ℂ)).im = 0 :=
      generalizedRiemannXi_im_eq_zero K (t / 2)
    have hre : generalizedRiemannXi K ((t / 2 : ℝ) : ℂ) =
        ((generalizedRiemannXi K ((t / 2 : ℝ) : ℂ)).re : ℂ) :=
      Complex.ext rfl (by simpa using him)
    conv_lhs => rw [hre]
    rw [← Complex.ofReal_mul, ← sq]
    congr 1
    conv_rhs => rw [hre]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hG1 : Complex.Gamma ((s - 1) / 2) * Complex.Gamma (-s / 2) =
      ((‖Complex.Gamma ((-1 + (t : ℂ) * I) / 4)‖ ^ 2 : ℝ) : ℂ) := by
    have ha : (s - 1) / 2 = (-1 + (t : ℂ) * I) / 4 := by dsimp [s]; push_cast; ring
    have hb : -s / 2 = starRingEnd ℂ ((-1 + (t : ℂ) * I) / 4) := by
      dsimp [s]
      simp [map_div₀, map_add, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [ha, hb, Complex.Gamma_conj, mul_conj_eq_norm_sq]
  have hG2 : Complex.Gamma (s - 1) * Complex.Gamma (-s) =
      ((‖Complex.Gamma ((-1 + (t : ℂ) * I) / 2)‖ ^ 2 : ℝ) : ℂ) := by
    have ha : s - 1 = (-1 + (t : ℂ) * I) / 2 := by dsimp [s]; push_cast; ring
    have hb : -s = starRingEnd ℂ ((-1 + (t : ℂ) * I) / 2) := by
      dsimp [s]
      simp [map_div₀, map_add, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [ha, hb, Complex.Gamma_conj, mul_conj_eq_norm_sq]
  have hrat_c : (s * (1 - s)) ^ (r₁ + r₂) / (s * (1 - s)) ^ 2 =
      (((2 : ℝ) ^ (4 - 2 * (r₁ : ℤ) - 2 * (r₂ : ℤ)) /
        (1 + t ^ 2) ^ (2 - (r₁ : ℤ) - (r₂ : ℤ)) : ℝ) : ℂ) := by
    rw [hs1s, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_div, hrat_real]
  calc ramF K s * generalizedRiemannXi K ((t / 2 : ℝ) : ℂ)
      = (entireXi K s * generalizedRiemannXi K ((t / 2 : ℝ) : ℂ)) *
          ((s * (1 - s)) ^ (r₁ + r₂) / (s * (1 - s)) ^ 2) *
          (Complex.Gamma ((s - 1) / 2) * Complex.Gamma (-s / 2)) ^ r₁ *
          (Complex.Gamma (s - 1) * Complex.Gamma (-s)) ^ r₂ := by dsimp [ramF]; ring
    _ = ((‖generalizedRiemannXi K ((t / 2 : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ) *
          (((2 : ℝ) ^ (4 - 2 * (r₁ : ℤ) - 2 * (r₂ : ℤ)) /
            (1 + t ^ 2) ^ (2 - (r₁ : ℤ) - (r₂ : ℤ)) : ℝ) : ℂ) *
          ((‖Complex.Gamma ((-1 + (t : ℂ) * I) / 4)‖ ^ 2 : ℝ) : ℂ) ^ r₁ *
          ((‖Complex.Gamma ((-1 + (t : ℂ) * I) / 2)‖ ^ 2 : ℝ) : ℂ) ^ r₂ := by
        rw [hxi_sq, hrat_c, hG1, hG2]
    _ = _ := by
        norm_cast
        rw [norm_mul, norm_mul, norm_pow, norm_pow, mul_pow, mul_pow,
          ← pow_mul, mul_comm 2 r₁, pow_mul, ← pow_mul, mul_comm 2 r₂, pow_mul]
        ring

private lemma ramF_mul_entireXi_criticalLine (K : Type*) [Field K] [NumberField K] (u : ℝ) :
    ramF K ((1 / 2 : ℂ) + (u : ℂ) * I) * entireXi K ((1 / 2 : ℂ) + (u : ℂ) * I) =
      ((Real.sqrt (absDiscr K) *
          Real.pi ^ (3 * (nrRealPlaces K : ℝ) / 2 + (nrComplexPlaces K : ℝ)) *
          (2 : ℝ) ^ (3 * (nrRealPlaces K : ℤ) - (nrComplexPlaces K : ℤ) - 2) : ℝ) : ℂ) *
        (dedekindZetaCont K ((1 / 2 : ℂ) + (u : ℂ) * I) *
          dedekindZetaCont K (1 - ((1 / 2 : ℂ) + (u : ℂ) * I)) /
          Complex.sin ((Real.pi : ℂ) * ((1 / 2 : ℂ) + (u : ℂ) * I)) ^ Module.finrank ℚ K) := by
  set s : ℂ := (1 / 2 : ℂ) + (u : ℂ) * I
  set r₁ := nrRealPlaces K
  set r₂ := nrComplexPlaces K
  set d := Module.finrank ℚ K
  have hd : d = r₁ + 2 * r₂ := finrank_eq_nrRealPlaces_add_two_mul_nrComplexPlaces K
  have hD := absDiscr_pos K
  have hpi := Real.pi_pos
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi.ne'
  have hs_ne_int : ∀ k : ℤ, s ≠ (k : ℂ) := fun k h ↦ by
    have hre : (1 / 2 : ℝ) = (k : ℝ) := by simpa [s] using congrArg Complex.re h
    have h2k : (1 : ℤ) = 2 * k := by exact_mod_cast (by linarith : (1 : ℝ) = 2 * (k : ℝ))
    omega
  have hs_ne_nat : ∀ n : ℕ, s ≠ (n : ℂ) := fun n ↦ by simpa using hs_ne_int n
  have hs_ne_neg : ∀ n : ℕ, s ≠ -(n : ℂ) := fun n ↦ by simpa using hs_ne_int (-(n : ℤ))
  have hs0 : s ≠ 0 := by simpa using hs_ne_int 0
  have hs1 : s ≠ 1 := by simpa using hs_ne_int 1
  have h1s0 : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hs1s : s * (1 - s) ≠ 0 := mul_ne_zero hs0 h1s0
  have hsin_s : Complex.sin ((Real.pi : ℂ) * s) ≠ 0 := fun h0 ↦ by
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h0
    exact hs_ne_int k (mul_left_cancel₀ hpi0 (by rw [hk]; ring))
  have hsin_half : Complex.sin ((Real.pi : ℂ) * (s / 2)) ≠ 0 := fun h0 ↦ by
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h0
    have hsk : s = (2 * k : ℤ) := by
      have h1 : s / 2 = (k : ℂ) := mul_left_cancel₀ hpi0 (by rw [hk]; ring)
      push_cast; linear_combination 2 * h1
    exact hs_ne_int (2 * k) hsk
  -- Step 1: Gamma functional equation shifts
  have hG_r1 : Complex.Gamma ((s - 1) / 2) * Complex.Gamma (-s / 2) =
      4 / (s * (1 - s)) * (Complex.Gamma ((s + 1) / 2) * Complex.Gamma (1 - s / 2)) := by
    have h1 := Complex.Gamma_add_one ((s - 1) / 2) (div_ne_zero (sub_ne_zero.mpr hs1) two_ne_zero)
    have h2 := Complex.Gamma_add_one (-s / 2) (div_ne_zero (neg_ne_zero.mpr hs0) two_ne_zero)
    rw [show (s - 1) / 2 + 1 = (s + 1) / 2 by ring] at h1
    rw [show -s / 2 + 1 = 1 - s / 2 by ring] at h2
    rw [h1, h2]; field_simp [hs0, h1s0, sub_ne_zero.mpr hs1]; ring
  have hG_r2 : Complex.Gamma (s - 1) * Complex.Gamma (-s) =
      1 / (s * (1 - s)) * (Complex.Gamma s * Complex.Gamma (1 - s)) := by
    have h1 := Complex.Gamma_add_one (s - 1) (sub_ne_zero.mpr hs1)
    have h2 := Complex.Gamma_add_one (-s) (neg_ne_zero.mpr hs0)
    rw [show s - 1 + 1 = s by ring] at h1
    rw [show -s + 1 = 1 - s by ring] at h2
    rw [h1, h2]; field_simp [hs0, h1s0, sub_ne_zero.mpr hs1]; ring
  -- Step 2: Reduce ramF * entireXi to omega^2 * shifted Gamma products
  have hstep1 : ramF K s * entireXi K s =
      (4 : ℂ) ^ r₁ * (1 / 4 : ℂ) * completedDedekindZetaOmega K s ^ 2 *
        (Complex.Gamma ((s + 1) / 2) * Complex.Gamma (1 - s / 2)) ^ r₁ *
        (Complex.Gamma s * Complex.Gamma (1 - s)) ^ r₂ := by
    dsimp only [ramF]
    rw [hG_r1, hG_r2, mul_pow (4 / (s * (1 - s))), mul_pow (1 / (s * (1 - s))),
      div_pow, div_pow, one_pow, entireXi_eq_mul_omega K hs_ne_neg hs1, pow_add]
    have hp1 : (s * (1 - s)) ^ r₁ ≠ 0 := pow_ne_zero _ hs1s
    have hp2 : (s * (1 - s)) ^ r₂ ≠ 0 := pow_ne_zero _ hs1s
    field_simp [hs1s, hp1, hp2]; ring
  -- Step 3: Combine the exponential s-factors from Omega^2 and asymmetric functional equation
  set A : ℝ := absDiscr K / ((4 : ℝ) ^ r₂ * Real.pi ^ d)
  set B : ℝ := (2 * Real.pi) ^ d / absDiscr K
  have hA : 0 < A := by positivity
  have hB : 0 < B := by positivity
  have hAB_eq : A * B = (2 : ℝ) ^ r₁ := by
    dsimp only [A, B]
    rw [hd, mul_pow, pow_add (2 : ℝ), pow_mul (2 : ℝ), show (2 : ℝ) ^ 2 = 4 by norm_num]
    have h4ne : (4 : ℝ) ^ r₂ ≠ 0 := by positivity
    have hpine : Real.pi ^ (r₁ + 2 * r₂) ≠ 0 := by positivity
    field_simp [hD.ne', h4ne, hpine]
  have hcpow_comb : ((A : ℂ) ^ (s / 2)) ^ 2 * (B : ℂ) ^ s = ((2 : ℂ) ^ s) ^ r₁ := by
    have hsq : ((A : ℂ) ^ (s / 2)) ^ 2 = (A : ℂ) ^ s := by
      rw [pow_two, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hA.ne'),
        show s / 2 + s / 2 = s by ring]
    rw [hsq, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hA.ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hB.ne'),
      ← Complex.exp_add, ← add_mul, ← Complex.ofReal_log hA.le, ← Complex.ofReal_log hB.le,
      ← Complex.ofReal_add, ← Real.log_mul hA.ne' hB.ne', hAB_eq, Real.log_pow,
      Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc, Complex.exp_nat_mul,
      Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2),
      show ((2 : ℝ) : ℂ) = 2 by norm_num,
      ← Complex.cpow_def_of_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0)]
  -- Step 4: Per-place Gamma simplifications via Euler reflection and Legendre duplication
  have hreal_place :
      Complex.Gamma (s / 2) ^ 2 * (Complex.Gamma ((s + 1) / 2) * Complex.Gamma (1 - s / 2)) *
          Complex.Gamma (1 - s) * Complex.sin ((Real.pi : ℂ) * s / 2) * (2 : ℂ) ^ s =
        2 * (Real.pi : ℂ) ^ 2 * (Real.sqrt Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * s) := by
    have href1 := Complex.Gamma_mul_Gamma_one_sub (s / 2)
    have href2 := Complex.Gamma_mul_Gamma_one_sub s
    have hdup := Complex.Gamma_mul_Gamma_add_half (s / 2)
    rw [show s / 2 + 1 / 2 = (s + 1) / 2 by ring, show 2 * (s / 2) = s by ring] at hdup
    have h2pow : (2 : ℂ) ^ (1 - s) * (2 : ℂ) ^ s = 2 := by
      rw [← Complex.cpow_add _ _ two_ne_zero, show 1 - s + s = 1 by ring, Complex.cpow_one]
    calc Complex.Gamma (s / 2) ^ 2 * (Complex.Gamma ((s + 1) / 2) * Complex.Gamma (1 - s / 2)) *
            Complex.Gamma (1 - s) * Complex.sin ((Real.pi : ℂ) * s / 2) * (2 : ℂ) ^ s
        = (Complex.Gamma (s / 2) * Complex.Gamma (1 - s / 2)) *
            Complex.sin ((Real.pi : ℂ) * (s / 2)) *
            ((Complex.Gamma (s / 2) * Complex.Gamma ((s + 1) / 2)) * (2 : ℂ) ^ s) *
            Complex.Gamma (1 - s) := by
          rw [show (Real.pi : ℂ) * (s / 2) = (Real.pi : ℂ) * s / 2 by ring]; ring
      _ = ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * (s / 2))) *
            Complex.sin ((Real.pi : ℂ) * (s / 2)) *
            ((Complex.Gamma s * (2 : ℂ) ^ (1 - s) * (Real.sqrt Real.pi : ℂ)) * (2 : ℂ) ^ s) *
            Complex.Gamma (1 - s) := by rw [href1, hdup]
      _ = (Real.pi : ℂ) * (Complex.Gamma s * Complex.Gamma (1 - s)) *
            ((2 : ℂ) ^ (1 - s) * (2 : ℂ) ^ s) * (Real.sqrt Real.pi : ℂ) := by
          rw [div_mul_cancel₀ _ hsin_half]; ring
      _ = _ := by rw [href2, h2pow]; ring
  have hcmplx_place :
      Complex.Gamma s ^ 2 * (Complex.Gamma s * Complex.Gamma (1 - s)) *
          (Complex.Gamma (1 - s) ^ 2) * Complex.sin ((Real.pi : ℂ) * s) =
        (Real.pi : ℂ) ^ 3 / Complex.sin ((Real.pi : ℂ) * s) ^ 2 := by
    have href := Complex.Gamma_mul_Gamma_one_sub s
    calc Complex.Gamma s ^ 2 * (Complex.Gamma s * Complex.Gamma (1 - s)) *
            (Complex.Gamma (1 - s) ^ 2) * Complex.sin ((Real.pi : ℂ) * s)
        = (Complex.Gamma s * Complex.Gamma (1 - s)) ^ 3 * Complex.sin ((Real.pi : ℂ) * s) := by
          ring
      _ = ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * s)) ^ 3 *
            Complex.sin ((Real.pi : ℂ) * s) := by rw [href]
      _ = _ := by rw [div_pow]; field_simp [hsin_s]
  -- Step 5: Assemble the full identity
  have hpi_rpow :
      ((Real.pi ^ (3 * (r₁ : ℝ) / 2 + (r₂ : ℝ)) : ℝ) : ℂ) =
        ((Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ)) ^ r₁ * (Real.pi : ℂ) ^ r₂ := by
    have hreal : Real.pi ^ (3 * (r₁ : ℝ) / 2 + (r₂ : ℝ)) =
        (Real.pi * Real.sqrt Real.pi) ^ r₁ * Real.pi ^ r₂ := by
      rw [Real.rpow_add hpi, Real.rpow_natCast,
        show 3 * (r₁ : ℝ) / 2 = (3 / 2 : ℝ) * (r₁ : ℝ) by ring,
        Real.rpow_mul hpi.le, Real.rpow_natCast]
      congr 2
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hpi, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    simpa only [Complex.ofReal_mul, Complex.ofReal_pow] using congrArg ((↑) : ℝ → ℂ) hreal
  have h2_zpow :
      (((2 : ℝ) ^ (3 * (r₁ : ℤ) - (r₂ : ℤ) - 2) : ℝ) : ℂ) =
        (4 : ℂ) ^ r₁ * (1 / 4 : ℂ) * (2 : ℂ) ^ r₁ / (2 : ℂ) ^ r₂ := by
    have hreal : (2 : ℝ) ^ (3 * (r₁ : ℤ) - (r₂ : ℤ) - 2) =
        (4 : ℝ) ^ r₁ * (1 / 4 : ℝ) * (2 : ℝ) ^ r₁ / (2 : ℝ) ^ r₂ := by
      have h2ne : (2 : ℝ) ≠ 0 := two_ne_zero
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_mul, one_div,
        ← zpow_natCast (2 : ℝ) (2 * r₁), ← zpow_natCast (2 : ℝ) 2, ← zpow_natCast (2 : ℝ) r₁,
        ← zpow_natCast (2 : ℝ) r₂, ← zpow_neg, ← zpow_add₀ h2ne, ← zpow_add₀ h2ne,
        ← zpow_sub₀ h2ne]
      congr 1; push_cast; ring
    simpa only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat,
      Complex.ofReal_one] using congrArg ((↑) : ℝ → ℂ) hreal
  rw [hstep1, completedDedekindZetaOmega_def]
  have hcollect :
      (4 : ℂ) ^ r₁ * (1 / 4 : ℂ) *
          (((A : ℂ) ^ (s / 2) * Complex.Gamma (s / 2) ^ r₁ * Complex.Gamma s ^ r₂) ^ 2 *
            (((Real.sqrt (absDiscr K) / ((2 : ℝ) ^ r₂ * Real.pi ^ d) : ℝ) : ℂ) *
              (B : ℂ) ^ s * Complex.Gamma (1 - s) ^ d *
              Complex.sin ((Real.pi : ℂ) * s / 2) ^ r₁ * Complex.sin ((Real.pi : ℂ) * s) ^ r₂ *
              dedekindZetaCont K (1 - s) * dedekindZetaCont K s)) *
          (Complex.Gamma ((s + 1) / 2) * Complex.Gamma (1 - s / 2)) ^ r₁ *
          (Complex.Gamma s * Complex.Gamma (1 - s)) ^ r₂ =
        (4 : ℂ) ^ r₁ * (1 / 4 : ℂ) *
          ((Real.sqrt (absDiscr K) / ((2 : ℝ) ^ r₂ * Real.pi ^ d) : ℝ) : ℂ) *
          (Complex.Gamma (s / 2) ^ 2 *
            (Complex.Gamma ((s + 1) / 2) * Complex.Gamma (1 - s / 2)) *
            Complex.Gamma (1 - s) * Complex.sin ((Real.pi : ℂ) * s / 2) * (2 : ℂ) ^ s) ^ r₁ *
          (Complex.Gamma s ^ 2 * (Complex.Gamma s * Complex.Gamma (1 - s)) *
            Complex.Gamma (1 - s) ^ 2 * Complex.sin ((Real.pi : ℂ) * s)) ^ r₂ *
          (dedekindZetaCont K s * dedekindZetaCont K (1 - s)) := by
    have hsplit_pow :
        ((A : ℂ) ^ (s / 2) * Complex.Gamma (s / 2) ^ r₁ * Complex.Gamma s ^ r₂) ^ 2 * (B : ℂ) ^ s =
          ((2 : ℂ) ^ s) ^ r₁ * (Complex.Gamma (s / 2) ^ 2) ^ r₁ * (Complex.Gamma s ^ 2) ^ r₂ := by
      have hG1 : (Complex.Gamma (s / 2) ^ r₁) ^ 2 = (Complex.Gamma (s / 2) ^ 2) ^ r₁ := by
        rw [← pow_mul, mul_comm, pow_mul]
      have hG2 : (Complex.Gamma s ^ r₂) ^ 2 = (Complex.Gamma s ^ 2) ^ r₂ := by
        rw [← pow_mul, mul_comm, pow_mul]
      rw [mul_pow, mul_pow, hG1, hG2]
      calc ((A : ℂ) ^ (s / 2)) ^ 2 * (Complex.Gamma (s / 2) ^ 2) ^ r₁ *
              (Complex.Gamma s ^ 2) ^ r₂ * (B : ℂ) ^ s
          = (((A : ℂ) ^ (s / 2)) ^ 2 * (B : ℂ) ^ s) *
              (Complex.Gamma (s / 2) ^ 2) ^ r₁ * (Complex.Gamma s ^ 2) ^ r₂ := by ring
        _ = _ := by rw [hcpow_comb]
    have hG1s : Complex.Gamma (1 - s) ^ d =
        Complex.Gamma (1 - s) ^ r₁ * (Complex.Gamma (1 - s) ^ 2) ^ r₂ := by
      rw [hd, pow_add, ← pow_mul, mul_comm 2 r₂]
    calc (4 : ℂ) ^ r₁ * (1 / 4 : ℂ) *
            (((A : ℂ) ^ (s / 2) * Complex.Gamma (s / 2) ^ r₁ * Complex.Gamma s ^ r₂) ^ 2 *
              (((Real.sqrt (absDiscr K) / ((2 : ℝ) ^ r₂ * Real.pi ^ d) : ℝ) : ℂ) *
                (B : ℂ) ^ s * Complex.Gamma (1 - s) ^ d *
                Complex.sin ((Real.pi : ℂ) * s / 2) ^ r₁ *
                Complex.sin ((Real.pi : ℂ) * s) ^ r₂ *
                dedekindZetaCont K (1 - s) * dedekindZetaCont K s)) *
            (Complex.Gamma ((s + 1) / 2) * Complex.Gamma (1 - s / 2)) ^ r₁ *
            (Complex.Gamma s * Complex.Gamma (1 - s)) ^ r₂
        = (4 : ℂ) ^ r₁ * (1 / 4 : ℂ) *
            ((Real.sqrt (absDiscr K) / ((2 : ℝ) ^ r₂ * Real.pi ^ d) : ℝ) : ℂ) *
            (((A : ℂ) ^ (s / 2) * Complex.Gamma (s / 2) ^ r₁ * Complex.Gamma s ^ r₂) ^ 2 *
              (B : ℂ) ^ s) *
            Complex.Gamma (1 - s) ^ d *
            Complex.sin ((Real.pi : ℂ) * s / 2) ^ r₁ *
            Complex.sin ((Real.pi : ℂ) * s) ^ r₂ *
            (Complex.Gamma ((s + 1) / 2) * Complex.Gamma (1 - s / 2)) ^ r₁ *
            (Complex.Gamma s * Complex.Gamma (1 - s)) ^ r₂ *
            (dedekindZetaCont K s * dedekindZetaCont K (1 - s)) := by ring
      _ = _ := by
          rw [hsplit_pow, hG1s]
          simp only [mul_pow]; ring
  calc (4 : ℂ) ^ r₁ * (1 / 4 : ℂ) *
          ((A : ℂ) ^ (s / 2) * Complex.Gamma (s / 2) ^ r₁ * Complex.Gamma s ^ r₂ *
            dedekindZetaCont K s) ^ 2 *
          (Complex.Gamma ((s + 1) / 2) * Complex.Gamma (1 - s / 2)) ^ r₁ *
          (Complex.Gamma s * Complex.Gamma (1 - s)) ^ r₂
      = (4 : ℂ) ^ r₁ * (1 / 4 : ℂ) *
          (((A : ℂ) ^ (s / 2) * Complex.Gamma (s / 2) ^ r₁ * Complex.Gamma s ^ r₂) ^ 2 *
            (((Real.sqrt (absDiscr K) / ((2 : ℝ) ^ r₂ * Real.pi ^ d) : ℝ) : ℂ) *
              (B : ℂ) ^ s * Complex.Gamma (1 - s) ^ d *
              Complex.sin ((Real.pi : ℂ) * s / 2) ^ r₁ * Complex.sin ((Real.pi : ℂ) * s) ^ r₂ *
              dedekindZetaCont K (1 - s) * dedekindZetaCont K s)) *
          (Complex.Gamma ((s + 1) / 2) * Complex.Gamma (1 - s / 2)) ^ r₁ *
          (Complex.Gamma s * Complex.Gamma (1 - s)) ^ r₂ := by
        rw [mul_pow, show dedekindZetaCont K s ^ 2 = dedekindZetaCont K s * dedekindZetaCont K s by
          ring]
        conv_lhs =>
          arg 1; arg 1; arg 2; arg 2; arg 1
          rw [dedekindZetaCont_asymm_funcEq K hs_ne_nat]
    _ = (4 : ℂ) ^ r₁ * (1 / 4 : ℂ) *
          ((Real.sqrt (absDiscr K) / ((2 : ℝ) ^ r₂ * Real.pi ^ d) : ℝ) : ℂ) *
          (2 * (Real.pi : ℂ) ^ 2 * (Real.sqrt Real.pi : ℂ) /
            Complex.sin ((Real.pi : ℂ) * s)) ^ r₁ *
          ((Real.pi : ℂ) ^ 3 / Complex.sin ((Real.pi : ℂ) * s) ^ 2) ^ r₂ *
          (dedekindZetaCont K s * dedekindZetaCont K (1 - s)) := by
        rw [hcollect, hreal_place, hcmplx_place]
    _ = _ := by
        rw [Complex.ofReal_mul, Complex.ofReal_mul, hpi_rpow, h2_zpow]
        push_cast
        rw [hd, pow_add, pow_mul, pow_add, pow_mul, div_pow, div_pow, mul_pow, mul_pow,
          ← pow_mul, mul_comm 2 r₂, pow_mul]
        have hsin1 : Complex.sin ((Real.pi : ℂ) * s) ^ r₁ ≠ 0 := pow_ne_zero _ hsin_s
        have hsin2 : (Complex.sin ((Real.pi : ℂ) * s) ^ 2) ^ r₂ ≠ 0 :=
          pow_ne_zero _ (pow_ne_zero 2 hsin_s)
        have h2r2 : (2 : ℂ) ^ r₂ ≠ 0 := pow_ne_zero _ two_ne_zero
        have hpir1 : (Real.pi : ℂ) ^ r₁ ≠ 0 := pow_ne_zero _ hpi0
        have hpir2 : ((Real.pi : ℂ) ^ 2) ^ r₂ ≠ 0 := pow_ne_zero _ (pow_ne_zero 2 hpi0)
        field_simp [hsin1, hsin2, h2r2, hpir1, hpir2]
        simp only [mul_pow]; ring

private lemma numberField_ramanujan_identity_aux (K : Type*) [Field K] [NumberField K]
    {δ α β : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β = 1) :
    numberFieldG K (β : ℂ) δ =
      (((2 : ℝ) ^ (5 - 5 * (nrRealPlaces K : ℤ) - (nrComplexPlaces K : ℤ)) /
          (Real.sqrt (absDiscr K) *
            Real.pi ^ (3 * (nrRealPlaces K : ℝ) / 2 + (nrComplexPlaces K : ℝ) + 1)) : ℝ) : ℂ) *
        ((∫ t in Set.Ioi (0 : ℝ),
            ‖generalizedRiemannXi K ((t / 2 : ℝ) : ℂ) *
                Complex.Gamma ((-1 + (t : ℂ) * I) / 4) ^ nrRealPlaces K *
                Complex.Gamma ((-1 + (t : ℂ) * I) / 2) ^ nrComplexPlaces K‖ ^ 2 *
              Real.cos (t / 2 * Real.log α) /
              (1 + t ^ 2) ^ (2 - (nrRealPlaces K : ℤ) - (nrComplexPlaces K : ℤ)) : ℝ) : ℂ) := by
  set r₁ := nrRealPlaces K
  set r₂ := nrComplexPlaces K
  set C_K : ℝ := Real.sqrt (absDiscr K) * Real.pi ^ (3 * (r₁ : ℝ) / 2 + (r₂ : ℝ)) *
    (2 : ℝ) ^ (3 * (r₁ : ℤ) - (r₂ : ℤ) - 2)
  have hD := absDiscr_pos K
  have hpi := Real.pi_pos
  have hCK_pos : 0 < C_K := by
    dsimp only [C_K]
    exact mul_pos (mul_pos (Real.sqrt_pos.mpr hD) (Real.rpow_pos_of_pos hpi _))
      (zpow_pos two_pos _)
  have hint_G1 := (verticalLineIntegral_integrandG_half_eq K hδ0 hδ1 one_pos).1
  have hint : Integrable (fun u : ℝ ↦
      ramF K ((1 / 2 : ℂ) + (u : ℂ) * I) * generalizedRiemannXi K (u : ℂ)) := by
    have heq : (fun u : ℝ ↦
        ramF K ((1 / 2 : ℂ) + (u : ℂ) * I) * generalizedRiemannXi K (u : ℂ)) =
        fun u : ℝ ↦ (C_K : ℂ) *
          (dedekindZetaCont K ((1 / 2 : ℂ) + (u : ℂ) * I) *
            dedekindZetaCont K (1 - ((1 / 2 : ℂ) + (u : ℂ) * I)) /
            Complex.sin ((Real.pi : ℂ) * ((1 / 2 : ℂ) + (u : ℂ) * I)) ^ Module.finrank ℚ K *
            ((1 : ℝ) : ℂ) ^ ((1 / 2 : ℂ) + (u : ℂ) * I)) := by
      funext u
      rw [generalizedRiemannXi_def, ramF_mul_entireXi_criticalLine K u, Complex.ofReal_one,
        Complex.one_cpow, mul_one]
    rw [heq]
    exact hint_G1.const_mul (C_K : ℂ)
  set z : ℝ := Real.log α / 2
  have hexp2z : Real.exp (2 * z) = α := by
    dsimp only [z]; rw [mul_div_cancel₀ _ two_ne_zero, Real.exp_log hα]
  have htitch := titchmarsh_xi_integral K (ramF_even K) z hint
  rw [hexp2z] at htitch
  -- Evaluate the LHS of Titchmarsh
  have hlhs :
      (∫ t in Set.Ioi (0 : ℝ),
          ramF K ((1 / 2 : ℂ) + ((t / 2 : ℝ) : ℂ) * I) *
            generalizedRiemannXi K ((t / 2 : ℝ) : ℂ) * Complex.cos ((z * t : ℝ) : ℂ)) =
        (((2 : ℝ) ^ (4 - 2 * (r₁ : ℤ) - 2 * (r₂ : ℤ)) : ℝ) : ℂ) *
          ((∫ t in Set.Ioi (0 : ℝ),
              ‖generalizedRiemannXi K ((t / 2 : ℝ) : ℂ) *
                  Complex.Gamma ((-1 + (t : ℂ) * I) / 4) ^ r₁ *
                  Complex.Gamma ((-1 + (t : ℂ) * I) / 2) ^ r₂‖ ^ 2 *
                Real.cos (t / 2 * Real.log α) /
                (1 + t ^ 2) ^ (2 - (r₁ : ℤ) - (r₂ : ℤ)) : ℝ) : ℂ) := by
    have hfun : (fun t : ℝ ↦
        ramF K ((1 / 2 : ℂ) + ((t / 2 : ℝ) : ℂ) * I) *
          generalizedRiemannXi K ((t / 2 : ℝ) : ℂ) * Complex.cos ((z * t : ℝ) : ℂ)) =
        fun t : ℝ ↦
          ((((2 : ℝ) ^ (4 - 2 * (r₁ : ℤ) - 2 * (r₂ : ℤ)) : ℝ) : ℂ) *
            ((‖generalizedRiemannXi K ((t / 2 : ℝ) : ℂ) *
                Complex.Gamma ((-1 + (t : ℂ) * I) / 4) ^ r₁ *
                Complex.Gamma ((-1 + (t : ℂ) * I) / 2) ^ r₂‖ ^ 2 *
              Real.cos (t / 2 * Real.log α) /
              (1 + t ^ 2) ^ (2 - (r₁ : ℤ) - (r₂ : ℤ)) : ℝ) : ℂ)) := by
      funext t
      rw [ramF_eval_half K t, ← Complex.ofReal_cos, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        show z * t = t / 2 * Real.log α by dsimp [z]; ring]
      congr 1; ring
    rw [hfun, integral_const_mul]
    congr 1
    exact integral_ofReal
  -- Evaluate the RHS of Titchmarsh
  have hα_inv : α⁻¹ = β := inv_eq_of_mul_eq_one_right hαβ
  have hβ_inv : β⁻¹ = α := inv_eq_of_mul_eq_one_left hαβ
  have hα_half_inv : ((α : ℂ) ^ (1 / 2 : ℂ))⁻¹ = (β : ℂ) ^ (1 / 2 : ℂ) := by
    rw [← Complex.cpow_neg,
      show (α : ℂ) = ((β⁻¹ : ℝ) : ℂ) by rw [hβ_inv],
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (inv_pos.mpr hβ).ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hβ.ne'),
      ← Complex.ofReal_log (inv_pos.mpr hβ).le, ← Complex.ofReal_log hβ.le, Real.log_inv]
    push_cast; ring_nf
  have hrhs :
      (2 * Real.pi : ℂ) / (α : ℂ) ^ (1 / 2 : ℂ) *
          verticalLineIntegral (1 / 2) (fun s ↦ ramF K s * entireXi K s * (α : ℂ) ^ s) =
        ((2 * Real.pi * C_K : ℝ) : ℂ) * numberFieldG K (β : ℂ) δ := by
    have hv : verticalLineIntegral (1 / 2) (fun s ↦ ramF K s * entireXi K s * (α : ℂ) ^ s) =
        (C_K : ℂ) * verticalLineIntegral (1 / 2) (fun s ↦
          dedekindZetaCont K s * dedekindZetaCont K (1 - s) /
            Complex.sin ((Real.pi : ℂ) * s) ^ Module.finrank ℚ K * (α : ℂ) ^ s) := by
      rw [verticalLineIntegral_def, verticalLineIntegral_def]
      have hcongr : (fun u : ℝ ↦
          ramF K (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * I) *
            entireXi K (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * I) *
            (α : ℂ) ^ (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * I)) =
          fun u : ℝ ↦ (C_K : ℂ) *
            (dedekindZetaCont K (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * I) *
              dedekindZetaCont K (1 - (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * I)) /
              Complex.sin ((Real.pi : ℂ) * (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * I)) ^
                Module.finrank ℚ K *
              (α : ℂ) ^ (((1 / 2 : ℝ) : ℂ) + (u : ℂ) * I)) := by
        funext u
        rw [show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by push_cast; rfl,
          ramF_mul_entireXi_criticalLine K u]; ring
      rw [hcongr, integral_const_mul]; ring
    rw [hv, (verticalLineIntegral_integrandG_half_eq K hδ0 hδ1 hα).2, numberFieldG_def,
      hα_inv, show (β : ℂ)⁻¹ = (α : ℂ) by rw [← Complex.ofReal_inv, hβ_inv]]
    rw [div_eq_mul_inv, hα_half_inv]
    push_cast; ring
  -- Divide both sides by 2 * π * C_K
  rw [hlhs, hrhs] at htitch
  have hden_pos : 0 < 2 * Real.pi * C_K := by positivity
  have hden_ne : ((2 * Real.pi * C_K : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_pos.ne'
  have hpref : (2 : ℝ) ^ (4 - 2 * (r₁ : ℤ) - 2 * (r₂ : ℤ)) / (2 * Real.pi * C_K) =
      (2 : ℝ) ^ (5 - 5 * (r₁ : ℤ) - (r₂ : ℤ)) /
        (Real.sqrt (absDiscr K) * Real.pi ^ (3 * (r₁ : ℝ) / 2 + (r₂ : ℝ) + 1)) := by
    dsimp only [C_K]
    rw [Real.rpow_add_one hpi.ne']
    have h2sub : (2 : ℝ) ^ (4 - 2 * (r₁ : ℤ) - 2 * (r₂ : ℤ)) /
        ((2 : ℝ) * (2 : ℝ) ^ (3 * (r₁ : ℤ) - (r₂ : ℤ) - 2)) =
        (2 : ℝ) ^ (5 - 5 * (r₁ : ℤ) - (r₂ : ℤ)) := by
      have h2ne : (2 : ℝ) ≠ 0 := two_ne_zero
      rw [← zpow_one_add₀ h2ne, ← zpow_sub₀ h2ne]
      congr 1; ring
    have hsqne : Real.sqrt (absDiscr K) ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
    have hpine : Real.pi ^ (3 * (r₁ : ℝ) / 2 + (r₂ : ℝ)) ≠ 0 :=
      (Real.rpow_pos_of_pos hpi _).ne'
    have h2ne1 : (2 : ℝ) ^ (3 * (r₁ : ℤ) - (r₂ : ℤ) - 2) ≠ 0 := (zpow_pos two_pos _).ne'
    calc (2 : ℝ) ^ (4 - 2 * (r₁ : ℤ) - 2 * (r₂ : ℤ)) /
          (2 * Real.pi * (Real.sqrt (absDiscr K) *
            Real.pi ^ (3 * (r₁ : ℝ) / 2 + (r₂ : ℝ)) *
            (2 : ℝ) ^ (3 * (r₁ : ℤ) - (r₂ : ℤ) - 2)))
        = ((2 : ℝ) ^ (4 - 2 * (r₁ : ℤ) - 2 * (r₂ : ℤ)) /
            ((2 : ℝ) * (2 : ℝ) ^ (3 * (r₁ : ℤ) - (r₂ : ℤ) - 2))) /
          (Real.sqrt (absDiscr K) * (Real.pi ^ (3 * (r₁ : ℝ) / 2 + (r₂ : ℝ)) * Real.pi)) := by
          field_simp [hsqne, hpine, hpi.ne', h2ne1]
      _ = _ := by rw [h2sub]
  apply mul_left_cancel₀ hden_ne
  rw [← htitch, ← mul_assoc, ← hpref, ← Complex.ofReal_mul (2 * Real.pi * C_K),
    mul_div_cancel₀ _ hden_pos.ne']

/-- **Theorem 2.1** (`Number_field_extension_of_Ramanujan_id._Bansal.tex:301–315`, Eq. (2.2)):
for any number field $K$, $0 < \delta < 1$, and positive reals $\alpha, \beta$ with
$\alpha\beta = 1$,
$$G_K(\alpha) = G_K(\beta) =
\frac{2^{5 - 5r_1 - r_2}}{\sqrt{D}\pi^{\frac{3r_1}{2} + r_2 + 1}}
\int_0^{\infty} \left|\Xi_K\!\left(\frac{t}{2}\right)
\Gamma^{r_1}\!\left(\frac{-1+it}{4}\right)
\Gamma^{r_2}\!\left(\frac{-1+it}{2}\right)\right|^2
\frac{\cos\!\left(\frac{t}{2}\log\alpha\right)}{(1+t^2)^{2-r_1-r_2}}\,dt.$$ -/
theorem numberField_ramanujan_identity (K : Type*) [Field K] [NumberField K]
    {δ α β : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β = 1) :
    numberFieldG K (α : ℂ) δ = numberFieldG K (β : ℂ) δ ∧
      numberFieldG K (α : ℂ) δ =
        (((2 : ℝ) ^ (5 - 5 * (nrRealPlaces K : ℤ) - (nrComplexPlaces K : ℤ)) /
            (Real.sqrt (absDiscr K) *
              Real.pi ^ (3 * (nrRealPlaces K : ℝ) / 2 + (nrComplexPlaces K : ℝ) + 1)) : ℝ) : ℂ) *
          ((∫ t in Set.Ioi (0 : ℝ),
              ‖generalizedRiemannXi K ((t / 2 : ℝ) : ℂ) *
                  Complex.Gamma ((-1 + (t : ℂ) * I) / 4) ^ nrRealPlaces K *
                  Complex.Gamma ((-1 + (t : ℂ) * I) / 2) ^ nrComplexPlaces K‖ ^ 2 *
                Real.cos (t / 2 * Real.log α) /
                (1 + t ^ 2) ^ (2 - (nrRealPlaces K : ℤ) - (nrComplexPlaces K : ℤ)) : ℝ) : ℂ) := by
  have hβ_eq := numberField_ramanujan_identity_aux K hδ0 hδ1 hα hβ hαβ
  have hα_eq := numberField_ramanujan_identity_aux K hδ0 hδ1 hβ hα (mul_comm α β ▸ hαβ)
  have hlog : Real.log β = -Real.log α := by
    rw [show β = α⁻¹ from (inv_eq_of_mul_eq_one_right hαβ).symm, Real.log_inv]
  have hcos_eq :
      (∫ t in Set.Ioi (0 : ℝ),
          ‖generalizedRiemannXi K ((t / 2 : ℝ) : ℂ) *
              Complex.Gamma ((-1 + (t : ℂ) * I) / 4) ^ nrRealPlaces K *
              Complex.Gamma ((-1 + (t : ℂ) * I) / 2) ^ nrComplexPlaces K‖ ^ 2 *
            Real.cos (t / 2 * Real.log β) /
            (1 + t ^ 2) ^ (2 - (nrRealPlaces K : ℤ) - (nrComplexPlaces K : ℤ))) =
        ∫ t in Set.Ioi (0 : ℝ),
          ‖generalizedRiemannXi K ((t / 2 : ℝ) : ℂ) *
              Complex.Gamma ((-1 + (t : ℂ) * I) / 4) ^ nrRealPlaces K *
              Complex.Gamma ((-1 + (t : ℂ) * I) / 2) ^ nrComplexPlaces K‖ ^ 2 *
            Real.cos (t / 2 * Real.log α) /
            (1 + t ^ 2) ^ (2 - (nrRealPlaces K : ℤ) - (nrComplexPlaces K : ℤ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [hlog, mul_neg, Real.cos_neg]
  rw [hcos_eq] at hα_eq
  exact ⟨hα_eq.trans hβ_eq.symm, hα_eq⟩

/-! ### Part 4: Rational Specialization and Corollary 2.2 -/

/-- Specialization of $G_K$ to $K = \mathbb{Q}$: $G_{\mathbb{Q}}(x) = -G(x) / \pi$ for
$0 < \delta < 1$ and $x > 0$. -/
theorem numberFieldG_rat_eq {x δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hx : 0 < x) :
    numberFieldG ℚ (x : ℂ) δ = -ramanujanG x / (Real.pi : ℂ) := by
  rw [numberFieldG_def, ramanujanG_def]
  have hsqrt : (x : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt x : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hx.le]; push_cast; rfl
  have hsum :
      (∑' m : ℕ, (idealNormCount ℚ (m + 1) : ℂ) *
        numberFieldLambda ℚ (((m + 1 : ℕ) : ℂ) * (x : ℂ)) δ) =
        -(∑' m : ℕ, ramanujanLambda (((m + 1 : ℕ) : ℂ) * (x : ℂ))) / (Real.pi : ℂ) := by
    have hterm (m : ℕ) :
        (idealNormCount ℚ (m + 1) : ℂ) * numberFieldLambda ℚ (((m + 1 : ℕ) : ℂ) * (x : ℂ)) δ =
          -ramanujanLambda (((m + 1 : ℕ) : ℂ) * (x : ℂ)) * (Real.pi : ℂ)⁻¹ := by
      rw [idealNormCount_rat (Nat.succ_ne_zero m), Nat.cast_one, one_mul,
        numberFieldLambda_rat_eq hδ0 hδ1 (by
          rw [show (((m + 1 : ℕ) : ℂ) * (x : ℂ)) = ((((m + 1 : ℕ) : ℝ) * x : ℝ) : ℂ) by
              push_cast; rfl, Complex.ofReal_re]
          positivity),
        div_eq_mul_inv]
    simp_rw [hterm]
    rw [tsum_mul_right, tsum_neg, div_eq_mul_inv]
  have hres : residueTermG ℚ (x : ℂ)⁻¹ =
      (((Real.eulerMascheroniConstant - Real.log (2 * Real.pi * x)) / (2 * x) : ℝ) : ℂ) /
        (Real.pi : ℂ) := by
    rw [← Complex.ofReal_inv, residueTermG_rat (inv_pos.mpr hx), div_inv_eq_mul]
    push_cast
    have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hx0, hpi0]
  rw [hsqrt, hsum, hres]
  ring

/-- **Corollary 2.2** (`Number_field_extension_of_Ramanujan_id._Bansal.tex:317–319`, Eq. (1.2) at
`...:115–117`): Ramanujan's Lost Notebook transformation identity recovered as the $K = \mathbb{Q}$
specialization of Theorem 2.1. For positive reals $\alpha, \beta$ with $\alpha\beta = 1$,
$$G(\alpha) = G(\beta) = -\frac{1}{\pi^{3/2}} \int_0^{\infty}
\left|\Xi\!\left(\frac{t}{2}\right)\Gamma\!\left(\frac{-1+it}{4}\right)\right|^2
\frac{\cos\!\left(\frac{t}{2}\log\alpha\right)}{1+t^2}\,dt.$$ -/
theorem ramanujan_lost_notebook_identity {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β = 1) :
    ramanujanG α = ramanujanG β ∧
      ramanujanG α =
        ((-(1 / Real.pi ^ (3 / 2 : ℝ)) : ℝ) : ℂ) *
          ((∫ t in Set.Ioi (0 : ℝ),
              ‖generalizedRiemannXi ℚ ((t / 2 : ℝ) : ℂ) *
                  Complex.Gamma ((-1 + (t : ℂ) * I) / 4)‖ ^ 2 *
                Real.cos (t / 2 * Real.log α) / (1 + t ^ 2) : ℝ) : ℂ) := by
  have hth := numberField_ramanujan_identity ℚ (δ := 1 / 2) (by norm_num) (by norm_num)
    hα hβ hαβ
  rw [numberFieldG_rat_eq (by norm_num) (by norm_num) hα,
    numberFieldG_rat_eq (by norm_num) (by norm_num) hβ,
    nrRealPlaces_rat, nrComplexPlaces_rat, absDiscr_rat] at hth
  have hpi := Real.pi_pos
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi.ne'
  have h1 : ramanujanG α = ramanujanG β := by
    have h := hth.1
    have h' := congrArg (fun z : ℂ ↦ -(Real.pi : ℂ) * z) h
    field_simp [hpi0] at h'
    exact h'
  have h2 : ramanujanG α =
      ((-(1 / Real.pi ^ (3 / 2 : ℝ)) : ℝ) : ℂ) *
        ((∫ t in Set.Ioi (0 : ℝ),
            ‖generalizedRiemannXi ℚ ((t / 2 : ℝ) : ℂ) *
                Complex.Gamma ((-1 + (t : ℂ) * I) / 4)‖ ^ 2 *
              Real.cos (t / 2 * Real.log α) / (1 + t ^ 2) : ℝ) : ℂ) := by
    have h := congrArg (fun z : ℂ ↦ -(Real.pi : ℂ) * z) hth.2
    have hlhs : -(Real.pi : ℂ) * (-ramanujanG α / (Real.pi : ℂ)) = ramanujanG α := by
      field_simp [hpi0]
    rw [hlhs] at h
    rw [h]
    have hpref : -Real.pi *
        ((2 : ℝ) ^ (5 - 5 * (1 : ℤ) - (0 : ℤ)) /
          (Real.sqrt 1 * Real.pi ^ (3 * (1 : ℝ) / 2 + (0 : ℝ) + 1))) =
        -(1 / Real.pi ^ (3 / 2 : ℝ)) := by
      norm_num
      rw [show (5 / 2 : ℝ) = (3 / 2 : ℝ) + 1 by norm_num, Real.rpow_add_one hpi.ne']
      have hne : Real.pi ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hpi _).ne'
      field_simp [hpi.ne', hne]
    have hint_eq :
        (∫ t in Set.Ioi (0 : ℝ),
            ‖generalizedRiemannXi ℚ ((t / 2 : ℝ) : ℂ) *
                Complex.Gamma ((-1 + (t : ℂ) * I) / 4) ^ 1 *
                Complex.Gamma ((-1 + (t : ℂ) * I) / 2) ^ 0‖ ^ 2 *
              Real.cos (t / 2 * Real.log α) /
              (1 + t ^ 2) ^ (2 - (1 : ℤ) - (0 : ℤ))) =
          ∫ t in Set.Ioi (0 : ℝ),
            ‖generalizedRiemannXi ℚ ((t / 2 : ℝ) : ℂ) *
                Complex.Gamma ((-1 + (t : ℂ) * I) / 4)‖ ^ 2 *
              Real.cos (t / 2 * Real.log α) / (1 + t ^ 2) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      norm_num
    rw [← mul_assoc, ← Complex.ofReal_neg, ← Complex.ofReal_mul]
    simp only [Nat.cast_one, Nat.cast_zero]
    rw [hpref, hint_eq]
  exact ⟨h1, h2⟩

end Papers.arxiv_2610_21800
