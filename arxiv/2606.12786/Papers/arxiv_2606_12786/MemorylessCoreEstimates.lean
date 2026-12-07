module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Zhou, Jiamin He, "Well-posedness and
   Stability of Thermoelastic Suspension Bridges with Cattaneo Heat Conduction: The Role of
   Viscoelastic Memory", arXiv:2606.12786, https://arxiv.org/abs/2606.12786. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_12786.Defs

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Shared Core Imaginary-Axis Resolvent Estimates

This module establishes the shared component-equation resolvent estimates derived solely from
equations (1)–(5) and (7)–(8) of the imaginary-axis resolvent system (`arXiv:2606.12786`,
Section 2.2 `eq. (47)` and Section 3.2 `eq. (187)`),
which are identical for the memoryless operator $\mathcal{A}_1$ and the viscoelastic operator
$\mathcal{A}_2$:

1. **Cable slope (`shared_estimate_ux_1`)**: `Lemma 2.10` (`1 ≤ |lam|`).
2. **Temperature (`shared_estimate_theta_1`, `shared_estimate_theta_2`)**: `Lemma 2.11`
   (valid for all `lam : ℝ`).
3. **Shear strain (`shared_estimate_varphix_1`, `shared_estimate_varphix_eps_UF`)**:
   `Lemma 2.12`, repaired with `|lam|⁻¹` for all `lam ≠ 0`, plus the explicit
   `δ`-weighted `NU * NF` remainder form for `1 ≤ |lam|`.
4. **Relative displacement (`shared_estimate_varphi_sub_u_1`)**: `Lemma 2.13`
   (valid for all `lam : ℝ`).
5. **Deck velocity (`shared_estimate_Phi_1`)**: `Lemma 2.14` (valid for all `lam : ℝ`).
6. **Combined five-estimate engine (`shared_five_resolvent_estimates`)**: simultaneously bounds
   `‖u_x‖²`, `‖θ‖²`, `‖φ_x + ψ‖²`, `‖φ - u‖²`, and `‖Φ‖²` by `ε * NU² + C * NF²` for `1 ≤ |lam|`
   with `C > 0` independent of `lam, U, F`.

## Source correspondence

* `Suspension-Bridge-Cattaneo-Heat3.tex` (`arXiv:2606.12786v2`):
  - Lemma 2.10–Lemma 2.14 (L522–741) and `Lemma 3.14` (L1451–1457).

## Formalization notes

* `eq. (69)` in `Lemma 2.12` (L631) writes `1 / λ`
  instead of `1 / |λ|`, which becomes negative for `λ < 0`. `shared_estimate_varphix_1` states
  and proves the sharp repaired estimate with `|lam|⁻¹` for all `lam ≠ 0`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral TauCeti
open scoped ComplexInnerProductSpace InnerProductSpace Interval NNReal Topology

namespace Papers.arxiv_2606_12786

open scoped H1ZeroGrad H1ZeroMeanGrad

/-! ### Private Algebraic, Inner-Product, and Sobolev Helpers -/

section CoreHelpers

local instance instIsFiniteMeasureIooCore (L : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) L)) := ⟨by simp⟩

local instance instIsFiniteMeasureIntervalOpenCore (L : ℝ) :
    IsFiniteMeasure (volume.restrict (intervalOpen (0 : ℝ) L : Set ℝ)) := ⟨by simp⟩

private lemma young_mul {a b δ : ℝ} (hδ : 0 < δ) :
    a * b ≤ δ * a ^ 2 + (1 / (4 * δ)) * b ^ 2 := by
  have hsq : 0 ≤ (2 * δ * a - b) ^ 2 := sq_nonneg _
  have h4 : 0 < 4 * δ := by positivity
  have hmul : 4 * δ * (a * b) ≤ 4 * δ * (δ * a ^ 2 + (1 / (4 * δ)) * b ^ 2) := by
    have h1 : 4 * δ * (δ * a ^ 2 + (1 / (4 * δ)) * b ^ 2) = 4 * δ ^ 2 * a ^ 2 + b ^ 2 := by
      field_simp [h4.ne']
    nlinarith only [hsq, h1]
  exact le_of_mul_le_mul_left hmul h4

private lemma absorb_uf {c δ NU NF : ℝ} (hδ : 0 < δ) :
    c * (NU * NF) ≤ δ * NU ^ 2 + (c ^ 2 / (4 * δ)) * NF ^ 2 := by
  have hy := young_mul (a := NU) (b := c * NF) hδ
  have h1 : NU * (c * NF) = c * (NU * NF) := by ring
  have h2 : (1 / (4 * δ)) * (c * NF) ^ 2 = (c ^ 2 / (4 * δ)) * NF ^ 2 := by field_simp [hδ.ne']
  linarith only [hy, h1, h2]

private lemma absorb_diss_prod_uf {c B K δ NU NF X Y : ℝ}
    (hc : 0 ≤ c) (hδ : 0 < δ) (hX : 0 ≤ X)
    (hX_sq : X ^ 2 ≤ B * (NU * NF)) (hY_le : Y ≤ K * NU) :
    c * (X * Y) ≤ δ * NU ^ 2 + (c ^ 2 * K ^ 2 * B / (4 * δ)) * (NU * NF) := by
  have hXY : c * (X * Y) ≤ NU * (c * K * X) := by
    have h1 := mul_le_mul_of_nonneg_left hY_le hX
    have h2 := mul_le_mul_of_nonneg_left h1 hc
    linarith only [h2]
  have hy := young_mul (a := NU) (b := c * K * X) hδ
  have h3 : (1 / (4 * δ)) * (c * K * X) ^ 2 = (c ^ 2 * K ^ 2 / (4 * δ)) * X ^ 2 := by
    field_simp [hδ.ne']
  have h4 := mul_le_mul_of_nonneg_left hX_sq (by positivity : 0 ≤ c ^ 2 * K ^ 2 / (4 * δ))
  have h5 : (c ^ 2 * K ^ 2 / (4 * δ)) * (B * (NU * NF)) =
      (c ^ 2 * K ^ 2 * B / (4 * δ)) * (NU * NF) := by field_simp [hδ.ne']
  linarith only [hXY, hy, h3, h4, h5]

private lemma absorb_diss_prod {c B K δ NU NF X Y : ℝ}
    (hc : 0 ≤ c) (hδ : 0 < δ) (hX : 0 ≤ X)
    (hX_sq : X ^ 2 ≤ B * (NU * NF)) (hY_le : Y ≤ K * NU) :
    c * (X * Y) ≤
      δ * NU ^ 2 + ((c ^ 2 * K ^ 2 * B) ^ 2 / (8 * δ ^ 3)) * NF ^ 2 := by
  have hδ2 : 0 < δ / 2 := by positivity
  have h1 := absorb_diss_prod_uf hc hδ2 hX hX_sq hY_le
  have h2 := absorb_uf (c := c ^ 2 * K ^ 2 * B / (4 * (δ / 2))) (NU := NU) (NF := NF) hδ2
  have hsimp : (c ^ 2 * K ^ 2 * B / (4 * (δ / 2))) ^ 2 / (4 * (δ / 2)) =
      (c ^ 2 * K ^ 2 * B) ^ 2 / (8 * δ ^ 3) := by field_simp [hδ.ne']; ring
  rw [hsimp] at h2
  linarith only [h1, h2]

private lemma absorb_eps_prod {c K ε₁ C₁ δ NU NF X Y : ℝ}
    (hc : 0 ≤ c) (hδ : 0 < δ) (hX : 0 ≤ X)
    (hX_sq : X ^ 2 ≤ ε₁ * NU ^ 2 + C₁ * NF ^ 2) (hY_le : Y ≤ K * NU) :
    c * (X * Y) ≤
      (δ + c ^ 2 * K ^ 2 * ε₁ / (4 * δ)) * NU ^ 2 +
        (c ^ 2 * K ^ 2 * C₁ / (4 * δ)) * NF ^ 2 := by
  have hXY : c * (X * Y) ≤ NU * (c * K * X) := by
    have h1 := mul_le_mul_of_nonneg_left hY_le hX
    have h2 := mul_le_mul_of_nonneg_left h1 hc
    linarith only [h2]
  have hy := young_mul (a := NU) (b := c * K * X) hδ
  have h3 : (1 / (4 * δ)) * (c * K * X) ^ 2 = (c ^ 2 * K ^ 2 / (4 * δ)) * X ^ 2 := by
    field_simp [hδ.ne']
  have h4 := mul_le_mul_of_nonneg_left hX_sq (by positivity : 0 ≤ c ^ 2 * K ^ 2 / (4 * δ))
  have h5 : (c ^ 2 * K ^ 2 / (4 * δ)) * (ε₁ * NU ^ 2 + C₁ * NF ^ 2) =
      (c ^ 2 * K ^ 2 * ε₁ / (4 * δ)) * NU ^ 2 + (c ^ 2 * K ^ 2 * C₁ / (4 * δ)) * NF ^ 2 := by
    field_simp [hδ.ne']
  linarith only [hXY, hy, h3, h4, h5]

private lemma scaled_diss_le {r d x u : ℝ} (hr : 0 ≤ r) (hd : 0 < d) (h : d * x ≤ u) :
    r * x ≤ (r / d) * u := by
  have h1 := mul_le_mul_of_nonneg_left h (div_nonneg hr hd.le)
  have h2 : r / d * (d * x) = r * x := by field_simp [hd.ne']
  linarith only [h1, h2]

private lemma prod_le_sq_mul {a b K NU NF : ℝ} (hb0 : 0 ≤ b) (hK : 0 ≤ K) (hNU : 0 ≤ NU)
    (ha : a ≤ K * NU) (hb : b ≤ K * NF) : a * b ≤ K ^ 2 * (NU * NF) := by
  have h := mul_le_mul ha hb hb0 (mul_nonneg hK hNU)
  linarith only [h]

private lemma mul_sqrt_mul_sqrt_eq {L a b : ℝ} (hL : 0 ≤ L) :
    Real.sqrt L * a * (Real.sqrt L * b) = L * (a * b) := by
  calc Real.sqrt L * a * (Real.sqrt L * b)
      = (Real.sqrt L * Real.sqrt L) * (a * b) := by ring
    _ = L * (a * b) := by rw [Real.mul_self_sqrt hL]

private lemma mul_div_add_one_le {c η : ℝ} (hc : 0 ≤ c) (hη : 0 < η) :
    c * (η * (4 * η) / (c + 1)) / (4 * η) ≤ η := by
  have hden : 0 < c + 1 := by linarith only [hc]
  have heq : c * (η * (4 * η) / (c + 1)) / (4 * η) = η * (c / (c + 1)) := by
    field_simp [hη.ne', hden.ne']
  rw [heq]
  exact mul_le_of_le_one_right hη.le ((div_le_one hden).mpr (by linarith only))

private lemma inner_self_eq_ofReal_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (x : E) : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]

private lemma re_mul_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (c : ℂ) (x y : E) : (c * ⟪x, y⟫_ℂ).re ≤ ‖c‖ * (‖x‖ * ‖y‖) := by
  calc (c * ⟪x, y⟫_ℂ).re ≤ ‖c * ⟪x, y⟫_ℂ‖ := Complex.re_le_norm _
    _ = ‖c‖ * ‖⟪x, y⟫_ℂ‖ := norm_mul c _
    _ ≤ ‖c‖ * (‖x‖ * ‖y‖) := mul_le_mul_of_nonneg_left (norm_inner_le_norm x y) (norm_nonneg c)

private lemma neg_re_mul_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (c : ℂ) (x y : E) : -(c * ⟪x, y⟫_ℂ).re ≤ ‖c‖ * (‖x‖ * ‖y‖) := by
  simpa only [neg_mul, Complex.neg_re, norm_neg] using re_mul_inner_le (-c) x y

private lemma real_re_mul_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {r : ℝ} (hr : 0 ≤ r) (x y : E) : ((r : ℂ) * ⟪x, y⟫_ℂ).re ≤ r * (‖x‖ * ‖y‖) := by
  simpa only [Complex.norm_of_nonneg hr] using re_mul_inner_le (r : ℂ) x y

private lemma neg_real_re_mul_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {r : ℝ} (hr : 0 ≤ r) (x y : E) : -((r : ℂ) * ⟪x, y⟫_ℂ).re ≤ r * (‖x‖ * ‖y‖) := by
  simpa only [Complex.norm_of_nonneg hr] using neg_re_mul_inner_le (r : ℂ) x y

private lemma conj_i_mul_real_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (lam r : ℝ) (x y : E) :
    starRingEnd ℂ ((lam : ℂ) * Complex.I * (r : ℂ)) * ⟪x, y⟫_ℂ =
      -(r : ℂ) * ⟪x, ((lam : ℂ) * Complex.I) • y⟫_ℂ := by
  rw [inner_smul_right]; simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring

private lemma ibp_zeroGrad_zeroMean {L : ℝ} (u : H1ZeroGrad L) (v : H1ZeroMeanGrad L) :
    ⟪u.deriv, v.val⟫_ℂ = -⟪u.val, v.deriv⟫_ℂ := by
  simpa only [← H1ZeroGrad.deriv_def, ← H1ZeroGrad.val_def, ← H1ZeroMeanGrad.val_def,
    ← H1ZeroMeanGrad.deriv_def] using
    W12Complex.inner_deriv_value_eq_neg_of_mem_w12ZeroSubmodule_left u.toW12.2 v.toW12.1

private lemma ibp_w12_zeroGrad {L : ℝ} (u : H1Interval L) (v : H1ZeroGrad L) :
    ⟪W12Complex.deriv u, v.val⟫_ℂ = -⟪W12Complex.value u, v.deriv⟫_ℂ := by
  simpa only [← H1ZeroGrad.val_def, ← H1ZeroGrad.deriv_def] using
    W12Complex.inner_deriv_value_eq_neg_of_mem_w12ZeroSubmodule_right u v.toW12.2

private lemma norm_add3_sub_le (a b c d : ℂ) :
    ‖a + b + c - d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
  linarith only [norm_sub_le (a + b + c) d, norm_add_le (a + b) c, norm_add_le a b]

private lemma norm_add3_sub3_le (a b c d e f : ℂ) :
    ‖a + b + c - d - e - f‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ := by
  linarith only [norm_sub_le (a + b + c - d - e) f, norm_sub_le (a + b + c - d) e,
    norm_add3_sub_le a b c d]

private lemma intervalIntegrable_lp {L : ℝ} (hL : 0 < L) (f : L2Interval L)
    {a b : ℝ} (ha : a ∈ Icc 0 L) (hb : b ∈ Icc 0 L) :
    IntervalIntegrable (f : ℝ → ℂ) volume a b :=
  ((intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le).2
    ((Lp.memLp f).integrable one_le_two)).mono_set
    (uIcc_subset_uIcc (Icc_subset_uIcc ha) (Icc_subset_uIcc hb))

private lemma integral_norm_lp_le_sqrt_mul_norm {L : ℝ} (hL : 0 < L) (f : L2Interval L) :
    ∫ x in Ioo (0 : ℝ) L, ‖f x‖ ≤ Real.sqrt L * ‖f‖ := by
  have h := Lp.integral_norm_le_mul_norm f
  simp only [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero] at h
  have hr : (ENNReal.ofReal L ^ (1 - 1 / (2 : ENNReal).toReal)).toReal = Real.sqrt L := by
    rw [show (1 - 1 / (2 : ENNReal).toReal) = (1 / 2 : ℝ) by norm_num,
      ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hL.le, ← Real.sqrt_eq_rpow]
  rwa [hr] at h

private lemma norm_intervalIntegral_lp_le {L : ℝ} (hL : 0 < L) (f : L2Interval L)
    {a b : ℝ} (ha : a ∈ Icc 0 L) (hb : b ∈ Icc 0 L) :
    ‖∫ s in a..b, (f : ℝ → ℂ) s‖ ≤ Real.sqrt L * ‖f‖ := by
  have hint : IntegrableOn (fun s ↦ ‖(f : ℝ → ℂ) s‖) (Ioo 0 L) volume :=
    ((Lp.memLp f).integrable one_le_two).norm
  calc ‖∫ s in a..b, (f : ℝ → ℂ) s‖
      ≤ ∫ s in Ι a b, ‖(f : ℝ → ℂ) s‖ := intervalIntegral.norm_integral_le_integral_norm_uIoc
    _ ≤ ∫ s in Icc 0 L, ‖(f : ℝ → ℂ) s‖ :=
        setIntegral_mono_set ((integrableOn_Icc_iff_integrableOn_Ioo).2 hint)
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Eventually.of_forall (uIoc_subset_uIcc.trans (uIcc_subset_Icc ha hb)))
    _ = ∫ s in Ioo 0 L, ‖(f : ℝ → ℂ) s‖ := integral_Icc_eq_integral_Ioo
    _ ≤ Real.sqrt L * ‖f‖ := integral_norm_lp_le_sqrt_mul_norm hL f

private lemma norm_value_primitive_le {L : ℝ} (hL : 0 < L) (g : L2Interval L) :
    ‖W12Complex.value (W12Complex.primitive 0 L g)‖ ≤ L * ‖g‖ := by
  have hsq : ‖W12Complex.value (W12Complex.primitive 0 L g)‖ ^ 2 ≤ (L * ‖g‖) ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    have hae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) L),
        ‖W12Complex.value (W12Complex.primitive 0 L g) t‖ ^ 2 ≤ L * ‖g‖ ^ 2 := by
      filter_upwards [W12Complex.value_primitive_ae 0 L g,
        ae_restrict_mem measurableSet_Ioo] with t ht htI
      rw [ht]
      have hbd := norm_intervalIntegral_lp_le hL g (left_mem_Icc.2 hL.le) (Ioo_subset_Icc_self htI)
      have h2 : ‖∫ s in (0 : ℝ)..t, (g : ℝ → ℂ) s‖ ^ 2 ≤ (Real.sqrt L * ‖g‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hbd 2
      rwa [mul_pow, Real.sq_sqrt hL.le] at h2
    calc ∫ t in Ioo (0 : ℝ) L, ‖W12Complex.value (W12Complex.primitive 0 L g) t‖ ^ 2
        ≤ ∫ _ in Ioo (0 : ℝ) L, L * ‖g‖ ^ 2 :=
          integral_mono_ae (Lp.memLp _).norm.integrable_sq
            (integrableOn_const measure_Ioo_lt_top.ne) hae
      _ = (L * ‖g‖) ^ 2 := by
          rw [setIntegral_const, Real.volume_real_Ioo_of_le hL.le, sub_zero, smul_eq_mul]; ring
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hL.le (norm_nonneg g)) hsq

private lemma intervalIntegral_lp_congr_ae {L : ℝ} {f g : ℝ → ℂ}
    (hfg : f =ᵐ[volume.restrict (Ioo 0 L)] g) {a b : ℝ} (ha : a ∈ Icc 0 L) (hb : b ∈ Icc 0 L) :
    ∫ s in a..b, f s = ∫ s in a..b, g s := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hfg, volume.ae_ne 0, volume.ae_ne L]
    with s hs hs0 hsL hmem
  have hsI := (uIoc_subset_uIcc.trans (uIcc_subset_Icc ha hb)) hmem
  exact hs ⟨lt_of_le_of_ne hsI.1 hs0.symm, lt_of_le_of_ne hsI.2 hsL⟩

private lemma intervalIntegral_lp_sub {L : ℝ} (hL : 0 < L) (f g : L2Interval L)
    {a b : ℝ} (ha : a ∈ Icc 0 L) (hb : b ∈ Icc 0 L) :
    ∫ s in a..b, ((f - g : L2Interval L) : ℝ → ℂ) s =
      (∫ s in a..b, (f : ℝ → ℂ) s) - ∫ s in a..b, (g : ℝ → ℂ) s := by
  rw [intervalIntegral_lp_congr_ae (Lp.coeFn_sub f g) ha hb]
  exact intervalIntegral.integral_sub (intervalIntegrable_lp hL f ha hb)
    (intervalIntegrable_lp hL g ha hb)

private lemma intervalIntegral_lp_smul {L : ℝ} (c : ℂ) (f : L2Interval L)
    {a b : ℝ} (ha : a ∈ Icc 0 L) (hb : b ∈ Icc 0 L) :
    ∫ s in a..b, ((c • f : L2Interval L) : ℝ → ℂ) s = c * ∫ s in a..b, (f : ℝ → ℂ) s := by
  rw [intervalIntegral_lp_congr_ae (Lp.coeFn_smul c f) ha hb]
  exact intervalIntegral.integral_const_mul c _

private lemma eq_zero_of_deriv_eq_zero_and_rep_zero {L : ℝ} (hL : 0 < L) (W : H1Interval L)
    (hd : W12Complex.deriv W = 0)
    (h0 : W12Complex.intervalOpenRepresentativeL hL W ⟨0, left_mem_Icc.2 hL.le⟩ = 0) :
    W = 0 := by
  apply W12Complex.intervalRepresentativeL_injective hL
  ext t
  rw [map_zero, ContinuousMap.zero_apply]
  have hftc := W12Complex.integral_deriv_eq_intervalRepresentativeL_sub hL W
    ⟨0, left_mem_Icc.2 hL.le⟩ t
  rw [h0, sub_zero, hd] at hftc
  have hint0 : ∫ s in (0 : ℝ)..t.val, ((0 : L2Interval L) : ℝ → ℂ) s = 0 := by
    rw [intervalIntegral_lp_congr_ae (Lp.coeFn_zero ℂ 2 (volume.restrict (Ioo 0 L)))
      (left_mem_Icc.2 hL.le) t.property]
    exact intervalIntegral.integral_zero
  exact hftc.symm.trans hint0

/-- Averaged boundary-term estimate for `B = conj(∫₀^L q) * (q(L) + m Φ(L))` used in
`Lemma 2.11`. -/
private lemma theta_boundary_norm_le (p : BridgeParameters) (lam : ℝ)
    (ΦH1 : H1ZeroMeanGrad p.L) (θH1 ΨH1 : H1ZeroGrad p.L) (qW : H1Interval p.L)
    (f₇ f₈ : L2Interval p.L)
    (heq7 : ((lam : ℂ) * Complex.I * (p.ρ₃ : ℂ)) • θH1.val + W12Complex.deriv qW +
      (p.m : ℂ) • (ΦH1.deriv + ΨH1.val) = (p.ρ₃ : ℂ) • f₇)
    (heq8 : ((lam : ℂ) * Complex.I * (p.τ : ℂ)) • W12Complex.value qW +
      (p.σ : ℂ) • W12Complex.value qW + θH1.deriv = (p.τ : ℂ) • f₈) :
    ‖starRingEnd ℂ (∫ s in (0 : ℝ)..p.L, (W12Complex.value qW : ℝ → ℂ) s) *
        W12Complex.intervalOpenRepresentativeL p.hL (qW + (p.m : ℂ) • ΦH1.toW12.1)
          ⟨p.L, right_mem_Icc.2 p.hL.le⟩‖ ≤
      ‖W12Complex.value qW‖ ^ 2 + |p.m| * ‖W12Complex.value qW‖ * ‖ΦH1.val‖ +
      p.L * (p.ρ₃ * ‖W12Complex.value qW‖ * ‖f₇‖ + p.ρ₃ * ‖f₈‖ * ‖θH1.val‖ +
        (p.ρ₃ * p.σ / p.τ) * ‖W12Complex.value qW‖ * ‖θH1.val‖ +
        |p.m| * ‖W12Complex.value qW‖ * ‖ΨH1.val‖) := by
  let q := W12Complex.value qW
  let QΦ : H1Interval p.L := qW + (p.m : ℂ) • ΦH1.toW12.1
  let Iq : ℂ := ∫ s in (0 : ℝ)..p.L, (q : ℝ → ℂ) s
  let If8 : ℂ := ∫ s in (0 : ℝ)..p.L, (f₈ : ℝ → ℂ) s
  let B : ℂ := starRingEnd ℂ Iq * W12Complex.intervalOpenRepresentativeL p.hL QΦ
    ⟨p.L, right_mem_Icc.2 p.hL.le⟩
  let E : ℝ := p.L * (p.ρ₃ * ‖q‖ * ‖f₇‖ + p.ρ₃ * ‖f₈‖ * ‖θH1.val‖ +
    (p.ρ₃ * p.σ / p.τ) * ‖q‖ * ‖θH1.val‖ + |p.m| * ‖q‖ * ‖ΨH1.val‖)
  have h0I : (0 : ℝ) ∈ Icc 0 p.L := left_mem_Icc.2 p.hL.le
  have hLI : p.L ∈ Icc 0 p.L := right_mem_Icc.2 p.hL.le
  have hIq_le : ‖Iq‖ ≤ Real.sqrt p.L * ‖q‖ := norm_intervalIntegral_lp_le p.hL q h0I hLI
  have hIf8_le : ‖If8‖ ≤ Real.sqrt p.L * ‖f₈‖ := norm_intervalIntegral_lp_le p.hL f₈ h0I hLI
  have hQΦ_val : W12Complex.value QΦ = q + (p.m : ℂ) • ΦH1.val := by
    rw [H1ZeroMeanGrad.val_def]; dsimp only [QΦ, q]
    rw [← W12Complex.valueL_apply, map_add, map_smul, W12Complex.valueL_apply,
      W12Complex.valueL_apply]
  have hQΦ_sol : W12Complex.deriv QΦ =
      (p.ρ₃ : ℂ) • f₇ - ((lam : ℂ) * Complex.I * (p.ρ₃ : ℂ)) • θH1.val - (p.m : ℂ) • ΨH1.val := by
    have hd : W12Complex.deriv QΦ = W12Complex.deriv qW + (p.m : ℂ) • ΦH1.deriv := by
      simp only [QΦ, W12Complex.deriv_add, W12Complex.deriv_smul, H1ZeroMeanGrad.deriv_def]
    rw [hd]; rw [smul_add] at heq7; rw [← heq7]; abel
  have hθ_int : ∫ s in (0 : ℝ)..p.L, (θH1.deriv : ℝ → ℂ) s = 0 := by
    have htr := (W12Complex.mem_w12ZeroSubmodule_iff_intervalTraceL_eq_zero p.hL θH1.toW12.1).1
      θH1.toW12.2
    rw [W12Complex.intervalOpenTraceL_apply] at htr
    have h0 : W12Complex.intervalOpenRepresentativeL p.hL θH1.toW12.1 ⟨0, h0I⟩ = 0 :=
      congrArg Prod.fst htr
    have hL : W12Complex.intervalOpenRepresentativeL p.hL θH1.toW12.1 ⟨p.L, hLI⟩ = 0 :=
      congrArg Prod.snd htr
    rw [H1ZeroGrad.deriv_def,
      W12Complex.integral_deriv_eq_intervalRepresentativeL_sub p.hL θH1.toW12.1 ⟨0, h0I⟩ ⟨p.L, hLI⟩,
      hL, h0, sub_zero]
  have hIq_eq : ((lam : ℂ) * Complex.I * (p.τ : ℂ)) * Iq = (p.τ : ℂ) * If8 - (p.σ : ℂ) * Iq := by
    have hq_sol : ((lam : ℂ) * Complex.I * (p.τ : ℂ)) • q =
        (p.τ : ℂ) • f₈ - (p.σ : ℂ) • q - θH1.deriv := by rw [← heq8]; abel
    have hint := congrArg (fun g : L2Interval p.L ↦ ∫ s in (0 : ℝ)..p.L, (g : ℝ → ℂ) s) hq_sol
    rw [intervalIntegral_lp_smul _ q h0I hLI, intervalIntegral_lp_sub p.hL _ θH1.deriv h0I hLI,
      intervalIntegral_lp_sub p.hL _ _ h0I hLI, intervalIntegral_lp_smul _ f₈ h0I hLI,
      intervalIntegral_lp_smul _ q h0I hLI, hθ_int, sub_zero] at hint
    exact hint
  have hconj_lam :
      -(((lam : ℂ) * Complex.I * (p.ρ₃ : ℂ)) * starRingEnd ℂ Iq) =
        ((p.ρ₃ / p.τ : ℝ) : ℂ) * starRingEnd ℂ ((p.τ : ℂ) * If8 - (p.σ : ℂ) * Iq) := by
    rw [← hIq_eq, map_mul, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.conj_I]
    have hτC : (p.τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.hτ.ne'
    push_cast; field_simp [hτC]
  have hsub_bd : ‖(p.τ : ℂ) * If8 - (p.σ : ℂ) * Iq‖ ≤
      Real.sqrt p.L * (p.τ * ‖f₈‖ + p.σ * ‖q‖) := by
    have h1 := norm_sub_le ((p.τ : ℂ) * If8) ((p.σ : ℂ) * Iq)
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg p.hτ.le,
      Complex.norm_of_nonneg p.hσ.le] at h1
    linarith only [h1, mul_le_mul_of_nonneg_left hIf8_le p.hτ.le,
      mul_le_mul_of_nonneg_left hIq_le p.hσ.le]
  have hae : ∀ᵐ x ∂volume.restrict (Ioo 0 p.L),
      ‖B‖ ≤ ‖Iq‖ * ‖W12Complex.value QΦ x‖ + E := by
    filter_upwards [W12Complex.value_ae_eq_intervalRepresentativeL p.hL QΦ,
      ae_restrict_mem measurableSet_Ioo] with x hx hxI
    have hxIcc : x ∈ Icc 0 p.L := Ioo_subset_Icc_self hxI
    have hftc := W12Complex.integral_deriv_eq_intervalRepresentativeL_sub p.hL QΦ
      ⟨x, hxIcc⟩ ⟨p.L, hLI⟩
    rw [show W12Complex.intervalOpenRepresentativeL p.hL QΦ ⟨x, hxIcc⟩ = W12Complex.value QΦ x by
        rw [hx, projIcc_of_mem p.hL.le hxIcc],
      hQΦ_sol, intervalIntegral_lp_sub p.hL _ _ hxIcc hLI,
      intervalIntegral_lp_sub p.hL _ _ hxIcc hLI, intervalIntegral_lp_smul _ f₇ hxIcc hLI,
      intervalIntegral_lp_smul _ θH1.val hxIcc hLI,
      intervalIntegral_lp_smul _ ΨH1.val hxIcc hLI] at hftc
    have hB_eq : B = starRingEnd ℂ Iq * W12Complex.value QΦ x +
        (p.ρ₃ : ℂ) * starRingEnd ℂ Iq * (∫ s in x..p.L, (f₇ : ℝ → ℂ) s) +
        ((p.ρ₃ / p.τ : ℝ) : ℂ) * starRingEnd ℂ ((p.τ : ℂ) * If8 - (p.σ : ℂ) * Iq) *
          (∫ s in x..p.L, (θH1.val : ℝ → ℂ) s) -
        (p.m : ℂ) * starRingEnd ℂ Iq * (∫ s in x..p.L, (ΨH1.val : ℝ → ℂ) s) := by
      dsimp only [B]
      linear_combination -starRingEnd ℂ Iq * hftc +
        hconj_lam * (∫ s in x..p.L, (θH1.val : ℝ → ℂ) s)
    have htri : ‖B‖ ≤
        ‖starRingEnd ℂ Iq * W12Complex.value QΦ x‖ +
        ‖(p.ρ₃ : ℂ) * starRingEnd ℂ Iq * (∫ s in x..p.L, (f₇ : ℝ → ℂ) s)‖ +
        ‖((p.ρ₃ / p.τ : ℝ) : ℂ) * starRingEnd ℂ ((p.τ : ℂ) * If8 - (p.σ : ℂ) * Iq) *
          (∫ s in x..p.L, (θH1.val : ℝ → ℂ) s)‖ +
        ‖(p.m : ℂ) * starRingEnd ℂ Iq * (∫ s in x..p.L, (ΨH1.val : ℝ → ℂ) s)‖ := by
      rw [hB_eq]; exact norm_add3_sub_le _ _ _ _
    have hn1 : ‖starRingEnd ℂ Iq * W12Complex.value QΦ x‖ = ‖Iq‖ * ‖W12Complex.value QΦ x‖ := by
      rw [norm_mul, Complex.norm_conj]
    have hn2 : ‖(p.ρ₃ : ℂ) * starRingEnd ℂ Iq * (∫ s in x..p.L, (f₇ : ℝ → ℂ) s)‖ ≤
        p.L * (p.ρ₃ * ‖q‖ * ‖f₇‖) := by
      rw [norm_mul, norm_mul, Complex.norm_of_nonneg p.hρ₃.le, Complex.norm_conj, mul_assoc]
      have hm := mul_le_mul hIq_le (norm_intervalIntegral_lp_le p.hL f₇ hxIcc hLI)
        (norm_nonneg _) (by positivity)
      rw [mul_sqrt_mul_sqrt_eq p.hL.le] at hm
      have hm2 := mul_le_mul_of_nonneg_left hm p.hρ₃.le
      linarith only [hm2]
    have hn3 : ‖((p.ρ₃ / p.τ : ℝ) : ℂ) * starRingEnd ℂ ((p.τ : ℂ) * If8 - (p.σ : ℂ) * Iq) *
          (∫ s in x..p.L, (θH1.val : ℝ → ℂ) s)‖ ≤
        p.L * (p.ρ₃ * ‖f₈‖ * ‖θH1.val‖ + (p.ρ₃ * p.σ / p.τ) * ‖q‖ * ‖θH1.val‖) := by
      rw [norm_mul, norm_mul, Complex.norm_of_nonneg (div_nonneg p.hρ₃.le p.hτ.le),
        Complex.norm_conj, mul_assoc]
      have hm := mul_le_mul hsub_bd (norm_intervalIntegral_lp_le p.hL θH1.val hxIcc hLI)
        (norm_nonneg _) (by have := p.hτ.le; have := p.hσ.le; positivity)
      rw [mul_sqrt_mul_sqrt_eq p.hL.le] at hm
      have hm2 := mul_le_mul_of_nonneg_left hm (div_nonneg p.hρ₃.le p.hτ.le)
      have heq : (p.ρ₃ / p.τ) * (p.L * ((p.τ * ‖f₈‖ + p.σ * ‖q‖) * ‖θH1.val‖)) =
          p.L * (p.ρ₃ * ‖f₈‖ * ‖θH1.val‖ + (p.ρ₃ * p.σ / p.τ) * ‖q‖ * ‖θH1.val‖) := by
        field_simp [p.hτ.ne']
      linarith only [hm2, heq]
    have hn4 : ‖(p.m : ℂ) * starRingEnd ℂ Iq * (∫ s in x..p.L, (ΨH1.val : ℝ → ℂ) s)‖ ≤
        p.L * (|p.m| * ‖q‖ * ‖ΨH1.val‖) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj, mul_assoc]
      have hm := mul_le_mul hIq_le (norm_intervalIntegral_lp_le p.hL ΨH1.val hxIcc hLI)
        (norm_nonneg _) (by positivity)
      rw [mul_sqrt_mul_sqrt_eq p.hL.le] at hm
      have hm2 := mul_le_mul_of_nonneg_left hm (abs_nonneg p.m)
      linarith only [hm2]
    dsimp only [E]; linarith only [htri, hn1, hn2, hn3, hn4]
  have hint_QΦ : IntegrableOn (fun x ↦ ‖W12Complex.value QΦ x‖) (Ioo 0 p.L) volume :=
    ((Lp.memLp (W12Complex.value QΦ)).integrable one_le_two).norm
  have hint_mono := integral_mono_ae (integrableOn_const measure_Ioo_lt_top.ne)
    ((hint_QΦ.const_mul ‖Iq‖).add (integrableOn_const measure_Ioo_lt_top.ne)) hae
  simp only [Pi.add_apply] at hint_mono
  rw [setIntegral_const, Real.volume_real_Ioo_of_le p.hL.le, sub_zero, smul_eq_mul,
    integral_add (hint_QΦ.const_mul ‖Iq‖) (integrableOn_const measure_Ioo_lt_top.ne),
    MeasureTheory.integral_const_mul, setIntegral_const, Real.volume_real_Ioo_of_le p.hL.le,
    sub_zero, smul_eq_mul] at hint_mono
  have hQΦ_norm : ‖W12Complex.value QΦ‖ ≤ ‖q‖ + |p.m| * ‖ΦH1.val‖ := by
    rw [hQΦ_val]
    calc ‖q + (p.m : ℂ) • ΦH1.val‖ ≤ ‖q‖ + ‖(p.m : ℂ) • ΦH1.val‖ := norm_add_le _ _
      _ = ‖q‖ + |p.m| * ‖ΦH1.val‖ := by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have hprod : ‖Iq‖ * (∫ x in Ioo (0 : ℝ) p.L, ‖W12Complex.value QΦ x‖) ≤
      p.L * (‖q‖ ^ 2 + |p.m| * ‖q‖ * ‖ΦH1.val‖) := by
    have h1 := mul_le_mul hIq_le
      ((integral_norm_lp_le_sqrt_mul_norm p.hL (W12Complex.value QΦ)).trans
        (mul_le_mul_of_nonneg_left hQΦ_norm (Real.sqrt_nonneg p.L)))
      (integral_nonneg fun _ ↦ norm_nonneg _) (by positivity)
    rw [mul_sqrt_mul_sqrt_eq p.hL.le] at h1
    linarith only [h1]
  exact le_of_mul_le_mul_left (by linarith only [hint_mono, hprod]) p.hL

end CoreHelpers

/-! ### Shared Core Resolvent Estimates (Reused by $\mathcal{A}_1$ and $\mathcal{A}_2$) -/

section SharedCoreEstimates

/-- Shared cable-slope resolvent estimate (`Lemma 2.10`, `eq. (57)`),
derived purely from resolvent equations (1)–(2) and the cable-dissipation bound for `1 ≤ |lam|`. -/
theorem shared_estimate_ux_1 (p : BridgeParameters) {K : ℝ} (hK : 0 < K) :
    ∃ C > 0,
      ∀ (lam : ℝ), 1 ≤ |lam| →
      ∀ (NU NF : ℝ), 0 ≤ NU → 0 ≤ NF →
      ∀ (u φ vH1 : H1ZeroMeanGrad p.L) (uxH1 : H1ZeroGrad p.L)
        (f₁ : H1ZeroMeanGrad p.L) (f₂ : L2Interval p.L),
        uxH1.val = u.deriv →
        (((lam : ℂ) * Complex.I) • u - vH1 = f₁) →
        (((lam : ℂ) * Complex.I * (p.ρ : ℂ)) • vH1.val - (p.α : ℂ) • uxH1.deriv -
          (p.β : ℂ) • (φ.val - u.val) + (p.γ : ℂ) • vH1.val = (p.ρ : ℂ) • f₂) →
        ‖vH1.val‖ ≤ K * NU →
        ‖u.val‖ ≤ K * NU →
        ‖φ.val‖ ≤ K * NU →
        ‖f₁.val‖ ≤ K * NF →
        ‖f₂‖ ≤ K * NF →
        p.γ * ‖vH1.val‖ ^ 2 ≤ NU * NF →
        ‖u.deriv‖ ^ 2 ≤ C * (NU * NF + ‖vH1.val‖ * ‖φ.val‖) := by
  let C : ℝ :=
    (p.ρ / p.γ + 2 * p.ρ * K ^ 2 + p.β * K ^ 2 + p.γ / (4 * p.β) + p.β) / p.α
  have hC : 0 < C := by
    have := p.hρ; have := p.hγ; have := p.hβ; have := p.hα; positivity
  refine ⟨C, hC, fun lam hlam NU NF hNU hNF u φ vH1 uxH1 f₁ f₂ hux heq1 heq2
    hv_le hu_le hφ_le hf₁_le hf₂_le hv_diss ↦ ?_⟩
  have hlam_ne : lam ≠ 0 := abs_pos.mp (lt_of_lt_of_le zero_lt_one hlam)
  have hli_ne : (lam : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hlam_ne) Complex.I_ne_zero
  have hli_inv_norm : ‖((lam : ℂ) * Complex.I)⁻¹‖ ≤ 1 := by
    rw [norm_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    exact inv_le_one_of_one_le₀ hlam
  have hu1 : ((lam : ℂ) * Complex.I) • u.val = vH1.val + f₁.val := by
    have h := congrArg H1ZeroMeanGrad.val heq1
    simp only [H1ZeroMeanGrad.val_sub, H1ZeroMeanGrad.val_smul] at h
    rw [← h]; abel
  have hu_sol : u.val = ((lam : ℂ) * Complex.I)⁻¹ • (vH1.val + f₁.val) := by
    have h := congrArg (fun w : L2Interval p.L ↦ ((lam : ℂ) * Complex.I)⁻¹ • w) hu1
    simpa only [smul_smul, inv_mul_cancel₀ hli_ne, one_smul] using h
  have hinner := congrArg (fun w : L2Interval p.L ↦ ⟪w, u.val⟫_ℂ) heq2
  simp only [inner_add_left, inner_sub_left, inner_smul_left, Complex.conj_ofReal] at hinner
  rw [conj_i_mul_real_inner, hu1, inner_add_right, inner_self_eq_ofReal_norm_sq,
    ibp_zeroGrad_zeroMean uxH1 u, hux, inner_self_eq_ofReal_norm_sq,
    inner_self_eq_ofReal_norm_sq] at hinner
  have hφu : ⟪φ.val, u.val⟫_ℂ =
      ((lam : ℂ) * Complex.I)⁻¹ * (⟪φ.val, vH1.val⟫_ℂ + ⟪φ.val, f₁.val⟫_ℂ) := by
    rw [hu_sol, inner_smul_right, inner_add_right]
  rw [hφu] at hinner
  have hre := congrArg Complex.re hinner
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, neg_zero] at hre
  have h_id : p.α * ‖u.deriv‖ ^ 2 + p.β * ‖u.val‖ ^ 2 =
      p.ρ * ‖vH1.val‖ ^ 2 + ((p.ρ : ℂ) * ⟪vH1.val, f₁.val⟫_ℂ).re +
      ((p.β : ℂ) * ((lam : ℂ) * Complex.I)⁻¹ * ⟪φ.val, vH1.val⟫_ℂ).re +
      ((p.β : ℂ) * ((lam : ℂ) * Complex.I)⁻¹ * ⟪φ.val, f₁.val⟫_ℂ).re -
      ((p.γ : ℂ) * ⟪vH1.val, u.val⟫_ℂ).re + ((p.ρ : ℂ) * ⟪f₂, u.val⟫_ℂ).re := by
    have hmul : ((p.β : ℂ) * ((lam : ℂ) * Complex.I)⁻¹ * ⟪φ.val, vH1.val⟫_ℂ).re +
        ((p.β : ℂ) * ((lam : ℂ) * Complex.I)⁻¹ * ⟪φ.val, f₁.val⟫_ℂ).re =
        ((p.β : ℂ) * (((lam : ℂ) * Complex.I)⁻¹ *
          (⟪φ.val, vH1.val⟫_ℂ + ⟪φ.val, f₁.val⟫_ℂ))).re := by
      rw [← Complex.add_re]; congr 1; ring
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at hmul ⊢
    linarith only [hre, hmul]
  have ht1 : p.ρ * ‖vH1.val‖ ^ 2 ≤ (p.ρ / p.γ) * (NU * NF) :=
    scaled_diss_le p.hρ.le p.hγ hv_diss
  have ht2 : ((p.ρ : ℂ) * ⟪vH1.val, f₁.val⟫_ℂ).re ≤ p.ρ * K ^ 2 * (NU * NF) := by
    have h1 := real_re_mul_inner_le p.hρ.le vH1.val f₁.val
    have h2 := prod_le_sq_mul (norm_nonneg _) hK.le hNU hv_le hf₁_le
    nlinarith only [h1, h2, p.hρ.le]
  have ht3 : ((p.β : ℂ) * ((lam : ℂ) * Complex.I)⁻¹ * ⟪φ.val, vH1.val⟫_ℂ).re ≤
      p.β * (‖vH1.val‖ * ‖φ.val‖) := by
    have h1 := re_mul_inner_le ((p.β : ℂ) * ((lam : ℂ) * Complex.I)⁻¹) φ.val vH1.val
    rw [norm_mul, Complex.norm_of_nonneg p.hβ.le] at h1
    have h2 : p.β * ‖((lam : ℂ) * Complex.I)⁻¹‖ ≤ p.β := by nlinarith only [hli_inv_norm, p.hβ.le]
    have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg (norm_nonneg φ.val) (norm_nonneg vH1.val))
    linarith only [h1, h3]
  have ht4 : ((p.β : ℂ) * ((lam : ℂ) * Complex.I)⁻¹ * ⟪φ.val, f₁.val⟫_ℂ).re ≤
      p.β * K ^ 2 * (NU * NF) := by
    have h1 := re_mul_inner_le ((p.β : ℂ) * ((lam : ℂ) * Complex.I)⁻¹) φ.val f₁.val
    rw [norm_mul, Complex.norm_of_nonneg p.hβ.le] at h1
    have h2 := prod_le_sq_mul (norm_nonneg _) hK.le hNU hφ_le hf₁_le
    have h3 : p.β * ‖((lam : ℂ) * Complex.I)⁻¹‖ ≤ p.β := by nlinarith only [hli_inv_norm, p.hβ.le]
    have h4 := mul_le_mul h3 h2 (mul_nonneg (norm_nonneg _) (norm_nonneg _)) p.hβ.le
    linarith only [h1, h4]
  have ht5 : -((p.γ : ℂ) * ⟪vH1.val, u.val⟫_ℂ).re ≤
      p.β * ‖u.val‖ ^ 2 + (p.γ / (4 * p.β)) * (NU * NF) := by
    have h1 := neg_real_re_mul_inner_le p.hγ.le vH1.val u.val
    have hy := young_mul (a := ‖u.val‖) (b := p.γ * ‖vH1.val‖) p.hβ
    have h2 : (1 / (4 * p.β)) * (p.γ * ‖vH1.val‖) ^ 2 =
        (p.γ / (4 * p.β)) * (p.γ * ‖vH1.val‖ ^ 2) := by field_simp [p.hβ.ne']
    have h3 : (p.γ / (4 * p.β)) * (p.γ * ‖vH1.val‖ ^ 2) ≤ (p.γ / (4 * p.β)) * (NU * NF) :=
      mul_le_mul_of_nonneg_left hv_diss (by have := p.hγ; have := p.hβ; positivity)
    linarith only [h1, hy, h2, h3]
  have ht6 : ((p.ρ : ℂ) * ⟪f₂, u.val⟫_ℂ).re ≤ p.ρ * K ^ 2 * (NU * NF) := by
    have h1 := real_re_mul_inner_le p.hρ.le f₂ u.val
    have h2 := prod_le_sq_mul (norm_nonneg _) hK.le hNU hu_le hf₂_le
    nlinarith only [h1, h2, p.hρ.le]
  have hαC : p.α * C =
      p.ρ / p.γ + 2 * p.ρ * K ^ 2 + p.β * K ^ 2 + p.γ / (4 * p.β) + p.β := by
    dsimp only [C]; field_simp [p.hα.ne']
  have hnn1 : 0 ≤ NU * NF := mul_nonneg hNU hNF
  have hnn2 : 0 ≤ ‖vH1.val‖ * ‖φ.val‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hc1 : 0 ≤ p.ρ / p.γ + 2 * p.ρ * K ^ 2 + p.β * K ^ 2 + p.γ / (4 * p.β) := by
    have := p.hρ; have := p.hγ; have := p.hβ; positivity
  exact le_of_mul_le_mul_left (by nlinarith only [h_id, ht1, ht2, ht3, ht4, ht5, ht6, hαC,
    hnn1, hnn2, hc1, p.hβ.le]) p.hα

/-- Shared temperature resolvent estimate (`Lemma 2.11`, `eq. (62)`),
derived purely from resolvent equations (7)–(8) and the heat-flux dissipation bound; valid for
every `lam : ℝ`. -/
theorem shared_estimate_theta_1 (p : BridgeParameters) {K : ℝ} (hK : 0 < K) :
    ∃ C > 0,
      ∀ (lam : ℝ) (NU NF : ℝ), 0 ≤ NU → 0 ≤ NF →
      ∀ (ΦH1 : H1ZeroMeanGrad p.L) (θH1 ΨH1 : H1ZeroGrad p.L) (qW : H1Interval p.L)
        (f₇ f₈ : L2Interval p.L),
        (((lam : ℂ) * Complex.I * (p.ρ₃ : ℂ)) • θH1.val + W12Complex.deriv qW +
          (p.m : ℂ) • (ΦH1.deriv + ΨH1.val) = (p.ρ₃ : ℂ) • f₇) →
        (((lam : ℂ) * Complex.I * (p.τ : ℂ)) • W12Complex.value qW +
          (p.σ : ℂ) • W12Complex.value qW + θH1.deriv = (p.τ : ℂ) • f₈) →
        ‖θH1.val‖ ≤ K * NU →
        ‖W12Complex.value qW‖ ≤ K * NU →
        ‖f₇‖ ≤ K * NF →
        ‖f₈‖ ≤ K * NF →
        p.σ * ‖W12Complex.value qW‖ ^ 2 ≤ NU * NF →
        ‖θH1.val‖ ^ 2 ≤ C * (NU * NF + ‖W12Complex.value qW‖ * ‖ΨH1.val‖ +
          ‖W12Complex.value qW‖ * ‖ΦH1.val‖) := by
  let C : ℝ := 2 * (4 * p.τ * p.L * K ^ 2 + 2 * (p.τ / (p.ρ₃ * p.σ)) + 2 * p.σ * p.L ^ 2 +
    2 * (p.τ * |p.m| * p.L / p.ρ₃) + 2 * (p.τ * |p.m| / p.ρ₃))
  have hC : 0 < C := by
    have := p.hτ; have := p.hL; have := p.hρ₃; have := p.hσ; positivity
  refine ⟨C, hC, fun lam NU NF hNU hNF ΦH1 θH1 ΨH1 qW f₇ f₈ heq7 heq8
    hθ_le hq_le hf₇_le hf₈_le hq_diss ↦ ?_⟩
  let q := W12Complex.value qW
  let Pq : H1Interval p.L := W12Complex.primitive 0 p.L q
  let Pf8 : H1Interval p.L := W12Complex.primitive 0 p.L f₈
  let QΦ : H1Interval p.L := qW + (p.m : ℂ) • ΦH1.toW12.1
  let Iq : ℂ := ∫ s in (0 : ℝ)..p.L, (q : ℝ → ℂ) s
  let B : ℂ := starRingEnd ℂ Iq * W12Complex.intervalOpenRepresentativeL p.hL QΦ
    ⟨p.L, right_mem_Icc.2 p.hL.le⟩
  have h0I : (0 : ℝ) ∈ Icc 0 p.L := left_mem_Icc.2 p.hL.le
  have hLI : p.L ∈ Icc 0 p.L := right_mem_Icc.2 p.hL.le
  have hθ0 : W12Complex.intervalOpenRepresentativeL p.hL θH1.toW12.1 ⟨0, h0I⟩ = 0 :=
    congrArg Prod.fst ((W12Complex.mem_w12ZeroSubmodule_iff_intervalTraceL_eq_zero p.hL
      θH1.toW12.1).1 θH1.toW12.2)
  have hW_eq : ((lam : ℂ) * Complex.I * (p.τ : ℂ)) • W12Complex.value Pq +
      (p.σ : ℂ) • W12Complex.value Pq + θH1.val = (p.τ : ℂ) • W12Complex.value Pf8 := by
    let W : H1Interval p.L :=
      ((lam : ℂ) * Complex.I * (p.τ : ℂ)) • Pq + (p.σ : ℂ) • Pq + θH1.toW12.1 - (p.τ : ℂ) • Pf8
    have hWd : W12Complex.deriv W = 0 := by
      simp only [W, W12Complex.deriv_sub, W12Complex.deriv_add, W12Complex.deriv_smul,
        Pq, Pf8, W12Complex.deriv_primitive, ← H1ZeroGrad.deriv_def, q, heq8, sub_self]
    have hW0 : W12Complex.intervalOpenRepresentativeL p.hL W ⟨0, h0I⟩ = 0 := by
      simp only [W, map_sub, map_add, map_smul, ContinuousMap.sub_apply, ContinuousMap.add_apply,
        ContinuousMap.smul_apply, Pq, Pf8, W12Complex.intervalRepresentativeL_primitive,
        intervalIntegral.integral_same, hθ0, smul_zero, add_zero, sub_self]
    have hval := congrArg (W12Complex.valueL (mu := volume) (Omega := intervalOpen 0 p.L))
      (eq_zero_of_deriv_eq_zero_and_rep_zero p.hL W hWd hW0)
    simp only [W, map_sub, map_add, map_smul, map_zero, W12Complex.valueL_apply,
      ← H1ZeroGrad.val_def] at hval
    exact sub_eq_zero.mp hval
  have hQΦ_val : W12Complex.value QΦ = q + (p.m : ℂ) • ΦH1.val := by
    rw [H1ZeroMeanGrad.val_def]; dsimp only [QΦ, q]
    rw [← W12Complex.valueL_apply, map_add, map_smul, W12Complex.valueL_apply,
      W12Complex.valueL_apply]
  have hθ_sol : ((lam : ℂ) * Complex.I * (p.ρ₃ : ℂ)) • θH1.val =
      (p.ρ₃ : ℂ) • f₇ - W12Complex.deriv QΦ - (p.m : ℂ) • ΨH1.val := by
    have hd : W12Complex.deriv QΦ = W12Complex.deriv qW + (p.m : ℂ) • ΦH1.deriv := by
      simp only [QΦ, W12Complex.deriv_add, W12Complex.deriv_smul, H1ZeroMeanGrad.deriv_def]
    rw [hd]; rw [smul_add] at heq7; rw [← heq7]; abel
  have hinner := congrArg (fun w : L2Interval p.L ↦ ⟪w, θH1.val⟫_ℂ) hW_eq
  simp only [inner_add_left, inner_smul_left, Complex.conj_ofReal] at hinner
  have hR1 : starRingEnd ℂ ((lam : ℂ) * Complex.I * (p.τ : ℂ)) *
        ⟪W12Complex.value Pq, θH1.val⟫_ℂ =
      -(p.τ : ℂ) * ⟪W12Complex.value Pq, f₇⟫_ℂ + ((p.τ / p.ρ₃ : ℝ) : ℂ) * B -
      ((p.τ / p.ρ₃ : ℝ) : ℂ) * ((‖q‖ ^ 2 : ℝ) : ℂ) -
      ((p.τ * p.m / p.ρ₃ : ℝ) : ℂ) * ⟪q, ΦH1.val⟫_ℂ +
      ((p.τ * p.m / p.ρ₃ : ℝ) : ℂ) * ⟪W12Complex.value Pq, ΨH1.val⟫_ℂ := by
    have hρ₃C : (p.ρ₃ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.hρ₃.ne'
    have hstep1 : starRingEnd ℂ ((lam : ℂ) * Complex.I * (p.τ : ℂ)) *
          ⟪W12Complex.value Pq, θH1.val⟫_ℂ =
        -((p.τ / p.ρ₃ : ℝ) : ℂ) *
          ⟪W12Complex.value Pq, ((lam : ℂ) * Complex.I * (p.ρ₃ : ℂ)) • θH1.val⟫_ℂ := by
      rw [conj_i_mul_real_inner, inner_smul_right, inner_smul_right]
      push_cast; field_simp [hρ₃C]
    have hibp := W12Complex.inner_deriv_value_add_inner_value_deriv p.hL Pq QΦ
    have hPq0 : W12Complex.intervalOpenRepresentativeL p.hL Pq ⟨0, h0I⟩ = 0 := by
      rw [W12Complex.intervalRepresentativeL_primitive, intervalIntegral.integral_same]
    have hPqL : W12Complex.intervalOpenRepresentativeL p.hL Pq ⟨p.L, hLI⟩ = Iq := by
      rw [W12Complex.intervalRepresentativeL_primitive]
    rw [hPq0, hPqL, map_zero, zero_mul, sub_zero, W12Complex.deriv_primitive, hQΦ_val,
      inner_add_right, inner_self_eq_ofReal_norm_sq, inner_smul_right] at hibp
    have hvd : ⟪W12Complex.value Pq, W12Complex.deriv QΦ⟫_ℂ =
        B - ((‖q‖ ^ 2 : ℝ) : ℂ) - (p.m : ℂ) * ⟪q, ΦH1.val⟫_ℂ := by
      dsimp only [B]; linear_combination hibp
    rw [hstep1, hθ_sol, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right, hvd]
    push_cast; field_simp [hρ₃C]; ring
  rw [hR1, inner_self_eq_ofReal_norm_sq] at hinner
  have hre := congrArg Complex.re hinner
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, neg_zero] at hre
  have hθ_eq : ‖θH1.val‖ ^ 2 =
      ((p.τ : ℂ) * ⟪W12Complex.value Pf8, θH1.val⟫_ℂ).re -
      ((p.σ : ℂ) * ⟪W12Complex.value Pq, θH1.val⟫_ℂ).re +
      ((p.τ : ℂ) * ⟪W12Complex.value Pq, f₇⟫_ℂ).re -
      (((p.τ / p.ρ₃ : ℝ) : ℂ) * B).re +
      (p.τ / p.ρ₃) * ‖q‖ ^ 2 +
      (((p.τ * p.m / p.ρ₃ : ℝ) : ℂ) * ⟪q, ΦH1.val⟫_ℂ).re -
      (((p.τ * p.m / p.ρ₃ : ℝ) : ℂ) * ⟪W12Complex.value Pq, ΨH1.val⟫_ℂ).re := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre ⊢
    linarith only [hre]
  have hPq_norm : ‖W12Complex.value Pq‖ ≤ p.L * ‖q‖ := norm_value_primitive_le p.hL q
  have hPf8_norm : ‖W12Complex.value Pf8‖ ≤ p.L * ‖f₈‖ := norm_value_primitive_le p.hL f₈
  have hq_diss_scaled : (p.τ / p.ρ₃) * ‖q‖ ^ 2 ≤ (p.τ / (p.ρ₃ * p.σ)) * (NU * NF) := by
    have h := scaled_diss_le (div_nonneg p.hτ.le p.hρ₃.le) p.hσ hq_diss
    rwa [div_div] at h
  have hqf7 : ‖q‖ * ‖f₇‖ ≤ K ^ 2 * (NU * NF) :=
    prod_le_sq_mul (norm_nonneg _) hK.le hNU hq_le hf₇_le
  have hf8θ : ‖f₈‖ * ‖θH1.val‖ ≤ K ^ 2 * (NU * NF) := by
    rw [mul_comm]; exact prod_le_sq_mul (norm_nonneg _) hK.le hNU hθ_le hf₈_le
  have hs1 : ((p.τ : ℂ) * ⟪W12Complex.value Pf8, θH1.val⟫_ℂ).re ≤
      p.τ * p.L * K ^ 2 * (NU * NF) := by
    have h1 := real_re_mul_inner_le p.hτ.le (W12Complex.value Pf8) θH1.val
    have h2 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hPf8_norm (norm_nonneg θH1.val)) p.hτ.le
    have h3 := mul_le_mul_of_nonneg_left hf8θ (mul_nonneg p.hτ.le p.hL.le)
    linarith only [h1, h2, h3]
  have hs2 : -((p.σ : ℂ) * ⟪W12Complex.value Pq, θH1.val⟫_ℂ).re ≤
      p.σ * p.L * ‖q‖ * ‖θH1.val‖ := by
    have h1 := neg_real_re_mul_inner_le p.hσ.le (W12Complex.value Pq) θH1.val
    have h2 := mul_le_mul_of_nonneg_right hPq_norm (norm_nonneg θH1.val)
    nlinarith only [h1, h2, p.hσ.le]
  have hs3 : ((p.τ : ℂ) * ⟪W12Complex.value Pq, f₇⟫_ℂ).re ≤ p.τ * p.L * K ^ 2 * (NU * NF) := by
    have h1 := real_re_mul_inner_le p.hτ.le (W12Complex.value Pq) f₇
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPq_norm (norm_nonneg f₇))
      p.hτ.le
    have h3 := mul_le_mul_of_nonneg_left hqf7 (mul_nonneg p.hτ.le p.hL.le)
    linarith only [h1, h2, h3]
  have hs4 : -(((p.τ / p.ρ₃ : ℝ) : ℂ) * B).re ≤ (p.τ / p.ρ₃) * ‖B‖ := by
    have h1 : -(((p.τ / p.ρ₃ : ℝ) : ℂ) * B).re ≤ ‖((p.τ / p.ρ₃ : ℝ) : ℂ) * B‖ := by
      simpa only [← Complex.neg_re, norm_neg] using
        Complex.re_le_norm (-(((p.τ / p.ρ₃ : ℝ) : ℂ) * B))
    rwa [norm_mul, Complex.norm_of_nonneg (div_nonneg p.hτ.le p.hρ₃.le)] at h1
  have hs6 : (((p.τ * p.m / p.ρ₃ : ℝ) : ℂ) * ⟪q, ΦH1.val⟫_ℂ).re ≤
      (p.τ * |p.m| / p.ρ₃) * (‖q‖ * ‖ΦH1.val‖) := by
    have h1 := re_mul_inner_le ((p.τ * p.m / p.ρ₃ : ℝ) : ℂ) q ΦH1.val
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos p.hτ,
      abs_of_pos p.hρ₃] at h1
  have hs7 : -(((p.τ * p.m / p.ρ₃ : ℝ) : ℂ) * ⟪W12Complex.value Pq, ΨH1.val⟫_ℂ).re ≤
      (p.τ * |p.m| * p.L / p.ρ₃) * (‖q‖ * ‖ΨH1.val‖) := by
    have h1 := neg_re_mul_inner_le ((p.τ * p.m / p.ρ₃ : ℝ) : ℂ) (W12Complex.value Pq) ΨH1.val
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos p.hτ,
      abs_of_pos p.hρ₃] at h1
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPq_norm (norm_nonneg ΨH1.val))
      (by have := p.hτ; have := p.hρ₃; positivity : 0 ≤ p.τ * |p.m| / p.ρ₃)
    have h3 : p.τ * |p.m| / p.ρ₃ * (p.L * ‖q‖ * ‖ΨH1.val‖) =
        (p.τ * |p.m| * p.L / p.ρ₃) * (‖q‖ * ‖ΨH1.val‖) := by ring
    linarith only [h1, h2, h3]
  have hB_scaled : (p.τ / p.ρ₃) * ‖B‖ ≤
      (p.τ / (p.ρ₃ * p.σ)) * (NU * NF) + (p.τ * |p.m| / p.ρ₃) * (‖q‖ * ‖ΦH1.val‖) +
      2 * p.τ * p.L * K ^ 2 * (NU * NF) + p.σ * p.L * ‖q‖ * ‖θH1.val‖ +
      (p.τ * |p.m| * p.L / p.ρ₃) * (‖q‖ * ‖ΨH1.val‖) := by
    have hB := mul_le_mul_of_nonneg_left
      (theta_boundary_norm_le p lam ΦH1 θH1 ΨH1 qW f₇ f₈ heq7 heq8) (div_nonneg p.hτ.le p.hρ₃.le)
    have hlin : (p.τ / p.ρ₃) * (‖q‖ ^ 2 + |p.m| * ‖q‖ * ‖ΦH1.val‖ +
          p.L * (p.ρ₃ * ‖q‖ * ‖f₇‖ + p.ρ₃ * ‖f₈‖ * ‖θH1.val‖ +
            (p.ρ₃ * p.σ / p.τ) * ‖q‖ * ‖θH1.val‖ + |p.m| * ‖q‖ * ‖ΨH1.val‖)) =
        (p.τ / p.ρ₃) * ‖q‖ ^ 2 + (p.τ * |p.m| / p.ρ₃) * (‖q‖ * ‖ΦH1.val‖) +
        p.τ * p.L * (‖q‖ * ‖f₇‖) + p.τ * p.L * (‖f₈‖ * ‖θH1.val‖) +
        p.σ * p.L * ‖q‖ * ‖θH1.val‖ + (p.τ * |p.m| * p.L / p.ρ₃) * (‖q‖ * ‖ΨH1.val‖) := by
      field_simp [p.hρ₃.ne', p.hτ.ne']; ring
    rw [hlin] at hB
    have hτL : 0 ≤ p.τ * p.L := mul_nonneg p.hτ.le p.hL.le
    linarith only [hB, hq_diss_scaled, mul_le_mul_of_nonneg_left hqf7 hτL,
      mul_le_mul_of_nonneg_left hf8θ hτL]
  have hy_qθ : 2 * p.σ * p.L * ‖q‖ * ‖θH1.val‖ ≤
      (1 / 2) * ‖θH1.val‖ ^ 2 + 2 * p.σ * p.L ^ 2 * (NU * NF) := by
    have hy := young_mul (a := ‖θH1.val‖) (b := 2 * p.σ * p.L * ‖q‖) (δ := 1 / 2) (by norm_num)
    have h1 : (1 / (4 * (1 / 2 : ℝ))) * (2 * p.σ * p.L * ‖q‖) ^ 2 =
        2 * p.σ * p.L ^ 2 * (p.σ * ‖q‖ ^ 2) := by ring
    have h2 : 2 * p.σ * p.L ^ 2 * (p.σ * ‖q‖ ^ 2) ≤ 2 * p.σ * p.L ^ 2 * (NU * NF) :=
      mul_le_mul_of_nonneg_left hq_diss (by have := p.hσ.le; positivity)
    linarith only [hy, h1, h2]
  have hhalf : (1 / 2) * ‖θH1.val‖ ^ 2 ≤
      (4 * p.τ * p.L * K ^ 2 + 2 * (p.τ / (p.ρ₃ * p.σ)) + 2 * p.σ * p.L ^ 2) * (NU * NF) +
      (2 * (p.τ * |p.m| * p.L / p.ρ₃)) * (‖q‖ * ‖ΨH1.val‖) +
      (2 * (p.τ * |p.m| / p.ρ₃)) * (‖q‖ * ‖ΦH1.val‖) := by
    linarith only [hθ_eq, hs1, hs2, hs3, hs4, hs6, hs7, hB_scaled, hq_diss_scaled, hy_qθ]
  have hnn_uf : 0 ≤ NU * NF := mul_nonneg hNU hNF
  have hnn_qΨ : 0 ≤ ‖q‖ * ‖ΨH1.val‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hnn_qΦ : 0 ≤ ‖q‖ * ‖ΦH1.val‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have ha1 : 0 ≤ 4 * p.τ * p.L * K ^ 2 + 2 * (p.τ / (p.ρ₃ * p.σ)) + 2 * p.σ * p.L ^ 2 := by
    have := p.hτ; have := p.hL; have := p.hρ₃; have := p.hσ; positivity
  have ha2 : 0 ≤ 2 * (p.τ * |p.m| * p.L / p.ρ₃) := by
    have := p.hτ; have := p.hL; have := p.hρ₃; positivity
  have ha3 : 0 ≤ 2 * (p.τ * |p.m| / p.ρ₃) := by
    have := p.hτ; have := p.hρ₃; positivity
  dsimp only [C]
  nlinarith only [hhalf, hnn_uf, hnn_qΨ, hnn_qΦ, ha1, ha2, ha3]

/-- Shared second temperature estimate (`Lemma 2.11`, `eq. (63)`):
for every `ε > 0` there exists `C > 0` (independent of `lam, U, F`) such that
`‖θ‖² ≤ ε * NU² + C * NF²` for every `lam : ℝ`. -/
theorem shared_estimate_theta_2 (p : BridgeParameters) {K : ℝ} (hK : 0 < K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0,
      ∀ (lam : ℝ) (NU NF : ℝ), 0 ≤ NU → 0 ≤ NF →
      ∀ (ΦH1 : H1ZeroMeanGrad p.L) (θH1 ΨH1 : H1ZeroGrad p.L) (qW : H1Interval p.L)
        (f₇ f₈ : L2Interval p.L),
        (((lam : ℂ) * Complex.I * (p.ρ₃ : ℂ)) • θH1.val + W12Complex.deriv qW +
          (p.m : ℂ) • (ΦH1.deriv + ΨH1.val) = (p.ρ₃ : ℂ) • f₇) →
        (((lam : ℂ) * Complex.I * (p.τ : ℂ)) • W12Complex.value qW +
          (p.σ : ℂ) • W12Complex.value qW + θH1.deriv = (p.τ : ℂ) • f₈) →
        ‖θH1.val‖ ≤ K * NU →
        ‖W12Complex.value qW‖ ≤ K * NU →
        ‖ΨH1.val‖ ≤ K * NU →
        ‖ΦH1.val‖ ≤ K * NU →
        ‖f₇‖ ≤ K * NF →
        ‖f₈‖ ≤ K * NF →
        p.σ * ‖W12Complex.value qW‖ ^ 2 ≤ NU * NF →
        ‖θH1.val‖ ^ 2 ≤ ε * NU ^ 2 + C * NF ^ 2 := by
  obtain ⟨Cθ, hCθ, hθ1⟩ := shared_estimate_theta_1 p hK
  let C : ℝ := Cθ ^ 2 / (4 * (ε / 3)) + 2 * ((Cθ ^ 2 * K ^ 2 * p.σ⁻¹) ^ 2 / (8 * (ε / 3) ^ 3))
  have hC : 0 < C := by have := p.hσ; positivity
  refine ⟨C, hC, fun lam NU NF hNU hNF ΦH1 θH1 ΨH1 qW f₇ f₈ heq7 heq8
    hθ_le hq_le hΨ_le hΦ_le hf₇_le hf₈_le hq_diss ↦ ?_⟩
  have hb := hθ1 lam NU NF hNU hNF ΦH1 θH1 ΨH1 qW f₇ f₈ heq7 heq8
    hθ_le hq_le hf₇_le hf₈_le hq_diss
  have hq_sq : ‖W12Complex.value qW‖ ^ 2 ≤ p.σ⁻¹ * (NU * NF) := by
    have h := mul_le_mul_of_nonneg_left hq_diss (inv_nonneg.mpr p.hσ.le)
    rwa [← mul_assoc, inv_mul_cancel₀ p.hσ.ne', one_mul] at h
  have hε3 : 0 < ε / 3 := by positivity
  have h1 := absorb_uf (c := Cθ) (NU := NU) (NF := NF) hε3
  have h2 := absorb_diss_prod hCθ.le hε3 (norm_nonneg _) hq_sq hΨ_le
  have h3 := absorb_diss_prod hCθ.le hε3 (norm_nonneg _) hq_sq hΦ_le
  dsimp only [C]; linarith only [hb, h1, h2, h3]

/-- Shared shear-strain resolvent estimate (`Lemma 2.12`, repaired
`eq. (69)` with `|lam|⁻¹`), derived purely from resolvent equations (3), (4),
(5), (7), (8) and the heat-flux dissipation bound for every `lam ≠ 0`. -/
theorem shared_estimate_varphix_1 (p : BridgeParameters) {K : ℝ} (hK : 0 < K) :
    ∃ C > 0,
      ∀ (lam : ℝ), lam ≠ 0 →
      ∀ (NU NF : ℝ), 0 ≤ NU → 0 ≤ NF →
      ∀ (u φ ΦH1 : H1ZeroMeanGrad p.L) (ψ φxH1 θH1 ΨH1 : H1ZeroGrad p.L)
        (qW : H1Interval p.L) (f₃ : H1ZeroMeanGrad p.L) (f₅ : H1ZeroGrad p.L)
        (f₄ f₇ f₈ : L2Interval p.L),
        φxH1.val = φ.deriv →
        (((lam : ℂ) * Complex.I) • φ - ΦH1 = f₃) →
        (((lam : ℂ) * Complex.I * (p.ρ₁ : ℂ)) • ΦH1.val -
          (p.κ : ℂ) • (φxH1.deriv + ψ.deriv) + (p.β : ℂ) • (φ.val - u.val) +
          (p.m : ℂ) • θH1.deriv = (p.ρ₁ : ℂ) • f₄) →
        (((lam : ℂ) * Complex.I) • ψ - ΨH1 = f₅) →
        (((lam : ℂ) * Complex.I * (p.ρ₃ : ℂ)) • θH1.val + W12Complex.deriv qW +
          (p.m : ℂ) • (ΦH1.deriv + ΨH1.val) = (p.ρ₃ : ℂ) • f₇) →
        (((lam : ℂ) * Complex.I * (p.τ : ℂ)) • W12Complex.value qW +
          (p.σ : ℂ) • W12Complex.value qW + θH1.deriv = (p.τ : ℂ) • f₈) →
        ‖φ.deriv + ψ.val‖ ≤ K * NU →
        ‖θH1.val‖ ≤ K * NU →
        ‖W12Complex.value qW‖ ≤ K * NU →
        ‖f₃.deriv‖ ≤ K * NF →
        ‖f₄‖ ≤ K * NF →
        ‖f₅.val‖ ≤ K * NF →
        ‖f₇‖ ≤ K * NF →
        ‖f₈‖ ≤ K * NF →
        p.σ * ‖W12Complex.value qW‖ ^ 2 ≤ NU * NF →
        ‖φ.deriv + ψ.val‖ ^ 2 ≤ C * (NU * NF + |lam|⁻¹ * (NU * NF) +
          ‖W12Complex.value qW‖ * ‖ΨH1.val‖ + ‖W12Complex.value qW‖ * ‖ΦH1.val‖ +
          |lam|⁻¹ * (‖W12Complex.value qW‖ * ‖φ.val - u.val‖)) := by
  obtain ⟨Cθ, hCθ, hθ_est⟩ := shared_estimate_theta_1 p hK
  have hm_pos : 0 < |p.m| := abs_pos.mpr p.hm
  let A_uf : ℝ := p.τ / (p.κ * p.σ)
  let A_iuf : ℝ := (2 + p.ρ₃ / |p.m| + p.τ / p.κ + p.ρ₁ / (p.κ * |p.m|)) * K ^ 2 + 1 / p.κ
  let A_qΦ : ℝ := p.ρ₁ / (p.κ * |p.m|)
  let A_qφu : ℝ := p.β / (p.κ * |p.m|)
  let A_θ : ℝ := p.ρ₃ ^ 2 / (2 * p.m ^ 2)
  let C : ℝ := 2 * (A_uf + A_iuf + A_qΦ + A_qφu + A_θ * Cθ)
  have hC : 0 < C := by
    have := p.hτ; have := p.hκ; have := p.hσ; have := p.hρ₃; have := p.hρ₁; have := p.hβ
    have hm2 : 0 < p.m ^ 2 := sq_pos_of_ne_zero p.hm
    dsimp only [C, A_uf, A_iuf, A_qΦ, A_qφu, A_θ]; positivity
  refine ⟨C, hC, fun lam hlam NU NF hNU hNF u φ ΦH1 ψ φxH1 θH1 ΨH1 qW f₃ f₅ f₄ f₇ f₈
    hφx heq3 heq4 heq5 heq7 heq8 hφψ_le hθ_le hq_le hf₃d_le hf₄_le hf₅_le hf₇_le hf₈_le
    hq_diss ↦ ?_⟩
  let q := W12Complex.value qW
  let z := φ.deriv + ψ.val
  have hlam_pos : 0 < |lam| := abs_pos.mpr hlam
  have hΦd : ΦH1.deriv = ((lam : ℂ) * Complex.I) • φ.deriv - f₃.deriv := by
    have h := congrArg H1ZeroMeanGrad.deriv heq3
    simp only [H1ZeroMeanGrad.deriv_sub, H1ZeroMeanGrad.deriv_smul] at h; rw [← h]; abel
  have hΨv : ΨH1.val = ((lam : ℂ) * Complex.I) • ψ.val - f₅.val := by
    have h := congrArg H1ZeroGrad.val heq5
    simp only [H1ZeroGrad.val_sub, H1ZeroGrad.val_smul] at h; rw [← h]; abel
  have hcomb : ((lam : ℂ) * Complex.I * (p.ρ₃ : ℂ)) • θH1.val + W12Complex.deriv qW +
      ((lam : ℂ) * Complex.I * (p.m : ℂ)) • z =
      (p.m : ℂ) • (f₃.deriv + f₅.val) + (p.ρ₃ : ℂ) • f₇ := by
    have hsub := heq7; rw [hΦd, hΨv] at hsub
    have hlin : (p.m : ℂ) • ((((lam : ℂ) * Complex.I) • φ.deriv - f₃.deriv) +
        (((lam : ℂ) * Complex.I) • ψ.val - f₅.val)) =
        ((lam : ℂ) * Complex.I * (p.m : ℂ)) • z - (p.m : ℂ) • (f₃.deriv + f₅.val) := by
      dsimp only [z]
      rw [show (((lam : ℂ) * Complex.I) • φ.deriv - f₃.deriv) +
          (((lam : ℂ) * Complex.I) • ψ.val - f₅.val) =
          ((lam : ℂ) * Complex.I) • (φ.deriv + ψ.val) - (f₃.deriv + f₅.val) by
        rw [smul_add]; abel, smul_sub, smul_smul, mul_comm (p.m : ℂ)]
    rw [hlin] at hsub; rw [← hsub]; abel
  have hinner := congrArg (fun w : L2Interval p.L ↦ ⟪w, z⟫_ℂ) hcomb
  simp only [inner_add_left, inner_smul_left, Complex.conj_ofReal] at hinner
  have hibp : ⟪W12Complex.deriv qW, z⟫_ℂ = -⟪q, φxH1.deriv + ψ.deriv⟫_ℂ := by
    rw [show z = (φxH1 + ψ).val by rw [H1ZeroGrad.val_add, hφx],
      ibp_w12_zeroGrad qW (φxH1 + ψ), H1ZeroGrad.deriv_add]
  have hκ_eq : (p.κ : ℂ) • (φxH1.deriv + ψ.deriv) =
      ((lam : ℂ) * Complex.I * (p.ρ₁ : ℂ)) • ΦH1.val + (p.β : ℂ) • (φ.val - u.val) +
      (p.m : ℂ) • θH1.deriv - (p.ρ₁ : ℂ) • f₄ := by rw [← heq4]; abel
  have hθd_eq : θH1.deriv = (p.τ : ℂ) • f₈ - ((lam : ℂ) * Complex.I * (p.τ : ℂ)) • q -
      (p.σ : ℂ) • q := by rw [← heq8]; abel
  have hR4_eq : ⟪q, φxH1.deriv + ψ.deriv⟫_ℂ =
      ((p.κ⁻¹ : ℝ) : ℂ) * (((lam : ℂ) * Complex.I * (p.ρ₁ : ℂ)) * ⟪q, ΦH1.val⟫_ℂ +
        (p.β : ℂ) * ⟪q, φ.val - u.val⟫_ℂ + (p.m : ℂ) * (p.τ : ℂ) * ⟪q, f₈⟫_ℂ -
        (p.m : ℂ) * ((lam : ℂ) * Complex.I * (p.τ : ℂ)) * ⟪q, q⟫_ℂ -
        (p.m : ℂ) * (p.σ : ℂ) * ⟪q, q⟫_ℂ - (p.ρ₁ : ℂ) * ⟪q, f₄⟫_ℂ) := by
    have h1 := congrArg (fun w : L2Interval p.L ↦ ⟪q, w⟫_ℂ) hκ_eq
    rw [hθd_eq, inner_smul_right] at h1
    have h2 : (p.κ : ℂ) * ⟪q, φxH1.deriv + ψ.deriv⟫_ℂ =
        ((lam : ℂ) * Complex.I * (p.ρ₁ : ℂ)) * ⟪q, ΦH1.val⟫_ℂ +
        (p.β : ℂ) * ⟪q, φ.val - u.val⟫_ℂ + (p.m : ℂ) * (p.τ : ℂ) * ⟪q, f₈⟫_ℂ -
        (p.m : ℂ) * ((lam : ℂ) * Complex.I * (p.τ : ℂ)) * ⟪q, q⟫_ℂ -
        (p.m : ℂ) * (p.σ : ℂ) * ⟪q, q⟫_ℂ - (p.ρ₁ : ℂ) * ⟪q, f₄⟫_ℂ := by
      rw [h1]; simp only [inner_sub_right, inner_add_right, inner_smul_right]; ring
    calc ⟪q, φxH1.deriv + ψ.deriv⟫_ℂ
        = ((p.κ⁻¹ : ℝ) : ℂ) * ((p.κ : ℂ) * ⟪q, φxH1.deriv + ψ.deriv⟫_ℂ) := by
          rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ p.hκ.ne',
            Complex.ofReal_one, one_mul]
      _ = _ := by rw [h2]
  rw [hibp, inner_self_eq_ofReal_norm_sq] at hinner
  have hmain_eq : starRingEnd ℂ ((lam : ℂ) * Complex.I * (p.m : ℂ)) * ((‖z‖ ^ 2 : ℝ) : ℂ) =
      (p.m : ℂ) * (⟪f₃.deriv, z⟫_ℂ + ⟪f₅.val, z⟫_ℂ) + (p.ρ₃ : ℂ) * ⟪f₇, z⟫_ℂ -
      starRingEnd ℂ ((lam : ℂ) * Complex.I * (p.ρ₃ : ℂ)) * ⟪θH1.val, z⟫_ℂ +
      ⟪q, φxH1.deriv + ψ.deriv⟫_ℂ := by linear_combination hinner
  have hlhs_norm : ‖starRingEnd ℂ ((lam : ℂ) * Complex.I * (p.m : ℂ)) * ((‖z‖ ^ 2 : ℝ) : ℂ)‖ =
      |lam| * |p.m| * ‖z‖ ^ 2 := by
    rw [norm_mul, Complex.norm_conj, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Complex.norm_I, Complex.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, Real.norm_eq_abs,
      mul_one]
  have hR4_norm : ‖⟪q, φxH1.deriv + ψ.deriv⟫_ℂ‖ ≤
      p.κ⁻¹ * (|lam| * p.ρ₁ * (‖q‖ * ‖ΦH1.val‖) + p.β * (‖q‖ * ‖φ.val - u.val‖) +
        |p.m| * p.τ * (‖q‖ * ‖f₈‖) + |lam| * |p.m| * p.τ * ‖q‖ ^ 2 +
        |p.m| * p.σ * ‖q‖ ^ 2 + p.ρ₁ * (‖q‖ * ‖f₄‖)) := by
    rw [hR4_eq, norm_mul, Complex.norm_of_nonneg (inv_nonneg.mpr p.hκ.le)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr p.hκ.le)
    have htri := norm_add3_sub3_le
      (((lam : ℂ) * Complex.I * (p.ρ₁ : ℂ)) * ⟪q, ΦH1.val⟫_ℂ)
      ((p.β : ℂ) * ⟪q, φ.val - u.val⟫_ℂ) ((p.m : ℂ) * (p.τ : ℂ) * ⟪q, f₈⟫_ℂ)
      ((p.m : ℂ) * ((lam : ℂ) * Complex.I * (p.τ : ℂ)) * ⟪q, q⟫_ℂ)
      ((p.m : ℂ) * (p.σ : ℂ) * ⟪q, q⟫_ℂ) ((p.ρ₁ : ℂ) * ⟪q, f₄⟫_ℂ)
    have ha : ‖((lam : ℂ) * Complex.I * (p.ρ₁ : ℂ)) * ⟪q, ΦH1.val⟫_ℂ‖ ≤
        |lam| * p.ρ₁ * (‖q‖ * ‖ΦH1.val‖) := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
        mul_one, Complex.norm_of_nonneg p.hρ₁.le]
      exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by have := p.hρ₁.le; positivity)
    have hb : ‖(p.β : ℂ) * ⟪q, φ.val - u.val⟫_ℂ‖ ≤ p.β * (‖q‖ * ‖φ.val - u.val‖) := by
      rw [norm_mul, Complex.norm_of_nonneg p.hβ.le]
      exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) p.hβ.le
    have hc : ‖(p.m : ℂ) * (p.τ : ℂ) * ⟪q, f₈⟫_ℂ‖ ≤ |p.m| * p.τ * (‖q‖ * ‖f₈‖) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_of_nonneg p.hτ.le]
      exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by have := p.hτ.le; positivity)
    have hd : ‖(p.m : ℂ) * ((lam : ℂ) * Complex.I * (p.τ : ℂ)) * ⟪q, q⟫_ℂ‖ =
        |lam| * |p.m| * p.τ * ‖q‖ ^ 2 := by
      rw [inner_self_eq_ofReal_norm_sq, norm_mul, norm_mul, norm_mul, norm_mul,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Complex.norm_I,
        Complex.norm_of_nonneg p.hτ.le, Complex.norm_of_nonneg (sq_nonneg _)]; ring
    have he : ‖(p.m : ℂ) * (p.σ : ℂ) * ⟪q, q⟫_ℂ‖ = |p.m| * p.σ * ‖q‖ ^ 2 := by
      rw [inner_self_eq_ofReal_norm_sq, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_of_nonneg p.hσ.le, Complex.norm_of_nonneg (sq_nonneg _)]
    have hf : ‖(p.ρ₁ : ℂ) * ⟪q, f₄⟫_ℂ‖ ≤ p.ρ₁ * (‖q‖ * ‖f₄‖) := by
      rw [norm_mul, Complex.norm_of_nonneg p.hρ₁.le]
      exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) p.hρ₁.le
    linarith only [htri, ha, hb, hc, hd, he, hf]
  have hnorm_le : |lam| * |p.m| * ‖z‖ ^ 2 ≤
      |p.m| * (‖f₃.deriv‖ * ‖z‖ + ‖f₅.val‖ * ‖z‖) + p.ρ₃ * (‖f₇‖ * ‖z‖) +
      |lam| * p.ρ₃ * (‖θH1.val‖ * ‖z‖) + ‖⟪q, φxH1.deriv + ψ.deriv⟫_ℂ‖ := by
    rw [← hlhs_norm, hmain_eq]
    have ht1 : ‖(p.m : ℂ) * (⟪f₃.deriv, z⟫_ℂ + ⟪f₅.val, z⟫_ℂ)‖ ≤
        |p.m| * (‖f₃.deriv‖ * ‖z‖ + ‖f₅.val‖ * ‖z‖) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      exact (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
    have ht2 : ‖(p.ρ₃ : ℂ) * ⟪f₇, z⟫_ℂ‖ ≤ p.ρ₃ * (‖f₇‖ * ‖z‖) := by
      rw [norm_mul, Complex.norm_of_nonneg p.hρ₃.le]
      exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) p.hρ₃.le
    have ht3 : ‖starRingEnd ℂ ((lam : ℂ) * Complex.I * (p.ρ₃ : ℂ)) * ⟪θH1.val, z⟫_ℂ‖ ≤
        |lam| * p.ρ₃ * (‖θH1.val‖ * ‖z‖) := by
      rw [norm_mul, Complex.norm_conj, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_I, mul_one, Complex.norm_of_nonneg p.hρ₃.le]
      exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by have := p.hρ₃.le; positivity)
    have htri : ∀ a b c d : ℂ, ‖a + b - c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := fun a b c d ↦ by
      linarith only [norm_add_le (a + b - c) d, norm_sub_le (a + b) c, norm_add_le a b]
    exact (htri _ _ _ _).trans (by linarith only [ht1, ht2, ht3])
  have hmul_div : ‖z‖ ^ 2 ≤
      A_uf * (NU * NF) + A_iuf * (|lam|⁻¹ * (NU * NF)) +
      (p.ρ₃ / |p.m|) * (‖θH1.val‖ * ‖z‖) + A_qΦ * (‖q‖ * ‖ΦH1.val‖) +
      A_qφu * (|lam|⁻¹ * (‖q‖ * ‖φ.val - u.val‖)) := by
    have h1 : ‖f₃.deriv‖ * ‖z‖ ≤ K ^ 2 * (NU * NF) := by
      rw [mul_comm]; exact prod_le_sq_mul (norm_nonneg _) hK.le hNU hφψ_le hf₃d_le
    have h1b : ‖f₅.val‖ * ‖z‖ ≤ K ^ 2 * (NU * NF) := by
      rw [mul_comm]; exact prod_le_sq_mul (norm_nonneg _) hK.le hNU hφψ_le hf₅_le
    have h2 : ‖f₇‖ * ‖z‖ ≤ K ^ 2 * (NU * NF) := by
      rw [mul_comm]; exact prod_le_sq_mul (norm_nonneg _) hK.le hNU hφψ_le hf₇_le
    have h3 : ‖q‖ * ‖f₈‖ ≤ K ^ 2 * (NU * NF) :=
      prod_le_sq_mul (norm_nonneg _) hK.le hNU hq_le hf₈_le
    have h4 : ‖q‖ * ‖f₄‖ ≤ K ^ 2 * (NU * NF) :=
      prod_le_sq_mul (norm_nonneg _) hK.le hNU hq_le hf₄_le
    have h5 : ‖q‖ ^ 2 ≤ (1 / p.σ) * (NU * NF) := by
      simpa only [one_mul] using scaled_diss_le zero_le_one p.hσ hq_diss
    have hlm_pos : 0 < |lam| * |p.m| := mul_pos hlam_pos hm_pos
    have hexp : |lam| * |p.m| * (A_uf * (NU * NF) + A_iuf * (|lam|⁻¹ * (NU * NF)) +
          (p.ρ₃ / |p.m|) * (‖θH1.val‖ * ‖z‖) + A_qΦ * (‖q‖ * ‖ΦH1.val‖) +
          A_qφu * (|lam|⁻¹ * (‖q‖ * ‖φ.val - u.val‖))) =
        |p.m| * (2 * K ^ 2 * (NU * NF)) + p.ρ₃ * (K ^ 2 * (NU * NF)) +
        |lam| * p.ρ₃ * (‖θH1.val‖ * ‖z‖) +
        p.κ⁻¹ * (|lam| * p.ρ₁ * (‖q‖ * ‖ΦH1.val‖) + p.β * (‖q‖ * ‖φ.val - u.val‖) +
          |p.m| * p.τ * (K ^ 2 * (NU * NF)) +
          |lam| * |p.m| * p.τ * ((1 / p.σ) * (NU * NF)) +
          |p.m| * (NU * NF) + p.ρ₁ * (K ^ 2 * (NU * NF))) := by
      dsimp only [A_uf, A_iuf, A_qΦ, A_qφu]
      field_simp [hlam_pos.ne', hm_pos.ne', p.hκ.ne', p.hσ.ne']; ring
    have hinner_bd : |lam| * p.ρ₁ * (‖q‖ * ‖ΦH1.val‖) + p.β * (‖q‖ * ‖φ.val - u.val‖) +
        |p.m| * p.τ * (‖q‖ * ‖f₈‖) + |lam| * |p.m| * p.τ * ‖q‖ ^ 2 +
        |p.m| * p.σ * ‖q‖ ^ 2 + p.ρ₁ * (‖q‖ * ‖f₄‖) ≤
        |lam| * p.ρ₁ * (‖q‖ * ‖ΦH1.val‖) + p.β * (‖q‖ * ‖φ.val - u.val‖) +
        |p.m| * p.τ * (K ^ 2 * (NU * NF)) +
        |lam| * |p.m| * p.τ * ((1 / p.σ) * (NU * NF)) +
        |p.m| * (NU * NF) + p.ρ₁ * (K ^ 2 * (NU * NF)) := by
      have hmσ : |p.m| * p.σ * ‖q‖ ^ 2 ≤ |p.m| * (NU * NF) := by
        have h := mul_le_mul_of_nonneg_left hq_diss (abs_nonneg p.m); linarith only [h]
      linarith only [hmσ, mul_le_mul_of_nonneg_left h3 (mul_nonneg (abs_nonneg p.m) p.hτ.le),
        mul_le_mul_of_nonneg_left h5 (mul_nonneg (mul_nonneg hlam_pos.le (abs_nonneg p.m)) p.hτ.le),
        mul_le_mul_of_nonneg_left h4 p.hρ₁.le]
    have hR4' := hR4_norm.trans (mul_le_mul_of_nonneg_left hinner_bd (inv_nonneg.mpr p.hκ.le))
    have hm1 := mul_le_mul_of_nonneg_left (show ‖f₃.deriv‖ * ‖z‖ + ‖f₅.val‖ * ‖z‖ ≤
      2 * K ^ 2 * (NU * NF) by linarith only [h1, h1b]) (abs_nonneg p.m)
    exact le_of_mul_le_mul_left
      (by linarith only [hnorm_le, hR4', hm1, mul_le_mul_of_nonneg_left h2 p.hρ₃.le, hexp]) hlm_pos
  have hy_θz : (p.ρ₃ / |p.m|) * (‖θH1.val‖ * ‖z‖) ≤ (1 / 2) * ‖z‖ ^ 2 + A_θ * ‖θH1.val‖ ^ 2 := by
    have hy := young_mul (a := ‖z‖) (b := (p.ρ₃ / |p.m|) * ‖θH1.val‖) (δ := 1 / 2) (by norm_num)
    have hs : (1 / (4 * (1 / 2 : ℝ))) * ((p.ρ₃ / |p.m|) * ‖θH1.val‖) ^ 2 =
        A_θ * ‖θH1.val‖ ^ 2 := by dsimp only [A_θ]; rw [mul_pow, div_pow, sq_abs]; ring
    linarith only [hy, hs]
  have hθ_bd := hθ_est lam NU NF hNU hNF ΦH1 θH1 ΨH1 qW f₇ f₈ heq7 heq8
    hθ_le hq_le hf₇_le hf₈_le hq_diss
  have hAθ_nn : 0 ≤ A_θ := by dsimp only [A_θ]; positivity
  have hhalf : (1 / 2) * ‖z‖ ^ 2 ≤
      (A_uf + A_θ * Cθ) * (NU * NF) + A_iuf * (|lam|⁻¹ * (NU * NF)) +
      (A_θ * Cθ) * (‖q‖ * ‖ΨH1.val‖) + (A_qΦ + A_θ * Cθ) * (‖q‖ * ‖ΦH1.val‖) +
      A_qφu * (|lam|⁻¹ * (‖q‖ * ‖φ.val - u.val‖)) := by
    linarith only [hmul_div, hy_θz, mul_le_mul_of_nonneg_left hθ_bd hAθ_nn]
  have hnn1 : 0 ≤ NU * NF := mul_nonneg hNU hNF
  have hnn2 : 0 ≤ |lam|⁻¹ * (NU * NF) := mul_nonneg (inv_nonneg.mpr hlam_pos.le) hnn1
  have hnn3 : 0 ≤ ‖q‖ * ‖ΨH1.val‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hnn4 : 0 ≤ ‖q‖ * ‖ΦH1.val‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hnn5 : 0 ≤ |lam|⁻¹ * (‖q‖ * ‖φ.val - u.val‖) :=
    mul_nonneg (inv_nonneg.mpr hlam_pos.le) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hc1 : 0 ≤ A_uf := by dsimp only [A_uf]; have := p.hτ; have := p.hκ; have := p.hσ; positivity
  have hc2 : 0 ≤ A_iuf := by
    dsimp only [A_iuf]; have := p.hρ₃; have := p.hτ; have := p.hκ; have := p.hρ₁; positivity
  have hc3 : 0 ≤ A_qΦ := by dsimp only [A_qΦ]; have := p.hρ₁; have := p.hκ; positivity
  have hc4 : 0 ≤ A_qφu := by dsimp only [A_qφu]; have := p.hβ; have := p.hκ; positivity
  have hc5 : 0 ≤ A_θ * Cθ := mul_nonneg hAθ_nn hCθ.le
  dsimp only [C]
  nlinarith only [hhalf, hnn1, hnn2, hnn3, hnn4, hnn5, hc1, hc2, hc3, hc4, hc5]

/-- Shared relative-displacement resolvent estimate (`Lemma 2.13`,
`eq. (76)`), derived purely from resolvent equations (1)–(3) and the
cable-dissipation bound; valid for every `lam : ℝ`. -/
theorem shared_estimate_varphi_sub_u_1 (p : BridgeParameters) {K : ℝ} (hK : 0 < K) :
    ∃ C > 0,
      ∀ (lam : ℝ) (NU NF : ℝ), 0 ≤ NU → 0 ≤ NF →
      ∀ (u φ vH1 ΦH1 : H1ZeroMeanGrad p.L) (uxH1 : H1ZeroGrad p.L)
        (f₁ f₃ : H1ZeroMeanGrad p.L) (f₂ : L2Interval p.L),
        uxH1.val = u.deriv →
        (((lam : ℂ) * Complex.I) • u - vH1 = f₁) →
        (((lam : ℂ) * Complex.I * (p.ρ : ℂ)) • vH1.val - (p.α : ℂ) • uxH1.deriv -
          (p.β : ℂ) • (φ.val - u.val) + (p.γ : ℂ) • vH1.val = (p.ρ : ℂ) • f₂) →
        (((lam : ℂ) * Complex.I) • φ - ΦH1 = f₃) →
        ‖vH1.val‖ ≤ K * NU →
        ‖φ.val - u.val‖ ≤ K * NU →
        ‖f₁.val‖ ≤ K * NF →
        ‖f₂‖ ≤ K * NF →
        ‖f₃.val‖ ≤ K * NF →
        p.γ * ‖vH1.val‖ ^ 2 ≤ NU * NF →
        ‖φ.val - u.val‖ ^ 2 ≤ C * (NU * NF + ‖vH1.val‖ * ‖ΦH1.val‖ +
          ‖vH1.val‖ * ‖φ.val‖ + ‖u.deriv‖ * ‖φ.deriv‖) := by
  let C : ℝ := 2 * (p.ρ / p.γ + 3 * p.ρ * K ^ 2 + p.γ / (2 * p.β) + p.ρ + p.α) / p.β
  have hC : 0 < C := by
    have := p.hρ; have := p.hγ; have := p.hβ; have := p.hα; positivity
  refine ⟨C, hC, fun lam NU NF hNU hNF u φ vH1 ΦH1 uxH1 f₁ f₃ f₂ hux heq1 heq2 heq3
    hv_le hφu_le hf₁_le hf₂_le hf₃_le hv_diss ↦ ?_⟩
  have hdiff : ((lam : ℂ) * Complex.I) • (φ.val - u.val) =
      ΦH1.val - vH1.val + (f₃.val - f₁.val) := by
    have h1 := congrArg H1ZeroMeanGrad.val heq1
    have h3 := congrArg H1ZeroMeanGrad.val heq3
    simp only [H1ZeroMeanGrad.val_sub, H1ZeroMeanGrad.val_smul] at h1 h3
    rw [smul_sub, show ((lam : ℂ) * Complex.I) • φ.val = ΦH1.val + f₃.val by rw [← h3]; abel,
      show ((lam : ℂ) * Complex.I) • u.val = vH1.val + f₁.val by rw [← h1]; abel]; abel
  have hinner := congrArg (fun w : L2Interval p.L ↦ ⟪w, φ.val - u.val⟫_ℂ) heq2
  simp only [inner_add_left, inner_sub_left, inner_smul_left, Complex.conj_ofReal] at hinner
  have hibp : ⟪uxH1.deriv, φ.val - u.val⟫_ℂ =
      -⟪u.deriv, φ.deriv⟫_ℂ + ((‖u.deriv‖ ^ 2 : ℝ) : ℂ) := by
    rw [← H1ZeroMeanGrad.val_sub, ibp_zeroGrad_zeroMean uxH1 (φ - u), hux,
      H1ZeroMeanGrad.deriv_sub, inner_sub_right, inner_self_eq_ofReal_norm_sq]; ring
  rw [conj_i_mul_real_inner, hdiff, inner_add_right, inner_sub_right,
    inner_self_eq_ofReal_norm_sq, hibp, ← inner_sub_left, inner_self_eq_ofReal_norm_sq] at hinner
  have hre := congrArg Complex.re hinner
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, neg_zero] at hre
  have h_id : p.β * ‖φ.val - u.val‖ ^ 2 + p.α * ‖u.deriv‖ ^ 2 =
      -((p.ρ : ℂ) * ⟪vH1.val, ΦH1.val⟫_ℂ).re + p.ρ * ‖vH1.val‖ ^ 2 -
      ((p.ρ : ℂ) * ⟪vH1.val, f₃.val - f₁.val⟫_ℂ).re +
      ((p.α : ℂ) * ⟪u.deriv, φ.deriv⟫_ℂ).re +
      ((p.γ : ℂ) * ⟪vH1.val, φ.val - u.val⟫_ℂ).re -
      ((p.ρ : ℂ) * ⟪f₂, φ.val - u.val⟫_ℂ).re := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre ⊢
    linarith only [hre]
  have ht1 := neg_real_re_mul_inner_le p.hρ.le vH1.val ΦH1.val
  have ht2 : p.ρ * ‖vH1.val‖ ^ 2 ≤ (p.ρ / p.γ) * (NU * NF) :=
    scaled_diss_le p.hρ.le p.hγ hv_diss
  have ht3 : -((p.ρ : ℂ) * ⟪vH1.val, f₃.val - f₁.val⟫_ℂ).re ≤ 2 * p.ρ * K ^ 2 * (NU * NF) := by
    have h1 := neg_real_re_mul_inner_le p.hρ.le vH1.val (f₃.val - f₁.val)
    have h2 : ‖f₃.val - f₁.val‖ ≤ 2 * (K * NF) :=
      (norm_sub_le _ _).trans (by linarith only [hf₃_le, hf₁_le])
    have h3 := mul_le_mul hv_le h2 (norm_nonneg _) (mul_nonneg hK.le hNU)
    nlinarith only [h1, h3, p.hρ.le]
  have ht4 := real_re_mul_inner_le p.hα.le u.deriv φ.deriv
  have ht5 : ((p.γ : ℂ) * ⟪vH1.val, φ.val - u.val⟫_ℂ).re ≤
      (p.β / 2) * ‖φ.val - u.val‖ ^ 2 + (p.γ / (2 * p.β)) * (NU * NF) := by
    have h1 := real_re_mul_inner_le p.hγ.le vH1.val (φ.val - u.val)
    have hy := young_mul (a := ‖φ.val - u.val‖) (b := p.γ * ‖vH1.val‖) (δ := p.β / 2)
      (by have := p.hβ; positivity)
    have h2 : (1 / (4 * (p.β / 2))) * (p.γ * ‖vH1.val‖) ^ 2 =
        (p.γ / (2 * p.β)) * (p.γ * ‖vH1.val‖ ^ 2) := by field_simp [p.hβ.ne']; ring
    have h3 : (p.γ / (2 * p.β)) * (p.γ * ‖vH1.val‖ ^ 2) ≤ (p.γ / (2 * p.β)) * (NU * NF) :=
      mul_le_mul_of_nonneg_left hv_diss (by have := p.hγ; have := p.hβ; positivity)
    linarith only [h1, hy, h2, h3]
  have ht6 : -((p.ρ : ℂ) * ⟪f₂, φ.val - u.val⟫_ℂ).re ≤ p.ρ * K ^ 2 * (NU * NF) := by
    have h1 := neg_real_re_mul_inner_le p.hρ.le f₂ (φ.val - u.val)
    have h2 := prod_le_sq_mul (norm_nonneg _) hK.le hNU hφu_le hf₂_le
    nlinarith only [h1, h2, p.hρ.le]
  have hβC : (p.β / 2) * C = p.ρ / p.γ + 3 * p.ρ * K ^ 2 + p.γ / (2 * p.β) + p.ρ + p.α := by
    dsimp only [C]; field_simp [p.hβ.ne']
  have hnn_u : 0 ≤ p.α * ‖u.deriv‖ ^ 2 := mul_nonneg p.hα.le (sq_nonneg _)
  have hnn1 : 0 ≤ NU * NF := mul_nonneg hNU hNF
  have hnn2 : 0 ≤ ‖vH1.val‖ * ‖ΦH1.val‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hnn3 : 0 ≤ ‖vH1.val‖ * ‖φ.val‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hnn4 : 0 ≤ ‖u.deriv‖ * ‖φ.deriv‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hc1 : 0 ≤ p.ρ / p.γ + 3 * p.ρ * K ^ 2 + p.γ / (2 * p.β) := by
    have := p.hρ; have := p.hγ; have := p.hβ; positivity
  exact le_of_mul_le_mul_left (by
    rw [← mul_assoc, hβC]
    nlinarith only [h_id, ht1, ht2, ht3, ht4, ht5, ht6, hnn_u, hnn1, hnn2, hnn3, hnn4,
      hc1, p.hρ.le, p.hα.le]) (by have := p.hβ; positivity)

/-- Shared deck-velocity resolvent estimate (`Lemma 2.14`, `eq. (79)`),
derived purely from resolvent equations (3)–(4); valid for every `lam : ℝ`. -/
theorem shared_estimate_Phi_1 (p : BridgeParameters) {K : ℝ} (hK : 0 < K) :
    ∃ C > 0,
      ∀ (lam : ℝ) (NU NF : ℝ), 0 ≤ NU → 0 ≤ NF →
      ∀ (u φ ΦH1 : H1ZeroMeanGrad p.L) (ψ φxH1 θH1 : H1ZeroGrad p.L)
        (f₃ : H1ZeroMeanGrad p.L) (f₄ : L2Interval p.L),
        φxH1.val = φ.deriv →
        (((lam : ℂ) * Complex.I) • φ - ΦH1 = f₃) →
        (((lam : ℂ) * Complex.I * (p.ρ₁ : ℂ)) • ΦH1.val -
          (p.κ : ℂ) • (φxH1.deriv + ψ.deriv) + (p.β : ℂ) • (φ.val - u.val) +
          (p.m : ℂ) • θH1.deriv = (p.ρ₁ : ℂ) • f₄) →
        ‖ΦH1.val‖ ≤ K * NU →
        ‖φ.val‖ ≤ K * NU →
        ‖f₃.val‖ ≤ K * NF →
        ‖f₄‖ ≤ K * NF →
        ‖ΦH1.val‖ ^ 2 ≤ C * (NU * NF + ‖φ.deriv + ψ.val‖ * ‖φ.deriv‖ +
          ‖φ.val - u.val‖ * ‖φ.val‖ + ‖θH1.val‖ * ‖φ.deriv‖) := by
  let C : ℝ := (2 * p.ρ₁ * K ^ 2 + p.κ + p.β + |p.m|) / p.ρ₁
  have hC : 0 < C := by have := p.hρ₁; have := p.hκ; have := p.hβ; positivity
  refine ⟨C, hC, fun lam NU NF hNU hNF u φ ΦH1 ψ φxH1 θH1 f₃ f₄ hφx heq3 heq4
    hΦ_le hφ_le hf₃_le hf₄_le ↦ ?_⟩
  have hφ3 : ((lam : ℂ) * Complex.I) • φ.val = ΦH1.val + f₃.val := by
    have h := congrArg H1ZeroMeanGrad.val heq3
    simp only [H1ZeroMeanGrad.val_sub, H1ZeroMeanGrad.val_smul] at h; rw [← h]; abel
  have hinner := congrArg (fun w : L2Interval p.L ↦ ⟪w, φ.val⟫_ℂ) heq4
  simp only [inner_add_left, inner_sub_left, inner_smul_left, Complex.conj_ofReal] at hinner
  have hibp1 : ⟪φxH1.deriv, φ.val⟫_ℂ + ⟪ψ.deriv, φ.val⟫_ℂ = -⟪φ.deriv + ψ.val, φ.deriv⟫_ℂ := by
    rw [← inner_add_left, ← H1ZeroGrad.deriv_add, ibp_zeroGrad_zeroMean (φxH1 + ψ) φ,
      H1ZeroGrad.val_add, hφx]
  rw [conj_i_mul_real_inner, hφ3, inner_add_right, inner_self_eq_ofReal_norm_sq, hibp1,
    ← inner_sub_left, ibp_zeroGrad_zeroMean θH1 φ] at hinner
  have hre := congrArg Complex.re hinner
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, neg_zero] at hre
  have h_id : p.ρ₁ * ‖ΦH1.val‖ ^ 2 =
      -((p.ρ₁ : ℂ) * ⟪ΦH1.val, f₃.val⟫_ℂ).re +
      ((p.κ : ℂ) * ⟪φ.deriv + ψ.val, φ.deriv⟫_ℂ).re +
      ((p.β : ℂ) * ⟪φ.val - u.val, φ.val⟫_ℂ).re -
      ((p.m : ℂ) * ⟪θH1.val, φ.deriv⟫_ℂ).re -
      ((p.ρ₁ : ℂ) * ⟪f₄, φ.val⟫_ℂ).re := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre ⊢
    linarith only [hre]
  have ht1 : -((p.ρ₁ : ℂ) * ⟪ΦH1.val, f₃.val⟫_ℂ).re ≤ p.ρ₁ * K ^ 2 * (NU * NF) := by
    have h1 := neg_real_re_mul_inner_le p.hρ₁.le ΦH1.val f₃.val
    have h2 := prod_le_sq_mul (norm_nonneg _) hK.le hNU hΦ_le hf₃_le
    nlinarith only [h1, h2, p.hρ₁.le]
  have ht2 := real_re_mul_inner_le p.hκ.le (φ.deriv + ψ.val) φ.deriv
  have ht3 := real_re_mul_inner_le p.hβ.le (φ.val - u.val) φ.val
  have ht4 : -((p.m : ℂ) * ⟪θH1.val, φ.deriv⟫_ℂ).re ≤ |p.m| * (‖θH1.val‖ * ‖φ.deriv‖) := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using
      neg_re_mul_inner_le (p.m : ℂ) θH1.val φ.deriv
  have ht5 : -((p.ρ₁ : ℂ) * ⟪f₄, φ.val⟫_ℂ).re ≤ p.ρ₁ * K ^ 2 * (NU * NF) := by
    have h1 := neg_real_re_mul_inner_le p.hρ₁.le f₄ φ.val
    have h2 := prod_le_sq_mul (norm_nonneg _) hK.le hNU hφ_le hf₄_le
    nlinarith only [h1, h2, p.hρ₁.le]
  have hρ₁C : p.ρ₁ * C = 2 * p.ρ₁ * K ^ 2 + p.κ + p.β + |p.m| := by
    dsimp only [C]; field_simp [p.hρ₁.ne']
  have hnn1 : 0 ≤ NU * NF := mul_nonneg hNU hNF
  have hnn2 : 0 ≤ ‖φ.deriv + ψ.val‖ * ‖φ.deriv‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hnn3 : 0 ≤ ‖φ.val - u.val‖ * ‖φ.val‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hnn4 : 0 ≤ ‖θH1.val‖ * ‖φ.deriv‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hc1 : 0 ≤ 2 * p.ρ₁ * K ^ 2 := by have := p.hρ₁.le; positivity
  exact le_of_mul_le_mul_left (by
    rw [← mul_assoc, hρ₁C]
    nlinarith only [h_id, ht1, ht2, ht3, ht4, ht5, hnn1, hnn2, hnn3, hnn4,
      hc1, p.hκ.le, p.hβ.le, abs_nonneg p.m]) p.hρ₁

/-- Shared high-frequency shear-strain estimate with explicit `δ`-weighted `NU * NF` remainder:
for `1 ≤ |lam|` and every `δ > 0`,
`‖φ_x + ψ‖² ≤ δ * NU² + C * (1 + δ⁻¹) * (NU * NF)`. -/
theorem shared_estimate_varphix_eps_UF (p : BridgeParameters) {K : ℝ} (hK : 0 < K) :
    ∃ C > 0,
      ∀ (lam : ℝ), 1 ≤ |lam| →
      ∀ (δ : ℝ), 0 < δ →
      ∀ (NU NF : ℝ), 0 ≤ NU → 0 ≤ NF →
      ∀ (u φ ΦH1 : H1ZeroMeanGrad p.L) (ψ φxH1 θH1 ΨH1 : H1ZeroGrad p.L)
        (qW : H1Interval p.L) (f₃ : H1ZeroMeanGrad p.L) (f₅ : H1ZeroGrad p.L)
        (f₄ f₇ f₈ : L2Interval p.L),
        φxH1.val = φ.deriv →
        (((lam : ℂ) * Complex.I) • φ - ΦH1 = f₃) →
        (((lam : ℂ) * Complex.I * (p.ρ₁ : ℂ)) • ΦH1.val -
          (p.κ : ℂ) • (φxH1.deriv + ψ.deriv) + (p.β : ℂ) • (φ.val - u.val) +
          (p.m : ℂ) • θH1.deriv = (p.ρ₁ : ℂ) • f₄) →
        (((lam : ℂ) * Complex.I) • ψ - ΨH1 = f₅) →
        (((lam : ℂ) * Complex.I * (p.ρ₃ : ℂ)) • θH1.val + W12Complex.deriv qW +
          (p.m : ℂ) • (ΦH1.deriv + ΨH1.val) = (p.ρ₃ : ℂ) • f₇) →
        (((lam : ℂ) * Complex.I * (p.τ : ℂ)) • W12Complex.value qW +
          (p.σ : ℂ) • W12Complex.value qW + θH1.deriv = (p.τ : ℂ) • f₈) →
        ‖φ.deriv + ψ.val‖ ≤ K * NU →
        ‖θH1.val‖ ≤ K * NU →
        ‖W12Complex.value qW‖ ≤ K * NU →
        ‖ΨH1.val‖ ≤ K * NU →
        ‖ΦH1.val‖ ≤ K * NU →
        ‖φ.val - u.val‖ ≤ K * NU →
        ‖f₃.deriv‖ ≤ K * NF →
        ‖f₄‖ ≤ K * NF →
        ‖f₅.val‖ ≤ K * NF →
        ‖f₇‖ ≤ K * NF →
        ‖f₈‖ ≤ K * NF →
        p.σ * ‖W12Complex.value qW‖ ^ 2 ≤ NU * NF →
        ‖φ.deriv + ψ.val‖ ^ 2 ≤ δ * NU ^ 2 + C * (1 + δ⁻¹) * (NU * NF) := by
  obtain ⟨C₁, hC₁, hφψ⟩ := shared_estimate_varphix_1 p hK
  let C : ℝ := 2 * C₁ + (9 / 4) * C₁ ^ 2 * K ^ 2 * p.σ⁻¹
  have hC : 0 < C := by have := p.hσ; positivity
  refine ⟨C, hC, fun lam hlam δ hδ NU NF hNU hNF u φ ΦH1 ψ φxH1 θH1 ΨH1 qW f₃ f₅ f₄ f₇ f₈
    hφx heq3 heq4 heq5 heq7 heq8 hφψ_le hθ_le hq_le hΨ_le hΦ_le hφu_le hf₃d_le hf₄_le hf₅_le
    hf₇_le hf₈_le hq_diss ↦ ?_⟩
  have hlam_ne : lam ≠ 0 := abs_pos.mp (lt_of_lt_of_le zero_lt_one hlam)
  have hinv_le : |lam|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlam
  have hbase := hφψ lam hlam_ne NU NF hNU hNF u φ ΦH1 ψ φxH1 θH1 ΨH1 qW f₃ f₅ f₄ f₇ f₈
    hφx heq3 heq4 heq5 heq7 heq8 hφψ_le hθ_le hq_le hf₃d_le hf₄_le hf₅_le hf₇_le hf₈_le hq_diss
  have hq_sq : ‖W12Complex.value qW‖ ^ 2 ≤ p.σ⁻¹ * (NU * NF) := by
    have h := mul_le_mul_of_nonneg_left hq_diss (inv_nonneg.mpr p.hσ.le)
    rwa [← mul_assoc, inv_mul_cancel₀ p.hσ.ne', one_mul] at h
  have hδ3 : 0 < δ / 3 := by positivity
  have hp1 := absorb_diss_prod_uf hC₁.le hδ3 (norm_nonneg _) hq_sq hΨ_le
  have hp2 := absorb_diss_prod_uf hC₁.le hδ3 (norm_nonneg _) hq_sq hΦ_le
  have hp3 := absorb_diss_prod_uf hC₁.le hδ3 (norm_nonneg _) hq_sq hφu_le
  have huf_inv : |lam|⁻¹ * (NU * NF) ≤ NU * NF :=
    mul_le_of_le_one_left (mul_nonneg hNU hNF) hinv_le
  have hqφu_inv : |lam|⁻¹ * (‖W12Complex.value qW‖ * ‖φ.val - u.val‖) ≤
      ‖W12Complex.value qW‖ * ‖φ.val - u.val‖ :=
    mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hinv_le
  have hbase' : ‖φ.deriv + ψ.val‖ ^ 2 ≤
      2 * C₁ * (NU * NF) + C₁ * (‖W12Complex.value qW‖ * ‖ΨH1.val‖) +
      C₁ * (‖W12Complex.value qW‖ * ‖ΦH1.val‖) +
      C₁ * (‖W12Complex.value qW‖ * ‖φ.val - u.val‖) := by
    have h1 := mul_le_mul_of_nonneg_left (show NU * NF + |lam|⁻¹ * (NU * NF) +
        ‖W12Complex.value qW‖ * ‖ΨH1.val‖ + ‖W12Complex.value qW‖ * ‖ΦH1.val‖ +
        |lam|⁻¹ * (‖W12Complex.value qW‖ * ‖φ.val - u.val‖) ≤
        2 * (NU * NF) + ‖W12Complex.value qW‖ * ‖ΨH1.val‖ + ‖W12Complex.value qW‖ * ‖ΦH1.val‖ +
        ‖W12Complex.value qW‖ * ‖φ.val - u.val‖ by linarith only [huf_inv, hqφu_inv]) hC₁.le
    linarith only [hbase, h1]
  have hsum_coeff : 3 * (C₁ ^ 2 * K ^ 2 * p.σ⁻¹ / (4 * (δ / 3)) * (NU * NF)) =
      ((9 / 4) * C₁ ^ 2 * K ^ 2 * p.σ⁻¹ * δ⁻¹) * (NU * NF) := by field_simp [hδ.ne']; ring
  have hC_ge : (2 * C₁ + (9 / 4) * C₁ ^ 2 * K ^ 2 * p.σ⁻¹ * δ⁻¹) * (NU * NF) ≤
      C * (1 + δ⁻¹) * (NU * NF) := by
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hNU hNF)
    have h1 : 0 ≤ 2 * C₁ := by positivity
    have h2 : 0 ≤ (9 / 4) * C₁ ^ 2 * K ^ 2 * p.σ⁻¹ := by have := p.hσ; positivity
    have h3 : 0 ≤ δ⁻¹ := inv_nonneg.mpr hδ.le
    dsimp only [C]; nlinarith only [h1, h2, h3]
  linarith only [hbase', hp1, hp2, hp3, hsum_coeff, hC_ge]

/-- Shared five-estimate resolvent engine (Lemma 2.10–Lemma 2.14 and
`Lemma 3.14`): for every `ε > 0` there exists `C > 0` (independent of `lam, U, F`)
simultaneously bounding `‖u_x‖²`, `‖θ‖²`, `‖φ_x + ψ‖²`, `‖φ - u‖²`, and `‖Φ‖²` by
`ε * NU² + C * NF²` whenever `1 ≤ |lam|`. -/
theorem shared_five_resolvent_estimates (p : BridgeParameters) {K : ℝ} (hK : 0 < K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0,
      ∀ (lam : ℝ), 1 ≤ |lam| →
      ∀ (NU NF : ℝ), 0 ≤ NU → 0 ≤ NF →
      ∀ (u φ vH1 ΦH1 : H1ZeroMeanGrad p.L) (ψ uxH1 φxH1 θH1 ΨH1 : H1ZeroGrad p.L)
        (qW : H1Interval p.L) (f₁ f₃ : H1ZeroMeanGrad p.L) (f₅ : H1ZeroGrad p.L)
        (f₂ f₄ f₇ f₈ : L2Interval p.L),
        uxH1.val = u.deriv →
        φxH1.val = φ.deriv →
        (((lam : ℂ) * Complex.I) • u - vH1 = f₁) →
        (((lam : ℂ) * Complex.I * (p.ρ : ℂ)) • vH1.val - (p.α : ℂ) • uxH1.deriv -
          (p.β : ℂ) • (φ.val - u.val) + (p.γ : ℂ) • vH1.val = (p.ρ : ℂ) • f₂) →
        (((lam : ℂ) * Complex.I) • φ - ΦH1 = f₃) →
        (((lam : ℂ) * Complex.I * (p.ρ₁ : ℂ)) • ΦH1.val -
          (p.κ : ℂ) • (φxH1.deriv + ψ.deriv) + (p.β : ℂ) • (φ.val - u.val) +
          (p.m : ℂ) • θH1.deriv = (p.ρ₁ : ℂ) • f₄) →
        (((lam : ℂ) * Complex.I) • ψ - ΨH1 = f₅) →
        (((lam : ℂ) * Complex.I * (p.ρ₃ : ℂ)) • θH1.val + W12Complex.deriv qW +
          (p.m : ℂ) • (ΦH1.deriv + ΨH1.val) = (p.ρ₃ : ℂ) • f₇) →
        (((lam : ℂ) * Complex.I * (p.τ : ℂ)) • W12Complex.value qW +
          (p.σ : ℂ) • W12Complex.value qW + θH1.deriv = (p.τ : ℂ) • f₈) →
        ‖vH1.val‖ ≤ K * NU →
        ‖u.val‖ ≤ K * NU →
        ‖ΦH1.val‖ ≤ K * NU →
        ‖ΨH1.val‖ ≤ K * NU →
        ‖φ.val - u.val‖ ≤ K * NU →
        ‖φ.deriv + ψ.val‖ ≤ K * NU →
        ‖φ.deriv‖ ≤ K * NU →
        ‖φ.val‖ ≤ K * NU →
        ‖θH1.val‖ ≤ K * NU →
        ‖W12Complex.value qW‖ ≤ K * NU →
        ‖f₁.val‖ ≤ K * NF →
        ‖f₂‖ ≤ K * NF →
        ‖f₃.val‖ ≤ K * NF →
        ‖f₃.deriv‖ ≤ K * NF →
        ‖f₄‖ ≤ K * NF →
        ‖f₅.val‖ ≤ K * NF →
        ‖f₇‖ ≤ K * NF →
        ‖f₈‖ ≤ K * NF →
        p.γ * ‖vH1.val‖ ^ 2 ≤ NU * NF →
        p.σ * ‖W12Complex.value qW‖ ^ 2 ≤ NU * NF →
        ‖u.deriv‖ ^ 2 ≤ ε * NU ^ 2 + C * NF ^ 2 ∧
        ‖θH1.val‖ ^ 2 ≤ ε * NU ^ 2 + C * NF ^ 2 ∧
        ‖φ.deriv + ψ.val‖ ^ 2 ≤ ε * NU ^ 2 + C * NF ^ 2 ∧
        ‖φ.val - u.val‖ ^ 2 ≤ ε * NU ^ 2 + C * NF ^ 2 ∧
        ‖ΦH1.val‖ ^ 2 ≤ ε * NU ^ 2 + C * NF ^ 2 := by
  obtain ⟨Cu, hCu, hux1⟩ := shared_estimate_ux_1 p hK
  obtain ⟨Cθ_eps, hCθ_eps, hθ2_eps⟩ := shared_estimate_theta_2 p hK hε
  obtain ⟨Cφψ, hCφψ, hφψUF⟩ := shared_estimate_varphix_eps_UF p hK
  obtain ⟨Cφu, hCφu, hφu1⟩ := shared_estimate_varphi_sub_u_1 p hK
  obtain ⟨CΦ, hCΦ, hΦ1⟩ := shared_estimate_Phi_1 p hK
  let ηΦ : ℝ := (ε / 8) * (4 * (ε / 8)) / (CΦ ^ 2 * K ^ 2 + 1)
  have hηΦ_pos : 0 < ηΦ := by dsimp only [ηΦ]; positivity
  obtain ⟨Cθ_ηΦ, -, hθ2_ηΦ⟩ := shared_estimate_theta_2 p hK hηΦ_pos
  let cU (η : ℝ) : ℝ := Cu ^ 2 / (2 * η) + (Cu ^ 2 * K ^ 2 * p.γ⁻¹) ^ 2 / η ^ 3
  let cΦΨ (η : ℝ) : ℝ := (Cφψ * (1 + (η / 2)⁻¹)) ^ 2 / (2 * η)
  let ηu (η : ℝ) : ℝ := (η / 8) * (4 * (η / 8)) / (Cφu ^ 2 * K ^ 2 + 1)
  let cΦu (η : ℝ) : ℝ :=
    Cφu ^ 2 / (4 * (η / 4)) + 2 * ((Cφu ^ 2 * K ^ 2 * p.γ⁻¹) ^ 2 / (8 * (η / 4) ^ 3)) +
      Cφu ^ 2 * K ^ 2 * cU (ηu η) / (4 * (η / 8))
  let cΦ : ℝ :=
    CΦ ^ 2 / (4 * (ε / 4)) +
      CΦ ^ 2 * K ^ 2 * (cΦΨ ηΦ + cΦu ηΦ + Cθ_ηΦ) / (4 * (ε / 8))
  let C : ℝ := max (cU ε) (max Cθ_eps (max (cΦΨ ε) (max (cΦu ε) cΦ)))
  have hC : 0 < C := lt_of_lt_of_le (by dsimp only [cU]; have := p.hγ; positivity) (le_max_left _ _)
  refine ⟨C, hC, fun lam hlam NU NF hNU hNF u φ vH1 ΦH1 ψ uxH1 φxH1 θH1 ΨH1 qW f₁ f₃ f₅ f₂ f₄ f₇ f₈
    hux hφx heq1 heq2 heq3 heq4 heq5 heq7 heq8 hv_le hu_le hΦ_le hΨ_le hφu_le hφψ_le hφd_le hφ_le
    hθ_le hq_le hf₁_le hf₂_le hf₃_le hf₃d_le hf₄_le hf₅_le hf₇_le hf₈_le hv_diss hq_diss ↦ ?_⟩
  have hv_sq : ‖vH1.val‖ ^ 2 ≤ p.γ⁻¹ * (NU * NF) := by
    have h := mul_le_mul_of_nonneg_left hv_diss (inv_nonneg.mpr p.hγ.le)
    rwa [← mul_assoc, inv_mul_cancel₀ p.hγ.ne', one_mul] at h
  have hU_at : ∀ {η : ℝ}, 0 < η → ‖u.deriv‖ ^ 2 ≤ η * NU ^ 2 + cU η * NF ^ 2 := fun {η} hη ↦ by
    have hb := hux1 lam hlam NU NF hNU hNF u φ vH1 uxH1 f₁ f₂ hux heq1 heq2
      hv_le hu_le hφ_le hf₁_le hf₂_le hv_diss
    have hη2 : 0 < η / 2 := by positivity
    have h1 := absorb_uf (c := Cu) (NU := NU) (NF := NF) hη2
    have h2 := absorb_diss_prod hCu.le hη2 (norm_nonneg _) hv_sq hφ_le
    have hs1 : Cu ^ 2 / (4 * (η / 2)) = Cu ^ 2 / (2 * η) := by field_simp [hη.ne']; ring
    have hs2 : (Cu ^ 2 * K ^ 2 * p.γ⁻¹) ^ 2 / (8 * (η / 2) ^ 3) =
        (Cu ^ 2 * K ^ 2 * p.γ⁻¹) ^ 2 / η ^ 3 := by field_simp [hη.ne']; ring
    rw [hs1] at h1; rw [hs2] at h2; dsimp only [cU]; linarith only [hb, h1, h2]
  have hΦΨ_at : ∀ {η : ℝ}, 0 < η → ‖φ.deriv + ψ.val‖ ^ 2 ≤ η * NU ^ 2 + cΦΨ η * NF ^ 2 :=
      fun {η} hη ↦ by
    have hη2 : 0 < η / 2 := by positivity
    have hb := hφψUF lam hlam (η / 2) hη2 NU NF hNU hNF u φ ΦH1 ψ φxH1 θH1 ΨH1 qW f₃ f₅ f₄ f₇ f₈
      hφx heq3 heq4 heq5 heq7 heq8 hφψ_le hθ_le hq_le hΨ_le hΦ_le hφu_le hf₃d_le hf₄_le hf₅_le
      hf₇_le hf₈_le hq_diss
    have h1 := absorb_uf (c := Cφψ * (1 + (η / 2)⁻¹)) (NU := NU) (NF := NF) hη2
    have hs : (Cφψ * (1 + (η / 2)⁻¹)) ^ 2 / (4 * (η / 2)) = cΦΨ η := by
      dsimp only [cΦΨ]; field_simp [hη.ne']; ring
    rw [hs] at h1; linarith only [hb, h1]
  have hΦu_at : ∀ {η : ℝ}, 0 < η → ‖φ.val - u.val‖ ^ 2 ≤ η * NU ^ 2 + cΦu η * NF ^ 2 :=
      fun {η} hη ↦ by
    have hb := hφu1 lam NU NF hNU hNF u φ vH1 ΦH1 uxH1 f₁ f₃ f₂ hux heq1 heq2 heq3
      hv_le hφu_le hf₁_le hf₂_le hf₃_le hv_diss
    have hη4 : 0 < η / 4 := by positivity
    have hη8 : 0 < η / 8 := by positivity
    have hηu_pos : 0 < ηu η := by dsimp only [ηu]; positivity
    have h1 := absorb_uf (c := Cφu) (NU := NU) (NF := NF) hη4
    have h2 := absorb_diss_prod hCφu.le hη4 (norm_nonneg _) hv_sq hΦ_le
    have h3 := absorb_diss_prod hCφu.le hη4 (norm_nonneg _) hv_sq hφ_le
    have h4 := absorb_eps_prod hCφu.le hη8 (norm_nonneg _) (hU_at hηu_pos) hφd_le
    have hmul_nu := mul_le_mul_of_nonneg_right
      (mul_div_add_one_le (c := Cφu ^ 2 * K ^ 2) (by positivity) hη8) (sq_nonneg NU)
    dsimp only [cΦu, ηu] at h4 ⊢
    linarith only [hb, h1, h2, h3, h4, hmul_nu]
  have hΦ_at : ‖ΦH1.val‖ ^ 2 ≤ ε * NU ^ 2 + cΦ * NF ^ 2 := by
    have hb := hΦ1 lam NU NF hNU hNF u φ ΦH1 ψ φxH1 θH1 f₃ f₄ hφx heq3 heq4
      hΦ_le hφ_le hf₃_le hf₄_le
    have hε4 : 0 < ε / 4 := by positivity
    have hε8 : 0 < ε / 8 := by positivity
    have h1 := absorb_uf (c := CΦ) (NU := NU) (NF := NF) hε4
    have h2 := absorb_eps_prod hCΦ.le hε8 (norm_nonneg _) (hΦΨ_at hηΦ_pos) hφd_le
    have h3 := absorb_eps_prod hCΦ.le hε8 (norm_nonneg _) (hΦu_at hηΦ_pos) hφ_le
    have hθ_sub := hθ2_ηΦ lam NU NF hNU hNF ΦH1 θH1 ΨH1 qW f₇ f₈ heq7 heq8
      hθ_le hq_le hΨ_le hΦ_le hf₇_le hf₈_le hq_diss
    have h4 := absorb_eps_prod hCΦ.le hε8 (norm_nonneg _) hθ_sub hφd_le
    have hmul_nu := mul_le_mul_of_nonneg_right
      (mul_div_add_one_le (c := CΦ ^ 2 * K ^ 2) (by positivity) hε8) (sq_nonneg NU)
    have hsum_cΦ : CΦ ^ 2 * K ^ 2 * cΦΨ ηΦ / (4 * (ε / 8)) * NF ^ 2 +
        CΦ ^ 2 * K ^ 2 * cΦu ηΦ / (4 * (ε / 8)) * NF ^ 2 +
        CΦ ^ 2 * K ^ 2 * Cθ_ηΦ / (4 * (ε / 8)) * NF ^ 2 =
        CΦ ^ 2 * K ^ 2 * (cΦΨ ηΦ + cΦu ηΦ + Cθ_ηΦ) / (4 * (ε / 8)) * NF ^ 2 := by ring
    dsimp only [cΦ, ηΦ] at h2 h3 h4 hsum_cΦ ⊢
    linarith only [hb, h1, h2, h3, h4, hmul_nu, hsum_cΦ]
  have hΘ_at := hθ2_eps lam NU NF hNU hNF ΦH1 θH1 ΨH1 qW f₇ f₈ heq7 heq8
    hθ_le hq_le hΨ_le hΦ_le hf₇_le hf₈_le hq_diss
  have hNF2 : 0 ≤ NF ^ 2 := sq_nonneg NF
  have hcU_le : cU ε ≤ C := le_max_left _ _
  have hcΘ_le : Cθ_eps ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hcΦΨ_le : cΦΨ ε ≤ C := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hcΦu_le : cΦu ε ≤ C :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hcΦ_le : cΦ ≤ C :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)
  exact ⟨(hU_at hε).trans (by nlinarith only [hcU_le, hNF2]),
    hΘ_at.trans (by nlinarith only [hcΘ_le, hNF2]),
    (hΦΨ_at hε).trans (by nlinarith only [hcΦΨ_le, hNF2]),
    (hΦu_at hε).trans (by nlinarith only [hcΦu_le, hNF2]),
    hΦ_at.trans (by nlinarith only [hcΦ_le, hNF2])⟩

end SharedCoreEstimates

end Papers.arxiv_2606_12786

end
