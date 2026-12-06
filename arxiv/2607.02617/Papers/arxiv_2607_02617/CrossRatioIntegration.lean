module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Thibeault, Benjamin Claveau,
   Antoine Allard, Patrick Desrosiers, "Operator-theoretic approach to the partial integration
   of randomly coupled phase oscillators", arXiv:2607.02617, https://arxiv.org/abs/2607.02617.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02617.RiccatiCorrespondence
public import Papers.arxiv_2607_02617.MatoneFormula
public import Papers.arxiv_2607_02617.MonomialIntegration
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Partial Integration of Cross-Ratio Parts and Watanabe-Strogatz Trapping

Algebraic Watanabe-Strogatz reduction for the cross-ratio motifs `𝒞_γ`, exact time derivative
and quadratic Riccati equivalence (`eq:dot_z_wspaper`, `eq:wj`), IVP uniqueness, and open-disk /
unit-circle trapping for the coupled Table II reduced system under standard Lean axioms.

## Source correspondence

* `arXiv:2607.02617v1`, Sec. III.C (`subsec:partial_integration_crossratio`, `eq:dot_z_wspaper`,
  `eq:wj`, unnumbered Riccati substitution at `L565`, `tab:partially_integrated`, `L550`–`L652`).

## Formalization notes

* In `paper_partial_integration.tex:557` (`eq:dot_z_wspaper`), the `(e^{i φ_γ} w_j)` factor
  multiplying `(Ż_γ conj(Z_γ) - Z_γ conj(Ż_γ))` is omitted; `hasDerivWithinAt_wsMap` formalizes
  the exact derivative.
* In `paper_partial_integration.tex:561` (`eq:wj`), `e^{+i φ_γ}` is corrected to
  `conj ζ = e^{-i φ_γ}` in `wsInvMap`.
-/

public section

namespace Papers.arxiv_2607_02617

open Complex Matrix
open scoped ComplexConjugate

/-! ### 1. Inverse, boundary preservation, and algebraic WS reduction -/

theorem wsMap_den_ne_zero {Z ζ w : ℂ} (hZ : ‖Z‖ < 1) (hζ : ‖ζ‖ = 1) (hw : ‖w‖ ≤ 1) :
    1 + ζ * conj Z * w ≠ 0 := by
  intro h0
  have hnorm : ‖(1 : ℂ)‖ = ‖ζ * conj Z * w‖ := by
    simpa [norm_neg] using congrArg norm (eq_neg_of_add_eq_zero_left h0)
  rw [norm_one, norm_mul, norm_mul, hζ, one_mul, Complex.norm_conj] at hnorm
  linarith [mul_le_of_le_one_right (norm_nonneg Z) hw]

theorem wsMap_norm_sq_identity (Z ζ w : ℂ) :
    ‖1 + ζ * conj Z * w‖ ^ 2 - ‖ζ * w + Z‖ ^ 2 = (1 - ‖Z‖ ^ 2) * (1 - ‖ζ * w‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re,
    Complex.one_im]
  ring

theorem wsMap_norm_eq_one {Z ζ w : ℂ} (hZ : ‖Z‖ < 1) (hζ : ‖ζ‖ = 1) (hw : ‖w‖ = 1) :
    ‖wsMap Z ζ w‖ = 1 := by
  have hden := wsMap_den_ne_zero hZ hζ hw.le
  rw [wsMap_apply, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hden)]
  have hid := wsMap_norm_sq_identity Z ζ w
  rw [norm_mul, hζ, hw, one_mul, one_pow, sub_self, mul_zero] at hid
  nlinarith [norm_nonneg (ζ * w + Z), norm_nonneg (1 + ζ * conj Z * w)]

theorem wsInvMap_den_ne_zero {Z z : ℂ} (hZ : ‖Z‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 - conj Z * z ≠ 0 := by
  intro h0
  have hnorm : ‖conj Z * z‖ = ‖(1 : ℂ)‖ := by
    simpa using congrArg norm (sub_eq_zero.mp h0).symm
  rw [norm_one, norm_mul, Complex.norm_conj] at hnorm
  linarith [mul_le_of_le_one_right (norm_nonneg Z) hz]

theorem wsInvMap_wsMap {Z ζ w : ℂ} (hZ : ‖Z‖ < 1) (hζ : ‖ζ‖ = 1) (hw : ‖w‖ ≤ 1) :
    wsInvMap Z ζ (wsMap Z ζ w) = w := by
  have hden₁ := wsMap_den_ne_zero hZ hζ hw
  have hcz : conj ζ * ζ = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ, one_pow, Complex.ofReal_one]
  have hZZ := wsInvMap_den_ne_zero hZ hZ.le
  rw [wsInvMap_apply, wsMap_apply]
  have hnum : (ζ * w + Z) / (1 + ζ * conj Z * w) - Z =
      ((1 - conj Z * Z) * ζ * w) / (1 + ζ * conj Z * w) := by
    rw [div_sub' hden₁]; congr 1; ring
  have hden' : 1 - conj Z * ((ζ * w + Z) / (1 + ζ * conj Z * w)) =
      (1 - conj Z * Z) / (1 + ζ * conj Z * w) := by
    rw [mul_div_assoc', sub_div' hden₁]; congr 1; ring
  rw [hnum, hden', mul_div_assoc', div_div_div_cancel_right₀ hden₁, div_eq_iff hZZ]
  calc conj ζ * ((1 - conj Z * Z) * ζ * w)
      = (conj ζ * ζ) * (1 - conj Z * Z) * w := by ring
    _ = w * (1 - conj Z * Z) := by rw [hcz]; ring

theorem wsMap_wsInvMap {Z ζ z : ℂ} (hZ : ‖Z‖ < 1) (hζ : ‖ζ‖ = 1) (hz : ‖z‖ ≤ 1) :
    wsMap Z ζ (wsInvMap Z ζ z) = z := by
  have hden₁ := wsInvMap_den_ne_zero hZ hz
  have hzc : ζ * conj ζ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ, one_pow, Complex.ofReal_one]
  have hZZ := wsInvMap_den_ne_zero hZ hZ.le
  rw [wsMap_apply, wsInvMap_apply]
  have hnum : ζ * (conj ζ * (z - Z) / (1 - conj Z * z)) + Z =
      ((1 - conj Z * Z) * z) / (1 - conj Z * z) := by
    rw [mul_div_assoc', div_add' _ _ _ hden₁]; congr 1
    calc ζ * (conj ζ * (z - Z)) + Z * (1 - conj Z * z)
        = (ζ * conj ζ) * (z - Z) + Z * (1 - conj Z * z) := by ring
      _ = (1 - conj Z * Z) * z := by rw [hzc]; ring
  have hden₂ : 1 + ζ * conj Z * (conj ζ * (z - Z) / (1 - conj Z * z)) =
      (1 - conj Z * Z) / (1 - conj Z * z) := by
    rw [mul_div_assoc', add_div' _ _ _ hden₁]; congr 1
    calc 1 * (1 - conj Z * z) + ζ * conj Z * (conj ζ * (z - Z))
        = 1 - conj Z * z + (ζ * conj ζ) * conj Z * (z - Z) := by ring
      _ = 1 - conj Z * Z := by rw [hzc]; ring
  rw [hnum, hden₂, div_div_div_cancel_right₀ hden₁, div_eq_iff hZZ]; ring

private lemma hasDerivWithinAt_conj {Z : ℝ → ℂ} {Z' : ℂ} {s : Set ℝ} {t : ℝ}
    (hZ : HasDerivWithinAt Z Z' s t) :
    HasDerivWithinAt (fun r ↦ conj (Z r)) (conj Z') s t :=
  (Complex.conjCLE.hasFDerivAt.comp_hasDerivWithinAt t hZ).congr (fun _ _ ↦ rfl) rfl

private lemma hasDerivWithinAt_exp_I_real {φ : ℝ → ℝ} {φ' : ℝ} {s : Set ℝ} {t : ℝ}
    (hφ : HasDerivWithinAt φ φ' s t) :
    HasDerivWithinAt (fun r ↦ Complex.exp (Complex.I * (φ r : ℂ)))
      (Complex.I * (φ' : ℂ) * Complex.exp (Complex.I * (φ t : ℂ))) s t := by
  have hc : HasDerivWithinAt (fun r ↦ Complex.I * (φ r : ℂ)) (Complex.I * (φ' : ℂ)) s t :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t hφ).const_mul Complex.I
  exact hc.cexp.congr_deriv (by ring)

private lemma hasDerivWithinAt_real_exp_mul (c : ℝ) (s : Set ℝ) (t : ℝ) :
    HasDerivWithinAt (fun r : ℝ ↦ Real.exp (c * r)) (c * Real.exp (c * t)) s t :=
  (((hasDerivAt_id' t).const_mul c).exp.congr_deriv (by ring)).hasDerivWithinAt

private lemma hasDerivWithinAt_norm_sq_complex {u : ℝ → ℂ} {u' : ℂ} {s : Set ℝ} {t : ℝ}
    (hu : HasDerivWithinAt u u' s t) :
    HasDerivWithinAt (fun r : ℝ ↦ ‖u r‖ ^ 2) (2 * (u' * conj (u t)).re) s t := by
  have hsq := ((Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t hu).fun_mul
    (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t hu)).fun_add
    ((Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t hu).fun_mul
    (Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t hu))
  have hnorm : ∀ r : ℝ, ‖u r‖ ^ 2 = (u r).re * (u r).re + (u r).im * (u r).im := fun r ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply]
  exact (hsq.congr (fun r _ ↦ hnorm r) (hnorm t)).congr_deriv (by simp [Complex.mul_re]; ring)

private lemma norm_sq_eq_one_of_skew_linear {α : ℝ → ℂ} {a : ℝ} {ζ : ℝ → ℂ}
    (ha : 0 < a) (hα_re : ∀ t ∈ Set.Icc (-a) a, (α t).re = 0) (hζ0 : ‖ζ 0‖ = 1)
    (hζ : ∀ t ∈ Set.Icc (-a) a, HasDerivWithinAt ζ (α t * ζ t) (Set.Icc (-a) a) t) :
    ∀ t ∈ Set.Icc (-a) a, ‖ζ t‖ = 1 := by
  have hsq : ∀ t ∈ Set.Icc (-a) a,
      HasDerivWithinAt (fun r : ℝ ↦ ‖ζ r‖ ^ 2) 0 (Set.Icc (-a) a) t := fun t ht ↦ by
    have hre0 : (α t * ζ t * conj (ζ t)).re = 0 := by
      have hc : (ζ t * conj (ζ t)).im = 0 := by rw [Complex.mul_conj, Complex.ofReal_im]
      rw [mul_assoc, Complex.mul_re, hα_re t ht, hc]; ring
    exact (hasDerivWithinAt_norm_sq_complex (hζ t ht)).congr_deriv (by rw [hre0, mul_zero])
  have hU := uniqueDiffOn_Icc (by linarith : -a < a)
  have h0m : (0 : ℝ) ∈ Set.Icc (-a) a := ⟨by linarith, by linarith⟩
  intro t ht
  have hconst := (convex_Icc (-a) a).is_const_of_fderivWithin_eq_zero
    (fun r hr ↦ (hsq r hr).differentiableWithinAt)
    (fun r hr ↦ by rw [(hsq r hr).hasFDerivWithinAt.fderivWithin (hU r hr)]; ext; simp) ht h0m
  rw [hζ0, one_pow] at hconst
  nlinarith [norm_nonneg (ζ t)]

/-- Repaired time derivative of the complex Watanabe-Strogatz map (`eq:dot_z_wspaper`). -/
theorem hasDerivWithinAt_wsMap {Z : ℝ → ℂ} {φ : ℝ → ℝ} {Z' : ℂ} {φ' : ℝ}
    {w : ℂ} {s : Set ℝ} {t : ℝ} (hZt : ‖Z t‖ < 1) (hw : ‖w‖ = 1)
    (hZ : HasDerivWithinAt Z Z' s t) (hφ : HasDerivWithinAt φ φ' s t) :
    let ζ : ℝ → ℂ := fun r ↦ Complex.exp (Complex.I * (φ r : ℂ))
    HasDerivWithinAt (fun r ↦ wsMap (Z r) (ζ r) w)
      ((Z' + (Z' * conj (Z t) - Z t * conj Z' +
        Complex.I * (1 - (‖Z t‖ ^ 2 : ℂ)) * (φ' : ℂ)) * (ζ t * w) -
        conj Z' * (ζ t * w) ^ 2) / (1 + conj (Z t) * (ζ t * w)) ^ 2) s t := by
  intro ζ
  have hζt : ‖ζ t‖ = 1 := by simp [ζ]
  have hden := wsMap_den_ne_zero hZt hζt hw.le
  have hζd := hasDerivWithinAt_exp_I_real hφ
  have hnum : HasDerivWithinAt (fun r ↦ ζ r * w + Z r)
      (Complex.I * (φ' : ℂ) * (ζ t * w) + Z') s t :=
    ((hζd.mul_const w).fun_add hZ).congr_deriv (by ring)
  have hd_den : HasDerivWithinAt (fun r ↦ 1 + ζ r * conj (Z r) * w)
      ((Complex.I * (φ' : ℂ) * conj (Z t) + conj Z') * (ζ t * w)) s t := by
    have hmul := (hζd.fun_mul (hasDerivWithinAt_conj hZ)).mul_const w
    exact (hmul.const_add (1 : ℂ)).congr_deriv (by ring)
  have hZZ : (‖Z t‖ : ℂ) ^ 2 = Z t * conj (Z t) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  simp_rw [wsMap_apply]
  refine (hnum.div hd_den hden).congr_deriv ?_
  rw [show 1 + ζ t * conj (Z t) * w = 1 + conj (Z t) * (ζ t * w) by ring, hZZ]
  congr 1; ring

/-- Exact quadratic Riccati identity after substituting `ζ w = (z - Z) / (1 - conj Z * z)`. -/
theorem hasDerivWithinAt_wsMap_riccati_form {Z : ℝ → ℂ} {φ : ℝ → ℝ} {Z' : ℂ} {φ' : ℝ}
    {w : ℂ} {s : Set ℝ} {t : ℝ} (hZt : ‖Z t‖ < 1) (hw : ‖w‖ = 1)
    (hZ : HasDerivWithinAt Z Z' s t) (hφ : HasDerivWithinAt φ φ' s t) :
    let ζ : ℝ → ℂ := fun r ↦ Complex.exp (Complex.I * (φ r : ℂ))
    let zt : ℂ := wsMap (Z t) (ζ t) w
    HasDerivWithinAt (fun r ↦ wsMap (Z r) (ζ r) w)
      ((Z' - Complex.I * Z t * (φ' : ℂ)) / (1 - (‖Z t‖ ^ 2 : ℂ)) +
        Complex.I * ((Complex.I * (conj (Z t) * Z' - conj Z' * Z t) +
          (1 + (‖Z t‖ ^ 2 : ℂ)) * (φ' : ℂ)) / (1 - (‖Z t‖ ^ 2 : ℂ))) * zt -
        ((conj Z' + Complex.I * conj (Z t) * (φ' : ℂ)) / (1 - (‖Z t‖ ^ 2 : ℂ))) * zt ^ 2)
      s t := by
  intro ζ zt
  have hζt : ‖ζ t‖ = 1 := by simp [ζ]
  have h1m : (1 : ℂ) - (‖Z t‖ : ℂ) ^ 2 ≠ 0 := by
    have hpos : 0 < 1 - ‖Z t‖ ^ 2 := by nlinarith [norm_nonneg (Z t)]
    exact_mod_cast hpos.ne'
  have hZZ : (‖Z t‖ : ℂ) ^ 2 = Z t * conj (Z t) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  have hZZ_ne : 1 - Z t * conj (Z t) ≠ 0 := by rw [← hZZ]; exact h1m
  have hz_norm : ‖zt‖ = 1 := wsMap_norm_eq_one hZt hζt hw
  have hden_z := wsInvMap_den_ne_zero hZt hz_norm.le
  have hζw : ζ t * w = (zt - Z t) / (1 - conj (Z t) * zt) := by
    have hinv := wsInvMap_wsMap hZt hζt hw.le
    rw [wsInvMap_apply] at hinv
    have hcz : ζ t * conj (ζ t) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζt, one_pow, Complex.ofReal_one]
    calc ζ t * w = ζ t * (conj (ζ t) * (zt - Z t) / (1 - conj (Z t) * zt)) := by
          change ζ t * w = ζ t * (conj (ζ t) * (wsMap (Z t) (ζ t) w - Z t) /
            (1 - conj (Z t) * wsMap (Z t) (ζ t) w))
          rw [hinv]
      _ = (ζ t * conj (ζ t)) * (zt - Z t) / (1 - conj (Z t) * zt) := by ring
      _ = (zt - Z t) / (1 - conj (Z t) * zt) := by rw [hcz, one_mul]
  have h1p : 1 + conj (Z t) * (ζ t * w) = (1 - Z t * conj (Z t)) / (1 - conj (Z t) * zt) := by
    rw [hζw, mul_div_assoc', add_div' _ _ _ hden_z]; congr 1; ring
  refine (hasDerivWithinAt_wsMap hZt hw hZ hφ).congr_deriv ?_
  rw [h1p, hζw, hZZ]
  have hZZ_ne' : 1 - conj (Z t) * Z t ≠ 0 := by rw [mul_comm]; exact hZZ_ne
  field_simp [hZZ_ne, hZZ_ne', hden_z]
  ring_nf; simp only [Complex.I_sq]; ring

/-- Algebraic equivalence between the Watanabe-Strogatz DAE and the reduced `(Z, φ)` ODEs. -/
theorem ws_dae_iff_reduced_ode {Z Z' q : ℂ} {φ' Ω : ℝ} (hZ : ‖Z‖ < 1) :
    (q = (Z' - Complex.I * Z * (φ' : ℂ)) / (1 - (‖Z‖ ^ 2 : ℂ)) ∧
      (Ω : ℂ) = (Complex.I * (conj Z * Z' - conj Z' * Z) +
        (1 + (‖Z‖ ^ 2 : ℂ)) * (φ' : ℂ)) / (1 - (‖Z‖ ^ 2 : ℂ))) ↔
    (Z' = q + Complex.I * (Ω : ℂ) * Z - conj q * Z ^ 2 ∧
      (φ' : ℂ) = (Ω : ℂ) - Complex.I * (q * conj Z - conj q * Z)) := by
  have h1m : (1 : ℂ) - (‖Z‖ ^ 2 : ℂ) ≠ 0 := by
    have hpos : 0 < 1 - ‖Z‖ ^ 2 := by nlinarith [norm_nonneg Z]
    exact_mod_cast hpos.ne'
  have hZZ : (‖Z‖ : ℂ) ^ 2 = Z * conj Z := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  constructor
  · rintro ⟨rfl, hΩ⟩
    have hconj_q : conj ((Z' - Complex.I * Z * (φ' : ℂ)) / (1 - (‖Z‖ ^ 2 : ℂ))) =
        (conj Z' + Complex.I * conj Z * (φ' : ℂ)) / (1 - (‖Z‖ ^ 2 : ℂ)) := by
      simp only [map_div₀, map_sub, map_mul, map_one, map_pow, conj_I, conj_ofReal]; ring
    refine ⟨?_, ?_⟩
    · rw [hconj_q, hΩ]; field_simp [h1m]; rw [hZZ]; ring_nf; simp only [Complex.I_sq]; ring
    · rw [hconj_q, hΩ]; field_simp [h1m]; rw [hZZ]; ring_nf; simp only [Complex.I_sq]; ring
  · rintro ⟨rfl, hφ⟩
    have hZ_conj : conj (q + Complex.I * (Ω : ℂ) * Z - conj q * Z ^ 2) =
        conj q - Complex.I * (Ω : ℂ) * conj Z - q * conj Z ^ 2 := by
      simp only [map_sub, map_add, map_mul, map_pow, conj_I, conj_ofReal, conj_conj]; ring
    constructor
    · rw [hφ]; field_simp [h1m]; rw [hZZ]; ring_nf; simp only [Complex.I_sq]; ring
    · rw [hφ, hZ_conj]; field_simp [h1m]; rw [hZZ]; ring_nf; simp only [Complex.I_sq]; ring

/-- Trapping in the open unit disk `‖Z t‖ < 1` and unit circle `‖ζ t‖ = 1` for the WS ODE. -/
theorem norm_ws_reduced_trapping {q : ℝ → ℂ} {Ω a : ℝ} {Z ζ : ℝ → ℂ}
    (ha : 0 < a) (hq : ContinuousOn q (Set.Icc (-a) a))
    (hZ0 : ‖Z 0‖ < 1) (hζ0 : ‖ζ 0‖ = 1)
    (hZ : ∀ t ∈ Set.Icc (-a) a,
      HasDerivWithinAt Z (q t + Complex.I * (Ω : ℂ) * Z t - conj (q t) * Z t ^ 2)
        (Set.Icc (-a) a) t)
    (hζ : ∀ t ∈ Set.Icc (-a) a,
      HasDerivWithinAt ζ ((Complex.I * (Ω : ℂ) + q t * conj (Z t) - conj (q t) * Z t) * ζ t)
        (Set.Icc (-a) a) t) :
    ∀ t ∈ Set.Icc (-a) a, ‖Z t‖ < 1 ∧ ‖ζ t‖ = 1 := by
  have hZ_ric : ∀ s ∈ Set.Icc (-a) a,
      HasDerivWithinAt Z (riccatiVec q Ω s (Z s)) (Set.Icc (-a) a) s := fun s hs ↦ by
    simpa [riccatiVec_apply] using hZ s hs
  exact fun t ht ↦ ⟨norm_lt_one_of_riccatiVec ha hq hZ_ric hZ0 t ht,
    norm_sq_eq_one_of_skew_linear ha (fun s _ ↦ by
      simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]) hζ0 hζ t ht⟩

/-! ### 2. WS lifting, IVP uniqueness, and coupled system trapping -/

/-- Lifting the reduced `(Z, ζ)` ODEs along `w` produces a `riccatiVec` solution on `S¹`. -/
theorem hasDerivWithinAt_wsMap_of_ode {F : ℝ → ℂ} {Ω a : ℝ} {Z ζ : ℝ → ℂ} {w : ℂ}
    (ha : 0 < a) (hF : ContinuousOn F (Set.Icc (-a) a))
    (hZ0 : ‖Z 0‖ < 1) (hζ0 : ‖ζ 0‖ = 1) (hw : ‖w‖ = 1)
    (hZ : ∀ t ∈ Set.Icc (-a) a,
      HasDerivWithinAt Z (F t + Complex.I * (Ω : ℂ) * Z t - conj (F t) * Z t ^ 2)
        (Set.Icc (-a) a) t)
    (hζ : ∀ t ∈ Set.Icc (-a) a,
      HasDerivWithinAt ζ ((Complex.I * (Ω : ℂ) + F t * conj (Z t) - conj (F t) * Z t) * ζ t)
        (Set.Icc (-a) a) t) :
    ∀ t ∈ Set.Icc (-a) a,
      ‖wsMap (Z t) (ζ t) w‖ = 1 ∧
      HasDerivWithinAt (fun r ↦ wsMap (Z r) (ζ r) w)
        (riccatiVec F Ω t (wsMap (Z t) (ζ t) w)) (Set.Icc (-a) a) t := by
  have htrap := norm_ws_reduced_trapping ha hF hZ0 hζ0 hZ hζ
  intro t ht
  obtain ⟨hZt, hζt⟩ := htrap t ht
  refine ⟨wsMap_norm_eq_one hZt hζt hw, ?_⟩
  have hden := wsMap_den_ne_zero hZt hζt hw.le
  have hN : HasDerivWithinAt (fun r ↦ ζ r * w + Z r)
      (((Complex.I * (Ω : ℂ) + F t * conj (Z t) - conj (F t) * Z t) * ζ t) * w +
        (F t + Complex.I * (Ω : ℂ) * Z t - conj (F t) * Z t ^ 2)) (Set.Icc (-a) a) t :=
    ((hζ t ht).mul_const w).fun_add (hZ t ht)
  have hD : HasDerivWithinAt (fun r ↦ 1 + ζ r * conj (Z r) * w)
      (((Complex.I * (Ω : ℂ) + F t * conj (Z t) - conj (F t) * Z t) * ζ t * conj (Z t) +
        ζ t * conj (F t + Complex.I * (Ω : ℂ) * Z t - conj (F t) * Z t ^ 2)) * w)
      (Set.Icc (-a) a) t := by
    simpa only [zero_add] using
      (((hζ t ht).fun_mul (hasDerivWithinAt_conj (hZ t ht))).mul_const w).const_add (1 : ℂ)
  simp_rw [wsMap_apply]
  refine (hN.div hD hden).congr_deriv ?_
  have hden' : 1 + conj (Z t) * ζ t * w ≠ 0 := by simpa [mul_comm (conj (Z t))] using hden
  rw [riccatiVec_apply]
  simp only [map_sub, map_add, map_mul, map_pow, conj_I, conj_ofReal, conj_conj]
  field_simp [hden, hden']; ring

/-- Uniqueness on `[-a, a]` for the Watanabe-Strogatz `(Z, ζ)` IVP. -/
theorem ws_ivp_unique_on_Icc {F : ℝ → ℂ} {Ω a : ℝ} {Z₁ ζ₁ Z₂ ζ₂ : ℝ → ℂ}
    (ha : 0 < a) (hF : ContinuousOn F (Set.Icc (-a) a)) (hZ0 : Z₁ 0 = Z₂ 0) (hζ0 : ζ₁ 0 = ζ₂ 0)
    (hZ1 : ∀ t ∈ Set.Icc (-a) a,
      HasDerivWithinAt Z₁ (F t + Complex.I * (Ω : ℂ) * Z₁ t - conj (F t) * Z₁ t ^ 2)
        (Set.Icc (-a) a) t)
    (hZ2 : ∀ t ∈ Set.Icc (-a) a,
      HasDerivWithinAt Z₂ (F t + Complex.I * (Ω : ℂ) * Z₂ t - conj (F t) * Z₂ t ^ 2)
        (Set.Icc (-a) a) t)
    (hζ1 : ∀ t ∈ Set.Icc (-a) a,
      HasDerivWithinAt ζ₁ ((Complex.I * (Ω : ℂ) + F t * conj (Z₁ t) - conj (F t) * Z₁ t) * ζ₁ t)
        (Set.Icc (-a) a) t)
    (hζ2 : ∀ t ∈ Set.Icc (-a) a,
      HasDerivWithinAt ζ₂ ((Complex.I * (Ω : ℂ) + F t * conj (Z₂ t) - conj (F t) * Z₂ t) * ζ₂ t)
        (Set.Icc (-a) a) t) :
    Set.EqOn Z₁ Z₂ (Set.Icc (-a) a) ∧ Set.EqOn ζ₁ ζ₂ (Set.Icc (-a) a) := by
  have hZeq : Set.EqOn Z₁ Z₂ (Set.Icc (-a) a) :=
    riccatiVec_unique_on_Icc ha hF
      (fun t ht ↦ by simpa [riccatiVec_apply] using hZ1 t ht)
      (fun t ht ↦ by simpa [riccatiVec_apply] using hZ2 t ht) hZ0
  have hζ_cont : ContinuousOn (fun r ↦ ζ₁ r - ζ₂ r) (Set.Icc (-a) a) := ContinuousOn.sub
    (fun t ht ↦ (hζ1 t ht).continuousWithinAt) (fun t ht ↦ (hζ2 t ht).continuousWithinAt)
  have hZ_cont : ContinuousOn Z₁ (Set.Icc (-a) a) := fun t ht ↦ (hZ1 t ht).continuousWithinAt
  let α : ℝ → ℂ := fun t ↦ Complex.I * (Ω : ℂ) + F t * conj (Z₁ t) - conj (F t) * Z₁ t
  have hα_cont : ContinuousOn α (Set.Icc (-a) a) :=
    (continuousOn_const.add (hF.mul (Complex.continuous_conj.comp_continuousOn hZ_cont))).sub
      ((Complex.continuous_conj.comp_continuousOn hF).mul hZ_cont)
  obtain ⟨K, hK⟩ :=
    (isCompact_Icc.image_of_continuousOn hα_cont).isBounded.subset_closedBall (0 : ℂ)
  have h0m : (0 : ℝ) ∈ Set.Icc (-a) a := ⟨by linarith, by linarith⟩
  have hdif : ∀ t ∈ Set.Icc (-a) a,
      HasDerivWithinAt (fun r ↦ ζ₁ r - ζ₂ r) (α t * (ζ₁ t - ζ₂ t)) (Set.Icc (-a) a) t :=
    fun t ht ↦ ((hζ1 t ht).fun_sub (hζ2 t ht)).congr_deriv (by dsimp only [α]; rw [hZeq ht]; ring)
  have hd : ∀ t ∈ Set.Icc (-a) a, HasDerivWithinAt (fun r : ℝ ↦ ‖ζ₁ r - ζ₂ r‖ ^ 2)
      (2 * (α t).re * ‖ζ₁ t - ζ₂ t‖ ^ 2) (Set.Icc (-a) a) t := fun t ht ↦ by
    refine (hasDerivWithinAt_norm_sq_complex (hdif t ht)).congr_deriv ?_
    rw [mul_assoc, show (ζ₁ t - ζ₂ t) * conj (ζ₁ t - ζ₂ t) = ((‖ζ₁ t - ζ₂ t‖ ^ 2 : ℝ) : ℂ) by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq], Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im]; ring
  have hd_cont : ContinuousOn (fun r ↦ ‖ζ₁ r - ζ₂ r‖ ^ 2) (Set.Icc (-a) a) :=
    (continuous_norm.comp_continuousOn hζ_cont).pow 2
  have hre : ∀ t ∈ Set.Icc (-a) a, |(α t).re| ≤ K := fun t ht ↦
    (Complex.abs_re_le_norm _).trans (by simpa using hK ⟨t, ht, rfl⟩)
  have hanti : AntitoneOn (fun r ↦ ‖ζ₁ r - ζ₂ r‖ ^ 2 * Real.exp (-2 * K * r)) (Set.Icc (-a) a) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (-a) a)
      (hd_cont.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
      (fun t ht ↦ ((hd t (interior_subset ht)).mono interior_subset).fun_mul
        (hasDerivWithinAt_real_exp_mul (-2 * K) _ t)) fun t ht ↦ by
      have hK_le := (abs_le.mp (hre t (interior_subset ht))).2
      have h1 : (2 * (α t).re - 2 * K) * ‖ζ₁ t - ζ₂ t‖ ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
      linarith [mul_nonpos_of_nonpos_of_nonneg h1 (Real.exp_pos (-2 * K * t)).le]
  have hmono : MonotoneOn (fun r ↦ ‖ζ₁ r - ζ₂ r‖ ^ 2 * Real.exp (2 * K * r)) (Set.Icc (-a) a) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (-a) a)
      (hd_cont.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
      (fun t ht ↦ ((hd t (interior_subset ht)).mono interior_subset).fun_mul
        (hasDerivWithinAt_real_exp_mul (2 * K) _ t)) fun t ht ↦ by
      have hK_ge := (abs_le.mp (hre t (interior_subset ht))).1
      have h1 : 0 ≤ (2 * (α t).re + 2 * K) * ‖ζ₁ t - ζ₂ t‖ ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      linarith [mul_nonneg h1 (Real.exp_pos (2 * K * t)).le]
  refine ⟨hZeq, fun t ht ↦ ?_⟩
  have hsq0 : ‖ζ₁ t - ζ₂ t‖ ^ 2 = 0 := by
    by_cases ht0 : 0 ≤ t
    · have hle := hanti h0m ht ht0
      simp only [hζ0, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_mul] at hle
      exact le_antisymm (nonpos_of_mul_nonpos_left hle (Real.exp_pos (-2 * K * t))) (sq_nonneg _)
    · have hle := hmono ht h0m (le_of_not_ge ht0)
      simp only [hζ0, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_mul] at hle
      exact le_antisymm (nonpos_of_mul_nonpos_left hle (Real.exp_pos (2 * K * t))) (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))

/-- Every unit-torus initial condition `z₀` on `𝒞_γ` admits the canonical trivial WS
parametrization `Z₀ γ = 0`, `ζ₀ γ = 1`, `w k = z₀ k` (and any `SU(1,1)` gauge `(a_γ, b_γ)`). -/
theorem ws_initial_param_exists {V : Type*} (z₀ : V → ℂ) (hz₀ : ∀ k : V, ‖z₀ k‖ = 1) :
    (∀ k : V, z₀ k = wsMap 0 1 (z₀ k)) ∧
    ∀ a b : ℂ, ‖a‖ ^ 2 - ‖b‖ ^ 2 = 1 →
      let Z₀ := b / conj a
      let ζ₀ := a / conj a
      ‖Z₀‖ < 1 ∧ ‖ζ₀‖ = 1 ∧
      ∀ k : V, wsMap Z₀ ζ₀ (diskAut (conj a) (-b) (z₀ k)) = z₀ k := by
  refine ⟨fun k ↦ by simp [wsMap_apply], fun a b hab ↦ ?_⟩
  dsimp only
  refine ⟨(diskAut_eq_wsMap hab 0).1, (diskAut_eq_wsMap hab 0).2.1, fun k ↦ ?_⟩
  rw [← (diskAut_eq_wsMap hab (diskAut (conj a) (-b) (z₀ k))).2.2]
  have hhab : ‖conj a‖ ^ 2 - ‖-b‖ ^ 2 = 1 := by simpa [Complex.norm_conj] using hab
  rw [diskAut_comp hhab (hz₀ k).le]
  have ha2 : a * conj a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hb2 : b * conj b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h11 : a * conj a + b * conj (-b) = 1 := by
    rw [map_neg, mul_neg, ← sub_eq_add_neg, ha2, hb2]; exact_mod_cast hab
  simp only [conj_conj]
  rw [h11, show a * (-b) + b * a = 0 by ring]; simp [diskAut_apply]

private lemma one_sub_norm_sq_ge_of_riccatiVec {q : ℝ → ℂ} {Ω a b MF : ℝ} {u : ℝ → ℂ}
    (hb : 0 < b) (hba : b ≤ a) (hMF : 0 ≤ MF)
    (hu : ∀ t ∈ Set.Icc (-b) b, HasDerivWithinAt u (riccatiVec q Ω t (u t)) (Set.Icc (-b) b) t)
    (hq_bound : ∀ t ∈ Set.Icc (-b) b, ‖q t‖ ≤ MF)
    (hu_bound : ∀ t ∈ Set.Icc (-b) b, ‖u t‖ ≤ 1) :
    ∀ t ∈ Set.Icc (-b) b, (1 - ‖u 0‖ ^ 2) * Real.exp (-2 * MF * a) ≤ 1 - ‖u t‖ ^ 2 := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-b) b := ⟨by linarith, by linarith⟩
  have h1m_cont : ContinuousOn (fun r ↦ 1 - ‖u r‖ ^ 2) (Set.Icc (-b) b) :=
    continuousOn_const.sub ((continuous_norm.comp_continuousOn fun t ht ↦
      (hu t ht).continuousWithinAt).pow 2)
  have h1m_der : ∀ r ∈ Set.Icc (-b) b, HasDerivWithinAt (fun s ↦ 1 - ‖u s‖ ^ 2)
      (-2 * (q r * conj (u r)).re * (1 - ‖u r‖ ^ 2)) (Set.Icc (-b) b) r := fun r hr ↦ by
    have hre : (riccatiVec q Ω r (u r) * conj (u r)).re =
        (q r * conj (u r)).re * (1 - ‖u r‖ ^ 2) := by
      rw [riccatiVec_apply, Complex.sq_norm, Complex.normSq_apply]
      simp [Complex.mul_re, Complex.mul_im, sq]; ring
    exact ((hasDerivWithinAt_norm_sq_complex (hu r hr)).const_sub 1).congr_deriv
      (by rw [hre]; ring)
  have hre_le : ∀ r ∈ Set.Icc (-b) b, |(q r * conj (u r)).re| ≤ MF := fun r hr ↦ by
    calc |(q r * conj (u r)).re| ≤ ‖q r * conj (u r)‖ := Complex.abs_re_le_norm _
      _ = ‖q r‖ * ‖u r‖ := by rw [norm_mul, Complex.norm_conj]
      _ ≤ MF * 1 := mul_le_mul (hq_bound r hr) (hu_bound r hr) (norm_nonneg _) hMF
      _ = MF := mul_one MF
  have hmono : MonotoneOn (fun r ↦ (1 - ‖u r‖ ^ 2) * Real.exp (2 * MF * r)) (Set.Icc (-b) b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (-b) b)
      (h1m_cont.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
      (fun r hr ↦ ((h1m_der r (interior_subset hr)).mono interior_subset).fun_mul
        (hasDerivWithinAt_real_exp_mul (2 * MF) _ r))
      fun r hr ↦ by
        have hrI := interior_subset hr
        have h1m0 : 0 ≤ 1 - ‖u r‖ ^ 2 := by nlinarith [hu_bound r hrI, norm_nonneg (u r)]
        have hq0 := (abs_le.mp (hre_le r hrI)).2
        have h1 : 0 ≤ (2 * MF - 2 * (q r * conj (u r)).re) * (1 - ‖u r‖ ^ 2) :=
          mul_nonneg (by linarith) h1m0
        have h2 := mul_nonneg h1 (Real.exp_pos (2 * MF * r)).le
        linarith
  have hanti : AntitoneOn (fun r ↦ (1 - ‖u r‖ ^ 2) * Real.exp (-2 * MF * r)) (Set.Icc (-b) b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (-b) b)
      (h1m_cont.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
      (fun r hr ↦ ((h1m_der r (interior_subset hr)).mono interior_subset).fun_mul
        (hasDerivWithinAt_real_exp_mul (-2 * MF) _ r))
      fun r hr ↦ by
        have hrI := interior_subset hr
        have h1m0 : 0 ≤ 1 - ‖u r‖ ^ 2 := by nlinarith [hu_bound r hrI, norm_nonneg (u r)]
        have hq0 := (abs_le.mp (hre_le r hrI)).1
        have h1 : (-2 * MF - 2 * (q r * conj (u r)).re) * (1 - ‖u r‖ ^ 2) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) h1m0
        have h2 := mul_nonpos_of_nonpos_of_nonneg h1 (Real.exp_pos (-2 * MF * r)).le
        linarith
  have h1m0 : 0 ≤ 1 - ‖u 0‖ ^ 2 := by nlinarith [hu_bound 0 h0_mem, norm_nonneg (u 0)]
  intro t ht
  by_cases ht0 : 0 ≤ t
  · have hm := hmono h0_mem ht ht0
    simp only [mul_zero, Real.exp_zero, mul_one] at hm
    have hmul : (1 - ‖u 0‖ ^ 2) * Real.exp (-2 * MF * t) ≤ 1 - ‖u t‖ ^ 2 := by
      simpa [mul_assoc, ← Real.exp_add] using
        mul_le_mul_of_nonneg_right hm (Real.exp_pos (-2 * MF * t)).le
    exact le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [ht.2])) h1m0) hmul
  · have ha' := hanti ht h0_mem (le_of_not_ge ht0)
    simp only [mul_zero, Real.exp_zero, mul_one] at ha'
    have hmul : (1 - ‖u 0‖ ^ 2) * Real.exp (2 * MF * t) ≤ 1 - ‖u t‖ ^ 2 := by
      simpa [mul_assoc, ← Real.exp_add] using
        mul_le_mul_of_nonneg_right ha' (Real.exp_pos (2 * MF * t)).le
    exact le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [ht.1])) h1m0) hmul

/-- Coupled open-disk and unit-circle trapping for the full Table II Watanabe-Strogatz ODEs. -/
theorem ws_reduced_system_trapping {V : Type*} [Fintype V] {m c : ℕ}
    (M : ModularKuramotoGraph V m c) (elimIdx : Fin (m - 1) → V) (elimSet : Finset V)
    {w : V → ℂ} (hw : ∀ γ, ∀ k ∈ M.part.crossRatioPart γ, ‖w k‖ = 1)
    {Z ζ : ℝ → Fin c → ℂ} {ξ : ℝ → V → ℂ} {elimTerm : ℝ → Fin (m - 1) → ℂ}
    {zP : ℝ → V → ℂ} {a : ℝ} (ha : 0 < a)
    (hZ0 : ∀ γ, ‖Z 0 γ‖ < 1) (hζ0 : ∀ γ, ‖ζ 0 γ‖ = 1)
    (hξ_cont : ContinuousOn ξ (Set.Icc (-a) a))
    (hE_cont : ContinuousOn elimTerm (Set.Icc (-a) a))
    (hzP_cont : ∀ k ∈ M.part.nonIntegrablePart, ContinuousOn (fun r ↦ zP r k) (Set.Icc (-a) a))
    (hZ : ∀ t ∈ Set.Icc (-a) a, ∀ γ : Fin c,
      let F := reducedCouplingF M elimIdx elimSet w (Z t) (ζ t) (ξ t) (elimTerm t) (zP t) γ
      HasDerivWithinAt (fun r ↦ Z r γ)
        (F + Complex.I * (M.effectiveFreq γ : ℂ) * Z t γ - conj F * Z t γ ^ 2)
        (Set.Icc (-a) a) t)
    (hζ : ∀ t ∈ Set.Icc (-a) a, ∀ γ : Fin c,
      let F := reducedCouplingF M elimIdx elimSet w (Z t) (ζ t) (ξ t) (elimTerm t) (zP t) γ
      HasDerivWithinAt (fun r ↦ ζ r γ)
        ((Complex.I * (M.effectiveFreq γ : ℂ) + F * conj (Z t γ) - conj F * Z t γ) * ζ t γ)
        (Set.Icc (-a) a) t) :
    ∀ t ∈ Set.Icc (-a) a, ∀ γ : Fin c, ‖Z t γ‖ < 1 ∧ ‖ζ t γ‖ = 1 := by
  classical
  have hZ_cont : ∀ γ, ContinuousOn (fun r ↦ Z r γ) (Set.Icc (-a) a) :=
    fun γ t ht ↦ (hZ t ht γ).continuousWithinAt
  let F : Fin c → ℝ → ℂ := fun γ r ↦
    reducedCouplingF M elimIdx elimSet w (Z r) (ζ r) (ξ r) (elimTerm r) (zP r) γ
  have hζ_all : ∀ t ∈ Set.Icc (-a) a, ∀ γ : Fin c, ‖ζ t γ‖ = 1 := fun t ht γ ↦
    norm_sq_eq_one_of_skew_linear ha
      (fun r _ ↦ by simp [Complex.mul_re, Complex.conj_re, Complex.conj_im])
      (hζ0 γ) (fun r hr ↦ hζ r hr γ) t ht
  have hnorm_ws : ∀ Z ζ w : ℂ, ‖ζ‖ = 1 → ‖w‖ = 1 → ‖wsMap Z ζ w‖ ≤ 1 := fun Z ζ w hζ hw1 ↦ by
    rw [wsMap_apply, norm_div]
    by_cases hd0 : ‖1 + ζ * conj Z * w‖ = 0
    · rw [hd0, div_zero]; norm_num
    · have hid := wsMap_norm_sq_identity Z ζ w
      rw [norm_mul, hζ, hw1, one_mul, one_pow, sub_self, mul_zero] at hid
      have heq : ‖ζ * w + Z‖ = ‖1 + ζ * conj Z * w‖ := by
        nlinarith [norm_nonneg (ζ * w + Z), norm_nonneg (1 + ζ * conj Z * w)]
      rw [heq, div_self hd0]
  have hF_bound : ∃ MF : ℝ, 0 ≤ MF ∧ ∀ t ∈ Set.Icc (-a) a, ∀ γ : Fin c, ‖F γ t‖ ≤ MF := by
    obtain ⟨Mξ, hMξ⟩ := (isCompact_Icc.image_of_continuousOn hξ_cont).isBounded.subset_closedBall
      (0 : V → ℂ)
    obtain ⟨ME, hME⟩ := (isCompact_Icc.image_of_continuousOn hE_cont).isBounded.subset_closedBall
      (0 : Fin (m - 1) → ℂ)
    let gP : ℝ → ℝ := fun t ↦ ∑ k ∈ M.part.nonIntegrablePart, ‖zP t k‖
    have hgP_cont : ContinuousOn gP (Set.Icc (-a) a) :=
      continuousOn_finsetSum _ fun k hk ↦ continuous_norm.comp_continuousOn (hzP_cont k hk)
    obtain ⟨MP, hMP⟩ := (isCompact_Icc.image_of_continuousOn hgP_cont).isBounded.subset_closedBall
      (0 : ℝ)
    let Mξ' : ℝ := max Mξ 0; let ME' : ℝ := max ME 0; let MP' : ℝ := max MP 0
    have hξ_le : ∀ t ∈ Set.Icc (-a) a, ∀ k : V, ‖ξ t k‖ ≤ Mξ' := fun t ht k ↦
      (norm_le_pi_norm (ξ t) k).trans (le_trans (by simpa using hMξ ⟨t, ht, rfl⟩)
        (le_max_left _ _))
    have hE_le : ∀ t ∈ Set.Icc (-a) a, ∀ ε : Fin (m - 1), ‖elimTerm t ε‖ ≤ ME' := fun t ht ε ↦
      (norm_le_pi_norm (elimTerm t) ε).trans (le_trans (by simpa using hME ⟨t, ht, rfl⟩)
        (le_max_left _ _))
    have hMP_k : ∀ t ∈ Set.Icc (-a) a, ∀ k ∈ M.part.nonIntegrablePart, ‖zP t k‖ ≤ MP' :=
      fun t ht k hk ↦ (Finset.single_le_sum (fun u _ ↦ norm_nonneg (zP t u)) hk).trans
        (((le_abs_self _).trans (by simpa using hMP ⟨t, ht, rfl⟩)).trans (le_max_left _ _))
    let boundγ : Fin c → ℝ := fun γ ↦
      (∑ k ∈ M.part.monomialUnion \ elimSet, ‖M.crossCouplingA γ k‖) * Mξ' +
      (∑ ε : Fin (m - 1), ‖M.crossCouplingA γ (elimIdx ε)‖) * ME' +
      (∑ δ : Fin c, ∑ k ∈ M.part.crossRatioPart δ, ‖M.crossCouplingA γ k‖) +
      (∑ k ∈ M.part.nonIntegrablePart, ‖M.crossCouplingA γ k‖) * MP'
    have hbn : ∀ γ : Fin c, 0 ≤ boundγ γ := fun γ ↦ by
      have h1 : 0 ≤ Mξ' := le_max_right _ _; have h2 : 0 ≤ ME' := le_max_right _ _
      have h3 : 0 ≤ MP' := le_max_right _ _; positivity
    refine ⟨∑ γ : Fin c, boundγ γ, Finset.sum_nonneg fun γ _ ↦ hbn γ, fun t ht γ ↦ ?_⟩
    have hF_le : ‖F γ t‖ ≤ boundγ γ := by
      dsimp only [F, boundγ]; simp_rw [reducedCouplingF_apply, Finset.sum_mul]
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hξ_le t ht k) (norm_nonneg _)))
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun ε _ ↦ by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hE_le t ht ε) (norm_nonneg _)))))
        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun δ _ ↦ (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun k hk ↦ by
            rw [norm_mul]; exact (mul_le_mul_of_nonneg_left (hnorm_ws (Z t δ) (ζ t δ) (w k)
              (hζ_all t ht δ) (hw δ k hk)) (norm_nonneg _)).trans_eq (mul_one _))))))
        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hMP_k t ht k hk) (norm_nonneg _))))
    exact hF_le.trans (Finset.single_le_sum (fun δ _ ↦ hbn δ) (Finset.mem_univ γ))
  obtain ⟨MF, hMF0, hMF⟩ := hF_bound
  have hZ_all : ∀ t ∈ Set.Icc (-a) a, ∀ γ : Fin c, ‖Z t γ‖ < 1 := by
    by_contra hbad; push Not at hbad; obtain ⟨t_bad, ht_bad, γ_bad, hnorm_bad⟩ := hbad
    have hle : -a ≤ a := by linarith
    let ZExt : ℝ → Fin c → ℂ := fun s γ ↦ Z (Set.projIcc (-a) a hle s) γ
    have hZExt_cont : ∀ γ : Fin c, Continuous fun s ↦ ZExt s γ := fun γ ↦
      (hZ_cont γ).comp_continuous (continuous_subtype_val.comp continuous_projIcc)
        fun s ↦ (Set.projIcc (-a) a hle s).2
    let S : Set ℝ := Set.Icc 0 a ∩ ⋃ γ : Fin c,
      ((fun s ↦ ‖ZExt s γ‖) ⁻¹' Set.Ici 1 ∪ (fun s ↦ ‖ZExt (-s) γ‖) ⁻¹' Set.Ici 1)
    have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_iUnion_of_finite fun γ ↦
      (isClosed_Ici.preimage (hZExt_cont γ).norm).union
        (isClosed_Ici.preimage ((hZExt_cont γ).comp continuous_neg).norm))
    have hS_ne : S.Nonempty := by
      by_cases ht0 : 0 ≤ t_bad
      · exact ⟨t_bad, ⟨ht0, ht_bad.2⟩, Set.mem_iUnion.mpr ⟨γ_bad, Or.inl (by
          simpa [ZExt, Set.projIcc_of_mem hle ht_bad] using hnorm_bad)⟩⟩
      · exact ⟨-t_bad, ⟨by linarith, by linarith [ht_bad.1]⟩, Set.mem_iUnion.mpr ⟨γ_bad, Or.inr (by
          simpa [ZExt, Set.projIcc_of_mem hle ht_bad] using hnorm_bad)⟩⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ hx ↦ hx.1.1⟩
    let t₀ : ℝ := sInf S
    have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1.1 fun h0 ↦ by
      have ht₀0 : t₀ = 0 := h0.symm; rw [ht₀0] at ht₀_mem
      obtain ⟨γ, hγ⟩ := Set.mem_iUnion.mp ht₀_mem.2
      have h0m : (0 : ℝ) ∈ Set.Icc (-a) a := ⟨by linarith, by linarith⟩
      rcases hγ with hγ | hγ <;> [have := hγ; have := hγ] <;>
        simp only [Set.mem_preimage, Set.mem_Ici, neg_zero, ZExt,
          Set.projIcc_of_mem hle h0m] at this <;> linarith [hZ0 γ]
    have ht₀_le : t₀ ≤ a := ht₀_mem.1.2
    obtain ⟨γ₀, hγ₀⟩ := Set.mem_iUnion.mp ht₀_mem.2
    have hIoo_lt : ∀ r ∈ Set.Ioo (-t₀) t₀, ‖Z r γ₀‖ < 1 := fun r hr ↦ by
      by_contra hr1; push Not at hr1
      have hrm : r ∈ Set.Icc (-a) a := ⟨by linarith [hr.1], by linarith [hr.2]⟩
      have habs : |r| ∈ S := ⟨⟨abs_nonneg r, abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩⟩,
        Set.mem_iUnion.mpr ⟨γ₀, by
          by_cases hr0 : 0 ≤ r
          · exact Or.inl (by simpa [ZExt, abs_of_nonneg hr0, Set.projIcc_of_mem hle hrm] using hr1)
          · exact Or.inr (by
              simpa [ZExt, abs_of_neg (lt_of_not_ge hr0), Set.projIcc_of_mem hle hrm] using hr1)⟩⟩
      linarith [csInf_le hS_bdd habs, abs_lt.mpr hr]
    have hIcc_le : ∀ r ∈ Set.Icc (-t₀) t₀, ‖Z r γ₀‖ ≤ 1 := fun r hr ↦ by
      have hcl : Set.Ioo (-t₀) t₀ ⊆ {s : ℝ | ‖ZExt s γ₀‖ ≤ 1} := fun s hs ↦ by
        have hsm : s ∈ Set.Icc (-a) a := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        simpa [ZExt, Set.projIcc_of_mem hle hsm] using (hIoo_lt s hs).le
      have hmem := (isClosed_Iic.preimage (hZExt_cont γ₀).norm).closure_subset_iff.mpr hcl
      rw [closure_Ioo (by linarith : (-t₀ : ℝ) ≠ t₀)] at hmem
      have hrm : r ∈ Set.Icc (-a) a := ⟨by linarith [hr.1], by linarith [hr.2]⟩
      simpa [ZExt, Set.projIcc_of_mem hle hrm] using hmem hr
    have hsub : Set.Icc (-t₀) t₀ ⊆ Set.Icc (-a) a := fun _ hs ↦
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hlow := one_sub_norm_sq_ge_of_riccatiVec (Ω := M.effectiveFreq γ₀) ht₀_pos ht₀_le hMF0
      (fun r hr ↦ ((hZ r (hsub hr) γ₀).congr_deriv (by dsimp only [F]; rw [riccatiVec_apply])).mono
        hsub) (fun r hr ↦ hMF r (hsub hr) γ₀) hIcc_le
    have hpos : 0 < (1 - ‖Z 0 γ₀‖ ^ 2) * Real.exp (-2 * MF * a) :=
      mul_pos (by nlinarith [hZ0 γ₀, norm_nonneg (Z 0 γ₀)]) (Real.exp_pos _)
    have hpt : ‖Z t₀ γ₀‖ < 1 := by
      have := hlow t₀ ⟨by linarith, le_rfl⟩; nlinarith [norm_nonneg (Z t₀ γ₀)]
    have hnt : ‖Z (-t₀) γ₀‖ < 1 := by
      have := hlow (-t₀) ⟨le_rfl, by linarith⟩; nlinarith [norm_nonneg (Z (-t₀) γ₀)]
    rcases hγ₀ with hγ₀ | hγ₀
    · have hm : t₀ ∈ Set.Icc (-a) a := ⟨by linarith, ht₀_le⟩
      simp only [Set.mem_preimage, Set.mem_Ici, ZExt, Set.projIcc_of_mem hle hm] at hγ₀; linarith
    · have hm : -t₀ ∈ Set.Icc (-a) a := ⟨by linarith, by linarith⟩
      simp only [Set.mem_preimage, Set.mem_Ici, ZExt, Set.projIcc_of_mem hle hm] at hγ₀; linarith
  exact fun t ht γ ↦ ⟨hZ_all t ht γ, hζ_all t ht γ⟩

end Papers.arxiv_2607_02617
