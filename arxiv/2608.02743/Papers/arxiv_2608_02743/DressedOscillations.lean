module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Liu, "Ramp, Plateau, and Wormholes
   without Averaging, and Hyper-non-perturbative Structures in Gravity", arXiv:2608.02743 (v2),
   https://arxiv.org/abs/2608.02743. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2608_02743.GaussianWick
public import Papers.arxiv_2608_02743.GutzwillerRamp

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Dressed Resolvents and Rapid Macroscopic Oscillations in the Density of States

Formalization of Section 1.2 eq (1.13) and Section 2.3 (`arXiv:2608.02743v2`,
`erratic_draft_revised.tex`):
- Section 1.2 eq (1.13): exact evaluation showing that the printed imaginary
  cosine argument `cos(2π i N̄ - 2 i φ)` evaluates to `cosh(2π N̄ - 2φ)` on real `N̄, φ`,
  together with the sharp repair matching eq (2.60).
- Section 2.3 (`\label{eub}`--`\label{uj1}`): spectral determinant branches `Δ_±`, real-axis
  determinant `D = Δ_+ + Δ_-`, inverse determinants `Δ_±⁻¹`, cis/trans dipole components
  `𝓩^{s₁}_{s₂}`, dipole background `Z_2`, Gaussian Wick expectations, zero-pole cancellation,
  trans-bound resolvents `R̂^-_{++}` / `R̂^+_{--}`, and the dressed density
  of states.

All proofs use only standard Lean axioms.

## Formalization Notes

* Section 1.2 eq (1.13) (`\label{1edos}`, `erratic_draft_revised.tex:602`) prints an extraneous
  factor of `i` inside `cos(2π i N̄(E) - 2 i φ)`, which evaluates on real arguments to
  `cosh(2π N̄(E) - 2 φ)` rather than `cos(2π N̄(E) - 2 φ)` as derived in Section 2.3 eq (2.60).
  Formalized in `dressedDOS_eq_1_13_erratum` and repaired in
  `dressedDOS_eq_1_13_repair`.
-/

public section

namespace Papers.arxiv_2608_02743

open Asymptotics Complex Filter MeasureTheory
open scoped Topology

/-! ### Section 1.2 eq (1.13): Erratum Disproof and Sharp Repair -/

section Eq113Erratum

/-- Expression printed in Section 1.2 eq (1.13), with the stray `i`. -/
noncomputable def dressedDOSCorrEq113 (gHat c Nbar phi : ℝ) : ℂ :=
  -((Real.pi : ℂ)⁻¹ * cexp ((gHat - c : ℝ) : ℂ) *
    Complex.cos (2 * (Real.pi : ℂ) * I * (Nbar : ℂ) - 2 * I * (phi : ℂ)))

theorem dressedDOSCorrEq113_def : dressedDOSCorrEq113 = fun (gHat c Nbar phi : ℝ) ↦
    -((Real.pi : ℂ)⁻¹ * cexp ((gHat - c : ℝ) : ℂ) *
      Complex.cos (2 * (Real.pi : ℂ) * I * (Nbar : ℂ) - 2 * I * (phi : ℂ))) := by rfl

@[simp] theorem dressedDOSCorrEq113_apply (gHat c Nbar phi : ℝ) :
    dressedDOSCorrEq113 gHat c Nbar phi = -((Real.pi : ℂ)⁻¹ * cexp ((gHat - c : ℝ) : ℂ) *
      Complex.cos (2 * (Real.pi : ℂ) * I * (Nbar : ℂ) - 2 * I * (phi : ℂ))) := by rfl

/-- Repaired oscillatory DOS correction `-(1/π) exp(ĝ - c) cos(2π N̄ - 2φ)` (eq 2.60). -/
noncomputable def dressedDOSCorr (gHat c Nbar phi : ℝ) : ℝ :=
  -(Real.pi⁻¹ * Real.exp (gHat - c) * Real.cos (2 * Real.pi * Nbar - 2 * phi))

theorem dressedDOSCorr_def : dressedDOSCorr = fun gHat c Nbar phi ↦
    -(Real.pi⁻¹ * Real.exp (gHat - c) * Real.cos (2 * Real.pi * Nbar - 2 * phi)) := by rfl

@[simp] theorem dressedDOSCorr_apply (gHat c Nbar phi : ℝ) : dressedDOSCorr gHat c Nbar phi =
    -(Real.pi⁻¹ * Real.exp (gHat - c) * Real.cos (2 * Real.pi * Nbar - 2 * phi)) := by rfl

private lemma cos_lt_cosh_of_ne_zero {x : ℝ} (hx : x ≠ 0) : Real.cos x < Real.cosh x := by
  have hne : Real.exp (x / 2) ≠ Real.exp (-(x / 2)) := fun h ↦
    hx (by have := Real.exp_injective h; linarith)
  have hsq : 0 < (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have h1 : Real.exp (x / 2) * Real.exp (x / 2) = Real.exp x := by rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (-(x / 2)) * Real.exp (-(x / 2)) = Real.exp (-x) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by rw [← Real.exp_add]; simp
  exact lt_of_le_of_lt (Real.cos_le_one x) (by rw [Real.cosh_eq]; nlinarith)

/-- Erratum disproof for eq (1.13): on real arguments, the printed formula
equals `-(1/π) exp(ĝ - c) cosh(2π N̄ - 2φ)` and strictly differs from `dressedDOSCorr` whenever
`2π N̄ - 2φ ≠ 0`. -/
theorem dressedDOS_eq_1_13_erratum (gHat c Nbar phi : ℝ) :
    dressedDOSCorrEq113 gHat c Nbar phi =
        ((-(Real.pi⁻¹ * Real.exp (gHat - c) * Real.cosh (2 * Real.pi * Nbar - 2 * phi)) : ℝ) : ℂ) ∧
      (2 * Real.pi * Nbar - 2 * phi ≠ 0 →
        dressedDOSCorrEq113 gHat c Nbar phi ≠ (dressedDOSCorr gHat c Nbar phi : ℂ) ∧
          (dressedDOSCorrEq113 gHat c Nbar phi).re < dressedDOSCorr gHat c Nbar phi) := by
  have heq : dressedDOSCorrEq113 gHat c Nbar phi =
      ((-(Real.pi⁻¹ * Real.exp (gHat - c) *
        Real.cosh (2 * Real.pi * Nbar - 2 * phi)) : ℝ) : ℂ) := by
    rw [dressedDOSCorrEq113_apply,
      show 2 * (Real.pi : ℂ) * I * (Nbar : ℂ) - 2 * I * (phi : ℂ) =
        ((2 * Real.pi * Nbar - 2 * phi : ℝ) : ℂ) * I by push_cast; ring,
      Complex.cos_mul_I, ← Complex.ofReal_cosh, ← Complex.ofReal_exp]
    push_cast; ring
  refine ⟨heq, fun hne ↦ ?_⟩
  have hlt : (dressedDOSCorrEq113 gHat c Nbar phi).re < dressedDOSCorr gHat c Nbar phi := by
    rw [heq, Complex.ofReal_re, dressedDOSCorr_apply]
    have hpos : 0 < Real.pi⁻¹ * Real.exp (gHat - c) :=
      mul_pos (inv_pos.mpr Real.pi_pos) (Real.exp_pos _)
    nlinarith [cos_lt_cosh_of_ne_zero hne]
  exact ⟨fun h ↦ hlt.ne (by rw [h, Complex.ofReal_re]), hlt⟩

/-- Sharp repair of eq (1.13): removing the stray `i` matches the trans-bound
resolvent imaginary part in eq (2.60). -/
theorem dressedDOS_eq_1_13_repair (gHat c Nbar phi : ℝ) :
    -(Real.pi⁻¹ * (I * cexp ((gHat - c : ℝ) : ℂ) *
        cexp (I * ((2 * Real.pi * Nbar - 2 * phi : ℝ) : ℂ))).im) =
      dressedDOSCorr gHat c Nbar phi := by
  rw [dressedDOSCorr_apply, ← Complex.ofReal_exp,
    show I * ((2 * Real.pi * Nbar - 2 * phi : ℝ) : ℂ) =
      ((2 * Real.pi * Nbar - 2 * phi : ℝ) : ℂ) * I by ring,
    mul_assoc, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re]
  ring

end Eq113Erratum

/-! ### Section 2.3: Spectral Determinants and Dipole Decomposition -/

section SpectralDeterminant

/-- Upper-half-plane spectral determinant branch `Δ_+ = C exp(-i π N̄ + Y)` (eq 2.37). -/
noncomputable def deltaPlus (C : ℂ) (Nbar : ℝ) (Y : ℂ) : ℂ :=
  C * cexp (-I * (Real.pi : ℂ) * (Nbar : ℂ) + Y)

theorem deltaPlus_def : deltaPlus = fun (C : ℂ) (Nbar : ℝ) (Y : ℂ) ↦
    C * cexp (-I * (Real.pi : ℂ) * (Nbar : ℂ) + Y) := by rfl

@[simp] theorem deltaPlus_apply (C : ℂ) (Nbar : ℝ) (Y : ℂ) :
    deltaPlus C Nbar Y = C * cexp (-I * (Real.pi : ℂ) * (Nbar : ℂ) + Y) := by rfl

/-- Lower-half-plane spectral determinant branch `Δ_- = (Δ_+)^*` (eq 2.37). -/
noncomputable def deltaMinus (C : ℂ) (Nbar : ℝ) (Y : ℂ) : ℂ :=
  starRingEnd ℂ (deltaPlus C Nbar Y)

theorem deltaMinus_def : deltaMinus = fun C Nbar Y ↦ starRingEnd ℂ (deltaPlus C Nbar Y) := by rfl

@[simp] theorem deltaMinus_apply (C : ℂ) (Nbar : ℝ) (Y : ℂ) :
    deltaMinus C Nbar Y = starRingEnd ℂ (deltaPlus C Nbar Y) := by rfl

/-- Branch-indexed spectral determinant `Δ_s` (`true` = `+`, `false` = `-`). -/
noncomputable def deltaBranch (s : Bool) (C : ℂ) (Nbar : ℝ) (Y : ℂ) : ℂ :=
  if s then deltaPlus C Nbar Y else deltaMinus C Nbar Y

theorem deltaBranch_def : deltaBranch = fun s C Nbar Y ↦
    if s then deltaPlus C Nbar Y else deltaMinus C Nbar Y := by rfl

@[simp] theorem deltaBranch_apply (s : Bool) (C : ℂ) (Nbar : ℝ) (Y : ℂ) :
    deltaBranch s C Nbar Y = if s then deltaPlus C Nbar Y else deltaMinus C Nbar Y := by rfl

/-- Real-axis spectral determinant `D = Δ_+ + Δ_-` (eq 2.39 `\label{DD}`). -/
noncomputable def spectralDet (C : ℂ) (Nbar : ℝ) (Y : ℂ) : ℂ :=
  deltaPlus C Nbar Y + deltaMinus C Nbar Y

theorem spectralDet_def : spectralDet = fun C Nbar Y ↦
    deltaPlus C Nbar Y + deltaMinus C Nbar Y := by rfl

@[simp] theorem spectralDet_apply (C : ℂ) (Nbar : ℝ) (Y : ℂ) :
    spectralDet C Nbar Y = deltaPlus C Nbar Y + deltaMinus C Nbar Y := by rfl

/-- Upper-half-plane inverse determinant `D̃_+ = Δ_+⁻¹` (eq 2.38 `\label{inD}`). -/
noncomputable def invSpectralDetPlus (C : ℂ) (Nbar : ℝ) (Y : ℂ) : ℂ := (deltaPlus C Nbar Y)⁻¹

theorem invSpectralDetPlus_def : invSpectralDetPlus = fun C Nbar Y ↦ (deltaPlus C Nbar Y)⁻¹ := by
  rfl

@[simp] theorem invSpectralDetPlus_apply (C : ℂ) (Nbar : ℝ) (Y : ℂ) :
    invSpectralDetPlus C Nbar Y = (deltaPlus C Nbar Y)⁻¹ := by rfl

/-- Lower-half-plane inverse determinant `D̃_- = Δ_-⁻¹` (eq 2.38 `\label{inD}`). -/
noncomputable def invSpectralDetMinus (C : ℂ) (Nbar : ℝ) (Y : ℂ) : ℂ := (deltaMinus C Nbar Y)⁻¹

theorem invSpectralDetMinus_def : invSpectralDetMinus = fun C Nbar Y ↦ (deltaMinus C Nbar Y)⁻¹ := by
  rfl

@[simp] theorem invSpectralDetMinus_apply (C : ℂ) (Nbar : ℝ) (Y : ℂ) :
    invSpectralDetMinus C Nbar Y = (deltaMinus C Nbar Y)⁻¹ := by rfl

/-- Dipole component `𝓩^{s₁}_{s₂}(E₁, E₂) = Δ_{s₁}(E₁) Δ_{s₂}⁻¹(E₂)` (eq 2.41). -/
noncomputable def dipoleComponent (s₁ s₂ : Bool) (C₁ C₂ : ℂ) (Nbar₁ Nbar₂ : ℝ) (Y₁ Y₂ : ℂ) : ℂ :=
  deltaBranch s₁ C₁ Nbar₁ Y₁ * (deltaBranch s₂ C₂ Nbar₂ Y₂)⁻¹

theorem dipoleComponent_def : dipoleComponent = fun s₁ s₂ C₁ C₂ Nbar₁ Nbar₂ Y₁ Y₂ ↦
    deltaBranch s₁ C₁ Nbar₁ Y₁ * (deltaBranch s₂ C₂ Nbar₂ Y₂)⁻¹ := by rfl

@[simp] theorem dipoleComponent_apply (s₁ s₂ : Bool) (C₁ C₂ : ℂ) (Nbar₁ Nbar₂ : ℝ) (Y₁ Y₂ : ℂ) :
    dipoleComponent s₁ s₂ C₁ C₂ Nbar₁ Nbar₂ Y₁ Y₂ =
      deltaBranch s₁ C₁ Nbar₁ Y₁ * (deltaBranch s₂ C₂ Nbar₂ Y₂)⁻¹ := by rfl

/-- Dipole background `Z_2(E₁, E₂^s) = D(E₁) Δ_s⁻¹(E₂)` (eq 2.40 `\label{Dip}`). -/
noncomputable def dipoleBackground (s : Bool) (C₁ C₂ : ℂ) (Nbar₁ Nbar₂ : ℝ) (Y₁ Y₂ : ℂ) : ℂ :=
  spectralDet C₁ Nbar₁ Y₁ * (deltaBranch s C₂ Nbar₂ Y₂)⁻¹

theorem dipoleBackground_def : dipoleBackground = fun s C₁ C₂ Nbar₁ Nbar₂ Y₁ Y₂ ↦
    spectralDet C₁ Nbar₁ Y₁ * (deltaBranch s C₂ Nbar₂ Y₂)⁻¹ := by rfl

@[simp] theorem dipoleBackground_apply (s : Bool) (C₁ C₂ : ℂ) (Nbar₁ Nbar₂ : ℝ) (Y₁ Y₂ : ℂ) :
    dipoleBackground s C₁ C₂ Nbar₁ Nbar₂ Y₁ Y₂ =
      spectralDet C₁ Nbar₁ Y₁ * (deltaBranch s C₂ Nbar₂ Y₂)⁻¹ := by rfl

/-- The real-axis spectral determinant `D = Δ_+ + Δ_-` is strictly real-valued. -/
theorem spectralDet_im_eq_zero (C : ℂ) (Nbar : ℝ) (Y : ℂ) : (spectralDet C Nbar Y).im = 0 := by
  rw [spectralDet_apply, deltaMinus_apply, Complex.add_im, Complex.conj_im, add_neg_cancel]

/-- Non-exact inversion of the Gutzwiller spectral determinant (eq 2.34 `\label{inED}`):
whenever `C ≠ 0`, `D(E) D̃_+(E) ≠ 1`. -/
theorem spectralDet_mul_invSpectralDetPlus_ne_one {C : ℂ} (hC : C ≠ 0) (Nbar : ℝ) (Y : ℂ) :
    spectralDet C Nbar Y * invSpectralDetPlus C Nbar Y ≠ 1 := by
  have hdp : deltaPlus C Nbar Y ≠ 0 := mul_ne_zero hC (Complex.exp_ne_zero _)
  have hdm : deltaMinus C Nbar Y ≠ 0 := by
    rw [deltaMinus_apply]; exact (map_ne_zero (starRingEnd ℂ)).mpr hdp
  rw [spectralDet_apply, invSpectralDetPlus_apply, add_mul, mul_inv_cancel₀ hdp]
  intro h
  have h0 : deltaMinus C Nbar Y * (deltaPlus C Nbar Y)⁻¹ = 0 := by linear_combination h
  exact mul_ne_zero hdm (inv_ne_zero hdp) h0

/-- Dipole background decomposes into cis and trans components (eq 2.40 `\label{Dip}`). -/
theorem dipoleBackground_eq_add (s : Bool) (C₁ C₂ : ℂ) (Nbar₁ Nbar₂ : ℝ) (Y₁ Y₂ : ℂ) :
    dipoleBackground s C₁ C₂ Nbar₁ Nbar₂ Y₁ Y₂ =
      dipoleComponent true s C₁ C₂ Nbar₁ Nbar₂ Y₁ Y₂ +
        dipoleComponent false s C₁ C₂ Nbar₁ Nbar₂ Y₁ Y₂ := by
  simp [dipoleBackground_apply, dipoleComponent_apply, spectralDet_apply, add_mul]

/-- Conjugate symmetries `𝓩^-_- = (𝓩^+_+)^*` and `𝓩^+_- = (𝓩^-_+)^*` (eqs 2.42--2.43). -/
theorem dipoleComponent_conj (C₁ C₂ : ℂ) (Nbar₁ Nbar₂ : ℝ) (Y₁ Y₂ : ℂ) :
    dipoleComponent false false C₁ C₂ Nbar₁ Nbar₂ Y₁ Y₂ =
        starRingEnd ℂ (dipoleComponent true true C₁ C₂ Nbar₁ Nbar₂ Y₁ Y₂) ∧
      dipoleComponent true false C₁ C₂ Nbar₁ Nbar₂ Y₁ Y₂ =
        starRingEnd ℂ (dipoleComponent false true C₁ C₂ Nbar₁ Nbar₂ Y₁ Y₂) := by
  constructor <;> simp [dipoleComponent_apply, deltaBranch_apply, deltaMinus_apply]

/-- Explicit cis-dipole formula (eq 2.42 `\label{zz1}`): for `C₁ = C₂ = r exp(i φ)` (`r > 0`),
`𝓩^+_+ = exp(i π (N̄₂ - N̄₁)) exp(Y₁ - Y₂)`. -/
theorem dipoleComponent_cis_eq {r : ℝ} (hr : 0 < r) (phi Nbar₁ Nbar₂ : ℝ) (Y₁ Y₂ : ℂ) :
    let C : ℂ := (r : ℂ) * cexp (I * (phi : ℂ))
    dipoleComponent true true C C Nbar₁ Nbar₂ Y₁ Y₂ =
      cexp (I * (Real.pi : ℂ) * ((Nbar₂ - Nbar₁ : ℝ) : ℂ)) * cexp (Y₁ - Y₂) := by
  intro C
  have hC : C ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
  simp only [dipoleComponent_apply, deltaBranch_apply, ite_true, deltaPlus_apply, mul_inv,
    ← Complex.exp_neg]
  rw [mul_assoc, mul_left_comm (cexp _), ← mul_assoc C C⁻¹, mul_inv_cancel₀ hC, one_mul,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- Explicit trans-dipole formula (eq 2.43 `\label{zz2}`): for `C₁ = C₂ = r exp(i φ)` (`r > 0`),
`𝓩^-_+ = exp(-2i φ) exp(i π (N̄₂ + N̄₁)) exp(Y₁^* - Y₂)`. -/
theorem dipoleComponent_trans_eq {r : ℝ} (hr : 0 < r) (phi Nbar₁ Nbar₂ : ℝ) (Y₁ Y₂ : ℂ) :
    let C : ℂ := (r : ℂ) * cexp (I * (phi : ℂ))
    dipoleComponent false true C C Nbar₁ Nbar₂ Y₁ Y₂ =
      cexp (-2 * I * (phi : ℂ)) * cexp (I * (Real.pi : ℂ) * ((Nbar₂ + Nbar₁ : ℝ) : ℂ)) *
        cexp (starRingEnd ℂ Y₁ - Y₂) := by
  intro C
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  simp only [dipoleComponent_apply, deltaBranch_apply, Bool.false_eq_true, ite_false, ite_true,
    deltaMinus_apply, deltaPlus_apply, C, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
    map_add, map_neg, Complex.conj_I, mul_inv, ← Complex.exp_neg]
  rw [show (r : ℂ) * cexp (-I * (phi : ℂ)) *
      cexp (- -I * (Real.pi : ℂ) * (Nbar₁ : ℂ) + (starRingEnd ℂ) Y₁) *
      ((r : ℂ)⁻¹ * cexp (-(I * (phi : ℂ))) *
        cexp (-(-I * (Real.pi : ℂ) * (Nbar₂ : ℂ) + Y₂))) =
      ((r : ℂ) * (r : ℂ)⁻¹) * (cexp (-I * (phi : ℂ)) * cexp (-(I * (phi : ℂ))) *
        cexp (- -I * (Real.pi : ℂ) * (Nbar₁ : ℂ) + (starRingEnd ℂ) Y₁) *
        cexp (-(-I * (Real.pi : ℂ) * (Nbar₂ : ℂ) + Y₂))) by ring,
    mul_inv_cancel₀ hr0, one_mul]
  simp only [← Complex.exp_add]; congr 1; push_cast; ring

end SpectralDeterminant

/-! ### Section 2.3: Gaussian Two-Point Functions, Wick Rules, and Zero-Pole Cancellation -/

section GaussianDipoleCalculus

/-- Same-branch two-point correlation `g_{++}(E₁, E₂) = F{Y_+(E₁) Y_+(E₂)}` (eq 2.47). -/
def gPlusPlus {k : ℕ} (c : ℝ → Fin k → ℂ) (E₁ E₂ : ℝ) : ℂ := ∑ i, c E₁ i * c E₂ i

theorem gPlusPlus_def {k : ℕ} (c : ℝ → Fin k → ℂ) :
    gPlusPlus c = fun E₁ E₂ ↦ ∑ i, c E₁ i * c E₂ i := by rfl

@[simp] theorem gPlusPlus_apply {k : ℕ} (c : ℝ → Fin k → ℂ) (E₁ E₂ : ℝ) :
    gPlusPlus c E₁ E₂ = ∑ i, c E₁ i * c E₂ i := by rfl

/-- Conjugate same-branch correlation `g_{--}(E₁, E₂) = F{Y_-(E₁) Y_-(E₂)}` (eq 2.48). -/
def gMinusMinus {k : ℕ} (c : ℝ → Fin k → ℂ) (E₁ E₂ : ℝ) : ℂ := ∑ i, star (c E₁ i) * star (c E₂ i)

theorem gMinusMinus_def {k : ℕ} (c : ℝ → Fin k → ℂ) :
    gMinusMinus c = fun E₁ E₂ ↦ ∑ i, star (c E₁ i) * star (c E₂ i) := by rfl

@[simp] theorem gMinusMinus_apply {k : ℕ} (c : ℝ → Fin k → ℂ) (E₁ E₂ : ℝ) :
    gMinusMinus c E₁ E₂ = ∑ i, star (c E₁ i) * star (c E₂ i) := by rfl

/-- Cross-branch two-point correlation `g_{+-}(E₁, E₂) = F{Y_+(E₁) Y_-(E₂)}` (eq 2.44). -/
def gPlusMinus {k : ℕ} (c : ℝ → Fin k → ℂ) (E₁ E₂ : ℝ) : ℂ := ∑ i, c E₁ i * star (c E₂ i)

theorem gPlusMinus_def {k : ℕ} (c : ℝ → Fin k → ℂ) :
    gPlusMinus c = fun E₁ E₂ ↦ ∑ i, c E₁ i * star (c E₂ i) := by rfl

@[simp] theorem gPlusMinus_apply {k : ℕ} (c : ℝ → Fin k → ℂ) (E₁ E₂ : ℝ) :
    gPlusMinus c E₁ E₂ = ∑ i, c E₁ i * star (c E₂ i) := by rfl

/-- Symmetry `g_{++}(E₁, E₂) = g_{++}(E₂, E₁)`, conjugation `g_{--} = (g_{++})^*`, and
Hermitian symmetry `g_{+-}^*(E₁, E₂) = g_{+-}(E₂, E₁)` (eqs 2.45, 2.47--2.48). -/
theorem twoPoint_symmetries {k : ℕ} (c : ℝ → Fin k → ℂ) (E₁ E₂ : ℝ) :
    gPlusPlus c E₁ E₂ = gPlusPlus c E₂ E₁ ∧
      gMinusMinus c E₁ E₂ = star (gPlusPlus c E₁ E₂) ∧
      star (gPlusMinus c E₁ E₂) = gPlusMinus c E₂ E₁ := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [gPlusPlus_apply]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  · simp only [gMinusMinus_apply, gPlusPlus_apply, star_sum, star_mul]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  · simp only [gPlusMinus_apply, star_sum, star_mul, star_star]

/-- First-moment Gaussian Wick identity `F{B e^A} = (F{B} + F{BA}_c) F{e^A}` (Sec. 2.3). -/
theorem gaussianExpectation_wick_first {k : ℕ} (b₀ a₀ : ℂ) (b a : Fin k → ℂ) :
    gaussianExpectation k (fun ω ↦ (b₀ + gaussianLin b ω) * cexp (a₀ + gaussianLin a ω)) =
      (gaussianExpectation k (fun ω ↦ b₀ + gaussianLin b ω) +
        gaussianExpectation k (fun ω ↦ gaussianLin b ω * gaussianLin a ω)) *
        gaussianExpectation k (fun ω ↦ cexp (a₀ + gaussianLin a ω)) := by
  rw [gaussianExpectation_lin_mul_cexp, gaussianExpectation_add (integrable_const b₀)
    (integrable_lin b), gaussianExpectation_const, gaussianExpectation_lin_eq_zero, add_zero,
    gaussianExpectation_lin_mul_lin, gaussianExpectation_cexp_lin]

private lemma sum_sub_sq_div_two {k : ℕ} (u v : Fin k → ℂ) :
    (∑ i, (u i - v i) ^ 2) / 2 =
      (∑ i, u i * u i) / 2 + (∑ i, v i * v i) / 2 - ∑ i, v i * u i := by
  have h1 : ∑ i, (u i - v i) ^ 2 = ∑ i, u i * u i + ∑ i, v i * v i - 2 * ∑ i, v i * u i := by
    simp only [sub_sq, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    have hcomm : ∑ i, u i * v i = ∑ i, v i * u i := Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    simp_rw [sq]; rw [hcomm]; ring
  rw [h1]; ring

/-- Filtered exponential `F{e^{Y₁ - Y₂}}` in terms of `g_{++}` (eq 2.52 `\label{eonr}`). -/
theorem gaussianExpectation_cexp_sub {k : ℕ} (c : ℝ → Fin k → ℂ) (E₁ E₂ : ℝ) :
    gaussianExpectation k (fun ω ↦ cexp (gaussianLin (c E₁) ω - gaussianLin (c E₂) ω)) =
      cexp (gPlusPlus c E₁ E₁ / 2 + gPlusPlus c E₂ E₂ / 2 - gPlusPlus c E₁ E₂) := by
  have hfun : (fun ω ↦ cexp (gaussianLin (c E₁) ω - gaussianLin (c E₂) ω)) =
      fun ω ↦ cexp (0 + gaussianLin (c E₁ - c E₂) ω) := by ext ω; simp [gaussianLin_sub]
  rw [hfun, gaussianExpectation_cexp_lin, zero_add]
  simp only [Pi.sub_apply]
  rw [sum_sub_sq_div_two, ← gPlusPlus_apply, ← gPlusPlus_apply, ← gPlusPlus_apply,
    (twoPoint_symmetries c E₂ E₁).1]

/-- Filtered cross-branch exponential `F{e^{Y₁^* - Y₂}}` (eq 2.51 `\label{sp22}`). -/
theorem gaussianExpectation_cexp_star_sub {k : ℕ} (c : ℝ → Fin k → ℂ) (E₁ E₂ : ℝ) :
    gaussianExpectation k (fun ω ↦ cexp (star (gaussianLin (c E₁) ω) - gaussianLin (c E₂) ω)) =
      cexp (gMinusMinus c E₁ E₁ / 2 + gPlusPlus c E₂ E₂ / 2 - gPlusMinus c E₂ E₁) := by
  have hfun : (fun ω ↦ cexp (star (gaussianLin (c E₁) ω) - gaussianLin (c E₂) ω)) =
      fun ω ↦ cexp (0 + gaussianLin (star (c E₁) - c E₂) ω) := by
    ext ω; simp [star_gaussianLin, gaussianLin_sub]
  rw [hfun, gaussianExpectation_cexp_lin, zero_add]
  simp only [Pi.sub_apply, Pi.star_apply]
  rw [sum_sub_sq_div_two (fun i ↦ star (c E₁ i)) (c E₂)]
  simp only [gMinusMinus_apply, gPlusPlus_apply, gPlusMinus_apply]

/-- Filtered cis-dipole expectation (eq 2.52 `\label{eonr}`). -/
theorem gaussianExpectation_dipoleCis {k : ℕ} {r : ℝ} (hr : 0 < r) (phi : ℝ)
    (Nbar : ℝ → ℝ) (c : ℝ → Fin k → ℂ) (E₁ E₂ : ℝ) :
    let C : ℂ := (r : ℂ) * cexp (I * (phi : ℂ))
    gaussianExpectation k (fun ω ↦ dipoleComponent true true C C (Nbar E₁) (Nbar E₂)
          (gaussianLin (c E₁) ω) (gaussianLin (c E₂) ω)) =
      cexp (I * (Real.pi : ℂ) * ((Nbar E₂ - Nbar E₁ : ℝ) : ℂ) +
        gPlusPlus c E₁ E₁ / 2 + gPlusPlus c E₂ E₂ / 2 - gPlusPlus c E₁ E₂) := by
  intro C
  have hfun : (fun ω ↦ dipoleComponent true true C C (Nbar E₁) (Nbar E₂)
        (gaussianLin (c E₁) ω) (gaussianLin (c E₂) ω)) =
      fun ω ↦ cexp (I * (Real.pi : ℂ) * ((Nbar E₂ - Nbar E₁ : ℝ) : ℂ)) *
        cexp (gaussianLin (c E₁) ω - gaussianLin (c E₂) ω) := by
    ext ω; exact dipoleComponent_cis_eq hr phi (Nbar E₁) (Nbar E₂) _ _
  rw [hfun, gaussianExpectation_const_mul, gaussianExpectation_cexp_sub, ← Complex.exp_add]
  congr 1; ring

/-- Filtered trans-dipole expectation (eq 2.53 `\label{eonr1}`). -/
theorem gaussianExpectation_dipoleTrans {k : ℕ} {r : ℝ} (hr : 0 < r) (phi : ℝ)
    (Nbar : ℝ → ℝ) (c : ℝ → Fin k → ℂ) (E₁ E₂ : ℝ) :
    let C : ℂ := (r : ℂ) * cexp (I * (phi : ℂ))
    gaussianExpectation k (fun ω ↦ dipoleComponent false true C C (Nbar E₁) (Nbar E₂)
          (gaussianLin (c E₁) ω) (gaussianLin (c E₂) ω)) =
      cexp (I * (Real.pi : ℂ) * ((Nbar E₂ + Nbar E₁ : ℝ) : ℂ) - 2 * I * (phi : ℂ)) *
        cexp (gMinusMinus c E₁ E₁ / 2 + gPlusPlus c E₂ E₂ / 2 - gPlusMinus c E₂ E₁) := by
  intro C
  have hfun : (fun ω ↦ dipoleComponent false true C C (Nbar E₁) (Nbar E₂)
        (gaussianLin (c E₁) ω) (gaussianLin (c E₂) ω)) =
      fun ω ↦ cexp (I * (Real.pi : ℂ) * ((Nbar E₂ + Nbar E₁ : ℝ) : ℂ) - 2 * I * (phi : ℂ)) *
        cexp (star (gaussianLin (c E₁) ω) - gaussianLin (c E₂) ω) := by
    ext ω
    rw [dipoleComponent_trans_eq hr phi (Nbar E₁) (Nbar E₂) _ _, ← Complex.exp_add,
      Complex.star_def]
    congr 2; ring
  rw [hfun, gaussianExpectation_const_mul, gaussianExpectation_cexp_star_sub]

/-- Filtered resolvent-cis-dipole expectation `F{R_+(E₂) 𝓩^+_+(E₁, E₂)}`. -/
theorem gaussianExpectation_resolvent_dipoleCis {k : ℕ} {r : ℝ} (hr : 0 < r) (phi : ℝ)
    (Nbar : ℝ → ℝ) (RbarPlus : ℝ → ℂ) (c cDeriv : ℝ → Fin k → ℂ) (E₁ E₂ : ℝ) :
    let C : ℂ := (r : ℂ) * cexp (I * (phi : ℂ))
    gaussianExpectation k (fun ω ↦ (RbarPlus E₂ + gaussianLin (cDeriv E₂) ω) *
          dipoleComponent true true C C (Nbar E₁) (Nbar E₂)
            (gaussianLin (c E₁) ω) (gaussianLin (c E₂) ω)) =
      (RbarPlus E₂ + ∑ i, cDeriv E₂ i * (c E₁ i - c E₂ i)) *
        cexp (I * (Real.pi : ℂ) * ((Nbar E₂ - Nbar E₁ : ℝ) : ℂ) +
          gPlusPlus c E₁ E₁ / 2 + gPlusPlus c E₂ E₂ / 2 - gPlusPlus c E₁ E₂) := by
  intro C
  have hfun : (fun ω ↦ (RbarPlus E₂ + gaussianLin (cDeriv E₂) ω) *
        dipoleComponent true true C C (Nbar E₁) (Nbar E₂)
          (gaussianLin (c E₁) ω) (gaussianLin (c E₂) ω)) =
      fun ω ↦ (RbarPlus E₂ + gaussianLin (cDeriv E₂) ω) *
        cexp (I * (Real.pi : ℂ) * ((Nbar E₂ - Nbar E₁ : ℝ) : ℂ) +
          gaussianLin (c E₁ - c E₂) ω) := by
    ext ω; rw [dipoleComponent_cis_eq hr phi, gaussianLin_sub, ← Complex.exp_add]
  rw [hfun, gaussianExpectation_lin_mul_cexp]
  simp only [Pi.sub_apply]
  rw [sum_sub_sq_div_two, ← gPlusPlus_apply, ← gPlusPlus_apply, ← gPlusPlus_apply,
    (twoPoint_symmetries c E₂ E₁).1]
  congr 2; ring

/-- Filtered resolvent-trans-dipole expectation `F{R_+(E₂) 𝓩^-_+(E₁, E₂)}`. -/
theorem gaussianExpectation_resolvent_dipoleTrans {k : ℕ} {r : ℝ} (hr : 0 < r) (phi : ℝ)
    (Nbar : ℝ → ℝ) (RbarPlus : ℝ → ℂ) (c cDeriv : ℝ → Fin k → ℂ) (E₁ E₂ : ℝ) :
    let C : ℂ := (r : ℂ) * cexp (I * (phi : ℂ))
    gaussianExpectation k (fun ω ↦ (RbarPlus E₂ + gaussianLin (cDeriv E₂) ω) *
          dipoleComponent false true C C (Nbar E₁) (Nbar E₂)
            (gaussianLin (c E₁) ω) (gaussianLin (c E₂) ω)) =
      (RbarPlus E₂ + ∑ i, cDeriv E₂ i * (star (c E₁ i) - c E₂ i)) *
        cexp (I * (Real.pi : ℂ) * ((Nbar E₂ + Nbar E₁ : ℝ) : ℂ) - 2 * I * (phi : ℂ)) *
        cexp (gMinusMinus c E₁ E₁ / 2 + gPlusPlus c E₂ E₂ / 2 - gPlusMinus c E₂ E₁) := by
  intro C
  have hfun : (fun ω ↦ (RbarPlus E₂ + gaussianLin (cDeriv E₂) ω) *
        dipoleComponent false true C C (Nbar E₁) (Nbar E₂)
          (gaussianLin (c E₁) ω) (gaussianLin (c E₂) ω)) =
      fun ω ↦ (RbarPlus E₂ + gaussianLin (cDeriv E₂) ω) *
        cexp ((I * (Real.pi : ℂ) * ((Nbar E₂ + Nbar E₁ : ℝ) : ℂ) - 2 * I * (phi : ℂ)) +
          gaussianLin (star (c E₁) - c E₂) ω) := by
    ext ω
    rw [dipoleComponent_trans_eq hr phi, gaussianLin_sub, ← star_gaussianLin, Complex.star_def,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 2; ring
  rw [hfun, gaussianExpectation_lin_mul_cexp]
  simp only [Pi.sub_apply, Pi.star_apply]
  rw [sum_sub_sq_div_two (fun i ↦ star (c E₁ i)) (c E₂), Complex.exp_add, ← mul_assoc]
  simp only [gMinusMinus_apply, gPlusPlus_apply, gPlusMinus_apply]

/-- Limiting (`η → 0⁺`) HOA logarithmic kernel `g_{+-}(ε)` for `ε ≠ 0` (eq 2.46 `\label{sp2}`). -/
noncomputable def hoaLogKernelLim (T₀ ħ ε : ℝ) : ℂ :=
  -Complex.log (-I * (ε : ℂ)) - (Real.eulerMascheroniConstant : ℂ) - (Real.log (T₀ / ħ) : ℂ) -
    SiegelShidlovsky.complexExpIntegralSeries (I * (ε : ℂ) * ((T₀ / ħ : ℝ) : ℂ))

theorem hoaLogKernelLim_def : hoaLogKernelLim = fun (T₀ ħ ε : ℝ) ↦
    -Complex.log (-I * (ε : ℂ)) - (Real.eulerMascheroniConstant : ℂ) - (Real.log (T₀ / ħ) : ℂ) -
      SiegelShidlovsky.complexExpIntegralSeries (I * (ε : ℂ) * ((T₀ / ħ : ℝ) : ℂ)) := by rfl

@[simp] theorem hoaLogKernelLim_apply (T₀ ħ ε : ℝ) : hoaLogKernelLim T₀ ħ ε =
    -Complex.log (-I * (ε : ℂ)) - (Real.eulerMascheroniConstant : ℂ) - (Real.log (T₀ / ħ) : ℂ) -
      SiegelShidlovsky.complexExpIntegralSeries (I * (ε : ℂ) * ((T₀ / ħ : ℝ) : ℂ)) := by rfl

/-- The regularized HOA kernel converges as `η → 0⁺` to `hoaLogKernelLim`, whose singular
expansion satisfies `g_{+-}(ε) + log(-i ε) → -(γ + log(T₀ / ħ))` as `ε → 0⁺` (eqs 2.46, 2.49). -/
theorem tendsto_hoaLogKernelLim_add_log {T₀ ħ : ℝ} (hT₀ : 0 < T₀) (hħ : 0 < ħ) :
    (∀ ε : ℝ, Tendsto (fun η : ℝ ↦ hoaLogKernel T₀ ħ ε η +
          Complex.log (-I * ((ε : ℂ) + I * (η : ℂ)))) (𝓝[>] 0)
        (𝓝 (hoaLogKernelLim T₀ ħ ε + Complex.log (-I * (ε : ℂ))))) ∧
      Tendsto (fun ε : ℝ ↦ hoaLogKernelLim T₀ ħ ε + Complex.log (-I * (ε : ℂ)))
        (𝓝[>] 0) (𝓝 ((-(Real.eulerMascheroniConstant + Real.log (T₀ / ħ)) : ℝ) : ℂ)) := by
  refine ⟨fun ε ↦ ?_, ?_⟩
  · have h := (tendsto_hoaLogKernel_add_log_nhdsGT_zero hT₀ hħ ε).sub_const
      ((Real.eulerMascheroniConstant : ℂ) + (Real.log (T₀ / ħ) : ℂ))
    refine (h.congr fun η ↦ by ring).trans (le_of_eq ?_)
    congr 1; simp only [hoaLogKernelLim_apply]; ring
  · have hcont : Continuous fun ε : ℝ ↦
        -SiegelShidlovsky.complexExpIntegralSeries (I * (ε : ℂ) * ((T₀ / ħ : ℝ) : ℂ)) :=
      (SiegelShidlovsky.differentiable_complexExpIntegralSeries.continuous.comp (by fun_prop)).neg
    have h0 : SiegelShidlovsky.complexExpIntegralSeries 0 = 0 := by
      rw [SiegelShidlovsky.complexExpIntegralSeries_apply]; simp [zero_pow (Nat.succ_ne_zero _)]
    have hlim : Tendsto (fun ε : ℝ ↦
        ((-(Real.eulerMascheroniConstant + Real.log (T₀ / ħ)) : ℝ) : ℂ) +
          -SiegelShidlovsky.complexExpIntegralSeries (I * (ε : ℂ) * ((T₀ / ħ : ℝ) : ℂ)))
        (𝓝[>] 0) (𝓝 ((-(Real.eulerMascheroniConstant + Real.log (T₀ / ħ)) : ℝ) : ℂ)) := by
      simpa [h0] using ((hcont.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).const_add
        ((-(Real.eulerMascheroniConstant + Real.log (T₀ / ħ)) : ℝ) : ℂ)
    exact hlim.congr fun ε ↦ by simp only [hoaLogKernelLim_apply]; push_cast; ring

/-- Cis-dipole expectation converges to `1` as `ε → 0⁺`. -/
theorem tendsto_gaussianExpectation_dipoleCis {k : ℕ} {r : ℝ} (hr : 0 < r) (phi E : ℝ)
    (Nbar : ℝ → ℝ) (c : ℝ → Fin k → ℂ) (gE : ℂ)
    (hN : Tendsto (fun ε : ℝ ↦ Nbar (E + ε)) (𝓝[>] 0) (𝓝 (Nbar E)))
    (hg11 : gPlusPlus c E E = gE)
    (hg22 : Tendsto (fun ε : ℝ ↦ gPlusPlus c (E + ε) (E + ε)) (𝓝[>] 0) (𝓝 gE))
    (hg12 : Tendsto (fun ε : ℝ ↦ gPlusPlus c E (E + ε)) (𝓝[>] 0) (𝓝 gE)) :
    let C : ℂ := (r : ℂ) * cexp (I * (phi : ℂ))
    Tendsto (fun ε : ℝ ↦ gaussianExpectation k
        (fun ω ↦ dipoleComponent true true C C (Nbar E) (Nbar (E + ε))
          (gaussianLin (c E) ω) (gaussianLin (c (E + ε)) ω)))
      (𝓝[>] 0) (𝓝 1) := by
  intro C
  have hsubR : Tendsto (fun ε : ℝ ↦ Nbar (E + ε) - Nbar E) (𝓝[>] 0) (𝓝 0) := by
    simpa [sub_self] using hN.sub_const (Nbar E)
  have hphase : Tendsto (fun ε : ℝ ↦ I * (Real.pi : ℂ) * ((Nbar (E + ε) - Nbar E : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using ((Complex.continuous_ofReal.tendsto 0).comp hsubR).const_mul (I * (Real.pi : ℂ))
  have hexp_arg : Tendsto (fun ε : ℝ ↦
      I * (Real.pi : ℂ) * ((Nbar (E + ε) - Nbar E : ℝ) : ℂ) +
        gPlusPlus c E E / 2 + gPlusPlus c (E + ε) (E + ε) / 2 - gPlusPlus c E (E + ε))
      (𝓝[>] 0) (𝓝 0) := by
    have hlim := ((hphase.add_const (gE / 2)).add (hg22.div_const 2)).sub hg12
    rw [show 0 + gE / 2 + gE / 2 - gE = 0 by ring, ← hg11] at hlim; exact hlim
  have hcexp : Tendsto (fun ε : ℝ ↦
      cexp (I * (Real.pi : ℂ) * ((Nbar (E + ε) - Nbar E : ℝ) : ℂ) +
        gPlusPlus c E E / 2 + gPlusPlus c (E + ε) (E + ε) / 2 - gPlusPlus c E (E + ε)))
      (𝓝[>] 0) (𝓝 1) := by
    have h := (Complex.continuous_exp.tendsto 0).comp hexp_arg
    rw [Complex.exp_zero] at h; exact h.congr fun _ ↦ rfl
  exact hcexp.congr fun ε ↦ (gaussianExpectation_dipoleCis hr phi Nbar c E (E + ε)).symm

/-- Linear vanishing rate of the trans-dipole expectation `F{𝓩^-_+(E, E+ε)} / ε` as `ε → 0⁺`
(eqs 2.51, 2.53 `\label{sp22}`). -/
theorem tendsto_gaussianExpectation_dipoleTrans_div {k : ℕ} {r : ℝ} (hr : 0 < r)
    (phi E cE : ℝ) (Nbar : ℝ → ℝ) (c : ℝ → Fin k → ℂ) (gE : ℂ)
    (hN : Tendsto (fun ε : ℝ ↦ Nbar (E + ε)) (𝓝[>] 0) (𝓝 (Nbar E)))
    (hg11 : gPlusPlus c E E = gE)
    (hg22 : Tendsto (fun ε : ℝ ↦ gPlusPlus c (E + ε) (E + ε)) (𝓝[>] 0) (𝓝 gE))
    (hgpm : Tendsto (fun ε : ℝ ↦ gPlusMinus c (E + ε) E + Complex.log (-I * (ε : ℂ)))
      (𝓝[>] 0) (𝓝 (cE : ℂ))) :
    let C : ℂ := (r : ℂ) * cexp (I * (phi : ℂ))
    Tendsto (fun ε : ℝ ↦ (ε : ℂ)⁻¹ * gaussianExpectation k
        (fun ω ↦ dipoleComponent false true C C (Nbar E) (Nbar (E + ε))
          (gaussianLin (c E) ω) (gaussianLin (c (E + ε)) ω)))
      (𝓝[>] 0)
      (𝓝 (-I * cexp ((gE.re - cE : ℝ) : ℂ) *
        cexp (2 * (Real.pi : ℂ) * I * (Nbar E : ℂ) - 2 * I * (phi : ℂ)))) := by
  intro C
  have hphase : Tendsto (fun ε : ℝ ↦
      cexp (I * (Real.pi : ℂ) * ((Nbar (E + ε) + Nbar E : ℝ) : ℂ) - 2 * I * (phi : ℂ)))
      (𝓝[>] 0) (𝓝 (cexp (2 * (Real.pi : ℂ) * I * (Nbar E : ℂ) - 2 * I * (phi : ℂ)))) := by
    have hsum : Tendsto (fun ε : ℝ ↦ ((Nbar (E + ε) + Nbar E : ℝ) : ℂ)) (𝓝[>] 0)
        (𝓝 ((Nbar E + Nbar E : ℝ) : ℂ)) :=
      ((Complex.continuous_ofReal.tendsto _).comp (hN.add_const (Nbar E))).congr fun _ ↦ rfl
    have harg := (hsum.const_mul (I * (Real.pi : ℂ))).sub_const (2 * I * (phi : ℂ))
    rw [show I * (Real.pi : ℂ) * ((Nbar E + Nbar E : ℝ) : ℂ) - 2 * I * (phi : ℂ) =
      2 * (Real.pi : ℂ) * I * (Nbar E : ℂ) - 2 * I * (phi : ℂ) by push_cast; ring] at harg
    exact ((Complex.continuous_exp.tendsto _).comp harg).congr fun _ ↦ rfl
  have hreal : star gE / 2 + gE / 2 = (gE.re : ℂ) := by
    apply Complex.ext
    · simp
    · simp; ring
  have hreg : Tendsto (fun ε : ℝ ↦
      cexp (gMinusMinus c E E / 2 + gPlusPlus c (E + ε) (E + ε) / 2 -
        (gPlusMinus c (E + ε) E + Complex.log (-I * (ε : ℂ)))))
      (𝓝[>] 0) (𝓝 (cexp ((gE.re - cE : ℝ) : ℂ))) := by
    have h11 : gMinusMinus c E E = star gE := by rw [(twoPoint_symmetries c E E).2.1, hg11]
    have h := ((hg22.div_const 2).const_add (star gE / 2)).sub hgpm
    rw [hreal, ← Complex.ofReal_sub, ← h11] at h
    exact ((Complex.continuous_exp.tendsto _).comp h).congr fun _ ↦ rfl
  have hprod := (hphase.mul hreg).const_mul (-I)
  rw [show -I * (cexp (2 * (Real.pi : ℂ) * I * (Nbar E : ℂ) - 2 * I * (phi : ℂ)) *
        cexp ((gE.re - cE : ℝ) : ℂ)) =
      -I * cexp ((gE.re - cE : ℝ) : ℂ) *
        cexp (2 * (Real.pi : ℂ) * I * (Nbar E : ℂ) - 2 * I * (phi : ℂ)) by ring] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  have hne : -I * (ε : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hεc
  rw [gaussianExpectation_dipoleTrans hr phi Nbar c E (E + ε)]
  have hexp_split :
      cexp (gMinusMinus c E E / 2 + gPlusPlus c (E + ε) (E + ε) / 2 - gPlusMinus c (E + ε) E) =
        (-I * (ε : ℂ)) * cexp (gMinusMinus c E E / 2 + gPlusPlus c (E + ε) (E + ε) / 2 -
          (gPlusMinus c (E + ε) E + Complex.log (-I * (ε : ℂ)))) := by
    nth_rw 1 [← Complex.exp_log hne]; rw [← Complex.exp_add]; congr 1; ring
  rw [hexp_split]; field_simp [hεc]

private lemma integrable_lin_mul_dipole {k : ℕ} {r : ℝ} (hr : 0 < r) (s : Bool)
    (phi Nbar₁ Nbar₂ : ℝ) (b₀ : ℂ) (b c₁ c₂ : Fin k → ℂ) :
    let C : ℂ := (r : ℂ) * cexp (I * (phi : ℂ))
    Integrable (fun ω ↦ (b₀ + gaussianLin b ω) * dipoleComponent s true C C Nbar₁ Nbar₂
        (gaussianLin c₁ ω) (gaussianLin c₂ ω)) (stdGaussianMeas k) := by
  intro C
  cases s with
  | true =>
    have h : (fun ω ↦ (b₀ + gaussianLin b ω) * dipoleComponent true true C C Nbar₁ Nbar₂
        (gaussianLin c₁ ω) (gaussianLin c₂ ω)) = fun ω ↦ (b₀ + gaussianLin b ω) *
        cexp (I * (Real.pi : ℂ) * ((Nbar₂ - Nbar₁ : ℝ) : ℂ) + gaussianLin (c₁ - c₂) ω) := by
      ext ω; rw [dipoleComponent_cis_eq hr phi, gaussianLin_sub, ← Complex.exp_add]
    rw [h]; exact integrable_lin_mul_cexp _ _ _ _
  | false =>
    have h : (fun ω ↦ (b₀ + gaussianLin b ω) * dipoleComponent false true C C Nbar₁ Nbar₂
        (gaussianLin c₁ ω) (gaussianLin c₂ ω)) = fun ω ↦ (b₀ + gaussianLin b ω) *
        cexp ((I * (Real.pi : ℂ) * ((Nbar₂ + Nbar₁ : ℝ) : ℂ) - 2 * I * (phi : ℂ)) +
          gaussianLin (star c₁ - c₂) ω) := by
      ext ω
      rw [dipoleComponent_trans_eq hr phi, gaussianLin_sub, ← star_gaussianLin, Complex.star_def,
        ← Complex.exp_add, ← Complex.exp_add]
      congr 2; ring
    rw [h]; exact integrable_lin_mul_cexp _ _ _ _

/-- Trans-dipole expectation vanishes as `ε → 0⁺`, so `F{Z_2(E, E + ε)} → 1`. -/
theorem tendsto_gaussianExpectation_dipoleBackground {k : ℕ} {r : ℝ} (hr : 0 < r)
    (phi E cE : ℝ) (Nbar : ℝ → ℝ) (c : ℝ → Fin k → ℂ) (gE : ℂ)
    (hN : Tendsto (fun ε : ℝ ↦ Nbar (E + ε)) (𝓝[>] 0) (𝓝 (Nbar E)))
    (hg11 : gPlusPlus c E E = gE)
    (hg22 : Tendsto (fun ε : ℝ ↦ gPlusPlus c (E + ε) (E + ε)) (𝓝[>] 0) (𝓝 gE))
    (hg12 : Tendsto (fun ε : ℝ ↦ gPlusPlus c E (E + ε)) (𝓝[>] 0) (𝓝 gE))
    (hgpm : Tendsto (fun ε : ℝ ↦ gPlusMinus c (E + ε) E + Complex.log (-I * (ε : ℂ)))
      (𝓝[>] 0) (𝓝 (cE : ℂ))) :
    let C : ℂ := (r : ℂ) * cexp (I * (phi : ℂ))
    Tendsto (fun ε : ℝ ↦ gaussianExpectation k
        (fun ω ↦ dipoleComponent false true C C (Nbar E) (Nbar (E + ε))
          (gaussianLin (c E) ω) (gaussianLin (c (E + ε)) ω)))
      (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun ε : ℝ ↦ gaussianExpectation k
        (fun ω ↦ dipoleBackground true C C (Nbar E) (Nbar (E + ε))
          (gaussianLin (c E) ω) (gaussianLin (c (E + ε)) ω)))
      (𝓝[>] 0) (𝓝 1) := by
  intro C
  have htrans_div := tendsto_gaussianExpectation_dipoleTrans_div hr phi E cE Nbar c gE
    hN hg11 hg22 hgpm
  have hε0 : Tendsto (fun ε : ℝ ↦ (ε : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have htrans : Tendsto (fun ε : ℝ ↦ gaussianExpectation k
      (fun ω ↦ dipoleComponent false true C C (Nbar E) (Nbar (E + ε))
        (gaussianLin (c E) ω) (gaussianLin (c (E + ε)) ω))) (𝓝[>] 0) (𝓝 0) := by
    have hmul := hε0.mul htrans_div; rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hε.ne'), one_mul]
  have hcis := tendsto_gaussianExpectation_dipoleCis hr phi E Nbar c gE hN hg11 hg22 hg12
  refine ⟨htrans, ?_⟩
  have hsum := hcis.add htrans; rw [add_zero] at hsum
  refine hsum.congr fun ε ↦ ?_
  have h1 : Integrable (fun ω ↦ dipoleComponent true true C C (Nbar E) (Nbar (E + ε))
      (gaussianLin (c E) ω) (gaussianLin (c (E + ε)) ω)) (stdGaussianMeas k) := by
    simpa [C] using integrable_lin_mul_dipole hr true phi (Nbar E) (Nbar (E + ε)) 1 0
      (c E) (c (E + ε))
  have h2 : Integrable (fun ω ↦ dipoleComponent false true C C (Nbar E) (Nbar (E + ε))
      (gaussianLin (c E) ω) (gaussianLin (c (E + ε)) ω)) (stdGaussianMeas k) := by
    simpa [C] using integrable_lin_mul_dipole hr false phi (Nbar E) (Nbar (E + ε)) 1 0
      (c E) (c (E + ε))
  have hsplit : (fun ω ↦ dipoleBackground true C C (Nbar E) (Nbar (E + ε))
        (gaussianLin (c E) ω) (gaussianLin (c (E + ε)) ω)) = fun ω ↦
      dipoleComponent true true C C (Nbar E) (Nbar (E + ε))
        (gaussianLin (c E) ω) (gaussianLin (c (E + ε)) ω) +
      dipoleComponent false true C C (Nbar E) (Nbar (E + ε))
        (gaussianLin (c E) ω) (gaussianLin (c (E + ε)) ω) := by
    ext ω; exact dipoleBackground_eq_add true C C _ _ _ _
  rw [hsplit, gaussianExpectation_add h1 h2]

/-- Cis-dipole dressing leaves the filtered resolvent unchanged:
`lim_{ε → 0⁺} F{R_+(E + ε) 𝓩^+_+(E, E + ε)} = R̄_+(E) = F{R_+(E)}`. -/
theorem tendsto_gaussianExpectation_resolvent_dipoleCis {k : ℕ} {r : ℝ} (hr : 0 < r)
    (phi E : ℝ) (Nbar : ℝ → ℝ) (RbarPlus : ℝ → ℂ) (c cDeriv : ℝ → Fin k → ℂ) (gE : ℂ)
    (hN : Tendsto (fun ε : ℝ ↦ Nbar (E + ε)) (𝓝[>] 0) (𝓝 (Nbar E)))
    (hR : Tendsto (fun ε : ℝ ↦ RbarPlus (E + ε)) (𝓝[>] 0) (𝓝 (RbarPlus E)))
    (hg11 : gPlusPlus c E E = gE)
    (hg22 : Tendsto (fun ε : ℝ ↦ gPlusPlus c (E + ε) (E + ε)) (𝓝[>] 0) (𝓝 gE))
    (hg12 : Tendsto (fun ε : ℝ ↦ gPlusPlus c E (E + ε)) (𝓝[>] 0) (𝓝 gE))
    (hd_cis : Tendsto (fun ε : ℝ ↦ ∑ i, cDeriv (E + ε) i * (c E i - c (E + ε) i))
      (𝓝[>] 0) (𝓝 0)) :
    let C : ℂ := (r : ℂ) * cexp (I * (phi : ℂ))
    Tendsto (fun ε : ℝ ↦ gaussianExpectation k
        (fun ω ↦ (RbarPlus (E + ε) + gaussianLin (cDeriv (E + ε)) ω) *
          dipoleComponent true true C C (Nbar E) (Nbar (E + ε))
            (gaussianLin (c E) ω) (gaussianLin (c (E + ε)) ω)))
      (𝓝[>] 0) (𝓝 (gaussianExpectation k (fun ω ↦ RbarPlus E + gaussianLin (cDeriv E) ω))) := by
  intro C
  have hcis := tendsto_gaussianExpectation_dipoleCis hr phi E Nbar c gE hN hg11 hg22 hg12
  rw [gaussianExpectation_add (integrable_const _) (integrable_lin _),
    gaussianExpectation_const, gaussianExpectation_lin_eq_zero, add_zero]
  have hprod := (hR.add hd_cis).mul hcis; rw [add_zero, mul_one] at hprod
  refine hprod.congr fun ε ↦ ?_
  rw [gaussianExpectation_resolvent_dipoleCis hr phi Nbar RbarPlus c cDeriv E (E + ε),
    gaussianExpectation_dipoleCis hr phi Nbar c E (E + ε)]

/-- Zero-pole cancellation for the trans-dipole dressing (eq 2.55 `\label{transC}`):
`lim_{ε → 0⁺} F{R_+(E + ε) 𝓩^-_+(E, E + ε)} = i exp(ĝ(E) - c(E)) exp(2π i N̄(E) - 2 i φ)`. -/
theorem tendsto_gaussianExpectation_resolvent_dipoleTrans {k : ℕ} {r : ℝ} (hr : 0 < r)
    (phi E cE : ℝ) (Nbar : ℝ → ℝ) (RbarPlus : ℝ → ℂ) (c cDeriv : ℝ → Fin k → ℂ)
    (gE dReg : ℂ)
    (hN : Tendsto (fun ε : ℝ ↦ Nbar (E + ε)) (𝓝[>] 0) (𝓝 (Nbar E)))
    (hR : Tendsto (fun ε : ℝ ↦ RbarPlus (E + ε)) (𝓝[>] 0) (𝓝 (RbarPlus E)))
    (hg11 : gPlusPlus c E E = gE)
    (hg22 : Tendsto (fun ε : ℝ ↦ gPlusPlus c (E + ε) (E + ε)) (𝓝[>] 0) (𝓝 gE))
    (hgpm : Tendsto (fun ε : ℝ ↦ gPlusMinus c (E + ε) E + Complex.log (-I * (ε : ℂ)))
      (𝓝[>] 0) (𝓝 (cE : ℂ)))
    (hd_trans : Tendsto (fun ε : ℝ ↦
        (∑ i, cDeriv (E + ε) i * (star (c E i) - c (E + ε) i)) + (ε : ℂ)⁻¹)
      (𝓝[>] 0) (𝓝 dReg)) :
    let C : ℂ := (r : ℂ) * cexp (I * (phi : ℂ))
    Tendsto (fun ε : ℝ ↦ gaussianExpectation k
        (fun ω ↦ (RbarPlus (E + ε) + gaussianLin (cDeriv (E + ε)) ω) *
          dipoleComponent false true C C (Nbar E) (Nbar (E + ε))
            (gaussianLin (c E) ω) (gaussianLin (c (E + ε)) ω)))
      (𝓝[>] 0)
      (𝓝 (I * cexp ((gE.re - cE : ℝ) : ℂ) *
        cexp (2 * (Real.pi : ℂ) * I * (Nbar E : ℂ) - 2 * I * (phi : ℂ)))) := by
  intro C
  have hdiv := tendsto_gaussianExpectation_dipoleTrans_div hr phi E cE Nbar c gE
    hN hg11 hg22 hgpm
  have hε0 : Tendsto (fun ε : ℝ ↦ (ε : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have hfactor : Tendsto (fun ε : ℝ ↦
      (ε : ℂ) * (RbarPlus (E + ε) + ∑ i, cDeriv (E + ε) i * (star (c E i) - c (E + ε) i)))
      (𝓝[>] 0) (𝓝 (-1)) := by
    have hreg := (hε0.mul (hR.add hd_trans)).sub_const (1 : ℂ); rw [zero_mul, zero_sub] at hreg
    refine hreg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    field_simp [Complex.ofReal_ne_zero.mpr hε.ne']; ring
  have hprod := hfactor.mul hdiv
  rw [show -1 * (-I * cexp ((gE.re - cE : ℝ) : ℂ) *
        cexp (2 * (Real.pi : ℂ) * I * (Nbar E : ℂ) - 2 * I * (phi : ℂ))) =
      I * cexp ((gE.re - cE : ℝ) : ℂ) *
        cexp (2 * (Real.pi : ℂ) * I * (Nbar E : ℂ) - 2 * I * (phi : ℂ)) by ring] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [gaussianExpectation_resolvent_dipoleTrans hr phi Nbar RbarPlus c cDeriv E (E + ε),
    gaussianExpectation_dipoleTrans hr phi Nbar c E (E + ε)]
  field_simp [Complex.ofReal_ne_zero.mpr hε.ne']

end GaussianDipoleCalculus

/-! ### Section 2.3: Trans-Bound Resolvents and Dressed Density of States -/

section TransBoundResolvent

/-- Upper trans-bound resolvent `R̂^-_{++}(E)` (eq 2.57 `\label{bound1}`). -/
noncomputable def transBoundResolventPlusPlus {k : ℕ} (gHat c₀ Nbar phi : ℝ)
    (c : Fin k → ℂ) (ω : Fin k → ℝ) : ℂ :=
  I * cexp ((gHat - c₀ : ℝ) : ℂ) *
    normalOrderedExp (I * ((2 * Real.pi * Nbar - 2 * phi : ℝ) : ℂ)) (star c - c) ω

theorem transBoundResolventPlusPlus_def {k : ℕ} :
    transBoundResolventPlusPlus (k := k) = fun gHat c₀ Nbar phi c ω ↦
      I * cexp ((gHat - c₀ : ℝ) : ℂ) *
        normalOrderedExp (I * ((2 * Real.pi * Nbar - 2 * phi : ℝ) : ℂ)) (star c - c) ω := by rfl

@[simp] theorem transBoundResolventPlusPlus_apply {k : ℕ} (gHat c₀ Nbar phi : ℝ)
    (c : Fin k → ℂ) (ω : Fin k → ℝ) : transBoundResolventPlusPlus gHat c₀ Nbar phi c ω =
      I * cexp ((gHat - c₀ : ℝ) : ℂ) *
        normalOrderedExp (I * ((2 * Real.pi * Nbar - 2 * phi : ℝ) : ℂ)) (star c - c) ω := by rfl

/-- Opposite-orientation trans-bound resolvent `R̂^+_{--}(E)` (eq 2.58 `\label{bound2}`). -/
noncomputable def transBoundResolventMinusMinus {k : ℕ} (gHat c₀ Nbar phi : ℝ)
    (c : Fin k → ℂ) (ω : Fin k → ℝ) : ℂ :=
  -I * cexp ((gHat - c₀ : ℝ) : ℂ) *
    normalOrderedExp (-I * ((2 * Real.pi * Nbar - 2 * phi : ℝ) : ℂ)) (c - star c) ω

theorem transBoundResolventMinusMinus_def {k : ℕ} :
    transBoundResolventMinusMinus (k := k) = fun gHat c₀ Nbar phi c ω ↦
      -I * cexp ((gHat - c₀ : ℝ) : ℂ) *
        normalOrderedExp (-I * ((2 * Real.pi * Nbar - 2 * phi : ℝ) : ℂ)) (c - star c) ω := by rfl

@[simp] theorem transBoundResolventMinusMinus_apply {k : ℕ} (gHat c₀ Nbar phi : ℝ)
    (c : Fin k → ℂ) (ω : Fin k → ℝ) : transBoundResolventMinusMinus gHat c₀ Nbar phi c ω =
      -I * cexp ((gHat - c₀ : ℝ) : ℂ) *
        normalOrderedExp (-I * ((2 * Real.pi * Nbar - 2 * phi : ℝ) : ℂ)) (c - star c) ω := by rfl

/-- Conjugate relation `R̂^+_{--}(E) = (R̂^-_{++}(E))^*` (eq 2.58 `\label{bound2}`). -/
theorem transBoundResolventMinusMinus_eq_star {k : ℕ} (gHat c₀ Nbar phi : ℝ)
    (c : Fin k → ℂ) (ω : Fin k → ℝ) :
    transBoundResolventMinusMinus gHat c₀ Nbar phi c ω =
      star (transBoundResolventPlusPlus gHat c₀ Nbar phi c ω) := by
  have hlin : starRingEnd ℂ (gaussianLin (star c - c) ω) = gaussianLin (c - star c) ω := by
    rw [← Complex.star_def, star_gaussianLin]; congr 1; ext i; simp
  have hsum : starRingEnd ℂ (∑ i, (star c - c) i ^ 2) = ∑ i, (c - star c) i ^ 2 := by
    rw [← Complex.star_def]; simp only [star_sum, star_pow, Pi.sub_apply, Pi.star_apply, star_sub,
      star_star]
  simp only [transBoundResolventMinusMinus_apply, transBoundResolventPlusPlus_apply,
    normalOrderedExp_apply, star_mul, Complex.star_def, Complex.conj_I, ← Complex.exp_conj,
    Complex.conj_ofReal, map_neg, map_div₀, map_ofNat, map_add, map_mul, hlin, hsum]
  ring

/-- Expectation of `R̂^-_{++}(E)` drops self-contractions:
`F{R̂^-_{++}(E)} = i exp(ĝ - c) exp(2π i N̄ - 2 i φ)`. -/
theorem gaussianExpectation_transBoundResolventPlusPlus {k : ℕ} (gHat c₀ Nbar phi : ℝ)
    (c : Fin k → ℂ) :
    gaussianExpectation k (transBoundResolventPlusPlus gHat c₀ Nbar phi c) =
      I * cexp ((gHat - c₀ : ℝ) : ℂ) *
        cexp (2 * (Real.pi : ℂ) * I * (Nbar : ℂ) - 2 * I * (phi : ℂ)) := by
  simp_rw [transBoundResolventPlusPlus_def]
  rw [gaussianExpectation_const_mul, gaussianExpectation_normalOrderedExp]
  congr 2; push_cast; ring

/-- Dressed resolvent decomposition (eq 2.56 `\label{bound}`):
`lim_{ε → 0⁺} F{R_+(E + ε) Z_2(E, E + ε)} = F{R_+(E) + R̂^-_{++}(E)}`. -/
theorem tendsto_gaussianExpectation_dressedResolventPlus {k : ℕ} {r : ℝ} (hr : 0 < r)
    (phi E cE : ℝ) (Nbar : ℝ → ℝ) (RbarPlus : ℝ → ℂ) (c cDeriv : ℝ → Fin k → ℂ)
    (gE dReg : ℂ)
    (hN : Tendsto (fun ε : ℝ ↦ Nbar (E + ε)) (𝓝[>] 0) (𝓝 (Nbar E)))
    (hR : Tendsto (fun ε : ℝ ↦ RbarPlus (E + ε)) (𝓝[>] 0) (𝓝 (RbarPlus E)))
    (hg11 : gPlusPlus c E E = gE)
    (hg22 : Tendsto (fun ε : ℝ ↦ gPlusPlus c (E + ε) (E + ε)) (𝓝[>] 0) (𝓝 gE))
    (hg12 : Tendsto (fun ε : ℝ ↦ gPlusPlus c E (E + ε)) (𝓝[>] 0) (𝓝 gE))
    (hgpm : Tendsto (fun ε : ℝ ↦ gPlusMinus c (E + ε) E + Complex.log (-I * (ε : ℂ)))
      (𝓝[>] 0) (𝓝 (cE : ℂ)))
    (hd_cis : Tendsto (fun ε : ℝ ↦ ∑ i, cDeriv (E + ε) i * (c E i - c (E + ε) i))
      (𝓝[>] 0) (𝓝 0))
    (hd_trans : Tendsto (fun ε : ℝ ↦
        (∑ i, cDeriv (E + ε) i * (star (c E i) - c (E + ε) i)) + (ε : ℂ)⁻¹)
      (𝓝[>] 0) (𝓝 dReg)) :
    let C : ℂ := (r : ℂ) * cexp (I * (phi : ℂ))
    Tendsto (fun ε : ℝ ↦ gaussianExpectation k
        (fun ω ↦ (RbarPlus (E + ε) + gaussianLin (cDeriv (E + ε)) ω) *
          dipoleBackground true C C (Nbar E) (Nbar (E + ε))
            (gaussianLin (c E) ω) (gaussianLin (c (E + ε)) ω)))
      (𝓝[>] 0)
      (𝓝 (gaussianExpectation k (fun ω ↦
        (RbarPlus E + gaussianLin (cDeriv E) ω) +
          transBoundResolventPlusPlus gE.re cE (Nbar E) phi (c E) ω))) := by
  intro C
  have hsum := (tendsto_gaussianExpectation_resolvent_dipoleCis hr phi E Nbar RbarPlus c cDeriv
    gE hN hR hg11 hg22 hg12 hd_cis).add
    (tendsto_gaussianExpectation_resolvent_dipoleTrans hr phi E cE Nbar RbarPlus c cDeriv
      gE dReg hN hR hg11 hg22 hgpm hd_trans)
  have htb_int : Integrable (transBoundResolventPlusPlus gE.re cE (Nbar E) phi (c E))
      (stdGaussianMeas k) := by
    simp_rw [transBoundResolventPlusPlus_def]; exact (integrable_normalOrderedExp _ _).const_mul _
  rw [gaussianExpectation_add (integrable_const_add_lin _ _) htb_int,
    gaussianExpectation_transBoundResolventPlusPlus]
  refine hsum.congr fun ε ↦ ?_
  have hsplit : (fun ω ↦ (RbarPlus (E + ε) + gaussianLin (cDeriv (E + ε)) ω) *
        dipoleBackground true C C (Nbar E) (Nbar (E + ε))
          (gaussianLin (c E) ω) (gaussianLin (c (E + ε)) ω)) = fun ω ↦
      (RbarPlus (E + ε) + gaussianLin (cDeriv (E + ε)) ω) *
          dipoleComponent true true C C (Nbar E) (Nbar (E + ε))
            (gaussianLin (c E) ω) (gaussianLin (c (E + ε)) ω) +
      (RbarPlus (E + ε) + gaussianLin (cDeriv (E + ε)) ω) *
          dipoleComponent false true C C (Nbar E) (Nbar (E + ε))
            (gaussianLin (c E) ω) (gaussianLin (c (E + ε)) ω) := by
    ext ω; rw [dipoleBackground_eq_add, mul_add]
  rw [hsplit, gaussianExpectation_add
    (integrable_lin_mul_dipole hr true phi _ _ _ _ _ _)
    (integrable_lin_mul_dipole hr false phi _ _ _ _ _ _)]

/-- Dressed density of states formula (eq 2.60 `\label{uj1}`):
`-(1/π) Im F{R_+(E) + R̂^-_{++}(E)} = ρ̄(E) - (f(E) / π) cos(2π N̄(E) - 2φ)` with
`f(E) = exp(ĝ(E) - c(E))`. -/
theorem dressedDOS_eq {k : ℕ} {RbarPlus : ℂ} {ρbar : ℝ}
    (hweyl : RbarPlus.im = -Real.pi * ρbar) (gHat c₀ Nbar phi : ℝ) (c d : Fin k → ℂ) :
    -(Real.pi⁻¹ * (gaussianExpectation k (fun ω ↦
        (RbarPlus + gaussianLin d ω) +
          transBoundResolventPlusPlus gHat c₀ Nbar phi c ω)).im) =
      ρbar - (Real.exp (gHat - c₀) / Real.pi) * Real.cos (2 * Real.pi * Nbar - 2 * phi) := by
  have htb_int : Integrable (transBoundResolventPlusPlus gHat c₀ Nbar phi c)
      (stdGaussianMeas k) := by
    simp_rw [transBoundResolventPlusPlus_def]; exact (integrable_normalOrderedExp _ _).const_mul _
  rw [gaussianExpectation_add (integrable_const_add_lin _ _) htb_int,
    gaussianExpectation_add (integrable_const _) (integrable_lin _),
    gaussianExpectation_const, gaussianExpectation_lin_eq_zero, add_zero,
    gaussianExpectation_transBoundResolventPlusPlus, Complex.add_im, hweyl,
    show 2 * (Real.pi : ℂ) * I * (Nbar : ℂ) - 2 * I * (phi : ℂ) =
      I * ((2 * Real.pi * Nbar - 2 * phi : ℝ) : ℂ) by push_cast; ring,
    mul_add, neg_add, show -(Real.pi⁻¹ * (-Real.pi * ρbar)) = ρbar by
      field_simp [Real.pi_ne_zero],
    dressedDOS_eq_1_13_repair gHat c₀ Nbar phi, dressedDOSCorr_apply]
  ring

end TransBoundResolvent

/-! ### Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness for the eq (1.13) erratum: at `ĝ = 0, c = 0, N̄ = 1, φ = 0`, the printed
formula evaluates to `-cosh(2π)/π`, strictly below the repaired oscillatory value `-1/π`. -/
theorem witness_eq_1_13_erratum :
    dressedDOSCorrEq113 0 0 1 0 = ((-(Real.pi⁻¹ * Real.cosh (2 * Real.pi)) : ℝ) : ℂ) ∧
      dressedDOSCorrEq113 0 0 1 0 ≠ (dressedDOSCorr 0 0 1 0 : ℂ) ∧
      dressedDOSCorr 0 0 1 0 = -Real.pi⁻¹ := by
  have hne : 2 * Real.pi * 1 - 2 * 0 ≠ 0 := by linarith [Real.pi_pos]
  obtain ⟨heq, hdis⟩ := dressedDOS_eq_1_13_erratum 0 0 1 0
  exact ⟨by simpa using heq, (hdis hne).1, by simp [dressedDOSCorr_apply]⟩

/-- Non-vacuity witness for the full Gaussian dressed-resolvent zero-pole cancellation and dressed
DOS formula on `stdGaussianMeas 3` with `ĝ = 1`, `c₀ = 1`, `N̄(E) = E`, `ρ̄ = 1`, `φ = 0`. -/
theorem witness_dressedDOS :
    let E : ℝ := 1
    let Nbar : ℝ → ℝ := fun x ↦ x
    let RbarPlus : ℝ → ℂ := fun _ ↦ -((Real.pi : ℂ) * I)
    let a : ℝ → ℂ := fun x ↦
      if x = E then 1 else (2 : ℂ)⁻¹ * (-Complex.log (-I * ((x - E : ℝ) : ℂ)))
    let c : ℝ → Fin 3 → ℂ := fun x ↦ ![a x, I * a x, 1]
    let cDeriv : ℝ → Fin 3 → ℂ := fun x ↦
      if x = E then 0 else ![-(2 * ((x - E : ℝ) : ℂ))⁻¹, -I * (2 * ((x - E : ℝ) : ℂ))⁻¹, 0]
    Tendsto (fun ε : ℝ ↦ gaussianExpectation 3
        (fun ω ↦ (RbarPlus (E + ε) + gaussianLin (cDeriv (E + ε)) ω) *
          dipoleBackground true 1 1 (Nbar E) (Nbar (E + ε))
            (gaussianLin (c E) ω) (gaussianLin (c (E + ε)) ω)))
      (𝓝[>] 0)
      (𝓝 (gaussianExpectation 3 (fun ω ↦
        (RbarPlus E + gaussianLin (cDeriv E) ω) +
          transBoundResolventPlusPlus 1 1 (Nbar E) 0 (c E) ω))) ∧
    -(Real.pi⁻¹ * (gaussianExpectation 3 (fun ω ↦
        (RbarPlus E + gaussianLin (cDeriv E) ω) +
          transBoundResolventPlusPlus 1 1 (Nbar E) 0 (c E) ω)).im) =
      1 - Real.pi⁻¹ := by
  intro E Nbar RbarPlus a c cDeriv
  have hpp : ∀ x y : ℝ, gPlusPlus c x y = 1 := fun x y ↦ by
    simp only [gPlusPlus_apply, Fin.sum_univ_three, c, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    calc a x * a y + I * a x * (I * a y) + 1 * 1 = (1 + I ^ 2) * (a x * a y) + 1 := by ring
      _ = 1 := by rw [I_sq]; ring
  have hpm : ∀ ε : ℝ, 0 < ε → gPlusMinus c (E + ε) E + Complex.log (-I * (ε : ℂ)) = 1 := by
    intro ε hε; have hne : E + ε ≠ E := by linarith
    simp only [gPlusMinus_apply, Fin.sum_univ_three, c, a, hne, ite_false, ite_true,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Complex.star_def, conj_I, map_one, mul_one, add_sub_cancel_left]
    calc (2 : ℂ)⁻¹ * -Complex.log (-I * (ε : ℂ)) +
          I * ((2 : ℂ)⁻¹ * -Complex.log (-I * (ε : ℂ))) * -I + 1 + Complex.log (-I * (ε : ℂ))
        = (1 - I ^ 2) * ((2 : ℂ)⁻¹ * -Complex.log (-I * (ε : ℂ))) +
            Complex.log (-I * (ε : ℂ)) + 1 := by ring
      _ = 1 := by rw [I_sq]; ring
  have hdcis : ∀ ε : ℝ, 0 < ε → ∑ i, cDeriv (E + ε) i * (c E i - c (E + ε) i) = 0 := by
    intro ε hε; have hne : E + ε ≠ E := by linarith
    simp only [Fin.sum_univ_three, cDeriv, c, hne, ite_false, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul,
      add_zero, add_sub_cancel_left]
    calc -(2 * (ε : ℂ))⁻¹ * (a E - a (E + ε)) + -I * (2 * (ε : ℂ))⁻¹ * (I * a E - I * a (E + ε))
        = -(1 + I ^ 2) * (2 * (ε : ℂ))⁻¹ * (a E - a (E + ε)) := by ring
      _ = 0 := by rw [I_sq]; ring
  have hdtrans : ∀ ε : ℝ, 0 < ε →
      (∑ i, cDeriv (E + ε) i * (star (c E i) - c (E + ε) i)) + (ε : ℂ)⁻¹ = 0 := by
    intro ε hε; have hne : E + ε ≠ E := by linarith
    have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
    simp only [Fin.sum_univ_three, cDeriv, c, a, hne, ite_false, ite_true, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Complex.star_def, conj_I, map_one, mul_one, zero_mul, add_zero, add_sub_cancel_left]
    calc -(2 * (ε : ℂ))⁻¹ * (1 - (2 : ℂ)⁻¹ * -Complex.log (-I * (ε : ℂ))) +
          -I * (2 * (ε : ℂ))⁻¹ * (-I - I * ((2 : ℂ)⁻¹ * -Complex.log (-I * (ε : ℂ)))) +
          (ε : ℂ)⁻¹
        = (-(1 - I ^ 2) * (2 * (ε : ℂ))⁻¹ + (ε : ℂ)⁻¹) -
            (1 + I ^ 2) * (4 * (ε : ℂ))⁻¹ * Complex.log (-I * (ε : ℂ)) := by
              field_simp [hεc]; ring
      _ = 0 := by rw [I_sq]; field_simp [hεc]; ring
  have hNlim : Tendsto (fun ε : ℝ ↦ Nbar (E + ε)) (𝓝[>] 0) (𝓝 (Nbar E)) := by
    have h : Tendsto (fun ε : ℝ ↦ E + ε) (𝓝[>] (0 : ℝ)) (𝓝 (E + 0)) :=
      (tendsto_const_nhds (x := E)).add (tendsto_id.mono_left nhdsWithin_le_nhds)
    simpa [Nbar] using h
  have h1 := tendsto_gaussianExpectation_dressedResolventPlus zero_lt_one 0 E 1 Nbar RbarPlus
    c cDeriv 1 0 hNlim tendsto_const_nhds (hpp E E)
    (tendsto_const_nhds.congr fun ε ↦ (hpp (E + ε) (E + ε)).symm)
    (tendsto_const_nhds.congr fun ε ↦ (hpp E (E + ε)).symm)
    (tendsto_const_nhds.congr'
      (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact (hpm ε hε).symm))
    (tendsto_const_nhds.congr'
      (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact (hdcis ε hε).symm))
    (tendsto_const_nhds.congr'
      (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact (hdtrans ε hε).symm))
  have h2 := dressedDOS_eq (RbarPlus := RbarPlus E) (ρbar := 1)
    (by simp [RbarPlus]) 1 1 (Nbar E) 0 (c E) (cDeriv E)
  exact ⟨by simpa [Complex.one_re] using h1, by simpa [Nbar, E] using h2⟩

end Witnesses

end Papers.arxiv_2608_02743
