module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy S. Trudgian, Sebastian
   Zuniga-Alterman, "Low Lying Zeros of Dedekind Zeta Functions", arXiv:2610.16010,
   https://arxiv.org/abs/2610.16010. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_16010.IntervalSoundnessBasic
public import Papers.arxiv_2610_16010.WeightExpansions

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Real-Analysis Soundness for the 2D `omegaWeight` Adaptive Interval Checker

This module proves real-analysis soundness theorems under standard Lean axioms for the 2D
`omegaWeight` interval evaluator and adaptive bisection checker `checkOmegaAdaptive` in
`Papers.arxiv_2610_16010.IntervalCertificates`.

## Main declarations

* `phiWeight0Sq`, `phiWeightSq`, `omegaWeightSq`, `phiWeightSq_sq_eq`, `omegaWeightSq_sq_eq`:
  real-valued $y = \gamma^2$ weight definitions and equivalence with `omegaWeight`.
* `mem_phiWeight0SqPointSI`, `mem_phiWeight0DiffPointSI`, `mem_phiWeightSqPointSI`,
  `mem_omegaWeightSqPointSI`: cancellation-free point enclosure soundness.
* `mem_siMonR?`, `mem_siMonQ?`, `omegaPbRows`, `omegaPyRows`, `evalHornerRows`,
  `mem_siHornerRows`, `forall₂_omegaPbRowsSI`, `forall₂_omegaPyRowsSI`: polynomial-row and
  monotone rational factor soundness.
* `hasDerivAt_omegaPbDivQ_a`, `hasDerivAt_omegaPyDivQ_a`, `hasDerivAt_phiWeight0Sq_b`,
  `hasDerivAt_phiWeight0Sq_y`, `mem_evalPbDivQSI?`, `mem_evalPyDivQSI?`, `mem_evalQLogDerivSI?`,
  `mem_evalNegDPbDivQSI?`, `mem_evalNegDPyDivQSI?`, `mem_dOmegaSqBoxSI?`: exact partial derivatives
  and 2D box derivative enclosure soundness.
* `omegaWeightSq_nonpos_of_adaptive_cert`, `omegaWeight_nonpos_of_adaptive_cert`: adaptive 2D
  bisection certificate soundness.

## Source correspondence

Source: `arXiv:2610.16010v2` (`Trudgian_Zuniga-Alterman_v5.tex`), Section 6
and Section 7: rigorous 2D adaptive verification of
$\Omega_{\boldsymbol{\sigma}}(\beta, \gamma; h, \eta) \le 0$.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_16010

private lemma eq_zero_of_lo_hi_zero {S : ℕ} {I : ScaledInterval} {x : ℝ}
    (hx : I.mem S x) (h0 : I.lo = 0 ∧ I.hi = 0) : x = 0 := by
  have h1 := hx.1; have h2 := hx.2
  rw [h0.1, Int.cast_zero, zero_div] at h1; rw [h0.2, Int.cast_zero, zero_div] at h2
  exact le_antisymm h2 h1

private lemma forall₂_list_map {α β γ δ : Type*} {R : α → β → Prop} {Q : γ → δ → Prop}
    {f : α → γ} {g : β → δ} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) (hf : ∀ a b, R a b → Q (f a) (g b)) :
    List.Forall₂ Q (l₁.map f) (l₂.map g) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hab _ ih => exact List.Forall₂.cons (hf _ _ hab) ih

/-! ### 1. Real-valued $y = \gamma^2$ weight definitions -/

/-- Unshifted comparison weight $\Phi_0(\beta, y)$ parameterised by $y = \gamma^2$. -/
def phiWeight0Sq (σ : ℝ × ℝ × ℝ) (b y : ℝ) : ℝ :=
  Real.log (((σ.2.1 - b) ^ 2 + y) / ((σ.1 - b) ^ 2 + y)) -
    2 * (σ.2.1 - σ.1) * (σ.1 - b) / ((σ.1 - b) ^ 2 + y) +
    (σ.2.1 - σ.1) ^ 2 * ((σ.2.2 - b) ^ 2 - y) / (y + (σ.2.2 - b) ^ 2) ^ 2

/-- Definitional unfolding of `phiWeight0Sq`. -/
theorem phiWeight0Sq_def (σ : ℝ × ℝ × ℝ) (b y : ℝ) :
    phiWeight0Sq σ b y =
      Real.log (((σ.2.1 - b) ^ 2 + y) / ((σ.1 - b) ^ 2 + y)) -
        2 * (σ.2.1 - σ.1) * (σ.1 - b) / ((σ.1 - b) ^ 2 + y) +
        (σ.2.1 - σ.1) ^ 2 * ((σ.2.2 - b) ^ 2 - y) / (y + (σ.2.2 - b) ^ 2) ^ 2 := by rfl

/-- Shifted comparison weight $\Phi_{\boldsymbol{\sigma}}(\beta, \sqrt{y}; h, \eta)$ parameterised
by $y = \gamma^2$. -/
def phiWeightSq (σ : ℝ × ℝ × ℝ) (b y h η : ℝ) : ℝ :=
  phiWeight0Sq σ b y - η * phiWeight0Sq σ (b - h) y

/-- Definitional unfolding of `phiWeightSq`. -/
theorem phiWeightSq_def (σ : ℝ × ℝ × ℝ) (b y h η : ℝ) :
    phiWeightSq σ b y h η = phiWeight0Sq σ b y - η * phiWeight0Sq σ (b - h) y := by rfl

/-- Symmetrised comparison weight $\Omega_{\boldsymbol{\sigma}}(\beta, \sqrt{y}; h, \eta)$
parameterised by $y = \gamma^2$. -/
def omegaWeightSq (σ : ℝ × ℝ × ℝ) (b y h η : ℝ) : ℝ :=
  phiWeightSq σ b y h η + phiWeightSq σ (1 - b) y h η

/-- Definitional unfolding of `omegaWeightSq`. -/
theorem omegaWeightSq_def (σ : ℝ × ℝ × ℝ) (b y h η : ℝ) :
    omegaWeightSq σ b y h η = phiWeightSq σ b y h η + phiWeightSq σ (1 - b) y h η := by rfl

/-- Equivalence `phiWeightSq σ β (γ ^ 2) h η = phiWeight σ β γ h η`. -/
@[simp] theorem phiWeightSq_sq_eq (σ : ℝ × ℝ × ℝ) (β γ h η : ℝ) :
    phiWeightSq σ β (γ ^ 2) h η = phiWeight σ β γ h η := by
  rw [phiWeightSq_def, phiWeight0Sq_def, phiWeight0Sq_def, phiWeight_def,
    show σ.1 - (β - h) = σ.1 + h - β by ring, show σ.2.1 - (β - h) = σ.2.1 + h - β by ring,
    show σ.2.2 - (β - h) = σ.2.2 + h - β by ring]; ring

/-- Equivalence `omegaWeightSq σ β (γ ^ 2) h η = omegaWeight σ β γ h η`. -/
@[simp] theorem omegaWeightSq_sq_eq (σ : ℝ × ℝ × ℝ) (β γ h η : ℝ) :
    omegaWeightSq σ β (γ ^ 2) h η = omegaWeight σ β γ h η := by
  rw [omegaWeightSq_def, omegaWeight_def, phiWeightSq_sq_eq, phiWeightSq_sq_eq]

/-! ### 2. Cancellation-free point enclosure soundness -/

/-- Soundness of the cancellation-free point enclosure `phiWeight0SqPointSI` for $y > 0$. -/
theorem mem_phiWeight0SqPointSI {S m : ℕ} (hS : 0 < S)
    {σ₀I σ₁I σ₂I bI yI K : ScaledInterval} {σ : ℝ × ℝ × ℝ} {b y : ℝ}
    (hσ₀ : σ₀I.mem S σ.1) (hσ₁ : σ₁I.mem S σ.2.1) (hσ₂ : σ₂I.mem S σ.2.2)
    (hb : bI.mem S b) (hyI : yI.mem S y) (hy : 0 < y)
    (hK : phiWeight0SqPointSI S m σ₀I σ₁I σ₂I bI yI = some K) :
    K.mem S (phiWeight0Sq σ b y) := by
  set aI := σ₀I.sub bI; set cI := σ₂I.sub bI; set DI := σ₁I.sub σ₀I
  set a2 := aI.sq S; set c2 := cI.sq S; set D2 := DI.sq S; set Da := a2.add yI; set Dc := c2.add yI
  change (do
    let u₀ ← ((siScaleInt 2 (aI.mul S DI)).add D2).div? S Da
    let t1 ← log1pSubSI S m u₀
    let t2 ← (D2.mul S ((((siScaleInt 3 c2).sub a2).mul S yI).add
      (c2.mul S (a2.add c2)))).div? S (Da.mul S (Dc.sq S))
    some (t1.add t2)) = some K at hK
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hK
  obtain ⟨u₀, hu₀, t1, ht1, t2, ht2, rfl⟩ := hK
  set a : ℝ := σ.1 - b; set c : ℝ := σ.2.2 - b; set D : ℝ := σ.2.1 - σ.1
  have hpos : ∀ t : ℝ, 0 < t ^ 2 + y := fun t ↦ by positivity
  have haI := ScaledInterval.mem_sub hσ₀ hb; have hcI := ScaledInterval.mem_sub hσ₂ hb
  have hDI := ScaledInterval.mem_sub hσ₁ hσ₀; have ha2 := ScaledInterval.mem_sq hS haI
  have hc2 := ScaledInterval.mem_sq hS hcI; have hD2 := ScaledInterval.mem_sq hS hDI
  have hDaI := ScaledInterval.mem_add ha2 hyI; have hDcI := ScaledInterval.mem_add hc2 hyI
  set u : ℝ := (2 * (a * D) + D ^ 2) / (a ^ 2 + y)
  have huM : u₀.mem S u := ScaledInterval.mem_div? hS hu₀
    (ScaledInterval.mem_add (by simpa using mem_siScaleInt (ScaledInterval.mem_mul hS haI hDI) 2)
      hD2) hDaI
  have h1pu : 1 + u = ((a + D) ^ 2 + y) / (a ^ 2 + y) := by
    dsimp only [u]; field_simp [(hpos a).ne']; ring
  have hgt : -1 < u := by linarith [show 0 < 1 + u by rw [h1pu]; exact div_pos (hpos _) (hpos _)]
  have ht2M := ScaledInterval.mem_div? hS ht2 (ScaledInterval.mem_mul hS hD2 (ScaledInterval.mem_add
      (ScaledInterval.mem_mul hS (ScaledInterval.mem_sub (by simpa using mem_siScaleInt hc2 3) ha2)
        hyI) (ScaledInterval.mem_mul hS hc2 (ScaledInterval.mem_add ha2 hc2))))
    (ScaledInterval.mem_mul hS hDaI (ScaledInterval.mem_sq hS hDcI))
  have hid : (Real.log (1 + u) - u) + D ^ 2 * ((3 * c ^ 2 - a ^ 2) * y + c ^ 2 * (a ^ 2 + c ^ 2)) /
      ((a ^ 2 + y) * (c ^ 2 + y) ^ 2) = phiWeight0Sq σ b y := by
    rw [phiWeight0Sq_def, h1pu, show σ.2.1 - b = a + D by dsimp only [a, D]; ring]
    have hyc : y + c ^ 2 ≠ 0 := by linarith [hpos c]
    dsimp only [u, a, c, D] at *; field_simp [(hpos a).ne', (hpos c).ne', hyc]; ring
  rw [← hid]; exact ScaledInterval.mem_add (mem_log1pSubSI hS huM hgt ht1) ht2M

private lemma mem_phiWeight0Diff_terms {S m : ℕ} (hS : 0 < S)
    {cI DI hI yI ahI chI c2 ch2 Da Dah DahD Dc Dch aah aSum hD2 ud t1 t2 t3 : ScaledInterval}
    {a c D h y ah ch : ℝ} (hy : 0 < y) (hah : ah = a + h) (hch : ch = c + h)
    (hcI : cI.mem S c) (hDI : DI.mem S D) (hh : hI.mem S h) (hyI : yI.mem S y)
    (hahI : ahI.mem S ah) (hchI : chI.mem S ch) (hc2 : c2.mem S (c ^ 2)) (hch2 : ch2.mem S (ch ^ 2))
    (hDaI : Da.mem S (a ^ 2 + y)) (hDahI : Dah.mem S (ah ^ 2 + y))
    (hDahDI : DahD.mem S ((ah + D) ^ 2 + y)) (hDcI : Dc.mem S (c ^ 2 + y))
    (hDchI : Dch.mem S (ch ^ 2 + y)) (haah : aah.mem S (a * ah)) (haSum : aSum.mem S (a + ah))
    (hhD2 : hD2.mem S (h * D ^ 2))
    (hud : ((hI.mul S DI).mul S
      (((siScaleInt 2 aah).add (DI.mul S aSum)).sub (siScaleInt 2 yI))).div? S
      (Da.mul S DahD) = some ud)
    (ht1 : log1pSubSI S m ud = some t1)
    (ht2 : (hD2.mul S ((aSum.mul S Dah).sub (((siScaleInt 2 aah).sub (siScaleInt 2 yI)).mul S
      ((siScaleInt 2 ahI).add DI)))).div? S ((Da.mul S Dah).mul S DahD) = some t2)
    (ht3 : ((hD2.mul S (cI.add chI)).mul S
      (((c2.mul S ch2).sub ((c2.add ch2).mul S yI)).sub (siScaleInt 3 (yI.sq S)))).div? S
      ((Dc.sq S).mul S (Dch.sq S)) = some t3) :
    ((t1.add t2).add t3).mem S
      ((Real.log (((a + D) ^ 2 + y) / (a ^ 2 + y)) - 2 * D * a / (a ^ 2 + y) +
          D ^ 2 * (c ^ 2 - y) / (y + c ^ 2) ^ 2) -
        (Real.log (((ah + D) ^ 2 + y) / (ah ^ 2 + y)) - 2 * D * ah / (ah ^ 2 + y) +
          D ^ 2 * (ch ^ 2 - y) / (y + ch ^ 2) ^ 2)) := by
  have hpos : ∀ t : ℝ, 0 < t ^ 2 + y := fun t ↦ by positivity
  set u : ℝ := h * D * (2 * (a * ah) + D * (a + ah) - 2 * y) / ((a ^ 2 + y) * ((ah + D) ^ 2 + y))
  have hudM : ud.mem S u := ScaledInterval.mem_div? hS hud
    (ScaledInterval.mem_mul hS (ScaledInterval.mem_mul hS hh hDI)
      (ScaledInterval.mem_sub (ScaledInterval.mem_add (by simpa using mem_siScaleInt haah 2)
        (ScaledInterval.mem_mul hS hDI haSum)) (by simpa using mem_siScaleInt hyI 2)))
    (ScaledInterval.mem_mul hS hDaI hDahDI)
  have h1pu : 1 + u = (((a + D) ^ 2 + y) * (ah ^ 2 + y)) / ((a ^ 2 + y) * ((ah + D) ^ 2 + y)) := by
    dsimp only [u]; rw [hah]; field_simp [(hpos a).ne', (hpos (ah + D)).ne']; ring
  have hgt : -1 < u := by
    linarith [show 0 < 1 + u by
      rw [h1pu]; exact div_pos (mul_pos (hpos _) (hpos _)) (mul_pos (hpos _) (hpos _))]
  have ht2M := ScaledInterval.mem_div? hS ht2 (ScaledInterval.mem_mul hS hhD2
      (ScaledInterval.mem_sub (ScaledInterval.mem_mul hS haSum hDahI) (ScaledInterval.mem_mul hS
        (ScaledInterval.mem_sub (by simpa using mem_siScaleInt haah 2)
          (by simpa using mem_siScaleInt hyI 2))
        (ScaledInterval.mem_add (by simpa using mem_siScaleInt hahI 2) hDI))))
    (ScaledInterval.mem_mul hS (ScaledInterval.mem_mul hS hDaI hDahI) hDahDI)
  have ht3M := ScaledInterval.mem_div? hS ht3
    (ScaledInterval.mem_mul hS (ScaledInterval.mem_mul hS hhD2 (ScaledInterval.mem_add hcI hchI))
      (ScaledInterval.mem_sub (ScaledInterval.mem_sub (ScaledInterval.mem_mul hS hc2 hch2)
        (ScaledInterval.mem_mul hS (ScaledInterval.mem_add hc2 hch2) hyI))
        (by simpa using mem_siScaleInt (ScaledInterval.mem_sq hS hyI) 3)))
    (ScaledInterval.mem_mul hS (ScaledInterval.mem_sq hS hDcI) (ScaledInterval.mem_sq hS hDchI))
  have hlogEq : Real.log (1 + u) = Real.log (((a + D) ^ 2 + y) / (a ^ 2 + y)) -
      Real.log (((ah + D) ^ 2 + y) / (ah ^ 2 + y)) := by
    rw [← show (((a + D) ^ 2 + y) / (a ^ 2 + y)) / (((ah + D) ^ 2 + y) / (ah ^ 2 + y)) = 1 + u by
      rw [h1pu]; field_simp [(hpos a).ne', (hpos ah).ne', (hpos (ah + D)).ne'],
      Real.log_div (div_pos (hpos _) (hpos _)).ne' (div_pos (hpos _) (hpos _)).ne']
  have ht2Eq : h * D ^ 2 * ((a + ah) * (ah ^ 2 + y) - (2 * (a * ah) - 2 * y) * (2 * ah + D)) /
      (((a ^ 2 + y) * (ah ^ 2 + y)) * ((ah + D) ^ 2 + y)) =
      u - 2 * D * a / (a ^ 2 + y) + 2 * D * ah / (ah ^ 2 + y) := by
    dsimp only [u]; rw [hah]; field_simp [(hpos a).ne', (hpos ah).ne', (hpos (ah + D)).ne']; ring
  have ht3Eq : h * D ^ 2 * (c + ch) * (c ^ 2 * ch ^ 2 - (c ^ 2 + ch ^ 2) * y - 3 * y ^ 2) /
      ((c ^ 2 + y) ^ 2 * (ch ^ 2 + y) ^ 2) =
      D ^ 2 * (c ^ 2 - y) / (y + c ^ 2) ^ 2 - D ^ 2 * (ch ^ 2 - y) / (y + ch ^ 2) ^ 2 := by
    have hyc : y + c ^ 2 ≠ 0 := by linarith [hpos c]
    have hych : y + ch ^ 2 ≠ 0 := by linarith [hpos ch]
    rw [hch]; field_simp [(hpos c).ne', (hpos ch).ne', hyc, hych]; ring
  have hsum := ScaledInterval.mem_add (ScaledInterval.mem_add (mem_log1pSubSI hS hudM hgt ht1) ht2M)
    ht3M
  rw [hlogEq, ht2Eq, ht3Eq] at hsum; convert hsum using 1; ring

/-- Soundness of the cancellation-free difference enclosure `phiWeight0DiffPointSI` for $y > 0$. -/
theorem mem_phiWeight0DiffPointSI {S m : ℕ} (hS : 0 < S)
    {σ₀I σ₁I σ₂I hI bI yI K : ScaledInterval} {σ : ℝ × ℝ × ℝ} {h b y : ℝ}
    (hσ₀ : σ₀I.mem S σ.1) (hσ₁ : σ₁I.mem S σ.2.1) (hσ₂ : σ₂I.mem S σ.2.2)
    (hh : hI.mem S h) (hb : bI.mem S b) (hyI : yI.mem S y) (hy : 0 < y)
    (hK : phiWeight0DiffPointSI S m σ₀I σ₁I σ₂I hI bI yI = some K) :
    K.mem S (phiWeight0Sq σ b y - phiWeight0Sq σ (b - h) y) := by
  set aI := σ₀I.sub bI; set cI := σ₂I.sub bI; set DI := σ₁I.sub σ₀I
  set ahI := aI.add hI; set chI := cI.add hI; set a2 := aI.sq S; set ah2 := ahI.sq S
  set c2 := cI.sq S; set ch2 := chI.sq S; set Da := a2.add yI; set Dah := ah2.add yI
  set DahD := ((ahI.add DI).sq S).add yI; set Dc := c2.add yI; set Dch := ch2.add yI
  set aah := aI.mul S ahI; set aSum := aI.add ahI; set hD2 := hI.mul S (DI.sq S)
  change (if hI.lo = 0 ∧ hI.hi = 0 then some (ScaledInterval.ofInt S 0) else do
    let ud ← ((hI.mul S DI).mul S
      (((siScaleInt 2 aah).add (DI.mul S aSum)).sub (siScaleInt 2 yI))).div? S (Da.mul S DahD)
    let t1 ← log1pSubSI S m ud
    let t2 ← (hD2.mul S ((aSum.mul S Dah).sub (((siScaleInt 2 aah).sub (siScaleInt 2 yI)).mul S
      ((siScaleInt 2 ahI).add DI)))).div? S ((Da.mul S Dah).mul S DahD)
    let t3 ← ((hD2.mul S (cI.add chI)).mul S
      (((c2.mul S ch2).sub ((c2.add ch2).mul S yI)).sub (siScaleInt 3 (yI.sq S)))).div? S
      ((Dc.sq S).mul S (Dch.sq S))
    some ((t1.add t2).add t3)) = some K at hK
  split_ifs at hK with hh0
  · rw [Option.some.injEq] at hK; subst hK
    simpa [eq_zero_of_lo_hi_zero hh hh0] using ScaledInterval.mem_ofInt hS 0
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hK
    obtain ⟨ud, hud, t1, ht1, t2, ht2, t3, ht3, rfl⟩ := hK
    have haI := ScaledInterval.mem_sub hσ₀ hb; have hcI := ScaledInterval.mem_sub hσ₂ hb
    have hDI := ScaledInterval.mem_sub hσ₁ hσ₀; have hahI := ScaledInterval.mem_add haI hh
    have hchI := ScaledInterval.mem_add hcI hh; have ha2 := ScaledInterval.mem_sq hS haI
    have hah2 := ScaledInterval.mem_sq hS hahI; have hc2 := ScaledInterval.mem_sq hS hcI
    have hch2 := ScaledInterval.mem_sq hS hchI
    have hmem := mem_phiWeight0Diff_terms hS hy rfl rfl hcI hDI hh hyI hahI hchI hc2 hch2
      (ScaledInterval.mem_add ha2 hyI) (ScaledInterval.mem_add hah2 hyI)
      (ScaledInterval.mem_add (ScaledInterval.mem_sq hS (ScaledInterval.mem_add hahI hDI)) hyI)
      (ScaledInterval.mem_add hc2 hyI) (ScaledInterval.mem_add hch2 hyI)
      (ScaledInterval.mem_mul hS haI hahI) (ScaledInterval.mem_add haI hahI)
      (ScaledInterval.mem_mul hS hh (ScaledInterval.mem_sq hS hDI)) hud ht1 ht2 ht3
    rw [phiWeight0Sq_def, phiWeight0Sq_def]; convert hmem using 1
    rw [show σ.2.1 - b = σ.1 - b + (σ.2.1 - σ.1) by ring,
      show σ.2.1 - (b - h) = σ.1 - b + h + (σ.2.1 - σ.1) by ring,
      show σ.1 - (b - h) = σ.1 - b + h by ring, show σ.2.2 - (b - h) = σ.2.2 - b + h by ring]

/-- Soundness of the cancellation-free point enclosure `phiWeightSqPointSI` for $y > 0$. -/
theorem mem_phiWeightSqPointSI {S m : ℕ} (hS : 0 < S)
    {σ₀I σ₁I σ₂I hI ηI bI yI K : ScaledInterval} {σ : ℝ × ℝ × ℝ} {h η b y : ℝ}
    (hσ₀ : σ₀I.mem S σ.1) (hσ₁ : σ₁I.mem S σ.2.1) (hσ₂ : σ₂I.mem S σ.2.2)
    (hh : hI.mem S h) (hη : ηI.mem S η) (hb : bI.mem S b) (hyI : yI.mem S y) (hy : 0 < y)
    (hK : phiWeightSqPointSI S m σ₀I σ₁I σ₂I hI ηI bI yI = some K) :
    K.mem S (phiWeightSq σ b y h η) := by
  change ((phiWeight0SqPointSI S m σ₀I σ₁I σ₂I bI yI).bind fun p0 ↦
    if ηI.lo = 0 ∧ ηI.hi = 0 then some p0
    else (phiWeight0DiffPointSI S m σ₀I σ₁I σ₂I hI bI yI).bind fun pd ↦
      some ((((ScaledInterval.ofInt S 1).sub ηI).mul S p0).add (ηI.mul S pd))) = some K at hK
  simp only [Option.bind_eq_some_iff] at hK
  obtain ⟨p0, hp0, hK⟩ := hK
  have hp0M := mem_phiWeight0SqPointSI hS hσ₀ hσ₁ hσ₂ hb hyI hy hp0
  split_ifs at hK with hη0
  · rw [Option.some.injEq] at hK; subst hK
    simpa [phiWeightSq_def, eq_zero_of_lo_hi_zero hη hη0] using hp0M
  · simp only [Option.bind_eq_some_iff, Option.some.injEq] at hK
    obtain ⟨pd, hpd, rfl⟩ := hK
    have h1 : (ScaledInterval.ofInt S 1).mem S 1 := by simpa using ScaledInterval.mem_ofInt hS 1
    rw [show phiWeightSq σ b y h η = (1 - η) * phiWeight0Sq σ b y +
      η * (phiWeight0Sq σ b y - phiWeight0Sq σ (b - h) y) by rw [phiWeightSq_def]; ring]
    exact ScaledInterval.mem_add (ScaledInterval.mem_mul hS (ScaledInterval.mem_sub h1 hη) hp0M)
      (ScaledInterval.mem_mul hS hη (mem_phiWeight0DiffPointSI hS hσ₀ hσ₁ hσ₂ hh hb hyI hy hpd))

/-- Soundness of the cancellation-free point enclosure `omegaWeightSqPointSI` for $y > 0$. -/
theorem mem_omegaWeightSqPointSI {S m : ℕ} (hS : 0 < S)
    {σ₀I σ₁I σ₂I hI ηI bI yI K : ScaledInterval} {σ : ℝ × ℝ × ℝ} {h η b y : ℝ}
    (hσ₀ : σ₀I.mem S σ.1) (hσ₁ : σ₁I.mem S σ.2.1) (hσ₂ : σ₂I.mem S σ.2.2)
    (hh : hI.mem S h) (hη : ηI.mem S η) (hb : bI.mem S b) (hyI : yI.mem S y) (hy : 0 < y)
    (hK : omegaWeightSqPointSI S m σ₀I σ₁I σ₂I hI ηI bI yI = some K) :
    K.mem S (omegaWeightSq σ b y h η) := by
  change ((phiWeightSqPointSI S m σ₀I σ₁I σ₂I hI ηI bI yI).bind fun p1 ↦
    (phiWeightSqPointSI S m σ₀I σ₁I σ₂I hI ηI ((ScaledInterval.ofInt S 1).sub bI) yI).bind fun p2 ↦
      some (p1.add p2)) = some K at hK
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at hK
  obtain ⟨p1, hp1, p2, hp2, rfl⟩ := hK
  have h1 : (ScaledInterval.ofInt S 1).mem S 1 := by simpa using ScaledInterval.mem_ofInt hS 1
  rw [omegaWeightSq_def]
  exact ScaledInterval.mem_add
    (mem_phiWeightSqPointSI hS hσ₀ hσ₁ hσ₂ hh hη hb hyI hy hp1)
    (mem_phiWeightSqPointSI hS hσ₀ hσ₁ hσ₂ hh hη (ScaledInterval.mem_sub h1 hb) hyI hy hp2)

/-! ### 3. Monotone reciprocal/quotient and polynomial-row soundness -/

/-- Soundness of `siMonR? S A Y` as an enclosure of $1 / (a^2 + y)$. -/
theorem mem_siMonR? {S : ℕ} (hS : 0 < S) {A Y K : ScaledInterval} {a y : ℝ}
    (hA : A.mem S a) (hY : Y.mem S y) (hK : siMonR? S A Y = some K) :
    K.mem S (1 / (a ^ 2 + y)) := by
  have h1 : (ScaledInterval.ofInt S 1).mem S 1 := by simpa using ScaledInterval.mem_ofInt hS 1
  exact ScaledInterval.mem_div? hS hK h1 (ScaledInterval.mem_add (ScaledInterval.mem_sq hS hA) hY)

/-- Soundness of `siMonQ? S A Y` as an enclosure of $y / (a^2 + y)$ for $y > 0$. -/
theorem mem_siMonQ? {S : ℕ} (hS : 0 < S) {A Y K : ScaledInterval} {a y : ℝ}
    (hA : A.mem S a) (hY : Y.mem S y) (hy : 0 < y) (hK : siMonQ? S A Y = some K) :
    K.mem S (y / (a ^ 2 + y)) := by
  change (((A.sq S).div? S Y).bind fun a2DivY ↦
    (ScaledInterval.ofInt S 1).div? S ((ScaledInterval.ofInt S 1).add a2DivY)) = some K at hK
  simp only [Option.bind_eq_some_iff] at hK
  obtain ⟨a2DivY, hq, hK⟩ := hK
  have h1 : (ScaledInterval.ofInt S 1).mem S 1 := by simpa using ScaledInterval.mem_ofInt hS 1
  have hKMem : K.mem S (1 / (1 + a ^ 2 / y)) := ScaledInterval.mem_div? hS hK h1
    (ScaledInterval.mem_add h1 (ScaledInterval.mem_div? hS hq (ScaledInterval.mem_sq hS hA) hY))
  have hpos : 0 < a ^ 2 + y := by positivity
  rwa [show 1 / (1 + a ^ 2 / y) = y / (a ^ 2 + y) by field_simp [hy.ne', hpos.ne']; ring] at hKMem

/-- Real polynomial rows `[Pb₄, Pb₃, Pb₂, Pb₁, Pb₀]` matching `omegaPbRowsSI`. -/
def omegaPbRows (d D : ℝ) : List (List ℝ) :=
  [[D - 3 * d],
   [d ^ 3 + 3 * (d ^ 2 * D) - 3 * (d * D ^ 2), 12 * d ^ 2 - 3 * D ^ 2, (-4) * (D - 3 * d)],
   [3 * (d ^ 4 * D) + d ^ 3 * D ^ 2, 9 * d ^ 4 + 14 * (d ^ 3 * D) + 3 * (d ^ 2 * D ^ 2),
    39 * d ^ 3 + 21 * (d ^ 2 * D) - 3 * (d * D ^ 2), 60 * d ^ 2 - 5 * D ^ 2, (-10) * (D - 3 * d)],
   [d ^ 6 * D, 3 * d ^ 6 + 6 * (d ^ 5 * D), 18 * d ^ 5 + 12 * (d ^ 4 * D) + 2 * (d ^ 3 * D ^ 2),
    42 * d ^ 4 + 12 * (d ^ 3 * D) + 6 * (d ^ 2 * D ^ 2),
    51 * d ^ 3 + 9 * (d ^ 2 * D) + 3 * (d * D ^ 2), 36 * d ^ 2 - D ^ 2, (-4) * (D - 3 * d)],
   [0, 0, -(d ^ 6 * D), -(d ^ 6 + 6 * (d ^ 5 * D)),
    d ^ 3 * D ^ 2 - (6 * d ^ 5 + 15 * (d ^ 4 * D)),
    3 * (d ^ 2 * D ^ 2) - (15 * d ^ 4 + 18 * (d ^ 3 * D)),
    3 * (d * D ^ 2) - (19 * d ^ 3 + 9 * (d ^ 2 * D)), D ^ 2 - 12 * d ^ 2, D - 3 * d]]

/-- Definitional unfolding of `omegaPbRows`. -/
theorem omegaPbRows_def (d D : ℝ) :
    omegaPbRows d D =
      [[D - 3 * d],
       [d ^ 3 + 3 * (d ^ 2 * D) - 3 * (d * D ^ 2), 12 * d ^ 2 - 3 * D ^ 2, (-4) * (D - 3 * d)],
       [3 * (d ^ 4 * D) + d ^ 3 * D ^ 2, 9 * d ^ 4 + 14 * (d ^ 3 * D) + 3 * (d ^ 2 * D ^ 2),
        39 * d ^ 3 + 21 * (d ^ 2 * D) - 3 * (d * D ^ 2), 60 * d ^ 2 - 5 * D ^ 2,
        (-10) * (D - 3 * d)],
       [d ^ 6 * D, 3 * d ^ 6 + 6 * (d ^ 5 * D),
        18 * d ^ 5 + 12 * (d ^ 4 * D) + 2 * (d ^ 3 * D ^ 2),
        42 * d ^ 4 + 12 * (d ^ 3 * D) + 6 * (d ^ 2 * D ^ 2),
        51 * d ^ 3 + 9 * (d ^ 2 * D) + 3 * (d * D ^ 2), 36 * d ^ 2 - D ^ 2, (-4) * (D - 3 * d)],
       [0, 0, -(d ^ 6 * D), -(d ^ 6 + 6 * (d ^ 5 * D)),
        d ^ 3 * D ^ 2 - (6 * d ^ 5 + 15 * (d ^ 4 * D)),
        3 * (d ^ 2 * D ^ 2) - (15 * d ^ 4 + 18 * (d ^ 3 * D)),
        3 * (d * D ^ 2) - (19 * d ^ 3 + 9 * (d ^ 2 * D)), D ^ 2 - 12 * d ^ 2, D - 3 * d]] := by rfl

/-- Real polynomial rows `[Py₃, Py₂, Py₁, Py₀]` matching `omegaPyRowsSI`. -/
def omegaPyRows (d D : ℝ) : List (List ℝ) :=
  [[D ^ 2 - 6 * d ^ 2, 4 * (D - 3 * d)],
   [-(3 * d ^ 4 + 3 * (d ^ 2 * D ^ 2)), -(12 * d ^ 3 + 6 * (d * D ^ 2)),
    -(18 * d ^ 2 + D ^ 2), 4 * (D - 3 * d)],
   [-d ^ 6, 6 * (d ^ 4 * D) - 6 * d ^ 5, 24 * (d ^ 3 * D) - 6 * d ^ 4 - 6 * (d ^ 2 * D ^ 2),
    16 * d ^ 3 + 24 * (d ^ 2 * D) - 12 * (d * D ^ 2), 30 * d ^ 2 - 5 * D ^ 2, (-4) * (D - 3 * d)],
   [0, 2 * (d ^ 6 * D), 3 * d ^ 6 + 12 * (d ^ 5 * D), 18 * d ^ 5 + 30 * (d ^ 4 * D),
    45 * d ^ 4 + 40 * (d ^ 3 * D) - 3 * (d ^ 2 * D ^ 2),
    60 * d ^ 3 + 24 * (d ^ 2 * D) - 6 * (d * D ^ 2), 42 * d ^ 2 - 3 * D ^ 2, (-4) * (D - 3 * d)]]

/-- Definitional unfolding of `omegaPyRows`. -/
theorem omegaPyRows_def (d D : ℝ) :
    omegaPyRows d D =
      [[D ^ 2 - 6 * d ^ 2, 4 * (D - 3 * d)],
       [-(3 * d ^ 4 + 3 * (d ^ 2 * D ^ 2)), -(12 * d ^ 3 + 6 * (d * D ^ 2)),
        -(18 * d ^ 2 + D ^ 2), 4 * (D - 3 * d)],
       [-d ^ 6, 6 * (d ^ 4 * D) - 6 * d ^ 5, 24 * (d ^ 3 * D) - 6 * d ^ 4 - 6 * (d ^ 2 * D ^ 2),
        16 * d ^ 3 + 24 * (d ^ 2 * D) - 12 * (d * D ^ 2), 30 * d ^ 2 - 5 * D ^ 2,
        (-4) * (D - 3 * d)],
       [0, 2 * (d ^ 6 * D), 3 * d ^ 6 + 12 * (d ^ 5 * D), 18 * d ^ 5 + 30 * (d ^ 4 * D),
        45 * d ^ 4 + 40 * (d ^ 3 * D) - 3 * (d ^ 2 * D ^ 2),
        60 * d ^ 3 + 24 * (d ^ 2 * D) - 6 * (d * D ^ 2), 42 * d ^ 2 - 3 * D ^ 2,
        (-4) * (D - 3 * d)]] := by rfl

/-- Real Horner evaluation in $r_y = 1 / y$ of a list of row polynomials matching
`siHornerRows`. -/
def evalHornerRows (a ry : ℝ) : List (List ℝ) → ℝ
  | [] => 0
  | [row] => evalPoly a row
  | row :: rest => evalPoly a row + ry * evalHornerRows a ry rest

/-- Unfolding lemma for `evalHornerRows` on the empty list. -/
@[simp] theorem evalHornerRows_nil (a ry : ℝ) : evalHornerRows a ry [] = 0 := by rfl

/-- Unfolding lemma for `evalHornerRows` on a singleton list. -/
@[simp] theorem evalHornerRows_singleton (a ry : ℝ) (row : List ℝ) :
    evalHornerRows a ry [row] = evalPoly a row := by rfl

/-- Unfolding lemma for `evalHornerRows` on a list of length at least 2. -/
@[simp] theorem evalHornerRows_cons_cons (a ry : ℝ) (r₁ r₂ : List ℝ) (rest : List (List ℝ)) :
    evalHornerRows a ry (r₁ :: r₂ :: rest) =
      evalPoly a r₁ + ry * evalHornerRows a ry (r₂ :: rest) := by rfl

/-- Soundness of `siHornerRows` against `evalHornerRows`. -/
theorem mem_siHornerRows {S : ℕ} (hS : 0 < S) {A ryI : ScaledInterval} {a ry : ℝ}
    (hA : A.mem S a) (hry : ryI.mem S ry)
    {rowsSI : List (List ScaledInterval)} {rows : List (List ℝ)}
    (hrows : List.Forall₂ (List.Forall₂ (ScaledInterval.mem S)) rowsSI rows) :
    (siHornerRows S A ryI rowsSI).mem S (evalHornerRows a ry rows) := by
  induction hrows with
  | nil => exact (by simpa using ScaledInterval.mem_ofInt hS 0 : (ScaledInterval.ofInt S 0).mem S 0)
  | @cons rSI r restSI rest hr hrest ih =>
    cases hrest with
    | nil => exact mem_siPolyHorner hS hA hr
    | cons _ _ =>
      exact ScaledInterval.mem_add (mem_siPolyHorner hS hA hr) (ScaledInterval.mem_mul hS hry ih)

private lemma mem_dPowers {S : ℕ} (hS : 0 < S) {dI : ScaledInterval} {d : ℝ} (hd : dI.mem S d) :
    (dI.sq S).mem S (d ^ 2) ∧ ((dI.sq S).mul S dI).mem S (d ^ 3) ∧
      ((dI.sq S).sq S).mem S (d ^ 4) ∧ (((dI.sq S).sq S).mul S dI).mem S (d ^ 5) ∧
      (((dI.sq S).sq S).mul S (dI.sq S)).mem S (d ^ 6) := by
  have hd2 := ScaledInterval.mem_sq hS hd
  have hd4 : ((dI.sq S).sq S).mem S (d ^ 4) := by
    simpa [show (d ^ 2) ^ 2 = d ^ 4 by ring] using ScaledInterval.mem_sq hS hd2
  exact ⟨hd2, by simpa [show d ^ 2 * d = d ^ 3 by ring] using ScaledInterval.mem_mul hS hd2 hd, hd4,
    by simpa [show d ^ 4 * d = d ^ 5 by ring] using ScaledInterval.mem_mul hS hd4 hd,
    by simpa [show d ^ 4 * d ^ 2 = d ^ 6 by ring] using ScaledInterval.mem_mul hS hd4 hd2⟩

private lemma sc_mem {S : ℕ} {I : ScaledInterval} {x : ℝ} (k : ℤ) (hx : I.mem S x) :
    (siScaleInt k I).mem S ((k : ℝ) * x) := mem_siScaleInt hx k

/-- Soundness of the precomputed scaled-interval polynomial table `omegaPbRowsSI`. -/
theorem forall₂_omegaPbRowsSI {S : ℕ} (hS : 0 < S) {dI DI : ScaledInterval} {d D : ℝ}
    (hd : dI.mem S d) (hD : DI.mem S D) :
    List.Forall₂ (List.Forall₂ (ScaledInterval.mem S))
      (omegaPbRowsSI S dI DI) (omegaPbRows d D) := by
  rw [omegaPbRows_def]
  obtain ⟨hd2, hd3, hd4, hd5, hd6⟩ := mem_dPowers hS hd
  have hD2 := ScaledInterval.mem_sq hS hD
  have he : (DI.sub (siScaleInt 3 dI)).mem S (D - 3 * d) := by
    simpa using ScaledInterval.mem_sub hD (sc_mem 3 hd)
  have hz : (ScaledInterval.ofInt S 0).mem S 0 := by simpa using ScaledInterval.mem_ofInt hS 0
  have hd2D := ScaledInterval.mem_mul hS hd2 hD; have hd3D := ScaledInterval.mem_mul hS hd3 hD
  have hd4D := ScaledInterval.mem_mul hS hd4 hD; have hd5D := ScaledInterval.mem_mul hS hd5 hD
  have hd6D := ScaledInterval.mem_mul hS hd6 hD; have hdD2 := ScaledInterval.mem_mul hS hd hD2
  have hd2D2 := ScaledInterval.mem_mul hS hd2 hD2; have hd3D2 := ScaledInterval.mem_mul hS hd3 hD2
  have A := @ScaledInterval.mem_add S; have B := @ScaledInterval.mem_sub S
  refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_
    (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)))) <;>
    simp only [List.forall₂_cons, List.forall₂_nil_left_iff, and_true]
  · exact he
  · exact ⟨by simpa using B (A hd3 (sc_mem 3 hd2D)) (sc_mem 3 hdD2),
      by simpa using B (sc_mem 12 hd2) (sc_mem 3 hD2), by simpa using sc_mem (-4) he⟩
  · exact ⟨by simpa using A (sc_mem 3 hd4D) hd3D2,
      by simpa using A (A (sc_mem 9 hd4) (sc_mem 14 hd3D)) (sc_mem 3 hd2D2),
      by simpa using B (A (sc_mem 39 hd3) (sc_mem 21 hd2D)) (sc_mem 3 hdD2),
      by simpa using B (sc_mem 60 hd2) (sc_mem 5 hD2), by simpa using sc_mem (-10) he⟩
  · exact ⟨hd6D, by simpa using A (sc_mem 3 hd6) (sc_mem 6 hd5D),
      by simpa using A (A (sc_mem 18 hd5) (sc_mem 12 hd4D)) (sc_mem 2 hd3D2),
      by simpa using A (A (sc_mem 42 hd4) (sc_mem 12 hd3D)) (sc_mem 6 hd2D2),
      by simpa using A (A (sc_mem 51 hd3) (sc_mem 9 hd2D)) (sc_mem 3 hdD2),
      by simpa using B (sc_mem 36 hd2) hD2, by simpa using sc_mem (-4) he⟩
  · exact ⟨hz, hz, ScaledInterval.mem_neg hd6D,
      by simpa using ScaledInterval.mem_neg (A hd6 (sc_mem 6 hd5D)),
      by simpa using B hd3D2 (A (sc_mem 6 hd5) (sc_mem 15 hd4D)),
      by simpa using B (sc_mem 3 hd2D2) (A (sc_mem 15 hd4) (sc_mem 18 hd3D)),
      by simpa using B (sc_mem 3 hdD2) (A (sc_mem 19 hd3) (sc_mem 9 hd2D)),
      by simpa using B hD2 (sc_mem 12 hd2), he⟩

/-- Soundness of the precomputed scaled-interval polynomial table `omegaPyRowsSI`. -/
theorem forall₂_omegaPyRowsSI {S : ℕ} (hS : 0 < S) {dI DI : ScaledInterval} {d D : ℝ}
    (hd : dI.mem S d) (hD : DI.mem S D) :
    List.Forall₂ (List.Forall₂ (ScaledInterval.mem S))
      (omegaPyRowsSI S dI DI) (omegaPyRows d D) := by
  rw [omegaPyRows_def]
  obtain ⟨hd2, hd3, hd4, hd5, hd6⟩ := mem_dPowers hS hd
  have hD2 := ScaledInterval.mem_sq hS hD
  have he : (DI.sub (siScaleInt 3 dI)).mem S (D - 3 * d) := by
    simpa using ScaledInterval.mem_sub hD (sc_mem 3 hd)
  have hz : (ScaledInterval.ofInt S 0).mem S 0 := by simpa using ScaledInterval.mem_ofInt hS 0
  have hd2D := ScaledInterval.mem_mul hS hd2 hD; have hd3D := ScaledInterval.mem_mul hS hd3 hD
  have hd4D := ScaledInterval.mem_mul hS hd4 hD; have hd5D := ScaledInterval.mem_mul hS hd5 hD
  have hd6D := ScaledInterval.mem_mul hS hd6 hD; have hdD2 := ScaledInterval.mem_mul hS hd hD2
  have hd2D2 := ScaledInterval.mem_mul hS hd2 hD2
  have A := @ScaledInterval.mem_add S; have B := @ScaledInterval.mem_sub S
  refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_
    (List.Forall₂.cons ?_ List.Forall₂.nil))) <;>
    simp only [List.forall₂_cons, List.forall₂_nil_left_iff, and_true]
  · exact ⟨by simpa using B hD2 (sc_mem 6 hd2), by simpa using sc_mem 4 he⟩
  · exact ⟨by simpa using ScaledInterval.mem_neg (A (sc_mem 3 hd4) (sc_mem 3 hd2D2)),
      by simpa using ScaledInterval.mem_neg (A (sc_mem 12 hd3) (sc_mem 6 hdD2)),
      by simpa using ScaledInterval.mem_neg (A (sc_mem 18 hd2) hD2), by simpa using sc_mem 4 he⟩
  · exact ⟨ScaledInterval.mem_neg hd6, by simpa using B (sc_mem 6 hd4D) (sc_mem 6 hd5),
      by simpa using B (B (sc_mem 24 hd3D) (sc_mem 6 hd4)) (sc_mem 6 hd2D2),
      by simpa using B (A (sc_mem 16 hd3) (sc_mem 24 hd2D)) (sc_mem 12 hdD2),
      by simpa using B (sc_mem 30 hd2) (sc_mem 5 hD2), by simpa using sc_mem (-4) he⟩
  · exact ⟨hz, by simpa using sc_mem 2 hd6D, by simpa using A (sc_mem 3 hd6) (sc_mem 12 hd5D),
      by simpa using A (sc_mem 18 hd5) (sc_mem 30 hd4D),
      by simpa using B (A (sc_mem 45 hd4) (sc_mem 40 hd3D)) (sc_mem 3 hd2D2),
      by simpa using B (A (sc_mem 60 hd3) (sc_mem 24 hd2D)) (sc_mem 6 hdD2),
      by simpa using B (sc_mem 42 hd2) (sc_mem 3 hD2), by simpa using sc_mem (-4) he⟩

/-! ### 4. Exact derivative identities for `phiWeight0Sq` and `P / Q` -/

/-- Common denominator $Q(a, y) = (a^2 + y)^2 ((a + \Delta)^2 + y) ((a + d)^2 + y)^3$ of
$\partial_\beta \Phi_0$ and $\partial_y \Phi_0$. -/
def omegaDenomQ (d D a y : ℝ) : ℝ :=
  (a ^ 2 + y) ^ 2 * ((a + D) ^ 2 + y) * ((a + d) ^ 2 + y) ^ 3

/-- Definitional unfolding of `omegaDenomQ`. -/
theorem omegaDenomQ_def (d D a y : ℝ) :
    omegaDenomQ d D a y = (a ^ 2 + y) ^ 2 * ((a + D) ^ 2 + y) * ((a + d) ^ 2 + y) ^ 3 := by rfl

/-- Normalized rational derivative $P_b(a, y) / Q(a, y)$ for
$\partial_\beta \Phi_0 / (2\Delta^2)$. -/
def omegaPbDivQ (d D a y : ℝ) : ℝ :=
  evalHornerRows a (1 / y) (omegaPbRows d D) * (y ^ 4 / omegaDenomQ d D a y)

/-- Definitional unfolding of `omegaPbDivQ`. -/
theorem omegaPbDivQ_def (d D a y : ℝ) :
    omegaPbDivQ d D a y =
      evalHornerRows a (1 / y) (omegaPbRows d D) * (y ^ 4 / omegaDenomQ d D a y) := by rfl

/-- Normalized rational derivative $P_y(a, y) / Q(a, y)$ for $\partial_y \Phi_0 / \Delta^2$. -/
def omegaPyDivQ (d D a y : ℝ) : ℝ :=
  evalHornerRows a (1 / y) (omegaPyRows d D) * (y ^ 3 / omegaDenomQ d D a y)

/-- Definitional unfolding of `omegaPyDivQ`. -/
theorem omegaPyDivQ_def (d D a y : ℝ) :
    omegaPyDivQ d D a y =
      evalHornerRows a (1 / y) (omegaPyRows d D) * (y ^ 3 / omegaDenomQ d D a y) := by rfl

/-- Logarithmic derivative $Q_a(a, y) / Q(a, y)$ with respect to $a$. -/
def omegaQLogDeriv (d D a y : ℝ) : ℝ :=
  4 * a / (a ^ 2 + y) + 2 * (a + D) / ((a + D) ^ 2 + y) + 6 * (a + d) / ((a + d) ^ 2 + y)

/-- Definitional unfolding of `omegaQLogDeriv`. -/
theorem omegaQLogDeriv_def (d D a y : ℝ) :
    omegaQLogDeriv d D a y =
      4 * a / (a ^ 2 + y) + 2 * (a + D) / ((a + D) ^ 2 + y) +
        6 * (a + d) / ((a + d) ^ 2 + y) := by rfl

private lemma omegaDenomQ_pos {d D a y : ℝ} (hy : 0 < y) : 0 < omegaDenomQ d D a y := by
  rw [omegaDenomQ_def]; positivity

private lemma hasDerivAt_evalHornerRows (rows : List (List ℝ)) (a ry : ℝ) :
    HasDerivAt (fun t ↦ evalHornerRows t ry rows)
      (evalHornerRows a ry (rows.map polyDeriv)) a := by
  induction rows with
  | nil => simpa using hasDerivAt_const a (0 : ℝ)
  | cons row rest ih =>
    cases rest with
    | nil => simpa using hasDerivAt_evalPoly row a
    | cons _ _ => simpa using (hasDerivAt_evalPoly row a).fun_add (ih.const_mul ry)

private lemma hasDerivAt_omegaDenomQ_a (d D a : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t ↦ omegaDenomQ d D t y) (omegaDenomQ d D a y * omegaQLogDeriv d D a y) a := by
  have hpos : ∀ t : ℝ, 0 < t ^ 2 + y := fun t ↦ by positivity
  have hq : ∀ c : ℝ, HasDerivAt (fun t : ℝ ↦ (t + c) ^ 2 + y) (2 * (a + c)) a := fun c ↦ by
    refine (((hasDerivAt_pow 2 (a + c)).comp a
      ((hasDerivAt_id' a).add_const c)).add_const y).congr_deriv ?_; ring
  have h1 : HasDerivAt (fun t : ℝ ↦ (t ^ 2 + y) ^ 2) (4 * a * (a ^ 2 + y)) a := by
    refine ((hasDerivAt_pow 2 (a ^ 2 + y)).comp a ((hasDerivAt_pow 2 a).add_const y)).congr_deriv
      ?_; ring
  have h3 : HasDerivAt (fun t : ℝ ↦ ((t + d) ^ 2 + y) ^ 3)
      (6 * (a + d) * ((a + d) ^ 2 + y) ^ 2) a := by
    refine ((hasDerivAt_pow 3 ((a + d) ^ 2 + y)).comp a (hq d)).congr_deriv ?_; ring
  refine ((h1.fun_mul (hq D)).fun_mul h3).congr_deriv ?_
  rw [omegaDenomQ_def, omegaQLogDeriv_def]
  field_simp [(hpos a).ne', (hpos (a + D)).ne', (hpos (a + d)).ne']

/-- Exact derivative of $P_b(a, y) / Q(a, y)$ with respect to $a$ for $y > 0$. -/
theorem hasDerivAt_omegaPbDivQ_a (d D a : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t ↦ omegaPbDivQ d D t y)
      (evalHornerRows a (1 / y) ((omegaPbRows d D).tail.map polyDeriv) *
          (y ^ 3 / omegaDenomQ d D a y) -
        omegaPbDivQ d D a y * omegaQLogDeriv d D a y) a := by
  have hQpos := omegaDenomQ_pos (d := d) (D := D) (a := a) hy
  have hnum : HasDerivAt (fun t ↦ evalHornerRows t (1 / y) (omegaPbRows d D) * y ^ 4)
      (evalHornerRows a (1 / y) ((omegaPbRows d D).tail.map polyDeriv) * y ^ 3) a := by
    refine ((hasDerivAt_evalHornerRows (omegaPbRows d D) a (1 / y)).mul_const (y ^ 4)).congr_deriv
      ?_
    rw [show evalHornerRows a (1 / y) ((omegaPbRows d D).map polyDeriv) =
      (1 / y) * evalHornerRows a (1 / y) ((omegaPbRows d D).tail.map polyDeriv) by
        rw [omegaPbRows_def]
        simp [evalHornerRows_cons_cons, polyDeriv_cons, polyDerivAux_nil, evalPoly_nil]]
    field_simp [hy.ne']
  rw [show (fun t ↦ omegaPbDivQ d D t y) =
    fun t ↦ (evalHornerRows t (1 / y) (omegaPbRows d D) * y ^ 4) / omegaDenomQ d D t y by
      ext t; rw [omegaPbDivQ_def]; ring]
  refine (hnum.fun_div (hasDerivAt_omegaDenomQ_a d D a hy) hQpos.ne').congr_deriv ?_
  rw [omegaPbDivQ_def]; field_simp [hQpos.ne']

/-- Exact derivative of $P_y(a, y) / Q(a, y)$ with respect to $a$ for $y > 0$. -/
theorem hasDerivAt_omegaPyDivQ_a (d D a : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t ↦ omegaPyDivQ d D t y)
      (evalHornerRows a (1 / y) ((omegaPyRows d D).map polyDeriv) *
          (y ^ 3 / omegaDenomQ d D a y) -
        omegaPyDivQ d D a y * omegaQLogDeriv d D a y) a := by
  have hQpos := omegaDenomQ_pos (d := d) (D := D) (a := a) hy
  have hnum := (hasDerivAt_evalHornerRows (omegaPyRows d D) a (1 / y)).mul_const (y ^ 3)
  rw [show (fun t ↦ omegaPyDivQ d D t y) =
    fun t ↦ (evalHornerRows t (1 / y) (omegaPyRows d D) * y ^ 3) / omegaDenomQ d D t y by
      ext t; rw [omegaPyDivQ_def]; ring]
  refine (hnum.fun_div (hasDerivAt_omegaDenomQ_a d D a hy) hQpos.ne').congr_deriv ?_
  rw [omegaPyDivQ_def]; field_simp [hQpos.ne']

private lemma evalHornerRows_five_mul (a y : ℝ) (hy : y ≠ 0) (r4 r3 r2 r1 r0 : List ℝ) :
    evalHornerRows a (1 / y) [r4, r3, r2, r1, r0] * y ^ 4 =
      evalPoly a r4 * y ^ 4 + evalPoly a r3 * y ^ 3 + evalPoly a r2 * y ^ 2 +
        evalPoly a r1 * y + evalPoly a r0 := by
  simp only [evalHornerRows_cons_cons, evalHornerRows_singleton]; field_simp [hy]; ring

private lemma evalHornerRows_four_mul (a y : ℝ) (hy : y ≠ 0) (r3 r2 r1 r0 : List ℝ) :
    evalHornerRows a (1 / y) [r3, r2, r1, r0] * y ^ 3 =
      evalPoly a r3 * y ^ 3 + evalPoly a r2 * y ^ 2 + evalPoly a r1 * y + evalPoly a r0 := by
  simp only [evalHornerRows_cons_cons, evalHornerRows_singleton]; field_simp [hy]; ring

private lemma poly4_eq {c₄ c₃ c₂ c₁ c₀ d₄ d₃ d₂ d₁ d₀ y : ℝ}
    (h₄ : c₄ = d₄) (h₃ : c₃ = d₃) (h₂ : c₂ = d₂) (h₁ : c₁ = d₁) (h₀ : c₀ = d₀) :
    c₄ * y ^ 4 + c₃ * y ^ 3 + c₂ * y ^ 2 + c₁ * y + c₀ =
      d₄ * y ^ 4 + d₃ * y ^ 3 + d₂ * y ^ 2 + d₁ * y + d₀ := by rw [h₄, h₃, h₂, h₁, h₀]

private lemma pb_poly_identity (d D a y : ℝ) (hy : y ≠ 0) :
    -(2 * (a + D) * (a ^ 2 + y) ^ 2 * ((a + d) ^ 2 + y) ^ 3 -
      2 * a * (a ^ 2 + y) * ((a + D) ^ 2 + y) * ((a + d) ^ 2 + y) ^ 3 -
      2 * D * (y - a ^ 2) * ((a + D) ^ 2 + y) * ((a + d) ^ 2 + y) ^ 3 +
      2 * D ^ 2 * (a + d) * (3 * y - (a + d) ^ 2) * (a ^ 2 + y) ^ 2 * ((a + D) ^ 2 + y)) =
    2 * D ^ 2 * (evalHornerRows a (1 / y) (omegaPbRows d D) * y ^ 4) := by
  have h123 : -(2 * (a + D) * (a ^ 2 + y) ^ 2 - 2 * a * (a ^ 2 + y) * ((a + D) ^ 2 + y) -
      2 * D * (y - a ^ 2) * ((a + D) ^ 2 + y)) =
      2 * D ^ 2 * ((D + 3 * a) * y - (D * a ^ 2 + a ^ 3)) := by ring
  rw [show -(2 * (a + D) * (a ^ 2 + y) ^ 2 * ((a + d) ^ 2 + y) ^ 3 -
        2 * a * (a ^ 2 + y) * ((a + D) ^ 2 + y) * ((a + d) ^ 2 + y) ^ 3 -
        2 * D * (y - a ^ 2) * ((a + D) ^ 2 + y) * ((a + d) ^ 2 + y) ^ 3 +
        2 * D ^ 2 * (a + d) * (3 * y - (a + d) ^ 2) * (a ^ 2 + y) ^ 2 * ((a + D) ^ 2 + y)) =
      2 * D ^ 2 * (((D + 3 * a) * y + -(D * a ^ 2 + a ^ 3)) * ((a + d) ^ 2 + y) ^ 3 +
        ((-3 * (a + d)) * y + (a + d) ^ 3) * ((a ^ 2 + y) ^ 2 * ((a + D) ^ 2 + y))) by
    linear_combination ((a + d) ^ 2 + y) ^ 3 * h123]; congr 1
  rw [omegaPbRows_def, evalHornerRows_five_mul a y hy]
  set c := a + d; set s := a ^ 2; set u := (a + D) ^ 2; set v := c ^ 2
  set p1 := D + 3 * a; set p0 := -(D * a ^ 2 + a ^ 3); set q1 := -3 * c; set q0 := c ^ 3
  rw [show (p1 * y + p0) * (v + y) ^ 3 + (q1 * y + q0) * ((s + y) ^ 2 * (u + y)) =
      (p1 + q1) * y ^ 4 + (p1 * (3 * v) + p0 + q1 * (2 * s + u) + q0) * y ^ 3 +
      (p1 * (3 * v ^ 2) + p0 * (3 * v) + q1 * (s ^ 2 + 2 * s * u) + q0 * (2 * s + u)) * y ^ 2 +
      (p1 * v ^ 3 + p0 * (3 * v ^ 2) + q1 * (s ^ 2 * u) + q0 * (s ^ 2 + 2 * s * u)) * y +
      (p0 * v ^ 3 + q0 * (s ^ 2 * u)) by ring]
  refine poly4_eq ?_ ?_ ?_ ?_ ?_ <;>
    (simp only [evalPoly_cons, evalPoly_nil, p1, p0, q1, q0, v, s, u, c]; ring)

private lemma py_poly_identity (d D a y : ℝ) (hy : y ≠ 0) :
    ((a ^ 2 + y) ^ 2 * ((a + d) ^ 2 + y) ^ 3 -
      (a ^ 2 + y) * ((a + D) ^ 2 + y) * ((a + d) ^ 2 + y) ^ 3 +
      2 * D * a * ((a + D) ^ 2 + y) * ((a + d) ^ 2 + y) ^ 3 +
      D ^ 2 * (y - 3 * (a + d) ^ 2) * (a ^ 2 + y) ^ 2 * ((a + D) ^ 2 + y)) =
    D ^ 2 * (evalHornerRows a (1 / y) (omegaPyRows d D) * y ^ 3) := by
  have h123 : (a ^ 2 + y) ^ 2 - (a ^ 2 + y) * ((a + D) ^ 2 + y) +
      2 * D * a * ((a + D) ^ 2 + y) = D ^ 2 * (-y + (3 * a ^ 2 + 2 * a * D)) := by ring
  rw [show ((a ^ 2 + y) ^ 2 * ((a + d) ^ 2 + y) ^ 3 -
        (a ^ 2 + y) * ((a + D) ^ 2 + y) * ((a + d) ^ 2 + y) ^ 3 +
        2 * D * a * ((a + D) ^ 2 + y) * ((a + d) ^ 2 + y) ^ 3 +
        D ^ 2 * (y - 3 * (a + d) ^ 2) * (a ^ 2 + y) ^ 2 * ((a + D) ^ 2 + y)) =
      D ^ 2 * ((-y + (3 * a ^ 2 + 2 * a * D)) * ((a + d) ^ 2 + y) ^ 3 +
        (y + (-3 * (a + d) ^ 2)) * ((a ^ 2 + y) ^ 2 * ((a + D) ^ 2 + y))) by
    linear_combination ((a + d) ^ 2 + y) ^ 3 * h123]; congr 1
  rw [omegaPyRows_def, evalHornerRows_four_mul a y hy]
  set s := a ^ 2; set u := (a + D) ^ 2; set v := (a + d) ^ 2
  set r0 := 3 * a ^ 2 + 2 * a * D; set w0 := -3 * v
  rw [show (-y + r0) * (v + y) ^ 3 + (y + w0) * ((s + y) ^ 2 * (u + y)) =
      0 * y ^ 4 + (-(3 * v) + r0 + (2 * s + u) + w0) * y ^ 3 +
      (-(3 * v ^ 2) + r0 * (3 * v) + (s ^ 2 + 2 * s * u) + w0 * (2 * s + u)) * y ^ 2 +
      (-v ^ 3 + r0 * (3 * v ^ 2) + s ^ 2 * u + w0 * (s ^ 2 + 2 * s * u)) * y +
      (r0 * v ^ 3 + w0 * (s ^ 2 * u)) by ring,
    show evalPoly a [D ^ 2 - 6 * d ^ 2, 4 * (D - 3 * d)] * y ^ 3 =
      0 * y ^ 4 + evalPoly a [D ^ 2 - 6 * d ^ 2, 4 * (D - 3 * d)] * y ^ 3 by ring]
  refine poly4_eq rfl ?_ ?_ ?_ ?_ <;>
    (simp only [evalPoly_cons, evalPoly_nil, r0, w0, v, s, u]; ring)

/-- Exact partial derivative $\partial_\beta \Phi_0(\beta, y) = 2 \Delta^2 P_b / Q$ for $y > 0$. -/
theorem hasDerivAt_phiWeight0Sq_b (σ : ℝ × ℝ × ℝ) (b : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t ↦ phiWeight0Sq σ t y)
      (2 * (σ.2.1 - σ.1) ^ 2 * omegaPbDivQ (σ.2.2 - σ.1) (σ.2.1 - σ.1) (σ.1 - b) y) b := by
  set a := σ.1 - b; set d := σ.2.2 - σ.1; set D := σ.2.1 - σ.1
  have h1 : σ.2.1 - b = a + D := by ring
  have h2 : σ.2.2 - b = a + d := by ring
  have hpos : ∀ t : ℝ, 0 < t ^ 2 + y := fun t ↦ by positivity
  have hlin : ∀ c : ℝ, HasDerivAt (fun t : ℝ ↦ (c - t) ^ 2 + y) (-2 * (c - b)) b := fun c ↦ by
    refine (((hasDerivAt_pow 2 (c - b)).comp b
      (by simpa using (hasDerivAt_id' b).const_sub c)).add_const y).congr_deriv ?_; ring
  have hlog : HasDerivAt (fun t ↦ Real.log (((σ.2.1 - t) ^ 2 + y) / ((σ.1 - t) ^ 2 + y)))
      ((-2 * (a + D)) / ((a + D) ^ 2 + y) - (-2 * a) / (a ^ 2 + y)) b := by
    refine (((hlin σ.2.1).fun_div (hlin σ.1) (by positivity)).log
      (by rw [h1]; exact (div_pos (hpos _) (hpos _)).ne')).congr_deriv ?_
    rw [h1]; field_simp [(hpos a).ne', (hpos (a + D)).ne']; ring
  have hterm2 : HasDerivAt (fun t ↦ 2 * D * (σ.1 - t) / ((σ.1 - t) ^ 2 + y))
      (-2 * D * (y - a ^ 2) / (a ^ 2 + y) ^ 2) b := by
    refine (((by simpa using ((hasDerivAt_id' b).const_sub σ.1).const_mul (2 * D) :
      HasDerivAt (fun t : ℝ ↦ 2 * D * (σ.1 - t)) (-2 * D) b)).fun_div (hlin σ.1)
      (by positivity)).congr_deriv ?_; field_simp [(hpos a).ne']; ring
  have hterm3 : HasDerivAt (fun t ↦ D ^ 2 * ((σ.2.2 - t) ^ 2 - y) / (y + (σ.2.2 - t) ^ 2) ^ 2)
      (-(2 * D ^ 2 * (a + d) * (3 * y - (a + d) ^ 2) / ((a + d) ^ 2 + y) ^ 3)) b := by
    have hnum : HasDerivAt (fun t : ℝ ↦ D ^ 2 * ((σ.2.2 - t) ^ 2 - y))
        (D ^ 2 * (-2 * (σ.2.2 - b))) b :=
      ((((hasDerivAt_pow 2 (σ.2.2 - b)).comp b
        (by simpa using (hasDerivAt_id' b).const_sub σ.2.2)).sub_const y).congr_deriv
        (by ring)).const_mul (D ^ 2)
    have hden : HasDerivAt (fun t : ℝ ↦ (y + (σ.2.2 - t) ^ 2) ^ 2)
        (2 * (y + (σ.2.2 - b) ^ 2) * (-2 * (σ.2.2 - b))) b := by
      have hbase : HasDerivAt (fun t : ℝ ↦ y + (σ.2.2 - t) ^ 2) (-2 * (σ.2.2 - b)) b := by
        convert hlin σ.2.2 using 1; ext t; ring
      refine ((hasDerivAt_pow 2 (y + (σ.2.2 - b) ^ 2)).comp b hbase).congr_deriv ?_; ring
    refine (hnum.fun_div hden (by rw [h2]; positivity)).congr_deriv ?_
    rw [h2]; have hyc : y + (a + d) ^ 2 ≠ 0 := by linarith [hpos (a + d)]
    field_simp [(hpos (a + d)).ne', hyc]; ring
  refine ((hlog.fun_sub hterm2).fun_add hterm3).congr_deriv ?_
  rw [omegaPbDivQ_def, omegaDenomQ_def,
    show 2 * D ^ 2 * (evalHornerRows a (1 / y) (omegaPbRows d D) *
        (y ^ 4 / ((a ^ 2 + y) ^ 2 * ((a + D) ^ 2 + y) * ((a + d) ^ 2 + y) ^ 3))) =
      (2 * D ^ 2 * (evalHornerRows a (1 / y) (omegaPbRows d D) * y ^ 4)) /
        ((a ^ 2 + y) ^ 2 * ((a + D) ^ 2 + y) * ((a + d) ^ 2 + y) ^ 3) by ring,
    ← pb_poly_identity d D a y hy.ne']
  field_simp [(hpos a).ne', (hpos (a + D)).ne', (hpos (a + d)).ne']; ring

/-- Exact partial derivative $\partial_y \Phi_0(\beta, y) = \Delta^2 P_y / Q$ for $y > 0$. -/
theorem hasDerivAt_phiWeight0Sq_y (σ : ℝ × ℝ × ℝ) (b : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t ↦ phiWeight0Sq σ b t)
      ((σ.2.1 - σ.1) ^ 2 * omegaPyDivQ (σ.2.2 - σ.1) (σ.2.1 - σ.1) (σ.1 - b) y) y := by
  set a := σ.1 - b; set d := σ.2.2 - σ.1; set D := σ.2.1 - σ.1
  have h1 : σ.2.1 - b = a + D := by ring
  have h2 : σ.2.2 - b = a + d := by ring
  have hpos : ∀ t : ℝ, 0 < t ^ 2 + y := fun t ↦ by positivity
  have hlin : ∀ c : ℝ, HasDerivAt (fun t : ℝ ↦ c ^ 2 + t) 1 y := fun c ↦
    (hasDerivAt_id' y).const_add (c ^ 2)
  have hlog : HasDerivAt (fun t ↦ Real.log (((σ.2.1 - b) ^ 2 + t) / ((σ.1 - b) ^ 2 + t)))
      (1 / ((a + D) ^ 2 + y) - 1 / (a ^ 2 + y)) y := by
    refine (((hlin (σ.2.1 - b)).fun_div (hlin (σ.1 - b)) (by positivity)).log
      (by rw [h1]; exact (div_pos (hpos _) (hpos _)).ne')).congr_deriv ?_
    rw [h1, show σ.1 - b = a from rfl]; field_simp [(hpos a).ne', (hpos (a + D)).ne']
  have hterm2 : HasDerivAt (fun t ↦ 2 * D * a / (a ^ 2 + t)) (-(2 * D * a / (a ^ 2 + y) ^ 2)) y :=
    ((hasDerivAt_const y (2 * D * a)).fun_div (hlin a) (hpos a).ne').congr_deriv
      (by field_simp [(hpos a).ne']; ring)
  have hterm3 : HasDerivAt (fun t ↦ D ^ 2 * ((σ.2.2 - b) ^ 2 - t) / (t + (σ.2.2 - b) ^ 2) ^ 2)
      (D ^ 2 * (y - 3 * (a + d) ^ 2) / ((a + d) ^ 2 + y) ^ 3) y := by
    have hnum : HasDerivAt (fun t : ℝ ↦ D ^ 2 * ((σ.2.2 - b) ^ 2 - t)) (-D ^ 2) y := by
      simpa using ((hasDerivAt_id' y).const_sub ((σ.2.2 - b) ^ 2)).const_mul (D ^ 2)
    have hden : HasDerivAt (fun t : ℝ ↦ (t + (σ.2.2 - b) ^ 2) ^ 2)
        (2 * (y + (σ.2.2 - b) ^ 2)) y := by
      refine ((hasDerivAt_pow 2 (y + (σ.2.2 - b) ^ 2)).comp y
        ((hasDerivAt_id' y).add_const ((σ.2.2 - b) ^ 2))).congr_deriv ?_; ring
    refine (hnum.fun_div hden (by rw [h2]; positivity)).congr_deriv ?_
    rw [h2]; have hyc : y + (a + d) ^ 2 ≠ 0 := by linarith [hpos (a + d)]
    field_simp [(hpos (a + d)).ne', hyc]; ring
  refine ((hlog.fun_sub hterm2).fun_add hterm3).congr_deriv ?_
  rw [omegaPyDivQ_def, omegaDenomQ_def,
    show D ^ 2 * (evalHornerRows a (1 / y) (omegaPyRows d D) *
        (y ^ 3 / ((a ^ 2 + y) ^ 2 * ((a + D) ^ 2 + y) * ((a + d) ^ 2 + y) ^ 3))) =
      (D ^ 2 * (evalHornerRows a (1 / y) (omegaPyRows d D) * y ^ 3)) /
        ((a ^ 2 + y) ^ 2 * ((a + D) ^ 2 + y) * ((a + d) ^ 2 + y) ^ 3) by ring,
    ← py_poly_identity d D a y hy.ne']
  field_simp [(hpos a).ne', (hpos (a + D)).ne', (hpos (a + d)).ne']; ring

/-! ### 5. Rational derivative and 2D box derivative enclosure soundness -/

/-- Soundness of `evalPbDivQSI?` against `evalHornerRows a (1 / y) rows * (y ^ 4 / Q)`. -/
theorem mem_evalPbDivQSI? {S : ℕ} (hS : 0 < S)
    {rowsSI : List (List ScaledInterval)} {rows : List (List ℝ)}
    (hrows : List.Forall₂ (List.Forall₂ (ScaledInterval.mem S)) rowsSI rows)
    {dI DI A Y K : ScaledInterval} {d D a y : ℝ}
    (hd : dI.mem S d) (hD : DI.mem S D) (hA : A.mem S a) (hY : Y.mem S y) (hy : 0 < y)
    (hK : evalPbDivQSI? S rowsSI dI DI A Y = some K) :
    K.mem S (evalHornerRows a (1 / y) rows * (y ^ 4 / omegaDenomQ d D a y)) := by
  change (do
    let ry ← (ScaledInterval.ofInt S 1).div? S Y; let rC ← siMonR? S (A.add dI) Y
    let qA ← siMonQ? S A Y; let qAD ← siMonQ? S (A.add DI) Y; let qC ← siMonQ? S (A.add dI) Y
    some ((siHornerRows S A ry rowsSI).mul S
      (((qA.sq S).mul S qAD).mul S (qC.mul S (rC.sq S))))) = some K at hK
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hK
  obtain ⟨ry, hry, rC, hrC, qA, hqA, qAD, hqAD, qC, hqC, rfl⟩ := hK
  have h1 : (ScaledInterval.ofInt S 1).mem S 1 := by simpa using ScaledInterval.mem_ofInt hS 1
  have hC := ScaledInterval.mem_add hA hd; have hAD := ScaledInterval.mem_add hA hD
  have hfac := ScaledInterval.mem_mul hS
    (ScaledInterval.mem_mul hS (ScaledInterval.mem_sq hS (mem_siMonQ? hS hA hY hy hqA))
      (mem_siMonQ? hS hAD hY hy hqAD))
    (ScaledInterval.mem_mul hS (mem_siMonQ? hS hC hY hy hqC)
      (ScaledInterval.mem_sq hS (mem_siMonR? hS hC hY hrC)))
  rw [show ((y / (a ^ 2 + y)) ^ 2 * (y / ((a + D) ^ 2 + y))) *
      ((y / ((a + d) ^ 2 + y)) * (1 / ((a + d) ^ 2 + y)) ^ 2) = y ^ 4 / omegaDenomQ d D a y by
    simp only [omegaDenomQ_def, div_pow, div_mul_div_comm]; congr 1 <;> ring] at hfac
  exact ScaledInterval.mem_mul hS
    (mem_siHornerRows hS hA (ScaledInterval.mem_div? hS hry h1 hY) hrows) hfac

/-- Soundness of `evalPyDivQSI?` against `evalHornerRows a (1 / y) rows * (y ^ 3 / Q)`. -/
theorem mem_evalPyDivQSI? {S : ℕ} (hS : 0 < S)
    {rowsSI : List (List ScaledInterval)} {rows : List (List ℝ)}
    (hrows : List.Forall₂ (List.Forall₂ (ScaledInterval.mem S)) rowsSI rows)
    {dI DI A Y K : ScaledInterval} {d D a y : ℝ}
    (hd : dI.mem S d) (hD : DI.mem S D) (hA : A.mem S a) (hY : Y.mem S y) (hy : 0 < y)
    (hK : evalPyDivQSI? S rowsSI dI DI A Y = some K) :
    K.mem S (evalHornerRows a (1 / y) rows * (y ^ 3 / omegaDenomQ d D a y)) := by
  change (do
    let ry ← (ScaledInterval.ofInt S 1).div? S Y; let rC ← siMonR? S (A.add dI) Y
    let qA ← siMonQ? S A Y; let qAD ← siMonQ? S (A.add DI) Y
    some ((siHornerRows S A ry rowsSI).mul S
      (((qA.sq S).mul S qAD).mul S ((rC.sq S).mul S rC)))) = some K at hK
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hK
  obtain ⟨ry, hry, rC, hrC, qA, hqA, qAD, hqAD, rfl⟩ := hK
  have h1 : (ScaledInterval.ofInt S 1).mem S 1 := by simpa using ScaledInterval.mem_ofInt hS 1
  have hrCM := mem_siMonR? hS (ScaledInterval.mem_add hA hd) hY hrC
  have hfac := ScaledInterval.mem_mul hS
    (ScaledInterval.mem_mul hS (ScaledInterval.mem_sq hS (mem_siMonQ? hS hA hY hy hqA))
      (mem_siMonQ? hS (ScaledInterval.mem_add hA hD) hY hy hqAD))
    (ScaledInterval.mem_mul hS (ScaledInterval.mem_sq hS hrCM) hrCM)
  rw [show ((y / (a ^ 2 + y)) ^ 2 * (y / ((a + D) ^ 2 + y))) *
      ((1 / ((a + d) ^ 2 + y)) ^ 2 * (1 / ((a + d) ^ 2 + y))) = y ^ 3 / omegaDenomQ d D a y by
    simp only [omegaDenomQ_def, div_pow, div_mul_div_comm]; congr 1; ring] at hfac
  exact ScaledInterval.mem_mul hS
    (mem_siHornerRows hS hA (ScaledInterval.mem_div? hS hry h1 hY) hrows) hfac

/-- Soundness of `evalQLogDerivSI?` against `omegaQLogDeriv d D a y`. -/
theorem mem_evalQLogDerivSI? {S : ℕ} (hS : 0 < S)
    {dI DI A Y K : ScaledInterval} {d D a y : ℝ}
    (hd : dI.mem S d) (hD : DI.mem S D) (hA : A.mem S a) (hY : Y.mem S y)
    (hK : evalQLogDerivSI? S dI DI A Y = some K) :
    K.mem S (omegaQLogDeriv d D a y) := by
  change (do
    let rA ← siMonR? S A Y; let rAD ← siMonR? S (A.add DI) Y; let rC ← siMonR? S (A.add dI) Y
    some ((((siScaleInt 4 A).mul S rA).add ((siScaleInt 2 (A.add DI)).mul S rAD)).add
      ((siScaleInt 6 (A.add dI)).mul S rC))) = some K at hK
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hK
  obtain ⟨rA, hrA, rAD, hrAD, rC, hrC, rfl⟩ := hK
  have hC := ScaledInterval.mem_add hA hd; have hAD := ScaledInterval.mem_add hA hD
  rw [omegaQLogDeriv_def]
  exact ScaledInterval.mem_add (ScaledInterval.mem_add
      (by simpa [one_div, div_eq_mul_inv] using
        ScaledInterval.mem_mul hS (mem_siScaleInt hA 4) (mem_siMonR? hS hA hY hrA))
      (by simpa [one_div, div_eq_mul_inv] using
        ScaledInterval.mem_mul hS (mem_siScaleInt hAD 2) (mem_siMonR? hS hAD hY hrAD)))
    (by simpa [one_div, div_eq_mul_inv] using
      ScaledInterval.mem_mul hS (mem_siScaleInt hC 6) (mem_siMonR? hS hC hY hrC))

/-- Soundness of `evalNegDPbDivQSI?` as an enclosure of $-\partial_a (P_b / Q)$. -/
theorem mem_evalNegDPbDivQSI? {S : ℕ} (hS : 0 < S)
    {pbSI pbpSI : List (List ScaledInterval)} {dI DI A Y K : ScaledInterval} {d D a y : ℝ}
    (hpb : List.Forall₂ (List.Forall₂ (ScaledInterval.mem S)) pbSI (omegaPbRows d D))
    (hpbp : List.Forall₂ (List.Forall₂ (ScaledInterval.mem S)) pbpSI
      ((omegaPbRows d D).tail.map polyDeriv))
    (hd : dI.mem S d) (hD : DI.mem S D) (hA : A.mem S a) (hY : Y.mem S y) (hy : 0 < y)
    (hK : evalNegDPbDivQSI? S pbSI pbpSI dI DI A Y = some K) :
    K.mem S (omegaPbDivQ d D a y * omegaQLogDeriv d D a y -
      evalHornerRows a (1 / y) ((omegaPbRows d D).tail.map polyDeriv) *
        (y ^ 3 / omegaDenomQ d D a y)) := by
  change (do
    let pq ← evalPbDivQSI? S pbSI dI DI A Y; let qlog ← evalQLogDerivSI? S dI DI A Y
    let pq' ← evalPyDivQSI? S pbpSI dI DI A Y; some ((pq.mul S qlog).sub pq')) = some K at hK
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hK
  obtain ⟨pq, hpq, qlog, hqlog, pq', hpq', rfl⟩ := hK
  exact ScaledInterval.mem_sub (ScaledInterval.mem_mul hS
      (mem_evalPbDivQSI? hS hpb hd hD hA hY hy hpq) (mem_evalQLogDerivSI? hS hd hD hA hY hqlog))
    (mem_evalPyDivQSI? hS hpbp hd hD hA hY hy hpq')

/-- Soundness of `evalNegDPyDivQSI?` as an enclosure of $-\partial_a (P_y / Q)$. -/
theorem mem_evalNegDPyDivQSI? {S : ℕ} (hS : 0 < S)
    {pySI pypSI : List (List ScaledInterval)} {dI DI A Y K : ScaledInterval} {d D a y : ℝ}
    (hpy : List.Forall₂ (List.Forall₂ (ScaledInterval.mem S)) pySI (omegaPyRows d D))
    (hpyp : List.Forall₂ (List.Forall₂ (ScaledInterval.mem S)) pypSI
      ((omegaPyRows d D).map polyDeriv))
    (hd : dI.mem S d) (hD : DI.mem S D) (hA : A.mem S a) (hY : Y.mem S y) (hy : 0 < y)
    (hK : evalNegDPyDivQSI? S pySI pypSI dI DI A Y = some K) :
    K.mem S (omegaPyDivQ d D a y * omegaQLogDeriv d D a y -
      evalHornerRows a (1 / y) ((omegaPyRows d D).map polyDeriv) *
        (y ^ 3 / omegaDenomQ d D a y)) := by
  change (do
    let pq ← evalPyDivQSI? S pySI dI DI A Y; let qlog ← evalQLogDerivSI? S dI DI A Y
    let pq' ← evalPyDivQSI? S pypSI dI DI A Y; some ((pq.mul S qlog).sub pq')) = some K at hK
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hK
  obtain ⟨pq, hpq, qlog, hqlog, pq', hpq', rfl⟩ := hK
  exact ScaledInterval.mem_sub (ScaledInterval.mem_mul hS
      (mem_evalPyDivQSI? hS hpy hd hD hA hY hy hpq) (mem_evalQLogDerivSI? hS hd hD hA hY hqlog))
    (mem_evalPyDivQSI? hS hpyp hd hD hA hY hy hpq')

private lemma exists_mvt_mem_neg_deriv {S : ℕ} {f f' : ℝ → ℝ} {A hI K : ScaledInterval}
    {a h : ℝ} (hA : A.mem S a) (hh : hI.mem S h) (hh0 : 0 ≤ h)
    (hderiv : ∀ t ∈ Set.Icc a (a + h), HasDerivAt f (f' t) t)
    (hK : ∀ t, (ScaledInterval.mk A.lo (A.add hI).hi).mem S t → K.mem S (-f' t)) :
    ∃ r, K.mem S r ∧ f a - f (a + h) = h * r := by
  rcases eq_or_lt_of_le hh0 with rfl | hpos
  · exact ⟨-f' a, hK a ⟨hA.1, by simpa using (ScaledInterval.mem_add hA hh).2⟩, by simp⟩
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' (by linarith : a < a + h)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hderiv t ⟨ht.1.le, ht.2.le⟩)
    rw [show a + h - a = h by ring, eq_div_iff hpos.ne'] at hslope
    exact ⟨-f' ξ, hK ξ ⟨le_trans hA.1 hξ.1.le, le_trans hξ.2.le (ScaledInterval.mem_add hA hh).2⟩,
      by linarith⟩

/-- Soundness of `dOmegaSqBoxSI?`: every `(b, y)` in `[b₀/S, b₁/S] × [y₀/S, y₁/S]` (with
`0 < y₀` and `0 ≤ h`) admits exact partial derivatives of `omegaWeightSq` enclosed by `dOb` and
`dOy`. -/
theorem mem_dOmegaSqBoxSI? {S : ℕ} (hS : 0 < S)
    {pbSI pbpSI pySI pypSI : List (List ScaledInterval)}
    {σ₀I dI DI hI ηI dOb dOy : ScaledInterval} {σ : ℝ × ℝ × ℝ} {h η : ℝ}
    (hσ₀ : σ₀I.mem S σ.1)
    (hd : dI.mem S (σ.2.2 - σ.1)) (hD : DI.mem S (σ.2.1 - σ.1))
    (hh : hI.mem S h) (hh0 : 0 ≤ h) (hη : ηI.mem S η)
    (hpb : List.Forall₂ (List.Forall₂ (ScaledInterval.mem S)) pbSI
      (omegaPbRows (σ.2.2 - σ.1) (σ.2.1 - σ.1)))
    (hpbp : List.Forall₂ (List.Forall₂ (ScaledInterval.mem S)) pbpSI
      ((omegaPbRows (σ.2.2 - σ.1) (σ.2.1 - σ.1)).tail.map polyDeriv))
    (hpy : List.Forall₂ (List.Forall₂ (ScaledInterval.mem S)) pySI
      (omegaPyRows (σ.2.2 - σ.1) (σ.2.1 - σ.1)))
    (hpyp : List.Forall₂ (List.Forall₂ (ScaledInterval.mem S)) pypSI
      ((omegaPyRows (σ.2.2 - σ.1) (σ.2.1 - σ.1)).map polyDeriv))
    {b₀ b₁ y₀ y₁ : ℤ} (hy₀ : 0 < y₀)
    (hres : dOmegaSqBoxSI? S pbSI pbpSI pySI pypSI σ₀I dI DI hI ηI b₀ b₁ y₀ y₁ =
      some (dOb, dOy)) :
    ∀ b ∈ Set.Icc ((b₀ : ℝ) / S) ((b₁ : ℝ) / S),
      ∀ y ∈ Set.Icc ((y₀ : ℝ) / S) ((y₁ : ℝ) / S),
        (∃ db, HasDerivAt (fun t ↦ omegaWeightSq σ t y h η) db b ∧ dOb.mem S db) ∧
        (∃ dy, HasDerivAt (fun t ↦ omegaWeightSq σ b t h η) dy y ∧ dOy.mem S dy) := by
  intro b hb y hyIcc
  set d := σ.2.2 - σ.1; set D := σ.2.1 - σ.1; set a := σ.1 - b; set atilde := σ.1 - (1 - b)
  set B : ScaledInterval := ⟨b₀, b₁⟩; set Y : ScaledInterval := ⟨y₀, y₁⟩
  set one := ScaledInterval.ofInt S 1; set A := σ₀I.sub B; set At := σ₀I.sub (one.sub B)
  set omEta := one.sub ηI; set etah := ηI.mul S hI; set D2 := DI.sq S
  set Ah : ScaledInterval := ⟨A.lo, (A.add hI).hi⟩
  set Ath : ScaledInterval := ⟨At.lo, (At.add hI).hi⟩
  have h1 : one.mem S 1 := by simpa [one] using ScaledInterval.mem_ofInt hS 1
  have homEta := ScaledInterval.mem_sub h1 hη; have hetah := ScaledInterval.mem_mul hS hη hh
  have hD2 := ScaledInterval.mem_sq hS hD
  have h2D2 : (siScaleInt 2 D2).mem S (2 * D ^ 2) := by simpa using mem_siScaleInt hD2 2
  have hy : 0 < y := lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hy₀) (Nat.cast_pos.mpr hS)) hyIcc.1
  have hA : A.mem S a := ScaledInterval.mem_sub hσ₀ hb; have hY : Y.mem S y := hyIcc
  have hAt : At.mem S atilde := ScaledInterval.mem_sub hσ₀ (ScaledInterval.mem_sub h1 hb)
  have hφ_b : ∀ x : ℝ, HasDerivAt (fun t ↦ phiWeightSq σ t y h η)
      (2 * D ^ 2 * (omegaPbDivQ d D (σ.1 - x) y - η * omegaPbDivQ d D (σ.1 - x + h) y)) x :=
    fun x ↦ by
      refine ((hasDerivAt_phiWeight0Sq_b σ x hy).sub (((hasDerivAt_phiWeight0Sq_b σ (x - h) hy).comp
        x ((hasDerivAt_id' x).sub_const h)).const_mul η)).congr_deriv ?_
      rw [show σ.1 - (x - h) = σ.1 - x + h by ring]; ring
  have hφ_y : ∀ x : ℝ, HasDerivAt (fun t ↦ phiWeightSq σ x t h η)
      (D ^ 2 * (omegaPyDivQ d D (σ.1 - x) y - η * omegaPyDivQ d D (σ.1 - x + h) y)) y :=
    fun x ↦ by
      refine ((hasDerivAt_phiWeight0Sq_y σ x hy).sub
        ((hasDerivAt_phiWeight0Sq_y σ (x - h) hy).const_mul η)).congr_deriv ?_
      rw [show σ.1 - (x - h) = σ.1 - x + h by ring]; ring
  have hΩb : HasDerivAt (fun t ↦ omegaWeightSq σ t y h η)
      (2 * D ^ 2 * ((1 - η) * (omegaPbDivQ d D a y - omegaPbDivQ d D atilde y) +
        η * ((omegaPbDivQ d D a y - omegaPbDivQ d D (a + h) y) -
          (omegaPbDivQ d D atilde y - omegaPbDivQ d D (atilde + h) y)))) b :=
    ((hφ_b b).add ((hφ_b (1 - b)).comp b
      (by simpa using (hasDerivAt_id' b).const_sub 1))).congr_deriv (by ring)
  have hΩy : HasDerivAt (fun t ↦ omegaWeightSq σ b t h η)
      (D ^ 2 * ((1 - η) * (omegaPyDivQ d D a y + omegaPyDivQ d D atilde y) +
        η * ((omegaPyDivQ d D a y - omegaPyDivQ d D (a + h) y) +
          (omegaPyDivQ d D atilde y - omegaPyDivQ d D (atilde + h) y)))) y :=
    ((hφ_y b).add (hφ_y (1 - b))).congr_deriv (by ring)
  change (do
    let noShift := decide ((ηI.lo = 0 ∧ ηI.hi = 0) ∨ (hI.lo = 0 ∧ hI.hi = 0))
    let pb1 ← evalPbDivQSI? S pbSI dI DI A Y; let pb2 ← evalPbDivQSI? S pbSI dI DI At Y
    let db1 := omEta.mul S (pb1.sub pb2)
    let dbRaw ← if noShift then some db1 else do
      let dpb1 ← evalNegDPbDivQSI? S pbSI pbpSI dI DI Ah Y
      let dpb2 ← evalNegDPbDivQSI? S pbSI pbpSI dI DI Ath Y
      some (db1.add (etah.mul S (dpb1.sub dpb2)))
    let py1 ← evalPyDivQSI? S pySI dI DI A Y; let py2 ← evalPyDivQSI? S pySI dI DI At Y
    let dy1 := omEta.mul S (py1.add py2)
    let dyRaw ← if noShift then some dy1 else do
      let dpy1 ← evalNegDPyDivQSI? S pySI pypSI dI DI Ah Y
      let dpy2 ← evalNegDPyDivQSI? S pySI pypSI dI DI Ath Y
      some (dy1.add (etah.mul S (dpy1.add dpy2)))
    some ((siScaleInt 2 D2).mul S dbRaw, D2.mul S dyRaw)) = some (dOb, dOy) at hres
  by_cases hns : (ηI.lo = 0 ∧ ηI.hi = 0) ∨ (hI.lo = 0 ∧ hI.hi = 0)
  · simp only [hns, decide_true, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq, Prod.mk.injEq] at hres
    obtain ⟨pb1, hpb1, pb2, hpb2, _, rfl, py1, hpy1, py2, hpy2, _, rfl, rfl, rfl⟩ := hres
    have hz : η = 0 ∨ h = 0 := hns.imp (eq_zero_of_lo_hi_zero hη) (eq_zero_of_lo_hi_zero hh)
    refine ⟨⟨_, hΩb, ScaledInterval.mem_mul hS h2D2 ?_⟩, ⟨_, hΩy, ScaledInterval.mem_mul hS hD2 ?_⟩⟩
    · rw [show η * ((omegaPbDivQ d D a y - omegaPbDivQ d D (a + h) y) -
          (omegaPbDivQ d D atilde y - omegaPbDivQ d D (atilde + h) y)) = 0 by
        rcases hz with rfl | rfl <;> simp, add_zero]
      exact ScaledInterval.mem_mul hS homEta (ScaledInterval.mem_sub
        (mem_evalPbDivQSI? hS hpb hd hD hA hY hy hpb1)
        (mem_evalPbDivQSI? hS hpb hd hD hAt hY hy hpb2))
    · rw [show η * ((omegaPyDivQ d D a y - omegaPyDivQ d D (a + h) y) +
          (omegaPyDivQ d D atilde y - omegaPyDivQ d D (atilde + h) y)) = 0 by
        rcases hz with rfl | rfl <;> simp, add_zero]
      exact ScaledInterval.mem_mul hS homEta (ScaledInterval.mem_add
        (mem_evalPyDivQSI? hS hpy hd hD hA hY hy hpy1)
        (mem_evalPyDivQSI? hS hpy hd hD hAt hY hy hpy2))
  · simp only [hns, decide_false, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hres
    obtain ⟨pb1, hpb1, pb2, hpb2, dpb1, hdpb1, dpb2, hdpb2, _, rfl,
      py1, hpy1, py2, hpy2, dpy1, hdpy1, dpy2, hdpy2, _, rfl, rfl, rfl⟩ := hres
    refine ⟨⟨_, hΩb, ScaledInterval.mem_mul hS h2D2 ?_⟩, ⟨_, hΩy, ScaledInterval.mem_mul hS hD2 ?_⟩⟩
    · obtain ⟨r₁, hr₁, hmv₁⟩ := exists_mvt_mem_neg_deriv hA hh hh0
        (fun t _ ↦ hasDerivAt_omegaPbDivQ_a d D t hy)
        (fun t ht ↦ by simpa [neg_sub] using mem_evalNegDPbDivQSI? hS hpb hpbp hd hD ht hY hy hdpb1)
      obtain ⟨r₂, hr₂, hmv₂⟩ := exists_mvt_mem_neg_deriv hAt hh hh0
        (fun t _ ↦ hasDerivAt_omegaPbDivQ_a d D t hy)
        (fun t ht ↦ by simpa [neg_sub] using mem_evalNegDPbDivQSI? hS hpb hpbp hd hD ht hY hy hdpb2)
      rw [hmv₁, hmv₂, show η * (h * r₁ - h * r₂) = (η * h) * (r₁ - r₂) by ring]
      exact ScaledInterval.mem_add (ScaledInterval.mem_mul hS homEta (ScaledInterval.mem_sub
          (mem_evalPbDivQSI? hS hpb hd hD hA hY hy hpb1)
          (mem_evalPbDivQSI? hS hpb hd hD hAt hY hy hpb2)))
        (ScaledInterval.mem_mul hS hetah (ScaledInterval.mem_sub hr₁ hr₂))
    · obtain ⟨r₃, hr₃, hmv₃⟩ := exists_mvt_mem_neg_deriv hA hh hh0
        (fun t _ ↦ hasDerivAt_omegaPyDivQ_a d D t hy)
        (fun t ht ↦ by simpa [neg_sub] using mem_evalNegDPyDivQSI? hS hpy hpyp hd hD ht hY hy hdpy1)
      obtain ⟨r₄, hr₄, hmv₄⟩ := exists_mvt_mem_neg_deriv hAt hh hh0
        (fun t _ ↦ hasDerivAt_omegaPyDivQ_a d D t hy)
        (fun t ht ↦ by simpa [neg_sub] using mem_evalNegDPyDivQSI? hS hpy hpyp hd hD ht hY hy hdpy2)
      rw [hmv₃, hmv₄, show η * (h * r₃ + h * r₄) = (η * h) * (r₃ + r₄) by ring]
      exact ScaledInterval.mem_add (ScaledInterval.mem_mul hS homEta (ScaledInterval.mem_add
          (mem_evalPyDivQSI? hS hpy hd hD hA hY hy hpy1)
          (mem_evalPyDivQSI? hS hpy hd hD hAt hY hy hpy2)))
        (ScaledInterval.mem_mul hS hetah (ScaledInterval.mem_add hr₃ hr₄))

/-! ### 6. Adaptive 2D bisection soundness -/

private lemma abs_sub_le_of_deriv_mem {S : ℕ} {f : ℝ → ℝ} {dI : ScaledInterval}
    {a b u v : ℝ} (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b)
    (hd : ∀ t ∈ Set.Icc a b, ∃ df, HasDerivAt f df t ∧ dI.mem S df) :
    ∃ df, dI.mem S df ∧ |f u - f v| = |df| * |u - v| := by
  have hlt : ∀ {x y : ℝ}, x ∈ Set.Icc a b → y ∈ Set.Icc a b → x < y →
      ∃ df, dI.mem S df ∧ |f x - f y| = |df| * |x - y| := fun {x y} hx hy hxy ↦ by
    have hsub : Set.Icc x y ⊆ Set.Icc a b := fun t ht ↦ ⟨le_trans hx.1 ht.1, le_trans ht.2 hy.2⟩
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope f hxy
      (fun t ht ↦ (hd t (hsub ht)).choose_spec.1.continuousAt.continuousWithinAt)
      (fun t ht ↦
        (hd t (hsub ⟨ht.1.le, ht.2.le⟩)).choose_spec.1.differentiableAt.differentiableWithinAt)
    obtain ⟨df, hdt, hdf⟩ := hd ξ (hsub ⟨hξ.1.le, hξ.2.le⟩)
    rw [hdt.deriv, eq_div_iff (sub_ne_zero.mpr hxy.ne')] at hslope
    exact ⟨df, hdf, by rw [show f x - f y = df * (x - y) by linarith, abs_mul]⟩
  rcases lt_trichotomy u v with h | rfl | h
  · exact hlt hu hv h
  · obtain ⟨df, _, hdf⟩ := hd u hu; exact ⟨df, hdf, by simp⟩
  · obtain ⟨df, hdf, heq⟩ := hlt hv hu h
    exact ⟨df, hdf, by rw [abs_sub_comm (f u), abs_sub_comm u, heq]⟩

private def omegaStepPair (S : ℕ) (dI : ScaledInterval) (x₀ x₁ : ℤ) : ℤ × ScaledInterval :=
  if dI.hi ≤ 0 then (x₀, ScaledInterval.ofInt S 0)
  else if 0 ≤ dI.lo then (x₁, ScaledInterval.ofInt S 0)
  else ((x₀ + x₁) / 2,
    dI.abs.mul S (siPoint (Max.max ((x₀ + x₁) / 2 - x₀) (x₁ - (x₀ + x₁) / 2))))

private lemma sub_le_step_hi {S : ℕ} (hS : 0 < S) {f : ℝ → ℝ} {dI : ScaledInterval}
    {x₀ x₁ : ℤ} (hx : x₀ ≤ x₁)
    (hd : ∀ t ∈ Set.Icc ((x₀ : ℝ) / S) ((x₁ : ℝ) / S), ∃ df, HasDerivAt f df t ∧ dI.mem S df)
    {x : ℝ} (hxIcc : x ∈ Set.Icc ((x₀ : ℝ) / S) ((x₁ : ℝ) / S)) :
    x₀ ≤ (omegaStepPair S dI x₀ x₁).1 ∧ (omegaStepPair S dI x₀ x₁).1 ≤ x₁ ∧
      f x - f (((omegaStepPair S dI x₀ x₁).1 : ℝ) / S) ≤
        ((omegaStepPair S dI x₀ x₁).2.hi : ℝ) / S := by
  have hS' : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hx01 : (x₀ : ℝ) / S ≤ (x₁ : ℝ) / S := div_le_div_of_nonneg_right (Int.cast_le.mpr hx) hS'.le
  have hcont : ContinuousOn f (Set.Icc ((x₀ : ℝ) / S) ((x₁ : ℝ) / S)) :=
    fun t ht ↦ (hd t ht).choose_spec.1.continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Set.Icc ((x₀ : ℝ) / S) ((x₁ : ℝ) / S))) :=
    fun t ht ↦ (hd t (interior_subset ht)).choose_spec.1.differentiableAt.differentiableWithinAt
  unfold omegaStepPair; split_ifs with hhi hlo
  · refine ⟨le_rfl, hx, ?_⟩
    have hle := antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcont hdiff (fun t ht ↦ by
      obtain ⟨df, hdt, hdf⟩ := hd t (interior_subset ht); rw [hdt.deriv]
      exact le_trans hdf.2 (div_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hhi) hS'.le))
      ⟨le_rfl, hx01⟩ hxIcc hxIcc.1
    simp only [ScaledInterval.ofInt_hi, zero_mul, Int.cast_zero, zero_div]; linarith
  · refine ⟨hx, le_rfl, ?_⟩
    have hle := monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont hdiff (fun t ht ↦ by
      obtain ⟨df, hdt, hdf⟩ := hd t (interior_subset ht); rw [hdt.deriv]
      exact le_trans (div_nonneg (by exact_mod_cast hlo) hS'.le) hdf.1)
      hxIcc ⟨hx01, le_rfl⟩ hxIcc.2
    simp only [ScaledInterval.ofInt_hi, zero_mul, Int.cast_zero, zero_div]; linarith
  · set xm : ℤ := (x₀ + x₁) / 2; set M : ℤ := Max.max (xm - x₀) (x₁ - xm)
    have hxm0 : x₀ ≤ xm := by omega
    have hxm1 : xm ≤ x₁ := by omega
    refine ⟨hxm0, hxm1, ?_⟩
    have hxmIcc : (xm : ℝ) / S ∈ Set.Icc ((x₀ : ℝ) / S) ((x₁ : ℝ) / S) :=
      ⟨div_le_div_of_nonneg_right (Int.cast_le.mpr hxm0) hS'.le,
       div_le_div_of_nonneg_right (Int.cast_le.mpr hxm1) hS'.le⟩
    have hdiv : ∀ a b : ℤ, a ≤ b → (a : ℝ) / S ≤ (b : ℝ) / S := fun _ _ h ↦
      div_le_div_of_nonneg_right (Int.cast_le.mpr h) hS'.le
    have habs : |x - (xm : ℝ) / S| ≤ (M : ℝ) / S := by
      have h1 : ((x₁ : ℝ) - (xm : ℝ)) / S ≤ (M : ℝ) / S := by
        simpa [Int.cast_sub] using hdiv (x₁ - xm) M (le_max_right _ _)
      have h2 : ((xm : ℝ) - (x₀ : ℝ)) / S ≤ (M : ℝ) / S := by
        simpa [Int.cast_sub] using hdiv (xm - x₀) M (le_max_left _ _)
      exact abs_le.mpr ⟨by linarith [hxIcc.1, sub_div (xm : ℝ) (x₀ : ℝ) (S : ℝ)],
        by linarith [hxIcc.2, sub_div (x₁ : ℝ) (xm : ℝ) (S : ℝ)]⟩
    obtain ⟨df, hdf, hmv⟩ := abs_sub_le_of_deriv_mem hxIcc hxmIcc hd
    have hmul := ScaledInterval.mem_mul hS (ScaledInterval.mem_abs hdf) (mem_siPoint (S := S) M)
    calc f x - f ((xm : ℝ) / S) ≤ |f x - f ((xm : ℝ) / S)| := le_abs_self _
      _ = |df| * |x - (xm : ℝ) / S| := hmv
      _ ≤ |df| * ((M : ℝ) / S) := mul_le_mul_of_nonneg_left habs (abs_nonneg df)
      _ ≤ ((dI.abs.mul S (siPoint M)).hi : ℝ) / S := hmul.2

private lemma checkOmegaAdaptiveAux_sound {S m : ℕ} (hS : 0 < S)
    {pbSI pbpSI pySI pypSI : List (List ScaledInterval)}
    {σ₀I σ₁I σ₂I dI DI hI ηI : ScaledInterval} {σ : ℝ × ℝ × ℝ} {h η : ℝ}
    (hσ₀ : σ₀I.mem S σ.1) (hσ₁ : σ₁I.mem S σ.2.1) (hσ₂ : σ₂I.mem S σ.2.2)
    (hd : dI.mem S (σ.2.2 - σ.1)) (hD : DI.mem S (σ.2.1 - σ.1))
    (hh : hI.mem S h) (hh0 : 0 ≤ h) (hη : ηI.mem S η)
    (hpb : List.Forall₂ (List.Forall₂ (ScaledInterval.mem S)) pbSI
      (omegaPbRows (σ.2.2 - σ.1) (σ.2.1 - σ.1)))
    (hpbp : List.Forall₂ (List.Forall₂ (ScaledInterval.mem S)) pbpSI
      ((omegaPbRows (σ.2.2 - σ.1) (σ.2.1 - σ.1)).tail.map polyDeriv))
    (hpy : List.Forall₂ (List.Forall₂ (ScaledInterval.mem S)) pySI
      (omegaPyRows (σ.2.2 - σ.1) (σ.2.1 - σ.1)))
    (hpyp : List.Forall₂ (List.Forall₂ (ScaledInterval.mem S)) pypSI
      ((omegaPyRows (σ.2.2 - σ.1) (σ.2.1 - σ.1)).map polyDeriv)) :
    ∀ (fuel : ℕ) (b₀ b₁ y₀ y₁ : ℤ), b₀ ≤ b₁ → 0 < y₀ → y₀ ≤ y₁ →
      checkOmegaAdaptiveAux S m pbSI pbpSI pySI pypSI σ₀I σ₁I σ₂I dI DI hI ηI fuel b₀ b₁ y₀ y₁ =
        true →
      ∀ b ∈ Set.Icc ((b₀ : ℝ) / S) ((b₁ : ℝ) / S),
        ∀ y ∈ Set.Icc ((y₀ : ℝ) / S) ((y₁ : ℝ) / S), omegaWeightSq σ b y h η ≤ 0 := by
  intro fuel b₀ b₁ y₀ y₁ hb hy₀ hy hcert b hbIcc y hyIcc
  fun_induction checkOmegaAdaptiveAux S m pbSI pbpSI pySI pypSI σ₀I σ₁I σ₂I dI DI hI ηI
      fuel b₀ b₁ y₀ y₁ generalizing b y with
  | case1 | case2 | case4 => simp at hcert
  | case3 _ b₀ b₁ y₀ y₁ dOb dOy hbox bm ym bRef eb hbRef yRef ey hyRef val hval ub hub =>
    have hS' : (0 : ℝ) < S := Nat.cast_pos.mpr hS
    have hpbS : omegaStepPair S dOb b₀ b₁ = (bRef, eb) := hbRef
    have hpyS : omegaStepPair S dOy y₀ y₁ = (yRef, ey) := hyRef
    have hdBox := mem_dOmegaSqBoxSI? hS hσ₀ hd hD hh hh0 hη hpb hpbp hpy hpyp hy₀ hbox
    obtain ⟨hb0, hb1, hstepB⟩ := sub_le_step_hi hS hb (fun t ht ↦ (hdBox t ht y hyIcc).1) hbIcc
    rw [hpbS] at hb0 hb1 hstepB
    have hbRefIcc : (bRef : ℝ) / S ∈ Set.Icc ((b₀ : ℝ) / S) ((b₁ : ℝ) / S) :=
      ⟨div_le_div_of_nonneg_right (Int.cast_le.mpr hb0) hS'.le,
       div_le_div_of_nonneg_right (Int.cast_le.mpr hb1) hS'.le⟩
    obtain ⟨hyRef0, _, hstepY⟩ :=
      sub_le_step_hi hS hy (fun t ht ↦ (hdBox ((bRef : ℝ) / S) hbRefIcc t ht).2) hyIcc
    rw [hpyS] at hyRef0 hstepY
    have hvalM := mem_omegaWeightSqPointSI hS hσ₀ hσ₁ hσ₂ hh hη (mem_siPoint bRef)
      (mem_siPoint yRef) (div_pos (Int.cast_pos.mpr (lt_of_lt_of_le hy₀ hyRef0)) hS') hval
    have hubR : ((val.add (eb.add ey)).hi : ℝ) / S ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hub) hS'.le
    simp only [ScaledInterval.add_hi, Int.cast_add, add_div] at hubR
    linarith [hvalM.2, hstepB, hstepY]
  | case5 b₀ b₁ y₀ y₁ _ _ _ bm _ _ _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 =>
    rw [Bool.and_eq_true] at hcert
    rcases le_total b ((bm : ℝ) / S) with hbm | hbm
    · exact ih1 (by omega) hy₀ hy hcert.1 b ⟨hbIcc.1, hbm⟩ y hyIcc
    · exact ih2 (by omega) hy₀ hy hcert.2 b ⟨hbm, hbIcc.2⟩ y hyIcc
  | case6 b₀ b₁ y₀ y₁ _ _ _ _ ym _ _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 =>
    rw [Bool.and_eq_true] at hcert
    rcases le_total y ((ym : ℝ) / S) with hym | hym
    · exact ih1 hb hy₀ (by omega) hcert.1 b hbIcc y ⟨hyIcc.1, hym⟩
    · exact ih2 hb (by omega) (by omega) hcert.2 b hbIcc y ⟨hym, hyIcc.2⟩

/-- Real-analysis soundness of the adaptive 2D checker `checkOmegaAdaptive`: if the decidable
certificate returns `true`, then `omegaWeightSq σ b y h η ≤ 0` everywhere on
`[b₀ / S, b₁ / S] × [y₀ / S, y₁ / S]`. -/
theorem omegaWeightSq_nonpos_of_adaptive_cert {S m : ℕ} (hS : 0 < S)
    {σ₀I σ₁I σ₂I hI ηI : ScaledInterval} {σ : ℝ × ℝ × ℝ} {h η : ℝ}
    (hσ₀ : σ₀I.mem S σ.1) (hσ₁ : σ₁I.mem S σ.2.1) (hσ₂ : σ₂I.mem S σ.2.2)
    (hh : hI.mem S h) (hh0 : 0 ≤ h) (hη : ηI.mem S η)
    {fuel : ℕ} {b₀ b₁ y₀ y₁ : ℤ} (hb : b₀ ≤ b₁) (hy₀ : 0 < y₀) (hy : y₀ ≤ y₁)
    (hcert : checkOmegaAdaptive S m σ₀I σ₁I σ₂I hI ηI fuel b₀ b₁ y₀ y₁ = true) :
    ∀ b ∈ Set.Icc ((b₀ : ℝ) / S) ((b₁ : ℝ) / S),
      ∀ y ∈ Set.Icc ((y₀ : ℝ) / S) ((y₁ : ℝ) / S), omegaWeightSq σ b y h η ≤ 0 := by
  have hd := ScaledInterval.mem_sub hσ₂ hσ₀; have hD := ScaledInterval.mem_sub hσ₁ hσ₀
  have hpb := forall₂_omegaPbRowsSI hS hd hD; have hpy := forall₂_omegaPyRowsSI hS hd hD
  have hpbp : List.Forall₂ (List.Forall₂ (ScaledInterval.mem S))
      ((omegaPbRowsSI S (σ₂I.sub σ₀I) (σ₁I.sub σ₀I)).tail.map siPolyDeriv)
      ((omegaPbRows (σ.2.2 - σ.1) (σ.2.1 - σ.1)).tail.map polyDeriv) := by
    cases hpb with | cons _ ht => exact forall₂_list_map ht (fun _ _ hr ↦ forall₂_siPolyDeriv hr)
  exact checkOmegaAdaptiveAux_sound hS hσ₀ hσ₁ hσ₂ hd hD hh hh0 hη hpb hpbp hpy
    (forall₂_list_map hpy (fun _ _ hr ↦ forall₂_siPolyDeriv hr)) fuel b₀ b₁ y₀ y₁ hb hy₀ hy hcert

/-- Real-analysis soundness of `checkOmegaAdaptive` for the original symmetrised weight
`omegaWeight σ β γ h η` on any compact rectangle `[βLo, βHi] × [γLo, γHi]` (with `0 ≤ γLo`)
whose image under `(β, γ) ↦ (β, γ ^ 2)` lies inside `[b₀ / S, b₁ / S] × [y₀ / S, y₁ / S]`. -/
theorem omegaWeight_nonpos_of_adaptive_cert {S m : ℕ} (hS : 0 < S)
    {σ₀I σ₁I σ₂I hI ηI : ScaledInterval} {σ : ℝ × ℝ × ℝ} {h η : ℝ}
    (hσ₀ : σ₀I.mem S σ.1) (hσ₁ : σ₁I.mem S σ.2.1) (hσ₂ : σ₂I.mem S σ.2.2)
    (hh : hI.mem S h) (hh0 : 0 ≤ h) (hη : ηI.mem S η)
    {fuel : ℕ} {b₀ b₁ y₀ y₁ : ℤ} (hb : b₀ ≤ b₁) (hy₀ : 0 < y₀) (hy : y₀ ≤ y₁)
    (hcert : checkOmegaAdaptive S m σ₀I σ₁I σ₂I hI ηI fuel b₀ b₁ y₀ y₁ = true)
    {βLo βHi γLo γHi : ℝ}
    (hβLo : (b₀ : ℝ) / S ≤ βLo) (hβHi : βHi ≤ (b₁ : ℝ) / S)
    (hγLo0 : 0 ≤ γLo) (hγLo : (y₀ : ℝ) / S ≤ γLo ^ 2) (hγHi : γHi ^ 2 ≤ (y₁ : ℝ) / S) :
    ∀ β ∈ Set.Icc βLo βHi, ∀ γ ∈ Set.Icc γLo γHi, omegaWeight σ β γ h η ≤ 0 := fun β hβ γ hγ ↦ by
  rw [← omegaWeightSq_sq_eq]
  exact omegaWeightSq_nonpos_of_adaptive_cert hS hσ₀ hσ₁ hσ₂ hh hh0 hη hb hy₀ hy hcert
    β ⟨le_trans hβLo hβ.1, le_trans hβ.2 hβHi⟩ (γ ^ 2)
    ⟨le_trans hγLo (by nlinarith [hγLo0, hγ.1]), le_trans (by nlinarith [hγLo0, hγ.1, hγ.2]) hγHi⟩

end Papers.arxiv_2610_16010

end
