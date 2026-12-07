module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi Romano, Ole Morten Aamo, "The role of
   distributed friction dynamics on heave-induced motion of offshore drilling systems:
   modelling, analysis, and simulations", arXiv:2610.22189 (v3),
   https://arxiv.org/abs/2610.22189. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Papers.arxiv_2610_22189.Characteristics

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# State Norms and Exponential Characteristic Rescaling

This module formalizes the canonical `ℓ^1` fibre norms, the spatial `C^0([0, 1]; ℓ^1)` state norm,
unified `Fin 8` characteristic coordinates, and the exponential spatial rescaling of Section
3.2.1 and Appendix A.1 of `arXiv:2610.22189v3` under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_22189.l1NormX`, `l1NormW`, `l1NormState`, `c0NormState`, `l1NormX_eq_sum`,
  `l1NormW_eq_sum`: canonical `ℓ^1` fibre norms and `C^0([0, 1]; ℓ^1)` spatial supremum norm.
* `Papers.arxiv_2610_22189.charM`, `hitM`, `IsGeneralisedSolutionOn.pde_coord_eq`,
  `isGeneralisedSolutionOn_of_coord`: unified `Fin 8` backward characteristics and Duhamel
  formulation.
* `Papers.arxiv_2610_22189.expRescale`, `expUnscale`, `expUnscale_expRescale`,
  `expRescale_expUnscale`, `expRescale_c0Norm_bounds`: exponential characteristic rescaling and
  `C^0` norm equivalence.
* `Papers.arxiv_2610_22189.rescaledF`, `rescaledG`, `rescaledH`,
  `zerothOrderCompatible_rescaled_iff`, `isGeneralisedSolutionOn_rescaled`,
  `isGeneralisedSolutionOn_of_rescaled`: equivalence between original and exponentially rescaled
  generalised solutions.

## Source correspondence

* `manuscript.tex` (`arXiv:2610.22189v3`), Section 3.2.1
  (, lines 570–597) and Appendix A.1 (, lines 1285–1370).

## Formalization Notes

See `Papers/arxiv_2610_22189/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2610_22189

open Set Real MeasureTheory

/-! ### 1. Canonical `ℓ^1` fibre norms and `C^0([0, 1]; ℓ^1)` state norm -/

/-- Canonical `ℓ^1(ℝ^{n_X})` norm on the distributed FrBD internal state `X`. -/
@[expose] def l1NormX {n₁ n₂ : ℕ} (X : FrBDIdx n₁ n₂ → ℝ) : ℝ := ‖WithLp.toLp 1 X‖

/-- Canonical `ℓ^1(ℝ^8)` norm on the Riemann characteristic state `w`. -/
@[expose] def l1NormW (w : Fin 8 → ℝ) : ℝ := ‖WithLp.toLp 1 w‖

/-- Combined `ℓ^1(ℝ^{n_X + 8})` norm on `(X, w)`. -/
@[expose] def l1NormState {n₁ n₂ : ℕ} (X : FrBDIdx n₁ n₂ → ℝ) (w : Fin 8 → ℝ) : ℝ :=
  l1NormX X + l1NormW w

/-- Spatial `C^0([0, 1]; ℓ^1(ℝ^{n_X + 8}))` supremum norm of `(X, w)`. -/
@[expose] def c0NormState {n₁ n₂ : ℕ} (X : ℝ → FrBDIdx n₁ n₂ → ℝ) (w : ℝ → Fin 8 → ℝ) : ℝ :=
  sSup ((fun z ↦ l1NormState (X z) (w z)) '' Icc (0 : ℝ) 1)

/-- `l1NormX X` equals the coordinate sum `∑ k, |X k|`. -/
theorem l1NormX_eq_sum {n₁ n₂ : ℕ} (X : FrBDIdx n₁ n₂ → ℝ) :
    l1NormX X = ∑ k : FrBDIdx n₁ n₂, |X k| := by
  simp [l1NormX, PiLp.norm_eq_of_L1]

/-- `l1NormW w` equals the coordinate sum `∑ m, |w m|`. -/
theorem l1NormW_eq_sum (w : Fin 8 → ℝ) : l1NormW w = ∑ m : Fin 8, |w m| := by
  simp [l1NormW, PiLp.norm_eq_of_L1]

/-- Explicit additive expansion of `l1NormState X w`. -/
theorem l1NormState_def {n₁ n₂ : ℕ} (X : FrBDIdx n₁ n₂ → ℝ) (w : Fin 8 → ℝ) :
    l1NormState X w = l1NormX X + l1NormW w := rfl

private lemma wPos_eq (w : Fin 8 → ℝ) (i : Fin 4) : wPos w i = w ⟨i.1, by omega⟩ := rfl
private lemma wNeg_eq (w : Fin 8 → ℝ) (i : Fin 4) : wNeg w i = w ⟨i.1 + 4, by omega⟩ := rfl
private lemma charPos_eq (lam : Fin 4 → ℝ) (i : Fin 4) (z t s : ℝ) :
    charPos lam i z t s = z - lam i * (t - s) := rfl
private lemma charNeg_eq (lam : Fin 4 → ℝ) (i : Fin 4) (z t s : ℝ) :
    charNeg lam i z t s = z + lam i * (t - s) := rfl
private lemma hitPos_eq (lam : Fin 4 → ℝ) (i : Fin 4) (z t : ℝ) :
    hitPos lam i z t = t - z / lam i := rfl
private lemma hitNeg_eq (lam : Fin 4 → ℝ) (i : Fin 4) (z t : ℝ) :
    hitNeg lam i z t = t - (1 - z) / lam i := rfl

/-- Nonnegativity of `l1NormX X`. -/
theorem l1X_nn {n₁ n₂ : ℕ} (X : FrBDIdx n₁ n₂ → ℝ) : 0 ≤ l1NormX X := norm_nonneg _

/-- Nonnegativity of `l1NormW w`. -/
theorem l1W_nn (w : Fin 8 → ℝ) : 0 ≤ l1NormW w := norm_nonneg _

/-- Nonnegativity of `l1NormState X w`. -/
theorem l1S_nn {n₁ n₂ : ℕ} (X : FrBDIdx n₁ n₂ → ℝ) (w : Fin 8 → ℝ) :
    0 ≤ l1NormState X w := add_nonneg (l1X_nn X) (l1W_nn w)

/-- `l1NormX X` is bounded above by `l1NormState X w`. -/
theorem l1X_le_S {n₁ n₂ : ℕ} (X : FrBDIdx n₁ n₂ → ℝ) (w : Fin 8 → ℝ) :
    l1NormX X ≤ l1NormState X w := le_add_of_nonneg_right (l1W_nn w)

/-- `l1NormW w` is bounded above by `l1NormState X w`. -/
theorem l1W_le_S {n₁ n₂ : ℕ} (X : FrBDIdx n₁ n₂ → ℝ) (w : Fin 8 → ℝ) :
    l1NormW w ≤ l1NormState X w := le_add_of_nonneg_left (l1X_nn X)

/-- Continuity of `l1NormX` with respect to the product topology. -/
theorem cont_l1X {n₁ n₂ : ℕ} : Continuous (@l1NormX n₁ n₂) :=
  continuous_norm.comp (PiLp.continuous_toLp 1 _)

/-- Continuity of `l1NormW` with respect to the product topology. -/
theorem cont_l1W : Continuous l1NormW := continuous_norm.comp (PiLp.continuous_toLp 1 _)

/-- Each coordinate `|X k|` is bounded by `l1NormX X`. -/
theorem abs_le_l1X {n₁ n₂ : ℕ} (X : FrBDIdx n₁ n₂ → ℝ) (k : FrBDIdx n₁ n₂) :
    |X k| ≤ l1NormX X := by
  rw [l1NormX_eq_sum]; exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (X j)) (Finset.mem_univ k)

/-- Each coordinate `|w m|` is bounded by `l1NormW w`. -/
theorem abs_le_l1W (w : Fin 8 → ℝ) (m : Fin 8) : |w m| ≤ l1NormW w := by
  rw [l1NormW_eq_sum]; exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (w j)) (Finset.mem_univ m)

private lemma l1NormW_eq_pos_add_neg (w : Fin 8 → ℝ) :
    l1NormW w = (∑ i : Fin 4, |wPos w i|) + ∑ i : Fin 4, |wNeg w i| := by
  rw [l1NormW_eq_sum, Fin.sum_univ_eight, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [wPos_eq, wNeg_eq]; simp; ring

/-- Decomposition of `l1NormX X` across the force component and the two Kelvin-Voigt branches. -/
theorem l1NormX_sum_split {n₁ n₂ : ℕ} (X : FrBDIdx n₁ n₂ → ℝ) :
    l1NormX X = |X (.inl ())| + (∑ i : Fin n₁, |X (.inr (.inl i))|) +
      ∑ j : Fin n₂, |X (.inr (.inr j))| := by
  rw [l1NormX_eq_sum, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sum_type]; ring

/-- Componentwise bound `|w m| ≤ C` implies `l1NormW w ≤ 8 * C`. -/
theorem l1NormW_le_eight_mul {w : Fin 8 → ℝ} {C : ℝ} (h : ∀ m : Fin 8, |w m| ≤ C) :
    l1NormW w ≤ 8 * C := by
  rw [l1NormW_eq_sum]; simpa using Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) ↦ h m

/-- Pointwise `ℓ^1` state norm on `[0, 1]` is bounded by `c0NormState X w`. -/
theorem l1State_le_c0 {n₁ n₂ : ℕ} {X : ℝ → FrBDIdx n₁ n₂ → ℝ} {w : ℝ → Fin 8 → ℝ}
    (hX : ContinuousOn X (Icc 0 1)) (hw : ContinuousOn w (Icc 0 1))
    {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) : l1NormState (X z) (w z) ≤ c0NormState X w :=
  le_csSup (isCompact_Icc.image_of_continuousOn
    ((cont_l1X.comp_continuousOn hX).add (cont_l1W.comp_continuousOn hw))).bddAbove
    (mem_image_of_mem _ hz)

/-- Nonnegativity of `c0NormState X w` for continuous profiles on `[0, 1]`. -/
theorem c0_nonneg {n₁ n₂ : ℕ} {X : ℝ → FrBDIdx n₁ n₂ → ℝ} {w : ℝ → Fin 8 → ℝ}
    (hX : ContinuousOn X (Icc 0 1)) (hw : ContinuousOn w (Icc 0 1)) : 0 ≤ c0NormState X w :=
  (l1S_nn _ _).trans (l1State_le_c0 hX hw ⟨le_rfl, zero_le_one⟩)

/-- Pointwise characterization of upper bounds on `c0NormState X w`. -/
theorem c0_le_iff {n₁ n₂ : ℕ} {X : ℝ → FrBDIdx n₁ n₂ → ℝ} {w : ℝ → Fin 8 → ℝ}
    (hX : ContinuousOn X (Icc 0 1)) (hw : ContinuousOn w (Icc 0 1)) {C : ℝ} :
    c0NormState X w ≤ C ↔ ∀ z ∈ Icc (0 : ℝ) 1, l1NormState (X z) (w z) ≤ C :=
  ⟨fun h _ hz ↦ (l1State_le_c0 hX hw hz).trans h, fun h ↦
    csSup_le (Nonempty.image _ ⟨0, le_rfl, zero_le_one⟩) (forall_mem_image.mpr h)⟩

/-- Triangle inequality for `l1NormX`. -/
theorem l1X_add_le {n₁ n₂ : ℕ} (a b : FrBDIdx n₁ n₂ → ℝ) :
    l1NormX (a + b) ≤ l1NormX a + l1NormX b := by
  simpa [l1NormX, WithLp.toLp_add] using norm_add_le (WithLp.toLp 1 a) (WithLp.toLp 1 b)

/-- Triangle inequality for `l1NormW`. -/
theorem l1W_add_le (a b : Fin 8 → ℝ) : l1NormW (a + b) ≤ l1NormW a + l1NormW b := by
  simpa [l1NormW, WithLp.toLp_add] using norm_add_le (WithLp.toLp 1 a) (WithLp.toLp 1 b)

/-- Bochner-type triangle inequality for `l1NormX` of a coordinatewise interval integral. -/
theorem l1X_int_le {n₁ n₂ : ℕ} {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → FrBDIdx n₁ n₂ → ℝ} (hf : ∀ k, ContinuousOn (fun s ↦ f s k) (Icc a b)) :
    l1NormX (fun k ↦ ∫ s in a..b, f s k) ≤ ∫ s in a..b, l1NormX (f s) := by
  rw [l1NormX_eq_sum]
  calc ∑ k, |∫ s in a..b, f s k| ≤ ∑ k, ∫ s in a..b, |f s k| :=
        Finset.sum_le_sum fun k _ ↦ intervalIntegral.abs_integral_le_integral_abs hab
    _ = ∫ s in a..b, l1NormX (f s) := by
        rw [← intervalIntegral.integral_finsetSum (f := fun k s ↦ |f s k|) fun k _ ↦
          ((continuous_abs.comp_continuousOn (hf k)).mono
            (by rw [uIcc_of_le hab])).intervalIntegrable]
        simp_rw [l1NormX_eq_sum]

private lemma int_congr_Icc {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (h : ∀ s ∈ Icc a b, f s = g s) : (∫ s in a..b, f s) = ∫ s in a..b, g s :=
  intervalIntegral.integral_congr (by rw [uIcc_of_le hab]; exact h)

private def clampIcc (a b r : ℝ) : ℝ := max a (min b r)
private lemma cont_clampIcc (a b : ℝ) : Continuous (clampIcc a b) :=
  continuous_const.max (continuous_const.min continuous_id)
private lemma clampIcc_mem {a b : ℝ} (hab : a ≤ b) (r : ℝ) : clampIcc a b r ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
private lemma clampIcc_eq {a b r : ℝ} (hr : r ∈ Icc a b) : clampIcc a b r = r := by
  simp only [clampIcc, min_eq_right hr.2, max_eq_right hr.1]
private lemma cont_comp_clamp {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) : Continuous (fun r ↦ g (clampIcc a b r)) :=
  hg.comp_continuous (cont_clampIcc a b) (clampIcc_mem hab)
private lemma int_clamp_eq {a b c d : ℝ} {g : ℝ → ℝ} (hca : c ≤ a) (hab : a ≤ b) (hbd : b ≤ d) :
    (∫ r in a..b, g (clampIcc c d r)) = ∫ r in a..b, g r :=
  int_congr_Icc hab fun _ hr ↦ congrArg g (clampIcc_eq ⟨hca.trans hr.1, hr.2.trans hbd⟩)

/-! ### 2. Unified `Fin 8` characteristics and exponential rescaling -/

/-- Unified `Fin 8` backward characteristic curve combining `charPos` (`m < 4`) and `charNeg`
(`m ≥ 4`). -/
@[expose] def charM (lam : Fin 4 → ℝ) (m : Fin 8) (z t s : ℝ) : ℝ :=
  if hm : m.1 < 4 then charPos lam ⟨m.1, hm⟩ z t s else charNeg lam ⟨m.1 - 4, by omega⟩ z t s

/-- Unified `Fin 8` boundary hitting time combining `hitPos` (`m < 4`) and `hitNeg` (`m ≥ 4`). -/
@[expose] def hitM (lam : Fin 4 → ℝ) (m : Fin 8) (z t : ℝ) : ℝ :=
  if hm : m.1 < 4 then hitPos lam ⟨m.1, hm⟩ z t else hitNeg lam ⟨m.1 - 4, by omega⟩ z t

private def lamM (lam : Fin 4 → ℝ) (m : Fin 8) : ℝ :=
  if hm : m.1 < 4 then lam ⟨m.1, hm⟩ else lam ⟨m.1 - 4, by omega⟩
private def expArg (m : Fin 8) (z : ℝ) : ℝ := if m.1 < 4 then z else 1 - z

private lemma lamM_pos {lam : Fin 4 → ℝ} (hlam : ∀ i, 0 < lam i) (m : Fin 8) :
    0 < lamM lam m := by
  unfold lamM; split_ifs <;> exact hlam _
private lemma expArg_mem (m : Fin 8) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    expArg m z ∈ Icc (0 : ℝ) 1 := by
  unfold expArg; split_ifs
  · exact hz
  · exact ⟨sub_nonneg.mpr hz.2, by linarith [hz.1]⟩
private lemma expArg_charM (lam : Fin 4 → ℝ) (m : Fin 8) (z t s : ℝ) :
    expArg m (charM lam m z t s) = (expArg m z - lamM lam m * t) + lamM lam m * s := by
  simp only [expArg, charM, lamM]; split_ifs <;> (simp only [charPos_eq, charNeg_eq]; ring)

/-- Evaluating `charM lam m z t` at `s = t` returns `z`. -/
@[simp]
theorem charM_self (lam : Fin 4 → ℝ) (m : Fin 8) (z t : ℝ) : charM lam m z t t = z := by
  simp only [charM]; split_ifs <;> simp [charPos_self, charNeg_self]

private lemma expArg_charM_hitM {lam : Fin 4 → ℝ} (hlam : ∀ i, 0 < lam i) (m : Fin 8) (z t : ℝ) :
    expArg m (charM lam m z t (hitM lam m z t)) = 0 := by
  simp only [expArg, charM, hitM]; split_ifs
  · rw [charPos_hitPos (hlam _).ne']
  · rw [charNeg_hitNeg (hlam _).ne', sub_self]

/-- Boundary hitting time `hitM lam m z t` never exceeds `t` for `z ∈ [0, 1]`. -/
theorem hitM_le {lam : Fin 4 → ℝ} (hlam : ∀ i, 0 < lam i) (m : Fin 8)
    {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (t : ℝ) : hitM lam m z t ≤ t := by
  simp only [hitM]; split_ifs with hm
  · rw [hitPos_eq]; linarith [div_nonneg hz.1 (hlam ⟨m.1, hm⟩).le]
  · rw [hitNeg_eq]; linarith [div_nonneg (sub_nonneg.mpr hz.2) (hlam ⟨m.1 - 4, by omega⟩).le]

/-- Domain invariance of `charM` on `[0, t]` when `hitM lam m z t ≤ 0`. -/
theorem charM_mem_le {lam : Fin 4 → ℝ} (hlam : ∀ i, 0 < lam i) (m : Fin 8)
    {z t s : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) t) (hτ : hitM lam m z t ≤ 0) :
    charM lam m z t s ∈ Icc (0 : ℝ) 1 := by
  simp only [charM, hitM] at hτ ⊢; split_ifs with hm
  · simp only [hm, ↓reduceDIte] at hτ; exact charPos_mem_Icc_of_hitPos_nonpos (hlam _) hz hs hτ
  · simp only [hm, ↓reduceDIte] at hτ; exact charNeg_mem_Icc_of_hitNeg_nonpos (hlam _) hz hs hτ

/-- Domain invariance of `charM` on `[hitM lam m z t, t]`. -/
theorem charM_mem_ge {lam : Fin 4 → ℝ} (hlam : ∀ i, 0 < lam i) (m : Fin 8)
    {z t s : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (hitM lam m z t) t) :
    charM lam m z t s ∈ Icc (0 : ℝ) 1 := by
  simp only [charM, hitM] at hs ⊢; split_ifs with hm
  · simp only [hm, ↓reduceDIte] at hs; exact charPos_mem_Icc_of_hitPos_nonneg (hlam _) hz hs
  · simp only [hm, ↓reduceDIte] at hs; exact charNeg_mem_Icc_of_hitNeg_nonneg (hlam _) hz hs

/-- Semigroup flow property along `charM`. -/
theorem charM_comp (lam : Fin 4 → ℝ) (m : Fin 8) (z t s r : ℝ) :
    charM lam m (charM lam m z t s) s r = charM lam m z t r := by
  simp only [charM]; split_ifs <;> (simp only [charPos_eq, charNeg_eq]; ring)

/-- Invariance of `hitM` along `charM`. -/
theorem hitM_comp {lam : Fin 4 → ℝ} (hlam : ∀ i, 0 < lam i) (m : Fin 8) (z t s : ℝ) :
    hitM lam m (charM lam m z t s) s = hitM lam m z t := by
  simp only [charM, hitM]; split_ifs <;>
    (simp only [charPos_eq, charNeg_eq, hitPos_eq, hitNeg_eq]; field_simp [(hlam _).ne']; ring)

/-- Time-shift covariance of `charM`. -/
theorem charM_shift (lam : Fin 4 → ℝ) (m : Fin 8) (z t T₁ s : ℝ) :
    charM lam m z (t - T₁) s = charM lam m z t (s + T₁) := by
  simp only [charM]; split_ifs <;> (simp only [charPos_eq, charNeg_eq]; ring)

/-- Time-shift covariance of `hitM`. -/
theorem hitM_shift (lam : Fin 4 → ℝ) (m : Fin 8) (z t T₁ : ℝ) :
    hitM lam m z (t - T₁) = hitM lam m z t - T₁ := by
  simp only [hitM]; split_ifs <;> (simp only [hitPos_eq, hitNeg_eq]; ring)

/-- Joint continuity of `charM lam m`. -/
theorem cont_charM (lam : Fin 4 → ℝ) (m : Fin 8) :
    Continuous (fun q : (ℝ × ℝ) × ℝ ↦ charM lam m q.1.1 q.1.2 q.2) := by
  simp only [charM]; split_ifs <;> (simp only [charPos_eq, charNeg_eq]; fun_prop)

/-- Joint continuity of `hitM lam m`. -/
theorem cont_hitM (lam : Fin 4 → ℝ) (m : Fin 8) :
    Continuous (fun p : ℝ × ℝ ↦ hitM lam m p.1 p.2) := by
  simp only [hitM]; split_ifs <;> (simp only [hitPos_eq, hitNeg_eq]; fun_prop)

/-- At the critical interface `hitM lam m z t = 0`, the backward characteristic at `s = 0` lands
at `0` (`m < 4`) or `1` (`m ≥ 4`). -/
theorem charM_of_hitM_eq_zero {lam : Fin 4 → ℝ} (hlam : ∀ i, 0 < lam i) (m : Fin 8)
    {z t : ℝ} (hzero : hitM lam m z t = 0) :
    charM lam m z t 0 = if m.1 < 4 then 0 else 1 := by
  conv_lhs => rw [← hzero]
  simp only [charM, hitM]; split_ifs with hm
  · exact charPos_hitPos (hlam ⟨m.1, hm⟩).ne' z t
  · exact charNeg_hitNeg (hlam ⟨m.1 - 4, by omega⟩).ne' z t

/-- Unified `Fin 8` Duhamel coordinate equation for `IsGeneralisedSolutionOn`. -/
theorem IsGeneralisedSolutionOn.pde_coord_eq {n₁ n₂ nU : ℕ} {lam : Fin 4 → ℝ}
    {F : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (FrBDIdx n₁ n₂ → ℝ)}
    {Gsrc : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (Fin 8 → ℝ)}
    {H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ)}
    {U : ℝ → Fin nU → ℝ} {X₀ : ℝ → FrBDIdx n₁ n₂ → ℝ} {w₀ : ℝ → Fin 8 → ℝ}
    {X : ℝ → ℝ → FrBDIdx n₁ n₂ → ℝ} {w : ℝ → ℝ → Fin 8 → ℝ} {T : ℝ}
    (hsol : IsGeneralisedSolutionOn lam F Gsrc H U X₀ w₀ X w T)
    {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (m : Fin 8) :
    w z t m =
      if hitM lam m z t ≤ 0 then
        w₀ (charM lam m z t 0) m +
          ∫ s in (0 : ℝ)..t, Gsrc (X (charM lam m z t s) s) (w (charM lam m z t s) s)
            (charM lam m z t s) m
      else
        H (wPos (w 1 (hitM lam m z t))) (wNeg (w 0 (hitM lam m z t))) (U (hitM lam m z t)) m +
          ∫ s in hitM lam m z t..t, Gsrc (X (charM lam m z t s) s) (w (charM lam m z t s) s)
            (charM lam m z t s) m := by
  by_cases hm : m.1 < 4
  · have hidx : (⟨m.1, by omega⟩ : Fin 8) = m := by ext; rfl
    simpa only [wPos_eq, hidx, hitM, charM, hm, ↓reduceDIte] using
      hsol.pde_pos_eq z hz t ht ⟨m.1, hm⟩
  · have hidx : (⟨m.1 - 4 + 4, by omega⟩ : Fin 8) = m := by ext; simp; omega
    simpa only [wNeg_eq, hidx, hitM, charM, hm, ↓reduceDIte] using
      hsol.pde_neg_eq z hz t ht ⟨m.1 - 4, by omega⟩

/-- Constructor for `IsGeneralisedSolutionOn` from the unified `Fin 8` Duhamel coordinate
equation. -/
theorem isGeneralisedSolutionOn_of_coord {n₁ n₂ nU : ℕ} {lam : Fin 4 → ℝ}
    {F : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (FrBDIdx n₁ n₂ → ℝ)}
    {Gsrc : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (Fin 8 → ℝ)}
    {H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ)}
    {U : ℝ → Fin nU → ℝ} {X₀ : ℝ → FrBDIdx n₁ n₂ → ℝ} {w₀ : ℝ → Fin 8 → ℝ}
    {X : ℝ → ℝ → FrBDIdx n₁ n₂ → ℝ} {w : ℝ → ℝ → Fin 8 → ℝ} {T : ℝ}
    (hX : ∀ k, ContinuousOn (fun p : ℝ × ℝ ↦ X p.1 p.2 k) (Icc 0 1 ×ˢ Icc 0 T))
    (hw : ∀ m, ContinuousOn (fun p : ℝ × ℝ ↦ w p.1 p.2 m) (Icc 0 1 ×ˢ Icc 0 T))
    (hode : ∀ z ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, ∀ k,
      X z t k = X₀ z k + ∫ s in (0 : ℝ)..t, F (X z s) (w z s) z k)
    (hpde : ∀ z ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, ∀ m : Fin 8,
      w z t m =
        if hitM lam m z t ≤ 0 then
          w₀ (charM lam m z t 0) m +
            ∫ s in (0 : ℝ)..t, Gsrc (X (charM lam m z t s) s) (w (charM lam m z t s) s)
              (charM lam m z t s) m
        else
          H (wPos (w 1 (hitM lam m z t))) (wNeg (w 0 (hitM lam m z t))) (U (hitM lam m z t)) m +
            ∫ s in hitM lam m z t..t, Gsrc (X (charM lam m z t s) s) (w (charM lam m z t s) s)
              (charM lam m z t s) m) :
    IsGeneralisedSolutionOn lam F Gsrc H U X₀ w₀ X w T where
  cont_X := hX; cont_w := hw; ode_eq := hode
  pde_pos_eq z hz t ht i := by
    simpa only [wPos_eq, hitM, charM, i.2, ↓reduceDIte] using hpde z hz t ht ⟨i.1, by omega⟩
  pde_neg_eq z hz t ht i := by
    have hnlt : ¬(i.1 + 4 < 4) := by omega
    have hidx : (⟨i.1 + 4 - 4, by omega⟩ : Fin 4) = i := by ext; simp
    simpa only [wNeg_eq, hitM, charM, hnlt, ↓reduceDIte, hidx] using
      hpde z hz t ht ⟨i.1 + 4, by omega⟩

/-- Continuity of a PDE source term along a continuous curve inside `[0, 1] × [0, T]`. -/
theorem cont_along {n₁ n₂ : ℕ}
    {G : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (Fin 8 → ℝ)}
    (hG : ContinuousOn (fun q : (FrBDIdx n₁ n₂ → ℝ) × (Fin 8 → ℝ) × ℝ ↦ G q.1 q.2.1 q.2.2)
      (univ ×ˢ univ ×ˢ Icc (0 : ℝ) 1))
    {X : ℝ → ℝ → FrBDIdx n₁ n₂ → ℝ} {w : ℝ → ℝ → Fin 8 → ℝ} {T : ℝ}
    (hX : ∀ k, ContinuousOn (fun p : ℝ × ℝ ↦ X p.1 p.2 k) (Icc 0 1 ×ˢ Icc 0 T))
    (hw : ∀ m, ContinuousOn (fun p : ℝ × ℝ ↦ w p.1 p.2 m) (Icc 0 1 ×ˢ Icc 0 T))
    {ch : ℝ → ℝ} (hch : Continuous ch) {a b : ℝ}
    (hmem : ∀ s ∈ Icc a b, (ch s, s) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) T) (m : Fin 8) :
    ContinuousOn (fun s ↦ G (X (ch s) s) (w (ch s) s) (ch s) m) (Icc a b) :=
  ((continuous_apply m).comp_continuousOn hG).comp
    (((continuousOn_pi.mpr hX).comp (hch.prodMk continuous_id).continuousOn hmem).prodMk
      (((continuousOn_pi.mpr hw).comp (hch.prodMk continuous_id).continuousOn hmem).prodMk
        hch.continuousOn))
    fun s hs ↦ ⟨trivial, trivial, (hmem s hs).1⟩

/-- Exponentially rescaled Riemann vector `w̃(z)` with `w̃^+ = e^{γ z} w^+` and
`w̃^- = e^{γ (1 - z)} w^-`. -/
@[expose] def expRescale (γ z : ℝ) (w : Fin 8 → ℝ) : Fin 8 → ℝ := fun m ↦
  Real.exp (γ * if m.1 < 4 then z else 1 - z) * w m

private lemma expRescale_apply (γ z : ℝ) (w : Fin 8 → ℝ) (m : Fin 8) :
    expRescale γ z w m = Real.exp (γ * expArg m z) * w m := rfl

/-- Inverse exponential rescaling `\mathcal{E}_γ(z) w̃ = [e^{-γ z} w̃^+; e^{-γ (1 - z)} w̃^-]`. -/
@[expose] def expUnscale (γ z : ℝ) (wTilde : Fin 8 → ℝ) : Fin 8 → ℝ := expRescale (-γ) z wTilde

/-- Left-inverse identity `\mathcal{E}_γ(z) (expRescale γ z w) = w`. -/
@[simp]
theorem expUnscale_expRescale (γ z : ℝ) (w : Fin 8 → ℝ) :
    expUnscale γ z (expRescale γ z w) = w := by
  ext m; simp only [expUnscale, expRescale, ← mul_assoc, ← Real.exp_add]; ring_nf; simp

/-- Right-inverse identity `expRescale γ z (\mathcal{E}_γ(z) w̃) = w̃`. -/
@[simp]
theorem expRescale_expUnscale (γ z : ℝ) (wTilde : Fin 8 → ℝ) :
    expRescale γ z (expUnscale γ z wTilde) = wTilde := by
  simpa [expUnscale] using expUnscale_expRescale (-γ) z wTilde

/-- Two-sided fibrewise `ℓ^1` norm equivalence under `expRescale γ z` for `γ ≥ 0` and
`z ∈ [0, 1]`. -/
theorem l1W_expRescale {γ z : ℝ} (hγ : 0 ≤ γ) (hz : z ∈ Icc (0 : ℝ) 1) (w : Fin 8 → ℝ) :
    l1NormW w ≤ l1NormW (expRescale γ z w) ∧
      l1NormW (expRescale γ z w) ≤ Real.exp γ * l1NormW w := by
  rw [l1NormW_eq_sum, l1NormW_eq_sum, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun m _ ↦ ?_, Finset.sum_le_sum fun m _ ↦ ?_⟩
  · rw [expRescale_apply, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact le_mul_of_one_le_left (abs_nonneg _)
      (Real.one_le_exp (mul_nonneg hγ (expArg_mem m hz).1))
  · rw [expRescale_apply, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by nlinarith [(expArg_mem m hz).2])) (abs_nonneg _)

/-- Spatial continuity of `z ↦ expRescale γ z (w z)` on `[0, 1]`. -/
theorem contOn_expRescale (γ : ℝ) {w : ℝ → Fin 8 → ℝ}
    (hw : ContinuousOn w (Icc 0 1)) : ContinuousOn (fun z ↦ expRescale γ z (w z)) (Icc 0 1) := by
  rw [continuousOn_pi]; intro m; simp only [expRescale]; split_ifs
  · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      ((continuous_apply m).comp_continuousOn hw)
  · exact (Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.sub continuous_id))).continuousOn.mul
      ((continuous_apply m).comp_continuousOn hw)

/-- Spatial `C^0([0, 1]; ℓ^1)` norm equivalence under `expRescale γ` for `γ ≥ 0`. -/
theorem expRescale_c0Norm_bounds {n₁ n₂ : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    {X : ℝ → FrBDIdx n₁ n₂ → ℝ} {w : ℝ → Fin 8 → ℝ}
    (hX : ContinuousOn X (Icc 0 1)) (hw : ContinuousOn w (Icc 0 1)) :
    c0NormState X w ≤ c0NormState X (fun z ↦ expRescale γ z (w z)) ∧
      c0NormState X (fun z ↦ expRescale γ z (w z)) ≤ Real.exp γ * c0NormState X w := by
  have hwt := contOn_expRescale γ hw
  refine ⟨(c0_le_iff hX hw).mpr fun z hz ↦ ?_, (c0_le_iff hX hwt).mpr fun z hz ↦ ?_⟩
  · have := l1State_le_c0 hX hwt hz; unfold l1NormState at this ⊢
    linarith [(l1W_expRescale hγ hz (w z)).1]
  · have := l1State_le_c0 hX hw hz; unfold l1NormState at this ⊢
    nlinarith [(l1W_expRescale hγ hz (w z)).2, Real.one_le_exp hγ, l1X_nn (X z)]

/-- Exponentially rescaled FrBD ODE source `F̃(X, w̃, z) = F(X, \mathcal{E}_γ(z) w̃, z)`. -/
@[expose] def rescaledF {n₁ n₂ : ℕ} (γ : ℝ)
    (F : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (FrBDIdx n₁ n₂ → ℝ))
    (X : FrBDIdx n₁ n₂ → ℝ) (wT : Fin 8 → ℝ) (z : ℝ) : FrBDIdx n₁ n₂ → ℝ :=
  F X (expUnscale γ z wT) z

/-- Exponentially rescaled PDE characteristic source `G̃(X, w̃, z)` with transport damping
`γ λ_m w̃_m`. -/
@[expose] def rescaledG {n₁ n₂ : ℕ} (lam : Fin 4 → ℝ) (γ : ℝ)
    (Gsrc : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (Fin 8 → ℝ))
    (X : FrBDIdx n₁ n₂ → ℝ) (wT : Fin 8 → ℝ) (z : ℝ) : Fin 8 → ℝ := fun m ↦
  γ * (if hm : m.1 < 4 then lam ⟨m.1, hm⟩ else lam ⟨m.1 - 4, by omega⟩) * wT m +
    Real.exp (γ * if m.1 < 4 then z else 1 - z) * Gsrc X (expUnscale γ z wT) z m

private lemma rescaledG_apply {n₁ n₂ : ℕ} (lam : Fin 4 → ℝ) (γ : ℝ)
    (Gsrc : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (Fin 8 → ℝ))
    (X : FrBDIdx n₁ n₂ → ℝ) (wT : Fin 8 → ℝ) (z : ℝ) (m : Fin 8) :
    rescaledG lam γ Gsrc X wT z m =
      γ * lamM lam m * wT m + Real.exp (γ * expArg m z) * Gsrc X (expUnscale γ z wT) z m := rfl

/-- Exponentially rescaled boundary map `H̃(ã, b̃, u) = H(e^{-γ} ã, e^{-γ} b̃, u)`. -/
@[expose] def rescaledH {nU : ℕ} (γ : ℝ)
    (H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ))
    (aT bT : Fin 4 → ℝ) (u : Fin nU → ℝ) : Fin 8 → ℝ :=
  H (Real.exp (-γ) • aT) (Real.exp (-γ) • bT) u

/-- At zero outgoing traces, `rescaledH γ H` agrees with `H 0 0`. -/
@[simp]
theorem rescaledH_zero {nU : ℕ} (γ : ℝ)
    (H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ)) (u : Fin nU → ℝ) :
    rescaledH γ H (wPos 0) (wNeg 0) u = H 0 0 u := by
  have hwp : wPos 0 = 0 := rfl
  have hwn : wNeg 0 = 0 := rfl
  simp [rescaledH, hwp, hwn]

private lemma cont_unscale_arg {n₁ n₂ : ℕ} (γ : ℝ) :
    Continuous (fun q : (FrBDIdx n₁ n₂ → ℝ) × (Fin 8 → ℝ) × ℝ ↦
      (q.1, expUnscale γ q.2.2 q.2.1, q.2.2)) := by
  refine continuous_fst.prodMk ((continuous_pi fun j ↦ ?_).prodMk
    (continuous_snd.comp continuous_snd))
  simp only [expUnscale, expRescale]; split_ifs <;> fun_prop

/-- Joint continuity of `rescaledF γ F` on `ℝ^{n_X} × ℝ^8 × [0, 1]`. -/
theorem contOn_rescaledF {n₁ n₂ : ℕ} (γ : ℝ)
    {F : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (FrBDIdx n₁ n₂ → ℝ)}
    (hF : ContinuousOn (fun q : (FrBDIdx n₁ n₂ → ℝ) × (Fin 8 → ℝ) × ℝ ↦
      F q.1 q.2.1 q.2.2) (univ ×ˢ univ ×ˢ Icc (0 : ℝ) 1)) :
    ContinuousOn (fun q : (FrBDIdx n₁ n₂ → ℝ) × (Fin 8 → ℝ) × ℝ ↦
      rescaledF γ F q.1 q.2.1 q.2.2) (univ ×ˢ univ ×ˢ Icc (0 : ℝ) 1) :=
  hF.comp (cont_unscale_arg γ).continuousOn fun _ hq ↦ ⟨trivial, trivial, hq.2.2⟩

/-- Joint continuity of `rescaledG lam γ Gsrc` on `ℝ^{n_X} × ℝ^8 × [0, 1]`. -/
theorem contOn_rescaledG {n₁ n₂ : ℕ} (lam : Fin 4 → ℝ) (γ : ℝ)
    {Gsrc : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (Fin 8 → ℝ)}
    (hG : ContinuousOn (fun q : (FrBDIdx n₁ n₂ → ℝ) × (Fin 8 → ℝ) × ℝ ↦
      Gsrc q.1 q.2.1 q.2.2) (univ ×ˢ univ ×ˢ Icc (0 : ℝ) 1)) :
    ContinuousOn (fun q : (FrBDIdx n₁ n₂ → ℝ) × (Fin 8 → ℝ) × ℝ ↦
      rescaledG lam γ Gsrc q.1 q.2.1 q.2.2) (univ ×ˢ univ ×ˢ Icc (0 : ℝ) 1) := by
  rw [continuousOn_pi]; intro m
  have hexp : Continuous (fun q : (FrBDIdx n₁ n₂ → ℝ) × (Fin 8 → ℝ) × ℝ ↦
      Real.exp (γ * expArg m q.2.2)) := by simp only [expArg]; split_ifs <;> fun_prop
  exact (continuous_const.mul ((continuous_apply m).comp
    (continuous_fst.comp continuous_snd))).continuousOn.add
      (hexp.continuousOn.mul (((continuous_apply m).comp_continuousOn hG).comp
        (cont_unscale_arg γ).continuousOn fun _ hq ↦ ⟨trivial, trivial, hq.2.2⟩))

/-- Joint continuity of `rescaledH γ H`. -/
theorem cont_rescaledH {nU : ℕ} (γ : ℝ)
    {H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ)}
    (hH : Continuous fun q : (Fin 4 → ℝ) × (Fin 4 → ℝ) × (Fin nU → ℝ) ↦ H q.1 q.2.1 q.2.2) :
    Continuous fun q : (Fin 4 → ℝ) × (Fin 4 → ℝ) × (Fin nU → ℝ) ↦
      rescaledH γ H q.1 q.2.1 q.2.2 :=
  hH.comp ((continuous_const_smul (Real.exp (-γ)) |>.comp continuous_fst).prodMk
    ((continuous_const_smul (Real.exp (-γ)) |>.comp (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd)))

private lemma integral_affine_exp_mul {a b : ℝ} (hab : a ≤ b) {y g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) (hy : ∀ s ∈ Icc a b, y s = y a + ∫ r in a..s, g r)
    (γ ζ₀ c : ℝ) :
    Real.exp (γ * (ζ₀ + c * b)) * y b = Real.exp (γ * (ζ₀ + c * a)) * y a +
      ∫ r in a..b, (γ * c * (Real.exp (γ * (ζ₀ + c * r)) * y r) +
        Real.exp (γ * (ζ₀ + c * r)) * g r) := by
  let g₁ := fun r ↦ g (clampIcc a b r); have hg₁ := cont_comp_clamp hab hg
  let Y₁ := fun s ↦ y a + ∫ r in a..s, g₁ r
  have hY₁ : ∀ s ∈ Icc a b, Y₁ s = y s := fun s hs ↦ by
    rw [hy s hs]; exact congrArg (y a + ·) (int_clamp_eq le_rfl hs.1 hs.2)
  let E := fun s ↦ Real.exp (γ * (ζ₀ + c * s))
  have hderiv : ∀ s, HasDerivAt (fun τ ↦ E τ * Y₁ τ) (γ * c * (E s * Y₁ s) + E s * g₁ s) s :=
    fun s ↦ by
      have harg : HasDerivAt (fun τ ↦ γ * (ζ₀ + c * τ)) (γ * c) s := by
        simpa [mul_one] using (((hasDerivAt_id s).const_mul c).const_add ζ₀).const_mul γ
      have hYd := (hg₁.integral_hasStrictDerivAt a s).hasDerivAt.const_add (y a)
      exact (harg.exp.mul hYd).congr_deriv (by ring)
  have hY_c : Continuous Y₁ := continuous_const.add
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (_ : ℝ) r ↦ g₁ r) (hg₁.comp continuous_snd) continuous_id)
  have hE_c : Continuous E := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hderiv r)
    ((continuous_const.mul (hE_c.mul hY_c) |>.add (hE_c.mul hg₁)).intervalIntegrable a b)
  rw [hY₁ b ⟨hab, le_rfl⟩, hY₁ a ⟨le_rfl, hab⟩] at hftc
  have hcongr : ∫ r in a..b, (γ * c * (E r * Y₁ r) + E r * g₁ r) =
      ∫ r in a..b, (γ * c * (Real.exp (γ * (ζ₀ + c * r)) * y r) +
        Real.exp (γ * (ζ₀ + c * r)) * g r) :=
    int_congr_Icc hab fun r hr ↦ by dsimp only [E, g₁]; rw [hY₁ r hr, clampIcc_eq hr]
  rw [hcongr] at hftc; dsimp only [E] at hftc; linarith

private lemma rescaledH_expRescale {nU : ℕ} (γ : ℝ)
    (H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ))
    (w1 w0 : Fin 8 → ℝ) (u : Fin nU → ℝ) :
    rescaledH γ H (wPos (expRescale γ 1 w1)) (wNeg (expRescale γ 0 w0)) u =
      H (wPos w1) (wNeg w0) u := by
  have ha : Real.exp (-γ) • wPos (expRescale γ 1 w1) = wPos w1 := by
    ext j; simp [wPos_eq, expRescale, j.2, ← mul_assoc, ← Real.exp_add]
  have hb : Real.exp (-γ) • wNeg (expRescale γ 0 w0) = wNeg w0 := by
    ext j; have hn : ¬(j.1 + 4 < 4) := by omega
    simp [wNeg_eq, expRescale, hn, ← mul_assoc, ← Real.exp_add]
  simp only [rescaledH, ha, hb]

/-- Equivalence of zeroth-order boundary compatibility under `expRescale γ`. -/
theorem zerothOrderCompatible_rescaled_iff {nU : ℕ} (γ : ℝ)
    {H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ)}
    {w₀ : ℝ → Fin 8 → ℝ} {U₀ : Fin nU → ℝ} :
    ZerothOrderCompatible (rescaledH γ H) (fun z ↦ expRescale γ z (w₀ z)) U₀ ↔
      ZerothOrderCompatible H w₀ U₀ := by
  change ((∀ i, wPos (expRescale γ 0 (w₀ 0)) i = _) ∧
      (∀ i, wNeg (expRescale γ 1 (w₀ 1)) i = _)) ↔
    ((∀ i, wPos (w₀ 0) i = _) ∧ (∀ i, wNeg (w₀ 1) i = _))
  simp [rescaledH_expRescale, wPos_eq, wNeg_eq, expRescale]

/-- Forward transformation of a generalised solution under `expRescale γ`. -/
theorem isGeneralisedSolutionOn_rescaled {n₁ n₂ nU : ℕ}
    {lam : Fin 4 → ℝ} (hlam : ∀ i, 0 < lam i) (γ : ℝ)
    {F : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (FrBDIdx n₁ n₂ → ℝ)}
    {Gsrc : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (Fin 8 → ℝ)}
    (hG_cont : ContinuousOn (fun q : (FrBDIdx n₁ n₂ → ℝ) × (Fin 8 → ℝ) × ℝ ↦
      Gsrc q.1 q.2.1 q.2.2) (univ ×ˢ univ ×ˢ Icc (0 : ℝ) 1))
    {H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ)}
    {U : ℝ → Fin nU → ℝ} {X₀ : ℝ → FrBDIdx n₁ n₂ → ℝ} {w₀ : ℝ → Fin 8 → ℝ}
    {X : ℝ → ℝ → FrBDIdx n₁ n₂ → ℝ} {w : ℝ → ℝ → Fin 8 → ℝ} {T : ℝ}
    (hsol : IsGeneralisedSolutionOn lam F Gsrc H U X₀ w₀ X w T) :
    IsGeneralisedSolutionOn lam (rescaledF γ F) (rescaledG lam γ Gsrc) (rescaledH γ H) U
      X₀ (fun z ↦ expRescale γ z (w₀ z)) X (fun z t ↦ expRescale γ z (w z t)) T := by
  refine isGeneralisedSolutionOn_of_coord hsol.cont_X (fun m ↦ ?_)
    (fun z hz t ht k ↦ by simpa [rescaledF] using hsol.ode_eq z hz t ht k) (fun z hz t ht m ↦ ?_)
  · simp only [expRescale]; split_ifs
    · exact (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn.mul
        (hsol.cont_w m)
    · exact (Real.continuous_exp.comp (continuous_const.mul
        (continuous_const.sub continuous_fst))).continuousOn.mul (hsol.cont_w m)
  · let ζ := fun s ↦ charM lam m z t s
    have hζ_c : Continuous ζ :=
      (cont_charM lam m).comp ((continuous_const (y := (z, t))).prodMk continuous_id)
    let y := fun s ↦ w (ζ s) s m; let g := fun r ↦ Gsrc (X (ζ r) r) (w (ζ r) r) (ζ r) m
    have hstep : ∀ (a : ℝ) (hat : a ≤ t) (bv : ℝ),
        (∀ r ∈ Icc a t, (ζ r, r) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) T) →
        (∀ s ∈ Icc a t, y s = bv + ∫ r in a..s, g r) →
        expRescale γ z (w z t) m = Real.exp (γ * expArg m (ζ a)) * bv +
          ∫ r in a..t, rescaledG lam γ Gsrc (X (ζ r) r)
            (expRescale γ (ζ r) (w (ζ r) r)) (ζ r) m :=
      fun a hat bv hmem hy_eq ↦ by
        have hya : y a = bv := by simpa using hy_eq a ⟨le_rfl, hat⟩
        have hftc := integral_affine_exp_mul hat (cont_along hG_cont hsol.cont_X hsol.cont_w hζ_c
          hmem m) (fun s hs ↦ hya ▸ hy_eq s hs) γ (expArg m z - lamM lam m * t) (lamM lam m)
        have hcongr : ∫ r in a..t, (γ * lamM lam m *
              (Real.exp (γ * (expArg m z - lamM lam m * t + lamM lam m * r)) * y r) +
              Real.exp (γ * (expArg m z - lamM lam m * t + lamM lam m * r)) * g r) =
            ∫ r in a..t, rescaledG lam γ Gsrc (X (ζ r) r)
              (expRescale γ (ζ r) (w (ζ r) r)) (ζ r) m :=
          int_congr_Icc hat fun r _ ↦ by
            dsimp only [ζ, y, g]; rw [← expArg_charM lam m z t r]
            simp only [rescaledG_apply, expRescale_apply, expUnscale_expRescale]
        rw [hcongr, ← expArg_charM lam m z t t, ← expArg_charM lam m z t a, hya,
          charM_self] at hftc
        dsimp only [ζ, y] at hftc
        rwa [charM_self, ← expRescale_apply] at hftc
    split_ifs with hτ
    · have hmem : ∀ r ∈ Icc (0 : ℝ) t, (ζ r, r) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) T := fun r hr ↦
        ⟨charM_mem_le hlam m hz hr hτ, hr.1, hr.2.trans ht.2⟩
      simpa only [expRescale_apply] using hstep 0 ht.1 (w₀ (ζ 0) m) hmem fun s hs ↦ by
        have hp := hsol.pde_coord_eq (hmem s hs).1 (hmem s hs).2 m
        simpa only [ζ, y, g, hitM_comp hlam m z t s, hτ, ↓reduceIte, charM_comp] using hp
    · push Not at hτ; have ht₀ := hitM_le hlam m hz t
      have hmem : ∀ r ∈ Icc (hitM lam m z t) t,
          (ζ r, r) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) T := fun r hr ↦
        ⟨charM_mem_ge hlam m hz hr, hτ.le.trans hr.1, hr.2.trans ht.2⟩
      have h := hstep (hitM lam m z t) ht₀
        (H (wPos (w 1 (hitM lam m z t))) (wNeg (w 0 (hitM lam m z t))) (U (hitM lam m z t)) m)
        hmem fun s hs ↦ by
          have hp := hsol.pde_coord_eq (hmem s hs).1 (hmem s hs).2 m
          simpa only [ζ, y, g, hitM_comp hlam m z t s, not_le.mpr hτ, ↓reduceIte, charM_comp]
            using hp
      simpa only [ζ, expArg_charM_hitM hlam m z t, mul_zero, Real.exp_zero, one_mul,
        rescaledH_expRescale] using h

/-- Inverse transformation recovering a generalised solution from an exponentially rescaled
solution via `expUnscale γ`. -/
theorem isGeneralisedSolutionOn_of_rescaled {n₁ n₂ nU : ℕ}
    {lam : Fin 4 → ℝ} (hlam : ∀ i, 0 < lam i) (γ : ℝ)
    {F : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (FrBDIdx n₁ n₂ → ℝ)}
    {Gsrc : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (Fin 8 → ℝ)}
    (hG_cont : ContinuousOn (fun q : (FrBDIdx n₁ n₂ → ℝ) × (Fin 8 → ℝ) × ℝ ↦
      Gsrc q.1 q.2.1 q.2.2) (univ ×ˢ univ ×ˢ Icc (0 : ℝ) 1))
    {H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ)}
    {U : ℝ → Fin nU → ℝ} {X₀ : ℝ → FrBDIdx n₁ n₂ → ℝ} {w₀ : ℝ → Fin 8 → ℝ}
    {X : ℝ → ℝ → FrBDIdx n₁ n₂ → ℝ} {wTilde : ℝ → ℝ → Fin 8 → ℝ} {T : ℝ}
    (hsol : IsGeneralisedSolutionOn lam (rescaledF γ F) (rescaledG lam γ Gsrc) (rescaledH γ H) U
      X₀ (fun z ↦ expRescale γ z (w₀ z)) X wTilde T) :
    IsGeneralisedSolutionOn lam F Gsrc H U X₀ w₀ X (fun z t ↦ expUnscale γ z (wTilde z t)) T := by
  have hback := isGeneralisedSolutionOn_rescaled hlam (-γ) (contOn_rescaledG lam γ hG_cont) hsol
  have hF_inv : rescaledF (-γ) (rescaledF γ F) = F := by
    ext Xv wv zv k; simp only [rescaledF, expUnscale, neg_neg]
    exact congrFun (congrArg (F Xv · zv) (expUnscale_expRescale γ zv wv)) k
  have hG_inv : rescaledG lam (-γ) (rescaledG lam γ Gsrc) = Gsrc := by
    ext Xv wv zv m
    have he : Real.exp (-γ * expArg m zv) * Real.exp (γ * expArg m zv) = 1 := by
      rw [← Real.exp_add, show -γ * expArg m zv + γ * expArg m zv = 0 by ring, Real.exp_zero]
    simp only [rescaledG_apply, expUnscale, expRescale_apply, neg_neg]
    rw [show expRescale (-γ) zv (expRescale γ zv wv) = wv from expUnscale_expRescale γ zv wv]
    linear_combination (γ * lamM lam m * wv m + Gsrc Xv wv zv m) * he
  have hH_inv : rescaledH (-γ) (rescaledH γ H) = H := by
    ext a b u m
    simp only [rescaledH, neg_neg, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      one_smul]
  simpa only [hF_inv, hG_inv, hH_inv,
    show (fun z ↦ expRescale (-γ) z (expRescale γ z (w₀ z))) = w₀ from
      funext fun z ↦ expUnscale_expRescale γ z (w₀ z), expUnscale] using hback

/-! ### 3. Rescaled source and boundary Lipschitz estimates -/

private lemma rescaledG_sum_le {lam : Fin 4 → ℝ} (hlam : ∀ i, 0 < lam i) {γ z : ℝ} (hγ : 0 ≤ γ)
    (hz : z ∈ Icc (0 : ℝ) 1) (w g : Fin 8 → ℝ) :
    l1NormW (fun m ↦ γ * lamM lam m * w m + Real.exp (γ * expArg m z) * g m) ≤
      γ * (∑ i : Fin 4, lam i) * l1NormW w + Real.exp γ * l1NormW g := by
  let lamMax := ∑ i : Fin 4, lam i
  rw [l1NormW_eq_sum, l1NormW_eq_sum, l1NormW_eq_sum]
  calc _ ≤ ∑ m : Fin 8, (γ * lamMax * |w m| + Real.exp γ * |g m|) :=
        Finset.sum_le_sum fun m _ ↦ (abs_add_le _ _).trans <| add_le_add (by
          have hlm : lamM lam m ≤ lamMax := by
            unfold lamM; split_ifs <;>
              exact Finset.single_le_sum (fun j _ ↦ (hlam j).le) (Finset.mem_univ _)
          rw [abs_mul, abs_of_nonneg (mul_nonneg hγ (lamM_pos hlam m).le)]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlm hγ) (abs_nonneg _)) (by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (by nlinarith [(expArg_mem m hz).2])) (abs_nonneg _))
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- Local `ℓ^1`-Lipschitz bounds on balls of radius `ρ` for `rescaledF γ F` and
`rescaledG lam γ Gsrc`. -/
theorem rescaled_lip_bounds {n₁ n₂ : ℕ} {lam : Fin 4 → ℝ} (hlam : ∀ i, 0 < lam i)
    {γ : ℝ} (hγ : 0 ≤ γ)
    {F : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (FrBDIdx n₁ n₂ → ℝ)}
    {Gsrc : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (Fin 8 → ℝ)}
    (hF_lip : ∀ R ≥ 0, ∃ L_F ≥ 0, ∀ z ∈ Icc (0 : ℝ) 1, ∀ X₁ w₁ X₂ w₂,
      l1NormState X₁ w₁ ≤ R → l1NormState X₂ w₂ ≤ R →
        l1NormX (F X₁ w₁ z - F X₂ w₂ z) ≤ L_F * l1NormState (X₁ - X₂) (w₁ - w₂))
    (hG_lip : ∀ R ≥ 0, ∃ L_G ≥ 0, ∀ z ∈ Icc (0 : ℝ) 1, ∀ X₁ w₁ X₂ w₂,
      l1NormState X₁ w₁ ≤ R → l1NormState X₂ w₂ ≤ R →
        l1NormW (Gsrc X₁ w₁ z - Gsrc X₂ w₂ z) ≤ L_G * l1NormState (X₁ - X₂) (w₁ - w₂))
    (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ∃ L_ρ ≥ 0, ∀ z ∈ Icc (0 : ℝ) 1, ∀ X₁ w₁ X₂ w₂,
      l1NormState X₁ w₁ ≤ ρ → l1NormState X₂ w₂ ≤ ρ →
        l1NormX (rescaledF γ F X₁ w₁ z - rescaledF γ F X₂ w₂ z) ≤
          L_ρ * l1NormState (X₁ - X₂) (w₁ - w₂) ∧
        l1NormW (rescaledG lam γ Gsrc X₁ w₁ z - rescaledG lam γ Gsrc X₂ w₂ z) ≤
          L_ρ * l1NormState (X₁ - X₂) (w₁ - w₂) := by
  obtain ⟨L_F, hLF, hF⟩ := hF_lip ρ hρ
  obtain ⟨L_G, hLG, hG⟩ := hG_lip ρ hρ
  let lamMax : ℝ := ∑ i : Fin 4, lam i
  have hlamMax_nn : 0 ≤ lamMax := Finset.sum_nonneg fun i _ ↦ (hlam i).le
  refine ⟨L_F + Real.exp γ * L_G + γ * lamMax, by positivity, fun z hz X₁ w₁ X₂ w₂ h1 h2 ↦ ?_⟩
  have hun : ∀ w, l1NormW (expUnscale γ z w) ≤ l1NormW w := fun w ↦ by
    simpa using (l1W_expRescale hγ hz (expUnscale γ z w)).1
  have h1' : l1NormState X₁ (expUnscale γ z w₁) ≤ ρ := by
    unfold l1NormState at h1 ⊢; linarith [hun w₁]
  have h2' : l1NormState X₂ (expUnscale γ z w₂) ≤ ρ := by
    unfold l1NormState at h2 ⊢; linarith [hun w₂]
  have hdu : expUnscale γ z w₁ - expUnscale γ z w₂ = expUnscale γ z (w₁ - w₂) := by
    ext m; simp [expUnscale, expRescale]; ring
  have hdl : l1NormState (X₁ - X₂) (expUnscale γ z (w₁ - w₂)) ≤
      l1NormState (X₁ - X₂) (w₁ - w₂) := by unfold l1NormState; linarith [hun (w₁ - w₂)]
  have hF_bd := (hF z hz X₁ _ X₂ _ h1' h2').trans (mul_le_mul_of_nonneg_left (hdu ▸ hdl) hLF)
  have hG_bd := (hG z hz X₁ _ X₂ _ h1' h2').trans (mul_le_mul_of_nonneg_left (hdu ▸ hdl) hLG)
  refine ⟨hF_bd.trans (mul_le_mul_of_nonneg_right
      (by nlinarith [Real.exp_pos γ, hLG, hγ, hlamMax_nn]) (l1S_nn _ _)), ?_⟩
  have hG_sum : l1NormW (rescaledG lam γ Gsrc X₁ w₁ z - rescaledG lam γ Gsrc X₂ w₂ z) ≤
      γ * lamMax * l1NormW (w₁ - w₂) +
        Real.exp γ * l1NormW (Gsrc X₁ (expUnscale γ z w₁) z - Gsrc X₂ (expUnscale γ z w₂) z) := by
    convert rescaledG_sum_le hlam hγ hz (w₁ - w₂)
      (Gsrc X₁ (expUnscale γ z w₁) z - Gsrc X₂ (expUnscale γ z w₂) z) using 2
    ext m; simp only [Pi.sub_apply, rescaledG_apply]; ring
  have hw_le :=
    mul_le_mul_of_nonneg_left (l1W_le_S (X₁ - X₂) (w₁ - w₂)) (mul_nonneg hγ hlamMax_nn)
  have hg_le := mul_le_mul_of_nonneg_left hG_bd (Real.exp_pos γ).le
  have hS_nn := l1S_nn (X₁ - X₂) (w₁ - w₂)
  dsimp only [lamMax] at *
  nlinarith

/-- Global linear growth of `Gsrc` implies global linear growth of `rescaledG lam γ Gsrc`. -/
theorem l1NormW_rescaledG_le_of_linearGrowth {n₁ n₂ : ℕ} {lam : Fin 4 → ℝ} (hlam : ∀ i, 0 < lam i)
    {γ M_G L_G : ℝ} (hγ : 0 ≤ γ) (hLG : 0 ≤ L_G)
    {Gsrc : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (Fin 8 → ℝ)}
    (hG_grow : ∀ z ∈ Icc (0 : ℝ) 1, ∀ X w,
      l1NormW (Gsrc X w z) ≤ M_G + L_G * l1NormState X w)
    {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (Xv : FrBDIdx n₁ n₂ → ℝ) (wv : Fin 8 → ℝ) :
    l1NormW (rescaledG lam γ Gsrc Xv wv z) ≤
      Real.exp γ * M_G + (Real.exp γ * L_G + γ * ∑ i : Fin 4, lam i) * l1NormState Xv wv := by
  let lamMax := ∑ i : Fin 4, lam i
  have hlamMax_nn : 0 ≤ lamMax := Finset.sum_nonneg fun i _ ↦ (hlam i).le
  have hun : l1NormW (expUnscale γ z wv) ≤ l1NormW wv := by
    simpa using (l1W_expRescale hγ hz (expUnscale γ z wv)).1
  have h1 := rescaledG_sum_le hlam hγ hz wv (Gsrc Xv (expUnscale γ z wv) z)
  have h2 := mul_le_mul_of_nonneg_left (hG_grow z hz Xv (expUnscale γ z wv)) (Real.exp_pos γ).le
  have h4 : l1NormState Xv (expUnscale γ z wv) ≤ l1NormState Xv wv := by
    unfold l1NormState; linarith
  have h5 := mul_le_mul_of_nonneg_left (l1W_le_S Xv wv) (mul_nonneg hγ hlamMax_nn)
  have h6 := mul_le_mul_of_nonneg_left h4 (mul_nonneg (Real.exp_pos γ).le hLG)
  change l1NormW (fun m ↦ γ * lamM lam m * wv m +
    Real.exp (γ * expArg m z) * Gsrc Xv (expUnscale γ z wv) z m) ≤ _
  dsimp only [lamMax] at *
  linarith

private lemma exists_gamma_contraction (L_H : ℝ) : ∃ γ > 0, L_H * Real.exp (-γ) ≤ 1 / 64 := by
  let γ := max 1 (Real.log (64 * max L_H 1))
  refine ⟨γ, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  by_cases hL : L_H ≤ 0
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hL (Real.exp_pos _).le) (by norm_num)
  · push Not at hL
    have hexp : 64 * L_H ≤ Real.exp γ := calc
      64 * L_H ≤ 64 * max L_H 1 := by linarith [le_max_left L_H 1]
      _ = Real.exp (Real.log (64 * max L_H 1)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp γ := Real.exp_le_exp.mpr (le_max_right _ _)
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos γ)]; linarith

/-- Attenuated `ℓ^1`-Lipschitz estimate for `rescaledH γ H`. -/
theorem rescaledH_diff_le {nU : ℕ} (γ : ℝ) {L_H C : ℝ} (hLH : 0 ≤ L_H)
    {H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ)}
    (hH_lip : ∀ a₁ b₁ a₂ b₂ u,
      l1NormW (H a₁ b₁ u - H a₂ b₂ u) ≤ L_H * ((∑ i, |a₁ i - a₂ i|) + ∑ i, |b₁ i - b₂ i|))
    {w₁1 w₂1 w₁0 w₂0 : Fin 8 → ℝ} (h1 : l1NormW (w₁1 - w₂1) ≤ C) (h0 : l1NormW (w₁0 - w₂0) ≤ C)
    (u : Fin nU → ℝ) :
    l1NormW (rescaledH γ H (wPos w₁1) (wNeg w₁0) u - rescaledH γ H (wPos w₂1) (wNeg w₂0) u) ≤
      2 * (L_H * Real.exp (-γ)) * C := by
  have hsm : ∀ x y : Fin 4 → ℝ, (∑ i, |(Real.exp (-γ) • x) i - (Real.exp (-γ) • y) i|) =
      Real.exp (-γ) * ∑ i, |x i - y i| := fun x y ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hlip := hH_lip (Real.exp (-γ) • wPos w₁1) (Real.exp (-γ) • wNeg w₁0)
    (Real.exp (-γ) • wPos w₂1) (Real.exp (-γ) • wNeg w₂0) u
  rw [hsm, hsm] at hlip
  have hsplit := l1NormW_eq_pos_add_neg (w₁1 - w₂1)
  have hsplit0 := l1NormW_eq_pos_add_neg (w₁0 - w₂0)
  have ha : ∑ i, |wPos w₁1 i - wPos w₂1 i| ≤ C := by
    have : (∑ i : Fin 4, |wPos w₁1 i - wPos w₂1 i|) = ∑ i, |wPos (w₁1 - w₂1) i| := rfl
    have hnn : 0 ≤ ∑ i : Fin 4, |wNeg (w₁1 - w₂1) i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have hb : ∑ i, |wNeg w₁0 i - wNeg w₂0 i| ≤ C := by
    have : (∑ i : Fin 4, |wNeg w₁0 i - wNeg w₂0 i|) = ∑ i, |wNeg (w₁0 - w₂0) i| := rfl
    have hnn : 0 ≤ ∑ i : Fin 4, |wPos (w₁0 - w₂0) i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have : 0 ≤ L_H * Real.exp (-γ) := by positivity
  change l1NormW (H _ _ u - H _ _ u) ≤ _; nlinarith

/-- Existence of a spatial rescaling parameter `γ > 0` attenuating the boundary Lipschitz constant
of `rescaledH γ H` so that `L_H e^{-γ} ≤ 1 / 64`. -/
theorem exists_rescaledH_contraction {nU : ℕ} {L_H : ℝ} (hLH : 0 ≤ L_H)
    {H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ)}
    (hH_lip : ∀ a₁ b₁ a₂ b₂ u,
      l1NormW (H a₁ b₁ u - H a₂ b₂ u) ≤ L_H * ((∑ i, |a₁ i - a₂ i|) + ∑ i, |b₁ i - b₂ i|)) :
    ∃ γ > 0, L_H * Real.exp (-γ) ≤ 1 / 64 ∧
      ∀ {C : ℝ} {w₁1 w₂1 w₁0 w₂0 : Fin 8 → ℝ},
        l1NormW (w₁1 - w₂1) ≤ C → l1NormW (w₁0 - w₂0) ≤ C → ∀ u,
          l1NormW (rescaledH γ H (wPos w₁1) (wNeg w₁0) u -
            rescaledH γ H (wPos w₂1) (wNeg w₂0) u) ≤ 2 * (L_H * Real.exp (-γ)) * C := by
  obtain ⟨γ, hγ, hle⟩ := exists_gamma_contraction L_H
  exact ⟨γ, hγ, hle, fun h1 h0 u ↦ rescaledH_diff_le γ hLH hH_lip h1 h0 u⟩

end Papers.arxiv_2610_22189
