module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamed Ghaemi-Dizicheh, Shahram Dehdashti,
   Janis Nötzel, "Transport in spinful non-Hermitian gauge lattices", arXiv:2610.40317 (v2),
   https://arxiv.org/abs/2610.40317. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_40317.SpinfulAlgebra
public import Papers.arxiv_2610_40317.SpinfulModel
public import Papers.arxiv_2610_40317.TransferFramework
public import Papers.arxiv_2610_40317.AbelianSpectra
public import Papers.arxiv_2610_40317.AbelianTransport
public import PaperLib.Analysis.Matrix.NumericalRangeTwo
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Quasibound States, Scattering Zeros, SVD Residuals, Bloch Vectors, and Spin Fidelity

Section IV.B of `arXiv:2610.40317v2` (`V3.tex`, L2143–2969), in
`namespace Papers.«arxiv-2610.40317»` under standard Lean axioms.

## Main declarations & source correspondence
* `\label{sec:quasibound_lasing}`, `\label{eq:scalar_pump}`–`\label{eq:zeeman_signed_crossing}`:
  `pumpedOnsite`, `zeemanPumpedOnsite`, `det_modalBlock₂₂_pumpedOnsite_iff`,
  `pole_real_crossing_of_vertical_shift`, `abelian_zeemanPumped_pole_iff`, `signedCrossingGain`.
* `\label{sec:scattering_zeros_cpa}`, `\label{eq:cpa_vertical_shift}`–`\label{eq:cpa_residual}`:
  `lossOnsite`, `det_modalBlock₁₁_lossOnsite_iff`, `zero_real_crossing_of_vertical_shift`,
  `zeroResidual`, `zeroResidual_eq_zero_iff`.
* `\label{sec:reflectionless_transport}`, `\label{eq:reflectionless_residuals}`–
  `\label{eq:invisibility_residual}`: `svMin`, `svMax`, `poleResidual`, `leftReflResidual`,
  `rightReflResidual`, `leftTranspResidual`, `rightTranspResidual`, `leftInvisMatrix`,
  `rightInvisMatrix`, `leftInvisResidual`, `rightInvisResidual`, exact zero/scattering equivalences,
  and counterexamples `exists_fin2_separate_zeros_pos_leftInvisResidual`,
  `exists_fin2_unitTransmitted_pos_leftInvisResidual`.
* `\label{eq:lasing_bloch_vector}`, `\label{eq:cpa_bloch_vector}` (`V3.tex` L2639–2715, 2958–2963):
  `blochVec`, `spinFidelity`, `blochVec_eq_blochMap`, `blochVec_dot_self`,
  `spinFidelity_eq_one_add_dot_div_two`, `blochVec_of_pauliMat_eigenvector`,
  `leftTransparent_spin_preserved`, `rightTransparent_spin_preserved`.

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2610_40317

open Matrix Complex

/-! ### Vertical gain/loss shifts, Abelian Zeeman shift, and signed crossing gain -/

section VerticalShiftsAndZeeman
/-- Uniform passive loss and spin-independent pump `V(g) = (-i Γ + i g) I₂`. -/
noncomputable def pumpedOnsite (Γ g : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (-I * Γ + I * g) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
/-- Definitional equation for `pumpedOnsite`. -/
theorem pumpedOnsite_def (Γ g : ℂ) : pumpedOnsite Γ g =
    (-I * Γ + I * g) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by unfold pumpedOnsite; rfl
/-- Spin-independent scalar loss `V(γ) = -i γ I₂`. -/
noncomputable def lossOnsite (γ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (-I * γ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
/-- Definitional equation for `lossOnsite`. -/
theorem lossOnsite_def (γ : ℂ) :
    lossOnsite γ = (-I * γ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by unfold lossOnsite; rfl
/-- Uniform pumped Zeeman onsite term `V(g, B_z) = (-i Γ + i g) I₂ + B_z σ_z`. -/
noncomputable def zeemanPumpedOnsite (Γ g Bz : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (-I * Γ + I * g) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Bz • pauliMat .z
/-- Definitional equation for `zeemanPumpedOnsite`. -/
theorem zeemanPumpedOnsite_def (Γ g Bz : ℂ) : zeemanPumpedOnsite Γ g Bz =
    (-I * Γ + I * g) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Bz • pauliMat .z := by
  unfold zeemanPumpedOnsite; rfl
private theorem sub_add_pumpedOnsite (E : ℂ) (V₀ : Matrix (Fin 2) (Fin 2) ℂ) (Γ g : ℂ) :
    E • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (V₀ + pumpedOnsite Γ g) =
      (E - I * g) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (V₀ + pumpedOnsite Γ 0) := by
  rw [pumpedOnsite_def, pumpedOnsite_def]; module
private theorem sub_add_lossOnsite (E : ℂ) (V₀ : Matrix (Fin 2) (Fin 2) ℂ) (γ : ℂ) :
    E • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (V₀ + lossOnsite γ) =
      (E + I * γ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - V₀ := by
  rw [lossOnsite_def]; module
/-- Vertical energy shift `E ↦ E - i g` of `oneSiteTransfer` under `pumpedOnsite Γ g`. -/
theorem oneSiteTransfer_pumpedOnsite (E t₁ : ℂ) (μ : SpinAxis) (θ t₂ : ℂ) (ν : SpinAxis)
    (φ : ℂ) (V₀ : Matrix (Fin 2) (Fin 2) ℂ) (Γ g : ℂ) :
    oneSiteTransfer E t₁ μ θ t₂ ν φ (V₀ + pumpedOnsite Γ g) =
      oneSiteTransfer (E - I * g) t₁ μ θ t₂ ν φ (V₀ + pumpedOnsite Γ 0) := by
  rw [oneSiteTransfer_eq, oneSiteTransfer_eq, sub_add_pumpedOnsite]
/-- Vertical energy shift `E ↦ E - i g` of `leftLeadTransfer` under `pumpedOnsite Γ g`. -/
theorem leftLeadTransfer_pumpedOnsite (E t₁ : ℂ) (μ : SpinAxis) (θ w : ℂ)
    (V₀ : Matrix (Fin 2) (Fin 2) ℂ) (Γ g : ℂ) :
    leftLeadTransfer E t₁ μ θ w (V₀ + pumpedOnsite Γ g) =
      leftLeadTransfer (E - I * g) t₁ μ θ w (V₀ + pumpedOnsite Γ 0) := by
  rw [leftLeadTransfer_def, leftLeadTransfer_def, sub_add_pumpedOnsite]
/-- Vertical energy shift `E ↦ E - i g` of `rightLeadTransfer` under `pumpedOnsite Γ g`. -/
theorem rightLeadTransfer_pumpedOnsite (E t₂ : ℂ) (ν : SpinAxis) (φ w : ℂ)
    (V₀ : Matrix (Fin 2) (Fin 2) ℂ) (Γ g : ℂ) :
    rightLeadTransfer E t₂ ν φ w (V₀ + pumpedOnsite Γ g) =
      rightLeadTransfer (E - I * g) t₂ ν φ w (V₀ + pumpedOnsite Γ 0) := by
  rw [rightLeadTransfer_def, rightLeadTransfer_def, sub_add_pumpedOnsite]
/-- Vertical energy shift `E ↦ E - i g` of `spinfulTransportTransfer` under `pumpedOnsite`. -/
theorem spinfulTransportTransfer_pumpedOnsite (N : ℕ) (E t₁ : ℂ) (μ : SpinAxis) (θ t₂ : ℂ)
    (ν : SpinAxis) (φ w : ℂ) (V₀ : Matrix (Fin 2) (Fin 2) ℂ) (Γ g : ℂ) :
    spinfulTransportTransfer N E t₁ μ θ t₂ ν φ w (V₀ + pumpedOnsite Γ g) =
      spinfulTransportTransfer N (E - I * g) t₁ μ θ t₂ ν φ w (V₀ + pumpedOnsite Γ 0) := by
  rw [spinfulTransportTransfer_def, spinfulTransportTransfer_def,
    rightLeadTransfer_pumpedOnsite, oneSiteTransfer_pumpedOnsite, leftLeadTransfer_pumpedOnsite]
/-- Vertical energy shift `E ↦ E - i g` of `spinfulModalTransfer` under `pumpedOnsite Γ g`. -/
theorem spinfulModalTransfer_pumpedOnsite (N : ℕ) (E t₁ : ℂ) (μ : SpinAxis) (θ t₂ : ℂ)
    (ν : SpinAxis) (φ w : ℂ) (V₀ : Matrix (Fin 2) (Fin 2) ℂ) (Γ g : ℂ) :
    spinfulModalTransfer N E t₁ μ θ t₂ ν φ w (V₀ + pumpedOnsite Γ g) =
      spinfulModalTransfer N (E - I * g) t₁ μ θ t₂ ν φ w (V₀ + pumpedOnsite Γ 0) := by
  rw [spinfulModalTransfer_def, spinfulModalTransfer_def, spinfulTransportTransfer_pumpedOnsite]
/-- Pole shift equivalence `det ℳ₂₂(E, g) = 0 ↔ det ℳ₂₂(E - i g, 0) = 0`. -/
theorem det_modalBlock₂₂_pumpedOnsite_iff (N : ℕ) (E t₁ : ℂ) (μ : SpinAxis) (θ t₂ : ℂ)
    (ν : SpinAxis) (φ w : ℂ) (V₀ : Matrix (Fin 2) (Fin 2) ℂ) (Γ g : ℂ) :
    (modalBlock₂₂ (spinfulModalTransfer N E t₁ μ θ t₂ ν φ w (V₀ + pumpedOnsite Γ g))).det = 0 ↔
      (modalBlock₂₂ (spinfulModalTransfer N (E - I * g) t₁ μ θ t₂ ν φ w
        (V₀ + pumpedOnsite Γ 0))).det = 0 := by rw [spinfulModalTransfer_pumpedOnsite]
/-- Shifted pole `E_pole(g) = E_pole(0) + i g` crosses the real axis iff `g = -Im(E_pole(0))`,
reaching `Re(E_pole(0))`. -/
theorem pole_real_crossing_of_vertical_shift (E0 : ℂ) (g : ℝ) :
    ((E0 + I * (g : ℂ)).im = 0 ↔ g = -E0.im) ∧ E0 + I * ((-E0.im : ℝ) : ℂ) = (E0.re : ℂ) := by
  refine ⟨?_, Complex.ext (by simp) (by simp)⟩
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero,
    Complex.I_im, Complex.ofReal_re, one_mul, zero_add]
  exact ⟨fun h => by linarith, fun h => by linarith⟩
/-- A zero-pump pole `E₀` crosses onto the real energy `Re(E₀)` at pump `g = -Im(E₀)`. -/
theorem det_modalBlock₂₂_pumpedOnsite_real_crossing_iff (N : ℕ) (E0 t₁ : ℂ) (μ : SpinAxis)
    (θ t₂ : ℂ) (ν : SpinAxis) (φ w : ℂ) (V₀ : Matrix (Fin 2) (Fin 2) ℂ) (Γ : ℂ) :
    (modalBlock₂₂ (spinfulModalTransfer N (E0.re : ℂ) t₁ μ θ t₂ ν φ w
        (V₀ + pumpedOnsite Γ ((-E0.im : ℝ) : ℂ)))).det = 0 ↔
      (modalBlock₂₂ (spinfulModalTransfer N E0 t₁ μ θ t₂ ν φ w
        (V₀ + pumpedOnsite Γ 0))).det = 0 := by
  rw [det_modalBlock₂₂_pumpedOnsite_iff,
    show (E0.re : ℂ) - I * ((-E0.im : ℝ) : ℂ) = E0 by apply Complex.ext <;> simp]
/-- Vertical energy shift `E ↦ E + i γ` of `spinfulModalTransfer` under `lossOnsite γ`. -/
theorem spinfulModalTransfer_lossOnsite (N : ℕ) (E t₁ : ℂ) (μ : SpinAxis) (θ t₂ : ℂ)
    (ν : SpinAxis) (φ w : ℂ) (V₀ : Matrix (Fin 2) (Fin 2) ℂ) (γ : ℂ) :
    spinfulModalTransfer N E t₁ μ θ t₂ ν φ w (V₀ + lossOnsite γ) =
      spinfulModalTransfer N (E + I * γ) t₁ μ θ t₂ ν φ w V₀ := by
  rw [spinfulModalTransfer_def, spinfulModalTransfer_def, spinfulTransportTransfer_def,
    spinfulTransportTransfer_def, rightLeadTransfer_def, rightLeadTransfer_def,
    oneSiteTransfer_eq, oneSiteTransfer_eq, leftLeadTransfer_def, leftLeadTransfer_def,
    sub_add_lossOnsite]
/-- Scattering-zero / CPA shift equivalence `det ℳ₁₁(E, γ) = 0 ↔ det ℳ₁₁(E + i γ, 0) = 0`. -/
theorem det_modalBlock₁₁_lossOnsite_iff (N : ℕ) (E t₁ : ℂ) (μ : SpinAxis) (θ t₂ : ℂ)
    (ν : SpinAxis) (φ w : ℂ) (V₀ : Matrix (Fin 2) (Fin 2) ℂ) (γ : ℂ) :
    (modalBlock₁₁ (spinfulModalTransfer N E t₁ μ θ t₂ ν φ w (V₀ + lossOnsite γ))).det = 0 ↔
      (modalBlock₁₁ (spinfulModalTransfer N (E + I * γ) t₁ μ θ t₂ ν φ w V₀)).det = 0 := by
  rw [spinfulModalTransfer_lossOnsite]
/-- Shifted zero `E_zero(γ) = E_zero(0) - i γ` crosses the real axis iff `γ = Im(E_zero(0))`,
reaching `Re(E_zero(0))`. -/
theorem zero_real_crossing_of_vertical_shift (E0 : ℂ) (γ : ℝ) :
    ((E0 - I * (γ : ℂ)).im = 0 ↔ γ = E0.im) ∧ E0 - I * (E0.im : ℂ) = (E0.re : ℂ) := by
  refine ⟨?_, Complex.ext (by simp) (by simp)⟩
  simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero,
    Complex.I_im, Complex.ofReal_re, one_mul, zero_add]
  exact ⟨fun h => by linarith, fun h => by linarith⟩
/-- A zero-loss scattering zero `E₀` reaches CPA at real energy `Re(E₀)` and loss `γ = Im(E₀)`. -/
theorem det_modalBlock₁₁_lossOnsite_real_crossing_iff (N : ℕ) (E0 t₁ : ℂ) (μ : SpinAxis)
    (θ t₂ : ℂ) (ν : SpinAxis) (φ w : ℂ) (V₀ : Matrix (Fin 2) (Fin 2) ℂ) :
    (modalBlock₁₁ (spinfulModalTransfer N (E0.re : ℂ) t₁ μ θ t₂ ν φ w
        (V₀ + lossOnsite (E0.im : ℂ)))).det = 0 ↔
      (modalBlock₁₁ (spinfulModalTransfer N E0 t₁ μ θ t₂ ν φ w V₀)).det = 0 := by
  rw [det_modalBlock₁₁_lossOnsite_iff,
    show (E0.re : ℂ) + I * (E0.im : ℂ) = E0 by apply Complex.ext <;> simp]
/-- `V₀ + zeemanPumpedOnsite Γ g Bz` commutes with `σ_z` whenever `V₀` commutes with `σ_z`. -/
theorem commute_zeemanPumpedOnsite_z {V₀ : Matrix (Fin 2) (Fin 2) ℂ}
    (hcomm : Commute V₀ (pauliMat .z)) (Γ g Bz : ℂ) :
    Commute (V₀ + zeemanPumpedOnsite Γ g Bz) (pauliMat .z) := by
  rw [zeemanPumpedOnsite_def]
  exact hcomm.add_left (((Commute.one_left _).smul_left _).add_left
    ((Commute.refl (pauliMat .z)).smul_left _))
/-- Spin-sector onsite projection under `V₀ + zeemanPumpedOnsite Γ g Bz` along `.z`. -/
theorem spinSectorVal_zeemanPumpedOnsite (V₀ : Matrix (Fin 2) (Fin 2) ℂ) (Γ g Bz : ℂ)
    (s : Bool) :
    spinSectorVal .z (V₀ + zeemanPumpedOnsite Γ g Bz) s =
      spinSectorVal .z (V₀ + pumpedOnsite Γ 0) s + ((spinSign s : ℝ) : ℂ) * Bz + I * g := by
  have heig := pauliMat_mulVec_spinBasisVec .z s
  have hnorm : star (spinBasisVec .z s) ⬝ᵥ spinBasisVec .z s = 1 := by
    simpa using spinBasisVec_orthonormal .z s s
  rw [spinSectorVal_def, zeemanPumpedOnsite_def, pumpedOnsite_def]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul, heig, hnorm, mul_one]; ring
/-- Exact Abelian Zeeman-and-pump shift of `abelianFMinus` along `μ = .z`. -/
theorem abelianFMinus_zeemanPumped_eq (N : ℕ) (E : ℂ) (V₀ : Matrix (Fin 2) (Fin 2) ℂ)
    (Γ g Bz q w : ℂ) (s : Bool) :
    abelianFMinus N E (spinSectorVal .z (V₀ + zeemanPumpedOnsite Γ g Bz) s) q w =
      abelianFMinus N (E - ((spinSign s : ℝ) : ℂ) * Bz - I * g)
        (spinSectorVal .z (V₀ + pumpedOnsite Γ 0) s) q w := by
  rw [abelianFMinus_def, abelianFMinus_def, spinSectorVal_zeemanPumpedOnsite]
  rw [show E - (spinSectorVal .z (V₀ + pumpedOnsite Γ 0) s + ((spinSign s : ℝ) : ℂ) * Bz + I * g) =
    E - ((spinSign s : ℝ) : ℂ) * Bz - I * g - spinSectorVal .z (V₀ + pumpedOnsite Γ 0) s by ring]
/-- Abelian Zeeman pole shift `E_{p,s}(B_z, g) = E_{p,s}(0, 0) + s B_z + i g` for `μ = ν = .z`. -/
theorem abelian_zeemanPumped_pole_iff {N : ℕ} (hN : 2 ≤ N) (E : ℂ) {t₁ : ℂ} (ht₁ : t₁ ≠ 0)
    (θ t₂ φ : ℂ) {w : ℂ} (hw : w ≠ 0) {V₀ : Matrix (Fin 2) (Fin 2) ℂ}
    (hcomm : Commute V₀ (pauliMat .z)) (Γ g Bz : ℂ) {δp qp δm qm : ℂ} (hδp : δp ≠ 0)
    (hδp_sq : δp ^ 2 = abelianCoeffB t₂ φ true / abelianCoeffA t₁ θ true)
    (hqp : qp = abelianCoeffA t₁ θ true * δp) (hδm : δm ≠ 0)
    (hδm_sq : δm ^ 2 = abelianCoeffB t₂ φ false / abelianCoeffA t₁ θ false)
    (hqm : qm = abelianCoeffA t₁ θ false * δm) :
    (modalBlock₂₂ (spinfulModalTransfer N E t₁ .z θ t₂ .z φ w
        (V₀ + zeemanPumpedOnsite Γ g Bz))).det = 0 ↔
      abelianFMinus N (E - ((spinSign true : ℝ) : ℂ) * Bz - I * g)
          (spinSectorVal .z (V₀ + pumpedOnsite Γ 0) true) qp w = 0 ∨
        abelianFMinus N (E - ((spinSign false : ℝ) : ℂ) * Bz - I * g)
          (spinSectorVal .z (V₀ + pumpedOnsite Γ 0) false) qm w = 0 := by
  have hcomm' := commute_zeemanPumpedOnsite_z hcomm Γ g Bz
  rw [(spinfulModalTransfer_abelian_block₂₂_iff hN E ht₁ .z θ t₂ φ hw hcomm'
    hδp hδp_sq hqp hδm hδm_sq hqm).1, abelianFMinus_zeemanPumped_eq, abelianFMinus_zeemanPumped_eq]
/-- Real Zeeman shifts preserve `Im(E_{p,s})` and the real-axis crossing gain. -/
theorem abelian_zeeman_im_and_threshold_invariant (E0 : ℂ) (s : Bool) (Bz g : ℝ) :
    (E0 + ((spinSign s : ℝ) : ℂ) * (Bz : ℂ) + I * (g : ℂ)).im = E0.im + g ∧
      ((E0 + ((spinSign s : ℝ) : ℂ) * (Bz : ℂ) + I * (g : ℂ)).im = 0 ↔ g = -E0.im) := by
  have him : (E0 + ((spinSign s : ℝ) : ℂ) * (Bz : ℂ) + I * (g : ℂ)).im = E0.im + g := by
    rw [← Complex.ofReal_mul]; simp
  exact ⟨him, by rw [him]; exact ⟨fun h => by linarith, fun h => by linarith⟩⟩
/-- Signed real-axis-crossing gain `g_★ = -max_j Im(poles j)` on a nonempty finite pole list. -/
noncomputable def signedCrossingGain {n : ℕ} [NeZero n] (poles : Fin n → ℂ) : ℝ :=
  -(Finset.univ.sup' Finset.univ_nonempty fun j => (poles j).im)
/-- Definitional equation for `signedCrossingGain`. -/
theorem signedCrossingGain_def {n : ℕ} [NeZero n] (poles : Fin n → ℂ) :
    signedCrossingGain poles = -(Finset.univ.sup' Finset.univ_nonempty fun j => (poles j).im) := by
  unfold signedCrossingGain; rfl
/-- `g_★ > 0` if and only if every zero-pump pole lies strictly in the lower half-plane. -/
theorem signedCrossingGain_pos_iff {n : ℕ} [NeZero n] (poles : Fin n → ℂ) :
    0 < signedCrossingGain poles ↔ ∀ j, (poles j).im < 0 := by
  rw [signedCrossingGain_def, neg_pos, Finset.sup'_lt_iff]
  exact ⟨fun h j => h j (Finset.mem_univ j), fun h j _ => h j⟩
/-- `g_★ < 0` if and only if at least one zero-pump pole already lies in the upper half-plane. -/
theorem signedCrossingGain_neg_iff {n : ℕ} [NeZero n] (poles : Fin n → ℂ) :
    signedCrossingGain poles < 0 ↔ ∃ j, 0 < (poles j).im := by
  rw [signedCrossingGain_def, neg_lt_zero, Finset.lt_sup'_iff]
  exact ⟨fun ⟨j, _, hj⟩ => ⟨j, hj⟩, fun ⟨j, hj⟩ => ⟨j, Finset.mem_univ j, hj⟩⟩
/-- Vertical shift by `i g_★` keeps every pole in the closed lower half-plane `Im ≤ 0`. -/
theorem im_add_signedCrossingGain_le_zero {n : ℕ} [NeZero n] (poles : Fin n → ℂ) (j : Fin n) :
    (poles j + I * (signedCrossingGain poles : ℂ)).im ≤ 0 := by
  set m := Finset.univ.sup' Finset.univ_nonempty fun k => (poles k).im
  have hle : (poles j).im ≤ m := Finset.le_sup' (fun k => (poles k).im) (Finset.mem_univ j)
  rw [signedCrossingGain_def]; change (poles j + I * ((-m : ℝ) : ℂ)).im ≤ 0
  rw [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im]; linarith
/-- Vertical shift by `i g_★` brings at least one pole onto the real axis `Im = 0`. -/
theorem exists_im_add_signedCrossingGain_eq_zero {n : ℕ} [NeZero n] (poles : Fin n → ℂ) :
    ∃ j, (poles j + I * (signedCrossingGain poles : ℂ)).im = 0 := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun k => (poles k).im
  exact ⟨j, by rw [signedCrossingGain_def]; simp [hj]⟩
/-- Real horizontal shifts (such as an Abelian Zeeman shift along `.z`) leave `g_★` invariant. -/
theorem signedCrossingGain_add_real {n : ℕ} [NeZero n] (poles : Fin n → ℂ) (δ : Fin n → ℝ) :
    signedCrossingGain (fun j => poles j + (δ j : ℂ)) = signedCrossingGain poles := by
  simp [signedCrossingGain_def]
/-- Under pump `g_★ = signedCrossingGain poles`, all shifted poles satisfy `Im ≤ 0` and at least
one pole reaches the real axis as a zero of `det ℳ₂₂(·, g_★)`. -/
theorem det_modalBlock₂₂_signedCrossingGain {n : ℕ} [NeZero n] (poles : Fin n → ℂ) (N : ℕ)
    (t₁ : ℂ) (μ : SpinAxis) (θ t₂ : ℂ) (ν : SpinAxis) (φ w : ℂ)
    (V₀ : Matrix (Fin 2) (Fin 2) ℂ) (Γ : ℂ)
    (hpoles : ∀ j, (modalBlock₂₂ (spinfulModalTransfer N (poles j) t₁ μ θ t₂ ν φ w
      (V₀ + pumpedOnsite Γ 0))).det = 0) :
    let g := signedCrossingGain poles
    (∀ j, (poles j + I * (g : ℂ)).im ≤ 0 ∧ (modalBlock₂₂ (spinfulModalTransfer N
      (poles j + I * (g : ℂ)) t₁ μ θ t₂ ν φ w (V₀ + pumpedOnsite Γ (g : ℂ)))).det = 0) ∧
    (∃ j, (poles j + I * (g : ℂ)).im = 0 ∧ (modalBlock₂₂ (spinfulModalTransfer N
      ((poles j).re : ℂ) t₁ μ θ t₂ ν φ w (V₀ + pumpedOnsite Γ (g : ℂ)))).det = 0) := by
  intro g
  refine ⟨fun j => ⟨im_add_signedCrossingGain_le_zero poles j,
    (det_modalBlock₂₂_pumpedOnsite_iff N _ t₁ μ θ t₂ ν φ w V₀ Γ (g : ℂ)).mpr
      (by simpa [add_sub_cancel_right] using hpoles j)⟩, ?_⟩
  obtain ⟨j, hj⟩ := exists_im_add_signedCrossingGain_eq_zero poles
  have hre : poles j + I * (g : ℂ) = ((poles j).re : ℂ) :=
    Complex.ext (by simp) (by simpa using hj)
  refine ⟨j, hj, ?_⟩
  rw [← hre, det_modalBlock₂₂_pumpedOnsite_iff]
  simpa [add_sub_cancel_right] using hpoles j
end VerticalShiftsAndZeeman

/-! ### SVD residuals, exact zero characterizations, and counterexamples -/

section SVDResiduals

open scoped Matrix.Norms.L2Operator

section RectangularSVD
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
/-- Domain-minimum singular value `σ_min(A)` of a complex matrix. -/
noncomputable def svMin (A : Matrix m n ℂ) : ℝ := A.minSingularValue
/-- Definitional equation for `svMin`. -/
theorem svMin_def (A : Matrix m n ℂ) : svMin A = A.minSingularValue := by unfold svMin; rfl
/-- Largest singular value / Euclidean spectral norm `σ_max(A) = ‖A‖_{2 → 2}`. -/
noncomputable def svMax (A : Matrix m n ℂ) : ℝ := ‖A‖
/-- Definitional equation for `svMax`. -/
theorem svMax_def (A : Matrix m n ℂ) : svMax A = ‖A‖ := by unfold svMax; rfl
/-- `svMin A` is nonnegative. -/
theorem svMin_nonneg (A : Matrix m n ℂ) : 0 ≤ svMin A := Matrix.minSingularValue_nonneg A
/-- `svMax A = (toEuclideanLin A).singularValues 0`. -/
theorem svMax_eq_singularValues_zero (A : Matrix m n ℂ) :
    svMax A = (toEuclideanLin A).singularValues 0 := Matrix.l2_opNorm_eq_singularValues_zero A
/-- `svMax A` is nonnegative. -/
theorem svMax_nonneg (A : Matrix m n ℂ) : 0 ≤ svMax A := by
  rw [svMax_eq_singularValues_zero]; exact A.toEuclideanLin.singularValues_nonneg 0
/-- `svMin A ≤ svMax A`. -/
theorem svMin_le_svMax (A : Matrix m n ℂ) : svMin A ≤ svMax A := Matrix.minSingularValue_le_opNorm A
/-- Strict positivity `0 < svMax A ↔ A ≠ 0`. -/
theorem svMax_pos_iff (A : Matrix m n ℂ) : 0 < svMax A ↔ A ≠ 0 := by
  refine ⟨fun hpos h0 => ?_, fun hne => lt_of_lt_of_le
    (Matrix.minPosSingularValue_pos_iff.mpr hne) (Matrix.minPosSingularValue_le_opNorm A)⟩
  subst h0; have h0' : svMax (0 : Matrix m n ℂ) = 0 := by rw [svMax_def, norm_zero]
  linarith
/-- For nonempty column index `n`, `svMin A = 0` iff `A` has a nonzero null vector. -/
theorem svMin_eq_zero_iff_exists_mulVec [Nonempty n] (A : Matrix m n ℂ) :
    svMin A = 0 ↔ ∃ v : n → ℂ, v ≠ 0 ∧ A *ᵥ v = 0 := by
  have hnot : svMin A = 0 ↔ ¬(0 < svMin A) :=
    ⟨fun h => by linarith, fun h => le_antisymm (not_lt.mp h) (svMin_nonneg A)⟩
  have hpos_iff : 0 < svMin A ↔ Function.Injective A.toEuclideanLin := by
    rw [svMin_def, Matrix.minSingularValue_pos_iff]; exact and_iff_right ‹Nonempty n›
  have hinj : Function.Injective A.toEuclideanLin ↔
      ∀ x : EuclideanSpace ℂ n, A.toEuclideanLin x = 0 → x = 0 :=
    ⟨fun h x hx => h (hx.trans (map_zero _).symm),
      fun h x y hxy => sub_eq_zero.mp (h (x - y) (by rw [map_sub, hxy, sub_self]))⟩
  rw [hnot, hpos_iff, hinj]; push Not
  refine ⟨fun ⟨x, hx0, hxne⟩ => ⟨x.ofLp, fun h0 => hxne (WithLp.ofLp_injective 2
      (by simpa using h0)), congrArg WithLp.ofLp hx0⟩,
    fun ⟨v, hvne, hv0⟩ => ⟨WithLp.toLp 2 v, WithLp.ofLp_injective 2 hv0,
      fun h0 => hvne (congrArg WithLp.ofLp h0)⟩⟩
end RectangularSVD

/-- For square complex matrices on nonempty index `n`, `svMin A = 0 ↔ det A = 0`. -/
theorem svMin_eq_zero_iff_det_eq_zero {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix n n ℂ) : svMin A = 0 ↔ A.det = 0 := by
  rw [svMin_eq_zero_iff_exists_mulVec, Matrix.exists_mulVec_eq_zero_iff]

section InvisMatrices
variable {ρAct : Type*} [DecidableEq ρAct]
/-- Left invisibility constraint matrix `𝒞_L = [ℳ₂₁; ℳ₁₁ - τ₀ I]`. -/
noncomputable def leftInvisMatrix (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) (τ₀ : ℂ) :
    Matrix (ρAct ⊕ ρAct) ρAct ℂ :=
  Matrix.of (Sum.elim (fun i => modalBlock₂₁ ℳ i) (fun i => (modalBlock₁₁ ℳ - τ₀ • 1) i))
/-- Definitional equation for `leftInvisMatrix`. -/
theorem leftInvisMatrix_def (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) (τ₀ : ℂ) :
    leftInvisMatrix ℳ τ₀ = Matrix.of (Sum.elim (fun i => modalBlock₂₁ ℳ i)
      (fun i => (modalBlock₁₁ ℳ - τ₀ • 1) i)) := by unfold leftInvisMatrix; rfl
/-- Right invisibility constraint matrix `𝒞_R = [ℳ₁₂; ℳ₂₂ - τ₀⁻¹ I]`. -/
noncomputable def rightInvisMatrix (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) (τ₀ : ℂ) :
    Matrix (ρAct ⊕ ρAct) ρAct ℂ :=
  Matrix.of (Sum.elim (fun i => modalBlock₁₂ ℳ i) (fun i => (modalBlock₂₂ ℳ - τ₀⁻¹ • 1) i))
/-- Definitional equation for `rightInvisMatrix`. -/
theorem rightInvisMatrix_def (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) (τ₀ : ℂ) :
    rightInvisMatrix ℳ τ₀ = Matrix.of (Sum.elim (fun i => modalBlock₁₂ ℳ i)
      (fun i => (modalBlock₂₂ ℳ - τ₀⁻¹ • 1) i)) := by unfold rightInvisMatrix; rfl
end InvisMatrices

section TransportResiduals
variable {ρAct : Type*} [Fintype ρAct] [DecidableEq ρAct]
/-- Normalized real-axis pole residual `ℛ_pole = σ_min(ℳ₂₂) / σ_max(ℳ₂₂)`. -/
noncomputable def poleResidual (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) : ℝ :=
  svMin (modalBlock₂₂ ℳ) / svMax (modalBlock₂₂ ℳ)
/-- Definitional equation for `poleResidual`. -/
theorem poleResidual_def (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) :
    poleResidual ℳ = svMin (modalBlock₂₂ ℳ) / svMax (modalBlock₂₂ ℳ) := by unfold poleResidual; rfl
/-- Normalized scattering-zero residual `R_zero = σ_min(ℳ₁₁) / σ_max(ℳ₁₁)`. -/
noncomputable def zeroResidual (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) : ℝ :=
  svMin (modalBlock₁₁ ℳ) / svMax (modalBlock₁₁ ℳ)
/-- Definitional equation for `zeroResidual`. -/
theorem zeroResidual_def (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) :
    zeroResidual ℳ = svMin (modalBlock₁₁ ℳ) / svMax (modalBlock₁₁ ℳ) := by unfold zeroResidual; rfl
/-- Normalized left-reflectionless residual `ρ_L = σ_min(ℳ₂₁) / σ_max(ℳ)`. -/
noncomputable def leftReflResidual (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) : ℝ :=
  svMin (modalBlock₂₁ ℳ) / svMax ℳ
/-- Definitional equation for `leftReflResidual`. -/
theorem leftReflResidual_def (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) :
    leftReflResidual ℳ = svMin (modalBlock₂₁ ℳ) / svMax ℳ := by unfold leftReflResidual; rfl
/-- Normalized right-reflectionless residual `ρ_R = σ_min(ℳ₁₂) / σ_max(ℳ)`. -/
noncomputable def rightReflResidual (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) : ℝ :=
  svMin (modalBlock₁₂ ℳ) / svMax ℳ
/-- Definitional equation for `rightReflResidual`. -/
theorem rightReflResidual_def (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) :
    rightReflResidual ℳ = svMin (modalBlock₁₂ ℳ) / svMax ℳ := by unfold rightReflResidual; rfl
/-- Left transparency residual `ρ_tr^L = σ_min(t_{L→R} - τ₀ I) / (σ_max(t_{L→R}) + |τ₀|)`. -/
noncomputable def leftTranspResidual (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) (τ₀ : ℂ) : ℝ :=
  svMin (tLR ℳ - τ₀ • 1) / (svMax (tLR ℳ) + ‖τ₀‖)
/-- Definitional equation for `leftTranspResidual`. -/
theorem leftTranspResidual_def (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) (τ₀ : ℂ) :
    leftTranspResidual ℳ τ₀ = svMin (tLR ℳ - τ₀ • 1) / (svMax (tLR ℳ) + ‖τ₀‖) := by
  unfold leftTranspResidual; rfl
/-- Right transparency residual `ρ_tr^R = σ_min(t_{R→L} - τ₀ I) / (σ_max(t_{R→L}) + |τ₀|)`. -/
noncomputable def rightTranspResidual (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) (τ₀ : ℂ) : ℝ :=
  svMin (tRL ℳ - τ₀ • 1) / (svMax (tRL ℳ) + ‖τ₀‖)
/-- Definitional equation for `rightTranspResidual`. -/
theorem rightTranspResidual_def (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) (τ₀ : ℂ) :
    rightTranspResidual ℳ τ₀ = svMin (tRL ℳ - τ₀ • 1) / (svMax (tRL ℳ) + ‖τ₀‖) := by
  unfold rightTranspResidual; rfl
/-- Normalized left-invisibility residual `ρ_inv^L = σ_min(𝒞_L) / (σ_max(𝒞_L) + 1)`. -/
noncomputable def leftInvisResidual (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) (τ₀ : ℂ) : ℝ :=
  svMin (leftInvisMatrix ℳ τ₀) / (svMax (leftInvisMatrix ℳ τ₀) + 1)
/-- Definitional equation for `leftInvisResidual`. -/
theorem leftInvisResidual_def (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) (τ₀ : ℂ) :
    leftInvisResidual ℳ τ₀ = svMin (leftInvisMatrix ℳ τ₀) / (svMax (leftInvisMatrix ℳ τ₀) + 1) := by
  unfold leftInvisResidual; rfl
/-- Normalized right-invisibility residual `ρ_inv^R = σ_min(𝒞_R) / (σ_max(𝒞_R) + 1)`. -/
noncomputable def rightInvisResidual (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) (τ₀ : ℂ) : ℝ :=
  svMin (rightInvisMatrix ℳ τ₀) / (svMax (rightInvisMatrix ℳ τ₀) + 1)
/-- Definitional equation for `rightInvisResidual`. -/
theorem rightInvisResidual_def (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) (τ₀ : ℂ) :
    rightInvisResidual ℳ τ₀ =
      svMin (rightInvisMatrix ℳ τ₀) / (svMax (rightInvisMatrix ℳ τ₀) + 1) := by
  unfold rightInvisResidual; rfl
/-- Nonnegativity of `poleResidual`. -/
theorem poleResidual_nonneg (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) : 0 ≤ poleResidual ℳ :=
  div_nonneg (svMin_nonneg _) (svMax_nonneg _)
/-- Nonnegativity of `zeroResidual`. -/
theorem zeroResidual_nonneg (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) : 0 ≤ zeroResidual ℳ :=
  div_nonneg (svMin_nonneg _) (svMax_nonneg _)
/-- Nonnegativity of `leftReflResidual`. -/
theorem leftReflResidual_nonneg (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) :
    0 ≤ leftReflResidual ℳ := div_nonneg (svMin_nonneg _) (svMax_nonneg _)
/-- Nonnegativity of `rightReflResidual`. -/
theorem rightReflResidual_nonneg (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) :
    0 ≤ rightReflResidual ℳ := div_nonneg (svMin_nonneg _) (svMax_nonneg _)
/-- Nonnegativity of `leftTranspResidual`. -/
theorem leftTranspResidual_nonneg (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) (τ₀ : ℂ) :
    0 ≤ leftTranspResidual ℳ τ₀ :=
  div_nonneg (svMin_nonneg _) (add_nonneg (svMax_nonneg _) (norm_nonneg _))
/-- Nonnegativity of `rightTranspResidual`. -/
theorem rightTranspResidual_nonneg (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) (τ₀ : ℂ) :
    0 ≤ rightTranspResidual ℳ τ₀ :=
  div_nonneg (svMin_nonneg _) (add_nonneg (svMax_nonneg _) (norm_nonneg _))
/-- Nonnegativity of `leftInvisResidual`. -/
theorem leftInvisResidual_nonneg (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) (τ₀ : ℂ) :
    0 ≤ leftInvisResidual ℳ τ₀ :=
  div_nonneg (svMin_nonneg _) (add_nonneg (svMax_nonneg _) zero_le_one)
/-- Nonnegativity of `rightInvisResidual`. -/
theorem rightInvisResidual_nonneg (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) (τ₀ : ℂ) :
    0 ≤ rightInvisResidual ℳ τ₀ :=
  div_nonneg (svMin_nonneg _) (add_nonneg (svMax_nonneg _) zero_le_one)
/-- Equivalence between `leftInvisResidual ℳ τ₀ = 0` and `svMin (leftInvisMatrix ℳ τ₀) = 0`. -/
theorem leftInvisResidual_eq_zero_iff_svMin (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) (τ₀ : ℂ) :
    leftInvisResidual ℳ τ₀ = 0 ↔ svMin (leftInvisMatrix ℳ τ₀) = 0 := by
  have hden : svMax (leftInvisMatrix ℳ τ₀) + 1 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (svMax_nonneg _) zero_lt_one).ne'
  rw [leftInvisResidual_def, div_eq_zero_iff, or_iff_left hden]
/-- Equivalence between `rightInvisResidual ℳ τ₀ = 0` and `svMin (rightInvisMatrix ℳ τ₀) = 0`. -/
theorem rightInvisResidual_eq_zero_iff_svMin (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) (τ₀ : ℂ) :
    rightInvisResidual ℳ τ₀ = 0 ↔ svMin (rightInvisMatrix ℳ τ₀) = 0 := by
  have hden : svMax (rightInvisMatrix ℳ τ₀) + 1 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (svMax_nonneg _) zero_lt_one).ne'
  rw [rightInvisResidual_def, div_eq_zero_iff, or_iff_left hden]
omit [DecidableEq ρAct] in
private theorem sumElim_matrix_mulVec_eq_zero_iff (A B : Matrix ρAct ρAct ℂ) (v : ρAct → ℂ) :
    Matrix.of (Sum.elim (fun i => A i) (fun i => B i)) *ᵥ v = 0 ↔ A *ᵥ v = 0 ∧ B *ᵥ v = 0 := by
  refine ⟨fun h => ⟨funext fun i => ?_, funext fun i => ?_⟩, fun ⟨hA, hB⟩ => ?_⟩
  · simpa [Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inl] using congrFun h (Sum.inl i)
  · simpa [Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inr] using congrFun h (Sum.inr i)
  · ext (i | i)
    · simpa [Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inl] using congrFun hA i
    · simpa [Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inr] using congrFun hB i
/-- Null-vector characterization `𝒞_L χ = 0 ↔ ℳ₂₁ χ = 0 ∧ (ℳ₁₁ - τ₀ I) χ = 0`. -/
theorem leftInvisMatrix_mulVec_eq_zero_iff (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) (τ₀ : ℂ)
    (χ : ρAct → ℂ) : leftInvisMatrix ℳ τ₀ *ᵥ χ = 0 ↔
      modalBlock₂₁ ℳ *ᵥ χ = 0 ∧ (modalBlock₁₁ ℳ - τ₀ • 1) *ᵥ χ = 0 := by
  rw [leftInvisMatrix_def, sumElim_matrix_mulVec_eq_zero_iff]
/-- Null-vector characterization `𝒞_R η_L = 0 ↔ ℳ₁₂ η_L = 0 ∧ (ℳ₂₂ - τ₀⁻¹ I) η_L = 0`. -/
theorem rightInvisMatrix_mulVec_eq_zero_iff (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) (τ₀ : ℂ)
    (ηL : ρAct → ℂ) : rightInvisMatrix ℳ τ₀ *ᵥ ηL = 0 ↔
      modalBlock₁₂ ℳ *ᵥ ηL = 0 ∧ (modalBlock₂₂ ℳ - τ₀⁻¹ • 1) *ᵥ ηL = 0 := by
  rw [rightInvisMatrix_def, sumElim_matrix_mulVec_eq_zero_iff]
/-- Right-incidence correspondence `χ_R = ℳ₂₂ η_L = τ₀⁻¹ η_L` for right invisibility (`IsUnit ℳ₂₂`,
`τ₀ ≠ 0`). -/
theorem rightInvis_incident_correspondence {ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ}
    (h22 : IsUnit (modalBlock₂₂ ℳ)) {τ₀ : ℂ} (hτ : τ₀ ≠ 0) :
    (∀ ηL : ρAct → ℂ, ηL ≠ 0 → rightInvisMatrix ℳ τ₀ *ᵥ ηL = 0 →
      let χR := modalBlock₂₂ ℳ *ᵥ ηL
      χR ≠ 0 ∧ χR = τ₀⁻¹ • ηL ∧ ηL = τ₀ • χR ∧ rR ℳ *ᵥ χR = 0 ∧ (tRL ℳ - τ₀ • 1) *ᵥ χR = 0) ∧
    (∀ χR : ρAct → ℂ, χR ≠ 0 → rR ℳ *ᵥ χR = 0 → (tRL ℳ - τ₀ • 1) *ᵥ χR = 0 →
      let ηL := tRL ℳ *ᵥ χR
      ηL ≠ 0 ∧ χR = modalBlock₂₂ ℳ *ᵥ ηL ∧ ηL = τ₀ • χR ∧ rightInvisMatrix ℳ τ₀ *ᵥ ηL = 0) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp h22
  refine ⟨fun ηL hne hR => ?_, fun χR hne hrR htRL => ?_⟩
  · obtain ⟨h12, h22eq⟩ := (rightInvisMatrix_mulVec_eq_zero_iff ℳ τ₀ ηL).mp hR
    have hχR_eq : modalBlock₂₂ ℳ *ᵥ ηL = τ₀⁻¹ • ηL := by
      rwa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at h22eq
    have hη_eq : ηL = τ₀ • (modalBlock₂₂ ℳ *ᵥ ηL) := by
      rw [hχR_eq, smul_smul, mul_inv_cancel₀ hτ, one_smul]
    have hχR_ne : modalBlock₂₂ ℳ *ᵥ ηL ≠ 0 := fun h0 => by
      rw [h0, smul_zero] at hη_eq; exact hne hη_eq
    have hrR0 : rR ℳ *ᵥ (modalBlock₂₂ ℳ *ᵥ ηL) = 0 := by
      rw [rR_def, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet,
        Matrix.mul_one, h12]
    have htRL0 : (tRL ℳ - τ₀ • 1) *ᵥ (modalBlock₂₂ ℳ *ᵥ ηL) = 0 := by
      rw [Matrix.sub_mulVec, tRL_def, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
        Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ← hη_eq, sub_self]
    exact ⟨hχR_ne, hχR_eq, hη_eq, hrR0, htRL0⟩
  · have hη_eq : tRL ℳ *ᵥ χR = τ₀ • χR := by
      rwa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at htRL
    have hη_ne : tRL ℳ *ᵥ χR ≠ 0 := by rw [hη_eq]; exact smul_ne_zero hτ hne
    have hχR_eq : χR = modalBlock₂₂ ℳ *ᵥ (tRL ℳ *ᵥ χR) := by
      rw [tRL_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    have h12 : modalBlock₁₂ ℳ *ᵥ (tRL ℳ *ᵥ χR) = 0 := by
      rwa [tRL_def, Matrix.mulVec_mulVec, ← rR_def]
    have h22eq : (modalBlock₂₂ ℳ - τ₀⁻¹ • 1) *ᵥ (tRL ℳ *ᵥ χR) = 0 := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ← hχR_eq, hη_eq, smul_smul,
        inv_mul_cancel₀ hτ, one_smul, sub_self]
    exact ⟨hη_ne, hχR_eq, hη_eq, (rightInvisMatrix_mulVec_eq_zero_iff ℳ τ₀ _).mpr ⟨h12, h22eq⟩⟩
private theorem isUnit_modalBlock₂₂_ne_zero [Nonempty ρAct]
    {ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ} (h22 : IsUnit (modalBlock₂₂ ℳ)) : ℳ ≠ 0 := by
  intro h0; have h22_0 : modalBlock₂₂ ℳ = 0 := by rw [modalBlock₂₂_def, h0]; rfl
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp h22
  rw [h22_0, Matrix.det_zero] at hdet; exact hdet.ne_zero rfl
variable [Nonempty ρAct]
/-- Exact zero equivalence for `poleResidual` when `ℳ₂₂ ≠ 0`. -/
theorem poleResidual_eq_zero_iff {ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ}
    (h22 : modalBlock₂₂ ℳ ≠ 0) : poleResidual ℳ = 0 ↔ (modalBlock₂₂ ℳ).det = 0 := by
  have hpos : svMax (modalBlock₂₂ ℳ) ≠ 0 := ((svMax_pos_iff _).mpr h22).ne'
  rw [poleResidual_def, div_eq_zero_iff, or_iff_left hpos, svMin_eq_zero_iff_det_eq_zero]
/-- Exact zero equivalence for `zeroResidual` when `ℳ₁₁ ≠ 0`. -/
theorem zeroResidual_eq_zero_iff {ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ}
    (h11 : modalBlock₁₁ ℳ ≠ 0) : zeroResidual ℳ = 0 ↔ (modalBlock₁₁ ℳ).det = 0 := by
  have hpos : svMax (modalBlock₁₁ ℳ) ≠ 0 := ((svMax_pos_iff _).mpr h11).ne'
  rw [zeroResidual_def, div_eq_zero_iff, or_iff_left hpos, svMin_eq_zero_iff_det_eq_zero]
/-- Exact zero equivalence for `leftReflResidual` when `ℳ ≠ 0`. -/
theorem leftReflResidual_eq_zero_iff {ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ} (hℳ : ℳ ≠ 0) :
    leftReflResidual ℳ = 0 ↔ (modalBlock₂₁ ℳ).det = 0 := by
  have hpos : svMax ℳ ≠ 0 := ((svMax_pos_iff _).mpr hℳ).ne'
  rw [leftReflResidual_def, div_eq_zero_iff, or_iff_left hpos, svMin_eq_zero_iff_det_eq_zero]
/-- Left-reflectionless scattering equivalence for `leftReflResidual` when `IsUnit ℳ₂₂`. -/
theorem leftReflResidual_eq_zero_iff_rL {ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ}
    (h22 : IsUnit (modalBlock₂₂ ℳ)) :
    leftReflResidual ℳ = 0 ↔ ∃ χL : ρAct → ℂ, χL ≠ 0 ∧ rL ℳ *ᵥ χL = 0 := by
  rw [leftReflResidual_eq_zero_iff (isUnit_modalBlock₂₂_ne_zero h22),
    exists_rL_mulVec_eq_zero_iff h22]
/-- Exact zero equivalence for `rightReflResidual` when `ℳ ≠ 0`. -/
theorem rightReflResidual_eq_zero_iff {ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ} (hℳ : ℳ ≠ 0) :
    rightReflResidual ℳ = 0 ↔ (modalBlock₁₂ ℳ).det = 0 := by
  have hpos : svMax ℳ ≠ 0 := ((svMax_pos_iff _).mpr hℳ).ne'
  rw [rightReflResidual_def, div_eq_zero_iff, or_iff_left hpos, svMin_eq_zero_iff_det_eq_zero]
/-- Right-reflectionless scattering equivalence for `rightReflResidual` when `IsUnit ℳ₂₂`. -/
theorem rightReflResidual_eq_zero_iff_rR {ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ}
    (h22 : IsUnit (modalBlock₂₂ ℳ)) :
    rightReflResidual ℳ = 0 ↔ ∃ χR : ρAct → ℂ, χR ≠ 0 ∧ rR ℳ *ᵥ χR = 0 := by
  rw [rightReflResidual_eq_zero_iff (isUnit_modalBlock₂₂_ne_zero h22),
    exists_rR_mulVec_eq_zero_iff h22]
/-- Exact zero equivalence for `leftTranspResidual` (eigenchannel form) when `τ₀ ≠ 0`. -/
theorem leftTranspResidual_eq_zero_iff (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) {τ₀ : ℂ}
    (hτ : τ₀ ≠ 0) :
    leftTranspResidual ℳ τ₀ = 0 ↔ ∃ χL : ρAct → ℂ, χL ≠ 0 ∧ tLR ℳ *ᵥ χL = τ₀ • χL := by
  have hden : svMax (tLR ℳ) + ‖τ₀‖ ≠ 0 :=
    (add_pos_of_nonneg_of_pos (svMax_nonneg _) (norm_pos_iff.mpr hτ)).ne'
  rw [leftTranspResidual_def, div_eq_zero_iff, or_iff_left hden, svMin_eq_zero_iff_det_eq_zero,
    leftTransparent_eigenchannel_iff]
/-- Exact determinant equivalence `leftTranspResidual ℳ τ₀ = 0 ↔ det (t_{L→R} - τ₀ I) = 0`. -/
theorem leftTranspResidual_eq_zero_iff_det (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) {τ₀ : ℂ}
    (hτ : τ₀ ≠ 0) : leftTranspResidual ℳ τ₀ = 0 ↔ (tLR ℳ - τ₀ • 1).det = 0 :=
  (leftTranspResidual_eq_zero_iff ℳ hτ).trans (leftTransparent_eigenchannel_iff ℳ τ₀)
/-- Exact zero equivalence for `rightTranspResidual` (eigenchannel form) when `τ₀ ≠ 0`. -/
theorem rightTranspResidual_eq_zero_iff (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) {τ₀ : ℂ}
    (hτ : τ₀ ≠ 0) :
    rightTranspResidual ℳ τ₀ = 0 ↔ ∃ χR : ρAct → ℂ, χR ≠ 0 ∧ tRL ℳ *ᵥ χR = τ₀ • χR := by
  have hden : svMax (tRL ℳ) + ‖τ₀‖ ≠ 0 :=
    (add_pos_of_nonneg_of_pos (svMax_nonneg _) (norm_pos_iff.mpr hτ)).ne'
  rw [rightTranspResidual_def, div_eq_zero_iff, or_iff_left hden, svMin_eq_zero_iff_det_eq_zero,
    rightTransparent_eigenchannel_iff]
/-- Exact determinant equivalence `rightTranspResidual ℳ τ₀ = 0 ↔ det (t_{R→L} - τ₀ I) = 0`. -/
theorem rightTranspResidual_eq_zero_iff_det (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) {τ₀ : ℂ}
    (hτ : τ₀ ≠ 0) : rightTranspResidual ℳ τ₀ = 0 ↔ (tRL ℳ - τ₀ • 1).det = 0 :=
  (rightTranspResidual_eq_zero_iff ℳ hτ).trans (rightTransparent_eigenchannel_iff ℳ τ₀)
/-- Exact modal null-space characterization of `leftInvisResidual ℳ τ₀ = 0`. -/
theorem leftInvisResidual_eq_zero_iff (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) (τ₀ : ℂ) :
    leftInvisResidual ℳ τ₀ = 0 ↔
      ∃ χ : ρAct → ℂ, χ ≠ 0 ∧ modalBlock₂₁ ℳ *ᵥ χ = 0 ∧ (modalBlock₁₁ ℳ - τ₀ • 1) *ᵥ χ = 0 := by
  rw [leftInvisResidual_eq_zero_iff_svMin, svMin_eq_zero_iff_exists_mulVec]
  exact exists_congr fun χ => and_congr_right fun _ => leftInvisMatrix_mulVec_eq_zero_iff ℳ τ₀ χ
/-- Scattering characterization of `leftInvisResidual ℳ τ₀ = 0` when `IsUnit ℳ₂₂`. -/
theorem leftInvisResidual_eq_zero_iff_scattering {ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ}
    (h22 : IsUnit (modalBlock₂₂ ℳ)) (τ₀ : ℂ) :
    leftInvisResidual ℳ τ₀ = 0 ↔
      ∃ χ : ρAct → ℂ, χ ≠ 0 ∧ rL ℳ *ᵥ χ = 0 ∧ (tLR ℳ - τ₀ • 1) *ᵥ χ = 0 := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp h22
  rw [leftInvisResidual_eq_zero_iff]
  refine exists_congr fun χ => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨h21, h11⟩; refine ⟨?_, ?_⟩
    · rw [rL_def, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, h21, Matrix.mulVec_zero,
        neg_zero]
    · rw [Matrix.sub_mulVec, tLR_def, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, h21, Matrix.mulVec_zero, Matrix.mulVec_zero, sub_zero,
        ← Matrix.sub_mulVec, h11]
  · rintro ⟨hrL, htLR⟩
    have h21 : modalBlock₂₁ ℳ *ᵥ χ = 0 := by
      have h0 : (modalBlock₂₂ ℳ)⁻¹ *ᵥ (modalBlock₂₁ ℳ *ᵥ χ) = 0 := by
        rw [Matrix.mulVec_mulVec, ← neg_eq_zero, ← Matrix.neg_mulVec, ← rL_def, hrL]
      calc modalBlock₂₁ ℳ *ᵥ χ
          = (modalBlock₂₂ ℳ * (modalBlock₂₂ ℳ)⁻¹) *ᵥ (modalBlock₂₁ ℳ *ᵥ χ) := by
              rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
        _ = modalBlock₂₂ ℳ *ᵥ ((modalBlock₂₂ ℳ)⁻¹ *ᵥ (modalBlock₂₁ ℳ *ᵥ χ)) :=
              (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    have h11 : (modalBlock₁₁ ℳ - τ₀ • 1) *ᵥ χ = 0 := by
      rwa [Matrix.sub_mulVec, tLR_def, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, h21, Matrix.mulVec_zero, Matrix.mulVec_zero, sub_zero,
        ← Matrix.sub_mulVec] at htLR
    exact ⟨h21, h11⟩
/-- Exact modal null-space characterization of `rightInvisResidual ℳ τ₀ = 0`. -/
theorem rightInvisResidual_eq_zero_iff (ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ) (τ₀ : ℂ) :
    rightInvisResidual ℳ τ₀ = 0 ↔ ∃ ηL : ρAct → ℂ, ηL ≠ 0 ∧ modalBlock₁₂ ℳ *ᵥ ηL = 0 ∧
      (modalBlock₂₂ ℳ - τ₀⁻¹ • 1) *ᵥ ηL = 0 := by
  rw [rightInvisResidual_eq_zero_iff_svMin, svMin_eq_zero_iff_exists_mulVec]
  exact exists_congr fun ηL => and_congr_right fun _ => rightInvisMatrix_mulVec_eq_zero_iff ℳ τ₀ ηL
/-- Scattering characterization of `rightInvisResidual ℳ τ₀ = 0` when `IsUnit ℳ₂₂`, `τ₀ ≠ 0`. -/
theorem rightInvisResidual_eq_zero_iff_scattering {ℳ : Matrix (ρAct ⊕ ρAct) (ρAct ⊕ ρAct) ℂ}
    (h22 : IsUnit (modalBlock₂₂ ℳ)) {τ₀ : ℂ} (hτ : τ₀ ≠ 0) :
    rightInvisResidual ℳ τ₀ = 0 ↔
      ∃ χR : ρAct → ℂ, χR ≠ 0 ∧ rR ℳ *ᵥ χR = 0 ∧ (tRL ℳ - τ₀ • 1) *ᵥ χR = 0 := by
  have hcorr := rightInvis_incident_correspondence h22 hτ
  rw [rightInvisResidual_eq_zero_iff]
  refine ⟨fun ⟨ηL, hne, h12, h22eq⟩ => ?_, fun ⟨χR, hne, hrR0, htRL0⟩ => ?_⟩
  · obtain ⟨hχR_ne, _, _, hrR0, htRL0⟩ :=
      hcorr.1 ηL hne ((rightInvisMatrix_mulVec_eq_zero_iff ℳ τ₀ ηL).mpr ⟨h12, h22eq⟩)
    exact ⟨modalBlock₂₂ ℳ *ᵥ ηL, hχR_ne, hrR0, htRL0⟩
  · obtain ⟨hη_ne, _, _, hR⟩ := hcorr.2 χR hne hrR0 htRL0
    rw [rightInvisMatrix_mulVec_eq_zero_iff] at hR; exact ⟨tRL ℳ *ᵥ χR, hη_ne, hR.1, hR.2⟩
end TransportResiduals

/-- Counterexample: separate zeros `det r_L = 0 ∧ det (t_{L→R} - τ₀ I) = 0` do NOT force
`leftInvisResidual ℳ τ₀ = 0`. -/
theorem exists_fin2_separate_zeros_pos_leftInvisResidual (τ₀ : ℂ) :
    ∃ ℳ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ,
      IsUnit (modalBlock₂₂ ℳ) ∧ (rL ℳ).det = 0 ∧ (tLR ℳ - τ₀ • 1).det = 0 ∧
        0 < leftInvisResidual ℳ τ₀ := by
  obtain ⟨ℳ, h22, hdet21, hdet_tLR, _, hnot⟩ := exists_fin2_separate_zeros_not_leftInvisible τ₀
  have hdet_rL : (rL ℳ).det = 0 := by
    rw [rL_def, Matrix.det_neg, Matrix.det_mul, hdet21, mul_zero, mul_zero]
  exact ⟨ℳ, h22, hdet_rL, hdet_tLR, lt_of_le_of_ne (leftInvisResidual_nonneg ℳ τ₀)
    fun h0 => hnot ((leftInvisResidual_eq_zero_iff ℳ τ₀).mp h0.symm)⟩
/-- Counterexample: unit transmitted intensity `∑ i, ‖(t_{L→R} χ) i‖² = 1` with `r_L χ = 0` does
NOT imply strict transparency `(t_{L→R} - τ₀ I) χ = 0` or `leftInvisResidual ℳ τ₀ = 0`. -/
theorem exists_fin2_unitTransmitted_pos_leftInvisResidual (τ₀ : ℂ) :
    ∃ (ℳ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (χ : Fin 2 → ℂ),
      IsUnit (modalBlock₂₂ ℳ) ∧ (∑ i : Fin 2, ‖χ i‖ ^ 2 = 1) ∧ rL ℳ *ᵥ χ = 0 ∧
        (∑ i : Fin 2, ‖(tLR ℳ *ᵥ χ) i‖ ^ 2 = 1) ∧ (tLR ℳ - τ₀ • 1) *ᵥ χ ≠ 0 ∧
        0 < leftInvisResidual ℳ τ₀ := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
  let B : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![0, 1]
  let ℳ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ := fromBlocks A 0 B 1
  let χ : Fin 2 → ℂ := ![1, 0]
  have h22 : IsUnit (modalBlock₂₂ ℳ) := by
    rw [modalBlock₂₂_def, toBlocks_fromBlocks₂₂]; exact isUnit_one
  have hrL_mat : rL ℳ = -B := by
    rw [rL_def, modalBlock₂₂_def, modalBlock₂₁_def, toBlocks_fromBlocks₂₂, toBlocks_fromBlocks₂₁,
      inv_one, Matrix.one_mul]
  have htLR_mat : tLR ℳ = A := by
    rw [tLR_def, modalBlock₁₁_def, modalBlock₁₂_def, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
      Matrix.zero_mul, Matrix.zero_mul, sub_zero]
  have hrL_χ : rL ℳ *ᵥ χ = 0 := by
    rw [hrL_mat, Matrix.neg_mulVec]; ext i; fin_cases i <;> simp [B, χ, Matrix.mulVec_diagonal]
  have htLR_χ : tLR ℳ *ᵥ χ = ![0, 1] := by
    rw [htLR_mat]; ext i; fin_cases i <;> simp [A, χ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hnot_transp : (tLR ℳ - τ₀ • 1) *ᵥ χ ≠ 0 := by
    intro h0; have h1 := congrFun h0 1
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, htLR_χ, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1; simp [χ] at h1
  have hpos : 0 < leftInvisResidual ℳ τ₀ := by
    refine lt_of_le_of_ne (leftInvisResidual_nonneg ℳ τ₀) fun h0 => ?_
    obtain ⟨v, hvne, h21, h11⟩ := (leftInvisResidual_eq_zero_iff ℳ τ₀).mp h0.symm
    have hv1 : v 1 = 0 := by
      rw [modalBlock₂₁_def, toBlocks_fromBlocks₂₁] at h21
      simpa [B, Matrix.mulVec_diagonal] using congrFun h21 1
    have hv0 : v 0 = 0 := by
      rw [modalBlock₁₁_def, toBlocks_fromBlocks₁₁, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec] at h11
      have h1' := congrFun h11 1
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, A] at h1'; simpa [hv1] using h1'
    exact hvne (funext fun i => by fin_cases i <;> assumption)
  exact ⟨ℳ, χ, h22, by simp [χ, Fin.sum_univ_two], hrL_χ,
    by rw [htLR_χ]; simp [Fin.sum_univ_two], hnot_transp, hpos⟩
end SVDResiduals

/-! ### Bloch vector `S[u]` and spin fidelity `F_spin` -/

section BlochAndFidelity
/-- Normalized pure-spinor Bloch vector `S[u] = (uᴴ σ u) / (uᴴ u) ∈ ℝ³` indexed by `(x, y, z)`. -/
noncomputable def blochVec (u : Fin 2 → ℂ) : Fin 3 → ℝ := fun μ =>
  (star u ⬝ᵥ (pauliMat (match μ with | 0 => .x | 1 => .y | 2 => .z) *ᵥ u)).re / (star u ⬝ᵥ u).re
/-- Definitional equation for `blochVec`. -/
theorem blochVec_def (u : Fin 2 → ℂ) : blochVec u = fun μ : Fin 3 =>
    (star u ⬝ᵥ (pauliMat (match μ with | 0 => .x | 1 => .y | 2 => .z) *ᵥ u)).re /
      (star u ⬝ᵥ u).re := by unfold blochVec; rfl
/-- Component application formula for `blochVec`. -/
@[simp]
theorem blochVec_apply (u : Fin 2 → ℂ) (μ : Fin 3) : blochVec u μ =
    (star u ⬝ᵥ (pauliMat (match μ with | 0 => .x | 1 => .y | 2 => .z) *ᵥ u)).re /
      (star u ⬝ᵥ u).re := by unfold blochVec; rfl
/-- Spin fidelity `F_spin(u, v) = |⟨u | v⟩|² / (⟨u | u⟩ ⟨v | v⟩)` between two spinors. -/
noncomputable def spinFidelity (u v : Fin 2 → ℂ) : ℝ :=
  ‖star u ⬝ᵥ v‖ ^ 2 / ((star u ⬝ᵥ u).re * (star v ⬝ᵥ v).re)
/-- Definitional equation for `spinFidelity`. -/
theorem spinFidelity_def (u v : Fin 2 → ℂ) :
    spinFidelity u v = ‖star u ⬝ᵥ v‖ ^ 2 / ((star u ⬝ᵥ u).re * (star v ⬝ᵥ v).re) := by
  unfold spinFidelity; rfl
/-- Explicit squared-norm formula `(uᴴ u).re = ‖u₀‖² + ‖u₁‖²`. -/
theorem star_dotProduct_self_re (u : Fin 2 → ℂ) : (star u ⬝ᵥ u).re = ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 := by
  have hc : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 := fun z => by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp only [dotProduct, Fin.sum_univ_two, Complex.add_re, Pi.star_apply, hc]
/-- Positivity characterization `0 < (uᴴ u).re ↔ u ≠ 0`. -/
theorem star_dotProduct_self_re_pos_iff (u : Fin 2 → ℂ) : 0 < (star u ⬝ᵥ u).re ↔ u ≠ 0 := by
  rw [star_dotProduct_self_re]; refine ⟨fun h h0 => by subst h0; simp at h, fun h => ?_⟩
  by_contra hle; have hle' := not_lt.mp hle
  have h0 : ‖u 0‖ = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖u 0‖, sq_nonneg ‖u 1‖])
  have h1 : ‖u 1‖ = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖u 0‖, sq_nonneg ‖u 1‖])
  exact h (funext fun i => by fin_cases i <;> exact norm_eq_zero.mp (by assumption))
/-- Evaluation of `blochVec u` on a `SpinAxis` coordinate `μ.toFin3`. -/
theorem blochVec_toFin3 (u : Fin 2 → ℂ) (μ : SpinAxis) :
    blochVec u μ.toFin3 = (star u ⬝ᵥ (pauliMat μ *ᵥ u)).re / (star u ⬝ᵥ u).re := by
  cases μ <;> simp [blochVec_apply]
/-- Explicit `S_x` component of `blochVec u`. -/
theorem blochVec_zero_apply (u : Fin 2 → ℂ) :
    blochVec u 0 = 2 * (star (u 0) * u 1).re / (‖u 0‖ ^ 2 + ‖u 1‖ ^ 2) := by
  have hnum : (star u ⬝ᵥ (pauliMat .x *ᵥ u)).re = 2 * (star (u 0) * u 1).re := by
    rw [pauliMat_x]; simp [mulVec, dotProduct, Fin.sum_univ_two, Complex.mul_re]; ring
  rw [blochVec_apply]; dsimp only; rw [hnum, star_dotProduct_self_re]
/-- Explicit `S_y` component of `blochVec u`. -/
theorem blochVec_one_apply (u : Fin 2 → ℂ) :
    blochVec u 1 = 2 * (star (u 0) * u 1).im / (‖u 0‖ ^ 2 + ‖u 1‖ ^ 2) := by
  have hnum : (star u ⬝ᵥ (pauliMat .y *ᵥ u)).re = 2 * (star (u 0) * u 1).im := by
    rw [pauliMat_y]; simp [mulVec, dotProduct, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im]
    ring
  rw [blochVec_apply]; dsimp only; rw [hnum, star_dotProduct_self_re]
/-- Explicit `S_z` component of `blochVec u`. -/
theorem blochVec_two_apply (u : Fin 2 → ℂ) :
    blochVec u 2 = (‖u 0‖ ^ 2 - ‖u 1‖ ^ 2) / (‖u 0‖ ^ 2 + ‖u 1‖ ^ 2) := by
  have hc : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 := fun z => by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hnum : (star u ⬝ᵥ (pauliMat .z *ᵥ u)).re = ‖u 0‖ ^ 2 - ‖u 1‖ ^ 2 := by
    rw [pauliMat_z]
    simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.star_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero, zero_add, mul_neg,
      neg_mul, Complex.add_re, Complex.neg_re, hc]; ring
  rw [blochVec_apply]; dsimp only; rw [hnum, star_dotProduct_self_re]
/-- Exact coordinate match between `blochVec` `(S_x, S_y, S_z)` and `Matrix.blochMap`
`(S_z, S_x, S_y)` on unit vectors in `EuclideanSpace ℂ (Fin 2)`. -/
theorem blochVec_eq_blochMap {u : EuclideanSpace ℂ (Fin 2)} (hu : ‖u‖ = 1) :
    blochVec u.ofLp 0 = Matrix.blochMap u 1 ∧ blochVec u.ofLp 1 = Matrix.blochMap u 2 ∧
      blochVec u.ofLp 2 = Matrix.blochMap u 0 := by
  have hden : ‖u.ofLp 0‖ ^ 2 + ‖u.ofLp 1‖ ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq u; rw [hu, one_pow, Fin.sum_univ_two] at h; exact h.symm
  refine ⟨?_, ?_, ?_⟩
  · rw [blochVec_zero_apply, hden, div_one, Matrix.blochMap_def]; rfl
  · rw [blochVec_one_apply, hden, div_one, Matrix.blochMap_def]; rfl
  · rw [blochVec_two_apply, hden, div_one, Matrix.blochMap_def]; rfl
/-- Projective invariance `blochVec (c • u) = blochVec u` for every nonzero `c : ℂ`. -/
theorem blochVec_smul {c : ℂ} (hc : c ≠ 0) (u : Fin 2 → ℂ) : blochVec (c • u) = blochVec u := by
  have hcc : 0 < ‖c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc)
  have hcs : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hstar_mul : star (c * u 0) * (c * u 1) = ((‖c‖ ^ 2 : ℝ) : ℂ) * (star (u 0) * u 1) := by
    rw [star_mul, ← hcs]; ring
  ext i; fin_cases i
  · change blochVec (c • u) 0 = blochVec u 0; rw [blochVec_zero_apply, blochVec_zero_apply]
    simp only [Pi.smul_apply, smul_eq_mul, hstar_mul, Complex.re_ofReal_mul, norm_mul, mul_pow]
    field_simp [hcc.ne']
  · change blochVec (c • u) 1 = blochVec u 1; rw [blochVec_one_apply, blochVec_one_apply]
    simp only [Pi.smul_apply, smul_eq_mul, hstar_mul, Complex.im_ofReal_mul, norm_mul, mul_pow]
    field_simp [hcc.ne']
  · change blochVec (c • u) 2 = blochVec u 2; rw [blochVec_two_apply, blochVec_two_apply]
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]; field_simp [hcc.ne']
/-- Sign-flip invariance `blochVec (-u) = blochVec u`. -/
theorem blochVec_neg (u : Fin 2 → ℂ) : blochVec (-u) = blochVec u := by
  simpa using blochVec_smul (by norm_num : (-1 : ℂ) ≠ 0) u
private theorem blochVec_eq_normalized_blochMap {u : Fin 2 → ℂ} (hu : u ≠ 0) :
    let eu := WithLp.toLp 2 u; let u₁ : EuclideanSpace ℂ (Fin 2) := (‖eu‖ : ℂ)⁻¹ • eu
    ‖u₁‖ = 1 ∧ blochVec u 0 = Matrix.blochMap u₁ 1 ∧ blochVec u 1 = Matrix.blochMap u₁ 2 ∧
      blochVec u 2 = Matrix.blochMap u₁ 0 := by
  intro eu u₁
  have hn_pos : 0 < ‖eu‖ := norm_pos_iff.mpr fun h0 => hu (congrArg WithLp.ofLp h0)
  have hc_ne : (‖eu‖ : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne')
  have hu₁ : ‖u₁‖ = 1 := by
    dsimp [u₁]; rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hn_pos.le,
      inv_mul_cancel₀ hn_pos.ne']
  obtain ⟨h0, h1, h2⟩ := blochVec_eq_blochMap hu₁
  have hsmul : blochVec u₁.ofLp = blochVec u := blochVec_smul hc_ne u
  exact ⟨hu₁, hsmul ▸ h0, hsmul ▸ h1, hsmul ▸ h2⟩
/-- Pure-spinor Bloch-sphere identity: `S[u] · S[u] = 1` for every nonzero `u : Fin 2 → ℂ`. -/
theorem blochVec_dot_self {u : Fin 2 → ℂ} (hu : u ≠ 0) : blochVec u ⬝ᵥ blochVec u = 1 := by
  obtain ⟨hu₁, h0, h1, h2⟩ := blochVec_eq_normalized_blochMap hu
  have hnorm := Matrix.norm_sq_blochMap ((‖WithLp.toLp 2 u‖ : ℂ)⁻¹ • WithLp.toLp 2 u)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hu₁, one_pow] at hnorm
  simp only [Real.norm_eq_abs, sq_abs] at hnorm
  rw [dotProduct, Fin.sum_univ_three, h0, h1, h2]; linarith [hnorm]
/-- Two nonzero spinors share the same Bloch vector iff they differ by a nonzero complex scalar. -/
theorem blochVec_eq_iff {u v : Fin 2 → ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    blochVec u = blochVec v ↔ ∃ c : ℂ, c ≠ 0 ∧ v = c • u := by
  refine ⟨fun heq => ?_, fun ⟨c, hc, hvc⟩ => by rw [hvc, blochVec_smul hc]⟩
  let eu := WithLp.toLp 2 u; let ev := WithLp.toLp 2 v
  let u₁ : EuclideanSpace ℂ (Fin 2) := (‖eu‖ : ℂ)⁻¹ • eu
  let v₁ : EuclideanSpace ℂ (Fin 2) := (‖ev‖ : ℂ)⁻¹ • ev
  obtain ⟨hu₁, hu0, hu1, hu2⟩ := blochVec_eq_normalized_blochMap hu
  obtain ⟨hv₁, hv0, hv1, hv2⟩ := blochVec_eq_normalized_blochMap hv
  have hmap : Matrix.blochMap u₁ = Matrix.blochMap v₁ := by
    ext i; fin_cases i
    · exact hu2.symm.trans ((congrFun heq 2).trans hv2)
    · exact hu0.symm.trans ((congrFun heq 0).trans hv0)
    · exact hu1.symm.trans ((congrFun heq 1).trans hv1)
  obtain ⟨c, hc, hvc⟩ := (Matrix.blochMap_eq_iff_exists_norm_one hu₁ hv₁).mp hmap
  have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)
  have hnu : (‖eu‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr fun h0 => hu (congrArg WithLp.ofLp h0))
  have hnv : (‖ev‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr fun h0 => hv (congrArg WithLp.ofLp h0))
  refine ⟨(‖ev‖ : ℂ) * c * (‖eu‖ : ℂ)⁻¹, mul_ne_zero (mul_ne_zero hnv hc_ne) (inv_ne_zero hnu), ?_⟩
  have hvec : (‖ev‖ : ℂ)⁻¹ • v = c • ((‖eu‖ : ℂ)⁻¹ • u) := congrArg WithLp.ofLp hvc
  calc v = (‖ev‖ : ℂ) • ((‖ev‖ : ℂ)⁻¹ • v) := by rw [smul_smul, mul_inv_cancel₀ hnv, one_smul]
    _ = (‖ev‖ : ℂ) • (c • ((‖eu‖ : ℂ)⁻¹ • u)) := by rw [hvec]
    _ = ((‖ev‖ : ℂ) * c * (‖eu‖ : ℂ)⁻¹) • u := by simp only [smul_smul, mul_assoc]
/-- Spin fidelity is always nonnegative. -/
theorem spinFidelity_nonneg (u v : Fin 2 → ℂ) : 0 ≤ spinFidelity u v := by
  rw [spinFidelity_def]; exact div_nonneg (sq_nonneg _) (mul_nonneg
    (by rw [star_dotProduct_self_re]; positivity) (by rw [star_dotProduct_self_re]; positivity))
/-- Exact Bloch-sphere inner-product identity `F_spin(u, v) = (1 + S[u] · S[v]) / 2`. -/
theorem spinFidelity_eq_one_add_dot_div_two {u v : Fin 2 → ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    spinFidelity u v = (1 + blochVec u ⬝ᵥ blochVec v) / 2 := by
  have hdu_pos : 0 < ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 := by
    rw [← star_dotProduct_self_re]; exact (star_dotProduct_self_re_pos_iff u).mpr hu
  have hdv_pos : 0 < ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
    rw [← star_dotProduct_self_re]; exact (star_dotProduct_self_re_pos_iff v).mpr hv
  have hnorm_sq : ‖star u ⬝ᵥ v‖ ^ 2 = ‖u 0‖ ^ 2 * ‖v 0‖ ^ 2 + ‖u 1‖ ^ 2 * ‖v 1‖ ^ 2 +
      2 * ((star (u 0) * u 1).re * (star (v 0) * v 1).re +
        (star (u 0) * u 1).im * (star (v 0) * v 1).im) := by
    have hz : star u ⬝ᵥ v = star (u 0) * v 0 + star (u 1) * v 1 := by
      simp [dotProduct, Fin.sum_univ_two]
    rw [hz, ← Complex.normSq_eq_norm_sq, Complex.normSq_add]
    simp only [Complex.normSq_eq_norm_sq, norm_mul, norm_star, mul_pow, ← Complex.star_def]
    have hre : (star (u 0) * v 0 * star (star (u 1) * v 1)).re =
        (star (u 0) * u 1).re * (star (v 0) * v 1).re +
          (star (u 0) * u 1).im * (star (v 0) * v 1).im := by
      simp [Complex.mul_re, Complex.mul_im]; ring
    rw [hre]
  rw [spinFidelity_def, star_dotProduct_self_re, star_dotProduct_self_re, hnorm_sq, dotProduct,
    Fin.sum_univ_three]
  simp only [blochVec_zero_apply, blochVec_one_apply, blochVec_two_apply]
  field_simp [hdu_pos.ne', hdv_pos.ne']; ring
/-- Spin fidelity never exceeds `1`. -/
theorem spinFidelity_le_one (u v : Fin 2 → ℂ) : spinFidelity u v ≤ 1 := by
  by_cases hu : u = 0
  · subst hu; simp [spinFidelity_def]
  · by_cases hv : v = 0
    · subst hv; simp [spinFidelity_def]
    · have hsq : 0 ≤ (blochVec u - blochVec v) ⬝ᵥ (blochVec u - blochVec v) :=
        Finset.sum_nonneg fun i _ => mul_self_nonneg _
      have hexp : (blochVec u - blochVec v) ⬝ᵥ (blochVec u - blochVec v) =
          2 - 2 * (blochVec u ⬝ᵥ blochVec v) := by
        rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, blochVec_dot_self hu,
          blochVec_dot_self hv, dotProduct_comm (blochVec v)]; ring
      rw [spinFidelity_eq_one_add_dot_div_two hu hv]; linarith
/-- Unit spin fidelity `F_spin(u, v) = 1` holds iff `S[u] = S[v]` for nonzero spinors. -/
theorem spinFidelity_eq_one_iff {u v : Fin 2 → ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    spinFidelity u v = 1 ↔ blochVec u = blochVec v := by
  rw [spinFidelity_eq_one_add_dot_div_two hu hv]
  refine ⟨fun h1 => ?_, fun heq => by rw [heq, blochVec_dot_self hv]; norm_num⟩
  have hdot : blochVec u ⬝ᵥ blochVec v = 1 := by linarith
  have hzero : (blochVec u - blochVec v) ⬝ᵥ (blochVec u - blochVec v) = 0 := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, blochVec_dot_self hu,
      blochVec_dot_self hv, dotProduct_comm (blochVec v), hdot]; ring
  ext i
  exact sub_eq_zero.mp (mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
    mul_self_nonneg (blochVec u j - blochVec v j)).mp hzero i (Finset.mem_univ i)))
/-- Unit spin fidelity `F_spin(u, v) = 1` holds iff `v = c • u` for some `c ≠ 0`. -/
theorem spinFidelity_eq_one_iff_exists_smul {u v : Fin 2 → ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    spinFidelity u v = 1 ↔ ∃ c : ℂ, c ≠ 0 ∧ v = c • u :=
  (spinFidelity_eq_one_iff hu hv).trans (blochVec_eq_iff hu hv)
/-- Vanishing spin fidelity `F_spin(u, v) = 0` means antipodal Bloch vectors `S[v] = -S[u]`. -/
theorem spinFidelity_eq_zero_iff {u v : Fin 2 → ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    spinFidelity u v = 0 ↔ blochVec v = -blochVec u := by
  rw [spinFidelity_eq_one_add_dot_div_two hu hv]
  refine ⟨fun h0 => ?_, fun heq => by rw [heq, dotProduct_neg, blochVec_dot_self hu]; norm_num⟩
  have hdot : blochVec u ⬝ᵥ blochVec v = -1 := by linarith
  have hzero : (blochVec v + blochVec u) ⬝ᵥ (blochVec v + blochVec u) = 0 := by
    rw [add_dotProduct, dotProduct_add, dotProduct_add, blochVec_dot_self hu,
      blochVec_dot_self hv, dotProduct_comm (blochVec v), hdot]; ring
  ext i
  exact eq_neg_of_add_eq_zero_left (mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    fun j _ => mul_self_nonneg (blochVec v j + blochVec u j)).mp hzero i (Finset.mem_univ i)))
/-- Every nonzero eigenstate of `σ_μ` with eigenvalue `spinSign s` has Bloch vector
`spinSign s • e_μ` aligned with the gauge axis `μ`. -/
theorem blochVec_of_pauliMat_eigenvector {μ : SpinAxis} {s : Bool} {u : Fin 2 → ℂ}
    (hu : u ≠ 0) (heig : pauliMat μ *ᵥ u = ((spinSign s : ℝ) : ℂ) • u) :
    blochVec u = spinSign s • μ.unitVec := by
  have hden_pos : 0 < (star u ⬝ᵥ u).re := (star_dotProduct_self_re_pos_iff u).mpr hu
  have heig_star : star u ᵥ* pauliMat μ = ((spinSign s : ℝ) : ℂ) • star u := by
    have hmul : star u ᵥ* (pauliMat μ)ᴴ = star (pauliMat μ *ᵥ u) := by
      ext j; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, conjTranspose_apply, mul_comm]
    rw [pauliMat_conjTranspose, heig] at hmul; rw [hmul]; ext j; simp [Complex.conj_ofReal]
  ext i; let ν : SpinAxis := match i with | 0 => .x | 1 => .y | 2 => .z
  have hν : ν.toFin3 = i := by fin_cases i <;> simp [ν]
  by_cases hμν : ν = μ
  · subst hμν; rw [blochVec_apply]
    change (star u ⬝ᵥ (pauliMat ν *ᵥ u)).re / (star u ⬝ᵥ u).re = (spinSign s • ν.unitVec) i
    rw [heig, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul,
      mul_div_cancel_right₀ _ hden_pos.ne']
    simp [SpinAxis.unitVec_apply, hν]
  · have h0 : star u ⬝ᵥ ((pauliMat ν * pauliMat μ + pauliMat μ * pauliMat ν) *ᵥ u) = 0 := by
      rw [pauliMat_anticomm hμν, Matrix.zero_mulVec, dotProduct_zero]
    have h1 : star u ⬝ᵥ ((pauliMat ν * pauliMat μ) *ᵥ u) =
        ((spinSign s : ℝ) : ℂ) * (star u ⬝ᵥ (pauliMat ν *ᵥ u)) := by
      rw [← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    have h2 : star u ⬝ᵥ ((pauliMat μ * pauliMat ν) *ᵥ u) =
        ((spinSign s : ℝ) : ℂ) * (star u ⬝ᵥ (pauliMat ν *ᵥ u)) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, heig_star, smul_dotProduct, smul_eq_mul]
    rw [Matrix.add_mulVec, dotProduct_add, h1, h2] at h0
    have hcoef : (2 : ℂ) * ((spinSign s : ℝ) : ℂ) ≠ 0 := by cases s <;> simp
    have hval : star u ⬝ᵥ (pauliMat ν *ᵥ u) = 0 :=
      (mul_eq_zero.mp (show (2 * ((spinSign s : ℝ) : ℂ)) * (star u ⬝ᵥ (pauliMat ν *ᵥ u)) = 0 by
        linear_combination h0)).resolve_left hcoef
    have hne : i ≠ μ.toFin3 := fun heq => hμν (SpinAxis.toFin3_injective (hν.trans heq))
    rw [blochVec_apply]; change (star u ⬝ᵥ (pauliMat ν *ᵥ u)).re / (star u ⬝ᵥ u).re = _
    simp [hval, SpinAxis.unitVec_apply, hne]
/-- The spin-sector basis state `|s⟩_μ` has Bloch vector `spinSign s • e_μ`. -/
theorem blochVec_spinBasisVec (μ : SpinAxis) (s : Bool) :
    blochVec (spinBasisVec μ s) = spinSign s • μ.unitVec := by
  have hne : spinBasisVec μ s ≠ 0 := fun h0 => by
    have h1 := spinBasisVec_orthonormal μ s s; rw [h0] at h1; simp at h1
  exact blochVec_of_pauliMat_eigenvector hne (pauliMat_mulVec_spinBasisVec μ s)
/-- Strict left transparency preserves spin polarization (`S_out = S_in`) and unit spin fidelity. -/
theorem leftTransparent_spin_preserved (ℳ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) {τ₀ : ℂ}
    (hτ : τ₀ ≠ 0) {χ : Fin 2 → ℂ} (hχ : χ ≠ 0) (htr : (tLR ℳ - τ₀ • 1) *ᵥ χ = 0) :
    blochVec (tLR ℳ *ᵥ χ) = blochVec χ ∧ spinFidelity χ (tLR ℳ *ᵥ χ) = 1 := by
  have hmul : tLR ℳ *ᵥ χ = τ₀ • χ := by
    rwa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at htr
  exact ⟨by rw [hmul, blochVec_smul hτ],
    (spinFidelity_eq_one_iff_exists_smul hχ (by rw [hmul]; exact smul_ne_zero hτ hχ)).mpr
      ⟨τ₀, hτ, hmul⟩⟩
/-- Strict right transparency preserves spin polarization (`S_out = S_in`) and unit spin
fidelity. -/
theorem rightTransparent_spin_preserved (ℳ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) {τ₀ : ℂ}
    (hτ : τ₀ ≠ 0) {χ : Fin 2 → ℂ} (hχ : χ ≠ 0) (htr : (tRL ℳ - τ₀ • 1) *ᵥ χ = 0) :
    blochVec (tRL ℳ *ᵥ χ) = blochVec χ ∧ spinFidelity χ (tRL ℳ *ᵥ χ) = 1 := by
  have hmul : tRL ℳ *ᵥ χ = τ₀ • χ := by
    rwa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at htr
  exact ⟨by rw [hmul, blochVec_smul hτ],
    (spinFidelity_eq_one_iff_exists_smul hχ (by rw [hmul]; exact smul_ne_zero hτ hχ)).mpr
      ⟨τ₀, hτ, hmul⟩⟩
end BlochAndFidelity

end Papers.arxiv_2610_40317
