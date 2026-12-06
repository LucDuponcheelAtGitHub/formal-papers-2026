module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wai-Keong Mok, Tobias Haug, Wen Wei Ho,
   John Preskill, "Nature is stingy: Universality of Scrooge ensembles in quantum many-body
   systems", arXiv:2601.00266 (v3), https://arxiv.org/abs/2601.00266, DOI:
   https://doi.org/10.1103/tb52-jxmx. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.UnitaryDesign.HaarSphereMoment
public import Papers.arxiv_2601_00266.Defs
public import Papers.arxiv_2601_00266.UniformPhaseDesign

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Compiling Counterexample for `arXiv:2601.00266v3` Statement Discrepancy

Formal counterexample on canonical matrix, unitary-group, sphere, and phase-torus carriers for
the remaining App. D.2 statement discrepancy in `arXiv:2601.00266v3` (`main_v8.tex`; see also
`NegativeMoments.lean` for `counterexample_neg_mom_bounds_fin6` on Appendix B
`lemma:neg_mom_bounds`, lines 1295–1305):

* **Omitted proxy variance term in the temporal/random-phase projected-ensemble bound**
  (Sec. III.B.2 / App. D.2, `main_v8.tex` lines 519–521,
  2045–2119, specifically lines 2070–2074): for `U = I_{D_A} ⊗ DFT_{D_B}` and
  `ψ₀ = |+⟩_A ⊗ |0⟩_B`, `deltaBeta U ψ₀ = D_A⁻¹` and `∑_z ⟨z|σ_B|z⟩ ‖σ̂_{A|z}‖_2 = D_A^{-1/2}`
  both vanish as `D_A → ∞`, while the expected trace norm at `k = 1` equals `2 (1 - D_A⁻¹) ≥ 1`.

## Main declarations
- `traceNorm_tensorPower_pureState_sub_haarStateMoment`: exact trace-norm identity
  `‖(|u⟩⟨u|)^{⊗ k} - ρ_Haar^{(k)}‖_1 = 2 (1 - D_k⁻¹)` for any unit vector `u`.
- `deltaBeta`, `deltaBeta_def`: the diagonal-ensemble fourth-moment parameter `\Delta_\beta`.
- `counterexample_prop_scrooge_from_temporal`: arbitrary-constant violation for `I ⊗ DFT` at
  `k = 1`.

## Source correspondence
`main_v8.tex` (`arXiv:2601.00266v3`): Sec. III.B.2
(Proposition 1, lines 519–521) and App. D.2 (lines 2045–2119, with
theorem statement at lines 2070–2085 and `\Delta_\beta` at line 2077).

## Formalization Notes
The App. D.2 discrepancy documented here is formalized as a compiling disproof on genuine
carriers satisfying the paper's standing assumptions; see `Papers/arxiv_2601_00266/README.md`
(`## Formalization Notes`).
-/

public section
noncomputable section

open MeasureTheory Metric
open scoped Matrix ComplexOrder MatrixOrder Kronecker

namespace Papers.arxiv_2601_00266

/-! ### 0. Shared algebraic and trace-norm helpers -/

section SharedHelpers

private lemma ofReal_nonneg_complex {r : ℝ} (hr : 0 ≤ r) : (0 : ℂ) ≤ (r : ℂ) :=
  Complex.nonneg_iff.mpr ⟨hr, rfl⟩

private lemma pureStateProjector_mul_self {d : Type*} [Fintype d] {u : d → ℂ}
    (hu : ∑ a : d, ‖u a‖ ^ 2 = 1) :
    pureStateProjector u * pureStateProjector u = pureStateProjector u := by
  ext i j
  simp only [Matrix.mul_apply, pureStateProjector_apply]
  calc ∑ l : d, u i * star (u l) * (u l * star (u j))
      = u i * (∑ l : d, ((‖u l‖ ^ 2 : ℝ) : ℂ)) * star (u j) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Complex.ofReal_pow, ← Complex.mul_conj' (u l), ← Complex.star_def]; ring
    _ = u i * star (u j) := by rw [← Complex.ofReal_sum, hu, Complex.ofReal_one, mul_one]

private lemma traceNorm_sub_of_posSemidef_mul_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {B C : Matrix n n ℂ} (hB : B.PosSemidef) (hC : C.PosSemidef) (hBC : B * C = 0) :
    traceNorm (B - C) = B.trace.re + C.trace.re := by
  have hCB : C * B = 0 := by
    have h := congrArg Matrix.conjTranspose hBC
    simpa [Matrix.conjTranspose_mul, hB.isHermitian.eq, hC.isHermitian.eq] using h
  have hsq : (B - C)ᴴ * (B - C) = (B + C) * (B + C) := by
    rw [Matrix.conjTranspose_sub, hB.isHermitian.eq, hC.isHermitian.eq, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      hBC, hCB, sub_zero, zero_sub, sub_neg_eq_add, add_zero, zero_add]
  have habs : CFC.abs (B - C) = B + C := by
    have hBC_sq_psd : ((B + C) * (B + C)).PosSemidef := by
      simpa [(hB.add hC).isHermitian.eq] using Matrix.posSemidef_conjTranspose_mul_self (B + C)
    have h1 := (CFC.sqrt_eq_iff ((B + C) * (B + C)) (B + C) hBC_sq_psd.nonneg
      (hB.add hC).nonneg).mpr rfl
    have h2 := (CFC.sqrt_eq_iff ((B + C) * (B + C)) (CFC.abs (B - C))
      (by rw [← hsq]; exact (Matrix.posSemidef_conjTranspose_mul_self (B - C)).nonneg)
      (CFC.abs_nonneg (B - C))).mpr (by rw [Matrix.abs_mul_self, hsq])
    exact h2.symm.trans h1
  rw [traceNorm_def, Matrix.schattenNorm_eq_re_trace_rpow 1 (B - C),
    CFC.rpow_one _ (CFC.abs_nonneg (B - C)), div_one, Real.rpow_one, habs]
  change (B + C).trace.re = B.trace.re + C.trace.re
  rw [Matrix.trace_add, Complex.add_re]

/-- Exact trace-norm distance between the `k`-fold tensor power of any normalized pure state and
the Haar `k`-th moment operator: `‖(|u⟩⟨u|)^{⊗ k} - ρ_Haar^{(k)}‖_1 = 2 (1 - D_k⁻¹)`. -/
theorem traceNorm_tensorPower_pureState_sub_haarStateMoment {d : Type*} [Fintype d]
    [DecidableEq d] [Nonempty d] {u : d → ℂ} (hu : ∑ a : d, ‖u a‖ ^ 2 = 1) (k : ℕ) :
    traceNorm (tensorPower k (pureStateProjector u) - Matrix.haarStateMoment d k) =
      2 * (1 - (Matrix.symSubspaceDim (Fintype.card d) k : ℝ)⁻¹) := by
  set P := tensorPower k (pureStateProjector u)
  set S := Matrix.symSubspaceProj d k
  set Dk : ℝ := (Matrix.symSubspaceDim (Fintype.card d) k : ℝ)
  have hDk_ge : (1 : ℝ) ≤ Dk :=
    Nat.one_le_cast.mpr (Matrix.symSubspaceDim_pos (Fintype.card_pos (α := d)) k)
  have hDk_pos : 0 < Dk := lt_of_lt_of_le zero_lt_one hDk_ge
  have hP_psd : P.PosSemidef := posSemidef_tensorPower k (posSemidef_pureStateProjector u)
  have hP_sq : P * P = P := by rw [tensorPower_mul, pureStateProjector_mul_self hu]
  have hS_herm : Sᴴ = S := Matrix.conjTranspose_symSubspaceProj k
  have hS_sq : S * S = S := Matrix.symSubspaceProj_mul_self k
  have hSP : S * P = P := symSubspaceProj_mul_tensorPower_pureState u k
  have hPS : P * S = P := by
    have h := congrArg Matrix.conjTranspose hSP
    simpa [Matrix.conjTranspose_mul, hP_psd.isHermitian.eq, hS_herm] using h
  have hSP_sub_psd : (S - P).PosSemidef := by
    have heq : S - P = (S - P)ᴴ * (S - P) := by
      rw [Matrix.conjTranspose_sub, hS_herm, hP_psd.isHermitian.eq,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hS_sq,
        hSP, hPS, hP_sq]; abel
    rw [heq]; exact Matrix.posSemidef_conjTranspose_mul_self (S - P)
  have hdecom : P - Matrix.haarStateMoment d k =
      ((1 - Dk⁻¹ : ℝ) : ℂ) • P - ((Dk⁻¹ : ℝ) : ℂ) • (S - P) := by
    rw [Matrix.haarStateMoment_def, smul_sub]
    ext I J; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_inv, Complex.ofReal_natCast, Dk]; ring
  have hB_psd : (((1 - Dk⁻¹ : ℝ) : ℂ) • P).PosSemidef :=
    hP_psd.smul (ofReal_nonneg_complex (sub_nonneg.mpr (inv_le_one_of_one_le₀ hDk_ge)))
  have hC_psd : (((Dk⁻¹ : ℝ) : ℂ) • (S - P)).PosSemidef :=
    hSP_sub_psd.smul (ofReal_nonneg_complex (inv_nonneg.mpr hDk_pos.le))
  have hBC : (((1 - Dk⁻¹ : ℝ) : ℂ) • P) * (((Dk⁻¹ : ℝ) : ℂ) • (S - P)) = 0 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_sub, hPS, hP_sq, sub_self, smul_zero,
      smul_zero]
  rw [hdecom, traceNorm_sub_of_posSemidef_mul_eq_zero hB_psd hC_psd hBC]
  have htrP : P.trace = 1 := by
    rw [trace_tensorPower, trace_pureStateProjector]
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_sum, hu, Complex.ofReal_one, one_pow]
  have htrS : S.trace = (Dk : ℂ) := by
    simpa [Dk, S] using Matrix.trace_symSubspaceProj (d := d) k
  simp only [Matrix.trace_smul, Matrix.trace_sub, htrP, htrS, smul_eq_mul, mul_one,
    Complex.ofReal_re, Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.ofReal_im,
    Complex.sub_im, Complex.one_im, sub_zero, mul_zero]
  field_simp [hDk_pos.ne']
  ring

end SharedHelpers

/-! ### 1. Product-state density helpers for Erratum 4 -/

section ProductStateHelpers

private def plusVec (D_B : ℕ) : Fin D_B → ℂ := fun _ ↦ ((Real.sqrt D_B : ℂ)⁻¹)

private lemma norm_sq_plusVec {D_B : ℕ} (hB : 1 ≤ D_B) :
    ∑ z : Fin D_B, ‖plusVec D_B z‖ ^ 2 = 1 := by
  have hB0 : (D_B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [plusVec, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hB0]

private def productStateDensity (D_A D_B : ℕ) :
    Matrix (Fin D_A × Fin D_B) (Fin D_A × Fin D_B) ℂ :=
  ((D_A : ℝ)⁻¹ • (1 : Matrix (Fin D_A) (Fin D_A) ℂ)) ⊗ₖ pureStateProjector (plusVec D_B)

private lemma posSemidef_scaled_one_kronecker_pureState {D_A D_B : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (hB : 1 ≤ D_B) :
    ((c • (1 : Matrix (Fin D_A) (Fin D_A) ℂ)) ⊗ₖ pureStateProjector (plusVec D_B)).PosSemidef := by
  set R : Matrix (Fin D_A × Fin D_B) (Fin D_A × Fin D_B) ℂ :=
    ((Real.sqrt c • (1 : Matrix (Fin D_A) (Fin D_A) ℂ)) ⊗ₖ pureStateProjector (plusVec D_B))
  have hR : Rᴴ * R =
      (c • (1 : Matrix (Fin D_A) (Fin D_A) ℂ)) ⊗ₖ pureStateProjector (plusVec D_B) := by
    dsimp only [R]
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      conjTranspose_pureStateProjector, pureStateProjector_mul_self (norm_sq_plusVec hB)]
    congr 1
    ext i j
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_trivial,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      Real.mul_self_sqrt hc]
  rw [← hR]; exact Matrix.posSemidef_conjTranspose_mul_self R

private lemma isDensityMatrix_productStateDensity {D_A D_B : ℕ} (hA : 1 ≤ D_A) (hB : 1 ≤ D_B) :
    (productStateDensity D_A D_B).IsDensityMatrix := by
  refine Matrix.isDensityMatrix_iff.mpr
    ⟨posSemidef_scaled_one_kronecker_pureState (by positivity) hB, ?_⟩
  rw [productStateDensity, Matrix.trace_kronecker, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), trace_pureStateProjector]
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_sum, norm_sq_plusVec hB, Complex.ofReal_one,
    one_mul]

private lemma partialTraceLeft_productStateDensity {D_A D_B : ℕ} (hA : 1 ≤ D_A) (_hB : 1 ≤ D_B)
    (z : Fin D_B) :
    (productStateDensity D_A D_B).partialTraceLeft z z = (D_B : ℂ)⁻¹ := by
  have hA0 : (D_A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [productStateDensity, Matrix.partialTraceLeft_kronecker, Matrix.smul_apply, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_natCast, inv_mul_cancel₀ hA0, one_smul, pureStateProjector_apply, plusVec,
    star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

private lemma normalizedCondMixedBlock_productStateDensity {D_A D_B : ℕ} (hA : 1 ≤ D_A)
    (hB : 1 ≤ D_B) (z : Fin D_B) :
    normalizedCondMixedBlock (productStateDensity D_A D_B) z =
      (D_A : ℝ)⁻¹ • (1 : Matrix (Fin D_A) (Fin D_A) ℂ) := by
  have hB0 : (D_B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext a a'
  rw [normalizedCondMixedBlock_def, partialTraceLeft_productStateDensity hA hB z, inv_inv,
    Matrix.smul_apply, condMixedBlock_apply, productStateDensity, Matrix.kroneckerMap_apply]
  dsimp only
  rw [pureStateProjector_apply, plusVec, star_inv₀, Complex.star_def, Complex.conj_ofReal,
    ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),
    Complex.ofReal_natCast, smul_eq_mul, ← mul_assoc, mul_comm (D_B : ℂ),
    mul_assoc, mul_inv_cancel₀ hB0, mul_one]

private lemma hsNorm_inv_card_smul_one {D_A : ℕ} (hA : 1 ≤ D_A) :
    hsNorm ((D_A : ℝ)⁻¹ • (1 : Matrix (Fin D_A) (Fin D_A) ℂ)) = (Real.sqrt D_A)⁻¹ := by
  have hA0 : (D_A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine (sq_eq_sq₀ (hsNorm_nonneg _) (by positivity)).mp ?_
  have hHerm : ((D_A : ℝ)⁻¹ • (1 : Matrix (Fin D_A) (Fin D_A) ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_trivial]
  rw [hsNorm_sq_of_isHermitian hHerm, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Complex.real_smul,
    Complex.re_ofReal_mul, Complex.natCast_re, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  field_simp [hA0]

private lemma targetMixture_productStateDensity {D_A D_B : ℕ} (hA : 1 ≤ D_A) (hB : 1 ≤ D_B)
    (k : ℕ) :
    ∑ z : Fin D_B, ((productStateDensity D_A D_B).partialTraceLeft z z) •
      scroogeMoment (normalizedCondMixedBlock (productStateDensity D_A D_B) z) k =
      Matrix.haarStateMoment (Fin D_A) k := by
  have : Nonempty (Fin D_A) := ⟨⟨0, by omega⟩⟩
  have hB0 : (D_B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [partialTraceLeft_productStateDensity hA hB,
    normalizedCondMixedBlock_productStateDensity hA hB]
  rw [show (D_A : ℝ)⁻¹ • (1 : Matrix (Fin D_A) (Fin D_A) ℂ) =
      (Fintype.card (Fin D_A) : ℝ)⁻¹ • (1 : Matrix (Fin D_A) (Fin D_A) ℂ) by simp,
    scroogeMoment_inv_card_smul_one k, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ hB0, one_smul]

end ProductStateHelpers

/-! ### 2. Erratum 4: Sec. III.B.2 / App. D.2,
  `prop:scrooge_from_temporal` (`main_v8.tex` l.519–521, l.2045–2119) -/

section Erratum4

/-- Fourth-moment bath-overlap parameter `\Delta_\beta` from `arXiv:2601.00266v3`, App. D.2
(`main_v8.tex` line 2077), governing temporal/random-phase fluctuations of projected-ensemble
probabilities. -/
def deltaBeta {dA dB : Type*} [Fintype dA] [Fintype dB] [DecidableEq dA] [DecidableEq dB]
    (U : Matrix (dA × dB) (dA × dB) ℂ) (ψ₀ : dA × dB → ℂ) : ℝ :=
  ∑ zB : dB,
    (∑ j : dA × dB, ‖ψ₀ j‖ ^ 4 * (∑ iA : dA, ‖U (iA, zB) j‖ ^ 2) ^ 2) /
      ((U * diagonalEnsemble ψ₀ * Uᴴ).partialTraceLeft zB zB).re

/-- Definitional expansion of `deltaBeta`. -/
theorem deltaBeta_def {dA dB : Type*} [Fintype dA] [Fintype dB] [DecidableEq dA] [DecidableEq dB]
    (U : Matrix (dA × dB) (dA × dB) ℂ) (ψ₀ : dA × dB → ℂ) :
    deltaBeta U ψ₀ =
      ∑ zB : dB,
        (∑ j : dA × dB, ‖ψ₀ j‖ ^ 4 * (∑ iA : dA, ‖U (iA, zB) j‖ ^ 2) ^ 2) /
          ((U * diagonalEnsemble ψ₀ * Uᴴ).partialTraceLeft zB zB).re := by
  rfl

private def dftMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j l ↦
    ((Real.sqrt n : ℂ)⁻¹) *
      Complex.exp (2 * Real.pi * Complex.I * ((j.1 * l.1 : ℕ) : ℂ) / (n : ℂ))

private lemma dftMatrix_mem_unitaryGroup {n : ℕ} (hn : 1 ≤ n) :
    dftMatrix n ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext j k
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsqrt : ((Real.sqrt n : ℂ)⁻¹) * star ((Real.sqrt n : ℂ)⁻¹) = (n : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  let ω : ℂ :=
    Complex.exp (2 * Real.pi * Complex.I * (((j.1 : ℤ) - (k.1 : ℤ) : ℤ) : ℂ) / (n : ℂ))
  have hterm (l : Fin n) :
      dftMatrix n j l * (star (dftMatrix n)) l k = (n : ℂ)⁻¹ * ω ^ l.1 := by
    change dftMatrix n j l * star (dftMatrix n k l) = _
    simp only [dftMatrix, Matrix.of_apply, star_mul']
    have hconj : star (Complex.exp (2 * Real.pi * Complex.I * ((k.1 * l.1 : ℕ) : ℂ) / (n : ℂ))) =
        Complex.exp (-(2 * Real.pi * Complex.I * ((k.1 * l.1 : ℕ) : ℂ) / (n : ℂ))) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
      ring
    rw [hconj, show ((Real.sqrt n : ℂ)⁻¹) *
        Complex.exp (2 * Real.pi * Complex.I * ((j.1 * l.1 : ℕ) : ℂ) / (n : ℂ)) *
        (star ((Real.sqrt n : ℂ)⁻¹) *
          Complex.exp (-(2 * Real.pi * Complex.I * ((k.1 * l.1 : ℕ) : ℂ) / (n : ℂ)))) =
        (((Real.sqrt n : ℂ)⁻¹) * star ((Real.sqrt n : ℂ)⁻¹)) *
          (Complex.exp (2 * Real.pi * Complex.I * ((j.1 * l.1 : ℕ) : ℂ) / (n : ℂ)) *
            Complex.exp (-(2 * Real.pi * Complex.I * ((k.1 * l.1 : ℕ) : ℂ) / (n : ℂ)))) by ring,
      hsqrt, ← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 2
    push_cast; ring
  simp_rw [hterm, ← Finset.mul_sum]
  by_cases hjk : j = k
  · subst hjk
    have hω : ω = 1 := by simp [ω]
    simp [hω, inv_mul_cancel₀ hnC]
  · simp only [hjk, ↓reduceIte]
    have hω_ne : ω ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨m, hm⟩ := h1
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : ((((j.1 : ℤ) - (k.1 : ℤ) : ℤ) : ℂ) / (n : ℂ)) = (m : ℂ) := by
        apply mul_left_cancel₀ h2piI
        calc (2 * Real.pi * Complex.I : ℂ) * ((((j.1 : ℤ) - (k.1 : ℤ) : ℤ) : ℂ) / (n : ℂ))
            = 2 * Real.pi * Complex.I * (((j.1 : ℤ) - (k.1 : ℤ) : ℤ) : ℂ) / (n : ℂ) := by ring
          _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
          _ = (2 * Real.pi * Complex.I) * (m : ℂ) := by ring
      have hintC : (((j.1 : ℤ) - (k.1 : ℤ) : ℤ) : ℂ) = ((m * (n : ℤ) : ℤ) : ℂ) := by
        rw [div_eq_iff hnC] at hdiv; simpa [Int.cast_mul] using hdiv
      have hint : (j.1 : ℤ) - (k.1 : ℤ) = m * (n : ℤ) := Int.cast_injective hintC
      have hlt1 : -(n : ℤ) < (j.1 : ℤ) - (k.1 : ℤ) := by omega
      have hlt2 : (j.1 : ℤ) - (k.1 : ℤ) < (n : ℤ) := by omega
      have hm0 : m = 0 := by nlinarith
      rw [hm0, zero_mul] at hint
      exact hjk (Fin.ext (by omega))
    have hω_pow : ω ^ n = 1 := by
      rw [← Complex.exp_nat_mul]
      have hexp : (n : ℂ) * (2 * Real.pi * Complex.I * (((j.1 : ℤ) - (k.1 : ℤ) : ℤ) : ℂ) /
          (n : ℂ)) = (((j.1 : ℤ) - (k.1 : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hnC]
      rw [hexp]; exact Complex.exp_int_mul_two_pi_mul_I _
    rw [Fin.sum_univ_eq_sum_range (fun l ↦ ω ^ l), geom_sum_eq hω_ne, hω_pow, sub_self, zero_div,
      mul_zero]

private lemma one_kronecker_mem_unitaryGroup {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] (U : Matrix.unitaryGroup dB ℂ) :
    ((1 : Matrix dA dA ℂ) ⊗ₖ U.1) ∈ Matrix.unitaryGroup (dA × dB) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one, Matrix.mul_one,
    show U.1 * U.1ᴴ = 1 from Matrix.mem_unitaryGroup_iff.mp U.2, Matrix.one_kronecker_one]

private def temporalInitVec (D_A D_B : ℕ) : Fin D_A × Fin D_B → ℂ :=
  fun p ↦ if p.2.1 = 0 then ((Real.sqrt D_A : ℂ)⁻¹) else 0

private lemma norm_sq_temporalInitVec {D_A D_B : ℕ} (hA : 1 ≤ D_A) (hB : 1 ≤ D_B) :
    ∑ p : Fin D_A × Fin D_B, ‖temporalInitVec D_A D_B p‖ ^ 2 = 1 := by
  have hA0 : (D_A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let z0 : Fin D_B := ⟨0, by omega⟩
  rw [Fintype.sum_prod_type]
  have hinner (a : Fin D_A) :
      ∑ b : Fin D_B, ‖temporalInitVec D_A D_B (a, b)‖ ^ 2 = (D_A : ℝ)⁻¹ := by
    rw [Finset.sum_eq_single z0 (fun b _ hb ↦ by
        have hne : b.1 ≠ 0 := fun h0 ↦ hb (Fin.ext h0)
        simp [temporalInitVec, hne])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp only [temporalInitVec, z0, ↓reduceIte, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_inv_cancel₀ hA0]

private lemma dft_conj_diagonalEnsemble_eq_productState {D_A D_B : ℕ} (_hA : 1 ≤ D_A)
    (hB : 1 ≤ D_B) :
    ((1 : Matrix (Fin D_A) (Fin D_A) ℂ) ⊗ₖ dftMatrix D_B) *
        diagonalEnsemble (temporalInitVec D_A D_B) *
        ((1 : Matrix (Fin D_A) (Fin D_A) ℂ) ⊗ₖ dftMatrix D_B)ᴴ =
      productStateDensity D_A D_B := by
  let z0 : Fin D_B := ⟨0, by omega⟩
  let e0 : Fin D_B → ℂ := fun b ↦ if b = z0 then 1 else 0
  have hdiag : diagonalEnsemble (temporalInitVec D_A D_B) =
      ((D_A : ℝ)⁻¹ • (1 : Matrix (Fin D_A) (Fin D_A) ℂ)) ⊗ₖ pureStateProjector e0 := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [diagonalEnsemble_def, Matrix.diagonal_apply, Matrix.kroneckerMap_apply,
      Matrix.smul_apply, Matrix.one_apply, pureStateProjector_apply, e0, temporalInitVec,
      Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, Prod.mk.injEq]
    by_cases ha : a = a' <;> by_cases hb : b = b'
    · subst ha hb
      by_cases hz : b = z0
      · subst hz
        simp only [z0, and_self, ↓reduceIte, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_one, star_one]
        rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_inv,
          Complex.ofReal_natCast]
      · have hne : b.1 ≠ 0 := fun h0 ↦ hz (Fin.ext h0)
        simp [hz, hne]
    · simp only [ha, hb, and_false, ↓reduceIte, mul_one]
      by_cases hz : b = z0
      · have hz' : b' ≠ z0 := fun h' ↦ hb (hz.trans h'.symm)
        simp [hz, hz']
      · simp [hz]
    · simp [ha, hb]
    · simp [ha, hb]
  have hdft_e0 : dftMatrix D_B * pureStateProjector e0 * (dftMatrix D_B)ᴴ =
      pureStateProjector (plusVec D_B) := by
    ext z z'
    simp only [Matrix.mul_apply, pureStateProjector_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_eq_single z0 (fun x _ hx ↦ by simp [e0, hx])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    rw [Finset.sum_eq_single z0 (fun x _ hx ↦ by simp [e0, hx])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp [e0, dftMatrix, z0, plusVec]
  rw [hdiag, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
    hdft_e0, productStateDensity]

private lemma deltaBeta_dft_temporalInitVec {D_A D_B : ℕ} (hA : 1 ≤ D_A) (hB : 1 ≤ D_B) :
    deltaBeta ((1 : Matrix (Fin D_A) (Fin D_A) ℂ) ⊗ₖ dftMatrix D_B) (temporalInitVec D_A D_B) =
      (D_A : ℝ)⁻¹ := by
  have hA0 : (D_A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hB0 : (D_B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let z0 : Fin D_B := ⟨0, by omega⟩
  rw [deltaBeta_def, dft_conj_diagonalEnsemble_eq_productState hA hB]
  have hterm (zB : Fin D_B) :
      (∑ j : Fin D_A × Fin D_B, ‖temporalInitVec D_A D_B j‖ ^ 4 *
          (∑ iA : Fin D_A,
            ‖((1 : Matrix (Fin D_A) (Fin D_A) ℂ) ⊗ₖ dftMatrix D_B) (iA, zB) j‖ ^ 2) ^ 2) /
        ((productStateDensity D_A D_B).partialTraceLeft zB zB).re =
      (D_A : ℝ)⁻¹ * (D_B : ℝ)⁻¹ := by
    rw [partialTraceLeft_productStateDensity hA hB zB,
      show ((D_B : ℂ)⁻¹).re = (D_B : ℝ)⁻¹ by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re],
      Fintype.sum_prod_type]
    have hsum_j (a : Fin D_A) : ∑ b : Fin D_B, ‖temporalInitVec D_A D_B (a, b)‖ ^ 4 *
        (∑ iA : Fin D_A,
          ‖((1 : Matrix (Fin D_A) (Fin D_A) ℂ) ⊗ₖ dftMatrix D_B) (iA, zB) (a, b)‖ ^ 2) ^ 2 =
        (D_A : ℝ)⁻¹ ^ 2 * (D_B : ℝ)⁻¹ ^ 2 := by
      rw [Finset.sum_eq_single z0 (fun b _ hb ↦ by
          have hne : b.1 ≠ 0 := fun h0 ↦ hb (Fin.ext h0)
          simp [temporalInitVec, hne])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      have hψ4 : ‖temporalInitVec D_A D_B (a, z0)‖ ^ 4 = (D_A : ℝ)⁻¹ ^ 2 := by
        simp only [temporalInitVec, z0, ↓reduceIte, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow]
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
      have hU2 : ∑ iA : Fin D_A,
          ‖((1 : Matrix (Fin D_A) (Fin D_A) ℂ) ⊗ₖ dftMatrix D_B) (iA, zB) (a, z0)‖ ^ 2 =
          (D_B : ℝ)⁻¹ := by
        rw [Finset.sum_eq_single a (fun iA _ hiA ↦ by
            simp [Matrix.kroneckerMap_apply, hiA])
          (fun h ↦ (h (Finset.mem_univ _)).elim)]
        simp [Matrix.kroneckerMap_apply, dftMatrix, z0, norm_inv,
          Real.sq_sqrt (Nat.cast_nonneg _)]
      rw [hψ4, hU2]
    simp_rw [hsum_j, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hA0, hB0]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hA0, hB0]

private lemma traceNorm_projectedMoment_dft_randomPhase {D_A D_B : ℕ} (hA : 1 ≤ D_A)
    (hB : 1 ≤ D_B) (θ : (Fin D_A × Fin D_B) → sphere (0 : ℂ) 1) :
    traceNorm (projectedMoment
        (((1 : Matrix (Fin D_A) (Fin D_A) ℂ) ⊗ₖ dftMatrix D_B).mulVec
          (randomPhaseVec (temporalInitVec D_A D_B) θ)) 1 -
        Matrix.haarStateMoment (Fin D_A) 1) =
      2 * (1 - (D_A : ℝ)⁻¹) := by
  have : Nonempty (Fin D_A) := ⟨⟨0, by omega⟩⟩
  have hA0 : (D_A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let z0 : Fin D_B := ⟨0, by omega⟩
  let u : Fin D_A → ℂ := fun a ↦ ((Real.sqrt D_A : ℂ)⁻¹) * (θ (a, z0) : ℂ)
  have hu : ∑ a : Fin D_A, ‖u a‖ ^ 2 = 1 := by
    simp only [u, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mem_sphere_zero_iff_norm.mp (θ _).2, mul_one, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hA0]
  have hvec : ((1 : Matrix (Fin D_A) (Fin D_A) ℂ) ⊗ₖ dftMatrix D_B).mulVec
      (randomPhaseVec (temporalInitVec D_A D_B) θ) =
      fun p : Fin D_A × Fin D_B ↦ u p.1 * plusVec D_B p.2 := by
    ext ⟨iA, zB⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, randomPhaseVec_apply]
    rw [Finset.sum_eq_single iA
      (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [Ne.symm ha])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    rw [Finset.sum_eq_single z0 (fun b _ hb ↦ by
        have hne : b.1 ≠ 0 := fun h0 ↦ hb (Fin.ext h0)
        simp [temporalInitVec, hne])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp only [↓reduceIte, one_mul, dftMatrix, Matrix.of_apply, z0, Nat.cast_zero,
      mul_zero, zero_div, Complex.exp_zero, mul_one, temporalInitVec, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.ofReal_inv, u, plusVec]
    ring
  rw [hvec, projectedMoment_prodState hu (norm_sq_plusVec hB) 1,
    traceNorm_tensorPower_pureState_sub_haarStateMoment hu 1, Fintype.card_fin,
    Matrix.symSubspaceDim_one_right]

/-- **Counterexample to Sec. III.B.2 / App. D.2, `prop:scrooge_from_temporal`
(`arXiv:2601.00266v3`, `main_v8.tex` lines 519–521, 2045–2119, specifically lines 2070–2074).**
For any constant `C > 0`, there exist `D_A ≥ 2`, a unitary `U` on `Fin D_A × Fin D_A`, and a
normalized state `ψ₀` whose diagonal ensemble has strictly positive bath probabilities `1 / D_A`,
full-rank conditional density matrices `I_{D_A} / D_A`, and `deltaBeta U ψ₀ = D_A⁻¹`, such that
the random-phase expected trace norm at `k = 1` equals `2 (1 - D_A⁻¹) ≥ 1`, strictly exceeding
`C * (∑_z ⟨z|σ_B|z⟩ ‖σ̂_{A|z}‖_2 + √(deltaBeta U ψ₀))`. -/
theorem counterexample_prop_scrooge_from_temporal {C : ℝ} (hC : 0 < C) :
    ∃ (D_A : ℕ) (U : Matrix.unitaryGroup (Fin D_A × Fin D_A) ℂ)
      (ψ₀ : Fin D_A × Fin D_A → ℂ),
      2 ≤ D_A ∧ (∑ p : Fin D_A × Fin D_A, ‖ψ₀ p‖ ^ 2 = 1) ∧
      let σDiag : Matrix (Fin D_A × Fin D_A) (Fin D_A × Fin D_A) ℂ :=
        U.1 * diagonalEnsemble ψ₀ * U.1ᴴ
      let M : Matrix (Fin 1 → Fin D_A) (Fin 1 → Fin D_A) ℂ :=
        ∑ z : Fin D_A, (σDiag.partialTraceLeft z z) •
          scroogeMoment (normalizedCondMixedBlock σDiag z) 1
      σDiag.IsDensityMatrix ∧
      (∀ z : Fin D_A, 0 < (σDiag.partialTraceLeft z z).re ∧
        (normalizedCondMixedBlock σDiag z).IsDensityMatrix) ∧
      deltaBeta U.1 ψ₀ = (D_A : ℝ)⁻¹ ∧
      (∫ θ : (Fin D_A × Fin D_A) → Metric.sphere (0 : ℂ) 1,
          traceNorm (projectedMoment (U.1.mulVec (randomPhaseVec ψ₀ θ)) 1 - M)
          ∂phaseTorusMeasure (Fin D_A × Fin D_A) = 2 * (1 - (D_A : ℝ)⁻¹)) ∧
      C * ((∑ z : Fin D_A, (σDiag.partialTraceLeft z z).re *
            hsNorm (normalizedCondMixedBlock σDiag z)) +
          Real.sqrt (deltaBeta U.1 ψ₀)) <
        ∫ θ : (Fin D_A × Fin D_A) → Metric.sphere (0 : ℂ) 1,
          traceNorm (projectedMoment (U.1.mulVec (randomPhaseVec ψ₀ θ)) 1 - M)
          ∂phaseTorusMeasure (Fin D_A × Fin D_A) := by
  let D_A : ℕ := max 2 (Nat.ceil ((4 * C) ^ 2) + 1)
  have hA2 : 2 ≤ D_A := le_max_left _ _
  have hA1 : 1 ≤ D_A := by omega
  have hA_pos : (0 : ℝ) < D_A := Nat.cast_pos.mpr (by omega)
  let U_B : Matrix.unitaryGroup (Fin D_A) ℂ := ⟨dftMatrix D_A, dftMatrix_mem_unitaryGroup hA1⟩
  let U : Matrix.unitaryGroup (Fin D_A × Fin D_A) ℂ :=
    ⟨(1 : Matrix (Fin D_A) (Fin D_A) ℂ) ⊗ₖ U_B.1, one_kronecker_mem_unitaryGroup U_B⟩
  let ψ₀ : Fin D_A × Fin D_A → ℂ := temporalInitVec D_A D_A
  have hσ : U.1 * diagonalEnsemble ψ₀ * U.1ᴴ = productStateDensity D_A D_A :=
    dft_conj_diagonalEnsemble_eq_productState hA1 hA1
  have hM : ∑ z : Fin D_A, ((U.1 * diagonalEnsemble ψ₀ * U.1ᴴ).partialTraceLeft z z) •
      scroogeMoment (normalizedCondMixedBlock (U.1 * diagonalEnsemble ψ₀ * U.1ᴴ) z) 1 =
      Matrix.haarStateMoment (Fin D_A) 1 := by
    rw [hσ]; exact targetMixture_productStateDensity hA1 hA1 1
  have hint : ∫ θ : (Fin D_A × Fin D_A) → sphere (0 : ℂ) 1,
      traceNorm (projectedMoment (U.1.mulVec (randomPhaseVec ψ₀ θ)) 1 -
        Matrix.haarStateMoment (Fin D_A) 1)
      ∂phaseTorusMeasure (Fin D_A × Fin D_A) = 2 * (1 - (D_A : ℝ)⁻¹) := by
    have hpt (θ : (Fin D_A × Fin D_A) → sphere (0 : ℂ) 1) :
        traceNorm (projectedMoment (U.1.mulVec (randomPhaseVec ψ₀ θ)) 1 -
          Matrix.haarStateMoment (Fin D_A) 1) = 2 * (1 - (D_A : ℝ)⁻¹) :=
      traceNorm_projectedMoment_dft_randomPhase hA1 hA1 θ
    simp_rw [hpt, integral_const, probReal_univ, one_smul]
  refine ⟨D_A, U, ψ₀, hA2, norm_sq_temporalInitVec hA1 hA1, ?_, ?_,
    deltaBeta_dft_temporalInitVec hA1 hA1, ?_, ?_⟩
  · rw [hσ]; exact isDensityMatrix_productStateDensity hA1 hA1
  · intro z; rw [hσ, partialTraceLeft_productStateDensity hA1 hA1 z,
      normalizedCondMixedBlock_productStateDensity hA1 hA1 z]
    refine ⟨by simpa using inv_pos.mpr hA_pos, Matrix.isDensityMatrix_iff.mpr
      ⟨Matrix.PosSemidef.one.smul (by positivity), ?_⟩⟩
    rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Complex.real_smul,
      Complex.ofReal_inv, Complex.ofReal_natCast,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]
  · rw [hM]; exact hint
  · rw [hM, hint, deltaBeta_dft_temporalInitVec hA1 hA1, hσ]
    have hsum : ∑ z : Fin D_A, ((productStateDensity D_A D_A).partialTraceLeft z z).re *
        hsNorm (normalizedCondMixedBlock (productStateDensity D_A D_A) z) = (Real.sqrt D_A)⁻¹ := by
      simp_rw [partialTraceLeft_productStateDensity hA1 hA1,
        normalizedCondMixedBlock_productStateDensity hA1 hA1, hsNorm_inv_card_smul_one hA1]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        show ((D_A : ℂ)⁻¹).re = (D_A : ℝ)⁻¹ by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re],
        ← mul_assoc, mul_inv_cancel₀ hA_pos.ne', one_mul]
    rw [hsum, Real.sqrt_inv]
    have hsqrt_gt : 4 * C < Real.sqrt D_A := by
      have hlt : (4 * C) ^ 2 < (D_A : ℝ) := lt_of_le_of_lt (Nat.le_ceil _) <| by
        have : Nat.ceil ((4 * C) ^ 2) < D_A :=
          lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
        exact_mod_cast this
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 4 * C)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt
    have hbound : C * ((Real.sqrt D_A)⁻¹ + (Real.sqrt D_A)⁻¹) < 1 / 2 := by
      rw [show C * ((Real.sqrt D_A)⁻¹ + (Real.sqrt D_A)⁻¹) = (2 * C) / Real.sqrt D_A by ring,
        div_lt_iff₀ (Real.sqrt_pos.mpr hA_pos)]
      linarith
    have hlhs : (1 : ℝ) ≤ 2 * (1 - (D_A : ℝ)⁻¹) := by
      have hinv : (D_A : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hA2)
      linarith
    linarith

end Erratum4

end Papers.arxiv_2601_00266
