module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Humpherys, "Riccati Stability
   Without Auxiliary Matrices", arXiv:2609.06275, https://arxiv.org/abs/2609.06275v2. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2609_06275.TwoDimExampleExact

import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Two-Dimensional Benchmark Example: Certified Bounds and Scaled Counterexample

Formalizes the second half of Section 4 (`Example 4.1`,
`Riccati_final.tex`, lines 328–362) of Jeffrey Humpherys, *Riccati Stability Without Auxiliary
Matrices* (`arXiv:2609.06275v2`), building on `Papers.arxiv_2609_06275.TwoDimExampleExact`:

- Certified rational bounds establishing the strict separation
  `sup_ω r(G_{A,B}(ω)) ≤ 7 / 20 < 2 / 5 < ρ_R(A, B) < 12 / 25 < sup_ω ‖G_{A,B}(ω)‖₂`
  (`example_strict_sandwich`).
- Riccati stability of `(exampleA, exampleB)` (`example_isRiccatiStable`).
- Strong delay-independent stability (`sup_ω r(G_{A, c B}(ω)) ≤ 7 / 8 < 1`) without Riccati
  stability (`1 < ρ_R(A, c B)`) for `c = 5 / 2` (`example_scaled_strong_not_riccatiStable`).

## Main declarations

- `Papers.arxiv_2609_06275.example_sSup_spectralRadius_le`,
  `Papers.arxiv_2609_06275.example_riccatiCovRadius_lt`,
  `Papers.arxiv_2609_06275.example_lt_riccatiCovRadius`,
  `Papers.arxiv_2609_06275.example_lt_sSup_norm`,
  `Papers.arxiv_2609_06275.example_strict_sandwich`,
  `Papers.arxiv_2609_06275.example_isRiccatiStable`,
  `Papers.arxiv_2609_06275.example_scaled_strong_not_riccatiStable`.

## Source correspondence & errata

`arXiv:2609.06275v2`, Section 4 (`Riccati_final.tex`:328–362). Source discrepancies: none.
-/

public section

noncomputable section

open Filter Matrix Polynomial Set
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator Pointwise

namespace Papers.arxiv_2609_06275

/-! ### Certified Rational Separations and Scaled Instability -/

section CertifiedBounds

private lemma spectralRadius_le_re_trace_of_posSemidef {n : Type*} [Fintype n]
    {H : Matrix n n ℂ} (hH : H.PosSemidef) :
    (spectralRadius ℂ H).toReal ≤ (H.trace).re := by
  classical
  rcases isEmpty_or_nonempty n with _ | _
  · simp
  · obtain ⟨μ, hμ_spec, hμ_rad⟩ := spectrum.exists_nnNorm_eq_spectralRadius H
    have hμ_norm : (spectralRadius ℂ H).toReal = ‖μ‖ := by
      simpa using (congrArg ENNReal.toReal hμ_rad).symm
    rw [hH.isHermitian.spectrum_eq_image_range] at hμ_spec
    obtain ⟨i₀, -, rfl⟩ := by simpa using hμ_spec
    have hnn : ∀ i : n, 0 ≤ hH.isHermitian.eigenvalues i := hH.eigenvalues_nonneg
    have htr : (H.trace).re = ∑ i : n, hH.isHermitian.eigenvalues i := by
      rw [hH.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
      simp
    rw [hμ_norm, htr]
    change ‖(hH.isHermitian.eigenvalues i₀ : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_of_nonneg (hnn i₀)]
    exact Finset.single_le_sum (fun i _ ↦ hnn i) (Finset.mem_univ i₀)

private lemma resolvent_example_trace (ω : ℝ) :
    (resolventFamily exampleA exampleB ω).trace =
      (exampleDelta ω)⁻¹ * ((-(1 / 2 : ℝ) : ℂ) + (((1 / 2 : ℝ) * ω : ℝ) : ℂ) * Complex.I) := by
  rw [resolventFamily_example_eq]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.smul_apply, exampleNumMat_apply,
    Fin.sum_univ_two, Fin.isValue, smul_eq_mul, ↓reduceIte, Fin.reduceEq]
  push_cast; ring

private lemma resolvent_example_det (ω : ℝ) :
    (resolventFamily exampleA exampleB ω).det = -((3 / 4 : ℝ) : ℂ) * (exampleDelta ω)⁻¹ := by
  rw [resolventFamily_example_eq, Matrix.det_smul, Fintype.card_fin]
  have hNdet : (exampleNumMat ω).det = -((3 / 4 : ℝ) : ℂ) * exampleDelta ω := by
    simp only [Matrix.det_fin_two, exampleNumMat_apply, exampleDelta_apply,
      Fin.isValue, ↓reduceIte, Fin.reduceEq]
    push_cast; ring_nf; simp [Complex.I_sq]; ring
  rw [hNdet, sq]
  field_simp [exampleDelta_ne_zero ω]

private lemma norm_trace_resolvent_example_le (ω : ℝ) :
    ‖(resolventFamily exampleA exampleB ω).trace‖ ≤ 1 / 7 := by
  rw [resolvent_example_trace, norm_mul, norm_inv]
  set z : ℂ := (-(1 / 2 : ℝ) : ℂ) + (((1 / 2 : ℝ) * ω : ℝ) : ℂ) * Complex.I
  have hz_sq : ‖z‖ ^ 2 = (1 + ω ^ 2) / 4 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [z, Complex.normSq_apply]; ring
  have hden_pos : 0 < ‖exampleDelta ω‖ := norm_pos_iff.mpr (exampleDelta_ne_zero ω)
  have hsq : (‖exampleDelta ω‖⁻¹ * ‖z‖) ^ 2 ≤ (1 / 7 : ℝ) ^ 2 := by
    rw [mul_pow, inv_pow, norm_sq_exampleDelta, hz_sq]
    have hpoly : 49 * (1 + ω ^ 2) ≤ 4 * ((ω ^ 2 - 4) ^ 2 + 128) := by
      nlinarith [sq_nonneg (8 * ω ^ 2 - 81)]
    rw [div_eq_mul_inv, inv_mul_le_iff₀ (by positivity)]
    linarith
  exact le_of_sq_le_sq hsq (by positivity)

private lemma norm_det_resolvent_example_le (ω : ℝ) :
    ‖(resolventFamily exampleA exampleB ω).det‖ ≤ 1 / 15 := by
  rw [resolvent_example_det, norm_mul, norm_neg, norm_inv, Complex.norm_real, Real.norm_eq_abs]
  have habs : |(3 / 4 : ℝ)| = 3 / 4 := by norm_num
  rw [habs]
  have hsq : (3 / 4 * ‖exampleDelta ω‖⁻¹) ^ 2 ≤ (1 / 15 : ℝ) ^ 2 := by
    rw [mul_pow, inv_pow, norm_sq_exampleDelta]
    have hpoly : 9 * 225 ≤ 16 * ((ω ^ 2 - 4) ^ 2 + 128) := by
      nlinarith [sq_nonneg (ω ^ 2 - 4)]
    have hpos : 0 < (ω ^ 2 - 4) ^ 2 + 128 := by positivity
    rw [← div_eq_mul_inv, div_le_iff₀ hpos]
    linarith
  exact le_of_sq_le_sq hsq (by positivity)

/-- Pointwise upper bound `sup_{ω ∈ ℝ} r(G_{A,B}(ω)) ≤ 7 / 20` (`Riccati_final.tex`:329). -/
theorem example_sSup_spectralRadius_le :
    sSup (Set.range fun ω : ℝ ↦
        (spectralRadius ℂ (resolventFamily exampleA exampleB ω)).toReal) ≤
      7 / 20 := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨ω, rfl⟩
  set G := resolventFamily exampleA exampleB ω
  obtain ⟨μ, hμ_spec, hμ_rad⟩ := spectrum.exists_nnNorm_eq_spectralRadius G
  have hμ_norm : (spectralRadius ℂ G).toReal = ‖μ‖ := by
    simpa using (congrArg ENNReal.toReal hμ_rad).symm
  have hroot := Matrix.mem_spectrum_iff_isRoot_charpoly.mp hμ_spec
  rw [Polynomial.IsRoot.def, Matrix.charpoly_fin_two] at hroot
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C] at hroot
  have hμ_eq : μ ^ 2 = G.trace * μ - G.det := by linear_combination hroot
  have hquad : ‖μ‖ ^ 2 ≤ (1 / 7 : ℝ) * ‖μ‖ + 1 / 15 := by
    calc ‖μ‖ ^ 2 = ‖μ ^ 2‖ := (norm_pow μ 2).symm
      _ = ‖G.trace * μ - G.det‖ := by rw [hμ_eq]
      _ ≤ ‖G.trace * μ‖ + ‖G.det‖ := norm_sub_le _ _
      _ = ‖G.trace‖ * ‖μ‖ + ‖G.det‖ := by rw [norm_mul]
      _ ≤ (1 / 7) * ‖μ‖ + 1 / 15 :=
          add_le_add (mul_le_mul_of_nonneg_right (norm_trace_resolvent_example_le ω)
            (norm_nonneg _)) (norm_det_resolvent_example_le ω)
  dsimp only
  rw [hμ_norm]
  by_contra! hgt
  nlinarith [mul_nonneg (by linarith : 0 ≤ ‖μ‖ - 7 / 20) (by linarith : 0 ≤ ‖μ‖ + 29 / 140)]

private lemma re_trace_resolvent_neg_mul_pos (ω : ℝ) :
    ((resolventFamily exampleA exampleB (-ω) *
        resolventFamily exampleA exampleB ω).trace).re =
      (73 + 7 * ω ^ 2) / (4 * ((ω ^ 2 - 4) ^ 2 + 128)) := by
  have hGneg : resolventFamily exampleA exampleB (-ω) =
      (exampleDelta (-ω))⁻¹ • exampleNumMat (-ω) := resolventFamily_example_eq (-ω)
  have hGpos : resolventFamily exampleA exampleB ω =
      (exampleDelta ω)⁻¹ • exampleNumMat ω := resolventFamily_example_eq ω
  have hden : exampleDelta (-ω) * exampleDelta ω = (((ω ^ 2 - 4) ^ 2 + 128 : ℝ) : ℂ) := by
    rw [exampleDelta_neg]
    calc star (exampleDelta ω) * exampleDelta ω
        = (Complex.normSq (exampleDelta ω) : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj]
      _ = (((ω ^ 2 - 4) ^ 2 + 128 : ℝ) : ℂ) := by
          rw [exampleDelta_apply, Complex.normSq_add_mul_I]
          congr 1; ring
  have hNtr : (exampleNumMat (-ω) * exampleNumMat ω).trace =
      (((73 + 7 * ω ^ 2) / 4 : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, exampleNumMat_apply,
      Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    push_cast; ring_nf; simp [Complex.I_sq]; ring
  rw [hGneg, hGpos, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_inv, hden,
    Matrix.trace_smul, hNtr, smul_eq_mul, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  have hpos : (ω ^ 2 - 4) ^ 2 + 128 ≠ 0 := by positivity
  field_simp

private lemma example_ellipsoidalNorm_lt (ω : ℝ) :
    ‖CFC.sqrt (exampleQ.map Complex.ofReal) * resolventFamily exampleA exampleB ω *
        (CFC.sqrt (exampleQ.map Complex.ofReal))⁻¹‖ ^ 2 < 9 / 40 := by
  set Qℂ := exampleQ.map Complex.ofReal
  set S := CFC.sqrt Qℂ
  set M := S * resolventFamily exampleA exampleB ω * S⁻¹
  have hS_det : IsUnit S.det :=
    (Matrix.isUnit_iff_isUnit_det S).mp
      (posDef_map_ofReal_exampleQ.isStrictlyPositive.isUnit_cfcSqrt Qℂ)
  have hSinvS : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS_det
  have htr : ((Mᴴ * M).trace).re =
      ((resolventFamily exampleA exampleB (-ω) *
        resolventFamily exampleA exampleB ω).trace).re := by
    rw [exampleQ_ellipsoidalConj_gram, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hSinvS,
      Matrix.one_mul]
  have hle : ‖M‖ ^ 2 ≤ ((Mᴴ * M).trace).re := by
    rw [← CStarAlgebra.toReal_spectralRadius_star_mul_self_eq_norm_sq M]
    exact spectralRadius_le_re_trace_of_posSemidef (Matrix.posSemidef_conjTranspose_mul_self M)
  rw [htr, re_trace_resolvent_neg_mul_pos] at hle
  have hden_pos : 0 < 4 * ((ω ^ 2 - 4) ^ 2 + 128) := by positivity
  have hlt : (73 + 7 * ω ^ 2) / (4 * ((ω ^ 2 - 4) ^ 2 + 128)) < 9 / 40 := by
    rw [div_lt_div_iff₀ hden_pos (by norm_num)]
    nlinarith [sq_nonneg (9 * ω ^ 2 - 71)]
  exact hle.trans_lt hlt

/-- Certified upper bound `ρ_R(A, B) < 12 / 25` (`Riccati_final.tex`:331, 353). -/
theorem example_riccatiCovRadius_lt : riccatiCovRadius exampleA exampleB < 12 / 25 := by
  set Qℂ := exampleQ.map Complex.ofReal
  set S := CFC.sqrt Qℂ
  have hsup_le : sSup (Set.range fun ω : ℝ ↦ ‖S * resolventFamily exampleA exampleB ω * S⁻¹‖) ≤
      Real.sqrt (9 / 40) := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨ω, rfl⟩
    exact le_of_sq_le_sq
      (by rw [Real.sq_sqrt (by norm_num)]; exact (example_ellipsoidalNorm_lt ω).le)
      (Real.sqrt_nonneg _)
  have hsqrt_lt : Real.sqrt (9 / 40 : ℝ) < 12 / 25 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hbdd_H : BddBelow ((fun H : Matrix (Fin 2) (Fin 2) ℂ ↦
      sSup (Set.range fun ω : ℝ ↦
        ‖CFC.sqrt H * resolventFamily exampleA exampleB ω * (CFC.sqrt H)⁻¹‖)) ''
      {H : Matrix (Fin 2) (Fin 2) ℂ | H.PosDef}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨H, _, rfl⟩
    exact le_csSup_of_le
      (bddAbove_ellipsoidalNorm_resolventRange exampleA_isHurwitzStable H) ⟨0, rfl⟩
      (norm_nonneg _)
  rw [riccatiCovRadius_eq_sInf_sSup_ellipsoidalNorm_range exampleA_isHurwitzStable]
  refine (csInf_le hbdd_H ⟨Qℂ, posDef_map_ofReal_exampleQ, rfl⟩).trans_lt ?_
  exact hsup_le.trans_lt hsqrt_lt

private lemma example_G3_mulVec_v0 :
    let v0 : Fin 2 → ℂ := fun i ↦ if i = 0 then (2 : ℂ) else -Complex.I
    let G3v := resolventFamily exampleA exampleB 3 *ᵥ v0
    G3v 0 = ((59 / 102 : ℝ) : ℂ) + ((6 / 17 : ℝ) : ℂ) * Complex.I ∧
      G3v 1 = (-(15 / 34 : ℝ) : ℂ) + ((13 / 17 : ℝ) : ℂ) * Complex.I := by
  intro v0 G3v
  have hG3 : resolventFamily exampleA exampleB 3 =
      ((3 : ℂ) + 12 * Complex.I)⁻¹ • exampleNumMat 3 := by
    rw [resolventFamily_example_eq]
    congr 2; simp [exampleDelta_apply]; norm_num
  have hden : ((3 : ℂ) + 12 * Complex.I)⁻¹ =
      ((1 / 51 : ℝ) : ℂ) - ((4 / 51 : ℝ) : ℂ) * Complex.I := by
    apply inv_eq_of_mul_eq_one_right
    apply Complex.ext <;> simp <;> norm_num
  have hmul : G3v = (((1 / 51 : ℝ) : ℂ) - ((4 / 51 : ℝ) : ℂ) * Complex.I) •
      (exampleNumMat 3 *ᵥ v0) := by
    simp only [G3v, hG3, Matrix.smul_mulVec, hden]
  rw [hmul]
  constructor
  · simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, exampleNumMat_apply,
      Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.reduceEq, v0]
    apply Complex.ext <;> simp <;> norm_num
  · simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, exampleNumMat_apply,
      Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.reduceEq, v0]
    apply Complex.ext <;> simp <;> norm_num

private lemma example_Qℂ_apply (i j : Fin 2) :
    (exampleQ.map Complex.ofReal) i j =
      if i = 0 then (if j = 0 then (28 : ℂ) else -5) else (if j = 0 then -5 else 13) := by
  fin_cases i <;> fin_cases j <;> simp

private lemma dotProduct_Q_Gv0 :
    let v0 : Fin 2 → ℂ := fun i ↦ if i = 0 then (2 : ℂ) else -Complex.I
    let G3v := resolventFamily exampleA exampleB 3 *ᵥ v0
    (star G3v ⬝ᵥ ((exampleQ.map Complex.ofReal) *ᵥ G3v)).re = 13979 / 612 := by
  intro v0 G3v
  obtain ⟨h0, h1⟩ := example_G3_mulVec_v0
  change G3v 0 = ((59 / 102 : ℝ) : ℂ) + ((6 / 17 : ℝ) : ℂ) * Complex.I at h0
  change G3v 1 = (-(15 / 34 : ℝ) : ℂ) + ((13 / 17 : ℝ) : ℂ) * Complex.I at h1
  simp only [dotProduct, mulVec, Pi.star_apply, example_Qℂ_apply,
    Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.reduceEq, h0, h1, Complex.star_def,
    map_add, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I,
    Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
  norm_num

/-- Certified lower bound `2 / 5 < ρ_R(A, B)` (`Riccati_final.tex`:331, 359). -/
theorem example_lt_riccatiCovRadius : (2 / 5 : ℝ) < riccatiCovRadius exampleA exampleB := by
  set Qℂ := exampleQ.map Complex.ofReal
  set S := CFC.sqrt Qℂ
  set G3 := resolventFamily exampleA exampleB 3
  set v0 : Fin 2 → ℂ := fun i ↦ if i = 0 then (2 : ℂ) else -Complex.I
  have hv0_quad : (star v0 ⬝ᵥ (Qℂ *ᵥ v0)).re = 125 := by
    simp only [Qℂ, dotProduct, mulVec, Pi.star_apply, Complex.star_def, example_Qℂ_apply,
      Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.reduceEq, v0]
    norm_num [Complex.conj_I]
  have hGv0_quad : (star (G3 *ᵥ v0) ⬝ᵥ (Qℂ *ᵥ (G3 *ᵥ v0))).re = 13979 / 612 :=
    dotProduct_Q_Gv0
  have hnorm_bound : (4 / 25 : ℝ) < ‖S * G3 * S⁻¹‖ ^ 2 := by
    have hpsd := (norm_ellipsoidalConj_le_iff_of_posDef posDef_map_ofReal_exampleQ G3
      (norm_nonneg _)).mp (by rw [ellipsoidalConj_def])
    have hq := (RCLike.nonneg_iff.mp (hpsd.dotProduct_mulVec_nonneg v0)).1
    have hq2 : star v0 ⬝ᵥ ((G3ᴴ * Qℂ * G3) *ᵥ v0) = star (G3 *ᵥ v0) ⬝ᵥ (Qℂ *ᵥ (G3 *ᵥ v0)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_conjTranspose, star_star]
    rw [RCLike.re_to_complex, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
      dotProduct_smul, Complex.real_smul, Complex.sub_re, Complex.re_ofReal_mul, hq2,
      hv0_quad, hGv0_quad] at hq
    linarith
  have hpair : ‖S * G3 * S⁻¹‖ ≤ riccatiCovRadius exampleA exampleB := by
    have hsq := example_ellipsoidalNorm_sq_eq_spectralRadius 3
    let ωSeq : Fin 2 → ℝ := fun j ↦ if j = 0 then -3 else 3
    have hprod : (List.ofFn fun j : Fin 2 ↦ resolventFamily exampleA exampleB (ωSeq j)).prod =
        resolventFamily exampleA exampleB (-3) * resolventFamily exampleA exampleB 3 := by
      simp [List.ofFn_succ, ωSeq]
    have hle := spectralRadius_prod_rpow_resolventFamily_le_riccatiCovRadius
      exampleA_isHurwitzStable (B := exampleB) (k := 2) (by decide) ωSeq
    rw [Nat.cast_ofNat, hprod, ← hsq, ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (norm_nonneg _)] at hle
    exact hle
  have hlt_M : (2 / 5 : ℝ) < ‖S * G3 * S⁻¹‖ := by
    have hsq : (2 / 5 : ℝ) ^ 2 < ‖S * G3 * S⁻¹‖ ^ 2 := by norm_num; exact hnorm_bound
    nlinarith [norm_nonneg (S * G3 * S⁻¹)]
  exact hlt_M.trans_le hpair

/-- Certified lower bound `12 / 25 < sup_{ω ∈ ℝ} ‖G_{A,B}(ω)‖₂` (`Riccati_final.tex`:333). -/
theorem example_lt_sSup_norm :
    (12 / 25 : ℝ) < sSup (Set.range fun ω : ℝ ↦ ‖resolventFamily exampleA exampleB ω‖) := by
  set G3 := resolventFamily exampleA exampleB 3
  set v0 : Fin 2 → ℂ := fun i ↦ if i = 0 then (2 : ℂ) else -Complex.I
  have hv0_norm : (star v0 ⬝ᵥ v0).re = 5 := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Fin.sum_univ_two, Fin.isValue,
      ↓reduceIte, v0]
    norm_num [Complex.conj_I]
  have hGv0_norm : (star (G3 *ᵥ v0) ⬝ᵥ (G3 *ᵥ v0)).re = 379 / 306 := by
    obtain ⟨h0, h1⟩ := example_G3_mulVec_v0
    change (G3 *ᵥ v0) 0 = ((59 / 102 : ℝ) : ℂ) + ((6 / 17 : ℝ) : ℂ) * Complex.I at h0
    change (G3 *ᵥ v0) 1 = (-(15 / 34 : ℝ) : ℂ) + ((13 / 17 : ℝ) : ℂ) * Complex.I at h1
    simp only [dotProduct, Pi.star_apply, Fin.sum_univ_two, Fin.isValue, h0, h1,
      Complex.star_def, map_add, map_mul, map_neg, Complex.conj_ofReal,
      Complex.conj_I, Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    norm_num
  have hpsd := (l2_opNorm_le_iff_posSemidef G3 (norm_nonneg G3)).mp le_rfl
  have hq := (RCLike.nonneg_iff.mp (hpsd.dotProduct_mulVec_nonneg v0)).1
  rw [RCLike.re_to_complex, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, Complex.real_smul, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star, Complex.sub_re,
    Complex.re_ofReal_mul] at hq
  rw [hv0_norm, hGv0_norm] at hq
  have hnorm_sq : (12 / 25 : ℝ) ^ 2 < ‖G3‖ ^ 2 := by linarith
  have hlt_G3 : (12 / 25 : ℝ) < ‖G3‖ := by nlinarith [norm_nonneg G3]
  exact hlt_G3.trans_le (le_csSup (bddAbove_norm_resolventFamily exampleA_isHurwitzStable) ⟨3, rfl⟩)

/-- **Strict separation (`Riccati_final.tex`:329–335)**: for Example 4.1,
`sup_ω r(G_{A,B}(ω)) < ρ_R(A, B) < sup_ω ‖G_{A,B}(ω)‖₂`. -/
theorem example_strict_sandwich :
    sSup (Set.range fun ω : ℝ ↦
        (spectralRadius ℂ (resolventFamily exampleA exampleB ω)).toReal) <
        riccatiCovRadius exampleA exampleB ∧
      riccatiCovRadius exampleA exampleB <
        sSup (Set.range fun ω : ℝ ↦ ‖resolventFamily exampleA exampleB ω‖) := by
  refine ⟨?_, example_riccatiCovRadius_lt.trans example_lt_sSup_norm⟩
  exact example_sSup_spectralRadius_le.trans_lt
    ((by norm_num : (7 / 20 : ℝ) < 2 / 5).trans example_lt_riccatiCovRadius)

/-- `(exampleA, exampleB)` is Riccati-stable (`Riccati_final.tex`:320–362). -/
theorem example_isRiccatiStable : IsRiccatiStable exampleA exampleB :=
  (isRiccatiStable_iff_isHurwitzStable_and_riccatiCovRadius_lt_one exampleA exampleB).mpr
    ⟨exampleA_isHurwitzStable, example_riccatiCovRadius_lt.trans (by norm_num)⟩

private lemma spectralRadius_smul_real_eq {n : Type*} [Fintype n] (c : ℝ) (X : Matrix n n ℂ) :
    (spectralRadius ℂ ((c : ℂ) • X)).toReal = |c| * (spectralRadius ℂ X).toReal := by
  classical
  by_cases hc : c = 0
  · subst hc; simp
  · have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
    have hspec : spectrum ℂ ((c : ℂ) • X) = (c : ℂ) • spectrum ℂ X := by
      ext μ
      simp only [Set.mem_smul_set, smul_eq_mul, spectrum.mem_iff]
      constructor
      · intro hnot
        refine ⟨(c : ℂ)⁻¹ * μ, fun hunit ↦ hnot ?_, by field_simp [hcC]⟩
        have hEq : algebraMap ℂ (Matrix n n ℂ) μ - (c : ℂ) • X =
            ((c : ℂ) • (1 : Matrix n n ℂ)) *
              (algebraMap ℂ (Matrix n n ℂ) ((c : ℂ)⁻¹ * μ) - X) := by
          simp only [Algebra.algebraMap_eq_smul_one, Matrix.mul_sub, Matrix.smul_mul,
            Matrix.one_mul, smul_smul, mul_inv_cancel_left₀ hcC]
        rw [hEq]
        let uC : (Matrix n n ℂ)ˣ :=
          ⟨(c : ℂ) • (1 : Matrix n n ℂ), (c : ℂ)⁻¹ • (1 : Matrix n n ℂ),
            by simp only [Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hcC,
              one_smul],
            by simp only [Matrix.smul_mul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hcC,
              one_smul]⟩
        exact uC.isUnit.mul hunit
      · rintro ⟨ν, hν, rfl⟩ hunit
        apply hν
        have hEq : algebraMap ℂ (Matrix n n ℂ) ν - X =
            ((c : ℂ)⁻¹ • (1 : Matrix n n ℂ)) *
              (algebraMap ℂ (Matrix n n ℂ) ((c : ℂ) * ν) - (c : ℂ) • X) := by
          simp only [Algebra.algebraMap_eq_smul_one, Matrix.mul_sub, Matrix.smul_mul,
            Matrix.one_mul, smul_smul, inv_mul_cancel_left₀ hcC, inv_mul_cancel₀ hcC, one_smul]
        rw [hEq]
        let uCinv : (Matrix n n ℂ)ˣ :=
          ⟨(c : ℂ)⁻¹ • (1 : Matrix n n ℂ), (c : ℂ) • (1 : Matrix n n ℂ),
            by simp only [Matrix.smul_mul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hcC,
              one_smul],
            by simp only [Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hcC,
              one_smul]⟩
        exact uCinv.isUnit.mul hunit
    have hq : ∀ z : ℂ, z ∈ quasispectrum ℂ ((c : ℂ) • X) ↔
        ∃ w ∈ quasispectrum ℂ X, (c : ℂ) * w = z := fun z ↦ by
      simp only [quasispectrum_eq_spectrum_union_zero, Set.mem_union, Set.mem_singleton_iff, hspec,
        Set.mem_smul_set, smul_eq_mul]
      exact ⟨by rintro (⟨w, hw, rfl⟩ | rfl); exacts [⟨w, Or.inl hw, rfl⟩, ⟨0, Or.inr rfl, by simp⟩],
        by rintro ⟨w, hw | rfl, rfl⟩; exacts [Or.inl ⟨w, hw, rfl⟩, Or.inr (by simp)]⟩
    have hrad : spectralRadius ℂ ((c : ℂ) • X) = (‖c‖₊ : ENNReal) * spectralRadius ℂ X := by
      simp only [spectralRadius]
      refine le_antisymm (iSup₂_le fun z hz ↦ ?_) ?_
      · obtain ⟨w, hw, rfl⟩ := (hq z).mp hz
        rw [nnNorm_mul, Complex.nnNorm_real, ENNReal.coe_mul]
        exact mul_le_mul_of_nonneg_left
          (le_iSup₂ (f := fun u _ ↦ (‖u‖₊ : ENNReal)) w hw) (by positivity)
      · rw [ENNReal.mul_iSup]
        refine iSup_le fun w ↦ ?_
        rw [ENNReal.mul_iSup]
        refine iSup_le fun hw ↦ ?_
        rw [← ENNReal.coe_mul, ← Complex.nnNorm_real, ← nnNorm_mul]
        exact le_iSup₂ (f := fun u _ ↦ (‖u‖₊ : ENNReal)) ((c : ℂ) * w)
          ((hq _).mpr ⟨w, hw, rfl⟩)
    rw [hrad, ENNReal.toReal_mul, ENNReal.coe_toReal, coe_nnNorm, Real.norm_eq_abs]

/-- **Scaled strong delay-independent stability without Riccati stability
(`Riccati_final.tex`:356–361)**: for `c = 5 / 2`, `(exampleA, c • exampleB)` satisfies
`exampleA.IsHurwitzStable` and `sup_ω r(G_{exampleA, c • exampleB}(ω)) < 1`, yet
`1 < ρ_R(exampleA, c • exampleB)` and hence `¬ IsRiccatiStable exampleA (c • exampleB)`. -/
theorem example_scaled_strong_not_riccatiStable :
    let c : ℝ := 5 / 2
    exampleA.IsHurwitzStable ∧
      sSup (Set.range fun ω : ℝ ↦
        (spectralRadius ℂ (resolventFamily exampleA (c • exampleB) ω)).toReal) < 1 ∧
      1 < riccatiCovRadius exampleA (c • exampleB) ∧
      ¬ IsRiccatiStable exampleA (c • exampleB) := by
  intro c
  have hspec : sSup (Set.range fun ω : ℝ ↦
      (spectralRadius ℂ (resolventFamily exampleA (c • exampleB) ω)).toReal) < 1 := by
    have hle : sSup (Set.range fun ω : ℝ ↦
        (spectralRadius ℂ (resolventFamily exampleA (c • exampleB) ω)).toReal) ≤ 7 / 8 := by
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨ω, rfl⟩
      dsimp only
      rw [resolventFamily_smul_right, spectralRadius_smul_real_eq]
      have hω : (spectralRadius ℂ (resolventFamily exampleA exampleB ω)).toReal ≤ 7 / 20 :=
        (le_csSup (bddAbove_spectralRadius_resolventFamily exampleA_isHurwitzStable)
          ⟨ω, rfl⟩).trans example_sSup_spectralRadius_le
      have hc : |c| = 5 / 2 := by simp [c]; norm_num
      rw [hc]
      linarith
    linarith
  have hrad : 1 < riccatiCovRadius exampleA (c • exampleB) := by
    rw [riccatiCovRadius_smul_right]
    have hc : |c| = 5 / 2 := by simp [c]; norm_num
    rw [hc]
    linarith [example_lt_riccatiCovRadius]
  refine ⟨exampleA_isHurwitzStable, hspec, hrad, ?_⟩
  intro hRic
  have hlt := ((isRiccatiStable_iff_isHurwitzStable_and_riccatiCovRadius_lt_one _ _).mp hRic).2
  linarith

end CertifiedBounds

end Papers.arxiv_2609_06275
