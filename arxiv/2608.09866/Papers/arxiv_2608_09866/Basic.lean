module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Amine Aouichaoui, Ryan O'Loughlin,
   "Sharp spectral constants for scaled $q$-numerical ranges", arXiv:2608.09866 (v1),
   https://arxiv.org/abs/2608.09866. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CrouzeixPalencia.SpectralConstant
public import PaperLib.Analysis.Matrix.QNumericalRange
public import PaperLib.Analysis.Matrix.WeightedGeometricMean

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Basic Definitions, Condition Numbers, and Similarity-Envelope Functions

This module introduces the foundational definitions and algebraic/analytic lemmas for
`arXiv:2608.09866v1` (*Sharp spectral constants for scaled $q$-numerical ranges*, by Mohamed Amine
Aouichaoui and Ryan O'Loughlin):

1. **Condition number**: `condNumber S = ‖S‖ * ‖S⁻¹‖` for square complex matrices in the Euclidean
   operator norm `Matrix.Norms.L2Operator`, together with nonnegativity, `1 ≤ condNumber S` for
   invertible `S`, inverse/conjugate-transpose invariance, and spectral-power norm formulas for
   positive definite matrices.
2. **Compact-in-open containment**: `CompactSubsetOpen K U` formalizing $K \Subset U$ (`IsCompact K
   ∧ IsOpen U ∧ K ⊆ U`).
3. **Similarity-envelope distortion functions**:
   $\eta(\gamma) = \frac{2}{\gamma + \gamma^{-1}} = \frac{2\gamma}{\gamma^2 + 1}$ and
   $\chi(r) = \frac{1 + \sqrt{1 - r^2}}{r}$, together with strict antitonicity of $\eta$ on
   $[1, \infty)$, the inversion identity $\eta(\chi(r)) = r$, and threshold equivalences.
4. **Universal scaled $q$-spectral constant**: `IsUniversalScaledQSpectralConst` and
   `universalScaledQSpectralConst` ($\mathfrak{C}_q$).

## Main declarations

- `condNumber`, `condNumber_def`, `condNumber_nonneg`, `one_le_condNumber`, `condNumber_pos`,
  `condNumber_one`, `condNumber_inv`, `condNumber_conjTranspose`,
  `l2_opNorm_pos_of_isUnit`, `l2_opNorm_inv_pos_of_isUnit`, `posDef_l2_opNorm_rpow_eq_norm_eigs`,
  `posDef_condNumber_rpow_half_of_eigs_bounds`.
- `CompactSubsetOpen`, `compactSubsetOpen_def`, `compactSubsetOpen_iff`.
- `eta`, `eta_def`, `eta_eq_two_mul_div_sq_add_one`, `eta_one`, `eta_pos`, `eta_le_one`,
  `eta_lt_one`, `eta_strictAntiOn`, `eta_antiOn`.
- `chi`, `chi_def`, `one_le_chi`, `one_lt_chi`, `chi_add_inv`, `inv_chi`, `eta_chi`,
  `lt_chi_iff_lt_eta`, `le_chi_iff_le_eta`.
- `IsUniversalScaledQSpectralConst`, `isUniversalScaledQSpectralConst_def`,
  `isUniversalScaledQSpectralConst_iff`, `universalScaledQSpectralConst`,
  `universalScaledQSpectralConst_def`.

## Source correspondence

- `sharp_similarity_transfer_scaled_q_numerical_ranges.tex` (`arXiv:2608.09866v1`):
  - Section 2 (`sharp_similarity_transfer_scaled_q_numerical_ranges.tex:186-189`): condition
    number $\kappa(S)$ (`condNumber`).
  - Section 2, Eq. (2.1) (`sharp_similarity_transfer_scaled_q_numerical_ranges.tex:274-277`):
    distortion function $\eta(\gamma)$ (`eta`).
  - Section 2, Eq. (2.6)–(2.7)
    (`sharp_similarity_transfer_scaled_q_numerical_ranges.tex:388-396`): inverse $\chi(r)$ (`chi`).
  - Section 2 (`sharp_similarity_transfer_scaled_q_numerical_ranges.tex:415-416`): compact
    containment $K \Subset U$ (`CompactSubsetOpen`).
  - Section 4 (`sharp_similarity_transfer_scaled_q_numerical_ranges.tex:711-713`): universal
    scaled $q$-spectral constant $\mathfrak{C}_q$ (`IsUniversalScaledQSpectralConst`,
    `universalScaledQSpectralConst`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter Set Topology
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator InnerProductSpace

namespace Papers.arxiv_2608_09866

/-! ### 1. Matrix Condition Number and Positive-Definite Spectral Bounds -/

section ConditionNumber

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Condition number $\kappa(S) = \|S\| \, \|S^{-1}\|$ of a complex square matrix in the Euclidean
operator norm. -/
@[nolint defsWithUnderscore]
def condNumber (S : Matrix n n ℂ) : ℝ :=
  ‖S‖ * ‖S⁻¹‖

/-- Definitional expansion of `condNumber`. -/
theorem condNumber_def (S : Matrix n n ℂ) : condNumber S = ‖S‖ * ‖S⁻¹‖ := by
  rw [condNumber]

/-- The condition number is unconditionally nonnegative. -/
theorem condNumber_nonneg (S : Matrix n n ℂ) : 0 ≤ condNumber S := by
  rw [condNumber_def]
  exact mul_nonneg (norm_nonneg S) (norm_nonneg S⁻¹)

/-- The identity matrix has Euclidean operator norm `1` on any nonempty index type. -/
theorem l2_opNorm_one [Nonempty n] : ‖(1 : Matrix n n ℂ)‖ = 1 := by
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  simp

/-- Any invertible matrix (`IsUnit S.det`) on a nonempty index type has strictly positive
Euclidean operator norm. -/
theorem l2_opNorm_pos_of_isUnit [Nonempty n] {S : Matrix n n ℂ} (hS : IsUnit S.det) :
    0 < ‖S‖ := by
  by_contra hle
  have h0 : ‖S‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg S)
  have hS0 : S = 0 := norm_eq_zero.mp h0
  obtain ⟨i₀⟩ := (inferInstance : Nonempty n)
  rw [hS0, @Matrix.det_zero n _ _ ℂ _ ⟨i₀⟩] at hS
  exact not_isUnit_zero hS

/-- The inverse of an invertible matrix on a nonempty index type has strictly positive Euclidean
operator norm. -/
theorem l2_opNorm_inv_pos_of_isUnit [Nonempty n] {S : Matrix n n ℂ} (hS : IsUnit S.det) :
    0 < ‖S⁻¹‖ := by
  refine l2_opNorm_pos_of_isUnit ?_
  rw [Matrix.det_nonsing_inv]
  exact hS.ringInverse

/-- Every invertible matrix on a nonempty index type satisfies `1 ≤ condNumber S`. -/
theorem one_le_condNumber [Nonempty n] {S : Matrix n n ℂ} (hS : IsUnit S.det) :
    1 ≤ condNumber S := by
  rw [condNumber_def]
  calc (1 : ℝ) = ‖(1 : Matrix n n ℂ)‖ := l2_opNorm_one.symm
    _ = ‖S * S⁻¹‖ := by rw [Matrix.mul_nonsing_inv S hS]
    _ ≤ ‖S‖ * ‖S⁻¹‖ := norm_mul_le S S⁻¹

/-- Every invertible matrix on a nonempty index type satisfies `0 < condNumber S`. -/
theorem condNumber_pos [Nonempty n] {S : Matrix n n ℂ} (hS : IsUnit S.det) :
    0 < condNumber S :=
  lt_of_lt_of_le zero_lt_one (one_le_condNumber hS)

/-- The identity matrix has condition number `1` on any nonempty index type. -/
@[simp]
theorem condNumber_one [Nonempty n] : condNumber (1 : Matrix n n ℂ) = 1 := by
  have hinv1 : (1 : Matrix n n ℂ)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (Matrix.one_mul (1 : Matrix n n ℂ))
  rw [condNumber_def, hinv1, l2_opNorm_one, mul_one]

/-- Inversion preserves the condition number of an invertible matrix. -/
theorem condNumber_inv {S : Matrix n n ℂ} (hS : IsUnit S.det) :
    condNumber S⁻¹ = condNumber S := by
  rw [condNumber_def, condNumber_def, Matrix.nonsing_inv_nonsing_inv S hS, mul_comm]

private lemma l2_opNorm_conjTranspose (S : Matrix n n ℂ) : ‖Sᴴ‖ = ‖S‖ := by
  rw [← Matrix.star_eq_conjTranspose, norm_star]

/-- Conjugate transpose preserves the condition number. -/
theorem condNumber_conjTranspose (S : Matrix n n ℂ) : condNumber Sᴴ = condNumber S := by
  rw [condNumber_def, condNumber_def, ← Matrix.conjTranspose_nonsing_inv,
    l2_opNorm_conjTranspose, l2_opNorm_conjTranspose]

private theorem l2_opNorm_unitary_conj_eq {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ)
    (D : Matrix n n ℂ) : ‖U * D * Uᴴ‖ = ‖D‖ := by
  have hU1 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hU2 : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hUnorm : ‖U‖ ≤ 1 := by
    have h1_le : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
      rcases isEmpty_or_nonempty n with _ | _
      · rw [Subsingleton.elim (1 : Matrix n n ℂ) 0, norm_zero]
        exact zero_le_one
      · rw [l2_opNorm_one]
    have hsq : ‖U‖ * ‖U‖ ≤ 1 := by
      rw [← CStarRing.norm_star_mul_self, hU1]
      exact h1_le
    nlinarith [norm_nonneg U]
  have hUstar_norm : ‖Uᴴ‖ ≤ 1 := by
    rwa [l2_opNorm_conjTranspose]
  refine le_antisymm ?_ ?_
  · calc ‖U * D * Uᴴ‖ ≤ ‖U * D‖ * ‖Uᴴ‖ := norm_mul_le _ _
      _ ≤ (‖U‖ * ‖D‖) * ‖Uᴴ‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * ‖D‖) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hUnorm (norm_nonneg _)) hUstar_norm
            (norm_nonneg _) (by positivity)
      _ = ‖D‖ := by ring
  · have hD : D = Uᴴ * (U * D * Uᴴ) * U := by
      rw [← Matrix.star_eq_conjTranspose]
      calc D = 1 * D * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
        _ = (star U * U) * D * (star U * U) := by rw [hU1]
        _ = star U * (U * D * star U) * U := by simp only [Matrix.mul_assoc]
    calc ‖D‖ = ‖Uᴴ * (U * D * Uᴴ) * U‖ := by rw [← hD]
      _ ≤ ‖Uᴴ * (U * D * Uᴴ)‖ * ‖U‖ := norm_mul_le _ _
      _ ≤ (‖Uᴴ‖ * ‖U * D * Uᴴ‖) * ‖U‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * ‖U * D * Uᴴ‖) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hUstar_norm (norm_nonneg _)) hUnorm
            (norm_nonneg _) (by positivity)
      _ = ‖U * D * Uᴴ‖ := by ring

/-- For a positive definite matrix `H` and real exponent `t`, the Euclidean operator norm of
`H ^ t` equals the sup-norm of the eigenvalue powers `i ↦ (hH.isHermitian.eigenvalues i) ^ t`. -/
theorem posDef_l2_opNorm_rpow_eq_norm_eigs {H : Matrix n n ℂ} (hH : H.PosDef) (t : ℝ) :
    ‖H ^ t‖ = ‖fun i : n ↦ hH.isHermitian.eigenvalues i ^ t‖ := by
  have hspec : H ^ t = (hH.isHermitian.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun i ↦ ((hH.isHermitian.eigenvalues i ^ t : ℝ) : ℂ)) *
      (hH.isHermitian.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
    rw [CFC.rpow_eq_cfc_real hH.posSemidef.nonneg, hH.isHermitian.cfc_eq,
      Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    rfl
  rw [hspec, l2_opNorm_unitary_conj_eq hH.isHermitian.eigenvectorUnitary.2,
    Matrix.l2_opNorm_diagonal]
  simp only [Pi.norm_def, Complex.nnNorm_real]

/-- If `H` is positive definite with all eigenvalues in `[γ⁻¹, γ]` (`γ ≥ 1`) and both endpoints
attained, then `H ^ (1 / 2)` is positive definite with condition number `γ`. -/
theorem posDef_condNumber_rpow_half_of_eigs_bounds {H : Matrix n n ℂ}
    (hH : H.PosDef) {γ : ℝ} (hγ : 1 ≤ γ)
    (hH_le : ∀ i, hH.isHermitian.eigenvalues i ≤ γ)
    (hH_ge : ∀ i, γ⁻¹ ≤ hH.isHermitian.eigenvalues i)
    (hH_max : ∃ i, hH.isHermitian.eigenvalues i = γ)
    (hH_min : ∃ i, hH.isHermitian.eigenvalues i = γ⁻¹) :
    condNumber (H ^ ((1 : ℝ) / 2)) = γ := by
  have hγ_pos : 0 < γ := lt_of_lt_of_le zero_lt_one hγ
  have hsqrt_pos : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ_pos
  have hinv_eq : (H ^ ((1 : ℝ) / 2))⁻¹ = H ^ (-(1 : ℝ) / 2) := by
    rw [Matrix.nonsing_inv_eq_ringInverse,
      CFC.inverse_rpow H ((1 : ℝ) / 2) hH.isStrictlyPositive]
    ring_nf
  have hnorm_half : ‖H ^ ((1 : ℝ) / 2)‖ = Real.sqrt γ := by
    rw [posDef_l2_opNorm_rpow_eq_norm_eigs hH ((1 : ℝ) / 2)]
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg hsqrt_pos.le]
      intro i
      have hpos : 0 < hH.isHermitian.eigenvalues i := hH.eigenvalues_pos i
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), ← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_sqrt (hH_le i)
    · obtain ⟨i₀, hi₀⟩ := hH_max
      calc Real.sqrt γ = ‖hH.isHermitian.eigenvalues i₀ ^ ((1 : ℝ) / 2)‖ := by
            rw [hi₀, Real.norm_of_nonneg (Real.rpow_nonneg hγ_pos.le _), ← Real.sqrt_eq_rpow]
        _ ≤ ‖fun i : n ↦ hH.isHermitian.eigenvalues i ^ ((1 : ℝ) / 2)‖ :=
            norm_le_pi_norm (fun i : n ↦ hH.isHermitian.eigenvalues i ^ ((1 : ℝ) / 2)) i₀
  have hnorm_nhalf : ‖(H ^ ((1 : ℝ) / 2))⁻¹‖ = Real.sqrt γ := by
    rw [hinv_eq, posDef_l2_opNorm_rpow_eq_norm_eigs hH (-(1 : ℝ) / 2)]
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg hsqrt_pos.le]
      intro i
      have hpos : 0 < hH.isHermitian.eigenvalues i := hH.eigenvalues_pos i
      have hrpow : hH.isHermitian.eigenvalues i ^ (-(1 : ℝ) / 2) =
          Real.sqrt (hH.isHermitian.eigenvalues i)⁻¹ := by
        rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hpos.le,
          ← Real.sqrt_eq_rpow, Real.sqrt_inv]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), hrpow]
      exact Real.sqrt_le_sqrt ((inv_le_comm₀ hγ_pos hpos).mp (hH_ge i))
    · obtain ⟨i₁, hi₁⟩ := hH_min
      have hrpow : hH.isHermitian.eigenvalues i₁ ^ (-(1 : ℝ) / 2) = Real.sqrt γ := by
        rw [hi₁, show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring,
          Real.rpow_neg (inv_nonneg.mpr hγ_pos.le), Real.inv_rpow hγ_pos.le,
          inv_inv, ← Real.sqrt_eq_rpow]
      calc Real.sqrt γ = ‖hH.isHermitian.eigenvalues i₁ ^ (-(1 : ℝ) / 2)‖ := by
            rw [hrpow, Real.norm_of_nonneg hsqrt_pos.le]
        _ ≤ ‖fun i : n ↦ hH.isHermitian.eigenvalues i ^ (-(1 : ℝ) / 2)‖ :=
            norm_le_pi_norm (fun i : n ↦ hH.isHermitian.eigenvalues i ^ (-(1 : ℝ) / 2)) i₁
  rw [condNumber_def, hnorm_half, hnorm_nhalf, Real.mul_self_sqrt hγ_pos.le]

end ConditionNumber

/-! ### 2. Compact-in-Open Containment -/

/-- Compact-in-open containment $K \Subset U$: `K` is compact, `U` is open, and `K ⊆ U`. -/
@[nolint defsWithUnderscore]
def CompactSubsetOpen (K U : Set ℂ) : Prop :=
  IsCompact K ∧ IsOpen U ∧ K ⊆ U

/-- Definitional expansion of `CompactSubsetOpen`. -/
theorem compactSubsetOpen_def (K U : Set ℂ) :
    CompactSubsetOpen K U = (IsCompact K ∧ IsOpen U ∧ K ⊆ U) := by
  rw [CompactSubsetOpen]

/-- Characterization of `CompactSubsetOpen`. -/
@[simp, grind =]
theorem compactSubsetOpen_iff {K U : Set ℂ} :
    CompactSubsetOpen K U ↔ IsCompact K ∧ IsOpen U ∧ K ⊆ U := by
  rw [CompactSubsetOpen]

/-! ### 3. Similarity-Envelope Distortion Functions $\eta$ and $\chi$ -/

/-- The similarity-envelope parameter $\eta(\gamma) = \frac{2}{\gamma + \gamma^{-1}}$. -/
@[nolint defsWithUnderscore]
def eta (γ : ℝ) : ℝ :=
  2 / (γ + γ⁻¹)

/-- Definitional expansion of `eta`. -/
theorem eta_def (γ : ℝ) : eta γ = 2 / (γ + γ⁻¹) := by
  rw [eta]

/-- Rational form $\eta(\gamma) = \frac{2\gamma}{\gamma^2 + 1}$ for $\gamma \ne 0$. -/
theorem eta_eq_two_mul_div_sq_add_one {γ : ℝ} (hγ : γ ≠ 0) :
    eta γ = 2 * γ / (γ ^ 2 + 1) := by
  rw [eta_def]
  field_simp [hγ]

/-- At $\gamma = 1$, $\eta(1) = 1$. -/
@[simp]
theorem eta_one : eta 1 = 1 := by
  rw [eta_def]
  norm_num

/-- Positivity of $\eta(\gamma)$ for $\gamma > 0$. -/
theorem eta_pos {γ : ℝ} (hγ : 0 < γ) : 0 < eta γ := by
  rw [eta_def]
  positivity

/-- Upper bound $\eta(\gamma) \le 1$ for $\gamma > 0$. -/
theorem eta_le_one {γ : ℝ} (hγ : 0 < γ) : eta γ ≤ 1 := by
  rw [eta_eq_two_mul_div_sq_add_one hγ.ne', div_le_one (by positivity)]
  nlinarith [sq_nonneg (γ - 1)]

/-- Strict upper bound $\eta(\gamma) < 1$ for $\gamma > 1$. -/
theorem eta_lt_one {γ : ℝ} (hγ : 1 < γ) : eta γ < 1 := by
  have hpos : 0 < γ := lt_trans zero_lt_one hγ
  rw [eta_eq_two_mul_div_sq_add_one hpos.ne', div_lt_one (by positivity)]
  nlinarith [sq_nonneg (γ - 1)]

/-- The function $\eta$ is strictly decreasing on $[1, \infty)$. -/
theorem eta_strictAntiOn : StrictAntiOn eta (Set.Ici 1) := by
  intro a ha b hb hab
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb
  rw [eta_eq_two_mul_div_sq_add_one hb_pos.ne', eta_eq_two_mul_div_sq_add_one ha_pos.ne',
    div_lt_div_iff₀ (by positivity) (by positivity)]
  have h1 : 1 < a * b := by
    nlinarith [show (1 : ℝ) ≤ a from ha, show 1 < b from lt_of_le_of_lt ha hab]
  nlinarith [sub_pos.mpr hab]

/-- The function $\eta$ is antitone on $[1, \infty)$. -/
theorem eta_antiOn : AntitoneOn eta (Set.Ici 1) :=
  eta_strictAntiOn.antitoneOn

/-- The inverse distortion function $\chi(r) = \frac{1 + \sqrt{1 - r^2}}{r}$ for $0 < r \le 1$. -/
@[nolint defsWithUnderscore]
def chi (r : ℝ) : ℝ :=
  (1 + Real.sqrt (1 - r ^ 2)) / r

/-- Definitional expansion of `chi`. -/
theorem chi_def (r : ℝ) : chi r = (1 + Real.sqrt (1 - r ^ 2)) / r := by
  rw [chi]

/-- For $0 < r \le 1$, $1 \le \chi(r)$. -/
theorem one_le_chi {r : ℝ} (hr0 : 0 < r) (_hr1 : r ≤ 1) : 1 ≤ chi r := by
  rw [chi_def, one_le_div hr0]
  linarith [Real.sqrt_nonneg (1 - r ^ 2)]

/-- For $0 < r < 1$, $1 < \chi(r)$. -/
theorem one_lt_chi {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : 1 < chi r := by
  rw [chi_def, one_lt_div hr0]
  have hs : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  linarith

/-- Reciprocal identity $\chi(r)^{-1} = \frac{r}{1 + \sqrt{1 - r^2}}$. -/
theorem inv_chi (r : ℝ) :
    (chi r)⁻¹ = r / (1 + Real.sqrt (1 - r ^ 2)) := by
  rw [chi_def, inv_div]

/-- Sum identity $\chi(r) + \chi(r)^{-1} = \frac{2}{r}$ for $0 < r \le 1$. -/
theorem chi_add_inv {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    chi r + (chi r)⁻¹ = 2 / r := by
  have hs_nn : 0 ≤ 1 - r ^ 2 := by nlinarith
  have hs_pos : 0 < 1 + Real.sqrt (1 - r ^ 2) := by linarith [Real.sqrt_nonneg (1 - r ^ 2)]
  rw [inv_chi r, chi_def]
  field_simp [hr0.ne', hs_pos.ne']
  nlinarith [Real.sq_sqrt hs_nn]

/-- Right-inverse identity $\eta(\chi(r)) = r$ for $0 < r \le 1$. -/
theorem eta_chi {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) : eta (chi r) = r := by
  rw [eta_def, chi_add_inv hr0 hr1]
  field_simp [hr0.ne']

/-- Threshold equivalence: for $0 < r < 1$ and $1 \le \gamma$,
$\gamma < \chi(r) \iff r < \eta(\gamma)$. -/
theorem lt_chi_iff_lt_eta {r γ : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hγ : 1 ≤ γ) :
    γ < chi r ↔ r < eta γ := by
  have hchi_mem : chi r ∈ Set.Ici (1 : ℝ) := one_le_chi hr0 hr1.le
  constructor
  · intro hlt
    rw [← eta_chi hr0 hr1.le]
    exact eta_strictAntiOn hγ hchi_mem hlt
  · intro hlt
    by_contra hge
    push Not at hge
    have hanti := eta_antiOn hchi_mem hγ hge
    rw [eta_chi hr0 hr1.le] at hanti
    linarith

/-- Non-strict threshold equivalence: for $0 < r \le 1$ and $1 \le \gamma$,
$\gamma \le \chi(r) \iff r \le \eta(\gamma)$. -/
theorem le_chi_iff_le_eta {r γ : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hγ : 1 ≤ γ) :
    γ ≤ chi r ↔ r ≤ eta γ := by
  have hchi_mem : chi r ∈ Set.Ici (1 : ℝ) := one_le_chi hr0 hr1
  constructor
  · intro hle
    rw [← eta_chi hr0 hr1]
    exact eta_antiOn hγ hchi_mem hle
  · intro hle
    by_contra hgt
    push Not at hgt
    have hanti := eta_strictAntiOn hchi_mem hγ hgt
    rw [eta_chi hr0 hr1] at hanti
    linarith

/-! ### 4. Universal Scaled $q$-Spectral Constant $\mathfrak{C}_q$ -/

/-- `C` is a universal scaled $q$-spectral constant (in universe `u`) if `1 ≤ C` and
`A.scaledQNumericalRange q` is a `C`-spectral set for every `n : Type u` with `2 ≤ Fintype.card n`
and every `A : Matrix n n ℂ`. -/
@[nolint defsWithUnderscore]
def IsUniversalScaledQSpectralConst.{u} (q : ℂ) (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ (n : Type u) [Fintype n] [DecidableEq n],
    2 ≤ Fintype.card n → ∀ (A : Matrix n n ℂ),
      A.IsCSpectralSet (A.scaledQNumericalRange q) C

/-- Definitional expansion of `IsUniversalScaledQSpectralConst`. -/
theorem isUniversalScaledQSpectralConst_def.{u} (q : ℂ) (C : ℝ) :
    IsUniversalScaledQSpectralConst.{u} q C =
      (1 ≤ C ∧ ∀ (n : Type u) [Fintype n] [DecidableEq n],
        2 ≤ Fintype.card n → ∀ (A : Matrix n n ℂ),
          A.IsCSpectralSet (A.scaledQNumericalRange q) C) := by
  rw [IsUniversalScaledQSpectralConst]

/-- Characterization of `IsUniversalScaledQSpectralConst`. -/
@[simp, grind =]
theorem isUniversalScaledQSpectralConst_iff.{u} {q : ℂ} {C : ℝ} :
    IsUniversalScaledQSpectralConst.{u} q C ↔
      1 ≤ C ∧ ∀ (n : Type u) [Fintype n] [DecidableEq n],
        2 ≤ Fintype.card n → ∀ (A : Matrix n n ℂ),
          A.IsCSpectralSet (A.scaledQNumericalRange q) C := by
  rw [IsUniversalScaledQSpectralConst]

/-- The least universal scaled $q$-spectral constant $\mathfrak{C}_q$ (in universe `u`). -/
@[nolint defsWithUnderscore]
def universalScaledQSpectralConst.{u} (q : ℂ) : ℝ :=
  sInf {C : ℝ | IsUniversalScaledQSpectralConst.{u} q C}

/-- Definitional expansion of `universalScaledQSpectralConst`. -/
theorem universalScaledQSpectralConst_def.{u} (q : ℂ) :
    universalScaledQSpectralConst.{u} q =
      sInf {C : ℝ | IsUniversalScaledQSpectralConst.{u} q C} := by
  rw [universalScaledQSpectralConst]

end Papers.arxiv_2608_09866

end
