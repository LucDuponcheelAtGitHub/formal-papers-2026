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

public import Papers.arxiv_2609_06275.EllipsoidalDuality

/-!
# Finite-Word Spectral Radius Lower Bounds for the Covariance Radius

This module defines the suffix-product direction chain `wordChainVec`, proves the eigenvector
telescoping covariance identity `sum_mul_rankOneCov_conjTranspose_wordChainVec`, deduces the
finite-word spectral radius lower bound `spectralRadius_prod_rpow_le_covRadius` (`lem:word`) and
its `k = 1` pointwise corollaries, and exhibits a nontrivial `Fin 2` nilpotent family with
pointwise spectral radius `0` and covariance radius `1`.

## Main declarations

- `Papers.arxiv_2609_06275.wordChainVec`, `wordChainVec_def`, `wordChainVec_apply`,
  `exists_wordChainVec_ne_zero`, `sum_mul_rankOneCov_conjTranspose_wordChainVec`.
- `Papers.arxiv_2609_06275.spectralRadius_prod_rpow_le_covRadius`,
  `spectralRadius_list_prod_rpow_le_covRadius`, `spectralRadius_sq_mem_covBalanceSet`,
  `spectralRadius_le_covRadius`, `sSup_spectralRadius_le_covRadius`.
- `Papers.arxiv_2609_06275.exists_nilpotent_family_covRadius_eq_one_fin_two`.

## Source correspondence

`arXiv:2609.06275v2`, Section 2 (lines 191–213 of `Riccati_final.tex`):
- `\label{lem:word}` (lines 193–212): `wordChainVec`,
  `sum_mul_rankOneCov_conjTranspose_wordChainVec`, `spectralRadius_prod_rpow_le_covRadius`,
  `spectralRadius_list_prod_rpow_le_covRadius`, `spectralRadius_le_covRadius`,
  `sSup_spectralRadius_le_covRadius`.

## Formalization Notes

None.
-/

public section

open Filter Matrix Topology
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator Pointwise

namespace Papers.arxiv_2609_06275

section WordBounds

section DecidableWord

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The scaled suffix-product direction chain `z_j = √(t ^ j) • ((X_{j+2} ⋯ X_k) *ᵥ v)` along a
word `X : Fin k → Matrix n n ℂ`. -/
noncomputable def wordChainVec {k : ℕ} (X : Fin k → Matrix n n ℂ) (t : ℝ) (v : n → ℂ)
    (j : Fin k) : n → ℂ :=
  Real.sqrt (t ^ (j : ℕ)) • (((List.ofFn X).drop ((j : ℕ) + 1)).prod *ᵥ v)

/-- Definitional unfolding of `wordChainVec`. -/
theorem wordChainVec_def {k : ℕ} (X : Fin k → Matrix n n ℂ) (t : ℝ) (v : n → ℂ) (j : Fin k) :
    wordChainVec X t v j =
      Real.sqrt (t ^ (j : ℕ)) • (((List.ofFn X).drop ((j : ℕ) + 1)).prod *ᵥ v) := by
  rfl

@[simp, grind =]
theorem wordChainVec_apply {k : ℕ} (X : Fin k → Matrix n n ℂ) (t : ℝ) (v : n → ℂ) (j : Fin k)
    (i : n) :
    wordChainVec X t v j i =
      Real.sqrt (t ^ (j : ℕ)) * (((List.ofFn X).drop ((j : ℕ) + 1)).prod *ᵥ v) i := by
  simp [wordChainVec_def, Complex.real_smul]

/-- If `v ≠ 0` and `0 < t`, the chain `wordChainVec X t v` is not identically zero. -/
theorem exists_wordChainVec_ne_zero {k : ℕ} (hk : 1 ≤ k) (X : Fin k → Matrix n n ℂ)
    {t : ℝ} (ht : 0 < t) {v : n → ℂ} (hv : v ≠ 0) :
    ∃ j : Fin k, wordChainVec X t v j ≠ 0 := by
  let jLast : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
  refine ⟨jLast, ?_⟩
  have hdrop : (List.ofFn X).drop ((jLast : ℕ) + 1) = [] :=
    List.drop_eq_nil_of_le (by simp [jLast]; omega)
  rw [wordChainVec_def, hdrop, List.prod_nil, Matrix.one_mulVec]
  exact smul_ne_zero (Real.sqrt_pos.mpr (pow_pos ht _)).ne' hv

/-- **Eigenvector telescoping covariance identity for matrix words**: if
`(X₁ ⋯ Xₖ) *ᵥ v = μ • v` with `0 ≤ t` and `‖μ‖ ^ 2 = t ^ k`, then `z = wordChainVec X t v`
satisfies `∑ j, X_j z_j z_jᴴ X_jᴴ = t • ∑ j, z_j z_jᴴ`. -/
theorem sum_mul_rankOneCov_conjTranspose_wordChainVec {k : ℕ} (hk : 1 ≤ k)
    (X : Fin k → Matrix n n ℂ) {v : n → ℂ} {μ : ℂ}
    (hv : (List.ofFn X).prod *ᵥ v = μ • v) {t : ℝ} (ht : 0 ≤ t) (hμt : ‖μ‖ ^ 2 = t ^ k) :
    ∑ j : Fin k, X j * rankOneCov (wordChainVec X t v j) * (X j)ᴴ =
      (t : ℂ) • ∑ j : Fin k, rankOneCov (wordChainVec X t v j) := by
  cases k with
  | zero => omega
  | succ m =>
    let u : ℕ → n → ℂ := fun r ↦ ((List.ofFn X).drop r).prod *ᵥ v
    have hu_zero : u 0 = μ • u (m + 1) := by
      have hdrop_end : (List.ofFn X).drop (m + 1) = [] := by simp
      simp only [u, List.drop_zero, hv, hdrop_end, List.prod_nil, Matrix.one_mulVec]
    have hu_step : ∀ j : Fin (m + 1), X j *ᵥ u ((j : ℕ) + 1) = u (j : ℕ) := fun j ↦ by
      have hj_lt : (j : ℕ) < (List.ofFn X).length := by simp only [List.length_ofFn]; exact j.isLt
      have hcons : (List.ofFn X).drop (j : ℕ) = X j :: (List.ofFn X).drop ((j : ℕ) + 1) := by
        rw [List.drop_eq_getElem_cons hj_lt, List.getElem_ofFn]
      simp only [u, hcons, List.prod_cons, ← Matrix.mulVec_mulVec]
    have hlhs : ∑ j : Fin (m + 1), X j * rankOneCov (wordChainVec X t v j) * (X j)ᴴ =
        ∑ j : Fin (m + 1), (t ^ (j : ℕ)) • rankOneCov (u (j : ℕ)) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [mul_rankOneCov_conjTranspose, wordChainVec_def, Matrix.mulVec_smul, hu_step j,
          rankOneCov_real_smul, Real.sq_sqrt (pow_nonneg ht _)]
    have hrhs : ∑ j : Fin (m + 1), rankOneCov (wordChainVec X t v j) =
        ∑ j : Fin (m + 1), (t ^ (j : ℕ)) • rankOneCov (u ((j : ℕ) + 1)) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [wordChainVec_def, rankOneCov_real_smul, Real.sq_sqrt (pow_nonneg ht _)]
    rw [hlhs, hrhs, Fin.sum_univ_succ, Fin.sum_univ_castSucc, Complex.coe_smul, smul_add,
      Finset.smul_sum]
    simp only [Fin.val_zero, pow_zero, hu_zero, rankOneCov_smul, hμt, Fin.val_succ,
      Fin.val_castSucc, Fin.val_last, smul_smul, one_mul, pow_succ']
    abel

/-- **Finite-word spectral radius lower bound**: for every compact set `S` of `n × n` complex
matrices containing `0`, every `k ≥ 1`, and every `X : Fin k → Matrix n n ℂ` in `S`,
`((spectralRadius ℂ (List.ofFn X).prod).toReal) ^ (1 / (k : ℝ)) ≤ covRadius S`. -/
theorem spectralRadius_prod_rpow_le_covRadius {S : Set (Matrix n n ℂ)} (hK : IsCompact S)
    (h0 : (0 : Matrix n n ℂ) ∈ S) {k : ℕ} (hk : 1 ≤ k) (X : Fin k → Matrix n n ℂ)
    (hX : ∀ j, X j ∈ S) :
    ((spectralRadius ℂ (List.ofFn X).prod).toReal) ^ ((1 : ℝ) / (k : ℝ)) ≤ covRadius S := by
  have hk_ne : (1 : ℝ) / (k : ℝ) ≠ 0 := one_div_ne_zero (by exact_mod_cast (by omega : k ≠ 0))
  rcases isEmpty_or_nonempty n with _ | _
  · rw [spectrum.SpectralRadius.of_subsingleton, ENNReal.toReal_zero, Real.zero_rpow hk_ne]
    exact covRadius_nonneg S
  · set W := (List.ofFn X).prod
    set r := (spectralRadius ℂ W).toReal with hr_def
    have hr_nonneg : 0 ≤ r := ENNReal.toReal_nonneg
    rcases hr_nonneg.eq_or_lt with hr0 | hr_pos
    · rw [← hr0, Real.zero_rpow hk_ne]; exact covRadius_nonneg S
    · obtain ⟨μ, v, hv_ne, hv_eig, hμ_norm, _⟩ := exists_eigenvector_norm_eq_spectralRadius W
      set ρ := r ^ ((1 : ℝ) / (k : ℝ))
      set t := ρ ^ 2
      have ht_pos : 0 < t := sq_pos_of_pos (Real.rpow_pos_of_pos hr_pos _)
      have hμt : ‖μ‖ ^ 2 = t ^ k := by
        have hk_real_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
        have hρk : ρ ^ k = r := by
          rw [← Real.rpow_natCast ρ k, ← Real.rpow_mul hr_pos.le,
            one_div_mul_cancel hk_real_ne, Real.rpow_one]
        rw [hμ_norm, ← hr_def, ← hρk, ← pow_mul, mul_comm, pow_mul]
      have hbal_psd : (∑ j, X j * rankOneCov (wordChainVec X t v j) * (X j)ᴴ -
          (t : ℂ) • ∑ j, rankOneCov (wordChainVec X t v j)).PosSemidef := by
        rw [sum_mul_rankOneCov_conjTranspose_wordChainVec hk X hv_eig ht_pos.le hμt, sub_self]
        exact Matrix.PosSemidef.zero
      rw [covRadius_eq_sInf_sSup_ellipsoidalNorm hK h0]
      refine le_csInf ⟨_, 1, Matrix.PosDef.one, rfl⟩ ?_
      rintro _ ⟨H, hH, rfl⟩
      have hg0 := sSup_ellipsoidalNorm_nonneg hK h0 H
      exact le_of_sq_le_sq
        (le_sq_of_posSemidef_sum_cov_sub_of_posDef hH hg0
          (fun j ↦ by
            rw [ellipsoidalConj_def]
            exact le_csSup (bddAbove_ellipsoidalNorm_image hK H) ⟨X j, hX j, rfl⟩)
          (exists_wordChainVec_ne_zero hk X ht_pos hv_ne) hbal_psd) hg0

/-- `List` formulation of the finite-word spectral radius lower bound for every nonempty list `L`
with entries in a compact set `S` containing `0`. -/
theorem spectralRadius_list_prod_rpow_le_covRadius {S : Set (Matrix n n ℂ)} (hK : IsCompact S)
    (h0 : (0 : Matrix n n ℂ) ∈ S) {L : List (Matrix n n ℂ)} (hL : L ≠ [])
    (hLS : ∀ X ∈ L, X ∈ S) :
    ((spectralRadius ℂ L.prod).toReal) ^ ((1 : ℝ) / (L.length : ℝ)) ≤ covRadius S := by
  simpa only [List.ofFn_get] using
    spectralRadius_prod_rpow_le_covRadius hK h0 (List.length_pos_iff.mpr hL) L.get
      (fun j ↦ hLS _ (L.get_mem j))

end DecidableWord

section PointwiseCorollaries

variable {n : Type*} [Fintype n]

/-- On a nonempty index type, `(spectralRadius ℂ X).toReal ^ 2 ∈ covBalanceSet S` for `X ∈ S`. -/
theorem spectralRadius_sq_mem_covBalanceSet [Nonempty n] {S : Set (Matrix n n ℂ)}
    {X : Matrix n n ℂ} (hX : X ∈ S) :
    (spectralRadius ℂ X).toReal ^ 2 ∈ covBalanceSet S := by
  obtain ⟨_, z, hz_ne, _, _, hcov⟩ := exists_eigenvector_norm_eq_spectralRadius X
  refine mem_covBalanceSet_iff.mpr ⟨sq_nonneg _, 1, le_rfl, Nat.le_add_left 1 _, fun _ ↦ X,
    fun _ ↦ z, fun _ ↦ hX, ⟨(0 : Fin 1), hz_ne⟩, ?_⟩
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hcov,
    Complex.coe_smul, sub_self]
  exact Matrix.PosSemidef.zero

/-- Pointwise spectral radius lower bound `(spectralRadius ℂ X).toReal ≤ covRadius S` (`k = 1` case
of the word bound). -/
theorem spectralRadius_le_covRadius {S : Set (Matrix n n ℂ)} (hK : IsCompact S)
    (h0 : (0 : Matrix n n ℂ) ∈ S) {X : Matrix n n ℂ} (hX : X ∈ S) :
    (spectralRadius ℂ X).toReal ≤ covRadius S := by
  classical
  simpa using spectralRadius_prod_rpow_le_covRadius hK h0 le_rfl (fun _ : Fin 1 ↦ X)
    (fun _ ↦ hX)

/-- Supremum spectral radius lower bound `sup_{X ∈ S} r(X) ≤ covRadius S` for compact `S`
containing `0`. -/
theorem sSup_spectralRadius_le_covRadius {S : Set (Matrix n n ℂ)} (hK : IsCompact S)
    (h0 : (0 : Matrix n n ℂ) ∈ S) :
    sSup ((fun X : Matrix n n ℂ ↦ (spectralRadius ℂ X).toReal) '' S) ≤ covRadius S := by
  refine csSup_le ⟨(spectralRadius ℂ (0 : Matrix n n ℂ)).toReal, 0, h0, rfl⟩ ?_
  rintro _ ⟨X, hXS, rfl⟩
  exact spectralRadius_le_covRadius hK h0 hXS

end PointwiseCorollaries

end WordBounds

section FinTwoWitness

/-- On `Fin 2`, `{0, E₁₂, E₂₁}` consists purely of nilpotent matrices (`r(X) = 0`), yet exhibits
strict covariance amplification `covRadius S = 1`. -/
theorem exists_nilpotent_family_covRadius_eq_one_fin_two :
    let E12 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
    let E21 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 0 1
    let S : Set (Matrix (Fin 2) (Fin 2) ℂ) := {0, E12, E21}
    IsCompact S ∧ (0 : Matrix (Fin 2) (Fin 2) ℂ) ∈ S ∧
      (∀ X ∈ S, (spectralRadius ℂ X).toReal = 0) ∧
      covRadius S = 1 := by
  intro E12 E21 S
  have hK : IsCompact S := ((Set.finite_singleton E21).insert E12 |>.insert 0).isCompact
  have h0 : (0 : Matrix (Fin 2) (Fin 2) ℂ) ∈ S := Set.mem_insert 0 _
  have hnil : ∀ {M : Matrix (Fin 2) (Fin 2) ℂ}, M ^ 2 = 0 → (spectralRadius ℂ M).toReal = 0 :=
    fun {M} hM ↦ by
      have hle := spectrum.spectralRadius_pow_le (𝕜 := ℂ) M 2 (by decide)
      rw [hM, spectrum.spectralRadius_zero, nonpos_iff_eq_zero, pow_eq_zero_iff (by decide)] at hle
      simp [hle]
  have hall_spec : ∀ X ∈ S, (spectralRadius ℂ X).toReal = 0 := by
    rintro X (rfl | rfl | rfl)
    · simp
    · exact hnil (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [E12, sq, Matrix.mul_apply, Fin.sum_univ_two])
    · exact hnil (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [E21, sq, Matrix.mul_apply, Fin.sum_univ_two])
  have h1_mem : (1 : ℝ) ∈ covBalanceSet S := by
    let Xw : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![E12, E21]
    let zw : Fin 2 → Fin 2 → ℂ := ![Pi.single 1 1, Pi.single 0 1]
    refine mem_covBalanceSet_iff.mpr ⟨zero_le_one, 2, by decide, by decide, Xw, zw,
      fun j ↦ by fin_cases j <;> simp [Xw, S],
      ⟨(0 : Fin 2), fun h ↦ one_ne_zero (α := ℂ) (by simpa [zw] using congrFun h 1)⟩, ?_⟩
    have hbal : ∑ j : Fin 2, Xw j * rankOneCov (zw j) * (Xw j)ᴴ -
        ((1 : ℝ) : ℂ) • ∑ j : Fin 2, rankOneCov (zw j) = 0 := by
      ext i k
      fin_cases i <;> fin_cases k <;>
        simp [Fin.sum_univ_two, Xw, zw, E12, E21, mul_rankOneCov_conjTranspose]
    rw [hbal]; exact Matrix.PosSemidef.zero
  have hunit : ∀ a b : Fin 2, ‖(Matrix.single a b (1 : ℂ) : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 1 := by
    intro a b
    rw [l2_opNorm_le_iff_posSemidef _ zero_le_one]
    have hgram : (1 ^ 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (Matrix.single a b (1 : ℂ))ᴴ * Matrix.single a b (1 : ℂ) =
        rankOneCov (Pi.single (b + 1) 1) := by
      ext i j
      fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.single, Matrix.mul_apply]
    rw [hgram]; exact posSemidef_rankOneCov _
  refine ⟨hK, h0, hall_spec, le_antisymm ?_ ?_⟩
  · refine (covRadius_le_sSup_norm_of_isBounded hK.isBounded ⟨0, h0⟩).trans
      (csSup_le ⟨0, 0, h0, norm_zero⟩ ?_)
    rintro _ ⟨X, rfl | rfl | rfl, rfl⟩
    · simp
    · exact hunit 0 1
    · exact hunit 1 0
  · have hsq : (1 : ℝ) ≤ covRadius S ^ 2 := by
      rw [covRadius_sq_eq_sSup hK h0]
      exact le_csSup (bddAbove_covBalanceSet_of_isCompact hK) h1_mem
    exact le_of_sq_le_sq (by simpa using hsq) (covRadius_nonneg S)

end FinTwoWitness

end Papers.arxiv_2609_06275
