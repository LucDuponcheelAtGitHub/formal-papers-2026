module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Conti, Patrizio Frosini, Nicola
   Quercioli, "An Algebraic Representation Theorem for Linear GENEOs in Machine Learning",
   arXiv:2601.03910 (v1), https://arxiv.org/abs/2601.03910. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_03910.OrbitAveraging

import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Representation Theorems for Linear GEOs and Linear GENEOs

Formalization of the main representation theorems and orbit-restriction / non-uniqueness remarks in
Sections 4 and 5 of Francesco Conti, Patrizio Frosini, and Nicola Quercioli, *An Algebraic
Representation Theorem for Linear GENEOs in Machine Learning* (`arXiv:2601.03910v3`):

1. **Linear GEO representation (`\ref{maint}`)**: `isLinearGEO_iff_exists_permutantMeasure`.
2. **Norm identity (`\ref{lemma:ne}`)**: `sum_abs_associated_measure_eq_opNorm` equating the
   $\ell^1$ total variation of the associated signed measure to the operator norm (with explicit
   attaining nonzero test vector).
3. **Linear GENEO representation (`\ref{teo:linear}`)**:
   `isLinearGENEO_iff_exists_permutantMeasure`.
4. **Non-uniqueness remark (`\ref{rem:noinj}`)**: `permutantMeasure_not_unique` on `X = Y = Fin 3`.
5. **Non-transitive orbit-restriction remark (Section 4)**: `targetOrbit`, `targetOrbitResHom`,
   `restrictToTargetOrbit_isLinearGEO`, `restrictToTargetOrbit_isLinearGENEO`, and
   `exists_permutantMeasure_on_targetOrbit`.

## Main declarations

- `Papers.arxiv_2601_03910.isLinearGEO_iff_exists_permutantMeasure`
- `Papers.arxiv_2601_03910.sum_abs_associated_measure_eq_opNorm`
- `Papers.arxiv_2601_03910.isLinearGENEO_iff_exists_permutantMeasure`
- `Papers.arxiv_2601_03910.permutantMeasure_not_unique`
- `Papers.arxiv_2601_03910.targetOrbit`, `Papers.arxiv_2601_03910.targetOrbitPerm`,
  `Papers.arxiv_2601_03910.targetOrbitResHom`,
  `Papers.arxiv_2601_03910.targetOrbitResHom_isTransitiveOnTarget`,
  `Papers.arxiv_2601_03910.restrictToTargetOrbit`,
  `Papers.arxiv_2601_03910.restrictToTargetOrbit_isLinearGEO`,
  `Papers.arxiv_2601_03910.restrictToTargetOrbit_isLinearGENEO`,
  `Papers.arxiv_2601_03910.exists_permutantMeasure_on_targetOrbit`

## Source correspondence

- `main.tex` (`arXiv:2601.03910v3`), Sections 4–5:
  - Section 4 non-transitive orbit-restriction remark (lines 320–326):
    `Papers.arxiv_2601_03910.targetOrbit`, `Papers.arxiv_2601_03910.targetOrbitResHom`,
    `Papers.arxiv_2601_03910.targetOrbitResHom_isTransitiveOnTarget`,
    `Papers.arxiv_2601_03910.restrictToTargetOrbit_isLinearGEO`,
    `Papers.arxiv_2601_03910.restrictToTargetOrbit_isLinearGENEO`,
    `Papers.arxiv_2601_03910.exists_permutantMeasure_on_targetOrbit`.
  - `\label{maint}`: `Papers.arxiv_2601_03910.isLinearGEO_iff_exists_permutantMeasure`.
  - `\label{lemma:ne}`: `Papers.arxiv_2601_03910.sum_abs_associated_measure_eq_opNorm`.
  - `\label{teo:linear}`: `Papers.arxiv_2601_03910.isLinearGENEO_iff_exists_permutantMeasure`.
  - `\label{rem:noinj}`: `Papers.arxiv_2601_03910.permutantMeasure_not_unique`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_03910

open Finset Function MeasureTheory
open scoped Matrix

/-! ### 1. Main representation theorems and Remark `\ref{rem:noinj}` -/

section LinearGENEO

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
variable {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)}

/-- Assuming `T(G)` acts transitively on `Y`, a pair `(F, T)` is a linear GEO from `(ℝ^X, G)` to
`(ℝ^Y, K)` if and only if there exists a generalized $T$-permutant measure `μ` on `Y → X` such that
`F = geneoOfMeasure μ`. -/
theorem isLinearGEO_iff_exists_permutantMeasure
    {T : G →* K} (htrans : IsTransitiveOnTarget T) (F : (X → ℝ) → (Y → ℝ)) :
    IsLinearGEO T F ↔
      ∃ μ : @SignedMeasure (Y → X) ⊤, IsTPermutantMeasure T μ ∧
        ∀ φ : X → ℝ, F φ = geneoOfMeasure μ φ := by
  classical
  constructor
  · intro hF
    obtain ⟨cPos, cNeg, _, _, _, _, hcPos_mat, hcNeg_mat⟩ :=
      exists_pos_neg_rectPerm_decomp hF htrans
    let μPos := orbitAvgMeasure T cPos
    let μNeg := orbitAvgMeasure T cNeg
    refine ⟨μPos - μNeg,
      isTPermutantMeasure_sub (isTPermutantMeasure_orbitAvgMeasure T cPos)
        (isTPermutantMeasure_orbitAvgMeasure T cNeg), fun φ ↦ ?_⟩
    have hPos : opPosPart F φ = geneoOfMeasure μPos φ :=
      geneoOfMeasure_orbitAvg_eq (opPosPart_isLinearGEO hF)
        (by rw [matrixOfOp_opPosPart]; exact hcPos_mat) φ
    have hNeg : opNegPart F φ = geneoOfMeasure μNeg φ :=
      geneoOfMeasure_orbitAvg_eq (opNegPart_isLinearGEO hF)
        (by rw [matrixOfOp_opNegPart]; exact hcNeg_mat) φ
    rw [op_eq_opPosPart_sub_opNegPart hF.1 φ, hPos, hNeg]
    ext y
    let _ : MeasurableSpace (Y → X) := ⊤
    simp only [Pi.sub_apply, geneoOfMeasure_apply]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    change φ (h y) * μPos {h} - φ (h y) * μNeg {h} = φ (h y) * (μPos {h} - μNeg {h})
    ring
  · rintro ⟨μ, hμ, hEq⟩
    have hFun : F = geneoOfMeasure μ := funext hEq
    rw [hFun]
    exact geneoOfMeasure_isLinearGEO hμ

/-- For a linear GEO `(F, T)` on a nonempty finite set `Y`, the associated measure
`μ = orbitAvgMeasure T cPos - orbitAvgMeasure T cNeg` satisfies:
1. `‖F φ‖ ≤ (∑ h, |μ {h}|) * ‖φ‖` for all `φ : X → ℝ`;
2. `∑ h, |μ {h}| ≤ C` for every `C ≥ 0` bounding `‖F φ‖ ≤ C * ‖φ‖`;
3. when `X` is nonempty, `∑ h, |μ {h}| = sSup {‖F φ‖ / ‖φ‖ | φ ≠ 0}`, attained at an explicit
   nonzero vector `φ̄ : X → ℝ` with `‖φ̄‖ = 1`. -/
theorem sum_abs_associated_measure_eq_opNorm [Nonempty Y] [DecidableEq X]
    {T : G →* K} {F : (X → ℝ) → (Y → ℝ)} (hF : IsLinearGEO T F)
    {cPos cNeg : (Y → X) → ℝ}
    (hcPos_nn : ∀ h, 0 ≤ cPos h) (hcNeg_nn : ∀ h, 0 ≤ cNeg h)
    (hcPos_mat : matrixPosPart (matrixOfOp F) = ∑ h : Y → X, cPos h • Matrix.rectPermMatrix ℝ h)
    (hcNeg_mat : matrixNegPart (matrixOfOp F) = ∑ h : Y → X, cNeg h • Matrix.rectPermMatrix ℝ h) :
    let μ := orbitAvgMeasure T cPos - orbitAvgMeasure T cNeg
    (∀ φ : X → ℝ, ‖F φ‖ ≤ (∑ h : Y → X, |μ {h}|) * ‖φ‖) ∧
      (∀ C : ℝ, 0 ≤ C → (∀ φ : X → ℝ, ‖F φ‖ ≤ C * ‖φ‖) → ∑ h : Y → X, |μ {h}| ≤ C) ∧
      (Nonempty X →
        ∑ h : Y → X, |μ {h}| = sSup {r : ℝ | ∃ φ : X → ℝ, φ ≠ 0 ∧ r = ‖F φ‖ / ‖φ‖} ∧
          ∃ φ : X → ℝ, φ ≠ 0 ∧ ‖F φ‖ / ‖φ‖ = ∑ h : Y → X, |μ {h}|) := by
  let _ : MeasurableSpace (Y → X) := ⊤
  intro μ
  have hμ_apply : ∀ h : Y → X, μ {h} = orbitAvgMass T cPos h - orbitAvgMass T cNeg h := by
    intro h
    change orbitAvgMeasure T cPos {h} - orbitAvgMeasure T cNeg {h} = _
    rw [orbitAvgMeasure_singleton, orbitAvgMeasure_singleton]
  have hμ_abs : ∀ h : Y → X, |μ {h}| = orbitAvgMass T cPos h + orbitAvgMass T cNeg h := by
    intro h
    rw [hμ_apply]
    have hsing := pos_neg_orbitAvgMeasure_mutuallySingular hF hcPos_nn hcNeg_nn
      hcPos_mat hcNeg_mat h
    simp only [orbitAvgMeasure_singleton] at hsing
    rcases hsing with h0 | h0
    · rw [h0, zero_sub, zero_add, abs_neg, abs_of_nonneg (orbitAvgMass_nonneg T hcNeg_nn h)]
    · rw [h0, sub_zero, add_zero, abs_of_nonneg (orbitAvgMass_nonneg T hcPos_nn h)]
  have hsum_eq_row : ∀ y₀ : Y,
      ∑ h : Y → X, |μ {h}| = ∑ x : X, |matrixOfOp F y₀ x| := by
    intro y₀
    have hsumPos : ∑ h : Y → X, cPos h = ∑ x : X, matrixPosPart (matrixOfOp F) y₀ x := by
      have h1 : (matrixPosPart (matrixOfOp F) *ᵥ (1 : X → ℝ)) y₀ =
          ((∑ h : Y → X, cPos h • Matrix.rectPermMatrix ℝ h) *ᵥ (1 : X → ℝ)) y₀ := by
        rw [hcPos_mat]
      rw [Matrix.sum_mulVec] at h1
      simp only [Matrix.smul_mulVec, Matrix.rectPermMatrix_mulVec, Finset.sum_apply, Pi.smul_apply,
        Function.comp_apply, Pi.one_apply, smul_eq_mul, mul_one, Matrix.mulVec, dotProduct] at h1
      exact h1.symm
    have hsumNeg : ∑ h : Y → X, cNeg h = ∑ x : X, matrixNegPart (matrixOfOp F) y₀ x := by
      have h1 : (matrixNegPart (matrixOfOp F) *ᵥ (1 : X → ℝ)) y₀ =
          ((∑ h : Y → X, cNeg h • Matrix.rectPermMatrix ℝ h) *ᵥ (1 : X → ℝ)) y₀ := by
        rw [hcNeg_mat]
      rw [Matrix.sum_mulVec] at h1
      simp only [Matrix.smul_mulVec, Matrix.rectPermMatrix_mulVec, Finset.sum_apply, Pi.smul_apply,
        Function.comp_apply, Pi.one_apply, smul_eq_mul, mul_one, Matrix.mulVec, dotProduct] at h1
      exact h1.symm
    calc
      ∑ h : Y → X, |μ {h}|
        = ∑ h : Y → X, (orbitAvgMass T cPos h + orbitAvgMass T cNeg h) :=
          Finset.sum_congr rfl fun h _ ↦ hμ_abs h
      _ = (∑ h : Y → X, orbitAvgMass T cPos h) + ∑ h : Y → X, orbitAvgMass T cNeg h :=
          Finset.sum_add_distrib
      _ = (∑ h : Y → X, cPos h) + ∑ h : Y → X, cNeg h := by
          rw [sum_orbitAvgMass, sum_orbitAvgMass]
      _ = (∑ x : X, matrixPosPart (matrixOfOp F) y₀ x) +
            ∑ x : X, matrixNegPart (matrixOfOp F) y₀ x := by
          rw [hsumPos, hsumNeg]
      _ = ∑ x : X, |matrixOfOp F y₀ x| := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun x _ ↦ (abs_entry_eq_posPart_add_negPart _ y₀ x).symm
  have hF_rep : ∀ φ : X → ℝ, F φ = geneoOfMeasure μ φ := by
    intro φ
    have hPos : opPosPart F φ = geneoOfMeasure (orbitAvgMeasure T cPos) φ :=
      geneoOfMeasure_orbitAvg_eq (opPosPart_isLinearGEO hF)
        (by rw [matrixOfOp_opPosPart]; exact hcPos_mat) φ
    have hNeg : opNegPart F φ = geneoOfMeasure (orbitAvgMeasure T cNeg) φ :=
      geneoOfMeasure_orbitAvg_eq (opNegPart_isLinearGEO hF)
        (by rw [matrixOfOp_opNegPart]; exact hcNeg_mat) φ
    rw [op_eq_opPosPart_sub_opNegPart hF.1 φ, hPos, hNeg]
    ext y
    simp only [Pi.sub_apply, geneoOfMeasure_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    change φ (h y) * orbitAvgMeasure T cPos {h} - φ (h y) * orbitAvgMeasure T cNeg {h} =
      φ (h y) * (orbitAvgMeasure T cPos {h} - orbitAvgMeasure T cNeg {h})
    ring
  have hupper : ∀ φ : X → ℝ, ‖F φ‖ ≤ (∑ h : Y → X, |μ {h}|) * ‖φ‖ := fun φ ↦ by
    rw [hF_rep φ]
    exact norm_geneoOfMeasure_le μ φ
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  let φbar : X → ℝ := fun x ↦ if 0 ≤ matrixOfOp F y₀ x then 1 else -1
  have hφbar_norm_le : ‖φbar‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro x
    simp only [φbar, Real.norm_eq_abs]
    split_ifs <;> norm_num
  have hF_φbar_y₀ : F φbar y₀ = ∑ x : X, |matrixOfOp F y₀ x| := by
    rw [← matrixOfOp_mulVec hF.1 φbar]
    simp only [Matrix.mulVec, dotProduct, φbar]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs with hx
    · rw [mul_one, abs_of_nonneg hx]
    · rw [mul_neg_one, abs_of_neg (lt_of_not_ge hx)]
  have hnorm_φbar_ge : ∑ h : Y → X, |μ {h}| ≤ ‖F φbar‖ := by
    rw [hsum_eq_row y₀]
    calc
      ∑ x : X, |matrixOfOp F y₀ x|
        = |F φbar y₀| := by
          rw [hF_φbar_y₀, abs_of_nonneg (Finset.sum_nonneg fun x _ ↦ abs_nonneg _)]
      _ = ‖F φbar y₀‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖F φbar‖ := norm_le_pi_norm (F φbar) y₀
  refine ⟨hupper, ?_, ?_⟩
  · intro C hC_nonneg hC
    calc
      ∑ h : Y → X, |μ {h}| ≤ ‖F φbar‖ := hnorm_φbar_ge
      _ ≤ C * ‖φbar‖ := hC φbar
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left hφbar_norm_le hC_nonneg
      _ = C := mul_one C
  · rintro ⟨x₀⟩
    have hφbar_norm : ‖φbar‖ = 1 := by
      apply le_antisymm hφbar_norm_le
      have h1 := norm_le_pi_norm φbar x₀
      have hval : ‖φbar x₀‖ = 1 := by simp only [φbar, Real.norm_eq_abs]; split_ifs <;> norm_num
      linarith
    have hφbar_ne : φbar ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hφbar_norm
      norm_num at hφbar_norm
    have hφbar_eq : ‖F φbar‖ / ‖φbar‖ = ∑ h : Y → X, |μ {h}| := by
      rw [hφbar_norm, div_one]
      exact le_antisymm (by simpa [hφbar_norm] using hupper φbar) hnorm_φbar_ge
    let S : Set ℝ := {r : ℝ | ∃ φ : X → ℝ, φ ≠ 0 ∧ r = ‖F φ‖ / ‖φ‖}
    have hne : S.Nonempty := ⟨‖F φbar‖ / ‖φbar‖, φbar, hφbar_ne, rfl⟩
    have hbdd : BddAbove S := by
      refine ⟨∑ h : Y → X, |μ {h}|, ?_⟩
      rintro r ⟨φ, hφ, rfl⟩
      rw [div_le_iff₀ (norm_pos_iff.mpr hφ)]
      exact hupper φ
    refine ⟨le_antisymm ?_ ?_, φbar, hφbar_ne, hφbar_eq⟩
    · rw [← hφbar_eq]
      exact le_csSup hbdd ⟨φbar, hφbar_ne, rfl⟩
    · exact csSup_le hne fun r ⟨φ, hφ, hr⟩ ↦ by
        rw [hr, div_le_iff₀ (norm_pos_iff.mpr hφ)]
        exact hupper φ

/-- Assuming `T(G) ⊆ K` acts transitively on a finite set `Y`, `(F, T)` is a linear GENEO from
`(ℝ^X, G)` to `(ℝ^Y, K)` if and only if there exists a generalized $T$-permutant measure `μ` on
`Y → X` such that `F φ = ∑ h, μ {h} • (φ ∘ h)` for all `φ : X → ℝ` and `∑ h, |μ {h}| ≤ 1`. -/
theorem isLinearGENEO_iff_exists_permutantMeasure
    {T : G →* K} (htrans : IsTransitiveOnTarget T) (F : (X → ℝ) → (Y → ℝ)) :
    IsLinearGENEO T F ↔
      ∃ μ : @SignedMeasure (Y → X) ⊤,
        IsTPermutantMeasure T μ ∧
        (∀ φ : X → ℝ, F φ = geneoOfMeasure μ φ) ∧
        ∑ h : Y → X, |μ {h}| ≤ 1 := by
  classical
  constructor
  · rintro ⟨hF, hne⟩
    rcases isEmpty_or_nonempty Y with hY | hY
    · let _ : MeasurableSpace (Y → X) := ⊤
      refine ⟨0, fun _ _ ↦ rfl, fun φ ↦ ?_, by simp⟩
      ext y; exact isEmptyElim y
    · obtain ⟨cPos, cNeg, hcPos_nn, hcNeg_nn, _, _, hcPos_mat, hcNeg_mat⟩ :=
        exists_pos_neg_rectPerm_decomp hF htrans
      let μ := orbitAvgMeasure T cPos - orbitAvgMeasure T cNeg
      refine ⟨μ,
        isTPermutantMeasure_sub (isTPermutantMeasure_orbitAvgMeasure T cPos)
          (isTPermutantMeasure_orbitAvgMeasure T cNeg),
        fun φ ↦ ?_, ?_⟩
      · have hPos : opPosPart F φ = geneoOfMeasure (orbitAvgMeasure T cPos) φ :=
          geneoOfMeasure_orbitAvg_eq (opPosPart_isLinearGEO hF)
            (by rw [matrixOfOp_opPosPart]; exact hcPos_mat) φ
        have hNeg : opNegPart F φ = geneoOfMeasure (orbitAvgMeasure T cNeg) φ :=
          geneoOfMeasure_orbitAvg_eq (opNegPart_isLinearGEO hF)
            (by rw [matrixOfOp_opNegPart]; exact hcNeg_mat) φ
        rw [op_eq_opPosPart_sub_opNegPart hF.1 φ, hPos, hNeg]
        ext y
        let _ : MeasurableSpace (Y → X) := ⊤
        simp only [Pi.sub_apply, geneoOfMeasure_apply, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        change φ (h y) * orbitAvgMeasure T cPos {h} - φ (h y) * orbitAvgMeasure T cNeg {h} =
          φ (h y) * (orbitAvgMeasure T cPos {h} - orbitAvgMeasure T cNeg {h})
        ring
      · have hnorm_le := (isNonExpansive_iff_norm_le_of_isLinearMap hF.1).mp hne
        exact (sum_abs_associated_measure_eq_opNorm hF hcPos_nn hcNeg_nn
          hcPos_mat hcNeg_mat).2.1 1 (by norm_num) (fun φ ↦ by simpa using hnorm_le φ)
  · rintro ⟨μ, hμ, hEq, hnorm⟩
    have hFun : F = geneoOfMeasure μ := funext hEq
    rw [hFun]
    exact geneoOfMeasure_isLinearGENEO hμ hnorm

/-- Non-uniqueness of the representing generalized $T$-permutant measure for a linear GENEO: on
`X = Y = Fin 3` with `G = K = Aut(Fin 3)` and `T = id`, the uniform averaging operator admits two
distinct generalized `id`-permutant measures `μ ≠ ν` of total variation `1` supported on even and
odd permutations respectively. -/
theorem permutantMeasure_not_unique :
    let T : (⊤ : Subgroup (Equiv.Perm (Fin 3))) →* (⊤ : Subgroup (Equiv.Perm (Fin 3))) :=
      MonoidHom.id _
    let F : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun φ _ ↦ (1 / 3 : ℝ) * ∑ j : Fin 3, φ j
    ∃ μ ν : @SignedMeasure (Fin 3 → Fin 3) ⊤,
      μ ≠ ν ∧
      IsTPermutantMeasure T μ ∧
      IsTPermutantMeasure T ν ∧
      ∑ h : Fin 3 → Fin 3, |μ {h}| ≤ 1 ∧
      ∑ h : Fin 3 → Fin 3, |ν {h}| ≤ 1 ∧
      (∀ φ : Fin 3 → ℝ, F φ = geneoOfMeasure μ φ) ∧
      (∀ φ : Fin 3 → ℝ, F φ = geneoOfMeasure ν φ) := by
  classical
  let T : (⊤ : Subgroup (Equiv.Perm (Fin 3))) →* (⊤ : Subgroup (Equiv.Perm (Fin 3))) :=
    MonoidHom.id _
  let F : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun φ _ ↦ (1 / 3 : ℝ) * ∑ j : Fin 3, φ j
  let wEven : (Fin 3 → Fin 3) → ℝ := fun h ↦
    if ∃ σ : Equiv.Perm (Fin 3), (σ : Fin 3 → Fin 3) = h ∧ Equiv.Perm.sign σ = 1
    then (1 / 3 : ℝ) else 0
  let wOdd : (Fin 3 → Fin 3) → ℝ := fun h ↦
    if ∃ σ : Equiv.Perm (Fin 3), (σ : Fin 3 → Fin 3) = h ∧ Equiv.Perm.sign σ = -1
    then (1 / 3 : ℝ) else 0
  let μ := signedMeasureOfMass wEven
  let ν := signedMeasureOfMass wOdd
  have hconj_sign : ∀ (g : (⊤ : Subgroup (Equiv.Perm (Fin 3)))) (h : Fin 3 → Fin 3) (s : ℤˣ),
      (∃ σ : Equiv.Perm (Fin 3), (σ : Fin 3 → Fin 3) = permutantAction T g h ∧
        Equiv.Perm.sign σ = s) ↔
      (∃ σ : Equiv.Perm (Fin 3), (σ : Fin 3 → Fin 3) = h ∧ Equiv.Perm.sign σ = s) := by
    intro g h s
    constructor
    · rintro ⟨σ, hσ, hsign⟩
      refine ⟨(g : Equiv.Perm (Fin 3))⁻¹ * σ * (g : Equiv.Perm (Fin 3)), ?_, ?_⟩
      · ext y
        have hy := congr_fun hσ ((g : Equiv.Perm (Fin 3)) y)
        simp only [permutantAction_apply, T, MonoidHom.id_apply, Equiv.Perm.coe_mul,
          Function.comp_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply] at hy ⊢
        rw [hy, Equiv.symm_apply_apply]
      · simp only [map_mul, map_inv, hsign]
        rw [mul_comm, ← mul_assoc, mul_inv_cancel, one_mul]
    · rintro ⟨σ, hσ, hsign⟩
      refine ⟨(g : Equiv.Perm (Fin 3)) * σ * (g : Equiv.Perm (Fin 3))⁻¹, ?_, ?_⟩
      · ext y
        simp only [permutantAction_apply, T, MonoidHom.id_apply, Equiv.Perm.coe_mul,
          Function.comp_apply, hσ]
      · simp only [map_mul, map_inv, hsign]
        rw [mul_comm, ← mul_assoc, inv_mul_cancel, one_mul]
  have hμ_perm : IsTPermutantMeasure T μ := by
    rw [isTPermutantMeasure_iff_singleton]
    intro g h
    simp only [μ, signedMeasureOfMass_singleton, wEven, hconj_sign g h 1]
  have hν_perm : IsTPermutantMeasure T ν := by
    rw [isTPermutantMeasure_iff_singleton]
    intro g h
    simp only [ν, signedMeasureOfMass_singleton, wOdd, hconj_sign g h (-1)]
  have hne : μ ≠ ν := by
    intro hEq
    have h1 : μ {id} = ν {id} := by rw [hEq]
    simp only [μ, ν, signedMeasureOfMass_singleton, wEven, wOdd] at h1
    have hid_even : ∃ σ : Equiv.Perm (Fin 3), (σ : Fin 3 → Fin 3) = id ∧ Equiv.Perm.sign σ = 1 :=
      ⟨1, rfl, map_one _⟩
    have hid_not_odd : ¬∃ σ : Equiv.Perm (Fin 3), (σ : Fin 3 → Fin 3) = id ∧
        Equiv.Perm.sign σ = -1 := by
      rintro ⟨σ, hσ, hsign⟩
      have hσ1 : σ = 1 := Equiv.ext fun x ↦ congr_fun hσ x
      rw [hσ1, map_one] at hsign
      exact absurd hsign (by decide)
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hid_even)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hid_not_odd h))] at h1
    norm_num at h1
  have hsum_sign : ∀ (s : ℤˣ) (g : (Fin 3 → Fin 3) → ℝ),
      (∑ h : Fin 3 → Fin 3,
        if ∃ σ : Equiv.Perm (Fin 3), (σ : Fin 3 → Fin 3) = h ∧ Equiv.Perm.sign σ = s
        then g h else 0) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) ↦ Equiv.Perm.sign σ = s),
        g (σ : Fin 3 → Fin 3) := by
    intro s g
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun h hh ↦ (Finset.mem_filter.mp hh).2.choose) ?_ ?_ ?_ ?_
    · intro h hh
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
      exact hh.choose_spec.2
    · intro h₁ hh₁ h₂ hh₂ hEq
      have hs₁ := (Finset.mem_filter.mp hh₁).2.choose_spec.1
      have hs₂ := (Finset.mem_filter.mp hh₂).2.choose_spec.1
      rw [← hs₁, ← hs₂, hEq]
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      refine ⟨(σ : Fin 3 → Fin 3), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨σ, rfl, hσ⟩
      · apply Equiv.ext
        intro x
        have hspec := (⟨σ, rfl, hσ⟩ : ∃ τ : Equiv.Perm (Fin 3),
          (τ : Fin 3 → Fin 3) = (σ : Fin 3 → Fin 3) ∧ Equiv.Perm.sign τ = s).choose_spec.1
        exact congr_fun hspec x
    · intro h hh
      have hs := (Finset.mem_filter.mp hh).2.choose_spec.1
      rw [hs]
  have hcard_even : (Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) ↦
      Equiv.Perm.sign σ = 1)).card = 3 := by decide
  have hcard_odd : (Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) ↦
      Equiv.Perm.sign σ = -1)).card = 3 := by decide
  have hμ_norm : ∑ h : Fin 3 → Fin 3, |μ {h}| ≤ 1 := by
    have h1 : ∑ h : Fin 3 → Fin 3, |μ {h}| =
        ∑ h : Fin 3 → Fin 3,
          if ∃ σ : Equiv.Perm (Fin 3), (σ : Fin 3 → Fin 3) = h ∧ Equiv.Perm.sign σ = 1
          then (1 / 3 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      simp only [μ, signedMeasureOfMass_singleton, wEven]
      split_ifs <;> norm_num
    rw [h1, hsum_sign 1 (fun _ ↦ (1 / 3 : ℝ)), Finset.sum_const, hcard_even, nsmul_eq_mul]
    norm_num
  have hν_norm : ∑ h : Fin 3 → Fin 3, |ν {h}| ≤ 1 := by
    have h1 : ∑ h : Fin 3 → Fin 3, |ν {h}| =
        ∑ h : Fin 3 → Fin 3,
          if ∃ σ : Equiv.Perm (Fin 3), (σ : Fin 3 → Fin 3) = h ∧ Equiv.Perm.sign σ = -1
          then (1 / 3 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      simp only [ν, signedMeasureOfMass_singleton, wOdd]
      split_ifs <;> norm_num
    rw [h1, hsum_sign (-1) (fun _ ↦ (1 / 3 : ℝ)), Finset.sum_const, hcard_odd, nsmul_eq_mul]
    norm_num
  have hfiber_even : ∀ (y j : Fin 3),
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) ↦
        Equiv.Perm.sign σ = 1 ∧ σ y = j)).card = 1 := by decide
  have hfiber_odd : ∀ (y j : Fin 3),
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) ↦
        Equiv.Perm.sign σ = -1 ∧ σ y = j)).card = 1 := by decide
  have hsum_eval : ∀ (s : ℤˣ)
      (hfib : ∀ y j : Fin 3, (Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) ↦
        Equiv.Perm.sign σ = s ∧ σ y = j)).card = 1)
      (φ : Fin 3 → ℝ) (y : Fin 3),
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) ↦ Equiv.Perm.sign σ = s),
        φ (σ y) * (1 / 3 : ℝ)) = (1 / 3 : ℝ) * ∑ j : Fin 3, φ j := by
    intro s hfib φ y
    rw [← Finset.sum_mul, mul_comm, ← Finset.sum_fiberwise_of_maps_to
      (g := fun σ : Equiv.Perm (Fin 3) ↦ σ y) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfilt_eq :
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) ↦ Equiv.Perm.sign σ = s)).filter
          (fun σ ↦ σ y = j) =
        Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) ↦ Equiv.Perm.sign σ = s ∧ σ y = j) := by
      ext σ; simp
    rw [hfilt_eq]
    calc
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) ↦ Equiv.Perm.sign σ = s ∧ σ y = j),
          φ (σ y)
        = ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) ↦
            Equiv.Perm.sign σ = s ∧ σ y = j), φ j :=
          Finset.sum_congr rfl fun σ hσ ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ; rw [hσ.2]
      _ = φ j := by rw [Finset.sum_const, hfib y j, one_nsmul]
  refine ⟨μ, ν, hne, hμ_perm, hν_perm, hμ_norm, hν_norm, fun φ ↦ ?_, fun φ ↦ ?_⟩
  · ext y
    simp only [geneoOfMeasure_apply, μ, signedMeasureOfMass_singleton, wEven]
    have hrew : (∑ h : Fin 3 → Fin 3, φ (h y) *
        if ∃ σ : Equiv.Perm (Fin 3), (σ : Fin 3 → Fin 3) = h ∧ Equiv.Perm.sign σ = 1
        then (1 / 3 : ℝ) else 0) =
      ∑ h : Fin 3 → Fin 3,
        if ∃ σ : Equiv.Perm (Fin 3), (σ : Fin 3 → Fin 3) = h ∧ Equiv.Perm.sign σ = 1
        then φ (h y) * (1 / 3 : ℝ) else 0 :=
      Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    rw [hrew, hsum_sign 1 (fun h ↦ φ (h y) * (1 / 3 : ℝ)), hsum_eval 1 hfiber_even φ y]
  · ext y
    simp only [geneoOfMeasure_apply, ν, signedMeasureOfMass_singleton, wOdd]
    have hrew : (∑ h : Fin 3 → Fin 3, φ (h y) *
        if ∃ σ : Equiv.Perm (Fin 3), (σ : Fin 3 → Fin 3) = h ∧ Equiv.Perm.sign σ = -1
        then (1 / 3 : ℝ) else 0) =
      ∑ h : Fin 3 → Fin 3,
        if ∃ σ : Equiv.Perm (Fin 3), (σ : Fin 3 → Fin 3) = h ∧ Equiv.Perm.sign σ = -1
        then φ (h y) * (1 / 3 : ℝ) else 0 :=
      Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    rw [hrew, hsum_sign (-1) (fun h ↦ φ (h y) * (1 / 3 : ℝ)), hsum_eval (-1) hfiber_odd φ y]

end LinearGENEO

/-! ### 2. Section 4 orbit-restriction remark (non-transitive target) -/

section NonTransitiveOrbitRemark

variable {X Y : Type*}

/-- The $T(G)$-orbit of `y₀ : Y` under the action of `G` through `T`. -/
def targetOrbit {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)}
    (T : G →* K) (y₀ : Y) : Set Y :=
  Set.range (fun g : G ↦ (T g : Equiv.Perm Y) y₀)

@[simp, grind =]
theorem mem_targetOrbit_iff {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)}
    {T : G →* K} {y₀ y : Y} :
    y ∈ targetOrbit T y₀ ↔ ∃ g : G, (T g : Equiv.Perm Y) y₀ = y :=
  Iff.rfl

/-- Every point `y₀ : Y` lies in its own $T(G)$-orbit. -/
theorem mem_targetOrbit_self {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)}
    (T : G →* K) (y₀ : Y) : y₀ ∈ targetOrbit T y₀ :=
  ⟨1, by simp⟩

/-- Restriction of `(T g : Equiv.Perm Y)` as a permutation of `targetOrbit T y₀`. -/
def targetOrbitPerm {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)}
    (T : G →* K) (y₀ : Y) (g : G) : Equiv.Perm (targetOrbit T y₀) where
  toFun y := ⟨(T g : Equiv.Perm Y) y.1, by
    obtain ⟨g', hg'⟩ := y.2
    refine ⟨g * g', ?_⟩
    simp [← hg', map_mul, Equiv.Perm.mul_apply]⟩
  invFun y := ⟨((T g)⁻¹ : Equiv.Perm Y) y.1, by
    obtain ⟨g', hg'⟩ := y.2
    refine ⟨g⁻¹ * g', ?_⟩
    simp [← hg', map_mul, map_inv, Equiv.Perm.mul_apply]⟩
  left_inv y := by ext; simp
  right_inv y := by ext; simp

@[simp, grind =]
theorem targetOrbitPerm_apply {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)}
    (T : G →* K) (y₀ : Y) (g : G) (y : targetOrbit T y₀) :
    ((targetOrbitPerm T y₀ g y : targetOrbit T y₀) : Y) = (T g : Equiv.Perm Y) y.1 :=
  rfl

/-- Group homomorphism restricting `T` to permutations of the $T(G)$-orbit `targetOrbit T y₀`. -/
def targetOrbitResHom {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)}
    (T : G →* K) (y₀ : Y) : G →* (⊤ : Subgroup (Equiv.Perm (targetOrbit T y₀))) where
  toFun g := ⟨targetOrbitPerm T y₀ g, Subgroup.mem_top _⟩
  map_one' := by ext ⟨y, _⟩; simp
  map_mul' g₁ g₂ := by ext ⟨y, _⟩; simp [map_mul, Equiv.Perm.mul_apply]

@[simp, grind =]
theorem targetOrbitResHom_apply_coe {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)}
    (T : G →* K) (y₀ : Y) (g : G) (y : targetOrbit T y₀) :
    (((targetOrbitResHom T y₀ g : Equiv.Perm (targetOrbit T y₀)) y : targetOrbit T y₀) : Y) =
      (T g : Equiv.Perm Y) y.1 :=
  rfl

/-- The restricted action on each $T(G)$-orbit `targetOrbit T y₀` is transitive. -/
theorem targetOrbitResHom_isTransitiveOnTarget
    {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)}
    (T : G →* K) (y₀ : Y) :
    IsTransitiveOnTarget (targetOrbitResHom T y₀) := by
  rintro ⟨_, g₁, rfl⟩ ⟨_, g₂, rfl⟩
  refine ⟨g₂ * g₁⁻¹, ?_⟩
  ext
  rw [targetOrbitResHom_apply_coe]
  simp [map_mul, map_inv, Equiv.Perm.mul_apply]

/-- Restriction $F(\varphi)|_{Y_r}$ of an operator `F : (X → ℝ) → (Y → ℝ)` to the $T(G)$-orbit
`targetOrbit T y₀`. -/
def restrictToTargetOrbit {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)}
    (T : G →* K) (F : (X → ℝ) → (Y → ℝ)) (y₀ : Y) (φ : X → ℝ) : targetOrbit T y₀ → ℝ :=
  fun y ↦ F φ y.1

theorem restrictToTargetOrbit_def {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)}
    (T : G →* K) (F : (X → ℝ) → (Y → ℝ)) (y₀ : Y) (φ : X → ℝ) :
    restrictToTargetOrbit T F y₀ φ = fun y ↦ F φ y.1 :=
  rfl

@[simp, grind =]
theorem restrictToTargetOrbit_apply {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)}
    (T : G →* K) (F : (X → ℝ) → (Y → ℝ)) (y₀ : Y) (φ : X → ℝ) (y : targetOrbit T y₀) :
    restrictToTargetOrbit T F y₀ φ y = F φ y.1 :=
  rfl

/-- Restricting a linear GEO `(F, T)` to any $T(G)$-orbit `targetOrbit T y₀` produces a linear GEO
`(restrictToTargetOrbit T F y₀, targetOrbitResHom T y₀)`. -/
theorem restrictToTargetOrbit_isLinearGEO {G : Subgroup (Equiv.Perm X)}
    {K : Subgroup (Equiv.Perm Y)} {T : G →* K} {F : (X → ℝ) → (Y → ℝ)} (hF : IsLinearGEO T F)
    (y₀ : Y) :
    IsLinearGEO (targetOrbitResHom T y₀) (restrictToTargetOrbit T F y₀) := by
  refine ⟨⟨fun φ₁ φ₂ ↦ ?_, fun c φ ↦ ?_⟩, fun φ g ↦ ?_⟩
  · ext y; simp [hF.1.map_add]
  · ext y; simp [hF.1.map_smul]
  · ext y
    have hy := congr_fun (hF.2 φ g) y.1
    simpa [restrictToTargetOrbit_apply, Function.comp_apply] using hy

/-- Restricting a linear GENEO `(F, T)` to any $T(G)$-orbit `targetOrbit T y₀` produces a linear
GENEO `(restrictToTargetOrbit T F y₀, targetOrbitResHom T y₀)`. -/
theorem restrictToTargetOrbit_isLinearGENEO [Fintype X] [Fintype Y]
    {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)} {T : G →* K}
    {F : (X → ℝ) → (Y → ℝ)} (hF : IsLinearGENEO T F) (y₀ : Y)
    [Fintype (targetOrbit T y₀)] :
    IsLinearGENEO (targetOrbitResHom T y₀) (restrictToTargetOrbit T F y₀) := by
  refine ⟨restrictToTargetOrbit_isLinearGEO hF.1 y₀, fun φ₁ φ₂ ↦ ?_⟩
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro y
  calc
    ‖restrictToTargetOrbit T F y₀ φ₁ y - restrictToTargetOrbit T F y₀ φ₂ y‖
      = ‖(F φ₁ - F φ₂) y.1‖ := rfl
    _ ≤ ‖F φ₁ - F φ₂‖ := norm_le_pi_norm (F φ₁ - F φ₂) y.1
    _ ≤ ‖φ₁ - φ₂‖ := hF.2 φ₁ φ₂

/-- Even when `T(G)` does not act transitively on `Y`, every linear GEO `(F, T)` restricts on each
$T(G)$-orbit `targetOrbit T y₀` to an operator represented by a generalized
`(targetOrbitResHom T y₀)`-permutant measure on `targetOrbit T y₀ → X`. -/
theorem exists_permutantMeasure_on_targetOrbit [Fintype X] [Fintype Y] [DecidableEq Y]
    {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)} {T : G →* K}
    {F : (X → ℝ) → (Y → ℝ)} (hF : IsLinearGEO T F) (y₀ : Y)
    [DecidablePred (· ∈ targetOrbit T y₀)] :
    ∃ μ : @SignedMeasure (targetOrbit T y₀ → X) ⊤,
      IsTPermutantMeasure (targetOrbitResHom T y₀) μ ∧
        ∀ φ : X → ℝ, restrictToTargetOrbit T F y₀ φ = geneoOfMeasure μ φ :=
  (isLinearGEO_iff_exists_permutantMeasure (targetOrbitResHom_isTransitiveOnTarget T y₀)
    (restrictToTargetOrbit T F y₀)).mp (restrictToTargetOrbit_isLinearGEO hF y₀)

end NonTransitiveOrbitRemark

end Papers.arxiv_2601_03910
