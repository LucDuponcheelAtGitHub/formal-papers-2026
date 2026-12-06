module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Miroslav Jerković, "Character recurrences and level one formulas for B₂⁽¹⁾", arXiv:2610.08251
(v1), https://arxiv.org/abs/2610.08251. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_2610_08251.Recurrence
public import Papers.arxiv_2610_08251.LevelOneSeries
public import Papers.arxiv_2610_08251.MeurmanPrimc

/-!
# Level-One Character Formulas for $B_2^{(1)}$ and $A_1^{(1)}$

Formalizes the main level-one theorems of Section 5 and Section 6 of
`Character_recurrences_and_level_one_formulas_for_B2.tex`
(`arXiv:2610.08251v1`):

1. **Level-one specialization of the recurrence system (`\label{E:lvl1 r1}`–`\label{E:lvl1 r3}`)**:
   `charSeries_lvl1_r1`, `charSeries_lvl1_r2`, and `charSeries_lvl1_r3`.
2. **Uniqueness witness at level $1$**: `levelOneCand` and `levelOneCand_isCharacterSystem`,
   showing that the candidate triple built from `seriesF` satisfies `IsCharacterSystem 1`.
3. **Explicit fermionic level-one character formulas**: `charSeries_one_zero_zero`,
`charSeries_zero_one_zero`, and
   `charSeries_zero_zero_one`.
4. **Explicit level-one Meurman--Primc characters for $A_1^{(1)}$**:
   `mpCharSeries_one_zero` and `mpCharSeries_zero_one`.
5. **Low-degree verification**: `coeff_one_seriesF` and `coeff_one_charSeries_one_zero_zero`,
   confirming agreement on the three degree-$1$ partitions.

## Main declarations

- `Papers.arxiv_2610_08251.charSeries_lvl1_r1`, `Papers.arxiv_2610_08251.charSeries_lvl1_r2`,
  `Papers.arxiv_2610_08251.charSeries_lvl1_r3`: the three level-one recurrence relations for
  `charSeries`.
- `Papers.arxiv_2610_08251.levelOneCand`,
  `Papers.arxiv_2610_08251.levelOneCand_isCharacterSystem`: level-one candidate family and proof
  that it solves `IsCharacterSystem 1`.
- `Papers.arxiv_2610_08251.charSeries_one_zero_zero`,
  `Papers.arxiv_2610_08251.charSeries_zero_one_zero`,
  `Papers.arxiv_2610_08251.charSeries_zero_zero_one`: explicit fermionic formulas for
  $\chi_{(1, 0, 0)}$, $\chi_{(0, 1, 0)}$, and $\chi_{(0, 0, 1)}$.
- `Papers.arxiv_2610_08251.mpCharSeries_one_zero`,
  `Papers.arxiv_2610_08251.mpCharSeries_zero_one`: explicit formulas for the level-one
  Meurman--Primc characters $\widetilde{\chi}_{(1, 0)}$ and $\widetilde{\chi}_{(0, 1)}$.

## Source correspondence

- `Character_recurrences_and_level_one_formulas_for_B2.tex`
  (`arXiv:2610.08251v1`, Sections 5 and 6):
  - `\label{E:lvl1 r1}`: `charSeries_lvl1_r1`.
  - `\label{E:lvl1 r2}`: `charSeries_lvl1_r2`.
  - `\label{E:lvl1 r3}`: `charSeries_lvl1_r3`.
  - `\label{T:level-one-character-formulas}`, `\label{E:level-one-chi}`:
    `charSeries_one_zero_zero`, `charSeries_zero_one_zero`, `charSeries_zero_zero_one`.
  - `\label{C:level-one-MP}`: `mpCharSeries_one_zero`, `mpCharSeries_zero_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_08251

/-! ### Specialized level-one recurrences (`\label{E:lvl1 r1}`–`\label{E:lvl1 r3}`) -/

private lemma coeffPolyP_100_zero :
    coeffPolyP (1, 0, 0) 0 = PowerSeries.C (zVar 1 + zVar 0) * PowerSeries.X := by
  rw [coeffPolyP_explicit (1, 0, 0) (by decide)]
  have hIcc : Finset.Icc 0 1 = {0, 1} := by decide
  rw [hIcc]
  simp [map_add]
  ring

private lemma coeffPolyP_100_one :
    coeffPolyP (1, 0, 0) 1 =
      PowerSeries.C (zVar 2) * PowerSeries.X * (1 + PowerSeries.C (zVar 0) * PowerSeries.X) := by
  rw [coeffPolyP_explicit (1, 0, 0) (by decide)]
  have hIcc : Finset.Icc 1 1 = {1} := by decide
  have hrng : Finset.range (min 1 (1 + 1)) = {0} := by decide
  rw [hIcc, hrng]
  simp
  ring

private lemma coeffPolyP_001_zero :
    coeffPolyP (0, 0, 1) 0 = PowerSeries.C (zVar 1) * PowerSeries.X := by
  rw [coeffPolyP_explicit (0, 0, 1) (by decide)]
  have hIcc : Finset.Icc 0 0 = {0} := by decide
  rw [hIcc]
  simp [mul_comm]

private lemma coeffPolyP_001_one :
    coeffPolyP (0, 0, 1) 1 = PowerSeries.C (zVar 2) * PowerSeries.X := by
  rw [coeffPolyP_explicit (0, 0, 1) (by decide)]
  have hIcc : Finset.Icc 1 0 = ∅ := by decide
  have hrng : Finset.range (min 1 (0 + 1)) = {0} := by decide
  rw [hIcc, hrng]
  simp

/-- First level-one recurrence for the formal characters:
$\chi_{(1, 0, 0)} - \chi_{(0, 1, 0)} = q (z_2 + z_1) \chi^+_{(0, 0, 1)} +
q z_3 (1 + z_1 q) \chi^+_{(0, 1, 0)}$. -/
theorem charSeries_lvl1_r1 :
    charSeries (1, 0, 0) - charSeries (0, 1, 0) =
      (PowerSeries.C (zVar 1 + zVar 0) * PowerSeries.X) * shiftQ (charSeries (0, 0, 1)) +
        (PowerSeries.C (zVar 2) * PowerSeries.X *
            (1 + PowerSeries.C (zVar 0) * PowerSeries.X)) *
          shiftQ (charSeries (0, 1, 0)) := by
  have h := charSeries_sub_weightMinus_eq_sum (K := (1, 0, 0)) (by decide)
  have hwm : weightMinus (1, 0, 0) = (0, 1, 0) := rfl
  rw [hwm] at h
  dsimp only at h
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  rw [h, coeffPolyP_100_zero, coeffPolyP_100_one]

/-- Second level-one recurrence for the formal characters:
$\chi_{(0, 0, 1)} - \chi_{(0, 1, 0)} = q z_2 \chi^+_{(0, 0, 1)} + q z_3 \chi^+_{(0, 1, 0)}$. -/
theorem charSeries_lvl1_r2 :
    charSeries (0, 0, 1) - charSeries (0, 1, 0) =
      (PowerSeries.C (zVar 1) * PowerSeries.X) * shiftQ (charSeries (0, 0, 1)) +
        (PowerSeries.C (zVar 2) * PowerSeries.X) * shiftQ (charSeries (0, 1, 0)) := by
  have h := charSeries_sub_weightMinus_eq_sum (K := (0, 0, 1)) (by decide)
  have hwm : weightMinus (0, 0, 1) = (0, 1, 0) := rfl
  rw [hwm] at h
  dsimp only at h
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  rw [h, coeffPolyP_001_zero, coeffPolyP_001_one]

/-- Third level-one recurrence for the formal characters:
$\chi_{(0, 1, 0)} = \chi^+_{(1, 0, 0)}$. -/
theorem charSeries_lvl1_r3 :
    charSeries (0, 1, 0) = shiftQ (charSeries (1, 0, 0)) :=
  charSeries_zero_level_zero 1

/-! ### Level-one candidate system and explicit formulas
-/

/-- The level-one candidate family assigning `levelOneCand100`, `levelOneCand010`, and
`levelOneCand001` to the three level-$1$ weights `(1, 0, 0)`, `(0, 1, 0)`, and `(0, 0, 1)`. -/
noncomputable def levelOneCand (K : ℕ × ℕ × ℕ) : PowerSeries (MvPolynomial (Fin 3) ℤ) :=
  if K = (1, 0, 0) then levelOneCand100
  else if K = (0, 1, 0) then levelOneCand010
  else levelOneCand001

/-- Definitional unfolding of `levelOneCand`. -/
lemma levelOneCand_def (K : ℕ × ℕ × ℕ) :
    levelOneCand K =
      if K = (1, 0, 0) then levelOneCand100
      else if K = (0, 1, 0) then levelOneCand010
      else levelOneCand001 :=
  rfl

@[simp] lemma levelOneCand_one_zero_zero : levelOneCand (1, 0, 0) = levelOneCand100 := rfl
@[simp] lemma levelOneCand_zero_one_zero : levelOneCand (0, 1, 0) = levelOneCand010 := rfl
@[simp] lemma levelOneCand_zero_zero_one : levelOneCand (0, 0, 1) = levelOneCand001 := rfl

private lemma weightLevel_eq_one_cases {K : ℕ × ℕ × ℕ} (hK : weightLevel K = 1) :
    K = (1, 0, 0) ∨ K = (0, 1, 0) ∨ K = (0, 0, 1) := by
  rcases K with ⟨k₀, k₁, k₂⟩
  rw [weightLevel_mk] at hK
  rcases k₀ with _ | k₀
  · rcases k₁ with _ | k₁
    · have hk₂ : k₂ = 1 := by omega
      subst hk₂
      exact Or.inr (Or.inr rfl)
    · have hk₁ : k₁ = 0 := by omega
      have hk₂ : k₂ = 0 := by omega
      subst hk₁ hk₂
      exact Or.inr (Or.inl rfl)
  · have hk₀ : k₀ = 0 := by omega
    have hk₁ : k₁ = 0 := by omega
    have hk₂ : k₂ = 0 := by omega
    subst hk₀ hk₁ hk₂
    exact Or.inl rfl

/-- The candidate family `levelOneCand` solves the level-$1$ character system
`IsCharacterSystem 1`. -/
theorem levelOneCand_isCharacterSystem : IsCharacterSystem 1 levelOneCand := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K hK
    rcases weightLevel_eq_one_cases hK with rfl | rfl | rfl <;> simp
  · intro K hK
    rcases weightLevel_eq_one_cases hK with rfl | rfl | rfl <;> simp
  · intro K hK hpos
    rcases weightLevel_eq_one_cases hK with rfl | rfl | rfl
    · have hwm : weightMinus (1, 0, 0) = (0, 1, 0) := rfl
      rw [hwm]
      dsimp only
      rw [Finset.sum_range_succ, Finset.sum_range_one, coeffPolyP_100_zero, coeffPolyP_100_one]
      exact levelOneCand100_sub_010
    · exfalso; simp at hpos
    · have hwm : weightMinus (0, 0, 1) = (0, 1, 0) := rfl
      rw [hwm]
      dsimp only
      rw [Finset.sum_range_succ, Finset.sum_range_one, coeffPolyP_001_zero, coeffPolyP_001_one]
      exact levelOneCand001_sub_010
  · exact levelOneCand010_rel

/-- Level-one character formula: $\chi_{(1, 0, 0)}(\mathbf{z}, q) = F(\mathbf{z}, q)$. -/
theorem charSeries_one_zero_zero :
    charSeries (1, 0, 0) = seriesF :=
  (isCharacterSystem_eq_charSeries levelOneCand_isCharacterSystem (K := (1, 0, 0))
    (by decide)).symm

/-- Level-one character formula: $\chi_{(0, 1, 0)}(\mathbf{z}, q) = F(\mathbf{z}q, q)$. -/
theorem charSeries_zero_one_zero :
    charSeries (0, 1, 0) = shiftQ seriesF :=
  (isCharacterSystem_eq_charSeries levelOneCand_isCharacterSystem (K := (0, 1, 0))
    (by decide)).symm

/-- Level-one character formula:
$\chi_{(0, 0, 1)}(\mathbf{z}, q) = F((z_1 q, z_2, z_3 q), q) +
q z_3 F((z_1 q^2, z_2 q, z_3 q^2), q)$. -/
theorem charSeries_zero_zero_one :
    charSeries (0, 0, 1) =
      shiftZ levelOneShift101 seriesF +
        PowerSeries.C (zVar 2) * PowerSeries.X * shiftZ levelOneShift212 seriesF :=
  (isCharacterSystem_eq_charSeries levelOneCand_isCharacterSystem (K := (0, 0, 1))
    (by decide)).symm

/-! ### Level-one Meurman--Primc characters -/

/-- Level-one Meurman--Primc character formula:
$\widetilde{\chi}_{(1, 0)}(\mathbf{z}, q) = F(\mathbf{z}, q)$. -/
theorem mpCharSeries_one_zero :
    mpCharSeries 1 0 = seriesF := by
  rw [mpCharSeries_eq_sum 1 0, Finset.sum_range_one]
  simp [charSeries_one_zero_zero]

/-- Level-one Meurman--Primc character formula:
$\widetilde{\chi}_{(0, 1)}(\mathbf{z}, q) = F((z_1 q, z_2, z_3 q), q) +
q z_3 F((z_1 q^2, z_2 q, z_3 q^2), q) + z_3 F(\mathbf{z}q, q)$. -/
theorem mpCharSeries_zero_one :
    mpCharSeries 0 1 =
      shiftZ levelOneShift101 seriesF +
        PowerSeries.C (zVar 2) * PowerSeries.X * shiftZ levelOneShift212 seriesF +
        PowerSeries.C (zVar 2) * shiftQ seriesF := by
  rw [mpCharSeries_eq_sum 0 1, Finset.sum_range_succ, Finset.sum_range_one]
  simp [charSeries_zero_zero_one, charSeries_zero_one_zero]

/-! ### Low-degree sanity checks -/

private lemma coeff_zVar_sum (e : Fin 3 →₀ ℕ) :
    (zVar 0 + zVar 1 + zVar 2).coeff e =
      (if Finsupp.single 0 1 = e then 1 else 0) +
      (if Finsupp.single 1 1 = e then 1 else 0) +
      (if Finsupp.single 2 1 = e then 1 else 0) := by
  simp [zVar_def, AddMonoidAlgebra.coeff_add, MvPolynomial.coeff_X]

/-- At $q^1$, the coefficient of `seriesF` is $z_1 + z_2 + z_3$. -/
theorem coeff_one_seriesF :
    PowerSeries.coeff 1 seriesF = zVar 0 + zVar 1 + zVar 2 := by
  refine MvPolynomial.ext _ _ fun e ↦ ?_
  have h1 := congrArg (PowerSeries.coeff 1) (zCoeff_seriesF e)
  rw [coeff_zCoeff] at h1
  rw [h1, coeff_zVar_sum]
  by_cases h0 : e = Finsupp.single 0 1
  · subst h0
    have hcoeff : PowerSeries.coeff 1 (seriesFCoeff 1 0 0) = 1 := by
      rw [seriesFCoeff_def, seriesFQExp_def]; norm_num
    simp [hcoeff, Finsupp.single_eq_single_iff]
  · by_cases h1' : e = Finsupp.single 1 1
    · subst h1'
      have hcoeff : PowerSeries.coeff 1 (seriesFCoeff 0 1 0) = 1 := by
        rw [seriesFCoeff_def, seriesFQExp_def]; norm_num
      simp [hcoeff, Finsupp.single_eq_single_iff]
    · by_cases h2 : e = Finsupp.single 2 1
      · subst h2
        have hcoeff : PowerSeries.coeff 1 (seriesFCoeff 0 0 1) = 1 := by
          rw [seriesFCoeff_def, seriesFQExp_def]; norm_num
        simp [hcoeff, Finsupp.single_eq_single_iff]
      · have hne : ¬ (e 0 + e 1 + e 2 ≤ 1) ∨ e = 0 := by
          by_cases he0 : e = 0
          · exact Or.inr he0
          · left
            intro hle
            have hsum0 : e 0 + e 1 + e 2 = 0 := by
              by_contra hne_sum
              rcases Nat.eq_zero_or_pos (e 0) with ha | hpa
              · rcases Nat.eq_zero_or_pos (e 1) with hb | hpb
                · apply h2; ext j; fin_cases j <;> simp [ha, hb]; omega
                · apply h1'; ext j; fin_cases j <;> simp [ha] <;> omega
              · apply h0; ext j; fin_cases j <;> simp <;> omega
            apply he0
            ext j
            fin_cases j <;> simp <;> omega
        rcases hne with hgt | rfl
        · rw [coeff_seriesFCoeff_eq_zero_of_add_lt (by omega)]
          simp [Ne.symm h0, Ne.symm h1', Ne.symm h2]
        · simp

/-- At $q^1$, the coefficient of $\chi_{(1, 0, 0)}$ equals $z_1 + z_2 + z_3$. -/
theorem coeff_one_charSeries_one_zero_zero :
    PowerSeries.coeff 1 (charSeries (1, 0, 0)) = zVar 0 + zVar 1 + zVar 2 := by
  rw [charSeries_one_zero_zero, coeff_one_seriesF]

end Papers.arxiv_2610_08251
