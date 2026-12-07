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

public import Papers.arxiv_2601_03910.MatrixSplitting

import Mathlib.Data.Fintype.BigOperators

/-!
# Orbit Averaging and Mutual Singularity of Associated Permutant Measures

Formalization of orbit averaging (`\ref{prop:gpm}`), representation of the positive and negative
parts $F^\oplus$ and $F^\ominus$ (`\ref{carperm+-}`), and mutual singularity of the associated
orbit-averaged measures (`\ref{prop:singular}`) from Section 4 of Francesco Conti, Patrizio Frosini,
and Nicola Quercioli, *An Algebraic Representation Theorem for Linear GENEOs in Machine Learning*
(`arXiv:2601.03910v3`):

1. **Orbit-averaged measures (`\ref{prop:gpm}`)**: `isTPermutantMeasure_sub`, point-mass orbit
   average `orbitAvgMass T c`, `orbitAvgMeasure T c`, `isTPermutantMeasure_orbitAvgMeasure`,
   group-averaging identity `orbitAvgMass_eq_group_avg`, and mass preservation
   `sum_orbitAvgMass`.
2. **Representation of positive/negative parts (`\ref{carperm+-}`)**:
   `matrix_eq_sum_orbitAvg_rectPerm` and `geneoOfMeasure_orbitAvg_eq`.
3. **Mutual singularity (`\ref{prop:singular}`)**:
   `pos_neg_orbitAvgMeasure_mutuallySingular` and Mathlib measure-theoretic mutual singularity
   `associated_jordanDecomposition`.

## Main declarations

- `Papers.arxiv_2601_03910.isTPermutantMeasure_sub`,
  `Papers.arxiv_2601_03910.orbitAvgMass`, `Papers.arxiv_2601_03910.orbitAvgMeasure`,
  `Papers.arxiv_2601_03910.orbitAvgMeasure_singleton`,
  `Papers.arxiv_2601_03910.orbitAvgMass_permutantAction`,
  `Papers.arxiv_2601_03910.isTPermutantMeasure_orbitAvgMeasure`,
  `Papers.arxiv_2601_03910.orbitAvgMass_eq_group_avg`,
  `Papers.arxiv_2601_03910.sum_orbitAvgMass`,
  `Papers.arxiv_2601_03910.orbitAvgMass_nonneg`
- `Papers.arxiv_2601_03910.matrix_eq_sum_orbitAvg_rectPerm`,
  `Papers.arxiv_2601_03910.geneoOfMeasure_orbitAvg_eq`
- `Papers.arxiv_2601_03910.pos_neg_orbitAvgMeasure_mutuallySingular`,
  `Papers.arxiv_2601_03910.associated_jordanDecomposition`

## Source correspondence

- `main.tex` (`arXiv:2601.03910v3`), Section 4:
  - `\label{prop:gpm}`: `Papers.arxiv_2601_03910.isTPermutantMeasure_orbitAvgMeasure`,
    `Papers.arxiv_2601_03910.isTPermutantMeasure_sub`.
  - `\label{carperm+-}`: `Papers.arxiv_2601_03910.geneoOfMeasure_orbitAvg_eq`,
    `Papers.arxiv_2601_03910.matrix_eq_sum_orbitAvg_rectPerm`.
  - `\label{prop:singular}`:
    `Papers.arxiv_2601_03910.pos_neg_orbitAvgMeasure_mutuallySingular`,
    `Papers.arxiv_2601_03910.associated_jordanDecomposition`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_03910

open Finset Function MeasureTheory

/-! ### 1. Orbit averaging and Proposition `\ref{prop:gpm}` -/

section OrbitAveragingBasic

variable {X Y : Type*} {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)}

/-- The difference of two generalized $T$-permutant measures is a generalized $T$-permutant
measure. -/
theorem isTPermutantMeasure_sub {T : G →* K} {μ₁ μ₂ : @SignedMeasure (Y → X) ⊤}
    (h₁ : IsTPermutantMeasure T μ₁) (h₂ : IsTPermutantMeasure T μ₂) :
    IsTPermutantMeasure T (μ₁ - μ₂) := by
  let _ : MeasurableSpace (Y → X) := ⊤
  intro g H
  change μ₁ (permutantAction T g '' H) - μ₂ (permutantAction T g '' H) = μ₁ H - μ₂ H
  rw [h₁ g H, h₂ g H]

variable [Fintype X] [Fintype Y] [DecidableEq Y]

/-- Point-mass orbit average of a weight function `c : (Y → X) → ℝ` along the action
`permutantAction T`:
`orbitAvgMass T c h = (∑ f ∈ orbit(h), c f) / |orbit(h)|`. -/
noncomputable def orbitAvgMass (T : G →* K) (c : (Y → X) → ℝ) (h : Y → X) : ℝ := by
  classical
  exact (∑ f ∈ Finset.univ.filter (fun f ↦ f ∈ permutantOrbit T h), c f) /
    ((Finset.univ.filter (fun f ↦ f ∈ permutantOrbit T h)).card : ℝ)

/-- The orbit-averaged finite signed measure on `Y → X` associated with weight `c`. -/
noncomputable def orbitAvgMeasure (T : G →* K) (c : (Y → X) → ℝ) :
    @SignedMeasure (Y → X) ⊤ :=
  signedMeasureOfMass (orbitAvgMass T c)

@[simp]
theorem orbitAvgMeasure_singleton (T : G →* K) (c : (Y → X) → ℝ) (h : Y → X) :
    orbitAvgMeasure T c {h} = orbitAvgMass T c h :=
  signedMeasureOfMass_singleton _ h

/-- `orbitAvgMass T c` is invariant under `permutantAction T`. -/
theorem orbitAvgMass_permutantAction (T : G →* K) (c : (Y → X) → ℝ) (g : G) (h : Y → X) :
    orbitAvgMass T c (permutantAction T g h) = orbitAvgMass T c h := by
  classical
  have horb : permutantOrbit T (permutantAction T g h) = permutantOrbit T h :=
    permutantOrbit_eq_of_mem T ⟨g, rfl⟩
  simp only [orbitAvgMass, horb]

/-- For every weight function `c : (Y → X) → ℝ`, `orbitAvgMeasure T c` is a generalized
$T$-permutant measure. -/
theorem isTPermutantMeasure_orbitAvgMeasure (T : G →* K) (c : (Y → X) → ℝ) :
    IsTPermutantMeasure T (orbitAvgMeasure T c) := by
  rw [isTPermutantMeasure_iff_singleton]
  intro g h
  rw [orbitAvgMeasure_singleton, orbitAvgMeasure_singleton]
  exact orbitAvgMass_permutantAction T c g h

/-- Orbit average expressed as group average:
`orbitAvgMass T c h = (1 / |G|) * ∑ g : G, c (permutantAction T g h)`. -/
theorem orbitAvgMass_eq_group_avg [Fintype G] (T : G →* K) (c : (Y → X) → ℝ) (h : Y → X) :
    orbitAvgMass T c h =
      (∑ g : G, c (permutantAction T g h)) / (Fintype.card G : ℝ) := by
  classical
  let orbFin : Finset (Y → X) := Finset.univ.filter (fun f ↦ f ∈ permutantOrbit T h)
  let stabFin : Finset G := Finset.univ.filter (fun g : G ↦ permutantAction T g h = h)
  have hfiber_card : ∀ f ∈ orbFin,
      (Finset.univ.filter (fun g : G ↦ permutantAction T g h = f)).card = stabFin.card := by
    intro f hf
    simp only [orbFin, Finset.mem_filter, Finset.mem_univ, true_and, mem_permutantOrbit_iff] at hf
    rcases hf with ⟨g₀, rfl⟩
    refine Finset.card_bij (fun g _ ↦ g₀⁻¹ * g) ?_ ?_ ?_
    · intro g hg
      simp only [stabFin, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      rw [permutantAction_mul, hg, ← permutantAction_mul, inv_mul_cancel, permutantAction_one]
    · intro g₁ _ g₂ _ hEq
      exact mul_left_cancel hEq
    · intro s hs
      simp only [stabFin, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      refine ⟨g₀ * s, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [permutantAction_mul, hs]
  have hcard_G : stabFin.card * orbFin.card = Fintype.card G := by
    have hpart := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset G)) (t := orbFin) (f := fun g : G ↦ permutantAction T g h)
      (fun g _ ↦ by
        simp only [Finset.mem_coe, orbFin, Finset.mem_filter, Finset.mem_univ, true_and,
          mem_permutantOrbit_iff]
        exact ⟨g, rfl⟩)
    rw [Finset.card_univ] at hpart
    rw [hpart]
    calc
      stabFin.card * orbFin.card = ∑ _f ∈ orbFin, stabFin.card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ = ∑ f ∈ orbFin, (Finset.univ.filter (fun g : G ↦ permutantAction T g h = f)).card :=
        Finset.sum_congr rfl fun f hf ↦ (hfiber_card f hf).symm
  have hsum_group :
      ∑ g : G, c (permutantAction T g h) =
        (stabFin.card : ℝ) * ∑ f ∈ orbFin, c f := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun g : G ↦ permutantAction T g h)
      (t := orbFin) (fun g _ ↦ by
        simp only [orbFin, Finset.mem_filter, Finset.mem_univ, true_and, mem_permutantOrbit_iff]
        exact ⟨g, rfl⟩), Finset.mul_sum]
    refine Finset.sum_congr rfl fun f hf ↦ ?_
    calc
      ∑ g ∈ Finset.univ.filter (fun g : G ↦ permutantAction T g h = f),
          c (permutantAction T g h)
        = ∑ _g ∈ Finset.univ.filter (fun g : G ↦ permutantAction T g h = f), c f :=
          Finset.sum_congr rfl fun g hg ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
            rw [hg]
      _ = ((Finset.univ.filter (fun g : G ↦ permutantAction T g h = f)).card : ℝ) * c f := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (stabFin.card : ℝ) * c f := by rw [hfiber_card f hf]
  have hG_ne : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have horb_ne : (orbFin.card : ℝ) ≠ 0 := by
    have hmem : h ∈ orbFin := by simp [orbFin, mem_permutantOrbit_self]
    exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨h, hmem⟩).ne'
  rw [orbitAvgMass]
  change (∑ f ∈ orbFin, c f) / (orbFin.card : ℝ) = _
  rw [div_eq_div_iff horb_ne hG_ne, hsum_group]
  have hnat : (stabFin.card : ℝ) * (orbFin.card : ℝ) = (Fintype.card G : ℝ) := by
    exact_mod_cast hcard_G
  rw [← hnat]
  ring

/-- Key sum identity: `∑ h : Y → X, orbitAvgMass T c h = ∑ h : Y → X, c h`. -/
theorem sum_orbitAvgMass (T : G →* K) (c : (Y → X) → ℝ) :
    ∑ h : Y → X, orbitAvgMass T c h = ∑ h : Y → X, c h := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have hG_ne : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp_rw [orbitAvgMass_eq_group_avg]
  rw [← Finset.sum_div, Finset.sum_comm]
  have hinner : ∀ g : G, ∑ h : Y → X, c (permutantAction T g h) = ∑ h : Y → X, c h :=
    fun g ↦ Fintype.sum_equiv (permutantActionEquiv T g) _ _ (fun _ ↦ rfl)
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hG_ne]

/-- Nonnegativity of `orbitAvgMass` for nonnegative weights `c`. -/
theorem orbitAvgMass_nonneg (T : G →* K) {c : (Y → X) → ℝ} (hc : ∀ h, 0 ≤ c h) (h : Y → X) :
    0 ≤ orbitAvgMass T c h := by
  classical
  have : Fintype G := Fintype.ofFinite G
  rw [orbitAvgMass_eq_group_avg]
  exact div_nonneg (Finset.sum_nonneg fun g _ ↦ hc _) (Nat.cast_nonneg _)

end OrbitAveragingBasic

/-! ### 2. Proposition `\ref{carperm+-}` and Proposition `\ref{prop:singular}` -/

section OrbitAveragingMatrix

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {G : Subgroup (Equiv.Perm X)} {K : Subgroup (Equiv.Perm Y)}

/-- If `F` is a linear GEO with matrix `B = ∑ h, c h • R(h)`, then
`B = ∑ h, orbitAvgMeasure T c {h} • R(h)`. -/
theorem matrix_eq_sum_orbitAvg_rectPerm
    {T : G →* K} {F : (X → ℝ) → (Y → ℝ)} (hF : IsLinearGEO T F)
    {c : (Y → X) → ℝ} (hc_mat : matrixOfOp F = ∑ h : Y → X, c h • Matrix.rectPermMatrix ℝ h) :
    matrixOfOp F = ∑ h : Y → X, orbitAvgMeasure T c {h} • Matrix.rectPermMatrix ℝ h := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have hG_ne : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have havg : matrixOfOp F =
      (Fintype.card G : ℝ)⁻¹ •
        ∑ g : G, Matrix.rectPermMatrix ℝ (T g : Equiv.Perm Y) * matrixOfOp F *
          Matrix.rectPermMatrix ℝ ((g⁻¹ : G) : Equiv.Perm X) := by
    have hconst :
        ∑ g : G, Matrix.rectPermMatrix ℝ (T g : Equiv.Perm Y) * matrixOfOp F *
            Matrix.rectPermMatrix ℝ ((g⁻¹ : G) : Equiv.Perm X) =
          (Fintype.card G : ℝ) • matrixOfOp F := by
      have : ∀ g : G, Matrix.rectPermMatrix ℝ (T g : Equiv.Perm Y) * matrixOfOp F *
          Matrix.rectPermMatrix ℝ ((g⁻¹ : G) : Equiv.Perm X) = matrixOfOp F :=
        fun g ↦ permMatrix_mul_matrixOfOp_mul_inv hF g
      simp_rw [this, Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul ℝ]
    rw [hconst, smul_smul, inv_mul_cancel₀ hG_ne, one_smul]
  have hconj : ∀ (g : G) (f : Y → X),
      Matrix.rectPermMatrix ℝ (T g : Equiv.Perm Y) * Matrix.rectPermMatrix ℝ f *
        Matrix.rectPermMatrix ℝ ((g⁻¹ : G) : Equiv.Perm X) =
      Matrix.rectPermMatrix ℝ (permutantAction T g⁻¹ f) := by
    intro g f
    rw [← Matrix.rectPermMatrix_comp, ← Matrix.rectPermMatrix_comp]
    congr 1
    ext y
    simp [permutantAction_apply, map_inv]
  calc
    matrixOfOp F
      = (Fintype.card G : ℝ)⁻¹ •
          ∑ g : G, Matrix.rectPermMatrix ℝ (T g : Equiv.Perm Y) *
            (∑ f : Y → X, c f • Matrix.rectPermMatrix ℝ f) *
            Matrix.rectPermMatrix ℝ ((g⁻¹ : G) : Equiv.Perm X) := by
        conv_lhs => rw [havg]
        rw [hc_mat]
    _ = (Fintype.card G : ℝ)⁻¹ •
          ∑ g : G, ∑ f : Y → X, c f • Matrix.rectPermMatrix ℝ (permutantAction T g⁻¹ f) := by
        congr 1
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        rw [Matrix.mul_smul, Matrix.smul_mul, hconj g f]
    _ = (Fintype.card G : ℝ)⁻¹ •
          ∑ g : G, ∑ h : Y → X, c (permutantAction T g h) • Matrix.rectPermMatrix ℝ h := by
        congr 1
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        refine Fintype.sum_equiv (permutantActionEquiv T g⁻¹) _ _ fun f ↦ ?_
        simp only [permutantActionEquiv_apply]
        rw [← permutantAction_mul, mul_inv_cancel, permutantAction_one]
    _ = ∑ h : Y → X,
          ((∑ g : G, c (permutantAction T g h)) / (Fintype.card G : ℝ)) •
            Matrix.rectPermMatrix ℝ h := by
        rw [Finset.sum_comm, Finset.smul_sum]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        rw [← Finset.sum_smul, smul_smul, div_eq_inv_mul]
    _ = ∑ h : Y → X, orbitAvgMeasure T c {h} • Matrix.rectPermMatrix ℝ h := by
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        rw [orbitAvgMeasure_singleton, orbitAvgMass_eq_group_avg]

/-- If `F` is a linear GEO with matrix `matrixOfOp F = ∑ h, c h • rectPermMatrix ℝ h`, then
`F φ = geneoOfMeasure (orbitAvgMeasure T c) φ` for every `φ : X → ℝ`. -/
theorem geneoOfMeasure_orbitAvg_eq
    {T : G →* K} {F : (X → ℝ) → (Y → ℝ)} (hF : IsLinearGEO T F)
    {c : (Y → X) → ℝ} (hc_mat : matrixOfOp F = ∑ h : Y → X, c h • Matrix.rectPermMatrix ℝ h)
    (φ : X → ℝ) :
    F φ = geneoOfMeasure (orbitAvgMeasure T c) φ := by
  rw [← matrixOfOp_mulVec hF.1 φ, matrix_eq_sum_orbitAvg_rectPerm hF hc_mat,
    Matrix.sum_mulVec, geneoOfMeasure_eq_sum_smul]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [Matrix.smul_mulVec, Matrix.rectPermMatrix_mulVec]

/-- When `Y` is nonempty, the positive and negative orbit-averaged measures `orbitAvgMeasure T cPos`
and `orbitAvgMeasure T cNeg` are mutually singular on singletons (for every `h`, at least one of
`μ⁺ {h}` and `μ⁻ {h}` vanishes). -/
theorem pos_neg_orbitAvgMeasure_mutuallySingular [Nonempty Y]
    {T : G →* K} {F : (X → ℝ) → (Y → ℝ)} (hF : IsLinearGEO T F)
    {cPos cNeg : (Y → X) → ℝ}
    (hcPos_nn : ∀ h, 0 ≤ cPos h) (hcNeg_nn : ∀ h, 0 ≤ cNeg h)
    (hcPos_mat : matrixPosPart (matrixOfOp F) = ∑ h : Y → X, cPos h • Matrix.rectPermMatrix ℝ h)
    (hcNeg_mat : matrixNegPart (matrixOfOp F) = ∑ h : Y → X, cNeg h • Matrix.rectPermMatrix ℝ h)
    (h : Y → X) :
    orbitAvgMeasure T cPos {h} = 0 ∨ orbitAvgMeasure T cNeg {h} = 0 := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have hPos_nn : ∀ f, 0 ≤ orbitAvgMeasure T cPos {f} := fun f ↦ by
    rw [orbitAvgMeasure_singleton]; exact orbitAvgMass_nonneg T hcPos_nn f
  have hNeg_nn : ∀ f, 0 ≤ orbitAvgMeasure T cNeg {f} := fun f ↦ by
    rw [orbitAvgMeasure_singleton]; exact orbitAvgMass_nonneg T hcNeg_nn f
  rcases eq_or_lt_of_le (hPos_nn h) with h0 | hPos_gt
  · exact Or.inl h0.symm
  · rcases eq_or_lt_of_le (hNeg_nn h) with h0 | hNeg_gt
    · exact Or.inr h0.symm
    · exfalso
      rw [orbitAvgMeasure_singleton, orbitAvgMass_eq_group_avg] at hPos_gt
      have hsum_pos : 0 < ∑ g : G, cPos (permutantAction T g h) := by
        have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
        exact (div_pos_iff_of_pos_right hG_pos).mp hPos_gt
      have hex : ∃ g : G, 0 < cPos (permutantAction T g h) := by
        by_contra hno
        push Not at hno
        have hle : ∑ g : G, cPos (permutantAction T g h) ≤ 0 :=
          Finset.sum_nonpos fun g _ ↦ hno g
        linarith
      obtain ⟨g, hg_pos⟩ := hex
      set f := permutantAction T g h
      obtain ⟨y₀⟩ := ‹Nonempty Y›
      set x₀ := f y₀
      have hbPos_gt : 0 < matrixPosPart (matrixOfOp F) y₀ x₀ := by
        rw [hcPos_mat]
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.rectPermMatrix_apply]
        calc
          0 < cPos f := hg_pos
          _ = cPos f * (if f y₀ = x₀ then 1 else 0) := by simp [x₀]
          _ ≤ ∑ u : Y → X, cPos u * (if u y₀ = x₀ then 1 else 0) :=
            Finset.single_le_sum (f := fun u : Y → X ↦ cPos u * (if u y₀ = x₀ then (1 : ℝ) else 0))
              (fun u _ ↦ mul_nonneg (hcPos_nn u) (by split_ifs <;> norm_num))
              (Finset.mem_univ f)
      have hbNeg_eq : matrixNegPart (matrixOfOp F) y₀ x₀ = 0 :=
        (matrixOfOp_pos_neg_disjoint (matrixOfOp F) y₀ x₀).1 hbPos_gt.ne'
      have hBneg_avg :
          matrixNegPart (matrixOfOp F) =
            ∑ u : Y → X, orbitAvgMeasure T cNeg {u} • Matrix.rectPermMatrix ℝ u := by
        have h1 := matrix_eq_sum_orbitAvg_rectPerm (opNegPart_isLinearGEO hF)
          (by rw [matrixOfOp_opNegPart]; exact hcNeg_mat)
        rwa [matrixOfOp_opNegPart] at h1
      have hbNeg_ge : orbitAvgMeasure T cNeg {f} ≤ matrixNegPart (matrixOfOp F) y₀ x₀ := by
        rw [hBneg_avg]
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.rectPermMatrix_apply]
        calc
          orbitAvgMeasure T cNeg {f}
            = orbitAvgMeasure T cNeg {f} * (if f y₀ = x₀ then 1 else 0) := by simp [x₀]
          _ ≤ ∑ u : Y → X, orbitAvgMeasure T cNeg {u} * (if u y₀ = x₀ then 1 else 0) :=
            Finset.single_le_sum
              (f := fun u : Y → X ↦ orbitAvgMeasure T cNeg {u} * (if u y₀ = x₀ then (1 : ℝ) else 0))
              (fun u _ ↦ mul_nonneg (hNeg_nn u) (by split_ifs <;> norm_num))
              (Finset.mem_univ f)
      have hinv : orbitAvgMeasure T cNeg {f} = orbitAvgMeasure T cNeg {h} :=
        (isTPermutantMeasure_iff_singleton T _).mp
          (isTPermutantMeasure_orbitAvgMeasure T cNeg) g h
      linarith

/-- Measure-theoretic mutual singularity in Mathlib's `MeasureTheory.Measure.MutuallySingular`
sense: the underlying nonnegative finite measures of `orbitAvgMeasure T cPos` and
`orbitAvgMeasure T cNeg` are mutually singular. -/
theorem associated_jordanDecomposition [Nonempty Y]
    {T : G →* K} {F : (X → ℝ) → (Y → ℝ)} (hF : IsLinearGEO T F)
    {cPos cNeg : (Y → X) → ℝ}
    (hcPos_nn : ∀ h, 0 ≤ cPos h) (hcNeg_nn : ∀ h, 0 ≤ cNeg h)
    (hcPos_mat : matrixPosPart (matrixOfOp F) = ∑ h : Y → X, cPos h • Matrix.rectPermMatrix ℝ h)
    (hcNeg_mat : matrixNegPart (matrixOfOp F) = ∑ h : Y → X, cNeg h • Matrix.rectPermMatrix ℝ h) :
    let _ : MeasurableSpace (Y → X) := ⊤
    let μPosM : Measure (Y → X) :=
      ∑ h : Y → X, ENNReal.ofReal (orbitAvgMass T cPos h) • Measure.dirac h
    let μNegM : Measure (Y → X) :=
      ∑ h : Y → X, ENNReal.ofReal (orbitAvgMass T cNeg h) • Measure.dirac h
    μPosM ⟂ₘ μNegM := by
  let _ : MeasurableSpace (Y → X) := ⊤
  have hsum_meas : ∀ (s : Set (Y → X)) (t : Finset (Y → X)) (f : (Y → X) → Measure (Y → X)),
      (∑ h ∈ t, f h) s = ∑ h ∈ t, f h s := by
    intro s t f
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, _root_.add_apply, ih, Finset.sum_insert ha]
  refine ⟨{h : Y → X | orbitAvgMeasure T cPos {h} = 0}, MeasurableSet.of_discrete, ?_, ?_⟩
  · rw [hsum_meas]
    refine Finset.sum_eq_zero fun h _ ↦ ?_
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_apply, Pi.one_apply,
      mul_ite, mul_one, mul_zero]
    split_ifs with hh
    · simp only [Set.mem_ofPred_eq, orbitAvgMeasure_singleton] at hh
      simp [hh]
    · rfl
  · rw [hsum_meas]
    refine Finset.sum_eq_zero fun h _ ↦ ?_
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_apply, Pi.one_apply,
      mul_ite, mul_one, mul_zero]
    split_ifs with hh
    · simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hh
      have hsing := pos_neg_orbitAvgMeasure_mutuallySingular hF hcPos_nn hcNeg_nn
        hcPos_mat hcNeg_mat h
      rcases hsing with h0 | h0
      · exact False.elim (hh h0)
      · rw [orbitAvgMeasure_singleton] at h0
        simp [h0]
    · rfl

end OrbitAveragingMatrix

end Papers.arxiv_2601_03910
