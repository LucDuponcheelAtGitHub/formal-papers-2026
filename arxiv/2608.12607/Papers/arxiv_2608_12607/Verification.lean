module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aishwarya P. Das, Durgesh Kumar, "A Quantum
   Latin Square of Order Six with Cardinality 29", arXiv:2608.12607,
   https://arxiv.org/abs/2608.12607. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_12607.Preliminaries
public import Papers.arxiv_2608_12607.Construction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Verification of the Punctured Array `V₂₉` and Quantum Latin Square `Φ₂₉`

Verification under standard Lean axioms that the order-six off-diagonal array `V₂₉` defined in
`Construction.lean` is a real punctured orthonormal array in `ℝ⁵`, together with its diagonal
extension to the real order-six quantum Latin square `Φ₂₉`:

## Main declarations

- `V29Entry_row_orthonormal`: every punctured row of `V29Entry` is an orthonormal basis of `ℝ⁵`.
- `inner_v20_YVec`, `inner_v20_TVec`, `inner_v30_YVec`, `inner_v30_TVec`, `inner_v20_v40`,
  `inner_v30_v40`: exact inner-product identities and column-0 orthogonalities.
- `V29Entry_col_orthonormal`: every punctured column of `V29Entry` is an orthonormal basis of `ℝ⁵`,
  with column 1 recovered via `punctured_missing_column_real`.
- `V29`, `V29_entries`: the packaged real punctured orthonormal array of order six.
- `Phi29`, `Phi29_def`, `Phi29_isReal`, `Phi29_card_eq_one_add`: the real order-six quantum Latin
  square obtained by diagonal extension of `V29`.

## Source correspondence

From `QLS6_cardinality_29.tex` (`arXiv:2608.12607`), Section 3:
- Proposition 3.1 (`QLS6_cardinality_29.tex:429-431`): `V29Entry_row_orthonormal`,
  `V29Entry_col_orthonormal`, `V29`.
- Eq. (26) (`QLS6_cardinality_29.tex:514-519`): `Phi29`, `Phi29_isReal`, `Phi29_card_eq_one_add`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_12607

/-! ### Punctured indexing and span-orthogonality helpers -/

private def punctureIdx (i : Fin 6) (k : { k : Fin 6 // k ≠ i }) : Fin 5 :=
  if hk : k.1.val < i.val then ⟨k.1.val, by omega⟩
  else ⟨k.1.val - 1, by have := k.2; omega⟩

private theorem punctureIdx_injective (i : Fin 6) : Function.Injective (punctureIdx i) := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ h
  have hval : (punctureIdx i ⟨a, ha⟩).val = (punctureIdx i ⟨b, hb⟩).val := congrArg Fin.val h
  have hne_a : a.val ≠ i.val := fun heq ↦ ha (Fin.ext heq)
  have hne_b : b.val ≠ i.val := fun heq ↦ hb (Fin.ext heq)
  by_cases h1 : a.val < i.val <;> by_cases h2 : b.val < i.val <;>
    simp only [punctureIdx, h1, h2, ↓reduceDIte] at hval
  · exact Subtype.ext (Fin.ext hval)
  · omega
  · omega
  · exact Subtype.ext (Fin.ext (show a.val = b.val by omega))

private theorem orthonormal_punctured_of_quint {i : Fin 6}
    {f : { k : Fin 6 // k ≠ i } → EuclideanSpace ℝ (Fin 5)}
    {v₀ v₁ v₂ v₃ v₄ : EuclideanSpace ℝ (Fin 5)}
    (hquint : Orthonormal ℝ (quintVec v₀ v₁ v₂ v₃ v₄))
    (hf : ∀ k : { k : Fin 6 // k ≠ i }, f k = quintVec v₀ v₁ v₂ v₃ v₄ (punctureIdx i k)) :
    Orthonormal ℝ f := by
  have heq : f = quintVec v₀ v₁ v₂ v₃ v₄ ∘ punctureIdx i := funext hf
  rw [heq]
  exact hquint.comp _ (punctureIdx_injective i)

private theorem inner_smul_add_smul_left {s a b : ℝ} {x y w : EuclideanSpace ℝ (Fin 5)}
    (hxw : inner ℝ x w = 0) (hyw : inner ℝ y w = 0) :
    inner ℝ (s • (a • x + b • y)) w = 0 := by
  rw [real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, hxw, hyw]
  ring

private theorem inner_smul_sub_smul_left {s a b : ℝ} {x y w : EuclideanSpace ℝ (Fin 5)}
    (hxw : inner ℝ x w = 0) (hyw : inner ℝ y w = 0) :
    inner ℝ (s • (a • x - b • y)) w = 0 := by
  rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hxw, hyw]
  ring

private theorem orthonormal_quint_replace_pair
    {u₀ u₁ x y w₂ w₃ w₄ : EuclideanSpace ℝ (Fin 5)}
    (hpair : Orthonormal ℝ (pairVec u₀ u₁))
    (hrest : Orthonormal ℝ (tripleVec w₂ w₃ w₄))
    (hu₀ : ∀ w, inner ℝ x w = 0 → inner ℝ y w = 0 → inner ℝ u₀ w = 0)
    (hu₁ : ∀ w, inner ℝ x w = 0 → inner ℝ y w = 0 → inner ℝ u₁ w = 0)
    (hx₂ : inner ℝ x w₂ = 0) (hy₂ : inner ℝ y w₂ = 0)
    (hx₃ : inner ℝ x w₃ = 0) (hy₃ : inner ℝ y w₃ = 0)
    (hx₄ : inner ℝ x w₄ = 0) (hy₄ : inner ℝ y w₄ = 0) :
    Orthonormal ℝ (quintVec u₀ u₁ w₂ w₃ w₄) := by
  rw [orthonormal_pair_iff] at hpair
  rw [orthonormal_triple_iff] at hrest
  rw [orthonormal_quint_iff]
  exact ⟨⟨hpair.1, hpair.2.1, hrest.1, hrest.2.1, hrest.2.2.1⟩,
    ⟨hpair.2.2, hu₀ w₂ hx₂ hy₂, hu₀ w₃ hx₃ hy₃, hu₀ w₄ hx₄ hy₄,
     hu₁ w₂ hx₂ hy₂, hu₁ w₃ hx₃ hy₃, hu₁ w₄ hx₄ hy₄,
     hrest.2.2.2.1, hrest.2.2.2.2.1, hrest.2.2.2.2.2⟩⟩

private theorem inner_v13_eq_zero {w : EuclideanSpace ℝ (Fin 5)}
    (h42 : inner ℝ v42 w = 0) (h45 : inner ℝ v45 w = 0) : inner ℝ v13 w = 0 := by
  rw [v13_def]; exact inner_smul_add_smul_left h42 h45

private theorem inner_v10_eq_zero {w : EuclideanSpace ℝ (Fin 5)}
    (h42 : inner ℝ v42 w = 0) (h45 : inner ℝ v45 w = 0) : inner ℝ v10 w = 0 := by
  rw [v10_def]; exact inner_smul_sub_smul_left h42 h45

private theorem inner_v43_eq_zero {w : EuclideanSpace ℝ (Fin 5)}
    (h12 : inner ℝ v12 w = 0) (h15 : inner ℝ v15 w = 0) : inner ℝ v43 w = 0 := by
  rw [v43_def]; exact inner_smul_add_smul_left h12 h15

private theorem inner_TVec_eq_zero {w : EuclideanSpace ℝ (Fin 5)}
    (h12 : inner ℝ v12 w = 0) (h15 : inner ℝ v15 w = 0) : inner ℝ TVec w = 0 := by
  rw [TVec_def]; exact inner_smul_sub_smul_left h12 h15

private theorem inner_v20_eq_zero {w : EuclideanSpace ℝ (Fin 5)}
    (hQ : inner ℝ QVec w = 0) (hS : inner ℝ SVec w = 0) : inner ℝ v20 w = 0 := by
  rw [v20_eq]; exact inner_smul_sub_smul_left hQ hS

private theorem inner_v21_eq_zero {w : EuclideanSpace ℝ (Fin 5)}
    (hQ : inner ℝ QVec w = 0) (hS : inner ℝ SVec w = 0) : inner ℝ v21 w = 0 := by
  rw [v21_eq]; exact inner_smul_add_smul_left hQ hS

private theorem inner_v30_eq_zero {w : EuclideanSpace ℝ (Fin 5)}
    (hP : inner ℝ PVec w = 0) (hR : inner ℝ RVec w = 0) : inner ℝ v30 w = 0 := by
  rw [v30_eq]; exact inner_smul_sub_smul_left hP hR

private theorem inner_v31_eq_zero {w : EuclideanSpace ℝ (Fin 5)}
    (hP : inner ℝ PVec w = 0) (hR : inner ℝ RVec w = 0) : inner ℝ v31 w = 0 := by
  rw [v31_eq]; exact inner_smul_add_smul_left hP hR

private theorem inner_v40_eq_zero {w : EuclideanSpace ℝ (Fin 5)}
    (hY : inner ℝ YVec w = 0) (hT : inner ℝ TVec w = 0) : inner ℝ v40 w = 0 := by
  rw [v40_def]; exact inner_smul_add_smul_left hY hT

private theorem inner_v41_eq_zero {w : EuclideanSpace ℝ (Fin 5)}
    (hY : inner ℝ YVec w = 0) (hT : inner ℝ TVec w = 0) : inner ℝ v41 w = 0 := by
  rw [v41_def]; exact inner_smul_sub_smul_left hY hT

private theorem inner_v50_eq_zero {w : EuclideanSpace ℝ (Fin 5)}
    (h13 : inner ℝ v13 w = 0) (h43 : inner ℝ v43 w = 0) : inner ℝ v50 w = 0 := by
  rw [v50_def]; exact inner_smul_sub_smul_left h13 h43

private theorem inner_v51_eq_zero {w : EuclideanSpace ℝ (Fin 5)}
    (h13 : inner ℝ v13 w = 0) (h43 : inner ℝ v43 w = 0) : inner ℝ v51 w = 0 := by
  rw [v51_def]; exact inner_smul_add_smul_left h13 h43

private theorem inner_eq_zero_YZ_of_zero_two {u : EuclideanSpace ℝ (Fin 5)}
    (hu0 : u 0 = 0) (hu2 : u 2 = 0) :
    inner ℝ u YVec = 0 ∧ inner ℝ u ZVec = 0 := by
  constructor
  · rw [inner_eq_sum_fin5, YVec_eq_vec5, hu0, hu2]; simp
  · rw [inner_eq_sum_fin5, ZVec_eq_vec5, hu0, hu2]; simp

/-! ### Punctured rows 0–5 -/

private theorem V29Entry_row0_orthonormal :
    Orthonormal ℝ (fun j : { j : Fin 6 // j ≠ 0 } ↦ V29Entry 0 j.1 j.2.symm) := by
  have hstd : Orthonormal ℝ (quintVec (stdBasis 0) (stdBasis 1) (stdBasis 2)
      (stdBasis 3) (stdBasis 4)) := by
    have heq : quintVec (stdBasis 0) (stdBasis 1) (stdBasis 2) (stdBasis 3) (stdBasis 4) =
        stdBasis := by
      funext k; fin_cases k <;> simp
    rw [heq]; exact stdBasis_orthonormal
  refine orthonormal_punctured_of_quint hstd fun j ↦ ?_
  rcases j with ⟨j, hj⟩
  fin_cases j <;> first | exact absurd rfl hj | simp [punctureIdx]

private theorem V29Entry_row1_orthonormal :
    Orthonormal ℝ (fun j : { j : Fin 6 // j ≠ 1 } ↦ V29Entry 1 j.1 j.2.symm) := by
  have hquint : Orthonormal ℝ (quintVec v10 v12 v13 YVec v15) := by
    rw [orthonormal_quint_iff]
    have h42_12 : inner ℝ v42 v12 = 0 := by rw [real_inner_comm]; exact inner_v12_v42
    have h45_12 : inner ℝ v45 v12 = 0 := by rw [real_inner_comm]; exact inner_v12_v45
    have h45_15 : inner ℝ v45 v15 = 0 := by rw [real_inner_comm]; exact inner_v15_v45
    refine ⟨⟨norm_v10, norm_v12, norm_v13, norm_YVec, norm_v15⟩,
      ⟨inner_v10_eq_zero h42_12 h45_12,
       by rw [real_inner_comm]; exact inner_v13_v10,
       by rw [real_inner_comm]; exact inner_YVec_v10,
       inner_v10_eq_zero inner_v42_v15 h45_15,
       by rw [real_inner_comm]; exact inner_v13_eq_zero h42_12 h45_12,
       by rw [real_inner_comm]; exact inner_YVec_v12,
       inner_v12_v15,
       by rw [real_inner_comm]; exact inner_YVec_v13,
       inner_v13_eq_zero inner_v42_v15 h45_15,
       inner_YVec_v15⟩⟩
  refine orthonormal_punctured_of_quint hquint fun j ↦ ?_
  rcases j with ⟨j, hj⟩
  fin_cases j <;> first | exact absurd rfl hj | simp [punctureIdx]

private theorem V29Entry_row2_orthonormal :
    Orthonormal ℝ (fun j : { j : Fin 6 // j ≠ 2 } ↦ V29Entry 2 j.1 j.2.symm) := by
  have hrest : Orthonormal ℝ (tripleVec (stdBasis 0) PVec RVec) := by
    rw [orthonormal_triple_iff]
    exact ⟨norm_stdBasis 0, norm_PVec, norm_RVec,
      by rw [real_inner_comm]; exact inner_PVec_stdBasis_zero,
      by rw [real_inner_comm]; exact inner_RVec_stdBasis_zero,
      inner_PVec_RVec⟩
  have hquint : Orthonormal ℝ (quintVec v20 v21 (stdBasis 0) PVec RVec) :=
    orthonormal_quint_replace_pair v20_v21_orthonormal hrest
      (fun _ hQ hS ↦ inner_v20_eq_zero hQ hS)
      (fun _ hQ hS ↦ inner_v21_eq_zero hQ hS)
      inner_QVec_stdBasis_zero inner_SVec_stdBasis_zero
      (by rw [real_inner_comm]; exact inner_PVec_QVec)
      (by rw [real_inner_comm]; exact inner_PVec_SVec)
      inner_QVec_RVec (by rw [real_inner_comm]; exact inner_RVec_SVec)
  refine orthonormal_punctured_of_quint hquint fun j ↦ ?_
  rcases j with ⟨j, hj⟩
  fin_cases j <;> first | exact absurd rfl hj | simp [punctureIdx]

private theorem V29Entry_row3_orthonormal :
    Orthonormal ℝ (fun j : { j : Fin 6 // j ≠ 3 } ↦ V29Entry 3 j.1 j.2.symm) := by
  have hrest : Orthonormal ℝ (tripleVec UVec QVec HVec) := by
    rw [orthonormal_triple_iff]
    exact ⟨norm_UVec, norm_QVec, norm_HVec,
      by rw [real_inner_comm]; exact inner_QVec_UVec,
      inner_UVec_HVec, inner_QVec_HVec⟩
  have hquint : Orthonormal ℝ (quintVec v30 v31 UVec QVec HVec) :=
    orthonormal_quint_replace_pair v30_v31_orthonormal hrest
      (fun _ hP hR ↦ inner_v30_eq_zero hP hR)
      (fun _ hP hR ↦ inner_v31_eq_zero hP hR)
      inner_PVec_UVec inner_RVec_UVec
      inner_PVec_QVec (by rw [real_inner_comm]; exact inner_QVec_RVec)
      inner_PVec_HVec inner_RVec_HVec
  refine orthonormal_punctured_of_quint hquint fun j ↦ ?_
  rcases j with ⟨j, hj⟩
  fin_cases j <;> first | exact absurd rfl hj | simp [punctureIdx]

private theorem V29Entry_row4_orthonormal :
    Orthonormal ℝ (fun j : { j : Fin 6 // j ≠ 4 } ↦ V29Entry 4 j.1 j.2.symm) := by
  have h15_42 : inner ℝ v15 v42 = 0 := by rw [real_inner_comm]; exact inner_v42_v15
  have hrest : Orthonormal ℝ (tripleVec v42 v43 v45) := by
    rw [orthonormal_triple_iff]
    exact ⟨norm_v42, norm_v43, norm_v45,
      by rw [real_inner_comm]; exact inner_v43_eq_zero inner_v12_v42 h15_42,
      inner_v42_v45,
      inner_v43_eq_zero inner_v12_v45 inner_v15_v45⟩
  have hquint : Orthonormal ℝ (quintVec v40 v41 v42 v43 v45) :=
    orthonormal_quint_replace_pair v40_v41_orthonormal hrest
      (fun _ hY hT ↦ inner_v40_eq_zero hY hT)
      (fun _ hY hT ↦ inner_v41_eq_zero hY hT)
      inner_YVec_v42 (inner_TVec_eq_zero inner_v12_v42 h15_42)
      inner_YVec_v43 (by rw [real_inner_comm]; exact inner_v43_TVec)
      inner_YVec_v45 (inner_TVec_eq_zero inner_v12_v45 inner_v15_v45)
  refine orthonormal_punctured_of_quint hquint fun j ↦ ?_
  rcases j with ⟨j, hj⟩
  fin_cases j <;> first | exact absurd rfl hj | simp [punctureIdx]

private theorem V29Entry_row5_orthonormal :
    Orthonormal ℝ (fun j : { j : Fin 6 // j ≠ 5 } ↦ V29Entry 5 j.1 j.2.symm) := by
  have h53 := inner_eq_zero_YZ_of_zero_two v53_zero v53_two
  have h13 := inner_eq_zero_YZ_of_zero_two v13_zero v13_two
  have h43 := inner_eq_zero_YZ_of_zero_two v43_zero v43_two
  have hrest : Orthonormal ℝ (tripleVec YVec v53 ZVec) := by
    rw [orthonormal_triple_iff]
    exact ⟨norm_YVec, norm_v53, norm_ZVec,
      by rw [real_inner_comm]; exact h53.1,
      inner_YVec_ZVec, h53.2⟩
  have hquint : Orthonormal ℝ (quintVec v50 v51 YVec v53 ZVec) :=
    orthonormal_quint_replace_pair v50_v51_orthonormal hrest
      (fun _ h1 h4 ↦ inner_v50_eq_zero h1 h4)
      (fun _ h1 h4 ↦ inner_v51_eq_zero h1 h4)
      h13.1 h43.1 inner_v13_v53 inner_v43_v53 h13.2 h43.2
  refine orthonormal_punctured_of_quint hquint fun j ↦ ?_
  rcases j with ⟨j, hj⟩
  fin_cases j <;> first | exact absurd rfl hj | simp [punctureIdx]

/-- Every punctured row of `V29Entry` is an orthonormal basis of `EuclideanSpace ℝ (Fin 5)`. -/
theorem V29Entry_row_orthonormal :
    ∀ i : Fin 6, Orthonormal ℝ (fun j : { j : Fin 6 // j ≠ i } ↦ V29Entry i j.1 j.2.symm) := by
  intro i
  fin_cases i
  · exact V29Entry_row0_orthonormal
  · exact V29Entry_row1_orthonormal
  · exact V29Entry_row2_orthonormal
  · exact V29Entry_row3_orthonormal
  · exact V29Entry_row4_orthonormal
  · exact V29Entry_row5_orthonormal

/-! ### Punctured columns 2, 3, 4, 5 -/

private theorem V29Entry_col2_orthonormal :
    Orthonormal ℝ (fun i : { i : Fin 6 // i ≠ 2 } ↦ V29Entry i.1 2 i.2) := by
  have hquint : Orthonormal ℝ (quintVec (stdBasis 1) v12 UVec v42 YVec) := by
    rw [orthonormal_quint_iff]
    exact ⟨⟨norm_stdBasis 1, norm_v12, norm_UVec, norm_v42, norm_YVec⟩,
      ⟨inner_stdBasis_one_v12,
       by rw [real_inner_comm]; exact inner_UVec_stdBasis_one,
       inner_stdBasis_one_v42,
       by rw [real_inner_comm]; exact inner_YVec_stdBasis_one,
       by rw [real_inner_comm]; exact inner_UVec_v12,
       inner_v12_v42,
       by rw [real_inner_comm]; exact inner_YVec_v12,
       inner_UVec_v42,
       by rw [real_inner_comm]; exact inner_YVec_UVec,
       by rw [real_inner_comm]; exact inner_YVec_v42⟩⟩
  refine orthonormal_punctured_of_quint hquint fun i ↦ ?_
  rcases i with ⟨i, hi⟩
  fin_cases i <;> first | exact absurd rfl hi | simp [punctureIdx]

private theorem V29Entry_col3_orthonormal :
    Orthonormal ℝ (fun i : { i : Fin 6 // i ≠ 3 } ↦ V29Entry i.1 3 i.2) := by
  have hquint : Orthonormal ℝ (quintVec (stdBasis 2) v13 (stdBasis 0) v43 v53) := by
    rw [orthonormal_quint_iff]
    exact ⟨⟨norm_stdBasis 2, norm_v13, norm_stdBasis 0, norm_v43, norm_v53⟩,
      ⟨by rw [inner_stdBasis_left, v13_two],
       stdBasis_orthonormal.inner_eq_zero (by decide),
       by rw [inner_stdBasis_left, v43_two],
       by rw [inner_stdBasis_left, v53_two],
       by rw [inner_stdBasis_right, v13_zero],
       inner_v13_v43, inner_v13_v53,
       by rw [inner_stdBasis_left, v43_zero],
       by rw [inner_stdBasis_left, v53_zero],
       inner_v43_v53⟩⟩
  refine orthonormal_punctured_of_quint hquint fun i ↦ ?_
  rcases i with ⟨i, hi⟩
  fin_cases i <;> first | exact absurd rfl hi | simp [punctureIdx]

private theorem V29Entry_col4_orthonormal :
    Orthonormal ℝ (fun i : { i : Fin 6 // i ≠ 4 } ↦ V29Entry i.1 4 i.2) := by
  refine orthonormal_punctured_of_quint e3_YPQZ_orthonormal fun i ↦ ?_
  rcases i with ⟨i, hi⟩
  fin_cases i <;> first | exact absurd rfl hi | simp [punctureIdx]

private theorem V29Entry_col5_orthonormal :
    Orthonormal ℝ (fun i : { i : Fin 6 // i ≠ 5 } ↦ V29Entry i.1 5 i.2) := by
  have hquint : Orthonormal ℝ (quintVec (stdBasis 4) v15 RVec HVec v45) := by
    rw [orthonormal_quint_iff]
    exact ⟨⟨norm_stdBasis 4, norm_v15, norm_RVec, norm_HVec, norm_v45⟩,
      ⟨inner_stdBasis_four_v15,
       by rw [real_inner_comm]; exact inner_RVec_stdBasis_four,
       by rw [real_inner_comm]; exact inner_HVec_stdBasis_four,
       inner_stdBasis_four_v45,
       by rw [real_inner_comm]; exact inner_RVec_v15,
       by rw [real_inner_comm]; exact inner_HVec_v15,
       inner_v15_v45,
       inner_RVec_HVec, inner_RVec_v45, inner_HVec_v45⟩⟩
  refine orthonormal_punctured_of_quint hquint fun i ↦ ?_
  rcases i with ⟨i, hi⟩
  fin_cases i <;> first | exact absurd rfl hi | simp [punctureIdx]

/-! ### Punctured column 0 and inner-product identities -/

/-- Exact inner product `⟨v₂₀, Y⟩ = -β φ q / ρ₂₀`. -/
theorem inner_v20_YVec : inner ℝ v20 YVec = -(betaParam * phiParam * qVal) / rho20 := by
  have hSY : inner ℝ SVec YVec = betaParam * phiParam := by
    rw [SVec_eq_vec5, YVec_eq_vec5, inner_vec5]; ring
  rw [v20_eq, real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    inner_QVec_YVec, hSY]
  ring

/-- Exact inner product `⟨v₂₀, T⟩ = -α N q / (r₄₃ ρ₂₀)`. -/
theorem inner_v20_TVec : inner ℝ v20 TVec = -(alphaParam * NConst * qVal) / (r43 * rho20) := by
  have hr13 : r13 ≠ 0 := r13_ne_zero
  have hr43 : r43 ≠ 0 := r43_ne_zero
  have hrho20 : rho20 ≠ 0 := rho20_ne_zero
  rw [v20_eq, real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    QVec_eq_vec5, SVec_eq_vec5, TVec_eq_smul_vec5, vec5_smul, inner_vec5, inner_vec5,
    qVal_eq, sVal_eq, alphaParam_eq, gammaParam_eq, deltaParam_eq, epsParam_eq, phiParam_eq,
    NConst_eq]
  field_simp
  ring

/-- Exact inner product `⟨v₃₀, Y⟩ = -β ε p / ρ₃₀`. -/
theorem inner_v30_YVec : inner ℝ v30 YVec = -(betaParam * epsParam * pVal) / rho30 := by
  have hRY : inner ℝ RVec YVec = betaParam * epsParam := by
    rw [RVec_eq_vec5, YVec_eq_vec5, inner_vec5]; ring
  rw [v30_eq, real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    inner_PVec_YVec, hRY]
  ring

/-- Exact inner product `⟨v₃₀, T⟩ = -κ N p / (r₄₃ ρ₃₀)`. -/
theorem inner_v30_TVec : inner ℝ v30 TVec = -(kappaParam * NConst * pVal) / (r43 * rho30) := by
  have hr13 : r13 ≠ 0 := r13_ne_zero
  have hr43 : r43 ≠ 0 := r43_ne_zero
  have hrho30 : rho30 ≠ 0 := rho30_ne_zero
  rw [v30_eq, real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    PVec_eq_vec5, RVec_eq_vec5, TVec_eq_smul_vec5, vec5_smul, inner_vec5, inner_vec5,
    pVal_eq, rVal_eq, gammaParam_eq, deltaParam_eq, epsParam_eq, phiParam_eq, kappaParam_eq,
    NConst_eq]
  field_simp
  ring

/-- Cancellation identity `α ⟨v₂₀, Y⟩ + τ ⟨v₂₀, T⟩ = 0`. -/
theorem alpha_inner_v20_YVec_add_tau_inner_v20_TVec :
    alphaParam * inner ℝ v20 YVec + tauVal * inner ℝ v20 TVec = 0 := by
  have hN : NConst ≠ 0 := NConst_ne_zero
  have hr43 : r43 ≠ 0 := r43_ne_zero
  have hrho20 : rho20 ≠ 0 := rho20_ne_zero
  rw [inner_v20_YVec, inner_v20_TVec, tauVal_eq]
  field_simp
  ring

/-- Cancellation identity `α ⟨v₃₀, Y⟩ + τ ⟨v₃₀, T⟩ = 0`. -/
theorem alpha_inner_v30_YVec_add_tau_inner_v30_TVec :
    alphaParam * inner ℝ v30 YVec + tauVal * inner ℝ v30 TVec = 0 := by
  have hN : NConst ≠ 0 := NConst_ne_zero
  have hr43 : r43 ≠ 0 := r43_ne_zero
  have hrho30 : rho30 ≠ 0 := rho30_ne_zero
  have hphi : phiParam ≠ 0 := by rw [phiParam_eq]; norm_num
  have hpk : phiParam * kappaParam = alphaParam * epsParam := by
    rw [kappaParam_def]; field_simp
  rw [inner_v30_YVec, inner_v30_TVec, tauVal_eq]
  field_simp
  rw [← hpk]
  ring

/-- Orthogonality `⟨v₂₀, v₄₀⟩ = 0`. -/
theorem inner_v20_v40 : inner ℝ v20 v40 = 0 := by
  rw [v40_def, real_inner_smul_right, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, alpha_inner_v20_YVec_add_tau_inner_v20_TVec, mul_zero]

/-- Orthogonality `⟨v₃₀, v₄₀⟩ = 0`. -/
theorem inner_v30_v40 : inner ℝ v30 v40 = 0 := by
  rw [v40_def, real_inner_smul_right, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, alpha_inner_v30_YVec_add_tau_inner_v30_TVec, mul_zero]

/-- Orthogonality `⟨v₂₀, v₃₀⟩ = 0` since `span {Q, S} ⊥ span {P, R}`. -/
theorem inner_v20_v30 : inner ℝ v20 v30 = 0 := by
  refine inner_v20_eq_zero ?_ ?_
  · rw [real_inner_comm]
    exact inner_v30_eq_zero inner_PVec_QVec (by rw [real_inner_comm]; exact inner_QVec_RVec)
  · rw [real_inner_comm]
    exact inner_v30_eq_zero inner_PVec_SVec inner_RVec_SVec

/-- Orthogonality `⟨v₁₀, v₄₀⟩ = 0` since `v₁₀ ⊥ span {Y, T}`. -/
theorem inner_v10_v40 : inner ℝ v10 v40 = 0 := by
  have h10T : inner ℝ TVec v10 = 0 := by
    have h42_12 : inner ℝ v42 v12 = 0 := by rw [real_inner_comm]; exact inner_v12_v42
    have h45_12 : inner ℝ v45 v12 = 0 := by rw [real_inner_comm]; exact inner_v12_v45
    have h45_15 : inner ℝ v45 v15 = 0 := by rw [real_inner_comm]; exact inner_v15_v45
    exact inner_TVec_eq_zero
      (by rw [real_inner_comm]; exact inner_v10_eq_zero h42_12 h45_12)
      (by rw [real_inner_comm]; exact inner_v10_eq_zero inner_v42_v15 h45_15)
  rw [real_inner_comm]
  exact inner_v40_eq_zero inner_YVec_v10 h10T

/-- Orthogonality `⟨v₁₀, v₅₀⟩ = 0` since `v₁₀ ⊥ span {v₁₃, v₄₃}`. -/
theorem inner_v10_v50 : inner ℝ v10 v50 = 0 := by
  have h43_10 : inner ℝ v43 v10 = 0 := by
    have h42_12 : inner ℝ v42 v12 = 0 := by rw [real_inner_comm]; exact inner_v12_v42
    have h45_12 : inner ℝ v45 v12 = 0 := by rw [real_inner_comm]; exact inner_v12_v45
    have h45_15 : inner ℝ v45 v15 = 0 := by rw [real_inner_comm]; exact inner_v15_v45
    exact inner_v43_eq_zero
      (by rw [real_inner_comm]; exact inner_v10_eq_zero h42_12 h45_12)
      (by rw [real_inner_comm]; exact inner_v10_eq_zero inner_v42_v15 h45_15)
  rw [real_inner_comm]
  exact inner_v50_eq_zero inner_v13_v10 h43_10

/-- Orthogonality `⟨v₄₀, v₅₀⟩ = 0` since `span {Y, T} ⊥ span {v₁₃, v₄₃}`. -/
theorem inner_v40_v50 : inner ℝ v40 v50 = 0 := by
  have hT13 : inner ℝ TVec v13 = 0 := by
    have h42_12 : inner ℝ v42 v12 = 0 := by rw [real_inner_comm]; exact inner_v12_v42
    have h45_12 : inner ℝ v45 v12 = 0 := by rw [real_inner_comm]; exact inner_v12_v45
    have h45_15 : inner ℝ v45 v15 = 0 := by rw [real_inner_comm]; exact inner_v15_v45
    exact inner_TVec_eq_zero
      (by rw [real_inner_comm]; exact inner_v13_eq_zero h42_12 h45_12)
      (by rw [real_inner_comm]; exact inner_v13_eq_zero inner_v42_v15 h45_15)
  refine inner_v40_eq_zero ?_ ?_
  · rw [real_inner_comm]
    exact inner_v50_eq_zero (by rw [real_inner_comm]; exact inner_YVec_v13)
      (by rw [real_inner_comm]; exact inner_YVec_v43)
  · rw [real_inner_comm]
    exact inner_v50_eq_zero (by rw [real_inner_comm]; exact hT13) inner_v43_TVec

private theorem V29Entry_col0_orthonormal :
    Orthonormal ℝ (fun i : { i : Fin 6 // i ≠ 0 } ↦ V29Entry i.1 0 i.2) := by
  have hquint : Orthonormal ℝ (quintVec v10 v20 v30 v40 v50) := by
    rw [orthonormal_quint_iff]
    exact ⟨⟨norm_v10, norm_v20, norm_v30, norm_v40, norm_v50⟩,
      ⟨inner_v10_v20, inner_v10_v30, inner_v10_v40, inner_v10_v50,
       inner_v20_v30, inner_v20_v40, inner_v20_v50,
       inner_v30_v40, inner_v30_v50, inner_v40_v50⟩⟩
  refine orthonormal_punctured_of_quint hquint fun i ↦ ?_
  rcases i with ⟨i, hi⟩
  fin_cases i <;> first | exact absurd rfl hi | simp [punctureIdx]

/-! ### Punctured column 1 and full column verification -/

/-- Every off-diagonal entry of `V29Entry` has unit norm. -/
theorem V29Entry_norm_eq_one : ∀ i j (hij : i ≠ j), ‖V29Entry i j hij‖ = 1 :=
  fun i j hij ↦ (V29Entry_row_orthonormal i).norm_eq_one ⟨j, hij.symm⟩

private theorem V29Entry_col1_orthonormal :
    Orthonormal ℝ (fun i : { i : Fin 6 // i ≠ 1 } ↦ V29Entry i.1 1 i.2) := by
  refine punctured_missing_column_real V29Entry V29Entry_norm_eq_one V29Entry_row_orthonormal 1 ?_
  intro j hj
  fin_cases j
  · exact V29Entry_col0_orthonormal
  · exact absurd rfl hj
  · exact V29Entry_col2_orthonormal
  · exact V29Entry_col3_orthonormal
  · exact V29Entry_col4_orthonormal
  · exact V29Entry_col5_orthonormal

/-- Every punctured column of `V29Entry` is an orthonormal basis of `EuclideanSpace ℝ (Fin 5)`. -/
theorem V29Entry_col_orthonormal :
    ∀ j : Fin 6, Orthonormal ℝ (fun i : { i : Fin 6 // i ≠ j } ↦ V29Entry i.1 j i.2) := by
  intro j
  fin_cases j
  · exact V29Entry_col0_orthonormal
  · exact V29Entry_col1_orthonormal
  · exact V29Entry_col2_orthonormal
  · exact V29Entry_col3_orthonormal
  · exact V29Entry_col4_orthonormal
  · exact V29Entry_col5_orthonormal

/-! ### Packaging `V₂₉` and `Φ₂₉` -/

/-- The order-six real punctured orthonormal array `V₂₉` in `ℝ⁵`. -/
@[nolint defsWithUnderscore]
noncomputable def V29 : PuncturedOrthonormalArray ℝ 6 :=
  ⟨V29Entry, V29Entry_row_orthonormal, V29Entry_col_orthonormal⟩

@[simp]
theorem V29_entries (i j : Fin 6) (hij : i ≠ j) :
    V29.entries i j hij = V29Entry i j hij := by
  rfl

/-- The real order-six quantum Latin square `Φ₂₉` obtained by diagonal extension of `V₂₉`. -/
@[nolint defsWithUnderscore]
noncomputable def Phi29 : QuantumLatinSquare 6 :=
  diagonalExtension (by omega) V29.toComplex

/-- Definitional unfolding of `Phi29` as the diagonal extension of `V29.toComplex`. -/
theorem Phi29_def : Phi29 = diagonalExtension (by omega) V29.toComplex := by
  rfl

/-- `Phi29` is a real quantum Latin square. -/
theorem Phi29_isReal : Phi29.IsReal :=
  diagonalExtension_isReal (by omega) V29

/-- The cardinality of `Phi29` equals `1 + V29.toComplex.offDiagRayCard`. -/
theorem Phi29_card_eq_one_add : Phi29.card = 1 + V29.toComplex.offDiagRayCard :=
  diagonalExtension_card (by omega) V29.toComplex

end Papers.arxiv_2608_12607
