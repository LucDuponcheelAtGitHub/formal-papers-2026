module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Chung and Mike Krebs, "Dimensions
   of Mycielskians of cycles", arXiv:2605.27778v1 (2026-05-26), https://arxiv.org/abs/2605.27778v1.
   Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2605_27778.Mycielskian
public import Papers.arxiv_2605_27778.VecNeg

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Main Theorem: Unit-Distance Dimension of Mycielskians of Cycles

Formalizes Section 2 (`main.tex`, lines 366–380) and Theorem 1.1 (`\label{thm:main}`, lines
170–177) of `arXiv:2605.27778`, together with the Section 3 recast via `VecNeg(M(C_n))` (line
405):

- **Equations `(1)`–`(10)`**: for any planar unit-distance embedding `U` of `M(C_n)` (`n ≥ 3`),
  proves the ten rhombus vector identities `SimpleGraph.mycielskian_cycleGraph_eq_one` through
  `SimpleGraph.mycielskian_cycleGraph_eq_ten` by applying
  `SimpleGraph.sub_eq_sub_of_unit_four_cycle` to the $4$-cycles $A_{i+1} A'_i F A'_{i+2}$ and
  $A_i A_{i+1} A_{i+2} A'_{i+1}$.
- **Planar lower bound**: proves `¬ (cycleGraph n).mycielskian.IsUnitDistRealizable ℝ²` and
  `3 ≤ (cycleGraph n).mycielskian.unitDim` for every `n ≥ 3` with `n ≠ 10`.
- **Main Theorem (`thm:main`)**: for every integer `n ≥ 3`,
  `(cycleGraph n).mycielskian.unitDim = if n = 10 then 2 else 3`
  (`SimpleGraph.unitDim_mycielskian_cycleGraph`).
- **`VecNeg` recast**: proves that for every `n ≥ 3` with `n ≠ 10`, `M(C_n)` satisfies the
  disjunction of Theorem 3.1 (`SimpleGraph.vecNegGraph_witness_mycielskian_cycleGraph`), yielding a
  walk-theoretic witness for `3 ≤ (cycleGraph n).mycielskian.unitDim`.
- **Concrete witnesses**: verifies `dim(M(C_3)) = 3`, `dim(M(C_4)) = 3`, `dim(M(C_5)) = 3`, and
  `dim(M(C_7)) = 3` (complementing `dim(M(C_{10})) = 2` from Example 1.6).

## Main declarations

- `SimpleGraph.mycielskian_cycleGraph_eq_one` ..
  `SimpleGraph.mycielskian_cycleGraph_eq_ten`
- `SimpleGraph.not_isUnitDistRealizable_mycielskian_cycleGraph_plane`,
  `SimpleGraph.three_le_unitDim_mycielskian_cycleGraph`
- `SimpleGraph.unitDim_mycielskian_cycleGraph`
- `SimpleGraph.vecNegGraph_witness_mycielskian_cycleGraph`
- Concrete witnesses: `SimpleGraph.unitDim_mycielskian_cycleGraph_three`,
  `SimpleGraph.unitDim_mycielskian_cycleGraph_four`,
  `SimpleGraph.unitDim_mycielskian_cycleGraph_five`,
  `SimpleGraph.unitDim_mycielskian_cycleGraph_seven`

## Source correspondence

- `main.tex`:
  - Equations `(1)`–`(10)` (`\label{eq:1}`..`\label{eq:10}`, lines 369–377):
    `SimpleGraph.mycielskian_cycleGraph_eq_one` ..
    `SimpleGraph.mycielskian_cycleGraph_eq_ten`.
  - Theorem 1.1 (`\label{thm:main}`, lines 170–177, and Section 2 proof, lines 366–380):
    `Papers.arxiv_2605_27778.unitDim_mycielskian_cycleGraph`.
  - Section 3 recast remark (line 405):
    `Papers.arxiv_2605_27778.vecNegGraph_witness_mycielskian_cycleGraph`.
-/

@[expose] public section

namespace Papers.arxiv_2605_27778

open SimpleGraph

section SectionTwoEquations

private lemma cycleGraph_adj_succ {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    (cycleGraph n).Adj i (i + 1) := by
  have h1val : (1 : Fin n).val = 1 := by
    rw [Fin.val_one' n, Nat.mod_eq_of_lt (by omega)]
  rw [cycleGraph_adj']
  right
  rw [add_sub_cancel_left, h1val]

private lemma fin_one_ne_zero {n : ℕ} [NeZero n] (hn : 3 ≤ n) : (1 : Fin n) ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  rw [Fin.val_one' n, Nat.mod_eq_of_lt (by omega), Fin.val_zero] at hv
  omega

private lemma fin_two_ne_zero {n : ℕ} [NeZero n] (hn : 3 ≤ n) : (2 : Fin n) ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  have h2 : ((2 : Fin n) : ℕ) = 2 := by
    change 2 % n = 2
    exact Nat.mod_eq_of_lt (by omega)
  rw [h2, Fin.val_zero] at hv
  omega

private lemma fin_add_one_ne {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) : i ≠ i + 1 := by
  intro h
  apply fin_one_ne_zero hn
  exact add_left_cancel (show i + 1 = i + 0 by rw [add_zero]; exact h.symm)

private lemma fin_add_two_ne {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) : i ≠ i + 2 := by
  intro h
  apply fin_two_ne_zero hn
  exact add_left_cancel (show i + 2 = i + 0 by rw [add_zero]; exact h.symm)

private lemma fin_add_one_one {n : ℕ} [NeZero n] (i : Fin n) : (i + 1) + 1 = i + 2 := by
  rw [add_assoc]
  congr 1
  ext
  change (1 % n + 1 % n) % n = 2 % n
  rw [← Nat.add_mod]

private lemma fin_add_one_two {n : ℕ} [NeZero n] (i : Fin n) : (i + 1) + 2 = i + 3 := by
  rw [add_assoc]
  congr 1
  ext
  change (1 % n + 2 % n) % n = 3 % n
  rw [← Nat.add_mod]

private lemma fin_add_two_one {n : ℕ} [NeZero n] (i : Fin n) : (i + 2) + 1 = i + 3 := by
  rw [add_assoc]
  congr 1
  ext
  change (2 % n + 1 % n) % n = 3 % n
  rw [← Nat.add_mod]

private lemma fin_add_two_two {n : ℕ} [NeZero n] (i : Fin n) : (i + 2) + 2 = i + 4 := by
  rw [add_assoc]
  congr 1
  ext
  change (2 % n + 2 % n) % n = 4 % n
  rw [← Nat.add_mod]

private lemma fin_add_two_three {n : ℕ} [NeZero n] (i : Fin n) : (i + 2) + 3 = i + 5 := by
  rw [add_assoc]
  congr 1
  ext
  change (2 % n + 3 % n) % n = 5 % n
  rw [← Nat.add_mod]

private lemma fin_add_two_four {n : ℕ} [NeZero n] (i : Fin n) : (i + 2) + 4 = i + 6 := by
  rw [add_assoc]
  congr 1
  ext
  change (2 % n + 4 % n) % n = 6 % n
  rw [← Nat.add_mod]

private lemma fin_add_five_one {n : ℕ} [NeZero n] (i : Fin n) : (i + 5) + 1 = i + 6 := by
  rw [add_assoc]
  congr 1
  ext
  change (5 % n + 1 % n) % n = 6 % n
  rw [← Nat.add_mod]

private lemma fin_add_five_five {n : ℕ} [NeZero n] (i : Fin n) : (i + 5) + 5 = i + 10 := by
  rw [add_assoc]
  congr 1
  ext
  change (5 % n + 5 % n) % n = 10 % n
  rw [← Nat.add_mod]

private lemma fin_add_five_six {n : ℕ} [NeZero n] (i : Fin n) : (i + 5) + 6 = i + 11 := by
  rw [add_assoc]
  congr 1
  ext
  change (5 % n + 6 % n) % n = 11 % n
  rw [← Nat.add_mod]

private lemma fin_add_nine_one {n : ℕ} [NeZero n] (i : Fin n) : (i + 9) + 1 = i + 10 := by
  rw [add_assoc]
  congr 1
  ext
  change (9 % n + 1 % n) % n = 10 % n
  rw [← Nat.add_mod]

private lemma fin_add_nine_two {n : ℕ} [NeZero n] (i : Fin n) : (i + 9) + 2 = i + 11 := by
  rw [add_assoc]
  congr 1
  ext
  change (9 % n + 2 % n) % n = 11 % n
  rw [← Nat.add_mod]

private lemma fin_sub_one_add_two {n : ℕ} [NeZero n] (i : Fin n) : (i - 1) + 2 = i + 1 := by
  have h2 : (2 : Fin n) = 1 + 1 := Fin.ext (by
    change 2 % n = (1 % n + 1 % n) % n
    rw [← Nat.add_mod])
  rw [h2, ← add_assoc, sub_add_cancel]

private lemma rank_fin_two : Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by
  rw [← Module.finrank_eq_rank ℝ (EuclideanSpace ℝ (Fin 2)), finrank_euclideanSpace_fin]
  rfl

/-- Opposite-edge rhombus identity on the `4`-cycle `A_{i+1} A'_i F A'_{i+2}` for any planar
unit-distance embedding `U` of `M(C_n)` (`n ≥ 3`):
`\overrightarrow{FA'_i} = \overrightarrow{A'_{i+2}A_{i+1}}`. -/
theorem mycielskian_cycleGraph_eq_one {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (U : (mycielskian (cycleGraph n)).UnitDistEmbedding (EuclideanSpace ℝ (Fin 2))) (i : Fin n) :
    U.p (some (i, 0)) - U.p none = U.p (some (i + 1, 1)) - U.p (some (i + 2, 0)) := by
  have hF_Ai : (mycielskian (cycleGraph n)).Adj none (some (i, 0)) := by simp
  have hAi_Aip1 : (mycielskian (cycleGraph n)).Adj (some (i, 0)) (some (i + 1, 1)) :=
    (mycielskian_adj_some_some _ _ _ _).mpr ⟨Or.inr rfl, cycleGraph_adj_succ hn i⟩
  have hAip1_Aip2 : (mycielskian (cycleGraph n)).Adj (some (i + 1, 1)) (some (i + 2, 0)) := by
    refine (mycielskian_adj_some_some _ _ _ _).mpr ⟨Or.inl rfl, ?_⟩
    rw [← fin_add_one_one i]
    exact cycleGraph_adj_succ hn (i + 1)
  have hAip2_F : (mycielskian (cycleGraph n)).Adj (some (i + 2, 0)) none := by simp
  have hne1 : (none : Option (Fin n × Fin 2)) ≠ some (i + 1, 1) := by rintro ⟨⟩
  have hne2 : (some (i, 0) : Option (Fin n × Fin 2)) ≠ some (i + 2, 0) := by
    intro h
    injection h with h'
    exact fin_add_two_ne hn i (congrArg Prod.fst h')
  exact sub_eq_sub_of_unit_four_cycle rank_fin_two
    (U.p.injective.ne hne1) (U.p.injective.ne hne2)
    (U.unit_dist hF_Ai) (U.unit_dist hAi_Aip1)
    (U.unit_dist hAip1_Aip2) (U.unit_dist hAip2_F)

/-- Complementary opposite-edge rhombus identity on the `4`-cycle `A_{i+1} A'_i F A'_{i+2}` for
any planar unit-distance embedding `U` of `M(C_n)` (`n ≥ 3`):
`\overrightarrow{FA'_{i+2}} = \overrightarrow{A'_i A_{i+1}}`. -/
theorem mycielskian_cycleGraph_eq_two {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (U : (mycielskian (cycleGraph n)).UnitDistEmbedding (EuclideanSpace ℝ (Fin 2))) (i : Fin n) :
    U.p (some (i + 2, 0)) - U.p none = U.p (some (i + 1, 1)) - U.p (some (i, 0)) := by
  have h1 := mycielskian_cycleGraph_eq_one hn U i
  have hsub : (U.p (some (i + 2, 0)) - U.p none) - (U.p (some (i + 1, 1)) - U.p (some (i, 0))) =
      (U.p (some (i, 0)) - U.p none) - (U.p (some (i + 1, 1)) - U.p (some (i + 2, 0))) := by
    abel
  rw [h1, sub_self] at hsub
  exact sub_eq_zero.mp hsub

/-- Four-step shift identity for spoke vectors in any planar unit-distance embedding `U` of
`M(C_n)` (`n ≥ 3`): `\overrightarrow{A'_{i+4}A_{i+3}} = \overrightarrow{A'_i A_{i+1}}`. -/
theorem mycielskian_cycleGraph_eq_three {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (U : (mycielskian (cycleGraph n)).UnitDistEmbedding (EuclideanSpace ℝ (Fin 2))) (i : Fin n) :
    U.p (some (i + 3, 1)) - U.p (some (i + 4, 0)) = U.p (some (i + 1, 1)) - U.p (some (i, 0)) := by
  have h1 := mycielskian_cycleGraph_eq_one hn U (i + 2)
  have h2 := mycielskian_cycleGraph_eq_two hn U i
  rw [fin_add_two_one, fin_add_two_two] at h1
  exact h1.symm.trans h2

/-- Opposite-edge rhombus identity on the `4`-cycle `A_i A_{i+1} A_{i+2} A'_{i+1}` for any
planar unit-distance embedding `U` of `M(C_n)` (`n ≥ 3`):
`\overrightarrow{A_{i+1}A_i} = \overrightarrow{A_{i+2}A'_{i+1}}`. -/
theorem mycielskian_cycleGraph_eq_four {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (U : (mycielskian (cycleGraph n)).UnitDistEmbedding (EuclideanSpace ℝ (Fin 2))) (i : Fin n) :
    U.p (some (i, 1)) - U.p (some (i + 1, 1)) =
      U.p (some (i + 1, 0)) - U.p (some (i + 2, 1)) := by
  have h01 : (mycielskian (cycleGraph n)).Adj (some (i, 1)) (some (i + 1, 1)) :=
    (mycielskian_adj_some_some _ _ _ _).mpr ⟨Or.inl rfl, cycleGraph_adj_succ hn i⟩
  have h12 : (mycielskian (cycleGraph n)).Adj (some (i + 1, 1)) (some (i + 2, 1)) := by
    refine (mycielskian_adj_some_some _ _ _ _).mpr ⟨Or.inl rfl, ?_⟩
    rw [← fin_add_one_one i]
    exact cycleGraph_adj_succ hn (i + 1)
  have h21' : (mycielskian (cycleGraph n)).Adj (some (i + 2, 1)) (some (i + 1, 0)) := by
    refine (mycielskian_adj_some_some _ _ _ _).mpr ⟨Or.inl rfl, ?_⟩
    rw [← fin_add_one_one i]
    exact (cycleGraph_adj_succ hn (i + 1)).symm
  have h1'0 : (mycielskian (cycleGraph n)).Adj (some (i + 1, 0)) (some (i, 1)) :=
    (mycielskian_adj_some_some _ _ _ _).mpr ⟨Or.inr rfl, (cycleGraph_adj_succ hn i).symm⟩
  have hne1 : (some (i, 1) : Option (Fin n × Fin 2)) ≠ some (i + 2, 1) := by
    intro h; injection h with h'; exact fin_add_two_ne hn i (congrArg Prod.fst h')
  have hne2 : (some (i + 1, 1) : Option (Fin n × Fin 2)) ≠ some (i + 1, 0) := by
    intro h; injection h with h'; exact absurd (congrArg Prod.snd h') (by simp)
  have hrhom := sub_eq_sub_of_unit_four_cycle rank_fin_two
    (U.p.injective.ne hne1) (U.p.injective.ne hne2)
    (U.unit_dist h01) (U.unit_dist h12) (U.unit_dist h21') (U.unit_dist h1'0)
  have hneg := congrArg Neg.neg hrhom
  simpa [neg_sub] using hneg

/-- Complementary opposite-edge rhombus identity on the `4`-cycle `A_i A_{i+1} A_{i+2} A'_{i+1}`
for any planar unit-distance embedding `U` of `M(C_n)` (`n ≥ 3`):
`\overrightarrow{A_i A'_{i+1}} = \overrightarrow{A_{i+1}A_{i+2}}`. -/
theorem mycielskian_cycleGraph_eq_five {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (U : (mycielskian (cycleGraph n)).UnitDistEmbedding (EuclideanSpace ℝ (Fin 2))) (i : Fin n) :
    U.p (some (i + 1, 0)) - U.p (some (i, 1)) =
      U.p (some (i + 2, 1)) - U.p (some (i + 1, 1)) := by
  have h4 := mycielskian_cycleGraph_eq_four hn U i
  have hsub : (U.p (some (i + 1, 0)) - U.p (some (i, 1))) -
      (U.p (some (i + 2, 1)) - U.p (some (i + 1, 1))) =
      (U.p (some (i + 1, 1)) - U.p (some (i, 1))) -
        (U.p (some (i + 2, 1)) - U.p (some (i + 1, 0))) := by
    abel
  have h4' : U.p (some (i + 1, 1)) - U.p (some (i, 1)) =
      U.p (some (i + 2, 1)) - U.p (some (i + 1, 0)) := by
    have hneg := congrArg Neg.neg h4
    simpa [neg_sub] using hneg
  rw [h4', sub_self] at hsub
  exact sub_eq_zero.mp hsub

/-- Two-step cross-spoke vector identity in any planar unit-distance embedding `U` of `M(C_n)`
(`n ≥ 3`): `\overrightarrow{A'_{i+2}A_{i+3}} = \overrightarrow{A_i A'_{i+1}}`. -/
theorem mycielskian_cycleGraph_eq_six {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (U : (mycielskian (cycleGraph n)).UnitDistEmbedding (EuclideanSpace ℝ (Fin 2))) (i : Fin n) :
    U.p (some (i + 3, 1)) - U.p (some (i + 2, 0)) =
      U.p (some (i + 1, 0)) - U.p (some (i, 1)) := by
  have h4 := mycielskian_cycleGraph_eq_four hn U (i + 1)
  have h5 := mycielskian_cycleGraph_eq_five hn U i
  rw [fin_add_one_one, fin_add_one_two] at h4
  have h4' : U.p (some (i + 3, 1)) - U.p (some (i + 2, 0)) =
      U.p (some (i + 2, 1)) - U.p (some (i + 1, 1)) := by
    have hneg := congrArg Neg.neg h4
    simpa [neg_sub] using hneg.symm
  exact h4'.trans h5.symm

/-- Five-step sign-reversal identity for spoke vectors in any planar unit-distance embedding `U` of
`M(C_n)` (`n ≥ 3`): `\overrightarrow{A'_{i+6}A_{i+5}} = -\overrightarrow{A'_{i+1}A_i}`. -/
theorem mycielskian_cycleGraph_eq_seven {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (U : (mycielskian (cycleGraph n)).UnitDistEmbedding (EuclideanSpace ℝ (Fin 2))) (i : Fin n) :
    U.p (some (i + 5, 1)) - U.p (some (i + 6, 0)) =
      -(U.p (some (i, 1)) - U.p (some (i + 1, 0))) := by
  have h3 := mycielskian_cycleGraph_eq_three hn U (i + 2)
  have h6 := mycielskian_cycleGraph_eq_six hn U i
  rw [fin_add_two_three, fin_add_two_four, fin_add_two_one] at h3
  rw [h3, h6, neg_sub]

/-- Ten-step periodicity identity for spoke vectors in any planar unit-distance embedding `U` of
`M(C_n)` (`n ≥ 3`): `\overrightarrow{A'_{i+11}A_{i+10}} = \overrightarrow{A'_{i+1}A_i}`. -/
theorem mycielskian_cycleGraph_eq_eight {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (U : (mycielskian (cycleGraph n)).UnitDistEmbedding (EuclideanSpace ℝ (Fin 2))) (i : Fin n) :
    U.p (some (i + 10, 1)) - U.p (some (i + 11, 0)) =
      U.p (some (i, 1)) - U.p (some (i + 1, 0)) := by
  have h7a := mycielskian_cycleGraph_eq_seven hn U (i + 5)
  have h7b := mycielskian_cycleGraph_eq_seven hn U i
  rw [fin_add_five_five, fin_add_five_six, fin_add_five_one] at h7a
  rw [h7a, h7b, neg_neg]

/-- Apex-spoke transfer identity in any planar unit-distance embedding `U` of `M(C_n)` (`n ≥ 3`):
`\overrightarrow{FA'_{i+9}} = \overrightarrow{A'_{i+1}A_i}`. -/
theorem mycielskian_cycleGraph_eq_nine {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (U : (mycielskian (cycleGraph n)).UnitDistEmbedding (EuclideanSpace ℝ (Fin 2))) (i : Fin n) :
    U.p (some (i + 9, 0)) - U.p none =
      U.p (some (i, 1)) - U.p (some (i + 1, 0)) := by
  have h1 := mycielskian_cycleGraph_eq_one hn U (i + 9)
  have h8 := mycielskian_cycleGraph_eq_eight hn U i
  rw [fin_add_nine_one, fin_add_nine_two] at h1
  exact h1.trans h8

/-- Ten-step periodicity identity for inner-ring vectors from `F` in any planar unit-distance
embedding `U` of `M(C_n)` (`n ≥ 3`): `\overrightarrow{FA'_{i+9}} = \overrightarrow{FA'_{i-1}}`. -/
theorem mycielskian_cycleGraph_eq_ten {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (U : (mycielskian (cycleGraph n)).UnitDistEmbedding (EuclideanSpace ℝ (Fin 2))) (i : Fin n) :
    U.p (some (i + 9, 0)) - U.p none = U.p (some (i - 1, 0)) - U.p none := by
  have h9 := mycielskian_cycleGraph_eq_nine hn U i
  have h1 := mycielskian_cycleGraph_eq_one hn U (i - 1)
  rw [sub_add_cancel, fin_sub_one_add_two] at h1
  exact h9.trans h1.symm

end SectionTwoEquations

/-! ### Theorem 1.1: Exact unit-distance dimension of `M(C_n)` -/

section MainTheorem

/-- For every integer `n ≥ 3` with `n ≠ 10`, `M(C_n)` is not unit-distance realizable in `ℝ²`. -/
theorem not_isUnitDistRealizable_mycielskian_cycleGraph_plane {n : ℕ} (hn : 3 ≤ n)
    (hne : n ≠ 10) :
    ¬ (mycielskian (cycleGraph n)).IsUnitDistRealizable (EuclideanSpace ℝ (Fin 2)) := by
  have : NeZero n := ⟨by omega⟩
  rintro ⟨U⟩
  have h10 := mycielskian_cycleGraph_eq_ten hn U 1
  have h19 : (1 : Fin n) + 9 = 10 := Fin.ext (by
    change (1 % n + 9 % n) % n = 10 % n
    rw [← Nat.add_mod])
  rw [h19, sub_self] at h10
  have hpt : U.p (some ((10 : Fin n), 0)) = U.p (some ((0 : Fin n), 0)) :=
    sub_left_inj.mp h10
  have h10_zero : (10 : Fin n) = 0 := by
    have hinj := U.p.injective hpt
    injection hinj with h'
    exact congrArg Prod.fst h'
  have hdvd : n ∣ 10 := by
    have hval := congrArg Fin.val h10_zero
    change 10 % n = 0 at hval
    exact Nat.dvd_of_mod_eq_zero hval
  have hn_le : n ≤ 10 := Nat.le_of_dvd (by decide) hdvd
  have h5_aux : ∀ m : Fin 11, 3 ≤ m.val → m.val ≠ 10 → m.val ∣ 10 → m.val = 5 := by decide
  have hn5 : n = 5 := h5_aux ⟨n, by omega⟩ hn hne hdvd
  subst hn5
  have h7 := mycielskian_cycleGraph_eq_seven (n := 5) (by decide) U 0
  have h05 : (0 : Fin 5) + 5 = 0 := Fin.ext (by change (0 + 5 % 5) % 5 = 0; decide)
  have h06 : (0 : Fin 5) + 6 = (0 : Fin 5) + 1 := Fin.ext (by
    change (0 + 6 % 5) % 5 = (0 + 1 % 5) % 5; decide)
  rw [h05, h06] at h7
  have h0 : (2 : ℝ) • (U.p (some ((0 : Fin 5), 1)) - U.p (some ((0 : Fin 5) + 1, 0))) = 0 := by
    calc
      (2 : ℝ) • (U.p (some (0, 1)) - U.p (some (0 + 1, 0)))
        = (U.p (some (0, 1)) - U.p (some (0 + 1, 0))) +
            (U.p (some (0, 1)) - U.p (some (0 + 1, 0))) := two_smul ℝ _
      _ = (U.p (some (0, 1)) - U.p (some (0 + 1, 0))) -
            -(U.p (some (0, 1)) - U.p (some (0 + 1, 0))) := by abel
      _ = 0 := by rw [← h7, sub_self]
  have hzero : U.p (some ((0 : Fin 5), 1)) = U.p (some ((0 : Fin 5) + 1, 0)) :=
    sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left (by norm_num))
  have hinj := U.p.injective hzero
  injection hinj with h'
  exact absurd (congrArg Prod.snd h') (by simp)

/-- For every integer `n ≥ 3` with `n ≠ 10`, `3 ≤ dim(M(C_n))`. -/
theorem three_le_unitDim_mycielskian_cycleGraph {n : ℕ} (hn : 3 ≤ n) (hne : n ≠ 10) :
    3 ≤ unitDim (mycielskian (cycleGraph n)) :=
  (three_le_unitDim_iff_not_isUnitDistRealizable_plane).mpr
    (not_isUnitDistRealizable_mycielskian_cycleGraph_plane hn hne)

/-- For every integer `n ≥ 3`, the unit-distance dimension of the Mycielskian of `cycleGraph n`
equals `2` if `n = 10` and `3` if `n ≠ 10`. -/
theorem unitDim_mycielskian_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    unitDim (mycielskian (cycleGraph n)) = if n = 10 then 2 else 3 := by
  by_cases h10 : n = 10
  · subst h10
    simp [unitDim_mycielskian_cycleGraph_ten]
  · simp only [h10, ↓reduceIte]
    exact le_antisymm
      (unitDim_mycielskian_cycleGraph_le_three hn)
      (three_le_unitDim_mycielskian_cycleGraph hn h10)

end MainTheorem

/-! ### Section 3 recast via `VecNeg(M(C_n))` -/

section VecNegRecast

private lemma mycielskian_cycleGraph_adj_none_some {n : ℕ} (i : Fin n) :
    (mycielskian (cycleGraph n)).Adj none (some (i, 0)) := by simp

private lemma mycielskian_cycleGraph_adj_shadow_orig {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (i : Fin n) :
    (mycielskian (cycleGraph n)).Adj (some (i, 0)) (some (i + 1, 1)) :=
  (mycielskian_adj_some_some _ _ _ _).mpr ⟨Or.inr rfl, cycleGraph_adj_succ hn i⟩

private lemma mycielskian_cycleGraph_adj_orig_shadow {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (i : Fin n) :
    (mycielskian (cycleGraph n)).Adj (some (i + 1, 1)) (some (i, 0)) :=
  (mycielskian_adj_some_some _ _ _ _).mpr ⟨Or.inl rfl, (cycleGraph_adj_succ hn i).symm⟩

private lemma mycielskian_cycleGraph_adj_orig_succ {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (i : Fin n) :
    (mycielskian (cycleGraph n)).Adj (some (i, 1)) (some (i + 1, 1)) :=
  (mycielskian_adj_some_some _ _ _ _).mpr ⟨Or.inl rfl, cycleGraph_adj_succ hn i⟩

private def mkDartF {n : ℕ} (i : Fin n) : (mycielskian (cycleGraph n)).Dart :=
  ⟨(none, some (i, 0)), mycielskian_cycleGraph_adj_none_some i⟩

private def mkDartSO {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    (mycielskian (cycleGraph n)).Dart :=
  ⟨(some (i, 0), some (i + 1, 1)), mycielskian_cycleGraph_adj_shadow_orig hn i⟩

private def mkDartOS {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    (mycielskian (cycleGraph n)).Dart :=
  ⟨(some (i, 1), some (i + 1, 0)),
    (mycielskian_adj_some_some _ _ _ _).mpr ⟨Or.inl rfl, cycleGraph_adj_succ hn i⟩⟩

private def mkDartOO {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    (mycielskian (cycleGraph n)).Dart :=
  ⟨(some (i, 1), some (i + 1, 1)), mycielskian_cycleGraph_adj_orig_succ hn i⟩

private def mkDartSOrev {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    (mycielskian (cycleGraph n)).Dart :=
  ⟨(some (i + 1, 0), some (i, 1)),
    (mycielskian_adj_some_some _ _ _ _).mpr ⟨Or.inr rfl, (cycleGraph_adj_succ hn i).symm⟩⟩

private lemma dart_eq_of_fst_snd {n : ℕ} {d₁ d₂ : (mycielskian (cycleGraph n)).Dart}
    (hfst : d₁.fst = d₂.fst) (hsnd : d₁.snd = d₂.snd) : d₁ = d₂ :=
  Dart.ext _ _ (Prod.ext hfst hsnd)

private def vecNegEq1Walk {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    (vecNegGraph (mycielskian (cycleGraph n))).Walk (mkDartF i) (mkDartSOrev hn (i + 1)) :=
  let d1 : (mycielskian (cycleGraph n)).Dart :=
    ⟨(some (i + 1, 1), some (i + 2, 0)),
      (mycielskian_adj_some_some _ _ _ _).mpr
        ⟨Or.inl rfl, by rw [← fin_add_one_one i]; exact cycleGraph_adj_succ hn (i + 1)⟩⟩
  let hstep1 : (vecNegGraph (mycielskian (cycleGraph n))).Adj (mkDartF i) d1 :=
    vecNegGraph_adj_of_four_cycle
      (mkDartF i).adj
      (mycielskian_cycleGraph_adj_shadow_orig hn i)
      d1.adj
      (by simp : (mycielskian (cycleGraph n)).Adj (some (i + 2, 0)) none)
      (by dsimp [mkDartF, d1]; rintro ⟨⟩)
      (by dsimp [mkDartF, d1]; rintro ⟨⟩)
      (by
        dsimp [mkDartF, d1]
        intro h
        injection h with h'
        exact absurd (congrArg Prod.snd h') (by simp))
      (by
        dsimp [mkDartF, d1]
        intro h
        injection h with h'
        exact fin_add_two_ne hn i (congrArg Prod.fst h'))
  let hstep2 : (vecNegGraph (mycielskian (cycleGraph n))).Adj d1 (mkDartSOrev hn (i + 1)) :=
    Or.inl (dart_eq_of_fst_snd (by simp [d1, mkDartSOrev, fin_add_one_one]) rfl)
  Walk.cons hstep1 (Walk.cons hstep2 Walk.nil)

private lemma length_vecNegEq1Walk {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    (vecNegEq1Walk hn i).length = 2 := rfl

private def vecNegEq2Walk {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    (vecNegGraph (mycielskian (cycleGraph n))).Walk (mkDartF (i + 2)) (mkDartSO hn i) :=
  let d1 : (mycielskian (cycleGraph n)).Dart :=
    ⟨(some (i + 1, 1), some (i, 0)), mycielskian_cycleGraph_adj_orig_shadow hn i⟩
  let hstep1 : (vecNegGraph (mycielskian (cycleGraph n))).Adj (mkDartF (i + 2)) d1 :=
    vecNegGraph_adj_of_four_cycle
      (mkDartF (i + 2)).adj
      ((mycielskian_adj_some_some _ _ _ _).mpr
        ⟨Or.inr rfl, by rw [← fin_add_one_one i]; exact (cycleGraph_adj_succ hn (i + 1)).symm⟩)
      d1.adj
      (by simp : (mycielskian (cycleGraph n)).Adj (some (i, 0)) none)
      (by dsimp [mkDartF, d1]; rintro ⟨⟩)
      (by dsimp [mkDartF, d1]; rintro ⟨⟩)
      (by
        dsimp [mkDartF, d1]
        intro h
        injection h with h'
        exact absurd (congrArg Prod.snd h') (by simp))
      (by
        dsimp [mkDartF, d1]
        intro h
        injection h with h'
        exact (fin_add_two_ne hn i).symm (congrArg Prod.fst h'))
  Walk.cons hstep1 (Walk.cons (vecNegGraph_adj_symm d1) Walk.nil)

private lemma length_vecNegEq2Walk {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    (vecNegEq2Walk hn i).length = 2 := rfl

private def vecNegEq3Walk {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    (vecNegGraph (mycielskian (cycleGraph n))).Walk (mkDartSOrev hn (i + 3)) (mkDartSO hn i) :=
  let w1 : (vecNegGraph (mycielskian (cycleGraph n))).Walk
      (mkDartSOrev hn (i + 3)) (mkDartF (i + 2)) :=
    (vecNegEq1Walk hn (i + 2)).reverse.copy
      (dart_eq_of_fst_snd (by simp [mkDartSOrev, fin_add_two_one])
        (by simp [mkDartSOrev, fin_add_two_one]))
      rfl
  w1.append (vecNegEq2Walk hn i)

private lemma length_vecNegEq3Walk {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    (vecNegEq3Walk hn i).length = 4 := by
  rw [vecNegEq3Walk, Walk.length_append, Walk.length_copy, Walk.length_reverse,
    length_vecNegEq1Walk, length_vecNegEq2Walk]

private def vecNegEq4Walk {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    (vecNegGraph (mycielskian (cycleGraph n))).Walk (mkDartOO hn i) (mkDartSO hn (i + 1)) :=
  let d1 : (mycielskian (cycleGraph n)).Dart :=
    ⟨(some (i + 2, 1), some (i + 1, 0)),
      (mycielskian_adj_some_some _ _ _ _).mpr
        ⟨Or.inl rfl, by rw [← fin_add_one_one i]; exact (cycleGraph_adj_succ hn (i + 1)).symm⟩⟩
  let hstep1 : (vecNegGraph (mycielskian (cycleGraph n))).Adj (mkDartOO hn i) d1 :=
    vecNegGraph_adj_of_four_cycle
      (mkDartOO hn i).adj
      ((mycielskian_adj_some_some _ _ _ _).mpr
        ⟨Or.inl rfl, by rw [← fin_add_one_one i]; exact cycleGraph_adj_succ hn (i + 1)⟩)
      d1.adj
      ((mycielskian_adj_some_some _ _ _ _).mpr ⟨Or.inr rfl, (cycleGraph_adj_succ hn i).symm⟩)
      (by
        dsimp [mkDartOO, d1]
        intro h
        injection h with h'
        exact fin_add_two_ne hn i (congrArg Prod.fst h'))
      (by
        dsimp [mkDartOO, d1]
        intro h
        injection h with h'
        exact absurd (congrArg Prod.snd h') (by simp))
      (by
        dsimp [mkDartOO, d1]
        intro h
        injection h with h'
        exact fin_add_one_ne hn (i + 1)
          (by rw [fin_add_one_one]; exact congrArg Prod.fst h'))
      (by
        dsimp [mkDartOO, d1]
        intro h
        injection h with h'
        exact absurd (congrArg Prod.snd h') (by simp))
  let hstep2 : (vecNegGraph (mycielskian (cycleGraph n))).Adj d1 (mkDartSO hn (i + 1)) :=
    vecNegGraph_adj.mpr (Or.inl (dart_eq_of_fst_snd rfl (by simp [d1, mkDartSO, fin_add_one_one])))
  Walk.cons hstep1 (Walk.cons hstep2 Walk.nil)

private lemma length_vecNegEq4Walk {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    (vecNegEq4Walk hn i).length = 2 := rfl

private def vecNegEq5Walk {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    (vecNegGraph (mycielskian (cycleGraph n))).Walk (mkDartOS hn i) (mkDartOO hn (i + 1)) :=
  let d1 : (mycielskian (cycleGraph n)).Dart :=
    ⟨(some (i + 2, 1), some (i + 1, 1)),
      (mycielskian_adj_some_some _ _ _ _).mpr
        ⟨Or.inl rfl, by rw [← fin_add_one_one i]; exact (cycleGraph_adj_succ hn (i + 1)).symm⟩⟩
  let hstep1 : (vecNegGraph (mycielskian (cycleGraph n))).Adj (mkDartOS hn i) d1 :=
    vecNegGraph_adj_of_four_cycle
      (mkDartOS hn i).adj
      ((mycielskian_adj_some_some _ _ _ _).mpr
        ⟨Or.inr rfl, by rw [← fin_add_one_one i]; exact cycleGraph_adj_succ hn (i + 1)⟩)
      d1.adj
      (mycielskian_cycleGraph_adj_orig_succ hn i).symm
      (by
        dsimp [mkDartOS, d1]
        intro h
        injection h with h'
        exact fin_add_two_ne hn i (congrArg Prod.fst h'))
      (by
        dsimp [mkDartOS, d1]
        intro h
        injection h with h'
        exact fin_add_one_ne hn i (congrArg Prod.fst h'))
      (by
        dsimp [mkDartOS, d1]
        intro h
        injection h with h'
        exact absurd (congrArg Prod.snd h') (by simp))
      (by
        dsimp [mkDartOS, d1]
        intro h
        injection h with h'
        exact absurd (congrArg Prod.snd h') (by simp))
  let hstep2 : (vecNegGraph (mycielskian (cycleGraph n))).Adj d1 (mkDartOO hn (i + 1)) :=
    vecNegGraph_adj.mpr (Or.inl (dart_eq_of_fst_snd rfl (by simp [d1, mkDartOO, fin_add_one_one])))
  Walk.cons hstep1 (Walk.cons hstep2 Walk.nil)

private lemma length_vecNegEq5Walk {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    (vecNegEq5Walk hn i).length = 2 := rfl

private def vecNegEq6Walk {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    (vecNegGraph (mycielskian (cycleGraph n))).Walk (mkDartSO hn (i + 2)) (mkDartOS hn i) :=
  let w4 : (vecNegGraph (mycielskian (cycleGraph n))).Walk
      (mkDartSO hn (i + 2)) (mkDartOO hn (i + 1)) :=
    (vecNegEq4Walk hn (i + 1)).reverse.copy
      (dart_eq_of_fst_snd (by simp [mkDartSO, fin_add_one_one])
        (by simp [mkDartSO, fin_add_one_one]))
      rfl
  w4.append (vecNegEq5Walk hn i).reverse

private lemma length_vecNegEq6Walk {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    (vecNegEq6Walk hn i).length = 4 := by
  rw [vecNegEq6Walk, Walk.length_append, Walk.length_copy, Walk.length_reverse,
    Walk.length_reverse, length_vecNegEq4Walk, length_vecNegEq5Walk]

private def vecNegEq7Walk {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    (vecNegGraph (mycielskian (cycleGraph n))).Walk (mkDartSOrev hn (i + 5)) (mkDartSOrev hn i) :=
  let w3 : (vecNegGraph (mycielskian (cycleGraph n))).Walk
      (mkDartSOrev hn (i + 5)) (mkDartSO hn (i + 2)) :=
    (vecNegEq3Walk hn (i + 2)).copy
      (dart_eq_of_fst_snd (by simp [mkDartSOrev, fin_add_two_three])
        (by simp [mkDartSOrev, fin_add_two_three]))
      rfl
  let hsymm : (vecNegGraph (mycielskian (cycleGraph n))).Adj (mkDartOS hn i) (mkDartSOrev hn i) :=
    vecNegGraph_adj.mpr (Or.inl (dart_eq_of_fst_snd rfl rfl))
  (w3.append (vecNegEq6Walk hn i)).concat hsymm

private lemma odd_length_vecNegEq7Walk {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    Odd (vecNegEq7Walk hn i).length := by
  rw [vecNegEq7Walk, Walk.length_concat, Walk.length_append, Walk.length_copy,
    length_vecNegEq3Walk, length_vecNegEq6Walk]
  exact ⟨4, rfl⟩

private def vecNegEq8Walk {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    (vecNegGraph (mycielskian (cycleGraph n))).Walk
      (mkDartSOrev hn (i + 10)) (mkDartSOrev hn i) :=
  let w7a : (vecNegGraph (mycielskian (cycleGraph n))).Walk
      (mkDartSOrev hn (i + 10)) (mkDartSOrev hn (i + 5)) :=
    (vecNegEq7Walk hn (i + 5)).copy
      (dart_eq_of_fst_snd (by simp [mkDartSOrev, fin_add_five_five])
        (by simp [mkDartSOrev, fin_add_five_five]))
      rfl
  w7a.append (vecNegEq7Walk hn i)

private lemma even_length_vecNegEq8Walk {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    Even (vecNegEq8Walk hn i).length := by
  rw [vecNegEq8Walk, Walk.length_append, Walk.length_copy]
  exact (odd_length_vecNegEq7Walk hn (i + 5)).add_odd (odd_length_vecNegEq7Walk hn i)

/-- For every `n ≥ 3` with `n ≠ 10`, the Mycielskian `mycielskian (cycleGraph n)` satisfies the
`VecNeg` lower-bound criterion (`three_le_unitDim_of_vecNegGraph`), yielding an odd
closed walk in `vecNegGraph (mycielskian (cycleGraph 5))` when `n = 5` and an even walk between
`⟨(F, A'_{10}), _⟩` and `⟨(F, A'_0), _⟩` when `n ≠ 5, 10`. -/
theorem vecNegGraph_witness_mycielskian_cycleGraph {n : ℕ} (hn : 3 ≤ n) (hne : n ≠ 10) :
    ¬ (vecNegGraph (mycielskian (cycleGraph n))).IsBipartite ∨
      ∃ (F A B : Option (Fin n × Fin 2))
        (hFA : (mycielskian (cycleGraph n)).Adj F A)
        (hFB : (mycielskian (cycleGraph n)).Adj F B),
        F ≠ A ∧ F ≠ B ∧ A ≠ B ∧
          ∃ w : (vecNegGraph (mycielskian (cycleGraph n))).Walk ⟨(F, A), hFA⟩ ⟨(F, B), hFB⟩,
            Even w.length := by
  have : NeZero n := ⟨by omega⟩
  by_cases hn5 : n = 5
  · subst hn5
    left
    intro hbip
    let w : (vecNegGraph (mycielskian (cycleGraph 5))).Walk
        (mkDartSOrev (by decide) 0) (mkDartSOrev (by decide) 0) :=
      (vecNegEq7Walk (n := 5) (by decide) 0).copy
        (dart_eq_of_fst_snd (by simp [mkDartSOrev]) (by simp [mkDartSOrev]))
        rfl
    have hodd : Odd w.length := by
      rw [Walk.length_copy]
      exact odd_length_vecNegEq7Walk (n := 5) (by decide) 0
    have heven : Even w.length :=
      isBipartite_iff_forall_walk_even_length.mp hbip (mkDartSOrev (by decide) 0) w
    exact Nat.not_odd_iff_even.mpr heven hodd
  · right
    have h10_ne : (10 : Fin n) ≠ 0 := by
      intro h10_zero
      have hdvd : n ∣ 10 := by
        have hval := congrArg Fin.val h10_zero
        change 10 % n = 0 at hval
        exact Nat.dvd_of_mod_eq_zero hval
      have hn_le : n ≤ 10 := Nat.le_of_dvd (by decide) hdvd
      have h5_aux : ∀ m : Fin 11, 3 ≤ m.val → m.val ≠ 10 → m.val ∣ 10 → m.val = 5 := by decide
      exact hn5 (h5_aux ⟨n, by omega⟩ hn hne hdvd)
    have hF10 : (mycielskian (cycleGraph n)).Adj none (some ((10 : Fin n), 0)) := by simp
    have hF0 : (mycielskian (cycleGraph n)).Adj none (some ((0 : Fin n), 0)) := by simp
    have hne_10_0 : (some ((10 : Fin n), 0) : Option (Fin n × Fin 2)) ≠ some (0, 0) := by
      intro h; injection h with h'; exact h10_ne (congrArg Prod.fst h')
    refine ⟨none, some ((10 : Fin n), 0), some (0, 0), hF10, hF0,
      (by rintro ⟨⟩), (by rintro ⟨⟩), hne_10_0, ?_⟩
    have h19 : (1 : Fin n) + 9 = 10 := Fin.ext (by
      change (1 % n + 9 % n) % n = 10 % n
      rw [← Nat.add_mod])
    have h1_10 : (1 : Fin n) + 10 = (1 + 9) + 1 := by
      rw [h19]
      ext
      change (1 % n + 10 % n) % n = (10 % n + 1 % n) % n
      rw [← Nat.add_mod, ← Nat.add_mod, add_comm]
    let w1a : (vecNegGraph (mycielskian (cycleGraph n))).Walk
        ⟨(none, some ((10 : Fin n), 0)), hF10⟩ (mkDartSOrev hn (1 + 10)) :=
      (vecNegEq1Walk hn (1 + 9)).copy
        (dart_eq_of_fst_snd rfl (by simp [mkDartF, h19]))
        (dart_eq_of_fst_snd (by simp [mkDartSOrev, h1_10]) (by simp [mkDartSOrev, h1_10]))
    let w1b : (vecNegGraph (mycielskian (cycleGraph n))).Walk
        (mkDartSOrev hn 1) ⟨(none, some ((0 : Fin n), 0)), hF0⟩ :=
      (vecNegEq1Walk hn 0).reverse.copy
        (congrArg (mkDartSOrev hn) (zero_add 1))
        (dart_eq_of_fst_snd rfl rfl)
    let w10 : (vecNegGraph (mycielskian (cycleGraph n))).Walk
        ⟨(none, some ((10 : Fin n), 0)), hF10⟩ ⟨(none, some ((0 : Fin n), 0)), hF0⟩ :=
      (w1a.append (vecNegEq8Walk hn 1)).append w1b
    refine ⟨w10, ?_⟩
    dsimp only [w10, w1a, w1b]
    rw [Walk.length_append, Walk.length_append, Walk.length_copy, Walk.length_copy,
      Walk.length_reverse, length_vecNegEq1Walk, length_vecNegEq1Walk]
    have heven8 := even_length_vecNegEq8Walk hn 1
    exact (Nat.even_add.mpr (iff_of_true ⟨1, rfl⟩ heven8)).add ⟨1, rfl⟩

end VecNegRecast

/-! ### Concrete Mycielskian-of-cycle witnesses -/

section Witnesses

/-- Concrete unit-distance dimension witness: `M(C_3)` has dimension `3`. -/
theorem unitDim_mycielskian_cycleGraph_three :
    unitDim (mycielskian (cycleGraph 3)) = 3 := by
  simpa using unitDim_mycielskian_cycleGraph (n := 3) (by decide)

/-- Concrete unit-distance dimension witness: `M(C_4)` has dimension `3`. -/
theorem unitDim_mycielskian_cycleGraph_four :
    unitDim (mycielskian (cycleGraph 4)) = 3 := by
  simpa using unitDim_mycielskian_cycleGraph (n := 4) (by decide)

/-- Concrete unit-distance dimension witness: `M(C_5)` has dimension `3`. -/
theorem unitDim_mycielskian_cycleGraph_five :
    unitDim (mycielskian (cycleGraph 5)) = 3 := by
  simpa using unitDim_mycielskian_cycleGraph (n := 5) (by decide)

/-- Concrete unit-distance dimension witness: `M(C_7)` has dimension `3`. -/
theorem unitDim_mycielskian_cycleGraph_seven :
    unitDim (mycielskian (cycleGraph 7)) = 3 := by
  simpa using unitDim_mycielskian_cycleGraph (n := 7) (by decide)

end Witnesses

end Papers.arxiv_2605_27778
