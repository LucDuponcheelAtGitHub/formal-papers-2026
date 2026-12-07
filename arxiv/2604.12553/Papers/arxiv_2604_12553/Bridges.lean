module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Junyao Pan, "A note on the horizontal class transposition group", arXiv:2604.12553v1,
https://arxiv.org/abs/2604.12553v1. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2604_12553.Preliminaries

/-!
# Bridges, Single-Log Bridges, and Transitivity (`arXiv:2604.12553v1`)

This module develops bridges, single-log bridges, bridge piers, and bridge-mediated
transitivity for the canonical prefix subgroups `ctPrefixN` and `ctPrefixPk` acting on
`Fin (lcmUpTo n * p)`:

1. **Bridge definitions**: `IsBridge`, `IsLeftSingleLogBridge`, `IsRightSingleLogBridge`,
   `IsLeftSingleBridgePier`, and `IsRightSingleBridgePier`, together with `_def` and `_iff`
   characterizations.
2. **Bridge boundary and existence**: `isBridge_iff_boundary`, interval bounds
   `pkBlock_inter_nBlock_of_isBridge`, exact intersection cardinalities, and bridge existence
   `exists_isBridge` when `(n + 1) ∤ lcmUpTo n` with `n + 1 = p ^ k`.
3. **Single-log bridges and uniqueness**: boundary formulas `remark_pan2_4_left`,
   `remark_pan2_4_right`, `isLeftSingleBridgePier_iff`, `isRightSingleBridgePier_iff`, and
   at-most-one uniqueness `prop_pan2_5_left`, `prop_pan2_5_right`,
   `at_most_one_isRightSingleBridgePier`.
4. **Bridge-mediated transitivity**: generalized subset transitivity
   `isPretransitive_of_block_bridges`, `isPretransitive_subMulAction_of_block_bridges`, and
   transitivity of `ctPrefixN ⊔ ctPrefixPk` on `Fin (lcmUpTo n * p)` (`lemma_pan2_6`).

## Main declarations

- `Papers.arxiv_2604_12553.IsBridge`, `Papers.arxiv_2604_12553.isBridge_def`,
  `Papers.arxiv_2604_12553.isBridge_iff`, `Papers.arxiv_2604_12553.isBridge_iff_boundary`.
- `Papers.arxiv_2604_12553.IsLeftSingleLogBridge`,
  `Papers.arxiv_2604_12553.isLeftSingleLogBridge_def`,
  `Papers.arxiv_2604_12553.isLeftSingleLogBridge_iff`,
  `Papers.arxiv_2604_12553.isLeftSingleLogBridge_iff_boundary`.
- `Papers.arxiv_2604_12553.IsRightSingleLogBridge`,
  `Papers.arxiv_2604_12553.isRightSingleLogBridge_def`,
  `Papers.arxiv_2604_12553.isRightSingleLogBridge_iff`,
  `Papers.arxiv_2604_12553.isRightSingleLogBridge_iff_boundary`.
- `Papers.arxiv_2604_12553.IsLeftSingleBridgePier`,
  `Papers.arxiv_2604_12553.isLeftSingleBridgePier_def`,
  `Papers.arxiv_2604_12553.isLeftSingleBridgePier_iff_exists`,
  `Papers.arxiv_2604_12553.isLeftSingleBridgePier_iff`,
  `Papers.arxiv_2604_12553.isLeftSingleBridgePier_iff_dvd`.
- `Papers.arxiv_2604_12553.IsRightSingleBridgePier`,
  `Papers.arxiv_2604_12553.isRightSingleBridgePier_def`,
  `Papers.arxiv_2604_12553.isRightSingleBridgePier_iff_exists`,
  `Papers.arxiv_2604_12553.isRightSingleBridgePier_iff`.
- `Papers.arxiv_2604_12553.pkBlock_inter_nBlock_of_isBridge`,
  `Papers.arxiv_2604_12553.pkBlock_inter_nBlock_left_eq`,
  `Papers.arxiv_2604_12553.pkBlock_inter_nBlock_right_eq`,
  `Papers.arxiv_2604_12553.ncard_pkBlock_inter_nBlock_left`,
  `Papers.arxiv_2604_12553.ncard_pkBlock_inter_nBlock_right`,
  `Papers.arxiv_2604_12553.ncard_pkBlock_inter_nBlock_add`,
  `Papers.arxiv_2604_12553.exists_isBridge`.
- `Papers.arxiv_2604_12553.remark_pan2_4_left`,
  `Papers.arxiv_2604_12553.remark_pan2_4_right`,
  `Papers.arxiv_2604_12553.prop_pan2_5_left`,
  `Papers.arxiv_2604_12553.prop_pan2_5_right`,
  `Papers.arxiv_2604_12553.at_most_one_isLeftSingleBridgePier`,
  `Papers.arxiv_2604_12553.at_most_one_isRightSingleBridgePier`.
- `Papers.arxiv_2604_12553.isPretransitive_of_block_bridges`,
  `Papers.arxiv_2604_12553.isPretransitive_subMulAction_of_block_bridges`,
  `Papers.arxiv_2604_12553.lemma_pan2_6`.

## Source correspondence

- `CT-5.tex`:
  - Proposition 2.6: `exists_isBridge`.
  - Remark 2.7: `remark_pan2_4_left`, `remark_pan2_4_right`,
    `isLeftSingleBridgePier_iff`, `isRightSingleBridgePier_iff`.
  - Proposition 2.8: `prop_pan2_5_left`, `prop_pan2_5_right`,
    `at_most_one_isRightSingleBridgePier`.
  - Lemma 2.9: `lemma_pan2_6` (via `isPretransitive_of_block_bridges`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2604_12553

open Equiv Equiv.Perm

/-! ### 1. Bridge definitions and basic APIs -/

/-- The `p ^ k`-block `pkBlock n p k j` is a **bridge** between `nBlock n p i` and
`nBlock n p (i + 1)` if `i + 1 < p`, `j < lcmUpTo n / p ^ (k - 1)`, and `pkBlock n p k j`
intersects both `nBlock n p i` and `nBlock n p (i + 1)`. -/
@[expose] def IsBridge (n p k i j : ℕ) : Prop :=
  i + 1 < p ∧ j < lcmUpTo n / p ^ (k - 1) ∧
    (pkBlock n p k j ∩ nBlock n p i).Nonempty ∧
    (pkBlock n p k j ∩ nBlock n p (i + 1)).Nonempty

/-- Definitional unfolding of `IsBridge`. -/
theorem isBridge_def (n p k i j : ℕ) :
    IsBridge n p k i j =
      (i + 1 < p ∧ j < lcmUpTo n / p ^ (k - 1) ∧
        (pkBlock n p k j ∩ nBlock n p i).Nonempty ∧
        (pkBlock n p k j ∩ nBlock n p (i + 1)).Nonempty) := rfl

/-- Characterization of `IsBridge`. -/
@[simp, grind =]
theorem isBridge_iff (n p k i j : ℕ) :
    IsBridge n p k i j ↔
      i + 1 < p ∧ j < lcmUpTo n / p ^ (k - 1) ∧
        (pkBlock n p k j ∩ nBlock n p i).Nonempty ∧
        (pkBlock n p k j ∩ nBlock n p (i + 1)).Nonempty := Iff.rfl

/-- `pkBlock n p k j` is a **left single-log bridge** of `nBlock n p i` and
`nBlock n p (i + 1)` if it is a bridge meeting `nBlock n p i` in `1` element and
`nBlock n p (i + 1)` in `p ^ k - 1` elements. -/
@[expose] def IsLeftSingleLogBridge (n p k i j : ℕ) : Prop :=
  IsBridge n p k i j ∧
    Set.ncard (pkBlock n p k j ∩ nBlock n p i) = 1 ∧
    Set.ncard (pkBlock n p k j ∩ nBlock n p (i + 1)) = p ^ k - 1

/-- Definitional unfolding of `IsLeftSingleLogBridge`. -/
theorem isLeftSingleLogBridge_def (n p k i j : ℕ) :
    IsLeftSingleLogBridge n p k i j =
      (IsBridge n p k i j ∧
        Set.ncard (pkBlock n p k j ∩ nBlock n p i) = 1 ∧
        Set.ncard (pkBlock n p k j ∩ nBlock n p (i + 1)) = p ^ k - 1) := rfl

/-- Characterization of `IsLeftSingleLogBridge`. -/
@[simp, grind =]
theorem isLeftSingleLogBridge_iff (n p k i j : ℕ) :
    IsLeftSingleLogBridge n p k i j ↔
      IsBridge n p k i j ∧
        Set.ncard (pkBlock n p k j ∩ nBlock n p i) = 1 ∧
        Set.ncard (pkBlock n p k j ∩ nBlock n p (i + 1)) = p ^ k - 1 := Iff.rfl

/-- `pkBlock n p k j` is a **right single-log bridge** of `nBlock n p i` and
`nBlock n p (i + 1)` if it is a bridge meeting `nBlock n p i` in `p ^ k - 1` elements and
`nBlock n p (i + 1)` in `1` element. -/
@[expose] def IsRightSingleLogBridge (n p k i j : ℕ) : Prop :=
  IsBridge n p k i j ∧
    Set.ncard (pkBlock n p k j ∩ nBlock n p i) = p ^ k - 1 ∧
    Set.ncard (pkBlock n p k j ∩ nBlock n p (i + 1)) = 1

/-- Definitional unfolding of `IsRightSingleLogBridge`. -/
theorem isRightSingleLogBridge_def (n p k i j : ℕ) :
    IsRightSingleLogBridge n p k i j =
      (IsBridge n p k i j ∧
        Set.ncard (pkBlock n p k j ∩ nBlock n p i) = p ^ k - 1 ∧
        Set.ncard (pkBlock n p k j ∩ nBlock n p (i + 1)) = 1) := rfl

/-- Characterization of `IsRightSingleLogBridge`. -/
@[simp, grind =]
theorem isRightSingleLogBridge_iff (n p k i j : ℕ) :
    IsRightSingleLogBridge n p k i j ↔
      IsBridge n p k i j ∧
        Set.ncard (pkBlock n p k j ∩ nBlock n p i) = p ^ k - 1 ∧
        Set.ncard (pkBlock n p k j ∩ nBlock n p (i + 1)) = 1 := Iff.rfl

/-- `x : Fin (lcmUpTo n * p)` is a **left single bridge pier** if it is the unique element in
`pkBlock n p k j ∩ nBlock n p i` for some left single-log bridge `(i, j)`. -/
@[expose] def IsLeftSingleBridgePier (n p k : ℕ) (x : Fin (lcmUpTo n * p)) : Prop :=
  ∃ i j : ℕ, IsLeftSingleLogBridge n p k i j ∧ x ∈ pkBlock n p k j ∩ nBlock n p i

/-- Definitional unfolding of `IsLeftSingleBridgePier`. -/
theorem isLeftSingleBridgePier_def (n p k : ℕ) (x : Fin (lcmUpTo n * p)) :
    IsLeftSingleBridgePier n p k x =
      (∃ i j : ℕ, IsLeftSingleLogBridge n p k i j ∧ x ∈ pkBlock n p k j ∩ nBlock n p i) := rfl

/-- Existential characterization of `IsLeftSingleBridgePier`. -/
@[simp, grind =]
theorem isLeftSingleBridgePier_iff_exists (n p k : ℕ) (x : Fin (lcmUpTo n * p)) :
    IsLeftSingleBridgePier n p k x ↔
      ∃ i j : ℕ, IsLeftSingleLogBridge n p k i j ∧ x ∈ pkBlock n p k j ∩ nBlock n p i :=
  Iff.rfl

/-- `x : Fin (lcmUpTo n * p)` is a **right single bridge pier** if it is the unique element in
`pkBlock n p k j ∩ nBlock n p (i + 1)` for some right single-log bridge `(i, j)`. -/
@[expose] def IsRightSingleBridgePier (n p k : ℕ) (x : Fin (lcmUpTo n * p)) : Prop :=
  ∃ i j : ℕ, IsRightSingleLogBridge n p k i j ∧ x ∈ pkBlock n p k j ∩ nBlock n p (i + 1)

/-- Definitional unfolding of `IsRightSingleBridgePier`. -/
theorem isRightSingleBridgePier_def (n p k : ℕ) (x : Fin (lcmUpTo n * p)) :
    IsRightSingleBridgePier n p k x =
      (∃ i j : ℕ,
        IsRightSingleLogBridge n p k i j ∧ x ∈ pkBlock n p k j ∩ nBlock n p (i + 1)) := rfl

/-- Existential characterization of `IsRightSingleBridgePier`. -/
@[simp, grind =]
theorem isRightSingleBridgePier_iff_exists (n p k : ℕ) (x : Fin (lcmUpTo n * p)) :
    IsRightSingleBridgePier n p k x ↔
      ∃ i j : ℕ,
        IsRightSingleLogBridge n p k i j ∧ x ∈ pkBlock n p k j ∩ nBlock n p (i + 1) :=
  Iff.rfl

/-! ### 2. Boundary characterization, interval bounds, and bridge existence -/

/-- Boundary characterization of `IsBridge`: `pkBlock n p k j` is a bridge between
`nBlock n p i` and `nBlock n p (i + 1)` if and only if `i + 1 < p`, `j < lcmUpTo n / p ^ (k - 1)`,
and `j * p ^ k < (i + 1) * lcmUpTo n < (j + 1) * p ^ k`. -/
theorem isBridge_iff_boundary (n p k i j : ℕ) :
    IsBridge n p k i j ↔
      i + 1 < p ∧ j < lcmUpTo n / p ^ (k - 1) ∧
        j * p ^ k < (i + 1) * lcmUpTo n ∧ (i + 1) * lcmUpTo n < (j + 1) * p ^ k := by
  rw [isBridge_iff]
  constructor
  · rintro ⟨hi, hj, ⟨x, hxpk, hxn⟩, ⟨y, hypk, hyn⟩⟩
    rw [mem_pkBlock_iff] at hxpk hypk
    rw [mem_nBlock_iff] at hxn hyn
    exact ⟨hi, hj, lt_of_le_of_lt hxpk.1 hxn.2, lt_of_le_of_lt hyn.1 hypk.2⟩
  · rintro ⟨hi, hj, hlo, hhi⟩
    have hN : 0 < lcmUpTo n := lcmUpTo_pos n
    have hlt : (i + 1) * lcmUpTo n < lcmUpTo n * p :=
      (Nat.mul_lt_mul_of_pos_right hi hN).trans_eq (mul_comm p (lcmUpTo n))
    have hpos : 0 < (i + 1) * lcmUpTo n := Nat.mul_pos (Nat.succ_pos i) hN
    let a : Fin (lcmUpTo n * p) := ⟨(i + 1) * lcmUpTo n - 1, by omega⟩
    let b : Fin (lcmUpTo n * p) := ⟨(i + 1) * lcmUpTo n, hlt⟩
    refine ⟨hi, hj, ⟨a, ?_, ?_⟩, ⟨b, ?_, ?_⟩⟩
    · rw [mem_pkBlock_iff]
      change j * p ^ k ≤ (i + 1) * lcmUpTo n - 1 ∧ (i + 1) * lcmUpTo n - 1 < (j + 1) * p ^ k
      exact ⟨by omega, by omega⟩
    · rw [mem_nBlock_iff]
      have hsucc : (i + 1) * lcmUpTo n = i * lcmUpTo n + lcmUpTo n := Nat.succ_mul i _
      change i * lcmUpTo n ≤ (i + 1) * lcmUpTo n - 1 ∧ (i + 1) * lcmUpTo n - 1 < (i + 1) * lcmUpTo n
      exact ⟨by omega, by omega⟩
    · rw [mem_pkBlock_iff]
      exact ⟨hlo.le, hhi⟩
    · rw [mem_nBlock_iff]
      have hsucc : (i + 2) * lcmUpTo n = (i + 1) * lcmUpTo n + lcmUpTo n := Nat.succ_mul (i + 1) _
      change (i + 1) * lcmUpTo n ≤ (i + 1) * lcmUpTo n ∧
        (i + 1) * lcmUpTo n < (i + 1 + 1) * lcmUpTo n
      have hsucc' : (i + 1 + 1) * lcmUpTo n = (i + 2) * lcmUpTo n := rfl
      exact ⟨le_rfl, by omega⟩

/-- Strict interval nesting for any bridge `IsBridge n p k i j` when `3 < n` and `n + 1 = p ^ k`:
`i * lcmUpTo n < j * p ^ k < (i + 1) * lcmUpTo n < (j + 1) * p ^ k < (i + 2) * lcmUpTo n`. -/
theorem pkBlock_inter_nBlock_of_isBridge {n p k i j : ℕ} (hn : 3 < n) (hnp : n + 1 = p ^ k)
    (hb : IsBridge n p k i j) :
    i * lcmUpTo n < j * p ^ k ∧ j * p ^ k < (i + 1) * lcmUpTo n ∧
      (i + 1) * lcmUpTo n < (j + 1) * p ^ k ∧ (j + 1) * p ^ k < (i + 2) * lcmUpTo n := by
  obtain ⟨_, _, hlo, hhi⟩ := (isBridge_iff_boundary n p k i j).mp hb
  have hpk_lt : p ^ k < lcmUpTo n := prime_pow_lt_lcmUpTo hn hnp
  have h1 : i * lcmUpTo n + lcmUpTo n = (i + 1) * lcmUpTo n := (Nat.succ_mul i _).symm
  have h2 : (i + 1) * lcmUpTo n + lcmUpTo n = (i + 2) * lcmUpTo n :=
    (Nat.succ_mul (i + 1) _).symm
  have h3 : j * p ^ k + p ^ k = (j + 1) * p ^ k := (Nat.succ_mul j _).symm
  refine ⟨by omega, hlo, hhi, by omega⟩

/-- Exact interval description of `pkBlock n p k j ∩ nBlock n p i` for a bridge. -/
theorem pkBlock_inter_nBlock_left_eq {n p k i j : ℕ} (hn : 3 < n) (hnp : n + 1 = p ^ k)
    (hb : IsBridge n p k i j) :
    pkBlock n p k j ∩ nBlock n p i =
      {x : Fin (lcmUpTo n * p) | j * p ^ k ≤ x.1 ∧ x.1 < (i + 1) * lcmUpTo n} := by
  obtain ⟨hi_lo, _, h_hi, _⟩ := pkBlock_inter_nBlock_of_isBridge hn hnp hb
  ext x
  simp only [Set.mem_inter_iff, mem_pkBlock_iff, mem_nBlock_iff]
  change (j * p ^ k ≤ x.1 ∧ x.1 < (j + 1) * p ^ k) ∧
      (i * lcmUpTo n ≤ x.1 ∧ x.1 < (i + 1) * lcmUpTo n) ↔
    j * p ^ k ≤ x.1 ∧ x.1 < (i + 1) * lcmUpTo n
  omega

/-- Exact interval description of `pkBlock n p k j ∩ nBlock n p (i + 1)` for a bridge. -/
theorem pkBlock_inter_nBlock_right_eq {n p k i j : ℕ} (hn : 3 < n) (hnp : n + 1 = p ^ k)
    (hb : IsBridge n p k i j) :
    pkBlock n p k j ∩ nBlock n p (i + 1) =
      {x : Fin (lcmUpTo n * p) | (i + 1) * lcmUpTo n ≤ x.1 ∧ x.1 < (j + 1) * p ^ k} := by
  obtain ⟨_, h_lo, _, h_hi⟩ := pkBlock_inter_nBlock_of_isBridge hn hnp hb
  ext x
  simp only [Set.mem_inter_iff, mem_pkBlock_iff, mem_nBlock_iff]
  change (j * p ^ k ≤ x.1 ∧ x.1 < (j + 1) * p ^ k) ∧
      ((i + 1) * lcmUpTo n ≤ x.1 ∧ x.1 < (i + 2) * lcmUpTo n) ↔
    (i + 1) * lcmUpTo n ≤ x.1 ∧ x.1 < (j + 1) * p ^ k
  omega

private lemma ncard_fin_Ico {N a b : ℕ} (hb : b ≤ N) :
    Set.ncard {x : Fin N | a ≤ x.1 ∧ x.1 < b} = b - a := by
  have himg :
      Fin.val '' {x : Fin N | a ≤ x.1 ∧ x.1 < b} = ((Finset.Ico a b : Finset ℕ) : Set ℕ) := by
    ext y
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_Ico]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      exact ⟨⟨y, lt_of_lt_of_le hy.2 hb⟩, hy, rfl⟩
  rw [← Set.ncard_image_of_injective _ Fin.val_injective, himg, Set.ncard_coe_finset,
    Nat.card_Ico]

/-- Cardinality of the left overlap `pkBlock n p k j ∩ nBlock n p i` of a bridge. -/
theorem ncard_pkBlock_inter_nBlock_left {n p k i j : ℕ} (hn : 3 < n) (hnp : n + 1 = p ^ k)
    (hb : IsBridge n p k i j) :
    Set.ncard (pkBlock n p k j ∩ nBlock n p i) = (i + 1) * lcmUpTo n - j * p ^ k := by
  have hi : i + 1 < p := ((isBridge_iff_boundary n p k i j).mp hb).1
  have hle : (i + 1) * lcmUpTo n ≤ lcmUpTo n * p := by
    calc (i + 1) * lcmUpTo n ≤ p * lcmUpTo n := Nat.mul_le_mul_right _ hi.le
      _ = lcmUpTo n * p := mul_comm p _
  rw [pkBlock_inter_nBlock_left_eq hn hnp hb]
  exact ncard_fin_Ico hle

/-- Cardinality of the right overlap `pkBlock n p k j ∩ nBlock n p (i + 1)` of a bridge. -/
theorem ncard_pkBlock_inter_nBlock_right {n p k i j : ℕ} (hn : 3 < n) (hnp : n + 1 = p ^ k)
    (hb : IsBridge n p k i j) :
    Set.ncard (pkBlock n p k j ∩ nBlock n p (i + 1)) = (j + 1) * p ^ k - (i + 1) * lcmUpTo n := by
  obtain ⟨_, _, _, hi2⟩ := pkBlock_inter_nBlock_of_isBridge hn hnp hb
  have hi : i + 1 < p := ((isBridge_iff_boundary n p k i j).mp hb).1
  have hle : (j + 1) * p ^ k ≤ lcmUpTo n * p := by
    calc (j + 1) * p ^ k ≤ (i + 2) * lcmUpTo n := hi2.le
      _ ≤ p * lcmUpTo n := Nat.mul_le_mul_right _ hi
      _ = lcmUpTo n * p := mul_comm p _
  rw [pkBlock_inter_nBlock_right_eq hn hnp hb]
  exact ncard_fin_Ico hle

/-- Sum of the two overlap cardinalities of a bridge equals `p ^ k`. -/
theorem ncard_pkBlock_inter_nBlock_add {n p k i j : ℕ} (hn : 3 < n) (hnp : n + 1 = p ^ k)
    (hb : IsBridge n p k i j) :
    Set.ncard (pkBlock n p k j ∩ nBlock n p i) +
      Set.ncard (pkBlock n p k j ∩ nBlock n p (i + 1)) = p ^ k := by
  obtain ⟨_, hlo, hhi, _⟩ := pkBlock_inter_nBlock_of_isBridge hn hnp hb
  rw [ncard_pkBlock_inter_nBlock_left hn hnp hb, ncard_pkBlock_inter_nBlock_right hn hnp hb]
  have hsucc : (j + 1) * p ^ k = j * p ^ k + p ^ k := Nat.succ_mul j _
  omega

/-- For any `i` with `i + 1 < p`, there exists a bridge `j` between `nBlock n p i` and
`nBlock n p (i + 1)` whenever `p` is prime, `1 ≤ k`, `n + 1 = p ^ k`, and
`¬ (n + 1) ∣ lcmUpTo n`. -/
theorem exists_isBridge {n p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hnp : n + 1 = p ^ k)
    (hndvd : ¬ (n + 1) ∣ lcmUpTo n) {i : ℕ} (hi : i + 1 < p) :
    ∃ j : ℕ, IsBridge n p k i j := by
  have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
  let j : ℕ := ((i + 1) * lcmUpTo n) / p ^ k
  refine ⟨j, (isBridge_iff_boundary n p k i j).mpr ⟨hi, ?_, ?_, ?_⟩⟩
  · have hlt : (i + 1) * lcmUpTo n < (lcmUpTo n / p ^ (k - 1)) * p ^ k := by
      calc (i + 1) * lcmUpTo n < p * lcmUpTo n := Nat.mul_lt_mul_of_pos_right hi (lcmUpTo_pos n)
        _ = lcmUpTo n * p := mul_comm p (lcmUpTo n)
        _ = (lcmUpTo n / p ^ (k - 1)) * p ^ k := (lcmUpTo_mul_prime_eq hp hk hnp).symm
    exact Nat.lt_of_mul_lt_mul_right ((Nat.div_mul_le_self _ _).trans_lt hlt)
  · have hndvd_pk : ¬ p ^ k ∣ (i + 1) * lcmUpTo n := by
      intro hdvd
      have hpow : p ^ k = p * p ^ (k - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
      have hN : lcmUpTo n = (lcmUpTo n / p ^ (k - 1)) * p ^ (k - 1) :=
        (lcmUpTo_eq_div_mul_pow_pred hp hk hnp).symm
      rw [hpow, hN, ← mul_assoc] at hdvd
      have hdvd_p : p ∣ (i + 1) * (lcmUpTo n / p ^ (k - 1)) :=
        (Nat.mul_dvd_mul_iff_right (pow_pos hp.pos _)).mp hdvd
      rcases hp.dvd_mul.mp hdvd_p with hpi | hpM
      · have hp_le : p ≤ i + 1 := Nat.le_of_dvd (Nat.succ_pos i) hpi
        omega
      · exact not_prime_dvd_M hp hk hnp hndvd hpM
    exact lt_of_le_of_ne (Nat.div_mul_le_self _ _) fun heq ↦
      hndvd_pk ⟨j, by rw [← heq, mul_comm]⟩
  · simpa [j, Nat.succ_mul] using Nat.lt_div_mul_add hpk_pos

/-! ### 3. Single-log bridges, bridge piers, and uniqueness -/

/-- Boundary characterization of `IsLeftSingleLogBridge` when `3 < n` and `n + 1 = p ^ k`. -/
theorem isLeftSingleLogBridge_iff_boundary {n p k i j : ℕ} (hn : 3 < n) (hnp : n + 1 = p ^ k) :
    IsLeftSingleLogBridge n p k i j ↔
      i + 1 < p ∧ j < lcmUpTo n / p ^ (k - 1) ∧ j * p ^ k = (i + 1) * lcmUpTo n - 1 := by
  constructor
  · intro hl
    obtain ⟨hi, hj, hlo, _⟩ := (isBridge_iff_boundary n p k i j).mp hl.1
    have hcard : (i + 1) * lcmUpTo n - j * p ^ k = 1 :=
      (ncard_pkBlock_inter_nBlock_left hn hnp hl.1).symm.trans hl.2.1
    exact ⟨hi, hj, by omega⟩
  · rintro ⟨hi, hj, hEq⟩
    have hN : 0 < lcmUpTo n := lcmUpTo_pos n
    have hpos : 0 < (i + 1) * lcmUpTo n := Nat.mul_pos (Nat.succ_pos i) hN
    have hpk4 : 4 < p ^ k := four_lt_pow hn hnp
    have hsucc : (j + 1) * p ^ k = j * p ^ k + p ^ k := Nat.succ_mul j _
    have hb : IsBridge n p k i j :=
      (isBridge_iff_boundary n p k i j).mpr ⟨hi, hj, by omega, by omega⟩
    refine ⟨hb, ?_, ?_⟩
    · rw [ncard_pkBlock_inter_nBlock_left hn hnp hb]
      omega
    · rw [ncard_pkBlock_inter_nBlock_right hn hnp hb]
      omega

/-- Boundary characterization of `IsRightSingleLogBridge` when `3 < n` and `n + 1 = p ^ k`. -/
theorem isRightSingleLogBridge_iff_boundary {n p k i j : ℕ} (hn : 3 < n) (hnp : n + 1 = p ^ k) :
    IsRightSingleLogBridge n p k i j ↔
      i + 1 < p ∧ j < lcmUpTo n / p ^ (k - 1) ∧ (j + 1) * p ^ k - 1 = (i + 1) * lcmUpTo n := by
  constructor
  · intro hr
    obtain ⟨hi, hj, _, hhi⟩ := (isBridge_iff_boundary n p k i j).mp hr.1
    have hcard : (j + 1) * p ^ k - (i + 1) * lcmUpTo n = 1 :=
      (ncard_pkBlock_inter_nBlock_right hn hnp hr.1).symm.trans hr.2.2
    exact ⟨hi, hj, by omega⟩
  · rintro ⟨hi, hj, hEq⟩
    have hpk4 : 4 < p ^ k := four_lt_pow hn hnp
    have hsucc : (j + 1) * p ^ k = j * p ^ k + p ^ k := Nat.succ_mul j _
    have hb : IsBridge n p k i j :=
      (isBridge_iff_boundary n p k i j).mpr ⟨hi, hj, by omega, by omega⟩
    refine ⟨hb, ?_, ?_⟩
    · rw [ncard_pkBlock_inter_nBlock_left hn hnp hb]
      omega
    · rw [ncard_pkBlock_inter_nBlock_right hn hnp hb]
      omega

/-- For a left single-log bridge `(i, j)`, `pkBlock n p k j ∩ nBlock n p i` is the singleton
`{x}` with `x.1 = j * p ^ k = (i + 1) * lcmUpTo n - 1`. -/
theorem remark_pan2_4_left {n p k i j : ℕ} (hn : 3 < n) (hnp : n + 1 = p ^ k)
    (hl : IsLeftSingleLogBridge n p k i j) :
    ∃ x : Fin (lcmUpTo n * p),
      pkBlock n p k j ∩ nBlock n p i = {x} ∧
        x.1 = j * p ^ k ∧ x.1 = (i + 1) * lcmUpTo n - 1 := by
  obtain ⟨hi, _, hEq⟩ := (isLeftSingleLogBridge_iff_boundary hn hnp).mp hl
  have hlo : j * p ^ k < (i + 1) * lcmUpTo n :=
    ((isBridge_iff_boundary n p k i j).mp hl.1).2.2.1
  have hlt : j * p ^ k < lcmUpTo n * p := by
    calc j * p ^ k < (i + 1) * lcmUpTo n := hlo
      _ < p * lcmUpTo n := Nat.mul_lt_mul_of_pos_right hi (lcmUpTo_pos n)
      _ = lcmUpTo n * p := mul_comm p _
  let x : Fin (lcmUpTo n * p) := ⟨j * p ^ k, hlt⟩
  refine ⟨x, ?_, rfl, hEq⟩
  rw [pkBlock_inter_nBlock_left_eq hn hnp hl.1]
  ext y
  simp only [Set.mem_singleton_iff, Fin.ext_iff]
  change (j * p ^ k ≤ y.1 ∧ y.1 < (i + 1) * lcmUpTo n) ↔ y.1 = j * p ^ k
  omega

/-- For a right single-log bridge `(i, j)`, `pkBlock n p k j ∩ nBlock n p (i + 1)` is the
singleton `{x}` with `x.1 = (j + 1) * p ^ k - 1 = (i + 1) * lcmUpTo n`. -/
theorem remark_pan2_4_right {n p k i j : ℕ} (hn : 3 < n) (hnp : n + 1 = p ^ k)
    (hr : IsRightSingleLogBridge n p k i j) :
    ∃ x : Fin (lcmUpTo n * p),
      pkBlock n p k j ∩ nBlock n p (i + 1) = {x} ∧
        x.1 = (j + 1) * p ^ k - 1 ∧ x.1 = (i + 1) * lcmUpTo n := by
  obtain ⟨hi, _, hEq⟩ := (isRightSingleLogBridge_iff_boundary hn hnp).mp hr
  have hhi : (i + 1) * lcmUpTo n < (j + 1) * p ^ k :=
    ((isBridge_iff_boundary n p k i j).mp hr.1).2.2.2
  have hlt : (i + 1) * lcmUpTo n < lcmUpTo n * p :=
    (Nat.mul_lt_mul_of_pos_right hi (lcmUpTo_pos n)).trans_eq (mul_comm p _)
  let x : Fin (lcmUpTo n * p) := ⟨(i + 1) * lcmUpTo n, hlt⟩
  refine ⟨x, ?_, hEq.symm, rfl⟩
  rw [pkBlock_inter_nBlock_right_eq hn hnp hr.1]
  ext y
  simp only [Set.mem_singleton_iff, Fin.ext_iff]
  change ((i + 1) * lcmUpTo n ≤ y.1 ∧ y.1 < (j + 1) * p ^ k) ↔ y.1 = (i + 1) * lcmUpTo n
  omega

/-- Explicit boundary characterization of `IsLeftSingleBridgePier` when `3 < n` and
`n + 1 = p ^ k`. -/
theorem isLeftSingleBridgePier_iff {n p k : ℕ} (hn : 3 < n) (hnp : n + 1 = p ^ k)
    (x : Fin (lcmUpTo n * p)) :
    IsLeftSingleBridgePier n p k x ↔
      ∃ i j : ℕ, i + 1 < p ∧ j < lcmUpTo n / p ^ (k - 1) ∧
        x.1 = j * p ^ k ∧ x.1 = (i + 1) * lcmUpTo n - 1 := by
  rw [isLeftSingleBridgePier_iff_exists]
  constructor
  · rintro ⟨i, j, hl, hx⟩
    obtain ⟨z, hzset, hzj, hzi⟩ := remark_pan2_4_left hn hnp hl
    rw [hzset, Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨i, j, hl.1.1, hl.1.2.1, hzj, hzi⟩
  · rintro ⟨i, j, hi, hj, hxj, hxi⟩
    have hl : IsLeftSingleLogBridge n p k i j :=
      (isLeftSingleLogBridge_iff_boundary hn hnp).mpr ⟨hi, hj, hxj.symm.trans hxi⟩
    obtain ⟨z, hzset, hzj, _⟩ := remark_pan2_4_left hn hnp hl
    have hxz : x = z := Fin.ext (hxj.trans hzj.symm)
    refine ⟨i, j, hl, ?_⟩
    rw [hzset, Set.mem_singleton_iff]
    exact hxz

/-- Divisibility characterization of `IsLeftSingleBridgePier` when `3 < n`, `p` is prime,
`1 ≤ k`, and `n + 1 = p ^ k`. -/
theorem isLeftSingleBridgePier_iff_dvd {n p k : ℕ} (hn : 3 < n) (hp : p.Prime)
    (hk : 1 ≤ k) (hnp : n + 1 = p ^ k) (x : Fin (lcmUpTo n * p)) :
    IsLeftSingleBridgePier n p k x ↔
      ∃ i : ℕ, i + 1 < p ∧
        x.1 = (i + 1) * lcmUpTo n - 1 ∧ p ^ k ∣ (i + 1) * lcmUpTo n - 1 := by
  rw [isLeftSingleBridgePier_iff hn hnp x]
  constructor
  · rintro ⟨i, j, hi, _, hxj, hxi⟩
    exact ⟨i, hi, hxi, ⟨j, by rw [← hxi, hxj, mul_comm]⟩⟩
  · rintro ⟨i, hi, hxi, ⟨j, hdiv⟩⟩
    have hlt : j * p ^ k < (lcmUpTo n / p ^ (k - 1)) * p ^ k := by
      calc j * p ^ k = (i + 1) * lcmUpTo n - 1 := by rw [hdiv, mul_comm]
        _ < (i + 1) * lcmUpTo n :=
          Nat.sub_lt (Nat.mul_pos (Nat.succ_pos i) (lcmUpTo_pos n)) one_pos
        _ < p * lcmUpTo n := Nat.mul_lt_mul_of_pos_right hi (lcmUpTo_pos n)
        _ = lcmUpTo n * p := mul_comm p _
        _ = (lcmUpTo n / p ^ (k - 1)) * p ^ k := (lcmUpTo_mul_prime_eq hp hk hnp).symm
    exact ⟨i, j, hi, Nat.lt_of_mul_lt_mul_right hlt, by rw [hxi, hdiv, mul_comm], hxi⟩

/-- Explicit boundary characterization of `IsRightSingleBridgePier` when `3 < n` and
`n + 1 = p ^ k`. -/
theorem isRightSingleBridgePier_iff {n p k : ℕ} (hn : 3 < n) (hnp : n + 1 = p ^ k)
    (x : Fin (lcmUpTo n * p)) :
    IsRightSingleBridgePier n p k x ↔
      ∃ i j : ℕ, i + 1 < p ∧ j < lcmUpTo n / p ^ (k - 1) ∧
        x.1 = (j + 1) * p ^ k - 1 ∧ x.1 = (i + 1) * lcmUpTo n := by
  rw [isRightSingleBridgePier_iff_exists]
  constructor
  · rintro ⟨i, j, hr, hx⟩
    obtain ⟨z, hzset, hzj, hzi⟩ := remark_pan2_4_right hn hnp hr
    rw [hzset, Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨i, j, hr.1.1, hr.1.2.1, hzj, hzi⟩
  · rintro ⟨i, j, hi, hj, hxj, hxi⟩
    have hr : IsRightSingleLogBridge n p k i j :=
      (isRightSingleLogBridge_iff_boundary hn hnp).mpr ⟨hi, hj, hxj.symm.trans hxi⟩
    obtain ⟨z, hzset, _, hzi⟩ := remark_pan2_4_right hn hnp hr
    have hxz : x = z := Fin.ext (hxi.trans hzi.symm)
    refine ⟨i, j, hr, ?_⟩
    rw [hzset, Set.mem_singleton_iff]
    exact hxz

private lemma bridge_indices_eq_of_ordered {n p k i j i' j' : ℕ} (hp : p.Prime)
    (hk : 1 ≤ k) (hnp : n + 1 = p ^ k) (hndvd : ¬ (n + 1) ∣ lcmUpTo n)
    (hi' : i' < p) (hle : i ≤ i')
    (hEq : (i + 1) * lcmUpTo n + (j' + 1) * p ^ k = (i' + 1) * lcmUpTo n + (j + 1) * p ^ k) :
    i = i' ∧ j = j' := by
  have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
  have hpk1_pos : 0 < p ^ (k - 1) := pow_pos hp.pos (k - 1)
  have hjle : j ≤ j' := by
    have hmul : j * p ^ k < (j' + 1) * p ^ k := by
      have : (i + 1) * lcmUpTo n ≤ (i' + 1) * lcmUpTo n :=
        Nat.mul_le_mul_right _ (Nat.succ_le_succ hle)
      have hsuccj : (j + 1) * p ^ k = j * p ^ k + p ^ k := Nat.succ_mul j _
      omega
    exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right hmul)
  have hdiff : (i' - i) * lcmUpTo n = (j' - j) * p ^ k := by
    rw [Nat.sub_mul, Nat.sub_mul]
    have h1 : i * lcmUpTo n + lcmUpTo n = (i + 1) * lcmUpTo n := (Nat.succ_mul i _).symm
    have h2 : i' * lcmUpTo n + lcmUpTo n = (i' + 1) * lcmUpTo n := (Nat.succ_mul i' _).symm
    have h3 : j * p ^ k + p ^ k = (j + 1) * p ^ k := (Nat.succ_mul j _).symm
    have h4 : j' * p ^ k + p ^ k = (j' + 1) * p ^ k := (Nat.succ_mul j' _).symm
    have hN : i * lcmUpTo n ≤ i' * lcmUpTo n := Nat.mul_le_mul_right _ hle
    have hP : j * p ^ k ≤ j' * p ^ k := Nat.mul_le_mul_right _ hjle
    omega
  have hpow : p ^ k = p * p ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  have hN : lcmUpTo n = (lcmUpTo n / p ^ (k - 1)) * p ^ (k - 1) :=
    (lcmUpTo_eq_div_mul_pow_pred hp hk hnp).symm
  rw [hN, hpow, ← mul_assoc, ← mul_assoc] at hdiff
  have hM : (i' - i) * (lcmUpTo n / p ^ (k - 1)) = (j' - j) * p :=
    Nat.eq_of_mul_eq_mul_right hpk1_pos hdiff
  have hcop : Nat.Coprime p (lcmUpTo n / p ^ (k - 1)) := coprime_prime_M hp hk hnp hndvd
  have hpdvd : p ∣ i' - i := hcop.dvd_of_dvd_mul_right ⟨j' - j, by rw [hM, mul_comm]⟩
  have hdiff_zero : i' - i = 0 := by
    rcases Nat.eq_zero_or_pos (i' - i) with h0 | hpos
    · exact h0
    · exfalso
      have hle_p : p ≤ i' - i := Nat.le_of_dvd hpos hpdvd
      omega
  have hii' : i = i' := by omega
  subst hii'
  simp only [Nat.sub_self, zero_mul] at hM
  rcases Nat.mul_eq_zero.mp hM.symm with hj0 | hp0
  · exact ⟨rfl, by omega⟩
  · exact absurd hp0 hp.ne_zero

private lemma bridge_indices_eq {n p k i j i' j' : ℕ} (hp : p.Prime)
    (hk : 1 ≤ k) (hnp : n + 1 = p ^ k) (hndvd : ¬ (n + 1) ∣ lcmUpTo n)
    (hi : i < p) (hi' : i' < p)
    (hEq : (i + 1) * lcmUpTo n + (j' + 1) * p ^ k = (i' + 1) * lcmUpTo n + (j + 1) * p ^ k) :
    i = i' ∧ j = j' := by
  rcases le_total i i' with hle | hle
  · exact bridge_indices_eq_of_ordered hp hk hnp hndvd hi' hle hEq
  · obtain ⟨hi_eq, hj_eq⟩ := bridge_indices_eq_of_ordered hp hk hnp hndvd hi hle hEq.symm
    exact ⟨hi_eq.symm, hj_eq.symm⟩

/-- Uniqueness of left single-log bridges: there is at most one pair `(i, j)` satisfying
`IsLeftSingleLogBridge n p k i j` when `3 < n`, `p` is prime, `1 ≤ k`, `n + 1 = p ^ k`, and
`¬ (n + 1) ∣ lcmUpTo n`. -/
theorem prop_pan2_5_left {n p k i j i' j' : ℕ} (hn : 3 < n) (hp : p.Prime)
    (hk : 1 ≤ k) (hnp : n + 1 = p ^ k) (hndvd : ¬ (n + 1) ∣ lcmUpTo n)
    (h₁ : IsLeftSingleLogBridge n p k i j) (h₂ : IsLeftSingleLogBridge n p k i' j') :
    i = i' ∧ j = j' := by
  obtain ⟨hi, _, hEq₁⟩ := (isLeftSingleLogBridge_iff_boundary hn hnp).mp h₁
  obtain ⟨hi', _, hEq₂⟩ := (isLeftSingleLogBridge_iff_boundary hn hnp).mp h₂
  have h1 : 1 ≤ (i + 1) * lcmUpTo n := Nat.mul_pos (Nat.succ_pos i) (lcmUpTo_pos n)
  have h2 : 1 ≤ (i' + 1) * lcmUpTo n := Nat.mul_pos (Nat.succ_pos i') (lcmUpTo_pos n)
  have hsucc₁ : (j + 1) * p ^ k = j * p ^ k + p ^ k := Nat.succ_mul j _
  have hsucc₂ : (j' + 1) * p ^ k = j' * p ^ k + p ^ k := Nat.succ_mul j' _
  exact bridge_indices_eq hp hk hnp hndvd (by omega) (by omega) (by omega)

/-- Uniqueness of right single-log bridges: there is at most one pair `(i, j)` satisfying
`IsRightSingleLogBridge n p k i j` when `3 < n`, `p` is prime, `1 ≤ k`, `n + 1 = p ^ k`, and
`¬ (n + 1) ∣ lcmUpTo n`. -/
theorem prop_pan2_5_right {n p k i j i' j' : ℕ} (hn : 3 < n) (hp : p.Prime)
    (hk : 1 ≤ k) (hnp : n + 1 = p ^ k) (hndvd : ¬ (n + 1) ∣ lcmUpTo n)
    (h₁ : IsRightSingleLogBridge n p k i j) (h₂ : IsRightSingleLogBridge n p k i' j') :
    i = i' ∧ j = j' := by
  obtain ⟨hi, _, hEq₁⟩ := (isRightSingleLogBridge_iff_boundary hn hnp).mp h₁
  obtain ⟨hi', _, hEq₂⟩ := (isRightSingleLogBridge_iff_boundary hn hnp).mp h₂
  have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
  have h1 : 1 ≤ (j + 1) * p ^ k := Nat.mul_pos (Nat.succ_pos j) hpk_pos
  have h2 : 1 ≤ (j' + 1) * p ^ k := Nat.mul_pos (Nat.succ_pos j') hpk_pos
  exact bridge_indices_eq hp hk hnp hndvd (by omega) (by omega) (by omega)

/-- There is at most one left single bridge pier in `Fin (lcmUpTo n * p)`. -/
theorem at_most_one_isLeftSingleBridgePier {n p k : ℕ} (hn : 3 < n) (hp : p.Prime)
    (hk : 1 ≤ k) (hnp : n + 1 = p ^ k) (hndvd : ¬ (n + 1) ∣ lcmUpTo n)
    {x y : Fin (lcmUpTo n * p)}
    (hx : IsLeftSingleBridgePier n p k x) (hy : IsLeftSingleBridgePier n p k y) :
    x = y := by
  obtain ⟨i, j, hl₁, hxmem⟩ := (isLeftSingleBridgePier_iff_exists n p k x).mp hx
  obtain ⟨i', j', hl₂, hymem⟩ := (isLeftSingleBridgePier_iff_exists n p k y).mp hy
  obtain ⟨rfl, rfl⟩ := prop_pan2_5_left hn hp hk hnp hndvd hl₁ hl₂
  obtain ⟨z, hzset, _⟩ := remark_pan2_4_left hn hnp hl₁
  rw [hzset] at hxmem hymem
  exact hxmem.trans hymem.symm

/-- There is at most one right single bridge pier in `Fin (lcmUpTo n * p)`. -/
theorem at_most_one_isRightSingleBridgePier {n p k : ℕ} (hn : 3 < n) (hp : p.Prime)
    (hk : 1 ≤ k) (hnp : n + 1 = p ^ k) (hndvd : ¬ (n + 1) ∣ lcmUpTo n)
    {x y : Fin (lcmUpTo n * p)}
    (hx : IsRightSingleBridgePier n p k x) (hy : IsRightSingleBridgePier n p k y) :
    x = y := by
  obtain ⟨i, j, hr₁, hxmem⟩ := (isRightSingleBridgePier_iff_exists n p k x).mp hx
  obtain ⟨i', j', hr₂, hymem⟩ := (isRightSingleBridgePier_iff_exists n p k y).mp hy
  obtain ⟨rfl, rfl⟩ := prop_pan2_5_right hn hp hk hnp hndvd hr₁ hr₂
  obtain ⟨z, hzset, _⟩ := remark_pan2_4_right hn hnp hr₁
  rw [hzset] at hxmem hymem
  exact hxmem.trans hymem.symm

/-! ### 4. Bridge-mediated transitivity and pretransitivity of `ctPrefixN ⊔ ctPrefixPk` -/

/-- **Generalized bridge-transitivity theorem**: if a subgroup `H ≤ Perm (Fin (lcmUpTo n * p))`
acts transitively on each `nBlock n p i ∩ S` (`i < p`) and on each `pkBlock n p k j ∩ S`
(`j < lcmUpTo n / p ^ (k - 1)`), and every adjacent pair
`(nBlock n p i ∩ S, nBlock n p (i + 1) ∩ S)` (`i + 1 < p`) is connected by some `pkBlock n p k j`
intersecting both in `S`, then `H` acts transitively on `S`. -/
theorem isPretransitive_of_block_bridges {n p k : ℕ}
    (H : Subgroup (Perm (Fin (lcmUpTo n * p))))
    (S : Set (Fin (lcmUpTo n * p)))
    (hnBlock : ∀ i < p,
      ∀ x ∈ nBlock n p i ∩ S, ∀ y ∈ nBlock n p i ∩ S, ∃ h ∈ H, h x = y)
    (hpkBlock : ∀ j < lcmUpTo n / p ^ (k - 1),
      ∀ x ∈ pkBlock n p k j ∩ S, ∀ y ∈ pkBlock n p k j ∩ S, ∃ h ∈ H, h x = y)
    (hbridge : ∀ i, i + 1 < p →
      ∃ j < lcmUpTo n / p ^ (k - 1),
        (pkBlock n p k j ∩ nBlock n p i ∩ S).Nonempty ∧
        (pkBlock n p k j ∩ nBlock n p (i + 1) ∩ S).Nonempty) :
    ∀ x ∈ S, ∀ y ∈ S, ∃ h ∈ H, h x = y := by
  have hadj : ∀ i, i + 1 < p →
      ∀ x ∈ nBlock n p i ∩ S, ∀ y ∈ nBlock n p (i + 1) ∩ S, ∃ h ∈ H, h x = y := by
    intro i hi x hx y hy
    obtain ⟨j, hjM, ⟨a, ⟨hapk, han⟩, haS⟩, ⟨b, ⟨hbpk, hbn⟩, hbS⟩⟩ := hbridge i hi
    obtain ⟨h₁, hh₁, h₁x⟩ := hnBlock i (by omega) x hx a ⟨han, haS⟩
    obtain ⟨h₂, hh₂, h₂a⟩ := hpkBlock j hjM a ⟨hapk, haS⟩ b ⟨hbpk, hbS⟩
    obtain ⟨h₃, hh₃, h₃b⟩ := hnBlock (i + 1) hi b ⟨hbn, hbS⟩ y hy
    refine ⟨h₃ * h₂ * h₁, H.mul_mem (H.mul_mem hh₃ hh₂) hh₁, ?_⟩
    simp only [Perm.mul_apply, h₁x, h₂a, h₃b]
  have hwalk : ∀ d : ℕ, ∀ i₁ i₂ : ℕ, i₂ < p → i₁ ≤ i₂ → i₂ - i₁ = d →
      ∀ x ∈ nBlock n p i₁ ∩ S, ∀ y ∈ nBlock n p i₂ ∩ S, ∃ h ∈ H, h x = y := by
    intro d
    induction d with
    | zero =>
      intro i₁ i₂ hi₂ hle hd x hx y hy
      have heq : i₁ = i₂ := by omega
      subst heq
      exact hnBlock i₁ hi₂ x hx y hy
    | succ d ih =>
      intro i₁ i₂ hi₂ hle hd x hx y hy
      obtain ⟨j, _, _, ⟨b, ⟨_, hbn⟩, hbS⟩⟩ := hbridge i₁ (by omega)
      obtain ⟨h₁, hh₁, h₁x⟩ := hadj i₁ (by omega) x hx b ⟨hbn, hbS⟩
      obtain ⟨h₂, hh₂, h₂b⟩ := ih (i₁ + 1) i₂ hi₂ (by omega) (by omega) b ⟨hbn, hbS⟩ y hy
      refine ⟨h₂ * h₁, H.mul_mem hh₂ hh₁, ?_⟩
      simp only [Perm.mul_apply, h₁x, h₂b]
  intro x hxS y hyS
  obtain ⟨hix, hxn⟩ := mem_nBlock_div x
  obtain ⟨hiy, hyn⟩ := mem_nBlock_div y
  rcases le_total (x.1 / lcmUpTo n) (y.1 / lcmUpTo n) with hle | hle
  · exact hwalk _ _ _ hiy hle rfl x ⟨hxn, hxS⟩ y ⟨hyn, hyS⟩
  · obtain ⟨h, hh, hyx⟩ := hwalk _ _ _ hix hle rfl y ⟨hyn, hyS⟩ x ⟨hxn, hxS⟩
    exact ⟨h⁻¹, H.inv_mem hh, (Equiv.symm_apply_eq h).mpr hyx.symm⟩

/-- `SubMulAction` formulation of `isPretransitive_of_block_bridges`: when `S` is a
`SubMulAction H (Fin (lcmUpTo n * p))` satisfying the block and bridge hypotheses, `H` acts
pretransitively on `S`. -/
theorem isPretransitive_subMulAction_of_block_bridges {n p k : ℕ}
    (H : Subgroup (Perm (Fin (lcmUpTo n * p))))
    (S : SubMulAction H (Fin (lcmUpTo n * p)))
    (hnBlock : ∀ i < p,
      ∀ x ∈ nBlock n p i ∩ (S : Set (Fin (lcmUpTo n * p))),
      ∀ y ∈ nBlock n p i ∩ (S : Set (Fin (lcmUpTo n * p))), ∃ h ∈ H, h x = y)
    (hpkBlock : ∀ j < lcmUpTo n / p ^ (k - 1),
      ∀ x ∈ pkBlock n p k j ∩ (S : Set (Fin (lcmUpTo n * p))),
      ∀ y ∈ pkBlock n p k j ∩ (S : Set (Fin (lcmUpTo n * p))), ∃ h ∈ H, h x = y)
    (hbridge : ∀ i, i + 1 < p →
      ∃ j < lcmUpTo n / p ^ (k - 1),
        (pkBlock n p k j ∩ nBlock n p i ∩ (S : Set (Fin (lcmUpTo n * p)))).Nonempty ∧
        (pkBlock n p k j ∩ nBlock n p (i + 1) ∩ (S : Set (Fin (lcmUpTo n * p)))).Nonempty) :
    MulAction.IsPretransitive H S := by
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨h, hh, hxy⟩ := isPretransitive_of_block_bridges H (S : Set _)
    hnBlock hpkBlock hbridge x.1 x.2 y.1 y.2
  exact ⟨⟨h, hh⟩, Subtype.ext hxy⟩

/-- The join of `ctPrefixN n p hp.pos` and `ctPrefixPk n p k hk` acts pretransitively on
`Fin (lcmUpTo n * p)` when `p` is prime, `1 ≤ k`, `n + 1 = p ^ k`, and
`¬ (n + 1) ∣ lcmUpTo n`. -/
theorem lemma_pan2_6 {n p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hnp : n + 1 = p ^ k)
    (hndvd : ¬ (n + 1) ∣ lcmUpTo n) :
    MulAction.IsPretransitive
      ↥(ctPrefixN n p hp.pos ⊔
        ctPrefixPk n p k hk (pow_pred_dvd_lcmUpTo hp hk hnp)
          (pos_div_pow_pred (pow_pred_dvd_lcmUpTo hp hk hnp)))
      (Fin (lcmUpTo n * p)) := by
  have hdvd := pow_pred_dvd_lcmUpTo hp hk hnp
  have hM := pos_div_pow_pred hdvd
  let G : Subgroup (Perm (Fin (lcmUpTo n * p))) :=
    ctPrefixN n p hp.pos ⊔ ctPrefixPk n p k hk hdvd hM
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨h, hh, hxy⟩ := isPretransitive_of_block_bridges G _root_.Set.univ
    (fun i _ x hx y hy ↦ by
      obtain ⟨g, hg, hgx, _⟩ := ctPrefixN_block_transitive hp.pos hx.1 hy.1
      exact ⟨g, (le_sup_left : _ ≤ G) hg, hgx⟩)
    (fun j _ x hx y hy ↦ by
      obtain ⟨g, hg, hgx, _⟩ := ctPrefixPk_block_transitive hk hdvd hM hx.1 hy.1
      exact ⟨g, (le_sup_right : _ ≤ G) hg, hgx⟩)
    (fun i hi ↦ by
      obtain ⟨j, hb⟩ := exists_isBridge hp hk hnp hndvd hi
      exact ⟨j, hb.2.1, by simpa only [Set.inter_univ] using hb.2.2.1,
        by simpa only [Set.inter_univ] using hb.2.2.2⟩)
    x (_root_.Set.mem_univ x) y (_root_.Set.mem_univ y)
  exact ⟨⟨h, hh⟩, hxy⟩

end Papers.arxiv_2604_12553
