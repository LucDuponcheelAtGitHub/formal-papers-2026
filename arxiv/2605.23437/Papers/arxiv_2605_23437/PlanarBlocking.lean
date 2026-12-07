module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Benedek Kovács,
"A superlinear improvement on line-free sets in $\mathbb{F}_p^3$", arXiv:2605.23437 (v2),
https://arxiv.org/abs/2605.23437. Original paper copyright (c) 2026 Benedek Kovács, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Combinatorics.Design.AffineBlocking.LineFree
public import Mathlib.Analysis.Real.Sqrt

/-!
# Planar Blocking Sets in $\mathbb{F}_p^2$ (`arXiv:2605.23437v2`, Section 2)

This module formalizes the planar geometry and blocking-set constructions from Section 2 of
Benedek Kovács, *"A superlinear improvement on line-free sets in $\mathbb{F}_p^3$"*
(`arXiv:2605.23437v2`):

1. **Residue intervals, arithmetic step sets, planar boxes, and the standard square**:
   integer intervals `[a, b]` mapped into `ZMod p` (`zmodInterval`), multiples
   `{0, r, 2r, ..., sr}` in `ZMod p` (`zmodStepSet`), `2`-dimensional Cartesian
   products in `Fin 2 → α` (`planarProd`), and the standard square
   `[0, p - 2]^2 ⊆ (ZMod p)^2` (`standardSquare`) together with its line-freeness,
   cardinality `(p - 1)^2`, and complementary `1`-blocking set of size `2p - 1`.
2. **Observation 2.1**: the parallel-line `1`-blocking criterion
   in `Fin 2 → ZMod p` (`isBlockingSet_one_zmod_two_of_parallel`), the `2p - 1`
   cardinality formula under unique intersections with parallel lines
   (`card_eq_two_mul_sub_one_of_unique_parallel_inter`), and the main-diagonal
   difference criterion (`isBlockingSet_of_planarMainDiag_and_sub_surj`).
3. **Lemma 2.2**: the parameterized family of planar `1`-blocking sets
   formed by taking the union of the main diagonal `{(x, x) : x ∈ ZMod p}` and the grid
   `[t, t + r - 1] × {0, r, 2r, ..., sr, p - 1}` for `r = ⌊√p⌋`, `s = ⌊(p - 2) / r⌋`, and
   `0 ≤ t ≤ p - r` (`diagonalGridBlockingFinset`,
   `isBlockingSet_diagonalGridBlockingFinset`,
   `isBlockingSet_diagonalGrid_realFloor`).

## Main declarations

- `Papers.arxiv_2605_23437.zmodInterval`, `Papers.arxiv_2605_23437.zmodStepSet`,
  `Papers.arxiv_2605_23437.planarProd`, `Papers.arxiv_2605_23437.standardSquare`:
  residue intervals, step sets, Cartesian grids, and the standard square `[0, p - 2]^2` in
  `Fin 2 → ZMod p`.
- `Papers.arxiv_2605_23437.isLineFree_standardSquare`,
  `Papers.arxiv_2605_23437.card_standardSquare`,
  `Papers.arxiv_2605_23437.isBlockingSet_compl_standardSquare`,
  `Papers.arxiv_2605_23437.card_compl_standardSquare`: line-freeness and complementary
  `1`-blocking properties of the standard square.
- `Papers.arxiv_2605_23437.isBlockingSet_one_zmod_two_of_parallel`,
  `Papers.arxiv_2605_23437.card_eq_two_mul_sub_one_of_unique_parallel_inter`,
  `Papers.arxiv_2605_23437.planarMainDiag`, `Papers.arxiv_2605_23437.planarMainDiagLine`,
  `Papers.arxiv_2605_23437.isBlockingSet_of_planarMainDiag_and_sub_surj`: Observation 2.1 and
  its main-diagonal specialization.
- `Papers.arxiv_2605_23437.diagonalGridBlockingFinset`,
  `Papers.arxiv_2605_23437.isBlockingSet_diagonalGridBlockingFinset`,
  `Papers.arxiv_2605_23437.isBlockingSet_diagonalGrid_realFloor`: Lemma 2.2 in both
  `Nat.sqrt` and real-floor formulations.

## Source correspondence

- `main.tex` (`arXiv:2605.23437v2`):
  - Section 2 setup (lines 98, 109): `zmodInterval`, `zmodStepSet`, `planarProd`,
    `standardSquare`, `mem_standardSquare_iff_zmodInterval`, `isLineFree_standardSquare`,
    `card_standardSquare`, `isBlockingSet_compl_standardSquare`, `card_compl_standardSquare`.
  - Observation 2.1 (`\label{obs:planarblocking}`, lines 102–109):
    `isBlockingSet_one_zmod_two_of_parallel`,
    `card_eq_two_mul_sub_one_of_unique_parallel_inter`, `planarMainDiag`, `planarMainDiagLine`,
    `isBlockingSet_of_planarMainDiag_and_sub_surj`.
  - Lemma 2.2 (`\label{lem:blocking}`, lines 113–122): `diagonalGridBlockingFinset`,
    `isBlockingSet_diagonalGridBlockingFinset`, `isBlockingSet_diagonalGrid_realFloor`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Affine

namespace Papers.arxiv_2605_23437

open PaperLib.AffineBlocking

/-! ### 1. Residue intervals, multiples grids, planar boxes, and the standard square -/

section SetupAndStandardSquare

/-- The image in `ZMod p` of the integer interval `[a, b] = {a, a + 1, ..., b}`. -/
def zmodInterval (p a b : ℕ) : Finset (ZMod p) :=
  (Finset.Icc a b).image (Nat.cast : ℕ → ZMod p)

/-- Definitional unfolding of `Papers.arxiv_2605_23437.zmodInterval`. -/
theorem zmodInterval_def (p a b : ℕ) :
    zmodInterval p a b = (Finset.Icc a b).image (Nat.cast : ℕ → ZMod p) :=
  rfl

/-- Membership characterization for `Papers.arxiv_2605_23437.zmodInterval`. -/
@[simp, grind =]
theorem mem_zmodInterval_iff {p a b : ℕ} {x : ZMod p} :
    x ∈ zmodInterval p a b ↔ ∃ k : ℕ, a ≤ k ∧ k ≤ b ∧ (k : ZMod p) = x := by
  simp [zmodInterval_def, and_assoc]

/-- For `a ≤ k ≤ b`, the residue `(k : ZMod p)` lies in `zmodInterval p a b`. -/
theorem natCast_mem_zmodInterval {p a b k : ℕ} (hak : a ≤ k) (hkb : k ≤ b) :
    (k : ZMod p) ∈ zmodInterval p a b :=
  mem_zmodInterval_iff.mpr ⟨k, hak, hkb, rfl⟩

/-- Monotonicity of `zmodInterval` under widening the endpoint bounds. -/
theorem zmodInterval_mono {p a₁ b₁ a₂ b₂ : ℕ} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    zmodInterval p a₁ b₁ ⊆ zmodInterval p a₂ b₂ :=
  Finset.image_subset_image (Finset.Icc_subset_Icc ha hb)

/-- When `b < p`, `x ∈ zmodInterval p a b` holds iff the canonical representative `x.val`
satisfies `a ≤ x.val ≤ b`. -/
theorem mem_zmodInterval_iff_val {p a b : ℕ} (hb : b < p) {x : ZMod p} :
    x ∈ zmodInterval p a b ↔ a ≤ x.val ∧ x.val ≤ b := by
  have hp : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le b) hb
  have _ : NeZero p := ⟨hp.ne'⟩
  rw [mem_zmodInterval_iff]
  constructor
  · rintro ⟨k, hak, hkb, rfl⟩
    rw [ZMod.val_natCast_of_lt (lt_of_le_of_lt hkb hb)]
    exact ⟨hak, hkb⟩
  · rintro ⟨hak, hkb⟩
    exact ⟨x.val, hak, hkb, ZMod.natCast_zmod_val x⟩

/-- Exact cardinality of `zmodInterval p a b` when `b < p` (equal to `b + 1 - a` when `a ≤ b`
and `0` when `b < a`). -/
theorem card_zmodInterval {p a b : ℕ} (hb : b < p) :
    (zmodInterval p a b).card = b + 1 - a := by
  have hp : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le b) hb
  have _ : NeZero p := ⟨hp.ne'⟩
  rw [zmodInterval_def, Finset.card_image_of_injOn, Nat.card_Icc]
  intro k₁ hk₁ k₂ hk₂ heq
  rw [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
  have hv₁ : ((k₁ : ZMod p)).val = k₁ := ZMod.val_natCast_of_lt (lt_of_le_of_lt hk₁.2 hb)
  have hv₂ : ((k₂ : ZMod p)).val = k₂ := ZMod.val_natCast_of_lt (lt_of_le_of_lt hk₂.2 hb)
  exact hv₁.symm.trans ((congrArg ZMod.val heq).trans hv₂)

private theorem natCast_pred_eq_neg_one {p : ℕ} (hp : 1 ≤ p) :
    ((p - 1 : ℕ) : ZMod p) = -1 := by
  rw [eq_neg_iff_add_eq_zero]
  calc
    ((p - 1 : ℕ) : ZMod p) + 1 = ((p - 1 + 1 : ℕ) : ZMod p) := by push_cast; ring
    _ = (p : ZMod p) := by rw [Nat.sub_add_cancel hp]
    _ = 0 := ZMod.natCast_self p

/-- The arithmetic step set `{0, r, 2r, ..., sr}` inside `ZMod p`. -/
def zmodStepSet (p r s : ℕ) : Finset (ZMod p) :=
  (Finset.Icc 0 s).image fun c : ℕ ↦ ((c * r : ℕ) : ZMod p)

/-- Definitional unfolding of `Papers.arxiv_2605_23437.zmodStepSet`. -/
theorem zmodStepSet_def (p r s : ℕ) :
    zmodStepSet p r s = (Finset.Icc 0 s).image fun c : ℕ ↦ ((c * r : ℕ) : ZMod p) :=
  rfl

/-- Membership characterization for `Papers.arxiv_2605_23437.zmodStepSet`. -/
@[simp, grind =]
theorem mem_zmodStepSet_iff {p r s : ℕ} {x : ZMod p} :
    x ∈ zmodStepSet p r s ↔ ∃ c : ℕ, c ≤ s ∧ ((c * r : ℕ) : ZMod p) = x := by
  simp [zmodStepSet_def]

/-- For `c ≤ s`, `((c * r : ℕ) : ZMod p)` belongs to `zmodStepSet p r s`. -/
theorem natCast_mul_mem_zmodStepSet {p r s c : ℕ} (hc : c ≤ s) :
    ((c * r : ℕ) : ZMod p) ∈ zmodStepSet p r s :=
  mem_zmodStepSet_iff.mpr ⟨c, hc, rfl⟩

/-- When `0 < r` and `s * r < p`, membership in `zmodStepSet p r s` is equivalent to `r ∣ x.val`
and `x.val ≤ s * r`. -/
theorem mem_zmodStepSet_iff_val {p r s : ℕ} (hr : 0 < r) (hsr : s * r < p) {x : ZMod p} :
    x ∈ zmodStepSet p r s ↔ r ∣ x.val ∧ x.val ≤ s * r := by
  have hp : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le _) hsr
  have _ : NeZero p := ⟨hp.ne'⟩
  rw [mem_zmodStepSet_iff]
  constructor
  · rintro ⟨c, hc, rfl⟩
    have hcr : c * r ≤ s * r := Nat.mul_le_mul_right r hc
    rw [ZMod.val_natCast_of_lt (lt_of_le_of_lt hcr hsr)]
    exact ⟨⟨c, mul_comm c r⟩, hcr⟩
  · rintro ⟨⟨c, hval⟩, hle⟩
    have hcr : c * r ≤ s * r := by rw [mul_comm, ← hval]; exact hle
    have hc : c ≤ s := Nat.le_of_mul_le_mul_right hcr hr
    refine ⟨c, hc, ?_⟩
    rw [mul_comm, ← hval, ZMod.natCast_zmod_val]

/-- Exact cardinality of `zmodStepSet p r s` when `0 < r` and `s * r < p`. -/
theorem card_zmodStepSet {p r s : ℕ} (hr : 0 < r) (hsr : s * r < p) :
    (zmodStepSet p r s).card = s + 1 := by
  have hp : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le _) hsr
  have _ : NeZero p := ⟨hp.ne'⟩
  rw [zmodStepSet_def, Finset.card_image_of_injOn, Nat.card_Icc, Nat.sub_zero]
  intro c₁ hc₁ c₂ hc₂ heq
  rw [Finset.mem_coe, Finset.mem_Icc] at hc₁ hc₂
  have hv₁ : (((c₁ * r : ℕ) : ZMod p)).val = c₁ * r :=
    ZMod.val_natCast_of_lt (lt_of_le_of_lt (Nat.mul_le_mul_right r hc₁.2) hsr)
  have hv₂ : (((c₂ * r : ℕ) : ZMod p)).val = c₂ * r :=
    ZMod.val_natCast_of_lt (lt_of_le_of_lt (Nat.mul_le_mul_right r hc₂.2) hsr)
  have hmul : c₁ * r = c₂ * r := hv₁.symm.trans ((congrArg ZMod.val heq).trans hv₂)
  exact Nat.eq_of_mul_eq_mul_right hr hmul

/-- When `s * r + 1 < p`, the residue `p - 1` does not belong to `zmodStepSet p r s`. -/
theorem notMem_zmodStepSet_pred {p r s : ℕ} (hsr : s * r + 1 < p) :
    ((p - 1 : ℕ) : ZMod p) ∉ zmodStepSet p r s := by
  have hp : 0 < p := by omega
  have _ : NeZero p := ⟨hp.ne'⟩
  rw [mem_zmodStepSet_iff]
  rintro ⟨c, hc, heq⟩
  have hcr : c * r ≤ s * r := Nat.mul_le_mul_right r hc
  have hv₁ : (((c * r : ℕ) : ZMod p)).val = c * r := ZMod.val_natCast_of_lt (by omega)
  have hv₂ : (((p - 1 : ℕ) : ZMod p)).val = p - 1 := ZMod.val_natCast_of_lt (by omega)
  have hval := congrArg ZMod.val heq
  omega

/-- Cartesian product `A × B` embedded in `Fin 2 → α` as pairs `![x, y]` with `x ∈ A` and
`y ∈ B`. -/
def planarProd {α : Type*} [DecidableEq α] (A B : Finset α) : Finset (Fin 2 → α) :=
  (A ×ˢ B).image fun pq : α × α ↦ ![pq.1, pq.2]

/-- Definitional unfolding of `Papers.arxiv_2605_23437.planarProd`. -/
theorem planarProd_def {α : Type*} [DecidableEq α] (A B : Finset α) :
    planarProd A B = (A ×ˢ B).image fun pq : α × α ↦ ![pq.1, pq.2] :=
  rfl

/-- Membership characterization for `Papers.arxiv_2605_23437.planarProd`. -/
@[simp, grind =]
theorem mem_planarProd_iff {α : Type*} [DecidableEq α] {A B : Finset α} {v : Fin 2 → α} :
    v ∈ planarProd A B ↔ v 0 ∈ A ∧ v 1 ∈ B := by
  rw [planarProd_def, Finset.mem_image]
  constructor
  · rintro ⟨⟨a, b⟩, hab, rfl⟩
    simpa using hab
  · rintro ⟨hv0, hv1⟩
    refine ⟨(v 0, v 1), Finset.mem_product.mpr ⟨hv0, hv1⟩, ?_⟩
    ext i
    fin_cases i <;> rfl

/-- Cardinality of `planarProd A B` equals `A.card * B.card`. -/
@[simp]
theorem card_planarProd {α : Type*} [DecidableEq α] (A B : Finset α) :
    (planarProd A B).card = A.card * B.card := by
  rw [planarProd_def, Finset.card_image_of_injective, Finset.card_product]
  intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
  have h0 : a₁ = a₂ := congrFun heq 0
  have h1 : b₁ = b₂ := congrFun heq 1
  exact Prod.ext h0 h1

/-- Monotonicity of `planarProd` in both factors. -/
theorem planarProd_mono {α : Type*} [DecidableEq α] {A₁ A₂ B₁ B₂ : Finset α} (hA : A₁ ⊆ A₂)
    (hB : B₁ ⊆ B₂) : planarProd A₁ B₁ ⊆ planarProd A₂ B₂ := by
  intro v hv
  rw [mem_planarProd_iff] at hv ⊢
  exact ⟨hA hv.1, hB hv.2⟩

/-- The standard square `[0, p - 2]^2` in `Fin 2 → ZMod p`, defined as the coordinate-avoiding
square excluding `-1` (`= p - 1`) in each coordinate. -/
noncomputable def standardSquare (p : ℕ) [NeZero p] : Finset (Fin 2 → ZMod p) :=
  coordAvoidCubeFinset fun _ : Fin 2 ↦ (-1 : ZMod p)

/-- Definitional unfolding of `Papers.arxiv_2605_23437.standardSquare`. -/
theorem standardSquare_def (p : ℕ) [NeZero p] :
    standardSquare p = coordAvoidCubeFinset fun _ : Fin 2 ↦ (-1 : ZMod p) :=
  rfl

/-- Membership characterization for `Papers.arxiv_2605_23437.standardSquare`. -/
@[simp, grind =]
theorem mem_standardSquare_iff {p : ℕ} [NeZero p] {x : Fin 2 → ZMod p} :
    x ∈ standardSquare p ↔ ∀ j : Fin 2, x j ≠ -1 := by
  rw [standardSquare_def]
  exact mem_coordAvoidCubeFinset_iff

/-- Set coercion of `standardSquare p`. -/
@[simp]
theorem coe_standardSquare (p : ℕ) [NeZero p] :
    (standardSquare p : Set (Fin 2 → ZMod p)) =
      coordAvoidCube fun _ : Fin 2 ↦ (-1 : ZMod p) := by
  simp [standardSquare_def]

/-- For `2 ≤ p`, `standardSquare p` is `[0, p - 2]^2`: a point belongs to `standardSquare p` iff
both coordinates lie in `zmodInterval p 0 (p - 2)`. -/
theorem mem_standardSquare_iff_zmodInterval {p : ℕ} [NeZero p] (hp : 2 ≤ p)
    {x : Fin 2 → ZMod p} :
    x ∈ standardSquare p ↔ ∀ j : Fin 2, x j ∈ zmodInterval p 0 (p - 2) := by
  rw [mem_standardSquare_iff]
  refine forall_congr' fun j ↦ ?_
  rw [mem_zmodInterval_iff_val (by omega), ← natCast_pred_eq_neg_one (by omega)]
  have hj_lt : (x j).val < p := (x j).val_lt
  have hp1_val : (((p - 1 : ℕ) : ZMod p)).val = p - 1 := ZMod.val_natCast_of_lt (by omega)
  constructor
  · intro hne
    have hval_ne : (x j).val ≠ p - 1 := fun hv ↦
      hne (ZMod.val_injective p (hv.trans hp1_val.symm))
    omega
  · rintro ⟨_, hle⟩ heq
    have hv := congrArg ZMod.val heq
    omega

/-- For `2 ≤ p`, `standardSquare p` coincides with `planarProd (zmodInterval p 0 (p - 2))
(zmodInterval p 0 (p - 2))`. -/
theorem standardSquare_eq_planarProd {p : ℕ} [NeZero p] (hp : 2 ≤ p) :
    standardSquare p = planarProd (zmodInterval p 0 (p - 2)) (zmodInterval p 0 (p - 2)) := by
  ext x
  rw [mem_standardSquare_iff_zmodInterval hp, mem_planarProd_iff]
  exact ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ j ↦ by fin_cases j <;> assumption⟩

/-- For prime `p`, the standard square `[0, p - 2]^2` is line-free in `Fin 2 → ZMod p`. -/
theorem isLineFree_standardSquare (p : ℕ) [Fact p.Prime] :
    IsLineFree (ZMod p) (standardSquare p : Set (Fin 2 → ZMod p)) := by
  rw [coe_standardSquare]
  exact isLineFree_coordAvoidCube _

/-- The standard square `standardSquare p` has `(p - 1)^2` points. -/
@[simp]
theorem card_standardSquare (p : ℕ) [NeZero p] :
    (standardSquare p).card = (p - 1) ^ 2 := by
  rw [standardSquare_def, card_coordAvoidCubeFinset, ZMod.card]

/-- For prime `p`, the complement `Finset.univ \ standardSquare p` is a `1`-blocking set in
`Fin 2 → ZMod p`. -/
theorem isBlockingSet_compl_standardSquare (p : ℕ) [Fact p.Prime] :
    IsBlockingSet (ZMod p) 1
      ((Finset.univ \ standardSquare p : Finset (Fin 2 → ZMod p)) : Set (Fin 2 → ZMod p)) := by
  have hcoe :
      ((Finset.univ \ standardSquare p : Finset (Fin 2 → ZMod p)) : Set (Fin 2 → ZMod p)) =
        (standardSquare p : Set (Fin 2 → ZMod p))ᶜ := by
    ext x
    simp
  rw [hcoe, isBlockingSet_one_fin_two_iff_isLineFree_compl, compl_compl]
  exact isLineFree_standardSquare p

/-- The complement `Finset.univ \ standardSquare p` has cardinality `2p - 1`. -/
theorem card_compl_standardSquare (p : ℕ) [NeZero p] :
    (Finset.univ \ standardSquare p).card = 2 * p - 1 := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, ZMod.card, card_standardSquare]
  cases p with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    have hsq : (m + 1) ^ 2 = m ^ 2 + (2 * m + 1) := by ring
    simp only [Nat.add_sub_cancel, hsq]
    omega

end SetupAndStandardSquare

/-! ### 2. Planar parallel-line blocking and the main diagonal -/

section ObservationPlanarBlocking

/-- Planar parallel-line blocking criterion in `Fin 2 → ZMod p`: if `L` is an affine line in
`Fin 2 → ZMod p` and `B` contains `L` while meeting every affine line parallel to `L`, then `B`
is a `1`-blocking set in `Fin 2 → ZMod p`. -/
theorem isBlockingSet_one_zmod_two_of_parallel {p : ℕ} [Fact p.Prime]
    {L : AffineSubspace (ZMod p) (Fin 2 → ZMod p)} (hL : IsAffineLine (ZMod p) L)
    {B : Set (Fin 2 → ZMod p)} (hLB : (L : Set (Fin 2 → ZMod p)) ⊆ B)
    (hpar : ∀ L' : AffineSubspace (ZMod p) (Fin 2 → ZMod p),
      IsAffineLine (ZMod p) L' → L' ∥ L → ∃ x ∈ B, x ∈ L') :
    IsBlockingSet (ZMod p) 1 B :=
  isBlockingSet_one_fin_two_of_parallel_lines hL hLB hpar

/-- If `B : Finset (Fin 2 → ZMod p)` contains an affine line `L` and meets every affine line
`L' ≠ L` parallel to `L` in a unique point, then `B` has `2p - 1` points. -/
theorem card_eq_two_mul_sub_one_of_unique_parallel_inter {p : ℕ} [Fact p.Prime]
    {B : Finset (Fin 2 → ZMod p)} {L : AffineSubspace (ZMod p) (Fin 2 → ZMod p)}
    (hL : IsAffineLine (ZMod p) L)
    (hLB : (L : Set (Fin 2 → ZMod p)) ⊆ (B : Set (Fin 2 → ZMod p)))
    (huniq : ∀ L' : AffineSubspace (ZMod p) (Fin 2 → ZMod p),
      IsAffineLine (ZMod p) L' → L' ∥ L → L' ≠ L →
        ∃! x : Fin 2 → ZMod p, x ∈ B ∧ x ∈ L') :
    B.card = 2 * p - 1 := by
  rw [card_fin_two_eq_two_mul_card_sub_one_of_unique_parallel_inter hL hLB huniq, ZMod.card]

/-- The main diagonal `{(x, x) : x ∈ ZMod p}` as a `Finset (Fin 2 → ZMod p)`. -/
def planarMainDiag (p : ℕ) [NeZero p] : Finset (Fin 2 → ZMod p) :=
  Finset.univ.image fun x : ZMod p ↦ ![x, x]

/-- Definitional unfolding of `Papers.arxiv_2605_23437.planarMainDiag`. -/
theorem planarMainDiag_def (p : ℕ) [NeZero p] :
    planarMainDiag p = Finset.univ.image fun x : ZMod p ↦ ![x, x] :=
  rfl

/-- Membership characterization for `Papers.arxiv_2605_23437.planarMainDiag`. -/
@[simp, grind =]
theorem mem_planarMainDiag_iff {p : ℕ} [NeZero p] {v : Fin 2 → ZMod p} :
    v ∈ planarMainDiag p ↔ v 0 = v 1 := by
  rw [planarMainDiag_def, Finset.mem_image]
  constructor
  · rintro ⟨x, _, rfl⟩
    rfl
  · intro hv
    refine ⟨v 0, Finset.mem_univ _, ?_⟩
    ext i
    fin_cases i <;> simp [hv]

/-- The main diagonal `planarMainDiag p` has cardinality `p`. -/
@[simp]
theorem card_planarMainDiag (p : ℕ) [NeZero p] :
    (planarMainDiag p).card = p := by
  rw [planarMainDiag_def, Finset.card_image_of_injective, Finset.card_univ, ZMod.card]
  intro x y hxy
  exact congrFun hxy 0

/-- The main diagonal of `Fin 2 → ZMod p` as an `AffineSubspace`. -/
def planarMainDiagLine (p : ℕ) [Fact p.Prime] : AffineSubspace (ZMod p) (Fin 2 → ZMod p) :=
  affineLineParam (ZMod p) 0 ![1, 1]

/-- Definitional unfolding of `Papers.arxiv_2605_23437.planarMainDiagLine`. -/
theorem planarMainDiagLine_def (p : ℕ) [Fact p.Prime] :
    planarMainDiagLine p = affineLineParam (ZMod p) 0 ![1, 1] :=
  rfl

/-- `planarMainDiagLine p` is an affine line in `Fin 2 → ZMod p`. -/
theorem isAffineLine_planarMainDiagLine (p : ℕ) [Fact p.Prime] :
    IsAffineLine (ZMod p) (planarMainDiagLine p) := by
  rw [planarMainDiagLine_def]
  apply isAffineLine_affineLineParam
  intro h0
  have h1 : (1 : ZMod p) = 0 := congrFun h0 0
  exact one_ne_zero h1

/-- Membership characterization for `Papers.arxiv_2605_23437.planarMainDiagLine`. -/
@[simp, grind =]
theorem mem_planarMainDiagLine_iff {p : ℕ} [Fact p.Prime] {v : Fin 2 → ZMod p} :
    v ∈ planarMainDiagLine p ↔ v 0 = v 1 := by
  rw [planarMainDiagLine_def, mem_affineLineParam_iff]
  constructor
  · rintro ⟨t, rfl⟩
    simp
  · intro hv
    refine ⟨v 0, ?_⟩
    ext i
    fin_cases i <;> simp [hv]

/-- Point-set equality between `planarMainDiag p` and `planarMainDiagLine p`. -/
@[simp]
theorem coe_planarMainDiag (p : ℕ) [Fact p.Prime] :
    (planarMainDiag p : Set (Fin 2 → ZMod p)) =
      (planarMainDiagLine p : Set (Fin 2 → ZMod p)) := by
  ext v
  simp

/-- Main-diagonal parallel-line criterion: if `B` contains `planarMainDiag p` and realizes every
nonzero coordinate difference `x 0 - x 1 = c` (`c ≠ 0`), then `B` is a `1`-blocking set in
`Fin 2 → ZMod p`. -/
theorem isBlockingSet_of_planarMainDiag_and_sub_surj {p : ℕ} [Fact p.Prime]
    {B : Set (Fin 2 → ZMod p)} (hdiag : (planarMainDiag p : Set (Fin 2 → ZMod p)) ⊆ B)
    (hdiff : ∀ c : ZMod p, c ≠ 0 → ∃ x ∈ B, x 0 - x 1 = c) :
    IsBlockingSet (ZMod p) 1 B := by
  have hline := isAffineLine_planarMainDiagLine p
  apply isBlockingSet_one_zmod_two_of_parallel hline
  · rwa [← coe_planarMainDiag]
  · intro L' hL' hpar
    obtain ⟨a, ha⟩ := hL'.nonempty
    by_cases hc : a 0 - a 1 = 0
    · have ha_diag : a ∈ (planarMainDiag p : Set (Fin 2 → ZMod p)) := by
        rw [Finset.mem_coe, mem_planarMainDiag_iff, sub_eq_zero.mp hc]
      exact ⟨a, hdiag ha_diag, ha⟩
    · obtain ⟨x, hxB, hxc⟩ := hdiff (a 0 - a 1) hc
      refine ⟨x, hxB, ?_⟩
      have hdir_eq : L'.direction = Submodule.span (ZMod p) {(![1, 1] : Fin 2 → ZMod p)} := by
        rw [(hL'.parallel_iff_direction_eq hline).mp hpar, planarMainDiagLine_def,
          direction_affineLineParam]
      have hxa : x - a ∈ L'.direction := by
        rw [hdir_eq, Submodule.mem_span_singleton]
        refine ⟨x 0 - a 0, ?_⟩
        ext i
        fin_cases i
        · simp
        · change (x 0 - a 0) * 1 = x 1 - a 1
          linear_combination hxc
      have hvadd := AffineSubspace.vadd_mem_of_mem_direction hxa ha
      rwa [vadd_eq_add, sub_add_cancel] at hvadd

end ObservationPlanarBlocking

/-! ### 3. Diagonal-plus-grid planar `1`-blocking sets -/

section DiagonalGridBlocking

private theorem floor_sub_two_div_eq_div {p : ℕ} (hp : 2 ≤ p) (r : ℕ) :
    ⌊((p : ℝ) - 2) / (r : ℝ)⌋₊ = (p - 2) / r := by
  have hsub : ((p : ℝ) - 2) = ((p - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hp]
    norm_num
  rw [hsub]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · set n := p - 2
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
    rw [Nat.floor_eq_iff (by positivity)]
    constructor
    · rw [le_div_iff₀ hr_pos]
      exact_mod_cast Nat.div_mul_le_self n r
    · rw [div_lt_iff₀ hr_pos]
      have hmod : n % r < r := Nat.mod_lt n hr
      have hdiv : r * (n / r) + n % r = n := Nat.div_add_mod n r
      have hlt : n < (n / r + 1) * r := by
        have hmul : (n / r + 1) * r = r * (n / r) + r := by ring
        omega
      exact_mod_cast hlt

/-- Diagonal-plus-grid planar `1`-blocking `Finset`: the union of `planarMainDiag p` and the grid
`[t, t + r - 1] × ({0, r, 2r, ..., sr} ∪ {p - 1})`, where `r = Nat.sqrt p` and
`s = (p - 2) / r`. -/
def diagonalGridBlockingFinset (p t : ℕ) [NeZero p] : Finset (Fin 2 → ZMod p) :=
  let r := Nat.sqrt p
  let s := (p - 2) / r
  planarMainDiag p ∪
    planarProd (zmodInterval p t (t + r - 1))
      (insert ((p - 1 : ℕ) : ZMod p) (zmodStepSet p r s))

/-- Definitional unfolding of `Papers.arxiv_2605_23437.diagonalGridBlockingFinset`. -/
theorem diagonalGridBlockingFinset_def (p t : ℕ) [NeZero p] :
    diagonalGridBlockingFinset p t =
      planarMainDiag p ∪
        planarProd (zmodInterval p t (t + Nat.sqrt p - 1))
          (insert ((p - 1 : ℕ) : ZMod p) (zmodStepSet p (Nat.sqrt p) ((p - 2) / Nat.sqrt p))) :=
  rfl

/-- Membership characterization for `Papers.arxiv_2605_23437.diagonalGridBlockingFinset`. -/
@[simp, grind =]
theorem mem_diagonalGridBlockingFinset_iff {p t : ℕ} [NeZero p] {x : Fin 2 → ZMod p} :
    x ∈ diagonalGridBlockingFinset p t ↔
      x 0 = x 1 ∨
        (x 0 ∈ zmodInterval p t (t + Nat.sqrt p - 1) ∧
          (x 1 = ((p - 1 : ℕ) : ZMod p) ∨
            x 1 ∈ zmodStepSet p (Nat.sqrt p) ((p - 2) / Nat.sqrt p))) := by
  rw [diagonalGridBlockingFinset_def, Finset.mem_union, mem_planarMainDiag_iff,
    mem_planarProd_iff, Finset.mem_insert]

/-- For every prime `p` and every integer `t ≤ p - Nat.sqrt p`, the union
`diagonalGridBlockingFinset p t` of the main diagonal `{(x, x) : x ∈ ZMod p}` and the grid
`[t, t + r - 1] × ({0, r, 2r, ..., sr} ∪ {p - 1})` (`r = Nat.sqrt p`, `s = (p - 2) / r`) is a
`1`-blocking set in `Fin 2 → ZMod p`. -/
theorem isBlockingSet_diagonalGridBlockingFinset {p t : ℕ} [Fact p.Prime]
    (ht : t ≤ p - Nat.sqrt p) :
    IsBlockingSet (ZMod p) 1 (diagonalGridBlockingFinset p t : Set (Fin 2 → ZMod p)) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  set r := Nat.sqrt p
  set s := (p - 2) / r
  have hr_pos : 0 < r := Nat.sqrt_pos.mpr (by omega)
  have hr_le : r ≤ p := Nat.sqrt_le_self p
  have htr_lt : t + r - 1 < p := by omega
  apply isBlockingSet_of_planarMainDiag_and_sub_surj
  · intro x hx
    rw [Finset.mem_coe, diagonalGridBlockingFinset_def]
    exact Finset.mem_union_left _ hx
  · intro c _
    let u : ZMod p := ((t + r : ℕ) : ZMod p) - c
    let m : ℕ := u.val
    have hm_lt : m < p := u.val_lt
    have hm_cast : (m : ZMod p) = ((t + r : ℕ) : ZMod p) - c := ZMod.natCast_zmod_val u
    have hc_eq : c = ((t + r : ℕ) : ZMod p) - (m : ZMod p) := by
      linear_combination hm_cast
    by_cases hm0 : m = 0
    · let x₀ : ZMod p := ((t + r - 1 : ℕ) : ZMod p)
      have hx₀_val : x₀.val = t + r - 1 := ZMod.val_natCast_of_lt htr_lt
      refine ⟨![x₀, ((p - 1 : ℕ) : ZMod p)], ?_, ?_⟩
      · rw [Finset.mem_coe, mem_diagonalGridBlockingFinset_iff]
        right
        rw [Matrix.cons_val_zero, Matrix.cons_val_one, mem_zmodInterval_iff_val htr_lt]
        exact ⟨⟨by omega, by omega⟩, Or.inl rfl⟩
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, x₀]
        rw [natCast_pred_eq_neg_one (by omega), hc_eq, hm0, Nat.cast_zero, sub_zero]
        have htr : t + r - 1 + 1 = t + r := by omega
        calc
          ((t + r - 1 : ℕ) : ZMod p) - (-1 : ZMod p) =
              ((t + r - 1 + 1 : ℕ) : ZMod p) := by push_cast; ring
          _ = ((t + r : ℕ) : ZMod p) := by rw [htr]
    · let m' : ℕ := m - 1
      have hm'_le : m' ≤ p - 2 := by omega
      have hs_gt : p - 2 < (s + 1) * r := by
        have hmod : (p - 2) % r < r := Nat.mod_lt (p - 2) hr_pos
        have hdiv : r * s + (p - 2) % r = p - 2 := Nat.div_add_mod (p - 2) r
        have hmul_comm : (s + 1) * r = r * s + r := by ring
        omega
      have hm'_lt : m' < (s + 1) * r := lt_of_le_of_lt hm'_le hs_gt
      let q : ℕ := m' / r
      let rem : ℕ := m' % r
      have hrem_lt : rem < r := Nat.mod_lt m' hr_pos
      have hq_lt : q < s + 1 := (Nat.div_lt_iff_lt_mul hr_pos).mpr hm'_lt
      have hq_le : q ≤ s := Nat.lt_succ_iff.mp hq_lt
      have hqr : q * r + rem = m' := by
        have hd := Nat.div_add_mod m' r
        rwa [mul_comm] at hd
      let k₀ : ℕ := t + r - 1 - rem
      let k₁ : ℕ := q * r
      have hk₀_val : ((k₀ : ZMod p)).val = k₀ := ZMod.val_natCast_of_lt (by omega)
      refine ⟨![(k₀ : ZMod p), (k₁ : ZMod p)], ?_, ?_⟩
      · rw [Finset.mem_coe, mem_diagonalGridBlockingFinset_iff]
        right
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [mem_zmodInterval_iff_val htr_lt]
        exact ⟨⟨by omega, by omega⟩, Or.inr (natCast_mul_mem_zmodStepSet hq_le)⟩
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        have hnat : k₀ + m = t + r + k₁ := by omega
        have hcast : ((k₀ + m : ℕ) : ZMod p) = ((t + r + k₁ : ℕ) : ZMod p) :=
          congrArg (Nat.cast : ℕ → ZMod p) hnat
        push_cast at hcast
        rw [hc_eq]
        push_cast
        linear_combination hcast

/-- Real-floor formulation of the diagonal-plus-grid `1`-blocking theorem for primes `3 ≤ p` and
`t ≤ p - ⌊√p⌋₊`, with `r = ⌊√p⌋₊` and `s = ⌊(p - 2) / r⌋₊`. -/
theorem isBlockingSet_diagonalGrid_realFloor {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) {t : ℕ}
    (ht : t ≤ p - ⌊Real.sqrt (p : ℝ)⌋₊) :
    let r := ⌊Real.sqrt (p : ℝ)⌋₊
    let s := ⌊((p : ℝ) - 2) / (r : ℝ)⌋₊
    IsBlockingSet (ZMod p) 1
      ((planarMainDiag p ∪
          planarProd (zmodInterval p t (t + r - 1))
            (insert ((p - 1 : ℕ) : ZMod p) (zmodStepSet p r s)) :
          Finset (Fin 2 → ZMod p)) :
        Set (Fin 2 → ZMod p)) := by
  dsimp only
  rw [Real.nat_floor_real_sqrt_eq_nat_sqrt, floor_sub_two_div_eq_div (by omega)]
  rw [Real.nat_floor_real_sqrt_eq_nat_sqrt] at ht
  rw [← diagonalGridBlockingFinset_def]
  exact isBlockingSet_diagonalGridBlockingFinset ht

end DiagonalGridBlocking

end Papers.arxiv_2605_23437
