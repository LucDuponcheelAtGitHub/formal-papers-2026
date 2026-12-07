module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Viktor A. Byzov and Igor A. Pushkarev, "On an infinite sequence of strongly regular digraphs with
parameters $(9(2n+3), 3(2n+3), 2n+4, 2n+1, 2n+4)$", arXiv:2603.07707 (v2),
https://arxiv.org/abs/2603.07707v2. Original paper copyright (c) 2026 Viktor A. Byzov and Igor A.
Pushkarev, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Digraph.Twin
public import Papers.arxiv_2603_07707.CycleGroupAction
public import Papers.arxiv_2603_07707.InfiniteSequence

/-!
# Twin-Flip and Cyclic-Shift Automorphisms of `byzovPushkarevDigraph n` (`2 ≤ n`)

This module constructs the subgroup $C_2 \times (C_2^{2n+2} \rtimes C_{2n+3}) \le \mathrm{Aut}(D_n)$
for the strongly regular digraphs $D_n = \mathrm{byzovPushkarevDigraph}\ n$ from Theorem 5 of
Viktor A. Byzov and Igor A. Pushkarev, *On an infinite sequence of strongly
regular digraphs with parameters $(9(2n+3), 3(2n+3), 2n+4, 2n+1, 2n+4)$*, `arXiv:2603.07707v2`:

1. **Explicit block-adjacency formulas (`2 ≤ n`)**:
   - `byzovPushkarevDigraph_adj_top_iff` and `byzovPushkarevDigraph_adj_bot_iff`.
2. **Explicit automorphisms of `byzovPushkarevDigraph n`**:
   - `byzovPushkarevShiftIso`: cyclic shifts `(br, j) ↦ (br, j + s)` across each row-circulant
     block of size `2 * n + 3`.
   - `sameNeighbor_three_four_byzovPushkarevDigraph`: vertices `(3, j)` and `(4, j - 1)` are
     neighborhood-equivalent twins (`Digraph.SameNeighbor`) for every `n ≥ 2`.
   - `byzovPushkarevFlipIso`: independent involutive swaps `(3, j) ↔ (4, j - 1)` generating the
     normal elementary abelian subgroup $C_2^{2n+3}$.
   - `byzovPushkarevSemiDirectToAutHom` and `injective_byzovPushkarevSemiDirectToAutHom` embed
     $C_2^{2n+3} \rtimes C_{2n+3}$ injectively into
     `(byzovPushkarevDigraph n).Iso (byzovPushkarevDigraph n)`.

## Main declarations

- `Papers.arxiv_2603_07707.byzovPushkarevDigraph_adj_top_iff`,
  `Papers.arxiv_2603_07707.byzovPushkarevDigraph_adj_bot_iff`
- `Papers.arxiv_2603_07707.sameNeighbor_three_four_byzovPushkarevDigraph`,
  `Papers.arxiv_2603_07707.byzovPushkarevShiftIso`,
  `Papers.arxiv_2603_07707.byzovPushkarevFlipIso`
- `Papers.arxiv_2603_07707.byzovPushkarevSemiDirectToAutHom`,
  `Papers.arxiv_2603_07707.injective_byzovPushkarevSemiDirectToAutHom`,
  `Papers.arxiv_2603_07707.exists_byzovPushkarevSemiDirectToAutHom_eq_shift_mul_flip`

## Source correspondence

- `article.tex` (`\label{sec:sequence}`, `\eqref{eq:seq_matrix}`,
  and Conjecture at `lines 394–396`): constructs the explicit automorphism subgroup
  $C_2 \times (C_2^{2n+2} \rtimes C_{2n+3})$ inside $\mathrm{Aut}(D_n)$ for `n ≥ 2`.

## Formalization Notes

None.
-/

public section

open AssociationScheme Digraph
open scoped BigOperators

namespace Papers.arxiv_2603_07707

section ExplicitAutomorphisms

/-- Cyclic block shift `(br, j) ↦ (br, j + byzovPushkarevCycleFin n s)` as an automorphism of
`byzovPushkarevDigraph n`. -/
noncomputable def byzovPushkarevShiftIso (n : ℕ)
    (s : Multiplicative (ZMod (2 * n + 3))) :
    (byzovPushkarevDigraph n).Iso (byzovPushkarevDigraph n) where
  toFun p := (p.1, p.2 + byzovPushkarevCycleFin n s)
  invFun p := (p.1, p.2 - byzovPushkarevCycleFin n s)
  left_inv p := Prod.ext rfl (by simp)
  right_inv p := Prod.ext rfl (by simp)
  map_rel_iff' := by
    intro ⟨br, i⟩ ⟨bc, j⟩
    have : NeZero (2 * n + 3) := ⟨by omega⟩
    dsimp only [Equiv.coe_fn_mk]
    rw [byzovPushkarevDigraph_adj_iff, byzovPushkarevDigraph_adj_iff]
    have hcirc : Matrix.IsBlockRowCirculant (byzovPushkarevAdjMatrix n) := by
      rw [byzovPushkarevAdjMatrix_def]
      exact Matrix.blockDecompactifyHom_mem_subalgebra _
    obtain ⟨a, ha⟩ := hcirc br bc
    have hij := congrFun (congrFun ha i) j
    have hshift := congrFun (congrFun ha (i + byzovPushkarevCycleFin n s))
      (j + byzovPushkarevCycleFin n s)
    rw [hij, hshift, Matrix.rowCirculant_apply, Matrix.rowCirculant_apply,
      add_sub_add_right_eq_sub]

@[simp]
theorem byzovPushkarevShiftIso_apply (n : ℕ) (s : Multiplicative (ZMod (2 * n + 3)))
    (p : Fin 9 × Fin (2 * n + 3)) :
    byzovPushkarevShiftIso n s p = (p.1, p.2 + byzovPushkarevCycleFin n s) := by
  rfl

@[simp]
theorem byzovPushkarevShiftIso_symm_apply (n : ℕ) (s : Multiplicative (ZMod (2 * n + 3)))
    (p : Fin 9 × Fin (2 * n + 3)) :
    (byzovPushkarevShiftIso n s).symm p = (p.1, p.2 - byzovPushkarevCycleFin n s) := by
  rfl

private noncomputable def shiftHom (n : ℕ) :
    Multiplicative (ZMod (2 * n + 3)) →*
      ((byzovPushkarevDigraph n).Iso (byzovPushkarevDigraph n)) where
  toFun := byzovPushkarevShiftIso n
  map_one' := RelIso.ext fun p ↦ Prod.ext rfl (by simp)
  map_mul' s₁ s₂ := RelIso.ext fun p ↦ Prod.ext rfl (by
    change p.2 + byzovPushkarevCycleFin n (s₁ * s₂) =
      (p.2 + byzovPushkarevCycleFin n s₂) + byzovPushkarevCycleFin n s₁
    rw [byzovPushkarevCycleFin_mul]
    abel)

private lemma fin_ofNat_add_one {m : ℕ} [NeZero m] (k : ℕ) :
    Fin.ofNat m (k + 1) = Fin.ofNat m k + 1 := by
  ext; simp [Fin.val_add, Nat.add_mod_mod]

/-- Explicit adjacency characterization in `byzovPushkarevDigraph n` from top blocks `br < 6`
(`n ≥ 2`). -/
theorem byzovPushkarevDigraph_adj_top_iff {n : ℕ} (hn : 2 ≤ n) {br bc : Fin 9}
    (hbr : (br : ℕ) < 6) (i j : Fin (2 * n + 3)) :
    (byzovPushkarevDigraph n).Adj (br, i) (bc, j) ↔
      match (bc : ℕ) with
      | 0 => False
      | 1 => ((j - i - Fin.ofNat (2 * n + 3) (br : ℕ) : Fin (2 * n + 3)) : ℕ) ≤ n
      | 2 => ((j - i - Fin.ofNat (2 * n + 3) ((br : ℕ) + 1) : Fin (2 * n + 3)) : ℕ) ≤ n
      | 3 => ((j - i - Fin.ofNat (2 * n + 3) ((br : ℕ) + (n - 1)) : Fin (2 * n + 3)) : ℕ) ≤ n
      | 4 => ((j - i - Fin.ofNat (2 * n + 3) ((br : ℕ) + (n - 2)) : Fin (2 * n + 3)) : ℕ) ≤ n
      | 5 => j - i = Fin.ofNat (2 * n + 3) ((br : ℕ) + 2 * n)
      | 6 => j - i = Fin.ofNat (2 * n + 3) ((br : ℕ) + 1) ∨
          j - i = Fin.ofNat (2 * n + 3) ((br : ℕ) + n + 1)
      | 7 => ((j - i - Fin.ofNat (2 * n + 3) ((br : ℕ) + 2) : Fin (2 * n + 3)) : ℕ) ≤ n
      | _ => ((j - i - Fin.ofNat (2 * n + 3) ((br : ℕ) + 1) : Fin (2 * n + 3)) : ℕ) ≤ n := by
  rw [byzovPushkarevDigraph_adj_iff, byzovPushkarevAdjMatrix_apply_eq n hn]
  dsimp only
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hbr h]
  fin_cases bc <;> simp
  tauto

/-- Explicit adjacency characterization in `byzovPushkarevDigraph n` from bottom blocks
`br ∈ {6, 7, 8}` (`n ≥ 2`). -/
theorem byzovPushkarevDigraph_adj_bot_iff {n : ℕ} (hn : 2 ≤ n) {br bc : Fin 9}
    (hbr : ¬ (br : ℕ) < 6) (i j : Fin (2 * n + 3)) :
    (byzovPushkarevDigraph n).Adj (br, i) (bc, j) ↔
      match (bc : ℕ) with
      | 0 => True
      | 1 => j - i = 0
      | 2 => j - i = Fin.ofNat (2 * n + 3) 1
      | 3 => j - i = Fin.ofNat (2 * n + 3) (n - 1)
      | 4 => j - i = Fin.ofNat (2 * n + 3) (n - 2)
      | 5 => ¬ (j - i = Fin.ofNat (2 * n + 3) (n - 1) ∨
          j - i = Fin.ofNat (2 * n + 3) (2 * n + 1))
      | 6 => ¬ (j - i = 0 ∨ j - i = Fin.ofNat (2 * n + 3) 2 ∨
          j - i = Fin.ofNat (2 * n + 3) (n + 2) ∨ j - i = Fin.ofNat (2 * n + 3) (n + 3))
      | 7 => j - i = Fin.ofNat (2 * n + 3) 2
      | _ => j - i = Fin.ofNat (2 * n + 3) 1 := by
  rw [byzovPushkarevDigraph_adj_iff, byzovPushkarevAdjMatrix_apply_eq n hn]
  dsimp only
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hbr]
  fin_cases bc <;> simp

/-- For every `n ≥ 2` and `j : Fin (2 * n + 3)`, vertices `(3, j)` and `(4, j - 1)` in
`byzovPushkarevDigraph n` have identical out- and in-neighborhoods (`Digraph.SameNeighbor`). -/
theorem sameNeighbor_three_four_byzovPushkarevDigraph {n : ℕ} (hn : 2 ≤ n)
    (j : Fin (2 * n + 3)) :
    (byzovPushkarevDigraph n).SameNeighbor (3, j) (4, j - 1) := by
  have : NeZero (2 * n + 3) := ⟨by omega⟩
  rw [sameNeighbor_iff, sameOutNeighbor_iff, sameInNeighbor_iff]
  constructor
  · rintro ⟨bc, k⟩
    rw [byzovPushkarevDigraph_adj_top_iff hn (by decide : ((3 : Fin 9) : ℕ) < 6),
      byzovPushkarevDigraph_adj_top_iff hn (by decide : ((4 : Fin 9) : ℕ) < 6)]
    have hshift : ∀ c : ℕ, k - (j - 1) - Fin.ofNat (2 * n + 3) (4 + c) =
        k - j - Fin.ofNat (2 * n + 3) (3 + c) := fun c ↦ by
      rw [show 4 + c = (3 + c) + 1 by omega, fin_ofNat_add_one]; abel
    have hEq : ∀ c : ℕ, (k - j = Fin.ofNat (2 * n + 3) (3 + c)) ↔
        (k - (j - 1) = Fin.ofNat (2 * n + 3) (4 + c)) := fun c ↦ by
      rw [show 4 + c = (3 + c) + 1 by omega, fin_ofNat_add_one,
        show k - (j - 1) = (k - j) + 1 by abel]
      exact ⟨fun h ↦ by rw [h], fun h ↦ add_right_cancel h⟩
    have hle : ∀ c : ℕ, (((k - j - Fin.ofNat (2 * n + 3) (3 + c) : Fin (2 * n + 3)) : ℕ) ≤ n) ↔
        (((k - (j - 1) - Fin.ofNat (2 * n + 3) (4 + c) : Fin (2 * n + 3)) : ℕ) ≤ n) :=
      fun c ↦ by rw [hshift c]
    fin_cases bc
    · exact Iff.rfl
    · exact hle 0
    · exact hle 1
    · exact hle (n - 1)
    · exact hle (n - 2)
    · exact hEq (2 * n)
    · exact or_congr (hEq 1) (by simpa [add_assoc] using hEq (n + 1))
    · exact hle 2
    · exact hle 1
  · rintro ⟨br, k⟩
    by_cases hbr : (br : ℕ) < 6
    · rw [byzovPushkarevDigraph_adj_top_iff hn hbr, byzovPushkarevDigraph_adj_top_iff hn hbr]
      change (((j - k - Fin.ofNat (2 * n + 3) ((br : ℕ) + (n - 1)) : Fin (2 * n + 3)) : ℕ) ≤
          n) ↔
        (((j - 1 - k - Fin.ofNat (2 * n + 3) ((br : ℕ) + (n - 2)) : Fin (2 * n + 3)) : ℕ) ≤ n)
      rw [show (br : ℕ) + (n - 1) = ((br : ℕ) + (n - 2)) + 1 by omega, fin_ofNat_add_one,
        show (j - 1 - k - Fin.ofNat (2 * n + 3) ((br : ℕ) + (n - 2))) =
          j - k - (Fin.ofNat (2 * n + 3) ((br : ℕ) + (n - 2)) + 1) by abel]
    · rw [byzovPushkarevDigraph_adj_bot_iff hn hbr, byzovPushkarevDigraph_adj_bot_iff hn hbr]
      change (j - k = Fin.ofNat (2 * n + 3) (n - 1)) ↔
        (j - 1 - k = Fin.ofNat (2 * n + 3) (n - 2))
      rw [show n - 1 = (n - 2) + 1 by omega, fin_ofNat_add_one,
        show j - 1 - k = (j - k) - 1 by abel]
      exact ⟨fun h ↦ by rw [h]; abel, fun h ↦ by rw [← h]; abel⟩

private lemma flipMap_involutive (n : ℕ) (f : Fin (2 * n + 3) → Multiplicative (ZMod 2)) :
    Function.Involutive (fun p : Fin 9 × Fin (2 * n + 3) ↦
      if p.1 = 3 ∧ f p.2 ≠ 1 then (4, p.2 - 1)
      else if p.1 = 4 ∧ f (p.2 + 1) ≠ 1 then (3, p.2 + 1)
      else p) := by
  intro ⟨b, j⟩
  have h43 : (4 : Fin 9) ≠ 3 := by decide
  by_cases h3 : b = 3 ∧ f j ≠ 1
  · rcases h3 with ⟨rfl, hf⟩; simp [hf, h43]
  · by_cases h4 : b = 4 ∧ f (j + 1) ≠ 1
    · rcases h4 with ⟨rfl, hf⟩; simp [hf, h43]
    · simp [h3, h4]

private lemma sameNeighbor_flipMap {n : ℕ} (hn : 2 ≤ n)
    (f : Fin (2 * n + 3) → Multiplicative (ZMod 2)) (p : Fin 9 × Fin (2 * n + 3)) :
    (byzovPushkarevDigraph n).SameNeighbor p
      (if p.1 = 3 ∧ f p.2 ≠ 1 then (4, p.2 - 1)
      else if p.1 = 4 ∧ f (p.2 + 1) ≠ 1 then (3, p.2 + 1)
      else p) := by
  rcases p with ⟨b, j⟩
  by_cases h3 : b = 3 ∧ f j ≠ 1
  · rcases h3 with ⟨rfl, hf⟩
    simp only [hf, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
    exact sameNeighbor_three_four_byzovPushkarevDigraph hn j
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h3]
    by_cases h4 : b = 4 ∧ f (j + 1) ≠ 1
    · rcases h4 with ⟨rfl, hf⟩
      simp only [hf, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      simpa using (sameNeighbor_three_four_byzovPushkarevDigraph hn (j + 1)).symm
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h4]

/-- Independent involutive twin-pair flips on `{(3, j), (4, j - 1)}` for `n ≥ 2` as an
automorphism of `byzovPushkarevDigraph n`. -/
noncomputable def byzovPushkarevFlipIso {n : ℕ} (hn : 2 ≤ n)
    (f : Fin (2 * n + 3) → Multiplicative (ZMod 2)) :
    (byzovPushkarevDigraph n).Iso (byzovPushkarevDigraph n) where
  toFun p :=
    if p.1 = 3 ∧ f p.2 ≠ 1 then (4, p.2 - 1)
    else if p.1 = 4 ∧ f (p.2 + 1) ≠ 1 then (3, p.2 + 1)
    else p
  invFun p :=
    if p.1 = 3 ∧ f p.2 ≠ 1 then (4, p.2 - 1)
    else if p.1 = 4 ∧ f (p.2 + 1) ≠ 1 then (3, p.2 + 1)
    else p
  left_inv := flipMap_involutive n f
  right_inv := flipMap_involutive n f
  map_rel_iff' {u v} :=
    (sameOutNeighbor_iff.mp (sameNeighbor_flipMap hn f u).1 _).symm.trans
      (sameInNeighbor_iff.mp (sameNeighbor_flipMap hn f v).2 u).symm

/-- Action of `byzovPushkarevFlipIso hn f` on vertices in block `3`. -/
theorem byzovPushkarevFlipIso_apply_three {n : ℕ} (hn : 2 ≤ n)
    (f : Fin (2 * n + 3) → Multiplicative (ZMod 2)) (j : Fin (2 * n + 3)) :
    byzovPushkarevFlipIso hn f (3, j) = if f j = 1 then (3, j) else (4, j - 1) := by
  change (if (3 : Fin 9) = 3 ∧ f j ≠ 1 then (4, j - 1) else _) = _
  by_cases hf : f j = 1 <;> simp [hf]

/-- Action of `byzovPushkarevFlipIso hn f` on vertices in block `4`. -/
theorem byzovPushkarevFlipIso_apply_four {n : ℕ} (hn : 2 ≤ n)
    (f : Fin (2 * n + 3) → Multiplicative (ZMod 2)) (j : Fin (2 * n + 3)) :
    byzovPushkarevFlipIso hn f (4, j) = if f (j + 1) = 1 then (4, j) else (3, j + 1) := by
  change (if (4 : Fin 9) = 3 ∧ f j ≠ 1 then (4, j - 1)
    else if (4 : Fin 9) = 4 ∧ f (j + 1) ≠ 1 then (3, j + 1) else (4, j)) = _
  have h43 : (4 : Fin 9) ≠ 3 := by decide
  by_cases hf : f (j + 1) = 1 <;> simp [h43, hf]

/-- `byzovPushkarevFlipIso hn f` fixes all vertices outside blocks `3` and `4`. -/
theorem byzovPushkarevFlipIso_apply_of_ne {n : ℕ} (hn : 2 ≤ n)
    (f : Fin (2 * n + 3) → Multiplicative (ZMod 2)) {b : Fin 9} (hb3 : b ≠ 3) (hb4 : b ≠ 4)
    (j : Fin (2 * n + 3)) :
    byzovPushkarevFlipIso hn f (b, j) = (b, j) := by
  change (if b = 3 ∧ f j ≠ 1 then (4, j - 1)
    else if b = 4 ∧ f (j + 1) ≠ 1 then (3, j + 1) else (b, j)) = (b, j)
  simp [hb3, hb4]

private lemma mult_zmod_two_mul_self (a : Multiplicative (ZMod 2)) : a * a = 1 := by
  have h : ∀ x : ZMod 2, x + x = 0 := by decide
  apply Multiplicative.toAdd.injective
  simpa [toAdd_mul, toAdd_one] using h (Multiplicative.toAdd a)

private lemma mult_zmod_two_mul_eq_one_iff (a b : Multiplicative (ZMod 2)) :
    a * b = 1 ↔ a = b :=
  ⟨fun h ↦ by
    have h' := congrArg (· * b) h
    rwa [mul_assoc, mult_zmod_two_mul_self, mul_one, one_mul] at h',
   fun h ↦ h ▸ mult_zmod_two_mul_self b⟩

private lemma mult_zmod_two_eq_cases (x : Multiplicative (ZMod 2)) :
    x = 1 ∨ x = Multiplicative.ofAdd (1 : ZMod 2) := by
  have hz : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
  rcases hz x.toAdd with h | h
  · left; exact Multiplicative.toAdd.injective (by simpa using h)
  · right; exact Multiplicative.toAdd.injective (by simpa using h)

private noncomputable def flipHom {n : ℕ} (hn : 2 ≤ n) :
    (Fin (2 * n + 3) → Multiplicative (ZMod 2)) →*
      ((byzovPushkarevDigraph n).Iso (byzovPushkarevDigraph n)) where
  toFun := byzovPushkarevFlipIso hn
  map_one' := RelIso.ext fun ⟨b, j⟩ ↦ by
    rcases eq_or_ne b 3 with rfl | hb3
    · simp [byzovPushkarevFlipIso_apply_three]
    · rcases eq_or_ne b 4 with rfl | hb4
      · simp [byzovPushkarevFlipIso_apply_four]
      · simp [byzovPushkarevFlipIso_apply_of_ne hn _ hb3 hb4]
  map_mul' f₁ f₂ := RelIso.ext fun ⟨b, j⟩ ↦ by
    have h1ne : (1 : Multiplicative (ZMod 2)) ≠ Multiplicative.ofAdd 1 := by decide
    change byzovPushkarevFlipIso hn (f₁ * f₂) (b, j) =
      byzovPushkarevFlipIso hn f₁ (byzovPushkarevFlipIso hn f₂ (b, j))
    rcases eq_or_ne b 3 with rfl | hb3
    · simp only [byzovPushkarevFlipIso_apply_three, Pi.mul_apply, mult_zmod_two_mul_eq_one_iff]
      rcases mult_zmod_two_eq_cases (f₁ j) with h₁ | h₁ <;>
        rcases mult_zmod_two_eq_cases (f₂ j) with h₂ | h₂ <;>
        simp [h₁, h₂, h1ne, h1ne.symm, byzovPushkarevFlipIso_apply_three,
          byzovPushkarevFlipIso_apply_four]
    · rcases eq_or_ne b 4 with rfl | hb4
      · simp only [byzovPushkarevFlipIso_apply_four, Pi.mul_apply, mult_zmod_two_mul_eq_one_iff]
        rcases mult_zmod_two_eq_cases (f₁ (j + 1)) with h₁ | h₁ <;>
          rcases mult_zmod_two_eq_cases (f₂ (j + 1)) with h₂ | h₂ <;>
          simp [h₁, h₂, h1ne, h1ne.symm, byzovPushkarevFlipIso_apply_three,
            byzovPushkarevFlipIso_apply_four]
      · simp [byzovPushkarevFlipIso_apply_of_ne hn _ hb3 hb4]

private lemma shiftHom_conj_flipHom {n : ℕ} (hn : 2 ≤ n)
    (s : Multiplicative (ZMod (2 * n + 3))) :
    (flipHom hn).comp (byzovPushkarevShiftAction n s).toMonoidHom =
      (MulAut.conj (shiftHom n s)).toMonoidHom.comp (flipHom hn) := by
  refine MonoidHom.ext fun f ↦ RelIso.ext fun ⟨b, j⟩ ↦ ?_
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  have hrhs : (shiftHom n s * flipHom hn f * (shiftHom n s)⁻¹) (b, j) =
      byzovPushkarevShiftIso n s
        (byzovPushkarevFlipIso hn f ((byzovPushkarevShiftIso n s).symm (b, j))) := rfl
  have hlhs : flipHom hn ((byzovPushkarevShiftAction n s) f) (b, j) =
      byzovPushkarevFlipIso hn (byzovPushkarevShiftAction n s f) (b, j) := rfl
  rw [hlhs, hrhs]
  rcases eq_or_ne b 3 with rfl | hb3
  · simp only [byzovPushkarevFlipIso_apply_three, byzovPushkarevShiftIso_symm_apply,
      byzovPushkarevShiftAction_apply]
    by_cases hf : f (j - byzovPushkarevCycleFin n s) = 1
    · simp [hf]
    · simp only [hf, ↓reduceIte, byzovPushkarevShiftIso_apply]
      exact Prod.ext rfl (by abel_nf)
  · rcases eq_or_ne b 4 with rfl | hb4
    · simp only [byzovPushkarevFlipIso_apply_four, byzovPushkarevShiftIso_symm_apply,
        byzovPushkarevShiftAction_apply,
        show j - byzovPushkarevCycleFin n s + 1 = j + 1 - byzovPushkarevCycleFin n s by abel]
      by_cases hf : f (j + 1 - byzovPushkarevCycleFin n s) = 1
      · simp [hf]
      · simp only [hf, ↓reduceIte, byzovPushkarevShiftIso_apply]
        exact Prod.ext rfl (by abel_nf)
    · simp [byzovPushkarevFlipIso_apply_of_ne hn _ hb3 hb4]

/-- Canonical homomorphism embedding `C_2^{2n+3} ⋊ C_{2n+3}` into the automorphism group of
`byzovPushkarevDigraph n` (`n ≥ 2`) via `byzovPushkarevFlipIso` and
`byzovPushkarevShiftIso`. -/
noncomputable def byzovPushkarevSemiDirectToAutHom {n : ℕ} (hn : 2 ≤ n) :
    ((Fin (2 * n + 3) → Multiplicative (ZMod 2)) ⋊[byzovPushkarevShiftAction n]
        Multiplicative (ZMod (2 * n + 3))) →*
      ((byzovPushkarevDigraph n).Iso (byzovPushkarevDigraph n)) :=
  SemidirectProduct.lift (flipHom hn) (shiftHom n) (shiftHom_conj_flipHom hn)

/-- The embedding `byzovPushkarevSemiDirectToAutHom` is injective for every `n ≥ 2`. -/
theorem injective_byzovPushkarevSemiDirectToAutHom {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (byzovPushkarevSemiDirectToAutHom hn) := by
  rw [injective_iff_map_eq_one]
  rintro ⟨f, s⟩ h
  have h60 : (byzovPushkarevSemiDirectToAutHom hn ⟨f, s⟩) (6, 0) = (6, 0) := by rw [h]; rfl
  change (byzovPushkarevFlipIso hn f) ((byzovPushkarevShiftIso n s) (6, 0)) = (6, 0) at h60
  rw [byzovPushkarevShiftIso_apply, byzovPushkarevFlipIso_apply_of_ne hn f
    (by decide : (6 : Fin 9) ≠ 3) (by decide : (6 : Fin 9) ≠ 4)] at h60
  have hs0 : byzovPushkarevCycleFin n s = 0 := by simpa using congrArg Prod.snd h60
  have hs : s = 1 := by
    rw [← byzovPushkarevOfCycleFin_cycleFin n s, hs0, ← byzovPushkarevCycleFin_one n,
      byzovPushkarevOfCycleFin_cycleFin]
  subst hs
  have hf : f = 1 := funext fun j ↦ by
    have h3j : (byzovPushkarevSemiDirectToAutHom hn ⟨f, 1⟩) (3, j) = (3, j) := by rw [h]; rfl
    change (byzovPushkarevFlipIso hn f) ((byzovPushkarevShiftIso n 1) (3, j)) = (3, j) at h3j
    rw [byzovPushkarevShiftIso_apply, byzovPushkarevCycleFin_one, add_zero,
      byzovPushkarevFlipIso_apply_three] at h3j
    by_contra hf1
    simp only [Pi.one_apply] at hf1
    rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hf1] at h3j
    exact absurd (congrArg Prod.fst h3j) (by decide : (4 : Fin 9) ≠ 3)
  subst hf
  rfl

/-- Every product `byzovPushkarevShiftIso n s * byzovPushkarevFlipIso hn f` lies in the image of
`byzovPushkarevSemiDirectToAutHom hn`. -/
theorem exists_byzovPushkarevSemiDirectToAutHom_eq_shift_mul_flip {n : ℕ} (hn : 2 ≤ n)
    (s : Multiplicative (ZMod (2 * n + 3)))
    (f : Fin (2 * n + 3) → Multiplicative (ZMod 2)) :
    ∃ g, byzovPushkarevSemiDirectToAutHom hn g =
      byzovPushkarevShiftIso n s * byzovPushkarevFlipIso hn f := by
  refine ⟨⟨byzovPushkarevShiftAction n s f, s⟩, ?_⟩
  have hconj := congrArg (fun φ' : (Fin (2 * n + 3) → Multiplicative (ZMod 2)) →* _ ↦ φ' f)
    (shiftHom_conj_flipHom hn s)
  dsimp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hconj
  change flipHom hn (byzovPushkarevShiftAction n s f) * shiftHom n s =
    byzovPushkarevShiftIso n s * byzovPushkarevFlipIso hn f
  rw [hconj, mul_assoc, inv_mul_cancel, mul_one]
  rfl

end ExplicitAutomorphisms

end Papers.arxiv_2603_07707
