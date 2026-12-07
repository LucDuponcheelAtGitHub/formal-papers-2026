module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasine Babu, Pratik Ghosal, Cipriyano
   Simoes, "Eternal Vertex Cover Problem on Halin Graphs", arXiv:2607.23155,
   https://arxiv.org/abs/2607.23155. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23155.LowerBoundGraph

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Lower Bound for `ρ(ℋ)` via Block Decomposition of `G_r` (Section 3, Part 2)

This module completes the formalization of Section 3 of Babu, Ghosal, and Simoes,
*Eternal Vertex Cover Problem on Halin Graphs* (`arXiv:2607.23155`):

* **Base graph `G₁`** (`main.tex:184-197`): `g1C1`, `g1C2`, `g1_mvc_and_evc` (`mvc(G₁) = 5`,
  `evc(G₁) = 6`, and the two-configuration eternal vertex cover class `{C₁, C₂}`).
* **Lemma `lem:four_units`** (`main.tex:349-514`): `three_units_ge_four` and
  `four_units_guard_lower_bound`.
* **Block decomposition** (`main.tex:515-540`): `HasBlockForm`, `IsBlock`,
  **Observation `obs:block_prop`** (`block_cover_and_at_most_two_threes`),
  **Lemma `lem:block_notlast`** (`block_notlast_sum_ge`), and
  **Lemma `lem:block_last`** (`block_last_sum_ge`).
* **Main Theorem (`main.tex:544-550`)**: `lowerBoundGraph_evc_ge` (`2 * evc(G_r) ≥ 7r + 2`),
  `exists_lowerBoundGraph_ratio_ge`, `seven_sixths_le_rho_halin`, and the combined headline
  `rho_halin_bounds` (`7 / 6 ≤ ρ(ℋ) ≤ 3 / 2`).
-/

public section

namespace Papers.arxiv_2607_23155

open SimpleGraph

/-! ### 1. Explicit Evaluation of `G₁` (`main.tex:184-197`) -/

section BaseGraphG1

/-- First configuration `C₁ = {x, z, a₁, a₂, a₃, a₅}` of `G₁` (`main.tex:192`). -/
def g1C1 : Set (LowerBoundVert 1) :=
  {.x, .z, .unit 0 0, .unit 0 1, .unit 0 2, .unit 0 4}

/-- Second configuration `C₂ = {y, z, a₂, a₃, a₄, a₆}` of `G₁` (`main.tex:196`). -/
def g1C2 : Set (LowerBoundVert 1) :=
  {.y, .z, .unit 0 1, .unit 0 2, .unit 0 3, .unit 0 5}

private lemma canDefend_g1_of_finset {A B : Finset (LowerBoundVert 1)}
    (hcard : A.card = B.card) {u v : LowerBoundVert 1}
    (f : LowerBoundVert 1 → LowerBoundVert 1)
    (hinj : ∀ a ∈ A, ∀ b ∈ A, f a = f b → a = b)
    (hmaps : ∀ w ∈ A, f w ∈ B)
    (hmv : ∀ w ∈ A, f w = w ∨ (lowerBoundGraph 1 le_rfl).Adj w (f w))
    (hcov : (u ∈ A ∧ f u = v) ∨ (v ∈ A ∧ f v = u)) :
    CanDefend (lowerBoundGraph 1 le_rfl) (A : Set (LowerBoundVert 1))
      (B : Set (LowerBoundVert 1)) u v := by
  have hinj' : Set.InjOn f (A : Set (LowerBoundVert 1)) := fun a ha b hb h ↦ hinj a ha b hb h
  have himg_sub : A.image f ⊆ B := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨a, ha, rfl⟩
    exact hmaps a ha
  have himg_eq : A.image f = B :=
    Finset.eq_of_subset_of_card_le himg_sub (by
      rw [Finset.card_image_of_injOn hinj', hcard])
  have himg : f '' (A : Set (LowerBoundVert 1)) = (B : Set (LowerBoundVert 1)) := by
    rw [← Finset.coe_image, himg_eq]
  exact (canDefend_iff ..).mpr ⟨f, hinj', himg, fun w hw ↦ hmv w hw, hcov⟩

/-- Exact evaluation of `G₁` (`main.tex:184-197`): `mvc(G₁) = 5`, `evc(G₁) = 6`, and
`{C₁, C₂}` is an eternal vertex cover class of `G₁` of size 6. -/
theorem g1_mvc_and_evc :
    mvc (lowerBoundGraph 1 le_rfl) = 5 ∧
    evcNat (lowerBoundGraph 1 le_rfl) = 6 ∧
    IsEternalVertexCoverClassOfSize (lowerBoundGraph 1 le_rfl) 6 {g1C1, g1C2} := by
  have hmvc : mvc (lowerBoundGraph 1 le_rfl) = 5 := by
    simpa using mvc_lowerBoundGraph (r := 1) le_rfl
  let F1 : Finset (LowerBoundVert 1) := {.x, .z, .unit 0 0, .unit 0 1, .unit 0 2, .unit 0 4}
  let F2 : Finset (LowerBoundVert 1) := {.y, .z, .unit 0 1, .unit 0 2, .unit 0 3, .unit 0 5}
  have hF1 : (F1 : Set (LowerBoundVert 1)) = g1C1 := by ext v; simp [F1, g1C1]
  have hF2 : (F2 : Set (LowerBoundVert 1)) = g1C2 := by ext v; simp [F2, g1C2]
  have hF1_card : F1.card = 6 := by
    dsimp [F1]
    repeat rw [Finset.card_insert_of_notMem (by simp)]
    rw [Finset.card_singleton]
  have hF2_card : F2.card = 6 := by
    dsimp [F2]
    repeat rw [Finset.card_insert_of_notMem (by simp)]
    rw [Finset.card_singleton]
  have hc1 : g1C1.encard = 6 := by rw [← hF1, Set.encard_coe_eq_coe_finsetCard, hF1_card]; rfl
  have hc2 : g1C2.encard = 6 := by rw [← hF2, Set.encard_coe_eq_coe_finsetCard, hF2_card]; rfl
  have hvc1 : (lowerBoundGraph 1 le_rfl).IsVertexCover g1C1 := by
    intro u v hadj
    rcases lowerBoundMinVC_isVertexCover (r := 1) le_rfl hadj with hu | hv
    · left
      rcases (mem_lowerBoundMinVC_iff u).mp hu with rfl | rfl | ⟨i, rfl | rfl | rfl⟩
      · simp [g1C1]
      · simp [g1C1]
      · fin_cases i; simp [g1C1]
      · fin_cases i; simp [g1C1]
      · fin_cases i; simp [g1C1]
    · right
      rcases (mem_lowerBoundMinVC_iff v).mp hv with rfl | rfl | ⟨i, rfl | rfl | rfl⟩
      · simp [g1C1]
      · simp [g1C1]
      · fin_cases i; simp [g1C1]
      · fin_cases i; simp [g1C1]
      · fin_cases i; simp [g1C1]
  have hvc2 : (lowerBoundGraph 1 le_rfl).IsVertexCover g1C2 := by
    intro u v hadj
    by_cases hu : u ∈ g1C2
    · exact Or.inl hu
    · right
      cases u with
      | y => exact absurd (by simp [g1C2]) hu
      | z => exact absurd (by simp [g1C2]) hu
      | x =>
        rcases lbGraph_adj_x_cases le_rfl hadj with rfl | rfl | rfl <;> simp [g1C2]
      | unit i k =>
        fin_cases i; fin_cases k
        · rcases lbGraph_adj_unit_cases le_rfl 0 0 hadj with ⟨_, h0⟩ | h | h | h | h | h
          · rcases h0 with rfl | rfl | h0'
            · simp [g1C2]
            · simp [g1C2]
            · simp only [Fin.isValue, Fin.val_zero, ↓reduceIte] at h0'
              subst h0'; simp [g1C2]
          all_goals exact absurd h.1 (by decide)
        · exact absurd (by simp [g1C2]) hu
        · exact absurd (by simp [g1C2]) hu
        · exact absurd (by simp [g1C2]) hu
        · rcases lbGraph_adj_unit_cases le_rfl 0 4 hadj with h | h | h | h | ⟨_, h4⟩ | h
          · exact absurd h.1 (by decide)
          · exact absurd h.1 (by decide)
          · exact absurd h.1 (by decide)
          · exact absurd h.1 (by decide)
          · rcases h4 with rfl | rfl | rfl <;> simp [g1C2]
          · exact absurd h.1 (by decide)
        · exact absurd (by simp [g1C2]) hu
  have hadj_a6_x : (lowerBoundGraph 1 le_rfl).Adj (.unit 0 5) .x :=
    lbGraph_adj_last_a6_x (r := 1) le_rfl
  let m12_a : LowerBoundVert 1 → LowerBoundVert 1
    | .x => .y | .unit 0 0 => .unit 0 3 | .unit 0 4 => .unit 0 5 | w => w
  let m12_b : LowerBoundVert 1 → LowerBoundVert 1
    | .x => .unit 0 5 | .unit 0 0 => .y | .unit 0 4 => .unit 0 3 | w => w
  let m12_z : LowerBoundVert 1 → LowerBoundVert 1
    | .z => .y | .x => .z | .unit 0 0 => .unit 0 3 | .unit 0 4 => .unit 0 5 | w => w
  let m12_a34 : LowerBoundVert 1 → LowerBoundVert 1
    | .unit 0 2 => .unit 0 3 | .unit 0 4 => .unit 0 2
    | .x => .unit 0 5 | .unit 0 0 => .y | w => w
  let m12_a36 : LowerBoundVert 1 → LowerBoundVert 1
    | .unit 0 2 => .unit 0 5 | .unit 0 4 => .unit 0 2
    | .unit 0 0 => .unit 0 3 | .x => .y | w => w
  let m21_a : LowerBoundVert 1 → LowerBoundVert 1
    | .y => .x | .unit 0 3 => .unit 0 0 | .unit 0 5 => .unit 0 4 | w => w
  let m21_b : LowerBoundVert 1 → LowerBoundVert 1
    | .unit 0 5 => .x | .y => .unit 0 0 | .unit 0 3 => .unit 0 4 | w => w
  let m21_z : LowerBoundVert 1 → LowerBoundVert 1
    | .z => .x | .y => .z | .unit 0 3 => .unit 0 0 | .unit 0 5 => .unit 0 4 | w => w
  let m21_a21 : LowerBoundVert 1 → LowerBoundVert 1
    | .unit 0 1 => .unit 0 0 | .unit 0 2 => .unit 0 1 | .unit 0 3 => .unit 0 2
    | .unit 0 5 => .unit 0 4 | .y => .x | w => w
  let m21_a35 : LowerBoundVert 1 → LowerBoundVert 1
    | .unit 0 2 => .unit 0 4 | .unit 0 3 => .unit 0 2
    | .y => .unit 0 0 | .unit 0 5 => .x | w => w
  have mk12 : ∀ (f : LowerBoundVert 1 → LowerBoundVert 1) {u v : LowerBoundVert 1},
      (∀ a ∈ F1, ∀ b ∈ F1, f a = f b → a = b) →
      (∀ w ∈ F1, f w ∈ F2) →
      (∀ w ∈ F1, f w = w ∨ (lowerBoundGraph 1 le_rfl).Adj w (f w)) →
      (u ∈ F1 ∧ f u = v) → CanDefend (lowerBoundGraph 1 le_rfl) g1C1 g1C2 u v := by
    intro f u v hinj hmaps hmv hcov
    rw [← hF1, ← hF2]
    exact canDefend_g1_of_finset (hF1_card.trans hF2_card.symm) f hinj hmaps hmv (Or.inl hcov)
  have mk21 : ∀ (f : LowerBoundVert 1 → LowerBoundVert 1) {u v : LowerBoundVert 1},
      (∀ a ∈ F2, ∀ b ∈ F2, f a = f b → a = b) →
      (∀ w ∈ F2, f w ∈ F1) →
      (∀ w ∈ F2, f w = w ∨ (lowerBoundGraph 1 le_rfl).Adj w (f w)) →
      (u ∈ F2 ∧ f u = v) → CanDefend (lowerBoundGraph 1 le_rfl) g1C2 g1C1 u v := by
    intro f u v hinj hmaps hmv hcov
    rw [← hF1, ← hF2]
    exact canDefend_g1_of_finset (hF2_card.trans hF1_card.symm) f hinj hmaps hmv (Or.inl hcov)
  have h12_a_mv : ∀ w ∈ F1, m12_a w = w ∨ (lowerBoundGraph 1 le_rfl).Adj w (m12_a w) := by
    intro w hw; simp only [F1, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (lbGraph_adj_x_y le_rfl)
    · exact Or.inl rfl
    · exact Or.inr (lbGraph_adj_a1_a4 le_rfl 0)
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr (lbGraph_adj_a5_a6 le_rfl 0)
  have h12_b_mv : ∀ w ∈ F1, m12_b w = w ∨ (lowerBoundGraph 1 le_rfl).Adj w (m12_b w) := by
    intro w hw; simp only [F1, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr hadj_a6_x.symm
    · exact Or.inl rfl
    · exact Or.inr (lbGraph_adj_y_a01 le_rfl).symm
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr (lbGraph_adj_a4_a5 le_rfl 0).symm
  have h12_z_mv : ∀ w ∈ F1, m12_z w = w ∨ (lowerBoundGraph 1 le_rfl).Adj w (m12_z w) := by
    intro w hw; simp only [F1, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (lbGraph_adj_x_z le_rfl)
    · exact Or.inr (lbGraph_adj_y_z le_rfl).symm
    · exact Or.inr (lbGraph_adj_a1_a4 le_rfl 0)
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr (lbGraph_adj_a5_a6 le_rfl 0)
  have h12_a34_mv : ∀ w ∈ F1, m12_a34 w = w ∨ (lowerBoundGraph 1 le_rfl).Adj w (m12_a34 w) := by
    intro w hw; simp only [F1, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr hadj_a6_x.symm
    · exact Or.inl rfl
    · exact Or.inr (lbGraph_adj_y_a01 le_rfl).symm
    · exact Or.inl rfl
    · exact Or.inr (lbGraph_adj_a3_a4 le_rfl 0)
    · exact Or.inr (lbGraph_adj_a3_a5 le_rfl 0).symm
  have h12_a36_mv : ∀ w ∈ F1, m12_a36 w = w ∨ (lowerBoundGraph 1 le_rfl).Adj w (m12_a36 w) := by
    intro w hw; simp only [F1, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (lbGraph_adj_x_y le_rfl)
    · exact Or.inl rfl
    · exact Or.inr (lbGraph_adj_a1_a4 le_rfl 0)
    · exact Or.inl rfl
    · exact Or.inr (lbGraph_adj_a3_a6 le_rfl 0)
    · exact Or.inr (lbGraph_adj_a3_a5 le_rfl 0).symm
  have h21_a_mv : ∀ w ∈ F2, m21_a w = w ∨ (lowerBoundGraph 1 le_rfl).Adj w (m21_a w) := by
    intro w hw; simp only [F2, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (lbGraph_adj_x_y le_rfl).symm
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr (lbGraph_adj_a1_a4 le_rfl 0).symm
    · exact Or.inr (lbGraph_adj_a5_a6 le_rfl 0).symm
  have h21_b_mv : ∀ w ∈ F2, m21_b w = w ∨ (lowerBoundGraph 1 le_rfl).Adj w (m21_b w) := by
    intro w hw; simp only [F2, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (lbGraph_adj_y_a01 le_rfl)
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr (lbGraph_adj_a4_a5 le_rfl 0)
    · exact Or.inr hadj_a6_x
  have h21_z_mv : ∀ w ∈ F2, m21_z w = w ∨ (lowerBoundGraph 1 le_rfl).Adj w (m21_z w) := by
    intro w hw; simp only [F2, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (lbGraph_adj_y_z le_rfl)
    · exact Or.inr (lbGraph_adj_x_z le_rfl).symm
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr (lbGraph_adj_a1_a4 le_rfl 0).symm
    · exact Or.inr (lbGraph_adj_a5_a6 le_rfl 0).symm
  have h21_a21_mv : ∀ w ∈ F2, m21_a21 w = w ∨ (lowerBoundGraph 1 le_rfl).Adj w (m21_a21 w) := by
    intro w hw; simp only [F2, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (lbGraph_adj_x_y le_rfl).symm
    · exact Or.inl rfl
    · exact Or.inr (lbGraph_adj_a1_a2 le_rfl 0).symm
    · exact Or.inr (lbGraph_adj_a2_a3 le_rfl 0).symm
    · exact Or.inr (lbGraph_adj_a3_a4 le_rfl 0).symm
    · exact Or.inr (lbGraph_adj_a5_a6 le_rfl 0).symm
  have h21_a35_mv : ∀ w ∈ F2, m21_a35 w = w ∨ (lowerBoundGraph 1 le_rfl).Adj w (m21_a35 w) := by
    intro w hw; simp only [F2, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (lbGraph_adj_y_a01 le_rfl)
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr (lbGraph_adj_a3_a5 le_rfl 0)
    · exact Or.inr (lbGraph_adj_a3_a4 le_rfl 0).symm
    · exact Or.inr hadj_a6_x
  have mk_ok : ∀ (S T : Finset (LowerBoundVert 1))
      (f g : LowerBoundVert 1 → LowerBoundVert 1),
      (∀ w ∈ S, f w ∈ T ∧ g (f w) = w) →
      (∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b) ∧ ∀ w ∈ S, f w ∈ T := fun _ _ _ _ h ↦
    ⟨fun a ha b hb hab ↦ by rw [← (h a ha).2, ← (h b hb).2, hab], fun w hw ↦ (h w hw).1⟩
  have h12_a_ok := mk_ok F1 F2 m12_a m21_a fun w hw ↦ by
    simp only [F1, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m12_a, m21_a, F2]
  have h12_b_ok := mk_ok F1 F2 m12_b m21_b fun w hw ↦ by
    simp only [F1, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m12_b, m21_b, F2]
  have h12_z_ok := mk_ok F1 F2 m12_z m21_z fun w hw ↦ by
    simp only [F1, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m12_z, m21_z, F2]
  let inv12_a34 : LowerBoundVert 1 → LowerBoundVert 1
    | .unit 0 3 => .unit 0 2 | .unit 0 2 => .unit 0 4
    | .unit 0 5 => .x | .y => .unit 0 0 | w => w
  have h12_a34_ok := mk_ok F1 F2 m12_a34 inv12_a34 fun w hw ↦ by
    simp only [F1, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m12_a34, inv12_a34, F2]
  let inv12_a36 : LowerBoundVert 1 → LowerBoundVert 1
    | .unit 0 5 => .unit 0 2 | .unit 0 2 => .unit 0 4
    | .unit 0 3 => .unit 0 0 | .y => .x | w => w
  have h12_a36_ok := mk_ok F1 F2 m12_a36 inv12_a36 fun w hw ↦ by
    simp only [F1, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m12_a36, inv12_a36, F2]
  have h21_a_ok := mk_ok F2 F1 m21_a m12_a fun w hw ↦ by
    simp only [F2, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m21_a, m12_a, F1]
  have h21_b_ok := mk_ok F2 F1 m21_b m12_b fun w hw ↦ by
    simp only [F2, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m21_b, m12_b, F1]
  have h21_z_ok := mk_ok F2 F1 m21_z m12_z fun w hw ↦ by
    simp only [F2, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m21_z, m12_z, F1]
  let inv21_a21 : LowerBoundVert 1 → LowerBoundVert 1
    | .unit 0 0 => .unit 0 1 | .unit 0 1 => .unit 0 2 | .unit 0 2 => .unit 0 3
    | .unit 0 4 => .unit 0 5 | .x => .y | w => w
  have h21_a21_ok := mk_ok F2 F1 m21_a21 inv21_a21 fun w hw ↦ by
    simp only [F2, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m21_a21, inv21_a21, F1]
  let inv21_a35 : LowerBoundVert 1 → LowerBoundVert 1
    | .unit 0 4 => .unit 0 2 | .unit 0 2 => .unit 0 3
    | .unit 0 0 => .y | .x => .unit 0 5 | w => w
  have h21_a35_ok := mk_ok F2 F1 m21_a35 inv21_a35 fun w hw ↦ by
    simp only [F2, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m21_a35, inv21_a35, F1]
  have hdef1 : ∀ u v, (lowerBoundGraph 1 le_rfl).Adj u v → (u ∉ g1C1 ∨ v ∉ g1C1) →
      CanDefend (lowerBoundGraph 1 le_rfl) g1C1 g1C2 u v := by
    have haux : ∀ u v, (lowerBoundGraph 1 le_rfl).Adj u v → v ∉ g1C1 →
        CanDefend (lowerBoundGraph 1 le_rfl) g1C1 g1C2 u v := by
      intro u v hadj hv
      cases v with
      | x => exact absurd (by simp [g1C1]) hv
      | z => exact absurd (by simp [g1C1]) hv
      | y =>
        rcases lbGraph_adj_y_cases le_rfl hadj.symm with rfl | rfl | rfl
        · exact mk12 m12_z h12_z_ok.1 h12_z_ok.2 h12_z_mv ⟨by simp [F1], rfl⟩
        · exact mk12 m12_a h12_a_ok.1 h12_a_ok.2 h12_a_mv ⟨by simp [F1], rfl⟩
        · exact mk12 m12_b h12_b_ok.1 h12_b_ok.2 h12_b_mv ⟨by simp [F1], rfl⟩
      | unit i k =>
        fin_cases i; fin_cases k
        · exact absurd (by simp [g1C1]) hv
        · exact absurd (by simp [g1C1]) hv
        · exact absurd (by simp [g1C1]) hv
        · rcases lbGraph_adj_unit_cases le_rfl 0 3 hadj.symm with h | h | h | ⟨_, h3⟩ | h | h
          · exact absurd h.1 (by decide)
          · exact absurd h.1 (by decide)
          · exact absurd h.1 (by decide)
          · rcases h3 with rfl | rfl | rfl
            · exact mk12 m12_a34 h12_a34_ok.1 h12_a34_ok.2 h12_a34_mv ⟨by simp [F1], rfl⟩
            · exact mk12 m12_a h12_a_ok.1 h12_a_ok.2 h12_a_mv ⟨by simp [F1], rfl⟩
            · exact mk12 m12_b h12_b_ok.1 h12_b_ok.2 h12_b_mv ⟨by simp [F1], rfl⟩
          · exact absurd h.1 (by decide)
          · exact absurd h.1 (by decide)
        · exact absurd (by simp [g1C1]) hv
        · rcases lbGraph_adj_unit_cases le_rfl 0 5 hadj.symm with h | h | h | h | h | ⟨_, h5⟩
          · exact absurd h.1 (by decide)
          · exact absurd h.1 (by decide)
          · exact absurd h.1 (by decide)
          · exact absurd h.1 (by decide)
          · exact absurd h.1 (by decide)
          · rcases h5 with rfl | rfl | h5'
            · exact mk12 m12_a36 h12_a36_ok.1 h12_a36_ok.2 h12_a36_mv ⟨by simp [F1], rfl⟩
            · exact mk12 m12_a h12_a_ok.1 h12_a_ok.2 h12_a_mv ⟨by simp [F1], rfl⟩
            · have hlt : ¬ (0 : ℕ) + 1 < 1 := by omega
              simp only [Fin.isValue, Fin.val_zero, hlt, ↓reduceDIte] at h5'
              subst h5'
              exact mk12 m12_b h12_b_ok.1 h12_b_ok.2 h12_b_mv ⟨by simp [F1], rfl⟩
    intro u v hadj hnot
    rcases hnot with hu | hv
    · exact (haux v u hadj.symm hu).symm
    · exact haux u v hadj hv
  have hdef2 : ∀ u v, (lowerBoundGraph 1 le_rfl).Adj u v → (u ∉ g1C2 ∨ v ∉ g1C2) →
      CanDefend (lowerBoundGraph 1 le_rfl) g1C2 g1C1 u v := by
    have haux : ∀ u v, (lowerBoundGraph 1 le_rfl).Adj u v → v ∉ g1C2 →
        CanDefend (lowerBoundGraph 1 le_rfl) g1C2 g1C1 u v := by
      intro u v hadj hv
      cases v with
      | y => exact absurd (by simp [g1C2]) hv
      | z => exact absurd (by simp [g1C2]) hv
      | x =>
        rcases lbGraph_adj_x_cases le_rfl hadj.symm with rfl | rfl | rfl
        · exact mk21 m21_z h21_z_ok.1 h21_z_ok.2 h21_z_mv ⟨by simp [F2], rfl⟩
        · exact mk21 m21_a h21_a_ok.1 h21_a_ok.2 h21_a_mv ⟨by simp [F2], rfl⟩
        · exact mk21 m21_b h21_b_ok.1 h21_b_ok.2 h21_b_mv ⟨by simp [F2], rfl⟩
      | unit i k =>
        fin_cases i; fin_cases k
        · rcases lbGraph_adj_unit_cases le_rfl 0 0 hadj.symm with ⟨_, h0⟩ | h | h | h | h | h
          · rcases h0 with rfl | rfl | h0'
            · exact mk21 m21_a21 h21_a21_ok.1 h21_a21_ok.2 h21_a21_mv ⟨by simp [F2], rfl⟩
            · exact mk21 m21_a h21_a_ok.1 h21_a_ok.2 h21_a_mv ⟨by simp [F2], rfl⟩
            · simp only [Fin.isValue, Fin.val_zero, ↓reduceIte] at h0'
              subst h0'
              exact mk21 m21_b h21_b_ok.1 h21_b_ok.2 h21_b_mv ⟨by simp [F2], rfl⟩
          all_goals exact absurd h.1 (by decide)
        · exact absurd (by simp [g1C2]) hv
        · exact absurd (by simp [g1C2]) hv
        · exact absurd (by simp [g1C2]) hv
        · rcases lbGraph_adj_unit_cases le_rfl 0 4 hadj.symm with h | h | h | h | ⟨_, h4⟩ | h
          · exact absurd h.1 (by decide)
          · exact absurd h.1 (by decide)
          · exact absurd h.1 (by decide)
          · exact absurd h.1 (by decide)
          · rcases h4 with rfl | rfl | rfl
            · exact mk21 m21_a35 h21_a35_ok.1 h21_a35_ok.2 h21_a35_mv ⟨by simp [F2], rfl⟩
            · exact mk21 m21_b h21_b_ok.1 h21_b_ok.2 h21_b_mv ⟨by simp [F2], rfl⟩
            · exact mk21 m21_a h21_a_ok.1 h21_a_ok.2 h21_a_mv ⟨by simp [F2], rfl⟩
          · exact absurd h.1 (by decide)
        · exact absurd (by simp [g1C2]) hv
    intro u v hadj hnot
    rcases hnot with hu | hv
    · exact (haux v u hadj.symm hu).symm
    · exact haux u v hadj hv
  have hclass : IsEternalVertexCoverClassOfSize (lowerBoundGraph 1 le_rfl) 6 {g1C1, g1C2} :=
    isEternalVertexCoverClassOfSize_iff.mpr
      ⟨isEternalVertexCoverClass_pair hvc1 hvc2 (hc1.trans hc2.symm) hdef1 hdef2, by
        rintro C (rfl | hC)
        · exact hc1
        · rw [Set.mem_singleton_iff.mp hC]; exact hc2⟩
  have hevc_le : evcNat (lowerBoundGraph 1 le_rfl) ≤ 6 := by
    have h := evc_le_of_class hclass
    rw [← coe_evcNat] at h
    exact Nat.cast_le.mp h
  have hevc_ge : 6 ≤ evcNat (lowerBoundGraph 1 le_rfl) := by
    have hge5 : 5 ≤ evcNat (lowerBoundGraph 1 le_rfl) := hmvc ▸ mvc_le_evcNat _
    by_contra hlt
    have heq5 : evcNat (lowerBoundGraph 1 le_rfl) = 5 := by omega
    obtain ⟨𝒞, h𝒞⟩ := exists_eternalVertexCoverClass_evcNat (lowerBoundGraph 1 le_rfl)
    rw [heq5] at h𝒞
    obtain ⟨h𝒞_cls, h𝒞_card⟩ := isEternalVertexCoverClassOfSize_iff.mp h𝒞
    obtain ⟨h𝒞_ne, h𝒞_vc, _, h𝒞_def⟩ := isEternalVertexCoverClass_iff.mp h𝒞_cls
    obtain ⟨C, hCmem⟩ := h𝒞_ne
    have hCeq : C = lowerBoundMinVC 1 :=
      (unique_minVertexCover_lowerBoundGraph (r := 1) le_rfl (h𝒞_vc C hCmem)
        (by rw [h𝒞_card C hCmem]; norm_num)).1
    obtain ⟨C', hC'mem, hdef⟩ := h𝒞_def C hCmem .x .y (lbGraph_adj_x_y le_rfl)
    have hC'eq : C' = lowerBoundMinVC 1 :=
      (unique_minVertexCover_lowerBoundGraph (r := 1) le_rfl (h𝒞_vc C' hC'mem)
        (by rw [h𝒞_card C' hC'mem]; norm_num)).1
    rcases (canDefend_iff ..).mp hdef with ⟨f, _, himg, _, ⟨hx, hfx⟩ | ⟨hy, _⟩⟩
    · have hy_mem : LowerBoundVert.y ∈ C' := by rw [← himg]; exact ⟨.x, hx, hfx⟩
      rw [hC'eq, mem_lowerBoundMinVC_iff] at hy_mem
      rcases hy_mem with h | h | ⟨_, h | h | h⟩ <;> cases h
    · rw [hCeq, mem_lowerBoundMinVC_iff] at hy
      rcases hy with h | h | ⟨_, h | h | h⟩ <;> cases h
  exact ⟨hmvc, le_antisymm hevc_le hevc_ge, hclass⟩

end BaseGraphG1

/-! ### 2. Forced Movement Cascade and Lemma `lem:four_units` (`main.tex:349-514`) -/

section FourUnitsLemma

/-- Reusable forced-movement cascade across unit `i` into unit `j = i + 1`. -/
private lemma forced_unit_cascade {r : ℕ} (hr : 1 ≤ r)
    {X X' : Set (LowerBoundVert r)} (hX : (lowerBoundGraph r hr).IsVertexCover X)
    (hX' : (lowerBoundGraph r hr).IsVertexCover X')
    {f : LowerBoundVert r → LowerBoundVert r}
    (hf_img : f '' X = X')
    (hf_mv : ∀ w ∈ X, f w = w ∨ (lowerBoundGraph r hr).Adj w (f w))
    {i : Fin r} (hi : i.val + 1 < r)
    (_ha3 : LowerBoundVert.unit i 2 ∈ X) (ha4 : LowerBoundVert.unit i 3 ∉ X)
    (_ha5 : LowerBoundVert.unit i 4 ∈ X) (ha6 : LowerBoundVert.unit i 5 ∉ X)
    (hno_a1 : ∀ w ∈ X, (w = .unit i 0 ∨ (lowerBoundGraph r hr).Adj w (.unit i 0)) →
      f w ≠ .unit i 0)
    (ha1_not_a2 : LowerBoundVert.unit i 0 ∈ X → f (.unit i 0) ≠ .unit i 1)
    (ha1_not_a4 : LowerBoundVert.unit i 0 ∈ X → f (.unit i 0) ≠ .unit i 3)
    (ha2_not_a2 : LowerBoundVert.unit i 1 ∈ X → f (.unit i 1) ≠ .unit i 1)
    (ha2_not_a3 : LowerBoundVert.unit i 1 ∈ X → f (.unit i 1) ≠ .unit i 2)
    (hleft_not_a2 : leftSpine i ∈ X → f (leftSpine i) ≠ .unit i 1) :
    let j : Fin r := ⟨i.val + 1, hi⟩
    f (.unit i 2) = .unit i 1 ∧
    f (.unit i 4) = .unit i 3 ∧
    LowerBoundVert.unit j 0 ∈ X ∧ f (.unit j 0) = .unit i 5 ∧
    LowerBoundVert.unit j 1 ∈ X ∧ f (.unit j 1) = .unit i 2 ∧
    4 ≤ unitGuardCount X j := by
  intro j
  have ha1_not_in_X' : LowerBoundVert.unit i 0 ∉ X' := by
    rw [← hf_img]; rintro ⟨w, hwX, hfw⟩
    rcases hf_mv w hwX with hself | hadj
    · exact hno_a1 w hwX (Or.inl (hself.symm.trans hfw)) hfw
    · exact hno_a1 w hwX (Or.inr (hfw ▸ hadj)) hfw
  have ha2_in_X' : LowerBoundVert.unit i 1 ∈ X' :=
    (hX' (lbGraph_adj_a1_a2 hr i)).resolve_left ha1_not_in_X'
  have hfa3 : f (.unit i 2) = .unit i 1 := by
    rw [← hf_img] at ha2_in_X'
    rcases ha2_in_X' with ⟨w, hwX, hfw⟩
    rcases hf_mv w hwX with hself | hadj
    · have hw : w = .unit i 1 := hself.symm.trans hfw
      subst hw; exact absurd hfw (ha2_not_a2 hwX)
    · rw [hfw] at hadj
      rcases lbGraph_adj_unit_cases hr i 1 hadj.symm with h | ⟨_, h1⟩ | h | h | h | h
      · exact absurd h.1 (by decide)
      · rcases h1 with rfl | rfl | rfl
        · exact absurd hfw (hleft_not_a2 hwX)
        · exact absurd hfw (ha1_not_a2 hwX)
        · exact hfw
      all_goals exact absurd h.1 (by decide)
  have ha4_in_X' : LowerBoundVert.unit i 3 ∈ X' :=
    (hX' (lbGraph_adj_a1_a4 hr i)).resolve_left ha1_not_in_X'
  have hfa5 : f (.unit i 4) = .unit i 3 := by
    rw [← hf_img] at ha4_in_X'
    rcases ha4_in_X' with ⟨w, hwX, hfw⟩
    rcases hf_mv w hwX with hself | hadj
    · have hw : w = .unit i 3 := hself.symm.trans hfw
      subst hw; exact absurd hwX ha4
    · rw [hfw] at hadj
      rcases lbGraph_adj_unit_cases hr i 3 hadj.symm with h | h | h | ⟨_, h3⟩ | h | h
      · exact absurd h.1 (by decide)
      · exact absurd h.1 (by decide)
      · exact absurd h.1 (by decide)
      · rcases h3 with rfl | rfl | rfl
        · rw [hfa3] at hfw; cases hfw
        · exact absurd hfw (ha1_not_a4 hwX)
        · exact hfw
      · exact absurd h.1 (by decide)
      · exact absurd h.1 (by decide)
  have ha5_not_in_X' : LowerBoundVert.unit i 4 ∉ X' := by
    rw [← hf_img]; rintro ⟨w, hwX, hfw⟩
    rcases hf_mv w hwX with hself | hadj
    · have hw : w = .unit i 4 := hself.symm.trans hfw
      subst hw; rw [hfa5] at hfw; cases hfw
    · rw [hfw] at hadj
      rcases lbGraph_adj_unit_cases hr i 4 hadj.symm with h | h | h | h | ⟨_, h4⟩ | h
      · exact absurd h.1 (by decide)
      · exact absurd h.1 (by decide)
      · exact absurd h.1 (by decide)
      · exact absurd h.1 (by decide)
      · rcases h4 with rfl | rfl | rfl
        · rw [hfa3] at hfw; cases hfw
        · exact absurd hwX ha4
        · exact absurd hwX ha6
      · exact absurd h.1 (by decide)
  have ha3_in_X' : LowerBoundVert.unit i 2 ∈ X' :=
    (hX' (lbGraph_adj_a3_a5 hr i)).resolve_right ha5_not_in_X'
  have ha6_in_X' : LowerBoundVert.unit i 5 ∈ X' :=
    (hX' (lbGraph_adj_a5_a6 hr i)).resolve_left ha5_not_in_X'
  have hj1 : LowerBoundVert.unit j 0 ∈ X ∧ f (.unit j 0) = .unit i 5 := by
    rw [← hf_img] at ha6_in_X'
    rcases ha6_in_X' with ⟨w, hwX, hfw⟩
    rcases hf_mv w hwX with hself | hadj
    · have hw : w = .unit i 5 := hself.symm.trans hfw
      subst hw; exact absurd hwX ha6
    · rw [hfw] at hadj
      rcases lbGraph_adj_unit_cases hr i 5 hadj.symm with h | h | h | h | h | ⟨_, h5⟩
      · exact absurd h.1 (by decide)
      · exact absurd h.1 (by decide)
      · exact absurd h.1 (by decide)
      · exact absurd h.1 (by decide)
      · exact absurd h.1 (by decide)
      · rcases h5 with rfl | rfl | h5'
        · rw [hfa3] at hfw; cases hfw
        · rw [hfa5] at hfw; cases hfw
        · simp only [hi, ↓reduceDIte] at h5'; subst h5'; exact ⟨hwX, hfw⟩
  have hj2 : LowerBoundVert.unit j 1 ∈ X ∧ f (.unit j 1) = .unit i 2 := by
    rw [← hf_img] at ha3_in_X'
    rcases ha3_in_X' with ⟨w, hwX, hfw⟩
    rcases hf_mv w hwX with hself | hadj
    · have hw : w = .unit i 2 := hself.symm.trans hfw
      subst hw; rw [hfa3] at hfw; cases hfw
    · rw [hfw] at hadj
      rcases lbGraph_adj_unit_cases hr i 2 hadj.symm with h | h | ⟨_, h2⟩ | h | h | h
      · exact absurd h.1 (by decide)
      · exact absurd h.1 (by decide)
      · rcases h2 with rfl | rfl | rfl | rfl | ⟨_, rfl⟩
        · exact absurd hfw (ha2_not_a3 hwX)
        · exact absurd hwX ha4
        · rw [hfa5] at hfw; cases hfw
        · exact absurd hwX ha6
        · exact ⟨hwX, hfw⟩
      all_goals exact absurd h.1 (by decide)
  exact ⟨hfa3, hfa5, hj1.1, hj1.2, hj2.1, hj2.2,
    (unitGuardCount_ge_four_of_a1_a2 hr hX j hj1.1 hj2.1).1⟩

/-- Shared first-triangle deduction for `lem:four_units`: when `η(U_a) = η(U_{a+1}) = 3` and
`a_3 a_4` is attacked (`f(a_3) = a_4`), the triangle `a_3 a_5 a_6` forces `f(b_1) = a_6`. -/
private lemma forced_b1_to_a6 {r : ℕ} (hr : 1 ≤ r)
    {X X' : Set (LowerBoundVert r)} (hX'vc : (lowerBoundGraph r hr).IsVertexCover X')
    {f : LowerBoundVert r → LowerBoundVert r} (hf_img : f '' X = X')
    (hf_mv : ∀ w ∈ X, f w = w ∨ (lowerBoundGraph r hr).Adj w (f w))
    {a : ℕ} (hab : a + 1 < r)
    (ha2 : LowerBoundVert.unit ⟨a, by omega⟩ 1 ∉ X)
    (ha4 : LowerBoundVert.unit ⟨a, by omega⟩ 3 ∉ X)
    (ha6 : LowerBoundVert.unit ⟨a, by omega⟩ 5 ∉ X)
    (hb2 : LowerBoundVert.unit ⟨a + 1, hab⟩ 1 ∉ X)
    (hfa3 : f (.unit ⟨a, by omega⟩ 2) = .unit ⟨a, by omega⟩ 3) :
    f (.unit ⟨a + 1, hab⟩ 0) = .unit ⟨a, by omega⟩ 5 := by
  let ia : Fin r := ⟨a, by omega⟩
  let ib : Fin r := ⟨a + 1, hab⟩
  have hpre : ∀ v ∈ ({.unit ia 2, .unit ia 4, .unit ia 5} : Set (LowerBoundVert r)),
      v ∈ X' → (v = f (.unit ia 4) ∨ (v = .unit ia 5 ∧ f (.unit ib 0) = .unit ia 5)) := by
    intro v hv hvX'
    rw [← hf_img] at hvX'
    rcases hvX' with ⟨w, hwX, hfw⟩
    rcases hv with rfl | rfl | rfl
    · rcases hf_mv w hwX with hself | hadj
      · have hw : w = .unit ia 2 := hself.symm.trans hfw
        subst hw; rw [hfa3] at hfw; cases hfw
      · rw [hfw] at hadj
        rcases lbGraph_adj_unit_cases hr ia 2 hadj.symm with h | h | ⟨_, h2⟩ | h | h | h
        · exact absurd h.1 (by decide)
        · exact absurd h.1 (by decide)
        · rcases h2 with rfl | rfl | rfl | rfl | ⟨_, rfl⟩
          · exact absurd hwX ha2
          · exact absurd hwX ha4
          · exact Or.inl hfw.symm
          · exact absurd hwX ha6
          · exact absurd hwX hb2
        all_goals exact absurd h.1 (by decide)
    · rcases hf_mv w hwX with hself | hadj
      · have hw : w = .unit ia 4 := hself.symm.trans hfw
        subst hw; exact Or.inl hfw.symm
      · rw [hfw] at hadj
        rcases lbGraph_adj_unit_cases hr ia 4 hadj.symm with h | h | h | h | ⟨_, h4⟩ | h
        · exact absurd h.1 (by decide)
        · exact absurd h.1 (by decide)
        · exact absurd h.1 (by decide)
        · exact absurd h.1 (by decide)
        · rcases h4 with rfl | rfl | rfl
          · rw [hfa3] at hfw; cases hfw
          · exact absurd hwX ha4
          · exact absurd hwX ha6
        · exact absurd h.1 (by decide)
    · rcases hf_mv w hwX with hself | hadj
      · have hw : w = .unit ia 5 := hself.symm.trans hfw
        subst hw; exact absurd hwX ha6
      · rw [hfw] at hadj
        rcases lbGraph_adj_unit_cases hr ia 5 hadj.symm with h | h | h | h | h | ⟨_, h5⟩
        · exact absurd h.1 (by decide)
        · exact absurd h.1 (by decide)
        · exact absurd h.1 (by decide)
        · exact absurd h.1 (by decide)
        · exact absurd h.1 (by decide)
        · rcases h5 with rfl | rfl | h5'
          · rw [hfa3] at hfw; cases hfw
          · exact Or.inl hfw.symm
          · have hlt : ia.val + 1 < r := by dsimp [ia]; omega
            simp only [hlt, ↓reduceDIte] at h5'
            subst h5'; exact Or.inr ⟨rfl, hfw⟩
  have h35 := hX'vc (lbGraph_adj_a3_a5 hr ia)
  have h36 := hX'vc (lbGraph_adj_a3_a6 hr ia)
  have h56 := hX'vc (lbGraph_adj_a5_a6 hr ia)
  by_cases h6 : LowerBoundVert.unit ia 5 ∈ X'
  · rcases hpre (.unit ia 5) (by simp) h6 with h5eq | ⟨_, hres⟩
    · rcases h35 with h3 | h5
      · rcases hpre (.unit ia 2) (by simp) h3 with h3eq | ⟨habs, _⟩
        · rw [← h5eq] at h3eq; cases h3eq
        · cases habs
      · rcases hpre (.unit ia 4) (by simp) h5 with h4eq | ⟨habs, _⟩
        · rw [← h5eq] at h4eq; cases h4eq
        · cases habs
    · exact hres
  · have h3 : LowerBoundVert.unit ia 2 ∈ X' := h36.resolve_right h6
    have h5 : LowerBoundVert.unit ia 4 ∈ X' := h56.resolve_right h6
    rcases hpre (.unit ia 2) (by simp) h3 with h3eq | ⟨habs, _⟩
    · rcases hpre (.unit ia 4) (by simp) h5 with h4eq | ⟨habs, _⟩
      · rw [← h3eq] at h4eq; cases h4eq
      · cases habs
    · cases habs

/-- First half of **Lemma `lem:four_units`** (`main.tex:502-508`), valid whenever three
consecutive units `U_a, U_{a+1}, U_{a+2}` exist: if `η_X(U_a) = η_X(U_{a+1}) = 3`, then
`η_X(U_{a+2}) ≥ 4`. -/
theorem three_units_ge_four {r : ℕ} (hr : 1 ≤ r) {X : Set (LowerBoundVert r)}
    (hX : IsEternalVertexCoverConfig (lowerBoundGraph r hr) X)
    {a : ℕ} (hac : a + 2 < r)
    (ha3 : unitGuardCount X ⟨a, by omega⟩ = 3)
    (hb3 : unitGuardCount X ⟨a + 1, by omega⟩ = 3) :
    4 ≤ unitGuardCount X ⟨a + 2, hac⟩ := by
  let ia : Fin r := ⟨a, by omega⟩
  let ib : Fin r := ⟨a + 1, by omega⟩
  have hXvc : (lowerBoundGraph r hr).IsVertexCover X := hX.isVertexCover
  obtain ⟨_, ha2, _, ha4, _, ha6⟩ := (unitGuardCount_eq_three_iff hr hXvc ia).mp ha3
  obtain ⟨_, hb2, hb3m, hb4, hb5, hb6⟩ := (unitGuardCount_eq_three_iff hr hXvc ib).mp hb3
  obtain ⟨X', hX', hdef⟩ := hX.canDefend (lbGraph_adj_a3_a4 hr ia)
  have hX'vc : (lowerBoundGraph r hr).IsVertexCover X' := hX'.isVertexCover
  rcases (canDefend_iff ..).mp hdef with ⟨f, _, hf_img, hf_mv, hcov⟩
  have hfa3 : f (.unit ia 2) = .unit ia 3 := by
    rcases hcov with ⟨_, h⟩ | ⟨h4in, _⟩
    · exact h
    · exact absurd h4in ha4
  have hfb1 := forced_b1_to_a6 hr hX'vc hf_img hf_mv (by omega) ha2 ha4 ha6 hb2 hfa3
  have hls_b : leftSpine ib = .unit ia 2 := by
    rw [leftSpine_of_pos (by dsimp [ib]; omega)]
    exact congrArg (fun x ↦ LowerBoundVert.unit x 2) (Fin.ext rfl)
  have hcas := forced_unit_cascade hr hXvc hX'vc hf_img hf_mv (i := ib) (by dsimp [ib]; omega)
    hb3m hb4 hb5 hb6
    (fun w hwX hclose hfw ↦ by
      rcases hclose with rfl | hadj
      · rw [hfb1] at hfw; exact absurd (LowerBoundVert.unit.inj hfw).2 (by decide)
      · rcases lbGraph_adj_unit_cases hr ib 0 hadj.symm with ⟨_, h0⟩ | h | h | h | h | h
        · rcases h0 with rfl | rfl | h0'
          · exact absurd hwX hb2
          · exact absurd hwX hb4
          · have hne : ib.val ≠ 0 := by dsimp [ib]; omega
            simp only [hne, ↓reduceIte] at h0'
            have hia_eq : (⟨ib.val - 1, by omega⟩ : Fin r) = ia := Fin.ext rfl
            rw [hia_eq] at h0'; subst h0'; exact absurd hwX ha6
        all_goals exact absurd h.1 (by decide))
    (fun _ h ↦ by rw [hfb1] at h; exact absurd (LowerBoundVert.unit.inj h).2 (by decide))
    (fun _ h ↦ by rw [hfb1] at h; exact absurd (LowerBoundVert.unit.inj h).2 (by decide))
    (fun h ↦ absurd h hb2)
    (fun h ↦ absurd h hb2)
    (fun _ h ↦ by rw [hls_b, hfa3] at h; exact absurd (LowerBoundVert.unit.inj h).2 (by decide))
  exact hcas.2.2.2.2.2.2

/-- **Lemma `lem:four_units`** (`main.tex:349-514`): Let `r ≥ 4` and let `X` be an eternal vertex
cover configuration of `G_r`. For any four consecutive units `U_a, U_{a+1}, U_{a+2}, U_{a+3}`,
if `η_X(U_a) = η_X(U_{a+1}) = 3`, then either `η_X(U_{a+2}) ≥ 5`, or
`η_X(U_{a+2}) = 4 ∧ η_X(U_{a+3}) ≥ 4`. -/
theorem four_units_guard_lower_bound {r : ℕ} (hr : 4 ≤ r) {X : Set (LowerBoundVert r)}
    (hX : IsEternalVertexCoverConfig (lowerBoundGraph r (by omega)) X)
    {a : ℕ} (had : a + 3 < r)
    (ha3 : unitGuardCount X ⟨a, by omega⟩ = 3)
    (hb3 : unitGuardCount X ⟨a + 1, by omega⟩ = 3) :
    5 ≤ unitGuardCount X ⟨a + 2, by omega⟩ ∨
      (unitGuardCount X ⟨a + 2, by omega⟩ = 4 ∧ 4 ≤ unitGuardCount X ⟨a + 3, had⟩) := by
  have hr1 : 1 ≤ r := by omega
  let ia : Fin r := ⟨a, by omega⟩
  let ib : Fin r := ⟨a + 1, by omega⟩
  let ic : Fin r := ⟨a + 2, by omega⟩
  have hXvc : (lowerBoundGraph r hr1).IsVertexCover X := hX.isVertexCover
  obtain ⟨_, ha2, _, ha4, _, ha6⟩ := (unitGuardCount_eq_three_iff hr1 hXvc ia).mp ha3
  obtain ⟨_, hb2, hb3m, hb4, hb5, hb6⟩ := (unitGuardCount_eq_three_iff hr1 hXvc ib).mp hb3
  obtain ⟨X', hX', hdef⟩ := hX.canDefend (lbGraph_adj_a3_a4 hr1 ia)
  have hX'vc : (lowerBoundGraph r hr1).IsVertexCover X' := hX'.isVertexCover
  rcases (canDefend_iff ..).mp hdef with ⟨f, _, hf_img, hf_mv, hcov⟩
  have hfa3 : f (.unit ia 2) = .unit ia 3 := by
    rcases hcov with ⟨_, h⟩ | ⟨h4in, _⟩
    · exact h
    · exact absurd h4in ha4
  have hfb1 := forced_b1_to_a6 hr1 hX'vc hf_img hf_mv (by omega) ha2 ha4 ha6 hb2 hfa3
  have hls_b : leftSpine ib = .unit ia 2 := by
    rw [leftSpine_of_pos (by dsimp [ib]; omega)]
    exact congrArg (fun x ↦ LowerBoundVert.unit x 2) (Fin.ext rfl)
  have hcas_b := forced_unit_cascade hr1 hXvc hX'vc hf_img hf_mv (i := ib) (by dsimp [ib]; omega)
    hb3m hb4 hb5 hb6
    (fun w hwX hclose hfw ↦ by
      rcases hclose with rfl | hadj
      · rw [hfb1] at hfw; exact absurd (LowerBoundVert.unit.inj hfw).2 (by decide)
      · rcases lbGraph_adj_unit_cases hr1 ib 0 hadj.symm with ⟨_, h0⟩ | h | h | h | h | h
        · rcases h0 with rfl | rfl | h0'
          · exact absurd hwX hb2
          · exact absurd hwX hb4
          · have hne : ib.val ≠ 0 := by dsimp [ib]; omega
            simp only [hne, ↓reduceIte] at h0'
            have hia_eq : (⟨ib.val - 1, by omega⟩ : Fin r) = ia := Fin.ext rfl
            rw [hia_eq] at h0'; subst h0'; exact absurd hwX ha6
        all_goals exact absurd h.1 (by decide))
    (fun _ h ↦ by rw [hfb1] at h; exact absurd (LowerBoundVert.unit.inj h).2 (by decide))
    (fun _ h ↦ by rw [hfb1] at h; exact absurd (LowerBoundVert.unit.inj h).2 (by decide))
    (fun h ↦ absurd h hb2)
    (fun h ↦ absurd h hb2)
    (fun _ h ↦ by rw [hls_b, hfa3] at h; exact absurd (LowerBoundVert.unit.inj h).2 (by decide))
  obtain ⟨hfb3, _, hc1, hfc1, hc2, hfc2, hc_ge4⟩ := hcas_b
  have hic_eq : (⟨ib.val + 1, by dsimp [ib]; omega⟩ : Fin r) = ic := Fin.ext rfl
  rw [hic_eq] at hc1 hfc1 hc2 hfc2 hc_ge4
  by_cases hc5 : 5 ≤ unitGuardCount X ic
  · exact Or.inl hc5
  · right
    have hc4 : unitGuardCount X ic = 4 := by omega
    obtain ⟨hc3m, hc4m, hc5m, hc6m⟩ := (unitGuardCount_ge_four_of_a1_a2 hr1 hXvc ic hc1 hc2).2 hc4
    have hls_c : leftSpine ic = .unit ib 2 := by
      rw [leftSpine_of_pos (by dsimp [ic]; omega)]
      exact congrArg (fun x ↦ LowerBoundVert.unit x 2) (Fin.ext rfl)
    have hcas_c := forced_unit_cascade hr1 hXvc hX'vc hf_img hf_mv (i := ic) (by dsimp [ic]; omega)
      hc3m hc4m hc5m hc6m
      (fun w hwX hclose hfw ↦ by
        rcases hclose with rfl | hadj
        · rw [hfc1] at hfw; exact absurd (LowerBoundVert.unit.inj hfw).2 (by decide)
        · rcases lbGraph_adj_unit_cases hr1 ic 0 hadj.symm with ⟨_, h0⟩ | h | h | h | h | h
          · rcases h0 with rfl | rfl | h0'
            · rw [hfc2] at hfw; exact absurd (LowerBoundVert.unit.inj hfw).2 (by decide)
            · exact absurd hwX hc4m
            · have hne : ic.val ≠ 0 := by dsimp [ic]; omega
              simp only [hne, ↓reduceIte] at h0'
              have hib_eq : (⟨ic.val - 1, by omega⟩ : Fin r) = ib := Fin.ext rfl
              rw [hib_eq] at h0'; subst h0'; exact absurd hwX hb6
          all_goals exact absurd h.1 (by decide))
      (fun _ h ↦ by rw [hfc1] at h; exact absurd (LowerBoundVert.unit.inj h).2 (by decide))
      (fun _ h ↦ by rw [hfc1] at h; exact absurd (LowerBoundVert.unit.inj h).2 (by decide))
      (fun _ h ↦ by rw [hfc2] at h; exact absurd (LowerBoundVert.unit.inj h).2 (by decide))
      (fun _ h ↦ by
        rw [hfc2] at h
        exact absurd (congrArg Fin.val (LowerBoundVert.unit.inj h).1) (by dsimp [ib, ic]; omega))
      (fun _ h ↦ by
        rw [hls_c, hfb3] at h
        exact absurd (congrArg Fin.val (LowerBoundVert.unit.inj h).1) (by dsimp [ib, ic]; omega))
    exact ⟨hc4, hcas_c.2.2.2.2.2.2⟩

end FourUnitsLemma

/-! ### 3. Block Decomposition (`main.tex:515-540`) and Main Lower Bound Theorem -/

section BlockDecomposition

/-- Guard count `η_X(U_t)` at index `t : ℕ` (defaulting to `0` for `t ≥ r`). -/
noncomputable def unitCountAt {r : ℕ} (X : Set (LowerBoundVert r)) (t : ℕ) : ℕ :=
  if ht : t < r then unitGuardCount X ⟨t, ht⟩ else 0

/-- An interval `[i, j]` of units (`i ≤ j < r`) has block form if all 3-guard units precede all
`≥ 4`-guard units (allowing an empty 3-guard prefix when `η(U_i) ≥ 4`). -/
def HasBlockForm {r : ℕ} (X : Set (LowerBoundVert r)) (i j : ℕ) : Prop :=
  i ≤ j ∧ j < r ∧
    ∃ k : ℕ, i ≤ k ∧ k ≤ j + 1 ∧
      (∀ t : ℕ, i ≤ t → t < k → unitCountAt X t = 3) ∧
      (∀ t : ℕ, k ≤ t → t ≤ j → 4 ≤ unitCountAt X t)

/-- **Definition (Block)** (`main.tex:515-520`): A block of `G_r` with respect to configuration `X`
is a maximal consecutive interval of units `[i, j]` having `HasBlockForm X i j`. -/
def IsBlock {r : ℕ} (X : Set (LowerBoundVert r)) (i j : ℕ) : Prop :=
  HasBlockForm X i j ∧
    (0 < i → ¬ HasBlockForm X (i - 1) j) ∧
    (j + 1 < r → ¬ HasBlockForm X i (j + 1))

private lemma isBlock_boundaries {r : ℕ} (hr : 1 ≤ r) {X : Set (LowerBoundVert r)}
    (hX : (lowerBoundGraph r hr).IsVertexCover X) {i j : ℕ} (hb : IsBlock X i j) :
    (0 < i → 4 ≤ unitCountAt X (i - 1) ∧ unitCountAt X i = 3) ∧
    (j + 1 < r → 4 ≤ unitCountAt X j ∧ unitCountAt X (j + 1) = 3) := by
  rcases hb with ⟨⟨hij, hjr, k, hik, hkj, h3, h4⟩, hleft, hright⟩
  have hge3 : ∀ t < r, 3 ≤ unitCountAt X t := fun t ht ↦ by
    dsimp [unitCountAt]; simp only [ht, ↓reduceDIte]; exact three_le_unitGuardCount hr hX ⟨t, ht⟩
  constructor
  · intro hi0
    have hki : i < k := by
      by_contra hle
      have hkeq : k = i := by omega
      apply hleft hi0
      have hprev := hge3 (i - 1) (by omega)
      by_cases h3p : unitCountAt X (i - 1) = 3
      · refine ⟨by omega, hjr, i, by omega, by omega, ?_, ?_⟩
        · intro t ht1 ht2; rw [show t = i - 1 by omega]; exact h3p
        · intro t ht1 ht2; exact h4 t (by omega) ht2
      · refine ⟨by omega, hjr, i - 1, by omega, by omega, fun _ h1 h2 ↦ by omega, ?_⟩
        intro t ht1 ht2
        by_cases hteq : t = i - 1
        · subst hteq; omega
        · exact h4 t (by omega) ht2
    have hgi3 : unitCountAt X i = 3 := h3 i le_rfl hki
    have hprev4 : 4 ≤ unitCountAt X (i - 1) := by
      have hprev := hge3 (i - 1) (by omega)
      by_contra hlt
      have h3p : unitCountAt X (i - 1) = 3 := by omega
      apply hleft hi0
      refine ⟨by omega, hjr, k, by omega, hkj, ?_, h4⟩
      intro t ht1 ht2
      by_cases hteq : t = i - 1
      · subst hteq; exact h3p
      · exact h3 t (by omega) ht2
    exact ⟨hprev4, hgi3⟩
  · intro hjlt
    have hnext3 : unitCountAt X (j + 1) = 3 := by
      have hnext := hge3 (j + 1) hjlt
      by_contra hne
      have hnext4 : 4 ≤ unitCountAt X (j + 1) := by omega
      apply hright hjlt
      refine ⟨by omega, hjlt, k, hik, by omega, h3, ?_⟩
      intro t ht1 ht2
      by_cases hteq : t = j + 1
      · subst hteq; exact hnext4
      · exact h4 t ht1 (by omega)
    have hkj' : k ≤ j := by
      by_contra hgt
      have hkeq : k = j + 1 := by omega
      apply hright hjlt
      refine ⟨by omega, hjlt, j + 2, by omega, le_rfl, ?_, fun _ h1 h2 ↦ by omega⟩
      intro t ht1 ht2
      by_cases hteq : t = j + 1
      · subst hteq; exact hnext3
      · exact h3 t ht1 (by omega)
    exact ⟨h4 j hkj' le_rfl, hnext3⟩

private lemma exists_block_ending_at {r : ℕ} (hr : 1 ≤ r) {X : Set (LowerBoundVert r)}
    (hX : (lowerBoundGraph r hr).IsVertexCover X) {j : ℕ} (hjr : j < r)
    (hright : j + 1 < r → 4 ≤ unitCountAt X j ∧ unitCountAt X (j + 1) = 3) :
    ∃ i : ℕ, IsBlock X i j := by
  classical
  have hge3 : ∀ t < r, 3 ≤ unitCountAt X t := fun t ht ↦ by
    dsimp [unitCountAt]; simp only [ht, ↓reduceDIte]; exact three_le_unitGuardCount hr hX ⟨t, ht⟩
  have hex : ∃ i : ℕ, HasBlockForm X i j := by
    refine ⟨j, le_rfl, hjr, ?_⟩
    by_cases h3j : unitCountAt X j = 3
    · exact ⟨j + 1, by omega, le_rfl,
        fun t h1 h2 ↦ by rw [show t = j by omega]; exact h3j,
        fun _ h1 h2 ↦ by omega⟩
    · have hj4 : 4 ≤ unitCountAt X j := by have := hge3 j hjr; omega
      exact ⟨j, le_rfl, by omega, fun _ h1 h2 ↦ by omega,
        fun t h1 h2 ↦ by rw [show t = j by omega]; exact hj4⟩
  let i := Nat.find hex
  have hi_le_j : i ≤ j := (Nat.find_spec hex).1
  refine ⟨i, Nat.find_spec hex, ?_, ?_⟩
  · intro hi0 hprev
    have hle := Nat.find_min' hex hprev
    omega
  · intro hjlt hnext
    obtain ⟨hj4, hj1_3⟩ := hright hjlt
    rcases hnext with ⟨_, _, k, _, _, h3, h4⟩
    by_cases hjk : j < k
    · have := h3 j hi_le_j hjk; omega
    · have := h4 (j + 1) (by omega) le_rfl; omega

private lemma block_three_prefix_le_two {r : ℕ} (hr : 1 ≤ r) {X : Set (LowerBoundVert r)}
    (hX : IsEternalVertexCoverConfig (lowerBoundGraph r hr) X) {i j k : ℕ}
    (hjr : j < r) (hkj : k ≤ j + 1)
    (h3 : ∀ t, i ≤ t → t < k → unitCountAt X t = 3) : k ≤ i + 2 := by
  by_contra hgt
  have hi2_lt : i + 2 < r := by omega
  have h0 : unitGuardCount X ⟨i, by omega⟩ = 3 := by
    have := h3 i le_rfl (by omega); dsimp [unitCountAt] at this
    simpa [show i < r by omega] using this
  have h1 : unitGuardCount X ⟨i + 1, by omega⟩ = 3 := by
    have := h3 (i + 1) (by omega) (by omega); dsimp [unitCountAt] at this
    simpa [show i + 1 < r by omega] using this
  have h2_ge4 := three_units_ge_four hr hX hi2_lt h0 h1
  have h2_eq3 : unitGuardCount X ⟨i + 2, hi2_lt⟩ = 3 := by
    have := h3 (i + 2) (by omega) (by omega); dsimp [unitCountAt] at this
    simpa [hi2_lt] using this
  omega

/-- **Observation `obs:block_prop`** (`main.tex:524-526`): Every unit belongs to some block, and
every block has at most two units with exactly 3 guards. -/
theorem block_cover_and_at_most_two_threes {r : ℕ} (hr : 1 ≤ r) {X : Set (LowerBoundVert r)}
    (hX : IsEternalVertexCoverConfig (lowerBoundGraph r hr) X) :
    (∀ t : ℕ, t < r → ∃ i j : ℕ, IsBlock X i j ∧ i ≤ t ∧ t ≤ j) ∧
    (∀ i j : ℕ, IsBlock X i j →
      ((Finset.Icc i j).filter (fun t ↦ unitCountAt X t = 3)).card ≤ 2) := by
  classical
  have hXvc := hX.isVertexCover
  constructor
  · intro t ht
    have hex_j : ∃ j : ℕ, t ≤ j ∧ j < r ∧
        (j + 1 < r → 4 ≤ unitCountAt X j ∧ unitCountAt X (j + 1) = 3) :=
      ⟨r - 1, by omega, by omega, fun h ↦ by omega⟩
    let j := Nat.find hex_j
    have ⟨htj, hjr, hjright⟩ := Nat.find_spec hex_j
    obtain ⟨i, hb⟩ := exists_block_ending_at hr hXvc hjr hjright
    have hij : i ≤ j := hb.1.1
    refine ⟨i, j, hb, ?_, htj⟩
    by_contra hlt
    have ⟨hi_prev4, hi_3⟩ := (isBlock_boundaries hr hXvc hb).1 (by omega)
    have hmin := Nat.find_min' hex_j (m := i - 1) ⟨by omega, by omega, fun _ ↦ ⟨hi_prev4, by
      have : i - 1 + 1 = i := by omega
      rwa [this]⟩⟩
    omega
  · intro i j hb
    rcases hb.1 with ⟨hij, hjr, k, hik, hkj, h3, h4⟩
    have hle2 : k ≤ i + 2 := block_three_prefix_le_two hr hX hjr hkj h3
    have hsub : (Finset.Icc i j).filter (fun t ↦ unitCountAt X t = 3) ⊆ Finset.Ico i k := by
      intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htI, ht3⟩
      rcases Finset.mem_Icc.mp htI with ⟨hti, htj⟩
      refine Finset.mem_Ico.mpr ⟨hti, ?_⟩
      by_contra hge
      have := h4 t (by omega) htj; omega
    calc ((Finset.Icc i j).filter (fun t ↦ unitCountAt X t = 3)).card
        ≤ (Finset.Ico i k).card := Finset.card_le_card hsub
      _ = k - i := Nat.card_Ico i k
      _ ≤ 2 := by omega

private lemma sum_Ico_split (f : ℕ → ℕ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    ∑ t ∈ Finset.Ico a c, f t =
      (∑ t ∈ Finset.Ico a b, f t) + (∑ t ∈ Finset.Ico b c, f t) := by
  rw [← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive a b c),
    Finset.Ico_union_Ico_eq_Ico hab hbc]

/-- **Lemma `lem:block_notlast`** (`main.tex:528-535`): In every non-last block `B = [i, j]`
(`j + 1 < r`), the average number of guards per unit is at least `3.5`, i.e.,
`7 * (j + 1 - i) ≤ 2 * ∑ t ∈ [i, j], η_X(U_t)`. -/
theorem block_notlast_sum_ge {r : ℕ} (hr : 1 ≤ r) {X : Set (LowerBoundVert r)}
    (hX : IsEternalVertexCoverConfig (lowerBoundGraph r hr) X)
    {i j : ℕ} (hb : IsBlock X i j) (hnotlast : j + 1 < r) :
    7 * (j + 1 - i) ≤ 2 * ∑ t ∈ Finset.Icc i j, unitCountAt X t := by
  have hXvc := hX.isVertexCover
  obtain ⟨hj4, hjnext3⟩ := (isBlock_boundaries hr hXvc hb).2 hnotlast
  rcases hb.1 with ⟨hij, hjr, k, hik, hkj, h3, h4⟩
  have hkj' : k ≤ j := by
    by_contra hgt
    have := h3 j hij (by omega); omega
  have hle2 : k ≤ i + 2 := block_three_prefix_le_two hr hX hjr hkj h3
  have hIcc_eq : Finset.Icc i j = Finset.Ico i (j + 1) := by ext t; simp
  have hsplit : ∑ t ∈ Finset.Icc i j, unitCountAt X t =
      (∑ t ∈ Finset.Ico i k, unitCountAt X t) + (∑ t ∈ Finset.Ico k (j + 1), unitCountAt X t) := by
    rw [hIcc_eq, sum_Ico_split _ hik (by omega)]
  have hsum3 : ∑ t ∈ Finset.Ico i k, unitCountAt X t = 3 * (k - i) := by
    calc ∑ t ∈ Finset.Ico i k, unitCountAt X t
        = ∑ _t ∈ Finset.Ico i k, 3 := Finset.sum_congr rfl fun t ht ↦
            h3 t (Finset.mem_Ico.mp ht).1 (Finset.mem_Ico.mp ht).2
      _ = (Finset.Ico i k).card * 3 := Finset.sum_const_nat fun _ _ ↦ rfl
      _ = 3 * (k - i) := by rw [Nat.card_Ico]; ring
  have hsum4 : 4 * (j + 1 - k) ≤ ∑ t ∈ Finset.Ico k (j + 1), unitCountAt X t := by
    calc 4 * (j + 1 - k)
        = (Finset.Ico k (j + 1)).card * 4 := by rw [Nat.card_Ico]; ring
      _ = ∑ _t ∈ Finset.Ico k (j + 1), 4 := (Finset.sum_const_nat fun _ _ ↦ rfl).symm
      _ ≤ ∑ t ∈ Finset.Ico k (j + 1), unitCountAt X t :=
          Finset.sum_le_sum fun t ht ↦ h4 t (Finset.mem_Ico.mp ht).1 (by
            have := (Finset.mem_Ico.mp ht).2; omega)
  by_cases hcase : k = i + 2 ∧ j = i + 2
  · rcases hcase with ⟨rfl, rfl⟩
    have hi3_lt : i + 3 < r := by omega
    have hr4 : 4 ≤ r := by omega
    have h0 : unitGuardCount X ⟨i, by omega⟩ = 3 := by
      have := h3 i le_rfl (by omega); dsimp [unitCountAt] at this
      simpa [show i < r by omega] using this
    have h1 : unitGuardCount X ⟨i + 1, by omega⟩ = 3 := by
      have := h3 (i + 1) (by omega) (by omega); dsimp [unitCountAt] at this
      simpa [show i + 1 < r by omega] using this
    have h3_next : unitGuardCount X ⟨i + 3, hi3_lt⟩ = 3 := by
      dsimp [unitCountAt] at hjnext3
      simpa [hi3_lt] using hjnext3
    have hfour := four_units_guard_lower_bound hr4 hX hi3_lt h0 h1
    have h2_ge5 : 5 ≤ unitCountAt X (i + 2) := by
      dsimp [unitCountAt]; simp only [show i + 2 < r by omega, ↓reduceDIte]
      rcases hfour with h5 | ⟨_, h4d⟩
      · exact h5
      · omega
    have hsum_single : ∑ t ∈ Finset.Ico (i + 2) (i + 2 + 1), unitCountAt X t =
        unitCountAt X (i + 2) := by simp
    rw [hsplit, hsum3, hsum_single]
    omega
  · rw [hsplit, hsum3]; omega

/-- **Lemma `lem:block_last`** (`main.tex:538-540`): In the last block `B = [i, r - 1]` of
`m = r - i` units, the total number of guards in `B` is at least `3.5m - 1`, i.e.,
`7 * (r - i) ≤ 2 * (∑ t ∈ [i, r - 1], η_X(U_t)) + 2`. -/
theorem block_last_sum_ge {r : ℕ} (hr : 1 ≤ r) {X : Set (LowerBoundVert r)}
    (hX : IsEternalVertexCoverConfig (lowerBoundGraph r hr) X)
    {i : ℕ} (hb : IsBlock X i (r - 1)) :
    7 * (r - i) ≤ 2 * (∑ t ∈ Finset.Icc i (r - 1), unitCountAt X t) + 2 := by
  rcases hb.1 with ⟨hij, hjr, k, hik, hkj, h3, h4⟩
  have hle2 : k ≤ i + 2 := block_three_prefix_le_two hr hX hjr hkj h3
  have hIcc_eq : Finset.Icc i (r - 1) = Finset.Ico i r := by ext t; simp; omega
  have hsplit : ∑ t ∈ Finset.Icc i (r - 1), unitCountAt X t =
      (∑ t ∈ Finset.Ico i k, unitCountAt X t) + (∑ t ∈ Finset.Ico k r, unitCountAt X t) := by
    rw [hIcc_eq, sum_Ico_split _ hik (by omega)]
  have hsum3 : ∑ t ∈ Finset.Ico i k, unitCountAt X t = 3 * (k - i) := by
    calc ∑ t ∈ Finset.Ico i k, unitCountAt X t
        = ∑ _t ∈ Finset.Ico i k, 3 := Finset.sum_congr rfl fun t ht ↦
            h3 t (Finset.mem_Ico.mp ht).1 (Finset.mem_Ico.mp ht).2
      _ = (Finset.Ico i k).card * 3 := Finset.sum_const_nat fun _ _ ↦ rfl
      _ = 3 * (k - i) := by rw [Nat.card_Ico]; ring
  have hsum4 : 4 * (r - k) ≤ ∑ t ∈ Finset.Ico k r, unitCountAt X t := by
    calc 4 * (r - k)
        = (Finset.Ico k r).card * 4 := by rw [Nat.card_Ico]; ring
      _ = ∑ _t ∈ Finset.Ico k r, 4 := (Finset.sum_const_nat fun _ _ ↦ rfl).symm
      _ ≤ ∑ t ∈ Finset.Ico k r, unitCountAt X t :=
          Finset.sum_le_sum fun t ht ↦ h4 t (Finset.mem_Ico.mp ht).1 (by
            have := (Finset.mem_Ico.mp ht).2; omega)
  rw [hsplit, hsum3]; omega

/-- **Theorem (`main.tex:544-550`, Part 1)**: For every `r ≥ 1`, `evc(G_r) ≥ 3.5r + 1`, i.e.,
`7 * r + 2 ≤ 2 * evcNat (lowerBoundGraph r hr)`. -/
theorem lowerBoundGraph_evc_ge {r : ℕ} (hr : 1 ≤ r) :
    7 * r + 2 ≤ 2 * evcNat (lowerBoundGraph r hr) := by
  classical
  obtain ⟨𝒞, h𝒞⟩ := exists_eternalVertexCoverClass_evcNat (lowerBoundGraph r hr)
  obtain ⟨h𝒞_cls, h𝒞_card⟩ := isEternalVertexCoverClassOfSize_iff.mp h𝒞
  obtain ⟨h𝒞_ne, _, _, _⟩ := isEternalVertexCoverClass_iff.mp h𝒞_cls
  obtain ⟨X, hXmem⟩ := h𝒞_ne
  have hXcfg : IsEternalVertexCoverConfig (lowerBoundGraph r hr) X :=
    isEternalVertexCoverConfig_iff.mpr ⟨𝒞, h𝒞_cls, hXmem⟩
  have hXvc : (lowerBoundGraph r hr).IsVertexCover X := hXcfg.isVertexCover
  have hXcard : (Finset.univ.filter (· ∈ X)).card = evcNat (lowerBoundGraph r hr) := by
    have htf : X.toFinset = Finset.univ.filter (· ∈ X) := by ext v; simp
    have h1 : (X.toFinset.card : ℕ∞) = X.encard := by
      rw [← Set.encard_coe_eq_coe_finsetCard, Set.coe_toFinset]
    rw [htf, h𝒞_card X hXmem] at h1
    exact Nat.cast_injective h1
  have hprefix : ∀ m : ℕ, m < r →
      (0 < m → 4 ≤ unitCountAt X (m - 1) ∧ unitCountAt X m = 3) →
      7 * m ≤ 2 * ∑ t ∈ Finset.range m, unitCountAt X t := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hmr hbd
      by_cases hm0 : m = 0
      · subst hm0; simp
      · obtain ⟨hm_prev4, hm_3⟩ := hbd (by omega)
        obtain ⟨i, hb⟩ := exists_block_ending_at hr hXvc (j := m - 1) (by omega) (fun _ ↦ by
          have : m - 1 + 1 = m := by omega
          rw [this]; exact ⟨hm_prev4, hm_3⟩)
        have hbl := block_notlast_sum_ge hr hXcfg hb (by omega)
        have hIcc : Finset.Icc i (m - 1) = Finset.Ico i m := by ext t; simp; omega
        rw [hIcc] at hbl
        have him : i ≤ m := by have := hb.1.1; omega
        have hsplit : ∑ t ∈ Finset.range m, unitCountAt X t =
            (∑ t ∈ Finset.range i, unitCountAt X t) +
            (∑ t ∈ Finset.Ico i m, unitCountAt X t) := by
          have hr1 : Finset.range m = Finset.Ico 0 m := by ext t; simp
          have hr2 : Finset.range i = Finset.Ico 0 i := by ext t; simp
          rw [hr1, hr2, sum_Ico_split _ (Nat.zero_le i) him]
        have hprev_sum : 7 * i ≤ 2 * ∑ t ∈ Finset.range i, unitCountAt X t := by
          by_cases hi0 : i = 0
          · subst hi0; simp
          · exact ih i (by have := hb.1.1; omega) (by omega)
              (fun _ ↦ (isBlock_boundaries hr hXvc hb).1 (by omega))
        rw [hsplit]; omega
  obtain ⟨i, hb_last⟩ := exists_block_ending_at hr hXvc (j := r - 1) (by omega) (fun h ↦ by omega)
  have hlast := block_last_sum_ge hr hXcfg hb_last
  have hIcc_r : Finset.Icc i (r - 1) = Finset.Ico i r := by ext t; simp; omega
  rw [hIcc_r] at hlast
  have hir : i ≤ r := by have := hb_last.1.1; omega
  have hsplit_r : ∑ t ∈ Finset.range r, unitCountAt X t =
      (∑ t ∈ Finset.range i, unitCountAt X t) + (∑ t ∈ Finset.Ico i r, unitCountAt X t) := by
    have hr1 : Finset.range r = Finset.Ico 0 r := by ext t; simp
    have hr2 : Finset.range i = Finset.Ico 0 i := by ext t; simp
    rw [hr1, hr2, sum_Ico_split _ (Nat.zero_le i) hir]
  have hprev_i : 7 * i ≤ 2 * ∑ t ∈ Finset.range i, unitCountAt X t := by
    by_cases hi0 : i = 0
    · subst hi0; simp
    · exact hprefix i (by have := hb_last.1.1; omega)
        (fun _ ↦ (isBlock_boundaries hr hXvc hb_last).1 (by omega))
  have hsum_fin : ∑ i : Fin r, unitGuardCount X i = ∑ t ∈ Finset.range r, unitCountAt X t := by
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp [unitCountAt]
  have hpart := card_eq_xyzGuardCount_add_sum_unitGuardCount X
  have hxyz := two_le_xyzGuardCount hr hXvc
  omega

/-- **Theorem (`main.tex:544-550`, Part 2)**: For every `ε > 0`, there exists `r ≥ 1` such that
`evc(G_r) / mvc(G_r) ≥ 7 / 6 - ε`. -/
theorem exists_lowerBoundGraph_ratio_ge {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℕ) (hr : 1 ≤ r),
      (evcNat (lowerBoundGraph r hr) : ℝ) / (mvc (lowerBoundGraph r hr) : ℝ) ≥ 7 / 6 - ε := by
  obtain ⟨r, hr_gt⟩ := exists_nat_gt (1 / ε)
  refine ⟨r + 1, by omega, ?_⟩
  have hmvc : mvc (lowerBoundGraph (r + 1) (by omega)) = 3 * (r + 1) + 2 :=
    mvc_lowerBoundGraph (by omega)
  have hevc : 7 * (r + 1) + 2 ≤ 2 * evcNat (lowerBoundGraph (r + 1) (by omega)) :=
    lowerBoundGraph_evc_ge (by omega)
  rw [hmvc]
  have hden : (0 : ℝ) < (3 * (r + 1) + 2 : ℕ) := by positivity
  rw [ge_iff_le, le_div_iff₀ hden]
  have hevcR : (7 : ℝ) * ((r : ℝ) + 1) + 2 ≤
      2 * (evcNat (lowerBoundGraph (r + 1) (by omega)) : ℝ) := by
    exact_mod_cast hevc
  have hr_eps : 1 < (r : ℝ) * ε := by
    have := (div_lt_iff₀ hε).mp hr_gt
    linarith
  have hcast_den : ((3 * (r + 1) + 2 : ℕ) : ℝ) = 3 * ((r : ℝ) + 1) + 2 := by push_cast; ring
  rw [hcast_den]
  nlinarith

/-- **Theorem (`main.tex:544-550`, Part 3)**: `ρ(ℋ) ≥ 7 / 6`. -/
theorem seven_sixths_le_rho_halin : (7 / 6 : ℝ) ≤ rho HalinFamily := by
  refine le_rho_of_forall_lt (B := 3 / 2) ?_ ?_
  · intro q hq _
    induction q using Quotient.ind with
    | _ G =>
      rcases isHalin_iff.mp ((mem_halinFamily_mk G).mp hq) with ⟨H, hG⟩
      rw [UnlabeledGraph.evc_mk, UnlabeledGraph.mvc_mk, ← hG]
      have h23 : 2 * evcNat H.graph ≤ 3 * mvc H.graph := by
        have h1 := (halin_general_bounds H).2.2.2
        have h2 := evcNat_le_algo1Size H
        omega
      have hpos : (0 : ℝ) < (mvc H.graph : ℝ) := by
        have := H.two_le_mvc; positivity
      rw [div_le_iff₀ hpos]
      have hcast : (2 : ℝ) * (evcNat H.graph : ℝ) ≤ (3 : ℝ) * (mvc H.graph : ℝ) := by
        exact_mod_cast h23
      linarith
  · intro t ht
    let ε : ℝ := 7 / 6 - t
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    let seq : ℕ → UnlabeledGraph :=
      fun n ↦ toUnlabeled (lowerBoundGraph (N + 1 + n) (by omega))
    have hseq_inj : Function.Injective seq := by
      intro a b hab
      have hord := congrArg UnlabeledGraph.order hab
      simp only [seq, UnlabeledGraph.order_toUnlabeled, card_lowerBoundVert] at hord
      omega
    have hsub : Set.range seq ⊆
        { G ∈ HalinFamily | 0 < G.mvc ∧ (G.evc : ℝ) / (G.mvc : ℝ) ≥ t } := by
      rintro _ ⟨n, rfl⟩
      refine ⟨toUnlabeled_mem_halinFamily (isHalin_lowerBoundGraph (N + 1 + n) (by omega)), ?_, ?_⟩
      · rw [UnlabeledGraph.mvc_toUnlabeled, mvc_lowerBoundGraph (by omega)]; omega
      · rw [UnlabeledGraph.evc_toUnlabeled, UnlabeledGraph.mvc_toUnlabeled,
          mvc_lowerBoundGraph (by omega)]
        have hevc : 7 * (N + 1 + n) + 2 ≤ 2 * evcNat (lowerBoundGraph (N + 1 + n) (by omega)) :=
          lowerBoundGraph_evc_ge (by omega)
        have hden : (0 : ℝ) < (3 * (N + 1 + n) + 2 : ℕ) := by positivity
        rw [ge_iff_le, le_div_iff₀ hden]
        have hevcR : (7 : ℝ) * ((N : ℝ) + 1 + (n : ℝ)) + 2 ≤
            2 * (evcNat (lowerBoundGraph (N + 1 + n) (by omega)) : ℝ) := by
          exact_mod_cast hevc
        have hN_eps : 1 < (N : ℝ) * ε := by
          have := (div_lt_iff₀ hε).mp hN; linarith
        have hcast_den : ((3 * (N + 1 + n) + 2 : ℕ) : ℝ) =
            3 * ((N : ℝ) + 1 + (n : ℝ)) + 2 := by push_cast; ring
        rw [hcast_den]
        have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        dsimp [ε] at hN_eps
        nlinarith
    exact (Set.infinite_range_of_injective hseq_inj).mono hsub

/-- Combined asymptotic bounds for Halin graphs (`main.tex:152`): `7 / 6 ≤ ρ(ℋ) ≤ 3 / 2`. -/
theorem rho_halin_bounds : (7 / 6 : ℝ) ≤ rho HalinFamily ∧ rho HalinFamily ≤ 3 / 2 :=
  ⟨seven_sixths_le_rho_halin, rho_halin_le_three_halves⟩

end BlockDecomposition

end Papers.arxiv_2607_23155
