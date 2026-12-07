module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Klazar, "Thomassen's proof and
   Filippov's proof of the Weak Jordan Theorem", arXiv:2604.04296 (v4),
   https://arxiv.org/abs/2604.04296. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04296.Basic

import Papers.arxiv_2604_04296.Auxiliary
import Papers.arxiv_2604_04296.ThomassenCorners
import Papers.arxiv_2604_04296.ThomassenCollar
import Papers.arxiv_2604_04296.ThomassenSides

/-!
# Non-Existence of Piecewise-Linear $K_{3,3}$-Configurations

Formalization of Claim 2 of Martin Klazar's *"Thomassen's proof and Filippov's proof of the
Weak Jordan Theorem"* (`arXiv:2604.04296v4`, Section 2, lines 687–721), under standard Lean
axioms:

- 4-cycle PL circuit construction `isPLCircuit_cycle4` and its closed trace formula
  `intervalImage_cycle4`, together with corner velocity decompositions at `1/4` and `3/4`.
- Symmetric `ZMod 6`-indexed PL arc system for a hypothetical `IsPLK33Config U V f a b`,
  forming a 6-cycle PL circuit `C` and placing the three diagonal chords in `LeftRegion C 0 1`
  or `RightRegion C 0 1`.
- Pigeonhole selection of two adjacent chords on the same side of `C` and Thomassen's 4-cycle
  contradiction `not_isPLK33Config`.

## Main declarations

- `Papers.arxiv_2604_04296.isPLCircuit_cycle4`,
  `Papers.arxiv_2604_04296.intervalImage_cycle4`
- `Papers.arxiv_2604_04296.not_isPLK33Config`

## Source correspondence

- `ThoFilPr.tex` (`\label{sec_Thomassen}`, lines 687–721):
  Claim 2 (non-existence of PL $K_{3,3}$-configurations).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2604_04296

open Set

/-! ### Disjointness Helpers and 4-Cycle PL Circuits -/

private lemma intervalImage_eq_openImage_union_endpoints (f : ℝ → Plane) :
    intervalImage f 0 1 = openImage f 0 1 ∪ {f 0, f 1} := by
  ext y
  simp only [mem_intervalImage_iff, mem_openImage_iff, mem_union, mem_insert_iff,
    mem_singleton_iff]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    rcases eq_or_lt_of_le ht0 with rfl | h0
    · exact Or.inr (Or.inl rfl)
    · rcases eq_or_lt_of_le ht1 with rfl | h1
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl ⟨t, ⟨h0, h1⟩, rfl⟩
  · rintro (⟨t, ht, rfl⟩ | rfl | rfl)
    · exact ⟨t, Ioo_subset_Icc_self ht, rfl⟩
    · exact ⟨0, left_mem_Icc.mpr zero_le_one, rfl⟩
    · exact ⟨1, right_mem_Icc.mpr zero_le_one, rfl⟩

private lemma image_Ioc_eq_openImage_union_right (f : ℝ → Plane) :
    f '' Ioc 0 1 = openImage f 0 1 ∪ {f 1} := by
  ext y
  simp only [mem_image, mem_Ioc, mem_openImage_iff, mem_union, mem_singleton_iff]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    rcases eq_or_lt_of_le ht1 with rfl | h1
    · exact Or.inr rfl
    · exact Or.inl ⟨t, ⟨ht0, h1⟩, rfl⟩
  · rintro (⟨t, ht, rfl⟩ | rfl)
    · exact ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩
    · exact ⟨1, ⟨zero_lt_one, le_rfl⟩, rfl⟩

private lemma disjoint_intervalImage_image_Ioc {a b : ℝ → Plane}
    (hab_ne : a 0 ≠ b 1) (ha_ep : a 1 ≠ b 1)
    (ha_not : b 1 ∉ openImage a 0 1)
    (hb_not0 : a 0 ∉ openImage b 0 1) (hb_not1 : a 1 ∉ openImage b 0 1)
    (ho : Disjoint (openImage a 0 1) (openImage b 0 1)) :
    Disjoint (intervalImage a 0 1) (b '' Ioc 0 1) := by
  rw [intervalImage_eq_openImage_union_endpoints, image_Ioc_eq_openImage_union_right,
    disjoint_left]
  simp only [mem_union, mem_insert_iff, mem_singleton_iff]
  rintro x (hx | hx | hx) (hx' | hx1)
  · exact Set.disjoint_left.mp ho hx hx'
  · exact ha_not (hx1 ▸ hx)
  · exact hb_not0 (hx ▸ hx')
  · exact hab_ne (hx.symm.trans hx1)
  · exact hb_not1 (hx ▸ hx')
  · exact ha_ep (hx.symm.trans hx1)

private lemma disjoint_intervalImage_openImage {a b : ℝ → Plane}
    (hb_not0 : a 0 ∉ openImage b 0 1) (hb_not1 : a 1 ∉ openImage b 0 1)
    (ho : Disjoint (openImage a 0 1) (openImage b 0 1)) :
    Disjoint (intervalImage a 0 1) (openImage b 0 1) := by
  rw [intervalImage_eq_openImage_union_endpoints, disjoint_left]
  simp only [mem_union, mem_insert_iff, mem_singleton_iff]
  rintro x (hx | rfl | rfl) hx'
  · exact Set.disjoint_left.mp ho hx hx'
  · exact hb_not0 hx'
  · exact hb_not1 hx'

/-- Concatenating four interior-disjoint PL arcs `a₀, a₁, a₂, a₃` on `[0, 1]` around four
distinct vertices yields a PL circuit on `[0, 1]`. -/
theorem isPLCircuit_cycle4 {a₀ a₁ a₂ a₃ : ℝ → Plane}
    (ha₀ : IsPLArc a₀ 0 1) (ha₁ : IsPLArc a₁ 0 1)
    (ha₂ : IsPLArc a₂ 0 1) (ha₃ : IsPLArc a₃ 0 1)
    (h01 : a₀ 1 = a₁ 0) (h12 : a₁ 1 = a₂ 0)
    (h23 : a₂ 1 = a₃ 0) (h30 : a₃ 1 = a₀ 0)
    (hne02 : a₀ 0 ≠ a₂ 0) (hne13 : a₁ 0 ≠ a₃ 0)
    (hv : ∀ i j : Fin 4,
      (![a₀, a₁, a₂, a₃] j) 0 ∉ openImage (![a₀, a₁, a₂, a₃] i) 0 1)
    (ho : ∀ i j : Fin 4, i ≠ j →
      Disjoint (openImage (![a₀, a₁, a₂, a₃] i) 0 1)
        (openImage (![a₀, a₁, a₂, a₃] j) 0 1)) :
    IsPLCircuit (concat (concat a₀ a₁ 0 1) (concat a₂ a₃ 0 1) 0 1) 0 1 := by
  have ha₀₁_pl : IsPLMap (concat a₀ a₁ 0 1) 0 1 := ha₀.1.concat ha₁.1 h01
  have ha₂₃_pl : IsPLMap (concat a₂ a₃ 0 1) 0 1 := ha₂.1.concat ha₃.1 h23
  have h0123_join : concat a₀ a₁ 0 1 1 = concat a₂ a₃ 0 1 0 := by simp [h12]
  have ha₁_ne : a₁ 0 ≠ a₂ 0 := h12 ▸ ha₁.2.endpoints_ne
  have ha₃_ne : a₃ 0 ≠ a₀ 0 := h30 ▸ ha₃.2.endpoints_ne
  have ha₀₁_arc : IsArc (concat a₀ a₁ 0 1) 0 1 := by
    refine ha₀.2.concat ha₁.2 h01 (disjoint_intervalImage_image_Ioc
      (h12 ▸ hne02) (h01 ▸ ha₁.2.endpoints_ne) ?_ ?_ ?_ (ho 0 1 (by decide)))
    · simpa [h12] using hv 0 2
    · simpa using hv 1 0
    · simpa [h01] using hv 1 1
  have ha₂₃_arc : IsArc (concat a₂ a₃ 0 1) 0 1 := by
    refine ha₂.2.concat ha₃.2 h23 (disjoint_intervalImage_image_Ioc
      (h30 ▸ hne02.symm) (h23 ▸ ha₃.2.endpoints_ne) ?_ ?_ ?_ (ho 2 3 (by decide)))
    · simpa [h30] using hv 2 0
    · simpa using hv 3 2
    · simpa [h23] using hv 3 3
  refine ⟨ha₀₁_pl.concat ha₂₃_pl h0123_join,
    ha₀₁_arc.concat_circuit ha₂₃_arc h0123_join (by simp [h30]) ?_⟩
  rw [intervalImage_concat a₀ a₁ zero_lt_one h01, openImage_concat a₂ a₃ zero_lt_one,
    disjoint_left]
  simp only [mem_union, mem_singleton_iff]
  rintro x (hx | hx) ((hx' | hx1) | hx')
  · exact Set.disjoint_left.mp (disjoint_intervalImage_openImage (by simpa using hv 2 0)
      (by simpa [h01] using hv 2 1) (ho 0 2 (by decide))) hx hx'
  · subst hx1
    rw [intervalImage_eq_openImage_union_endpoints, h23, h01] at hx
    rcases hx with hx | h | h
    · exact hv 0 3 hx
    · exact ha₃_ne h
    · exact hne13 h.symm
  · exact Set.disjoint_left.mp (disjoint_intervalImage_openImage (by simpa using hv 3 0)
      (by simpa [h01] using hv 3 1) (ho 0 3 (by decide))) hx hx'
  · exact Set.disjoint_left.mp (disjoint_intervalImage_openImage (by simpa using hv 2 1)
      (by simpa [h12] using hv 2 2) (ho 1 2 (by decide))) hx hx'
  · subst hx1
    rw [intervalImage_eq_openImage_union_endpoints, h23, h12] at hx
    rcases hx with hx | h | h
    · exact hv 1 3 hx
    · exact hne13 h.symm
    · exact ha₂.2.endpoints_ne (by simpa [h23] using h.symm)
  · exact Set.disjoint_left.mp (disjoint_intervalImage_openImage (by simpa using hv 3 1)
      (by simpa [h12] using hv 3 2) (ho 1 3 (by decide))) hx hx'

/-- Closed trace decomposition of the 4-cycle concatenation on `[0, 1]`. -/
theorem intervalImage_cycle4 {a₀ a₁ a₂ a₃ : ℝ → Plane}
    (h01 : a₀ 1 = a₁ 0) (h12 : a₁ 1 = a₂ 0) (h23 : a₂ 1 = a₃ 0) :
    intervalImage (concat (concat a₀ a₁ 0 1) (concat a₂ a₃ 0 1) 0 1) 0 1 =
      intervalImage a₀ 0 1 ∪ intervalImage a₁ 0 1 ∪
        (intervalImage a₂ 0 1 ∪ intervalImage a₃ 0 1) := by
  rw [intervalImage_concat _ _ zero_lt_one (by simp [h12]),
    intervalImage_concat a₀ a₁ zero_lt_one h01, intervalImage_concat a₂ a₃ zero_lt_one h23]

private lemma cycle4_quarter_apply {a₀ a₁ a₂ a₃ : ℝ → Plane} (h01 : a₀ 1 = a₁ 0) :
    concat (concat a₀ a₁ 0 1) (concat a₂ a₃ 0 1) 0 1 (1 / 4) = a₁ 0 := by
  rw [concat_apply_le _ _ (by norm_num), concat_apply_le _ _ (by norm_num)]
  norm_num [h01]

private lemma cycle4_three_quarters_apply {a₀ a₁ a₂ a₃ : ℝ → Plane}
    (h12 : a₁ 1 = a₂ 0) (h23 : a₂ 1 = a₃ 0) :
    concat (concat a₀ a₁ 0 1) (concat a₂ a₃ 0 1) 0 1 (3 / 4) = a₃ 0 := by
  rw [concat_apply_ge _ _ (by simp [h12]) (by norm_num), concat_apply_le _ _ (by norm_num)]
  norm_num [h23]

private lemma isCircuitDirsAt_cycle4_quarter {a₀ a₁ a₂ a₃ : ℝ → Plane} {v_in v_out : Plane}
    (h01 : a₀ 1 = a₁ 0) (hin : IsLeftVel a₀ 0 1 v_in) (hout : IsRightVel a₁ 1 0 v_out) :
    IsCircuitDirsAt (concat (concat a₀ a₁ 0 1) (concat a₂ a₃ 0 1) 0 1) 0 1 (1 / 4)
      ((4 : ℝ) • v_in) ((4 : ℝ) • v_out) := by
  rw [isCircuitDirsAt_def]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · have hR := hout.of_concat_mid h01
    rw [show ((0 + 1) / 2 : ℝ) = 2 * (1 / 4) - 0 by norm_num] at hR
    have hR2 := hR.of_concat_lt_mid (g := concat a₂ a₃ 0 1) zero_lt_one
      (by norm_num : (1 / 4 : ℝ) < (0 + 1) / 2)
    rwa [smul_smul, show (2 : ℝ) * 2 = 4 by norm_num] at hR2
  · simp only [show (1 / 4 : ℝ) ≠ 0 by norm_num, ↓reduceIte]
    have hL := hin.of_concat_mid (g := a₁)
    rw [show ((0 + 1) / 2 : ℝ) = 2 * (1 / 4) - 0 by norm_num] at hL
    have hL2 := hL.of_concat_le_mid (g := concat a₂ a₃ 0 1)
      (by norm_num : (1 / 4 : ℝ) ≤ (0 + 1) / 2)
    rwa [smul_smul, show (2 : ℝ) * 2 = 4 by norm_num] at hL2

private lemma isCircuitDirsAt_cycle4_three_quarters {a₀ a₁ a₂ a₃ : ℝ → Plane} {v_in v_out : Plane}
    (h12 : a₁ 1 = a₂ 0) (h23 : a₂ 1 = a₃ 0)
    (hin : IsLeftVel a₂ 0 1 v_in) (hout : IsRightVel a₃ 1 0 v_out) :
    IsCircuitDirsAt (concat (concat a₀ a₁ 0 1) (concat a₂ a₃ 0 1) 0 1) 0 1 (3 / 4)
      ((4 : ℝ) • v_in) ((4 : ℝ) • v_out) := by
  have h0123 : concat a₀ a₁ 0 1 1 = concat a₂ a₃ 0 1 0 := by simp [h12]
  rw [isCircuitDirsAt_def]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · have hR := hout.of_concat_mid h23
    rw [show ((0 + 1) / 2 : ℝ) = 2 * (3 / 4) - 1 by norm_num] at hR
    have hR2 := hR.of_concat_mid_le h0123 (by norm_num : (0 + 1) / 2 ≤ (3 / 4 : ℝ))
    rwa [smul_smul, show (2 : ℝ) * 2 = 4 by norm_num] at hR2
  · simp only [show (3 / 4 : ℝ) ≠ 0 by norm_num, ↓reduceIte]
    have hL := hin.of_concat_mid (g := a₃)
    rw [show ((0 + 1) / 2 : ℝ) = 2 * (3 / 4) - 1 by norm_num] at hL
    have hL2 := hL.of_concat_mid_lt zero_lt_one h0123
      (by norm_num : (0 + 1) / 2 < (3 / 4 : ℝ))
    rwa [smul_smul, show (2 : ℝ) * 2 = 4 by norm_num] at hL2

/-! ### `ZMod 6` Arithmetic and Symmetric PL Arc System -/

private lemma zmod6_cases {P : ZMod 6 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (h3 : P 3) (h4 : P 4) (h5 : P 5) : ∀ m : ZMod 6, P m := by
  intro m
  fin_cases m <;> assumption

private def zmod6Val {α : Type*} (x₀ x₁ x₂ x₃ x₄ x₅ : α) (m : ZMod 6) : α :=
  match m.val with
  | 0 => x₀
  | 1 => x₁
  | 2 => x₂
  | 3 => x₃
  | 4 => x₄
  | _ => x₅

private lemma zmod6Val_0 {α : Type*} (x₀ x₁ x₂ x₃ x₄ x₅ : α) :
    zmod6Val x₀ x₁ x₂ x₃ x₄ x₅ 0 = x₀ := rfl

private lemma zmod6Val_1 {α : Type*} (x₀ x₁ x₂ x₃ x₄ x₅ : α) :
    zmod6Val x₀ x₁ x₂ x₃ x₄ x₅ 1 = x₁ := by
  have h : (1 : ZMod 6).val = 1 := by decide
  simp [zmod6Val, h]

private lemma zmod6Val_2 {α : Type*} (x₀ x₁ x₂ x₃ x₄ x₅ : α) :
    zmod6Val x₀ x₁ x₂ x₃ x₄ x₅ 2 = x₂ := by
  have h : (2 : ZMod 6).val = 2 := by decide
  simp [zmod6Val, h]

private lemma zmod6Val_3 {α : Type*} (x₀ x₁ x₂ x₃ x₄ x₅ : α) :
    zmod6Val x₀ x₁ x₂ x₃ x₄ x₅ 3 = x₃ := by
  have h : (3 : ZMod 6).val = 3 := by decide
  simp [zmod6Val, h]

private lemma zmod6Val_4 {α : Type*} (x₀ x₁ x₂ x₃ x₄ x₅ : α) :
    zmod6Val x₀ x₁ x₂ x₃ x₄ x₅ 4 = x₄ := by
  have h : (4 : ZMod 6).val = 4 := by decide
  simp [zmod6Val, h]

private lemma zmod6Val_5 {α : Type*} (x₀ x₁ x₂ x₃ x₄ x₅ : α) :
    zmod6Val x₀ x₁ x₂ x₃ x₄ x₅ 5 = x₅ := by
  have h : (5 : ZMod 6).val = 5 := by decide
  simp [zmod6Val, h]

private lemma zmod6_even_eq :
    ∀ i : ZMod 6, i.val % 2 = 0 → i = 0 ∨ i = 2 ∨ i = 4 := by decide

private lemma zmod6_odd_eq :
    ∀ i : ZMod 6, i.val % 2 = 1 → i = 1 ∨ i = 3 ∨ i = 5 := by decide

private lemma zmod6_parity_add_one : ∀ m : ZMod 6, (m.val + (m + 1).val) % 2 = 1 := by decide

private lemma zmod6_parity_add_three : ∀ m : ZMod 6, (m.val + (m + 3).val) % 2 = 1 := by decide

private lemma zmod6_parity_sub_one : ∀ m : ZMod 6, ((m - 1).val + m.val) % 2 = 1 := by decide

private lemma zmod6_parity_one_two :
    ∀ m : ZMod 6, ((m + 1).val + (m + 2).val) % 2 = 1 := by decide

private lemma zmod6_parity_two_three :
    ∀ m : ZMod 6, ((m + 2).val + (m + 3).val) % 2 = 1 := by decide

private lemma zmod6_parity_three_zero :
    ∀ m : ZMod 6, ((m + 3).val + m.val) % 2 = 1 := by decide

private lemma zmod6_parity_one_four :
    ∀ m : ZMod 6, ((m + 1).val + (m + 4).val) % 2 = 1 := by decide

private lemma zmod6_parity_three_four :
    ∀ m : ZMod 6, ((m + 3).val + (m + 4).val) % 2 = 1 := by decide

private lemma zmod6_parity_four_three :
    ∀ m : ZMod 6, ((m + 4).val + (m + 3).val) % 2 = 1 := by decide

private lemma zmod6_add_four_ne :
    ∀ m : ZMod 6, m + 4 ≠ m ∧ m + 4 ≠ m + 1 ∧ m + 4 ≠ m + 2 ∧ m + 4 ≠ m + 3 := by decide

private lemma zmod6_cycle4_diag_ne : ∀ m : ZMod 6, m ≠ m + 2 ∧ m + 1 ≠ m + 3 := by decide

private lemma zmod6_chord_ne_cycle6 :
    ∀ k j : ZMod 6, ¬ ((j = k ∧ j + 1 = k + 3) ∨ (j = k + 3 ∧ j + 1 = k)) := by decide

private lemma zmod6_edge_pair_ne :
    ∀ j k : ZMod 6, j ≠ k → ¬ ((j = k ∧ j + 1 = k + 1) ∨ (j = k + 1 ∧ j + 1 = k)) := by decide

private def zmod6Cycle4Edge (m : ZMod 6) (i : Fin 4) : ZMod 6 × ZMod 6 :=
  match i.val with
  | 0 => (m, m + 1)
  | 1 => (m + 1, m + 2)
  | 2 => (m + 2, m + 3)
  | _ => (m + 3, m)

private lemma zmod6_cycle4_edge_parity :
    ∀ (m : ZMod 6) (i : Fin 4),
      ((zmod6Cycle4Edge m i).1.val + (zmod6Cycle4Edge m i).2.val) % 2 = 1 := by
  decide

private lemma zmod6_cycle4_edge_disj :
    ∀ (m : ZMod 6) (i j : Fin 4), i ≠ j →
      ¬ (((zmod6Cycle4Edge m i).1 = (zmod6Cycle4Edge m j).1 ∧
          (zmod6Cycle4Edge m i).2 = (zmod6Cycle4Edge m j).2) ∨
        ((zmod6Cycle4Edge m i).1 = (zmod6Cycle4Edge m j).2 ∧
          (zmod6Cycle4Edge m i).2 = (zmod6Cycle4Edge m j).1)) := by
  decide

private noncomputable def k33Arc (f : Plane → Plane → ℝ → Plane) (a b : ℝ)
    (u : ZMod 6 → Plane) (i j : ZMod 6) : ℝ → Plane :=
  if i.val % 2 = 0 then reparam (f (u i) (u j)) a b 0 1
  else reverseCurve (reparam (f (u j) (u i)) a b 0 1) 0 1

private lemma k33Arc_even {f : Plane → Plane → ℝ → Plane} {a b : ℝ} {u : ZMod 6 → Plane}
    {i j : ZMod 6} (hi : i.val % 2 = 0) :
    k33Arc f a b u i j = reparam (f (u i) (u j)) a b 0 1 := by
  rw [k33Arc, ite_eq_left_iff]
  intro h; exact absurd hi h

private lemma k33Arc_odd {f : Plane → Plane → ℝ → Plane} {a b : ℝ} {u : ZMod 6 → Plane}
    {i j : ZMod 6} (hi : i.val % 2 = 1) :
    k33Arc f a b u i j = reverseCurve (reparam (f (u j) (u i)) a b 0 1) 0 1 := by
  rw [k33Arc, ite_eq_right_iff]
  intro h; omega

private lemma zmod6_parity_other {i j : ZMod 6} (hij : (i.val + j.val) % 2 = 1) :
    (i.val % 2 = 0 ∧ j.val % 2 = 1) ∨ (i.val % 2 = 1 ∧ j.val % 2 = 0) := by
  omega

private lemma k33Arc_isPLArc {U V : Set Plane} {f : Plane → Plane → ℝ → Plane} {a b : ℝ}
    (hcfg : IsPLK33Config U V f a b) {u : ZMod 6 → Plane}
    (huU : ∀ i : ZMod 6, i.val % 2 = 0 → u i ∈ U)
    (huV : ∀ i : ZMod 6, i.val % 2 = 1 → u i ∈ V)
    {i j : ZMod 6} (hij : (i.val + j.val) % 2 = 1) :
    IsPLArc (k33Arc f a b u i j) 0 1 := by
  rcases zmod6_parity_other hij with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · rw [k33Arc_even hi]
    exact ⟨(hcfg.2 (u i) (huU i hi) (u j) (huV j hj)).reparam zero_lt_one,
      (hcfg.1.2.2.2.2.1 (u i) (huU i hi) (u j) (huV j hj)).1.reparam zero_lt_one⟩
  · rw [k33Arc_odd hi]
    exact ⟨(hcfg.2 (u j) (huU j hj) (u i) (huV i hi)).reparam zero_lt_one |>.reverseCurve,
      (hcfg.1.2.2.2.2.1 (u j) (huU j hj) (u i) (huV i hi)).1.reparam zero_lt_one |>.reverseCurve⟩

private lemma k33Arc_left {U V : Set Plane} {f : Plane → Plane → ℝ → Plane} {a b : ℝ}
    (hcfg : IsPLK33Config U V f a b) {u : ZMod 6 → Plane}
    (huU : ∀ i : ZMod 6, i.val % 2 = 0 → u i ∈ U)
    (huV : ∀ i : ZMod 6, i.val % 2 = 1 → u i ∈ V)
    {i j : ZMod 6} (hij : (i.val + j.val) % 2 = 1) :
    k33Arc f a b u i j 0 = u i := by
  rcases zmod6_parity_other hij with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · rw [k33Arc_even hi, reparam_left]
    exact (hcfg.1.2.2.2.2.1 (u i) (huU i hi) (u j) (huV j hj)).2.1
  · rw [k33Arc_odd hi, reverseCurve_left, reparam_right _ _ _ _ zero_lt_one]
    exact (hcfg.1.2.2.2.2.1 (u j) (huU j hj) (u i) (huV i hi)).2.2

private lemma k33Arc_right {U V : Set Plane} {f : Plane → Plane → ℝ → Plane} {a b : ℝ}
    (hcfg : IsPLK33Config U V f a b) {u : ZMod 6 → Plane}
    (huU : ∀ i : ZMod 6, i.val % 2 = 0 → u i ∈ U)
    (huV : ∀ i : ZMod 6, i.val % 2 = 1 → u i ∈ V)
    {i j : ZMod 6} (hij : (i.val + j.val) % 2 = 1) :
    k33Arc f a b u i j 1 = u j := by
  rcases zmod6_parity_other hij with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · rw [k33Arc_even hi, reparam_right _ _ _ _ zero_lt_one]
    exact (hcfg.1.2.2.2.2.1 (u i) (huU i hi) (u j) (huV j hj)).2.2
  · rw [k33Arc_odd hi, reverseCurve_right, reparam_left]
    exact (hcfg.1.2.2.2.2.1 (u j) (huU j hj) (u i) (huV i hi)).2.1

private lemma k33Arc_join {U V : Set Plane} {f : Plane → Plane → ℝ → Plane} {a b : ℝ}
    (hcfg : IsPLK33Config U V f a b) {u : ZMod 6 → Plane}
    (huU : ∀ i : ZMod 6, i.val % 2 = 0 → u i ∈ U)
    (huV : ∀ i : ZMod 6, i.val % 2 = 1 → u i ∈ V)
    {i j k : ZMod 6} (hij : (i.val + j.val) % 2 = 1) (hjk : (j.val + k.val) % 2 = 1) :
    k33Arc f a b u i j 1 = k33Arc f a b u j k 0 := by
  rw [k33Arc_right hcfg huU huV hij, k33Arc_left hcfg huU huV hjk]

private lemma k33Arc_reverse {f : Plane → Plane → ℝ → Plane} {a b : ℝ} {u : ZMod 6 → Plane}
    {i j : ZMod 6} (hij : (i.val + j.val) % 2 = 1) :
    reverseCurve (k33Arc f a b u i j) 0 1 = k33Arc f a b u j i := by
  rcases zmod6_parity_other hij with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · rw [k33Arc_even hi, k33Arc_odd hj]
  · rw [k33Arc_odd hi, k33Arc_even hj, reverseCurve_reverseCurve]

private lemma openImage_k33Arc_symm {f : Plane → Plane → ℝ → Plane} {a b : ℝ} {u : ZMod 6 → Plane}
    {i j : ZMod 6} (hij : (i.val + j.val) % 2 = 1) :
    openImage (k33Arc f a b u j i) 0 1 = openImage (k33Arc f a b u i j) 0 1 := by
  rw [← k33Arc_reverse hij, openImage_reverseCurve]

private lemma notMem_openImage_k33Arc {U V : Set Plane} {f : Plane → Plane → ℝ → Plane} {a b : ℝ}
    (hcfg : IsPLK33Config U V f a b) {u : ZMod 6 → Plane}
    (huU : ∀ i : ZMod 6, i.val % 2 = 0 → u i ∈ U)
    (huV : ∀ i : ZMod 6, i.val % 2 = 1 → u i ∈ V)
    {i j : ZMod 6} (hij : (i.val + j.val) % 2 = 1) (k : ZMod 6) :
    u k ∉ openImage (k33Arc f a b u i j) 0 1 := by
  have hkUV : u k ∈ U ∪ V := by
    rcases Nat.mod_two_eq_zero_or_one k.val with hk | hk
    · exact Or.inl (huU k hk)
    · exact Or.inr (huV k hk)
  rcases zmod6_parity_other hij with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · rw [k33Arc_even hi, openImage_reparam _ hcfg.1.1 zero_lt_one]
    exact Set.disjoint_right.mp (hcfg.1.2.2.2.2.2.1 (u i) (huU i hi) (u j) (huV j hj)) hkUV
  · rw [k33Arc_odd hi, openImage_reverseCurve, openImage_reparam _ hcfg.1.1 zero_lt_one]
    exact Set.disjoint_right.mp (hcfg.1.2.2.2.2.2.1 (u j) (huU j hj) (u i) (huV i hi)) hkUV

private lemma disjoint_openImage_k33Arc {U V : Set Plane} {f : Plane → Plane → ℝ → Plane} {a b : ℝ}
    (hcfg : IsPLK33Config U V f a b) {u : ZMod 6 → Plane}
    (huU : ∀ i : ZMod 6, i.val % 2 = 0 → u i ∈ U)
    (huV : ∀ i : ZMod 6, i.val % 2 = 1 → u i ∈ V)
    (hu_inj : Function.Injective u) {i j i' j' : ZMod 6}
    (hij : (i.val + j.val) % 2 = 1) (hij' : (i'.val + j'.val) % 2 = 1)
    (hne : ¬ ((i = i' ∧ j = j') ∨ (i = j' ∧ j = i'))) :
    Disjoint (openImage (k33Arc f a b u i j) 0 1)
      (openImage (k33Arc f a b u i' j') 0 1) := by
  let p₁ : ZMod 6 := if i.val % 2 = 0 then i else j
  let q₁ : ZMod 6 := if i.val % 2 = 0 then j else i
  let p₂ : ZMod 6 := if i'.val % 2 = 0 then i' else j'
  let q₂ : ZMod 6 := if i'.val % 2 = 0 then j' else i'
  have hpq₁ : p₁.val % 2 = 0 ∧ q₁.val % 2 = 1 := by
    rcases zmod6_parity_other hij with ⟨hi, hj⟩ | ⟨hi, hj⟩ <;> simp [p₁, q₁, hi, hj]
  have hpq₂ : p₂.val % 2 = 0 ∧ q₂.val % 2 = 1 := by
    rcases zmod6_parity_other hij' with ⟨hi, hj⟩ | ⟨hi, hj⟩ <;> simp [p₂, q₂, hi, hj]
  have himg₁ : openImage (k33Arc f a b u i j) 0 1 = openImage (f (u p₁) (u q₁)) a b := by
    rcases zmod6_parity_other hij with ⟨hi, _⟩ | ⟨hi, _⟩
    · simp only [p₁, q₁, hi, ↓reduceIte, k33Arc_even hi]
      exact openImage_reparam _ hcfg.1.1 zero_lt_one
    · simp only [p₁, q₁, hi, Nat.one_ne_zero, ↓reduceIte, k33Arc_odd hi, openImage_reverseCurve]
      exact openImage_reparam _ hcfg.1.1 zero_lt_one
  have himg₂ : openImage (k33Arc f a b u i' j') 0 1 = openImage (f (u p₂) (u q₂)) a b := by
    rcases zmod6_parity_other hij' with ⟨hi, _⟩ | ⟨hi, _⟩
    · simp only [p₂, q₂, hi, ↓reduceIte, k33Arc_even hi]
      exact openImage_reparam _ hcfg.1.1 zero_lt_one
    · simp only [p₂, q₂, hi, Nat.one_ne_zero, ↓reduceIte, k33Arc_odd hi, openImage_reverseCurve]
      exact openImage_reparam _ hcfg.1.1 zero_lt_one
  have hpair : (u p₁, u q₁) ≠ (u p₂, u q₂) := by
    intro h
    obtain ⟨hp, hq⟩ := Prod.mk.inj h
    have hp' := hu_inj hp
    have hq' := hu_inj hq
    apply hne
    by_cases hi : i.val % 2 = 0 <;> by_cases hi' : i'.val % 2 = 0 <;>
      simp only [p₁, q₁, p₂, q₂, hi, hi', ↓reduceIte] at hp' hq'
    · exact Or.inl ⟨hp', hq'⟩
    · exact Or.inr ⟨hp', hq'⟩
    · exact Or.inr ⟨hq', hp'⟩
    · exact Or.inl ⟨hq', hp'⟩
  rw [himg₁, himg₂]
  exact hcfg.1.2.2.2.2.2.2 (u p₁) (huU p₁ hpq₁.1) (u q₁) (huV q₁ hpq₁.2)
    (u p₂) (huU p₂ hpq₂.1) (u q₂) (huV q₂ hpq₂.2) hpair

/-! ### 6-Cycle PL Circuit Construction and Corner Velocities -/

private lemma isPLArc_concat_two_k33Arc {U V : Set Plane} {f : Plane → Plane → ℝ → Plane}
    {a b : ℝ} (hcfg : IsPLK33Config U V f a b) {u : ZMod 6 → Plane}
    (huU : ∀ i : ZMod 6, i.val % 2 = 0 → u i ∈ U)
    (huV : ∀ i : ZMod 6, i.val % 2 = 1 → u i ∈ V)
    (hu_inj : Function.Injective u) {i j k : ZMod 6}
    (hij : (i.val + j.val) % 2 = 1) (hjk : (j.val + k.val) % 2 = 1) (hik : i ≠ k) :
    IsPLArc (concat (k33Arc f a b u i j) (k33Arc f a b u j k) 0 1) 0 1 := by
  have ha₁ := k33Arc_isPLArc hcfg huU huV hij
  have ha₂ := k33Arc_isPLArc hcfg huU huV hjk
  have hjoin : k33Arc f a b u i j 1 = k33Arc f a b u j k 0 := by
    rw [k33Arc_right hcfg huU huV hij, k33Arc_left hcfg huU huV hjk]
  have hdisj : Disjoint (intervalImage (k33Arc f a b u i j) 0 1)
      ((k33Arc f a b u j k) '' Ioc 0 1) := by
    refine disjoint_intervalImage_image_Ioc ?_ ?_ ?_ ?_ ?_ ?_
    · rw [k33Arc_left hcfg huU huV hij, k33Arc_right hcfg huU huV hjk]
      exact hu_inj.ne hik
    · rw [k33Arc_right hcfg huU huV hij, k33Arc_right hcfg huU huV hjk]
      exact hu_inj.ne (fun h ↦ by subst h; omega)
    · rw [k33Arc_right hcfg huU huV hjk]
      exact notMem_openImage_k33Arc hcfg huU huV hij k
    · rw [k33Arc_left hcfg huU huV hij]
      exact notMem_openImage_k33Arc hcfg huU huV hjk i
    · rw [k33Arc_right hcfg huU huV hij]
      exact notMem_openImage_k33Arc hcfg huU huV hjk j
    · refine disjoint_openImage_k33Arc hcfg huU huV hu_inj hij hjk ?_
      rintro (⟨rfl, _⟩ | ⟨h, _⟩)
      · omega
      · exact hik h
  exact ⟨ha₁.1.concat ha₂.1 hjoin, ha₁.2.concat ha₂.2 hjoin hdisj⟩

private lemma isPLCircuit_cycle6 {U V : Set Plane} {f : Plane → Plane → ℝ → Plane} {a b : ℝ}
    (hcfg : IsPLK33Config U V f a b) {u : ZMod 6 → Plane}
    (huU : ∀ i : ZMod 6, i.val % 2 = 0 → u i ∈ U)
    (huV : ∀ i : ZMod 6, i.val % 2 = 1 → u i ∈ V)
    (hu_inj : Function.Injective u) :
    IsPLCircuit (concat (concat (k33Arc f a b u 0 1) (k33Arc f a b u 1 2) 0 1)
      (concat (concat (k33Arc f a b u 2 3) (k33Arc f a b u 3 4) 0 1)
        (concat (k33Arc f a b u 4 5) (k33Arc f a b u 5 0) 0 1) 0 1) 0 1) 0 1 := by
  let arc := k33Arc f a b u
  let C01 := concat (arc 0 1) (arc 1 2) 0 1
  let C23 := concat (arc 2 3) (arc 3 4) 0 1
  let C45 := concat (arc 4 5) (arc 5 0) 0 1
  have hp := zmod6_parity_add_one
  have hleft : ∀ j k : ZMod 6, (j.val + k.val) % 2 = 1 → k33Arc f a b u j k 0 = u j :=
    fun _ _ h ↦ k33Arc_left hcfg huU huV h
  have hright : ∀ j k : ZMod 6, (j.val + k.val) % 2 = 1 → k33Arc f a b u j k 1 = u k :=
    fun _ _ h ↦ k33Arc_right hcfg huU huV h
  have hnot : ∀ j k : ZMod 6, u k ∉ openImage (k33Arc f a b u j (j + 1)) 0 1 := fun j k ↦
    notMem_openImage_k33Arc hcfg huU huV (hp j) k
  have hdisj_int_open : ∀ j k : ZMod 6, j ≠ k →
      Disjoint (intervalImage (k33Arc f a b u j (j + 1)) 0 1)
        (openImage (k33Arc f a b u k (k + 1)) 0 1) := fun j k hjk ↦
    disjoint_intervalImage_openImage
      (hleft j (j + 1) (hp j) ▸ hnot k j) (hright j (j + 1) (hp j) ▸ hnot k (j + 1))
      (disjoint_openImage_k33Arc hcfg huU huV hu_inj (hp j) (hp k) (zmod6_edge_pair_ne j k hjk))
  have hnot_int : ∀ j k : ZMod 6, k ≠ j → k ≠ j + 1 →
      u k ∉ intervalImage (k33Arc f a b u j (j + 1)) 0 1 := by
    intro j k hkj hkj1 hk
    rw [intervalImage_eq_openImage_union_endpoints, hleft j (j + 1) (hp j),
      hright j (j + 1) (hp j)] at hk
    rcases hk with hx | heq | heq
    · exact hnot j k hx
    · exact hu_inj.ne hkj heq
    · exact hu_inj.ne hkj1 heq
  have hC01_arc : IsPLArc C01 0 1 :=
    isPLArc_concat_two_k33Arc hcfg huU huV hu_inj (hp 0) (hp 1) (by decide)
  have hC23_arc : IsPLArc C23 0 1 :=
    isPLArc_concat_two_k33Arc hcfg huU huV hu_inj (hp 2) (hp 3) (by decide)
  have hC45_arc : IsPLArc C45 0 1 :=
    isPLArc_concat_two_k33Arc hcfg huU huV hu_inj (hp 4) (hp 5) (by decide)
  have h01 := k33Arc_join hcfg huU huV (i := 0) (j := 1) (k := 2) (by decide) (by decide)
  have h23 := k33Arc_join hcfg huU huV (i := 2) (j := 3) (k := 4) (by decide) (by decide)
  have h23_45 : C23 1 = C45 0 := by
    simp only [C23, C45, arc, concat_right _ _ zero_lt_one, concat_left _ _ zero_le_one]
    exact k33Arc_join hcfg huU huV (by decide) (by decide)
  have h01_2345 : C01 1 = concat C23 C45 0 1 0 := by
    simp only [C01, C23, arc, concat_right _ _ zero_lt_one, concat_left _ _ zero_le_one]
    exact k33Arc_join hcfg huU huV (by decide) (by decide)
  have h2345_01 : concat C23 C45 0 1 1 = C01 0 := by
    simp only [C01, C45, arc, concat_right _ _ zero_lt_one, concat_left _ _ zero_le_one]
    exact k33Arc_join hcfg huU huV (by decide) (by decide)
  have hC2345_arc : IsPLArc (concat C23 C45 0 1) 0 1 := by
    refine ⟨hC23_arc.1.concat hC45_arc.1 h23_45, hC23_arc.2.concat hC45_arc.2 h23_45 ?_⟩
    dsimp only [C23, C45, arc]
    rw [intervalImage_concat _ _ zero_lt_one h23, image_Ioc_eq_openImage_union_right,
      openImage_concat _ _ zero_lt_one, concat_right _ _ zero_lt_one, disjoint_left]
    simp only [mem_union, mem_singleton_iff]
    change ∀ x,
      (x ∈ intervalImage (k33Arc f a b u 2 (2 + 1)) 0 1 ∨
        x ∈ intervalImage (k33Arc f a b u 3 (3 + 1)) 0 1) →
      (((x ∈ openImage (k33Arc f a b u 4 (4 + 1)) 0 1 ∨
        x = k33Arc f a b u 4 5 1) ∨
        x ∈ openImage (k33Arc f a b u 5 (5 + 1)) 0 1) ∨
        x = k33Arc f a b u 5 0 1) → False
    rintro x (hx2 | hx3) (((hx4 | rfl) | hx5) | rfl)
    · exact Set.disjoint_left.mp (hdisj_int_open 2 4 (by decide)) hx2 hx4
    · exact hnot_int 2 5 (by decide) (by decide) (hright 4 5 (by decide) ▸ hx2)
    · exact Set.disjoint_left.mp (hdisj_int_open 2 5 (by decide)) hx2 hx5
    · exact hnot_int 2 0 (by decide) (by decide) (hright 5 0 (by decide) ▸ hx2)
    · exact Set.disjoint_left.mp (hdisj_int_open 3 4 (by decide)) hx3 hx4
    · exact hnot_int 3 5 (by decide) (by decide) (hright 4 5 (by decide) ▸ hx3)
    · exact Set.disjoint_left.mp (hdisj_int_open 3 5 (by decide)) hx3 hx5
    · exact hnot_int 3 0 (by decide) (by decide) (hright 5 0 (by decide) ▸ hx3)
  refine ⟨hC01_arc.1.concat hC2345_arc.1 h01_2345,
    hC01_arc.2.concat_circuit hC2345_arc.2 h01_2345 h2345_01 ?_⟩
  dsimp only [C01, C23, C45, arc]
  rw [intervalImage_concat _ _ zero_lt_one h01, openImage_concat _ _ zero_lt_one,
    openImage_concat _ _ zero_lt_one, openImage_concat _ _ zero_lt_one, disjoint_left]
  simp only [mem_union, mem_singleton_iff]
  change ∀ x,
    (x ∈ intervalImage (k33Arc f a b u 0 (0 + 1)) 0 1 ∨
      x ∈ intervalImage (k33Arc f a b u 1 (1 + 1)) 0 1) →
    (((x ∈ openImage (k33Arc f a b u 2 (2 + 1)) 0 1 ∨
      x = k33Arc f a b u 2 3 1) ∨
      x ∈ openImage (k33Arc f a b u 3 (3 + 1)) 0 1) ∨
      x = concat (k33Arc f a b u 2 3) (k33Arc f a b u 3 4) 0 1 1) ∨
    ((x ∈ openImage (k33Arc f a b u 4 (4 + 1)) 0 1 ∨
      x = k33Arc f a b u 4 5 1) ∨
      x ∈ openImage (k33Arc f a b u 5 (5 + 1)) 0 1) → False
  have hC23_right : concat (k33Arc f a b u 2 3) (k33Arc f a b u 3 4) 0 1 1 = u 4 := by
    rw [concat_right _ _ zero_lt_one, hright 3 4 (by decide)]
  rintro x (hx0 | hx1) ((((hx2 | rfl) | hx3) | rfl) | ((hx4 | rfl) | hx5))
  · exact Set.disjoint_left.mp (hdisj_int_open 0 2 (by decide)) hx0 hx2
  · exact hnot_int 0 3 (by decide) (by decide) (hright 2 3 (by decide) ▸ hx0)
  · exact Set.disjoint_left.mp (hdisj_int_open 0 3 (by decide)) hx0 hx3
  · exact hnot_int 0 4 (by decide) (by decide) (hC23_right ▸ hx0)
  · exact Set.disjoint_left.mp (hdisj_int_open 0 4 (by decide)) hx0 hx4
  · exact hnot_int 0 5 (by decide) (by decide) (hright 4 5 (by decide) ▸ hx0)
  · exact Set.disjoint_left.mp (hdisj_int_open 0 5 (by decide)) hx0 hx5
  · exact Set.disjoint_left.mp (hdisj_int_open 1 2 (by decide)) hx1 hx2
  · exact hnot_int 1 3 (by decide) (by decide) (hright 2 3 (by decide) ▸ hx1)
  · exact Set.disjoint_left.mp (hdisj_int_open 1 3 (by decide)) hx1 hx3
  · exact hnot_int 1 4 (by decide) (by decide) (hC23_right ▸ hx1)
  · exact Set.disjoint_left.mp (hdisj_int_open 1 4 (by decide)) hx1 hx4
  · exact hnot_int 1 5 (by decide) (by decide) (hright 4 5 (by decide) ▸ hx1)
  · exact Set.disjoint_left.mp (hdisj_int_open 1 5 (by decide)) hx1 hx5

private lemma intervalImage_cycle6 {U V : Set Plane} {f : Plane → Plane → ℝ → Plane} {a b : ℝ}
    (hcfg : IsPLK33Config U V f a b) {u : ZMod 6 → Plane}
    (huU : ∀ i : ZMod 6, i.val % 2 = 0 → u i ∈ U)
    (huV : ∀ i : ZMod 6, i.val % 2 = 1 → u i ∈ V) :
    intervalImage (concat (concat (k33Arc f a b u 0 1) (k33Arc f a b u 1 2) 0 1)
      (concat (concat (k33Arc f a b u 2 3) (k33Arc f a b u 3 4) 0 1)
        (concat (k33Arc f a b u 4 5) (k33Arc f a b u 5 0) 0 1) 0 1) 0 1) 0 1 =
      ⋃ j : ZMod 6, intervalImage (k33Arc f a b u j (j + 1)) 0 1 := by
  have h0123 : concat (k33Arc f a b u 0 1) (k33Arc f a b u 1 2) 0 1 1 =
      concat (concat (k33Arc f a b u 2 3) (k33Arc f a b u 3 4) 0 1)
        (concat (k33Arc f a b u 4 5) (k33Arc f a b u 5 0) 0 1) 0 1 0 := by
    simp only [concat_right _ _ zero_lt_one, concat_left _ _ zero_le_one]
    exact k33Arc_join hcfg huU huV (by decide) (by decide)
  have h2345 : concat (k33Arc f a b u 2 3) (k33Arc f a b u 3 4) 0 1 1 =
      concat (k33Arc f a b u 4 5) (k33Arc f a b u 5 0) 0 1 0 := by
    simp only [concat_right _ _ zero_lt_one, concat_left _ _ zero_le_one]
    exact k33Arc_join hcfg huU huV (by decide) (by decide)
  rw [intervalImage_concat _ _ zero_lt_one h0123,
    intervalImage_concat _ _ zero_lt_one (k33Arc_join hcfg huU huV (by decide) (by decide)),
    intervalImage_concat _ _ zero_lt_one h2345,
    intervalImage_concat _ _ zero_lt_one (k33Arc_join hcfg huU huV (by decide) (by decide)),
    intervalImage_concat _ _ zero_lt_one (k33Arc_join hcfg huU huV (by decide) (by decide))]
  ext x
  simp only [mem_union, mem_iUnion]
  constructor
  · rintro ((hx | hx) | (hx | hx) | (hx | hx))
    · exact ⟨0, hx⟩
    · exact ⟨1, hx⟩
    · exact ⟨2, hx⟩
    · exact ⟨3, hx⟩
    · exact ⟨4, hx⟩
    · exact ⟨5, hx⟩
  · rintro ⟨j, hj⟩
    fin_cases j
    · exact Or.inl (Or.inl hj)
    · exact Or.inl (Or.inr hj)
    · exact Or.inr (Or.inl (Or.inl hj))
    · exact Or.inr (Or.inl (Or.inr hj))
    · exact Or.inr (Or.inr (Or.inl hj))
    · exact Or.inr (Or.inr (Or.inr hj))

private lemma openImage_chord_subset_compl_cycle6 {U V : Set Plane} {f : Plane → Plane → ℝ → Plane}
    {a b : ℝ} (hcfg : IsPLK33Config U V f a b) {u : ZMod 6 → Plane}
    (huU : ∀ i : ZMod 6, i.val % 2 = 0 → u i ∈ U)
    (huV : ∀ i : ZMod 6, i.val % 2 = 1 → u i ∈ V)
    (hu_inj : Function.Injective u) (k : ZMod 6) :
    openImage (k33Arc f a b u k (k + 3)) 0 1 ⊆
      (intervalImage (concat (concat (k33Arc f a b u 0 1) (k33Arc f a b u 1 2) 0 1)
        (concat (concat (k33Arc f a b u 2 3) (k33Arc f a b u 3 4) 0 1)
          (concat (k33Arc f a b u 4 5) (k33Arc f a b u 5 0) 0 1) 0 1) 0 1) 0 1)ᶜ := by
  intro x hx hxC
  rw [intervalImage_cycle6 hcfg huU huV, mem_iUnion] at hxC
  obtain ⟨j, hj⟩ := hxC
  have hp_k := zmod6_parity_add_three k
  have hp_j := zmod6_parity_add_one j
  have hdisj := disjoint_intervalImage_openImage
    (by rw [k33Arc_left hcfg huU huV hp_j]; exact notMem_openImage_k33Arc hcfg huU huV hp_k j)
    (by rw [k33Arc_right hcfg huU huV hp_j]
        exact notMem_openImage_k33Arc hcfg huU huV hp_k (j + 1))
    (disjoint_openImage_k33Arc hcfg huU huV hu_inj hp_j hp_k (zmod6_chord_ne_cycle6 k j))
  exact Set.disjoint_left.mp hdisj hj hx

private lemma cycle6_dirs_at {U V : Set Plane} {f : Plane → Plane → ℝ → Plane} {a b : ℝ}
    (hcfg : IsPLK33Config U V f a b) {u : ZMod 6 → Plane}
    (huU : ∀ i : ZMod 6, i.val % 2 = 0 → u i ∈ U)
    (huV : ∀ i : ZMod 6, i.val % 2 = 1 → u i ∈ V)
    (v_in v_out : ZMod 6 → Plane)
    (hv_in : ∀ m : ZMod 6, IsLeftVel (k33Arc f a b u (m - 1) m) 0 1 (v_in m))
    (hv_out : ∀ m : ZMod 6, IsRightVel (k33Arc f a b u m (m + 1)) 1 0 (v_out m)) :
    ∀ m : ZMod 6,
      0 < zmod6Val (8 : ℝ) 4 4 8 8 8 m ∧
      0 < zmod6Val (4 : ℝ) 4 8 8 8 8 m ∧
      concat (concat (k33Arc f a b u 0 1) (k33Arc f a b u 1 2) 0 1)
        (concat (concat (k33Arc f a b u 2 3) (k33Arc f a b u 3 4) 0 1)
          (concat (k33Arc f a b u 4 5) (k33Arc f a b u 5 0) 0 1) 0 1) 0 1
        (zmod6Val (0 : ℝ) (1 / 4) (1 / 2) (5 / 8) (3 / 4) (7 / 8) m) = u m ∧
      IsCircuitDirsAt (concat (concat (k33Arc f a b u 0 1) (k33Arc f a b u 1 2) 0 1)
        (concat (concat (k33Arc f a b u 2 3) (k33Arc f a b u 3 4) 0 1)
          (concat (k33Arc f a b u 4 5) (k33Arc f a b u 5 0) 0 1) 0 1) 0 1) 0 1
        (zmod6Val (0 : ℝ) (1 / 4) (1 / 2) (5 / 8) (3 / 4) (7 / 8) m)
        (zmod6Val (8 : ℝ) 4 4 8 8 8 m • v_in m)
        (zmod6Val (4 : ℝ) 4 8 8 8 8 m • v_out m) := by
  let arc := k33Arc f a b u
  let C01 := concat (arc 0 1) (arc 1 2) 0 1
  let C23 := concat (arc 2 3) (arc 3 4) 0 1
  let C45 := concat (arc 4 5) (arc 5 0) 0 1
  let C2345 := concat C23 C45 0 1
  let C := concat C01 C2345 0 1
  have hleft : ∀ j k : ZMod 6, (j.val + k.val) % 2 = 1 → k33Arc f a b u j k 0 = u j :=
    fun _ _ h ↦ k33Arc_left hcfg huU huV h
  have hright : ∀ j k : ZMod 6, (j.val + k.val) % 2 = 1 → k33Arc f a b u j k 1 = u k :=
    fun _ _ h ↦ k33Arc_right hcfg huU huV h
  have h01 := k33Arc_join hcfg huU huV (i := 0) (j := 1) (k := 2) (by decide) (by decide)
  have h23 := k33Arc_join hcfg huU huV (i := 2) (j := 3) (k := 4) (by decide) (by decide)
  have h45 := k33Arc_join hcfg huU huV (i := 4) (j := 5) (k := 0) (by decide) (by decide)
  have hC2345_join : C23 1 = C45 0 := by
    simp only [C23, C45, arc, concat_right _ _ zero_lt_one, concat_left _ _ zero_le_one]
    exact k33Arc_join hcfg huU huV (by decide) (by decide)
  have hC_join : C01 1 = C2345 0 := by
    simp only [C01, C2345, C23, arc, concat_right _ _ zero_lt_one, concat_left _ _ zero_le_one]
    exact k33Arc_join hcfg huU huV (by decide) (by decide)
  refine zmod6_cases ?_ ?_ ?_ ?_ ?_ ?_
  · rw [zmod6Val_0, zmod6Val_0, zmod6Val_0, isCircuitDirsAt_def]
    refine ⟨by norm_num, by norm_num, ?_, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
    · change C 0 = u 0
      dsimp only [C, C01]
      rw [concat_left _ _ zero_le_one, concat_left _ _ zero_le_one]
      exact hleft 0 1 (by decide)
    · have h1 : IsRightVel C01 1 0 ((2 : ℝ) • v_out 0) :=
        (by simpa using hv_out 0 : IsRightVel (arc 0 1) 1 0 (v_out 0)).of_concat_left zero_lt_one
      have h2 := h1.of_concat_left (g := C2345) zero_lt_one
      rwa [smul_smul, show (2 : ℝ) * 2 = 4 by norm_num] at h2
    · simp only [↓reduceIte]
      have hin0 : IsLeftVel (arc 5 0) 0 1 (v_in 0) := by
        simpa [show (0 - 1 : ZMod 6) = 5 by decide] using hv_in 0
      have h1 : IsLeftVel C45 0 1 ((2 : ℝ) • v_in 0) :=
        hin0.of_concat_right zero_lt_one h45
      have h2 : IsLeftVel C2345 0 1 ((4 : ℝ) • v_in 0) := by
        have h' := h1.of_concat_right (f := C23) zero_lt_one hC2345_join
        rwa [smul_smul, show (2 : ℝ) * 2 = 4 by norm_num] at h'
      have h3 := h2.of_concat_right (f := C01) zero_lt_one hC_join
      rwa [smul_smul, show (2 : ℝ) * 4 = 8 by norm_num] at h3
  · rw [zmod6Val_1, zmod6Val_1, zmod6Val_1]
    refine ⟨by norm_num, by norm_num, ?_, ?_⟩
    · exact (cycle4_quarter_apply h01).trans (hleft 1 2 (by decide))
    · refine isCircuitDirsAt_cycle4_quarter h01 (by simpa using hv_in 1) ?_
      simpa [show (1 + 1 : ZMod 6) = 2 by decide] using hv_out 1
  · rw [zmod6Val_2, zmod6Val_2, zmod6Val_2, isCircuitDirsAt_def]
    refine ⟨by norm_num, by norm_num, ?_, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
    · change C (1 / 2) = u 2
      dsimp only [C]
      rw [concat_apply_le _ _ (by norm_num : (1 / 2 : ℝ) ≤ (0 + 1) / 2),
        show 2 * (1 / 2 : ℝ) - 0 = 1 by norm_num]
      dsimp only [C01]
      rw [concat_right _ _ zero_lt_one]
      exact hright 1 2 (by decide)
    · have hout2 : IsRightVel (arc 2 3) 1 0 (v_out 2) := by
        simpa [show (2 + 1 : ZMod 6) = 3 by decide] using hv_out 2
      have h1 : IsRightVel C23 1 0 ((2 : ℝ) • v_out 2) :=
        hout2.of_concat_left zero_lt_one
      have h2 : IsRightVel C2345 1 0 ((4 : ℝ) • v_out 2) := by
        have h' := h1.of_concat_left (g := C45) zero_lt_one
        rwa [smul_smul, show (2 : ℝ) * 2 = 4 by norm_num] at h'
      have h3 := h2.of_concat_mid (f := C01) hC_join
      norm_num at h3
      rwa [smul_smul, show (2 : ℝ) * 4 = 8 by norm_num] at h3
    · simp only [show (1 / 2 : ℝ) ≠ 0 by norm_num, ↓reduceIte]
      have hin2 : IsLeftVel (arc 1 2) 0 1 (v_in 2) := by
        simpa [show (2 - 1 : ZMod 6) = 1 by decide] using hv_in 2
      have h1 : IsLeftVel C01 0 1 ((2 : ℝ) • v_in 2) :=
        hin2.of_concat_right zero_lt_one h01
      have h2 := h1.of_concat_mid (g := C2345)
      norm_num at h2
      rwa [smul_smul, show (2 : ℝ) * 2 = 4 by norm_num] at h2
  · rw [zmod6Val_3, zmod6Val_3, zmod6Val_3, isCircuitDirsAt_def]
    refine ⟨by norm_num, by norm_num, ?_, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
    · change C (5 / 8) = u 3
      dsimp only [C]
      rw [concat_apply_ge _ _ hC_join (by norm_num : (0 + 1) / 2 ≤ (5 / 8 : ℝ)),
        show 2 * (5 / 8 : ℝ) - 1 = 1 / 4 by norm_num]
      dsimp only [C2345]
      rw [concat_apply_le _ _ (by norm_num : (1 / 4 : ℝ) ≤ (0 + 1) / 2),
        show 2 * (1 / 4 : ℝ) - 0 = 1 / 2 by norm_num]
      dsimp only [C23]
      rw [concat_apply_le _ _ (by norm_num : (1 / 2 : ℝ) ≤ (0 + 1) / 2),
        show 2 * (1 / 2 : ℝ) - 0 = 1 by norm_num]
      exact hright 2 3 (by decide)
    · have hout3 : IsRightVel (arc 3 4) 1 0 (v_out 3) := by
        simpa [show (3 + 1 : ZMod 6) = 4 by decide] using hv_out 3
      have h1 := hout3.of_concat_mid h23
      rw [show ((0 + 1) / 2 : ℝ) = 2 * (1 / 4) - 0 by norm_num] at h1
      have h2 := h1.of_concat_lt_mid (g := C45) zero_lt_one
        (by norm_num : (1 / 4 : ℝ) < (0 + 1) / 2)
      rw [smul_smul, show (2 : ℝ) * 2 = 4 by norm_num,
        show (1 / 4 : ℝ) = 2 * (5 / 8) - 1 by norm_num] at h2
      have h3 := h2.of_concat_mid_le hC_join (by norm_num : (0 + 1) / 2 ≤ (5 / 8 : ℝ))
      rwa [smul_smul, show (2 : ℝ) * 4 = 8 by norm_num] at h3
    · simp only [show (5 / 8 : ℝ) ≠ 0 by norm_num, ↓reduceIte]
      have hin3 : IsLeftVel (arc 2 3) 0 1 (v_in 3) := by
        simpa [show (3 - 1 : ZMod 6) = 2 by decide] using hv_in 3
      have h1 := hin3.of_concat_mid (g := arc 3 4)
      rw [show ((0 + 1) / 2 : ℝ) = 2 * (1 / 4) - 0 by norm_num] at h1
      have h2 := h1.of_concat_le_mid (g := C45) (by norm_num : (1 / 4 : ℝ) ≤ (0 + 1) / 2)
      rw [smul_smul, show (2 : ℝ) * 2 = 4 by norm_num,
        show (1 / 4 : ℝ) = 2 * (5 / 8) - 1 by norm_num] at h2
      have h3 := h2.of_concat_mid_lt zero_lt_one hC_join (by norm_num : (0 + 1) / 2 < (5 / 8 : ℝ))
      rwa [smul_smul, show (2 : ℝ) * 4 = 8 by norm_num] at h3
  · rw [zmod6Val_4, zmod6Val_4, zmod6Val_4, isCircuitDirsAt_def]
    refine ⟨by norm_num, by norm_num, ?_, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
    · change C (3 / 4) = u 4
      dsimp only [C]
      rw [concat_apply_ge _ _ hC_join (by norm_num : (0 + 1) / 2 ≤ (3 / 4 : ℝ)),
        show 2 * (3 / 4 : ℝ) - 1 = 1 / 2 by norm_num]
      dsimp only [C2345]
      rw [concat_apply_le _ _ (by norm_num : (1 / 2 : ℝ) ≤ (0 + 1) / 2),
        show 2 * (1 / 2 : ℝ) - 0 = 1 by norm_num]
      dsimp only [C23]
      rw [concat_right _ _ zero_lt_one]
      exact hright 3 4 (by decide)
    · have hout4 : IsRightVel (arc 4 5) 1 0 (v_out 4) := by
        simpa [show (4 + 1 : ZMod 6) = 5 by decide] using hv_out 4
      have h1 : IsRightVel C45 1 0 ((2 : ℝ) • v_out 4) :=
        hout4.of_concat_left zero_lt_one
      have h2 := h1.of_concat_mid (f := C23) hC2345_join
      rw [smul_smul, show (2 : ℝ) * 2 = 4 by norm_num,
        show ((0 + 1) / 2 : ℝ) = 2 * (3 / 4) - 1 by norm_num] at h2
      have h3 := h2.of_concat_mid_le hC_join (by norm_num : (0 + 1) / 2 ≤ (3 / 4 : ℝ))
      rwa [smul_smul, show (2 : ℝ) * 4 = 8 by norm_num] at h3
    · simp only [show (3 / 4 : ℝ) ≠ 0 by norm_num, ↓reduceIte]
      have hin4 : IsLeftVel (arc 3 4) 0 1 (v_in 4) := by
        simpa [show (4 - 1 : ZMod 6) = 3 by decide] using hv_in 4
      have h1 : IsLeftVel C23 0 1 ((2 : ℝ) • v_in 4) :=
        hin4.of_concat_right zero_lt_one h23
      have h2 := h1.of_concat_mid (g := C45)
      rw [smul_smul, show (2 : ℝ) * 2 = 4 by norm_num,
        show ((0 + 1) / 2 : ℝ) = 2 * (3 / 4) - 1 by norm_num] at h2
      have h3 := h2.of_concat_mid_lt zero_lt_one hC_join (by norm_num : (0 + 1) / 2 < (3 / 4 : ℝ))
      rwa [smul_smul, show (2 : ℝ) * 4 = 8 by norm_num] at h3
  · rw [zmod6Val_5, zmod6Val_5, zmod6Val_5, isCircuitDirsAt_def]
    refine ⟨by norm_num, by norm_num, ?_, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
    · change C (7 / 8) = u 5
      dsimp only [C]
      rw [concat_apply_ge _ _ hC_join (by norm_num : (0 + 1) / 2 ≤ (7 / 8 : ℝ)),
        show 2 * (7 / 8 : ℝ) - 1 = 3 / 4 by norm_num]
      dsimp only [C2345]
      rw [concat_apply_ge _ _ hC2345_join (by norm_num : (0 + 1) / 2 ≤ (3 / 4 : ℝ)),
        show 2 * (3 / 4 : ℝ) - 1 = 1 / 2 by norm_num]
      dsimp only [C45]
      rw [concat_apply_le _ _ (by norm_num : (1 / 2 : ℝ) ≤ (0 + 1) / 2),
        show 2 * (1 / 2 : ℝ) - 0 = 1 by norm_num]
      exact hright 4 5 (by decide)
    · have hout5 : IsRightVel (arc 5 0) 1 0 (v_out 5) := by
        simpa [show (5 + 1 : ZMod 6) = 0 by decide] using hv_out 5
      have h1 := hout5.of_concat_mid h45
      rw [show ((0 + 1) / 2 : ℝ) = 2 * (3 / 4) - 1 by norm_num] at h1
      have h2 := h1.of_concat_mid_le hC2345_join (by norm_num : (0 + 1) / 2 ≤ (3 / 4 : ℝ))
      rw [smul_smul, show (2 : ℝ) * 2 = 4 by norm_num,
        show (3 / 4 : ℝ) = 2 * (7 / 8) - 1 by norm_num] at h2
      have h3 := h2.of_concat_mid_le hC_join (by norm_num : (0 + 1) / 2 ≤ (7 / 8 : ℝ))
      rwa [smul_smul, show (2 : ℝ) * 4 = 8 by norm_num] at h3
    · simp only [show (7 / 8 : ℝ) ≠ 0 by norm_num, ↓reduceIte]
      have hin5 : IsLeftVel (arc 4 5) 0 1 (v_in 5) := by
        simpa [show (5 - 1 : ZMod 6) = 4 by decide] using hv_in 5
      have h1 := hin5.of_concat_mid (g := arc 5 0)
      rw [show ((0 + 1) / 2 : ℝ) = 2 * (3 / 4) - 1 by norm_num] at h1
      have h2 := h1.of_concat_mid_lt zero_lt_one hC2345_join
        (by norm_num : (0 + 1) / 2 < (3 / 4 : ℝ))
      rw [smul_smul, show (2 : ℝ) * 2 = 4 by norm_num,
        show (3 / 4 : ℝ) = 2 * (7 / 8) - 1 by norm_num] at h2
      have h3 := h2.of_concat_mid_lt zero_lt_one hC_join (by norm_num : (0 + 1) / 2 < (7 / 8 : ℝ))
      rwa [smul_smul, show (2 : ℝ) * 4 = 8 by norm_num] at h3

/-! ### Local 4-Cycle Contradiction on Either Side -/

private lemma no_backtrack_of_smul {C : ℝ → Plane} {a b t α_in α_out : ℝ} {v_in v_out : Plane}
    (hC : IsCircuit C a b) (hα_in : 0 < α_in) (hα_out : 0 < α_out)
    (hdir : IsCircuitDirsAt C a b t (α_in • v_in) (α_out • v_out)) :
    ¬ ∃ τ > (0 : ℝ), v_out = (-τ) • v_in := by
  rintro ⟨τ, hτ, hveq⟩
  apply hdir.no_backtrack hC
  refine ⟨α_out * τ / α_in, by positivity, ?_⟩
  rw [hveq, smul_smul, smul_smul]
  congr 1
  field_simp [hα_in.ne']

private lemma not_openImage_meet_left_and_right {C' g : ℝ → Plane}
    (hC' : IsPLCircuit C' 0 1) (hg : ContinuousOn g (Icc 0 1))
    (hdisj : openImage g 0 1 ⊆ (intervalImage C' 0 1)ᶜ)
    (hpL : (openImage g 0 1 ∩ LeftRegion C' 0 1).Nonempty)
    (hpR : (openImage g 0 1 ∩ RightRegion C' 0 1).Nonempty) :
    False := by
  have hconn : IsPreconnected (openImage g 0 1) :=
    ((isConnected_Ioo zero_lt_one).image g (hg.mono Ioo_subset_Icc_self)).isPreconnected
  have hcov : openImage g 0 1 ⊆ LeftRegion C' 0 1 ∪ RightRegion C' 0 1 := by
    rw [leftRegion_union_rightRegion hC']
    exact hdisj
  obtain ⟨w, _, hwL, hwR⟩ := hconn (LeftRegion C' 0 1) (RightRegion C' 0 1)
    (isOpen_leftRegion hC') (isOpen_rightRegion hC') hcov hpL hpR
  exact Set.disjoint_left.mp (disjoint_leftRegion_rightRegion hC') hwL hwR

private noncomputable def cycle4Curve (f : Plane → Plane → ℝ → Plane) (a b : ℝ)
    (u : ZMod 6 → Plane) (m : ZMod 6) : ℝ → Plane :=
  concat (concat (k33Arc f a b u m (m + 1)) (k33Arc f a b u (m + 1) (m + 2)) 0 1)
    (concat (k33Arc f a b u (m + 2) (m + 3)) (k33Arc f a b u (m + 3) m) 0 1) 0 1

private lemma intervalImage_cycle4Curve {U V : Set Plane} {f : Plane → Plane → ℝ → Plane}
    {a b : ℝ} (hcfg : IsPLK33Config U V f a b) {u : ZMod 6 → Plane}
    (huU : ∀ i : ZMod 6, i.val % 2 = 0 → u i ∈ U)
    (huV : ∀ i : ZMod 6, i.val % 2 = 1 → u i ∈ V) (m : ZMod 6) :
    intervalImage (cycle4Curve f a b u m) 0 1 =
      intervalImage (k33Arc f a b u m (m + 1)) 0 1 ∪
        intervalImage (k33Arc f a b u (m + 1) (m + 2)) 0 1 ∪
        (intervalImage (k33Arc f a b u (m + 2) (m + 3)) 0 1 ∪
          intervalImage (k33Arc f a b u (m + 3) m) 0 1) := by
  refine intervalImage_cycle4 ?_ ?_ ?_
  · rw [k33Arc_right hcfg huU huV (zmod6_parity_add_one m),
      k33Arc_left hcfg huU huV (zmod6_parity_one_two m)]
  · rw [k33Arc_right hcfg huU huV (zmod6_parity_one_two m),
      k33Arc_left hcfg huU huV (zmod6_parity_two_three m)]
  · rw [k33Arc_right hcfg huU huV (zmod6_parity_two_three m),
      k33Arc_left hcfg huU huV (zmod6_parity_three_zero m)]

private lemma cycle4Curve_quarter {U V : Set Plane} {f : Plane → Plane → ℝ → Plane} {a b : ℝ}
    (hcfg : IsPLK33Config U V f a b) {u : ZMod 6 → Plane}
    (huU : ∀ i : ZMod 6, i.val % 2 = 0 → u i ∈ U)
    (huV : ∀ i : ZMod 6, i.val % 2 = 1 → u i ∈ V) (m : ZMod 6) :
    cycle4Curve f a b u m (1 / 4) = u (m + 1) := by
  have h01 : k33Arc f a b u m (m + 1) 1 = k33Arc f a b u (m + 1) (m + 2) 0 := by
    rw [k33Arc_right hcfg huU huV (zmod6_parity_add_one m),
      k33Arc_left hcfg huU huV (zmod6_parity_one_two m)]
  dsimp only [cycle4Curve]
  rw [cycle4_quarter_apply h01, k33Arc_left hcfg huU huV (zmod6_parity_one_two m)]

private lemma cycle4Curve_three_quarters {U V : Set Plane} {f : Plane → Plane → ℝ → Plane}
    {a b : ℝ} (hcfg : IsPLK33Config U V f a b) {u : ZMod 6 → Plane}
    (huU : ∀ i : ZMod 6, i.val % 2 = 0 → u i ∈ U)
    (huV : ∀ i : ZMod 6, i.val % 2 = 1 → u i ∈ V) (m : ZMod 6) :
    cycle4Curve f a b u m (3 / 4) = u (m + 3) := by
  have h12 : k33Arc f a b u (m + 1) (m + 2) 1 = k33Arc f a b u (m + 2) (m + 3) 0 := by
    rw [k33Arc_right hcfg huU huV (zmod6_parity_one_two m),
      k33Arc_left hcfg huU huV (zmod6_parity_two_three m)]
  have h23 : k33Arc f a b u (m + 2) (m + 3) 1 = k33Arc f a b u (m + 3) m 0 := by
    rw [k33Arc_right hcfg huU huV (zmod6_parity_two_three m),
      k33Arc_left hcfg huU huV (zmod6_parity_three_zero m)]
  dsimp only [cycle4Curve]
  rw [cycle4_three_quarters_apply h12 h23, k33Arc_left hcfg huU huV (zmod6_parity_three_zero m)]

private lemma cycle4Curve_dirs_quarter {U V : Set Plane} {f : Plane → Plane → ℝ → Plane}
    {a b : ℝ} (hcfg : IsPLK33Config U V f a b) {u : ZMod 6 → Plane}
    (huU : ∀ i : ZMod 6, i.val % 2 = 0 → u i ∈ U)
    (huV : ∀ i : ZMod 6, i.val % 2 = 1 → u i ∈ V)
    (v_in v_out : ZMod 6 → Plane)
    (hv_in : ∀ k : ZMod 6, IsLeftVel (k33Arc f a b u (k - 1) k) 0 1 (v_in k))
    (hv_out : ∀ k : ZMod 6, IsRightVel (k33Arc f a b u k (k + 1)) 1 0 (v_out k))
    (m : ZMod 6) :
    IsCircuitDirsAt (cycle4Curve f a b u m) 0 1 (1 / 4)
      ((4 : ℝ) • v_in (m + 1)) ((4 : ℝ) • v_out (m + 1)) := by
  have h01 : k33Arc f a b u m (m + 1) 1 = k33Arc f a b u (m + 1) (m + 2) 0 := by
    rw [k33Arc_right hcfg huU huV (zmod6_parity_add_one m),
      k33Arc_left hcfg huU huV (zmod6_parity_one_two m)]
  exact isCircuitDirsAt_cycle4_quarter h01
    (by simpa [add_sub_cancel_right] using hv_in (m + 1))
    (by simpa [show m + 1 + 1 = m + 2 by ring] using hv_out (m + 1))

private lemma cycle4Curve_dirs_three_quarters {U V : Set Plane} {f : Plane → Plane → ℝ → Plane}
    {a b : ℝ} (hcfg : IsPLK33Config U V f a b) {u : ZMod 6 → Plane}
    (huU : ∀ i : ZMod 6, i.val % 2 = 0 → u i ∈ U)
    (huV : ∀ i : ZMod 6, i.val % 2 = 1 → u i ∈ V)
    (v_in : ZMod 6 → Plane)
    (hv_in : ∀ k : ZMod 6, IsLeftVel (k33Arc f a b u (k - 1) k) 0 1 (v_in k))
    {m : ZMod 6} {v₃₀ : Plane} (hv₃₀ : IsRightVel (k33Arc f a b u (m + 3) m) 1 0 v₃₀) :
    IsCircuitDirsAt (cycle4Curve f a b u m) 0 1 (3 / 4)
      ((4 : ℝ) • v_in (m + 3)) ((4 : ℝ) • v₃₀) := by
  have h12 : k33Arc f a b u (m + 1) (m + 2) 1 = k33Arc f a b u (m + 2) (m + 3) 0 := by
    rw [k33Arc_right hcfg huU huV (zmod6_parity_one_two m),
      k33Arc_left hcfg huU huV (zmod6_parity_two_three m)]
  have h23 : k33Arc f a b u (m + 2) (m + 3) 1 = k33Arc f a b u (m + 3) m 0 := by
    rw [k33Arc_right hcfg huU huV (zmod6_parity_two_three m),
      k33Arc_left hcfg huU huV (zmod6_parity_three_zero m)]
  exact isCircuitDirsAt_cycle4_three_quarters h12 h23
    (by simpa [show m + 3 - 1 = m + 2 by ring] using hv_in (m + 3)) hv₃₀

private lemma openImage_arc_subset_compl_cycle4_m {U V : Set Plane}
    {f : Plane → Plane → ℝ → Plane} {a b : ℝ} (hcfg : IsPLK33Config U V f a b)
    {u : ZMod 6 → Plane} (huU : ∀ i : ZMod 6, i.val % 2 = 0 → u i ∈ U)
    (huV : ∀ i : ZMod 6, i.val % 2 = 1 → u i ∈ V) (hu_inj : Function.Injective u)
    {m p q : ZMod 6} (hpq : (p.val + q.val) % 2 = 1)
    (hp_ne : p = m + 4 ∨ q = m + 4) :
    openImage (k33Arc f a b u p q) 0 1 ⊆ (intervalImage (cycle4Curve f a b u m) 0 1)ᶜ := by
  intro x hx hxC'
  rw [intervalImage_cycle4Curve hcfg huU huV m] at hxC'
  have hne4 := zmod6_add_four_ne m
  have hsub : ∀ {r s : ZMod 6}, (r.val + s.val) % 2 = 1 → m + 4 ≠ r → m + 4 ≠ s →
      x ∈ intervalImage (k33Arc f a b u r s) 0 1 → False := fun {r s} hrs hr hs hxrs ↦ by
    have hpair_ne : ¬ ((r = p ∧ s = q) ∨ (r = q ∧ s = p)) := by
      rcases hp_ne with rfl | rfl <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hr h1.symm
      · exact hs h2.symm
      · exact hs h2.symm
      · exact hr h1.symm
    have hdisj := disjoint_intervalImage_openImage
      (by rw [k33Arc_left hcfg huU huV hrs]; exact notMem_openImage_k33Arc hcfg huU huV hpq r)
      (by rw [k33Arc_right hcfg huU huV hrs]; exact notMem_openImage_k33Arc hcfg huU huV hpq s)
      (disjoint_openImage_k33Arc hcfg huU huV hu_inj hrs hpq hpair_ne)
    exact Set.disjoint_left.mp hdisj hxrs hx
  rcases hxC' with (hx0 | hx1) | (hx2 | hx3)
  · exact hsub (zmod6_parity_add_one m) hne4.1 hne4.2.1 hx0
  · exact hsub (zmod6_parity_one_two m) hne4.2.1 hne4.2.2.1 hx1
  · exact hsub (zmod6_parity_two_three m) hne4.2.2.1 hne4.2.2.2 hx2
  · exact hsub (zmod6_parity_three_zero m) hne4.2.2.2 hne4.1 hx3

private lemma isPLCircuit_cycle4_m {U V : Set Plane}
    {f : Plane → Plane → ℝ → Plane} {a b : ℝ} (hcfg : IsPLK33Config U V f a b)
    {u : ZMod 6 → Plane} (huU : ∀ i : ZMod 6, i.val % 2 = 0 → u i ∈ U)
    (huV : ∀ i : ZMod 6, i.val % 2 = 1 → u i ∈ V) (hu_inj : Function.Injective u)
    (m : ZMod 6) :
    IsPLCircuit (cycle4Curve f a b u m) 0 1 := by
  have hp0 := zmod6_parity_add_one m
  have hp1 := zmod6_parity_one_two m
  have hp2 := zmod6_parity_two_three m
  have hp3 := zmod6_parity_three_zero m
  have hdiag := zmod6_cycle4_diag_ne m
  have heq : ∀ i : Fin 4,
      ![k33Arc f a b u m (m + 1), k33Arc f a b u (m + 1) (m + 2),
        k33Arc f a b u (m + 2) (m + 3), k33Arc f a b u (m + 3) m] i =
        k33Arc f a b u (zmod6Cycle4Edge m i).1 (zmod6Cycle4Edge m i).2 := by
    intro i
    fin_cases i <;> rfl
  refine isPLCircuit_cycle4 (k33Arc_isPLArc hcfg huU huV hp0)
    (k33Arc_isPLArc hcfg huU huV hp1) (k33Arc_isPLArc hcfg huU huV hp2)
    (k33Arc_isPLArc hcfg huU huV hp3)
    (by rw [k33Arc_right hcfg huU huV hp0, k33Arc_left hcfg huU huV hp1])
    (by rw [k33Arc_right hcfg huU huV hp1, k33Arc_left hcfg huU huV hp2])
    (by rw [k33Arc_right hcfg huU huV hp2, k33Arc_left hcfg huU huV hp3])
    (by rw [k33Arc_right hcfg huU huV hp3, k33Arc_left hcfg huU huV hp0])
    (by rw [k33Arc_left hcfg huU huV hp0, k33Arc_left hcfg huU huV hp2]
        exact hu_inj.ne hdiag.1)
    (by rw [k33Arc_left hcfg huU huV hp1, k33Arc_left hcfg huU huV hp3]
        exact hu_inj.ne hdiag.2) ?_ ?_
  · intro i j
    rw [heq j, heq i, k33Arc_left hcfg huU huV (zmod6_cycle4_edge_parity m j)]
    exact notMem_openImage_k33Arc hcfg huU huV (zmod6_cycle4_edge_parity m i)
      (zmod6Cycle4Edge m j).1
  · intro i j hij
    rw [heq i, heq j]
    exact disjoint_openImage_k33Arc hcfg huU huV hu_inj
      (zmod6_cycle4_edge_parity m i) (zmod6_cycle4_edge_parity m j)
      (zmod6_cycle4_edge_disj m i j hij)

private lemma openImage_chord_concat_subset_compl_cycle4_m {U V : Set Plane}
    {f : Plane → Plane → ℝ → Plane} {a b : ℝ} (hcfg : IsPLK33Config U V f a b)
    {u : ZMod 6 → Plane} (huU : ∀ i : ZMod 6, i.val % 2 = 0 → u i ∈ U)
    (huV : ∀ i : ZMod 6, i.val % 2 = 1 → u i ∈ V) (hu_inj : Function.Injective u)
    (m : ZMod 6) :
    openImage (concat (k33Arc f a b u (m + 1) (m + 4))
      (k33Arc f a b u (m + 4) (m + 3)) 0 1) 0 1 ⊆
      (intervalImage (cycle4Curve f a b u m) 0 1)ᶜ := by
  have hp14 := zmod6_parity_one_four m
  have hp43 := zmod6_parity_four_three m
  have h14_disj :=
    openImage_arc_subset_compl_cycle4_m hcfg huU huV hu_inj hp14 (Or.inr rfl)
  have h43_disj :=
    openImage_arc_subset_compl_cycle4_m hcfg huU huV hu_inj hp43 (Or.inl rfl)
  rw [openImage_concat _ _ zero_lt_one, k33Arc_right hcfg huU huV hp14]
  refine union_subset (union_subset h14_disj ?_) h43_disj
  rw [singleton_subset_iff, mem_compl_iff]
  intro hxC'
  rw [intervalImage_cycle4Curve hcfg huU huV m] at hxC'
  have hne4 := zmod6_add_four_ne m
  have hnot : ∀ {r s : ZMod 6}, (r.val + s.val) % 2 = 1 → m + 4 ≠ r → m + 4 ≠ s →
      u (m + 4) ∈ intervalImage (k33Arc f a b u r s) 0 1 → False := fun hrs hr hs hxrs ↦ by
    rw [intervalImage_eq_openImage_union_endpoints, k33Arc_left hcfg huU huV hrs,
      k33Arc_right hcfg huU huV hrs] at hxrs
    rcases hxrs with hx | heq | heq
    · exact notMem_openImage_k33Arc hcfg huU huV hrs (m + 4) hx
    · exact hu_inj.ne hr heq
    · exact hu_inj.ne hs heq
  rcases hxC' with (hx | hx) | (hx | hx)
  · exact hnot (zmod6_parity_add_one m) hne4.1 hne4.2.1 hx
  · exact hnot (zmod6_parity_one_two m) hne4.2.1 hne4.2.2.1 hx
  · exact hnot (zmod6_parity_two_three m) hne4.2.2.1 hne4.2.2.2 hx
  · exact hnot (zmod6_parity_three_zero m) hne4.2.2.2 hne4.1 hx

private lemma chord_concat_quarter_mem {f g : ℝ → Plane} {S : Set Plane}
    (hsub : openImage f 0 1 ⊆ S) :
    concat f g 0 1 (1 / 4) ∈ openImage (concat f g 0 1) 0 1 ∩ S := by
  refine ⟨⟨1 / 4, ⟨by norm_num, by norm_num⟩, rfl⟩, hsub ?_⟩
  rw [concat_apply_le _ _ (by norm_num)]
  exact ⟨2 * (1 / 4 : ℝ) - 0, ⟨by norm_num, by norm_num⟩, rfl⟩

private lemma chord_concat_three_quarters_mem {f g : ℝ → Plane} {S : Set Plane}
    (hsub : openImage g 0 1 ⊆ S) :
    concat f g 0 1 (3 / 4) ∈ openImage (concat f g 0 1) 0 1 ∩ S := by
  refine ⟨⟨3 / 4, ⟨by norm_num, by norm_num⟩, rfl⟩, hsub ?_⟩
  rw [concat_apply_gt _ _ (by norm_num)]
  exact ⟨2 * (3 / 4 : ℝ) - 1, ⟨by norm_num, by norm_num⟩, rfl⟩

private lemma contradiction_right_at {U V : Set Plane}
    {f : Plane → Plane → ℝ → Plane} {a b : ℝ} (hcfg : IsPLK33Config U V f a b)
    {u : ZMod 6 → Plane} (huU : ∀ i : ZMod 6, i.val % 2 = 0 → u i ∈ U)
    (huV : ∀ i : ZMod 6, i.val % 2 = 1 → u i ∈ V) (hu_inj : Function.Injective u)
    {C : ℝ → Plane} (hC : IsPLCircuit C 0 1)
    (v_in v_out : ZMod 6 → Plane)
    (hv_in : ∀ k : ZMod 6, IsLeftVel (k33Arc f a b u (k - 1) k) 0 1 (v_in k))
    (hv_out : ∀ k : ZMod 6, IsRightVel (k33Arc f a b u k (k + 1)) 1 0 (v_out k))
    (hdirs : ∀ k : ZMod 6, ∃ t α_in α_out : ℝ, 0 < α_in ∧ 0 < α_out ∧ C t = u k ∧
      IsCircuitDirsAt C 0 1 t (α_in • v_in k) (α_out • v_out k))
    (m : ZMod 6)
    (hR1 : openImage (k33Arc f a b u (m + 1) (m + 4)) 0 1 ⊆ RightRegion C 0 1)
    (hR3 : openImage (k33Arc f a b u (m + 3) m) 0 1 ⊆ RightRegion C 0 1) :
    False := by
  let C' := cycle4Curve f a b u m
  have hC' : IsPLCircuit C' 0 1 := isPLCircuit_cycle4_m hcfg huU huV hu_inj m
  have hp3 := zmod6_parity_three_zero m
  have hp14 := zmod6_parity_one_four m
  have hp34 := zmod6_parity_three_four m
  have hp43 := zmod6_parity_four_three m
  have ha14 := k33Arc_isPLArc hcfg huU huV hp14
  have ha43 := k33Arc_isPLArc hcfg huU huV hp43
  obtain ⟨v₁₄, hv₁₄⟩ := ha14.1.exists_isRightVel ⟨le_rfl, zero_lt_one⟩
  obtain ⟨v₃₀, hv₃₀⟩ := (k33Arc_isPLArc hcfg huU huV hp3).1.exists_isRightVel ⟨le_rfl, zero_lt_one⟩
  have hC'_q : C' (1 / 4) = u (m + 1) := cycle4Curve_quarter hcfg huU huV m
  have hC'_3q : C' (3 / 4) = u (m + 3) := cycle4Curve_three_quarters hcfg huU huV m
  have hdir'_1 := cycle4Curve_dirs_quarter hcfg huU huV v_in v_out hv_in hv_out m
  have hdir'_3 := cycle4Curve_dirs_three_quarters hcfg huU huV v_in hv_in hv₃₀
  have h14_disj := openImage_arc_subset_compl_cycle4_m hcfg huU huV hu_inj hp14 (Or.inr rfl)
  have h43_disj := openImage_arc_subset_compl_cycle4_m hcfg huU huV hu_inj hp43 (Or.inl rfl)
  obtain ⟨t₁, α_in₁, α_out₁, hα_in₁, hα_out₁, hCt₁, hdir₁⟩ := hdirs (m + 1)
  have hR1_C : OnRightAtVertex (v_in (m + 1)) (v_out (m + 1)) v₁₄ := by
    have hraw := onRightAtVertex_of_openImage_subset_rightRegion hC ha14.1
      (by rw [k33Arc_left hcfg huU huV hp14, hCt₁]) hR1 hdir₁ hv₁₄
    exact (onRightAtVertex_smul_iff hα_in₁ hα_out₁ zero_lt_one).mp
      (by simpa only [one_smul] using hraw)
  have h14_subR : openImage (k33Arc f a b u (m + 1) (m + 4)) 0 1 ⊆ RightRegion C' 0 1 := by
    refine openImage_subset_rightRegion_of_isRightVel hC' ha14.1
      (by rw [k33Arc_left hcfg huU huV hp14, hC'_q]) h14_disj hdir'_1 hv₁₄ ?_
    simpa only [one_smul] using
      (onRightAtVertex_smul_iff zero_lt_four zero_lt_four zero_lt_one).mpr hR1_C
  obtain ⟨t₃, α_in₃, α_out₃, hα_in₃, hα_out₃, hCt₃, hdir₃⟩ := hdirs (m + 3)
  have hR3_C : OnRightAtVertex (v_in (m + 3)) (v_out (m + 3)) v₃₀ := by
    have hraw := onRightAtVertex_of_openImage_subset_rightRegion hC
      (k33Arc_isPLArc hcfg huU huV hp3).1 (by rw [k33Arc_left hcfg huU huV hp3, hCt₃])
      hR3 hdir₃ hv₃₀
    exact (onRightAtVertex_smul_iff hα_in₃ hα_out₃ zero_lt_one).mp
      (by simpa only [one_smul] using hraw)
  have hL3_C' : OnLeftAtVertex (v_in (m + 3)) v₃₀ (v_out (m + 3)) :=
    onLeftAtVertex_of_onRightAtVertex
      ((isLeftVel_def _ _ _ _).mp (hv_in (m + 3))).1
      ((isRightVel_def _ _ _ _).mp (hv_out (m + 3))).1
      ((isRightVel_def _ _ _ _).mp hv₃₀).1
      (no_backtrack_of_smul hC.2 hα_in₃ hα_out₃ hdir₃)
      (no_backtrack_of_smul hC'.2 zero_lt_four zero_lt_four hdir'_3) hR3_C
  have hv_out3 : IsRightVel (k33Arc f a b u (m + 3) (m + 4)) 1 0 (v_out (m + 3)) := by
    simpa [show m + 3 + 1 = m + 4 by ring] using hv_out (m + 3)
  have hv43 : IsLeftVel (k33Arc f a b u (m + 4) (m + 3)) 0 1 (-v_out (m + 3)) := by
    simpa [k33Arc_reverse hp34] using hv_out3.of_reverseCurve (a := 0)
  have h43_subL : openImage (k33Arc f a b u (m + 4) (m + 3)) 0 1 ⊆ LeftRegion C' 0 1 := by
    refine openImage_subset_leftRegion_of_isLeftVel ha43.1
      (by rw [k33Arc_right hcfg huU huV hp43, hC'_3q]) h43_disj hdir'_3 hv43 ?_
    rw [neg_neg]
    simpa only [one_smul] using
      (onLeftAtVertex_smul_iff zero_lt_four zero_lt_four zero_lt_one).mpr hL3_C'
  have hg_join : k33Arc f a b u (m + 1) (m + 4) 1 = k33Arc f a b u (m + 4) (m + 3) 0 := by
    rw [k33Arc_right hcfg huU huV hp14, k33Arc_left hcfg huU huV hp43]
  exact not_openImage_meet_left_and_right hC'
    (continuousOn_concat ha14.2.continuousOn ha43.2.continuousOn hg_join)
    (openImage_chord_concat_subset_compl_cycle4_m hcfg huU huV hu_inj m)
    ⟨_, chord_concat_three_quarters_mem h43_subL⟩ ⟨_, chord_concat_quarter_mem h14_subR⟩

private lemma contradiction_left_at {U V : Set Plane}
    {f : Plane → Plane → ℝ → Plane} {a b : ℝ} (hcfg : IsPLK33Config U V f a b)
    {u : ZMod 6 → Plane} (huU : ∀ i : ZMod 6, i.val % 2 = 0 → u i ∈ U)
    (huV : ∀ i : ZMod 6, i.val % 2 = 1 → u i ∈ V) (hu_inj : Function.Injective u)
    {C : ℝ → Plane} (hC : IsPLCircuit C 0 1)
    (v_in v_out : ZMod 6 → Plane)
    (hv_in : ∀ k : ZMod 6, IsLeftVel (k33Arc f a b u (k - 1) k) 0 1 (v_in k))
    (hv_out : ∀ k : ZMod 6, IsRightVel (k33Arc f a b u k (k + 1)) 1 0 (v_out k))
    (hdirs : ∀ k : ZMod 6, ∃ t α_in α_out : ℝ, 0 < α_in ∧ 0 < α_out ∧ C t = u k ∧
      IsCircuitDirsAt C 0 1 t (α_in • v_in k) (α_out • v_out k))
    (m : ZMod 6)
    (hL1 : openImage (k33Arc f a b u (m + 1) (m + 4)) 0 1 ⊆ LeftRegion C 0 1)
    (hL3 : openImage (k33Arc f a b u (m + 3) m) 0 1 ⊆ LeftRegion C 0 1) :
    False := by
  let C' := cycle4Curve f a b u m
  have hC' : IsPLCircuit C' 0 1 := isPLCircuit_cycle4_m hcfg huU huV hu_inj m
  have hp3 := zmod6_parity_three_zero m
  have hp14 := zmod6_parity_one_four m
  have hp34 := zmod6_parity_three_four m
  have hp43 := zmod6_parity_four_three m
  have ha14 := k33Arc_isPLArc hcfg huU huV hp14
  have ha43 := k33Arc_isPLArc hcfg huU huV hp43
  obtain ⟨v₁₄, hv₁₄⟩ := ha14.1.exists_isRightVel ⟨le_rfl, zero_lt_one⟩
  obtain ⟨v₃₀, hv₃₀⟩ := (k33Arc_isPLArc hcfg huU huV hp3).1.exists_isRightVel ⟨le_rfl, zero_lt_one⟩
  have hC'_q : C' (1 / 4) = u (m + 1) := cycle4Curve_quarter hcfg huU huV m
  have hC'_3q : C' (3 / 4) = u (m + 3) := cycle4Curve_three_quarters hcfg huU huV m
  have hdir'_1 := cycle4Curve_dirs_quarter hcfg huU huV v_in v_out hv_in hv_out m
  have hdir'_3 := cycle4Curve_dirs_three_quarters hcfg huU huV v_in hv_in hv₃₀
  have h14_disj := openImage_arc_subset_compl_cycle4_m hcfg huU huV hu_inj hp14 (Or.inr rfl)
  have h43_disj := openImage_arc_subset_compl_cycle4_m hcfg huU huV hu_inj hp43 (Or.inl rfl)
  obtain ⟨t₁, α_in₁, α_out₁, hα_in₁, hα_out₁, hCt₁, hdir₁⟩ := hdirs (m + 1)
  have hL1_C : OnLeftAtVertex (v_in (m + 1)) (v_out (m + 1)) v₁₄ := by
    have hraw := onLeftAtVertex_of_openImage_subset_leftRegion hC ha14.1
      (by rw [k33Arc_left hcfg huU huV hp14, hCt₁]) hL1 hdir₁ hv₁₄
    exact (onLeftAtVertex_smul_iff hα_in₁ hα_out₁ zero_lt_one).mp
      (by simpa only [one_smul] using hraw)
  have h14_subL : openImage (k33Arc f a b u (m + 1) (m + 4)) 0 1 ⊆ LeftRegion C' 0 1 := by
    refine openImage_subset_leftRegion_of_isRightVel ha14.1
      (by rw [k33Arc_left hcfg huU huV hp14, hC'_q]) h14_disj hdir'_1 hv₁₄ ?_
    simpa only [one_smul] using
      (onLeftAtVertex_smul_iff zero_lt_four zero_lt_four zero_lt_one).mpr hL1_C
  obtain ⟨t₃, α_in₃, α_out₃, hα_in₃, hα_out₃, hCt₃, hdir₃⟩ := hdirs (m + 3)
  have hL3_C : OnLeftAtVertex (v_in (m + 3)) (v_out (m + 3)) v₃₀ := by
    have hraw := onLeftAtVertex_of_openImage_subset_leftRegion hC
      (k33Arc_isPLArc hcfg huU huV hp3).1 (by rw [k33Arc_left hcfg huU huV hp3, hCt₃])
      hL3 hdir₃ hv₃₀
    exact (onLeftAtVertex_smul_iff hα_in₃ hα_out₃ zero_lt_one).mp
      (by simpa only [one_smul] using hraw)
  have hR3_C' : OnRightAtVertex (v_in (m + 3)) v₃₀ (v_out (m + 3)) :=
    onRightAtVertex_of_onLeftAtVertex
      ((isLeftVel_def _ _ _ _).mp (hv_in (m + 3))).1
      ((isRightVel_def _ _ _ _).mp (hv_out (m + 3))).1
      (no_backtrack_of_smul hC.2 hα_in₃ hα_out₃ hdir₃) hL3_C
  have hv_out3 : IsRightVel (k33Arc f a b u (m + 3) (m + 4)) 1 0 (v_out (m + 3)) := by
    simpa [show m + 3 + 1 = m + 4 by ring] using hv_out (m + 3)
  have hv43 : IsLeftVel (k33Arc f a b u (m + 4) (m + 3)) 0 1 (-v_out (m + 3)) := by
    simpa [k33Arc_reverse hp34] using hv_out3.of_reverseCurve (a := 0)
  have h43_subR : openImage (k33Arc f a b u (m + 4) (m + 3)) 0 1 ⊆ RightRegion C' 0 1 := by
    refine openImage_subset_rightRegion_of_isLeftVel hC' ha43.1
      (by rw [k33Arc_right hcfg huU huV hp43, hC'_3q]) h43_disj hdir'_3 hv43 ?_
    rw [neg_neg]
    simpa only [one_smul] using
      (onRightAtVertex_smul_iff zero_lt_four zero_lt_four zero_lt_one).mpr hR3_C'
  have hg_join : k33Arc f a b u (m + 1) (m + 4) 1 = k33Arc f a b u (m + 4) (m + 3) 0 := by
    rw [k33Arc_right hcfg huU huV hp14, k33Arc_left hcfg huU huV hp43]
  exact not_openImage_meet_left_and_right hC'
    (continuousOn_concat ha14.2.continuousOn ha43.2.continuousOn hg_join)
    (openImage_chord_concat_subset_compl_cycle4_m hcfg huU huV hu_inj m)
    ⟨_, chord_concat_quarter_mem h14_subL⟩ ⟨_, chord_concat_three_quarters_mem h43_subR⟩

/-! ### Main Theorem: Non-Existence of PL $K_{3,3}$-Configurations -/

/-- **Claim 2**: Piecewise-linear $K_{3,3}$-configurations do not exist in `Plane`. -/
theorem not_isPLK33Config {U V : Set Plane} {f : Plane → Plane → ℝ → Plane} {a b : ℝ} :
    ¬ IsPLK33Config U V f a b := by
  intro hcfg
  obtain ⟨u₀, u₂, u₄, h02, h04, h24, hU⟩ := Set.ncard_eq_three.mp hcfg.1.2.1
  obtain ⟨u₁, u₃, u₅, h13, h15, h35, hV⟩ := Set.ncard_eq_three.mp hcfg.1.2.2.1
  let u : ZMod 6 → Plane := zmod6Val u₀ u₁ u₂ u₃ u₄ u₅
  have huU : ∀ i : ZMod 6, i.val % 2 = 0 → u i ∈ U := by
    intro i hi
    rcases zmod6_even_eq i hi with rfl | rfl | rfl <;> rw [hU]
    · simp [u, zmod6Val_0]
    · simp [u, zmod6Val_2]
    · simp [u, zmod6Val_4]
  have huV : ∀ i : ZMod 6, i.val % 2 = 1 → u i ∈ V := by
    intro i hi
    rcases zmod6_odd_eq i hi with rfl | rfl | rfl <;> rw [hV]
    · simp [u, zmod6Val_1]
    · simp [u, zmod6Val_3]
    · simp [u, zmod6Val_5]
  have hu_inj : Function.Injective u := by
    intro i j hij
    by_contra hne
    rcases Nat.mod_two_eq_zero_or_one i.val with hi | hi <;>
      rcases Nat.mod_two_eq_zero_or_one j.val with hj | hj
    · rcases zmod6_even_eq i hi with rfl | rfl | rfl <;>
        rcases zmod6_even_eq j hj with rfl | rfl | rfl <;>
        simp only [u, zmod6Val_0, zmod6Val_2, zmod6Val_4] at hij
      · exact hne rfl
      · exact h02 hij
      · exact h04 hij
      · exact h02 hij.symm
      · exact hne rfl
      · exact h24 hij
      · exact h04 hij.symm
      · exact h24 hij.symm
      · exact hne rfl
    · exact Set.disjoint_left.mp hcfg.1.2.2.2.1 (huU i hi) (hij ▸ huV j hj)
    · exact Set.disjoint_left.mp hcfg.1.2.2.2.1 (huU j hj) (hij ▸ huV i hi)
    · rcases zmod6_odd_eq i hi with rfl | rfl | rfl <;>
        rcases zmod6_odd_eq j hj with rfl | rfl | rfl <;>
        simp only [u, zmod6Val_1, zmod6Val_3, zmod6Val_5] at hij
      · exact hne rfl
      · exact h13 hij
      · exact h15 hij
      · exact h13 hij.symm
      · exact hne rfl
      · exact h35 hij
      · exact h15 hij.symm
      · exact h35 hij.symm
      · exact hne rfl
  let arc := k33Arc f a b u
  let C := concat (concat (arc 0 1) (arc 1 2) 0 1)
    (concat (concat (arc 2 3) (arc 3 4) 0 1)
      (concat (arc 4 5) (arc 5 0) 0 1) 0 1) 0 1
  have hC : IsPLCircuit C 0 1 := isPLCircuit_cycle6 hcfg huU huV hu_inj
  choose v_in hv_in using fun k : ZMod 6 ↦
    (k33Arc_isPLArc hcfg huU huV (zmod6_parity_sub_one k)).1.exists_isLeftVel
      ⟨zero_lt_one, le_rfl⟩
  choose v_out hv_out using fun k : ZMod 6 ↦
    (k33Arc_isPLArc hcfg huU huV (zmod6_parity_add_one k)).1.exists_isRightVel
      ⟨le_rfl, zero_lt_one⟩
  have hdirs : ∀ k : ZMod 6, ∃ t α_in α_out : ℝ, 0 < α_in ∧ 0 < α_out ∧ C t = u k ∧
      IsCircuitDirsAt C 0 1 t (α_in • v_in k) (α_out • v_out k) := fun k ↦ by
    obtain ⟨hα_in, hα_out, hC_eq, hdir⟩ :=
      cycle6_dirs_at hcfg huU huV v_in v_out hv_in hv_out k
    exact ⟨_, _, _, hα_in, hα_out, hC_eq, hdir⟩
  have hside : ∀ k : ZMod 6, openImage (k33Arc f a b u k (k + 3)) 0 1 ⊆ LeftRegion C 0 1 ∨
      openImage (k33Arc f a b u k (k + 3)) 0 1 ⊆ RightRegion C 0 1 := fun k ↦
    openImage_subset_left_or_rightRegion hC
      (k33Arc_isPLArc hcfg huU huV (zmod6_parity_add_three k)).2.continuousOn
      (openImage_chord_subset_compl_cycle6 hcfg huU huV hu_inj k)
  have h03 : openImage (k33Arc f a b u 0 3) 0 1 ⊆ LeftRegion C 0 1 ∨
      openImage (k33Arc f a b u 0 3) 0 1 ⊆ RightRegion C 0 1 := by
    simpa only [show (0 + 3 : ZMod 6) = 3 by decide] using hside 0
  have h14 : openImage (k33Arc f a b u 1 4) 0 1 ⊆ LeftRegion C 0 1 ∨
      openImage (k33Arc f a b u 1 4) 0 1 ⊆ RightRegion C 0 1 := by
    simpa only [show (1 + 3 : ZMod 6) = 4 by decide] using hside 1
  have h25 : openImage (k33Arc f a b u 2 5) 0 1 ⊆ LeftRegion C 0 1 ∨
      openImage (k33Arc f a b u 2 5) 0 1 ⊆ RightRegion C 0 1 := by
    simpa only [show (2 + 3 : ZMod 6) = 5 by decide] using hside 2
  have h30_img : openImage (k33Arc f a b u 3 0) 0 1 = openImage (k33Arc f a b u 0 3) 0 1 :=
    openImage_k33Arc_symm (by decide)
  have h41_img : openImage (k33Arc f a b u 4 1) 0 1 = openImage (k33Arc f a b u 1 4) 0 1 :=
    openImage_k33Arc_symm (by decide)
  have h52_img : openImage (k33Arc f a b u 5 2) 0 1 = openImage (k33Arc f a b u 2 5) 0 1 :=
    openImage_k33Arc_symm (by decide)
  rcases h03 with h03L | h03R <;> rcases h14 with h14L | h14R <;> rcases h25 with h25L | h25R
  · exact contradiction_left_at hcfg huU huV hu_inj hC v_in v_out hv_in hv_out hdirs 0
      (by simpa using h14L) (by simpa [h30_img] using h03L)
  · exact contradiction_left_at hcfg huU huV hu_inj hC v_in v_out hv_in hv_out hdirs 0
      (by simpa using h14L) (by simpa [h30_img] using h03L)
  · exact contradiction_left_at hcfg huU huV hu_inj hC v_in v_out hv_in hv_out hdirs 2
      (by rw [show (2 + 1 : ZMod 6) = 3 by decide, show (2 + 4 : ZMod 6) = 0 by decide, h30_img]
          exact h03L)
      (by rw [show (2 + 3 : ZMod 6) = 5 by decide, h52_img]; exact h25L)
  · exact contradiction_right_at hcfg huU huV hu_inj hC v_in v_out hv_in hv_out hdirs 1
      (by rw [show (1 + 1 : ZMod 6) = 2 by decide, show (1 + 4 : ZMod 6) = 5 by decide]
          exact h25R)
      (by rw [show (1 + 3 : ZMod 6) = 4 by decide, h41_img]; exact h14R)
  · exact contradiction_left_at hcfg huU huV hu_inj hC v_in v_out hv_in hv_out hdirs 1
      (by rw [show (1 + 1 : ZMod 6) = 2 by decide, show (1 + 4 : ZMod 6) = 5 by decide]
          exact h25L)
      (by rw [show (1 + 3 : ZMod 6) = 4 by decide, h41_img]; exact h14L)
  · exact contradiction_right_at hcfg huU huV hu_inj hC v_in v_out hv_in hv_out hdirs 2
      (by rw [show (2 + 1 : ZMod 6) = 3 by decide, show (2 + 4 : ZMod 6) = 0 by decide, h30_img]
          exact h03R)
      (by rw [show (2 + 3 : ZMod 6) = 5 by decide, h52_img]; exact h25R)
  · exact contradiction_right_at hcfg huU huV hu_inj hC v_in v_out hv_in hv_out hdirs 0
      (by simpa using h14R) (by simpa [h30_img] using h03R)
  · exact contradiction_right_at hcfg huU huV hu_inj hC v_in v_out hv_in hv_out hdirs 0
      (by simpa using h14R) (by simpa [h30_img] using h03R)

end Papers.arxiv_2604_04296
