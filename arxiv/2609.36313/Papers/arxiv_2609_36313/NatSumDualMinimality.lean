module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grzegorz Jagiella,
   "On canonicity of almost linear minimal orders", arXiv:2609.36313 (v2),
   https://arxiv.org/abs/2609.36313v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_36313.MinimalOrders
public import Papers.arxiv_2609_36313.OmegaQE

/-!
# Minimality of the Linear Order `(ℕ ⊕ₗ ℕᵒᵈ, <)`

This module formalizes the first-order minimality of the archetypal `Type(ω + ω*)` linear order
`(ℕ ⊕ₗ ℕᵒᵈ, <)` (`ω + ω*`) in `Language.strictOrder`, via an Ehrenfeucht–Fraïssé invariant
tracking bounded distances to the bottom `ℕ`-end, top `ℕᵒᵈ`-end, and bounded positive intervals.

## Main declarations

- `isMinimal_natSumDualStrictOrder`: `(ℕ ⊕ₗ ℕᵒᵈ, <)` is a minimal `Language.strictOrder`
  structure.

## Source correspondence

- `minimal2.tex:187-188`, `minimal2.tex:235-237`: minimality of `(ω + ω*, <)` supporting the
  classification of minimal linear orders in Section 2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_36313

open Set FirstOrder FirstOrder.Language FirstOrder.Language.Structure

section NatSumDualMinimality

universe u v

private def qDepth {L : Language.{u, v}} {α : Type*} :
    ∀ {n : ℕ}, L.BoundedFormula α n → ℕ
  | _, .falsum => 0
  | _, .equal _ _ => 0
  | _, .rel _ _ => 0
  | _, .imp φ₁ φ₂ => max (qDepth φ₁) (qDepth φ₂)
  | _, .all φ => qDepth φ + 1

private def toOpt {α : Type*} {n : ℕ} : α ⊕ Fin (n + 1) → Option (α ⊕ Fin n)
  | Sum.inl a => some (Sum.inl a)
  | Sum.inr i => Fin.lastCases none (fun j ↦ some (Sum.inr j)) i

private lemma sum_elim_snoc_eq {M : Type*} {α : Type*} {n : ℕ}
    (u : α → M) (xs : Fin n → M) (z : M) :
    Sum.elim u (Fin.snoc xs z) = Option.elim' z (Sum.elim u xs) ∘ toOpt := by
  ext (a | i)
  · rfl
  · refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [toOpt]

private lemma eq_top_or_coe (x : WithTop ℕ) : x = ⊤ ∨ ∃ n : ℕ, x = (n : WithTop ℕ) := by
  cases x with
  | top => exact Or.inl rfl
  | coe n => exact Or.inr ⟨n, rfl⟩

private lemma wcoe_le {a b : ℕ} : (a : WithTop ℕ) ≤ (b : WithTop ℕ) ↔ a ≤ b :=
  WithTop.coe_le_coe

private lemma wcoe_lt {a b : ℕ} : (a : WithTop ℕ) < (b : WithTop ℕ) ↔ a < b :=
  WithTop.coe_lt_coe

private lemma wcoe_eq {a b : ℕ} : (a : WithTop ℕ) = (b : WithTop ℕ) ↔ a = b :=
  WithTop.coe_eq_coe

private lemma wcoe_add (a b : ℕ) :
    (a : WithTop ℕ) + (b : WithTop ℕ) = ((a + b : ℕ) : WithTop ℕ) :=
  rfl

private lemma wcoe_min (a b : ℕ) :
    min (a : WithTop ℕ) (b : WithTop ℕ) = ((min a b : ℕ) : WithTop ℕ) := by
  by_cases h : a ≤ b <;> simp [min_def, h]

private lemma le_self_add_wtop (x y : WithTop ℕ) : x ≤ x + y := by
  rcases eq_top_or_coe x with rfl | ⟨a, rfl⟩
  · simp
  · rcases eq_top_or_coe y with rfl | ⟨b, rfl⟩
    · simp
    · rw [wcoe_add, wcoe_le]; omega

private lemma le_add_self_wtop (x y : WithTop ℕ) : x ≤ y + x := by
  rw [add_comm]; exact le_self_add_wtop x y

private def distBot (x : ℕ ⊕ₗ ℕᵒᵈ) : WithTop ℕ :=
  Sum.elim (fun a : ℕ ↦ (a : WithTop ℕ)) (fun _ : ℕᵒᵈ ↦ ⊤) (ofLex x)

private def distTop (x : ℕ ⊕ₗ ℕᵒᵈ) : WithTop ℕ :=
  Sum.elim (fun _ : ℕ ↦ ⊤) (fun d : ℕᵒᵈ ↦ ((OrderDual.ofDual d : ℕ) : WithTop ℕ)) (ofLex x)

private def gap (x y : ℕ ⊕ₗ ℕᵒᵈ) : WithTop ℕ :=
  match ofLex x, ofLex y with
  | Sum.inl a, Sum.inl b => if a ≤ b then ((b - a : ℕ) : WithTop ℕ) else ⊤
  | Sum.inr d₁, Sum.inr d₂ =>
    if OrderDual.ofDual d₂ ≤ OrderDual.ofDual d₁ then
      ((OrderDual.ofDual d₁ - OrderDual.ofDual d₂ : ℕ) : WithTop ℕ)
    else ⊤
  | _, _ => ⊤

private def dualMap (x : ℕ ⊕ₗ ℕᵒᵈ) : ℕ ⊕ₗ ℕᵒᵈ :=
  Sum.elim (fun a : ℕ ↦ Sum.inrₗ (OrderDual.toDual a))
    (fun d : ℕᵒᵈ ↦ Sum.inlₗ (OrderDual.ofDual d)) (ofLex x)

private def shiftDown (x : ℕ ⊕ₗ ℕᵒᵈ) (g : ℕ) : ℕ ⊕ₗ ℕᵒᵈ :=
  Sum.elim (fun a : ℕ ↦ Sum.inlₗ (a - g))
    (fun d : ℕᵒᵈ ↦ Sum.inrₗ (OrderDual.toDual (OrderDual.ofDual d + g))) (ofLex x)

private def shiftUp (x : ℕ ⊕ₗ ℕᵒᵈ) (g : ℕ) : ℕ ⊕ₗ ℕᵒᵈ :=
  dualMap (shiftDown (dualMap x) g)

private lemma shiftDown_inl (a g : ℕ) : shiftDown (Sum.inlₗ a) g = Sum.inlₗ (a - g) := rfl

private lemma shiftDown_inr (d : ℕᵒᵈ) (g : ℕ) :
    shiftDown (Sum.inrₗ d) g = Sum.inrₗ (OrderDual.toDual (OrderDual.ofDual d + g)) := rfl

private lemma shiftUp_inl (a g : ℕ) : shiftUp (Sum.inlₗ a) g = Sum.inlₗ (a + g) := rfl

private lemma shiftUp_inr (d : ℕᵒᵈ) (g : ℕ) :
    shiftUp (Sum.inrₗ d) g = Sum.inrₗ (OrderDual.toDual (OrderDual.ofDual d - g)) := rfl

private lemma dualMap_dualMap (x : ℕ ⊕ₗ ℕᵒᵈ) : dualMap (dualMap x) = x := by
  obtain ⟨a | d, rfl⟩ := toLex.surjective x <;> rfl

private lemma dualMap_lt_dualMap {x y : ℕ ⊕ₗ ℕᵒᵈ} : dualMap x < dualMap y ↔ y < x := by
  obtain ⟨a | d, rfl⟩ := toLex.surjective x <;> obtain ⟨b | e, rfl⟩ := toLex.surjective y <;>
    simp [dualMap, Sum.Lex.lt_def]

private lemma dualMap_le_dualMap {x y : ℕ ⊕ₗ ℕᵒᵈ} : dualMap x ≤ dualMap y ↔ y ≤ x := by
  simp only [le_iff_lt_or_eq, dualMap_lt_dualMap]
  exact or_congr Iff.rfl
    ⟨fun h ↦ by simpa [dualMap_dualMap] using congr_arg dualMap h.symm, fun h ↦ congr_arg _ h.symm⟩

private lemma distBot_dualMap (x : ℕ ⊕ₗ ℕᵒᵈ) : distBot (dualMap x) = distTop x := by
  obtain ⟨a | d, rfl⟩ := toLex.surjective x <;> rfl

private lemma distTop_dualMap (x : ℕ ⊕ₗ ℕᵒᵈ) : distTop (dualMap x) = distBot x := by
  obtain ⟨a | d, rfl⟩ := toLex.surjective x <;> rfl

private lemma gap_dualMap (x y : ℕ ⊕ₗ ℕᵒᵈ) : gap (dualMap y) (dualMap x) = gap x y := by
  obtain ⟨a | d, rfl⟩ := toLex.surjective x <;> obtain ⟨b | e, rfl⟩ := toLex.surjective y <;>
    rfl

private lemma distBot_eq_add_gap {x y : ℕ ⊕ₗ ℕᵒᵈ} (h : x ≤ y) :
    distBot y = distBot x + gap x y := by
  obtain ⟨a | d, rfl⟩ := toLex.surjective x <;> obtain ⟨b | e, rfl⟩ := toLex.surjective y
  · have hab : a ≤ b := by simpa [Sum.Lex.le_def] using h
    simp only [distBot, gap, ofLex_toLex, Sum.elim_inl, hab, ↓reduceIte, wcoe_add, wcoe_eq]
    omega
  · simp [distBot, gap]
  · simp [Sum.Lex.le_def] at h
  · simp [distBot]

private lemma distTop_eq_gap_add {x y : ℕ ⊕ₗ ℕᵒᵈ} (h : x ≤ y) :
    distTop x = gap x y + distTop y := by
  rw [← distBot_dualMap, ← distBot_dualMap, ← gap_dualMap,
    distBot_eq_add_gap (dualMap_le_dualMap.mpr h), add_comm]

private lemma gap_add_gap {x y z : ℕ ⊕ₗ ℕᵒᵈ} (hxy : x ≤ y) (hyz : y ≤ z) :
    gap x z = gap x y + gap y z := by
  obtain ⟨a | d₁, rfl⟩ := toLex.surjective x <;>
    obtain ⟨b | d₂, rfl⟩ := toLex.surjective y <;>
    obtain ⟨c | d₃, rfl⟩ := toLex.surjective z
  · have h₁ : a ≤ b := by simpa [Sum.Lex.le_def] using hxy
    have h₂ : b ≤ c := by simpa [Sum.Lex.le_def] using hyz
    have h₃ : a ≤ c := le_trans h₁ h₂
    simp only [gap, ofLex_toLex, h₁, h₂, h₃, ↓reduceIte, wcoe_add, wcoe_eq]
    omega
  · simp [gap]
  · simp [Sum.Lex.le_def] at hyz
  · simp [gap]
  · simp [Sum.Lex.le_def] at hxy
  · simp [Sum.Lex.le_def] at hxy
  · simp [Sum.Lex.le_def] at hyz
  · have h₁ : OrderDual.ofDual d₂ ≤ OrderDual.ofDual d₁ := by simpa [Sum.Lex.le_def] using hxy
    have h₂ : OrderDual.ofDual d₃ ≤ OrderDual.ofDual d₂ := by simpa [Sum.Lex.le_def] using hyz
    have h₃ : OrderDual.ofDual d₃ ≤ OrderDual.ofDual d₁ := le_trans h₂ h₁
    simp only [gap, ofLex_toLex, h₁, h₂, h₃, ↓reduceIte, wcoe_add, wcoe_eq]
    omega

private lemma gap_self (x : ℕ ⊕ₗ ℕᵒᵈ) : gap x x = 0 := by
  obtain ⟨a | d, rfl⟩ := toLex.surjective x <;> simp [gap]

private lemma gap_eq_top_of_lt {x y : ℕ ⊕ₗ ℕᵒᵈ} (h : y < x) : gap x y = ⊤ := by
  obtain ⟨a | d, rfl⟩ := toLex.surjective x <;> obtain ⟨b | e, rfl⟩ := toLex.surjective y
  · have hba : b < a := by simpa [Sum.Lex.lt_def] using h
    simp [gap, not_le_of_gt hba]
  · simp [Sum.Lex.lt_def] at h
  · rfl
  · have hed : OrderDual.ofDual d < OrderDual.ofDual e := by simpa [Sum.Lex.lt_def] using h
    simp [gap, not_le_of_gt hed]

private lemma one_le_gap_of_lt {x y : ℕ ⊕ₗ ℕᵒᵈ} (h : x < y) :
    ((1 : ℕ) : WithTop ℕ) ≤ gap x y := by
  obtain ⟨a | d, rfl⟩ := toLex.surjective x <;> obtain ⟨b | e, rfl⟩ := toLex.surjective y
  · have hab : a < b := by simpa [Sum.Lex.lt_def] using h
    simp only [gap, ofLex_toLex, le_of_lt hab, ↓reduceIte, wcoe_le]; omega
  · simp [gap]
  · simp [Sum.Lex.lt_def] at h
  · have hed : OrderDual.ofDual e < OrderDual.ofDual d := by simpa [Sum.Lex.lt_def] using h
    simp only [gap, ofLex_toLex, le_of_lt hed, ↓reduceIte, wcoe_le]; omega

private lemma min_mono_of_le {K N : ℕ} {A B : WithTop ℕ} (hKN : K ≤ N)
    (h : min (N : WithTop ℕ) A = min (N : WithTop ℕ) B) :
    min (K : WithTop ℕ) A = min (K : WithTop ℕ) B := by
  have hle : (K : WithTop ℕ) ≤ (N : WithTop ℕ) := wcoe_le.mpr hKN
  rw [← min_eq_left hle, min_assoc, min_assoc, h]

private lemma min_add_eq_of_min_eq {K : ℕ} {A A' B B' : WithTop ℕ}
    (hA : min (K : WithTop ℕ) A = min (K : WithTop ℕ) A')
    (hB : min (K : WithTop ℕ) B = min (K : WithTop ℕ) B') :
    min (K : WithTop ℕ) (A + B) = min (K : WithTop ℕ) (A' + B') := by
  rcases eq_top_or_coe A with rfl | ⟨a, rfl⟩
  · have hA' : (K : WithTop ℕ) ≤ A' := by simpa using hA.symm
    simp [min_eq_left (le_trans hA' (le_self_add_wtop A' B'))]
  rcases eq_top_or_coe A' with rfl | ⟨a', rfl⟩
  · have hA : (K : WithTop ℕ) ≤ (a : WithTop ℕ) := by simpa using hA
    simp [min_eq_left (le_trans hA (le_self_add_wtop (a : WithTop ℕ) B))]
  rcases eq_top_or_coe B with rfl | ⟨b, rfl⟩
  · have hB' : (K : WithTop ℕ) ≤ B' := by simpa using hB.symm
    simp [min_eq_left (le_trans hB' (le_add_self_wtop B' (a' : WithTop ℕ)))]
  rcases eq_top_or_coe B' with rfl | ⟨b', rfl⟩
  · have hB : (K : WithTop ℕ) ≤ (b : WithTop ℕ) := by simpa using hB
    simp [min_eq_left (le_trans hB (le_add_self_wtop (b : WithTop ℕ) (a : WithTop ℕ)))]
  simp only [wcoe_min, wcoe_add, wcoe_eq] at hA hB ⊢
  omega

private lemma inl_lt_of_coe_lt_distBot {m : ℕ} {x : ℕ ⊕ₗ ℕᵒᵈ}
    (h : (m : WithTop ℕ) < distBot x) : Sum.inlₗ m < x := by
  obtain ⟨a | d, rfl⟩ := toLex.surjective x
  · exact Sum.Lex.inl_lt_inl_iff.mpr (wcoe_lt.mp h)
  · exact Sum.Lex.inl_lt_inr m d

private lemma eq_inl_of_distBot_eq_coe {x : ℕ ⊕ₗ ℕᵒᵈ} {n : ℕ}
    (h : distBot x = (n : WithTop ℕ)) : x = Sum.inlₗ n := by
  obtain ⟨a | d, rfl⟩ := toLex.surjective x
  · simp only [distBot, ofLex_toLex, Sum.elim_inl, wcoe_eq] at h
    exact congr_arg Sum.inlₗ h
  · simp only [distBot, ofLex_toLex, Sum.elim_inr] at h
    exact absurd h WithTop.top_ne_coe

private lemma shiftDown_lt_and_gap {r' : ℕ ⊕ₗ ℕᵒᵈ} {K g : ℕ} (hg : 0 < g)
    (h : ((K + g : ℕ) : WithTop ℕ) ≤ distBot r') :
    shiftDown r' g < r' ∧ (K : WithTop ℕ) ≤ distBot (shiftDown r' g) ∧
      gap (shiftDown r' g) r' = (g : WithTop ℕ) := by
  obtain ⟨n' | d', rfl⟩ := toLex.surjective r'
  · have hn : K + g ≤ n' := wcoe_le.mp (by simpa [distBot] using h)
    refine ⟨?_, ?_, ?_⟩
    · rw [shiftDown_inl, Sum.Lex.inl_lt_inl_iff]; omega
    · simp only [shiftDown_inl, distBot, ofLex_toLex, Sum.elim_inl, wcoe_le]; omega
    · simp only [shiftDown_inl, gap, ofLex_toLex, (by omega : n' - g ≤ n'), ↓reduceIte, wcoe_eq]
      omega
  · refine ⟨?_, by simp [shiftDown_inr, distBot], ?_⟩
    · rw [shiftDown_inr, Sum.Lex.inr_lt_inr_iff, OrderDual.toDual_lt]; omega
    · simp only [shiftDown_inr, gap, ofLex_toLex, OrderDual.ofDual_toDual,
        (by omega : OrderDual.ofDual d' ≤ OrderDual.ofDual d' + g), ↓reduceIte, wcoe_eq]
      omega

private lemma shiftUp_between_of_lt_gap {l r : ℕ ⊕ₗ ℕᵒᵈ} {g : ℕ}
    (hlr : l < r) (hg0 : 0 < g) (hg : (g : WithTop ℕ) < gap l r) :
    l < shiftUp l g ∧ shiftUp l g < r ∧ gap l (shiftUp l g) = (g : WithTop ℕ) := by
  obtain ⟨a | d₁, rfl⟩ := toLex.surjective l <;> obtain ⟨b | d₂, rfl⟩ := toLex.surjective r
  · have h1 : a < b := by simpa [Sum.Lex.lt_def] using hlr
    have h2 : g < b - a := wcoe_lt.mp (by simpa [gap, le_of_lt h1] using hg)
    refine ⟨?_, ?_, ?_⟩
    · rw [shiftUp_inl, Sum.Lex.inl_lt_inl_iff]; omega
    · rw [shiftUp_inl, Sum.Lex.inl_lt_inl_iff]; omega
    · simp only [shiftUp_inl, gap, ofLex_toLex, (by omega : a ≤ a + g), ↓reduceIte, wcoe_eq]
      omega
  · refine ⟨?_, ?_, ?_⟩
    · rw [shiftUp_inl, Sum.Lex.inl_lt_inl_iff]; omega
    · rw [shiftUp_inl]; exact Sum.Lex.inl_lt_inr _ _
    · simp only [shiftUp_inl, gap, ofLex_toLex, (by omega : a ≤ a + g), ↓reduceIte, wcoe_eq]
      omega
  · exact (Sum.Lex.not_inr_lt_inl hlr).elim
  · have h1 : OrderDual.ofDual d₂ < OrderDual.ofDual d₁ := by simpa [Sum.Lex.lt_def] using hlr
    have h2 : g < OrderDual.ofDual d₁ - OrderDual.ofDual d₂ :=
      wcoe_lt.mp (by simpa [gap, le_of_lt h1] using hg)
    refine ⟨?_, ?_, ?_⟩
    · rw [shiftUp_inr, Sum.Lex.inr_lt_inr_iff, OrderDual.lt_toDual]; omega
    · rw [shiftUp_inr, Sum.Lex.inr_lt_inr_iff, OrderDual.toDual_lt]; omega
    · simp only [shiftUp_inr, gap, ofLex_toLex, OrderDual.ofDual_toDual,
        (by omega : OrderDual.ofDual d₁ - g ≤ OrderDual.ofDual d₁), ↓reduceIte, wcoe_eq]
      omega

private lemma exists_lt_of_min_distBot {K : ℕ} {a r r' : ℕ ⊕ₗ ℕᵒᵈ} (har : a < r)
    (hdb : min ((2 * K + 2 : ℕ) : WithTop ℕ) (distBot r) =
      min ((2 * K + 2 : ℕ) : WithTop ℕ) (distBot r')) :
    ∃ b : ℕ ⊕ₗ ℕᵒᵈ, b < r' ∧
      min (K : WithTop ℕ) (distBot b) = min (K : WithTop ℕ) (distBot a) ∧
      min (K : WithTop ℕ) (gap b r') = min (K : WithTop ℕ) (gap a r) := by
  have hrec : distBot r = distBot a + gap a r := distBot_eq_add_gap har.le
  have hg1 : ((1 : ℕ) : WithTop ℕ) ≤ gap a r := one_le_gap_of_lt har
  by_cases haK : distBot a < (K : WithTop ℕ)
  · rcases eq_top_or_coe (distBot a) with haeq | ⟨m, haeq⟩
    · rw [haeq] at haK; exact (not_lt_of_ge le_top haK).elim
    · have hmK : m < K := wcoe_lt.mp (haeq ▸ haK)
      have ha_eq : a = Sum.inlₗ m := eq_inl_of_distBot_eq_coe haeq
      have hmr : (m : WithTop ℕ) < distBot r := by
        rw [hrec, haeq]
        rcases eq_top_or_coe (gap a r) with hgap | ⟨g, hgap⟩
        · simp [hgap]
        · have hg0 : 1 ≤ g := wcoe_le.mp (hgap ▸ hg1)
          rw [hgap, wcoe_add, wcoe_lt]; omega
      have hmr' : (m : WithTop ℕ) < distBot r' := by
        have hmN : (m : WithTop ℕ) < ((2 * K + 2 : ℕ) : WithTop ℕ) := wcoe_lt.mpr (by omega)
        have hmin := congr_arg (fun z ↦ (m : WithTop ℕ) < z) hdb
        simp only [lt_min_iff, hmN, true_and] at hmin
        exact hmin.mp hmr
      refine ⟨Sum.inlₗ m, inl_lt_of_coe_lt_distBot hmr', by rw [haeq]; simp [distBot], ?_⟩
      by_cases hbig : ((2 * K + 2 : ℕ) : WithTop ℕ) ≤ distBot r
      · have hbig' : ((2 * K + 2 : ℕ) : WithTop ℕ) ≤ distBot r' := by
          have hmin := hdb.symm; rw [min_eq_left hbig] at hmin; exact hmin ▸ min_le_right _ _
        have hga : (K : WithTop ℕ) ≤ gap a r := by
          rcases eq_top_or_coe (gap a r) with hgap | ⟨g, hgap⟩
          · simp [hgap]
          · have hle : 2 * K + 2 ≤ m + g := by
              rw [hrec, haeq, hgap, wcoe_add, wcoe_le] at hbig; exact hbig
            rw [hgap]; exact wcoe_le.mpr (by omega)
        have hgb : (K : WithTop ℕ) ≤ gap (Sum.inlₗ m) r' := by
          have hrec' := distBot_eq_add_gap (inl_lt_of_coe_lt_distBot hmr').le
          rcases eq_top_or_coe (gap (Sum.inlₗ m) r') with hgap' | ⟨g', hgap'⟩
          · simp [hgap']
          · have hle : 2 * K + 2 ≤ m + g' := by
              have hdbm : distBot (Sum.inlₗ m) = (m : WithTop ℕ) := rfl
              rw [hrec', hdbm, hgap', wcoe_add, wcoe_le] at hbig'; exact hbig'
            rw [hgap']; exact wcoe_le.mpr (by omega)
        rw [min_eq_left hgb, min_eq_left hga]
      · have hltN : distBot r < ((2 * K + 2 : ℕ) : WithTop ℕ) := lt_of_not_ge hbig
        have hdr : distBot r = distBot r' := by
          have hmin := hdb; rw [min_eq_right hltN.le] at hmin
          have hr'lt : distBot r' < ((2 * K + 2 : ℕ) : WithTop ℕ) :=
            (min_lt_iff.mp (hmin ▸ hltN)).resolve_left (lt_irrefl _)
          rwa [min_eq_right hr'lt.le] at hmin
        rcases eq_top_or_coe (distBot r) with hnr | ⟨n, hnr⟩
        · rw [hnr] at hltN; exact (not_lt_of_ge le_top hltN).elim
        · have hr1 : r = Sum.inlₗ n := eq_inl_of_distBot_eq_coe hnr
          have hr2 : r' = Sum.inlₗ n := eq_inl_of_distBot_eq_coe (hdr.symm.trans hnr)
          rw [← ha_eq, hr1, hr2]
  · have hKa : (K : WithTop ℕ) ≤ distBot a := le_of_not_gt haK
    by_cases hgapK : gap a r < (K : WithTop ℕ)
    · rcases eq_top_or_coe (gap a r) with hgeq | ⟨g, hgeq⟩
      · rw [hgeq] at hgapK; exact (not_lt_of_ge le_top hgapK).elim
      · have hg0 : 0 < g := by have : 1 ≤ g := wcoe_le.mp (hgeq ▸ hg1); omega
        have hgK : g < K := wcoe_lt.mp (hgeq ▸ hgapK)
        have hKgr : ((K + g : ℕ) : WithTop ℕ) ≤ distBot r := by
          rw [hrec, hgeq, ← wcoe_add]; exact add_le_add hKa le_rfl
        have hKgr' : ((K + g : ℕ) : WithTop ℕ) ≤ distBot r' := by
          have h1 : ((K + g : ℕ) : WithTop ℕ) ≤ min ((2 * K + 2 : ℕ) : WithTop ℕ) (distBot r) :=
            le_min (wcoe_le.mpr (by omega)) hKgr
          rw [hdb] at h1; exact le_trans h1 (min_le_right _ _)
        obtain ⟨hlt, hbK, hbg⟩ := shiftDown_lt_and_gap hg0 hKgr'
        refine ⟨shiftDown r' g, hlt, ?_, ?_⟩
        · rw [min_eq_left hbK, min_eq_left hKa]
        · rw [hbg, hgeq]
    · have hKgap : (K : WithTop ℕ) ≤ gap a r := le_of_not_gt hgapK
      have hmaxg : ((max K 1 : ℕ) : WithTop ℕ) ≤ gap a r := by
        rcases le_total K 1 with hK1 | h1K
        · simpa [max_eq_right hK1] using hg1
        · simpa [max_eq_left h1K] using hKgap
      have hmaxr : ((max (2 * K) 1 : ℕ) : WithTop ℕ) ≤ distBot r := by
        have h1 : (K : WithTop ℕ) + ((max K 1 : ℕ) : WithTop ℕ) ≤ distBot r := by
          rw [hrec]; exact add_le_add hKa hmaxg
        refine le_trans ?_ h1
        rw [wcoe_add, wcoe_le]; omega
      have hmaxr' : ((max (2 * K) 1 : ℕ) : WithTop ℕ) ≤ distBot r' := by
        have h1 : ((max (2 * K) 1 : ℕ) : WithTop ℕ) ≤
            min ((2 * K + 2 : ℕ) : WithTop ℕ) (distBot r) :=
          le_min (wcoe_le.mpr (by omega)) hmaxr
        rw [hdb] at h1; exact le_trans h1 (min_le_right _ _)
      have hKlt : (K : WithTop ℕ) < distBot r' :=
        lt_of_lt_of_le (wcoe_lt.mpr (by omega : K < max (2 * K) 1)) hmaxr'
      have hlt : Sum.inlₗ K < r' := inl_lt_of_coe_lt_distBot hKlt
      have hKgb : (K : WithTop ℕ) ≤ gap (Sum.inlₗ K) r' := by
        have hrec' := distBot_eq_add_gap hlt.le
        rcases eq_top_or_coe (gap (Sum.inlₗ K) r') with hgb | ⟨g', hgb⟩
        · simp [hgb]
        · have : max (2 * K) 1 ≤ K + g' := by
            have hdbK : distBot (Sum.inlₗ K) = (K : WithTop ℕ) := rfl
            rw [hrec', hdbK, hgb, wcoe_add, wcoe_le] at hmaxr'; exact hmaxr'
          rw [hgb]; exact wcoe_le.mpr (by omega)
      refine ⟨Sum.inlₗ K, hlt, ?_, ?_⟩
      · rw [min_eq_left hKa]; simp [distBot]
      · rw [min_eq_left hKgb, min_eq_left hKgap]

private lemma exists_gt_of_min_distTop {K : ℕ} {l a l' : ℕ ⊕ₗ ℕᵒᵈ} (hla : l < a)
    (hdt : min ((2 * K + 2 : ℕ) : WithTop ℕ) (distTop l) =
      min ((2 * K + 2 : ℕ) : WithTop ℕ) (distTop l')) :
    ∃ b : ℕ ⊕ₗ ℕᵒᵈ, l' < b ∧
      min (K : WithTop ℕ) (distTop b) = min (K : WithTop ℕ) (distTop a) ∧
      min (K : WithTop ℕ) (gap l' b) = min (K : WithTop ℕ) (gap l a) := by
  obtain ⟨c, hc, hbot, hgap⟩ := exists_lt_of_min_distBot (K := K) (r' := dualMap l')
    (dualMap_lt_dualMap.mpr hla) (by rw [distBot_dualMap, distBot_dualMap]; exact hdt)
  refine ⟨dualMap c, ?_, ?_, ?_⟩
  · rw [← dualMap_dualMap l', dualMap_lt_dualMap]; exact hc
  · rw [distTop_dualMap]; rw [distBot_dualMap] at hbot; exact hbot
  · rw [← dualMap_dualMap l', gap_dualMap]; rw [gap_dualMap] at hgap; exact hgap

private lemma exists_between_of_min_gap_left {K : ℕ} {l a r l' r' : ℕ ⊕ₗ ℕᵒᵈ}
    (hla : l < a) (har : a < r) (hlr' : l' < r')
    (hgap : min ((2 * K + 2 : ℕ) : WithTop ℕ) (gap l r) =
      min ((2 * K + 2 : ℕ) : WithTop ℕ) (gap l' r'))
    (hcase : gap l a < (K : WithTop ℕ) ∨
      ((K : WithTop ℕ) ≤ gap l a ∧ (K : WithTop ℕ) ≤ gap a r)) :
    ∃ b : ℕ ⊕ₗ ℕᵒᵈ, l' < b ∧ b < r' ∧
      min (K : WithTop ℕ) (gap l' b) = min (K : WithTop ℕ) (gap l a) ∧
      min (K : WithTop ℕ) (gap b r') = min (K : WithTop ℕ) (gap a r) := by
  have hrec : gap l r = gap l a + gap a r := gap_add_gap hla.le har.le
  have hg1 : ((1 : ℕ) : WithTop ℕ) ≤ gap l a := one_le_gap_of_lt hla
  have hg2 : ((1 : ℕ) : WithTop ℕ) ≤ gap a r := one_le_gap_of_lt har
  rcases hcase with hltK | ⟨hK1, hK2⟩
  · rcases eq_top_or_coe (gap l a) with hgeq | ⟨g, hgeq⟩
    · rw [hgeq] at hltK; exact (not_lt_of_ge le_top hltK).elim
    · have hg0 : 0 < g := by have : 1 ≤ g := wcoe_le.mp (hgeq ▸ hg1); omega
      have hgK : g < K := wcoe_lt.mp (hgeq ▸ hltK)
      have hg_lt_lr : (g : WithTop ℕ) < gap l r := by
        rw [hrec, hgeq]
        rcases eq_top_or_coe (gap a r) with hr2 | ⟨g₂, hr2⟩
        · simp [hr2]
        · have : 1 ≤ g₂ := wcoe_le.mp (hr2 ▸ hg2)
          rw [hr2, wcoe_add, wcoe_lt]; omega
      have hg_lt_lr' : (g : WithTop ℕ) < gap l' r' := by
        have hgN : (g : WithTop ℕ) < ((2 * K + 2 : ℕ) : WithTop ℕ) := wcoe_lt.mpr (by omega)
        have hmin := congr_arg (fun z ↦ (g : WithTop ℕ) < z) hgap
        simp only [lt_min_iff, hgN, true_and] at hmin
        exact hmin.mp hg_lt_lr
      obtain ⟨h1, h2, hgb⟩ := shiftUp_between_of_lt_gap hlr' hg0 hg_lt_lr'
      refine ⟨shiftUp l' g, h1, h2, by rw [hgb, hgeq], ?_⟩
      have hrec' : gap l' r' = (g : WithTop ℕ) + gap (shiftUp l' g) r' := by
        rw [← hgb]; exact gap_add_gap h1.le h2.le
      by_cases hbig : ((2 * K + 2 : ℕ) : WithTop ℕ) ≤ gap l r
      · have hbig' : ((2 * K + 2 : ℕ) : WithTop ℕ) ≤ gap l' r' := by
          have hmin := hgap.symm; rw [min_eq_left hbig] at hmin; exact hmin ▸ min_le_right _ _
        have haK : (K : WithTop ℕ) ≤ gap a r := by
          rcases eq_top_or_coe (gap a r) with hgar | ⟨g₂, hgar⟩
          · simp [hgar]
          · have : 2 * K + 2 ≤ g + g₂ := by
              rw [hrec, hgeq, hgar, wcoe_add, wcoe_le] at hbig; exact hbig
            rw [hgar]; exact wcoe_le.mpr (by omega)
        have hbK : (K : WithTop ℕ) ≤ gap (shiftUp l' g) r' := by
          rcases eq_top_or_coe (gap (shiftUp l' g) r') with hgbr | ⟨g₂, hgbr⟩
          · simp [hgbr]
          · have : 2 * K + 2 ≤ g + g₂ := by
              rw [hrec', hgbr, wcoe_add, wcoe_le] at hbig'; exact hbig'
            rw [hgbr]; exact wcoe_le.mpr (by omega)
        rw [min_eq_left hbK, min_eq_left haK]
      · have hltN : gap l r < ((2 * K + 2 : ℕ) : WithTop ℕ) := lt_of_not_ge hbig
        have heq_lr : gap l r = gap l' r' := by
          have hmin := hgap; rw [min_eq_right hltN.le] at hmin
          have hlr'lt : gap l' r' < ((2 * K + 2 : ℕ) : WithTop ℕ) :=
            (min_lt_iff.mp (hmin ▸ hltN)).resolve_left (lt_irrefl _)
          rwa [min_eq_right hlr'lt.le] at hmin
        have hadd : (g : WithTop ℕ) + gap (shiftUp l' g) r' = (g : WithTop ℕ) + gap a r := by
          rw [← hrec', ← heq_lr, hrec, hgeq]
        rcases eq_top_or_coe (gap (shiftUp l' g) r') with hgb2 | ⟨a₁, hgb2⟩ <;>
          rcases eq_top_or_coe (gap a r) with hga2 | ⟨a₂, hga2⟩
        · rw [hgb2, hga2]
        · rw [hgb2, hga2, WithTop.add_top, wcoe_add] at hadd
          exact (WithTop.top_ne_coe hadd).elim
        · rw [hgb2, hga2, WithTop.add_top, wcoe_add] at hadd
          exact (WithTop.coe_ne_top hadd).elim
        · rw [hgb2, hga2, wcoe_add, wcoe_add, wcoe_eq] at hadd
          have ha : a₁ = a₂ := by omega
          rw [hgb2, hga2, ha]
  · let k₁ := max K 1
    have hk₁_pos : 0 < k₁ := by omega
    have hk₁_1 : (k₁ : WithTop ℕ) ≤ gap l a := by
      rcases le_total K 1 with hK1' | h1K'
      · simpa [k₁, max_eq_right hK1'] using hg1
      · simpa [k₁, max_eq_left h1K'] using hK1
    have hk₁_2 : (k₁ : WithTop ℕ) ≤ gap a r := by
      rcases le_total K 1 with hK1' | h1K'
      · simpa [k₁, max_eq_right hK1'] using hg2
      · simpa [k₁, max_eq_left h1K'] using hK2
    have hk2_le : ((k₁ + k₁ : ℕ) : WithTop ℕ) ≤ gap l r := by
      rw [hrec, ← wcoe_add]; exact add_le_add hk₁_1 hk₁_2
    have hk2_le' : ((k₁ + k₁ : ℕ) : WithTop ℕ) ≤ gap l' r' := by
      have h1 : ((k₁ + k₁ : ℕ) : WithTop ℕ) ≤ min ((2 * K + 2 : ℕ) : WithTop ℕ) (gap l r) :=
        le_min (wcoe_le.mpr (by omega)) hk2_le
      rw [hgap] at h1; exact le_trans h1 (min_le_right _ _)
    have hk₁_lt' : (k₁ : WithTop ℕ) < gap l' r' :=
      lt_of_lt_of_le (wcoe_lt.mpr (by omega : k₁ < k₁ + k₁)) hk2_le'
    obtain ⟨h1, h2, hgb⟩ := shiftUp_between_of_lt_gap hlr' hk₁_pos hk₁_lt'
    have hrec' : gap l' r' = (k₁ : WithTop ℕ) + gap (shiftUp l' k₁) r' := by
      rw [← hgb]; exact gap_add_gap h1.le h2.le
    have hK_gb : (K : WithTop ℕ) ≤ gap l' (shiftUp l' k₁) := by
      rw [hgb]; exact wcoe_le.mpr (le_max_left K 1)
    have hK_br : (K : WithTop ℕ) ≤ gap (shiftUp l' k₁) r' := by
      rcases eq_top_or_coe (gap (shiftUp l' k₁) r') with hgbr | ⟨g₂, hgbr⟩
      · simp [hgbr]
      · have : k₁ + k₁ ≤ k₁ + g₂ := by
          rw [hrec', hgbr, wcoe_add, wcoe_le] at hk2_le'; exact hk2_le'
        rw [hgbr]; exact wcoe_le.mpr (by omega)
    refine ⟨shiftUp l' k₁, h1, h2, ?_, ?_⟩
    · rw [min_eq_left hK_gb, min_eq_left hK1]
    · rw [min_eq_left hK_br, min_eq_left hK2]

private lemma exists_between_of_min_gap {K : ℕ} {l a r l' r' : ℕ ⊕ₗ ℕᵒᵈ}
    (hla : l < a) (har : a < r) (hlr' : l' < r')
    (hgap : min ((2 * K + 2 : ℕ) : WithTop ℕ) (gap l r) =
      min ((2 * K + 2 : ℕ) : WithTop ℕ) (gap l' r')) :
    ∃ b : ℕ ⊕ₗ ℕᵒᵈ, l' < b ∧ b < r' ∧
      min (K : WithTop ℕ) (gap l' b) = min (K : WithTop ℕ) (gap l a) ∧
      min (K : WithTop ℕ) (gap b r') = min (K : WithTop ℕ) (gap a r) := by
  by_cases h1 : gap l a < (K : WithTop ℕ)
  · exact exists_between_of_min_gap_left hla har hlr' hgap (Or.inl h1)
  · have hK1 : (K : WithTop ℕ) ≤ gap l a := le_of_not_gt h1
    by_cases h2 : gap a r < (K : WithTop ℕ)
    · obtain ⟨c, hc1, hc2, hgc1, hgc2⟩ := exists_between_of_min_gap_left (K := K)
        (l' := dualMap r') (r' := dualMap l')
        (dualMap_lt_dualMap.mpr har) (dualMap_lt_dualMap.mpr hla) (dualMap_lt_dualMap.mpr hlr')
        (by rw [gap_dualMap, gap_dualMap]; exact hgap)
        (Or.inl (by rw [gap_dualMap]; exact h2))
      refine ⟨dualMap c, ?_, ?_, ?_, ?_⟩
      · rw [← dualMap_dualMap l', dualMap_lt_dualMap]; exact hc2
      · rw [← dualMap_dualMap r', dualMap_lt_dualMap]; exact hc1
      · rw [← dualMap_dualMap l', gap_dualMap]; rw [gap_dualMap] at hgc2; exact hgc2
      · rw [← dualMap_dualMap r', gap_dualMap]; rw [gap_dualMap] at hgc1; exact hgc1
    · exact exists_between_of_min_gap_left hla har hlr' hgap (Or.inr ⟨hK1, le_of_not_gt h2⟩)

private def SameSumDualCfg {α : Type*} (K : ℕ) (u v : α → ℕ ⊕ₗ ℕᵒᵈ) : Prop :=
  (∀ i j, u i < u j ↔ v i < v j) ∧
  (∀ i j, u i = u j ↔ v i = v j) ∧
  (∀ i, min (K : WithTop ℕ) (distBot (u i)) = min (K : WithTop ℕ) (distBot (v i))) ∧
  (∀ i, min (K : WithTop ℕ) (distTop (u i)) = min (K : WithTop ℕ) (distTop (v i))) ∧
  (∀ i j, min (K : WithTop ℕ) (gap (u i) (u j)) = min (K : WithTop ℕ) (gap (v i) (v j)))

private lemma SameSumDualCfg.symm {α : Type*} {K : ℕ} {u v : α → ℕ ⊕ₗ ℕᵒᵈ}
    (h : SameSumDualCfg K u v) : SameSumDualCfg K v u :=
  ⟨fun i j ↦ (h.1 i j).symm, fun i j ↦ (h.2.1 i j).symm, fun i ↦ (h.2.2.1 i).symm,
    fun i ↦ (h.2.2.2.1 i).symm, fun i j ↦ (h.2.2.2.2 i j).symm⟩

private lemma SameSumDualCfg.mono {α : Type*} {K N : ℕ} (hKN : K ≤ N) {u v : α → ℕ ⊕ₗ ℕᵒᵈ}
    (h : SameSumDualCfg N u v) : SameSumDualCfg K u v :=
  ⟨h.1, h.2.1, fun i ↦ min_mono_of_le hKN (h.2.2.1 i),
    fun i ↦ min_mono_of_le hKN (h.2.2.2.1 i),
    fun i j ↦ min_mono_of_le hKN (h.2.2.2.2 i j)⟩

private lemma SameSumDualCfg.comp {α β : Type*} {K : ℕ} {u v : α → ℕ ⊕ₗ ℕᵒᵈ} (f : β → α)
    (h : SameSumDualCfg K u v) : SameSumDualCfg K (u ∘ f) (v ∘ f) :=
  ⟨fun i j ↦ h.1 (f i) (f j), fun i j ↦ h.2.1 (f i) (f j), fun i ↦ h.2.2.1 (f i),
    fun i ↦ h.2.2.2.1 (f i), fun i j ↦ h.2.2.2.2 (f i) (f j)⟩

private lemma eq_iff_of_lt_and_gt {a b x y : ℕ ⊕ₗ ℕᵒᵈ}
    (hlt : x < a ↔ y < b) (hgt : a < x ↔ b < y) : a = x ↔ b = y :=
  ⟨fun h ↦ eq_comm.mp (((lt_trichotomy y b).resolve_left fun hy ↦
      lt_irrefl _ (h ▸ hlt.mpr hy)).resolve_right fun hy ↦ lt_irrefl _ (h ▸ hgt.mpr hy)),
   fun h ↦ eq_comm.mp (((lt_trichotomy x a).resolve_left fun hx ↦
      lt_irrefl _ (h ▸ hlt.mp hx)).resolve_right fun hx ↦ lt_irrefl _ (h ▸ hgt.mp hx))⟩

private lemma sameSumDualCfg_option_of_point {β : Type*} {K : ℕ} {u v : β → ℕ ⊕ₗ ℕᵒᵈ}
    (huv : SameSumDualCfg K u v) {a b : ℕ ⊕ₗ ℕᵒᵈ}
    (hlt : ∀ i, u i < a ↔ v i < b) (hgt : ∀ i, a < u i ↔ b < v i)
    (hbot : min (K : WithTop ℕ) (distBot a) = min (K : WithTop ℕ) (distBot b))
    (htop : min (K : WithTop ℕ) (distTop a) = min (K : WithTop ℕ) (distTop b))
    (hgapL : ∀ i, min (K : WithTop ℕ) (gap (u i) a) = min (K : WithTop ℕ) (gap (v i) b))
    (hgapR : ∀ i, min (K : WithTop ℕ) (gap a (u i)) = min (K : WithTop ℕ) (gap b (v i))) :
    SameSumDualCfg K (Option.elim' a u) (Option.elim' b v) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | i) (_ | j) <;> simp [hlt, hgt, huv.1]
  · rintro (_ | i) (_ | j)
    · simp
    · exact eq_iff_of_lt_and_gt (hlt j) (hgt j)
    · simpa [eq_comm] using eq_iff_of_lt_and_gt (hlt i) (hgt i)
    · exact huv.2.1 i j
  · rintro (_ | i) <;> [exact hbot; exact huv.2.2.1 i]
  · rintro (_ | i) <;> [exact htop; exact huv.2.2.2.1 i]
  · rintro (_ | i) (_ | j) <;> simp [gap_self, hgapR, hgapL, huv.2.2.2.2]

private lemma exists_sameSumDualCfg_option {β : Type*} [Finite β] {K : ℕ}
    {u v : β → ℕ ⊕ₗ ℕᵒᵈ} (huv : SameSumDualCfg (2 * K + 2) u v) (a : ℕ ⊕ₗ ℕᵒᵈ) :
    ∃ b : ℕ ⊕ₗ ℕᵒᵈ, SameSumDualCfg K (Option.elim' a u) (Option.elim' b v) := by
  classical
  have huvK : SameSumDualCfg K u v := huv.mono (by omega)
  by_cases hhit : ∃ i : β, u i = a
  · obtain ⟨i₀, rfl⟩ := hhit
    exact ⟨v i₀, sameSumDualCfg_option_of_point huvK (fun i ↦ huv.1 i i₀) (fun i ↦ huv.1 i₀ i)
      (huvK.2.2.1 i₀) (huvK.2.2.2.1 i₀) (fun i ↦ huvK.2.2.2.2 i i₀) (fun i ↦ huvK.2.2.2.2 i₀ i)⟩
  · push Not at hhit
    let : Fintype β := Fintype.ofFinite β
    let below := Finset.univ.filter (fun i : β ↦ u i < a)
    let above := Finset.univ.filter (fun i : β ↦ a < u i)
    have hpart : ∀ i : β, i ∈ below ∨ i ∈ above := fun i ↦ by
      simp only [below, above, Finset.mem_filter, Finset.mem_univ, true_and]
      exact lt_or_gt_of_ne (hhit i)
    by_cases hbel : below.Nonempty
    · obtain ⟨i₀, hi₀, hi₀max⟩ := Finset.exists_max_image below u hbel
      have hu₀ : u i₀ < a := (Finset.mem_filter.mp hi₀).2
      have hbel_le : ∀ i : β, u i < a → u i ≤ u i₀ := fun i hi ↦
        hi₀max i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
      have hv_le : ∀ i : β, u i < a → v i ≤ v i₀ := fun i hi ↦
        (lt_or_eq_of_le (hbel_le i hi)).elim (fun h ↦ ((huv.1 i i₀).mp h).le)
          fun h ↦ ((huv.2.1 i i₀).mp h).le
      by_cases habv : above.Nonempty
      · obtain ⟨i₁, hi₁, hi₁min⟩ := Finset.exists_min_image above u habv
        have hu₁ : a < u i₁ := (Finset.mem_filter.mp hi₁).2
        have habv_le : ∀ i : β, a < u i → u i₁ ≤ u i := fun i hi ↦
          hi₁min i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
        have hv_ge : ∀ i : β, a < u i → v i₁ ≤ v i := fun i hi ↦
          (lt_or_eq_of_le (habv_le i hi)).elim (fun h ↦ ((huv.1 i₁ i).mp h).le)
            fun h ↦ ((huv.2.1 i₁ i).mp h).le
        obtain ⟨b, hvb₀, hbv₁, hgap0, hgap1⟩ := exists_between_of_min_gap hu₀ hu₁
          ((huv.1 i₀ i₁).mp (lt_trans hu₀ hu₁)) (huv.2.2.2.2 i₀ i₁)
        refine ⟨b, sameSumDualCfg_option_of_point huvK ?_ ?_ ?_ ?_ ?_ ?_⟩
        · intro i; rcases lt_or_gt_of_ne (hhit i) with hi | hi
          · exact iff_of_true hi (lt_of_le_of_lt (hv_le i hi) hvb₀)
          · exact iff_of_false (not_lt_of_gt hi) (not_lt_of_gt (lt_of_lt_of_le hbv₁ (hv_ge i hi)))
        · intro i; rcases lt_or_gt_of_ne (hhit i) with hi | hi
          · exact iff_of_false (not_lt_of_gt hi) (not_lt_of_gt (lt_of_le_of_lt (hv_le i hi) hvb₀))
          · exact iff_of_true hi (lt_of_lt_of_le hbv₁ (hv_ge i hi))
        · rw [distBot_eq_add_gap hu₀.le, distBot_eq_add_gap hvb₀.le]
          exact min_add_eq_of_min_eq (huvK.2.2.1 i₀) hgap0.symm
        · rw [distTop_eq_gap_add hu₁.le, distTop_eq_gap_add hbv₁.le]
          exact min_add_eq_of_min_eq hgap1.symm (huvK.2.2.2.1 i₁)
        · intro i; rcases lt_or_gt_of_ne (hhit i) with hi | hi
          · rw [gap_add_gap (hbel_le i hi) hu₀.le, gap_add_gap (hv_le i hi) hvb₀.le]
            exact min_add_eq_of_min_eq (huvK.2.2.2.2 i i₀) hgap0.symm
          · rw [gap_eq_top_of_lt hi, gap_eq_top_of_lt (lt_of_lt_of_le hbv₁ (hv_ge i hi))]
        · intro i; rcases lt_or_gt_of_ne (hhit i) with hi | hi
          · rw [gap_eq_top_of_lt hi, gap_eq_top_of_lt (lt_of_le_of_lt (hv_le i hi) hvb₀)]
          · rw [gap_add_gap hu₁.le (habv_le i hi), gap_add_gap hbv₁.le (hv_ge i hi)]
            exact min_add_eq_of_min_eq hgap1.symm (huvK.2.2.2.2 i₁ i)
      · have hall_bel : ∀ i : β, u i < a := fun i ↦
          (hpart i).elim (fun h ↦ (Finset.mem_filter.mp h).2) fun h ↦ (habv ⟨i, h⟩).elim
        obtain ⟨b, hvb₀, htop, hgap0⟩ := exists_gt_of_min_distTop hu₀ (huv.2.2.2.1 i₀)
        refine ⟨b, sameSumDualCfg_option_of_point huvK ?_ ?_ ?_ htop.symm ?_ ?_⟩
        · intro i; exact iff_of_true (hall_bel i) (lt_of_le_of_lt (hv_le i (hall_bel i)) hvb₀)
        · intro i; exact iff_of_false (not_lt_of_gt (hall_bel i))
            (not_lt_of_gt (lt_of_le_of_lt (hv_le i (hall_bel i)) hvb₀))
        · rw [distBot_eq_add_gap hu₀.le, distBot_eq_add_gap hvb₀.le]
          exact min_add_eq_of_min_eq (huvK.2.2.1 i₀) hgap0.symm
        · intro i; rw [gap_add_gap (hbel_le i (hall_bel i)) hu₀.le,
            gap_add_gap (hv_le i (hall_bel i)) hvb₀.le]
          exact min_add_eq_of_min_eq (huvK.2.2.2.2 i i₀) hgap0.symm
        · intro i; rw [gap_eq_top_of_lt (hall_bel i),
            gap_eq_top_of_lt (lt_of_le_of_lt (hv_le i (hall_bel i)) hvb₀)]
    · by_cases habv : above.Nonempty
      · have hall_abv : ∀ i : β, a < u i := fun i ↦
          (hpart i).elim (fun h ↦ (hbel ⟨i, h⟩).elim) fun h ↦ (Finset.mem_filter.mp h).2
        obtain ⟨i₁, hi₁, hi₁min⟩ := Finset.exists_min_image above u habv
        have hu₁ : a < u i₁ := (Finset.mem_filter.mp hi₁).2
        have habv_le : ∀ i : β, a < u i → u i₁ ≤ u i := fun i hi ↦
          hi₁min i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
        have hv_ge : ∀ i : β, a < u i → v i₁ ≤ v i := fun i hi ↦
          (lt_or_eq_of_le (habv_le i hi)).elim (fun h ↦ ((huv.1 i₁ i).mp h).le)
            fun h ↦ ((huv.2.1 i₁ i).mp h).le
        obtain ⟨b, hbv₁, hbot, hgap1⟩ := exists_lt_of_min_distBot hu₁ (huv.2.2.1 i₁)
        refine ⟨b, sameSumDualCfg_option_of_point huvK ?_ ?_ hbot.symm ?_ ?_ ?_⟩
        · intro i; exact iff_of_false (not_lt_of_gt (hall_abv i))
            (not_lt_of_gt (lt_of_lt_of_le hbv₁ (hv_ge i (hall_abv i))))
        · intro i; exact iff_of_true (hall_abv i) (lt_of_lt_of_le hbv₁ (hv_ge i (hall_abv i)))
        · rw [distTop_eq_gap_add hu₁.le, distTop_eq_gap_add hbv₁.le]
          exact min_add_eq_of_min_eq hgap1.symm (huvK.2.2.2.1 i₁)
        · intro i; rw [gap_eq_top_of_lt (hall_abv i),
            gap_eq_top_of_lt (lt_of_lt_of_le hbv₁ (hv_ge i (hall_abv i)))]
        · intro i; rw [gap_add_gap hu₁.le (habv_le i (hall_abv i)),
            gap_add_gap hbv₁.le (hv_ge i (hall_abv i))]
          exact min_add_eq_of_min_eq hgap1.symm (huvK.2.2.2.2 i₁ i)
      · have hempty : IsEmpty β := ⟨fun i ↦ (hpart i).elim (fun h ↦ hbel ⟨i, h⟩)
          fun h ↦ habv ⟨i, h⟩⟩
        exact ⟨a, sameSumDualCfg_option_of_point huvK (fun i ↦ (hempty.false i).elim)
          (fun i ↦ (hempty.false i).elim) rfl rfl (fun i ↦ (hempty.false i).elim)
          (fun i ↦ (hempty.false i).elim)⟩

private def Kseq : ℕ → ℕ
  | 0 => 0
  | r + 1 => 2 * Kseq r + 2

private lemma Kseq_mono {a b : ℕ} (h : a ≤ b) : Kseq a ≤ Kseq b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (by dsimp only [Kseq]; omega)

private lemma realize_iff_of_sameSumDualCfg {α : Type*} [Finite α] :
    ∀ {n : ℕ} (φ : Language.strictOrder.BoundedFormula α n)
      {u v : α → ℕ ⊕ₗ ℕᵒᵈ} {xs ys : Fin n → ℕ ⊕ₗ ℕᵒᵈ},
      SameSumDualCfg (Kseq (qDepth φ)) (Sum.elim u xs) (Sum.elim v ys) →
        (@BoundedFormula.Realize Language.strictOrder (ℕ ⊕ₗ ℕᵒᵈ)
          (strictOrderStructure (ℕ ⊕ₗ ℕᵒᵈ)) α n φ u xs ↔
        @BoundedFormula.Realize Language.strictOrder (ℕ ⊕ₗ ℕᵒᵈ)
          (strictOrderStructure (ℕ ⊕ₗ ℕᵒᵈ)) α n φ v ys)
  | _, .falsum, _, _, _, _, _ => Iff.rfl
  | _, .equal t₁ t₂, u, v, xs, ys, hcfg => by
    let _ : Language.strictOrder.Structure (ℕ ⊕ₗ ℕᵒᵈ) := strictOrderStructure (ℕ ⊕ₗ ℕᵒᵈ)
    change t₁.realize (Sum.elim u xs) = t₂.realize (Sum.elim u xs) ↔
      t₁.realize (Sum.elim v ys) = t₂.realize (Sum.elim v ys)
    rw [← strictOrder.Term.var_toVar t₁, ← strictOrder.Term.var_toVar t₂]
    exact hcfg.2.1 (strictOrder.Term.toVar t₁) (strictOrder.Term.toVar t₂)
  | _, .rel R ts, u, v, xs, ys, hcfg => by
    let _ : Language.strictOrder.Structure (ℕ ⊕ₗ ℕᵒᵈ) := strictOrderStructure (ℕ ⊕ₗ ℕᵒᵈ)
    cases R
    change RelMap (ltSymb : Language.strictOrder.Relations 2)
        (fun i ↦ (ts i).realize (Sum.elim u xs)) ↔
      RelMap (ltSymb : Language.strictOrder.Relations 2)
        (fun i ↦ (ts i).realize (Sum.elim v ys))
    simp only [relMap_ltSymb]
    rw [← strictOrder.Term.var_toVar (ts 0), ← strictOrder.Term.var_toVar (ts 1)]
    exact hcfg.1 (strictOrder.Term.toVar (ts 0)) (strictOrder.Term.toVar (ts 1))
  | _, .imp φ₁ φ₂, u, v, xs, ys, hcfg => by
    have h₁ := realize_iff_of_sameSumDualCfg φ₁ (hcfg.mono (Kseq_mono (le_max_left _ _)))
    have h₂ := realize_iff_of_sameSumDualCfg φ₂ (hcfg.mono (Kseq_mono (le_max_right _ _)))
    let _ : Language.strictOrder.Structure (ℕ ⊕ₗ ℕᵒᵈ) := strictOrderStructure (ℕ ⊕ₗ ℕᵒᵈ)
    rw [BoundedFormula.realize_imp, BoundedFormula.realize_imp]
    exact imp_congr h₁ h₂
  | _, .all φ, u, v, xs, ys, hcfg => by
    let _ : Language.strictOrder.Structure (ℕ ⊕ₗ ℕᵒᵈ) := strictOrderStructure (ℕ ⊕ₗ ℕᵒᵈ)
    rw [BoundedFormula.realize_all, BoundedFormula.realize_all]
    constructor
    · intro h w
      obtain ⟨z, hz⟩ := exists_sameSumDualCfg_option hcfg.symm w
      have hsub : SameSumDualCfg (Kseq (qDepth φ)) (Sum.elim u (Fin.snoc xs z))
          (Sum.elim v (Fin.snoc ys w)) := by
        rw [sum_elim_snoc_eq, sum_elim_snoc_eq]; exact hz.symm.comp toOpt
      exact (realize_iff_of_sameSumDualCfg φ hsub).mp (h z)
    · intro h z
      obtain ⟨w, hw⟩ := exists_sameSumDualCfg_option hcfg z
      have hsub : SameSumDualCfg (Kseq (qDepth φ)) (Sum.elim u (Fin.snoc xs z))
          (Sum.elim v (Fin.snoc ys w)) := by
        rw [sum_elim_snoc_eq, sum_elim_snoc_eq]; exact hw.comp toOpt
      exact (realize_iff_of_sameSumDualCfg φ hsub).mpr (h w)

/-- `(ℕ ⊕ₗ ℕᵒᵈ, <)` is minimal in `Language.strictOrder`. -/
theorem isMinimal_natSumDualStrictOrder :
    @Language.IsMinimal Language.strictOrder (ℕ ⊕ₗ ℕᵒᵈ)
      (strictOrderStructure (ℕ ⊕ₗ ℕᵒᵈ)) := by
  classical
  refine ⟨Infinite.of_injective Sum.inlₗ (toLex.injective.comp Sum.inl_injective), fun D hD ↦ ?_⟩
  obtain ⟨A₀, -, hD₀⟩ :=
    (@Set.definable_iff_finitely_definable (ℕ ⊕ₗ ℕᵒᵈ) Set.univ Language.strictOrder
      (strictOrderStructure (ℕ ⊕ₗ ℕᵒᵈ)) (Fin 1) {x : Fin 1 → ℕ ⊕ₗ ℕᵒᵈ | x 0 ∈ D}).mp hD
  obtain ⟨φ, hφ⟩ :=
    (@Set.definable_iff_exists_formula_sum (ℕ ⊕ₗ ℕᵒᵈ) (A₀ : Set (ℕ ⊕ₗ ℕᵒᵈ)) Language.strictOrder
      (strictOrderStructure (ℕ ⊕ₗ ℕᵒᵈ)) (Fin 1) {x : Fin 1 → ℕ ⊕ₗ ℕᵒᵈ | x 0 ∈ D}).mp hD₀
  let K : ℕ := Kseq (qDepth φ)
  let M_L : ℕ := A₀.sup (fun x ↦ Sum.elim id (fun _ ↦ 0) (ofLex x)) + K + 1
  let M_R : ℕ := A₀.sup (fun x ↦ Sum.elim (fun _ ↦ 0) OrderDual.ofDual (ofLex x)) + K + 1
  let E : Set (ℕ ⊕ₗ ℕᵒᵈ) :=
    (Sum.inlₗ '' {a : ℕ | a ≤ M_L}) ∪ (Sum.inrₗ '' (OrderDual.toDual '' {b : ℕ | b ≤ M_R}))
  have hEfin : E.Finite :=
    ((Set.finite_le_nat M_L).image _).union (((Set.finite_le_nat M_R).image _).image _)
  have hnotE : ∀ x : ℕ ⊕ₗ ℕᵒᵈ, x ∉ E →
      (∀ p : ↥(A₀ : Set (ℕ ⊕ₗ ℕᵒᵈ)),
        ((∃ a₀ : ℕ, p.1 = Sum.inlₗ a₀ ∧ p.1 < x ∧
            (K : WithTop ℕ) ≤ gap p.1 x ∧ gap x p.1 = ⊤) ∨
         (∃ d₀ : ℕᵒᵈ, p.1 = Sum.inrₗ d₀ ∧ x < p.1 ∧
            (K : WithTop ℕ) ≤ gap x p.1 ∧ gap p.1 x = ⊤))) ∧
      (K : WithTop ℕ) ≤ distBot x ∧ (K : WithTop ℕ) ≤ distTop x := by
    intro x hxE
    have hxL : ∀ a : ℕ, x = Sum.inlₗ a → M_L < a := fun a ha ↦
      by_contra fun hle ↦ hxE (Or.inl ⟨a, not_lt.mp hle, ha.symm⟩)
    have hxR : ∀ d : ℕᵒᵈ, x = Sum.inrₗ d → M_R < OrderDual.ofDual d := fun d hd ↦
      by_contra fun hle ↦ hxE (Or.inr ⟨d, ⟨OrderDual.ofDual d, not_lt.mp hle, rfl⟩, hd.symm⟩)
    refine ⟨fun p ↦ ?_, ?_, ?_⟩
    · obtain ⟨a₀ | d₀, hp⟩ := toLex.surjective p.1
      · refine Or.inl ⟨a₀, hp.symm, ?_⟩
        have hle : a₀ ≤ A₀.sup (fun y ↦ Sum.elim id (fun _ ↦ 0) (ofLex y)) := by
          simpa [← hp] using Finset.le_sup (f := fun y ↦ Sum.elim id (fun _ ↦ 0) (ofLex y)) p.2
        obtain ⟨a | d, rfl⟩ := toLex.surjective x
        · have ha := hxL a rfl
          have hlt : p.1 < Sum.inlₗ a := by
            rw [← hp]; exact Sum.Lex.inl_lt_inl_iff.mpr (by omega)
          refine ⟨hlt, ?_, ?_⟩
          · rw [← hp, gap]; dsimp only [ofLex_toLex]
            rw [ite_eq_left (by omega), wcoe_le]; omega
          · rw [← hp, gap]; dsimp only [ofLex_toLex]; rw [ite_eq_right (by omega)]
        · exact ⟨by rw [← hp]; exact Sum.Lex.inl_lt_inr a₀ d,
            by simp [← hp, gap], by simp [← hp, gap]⟩
      · refine Or.inr ⟨d₀, hp.symm, ?_⟩
        have hle : OrderDual.ofDual d₀ ≤
            A₀.sup (fun y ↦ Sum.elim (fun _ ↦ 0) OrderDual.ofDual (ofLex y)) := by
          simpa [← hp] using Finset.le_sup
            (f := fun y ↦ Sum.elim (fun _ ↦ 0) OrderDual.ofDual (ofLex y)) p.2
        obtain ⟨a | d, rfl⟩ := toLex.surjective x
        · exact ⟨by rw [← hp]; exact Sum.Lex.inl_lt_inr a d₀,
            by simp [← hp, gap], by simp [← hp, gap]⟩
        · have hd := hxR d rfl
          have hord : OrderDual.ofDual d₀ < OrderDual.ofDual d := by omega
          have hlt : Sum.inrₗ d < p.1 := by
            rw [← hp]; exact Sum.Lex.inr_lt_inr_iff.mpr hord
          refine ⟨hlt, ?_, ?_⟩
          · rw [← hp, gap]; dsimp only [ofLex_toLex]
            rw [ite_eq_left (by omega), wcoe_le]; omega
          · rw [← hp, gap]; dsimp only [ofLex_toLex]; rw [ite_eq_right (by omega)]
    · obtain ⟨a | d, rfl⟩ := toLex.surjective x
      · have := hxL a rfl; simp only [distBot, ofLex_toLex, Sum.elim_inl, wcoe_le]; omega
      · simp [distBot]
    · obtain ⟨a | d, rfl⟩ := toLex.surjective x
      · simp [distTop]
      · have := hxR d rfl; simp only [distTop, ofLex_toLex, Sum.elim_inr, wcoe_le]; omega
  have hcfg : ∀ x y : ℕ ⊕ₗ ℕᵒᵈ, x ∉ E → y ∉ E →
      SameSumDualCfg K
        (Sum.elim (Sum.elim (Subtype.val : ↥(A₀ : Set (ℕ ⊕ₗ ℕᵒᵈ)) → ℕ ⊕ₗ ℕᵒᵈ) ![x])
          (@default (Fin 0 → ℕ ⊕ₗ ℕᵒᵈ) Unique.instInhabited))
        (Sum.elim (Sum.elim (Subtype.val : ↥(A₀ : Set (ℕ ⊕ₗ ℕᵒᵈ)) → ℕ ⊕ₗ ℕᵒᵈ) ![y])
          (@default (Fin 0 → ℕ ⊕ₗ ℕᵒᵈ) Unique.instInhabited)) := by
    intro x y hxE hyE
    obtain ⟨hpx, hdbx, hdtx⟩ := hnotE x hxE
    obtain ⟨hpy, hdby, hdty⟩ := hnotE y hyE
    have hlt_px : ∀ p : ↥(A₀ : Set (ℕ ⊕ₗ ℕᵒᵈ)), (p.1 < x ↔ p.1 < y) ∧ (x < p.1 ↔ y < p.1) :=
      fun p ↦ by
        rcases hpx p with ⟨_, _, hp1, _, _⟩ | ⟨_, _, hp1, _, _⟩ <;>
          rcases hpy p with ⟨_, _, hq1, _, _⟩ | ⟨_, _, hq1, _, _⟩
        · exact ⟨iff_of_true hp1 hq1, iff_of_false (lt_asymm hp1) (lt_asymm hq1)⟩
        · exact absurd (by simp_all) (fun h ↦ h)
        · exact absurd (by simp_all) (fun h ↦ h)
        · exact ⟨iff_of_false (lt_asymm hp1) (lt_asymm hq1), iff_of_true hp1 hq1⟩
    have hgap_px : ∀ p : ↥(A₀ : Set (ℕ ⊕ₗ ℕᵒᵈ)),
        min (K : WithTop ℕ) (gap p.1 x) = min (K : WithTop ℕ) (gap p.1 y) ∧
        min (K : WithTop ℕ) (gap x p.1) = min (K : WithTop ℕ) (gap y p.1) := fun p ↦ by
      rcases hpx p with ⟨a₀, hp, _, hp1, hp2⟩ | ⟨d₀, hp, _, hp1, hp2⟩ <;>
        rcases hpy p with ⟨a₁, hq, _, hq1, hq2⟩ | ⟨d₁, hq, _, hq1, hq2⟩
      · exact ⟨by rw [min_eq_left hp1, min_eq_left hq1], by rw [hp2, hq2]⟩
      · cases toLex.injective (hp.symm.trans hq)
      · cases toLex.injective (hp.symm.trans hq)
      · exact ⟨by rw [hp2, hq2], by rw [min_eq_left hp1, min_eq_left hq1]⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro ((p | i) | j) ((q | i') | j')
      · exact Iff.rfl
      · simpa only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_fin_one] using (hlt_px p).1
      · exact Fin.elim0 j'
      · simpa only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_fin_one] using (hlt_px q).2
      · simp
      · exact Fin.elim0 j'
      · exact Fin.elim0 j
      · exact Fin.elim0 j
      · exact Fin.elim0 j
    · rintro ((p | i) | j) ((q | i') | j')
      · exact Iff.rfl
      · simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_fin_one]
        rcases hpx p with ⟨_, _, hp1, _, _⟩ | ⟨_, _, hp1, _, _⟩ <;>
          rcases hpy p with ⟨_, _, hq1, _, _⟩ | ⟨_, _, hq1, _, _⟩
        · exact iff_of_false hp1.ne hq1.ne
        · exact absurd (by simp_all) (fun h ↦ h)
        · exact absurd (by simp_all) (fun h ↦ h)
        · exact iff_of_false hp1.ne' hq1.ne'
      · exact Fin.elim0 j'
      · simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_fin_one]
        rcases hpx q with ⟨_, _, hp1, _, _⟩ | ⟨_, _, hp1, _, _⟩ <;>
          rcases hpy q with ⟨_, _, hq1, _, _⟩ | ⟨_, _, hq1, _, _⟩
        · exact iff_of_false hp1.ne' hq1.ne'
        · exact absurd (by simp_all) (fun h ↦ h)
        · exact absurd (by simp_all) (fun h ↦ h)
        · exact iff_of_false hp1.ne hq1.ne
      · simp
      · exact Fin.elim0 j'
      · exact Fin.elim0 j
      · exact Fin.elim0 j
      · exact Fin.elim0 j
    · rintro ((p | i) | j)
      · rfl
      · simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_fin_one]
        rw [min_eq_left hdbx, min_eq_left hdby]
      · exact Fin.elim0 j
    · rintro ((p | i) | j)
      · rfl
      · simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_fin_one]
        rw [min_eq_left hdtx, min_eq_left hdty]
      · exact Fin.elim0 j
    · rintro ((p | i) | j) ((q | i') | j')
      · rfl
      · simpa only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_fin_one] using (hgap_px p).1
      · exact Fin.elim0 j'
      · simpa only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_fin_one] using (hgap_px q).2
      · simp [gap_self]
      · exact Fin.elim0 j'
      · exact Fin.elim0 j
      · exact Fin.elim0 j
      · exact Fin.elim0 j
  have hagree : ∀ x y : ℕ ⊕ₗ ℕᵒᵈ, x ∉ E → y ∉ E → (x ∈ D ↔ y ∈ D) := fun x y hx hy ↦ by
    let _ : Language.strictOrder.Structure (ℕ ⊕ₗ ℕᵒᵈ) := strictOrderStructure (ℕ ⊕ₗ ℕᵒᵈ)
    have hmem : ∀ z : ℕ ⊕ₗ ℕᵒᵈ, z ∈ D ↔ BoundedFormula.Realize φ
        (Sum.elim Subtype.val ![z]) (@default (Fin 0 → ℕ ⊕ₗ ℕᵒᵈ) Unique.instInhabited) :=
      fun z ↦ by
        have hv := (congr_arg (![z] ∈ ·) hφ).to_iff
        simpa only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Formula.Realize] using hv
    rw [hmem x, hmem y]
    exact realize_iff_of_sameSumDualCfg φ (hcfg x y hx hy)
  by_cases hhitD : ∃ x₀ : ℕ ⊕ₗ ℕᵒᵈ, x₀ ∉ E ∧ x₀ ∈ D
  · obtain ⟨x₀, hx₀, hx₀D⟩ := hhitD
    exact Or.inr (hEfin.subset fun y hyD ↦
      Classical.byContradiction fun hyE ↦ hyD ((hagree y x₀ hyE hx₀).mpr hx₀D))
  · push Not at hhitD
    exact Or.inl (hEfin.subset fun x hxD ↦ Classical.byContradiction fun hxE ↦ hhitD x hxE hxD)

end NatSumDualMinimality

end Papers.arxiv_2609_36313
