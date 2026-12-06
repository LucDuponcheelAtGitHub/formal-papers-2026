module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ervin Győri, Hilal Hama Karim, "Induced
   planar Turán numbers", arXiv:2604.25829, https://arxiv.org/abs/2604.25829. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25829.Defs
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.Combinatorics.ExtremalGraphTheory.CliqueJoin

import PaperLib.Topology.JordanCurve.PlanarGraph.Models
import Mathlib.Topology.MetricSpace.Basic

/-!
# Planar Triangulation Family $K_2 + P_{n-2}$ and Disjoint Triangles $2K_3$

Formalizes the chordal, $2K_3^{\mathrm{ind}}$-free planar triangulation family $K_2 + P_{n-2}$
from Section 1 (`main.tex:231-233`) of `arXiv:2604.25829`, together with the two-triangle graph
$2K_3$:
* `joinK2Path m` ($K_2 + P_m$, `n = m + 2`): straight-line planar triangulation on `m + 2` vertices
  that is chordal (avoids all induced cycles $C_k$, $k \ge 4$) and avoids induced $2K_3$.
* `twoTrianglesGraph`: the disjoint union $2K_3 = K_3 \sqcup K_3$.

## Main declarations

* `joinK2Path`, `joinK2Path_ncard_edgeSet`, `isTopologicallyPlanar_joinK2Path`,
  `isChordal_joinK2Path`.
* `twoTrianglesGraph`, `twoTrianglesGraph_free_joinK2Path`.

## Source correspondence

Corresponds to `main.tex` (arXiv:2604.25829, Section 1):
* Lines 231–233: `joinK2Path`, `twoTrianglesGraph`, `isTopologicallyPlanar_joinK2Path`,
  `isChordal_joinK2Path`, `twoTrianglesGraph_free_joinK2Path`.

## Formalization notes

* `main.tex:231` mentions in prose using $K_2 + P_{n-2}$ for $K_4$-freeness, though $K_2 + P_{n-2}$
  contains $K_4$ for `n ≥ 4`. The $K_4$-free triangulation $\overline{K}_2 + C_{n-2}$ (`n ≥ 6`)
  is formalized in `BarK2Cycle.lean`.
-/

public section

open Complex Equiv SimpleGraph TauCeti

namespace Papers.arxiv_2604_25829

section Helpers

private lemma ncard_edgeSet_join_fin {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.join H).edgeSet.ncard =
      G.edgeSet.ncard + H.edgeSet.ncard + Fintype.card V * Fintype.card W := by
  classical
  rw [← (G.join H).coe_edgeFinset, Set.ncard_coe_finset,
    ← G.coe_edgeFinset, Set.ncard_coe_finset,
    ← H.coe_edgeFinset, Set.ncard_coe_finset]
  exact card_edgeFinset_join

private lemma card_edgeFinset_pathGraph (m : ℕ) :
    (pathGraph m).edgeFinset.card = m - 1 := by
  classical
  cases m with
  | zero => decide
  | succ k =>
    refine (Finset.card_bij (fun (i : Fin k) _ ↦ s(Fin.castSucc i, Fin.succ i)) ?_ ?_ ?_).symm.trans
      (by rw [Finset.card_univ, Fintype.card_fin]; omega)
    · intro i _
      rw [mem_edgeFinset, mem_edgeSet, pathGraph_adj]
      simp
    · intro i₁ _ i₂ _ h
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Fin.castSucc_injective k h1
      · have hval1 := congrArg Fin.val h1
        have hval2 := congrArg Fin.val h2
        simp only [Fin.val_castSucc, Fin.val_succ] at hval1 hval2
        omega
    · intro e he
      induction e using Sym2.ind with | _ u v =>
      rw [mem_edgeFinset, mem_edgeSet, pathGraph_adj] at he
      rcases he with huv | hvu
      · refine ⟨⟨u.val, by omega⟩, Finset.mem_univ _, ?_⟩
        apply Sym2.eq_iff.mpr; left
        exact ⟨rfl, Fin.ext huv⟩
      · refine ⟨⟨v.val, by omega⟩, Finset.mem_univ _, ?_⟩
        apply Sym2.eq_iff.mpr; right
        exact ⟨rfl, Fin.ext hvu⟩

private lemma ncard_edgeSet_pathGraph (m : ℕ) :
    (pathGraph m).edgeSet.ncard = m - 1 := by
  classical
  rw [← (pathGraph m).coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_pathGraph]

private lemma ncard_edgeSet_completeGraph_fin (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)).edgeSet.ncard = n.choose 2 := by
  classical
  rw [← (⊤ : SimpleGraph (Fin n)).coe_edgeFinset, Set.ncard_coe_finset,
    card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

end Helpers

/-! ### 1. Planar Triangulation $K_2 + P_{n-2}$ -/

section JoinK2Path

/-- The planar triangulation $K_2 + P_m$ (`m = n - 2`), whose left summand `Fin 2` is $K_2$
and right summand `Fin m` is $P_m$. -/
@[expose] def joinK2Path (m : ℕ) : SimpleGraph (Fin 2 ⊕ Fin m) :=
  (⊤ : SimpleGraph (Fin 2)).join (pathGraph m)

theorem joinK2Path_def (m : ℕ) :
    joinK2Path m = (⊤ : SimpleGraph (Fin 2)).join (pathGraph m) := rfl

instance instDecidableRelJoinK2PathAdj (m : ℕ) : DecidableRel (joinK2Path m).Adj :=
  instDecidableRelJoinAdj (⊤ : SimpleGraph (Fin 2)) (pathGraph m)

@[simp]
theorem joinK2Path_adj_inl {m : ℕ} {u v : Fin 2} :
    (joinK2Path m).Adj (.inl u) (.inl v) ↔ u ≠ v := by
  simp [joinK2Path_def]

@[simp]
theorem joinK2Path_adj_inr {m : ℕ} {u v : Fin m} :
    (joinK2Path m).Adj (.inr u) (.inr v) ↔ (pathGraph m).Adj u v := by
  simp [joinK2Path_def]

@[simp]
theorem joinK2Path_adj_inl_inr {m : ℕ} (u : Fin 2) (v : Fin m) :
    (joinK2Path m).Adj (.inl u) (.inr v) := trivial

@[simp]
theorem joinK2Path_adj_inr_inl {m : ℕ} (v : Fin m) (u : Fin 2) :
    (joinK2Path m).Adj (.inr v) (.inl u) := trivial

theorem joinK2Path_ncard_edgeSet {m : ℕ} (hm : 1 ≤ m) :
    (joinK2Path m).edgeSet.ncard = 3 * (m + 2) - 6 := by
  rw [joinK2Path_def, ncard_edgeSet_join_fin, ncard_edgeSet_completeGraph_fin 2,
    ncard_edgeSet_pathGraph, Fintype.card_fin, Fintype.card_fin]
  norm_num [Nat.choose]
  omega

private def joinK2PathVertex (m : ℕ) : Fin 2 ⊕ Fin m → ℂ
  | .inl 0 => -Complex.I
  | .inl 1 => Complex.I
  | .inr k => ⟨(k.val : ℝ) + 1, 0⟩

private lemma joinK2PathVertex_re_im (m : ℕ) (x : Fin 2 ⊕ Fin m) :
    (joinK2PathVertex m x).re = (match x with | .inl _ => 0 | .inr k => (k.val : ℝ) + 1) ∧
      (joinK2PathVertex m x).im = (match x with | .inl 0 => -1 | .inl 1 => 1 | .inr _ => 0) := by
  rcases x with a | k
  · fin_cases a <;> simp [joinK2PathVertex]
  · simp [joinK2PathVertex]

private lemma joinK2PathVertex_injective (m : ℕ) : Function.Injective (joinK2PathVertex m) := by
  rintro (a | i) (b | j) h
  · fin_cases a <;> fin_cases b <;> simp_all [joinK2PathVertex, Complex.ext_iff] <;> linarith
  · exfalso
    fin_cases a <;> simp [joinK2PathVertex, Complex.ext_iff] at h
  · exfalso
    fin_cases b <;> simp [joinK2PathVertex, Complex.ext_iff] at h
  · have hre := congrArg Complex.re h
    simp only [joinK2PathVertex] at hre
    exact congrArg Sum.inr (Fin.ext (by exact_mod_cast (by linarith : (i.val : ℝ) = j.val)))

private lemma segment_mem_re_im {a b : ℂ} (t : unitInterval) :
    (_root_.Path.segment a b t).re = (1 - (t : ℝ)) * a.re + (t : ℝ) * b.re ∧
      (_root_.Path.segment a b t).im = (1 - (t : ℝ)) * a.im + (t : ℝ) * b.im := by
  set r : ℝ := (t : ℝ)
  rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, sub_zero, zero_mul, add_zero]
  constructor <;> ring

private lemma joinK2Path_segment_classify {m : ℕ} {u v : Fin 2 ⊕ Fin m}
    (huv : (joinK2Path m).Adj u v) {t : unitInterval} (ht : t ∈ Set.Ioo (0 : unitInterval) 1) :
    let z := _root_.Path.segment (joinK2PathVertex m u) (joinK2PathVertex m v) t
    (s(u, v) = s(.inl 0, .inl 1) ∧ z.re = 0 ∧ -1 < z.im ∧ z.im < 1) ∨
    (∃ k : Fin m, s(u, v) = s(.inl 0, .inr k) ∧ 0 < z.re ∧ -1 < z.im ∧ z.im < 0 ∧
      z.re = (k.val + 1 : ℝ) * (z.im + 1)) ∨
    (∃ k : Fin m, s(u, v) = s(.inl 1, .inr k) ∧ 0 < z.re ∧ 0 < z.im ∧ z.im < 1 ∧
      z.re = (k.val + 1 : ℝ) * (1 - z.im)) ∨
    (∃ k : ℕ, ∃ hk : k + 1 < m,
      s(u, v) = s(.inr ⟨k, Nat.lt_of_succ_lt hk⟩, .inr ⟨k + 1, hk⟩) ∧
      z.im = 0 ∧ (k : ℝ) + 1 < z.re ∧ z.re < (k : ℝ) + 2) := by
  intro z
  have hre : z.re = (1 - (t : ℝ)) * (joinK2PathVertex m u).re +
      (t : ℝ) * (joinK2PathVertex m v).re := (segment_mem_re_im t).1
  have him : z.im = (1 - (t : ℝ)) * (joinK2PathVertex m u).im +
      (t : ℝ) * (joinK2PathVertex m v).im := (segment_mem_re_im t).2
  have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
  have ht1 : (t : ℝ) < 1 := ht.2
  rcases u with a | i <;> rcases v with b | j
  · fin_cases a <;> fin_cases b <;> simp only [joinK2Path_adj_inl, ne_eq] at huv
    · exact (huv trivial).elim
    · left; refine ⟨rfl, ?_, ?_, ?_⟩ <;>
        dsimp only [joinK2PathVertex] at hre him <;> norm_num at hre him <;> linarith
    · left; refine ⟨Sym2.eq_swap, ?_, ?_, ?_⟩ <;>
        dsimp only [joinK2PathVertex] at hre him <;> norm_num at hre him <;> linarith
    · exact (huv trivial).elim
  · fin_cases a
    · right; left; refine ⟨j, rfl, ?_, ?_, ?_, ?_⟩ <;>
        dsimp only [joinK2PathVertex] at hre him <;> norm_num at hre him
      · have hj0 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
        nlinarith
      · linarith
      · linarith
      · rw [hre, him]; ring
    · right; right; left; refine ⟨j, rfl, ?_, ?_, ?_, ?_⟩ <;>
        dsimp only [joinK2PathVertex] at hre him <;> norm_num at hre him
      · have hj0 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
        nlinarith
      · linarith
      · linarith
      · rw [hre, him]; ring
  · fin_cases b
    · right; left; refine ⟨i, Sym2.eq_swap, ?_, ?_, ?_, ?_⟩ <;>
        dsimp only [joinK2PathVertex] at hre him <;> norm_num at hre him
      · have hi0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
        nlinarith
      · linarith
      · linarith
      · rw [hre, him]; ring
    · right; right; left; refine ⟨i, Sym2.eq_swap, ?_, ?_, ?_, ?_⟩ <;>
        dsimp only [joinK2PathVertex] at hre him <;> norm_num at hre him
      · have hi0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
        nlinarith
      · linarith
      · linarith
      · rw [hre, him]; ring
  · simp only [joinK2Path_adj_inr, pathGraph_adj] at huv
    simp only [joinK2PathVertex] at hre him
    right; right; right
    rcases huv with hij | hji
    · refine ⟨i.val, by omega, ?_, ?_, ?_, ?_⟩
      · have heq : (⟨i.val, Nat.lt_of_succ_lt (by omega : i.val + 1 < m)⟩ : Fin m) = i :=
          Fin.ext rfl
        have heq' : (⟨i.val + 1, by omega⟩ : Fin m) = j := Fin.ext hij
        rw [heq, heq']
      · linarith
      · have hj' : (j.val : ℝ) = i.val + 1 := by exact_mod_cast hij.symm
        nlinarith
      · have hj' : (j.val : ℝ) = i.val + 1 := by exact_mod_cast hij.symm
        nlinarith
    · refine ⟨j.val, by omega, ?_, ?_, ?_, ?_⟩
      · have heq : (⟨j.val, Nat.lt_of_succ_lt (by omega : j.val + 1 < m)⟩ : Fin m) = j :=
          Fin.ext rfl
        have heq' : (⟨j.val + 1, by omega⟩ : Fin m) = i := Fin.ext hji
        rw [heq, heq', Sym2.eq_swap]
      · linarith
      · have hi' : (i.val : ℝ) = j.val + 1 := by exact_mod_cast hji.symm
        nlinarith
      · have hi' : (i.val : ℝ) = j.val + 1 := by exact_mod_cast hji.symm
        nlinarith

theorem isTopologicallyPlanar_joinK2Path (m : ℕ) :
    (joinK2Path m).IsTopologicallyPlanar := by
  let ν := joinK2PathVertex m
  have hν : Function.Injective ν := joinK2PathVertex_injective m
  refine IsPlanarDrawing.of_unsymmetrized hν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v))
    (fun _ _ h ↦ _root_.Path.segment_injective_of_ne (hν.ne h.ne)) ?_ ?_
  · intro u v huv w ⟨t, ht, htw⟩
    dsimp only [ν] at htw
    have hrew := (congrArg Complex.re htw).trans (joinK2PathVertex_re_im m w).1
    have himw := (congrArg Complex.im htw).trans (joinK2PathVertex_re_im m w).2
    rcases joinK2Path_segment_classify huv ht with
      ⟨_, hre, him1, him2⟩ | ⟨k, _, hre, him1, him2, _⟩ |
      ⟨k, _, hre, him1, him2, _⟩ | ⟨k, _, _, him, hre1, hre2⟩
    · rcases w with c | j
      · fin_cases c <;> dsimp only at himw <;> linarith
      · dsimp only at hrew
        have hj0 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
        linarith
    · rcases w with c | j
      · fin_cases c <;> dsimp only at himw <;> linarith
      · dsimp only at himw; linarith
    · rcases w with c | j
      · fin_cases c <;> dsimp only at himw <;> linarith
      · dsimp only at himw; linarith
    · rcases w with c | j
      · fin_cases c <;> dsimp only at himw <;> linarith
      · dsimp only at hrew
        have hlt : k < j.val := by exact_mod_cast (by linarith : (k : ℝ) < j.val)
        have hgt : j.val < k + 1 := by exact_mod_cast (by linarith : (j.val : ℝ) < k + 1)
        omega
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hne
    refine Set.disjoint_left.mpr fun z ⟨t₁, ht₁, hz₁⟩ ⟨t₂, ht₂, hz₂⟩ ↦ ?_
    have h1 := joinK2Path_segment_classify h₁ ht₁
    have h2 := joinK2Path_segment_classify h₂ ht₂
    dsimp only at h1 h2
    rw [hz₁] at h1
    rw [hz₂] at h2
    rcases h1 with ⟨hs₁, hre₁, _, _⟩ | ⟨k₁, hs₁, hre₁, _, him₁, heq₁⟩ |
      ⟨k₁, hs₁, hre₁, him₁, _, heq₁⟩ | ⟨k₁, _, hs₁, him₁, hre₁a, hre₁b⟩ <;>
    rcases h2 with ⟨hs₂, hre₂, _, _⟩ | ⟨k₂, hs₂, hre₂, _, him₂, heq₂⟩ |
      ⟨k₂, hs₂, hre₂, him₂, _, heq₂⟩ | ⟨k₂, _, hs₂, him₂, hre₂a, hre₂b⟩
    · exact hne (hs₁.trans hs₂.symm)
    · linarith
    · linarith
    · linarith
    · linarith
    · have hpos : 0 < z.im + 1 := by linarith
      have hk : (k₁.val : ℝ) = k₂.val := by
        have := mul_right_cancel₀ hpos.ne' (heq₁.symm.trans heq₂)
        linarith
      exact hne (hs₁.trans ((Fin.ext (by exact_mod_cast hk)) ▸ hs₂.symm))
    · linarith
    · linarith
    · linarith
    · linarith
    · have hpos : 0 < 1 - z.im := by linarith
      have hk : (k₁.val : ℝ) = k₂.val := by
        have := mul_right_cancel₀ hpos.ne' (heq₁.symm.trans heq₂)
        linarith
      exact hne (hs₁.trans ((Fin.ext (by exact_mod_cast hk)) ▸ hs₂.symm))
    · linarith
    · linarith
    · linarith
    · linarith
    · have hk : k₁ = k₂ := by
        by_contra hne_k
        rcases lt_or_gt_of_ne hne_k with hlt | hgt
        · have : (k₁ : ℝ) + 1 ≤ k₂ := by exact_mod_cast hlt
          linarith
        · have : (k₂ : ℝ) + 1 ≤ k₁ := by exact_mod_cast hgt
          linarith
      subst hk
      exact hne (hs₁.trans hs₂.symm)

theorem isChordal_joinK2Path (m : ℕ) : (joinK2Path m).IsChordal := by
  rw [isChordal_iff_forall_isEmpty_cycleGraph_embedding]
  intro k hk
  refine ⟨fun f ↦ ?_⟩
  have hnot : ∀ i : Fin k, ∃ j : Fin m, f i = .inr j := by
    intro i
    cases hi : f i with
    | inl a =>
      exfalso
      have : NeZero k := ⟨by omega⟩
      have h2val : (2 : Fin k).val = 2 := by
        change 2 % k = 2; exact Nat.mod_eq_of_lt (by omega)
      have hne0 : (2 : Fin k) ≠ 0 := fun h ↦ by
        have hv := congrArg Fin.val h
        rw [h2val, Fin.val_zero] at hv
        omega
      have hneg2 : (-(2 : Fin k)).val = k - 2 := by
        rw [Fin.val_neg]
        split_ifs with h
        · exact (hne0 h).elim
        · rw [h2val]
      have h0 : ¬ (cycleGraph k).Adj i (i + 2) := by
        rw [cycleGraph_adj']
        intro h
        have hsub1 : i - (i + 2) = -(2 : Fin k) :=
          (sub_add_eq_sub_sub i i 2).trans (by rw [sub_self, zero_sub])
        have hsub2 : (i + 2) - i = (2 : Fin k) := add_sub_cancel_left i 2
        rw [hsub1, hsub2, hneg2, h2val] at h
        omega
      have hne02 : i ≠ i + 2 := fun heq ↦ by
        have h1 : (2 : Fin k) = 0 := by
          calc (2 : Fin k) = (i + 2) - i := (add_sub_cancel_left i 2).symm
            _ = i - i := by rw [← heq]
            _ = 0 := sub_self i
        have hv := congrArg Fin.val h1
        rw [h2val, Fin.val_zero] at hv
        omega
      cases hx : f (i + 2) with
      | inl b =>
        have hab : a ≠ b := fun h ↦ hne02 (f.injective (hi.trans (hx.trans (h ▸ rfl)).symm))
        exact h0 (f.map_rel_iff.mp (by rw [hi, hx]; exact joinK2Path_adj_inl.mpr hab))
      | inr j =>
        exact h0 (f.map_rel_iff.mp (by rw [hi, hx]; exact joinK2Path_adj_inl_inr a j))
    | inr j => exact ⟨j, rfl⟩
  let g : cycleGraph k ↪g pathGraph m :=
    { toFun := fun i ↦ (hnot i).choose
      inj' := fun i₁ i₂ (heq : (hnot i₁).choose = (hnot i₂).choose) ↦ f.injective (by
        rw [(hnot i₁).choose_spec, (hnot i₂).choose_spec, heq])
      map_rel_iff' := fun {i₁ i₂} ↦ by
        change (pathGraph m).Adj (hnot i₁).choose (hnot i₂).choose ↔ (cycleGraph k).Adj i₁ i₂
        rw [← joinK2Path_adj_inr, ← (hnot i₁).choose_spec, ← (hnot i₂).choose_spec,
          f.map_rel_iff] }
  exact ((isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp
    (isAcyclic_pathGraph m).isChordal) k hk).false g

/-- The disjoint union $2K_3$ of two triangles. -/
@[expose] def twoTrianglesGraph : SimpleGraph (Fin 3 ⊕ Fin 3) :=
  (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 3))

theorem twoTrianglesGraph_def :
    twoTrianglesGraph = (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 3)) := rfl

instance instDecidableRelTwoTrianglesGraphAdj : DecidableRel twoTrianglesGraph.Adj := fun u v ↦
  match u, v with
  | .inl a, .inl b => inferInstanceAs (Decidable (a ≠ b))
  | .inl _, .inr _ => Decidable.isFalse (by simp [twoTrianglesGraph])
  | .inr _, .inl _ => Decidable.isFalse (by simp [twoTrianglesGraph])
  | .inr a, .inr b => inferInstanceAs (Decidable (a ≠ b))

private lemma cliqueFree_three_pathGraph (m : ℕ) : (pathGraph m).CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs.2
  have h1 := pathGraph_adj.mp (hs.1 (by simp) (by simp) hab)
  have h2 := pathGraph_adj.mp (hs.1 (by simp) (by simp) hac)
  have h3 := pathGraph_adj.mp (hs.1 (by simp) (by simp) hbc)
  omega

theorem twoTrianglesGraph_free_joinK2Path (m : ℕ) :
    (joinK2Path m).IsInducedSubgraphFree twoTrianglesGraph := by
  intro ⟨f⟩
  have hex_left : ∃ i : Fin 3, ∃ a : Fin 2, f (.inl i) = .inl a := by
    by_contra hall
    push Not at hall
    have hex : ∀ i : Fin 3, ∃ x : Fin m, f (.inl i) = .inr x := fun i ↦ by
      cases hx : f (.inl i) with
      | inl a => exact (hall i a hx).elim
      | inr x => exact ⟨x, rfl⟩
    let s : Finset (Fin m) := Finset.univ.image (fun i : Fin 3 ↦ (hex i).choose)
    refine cliqueFree_three_pathGraph m s ⟨fun x hx y hy hxy ↦ ?_, ?_⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
      have hij : i ≠ j := fun h ↦ hxy (h ▸ rfl)
      have hadj := f.map_rel_iff.mpr (show twoTrianglesGraph.Adj (.inl i) (.inl j) from by
        simp [twoTrianglesGraph_def, hij])
      rw [(hex i).choose_spec, (hex j).choose_spec, joinK2Path_adj_inr] at hadj
      exact hadj
    · rw [Finset.card_image_of_injective _ (fun i j heq ↦ by
        apply Sum.inl_injective
        apply f.injective
        rw [(hex i).choose_spec, (hex j).choose_spec, heq]),
        Finset.card_univ, Fintype.card_fin]
  have hex_right : ∃ j : Fin 3, ∃ b : Fin 2, f (.inr j) = .inl b := by
    by_contra hall
    push Not at hall
    have hex : ∀ j : Fin 3, ∃ x : Fin m, f (.inr j) = .inr x := fun j ↦ by
      cases hx : f (.inr j) with
      | inl b => exact (hall j b hx).elim
      | inr x => exact ⟨x, rfl⟩
    let s : Finset (Fin m) := Finset.univ.image (fun j : Fin 3 ↦ (hex j).choose)
    refine cliqueFree_three_pathGraph m s ⟨fun x hx y hy hxy ↦ ?_, ?_⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
      have hij : i ≠ j := fun h ↦ hxy (h ▸ rfl)
      have hadj := f.map_rel_iff.mpr (show twoTrianglesGraph.Adj (.inr i) (.inr j) from by
        simp [twoTrianglesGraph_def, hij])
      rw [(hex i).choose_spec, (hex j).choose_spec, joinK2Path_adj_inr] at hadj
      exact hadj
    · rw [Finset.card_image_of_injective _ (fun i j heq ↦ by
        apply Sum.inr_injective
        apply f.injective
        rw [(hex i).choose_spec, (hex j).choose_spec, heq]),
        Finset.card_univ, Fintype.card_fin]
  rcases hex_left with ⟨i, a, ha⟩
  rcases hex_right with ⟨j, b, hb⟩
  have hab : a ≠ b := fun h ↦
    Sum.inl_ne_inr (f.injective (ha.trans (hb.trans (h ▸ rfl)).symm))
  have hadj : (joinK2Path m).Adj (f (.inl i)) (f (.inr j)) := by
    rw [ha, hb]; exact joinK2Path_adj_inl.mpr hab
  have hnot := f.map_rel_iff.mp hadj
  simp [twoTrianglesGraph_def] at hnot

end JoinK2Path

end Papers.arxiv_2604_25829
