module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason P. Smith, Celia Hacker, Jānis
   Lazovskis, Florian Unger, Keith M. Smith, Daniela Egas Santander, "Higher-order rich clubs
   and configuration models on general directed hypergraphs", arXiv:2609.01624 (v2),
   https://arxiv.org/abs/2609.01624v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Dedup
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2609_01624.GeneralConfigurationModel
public import Papers.arxiv_2609_01624.GeneralHypergraph
public import Papers.arxiv_2609_01624.SimplicialBridge
public import Papers.arxiv_2609_01624.TOHypergraph

import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases

/-!
# General Configuration Model: Worked Example and Model Specializations

Formalizes the worked twenty-vertex breadth-three general configuration model example (`figGenOrigH`
to `figGenShufH`, verifying all positional part pools, part-size vectors, zero degenerate rows,
degree preservation, and explicit realization in `GenCMShuffleSpace`) together with the model
specializations to totally ordered hypergraphs, undirected hypergraphs (`Chodrow` / `Nakajima–Shudo`
breadth-one pool shuffling), and head-tails hypergraphs (`double hyperarc shuffle` at breadth two).

## Main declarations

- `Papers.arxiv_2609_01624.figGenOrigH`, `figGenShufH`, `figGenWorkedExample_properties`,
  `exists_figGenCM_sample`.
- `Papers.arxiv_2609_01624.toHypergraph_genPartPool_and_sizes`,
  `undirected_genPartPool_and_sizes`, `ht_genPartPool_and_doubleShuffle`.

## Source correspondence

- `arXiv:2609.01624v2`, Section 5.1 (`generalized_richclub.tex:109-136`,
  `figures/general_configuration_model.pdf`).
-/

public section
namespace Papers.arxiv_2609_01624

section WorkedExampleAndSpecializations

private lemma getElem_of_eq_list {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) {j : ℕ}
    (hj₁ : j < l₁.length) (hj₂ : j < l₂.length) : l₁[j]'hj₁ = l₂[j]'hj₂ := by subst h; rfl

private lemma coe_flatten_eq_sum_map {V : Type*} (ls : List (List V)) :
    ((ls.flatten : List V) : Multiset V) = (ls.map fun l : List V ↦ (l : Multiset V)).sum := by
  induction ls with | nil => simp | cons _ _ ih => simp [← ih, ← Multiset.coe_add]

private lemma exists_perm_of_list_perm {V : Type*} {xs ys : List V} (hp : xs.Perm ys) :
    ∃ π : Equiv.Perm (Fin xs.length), permuteListOfLength xs rfl π = ys := by
  induction hp with
  | nil => exact ⟨Equiv.refl _, by rw [permuteListOfLength_def, List.ofFn_zero]⟩
  | @cons x l₁ _ _ ih =>
    rcases ih with ⟨π, hπ⟩
    rw [permuteListOfLength_def] at hπ
    refine ⟨⟨Fin.cases 0 (fun j ↦ (π j).succ), Fin.cases 0 (fun j ↦ (π.symm j).succ),
      Fin.cases rfl (fun _ ↦ by simp), Fin.cases rfl (fun _ ↦ by simp)⟩, ?_⟩
    rw [permuteListOfLength_def, List.ofFn_succ]; exact congrArg (x :: ·) hπ
  | @swap x y l =>
    let s : Equiv.Perm (Fin (y :: x :: l).length) := Equiv.swap ⟨0, by simp⟩ ⟨1, by simp⟩
    refine ⟨s, ?_⟩; rw [permuteListOfLength_def, List.ofFn_succ, List.ofFn_succ]
    have htail : (List.ofFn fun j : Fin l.length ↦
        (y :: x :: l)[(s j.succ.succ).1]'(s j.succ.succ).2) = l :=
      List.ext_getElem (by simp) fun j _ _ ↦ by
        have hf : s ⟨j + 2, by simp; omega⟩ = ⟨j + 2, by simp; omega⟩ :=
          Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        simp [hf]
    rw [htail]; simp [s]
  | @trans l₁ l₂ _ h₁₂ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨π₁, hπ₁⟩; rcases ih₂ with ⟨π₂, hπ₂⟩
    have hlen : l₁.length = l₂.length := h₁₂.length_eq
    let π := ((finCongr hlen).trans π₂).trans ((finCongr hlen.symm).trans π₁)
    refine ⟨π, (?_ : permuteListOfLength l₁ rfl π = permuteListOfLength l₂ rfl π₂).trans hπ₂⟩
    refine List.ext_getElem (by simp [hlen]) fun j _ hj₂ ↦ ?_
    have hj_l₂ : j < l₂.length := by simpa using hj₂
    have hc := getElem_of_eq_list hπ₁.symm (by have := (π₂ ⟨j, hj_l₂⟩).2; omega)
      (by rw [length_permuteListOfLength]; have := (π₂ ⟨j, hj_l₂⟩).2; omega)
    simp only [permuteListOfLength_def, List.getElem_ofFn, π, Equiv.trans_apply,
      finCongr_apply] at hc ⊢; exact hc.symm

private lemma three_rows_valid (a b c : List (Finset (Fin 20)))
    (h1 : 1 ≤ a.length ∧ 1 ≤ b.length ∧ 1 ≤ c.length)
    (hne : (∀ p ∈ a, p.Nonempty) ∧ (∀ p ∈ b, p.Nonempty) ∧ (∀ p ∈ c, p.Nonempty))
    (h2 : 2 ≤ edgeSize a ∧ 2 ≤ edgeSize b ∧ 2 ≤ edgeSize c) :
    (∀ e ∈ (([a, b, c] : List (List (Finset (Fin 20)))) : Multiset (List (Finset (Fin 20)))),
      1 ≤ e.length) ∧
      (∀ e ∈ (([a, b, c] : List (List (Finset (Fin 20)))) : Multiset (List (Finset (Fin 20)))),
        ∀ p ∈ e, p.Nonempty) ∧
      (∀ e ∈ (([a, b, c] : List (List (Finset (Fin 20)))) : Multiset (List (Finset (Fin 20)))),
        2 ≤ edgeSize e) := by
  have hm : ∀ {e : List (Finset (Fin 20))},
      e ∈ (([a, b, c] : List (List (Finset (Fin 20)))) : Multiset (List (Finset (Fin 20)))) →
      e = a ∨ e = b ∨ e = c := fun he ↦ by simpa [Multiset.mem_coe] using he
  exact ⟨fun _ he ↦ by rcases hm he with rfl | rfl | rfl; exacts [h1.1, h1.2.1, h1.2.2],
    fun _ he ↦ by rcases hm he with rfl | rfl | rfl; exacts [hne.1, hne.2.1, hne.2.2],
    fun _ he ↦ by rcases hm he with rfl | rfl | rfl; exacts [h2.1, h2.2.1, h2.2.2]⟩

/-- First original breadth-three hyperedge on `Fin 20` (`0`-indexed), part sizes `[3, 2, 3]`. -/
def figGenEdge0 : List (Finset (Fin 20)) := [{0, 1, 2}, {3, 4}, {5, 6, 7}]
/-- Second original breadth-three hyperedge on `Fin 20`, with part sizes `[2, 1, 3]`. -/
def figGenEdge1 : List (Finset (Fin 20)) := [{8, 9}, {10}, {11, 12, 13}]
/-- Third original breadth-three hyperedge on `Fin 20`, with part sizes `[1, 3, 2]`. -/
def figGenEdge2 : List (Finset (Fin 20)) := [{14}, {15, 16, 17}, {18, 19}]
/-- Ordered list of the three original breadth-three hyperedges on `Fin 20`. -/
def figGenOrigRows : List (List (Finset (Fin 20))) := [figGenEdge0, figGenEdge1, figGenEdge2]
/-- Every hyperedge in `figGenOrigRows` has breadth `3`. -/
lemma figGenOrigRows_reg : ∀ e ∈ figGenOrigRows, e.length = 3 := by
  simp [figGenOrigRows, figGenEdge0, figGenEdge1, figGenEdge2]

private lemma figGenOrig_valid :
    (∀ e ∈ (figGenOrigRows : Multiset (List (Finset (Fin 20)))), 1 ≤ e.length) ∧
      (∀ e ∈ (figGenOrigRows : Multiset (List (Finset (Fin 20)))), ∀ p ∈ e, p.Nonempty) ∧
      (∀ e ∈ (figGenOrigRows : Multiset (List (Finset (Fin 20)))), 2 ≤ edgeSize e) :=
  three_rows_valid figGenEdge0 figGenEdge1 figGenEdge2
    ⟨by simp [figGenEdge0], by simp [figGenEdge1], by simp [figGenEdge2]⟩
    ⟨by simp [figGenEdge0], by simp [figGenEdge1], by simp [figGenEdge2]⟩
    ⟨by simp [figGenEdge0, edgeSize_def], by simp [figGenEdge1, edgeSize_def],
      by simp [figGenEdge2, edgeSize_def]⟩

/-- Original breadth-three general directed hypergraph on `Fin 20`. -/
def figGenOrigH : GeneralDirectedHypergraph (Fin 20) where
  verts := Finset.univ
  edges := (figGenOrigRows : Multiset (List (Finset (Fin 20))))
  one_le_breadth := figGenOrig_valid.1
  parts_nonempty := figGenOrig_valid.2.1
  parts_subset_verts _ _ _ _ _ _ := Finset.mem_univ _
  two_le_size := figGenOrig_valid.2.2

/-- First shuffled breadth-three hyperedge on `Fin 20`, with part sizes `[3, 2, 3]`. -/
def figGenShufEdge0 : List (Finset (Fin 20)) := [{1, 2, 9}, {10, 16}, {5, 11, 19}]
/-- Second shuffled breadth-three hyperedge on `Fin 20`, with part sizes `[2, 1, 3]`. -/
def figGenShufEdge1 : List (Finset (Fin 20)) := [{0, 14}, {4}, {7, 12, 18}]
/-- Third shuffled breadth-three hyperedge on `Fin 20`, with part sizes `[1, 3, 2]`. -/
def figGenShufEdge2 : List (Finset (Fin 20)) := [{8}, {3, 15, 17}, {6, 13}]
/-- Ordered list of the three shuffled breadth-three hyperedges on `Fin 20`. -/
def figGenShufRows : List (List (Finset (Fin 20))) :=
  [figGenShufEdge0, figGenShufEdge1, figGenShufEdge2]

private lemma figGenShuf_valid :
    (∀ e ∈ (figGenShufRows : Multiset (List (Finset (Fin 20)))), 1 ≤ e.length) ∧
      (∀ e ∈ (figGenShufRows : Multiset (List (Finset (Fin 20)))), ∀ p ∈ e, p.Nonempty) ∧
      (∀ e ∈ (figGenShufRows : Multiset (List (Finset (Fin 20)))), 2 ≤ edgeSize e) :=
  three_rows_valid figGenShufEdge0 figGenShufEdge1 figGenShufEdge2
    ⟨by simp [figGenShufEdge0], by simp [figGenShufEdge1], by simp [figGenShufEdge2]⟩
    ⟨by simp [figGenShufEdge0], by simp [figGenShufEdge1], by simp [figGenShufEdge2]⟩
    ⟨by simp [figGenShufEdge0, edgeSize_def], by simp [figGenShufEdge1, edgeSize_def],
      by simp [figGenShufEdge2, edgeSize_def]⟩

/-- Shuffled breadth-three general directed hypergraph on `Fin 20`. -/
def figGenShufH : GeneralDirectedHypergraph (Fin 20) where
  verts := Finset.univ
  edges := (figGenShufRows : Multiset (List (Finset (Fin 20))))
  one_le_breadth := figGenShuf_valid.1
  parts_nonempty := figGenShuf_valid.2.1
  parts_subset_verts _ _ _ _ _ _ := Finset.mem_univ _
  two_le_size := figGenShuf_valid.2.2

/-- Canonical sorted vertex lists for the three positional part pools (lengths `6`, `6`, `8`). -/
def figGenSortedPools : Fin 3 → List (Fin 20)
  | ⟨0, _⟩ => [0, 1, 2, 8, 9, 14] | ⟨1, _⟩ => [3, 4, 10, 15, 16, 17]
  | ⟨2, _⟩ => [5, 6, 7, 11, 12, 13, 18, 19]

/-- Positional part-size vectors `[3, 2, 1]`, `[2, 1, 3]`, `[3, 3, 2]` of `figGenOrigRows`. -/
def figGenTargetSizes : Fin 3 → List ℕ
  | ⟨0, _⟩ => [3, 2, 1] | ⟨1, _⟩ => [2, 1, 3] | ⟨2, _⟩ => [3, 3, 2]

/-- Explicit permutation of the position-`0` vertex pool (`Fin 6`) producing
`[[1, 2, 9], [0, 14], [8]]`. -/
def figGenPerm0 : Equiv.Perm (Fin 6) where
  toFun | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 4 | ⟨3, _⟩ => 0 | ⟨4, _⟩ => 5 | ⟨5, _⟩ => 3
  invFun | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 5 | ⟨4, _⟩ => 2 | ⟨5, _⟩ => 4
  left_inv := by decide
  right_inv := by decide

/-- Explicit permutation of the position-`1` vertex pool (`Fin 6`) producing
`[[10, 16], [4], [3, 15, 17]]`. -/
def figGenPerm1 : Equiv.Perm (Fin 6) where
  toFun | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 4 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 0 | ⟨4, _⟩ => 3 | ⟨5, _⟩ => 5
  invFun | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 0 | ⟨3, _⟩ => 4 | ⟨4, _⟩ => 1 | ⟨5, _⟩ => 5
  left_inv := by decide
  right_inv := by decide

/-- Explicit permutation of the position-`2` vertex pool (`Fin 8`) producing
`[[5, 11, 19], [7, 12, 18], [6, 13]]`. -/
def figGenPerm2 : Equiv.Perm (Fin 8) where
  toFun | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 7 | ⟨3, _⟩ => 2
        | ⟨4, _⟩ => 4 | ⟨5, _⟩ => 6 | ⟨6, _⟩ => 1 | ⟨7, _⟩ => 5
  invFun | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 6 | ⟨2, _⟩ => 3 | ⟨3, _⟩ => 1
         | ⟨4, _⟩ => 4 | ⟨5, _⟩ => 7 | ⟨6, _⟩ => 5 | ⟨7, _⟩ => 2
  left_inv := by decide
  right_inv := by decide

/-- Bundled positional permutations `figGenPerm0`, `figGenPerm1`, `figGenPerm2` on
`figGenSortedPools`. -/
def figGenPoolPerms : ∀ i : Fin 3, Equiv.Perm (Fin (figGenSortedPools i).length)
  | ⟨0, _⟩ => figGenPerm0 | ⟨1, _⟩ => figGenPerm1 | ⟨2, _⟩ => figGenPerm2

/-- Raw candidate rows produced by applying `figGenPerm0`, `figGenPerm1`, and `figGenPerm2` to
`figGenSortedPools` and slicing by `figGenTargetSizes`. -/
def figGenWorkedRawRows : List (List (List (Fin 20))) :=
  genAssembleRawRows 3 3 figGenTargetSizes (by intro i; fin_cases i <;> rfl)
    figGenSortedPools figGenPoolPerms

private lemma figGenSplit0 :
    genSplitSlices (figGenTargetSizes 0)
      (permuteListOfLength (figGenSortedPools 0) rfl (figGenPoolPerms 0)) =
    [[1, 2, 9], [0, 14], [8]] := by
  rw [permuteListOfLength_def, show figGenTargetSizes 0 = [3, 2, 1] from rfl,
    genSplitSlices_cons, genSplitSlices_cons, genSplitSlices_cons, genSplitSlices_nil]
  decide

private lemma figGenSplit1 :
    genSplitSlices (figGenTargetSizes 1)
      (permuteListOfLength (figGenSortedPools 1) rfl (figGenPoolPerms 1)) =
    [[10, 16], [4], [3, 15, 17]] := by
  rw [permuteListOfLength_def, show figGenTargetSizes 1 = [2, 1, 3] from rfl,
    genSplitSlices_cons, genSplitSlices_cons, genSplitSlices_cons, genSplitSlices_nil]
  decide

private lemma figGenSplit2 :
    genSplitSlices (figGenTargetSizes 2)
      (permuteListOfLength (figGenSortedPools 2) rfl (figGenPoolPerms 2)) =
    [[5, 11, 19], [7, 12, 18], [6, 13]] := by
  rw [permuteListOfLength_def, show figGenTargetSizes 2 = [3, 3, 2] from rfl,
    genSplitSlices_cons, genSplitSlices_cons, genSplitSlices_cons, genSplitSlices_nil]
  decide

private lemma figGenWorkedRawRows_eq : figGenWorkedRawRows =
    [[[1, 2, 9], [10, 16], [5, 11, 19]], [[0, 14], [4], [7, 12, 18]],
      [[8], [3, 15, 17], [6, 13]]] := by
  let cols : List (List (List (Fin 20))) :=
    [[[1, 2, 9], [0, 14], [8]], [[10, 16], [4], [3, 15, 17]],
      [[5, 11, 19], [7, 12, 18], [6, 13]]]
  have hrow : ∀ j : Fin 3,
      (List.ofFn fun i : Fin 3 ↦ (genSplitSlices (figGenTargetSizes i)
        (permuteListOfLength (figGenSortedPools i) rfl (figGenPoolPerms i)))[j.1]'
          (by simp [show (figGenTargetSizes i).length = 3 by fin_cases i <;> rfl])) =
      ([[[1, 2, 9], [10, 16], [5, 11, 19]], [[0, 14], [4], [7, 12, 18]],
        [[8], [3, 15, 17], [6, 13]]] : List (List (List (Fin 20))))[j.1] := by
    intro j
    have hfun : (fun i : Fin 3 ↦ (genSplitSlices (figGenTargetSizes i)
        (permuteListOfLength (figGenSortedPools i) rfl (figGenPoolPerms i)))[j.1]'
          (by simp [show (figGenTargetSizes i).length = 3 by fin_cases i <;> rfl])) =
        fun i : Fin 3 ↦ (cols[i.1]'i.2)[j.1]'(by fin_cases i <;> exact j.2) := by
      funext i; fin_cases i
      · exact getElem_of_eq_list figGenSplit0 _ _
      · exact getElem_of_eq_list figGenSplit1 _ _
      · exact getElem_of_eq_list figGenSplit2 _ _
    rw [hfun]; fin_cases j <;> rfl
  change genAssembleRawRows 3 3 figGenTargetSizes _ figGenSortedPools figGenPoolPerms = _
  rw [genAssembleRawRows_def]; simp_rw [hrow]; rfl

private lemma figGenWorkedRawRows_len : figGenWorkedRawRows.length = 3 := by
  rw [figGenWorkedRawRows_eq]; rfl
private lemma figGenWorkedRawRows_row_len (m : Fin 3) :
    (figGenWorkedRawRows[m.1]'(figGenWorkedRawRows_len.symm ▸ m.2)).length = 3 := by
  simp only [figGenWorkedRawRows_eq]; revert m; decide
private lemma figGenOrigRows_len : figGenOrigRows.length = 3 := rfl
private lemma figGenWorkedRawRows_part_len (m i' : Fin 3) :
    ((figGenWorkedRawRows[m.1]'(figGenWorkedRawRows_len.symm ▸ m.2))[i'.1]'
        (by rw [figGenWorkedRawRows_row_len m]; exact i'.2)).length =
      ((figGenOrigRows[m.1]'(figGenOrigRows_len.symm ▸ m.2))[i'.1]'
        (by rw [figGenOrigRows_reg _ (List.getElem_mem _)]; exact i'.2)).card := by
  simp only [figGenWorkedRawRows_eq]
  fin_cases m <;> fin_cases i' <;> decide
private lemma figGenOrigH_kEdges_three :
    figGenOrigH.kEdges 3 = (figGenOrigRows : Multiset (List (Finset (Fin 20)))) := by
  rw [GeneralDirectedHypergraph.kEdges_def]
  change (figGenOrigRows : Multiset (List (Finset (Fin 20)))).filter _ = _
  rw [Multiset.filter_coe]
  exact congrArg _ (List.filter_eq_self.mpr fun e he ↦ decide_eq_true (figGenOrigRows_reg e he))
private lemma figGenWorkedRawRows_pool_eq (i : Fin 3) (v : Fin 20) :
    ((((List.finRange 3).map fun m : Fin 3 ↦
      (figGenWorkedRawRows[m.1]'(figGenWorkedRawRows_len.symm ▸ m.2))[i.1]'
        (by rw [figGenWorkedRawRows_row_len m]; exact i.2)).flatten : List (Fin 20)) :
      Multiset (Fin 20)).count v =
      (genPartPool figGenOrigRows 3 figGenOrigRows_reg i).count v := by
  rw [count_genPartPool_eq_posDegree figGenOrigH_kEdges_three.symm figGenOrigRows_reg i v]
  simp only [figGenWorkedRawRows_eq]
  fin_cases i <;> revert v <;> decide

/-- Complete verification of the twenty-vertex breadth-three worked example: exact pool
cardinalities `6, 6, 8`, preserved positional part-size vectors `[3, 2, 1]`, `[2, 1, 3]`, and
`[3, 3, 2]`, zero degenerate rows, exact recovery of `figGenShufRows`, simplicity of
`figGenShufH`, and preservation of `posDegree 3 i v` and `kDegree 3 v` for all `i` and `v`. -/
theorem figGenWorkedExample_properties :
    (genPartPool figGenOrigRows 3 figGenOrigRows_reg 0).card = 6 ∧
      (genPartPool figGenOrigRows 3 figGenOrigRows_reg 1).card = 6 ∧
      (genPartPool figGenOrigRows 3 figGenOrigRows_reg 2).card = 8 ∧
      genPartSizes figGenOrigRows 3 figGenOrigRows_reg 0 = [3, 2, 1] ∧
      genPartSizes figGenOrigRows 3 figGenOrigRows_reg 1 = [2, 1, 3] ∧
      genPartSizes figGenOrigRows 3 figGenOrigRows_reg 2 = [3, 3, 2] ∧
      (∀ idx : Fin figGenWorkedRawRows.length,
        isDegenerateGenRow figGenWorkedRawRows idx = false) ∧
      nonDegenerateGenRows figGenWorkedRawRows = figGenShufRows ∧
      figGenShufH.IsSimple ∧
      figGenShufRows.map (·.map Finset.card) = [[3, 2, 3], [2, 1, 3], [1, 3, 2]] ∧
      (∀ (i : ℕ) (v : Fin 20),
        figGenShufH.posDegree 3 i v = figGenOrigH.posDegree 3 i v) ∧
      (∀ v : Fin 20, figGenShufH.kDegree 3 v = figGenOrigH.kDegree 3 v) := by
  have hcards : figGenShufRows.map (·.map Finset.card) = [[3, 2, 3], [2, 1, 3], [1, 3, 2]] := by
    decide
  have hnod : figGenShufRows.Nodup :=
    List.Nodup.of_map (·.map Finset.card) (by rw [hcards]; decide)
  have hno : ∀ idx : Fin figGenWorkedRawRows.length,
      isDegenerateGenRow figGenWorkedRawRows idx = false := by
    rw [figGenWorkedRawRows_eq]
    intro idx
    rw [isDegenerateGenRow_eq_false_iff, isPartDisjoint_def]
    revert idx; decide
  refine ⟨by rw [genPartPool_def, genPartTuple_def]; decide,
    by rw [genPartPool_def, genPartTuple_def]; decide,
    by rw [genPartPool_def, genPartTuple_def]; decide,
    by rw [genPartSizes_def, genPartTuple_def]; decide,
    by rw [genPartSizes_def, genPartTuple_def]; decide,
    by rw [genPartSizes_def, genPartTuple_def]; decide, hno,
    by rw [nonDegenerateGenRows_eq_map_of_forall_false hno, figGenWorkedRawRows_eq]; decide,
    ⟨Multiset.coe_nodup.mpr hnod, fun e he ↦ by
      have hmem : e ∈ figGenShufRows := Multiset.mem_coe.mp he
      rw [isPartDisjoint_def]; revert e hmem; decide⟩, hcards,
    fun i v ↦ by
      by_cases hi : i ≤ 3
      · interval_cases i <;> revert v <;> decide
      · simp [GeneralDirectedHypergraph.posDegree_def, hi], by decide⟩

/-- Realization of `figGenShufH` as an explicit zero-degenerate sample in
`GenCMShuffleSpace figGenOrigH 0`. -/
theorem exists_figGenCM_sample :
    ∃ ω : GenCMShuffleSpace figGenOrigH 0,
      NoDegenerateGenTier figGenOrigH 0 ω 3 ∧ genCMSample figGenOrigH 0 ω = figGenShufH := by
  have hbmax : figGenOrigH.bmax = 3 := by
    rw [GeneralDirectedHypergraph.bmax_def]
    change ((figGenOrigRows : Multiset (List (Finset (Fin 20)))).map List.length).sup = 3
    rw [Multiset.map_coe]; decide
  have hk0 : ∀ k : ℕ, k ≠ 3 → figGenOrigH.kEdges k = 0 := fun k hk ↦ by
    rw [GeneralDirectedHypergraph.kEdges_def]
    change (figGenOrigRows : Multiset (List (Finset (Fin 20)))).filter _ = 0
    rw [Multiset.filter_coe, Multiset.coe_eq_zero]
    exact List.filter_eq_nil_iff.mpr fun e he ↦ by simp [figGenOrigRows_reg e he, Ne.symm hk]
  have hk3 := figGenOrigH_kEdges_three
  set rows := genKEdgeRows figGenOrigH 3
  have hperm_rows : rows.Perm figGenOrigRows :=
    Multiset.coe_eq_coe.mp (by rw [coe_genKEdgeRows, hk3])
  have hnod_rows : rows.Nodup := hperm_rows.nodup_iff.mpr (List.Nodup.of_map (·.map Finset.card)
    (by have hc : figGenOrigRows.map (·.map Finset.card) =
          [[3, 2, 3], [2, 1, 3], [1, 3, 2]] := by decide
        rw [hc]; decide))
  let kIdx : Fin rows.length → Fin 3 := fun j ↦ ⟨figGenOrigRows.idxOf (rows[j.1]'j.2), by
    simpa [figGenOrigRows] using
      List.idxOf_lt_length_iff.mpr (hperm_rows.subset (List.getElem_mem j.2))⟩
  have hkIdx_get : ∀ j : Fin rows.length, figGenOrigRows[(kIdx j).1]'(kIdx j).2 = rows[j.1]'j.2 :=
    fun _ ↦ List.getElem_idxOf _
  have hkIdx_inj : Function.Injective kIdx := fun j₁ j₂ h ↦ Fin.ext
    ((List.Nodup.getElem_inj_iff hnod_rows).mp
      ((hkIdx_get j₁).symm.trans ((congrArg (fun m : Fin 3 ↦ figGenOrigRows[m.1]'m.2) h).trans
        (hkIdx_get j₂))))
  have hkIdx_coe : (((List.finRange rows.length).map kIdx : List (Fin 3)) : Multiset (Fin 3)) =
      ((List.finRange 3 : List (Fin 3)) : Multiset (Fin 3)) := by
    have hnod_map := (List.nodup_finRange rows.length).map hkIdx_inj
    have htoF : ((List.finRange rows.length).map kIdx).toFinset = Finset.univ := by
      apply Finset.eq_univ_of_card; rw [List.toFinset_card_of_nodup hnod_map, List.length_map,
        List.length_finRange, hperm_rows.length_eq]; rfl
    rw [Multiset.Nodup.ext (Multiset.coe_nodup.mpr hnod_map)
      (Multiset.coe_nodup.mpr (List.nodup_finRange 3))]
    intro m; simp only [Multiset.mem_coe, List.mem_finRange, iff_true]
    exact List.mem_toFinset.mp (htoF ▸ Finset.mem_univ m)
  let targetCol : Fin 3 → List (List (Fin 20)) := fun i ↦ (List.finRange rows.length).map fun j ↦
    (figGenWorkedRawRows[(kIdx j).1]'(figGenWorkedRawRows_len.symm ▸ (kIdx j).2))[i.1]'
      (by rw [figGenWorkedRawRows_row_len (kIdx j)]; exact i.2)
  have htargetCol_sizes : ∀ i : Fin 3,
      (targetCol i).map List.length = genPartSizes rows 3 (genKEdgeRows_length figGenOrigH 3) i :=
    fun i ↦ List.ext_getElem (by simp [targetCol]) fun j _ hj₂ ↦ by
      have hj_rows : j < rows.length := by simpa using hj₂
      simp only [targetCol, List.getElem_map, List.getElem_finRange, getElem_genPartSizes]
      refine (figGenWorkedRawRows_part_len (kIdx ⟨j, hj_rows⟩) i).trans (congrArg Finset.card ?_)
      exact getElem_of_eq_list (hkIdx_get ⟨j, hj_rows⟩)
        (by rw [show (figGenOrigRows[(kIdx ⟨j, hj_rows⟩).1]'(kIdx ⟨j, hj_rows⟩).2).length = 3 from
          figGenOrigRows_reg _ (List.getElem_mem _)]; exact i.2)
        (by rw [genKEdgeRows_length figGenOrigH 3 _ (List.getElem_mem hj_rows)]; exact i.2)
  have htargetCol_pool : ∀ i : Fin 3, (((targetCol i).flatten : List (Fin 20)) :
      Multiset (Fin 20)) = genPartPool rows 3 (genKEdgeRows_length figGenOrigH 3) i := fun i ↦ by
    let g : Fin 3 → Multiset (Fin 20) := fun m ↦
      ((figGenWorkedRawRows[m.1]'(figGenWorkedRawRows_len.symm ▸ m.2))[i.1]'
        (by rw [figGenWorkedRawRows_row_len m]; exact i.2) : Multiset (Fin 20))
    have hfl := coe_flatten_eq_sum_map ((List.finRange 3).map fun m : Fin 3 ↦
      (figGenWorkedRawRows[m.1]'(figGenWorkedRawRows_len.symm ▸ m.2))[i.1]'
        (by rw [figGenWorkedRawRows_row_len m]; exact i.2))
    rw [List.map_map] at hfl
    have hraw : ((List.finRange 3).map g).sum = genPartPool figGenOrigRows 3 figGenOrigRows_reg i :=
      hfl.symm.trans (Multiset.ext.mpr (figGenWorkedRawRows_pool_eq i))
    have hm : (targetCol i).map (fun l : List (Fin 20) ↦ (l : Multiset (Fin 20))) =
        ((List.finRange rows.length).map kIdx).map g := by simp [targetCol, List.map_map, g]
    rw [coe_flatten_eq_sum_map, hm, ← Multiset.sum_coe, ← Multiset.map_coe, hkIdx_coe,
      Multiset.map_coe, Multiset.sum_coe, hraw]
    ext v; rw [count_genPartPool_eq_posDegree hk3.symm figGenOrigRows_reg i v,
      count_genPartPool_eq_posDegree (coe_genKEdgeRows figGenOrigH 3)
        (genKEdgeRows_length figGenOrigH 3) i v]
  have hex_perm : ∀ i : Fin 3,
      ∃ π : Equiv.Perm (Fin (genPartPool rows 3 (genKEdgeRows_length figGenOrigH 3) i).card),
        genRawPartColumn rows 3 (genKEdgeRows_length figGenOrigH 3) i π = targetCol i := fun i ↦ by
    rcases exists_perm_of_list_perm (Multiset.coe_eq_coe.mp (by
      rw [coe_genPartFlatList, htargetCol_pool i] :
      ((genPartFlatList rows 3 (genKEdgeRows_length figGenOrigH 3) i : List (Fin 20)) :
        Multiset (Fin 20)) = ((targetCol i).flatten : List (Fin 20)))) with ⟨π₀, hπ₀⟩
    let π := Equiv.permCongr
      (finCongr (length_genPartFlatList rows 3 (genKEdgeRows_length figGenOrigH 3) i)) π₀
    refine ⟨π, ?_⟩
    rw [genRawPartColumn_def, show permuteListOfLength
        (genPartFlatList rows 3 (genKEdgeRows_length figGenOrigH 3) i)
        (length_genPartFlatList rows 3 (genKEdgeRows_length figGenOrigH 3) i) π =
        (targetCol i).flatten from by
      rw [← hπ₀]; exact List.ext_getElem (by simp) fun _ _ _ ↦ by simp [permuteListOfLength_def, π],
      ← htargetCol_sizes i, genSplitSlices_map_length_flatten]
  choose tierPerms htierPerms using hex_perm
  let b3 : Fin figGenOrigH.bmax := ⟨2, by omega⟩
  let castPerm : ∀ {k : ℕ}, k = 3 → ∀ i : Fin k, Equiv.Perm (Fin (genPartPool
      (genKEdgeRows figGenOrigH k) k (genKEdgeRows_length figGenOrigH k) i).card) :=
    fun {k} hk i ↦ by subst hk; exact tierPerms i
  let ω : GenCMShuffleSpace figGenOrigH 0 := fun _ b i ↦
    if hb : b.1 = 2 then castPerm (by omega) i else Equiv.refl _
  have hω : ω 0 b3 = tierPerms := by funext i; simp only [ω, b3, ↓reduceDIte]; rfl
  have hraw_b3 : genCMRawTier figGenOrigH 0 ω b3 = (List.finRange rows.length).map fun j ↦
      figGenWorkedRawRows[(kIdx j).1]'(figGenWorkedRawRows_len.symm ▸ (kIdx j).2) := by
    rw [genCMRawTier_def, genShuffleTierRaw_zero]
    change genShuffleRawRows rows 3 (genKEdgeRows_length figGenOrigH 3) (ω 0 b3) = _
    rw [hω]; refine List.ext_getElem (by simp) fun j _ hj₂ ↦ ?_
    have hj_rows : j < rows.length := by simpa using hj₂
    refine List.ext_getElem (by
      simpa [genShuffleRawRows_def] using (figGenWorkedRawRows_row_len _).symm) fun i hi₁ _ ↦ ?_
    have hik : i < 3 := by simpa [genShuffleRawRows_def] using hi₁
    simp only [genShuffleRawRows_def, List.getElem_ofFn, List.getElem_map, List.getElem_finRange]
    exact (getElem_of_eq_list (htierPerms ⟨i, hik⟩)
      (by simp [hj_rows]) (by simp [targetCol, hj_rows])).trans (by simp [targetCol])
  have hshuf : ∀ m : Fin 3, (∀ rawPart ∈
      figGenWorkedRawRows[m.1]'(figGenWorkedRawRows_len.symm ▸ m.2), rawPart.Nodup) ∧
      IsPartDisjoint ((figGenWorkedRawRows[m.1]'
        (figGenWorkedRawRows_len.symm ▸ m.2)).map List.toFinset) ∧
      (figGenWorkedRawRows[m.1]'
        (figGenWorkedRawRows_len.symm ▸ m.2)).map List.toFinset = figGenShufRows[m.1]'m.2 := by
    intro m; simp only [figGenWorkedRawRows_eq, isPartDisjoint_def]; fin_cases m <;> decide
  have hnod_shuf : figGenShufRows.Nodup :=
    Multiset.coe_nodup.mp figGenWorkedExample_properties.2.2.2.2.2.2.2.2.1.1
  have hlen_raw : (genCMRawTier figGenOrigH 0 ω b3).length = rows.length := by rw [hraw_b3]; simp
  have hrow_eq : ∀ (t : ℕ) (ht : t < (genCMRawTier figGenOrigH 0 ω b3).length)
      (htr : t < rows.length), (genCMRawTier figGenOrigH 0 ω b3)[t]'ht =
        figGenWorkedRawRows[(kIdx ⟨t, htr⟩).1]'(figGenWorkedRawRows_len.symm ▸ (kIdx ⟨t, htr⟩).2) :=
    fun _ ht htr ↦ (getElem_of_eq_list hraw_b3 ht (by simp [htr])).trans (by simp)
  have hno_b3 : ∀ idx : Fin (genCMRawTier figGenOrigH 0 ω b3).length,
      isDegenerateGenRow (genCMRawTier figGenOrigH 0 ω b3) idx = false := fun idx ↦ by
    rw [isDegenerateGenRow_eq_false_iff]
    have hidx_rows : idx.1 < rows.length := hlen_raw ▸ idx.2
    have hrow_idx := hrow_eq idx.1 idx.2 hidx_rows
    refine ⟨by rw [hrow_idx]; exact (hshuf _).1, by rw [hrow_idx]; exact (hshuf _).2.1,
      fun j hj _ heq ↦ ?_⟩
    have hj_rows : j.1 < rows.length := lt_trans hj hidx_rows
    rw [hrow_eq j.1 j.2 hj_rows, hrow_idx, (hshuf _).2.2, (hshuf _).2.2] at heq
    exact ne_of_lt (show (⟨j.1, hj_rows⟩ : Fin rows.length) < ⟨idx.1, hidx_rows⟩ from hj)
      (hkIdx_inj (Fin.ext ((List.Nodup.getElem_inj_iff hnod_shuf).mp heq)))
  refine ⟨ω, (noDegenerateGenTier_iff _ _ _ _).mpr fun _ _ ↦ hno_b3, ?_⟩
  ext1; · exact toGeneralConfigurationModel_verts _ _ _
  rw [toGeneralConfigurationModel_edges]
  have hb_empty : ∀ b : Fin figGenOrigH.bmax, figGenOrigH.kEdges (b.1 + 1) = 0 →
      nonDegenerateGenRows (genCMRawTier figGenOrigH 0 ω b) = [] := fun b hke ↦ by
    have hlenb : (genCMRawTier figGenOrigH 0 ω b).length = 0 := by
      simpa [hke] using (isValidRawTier_genCMRawTier figGenOrigH 0 ω b).length_eq
    exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (by
      rw [nonDegenerateGenRows_def, List.length_map]
      exact (List.length_filter_le _ _).trans (by rw [List.length_finRange, hlenb])))
  have huniv : (Finset.univ : Finset (Fin figGenOrigH.bmax)) =
      {⟨0, by omega⟩, ⟨1, by omega⟩, b3} := by
    ext b; have : b.1 < 3 := hbmax ▸ b.2; simp [Fin.ext_iff, b3]; omega
  rw [huniv, Finset.sum_insert (by simp [Fin.ext_iff, b3]),
    Finset.sum_insert (by simp [Fin.ext_iff, b3]), Finset.sum_singleton,
    hb_empty ⟨0, by omega⟩ (hk0 1 (by omega)), hb_empty ⟨1, by omega⟩ (hk0 2 (by omega))]
  simp only [Multiset.coe_nil, zero_add]
  rw [nonDegenerateGenRows_eq_map_of_forall_false hno_b3, hraw_b3, List.map_map]
  let gShuf : Fin 3 → List (Finset (Fin 20)) := fun m ↦ figGenShufRows[m.1]'m.2
  have hcomp : ((fun x : List (List (Fin 20)) ↦ x.map List.toFinset) ∘ fun j : Fin rows.length ↦
      figGenWorkedRawRows[(kIdx j).1]'(figGenWorkedRawRows_len.symm ▸ (kIdx j).2)) = gShuf ∘ kIdx :=
    funext fun j ↦ (hshuf (kIdx j)).2.2
  rw [hcomp, ← List.map_map, ← Multiset.map_coe, hkIdx_coe, Multiset.map_coe]; rfl

/-- **Singleton-Part Totally Ordered Specialization**: for any finite totally ordered hypergraph
`H_to : TOHypergraph V` and any ordering `toEdges` of `H_to.kEdges k`, the singleton-part lift
`toEdges.map (·.map ({·}))` represents `H_to.toGeneral.kEdges k`, has all-one positional part-size
vectors `List.replicate toEdges.length 1`, and has positional pool multiplicity equal to
`H_to.posDegree k (i.1 + 1) v`. -/
theorem toHypergraph_genPartPool_and_sizes {V : Type*} [DecidableEq V]
    (H_to : TOHypergraph V) (k : ℕ) (toEdges : List (List V))
    (htoEdges : (toEdges : Multiset (List V)) = H_to.kEdges k) :
    let rows : List (List (Finset V)) := toEdges.map fun e ↦ e.map fun v ↦ ({v} : Finset V)
    have hreg : ∀ r ∈ rows, r.length = k := by
      intro r hr; rcases List.mem_map.mp hr with ⟨e, he, rfl⟩
      simp [(TOHypergraph.mem_kEdges.mp (htoEdges ▸ Multiset.mem_coe.mpr he)).2]
    (rows : Multiset (List (Finset V))) = H_to.toGeneral.kEdges k ∧
      ∀ i : Fin k, genPartSizes rows k hreg i = List.replicate rows.length 1 ∧
        ∀ v : V, (genPartPool rows k hreg i).count v = H_to.posDegree k (i.1 + 1) v := by
  intro rows hreg
  have hk : (rows : Multiset (List (Finset V))) = H_to.toGeneral.kEdges k := by
    rw [TOHypergraph.kEdges_toGeneral, ← htoEdges, Multiset.map_coe]
  refine ⟨hk, fun i ↦ ⟨genPartSizes_eq_replicate_one_of_card_eq_one hreg ?_ i, fun v ↦ ?_⟩⟩
  · intro r hr p hp; rcases List.mem_map.mp hr with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hp with ⟨_, _, rfl⟩; simp
  · rw [count_genPartPool_eq_posDegree hk hreg i v, TOHypergraph.posDegree_toGeneral]

/-- **Breadth-One Undirected Specialization**: for any finite simple undirected hypergraph
`U : UndirectedHypergraph V` and any ordering `uEdges` of `U.edges`, the single breadth-`1`
position `i = 0` of `U.toGeneral` aggregates the multiset union of all hyperedges of `U` (with
vertex multiplicity equal to `U.degree v`) and slices it into blocks of the original hyperedge
cardinalities `uEdges.map Finset.card`. -/
theorem undirected_genPartPool_and_sizes {V : Type*} [DecidableEq V]
    (U : UndirectedHypergraph V) (uEdges : List (Finset V))
    (huEdges : (uEdges : Multiset (Finset V)) = U.edges.val) :
    let rows : List (List (Finset V)) := uEdges.map fun e ↦ [e]
    have hreg : ∀ r ∈ rows, r.length = 1 := by
      intro r hr; rcases List.mem_map.mp hr with ⟨_, _, rfl⟩; rfl
    (rows : Multiset (List (Finset V))) = U.toGeneral.kEdges 1 ∧
      genPartTuple rows 1 hreg 0 = uEdges ∧
      genPartSizes rows 1 hreg 0 = uEdges.map Finset.card ∧
      genPartPool rows 1 hreg 0 = (U.edges.val.map Finset.val).sum ∧
      (∀ v : V, (genPartPool rows 1 hreg 0).count v = U.degree v) ∧
      ∀ π : Equiv.Perm (Fin (genPartPool rows 1 hreg 0).card),
        (genRawPartColumn rows 1 hreg 0 π).map List.length = uEdges.map Finset.card ∧
          (((genRawPartColumn rows 1 hreg 0 π).flatten : List V) : Multiset V) =
            (U.edges.val.map Finset.val).sum := by
  intro rows hreg
  have hk1 : (rows : Multiset (List (Finset V))) = U.toGeneral.kEdges 1 := by
    rw [GeneralDirectedHypergraph.kEdges_def,
      Multiset.filter_eq_self.mpr U.isKBreadthRegular_one_toGeneral,
      UndirectedHypergraph.toGeneral_edges, ← huEdges, Multiset.map_coe]
  have htuple : genPartTuple rows 1 hreg 0 = uEdges :=
    List.ext_getElem (by simp [rows]) fun _ _ _ ↦ by simp [rows]
  refine ⟨hk1, htuple, by rw [genPartSizes_def, htuple],
    by rw [genPartPool_def, htuple, ← huEdges, Multiset.map_coe, Multiset.sum_coe],
    fun v ↦ by
      rw [count_genPartPool_eq_posDegree hk1 hreg 0 v]; simpa using (U.degree_toGeneral v).1,
    fun π ↦ ⟨(map_length_genRawPartColumn rows 1 hreg 0 π).trans (by rw [genPartSizes_def, htuple]),
      (coe_flatten_genRawPartColumn rows 1 hreg 0 π).trans
        (by rw [genPartPool_def, htuple, ← huEdges, Multiset.map_coe, Multiset.sum_coe])⟩⟩

/-- **Breadth-Two Head-Tails Specialization (Double Hyperarc Shuffle)**: for any head-tails
hypergraph `H_ht : HTHypergraph V` and any ordering `htEdges` of `H_ht.edges`, the general
configuration model on `H_ht.toGeneral` at breadth `2` independently shuffles the head vertex pool
(`i = 0`, multiplicity `H_ht.headDegree v`) into head sizes `(|H_e|)` and the tail vertex pool
(`i = 1`, multiplicity `H_ht.tailDegree v`) into tail sizes `(|T_e|)`. -/
theorem ht_genPartPool_and_doubleShuffle {V : Type*} [DecidableEq V]
    (H_ht : HTHypergraph V) (htEdges : List (Finset V × Finset V))
    (hhtEdges : (htEdges : Multiset (Finset V × Finset V)) = H_ht.edges) :
    let rows : List (List (Finset V)) := htEdges.map fun e ↦ [e.1, e.2]
    have hreg : ∀ r ∈ rows, r.length = 2 := by
      intro r hr; rcases List.mem_map.mp hr with ⟨_, _, rfl⟩; rfl
    (rows : Multiset (List (Finset V))) = H_ht.toGeneral.kEdges 2 ∧
      genPartTuple rows 2 hreg 0 = htEdges.map Prod.fst ∧
      genPartSizes rows 2 hreg 0 = htEdges.map (fun e ↦ e.1.card) ∧
      genPartPool rows 2 hreg 0 = (H_ht.edges.map (fun e ↦ e.1.val)).sum ∧
      (∀ v : V, (genPartPool rows 2 hreg 0).count v = H_ht.headDegree v) ∧
      genPartTuple rows 2 hreg 1 = htEdges.map Prod.snd ∧
      genPartSizes rows 2 hreg 1 = htEdges.map (fun e ↦ e.2.card) ∧
      genPartPool rows 2 hreg 1 = (H_ht.edges.map (fun e ↦ e.2.val)).sum ∧
      (∀ v : V, (genPartPool rows 2 hreg 1).count v = H_ht.tailDegree v) ∧
      ∀ (perms : ∀ i : Fin 2, Equiv.Perm (Fin (genPartPool rows 2 hreg i).card))
        (j : Fin rows.length),
        (genShuffleRawRows rows 2 hreg perms)[j.1]'(by simp) =
          [(genRawPartColumn rows 2 hreg 0 (perms 0))[j.1]'(by simp),
            (genRawPartColumn rows 2 hreg 1 (perms 1))[j.1]'(by simp)] := by
  intro rows hreg
  have hk2 : (rows : Multiset (List (Finset V))) = H_ht.toGeneral.kEdges 2 := by
    rw [GeneralDirectedHypergraph.kEdges_def,
      Multiset.filter_eq_self.mpr H_ht.isKBreadthRegular_two_toGeneral,
      HTHypergraph.toGeneral_edges, ← hhtEdges, Multiset.map_coe]
  have htuple0 : genPartTuple rows 2 hreg 0 = htEdges.map Prod.fst :=
    List.ext_getElem (by simp [rows]) fun _ _ _ ↦ by simp [rows]
  have htuple1 : genPartTuple rows 2 hreg 1 = htEdges.map Prod.snd :=
    List.ext_getElem (by simp [rows]) fun _ _ _ ↦ by simp [rows]
  refine ⟨hk2, htuple0, by rw [genPartSizes_def, htuple0, List.map_map]; rfl,
    by rw [genPartPool_def, htuple0, List.map_map, ← hhtEdges, Multiset.map_coe,
      Multiset.sum_coe]; rfl,
    fun v ↦ by
      rw [count_genPartPool_eq_posDegree hk2 hreg 0 v]; simpa using (H_ht.degree_toGeneral v).1,
    htuple1, by rw [genPartSizes_def, htuple1, List.map_map]; rfl,
    by rw [genPartPool_def, htuple1, List.map_map, ← hhtEdges, Multiset.map_coe,
      Multiset.sum_coe]; rfl,
    fun v ↦ by
      rw [count_genPartPool_eq_posDegree hk2 hreg 1 v]; simpa using (H_ht.degree_toGeneral v).2.1,
    fun perms j ↦ by simp [genShuffleRawRows_def, List.ofFn_succ]⟩

end WorkedExampleAndSpecializations

end Papers.arxiv_2609_01624
