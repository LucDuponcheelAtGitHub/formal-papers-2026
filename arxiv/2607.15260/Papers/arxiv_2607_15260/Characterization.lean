module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prantar Ghosh, Sahil Kuchlous, Shravan
   Mehra, Sagnik Mukhopadhyay, "The Power of the Score Sequence of a Tournament",
   arXiv:2607.15260v1, https://arxiv.org/abs/2607.15260v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_15260.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Range
import Mathlib.Data.List.Zip
import Batteries.Tactic.Lint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

/-!
# Cycle-Reversal Characterization of Skeleton and Indegree Equivalence

This module formalizes the combinatorial characterizations in Sections 1, 3, and 4 of
Prantar Ghosh, Sahil Kuchlous, Shravan Mehra, and Sagnik Mukhopadhyay,
*The Power of the Score Sequence of a Tournament* (`arXiv:2607.15260v1`).

## Main results

* `Papers.arxiv_2607_15260.balanced_arcFinset_decomp`: every finite loopless balanced arc set
  decomposes into pairwise edge-disjoint simple directed cycles.
* `Papers.arxiv_2607_15260.skelIndegEquiv_iff_reversesDisjointCycles` and
  `Papers.arxiv_2607_15260.skelIndegEquiv_iff_cycleReversible`: Lemma 3.1(1) (`lem:main`) and
  Remark 3.3, characterizing `G₁ ~ G₂` via both edge-disjoint simultaneous cycle reversals
  and arbitrary sequential cycle reversals.
* `Papers.arxiv_2607_15260.determinedBySkelIndeg_iff_cycleReversalInvariant`: Corollary 3.2
  (`cor:maincombnec`) and the combinatorial half of Theorem 1.2 (`thm:gendig-comb`).
* `Papers.arxiv_2607_15260.cutProfile_eq_of_skelIndegEquiv`: Corollary 3.4
  (`cor:cut-invariance`), proved directly via the linear system (Equations (6)–(7)).
* `Papers.arxiv_2607_15260.tournament_inDeg_eq_iff_reversesDisjointCycles`,
  `Papers.arxiv_2607_15260.tournament_inDeg_eq_iff_cycleReversible`, and
  `Papers.arxiv_2607_15260.tournament_determinedByInDeg_iff_cycleReversalInvariant`:
  Corollary 4.1 (`cor:tour-indeg`) and the combinatorial half of Theorem 1.1 (`thm:tour-comb`).
-/

public section

namespace Papers.arxiv_2607_15260

open Finset

section CycleArcBalance

variable {V : Type*}

private theorem map_fst_cycleArcs (c : List V) : (cycleArcs c).map Prod.fst = c := by
  cases c with
  | nil => simp
  | cons v vs =>
    simp only [cycleArcs_cons]
    have hlen : (v :: vs).length = (vs ++ [v]).length := by simp
    exact List.map_fst_zip (le_of_eq hlen)

private theorem map_snd_cycleArcs_perm (c : List V) : List.Perm ((cycleArcs c).map Prod.snd) c := by
  cases c with
  | nil => simp
  | cons v vs =>
    simp only [cycleArcs_cons]
    have hlen : (vs ++ [v]).length = (v :: vs).length := by simp
    rw [List.map_snd_zip (le_of_eq hlen)]
    exact List.perm_append_singleton v vs

private theorem nodup_cycleArcs {c : List V} (hnd : c.Nodup) : (cycleArcs c).Nodup := by
  have h : ((cycleArcs c).map Prod.fst).Nodup := by
    rw [map_fst_cycleArcs]
    exact hnd
  exact List.Nodup.of_map Prod.fst h

variable [DecidableEq V]

/-- Outdegree of vertex `v` in an arc finset `R`. -/
def arcOutDeg (R : Finset (V × V)) (v : V) : ℕ :=
  (R.filter fun e => e.1 = v).card

/-- Indegree of vertex `v` in an arc finset `R`. -/
def arcInDeg (R : Finset (V × V)) (v : V) : ℕ :=
  (R.filter fun e => e.2 = v).card

theorem arcOutDeg_eq_card_filter (R : Finset (V × V)) (v : V) :
    arcOutDeg R v = (R.filter fun e => e.1 = v).card := by rfl

theorem arcInDeg_eq_card_filter (R : Finset (V × V)) (v : V) :
    arcInDeg R v = (R.filter fun e => e.2 = v).card := by rfl

@[simp]
theorem arcOutDeg_empty (v : V) : arcOutDeg (∅ : Finset (V × V)) v = 0 := by
  simp [arcOutDeg]

@[simp]
theorem arcInDeg_empty (v : V) : arcInDeg (∅ : Finset (V × V)) v = 0 := by
  simp [arcInDeg]

/-- An arc finset `R` is balanced (Eulerian) if every vertex has equal indegree and outdegree. -/
def IsBalancedArcSet (R : Finset (V × V)) : Prop :=
  ∀ v : V, arcInDeg R v = arcOutDeg R v

theorem isBalancedArcSet_iff {R : Finset (V × V)} :
    IsBalancedArcSet R ↔ ∀ v : V, arcInDeg R v = arcOutDeg R v :=
  Iff.rfl

theorem isBalancedArcSet_empty : IsBalancedArcSet (∅ : Finset (V × V)) := by
  intro v; simp

theorem arcInDeg_reverseArcs (R : Finset (V × V)) (v : V) :
    arcInDeg (reverseArcs R) v = arcOutDeg R v := by
  simp only [arcInDeg, arcOutDeg]
  refine card_bij (fun e _ => (e.2, e.1)) ?_ ?_ ?_
  · intro e he
    simp only [mem_filter, mem_reverseArcs] at he ⊢
    exact he
  · intro e₁ _ e₂ _ h
    rcases Prod.mk.inj h with ⟨h2, h1⟩
    exact Prod.ext h1 h2
  · intro e he
    simp only [mem_filter] at he
    refine ⟨(e.2, e.1), ?_, rfl⟩
    simp only [mem_filter, mem_reverseArcs]
    exact ⟨by simpa using he.1, he.2⟩

theorem arcOutDeg_union_of_disjoint {R₁ R₂ : Finset (V × V)} (h : Disjoint R₁ R₂) (v : V) :
    arcOutDeg (R₁ ∪ R₂) v = arcOutDeg R₁ v + arcOutDeg R₂ v := by
  simp only [arcOutDeg, filter_union]
  exact card_union_of_disjoint (h.mono (filter_subset _ _) (filter_subset _ _))

theorem arcInDeg_union_of_disjoint {R₁ R₂ : Finset (V × V)} (h : Disjoint R₁ R₂) (v : V) :
    arcInDeg (R₁ ∪ R₂) v = arcInDeg R₁ v + arcInDeg R₂ v := by
  simp only [arcInDeg, filter_union]
  exact card_union_of_disjoint (h.mono (filter_subset _ _) (filter_subset _ _))

theorem arcOutDeg_sdiff {R₁ R₂ : Finset (V × V)} (h : R₂ ⊆ R₁) (v : V) :
    arcOutDeg (R₁ \ R₂) v + arcOutDeg R₂ v = arcOutDeg R₁ v := by
  have hunion : (R₁ \ R₂) ∪ R₂ = R₁ := sdiff_union_of_subset h
  rw [← arcOutDeg_union_of_disjoint sdiff_disjoint, hunion]

theorem arcInDeg_sdiff {R₁ R₂ : Finset (V × V)} (h : R₂ ⊆ R₁) (v : V) :
    arcInDeg (R₁ \ R₂) v + arcInDeg R₂ v = arcInDeg R₁ v := by
  have hunion : (R₁ \ R₂) ∪ R₂ = R₁ := sdiff_union_of_subset h
  rw [← arcInDeg_union_of_disjoint sdiff_disjoint, hunion]

theorem arcInDeg_arcFinset [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (v : V) :
    arcInDeg (arcFinset G) v = inDeg G v := by
  rw [arcInDeg, inDeg_eq_card_filter]
  refine card_bij (fun e _ => e.1) ?_ ?_ ?_
  · intro e he
    simp only [mem_filter, mem_arcFinset, mem_univ, true_and] at he ⊢
    rw [← he.2]
    exact he.1
  · intro e₁ he₁ e₂ he₂ h
    simp only [mem_filter] at he₁ he₂
    exact Prod.ext h (he₁.2.trans he₂.2.symm)
  · intro u hu
    simp only [mem_filter, mem_univ, true_and] at hu
    exact ⟨(u, v), by simp [hu], rfl⟩

theorem arcOutDeg_arcFinset [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (v : V) :
    arcOutDeg (arcFinset G) v = outDeg G v := by
  rw [arcOutDeg, outDeg_eq_card_filter]
  refine card_bij (fun e _ => e.2) ?_ ?_ ?_
  · intro e he
    simp only [mem_filter, mem_arcFinset, mem_univ, true_and] at he ⊢
    rw [← he.2]
    exact he.1
  · intro e₁ he₁ e₂ he₂ h
    simp only [mem_filter] at he₁ he₂
    exact Prod.ext (he₁.2.trans he₂.2.symm) h
  · intro u hu
    simp only [mem_filter, mem_univ, true_and] at hu
    exact ⟨(v, u), by simp [hu], rfl⟩

theorem cycleArcs_balanced {c : List V} (hnd : c.Nodup) :
    IsBalancedArcSet (cycleArcs c).toFinset := by
  intro v
  have hndArcs : (cycleArcs c).Nodup := nodup_cycleArcs hnd
  have h1 : arcOutDeg (cycleArcs c).toFinset v = ((cycleArcs c).map Prod.fst).count v := by
    have hfilt : (cycleArcs c).toFinset.filter (fun e => e.1 = v) =
        ((cycleArcs c).filter (fun e => decide (e.1 = v))).toFinset := by
      ext e
      simp
    rw [arcOutDeg, hfilt, List.toFinset_card_of_nodup (hndArcs.filter _),
      List.count_eq_length_filter, List.filter_map, List.length_map]
    rfl
  have h2 : arcInDeg (cycleArcs c).toFinset v = ((cycleArcs c).map Prod.snd).count v := by
    have hfilt : (cycleArcs c).toFinset.filter (fun e => e.2 = v) =
        ((cycleArcs c).filter (fun e => decide (e.2 = v))).toFinset := by
      ext e
      simp
    rw [arcInDeg, hfilt, List.toFinset_card_of_nodup (hndArcs.filter _),
      List.count_eq_length_filter, List.filter_map, List.length_map]
    rfl
  rw [h1, h2, map_fst_cycleArcs, (map_snd_cycleArcs_perm c).count_eq]

private theorem foldr_disjoint_of_pairwise {c : List V} {ds : List (List V)}
    (hpw : (c :: ds).Pairwise
      (fun c₁ c₂ => Disjoint (cycleArcs c₁).toFinset (cycleArcs c₂).toFinset)) :
    Disjoint (cycleArcs c).toFinset (ds.foldr (fun d acc => (cycleArcs d).toFinset ∪ acc) ∅) := by
  have hhead := (List.pairwise_cons.mp hpw).1
  clear hpw
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.foldr_cons, disjoint_union_right]
    exact ⟨hhead d List.mem_cons_self, ih fun x hx => hhead x (List.mem_cons_of_mem d hx)⟩

private theorem foldr_balanced_of_pairwise {cs : List (List V)}
    (hnd : ∀ c ∈ cs, c.Nodup)
    (hpw : cs.Pairwise (fun c₁ c₂ => Disjoint (cycleArcs c₁).toFinset (cycleArcs c₂).toFinset)) :
    IsBalancedArcSet (cs.foldr (fun c acc => (cycleArcs c).toFinset ∪ acc) ∅) := by
  induction cs with
  | nil =>
    intro v
    simp [arcInDeg, arcOutDeg]
  | cons c ds ih =>
    have hdisj := foldr_disjoint_of_pairwise hpw
    have hbal_c := cycleArcs_balanced (hnd c List.mem_cons_self)
    have hbal_ds := ih (fun d hd => hnd d (List.mem_cons_of_mem c hd)) (List.pairwise_cons.mp hpw).2
    intro v
    simp only [List.foldr_cons]
    rw [arcInDeg_union_of_disjoint hdisj, arcOutDeg_union_of_disjoint hdisj, hbal_c v, hbal_ds v]

private theorem mem_foldr_union_of_mem {c : List V} {cs : List (List V)} (hc : c ∈ cs) :
    (cycleArcs c).toFinset ⊆ cs.foldr (fun d acc => (cycleArcs d).toFinset ∪ acc) ∅ := by
  induction cs with
  | nil => simp at hc
  | cons d ds ih =>
    rcases List.mem_cons.mp hc with rfl | hmem
    · exact subset_union_left
    · exact (ih hmem).trans subset_union_right

private theorem cycleArcs_nonempty {c : List V} (hlen : 2 ≤ c.length) :
    (cycleArcs c).toFinset.Nonempty := by
  cases c with
  | nil => simp at hlen
  | cons v vs =>
    cases vs with
    | nil => simp at hlen
    | cons w ws =>
      exact ⟨(v, w), by simp⟩

/-- Every finite loopless balanced arc set decomposes into a list of pairwise edge-disjoint
simple directed cycles. -/
theorem balanced_arcFinset_decomp [Finite V] (R : Finset (V × V))
    (hloop : ∀ e ∈ R, e.1 ≠ e.2) (hbal : IsBalancedArcSet R) :
    ∃ cs : List (List V),
      (∀ c ∈ cs, 2 ≤ c.length ∧ c.Nodup) ∧
      cs.Pairwise (fun c₁ c₂ => Disjoint (cycleArcs c₁).toFinset (cycleArcs c₂).toFinset) ∧
      cs.foldr (fun c acc => (cycleArcs c).toFinset ∪ acc) ∅ = R := by
  induction hn : R.card using Nat.strong_induction_on generalizing R with
  | _ m ih =>
    rcases R.eq_empty_or_nonempty with rfl | hne
    · exact ⟨[], by simp, List.Pairwise.nil, rfl⟩
    · -- Step 1: pick a starting arc `(u₀, u₁) ∈ R` and build an infinite walk in `R`.
      rcases hne with ⟨⟨u₀, u₁⟩, hu01⟩
      have hex_next : ∀ v : V, (∃ u : V, (u, v) ∈ R) → ∃ w : V, (v, w) ∈ R := by
        intro v ⟨u, huv⟩
        have hin_pos : 0 < arcInDeg R v := card_pos.mpr ⟨(u, v), by simp [huv]⟩
        have hout_pos : 0 < arcOutDeg R v := by rwa [← hbal v]
        rcases card_pos.mp hout_pos with ⟨⟨v', w⟩, hvw⟩
        simp only [mem_filter] at hvw
        exact ⟨w, hvw.2 ▸ hvw.1⟩
      let step : ℕ → {p : V × V // p ∈ R} :=
        Nat.rec ⟨(u₀, u₁), hu01⟩ fun _ prev =>
          let h := hex_next prev.1.2 ⟨prev.1.1, prev.2⟩
          ⟨(prev.1.2, h.choose), h.choose_spec⟩
      let w : ℕ → V := fun k => (step k).1.1
      have hw_edge : ∀ k : ℕ, (w k, w (k + 1)) ∈ R := by
        intro k
        have hstep : (step (k + 1)).1.1 = (step k).1.2 := rfl
        change ((step k).1.1, (step (k + 1)).1.1) ∈ R
        rw [hstep]
        exact (step k).2
      -- Step 2: by pigeonhole on finite `V`, find the earliest repeated vertex `b`.
      have hrep : ∃ b : ℕ, ∃ a < b, w a = w b := by
        have hnotinj : ¬ Function.Injective w := fun hinj => by
          have : Finite ℕ := Finite.of_injective w hinj
          exact not_finite ℕ
        rw [Function.Injective] at hnotinj
        push Not at hnotinj
        rcases hnotinj with ⟨i, j, hij, hne⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ⟨j, i, hlt, hij⟩
        · exact ⟨i, j, hgt, hij.symm⟩
      classical
      let b := Nat.find hrep
      have hb_spec : ∃ a < b, w a = w b := Nat.find_spec hrep
      have hb_min : ∀ b' < b, ∀ a' < b', w a' ≠ w b' := fun b' hb' a' ha' heq =>
        Nat.find_min hrep hb' ⟨a', ha', heq⟩
      rcases hb_spec with ⟨a, hab, hwab⟩
      -- Step 3: extract the simple directed cycle `c = [w a, w (a+1), ..., w (b-1)]`.
      let len := b - a
      have hlen_ge : 2 ≤ len := by
        by_contra hlt
        have h1 : len = 1 := by omega
        have hb_eq : b = a + 1 := by omega
        have hedge : (w a, w (a + 1)) ∈ R := hw_edge a
        rw [← hb_eq, ← hwab] at hedge
        exact hloop _ hedge rfl
      let c : List V := (List.range len).map fun i => w (a + i)
      have hc_len : 2 ≤ c.length := by simpa [c] using hlen_ge
      have hc_nd : c.Nodup := by
        rw [List.nodup_map_iff_inj_on List.nodup_range]
        intro i hi j hj hij
        simp only [List.mem_range] at hi hj
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hb_min (a + j) (by omega) (a + i) (by omega) hij
        · exact hb_min (a + i) (by omega) (a + j) (by omega) hij.symm
      have hc_sub : (cycleArcs c).toFinset ⊆ R := by
        intro e he
        rw [List.mem_toFinset] at he
        have hc_ne : c ≠ [] := by
          intro hnil
          simp [hnil] at hc_len
        obtain ⟨v₀, vs, hc_eq⟩ := List.exists_cons_of_ne_nil hc_ne
        rw [hc_eq, cycleArcs_cons] at he
        rcases List.mem_iff_getElem.mp he with ⟨idx, hidx, rfl⟩
        have hlen_vs : (vs ++ [v₀]).length = (v₀ :: vs).length := by simp
        have hidx_v : idx < (v₀ :: vs).length := by
          rw [List.length_zip, hlen_vs, min_self] at hidx
          exact hidx
        have hidx_v' : idx < (vs ++ [v₀]).length := by omega
        have hidx_c : idx < c.length := by rwa [hc_eq]
        have hidx_len : idx < len := by simpa [c] using hidx_c
        rw [List.getElem_zip]
        have hc_get : ∀ (k : ℕ) (hk : k < len), (v₀ :: vs)[k]'(by
            rw [← hc_eq]; simpa [c] using hk) = w (a + k) := by
          intro k hk
          have hk' : k < c.length := by simpa [c] using hk
          have h1 : (v₀ :: vs)[k]'(by rw [← hc_eq]; exact hk') = c[k]'hk' := by
            simp [hc_eq]
          rw [h1]
          simp [c]
        have hfst : (v₀ :: vs)[idx]'hidx_v = w (a + idx) := hc_get idx hidx_len
        have hsnd : (vs ++ [v₀])[idx]'hidx_v' = w (a + idx + 1) := by
          by_cases hlast : idx + 1 < len
          · have hidx_vs : idx < vs.length := by
              have hcl : (v₀ :: vs).length = len := by rw [← hc_eq]; simp [c]
              simp at hcl; omega
            rw [List.getElem_append_left hidx_vs]
            have hget : vs[idx]'hidx_vs = (v₀ :: vs)[idx + 1]'(by
                rw [← hc_eq]; simpa [c] using hlast) := rfl
            rw [hget, hc_get (idx + 1) hlast]
            exact congrArg w (Nat.add_assoc a idx 1).symm
          · have hvs_len : vs.length = len - 1 := by
              have hcl : (v₀ :: vs).length = len := by rw [← hc_eq]; simp [c]
              simp at hcl; omega
            rw [List.getElem_append_right (by omega)]
            have hzero : idx - vs.length = 0 := by omega
            simp only [hzero, List.getElem_singleton]
            have hv0 : v₀ = w a := by
              have := hc_get 0 (by omega)
              simpa using this
            rw [hv0, hwab]
            have hbeq : b = a + idx + 1 := by
              have h1 : idx < b - a := hidx_len
              have h2 : ¬ idx + 1 < b - a := hlast
              omega
            exact congrArg w hbeq
        rw [hfst, hsnd]
        exact hw_edge (a + idx)
      -- Step 4: peel off `c` and apply strong induction to `R' = R \ (cycleArcs c).toFinset`.
      let C := (cycleArcs c).toFinset
      let R' := R \ C
      have hC_ne : C.Nonempty := cycleArcs_nonempty hc_len
      have hcard_lt : R'.card < m := by
        rw [← hn]
        exact card_lt_card (sdiff_ssubset hc_sub hC_ne)
      have hR'_loop : ∀ e ∈ R', e.1 ≠ e.2 := fun e he => hloop e (mem_sdiff.mp he).1
      have hR'_bal : IsBalancedArcSet R' := by
        intro v
        have h1 := arcInDeg_sdiff hc_sub v
        have h2 := arcOutDeg_sdiff hc_sub v
        have h3 := hbal v
        have h4 := cycleArcs_balanced hc_nd v
        dsimp only [R', C]
        omega
      obtain ⟨cs', hcs'_cyc, hcs'_pw, hcs'_eq⟩ := ih R'.card hcard_lt R' hR'_loop hR'_bal rfl
      refine ⟨c :: cs', ?_, ?_, ?_⟩
      · intro c' hc'
        rcases List.mem_cons.mp hc' with rfl | hc'
        · exact ⟨hc_len, hc_nd⟩
        · exact hcs'_cyc c' hc'
      · refine List.pairwise_cons.mpr ⟨?_, hcs'_pw⟩
        intro c' hc'
        have hsub' : (cycleArcs c').toFinset ⊆ R' := by
          rw [← hcs'_eq]
          clear hcs'_eq hcs'_pw hcs'_cyc ih
          induction cs' with
          | nil => simp at hc'
          | cons d ds ihd =>
            rcases List.mem_cons.mp hc' with rfl | hmem
            · exact subset_union_left
            · exact (ihd hmem).trans subset_union_right
        exact disjoint_sdiff_self_right.mono_right hsub'
      · simp only [List.foldr_cons, hcs'_eq]
        exact union_sdiff_of_subset hc_sub

end CycleArcBalance

section MainCharacterization

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem isArcSetReversal_isLoopless {G₁ G₂ : Digraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {R : Finset (V × V)}
    (hG₁ : IsLoopless G₁) (hrev : IsArcSetReversal G₁ G₂ R) : IsLoopless G₂ := by
  rw [isLoopless_iff]
  intro v hv
  have hmem : (v, v) ∈ arcFinset G₂ := mem_arcFinset.mpr hv
  rw [hrev.arcFinset_eq, mem_union, mem_sdiff, mem_reverseArcs] at hmem
  rcases hmem with ⟨h1, _⟩ | h2
  · exact hG₁.irrefl v (mem_arcFinset.mp h1)
  · exact hG₁.irrefl v (mem_arcFinset.mp (hrev.subset h2))

private theorem isArcSetReversal_skeleton_eq {G₁ G₂ : Digraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {R : Finset (V × V)}
    (hG₁ : IsLoopless G₁) (hrev : IsArcSetReversal G₁ G₂ R) :
    skeleton G₁ = skeleton G₂ := by
  have hG₂ : IsLoopless G₂ := isArcSetReversal_isLoopless hG₁ hrev
  ext u v
  rw [skeleton_mult_of_isLoopless G₁ hG₁ u v, skeleton_mult_of_isLoopless G₂ hG₂ u v]
  have huv_iff : G₂.Adj u v ↔ (G₁.Adj u v ∧ (u, v) ∉ R) ∨ (v, u) ∈ R := by
    rw [← mem_arcFinset (e := (u, v)), hrev.arcFinset_eq, mem_union, mem_sdiff, mem_arcFinset,
      mem_reverseArcs]
  have hvu_iff : G₂.Adj v u ↔ (G₁.Adj v u ∧ (v, u) ∉ R) ∨ (u, v) ∈ R := by
    rw [← mem_arcFinset (e := (v, u)), hrev.arcFinset_eq, mem_union, mem_sdiff, mem_arcFinset,
      mem_reverseArcs]
  have hsub := hrev.subset
  have hdisj := hrev.disjoint_rev
  have hno1 : (u, v) ∈ R → G₁.Adj v u → (v, u) ∈ R := by
    intro h1 h2
    by_contra h3
    have hm1 : (v, u) ∈ arcFinset G₁ \ R := mem_sdiff.mpr ⟨mem_arcFinset.mpr h2, h3⟩
    have hm2 : (v, u) ∈ reverseArcs R := mem_reverseArcs.mpr h1
    exact disjoint_left.mp hdisj hm1 hm2
  have hno2 : (v, u) ∈ R → G₁.Adj u v → (u, v) ∈ R := by
    intro h1 h2
    by_contra h3
    have hm1 : (u, v) ∈ arcFinset G₁ \ R := mem_sdiff.mpr ⟨mem_arcFinset.mpr h2, h3⟩
    have hm2 : (u, v) ∈ reverseArcs R := mem_reverseArcs.mpr h1
    exact disjoint_left.mp hdisj hm1 hm2
  by_cases h1 : (u, v) ∈ R <;> by_cases h2 : (v, u) ∈ R
  · have ha : G₁.Adj u v := mem_arcFinset.mp (hsub h1)
    have hb : G₁.Adj v u := mem_arcFinset.mp (hsub h2)
    have ha' : G₂.Adj u v := huv_iff.mpr (.inr h2)
    have hb' : G₂.Adj v u := hvu_iff.mpr (.inr h1)
    simp [ha, hb, ha', hb']
  · have ha : G₁.Adj u v := mem_arcFinset.mp (hsub h1)
    have hb : ¬ G₁.Adj v u := fun h => h2 (hno1 h1 h)
    have ha' : ¬ G₂.Adj u v := by rw [huv_iff]; tauto
    have hb' : G₂.Adj v u := hvu_iff.mpr (.inr h1)
    simp [ha, hb, ha', hb']
  · have hb : G₁.Adj v u := mem_arcFinset.mp (hsub h2)
    have ha : ¬ G₁.Adj u v := fun h => h1 (hno2 h2 h)
    have ha' : G₂.Adj u v := huv_iff.mpr (.inr h2)
    have hb' : ¬ G₂.Adj v u := by rw [hvu_iff]; tauto
    simp [ha, hb, ha', hb']
  · have ha' : G₂.Adj u v ↔ G₁.Adj u v := by rw [huv_iff]; tauto
    have hb' : G₂.Adj v u ↔ G₁.Adj v u := by rw [hvu_iff]; tauto
    simp [ha', hb']

private theorem isArcSetReversal_inDeg_eq {G₁ G₂ : Digraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {R : Finset (V × V)}
    (hrev : IsArcSetReversal G₁ G₂ R) (hbal : IsBalancedArcSet R) :
    inDeg G₁ = inDeg G₂ := by
  funext v
  rw [← arcInDeg_arcFinset G₁ v, ← arcInDeg_arcFinset G₂ v, hrev.arcFinset_eq,
    arcInDeg_union_of_disjoint hrev.disjoint_rev, arcInDeg_reverseArcs, ← hbal v,
    arcInDeg_sdiff hrev.subset]

/-- A single valid cycle reversal preserves `IsLoopless`, `skeleton`, and `inDeg`. -/
theorem reversesCycle_skelIndegEquiv {G₁ G₂ : Digraph V}
    [d₁ : DecidableRel G₁.Adj] [d₂ : DecidableRel G₂.Adj]
    (hG₁ : IsLoopless G₁) (h : ReversesCycle G₁ G₂) : SkelIndegEquiv G₁ G₂ := by
  rcases reversesCycle_iff.mp h with ⟨inst₁, inst₂, c, hcyc, hrev⟩
  obtain rfl : inst₁ = d₁ := Subsingleton.elim _ _
  obtain rfl : inst₂ = d₂ := Subsingleton.elim _ _
  exact ⟨hG₁, isArcSetReversal_isLoopless hG₁ hrev,
    isArcSetReversal_skeleton_eq hG₁ hrev,
    isArcSetReversal_inDeg_eq hrev (cycleArcs_balanced hcyc.nodup)⟩

/-- Any sequence of valid cycle reversals preserves `SkelIndegEquiv`. -/
theorem cycleReversible_skelIndegEquiv {G₁ G₂ : Digraph V}
    [d₁ : DecidableRel G₁.Adj] [d₂ : DecidableRel G₂.Adj]
    (hG₁ : IsLoopless G₁) (h : CycleReversible G₁ G₂) : SkelIndegEquiv G₁ G₂ := by
  have haux : ∀ {H₁ H₂ : Digraph V}, CycleReversible H₁ H₂ → IsLoopless H₁ →
      ∀ (i₁ : DecidableRel H₁.Adj) (i₂ : DecidableRel H₂.Adj),
        @SkelIndegEquiv V _ _ H₁ H₂ i₁ i₂ := by
    intro H₁ H₂ hrev
    induction hrev with
    | refl =>
      intro hH₁ i₁ i₂
      obtain rfl : i₁ = i₂ := Subsingleton.elim _ _
      exact skelIndegEquiv_refl hH₁
    | @tail b c _ hbc ih =>
      intro hH₁ i₁ i₃
      classical
      have hb := ih hH₁ i₁ (Classical.decRel b.Adj)
      exact skelIndegEquiv_trans hb (@reversesCycle_skelIndegEquiv V _ _ b c
        (Classical.decRel b.Adj) i₃ hb.loopless₂ hbc)
  exact haux h hG₁ d₁ d₂

/-- Simultaneous reversal of pairwise edge-disjoint cycles preserves `SkelIndegEquiv`. -/
theorem reversesDisjointCycles_skelIndegEquiv {G₁ G₂ : Digraph V}
    [d₁ : DecidableRel G₁.Adj] [d₂ : DecidableRel G₂.Adj]
    (hG₁ : IsLoopless G₁) (h : ReversesDisjointCycles G₁ G₂) : SkelIndegEquiv G₁ G₂ := by
  rcases reversesDisjointCycles_iff.mp h with ⟨inst₁, inst₂, cs, hcycs, hpw, hrev⟩
  obtain rfl : inst₁ = d₁ := Subsingleton.elim _ _
  obtain rfl : inst₂ = d₂ := Subsingleton.elim _ _
  have hbal : IsBalancedArcSet (cs.foldr (fun c acc => (cycleArcs c).toFinset ∪ acc) ∅) :=
    foldr_balanced_of_pairwise (fun c hc => (hcycs c hc).nodup) hpw
  exact ⟨hG₁, isArcSetReversal_isLoopless hG₁ hrev,
    isArcSetReversal_skeleton_eq hG₁ hrev, isArcSetReversal_inDeg_eq hrev hbal⟩

/-- Sequential reversal of a list of pairwise edge-disjoint cycles inside an asymmetric reversal
set `R` (where no arc of `R` has its reverse already in `G₁`). -/
private theorem cycleReversible_of_asymmetric_cycles {G₁ G₂ : Digraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (cs : List (List V))
    (hcycs : ∀ c ∈ cs, IsDirectedCycle G₁ c)
    (hpw : cs.Pairwise (fun c₁ c₂ => Disjoint (cycleArcs c₁).toFinset (cycleArcs c₂).toFinset))
    (hasym : Disjoint (arcFinset G₁)
      (reverseArcs (cs.foldr (fun c acc => (cycleArcs c).toFinset ∪ acc) ∅)))
    (hrev : IsArcSetReversal G₁ G₂ (cs.foldr (fun c acc => (cycleArcs c).toFinset ∪ acc) ∅)) :
    CycleReversible G₁ G₂ := by
  classical
  induction cs generalizing G₁ with
  | nil =>
    have hEqArcs : arcFinset G₂ = arcFinset G₁ := by
      have h := hrev.arcFinset_eq
      simp only [List.foldr_nil, sdiff_empty] at h
      have hemp : reverseArcs (∅ : Finset (V × V)) = ∅ := by ext e; simp
      rw [hemp, union_empty] at h
      exact h
    have hEq : G₁ = G₂ := by
      rw [← Digraph.adj_inj]
      funext u v
      have := Finset.ext_iff.mp hEqArcs (u, v)
      simpa using this.symm
    subst hEq
    exact Relation.ReflTransGen.refl
  | cons c ds ih =>
    let C := (cycleArcs c).toFinset
    let D := ds.foldr (fun d acc => (cycleArcs d).toFinset ∪ acc) ∅
    have hCD : Disjoint C D := foldr_disjoint_of_pairwise hpw
    have hC_sub : C ⊆ arcFinset G₁ := subset_union_left.trans hrev.subset
    have hD_sub : D ⊆ arcFinset G₁ := subset_union_right.trans hrev.subset
    have hrev_union : reverseArcs (C ∪ D) = reverseArcs C ∪ reverseArcs D := by
      ext e; simp
    have hasym' : Disjoint (arcFinset G₁) (reverseArcs C ∪ reverseArcs D) := by
      simpa [List.foldr_cons, C, D, hrev_union] using hasym
    have hG1_disj_revC : Disjoint (arcFinset G₁) (reverseArcs C) :=
      hasym'.mono_right subset_union_left
    have hG1_disj_revD : Disjoint (arcFinset G₁) (reverseArcs D) :=
      hasym'.mono_right subset_union_right
    have hrevC_disj_revD : Disjoint (reverseArcs C) (reverseArcs D) := by
      rw [disjoint_left]
      intro e he1 he2
      exact disjoint_left.mp hCD (mem_reverseArcs.mp he1) (mem_reverseArcs.mp he2)
    let Gm : Digraph V :=
      { Adj := fun u v => (u, v) ∈ (arcFinset G₁ \ C) ∪ reverseArcs C }
    have hGm_arcs : arcFinset Gm = (arcFinset G₁ \ C) ∪ reverseArcs C := by
      ext ⟨u, v⟩; simp [Gm]
    have hstep : ReversesCycle G₁ Gm :=
      reversesCycle_iff.mpr ⟨inferInstance, inferInstance, c, hcycs c List.mem_cons_self,
        ⟨hC_sub, hG1_disj_revC.mono_left sdiff_subset, hGm_arcs⟩⟩
    have hD_sub_Gm : D ⊆ arcFinset Gm := by
      rw [hGm_arcs]
      intro e he
      exact mem_union_left _ (mem_sdiff.mpr ⟨hD_sub he, disjoint_right.mp hCD he⟩)
    have hds_cycs : ∀ d ∈ ds, IsDirectedCycle Gm d := by
      intro d hd
      have hd1 := hcycs d (List.mem_cons_of_mem c hd)
      refine ⟨hd1.two_le_length, hd1.nodup, fun e he => ?_⟩
      exact mem_arcFinset.mp (hD_sub_Gm (mem_foldr_union_of_mem hd (List.mem_toFinset.mpr he)))
    have hGm_disj_revD : Disjoint (arcFinset Gm) (reverseArcs D) := by
      rw [hGm_arcs, disjoint_union_left]
      exact ⟨hG1_disj_revD.mono_left sdiff_subset, hrevC_disj_revD⟩
    have hGm_to_G2 : IsArcSetReversal Gm G₂ D := by
      refine ⟨hD_sub_Gm, hGm_disj_revD.mono_left sdiff_subset, ?_⟩
      rw [hrev.arcFinset_eq, hGm_arcs]
      ext e
      simp only [List.foldr_cons, mem_union, mem_sdiff, mem_reverseArcs, C, D]
      have hnot_revC_in_D : ∀ x ∈ reverseArcs C, x ∉ D := fun x hx hxd =>
        disjoint_left.mp hG1_disj_revC (hD_sub hxd) hx
      constructor
      · rintro (⟨h1, h2⟩ | (h3 | h4))
        · exact .inl ⟨.inl ⟨h1, fun hc => h2 (.inl hc)⟩, fun hd => h2 (.inr hd)⟩
        · exact .inl ⟨.inr h3, hnot_revC_in_D e (mem_reverseArcs.mpr h3)⟩
        · exact .inr h4
      · rintro (⟨⟨h1, h2⟩ | h3, h4⟩ | h5)
        · exact .inl ⟨h1, by tauto⟩
        · exact .inr (.inl h3)
        · exact .inr (.inr h5)
    have htail : CycleReversible Gm G₂ :=
      ih hds_cycs (List.pairwise_cons.mp hpw).2 hGm_disj_revD hGm_to_G2
    exact Relation.ReflTransGen.head hstep htail

/-- Forward direction of Lemma 3.1(1) (`lem:main`): if `G₁ ~ G₂`, then the flipped arc set
`R = arcFinset G₁ \ arcFinset G₂` is asymmetric and balanced, so `G₂` is obtained from `G₁`
both by reversing a list of pairwise edge-disjoint directed cycles simultaneously and by
reversing them sequentially. -/
theorem skelIndegEquiv_imp_reverses {G₁ G₂ : Digraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : SkelIndegEquiv G₁ G₂) :
    ReversesDisjointCycles G₁ G₂ ∧ CycleReversible G₁ G₂ := by
  have hG₁ := h.loopless₁
  have hG₂ := h.loopless₂
  have hskel := h.skeleton_eq
  have hindeg := h.inDeg_eq
  let R : Finset (V × V) := arcFinset G₁ \ arcFinset G₂
  have hR_sub : R ⊆ arcFinset G₁ := sdiff_subset
  have hR_loop : ∀ e ∈ R, e.1 ≠ e.2 := by
    intro ⟨u, v⟩ he heq
    dsimp only at heq
    subst heq
    exact hG₁.irrefl u (mem_arcFinset.mp (hR_sub he))
  -- Step 1: every arc `(u, v) ∈ R` is asymmetric in `G₁` and reversed in `G₂`.
  have hR_asym : Disjoint (arcFinset G₁) (reverseArcs R) := by
    rw [disjoint_left]
    intro ⟨u, v⟩ h1 h2
    rw [mem_reverseArcs] at h2
    have hv1 : G₁.Adj v u := mem_arcFinset.mp (mem_sdiff.mp h2).1
    have hv2 : ¬ G₂.Adj v u := fun h' => (mem_sdiff.mp h2).2 (mem_arcFinset.mpr h')
    have hu1 : G₁.Adj u v := mem_arcFinset.mp h1
    have hmult := congrArg (fun S => S.mult u v) hskel
    rw [skeleton_mult_of_isLoopless G₁ hG₁ u v, skeleton_mult_of_isLoopless G₂ hG₂ u v] at hmult
    simp only [hu1, hv1, hv2, ↓reduceIte] at hmult
    split_ifs at hmult <;> omega
  have hrev_eq : arcFinset G₂ = (arcFinset G₁ \ R) ∪ reverseArcs R := by
    ext ⟨u, v⟩
    simp only [R, mem_union, mem_sdiff, mem_reverseArcs, mem_arcFinset]
    have hmult := congrArg (fun S => S.mult u v) hskel
    rw [skeleton_mult_of_isLoopless G₁ hG₁ u v, skeleton_mult_of_isLoopless G₂ hG₂ u v] at hmult
    by_cases ha1 : G₁.Adj u v <;> by_cases hb1 : G₁.Adj v u <;>
      by_cases ha2 : G₂.Adj u v <;> by_cases hb2 : G₂.Adj v u <;>
      simp_all
  -- Step 2: Equations (1)–(2) of `main.tex` show `R` is balanced (`arcOutDeg R v = arcInDeg R v`).
  have hR_bal : IsBalancedArcSet R := by
    intro v
    have h1 : inDeg G₂ v = arcInDeg (arcFinset G₁ \ R) v + arcOutDeg R v := by
      rw [← arcInDeg_arcFinset G₂ v, hrev_eq,
        arcInDeg_union_of_disjoint (hR_asym.mono_left sdiff_subset), arcInDeg_reverseArcs]
    have h2 : inDeg G₁ v = arcInDeg (arcFinset G₁ \ R) v + arcInDeg R v := by
      rw [← arcInDeg_arcFinset G₁ v, ← arcInDeg_sdiff hR_sub v]
    have h3 : inDeg G₁ v = inDeg G₂ v := congrFun hindeg v
    omega
  -- Step 3: decompose `R` into pairwise edge-disjoint directed simple cycles.
  obtain ⟨cs, hcs_cyc, hcs_pw, hcs_eq⟩ := balanced_arcFinset_decomp R hR_loop hR_bal
  have hcs_in_G1 : ∀ c ∈ cs, IsDirectedCycle G₁ c := by
    intro c hc
    obtain ⟨hlen, hnd⟩ := hcs_cyc c hc
    refine ⟨hlen, hnd, fun e he => ?_⟩
    have heR : e ∈ R := by
      rw [← hcs_eq]
      exact mem_foldr_union_of_mem hc (List.mem_toFinset.mpr he)
    exact mem_arcFinset.mp (hR_sub heR)
  have hrev_cs : IsArcSetReversal G₁ G₂
      (cs.foldr (fun c acc => (cycleArcs c).toFinset ∪ acc) ∅) := by
    rw [hcs_eq]
    exact ⟨hR_sub, hR_asym.mono_left sdiff_subset, hrev_eq⟩
  have hasym_cs : Disjoint (arcFinset G₁)
      (reverseArcs (cs.foldr (fun c acc => (cycleArcs c).toFinset ∪ acc) ∅)) := by
    rwa [hcs_eq]
  exact ⟨reversesDisjointCycles_iff.mpr ⟨inferInstance, inferInstance, cs, hcs_in_G1, hcs_pw,
    hrev_cs⟩, cycleReversible_of_asymmetric_cycles cs hcs_in_G1 hcs_pw hasym_cs hrev_cs⟩

/-- **Lemma 3.1(1)** (`lem:main`, edge-disjoint formulation) and **Remark 3.3**:
Two loopless digraphs `G₁, G₂` have the same skeleton and indegree sequence iff `G₂` is obtained
from `G₁` by reversing a collection of pairwise edge-disjoint simple directed cycles in `G₁`. -/
theorem skelIndegEquiv_iff_reversesDisjointCycles {G₁ G₂ : Digraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (hG₁ : IsLoopless G₁) :
    SkelIndegEquiv G₁ G₂ ↔ ReversesDisjointCycles G₁ G₂ :=
  ⟨fun h => (skelIndegEquiv_imp_reverses h).1, reversesDisjointCycles_skelIndegEquiv hG₁⟩

/-- **Lemma 3.1(1)** (`lem:main`, sequential formulation):
Two loopless digraphs `G₁, G₂` have the same skeleton and indegree sequence iff `G₂` is obtained
from `G₁` by reversing a finite sequence of (possibly overlapping) simple directed cycles. -/
theorem skelIndegEquiv_iff_cycleReversible {G₁ G₂ : Digraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (hG₁ : IsLoopless G₁) :
    SkelIndegEquiv G₁ G₂ ↔ CycleReversible G₁ G₂ :=
  ⟨fun h => (skelIndegEquiv_imp_reverses h).2, cycleReversible_skelIndegEquiv hG₁⟩

/-- **Remark 3.3** (L485–487): Reversing arbitrary (possibly overlapping) cycles is
equivalent to reversing pairwise edge-disjoint cycles. -/
theorem cycleReversible_iff_reversesDisjointCycles {G₁ G₂ : Digraph V}
    (hG₁ : IsLoopless G₁) :
    CycleReversible G₁ G₂ ↔ ReversesDisjointCycles G₁ G₂ := by
  classical
  rw [← skelIndegEquiv_iff_cycleReversible hG₁, skelIndegEquiv_iff_reversesDisjointCycles hG₁]

/-- **Corollary 3.2** (`cor:maincombnec`) and combinatorial half of **Theorem 1.2**
(`thm:gendig-comb`): a digraph problem `P` on loopless digraphs is completely determined by
the skeleton and indegree sequence iff `P` is invariant under cycle reversal. -/
theorem determinedBySkelIndeg_iff_cycleReversalInvariant {β : Type*} [Nonempty β]
    (P : Digraph V → β) :
    (∃ f : Skeleton V → (V → ℕ) → β,
      ∀ (G : Digraph V) [DecidableRel G.Adj], IsLoopless G → P G = f (skeleton G) (inDeg G)) ↔
      IsCycleReversalInvariant P := by
  classical
  constructor
  · rintro ⟨f, hf⟩
    rw [isCycleReversalInvariant_iff]
    intro G₁ G₂ hG₁ hG₂ hrev
    have heq := reversesCycle_skelIndegEquiv hG₁ hrev
    rw [hf G₁ hG₁, hf G₂ hG₂, heq.skeleton_eq, heq.inDeg_eq]
  · intro hinv
    have hclosed : ∀ ⦃G₁ G₂ : Digraph V⦄, IsLoopless G₁ → ReversesCycle G₁ G₂ → IsLoopless G₂ :=
      fun _ _ hG₁ hrev => (reversesCycle_skelIndegEquiv hG₁ hrev).loopless₂
    refine ⟨fun S d =>
      if hne : (EquivClass S d).Nonempty then P hne.choose else Classical.arbitrary β, ?_⟩
    intro G inst hG
    have hmem : G ∈ EquivClass (skeleton G) (inDeg G) :=
      (mem_equivClass_iff _ _ G).mpr ⟨hG, rfl, rfl⟩
    have hne : (EquivClass (skeleton G) (inDeg G)).Nonempty := ⟨G, hmem⟩
    simp only [hne, ↓reduceDIte]
    have hchoose : hne.choose ∈ EquivClass (skeleton G) (inDeg G) := hne.choose_spec
    have hch_eq := (mem_equivClass_iff (skeleton G) (inDeg G) hne.choose).mp hchoose
    have hequiv : SkelIndegEquiv G hne.choose :=
      ⟨hG, hch_eq.1, hch_eq.2.1.symm, hch_eq.2.2.symm⟩
    have hcrev : CycleReversible G hne.choose := (skelIndegEquiv_iff_cycleReversible hG).mp hequiv
    exact hinv.of_cycleReversible hclosed hG hcrev

/-- **Corollary 3.4** (`cor:cut-invariance`, direct linear-system proof via Equations (6)–(7)):
All digraphs in the same equivalence class `G[S, d]` have identical cut profiles. -/
theorem cutProfile_eq_of_skelIndegEquiv {G₁ G₂ : Digraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : SkelIndegEquiv G₁ G₂) :
    cutProfile G₁ = cutProfile G₂ := by
  have hG₁ := h.loopless₁
  have hG₂ := h.loopless₂
  have hskel := h.skeleton_eq
  have hindeg := h.inDeg_eq
  funext U
  have hsum1 := outCut_add_inCut G₁ hG₁ U
  have hsum2 := outCut_add_inCut G₂ hG₂ U
  have hdiff1 := outCut_sub_inCut G₁ U
  have hdiff2 := outCut_sub_inCut G₂ U
  have houtdeg : outDeg G₁ = outDeg G₂ := by
    funext v
    have hd1 := inDeg_add_outDeg_eq_skeleton_deg G₁ hG₁ v
    have hd2 := inDeg_add_outDeg_eq_skeleton_deg G₂ hG₂ v
    have hi := congrFun hindeg v
    have hs := congrArg (fun S => S.deg v) hskel
    omega
  rw [hskel] at hsum1
  rw [hindeg, houtdeg] at hdiff1
  rw [cutProfile_apply, cutProfile_apply]
  have hsum_eq : (outCut G₁ U : ℤ) + (inCut G₁ U : ℤ) = (outCut G₂ U : ℤ) + (inCut G₂ U : ℤ) := by
    exact_mod_cast hsum1.trans hsum2.symm
  have hdiff_eq : (outCut G₁ U : ℤ) - (inCut G₁ U : ℤ) = (outCut G₂ U : ℤ) - (inCut G₂ U : ℤ) :=
    hdiff1.trans hdiff2.symm
  omega

/-- Equivalent statement of **Corollary 3.4** (`cor:cut-invariance`) for any two digraphs
belonging to `EquivClass S d`. -/
theorem cutProfile_eq_of_mem_equivClass {S : Skeleton V} {d : V → ℕ}
    {G₁ G₂ : Digraph V} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (h₁ : G₁ ∈ EquivClass S d) (h₂ : G₂ ∈ EquivClass S d) :
    cutProfile G₁ = cutProfile G₂ := by
  have hm1 := (mem_equivClass_iff S d G₁).mp h₁
  have hm2 := (mem_equivClass_iff S d G₂).mp h₂
  exact cutProfile_eq_of_skelIndegEquiv ⟨hm1.1, hm2.1, hm1.2.1.trans hm2.2.1.symm,
    hm1.2.2.trans hm2.2.2.symm⟩

/-- **Corollary 4.1** (`cor:tour-indeg`, edge-disjoint formulation):
Two tournaments have the same score (indegree) sequence iff one is obtained from the other by
reversing a set of pairwise edge-disjoint directed cycles. -/
theorem tournament_inDeg_eq_iff_reversesDisjointCycles {T₁ T₂ : Digraph V}
    [DecidableRel T₁.Adj] [DecidableRel T₂.Adj] (hT₁ : IsTournament T₁) (hT₂ : IsTournament T₂) :
    inDeg T₁ = inDeg T₂ ↔ ReversesDisjointCycles T₁ T₂ := by
  have hs1 := (isTournament_iff_skeleton_eq_complete T₁).mp hT₁
  have hs2 := (isTournament_iff_skeleton_eq_complete T₂).mp hT₂
  rw [← skelIndegEquiv_iff_reversesDisjointCycles hT₁.loopless]
  constructor
  · intro hind
    exact ⟨hs1.1, hs2.1, hs1.2.trans hs2.2.symm, hind⟩
  · intro heq
    exact heq.inDeg_eq

/-- **Corollary 4.1** (`cor:tour-indeg`, sequential formulation):
Two tournaments have the same score sequence iff one is obtained from the other by reversing a
finite sequence of directed cycles. -/
theorem tournament_inDeg_eq_iff_cycleReversible {T₁ T₂ : Digraph V}
    [DecidableRel T₁.Adj] [DecidableRel T₂.Adj] (hT₁ : IsTournament T₁) (hT₂ : IsTournament T₂) :
    inDeg T₁ = inDeg T₂ ↔ CycleReversible T₁ T₂ := by
  rw [tournament_inDeg_eq_iff_reversesDisjointCycles hT₁ hT₂,
    ← cycleReversible_iff_reversesDisjointCycles hT₁.loopless]

/-- Combinatorial half of **Theorem 1.1** (`thm:tour-comb`):
A tournament problem `P` is determined by the score (indegree) sequence iff `P` is invariant
under cycle reversal on tournaments. -/
theorem tournament_determinedByInDeg_iff_cycleReversalInvariant {β : Type*} [Nonempty β]
    (P : Digraph V → β) :
    (∃ f : (V → ℕ) → β,
      ∀ (T : Digraph V) [DecidableRel T.Adj], IsTournament T → P T = f (inDeg T)) ↔
      IsCycleReversalInvariantOn {T | IsTournament T} P := by
  classical
  have hclosed :
      ∀ ⦃T₁ T₂ : Digraph V⦄, IsTournament T₁ → ReversesCycle T₁ T₂ → IsTournament T₂ := by
    intro T₁ T₂ hT₁ hrev
    have heq := reversesCycle_skelIndegEquiv hT₁.loopless hrev
    have hs1 := ((isTournament_iff_skeleton_eq_complete T₁).mp hT₁).2
    exact (isTournament_iff_skeleton_eq_complete T₂).mpr
      ⟨heq.loopless₂, heq.skeleton_eq.symm.trans hs1⟩
  constructor
  · rintro ⟨f, hf⟩
    rw [isCycleReversalInvariantOn_iff]
    intro T₁ T₂ hT₁ hT₂ hrev
    have heq := reversesCycle_skelIndegEquiv hT₁.loopless hrev
    rw [hf T₁ hT₁, hf T₂ hT₂, heq.inDeg_eq]
  · intro hinv
    refine ⟨fun d =>
      if hne : (EquivClass (completeSkeleton V) d).Nonempty then P hne.choose
      else Classical.arbitrary β, ?_⟩
    intro T inst hT
    have hskel := ((isTournament_iff_skeleton_eq_complete T).mp hT).2
    have hmem : T ∈ EquivClass (completeSkeleton V) (inDeg T) :=
      (mem_equivClass_iff _ _ T).mpr ⟨hT.loopless, hskel, rfl⟩
    have hne : (EquivClass (completeSkeleton V) (inDeg T)).Nonempty := ⟨T, hmem⟩
    simp only [hne, ↓reduceDIte]
    have hch := (mem_equivClass_iff _ _ hne.choose).mp hne.choose_spec
    have hT' : IsTournament hne.choose :=
      (isTournament_iff_skeleton_eq_complete hne.choose).mpr ⟨hch.1, hch.2.1⟩
    have hcrev : CycleReversible T hne.choose :=
      (tournament_inDeg_eq_iff_cycleReversible hT hT').mp hch.2.2.symm
    exact hinv.of_cycleReversible hclosed hT hcrev

end MainCharacterization

attribute [nolint defsWithUnderscore] IsBalancedArcSet arcInDeg arcOutDeg

end Papers.arxiv_2607_15260
