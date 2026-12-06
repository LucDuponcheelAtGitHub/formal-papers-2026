module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Lauerbach, Konstanty
   Junosza-Szaniawski, Marie Diana Sieper, Alexander Wolff, "The Parameterized Complexity of
   Coloring Mixed Graphs", arXiv:2604.15274, https://arxiv.org/abs/2604.15274. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2604_15274.HardnessBinarySCS
public import Papers.arxiv_2604_15274.ParametersCliqueWidth

import CslibFrontier.Computability.Complexity.NatCodec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD

/-!
# Split-Path Reduction from `BinarySCS` to `MixedColoring` (`arXiv:2604.15274`)

This module defines `scsSplitGraph` and `scsToMixedColoring` (`paper.tex:820–857, 1396–1440`),
proves correctness (`scsToMixedColoring_mem_iff`), constant maxrank (`maxrank ≤ 1`), and
polynomial-time computability under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2604_15274

open Cslib.Complexity PaperLib Turing.MultiTapeTM ComputableInPolyTime
open scoped List


/-! ### 1. Reduction Construction (`BinarySCS → MixedColoring`) -/

private def scsCwPairCodec : NatCodec (ℕ × ℕ) :=
  NatCodec.nat.pair NatCodec.nat

/-- Incoming sibling vertex `v_{a, i}^-` for the `i`-th character of the `a`-th string. -/
def scsInVert (a i : ℕ) : ℕ := 3 * Nat.pair a i

/-- Outgoing sibling vertex `v_{a, i}^+` for the `i`-th character of the `a`-th string. -/
def scsOutVert (a i : ℕ) : ℕ := 3 * Nat.pair a i + 1

/-- The `r`-th vertex of the `(k - 1)`-clique between siblings `v_{a, i}^-` and `v_{a, i}^+`. -/
def scsClqVert (a i r : ℕ) : ℕ := 3 * Nat.pair (Nat.pair a i) r + 2

theorem scsInVert_injective {a₁ i₁ a₂ i₂ : ℕ}
    (h : scsInVert a₁ i₁ = scsInVert a₂ i₂) : a₁ = a₂ ∧ i₁ = i₂ := by
  unfold scsInVert at h
  exact Nat.pair_eq_pair.mp (by omega)

theorem scsOutVert_injective {a₁ i₁ a₂ i₂ : ℕ}
    (h : scsOutVert a₁ i₁ = scsOutVert a₂ i₂) : a₁ = a₂ ∧ i₁ = i₂ := by
  unfold scsOutVert at h
  exact Nat.pair_eq_pair.mp (by omega)

theorem scsClqVert_injective {a₁ i₁ r₁ a₂ i₂ r₂ : ℕ}
    (h : scsClqVert a₁ i₁ r₁ = scsClqVert a₂ i₂ r₂) : a₁ = a₂ ∧ i₁ = i₂ ∧ r₁ = r₂ := by
  unfold scsClqVert at h
  have hp := Nat.pair_eq_pair.mp (by omega : Nat.pair (Nat.pair a₁ i₁) r₁ =
    Nat.pair (Nat.pair a₂ i₂) r₂)
  have hp' := Nat.pair_eq_pair.mp hp.1
  exact ⟨hp'.1, hp'.2, hp.2⟩

theorem scsInVert_ne_out (a₁ i₁ a₂ i₂ : ℕ) : scsInVert a₁ i₁ ≠ scsOutVert a₂ i₂ := by
  unfold scsInVert scsOutVert; omega

theorem scsInVert_ne_clq (a₁ i₁ a₂ i₂ r : ℕ) : scsInVert a₁ i₁ ≠ scsClqVert a₂ i₂ r := by
  unfold scsInVert scsClqVert; omega

theorem scsOutVert_ne_clq (a₁ i₁ a₂ i₂ r : ℕ) : scsOutVert a₁ i₁ ≠ scsClqVert a₂ i₂ r := by
  unfold scsOutVert scsClqVert; omega

/-- Caps a binary-encoded natural number `val` at unary threshold `cap`. -/
def scsCwCap (cap val : ℕ) : ℕ :=
  Cslib.BitString.boundedBinaryValue cap (encNat val).reverse

theorem scsCwCap_eq (cap val : ℕ) : scsCwCap cap val = min cap val := by
  simp [scsCwCap, Cslib.BitString.boundedBinaryValue_eq,
    Cslib.BitString.binaryValue_reverse_bits, encNat_apply]

/-- Core split-path graph constructed from a list of nonempty binary strings `S` and budget `k`
(`paper.tex:1396–1440`). -/
def scsSplitGraph (S : List (List Bool)) (k : ℕ) : MixedGraphInstance :=
  let m := S.length
  let verts : List ℕ := (List.range m).flatMap fun a ↦
    (List.range (S.getD a []).length).flatMap fun i ↦
      scsInVert a i :: scsOutVert a i ::
        ((List.range (k - 1)).map fun r ↦ scsClqVert a i r)
  let clqEdges : List (ℕ × ℕ) := (List.range m).flatMap fun a ↦
    (List.range (S.getD a []).length).flatMap fun i ↦
      ((List.range (k - 1)).flatMap fun r ↦
        [(scsInVert a i, scsClqVert a i r), (scsOutVert a i, scsClqVert a i r)]) ++
      ((List.range (k - 1)).flatMap fun r₁ ↦
        ((List.range (k - 1)).filter fun r₂ ↦ decide (r₁ < r₂)).map fun r₂ ↦
          (scsClqVert a i r₁, scsClqVert a i r₂))
  let crossEdges : List (ℕ × ℕ) := (List.range m).flatMap fun a ↦
    ((List.range m).filter fun b ↦ decide (a < b)).flatMap fun b ↦
      (List.range (S.getD a []).length).flatMap fun i ↦
        ((List.range (S.getD b []).length).filter fun j ↦
          decide ((S.getD a []).getD i false ≠ (S.getD b []).getD j false)).flatMap fun j ↦
          [(scsInVert a i, scsInVert b j), (scsInVert a i, scsOutVert b j),
           (scsOutVert a i, scsInVert b j), (scsOutVert a i, scsOutVert b j)]
  let arcs : List (ℕ × ℕ) := (List.range m).flatMap fun a ↦
    (List.range ((S.getD a []).length - 1)).map fun i ↦
      (scsOutVert a i, scsInVert a (i + 1))
  ⟨verts, clqEdges ++ crossEdges, arcs⟩

/-- Polynomial-time reduction from `BinarySCS` to `MixedColoring` (`paper.tex:820–857, 1396–1457`),
producing instances with `maxrank ≤ 1` and `mcw ≤ 6`. -/
def scsToMixedColoring (x : BinarySCSInstance) : MixedColoringInstance :=
  let S := x.strings.filter fun s ↦ !s.isEmpty
  let totLen := S.flatten.length
  let k := scsCwCap (totLen + 1) x.budget
  if decide (totLen ≤ k) then
    ⟨⟨[], [], []⟩, 0⟩
  else if k == 0 then
    ⟨⟨[0], [], []⟩, 0⟩
  else
    ⟨scsSplitGraph S k, k⟩

/-! ### 2. Structural Characterizations and `maxrank ≤ 1` -/

theorem mem_scsSplitGraph_verts_iff (S : List (List Bool)) (k z : ℕ) :
    z ∈ (scsSplitGraph S k).vertices ↔
      (∃ a < S.length, ∃ i < (S.getD a []).length, z = scsInVert a i) ∨
      (∃ a < S.length, ∃ i < (S.getD a []).length, z = scsOutVert a i) ∨
      (∃ a < S.length, ∃ i < (S.getD a []).length, ∃ r < k - 1, z = scsClqVert a i r) := by
  simp only [scsSplitGraph, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_map]
  constructor
  · rintro ⟨a, ha, i, hi, rfl | rfl | ⟨r, hr, rfl⟩⟩
    · exact Or.inl ⟨a, ha, i, hi, rfl⟩
    · exact Or.inr (Or.inl ⟨a, ha, i, hi, rfl⟩)
    · exact Or.inr (Or.inr ⟨a, ha, i, hi, r, hr, rfl⟩)
  · rintro (⟨a, ha, i, hi, rfl⟩ | ⟨a, ha, i, hi, rfl⟩ | ⟨a, ha, i, hi, r, hr, rfl⟩)
    · exact ⟨a, ha, i, hi, Or.inl rfl⟩
    · exact ⟨a, ha, i, hi, Or.inr (Or.inl rfl)⟩
    · exact ⟨a, ha, i, hi, Or.inr (Or.inr ⟨r, hr, rfl⟩)⟩

theorem mem_scsSplitGraph_arcs_iff (S : List (List Bool)) (k : ℕ) (u v : ℕ) :
    (u, v) ∈ (scsSplitGraph S k).arcs ↔
      ∃ a < S.length, ∃ i, i + 1 < (S.getD a []).length ∧
        u = scsOutVert a i ∧ v = scsInVert a (i + 1) := by
  simp only [scsSplitGraph, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, i, hi, rfl, rfl⟩
    exact ⟨a, ha, i, by omega, rfl, rfl⟩
  · rintro ⟨a, ha, i, hi, rfl, rfl⟩
    exact ⟨a, ha, i, by omega, rfl, rfl⟩

private theorem scsSplitGraph_edge_not_arc (S : List (List Bool)) (k : ℕ) (u v : ℕ)
    (he : (u, v) ∈ (scsSplitGraph S k).edges) :
    (u, v) ∉ (scsSplitGraph S k).arcs ∧ (v, u) ∉ (scsSplitGraph S k).arcs := by
  have h1 : ∀ a b, (a, b) ∈ (scsSplitGraph S k).edges →
      (a, b) ∈ (scsSplitGraph S k).arcs → False := by
    intro a b he' ha'
    obtain ⟨a₀, _, i₀, _, rfl, rfl⟩ := (mem_scsSplitGraph_arcs_iff S k a b).mp ha'
    simp only [scsSplitGraph, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false, List.mem_map, List.mem_filter, decide_eq_true_eq,
      Prod.mk.injEq] at he'
    rcases he' with ⟨_, _, _, _, ⟨r, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨r₁, _, r₂, _, h1, _⟩⟩ |
        ⟨a₁, _, b₁, ⟨_, hab⟩, _, _, _, _,
          ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, h2⟩ | ⟨_, h2⟩⟩
    · exact scsInVert_ne_out _ _ _ _ h1.symm
    · exact scsInVert_ne_clq _ _ _ _ _ h2
    · exact scsOutVert_ne_clq _ _ _ _ _ h1.symm
    · exact scsInVert_ne_out _ _ _ _ h1.symm
    · exact scsInVert_ne_out _ _ _ _ h2
    · have ha_eq := (scsOutVert_injective h1).1
      have hb_eq := (scsInVert_injective h2).1
      omega
    · exact scsInVert_ne_out _ _ _ _ h2
  have h2 : ∀ a b, (a, b) ∈ (scsSplitGraph S k).edges →
      (b, a) ∈ (scsSplitGraph S k).arcs → False := by
    intro a b he' ha'
    obtain ⟨a₀, _, i₀, _, rfl, rfl⟩ := (mem_scsSplitGraph_arcs_iff S k b a).mp ha'
    simp only [scsSplitGraph, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false, List.mem_map, List.mem_filter, decide_eq_true_eq,
      Prod.mk.injEq] at he'
    rcases he' with ⟨_, _, _, _, ⟨r, _, ⟨_, h2⟩ | ⟨_, h2⟩⟩ | ⟨r₁, _, r₂, _, h1, _⟩⟩ |
        ⟨a₁, _, b₁, ⟨_, hab⟩, _, _, _, _,
          ⟨_, h2⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩⟩
    · exact scsOutVert_ne_clq _ _ _ _ _ h2
    · exact scsOutVert_ne_clq _ _ _ _ _ h2
    · exact scsInVert_ne_clq _ _ _ _ _ h1.symm
    · exact scsInVert_ne_out _ _ _ _ h2.symm
    · have ha_eq := (scsInVert_injective h1).1
      have hb_eq := (scsOutVert_injective h2).1
      omega
    · exact scsInVert_ne_out _ _ _ _ h1
    · exact scsInVert_ne_out _ _ _ _ h1
  exact ⟨h1 u v he, h2 u v he⟩

theorem scsSplitGraph_toMixedGraph_edge_iff (S : List (List Bool)) (k : ℕ)
    (u v : {z // z ∈ (scsSplitGraph S k).vertices}) :
    (scsSplitGraph S k).toMixedGraph.Edge u v ↔
      u ≠ v ∧ ((u.1, v.1) ∈ (scsSplitGraph S k).edges ∨
        (v.1, u.1) ∈ (scsSplitGraph S k).edges) := by
  rw [MixedGraphInstance.toMixedGraph_edge_iff]
  constructor
  · rintro ⟨hne, he, _, _⟩; exact ⟨hne, he⟩
  · rintro ⟨hne, h1 | h2⟩
    · obtain ⟨ha1, ha2⟩ := scsSplitGraph_edge_not_arc S k u.1 v.1 h1
      exact ⟨hne, Or.inl h1, ha1, ha2⟩
    · obtain ⟨ha1, ha2⟩ := scsSplitGraph_edge_not_arc S k v.1 u.1 h2
      exact ⟨hne, Or.inr h2, ha2, ha1⟩

private theorem scsSplitGraph_no_arc_chain (S : List (List Bool)) (k : ℕ)
    {u v w : {z // z ∈ (scsSplitGraph S k).vertices}}
    (h1 : (scsSplitGraph S k).toMixedGraph.Arc u v)
    (h2 : (scsSplitGraph S k).toMixedGraph.Arc v w) : False := by
  obtain ⟨_, _, _, _, _, hv1⟩ :=
    (mem_scsSplitGraph_arcs_iff S k u.1 v.1).mp
      ((MixedGraphInstance.toMixedGraph_arc_iff ..).mp h1).2
  obtain ⟨_, _, _, _, hv2, _⟩ :=
    (mem_scsSplitGraph_arcs_iff S k v.1 w.1).mp
      ((MixedGraphInstance.toMixedGraph_arc_iff ..).mp h2).2
  exact scsInVert_ne_out _ _ _ _ (hv1.symm.trans hv2)

private theorem scsSplitGraph_maxrank_le_one (S : List (List Bool)) (k : ℕ) :
    (scsSplitGraph S k).toMixedGraph.maxrank ≤ 1 := by
  let G := (scsSplitGraph S k).toMixedGraph
  have hwalk_le : ∀ {u v : {z // z ∈ (scsSplitGraph S k).vertices}} (p : G.DirWalk u v),
      p.length ≤ 1 := by
    intro u v p
    cases p with
    | nil => exact Nat.zero_le 1
    | cons h1 q =>
      cases q with
      | nil => exact le_rfl
      | cons h2 _ => exact (scsSplitGraph_no_arc_chain S k h1 h2).elim
  exact csSup_le' fun ℓ ⟨_, _, p, _, hlen⟩ ↦ hlen ▸ hwalk_le p

theorem maxrankInstParam_scsToMixedColoring_le (x : BinarySCSInstance) :
    maxrankInstParam (scsToMixedColoring x) ≤ 1 := by
  set S := x.strings.filter fun s ↦ !s.isEmpty
  set totLen := S.flatten.length
  set k := scsCwCap (totLen + 1) x.budget
  by_cases h1 : totLen ≤ k
  · have hout : scsToMixedColoring x = ⟨⟨[], [], []⟩, 0⟩ := by
      unfold scsToMixedColoring; dsimp only
      change (if decide (totLen ≤ k) = true then _ else _) = _
      simp only [decide_eq_true_eq, h1, ↓reduceIte]
    rw [hout, maxrankInstParam_eq]
    exact csSup_le' fun _ ⟨u, _, _, _, _⟩ ↦ (List.not_mem_nil u.2).elim
  · by_cases h2 : k = 0
    · have hout : scsToMixedColoring x = ⟨⟨[0], [], []⟩, 0⟩ := by
        unfold scsToMixedColoring; dsimp only
        change (if decide (totLen ≤ k) = true then _ else if (k == 0) = true then _ else _) = _
        simp only [decide_eq_true_eq, h1, ↓reduceIte]
        simp only [beq_iff_eq, h2, ↓reduceIte]
      rw [hout, maxrankInstParam_eq]
      have hno : ∀ u v : {z // z ∈ ([0] : List ℕ)},
          ¬ (⟨[0], [], []⟩ : MixedGraphInstance).toMixedGraph.Arc u v :=
        fun _ _ h ↦ List.not_mem_nil ((MixedGraphInstance.toMixedGraph_arc_iff ..).mp h).2
      refine csSup_le' fun ℓ ⟨_, _, p, _, hlen⟩ ↦ ?_
      rw [← hlen]
      cases p with
      | nil => exact Nat.zero_le 1
      | cons h _ => exact (hno _ _ h).elim
    · have hout : scsToMixedColoring x = ⟨scsSplitGraph S k, k⟩ := by
        unfold scsToMixedColoring; dsimp only
        change (if decide (totLen ≤ k) = true then _ else if (k == 0) = true then _ else _) = _
        simp only [decide_eq_true_eq, h1, ↓reduceIte]
        simp only [beq_iff_eq, h2, ↓reduceIte]
        rfl
      rw [hout]; exact scsSplitGraph_maxrank_le_one S k

/-! ### 3. Correctness of the `BinarySCS → MixedColoring` Reduction -/

private theorem sublist_iff_exists_strictMono {α : Type*} (s w : List α) :
    s <+ w ↔ ∃ f : Fin s.length → Fin w.length, StrictMono f ∧
      ∀ i : Fin s.length, w[f i] = s[i] := by
  constructor
  · intro h
    induction h with
    | slnil => exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    | cons a _ ih =>
      obtain ⟨f, hmono, heq⟩ := ih
      refine ⟨fun i ↦ (f i).succ, fun i j hij ↦ Fin.succ_lt_succ_iff.mpr (hmono hij), fun i ↦ ?_⟩
      simpa using heq i
    | cons_cons a _ ih =>
      obtain ⟨f, hmono, heq⟩ := ih
      refine ⟨Fin.cases 0 (fun i ↦ (f i).succ), ?_, ?_⟩
      · intro i j
        refine Fin.cases ?_ (fun i' ↦ ?_) i
        · refine Fin.cases (fun h ↦ (lt_irrefl _ h).elim) (fun j' _ ↦ Fin.succ_pos _) j
        · refine Fin.cases (fun h ↦ (Nat.not_lt_zero _ h).elim) (fun j' h ↦ ?_) j
          exact Fin.succ_lt_succ_iff.mpr (hmono (Fin.succ_lt_succ_iff.mp h))
      · intro i
        refine Fin.cases rfl (fun i' ↦ ?_) i
        simpa using heq i'
  · rintro ⟨f, hmono, heq⟩
    have haux : ∀ (s w : List α) (f : Fin s.length → Fin w.length),
        StrictMono f → (∀ i, w[f i] = s[i]) → s <+ w := by
      intro s w
      induction w generalizing s with
      | nil =>
        intro f _ _
        cases s with
        | nil => exact List.Sublist.slnil
        | cons _ _ => exact Fin.elim0 (f 0)
      | cons b ws ih =>
        intro f hmono heq
        cases s with
        | nil => exact List.nil_sublist _
        | cons a ss =>
          by_cases hf0 : (f 0).1 = 0
          · have ha_eq : b = a := by
              have h0 := heq 0
              have : (f 0) = (0 : Fin (ws.length + 1)) := Fin.ext hf0
              simpa [this] using h0
            subst ha_eq
            have hf_pos : ∀ i : Fin ss.length, 0 < (f i.succ).1 := fun i ↦ by
              have := hmono (Fin.succ_pos i); omega
            let g : Fin ss.length → Fin ws.length := fun i ↦
              ⟨(f i.succ).1 - 1, by
                have hlt := (f i.succ).2; simp only [List.length_cons] at hlt
                have := hf_pos i; omega⟩
            refine List.Sublist.cons_cons b (ih ss g ?_ ?_)
            · intro i j hij
              have hlt := hmono (Fin.succ_lt_succ_iff.mpr hij)
              have hi := hf_pos i; have hj := hf_pos j
              exact Fin.lt_def.mpr (by dsimp [g]; omega)
            · intro i
              have hi := heq i.succ
              have hp := hf_pos i
              have hidx : (f i.succ).1 = (g i).1 + 1 := by dsimp [g]; omega
              simpa [hidx] using hi
          · have hf_pos : ∀ i : Fin (a :: ss).length, 0 < (f i).1 := fun i ↦ by
              by_cases hi0 : i = 0
              · subst hi0; omega
              · have := hmono (show (0 : Fin (a :: ss).length) < i from
                  Fin.pos_iff_ne_zero.mpr hi0); omega
            let g : Fin (a :: ss).length → Fin ws.length := fun i ↦
              ⟨(f i).1 - 1, by
                have hlt := (f i).2; simp only [List.length_cons] at hlt
                have := hf_pos i; omega⟩
            refine List.Sublist.cons b (ih (a :: ss) g ?_ ?_)
            · intro i j hij
              have hlt := hmono hij
              have hi := hf_pos i; have hj := hf_pos j
              exact Fin.lt_def.mpr (by dsimp [g]; omega)
            · intro i
              have hi := heq i
              have hp := hf_pos i
              have hidx : (f i).1 = (g i).1 + 1 := by dsimp [g]; omega
              simpa [hidx] using hi
    exact haux s w f hmono heq

private theorem scsSplitGraph_colorable_iff (S : List (List Bool)) (k : ℕ) (hk : 0 < k) :
    (scsSplitGraph S k).toMixedGraph.Colorable k ↔
      ∃ w : List Bool, w.length ≤ k ∧ ∀ s ∈ S, s <+ w := by
  classical
  constructor
  · rintro ⟨c⟩
    have hmem_in : ∀ a (ha : a < S.length) i (hi : i < (S.getD a []).length),
        scsInVert a i ∈ (scsSplitGraph S k).vertices := fun a ha i hi ↦
      (mem_scsSplitGraph_verts_iff S k _).mpr (Or.inl ⟨a, ha, i, hi, rfl⟩)
    have hmem_out : ∀ a (ha : a < S.length) i (hi : i < (S.getD a []).length),
        scsOutVert a i ∈ (scsSplitGraph S k).vertices := fun a ha i hi ↦
      (mem_scsSplitGraph_verts_iff S k _).mpr (Or.inr (Or.inl ⟨a, ha, i, hi, rfl⟩))
    have hmem_clq : ∀ a (ha : a < S.length) i (hi : i < (S.getD a []).length)
        r (hr : r < k - 1), scsClqVert a i r ∈ (scsSplitGraph S k).vertices := fun a ha i hi r hr ↦
      (mem_scsSplitGraph_verts_iff S k _).mpr (Or.inr (Or.inr ⟨a, ha, i, hi, r, hr, rfl⟩))
    -- Siblings `inVert a i` and `outVert a i` MUST receive the same color!
    have hsib_eq : ∀ a (ha : a < S.length) i (hi : i < (S.getD a []).length),
        c.color ⟨scsInVert a i, hmem_in a ha i hi⟩ =
          c.color ⟨scsOutVert a i, hmem_out a ha i hi⟩ := by
      intro a ha i hi
      let clqCols : Finset (Fin k) :=
        (Finset.univ : Finset (Fin (k - 1))).image fun r ↦
          c.color ⟨scsClqVert a i r.1, hmem_clq a ha i hi r.1 r.2⟩
      have hclq_inj : Set.InjOn (fun r : Fin (k - 1) ↦
          c.color ⟨scsClqVert a i r.1, hmem_clq a ha i hi r.1 r.2⟩) Set.univ := by
        intro r₁ _ r₂ _ heq
        by_contra hne
        have hlt_or : r₁.1 < r₂.1 ∨ r₂.1 < r₁.1 := Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
        have hedge : (scsSplitGraph S k).toMixedGraph.Edge
            ⟨scsClqVert a i r₁.1, hmem_clq a ha i hi r₁.1 r₁.2⟩
            ⟨scsClqVert a i r₂.1, hmem_clq a ha i hi r₂.1 r₂.2⟩ := by
          rw [scsSplitGraph_toMixedGraph_edge_iff]
          refine ⟨fun h ↦ hne (Fin.ext (scsClqVert_injective (congrArg Subtype.val h)).2.2), ?_⟩
          rcases hlt_or with hlt | hlt
          · refine Or.inl (List.mem_append_left _ (List.mem_flatMap.mpr
              ⟨a, List.mem_range.mpr ha, List.mem_flatMap.mpr
                ⟨i, List.mem_range.mpr hi, List.mem_append_right _ (List.mem_flatMap.mpr
                  ⟨r₁.1, List.mem_range.mpr r₁.2, List.mem_map.mpr
                    ⟨r₂.1, List.mem_filter.mpr ⟨List.mem_range.mpr r₂.2, decide_eq_true hlt⟩,
                      rfl⟩⟩)⟩⟩))
          · refine Or.inr (List.mem_append_left _ (List.mem_flatMap.mpr
              ⟨a, List.mem_range.mpr ha, List.mem_flatMap.mpr
                ⟨i, List.mem_range.mpr hi, List.mem_append_right _ (List.mem_flatMap.mpr
                  ⟨r₂.1, List.mem_range.mpr r₂.2, List.mem_map.mpr
                    ⟨r₁.1, List.mem_filter.mpr ⟨List.mem_range.mpr r₁.2, decide_eq_true hlt⟩,
                      rfl⟩⟩)⟩⟩))
        exact c.valid_edge hedge heq
      have hclq_card : clqCols.card = k - 1 := by
        rw [Finset.card_image_of_injOn (by simpa using hclq_inj), Finset.card_univ,
          Fintype.card_fin]
      have hin_not : c.color ⟨scsInVert a i, hmem_in a ha i hi⟩ ∉ clqCols := by
        intro hm
        obtain ⟨r, _, hr_eq⟩ := Finset.mem_image.mp hm
        have hedge : (scsSplitGraph S k).toMixedGraph.Edge
            ⟨scsInVert a i, hmem_in a ha i hi⟩
            ⟨scsClqVert a i r.1, hmem_clq a ha i hi r.1 r.2⟩ := by
          rw [scsSplitGraph_toMixedGraph_edge_iff]
          refine ⟨fun h ↦ scsInVert_ne_clq _ _ _ _ _ (congrArg Subtype.val h),
            Or.inl (List.mem_append_left _ (List.mem_flatMap.mpr
              ⟨a, List.mem_range.mpr ha, List.mem_flatMap.mpr
                ⟨i, List.mem_range.mpr hi, List.mem_append_left _ (List.mem_flatMap.mpr
                  ⟨r.1, List.mem_range.mpr r.2, by simp⟩)⟩⟩))⟩
        exact c.valid_edge hedge hr_eq.symm
      have hout_not : c.color ⟨scsOutVert a i, hmem_out a ha i hi⟩ ∉ clqCols := by
        intro hm
        obtain ⟨r, _, hr_eq⟩ := Finset.mem_image.mp hm
        have hedge : (scsSplitGraph S k).toMixedGraph.Edge
            ⟨scsOutVert a i, hmem_out a ha i hi⟩
            ⟨scsClqVert a i r.1, hmem_clq a ha i hi r.1 r.2⟩ := by
          rw [scsSplitGraph_toMixedGraph_edge_iff]
          refine ⟨fun h ↦ scsOutVert_ne_clq _ _ _ _ _ (congrArg Subtype.val h),
            Or.inl (List.mem_append_left _ (List.mem_flatMap.mpr
              ⟨a, List.mem_range.mpr ha, List.mem_flatMap.mpr
                ⟨i, List.mem_range.mpr hi, List.mem_append_left _ (List.mem_flatMap.mpr
                  ⟨r.1, List.mem_range.mpr r.2, by simp⟩)⟩⟩))⟩
        exact c.valid_edge hedge hr_eq.symm
      by_contra hne
      have hcard_le : (insert (c.color ⟨scsInVert a i, hmem_in a ha i hi⟩)
          (insert (c.color ⟨scsOutVert a i, hmem_out a ha i hi⟩) clqCols)).card ≤ k := by
        simpa [Fintype.card_fin] using Finset.card_le_univ
          (insert (c.color ⟨scsInVert a i, hmem_in a ha i hi⟩)
            (insert (c.color ⟨scsOutVert a i, hmem_out a ha i hi⟩) clqCols))
      rw [Finset.card_insert_of_notMem (by simp [hne, hin_not]),
        Finset.card_insert_of_notMem hout_not, hclq_card] at hcard_le
      omega
    -- Define `w : List Bool` of length `k`: position `d` gets `true` iff some `true`-character
    -- vertex has color `d`.
    let w : List Bool := (List.finRange k).map fun d ↦
      decide (∃ (a : Fin S.length) (i : Fin (S.getD a.1 []).length),
        (S.getD a.1 []).getD i.1 false = true ∧
          c.color ⟨scsInVert a.1 i.1, hmem_in a.1 a.2 i.1 i.2⟩ = d)
    have hw_len : w.length = k := by simp [w]
    refine ⟨w, le_of_eq hw_len, fun s hs ↦ ?_⟩
    obtain ⟨a, ha_lt, rfl⟩ := List.mem_iff_getElem.mp hs
    have hget_a : S.getD a [] = S[a]'ha_lt := List.getD_eq_getElem S [] ha_lt
    let f : Fin (S[a]'ha_lt).length → Fin w.length := fun i ↦
      ⟨(c.color ⟨scsInVert a i.1, hmem_in a ha_lt i.1 (by rw [hget_a]; exact i.2)⟩).1,
        by rw [hw_len]; exact (c.color _).2⟩
    have hf_step : ∀ i : ℕ, (hi : i + 1 < (S[a]'ha_lt).length) →
        (c.color ⟨scsInVert a i, hmem_in a ha_lt i (by rw [hget_a]; omega)⟩).1 <
        (c.color ⟨scsInVert a (i + 1), hmem_in a ha_lt (i + 1) (by rw [hget_a]; exact hi)⟩).1 := by
      intro i hi
      rw [hsib_eq a ha_lt i (by rw [hget_a]; omega)]
      have harc : (scsSplitGraph S k).toMixedGraph.Arc
          ⟨scsOutVert a i, hmem_out a ha_lt i (by rw [hget_a]; omega)⟩
          ⟨scsInVert a (i + 1), hmem_in a ha_lt (i + 1) (by rw [hget_a]; exact hi)⟩ :=
        (MixedGraphInstance.toMixedGraph_arc_iff ..).mpr
          ⟨fun h ↦ scsInVert_ne_out _ _ _ _ (congrArg Subtype.val h).symm,
            (mem_scsSplitGraph_arcs_iff S k _ _).mpr
              ⟨a, ha_lt, i, by rw [hget_a]; exact hi, rfl, rfl⟩⟩
      exact c.valid_arc harc
    have hf_mono : StrictMono f := by
      have hinc : ∀ d : ℕ, ∀ i : ℕ, (hid : i + d + 1 < (S[a]'ha_lt).length) →
          (c.color ⟨scsInVert a i, hmem_in a ha_lt i (by rw [hget_a]; omega)⟩).1 <
          (c.color ⟨scsInVert a (i + d + 1),
            hmem_in a ha_lt (i + d + 1) (by rw [hget_a]; exact hid)⟩).1 := by
        intro d
        induction d with
        | zero => intro i hi; exact hf_step i hi
        | succ d ih =>
          intro i hi
          have h1 := ih i (by omega)
          have h2 := hf_step (i + d + 1) hi
          exact lt_trans h1 h2
      intro i j hij
      obtain ⟨d, hd⟩ : ∃ d, j.1 = i.1 + d + 1 := ⟨j.1 - i.1 - 1, by omega⟩
      have h := hinc d i.1 (by omega)
      refine Fin.lt_def.mpr ?_
      dsimp only [f]
      convert h using 2
      congr 1; exact Subtype.ext (congrArg (scsInVert a) hd)
    refine (sublist_iff_exists_strictMono (S[a]'ha_lt) w).mpr ⟨f, hf_mono, fun i ↦ ?_⟩
    dsimp only [w]
    simp only [Fin.getElem_fin]
    rw [List.getElem_map, List.getElem_finRange]
    simp only [Fin.cast_mk]
    have hfi : (⟨(f i).1, by have h := (f i).2; omega⟩ : Fin k) =
        c.color ⟨scsInVert a i.1, hmem_in a ha_lt i.1 (by rw [hget_a]; exact i.2)⟩ := Fin.ext rfl
    simp only [hfi]
    cases hch : (S[a]'ha_lt)[i.1]'i.2 with
    | true =>
      rw [decide_eq_true_iff]
      refine ⟨⟨a, ha_lt⟩, ⟨i.1, by rw [hget_a]; exact i.2⟩, ?_, rfl⟩
      dsimp only
      rw [hget_a, List.getD_eq_getElem _ _ i.2]
      exact hch
    | false =>
      rw [decide_eq_false_iff_not]
      rintro ⟨⟨b, hb_lt⟩, ⟨j, hj_lt⟩, hb_true, hcol_eq⟩
      have hab : a ≠ b := by
        rintro rfl
        have hcol_inj : i.1 = j := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hlt_f := hf_mono (show i < ⟨j, by rw [← hget_a]; exact hj_lt⟩ from
              Fin.lt_def.mpr hlt)
            have : (f i).1 = (f ⟨j, by rw [← hget_a]; exact hj_lt⟩).1 := by
              dsimp only [f]; exact congrArg Fin.val hcol_eq.symm
            omega
          · have hlt_f := hf_mono (show ⟨j, by rw [← hget_a]; exact hj_lt⟩ < i from
              Fin.lt_def.mpr hgt)
            have : (f i).1 = (f ⟨j, by rw [← hget_a]; exact hj_lt⟩).1 := by
              dsimp only [f]; exact congrArg Fin.val hcol_eq.symm
            omega
        subst hcol_inj
        dsimp only at hb_true
        rw [hget_a, List.getD_eq_getElem _ _ i.2, hch] at hb_true
        exact Bool.noConfusion hb_true
      have hdiff : (S.getD a []).getD i.1 false ≠ (S.getD b []).getD j false := by
        rw [hb_true, List.getD_eq_getElem _ _ (by rw [hget_a]; exact i.2)]
        have : (S.getD a [])[i.1]'(by rw [hget_a]; exact i.2) = false := by convert hch using 2
        rw [this]; decide
      have hedge : (scsSplitGraph S k).toMixedGraph.Edge
          ⟨scsInVert a i.1, hmem_in a ha_lt i.1 (by rw [hget_a]; exact i.2)⟩
          ⟨scsInVert b j, hmem_in b hb_lt j hj_lt⟩ := by
        rw [scsSplitGraph_toMixedGraph_edge_iff]
        refine ⟨fun h ↦ hab (scsInVert_injective (congrArg Subtype.val h)).1, ?_⟩
        rcases lt_or_gt_of_ne hab with hlt | hlt
        · refine Or.inl (List.mem_append_right _ (List.mem_flatMap.mpr
            ⟨a, List.mem_range.mpr ha_lt, List.mem_flatMap.mpr
              ⟨b, List.mem_filter.mpr ⟨List.mem_range.mpr hb_lt, decide_eq_true hlt⟩,
                List.mem_flatMap.mpr ⟨i.1, List.mem_range.mpr (by rw [hget_a]; exact i.2),
                  List.mem_flatMap.mpr ⟨j, List.mem_filter.mpr
                    ⟨List.mem_range.mpr hj_lt, decide_eq_true hdiff⟩, by simp⟩⟩⟩⟩))
        · refine Or.inr (List.mem_append_right _ (List.mem_flatMap.mpr
            ⟨b, List.mem_range.mpr hb_lt, List.mem_flatMap.mpr
              ⟨a, List.mem_filter.mpr ⟨List.mem_range.mpr ha_lt, decide_eq_true hlt⟩,
                List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj_lt,
                  List.mem_flatMap.mpr ⟨i.1, List.mem_filter.mpr
                    ⟨List.mem_range.mpr (by rw [hget_a]; exact i.2),
                      decide_eq_true hdiff.symm⟩, by simp⟩⟩⟩⟩))
      exact c.valid_edge hedge hcol_eq.symm
  · rintro ⟨w, hw_len, hw_sub⟩
    -- For each `a < S.length`, pick strictly increasing `pos a : Fin (S.getD a []).length → Fin k`.
    have hex_pos : ∀ a : Fin S.length,
        ∃ f : Fin (S.getD a.1 []).length → Fin k,
          StrictMono f ∧ ∀ i, w.getD (f i).1 false = (S.getD a.1 []).getD i.1 false := by
      intro a
      have hmem : S.getD a.1 [] ∈ S := by
        rw [List.getD_eq_getElem _ _ a.2]; exact List.getElem_mem a.2
      obtain ⟨f, hmono, heq⟩ := (sublist_iff_exists_strictMono (S.getD a.1 []) w).mp (hw_sub _ hmem)
      refine ⟨fun i ↦ ⟨(f i).1, lt_of_lt_of_le (f i).2 hw_len⟩,
        fun i j hij ↦ Fin.lt_def.mpr (hmono hij), fun i ↦ ?_⟩
      rw [List.getD_eq_getElem _ _ (f i).2, List.getD_eq_getElem _ _ i.2]
      exact heq i
    choose pos hpos_mono hpos_ch using hex_pos
    -- Helper: for any `a < S.length`, `i < (S.getD a []).length`, compute the color of `a, i`:
    let charCol (a i : ℕ) : Fin k :=
      if ha : a < S.length then
        if hi : i < (S.getD a []).length then pos ⟨a, ha⟩ ⟨i, hi⟩ else ⟨0, hk⟩
      else ⟨0, hk⟩
    -- Map `r < k - 1` bijectively to `Fin k \ {c₀}`: `if r < c₀ then r else r + 1`.
    let clqCol (c₀ : Fin k) (r : ℕ) : Fin k :=
      if hr : r < k - 1 then
        if hlt : r < c₀.1 then ⟨r, by omega⟩ else ⟨r + 1, by omega⟩
      else ⟨0, hk⟩
    have hclqCol_ne : ∀ (c₀ : Fin k) (r : ℕ), r < k - 1 → clqCol c₀ r ≠ c₀ := by
      intro c₀ r hr
      simp only [clqCol, hr, ↓reduceDIte]
      split_ifs with hlt <;> intro h <;> have hv := congrArg Fin.val h <;> simp only at hv <;> omega
    have hclqCol_inj : ∀ (c₀ : Fin k) (r₁ r₂ : ℕ), r₁ < k - 1 → r₂ < k - 1 → r₁ ≠ r₂ →
        clqCol c₀ r₁ ≠ clqCol c₀ r₂ := by
      intro c₀ r₁ r₂ h1 h2 hne
      simp only [clqCol, h1, h2, ↓reduceDIte]
      split_ifs <;> intro h <;> have hv := congrArg Fin.val h <;> simp only at hv <;> omega
    let colNat (z : ℕ) : Fin k :=
      if z % 3 = 0 then
        let p := Nat.unpair (z / 3)
        charCol p.1 p.2
      else if z % 3 = 1 then
        let p := Nat.unpair (z / 3)
        charCol p.1 p.2
      else
        let p := Nat.unpair (z / 3)
        let q := Nat.unpair p.1
        clqCol (charCol q.1 q.2) p.2
    have hcol_in : ∀ a i, colNat (scsInVert a i) = charCol a i := fun a i ↦ by
      have hm : scsInVert a i % 3 = 0 := by unfold scsInVert; omega
      have hd : scsInVert a i / 3 = Nat.pair a i := by unfold scsInVert; omega
      simp [colNat, hm, hd, Nat.unpair_pair]
    have hcol_out : ∀ a i, colNat (scsOutVert a i) = charCol a i := fun a i ↦ by
      have hm1 : scsOutVert a i % 3 = 1 := by unfold scsOutVert; omega
      have hd : scsOutVert a i / 3 = Nat.pair a i := by unfold scsOutVert; omega
      simp [colNat, hm1, hd, Nat.unpair_pair]
    have hcol_clq : ∀ a i r, colNat (scsClqVert a i r) = clqCol (charCol a i) r := fun a i r ↦ by
      have hm0 : scsClqVert a i r % 3 ≠ 0 := by unfold scsClqVert; omega
      have hm1 : scsClqVert a i r % 3 ≠ 1 := by unfold scsClqVert; omega
      have hd : scsClqVert a i r / 3 = Nat.pair (Nat.pair a i) r := by unfold scsClqVert; omega
      simp [colNat, hm0, hm1, hd, Nat.unpair_pair]
    have hcol_edge_dir : ∀ u v, (u, v) ∈ (scsSplitGraph S k).edges → colNat u ≠ colNat v := by
      intro u v he
      simp only [scsSplitGraph, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false, List.mem_map, List.mem_filter, decide_eq_true_eq,
        Prod.mk.injEq] at he
      rcases he with ⟨a, _, i, _, ⟨r, hr, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
          ⟨r₁, hr₁, r₂, ⟨hr₂, hlt⟩, rfl, rfl⟩⟩ |
          ⟨a, ha, b, ⟨hb, _⟩, i, hi, j, ⟨hj, hdiff⟩,
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · rw [hcol_in, hcol_clq]; exact (hclqCol_ne _ _ hr).symm
      · rw [hcol_out, hcol_clq]; exact (hclqCol_ne _ _ hr).symm
      · rw [hcol_clq, hcol_clq]; exact hclqCol_inj _ _ _ hr₁ hr₂ (Nat.ne_of_lt hlt)
      · rw [hcol_in, hcol_in]; intro heq
        simp only [charCol, ha, hi, hb, hj, ↓reduceDIte] at heq
        exact hdiff ((hpos_ch ⟨a, ha⟩ ⟨i, hi⟩).symm.trans
          (by rw [congrArg Fin.val heq]; exact hpos_ch ⟨b, hb⟩ ⟨j, hj⟩))
      · rw [hcol_in, hcol_out]; intro heq
        simp only [charCol, ha, hi, hb, hj, ↓reduceDIte] at heq
        exact hdiff ((hpos_ch ⟨a, ha⟩ ⟨i, hi⟩).symm.trans
          (by rw [congrArg Fin.val heq]; exact hpos_ch ⟨b, hb⟩ ⟨j, hj⟩))
      · rw [hcol_out, hcol_in]; intro heq
        simp only [charCol, ha, hi, hb, hj, ↓reduceDIte] at heq
        exact hdiff ((hpos_ch ⟨a, ha⟩ ⟨i, hi⟩).symm.trans
          (by rw [congrArg Fin.val heq]; exact hpos_ch ⟨b, hb⟩ ⟨j, hj⟩))
      · rw [hcol_out, hcol_out]; intro heq
        simp only [charCol, ha, hi, hb, hj, ↓reduceDIte] at heq
        exact hdiff ((hpos_ch ⟨a, ha⟩ ⟨i, hi⟩).symm.trans
          (by rw [congrArg Fin.val heq]; exact hpos_ch ⟨b, hb⟩ ⟨j, hj⟩))
    refine ⟨{
      color := fun v ↦ colNat v.1
      valid_edge := fun {u v} he ↦ by
        obtain ⟨_, h1 | h2⟩ := (scsSplitGraph_toMixedGraph_edge_iff S k u v).mp he
        · exact hcol_edge_dir u.1 v.1 h1
        · exact (hcol_edge_dir v.1 u.1 h2).symm
      valid_arc := fun {u v} ha ↦ by
        obtain ⟨a, ha_lt, i, hi, hu, hv⟩ := (mem_scsSplitGraph_arcs_iff S k u.1 v.1).mp
          ((MixedGraphInstance.toMixedGraph_arc_iff ..).mp ha).2
        rw [hu, hv, hcol_out, hcol_in]
        have hi0 : i < (S.getD a []).length := by omega
        simp only [charCol, ha_lt, hi0, hi, ↓reduceDIte]
        exact hpos_mono ⟨a, ha_lt⟩ (Fin.lt_def.mpr (Nat.lt_succ_self i)) }⟩

theorem scsToMixedColoring_mem_iff (x : BinarySCSInstance) :
    x ∈ BinarySCS ↔ scsToMixedColoring x ∈ MixedColoring := by
  set S := x.strings.filter fun s ↦ !s.isEmpty
  set totLen := S.flatten.length
  set k := scsCwCap (totLen + 1) x.budget
  have hk_eq : k = min (totLen + 1) x.budget := scsCwCap_eq (totLen + 1) x.budget
  have hS_iff : ∀ w : List Bool, (∀ s ∈ x.strings, s <+ w) ↔ (∀ s ∈ S, s <+ w) := fun w ↦ by
    constructor
    · intro h s hs; exact h s (List.mem_filter.mp hs).1
    · intro h s hs
      cases s with
      | nil => exact List.nil_sublist w
      | cons b bs => exact h (b :: bs) (List.mem_filter.mpr ⟨hs, by simp⟩)
  by_cases hbig : totLen ≤ k
  · have hout : scsToMixedColoring x = ⟨⟨[], [], []⟩, 0⟩ := by
      unfold scsToMixedColoring; dsimp only
      change (if decide (totLen ≤ k) = true then _ else _) = _
      simp only [decide_eq_true_eq, hbig, ↓reduceIte]
    rw [hout, mem_BinarySCS_iff, mem_MixedColoring_iff]
    refine ⟨fun _ ↦ ⟨{
        color := fun v ↦ (List.not_mem_nil v.2).elim
        valid_edge := fun {u _} _ ↦ (List.not_mem_nil u.2).elim
        valid_arc := fun {u _} _ ↦ (List.not_mem_nil u.2).elim }⟩, fun _ ↦ ?_⟩
    refine ⟨S.flatten, by omega, (hS_iff S.flatten).mpr fun s hs ↦ ?_⟩
    obtain ⟨l₁, l₂, hEq⟩ := List.append_of_mem hs
    rw [hEq, List.flatten_append, List.flatten_cons]
    exact (List.sublist_append_left s _).trans (List.sublist_append_right _ _)
  · have hk_val : k = x.budget := by omega
    by_cases hk0 : k = 0
    · have hout : scsToMixedColoring x = ⟨⟨[0], [], []⟩, 0⟩ := by
        unfold scsToMixedColoring; dsimp only
        change (if decide (totLen ≤ k) = true then _ else if (k == 0) = true then _ else _) = _
        simp only [decide_eq_true_eq, hbig, ↓reduceIte]
        simp only [beq_iff_eq, hk0, ↓reduceIte]
      rw [hout, mem_BinarySCS_iff, mem_MixedColoring_iff]
      refine ⟨fun ⟨w, hw_len, hw_sub⟩ ↦ ?_, fun ⟨c⟩ ↦ Fin.elim0 (c.color ⟨0, by simp⟩)⟩
      have hw_nil : w = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hS_ne : S ≠ [] := by
        intro hnil; have h0 : totLen = 0 := by simp [totLen, hnil]
        omega
      obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil S hS_ne
      have hs_ne : s ≠ [] := by
        have h1 := (List.mem_filter.mp hs).2; simpa using h1
      have hs_sub := (hS_iff w).mp hw_sub s hs
      rw [hw_nil] at hs_sub
      exact (hs_ne (List.sublist_nil.mp hs_sub)).elim
    · have hout : scsToMixedColoring x = ⟨scsSplitGraph S k, k⟩ := by
        unfold scsToMixedColoring; dsimp only
        change (if decide (totLen ≤ k) = true then _ else if (k == 0) = true then _ else _) = _
        simp only [decide_eq_true_eq, hbig, ↓reduceIte]
        simp only [beq_iff_eq, hk0, ↓reduceIte]
        rfl
      rw [hout, mem_BinarySCS_iff, mem_MixedColoring_iff,
        scsSplitGraph_colorable_iff S k (Nat.pos_of_ne_zero hk0), hk_val]
      exact ⟨fun ⟨w, hl, hs⟩ ↦ ⟨w, hl, (hS_iff w).mp hs⟩,
        fun ⟨w, hl, hs⟩ ↦ ⟨w, hl, (hS_iff w).mpr hs⟩⟩


/-! ### 5. Polynomial-Time Computability and Theorem 20 (`thm:para-np-cwm-rank`) -/

private theorem computableInPolyTime_scsInVert {γ : Type} {enc : γ ↪ List Bool}
    {a i : γ → ℕ} (ha : ComputableInPolyTime a enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x ↦ scsInVert (a x) (i x)) enc encNat := by
  unfold scsInVert
  have hp : ComputableInPolyTime (fun x ↦ Nat.pair (a x) (i x)) enc encNat :=
    (by unfold scsCwPairCodec; fun_prop :
      ComputableInPolyTime (fun p : ℕ × ℕ ↦ scsCwPairCodec p)
        (encPair encUnary encUnary) encNat).comp (ha.prod hi)
  exact ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 3) hp

private theorem computableInPolyTime_scsOutVert {γ : Type} {enc : γ ↪ List Bool}
    {a i : γ → ℕ} (ha : ComputableInPolyTime a enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x ↦ scsOutVert (a x) (i x)) enc encNat := by
  unfold scsOutVert
  have hp : ComputableInPolyTime (fun x ↦ Nat.pair (a x) (i x)) enc encNat :=
    (by unfold scsCwPairCodec; fun_prop :
      ComputableInPolyTime (fun p : ℕ × ℕ ↦ scsCwPairCodec p)
        (encPair encUnary encUnary) encNat).comp (ha.prod hi)
  exact ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 3) hp)
    (ComputableInPolyTime.const 1)

private theorem computableInPolyTime_scsClqVert {γ : Type} {enc : γ ↪ List Bool}
    {a i r : γ → ℕ} (ha : ComputableInPolyTime a enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary)
    (hr : ComputableInPolyTime r enc encUnary) :
    ComputableInPolyTime (fun x ↦ scsClqVert (a x) (i x) (r x)) enc encNat := by
  unfold scsClqVert
  have hp1 : ComputableInPolyTime (fun x ↦ Nat.pair (a x) (i x)) enc encNat :=
    (by unfold scsCwPairCodec; fun_prop :
      ComputableInPolyTime (fun p : ℕ × ℕ ↦ scsCwPairCodec p)
        (encPair encUnary encUnary) encNat).comp (ha.prod hi)
  have hp2 : ComputableInPolyTime (fun x ↦ Nat.pair (Nat.pair (a x) (i x)) (r x)) enc encNat :=
    (by unfold scsCwPairCodec; fun_prop :
      ComputableInPolyTime (fun p : ℕ × ℕ ↦ scsCwPairCodec p)
        (encPair encNat encUnary) encNat).comp (hp1.prod hr)
  exact ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 3) hp2)
    (ComputableInPolyTime.const 2)

private theorem computableInPolyTime_scsSplitGraph :
    ComputableInPolyTime (fun p : List (List Bool) × ℕ ↦ scsSplitGraph p.1 p.2)
      (encPair (encList encBits) encUnary) encMixedGraphInstance := by
  let encP := encPair (encList encBits) encUnary
  have hS : ComputableInPolyTime (fun p : List (List Bool) × ℕ ↦ p.1) encP (encList encBits) :=
    ComputableInPolyTime.fst _ _
  have hk : ComputableInPolyTime (fun p : List (List Bool) × ℕ ↦ p.2) encP encUnary :=
    ComputableInPolyTime.snd _ _
  have hm : ComputableInPolyTime (fun p : List (List Bool) × ℕ ↦ p.1.length) encP encUnary :=
    (ComputableInPolyTime.length_list encBits).comp hS
  have hk1 : ComputableInPolyTime (fun p : List (List Bool) × ℕ ↦ p.2 - 1) encP encUnary :=
    ComputableInPolyTime.unary_sub' hk (ComputableInPolyTime.const 1)
  have hgetS : ∀ {γ : Type} {enc : γ ↪ List Bool} {fS : γ → List (List Bool)} {fa : γ → ℕ},
      ComputableInPolyTime fS enc (encList encBits) → ComputableInPolyTime fa enc encUnary →
      ComputableInPolyTime (fun q ↦ (fS q).getD (fa q) []) enc encBits :=
    fun hfS hfa ↦ ComputableInPolyTime.listGetDWithInput hfS hfa []
  have hlenS : ∀ {γ : Type} {enc : γ ↪ List Bool} {fS : γ → List (List Bool)} {fa : γ → ℕ},
      ComputableInPolyTime fS enc (encList encBits) → ComputableInPolyTime fa enc encUnary →
      ComputableInPolyTime (fun q ↦ ((fS q).getD (fa q) []).length) enc encUnary :=
    fun hfS hfa ↦ (ComputableInPolyTime.length_list encBool).comp
      (ComputableInPolyTime.bitsToList.comp (hgetS hfS hfa))
  have hbitS : ∀ {γ : Type} {enc : γ ↪ List Bool} {fS : γ → List (List Bool)} {fa fi : γ → ℕ},
      ComputableInPolyTime fS enc (encList encBits) → ComputableInPolyTime fa enc encUnary →
      ComputableInPolyTime fi enc encUnary →
      ComputableInPolyTime (fun q ↦ ((fS q).getD (fa q) []).getD (fi q) false) enc encBool :=
    fun hfS hfa hfi ↦ ComputableInPolyTime.listGetDWithInput
      (ComputableInPolyTime.bitsToList.comp (hgetS hfS hfa)) hfi false
  have hverts : ComputableInPolyTime
      (fun p : List (List Bool) × ℕ ↦
        (List.range p.1.length).flatMap fun a ↦
          (List.range (p.1.getD a []).length).flatMap fun i ↦
            scsInVert a i :: scsOutVert a i ::
              ((List.range (p.2 - 1)).map fun r ↦ scsClqVert a i r))
      encP (encList encNat) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hm) ?_
    refine ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.range.comp
        (hlenS (hS.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _))) ?_
    have ha : ComputableInPolyTime (fun q : ((List (List Bool) × ℕ) × ℕ) × ℕ ↦ q.1.2)
        (encPair (encPair encP encUnary) encUnary) encUnary :=
      (ComputableInPolyTime.snd encP encUnary).comp
        (ComputableInPolyTime.fst (encPair encP encUnary) encUnary)
    have hi : ComputableInPolyTime (fun q : ((List (List Bool) × ℕ) × ℕ) × ℕ ↦ q.2)
        (encPair (encPair encP encUnary) encUnary) encUnary :=
      ComputableInPolyTime.snd (encPair encP encUnary) encUnary
    have hk1' := hk1.comp ((ComputableInPolyTime.fst encP encUnary).comp
      (ComputableInPolyTime.fst (encPair encP encUnary) encUnary))
    have hclq : ComputableInPolyTime
        (fun q : ((List (List Bool) × ℕ) × ℕ) × ℕ ↦
          (List.range (q.1.1.2 - 1)).map fun r ↦ scsClqVert q.1.2 q.2 r)
        (encPair (encPair encP encUnary) encUnary) (encList encNat) :=
      ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hk1')
        (computableInPolyTime_scsClqVert
          (ha.comp (ComputableInPolyTime.fst _ _)) (hi.comp (ComputableInPolyTime.fst _ _))
          (ComputableInPolyTime.snd _ _))
    exact (computableInPolyTime_scsInVert ha hi).cons'
      ((computableInPolyTime_scsOutVert ha hi).cons' hclq)
  have hclqE : ComputableInPolyTime
      (fun p : List (List Bool) × ℕ ↦
        (List.range p.1.length).flatMap fun a ↦
          (List.range (p.1.getD a []).length).flatMap fun i ↦
            ((List.range (p.2 - 1)).flatMap fun r ↦
              [(scsInVert a i, scsClqVert a i r), (scsOutVert a i, scsClqVert a i r)]) ++
            ((List.range (p.2 - 1)).flatMap fun r₁ ↦
              ((List.range (p.2 - 1)).filter fun r₂ ↦ decide (r₁ < r₂)).map fun r₂ ↦
                (scsClqVert a i r₁, scsClqVert a i r₂)))
      encP (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hm) ?_
    refine ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.range.comp
        (hlenS (hS.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _))) ?_
    have ha : ComputableInPolyTime (fun q : ((List (List Bool) × ℕ) × ℕ) × ℕ ↦ q.1.2)
        (encPair (encPair encP encUnary) encUnary) encUnary :=
      (ComputableInPolyTime.snd encP encUnary).comp
        (ComputableInPolyTime.fst (encPair encP encUnary) encUnary)
    have hi : ComputableInPolyTime (fun q : ((List (List Bool) × ℕ) × ℕ) × ℕ ↦ q.2)
        (encPair (encPair encP encUnary) encUnary) encUnary :=
      ComputableInPolyTime.snd (encPair encP encUnary) encUnary
    have hk1' := hk1.comp ((ComputableInPolyTime.fst encP encUnary).comp
      (ComputableInPolyTime.fst (encPair encP encUnary) encUnary))
    have hpart1 : ComputableInPolyTime
        (fun q : ((List (List Bool) × ℕ) × ℕ) × ℕ ↦
          (List.range (q.1.1.2 - 1)).flatMap fun r ↦
            [(scsInVert q.1.2 q.2, scsClqVert q.1.2 q.2 r),
             (scsOutVert q.1.2 q.2, scsClqVert q.1.2 q.2 r)])
        (encPair (encPair encP encUnary) encUnary) (encList (encPair encNat encNat)) := by
      refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hk1') ?_
      let encQ := encPair (encPair encP encUnary) encUnary
      have ha' := ha.comp (ComputableInPolyTime.fst encQ encUnary)
      have hi' := hi.comp (ComputableInPolyTime.fst encQ encUnary)
      have hr' := ComputableInPolyTime.snd encQ encUnary
      exact ((computableInPolyTime_scsInVert ha' hi').prod
          (computableInPolyTime_scsClqVert ha' hi' hr')).cons'
        (((computableInPolyTime_scsOutVert ha' hi').prod
            (computableInPolyTime_scsClqVert ha' hi' hr')).cons' (ComputableInPolyTime.const []))
    have hpart2 : ComputableInPolyTime
        (fun q : ((List (List Bool) × ℕ) × ℕ) × ℕ ↦
          (List.range (q.1.1.2 - 1)).flatMap fun r₁ ↦
            ((List.range (q.1.1.2 - 1)).filter fun r₂ ↦ decide (r₁ < r₂)).map fun r₂ ↦
              (scsClqVert q.1.2 q.2 r₁, scsClqVert q.1.2 q.2 r₂))
        (encPair (encPair encP encUnary) encUnary) (encList (encPair encNat encNat)) := by
      let encQ := encPair (encPair encP encUnary) encUnary
      refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hk1') ?_
      refine ComputableInPolyTime.mapWithInput
        (ComputableInPolyTime.filterWithInput
          (ComputableInPolyTime.range.comp (hk1'.comp (ComputableInPolyTime.fst encQ encUnary)))
          (ComputableInPolyTime.unary_lt'
            ((ComputableInPolyTime.snd encQ encUnary).comp
              (ComputableInPolyTime.fst (encPair encQ encUnary) encUnary))
            (ComputableInPolyTime.snd (encPair encQ encUnary) encUnary))) ?_
      have hfstQ := (ComputableInPolyTime.fst encQ encUnary).comp
        (ComputableInPolyTime.fst (encPair encQ encUnary) encUnary)
      have ha'' := ha.comp hfstQ
      have hi'' := hi.comp hfstQ
      have hr1 := (ComputableInPolyTime.snd encQ encUnary).comp
        (ComputableInPolyTime.fst (encPair encQ encUnary) encUnary)
      have hr2 := ComputableInPolyTime.snd (encPair encQ encUnary) encUnary
      exact (computableInPolyTime_scsClqVert ha'' hi'' hr1).prod
        (computableInPolyTime_scsClqVert ha'' hi'' hr2)
    exact (ComputableInPolyTime.listAppend (encPair encNat encNat)).comp (hpart1.prod hpart2)
  have hcrossE : ComputableInPolyTime
      (fun p : List (List Bool) × ℕ ↦
        (List.range p.1.length).flatMap fun a ↦
          ((List.range p.1.length).filter fun b ↦ decide (a < b)).flatMap fun b ↦
            (List.range (p.1.getD a []).length).flatMap fun i ↦
              ((List.range (p.1.getD b []).length).filter fun j ↦
                decide ((p.1.getD a []).getD i false ≠ (p.1.getD b []).getD j false)).flatMap
                fun j ↦
                [(scsInVert a i, scsInVert b j), (scsInVert a i, scsOutVert b j),
                 (scsOutVert a i, scsInVert b j), (scsOutVert a i, scsOutVert b j)])
      encP (encList (encPair encNat encNat)) := by
    let enc1 := encPair encP encUnary
    let enc2 := encPair enc1 encUnary
    let enc3 := encPair enc2 encUnary
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hm) ?_
    refine ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.filterWithInput
        (ComputableInPolyTime.range.comp (hm.comp (ComputableInPolyTime.fst encP encUnary)))
        (ComputableInPolyTime.unary_lt'
          ((ComputableInPolyTime.snd encP encUnary).comp (ComputableInPolyTime.fst enc1 encUnary))
          (ComputableInPolyTime.snd enc1 encUnary))) ?_
    have hS2 := hS.comp
      ((ComputableInPolyTime.fst encP encUnary).comp (ComputableInPolyTime.fst enc1 encUnary))
    have ha2 := (ComputableInPolyTime.snd encP encUnary).comp
      (ComputableInPolyTime.fst enc1 encUnary)
    have hb2 := ComputableInPolyTime.snd enc1 encUnary
    refine ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.range.comp (hlenS hS2 ha2)) ?_
    have hS3 := hS2.comp (ComputableInPolyTime.fst enc2 encUnary)
    have ha3 := ha2.comp (ComputableInPolyTime.fst enc2 encUnary)
    have hb3 := hb2.comp (ComputableInPolyTime.fst enc2 encUnary)
    have hi3 := ComputableInPolyTime.snd enc2 encUnary
    refine ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.filterWithInput
        (ComputableInPolyTime.range.comp (hlenS hS3 hb3))
        (ComputableInPolyTime.bool_not.comp
          (ComputableInPolyTime.beq
            (hbitS (hS3.comp (ComputableInPolyTime.fst enc3 encUnary))
              (ha3.comp (ComputableInPolyTime.fst enc3 encUnary))
              (hi3.comp (ComputableInPolyTime.fst enc3 encUnary)))
            (hbitS (hS3.comp (ComputableInPolyTime.fst enc3 encUnary))
              (hb3.comp (ComputableInPolyTime.fst enc3 encUnary))
              (ComputableInPolyTime.snd enc3 encUnary))))) ?_
    have ha4 := ha3.comp (ComputableInPolyTime.fst enc3 encUnary)
    have hb4 := hb3.comp (ComputableInPolyTime.fst enc3 encUnary)
    have hi4 := hi3.comp (ComputableInPolyTime.fst enc3 encUnary)
    have hj4 := ComputableInPolyTime.snd enc3 encUnary
    have h1 := (computableInPolyTime_scsInVert ha4 hi4).prod
      (computableInPolyTime_scsInVert hb4 hj4)
    have h2 := (computableInPolyTime_scsInVert ha4 hi4).prod
      (computableInPolyTime_scsOutVert hb4 hj4)
    have h3 := (computableInPolyTime_scsOutVert ha4 hi4).prod
      (computableInPolyTime_scsInVert hb4 hj4)
    have h4 := (computableInPolyTime_scsOutVert ha4 hi4).prod
      (computableInPolyTime_scsOutVert hb4 hj4)
    exact h1.cons' (h2.cons' (h3.cons' (h4.cons' (ComputableInPolyTime.const []))))
  have harcs : ComputableInPolyTime
      (fun p : List (List Bool) × ℕ ↦
        (List.range p.1.length).flatMap fun a ↦
          (List.range ((p.1.getD a []).length - 1)).map fun i ↦
            (scsOutVert a i, scsInVert a (i + 1)))
      encP (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hm) ?_
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp
        (ComputableInPolyTime.unary_sub'
          (hlenS (hS.comp (ComputableInPolyTime.fst encP encUnary))
            (ComputableInPolyTime.snd encP encUnary))
          (ComputableInPolyTime.const 1))) ?_
    have ha := (ComputableInPolyTime.snd encP encUnary).comp
      (ComputableInPolyTime.fst (encPair encP encUnary) encUnary)
    have hi := ComputableInPolyTime.snd (encPair encP encUnary) encUnary
    exact (computableInPolyTime_scsOutVert ha hi).prod
      (computableInPolyTime_scsInVert ha
        (ComputableInPolyTime.unary_add' hi (ComputableInPolyTime.const 1)))
  have hE := (ComputableInPolyTime.listAppend (encPair encNat encNat)).comp (hclqE.prod hcrossE)
  have hres := encMixedGraphInstance_mk_polyTime hverts hE harcs
  refine Eq.mp ?_ hres
  exact congrArg (fun f ↦ ComputableInPolyTime f encP encMixedGraphInstance)
    (funext fun p ↦ by unfold scsSplitGraph; rfl)

private def scsNonEmpty (x : BinarySCSInstance) : List (List Bool) :=
  x.strings.filter fun s ↦ !s.isEmpty

private def scsTotLen (x : BinarySCSInstance) : ℕ :=
  (scsNonEmpty x).flatten.length

private def scsCapOf (x : BinarySCSInstance) : ℕ :=
  scsCwCap (scsTotLen x + 1) x.budget

private theorem computableInPolyTime_scsNonEmpty :
    ComputableInPolyTime scsNonEmpty encBinarySCSInstance (encList encBits) :=
  ComputableInPolyTime.filterWithInput
    (encBinarySCSInstance_strings_polyTime ComputableInPolyTime.id')
    (ComputableInPolyTime.bool_not.comp
      ((ComputableInPolyTime.listIsEmpty' encBool).comp
        (ComputableInPolyTime.bitsToList.comp
          (ComputableInPolyTime.snd encBinarySCSInstance encBits))))

private theorem computableInPolyTime_scsTotLen :
    ComputableInPolyTime scsTotLen encBinarySCSInstance encUnary := by
  have hf : ComputableInPolyTime (fun x : BinarySCSInstance ↦ (scsNonEmpty x).flatMap id)
      encBinarySCSInstance (encList encBool) :=
    ComputableInPolyTime.flatMapWithInput computableInPolyTime_scsNonEmpty
      (ComputableInPolyTime.bitsToList.comp
        (ComputableInPolyTime.snd encBinarySCSInstance encBits))
  have hflat : ComputableInPolyTime (fun x : BinarySCSInstance ↦ (scsNonEmpty x).flatten)
      encBinarySCSInstance (encList encBool) := by
    have heq : (fun x : BinarySCSInstance ↦ (scsNonEmpty x).flatMap id) =
        (fun x ↦ (scsNonEmpty x).flatten) := funext fun x ↦ by simp [List.flatMap_id]
    exact heq ▸ hf
  exact (ComputableInPolyTime.length_list encBool).comp hflat

private theorem computableInPolyTime_scsCapOf :
    ComputableInPolyTime scsCapOf encBinarySCSInstance encUnary := by
  have hcap : ComputableInPolyTime (fun x : BinarySCSInstance ↦ scsTotLen x + 1)
      encBinarySCSInstance encUnary :=
    ComputableInPolyTime.unary_add' computableInPolyTime_scsTotLen (ComputableInPolyTime.const 1)
  have hbits : ComputableInPolyTime (fun x : BinarySCSInstance ↦ (encNat x.budget).reverse)
      encBinarySCSInstance encBits :=
    ComputableInPolyTime.bitsReverse.comp
      ((ComputableInPolyTime.of_eq (f := encNat) (encOut := encBits) fun _ ↦ rfl).comp
        (encBinarySCSInstance_budget_polyTime ComputableInPolyTime.id'))
  exact ComputableInPolyTime.bitsBoundedBinaryValueWithInput hcap hbits

private def scsBranch2 (x : BinarySCSInstance) : MixedColoringInstance :=
  if scsCapOf x == 0 then ⟨⟨[0], [], []⟩, 0⟩
  else ⟨scsSplitGraph (scsNonEmpty x) (scsCapOf x), scsCapOf x⟩

private theorem computableInPolyTime_scsBranch2 :
    ComputableInPolyTime scsBranch2 encBinarySCSInstance encMixedColoringInstance := by
  have hcond2 : ComputableInPolyTime (fun x : BinarySCSInstance ↦ scsCapOf x == 0)
      encBinarySCSInstance encBool :=
    ComputableInPolyTime.unary_beq computableInPolyTime_scsCapOf (ComputableInPolyTime.const 0)
  have hgraph := computableInPolyTime_scsSplitGraph.comp
    (computableInPolyTime_scsNonEmpty.prod computableInPolyTime_scsCapOf)
  have hmain := encMixedColoringInstance_mk_polyTime hgraph
    (ComputableInPolyTime.unary_to_binary.comp computableInPolyTime_scsCapOf)
  have hconst2 : ComputableInPolyTime
      (fun _ : BinarySCSInstance ↦ (⟨⟨[0], [], []⟩, 0⟩ : MixedColoringInstance))
      encBinarySCSInstance encMixedColoringInstance :=
    ComputableInPolyTime.const (⟨⟨[0], [], []⟩, 0⟩ : MixedColoringInstance)
  have hite := ComputableInPolyTime.ite' hcond2 hconst2 hmain
  refine Eq.mp ?_ hite
  refine congrArg (fun f ↦ ComputableInPolyTime f encBinarySCSInstance encMixedColoringInstance) ?_
  funext x
  unfold scsBranch2
  by_cases h2 : scsCapOf x = 0 <;> simp [h2]

theorem computableInPolyTime_scsToMixedColoring :
    ComputableInPolyTime scsToMixedColoring encBinarySCSInstance encMixedColoringInstance := by
  have hcond1 : ComputableInPolyTime
      (fun x : BinarySCSInstance ↦ decide (scsTotLen x ≤ scsCapOf x))
      encBinarySCSInstance encBool :=
    ComputableInPolyTime.unary_le' computableInPolyTime_scsTotLen computableInPolyTime_scsCapOf
  have hconst1 : ComputableInPolyTime
      (fun _ : BinarySCSInstance ↦ (⟨⟨[], [], []⟩, 0⟩ : MixedColoringInstance))
      encBinarySCSInstance encMixedColoringInstance :=
    ComputableInPolyTime.const (⟨⟨[], [], []⟩, 0⟩ : MixedColoringInstance)
  have hite := ComputableInPolyTime.ite' hcond1 hconst1 computableInPolyTime_scsBranch2
  have heq :
      (fun x : BinarySCSInstance ↦
        if decide (scsTotLen x ≤ scsCapOf x) = true then (⟨⟨[], [], []⟩, 0⟩ : MixedColoringInstance)
        else scsBranch2 x) = scsToMixedColoring := by
    funext x
    unfold scsToMixedColoring scsBranch2
    change (if decide (scsTotLen x ≤ scsCapOf x) = true then _ else _) =
      if decide (scsTotLen x ≤ scsCapOf x) = true then _ else _
    by_cases h1 : scsTotLen x ≤ scsCapOf x
    · simp [h1]
    · simp only [decide_eq_true_eq, h1, ↓reduceIte]
      simp [scsCapOf, scsNonEmpty, scsTotLen]
  exact heq ▸ hite


theorem mem_scsSplitGraph_edges_iff (S : List (List Bool)) (k : ℕ) (u v : ℕ) :
    (u, v) ∈ (scsSplitGraph S k).edges ↔
      (∃ a < S.length, ∃ i < (S.getD a []).length, ∃ r < k - 1,
        (u = scsInVert a i ∧ v = scsClqVert a i r) ∨
        (u = scsOutVert a i ∧ v = scsClqVert a i r)) ∨
      (∃ a < S.length, ∃ i < (S.getD a []).length, ∃ r₁ < k - 1, ∃ r₂ < k - 1, r₁ < r₂ ∧
        u = scsClqVert a i r₁ ∧ v = scsClqVert a i r₂) ∨
      (∃ a < S.length, ∃ b < S.length, a < b ∧
        ∃ i < (S.getD a []).length, ∃ j < (S.getD b []).length,
          (S.getD a []).getD i false ≠ (S.getD b []).getD j false ∧
          ((u = scsInVert a i ∧ v = scsInVert b j) ∨
           (u = scsInVert a i ∧ v = scsOutVert b j) ∨
           (u = scsOutVert a i ∧ v = scsInVert b j) ∨
           (u = scsOutVert a i ∧ v = scsOutVert b j))) := by
  simp only [scsSplitGraph, List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_filter, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, Prod.mk.injEq]
  constructor
  · rintro (⟨a, ha, i, hi, ⟨r, hr, h⟩ | ⟨r₁, hr₁, r₂, ⟨hr₂, hlt⟩, h1, h2⟩⟩ |
      ⟨a, ha, b, ⟨hb, hab⟩, i, hi, j, ⟨hj, hdiff⟩, h⟩)
    · exact Or.inl ⟨a, ha, i, hi, r, hr, h⟩
    · exact Or.inr (Or.inl ⟨a, ha, i, hi, r₁, hr₁, r₂, hr₂, hlt, h1.symm, h2.symm⟩)
    · exact Or.inr (Or.inr ⟨a, ha, b, hb, hab, i, hi, j, hj, hdiff, h⟩)
  · rintro (⟨a, ha, i, hi, r, hr, h⟩ | ⟨a, ha, i, hi, r₁, hr₁, r₂, hr₂, hlt, h1, h2⟩ |
      ⟨a, ha, b, hb, hab, i, hi, j, hj, hdiff, h⟩)
    · exact Or.inl ⟨a, ha, i, hi, Or.inl ⟨r, hr, h⟩⟩
    · exact Or.inl ⟨a, ha, i, hi, Or.inr ⟨r₁, hr₁, r₂, ⟨hr₂, hlt⟩, h1.symm, h2.symm⟩⟩
    · exact Or.inr ⟨a, ha, b, ⟨hb, hab⟩, i, hi, j, ⟨hj, hdiff⟩, h⟩

theorem scsToMixedColoring_cases (x : BinarySCSInstance) :
    scsToMixedColoring x = ⟨⟨[], [], []⟩, 0⟩ ∨
    scsToMixedColoring x = ⟨⟨[0], [], []⟩, 0⟩ ∨
    ∃ (S : List (List Bool)) (k : ℕ), scsToMixedColoring x = ⟨scsSplitGraph S k, k⟩ := by
  set S := x.strings.filter fun s ↦ !s.isEmpty
  set totLen := S.flatten.length
  set k := scsCwCap (totLen + 1) x.budget
  by_cases h1 : totLen ≤ k
  · left
    unfold scsToMixedColoring; dsimp only
    change (if decide (totLen ≤ k) = true then _ else _) = _
    simp only [decide_eq_true_eq, h1, ↓reduceIte]
  · by_cases h2 : k = 0
    · right; left
      unfold scsToMixedColoring; dsimp only
      change (if decide (totLen ≤ k) = true then _ else if (k == 0) = true then _ else _) = _
      simp only [decide_eq_true_eq, h1, ↓reduceIte]
      simp only [beq_iff_eq, h2, ↓reduceIte]
    · right; right
      refine ⟨S, k, ?_⟩
      unfold scsToMixedColoring; dsimp only
      change (if decide (totLen ≤ k) = true then _ else if (k == 0) = true then _ else _) = _
      simp only [decide_eq_true_eq, h1, ↓reduceIte]
      simp only [beq_iff_eq, h2, ↓reduceIte]
      rfl

end Papers.arxiv_2604_15274
