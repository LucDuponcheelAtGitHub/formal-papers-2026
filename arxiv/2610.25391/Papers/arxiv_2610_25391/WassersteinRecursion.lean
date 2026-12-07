module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhidan Li, Kuan Yang, "Rapid Mixing for
   Sampling Colorings of Random Graphs up to Tree Uniqueness Threshold", arXiv:2610.25391,
   https://arxiv.org/abs/2610.25391v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_25391.ColoringCore
public import Papers.arxiv_2610_25391.CouplingSpectral
public import Papers.arxiv_2610_25391.GraphBalls
public import Papers.arxiv_2610_25391.LocalTID
public import Papers.arxiv_2610_25391.LocalTIDScales
public import Papers.arxiv_2610_25391.LocalTIDEmbedding
public import Papers.arxiv_2610_25391.WassersteinCouplingHelpers

import Papers.arxiv_2610_25391.RefinedTreeSSM
import Papers.arxiv_2610_25391.TreeSSMDefs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recursive Wasserstein-1 Distance Bound on Tree-Like Neighborhoods

Defines the single-site conditional Wasserstein-1 influence `colorWDist` (`W(Φ, v)`) and the
worst-case graph influence `graphWDist` (`W(G, q)`), constructs pinned child instances
`pinSubInstance` with an isometric conditioning bridge, and proves the recursive Wasserstein-1
upper bound `wasserstein_distance_recursive_bound` under standard Lean axioms.

All declarations reside in `namespace Papers.arxiv_2610_25391`.

## Main declarations

- `Papers.arxiv_2610_25391.colorWDist`, `Papers.arxiv_2610_25391.graphWDist`,
  `Papers.arxiv_2610_25391.pinSubInstance`.
- `Papers.arxiv_2610_25391.wasserstein_distance_recursive_bound`.

## Source correspondence

`section/coupling-independence.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_25391

open scoped BigOperators
open Finset ProbabilityTheory SimpleGraph

/-! ### Single-Site and Graph Wasserstein-1 Influence -/

section WassersteinDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Maximum Wasserstein-1 distance between the two conditional Gibbs distributions of `Φ` obtained
by pinning `v` to two feasible colors, with Hamming distance measured on all of `Φ.verts`. -/
@[expose] noncomputable def colorWDist (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ}
    (Φ : FeasibleListInstance G q) (v : Φ.verts) : ℝ :=
  sSup {r : ℝ | ∃ (a b : Fin q),
    IsFeasiblePinning (G.induce (Φ.verts : Set V)) Φ.lists {v} (fun _ ↦ a) ∧
    IsFeasiblePinning (G.induce (Φ.verts : Set V)) Φ.lists {v} (fun _ ↦ b) ∧
    r = wassersteinOne
      (condSpinDist (uniformListColoringDist (G.induce (Φ.verts : Set V)) Φ.lists) {v}
        (fun _ ↦ a))
      (condSpinDist (uniformListColoringDist (G.induce (Φ.verts : Set V)) Φ.lists) {v}
        (fun _ ↦ b))}

lemma colorWDist_def (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ}
    (Φ : FeasibleListInstance G q) (v : Φ.verts) :
    colorWDist G Φ v = sSup {r : ℝ | ∃ (a b : Fin q),
      IsFeasiblePinning (G.induce (Φ.verts : Set V)) Φ.lists {v} (fun _ ↦ a) ∧
      IsFeasiblePinning (G.induce (Φ.verts : Set V)) Φ.lists {v} (fun _ ↦ b) ∧
      r = wassersteinOne
        (condSpinDist (uniformListColoringDist (G.induce (Φ.verts : Set V)) Φ.lists) {v}
          (fun _ ↦ a))
        (condSpinDist (uniformListColoringDist (G.induce (Φ.verts : Set V)) Φ.lists) {v}
          (fun _ ↦ b))} := rfl

private lemma colorWDist_set_nonempty (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ}
    (Φ : FeasibleListInstance G q) (v : Φ.verts) :
    {r : ℝ | ∃ (a b : Fin q),
      IsFeasiblePinning (G.induce (Φ.verts : Set V)) Φ.lists {v} (fun _ ↦ a) ∧
      IsFeasiblePinning (G.induce (Φ.verts : Set V)) Φ.lists {v} (fun _ ↦ b) ∧
      r = wassersteinOne
        (condSpinDist (uniformListColoringDist (G.induce (Φ.verts : Set V)) Φ.lists) {v}
          (fun _ ↦ a))
        (condSpinDist (uniformListColoringDist (G.induce (Φ.verts : Set V)) Φ.lists) {v}
          (fun _ ↦ b))}.Nonempty := by
  obtain ⟨f, hf⟩ := Φ.nonempty
  have hfp : IsFeasiblePinning (G.induce (Φ.verts : Set V)) Φ.lists {v} (fun _ ↦ f v) :=
    ⟨f, mem_properListColorings.mp hf, fun x ↦ by rw [Finset.mem_singleton.mp x.2]⟩
  exact ⟨_, f v, f v, hfp, hfp, rfl⟩

private lemma colorWDist_bddAbove (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ}
    (Φ : FeasibleListInstance G q) (v : Φ.verts) :
    BddAbove {r : ℝ | ∃ (a b : Fin q),
      IsFeasiblePinning (G.induce (Φ.verts : Set V)) Φ.lists {v} (fun _ ↦ a) ∧
      IsFeasiblePinning (G.induce (Φ.verts : Set V)) Φ.lists {v} (fun _ ↦ b) ∧
      r = wassersteinOne
        (condSpinDist (uniformListColoringDist (G.induce (Φ.verts : Set V)) Φ.lists) {v}
          (fun _ ↦ a))
        (condSpinDist (uniformListColoringDist (G.induce (Φ.verts : Set V)) Φ.lists) {v}
          (fun _ ↦ b))} := by
  refine ⟨(Φ.verts.card : ℝ), ?_⟩
  rintro _ ⟨a, b, ha, hb, rfl⟩
  have hle := wassersteinOne_le_card
    (isProbDist_condSpinDist_uniformListColoringDist _ Φ.lists Φ.nonempty ha)
    (isProbDist_condSpinDist_uniformListColoringDist _ Φ.lists Φ.nonempty hb)
  simpa only [Fintype.card_coe] using hle

/-- Single-site conditional Wasserstein-1 influence is nonnegative. -/
theorem colorWDist_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ}
    (Φ : FeasibleListInstance G q) (v : Φ.verts) : 0 ≤ colorWDist G Φ v := by
  rw [colorWDist_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨_, _, _, _, rfl⟩
  exact wassersteinOne_nonneg _ _

/-- Single-site conditional Wasserstein-1 influence is bounded by the number of active vertices. -/
theorem colorWDist_le_card (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ}
    (Φ : FeasibleListInstance G q) (v : Φ.verts) :
    colorWDist G Φ v ≤ (Φ.verts.card : ℝ) := by
  rw [colorWDist_def]
  refine Real.sSup_le ?_ (Nat.cast_nonneg _)
  rintro _ ⟨a, b, ha, hb, rfl⟩
  have hle := wassersteinOne_le_card
    (isProbDist_condSpinDist_uniformListColoringDist _ Φ.lists Φ.nonempty ha)
    (isProbDist_condSpinDist_uniformListColoringDist _ Φ.lists Φ.nonempty hb)
  simpa only [Fintype.card_coe] using hle

/-- Any pair of feasible singleton pinnings at `v` has Wasserstein-1 distance at most
`colorWDist G Φ v`. -/
theorem wassersteinOne_cond_singleton_le_colorWDist (G : SimpleGraph V) [DecidableRel G.Adj]
    {q : ℕ} (Φ : FeasibleListInstance G q) (v : Φ.verts) {a b : Fin q}
    (ha : IsFeasiblePinning (G.induce (Φ.verts : Set V)) Φ.lists {v} (fun _ ↦ a))
    (hb : IsFeasiblePinning (G.induce (Φ.verts : Set V)) Φ.lists {v} (fun _ ↦ b)) :
    wassersteinOne
      (condSpinDist (uniformListColoringDist (G.induce (Φ.verts : Set V)) Φ.lists) {v}
        (fun _ ↦ a))
      (condSpinDist (uniformListColoringDist (G.induce (Φ.verts : Set V)) Φ.lists) {v}
        (fun _ ↦ b)) ≤ colorWDist G Φ v := by
  rw [colorWDist_def]
  exact le_csSup (colorWDist_bddAbove G Φ v) ⟨a, b, ha, hb, rfl⟩

/-- Upper bound criterion for `colorWDist G Φ v`. -/
theorem colorWDist_le {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
    {Φ : FeasibleListInstance G q} {v : Φ.verts} {M : ℝ}
    (hM : ∀ a b : Fin q,
      IsFeasiblePinning (G.induce (Φ.verts : Set V)) Φ.lists {v} (fun _ ↦ a) →
      IsFeasiblePinning (G.induce (Φ.verts : Set V)) Φ.lists {v} (fun _ ↦ b) →
      wassersteinOne
        (condSpinDist (uniformListColoringDist (G.induce (Φ.verts : Set V)) Φ.lists) {v}
          (fun _ ↦ a))
        (condSpinDist (uniformListColoringDist (G.induce (Φ.verts : Set V)) Φ.lists) {v}
          (fun _ ↦ b)) ≤ M) :
    colorWDist G Φ v ≤ M := by
  rw [colorWDist_def]
  exact csSup_le (colorWDist_set_nonempty G Φ v) fun _ ⟨a, b, ha, hb, hr⟩ ↦ hr ▸ hM a b ha hb

/-- Maximum single-site Wasserstein-1 influence over all feasible list-coloring instances and
active vertices of `G`. -/
@[expose] noncomputable def graphWDist (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ (Φ : FeasibleListInstance G q) (v : Φ.verts), r = colorWDist G Φ v}

lemma graphWDist_def (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) :
    graphWDist G q =
      sSup {r : ℝ | ∃ (Φ : FeasibleListInstance G q) (v : Φ.verts), r = colorWDist G Φ v} := rfl

/-- Worst-case graph Wasserstein-1 influence is nonnegative. -/
theorem graphWDist_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) :
    0 ≤ graphWDist G q := by
  rw [graphWDist_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨Φ, v, rfl⟩
  exact colorWDist_nonneg G Φ v

/-- Worst-case graph Wasserstein-1 influence is bounded by the number of vertices of `G`. -/
theorem graphWDist_le_card (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) :
    graphWDist G q ≤ (Fintype.card V : ℝ) := by
  rw [graphWDist_def]
  refine Real.sSup_le ?_ (Nat.cast_nonneg _)
  rintro _ ⟨Φ, v, rfl⟩
  exact (colorWDist_le_card G Φ v).trans (by exact_mod_cast Finset.card_le_univ Φ.verts)

/-- Single-site Wasserstein-1 influence of any instance is bounded by `graphWDist G q`. -/
theorem colorWDist_le_graphWDist (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ}
    (Φ : FeasibleListInstance G q) (v : Φ.verts) :
    colorWDist G Φ v ≤ graphWDist G q := by
  rw [graphWDist_def]
  refine le_csSup ⟨(Fintype.card V : ℝ), ?_⟩ ⟨Φ, v, rfl⟩
  rintro _ ⟨Φ', v', rfl⟩
  exact (colorWDist_le_card G Φ' v').trans (by exact_mod_cast Finset.card_le_univ Φ'.verts)

end WassersteinDefs

/-! ### Pinned Child Instances and Isometric Conditioning Bridge -/

section PinnedChild

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- Feasible color at an unpinned vertex `v` extends a feasible pinning on `P` to `insert v P`. -/
lemma isFeasiblePinning_insertPin_of_isFeasibleColor {H : SimpleGraph V} {q : ℕ}
    {L : V → Finset (Fin q)} {P : Finset V} {σ : P → Fin q} {v : V} (_hvP : v ∉ P) {a : Fin q}
    (ha : IsFeasibleColor H L P σ v a) :
    IsFeasiblePinning H L (insert v P) (insertPin P σ v a) := by
  obtain ⟨f, hf, hfP, hfv⟩ := ha
  refine ⟨f, hf, fun x ↦ ?_⟩
  by_cases hx : x.1 = v
  · have hsub : x = ⟨v, Finset.mem_insert_self v P⟩ := Subtype.ext hx
    rw [hsub, insertPin_apply_self, hfv]
  · rw [insertPin_apply_ne P σ v a x.2 hx]
    exact hfP ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩

/-- Child list-coloring instance obtained by pinning a subset `Λ ⊆ Φ.verts` to a feasible partial
assignment `τ : Λ → Fin q`. -/
@[expose] def pinSubInstance {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
    (Φ : FeasibleListInstance G q) (Λ : Finset Φ.verts) (τ : Λ → Fin q)
    (hτ : IsFeasiblePinning (G.induce (Φ.verts : Set V)) Φ.lists Λ τ) :
    FeasibleListInstance G q :=
  let ΛV : Finset V := Λ.map ⟨Subtype.val, Subtype.val_injective⟩
  have hΛV : ΛV ⊆ Φ.verts := fun _ hw ↦ by
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hw
    exact x.2
  have hmem : ∀ w : ΛV, (⟨w.1, hΛV w.2⟩ : Φ.verts) ∈ Λ := fun w ↦ by
    obtain ⟨x, hx, hxw⟩ := Finset.mem_map.mp w.2
    have hsub : (⟨w.1, hΛV w.2⟩ : Φ.verts) = x := Subtype.ext hxw.symm
    exact hsub ▸ hx
  Φ.pin ΛV hΛV (fun w ↦ τ ⟨⟨w.1, hΛV w.2⟩, hmem w⟩) (by
    obtain ⟨f, hf, hfτ⟩ := hτ
    exact ⟨f, mem_properListColorings.mpr hf, fun u ↦ hfτ ⟨⟨u.1, hΛV u.2⟩, hmem u⟩⟩)

lemma pinSubInstance_verts {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
    (Φ : FeasibleListInstance G q) (Λ : Finset Φ.verts) (τ : Λ → Fin q)
    (hτ : IsFeasiblePinning (G.induce (Φ.verts : Set V)) Φ.lists Λ τ) :
    (pinSubInstance Φ Λ τ hτ).verts =
      Φ.verts \ Λ.map ⟨Subtype.val, Subtype.val_injective⟩ := rfl

private lemma mem_verts_of_mem_pinSubInstance {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
    {Φ : FeasibleListInstance G q} {Λ : Finset Φ.verts} {τ : Λ → Fin q}
    {hτ : IsFeasiblePinning (G.induce (Φ.verts : Set V)) Φ.lists Λ τ}
    {y : V} (hy : y ∈ (pinSubInstance Φ Λ τ hτ).verts) : y ∈ Φ.verts := by
  rw [pinSubInstance_verts, Finset.mem_sdiff] at hy
  exact hy.1

lemma mem_pinSubInstance_verts_iff {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
    (Φ : FeasibleListInstance G q) (Λ : Finset Φ.verts) (τ : Λ → Fin q)
    (hτ : IsFeasiblePinning (G.induce (Φ.verts : Set V)) Φ.lists Λ τ) {u : Φ.verts} :
    u.1 ∈ (pinSubInstance Φ Λ τ hτ).verts ↔ u ∉ Λ := by
  rw [pinSubInstance_verts, Finset.mem_sdiff]
  simp only [u.2, true_and, Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.coe_inj,
    exists_eq_right]

lemma mem_pinSubInstance_lists_iff {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
    (Φ : FeasibleListInstance G q) (Λ : Finset Φ.verts) (τ : Λ → Fin q)
    (hτ : IsFeasiblePinning (G.induce (Φ.verts : Set V)) Φ.lists Λ τ)
    (y : (pinSubInstance Φ Λ τ hτ).verts) (c : Fin q) :
    c ∈ (pinSubInstance Φ Λ τ hτ).lists y ↔
      c ∈ Φ.lists ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩ ∧
      ∀ z : Λ, G.Adj y.1 z.1.1 → τ z ≠ c := by
  change c ∈ Φ.lists ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩ \ _ ↔ _
  rw [Finset.mem_sdiff, Finset.mem_image]
  refine ⟨fun ⟨hcL, hnot⟩ ↦ ⟨hcL, fun z hadj heq ↦ hnot ?_⟩,
    fun ⟨hcL, hne⟩ ↦ ⟨hcL, fun ⟨w, hw, heq⟩ ↦ ?_⟩⟩
  · have hzV : z.1.1 ∈ Λ.map ⟨Subtype.val, Subtype.val_injective⟩ :=
      Finset.mem_map.mpr ⟨z.1, z.2, rfl⟩
    refine ⟨⟨z.1.1, hzV⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, ?_⟩
    exact heq
  · have hadj : G.Adj y.1 w.1 := (Finset.mem_filter.mp hw).2
    obtain ⟨z, hzΛ, hzw⟩ := Finset.mem_map.mp w.2
    have hzw' : z.1 = w.1 := hzw
    have heq' : τ ⟨z, hzΛ⟩ = c :=
      Eq.trans (congrArg τ (Subtype.ext (Subtype.ext hzw'))) heq
    rw [← hzw'] at hadj
    exact hne ⟨z, hzΛ⟩ hadj heq'

/-- Conditioning `Φ` on `(Λ ← τ, u ← c)` vs `(Λ ← τ, u ← d)` has the exact same Wasserstein-1
distance as conditioning the pinned child instance `pinSubInstance Φ Λ τ hτ` on `u ← c` vs
`u ← d`. -/
theorem wassersteinOne_condSpinDist_insertPin_eq_pinSubInstance
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
    (Φ : FeasibleListInstance G q) (Λ : Finset Φ.verts) (τ : Λ → Fin q)
    (hτ : IsFeasiblePinning (G.induce (Φ.verts : Set V)) Φ.lists Λ τ)
    {u : Φ.verts} (huΛ : u ∉ Λ) {c d : Fin q}
    (hc : IsFeasiblePinning (G.induce (Φ.verts : Set V)) Φ.lists (insert u Λ)
      (insertPin Λ τ u c))
    (hd : IsFeasiblePinning (G.induce (Φ.verts : Set V)) Φ.lists (insert u Λ)
      (insertPin Λ τ u d)) :
    let GΦ := G.induce (Φ.verts : Set V)
    let Φ' := pinSubInstance Φ Λ τ hτ
    let GΦ' := G.induce (Φ'.verts : Set V)
    let u' : Φ'.verts := ⟨u.1, (mem_pinSubInstance_verts_iff Φ Λ τ hτ).mpr huΛ⟩
    wassersteinOne
      (condSpinDist (uniformListColoringDist GΦ Φ.lists) (insert u Λ) (insertPin Λ τ u c))
      (condSpinDist (uniformListColoringDist GΦ Φ.lists) (insert u Λ) (insertPin Λ τ u d)) =
    wassersteinOne
      (condSpinDist (uniformListColoringDist GΦ' Φ'.lists) {u'} (fun _ ↦ c))
      (condSpinDist (uniformListColoringDist GΦ' Φ'.lists) {u'} (fun _ ↦ d)) := by
  classical
  intro GΦ Φ' GΦ' u'
  have hmem_iff := fun x : Φ.verts ↦ mem_pinSubInstance_verts_iff Φ Λ τ hτ (u := x)
  let ι : (Φ'.verts → Fin q) → (Φ.verts → Fin q) := fun g' x ↦
    if hx : x ∈ Λ then τ ⟨x, hx⟩ else g' ⟨x.1, (hmem_iff x).mpr hx⟩
  have hι_apply_mem : ∀ (g' : Φ'.verts → Fin q) (x : Λ), ι g' x.1 = τ x := fun g' x ↦ by
    dsimp only [ι]; simp [x.2]
  have hι_apply_not : ∀ (g' : Φ'.verts → Fin q) (y : Φ'.verts),
      ι g' ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩ = g' y := fun g' y ↦ by
    have hyΛ : (⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩ : Φ.verts) ∉ Λ := (hmem_iff _).mp y.2
    dsimp only [ι]; simp [hyΛ]
  have hι_inj : Function.Injective ι := fun g₁' g₂' heq ↦ funext fun y ↦ by
    have h1 := congr_fun heq ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩
    rw [hι_apply_not, hι_apply_not] at h1
    exact h1
  have hι_dist : ∀ g₁' g₂' : Φ'.verts → Fin q,
      hammingDist (ι g₁') (ι g₂') = hammingDist g₁' g₂' := fun g₁' g₂' ↦ by
    rw [hammingDist_def, hammingDist_def]
    refine Finset.card_bij
      (fun x hx ↦ ⟨x.1, (hmem_iff x).mpr fun hxΛ ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact hx ((hι_apply_mem g₁' ⟨x, hxΛ⟩).trans (hι_apply_mem g₂' ⟨x, hxΛ⟩).symm)⟩)
      (fun x hx ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        have hxΛ : x ∉ Λ := fun hxΛ ↦
          hx ((hι_apply_mem g₁' ⟨x, hxΛ⟩).trans (hι_apply_mem g₂' ⟨x, hxΛ⟩).symm)
        simpa only [ι, hxΛ, ↓reduceDIte] using hx)
      (fun x₁ _ x₂ _ heq ↦ Subtype.ext (congrArg (Subtype.val : Φ'.verts → V) heq))
      (fun y hy ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩, ?_, Subtype.ext rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hι_apply_not, hι_apply_not]; exact hy)
  have ⟨f₀, hf₀, hf₀τ⟩ := hτ
  have hι_proper : ∀ g' : Φ'.verts → Fin q,
      g' ∈ properListColorings GΦ' Φ'.lists ↔ ι g' ∈ pinExtensions GΦ Φ.lists Λ τ := fun g' ↦ by
    rw [mem_properListColorings, isProperListColoring_iff, pinExtensions_eq_filter,
      Finset.mem_filter, mem_properListColorings, isProperListColoring_iff]
    constructor
    · rintro ⟨hgL, hgAdj⟩
      refine ⟨⟨fun x ↦ ?_, fun x y hxy ↦ ?_⟩, fun x ↦ hι_apply_mem g' x⟩
      · by_cases hx : x ∈ Λ
        · rw [hι_apply_mem g' ⟨x, hx⟩, ← hf₀τ ⟨x, hx⟩]; exact hf₀.1 x
        · dsimp only [ι]; simp only [hx, ↓reduceDIte]
          exact ((mem_pinSubInstance_lists_iff Φ Λ τ hτ _ _).mp (hgL ⟨x.1, (hmem_iff x).mpr hx⟩)).1
      · by_cases hx : x ∈ Λ <;> by_cases hy : y ∈ Λ
        · rw [hι_apply_mem g' ⟨x, hx⟩, hι_apply_mem g' ⟨y, hy⟩, ← hf₀τ ⟨x, hx⟩, ← hf₀τ ⟨y, hy⟩]
          exact hf₀.2 x y hxy
        · rw [hι_apply_mem g' ⟨x, hx⟩]; dsimp only [ι]; simp only [hy, ↓reduceDIte]
          exact ((mem_pinSubInstance_lists_iff Φ Λ τ hτ _ _).mp
            (hgL ⟨y.1, (hmem_iff y).mpr hy⟩)).2 ⟨x, hx⟩ hxy.symm
        · rw [hι_apply_mem g' ⟨y, hy⟩]; dsimp only [ι]; simp only [hx, ↓reduceDIte]
          exact (((mem_pinSubInstance_lists_iff Φ Λ τ hτ _ _).mp
            (hgL ⟨x.1, (hmem_iff x).mpr hx⟩)).2 ⟨y, hy⟩ hxy).symm
        · dsimp only [ι]; simp only [hx, hy, ↓reduceDIte]
          exact hgAdj ⟨x.1, (hmem_iff x).mpr hx⟩ ⟨y.1, (hmem_iff y).mpr hy⟩ hxy
    · rintro ⟨⟨hfL, hfAdj⟩, _⟩
      refine ⟨fun y ↦ (mem_pinSubInstance_lists_iff Φ Λ τ hτ y (g' y)).mpr ⟨?_, fun z hadj ↦ ?_⟩,
        fun y₁ y₂ hy ↦ ?_⟩
      · rw [← hι_apply_not g' y]; exact hfL ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩
      · rw [← hι_apply_mem g' z, ← hι_apply_not g' y]
        exact (hfAdj ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩ z.1 hadj).symm
      · rw [← hι_apply_not g' y₁, ← hι_apply_not g' y₂]
        exact hfAdj ⟨y₁.1, (Finset.mem_sdiff.mp y₁.2).1⟩ ⟨y₂.1, (Finset.mem_sdiff.mp y₂.2).1⟩ hy
  have hmem_ext : ∀ (e : Fin q) (g' : Φ'.verts → Fin q),
      g' ∈ pinExtensions GΦ' Φ'.lists {u'} (fun _ ↦ e) ↔
        ι g' ∈ pinExtensions GΦ Φ.lists (insert u Λ) (insertPin Λ τ u e) := fun e g' ↦ by
    simp only [pinExtensions_eq_filter, Finset.mem_filter]
    constructor
    · rintro ⟨hg', hgu'⟩
      have hιp := (hι_proper g').mp hg'
      rw [pinExtensions_eq_filter, Finset.mem_filter] at hιp
      refine ⟨hιp.1, fun x ↦ ?_⟩
      by_cases hx : x.1 = u
      · have hsub : x = ⟨u, Finset.mem_insert_self u Λ⟩ := Subtype.ext hx
        rw [hsub, insertPin_apply_self]
        have hu'_eq := hgu' ⟨u', Finset.mem_singleton_self u'⟩
        simpa only [u', ι, huΛ, ↓reduceDIte] using hu'_eq
      · rw [show x = ⟨x.1, x.2⟩ from rfl, insertPin_apply_ne Λ τ u e x.2 hx]
        exact hιp.2 ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩
    · rintro ⟨hιp, hιpin⟩
      have hΛ_pin : ∀ x : Λ, ι g' x.1 = τ x := fun x ↦ by
        have hne : x.1 ≠ u := fun h ↦ huΛ (h ▸ x.2)
        have h1 := hιpin ⟨x.1, Finset.mem_insert_of_mem x.2⟩
        rwa [insertPin_apply_ne Λ τ u e (Finset.mem_insert_of_mem x.2) hne] at h1
      have hg' : g' ∈ properListColorings GΦ' Φ'.lists :=
        (hι_proper g').mpr
          (pinExtensions_eq_filter GΦ Φ.lists Λ τ ▸ Finset.mem_filter.mpr ⟨hιp, hΛ_pin⟩)
      refine ⟨hg', fun y ↦ ?_⟩
      have hy : y.1 = u' := Finset.mem_singleton.mp y.2
      rw [hy]
      have h1 := hιpin ⟨u, Finset.mem_insert_self u Λ⟩
      rw [insertPin_apply_self] at h1
      simpa only [u', ι, huΛ, ↓reduceDIte] using h1
  have hrange_ext : ∀ (e : Fin q) (f : Φ.verts → Fin q),
      f ∈ pinExtensions GΦ Φ.lists (insert u Λ) (insertPin Λ τ u e) → f ∈ Set.range ι :=
    fun e f hf ↦ by
      rw [pinExtensions_eq_filter, Finset.mem_filter] at hf
      refine ⟨fun y ↦ f ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩, funext fun x ↦ ?_⟩
      dsimp only [ι]
      split_ifs with hx
      · have hne : x ≠ u := fun h ↦ huΛ (h ▸ hx)
        have h1 := hf.2 ⟨x, Finset.mem_insert_of_mem hx⟩
        rw [insertPin_apply_ne Λ τ u e (Finset.mem_insert_of_mem hx) hne] at h1
        exact h1.symm
      · rfl
  have hcard_ext : ∀ e : Fin q,
      (pinExtensions GΦ Φ.lists (insert u Λ) (insertPin Λ τ u e)).card =
        (pinExtensions GΦ' Φ'.lists {u'} (fun _ ↦ e)).card := fun e ↦ by
    symm
    refine Finset.card_bij (fun g' _ ↦ ι g')
      (fun g' hg' ↦ (hmem_ext e g').mp hg')
      (fun _ _ _ _ h ↦ hι_inj h)
      (fun f hf ↦ by
        obtain ⟨g', rfl⟩ := hrange_ext e f hf
        exact ⟨g', (hmem_ext e g').mpr hf, rfl⟩)
  have hfeas' : ∀ e : Fin q,
      IsFeasiblePinning GΦ Φ.lists (insert u Λ) (insertPin Λ τ u e) →
        IsFeasiblePinning GΦ' Φ'.lists {u'} (fun _ ↦ e) := fun e he ↦ by
    rw [isFeasiblePinning_iff_nonempty_pinExtensions, ← Finset.card_pos, ← hcard_ext e,
      Finset.card_pos, ← isFeasiblePinning_iff_nonempty_pinExtensions]
    exact he
  have hcond_eq : ∀ (e : Fin q)
      (he : IsFeasiblePinning GΦ Φ.lists (insert u Λ) (insertPin Λ τ u e))
      (g' : Φ'.verts → Fin q),
      condSpinDist (uniformListColoringDist GΦ Φ.lists) (insert u Λ) (insertPin Λ τ u e) (ι g') =
        condSpinDist (uniformListColoringDist GΦ' Φ'.lists) {u'} (fun _ ↦ e) g' := fun e he g' ↦ by
    rw [condSpinDist_uniformListColoringDist_eq GΦ Φ.lists Φ.nonempty he,
      condSpinDist_uniformListColoringDist_eq GΦ' Φ'.lists Φ'.nonempty (hfeas' e he),
      hcard_ext e]
    by_cases hg' : g' ∈ pinExtensions GΦ' Φ'.lists {u'} (fun _ ↦ e)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ((hmem_ext e g').mp hg') h,
        ite_eq_left_iff.mpr fun h ↦ absurd hg' h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd ((hmem_ext e g').mpr h) hg',
        ite_eq_right_iff.mpr fun h ↦ absurd h hg']
  have hcond_zero : ∀ (e : Fin q)
      (he : IsFeasiblePinning GΦ Φ.lists (insert u Λ) (insertPin Λ τ u e))
      (f : Φ.verts → Fin q), f ∉ Set.range ι →
      condSpinDist (uniformListColoringDist GΦ Φ.lists) (insert u Λ) (insertPin Λ τ u e) f = 0 :=
    fun e he f hf ↦ by
      rw [condSpinDist_uniformListColoringDist_eq GΦ Φ.lists Φ.nonempty he]
      exact ite_eq_right_iff.mpr fun h ↦ absurd (hrange_ext e f h) hf
  exact wassersteinOne_eq_of_isometric_embed ι hι_inj hι_dist
    (isProbDist_condSpinDist_uniformListColoringDist GΦ' Φ'.lists Φ'.nonempty (hfeas' c hc))
    (isProbDist_condSpinDist_uniformListColoringDist GΦ' Φ'.lists Φ'.nonempty (hfeas' d hd))
    (hcond_eq c hc) (hcond_zero c hc) (hcond_eq d hd) (hcond_zero d hd)

end PinnedChild

/-! ### Base Case and Recursive Wasserstein-1 Distance Bound -/

section WassersteinRecursionProof

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sphere_eq_sphereFinset {W : Type*} [Fintype W] (H : SimpleGraph W)
    (v : W) (j : ℕ) : sphere H v j = sphereFinset H v j := by
  ext u
  rw [mem_sphere, mem_sphereFinset_iff]
  constructor
  · rintro ⟨hreach, hdist⟩
    rw [← hreach.coe_dist_eq_edist, hdist]
  · intro hed
    have hreach : H.Reachable v u :=
      SimpleGraph.edist_ne_top_iff_reachable.mp (by rw [hed]; simp)
    exact ⟨hreach, Nat.cast_injective (R := ℕ∞) (hreach.coe_dist_eq_edist.trans hed)⟩

lemma notMem_sphereFinset_self {W : Type*} [Fintype W] (H : SimpleGraph W)
    (v : W) {R : ℕ} (hR : 1 ≤ R) : v ∉ sphereFinset H v R := by
  intro hv
  have h1 := mem_sphereFinset_iff.mp hv
  rw [SimpleGraph.edist_self] at h1
  have : (0 : ℕ) = R := Nat.cast_injective (R := ℕ∞) h1
  omega

private lemma notMem_closedBall_of_mem_sphereFinset {W : Type*} [Fintype W] (H : SimpleGraph W)
    (v : W) {R : ℕ} (hR : 1 ≤ R) {u : W} (hu : u ∈ sphereFinset H v R) :
    u ∉ closedBall H v (R - 1) := by
  intro hB
  have h1 := mem_sphereFinset_iff.mp hu
  obtain ⟨hreach, hdist⟩ := mem_closedBall.mp hB
  have hR_eq : H.dist v u = R :=
    Nat.cast_injective (R := ℕ∞) (hreach.coe_dist_eq_edist.trans h1)
  omega

private lemma sum_pow_le_pow_of_two_le {D : ℕ} (hD : 2 ≤ D) (R : ℕ) :
    ∑ j ∈ Finset.range R, D ^ j ≤ D ^ R := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_range_succ, pow_succ]
    calc (∑ j ∈ Finset.range R, D ^ j) + D ^ R
        ≤ D ^ R + D ^ R := Nat.add_le_add_right ih _
      _ = D ^ R * 2 := by ring
      _ ≤ D ^ R * D := Nat.mul_le_mul_left _ hD

private lemma pinMass_compl_closedBall_eq_of_pin_sphere
    {G : SimpleGraph V} [DecidableRel G.Adj] {q R : ℕ} (hR : 1 ≤ R)
    (Φ : FeasibleListInstance G q) (v : Φ.verts)
    (σ : sphereFinset (G.induce (Φ.verts : Set V)) v R → Fin q)
    (hσ : IsFeasiblePinning (G.induce (Φ.verts : Set V)) Φ.lists
      (sphereFinset (G.induce (Φ.verts : Set V)) v R) σ)
    {a b : Fin q}
    (ha : IsFeasibleColor (G.induce (Φ.verts : Set V)) Φ.lists
      (sphereFinset (G.induce (Φ.verts : Set V)) v R) σ v a)
    (hb : IsFeasibleColor (G.induce (Φ.verts : Set V)) Φ.lists
      (sphereFinset (G.induce (Φ.verts : Set V)) v R) σ v b)
    (z : ↥(closedBall (G.induce (Φ.verts : Set V)) v (R - 1))ᶜ → Fin q) :
    let GΦ := G.induce (Φ.verts : Set V)
    let μΦ := uniformListColoringDist GΦ Φ.lists
    let S := sphereFinset GΦ v R
    let B := closedBall GΦ v (R - 1)
    pinMass (condSpinDist μΦ (insert v S) (insertPin S σ v a)) Bᶜ z =
      pinMass (condSpinDist μΦ (insert v S) (insertPin S σ v b)) Bᶜ z := by
  classical
  intro GΦ μΦ S B
  have hvS : v ∉ S := notMem_sphereFinset_self GΦ v hR
  have hvB : v ∈ B := mem_closedBall_self GΦ v (R - 1)
  have hSB : ∀ x : Φ.verts, x ∈ S → x ∉ B := fun _ hx ↦
    notMem_closedBall_of_mem_sphereFinset GΦ v hR hx
  let W := {x : Φ.verts | x ∉ S}
  let H := GΦ.induce W
  let Leff : W → Finset (Fin q) := fun x ↦ effectiveList GΦ Φ.lists S σ x.1
  let B_H : Set W := {x : W | x.1 ∈ B}
  have hB_closed : ∀ x ∈ B_H, ∀ y : W, H.Adj x y → y ∈ B_H := fun x hx y hadj ↦ by
    obtain ⟨hreach, hdist⟩ := mem_closedBall.mp hx
    have hadjG : GΦ.Adj x.1 y.1 := hadj
    have hy_reach : GΦ.Reachable v y.1 := hreach.trans hadjG.reachable
    have hy_dist : GΦ.dist v y.1 ≤ R := by
      have htri := hadjG.reachable.dist_triangle_right v
      rw [dist_eq_one_iff_adj.mpr hadjG] at htri
      omega
    have hy_ne : GΦ.dist v y.1 ≠ R := fun heq ↦
      y.2 (mem_sphereFinset_iff.mpr (by rw [← hy_reach.coe_dist_eq_edist, heq]))
    exact mem_closedBall.mpr ⟨hy_reach, by omega⟩
  have hpin_eq : ∀ (c : Fin q) (hc : IsFeasibleColor GΦ Φ.lists S σ v c),
      pinMass (condSpinDist μΦ (insert v S) (insertPin S σ v c)) Bᶜ z =
        (((pinExtensions GΦ Φ.lists S σ).filter
            (fun f ↦ f v = c ∧ ∀ w : ↥Bᶜ, f w.1 = z w)).card : ℝ) /
          (((pinExtensions GΦ Φ.lists S σ).filter (fun f ↦ f v = c)).card : ℝ) := fun c hc ↦ by
    have hcp : IsFeasiblePinning GΦ Φ.lists (insert v S) (insertPin S σ v c) :=
      isFeasiblePinning_insertPin_of_isFeasibleColor hvS hc
    have hfilt_eq : pinExtensions GΦ Φ.lists (insert v S) (insertPin S σ v c) =
        (pinExtensions GΦ Φ.lists S σ).filter (fun f ↦ f v = c) := by
      ext f
      simp only [pinExtensions_eq_filter, Finset.mem_filter]
      refine ⟨fun ⟨hf, hpin⟩ ↦ ⟨⟨hf, fun x ↦ ?_⟩, ?_⟩, fun ⟨⟨hf, hS⟩, hfv⟩ ↦ ⟨hf, fun x ↦ ?_⟩⟩
      · have hne : x.1 ≠ v := fun h ↦ hvS (h ▸ x.2)
        have h1 := hpin ⟨x.1, Finset.mem_insert_of_mem x.2⟩
        rwa [insertPin_apply_ne S σ v c (Finset.mem_insert_of_mem x.2) hne] at h1
      · have h1 := hpin ⟨v, Finset.mem_insert_self v S⟩
        rwa [insertPin_apply_self] at h1
      · by_cases hx : x.1 = v
        · have hsub : x = ⟨v, Finset.mem_insert_self v S⟩ := Subtype.ext hx
          rw [hsub, insertPin_apply_self, hfv]
        · rw [insertPin_apply_ne S σ v c x.2 hx]
          exact hS ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩
    rw [pinMass_def, Finset.sum_filter]
    have hterm (f : Φ.verts → Fin q) :
        (if ∀ w : ↥Bᶜ, f w.1 = z w then
          condSpinDist μΦ (insert v S) (insertPin S σ v c) f else 0) =
        if f ∈ (pinExtensions GΦ Φ.lists S σ).filter
            (fun f ↦ f v = c ∧ ∀ w : ↥Bᶜ, f w.1 = z w) then
          (((pinExtensions GΦ Φ.lists S σ).filter (fun f ↦ f v = c)).card : ℝ)⁻¹ else 0 := by
      rw [condSpinDist_uniformListColoringDist_eq GΦ Φ.lists Φ.nonempty hcp, hfilt_eq]
      by_cases h1 : f ∈ (pinExtensions GΦ Φ.lists S σ).filter (fun f ↦ f v = c) <;>
        by_cases h2 : ∀ w : ↥Bᶜ, f w.1 = z w
      · have hm : f ∈ (pinExtensions GΦ Φ.lists S σ).filter
            (fun f ↦ f v = c ∧ ∀ w : ↥Bᶜ, f w.1 = z w) := by
          rw [Finset.mem_filter] at h1 ⊢; exact ⟨h1.1, h1.2, h2⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h, ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
          ite_eq_left_iff.mpr fun h ↦ absurd hm h]
      · have hm : f ∉ (pinExtensions GΦ Φ.lists S σ).filter
            (fun f ↦ f v = c ∧ ∀ w : ↥Bᶜ, f w.1 = z w) := fun h ↦
          h2 (Finset.mem_filter.mp h).2.2
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2, ite_eq_right_iff.mpr fun h ↦ absurd h hm]
      · have hm : f ∉ (pinExtensions GΦ Φ.lists S σ).filter
            (fun f ↦ f v = c ∧ ∀ w : ↥Bᶜ, f w.1 = z w) := fun h ↦
          h1 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2.1⟩)
        rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
          ite_eq_right_iff.mpr fun h ↦ absurd h hm]
      · have hm : f ∉ (pinExtensions GΦ Φ.lists S σ).filter
            (fun f ↦ f v = c ∧ ∀ w : ↥Bᶜ, f w.1 = z w) := fun h ↦
          h2 (Finset.mem_filter.mp h).2.2
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2, ite_eq_right_iff.mpr fun h ↦ absurd h hm]
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      div_eq_mul_inv]
  by_cases hzS : ∀ x : S, z ⟨x.1, Finset.mem_compl.mpr (hSB x.1 x.2)⟩ = σ x
  · have hval : ∀ (c : Fin q) (hc : IsFeasibleColor GΦ Φ.lists S σ v c),
        pinMass (condSpinDist μΦ (insert v S) (insertPin S σ v c)) Bᶜ z =
          (((properListColorings (H.induce {y : W | y ∉ B_H}) (fun y ↦ Leff y.1)).filter
              (fun g₂ ↦ ∀ y : {y : W // y ∉ B_H},
                g₂ y = z ⟨y.1.1, Finset.mem_compl.mpr y.2⟩)).card : ℝ) /
            ((properListColorings (H.induce {y : W | y ∉ B_H}) (fun y ↦ Leff y.1)).card : ℝ) := by
      intro c hc
      rw [hpin_eq c hc]
      let P_num : (Φ.verts → Fin q) → Prop := fun f ↦
        f v = c ∧ ∀ w : ↥Bᶜ, w.1 ∉ S → f w.1 = z w
      have hnum_filt : (pinExtensions GΦ Φ.lists S σ).filter
          (fun f ↦ f v = c ∧ ∀ w : ↥Bᶜ, f w.1 = z w) =
          (pinExtensions GΦ Φ.lists S σ).filter P_num := by
        ext f
        simp only [Finset.mem_filter, P_num]
        refine ⟨fun ⟨hf, hfv, hfz⟩ ↦ ⟨hf, hfv, fun w _ ↦ hfz w⟩,
          fun ⟨hf, hfv, hfz⟩ ↦ ⟨hf, hfv, fun w ↦ ?_⟩⟩
        by_cases hwS : w.1 ∈ S
        · rw [pinExtensions_eq_filter, Finset.mem_filter] at hf
          have h1 := hf.2 ⟨w.1, hwS⟩
          have h2 := hzS ⟨w.1, hwS⟩
          have hsub : (⟨w.1, Finset.mem_compl.mpr (hSB w.1 hwS)⟩ : ↥Bᶜ) = w := Subtype.ext rfl
          rw [hsub] at h2
          exact h1.trans h2.symm
        · exact hfz w hwS
      have hnum_unp := card_pinExtensions_eq_unpinned hσ P_num fun f g hfg ↦ by
        simp only [P_num, hfg v hvS]
        exact and_congr_right fun _ ↦
          forall_congr' fun w ↦ forall_congr' fun hw ↦ by rw [hfg w.1 hw]
      have hden_unp := card_pinExtensions_eq_unpinned hσ (fun f ↦ f v = c) fun f g hfg ↦ by
        rw [hfg v hvS]
      let P₁ : (B_H → Fin q) → Prop := fun g₁ ↦ g₁ ⟨⟨v, hvS⟩, hvB⟩ = c
      let P₂ : ({y : W // y ∉ B_H} → Fin q) → Prop := fun g₂ ↦
        ∀ y : {y : W // y ∉ B_H}, g₂ y = z ⟨y.1.1, Finset.mem_compl.mpr y.2⟩
      have hnum_split := card_properListColorings_split Leff B_H hB_closed P₁ P₂
      have hden_split := card_properListColorings_split Leff B_H hB_closed P₁ (fun _ ↦ True)
      simp only [and_true, Finset.filter_true] at hden_split
      have hnum_eq : ((pinExtensions GΦ Φ.lists S σ).filter
          (fun f ↦ f v = c ∧ ∀ w : ↥Bᶜ, f w.1 = z w)).card =
          ((properListColorings (H.induce B_H) (fun x ↦ Leff x.1)).filter P₁).card *
            ((properListColorings (H.induce {y : W | y ∉ B_H}) (fun y ↦ Leff y.1)).filter
              P₂).card := by
        rw [hnum_filt, hnum_unp, ← hnum_split]
        congr 1; ext g
        have hvS' : v ∉ sphereFinset (G.induce (Φ.verts : Set V)) v R := hvS
        simp only [Finset.mem_filter]
        refine and_congr_right fun _ ↦ ?_
        dsimp only [P_num, P₁, P₂]
        simp only [hvS', ↓reduceDIte]
        refine and_congr_right fun _ ↦ ⟨fun h y ↦ ?_, fun h w hwS ↦ ?_⟩
        · have hy := h ⟨y.1.1, Finset.mem_compl.mpr y.2⟩ y.1.2
          have hyS : y.1.1 ∉ sphereFinset (G.induce (Φ.verts : Set V)) v R := y.1.2
          simpa only [hyS, ↓reduceDIte, Subtype.coe_eta] using hy
        · have hwB : w.1 ∉ B := Finset.mem_compl.mp w.2
          have hy := h ⟨⟨w.1, hwS⟩, hwB⟩
          have hwS' : w.1 ∉ sphereFinset (G.induce (Φ.verts : Set V)) v R := hwS
          simpa only [hwS', ↓reduceDIte] using hy
      have hden_eq : ((pinExtensions GΦ Φ.lists S σ).filter (fun f ↦ f v = c)).card =
          ((properListColorings (H.induce B_H) (fun x ↦ Leff x.1)).filter P₁).card *
            (properListColorings (H.induce {y : W | y ∉ B_H}) (fun y ↦ Leff y.1)).card := by
        rw [hden_unp, ← hden_split]
        congr 1; ext g
        have hvS' : v ∉ sphereFinset (G.induce (Φ.verts : Set V)) v R := hvS
        simp only [Finset.mem_filter]
        refine and_congr_right fun _ ↦ ?_
        dsimp only [P₁]
        simp only [hvS', ↓reduceDIte]
      have hpos : (0 : ℝ) <
          (((properListColorings (H.induce B_H) (fun x ↦ Leff x.1)).filter P₁).card : ℝ) := by
        obtain ⟨f₀, hf₀, hf₀S, hf₀v⟩ := hc
        have hne : ((pinExtensions GΦ Φ.lists S σ).filter (fun f ↦ f v = c)).Nonempty :=
          ⟨f₀, Finset.mem_filter.mpr
            ⟨pinExtensions_eq_filter GΦ Φ.lists S σ ▸
              Finset.mem_filter.mpr ⟨mem_properListColorings.mpr hf₀, hf₀S⟩, hf₀v⟩⟩
        have hcard_pos : 0 < ((pinExtensions GΦ Φ.lists S σ).filter (fun f ↦ f v = c)).card :=
          Finset.card_pos.mpr hne
        rw [hden_eq] at hcard_pos
        exact Nat.cast_pos.mpr (Nat.pos_of_mul_pos_right hcard_pos)
      rw [hnum_eq, hden_eq]
      push_cast
      rw [mul_div_mul_left _ _ hpos.ne']
      dsimp only [P₂]
      rfl
    exact (hval a ha).trans (hval b hb).symm
  · push Not at hzS
    obtain ⟨x, hxne⟩ := hzS
    have hzero : ∀ (c : Fin q) (hc : IsFeasibleColor GΦ Φ.lists S σ v c),
        pinMass (condSpinDist μΦ (insert v S) (insertPin S σ v c)) Bᶜ z = 0 := fun c hc ↦ by
      rw [hpin_eq c hc]
      have hempty : (pinExtensions GΦ Φ.lists S σ).filter
          (fun f ↦ f v = c ∧ ∀ w : ↥Bᶜ, f w.1 = z w) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro f hf ⟨_, hfz⟩
        rw [pinExtensions_eq_filter, Finset.mem_filter] at hf
        exact hxne ((hfz ⟨x.1, Finset.mem_compl.mpr (hSB x.1 x.2)⟩).symm.trans (hf.2 x))
      rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
    exact (hzero a ha).trans (hzero b hb).symm

/-- Recursive upper bound on the single-site Wasserstein-1 influence `colorWDist G Φ v` on a
tree-like bounded-degree neighborhood (`lem:Wasserstein-distance-recursive-bound`). -/
theorem wasserstein_distance_recursive_bound
    {G : SimpleGraph V} [DecidableRel G.Adj] {η d : ℝ} {q : ℕ}
    (hη₀ : 0 < η) (hη₁ : η < 1) (hd : localThresholdD η ≤ d)
    (hq : (1 + η) * d ≤ (q : ℝ)) (Φ : FeasibleListInstance G q) (v : Φ.verts)
    (hT : (G.induce (closedBall G v.1 (localScaler η d) : Set V)).IsTree)
    (hdeg : ∀ x ∈ closedBall G v.1 (localScaler η d), G.degree x ≤ erCutoffD η d) :
    let D := erCutoffD η d
    let R := localScaleR η d
    let κ := localKappa η
    let GΦ := G.induce (Φ.verts : Set V)
    let S := sphereFinset GΦ v R
    let childMax := sSup {r : ℝ | ∃ (P : Finset Φ.verts) (hP : P ⊆ S)
      (σ : P → Fin q) (_ : IsFeasiblePinning GΦ Φ.lists P σ)
      (a : Fin q) (ha : IsFeasibleColor GΦ Φ.lists P σ v a)
      (u : Φ.verts) (hu : u ∈ S \ P),
      let hvP : v ∉ P := fun h ↦
        notMem_sphereFinset_self GΦ v (by linarith [four_le_localScaleR η d]) (hP h)
      let Φ' := pinSubInstance Φ (insert v P) (insertPin P σ v a)
        (isFeasiblePinning_insertPin_of_isFeasibleColor hvP ha)
      let hu' : u.1 ∈ Φ'.verts := (mem_pinSubInstance_verts_iff _ _ _ _).mpr (by
        simp only [Finset.mem_insert, not_or]
        exact ⟨fun heq ↦ notMem_sphereFinset_self GΦ v
          (by linarith [four_le_localScaleR η d]) (heq ▸ (Finset.mem_sdiff.mp hu).1),
          (Finset.mem_sdiff.mp hu).2⟩)
      r = colorWDist G Φ' ⟨u.1, hu'⟩}
    colorWDist G Φ v ≤ (D : ℝ) ^ R + 1 +
      Real.exp (-κ * (R : ℝ)) * harmonicReal (D ^ R) * childMax := by
  classical
  intro D R κ GΦ S childMax
  obtain ⟨hD_lb, hD_ub, hD2, _, _⟩ := erCutoffD_bounds_of_threshold hη₀ hη₁ hd
  obtain ⟨hR4, hRr, _, _, _⟩ := localScaleR_bounds hη₀ hη₁ hd
  obtain ⟨_, _, _, _, _, _, hqD8, _, _⟩ := weak_param_delta_bounds hη₀ hη₁ hD_lb hD_ub hq
  let μΦ := uniformListColoringDist GΦ Φ.lists
  have hμΦ : IsProbDist μΦ := isProbDist_uniformListColoringDist GΦ Φ.lists Φ.nonempty
  have hvS : v ∉ S := notMem_sphereFinset_self GΦ v (by omega)
  have hchildMax_nn : 0 ≤ childMax := by
    refine Real.sSup_nonneg ?_
    rintro _ ⟨P, hP, σ, hσ, a, ha, u, hu, rfl⟩
    exact colorWDist_nonneg G _ _
  have hchildMax_bdd : BddAbove {r : ℝ | ∃ (P : Finset Φ.verts) (hP : P ⊆ S)
      (σ : P → Fin q) (_ : IsFeasiblePinning GΦ Φ.lists P σ)
      (a : Fin q) (ha : IsFeasibleColor GΦ Φ.lists P σ v a)
      (u : Φ.verts) (hu : u ∈ S \ P),
      let hvP : v ∉ P := fun h ↦
        notMem_sphereFinset_self GΦ v (by linarith [four_le_localScaleR η d]) (hP h)
      let Φ' := pinSubInstance Φ (insert v P) (insertPin P σ v a)
        (isFeasiblePinning_insertPin_of_isFeasibleColor hvP ha)
      let hu' : u.1 ∈ Φ'.verts := (mem_pinSubInstance_verts_iff _ _ _ _).mpr (by
        simp only [Finset.mem_insert, not_or]
        exact ⟨fun heq ↦ notMem_sphereFinset_self GΦ v
          (by linarith [four_le_localScaleR η d]) (heq ▸ (Finset.mem_sdiff.mp hu).1),
          (Finset.mem_sdiff.mp hu).2⟩)
      r = colorWDist G Φ' ⟨u.1, hu'⟩} := by
    refine ⟨(Fintype.card V : ℝ), ?_⟩
    rintro _ ⟨P, hP, σ, hσ, a, ha, u, hu, rfl⟩
    exact (colorWDist_le_card G _ _).trans (by exact_mod_cast Finset.card_le_univ _)
  have hB_card : ((closedBall GΦ v (R - 1)).card : ℝ) ≤ (D : ℝ) ^ R + 1 := by
    have hnat : (closedBall GΦ v (R - 1)).card ≤ D ^ R := by
      have hR1 : R - 1 + 1 = R := by omega
      rw [closedBall_eq_biUnion_sphere GΦ v (R - 1), hR1]
      calc ((Finset.range R).biUnion (fun j ↦ sphere GΦ v j)).card
          ≤ ∑ j ∈ Finset.range R, (sphere GΦ v j).card := Finset.card_biUnion_le
        _ ≤ ∑ j ∈ Finset.range R, D ^ j := Finset.sum_le_sum fun j hj ↦ by
            rw [sphere_eq_sphereFinset]
            have hjr : j ≤ localScaler η d := by
              have := Finset.mem_range.mp hj; omega
            exact card_sphereFinset_ball_le hjr Φ v hT hdeg
        _ ≤ D ^ R := sum_pow_le_pow_of_two_le hD2 R
    have hreal : ((closedBall GΦ v (R - 1)).card : ℝ) ≤ (D : ℝ) ^ R := by exact_mod_cast hnat
    linarith
  have hind : ∀ ℓ : ℕ, ℓ ≤ S.card →
      ∀ (P : Finset Φ.verts) (hPS : P ⊆ S) (hcard : (S \ P).card = ℓ)
        (σ : P → Fin q) (hσ : IsFeasiblePinning GΦ Φ.lists P σ)
        (a b : Fin q)
        (ha : IsFeasibleColor GΦ Φ.lists P σ v a)
        (hb : IsFeasibleColor GΦ Φ.lists P σ v b),
        wassersteinOne
          (condSpinDist μΦ (insert v P) (insertPin P σ v a))
          (condSpinDist μΦ (insert v P) (insertPin P σ v b)) ≤
          (D : ℝ) ^ R + 1 + Real.exp (-κ * (R : ℝ)) * harmonicReal ℓ * childMax := by
    intro ℓ
    induction ℓ with
    | zero =>
      intro _ P hPS hcard σ hσ a b ha hb
      rw [harmonicReal_zero, mul_zero, zero_mul, add_zero]
      have hPeS : P = S := by
        have hsd : S \ P = ∅ := Finset.card_eq_zero.mp hcard
        exact Finset.Subset.antisymm hPS (Finset.sdiff_eq_empty_iff_subset.mp hsd)
      subst hPeS
      have hpa := isFeasiblePinning_insertPin_of_isFeasibleColor hvS ha
      have hpb := isFeasiblePinning_insertPin_of_isFeasibleColor hvS hb
      have hcompl := pinMass_compl_closedBall_eq_of_pin_sphere (by omega) Φ v σ hσ ha hb
      exact (wassersteinOne_le_card_of_pinMass_compl_eq
        (isProbDist_condSpinDist_uniformListColoringDist GΦ Φ.lists Φ.nonempty hpa)
        (isProbDist_condSpinDist_uniformListColoringDist GΦ Φ.lists Φ.nonempty hpb)
        (closedBall GΦ v (R - 1)) hcompl).trans hB_card
    | succ ℓ ih =>
      intro hℓS P hPS hcard σ hσ a b ha hb
      have hvP : v ∉ P := fun h ↦ hvS (hPS h)
      have hpa := isFeasiblePinning_insertPin_of_isFeasibleColor hvP ha
      have hpb := isFeasiblePinning_insertPin_of_isFeasibleColor hvP hb
      let μa := condSpinDist μΦ (insert v P) (insertPin P σ v a)
      let μb := condSpinDist μΦ (insert v P) (insertPin P σ v b)
      have hμa_pos : 0 < pinMass μΦ (insert v P) (insertPin P σ v a) :=
        (pinMass_uniformListColoringDist_pos_iff GΦ Φ.lists Φ.nonempty _ _).mpr hpa
      have hμb_pos : 0 < pinMass μΦ (insert v P) (insertPin P σ v b) :=
        (pinMass_uniformListColoringDist_pos_iff GΦ Φ.lists Φ.nonempty _ _).mpr hpb
      have hμa : IsProbDist μa := isProbDist_condSpinDist hμΦ hμa_pos
      have hμb : IsProbDist μb := isProbDist_condSpinDist hμΦ hμb_pos
      have hne_sdiff : (S \ P).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨u, huSP, hu_min⟩ := Finset.exists_min_image (S \ P)
        (fun x ↦ tvDistVec (singleSiteMarginal μa x) (singleSiteMarginal μb x)) hne_sdiff
      have htid_sum : ∑ x ∈ S \ P,
          tvDistVec (singleSiteMarginal μa x) (singleSiteMarginal μb x) ≤
          Real.exp (-κ * (R : ℝ)) := by
        have htid := local_tid_on_tree hη₀ hη₁ hd hq Φ v hT hdeg P hvP σ hσ ha hb
        have ha_m : ∀ x : Φ.verts, singleSiteMarginal μa x =
            listColoringMarginal GΦ Φ.lists (insert v P) (insertPin P σ v a) x := fun x ↦
          funext fun c ↦ singleSiteMarginal_condSpinDist_uniformListColoringDist
            GΦ Φ.lists Φ.nonempty hpa x c
        have hb_m : ∀ x : Φ.verts, singleSiteMarginal μb x =
            listColoringMarginal GΦ Φ.lists (insert v P) (insertPin P σ v b) x := fun x ↦
          funext fun c ↦ singleSiteMarginal_condSpinDist_uniformListColoringDist
            GΦ Φ.lists Φ.nonempty hpb x c
        exact (Finset.sum_congr rfl fun x _ ↦ by rw [ha_m x, hb_m x]).trans_le htid
      have htv_u : tvDistVec (singleSiteMarginal μa u) (singleSiteMarginal μb u) ≤
          Real.exp (-κ * (R : ℝ)) / ((ℓ : ℝ) + 1) := by
        have hmul : ((ℓ : ℝ) + 1) *
            tvDistVec (singleSiteMarginal μa u) (singleSiteMarginal μb u) ≤
            Real.exp (-κ * (R : ℝ)) := by
          calc ((ℓ : ℝ) + 1) *
                tvDistVec (singleSiteMarginal μa u) (singleSiteMarginal μb u)
              = ∑ _x ∈ S \ P,
                  tvDistVec (singleSiteMarginal μa u) (singleSiteMarginal μb u) := by
                rw [Finset.sum_const, nsmul_eq_mul, hcard]; push_cast; ring
            _ ≤ ∑ x ∈ S \ P,
                  tvDistVec (singleSiteMarginal μa x) (singleSiteMarginal μb x) :=
                Finset.sum_le_sum fun x hx ↦ hu_min x hx
            _ ≤ Real.exp (-κ * (R : ℝ)) := htid_sum
        exact (le_div_iff₀ (by positivity : (0 : ℝ) < (ℓ : ℝ) + 1)).mpr (by linarith)
      have huS : u ∈ S := (Finset.mem_sdiff.mp huSP).1
      have huP : u ∉ P := (Finset.mem_sdiff.mp huSP).2
      have huv : u ≠ v := fun h ↦ hvS (h ▸ huS)
      have hu_ins : u ∉ insert v P := by simp [huv, huP]
      obtain ⟨ω, hω_nn, hω_l, hω_r, hω_tv⟩ := exists_maximal_coupling
        (isProbDist_singleSiteMarginal hμa u) (isProbDist_singleSiteMarginal hμb u)
      let μ_f : Fin q → (Φ.verts → Fin q) → ℝ := fun c ↦
        condSpinDist μΦ (insert u (insert v P)) (insertPin (insert v P) (insertPin P σ v a) u c)
      let ν_f : Fin q → (Φ.verts → Fin q) → ℝ := fun d' ↦
        condSpinDist μΦ (insert u (insert v P)) (insertPin (insert v P) (insertPin P σ v b) u d')
      let B_prev : ℝ := (D : ℝ) ^ R + 1 + Real.exp (-κ * (R : ℝ)) * harmonicReal ℓ * childMax
      let M : Fin q × Fin q → ℝ := fun z ↦ B_prev + if z.1 ≠ z.2 then childMax else 0
      have hμ_f_prob : ∀ c, 0 < singleSiteMarginal μa u c → IsProbDist (μ_f c) := fun c hc ↦
        isProbDist_condSpinDist hμΦ (by
          rw [pinMass_insertPin_eq hμΦ.nonneg hu_ins c]; exact mul_pos hμa_pos hc)
      have hν_f_prob : ∀ d', 0 < singleSiteMarginal μb u d' → IsProbDist (ν_f d') := fun d' hd' ↦
        isProbDist_condSpinDist hμΦ (by
          rw [pinMass_insertPin_eq hμΦ.nonneg hu_ins d']; exact mul_pos hμb_pos hd')
      have hM_bd : ∀ c d' : Fin q, 0 < ω (c, d') → wassersteinOne (μ_f c) (ν_f d') ≤ M (c, d') := by
        intro c d' hωpos
        have hc_pos : 0 < singleSiteMarginal μa u c := lt_of_lt_of_le hωpos
          ((Finset.single_le_sum (fun d'' _ ↦ hω_nn (c, d''))
            (Finset.mem_univ d')).trans_eq (hω_l c))
        have hd_pos : 0 < singleSiteMarginal μb u d' := lt_of_lt_of_le hωpos
          ((Finset.single_le_sum (fun c' _ ↦ hω_nn (c', d'))
            (Finset.mem_univ c)).trans_eq (hω_r d'))
        have hpac : IsFeasiblePinning GΦ Φ.lists (insert u (insert v P))
            (insertPin (insert v P) (insertPin P σ v a) u c) :=
          (pinMass_uniformListColoringDist_pos_iff GΦ Φ.lists Φ.nonempty _ _).mp (by
            rw [pinMass_insertPin_eq hμΦ.nonneg hu_ins c]; exact mul_pos hμa_pos hc_pos)
        have hpbd : IsFeasiblePinning GΦ Φ.lists (insert u (insert v P))
            (insertPin (insert v P) (insertPin P σ v b) u d') :=
          (pinMass_uniformListColoringDist_pos_iff GΦ Φ.lists Φ.nonempty _ _).mp (by
            rw [pinMass_insertPin_eq hμΦ.nonneg hu_ins d']; exact mul_pos hμb_pos hd_pos)
        obtain ⟨fb, hfb, hfb_pin⟩ := hpbd
        have hfb_P : ∀ x : P, fb x.1 = σ x := fun x ↦ by
          have hne_u : x.1 ≠ u := fun h ↦ huP (h ▸ x.2)
          have hne_v : x.1 ≠ v := fun h ↦ hvP (h ▸ x.2)
          have h1 := hfb_pin ⟨x.1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem x.2)⟩
          rw [insertPin_apply_ne _ _ _ _ _ hne_u, insertPin_apply_ne _ _ _ _ _ hne_v] at h1
          exact h1
        have hfb_v : fb v = b := by
          have h1 := hfb_pin ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_self v P)⟩
          rw [insertPin_apply_ne _ _ _ _ _ huv.symm, insertPin_apply_self] at h1
          exact h1
        have hfb_u : fb u = d' := by
          have h1 := hfb_pin ⟨u, Finset.mem_insert_self u _⟩
          rwa [insertPin_apply_self] at h1
        have ⟨fa0, hfa0, _, hfa0_v⟩ := ha
        obtain ⟨fa', hfa', hfa'_v, hfa'_out⟩ := exists_properListColoring_replace_ball_pin
          (by omega : 2 ≤ R) (by omega : R - 1 ≤ localScaler η d) (by omega : 3 ≤ q - D)
          Φ v hdeg hfb (hfa0_v ▸ hfa0.1 v)
        have hfa'_P : ∀ x : P, fa' x.1 = σ x := fun x ↦
          (hfa'_out x.1 (notMem_closedBall_of_mem_sphereFinset GΦ v (by omega) (hPS x.2))).trans
            (hfb_P x)
        have hfa'_u : fa' u = d' :=
          (hfa'_out u (notMem_closedBall_of_mem_sphereFinset GΦ v (by omega) huS)).trans hfb_u
        let P' := insert u P
        let σ' := insertPin P σ u d'
        have hP'S : P' ⊆ S := Finset.insert_subset huS hPS
        have hP'card : (S \ P').card = ℓ := by
          have hsdiff : S \ P' = (S \ P).erase u := by
            ext x; simp only [P', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
            tauto
          rw [hsdiff, Finset.card_erase_of_mem huSP, hcard]; omega
        have hσ' : IsFeasiblePinning GΦ Φ.lists P' σ' :=
          isFeasiblePinning_insertPin_of_isFeasibleColor huP ⟨fb, hfb, hfb_P, hfb_u⟩
        have ha' : IsFeasibleColor GΦ Φ.lists P' σ' v a := by
          refine ⟨fa', hfa', fun x ↦ ?_, hfa'_v⟩
          dsimp only [σ', insertPin]
          split_ifs with hx
          · rw [hx, hfa'_u]
          · exact hfa'_P ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩
        have hb' : IsFeasibleColor GΦ Φ.lists P' σ' v b := by
          refine ⟨fb, hfb, fun x ↦ ?_, hfb_v⟩
          dsimp only [σ', insertPin]
          split_ifs with hx
          · rw [hx, hfb_u]
          · exact hfb_P ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩
        have hswap_congr : ∀ e : Fin q,
            condSpinDist μΦ (insert u (insert v P))
              (insertPin (insert v P) (insertPin P σ v e) u d') =
            condSpinDist μΦ (insert v P') (insertPin P' σ' v e) := fun e ↦ by
          refine condSpinDist_congr μΦ _ _ (fun z ↦ ?_) (fun z ↦ ?_)
          · have hz : z.1 ∈ insert v P' := by
              have hz2 := z.2
              simp only [P', Finset.mem_insert] at hz2 ⊢
              tauto
            refine ⟨hz, ?_⟩
            dsimp only [insertPin, σ']
            by_cases hzu : z.1 = u <;> by_cases hzv : z.1 = v
            · exact absurd (hzu.symm.trans hzv) huv
            · simp [hzu, huv]
            · simp [hzv, huv.symm]
            · simp [hzu, hzv]
          · have hz : z.1 ∈ insert u (insert v P) := by
              have hz2 := z.2
              simp only [P', Finset.mem_insert] at hz2 ⊢
              tauto
            refine ⟨hz, ?_⟩
            dsimp only [insertPin, σ']
            by_cases hzu : z.1 = u <;> by_cases hzv : z.1 = v
            · exact absurd (hzu.symm.trans hzv) huv
            · simp [hzu, huv]
            · simp [hzv, huv.symm]
            · simp [hzu, hzv]
        have hpad : IsFeasiblePinning GΦ Φ.lists (insert u (insert v P))
            (insertPin (insert v P) (insertPin P σ v a) u d') := by
          refine ⟨fa', hfa', fun z ↦ ?_⟩
          by_cases hzu : z.1 = u <;> by_cases hzv : z.1 = v
          · exact absurd (hzu.symm.trans hzv) huv
          · have hsub : z = ⟨u, Finset.mem_insert_self u _⟩ := Subtype.ext hzu
            rw [hsub, insertPin_apply_self, hfa'_u]
          · rw [insertPin_apply_ne _ _ _ _ z.2 hzu]
            have hzvP : z.1 ∈ insert v P := (Finset.mem_insert.mp z.2).resolve_left hzu
            have hsub : (⟨z.1, hzvP⟩ : ↥(insert v P)) =
                ⟨v, Finset.mem_insert_self v P⟩ := Subtype.ext hzv
            rw [hsub, insertPin_apply_self, hzv, hfa'_v]
          · rw [insertPin_apply_ne _ _ _ _ z.2 hzu, insertPin_apply_ne _ _ _ _ _ hzv]
            have hzvP : z.1 ∈ insert v P := (Finset.mem_insert.mp z.2).resolve_left hzu
            exact hfa'_P ⟨z.1, (Finset.mem_insert.mp hzvP).resolve_left hzv⟩
        have hih_bd : wassersteinOne (μ_f d') (ν_f d') ≤ B_prev := by
          change wassersteinOne
            (condSpinDist μΦ (insert u (insert v P))
              (insertPin (insert v P) (insertPin P σ v a) u d'))
            (condSpinDist μΦ (insert u (insert v P))
              (insertPin (insert v P) (insertPin P σ v b) u d')) ≤ B_prev
          rw [hswap_congr a, hswap_congr b]
          exact ih (by omega) P' hP'S hP'card σ' hσ' a b ha' hb'
        by_cases hcd : c = d'
        · subst hcd; simpa only [M, ne_eq, not_true_eq_false, ↓reduceIte, add_zero] using hih_bd
        · have htri := wassersteinOne_triangle
            (hμ_f_prob c hc_pos)
            (isProbDist_condSpinDist_uniformListColoringDist GΦ Φ.lists Φ.nonempty hpad)
            (hν_f_prob d' hd_pos)
          have hchild_eq := wassersteinOne_condSpinDist_insertPin_eq_pinSubInstance
            Φ (insert v P) (insertPin P σ v a) hpa hu_ins hpac hpad
          have hchild_le : wassersteinOne (μ_f c) (μ_f d') ≤ childMax := by
            rw [hchild_eq]
            have hpac' : IsFeasiblePinning
                (G.induce ((pinSubInstance Φ (insert v P) (insertPin P σ v a) hpa).verts : Set V))
                (pinSubInstance Φ (insert v P) (insertPin P σ v a) hpa).lists
                {⟨u.1, (mem_pinSubInstance_verts_iff _ _ _ _).mpr hu_ins⟩} (fun _ ↦ c) := by
              rw [isFeasiblePinning_iff_nonempty_pinExtensions]
              obtain ⟨f₁, hf₁, hf₁_pin⟩ := hpac
              refine ⟨fun y ↦ f₁ ⟨y.1, mem_verts_of_mem_pinSubInstance y.2⟩, ?_⟩
              rw [pinExtensions_eq_filter, Finset.mem_filter, mem_properListColorings,
                isProperListColoring_iff]
              refine ⟨⟨fun y ↦ (mem_pinSubInstance_lists_iff _ _ _ _ y _).mpr
                  ⟨hf₁.1 _, fun z hadj ↦ ?_⟩,
                fun y₁ y₂ hy ↦ hf₁.2 _ _ hy⟩, fun w ↦ ?_⟩
              · have hne : z.1 ≠ u := fun h ↦ hu_ins (h ▸ z.2)
                have h1 := hf₁_pin ⟨z.1, Finset.mem_insert_of_mem z.2⟩
                rw [insertPin_apply_ne _ _ _ _ _ hne] at h1
                rw [← h1]
                exact (hf₁.2 ⟨y.1, mem_verts_of_mem_pinSubInstance y.2⟩ z.1 hadj).symm
              · have hw : w.1.1 = u.1 := congrArg Subtype.val (Finset.mem_singleton.mp w.2)
                dsimp only
                rw [show (⟨w.1.1, mem_verts_of_mem_pinSubInstance w.1.2⟩ : Φ.verts) = u from
                  Subtype.ext hw]
                have h1 := hf₁_pin ⟨u, Finset.mem_insert_self u _⟩
                rwa [insertPin_apply_self] at h1
            have hpad' : IsFeasiblePinning
                (G.induce ((pinSubInstance Φ (insert v P) (insertPin P σ v a) hpa).verts : Set V))
                (pinSubInstance Φ (insert v P) (insertPin P σ v a) hpa).lists
                {⟨u.1, (mem_pinSubInstance_verts_iff _ _ _ _).mpr hu_ins⟩} (fun _ ↦ d') := by
              rw [isFeasiblePinning_iff_nonempty_pinExtensions]
              obtain ⟨f₁, hf₁, hf₁_pin⟩ := hpad
              refine ⟨fun y ↦ f₁ ⟨y.1, mem_verts_of_mem_pinSubInstance y.2⟩, ?_⟩
              rw [pinExtensions_eq_filter, Finset.mem_filter, mem_properListColorings,
                isProperListColoring_iff]
              refine ⟨⟨fun y ↦ (mem_pinSubInstance_lists_iff _ _ _ _ y _).mpr
                  ⟨hf₁.1 _, fun z hadj ↦ ?_⟩,
                fun y₁ y₂ hy ↦ hf₁.2 _ _ hy⟩, fun w ↦ ?_⟩
              · have hne : z.1 ≠ u := fun h ↦ hu_ins (h ▸ z.2)
                have h1 := hf₁_pin ⟨z.1, Finset.mem_insert_of_mem z.2⟩
                rw [insertPin_apply_ne _ _ _ _ _ hne] at h1
                rw [← h1]
                exact (hf₁.2 ⟨y.1, mem_verts_of_mem_pinSubInstance y.2⟩ z.1 hadj).symm
              · have hw : w.1.1 = u.1 := congrArg Subtype.val (Finset.mem_singleton.mp w.2)
                dsimp only
                rw [show (⟨w.1.1, mem_verts_of_mem_pinSubInstance w.1.2⟩ : Φ.verts) = u from
                  Subtype.ext hw]
                have h1 := hf₁_pin ⟨u, Finset.mem_insert_self u _⟩
                rwa [insertPin_apply_self] at h1
            exact (wassersteinOne_cond_singleton_le_colorWDist G _ _ hpac' hpad').trans
              (le_csSup hchildMax_bdd ⟨P, hPS, σ, hσ, a, ha, u, huSP, rfl⟩)
          simp only [M, ne_eq, hcd, not_false_eq_true, ↓reduceIte]
          linarith
      have hmix := wassersteinOne_mixture_le hω_nn hω_l hω_r hμ_f_prob hν_f_prob
        (condSpinDist_decomp_insertPin hμΦ hμa_pos hu_ins)
        (condSpinDist_decomp_insertPin hμΦ hμb_pos hu_ins) hM_bd
      have hsum_ω : ∑ z : Fin q × Fin q, ω z = 1 := by
        rw [Fintype.sum_prod_type]
        simp_rw [hω_l]
        exact (isProbDist_singleSiteMarginal hμa u).sum_eq_one
      have hsum_M : ∑ z : Fin q × Fin q, ω z * M z =
          B_prev + tvDistVec (singleSiteMarginal μa u) (singleSiteMarginal μb u) * childMax := by
        calc ∑ z : Fin q × Fin q, ω z * (B_prev + if z.1 ≠ z.2 then childMax else 0)
            = (∑ z : Fin q × Fin q, ω z) * B_prev +
                (∑ z : Fin q × Fin q, if z.1 ≠ z.2 then ω z else 0) * childMax := by
              simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_mul]
              congr 1
              refine Finset.sum_congr rfl fun z _ ↦ ?_
              split_ifs <;> ring
          _ = B_prev +
              tvDistVec (singleSiteMarginal μa u) (singleSiteMarginal μb u) * childMax := by
              rw [hsum_ω, one_mul, hω_tv]
      calc wassersteinOne μa μb
          ≤ B_prev + tvDistVec (singleSiteMarginal μa u) (singleSiteMarginal μb u) * childMax :=
            hmix.trans_eq hsum_M
        _ ≤ B_prev + (Real.exp (-κ * (R : ℝ)) / ((ℓ : ℝ) + 1)) * childMax := by
            gcongr
        _ = (D : ℝ) ^ R + 1 + Real.exp (-κ * (R : ℝ)) * harmonicReal (ℓ + 1) * childMax := by
            rw [harmonicReal_succ]; dsimp only [B_prev]; ring
  refine colorWDist_le fun a b ha hb ↦ ?_
  let σ0 : (∅ : Finset Φ.verts) → Fin q := fun x ↦ False.elim (Finset.notMem_empty _ x.2)
  have hσ0 : IsFeasiblePinning GΦ Φ.lists ∅ σ0 := by
    obtain ⟨f, hf⟩ := Φ.nonempty
    exact ⟨f, mem_properListColorings.mp hf, fun x ↦ False.elim (Finset.notMem_empty _ x.2)⟩
  have ha0 : IsFeasibleColor GΦ Φ.lists ∅ σ0 v a := by
    obtain ⟨f, hf, hfv⟩ := ha
    exact ⟨f, hf, fun x ↦ False.elim (Finset.notMem_empty _ x.2),
      hfv ⟨v, Finset.mem_singleton_self v⟩⟩
  have hb0 : IsFeasibleColor GΦ Φ.lists ∅ σ0 v b := by
    obtain ⟨f, hf, hfv⟩ := hb
    exact ⟨f, hf, fun x ↦ False.elim (Finset.notMem_empty _ x.2),
      hfv ⟨v, Finset.mem_singleton_self v⟩⟩
  have hcongr_e : ∀ e : Fin q,
      condSpinDist μΦ {v} (fun _ ↦ e) = condSpinDist μΦ (insert v ∅) (insertPin ∅ σ0 v e) :=
    fun e ↦ condSpinDist_congr μΦ _ _
      (fun z ↦ ⟨z.2, by
        have hsub : (⟨z.1, z.2⟩ : ↥(insert v (∅ : Finset Φ.verts))) =
            ⟨v, Finset.mem_insert_self v ∅⟩ := Subtype.ext (Finset.mem_singleton.mp z.2)
        rw [hsub, insertPin_apply_self]⟩)
      (fun z ↦ ⟨z.2, by
        have hsub : z = ⟨v, Finset.mem_insert_self v (∅ : Finset Φ.verts)⟩ :=
          Subtype.ext (Finset.mem_singleton.mp z.2)
        rw [hsub, insertPin_apply_self]⟩)
  have hbase := hind S.card le_rfl ∅ (Finset.empty_subset S) (by simp) σ0 hσ0 a b ha0 hb0
  rw [hcongr_e a, hcongr_e b]
  have hScard : S.card ≤ D ^ R := card_sphereFinset_ball_le (by omega) Φ v hT hdeg
  have hHmono : harmonicReal S.card ≤ harmonicReal (D ^ R) := harmonicReal_mono hScard
  refine hbase.trans ?_
  have hexp_nn : 0 ≤ Real.exp (-κ * (R : ℝ)) := (Real.exp_pos _).le
  gcongr

end WassersteinRecursionProof

end Papers.arxiv_2610_25391
