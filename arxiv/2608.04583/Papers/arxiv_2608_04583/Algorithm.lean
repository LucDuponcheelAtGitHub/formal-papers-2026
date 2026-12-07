module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Bülte, Philip Mayer, Lars Müller,
   Petra Mutzel, "A Separator-based Algorithm for the Graph Edit Distance Problem",
   arXiv:2608.04583, https://arxiv.org/abs/2608.04583. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04583.Defs
public import Papers.arxiv_2608_04583.Separator

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm 1 (`SR-GED`): Definition, Exact Correctness, and Auxiliary Memory Bounds

This module formalizes Algorithm 1 (`SR-GED`, `alg:sr-ged`, `main.tex:394-421`), its exact
correctness theorem (`main.tex:486-509`), the coupled step-count and auxiliary-memory cost models
`srGedTime` and `srGedSpace` (`main.tex:542-559`, `main.tex:647-650`), and the general `O(n^3)`
and balanced `O(n^2 log n)` auxiliary-memory bounds (`main.tex:647-650`).

## Main definitions

* `Papers.arxiv_2608_04583.NonemptySeparatorSplit`: a nonempty separator `S` and bipartition
  `V₁ ⊔ V₂ = Sᶜ` of `G` with no cross-edges (`main.tex:401-403`).
* `Papers.arxiv_2608_04583.SeparatorStrategy` and
  `Papers.arxiv_2608_04583.balancedSeparatorStrategy`: separator-finding rule for `SR-GED`.
* `Papers.arxiv_2608_04583.srGedFin` and `Papers.arxiv_2608_04583.srGed`: the recursive
  `SR-GED` algorithm (`alg:sr-ged`).
* `Papers.arxiv_2608_04583.SrGedCostParams`, `Papers.arxiv_2608_04583.srGedTime`,
  `Papers.arxiv_2608_04583.srGedSpace`: exact step-count and stack-memory models coupled to
  `srGedFin`'s recursion tree.

## Main results

* `Papers.arxiv_2608_04583.srGedFin_eq_ged` and `Papers.arxiv_2608_04583.srGed_eq_ged`
  (Theorem Correctness, `main.tex:486-509`): `SR-GED` computes `GED` exactly.
* `Papers.arxiv_2608_04583.srGedSpace_general_bound` (`O(n^3)`) and
  `Papers.arxiv_2608_04583.srGedSpace_balanced_bound` (`O(n^2 log n)`, `main.tex:647-650`).
-/

public section

namespace Papers.arxiv_2608_04583

open scoped NNReal BigOperators

/-! ### 1. Separator Strategies and Canonical Index Helpers -/

section SeparatorStrategies

/-- A nonempty separator split `(S, V₁, V₂)` of a graph `G`, matching lines 5–7 of Algorithm 1
(`main.tex:401-403`). -/
structure NonemptySeparatorSplit {V : Type*} (G : SimpleGraph V) where
  /-- The separator vertex set `S ⊆ V`. -/
  S : Set V
  /-- First part of the induced bipartition of `G - S`. -/
  V₁ : Set V
  /-- Second part of the induced bipartition of `G - S`. -/
  V₂ : Set V
  /-- `S` is nonempty (line 5 of Algorithm 1, ensuring strict size decrease). -/
  S_nonempty : S.Nonempty
  /-- `(S, V₁, V₂)` is a valid separator partition of `G`. -/
  isPartition : IsSeparatorPartition G S V₁ V₂

/-- A separator-selection strategy for `SR-GED` on `Fin n` graphs with base-case threshold `n₀`
(`main.tex:398, 401-403`). -/
structure SeparatorStrategy where
  /-- Base-case size threshold `n₀` below which `SR-GED` solves by direct enumeration. -/
  threshold : ℕ
  /-- Choice of a nonempty separator split for any graph of size `n > threshold`. -/
  choose : ∀ {n : ℕ} (G : SimpleGraph (Fin n)), threshold < n → NonemptySeparatorSplit G

/-- Canonical strategy selecting a nonempty `α`-separator of size at most `s(n)` whenever `G` is
`(α, s)`-balanced-separable (`α < 1`, `s` non-decreasing), and falling back to `Set.univ`
otherwise (`main.tex:401-403, 543-547`). -/
@[expose]
noncomputable def balancedSeparatorStrategy (α : ℝ) (s : ℕ → ℕ) (threshold : ℕ) :
    SeparatorStrategy where
  threshold := threshold
  choose := fun {n} G hn ↦ by
    classical
    have hpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hn
    have : Nonempty (Fin n) := ⟨⟨0, hpos⟩⟩
    by_cases hbal : ∃ S : Set (Fin n), S.Nonempty ∧ IsAlphaSeparator G α S ∧ S.ncard ≤ s n
    · let S := Classical.choose hbal
      have hS := Classical.choose_spec hbal
      have hpart := hS.2.1.exists_partition
      let V₁ := Classical.choose hpart
      have hV₁ := Classical.choose_spec hpart
      let V₂ := Classical.choose hV₁
      have hV₂ := Classical.choose_spec hV₁
      exact ⟨S, V₁, V₂, hS.1, hV₂.1⟩
    · exact ⟨Set.univ, ∅, ∅, Set.univ_nonempty,
        ⟨Set.empty_disjoint _, by simp, fun _ _ h ↦ h.elim⟩⟩

/-- When `G` is `(α, s)`-balanced-separable (`α < 1`, `Monotone s`), the canonical
`balancedSeparatorStrategy` produces a nonempty `α`-separator of size at most `s(n)`. -/
theorem balancedSeparatorStrategy_spec {n : ℕ} {G : SimpleGraph (Fin n)} {α : ℝ} {s : ℕ → ℕ}
    {threshold : ℕ} (hn : threshold < n) (hα : α < 1) (hs : Monotone s)
    (hG : IsAlphaBalancedSeparable G α s) :
    let split := (balancedSeparatorStrategy α s threshold).choose G hn
    split.S.ncard ≤ s n ∧
      (split.V₁.ncard : ℝ) ≤ α * (n : ℝ) ∧
      (split.V₂.ncard : ℝ) ≤ α * (n : ℝ) := by
  classical
  have hpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hn
  have : Nonempty (Fin n) := ⟨⟨0, hpos⟩⟩
  have hex : ∃ S : Set (Fin n), S.Nonempty ∧ IsAlphaSeparator G α S ∧ S.ncard ≤ s n := by
    simpa [Nat.card_fin] using hG.exists_nonempty_alphaSeparator hα hs
  dsimp only [balancedSeparatorStrategy]
  simp only [hex, ↓reduceDIte]
  have hS := Classical.choose_spec hex
  have hpart := hS.2.1.exists_partition
  have hV₁ := Classical.choose_spec hpart
  have hV₂ := Classical.choose_spec hV₁
  refine ⟨hS.2.2, ?_, ?_⟩
  · simpa [Nat.card_fin] using hV₂.2.1
  · simpa [Nat.card_fin] using hV₂.2.2

/-- Both parts of a `NonemptySeparatorSplit` are strictly smaller than `n`. -/
theorem ncard_lt_of_nonemptySeparatorSplit {n : ℕ} {G : SimpleGraph (Fin n)}
    (split : NonemptySeparatorSplit G) :
    split.V₁.ncard < n ∧ split.V₂.ncard < n := by
  have hSpos : 0 < split.S.ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr split.S_nonempty
  have hsum : split.V₁.ncard + split.V₂.ncard + split.S.ncard = n := by
    have hc := Set.ncard_add_ncard_compl split.S (Set.toFinite _)
    rw [← split.isPartition.union_eq,
      Set.ncard_union_eq split.isPartition.disjoint (Set.toFinite _) (Set.toFinite _),
      Nat.card_fin] at hc
    omega
  omega

/-- Canonical equivalence from `Fin s.ncard` to a finite set `s : Set α`. -/
noncomputable def finNcardEquiv {α : Type*} [Finite α] (s : Set α) : Fin s.ncard ≃ s := by
  let _ : Fintype s := Fintype.ofFinite s
  exact (finCongr (by rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card])).trans
    (Fintype.equivFin s).symm

/-- Canonical equivalence from `Fin k` to `s` when `s.ncard = k`. -/
noncomputable def finOfNcardEq {α : Type*} [Finite α] (s : Set α) {k : ℕ}
    (hk : s.ncard = k) : Fin k ≃ s :=
  (finCongr hk.symm).trans (finNcardEquiv s)

/-- Cardinality of the second target block `(Set.range ψ)ᶜ \ W₁` equals `split.V₂.ncard`. -/
theorem ncard_compl_sdiff_eq {n : ℕ} {G : SimpleGraph (Fin n)}
    (split : NonemptySeparatorSplit G) (ψ : split.S ↪ Fin n)
    {W₁ : Finset (Fin n)} (hsub : (W₁ : Set (Fin n)) ⊆ (Set.range ψ)ᶜ)
    (hcard : W₁.card = split.V₁.ncard) :
    ((Set.range ψ)ᶜ \ (W₁ : Set (Fin n))).ncard = split.V₂.ncard := by
  have hS : split.S.ncard = (Set.range ψ).ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (Equiv.ofInjective ψ ψ.injective)
  have hWr : (Set.range ψ)ᶜ.ncard + split.S.ncard = n := by
    have h1 := Set.ncard_add_ncard_compl (Set.range ψ) (Set.toFinite _)
    rw [Nat.card_fin] at h1
    omega
  have hV : split.V₁.ncard + split.V₂.ncard + split.S.ncard = n := by
    have h1 := Set.ncard_add_ncard_compl split.S (Set.toFinite _)
    rw [← split.isPartition.union_eq,
      Set.ncard_union_eq split.isPartition.disjoint (Set.toFinite _) (Set.toFinite _),
      Nat.card_fin] at h1
    omega
  have hW₁ : (W₁ : Set (Fin n)).ncard = split.V₁.ncard := by
    rw [Set.ncard_coe_finset]; exact hcard
  have hdiff := Set.ncard_sdiff hsub (Set.toFinite _)
  rw [hW₁] at hdiff
  omega

end SeparatorStrategies

/-! ### 2. Algorithm 1 (`SR-GED`) and Exact Correctness (`main.tex:394-509`) -/

section SrGedAlgorithm

/-- **Algorithm 1 (`SR-GED`, `alg:sr-ged`, `main.tex:394-421`)** on `Fin n` graphs:
recursively computes the Graph Edit Distance by finding a nonempty separator `S` and bipartition
`V₁ ⊔ V₂ = V \ S`, enumerating all embeddings `ψ : S ↪ Fin n`, adapting node edit costs to
`c_V^ψ`, enumerating all bipartitions `W₁ ⊔ W₂ = Fin n \ im(ψ)` with `|W₁| = |V₁|`, calling
`srGedFin` recursively on `(G[V₁], H[W₁])` and `(G[V₂], H[W₂])`, and adding `c(ψ) + c_δ^+(W₁)`. -/
noncomputable def srGedFin (strat : SeparatorStrategy)
    (n : ℕ) (G H : SimpleGraph (Fin n)) (cV : Fin n → Fin n → ℝ≥0)
    (cE : EdgeEditCost G H) : ℝ≥0 :=
    if hn : strat.threshold < n then
      let split := strat.choose G hn
      let n₁ := split.V₁.ncard
      let n₂ := split.V₂.ncard
      have hlt : n₁ < n ∧ n₂ < n := ncard_lt_of_nonemptySeparatorSplit split
      let eV₁ : Fin n₁ ≃ split.V₁ := finNcardEquiv split.V₁
      let eV₂ : Fin n₂ ≃ split.V₂ := finNcardEquiv split.V₂
      ⨅ ψ : split.S ↪ Fin n,
        let cPsi := partialInducedEditCost cV cE ψ
        let cV' := adaptedNodeEditCost cV cE ψ
        let Wr : Set (Fin n) := (Set.range ψ)ᶜ
        ⨅ W₁ : {W₁ : Finset (Fin n) // (W₁ : Set (Fin n)) ⊆ Wr ∧ W₁.card = n₁},
          let W₂ : Set (Fin n) := Wr \ (W₁.1 : Set (Fin n))
          have hW₁_card : (W₁.1 : Set (Fin n)).ncard = n₁ := by
            rw [Set.ncard_coe_finset]; exact W₁.2.2
          have hW₂_card : W₂.ncard = n₂ := ncard_compl_sdiff_eq split ψ W₁.2.1 W₁.2.2
          let eW₁ : Fin n₁ ≃ (W₁.1 : Set (Fin n)) := finOfNcardEq (W₁.1 : Set (Fin n)) hW₁_card
          let eW₂ : Fin n₂ ≃ W₂ := finOfNcardEq W₂ hW₂_card
          let c₁ := srGedFin strat n₁
            (G.comap (fun i ↦ (eV₁ i).1)) (H.comap (fun i ↦ (eW₁ i).1))
            (fun i j ↦ cV' (eV₁ i).1 (eW₁ j).1)
            (cE.comap (fun i ↦ (eV₁ i).1) (fun i ↦ (eW₁ i).1))
          let c₂ := srGedFin strat n₂
            (G.comap (fun i ↦ (eV₂ i).1)) (H.comap (fun i ↦ (eW₂ i).1))
            (fun i j ↦ cV' (eV₂ i).1 (eW₂ j).1)
            (cE.comap (fun i ↦ (eV₂ i).1) (fun i ↦ (eW₂ i).1))
          let _ : Fintype (W₁.1 : Set (Fin n)) := Fintype.ofFinite _
          let _ : Fintype W₂ := Fintype.ofFinite _
          let cCut := ∑ w₁ : (W₁.1 : Set (Fin n)), ∑ w₂ : W₂, cE.insCost s(w₁.1, w₂.1)
          cPsi + c₁ + c₂ + cCut
    else
      ged G H cV cE
termination_by n
decreasing_by
  · exact hlt.1
  · exact hlt.2

/-- Recursive unfolding of `srGedFin` when `strat.threshold < n`. -/
theorem srGedFin_of_lt (strat : SeparatorStrategy) {n : ℕ} (G H : SimpleGraph (Fin n))
    (cV : Fin n → Fin n → ℝ≥0) (cE : EdgeEditCost G H) (hn : strat.threshold < n) :
    let split := strat.choose G hn
    let n₁ := split.V₁.ncard
    let n₂ := split.V₂.ncard
    let eV₁ : Fin n₁ ≃ split.V₁ := finNcardEquiv split.V₁
    let eV₂ : Fin n₂ ≃ split.V₂ := finNcardEquiv split.V₂
    srGedFin strat n G H cV cE =
      ⨅ ψ : split.S ↪ Fin n,
        let cPsi := partialInducedEditCost cV cE ψ
        let cV' := adaptedNodeEditCost cV cE ψ
        let Wr : Set (Fin n) := (Set.range ψ)ᶜ
        ⨅ W₁ : {W₁ : Finset (Fin n) // (W₁ : Set (Fin n)) ⊆ Wr ∧ W₁.card = n₁},
          let W₂ : Set (Fin n) := Wr \ (W₁.1 : Set (Fin n))
          have hW₁_card : (W₁.1 : Set (Fin n)).ncard = n₁ := by
            rw [Set.ncard_coe_finset]; exact W₁.2.2
          have hW₂_card : W₂.ncard = n₂ := ncard_compl_sdiff_eq split ψ W₁.2.1 W₁.2.2
          let eW₁ : Fin n₁ ≃ (W₁.1 : Set (Fin n)) :=
            finOfNcardEq (W₁.1 : Set (Fin n)) hW₁_card
          let eW₂ : Fin n₂ ≃ W₂ := finOfNcardEq W₂ hW₂_card
          let c₁ := srGedFin strat n₁
            (G.comap (fun i ↦ (eV₁ i).1)) (H.comap (fun i ↦ (eW₁ i).1))
            (fun i j ↦ cV' (eV₁ i).1 (eW₁ j).1)
            (cE.comap (fun i ↦ (eV₁ i).1) (fun i ↦ (eW₁ i).1))
          let c₂ := srGedFin strat n₂
            (G.comap (fun i ↦ (eV₂ i).1)) (H.comap (fun i ↦ (eW₂ i).1))
            (fun i j ↦ cV' (eV₂ i).1 (eW₂ j).1)
            (cE.comap (fun i ↦ (eV₂ i).1) (fun i ↦ (eW₂ i).1))
          let _ : Fintype (W₁.1 : Set (Fin n)) := Fintype.ofFinite _
          let _ : Fintype W₂ := Fintype.ofFinite _
          let cCut := ∑ w₁ : (W₁.1 : Set (Fin n)), ∑ w₂ : W₂, cE.insCost s(w₁.1, w₂.1)
          cPsi + c₁ + c₂ + cCut := by
  rw [srGedFin]
  simp only [hn, ↓reduceDIte]

/-- Base-case unfolding of `srGedFin` when `n ≤ strat.threshold`. -/
theorem srGedFin_of_le (strat : SeparatorStrategy) {n : ℕ} (G H : SimpleGraph (Fin n))
    (cV : Fin n → Fin n → ℝ≥0) (cE : EdgeEditCost G H) (hn : ¬ strat.threshold < n) :
    srGedFin strat n G H cV cE = ged G H cV cE :=
  by rw [srGedFin]; exact (by simp only [hn, ↓reduceDIte] :
    (if h : strat.threshold < n then _ else ged G H cV cE) = ged G H cV cE)

/-- General polymorphic wrapper of Algorithm 1 (`SR-GED`) on arbitrary finite graphs `G` and `H`
with `|V| = |W|`. -/
noncomputable def srGed {V W : Type*} [Fintype V] [Fintype W] (strat : SeparatorStrategy)
    (G : SimpleGraph V) (H : SimpleGraph W) (cV : V → W → ℝ≥0) (cE : EdgeEditCost G H)
    (hcard : Fintype.card V = Fintype.card W) : ℝ≥0 :=
  let eV : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let eW : Fin (Fintype.card V) ≃ W := (finCongr hcard).trans (Fintype.equivFin W).symm
  srGedFin strat (Fintype.card V) (G.comap eV) (H.comap eW)
    (fun i j ↦ cV (eV i) (eW j)) (cE.comap eV eW)

/-- **Theorem (Correctness)** (`main.tex:486-509`): for any separator strategy `strat`, `srGedFin`
computes the exact Graph Edit Distance `GED(G, H, c_V, c_E)`. -/
theorem srGedFin_eq_ged (strat : SeparatorStrategy) :
    ∀ (n : ℕ) (G H : SimpleGraph (Fin n)) (cV : Fin n → Fin n → ℝ≥0) (cE : EdgeEditCost G H),
      srGedFin strat n G H cV cE = ged G H cV cE := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G H cV cE
    rw [srGedFin]
    by_cases hn : strat.threshold < n
    · simp only [hn, ↓reduceDIte]
      let split := strat.choose G hn
      let n₁ := split.V₁.ncard
      let n₂ := split.V₂.ncard
      have hlt : n₁ < n ∧ n₂ < n := ncard_lt_of_nonemptySeparatorSplit split
      let eV₁ : Fin n₁ ≃ split.V₁ := finNcardEquiv split.V₁
      let eV₂ : Fin n₂ ≃ split.V₂ := finNcardEquiv split.V₂
      let _ : Fintype (split.Sᶜ : Set (Fin n)) := Fintype.ofFinite _
      rw [ged_eq_iInf_adapted cV cE rfl split.S]
      refine iInf_congr (fun ψ ↦ ?_)
      classical
      let cPsi := partialInducedEditCost cV cE ψ
      let cV' := adaptedNodeEditCost cV cE ψ
      let Wr : Set (Fin n) := (Set.range ψ)ᶜ
      let _ : Fintype Wr := Fintype.ofFinite Wr
      let V₁sub : Set (split.Sᶜ : Set (Fin n)) := {x | x.1 ∈ split.V₁}
      let _ : Fintype V₁sub := Fintype.ofFinite V₁sub
      let _ : Fintype (V₁subᶜ : Set (split.Sᶜ : Set (Fin n))) := Fintype.ofFinite _
      have hnoSub : ∀ ⦃x y : (split.Sᶜ : Set (Fin n))⦄,
          x ∈ V₁sub → y ∉ V₁sub → ¬ (G.induce split.Sᶜ).Adj x y := by
        intro x y hx hy hadj
        have hyU : y.1 ∈ split.V₁ ∪ split.V₂ := split.isPartition.union_eq.symm ▸ y.2
        have hy2 : y.1 ∈ split.V₂ := hyU.resolve_left hy
        exact split.isPartition.no_edges hx hy2 hadj
      have hcard_r : Fintype.card (split.Sᶜ : Set (Fin n)) = Fintype.card Wr := by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
          Nat.card_coe_set_eq, Nat.card_coe_set_eq]
        have hS : split.S.ncard = (Set.range ψ).ncard := by
          rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
          exact Nat.card_congr (Equiv.ofInjective ψ ψ.injective)
        have h1 := Set.ncard_add_ncard_compl split.S (Set.toFinite _)
        have h2 := Set.ncard_add_ncard_compl (Set.range ψ) (Set.toFinite _)
        change split.Sᶜ.ncard = (Set.range ψ)ᶜ.ncard
        omega
      rw [ged_disjoint_union (G := G.induce split.Sᶜ) (H := H.induce Wr)
        (fun v w ↦ cV' v.1 w.1) (cE.induce split.Sᶜ Wr) hcard_r hnoSub]
      have hcard_V₁sub : Fintype.card V₁sub = n₁ := by
        have e : V₁sub ≃ split.V₁ :=
          { toFun := fun x ↦ ⟨x.1.1, x.2⟩
            invFun := fun y ↦ ⟨⟨y.1, split.isPartition.union_eq ▸ Or.inl y.2⟩, y.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        rw [Fintype.card_congr e, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      let ePart :
          {W₁ : Finset (Fin n) // (W₁ : Set (Fin n)) ⊆ Wr ∧ W₁.card = n₁} ≃
            {W₁ : Finset Wr // W₁.card = Fintype.card V₁sub} :=
        { toFun := fun ⟨W₁, hsub, hc⟩ ↦
            ⟨W₁.attach.map ⟨fun (x : {a : Fin n // a ∈ W₁}) ↦ (⟨x.1, hsub x.2⟩ : Wr),
              fun x y h ↦ Subtype.ext (congrArg (fun z : Wr ↦ z.1) h)⟩,
             by rw [Finset.card_map, Finset.card_attach, hc, hcard_V₁sub]⟩
          invFun := fun ⟨W₁, hc⟩ ↦
            ⟨W₁.map ⟨Subtype.val, Subtype.val_injective⟩,
             by
               intro x hx
               rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨y, _, rfl⟩
               exact y.2,
             by rw [Finset.card_map, hc, hcard_V₁sub]⟩
          left_inv := fun ⟨W₁, hsub, _⟩ ↦ by
            apply Subtype.ext
            ext x
            constructor
            · intro hx
              rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
              rcases Finset.mem_map.mp hy with ⟨z, _, hz⟩
              have hEq : z.1 = y.1 := congrArg Subtype.val hz
              change y.1 ∈ W₁
              rw [← hEq]
              exact z.2
            · intro hx
              refine Finset.mem_map.mpr ⟨⟨x, hsub hx⟩, ?_, rfl⟩
              exact Finset.mem_map.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩
          right_inv := fun ⟨W₁, _⟩ ↦ by
            apply Subtype.ext
            ext ⟨x, hx⟩
            constructor
            · intro hmem
              rcases Finset.mem_map.mp hmem with ⟨z, _, hz⟩
              have hzx : z.1 = x := congrArg Subtype.val hz
              rcases Finset.mem_map.mp z.2 with ⟨w, hw, hzw⟩
              have hwx : w = ⟨x, hx⟩ := Subtype.ext (hzw.trans hzx)
              exact hwx ▸ hw
            · intro hmem
              have hx' : x ∈ W₁.map ⟨Subtype.val, Subtype.val_injective⟩ :=
                Finset.mem_map.mpr ⟨⟨x, hx⟩, hmem, rfl⟩
              exact Finset.mem_map.mpr ⟨⟨x, hx'⟩, Finset.mem_attach _ _, rfl⟩ }
      have hcard_le_Wr : Fintype.card V₁sub ≤ Fintype.card Wr := by
        rw [← hcard_r]; exact Fintype.card_subtype_le _
      obtain ⟨W₀, -, hW₀⟩ :=
        Finset.exists_subset_card_eq (s := (Finset.univ : Finset Wr)) hcard_le_Wr
      have : Nonempty {W₁ : Finset Wr // W₁.card = Fintype.card V₁sub} := ⟨⟨W₀, hW₀⟩⟩
      have hpull :
          cPsi + ⨅ W₁ : {W₁ : Finset Wr // W₁.card = Fintype.card V₁sub},
            (ged ((G.induce split.Sᶜ).induce V₁sub) ((H.induce Wr).induce (W₁.1 : Set Wr))
                (fun v w ↦ cV' v.1.1 w.1.1)
                ((cE.induce split.Sᶜ Wr).induce V₁sub (W₁.1 : Set Wr)) +
              ged ((G.induce split.Sᶜ).induce V₁subᶜ) ((H.induce Wr).induce (W₁.1 : Set Wr)ᶜ)
                (fun v w ↦ cV' v.1.1 w.1.1)
                ((cE.induce split.Sᶜ Wr).induce V₁subᶜ (W₁.1 : Set Wr)ᶜ) +
              cutInsertCost (cE.induce split.Sᶜ Wr) (W₁.1 : Set Wr)) =
          ⨅ W₁ : {W₁ : Finset Wr // W₁.card = Fintype.card V₁sub},
            (cPsi +
              (ged ((G.induce split.Sᶜ).induce V₁sub) ((H.induce Wr).induce (W₁.1 : Set Wr))
                (fun v w ↦ cV' v.1.1 w.1.1)
                ((cE.induce split.Sᶜ Wr).induce V₁sub (W₁.1 : Set Wr)) +
              ged ((G.induce split.Sᶜ).induce V₁subᶜ) ((H.induce Wr).induce (W₁.1 : Set Wr)ᶜ)
                (fun v w ↦ cV' v.1.1 w.1.1)
                ((cE.induce split.Sᶜ Wr).induce V₁subᶜ (W₁.1 : Set Wr)ᶜ) +
              cutInsertCost (cE.induce split.Sᶜ Wr) (W₁.1 : Set Wr))) := by
        obtain ⟨W₀', hW₀'⟩ := exists_eq_ciInf_of_finite
          (f := fun W₁ : {W₁ : Finset Wr // W₁.card = Fintype.card V₁sub} ↦
            ged ((G.induce split.Sᶜ).induce V₁sub) ((H.induce Wr).induce (W₁.1 : Set Wr))
              (fun v w ↦ cV' v.1.1 w.1.1)
              ((cE.induce split.Sᶜ Wr).induce V₁sub (W₁.1 : Set Wr)) +
            ged ((G.induce split.Sᶜ).induce V₁subᶜ) ((H.induce Wr).induce (W₁.1 : Set Wr)ᶜ)
              (fun v w ↦ cV' v.1.1 w.1.1)
              ((cE.induce split.Sᶜ Wr).induce V₁subᶜ (W₁.1 : Set Wr)ᶜ) +
            cutInsertCost (cE.induce split.Sᶜ Wr) (W₁.1 : Set Wr))
        apply le_antisymm
        · exact le_ciInf (fun W₁ ↦ add_le_add le_rfl (ciInf_le (OrderBot.bddBelow _) W₁))
        · rw [← hW₀']
          exact ciInf_le (OrderBot.bddBelow _) W₀'
      rw [hpull]
      refine ePart.iInf_congr (fun W₁ ↦ ?_)
      let W₂ : Set (Fin n) := Wr \ (W₁.1 : Set (Fin n))
      have hW₁_card : (W₁.1 : Set (Fin n)).ncard = n₁ := by
        rw [Set.ncard_coe_finset]; exact W₁.2.2
      have hW₂_card : W₂.ncard = n₂ := ncard_compl_sdiff_eq split ψ W₁.2.1 W₁.2.2
      let eW₁ : Fin n₁ ≃ (W₁.1 : Set (Fin n)) := finOfNcardEq (W₁.1 : Set (Fin n)) hW₁_card
      let eW₂ : Fin n₂ ≃ W₂ := finOfNcardEq W₂ hW₂_card
      let _ : Fintype (W₁.1 : Set (Fin n)) := Fintype.ofFinite _
      let _ : Fintype W₂ := Fintype.ofFinite _
      let _ : Fintype ((ePart W₁).1 : Set Wr) := Fintype.ofFinite _
      let _ : Fintype (((ePart W₁).1 : Set Wr)ᶜ : Set Wr) := Fintype.ofFinite _
      have heq1 :
          srGedFin strat n₁
            (G.comap (fun i ↦ (eV₁ i).1)) (H.comap (fun i ↦ (eW₁ i).1))
            (fun i j ↦ cV' (eV₁ i).1 (eW₁ j).1)
            (cE.comap (fun i ↦ (eV₁ i).1) (fun i ↦ (eW₁ i).1)) =
          ged ((G.induce split.Sᶜ).induce V₁sub) ((H.induce Wr).induce ((ePart W₁).1 : Set Wr))
            (fun v w ↦ cV' v.1.1 w.1.1)
            ((cE.induce split.Sᶜ Wr).induce V₁sub ((ePart W₁).1 : Set Wr)) := by
        rw [ih n₁ hlt.1]
        let eV1' : Fin n₁ ≃ V₁sub :=
          eV₁.trans
            { toFun := fun v ↦ ⟨⟨v.1, split.isPartition.union_eq ▸ Or.inl v.2⟩, v.2⟩
              invFun := fun v ↦ ⟨v.1.1, v.2⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
        let eW1' : Fin n₁ ≃ ((ePart W₁).1 : Set Wr) :=
          eW₁.trans
            { toFun := fun w ↦
                ⟨⟨w.1, W₁.2.1 w.2⟩, by
                  change ⟨w.1, W₁.2.1 w.2⟩ ∈ (ePart W₁).1
                  simp only [ePart, Equiv.coe_fn_mk, Finset.mem_map, Finset.mem_attach,
                    true_and, Subtype.exists]
                  exact ⟨w.1, w.2, rfl⟩⟩
              invFun := fun w ↦
                ⟨w.1.1, by
                  have hw := w.2
                  change w.1 ∈ (ePart W₁).1 at hw
                  simp only [ePart, Equiv.coe_fn_mk, Finset.mem_map, Finset.mem_attach,
                    true_and, Subtype.exists] at hw
                  rcases hw with ⟨a, ha, hEq⟩
                  have hax : a = w.1.1 := congrArg Subtype.val hEq
                  rwa [← hax]⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
        have hE1 : cE.comap (fun i ↦ (eV₁ i).1) (fun i ↦ (eW₁ i).1) =
            ((cE.induce split.Sᶜ Wr).induce V₁sub ((ePart W₁).1 : Set Wr)).comap eV1' eW1' := by
          ext e₁ e₂ <;>
            simp only [EdgeEditCost.comap_sub, EdgeEditCost.comap_del, EdgeEditCost.comap_ins,
              EdgeEditCost.induce_sub, EdgeEditCost.induce_del, EdgeEditCost.induce_ins,
              Sym2.map_map] <;>
            rfl
        rw [hE1]
        exact ged_comap_equiv (fun v w ↦ cV' v.1.1 w.1.1)
          ((cE.induce split.Sᶜ Wr).induce V₁sub ((ePart W₁).1 : Set Wr)) eV1' eW1'
      have heq2 :
          srGedFin strat n₂
            (G.comap (fun i ↦ (eV₂ i).1)) (H.comap (fun i ↦ (eW₂ i).1))
            (fun i j ↦ cV' (eV₂ i).1 (eW₂ j).1)
            (cE.comap (fun i ↦ (eV₂ i).1) (fun i ↦ (eW₂ i).1)) =
          ged ((G.induce split.Sᶜ).induce V₁subᶜ) ((H.induce Wr).induce ((ePart W₁).1 : Set Wr)ᶜ)
            (fun v w ↦ cV' v.1.1 w.1.1)
            ((cE.induce split.Sᶜ Wr).induce V₁subᶜ ((ePart W₁).1 : Set Wr)ᶜ) := by
        rw [ih n₂ hlt.2]
        let eV2' : Fin n₂ ≃ (V₁subᶜ : Set (split.Sᶜ : Set (Fin n))) :=
          eV₂.trans
            { toFun := fun v ↦
                ⟨⟨v.1, split.isPartition.union_eq ▸ Or.inr v.2⟩,
                  fun hv1 ↦ Set.disjoint_left.mp split.isPartition.disjoint hv1 v.2⟩
              invFun := fun v ↦
                ⟨v.1.1, by
                  have hv : v.1.1 ∈ split.V₁ ∪ split.V₂ := by
                    rw [split.isPartition.union_eq]; exact v.1.2
                  exact hv.resolve_left v.2⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
        let eW2' : Fin n₂ ≃ (((ePart W₁).1 : Set Wr)ᶜ : Set Wr) :=
          eW₂.trans
            { toFun := fun w ↦
                ⟨⟨w.1, w.2.1⟩, by
                  intro hw
                  change ⟨w.1, w.2.1⟩ ∈ (ePart W₁).1 at hw
                  simp only [ePart, Equiv.coe_fn_mk, Finset.mem_map, Finset.mem_attach,
                    true_and, Subtype.exists] at hw
                  rcases hw with ⟨a, ha, hEq⟩
                  have hax : a = w.1 := congrArg Subtype.val hEq
                  exact w.2.2 (by change w.1 ∈ W₁.1; rw [← hax]; exact ha)⟩
              invFun := fun w ↦
                ⟨w.1.1, ⟨w.1.2, fun hw ↦ w.2 (by
                  change w.1 ∈ (ePart W₁).1
                  simp only [ePart, Equiv.coe_fn_mk, Finset.mem_map, Finset.mem_attach,
                    true_and, Subtype.exists]
                  exact ⟨w.1.1, hw, rfl⟩)⟩⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
        have hE2 : cE.comap (fun i ↦ (eV₂ i).1) (fun i ↦ (eW₂ i).1) =
            ((cE.induce split.Sᶜ Wr).induce V₁subᶜ ((ePart W₁).1 : Set Wr)ᶜ).comap eV2' eW2' := by
          ext e₁ e₂ <;>
            simp only [EdgeEditCost.comap_sub, EdgeEditCost.comap_del, EdgeEditCost.comap_ins,
              EdgeEditCost.induce_sub, EdgeEditCost.induce_del, EdgeEditCost.induce_ins,
              Sym2.map_map] <;>
            rfl
        rw [hE2]
        exact ged_comap_equiv (fun v w ↦ cV' v.1.1 w.1.1)
          ((cE.induce split.Sᶜ Wr).induce V₁subᶜ ((ePart W₁).1 : Set Wr)ᶜ) eV2' eW2'
      have hcut :
          (∑ w₁ : (W₁.1 : Set (Fin n)), ∑ w₂ : W₂, cE.insCost s(w₁.1, w₂.1)) =
            cutInsertCost (cE.induce split.Sᶜ Wr) ((ePart W₁).1 : Set Wr) := by
        rw [cutInsertCost_eq_sum]
        let e1 : (W₁.1 : Set (Fin n)) ≃ ((ePart W₁).1 : Set Wr) :=
          { toFun := fun w ↦
              ⟨⟨w.1, W₁.2.1 w.2⟩, by
                change ⟨w.1, W₁.2.1 w.2⟩ ∈ (ePart W₁).1
                simp only [ePart, Equiv.coe_fn_mk, Finset.mem_map, Finset.mem_attach,
                  true_and, Subtype.exists]
                exact ⟨w.1, w.2, rfl⟩⟩
            invFun := fun w ↦
              ⟨w.1.1, by
                have hw := w.2
                change w.1 ∈ (ePart W₁).1 at hw
                simp only [ePart, Equiv.coe_fn_mk, Finset.mem_map, Finset.mem_attach,
                  true_and, Subtype.exists] at hw
                rcases hw with ⟨a, ha, hEq⟩
                have hax : a = w.1.1 := congrArg Subtype.val hEq
                rwa [← hax]⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        let e2 : W₂ ≃ (((ePart W₁).1 : Set Wr)ᶜ : Set Wr) :=
          { toFun := fun w ↦
              ⟨⟨w.1, w.2.1⟩, by
                intro hw
                change ⟨w.1, w.2.1⟩ ∈ (ePart W₁).1 at hw
                simp only [ePart, Equiv.coe_fn_mk, Finset.mem_map, Finset.mem_attach,
                  true_and, Subtype.exists] at hw
                rcases hw with ⟨a, ha, hEq⟩
                have hax : a = w.1 := congrArg Subtype.val hEq
                exact w.2.2 (hax ▸ ha)⟩
            invFun := fun w ↦
              ⟨w.1.1, ⟨w.1.2, fun hw ↦ w.2 (by
                change w.1 ∈ (ePart W₁).1
                simp only [ePart, Equiv.coe_fn_mk, Finset.mem_map, Finset.mem_attach,
                  true_and, Subtype.exists]
                exact ⟨w.1.1, hw, rfl⟩)⟩⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        refine Fintype.sum_equiv e1 _ _ (fun w₁ ↦ Fintype.sum_equiv e2 _ _ (fun w₂ ↦ ?_))
        rw [EdgeEditCost.insCost_induce]
        rfl
      rw [heq1, heq2, hcut]
      simp only [add_assoc]
      rfl
    · simp only [hn, ↓reduceDIte]

/-- **Theorem (Correctness, general finite-type wrapper)** (`main.tex:486-509`): for any finite
graphs `G` on `V` and `H` on `W` with `|V| = |W|`, `srGed strat G H cV cE hcard = ged G H cV cE`.
-/
theorem srGed_eq_ged {V W : Type*} [Fintype V] [Fintype W] (strat : SeparatorStrategy)
    (G : SimpleGraph V) (H : SimpleGraph W) (cV : V → W → ℝ≥0) (cE : EdgeEditCost G H)
    (hcard : Fintype.card V = Fintype.card W) :
    srGed strat G H cV cE hcard = ged G H cV cE := by
  unfold srGed
  rw [srGedFin_eq_ged strat]
  exact ged_comap_equiv cV cE _ _

/-- Concrete non-degenerate correctness witness for `srGed` on `P_3` vs `K_3` (both on `Fin 3`). -/
theorem srGed_path3_complete3_eq_one (strat : SeparatorStrategy) :
    let G : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2)}
    let H : SimpleGraph (Fin 3) := ⊤
    let cV : Fin 3 → Fin 3 → ℝ≥0 := fun _ _ ↦ 0
    let cE : EdgeEditCost G H := ⟨fun _ _ ↦ 0, fun _ ↦ 1, fun _ ↦ 1⟩
    srGed strat G H cV cE rfl = 1 := by
  dsimp only
  rw [srGed_eq_ged]
  exact ged_path3_complete3_eq_one

end SrGedAlgorithm

/-! ### 3. Coupled Step-Count and Auxiliary Memory Models (`main.tex:542-559, 647-650`) -/

section CostModels

/-- Positive polynomial-overhead constants modeling elementary operations and stack frames of
Algorithm 1 (`SR-GED`, `main.tex:542-559, 647-650`). -/
structure SrGedCostParams where
  /-- Base-case constant cost `c₀` for `n ≤ n₀`. -/
  c₀ : ℕ
  /-- Constant factor `c₁` for finding a separator and balanced bipartition via Subset Sum
  (`O(n^2 * n^{s(n)})` time, `main.tex:545-547`). -/
  c₁ : ℕ
  /-- Constant factor `c₂` per separator embedding `ψ` (`O(s(n) * n^2) = O(n^3)` for `c(ψ)` and
  computing the `n × n` adapted node edit cost matrix `c_V^ψ`, `main.tex:326-337, 548-550`). -/
  c₂ : ℕ
  /-- Constant factor `c₃` per target bipartition `(W₁, W₂)` (`O(n^2)` for subgraphs and
  `c_δ^+(W₁)`, `main.tex:550-553`). -/
  c₃ : ℕ
  /-- Constant factor `cMem` for per-frame `O(n^2)` auxiliary memory (`main.tex:647-650`). -/
  cMem : ℕ
  /-- `1 ≤ c₀`. -/
  hc₀ : 1 ≤ c₀
  /-- `1 ≤ c₁`. -/
  hc₁ : 1 ≤ c₁
  /-- `1 ≤ c₂`. -/
  hc₂ : 1 ≤ c₂
  /-- `1 ≤ c₃`. -/
  hc₃ : 1 ≤ c₃
  /-- `1 ≤ cMem`. -/
  hcMem : 1 ≤ cMem

/-- Exact step count of `srGedFin strat n G H` under cost parameters `params` and known separator
search bound `sepBound` (`main.tex:542-556`). Sums directly over the actual separator embeddings
`ψ : S ↪ Fin n`, bipartitions `W₁ ⊔ W₂ = Fin n \ im(ψ)` with `|W₁| = |V₁|`, and recursive calls. -/
noncomputable def srGedTime (strat : SeparatorStrategy) (params : SrGedCostParams)
    (sepBound : ℕ → ℕ) (n : ℕ) (G H : SimpleGraph (Fin n)) : ℕ :=
    if hn : strat.threshold < n then
      let split := strat.choose G hn
      let n₁ := split.V₁.ncard
      let n₂ := split.V₂.ncard
      have hlt : n₁ < n ∧ n₂ < n := ncard_lt_of_nonemptySeparatorSplit split
      let eV₁ : Fin n₁ ≃ split.V₁ := finNcardEquiv split.V₁
      let eV₂ : Fin n₂ ≃ split.V₂ := finNcardEquiv split.V₂
      let _ : Fintype (split.S ↪ Fin n) := Fintype.ofFinite _
      params.c₁ * n ^ 2 * n ^ (sepBound n) +
        ∑ ψ : split.S ↪ Fin n,
          let Wr : Set (Fin n) := (Set.range ψ)ᶜ
          let _ : Fintype {W₁ : Finset (Fin n) // (W₁ : Set (Fin n)) ⊆ Wr ∧ W₁.card = n₁} :=
            Fintype.ofFinite _
          params.c₂ * n ^ 3 +
            ∑ W₁ : {W₁ : Finset (Fin n) // (W₁ : Set (Fin n)) ⊆ Wr ∧ W₁.card = n₁},
              let W₂ : Set (Fin n) := Wr \ (W₁.1 : Set (Fin n))
              have hW₁_card : (W₁.1 : Set (Fin n)).ncard = n₁ := by
                rw [Set.ncard_coe_finset]; exact W₁.2.2
              have hW₂_card : W₂.ncard = n₂ := ncard_compl_sdiff_eq split ψ W₁.2.1 W₁.2.2
              let eW₁ : Fin n₁ ≃ (W₁.1 : Set (Fin n)) := finOfNcardEq (W₁.1 : Set (Fin n)) hW₁_card
              let eW₂ : Fin n₂ ≃ W₂ := finOfNcardEq W₂ hW₂_card
              params.c₃ * n ^ 2 +
                srGedTime strat params sepBound n₁
                  (G.comap (fun i ↦ (eV₁ i).1)) (H.comap (fun i ↦ (eW₁ i).1)) +
                srGedTime strat params sepBound n₂
                  (G.comap (fun i ↦ (eV₂ i).1)) (H.comap (fun i ↦ (eW₂ i).1))
    else
      params.c₀
termination_by n
decreasing_by
  · exact hlt.1
  · exact hlt.2

/-- Recursive unfolding of `srGedTime` when `strat.threshold < n`. -/
theorem srGedTime_of_lt (strat : SeparatorStrategy) (params : SrGedCostParams)
    (sepBound : ℕ → ℕ) {n : ℕ} (G H : SimpleGraph (Fin n)) (hn : strat.threshold < n) :
    let split := strat.choose G hn
    let _ : Fintype (split.S ↪ Fin n) := Fintype.ofFinite _
    let c₃ := params.c₃ * n ^ 2
    srGedTime strat params sepBound n G H =
      params.c₁ * n ^ 2 * n ^ (sepBound n) +
        ∑ ψ : split.S ↪ Fin n,
          let Wr : Set (Fin n) := (Set.range ψ)ᶜ
          let _ : Fintype {W₁ : Finset (Fin n) // (W₁ : Set (Fin n)) ⊆ Wr ∧
              W₁.card = split.V₁.ncard} := Fintype.ofFinite _
          params.c₂ * n ^ 3 +
            ∑ W₁ : {W₁ : Finset (Fin n) // (W₁ : Set (Fin n)) ⊆ Wr ∧ W₁.card = split.V₁.ncard},
              let eW₁ := finOfNcardEq (W₁.1 : Set (Fin n))
                ((Set.ncard_coe_finset W₁.1).trans W₁.2.2)
              let eW₂ := finOfNcardEq (Wr \ (W₁.1 : Set (Fin n)))
                (ncard_compl_sdiff_eq split ψ W₁.2.1 W₁.2.2)
              c₃ +
                srGedTime strat params sepBound split.V₁.ncard
                  (G.comap (fun i ↦ (finNcardEquiv split.V₁ i).1)) (H.comap (fun i ↦ (eW₁ i).1)) +
                srGedTime strat params sepBound split.V₂.ncard
                  (G.comap (fun i ↦ (finNcardEquiv split.V₂ i).1))
                  (H.comap (fun i ↦ (eW₂ i).1)) := by
  rw [srGedTime]
  simp only [hn, ↓reduceDIte]

/-- Base-case unfolding of `srGedTime` when `n ≤ strat.threshold`. -/
theorem srGedTime_of_le (strat : SeparatorStrategy) (params : SrGedCostParams)
    (sepBound : ℕ → ℕ) {n : ℕ} (G H : SimpleGraph (Fin n)) (hn : ¬ strat.threshold < n) :
    srGedTime strat params sepBound n G H = params.c₀ := by
  rw [srGedTime]
  exact (by simp only [hn, ↓reduceDIte] :
    (if h : strat.threshold < n then _ else params.c₀) = params.c₀)

private lemma card_embedding_le_pow {n : ℕ} (S : Set (Fin n)) :
    let _ : Fintype (S ↪ Fin n) := Fintype.ofFinite _
    Fintype.card (S ↪ Fin n) ≤ n ^ S.ncard := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Fintype (S ↪ Fin n) := Fintype.ofFinite _
  have hle : Fintype.card (S ↪ Fin n) ≤ Fintype.card (S → Fin n) :=
    Fintype.card_le_of_injective (fun f ↦ (f : S → Fin n)) DFunLike.coe_injective
  have hS : Fintype.card S = S.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  rw [Fintype.card_fun, Fintype.card_fin, hS] at hle
  exact hle

private lemma card_bipartitions_le_two_pow {n : ℕ} (Wr : Set (Fin n)) (k : ℕ) :
    let _ : Fintype {W₁ : Finset (Fin n) // (W₁ : Set (Fin n)) ⊆ Wr ∧ W₁.card = k} :=
      Fintype.ofFinite _
    Fintype.card {W₁ : Finset (Fin n) // (W₁ : Set (Fin n)) ⊆ Wr ∧ W₁.card = k} ≤ 2 ^ n := by
  classical
  let _ : Fintype {W₁ : Finset (Fin n) // (W₁ : Set (Fin n)) ⊆ Wr ∧ W₁.card = k} :=
    Fintype.ofFinite _
  have hle : Fintype.card {W₁ : Finset (Fin n) // (W₁ : Set (Fin n)) ⊆ Wr ∧ W₁.card = k} ≤
      Fintype.card (Finset (Fin n)) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  simpa [Fintype.card_finset, Fintype.card_fin] using hle

/-- One-step recursive upper bound on `srGedTime` when `strat.threshold < n`, `|S| ≤ sepBound n`,
and every recursive subcall on the two separator parts is bounded by `B`. -/
theorem srGedTime_le_step (strat : SeparatorStrategy) (params : SrGedCostParams)
    (sepBound : ℕ → ℕ) {n : ℕ} (G H : SimpleGraph (Fin n)) (hn : strat.threshold < n)
    {B : ℕ} (hS : (strat.choose G hn).S.ncard ≤ sepBound n)
    (hrec₁ : ∀ (H₁ : SimpleGraph (Fin (strat.choose G hn).V₁.ncard)),
      srGedTime strat params sepBound (strat.choose G hn).V₁.ncard
        (G.comap (fun i ↦ (finNcardEquiv (strat.choose G hn).V₁ i).1)) H₁ ≤ B)
    (hrec₂ : ∀ (H₂ : SimpleGraph (Fin (strat.choose G hn).V₂.ncard)),
      srGedTime strat params sepBound (strat.choose G hn).V₂.ncard
        (G.comap (fun i ↦ (finNcardEquiv (strat.choose G hn).V₂ i).1)) H₂ ≤ B) :
    srGedTime strat params sepBound n G H ≤
      params.c₁ * n ^ 2 * n ^ (sepBound n) +
        n ^ (sepBound n) * (params.c₂ * n ^ 3 + 2 ^ n * (params.c₃ * n ^ 2 + 2 * B)) := by
  rw [srGedTime]
  simp only [hn, ↓reduceDIte]
  let split := strat.choose G hn
  have hpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hn
  let _ : Fintype (split.S ↪ Fin n) := Fintype.ofFinite _
  have hcardS : Fintype.card (split.S ↪ Fin n) ≤ n ^ (sepBound n) :=
    (card_embedding_le_pow split.S).trans (Nat.pow_le_pow_right hpos hS)
  refine Nat.add_le_add_left ?_ _
  calc
    ∑ ψ : split.S ↪ Fin n,
        (let Wr : Set (Fin n) := (Set.range ψ)ᶜ
         let _ : Fintype {W₁ : Finset (Fin n) // (W₁ : Set (Fin n)) ⊆ Wr ∧
             W₁.card = split.V₁.ncard} := Fintype.ofFinite _
         params.c₂ * n ^ 3 +
           ∑ W₁ : {W₁ : Finset (Fin n) // (W₁ : Set (Fin n)) ⊆ Wr ∧ W₁.card = split.V₁.ncard},
             (let W₂ : Set (Fin n) := Wr \ (W₁.1 : Set (Fin n))
              let eW₁ : Fin split.V₁.ncard ≃ (W₁.1 : Set (Fin n)) :=
                finOfNcardEq (W₁.1 : Set (Fin n)) (by rw [Set.ncard_coe_finset]; exact W₁.2.2)
              let eW₂ : Fin split.V₂.ncard ≃ W₂ :=
                finOfNcardEq W₂ (ncard_compl_sdiff_eq split ψ W₁.2.1 W₁.2.2)
              params.c₃ * n ^ 2 +
                srGedTime strat params sepBound split.V₁.ncard
                  (G.comap (fun i ↦ (finNcardEquiv split.V₁ i).1))
                  (H.comap (fun i ↦ (eW₁ i).1)) +
                srGedTime strat params sepBound split.V₂.ncard
                  (G.comap (fun i ↦ (finNcardEquiv split.V₂ i).1))
                  (H.comap (fun i ↦ (eW₂ i).1))))
      ≤ ∑ _ψ : split.S ↪ Fin n, (params.c₂ * n ^ 3 + 2 ^ n * (params.c₃ * n ^ 2 + 2 * B)) := by
          refine Finset.sum_le_sum (fun ψ _ ↦ Nat.add_le_add_left ?_ _)
          let Wr : Set (Fin n) := (Set.range ψ)ᶜ
          let _ : Fintype {W₁ : Finset (Fin n) // (W₁ : Set (Fin n)) ⊆ Wr ∧
              W₁.card = split.V₁.ncard} := Fintype.ofFinite _
          calc
            _ ≤ ∑ _W₁ : {W₁ : Finset (Fin n) // (W₁ : Set (Fin n)) ⊆ Wr ∧
                    W₁.card = split.V₁.ncard}, (params.c₃ * n ^ 2 + 2 * B) := by
                refine Finset.sum_le_sum (fun W₁ _ ↦ ?_)
                dsimp only
                have h1 := hrec₁ (H.comap (fun i ↦
                  (finOfNcardEq (W₁.1 : Set (Fin n)) (by rw [Set.ncard_coe_finset]; exact W₁.2.2)
                    i).1))
                have h2 := hrec₂ (H.comap (fun i ↦
                  (finOfNcardEq (Wr \ (W₁.1 : Set (Fin n)))
                    (ncard_compl_sdiff_eq split ψ W₁.2.1 W₁.2.2) i).1))
                dsimp only [split, Wr] at h1 h2 ⊢
                omega
            _ = Fintype.card {W₁ : Finset (Fin n) // (W₁ : Set (Fin n)) ⊆ Wr ∧
                    W₁.card = split.V₁.ncard} * (params.c₃ * n ^ 2 + 2 * B) := by
                rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
            _ ≤ 2 ^ n * (params.c₃ * n ^ 2 + 2 * B) :=
                Nat.mul_le_mul_right _ (card_bipartitions_le_two_pow Wr split.V₁.ncard)
    _ = Fintype.card (split.S ↪ Fin n) *
          (params.c₂ * n ^ 3 + 2 ^ n * (params.c₃ * n ^ 2 + 2 * B)) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ ≤ n ^ (sepBound n) * (params.c₂ * n ^ 3 + 2 ^ n * (params.c₃ * n ^ 2 + 2 * B)) :=
        Nat.mul_le_mul_right _ hcardS

/-- Exact auxiliary memory usage of `srGedFin strat n G H` along its recursion stack
(`main.tex:647-650`): each stack frame allocates `O(n^2)` data structures (restricted graphs and
adapted node edit cost matrix), and sequential recursive calls reuse stack space. -/
noncomputable def srGedSpace (strat : SeparatorStrategy) (params : SrGedCostParams)
    (n : ℕ) (G H : SimpleGraph (Fin n)) : ℕ :=
    if hn : strat.threshold < n then
      let split := strat.choose G hn
      let n₁ := split.V₁.ncard
      let n₂ := split.V₂.ncard
      have hlt : n₁ < n ∧ n₂ < n := ncard_lt_of_nonemptySeparatorSplit split
      let eV₁ : Fin n₁ ≃ split.V₁ := finNcardEquiv split.V₁
      let eV₂ : Fin n₂ ≃ split.V₂ := finNcardEquiv split.V₂
      let _ : Fintype (split.S ↪ Fin n) := Fintype.ofFinite _
      params.cMem * n ^ 2 +
        (Finset.univ : Finset (split.S ↪ Fin n)).sup (fun ψ ↦
          let Wr : Set (Fin n) := (Set.range ψ)ᶜ
          let _ : Fintype {W₁ : Finset (Fin n) // (W₁ : Set (Fin n)) ⊆ Wr ∧ W₁.card = n₁} :=
            Fintype.ofFinite _
          (Finset.univ : Finset {W₁ : Finset (Fin n) // (W₁ : Set (Fin n)) ⊆ Wr ∧ W₁.card = n₁}).sup
            (fun W₁ ↦
              let W₂ : Set (Fin n) := Wr \ (W₁.1 : Set (Fin n))
              have hW₁_card : (W₁.1 : Set (Fin n)).ncard = n₁ := by
                rw [Set.ncard_coe_finset]; exact W₁.2.2
              have hW₂_card : W₂.ncard = n₂ := ncard_compl_sdiff_eq split ψ W₁.2.1 W₁.2.2
              let eW₁ : Fin n₁ ≃ (W₁.1 : Set (Fin n)) := finOfNcardEq (W₁.1 : Set (Fin n)) hW₁_card
              let eW₂ : Fin n₂ ≃ W₂ := finOfNcardEq W₂ hW₂_card
              max
                (srGedSpace strat params n₁
                  (G.comap (fun i ↦ (eV₁ i).1)) (H.comap (fun i ↦ (eW₁ i).1)))
                (srGedSpace strat params n₂
                  (G.comap (fun i ↦ (eV₂ i).1)) (H.comap (fun i ↦ (eW₂ i).1)))))
    else
      params.cMem
termination_by n
decreasing_by
  · exact hlt.1
  · exact hlt.2

/-- Recursive unfolding of `srGedSpace` when `strat.threshold < n`. -/
theorem srGedSpace_of_lt (strat : SeparatorStrategy) (params : SrGedCostParams)
    {n : ℕ} (G H : SimpleGraph (Fin n)) (hn : strat.threshold < n) :
    let split := strat.choose G hn
    let _ : Fintype (split.S ↪ Fin n) := Fintype.ofFinite _
    srGedSpace strat params n G H =
      params.cMem * n ^ 2 +
        (Finset.univ : Finset (split.S ↪ Fin n)).sup (fun ψ ↦
          let Wr : Set (Fin n) := (Set.range ψ)ᶜ
          let _ : Fintype {W₁ : Finset (Fin n) // (W₁ : Set (Fin n)) ⊆ Wr ∧
              W₁.card = split.V₁.ncard} := Fintype.ofFinite _
          (Finset.univ : Finset {W₁ : Finset (Fin n) // (W₁ : Set (Fin n)) ⊆ Wr ∧
              W₁.card = split.V₁.ncard}).sup
            (fun W₁ ↦
              let eW₁ := finOfNcardEq (W₁.1 : Set (Fin n))
                ((Set.ncard_coe_finset W₁.1).trans W₁.2.2)
              let eW₂ := finOfNcardEq (Wr \ (W₁.1 : Set (Fin n)))
                (ncard_compl_sdiff_eq split ψ W₁.2.1 W₁.2.2)
              max
                (srGedSpace strat params split.V₁.ncard
                  (G.comap (fun i ↦ (finNcardEquiv split.V₁ i).1)) (H.comap (fun i ↦ (eW₁ i).1)))
                (srGedSpace strat params split.V₂.ncard
                  (G.comap (fun i ↦ (finNcardEquiv split.V₂ i).1))
                  (H.comap (fun i ↦ (eW₂ i).1))))) := by
  rw [srGedSpace]
  simp only [hn, ↓reduceDIte]

/-- Base-case unfolding of `srGedSpace` when `n ≤ strat.threshold`. -/
theorem srGedSpace_of_le (strat : SeparatorStrategy) (params : SrGedCostParams)
    {n : ℕ} (G H : SimpleGraph (Fin n)) (hn : ¬ strat.threshold < n) :
    srGedSpace strat params n G H = params.cMem := by
  rw [srGedSpace]
  exact (by simp only [hn, ↓reduceDIte] :
    (if h : strat.threshold < n then _ else params.cMem) = params.cMem)

private lemma srGedSpace_le_of_lt (strat : SeparatorStrategy) (params : SrGedCostParams)
    {n : ℕ} (G H : SimpleGraph (Fin n)) (hn : strat.threshold < n) {B : ℕ}
    (hrec₁ : ∀ H' : SimpleGraph (Fin (strat.choose G hn).V₁.ncard),
      srGedSpace strat params (strat.choose G hn).V₁.ncard
        (G.comap (fun i ↦ (finNcardEquiv (strat.choose G hn).V₁ i).1)) H' ≤ B)
    (hrec₂ : ∀ H' : SimpleGraph (Fin (strat.choose G hn).V₂.ncard),
      srGedSpace strat params (strat.choose G hn).V₂.ncard
        (G.comap (fun i ↦ (finNcardEquiv (strat.choose G hn).V₂ i).1)) H' ≤ B) :
    srGedSpace strat params n G H ≤ params.cMem * n ^ 2 + B := by
  rw [srGedSpace_of_lt strat params G H hn]
  refine Nat.add_le_add_left (Finset.sup_le fun _ _ ↦ Finset.sup_le fun _ _ ↦ ?_) _
  exact max_le (hrec₁ _) (hrec₂ _)

/-- **Memory Usage — General `O(n^3)` Bound** (`main.tex:649`): for any separator strategy `strat`
and any graphs `G, H` on `Fin n`, `SR-GED` uses at most `cMem * (n^3 + 1)` auxiliary space. -/
theorem srGedSpace_general_bound (strat : SeparatorStrategy) (params : SrGedCostParams) :
    ∀ (n : ℕ) (G H : SimpleGraph (Fin n)),
      srGedSpace strat params n G H ≤ params.cMem * (n ^ 3 + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G H
    by_cases hn : strat.threshold < n
    · have hlt := ncard_lt_of_nonemptySeparatorSplit (strat.choose G hn)
      have hsup : ∀ (m : ℕ), m < n → ∀ (G' H' : SimpleGraph (Fin m)),
          srGedSpace strat params m G' H' ≤ params.cMem * ((n - 1) ^ 3 + 1) := by
        intro m hm G' H'
        refine (ih m hm G' H').trans ?_
        gcongr
        omega
      have hstep := srGedSpace_le_of_lt strat params G H hn
        (fun H' ↦ hsup _ hlt.1 _ H') (fun H' ↦ hsup _ hlt.2 _ H')
      have hcube : n ^ 2 + (n - 1) ^ 3 ≤ n ^ 3 := by
        cases n with
        | zero => omega
        | succ k =>
          have : (k + 1) ^ 2 + k ^ 3 ≤ (k + 1) ^ 3 := by nlinarith
          simpa using this
      calc
        srGedSpace strat params n G H ≤ params.cMem * n ^ 2 + params.cMem * ((n - 1) ^ 3 + 1) :=
          hstep
        _ = params.cMem * (n ^ 2 + (n - 1) ^ 3 + 1) := by ring
        _ ≤ params.cMem * (n ^ 3 + 1) := Nat.mul_le_mul_left _ (by omega)
    · rw [srGedSpace_of_le strat params G H hn]
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

/-- **Memory Usage — Balanced `O(n^2 log n)` Bound** (`main.tex:649`): when `G` is
`(α, s)`-balanced-separable (`0 < α < 1`, `Monotone s`), `SR-GED` has recursion depth at most
`⌊log_{1/α} n⌋₊ + 1` and auxiliary space at most `cMem * (n^2 * (⌊log_{1/α} n⌋₊ + 1) + 1)`. -/
theorem srGedSpace_balanced_bound {α : ℝ} {s : ℕ → ℕ} {threshold : ℕ}
    (params : SrGedCostParams) (hα0 : 0 < α) (hα1 : α < 1) (hs : Monotone s) :
    ∀ (n : ℕ) (G H : SimpleGraph (Fin n)),
      IsAlphaBalancedSeparable G α s →
      srGedSpace (balancedSeparatorStrategy α s threshold) params n G H ≤
        params.cMem * (n ^ 2 * (⌊Real.logb (1 / α) (n : ℝ)⌋₊ + 1) + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G H hG
    by_cases hn : threshold < n
    · have hn' : (balancedSeparatorStrategy α s threshold).threshold < n := hn
      let split := (balancedSeparatorStrategy α s threshold).choose G hn'
      have hspec := balancedSeparatorStrategy_spec hn hα1 hs hG
      have hlt := ncard_lt_of_nonemptySeparatorSplit split
      have hdepth_step : ∀ (m : ℕ), (m : ℝ) ≤ α * (n : ℝ) →
          m ^ 2 * (⌊Real.logb (1 / α) (m : ℝ)⌋₊ + 1) ≤ n ^ 2 * ⌊Real.logb (1 / α) (n : ℝ)⌋₊ := by
        intro m hm
        by_cases hm0 : m = 0
        · subst hm0; simp
        · have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
          have hinv_gt : 1 < 1 / α := one_lt_one_div hα0 hα1
          have hlog_pos : 0 < Real.log (1 / α) := Real.log_pos hinv_gt
          have hlog_le : Real.logb (1 / α) (m : ℝ) + 1 ≤ Real.logb (1 / α) (n : ℝ) := by
            have h1 : (m : ℝ) * (1 / α) ≤ (n : ℝ) := by
              rw [mul_one_div, div_le_iff₀ hα0]
              linarith
            have h2 := Real.log_le_log (by positivity) h1
            rw [Real.log_mul hmpos.ne' (by positivity)] at h2
            calc
              Real.logb (1 / α) (m : ℝ) + 1
                = (Real.log (m : ℝ) + Real.log (1 / α)) / Real.log (1 / α) := by
                    rw [Real.logb, add_div, div_self hlog_pos.ne']
              _ ≤ Real.log (n : ℝ) / Real.log (1 / α) :=
                    div_le_div_of_nonneg_right h2 hlog_pos.le
              _ = Real.logb (1 / α) (n : ℝ) := rfl
          have hlog_m_nn : 0 ≤ Real.logb (1 / α) (m : ℝ) := by
            rw [Real.logb]
            exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm0))
              hlog_pos.le
          have hfloor_lt : ⌊Real.logb (1 / α) (m : ℝ)⌋₊ + 1 ≤ ⌊Real.logb (1 / α) (n : ℝ)⌋₊ := by
            have h1 : (⌊Real.logb (1 / α) (m : ℝ)⌋₊ : ℝ) + 1 ≤ Real.logb (1 / α) (n : ℝ) := by
              have := Nat.floor_le hlog_m_nn
              linarith
            exact Nat.le_floor (by exact_mod_cast h1)
          have hm_le_n : m ≤ n := by
            have : (m : ℝ) ≤ (n : ℝ) := hm.trans (by nlinarith)
            exact_mod_cast this
          exact Nat.mul_le_mul (Nat.pow_le_pow_left hm_le_n 2) hfloor_lt
      have hG₁ : IsAlphaBalancedSeparable (G.comap (fun i : Fin split.V₁.ncard ↦
          (finNcardEquiv split.V₁ i).1)) α s := by
        have he : (G.comap (fun i ↦ (finNcardEquiv split.V₁ i).1)) ≃g (G.induce split.V₁) :=
          { toEquiv := finNcardEquiv split.V₁, map_rel_iff' := Iff.rfl }
        exact (hG.induce split.V₁).of_iso he.symm
      have hG₂ : IsAlphaBalancedSeparable (G.comap (fun i : Fin split.V₂.ncard ↦
          (finNcardEquiv split.V₂ i).1)) α s := by
        have he : (G.comap (fun i ↦ (finNcardEquiv split.V₂ i).1)) ≃g (G.induce split.V₂) :=
          { toEquiv := finNcardEquiv split.V₂, map_rel_iff' := Iff.rfl }
        exact (hG.induce split.V₂).of_iso he.symm
      have hstep := srGedSpace_le_of_lt (balancedSeparatorStrategy α s threshold) params G H hn'
        (fun H' ↦ (ih _ hlt.1 _ H' hG₁).trans
          (Nat.mul_le_mul_left _ (Nat.add_le_add_right (hdepth_step _ hspec.2.1) 1)))
        (fun H' ↦ (ih _ hlt.2 _ H' hG₂).trans
          (Nat.mul_le_mul_left _ (Nat.add_le_add_right (hdepth_step _ hspec.2.2) 1)))
      calc
        srGedSpace (balancedSeparatorStrategy α s threshold) params n G H
          ≤ params.cMem * n ^ 2 + params.cMem * (n ^ 2 * ⌊Real.logb (1 / α) (n : ℝ)⌋₊ + 1) :=
            hstep
        _ = params.cMem * (n ^ 2 * (⌊Real.logb (1 / α) (n : ℝ)⌋₊ + 1) + 1) := by ring
    · have hn' : ¬ (balancedSeparatorStrategy α s threshold).threshold < n := hn
      rw [srGedSpace_of_le _ params G H hn']
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

end CostModels

end Papers.arxiv_2608_04583
