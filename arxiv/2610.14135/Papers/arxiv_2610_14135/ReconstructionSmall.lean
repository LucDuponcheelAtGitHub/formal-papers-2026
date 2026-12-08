module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanming Luo, Hao Hu, "Reconstruction and
   Symmetry of Two-Token Graphs", arXiv:2610.14135, https://arxiv.org/abs/2610.14135v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.AffineProduct
public import Papers.arxiv_2610_14135.Prerequisites.Combinatorics.SimpleGraph.TokenGraph.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FinCases

/-!
# Small-Order Reconstruction and Cartesian Primality of Two-Token Graphs

Formalization under standard Lean axioms of the first two parts of Section 6 of
Yuanming Luo and Hao Hu, *Reconstruction and Symmetry of Two-Token Graphs* (`arXiv:2610.14135v1`,
`Reconstruction_and_Symmetry_of_Two_Token_Graphs.tex`):

1. **Orders three and four**:
   - `twoTokenGraph_iso_self_of_card_three`: complementation identifies `G.twoTokenGraph ≃g G` at
     order `3`.
   - `nonempty_iso_of_twoTokenGraph_iso_card_three` and
     `nonempty_iso_of_twoTokenGraph_iso_card_four`: connected finite graphs of orders `3` and `4`
     with isomorphic two-token graphs are isomorphic.
2. **Cartesian primality**:
   - `twoTokenGraph_isCartesianPrime`: for a finite connected graph `G` of order at least `3`,
     `G.twoTokenGraph` is Cartesian-prime.

## Source correspondence

`Reconstruction_and_Symmetry_of_Two_Token_Graphs.tex`, Section 6:
- `\label{lem:small-unique}` (lines 810–818): `twoTokenGraph_iso_self_of_card_three`,
  `nonempty_iso_of_twoTokenGraph_iso_card_three`, `nonempty_iso_of_twoTokenGraph_iso_card_four`.
- `\label{lem:prime}` (lines 831–866): `twoTokenGraph_isCartesianPrime`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_14135

open SimpleGraph Finset Function

/-! ### 1. Orders Three and Four -/

section SmallUnique

private def kTokenGraphCastIso {V : Type*} (G : SimpleGraph V) {k₁ k₂ : ℕ} (hk : k₁ = k₂) :
    G.kTokenGraph k₁ ≃g G.kTokenGraph k₂ where
  toFun P := ⟨P.1, P.2.trans hk⟩
  invFun Q := ⟨Q.1, Q.2.trans hk.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- At order three, complementation together with the one-token identification gives a canonical
graph isomorphism `G.twoTokenGraph ≃g G`. -/
@[nolint defsWithUnderscore]
noncomputable def twoTokenGraph_iso_self_of_card_three {V : Type*} [Finite V]
    (G : SimpleGraph V) (hV : Nat.card V = 3) : G.twoTokenGraph ≃g G :=
  (G.tokenGraphComplIsoNatCard 2 (by omega)).trans
    ((kTokenGraphCastIso G (by omega : Nat.card V - 2 = 1)).trans G.kTokenGraphOneIso)

@[simp]
theorem twoTokenGraph_iso_self_of_card_three_apply_eq_iff {V : Type*} [Finite V]
    (G : SimpleGraph V) (hV : Nat.card V = 3) (P : {s : Finset V // s.card = 2}) (v : V) :
    twoTokenGraph_iso_self_of_card_three G hV P = v ↔ v ∉ P.1 := by
  dsimp only [twoTokenGraph_iso_self_of_card_three]
  rw [RelIso.trans_apply, RelIso.trans_apply]
  let Q := kTokenGraphCastIso G (by omega : Nat.card V - 2 = 1)
    (G.tokenGraphComplIsoNatCard 2 (by omega) P)
  have hQ : (Q.1 : Set V) = (P.1 : Set V)ᶜ :=
    coe_tokenGraphComplIsoNatCard_apply_val G 2 (by omega) P
  rw [G.kTokenGraphOneIso.eq_symm_apply.symm, kTokenGraphOneIso_symm_apply]
  constructor
  · intro hQv
    have hset := congrArg (fun s : {s : Finset V // s.card = 1} ↦ (s.1 : Set V)) hQv
    rw [hQ, Finset.coe_singleton] at hset
    exact Set.mem_compl_iff (P.1 : Set V) v |>.mp (hset ▸ Set.mem_singleton v)
  · intro hvP
    refine Subtype.ext (Finset.coe_injective ?_)
    have hnc : ((P.1 : Set V)ᶜ).ncard = 1 := by rw [← hQ, Set.ncard_coe_finset, Q.2]
    obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp hnc
    have hvw : v = w := Set.mem_singleton_iff.mp (hw ▸ (by simpa using hvP))
    rw [hQ, Finset.coe_singleton, hw, hvw]

@[simp]
theorem mem_twoTokenGraph_iso_self_of_card_three_symm_iff {V : Type*} [Finite V]
    (G : SimpleGraph V) (hV : Nat.card V = 3) (x v : V) :
    x ∈ ((twoTokenGraph_iso_self_of_card_three G hV).symm v).1 ↔ x ≠ v := by
  have hv_not : v ∉ ((twoTokenGraph_iso_self_of_card_three G hV).symm v).1 :=
    (twoTokenGraph_iso_self_of_card_three_apply_eq_iff G hV _ v).mp
      ((twoTokenGraph_iso_self_of_card_three G hV).apply_symm_apply v)
  refine ⟨fun hx hxv ↦ hv_not (hxv ▸ hx), fun hxv ↦ by_contra fun hxS ↦ ?_⟩
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableEq V := Classical.decEq V
  have hsub : ((twoTokenGraph_iso_self_of_card_three G hV).symm v).1 ⊆
      (Finset.univ.erase x).erase v := fun y hy ↦ Finset.mem_erase.mpr
    ⟨fun h ↦ hv_not (h ▸ hy), Finset.mem_erase.mpr ⟨fun h ↦ hxS (h ▸ hy), Finset.mem_univ y⟩⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxv.symm, Finset.mem_univ v⟩),
    Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, ← Nat.card_eq_fintype_card,
    hV, ((twoTokenGraph_iso_self_of_card_three G hV).symm v).2] at hle
  omega

/-- Any two connected finite graphs of order three with isomorphic two-token graphs are
isomorphic. -/
theorem nonempty_iso_of_twoTokenGraph_iso_card_three {U V : Type*} [Finite U] [Finite V]
    {G : SimpleGraph U} {H : SimpleGraph V} (_hG : G.Connected) (_hH : H.Connected)
    (hU : Nat.card U = 3) (hV : Nat.card V = 3)
    (hp : Nonempty (G.twoTokenGraph ≃g H.twoTokenGraph)) : Nonempty (G ≃g H) := by
  obtain ⟨p⟩ := hp
  exact ⟨(twoTokenGraph_iso_self_of_card_three G hU).symm.trans
    (p.trans (twoTokenGraph_iso_self_of_card_three H hV))⟩

private def starFour : SimpleGraph (Fin 4) where
  Adj i j := (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0)
  symm := ⟨fun _ _ h ↦ h.elim Or.inr Or.inl⟩
  loopless := ⟨fun _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ h2 h1) (fun ⟨h1, h2⟩ ↦ h2 h1)⟩

private instance : DecidableRel starFour.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable ((_ = 0 ∧ _ ≠ 0) ∨ (_ = 0 ∧ _ ≠ 0)))

private def pawFour : SimpleGraph (Fin 4) where
  Adj i j := i ≠ j ∧ ¬ (i = 3 ∧ (j = 1 ∨ j = 2)) ∧ ¬ (j = 3 ∧ (i = 1 ∨ i = 2))
  symm := ⟨fun _ _ ⟨hne, h1, h2⟩ ↦ ⟨hne.symm, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private instance : DecidableRel pawFour.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ≠ _ ∧ ¬ _ ∧ ¬ _))

private def diamondFour : SimpleGraph (Fin 4) where
  Adj i j := i ≠ j ∧ ¬ (i = 0 ∧ j = 1) ∧ ¬ (j = 0 ∧ i = 1)
  symm := ⟨fun _ _ ⟨hne, h1, h2⟩ ↦ ⟨hne.symm, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private instance : DecidableRel diamondFour.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ≠ _ ∧ ¬ _ ∧ ¬ _))

private noncomputable def fin4Equiv (v₀ v₁ v₂ v₃ : Fin 4)
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃) : Fin 4 ≃ Fin 4 :=
  let f : Fin 4 → Fin 4
    | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => v₃
  Equiv.ofBijective f <| (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun x y hxy ↦ by
      fin_cases x <;> fin_cases y <;> simp only [f] at hxy
      all_goals first
        | rfl | exact (h01 hxy).elim | exact (h02 hxy).elim | exact (h03 hxy).elim
        | exact (h12 hxy).elim | exact (h13 hxy).elim | exact (h23 hxy).elim
        | exact (h01 hxy.symm).elim | exact (h02 hxy.symm).elim | exact (h03 hxy.symm).elim
        | exact (h12 hxy.symm).elim | exact (h13 hxy.symm).elim | exact (h23 hxy.symm).elim,
      rfl⟩

private lemma fin4_iso_of_le_comap {K M : SimpleGraph (Fin 4)} [DecidableRel K.Adj]
    [DecidableRel M.Adj] (e : Fin 4 ≃ Fin 4) (hcard : #M.edgeFinset = #K.edgeFinset)
    (hle : ∀ i j : Fin 4, M.Adj i j → K.Adj (e i) (e j)) : Nonempty (M ≃g K) := by
  have hsub : M.edgeFinset ⊆ (K.comap e).edgeFinset := fun s hs ↦ by
    induction s using Sym2.ind with | _ i j =>
    exact mem_edgeFinset.mpr (hle i j (mem_edgeFinset.mp hs))
  have hcard_comap : #(K.comap e).edgeFinset = #K.edgeFinset :=
    (SimpleGraph.Iso.comap e K).card_edgeFinset_eq
  rw [edgeFinset_inj.mp (Finset.eq_of_subset_of_card_le hsub (by omega))]
  exact ⟨SimpleGraph.Iso.comap e K⟩

private lemma fin4_iso_of_comap_le {K M : SimpleGraph (Fin 4)} [DecidableRel K.Adj]
    [DecidableRel M.Adj] (e : Fin 4 ≃ Fin 4) (hcard : #M.edgeFinset = #K.edgeFinset)
    (hle : ∀ i j : Fin 4, K.Adj (e i) (e j) → M.Adj i j) : Nonempty (M ≃g K) :=
  (fin4_iso_of_le_comap e.symm hcard.symm fun i j hij ↦ by
    simpa only [Equiv.apply_symm_apply] using hle (e.symm i) (e.symm j)
      (by simpa only [Equiv.apply_symm_apply] using hij)).elim fun σ ↦ ⟨σ.symm⟩

private lemma fin4_degree_sum_four (K : SimpleGraph (Fin 4)) [DecidableRel K.Adj] :
    K.degree 0 + K.degree 1 + K.degree 2 + K.degree 3 = 2 * #K.edgeFinset := by
  simpa only [Fin.sum_univ_four] using K.sum_degrees_eq_twice_card_edges

private lemma fin4_exists_two_compl {a b : Fin 4} (hab : a ≠ b) :
    ∃ c d : Fin 4, c ≠ d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
  have hcard : (Finset.univ \ ({a, b} : Finset (Fin 4))).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hab]
  obtain ⟨c, d, hcd, heq⟩ := Finset.card_eq_two.mp hcard
  have hnot : ∀ x ∈ ({c, d} : Finset (Fin 4)), x ∉ ({a, b} : Finset (Fin 4)) := fun x hx ↦
    (Finset.mem_sdiff.mp (heq ▸ hx)).2
  have hc := hnot c (by simp); have hd := hnot d (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc hd
  exact ⟨c, d, hcd, Ne.symm hc.1, Ne.symm hd.1, Ne.symm hc.2, Ne.symm hd.2⟩

private lemma fin4_exists_one_compl {a b c : Fin 4} (hab : a ≠ b) :
    ∃ d : Fin 4, a ≠ d ∧ b ≠ d ∧ c ≠ d := by
  obtain ⟨u, v, huv, hau, hav, hbu, hbv⟩ := fin4_exists_two_compl hab
  by_cases huc : u = c
  · exact ⟨v, hav, hbv, huc ▸ huv⟩
  · exact ⟨u, hau, hbu, Ne.symm huc⟩

private lemma fin4_univ_eq {v₀ v₁ v₂ v₃ : Fin 4}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃) :
    ({v₀, v₁, v₂, v₃} : Finset (Fin 4)) = Finset.univ :=
  Finset.eq_univ_of_card _ (by simp [h01, h02, h03, h12, h13, h23])

private lemma walk_mem_pair_of_neighbors {V : Type*} {K : SimpleGraph V} {u v w : V}
    (hu : ∀ x, K.Adj u x → x = v) (hv : ∀ x, K.Adj v x → x = u) (p : K.Walk u w) :
    w = u ∨ w = v := by
  suffices ∀ a b, (a = u ∨ a = v) → K.Walk a b → b = u ∨ b = v from this u w (Or.inl rfl) p
  intro a b ha q
  induction q with
  | nil => exact ha
  | @cons _ c _ hac _ ih =>
    apply ih; rcases ha with rfl | rfl; exacts [Or.inr (hu c hac), Or.inl (hv c hac)]

private lemma adj_eq_of_deg_one {K : SimpleGraph (Fin 4)} [DecidableRel K.Adj]
    {a b : Fin 4} (hab : K.Adj a b) (ha : K.degree a = 1) :
    ∀ x, K.Adj a x → x = b := by
  have hsing : K.neighborFinset a = {b} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨(K.mem_neighborFinset a b).mpr hab, fun y hy ↦ by
      by_contra hne
      have hsub : ({b, y} : Finset (Fin 4)) ⊆ K.neighborFinset a := fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with h | hz
        · rw [h]; exact (K.mem_neighborFinset a b).mpr hab
        · rw [Finset.mem_singleton.mp hz]; exact hy
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair (Ne.symm hne), K.card_neighborFinset_eq_degree, ha] at hle; omega⟩
  exact fun x hax ↦ Finset.mem_singleton.mp (hsing ▸ (K.mem_neighborFinset a x).mpr hax)

private lemma not_connected_of_deg_one_edge {K : SimpleGraph (Fin 4)} [DecidableRel K.Adj]
    {u v : Fin 4} (hadj : K.Adj u v) (hu : K.degree u = 1) (hv : K.degree v = 1) :
    ¬ K.Connected := by
  intro hK
  obtain ⟨w, -, _, huw, _, hvw, -⟩ := fin4_exists_two_compl hadj.ne
  obtain ⟨p⟩ := hK u w
  exact (walk_mem_pair_of_neighbors (adj_eq_of_deg_one hadj hu)
    (adj_eq_of_deg_one hadj.symm hv) p).elim huw.symm hvw.symm

private lemma fin4_connected_edge_card_ne_two (K : SimpleGraph (Fin 4)) [DecidableRel K.Adj]
    (hK : K.Connected) : #K.edgeFinset ≠ 2 := by
  intro hm
  have hpos : ∀ v : Fin 4, 1 ≤ K.degree v := fun v ↦ hK.preconnected.degree_pos_of_nontrivial v
  have hsum := fin4_degree_sum_four K; rw [hm] at hsum
  have h0 := hpos 0; have h1 := hpos 1; have h2 := hpos 2; have h3 := hpos 3
  have hd : ∀ v : Fin 4, K.degree v = 1 := fun v ↦ match v with
    | 0 => by omega | 1 => by omega | 2 => by omega | 3 => by omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [K.card_neighborFinset_eq_degree, hd 0]; omega)
  exact not_connected_of_deg_one_edge ((K.mem_neighborFinset 0 a).mp ha) (hd 0) (hd a) hK

private lemma fin4_connected_edge_card_three (K : SimpleGraph (Fin 4)) [DecidableRel K.Adj]
    (hK : K.Connected) (hm : #K.edgeFinset = 3) :
    Nonempty (pathGraph 4 ≃g K) ∨ Nonempty (starFour ≃g K) := by
  have hpos : ∀ v : Fin 4, 1 ≤ K.degree v := fun v ↦ hK.preconnected.degree_pos_of_nontrivial v
  have hle3 : ∀ v : Fin 4, K.degree v ≤ 3 := fun v ↦ by
    have := K.degree_lt_card_verts v; simp at this; omega
  have hsum := fin4_degree_sum_four K; rw [hm] at hsum
  by_cases h3 : ∃ v : Fin 4, K.degree v = 3
  · obtain ⟨v₀, hv₀⟩ := h3
    have hcard3 : (Finset.univ.erase v₀).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, Fintype.card_fin]
    obtain ⟨v₁, v₂, v₃, h12, h13, h23, heq⟩ := Finset.card_eq_three.mp hcard3
    have hv0_not : ∀ x ∈ ({v₁, v₂, v₃} : Finset (Fin 4)), v₀ ≠ x := fun x hx ↦
      (Finset.mem_erase.mp (heq ▸ hx)).1.symm
    have h01 := hv0_not v₁ (by simp); have h02 := hv0_not v₂ (by simp)
    have h03 := hv0_not v₃ (by simp)
    have hn0 : K.neighborFinset v₀ = {v₁, v₂, v₃} := by
      rw [← heq]
      refine Finset.eq_of_subset_of_card_le (fun x hx ↦ Finset.mem_erase.mpr
        ⟨((K.mem_neighborFinset v₀ x).mp hx).ne.symm, Finset.mem_univ x⟩) ?_
      rw [K.card_neighborFinset_eq_degree, hv₀, hcard3]
    have h01_adj : K.Adj v₀ v₁ := (K.mem_neighborFinset v₀ v₁).mp (hn0 ▸ by simp)
    have h02_adj : K.Adj v₀ v₂ := (K.mem_neighborFinset v₀ v₂).mp (hn0 ▸ by simp)
    have h03_adj : K.Adj v₀ v₃ := (K.mem_neighborFinset v₀ v₃).mp (hn0 ▸ by simp)
    refine Or.inr (fin4_iso_of_le_comap (fin4Equiv v₀ v₁ v₂ v₃ h01 h02 h03 h12 h13 h23)
      (by rw [hm]; decide) fun i j ↦ ?_)
    fin_cases i <;> fin_cases j <;> dsimp only [fin4Equiv, Equiv.ofBijective_apply]
    all_goals first
      | exact fun h ↦ absurd h (by decide)
      | exact fun _ ↦ h01_adj | exact fun _ ↦ h01_adj.symm
      | exact fun _ ↦ h02_adj | exact fun _ ↦ h02_adj.symm
      | exact fun _ ↦ h03_adj | exact fun _ ↦ h03_adj.symm
  · push Not at h3
    have h1ex : ∃ v : Fin 4, K.degree v = 1 := by
      by_contra hall; push Not at hall
      have h2 : ∀ v : Fin 4, 2 ≤ K.degree v := fun v ↦
        Nat.lt_of_le_of_ne (hpos v) (Ne.symm (hall v))
      have d0 := h2 0; have d1 := h2 1; have d2 := h2 2; have d3 := h2 3; omega
    obtain ⟨v₀, hv₀⟩ := h1ex
    obtain ⟨v₁, hv₁_set⟩ := Finset.card_eq_one.mp (K.card_neighborFinset_eq_degree v₀ ▸ hv₀)
    have h01_adj : K.Adj v₀ v₁ := (K.mem_neighborFinset v₀ v₁).mp (hv₁_set ▸ by simp)
    have h01 : v₀ ≠ v₁ := h01_adj.ne
    have hdv1 : K.degree v₁ = 2 := le_antisymm
      (Nat.lt_succ_iff.mp (lt_of_le_of_ne (hle3 v₁) (h3 v₁)))
      (Nat.lt_of_le_of_ne (hpos v₁) fun h1 ↦ not_connected_of_deg_one_edge h01_adj hv₀ h1.symm hK)
    have hcard_er : ((K.neighborFinset v₁).erase v₀).card = 1 := by
      rw [Finset.card_erase_of_mem ((K.mem_neighborFinset v₁ v₀).mpr h01_adj.symm),
        K.card_neighborFinset_eq_degree, hdv1]
    obtain ⟨v₂, hv₂_er⟩ := Finset.card_eq_one.mp hcard_er
    have hv₂_mem : v₂ ∈ (K.neighborFinset v₁).erase v₀ := hv₂_er ▸ Finset.mem_singleton_self v₂
    have h02 : v₀ ≠ v₂ := (Finset.mem_erase.mp hv₂_mem).1.symm
    have h12_adj : K.Adj v₁ v₂ := (K.mem_neighborFinset v₁ v₂).mp (Finset.mem_erase.mp hv₂_mem).2
    have h12 : v₁ ≠ v₂ := h12_adj.ne
    obtain ⟨v₃, h03, h13, h23⟩ := fin4_exists_one_compl h01 (c := v₂)
    have h23_adj : K.Adj v₂ v₃ := by
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [K.card_neighborFinset_eq_degree]; exact hpos v₃)
      have hadj : K.Adj v₃ z := (K.mem_neighborFinset v₃ z).mp hz
      by_cases hz2 : z = v₂; · exact hz2 ▸ hadj.symm
      exfalso
      have hz0 : z ≠ v₀ := fun h ↦ h13 (Finset.mem_singleton.mp
        (hv₁_set ▸ (K.mem_neighborFinset v₀ v₃).mpr (h ▸ hadj).symm)).symm
      have hz1 : z ≠ v₁ := fun h ↦ by
        have hn1 : K.neighborFinset v₁ = {v₀, v₂} := (Finset.eq_of_subset_of_card_le
          (fun w hw ↦ by
            rcases Finset.mem_insert.mp hw with hw0 | hw
            · rw [hw0]; exact (K.mem_neighborFinset v₁ v₀).mpr h01_adj.symm
            · rw [Finset.mem_singleton.mp hw]; exact (K.mem_neighborFinset v₁ v₂).mpr h12_adj)
          (by rw [Finset.card_pair h02, K.card_neighborFinset_eq_degree, hdv1])).symm
        have hm := hn1 ▸ (K.mem_neighborFinset v₁ v₃).mpr (h ▸ hadj).symm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm; exact hm.elim h03.symm h23.symm
      have hz_mem : z ∈ ({v₀, v₁, v₂, v₃} : Finset (Fin 4)) :=
        fin4_univ_eq h01 h02 h03 h12 h13 h23 ▸ Finset.mem_univ z
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz_mem
      rcases hz_mem with h | h | h | h
      exacts [hz0 h, hz1 h, hz2 h, hadj.ne h.symm]
    refine Or.inl (fin4_iso_of_le_comap (fin4Equiv v₀ v₁ v₂ v₃ h01 h02 h03 h12 h13 h23)
      (by rw [hm]; decide) fun i j ↦ ?_)
    fin_cases i <;> fin_cases j <;> dsimp only [fin4Equiv, Equiv.ofBijective_apply]
    all_goals first
      | exact fun h ↦ absurd h (by decide)
      | exact fun _ ↦ h01_adj | exact fun _ ↦ h01_adj.symm
      | exact fun _ ↦ h12_adj | exact fun _ ↦ h12_adj.symm
      | exact fun _ ↦ h23_adj | exact fun _ ↦ h23_adj.symm

private lemma fin4_connected_edge_card_four (K : SimpleGraph (Fin 4)) [DecidableRel K.Adj]
    (hK : K.Connected) (hm : #K.edgeFinset = 4) :
    Nonempty (cycleGraph 4 ≃g K) ∨ Nonempty (pawFour ≃g K) := by
  have hpos : ∀ v : Fin 4, 1 ≤ K.degree v := fun v ↦ hK.preconnected.degree_pos_of_nontrivial v
  have hsum := fin4_degree_sum_four K; rw [hm] at hsum
  by_cases hreg : ∀ v : Fin 4, K.degree v = 2
  · obtain ⟨v₁, v₃, h13, hv0_set⟩ :=
      Finset.card_eq_two.mp (K.card_neighborFinset_eq_degree 0 ▸ hreg 0)
    have h01_adj : K.Adj 0 v₁ := (K.mem_neighborFinset 0 v₁).mp (hv0_set ▸ by simp)
    have h03_adj : K.Adj 0 v₃ := (K.mem_neighborFinset 0 v₃).mp (hv0_set ▸ by simp)
    have h01 : (0 : Fin 4) ≠ v₁ := h01_adj.ne
    have h03 : (0 : Fin 4) ≠ v₃ := h03_adj.ne
    obtain ⟨v₂, h02, h12, h32⟩ := fin4_exists_one_compl h01 (c := v₃)
    have h23 := h32.symm
    have hn2_sub : K.neighborFinset v₂ ⊆ {v₁, v₃} := fun x hx ↦ by
      have hadj : K.Adj v₂ x := (K.mem_neighborFinset v₂ x).mp hx
      have hx_mem : x ∈ ({0, v₁, v₂, v₃} : Finset (Fin 4)) :=
        fin4_univ_eq h01 h02 h03 h12 h13 h23 ▸ Finset.mem_univ x
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx_mem
      rcases hx_mem with h | h | h | h
      · have hm0 := hv0_set ▸ (K.mem_neighborFinset 0 v₂).mpr (h ▸ hadj).symm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm0
        exact absurd hm0 (not_or.mpr ⟨h12.symm, h23⟩)
      · rw [h]; exact Finset.mem_insert_self v₁ {v₃}
      · exact (hadj.ne h.symm).elim
      · rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v₃)
    have hn2 : K.neighborFinset v₂ = {v₁, v₃} := Finset.eq_of_subset_of_card_le hn2_sub
      (by rw [Finset.card_pair h13, K.card_neighborFinset_eq_degree, hreg v₂])
    have h12_adj : K.Adj v₁ v₂ := ((K.mem_neighborFinset v₂ v₁).mp (hn2 ▸ by simp)).symm
    have h23_adj : K.Adj v₂ v₃ := (K.mem_neighborFinset v₂ v₃).mp (hn2 ▸ by simp)
    refine Or.inl (fin4_iso_of_le_comap (fin4Equiv 0 v₁ v₂ v₃ h01 h02 h03 h12 h13 h23)
      (by rw [hm]; decide) fun i j ↦ ?_)
    fin_cases i <;> fin_cases j <;> dsimp only [fin4Equiv, Equiv.ofBijective_apply]
    all_goals first
      | exact fun h ↦ absurd h (by decide)
      | exact fun _ ↦ h01_adj | exact fun _ ↦ h01_adj.symm
      | exact fun _ ↦ h12_adj | exact fun _ ↦ h12_adj.symm
      | exact fun _ ↦ h23_adj | exact fun _ ↦ h23_adj.symm
      | exact fun _ ↦ h03_adj | exact fun _ ↦ h03_adj.symm
  · have h1ex : ∃ v₃ : Fin 4, K.degree v₃ = 1 := by
      by_contra hall; push Not at hall
      have h2 : ∀ v : Fin 4, 2 ≤ K.degree v := fun v ↦
        Nat.lt_of_le_of_ne (hpos v) (Ne.symm (hall v))
      have d0 := h2 0; have d1 := h2 1; have d2 := h2 2; have d3 := h2 3
      exact hreg fun v ↦ match v with
        | 0 => by omega | 1 => by omega | 2 => by omega | 3 => by omega
    obtain ⟨v₃, hv₃⟩ := h1ex
    obtain ⟨v₀, hv₃_set⟩ := Finset.card_eq_one.mp (K.card_neighborFinset_eq_degree v₃ ▸ hv₃)
    have h03_adj : K.Adj v₀ v₃ := ((K.mem_neighborFinset v₃ v₀).mp (hv₃_set ▸ by simp)).symm
    have h03 : v₀ ≠ v₃ := h03_adj.ne
    obtain ⟨v₁, v₂, h12, h01, h02, h31, h32⟩ := fin4_exists_two_compl h03
    have hv3_only : ∀ w : Fin 4, K.Adj v₃ w → w = v₀ := fun w hw ↦
      Finset.mem_singleton.mp (hv₃_set ▸ (K.mem_neighborFinset v₃ w).mpr hw)
    refine Or.inr (fin4_iso_of_comap_le (fin4Equiv v₀ v₁ v₂ v₃ h01 h02 h03 h12 h31.symm h32.symm)
      (by rw [hm]; decide) fun i j hKij ↦ ⟨fun hij ↦ hKij.ne (congrArg _ hij), ?_, ?_⟩)
    · rintro ⟨rfl, rfl | rfl⟩; exacts [h01.symm (hv3_only v₁ hKij), h02.symm (hv3_only v₂ hKij)]
    · rintro ⟨rfl, rfl | rfl⟩
      exacts [h01.symm (hv3_only v₁ hKij.symm), h02.symm (hv3_only v₂ hKij.symm)]

private lemma fin4_edgeFinset_sub_top (K : SimpleGraph (Fin 4)) [DecidableRel K.Adj] :
    K.edgeFinset ⊆ (⊤ : SimpleGraph (Fin 4)).edgeFinset := fun e he ↦ by
  induction e using Sym2.ind with | _ x y => exact mem_edgeFinset.mpr (mem_edgeFinset.mp he).ne

private lemma fin4_edge_card_five (K : SimpleGraph (Fin 4)) [DecidableRel K.Adj]
    (hm : #K.edgeFinset = 5) : Nonempty (diamondFour ≃g K) := by
  have htop6 : #(⊤ : SimpleGraph (Fin 4)).edgeFinset = 6 := by decide
  obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp (by
    rw [Finset.card_sdiff_of_subset (fin4_edgeFinset_sub_top K), htop6, hm] :
    ((⊤ : SimpleGraph (Fin 4)).edgeFinset \ K.edgeFinset).card = 1)
  have he₀_mem := he₀ ▸ Finset.mem_singleton_self e₀
  induction e₀ using Sym2.ind with | _ v₀ v₁ =>
  have h01 : v₀ ≠ v₁ := mem_edgeFinset.mp (Finset.mem_sdiff.mp he₀_mem).1
  obtain ⟨v₂, v₃, h23, h02, h03, h12, h13⟩ := fin4_exists_two_compl h01
  refine fin4_iso_of_comap_le (fin4Equiv v₀ v₁ v₂ v₃ h01 h02 h03 h12 h13 h23)
    (by rw [hm]; decide) fun i j hKij ↦ ⟨fun hij ↦ hKij.ne (congrArg _ hij), ?_, ?_⟩
  · rintro ⟨rfl, rfl⟩; exact (Finset.mem_sdiff.mp he₀_mem).2 (mem_edgeFinset.mpr hKij)
  · rintro ⟨rfl, rfl⟩; exact (Finset.mem_sdiff.mp he₀_mem).2 (mem_edgeFinset.mpr hKij.symm)

private lemma fin4_edge_card_six (K : SimpleGraph (Fin 4)) [DecidableRel K.Adj]
    (hm : #K.edgeFinset = 6) : K = ⊤ :=
  edgeFinset_inj.mp (Finset.eq_of_subset_of_card_le (fin4_edgeFinset_sub_top K)
    (by rw [hm]; decide))

private lemma not_iso_twoTokenGraph_pathFour_starFour :
    IsEmpty ((pathGraph 4).twoTokenGraph ≃g starFour.twoTokenGraph) := by
  let _ : DecidableRel (pathGraph 4).twoTokenGraph.Adj := Classical.decRel _
  let _ : DecidableRel starFour.twoTokenGraph.Adj := Classical.decRel _
  refine ⟨fun p ↦ ?_⟩
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have hdeg_P₀ : (pathGraph 4).twoTokenGraph.degree (tokenPair h01) = 1 := by
    rw [degree_twoTokenGraph_tokenPair (pathGraph 4) h01]; decide
  have hdeg_star :
      ∀ Q : {s : Finset (Fin 4) // s.card = 2}, starFour.twoTokenGraph.degree Q = 2 := fun Q ↦ by
    obtain ⟨x, y, hxy, rfl⟩ := exists_tokenPair_eq Q
    rw [degree_twoTokenGraph_tokenPair starFour hxy]
    fin_cases x <;> fin_cases y <;> first | exact (hxy rfl).elim | decide
  have heq := p.degree_eq (tokenPair h01)
  rw [hdeg_P₀, hdeg_star (p (tokenPair h01))] at heq; omega

private lemma not_iso_twoTokenGraph_cycleFour_pawFour :
    IsEmpty ((cycleGraph 4).twoTokenGraph ≃g pawFour.twoTokenGraph) := by
  let _ : DecidableRel (cycleGraph 4).twoTokenGraph.Adj := Classical.decRel _
  let _ : DecidableRel pawFour.twoTokenGraph.Adj := Classical.decRel _
  refine ⟨fun p ↦ ?_⟩
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  have hdeg_P₀ : (cycleGraph 4).twoTokenGraph.degree (tokenPair h02) = 4 := by
    rw [degree_twoTokenGraph_tokenPair (cycleGraph 4) h02]; decide
  have hdeg_paw :
      ∀ Q : {s : Finset (Fin 4) // s.card = 2}, pawFour.twoTokenGraph.degree Q ≤ 3 := fun Q ↦ by
    obtain ⟨x, y, hxy, rfl⟩ := exists_tokenPair_eq Q
    rw [degree_twoTokenGraph_tokenPair pawFour hxy]
    fin_cases x <;> fin_cases y <;> first | exact (hxy rfl).elim | decide
  have hle := hdeg_paw (p (tokenPair h02))
  rw [p.degree_eq (tokenPair h02), hdeg_P₀] at hle; omega

private lemma fin4_pair_iso {A B C D : SimpleGraph (Fin 4)}
    (h1 : Nonempty (A ≃g C) ∨ Nonempty (B ≃g C))
    (h2 : Nonempty (A ≃g D) ∨ Nonempty (B ≃g D))
    (p : C.twoTokenGraph ≃g D.twoTokenGraph)
    (hne : IsEmpty (A.twoTokenGraph ≃g B.twoTokenGraph)) : Nonempty (C ≃g D) := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> obtain ⟨σ1⟩ := h1 <;> obtain ⟨σ2⟩ := h2
  · exact ⟨σ1.symm.trans σ2⟩
  · exact (hne.false (σ1.twoToken.trans (p.trans σ2.symm.twoToken))).elim
  · exact (hne.false (σ2.twoToken.trans (p.symm.trans σ1.symm.twoToken))).elim
  · exact ⟨σ1.symm.trans σ2⟩

/-- Any two connected finite graphs of order four with isomorphic two-token graphs are
isomorphic. -/
theorem nonempty_iso_of_twoTokenGraph_iso_card_four {U V : Type*} [Finite U] [Finite V]
    {G : SimpleGraph U} {H : SimpleGraph V} (hG : G.Connected) (hH : H.Connected)
    (hU : Nat.card U = 4) (hV : Nat.card V = 4)
    (hp : Nonempty (G.twoTokenGraph ≃g H.twoTokenGraph)) : Nonempty (G ≃g H) := by
  classical
  obtain ⟨p⟩ := hp
  let isoG : G ≃g G.comap (Finite.equivFinOfCardEq hU).symm :=
    (SimpleGraph.Iso.comap (Finite.equivFinOfCardEq hU).symm G).symm
  let isoH : H ≃g H.comap (Finite.equivFinOfCardEq hV).symm :=
    (SimpleGraph.Iso.comap (Finite.equivFinOfCardEq hV).symm H).symm
  let G' := G.comap (Finite.equivFinOfCardEq hU).symm
  let H' := H.comap (Finite.equivFinOfCardEq hV).symm
  have hG' : G'.Connected := isoG.connected_iff.mp hG
  have hH' : H'.Connected := isoH.connected_iff.mp hH
  let p' : G'.twoTokenGraph ≃g H'.twoTokenGraph :=
    isoG.symm.twoToken.trans (p.trans isoH.twoToken)
  have he_tok : Nat.card G'.twoTokenGraph.edgeSet = Nat.card H'.twoTokenGraph.edgeSet :=
    Nat.card_congr p'.mapEdgeSet
  rw [natCard_edgeSet_twoTokenGraph, natCard_edgeSet_twoTokenGraph, Nat.card_eq_fintype_card,
    Fintype.card_fin] at he_tok
  have hm_eq : #G'.edgeFinset = #H'.edgeFinset := by
    simpa only [Nat.card_eq_fintype_card, card_edgeSet] using (by omega :
      Nat.card G'.edgeSet = Nat.card H'.edgeSet)
  suffices hfin4 : Nonempty (G' ≃g H') by
    obtain ⟨σ⟩ := hfin4; exact ⟨isoG.trans (σ.trans isoH.symm)⟩
  have hpos : ∀ v : Fin 4, 1 ≤ G'.degree v := fun v ↦ hG'.preconnected.degree_pos_of_nontrivial v
  have hle3 : ∀ v : Fin 4, G'.degree v ≤ 3 := fun v ↦ by
    have := G'.degree_lt_card_verts v; simp at this; omega
  have hsum := fin4_degree_sum_four G'
  have p0 := hpos 0; have p1 := hpos 1; have p2 := hpos 2; have p3 := hpos 3
  have q0 := hle3 0; have q1 := hle3 1; have q2 := hle3 2; have q3 := hle3 3
  have hne2 := fin4_connected_edge_card_ne_two G' hG'
  rcases (by omega : #G'.edgeFinset = 3 ∨ #G'.edgeFinset = 4 ∨
      #G'.edgeFinset = 5 ∨ #G'.edgeFinset = 6) with h3 | h4 | h5 | h6'
  · exact fin4_pair_iso (fin4_connected_edge_card_three G' hG' h3)
      (fin4_connected_edge_card_three H' hH' (hm_eq ▸ h3)) p'
      not_iso_twoTokenGraph_pathFour_starFour
  · exact fin4_pair_iso (fin4_connected_edge_card_four G' hG' h4)
      (fin4_connected_edge_card_four H' hH' (hm_eq ▸ h4)) p'
      not_iso_twoTokenGraph_cycleFour_pawFour
  · obtain ⟨σG⟩ := fin4_edge_card_five G' h5
    obtain ⟨σH⟩ := fin4_edge_card_five H' (hm_eq ▸ h5)
    exact ⟨σG.symm.trans σH⟩
  · rw [fin4_edge_card_six G' h6', fin4_edge_card_six H' (hm_eq ▸ h6')]
    exact ⟨Iso.refl⟩

end SmallUnique

/-! ### 2. Cartesian Primality of Connected Two-Token Graphs -/

section CartesianPrime

private def isRed {V A B : Type*} {G : SimpleGraph V} {GA : SimpleGraph A} {GB : SimpleGraph B}
    (ψ : G.twoTokenGraph ≃g GA □ GB) (P Q : {s : Finset V // s.card = 2}) : Prop :=
  (ψ P).2 = (ψ Q).2 ∧ GA.Adj (ψ P).1 (ψ Q).1

private def isBlue {V A B : Type*} {G : SimpleGraph V} {GA : SimpleGraph A} {GB : SimpleGraph B}
    (ψ : G.twoTokenGraph ≃g GA □ GB) (P Q : {s : Finset V // s.card = 2}) : Prop :=
  (ψ P).1 = (ψ Q).1 ∧ GB.Adj (ψ P).2 (ψ Q).2

private lemma isBlue_symm {V A B : Type*} {G : SimpleGraph V} {GA : SimpleGraph A}
    {GB : SimpleGraph B} {ψ : G.twoTokenGraph ≃g GA □ GB} {P Q : {s : Finset V // s.card = 2}}
    (h : isBlue ψ P Q) : isBlue ψ Q P :=
  ⟨h.1.symm, h.2.symm⟩

private lemma isRed_adj {V A B : Type*} {G : SimpleGraph V} {GA : SimpleGraph A}
    {GB : SimpleGraph B} {ψ : G.twoTokenGraph ≃g GA □ GB} {P Q : {s : Finset V // s.card = 2}}
    (h : isRed ψ P Q) : G.twoTokenGraph.Adj P Q :=
  ψ.map_rel_iff.mp (Or.inl ⟨h.2, h.1⟩)

private lemma isBlue_adj {V A B : Type*} {G : SimpleGraph V} {GA : SimpleGraph A}
    {GB : SimpleGraph B} {ψ : G.twoTokenGraph ≃g GA □ GB} {P Q : {s : Finset V // s.card = 2}}
    (h : isBlue ψ P Q) : G.twoTokenGraph.Adj P Q :=
  ψ.map_rel_iff.mp (Or.inr ⟨h.2, h.1⟩)

private lemma isRed_or_isBlue_of_adj {V A B : Type*} {G : SimpleGraph V} {GA : SimpleGraph A}
    {GB : SimpleGraph B} (ψ : G.twoTokenGraph ≃g GA □ GB) {P Q : {s : Finset V // s.card = 2}}
    (h : G.twoTokenGraph.Adj P Q) : isRed ψ P Q ∨ isBlue ψ P Q := by
  rcases ψ.map_rel_iff.mpr h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  exacts [Or.inl ⟨h2, h1⟩, Or.inr ⟨h2, h1⟩]

private lemma not_isRed_and_isBlue {V A B : Type*} {G : SimpleGraph V} {GA : SimpleGraph A}
    {GB : SimpleGraph B} {ψ : G.twoTokenGraph ≃g GA □ GB} {P Q : {s : Finset V // s.card = 2}}
    (hr : isRed ψ P Q) (hb : isBlue ψ P Q) : False :=
  hr.2.ne hb.1

private lemma boxProd_commonNeighbors {A B : Type*} {GA : SimpleGraph A} {GB : SimpleGraph B}
    {a₁ a₂ : A} {b₁ b₂ : B} (ha : GA.Adj a₁ a₂) (hb : GB.Adj b₁ b₂) :
    (GA □ GB).commonNeighbors (a₁, b₁) (a₂, b₂) = {(a₂, b₁), (a₁, b₂)} := by
  ext ⟨x, y⟩
  simp only [mem_commonNeighbors, boxProd_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
    Prod.ext_iff]
  constructor
  · rintro ⟨⟨_, hby⟩ | ⟨_, hax⟩, ⟨_, hb2⟩ | ⟨_, ha2⟩⟩
    · exact (hb.ne (hby.trans hb2.symm)).elim
    · exact Or.inl ⟨ha2.symm, hby.symm⟩
    · exact Or.inr ⟨hax.symm, hb2.symm⟩
    · exact (ha.ne (hax.trans ha2.symm)).elim
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨Or.inl ⟨ha, rfl⟩, Or.inr ⟨hb.symm, rfl⟩⟩
    · exact ⟨Or.inr ⟨hb, rfl⟩, Or.inl ⟨ha.symm, rfl⟩⟩

private lemma mixedSquare_spec {V A B : Type*} {G : SimpleGraph V} {GA : SimpleGraph A}
    {GB : SimpleGraph B} (ψ : G.twoTokenGraph ≃g GA □ GB)
    {P R Bu : {s : Finset V // s.card = 2}} (hPR : isRed ψ P R) (hPB : isBlue ψ P Bu) :
    let Q := ψ.symm ((ψ R).1, (ψ Bu).2)
    P ≠ Q ∧ R ≠ Bu ∧ isBlue ψ R Q ∧ isRed ψ Bu Q ∧
      G.twoTokenGraph.commonNeighbors P Q = {R, Bu} ∧
      G.twoTokenGraph.commonNeighbors R Bu = {P, Q} := by
  intro Q
  have hQ_eq : ψ Q = ((ψ R).1, (ψ Bu).2) := ψ.apply_symm_apply _
  have hR_eq : ψ R = ((ψ R).1, (ψ P).2) := Prod.ext rfl hPR.1.symm
  have hB_eq : ψ Bu = ((ψ P).1, (ψ Bu).2) := Prod.ext hPB.1.symm rfl
  have hPQ : P ≠ Q := fun h ↦ hPR.2.ne (by simpa [hQ_eq] using congrArg (fun x ↦ (ψ x).1) h)
  have hRB : R ≠ Bu := fun h ↦
    hPR.2.ne (hPB.1.trans (congrArg (fun x ↦ (ψ x).1) h).symm)
  have hRQ : isBlue ψ R Q := ⟨by rw [hQ_eq], by rw [hQ_eq, ← hPR.1]; exact hPB.2⟩
  have hBQ : isRed ψ Bu Q := ⟨by rw [hQ_eq], by rw [hQ_eq, ← hPB.1]; exact hPR.2⟩
  have hcn₁ := boxProd_commonNeighbors hPR.2 hPB.2
  have hcn₂ := boxProd_commonNeighbors hPR.2.symm hPB.2
  have lift_cn : ∀ {U V' X Y : {s : Finset V // s.card = 2}},
      (GA □ GB).commonNeighbors (ψ U) (ψ V') = {ψ X, ψ Y} →
      G.twoTokenGraph.commonNeighbors U V' = {X, Y} := by
    intro U V' X Y h
    ext Z
    have hZ : Z ∈ G.twoTokenGraph.commonNeighbors U V' ↔
        ψ Z ∈ (GA □ GB).commonNeighbors (ψ U) (ψ V') := by
      simp only [mem_commonNeighbors, ψ.map_rel_iff]
    rw [hZ, h, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff, ψ.injective.eq_iff, ψ.injective.eq_iff]
  refine ⟨hPQ, hRB, hRQ, hBQ, lift_cn ?_, lift_cn ?_⟩
  · simpa [← hQ_eq, ← hR_eq, ← hB_eq] using hcn₁
  · simpa [← hQ_eq, ← hR_eq, ← hB_eq] using hcn₂

private lemma mixedSquare_common_vertex {V A B : Type*} {G : SimpleGraph V} {GA : SimpleGraph A}
    {GB : SimpleGraph B} (ψ : G.twoTokenGraph ≃g GA □ GB)
    {P R Bu : {s : Finset V // s.card = 2}} (hPR : isRed ψ P R) (hPB : isBlue ψ P Bu)
    {s : V} (hsR : s ∈ R.1) (hsB : s ∈ Bu.1) :
    let Q := ψ.symm ((ψ R).1, (ψ Bu).2)
    ∃ r : V, r ∈ P.1 ∧ r ∈ R.1 ∧ r ∈ Q.1 ∧ r ∈ Bu.1 := by
  intro Q
  obtain ⟨hPQ, hRB, hRQ, hBQ, hcnPQ, hcnRB⟩ := mixedSquare_spec ψ hPR hPB
  have hncPQ : (G.twoTokenGraph.commonNeighbors P Q).ncard = 2 := by
    rw [hcnPQ, Set.ncard_pair hRB]
  have hncRB : (G.twoTokenGraph.commonNeighbors R Bu).ncard = 2 := by
    rw [hcnRB, Set.ncard_pair hPQ]
  rcases twoTokenGraph_fourCycle_dichotomy G hPQ hRB (isRed_adj hPR) (isBlue_adj hRQ)
      (isRed_adj hBQ).symm (isBlue_adj hPB).symm hncPQ hncRB with
    ⟨r, hrP, hrR, hrQ, hrB⟩ |
      ⟨a, b, c, d, hac, had, hbc, hbd, hab, hcd, -, -, -, hP1, -, hP3⟩
  · exact ⟨r, hrP, hrR, hrQ, hrB⟩
  · exfalso
    rw [hP1, mem_tokenPair_iff] at hsR
    rw [hP3, mem_tokenPair_iff] at hsB
    rcases hsR with rfl | rfl <;> rcases hsB with h | h
    exacts [hab h, hac h, hbd h.symm, hcd h.symm]

private lemma prime_not_mixed {V A B : Type*} {G : SimpleGraph V} {GA : SimpleGraph A}
    {GB : SimpleGraph B} (φ : G.twoTokenGraph ≃g GA □ GB) {x v y : V}
    (hxv : x ≠ v) (hvy : v ≠ y) (hxy : x ≠ y)
    (hr : isRed φ (tokenPair hxy) (tokenPair hxv))
    (hb : isBlue φ (tokenPair hxy) (tokenPair hvy)) : False := by
  obtain ⟨r, hrP, hrR, -, hrB⟩ := mixedSquare_common_vertex φ hr hb
    ((mem_tokenPair_iff hxv).mpr (Or.inr rfl)) ((mem_tokenPair_iff hvy).mpr (Or.inl rfl))
  rw [mem_tokenPair_iff] at hrP hrR hrB
  rcases hrP with rfl | rfl
  · exact hrB.elim hxv hxy
  · exact hrR.elim hxy.symm hvy.symm

private lemma twoPath_same_color {V A B : Type*} {G : SimpleGraph V} {GA : SimpleGraph A}
    {GB : SimpleGraph B} (ψ : G.twoTokenGraph ≃g GA □ GB) {x v y : V}
    (hxv : x ≠ v) (hvy : v ≠ y) (hxy : x ≠ y) (hGxv : G.Adj x v) (hGvy : G.Adj v y) :
    (isRed ψ (tokenPair hxy) (tokenPair hxv) ∧
      isRed ψ (tokenPair hxy) (tokenPair hvy)) ∨
    (isBlue ψ (tokenPair hxy) (tokenPair hxv) ∧
      isBlue ψ (tokenPair hxy) (tokenPair hvy)) := by
  have hadj_vx : G.twoTokenGraph.Adj (tokenPair hxy) (tokenPair hxv) :=
    (tokenGraph_two_adj_tokenPair_left G hxy hxv).mpr hGvy.symm
  have hadj_vy : G.twoTokenGraph.Adj (tokenPair hxy) (tokenPair hvy) :=
    (tokenGraph_two_adj_tokenPair_right G hxy hvy).mpr hGxv
  rcases isRed_or_isBlue_of_adj ψ hadj_vx with h1 | h1 <;>
    rcases isRed_or_isBlue_of_adj ψ hadj_vy with h2 | h2
  · exact Or.inl ⟨h1, h2⟩
  · exact (prime_not_mixed ψ hxv hvy hxy h1 h2).elim
  · exact (prime_not_mixed (ψ.trans (boxProdComm GA GB)) hxv hvy hxy
      ⟨h1.1, h1.2⟩ ⟨h2.1, h2.2⟩).elim
  · exact Or.inr ⟨h1, h2⟩

private lemma isPath_ne_third {V : Type*} {G : SimpleGraph V} {a b c d : V}
    {hab : G.Adj a b} {hbc : G.Adj b c} {q : G.Walk c d}
    (hp : (Walk.cons hab (Walk.cons hbc q)).IsPath) : a ≠ c := fun h ↦ by
  have hnd := hp.support_nodup; rw [Walk.support_cons, Walk.support_cons] at hnd
  exact (List.nodup_cons.mp hnd).1 (List.mem_cons_of_mem _ (h ▸ q.start_mem_support))

private lemma exists_twoPath_of_connected {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 3 ≤ Nat.card V) :
    ∃ x v y : V, x ≠ v ∧ v ≠ y ∧ x ≠ y ∧ G.Adj x v ∧ G.Adj v y := by
  have hfin : Finite V := Nat.finite_of_card_ne_zero (by omega)
  have hft : Fintype V := Fintype.ofFinite V
  have hlt : 2 < (Finset.univ : Finset V).card := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]; omega
  obtain ⟨a, b, c, -, -, -, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp hlt
  obtain ⟨p, hp⟩ := hG.exists_isPath a b
  cases p with
  | nil => exact (hab rfl).elim
  | @cons _ u _ hau p1 =>
    cases p1 with
    | nil =>
      obtain ⟨q, hq⟩ := hG.exists_isPath a c
      cases q with
      | nil => exact (hac rfl).elim
      | @cons _ w _ haw q1 =>
        cases q1 with
        | nil => exact ⟨b, a, c, hab.symm, hac, hbc, hau.symm, haw⟩
        | @cons _ z _ hwz q2 => exact ⟨a, w, z, haw.ne, hwz.ne, isPath_ne_third hq, haw, hwz⟩
    | @cons _ w _ huw p2 => exact ⟨a, u, w, hau.ne, huw.ne, isPath_ne_third hp, hau, huw⟩

private lemma prime_contra_oriented {V A B : Type*} {G : SimpleGraph V} {GA : SimpleGraph A}
    {GB : SimpleGraph B} (ψ : G.twoTokenGraph ≃g GA □ GB) {x v y z : V}
    (hxv : x ≠ v) (hvy : v ≠ y) (hxy : x ≠ y) (hxz : x ≠ z)
    (hGxv : G.Adj x v) (hGvy : G.Adj v y) (hGyz : G.Adj y z)
    (hr_vx : isRed ψ (tokenPair hxy) (tokenPair hxv))
    (hr_vy : isRed ψ (tokenPair hxy) (tokenPair hvy))
    (hb_xz : isBlue ψ (tokenPair hxy) (tokenPair hxz)) : False := by
  have hzv : z ≠ v := fun h ↦ not_isRed_and_isBlue hr_vx (h ▸ hb_xz)
  obtain ⟨-, -, hRQ1, hBQ1, -, -⟩ := mixedSquare_spec ψ hr_vx hb_xz
  set Q₁ := ψ.symm ((ψ (tokenPair hxv)).1, (ψ (tokenPair hxz)).2)
  have hx_Q₁ : x ∈ Q₁.1 := by
    obtain ⟨r, hrP, hrR, hrQ, -⟩ := mixedSquare_common_vertex ψ hr_vx hb_xz
      ((mem_tokenPair_iff hxv).mpr (Or.inl rfl)) ((mem_tokenPair_iff hxz).mpr (Or.inl rfl))
    rw [mem_tokenPair_iff] at hrP hrR
    rcases hrP with rfl | rfl; exacts [hrQ, (hrR.elim hxy.symm hvy.symm).elim]
  classical
  obtain ⟨t, ht_er⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hx_Q₁, Q₁.2])
  have hxt : x ≠ t := (Finset.mem_erase.mp (ht_er ▸ Finset.mem_singleton_self t)).1.symm
  have hQ₁_eq : Q₁ = tokenPair hxt :=
    Subtype.ext (by rw [val_tokenPair hxt, ← Finset.insert_erase hx_Q₁, ht_er])
  rw [hQ₁_eq] at hRQ1 hBQ1
  have hGvt : G.Adj v t := (tokenGraph_two_adj_tokenPair_left G hxv hxt).mp (isBlue_adj hRQ1)
  have hGzt : G.Adj z t := (tokenGraph_two_adj_tokenPair_left G hxz hxt).mp (isRed_adj hBQ1)
  obtain ⟨-, -, -, hBQ2, -, hcnRB2⟩ := mixedSquare_spec ψ hr_vy hb_xz
  have hvz_cn : tokenPair hzv.symm ∈
      G.twoTokenGraph.commonNeighbors (tokenPair hvy) (tokenPair hxz) :=
    ⟨(tokenGraph_two_adj_tokenPair_left G hvy hzv.symm).mpr hGyz,
      (tokenGraph_two_adj_tokenPair_right G hxz hzv.symm).mpr hGxv⟩
  rw [hcnRB2, Set.mem_insert_iff, Set.mem_singleton_iff] at hvz_cn
  have hvz_ne_xy : tokenPair hzv.symm ≠ tokenPair hxy := fun heq ↦ by
    rw [tokenPair_eq_iff hzv.symm hxy] at heq
    rcases heq with ⟨rfl, _⟩ | ⟨h1, _⟩; exacts [hxv rfl, hvy h1]
  have hr_xz_vz : isRed ψ (tokenPair hxz) (tokenPair hzv.symm) :=
    (hvz_cn.resolve_left hvz_ne_xy).symm ▸ hBQ2
  have hvt_ne : v ≠ t := hGvt.ne
  have hxt_ne_vz : tokenPair hxt ≠ tokenPair hzv.symm := fun heq ↦ by
    rw [tokenPair_eq_iff hxt hzv.symm] at heq
    rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩; exacts [hxv rfl, hxz rfl]
  have h_xt_vt_adj : G.twoTokenGraph.Adj (tokenPair hxt) (tokenPair hvt_ne) := by
    rw [tokenPair_comm hxt, tokenPair_comm hvt_ne]
    exact (tokenGraph_two_adj_tokenPair_left G hxt.symm hvt_ne.symm).mpr hGxv
  have hr_xt_vt : isRed ψ (tokenPair hxt) (tokenPair hvt_ne) := by
    rcases isRed_or_isBlue_of_adj ψ h_xt_vt_adj with hr | hb
    · exact hr
    · exfalso
      rcases ψ.map_rel_iff.mpr ((tokenGraph_two_adj_tokenPair_left G hzv.symm hvt_ne).mpr hGzt)
        with ⟨_, h2⟩ | ⟨_, h1⟩
      · exact hb.2.ne (hBQ1.1.symm.trans (hr_xz_vz.1.trans h2))
      · exact hxt_ne_vz (ψ.injective
          (Prod.ext (hb.1.trans h1.symm) (hBQ1.1.symm.trans hr_xz_vz.1)))
  rcases twoPath_same_color ψ hxv hvt_ne hxt hGxv hGvt with ⟨hr1, _⟩ | ⟨_, hb2⟩
  · exact not_isRed_and_isBlue hr1 (isBlue_symm hRQ1)
  · exact not_isRed_and_isBlue hr_xt_vt hb2

private lemma prime_contra_of_red_twoPath {V A B : Type*} {G : SimpleGraph V} {GA : SimpleGraph A}
    {GB : SimpleGraph B} (hGB : GB.Connected) (hB : Nontrivial B)
    (ψ : G.twoTokenGraph ≃g GA □ GB) {x v y : V}
    (hxv : x ≠ v) (hvy : v ≠ y) (hxy : x ≠ y) (hGxv : G.Adj x v) (hGvy : G.Adj v y)
    (hr1 : isRed ψ (tokenPair hxy) (tokenPair hxv))
    (hr2 : isRed ψ (tokenPair hxy) (tokenPair hvy)) : False := by
  obtain ⟨b', hb'⟩ : ∃ b' : B, GB.Adj (ψ (tokenPair hxy)).2 b' := by
    obtain ⟨b₁, hb₁⟩ := exists_ne (ψ (tokenPair hxy)).2
    obtain ⟨p⟩ := hGB (ψ (tokenPair hxy)).2 b₁
    cases p with | nil => exact (hb₁.symm rfl).elim | cons hadj _ => exact ⟨_, hadj⟩
  let Bcfg := ψ.symm ((ψ (tokenPair hxy)).1, b')
  have hb_xy_B : isBlue ψ (tokenPair hxy) Bcfg :=
    ⟨by rw [ψ.apply_symm_apply], by rw [ψ.apply_symm_apply]; exact hb'⟩
  have hadj_xy_B : Bcfg ∈ G.twoTokenGraph.neighborSet (tokenPair hxy) := isBlue_adj hb_xy_B
  rw [neighborSet_twoTokenGraph_tokenPair G hxy] at hadj_xy_B
  rcases hadj_xy_B with ⟨z, ⟨hyz, _⟩, hxz, hBcfg⟩ | ⟨z, ⟨hxz, _⟩, hyz, hBcfg⟩
  · exact prime_contra_oriented ψ hxv hvy hxy hxz hGxv hGvy hyz hr1 hr2 (hBcfg ▸ hb_xy_B)
  · exact prime_contra_oriented ψ hvy.symm hxv.symm hxy.symm hyz hGvy.symm hGxv.symm hxz
      (by rwa [← tokenPair_comm hxy, ← tokenPair_comm hvy])
      (by rwa [← tokenPair_comm hxy, ← tokenPair_comm hxv])
      (by rwa [← tokenPair_comm hxy, ← hBcfg])

/-- For a connected finite simple graph `G` of order at least three, `G.twoTokenGraph` is
Cartesian-prime. -/
theorem twoTokenGraph_isCartesianPrime {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 3 ≤ Nat.card V) : G.twoTokenGraph.IsCartesianPrime := by
  have hXconn : G.twoTokenGraph.Connected := (G.twoTokenGraph_connected_iff hcard).mpr hG
  obtain ⟨x, v, y, hxv, hvy, hxy, hGxv, hGvy⟩ := exists_twoPath_of_connected hG hcard
  have hnt : Nontrivial {s : Finset V // s.card = 2} :=
    ⟨⟨tokenPair hxy, tokenPair hxv, fun h ↦ by
      rw [tokenPair_eq_iff hxy hxv] at h
      rcases h with ⟨_, h1⟩ | ⟨h1, _⟩; exacts [hvy h1.symm, hxv h1]⟩⟩
  refine isCartesianPrime_iff.mpr ⟨hnt, fun {A B} GA GB ⟨ψ⟩ ↦ ?_⟩
  by_contra hnot
  rw [not_or, not_subsingleton_iff_nontrivial, not_subsingleton_iff_nontrivial] at hnot
  rcases hnot with ⟨hA, hB⟩
  obtain ⟨hGA, hGB⟩ := connected_boxProd.mp (ψ.connected_iff.mp hXconn)
  rcases twoPath_same_color ψ hxv hvy hxy hGxv hGvy with ⟨hr1, hr2⟩ | ⟨hb1, hb2⟩
  · exact prime_contra_of_red_twoPath hGB hB ψ hxv hvy hxy hGxv hGvy hr1 hr2
  · exact prime_contra_of_red_twoPath hGA hA (ψ.trans (boxProdComm GA GB)) hxv hvy hxy hGxv hGvy
      ⟨hb1.1, hb1.2⟩ ⟨hb2.1, hb2.2⟩

end CartesianPrime

end Papers.arxiv_2610_14135
