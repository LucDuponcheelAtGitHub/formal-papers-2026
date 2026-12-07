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
public import Papers.arxiv_2610_25391.TreeOrUnicyclic
public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import PaperLib.Combinatorics.SimpleGraph.Recoloring

/-!
# Degeneracy Orderings, Greedy List-Coloring, and Recoloring Connectivity

Degeneracy orderings from induced degree bounds (bridging to `SimpleGraph.IsDegeneracyOrdering`),
single-site recoloring adjacency (`RecoloringAdj`, bridging to `SimpleGraph.recoloringGraph`),
3-colorability of locally tree-or-unicyclic graphs, greedy list-coloring existence, and
list-recoloring connectivity (`exists_and_isRecoloringConnected_of_degeneracy`) for
`arXiv:2610.25391v2`.

All declarations reside in `namespace Papers.arxiv_2610_25391`.

## Main declarations

- `Papers.arxiv_2610_25391.exists_degeneracy_ordering_of_forall_exists_degree_le`,
  `Papers.arxiv_2610_25391.exists_isDegeneracyOrdering_of_forall_exists_degree_le`.
- `Papers.arxiv_2610_25391.RecoloringAdj`, `Papers.arxiv_2610_25391.RecoloringAdj.symm`,
  `Papers.arxiv_2610_25391.recoloringAdj_iff_recoloringGraph_adj`,
  `Papers.arxiv_2610_25391.IsRecoloringConnected`.
- `Papers.arxiv_2610_25391.exists_properListColoring_of_degeneracy`,
  `Papers.arxiv_2610_25391.exists_properListColoring_of_degree_add_one`,
  `Papers.arxiv_2610_25391.IsTreeOrUnicyclic.colorable_three`,
  `Papers.arxiv_2610_25391.colorable_three_of_forall_connected_induce`,
  `Papers.arxiv_2610_25391.exists_and_isRecoloringConnected_of_degeneracy`.

## Source correspondence

`section/notation.tex` and
`section/rapid-mixing.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_25391

open SimpleGraph

/-! ### Degeneracy Orderings -/

section DegeneracyOrderings

variable {V : Type*}

private theorem card_subtype_ne [Fintype V] [DecidableEq V] (x : V) :
    Fintype.card {w : V // w ≠ x} + 1 = Fintype.card V := by
  have h : (Finset.univ.erase x).card + 1 = Fintype.card V := by
    rw [Finset.card_erase_add_one (Finset.mem_univ x), Finset.card_univ]
  rw [← h, add_left_inj]
  exact (Fintype.card_of_bijective (f := fun (w : {w : V // w ≠ x}) ↦
    (⟨w.1, Finset.mem_erase.mpr ⟨w.2, Finset.mem_univ w.1⟩⟩ : (Finset.univ.erase x : Set V)))
    ⟨fun _ _ hab ↦ Subtype.ext (by simpa using congrArg Subtype.val hab),
     fun y ↦ ⟨⟨y.1, (Finset.mem_erase.mp y.2).1⟩, rfl⟩⟩).trans (Fintype.card_coe _)

private noncomputable def consEquiv {n : ℕ} {W : Type*} [Fintype W] (v₀ : W)
    (hcard : Fintype.card W = n + 1) (e' : Fin n ≃ {w : W // w ≠ v₀}) : Fin (n + 1) ≃ W :=
  Equiv.ofBijective (Fin.cases v₀ (fun j ↦ (e' j).1))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨Fin.cases (Fin.cases (fun _ ↦ rfl) fun b' hab ↦ absurd hab.symm (e' b').2) fun a' ↦
        Fin.cases (fun hab ↦ absurd hab (e' a').2) fun _ hab ↦
          congrArg Fin.succ (e'.injective (Subtype.ext hab)),
       by simp [hcard]⟩)

private theorem exists_degeneracy_ordering_aux :
    ∀ (n : ℕ) {W : Type*} [Fintype W] [DecidableEq W]
      (G : SimpleGraph W) [DecidableRel G.Adj] (k : ℕ),
      Fintype.card W = n →
      (∀ S : Finset W, S.Nonempty →
        ∃ (v : W) (hv : v ∈ S), (G.induce (S : Set W)).degree ⟨v, hv⟩ ≤ k) →
      ∃ e : Fin n ≃ W,
        ∀ i : Fin n,
          (G.neighborFinset (e i) ∩
            (Finset.univ.filter (fun j : Fin n ↦ i ≤ j)).image e).card ≤ k
  | 0, W, _, _, _, _, _, hcard, _ => by
    have : IsEmpty W := Fintype.card_eq_zero_iff.mp hcard
    exact ⟨Equiv.equivOfIsEmpty (Fin 0) W, fun i ↦ Fin.elim0 i⟩
  | n + 1, W, _, _, G, _, k, hcard, hdeg => by
    obtain ⟨v₀, hv₀, hv₀deg⟩ := hdeg Finset.univ
      (Finset.card_pos.mp (by rw [Finset.card_univ, hcard]; exact Nat.succ_pos n))
    rw [degree_induce_eq_card_neighborFinset_inter G Finset.univ ⟨v₀, hv₀⟩,
      Finset.inter_univ] at hv₀deg
    let W' := {w : W // w ≠ v₀}
    let G' : SimpleGraph W' := G.induce {w : W | w ≠ v₀}
    have hcard' : Fintype.card W' = n := by
      have h : Fintype.card W' + 1 = Fintype.card W := card_subtype_ne v₀; omega
    obtain ⟨e', he'⟩ := exists_degeneracy_ordering_aux n G' k hcard' fun S' hS' ↦ by
      let emb : W' ↪ W := ⟨Subtype.val, Subtype.val_injective⟩
      obtain ⟨v, hvS, hvdeg⟩ := hdeg (S'.map emb) (hS'.map (f := emb))
      rw [degree_induce_eq_card_neighborFinset_inter G _ ⟨v, hvS⟩] at hvdeg
      obtain ⟨u, huS', rfl⟩ := Finset.mem_map.mp hvS
      refine ⟨u, huS', ?_⟩
      rw [degree_induce_eq_card_neighborFinset_inter G' S' ⟨u, huS'⟩]
      refine le_trans (Finset.card_le_card_of_injOn Subtype.val (fun w hw ↦ ?_)
        (fun _ _ _ _ h ↦ Subtype.ext h)) hvdeg
      rw [Finset.mem_coe, Finset.mem_inter, mem_neighborFinset] at hw ⊢
      exact ⟨hw.1, Finset.mem_map.mpr ⟨w, hw.2, rfl⟩⟩
    let e := consEquiv v₀ hcard e'
    refine ⟨e, fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i⟩
    · change (G.neighborFinset v₀ ∩ _).card ≤ k
      exact (Finset.card_le_card Finset.inter_subset_left).trans hv₀deg
    · refine le_trans ?_ (he' j)
      have hne : ∀ w ∈ G.neighborFinset (e j.succ) ∩
          (Finset.univ.filter (fun m : Fin (n + 1) ↦ j.succ ≤ m)).image e, w ≠ v₀ := by
        intro w hw
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hw).2
        obtain ⟨m', rfl⟩ := Fin.exists_succ_eq.mpr fun hm0 ↦
          absurd (hm0 ▸ (Finset.mem_filter.mp hm).2) (not_le_of_gt (Fin.succ_pos j))
        exact (e' m').2
      let g : W → W' := fun w ↦ if hw : w ≠ v₀ then ⟨w, hw⟩ else e' j
      refine Finset.card_le_card_of_injOn g (fun w hw ↦ ?_) (fun w₁ hw₁ w₂ hw₂ heq ↦ ?_)
      · rw [Finset.mem_coe, Finset.mem_inter, mem_neighborFinset, Finset.mem_image] at hw
        obtain ⟨hadj, m, hm, rfl⟩ := hw
        obtain ⟨m', rfl⟩ := Fin.exists_succ_eq.mpr fun hm0 ↦
          absurd (hm0 ▸ (Finset.mem_filter.mp hm).2) (not_le_of_gt (Fin.succ_pos j))
        have hg_eq : g (e m'.succ) = e' m' := dite_eq_left_of_eq_true (eq_true (e' m').2)
        rw [hg_eq, Finset.mem_coe, Finset.mem_inter, mem_neighborFinset, Finset.mem_image]
        exact ⟨hadj, m', Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Fin.succ_le_succ_iff.mp (Finset.mem_filter.mp hm).2⟩, rfl⟩
      · have hg₁ : (g w₁).1 = w₁ := by
          change (if hw : w₁ ≠ v₀ then (⟨w₁, hw⟩ : W') else e' j).1 = w₁
          rw [dite_eq_left_of_eq_true (eq_true (hne w₁ hw₁))]
        have hg₂ : (g w₂).1 = w₂ := by
          change (if hw : w₂ ≠ v₀ then (⟨w₂, hw⟩ : W') else e' j).1 = w₂
          rw [dite_eq_left_of_eq_true (eq_true (hne w₂ hw₂))]
        rw [← hg₁, ← hg₂, heq]

/-- If every nonempty induced subgraph `G[S]` has a vertex of induced degree at most `k`, then
`V` admits a `k`-degeneracy ordering `e : Fin |V| ≃ V` such that every `e i` has at most `k`
neighbors among `{e j | i ≤ j}`. -/
theorem exists_degeneracy_ordering_of_forall_exists_degree_le [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (hdeg : ∀ S : Finset V, S.Nonempty →
      ∃ (v : V) (hv : v ∈ S), (G.induce (S : Set V)).degree ⟨v, hv⟩ ≤ k) :
    ∃ e : Fin (Fintype.card V) ≃ V,
      ∀ i : Fin (Fintype.card V),
        (G.neighborFinset (e i) ∩
          (Finset.univ.filter (fun j ↦ i ≤ j)).image e).card ≤ k :=
  exists_degeneracy_ordering_aux (Fintype.card V) G k rfl hdeg

/-- Bridge to `SimpleGraph.IsDegeneracyOrdering`: reversing the elimination ordering `e` yields
`ord : Fin |V| ≃ V` with `G.IsDegeneracyOrdering k ord`. -/
theorem exists_isDegeneracyOrdering_of_forall_exists_degree_le [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (hdeg : ∀ S : Finset V, S.Nonempty →
      ∃ (v : V) (hv : v ∈ S), (G.induce (S : Set V)).degree ⟨v, hv⟩ ≤ k) :
    ∃ ord : Fin (Fintype.card V) ≃ V, G.IsDegeneracyOrdering k ord := by
  classical
  obtain ⟨e, he⟩ := exists_degeneracy_ordering_of_forall_exists_degree_le G k hdeg
  refine ⟨Fin.revPerm.trans e, ?_⟩
  rw [isDegeneracyOrdering_iff_card_earlierNeighborFinset_le]
  intro i
  refine le_trans ?_ (he i.rev)
  refine Finset.card_le_card_of_injOn (fun j ↦ e j.rev) (fun j hj ↦ ?_)
    (fun _ _ _ _ h ↦ Fin.rev_injective (e.injective h))
  rw [Finset.mem_coe, mem_earlierNeighborFinset] at hj
  rw [Finset.mem_coe, Finset.mem_inter, mem_neighborFinset, Finset.mem_image]
  exact ⟨hj.2.symm, j.rev, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (Fin.rev_lt_rev.mpr hj.1).le⟩, rfl⟩

end DegeneracyOrderings

/-! ### List-Recoloring Connectivity and Greedy List-Coloring -/

section RecoloringConnectivity

variable {V : Type*}

/-- Two colorings `σ, τ : V → Fin q` are single-site recoloring adjacent if they differ at
exactly one vertex. -/
def RecoloringAdj [Fintype V] {q : ℕ} (σ τ : V → Fin q) : Prop :=
  (Finset.univ.filter (fun v ↦ σ v ≠ τ v)).card = 1

theorem recoloringAdj_def [Fintype V] {q : ℕ} (σ τ : V → Fin q) :
    RecoloringAdj σ τ = ((Finset.univ.filter (fun v ↦ σ v ≠ τ v)).card = 1) := rfl

theorem recoloringAdj_iff_existsUnique [Fintype V] {q : ℕ} {σ τ : V → Fin q} :
    RecoloringAdj σ τ ↔ ∃! v : V, σ v ≠ τ v := by
  rw [RecoloringAdj, Finset.card_eq_one]
  constructor
  · rintro ⟨v, hv⟩
    have hmem : v ∈ Finset.univ.filter (fun u ↦ σ u ≠ τ u) := by rw [hv]; simp
    exact ⟨v, (Finset.mem_filter.mp hmem).2, fun w hw ↦
      Finset.mem_singleton.mp (hv ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩)⟩
  · rintro ⟨v, hv, huniq⟩
    refine ⟨v, ?_⟩
    ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hw ↦ huniq w hw, fun h ↦ h ▸ hv⟩

/-- Single-site recoloring adjacency is symmetric. -/
theorem RecoloringAdj.symm [Fintype V] {q : ℕ} {σ τ : V → Fin q} (h : RecoloringAdj σ τ) :
    RecoloringAdj τ σ :=
  let ⟨v, hv, huniq⟩ := recoloringAdj_iff_existsUnique.mp h
  recoloringAdj_iff_existsUnique.mpr ⟨v, hv.symm, fun w hw ↦ huniq w hw.symm⟩

/-- Updating a coloring `σ` at `v` to a distinct color `c ≠ σ v` yields a `RecoloringAdj` step. -/
theorem recoloringAdj_update_of_ne [Fintype V] [DecidableEq V] {q : ℕ}
    (σ : V → Fin q) (v : V) {c : Fin q} (hc : c ≠ σ v) :
    RecoloringAdj σ (Function.update σ v c) :=
  recoloringAdj_iff_existsUnique.mpr
    ⟨v, by simpa using hc.symm, fun w hw ↦ by_contra fun h ↦ hw (by simp [Function.update, h])⟩

/-- Bridge from `RecoloringAdj` on proper list-colorings to adjacency in
`SimpleGraph.recoloringGraph`. -/
theorem recoloringAdj_iff_recoloringGraph_adj [Fintype V] {G : SimpleGraph V} {q : ℕ}
    {L : V → Finset (Fin q)} {σ τ : V → Fin q}
    (hσ : IsProperListColoring G L σ) (hτ : IsProperListColoring G L τ) :
    RecoloringAdj σ τ ↔ (G.recoloringGraph (Fin q)).Adj hσ.toColoring hτ.toColoring := by
  rw [recoloringAdj_iff_existsUnique, SimpleGraph.recoloringGraph_adj_iff_existsUnique]
  rfl

/-- A list-coloring instance `(G, L)` is *recoloring-connected* if any two proper list-colorings
are joined by a finite sequence of proper list-colorings in which consecutive elements differ at
exactly one vertex. -/
def IsRecoloringConnected [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ}
    (L : V → Finset (Fin q)) : Prop :=
  ∀ σ ∈ properListColorings G L, ∀ τ ∈ properListColorings G L,
    ∃ l : List (V → Fin q),
      l.head? = some σ ∧ l.getLast? = some τ ∧
      (∀ c ∈ l, c ∈ properListColorings G L) ∧
      l.IsChain RecoloringAdj

theorem isRecoloringConnected_def [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ}
    (L : V → Finset (Fin q)) :
    IsRecoloringConnected G L =
      (∀ σ ∈ properListColorings G L, ∀ τ ∈ properListColorings G L,
        ∃ l : List (V → Fin q),
          l.head? = some σ ∧ l.getLast? = some τ ∧
          (∀ c ∈ l, c ∈ properListColorings G L) ∧
          l.IsChain RecoloringAdj) := rfl

private def RecoloringStep [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ}
    (L : V → Finset (Fin q)) (σ τ : V → Fin q) : Prop :=
  σ ∈ properListColorings G L ∧ τ ∈ properListColorings G L ∧ RecoloringAdj σ τ

private theorem reflTransGen_recoloringStep_iff_exists_list [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}
    {L : V → Finset (Fin q)} {σ τ : V → Fin q} (hσ : σ ∈ properListColorings G L) :
    Relation.ReflTransGen (RecoloringStep G L) σ τ ↔
      ∃ l : List (V → Fin q),
        l.head? = some σ ∧ l.getLast? = some τ ∧
        (∀ c ∈ l, c ∈ properListColorings G L) ∧ l.IsChain RecoloringAdj := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨[σ], rfl, rfl, by simpa using hσ, List.isChain_singleton _⟩
    | @tail b c _ hbc ih =>
      obtain ⟨l, hhead, hlast, hmem, hchain⟩ := ih
      have hne : l ≠ [] := fun hl ↦ by simp [hl] at hhead
      refine ⟨l ++ [c], by rw [List.head?_append_of_ne_nil _ hne, hhead], by simp,
        fun x hx ↦ (List.mem_append.mp hx).elim (hmem x)
          (fun hx' ↦ List.mem_singleton.mp hx' ▸ hbc.2.1),
        List.isChain_append.mpr ⟨hchain, List.isChain_singleton c, fun x hx y hy ↦ ?_⟩⟩
      rw [hlast, Option.mem_def, Option.some.injEq] at hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      exact hx ▸ hy ▸ hbc.2.2
  · rintro ⟨l, hhead, hlast, hmem, hchain⟩
    induction l generalizing σ with
    | nil => simp at hhead
    | cons a t ih =>
      simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
      cases t with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast; subst hlast
        exact Relation.ReflTransGen.refl
      | cons b t' =>
        rw [List.isChain_cons_cons] at hchain
        have hb : b ∈ properListColorings G L := hmem b (by simp)
        exact Relation.ReflTransGen.head ⟨hmem a (by simp), hb, hchain.1⟩
          (ih hb rfl (by simpa using hlast) (fun c hc ↦ hmem c (List.mem_cons_of_mem a hc))
            hchain.2)

private noncomputable def tailEquiv {n : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (e : Fin (n + 1) ≃ W) : Fin n ≃ {w : W // w ≠ e 0} :=
  Equiv.ofBijective
    (fun j : Fin n ↦ ⟨e j.succ, fun h ↦ Fin.succ_ne_zero j (e.injective h)⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ hab ↦ Fin.succ_injective _ (e.injective (congrArg Subtype.val hab)), by
        have h1 := card_subtype_ne (e 0)
        have h2 : Fintype.card W = n + 1 := by simpa using Fintype.card_congr e.symm
        rw [Fintype.card_fin]; omega⟩)

private theorem card_inter_tail_zero {n : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (e : Fin (n + 1) ≃ W) :
    (H.neighborFinset (e 0) ∩
      (Finset.univ.filter (fun j : Fin (n + 1) ↦ (0 : Fin (n + 1)) ≤ j)).image e).card =
      H.degree (e 0) := by
  have hfilter :
      Finset.univ.filter (fun j : Fin (n + 1) ↦ (0 : Fin (n + 1)) ≤ j) = Finset.univ := by
    ext j; simp
  have himg : (Finset.univ : Finset (Fin (n + 1))).image e = Finset.univ := by
    ext w; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact ⟨e.symm w, e.apply_symm_apply w⟩
  rw [hfilter, himg, Finset.inter_univ, degree]

private theorem card_inter_tailEquiv_le {n : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (e : Fin (n + 1) ≃ W) (j : Fin n) :
    ((H.induce {w : W | w ≠ e 0}).neighborFinset (tailEquiv e j) ∩
      (Finset.univ.filter (fun k : Fin n ↦ j ≤ k)).image (tailEquiv e)).card ≤
    (H.neighborFinset (e j.succ) ∩
      (Finset.univ.filter (fun k : Fin (n + 1) ↦ j.succ ≤ k)).image e).card := by
  refine Finset.card_le_card_of_injOn Subtype.val (fun w hw ↦ ?_)
    (fun _ _ _ _ heq ↦ Subtype.ext heq)
  rw [Finset.mem_coe, Finset.mem_inter, mem_neighborFinset, Finset.mem_image] at hw ⊢
  obtain ⟨hadj, k, hk, rfl⟩ := hw
  exact ⟨hadj, k.succ, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Fin.succ_le_succ_iff.mpr (Finset.mem_filter.mp hk).2⟩, rfl⟩

private theorem card_le_card_sdiff_add_card {α : Type*} [DecidableEq α] (A B : Finset α) :
    A.card ≤ (A \ B).card + B.card :=
  (Finset.card_le_card fun c hc ↦ if h : c ∈ B then Finset.mem_union_right _ h
    else Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hc, h⟩)).trans (Finset.card_union_le _ _)

private theorem update_mem_properListColorings [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {q : ℕ} {L : V → Finset (Fin q)}
    {γ : V → Fin q} (hγ : γ ∈ properListColorings H L) (x₀ : V) {c : Fin q}
    (hc_mem : c ∈ L x₀) (hc_avoid : ∀ w, H.Adj x₀ w → c ≠ γ w) :
    Function.update γ x₀ c ∈ properListColorings H L := by
  rw [mem_properListColorings] at hγ ⊢
  refine ⟨fun w ↦ ?_, fun a b hab ↦ ?_⟩
  · by_cases hw : w = x₀
    · rw [hw, Function.update_self]; exact hc_mem
    · rw [Function.update_of_ne hw]; exact hγ.1 w
  · by_cases ha : a = x₀
    · rw [ha] at hab ⊢
      rw [Function.update_self, Function.update_of_ne hab.ne']; exact hc_avoid b hab
    · by_cases hb : b = x₀
      · rw [hb] at hab ⊢
        rw [Function.update_of_ne ha, Function.update_self]; exact (hc_avoid a hab.symm).symm
      · rw [Function.update_of_ne ha, Function.update_of_ne hb]; exact hγ.2 a b hab

private theorem exists_properListColoring_of_degeneracy_aux :
    ∀ (n : ℕ) {W : Type*} [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) [DecidableRel H.Adj] {q : ℕ}
      (L : W → Finset (Fin q)) (e : Fin n ≃ W),
      (∀ i : Fin n,
        (L (e i)).card ≥
          (H.neighborFinset (e i) ∩
            (Finset.univ.filter (fun j : Fin n ↦ i ≤ j)).image e).card + 1) →
      (properListColorings H L).Nonempty
  | 0, W, _, _, _, _, _, _, e, _ => by
    have : IsEmpty W := e.symm.isEmpty
    exact ⟨fun v ↦ isEmptyElim v, mem_properListColorings.mpr
      ⟨fun v ↦ isEmptyElim v, fun u ↦ isEmptyElim u⟩⟩
  | n + 1, W, _, _, H, _, q, L, e, hL => by
    let x₀ : W := e 0
    have hx₀_list : (L x₀).card ≥ H.degree x₀ + 1 := by
      have h0 := hL 0; rwa [card_inter_tail_zero H e] at h0
    obtain ⟨σ', hσ'⟩ := exists_properListColoring_of_degeneracy_aux n
      (H.induce {w : W | w ≠ x₀}) (fun w ↦ L w.1) (tailEquiv e)
      fun j ↦ (Nat.add_le_add_right (card_inter_tailEquiv_le H e j) 1).trans (hL j.succ)
    rw [mem_properListColorings] at hσ'
    let used : Finset (Fin q) := (H.neighborFinset x₀).attach.image
      (fun w ↦ σ' ⟨w.1, ((H.mem_neighborFinset x₀ w.1).mp w.2).ne'⟩)
    have hused : used.card ≤ H.degree x₀ :=
      Finset.card_image_le.trans (by rw [Finset.card_attach, degree])
    have hrem : (L x₀ \ used).Nonempty := by
      rw [← Finset.card_pos]; have := card_le_card_sdiff_add_card (L x₀) used; omega
    obtain ⟨c₀, hc₀⟩ := hrem
    obtain ⟨hc₀_mem, hc₀_not⟩ := Finset.mem_sdiff.mp hc₀
    let σ : W → Fin q := fun w ↦ if hw : w = x₀ then c₀ else σ' ⟨w, hw⟩
    refine ⟨σ, mem_properListColorings.mpr ⟨fun w ↦ ?_, fun u v hadj ↦ ?_⟩⟩
    · by_cases hw : w = x₀
      · subst w; simpa [σ] using hc₀_mem
      · simpa [σ, hw] using hσ'.1 ⟨w, hw⟩
    · by_cases hu : u = x₀
      · subst u; simp only [σ, ↓reduceDIte, hadj.ne']
        exact fun heq ↦ hc₀_not (Finset.mem_image.mpr
          ⟨⟨v, (H.mem_neighborFinset x₀ v).mpr hadj⟩, Finset.mem_attach _ _, heq.symm⟩)
      · by_cases hv : v = x₀
        · subst v; simp only [σ, hu, ↓reduceDIte]
          exact fun heq ↦ hc₀_not (Finset.mem_image.mpr
            ⟨⟨u, (H.mem_neighborFinset x₀ u).mpr hadj.symm⟩, Finset.mem_attach _ _, heq⟩)
        · simp only [σ, hu, hv, ↓reduceDIte]; exact hσ'.2 ⟨u, hu⟩ ⟨v, hv⟩ hadj

/-- Greedy list-coloring existence along a degeneracy ordering: if `e : Fin |V| ≃ V` satisfies
`|L(e i)| ≥ |N_H(e i) ∩ {e j | i ≤ j}| + 1` for all `i`, then `H` admits a proper
list-coloring. -/
theorem exists_properListColoring_of_degeneracy [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {q : ℕ}
    (L : V → Finset (Fin q)) (e : Fin (Fintype.card V) ≃ V)
    (hL : ∀ i : Fin (Fintype.card V),
      (L (e i)).card ≥
        (H.neighborFinset (e i) ∩
          (Finset.univ.filter (fun j ↦ i ≤ j)).image e).card + 1) :
    (properListColorings H L).Nonempty :=
  exists_properListColoring_of_degeneracy_aux (Fintype.card V) H L e hL

/-- Greedy list-coloring existence: if `|L(v)| ≥ deg_H(v) + 1` for every vertex `v`, then `H`
admits a proper list-coloring. -/
theorem exists_properListColoring_of_degree_add_one [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {q : ℕ}
    (L : V → Finset (Fin q)) (hL : ∀ v : V, (L v).card ≥ H.degree v + 1) :
    (properListColorings H L).Nonempty := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  refine exists_properListColoring_of_degeneracy H L e fun i ↦ ?_
  have : (H.neighborFinset (e i) ∩ (Finset.univ.filter (fun j ↦ i ≤ j)).image e).card ≤
      H.degree (e i) := Finset.card_le_card Finset.inter_subset_left
  have := hL (e i); omega

/-- Every tree-or-unicyclic graph is 3-colorable. -/
theorem IsTreeOrUnicyclic.colorable_three [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsTreeOrUnicyclic G) :
    G.Colorable 3 := by
  classical
  obtain ⟨e, he⟩ := exists_degeneracy_ordering_of_forall_exists_degree_le G 2
    (fun _ hS ↦ hG.exists_vertex_degree_le_two hS)
  obtain ⟨σ, hσ⟩ := exists_properListColoring_of_degeneracy G
    (fun _ ↦ (Finset.univ : Finset (Fin 3))) e fun i ↦ by
      have := he i; rw [Finset.card_univ, Fintype.card_fin]; omega
  exact ⟨(mem_properListColorings.mp hσ).toColoring⟩

/-- Every finite graph whose connected induced subgraphs are all tree-or-unicyclic is
3-colorable. -/
theorem colorable_three_of_forall_connected_induce [Finite V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcomp : ∀ S : Finset V, (G.induce (S : Set V)).Connected →
      IsTreeOrUnicyclic (G.induce (S : Set V))) :
    G.Colorable 3 := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨e, he⟩ := exists_degeneracy_ordering_of_forall_exists_degree_le G 2
    (fun _ hS ↦ exists_vertex_degree_le_two_of_forall_connected_induce hcomp hS)
  obtain ⟨σ, hσ⟩ := exists_properListColoring_of_degeneracy G
    (fun _ ↦ (Finset.univ : Finset (Fin 3))) e fun i ↦ by
      have := he i; rw [Finset.card_univ, Fintype.card_fin]; omega
  exact ⟨(mem_properListColorings.mp hσ).toColoring⟩

private theorem lift_recoloringStep [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {q : ℕ}
    {L : V → Finset (Fin q)} (x₀ : V) (hx₀ : (L x₀).card ≥ H.degree x₀ + 2)
    {γ' β' : {w : V // w ≠ x₀} → Fin q}
    (hstep' : RecoloringStep (H.induce {w : V | w ≠ x₀}) (fun w ↦ L w.1) γ' β')
    {γ : V → Fin q} (hγ : γ ∈ properListColorings H L)
    (hγ_ext : ∀ w : {w : V // w ≠ x₀}, γ w.1 = γ' w) :
    ∃ β ∈ properListColorings H L,
      (∀ w : {w : V // w ≠ x₀}, β w.1 = β' w) ∧
      Relation.ReflTransGen (RecoloringStep H L) γ β := by
  obtain ⟨_, hβ', hadj'⟩ := hstep'
  obtain ⟨u, hu_ne, hu_uniq⟩ := recoloringAdj_iff_existsUnique.mp hadj'
  rw [mem_properListColorings] at hβ'
  have hupd_ok : ∀ (α : V → Fin q), α ∈ properListColorings H L →
      (∀ w : {w : V // w ≠ x₀}, α w.1 = γ' w) → (H.Adj x₀ u.1 → α x₀ ≠ β' u) →
      Function.update α u.1 (β' u) ∈ properListColorings H L ∧
        (∀ w : {w : V // w ≠ x₀}, Function.update α u.1 (β' u) w.1 = β' w) ∧
        RecoloringStep H L α (Function.update α u.1 (β' u)) := by
    intro α hα hα_ext hno_clash
    have hext : ∀ w : {w : V // w ≠ x₀}, Function.update α u.1 (β' u) w.1 = β' w := fun w ↦
      if hwu : w = u then by subst w; simp
      else by rw [Function.update_of_ne (fun h ↦ hwu (Subtype.ext h)), hα_ext w,
        by_contra fun h ↦ hwu (hu_uniq w h)]
    have hmem : Function.update α u.1 (β' u) ∈ properListColorings H L :=
      update_mem_properListColorings hα u.1 (hβ'.1 u) fun w hadj ↦
        if hw : w = x₀ then by rw [hw] at hadj ⊢; exact (hno_clash hadj.symm).symm
        else by
          rw [hα_ext ⟨w, hw⟩,
            by_contra fun h ↦ hadj.ne (congrArg Subtype.val (hu_uniq ⟨w, hw⟩ h)).symm]
          exact hβ'.2 u ⟨w, hw⟩ hadj
    exact ⟨hmem, hext, hα, hmem,
      recoloringAdj_update_of_ne α u.1 (by rw [hα_ext u]; exact hu_ne.symm)⟩
  by_cases hclash : H.Adj x₀ u.1 ∧ γ x₀ = β' u
  · let forb : Finset (Fin q) := insert (β' u) ((H.neighborFinset x₀).image γ)
    have hforb : forb.card ≤ H.degree x₀ + 1 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
    have hrem : (L x₀ \ forb).Nonempty := by
      rw [← Finset.card_pos]; have := card_le_card_sdiff_add_card (L x₀) forb; omega
    obtain ⟨c_alt, hc_alt⟩ := hrem
    obtain ⟨hc_mem, hc_not⟩ := Finset.mem_sdiff.mp hc_alt
    have hc_ne_βu : c_alt ≠ β' u := fun h ↦ hc_not (Finset.mem_insert.mpr (Or.inl h))
    let γ₁ : V → Fin q := Function.update γ x₀ c_alt
    have hγ₁_mem : γ₁ ∈ properListColorings H L :=
      update_mem_properListColorings hγ x₀ hc_mem fun w hadj heq ↦
        hc_not (Finset.mem_insert.mpr (Or.inr
          (Finset.mem_image.mpr ⟨w, (H.mem_neighborFinset x₀ w).mpr hadj, heq.symm⟩)))
    obtain ⟨hβ_mem, hβ_ext, hstep2⟩ := hupd_ok γ₁ hγ₁_mem
      (fun w ↦ by rw [show γ₁ w.1 = γ w.1 from Function.update_of_ne w.2 _ _, hγ_ext w])
      (fun _ ↦ by simpa [γ₁] using hc_ne_βu)
    exact ⟨Function.update γ₁ u.1 (β' u), hβ_mem, hβ_ext,
      (Relation.ReflTransGen.single ⟨hγ, hγ₁_mem,
        recoloringAdj_update_of_ne γ x₀ (hclash.2 ▸ hc_ne_βu)⟩).tail hstep2⟩
  · obtain ⟨hβ_mem, hβ_ext, hstep⟩ := hupd_ok γ hγ hγ_ext (fun hadj heq ↦ hclash ⟨hadj, heq⟩)
    exact ⟨Function.update γ u.1 (β' u), hβ_mem, hβ_ext, Relation.ReflTransGen.single hstep⟩

private theorem isRecoloringConnected_of_degeneracy_aux :
    ∀ (n : ℕ) {W : Type*} [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) [DecidableRel H.Adj] {q : ℕ}
      (L : W → Finset (Fin q)) (e : Fin n ≃ W),
      (∀ i : Fin n,
        (L (e i)).card ≥
          (H.neighborFinset (e i) ∩
            (Finset.univ.filter (fun j : Fin n ↦ i ≤ j)).image e).card + 2) →
      IsRecoloringConnected H L
  | 0, W, _, _, _, _, _, _, e, _ => by
    have : IsEmpty W := e.symm.isEmpty
    intro σ hσ τ _; rw [Subsingleton.elim τ σ]
    exact ⟨[σ], rfl, rfl, by simpa using hσ, List.isChain_singleton σ⟩
  | n + 1, W, _, _, H, _, q, L, e, hL => by
    let x₀ : W := e 0
    have hx₀_list : (L x₀).card ≥ H.degree x₀ + 2 := by
      have h0 := hL 0; rwa [card_inter_tail_zero H e] at h0
    let H' := H.induce {w : W | w ≠ x₀}
    let L' : {w : W // w ≠ x₀} → Finset (Fin q) := fun w ↦ L w.1
    have ih := isRecoloringConnected_of_degeneracy_aux n H' L' (tailEquiv e)
      fun j ↦ (Nat.add_le_add_right (card_inter_tailEquiv_le H e j) 2).trans (hL j.succ)
    intro σ hσ τ hτ
    rw [← reflTransGen_recoloringStep_iff_exists_list hσ]
    have hres : ∀ {ρ : W → Fin q}, ρ ∈ properListColorings H L →
        (fun w : {w : W // w ≠ x₀} ↦ ρ w.1) ∈ properListColorings H' L' := fun hρ ↦
      let h := mem_properListColorings.mp hρ
      mem_properListColorings.mpr ⟨fun w ↦ h.1 w.1, fun a b hab ↦ h.2 a.1 b.1 hab⟩
    have hpath' := (reflTransGen_recoloringStep_iff_exists_list (hres hσ)).mpr
      (ih _ (hres hσ) _ (hres hτ))
    have hlift : ∀ {α' β' : {w : W // w ≠ x₀} → Fin q},
        Relation.ReflTransGen (RecoloringStep H' L') α' β' →
        ∀ α ∈ properListColorings H L, (∀ w, α w.1 = α' w) →
        ∃ β ∈ properListColorings H L, (∀ w, β w.1 = β' w) ∧
          Relation.ReflTransGen (RecoloringStep H L) α β := fun hreach ↦ by
      induction hreach with
      | refl => exact fun α hα hα_ext ↦ ⟨α, hα, hα_ext, Relation.ReflTransGen.refl⟩
      | @tail _ _ _ hstep' ih_lift =>
        intro α hα hα_ext
        obtain ⟨γ, hγ, hγ_ext, hαγ⟩ := ih_lift α hα hα_ext
        obtain ⟨δ, hδ, hδ_ext, hγδ⟩ := lift_recoloringStep x₀ hx₀_list hstep' hγ hγ_ext
        exact ⟨δ, hδ, hδ_ext, hαγ.trans hγδ⟩
    obtain ⟨β, hβ, hβ_ext, hσβ⟩ := hlift hpath' σ hσ (fun _ ↦ rfl)
    by_cases hlast : β x₀ = τ x₀
    · exact (funext fun w ↦ if hw : w = x₀ then hw ▸ hlast else hβ_ext ⟨w, hw⟩ : β = τ) ▸ hσβ
    · have hτ_upd : τ = Function.update β x₀ (τ x₀) := funext fun w ↦ by
        by_cases hw : w = x₀
        · rw [hw, Function.update_self]
        · rw [Function.update_of_ne hw]; exact (hβ_ext ⟨w, hw⟩).symm
      exact hσβ.tail ⟨hβ, hτ, hτ_upd ▸ recoloringAdj_update_of_ne β x₀ (Ne.symm hlast)⟩

/-- Connectivity of list-colorings under degeneracy slack: if `V` admits an ordering `e : Fin
|V| ≃ V` such
that `|L(e i)| ≥ |N_H(e i) ∩ {e j | i ≤ j}| + 2` for every `i`, then proper list-colorings exist
and any two proper list-colorings are joined by a sequence of single-site recolorings. -/
theorem exists_and_isRecoloringConnected_of_degeneracy [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {q : ℕ}
    (L : V → Finset (Fin q)) (e : Fin (Fintype.card V) ≃ V)
    (hL : ∀ i : Fin (Fintype.card V),
      (L (e i)).card ≥
        (H.neighborFinset (e i) ∩
          (Finset.univ.filter (fun j ↦ i ≤ j)).image e).card + 2) :
    (properListColorings H L).Nonempty ∧ IsRecoloringConnected H L :=
  ⟨exists_properListColoring_of_degeneracy H L e (fun i ↦ by have := hL i; omega),
    isRecoloringConnected_of_degeneracy_aux (Fintype.card V) H L e hL⟩

end RecoloringConnectivity

end Papers.arxiv_2610_25391
