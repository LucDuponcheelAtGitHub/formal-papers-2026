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

public import Papers.arxiv_2610_14135.Prerequisites.Combinatorics.SimpleGraph.TokenGraph.Basic

/-!
# Edge-State Preservation for Two-Token Graph Isomorphisms

Formalization under standard Lean axioms of Section 3 ("Recognition of base edges") of
Yuanming Luo and Hao Hu, *Reconstruction and Symmetry of Two-Token Graphs* (`arXiv:2610.14135v1`,
`Reconstruction_and_Symmetry_of_Two_Token_Graphs.tex`).

Building on the four-cycle codegree-two dichotomy
`SimpleGraph.twoTokenGraph_fourCycle_dichotomy` from
`PaperLib.Combinatorics.SimpleGraph.TokenGraph.Basic`, we prove that
for finite connected simple graphs `H` and `G` of order at least `5`, every isomorphism
`p : H.twoTokenGraph ≃g G.twoTokenGraph` maps the marked edge set `H.tokenEdgeSet` onto
`G.tokenEdgeSet`. We also formalize both sharpness counterexamples from Section 3: complementation
on `(pathGraph 4).twoTokenGraph` at order `4`, and triangle exchange on the disconnected order-`5`
graph `(⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin 2))`.

## Main declarations

- **Edge-state preservation**:
  - `Papers.arxiv_2610_14135.image_tokenEdgeSet_eq_of_card_eq`: exact source-hypothesis statement
    that `p '' H.tokenEdgeSet = G.tokenEdgeSet` for finite connected graphs `H, G` of equal vertex
    cardinality at least `5`.
  - `Papers.arxiv_2610_14135.image_tokenEdgeSet_eq`: derives `Nat.card U = Nat.card V` and
    `G.Connected` directly from `p : H.twoTokenGraph ≃g G.twoTokenGraph`.
  - `Papers.arxiv_2610_14135.mem_tokenEdgeSet_iff`: elementwise characterization
    `p P ∈ G.tokenEdgeSet ↔ P ∈ H.tokenEdgeSet`.
- **Hypothesis sharpness**:
  - `Papers.arxiv_2610_14135.tokenGraphComplIsoNatCard_pathGraph_four_image_tokenEdgeSet_ne` and
    `Papers.arxiv_2610_14135.exists_aut_twoTokenGraph_pathGraph_four_not_preserving_edges`:
    complementation on `pathGraph 4` sends the middle edge `{1, 2}` to the leaf nonedge `{0, 3}`.
  - `Papers.arxiv_2610_14135.exists_aut_twoTokenGraph_k3_sum_bot_two_not_preserving_edges`:
    swapping the internal `K₃` triangle with a mixed triangle on `K₃ ⊕g 2K₁` fails to preserve
    `tokenEdgeSet`.

## Source correspondence

`Reconstruction_and_Symmetry_of_Two_Token_Graphs.tex`, Section 3:
- `\label{lem:token-square-types}`: `SimpleGraph.twoTokenGraph_fourCycle_dichotomy` (imported from
  `PaperLib.Combinatorics.SimpleGraph.TokenGraph.Basic`).
- `\label{thm:edge-state-preservation}`: `image_tokenEdgeSet_eq_of_card_eq`,
  `image_tokenEdgeSet_eq`, `mem_tokenEdgeSet_iff`.
- Sharpness remarks following `\label{thm:edge-state-preservation}` (lines 399–405):
  `tokenGraphComplIsoNatCard_pathGraph_four_image_tokenEdgeSet_ne`,
  `exists_aut_twoTokenGraph_pathGraph_four_not_preserving_edges`,
  `exists_aut_twoTokenGraph_k3_sum_bot_two_not_preserving_edges`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_14135

open SimpleGraph Finset Function

/-! ### 1. Shell Subgraphs and General Edge-Counting Identities -/

section ShellCounting

variable {W : Type*}

private abbrev complPairSet (u v : W) : Set W := ({u, v} : Set W)ᶜ
private lemma ne_fst_of_complPairSet {u v : W} (t : complPairSet u v) : u ≠ t.1 :=
  fun h ↦ t.2 (by simp [h])
private lemma ne_snd_of_complPairSet {u v : W} (t : complPairSet u v) : v ≠ t.1 :=
  fun h ↦ t.2 (by simp [h])
private def crossShell (u v : W) : Set {s : Finset W // s.card = 2} :=
  {P | ∃ t : complPairSet u v,
    P = tokenPair (ne_fst_of_complPairSet t) ∨ P = tokenPair (ne_snd_of_complPairSet t)}
private def crossShellFun {u v : W} : Bool × complPairSet u v → crossShell u v
  | (false, t) => ⟨tokenPair (ne_fst_of_complPairSet t), t, Or.inl rfl⟩
  | (true, t) => ⟨tokenPair (ne_snd_of_complPairSet t), t, Or.inr rfl⟩

private lemma crossShellFun_bijective {u v : W} (huv : u ≠ v) :
    Function.Bijective (crossShellFun (u := u) (v := v)) := by
  refine ⟨fun ⟨b₁, t₁⟩ ⟨b₂, t₂⟩ heq ↦ ?_, fun ⟨P, t, hP⟩ ↦ ?_⟩
  · have hval := congrArg Subtype.val heq
    cases b₁ <;> cases b₂ <;> simp only [crossShellFun, tokenPair_eq_iff] at hval
    · exact hval.elim (fun ⟨_, h⟩ ↦ Prod.ext rfl (Subtype.ext h))
        (fun ⟨h, _⟩ ↦ (ne_fst_of_complPairSet t₂ h).elim)
    · exact hval.elim (fun ⟨h, _⟩ ↦ (huv h).elim)
        (fun ⟨h, _⟩ ↦ (ne_fst_of_complPairSet t₂ h).elim)
    · exact hval.elim (fun ⟨h, _⟩ ↦ (huv h.symm).elim)
        (fun ⟨h, _⟩ ↦ (ne_snd_of_complPairSet t₂ h).elim)
    · exact hval.elim (fun ⟨_, h⟩ ↦ Prod.ext rfl (Subtype.ext h))
        (fun ⟨h, _⟩ ↦ (ne_snd_of_complPairSet t₂ h).elim)
  · rcases hP with rfl | rfl <;> [exact ⟨(false, t), rfl⟩; exact ⟨(true, t), rfl⟩]

private noncomputable def crossShellEquiv {u v : W} (huv : u ≠ v) :
    Bool × complPairSet u v ≃ crossShell u v :=
  Equiv.ofBijective crossShellFun (crossShellFun_bijective huv)

private lemma natCard_complPairSet [Finite W] {u v : W} (huv : u ≠ v) :
    Nat.card (complPairSet u v) = Nat.card W - 2 := by
  classical
  have : Fintype W := Fintype.ofFinite W
  let e : complPairSet u v ≃ (({u, v} : Finset W)ᶜ : Finset W) :=
    ⟨fun ⟨x, hx⟩ ↦ ⟨x, by simpa using hx⟩, fun ⟨x, hx⟩ ↦ ⟨x, by simpa using hx⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_compl,
    Finset.card_pair huv, Nat.card_eq_fintype_card]

private lemma ncard_crossShell [Finite W] {u v : W} (huv : u ≠ v) :
    (crossShell u v).ncard = 2 * (Nat.card W - 2) := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (crossShellEquiv huv).symm, Nat.card_prod,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, natCard_complPairSet huv]

private def crossShellModel (K : SimpleGraph W) (u v : W) :
    SimpleGraph (Bool × complPairSet u v) where
  Adj x y := (x.1 = y.1 ∧ (K.induce (complPairSet u v)).Adj x.2 y.2) ∨
    (x.1 ≠ y.1 ∧ x.2 = y.2 ∧ K.Adj u v)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨hb, ht⟩ ↦ Or.inl ⟨hb.symm, ht.symm⟩)
    (fun ⟨hb, ht, huv⟩ ↦ Or.inr ⟨hb.symm, ht.symm, huv⟩)⟩
  loopless := ⟨fun ⟨_, t⟩ h ↦ h.elim (fun ⟨_, ht⟩ ↦ (K.induce _).loopless.irrefl t ht)
    (fun ⟨hb, _⟩ ↦ hb rfl)⟩

private noncomputable def crossShellModelIso (K : SimpleGraph W) {u v : W} (huv : u ≠ v) :
    crossShellModel K u v ≃g K.twoTokenGraph.induce (crossShell u v) where
  toEquiv := crossShellEquiv huv
  map_rel_iff' {x y} := by
    rcases x with ⟨b₁, t₁⟩; rcases y with ⟨b₂, t₂⟩
    change K.twoTokenGraph.Adj (crossShellFun (b₁, t₁)).1 (crossShellFun (b₂, t₂)).1 ↔
      (b₁ = b₂ ∧ K.Adj t₁.1 t₂.1) ∨ (b₁ ≠ b₂ ∧ t₁ = t₂ ∧ K.Adj u v)
    cases b₁ <;> cases b₂
    · simp [crossShellFun, tokenGraph_two_adj_tokenPair_left]
    · dsimp only [crossShellFun]
      by_cases ht : t₁ = t₂
      · subst ht; simp [tokenGraph_two_adj_tokenPair_right]
      · simp [ht, not_adj_tokenPair_of_ne K (ne_fst_of_complPairSet t₁)
          (ne_snd_of_complPairSet t₂) huv (ne_fst_of_complPairSet t₂)
          (ne_snd_of_complPairSet t₁).symm fun h ↦ ht (Subtype.ext h)]
    · dsimp only [crossShellFun]
      by_cases ht : t₁ = t₂
      · subst ht; simp [tokenGraph_two_adj_tokenPair_right, K.adj_comm]
      · simp [ht, not_adj_tokenPair_of_ne K (ne_snd_of_complPairSet t₁)
          (ne_fst_of_complPairSet t₂) huv.symm (ne_snd_of_complPairSet t₂)
          (ne_fst_of_complPairSet t₁).symm fun h ↦ ht (Subtype.ext h)]
    · simp [crossShellFun, tokenGraph_two_adj_tokenPair_left]

private lemma ncard_horiz_edges_crossShellModel (K : SimpleGraph W) (u v : W) (b : Bool) :
    ({e : (crossShellModel K u v).edgeSet | e.1.map Prod.fst = s(b, b)}).ncard =
      Nat.card (K.induce (complPairSet u v)).edgeSet := by
  rw [← Nat.card_univ]; symm
  refine Set.ncard_congr
    (fun e _ ↦ ⟨e.1.map (Prod.mk b), by
      obtain ⟨eval, he⟩ := e; induction eval using Sym2.ind with | _ _ _ =>
      exact (crossShellModel K u v).mem_edgeSet.mpr (Or.inl ⟨rfl, he⟩)⟩)
    (fun e _ ↦ by obtain ⟨eval, _⟩ := e; induction eval using Sym2.ind with | _ _ _ => simp)
    (fun _ _ _ _ heq ↦ Subtype.ext <|
      Sym2.map.injective (Prod.mk_right_injective b) (congrArg Subtype.val heq))
    (fun ⟨eval, he_adj⟩ he ↦ by
      induction eval using Sym2.ind with | _ x₁ x₂ =>
      rcases x₁ with ⟨b₁, t₁⟩; rcases x₂ with ⟨b₂, t₂⟩
      change s(b₁, b₂) = s(b, b) at he; rw [Sym2.eq_iff] at he
      obtain ⟨rfl, rfl⟩ : b₁ = b ∧ b₂ = b := by rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> trivial
      have hadj := ((crossShellModel K u v).mem_edgeSet.mp he_adj).elim And.right
        fun h ↦ (h.1 rfl).elim
      exact ⟨⟨s(t₁, t₂), hadj⟩, Set.mem_univ _, rfl⟩)

private lemma ncard_vert_edges_crossShellModel [Finite W] (K : SimpleGraph W) {u v : W}
    (huv : u ≠ v) [Decidable (K.Adj u v)] :
    ({e : (crossShellModel K u v).edgeSet | e.1.map Prod.fst = s(false, true)}).ncard =
      if K.Adj u v then Nat.card W - 2 else 0 := by
  by_cases hadj : K.Adj u v
  · rw [ite_eq_left hadj, ← natCard_complPairSet huv, ← Nat.card_univ]; symm
    refine Set.ncard_congr
      (fun t _ ↦ ⟨s((false, t), (true, t)),
        (crossShellModel K u v).mem_edgeSet.mpr (Or.inr ⟨Bool.false_ne_true, rfl, hadj⟩)⟩)
      (fun _ _ ↦ by simp)
      (fun _ _ _ _ heq ↦ (Sym2.eq_iff.mp (congrArg Subtype.val heq)).elim
        (fun ⟨h1, _⟩ ↦ (Prod.mk.inj h1).2) (fun ⟨h1, _⟩ ↦ Bool.noConfusion (Prod.mk.inj h1).1))
      (fun ⟨eval, he_adj⟩ he ↦ by
        induction eval using Sym2.ind with | _ x₁ x₂ =>
        rcases x₁ with ⟨b₁, t₁⟩; rcases x₂ with ⟨b₂, t₂⟩
        change s(b₁, b₂) = s(false, true) at he
        have hbne : b₁ ≠ b₂ := by rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
        obtain rfl : t₁ = t₂ := ((crossShellModel K u v).mem_edgeSet.mp he_adj).elim
          (fun h ↦ (hbne h.1).elim) fun h ↦ h.2.1
        refine ⟨t₁, Set.mem_univ _, Subtype.ext ?_⟩
        cases b₁ <;> cases b₂ <;> first | exact (hbne rfl).elim | rfl | exact Sym2.eq_swap)
  · rw [ite_eq_right hadj]
    have hemp : {e : (crossShellModel K u v).edgeSet | e.1.map Prod.fst = s(false, true)} = ∅ := by
      ext ⟨eval, he_adj⟩; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      induction eval using Sym2.ind with | _ x₁ x₂ =>
      rcases x₁ with ⟨b₁, _⟩; rcases x₂ with ⟨b₂, _⟩
      intro he; change s(b₁, b₂) = s(false, true) at he
      rcases (crossShellModel K u v).mem_edgeSet.mp he_adj with ⟨rfl, _⟩ | ⟨_, _, huv'⟩
      · rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          exact Bool.noConfusion (h1.symm.trans h2)
      · exact hadj huv'
    rw [hemp, Set.ncard_empty]

private lemma natCard_edgeSet_induce_crossShell [Finite W] (K : SimpleGraph W) {u v : W}
    (huv : u ≠ v) [Decidable (K.Adj u v)] :
    Nat.card (K.twoTokenGraph.induce (crossShell u v)).edgeSet =
      (if K.Adj u v then Nat.card W - 2 else 0) +
        2 * Nat.card (K.induce (complPairSet u v)).edgeSet := by
  have : Finite (Bool × complPairSet u v) := inferInstance
  rw [← Nat.card_congr (crossShellModelIso K huv).mapEdgeSet, ← Set.ncard_univ]
  let S (p : Sym2 Bool) : Set (crossShellModel K u v).edgeSet := {e | e.1.map Prod.fst = p}
  have huniv : (Set.univ : Set (crossShellModel K u v).edgeSet) =
      S s(false, true) ∪ (S s(false, false) ∪ S s(true, true)) := by
    ext ⟨eval, _⟩; simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq, true_iff, S]
    induction eval using Sym2.ind with | _ x₁ x₂ =>
    rcases x₁ with ⟨b₁, _⟩; rcases x₂ with ⟨b₂, _⟩
    cases b₁ <;> cases b₂ <;> simp [Sym2.eq_swap]
  have hd_01 : Disjoint (S s(false, false)) (S s(true, true)) :=
    Set.disjoint_left.mpr fun _ h0 h1 ↦ absurd (h0.symm.trans h1) (by decide)
  have hd_v : Disjoint (S s(false, true)) (S s(false, false) ∪ S s(true, true)) :=
    Set.disjoint_left.mpr fun _ hv h01 ↦ h01.elim
      (fun h0 ↦ absurd (hv.symm.trans h0) (by decide))
      (fun h1 ↦ absurd (hv.symm.trans h1) (by decide))
  rw [huniv, Set.ncard_union_eq hd_v (Set.toFinite _) (Set.toFinite _),
    Set.ncard_union_eq hd_01 (Set.toFinite _) (Set.toFinite _),
    ncard_vert_edges_crossShellModel K huv, ncard_horiz_edges_crossShellModel K u v false,
    ncard_horiz_edges_crossShellModel K u v true, two_mul]

private lemma ncard_edgeSet_disjoint_pair (K : SimpleGraph W) (u v : W) :
    ({e : K.edgeSet | u ∉ e.1 ∧ v ∉ e.1}).ncard =
      Nat.card (K.induce (complPairSet u v)).edgeSet := by
  rw [← Nat.card_univ]; symm
  refine Set.ncard_congr
    (fun e _ ↦ ⟨e.1.map Subtype.val, by
      obtain ⟨eval, he⟩ := e; induction eval using Sym2.ind with | _ _ _ => exact he⟩)
    (fun ⟨eval, _⟩ _ ↦ by
      induction eval using Sym2.ind with | _ x y =>
      exact ⟨by simp [ne_fst_of_complPairSet x, ne_fst_of_complPairSet y],
        by simp [ne_snd_of_complPairSet x, ne_snd_of_complPairSet y]⟩)
    (fun _ _ _ _ heq ↦ Subtype.ext <|
      Sym2.map.injective Subtype.coe_injective (congrArg Subtype.val heq))
    (fun ⟨eval, he⟩ ⟨hu, hv⟩ ↦ by
      induction eval using Sym2.ind with | _ x y =>
      simp only [Sym2.mem_iff, not_or] at hu hv
      exact ⟨⟨s(⟨x, by simp [Ne.symm hu.1, Ne.symm hv.1]⟩,
        ⟨y, by simp [Ne.symm hu.2, Ne.symm hv.2]⟩), he⟩, Set.mem_univ _, rfl⟩)

private lemma ncard_edgeSet_incident_one (K : SimpleGraph W) {u v : W} (huv : u ≠ v) :
    ({e : K.edgeSet | u ∈ e.1 ∧ v ∉ e.1}).ncard = (K.neighborSet u \ {v}).ncard := by
  symm
  refine Set.ncard_congr (fun w hw ↦ ⟨s(u, w), by simpa using hw.1⟩)
    (fun w hw ↦ ⟨Sym2.mem_mk_left u w, by
      simp only [Sym2.mem_iff, not_or]
      exact ⟨huv.symm, fun hvw ↦ hw.2 (Set.mem_singleton_iff.mpr hvw.symm)⟩⟩)
    (fun _ _ _ _ heq ↦ by rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with
      ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)
    (fun ⟨eval, he⟩ ⟨hu, hv⟩ ↦ by
      induction eval using Sym2.ind with | _ x y =>
      rcases Sym2.mem_iff.mp hu with rfl | rfl
      · exact ⟨y, ⟨he, fun hy ↦ hv (Sym2.mem_iff.mpr (Or.inr (Set.mem_singleton_iff.mp hy).symm))⟩,
          rfl⟩
      · exact ⟨x, ⟨he.symm, fun hx ↦ hv (Sym2.mem_iff.mpr
          (Or.inl (Set.mem_singleton_iff.mp hx).symm))⟩, Subtype.ext Sym2.eq_swap⟩)

private lemma natCard_edgeSet_eq_induce_add_neighborSet [Finite W] (K : SimpleGraph W) {u v : W}
    (huv : u ≠ v) [Decidable (K.Adj u v)] :
    Nat.card K.edgeSet = Nat.card (K.induce (complPairSet u v)).edgeSet +
      (K.twoTokenGraph.neighborSet (tokenPair huv)).ncard + (if K.Adj u v then 1 else 0) := by
  have : Fintype W := Fintype.ofFinite W
  let E₀ : Set K.edgeSet := {e | u ∉ e.1 ∧ v ∉ e.1}
  let E₁u : Set K.edgeSet := {e | u ∈ e.1 ∧ v ∉ e.1}
  let E₁v : Set K.edgeSet := {e | v ∈ e.1 ∧ u ∉ e.1}
  let E₂ : Set K.edgeSet := {e | u ∈ e.1 ∧ v ∈ e.1}
  have huniv : (Set.univ : Set K.edgeSet) = E₀ ∪ (E₁u ∪ E₁v) ∪ E₂ := by
    ext; simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq, true_iff, E₀, E₁u, E₁v, E₂]
    tauto
  have hd_1 : Disjoint E₁u E₁v := Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.1
  have hd_01 : Disjoint E₀ (E₁u ∪ E₁v) := Set.disjoint_left.mpr fun _ h0 h1 ↦
    h1.elim (fun h ↦ h0.1 h.1) (fun h ↦ h0.2 h.1)
  have hd_2 : Disjoint (E₀ ∪ (E₁u ∪ E₁v)) E₂ := Set.disjoint_left.mpr fun _ h01 h2 ↦
    h01.elim (fun h0 ↦ h0.1 h2.1) (fun h1 ↦ h1.elim (fun h ↦ h.2 h2.2) (fun h ↦ h.2 h2.1))
  have hE₂ : E₂.ncard = if K.Adj u v then 1 else 0 := by
    by_cases hadj : K.Adj u v
    · rw [ite_eq_left hadj, show E₂ = {⟨s(u, v), K.mem_edgeSet.mpr hadj⟩} from Set.ext
        fun ⟨eval, _⟩ ↦ ⟨fun ⟨hu, hv⟩ ↦ Set.mem_singleton_iff.mpr <| Subtype.ext <|
          Sym2.eq_of_ne_mem huv hu hv (Sym2.mem_mk_left u v) (Sym2.mem_mk_right u v),
          fun h ↦ by cases Set.mem_singleton_iff.mp h; exact
            ⟨Sym2.mem_mk_left u v, Sym2.mem_mk_right u v⟩⟩, Set.ncard_singleton]
    · rw [ite_eq_right hadj, show E₂ = ∅ from Set.eq_empty_iff_forall_notMem.mpr
        fun ⟨eval, he⟩ ⟨hu, hv⟩ ↦ hadj (K.mem_edgeSet.mp <|
          Sym2.eq_of_ne_mem huv hu hv (Sym2.mem_mk_left u v) (Sym2.mem_mk_right u v) ▸ he),
        Set.ncard_empty]
  have hE₁ : (E₁u ∪ E₁v).ncard = (K.twoTokenGraph.neighborSet (tokenPair huv)).ncard := by
    rw [Set.ncard_union_eq hd_1 (Set.toFinite _) (Set.toFinite _),
      ncard_edgeSet_incident_one K huv, ncard_edgeSet_incident_one K huv.symm]
    by_cases hadj : K.Adj u v
    · rw [ncard_neighborSet_twoTokenGraph_of_adj K huv hadj]
      have := Set.ncard_sdiff_singleton_add_one hadj (K.neighborSet u).toFinite
      have := Set.ncard_sdiff_singleton_add_one hadj.symm (K.neighborSet v).toFinite
      omega
    · have hvu : ¬ K.Adj v u := fun h ↦ hadj h.symm
      rw [ncard_neighborSet_twoTokenGraph_of_not_adj K huv hadj,
        Set.sdiff_singleton_eq_self hadj, Set.sdiff_singleton_eq_self hvu]
  rw [← Set.ncard_univ, huniv, Set.ncard_union_eq hd_2 (Set.toFinite _) (Set.toFinite _),
    Set.ncard_union_eq hd_01 (Set.toFinite _) (Set.toFinite _),
    ncard_edgeSet_disjoint_pair K u v, hE₁, hE₂]

end ShellCounting

/-! ### 2. Pair Data, Boundary Vertices, and Path Commutation -/

section PairData

variable {U V : Type*} {H : SimpleGraph U} {G : SimpleGraph V}

private lemma ncard_neighborSet_iso {α β : Type*} {X : SimpleGraph α} {Y : SimpleGraph β}
    (e : X ≃g Y) (x : α) : (Y.neighborSet (e x)).ncard = (X.neighborSet x).ncard := by
  symm
  exact Set.ncard_congr (fun z _ ↦ e z) (fun _ hz ↦ e.map_adj_iff.mpr hz)
    (fun _ _ _ _ h ↦ e.injective h)
    fun w hw ↦ ⟨e.symm w, by simpa using e.symm.map_adj_iff.mpr hw, e.apply_symm_apply w⟩

private lemma ncard_commonNeighbors_iso {α β : Type*} {X : SimpleGraph α} {Y : SimpleGraph β}
    (e : X ≃g Y) (x y : α) :
    (Y.commonNeighbors (e x) (e y)).ncard = (X.commonNeighbors x y).ncard := by
  symm
  exact Set.ncard_congr (fun z _ ↦ e z)
    (fun _ hz ↦ ⟨e.map_adj_iff.mpr hz.1, e.map_adj_iff.mpr hz.2⟩)
    (fun _ _ _ _ h ↦ e.injective h) fun w hw ↦ ⟨e.symm w,
      ⟨by simpa using e.symm.map_adj_iff.mpr hw.1, by simpa using e.symm.map_adj_iff.mpr hw.2⟩,
      e.apply_symm_apply w⟩

section FixedIso

variable (p : H.twoTokenGraph ≃g G.twoTokenGraph) {u₀ v₀ : U}

private def ell (i : complPairSet u₀ v₀) : {s : Finset V // s.card = 2} :=
  p (tokenPair (ne_fst_of_complPairSet i))
private def rho (i : complPairSet u₀ v₀) : {s : Finset V // s.card = 2} :=
  p (tokenPair (ne_snd_of_complPairSet i))
private lemma adj_ell_rho (hUV : H.Adj u₀ v₀) (i : complPairSet u₀ v₀) :
    G.twoTokenGraph.Adj (ell p i) (rho p i) :=
  p.map_adj_iff.mpr ((tokenGraph_two_adj_tokenPair_right H
    (ne_fst_of_complPairSet i) (ne_snd_of_complPairSet i)).mpr hUV)

private noncomputable def sharedVertex (hUV : H.Adj u₀ v₀) (i : complPairSet u₀ v₀) : V :=
  ((twoTokenGraph_adj_iff G).mp (adj_ell_rho p hUV i)).choose
private noncomputable def leftEnd (hUV : H.Adj u₀ v₀) (i : complPairSet u₀ v₀) : V :=
  ((twoTokenGraph_adj_iff G).mp (adj_ell_rho p hUV i)).choose_spec.choose
private noncomputable def rightEnd (hUV : H.Adj u₀ v₀) (i : complPairSet u₀ v₀) : V :=
  ((twoTokenGraph_adj_iff G).mp (adj_ell_rho p hUV i)).choose_spec.choose_spec.choose

private lemma pairData_spec (hUV : H.Adj u₀ v₀) (i : complPairSet u₀ v₀) :
    ∃ (hxl : sharedVertex p hUV i ≠ leftEnd p hUV i)
      (hxr : sharedVertex p hUV i ≠ rightEnd p hUV i),
      G.Adj (leftEnd p hUV i) (rightEnd p hUV i) ∧
        ell p i = tokenPair hxl ∧ rho p i = tokenPair hxr :=
  ((twoTokenGraph_adj_iff G).mp (adj_ell_rho p hUV i)).choose_spec.choose_spec.choose_spec

private lemma sharedVertex_ne_leftEnd (hUV : H.Adj u₀ v₀) (i : complPairSet u₀ v₀) :
    sharedVertex p hUV i ≠ leftEnd p hUV i := (pairData_spec p hUV i).choose
private lemma sharedVertex_ne_rightEnd (hUV : H.Adj u₀ v₀) (i : complPairSet u₀ v₀) :
    sharedVertex p hUV i ≠ rightEnd p hUV i := (pairData_spec p hUV i).choose_spec.choose
private lemma adj_leftEnd_rightEnd (hUV : H.Adj u₀ v₀) (i : complPairSet u₀ v₀) :
    G.Adj (leftEnd p hUV i) (rightEnd p hUV i) := (pairData_spec p hUV i).choose_spec.choose_spec.1
private lemma ell_eq_tokenPair (hUV : H.Adj u₀ v₀) (i : complPairSet u₀ v₀) :
    ell p i = tokenPair (sharedVertex_ne_leftEnd p hUV i) :=
  (pairData_spec p hUV i).choose_spec.choose_spec.2.1
private lemma rho_eq_tokenPair (hUV : H.Adj u₀ v₀) (i : complPairSet u₀ v₀) :
    rho p i = tokenPair (sharedVertex_ne_rightEnd p hUV i) :=
  (pairData_spec p hUV i).choose_spec.choose_spec.2.2

private noncomputable def edgeLabel (hUV : H.Adj u₀ v₀) (i : complPairSet u₀ v₀) :
    {s : Finset V // s.card = 2} := tokenPair (adj_leftEnd_rightEnd p hUV i).ne
private lemma mem_edgeLabel_iff (hUV : H.Adj u₀ v₀) (i : complPairSet u₀ v₀) (w : V) :
    w ∈ (edgeLabel p hUV i).1 ↔ w = leftEnd p hUV i ∨ w = rightEnd p hUV i :=
  mem_tokenPair_iff (adj_leftEnd_rightEnd p hUV i).ne
private lemma sharedVertex_notMem_edgeLabel (hUV : H.Adj u₀ v₀) (i : complPairSet u₀ v₀) :
    sharedVertex p hUV i ∉ (edgeLabel p hUV i).1 := by
  rw [mem_edgeLabel_iff]
  exact fun h ↦ h.elim (sharedVertex_ne_leftEnd p hUV i) (sharedVertex_ne_rightEnd p hUV i)

private lemma mem_ell_and_mem_rho_iff (hUV : H.Adj u₀ v₀) (i : complPairSet u₀ v₀) (w : V) :
    w ∈ (ell p i).1 ∧ w ∈ (rho p i).1 ↔ w = sharedVertex p hUV i := by
  rw [ell_eq_tokenPair p hUV i, rho_eq_tokenPair p hUV i, mem_tokenPair_iff, mem_tokenPair_iff]
  have := (adj_leftEnd_rightEnd p hUV i).ne; grind

private lemma coe_edgeLabel_eq_symmDiff (hUV : H.Adj u₀ v₀) (i : complPairSet u₀ v₀) :
    ((edgeLabel p hUV i).1 : Set V) = symmDiff ((ell p i).1 : Set V) ((rho p i).1 : Set V) := by
  rw [edgeLabel, coe_tokenPair, ell_eq_tokenPair p hUV i, rho_eq_tokenPair p hUV i,
    coe_tokenPair, coe_tokenPair]
  have := sharedVertex_ne_leftEnd p hUV i; have := sharedVertex_ne_rightEnd p hUV i
  have := (adj_leftEnd_rightEnd p hUV i).ne
  ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_symmDiff]; grind

private lemma mem_pair_iff_exists_edgeLabel (hUV : H.Adj u₀ v₀) (i : complPairSet u₀ v₀)
    (Q : {s : Finset V // s.card = 2}) :
    Q = ell p i ∨ Q = rho p i ↔
      ∃ w ∈ (edgeLabel p hUV i).1, ∃ (hxw : sharedVertex p hUV i ≠ w), Q = tokenPair hxw := by
  refine ⟨?_, fun ⟨w, hw, _, hQ⟩ ↦ ?_⟩
  · rintro (rfl | rfl)
    · exact ⟨_, (mem_edgeLabel_iff p hUV i _).mpr (Or.inl rfl), _, ell_eq_tokenPair p hUV i⟩
    · exact ⟨_, (mem_edgeLabel_iff p hUV i _).mpr (Or.inr rfl), _, rho_eq_tokenPair p hUV i⟩
  · rcases (mem_edgeLabel_iff p hUV i w).mp hw with rfl | rfl
    exacts [Or.inl (hQ.trans (ell_eq_tokenPair p hUV i).symm),
      Or.inr (hQ.trans (rho_eq_tokenPair p hUV i).symm)]

private lemma disjoint_pair_of_ne (hUV : H.Adj u₀ v₀) {i j : complPairSet u₀ v₀} (hij : i ≠ j)
    {Q : {s : Finset V // s.card = 2}}
    (hi : Q = ell p i ∨ Q = rho p i) (hj : Q = ell p j ∨ Q = rho p j) : False := by
  rcases hi with rfl | rfl <;> rcases hj with heq | heq <;>
    have h := (tokenPair_eq_iff _ _).mp (p.injective heq)
  · exact h.elim (fun ⟨_, h⟩ ↦ hij (Subtype.ext h)) (fun ⟨h, _⟩ ↦ ne_fst_of_complPairSet j h)
  · exact h.elim (fun ⟨h, _⟩ ↦ hUV.ne h) (fun ⟨h, _⟩ ↦ ne_fst_of_complPairSet j h)
  · exact h.elim (fun ⟨h, _⟩ ↦ hUV.ne h.symm) (fun ⟨h, _⟩ ↦ ne_snd_of_complPairSet j h)
  · exact h.elim (fun ⟨_, h⟩ ↦ hij (Subtype.ext h)) (fun ⟨h, _⟩ ↦ ne_snd_of_complPairSet j h)

private lemma disjoint_edgeLabel_of_sharedVertex_eq (hUV : H.Adj u₀ v₀)
    {i j : complPairSet u₀ v₀} (hij : i ≠ j) (hx : sharedVertex p hUV i = sharedVertex p hUV j) :
    Disjoint (edgeLabel p hUV i).1 (edgeLabel p hUV j).1 :=
  Finset.disjoint_left.mpr fun w hwi hwj ↦
    have hxw : sharedVertex p hUV i ≠ w := fun h ↦ sharedVertex_notMem_edgeLabel p hUV i (h ▸ hwi)
    disjoint_pair_of_ne p hUV hij ((mem_pair_iff_exists_edgeLabel p hUV i _).mpr ⟨w, hwi, hxw, rfl⟩)
      ((mem_pair_iff_exists_edgeLabel p hUV j _).mpr
        ⟨w, hwj, hx ▸ hxw, (tokenPair_eq_iff hxw (hx ▸ hxw)).mpr (Or.inl ⟨hx, rfl⟩)⟩)

private lemma eq_of_edgeLabel_eq_of_sharedVertex_eq (hUV : H.Adj u₀ v₀)
    {i j : complPairSet u₀ v₀} (hf : edgeLabel p hUV i = edgeLabel p hUV j)
    (hx : sharedVertex p hUV i = sharedVertex p hUV j) : i = j := by
  by_contra hij
  have hdisj := hf ▸ disjoint_edgeLabel_of_sharedVertex_eq p hUV hij hx
  have hm := (mem_edgeLabel_iff p hUV j _).mpr (Or.inl rfl)
  exact Finset.disjoint_left.mp hdisj hm hm

private lemma adj_ell_ell_iff (i j : complPairSet u₀ v₀) :
    G.twoTokenGraph.Adj (ell p i) (ell p j) ↔ H.Adj i.1 j.1 := by
  rw [ell, ell, p.map_adj_iff, tokenGraph_two_adj_tokenPair_left]

private lemma adj_rho_rho_iff (i j : complPairSet u₀ v₀) :
    G.twoTokenGraph.Adj (rho p i) (rho p j) ↔ H.Adj i.1 j.1 := by
  rw [rho, rho, p.map_adj_iff, tokenGraph_two_adj_tokenPair_left]

private lemma not_adj_ell_rho_of_ne (hUV : H.Adj u₀ v₀) {i j : complPairSet u₀ v₀} (hij : i ≠ j) :
    ¬ G.twoTokenGraph.Adj (ell p i) (rho p j) := by
  rw [ell, rho, p.map_adj_iff]
  exact not_adj_tokenPair_of_ne H (ne_fst_of_complPairSet i) (ne_snd_of_complPairSet j)
    hUV.ne (ne_fst_of_complPairSet j) (ne_snd_of_complPairSet i).symm fun h ↦ hij (Subtype.ext h)

private lemma adj_partner_and_induce_of_adj (hUV : H.Adj u₀ v₀)
    {i j : complPairSet u₀ v₀} (hij : i ≠ j) {Q₁ Q₂ R₁ R₂ : {s : Finset V // s.card = 2}}
    (hQ : (Q₁ = ell p i ∧ Q₂ = rho p i) ∨ (Q₁ = rho p i ∧ Q₂ = ell p i))
    (hR : (R₁ = ell p j ∧ R₂ = rho p j) ∨ (R₁ = rho p j ∧ R₂ = ell p j))
    (hadj : G.twoTokenGraph.Adj Q₁ R₁) :
    (H.induce (complPairSet u₀ v₀)).Adj i j ∧ G.twoTokenGraph.Adj Q₂ R₂ := by
  rcases hQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨(adj_ell_ell_iff p i j).mp hadj,
      (adj_rho_rho_iff p i j).mpr ((adj_ell_ell_iff p i j).mp hadj)⟩
  · exact (not_adj_ell_rho_of_ne p hUV hij hadj).elim
  · exact (not_adj_ell_rho_of_ne p hUV hij.symm hadj.symm).elim
  · exact ⟨(adj_rho_rho_iff p i j).mp hadj,
      (adj_ell_ell_iff p i j).mpr ((adj_rho_rho_iff p i j).mp hadj)⟩

private lemma tokenPair_hab_ne_ell (hUV : H.Adj u₀ v₀) {a b : V} (hab : a ≠ b)
    (hz : p (tokenPair hUV.ne) = tokenPair hab) (i : complPairSet u₀ v₀) :
    tokenPair hab ≠ ell p i := fun heq ↦
  ((tokenPair_eq_iff hUV.ne _).mp (p.injective (hz.trans heq))).elim
    (fun ⟨_, h2⟩ ↦ ne_snd_of_complPairSet i h2) (fun ⟨h1, _⟩ ↦ ne_fst_of_complPairSet i h1)

private lemma tokenPair_hab_ne_rho (hUV : H.Adj u₀ v₀) {a b : V} (hab : a ≠ b)
    (hz : p (tokenPair hUV.ne) = tokenPair hab) (i : complPairSet u₀ v₀) :
    tokenPair hab ≠ rho p i := fun heq ↦
  ((tokenPair_eq_iff hUV.ne _).mp (p.injective (hz.trans heq))).elim
    (fun ⟨h1, _⟩ ↦ hUV.ne h1) (fun ⟨h1, _⟩ ↦ ne_fst_of_complPairSet i h1)

private lemma adj_tokenPair_hab_ell_iff (hUV : H.Adj u₀ v₀) {a b : V} (hab : a ≠ b)
    (hz : p (tokenPair hUV.ne) = tokenPair hab) (i : complPairSet u₀ v₀) :
    G.twoTokenGraph.Adj (tokenPair hab) (ell p i) ↔ H.Adj v₀ i.1 := by
  rw [← hz, ell, p.map_adj_iff, tokenGraph_two_adj_tokenPair_left]

private lemma adj_tokenPair_hab_rho_iff (hUV : H.Adj u₀ v₀) {a b : V} (hab : a ≠ b)
    (hz : p (tokenPair hUV.ne) = tokenPair hab) (i : complPairSet u₀ v₀) :
    G.twoTokenGraph.Adj (tokenPair hab) (rho p i) ↔ H.Adj u₀ i.1 := by
  rw [← hz, rho, p.map_adj_iff, tokenPair_comm hUV.ne, tokenGraph_two_adj_tokenPair_left]

private lemma exists_index_of_adj_tokenPair_hab (hUV : H.Adj u₀ v₀) {a b : V} (hab : a ≠ b)
    (hz : p (tokenPair hUV.ne) = tokenPair hab) {Q : {s : Finset V // s.card = 2}}
    (hadj : G.twoTokenGraph.Adj (tokenPair hab) Q) :
    ∃ i : complPairSet u₀ v₀,
      (Q = ell p i ∧ H.Adj v₀ i.1) ∨ (Q = rho p i ∧ H.Adj u₀ i.1) := by
  have hsrc : p.symm Q ∈ H.twoTokenGraph.neighborSet (tokenPair hUV.ne) := by
    change H.twoTokenGraph.Adj (tokenPair hUV.ne) (p.symm Q)
    have h1 := p.symm.map_adj_iff.mpr (hz ▸ hadj)
    rwa [p.symm_apply_apply] at h1
  rw [neighborSet_twoTokenGraph_tokenPair H hUV.ne] at hsrc
  rcases hsrc with ⟨t, ⟨hvt, htu⟩, _, hQ⟩ | ⟨t, ⟨hut, htv⟩, _, hQ⟩
  · have hv_ne : t ≠ v₀ := fun h ↦ H.loopless.irrefl v₀ (h ▸ hvt)
    refine ⟨⟨t, ?_⟩, Or.inl ⟨p.symm_apply_eq.mp hQ, hvt⟩⟩
    simp [complPairSet, Set.notMem_singleton_iff.mp htu, hv_ne]
  · have hu_ne : t ≠ u₀ := fun h ↦ H.loopless.irrefl u₀ (h ▸ hut)
    refine ⟨⟨t, ?_⟩, Or.inr ⟨p.symm_apply_eq.mp hQ, hut⟩⟩
    simp [complPairSet, hu_ne, Set.notMem_singleton_iff.mp htv]

/-! #### Step 1: Boundary indices satisfy `x_i ∈ {a, b}` -/

private lemma step1_oriented_contra (hUV : H.Adj u₀ v₀) {a' b' : V} (hab' : a' ≠ b')
    (hnadj' : ¬ G.Adj a' b') (hz' : p (tokenPair hUV.ne) = tokenPair hab')
    {i : complPairSet u₀ v₀} {Q₁ Q₂ : {s : Finset V // s.card = 2}} {c : V}
    (hQ : (Q₁ = ell p i ∧ Q₂ = rho p i) ∨ (Q₁ = rho p i ∧ Q₂ = ell p i))
    (hxa : sharedVertex p hUV i ≠ a') (hxb : sharedVertex p hUV i ≠ b')
    (hxc : sharedVertex p hUV i ≠ c) (hQ₁ : Q₁ = tokenPair hxa) (hQ₂ : Q₂ = tokenPair hxc)
    (hbx : G.Adj b' (sharedVertex p hUV i)) (hac : G.Adj a' c) : False := by
  have hbc : b' ≠ c := fun h ↦ hnadj' (h ▸ hac)
  let R := tokenPair hbc
  have hzR : G.twoTokenGraph.Adj (tokenPair hab') R := by
    rw [tokenPair_comm hab']; exact (tokenGraph_two_adj_tokenPair_left G hab'.symm hbc).mpr hac
  obtain ⟨j, hj_mem⟩ := exists_index_of_adj_tokenPair_hab p hUV hab' hz' hzR
  obtain ⟨R₂, hR₂⟩ : ∃ R₂, (R = ell p j ∧ R₂ = rho p j) ∨ (R = rho p j ∧ R₂ = ell p j) :=
    hj_mem.elim (fun ⟨hR, _⟩ ↦ ⟨rho p j, Or.inl ⟨hR, rfl⟩⟩)
      (fun ⟨hR, _⟩ ↦ ⟨ell p j, Or.inr ⟨hR, rfl⟩⟩)
  have hij : i ≠ j := by
    rintro rfl
    have hxR : sharedVertex p hUV i ∉ R.1 := by
      rw [mem_tokenPair_iff]; exact fun h ↦ h.elim hxb hxc
    rcases hR₂ with ⟨hRe, _⟩ | ⟨hRe, _⟩ <;> rcases hQ with ⟨hQe, hQr⟩ | ⟨hQr, hQe⟩ <;>
      apply hxR <;> rw [hRe]
    exacts [hQe ▸ hQ₁ ▸ (mem_tokenPair_iff hxa).mpr (Or.inl rfl),
      hQe ▸ hQ₂ ▸ (mem_tokenPair_iff hxc).mpr (Or.inl rfl),
      hQr ▸ hQ₂ ▸ (mem_tokenPair_iff hxc).mpr (Or.inl rfl),
      hQr ▸ hQ₁ ▸ (mem_tokenPair_iff hxa).mpr (Or.inl rfl)]
  have hRQ₂ : G.twoTokenGraph.Adj R Q₂ :=
    hQ₂ ▸ (tokenGraph_two_adj_tokenPair_right G hbc hxc).mpr hbx
  have hQ_flip : (Q₂ = ell p i ∧ Q₁ = rho p i) ∨ (Q₂ = rho p i ∧ Q₁ = ell p i) :=
    hQ.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)
  obtain ⟨_, hR₂Q₁⟩ := adj_partner_and_induce_of_adj p hUV hij.symm hR₂ hQ_flip hRQ₂
  have hRR₂ : G.twoTokenGraph.Adj R R₂ := hR₂.elim
    (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ adj_ell_rho p hUV j)
    (fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ (adj_ell_rho p hUV j).symm)
  have hcomm : R₂ ∈ G.twoTokenGraph.commonNeighbors (tokenPair hxa.symm) R :=
    ⟨by rw [tokenPair_comm hxa.symm, ← hQ₁]; exact hR₂Q₁.symm, hRR₂⟩
  rw [mem_commonNeighbors_twoTokenGraph_tokenPair_disjoint G hxa.symm hbc
    hab' hac.ne hxb hxc] at hcomm
  rcases hcomm with ⟨hab_adj, _, _⟩ | ⟨_, _, hR₂_eq | hR₂_eq⟩
  · exact hnadj' hab_adj
  · exact hR₂.elim (fun ⟨_, h2⟩ ↦ tokenPair_hab_ne_rho p hUV hab' hz' j (hR₂_eq.symm.trans h2))
      (fun ⟨_, h2⟩ ↦ tokenPair_hab_ne_ell p hUV hab' hz' j (hR₂_eq.symm.trans h2))
  · have hR₂_Q₂ := hR₂_eq.trans hQ₂.symm
    exact disjoint_pair_of_ne p hUV hij
      (hQ.elim (fun ⟨_, h⟩ ↦ Or.inr h) (fun ⟨_, h⟩ ↦ Or.inl h))
      (hR₂.elim (fun ⟨_, h⟩ ↦ Or.inr (hR₂_Q₂ ▸ h)) (fun ⟨_, h⟩ ↦ Or.inl (hR₂_Q₂ ▸ h)))

private lemma sharedVertex_mem_pair_of_adj_z (hUV : H.Adj u₀ v₀) {a b : V} (hab : a ≠ b)
    (hnadj : ¬ G.Adj a b) (hz : p (tokenPair hUV.ne) = tokenPair hab)
    {i : complPairSet u₀ v₀} {Q₁ Q₂ : {s : Finset V // s.card = 2}} {w₁ w₂ : V}
    (hQ : (Q₁ = ell p i ∧ Q₂ = rho p i) ∨ (Q₁ = rho p i ∧ Q₂ = ell p i))
    (hxw₁ : sharedVertex p hUV i ≠ w₁) (hxw₂ : sharedVertex p hUV i ≠ w₂)
    (hw₁₂ : G.Adj w₁ w₂) (hQ₁ : Q₁ = tokenPair hxw₁) (hQ₂ : Q₂ = tokenPair hxw₂)
    (hzQ₁ : G.twoTokenGraph.Adj (tokenPair hab) Q₁) :
    sharedVertex p hUV i = a ∨ sharedVertex p hUV i = b := by
  by_contra hnot; push Not at hnot; rcases hnot with ⟨hxa, hxb⟩
  have hmem : Q₁ ∈ G.twoTokenGraph.neighborSet (tokenPair hab) := hzQ₁
  rw [neighborSet_twoTokenGraph_tokenPair G hab] at hmem
  rcases hmem with ⟨t, ⟨hbt, _⟩, hat, hQt⟩ | ⟨t, ⟨hat, _⟩, hbt, hQt⟩
  · rcases (tokenPair_eq_iff hxw₁ hat).mp (hQ₁.symm.trans hQt) with ⟨h1, _⟩ | ⟨rfl, rfl⟩
    · exact hxa h1
    · exact step1_oriented_contra p hUV hab hnadj hz hQ hxa hxb hxw₂ hQ₁ hQ₂ hbt hw₁₂
  · rcases (tokenPair_eq_iff hxw₁ hbt).mp (hQ₁.symm.trans hQt) with ⟨h1, _⟩ | ⟨rfl, rfl⟩
    · exact hxb h1
    · exact step1_oriented_contra p hUV hab.symm (fun h ↦ hnadj h.symm)
        (hz.trans (tokenPair_comm hab)) hQ hxb hxa hxw₂ hQ₁ hQ₂ hat hw₁₂

private lemma sharedVertex_mem_pair_of_boundary (hUV : H.Adj u₀ v₀) {a b : V} (hab : a ≠ b)
    (hnadj : ¬ G.Adj a b) (hz : p (tokenPair hUV.ne) = tokenPair hab)
    {i : complPairSet u₀ v₀} (hbnd : H.Adj u₀ i.1 ∨ H.Adj v₀ i.1) :
    sharedVertex p hUV i = a ∨ sharedVertex p hUV i = b :=
  hbnd.elim
    (fun hu ↦ sharedVertex_mem_pair_of_adj_z p hUV hab hnadj hz (Or.inr ⟨rfl, rfl⟩)
      (sharedVertex_ne_rightEnd p hUV i) (sharedVertex_ne_leftEnd p hUV i)
      (adj_leftEnd_rightEnd p hUV i).symm (rho_eq_tokenPair p hUV i) (ell_eq_tokenPair p hUV i)
      ((adj_tokenPair_hab_rho_iff p hUV hab hz i).mpr hu))
    (fun hv ↦ sharedVertex_mem_pair_of_adj_z p hUV hab hnadj hz (Or.inl ⟨rfl, rfl⟩)
      (sharedVertex_ne_leftEnd p hUV i) (sharedVertex_ne_rightEnd p hUV i)
      (adj_leftEnd_rightEnd p hUV i) (ell_eq_tokenPair p hUV i) (rho_eq_tokenPair p hUV i)
      ((adj_tokenPair_hab_ell_iff p hUV hab hz i).mpr hv))

/-! #### Step 2: Transition dichotomy and path commutation on `J = H[I]` -/

private def xPreserving (hUV : H.Adj u₀ v₀) (i j : complPairSet u₀ v₀) : Prop :=
  sharedVertex p hUV i = sharedVertex p hUV j ∧
    Disjoint (edgeLabel p hUV i).1 (edgeLabel p hUV j).1

private def xChanging (hUV : H.Adj u₀ v₀) (i j : complPairSet u₀ v₀) : Prop :=
  edgeLabel p hUV i = edgeLabel p hUV j ∧ G.Adj (sharedVertex p hUV i) (sharedVertex p hUV j)

private lemma leftEnd_ne_other_of_mem_ab (hUV : H.Adj u₀ v₀) {a b : V} (hab : a ≠ b)
    (hz : p (tokenPair hUV.ne) = tokenPair hab) {i : complPairSet u₀ v₀} {y : V}
    (hxi : sharedVertex p hUV i = a ∨ sharedVertex p hUV i = b)
    (hy : y = a ∨ y = b) (hne : sharedVertex p hUV i ≠ y) : leftEnd p hUV i ≠ y := by
  intro hle
  refine tokenPair_hab_ne_ell p hUV hab hz i (Eq.symm ?_)
  rw [ell_eq_tokenPair p hUV i]
  rcases hxi with hx1 | hx1 <;> rcases hy with hy1 | hy1
  · exact absurd (hx1.trans hy1.symm) hne
  · exact (tokenPair_eq_iff _ _).mpr (Or.inl ⟨hx1, hle.trans hy1⟩)
  · exact (tokenPair_eq_iff _ _).mpr (Or.inr ⟨hx1, hle.trans hy1⟩)
  · exact absurd (hx1.trans hy1.symm) hne

private lemma transition_dichotomy (hUV : H.Adj u₀ v₀) {a b : V} (hab : a ≠ b)
    (hnadj : ¬ G.Adj a b) (hz : p (tokenPair hUV.ne) = tokenPair hab)
    {i j : complPairSet u₀ v₀} (hij_adj : (H.induce (complPairSet u₀ v₀)).Adj i j) :
    xPreserving p hUV i j ∨ xChanging p hUV i j := by
  have hij : i ≠ j := hij_adj.ne
  by_cases hboth : (H.Adj u₀ i.1 ∨ H.Adj v₀ i.1) ∧ (H.Adj u₀ j.1 ∨ H.Adj v₀ j.1)
  · by_cases hxeq : sharedVertex p hUV i = sharedVertex p hUV j
    · exact Or.inl ⟨hxeq, disjoint_edgeLabel_of_sharedVertex_eq p hUV hij hxeq⟩
    · exfalso
      have hxi := sharedVertex_mem_pair_of_boundary p hUV hab hnadj hz hboth.1
      have hxj := sharedVertex_mem_pair_of_boundary p hUV hab hnadj hz hboth.2
      have hxij_nadj : ¬ G.Adj (sharedVertex p hUV i) (sharedVertex p hUV j) := by
        rcases hxi with hx1 | hx1 <;> rcases hxj with hx2 | hx2 <;>
          first | exact absurd (hx1.trans hx2.symm) hxeq | (rw [hx1, hx2]; exact hnadj) |
            (rw [hx1, hx2]; exact fun h ↦ hnadj h.symm)
      have hell_adj := (adj_ell_ell_iff p i j).mpr hij_adj
      rw [ell_eq_tokenPair p hUV i, ell_eq_tokenPair p hUV j] at hell_adj
      by_cases hll : leftEnd p hUV i = leftEnd p hUV j
      · rw [(tokenPair_eq_iff _ (hll ▸ sharedVertex_ne_leftEnd p hUV j)).mpr
          (Or.inl ⟨rfl, hll.symm⟩)] at hell_adj
        exact hxij_nadj ((tokenGraph_two_adj_tokenPair_right G _ _).mp hell_adj)
      · exact not_adj_tokenPair_of_ne G _ _ hxeq
          (leftEnd_ne_other_of_mem_ab p hUV hab hz hxj hxi (Ne.symm hxeq)).symm
          (leftEnd_ne_other_of_mem_ab p hUV hab hz hxi hxj hxeq) hll hell_adj
  · have hij_val : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
    have hc1 : (G.twoTokenGraph.commonNeighbors (ell p i) (rho p j)).ncard = 2 := by
      rw [ell, rho, ncard_commonNeighbors_iso p]
      exact (ncard_commonNeighbors_twoTokenGraph_disjoint_eq_two_iff H
        (ne_fst_of_complPairSet i) (ne_snd_of_complPairSet j) hUV.ne
        (ne_fst_of_complPairSet j) (ne_snd_of_complPairSet i).symm hij_val).mpr
        (Or.inl ⟨hUV, hij_adj, fun ⟨h1, h2⟩ ↦ hboth ⟨Or.inr h2.symm, Or.inl h1⟩⟩)
    have hc2 : (G.twoTokenGraph.commonNeighbors (rho p i) (ell p j)).ncard = 2 := by
      rw [rho, ell, ncard_commonNeighbors_iso p]
      exact (ncard_commonNeighbors_twoTokenGraph_disjoint_eq_two_iff H
        (ne_snd_of_complPairSet i) (ne_fst_of_complPairSet j) hUV.ne.symm
        (ne_snd_of_complPairSet j) (ne_fst_of_complPairSet i).symm hij_val).mpr
        (Or.inl ⟨hUV.symm, hij_adj, fun ⟨h1, h2⟩ ↦ hboth ⟨Or.inl h2.symm, Or.inr h1⟩⟩)
    have h02 : ell p i ≠ rho p j := fun h ↦ disjoint_pair_of_ne p hUV hij (Or.inl rfl) (Or.inr h)
    have h13 : rho p i ≠ ell p j := fun h ↦ disjoint_pair_of_ne p hUV hij (Or.inr rfl) (Or.inl h)
    rcases twoTokenGraph_fourCycle_dichotomy G h02 h13 (adj_ell_rho p hUV i)
      ((adj_rho_rho_iff p i j).mpr hij_adj) (adj_ell_rho p hUV j).symm
      ((adj_ell_ell_iff p j i).mpr hij_adj.symm) hc1 hc2 with
      ⟨r, hr0, hr1, hr2, hr3⟩ |
        ⟨x, y, r, s, hxr, hxs, hyr, hys, _, hrs, hxy_adj, _, hP0, hP1, hP2, hP3⟩
    · have hxeq := ((mem_ell_and_mem_rho_iff p hUV i r).mp ⟨hr0, hr1⟩).symm.trans
        ((mem_ell_and_mem_rho_iff p hUV j r).mp ⟨hr3, hr2⟩)
      exact Or.inl ⟨hxeq, disjoint_edgeLabel_of_sharedVertex_eq p hUV hij hxeq⟩
    · have hxi := (mem_ell_and_mem_rho_iff p hUV i x).mp
        ⟨hP0 ▸ (mem_tokenPair_iff hxr).mpr (Or.inl rfl),
         hP1 ▸ (mem_tokenPair_iff hxs).mpr (Or.inl rfl)⟩
      have hxj := (mem_ell_and_mem_rho_iff p hUV j y).mp
        ⟨hP3 ▸ (mem_tokenPair_iff hyr).mpr (Or.inl rfl),
         hP2 ▸ (mem_tokenPair_iff hys).mpr (Or.inl rfl)⟩
      refine Or.inr ⟨Subtype.ext (Finset.coe_injective ?_), hxi ▸ hxj ▸ hxy_adj⟩
      rw [coe_edgeLabel_eq_symmDiff p hUV i, coe_edgeLabel_eq_symmDiff p hUV j,
        hP0, hP1, hP2, hP3, coe_tokenPair, coe_tokenPair, coe_tokenPair, coe_tokenPair]
      ext; simp only [Set.mem_symmDiff, Set.mem_insert_iff, Set.mem_singleton_iff]; grind

private lemma not_xChanging_of_boundary_oriented (hUV : H.Adj u₀ v₀) {a' b' : V} (hab' : a' ≠ b')
    (hnadj' : ¬ G.Adj a' b') (hz' : p (tokenPair hUV.ne) = tokenPair hab')
    {i j : complPairSet u₀ v₀} (hxi : sharedVertex p hUV i = a')
    {Q₁ : {s : Finset V // s.card = 2}} (hQ₁_mem : Q₁ = ell p i ∨ Q₁ = rho p i)
    (hzQ₁ : G.twoTokenGraph.Adj (tokenPair hab') Q₁) (hchg : xChanging p hUV i j) : False := by
  obtain ⟨r, hr_f, hxr, rfl⟩ := (mem_pair_iff_exists_edgeLabel p hUV i Q₁).mp hQ₁_mem
  rw [(tokenPair_eq_iff hxr (hxi ▸ hxr)).mpr (Or.inl ⟨hxi, rfl⟩)] at hzQ₁
  have hbr : G.Adj b' r := (tokenGraph_two_adj_tokenPair_left G hab' (hxi ▸ hxr)).mp hzQ₁
  let x := sharedVertex p hUV j
  have hax : G.Adj a' x := hxi ▸ hchg.2
  have hbx : b' ≠ x := fun h ↦ hnadj' (h ▸ hax)
  let B := tokenPair hbx
  have hzB : G.twoTokenGraph.Adj (tokenPair hab') B := by
    rw [tokenPair_comm hab']; exact (tokenGraph_two_adj_tokenPair_left G hab'.symm hbx).mpr hax
  obtain ⟨k, hk_mem⟩ := exists_index_of_adj_tokenPair_hab p hUV hab' hz' hzB
  have hk_bnd := hk_mem.elim (fun h ↦ Or.inr h.2) (fun h ↦ Or.inl h.2)
  have hB_pair := hk_mem.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
  have hxk_ab := sharedVertex_mem_pair_of_boundary p hUV hab' hnadj' hz' hk_bnd
  obtain ⟨w, hw_fk, hxw_k, hB_eq⟩ := (mem_pair_iff_exists_edgeLabel p hUV k B).mp hB_pair
  have hxk_in_B := (mem_tokenPair_iff hbx).mp (hB_eq ▸ (mem_tokenPair_iff hxw_k).mpr (Or.inl rfl))
  have hxk_b : sharedVertex p hUV k = b' := hxk_ab.elim
    (fun hka ↦ hxk_in_B.elim (fun h1 ↦ (hab' (hka.symm.trans h1)).elim)
      (fun h2 ↦ (hax.ne (hka.symm.trans h2)).elim)) id
  have hwx : w = x := ((tokenPair_eq_iff hbx hxw_k).mp hB_eq).elim (fun ⟨_, h2⟩ ↦ h2.symm)
    fun ⟨_, h2⟩ ↦ (hbx (hxk_b.symm.trans h2.symm)).elim
  have hx_in_fk : x ∈ (edgeLabel p hUV k).1 := hwx ▸ hw_fk
  have hx_not_fj : x ∉ (edgeLabel p hUV j).1 := sharedVertex_notMem_edgeLabel p hUV j
  have hr_fj : r ∈ (edgeLabel p hUV j).1 := hchg.1 ▸ hr_f
  have hxr_j : x ≠ r := fun h ↦ hx_not_fj (h ▸ hr_fj)
  let C := tokenPair hxr_j
  have hC_pair := (mem_pair_iff_exists_edgeLabel p hUV j C).mpr ⟨r, hr_fj, hxr_j, rfl⟩
  have hkj : k ≠ j := fun h ↦ hbx (hxk_b.symm.trans (congrArg (sharedVertex p hUV) h))
  have hBC : G.twoTokenGraph.Adj B C := by
    change G.twoTokenGraph.Adj (tokenPair hbx) (tokenPair hxr_j); rw [tokenPair_comm hbx]
    exact (tokenGraph_two_adj_tokenPair_left G hbx.symm hxr_j).mpr hbr
  obtain ⟨B₂, hB₂⟩ : ∃ B₂, (B = ell p k ∧ B₂ = rho p k) ∨ (B = rho p k ∧ B₂ = ell p k) :=
    hB_pair.elim (fun h ↦ ⟨rho p k, Or.inl ⟨h, rfl⟩⟩) (fun h ↦ ⟨ell p k, Or.inr ⟨h, rfl⟩⟩)
  obtain ⟨C₂, hC₂⟩ : ∃ C₂, (C = ell p j ∧ C₂ = rho p j) ∨ (C = rho p j ∧ C₂ = ell p j) :=
    hC_pair.elim (fun h ↦ ⟨rho p j, Or.inl ⟨h, rfl⟩⟩) (fun h ↦ ⟨ell p j, Or.inr ⟨h, rfl⟩⟩)
  obtain ⟨hkj_adj, _⟩ := adj_partner_and_induce_of_adj p hUV hkj hB₂ hC₂ hBC
  rcases transition_dichotomy p hUV hab' hnadj' hz' hkj_adj with ⟨hx_eq, _⟩ | ⟨hf_eq, _⟩
  · exact hbx (hxk_b ▸ hx_eq)
  · exact hx_not_fj (hf_eq ▸ hx_in_fk)

private lemma not_xChanging_of_boundary (hUV : H.Adj u₀ v₀) {a b : V} (hab : a ≠ b)
    (hnadj : ¬ G.Adj a b) (hz : p (tokenPair hUV.ne) = tokenPair hab)
    {i j : complPairSet u₀ v₀} (hbnd : H.Adj u₀ i.1 ∨ H.Adj v₀ i.1)
    (hchg : xChanging p hUV i j) : False := by
  obtain ⟨Q₁, hQ₁_mem, hzQ₁⟩ :
      ∃ Q₁, (Q₁ = ell p i ∨ Q₁ = rho p i) ∧ G.twoTokenGraph.Adj (tokenPair hab) Q₁ :=
    hbnd.elim (fun hu ↦ ⟨rho p i, Or.inr rfl, (adj_tokenPair_hab_rho_iff p hUV hab hz i).mpr hu⟩)
      (fun hv ↦ ⟨ell p i, Or.inl rfl, (adj_tokenPair_hab_ell_iff p hUV hab hz i).mpr hv⟩)
  rcases sharedVertex_mem_pair_of_boundary p hUV hab hnadj hz hbnd with hxa | hxb
  · exact not_xChanging_of_boundary_oriented p hUV hab hnadj hz hxa hQ₁_mem hzQ₁ hchg
  · rw [tokenPair_comm hab] at hzQ₁
    exact not_xChanging_of_boundary_oriented p hUV hab.symm (fun h ↦ hnadj h.symm)
      (hz.trans (tokenPair_comm hab)) hxb hQ₁_mem hzQ₁ hchg

private lemma exists_commuting_mixed_step (hUV : H.Adj u₀ v₀) {a b : V} (hab : a ≠ b)
    (hnadj : ¬ G.Adj a b) (hz : p (tokenPair hUV.ne) = tokenPair hab)
    {i j k : complPairSet u₀ v₀} (hij : (H.induce (complPairSet u₀ v₀)).Adj i j)
    (hjk : (H.induce (complPairSet u₀ v₀)).Adj j k)
    (hpres : xPreserving p hUV i j) (hchg : xChanging p hUV j k) :
    ∃ h : complPairSet u₀ v₀, (H.induce (complPairSet u₀ v₀)).Adj i h ∧ xChanging p hUV i h := by
  have hxy_adj : G.Adj (sharedVertex p hUV i) (sharedVertex p hUV k) := hpres.1.symm ▸ hchg.2
  have hik_ne : i.1 ≠ k.1 := fun h ↦ hxy_adj.ne (congrArg (sharedVertex p hUV) (Subtype.ext h))
  have hk_int : ¬ (H.Adj u₀ k.1 ∨ H.Adj v₀ k.1) := fun hbnd ↦
    not_xChanging_of_boundary p hUV hab hnadj hz hbnd ⟨hchg.1.symm, hchg.2.symm⟩
  have hcodeg_eq : ((H.induce (complPairSet u₀ v₀)).commonNeighbors i k).ncard =
      (H.commonNeighbors i.1 k.1).ncard := by
    refine Set.ncard_congr (fun w _ ↦ w.1) (fun _ hw ↦ hw) (fun _ _ _ _ h ↦ Subtype.ext h)
      fun u hu ↦ ⟨⟨u, ?_⟩, hu, rfl⟩
    simp only [complPairSet, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun h ↦ hk_int (Or.inl (h ▸ hu.2.symm)), fun h ↦ hk_int (Or.inr (h ▸ hu.2.symm))⟩
  have hx_not_g : sharedVertex p hUV i ∉ (edgeLabel p hUV j).1 := by
    rw [hpres.1]; exact sharedVertex_notMem_edgeLabel p hUV j
  have heven : Even (H.commonNeighbors i.1 k.1).ncard := by
    by_cases hy_li : sharedVertex p hUV k = leftEnd p hUV i
    · have hy_ri : sharedVertex p hUV k ≠ rightEnd p hUV i :=
        fun h ↦ (adj_leftEnd_rightEnd p hUV i).ne (hy_li.symm.trans h)
      have hri_f := (mem_edgeLabel_iff p hUV i _).mpr (Or.inr rfl)
      have hrk_g : rightEnd p hUV k ∈ (edgeLabel p hUV j).1 := by
        rw [hchg.1]; exact (mem_edgeLabel_iff p hUV k _).mpr (Or.inr rfl)
      have hev := even_ncard_commonNeighbors_twoTokenGraph_disjoint G
        (sharedVertex_ne_rightEnd p hUV i) (sharedVertex_ne_rightEnd p hUV k) hxy_adj.ne
        (fun h ↦ hx_not_g (h ▸ hrk_g)) hy_ri.symm
        (fun h ↦ Finset.disjoint_left.mp hpres.2 hri_f (h ▸ hrk_g))
      rwa [← rho_eq_tokenPair p hUV i, ← rho_eq_tokenPair p hUV k, rho, rho,
        ncard_commonNeighbors_iso p, tokenPair_comm (ne_snd_of_complPairSet i),
        tokenPair_comm (ne_snd_of_complPairSet k),
        ncard_commonNeighbors_twoTokenGraph_tokenPair_shared H hik_ne] at hev
    · have hli_f := (mem_edgeLabel_iff p hUV i _).mpr (Or.inl rfl)
      have hlk_g : leftEnd p hUV k ∈ (edgeLabel p hUV j).1 := by
        rw [hchg.1]; exact (mem_edgeLabel_iff p hUV k _).mpr (Or.inl rfl)
      have hev := even_ncard_commonNeighbors_twoTokenGraph_disjoint G
        (sharedVertex_ne_leftEnd p hUV i) (sharedVertex_ne_leftEnd p hUV k) hxy_adj.ne
        (fun h ↦ hx_not_g (h ▸ hlk_g)) (Ne.symm hy_li)
        (fun h ↦ Finset.disjoint_left.mp hpres.2 hli_f (h ▸ hlk_g))
      rwa [← ell_eq_tokenPair p hUV i, ← ell_eq_tokenPair p hUV k, ell, ell,
        ncard_commonNeighbors_iso p, tokenPair_comm (ne_fst_of_complPairSet i),
        tokenPair_comm (ne_fst_of_complPairSet k),
        ncard_commonNeighbors_twoTokenGraph_tokenPair_shared H hik_ne] at hev
  rw [← hcodeg_eq] at heven
  have hj_cn : j ∈ (H.induce (complPairSet u₀ v₀)).commonNeighbors i k := ⟨hij, hjk.symm⟩
  obtain ⟨h, ⟨hih, hkh⟩, hne_j⟩ :
      ∃ h ∈ (H.induce (complPairSet u₀ v₀)).commonNeighbors i k, h ≠ j := by
    by_contra hall; push Not at hall
    rw [show (H.induce (complPairSet u₀ v₀)).commonNeighbors i k = {j} from
      Set.ext fun w ↦ ⟨fun hw ↦ Set.mem_singleton_iff.mpr (hall w hw),
        fun hw ↦ Set.mem_singleton_iff.mp hw ▸ hj_cn⟩, Set.ncard_singleton] at heven
    exact Nat.not_even_one heven
  rcases transition_dichotomy p hUV hab hnadj hz hih with hih_p | hih_c
  · rcases transition_dichotomy p hUV hab hnadj hz hkh.symm with hhk_p | hhk_c
    · exact (hxy_adj.ne (hih_p.1.trans hhk_p.1)).elim
    · exact (hne_j (eq_of_edgeLabel_eq_of_sharedVertex_eq p hUV
        (hhk_c.1.trans hchg.1.symm) (hih_p.1.symm.trans hpres.1))).elim
  · exact ⟨h, hih, hih_c⟩

private def PreservingChain (hUV : H.Adj u₀ v₀) :
    ℕ → complPairSet u₀ v₀ → complPairSet u₀ v₀ → Prop
  | 0, u, j => u = j
  | m + 1, u, j => ∃ j' : complPairSet u₀ v₀,
      PreservingChain hUV m u j' ∧
        (H.induce (complPairSet u₀ v₀)).Adj j' j ∧ xPreserving p hUV j' j

private lemma sharedVertex_eq_of_preservingChain (hUV : H.Adj u₀ v₀) :
    ∀ {m : ℕ} {u j : complPairSet u₀ v₀}, PreservingChain p hUV m u j →
      sharedVertex p hUV j = sharedVertex p hUV u
  | 0, _, _, rfl => rfl
  | _ + 1, _, _, ⟨_, hch, _, hp⟩ => hp.1.symm.trans (sharedVertex_eq_of_preservingChain hUV hch)

private lemma not_preservingChain_then_changing (hUV : H.Adj u₀ v₀) {a b : V} (hab : a ≠ b)
    (hnadj : ¬ G.Adj a b) (hz : p (tokenPair hUV.ne) = tokenPair hab) :
    ∀ (m : ℕ) {u j k : complPairSet u₀ v₀},
      (H.Adj u₀ u.1 ∨ H.Adj v₀ u.1) → PreservingChain p hUV m u j →
        (H.induce (complPairSet u₀ v₀)).Adj j k → xChanging p hUV j k → False
  | 0, _, _, _, hbnd, rfl, _, hchg => not_xChanging_of_boundary p hUV hab hnadj hz hbnd hchg
  | m + 1, _, _, _, hbnd, ⟨_, hch, hj'j, hpres⟩, hjk, hchg =>
      let ⟨_, hj'h, hchg'⟩ := exists_commuting_mixed_step p hUV hab hnadj hz hj'j hjk hpres hchg
      not_preservingChain_then_changing hUV hab hnadj hz m hbnd hch hj'h hchg'

private lemma exists_boundary_walk_of_walk :
    ∀ {x y : U}, H.Walk x y → (hx : x ∈ complPairSet u₀ v₀) → y ∉ complPairSet u₀ v₀ →
      ∃ b₀ : complPairSet u₀ v₀, (H.Adj u₀ b₀.1 ∨ H.Adj v₀ b₀.1) ∧
        Nonempty ((H.induce (complPairSet u₀ v₀)).Walk ⟨x, hx⟩ b₀)
  | _, _, .nil, hx, hy => (hy hx).elim
  | x, _, .cons (v := z) hxz q, hx, hy => by
      by_cases hz : z ∈ complPairSet u₀ v₀
      · obtain ⟨b₀, hbnd, ⟨w⟩⟩ := exists_boundary_walk_of_walk q hz hy
        have hxz' : (H.induce (complPairSet u₀ v₀)).Adj ⟨x, hx⟩ ⟨z, hz⟩ := hxz
        exact ⟨b₀, hbnd, ⟨.cons hxz' w⟩⟩
      · simp only [complPairSet, Set.mem_compl_iff, not_not, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hz
        exact ⟨⟨x, hx⟩, hz.elim (fun h ↦ Or.inl (h ▸ hxz.symm)) (fun h ↦ Or.inr (h ▸ hxz.symm)),
          ⟨.nil⟩⟩

private lemma exists_preservingChain_of_induce_walk (hUV : H.Adj u₀ v₀) {a b : V} (hab : a ≠ b)
    (hnadj : ¬ G.Adj a b) (hz : p (tokenPair hUV.ne) = tokenPair hab)
    {b₀ : complPairSet u₀ v₀} (hbnd : H.Adj u₀ b₀.1 ∨ H.Adj v₀ b₀.1) :
    ∀ {i : complPairSet u₀ v₀}, (H.induce (complPairSet u₀ v₀)).Walk i b₀ →
      ∃ m : ℕ, PreservingChain p hUV m b₀ i
  | _, .nil => ⟨0, rfl⟩
  | _, .cons hij q => by
      obtain ⟨m, hm⟩ := exists_preservingChain_of_induce_walk hUV hab hnadj hz hbnd q
      exact (transition_dichotomy p hUV hab hnadj hz hij.symm).elim
        (fun hpres ↦ ⟨m + 1, _, hm, hij.symm, hpres⟩) fun hchg ↦
          (not_preservingChain_then_changing p hUV hab hnadj hz m hbnd hm hij.symm hchg).elim

private lemma sharedVertex_mem_pair_of_connected (hH : H.Connected) (hUV : H.Adj u₀ v₀)
    {a b : V} (hab : a ≠ b) (hnadj : ¬ G.Adj a b) (hz : p (tokenPair hUV.ne) = tokenPair hab)
    (i : complPairSet u₀ v₀) : sharedVertex p hUV i = a ∨ sharedVertex p hUV i = b := by
  obtain ⟨q⟩ := hH i.1 u₀
  obtain ⟨b₀, hbnd, ⟨w⟩⟩ := exists_boundary_walk_of_walk q i.2 (by simp [complPairSet])
  obtain ⟨m, hm⟩ := exists_preservingChain_of_induce_walk p hUV hab hnadj hz hbnd w
  rw [sharedVertex_eq_of_preservingChain p hUV hm]
  exact sharedVertex_mem_pair_of_boundary p hUV hab hnadj hz hbnd

/-! #### Step 3: Shell edge-count comparison -/

private lemma image_crossShell_subset (hH : H.Connected) (hUV : H.Adj u₀ v₀)
    {a b : V} (hab : a ≠ b) (hnadj : ¬ G.Adj a b) (hz : p (tokenPair hUV.ne) = tokenPair hab) :
    p '' crossShell u₀ v₀ ⊆ crossShell a b := by
  rintro _ ⟨P, ⟨i, hP⟩, rfl⟩
  have hpair := hP.elim (fun h ↦ Or.inl (congrArg p h)) (fun h ↦ Or.inr (congrArg p h))
  have hp_ne_z : p P ≠ tokenPair hab := hpair.elim
    (· ▸ (tokenPair_hab_ne_ell p hUV hab hz i).symm)
    (· ▸ (tokenPair_hab_ne_rho p hUV hab hz i).symm)
  obtain ⟨w, _, hxw, hpP_eq⟩ := (mem_pair_iff_exists_edgeLabel p hUV i (p P)).mp hpair
  have hxi := sharedVertex_mem_pair_of_connected p hH hUV hab hnadj hz i
  have hw_compl : w ∈ complPairSet a b := by
    simp only [complPairSet, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    rcases hxi with hxa | hxb
    · exact ⟨fun hwa ↦ hxw (hxa.trans hwa.symm), fun hwb ↦ hp_ne_z
        (hpP_eq.trans ((tokenPair_eq_iff hxw hab).mpr (Or.inl ⟨hxa, hwb⟩)))⟩
    · exact ⟨fun hwa ↦ hp_ne_z
        (hpP_eq.trans ((tokenPair_eq_iff hxw hab).mpr (Or.inr ⟨hxb, hwa⟩))),
        fun hwb ↦ hxw (hxb.trans hwb.symm)⟩
  refine ⟨⟨w, hw_compl⟩, hxi.elim
    (fun hxa ↦ Or.inl (hpP_eq.trans ((tokenPair_eq_iff _ _).mpr (Or.inl ⟨hxa, rfl⟩))))
    (fun hxb ↦ Or.inr (hpP_eq.trans ((tokenPair_eq_iff _ _).mpr (Or.inl ⟨hxb, rfl⟩))))⟩

end FixedIso

private noncomputable def induceImageIso {α β : Type*} {X : SimpleGraph α} {Y : SimpleGraph β}
    (e : X ≃g Y) (S : Set α) : X.induce S ≃g Y.induce (e '' S) where
  toFun x := ⟨e x.1, x.1, x.2, rfl⟩
  invFun y := ⟨e.symm y.1, by obtain ⟨w, hw, hw_eq⟩ := y.2; simpa [← hw_eq] using hw⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_rel_iff' := e.map_adj_iff

private theorem image_tokenEdgeSet_subset [Finite U] [Finite V]
    (hH : H.Connected) (hcard : Nat.card U = Nat.card V) (hn : 5 ≤ Nat.card U)
    (p : H.twoTokenGraph ≃g G.twoTokenGraph) :
    p '' H.tokenEdgeSet ⊆ G.tokenEdgeSet := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rintro _ ⟨P, hP, rfl⟩
  obtain ⟨u₀, v₀, hUV, rfl⟩ := tokenEdgeSet_def H ▸ hP
  by_contra hnot_edge
  obtain ⟨a, b, hab, hz⟩ := exists_tokenPair_eq (p (tokenPair hUV.ne))
  rw [hz, tokenPair_mem_tokenEdgeSet_iff G hab] at hnot_edge
  have hsub := image_crossShell_subset p hH hUV hab hnot_edge hz
  have hncard_eq : (p '' crossShell u₀ v₀).ncard = (crossShell a b).ncard := by
    rw [Set.ncard_image_of_injective _ p.injective, ncard_crossShell hUV.ne,
      ncard_crossShell hab, hcard]
  have hshell_eq := Set.eq_of_subset_of_ncard_le hsub hncard_eq.symm.le (Set.toFinite _)
  have hedge_shell : Nat.card (H.twoTokenGraph.induce (crossShell u₀ v₀)).edgeSet =
      Nat.card (G.twoTokenGraph.induce (crossShell a b)).edgeSet :=
    hshell_eq ▸ Nat.card_congr (induceImageIso p (crossShell u₀ v₀)).mapEdgeSet
  rw [natCard_edgeSet_induce_crossShell H hUV.ne, ite_eq_left hUV,
    natCard_edgeSet_induce_crossShell G hab, ite_eq_right hnot_edge, zero_add] at hedge_shell
  have hm_tok : Nat.card H.twoTokenGraph.edgeSet = Nat.card G.twoTokenGraph.edgeSet :=
    Nat.card_congr p.mapEdgeSet
  rw [natCard_edgeSet_twoTokenGraph H, natCard_edgeSet_twoTokenGraph G, ← hcard] at hm_tok
  have hm_eq := Nat.eq_of_mul_eq_mul_left (by omega) hm_tok
  have hq_eq : (H.twoTokenGraph.neighborSet (tokenPair hUV.ne)).ncard =
      (G.twoTokenGraph.neighborSet (tokenPair hab)).ncard := by
    rw [← ncard_neighborSet_iso p (tokenPair hUV.ne), hz]
  have hmH := natCard_edgeSet_eq_induce_add_neighborSet H hUV.ne
  have hmG := natCard_edgeSet_eq_induce_add_neighborSet G hab
  rw [ite_eq_left hUV] at hmH; rw [ite_eq_right hnot_edge, add_zero] at hmG; omega

end PairData

/-! ### 3. Main Edge-State Preservation Theorems -/

section EdgePreservation

private lemma eq_of_choose_two_eq {a b : ℕ} (ha : 2 ≤ a) (h : a.choose 2 = b.choose 2) :
    a = b := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hle : (a + 1).choose 2 ≤ b.choose 2 := Nat.choose_mono 2 hab
    rw [Nat.choose_succ_succ a 1, Nat.choose_one_right, h] at hle; omega
  · rfl
  · rcases b with _ | _ | b'
    · have h2 : (2 : ℕ).choose 2 ≤ a.choose 2 := Nat.choose_mono 2 ha; simp [h] at h2
    · have h2 : (2 : ℕ).choose 2 ≤ a.choose 2 := Nat.choose_mono 2 ha; simp [h] at h2
    · have hle : (b' + 2 + 1).choose 2 ≤ a.choose 2 := Nat.choose_mono 2 hba
      rw [Nat.choose_succ_succ (b' + 2) 1, Nat.choose_one_right, ← h] at hle; omega

/-- Every isomorphism `p : H.twoTokenGraph ≃g G.twoTokenGraph` between the two-token graphs of
finite connected simple graphs `H` and `G` of equal vertex cardinality `5 ≤ Nat.card U` maps
`H.tokenEdgeSet` onto `G.tokenEdgeSet`. -/
theorem image_tokenEdgeSet_eq_of_card_eq {U V : Type*} [Finite U] [Finite V]
    {H : SimpleGraph U} {G : SimpleGraph V}
    (hH : H.Connected) (hG : G.Connected) (hcard : Nat.card U = Nat.card V)
    (hn : 5 ≤ Nat.card U) (p : H.twoTokenGraph ≃g G.twoTokenGraph) :
    p '' H.tokenEdgeSet = G.tokenEdgeSet := by
  refine Set.Subset.antisymm (image_tokenEdgeSet_subset hH hcard hn p) fun Q hQ ↦ ?_
  have hsymm := image_tokenEdgeSet_subset hG hcard.symm (hcard ▸ hn) p.symm
  exact ⟨p.symm Q, hsymm ⟨Q, hQ, rfl⟩, p.apply_symm_apply Q⟩

/-- Every isomorphism `p : H.twoTokenGraph ≃g G.twoTokenGraph` from the two-token graph of a finite
connected simple graph `H` of order `5 ≤ Nat.card U` to `G.twoTokenGraph` (with `V` finite) maps
`H.tokenEdgeSet` onto `G.tokenEdgeSet`. -/
theorem image_tokenEdgeSet_eq {U V : Type*} [Finite U] [Finite V]
    {H : SimpleGraph U} {G : SimpleGraph V}
    (hH : H.Connected) (hn : 5 ≤ Nat.card U) (p : H.twoTokenGraph ≃g G.twoTokenGraph) :
    p '' H.tokenEdgeSet = G.tokenEdgeSet := by
  have hchoose : (Nat.card U).choose 2 = (Nat.card V).choose 2 := by
    rw [← natCard_tokenTwo_eq_choose_two U, ← natCard_tokenTwo_eq_choose_two V]
    exact Nat.card_congr p.toEquiv
  have hcard : Nat.card U = Nat.card V := eq_of_choose_two_eq (by omega) hchoose
  have hG : G.Connected := (G.twoTokenGraph_connected_iff (by omega)).mp
    (p.connected_iff.mp ((H.twoTokenGraph_connected_iff (by omega)).mpr hH))
  exact image_tokenEdgeSet_eq_of_card_eq hH hG hcard hn p

/-- Under an isomorphism `p : H.twoTokenGraph ≃g G.twoTokenGraph` with `H` finite, connected, and
of order `5 ≤ Nat.card U`, a configuration `P` belongs to `H.tokenEdgeSet` if and only if `p P`
belongs to `G.tokenEdgeSet`. -/
theorem mem_tokenEdgeSet_iff {U V : Type*} [Finite U] [Finite V]
    {H : SimpleGraph U} {G : SimpleGraph V}
    (hH : H.Connected) (hn : 5 ≤ Nat.card U) (p : H.twoTokenGraph ≃g G.twoTokenGraph)
    (P : {s : Finset U // s.card = 2}) :
    p P ∈ G.tokenEdgeSet ↔ P ∈ H.tokenEdgeSet := by
  rw [← image_tokenEdgeSet_eq hH hn p]
  exact ⟨fun ⟨Q, hQ, heq⟩ ↦ p.injective heq ▸ hQ, fun hP ↦ ⟨P, hP, rfl⟩⟩

end EdgePreservation

/-! ### 4. Sharpness Counterexamples at Order Four and Disconnected Order Five -/

section Sharpness

/-- Complementation automorphism of `(pathGraph 4).twoTokenGraph`, induced by
`SimpleGraph.tokenGraphComplIsoNatCard` via `Nat.card (Fin 4) - 2 = 2`. -/
noncomputable def pathGraphFourComplAut :
    (pathGraph 4).twoTokenGraph ≃g (pathGraph 4).twoTokenGraph :=
  ((pathGraph 4).tokenGraphComplIsoNatCard 2 (by simp)).trans
    { toFun := fun P ↦ ⟨P.1, P.2.trans (by simp)⟩
      invFun := fun P ↦ ⟨P.1, P.2.trans (by simp)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {_ _} ↦ Iff.rfl }

@[simp] theorem mem_pathGraphFourComplAut_iff (P : {s : Finset (Fin 4) // s.card = 2})
    (x : Fin 4) : x ∈ (pathGraphFourComplAut P).1 ↔ x ∉ P.1 :=
  mem_tokenGraphComplIsoNatCard_iff (pathGraph 4) 2 (by simp) P x

/-- Order-`4` sharpness: the complementation automorphism of `(pathGraph 4).twoTokenGraph` does not
preserve `(pathGraph 4).tokenEdgeSet`, mapping the middle edge `{1, 2}` to the leaf nonedge
`{0, 3}`. -/
theorem tokenGraphComplIsoNatCard_pathGraph_four_image_tokenEdgeSet_ne :
    pathGraphFourComplAut '' (pathGraph 4).tokenEdgeSet ≠ (pathGraph 4).tokenEdgeSet := by
  intro heq
  have h12_ne : (1 : Fin 4) ≠ 2 := by decide
  have h03_ne : (0 : Fin 4) ≠ 3 := by decide
  have h12_mem : tokenPair h12_ne ∈ (pathGraph 4).tokenEdgeSet := by
    rw [tokenPair_mem_tokenEdgeSet_iff, pathGraph_adj]; decide
  have hmap : pathGraphFourComplAut (tokenPair h12_ne) = tokenPair h03_ne := by
    apply Subtype.ext
    ext x
    rw [mem_pathGraphFourComplAut_iff, mem_tokenPair_iff h12_ne, mem_tokenPair_iff h03_ne]
    fin_cases x <;> decide
  have h03_mem : tokenPair h03_ne ∈ (pathGraph 4).tokenEdgeSet :=
    heq ▸ ⟨tokenPair h12_ne, h12_mem, hmap⟩
  rw [tokenPair_mem_tokenEdgeSet_iff, pathGraph_adj] at h03_mem
  exact absurd h03_mem (by decide)

/-- Order-`4` sharpness witness: `(pathGraph 4).twoTokenGraph` admits an automorphism that does not
preserve `(pathGraph 4).tokenEdgeSet`, showing that the hypothesis `5 ≤ Nat.card U` is sharp. -/
theorem exists_aut_twoTokenGraph_pathGraph_four_not_preserving_edges :
    ∃ α : (pathGraph 4).twoTokenGraph ≃g (pathGraph 4).twoTokenGraph,
      α '' (pathGraph 4).tokenEdgeSet ≠ (pathGraph 4).tokenEdgeSet :=
  ⟨pathGraphFourComplAut, tokenGraphComplIsoNatCard_pathGraph_four_image_tokenEdgeSet_ne⟩

private abbrev k3SumBotTwo : SimpleGraph (Fin 3 ⊕ Fin 2) :=
  (⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin 2))

private def k3FourSet : Finset (Fin 3 ⊕ Fin 2) := ({Sum.inr 1} : Finset (Fin 3 ⊕ Fin 2))ᶜ

private lemma card_sdiff_k3FourSet {s : Finset (Fin 3 ⊕ Fin 2)} (hs : s.card = 2)
    (hnot : Sum.inr 1 ∉ s) : (k3FourSet \ s).card = 2 := by
  have hsub : s ⊆ k3FourSet := fun x hx ↦
    Finset.mem_compl.mpr (Finset.notMem_singleton.mpr fun h ↦ hnot (h ▸ hx))
  rw [Finset.card_sdiff_of_subset hsub, show k3FourSet.card = 4 by decide, hs]

private def k3SwapFun (P : {s : Finset (Fin 3 ⊕ Fin 2) // s.card = 2}) :
    {s : Finset (Fin 3 ⊕ Fin 2) // s.card = 2} :=
  if h : Sum.inr 1 ∈ P.1 then P else ⟨k3FourSet \ P.1, card_sdiff_k3FourSet P.2 h⟩

private lemma k3SwapFun_involutive : Function.Involutive k3SwapFun := fun P ↦ by
  by_cases h : Sum.inr 1 ∈ P.1
  · simp [k3SwapFun, h]
  · have hsub : P.1 ⊆ k3FourSet := fun x hx ↦
      Finset.mem_compl.mpr (Finset.notMem_singleton.mpr fun hx1 ↦ h (hx1 ▸ hx))
    have hnot2 : Sum.inr 1 ∉ k3FourSet \ P.1 := fun hm ↦
      Finset.mem_compl.mp (Finset.mem_sdiff.mp hm).1 (Finset.mem_singleton_self _)
    exact Subtype.ext (by simp only [k3SwapFun, dite_eq_right h, dite_eq_right hnot2]; exact
      Finset.sdiff_sdiff_eq_self hsub)

private lemma k3SwapFun_adj_imp {P Q : {s : Finset (Fin 3 ⊕ Fin 2) // s.card = 2}}
    (hadj : k3SumBotTwo.twoTokenGraph.Adj P Q) :
    k3SumBotTwo.twoTokenGraph.Adj (k3SwapFun P) (k3SwapFun Q) := by
  rw [kTokenGraph_adj] at hadj ⊢
  obtain ⟨u, v, huv, hsd⟩ := hadj
  have hne1 : ∀ z, k3SumBotTwo.Adj z (Sum.inr 1) → False := by
    rintro (i | a) hz
    exacts [not_adj_sum_inl_inr i 1 hz, sum_adj_inr.mp hz]
  have hu_ne : u ≠ Sum.inr 1 := fun h ↦ hne1 v (h ▸ huv.symm)
  have hv_ne : v ≠ Sum.inr 1 := fun h ↦ hne1 u (h ▸ huv)
  have hinr_iff : Sum.inr 1 ∈ P.1 ↔ Sum.inr 1 ∈ Q.1 := by
    have hnot_sd : Sum.inr 1 ∉ symmDiff (P.1 : Set (Fin 3 ⊕ Fin 2)) (Q.1 : Set _) := by
      rw [hsd]; simp [hu_ne.symm, hv_ne.symm]
    simp only [Set.mem_symmDiff, Finset.mem_coe] at hnot_sd; tauto
  by_cases hP : Sum.inr 1 ∈ P.1
  · simp only [k3SwapFun, dite_eq_left hP, dite_eq_left (hinr_iff.mp hP)]
    exact ⟨u, v, huv, hsd⟩
  · have hQ : Sum.inr 1 ∉ Q.1 := fun h ↦ hP (hinr_iff.mpr h)
    simp only [k3SwapFun, dite_eq_right hP, dite_eq_right hQ]
    refine ⟨u, v, huv, hsd ▸ Set.ext fun x ↦ ?_⟩
    have hx_iff : x ∈ k3FourSet ↔ x ≠ Sum.inr 1 := by simp [k3FourSet]
    simp only [Finset.coe_sdiff, Set.mem_symmDiff, Set.mem_sdiff, Finset.mem_coe, hx_iff]
    by_cases hx1 : x = Sum.inr 1
    · subst hx1; simp [hP, hQ]
    · simp only [ne_eq, hx1, not_false_eq_true, true_and]; tauto

private def k3SumBotTwoSwapAut : k3SumBotTwo.twoTokenGraph ≃g k3SumBotTwo.twoTokenGraph where
  toFun := k3SwapFun
  invFun := k3SwapFun
  left_inv := k3SwapFun_involutive
  right_inv := k3SwapFun_involutive
  map_rel_iff' {P Q} := ⟨fun h ↦ by
      rw [← k3SwapFun_involutive P, ← k3SwapFun_involutive Q]; exact k3SwapFun_adj_imp h,
    k3SwapFun_adj_imp⟩

/-- Connectedness sharpness at order `5`: for the disconnected order-`5` graph
`G = (⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin 2))` (`K₃ ⊔ 2K₁`), there exists an
automorphism of `G.twoTokenGraph` (exchanging the internal `K₃` triangle with a mixed `K₃ × {v}`
triangle) that does not preserve `G.tokenEdgeSet`. -/
theorem exists_aut_twoTokenGraph_k3_sum_bot_two_not_preserving_edges :
    ∃ α : ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin 2))).twoTokenGraph ≃g
        ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin 2))).twoTokenGraph,
      α '' ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin 2))).tokenEdgeSet ≠
        ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin 2))).tokenEdgeSet := by
  refine ⟨k3SumBotTwoSwapAut, fun heq ↦ ?_⟩
  have h01 : (Sum.inl 0 : Fin 3 ⊕ Fin 2) ≠ Sum.inl 1 := by decide
  have h20 : (Sum.inl 2 : Fin 3 ⊕ Fin 2) ≠ Sum.inr 0 := by decide
  have hmem01 : tokenPair h01 ∈ k3SumBotTwo.tokenEdgeSet := by
    rw [tokenPair_mem_tokenEdgeSet_iff, sum_adj_inl]; decide
  have hnot_inr1 : Sum.inr 1 ∉ (tokenPair h01).1 := by rw [mem_tokenPair_iff]; decide
  have hmap : k3SumBotTwoSwapAut (tokenPair h01) = tokenPair h20 := by
    apply Subtype.ext
    have hval : (k3SumBotTwoSwapAut (tokenPair h01)).1 = k3FourSet \ (tokenPair h01).1 := by
      change (if h : Sum.inr 1 ∈ (tokenPair h01).1 then tokenPair h01
        else ⟨k3FourSet \ (tokenPair h01).1, card_sdiff_k3FourSet (tokenPair h01).2 h⟩).1 = _
      rw [dite_eq_right hnot_inr1]
    rw [hval, val_tokenPair h01, val_tokenPair h20, k3FourSet]; decide
  exact not_adj_sum_inl_inr 2 0 ((tokenPair_mem_tokenEdgeSet_iff k3SumBotTwo h20).mp
    (heq ▸ ⟨tokenPair h01, hmem01, hmap⟩))

end Sharpness

end Papers.arxiv_2610_14135
