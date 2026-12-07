module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Nikandish,
   "Annihilating-Ideal Graphs and Orthogonality Graphs over F_2", arXiv:2609.22769 (v2),
   https://arxiv.org/abs/2609.22769. Original paper copyright (c) 2026 R. Nikandish,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original author is implied. See README.md. -/

public import Papers.arxiv_2609_22769.AnnihilatingIdealGraph
public import Papers.arxiv_2609_22769.OrthogonalityGraph

/-!
# The Thirteen-Vertex Subgraph $H \le \mathcal{O}_4^*$

This module extracts the $13$-vertex induced line subgraph $H \le \mathcal{O}_4^*$ over
$\mathbb{F}_2^4$ from Section 3 (Proposition 3.4) of R. Nikandish, *"Annihilating-Ideal Graphs and
Orthogonality Graphs over $\mathbb{F}_2$"* (`arXiv:2609.22769v2`,
`counter_example.tex`, `lines 609–700`; all declarations in
`namespace Papers.arxiv_2609_22769`, proved under standard Lean axioms).

We encode the $13$ binary vectors $X = \{2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15\}$ in
$\mathbb{F}_2^4$ via `bitVec4`, prove the graph isomorphism `nikandishSubgraphHIsoFin13` onto the
decidable `Fin 13` orthogonality presentation `nikandishFin13Graph`, verify $|V(H)| = 13$ and
$|E(H)| = 36$, determine $\omega(H) = 3$ and $\chi(H) = 5$ via the fractional vertex-weight
lower bound `le_chromaticNumber_of_indep_weight_le` and explicit $5$-coloring, and deduce
$5 \le \chi(\Gamma_4)$ and $5 \le \chi(\mathcal{O}_4^*)$.

## Main declarations

- `bitVec4`, `bitVec4_def`, `bitVec4_apply`: big-endian $4$-bit embedding `Fin 16 → Fin 4 → ZMod 2`.
- `nikandishFin13Val`, `nikandishFin13Val_def`: enumeration of the $13$ decimal indices of $H$.
- `nikandishXSet`, `nikandishXSet_def`, `mem_nikandishXSet_iff`, `mem_nikandishXSet_iff_ne`:
  the $13$-element set of one-dimensional subspaces forming $V(H)$.
- `nikandishSubgraphH`, `nikandishSubgraphH_def`, `nikandishSubgraphH_adj`: the induced subgraph
  $H \le \mathcal{O}_4^*$ on `nikandishXSet`.
- `nikandishFin13Graph`, `nikandishFin13Graph_def`, `nikandishFin13Graph_adj`,
  `instDecidableRelNikandishFin13GraphAdj`: decidable `Fin 13` presentation of $H$.
- `nikandishSubgraphHIsoFin13`, `nikandishSubgraphHIsoFin13_symm_apply_coe`: graph isomorphism
  `nikandishSubgraphH ≃g nikandishFin13Graph`.
- `natCard_nikandishXSet`, `card_edgeFinset_nikandishFin13Graph`,
  `natCard_edgeSet_nikandishSubgraphH`: vertex count $|V(H)| = 13$ and edge count $|E(H)| = 36$.
- `cliqueNum_nikandishSubgraphH`, `chromaticNumber_nikandishSubgraphH`: evaluations
  $\omega(H) = 3$ and $\chi(H) = 5$.
- `five_le_chromaticNumber_vectorOrthogGraph_four`,
  `five_le_chromaticNumber_nonzeroSubspaceOrthogGraph_four`: chromatic lower bounds
  $5 \le \chi(\Gamma_4)$ and $5 \le \chi(\mathcal{O}_4^*)$.

## Source correspondence

- `counter_example.tex` (`arXiv:2609.22769v2`):
  - Section 3, $13$-vertex subgraph $H$, Proposition 3.4, and lower bound on $\chi(\mathcal{O}_4^*)$
    (`lines 609–700`): `bitVec4`, `nikandishFin13Val`, `nikandishXSet`, `nikandishSubgraphH`,
    `nikandishFin13Graph`, `nikandishSubgraphHIsoFin13`, `natCard_nikandishXSet`,
    `natCard_edgeSet_nikandishSubgraphH`, `cliqueNum_nikandishSubgraphH`,
    `chromaticNumber_nikandishSubgraphH`, `five_le_chromaticNumber_vectorOrthogGraph_four`,
    `five_le_chromaticNumber_nonzeroSubspaceOrthogGraph_four`.
-/

public section

namespace Papers.arxiv_2609_22769

/-! ### The $13$-Vertex Induced Subgraph $H \le \mathcal{O}_4^*$ -/

section SubgraphH

/-- The $4$-bit binary vector in $\mathbb{F}_2^4$ representing `m : Fin 16` in big-endian bit order
`(m / 8, m / 4, m / 2, m) mod 2` (so `bitVec4 2 = ![0, 0, 1, 0]`, `bitVec4 8 = ![1, 0, 0, 0]`). -/
@[expose]
def bitVec4 (m : Fin 16) : Fin 4 → ZMod 2 :=
  fun i ↦ (((m.1 >>> (3 - i.1)) % 2 : ℕ) : ZMod 2)

/-- Unfolding equation for `bitVec4`. -/
theorem bitVec4_def (m : Fin 16) :
    bitVec4 m = fun i ↦ (((m.1 >>> (3 - i.1)) % 2 : ℕ) : ZMod 2) := rfl

@[grind =]
theorem bitVec4_apply (m : Fin 16) (i : Fin 4) :
    bitVec4 m i = (((m.1 >>> (3 - i.1)) % 2 : ℕ) : ZMod 2) := rfl

private def bitVec4Inv (v : Fin 4 → ZMod 2) : Fin 16 :=
  ⟨8 * (v 0).val + 4 * (v 1).val + 2 * (v 2).val + (v 3).val, by
    have h0 := ZMod.val_lt (v 0)
    have h1 := ZMod.val_lt (v 1)
    have h2 := ZMod.val_lt (v 2)
    have h3 := ZMod.val_lt (v 3)
    omega⟩

private lemma bitVec4Inv_bitVec4 (m : Fin 16) : bitVec4Inv (bitVec4 m) = m := by
  revert m
  decide

private lemma bitVec4_bitVec4Inv (v : Fin 4 → ZMod 2) : bitVec4 (bitVec4Inv v) = v := by
  revert v
  decide

private lemma bitVec4_injective : Function.Injective bitVec4 :=
  Function.LeftInverse.injective bitVec4Inv_bitVec4

private lemma bitVec4_zero : bitVec4 0 = 0 := by decide

private lemma bitVec4_ne_zero {m : Fin 16} (hm : m ≠ 0) : bitVec4 m ≠ 0 := by
  intro h0
  exact hm (bitVec4_injective (h0.trans bitVec4_zero.symm))

/-- Enumeration of the $13$ decimal indices `{2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15}` defining
the vertex set of $H$. -/
@[expose]
def nikandishFin13Val (k : Fin 13) : Fin 16 :=
  if k.1 < 12 then ⟨k.1 + 2, by omega⟩ else 15

/-- Unfolding equation for `nikandishFin13Val`. -/
theorem nikandishFin13Val_def (k : Fin 13) :
    nikandishFin13Val k = if k.1 < 12 then ⟨k.1 + 2, by omega⟩ else 15 := rfl

private lemma nikandishFin13Val_injective : Function.Injective nikandishFin13Val := by
  intro i j
  revert i j
  decide

private lemma nikandishFin13Val_ne_zero (k : Fin 13) : nikandishFin13Val k ≠ 0 := by
  revert k
  decide

private lemma exists_nikandishFin13Val_iff (m : Fin 16) :
    (∃ k : Fin 13, nikandishFin13Val k = m) ↔
      m ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15} : Finset (Fin 16)) := by
  revert m
  decide

/-- The set of $13$ one-dimensional subspaces $\langle \mathrm{bitVec4}(m) \rangle$ of
$\mathbb{F}_2^4$ for $m \in \{2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15\}$. -/
@[expose]
def nikandishXSet : Set {U : Submodule (ZMod 2) (Fin 4 → ZMod 2) // U ≠ ⊥} :=
  {U | ∃ m ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15} : Finset (Fin 16)),
    U.1 = ZMod 2 ∙ bitVec4 m}

/-- Unfolding equation for `nikandishXSet`. -/
theorem nikandishXSet_def :
    nikandishXSet =
      {U | ∃ m ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15} : Finset (Fin 16)),
        U.1 = ZMod 2 ∙ bitVec4 m} := rfl

@[grind =]
theorem mem_nikandishXSet_iff {U : {U : Submodule (ZMod 2) (Fin 4 → ZMod 2) // U ≠ ⊥}} :
    U ∈ nikandishXSet ↔
      ∃ m ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15} : Finset (Fin 16)),
        U.1 = ZMod 2 ∙ bitVec4 m := Iff.rfl

/-- Complement characterization of `nikandishXSet`: a nonzero subspace belongs to `nikandishXSet`
if and only if it equals `ZMod 2 ∙ bitVec4 m` for some `m : Fin 16` with `m ≠ 0`, `m ≠ 1`, and
`m ≠ 14`. -/
theorem mem_nikandishXSet_iff_ne {U : {U : Submodule (ZMod 2) (Fin 4 → ZMod 2) // U ≠ ⊥}} :
    U ∈ nikandishXSet ↔
      ∃ m : Fin 16, (m ≠ 0 ∧ m ≠ 1 ∧ m ≠ 14) ∧ U.1 = ZMod 2 ∙ bitVec4 m := by
  have hmem : ∀ m : Fin 16,
      m ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15} : Finset (Fin 16)) ↔
        m ≠ 0 ∧ m ≠ 1 ∧ m ≠ 14 := by decide
  rw [mem_nikandishXSet_iff]
  exact exists_congr fun m ↦ and_congr_left' (hmem m)

/-- The induced subgraph $H$ of $\mathcal{O}_4^*$ on the $13$ one-dimensional subspaces in
`nikandishXSet`. -/
@[expose]
def nikandishSubgraphH : SimpleGraph nikandishXSet :=
  (nonzeroSubspaceOrthogGraph 4).induce nikandishXSet

/-- Unfolding equation for `nikandishSubgraphH`. -/
theorem nikandishSubgraphH_def :
    nikandishSubgraphH = (nonzeroSubspaceOrthogGraph 4).induce nikandishXSet := rfl

@[simp, grind =]
theorem nikandishSubgraphH_adj {u v : nikandishXSet} :
    nikandishSubgraphH.Adj u v ↔
      (nonzeroSubspaceOrthogGraph 4).Adj u.1 v.1 := Iff.rfl

/-- Concrete `Fin 13` presentation of `nikandishSubgraphH` with adjacency given directly by dot
product orthogonality `bitVec4 (nikandishFin13Val i) ⬝ᵥ bitVec4 (nikandishFin13Val j) = 0`. -/
@[expose]
def nikandishFin13Graph : SimpleGraph (Fin 13) where
  Adj i j := i ≠ j ∧ bitVec4 (nikandishFin13Val i) ⬝ᵥ bitVec4 (nikandishFin13Val j) = 0
  symm := ⟨fun i j ⟨hne, hd⟩ ↦
    ⟨hne.symm,
      dotProduct_comm (bitVec4 (nikandishFin13Val j)) (bitVec4 (nikandishFin13Val i)) ▸ hd⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Unfolding equation for `nikandishFin13Graph`. -/
theorem nikandishFin13Graph_def :
    nikandishFin13Graph =
      { Adj := fun i j ↦
          i ≠ j ∧ bitVec4 (nikandishFin13Val i) ⬝ᵥ bitVec4 (nikandishFin13Val j) = 0
        symm := ⟨fun i j ⟨hne, hd⟩ ↦
          ⟨hne.symm,
            dotProduct_comm (bitVec4 (nikandishFin13Val j)) (bitVec4 (nikandishFin13Val i)) ▸ hd⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } := rfl

@[simp, grind =]
theorem nikandishFin13Graph_adj {i j : Fin 13} :
    nikandishFin13Graph.Adj i j ↔
      i ≠ j ∧ bitVec4 (nikandishFin13Val i) ⬝ᵥ bitVec4 (nikandishFin13Val j) = 0 := Iff.rfl

/-- Decidable adjacency relation on `nikandishFin13Graph`. -/
instance instDecidableRelNikandishFin13GraphAdj : DecidableRel nikandishFin13Graph.Adj :=
  fun i j ↦ inferInstanceAs
    (Decidable (i ≠ j ∧ bitVec4 (nikandishFin13Val i) ⬝ᵥ bitVec4 (nikandishFin13Val j) = 0))

private def nikandishFin13ToXSet (k : Fin 13) : nikandishXSet :=
  ⟨vectorOrthogGraphEmbedding 4
      ⟨bitVec4 (nikandishFin13Val k), bitVec4_ne_zero (nikandishFin13Val_ne_zero k)⟩,
    ⟨nikandishFin13Val k, (exists_nikandishFin13Val_iff _).mp ⟨k, rfl⟩,
      vectorOrthogGraphEmbedding_apply_coe 4 _⟩⟩

private lemma coe_nikandishFin13ToXSet (k : Fin 13) :
    (nikandishFin13ToXSet k).1 =
      vectorOrthogGraphEmbedding 4
        ⟨bitVec4 (nikandishFin13Val k), bitVec4_ne_zero (nikandishFin13Val_ne_zero k)⟩ := rfl

private lemma nikandishFin13ToXSet_bijective : Function.Bijective nikandishFin13ToXSet := by
  refine ⟨fun i j hij ↦ ?_, fun ⟨U, m, hm, hU⟩ ↦ ?_⟩
  · have hemb := congrArg Subtype.val hij
    have hv := (vectorOrthogGraphEmbedding 4).injective hemb
    exact nikandishFin13Val_injective (bitVec4_injective (congrArg Subtype.val hv))
  · obtain ⟨k, rfl⟩ := (exists_nikandishFin13Val_iff m).mpr hm
    refine ⟨k, Subtype.ext (Subtype.ext ?_)⟩
    rw [coe_nikandishFin13ToXSet, vectorOrthogGraphEmbedding_apply_coe, hU]

/-- Graph isomorphism between `nikandishSubgraphH` and `nikandishFin13Graph`. -/
noncomputable def nikandishSubgraphHIsoFin13 : nikandishSubgraphH ≃g nikandishFin13Graph :=
  SimpleGraph.Iso.symm
    { toEquiv := Equiv.ofBijective nikandishFin13ToXSet nikandishFin13ToXSet_bijective
      map_rel_iff' := fun {i j} ↦ by
        change nikandishSubgraphH.Adj (nikandishFin13ToXSet i) (nikandishFin13ToXSet j) ↔
          nikandishFin13Graph.Adj i j
        rw [nikandishSubgraphH_adj, coe_nikandishFin13ToXSet, coe_nikandishFin13ToXSet,
          (vectorOrthogGraphEmbedding 4).map_adj_iff,
          vectorOrthogGraph_adj, nikandishFin13Graph_adj]
        refine and_congr_left' (not_congr ?_)
        rw [Subtype.ext_iff, bitVec4_injective.eq_iff, nikandishFin13Val_injective.eq_iff] }

@[simp, grind =]
theorem nikandishSubgraphHIsoFin13_symm_apply_coe (k : Fin 13) :
    ((nikandishSubgraphHIsoFin13.symm k : nikandishXSet).1 :
        Submodule (ZMod 2) (Fin 4 → ZMod 2)) =
      ZMod 2 ∙ bitVec4 (nikandishFin13Val k) :=
  rfl.symm

/-- The vertex set `nikandishXSet` of $H$ has cardinality $13$. -/
theorem natCard_nikandishXSet : Nat.card nikandishXSet = 13 := by
  rw [Nat.card_congr nikandishSubgraphHIsoFin13.toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- The edge `Finset` of `nikandishFin13Graph` has cardinality $36$. -/
theorem card_edgeFinset_nikandishFin13Graph :
    nikandishFin13Graph.edgeFinset.card = 36 := by
  have hdeg : ∑ v : Fin 13, nikandishFin13Graph.degree v = 72 := by decide
  have hsum := nikandishFin13Graph.sum_degrees_eq_twice_card_edges
  omega

/-- The induced subgraph $H$ (`nikandishSubgraphH`) has exactly $36$ edges. -/
theorem natCard_edgeSet_nikandishSubgraphH :
    Nat.card nikandishSubgraphH.edgeSet = 36 := by
  rw [Nat.card_congr nikandishSubgraphHIsoFin13.mapEdgeSet, Nat.card_eq_fintype_card,
    SimpleGraph.card_edgeSet, card_edgeFinset_nikandishFin13Graph]

private def fin13NbZero (r : Fin 6) : Fin 13 :=
  match r.1 with | 0 => 2 | 1 => 3 | 2 => 6 | 3 => 7 | 4 => 10 | _ => 11

private lemma fin13_adj_zero_exists_nbZero {u : Fin 13} (h : nikandishFin13Graph.Adj 0 u) :
    ∃ r : Fin 6, fin13NbZero r = u := by
  revert u h
  decide

private lemma fin13_nbZero_no_triangle (r₁ r₂ r₃ : Fin 6) :
    ¬ (nikandishFin13Graph.Adj (fin13NbZero r₁) (fin13NbZero r₂) ∧
      nikandishFin13Graph.Adj (fin13NbZero r₁) (fin13NbZero r₃) ∧
      nikandishFin13Graph.Adj (fin13NbZero r₂) (fin13NbZero r₃)) := by
  revert r₁ r₂ r₃
  decide

private def fin13NbPosColor (a u : Fin 13) : Bool :=
  if a = 5 ∨ a = 7 then decide (u = 9)
  else decide (u = 2 ∨ u = 5 ∨ u = 7 ∨ u = 8 ∨ (a = 1 ∧ u = 10))

private lemma fin13NbPosColor_ne_of_adj {a u v : Fin 13} (ha : a ≠ 0)
    (hau : a < u ∧ nikandishFin13Graph.Adj a u)
    (hav : a < v ∧ nikandishFin13Graph.Adj a v)
    (huv : nikandishFin13Graph.Adj u v) :
    fin13NbPosColor a u ≠ fin13NbPosColor a v := by
  fin_cases a
  · exact False.elim (ha rfl)
  all_goals
    revert u v hau hav huv
    decide

private lemma bool_no_three_pairwise_ne (b₁ b₂ b₃ : Bool) :
    ¬ (b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₂ ≠ b₃) := by
  revert b₁ b₂ b₃
  decide

/-- The clique number of `nikandishSubgraphH` is $3$. -/
theorem cliqueNum_nikandishSubgraphH : nikandishSubgraphH.cliqueNum = 3 := by
  rw [SimpleGraph.cliqueNum_congr nikandishSubgraphHIsoFin13]
  have : Finite (Fin 13) := inferInstance
  apply le_antisymm
  · obtain ⟨C, hC⟩ := nikandishFin13Graph.exists_isNClique_cliqueNum
    rw [← hC.card_eq]
    by_contra! hgt
    have hc0 : C.Nonempty := Finset.card_pos.mp (by omega)
    let x₀ := C.min' hc0
    have hx₀_C : x₀ ∈ C := Finset.min'_mem C hc0
    have hc1_card : 3 ≤ (C.erase x₀).card := by
      have := Finset.card_erase_add_one hx₀_C
      omega
    have hc1 : (C.erase x₀).Nonempty := Finset.card_pos.mp (by omega)
    let x₁ := (C.erase x₀).min' hc1
    have hx₁_C₁ : x₁ ∈ C.erase x₀ := Finset.min'_mem _ hc1
    have hc2_card : 2 ≤ ((C.erase x₀).erase x₁).card := by
      have := Finset.card_erase_add_one hx₁_C₁
      omega
    have hc2 : ((C.erase x₀).erase x₁).Nonempty := Finset.card_pos.mp (by omega)
    let x₂ := ((C.erase x₀).erase x₁).min' hc2
    have hx₂_C₂ : x₂ ∈ (C.erase x₀).erase x₁ := Finset.min'_mem _ hc2
    have hc3_card : 1 ≤ (((C.erase x₀).erase x₁).erase x₂).card := by
      have := Finset.card_erase_add_one hx₂_C₂
      omega
    have hc3 : (((C.erase x₀).erase x₁).erase x₂).Nonempty := Finset.card_pos.mp (by omega)
    let x₃ := (((C.erase x₀).erase x₁).erase x₂).min' hc3
    have hx₃_C₃ : x₃ ∈ ((C.erase x₀).erase x₁).erase x₂ := Finset.min'_mem _ hc3
    have hx₂_C₁ : x₂ ∈ C.erase x₀ := Finset.mem_of_mem_erase hx₂_C₂
    have hx₃_C₂ : x₃ ∈ (C.erase x₀).erase x₁ := Finset.mem_of_mem_erase hx₃_C₃
    have hx₃_C₁ : x₃ ∈ C.erase x₀ := Finset.mem_of_mem_erase hx₃_C₂
    have hx₁_C : x₁ ∈ C := Finset.mem_of_mem_erase hx₁_C₁
    have hx₂_C : x₂ ∈ C := Finset.mem_of_mem_erase hx₂_C₁
    have hx₃_C : x₃ ∈ C := Finset.mem_of_mem_erase hx₃_C₁
    have h01_ne : x₀ ≠ x₁ := (Finset.mem_erase.mp hx₁_C₁).1.symm
    have h02_ne : x₀ ≠ x₂ := (Finset.mem_erase.mp hx₂_C₁).1.symm
    have h03_ne : x₀ ≠ x₃ := (Finset.mem_erase.mp hx₃_C₁).1.symm
    have h12_ne : x₁ ≠ x₂ := (Finset.mem_erase.mp hx₂_C₂).1.symm
    have h13_ne : x₁ ≠ x₃ := (Finset.mem_erase.mp hx₃_C₂).1.symm
    have h23_ne : x₂ ≠ x₃ := (Finset.mem_erase.mp hx₃_C₃).1.symm
    have hadj01 := hC.isClique hx₀_C hx₁_C h01_ne
    have hadj02 := hC.isClique hx₀_C hx₂_C h02_ne
    have hadj03 := hC.isClique hx₀_C hx₃_C h03_ne
    have hadj12 := hC.isClique hx₁_C hx₂_C h12_ne
    have hadj13 := hC.isClique hx₁_C hx₃_C h13_ne
    have hadj23 := hC.isClique hx₂_C hx₃_C h23_ne
    by_cases hx₀ : x₀ = 0
    · rw [hx₀] at hadj01 hadj02 hadj03
      obtain ⟨r₁, hr₁⟩ := fin13_adj_zero_exists_nbZero hadj01
      obtain ⟨r₂, hr₂⟩ := fin13_adj_zero_exists_nbZero hadj02
      obtain ⟨r₃, hr₃⟩ := fin13_adj_zero_exists_nbZero hadj03
      rw [← hr₁] at hadj12 hadj13
      rw [← hr₂] at hadj12 hadj23
      rw [← hr₃] at hadj13 hadj23
      exact fin13_nbZero_no_triangle r₁ r₂ r₃ ⟨hadj12, hadj13, hadj23⟩
    · have hlt01 : x₀ < x₁ := lt_of_le_of_ne (Finset.min'_le C x₁ hx₁_C) h01_ne
      have hlt02 : x₀ < x₂ := lt_of_le_of_ne (Finset.min'_le C x₂ hx₂_C) h02_ne
      have hlt03 : x₀ < x₃ := lt_of_le_of_ne (Finset.min'_le C x₃ hx₃_C) h03_ne
      exact bool_no_three_pairwise_ne (fin13NbPosColor x₀ x₁)
        (fin13NbPosColor x₀ x₂) (fin13NbPosColor x₀ x₃)
        ⟨fin13NbPosColor_ne_of_adj hx₀ ⟨hlt01, hadj01⟩ ⟨hlt02, hadj02⟩ hadj12,
          fin13NbPosColor_ne_of_adj hx₀ ⟨hlt01, hadj01⟩ ⟨hlt03, hadj03⟩ hadj13,
          fin13NbPosColor_ne_of_adj hx₀ ⟨hlt02, hadj02⟩ ⟨hlt03, hadj03⟩ hadj23⟩
  · let tri : Finset (Fin 13) := {0, 2, 6}
    have hcard : tri.card = 3 := by decide
    have hclq : nikandishFin13Graph.IsClique (tri : Set (Fin 13)) := by
      intro x hx y hy hxy
      change x ∈ tri at hx
      change y ∈ tri at hy
      revert x y hx hy hxy
      decide
    exact hcard ▸ hclq.card_le_cliqueNum

private def fin13ColorFun (i : Fin 13) : Fin 5 :=
  if i = 0 ∨ i = 1 ∨ i = 4 ∨ i = 8 then 0
  else if i = 2 ∨ i = 3 ∨ i = 10 then 1
  else if i = 6 ∨ i = 9 ∨ i = 12 then 2
  else if i = 5 ∨ i = 7 then 3
  else 4

private lemma fin13ColorFun_valid :
    ∀ {i j : Fin 13}, nikandishFin13Graph.Adj i j → fin13ColorFun i ≠ fin13ColorFun j := by
  intro i j
  revert i j
  decide

private def fin13Weight (i : Fin 13) : ℕ :=
  if i = 0 ∨ i = 2 ∨ i = 5 ∨ i = 6 ∨ i = 9 ∨ i = 11 then 4
  else if i = 1 ∨ i = 3 ∨ i = 7 then 3
  else 1

private def fin13NnbVec (a : Fin 13) (r : Fin 6) : Fin 13 :=
  match a.1, r.1 with
  | 0, 0 => 1 | 0, 1 => 4 | 0, 2 => 5 | 0, 3 => 8 | 0, 4 => 9 | 0, _ => 12
  | 1, 0 => 3 | 1, 1 => 4 | 1, 2 => 7 | 1, 3 => 8 | 1, 4 => 11
  | 2, 0 => 3 | 2, 1 => 4 | 2, 2 => 5 | 2, 3 => 10 | 2, 4 => 11 | 2, _ => 12
  | 3, 0 => 4 | 3, 1 => 7 | 3, 2 => 9 | 3, 3 => 10
  | 4, 0 => 8 | 4, 1 => 9 | 4, 2 => 10 | 4, 3 => 11
  | 5, 0 => 7 | 5, 1 => 8 | 5, 2 => 10 | 5, 3 => 12
  | 6, 0 => 7 | 6, 1 => 8 | 6, 2 => 9 | 6, 3 => 10 | 6, 4 => 11 | 6, _ => 12
  | 7, 0 => 8 | 7, 1 => 10
  | 8, 0 => 10 | 8, 1 => 11
  | 9, 0 => 10 | 9, 1 => 12
  | 11, 0 => 12
  | _, _ => a

private def fin13NnbSlot (a x : Fin 13) : Fin 6 :=
  if fin13NnbVec a 0 = x then 0
  else if fin13NnbVec a 1 = x then 1
  else if fin13NnbVec a 2 = x then 2
  else if fin13NnbVec a 3 = x then 3
  else if fin13NnbVec a 4 = x then 4
  else 5

private lemma fin13NnbVec_slot {a x : Fin 13} (hlt : a < x)
    (hnadj : ¬ nikandishFin13Graph.Adj a x) :
    fin13NnbVec a (fin13NnbSlot a x) = x := by
  revert a x hlt hnadj
  decide

private lemma bool_toNat_le_one (b : Bool) : b.toNat ≤ 1 := by
  cases b <;> decide

private lemma bool_toNat_eq_one_iff (b : Bool) : b.toNat = 1 ↔ b = true := by
  cases b <;> decide

private def mask6HasBit (m : Fin 64) (r : Fin 6) : Bool :=
  ((m.1 / 2 ^ r.1) % 2) == 1

private def packBits6 (g : Fin 6 → Bool) : Fin 64 :=
  ⟨(g 0).toNat + 2 * (g 1).toNat + 4 * (g 2).toNat + 8 * (g 3).toNat +
    16 * (g 4).toNat + 32 * (g 5).toNat, by
    have := bool_toNat_le_one (g 0); have := bool_toNat_le_one (g 1)
    have := bool_toNat_le_one (g 2); have := bool_toNat_le_one (g 3)
    have := bool_toNat_le_one (g 4); have := bool_toNat_le_one (g 5)
    omega⟩

private lemma mask6HasBit_packBits6 (g : Fin 6 → Bool) (r : Fin 6) :
    mask6HasBit (packBits6 g) r = g r := by
  have := bool_toNat_le_one (g 0); have := bool_toNat_le_one (g 1)
  have := bool_toNat_le_one (g 2); have := bool_toNat_le_one (g 3)
  have := bool_toNat_le_one (g 4); have := bool_toNat_le_one (g 5)
  unfold mask6HasBit
  rw [Bool.eq_iff_iff, beq_iff_eq, ← bool_toNat_eq_one_iff]
  fin_cases r <;> dsimp [packBits6] <;> omega

private def nnbMaskValid (a : Fin 13) (m : Fin 64) : Bool :=
  decide (∀ r : Fin 6, mask6HasBit m r = true → fin13NnbVec a r ≠ a) &&
  decide (∀ r₁ r₂ : Fin 6, mask6HasBit m r₁ = true → mask6HasBit m r₂ = true →
    ¬ nikandishFin13Graph.Adj (fin13NnbVec a r₁) (fin13NnbVec a r₂))

private def nnbMaskWeight (a : Fin 13) (m : Fin 64) : ℕ :=
  ∑ r : Fin 6, if mask6HasBit m r = true then fin13Weight (fin13NnbVec a r) else 0

private lemma fin13_nnbMask_weight_le_nine (a : Fin 13) :
    ∀ m : Fin 64, nnbMaskValid a m = true → fin13Weight a + nnbMaskWeight a m ≤ 9 := by
  fin_cases a <;> decide

/-- The chromatic number of `nikandishSubgraphH` is $5$. -/
theorem chromaticNumber_nikandishSubgraphH : nikandishSubgraphH.chromaticNumber = 5 := by
  rw [SimpleGraph.chromaticNumber_congr nikandishSubgraphHIsoFin13]
  apply le_antisymm
  · exact SimpleGraph.Colorable.chromaticNumber_le
      ⟨SimpleGraph.Coloring.mk fin13ColorFun fin13ColorFun_valid⟩
  · refine le_chromaticNumber_of_indep_weight_le fin13Weight (k := 4) (M := 9) ?_ ?_
    · intro S hS
      rcases S.eq_empty_or_nonempty with rfl | hne
      · simp
      · let a := S.min' hne
        have ha_mem : a ∈ S := Finset.min'_mem S hne
        rw [← Finset.add_sum_erase S fin13Weight ha_mem]
        let g : Fin 6 → Bool := fun r ↦ decide (fin13NnbVec a r ∈ S.erase a)
        let m : Fin 64 := packBits6 g
        have hbit : ∀ r : Fin 6, mask6HasBit m r = true ↔ fin13NnbVec a r ∈ S.erase a := by
          intro r
          rw [mask6HasBit_packBits6 g r]
          simp [g]
        have hvalid : nnbMaskValid a m = true := by
          unfold nnbMaskValid
          rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
          refine ⟨fun r hr ↦ ?_, fun r₁ r₂ hr₁ hr₂ ↦ ?_⟩
          · exact (Finset.mem_erase.mp ((hbit r).mp hr)).1
          · have h1 := Finset.mem_of_mem_erase ((hbit r₁).mp hr₁)
            have h2 := Finset.mem_of_mem_erase ((hbit r₂).mp hr₂)
            rcases eq_or_ne (fin13NnbVec a r₁) (fin13NnbVec a r₂) with heq | hne_v
            · rw [heq]
              exact nikandishFin13Graph.loopless.irrefl _
            · exact hS h1 h2 hne_v
        have hsum_le : ∑ x ∈ S.erase a, fin13Weight x ≤ nnbMaskWeight a m := by
          have hinj :
              Set.InjOn (fin13NnbSlot a) ((S.erase a : Finset (Fin 13)) : Set (Fin 13)) := by
            intro x hx y hy hxy
            rcases Finset.mem_erase.mp hx with ⟨hxa, hxS⟩
            rcases Finset.mem_erase.mp hy with ⟨hya, hyS⟩
            have hx_eq := fin13NnbVec_slot (lt_of_le_of_ne (Finset.min'_le S x hxS) hxa.symm)
              (hS ha_mem hxS hxa.symm)
            have hy_eq := fin13NnbVec_slot (lt_of_le_of_ne (Finset.min'_le S y hyS) hya.symm)
              (hS ha_mem hyS hya.symm)
            calc x = fin13NnbVec a (fin13NnbSlot a x) := hx_eq.symm
              _ = fin13NnbVec a (fin13NnbSlot a y) := congrArg (fin13NnbVec a) hxy
              _ = y := hy_eq
          have himg_eq :
              ∑ x ∈ S.erase a, fin13Weight x =
                ∑ r ∈ (S.erase a).image (fin13NnbSlot a), fin13Weight (fin13NnbVec a r) := by
            rw [Finset.sum_image hinj]
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            rcases Finset.mem_erase.mp hx with ⟨hxa, hxS⟩
            rw [fin13NnbVec_slot (lt_of_le_of_ne (Finset.min'_le S x hxS) hxa.symm)
              (hS ha_mem hxS hxa.symm)]
          rw [himg_eq, nnbMaskWeight, ← Finset.sum_filter]
          refine Finset.sum_le_sum_of_subset fun r hr ↦ ?_
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ r, (hbit r).mpr ?_⟩
          obtain ⟨x, hxT, rfl⟩ := Finset.mem_image.mp hr
          rcases Finset.mem_erase.mp hxT with ⟨hxa, hxS⟩
          rwa [fin13NnbVec_slot (lt_of_le_of_ne (Finset.min'_le S x hxS) hxa.symm)
            (hS ha_mem hxS hxa.symm)]
        have h9 := fin13_nnbMask_weight_le_nine a m hvalid
        omega
    · decide

/-- Because $H$ embeds into the nonzero vector orthogonality graph $\Gamma_4$ with $\chi(H) = 5$,
the chromatic number of $\Gamma_4$ is at least $5$. -/
theorem five_le_chromaticNumber_vectorOrthogGraph_four :
    (5 : ℕ∞) ≤ (vectorOrthogGraph 4).chromaticNumber := by
  have h5 : nikandishFin13Graph.chromaticNumber = 5 := by
    rw [← SimpleGraph.chromaticNumber_congr nikandishSubgraphHIsoFin13,
      chromaticNumber_nikandishSubgraphH]
  rw [← h5]
  refine SimpleGraph.chromaticNumber_mono_of_hom
    ⟨fun i ↦ ⟨bitVec4 (nikandishFin13Val i), bitVec4_ne_zero (nikandishFin13Val_ne_zero i)⟩, ?_⟩
  intro i j hij
  rw [nikandishFin13Graph_adj] at hij
  rw [vectorOrthogGraph_adj]
  refine ⟨fun heq ↦ hij.1 ?_, hij.2⟩
  exact nikandishFin13Val_injective (bitVec4_injective (congrArg Subtype.val heq))

/-- Because $H$ is an induced subgraph of $\mathcal{O}_4^*$ with $\chi(H) = 5$, the chromatic
number of $\mathcal{O}_4^*$ is at least $5$. -/
theorem five_le_chromaticNumber_nonzeroSubspaceOrthogGraph_four :
    (5 : ℕ∞) ≤ (nonzeroSubspaceOrthogGraph 4).chromaticNumber :=
  five_le_chromaticNumber_vectorOrthogGraph_four.trans
    (chromaticNumber_vectorOrthogGraph_le 4)

end SubgraphH

end Papers.arxiv_2609_22769

end
