module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ton That Quoc Tan, "Independence
   Polynomials of graphs and degree of $h$-polynomials of edge ideals", arXiv:2602.12169v2,
   https://arxiv.org/abs/2602.12169. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12169.Elimination
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite

/-!
# Section 4.2 (Part 1): Multipartite Graphs, Bipartite Reduction, and Bipartite Examples

Formalizes the first part of Section 4.2 of `arXiv:2602.12169v2` on top of canonical
`SimpleGraph.subst`, `SimpleGraph.completeMultipartiteGraph`, `completeBipartiteGraph`,
`SimpleGraph.IsBipartite`, `IsStarGraph`, `SimpleGraph.IsLeaf`, and
`SimpleGraph.IsIsolated`.

## Source correspondence

`h-polynomialV5.tex:794-996`:
- `Lemma \ref{Zykov}` (`L797-804`): `independencePolynomial_subst_top`,
  `natDegree_hPoly_subst_top_eq_indepNum_iff`.
- Complete $q$-partite and bipartite `Theorem` & `Corollary` (`L808-822`):
  `natDegree_hPoly_completeMultipartiteGraph`, `indepNum_completeMultipartiteGraph`,
  `natDegree_hPoly_completeMultipartiteGraph_fin`, `aInvariant_completeMultipartiteGraph`,
  `natDegree_hPoly_completeBipartiteGraph`, `aInvariant_completeBipartiteGraph`.
- `Theorem \ref{bipartite}` (`L827-836`): `natDegree_hPoly_bipartite_eq_indepNum_iff_of_elim`,
  `natDegree_hPoly_bipartite_eq_indepNum_iff_of_elim_decomp` (generalized by dropping the unused
  connectivity assumption).
- Three bipartite TikZ `Example`s (`L839-995`): `bipartiteEx1`/`bipartiteEx1_properties`,
  `bipartiteEx2`/`bipartiteEx2_properties`, `bipartiteEx3`/`bipartiteEx3_properties`.
-/

public section

namespace Papers.arxiv_2602_12169

open SimpleGraph

/-! ### Zykov Sum -/

section ZykovSum

private def substTopInsertIso {ι : Type*} [DecidableEq ι] {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) (i₀ : ι) {s : Finset ι} (hi₀ : i₀ ∉ s) :
    ((⊤ : SimpleGraph (insert i₀ s : Finset ι)).subst (fun i ↦ G i.1)) ≃g
      (G i₀).join ((⊤ : SimpleGraph s).subst (fun i ↦ G i.1)) where
  toFun p :=
    if h : p.1.1 = i₀ then Sum.inl (h ▸ p.2)
    else Sum.inr ⟨⟨p.1.1, (Finset.mem_insert.mp p.1.2).resolve_left h⟩, p.2⟩
  invFun
    | Sum.inl w => ⟨⟨i₀, Finset.mem_insert_self i₀ s⟩, w⟩
    | Sum.inr ⟨⟨j, hj⟩, w⟩ => ⟨⟨j, Finset.mem_insert_of_mem hj⟩, w⟩
  left_inv := fun ⟨⟨j, hj⟩, w⟩ ↦ by
    by_cases h : j = i₀
    · subst j; simp
    · simp [h]
  right_inv
    | Sum.inl w => by simp
    | Sum.inr ⟨⟨j, hj⟩, w⟩ => by
      have hne : j ≠ i₀ := fun h ↦ hi₀ (h ▸ hj)
      simp [hne]
  map_rel_iff' := by
    rintro ⟨⟨j₁, hj₁⟩, w₁⟩ ⟨⟨j₂, hj₂⟩, w₂⟩
    by_cases h₁ : j₁ = i₀ <;> by_cases h₂ : j₂ = i₀
    · subst j₁; subst j₂
      simp [SimpleGraph.subst_adj]
    · subst j₁
      simp only [Equiv.coe_fn_mk, ↓reduceDIte, h₂, SimpleGraph.join_adj_inl_inr, true_iff,
        SimpleGraph.subst_adj, SimpleGraph.top_adj]
      exact Or.inr ⟨fun h ↦ h₂ (by cases h; rfl), fun h ↦ h₂ (by cases h; rfl)⟩
    · subst j₂
      simp only [Equiv.coe_fn_mk, ↓reduceDIte, h₁, SimpleGraph.join_adj_inr_inl, true_iff,
        SimpleGraph.subst_adj, SimpleGraph.top_adj]
      exact Or.inr ⟨fun h ↦ h₁ (by cases h; rfl), fun h ↦ h₁ (by cases h; rfl)⟩
    · simp only [Equiv.coe_fn_mk, h₁, h₂, ↓reduceDIte, SimpleGraph.join_adj_inr,
        SimpleGraph.subst_adj, SimpleGraph.top_adj]
      constructor
      · rintro (⟨h, hadj⟩ | ⟨hne, _⟩)
        · have hj : j₁ = j₂ := by cases h; rfl
          subst hj; exact Or.inl ⟨rfl, hadj⟩
        · exact Or.inr ⟨fun h ↦ hne (Subtype.ext (by cases h; rfl)),
            fun h ↦ hne (Subtype.ext (by cases h; rfl))⟩
      · rintro (⟨h, hadj⟩ | ⟨hne, _⟩)
        · have hj : j₁ = j₂ := by cases h; rfl
          subst hj; exact Or.inl ⟨rfl, hadj⟩
        · exact Or.inr ⟨fun h ↦ hne (Subtype.ext (by cases h; rfl)),
            fun h ↦ hne (Subtype.ext (by cases h; rfl))⟩

private def substTopUnivIso {ι : Type*} [Fintype ι] {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) :
    ((⊤ : SimpleGraph (Finset.univ : Finset ι)).subst (fun i ↦ G i.1)) ≃g
      (⊤ : SimpleGraph ι).subst G where
  toFun p := ⟨p.1.1, p.2⟩
  invFun p := ⟨⟨p.1, Finset.mem_univ p.1⟩, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    rintro ⟨⟨i₁, _⟩, w₁⟩ ⟨⟨i₂, _⟩, w₂⟩
    simp only [Equiv.coe_fn_mk, SimpleGraph.subst_adj, SimpleGraph.top_adj]
    constructor
    · rintro (⟨rfl, hadj⟩ | ⟨hne, _⟩)
      · exact Or.inl ⟨rfl, hadj⟩
      · exact Or.inr ⟨fun h ↦ hne (by cases h; rfl), fun h ↦ hne (by cases h; rfl)⟩
    · rintro (⟨h, hadj⟩ | ⟨hne, _⟩)
      · have hi : i₁ = i₂ := by cases h; rfl
        subst hi; exact Or.inl ⟨rfl, hadj⟩
      · exact Or.inr ⟨fun h ↦ hne (Subtype.ext h), fun h ↦ hne (Subtype.ext h)⟩

/-- Independence polynomial of a Zykov sum `(⊤ : SimpleGraph ι).subst G` over a nonempty finite
index type `ι`: `I(∑_i G_i, t) = ∑_i I(G_i, t) - (|ι| - 1)`. -/
theorem independencePolynomial_subst_top {ι : Type*} [Fintype ι] [Nonempty ι] {W : ι → Type*}
    [∀ i, Fintype (W i)] (G : ∀ i, SimpleGraph (W i)) :
    ((⊤ : SimpleGraph ι).subst G).independencePolynomial =
      (∑ i : ι, (G i).independencePolynomial) - ((Fintype.card ι : Polynomial ℤ) - 1) := by
  classical
  have hfin : ∀ s : Finset ι, s.Nonempty →
      ((⊤ : SimpleGraph s).subst (fun i ↦ G i.1)).independencePolynomial =
        (∑ i ∈ s, (G i).independencePolynomial) - ((s.card : Polynomial ℤ) - 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro hne; exact absurd hne Finset.not_nonempty_empty
    | @insert i₀ s hi₀ ih =>
      intro _
      by_cases hs : s = ∅
      · subst hs
        let s0 : Finset ι := insert i₀ ∅
        have hmem : ∀ i : ι, i ∈ s0 → i = i₀ := fun i hi ↦
          (Finset.mem_insert.mp hi).resolve_right (Finset.notMem_empty i)
        let e : ((⊤ : SimpleGraph s0).subst (fun i ↦ G i.1)) ≃g G i₀ :=
          { toFun := fun p ↦ (hmem p.1.1 p.1.2) ▸ p.2
            invFun := fun w ↦ ⟨⟨i₀, Finset.mem_insert_self i₀ ∅⟩, w⟩
            left_inv := fun ⟨⟨i, hi⟩, w⟩ ↦ by have h := hmem i hi; subst h; rfl
            right_inv := fun _ ↦ rfl
            map_rel_iff' := by
              rintro ⟨⟨i₁, hi₁⟩, w₁⟩ ⟨⟨i₂, hi₂⟩, w₂⟩
              have h₁ := hmem i₁ hi₁
              have h₂ := hmem i₂ hi₂
              subst h₁; subst h₂
              simp [SimpleGraph.subst_adj] }
        rw [e.independencePolynomial_eq]; simp
      · have hsne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs
        rw [(substTopInsertIso G i₀ hi₀).independencePolynomial_eq, independencePolynomial_join,
          ih hsne, Finset.sum_insert hi₀, Finset.card_insert_of_notMem hi₀]
        push_cast; ring
  rw [← (substTopUnivIso G).independencePolynomial_eq, hfin Finset.univ Finset.univ_nonempty,
    Finset.card_univ]

/-- For the Zykov sum `G = (⊤ : SimpleGraph ι).subst H` of a nonempty finite family `H`,
`deg h_{R/I(G)}(t) = α(G)` if and only if `∑ i, I(H i, -1) ≠ |ι| - 1`. -/
theorem natDegree_hPoly_subst_top_eq_indepNum_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    {W : ι → Type*} [∀ i, Fintype (W i)] (G : ∀ i, SimpleGraph (W i)) :
    (hPoly ((⊤ : SimpleGraph ι).subst G)).natDegree = ((⊤ : SimpleGraph ι).subst G).indepNum ↔
      (∑ i : ι, (G i).independencePolynomial.eval (-1)) ≠ (Fintype.card ι : ℤ) - 1 := by
  rw [natDegree_hPoly_eq_indepNum_iff, independencePolynomial_subst_top, Polynomial.eval_sub,
    ← Polynomial.coe_evalRingHom, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_sub,
    Polynomial.eval_natCast, Polynomial.eval_one, sub_ne_zero]

end ZykovSum

/-! ### Complete Multipartite and Complete Bipartite Graphs -/

section CompleteMultipartite

/-- The canonical complete multipartite graph `completeMultipartiteGraph V` is isomorphic to the
Zykov sum of edgeless graphs `(⊥ : SimpleGraph (V i))`. -/
def iso_completeMultipartiteGraph_subst_top {ι : Type*} (V : ι → Type*) :
    completeMultipartiteGraph V ≃g
      (⊤ : SimpleGraph ι).subst (fun i ↦ (⊥ : SimpleGraph (V i))) where
  toEquiv := Equiv.refl (Σ i : ι, V i)
  map_rel_iff' := by
    rintro ⟨i₁, v₁⟩ ⟨i₂, v₂⟩
    simp [SimpleGraph.subst_adj, SimpleGraph.completeMultipartiteGraph]

/-- Independence polynomial of a complete multipartite graph:
`I(K_{V_1, ..., V_q}, t) = ∑_i (1 + t)^{|V_i|} - (|ι| - 1)`. -/
theorem independencePolynomial_completeMultipartiteGraph {ι : Type*} [Fintype ι] [Nonempty ι]
    {V : ι → Type*} [∀ i, Fintype (V i)] :
    (completeMultipartiteGraph V).independencePolynomial =
      (∑ i : ι, (1 + Polynomial.X) ^ Fintype.card (V i)) -
        ((Fintype.card ι : Polynomial ℤ) - 1) := by
  rw [(iso_completeMultipartiteGraph_subst_top V).independencePolynomial_eq,
    independencePolynomial_subst_top]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ independencePolynomial_bot

/-- Evaluation of `I(completeMultipartiteGraph V, -1)` equals `1 - |ι|` when every part is
nonempty. -/
theorem independencePolynomial_completeMultipartiteGraph_eval_neg_one {ι : Type*} [Fintype ι]
    [Nonempty ι] {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] :
    (completeMultipartiteGraph V).independencePolynomial.eval (-1) =
      1 - (Fintype.card ι : ℤ) := by
  rw [independencePolynomial_completeMultipartiteGraph, Polynomial.eval_sub,
    ← Polynomial.coe_evalRingHom, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_sub,
    Polynomial.eval_natCast, Polynomial.eval_one]
  have hsum : ∑ i : ι, ((1 + Polynomial.X : Polynomial ℤ) ^ Fintype.card (V i)).eval (-1) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [Fintype.card_ne_zero (α := V i)]
  rw [hsum]; ring

/-- For any complete `q`-partite graph with `q ≥ 2` (`[Nontrivial ι]`) and nonempty parts,
`deg h_{R/I(K)} = α(K)`. -/
theorem natDegree_hPoly_completeMultipartiteGraph {ι : Type*} [Finite ι] [Nontrivial ι]
    {V : ι → Type*} [∀ i, Finite (V i)] [∀ i, Nonempty (V i)] :
    (hPoly (completeMultipartiteGraph V)).natDegree = (completeMultipartiteGraph V).indepNum := by
  let : Fintype ι := Fintype.ofFinite ι
  let : ∀ i, Fintype (V i) := fun i ↦ Fintype.ofFinite (V i)
  rw [natDegree_hPoly_eq_indepNum_iff,
    independencePolynomial_completeMultipartiteGraph_eval_neg_one]
  have h2 : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  omega

/-- For any complete `q`-partite graph with `q ≥ 2` and nonempty parts, `a(R/I(K)) = 0`. -/
theorem aInvariant_completeMultipartiteGraph {ι : Type*} [Finite ι] [Nontrivial ι]
    {V : ι → Type*} [∀ i, Finite (V i)] [∀ i, Nonempty (V i)] :
    aInvariant (completeMultipartiteGraph V) = 0 := by
  rw [aInvariant_def, natDegree_hPoly_completeMultipartiteGraph, sub_self]

/-- The independence number of `completeMultipartiteGraph (fun i : Fin q ↦ Fin (m i))` with
nonincreasing part sizes `m 0 ≥ m 1 ≥ ... ≥ m (q - 1)` equals `m 0`. -/
theorem indepNum_completeMultipartiteGraph {q : ℕ} (hq : 1 ≤ q) (m : Fin q → ℕ)
    (hmono : ∀ i j : Fin q, i ≤ j → m j ≤ m i) :
    (completeMultipartiteGraph (fun i : Fin q ↦ Fin (m i))).indepNum = m ⟨0, hq⟩ := by
  classical
  let G := completeMultipartiteGraph (fun i : Fin q ↦ Fin (m i))
  have hle : G.indepNum ≤ m ⟨0, hq⟩ := by
    obtain ⟨I, hI_ind, hI_card⟩ := G.exists_isNIndepSet_indepNum
    rw [← hI_card]
    by_cases hne : I.Nonempty
    · obtain ⟨⟨i₀, v₀⟩, hv₀⟩ := hne
      let fiber : Finset (Σ i : Fin q, Fin (m i)) :=
        Finset.univ.image fun v : Fin (m i₀) ↦ (⟨i₀, v⟩ : Σ i : Fin q, Fin (m i))
      have hsub : I ⊆ fiber := by
        intro ⟨i, v⟩ hiv
        have hi : i = i₀ := by
          by_contra hne_i
          exact hI_ind hiv hv₀ (fun h ↦ hne_i (congrArg Sigma.fst h)) hne_i
        subst hi
        exact Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩
      have hcard_le : I.card ≤ fiber.card := Finset.card_le_card hsub
      have hfiber_card : fiber.card = m i₀ := by
        rw [Finset.card_image_of_injective _ (fun a b h ↦ by simpa using h),
          Finset.card_univ, Fintype.card_fin]
      have hm_le : m i₀ ≤ m ⟨0, hq⟩ := hmono ⟨0, hq⟩ i₀ (Nat.zero_le i₀.1)
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [hne]
  have hge : m ⟨0, hq⟩ ≤ G.indepNum := by
    let I0 : Finset (Σ i : Fin q, Fin (m i)) :=
      Finset.univ.image fun v : Fin (m ⟨0, hq⟩) ↦ (⟨⟨0, hq⟩, v⟩ : Σ i : Fin q, Fin (m i))
    have hI0_ind : G.IsIndepSet (I0 : Set (Σ i : Fin q, Fin (m i))) := by
      intro x hx y hy _ hadj
      simp only [Finset.mem_coe, I0, Finset.mem_image, Finset.mem_univ, true_and] at hx hy
      obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact hadj rfl
    have hI0_card : I0.card = m ⟨0, hq⟩ := by
      rw [Finset.card_image_of_injective _ (fun a b h ↦ by simpa using h),
        Finset.card_univ, Fintype.card_fin]
    have h := SimpleGraph.IsIndepSet.card_le_indepNum hI0_ind
    omega
  exact le_antisymm hle hge

/-- For `G = K_{m_1, ..., m_q}` with `q ≥ 2` and `m_1 ≥ m_2 ≥ ... ≥ m_q ≥ 1`,
`deg h_{R/I(G)}(t) = m_1`. -/
theorem natDegree_hPoly_completeMultipartiteGraph_fin {q : ℕ} (hq : 2 ≤ q) (m : Fin q → ℕ)
    (hmono : ∀ i j : Fin q, i ≤ j → m j ≤ m i) (hpos : ∀ i : Fin q, 1 ≤ m i) :
    (hPoly (completeMultipartiteGraph (fun i : Fin q ↦ Fin (m i)))).natDegree =
      m ⟨0, by omega⟩ := by
  have : Nontrivial (Fin q) := Fin.nontrivial_iff_two_le.mpr hq
  have : ∀ i : Fin q, Nonempty (Fin (m i)) := fun i ↦ ⟨⟨0, hpos i⟩⟩
  rw [natDegree_hPoly_completeMultipartiteGraph,
    indepNum_completeMultipartiteGraph (by omega) m hmono]

/-- Canonical isomorphism `completeBipartiteGraph A B ≃g (⊥ : SimpleGraph A).join (⊥)`. -/
def iso_completeBipartiteGraph_join (A B : Type*) :
    completeBipartiteGraph A B ≃g (⊥ : SimpleGraph A).join (⊥ : SimpleGraph B) where
  toEquiv := Equiv.refl (A ⊕ B)
  map_rel_iff' := by rintro (a₁ | b₁) (a₂ | b₂) <;> simp [completeBipartiteGraph]

/-- Independence polynomial of `completeBipartiteGraph A B`:
`I(K_{A, B}, t) = (1 + t)^{|A|} + (1 + t)^{|B|} - 1`. -/
theorem independencePolynomial_completeBipartiteGraph {A B : Type*} [Fintype A] [Fintype B] :
    (completeBipartiteGraph A B).independencePolynomial =
      (1 + Polynomial.X) ^ Fintype.card A + (1 + Polynomial.X) ^ Fintype.card B - 1 := by
  rw [(iso_completeBipartiteGraph_join A B).independencePolynomial_eq, independencePolynomial_join,
    independencePolynomial_bot, independencePolynomial_bot]

/-- Evaluation `I(completeBipartiteGraph A B, -1) = -1` for nonempty finite `A, B`. -/
theorem independencePolynomial_completeBipartiteGraph_eval_neg_one {A B : Type*} [Fintype A]
    [Fintype B] [Nonempty A] [Nonempty B] :
    (completeBipartiteGraph A B).independencePolynomial.eval (-1) = -1 := by
  rw [independencePolynomial_completeBipartiteGraph]
  simp [Fintype.card_ne_zero (α := A), Fintype.card_ne_zero (α := B)]

/-- The independence number of `completeBipartiteGraph A B` is `max |A| |B|`. -/
theorem indepNum_completeBipartiteGraph {A B : Type*} [Fintype A] [Fintype B] :
    (completeBipartiteGraph A B).indepNum = max (Fintype.card A) (Fintype.card B) := by
  classical
  let G := completeBipartiteGraph A B
  have hle : G.indepNum ≤ max (Fintype.card A) (Fintype.card B) := by
    obtain ⟨I, hI_ind, hI_card⟩ := G.exists_isNIndepSet_indepNum
    rw [← hI_card]
    by_cases hL : ∃ a : A, Sum.inl a ∈ I
    · obtain ⟨a₀, ha₀⟩ := hL
      have hsub : I ⊆ Finset.univ.image Sum.inl := by
        intro x hx
        rcases x with a | b
        · exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
        · exact absurd (by simp [G, completeBipartiteGraph]) (hI_ind ha₀ hx (by simp))
      calc I.card ≤ (Finset.univ.image (Sum.inl : A → A ⊕ B)).card := Finset.card_le_card hsub
        _ = Fintype.card A := by
          rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ]
        _ ≤ max (Fintype.card A) (Fintype.card B) := le_max_left _ _
    · push Not at hL
      have hsub : I ⊆ Finset.univ.image Sum.inr := by
        intro x hx
        rcases x with a | b
        · exact absurd hx (hL a)
        · exact Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩
      calc I.card ≤ (Finset.univ.image (Sum.inr : B → A ⊕ B)).card := Finset.card_le_card hsub
        _ = Fintype.card B := by
          rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ]
        _ ≤ max (Fintype.card A) (Fintype.card B) := le_max_right _ _
  have hgeA : Fintype.card A ≤ G.indepNum := by
    let IA : Finset (A ⊕ B) := Finset.univ.image Sum.inl
    have hIA : G.IsIndepSet (IA : Set (A ⊕ B)) := by
      intro x hx y hy _ hadj
      simp only [Finset.mem_coe, IA, Finset.mem_image, Finset.mem_univ, true_and] at hx hy
      obtain ⟨_, rfl⟩ := hx; obtain ⟨_, rfl⟩ := hy; simp [G, completeBipartiteGraph] at hadj
    have hc : IA.card = Fintype.card A := by
      rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ]
    exact hc ▸ SimpleGraph.IsIndepSet.card_le_indepNum hIA
  have hgeB : Fintype.card B ≤ G.indepNum := by
    let IB : Finset (A ⊕ B) := Finset.univ.image Sum.inr
    have hIB : G.IsIndepSet (IB : Set (A ⊕ B)) := by
      intro x hx y hy _ hadj
      simp only [Finset.mem_coe, IB, Finset.mem_image, Finset.mem_univ, true_and] at hx hy
      obtain ⟨_, rfl⟩ := hx; obtain ⟨_, rfl⟩ := hy; simp [G, completeBipartiteGraph] at hadj
    have hc : IB.card = Fintype.card B := by
      rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ]
    exact hc ▸ SimpleGraph.IsIndepSet.card_le_indepNum hIB
  exact le_antisymm hle (max_le hgeA hgeB)

/-- For nonempty finite `A` and `B`, `deg h_{R/I(K_{A,B})} = α(K_{A,B})`. -/
theorem natDegree_hPoly_completeBipartiteGraph_eq_indepNum {A B : Type*} [Finite A] [Finite B]
    [Nonempty A] [Nonempty B] :
    (hPoly (completeBipartiteGraph A B)).natDegree = (completeBipartiteGraph A B).indepNum := by
  let : Fintype A := Fintype.ofFinite A
  let : Fintype B := Fintype.ofFinite B
  rw [natDegree_hPoly_eq_indepNum_iff,
    independencePolynomial_completeBipartiteGraph_eval_neg_one]
  norm_num

/-- If `|A| ≥ |B| ≥ 1`, then `deg h_{R/I(K_{A,B})} = |A|`. -/
theorem natDegree_hPoly_completeBipartiteGraph {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (h : Fintype.card B ≤ Fintype.card A) :
    (hPoly (completeBipartiteGraph A B)).natDegree = Fintype.card A := by
  rw [natDegree_hPoly_completeBipartiteGraph_eq_indepNum, indepNum_completeBipartiteGraph,
    max_eq_left h]

/-- For nonempty finite `A` and `B`, `a(R/I(K_{A,B})) = 0`. -/
theorem aInvariant_completeBipartiteGraph {A B : Type*} [Finite A] [Finite B]
    [Nonempty A] [Nonempty B] :
    aInvariant (completeBipartiteGraph A B) = 0 := by
  rw [aInvariant_def, natDegree_hPoly_completeBipartiteGraph_eq_indepNum, sub_self]

end CompleteMultipartite

/-! ### Bipartite Preservation and Elimination Reduction -/

section BipartiteElimination

/-- Pulling back a bipartition along any map preserves `IsBipartiteWith`. -/
lemma isBipartiteWith_comap {V W : Type*} {G : SimpleGraph W} {s t : Set W}
    (h : G.IsBipartiteWith s t) (f : V → W) :
    (G.comap f).IsBipartiteWith (f ⁻¹' s) (f ⁻¹' t) where
  disjoint := h.disjoint.preimage f
  mem_of_adj _ _ hadj := h.mem_of_adj hadj

/-- Every induced subgraph of a bipartite graph is bipartite. -/
lemma isBipartite_induce {V : Type*} {G : SimpleGraph V} (h : G.IsBipartite) (A : Set V) :
    (G.induce A).IsBipartite := by
  obtain ⟨s, t, hst⟩ := h.exists_isBipartiteWith
  exact (isBipartiteWith_comap hst Subtype.val).isBipartite

/-- Deleting vertices from a bipartite graph preserves bipartiteness. -/
lemma isBipartite_deleteVertices {V : Type*} {G : SimpleGraph V} (h : G.IsBipartite) (S : Set V) :
    (deleteVertices G S).IsBipartite := by
  rw [deleteVertices_def]; exact isBipartite_induce h _

/-- Every connected component of a bipartite graph is bipartite. -/
lemma isBipartite_connectedComponent {V : Type*} {G : SimpleGraph V} (h : G.IsBipartite)
    (c : G.ConnectedComponent) : c.toSimpleGraph.IsBipartite :=
  isBipartite_induce h c.supp

/-- Every stage `elimGraph G k` of a bipartite graph is bipartite. -/
lemma isBipartite_elimGraph {V : Type*} [Fintype V] {G : SimpleGraph V} (h : G.IsBipartite)
    (k : ℕ) : (elimGraph G k).IsBipartite :=
  isBipartite_induce h _

/-- Canonical elimination-process form for bipartite graphs: if `G` is a finite bipartite graph
whose elimination process never hits a bad leaf configuration, then at the stabilized stage `m`,
every connected component is bipartite and `deg h_{R/I(G)}(t) = α(G)` iff `I(c, -1) ≠ 0` for
every minimum-degree-`≥ 2` component `c`. -/
theorem natDegree_hPoly_bipartite_eq_indepNum_iff_of_elim {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hbip : G.IsBipartite)
    (hno_bad : ∀ k : ℕ, ¬ HasBadLeafConfig (elimGraph G k)) :
    ∃ m : ℕ, elimVerts G (m + 1) = elimVerts G m ∧
      (∀ c : (elimGraph G m).ConnectedComponent, c.toSimpleGraph.IsBipartite) ∧
      ((hPoly G).natDegree = G.indepNum ↔
        ∀ c : (elimGraph G m).ConnectedComponent,
          (∀ x : c, 2 ≤ (c.toSimpleGraph.neighborSet x).ncard) →
            ∀ [Fintype c], c.toSimpleGraph.independencePolynomial.eval (-1) ≠ 0) := by
  obtain ⟨m, hm_stab, hiff⟩ := natDegree_hPoly_eq_indepNum_iff_of_elim G hno_bad
  exact ⟨m, hm_stab, fun c ↦ isBipartite_connectedComponent (isBipartite_elimGraph hbip m) c, hiff⟩

/-- Explicit decomposition form for bipartite graphs: if `G` is a finite bipartite graph whose
elimination stage `G^{(m)}` decomposes into nontrivial stars `S_i` and graphs `H_j`, then every
`H_j` is bipartite and `deg h_{R/I(G)}(t) = α(G)` iff `I(H_j, -1) ≠ 0` for all `j`. -/
theorem natDegree_hPoly_bipartite_eq_indepNum_iff_of_elim_decomp {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hbip : G.IsBipartite)
    {m : ℕ} {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    {VS : ι₁ → Type*} {VG : ι₂ → Type*} [∀ i, Finite (VS i)] [∀ j, Fintype (VG j)]
    (S : ∀ i, SimpleGraph (VS i)) (H : ∀ j, SimpleGraph (VG j))
    (hS_star : ∀ i, IsStarGraph (S i)) (hS_nt : ∀ i, Nontrivial (VS i))
    (e : elimGraph G m ≃g SimpleGraph.disjointUnion S ⊕g SimpleGraph.disjointUnion H) :
    (∀ j : ι₂, (H j).IsBipartite) ∧
      ((hPoly G).natDegree = G.indepNum ↔
        ∀ j : ι₂, (H j).independencePolynomial.eval (-1) ≠ 0) := by
  refine ⟨fun j ↦ ?_, natDegree_hPoly_eq_indepNum_iff_of_elim_decomp G S H hS_star hS_nt e⟩
  obtain ⟨s, t, hst⟩ := (isBipartite_elimGraph hbip m).exists_isBipartiteWith
  let f : VG j → elimVerts G m := fun x ↦ e.symm (Sum.inr ⟨j, x⟩)
  have hcomap : H j = (elimGraph G m).comap f := by
    ext x y
    change (H j).Adj x y ↔ (elimGraph G m).Adj (e.symm (Sum.inr ⟨j, x⟩)) (e.symm (Sum.inr ⟨j, y⟩))
    rw [e.symm.map_adj_iff]
    simp [SimpleGraph.disjointUnion_adj]
  rw [hcomap]
  exact (isBipartiteWith_comap hst f).isBipartite

end BipartiteElimination

/-! ### Concrete Bipartite Graph Examples -/

section BipartiteExamples

private lemma indepNum_le_of_clique_cover {V : Type*}
    (G : SimpleGraph V) (P : Finset (Finset V))
    (hcov : ∀ v : V, ∃ s ∈ P, v ∈ s) (hclique : ∀ s ∈ P, G.IsClique (s : Set V)) :
    G.indepNum ≤ P.card := by
  classical
  obtain ⟨I, hI_ind, hI_card⟩ := G.exists_isNIndepSet_indepNum
  rw [← hI_card]
  have hsub : I ⊆ P.biUnion (fun s ↦ I ∩ s) := fun v hv ↦ by
    obtain ⟨s, hs, hvs⟩ := hcov v
    exact Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_inter.mpr ⟨hv, hvs⟩⟩
  calc I.card ≤ (P.biUnion (fun s ↦ I ∩ s)).card := Finset.card_le_card hsub
    _ ≤ ∑ s ∈ P, (I ∩ s).card := Finset.card_biUnion_le
    _ ≤ ∑ _s ∈ P, 1 := Finset.sum_le_sum fun s hs ↦ Finset.card_le_one.mpr fun a ha b hb ↦ by
      by_contra hne
      exact hI_ind (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp hb).1 hne
        (hclique s hs (Finset.mem_inter.mp ha).2 (Finset.mem_inter.mp hb).2 hne)
    _ = P.card := by simp

private lemma connected_of_reachable_from {V : Type*} [Nonempty V] {G : SimpleGraph V}
    (r : V) (hr : ∀ v : V, G.Reachable r v) : G.Connected :=
  SimpleGraph.Connected.mk fun u v ↦ (hr u).symm.trans (hr v)

private lemma edist_eq_two_of_path2 {V : Type*} {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hne : a ≠ c) (hnadj : ¬ G.Adj a c) :
    G.edist a c = 2 := by
  refine le_antisymm ?_ ?_
  · let w : G.Walk a c := Walk.cons hab (Walk.cons hbc Walk.nil)
    exact le_trans (G.edist_le w) (by simp [w])
  · rw [← one_add_one_eq_two, ENat.add_one_le_iff (by simp)]
    have h1 : G.edist a c ≠ 1 := by simp [hnadj]
    exact lt_of_le_of_ne (Order.one_le_iff_pos.mpr (edist_pos_of_ne hne)) (Ne.symm h1)

private lemma isClique_pair_of_adj {V : Type*} [DecidableEq V] {G : SimpleGraph V} {a b : V}
    (hab : G.Adj a b) : G.IsClique (({a, b} : Finset V) : Set V) := by
  intro x hx y hy hxy
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hxy
  · exact hab
  · exact hab.symm
  · exact absurd rfl hxy

private lemma isClique_singleton {V : Type*} {G : SimpleGraph V} (a : V) :
    G.IsClique (({a} : Finset V) : Set V) := by
  intro x hx y hy hxy
  simp only [Finset.mem_coe, Finset.mem_singleton] at hx hy
  exact absurd (hx.trans hy.symm) hxy

private def bipartiteEx1Rel (a b : Fin 19) : Bool :=
  (a == 0 && b == 10) || (a == 1 && (b == 10 || b == 11)) ||
  (a == 2 && b == 11) || (a == 3 && b == 11) ||
  (a == 4 && (b == 11 || b == 12 || b == 13 || b == 15 || b == 17)) ||
  (a == 5 && (b == 13 || b == 14)) || (a == 6 && (b == 13 || b == 14)) ||
  (a == 7 && (b == 15 || b == 16)) || (a == 8 && (b == 16 || b == 17)) ||
  (a == 9 && (b == 16 || b == 17 || b == 18))

/-- Concrete 19-vertex connected bipartite graph with `u_1, ..., u_{10}` indexed by `0..9` and
`v_1, ..., v_9` indexed by `10..18`. -/
def bipartiteEx1 : SimpleGraph (Fin 19) :=
  SimpleGraph.fromRel fun a b ↦ bipartiteEx1Rel a b = true

private instance : DecidableRel bipartiteEx1.Adj := by
  dsimp only [bipartiteEx1]; infer_instance

/-- Properties of `bipartiteEx1`: connected, bipartite, `u_4 = 3` and `v_3 = 12` are leaves at
distance `3`, `deg h < α`, and `α = 11`. -/
theorem bipartiteEx1_properties :
    bipartiteEx1.Connected ∧ bipartiteEx1.IsBipartite ∧
      bipartiteEx1.IsLeaf 3 ∧ bipartiteEx1.IsLeaf 12 ∧ bipartiteEx1.dist 3 12 = 3 ∧
      (hPoly bipartiteEx1).natDegree < bipartiteEx1.indepNum ∧
      bipartiteEx1.indepNum = 11 := by
  have hconn : bipartiteEx1.Connected := by
    refine connected_of_reachable_from (4 : Fin 19) fun v ↦ ?_
    have h4_11 : bipartiteEx1.Reachable 4 11 := Adj.reachable (by decide)
    have h4_1 : bipartiteEx1.Reachable 4 1 := h4_11.trans (Adj.reachable (by decide))
    have h4_10 : bipartiteEx1.Reachable 4 10 := h4_1.trans (Adj.reachable (by decide))
    have h4_13 : bipartiteEx1.Reachable 4 13 := Adj.reachable (by decide)
    have h4_5 : bipartiteEx1.Reachable 4 5 := h4_13.trans (Adj.reachable (by decide))
    have h4_15 : bipartiteEx1.Reachable 4 15 := Adj.reachable (by decide)
    have h4_7 : bipartiteEx1.Reachable 4 7 := h4_15.trans (Adj.reachable (by decide))
    have h4_16 : bipartiteEx1.Reachable 4 16 := h4_7.trans (Adj.reachable (by decide))
    have h4_9 : bipartiteEx1.Reachable 4 9 := h4_16.trans (Adj.reachable (by decide))
    fin_cases v
    · exact h4_10.trans (Adj.reachable (by decide))
    · exact h4_1
    · exact h4_11.trans (Adj.reachable (by decide))
    · exact h4_11.trans (Adj.reachable (by decide))
    · exact Reachable.refl _
    · exact h4_5
    · exact h4_13.trans (Adj.reachable (by decide))
    · exact h4_7
    · exact h4_16.trans (Adj.reachable (by decide))
    · exact h4_9
    · exact h4_10
    · exact h4_11
    · exact Adj.reachable (by decide)
    · exact h4_13
    · exact h4_5.trans (Adj.reachable (by decide))
    · exact h4_15
    · exact h4_16
    · exact Adj.reachable (by decide)
    · exact h4_9.trans (Adj.reachable (by decide))
  have hbip : bipartiteEx1.IsBipartite := by
    refine SimpleGraph.IsBipartiteWith.isBipartite
      (s := {x : Fin 19 | x.1 < 10}) (t := {x : Fin 19 | 10 ≤ x.1}) ⟨?_, ?_⟩
    · rw [Set.disjoint_left]; intro x hx1 hx2; change x.1 < 10 at hx1; change 10 ≤ x.1 at hx2; omega
    · exact by decide
  have hleaf3 : bipartiteEx1.IsLeaf 3 := by
    rw [SimpleGraph.isLeaf_def]
    exact ⟨11, by decide, fun w hw ↦ (by decide : ∀ w, bipartiteEx1.Adj 3 w → w = 11) w hw⟩
  have hleaf12 : bipartiteEx1.IsLeaf 12 := by
    rw [SimpleGraph.isLeaf_def]
    exact ⟨4, by decide, fun w hw ↦ (by decide : ∀ w, bipartiteEx1.Adj 12 w → w = 4) w hw⟩
  have hdist : bipartiteEx1.dist 3 12 = 3 := by
    let wWalk : bipartiteEx1.Walk 3 12 :=
      Walk.cons (by decide : bipartiteEx1.Adj 3 11)
        (Walk.cons (by decide : bipartiteEx1.Adj 11 4)
          (Walk.cons (by decide : bipartiteEx1.Adj 4 12) Walk.nil))
    have hle : bipartiteEx1.dist 3 12 ≤ 3 := dist_le wWalk
    have hreach : bipartiteEx1.Reachable 3 12 := wWalk.reachable
    have hne0 : bipartiteEx1.dist 3 12 ≠ 0 := by rw [ne_eq, hreach.dist_eq_zero_iff]; decide
    have hne1 : bipartiteEx1.dist 3 12 ≠ 1 := by rw [ne_eq, dist_eq_one_iff_adj]; decide
    have hne2 : bipartiteEx1.dist 3 12 ≠ 2 := by
      intro h2
      have hed2 : bipartiteEx1.edist 3 12 = 2 := by rw [← hreach.coe_dist_eq_edist, h2]; simp
      obtain ⟨m, hm1, hm2⟩ := (edist_eq_two_iff.mp hed2).2.2
      exact (by decide : ∀ m, ¬ (bipartiteEx1.Adj 3 m ∧ bipartiteEx1.Adj m 12)) m ⟨hm1, hm2.symm⟩
    omega
  have hind : bipartiteEx1.indepNum = 11 := by
    have hge : 11 ≤ bipartiteEx1.indepNum := by
      let I : Finset (Fin 19) := {0, 1, 2, 3, 5, 6, 12, 15, 16, 17, 18}
      have hI : bipartiteEx1.IsIndepSet (I : Set (Fin 19)) := by
        intro x hx y hy hxy hadj
        exact (by decide : ∀ x ∈ I, ∀ y ∈ I, ¬ bipartiteEx1.Adj x y) x hx y hy hadj
      exact (by decide : I.card = 11) ▸ SimpleGraph.IsIndepSet.card_le_indepNum hI
    have hle : bipartiteEx1.indepNum ≤ 11 := by
      let P : Finset (Finset (Fin 19)) :=
        {{0, 10}, {3, 11}, {4, 12}, {5, 13}, {6, 14}, {7, 15}, {8, 16}, {9, 18}, {1}, {2}, {17}}
      have hcov : ∀ v : Fin 19, ∃ s ∈ P, v ∈ s := by decide
      have hcl : ∀ s ∈ P, bipartiteEx1.IsClique (s : Set (Fin 19)) := by
        intro s hs
        simp only [P, Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact isClique_pair_of_adj (by decide) | exact isClique_singleton _
      exact (indepNum_le_of_clique_cover bipartiteEx1 P hcov hcl).trans_eq (by decide)
    exact le_antisymm hle hge
  exact ⟨hconn, hbip, hleaf3, hleaf12, hdist,
    natDegree_hPoly_lt_indepNum_of_leaves_dist_three hleaf3 hleaf12 hdist, hind⟩

private def bipartiteEx2Rel (a b : Fin 11) : Bool :=
  (a == 0 && (b == 6 || b == 7 || b == 8)) ||
  (a == 1 && (b == 8 || b == 9)) ||
  (a == 2 && (b == 9 || b == 10)) ||
  (a == 3 && b == 6) || (a == 4 && b == 7) || (a == 5 && b == 8)

/-- Concrete 11-vertex connected bipartite graph with `u_1, ..., u_6` indexed by `0..5` and
`v_1, ..., v_5` indexed by `6..10`. -/
def bipartiteEx2 : SimpleGraph (Fin 11) :=
  SimpleGraph.fromRel fun a b ↦ bipartiteEx2Rel a b = true

private instance : DecidableRel bipartiteEx2.Adj := by
  dsimp only [bipartiteEx2]; infer_instance

private def bipartiteEx2AfterIso :
    deleteVertices bipartiteEx2 (({0, 1, 9} : Finset (Fin 11)) : Set (Fin 11)) ≃g
      SimpleGraph.disjointUnion (fun _ : Fin 4 ↦ SimpleGraph.starGraph (0 : Fin 2)) where
  toFun x := match x.1 with
    | 6 => ⟨0, 0⟩ | 3 => ⟨0, 1⟩ | 7 => ⟨1, 0⟩ | 4 => ⟨1, 1⟩
    | 8 => ⟨2, 0⟩ | 5 => ⟨2, 1⟩ | 2 => ⟨3, 0⟩ | _ => ⟨3, 1⟩
  invFun
    | ⟨0, 0⟩ => ⟨6, by decide⟩ | ⟨0, 1⟩ => ⟨3, by decide⟩
    | ⟨1, 0⟩ => ⟨7, by decide⟩ | ⟨1, 1⟩ => ⟨4, by decide⟩
    | ⟨2, 0⟩ => ⟨8, by decide⟩ | ⟨2, 1⟩ => ⟨5, by decide⟩
    | ⟨3, 0⟩ => ⟨2, by decide⟩ | ⟨3, 1⟩ => ⟨10, by decide⟩
  left_inv := fun ⟨x, hx⟩ ↦ by fin_cases x <;> first | exact absurd (by decide) hx | rfl
  right_inv := fun ⟨i, j⟩ ↦ by fin_cases i <;> fin_cases j <;> rfl
  map_rel_iff' {x y} := by
    rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
    have hdu : ∀ a b : Σ _ : Fin 4, Fin 2,
        (SimpleGraph.disjointUnion (fun _ : Fin 4 ↦ SimpleGraph.starGraph (0 : Fin 2))).Adj a b ↔
          a.1 = b.1 ∧ a.2 ≠ b.2 := by
      rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      rw [SimpleGraph.disjointUnion_adj]
      constructor
      · rintro ⟨h, hadj⟩; cases h; exact ⟨rfl, hadj.ne⟩
      · rintro ⟨h, hne⟩; cases h; refine ⟨rfl, SimpleGraph.starGraph_adj.mpr ⟨hne, ?_⟩⟩
        fin_cases j₁ <;> fin_cases j₂ <;> simp_all
    rw [deleteVertices_adj]
    dsimp only [Equiv.coe_fn_mk]
    rw [hdu]
    fin_cases x <;> fin_cases y <;>
      first | exact absurd (by decide) hx | exact absurd (by decide) hy | decide

/-- Properties of `bipartiteEx2`: connected, bipartite, `u_1 = 0, u_2 = 1, v_4 = 9` are
elimination vertices, deleting them yields four `K_2` stars, `deg h = α`, and `α = 6`. -/
theorem bipartiteEx2_properties :
    bipartiteEx2.Connected ∧ bipartiteEx2.IsBipartite ∧
      IsElimVertex bipartiteEx2 0 ∧ IsElimVertex bipartiteEx2 1 ∧ IsElimVertex bipartiteEx2 9 ∧
      (hPoly bipartiteEx2).natDegree = bipartiteEx2.indepNum ∧
      bipartiteEx2.indepNum = 6 := by
  have hconn : bipartiteEx2.Connected := by
    refine connected_of_reachable_from (0 : Fin 11) fun v ↦ ?_
    have h0_6 : bipartiteEx2.Reachable 0 6 := Adj.reachable (by decide)
    have h0_7 : bipartiteEx2.Reachable 0 7 := Adj.reachable (by decide)
    have h0_8 : bipartiteEx2.Reachable 0 8 := Adj.reachable (by decide)
    have h0_1 : bipartiteEx2.Reachable 0 1 := h0_8.trans (Adj.reachable (by decide))
    have h0_9 : bipartiteEx2.Reachable 0 9 := h0_1.trans (Adj.reachable (by decide))
    have h0_2 : bipartiteEx2.Reachable 0 2 := h0_9.trans (Adj.reachable (by decide))
    fin_cases v
    · exact Reachable.refl _
    · exact h0_1
    · exact h0_2
    · exact h0_6.trans (Adj.reachable (by decide))
    · exact h0_7.trans (Adj.reachable (by decide))
    · exact h0_8.trans (Adj.reachable (by decide))
    · exact h0_6
    · exact h0_7
    · exact h0_8
    · exact h0_9
    · exact h0_2.trans (Adj.reachable (by decide))
  have hbip : bipartiteEx2.IsBipartite := by
    refine SimpleGraph.IsBipartiteWith.isBipartite
      (s := {x : Fin 11 | x.1 < 6}) (t := {x : Fin 11 | 6 ≤ x.1}) ⟨?_, ?_⟩
    · rw [Set.disjoint_left]; intro x hx1 hx2; change x.1 < 6 at hx1; change 6 ≤ x.1 at hx2; omega
    · exact by decide
  have hleaf3 : bipartiteEx2.IsLeaf 3 := by
    rw [SimpleGraph.isLeaf_def]
    exact ⟨6, by decide, fun w hw ↦ (by decide : ∀ w, bipartiteEx2.Adj 3 w → w = 6) w hw⟩
  have hleaf5 : bipartiteEx2.IsLeaf 5 := by
    rw [SimpleGraph.isLeaf_def]
    exact ⟨8, by decide, fun w hw ↦ (by decide : ∀ w, bipartiteEx2.Adj 5 w → w = 8) w hw⟩
  have hleaf10 : bipartiteEx2.IsLeaf 10 := by
    rw [SimpleGraph.isLeaf_def]
    exact ⟨2, by decide, fun w hw ↦ (by decide : ∀ w, bipartiteEx2.Adj 10 w → w = 2) w hw⟩
  have hnotleaf : ∀ x : Fin 11, (x = 1 ∨ x = 2 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9) →
      ¬ bipartiteEx2.IsLeaf x := fun x hx hl ↦ by
    rw [SimpleGraph.isLeaf_iff_degree_eq_one] at hl
    exact (by decide : ∀ x : Fin 11, (x = 1 ∨ x = 2 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9) →
      bipartiteEx2.degree x ≠ 1) x hx hl
  have he0 : IsElimVertex bipartiteEx2 0 := by
    rw [isElimVertex_def]
    refine ⟨⟨6, 7, by decide, by decide, by decide⟩, fun u hu hadj ↦ ?_,
      ⟨3, hleaf3, edist_eq_two_of_path2 (b := 6) (by decide) (by decide) (by decide) (by decide)⟩⟩
    exact hnotleaf u
      ((by decide : ∀ u, bipartiteEx2.Adj 0 u → u = 1 ∨ u = 2 ∨ u = 6 ∨ u = 7 ∨ u = 8 ∨ u = 9) u
        hadj) hu
  have he1 : IsElimVertex bipartiteEx2 1 := by
    rw [isElimVertex_def]
    refine ⟨⟨8, 9, by decide, by decide, by decide⟩, fun u hu hadj ↦ ?_,
      ⟨5, hleaf5, edist_eq_two_of_path2 (b := 8) (by decide) (by decide) (by decide) (by decide)⟩⟩
    exact hnotleaf u
      ((by decide : ∀ u, bipartiteEx2.Adj 1 u → u = 1 ∨ u = 2 ∨ u = 6 ∨ u = 7 ∨ u = 8 ∨ u = 9) u
        hadj) hu
  have he9 : IsElimVertex bipartiteEx2 9 := by
    rw [isElimVertex_def]
    refine ⟨⟨1, 2, by decide, by decide, by decide⟩, fun u hu hadj ↦ ?_,
      ⟨10, hleaf10, edist_eq_two_of_path2 (b := 2) (by decide) (by decide) (by decide) (by decide)⟩⟩
    exact hnotleaf u
      ((by decide : ∀ u, bipartiteEx2.Adj 9 u → u = 1 ∨ u = 2 ∨ u = 6 ∨ u = 7 ∨ u = 8 ∨ u = 9) u
        hadj) hu
  have hdeg : (hPoly bipartiteEx2).natDegree = bipartiteEx2.indepNum := by
    rw [natDegree_hPoly_eq_indepNum_iff]
    have hdel := eval_neg_one_deleteVertices_of_elim bipartiteEx2 ({0, 1, 9} : Finset (Fin 11))
      fun u hu ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact he0
        · exact he1
        · exact he9
    rw [hdel, iso_independencePolynomial_eval_neg_one bipartiteEx2AfterIso,
      independencePolynomial_eval_neg_one_disjointUnion]
    simp [independencePolynomial_starGraph_eval_neg_one]
  have hind : bipartiteEx2.indepNum = 6 := by
    have hge : 6 ≤ bipartiteEx2.indepNum := by
      let I : Finset (Fin 11) := {0, 1, 2, 3, 4, 5}
      have hI : bipartiteEx2.IsIndepSet (I : Set (Fin 11)) := fun x hx y hy _ hadj ↦
        (by decide : ∀ x ∈ I, ∀ y ∈ I, ¬ bipartiteEx2.Adj x y) x hx y hy hadj
      exact (by decide : I.card = 6) ▸ SimpleGraph.IsIndepSet.card_le_indepNum hI
    have hle : bipartiteEx2.indepNum ≤ 6 := by
      let P : Finset (Finset (Fin 11)) := {{3, 6}, {4, 7}, {5, 8}, {1, 9}, {2, 10}, {0}}
      have hcov : ∀ v : Fin 11, ∃ s ∈ P, v ∈ s := by decide
      have hcl : ∀ s ∈ P, bipartiteEx2.IsClique (s : Set (Fin 11)) := by
        intro s hs
        simp only [P, Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact isClique_pair_of_adj (by decide) | exact isClique_singleton _
      exact (indepNum_le_of_clique_cover bipartiteEx2 P hcov hcl).trans_eq (by decide)
    exact le_antisymm hle hge
  exact ⟨hconn, hbip, he0, he1, he9, hdeg, hind⟩

private def bipartiteEx3Rel (a b : Fin 9) : Bool :=
  (a == 0 && (b == 5 || b == 6)) ||
  (a == 1 && (b == 6 || b == 8)) ||
  (a == 2 && (b == 6 || b == 7 || b == 8)) ||
  (a == 3 && (b == 6 || b == 8)) ||
  (a == 4 && b == 5)

/-- Concrete 9-vertex connected bipartite graph with `u_1, ..., u_5` indexed by `0..4` and
`v_1, ..., v_4` indexed by `5..8`. -/
def bipartiteEx3 : SimpleGraph (Fin 9) :=
  SimpleGraph.fromRel fun a b ↦ bipartiteEx3Rel a b = true

private instance : DecidableRel bipartiteEx3.Adj := by
  dsimp only [bipartiteEx3]; infer_instance

/-- Properties of `bipartiteEx3`: connected, bipartite, `u_1 = 0, v_2 = 6, v_4 = 8` are
elimination vertices, deleting them creates an isolated vertex (`u_2 = 1`), `deg h < α`, and
`α = 5`. -/
theorem bipartiteEx3_properties :
    bipartiteEx3.Connected ∧ bipartiteEx3.IsBipartite ∧
      IsElimVertex bipartiteEx3 0 ∧ IsElimVertex bipartiteEx3 6 ∧ IsElimVertex bipartiteEx3 8 ∧
      (hPoly bipartiteEx3).natDegree < bipartiteEx3.indepNum ∧
      bipartiteEx3.indepNum = 5 := by
  have hconn : bipartiteEx3.Connected := by
    refine connected_of_reachable_from (6 : Fin 9) fun v ↦ ?_
    have h6_0 : bipartiteEx3.Reachable 6 0 := Adj.reachable (by decide)
    have h6_5 : bipartiteEx3.Reachable 6 5 := h6_0.trans (Adj.reachable (by decide))
    have h6_2 : bipartiteEx3.Reachable 6 2 := Adj.reachable (by decide)
    fin_cases v
    · exact h6_0
    · exact Adj.reachable (by decide)
    · exact h6_2
    · exact Adj.reachable (by decide)
    · exact h6_5.trans (Adj.reachable (by decide))
    · exact h6_5
    · exact Reachable.refl _
    · exact h6_2.trans (Adj.reachable (by decide))
    · exact h6_2.trans (Adj.reachable (by decide))
  have hbip : bipartiteEx3.IsBipartite := by
    refine SimpleGraph.IsBipartiteWith.isBipartite
      (s := {x : Fin 9 | x.1 < 5}) (t := {x : Fin 9 | 5 ≤ x.1}) ⟨?_, ?_⟩
    · rw [Set.disjoint_left]; intro x hx1 hx2; change x.1 < 5 at hx1; change 5 ≤ x.1 at hx2; omega
    · exact by decide
  have hleaf4 : bipartiteEx3.IsLeaf 4 := by
    rw [SimpleGraph.isLeaf_def]
    exact ⟨5, by decide, fun w hw ↦ (by decide : ∀ w, bipartiteEx3.Adj 4 w → w = 5) w hw⟩
  have hleaf7 : bipartiteEx3.IsLeaf 7 := by
    rw [SimpleGraph.isLeaf_def]
    exact ⟨2, by decide, fun w hw ↦ (by decide : ∀ w, bipartiteEx3.Adj 7 w → w = 2) w hw⟩
  have hnotleaf : ∀ x : Fin 9, (x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 5 ∨ x = 6) →
      ¬ bipartiteEx3.IsLeaf x := fun x hx hl ↦ by
    rw [SimpleGraph.isLeaf_iff_degree_eq_one] at hl
    exact (by decide : ∀ x : Fin 9, (x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 5 ∨ x = 6) →
      bipartiteEx3.degree x ≠ 1) x hx hl
  have he0 : IsElimVertex bipartiteEx3 0 := by
    rw [isElimVertex_def]
    refine ⟨⟨5, 6, by decide, by decide, by decide⟩, fun u hu hadj ↦ ?_,
      ⟨4, hleaf4, edist_eq_two_of_path2 (b := 5) (by decide) (by decide) (by decide) (by decide)⟩⟩
    exact hnotleaf u
      ((by decide : ∀ u, bipartiteEx3.Adj 0 u → u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 5 ∨ u = 6) u
        hadj) hu
  have he6 : IsElimVertex bipartiteEx3 6 := by
    rw [isElimVertex_def]
    refine ⟨⟨0, 1, by decide, by decide, by decide⟩, fun u hu hadj ↦ ?_,
      ⟨7, hleaf7, edist_eq_two_of_path2 (b := 2) (by decide) (by decide) (by decide) (by decide)⟩⟩
    exact hnotleaf u
      ((by decide : ∀ u, bipartiteEx3.Adj 6 u → u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 5 ∨ u = 6) u
        hadj) hu
  have he8 : IsElimVertex bipartiteEx3 8 := by
    rw [isElimVertex_def]
    refine ⟨⟨1, 2, by decide, by decide, by decide⟩, fun u hu hadj ↦ ?_,
      ⟨7, hleaf7, edist_eq_two_of_path2 (b := 2) (by decide) (by decide) (by decide) (by decide)⟩⟩
    exact hnotleaf u
      ((by decide : ∀ u, bipartiteEx3.Adj 8 u → u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 5 ∨ u = 6) u
        hadj) hu
  have hlt : (hPoly bipartiteEx3).natDegree < bipartiteEx3.indepNum := by
    rw [natDegree_hPoly_lt_indepNum_iff]
    let S : Finset (Fin 9) := {0, 6, 8}
    have hdel := eval_neg_one_deleteVertices_of_elim bipartiteEx3 S fun u hu ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact he0
      · exact he6
      · exact he8
    rw [hdel]
    have hiso : (deleteVertices bipartiteEx3 (S : Set (Fin 9))).IsIsolated ⟨1, by decide⟩ := by
      rintro ⟨w, hw⟩ hadj
      rw [deleteVertices_adj] at hadj
      rcases (by decide : ∀ w, bipartiteEx3.Adj 1 w → w = 6 ∨ w = 8) w hadj with rfl | rfl <;>
        exact hw (by decide)
    exact independencePolynomial_eval_neg_one_of_isIsolated hiso
  have hind : bipartiteEx3.indepNum = 5 := by
    have hge : 5 ≤ bipartiteEx3.indepNum := by
      let I : Finset (Fin 9) := {0, 1, 2, 3, 4}
      have hI : bipartiteEx3.IsIndepSet (I : Set (Fin 9)) := fun x hx y hy _ hadj ↦
        (by decide : ∀ x ∈ I, ∀ y ∈ I, ¬ bipartiteEx3.Adj x y) x hx y hy hadj
      exact (by decide : I.card = 5) ▸ SimpleGraph.IsIndepSet.card_le_indepNum hI
    have hle : bipartiteEx3.indepNum ≤ 5 := by
      let P : Finset (Finset (Fin 9)) := {{4, 5}, {0, 6}, {2, 7}, {1, 8}, {3}}
      have hcov : ∀ v : Fin 9, ∃ s ∈ P, v ∈ s := by decide
      have hcl : ∀ s ∈ P, bipartiteEx3.IsClique (s : Set (Fin 9)) := by
        intro s hs
        simp only [P, Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl <;>
          first | exact isClique_pair_of_adj (by decide) | exact isClique_singleton _
      exact (indepNum_le_of_clique_cover bipartiteEx3 P hcov hcl).trans_eq (by decide)
    exact le_antisymm hle hge
  exact ⟨hconn, hbip, he0, he6, he8, hlt, hind⟩

private lemma natDegree_hPoly_eq_indepNum_sub_one_bip {V : Type*} [Fintype V]
    (G : SimpleGraph V) (h0 : G.independencePolynomial.eval (-1) = 0)
    (h1 : (Polynomial.derivative G.independencePolynomial).eval (-1) ≠ 0) :
    (hPoly G).natDegree = G.indepNum - 1 := by
  classical
  have hfind : Nat.find (exists_iterate_derivative_eval_neg_one_ne_zero G) = 1 := by
    refine le_antisymm (Nat.find_min' _ (by simpa using h1)) ?_
    by_contra hlt
    have hspec := Nat.find_spec (exists_iterate_derivative_eval_neg_one_ne_zero G)
    rw [show Nat.find (exists_iterate_derivative_eval_neg_one_ne_zero G) = 0 by omega] at hspec
    exact hspec (by simpa using h0)
  rw [natDegree_hPoly_eq_indepNum_sub_min G, hfind]

private lemma natDegree_hPoly_eq_indepNum_sub_two_bip {V : Type*} [Fintype V]
    (G : SimpleGraph V) (h0 : G.independencePolynomial.eval (-1) = 0)
    (h1 : (Polynomial.derivative G.independencePolynomial).eval (-1) = 0)
    (h2 : (Polynomial.derivative^[2] G.independencePolynomial).eval (-1) ≠ 0) :
    (hPoly G).natDegree = G.indepNum - 2 := by
  classical
  have hfind : Nat.find (exists_iterate_derivative_eval_neg_one_ne_zero G) = 2 := by
    refine le_antisymm (Nat.find_min' _ (by simpa using h2)) ?_
    by_contra hlt
    have hspec := Nat.find_spec (exists_iterate_derivative_eval_neg_one_ne_zero G)
    have hle1 : Nat.find (exists_iterate_derivative_eval_neg_one_ne_zero G) ≤ 1 := by omega
    interval_cases h : Nat.find (exists_iterate_derivative_eval_neg_one_ne_zero G)
    · exact hspec (by simpa using h0)
    · exact hspec (by simpa using h1)
  rw [natDegree_hPoly_eq_indepNum_sub_min G, hfind]

private lemma eval_neg_one_one_add_X_sq_mul (Q : Polynomial ℤ) :
    ((1 + Polynomial.X) ^ 2 * Q).eval (-1) = 0 := by simp

private lemma deriv_eval_neg_one_one_add_X_sq_mul (Q : Polynomial ℤ) :
    (Polynomial.derivative ((1 + Polynomial.X) ^ 2 * Q)).eval (-1) = 0 := by
  simp [Polynomial.derivative_mul, Polynomial.derivative_pow]

private lemma deriv2_eval_neg_one_one_add_X_cube_mul (Q : Polynomial ℤ) :
    (Polynomial.derivative^[2] ((1 + Polynomial.X) ^ 3 * Q)).eval (-1) = 0 := by
  change (Polynomial.derivative
    (Polynomial.derivative ((1 + Polynomial.X) ^ 3 * Q))).eval (-1) = 0
  simp [Polynomial.derivative_mul, Polynomial.derivative_pow]

private lemma deriv_eval_neg_one_one_add_X_mul (Q : Polynomial ℤ) :
    (Polynomial.derivative ((1 + Polynomial.X) * Q)).eval (-1) =
      Q.eval (-1) := by
  simp [Polynomial.derivative_mul]

private lemma deriv2_eval_neg_one_one_add_X_mul (Q : Polynomial ℤ) :
    (Polynomial.derivative^[2] ((1 + Polynomial.X) * Q)).eval (-1) =
      2 * (Polynomial.derivative Q).eval (-1) := by
  change (Polynomial.derivative
    (Polynomial.derivative ((1 + Polynomial.X) * Q))).eval (-1) = _
  simp [Polynomial.derivative_mul]
  ring

private lemma independencePolynomial_deleteVertices_empty {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    G.independencePolynomial =
      (deleteVertices G ((∅ : Finset V) : Set V)).independencePolynomial := by
  classical
  let e : G ≃g deleteVertices G ((∅ : Finset V) : Set V) :=
    { toFun := fun v ↦ ⟨v, by simp⟩, invFun := Subtype.val,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := by simp }
  exact e.independencePolynomial_eq

private lemma independencePolynomial_deleteVertices_finset_univ {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) :
    (deleteVertices G ((Finset.univ : Finset V) : Set V)).independencePolynomial = 1 := by
  classical
  have : IsEmpty {x : V // x ∉ ((Finset.univ : Finset V) : Set V)} :=
    ⟨fun x ↦ x.2 (Finset.mem_coe.mpr (Finset.mem_univ x.1))⟩
  exact independencePolynomial_of_isEmpty _

private lemma independencePolynomial_deleteVertices_split {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S S' : Finset V} (v : V) (hv : v ∉ S)
    (hS' : S' = insert v (S ∪ G.neighborFinset v)) :
    (deleteVertices G (S : Set V)).independencePolynomial =
      (deleteVertices G ((insert v S : Finset V) : Set V)).independencePolynomial +
        Polynomial.X * (deleteVertices G (S' : Set V)).independencePolynomial := by
  classical
  let H := deleteVertices G (S : Set V)
  have hdel := independencePolynomial_vertex_deletion H ⟨v, hv⟩
  let eV : H.deleteVertex ⟨v, hv⟩ ≃g
      deleteVertices G ((insert v S : Finset V) : Set V) :=
    { toFun := fun x ↦ ⟨x.1.1, fun hmem ↦ by
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hmem
        exact hmem.elim (fun h ↦ x.2 (Subtype.ext h)) x.1.2⟩
      invFun := fun x ↦
        ⟨⟨x.1, fun hS ↦ x.2 (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hS))⟩,
          fun heq ↦ x.2 (Finset.mem_coe.mpr
            (congrArg Subtype.val heq ▸ Finset.mem_insert_self v S))⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := by simp [H] }
  have hmem_S' : ∀ x : V, (x ∉ S ∧ ¬ (x = v ∨ G.Adj v x)) ↔ x ∉ (S' : Set V) := by
    intro x
    rw [hS']
    simp only [Finset.coe_insert, Finset.coe_union, Set.mem_insert_iff, Set.mem_union,
      Finset.mem_coe, mem_neighborFinset]
    tauto
  let eN : H.deleteClosedNeighborhood ⟨v, hv⟩ ≃g deleteVertices G (S' : Set V) :=
    { toFun := fun x ↦ ⟨x.1.1, (hmem_S' x.1.1).mp ⟨x.1.2, by
        intro hor
        apply x.2
        rw [SimpleGraph.mem_closedNeighborSet]
        rcases hor with heq | hadj
        · exact Or.inl (Subtype.ext heq)
        · exact Or.inr ((deleteVertices_adj G _ _ _).mpr hadj)⟩⟩
      invFun := fun x ↦
        have hx := (hmem_S' x.1).mpr x.2
        ⟨⟨x.1, hx.1⟩, by
          rw [SimpleGraph.mem_closedNeighborSet]
          rintro (heq | hadj)
          · exact hx.2 (Or.inl (congrArg Subtype.val heq))
          · exact hx.2 (Or.inr ((deleteVertices_adj G _ _ _).mp hadj))⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := by simp [H] }
  rw [hdel, eV.independencePolynomial_eq, eN.independencePolynomial_eq]

private lemma deleteVertices_split_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S S₁ S₂ : Finset V} (v : V) (hv : v ∉ S)
    (hS₁ : S₁ = insert v S) (hS₂ : S₂ = insert v (S ∪ G.neighborFinset v)) :
    (deleteVertices G (S : Set V)).independencePolynomial =
      (deleteVertices G (S₁ : Set V)).independencePolynomial +
        Polynomial.X * (deleteVertices G (S₂ : Set V)).independencePolynomial := by
  subst hS₁
  exact independencePolynomial_deleteVertices_split G v hv hS₂

private lemma independencePolynomial_deleteVertices_isolated {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {w : V} (hw : w ∉ S)
    (hsub : G.neighborFinset w ⊆ S) :
    (deleteVertices G (S : Set V)).independencePolynomial =
      (1 + Polynomial.X) *
        (deleteVertices G ((insert w S : Finset V) : Set V)).independencePolynomial := by
  classical
  let H := deleteVertices G (S : Set V)
  have hiso : H.IsIsolated ⟨w, hw⟩ := fun ⟨z, hz⟩ hadj ↦
    hz (Finset.mem_coe.mpr (hsub ((G.mem_neighborFinset w z).mpr
      ((deleteVertices_adj G _ _ _).mp hadj))))
  let eV : H.deleteVertex ⟨w, hw⟩ ≃g
      deleteVertices G ((insert w S : Finset V) : Set V) :=
    { toFun := fun x ↦ ⟨x.1.1, fun hmem ↦ by
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hmem
        exact hmem.elim (fun h ↦ x.2 (Subtype.ext h)) x.1.2⟩
      invFun := fun x ↦
        ⟨⟨x.1, fun hS ↦ x.2 (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hS))⟩,
          fun heq ↦ x.2 (Finset.mem_coe.mpr
            (congrArg Subtype.val heq ▸ Finset.mem_insert_self w S))⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := by simp [H] }
  rw [independencePolynomial_eq_one_add_X_mul_of_isIsolated hiso, eV.independencePolynomial_eq]

private lemma deleteVertices_isolated_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S S₁ : Finset V} (w : V) (hw : w ∉ S)
    (hsub : G.neighborFinset w ⊆ S) (hS₁ : S₁ = insert w S) :
    (deleteVertices G (S : Set V)).independencePolynomial =
      (1 + Polynomial.X) * (deleteVertices G (S₁ : Set V)).independencePolynomial := by
  subst hS₁
  exact independencePolynomial_deleteVertices_isolated G S hw hsub

private lemma eval_neg_one_deleteVertices_isolated {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {w : V} (hw : w ∉ S)
    (hsub : G.neighborFinset w ⊆ S) :
    (deleteVertices G (S : Set V)).independencePolynomial.eval (-1) = 0 := by
  rw [independencePolynomial_deleteVertices_isolated G S hw hsub]
  simp

/-- Exact Macaulay2 degree `deg h_{R/I(bipartiteEx3)}(t) = 4`. -/
theorem natDegree_hPoly_bipartiteEx3 : (hPoly bipartiteEx3).natDegree = 4 := by
  have h0 : bipartiteEx3.independencePolynomial.eval (-1) = 0 := by
    rw [← natDegree_hPoly_lt_indepNum_iff]
    exact bipartiteEx3_properties.2.2.2.2.2.1
  let G := bipartiteEx3
  let I : Finset (Fin 9) → Polynomial ℤ := fun S ↦
    (deleteVertices G (S : Set (Fin 9))).independencePolynomial
  have hsplit1 : I ∅ = I {6} + Polynomial.X * I {0, 1, 2, 3, 6} :=
    deleteVertices_split_eq G 6 (by decide) (by decide) (by decide)
  have hsplit2 : I {6} = I {6, 8} + Polynomial.X * I {1, 2, 3, 6, 8} :=
    deleteVertices_split_eq G 8 (by decide) (by decide) (by decide)
  have hA : ∃ Q : Polynomial ℤ, I {0, 1, 2, 3, 6} = (1 + Polynomial.X) ^ 2 * Q := by
    have h7 : I {0, 1, 2, 3, 6} = (1 + Polynomial.X) * I {0, 1, 2, 3, 6, 7} :=
      deleteVertices_isolated_eq G 7 (by decide) (by decide) (by decide)
    have h8 : I {0, 1, 2, 3, 6, 7} = (1 + Polynomial.X) * I {0, 1, 2, 3, 6, 7, 8} :=
      deleteVertices_isolated_eq G 8 (by decide) (by decide) (by decide)
    refine ⟨I {0, 1, 2, 3, 6, 7, 8}, ?_⟩
    rw [h7, h8]; ring
  have hB : ∃ Q : Polynomial ℤ, I {6, 8} = (1 + Polynomial.X) ^ 2 * Q := by
    have h1 : I {6, 8} = (1 + Polynomial.X) * I {1, 6, 8} :=
      deleteVertices_isolated_eq G 1 (by decide) (by decide) (by decide)
    have h3 : I {1, 6, 8} = (1 + Polynomial.X) * I {1, 3, 6, 8} :=
      deleteVertices_isolated_eq G 3 (by decide) (by decide) (by decide)
    refine ⟨I {1, 3, 6, 8}, ?_⟩
    rw [h1, h3]; ring
  have hC : I {1, 2, 3, 6, 8} = (1 + Polynomial.X) * I {1, 2, 3, 6, 7, 8} :=
    deleteVertices_isolated_eq G 7 (by decide) (by decide) (by decide)
  have hC_val : (I {1, 2, 3, 6, 7, 8}).eval (-1) = -1 := by
    have hsp : I {1, 2, 3, 6, 7, 8} =
        I {1, 2, 3, 5, 6, 7, 8} + Polynomial.X * I Finset.univ :=
      deleteVertices_split_eq G 5 (by decide) (by decide) (by decide)
    have h0' : (I {1, 2, 3, 5, 6, 7, 8}).eval (-1) = 0 :=
      eval_neg_one_deleteVertices_isolated G {1, 2, 3, 5, 6, 7, 8} (w := 0)
        (by decide) (by decide)
    rw [hsp, Polynomial.eval_add, h0', zero_add, Polynomial.eval_mul, Polynomial.eval_X]
    dsimp only [I]
    rw [independencePolynomial_deleteVertices_finset_univ]
    simp
  obtain ⟨QA, hQA⟩ := hA
  obtain ⟨QB, hQB⟩ := hB
  have hderiv : (Polynomial.derivative bipartiteEx3.independencePolynomial).eval (-1) ≠ 0 := by
    have hI : bipartiteEx3.independencePolynomial =
        (1 + Polynomial.X) ^ 2 * QB +
          Polynomial.X * ((1 + Polynomial.X) * I {1, 2, 3, 6, 7, 8}) +
          Polynomial.X * ((1 + Polynomial.X) ^ 2 * QA) := by
      rw [independencePolynomial_deleteVertices_empty]
      change I ∅ = _
      rw [hsplit1, hsplit2, hQA, hQB, hC]
    rw [hI, Polynomial.derivative_add, Polynomial.derivative_add, Polynomial.eval_add,
      Polynomial.eval_add, deriv_eval_neg_one_one_add_X_sq_mul QB, zero_add]
    have hxA : Polynomial.X * ((1 + Polynomial.X) ^ 2 * QA) =
        (1 + Polynomial.X) ^ 2 * (Polynomial.X * QA) := by ring
    rw [hxA, deriv_eval_neg_one_one_add_X_sq_mul (Polynomial.X * QA), add_zero]
    rw [Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
      Polynomial.eval_add, eval_neg_one_mul_one_add_X_right, Polynomial.eval_mul,
      Polynomial.eval_X, deriv_eval_neg_one_one_add_X_mul, hC_val]
    norm_num
  have hdeg := natDegree_hPoly_eq_indepNum_sub_one_bip bipartiteEx3 h0 hderiv
  rw [bipartiteEx3_properties.2.2.2.2.2.2] at hdeg
  exact hdeg
  where
    eval_neg_one_mul_one_add_X_right (P : Polynomial ℤ) :
        ((1 + Polynomial.X) * P).eval (-1) = 0 := by
      simp

/-- Exact Macaulay2 degree `deg h_{R/I(bipartiteEx1)}(t) = 9`. -/
theorem natDegree_hPoly_bipartiteEx1 : (hPoly bipartiteEx1).natDegree = 9 := by
  let G := bipartiteEx1
  let I : Finset (Fin 19) → Polynomial ℤ := fun S ↦
    (deleteVertices G (S : Set (Fin 19))).independencePolynomial
  let SR : Finset (Fin 19) := {4, 11, 12, 13, 15, 17}
  let SR1 : Finset (Fin 19) := {2, 4, 11, 12, 13, 15, 17}
  let SR2 : Finset (Fin 19) := {2, 3, 4, 11, 12, 13, 15, 17}
  let SRest : Finset (Fin 19) := {4, 8, 9, 12, 16, 17, 18}
  let SRest1 : Finset (Fin 19) := {4, 7, 8, 9, 12, 15, 16, 17, 18}
  let SRest2 : Finset (Fin 19) := {4, 7, 8, 9, 12, 13, 15, 16, 17, 18}
  let SRest3 : Finset (Fin 19) := {4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18}
  let SRest4 : Finset (Fin 19) := {1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18}
  have hsplit_top : I ∅ = I {4} + Polynomial.X * I SR :=
    deleteVertices_split_eq G 4 (by decide) (by decide) (by decide)
  have hSR_dvd : ∃ Q : Polynomial ℤ, I SR = (1 + Polynomial.X) ^ 3 * Q := by
    have h2 : I SR = (1 + Polynomial.X) * I SR1 :=
      deleteVertices_isolated_eq G 2 (by decide) (by decide) (by decide)
    have h3 : I SR1 = (1 + Polynomial.X) * I SR2 :=
      deleteVertices_isolated_eq G 3 (by decide) (by decide) (by decide)
    have h16 : I SR2 =
        I (insert 16 SR2) + Polynomial.X * I {2, 3, 4, 7, 8, 9, 11, 12, 13, 15, 16, 17} :=
      deleteVertices_split_eq G 16 (by decide) (by decide) (by decide)
    have h7 := eval_neg_one_deleteVertices_isolated G (insert 16 SR2) (w := 7)
      (by decide) (by decide)
    have h18 := eval_neg_one_deleteVertices_isolated G
      {2, 3, 4, 7, 8, 9, 11, 12, 13, 15, 16, 17} (w := 18) (by decide) (by decide)
    have hSR2_root : Polynomial.IsRoot (I SR2) (-1) := by
      rw [Polynomial.IsRoot, h16, Polynomial.eval_add]
      dsimp only [I] at h7 h18 ⊢
      rw [h7, zero_add, Polynomial.eval_mul, h18, mul_zero]
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hSR2_root
    have hsub1 : (1 + Polynomial.X : Polynomial ℤ) = Polynomial.X - Polynomial.C (-1) := by
      simp [sub_neg_eq_add, add_comm]
    rw [← hsub1] at hq
    refine ⟨q, ?_⟩
    rw [h2, h3, hq]
    ring
  have hL12 : I {4} = (1 + Polynomial.X) * I {4, 12} :=
    deleteVertices_isolated_eq G 12 (by decide) (by decide) (by decide)
  have hL_split : I {4, 12} = I {4, 12, 16} + Polynomial.X * I {4, 7, 8, 9, 12, 16} :=
    deleteVertices_split_eq G 16 (by decide) (by decide) (by decide)
  have hLN : ∃ Q : Polynomial ℤ, I {4, 7, 8, 9, 12, 16} = (1 + Polynomial.X) ^ 2 * Q := by
    have h15 : I {4, 7, 8, 9, 12, 16} =
        (1 + Polynomial.X) * I {4, 7, 8, 9, 12, 15, 16} :=
      deleteVertices_isolated_eq G 15 (by decide) (by decide) (by decide)
    have h18 : I {4, 7, 8, 9, 12, 15, 16} =
        (1 + Polynomial.X) * I {4, 7, 8, 9, 12, 15, 16, 18} :=
      deleteVertices_isolated_eq G 18 (by decide) (by decide) (by decide)
    refine ⟨I {4, 7, 8, 9, 12, 15, 16, 18}, ?_⟩
    rw [h15, h18]; ring
  have hM_split : I {4, 12, 16} = I {4, 12, 16, 17} + Polynomial.X * I {4, 8, 9, 12, 16, 17} :=
    deleteVertices_split_eq G 17 (by decide) (by decide) (by decide)
  have hM1 : I {4, 12, 16, 17} = (1 + Polynomial.X) * I {4, 8, 12, 16, 17} :=
    deleteVertices_isolated_eq G 8 (by decide) (by decide) (by decide)
  have hM2 : I {4, 8, 9, 12, 16, 17} = (1 + Polynomial.X) * I SRest :=
    deleteVertices_isolated_eq G 18 (by decide) (by decide) (by decide)
  have hRest_17 : (I {4, 8, 12, 16, 17}).eval (-1) = -(I SRest).eval (-1) := by
    have hsp : I {4, 8, 12, 16, 17} =
        I (insert 9 {4, 8, 12, 16, 17}) + Polynomial.X * I SRest :=
      deleteVertices_split_eq G 9 (by decide) (by decide) (by decide)
    have h18 := eval_neg_one_deleteVertices_isolated G (insert 9 {4, 8, 12, 16, 17}) (w := 18)
      (by decide) (by decide)
    rw [hsp, Polynomial.eval_add]
    dsimp only [I] at h18 ⊢
    rw [h18, zero_add, Polynomial.eval_mul, Polynomial.eval_X]
    ring
  have hRest_val : (I SRest).eval (-1) = 1 := by
    have hs1 : I SRest = I (insert 7 SRest) + Polynomial.X * I SRest1 :=
      deleteVertices_split_eq G 7 (by decide) (by decide) (by decide)
    have hi1 := eval_neg_one_deleteVertices_isolated G (insert 7 SRest) (w := 15)
      (by decide) (by decide)
    have hs2 : I SRest1 =
        I SRest2 + Polynomial.X * I {4, 5, 6, 7, 8, 9, 12, 13, 15, 16, 17, 18} :=
      deleteVertices_split_eq G 13 (by decide) (by decide) (by decide)
    have hi2 := eval_neg_one_deleteVertices_isolated G
      {4, 5, 6, 7, 8, 9, 12, 13, 15, 16, 17, 18} (w := 14) (by decide) (by decide)
    have hs3 : I SRest2 = I (insert 14 SRest2) + Polynomial.X * I SRest3 :=
      deleteVertices_split_eq G 14 (by decide) (by decide) (by decide)
    have hi3 := eval_neg_one_deleteVertices_isolated G (insert 14 SRest2) (w := 5)
      (by decide) (by decide)
    have hs4 : I SRest3 = I (insert 11 SRest3) + Polynomial.X * I SRest4 :=
      deleteVertices_split_eq G 11 (by decide) (by decide) (by decide)
    have hi4 := eval_neg_one_deleteVertices_isolated G (insert 11 SRest3) (w := 2)
      (by decide) (by decide)
    have hs5 : I SRest4 = I (insert 0 SRest4) + Polynomial.X * I Finset.univ :=
      deleteVertices_split_eq G 0 (by decide) (by decide) (by decide)
    have hi5 := eval_neg_one_deleteVertices_isolated G (insert 0 SRest4) (w := 10)
      (by decide) (by decide)
    have hev5 : (I SRest4).eval (-1) = -1 := by
      rw [hs5, Polynomial.eval_add]
      dsimp only [I] at hi5 ⊢
      rw [hi5, zero_add, Polynomial.eval_mul, Polynomial.eval_X,
        independencePolynomial_deleteVertices_finset_univ]
      simp
    have hev4 : (I SRest3).eval (-1) = 1 := by
      rw [hs4, Polynomial.eval_add]
      dsimp only [I] at hi4 hev5 ⊢
      rw [hi4, zero_add, Polynomial.eval_mul, Polynomial.eval_X, hev5]
      norm_num
    have hev3 : (I SRest2).eval (-1) = -1 := by
      rw [hs3, Polynomial.eval_add]
      dsimp only [I] at hi3 hev4 ⊢
      rw [hi3, zero_add, Polynomial.eval_mul, Polynomial.eval_X, hev4]
      norm_num
    have hev2 : (I SRest1).eval (-1) = -1 := by
      rw [hs2, Polynomial.eval_add]
      dsimp only [I] at hi2 hev3 ⊢
      rw [Polynomial.eval_mul, hi2, mul_zero, add_zero, hev3]
    rw [hs1, Polynomial.eval_add]
    dsimp only [I] at hi1 hev2 ⊢
    rw [hi1, zero_add, Polynomial.eval_mul, Polynomial.eval_X, hev2]
    norm_num
  obtain ⟨QSR, hQSR⟩ := hSR_dvd
  obtain ⟨QLN, hQLN⟩ := hLN
  have hM_eval : (I {4, 12, 16}).eval (-1) = 0 := by
    rw [hM_split, hM1, hM2]
    simp
  have hM_deriv : (Polynomial.derivative (I {4, 12, 16})).eval (-1) = -2 := by
    rw [hM_split, hM1, hM2, Polynomial.derivative_add, Polynomial.eval_add,
      deriv_eval_neg_one_one_add_X_mul, hRest_17, hRest_val,
      Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, Polynomial.eval_add]
    have hz : ((1 + Polynomial.X) * I SRest).eval (-1) = 0 := by simp
    rw [hz, zero_add, Polynomial.eval_mul, Polynomial.eval_X, deriv_eval_neg_one_one_add_X_mul,
      hRest_val]
    norm_num
  have hL_eval : (I {4, 12}).eval (-1) = 0 := by
    rw [hL_split, hQLN]
    simp [hM_eval]
  have hL_deriv : (Polynomial.derivative (I {4, 12})).eval (-1) = -2 := by
    have hxq : Polynomial.X * ((1 + Polynomial.X) ^ 2 * QLN) =
        (1 + Polynomial.X) ^ 2 * (Polynomial.X * QLN) := by ring
    rw [hL_split, hQLN, hxq, Polynomial.derivative_add, Polynomial.eval_add, hM_deriv,
      deriv_eval_neg_one_one_add_X_sq_mul (Polynomial.X * QLN), add_zero]
  have hI_eq : bipartiteEx1.independencePolynomial =
      (1 + Polynomial.X) * I {4, 12} + (1 + Polynomial.X) ^ 3 * (Polynomial.X * QSR) := by
    rw [independencePolynomial_deleteVertices_empty]
    change I ∅ = _
    rw [hsplit_top, hL12, hQSR]
    ring
  have hI0 : bipartiteEx1.independencePolynomial.eval (-1) = 0 := by
    rw [hI_eq]; simp
  have hI1 : (Polynomial.derivative bipartiteEx1.independencePolynomial).eval (-1) = 0 := by
    have hcube : (Polynomial.derivative ((1 + Polynomial.X) ^ 3 * (Polynomial.X * QSR))).eval (-1) =
        0 := by
      simp [Polynomial.derivative_mul, Polynomial.derivative_pow]
    rw [hI_eq, Polynomial.derivative_add, Polynomial.eval_add, deriv_eval_neg_one_one_add_X_mul,
      hL_eval, hcube, add_zero]
  have hI2 : (Polynomial.derivative^[2] bipartiteEx1.independencePolynomial).eval (-1) ≠ 0 := by
    rw [hI_eq]
    change (Polynomial.derivative (Polynomial.derivative
      ((1 + Polynomial.X) * I {4, 12} + (1 + Polynomial.X) ^ 3 * (Polynomial.X * QSR)))).eval
      (-1) ≠ 0
    rw [Polynomial.derivative_add, Polynomial.derivative_add]
    change (Polynomial.derivative^[2] ((1 + Polynomial.X) * I {4, 12}) +
      Polynomial.derivative^[2] ((1 + Polynomial.X) ^ 3 * (Polynomial.X * QSR))).eval (-1) ≠ 0
    rw [Polynomial.eval_add, deriv2_eval_neg_one_one_add_X_mul, hL_deriv,
      deriv2_eval_neg_one_one_add_X_cube_mul]
    norm_num
  have hdeg := natDegree_hPoly_eq_indepNum_sub_two_bip bipartiteEx1 hI0 hI1 hI2
  rw [bipartiteEx1_properties.2.2.2.2.2.2] at hdeg
  exact hdeg

end BipartiteExamples

end Papers.arxiv_2602_12169
