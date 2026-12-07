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
public import PaperLib.Combinatorics.SimpleGraph.InducedMatchingNumber
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Section 4.3: Cameron–Walker Graphs (`arXiv:2602.12169v2`)

Formalizes Section 4.3 on Cameron–Walker graphs, including a direct proof of the Cameron–Walker
classification and the degree of `h`-polynomials of edge ideals of Cameron–Walker graphs.

## Source correspondence

`h-polynomialV5.tex:1261-1578`:
- Definitions (`L1266-1272`, `L1331-1338`): `IsCameronWalker`, `starTriangleGraph`,
  `IsStarTriangle`, `IsStarTriangleWithEvenTriangles`, `IsCameronWalkerBipartiteCore`.
- Cameron–Walker classification (`\cite[Theorem 1]{Cameron}`, `L1267-1272`): `cameronWalker_iff`.
- `Theorem \ref{Cameron}` (`L1326-1376`): `independencePolynomial_starTriangleGraph`,
  `derivative_independencePolynomial_starTriangleGraph`, `natDegree_hPoly_starTriangleGraph_odd`,
  `natDegree_hPoly_starTriangleGraph_even`, `natDegree_hPoly_cameronWalkerTypeIII`,
  `natDegree_hPoly_cameronWalker`.
- `Corollary \ref{avariant}` (`L1565-1574`): `cameronWalker_avariant`.
- 18-vertex TikZ `Example` (`L1379-1563`): `cameronExampleGraph`,
  `cameronExampleGraph_connected`, `cameronExampleGraph_isBipartiteCore`,
  `cameronExampleGraph_isCameronWalker`,
  `cameronExampleGraph_deleteClosedNeighborhood_has_isolated`,
  `cameronExampleGraph_deleteU_iso_stars`, `natDegree_hPoly_cameronExampleGraph`.
-/

public section

namespace Papers.arxiv_2602_12169

open SimpleGraph

/-! ### Definitions: Cameron–Walker Graphs, Star Triangles, and Bipartite Core -/

section Defs

variable {V W : Type*}

/-- A graph `G` is a **Cameron–Walker graph** if its induced matching number equals its matching
number (`ν(G) = μ(G)`). -/
def IsCameronWalker (G : SimpleGraph V) : Prop :=
  G.inducedMatchingNumber = G.matchingNumber

/-- Definitional expansion of `IsCameronWalker`. -/
lemma isCameronWalker_def (G : SimpleGraph V) :
    IsCameronWalker G = (G.inducedMatchingNumber = G.matchingNumber) := by rfl

/-- Graph isomorphisms preserve `IsCameronWalker`. -/
lemma Iso.isCameronWalker_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsCameronWalker G ↔ IsCameronWalker H := by
  rw [isCameronWalker_def, isCameronWalker_def, e.inducedMatchingNumber_eq, e.matchingNumber_eq]

/-- The **star triangle** graph with `m` triangles sharing center `Sum.inl ()`, realized as the
join of `K_1` with `m` disjoint copies of `K_2`. -/
def starTriangleGraph (m : ℕ) : SimpleGraph (Unit ⊕ Σ _ : Fin m, Fin 2) :=
  (⊤ : SimpleGraph Unit).join
    (SimpleGraph.disjointUnion (fun _ : Fin m ↦ (⊤ : SimpleGraph (Fin 2))))

/-- Definitional expansion of `starTriangleGraph`. -/
lemma starTriangleGraph_def (m : ℕ) :
    starTriangleGraph m =
      (⊤ : SimpleGraph Unit).join
        (SimpleGraph.disjointUnion (fun _ : Fin m ↦ (⊤ : SimpleGraph (Fin 2)))) := by rfl

/-- `G` is a **star triangle** if it is isomorphic to `starTriangleGraph m` for some `m ≥ 1`. -/
def IsStarTriangle (G : SimpleGraph V) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ Nonempty (G ≃g starTriangleGraph m)

/-- Definitional expansion of `IsStarTriangle`. -/
lemma isStarTriangle_def (G : SimpleGraph V) :
    IsStarTriangle G = (∃ m : ℕ, 1 ≤ m ∧ Nonempty (G ≃g starTriangleGraph m)) := by rfl

/-- `G` is a **star triangle with an even number of triangles**. -/
def IsStarTriangleWithEvenTriangles (G : SimpleGraph V) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ Even m ∧ Nonempty (G ≃g starTriangleGraph m)

/-- Definitional expansion of `IsStarTriangleWithEvenTriangles`. -/
lemma isStarTriangleWithEvenTriangles_def (G : SimpleGraph V) :
    IsStarTriangleWithEvenTriangles G =
      (∃ m : ℕ, 1 ≤ m ∧ Even m ∧ Nonempty (G ≃g starTriangleGraph m)) := by rfl

/-- Graph isomorphisms preserve `IsStarTriangle`. -/
lemma Iso.isStarTriangle_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsStarTriangle G ↔ IsStarTriangle H := by
  simp only [isStarTriangle_def]
  exact ⟨fun ⟨m, hm, ⟨f⟩⟩ ↦ ⟨m, hm, ⟨e.symm.trans f⟩⟩, fun ⟨m, hm, ⟨f⟩⟩ ↦ ⟨m, hm, ⟨e.trans f⟩⟩⟩

/-- Graph isomorphisms preserve `IsStarTriangleWithEvenTriangles`. -/
lemma Iso.isStarTriangleWithEvenTriangles_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsStarTriangleWithEvenTriangles G ↔ IsStarTriangleWithEvenTriangles H := by
  simp only [isStarTriangleWithEvenTriangles_def]
  exact ⟨fun ⟨m, hm, hev, ⟨f⟩⟩ ↦ ⟨m, hm, hev, ⟨e.symm.trans f⟩⟩,
    fun ⟨m, hm, hev, ⟨f⟩⟩ ↦ ⟨m, hm, hev, ⟨e.trans f⟩⟩⟩

/-- The number of triangles in a star triangle is uniquely determined by the vertex count. -/
lemma starTriangleGraph_eq_of_iso {m₁ m₂ : ℕ}
    (e : starTriangleGraph m₁ ≃g starTriangleGraph m₂) : m₁ = m₂ := by
  have hc := Fintype.card_congr e.toEquiv
  simp only [Fintype.card_sum, Fintype.card_unique, Fintype.card_sigma, Fintype.card_fin,
    Finset.sum_const, Finset.card_univ, smul_eq_mul] at hc
  omega

/-- A bipartite-core Cameron–Walker graph: a connected bipartite core `(U₀, V₀)` where every vertex
of `U₀` has at least one attached leaf in `L`, and `T` consists of pendant triangles attached to
vertices of `V₀`. -/
def IsCameronWalkerBipartiteCore (G : SimpleGraph V) : Prop :=
  ∃ U₀ V₀ L T : Set V,
    Disjoint U₀ V₀ ∧ Disjoint U₀ L ∧ Disjoint U₀ T ∧
    Disjoint V₀ L ∧ Disjoint V₀ T ∧ Disjoint L T ∧
    U₀ ∪ V₀ ∪ L ∪ T = Set.univ ∧
    U₀.Nonempty ∧ V₀.Nonempty ∧
    (G.induce (U₀ ∪ V₀)).Connected ∧
    (G.induce (U₀ ∪ V₀)).IsBipartiteWith {x | x.1 ∈ U₀} {x | x.1 ∈ V₀} ∧
    (∀ l ∈ L, G.IsLeaf l ∧ ∃ u ∈ U₀, G.Adj l u) ∧
    (∀ u ∈ U₀, ∃ l ∈ L, G.Adj u l) ∧
    (∀ y ∈ T, ∃ v ∈ V₀, ∃ y' ∈ T, y' ≠ y ∧ G.Adj y y' ∧ G.Adj y v ∧ G.Adj y' v ∧
      ∀ w, G.Adj y w → w = y' ∨ w = v)

/-- Definitional expansion of `IsCameronWalkerBipartiteCore`. -/
lemma isCameronWalkerBipartiteCore_def (G : SimpleGraph V) :
    IsCameronWalkerBipartiteCore G =
      (∃ U₀ V₀ L T : Set V,
        Disjoint U₀ V₀ ∧ Disjoint U₀ L ∧ Disjoint U₀ T ∧
        Disjoint V₀ L ∧ Disjoint V₀ T ∧ Disjoint L T ∧
        U₀ ∪ V₀ ∪ L ∪ T = Set.univ ∧
        U₀.Nonempty ∧ V₀.Nonempty ∧
        (G.induce (U₀ ∪ V₀)).Connected ∧
        (G.induce (U₀ ∪ V₀)).IsBipartiteWith {x | x.1 ∈ U₀} {x | x.1 ∈ V₀} ∧
        (∀ l ∈ L, G.IsLeaf l ∧ ∃ u ∈ U₀, G.Adj l u) ∧
        (∀ u ∈ U₀, ∃ l ∈ L, G.Adj u l) ∧
        (∀ y ∈ T, ∃ v ∈ V₀, ∃ y' ∈ T, y' ≠ y ∧ G.Adj y y' ∧ G.Adj y v ∧ G.Adj y' v ∧
          ∀ w, G.Adj y w → w = y' ∨ w = v)) := by rfl

end Defs

/-! ### Direct Classification of Cameron–Walker Graphs -/

section Classification

private lemma isStarGraph_of_center {V : Type*} {G : SimpleGraph V} (c : V)
    (hadj : ∀ v, v ≠ c → G.Adj c v) (hinc : ∀ u v, G.Adj u v → u = c ∨ v = c) :
    IsStarGraph G := by
  refine isStarGraph_iff.mpr ⟨c, ?_⟩
  ext a b; rw [SimpleGraph.starGraph_adj]
  refine ⟨fun hab ↦ ⟨hab.ne, hinc a b hab⟩, fun ⟨hne, hor⟩ ↦ ?_⟩
  rcases hor with rfl | rfl
  · exact hadj b hne.symm
  · exact (hadj a hne).symm

private lemma four_distinct_not_subset_three {α : Type*}
    {a b c d x y z : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ha : a = x ∨ a = y ∨ a = z) (hb : b = x ∨ b = y ∨ b = z)
    (hc : c = x ∨ c = y ∨ c = z) (hd : d = x ∨ d = y ∨ d = z) : False := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;>
    first | exact hab rfl | exact hac rfl | exact had rfl |
      exact hbc rfl | exact hbd rfl | exact hcd rfl

private lemma starTriangleGraph_not_adj_inl_inl {m : ℕ} (u v : Unit) :
    ¬ (starTriangleGraph m).Adj (Sum.inl u) (Sum.inl v) := by
  cases u; cases v; exact SimpleGraph.irrefl _

private lemma starTriangleGraph_adj_inl_inr {m : ℕ} (u : Unit) (p : Σ _ : Fin m, Fin 2) :
    (starTriangleGraph m).Adj (Sum.inl u) (Sum.inr p) := by
  rw [starTriangleGraph_def, SimpleGraph.join_adj]; exact Or.inr (Or.inr (Or.inl ⟨u, p, rfl, rfl⟩))

private lemma starTriangleGraph_adj_inr_inr {m : ℕ} (p q : Σ _ : Fin m, Fin 2) :
    (starTriangleGraph m).Adj (Sum.inr p) (Sum.inr q) ↔ p.1 = q.1 ∧ p.2 ≠ q.2 := by
  rcases p with ⟨i, a⟩; rcases q with ⟨j, b⟩
  rw [starTriangleGraph_def, SimpleGraph.join_adj]; simp [SimpleGraph.disjointUnion_adj]

private lemma matchingNumber_le_of_forall_matching {V : Type*} [Finite V] {G : SimpleGraph V}
    {m : ℕ}
    (h : ∀ (k : ℕ) (f g : Fin k → V), Function.Injective f → Function.Injective g →
      (∀ i j, f i ≠ g j) → (∀ i, G.Adj (f i) (g i)) → k ≤ m) :
    G.matchingNumber ≤ m := by
  rw [matchingNumber_le_iff]; intro j hj
  rcases cliqueUnion_two_isContained_iff.mp hj with ⟨f, g, hf, hg, hfg, hadj⟩
  exact h j f g hf hg hfg hadj

private lemma le_matchingNumber_of_disjoint_edges {V : Type*} [Finite V] {G : SimpleGraph V}
    {E : Set (Sym2 V)} (hsub : ∀ e ∈ E, e ∈ G.edgeSet)
    (hdisj : ∀ ⦃e₁⦄, e₁ ∈ E → ∀ ⦃e₂⦄, e₂ ∈ E → e₁ ≠ e₂ → ∀ ⦃v⦄, v ∈ e₁ → v ∉ e₂) :
    E.ncard ≤ G.matchingNumber := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let EF : Finset (Sym2 V) := (Set.toFinite E).toFinset
  have hEF : (EF : Set (Sym2 V)) = E := Set.Finite.coe_toFinset _
  rw [show E.ncard = EF.card by rw [← hEF, Set.ncard_coe_finset], le_matchingNumber_iff]
  let φ : Fin EF.card ≃ EF := (Finset.equivFin EF).symm
  let f : Fin EF.card → V := fun i ↦ ((φ i).1 : Sym2 V).out.1
  let g : Fin EF.card → V := fun i ↦ ((φ i).1 : Sym2 V).out.2
  have hf_mem : ∀ i, f i ∈ ((φ i).1 : Sym2 V) := fun i ↦ Sym2.out_fst_mem _
  have hg_mem : ∀ i, g i ∈ ((φ i).1 : Sym2 V) := fun i ↦ Sym2.out_snd_mem _
  have hadj : ∀ i : Fin EF.card, G.Adj (f i) (g i) := fun i ↦ by
    change s(f i, g i) ∈ G.edgeSet; rw [Sym2.mk_fst_out_snd_out (φ i).1]
    exact hsub _ (hEF ▸ (φ i).2)
  refine cliqueUnion_two_isContained_iff.mpr ⟨f, g, ?_, ?_, ?_, hadj⟩
  · intro i j hij; by_contra hne
    exact hdisj (hEF ▸ (φ i).2) (hEF ▸ (φ j).2) (fun h ↦ hne (φ.injective (Subtype.ext h)))
      (hf_mem i) (hij ▸ hf_mem j)
  · intro i j hij; by_contra hne
    exact hdisj (hEF ▸ (φ i).2) (hEF ▸ (φ j).2) (fun h ↦ hne (φ.injective (Subtype.ext h)))
      (hg_mem i) (hij ▸ hg_mem j)
  · intro i j hij
    by_cases hEq : i = j
    · subst hEq; exact G.ne_of_adj (hadj i) hij
    · exact hdisj (hEF ▸ (φ i).2) (hEF ▸ (φ j).2) (fun h ↦ hEq (φ.injective (Subtype.ext h)))
        (hf_mem i) (hij ▸ hg_mem j)

private lemma isCameronWalker_of_isStarGraph {V : Type*} [Finite V] {G : SimpleGraph V}
    (hstar : IsStarGraph G) : IsCameronWalker G := by
  rw [isCameronWalker_def]
  apply le_antisymm G.inducedMatchingNumber_le_matchingNumber
  by_cases hbot : G = ⊥
  · subst hbot; simp
  · refine le_trans ?_ (inducedMatchingNumber_pos_iff.mpr hbot)
    obtain ⟨c, rfl⟩ := isStarGraph_iff.mp hstar
    refine matchingNumber_le_of_forall_matching fun k f g hf hg hfg hadj ↦ ?_
    by_contra hgt
    let i0 : Fin k := ⟨0, by omega⟩; let i1 : Fin k := ⟨1, by omega⟩
    have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    rcases (SimpleGraph.starGraph_adj.mp (hadj i0)).2 with h0 | h0 <;>
      rcases (SimpleGraph.starGraph_adj.mp (hadj i1)).2 with h1 | h1
    · exact hne (hf (h0.trans h1.symm))
    · exact hfg i0 i1 (h0.trans h1.symm)
    · exact hfg i1 i0 (h1.trans h0.symm)
    · exact hne (hg (h0.trans h1.symm))

private lemma isCameronWalker_starTriangleGraph (m : ℕ) :
    IsCameronWalker (starTriangleGraph m) := by
  classical
  rw [isCameronWalker_def]
  apply le_antisymm (starTriangleGraph m).inducedMatchingNumber_le_matchingNumber
  let base : Fin m → Sym2 (Unit ⊕ Σ _ : Fin m, Fin 2) :=
    fun i ↦ s(Sum.inr ⟨i, 0⟩, Sum.inr ⟨i, 1⟩)
  have hbase_inj : Function.Injective base := fun i j hij ↦ by
    dsimp only [base] at hij; rw [Sym2.eq_iff] at hij
    rcases hij with ⟨h, _⟩ | ⟨h, _⟩ <;> exact congrArg Sigma.fst (Sum.inr.inj h)
  have hM : (starTriangleGraph m).IsInducedMatching (Set.range base) := by
    refine isInducedMatching_iff.mpr ⟨?_, ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact (starTriangleGraph_adj_inr_inr ⟨i, 0⟩ ⟨i, 1⟩).mpr ⟨rfl, Fin.zero_ne_one⟩
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne u hu v hv
      have hij : i ≠ j := fun h ↦ hne (congrArg base h)
      rcases Sym2.mem_iff.mp hu with rfl | rfl <;> rcases Sym2.mem_iff.mp hv with rfl | rfl <;>
        exact ⟨fun h ↦ hij (congrArg Sigma.fst (Sum.inr.inj h)),
          fun hadj ↦ hij ((starTriangleGraph_adj_inr_inr _ _).mp hadj).1⟩
  have hlow : m ≤ (starTriangleGraph m).inducedMatchingNumber := by
    have hc : (Set.range base).ncard = m := by
      rw [← Set.image_univ, Set.ncard_image_of_injective _ hbase_inj, Set.ncard_univ, Nat.card_fin]
    have hle := hM.ncard_le_inducedMatchingNumber
    rwa [hc] at hle
  refine le_trans (matchingNumber_le_of_forall_matching fun k f g hf hg hfg hadj ↦ ?_) hlow
  have hex : ∀ r : Fin k, ∃ i : Fin m,
      (f r = Sum.inl () ∨ f r = Sum.inr ⟨i, 0⟩ ∨ f r = Sum.inr ⟨i, 1⟩) ∧
      (g r = Sum.inl () ∨ g r = Sum.inr ⟨i, 0⟩ ∨ g r = Sum.inr ⟨i, 1⟩) := by
    intro r
    have hfin2 : ∀ (i : Fin m) (a : Fin 2),
        (Sum.inr ⟨i, a⟩ : Unit ⊕ Σ _ : Fin m, Fin 2) = Sum.inr ⟨i, 0⟩ ∨
        (Sum.inr ⟨i, a⟩ : Unit ⊕ Σ _ : Fin m, Fin 2) = Sum.inr ⟨i, 1⟩ := fun i a ↦ by
      fin_cases a <;> simp
    cases hfr : f r with
    | inl u =>
      cases u; cases hgr : g r with
      | inl v => cases v; exact absurd (hfr.trans hgr.symm) (hfg r r)
      | inr p => exact ⟨p.1, Or.inl rfl, Or.inr (hfin2 p.1 p.2)⟩
    | inr p =>
      cases hgr : g r with
      | inl v => cases v; exact ⟨p.1, Or.inr (hfin2 p.1 p.2), Or.inl rfl⟩
      | inr q =>
        have hr := hadj r; rw [hfr, hgr, starTriangleGraph_adj_inr_inr] at hr
        exact ⟨p.1, Or.inr (hfin2 p.1 p.2), Or.inr (hr.1 ▸ hfin2 q.1 q.2)⟩
  let idx : Fin k → Fin m := fun r ↦ Classical.choose (hex r)
  have hinj : Function.Injective idx := fun r₁ r₂ hEq ↦ by
    by_contra hne
    have h1 := Classical.choose_spec (hex r₁)
    have h2 := Classical.choose_spec (hex r₂)
    dsimp only [idx] at hEq; rw [← hEq] at h2
    exact four_distinct_not_subset_three (hfg r₁ r₁) (fun h ↦ hne (hf h)) (hfg r₁ r₂)
      (fun h ↦ hfg r₂ r₁ h.symm) (fun h ↦ hne (hg h)) (hfg r₂ r₂) h1.1 h1.2 h2.1 h2.2
  simpa using Fintype.card_le_of_injective idx hinj

private lemma triangle_partner_unique {V : Type*} {G : SimpleGraph V}
    {V₀ T : Set V} (hVT : Disjoint V₀ T)
    (hT : ∀ y ∈ T, ∃ v ∈ V₀, ∃ y' ∈ T, y' ≠ y ∧ G.Adj y y' ∧ G.Adj y v ∧ G.Adj y' v ∧
      ∀ w, G.Adj y w → w = y' ∨ w = v)
    {y v y' : V} (hy : y ∈ T) (hv : v ∈ V₀) (hy' : y' ∈ T)
    (hyy' : G.Adj y y') (hy'v : G.Adj y' v) :
    ∀ w, G.Adj y' w → w = y ∨ w = v := by
  obtain ⟨v₂, hv₂, y₂, hy₂, _, _, _, _, hnbr₂⟩ := hT y' hy'
  have hy_eq : y = y₂ :=
    (hnbr₂ y hyy'.symm).resolve_right (fun h ↦ Set.disjoint_right.mp hVT hy (h ▸ hv₂))
  have hv_eq : v = v₂ :=
    (hnbr₂ v hy'v).resolve_left (fun h ↦ Set.disjoint_left.mp hVT hv (h ▸ hy₂))
  intro w hw; rw [hy_eq, hv_eq]; exact hnbr₂ w hw

private lemma isCameronWalker_of_bipartiteCore {V : Type*} [Finite V] {G : SimpleGraph V}
    (hcore : IsCameronWalkerBipartiteCore G) : IsCameronWalker G := by
  classical
  rw [isCameronWalker_def]
  apply le_antisymm G.inducedMatchingNumber_le_matchingNumber
  rw [isCameronWalkerBipartiteCore_def] at hcore
  obtain ⟨U₀, V₀, L, T, hUV, hUL, hUT, hVL, hVT, hLT, huniv, _, _, _, hbip, hL, hU, hT⟩ := hcore
  have hU_ind : ∀ u₁ ∈ U₀, ∀ u₂ ∈ U₀, ¬ G.Adj u₁ u₂ := fun u₁ hu₁ u₂ hu₂ hadj ↦ by
    rcases hbip.mem_of_adj (show (G.induce (U₀ ∪ V₀)).Adj ⟨u₁, Or.inl hu₁⟩ ⟨u₂, Or.inl hu₂⟩
      from hadj) with ⟨_, h⟩ | ⟨h, _⟩
    · exact Set.disjoint_left.mp hUV hu₂ h
    · exact Set.disjoint_left.mp hUV hu₁ h
  have hV_ind : ∀ v₁ ∈ V₀, ∀ v₂ ∈ V₀, ¬ G.Adj v₁ v₂ := fun v₁ hv₁ v₂ hv₂ hadj ↦ by
    rcases hbip.mem_of_adj (show (G.induce (U₀ ∪ V₀)).Adj ⟨v₁, Or.inr hv₁⟩ ⟨v₂, Or.inr hv₂⟩
      from hadj) with ⟨h, _⟩ | ⟨_, h⟩
    · exact Set.disjoint_right.mp hUV hv₁ h
    · exact Set.disjoint_right.mp hUV hv₂ h
  have hL_nbr : ∀ l ∈ L, ∀ w, G.Adj l w → w ∈ U₀ := fun l hl w hlw ↦ by
    obtain ⟨hleaf, u, hu, hlu⟩ := hL l hl
    rw [SimpleGraph.isLeaf_def] at hleaf; obtain ⟨_, _, hz⟩ := hleaf
    exact ((hz w hlw).trans (hz u hlu).symm) ▸ hu
  have hT_nbr : ∀ y ∈ T, ∀ w, G.Adj y w → w ∈ T ∨ w ∈ V₀ := fun y hy w hyw ↦ by
    obtain ⟨v, hv, y', hy', _, _, _, _, hnbr⟩ := hT y hy
    exact (hnbr w hyw).elim (fun h ↦ Or.inl (h ▸ hy')) (fun h ↦ Or.inr (h ▸ hv))
  let leafOf : U₀ → V := fun u ↦ Classical.choose (hU u.1 u.2)
  have hleafOf_mem : ∀ u : U₀, leafOf u ∈ L := fun u ↦ (Classical.choose_spec (hU u.1 u.2)).1
  have hleafOf_adj : ∀ u : U₀, G.Adj u.1 (leafOf u) :=
    fun u ↦ (Classical.choose_spec (hU u.1 u.2)).2
  let M₁ : Set (Sym2 V) := Set.range fun u : U₀ ↦ s(u.1, leafOf u)
  let P : Set (Sym2 V) := {e | ∃ y ∈ T, ∃ y' ∈ T, y' ≠ y ∧ G.Adj y y' ∧ e = s(y, y')}
  have hM₁_inj : Function.Injective (fun u : U₀ ↦ s(u.1, leafOf u)) := fun u₁ u₂ hEq ↦ by
    rcases Sym2.eq_iff.mp hEq with ⟨h, _⟩ | ⟨h, _⟩
    · exact Subtype.ext h
    · exact absurd (h ▸ hleafOf_mem u₂) (Set.disjoint_left.mp hUL u₁.2)
  have hdisj_MP : Disjoint M₁ P :=
    Set.disjoint_left.mpr fun _ ⟨u, hu⟩ ⟨y, hy, y', hy', _, _, he⟩ ↦ by
      rw [← hu, Sym2.eq_iff] at he
      rcases he with ⟨h, _⟩ | ⟨h, _⟩
      · exact Set.disjoint_left.mp hUT u.2 (h ▸ hy)
      · exact Set.disjoint_left.mp hUT u.2 (h ▸ hy')
  have hpair_eq : ∀ {x z w : V}, x ∈ T → z ∈ T → w ∈ T → G.Adj x z → G.Adj x w → w = z :=
    fun hx hz hw hxz hxw ↦ by
      obtain ⟨v, hv, _, _, _, _, _, _, hnbr⟩ := hT _ hx
      exact ((hnbr _ hxw).resolve_right (fun h ↦ Set.disjoint_left.mp hVT (h ▸ hv) hw)).trans
        ((hnbr _ hxz).resolve_right (fun h ↦ Set.disjoint_left.mp hVT (h ▸ hv) hz)).symm
  have hUL_vs_T : ∀ {a b : V}, (a ∈ U₀ ∨ a ∈ L) → b ∈ T → a ≠ b ∧ ¬ G.Adj a b := fun ha hb ↦
    ⟨fun h ↦ ha.elim (fun hU' ↦ Set.disjoint_left.mp hUT hU' (h ▸ hb))
      (fun hL' ↦ Set.disjoint_left.mp hLT hL' (h ▸ hb)),
     fun hadj ↦ (hT_nbr _ hb _ hadj.symm).elim
      (fun haT ↦ ha.elim (Set.disjoint_left.mp hUT · haT) (Set.disjoint_left.mp hLT · haT))
      (fun haV ↦ ha.elim (Set.disjoint_left.mp hUV · haV) (Set.disjoint_right.mp hVL · haV))⟩
  have hM_ind : G.IsInducedMatching (M₁ ∪ P) := by
    refine isInducedMatching_iff.mpr ⟨?_, ?_⟩
    · rintro e (⟨u, rfl⟩ | ⟨_, _, _, _, _, hyy', rfl⟩)
      · exact hleafOf_adj u
      · exact hyy'
    · rintro e₁ he₁ e₂ he₂ hne a ha b hb
      rcases he₁ with ⟨u₁, rfl⟩ | ⟨y₁, hy₁, y₁', hy₁', _, hyy₁, rfl⟩ <;>
        rcases he₂ with ⟨u₂, rfl⟩ | ⟨y₂, hy₂, y₂', hy₂', _, hyy₂, rfl⟩
      · have hu_val : u₁.1 ≠ u₂.1 :=
          fun h ↦ hne (congrArg (fun u : U₀ ↦ s(u.1, leafOf u)) (Subtype.ext h))
        have hl_uniq : ∀ (u : U₀) w, G.Adj (leafOf u) w → w = u.1 := fun u w hw ↦ by
          obtain ⟨hleaf, _⟩ := hL _ (hleafOf_mem u)
          rw [SimpleGraph.isLeaf_def] at hleaf; obtain ⟨_, _, hz⟩ := hleaf
          exact (hz w hw).trans (hz u.1 (hleafOf_adj u).symm).symm
        rcases Sym2.mem_iff.mp ha with rfl | rfl <;> rcases Sym2.mem_iff.mp hb with rfl | rfl
        · exact ⟨hu_val, hU_ind _ u₁.2 _ u₂.2⟩
        · exact ⟨fun h ↦ Set.disjoint_left.mp hUL u₁.2 (h ▸ hleafOf_mem u₂),
            fun h ↦ hu_val (hl_uniq u₂ u₁.1 h.symm)⟩
        · exact ⟨fun h ↦ Set.disjoint_right.mp hUL (hleafOf_mem u₁) (h ▸ u₂.2),
            fun h ↦ hu_val.symm (hl_uniq u₁ u₂.1 h)⟩
        · exact ⟨fun h ↦ hu_val (hl_uniq u₁ u₂.1 (h ▸ (hleafOf_adj u₂).symm)).symm,
            fun h ↦ Set.disjoint_right.mp hUL (hleafOf_mem u₂) (hl_uniq u₁ _ h ▸ u₁.2)⟩
      · exact hUL_vs_T ((Sym2.mem_iff.mp ha).elim (fun h ↦ Or.inl (h ▸ u₁.2))
            (fun h ↦ Or.inr (h ▸ hleafOf_mem u₁)))
          ((Sym2.mem_iff.mp hb).elim (fun h ↦ h ▸ hy₂) (fun h ↦ h ▸ hy₂'))
      · have h := hUL_vs_T ((Sym2.mem_iff.mp hb).elim (fun h ↦ Or.inl (h ▸ u₂.2))
            (fun h ↦ Or.inr (h ▸ hleafOf_mem u₂)))
          ((Sym2.mem_iff.mp ha).elim (fun h ↦ h ▸ hy₁) (fun h ↦ h ▸ hy₁'))
        exact ⟨h.1.symm, fun hadj ↦ h.2 hadj.symm⟩
      · have hne_pair : ∀ {x₁ x₁' x₂ x₂' : V}, x₁ ∈ T → x₁' ∈ T → x₂ ∈ T → x₂' ∈ T →
            G.Adj x₁ x₁' → G.Adj x₂ x₂' → s(x₁, x₁') ≠ s(x₂, x₂') → x₁ ≠ x₂ ∧ ¬ G.Adj x₁ x₂ :=
          fun hx₁ hx₁' hx₂ hx₂' h1 h2 hne' ↦
            ⟨fun h ↦ hne' (by subst h; rw [hpair_eq hx₁ hx₂' hx₁' h2 h1]),
             fun h ↦ hne' (by
              rw [← hpair_eq hx₁ hx₁' hx₂ h1 h, ← hpair_eq hx₂ hx₂' hx₁ h2 h.symm, Sym2.eq_swap])⟩
        rcases Sym2.mem_iff.mp ha with rfl | rfl <;> rcases Sym2.mem_iff.mp hb with rfl | rfl
        · exact hne_pair hy₁ hy₁' hy₂ hy₂' hyy₁ hyy₂ hne
        · exact hne_pair hy₁ hy₁' hy₂' hy₂ hyy₁ hyy₂.symm (by simpa [Sym2.eq_swap] using hne)
        · exact hne_pair hy₁' hy₁ hy₂ hy₂' hyy₁.symm hyy₂ (by simpa [Sym2.eq_swap] using hne)
        · exact hne_pair hy₁' hy₁ hy₂' hy₂ hyy₁.symm hyy₂.symm (by simpa [Sym2.eq_swap] using hne)
  have hlow : U₀.ncard + P.ncard ≤ G.inducedMatchingNumber := by
    have hM₁_card : M₁.ncard = U₀.ncard := by
      dsimp only [M₁]
      rw [← Set.image_univ, Set.ncard_image_of_injective _ hM₁_inj, Set.ncard_univ,
        Nat.card_coe_set_eq]
    rw [← hM₁_card, ← Set.ncard_union_eq hdisj_MP (Set.toFinite _) (Set.toFinite _)]
    exact hM_ind.ncard_le_inducedMatchingNumber
  refine le_trans (matchingNumber_le_of_forall_matching fun k f g hf hg hfg hadj ↦ ?_) hlow
  have hT_base : ∀ y ∈ T, ∃ e ∈ P, y ∈ e := fun y hy ↦ by
    obtain ⟨_, _, y', hy', hne, hyy', _⟩ := hT y hy
    exact ⟨s(y, y'), ⟨y, hy, y', hy', hne, hyy', rfl⟩, Sym2.mem_mk_left y y'⟩
  have hedge_class : ∀ r : Fin k, (f r ∈ U₀ ∨ g r ∈ U₀) ∨ (f r ∈ T ∨ g r ∈ T) := fun r ↦ by
    by_cases hfu : f r ∈ U₀; · exact Or.inl (Or.inl hfu)
    by_cases hgu : g r ∈ U₀; · exact Or.inl (Or.inr hgu)
    have hfnL : f r ∉ L := fun hfL ↦ hgu (hL_nbr _ hfL _ (hadj r))
    have hgnL : g r ∉ L := fun hgL ↦ hfu (hL_nbr _ hgL _ (hadj r).symm)
    rcases (huniv ▸ Set.mem_univ (f r) : f r ∈ U₀ ∪ V₀ ∪ L ∪ T) with ((h | hfV) | h) | hfT
    · exact absurd h hfu
    · rcases (huniv ▸ Set.mem_univ (g r) : g r ∈ U₀ ∪ V₀ ∪ L ∪ T) with ((h | hgV) | h) | hgT
      · exact absurd h hgu
      · exact absurd (hadj r) (hV_ind _ hfV _ hgV)
      · exact absurd h hgnL
      · exact Or.inr (Or.inr hgT)
    · exact absurd h hfnL
    · exact Or.inr (Or.inl hfT)
  let φ : Fin k → U₀ ⊕ P := fun r ↦
    if hfU : f r ∈ U₀ then Sum.inl ⟨f r, hfU⟩
    else if hgU : g r ∈ U₀ then Sum.inl ⟨g r, hgU⟩
    else if hfT : f r ∈ T then
      Sum.inr ⟨Classical.choose (hT_base (f r) hfT), (Classical.choose_spec (hT_base (f r) hfT)).1⟩
    else
      have hgT : g r ∈ T := by rcases hedge_class r with (h | h) | (h | h) <;> tauto
      Sum.inr ⟨Classical.choose (hT_base (g r) hgT), (Classical.choose_spec (hT_base (g r) hgT)).1⟩
  have hφ_inj : Function.Injective φ := fun r₁ r₂ hEq ↦ by
    by_contra hne
    cases hφ₁ : φ r₁ with
    | inl u =>
      have hφ₂ : φ r₂ = Sum.inl u := hEq.symm.trans hφ₁
      have hU_end : ∀ r, φ r = Sum.inl u → f r = u.1 ∨ g r = u.1 := fun r hr ↦ by
        dsimp only [φ] at hr; split_ifs at hr with ha hb
        · exact Or.inl (congrArg Subtype.val (Sum.inl.inj hr))
        · exact Or.inr (congrArg Subtype.val (Sum.inl.inj hr))
      rcases hU_end r₁ hφ₁ with h1 | h1 <;> rcases hU_end r₂ hφ₂ with h2 | h2
      · exact hne (hf (h1.trans h2.symm))
      · exact hfg r₁ r₂ (h1.trans h2.symm)
      · exact hfg r₂ r₁ (h2.trans h1.symm)
      · exact hne (hg (h1.trans h2.symm))
    | inr e =>
      have hφ₂ : φ r₂ = Sum.inr e := hEq.symm.trans hφ₁
      obtain ⟨y, hy, y', hy', _, hyy', he_eq⟩ := e.2
      obtain ⟨v, hv, y₀, _, _, _, _, hy₀v, hnbr_y⟩ := hT y hy
      obtain rfl : y' = y₀ :=
        (hnbr_y y' hyy').resolve_right (fun h ↦ Set.disjoint_left.mp hVT (h ▸ hv) hy')
      have hnbr_y' := triangle_partner_unique hVT hT hy hv hy' hyy' hy₀v
      have hend : ∀ r, φ r = Sum.inr e →
          (f r = y ∨ f r = y' ∨ f r = v) ∧ (g r = y ∨ g r = y' ∨ g r = v) := fun r hr ↦ by
        have hmem_e : f r ∈ s(y, y') ∨ g r ∈ s(y, y') := by
          rw [← he_eq]; dsimp only [φ] at hr; split_ifs at hr with h1 h2 h3
          · exact Or.inl ((congrArg Subtype.val (Sum.inr.inj hr).symm) ▸
              (Classical.choose_spec (hT_base (f r) h3)).2)
          · have hgT : g r ∈ T := by rcases hedge_class r with (h | h) | (h | h) <;> tauto
            exact Or.inr ((congrArg Subtype.val (Sum.inr.inj hr).symm) ▸
              (Classical.choose_spec (hT_base (g r) hgT)).2)
        rcases hmem_e with hm | hm
        · rcases Sym2.mem_iff.mp hm with h | h
          · exact ⟨Or.inl h, Or.inr (hnbr_y _ (h ▸ hadj r))⟩
          · exact ⟨Or.inr (Or.inl h), (hnbr_y' _ (h ▸ hadj r)).imp id Or.inr⟩
        · rcases Sym2.mem_iff.mp hm with h | h
          · exact ⟨Or.inr (hnbr_y _ (h ▸ (hadj r).symm)), Or.inl h⟩
          · exact ⟨(hnbr_y' _ (h ▸ (hadj r).symm)).imp id Or.inr, Or.inr (Or.inl h)⟩
      have h1 := hend r₁ hφ₁; have h2 := hend r₂ hφ₂
      exact four_distinct_not_subset_three (hfg r₁ r₁) (fun h ↦ hne (hf h)) (hfg r₁ r₂)
        (fun h ↦ hfg r₂ r₁ h.symm) (fun h ↦ hne (hg h)) (hfg r₂ r₂) h1.1 h1.2 h2.1 h2.2
  have hle := Nat.card_le_card_of_injective φ hφ_inj
  rwa [Nat.card_fin, Nat.card_sum, Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hle

private lemma matchingNumber_ge_two_of_disjoint_edges {V : Type*} [Finite V] {G : SimpleGraph V}
    {a b c d : V} (hab : G.Adj a b) (hcd : G.Adj c d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) : 2 ≤ G.matchingNumber := by
  have hne : s(a, b) ≠ s(c, d) := fun h ↦
    (Sym2.eq_iff.mp h).elim (fun h' ↦ hac h'.1) (fun h' ↦ had h'.1)
  have h2 := le_matchingNumber_of_disjoint_edges (G := G) (E := {s(a, b), s(c, d)})
    (fun e he ↦ (Set.mem_insert_iff.mp he).elim (fun h ↦ h ▸ hab)
      (fun h ↦ (Set.mem_singleton_iff.mp h) ▸ hcd))
    (fun e₁ he₁ e₂ he₂ hne' v hv₁ hv₂ ↦ by
      rcases Set.mem_insert_iff.mp he₁ with rfl | he₁ <;>
        rcases Set.mem_insert_iff.mp he₂ with rfl | he₂
      · exact absurd rfl hne'
      · rw [Set.mem_singleton_iff.mp he₂] at hv₂
        rcases Sym2.mem_iff.mp hv₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hv₂ with h | h <;>
          first | exact hac h | exact had h | exact hbc h | exact hbd h
      · rw [Set.mem_singleton_iff.mp he₁] at hv₁
        rcases Sym2.mem_iff.mp hv₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hv₂ with h | h <;>
          first | exact hac h.symm | exact had h.symm | exact hbc h.symm | exact hbd h.symm
      · exact absurd ((Set.mem_singleton_iff.mp he₁).trans (Set.mem_singleton_iff.mp he₂).symm)
          hne')
  rwa [Set.ncard_pair hne] at h2

private lemma matchingNumber_eq_one_cases {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hμ : G.matchingNumber = 1) :
    IsStarGraph G ∨ IsStarTriangle G := by
  classical
  by_cases htri : ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj a c
  · right; obtain ⟨a, b, c, hab, hbc, hac⟩ := htri
    have hstep : ∀ {u w : V}, (u = a ∨ u = b ∨ u = c) → G.Adj u w → w = a ∨ w = b ∨ w = c := by
      intro u w hu huw; by_contra hw; push Not at hw
      rcases hu with rfl | rfl | rfl
      · have := matchingNumber_ge_two_of_disjoint_edges huw hbc hab.ne hac.ne hw.2.1 hw.2.2; omega
      · have := matchingNumber_ge_two_of_disjoint_edges huw hac hab.ne.symm hbc.ne hw.1 hw.2.2
        omega
      · have := matchingNumber_ge_two_of_disjoint_edges huw hab hac.ne.symm hbc.ne.symm hw.1 hw.2.1
        omega
    have hall : ∀ x : V, x = a ∨ x = b ∨ x = c := fun x ↦ by
      obtain ⟨p⟩ := hconn a x
      have hwalk : ∀ {u v : V}, G.Walk u v → (u = a ∨ u = b ∨ u = c) → v = a ∨ v = b ∨ v = c :=
        fun q ↦ by induction q with
          | nil => exact id
          | cons hadj _ ih => exact fun hu ↦ ih (hstep hu hadj)
      exact hwalk p (Or.inl rfl)
    rw [isStarTriangle_def]; refine ⟨1, le_rfl, ?_⟩
    let ψ : (Unit ⊕ Σ _ : Fin 1, Fin 2) → V
      | Sum.inl () => a | Sum.inr ⟨_, 0⟩ => b | Sum.inr ⟨_, 1⟩ => c
    have hψ_inj : Function.Injective ψ := by
      rintro (u | ⟨i, x⟩) (v | ⟨j, y⟩) hEq
      · cases u; cases v; rfl
      · cases u; fin_cases j; fin_cases y
        · exact absurd hEq hab.ne
        · exact absurd hEq hac.ne
      · cases v; fin_cases i; fin_cases x
        · exact absurd hEq hab.ne.symm
        · exact absurd hEq hac.ne.symm
      · fin_cases i; fin_cases j; fin_cases x <;> fin_cases y
        · rfl
        · exact absurd hEq hbc.ne
        · exact absurd hEq hbc.ne.symm
        · rfl
    have hψ_surj : Function.Surjective ψ := fun x ↦
      (hall x).elim (fun h ↦ ⟨Sum.inl (), h.symm⟩) fun h ↦
        h.elim (fun h' ↦ ⟨Sum.inr ⟨0, 0⟩, h'.symm⟩) (fun h' ↦ ⟨Sum.inr ⟨0, 1⟩, h'.symm⟩)
    refine ⟨(show starTriangleGraph 1 ≃g G from
      { toEquiv := Equiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩, map_rel_iff' := ?_ }).symm⟩
    rintro (u | ⟨i, x⟩) (v | ⟨j, y⟩)
    · cases u; cases v
      exact iff_of_false (SimpleGraph.irrefl _) (starTriangleGraph_not_adj_inl_inl () ())
    · cases u; fin_cases j; fin_cases y
      · exact iff_of_true hab (starTriangleGraph_adj_inl_inr () ⟨0, 0⟩)
      · exact iff_of_true hac (starTriangleGraph_adj_inl_inr () ⟨0, 1⟩)
    · cases v; fin_cases i; fin_cases x
      · exact iff_of_true hab.symm (starTriangleGraph_adj_inl_inr () ⟨0, 0⟩).symm
      · exact iff_of_true hac.symm (starTriangleGraph_adj_inl_inr () ⟨0, 1⟩).symm
    · change G.Adj (ψ (Sum.inr ⟨i, x⟩)) (ψ (Sum.inr ⟨j, y⟩)) ↔ _
      rw [starTriangleGraph_adj_inr_inr]; fin_cases i; fin_cases j; fin_cases x <;> fin_cases y
      · simp [ψ]
      · exact iff_of_true hbc ⟨rfl, Fin.zero_ne_one⟩
      · exact iff_of_true hbc.symm ⟨rfl, Fin.zero_ne_one.symm⟩
      · simp [ψ]
  · left
    obtain ⟨a, b, hab⟩ := ne_bot_iff_exists_adj.mp (matchingNumber_pos_iff.mp (by rw [hμ]))
    have hleaf_or : (∀ w, G.Adj b w → w = a) ∨ (∀ w, G.Adj a w → w = b) := by
      by_contra hboth; push Not at hboth; obtain ⟨⟨d, hbd, hda⟩, ⟨c, hac, hcb⟩⟩ := hboth
      have hcd : c ≠ d := fun h ↦ htri ⟨a, b, c, hab, h ▸ hbd, hac⟩
      have := matchingNumber_ge_two_of_disjoint_edges hac hbd hab.ne hda.symm hcb hcd; omega
    have hstar_of : ∀ x y : V, G.Adj x y → (∀ w, G.Adj y w → w = x) → IsStarGraph G := by
      intro x y hxy hy_only
      have hinc : ∀ u v : V, G.Adj u v → u = x ∨ v = x := fun u v huv ↦ by
        by_contra hnot; push Not at hnot
        have := matchingNumber_ge_two_of_disjoint_edges hxy huv hnot.1.symm hnot.2.symm
          (fun h ↦ hnot.2 (hy_only v (h.symm ▸ huv)))
          (fun h ↦ hnot.1 (hy_only u (h.symm ▸ huv.symm))); omega
      refine isStarGraph_of_center x (fun v hv ↦ ?_) hinc
      obtain ⟨p⟩ := hconn v x
      cases p with
      | nil => exact absurd rfl hv
      | @cons _ w _ hvw _ => exact (hinc v w hvw).elim (absurd · hv) (fun h ↦ h ▸ hvw.symm)
    exact hleaf_or.elim (hstar_of a b hab) (hstar_of b a hab.symm)

private lemma walk_induce_bipartiteCore {V : Type*} {G : SimpleGraph V}
    {U₀ V₀ L T : Set V} (hUT : Disjoint U₀ T) (hVT : Disjoint V₀ T)
    (huniv : U₀ ∪ V₀ ∪ L ∪ T = Set.univ)
    (hL : ∀ l ∈ L, G.IsLeaf l ∧ ∃ u ∈ U₀, G.Adj l u)
    (hT : ∀ y ∈ T, ∃ v ∈ V₀, ∃ y' ∈ T, y' ≠ y ∧ G.Adj y y' ∧ G.Adj y v ∧ G.Adj y' v ∧
      ∀ w, G.Adj y w → w = y' ∨ w = v) :
    ∀ n : ℕ, ∀ (a b : V) (ha : a ∈ U₀ ∪ V₀) (hb : b ∈ U₀ ∪ V₀) (p : G.Walk a b),
      p.length ≤ n → (G.induce (U₀ ∪ V₀)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  intro n; induction n with
  | zero =>
    intro a b ha hb p hp
    cases p with
    | nil => exact Reachable.refl (⟨a, ha⟩ : (U₀ ∪ V₀ : Set V))
    | cons _ _ => simp at hp
  | succ n ih =>
    intro a b ha hb p hp
    cases p with
    | nil => exact Reachable.refl (⟨a, ha⟩ : (U₀ ∪ V₀ : Set V))
    | @cons _ z _ haz p' =>
      by_cases hz : z ∈ U₀ ∪ V₀
      · exact (show (G.induce (U₀ ∪ V₀)).Adj ⟨a, ha⟩ ⟨z, hz⟩ from haz).reachable.trans
          (ih z b hz hb p' (by simpa using hp))
      · have hzLT : z ∈ L ∨ z ∈ T := by
          rcases (huniv ▸ Set.mem_univ z : z ∈ U₀ ∪ V₀ ∪ L ∪ T) with ((h | h) | h) | h
          · exact absurd (Or.inl h) hz
          · exact absurd (Or.inr h) hz
          · exact Or.inl h
          · exact Or.inr h
        rcases hzLT with hzL | hzT
        · cases p' with
          | nil => exact absurd hb hz
          | @cons _ w _ hzw p'' =>
            obtain ⟨hleaf, _⟩ := hL z hzL
            rw [SimpleGraph.isLeaf_def] at hleaf; obtain ⟨_, _, hq⟩ := hleaf
            have hwa : w = a := (hq w hzw).trans (hq a haz.symm).symm; subst w
            exact ih a b ha hb p'' (by simp at hp; omega)
        · obtain ⟨v, hv, z', hz', _, hzz', hzv, hz'v, hnbr_z⟩ := hT z hzT
          have hnbr_z' := triangle_partner_unique hVT hT hzT hv hz' hzz' hz'v
          have hva : v = a := ((hnbr_z a haz.symm).resolve_left fun h ↦ ha.elim
            (Set.disjoint_left.mp hUT · (h ▸ hz')) (Set.disjoint_left.mp hVT · (h ▸ hz'))).symm
          subst v
          cases p' with
          | nil => exact absurd hb hz
          | @cons _ d _ hzd p1 =>
            rcases hnbr_z d hzd with rfl | hda
            · cases p1 with
              | nil =>
                exact False.elim (hb.elim (Set.disjoint_left.mp hUT · hz')
                  (Set.disjoint_left.mp hVT · hz'))
              | @cons _ e _ hz'e p2 =>
                rcases hnbr_z' e hz'e with rfl | hea
                · exact ih a b ha hb (Walk.cons haz p2) (by simp at hp ⊢; omega)
                · subst e; exact ih a b ha hb p2 (by simp at hp; omega)
            · subst d; exact ih a b ha hb p1 (by simp at hp; omega)

/-- **Cameron–Walker Classification Theorem**: a finite connected simple graph `G` satisfies
`ν(G) = μ(G)` if and only if `G` is a star graph, a star triangle, or a bipartite-core
Cameron–Walker graph. -/
theorem cameronWalker_iff {V : Type*} [Finite V] (G : SimpleGraph V) (hconn : G.Connected) :
    IsCameronWalker G ↔
      IsStarGraph G ∨ IsStarTriangle G ∨ IsCameronWalkerBipartiteCore G := by
  classical
  let : Fintype V := Fintype.ofFinite V
  constructor
  · intro hCW; rw [isCameronWalker_def] at hCW
    by_cases h0 : G.matchingNumber = 0
    · left; have hbot : G = ⊥ := matchingNumber_eq_zero_iff.mp h0
      have hsub : Subsingleton V := ⟨fun x y ↦ by
        obtain ⟨p⟩ := hconn x y
        cases p with | nil => rfl | cons hadj _ => rw [hbot] at hadj; exact False.elim hadj⟩
      obtain ⟨c⟩ := hconn.nonempty
      exact isStarGraph_of_center c (fun v hv ↦ absurd (Subsingleton.elim v c) hv)
        (fun _ _ h ↦ by rw [hbot] at h; exact False.elim h)
    · by_cases h1 : G.matchingNumber = 1
      · exact (matchingNumber_eq_one_cases hconn h1).imp id Or.inl
      · have h2 : 2 ≤ G.matchingNumber := by omega
        obtain ⟨M, hMmax⟩ := G.exists_isMaximumInducedMatching
        obtain ⟨hM, hMcard⟩ := isMaximumInducedMatching_iff_ncard_eq.mp hMmax
        have hM_eq_μ : M.ncard = G.matchingNumber := hMcard.trans hCW
        let SM : Set V := {v | ∃ e ∈ M, v ∈ e}; let W : Set V := SMᶜ
        have hSM_edge : ∀ {e₁ e₂ : Sym2 V}, e₁ ∈ M → e₂ ∈ M → ∀ {v : V},
            v ∈ e₁ → v ∈ e₂ → e₁ = e₂ := fun {_ _} he₁ he₂ {_} hv₁ hv₂ ↦
          by_contra fun hne ↦ hM.not_mem_of_ne he₁ he₂ hne hv₁ hv₂
        have hW_ind : ∀ {x y : V}, x ∈ W → y ∈ W → ¬ G.Adj x y := fun {x y} hx hy hadj ↦ by
          have hnotM : s(x, y) ∉ M := fun hmem ↦ hx ⟨s(x, y), hmem, Sym2.mem_mk_left x y⟩
          have hle := le_matchingNumber_of_disjoint_edges (G := G) (E := insert s(x, y) M)
            (fun e he ↦ (Set.mem_insert_iff.mp he).elim (fun h ↦ h ▸ hadj) (hM.subset_edgeSet ·))
            (fun e₁ he₁ e₂ he₂ hne v hv₁ hv₂ ↦ by
              rcases Set.mem_insert_iff.mp he₁ with rfl | he₁ <;>
                rcases Set.mem_insert_iff.mp he₂ with rfl | he₂
              · exact absurd rfl hne
              · exact (Sym2.mem_iff.mp hv₁).elim (fun h ↦ hx ⟨e₂, he₂, h ▸ hv₂⟩)
                  (fun h ↦ hy ⟨e₂, he₂, h ▸ hv₂⟩)
              · exact (Sym2.mem_iff.mp hv₂).elim (fun h ↦ hx ⟨e₁, he₁, h ▸ hv₁⟩)
                  (fun h ↦ hy ⟨e₁, he₁, h ▸ hv₁⟩)
              · exact hM.not_mem_of_ne he₁ he₂ hne hv₁ hv₂)
          rw [Set.ncard_insert_of_notMem hnotM (Set.toFinite M), hM_eq_μ] at hle; omega
        have hno_aug : ∀ {a b x y : V}, s(a, b) ∈ M → x ∈ W → y ∈ W →
            G.Adj x a → G.Adj y b → x = y := fun {a b x y} hab hx hy hxa hyb ↦ by
          by_contra hxy
          have hab_ne : s(x, a) ≠ s(y, b) := fun hEq ↦ (Sym2.eq_iff.mp hEq).elim
            (fun h ↦ hxy h.1) (fun h ↦ hx ⟨s(a, b), hab, h.1 ▸ Sym2.mem_mk_right a b⟩)
          have hAB : ∀ ⦃e₁⦄, e₁ ∈ M \ {s(a, b)} → ∀ ⦃e₂⦄, e₂ ∈ ({s(x, a), s(y, b)} : Set (Sym2 V)) →
              ∀ ⦃v⦄, v ∈ e₁ → v ∉ e₂ := fun e₁ he₁ e₂ he₂ v hv₁ hv₂ ↦ by
            rcases Set.mem_insert_iff.mp he₂ with rfl | he₂
            · exact (Sym2.mem_iff.mp hv₂).elim (fun h ↦ hx ⟨e₁, he₁.1, h ▸ hv₁⟩)
                (fun h ↦ he₁.2 (hSM_edge he₁.1 hab hv₁ (h ▸ Sym2.mem_mk_left a b)))
            · rw [Set.mem_singleton_iff.mp he₂] at hv₂
              exact (Sym2.mem_iff.mp hv₂).elim (fun h ↦ hy ⟨e₁, he₁.1, h ▸ hv₁⟩)
                (fun h ↦ he₁.2 (hSM_edge he₁.1 hab hv₁ (h ▸ Sym2.mem_mk_right a b)))
          have hdisj_E : Disjoint (M \ {s(a, b)}) {s(x, a), s(y, b)} :=
            Set.disjoint_left.mpr fun e heA heB ↦ by
              induction e using Sym2.ind with | _ u w =>
              exact hAB heA heB (Sym2.mem_mk_left u w) (Sym2.mem_mk_left u w)
          have hE_card : ((M \ {s(a, b)}) ∪ {s(x, a), s(y, b)}).ncard = M.ncard + 1 := by
            rw [Set.ncard_union_eq hdisj_E (Set.toFinite _) (Set.toFinite _),
              Set.ncard_pair hab_ne, Set.ncard_sdiff_singleton_of_mem hab]; omega
          have hle := le_matchingNumber_of_disjoint_edges (G := G)
            (E := (M \ {s(a, b)}) ∪ {s(x, a), s(y, b)})
            (fun e he ↦ he.elim (fun h ↦ hM.subset_edgeSet h.1) fun h ↦
              (Set.mem_insert_iff.mp h).elim (fun h' ↦ h' ▸ hxa)
                (fun h' ↦ (Set.mem_singleton_iff.mp h') ▸ hyb))
            (fun e₁ he₁ e₂ he₂ hne v hv₁ hv₂ ↦ by
              rcases he₁ with he₁ | he₁ <;> rcases he₂ with he₂ | he₂
              · exact hM.not_mem_of_ne he₁.1 he₂.1 hne hv₁ hv₂
              · exact hAB he₁ he₂ hv₁ hv₂
              · exact hAB he₂ he₁ hv₂ hv₁
              · have hpair : ∀ {v : V}, v ∈ s(x, a) → v ∉ s(y, b) := fun hv1 hv2 ↦ by
                  rcases Sym2.mem_iff.mp hv1 with h1 | h1 <;>
                    rcases Sym2.mem_iff.mp hv2 with h2 | h2
                  · exact hxy (h1.symm.trans h2)
                  · exact hx ⟨s(a, b), hab, (h1.symm.trans h2) ▸ Sym2.mem_mk_right a b⟩
                  · exact hy ⟨s(a, b), hab, (h2.symm.trans h1) ▸ Sym2.mem_mk_left a b⟩
                  · exact (hM.subset_edgeSet hab).ne (h1.symm.trans h2)
                rcases Set.mem_insert_iff.mp he₁ with rfl | he₁ <;>
                  rcases Set.mem_insert_iff.mp he₂ with rfl | he₂
                · exact absurd rfl hne
                · rw [Set.mem_singleton_iff.mp he₂] at hv₂; exact hpair hv₁ hv₂
                · rw [Set.mem_singleton_iff.mp he₁] at hv₁; exact hpair hv₂ hv₁
                · exact absurd ((Set.mem_singleton_iff.mp he₁).trans
                    (Set.mem_singleton_iff.mp he₂).symm) hne)
          rw [hE_card, hM_eq_μ] at hle; omega
        have hM_nbr_SM : ∀ {a b w : V}, s(a, b) ∈ M → G.Adj a w → w = b ∨ w ∈ W :=
          fun {a b w} hab haw ↦ by
            by_cases hw : w ∈ W; · exact Or.inr hw
            left; obtain ⟨e', he', hwe'⟩ : w ∈ SM := by_contra fun hns ↦ hw hns
            have heq : e' = s(a, b) := by_contra fun hne ↦
              hM.not_adj hab he' (Ne.symm hne) (Sym2.mem_mk_left a b) hwe' haw
            rw [heq] at hwe'; exact (Sym2.mem_iff.mp hwe').resolve_left haw.ne.symm
        have hM_has_W : ∀ {a b : V}, s(a, b) ∈ M →
            (∃ w ∈ W, G.Adj a w) ∨ (∃ w ∈ W, G.Adj b w) := fun {a b} hab ↦ by
          have hMF_card : 1 < (Set.toFinite M).toFinset.card := by
            have := Set.ncard_eq_toFinset_card M (Set.toFinite M); omega
          obtain ⟨e₁, he₁, e₂, he₂, hne12⟩ := Finset.one_lt_card.mp hMF_card
          rw [Set.Finite.mem_toFinset] at he₁ he₂
          obtain ⟨e', he', hne'⟩ : ∃ e' ∈ M, e' ≠ s(a, b) :=
            if h : e₁ = s(a, b) then ⟨e₂, he₂, fun h2 ↦ hne12 (h.trans h2.symm)⟩ else ⟨e₁, he₁, h⟩
          induction e' using Sym2.ind with | _ c d =>
          have hcn : c ≠ a ∧ c ≠ b :=
            ⟨fun h ↦ hM.not_mem_of_ne hab he' hne'.symm (Sym2.mem_mk_left a b)
              (h ▸ Sym2.mem_mk_left c d),
             fun h ↦ hM.not_mem_of_ne hab he' hne'.symm (Sym2.mem_mk_right a b)
              (h ▸ Sym2.mem_mk_left c d)⟩
          obtain ⟨p⟩ := hconn a c
          have hexit : ∀ {u v : V}, G.Walk u v → (u = a ∨ u = b) → v ≠ a → v ≠ b →
              ∃ p₀ w, (p₀ = a ∨ p₀ = b) ∧ w ≠ a ∧ w ≠ b ∧ G.Adj p₀ w := fun q ↦ by
            induction q with
            | nil => intro hu hna hnb; exact hu.elim (absurd · hna) (absurd · hnb)
            | @cons x y _ hxy _ ih =>
              intro hx hna hnb
              by_cases hy : y = a ∨ y = b
              · exact ih hy hna hnb
              · push Not at hy; exact ⟨x, y, hx, hy.1, hy.2, hxy⟩
          obtain ⟨p₀, w, hp₀, hwa, hwb, hp₀w⟩ := hexit p (Or.inl rfl) hcn.1 hcn.2
          exact hp₀.elim (fun h ↦ Or.inl ⟨w, (hM_nbr_SM hab (h ▸ hp₀w)).resolve_left hwb, h ▸ hp₀w⟩)
            (fun h ↦ Or.inr ⟨w, (hM_nbr_SM (Sym2.eq_swap ▸ hab) (h ▸ hp₀w)).resolve_left hwa,
              h ▸ hp₀w⟩)
        let U₀ : Set V := {a | ∃ b, s(a, b) ∈ M ∧ G.IsLeaf b}
        let L : Set V := {b | b ∈ SM ∧ G.IsLeaf b}; let T : Set V := SM \ (U₀ ∪ L)
        have hU_sub : U₀ ⊆ SM := fun a ⟨b, hab, _⟩ ↦ ⟨s(a, b), hab, Sym2.mem_mk_left a b⟩
        have hUL : Disjoint U₀ L := Set.disjoint_left.mpr fun a ⟨b, hab, hbL⟩ haL ↦ by
          have hba : G.Adj a b := hM.subset_edgeSet hab
          rcases hM_has_W hab with ⟨w, hwW, haw⟩ | ⟨w, hwW, hbw⟩
          · have hleaf := haL.2; rw [SimpleGraph.isLeaf_def] at hleaf; obtain ⟨_, _, hz⟩ := hleaf
            exact hwW ⟨s(a, b), hab, ((hz w haw).trans (hz b hba).symm) ▸ Sym2.mem_mk_right a b⟩
          · rw [SimpleGraph.isLeaf_def] at hbL; obtain ⟨_, _, hz⟩ := hbL
            exact hwW ⟨s(a, b), hab, ((hz w hbw).trans (hz a hba.symm).symm) ▸ Sym2.mem_mk_left a b⟩
        have hUV : Disjoint U₀ W := Set.disjoint_of_subset_left hU_sub disjoint_compl_right
        have hUT : Disjoint U₀ T := Set.disjoint_right.mpr fun _ hx h ↦ hx.2 (Or.inl h)
        have hVL : Disjoint W L := Set.disjoint_of_subset_right (fun _ h ↦ h.1) disjoint_compl_left
        have hVT : Disjoint W T := Set.disjoint_of_subset_right Set.sdiff_subset disjoint_compl_left
        have hLT : Disjoint L T := Set.disjoint_right.mpr fun _ hx h ↦ hx.2 (Or.inr h)
        have huniv : U₀ ∪ W ∪ L ∪ T = Set.univ := by
          ext x
          simp only [Set.mem_union, Set.mem_univ, iff_true, T, Set.mem_sdiff, W, Set.mem_compl_iff]
          tauto
        have hL_prop : ∀ l ∈ L, G.IsLeaf l ∧ ∃ u ∈ U₀, G.Adj l u := fun l ⟨⟨e, heM, hle⟩, hlL⟩ ↦ by
          induction e using Sym2.ind with | _ a b =>
          exact (Sym2.mem_iff.mp hle).elim
            (fun h ↦ ⟨hlL, b, ⟨l, h ▸ Sym2.eq_swap ▸ heM, hlL⟩, h ▸ hM.subset_edgeSet heM⟩)
            (fun h ↦ ⟨hlL, a, ⟨l, h ▸ heM, hlL⟩, h ▸ (hM.subset_edgeSet heM).symm⟩)
        have hU_prop : ∀ u ∈ U₀, ∃ l ∈ L, G.Adj u l := fun u ⟨b, hub, hbL⟩ ↦
          ⟨b, ⟨⟨s(u, b), hub, Sym2.mem_mk_right u b⟩, hbL⟩, hM.subset_edgeSet hub⟩
        have hT_prop : ∀ y ∈ T, ∃ v ∈ W, ∃ y' ∈ T, y' ≠ y ∧ G.Adj y y' ∧ G.Adj y v ∧
            G.Adj y' v ∧ ∀ w, G.Adj y w → w = y' ∨ w = v := fun y ⟨⟨e, heM, hye⟩, hy_not⟩ ↦ by
          induction e using Sym2.ind with | _ a b =>
          obtain ⟨y', hyy'M⟩ : ∃ y', s(y, y') ∈ M :=
            (Sym2.mem_iff.mp hye).elim (fun h ↦ ⟨b, h ▸ heM⟩) (fun h ↦ ⟨a, h ▸ Sym2.eq_swap ▸ heM⟩)
          have hyy' : G.Adj y y' := hM.subset_edgeSet hyy'M
          have hy_nl : ¬ G.IsLeaf y := fun h ↦ hy_not (Or.inr ⟨⟨s(y, y'), hyy'M,
            Sym2.mem_mk_left y y'⟩, h⟩)
          have hy'_nl : ¬ G.IsLeaf y' := fun h ↦ hy_not (Or.inl ⟨y', hyy'M, h⟩)
          have hW_of_nl : ∀ {p q : V}, s(p, q) ∈ M → ¬ G.IsLeaf p → ∃ v ∈ W, G.Adj p v :=
            fun {p q} hpq hnl ↦ by_contra fun hno ↦ by
              push Not at hno; apply hnl; rw [SimpleGraph.isLeaf_def]
              exact ⟨q, hM.subset_edgeSet hpq, fun w hpw ↦
                (hM_nbr_SM hpq hpw).resolve_right (fun hw ↦ hno w hw hpw)⟩
          obtain ⟨v, hvW, hyv⟩ := hW_of_nl hyy'M hy_nl
          obtain ⟨v', hv'W, hy'v'⟩ := hW_of_nl (Sym2.eq_swap ▸ hyy'M) hy'_nl
          obtain rfl : v = v' := hno_aug hyy'M hvW hv'W hyv.symm hy'v'.symm
          have hy'_T : y' ∈ T := ⟨⟨s(y, y'), hyy'M, Sym2.mem_mk_right y y'⟩, fun h ↦ h.elim
            (fun ⟨z, hy'zM, hzL⟩ ↦ (Sym2.eq_iff.mp (hSM_edge hy'zM hyy'M (Sym2.mem_mk_left y' z)
              (Sym2.mem_mk_right y y'))).elim (fun h' ↦ hyy'.ne h'.1.symm)
              (fun h' ↦ hy_nl (h'.2 ▸ hzL)))
            (fun hL' ↦ hy'_nl hL'.2)⟩
          exact ⟨v, hvW, y', hy'_T, hyy'.ne.symm, hyy', hyv, hy'v', fun w hyw ↦
            (hM_nbr_SM hyy'M hyw).imp id (fun hwW ↦ hno_aug hyy'M hwW hvW hyw.symm hy'v'.symm)⟩
        have hW_ne : W.Nonempty := by
          obtain ⟨e, heM⟩ := Set.nonempty_of_ncard_ne_zero (by omega : M.ncard ≠ 0)
          induction e using Sym2.ind with | _ a b =>
          rcases hM_has_W heM with ⟨w, hwW, _⟩ | ⟨w, hwW, _⟩ <;> exact ⟨w, hwW⟩
        by_cases hU_ne : U₀.Nonempty
        · refine Or.inr (Or.inr ?_); rw [isCameronWalkerBipartiteCore_def]
          refine ⟨U₀, W, L, T, hUV, hUL, hUT, hVL, hVT, hLT, huniv, hU_ne, hW_ne, ?_, ?_,
            hL_prop, hU_prop, hT_prop⟩
          · obtain ⟨u₀, hu₀⟩ := hU_ne
            have : Nonempty (U₀ ∪ W : Set V) := ⟨⟨u₀, Or.inl hu₀⟩⟩
            exact Connected.mk fun x y ↦ let ⟨p⟩ := hconn x.1 y.1
              walk_induce_bipartiteCore hUT hVT huniv hL_prop hT_prop
                p.length x.1 y.1 x.2 y.2 p le_rfl
          · refine ⟨Set.disjoint_left.mpr fun _ hxU hxW ↦ Set.disjoint_left.mp hUV hxU hxW,
              fun {x y} hxy ↦ ?_⟩
            rcases x.2 with hxU | hxW <;> rcases y.2 with hyU | hyW
            · exfalso; have hxU' := hxU
              obtain ⟨bx, hxbM, _⟩ := hxU; obtain ⟨by', hybM, hbyL⟩ := hyU
              have hne_e : s(x.1, bx) ≠ s(y.1, by') := fun hEq ↦ (Sym2.eq_iff.mp hEq).elim
                (fun h ↦ hxy.ne (Subtype.ext h.1))
                (fun h ↦ Set.disjoint_left.mp hUL hxU' ⟨⟨s(y.1, by'), hybM,
                  h.1 ▸ Sym2.mem_mk_right y.1 by'⟩, h.1 ▸ hbyL⟩)
              exact hM.not_adj hxbM hybM hne_e (Sym2.mem_mk_left x.1 bx)
                (Sym2.mem_mk_left y.1 by') hxy
            · exact Or.inl ⟨hxU, hyW⟩
            · exact Or.inr ⟨hxW, hyU⟩
            · exact absurd hxy (hW_ind hxW hyW)
        · refine Or.inr (Or.inl ?_)
          rw [Set.not_nonempty_iff_eq_empty] at hU_ne
          have hL_emp : L = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun l hl ↦ by
            obtain ⟨_, u, hu, _⟩ := hL_prop l hl; rw [hU_ne] at hu; exact hu
          have hT_eq_SM : T = SM := by simp [T, hU_ne, hL_emp]
          obtain ⟨v₀, hv₀W⟩ := hW_ne
          let C : Set V := {v₀} ∪ {y | y ∈ T ∧ G.Adj y v₀}
          have hC_closed : ∀ {x z : V}, x ∈ C → G.Adj x z → z ∈ C := fun {x z} hx hxz ↦ by
            rcases hx with rfl | ⟨hxT, hxv₀⟩
            · exact Or.inr ⟨hT_eq_SM ▸ (by_contra fun hnot ↦ hW_ind hv₀W hnot hxz), hxz.symm⟩
            · obtain ⟨v, _, y', hy'T, _, _, _, hy'v, hnbr⟩ := hT_prop x hxT
              obtain rfl : v₀ = v :=
                (hnbr v₀ hxv₀).resolve_left (fun h ↦ Set.disjoint_left.mp hVT hv₀W (h ▸ hy'T))
              exact (hnbr z hxz).elim (fun h ↦ Or.inr ⟨h ▸ hy'T, h ▸ hy'v⟩) (Or.inl ·)
          have hC_univ : ∀ x : V, x ∈ C := fun x ↦ by
            obtain ⟨p⟩ := hconn v₀ x
            have hwalk : ∀ {a b : V}, G.Walk a b → a ∈ C → b ∈ C := fun q ↦ by
              induction q with
              | nil => exact id
              | cons hadj _ ih => exact fun ha ↦ ih (hC_closed ha hadj)
            exact hwalk p (Or.inl rfl)
          have hW_sub : W = {v₀} := Set.ext fun x ↦
            ⟨fun hxW ↦ (hC_univ x).resolve_right (fun h ↦ Set.disjoint_left.mp hVT hxW h.1),
             fun h ↦ h ▸ hv₀W⟩
          have hSM_adj_v₀ : ∀ x ∈ SM, G.Adj x v₀ := fun x hxSM ↦
            ((hC_univ x).resolve_left (fun h ↦ hv₀W (h ▸ hxSM))).2
          rw [isStarTriangle_def]; refine ⟨M.ncard, by omega, ?_⟩
          let eFin : Fin M.ncard ≃ M :=
            (Fintype.equivFinOfCardEq (by simp [← Nat.card_coe_set_eq])).symm
          let ψ : (Unit ⊕ Σ _ : Fin M.ncard, Fin 2) → V
            | Sum.inl () => v₀
            | Sum.inr ⟨i, 0⟩ => ((eFin i).1 : Sym2 V).out.1
            | Sum.inr ⟨i, 1⟩ => ((eFin i).1 : Sym2 V).out.2
          have hψ_mem : ∀ (i : Fin M.ncard) (b : Fin 2),
              ψ (Sum.inr ⟨i, b⟩) ∈ ((eFin i).1 : Sym2 V)
            | _, 0 => Sym2.out_fst_mem _ | _, 1 => Sym2.out_snd_mem _
          have hψ_SM : ∀ (i : Fin M.ncard) (b : Fin 2), ψ (Sum.inr ⟨i, b⟩) ∈ SM :=
            fun i b ↦ ⟨(eFin i).1, (eFin i).2, hψ_mem i b⟩
          have hψ_edge : ∀ i : Fin M.ncard,
              G.Adj (ψ (Sum.inr ⟨i, 0⟩)) (ψ (Sum.inr ⟨i, 1⟩)) := fun i ↦ by
            change s(((eFin i).1 : Sym2 V).out.1, ((eFin i).1 : Sym2 V).out.2) ∈ G.edgeSet
            rw [Sym2.mk_fst_out_snd_out]; exact hM.subset_edgeSet (eFin i).2
          have hψ_inj : Function.Injective ψ := by
            rintro (u | ⟨i, a⟩) (v | ⟨j, b⟩) hEq
            · cases u; cases v; rfl
            · cases u; change v₀ = ψ (Sum.inr ⟨j, b⟩) at hEq; exact absurd (hEq ▸ hψ_SM j b) hv₀W
            · cases v; change ψ (Sum.inr ⟨i, a⟩) = v₀ at hEq
              exact absurd (hEq.symm ▸ hψ_SM i a) hv₀W
            · have hij : i = j := eFin.injective (Subtype.ext
                (hSM_edge (eFin i).2 (eFin j).2 (hψ_mem i a) (hEq ▸ hψ_mem j b)))
              subst hij; fin_cases a <;> fin_cases b
              · rfl
              · exact absurd hEq (hψ_edge i).ne
              · exact absurd hEq.symm (hψ_edge i).ne
              · rfl
          have hψ_surj : Function.Surjective ψ := fun x ↦ by
            by_cases hx : x = v₀; · exact ⟨Sum.inl (), hx.symm⟩
            obtain ⟨e, heM, hxe⟩ : x ∈ SM :=
              by_contra fun hnot ↦ hx (show x ∈ ({v₀} : Set V) from hW_sub ▸ (hnot : x ∈ W))
            let i := eFin.symm ⟨e, heM⟩
            have hxe' : x ∈ ((eFin i).1 : Sym2 V) := by
              change x ∈ (eFin (eFin.symm ⟨e, heM⟩)).1; rw [eFin.apply_symm_apply]; exact hxe
            rw [← Sym2.mk_fst_out_snd_out (eFin i).1, Sym2.mem_iff] at hxe'
            exact hxe'.elim (fun h ↦ ⟨Sum.inr ⟨i, 0⟩, h.symm⟩) (fun h ↦ ⟨Sum.inr ⟨i, 1⟩, h.symm⟩)
          refine ⟨(show starTriangleGraph M.ncard ≃g G from
            { toEquiv := Equiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩, map_rel_iff' := ?_ }).symm⟩
          rintro (u | ⟨i, a⟩) (v | ⟨j, b⟩)
          · cases u; cases v
            exact iff_of_false (SimpleGraph.irrefl _) (starTriangleGraph_not_adj_inl_inl () ())
          · cases u
            exact iff_of_true (hSM_adj_v₀ _ (hψ_SM j b)).symm
              (starTriangleGraph_adj_inl_inr () ⟨j, b⟩)
          · cases v
            exact iff_of_true (hSM_adj_v₀ _ (hψ_SM i a))
              (starTriangleGraph_adj_inl_inr () ⟨i, a⟩).symm
          · rw [starTriangleGraph_adj_inr_inr]
            refine ⟨fun hadj ↦ ?_, fun ⟨hij, hab⟩ ↦ ?_⟩
            · have heEq : (eFin i).1 = (eFin j).1 := by_contra fun hne ↦
                hM.not_adj (eFin i).2 (eFin j).2 hne (hψ_mem i a) (hψ_mem j b) hadj
              obtain rfl : i = j := eFin.injective (Subtype.ext heEq)
              exact ⟨rfl, fun hab ↦ hadj.ne (by subst hab; rfl)⟩
            · subst hij; fin_cases a <;> fin_cases b
              · exact absurd rfl hab
              · exact hψ_edge i
              · exact (hψ_edge i).symm
              · exact absurd rfl hab
  · rintro (hstar | htri | hcore)
    · exact isCameronWalker_of_isStarGraph hstar
    · rw [isStarTriangle_def] at htri; obtain ⟨m, _, ⟨e⟩⟩ := htri
      exact (Iso.isCameronWalker_iff e).mpr (isCameronWalker_starTriangleGraph m)
    · exact isCameronWalker_of_bipartiteCore hcore

end Classification

/-! ### Degree of $h$-Polynomials of Cameron–Walker Graphs -/

section MainTheorem

private lemma indepNum_eq_of_iso {V W : Type*} [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : G.indepNum = H.indepNum := by
  let : Fintype V := Fintype.ofFinite V; let : Fintype W := Fintype.ofFinite W
  rw [← PaperLib.SimpleGraph.natDegree_independencePolynomial_eq_indepNum G,
    e.independencePolynomial_eq,
    PaperLib.SimpleGraph.natDegree_independencePolynomial_eq_indepNum H]

private lemma natDegree_hPoly_eq_of_iso {V W : Type*} [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : (hPoly G).natDegree = (hPoly H).natDegree := by
  classical
  let : Fintype V := Fintype.ofFinite V; let : Fintype W := Fintype.ofFinite W
  rw [natDegree_hPoly_eq_indepNum_sub_min G, natDegree_hPoly_eq_indepNum_sub_min H,
    indepNum_eq_of_iso e]
  congr 1; apply Nat.find_congr'; intro i; rw [e.independencePolynomial_eq]

/-- Independence polynomial of `starTriangleGraph m`: `I(G, t) = (1 + 2t)^m + t`. -/
theorem independencePolynomial_starTriangleGraph (m : ℕ) :
    (starTriangleGraph m).independencePolynomial = (1 + 2 * Polynomial.X) ^ m + Polynomial.X := by
  rw [starTriangleGraph_def, independencePolynomial_join, independencePolynomial_of_unique,
    independencePolynomial_disjointUnion]
  have hK2 : (⊤ : SimpleGraph (Fin 2)).independencePolynomial = 1 + 2 * Polynomial.X := by
    rw [independencePolynomial_top]; simp
  simp only [hK2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring

/-- Derivative of the independence polynomial of `starTriangleGraph m`:
`I'(G, t) = 2m(1 + 2t)^(m - 1) + 1`. -/
theorem derivative_independencePolynomial_starTriangleGraph (m : ℕ) :
    Polynomial.derivative (starTriangleGraph m).independencePolynomial =
      2 * (m : Polynomial ℤ) * (1 + 2 * Polynomial.X) ^ (m - 1) + 1 := by
  rw [independencePolynomial_starTriangleGraph, Polynomial.derivative_add,
    Polynomial.derivative_pow, Polynomial.derivative_X, Polynomial.derivative_add,
    Polynomial.derivative_one, zero_add, Polynomial.derivative_mul,
    show (2 : Polynomial ℤ) = Polynomial.C (2 : ℤ) by simp, Polynomial.derivative_C,
    zero_mul, zero_add, Polynomial.derivative_X, mul_one, Polynomial.C_eq_natCast]; ring

/-- For odd `m`, `starTriangleGraph m` satisfies `deg h_{R/I(G)}(t) = α(G)`. -/
theorem natDegree_hPoly_starTriangleGraph_odd {m : ℕ} (hodd : Odd m) :
    (hPoly (starTriangleGraph m)).natDegree = (starTriangleGraph m).indepNum := by
  rw [natDegree_hPoly_eq_indepNum_iff, independencePolynomial_starTriangleGraph]
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_mul,
    Polynomial.eval_ofNat, Polynomial.eval_X]
  rw [show (1 : ℤ) + 2 * -1 = -1 by ring, hodd.neg_one_pow]; norm_num

/-- For even `m ≥ 1`, `starTriangleGraph m` satisfies `deg h_{R/I(G)}(t) = α(G) - 1`. -/
theorem natDegree_hPoly_starTriangleGraph_even {m : ℕ} (hm : 1 ≤ m) (heven : Even m) :
    (hPoly (starTriangleGraph m)).natDegree = (starTriangleGraph m).indepNum - 1 := by
  classical
  rw [natDegree_hPoly_eq_indepNum_sub_min]
  have h0 : (Polynomial.derivative^[0] (starTriangleGraph m).independencePolynomial).eval (-1) =
      0 := by
    simp only [Function.iterate_zero, id_eq, independencePolynomial_starTriangleGraph,
      Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X]
    rw [show (1 : ℤ) + 2 * -1 = -1 by ring, heven.neg_one_pow]; ring
  have h1 : (Polynomial.derivative^[1] (starTriangleGraph m).independencePolynomial).eval (-1) ≠
      0 := by
    simp only [Function.iterate_one, derivative_independencePolynomial_starTriangleGraph m,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_natCast,
      Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_X]
    have hodd : Odd (m - 1) := by rcases heven with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
    rw [show (1 : ℤ) + 2 * -1 = -1 by ring, hodd.neg_one_pow]; omega
  have hfind : Nat.find (exists_iterate_derivative_eval_neg_one_ne_zero (starTriangleGraph m)) =
      1 := by
    apply le_antisymm (Nat.find_min' _ h1); by_contra hlt
    have hspec := Nat.find_spec
      (exists_iterate_derivative_eval_neg_one_ne_zero (starTriangleGraph m))
    rw [show Nat.find (exists_iterate_derivative_eval_neg_one_ne_zero (starTriangleGraph m)) = 0
      by omega] at hspec
    exact hspec h0
  rw [hfind]

private def deleteVerticesInsertIso' {W : Type*} [DecidableEq W] (H : SimpleGraph W) (u₀ : W)
    {S : Finset W} (hu₀ : u₀ ∉ S) :
    deleteVertices H ((insert u₀ S : Finset W) : Set W) ≃g
      (deleteVertices H (S : Set W)).deleteVertex ⟨u₀, hu₀⟩ where
  toFun x :=
    ⟨⟨x.1, fun hS ↦ x.2 (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hS))⟩,
      fun heq ↦ x.2 (Finset.mem_coe.mpr (congrArg Subtype.val heq ▸ Finset.mem_insert_self u₀ S))⟩
  invFun y := ⟨y.1.1, fun hmem ↦ by
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hmem
    exact hmem.elim (fun h ↦ y.2 (Subtype.ext h)) y.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {a b} := by simp

/-- For any bipartite-core Cameron–Walker graph `G`, deleting `D = {v ∈ V₀ | 2 ≤ deg(v)}` preserves
`I(G, -1)` and leaves a disjoint union of nontrivial stars, so `deg h_{R/I(G)}(t) = α(G)`. -/
theorem natDegree_hPoly_cameronWalkerTypeIII {V : Type*} [Finite V] (G : SimpleGraph V)
    (hcore : IsCameronWalkerBipartiteCore G) : (hPoly G).natDegree = G.indepNum := by
  classical
  let : Fintype V := Fintype.ofFinite V
  rw [natDegree_hPoly_eq_indepNum_iff]
  rw [isCameronWalkerBipartiteCore_def] at hcore
  obtain ⟨U₀, V₀, L, T, hUV, _, hUT, hVL, hVT, _, huniv, hU_ne, _, hconn_UV, hbip,
    hL, hU, hT⟩ := hcore
  have hV_has_U : ∀ v ∈ V₀, ∃ u ∈ U₀, G.Adj v u := fun v hv ↦ by
    obtain ⟨u₀, hu₀⟩ := hU_ne
    obtain ⟨p⟩ := hconn_UV ⟨v, Or.inr hv⟩ ⟨u₀, Or.inl hu₀⟩
    cases p with
    | nil => exact absurd hv (Set.disjoint_left.mp hUV hu₀)
    | @cons _ w _ hvw _ =>
      exact ⟨w.1, ((hbip.mem_of_adj hvw).resolve_left
        fun h ↦ Set.disjoint_left.mp hUV h.1 hv).2, hvw⟩
  let D : Finset V := Finset.univ.filter fun v ↦ v ∈ V₀ ∧ 2 ≤ (G.neighborSet v).ncard
  have hD_sub : ∀ v ∈ D, v ∈ V₀ := fun v hv ↦ (Finset.mem_filter.mp hv).2.1
  have heval_del : ∀ S : Finset V, (∀ v ∈ S, v ∈ V₀) →
      G.independencePolynomial.eval (-1) =
        (deleteVertices G (S : Set V)).independencePolynomial.eval (-1) := by
    intro S; induction S using Finset.induction_on with
    | empty =>
      intro _
      exact iso_independencePolynomial_eval_neg_one
        { toFun := fun v ↦ ⟨v, by simp⟩, invFun := Subtype.val,
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := by simp }
    | @insert v₀ S hv₀ ih =>
      intro hS_all
      have hS : ∀ v ∈ S, v ∈ V₀ := fun v hv ↦ hS_all v (Finset.mem_insert_of_mem hv)
      rw [ih hS]
      let H := deleteVertices G (S : Set V); let v' : {x : V // x ∉ S} := ⟨v₀, hv₀⟩
      have hv₀V : v₀ ∈ V₀ := hS_all v₀ (Finset.mem_insert_self v₀ S)
      obtain ⟨u, huU, hv₀u⟩ := hV_has_U v₀ hv₀V
      obtain ⟨l, hlL, hul⟩ := hU u huU
      have hu_not_S : u ∉ S := fun huS ↦ Set.disjoint_left.mp hUV huU (hS u huS)
      have hl_not_S : l ∉ S := fun hlS ↦ Set.disjoint_right.mp hVL hlL (hS l hlS)
      have hl_uniq : ∀ w, G.Adj l w → w = u := fun w hlw ↦ by
        obtain ⟨hleaf, _⟩ := hL l hlL
        rw [SimpleGraph.isLeaf_def] at hleaf; obtain ⟨_, _, hz⟩ := hleaf
        exact (hz w hlw).trans (hz u hul.symm).symm
      have hl_not_cl : (⟨l, hl_not_S⟩ : {x : V // x ∉ S}) ∉ H.closedNeighborSet v' := by
        rw [SimpleGraph.mem_closedNeighborSet]
        rintro (heq | hadj)
        · have hlv : l = v₀ := congrArg Subtype.val heq
          exact Set.disjoint_left.mp hVL hv₀V (hlv ▸ hlL)
        · have hlv : G.Adj l v₀ := (deleteVertices_adj G (S : Set V) _ _).mp hadj.symm
          exact Set.disjoint_left.mp hUV huU (hl_uniq v₀ hlv ▸ hv₀V)
      have hl_iso :
          (H.deleteClosedNeighborhood v').IsIsolated ⟨⟨l, hl_not_S⟩, hl_not_cl⟩ := by
        intro ⟨⟨z, hzS⟩, hz_cl⟩ hadj
        rw [SimpleGraph.deleteClosedNeighborhood_adj, deleteVertices_adj] at hadj
        have hzu : z = u := hl_uniq z hadj
        apply hz_cl
        have hu_cl : (⟨u, hu_not_S⟩ : {x : V // x ∉ S}) ∈ H.closedNeighborSet v' := by
          rw [SimpleGraph.mem_closedNeighborSet, deleteVertices_adj]; exact Or.inr hv₀u
        convert hu_cl using 1; exact Subtype.ext hzu
      have hdel := independencePolynomial_vertex_deletion H v'
      have hiso0 := independencePolynomial_eval_neg_one_of_isIsolated hl_iso
      rw [hdel, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, hiso0, mul_zero,
        add_zero]
      exact iso_independencePolynomial_eval_neg_one (deleteVerticesInsertIso' G v₀ hv₀).symm
  rw [heval_del D hD_sub]
  let HD := deleteVertices G (D : Set V)
  have hHD : ∀ {a b : {x : V // x ∉ D}}, HD.Adj a b ↔ G.Adj a.1 b.1 :=
    fun {a b} ↦ deleteVertices_adj G (D : Set V) a b
  have hcomp_star : ∀ c : HD.ConnectedComponent, IsStarGraph c.toSimpleGraph ∧ Nontrivial c := by
    intro c
    have hc_adj : ∀ {a b : c}, c.toSimpleGraph.Adj a b ↔ G.Adj a.1.1 b.1.1 := fun {a b} ↦ hHD
    have hstar_of_u : ∀ (x : c), x.1.1 ∈ U₀ → IsStarGraph c.toSimpleGraph ∧ Nontrivial c := by
      intro x hxU
      obtain ⟨l₀, hl₀L, hxl₀⟩ := hU x.1.1 hxU
      have hl₀_not_D : l₀ ∉ D := fun h ↦ Set.disjoint_right.mp hVL hl₀L (hD_sub l₀ h)
      have hnt : Nontrivial c :=
        ⟨⟨x, ⟨⟨l₀, hl₀_not_D⟩, c.mem_supp_of_adj_mem_supp x.2 (hHD.mpr hxl₀)⟩,
          fun h ↦ hxl₀.ne (congrArg (fun a : c ↦ a.1.1) h)⟩⟩
      have hnbr_leaf : ∀ y : c, c.toSimpleGraph.Adj x y →
          ∀ z : c, c.toSimpleGraph.Adj y z → z = x := fun y hxy z hyz ↦ by
        have hxyG : G.Adj x.1.1 y.1.1 := hc_adj.mp hxy
        have hyzG : G.Adj y.1.1 z.1.1 := hc_adj.mp hyz
        rcases (huniv ▸ Set.mem_univ y.1.1 : y.1.1 ∈ U₀ ∪ V₀ ∪ L ∪ T) with ((hyU | hyV) | hyL) | hyT
        · exfalso
          rcases hbip.mem_of_adj (show (G.induce (U₀ ∪ V₀)).Adj ⟨x.1.1, Or.inl hxU⟩
              ⟨y.1.1, Or.inl hyU⟩ from hxyG) with ⟨_, h⟩ | ⟨h, _⟩
          · exact Set.disjoint_left.mp hUV hyU h
          · exact Set.disjoint_left.mp hUV hxU h
        · have hle1 : (G.neighborSet y.1.1).ncard ≤ 1 := by
            by_contra hge
            exact y.1.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyV, by omega⟩)
          exact Subtype.ext (Subtype.ext
            ((Set.ncard_le_one (Set.toFinite _)).mp hle1 z.1.1 hyzG x.1.1 hxyG.symm))
        · obtain ⟨hleaf, _⟩ := hL y.1.1 hyL
          rw [SimpleGraph.isLeaf_def] at hleaf; obtain ⟨_, _, hq⟩ := hleaf
          exact Subtype.ext (Subtype.ext ((hq z.1.1 hyzG).trans (hq x.1.1 hxyG.symm).symm))
        · exfalso
          obtain ⟨v, hvV, y', hy'T, _, _, _, _, hnbr⟩ := hT y.1.1 hyT
          rcases hnbr x.1.1 hxyG.symm with h | h
          · exact Set.disjoint_left.mp hUT hxU (h ▸ hy'T)
          · exact Set.disjoint_left.mp hUV hxU (h ▸ hvV)
      have hreach_adj : ∀ w : c, w ≠ x → c.toSimpleGraph.Adj x w := fun w hwx ↦ by
        obtain ⟨q, hq_path⟩ := c.connected_toSimpleGraph.exists_isPath x w
        cases q with
        | nil => exact absurd rfl hwx
        | @cons _ y _ hxy q' =>
          cases q' with
          | nil => exact hxy
          | @cons _ z _ hyz q'' =>
            exfalso; have hnd := hq_path.support_nodup
            simp only [Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.1 (hnbr_leaf y hxy z hyz ▸
              List.mem_cons_of_mem y (Walk.start_mem_support q''))
      exact ⟨isStarGraph_of_center x hreach_adj fun a b hab ↦
        if hax : a = x then Or.inl hax else Or.inr (hnbr_leaf a (hreach_adj a hax) b hab), hnt⟩
    obtain ⟨x⟩ := c.nonempty_supp.to_subtype
    rcases (huniv ▸ Set.mem_univ x.1.1 : x.1.1 ∈ U₀ ∪ V₀ ∪ L ∪ T) with ((hxU | hxV) | hxL) | hxT
    · exact hstar_of_u x hxU
    · obtain ⟨u, huU, hxu⟩ := hV_has_U x.1.1 hxV
      have hu_not_D : u ∉ D := fun h ↦ Set.disjoint_left.mp hUV huU (hD_sub u h)
      exact hstar_of_u ⟨⟨u, hu_not_D⟩, c.mem_supp_of_adj_mem_supp x.2 (hHD.mpr hxu)⟩ huU
    · obtain ⟨_, u, huU, hxu⟩ := hL x.1.1 hxL
      have hu_not_D : u ∉ D := fun h ↦ Set.disjoint_left.mp hUV huU (hD_sub u h)
      exact hstar_of_u ⟨⟨u, hu_not_D⟩, c.mem_supp_of_adj_mem_supp x.2 (hHD.mpr hxu)⟩ huU
    · obtain ⟨v, hvV, y', hy'T, hne, hxy', hxv, hy'v, hnbr_x⟩ := hT x.1.1 hxT
      have hnbr_y' := triangle_partner_unique hVT hT hxT hvV hy'T hxy' hy'v
      have hv_in_D : v ∈ D := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvV, ?_⟩
        have hsub : ({x.1.1, y'} : Set V) ⊆ G.neighborSet v := fun w hw ↦
          (Set.mem_insert_iff.mp hw).elim (fun h ↦ h ▸ hxv.symm)
            (fun h ↦ (Set.mem_singleton_iff.mp h) ▸ hy'v.symm)
        have h2 := Set.ncard_le_ncard hsub (Set.toFinite _)
        rwa [Set.ncard_pair hne.symm] at h2
      have hy'_not_D : y' ∉ D := fun h ↦ Set.disjoint_right.mp hVT hy'T (hD_sub y' h)
      let y'c : c := ⟨⟨y', hy'_not_D⟩, c.mem_supp_of_adj_mem_supp x.2 (hHD.mpr hxy')⟩
      have hnt : Nontrivial c := ⟨⟨x, y'c, fun h ↦ hne (congrArg (fun a : c ↦ a.1.1) h.symm)⟩⟩
      have hc_two : ∀ z : c, z = x ∨ z = y'c := fun z ↦ by
        obtain ⟨q⟩ := c.connected_toSimpleGraph x z
        have hwalk : ∀ {a b : c}, c.toSimpleGraph.Walk a b → (a = x ∨ a = y'c) →
            b = x ∨ b = y'c := fun {a b} r ↦ by
          induction r with
          | nil => exact id
          | @cons u w _ huw _ ih =>
            rintro (rfl | rfl)
            · exact ih (Or.inr (Subtype.ext (Subtype.ext
                ((hnbr_x w.1.1 (hc_adj.mp huw)).resolve_right (fun h ↦ w.1.2 (h ▸ hv_in_D))))))
            · exact ih (Or.inl (Subtype.ext (Subtype.ext
                ((hnbr_y' w.1.1 (hc_adj.mp huw)).resolve_right (fun h ↦ w.1.2 (h ▸ hv_in_D))))))
        exact hwalk q (Or.inl rfl)
      refine ⟨isStarGraph_of_center x (fun z hzx ↦ (hc_two z).resolve_left hzx ▸ (hc_adj.mpr hxy'))
        (fun a b hab ↦ ?_), hnt⟩
      rcases hc_two a with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ((hc_two b).resolve_right (fun h ↦ hab.ne h.symm))
  rw [iso_independencePolynomial_eval_neg_one (isoDisjointUnionConnectedComponent HD),
    independencePolynomial_eval_neg_one_disjointUnion, Finset.prod_ne_zero_iff]
  intro c _; obtain ⟨hstar, _⟩ := hcomp_star c
  rw [independencePolynomial_eval_neg_one_of_isStarGraph hstar]; norm_num

/-- For a finite connected nontrivial Cameron–Walker graph `G`, `deg h_{R/I(G)}(t) = α(G) - 1` if
`G` is a star triangle with an even number of triangles, and `deg h_{R/I(G)}(t) = α(G)`
otherwise. -/
theorem natDegree_hPoly_cameronWalker {V : Type*} [Finite V] [Nontrivial V] (G : SimpleGraph V)
    (hconn : G.Connected) (hCW : IsCameronWalker G) :
    (IsStarTriangleWithEvenTriangles G → (hPoly G).natDegree = G.indepNum - 1) ∧
    (¬ IsStarTriangleWithEvenTriangles G → (hPoly G).natDegree = G.indepNum) := by
  let : Fintype V := Fintype.ofFinite V
  constructor
  · intro hEven
    rw [isStarTriangleWithEvenTriangles_def] at hEven
    obtain ⟨m, hm, hev, ⟨e⟩⟩ := hEven
    rw [natDegree_hPoly_eq_of_iso e, indepNum_eq_of_iso e]
    exact natDegree_hPoly_starTriangleGraph_even hm hev
  · intro hNotEven
    rcases (cameronWalker_iff G hconn).mp hCW with hstar | htri | hcore
    · exact natDegree_hPoly_eq_indepNum_of_isStarGraph hstar
    · rw [isStarTriangle_def] at htri; obtain ⟨m, hm, ⟨e⟩⟩ := htri
      have hodd : Odd m := (Nat.not_even_iff_odd).mp fun hev ↦ hNotEven ⟨m, hm, hev, ⟨e⟩⟩
      rw [natDegree_hPoly_eq_of_iso e, indepNum_eq_of_iso e]
      exact natDegree_hPoly_starTriangleGraph_odd hodd
    · exact natDegree_hPoly_cameronWalkerTypeIII G hcore

/-- For any finite connected nontrivial Cameron–Walker graph `G` that is not a star triangle with
an even number of triangles, `deg h_{R/I(G)}(t) = dim(R/I(G)) = α(G)` and `a(R/I(G)) = 0`. -/
theorem cameronWalker_avariant {V : Type*} [Finite V] [Nontrivial V] (k : Type*) [Field k]
    (G : SimpleGraph V) (hconn : G.Connected) (hCW : IsCameronWalker G)
    (hnot : ¬ IsStarTriangleWithEvenTriangles G) :
    (hPoly G).natDegree = G.edgeRingDim k ∧
      (hPoly G).natDegree = G.indepNum ∧
      aInvariant G = 0 := by
  let : Fintype V := Fintype.ofFinite V
  have hdeg : (hPoly G).natDegree = G.indepNum :=
    (natDegree_hPoly_cameronWalker G hconn hCW).2 hnot
  have hdim : G.edgeRingDim k = G.indepNum := (dim_edgeRing_eq_indepNum k G).2
  refine ⟨hdeg.trans hdim.symm, hdeg, ?_⟩
  rw [aInvariant_def, hdeg, sub_self]

end MainTheorem

/-! ### Concrete 18-Vertex Cameron–Walker Example -/

section ConcreteExample

/-- The 18-vertex bipartite-core Cameron–Walker example graph: leaves `t_1..t_5` (`0..4`), upper
bipartite vertices `m_1, m_2, m_3` (`5, 6, 7`), lower bipartite vertices
`u_1 = k_1, u_2 = k_2, u_3 = k_3, k_4` (`8, 9, 10, 11`), and pendant triangle vertices
`d_1..d_4` (`12..15` at `k_1 = 8`) and `e_1, e_2` (`16, 17` at `k_3 = 10`). -/
def cameronExampleGraph : SimpleGraph (Fin 18) :=
  SimpleGraph.fromRel fun a b ↦
    (a, b) ∈ ([(5, 0), (5, 1), (5, 2), (5, 8), (5, 10),
      (6, 3), (6, 9), (6, 10), (7, 4), (7, 9), (7, 10), (7, 11),
      (8, 12), (8, 13), (8, 14), (8, 15), (12, 13), (14, 15),
      (10, 16), (10, 17), (16, 17)] : List (Fin 18 × Fin 18))

private instance : DecidableRel cameronExampleGraph.Adj := by
  dsimp only [cameronExampleGraph]; infer_instance

/-- `cameronExampleGraph` is connected. -/
theorem cameronExampleGraph_connected : cameronExampleGraph.Connected := by
  let G := cameronExampleGraph
  have h5 : G.Reachable 5 10 := (by decide : G.Adj 5 10).reachable
  have h6 : G.Reachable 6 10 := (by decide : G.Adj 6 10).reachable
  have h7 : G.Reachable 7 10 := (by decide : G.Adj 7 10).reachable
  have h8 : G.Reachable 8 10 := (by decide : G.Adj 8 5).reachable.trans h5
  have hstep : ∀ v : Fin 18, v = 10 ∨ G.Adj v 10 ∨ G.Adj v 5 ∨ G.Adj v 6 ∨
      G.Adj v 7 ∨ G.Adj v 8 := by decide
  have hr : ∀ v : Fin 18, G.Reachable v 10 := fun v ↦ by
    rcases hstep v with rfl | h | h | h | h | h
    · exact Reachable.refl 10
    · exact h.reachable
    · exact h.reachable.trans h5
    · exact h.reachable.trans h6
    · exact h.reachable.trans h7
    · exact h.reachable.trans h8
  exact Connected.mk fun x y ↦ (hr x).trans (hr y).symm

/-- `cameronExampleGraph` is a bipartite-core Cameron–Walker graph. -/
theorem cameronExampleGraph_isBipartiteCore :
    IsCameronWalkerBipartiteCore cameronExampleGraph := by
  rw [isCameronWalkerBipartiteCore_def]
  let U₀ : Set (Fin 18) := {x | 5 ≤ x.val ∧ x.val ≤ 7}
  let V₀ : Set (Fin 18) := {x | 8 ≤ x.val ∧ x.val ≤ 11}
  let L : Set (Fin 18) := {x | x.val < 5}
  let T : Set (Fin 18) := {x | 12 ≤ x.val}
  have hUV : Disjoint U₀ V₀ := Set.disjoint_left.mpr fun _ h1 h2 ↦ by
    simp only [U₀, V₀, Set.mem_ofPred_eq] at h1 h2; omega
  refine ⟨U₀, V₀, L, T, hUV,
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by simp only [U₀, L, Set.mem_ofPred_eq] at h1 h2; omega,
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by simp only [U₀, T, Set.mem_ofPred_eq] at h1 h2; omega,
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by simp only [V₀, L, Set.mem_ofPred_eq] at h1 h2; omega,
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by simp only [V₀, T, Set.mem_ofPred_eq] at h1 h2; omega,
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by simp only [L, T, Set.mem_ofPred_eq] at h1 h2; omega,
    by ext x; simp only [Set.mem_union, Set.mem_univ, iff_true, U₀, V₀, L, T,
        Set.mem_ofPred_eq]; omega,
    ⟨5, by simp [U₀]⟩, ⟨8, by simp [V₀]⟩, ?_, ?_, ?_, ?_, ?_⟩
  · let G₀ := cameronExampleGraph.induce (U₀ ∪ V₀)
    let v10 : (U₀ ∪ V₀ : Set (Fin 18)) := ⟨10, Or.inr (by simp [V₀])⟩
    let v5 : (U₀ ∪ V₀ : Set (Fin 18)) := ⟨5, Or.inl (by simp [U₀])⟩
    let v6 : (U₀ ∪ V₀ : Set (Fin 18)) := ⟨6, Or.inl (by simp [U₀])⟩
    let v7 : (U₀ ∪ V₀ : Set (Fin 18)) := ⟨7, Or.inl (by simp [U₀])⟩
    have : Nonempty (U₀ ∪ V₀ : Set (Fin 18)) := ⟨v10⟩
    have h5 : G₀.Reachable v5 v10 := (show G₀.Adj v5 v10 from by decide).reachable
    have h6 : G₀.Reachable v6 v10 := (show G₀.Adj v6 v10 from by decide).reachable
    have h7 : G₀.Reachable v7 v10 := (show G₀.Adj v7 v10 from by decide).reachable
    have hstep : ∀ z : Fin 18, ((5 ≤ z.val ∧ z.val ≤ 7) ∨ (8 ≤ z.val ∧ z.val ≤ 11)) →
        z = 10 ∨ cameronExampleGraph.Adj z 10 ∨ cameronExampleGraph.Adj z 5 ∨
          cameronExampleGraph.Adj z 6 ∨ cameronExampleGraph.Adj z 7 := by decide
    have hr : ∀ z : (U₀ ∪ V₀ : Set (Fin 18)), G₀.Reachable z v10 := fun ⟨z, hz⟩ ↦ by
      rcases hstep z hz with rfl | h | h | h | h
      · exact Reachable.refl v10
      · exact (show G₀.Adj ⟨z, hz⟩ v10 from h).reachable
      · exact (show G₀.Adj ⟨z, hz⟩ v5 from h).reachable.trans h5
      · exact (show G₀.Adj ⟨z, hz⟩ v6 from h).reachable.trans h6
      · exact (show G₀.Adj ⟨z, hz⟩ v7 from h).reachable.trans h7
    exact Connected.mk fun x y ↦ (hr x).trans (hr y).symm
  · refine ⟨Set.disjoint_left.mpr fun _ hx hy ↦ Set.disjoint_left.mp hUV hx hy, ?_⟩
    have hbip_dec : ∀ a b : Fin 18, 5 ≤ a.val → a.val ≤ 11 → 5 ≤ b.val → b.val ≤ 11 →
        cameronExampleGraph.Adj a b → ((5 ≤ a.val ∧ a.val ≤ 7) ∧ (8 ≤ b.val ∧ b.val ≤ 11)) ∨
        ((8 ≤ a.val ∧ a.val ≤ 11) ∧ (5 ≤ b.val ∧ b.val ≤ 7)) := by decide
    intro ⟨a, ha⟩ ⟨b, hb⟩ hab; simp only [Set.mem_union, U₀, V₀, Set.mem_ofPred_eq] at ha hb
    exact hbip_dec a b (by omega) (by omega) (by omega) (by omega) hab
  · have hL_dec : ∀ l : Fin 18, l.val < 5 →
        (∃ u : Fin 18, cameronExampleGraph.Adj l u ∧
          ∀ w : Fin 18, cameronExampleGraph.Adj l w → w = u) ∧
        ∃ u : Fin 18, (5 ≤ u.val ∧ u.val ≤ 7) ∧ cameronExampleGraph.Adj l u := by decide
    exact fun l hl ↦ ⟨(SimpleGraph.isLeaf_def (G := cameronExampleGraph) (v := l)).mpr
      (hL_dec l hl).1, (hL_dec l hl).2⟩
  · exact (by decide : ∀ u : Fin 18, (5 ≤ u.val ∧ u.val ≤ 7) →
        ∃ l : Fin 18, l.val < 5 ∧ cameronExampleGraph.Adj u l)
  · exact (by decide : ∀ y : Fin 18, 12 ≤ y.val →
        ∃ v : Fin 18, (8 ≤ v.val ∧ v.val ≤ 11) ∧
        ∃ y' : Fin 18, 12 ≤ y'.val ∧ y' ≠ y ∧ cameronExampleGraph.Adj y y' ∧
          cameronExampleGraph.Adj y v ∧ cameronExampleGraph.Adj y' v ∧
          ∀ w : Fin 18, cameronExampleGraph.Adj y w → w = y' ∨ w = v)

/-- `cameronExampleGraph` is a Cameron–Walker graph with `ν(G) = μ(G) = 6`. -/
theorem cameronExampleGraph_isCameronWalker :
    IsCameronWalker cameronExampleGraph ∧
      cameronExampleGraph.inducedMatchingNumber = 6 ∧
      cameronExampleGraph.matchingNumber = 6 := by
  have hCW : IsCameronWalker cameronExampleGraph :=
    (cameronWalker_iff cameronExampleGraph cameronExampleGraph_connected).mpr
      (Or.inr (Or.inr cameronExampleGraph_isBipartiteCore))
  let p : Fin 6 → Fin 18 × Fin 18
    | 0 => (5, 0) | 1 => (6, 3) | 2 => (7, 4)
    | 3 => (12, 13) | 4 => (14, 15) | 5 => (16, 17)
  let f : Fin 6 → Sym2 (Fin 18) := fun i ↦ s((p i).1, (p i).2)
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    have hdec : ∀ i j : Fin 6,
        (((p i).1 = (p j).1 ∧ (p i).2 = (p j).2) ∨
          ((p i).1 = (p j).2 ∧ (p i).2 = (p j).1)) → i = j := by decide
    exact hdec i j (Sym2.eq_iff.mp hij)
  have hM : cameronExampleGraph.IsInducedMatching (Set.range f) := by
    refine isInducedMatching_iff.mpr ⟨?_, ?_⟩
    · have hadj : ∀ i : Fin 6, cameronExampleGraph.Adj (p i).1 (p i).2 := by decide
      rintro _ ⟨i, rfl⟩; exact hadj i
    · have hind : ∀ i j : Fin 6, i ≠ j →
          ∀ u v : Fin 18, (u = (p i).1 ∨ u = (p i).2) → (v = (p j).1 ∨ v = (p j).2) →
            u ≠ v ∧ ¬ cameronExampleGraph.Adj u v := by decide
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne u hu v hv
      exact hind i j (fun h ↦ hne (congrArg f h)) u v (Sym2.mem_iff.mp hu) (Sym2.mem_iff.mp hv)
  have hge6 : 6 ≤ cameronExampleGraph.inducedMatchingNumber := by
    have hc : (Set.range f).ncard = 6 := by
      rw [← Set.image_univ, Set.ncard_image_of_injective _ hf_inj, Set.ncard_univ, Nat.card_fin]
    have hle := hM.ncard_le_inducedMatchingNumber
    rwa [hc] at hle
  have hle6 : cameronExampleGraph.matchingNumber ≤ 6 := by
    refine matchingNumber_le_of_forall_matching fun k g₁ g₂ hg₁ hg₂ hg12 hadj ↦ ?_
    let cov : Fin 18 → Fin 18 → Fin 6 := fun a b ↦
      if a == 5 || b == 5 then 0
      else if a == 6 || b == 6 then 1
      else if a == 7 || b == 7 then 2
      else if a == 12 || a == 13 || b == 12 || b == 13 then 3
      else if a == 14 || a == 15 || b == 14 || b == 15 then 4
      else 5
    have hc0 : ∀ a b : Fin 18, cameronExampleGraph.Adj a b → cov a b = 0 →
        a = 5 ∨ b = 5 := by decide
    have hc1 : ∀ a b : Fin 18, cameronExampleGraph.Adj a b → cov a b = 1 →
        a = 6 ∨ b = 6 := by decide
    have hc2 : ∀ a b : Fin 18, cameronExampleGraph.Adj a b → cov a b = 2 →
        a = 7 ∨ b = 7 := by decide
    have hc3 : ∀ a b : Fin 18, cameronExampleGraph.Adj a b → cov a b = 3 →
        (a = 8 ∨ a = 12 ∨ a = 13) ∧ (b = 8 ∨ b = 12 ∨ b = 13) := by decide
    have hc4 : ∀ a b : Fin 18, cameronExampleGraph.Adj a b → cov a b = 4 →
        (a = 8 ∨ a = 14 ∨ a = 15) ∧ (b = 8 ∨ b = 14 ∨ b = 15) := by decide
    have hc5 : ∀ a b : Fin 18, cameronExampleGraph.Adj a b → cov a b = 5 →
        (a = 10 ∨ a = 16 ∨ a = 17) ∧ (b = 10 ∨ b = 16 ∨ b = 17) := by decide
    let cover : Fin k → Fin 6 := fun r ↦ cov (g₁ r) (g₂ r)
    have hcov_inj : Function.Injective cover := fun r₁ r₂ hEq ↦ by
      by_contra hne
      have hshare : ∀ c : Fin 18, (g₁ r₁ = c ∨ g₂ r₁ = c) → (g₁ r₂ = c ∨ g₂ r₂ = c) → False := by
        rintro c (h1 | h1) (h2 | h2)
        · exact hne (hg₁ (h1.trans h2.symm))
        · exact hg12 r₁ r₂ (h1.trans h2.symm)
        · exact hg12 r₂ r₁ (h2.trans h1.symm)
        · exact hne (hg₂ (h1.trans h2.symm))
      have htri : ∀ {x y z : Fin 18},
          ((g₁ r₁ = x ∨ g₁ r₁ = y ∨ g₁ r₁ = z) ∧ (g₂ r₁ = x ∨ g₂ r₁ = y ∨ g₂ r₁ = z)) →
          ((g₁ r₂ = x ∨ g₁ r₂ = y ∨ g₁ r₂ = z) ∧ (g₂ r₂ = x ∨ g₂ r₂ = y ∨ g₂ r₂ = z)) → False :=
        fun a1 a2 ↦ four_distinct_not_subset_three (hg12 r₁ r₁) (fun h ↦ hne (hg₁ h)) (hg12 r₁ r₂)
          (fun h ↦ hg12 r₂ r₁ h.symm) (fun h ↦ hne (hg₂ h)) (hg12 r₂ r₂) a1.1 a1.2 a2.1 a2.2
      match hc : cover r₁ with
      | 0 => exact hshare 5 (hc0 _ _ (hadj r₁) hc) (hc0 _ _ (hadj r₂) (hEq.symm.trans hc))
      | 1 => exact hshare 6 (hc1 _ _ (hadj r₁) hc) (hc1 _ _ (hadj r₂) (hEq.symm.trans hc))
      | 2 => exact hshare 7 (hc2 _ _ (hadj r₁) hc) (hc2 _ _ (hadj r₂) (hEq.symm.trans hc))
      | 3 => exact htri (hc3 _ _ (hadj r₁) hc) (hc3 _ _ (hadj r₂) (hEq.symm.trans hc))
      | 4 => exact htri (hc4 _ _ (hadj r₁) hc) (hc4 _ _ (hadj r₂) (hEq.symm.trans hc))
      | 5 => exact htri (hc5 _ _ (hadj r₁) hc) (hc5 _ _ (hadj r₂) (hEq.symm.trans hc))
    simpa using Fintype.card_le_of_injective cover hcov_inj
  rw [isCameronWalker_def] at hCW
  exact ⟨hCW, by omega, by omega⟩

/-- In `cameronExampleGraph - N[u_1]` (where `u_1 = 8`), vertices `t_1, t_2, t_3` (`0, 1, 2`)
become isolated. -/
theorem cameronExampleGraph_deleteClosedNeighborhood_has_isolated :
    ∃ (h0 : (0 : Fin 18) ∉ cameronExampleGraph.closedNeighborSet 8)
      (h1 : (1 : Fin 18) ∉ cameronExampleGraph.closedNeighborSet 8)
      (h2 : (2 : Fin 18) ∉ cameronExampleGraph.closedNeighborSet 8),
      (cameronExampleGraph.deleteClosedNeighborhood 8).IsIsolated ⟨0, h0⟩ ∧
      (cameronExampleGraph.deleteClosedNeighborhood 8).IsIsolated ⟨1, h1⟩ ∧
      (cameronExampleGraph.deleteClosedNeighborhood 8).IsIsolated ⟨2, h2⟩ := by
  have hdec : ∀ v : Fin 18, (v = 0 ∨ v = 1 ∨ v = 2) →
      (¬ (v = 8 ∨ cameronExampleGraph.Adj 8 v)) ∧
      ∀ w : Fin 18, cameronExampleGraph.Adj v w →
        (w = 8 ∨ cameronExampleGraph.Adj 8 w) := by decide
  have hiso : ∀ v : Fin 18, (v = 0 ∨ v = 1 ∨ v = 2) →
      ∃ hv : v ∉ cameronExampleGraph.closedNeighborSet 8,
        (cameronExampleGraph.deleteClosedNeighborhood 8).IsIsolated ⟨v, hv⟩ := fun v hv ↦ by
    obtain ⟨hnot, hnbr⟩ := hdec v hv
    refine ⟨by rwa [SimpleGraph.mem_closedNeighborSet], ?_⟩
    rintro ⟨w, hw⟩ hadj
    rw [SimpleGraph.deleteClosedNeighborhood_adj] at hadj
    exact hw (by rw [SimpleGraph.mem_closedNeighborSet]; exact hnbr w hadj)
  obtain ⟨h0, i0⟩ := hiso 0 (Or.inl rfl)
  obtain ⟨h1, i1⟩ := hiso 1 (Or.inr (Or.inl rfl))
  obtain ⟨h2, i2⟩ := hiso 2 (Or.inr (Or.inr rfl))
  exact ⟨h0, h1, h2, i0, i1, i2⟩

private def cameronExampleStarExtra : Fin 6 → ℕ
  | 0 => 2 | 1 => 0 | 2 => 1 | _ => 0

private def cameronExampleStarFamily (i : Fin 6) :
    SimpleGraph (Fin (cameronExampleStarExtra i + 2)) :=
  SimpleGraph.starGraph 0

private def cameronExampleToStar : Fin 18 → Σ i : Fin 6, Fin (cameronExampleStarExtra i + 2)
  | 5 => ⟨0, 0⟩ | 0 => ⟨0, 1⟩ | 1 => ⟨0, ⟨2, by decide⟩⟩ | 2 => ⟨0, ⟨3, by decide⟩⟩
  | 6 => ⟨1, 0⟩ | 3 => ⟨1, 1⟩
  | 7 => ⟨2, 0⟩ | 4 => ⟨2, 1⟩ | 11 => ⟨2, ⟨2, by decide⟩⟩
  | 12 => ⟨3, 0⟩ | 13 => ⟨3, 1⟩ | 14 => ⟨4, 0⟩ | 15 => ⟨4, 1⟩
  | 16 => ⟨5, 0⟩ | _ => ⟨5, 1⟩

private def cameronExampleFromStar : (Σ i : Fin 6, Fin (cameronExampleStarExtra i + 2)) → Fin 18
  | ⟨0, ⟨0, _⟩⟩ => 5 | ⟨0, ⟨1, _⟩⟩ => 0 | ⟨0, ⟨2, _⟩⟩ => 1 | ⟨0, ⟨3, _⟩⟩ => 2
  | ⟨1, ⟨0, _⟩⟩ => 6 | ⟨1, ⟨1, _⟩⟩ => 3
  | ⟨2, ⟨0, _⟩⟩ => 7 | ⟨2, ⟨1, _⟩⟩ => 4 | ⟨2, ⟨2, _⟩⟩ => 11
  | ⟨3, ⟨0, _⟩⟩ => 12 | ⟨3, ⟨1, _⟩⟩ => 13 | ⟨4, ⟨0, _⟩⟩ => 14 | ⟨4, ⟨1, _⟩⟩ => 15
  | ⟨5, ⟨0, _⟩⟩ => 16 | ⟨5, ⟨1, _⟩⟩ => 17

/-- Deleting `{u_1, u_2, u_3} = {8, 9, 10}` from `cameronExampleGraph` yields a graph isomorphic
to the disjoint union of 6 nontrivial star graphs. -/
theorem cameronExampleGraph_deleteU_iso_stars :
    ∃ (VS : Fin 6 → Type) (S : ∀ i : Fin 6, SimpleGraph (VS i)),
      (∀ i, IsStarGraph (S i) ∧ Nontrivial (VS i)) ∧
      Nonempty (deleteVertices cameronExampleGraph ({8, 9, 10} : Set (Fin 18)) ≃g
        SimpleGraph.disjointUnion S) := by
  refine ⟨fun i ↦ Fin (cameronExampleStarExtra i + 2), cameronExampleStarFamily, ?_, ?_⟩
  · exact fun _ ↦ ⟨isStarGraph_starGraph _, ⟨⟨0, 1, by simp⟩⟩⟩
  · have hmem : ∀ s : Σ i : Fin 6, Fin (cameronExampleStarExtra i + 2),
        cameronExampleFromStar s ≠ 8 ∧ cameronExampleFromStar s ≠ 9 ∧
          cameronExampleFromStar s ≠ 10 := by decide
    have hleft : ∀ x : Fin 18, x ≠ 8 → x ≠ 9 → x ≠ 10 →
        cameronExampleFromStar (cameronExampleToStar x) = x := by decide
    have hright : ∀ s : Σ i : Fin 6, Fin (cameronExampleStarExtra i + 2),
        cameronExampleToStar (cameronExampleFromStar s) = s := by decide
    have hrel : ∀ x y : Fin 18, x ≠ 8 → x ≠ 9 → x ≠ 10 → y ≠ 8 → y ≠ 9 → y ≠ 10 →
        (cameronExampleGraph.Adj x y ↔
          (cameronExampleToStar x).1 = (cameronExampleToStar y).1 ∧
          (cameronExampleToStar x).2.val ≠ (cameronExampleToStar y).2.val ∧
          ((cameronExampleToStar x).2.val = 0 ∨ (cameronExampleToStar y).2.val = 0)) := by
      decide
    have hstar : ∀ s₁ s₂ : Σ i : Fin 6, Fin (cameronExampleStarExtra i + 2),
        (SimpleGraph.disjointUnion cameronExampleStarFamily).Adj s₁ s₂ ↔
        s₁.1 = s₂.1 ∧ s₁.2.val ≠ s₂.2.val ∧ (s₁.2.val = 0 ∨ s₂.2.val = 0) := by
      rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; rw [SimpleGraph.disjointUnion_adj]; constructor
      · rintro ⟨h, hadj⟩; cases h
        simp only [cameronExampleStarFamily, starGraph_adj, ne_eq, Fin.ext_iff,
          Fin.val_zero] at hadj
        exact ⟨rfl, hadj⟩
      · rintro ⟨h, hne, h0⟩; cases h; refine ⟨rfl, ?_⟩
        simp only [cameronExampleStarFamily, starGraph_adj, ne_eq, Fin.ext_iff, Fin.val_zero]
        exact ⟨hne, h0⟩
    refine ⟨{ toFun := fun x ↦ cameronExampleToStar x.1
              invFun := fun s ↦ ⟨cameronExampleFromStar s, by
                have hs := hmem s; simp [hs.1, hs.2.1, hs.2.2]⟩
              left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
                exact hleft x hx.1 hx.2.1 hx.2.2)
              right_inv := hright
              map_rel_iff' := fun {a b} ↦ by
                have ha := a.2; have hb := b.2
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ha hb
                rw [deleteVertices_adj]
                exact (hstar _ _).trans
                  (hrel a.1 b.1 ha.1 ha.2.1 ha.2.2 hb.1 hb.2.1 hb.2.2).symm }⟩

/-- For `cameronExampleGraph`, `deg h_{R/I(G)}(t) = α(G)`. -/
theorem natDegree_hPoly_cameronExampleGraph :
    (hPoly cameronExampleGraph).natDegree = cameronExampleGraph.indepNum :=
  natDegree_hPoly_cameronWalkerTypeIII cameronExampleGraph cameronExampleGraph_isBipartiteCore

end ConcreteExample

end Papers.arxiv_2602_12169
