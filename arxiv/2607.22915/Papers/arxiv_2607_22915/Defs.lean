module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Clow, "MAD Phase Transitions in
   the Oriented Chromatic Number", arXiv:2607.22915, https://arxiv.org/abs/2607.22915. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.ComprehensiveDigraph
public import PaperLib.Combinatorics.Digraph.OrientedColoring
public import PaperLib.Combinatorics.Digraph.RobustExpander
public import PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree

import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases

/-!
# Oriented Chromatic Number, Comprehensive Targets, and Degeneracy Preliminaries

This module formalizes the foundational definitions and preliminary lemmas from Sections 1–3 of
Alexander Clow, *MAD Phase Transitions in the Oriented Chromatic Number* (`arXiv:2607.22915`),
building on `Digraph.totalDegree`, `Digraph.OrientedColorable`, `Digraph.orientedChromaticNumber`,
and `Digraph.IsComprehensive` from `PaperLib`:

1. **Oriented colorings and chromatic number**: `digraphTotalDegree`,
   `digraphTotalDegree_eq_degree`, `Iso.digraphTotalDegree_eq`, `OrientedColorable`,
   `digraphOrientedChromaticNumber`, `simpleOrientedChromaticNumber`, oriented cliques
   (`DigraphIsOrientedClique`, `SimpleIsOrientedClique`), and the `3`-coloring bound for
   `1`-degenerate graphs (`simpleOrientedChromaticNumber_le_three_of_isSubgraphDegenerate_one`).
2. **Signature vectors and `(k, t)`-comprehensive oriented graphs**: `SignVec`,
   `HasSignature`, `IsComprehensive`, `IsRealComprehensive`, equivalence with
   `Digraph.IsComprehensive` (`isComprehensive_iff_digraphIsComprehensive`), parameter reduction
   (`comp_step`, `comp_step_iterate`, corresponding to `Lemma: comp->`), and the lower bound
   `k + t * 2 ^ k ≤ Fintype.card W` (`IsComprehensive.card_ge`).
3. **Maximum average degree of `d`-degenerate graphs**: `mad_lt_two_mul_of_isDegenerate`
   (corresponding to `Lemma: MAD`).
4. **`1`-subdivisions of cliques**: `oneSubdivisionCliqueGraph`, `oneSubdivisionCliqueDigraph`,
   establishing `2`-degeneracy (`maxAverageDegree < 4`) and `orientedChromaticNumber ≥ t`.

## Main declarations

- `digraphTotalDegree`, `OrientedColorable`, `digraphOrientedChromaticNumber`,
  `simpleOrientedChromaticNumber`
- `simpleOrientedChromaticNumber_le_three_of_isSubgraphDegenerate_one`
- `SignVec`, `HasSignature`, `IsComprehensive`, `isComprehensive_iff_digraphIsComprehensive`,
  `IsRealComprehensive`, `comp_step`, `comp_step_iterate`
- `mad_lt_two_mul_of_isDegenerate`
- `oneSubdivisionCliqueGraph`, `oneSubdivisionCliqueDigraph`,
  `le_simpleOrientedChromaticNumber_oneSubdivisionCliqueGraph`

## Source correspondence

- `paper.tex` (`arXiv:2607.22915`):
  - Section 1 (`paper.tex:89-102`): `OrientedColorable`, `digraphOrientedChromaticNumber`,
    `simpleOrientedChromaticNumber`.
  - Section 1 (`paper.tex:138-145`): `oneSubdivisionCliqueGraph`,
    `oneSubdivisionCliqueDigraph`, `isSubgraphDegenerate_two_oneSubdivisionCliqueGraph`,
    `maxAverageDegree_oneSubdivisionCliqueGraph_lt_four`,
    `le_simpleOrientedChromaticNumber_oneSubdivisionCliqueGraph`.
  - Section 1 (`paper.tex:215`):
    `simpleOrientedChromaticNumber_le_three_of_isSubgraphDegenerate_one`.
  - Section 2 (`paper.tex:278-310`): `DigraphIsOrientedClique`, `SimpleIsOrientedClique`,
    `SignVec`, `HasSignature`, `IsComprehensive`, `IsRealComprehensive`.
  - `Lemma: MAD` (`paper.tex:346-363`): `mad_lt_two_mul_of_isDegenerate`.
  - `Lemma: comp->` (`paper.tex:367-374`): `comp_step`, `comp_step_iterate`.
  - Section 4 (`paper.tex:869`): `IsComprehensive.card_ge`.

## Formalization Notes

None.
-/

public section

open Finset Function

namespace Papers.arxiv_2607_22915

/-! ### 1. Total Degree, Oriented Colorings, and Oriented Chromatic Number -/

section OrientedColoring

variable {V W : Type*}

/-- Total degree `d⁺(v) + d⁻(v)` of a vertex `v` in a finite digraph `D`. -/
@[expose] noncomputable def digraphTotalDegree [Fintype V] (D : Digraph V) (v : V) : ℕ :=
  D.totalDegree v

/-- Definitional unfolding of `digraphTotalDegree`. -/
lemma digraphTotalDegree_def [Fintype V] (D : Digraph V) (v : V) :
    digraphTotalDegree D v = D.outDegree v + D.inDegree v :=
  Digraph.totalDegree_def D v

/-- In an orientation `D` of `G`, `digraphTotalDegree D v` equals `G.degree v`. -/
theorem digraphTotalDegree_eq_degree [Fintype V] {D : Digraph V} {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : D.IsOrientationOf G) (v : V) :
    digraphTotalDegree D v = G.degree v := by
  rw [digraphTotalDegree_def, h.outDegree_add_inDegree v]

/-- Digraph isomorphisms preserve `digraphTotalDegree`. -/
theorem Iso.digraphTotalDegree_eq [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (v : V) : digraphTotalDegree E (φ v) = digraphTotalDegree D v := by
  rw [digraphTotalDegree_def, digraphTotalDegree_def, φ.outDegree_eq, φ.inDegree_eq]

/-- An oriented digraph `D` is *oriented `k`-colorable* if it admits a digraph homomorphism into
some oriented digraph `T` on `Fin k`. -/
@[expose] def OrientedColorable (D : Digraph V) (k : ℕ) : Prop :=
  D.OrientedColorable k

/-- Definitional unfolding of `OrientedColorable`. -/
lemma orientedColorable_def (D : Digraph V) (k : ℕ) :
    OrientedColorable D k = ∃ T : Digraph (Fin k), T.IsOriented ∧ Nonempty (D.Hom T) :=
  propext Digraph.orientedColorable_iff_exists_isOriented_hom

/-- Monotonicity of `OrientedColorable` in the number of colors `k`. -/
theorem OrientedColorable.mono {D : Digraph V} {k m : ℕ} (h : OrientedColorable D k)
    (hkm : k ≤ m) : OrientedColorable D m :=
  Digraph.OrientedColorable.mono h hkm

/-- A digraph homomorphism pulls back oriented `k`-colorability. -/
theorem OrientedColorable.of_hom {D : Digraph V} {E : Digraph W} (φ : D.Hom E) {k : ℕ}
    (hE : OrientedColorable E k) : OrientedColorable D k :=
  Digraph.OrientedColorable.of_hom φ hE

/-- Every finite oriented digraph `D` on `V` is oriented `|V|`-colorable. -/
theorem orientedColorable_card [Fintype V] {D : Digraph V} (hD : D.IsOriented) :
    OrientedColorable D (Fintype.card V) := by
  rw [OrientedColorable, ← Nat.card_eq_fintype_card]
  exact Digraph.orientedColorable_of_finite hD

/-- If `D` is oriented and `D.Hom T` holds for an oriented `T : Digraph W` with `[Fintype W]`,
then `D` is oriented `|W|`-colorable. -/
theorem orientedColorable_of_hom_oriented [Fintype W] {D : Digraph V} {T : Digraph W}
    (hT : T.IsOriented) (φ : D.Hom T) : OrientedColorable D (Fintype.card W) :=
  (orientedColorable_card hT).of_hom φ

/-- If `D` admits a homomorphism to an oriented digraph `T` on `Fin k`, then `D` is oriented
`k`-colorable. -/
theorem orientedColorable_of_hom_fin {D : Digraph V} {k : ℕ} {T : Digraph (Fin k)}
    (hT : T.IsOriented) (φ : D.Hom T) : OrientedColorable D k :=
  Digraph.orientedColorable_iff_exists_isOriented_hom.mpr ⟨T, hT, ⟨φ⟩⟩

/-- The *oriented chromatic number* `χ_o(D)` of a digraph `D`, defined as the infimum of all `k`
for which `D` is oriented `k`-colorable. -/
@[expose] noncomputable def digraphOrientedChromaticNumber (D : Digraph V) : ℕ :=
  D.orientedChromaticNumber

/-- Definitional unfolding of `digraphOrientedChromaticNumber`. -/
lemma digraphOrientedChromaticNumber_def (D : Digraph V) :
    digraphOrientedChromaticNumber D = sInf {k : ℕ | OrientedColorable D k} := by
  change D.orientedChromaticNumber = sInf {k : ℕ | D.OrientedColorable k}
  by_cases hne : ∃ n : ℕ, D.OrientedColorable n
  · obtain ⟨n, hn⟩ := hne
    rw [Digraph.orientedChromaticNumber_def, hn.orientedEchromaticNumber_eq_sInf,
      ENat.toNat_natCast]
  · push Not at hne
    have htop : D.orientedEchromaticNumber = ⊤ := by
      by_contra hntop
      obtain ⟨n, hn⟩ := Digraph.orientedEchromaticNumber_ne_top_iff.mp hntop
      exact hne n hn
    have hset : {k : ℕ | D.OrientedColorable k} = ∅ := by
      ext k; simp [hne k]
    rw [Digraph.orientedChromaticNumber_def, htop, ENat.toNat_top, hset, Nat.sInf_empty]

/-- Threshold characterization of `digraphOrientedChromaticNumber` on finite oriented digraphs. -/
theorem digraphOrientedChromaticNumber_le_iff [Finite V] {D : Digraph V} (hD : D.IsOriented)
    (k : ℕ) : digraphOrientedChromaticNumber D ≤ k ↔ OrientedColorable D k :=
  hD.orientedChromaticNumber_le_iff_orientedColorable

/-- On a finite oriented digraph `D`, `χ_o(D) ≤ |V|`. -/
theorem digraphOrientedChromaticNumber_le_card [Fintype V] {D : Digraph V} (hD : D.IsOriented) :
    digraphOrientedChromaticNumber D ≤ Fintype.card V :=
  (digraphOrientedChromaticNumber_le_iff hD _).mpr (orientedColorable_card hD)

/-- If `D` is finite and oriented and admits a homomorphism to an oriented `T : Digraph W` with
`[Fintype W]`, then `χ_o(D) ≤ |W|`. -/
theorem digraphOrientedChromaticNumber_le_card_of_hom [Finite V] [Fintype W] {D : Digraph V}
    {T : Digraph W} (hD : D.IsOriented) (hT : T.IsOriented) (φ : D.Hom T) :
    digraphOrientedChromaticNumber D ≤ Fintype.card W :=
  (digraphOrientedChromaticNumber_le_iff hD _).mpr (orientedColorable_of_hom_oriented hT φ)

/-- The *oriented chromatic number* `χ_o(G)` of a simple graph `G`, defined as the maximum
of `D.orientedChromaticNumber` over all orientations `D` of `G`. -/
@[expose] noncomputable def simpleOrientedChromaticNumber (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ D : Digraph V, D.IsOrientationOf G ∧ D.orientedChromaticNumber = k}

/-- Definitional unfolding of `simpleOrientedChromaticNumber`. -/
lemma simpleOrientedChromaticNumber_def (G : SimpleGraph V) :
    simpleOrientedChromaticNumber G =
      sSup {k : ℕ | ∃ D : Digraph V, D.IsOrientationOf G ∧ D.orientedChromaticNumber = k} :=
  rfl

private lemma orientedSet_nonempty (G : SimpleGraph V) :
    {k : ℕ | ∃ D : Digraph V, D.IsOrientationOf G ∧
      D.orientedChromaticNumber = k}.Nonempty := by
  obtain ⟨D, hD⟩ := G.exists_isOrientationOf
  exact ⟨D.orientedChromaticNumber, D, hD, rfl⟩

private lemma orientedSet_bddAbove [Finite V] (G : SimpleGraph V) :
    BddAbove
      {k : ℕ | ∃ D : Digraph V, D.IsOrientationOf G ∧ D.orientedChromaticNumber = k} := by
  refine ⟨Nat.card V, ?_⟩
  rintro k ⟨D, hD, rfl⟩
  exact hD.isOriented.orientedChromaticNumber_le_card

/-- For any orientation `D` of `G`, `D.orientedChromaticNumber ≤ χ_o(G)`. -/
theorem orientedChromaticNumber_le_simple [Finite V] {G : SimpleGraph V} {D : Digraph V}
    (hD : D.IsOrientationOf G) :
    D.orientedChromaticNumber ≤ simpleOrientedChromaticNumber G :=
  le_csSup (orientedSet_bddAbove G) ⟨D, hD, rfl⟩

/-- For any orientation `D` of `G`, `χ_o(D) ≤ χ_o(G)`. -/
theorem digraphOrientedChromaticNumber_le_simple [Finite V] {G : SimpleGraph V} {D : Digraph V}
    (hD : D.IsOrientationOf G) :
    digraphOrientedChromaticNumber D ≤ simpleOrientedChromaticNumber G :=
  orientedChromaticNumber_le_simple hD

/-- Upper bound `χ_o(G) ≤ m` iff every orientation of `G` is oriented `m`-colorable. -/
theorem simpleOrientedChromaticNumber_le_iff [Finite V] (G : SimpleGraph V) (m : ℕ) :
    simpleOrientedChromaticNumber G ≤ m ↔
      ∀ D : Digraph V, D.IsOrientationOf G → D.OrientedColorable m := by
  constructor
  · intro hle D hD
    exact (hD.isOriented.orientedChromaticNumber_le_iff_orientedColorable).mp
      ((orientedChromaticNumber_le_simple hD).trans hle)
  · intro hall
    refine csSup_le (orientedSet_nonempty G) ?_
    rintro k ⟨D, hD, rfl⟩
    exact (hD.isOriented.orientedChromaticNumber_le_iff_orientedColorable).mpr (hall D hD)

/-- For any finite simple graph `G`, `χ_o(G) ≤ |V|`. -/
theorem simpleOrientedChromaticNumber_le_card [Fintype V] (G : SimpleGraph V) :
    simpleOrientedChromaticNumber G ≤ Fintype.card V :=
  (simpleOrientedChromaticNumber_le_iff G _).mpr fun _ hD ↦ by
    rw [← Nat.card_eq_fintype_card]
    exact Digraph.orientedColorable_of_finite hD.isOriented

/-- A finite oriented digraph `D` is an *oriented clique* if `χ_o(D) = |V|`. -/
@[expose] def DigraphIsOrientedClique [Fintype V] (D : Digraph V) : Prop :=
  D.IsOriented ∧ D.orientedChromaticNumber = Fintype.card V

/-- A finite simple graph `G` is an *oriented clique* if `χ_o(G) = |V|`. -/
@[expose] def SimpleIsOrientedClique [Fintype V] (G : SimpleGraph V) : Prop :=
  simpleOrientedChromaticNumber G = Fintype.card V

/-- Every `1`-degenerate finite simple graph `G` satisfies `χ_o(G) ≤ 3` (via a greedy orientation
coloring into the cyclic `3`-tournament `Digraph.cycTournamentFinThree`). -/
theorem simpleOrientedChromaticNumber_le_three_of_isSubgraphDegenerate_one [Finite V]
    {G : SimpleGraph V} (hdeg : G.IsSubgraphDegenerate 1) :
    simpleOrientedChromaticNumber G ≤ 3 := by
  classical
  rw [simpleOrientedChromaticNumber_le_iff]
  intro D hD
  obtain ⟨ord, hord0⟩ := hdeg.isDegenerate
  have hord := SimpleGraph.isDegeneracyOrdering_iff_card_earlierNeighborFinset_le.mp hord0
  let T := Digraph.cycTournamentFinThree
  have hT : T.IsOriented := Digraph.isTournament_cycTournamentFinThree.isOriented
  have hex : ∀ m : ℕ, ∀ (hm : m ≤ Nat.card V), ∃ c : Fin m → Fin 3,
      ∀ (a b : Fin m), D.Adj (ord ⟨a.1, lt_of_lt_of_le a.2 hm⟩)
        (ord ⟨b.1, lt_of_lt_of_le b.2 hm⟩) → T.Adj (c a) (c b) := by
    intro m
    induction m with
    | zero => intro _; exact ⟨fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a⟩
    | succ m ih =>
      intro hm
      obtain ⟨c, hc⟩ := ih (Nat.le_of_succ_le hm)
      let idx : Fin (Nat.card V) := ⟨m, hm⟩
      let S := G.earlierNeighborFinset ord idx
      have hcardS : #S ≤ 1 := hord idx
      let nextColor : Fin 3 :=
        if hne : S.Nonempty then
          let j := hne.choose
          have hjS : j ∈ S := hne.choose_spec
          have hjm : j.1 < m := (SimpleGraph.mem_earlierNeighborFinset.mp hjS).1
          let cj : Fin 3 := c ⟨j.1, hjm⟩
          if D.Adj (ord j) (ord idx) then cj + 1 else cj - 1
        else 0
      refine ⟨Fin.snoc c nextColor, fun a b ↦ ?_⟩
      refine Fin.lastCases ?_ ?_ a
      · refine Fin.lastCases ?_ ?_ b
        · intro hab
          exact False.elim (hD.isLoopless.not_adj_self _ hab)
        · intro b' hab
          let jb : Fin (Nat.card V) := ⟨b'.1, lt_of_lt_of_le b'.2 (Nat.le_of_succ_le hm)⟩
          have hb'S : jb ∈ S :=
            SimpleGraph.mem_earlierNeighborFinset.mpr ⟨b'.2, (hD.adj_of_adj hab).symm⟩
          have hne : S.Nonempty := ⟨jb, hb'S⟩
          have heq_j : hne.choose = jb :=
            Finset.card_le_one.mp hcardS _ hne.choose_spec _ hb'S
          have hnot_adj : ¬ D.Adj (ord hne.choose) (ord idx) := by
            rw [heq_j]; exact hD.isOriented.not_adj_symm hab
          have hc_eq :
              c ⟨hne.choose.1, (SimpleGraph.mem_earlierNeighborFinset.mp hne.choose_spec).1⟩ =
                c b' := by
            have hval_j : hne.choose.1 = b'.1 := congrArg Fin.val heq_j
            congr 1; exact Fin.ext hval_j
          have hval : nextColor = c b' - 1 := by
            dsimp only [nextColor]
            simp only [hne, hnot_adj, ↓reduceDIte, ↓reduceIte, hc_eq]
          simp only [Fin.snoc_last, Fin.snoc_castSucc, hval]
          generalize c b' = cb
          fin_cases cb <;> decide
      · intro a'
        refine Fin.lastCases ?_ ?_ b
        · intro hab
          let ja : Fin (Nat.card V) := ⟨a'.1, lt_of_lt_of_le a'.2 (Nat.le_of_succ_le hm)⟩
          have ha'S : ja ∈ S :=
            SimpleGraph.mem_earlierNeighborFinset.mpr ⟨a'.2, hD.adj_of_adj hab⟩
          have hne : S.Nonempty := ⟨ja, ha'S⟩
          have heq_j : hne.choose = ja :=
            Finset.card_le_one.mp hcardS _ hne.choose_spec _ ha'S
          have hadj_j : D.Adj (ord hne.choose) (ord idx) := by
            rw [heq_j]; exact hab
          have hc_eq :
              c ⟨hne.choose.1, (SimpleGraph.mem_earlierNeighborFinset.mp hne.choose_spec).1⟩ =
                c a' := by
            have hval_j : hne.choose.1 = a'.1 := congrArg Fin.val heq_j
            congr 1; exact Fin.ext hval_j
          have hval : nextColor = c a' + 1 := by
            dsimp only [nextColor]
            simp only [hne, hadj_j, ↓reduceDIte, ↓reduceIte, hc_eq]
          simp only [Fin.snoc_last, Fin.snoc_castSucc, hval]
          generalize c a' = ca
          fin_cases ca <;> decide
        · intro b' hab
          simp only [Fin.snoc_castSucc]
          exact hc a' b' hab
  obtain ⟨c, hc⟩ := hex (Nat.card V) le_rfl
  refine Digraph.orientedColorable_iff_exists_isOriented_hom.mpr
    ⟨T, hT, ⟨⟨fun v ↦ c (ord.symm v), fun {u v} huv ↦ ?_⟩⟩⟩
  have h1 : ord ⟨(ord.symm u).1, (ord.symm u).2⟩ = u := by simp
  have h2 : ord ⟨(ord.symm v).1, (ord.symm v).2⟩ = v := by simp
  exact hc (ord.symm u) (ord.symm v) (by simpa [h1, h2] using huv)

end OrientedColoring

/-! ### 2. Signature Vectors and `(k, t)`-Comprehensive Oriented Graphs -/

section Comprehensive

variable {W : Type*}

/-- A sign vector in `{-1, 1}^k`, encoded via `Fin k → Bool` (`true` for `+1`, `false` for `-1`). -/
abbrev SignVec (k : ℕ) := Fin k → Bool

/-- A vertex `z` in `T` realizes signature `a : SignVec k` relative to an ordered `k`-tuple
`u : Fin k ↪ W` if `z ∉ range u` and for every `i`, `T.Adj z (u i)` when `a i = true` and
`T.Adj (u i) z` when `a i = false`. -/
@[expose] def HasSignature (T : Digraph W) {k : ℕ} (u : Fin k ↪ W) (z : W) (a : SignVec k) : Prop :=
  z ∉ Set.range u ∧ ∀ i : Fin k, cond (a i) (T.Adj z (u i)) (T.Adj (u i) z)

/-- Definitional unfolding of `HasSignature`. -/
lemma hasSignature_def (T : Digraph W) {k : ℕ} (u : Fin k ↪ W) (z : W) (a : SignVec k) :
    HasSignature T u z a =
      (z ∉ Set.range u ∧ ∀ i : Fin k, cond (a i) (T.Adj z (u i)) (T.Adj (u i) z)) := rfl

/-- An oriented graph `T` is `(k, t)`-comprehensive if `W` contains at least `k` vertices and for
every ordered `k`-tuple `u : Fin k ↪ W` and every sign vector `a : SignVec k`, there are at least
`t` vertices `z` with `HasSignature T u z a`. -/
@[expose] def IsComprehensive (T : Digraph W) (k t : ℕ) : Prop :=
  Nonempty (Fin k ↪ W) ∧
    ∀ (u : Fin k ↪ W) (a : SignVec k), t ≤ ({z : W | HasSignature T u z a} : Set W).ncard

/-- Definitional unfolding of `IsComprehensive`. -/
lemma isComprehensive_def (T : Digraph W) (k t : ℕ) :
    IsComprehensive T k t =
      (Nonempty (Fin k ↪ W) ∧
        ∀ (u : Fin k ↪ W) (a : SignVec k), t ≤ ({z : W | HasSignature T u z a} : Set W).ncard) :=
  rfl

/-- Real-valued threshold convenience: `T` is `(k, r)`-comprehensive iff `T` is
`(k, ⌈r⌉₊)`-comprehensive. -/
@[expose] def IsRealComprehensive (T : Digraph W) (k : ℕ) (r : ℝ) : Prop :=
  IsComprehensive T k ⌈r⌉₊

/-- Definitional unfolding of `IsRealComprehensive`. -/
lemma isRealComprehensive_def (T : Digraph W) (k : ℕ) (r : ℝ) :
    IsRealComprehensive T k r = IsComprehensive T k ⌈r⌉₊ := rfl

/-- Monotonicity of `IsComprehensive` in the multiplicity threshold `t`. -/
theorem IsComprehensive.mono {T : Digraph W} {k t₁ t₂ : ℕ} (h : IsComprehensive T k t₂)
    (ht : t₁ ≤ t₂) : IsComprehensive T k t₁ :=
  ⟨h.1, fun u a ↦ ht.trans (h.2 u a)⟩

/-- From `IsRealComprehensive T k r` with `0 < r`, deduce `IsComprehensive T k 1`. -/
theorem IsRealComprehensive.isComprehensive_one {T : Digraph W} {k : ℕ} {r : ℝ}
    (h : IsRealComprehensive T k r) (hr : 0 < r) : IsComprehensive T k 1 :=
  h.mono (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hr).ne')

/-- From `IsRealComprehensive T k r` with `(m : ℝ) ≤ r`, deduce `IsComprehensive T k m`. -/
theorem IsRealComprehensive.isComprehensive_of_nat_le {T : Digraph W} {k m : ℕ} {r : ℝ}
    (h : IsRealComprehensive T k r) (hm : (m : ℝ) ≤ r) : IsComprehensive T k m := by
  have h1 : ⌈(m : ℝ)⌉₊ ≤ ⌈r⌉₊ := Nat.ceil_mono hm
  rw [Nat.ceil_natCast] at h1
  exact h.mono h1

/-- `IsComprehensive T k t` with `1 ≤ t` guarantees `∃ z, HasSignature T u z a`. -/
theorem IsComprehensive.exists_hasSignature {T : Digraph W} {k t : ℕ}
    (h : IsComprehensive T k t) (ht : 1 ≤ t) (u : Fin k ↪ W) (a : SignVec k) :
    ∃ z : W, HasSignature T u z a := by
  have hpos : 0 < ({z : W | HasSignature T u z a} : Set W).ncard := lt_of_lt_of_le ht (h.2 u a)
  exact Set.nonempty_of_ncard_ne_zero hpos.ne'

/-- On finite `W`, if `IsComprehensive T k t` holds with `#F < t`, then for any forbidden set
`F : Finset W`, there exists `z ∉ F` realizing `HasSignature T u z a`. -/
theorem IsComprehensive.exists_hasSignature_notMem [Finite W] {T : Digraph W} {k t : ℕ}
    (h : IsComprehensive T k t) (u : Fin k ↪ W) (a : SignVec k) (F : Finset W)
    (hF : #F < t) : ∃ z : W, HasSignature T u z a ∧ z ∉ F := by
  classical
  cases nonempty_fintype W
  let S : Finset W := Finset.univ.filter fun z ↦ HasSignature T u z a
  have hS_eq : (S : Set W) = {z : W | HasSignature T u z a} := by ext z; simp [S]
  have htS : t ≤ #S := by
    have hnc := h.2 u a
    rwa [← hS_eq, Set.ncard_coe_finset] at hnc
  have hsub : (S \ F).Nonempty := Finset.card_pos.mp (by
    have h1 : #S ≤ #(S \ F) + #F := Finset.card_le_card_sdiff_add_card
    omega)
  obtain ⟨z, hz⟩ := hsub
  rcases Finset.mem_sdiff.mp hz with ⟨hzS, hzF⟩
  exact ⟨z, (Finset.mem_filter.mp hzS).2, hzF⟩

/-- **Lemma (`Lemma: comp->`, `paper.tex:367-374`)**: if `k ≥ 2` and an oriented graph `T` is
`(k, t)`-comprehensive, then `T` is `(k - 1, 2 * t)`-comprehensive. -/
theorem comp_step [Finite W] {T : Digraph W} (hTor : T.IsOriented) {k t : ℕ} (hk : 2 ≤ k)
    (hT : IsComprehensive T k t) : IsComprehensive T (k - 1) (2 * t) := by
  classical
  cases nonempty_fintype W
  obtain ⟨u₀⟩ := hT.1
  have hcardW : k ≤ Fintype.card W := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective u₀ u₀.injective
  refine ⟨⟨(Fin.castLEEmb (Nat.sub_le k 1)).trans u₀⟩, fun u a ↦ ?_⟩
  have hlt : k - 1 < Fintype.card W := lt_of_lt_of_le (Nat.sub_lt (by omega) zero_lt_one) hcardW
  have hex_w : ∃ w : W, w ∉ Set.range u := by
    by_contra hall
    push Not at hall
    have huniv : (Finset.univ : Finset W) ⊆ Finset.univ.image u := fun w _ ↦ by
      obtain ⟨i, rfl⟩ := hall w
      exact Finset.mem_image_of_mem u (Finset.mem_univ i)
    have hle : Fintype.card W ≤ k - 1 := by
      simpa using (Finset.card_le_card huniv).trans Finset.card_image_le
    omega
  obtain ⟨w, hw⟩ := hex_w
  have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
  let e : Fin (k - 1 + 1) ≃ Fin k := finCongr hk_eq
  let fExt : Fin (k - 1 + 1) → W := Fin.snoc (u : Fin (k - 1) → W) w
  let uExt : Fin k ↪ W :=
    ⟨fun i ↦ fExt (e.symm i), fun i j hij ↦ by
      apply e.symm.injective
      set i' := e.symm i
      set j' := e.symm j
      change fExt i' = fExt j' at hij
      revert hij
      refine Fin.lastCases ?_ ?_ i' <;> refine Fin.lastCases ?_ ?_ j'
      · intro _; rfl
      · intro j'' hij
        simp only [fExt, Fin.snoc_last, Fin.snoc_castSucc] at hij
        exact False.elim (hw ⟨j'', hij.symm⟩)
      · intro i'' hij
        simp only [fExt, Fin.snoc_last, Fin.snoc_castSucc] at hij
        exact False.elim (hw ⟨i'', hij⟩)
      · intro i'' j'' hij
        simp only [fExt, Fin.snoc_castSucc] at hij
        exact congrArg Fin.castSucc (u.injective hij)⟩
  let fPlus : Fin (k - 1 + 1) → Bool := Fin.snoc a true
  let fMinus : Fin (k - 1 + 1) → Bool := Fin.snoc a false
  let aPlus : SignVec k := fun i ↦ fPlus (e.symm i)
  let aMinus : SignVec k := fun i ↦ fMinus (e.symm i)
  have huExt_cast : ∀ i : Fin (k - 1), uExt (e i.castSucc) = u i := fun i ↦ by
    change fExt (e.symm (e i.castSucc)) = u i
    simp [fExt]
  have haPlus_cast : ∀ i : Fin (k - 1), aPlus (e i.castSucc) = a i := fun i ↦ by
    change fPlus (e.symm (e i.castSucc)) = a i
    simp [fPlus]
  have haMinus_cast : ∀ i : Fin (k - 1), aMinus (e i.castSucc) = a i := fun i ↦ by
    change fMinus (e.symm (e i.castSucc)) = a i
    simp [fMinus]
  have huExt_last : uExt (e (Fin.last (k - 1))) = w := by
    change fExt (e.symm (e (Fin.last (k - 1)))) = w
    simp [fExt]
  have haPlus_last : aPlus (e (Fin.last (k - 1))) = true := by
    change fPlus (e.symm (e (Fin.last (k - 1)))) = true
    simp [fPlus]
  have haMinus_last : aMinus (e (Fin.last (k - 1))) = false := by
    change fMinus (e.symm (e (Fin.last (k - 1)))) = false
    simp [fMinus]
  let SPlus : Finset W := Finset.univ.filter fun z ↦ HasSignature T uExt z aPlus
  let SMinus : Finset W := Finset.univ.filter fun z ↦ HasSignature T uExt z aMinus
  let S : Finset W := Finset.univ.filter fun z ↦ HasSignature T u z a
  have hSPlus_sub : SPlus ⊆ S := by
    intro z hz
    rcases (Finset.mem_filter.mp hz).2 with ⟨hz_out, hz_sig⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, ?_, fun i ↦ ?_⟩
    · rintro ⟨i, rfl⟩
      exact hz_out ⟨e i.castSucc, huExt_cast i⟩
    · have h := hz_sig (e i.castSucc)
      rwa [huExt_cast i, haPlus_cast i] at h
  have hSMinus_sub : SMinus ⊆ S := by
    intro z hz
    rcases (Finset.mem_filter.mp hz).2 with ⟨hz_out, hz_sig⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, ?_, fun i ↦ ?_⟩
    · rintro ⟨i, rfl⟩
      exact hz_out ⟨e i.castSucc, huExt_cast i⟩
    · have h := hz_sig (e i.castSucc)
      rw [huExt_cast i] at h
      have hm_eq : aMinus (e i.castSucc) = a i := haMinus_cast i
      rwa [hm_eq] at h
  have hdisj : Disjoint SPlus SMinus := by
    rw [Finset.disjoint_left]
    intro z hzP hzM
    have hP := (Finset.mem_filter.mp hzP).2.2 (e (Fin.last (k - 1)))
    have hM := (Finset.mem_filter.mp hzM).2.2 (e (Fin.last (k - 1)))
    rw [huExt_last, haPlus_last, Bool.cond_true] at hP
    rw [huExt_last, haMinus_last, Bool.cond_false] at hM
    exact hTor.not_adj_symm hP hM
  have hunion : SPlus ∪ SMinus ⊆ S := Finset.union_subset hSPlus_sub hSMinus_sub
  have hcardP : t ≤ #SPlus := by
    have hnc := hT.2 uExt aPlus
    have heq : (SPlus : Set W) = {z : W | HasSignature T uExt z aPlus} := by ext z; simp [SPlus]
    rwa [← heq, Set.ncard_coe_finset] at hnc
  have hcardM : t ≤ #SMinus := by
    have hnc := hT.2 uExt aMinus
    have heq : (SMinus : Set W) = {z : W | HasSignature T uExt z aMinus} := by ext z; simp [SMinus]
    rwa [← heq, Set.ncard_coe_finset] at hnc
  have hcardS : 2 * t ≤ #S := by
    calc 2 * t = t + t := two_mul t
      _ ≤ #SPlus + #SMinus := Nat.add_le_add hcardP hcardM
      _ = #(SPlus ∪ SMinus) := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ #S := Finset.card_le_card hunion
  have heqS : (S : Set W) = {z : W | HasSignature T u z a} := by ext z; simp [S]
  rwa [← heqS, Set.ncard_coe_finset]

/-- Iterated version of `comp_step`: if `1 ≤ m ≤ k` and `T` is `(k, t)`-comprehensive, then `T`
is `(m, t * 2 ^ (k - m))`-comprehensive. -/
theorem comp_step_iterate [Finite W] {T : Digraph W} (hTor : T.IsOriented) {k m t : ℕ}
    (hm : 1 ≤ m) (hmk : m ≤ k) (hT : IsComprehensive T k t) :
    IsComprehensive T m (t * 2 ^ (k - m)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmk
  induction j generalizing t with
  | zero =>
    have hdiff : m + 0 - m = 0 := by omega
    rw [hdiff, pow_zero, mul_one]
    exact hT
  | succ j ih =>
    have hstep := comp_step hTor (k := m + (j + 1)) (by omega) hT
    have hsub : m + (j + 1) - 1 = m + j := by omega
    rw [hsub] at hstep
    have hrec := ih (by omega) hstep
    have hdiff1 : m + (j + 1) - m = j + 1 := by omega
    have hdiff2 : m + j - m = j := by omega
    rw [hdiff2] at hrec
    rw [hdiff1]
    simpa [pow_succ, mul_left_comm, mul_comm, mul_assoc] using hrec

/-- **Section 4 vertex lower bound (`paper.tex:869`)**: every `(k, t)`-comprehensive oriented graph
on `W` has at least `k + t * 2 ^ k` vertices. -/
theorem IsComprehensive.card_ge [Fintype W] {T : Digraph W} (hTor : T.IsOriented) {k t : ℕ}
    (hT : IsComprehensive T k t) : k + t * 2 ^ k ≤ Fintype.card W := by
  classical
  obtain ⟨u⟩ := hT.1
  let U : Finset W := Finset.univ.image u
  have hcardU : #U = k := by
    rw [Finset.card_image_of_injective _ u.injective, Finset.card_fin]
  let fiber : SignVec k → Finset W := fun a ↦ Finset.univ.filter fun z ↦ HasSignature T u z a
  have hdisj : (↑(Finset.univ : Finset (SignVec k)) : Set (SignVec k)).PairwiseDisjoint fiber := by
    intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro z hza hzb
    apply hab; funext i
    have ha := (Finset.mem_filter.mp hza).2.2 i
    have hb := (Finset.mem_filter.mp hzb).2.2 i
    cases hai : a i <;> cases hbi : b i <;>
      simp only [hai, hbi, Bool.cond_true, Bool.cond_false] at ha hb
    · rfl
    · exact False.elim (hTor.not_adj_symm hb ha)
    · exact False.elim (hTor.not_adj_symm ha hb)
    · rfl
  have hsub_compl : Finset.univ.biUnion fiber ⊆ Finset.univ \ U := by
    intro z hz
    rcases Finset.mem_biUnion.mp hz with ⟨a, _, hza⟩
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, ?_⟩
    rw [Finset.mem_image]
    rintro ⟨i, -, rfl⟩
    exact (Finset.mem_filter.mp hza).2.1 ⟨i, rfl⟩
  have hsum : t * 2 ^ k ≤ #(Finset.univ.biUnion fiber) := by
    rw [Finset.card_biUnion hdisj]
    calc t * 2 ^ k = ∑ _a : SignVec k, t := by simp [Fintype.card_bool, mul_comm]
      _ ≤ ∑ a : SignVec k, #(fiber a) := Finset.sum_le_sum fun a _ ↦ by
          have hnc := hT.2 u a
          have heq : (fiber a : Set W) = {z : W | HasSignature T u z a} := by ext z; simp [fiber]
          rwa [← heq, Set.ncard_coe_finset] at hnc
  have hcompl : #(Finset.univ \ U) + #U = Fintype.card W := by
    simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
  have hle : #(Finset.univ.biUnion fiber) ≤ #(Finset.univ \ U) := Finset.card_le_card hsub_compl
  omega

/-- Equivalence between the ordered `Fin k ↪ W` formulation `IsComprehensive` and `PaperLib`'s
subset-based `Digraph.IsComprehensive` on finite loopless digraphs. -/
theorem isComprehensive_iff_digraphIsComprehensive [Finite W] {T : Digraph W}
    (hT : T.IsLoopless) {k t : ℕ} :
    IsComprehensive T k t ↔ k ≤ Nat.card W ∧ T.IsComprehensive k t := by
  classical
  cases nonempty_fintype W
  rw [Nat.card_eq_fintype_card, Digraph.isComprehensive_iff_ncard]
  constructor
  · rintro ⟨⟨u₀⟩, hcomp⟩
    refine ⟨?_, fun U hU b ↦ ?_⟩
    · simpa [Fintype.card_fin] using Fintype.card_le_of_injective u₀ u₀.injective
    · let e : Fin k ≃ U := (Finset.equivFinOfCardEq hU).symm
      let u : Fin k ↪ W := e.toEmbedding.trans (Function.Embedding.subtype _)
      let a : SignVec k := fun i ↦ b (u i)
      have hset : {z : W | HasSignature T u z a} = {z : W | T.MatchesPattern U z b} := by
        ext z
        simp only [Set.mem_ofPred_eq, hasSignature_def, Digraph.matchesPattern_def]
        constructor
        · rintro ⟨_, hsig⟩ w hw
          obtain ⟨i, hi⟩ := e.surjective ⟨w, hw⟩
          have hui : u i = w := by simp [u, hi]
          have h := hsig i
          rw [hui] at h
          cases hbw : b w <;> simpa [a, hui, hbw] using h
        · intro hm
          refine ⟨?_, fun i ↦ ?_⟩
          · rintro ⟨i, rfl⟩
            exact Digraph.MatchesPattern.notMem_of_isLoopless hT hm (e i).2
          · have h := hm (u i) (e i).2
            cases hbu : b (u i) <;> simpa [a, hbu] using h
      rw [← hset]
      exact hcomp u a
  · rintro ⟨hk, hcomp⟩
    refine ⟨⟨(Fin.castLEEmb hk).trans (Fintype.equivFin W).symm.toEmbedding⟩, fun u a ↦ ?_⟩
    let U : Finset W := Finset.univ.image u
    have hU : #U = k := by
      rw [Finset.card_image_of_injective _ u.injective, Finset.card_fin]
    let b : W → Bool := fun w ↦ if h : ∃ i, u i = w then a h.choose else false
    have hbu : ∀ i : Fin k, b (u i) = a i := fun i ↦ by
      have hex : ∃ j, u j = u i := ⟨i, rfl⟩
      simp only [b, hex, ↓reduceDIte]
      exact congrArg a (u.injective hex.choose_spec)
    have hset : {z : W | T.MatchesPattern U z b} = {z : W | HasSignature T u z a} := by
      ext z
      simp only [Set.mem_ofPred_eq, hasSignature_def, Digraph.matchesPattern_def]
      constructor
      · intro hm
        refine ⟨?_, fun i ↦ ?_⟩
        · rintro ⟨i, rfl⟩
          exact Digraph.MatchesPattern.notMem_of_isLoopless hT hm
            (Finset.mem_image_of_mem u (Finset.mem_univ i))
        · have h := hm (u i) (Finset.mem_image_of_mem u (Finset.mem_univ i))
          rw [hbu i] at h
          cases hai : a i <;> simpa [hai] using h
      · rintro ⟨_, hsig⟩ w hw
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hw
        have h := hsig i
        rw [hbu i]
        cases hai : a i <;> simpa [hai] using h
    rw [← hset]
    exact hcomp U hU b

end Comprehensive

/-! ### 3. Maximum Average Degree of `d`-Degenerate Graphs (`Lemma: MAD`) -/

section MadDegeneracy

variable {V : Type*}

/-- **Lemma (`Lemma: MAD`, `paper.tex:346-363`)**: every nonempty finite `d`-degenerate graph `G`
with `1 ≤ d` satisfies `mad(G) < 2 * d`. -/
theorem mad_lt_two_mul_of_isDegenerate [Fintype V] [Nonempty V] {G : SimpleGraph V} {d : ℕ}
    (hd : 1 ≤ d) (hdeg : G.IsSubgraphDegenerate d) :
    G.maxAverageDegree < 2 * (d : ℝ) :=
  hdeg.maxAverageDegree_lt hd

end MadDegeneracy

/-! ### 4. `1`-Subdivisions of Cliques (`paper.tex:138-145`) -/

section OneSubdivision

/-- Vertex type of the `1`-subdivision of `K_t`: `t` original clique vertices (`Sum.inl i`)
together with `t.choose 2` edge-subdivision vertices (`Sum.inr e`). -/
abbrev SubdivVert (t : ℕ) := Fin t ⊕ {p : Fin t × Fin t // p.1 < p.2}

/-- The `1`-subdivision of the complete graph `K_t`. -/
@[expose] def oneSubdivisionCliqueGraph (t : ℕ) : SimpleGraph (SubdivVert t) where
  Adj u v :=
    match u, v with
    | Sum.inl i, Sum.inr e => i = e.1.1 ∨ i = e.1.2
    | Sum.inr e, Sum.inl i => i = e.1.1 ∨ i = e.1.2
    | _, _ => False
  symm := ⟨fun u v ↦ by cases u <;> cases v <;> simp⟩
  loopless := ⟨fun u ↦ by cases u <;> simp⟩

/-- Canonical orientation of `oneSubdivisionCliqueGraph t` orienting every subdivided edge
`i < j` as the `2`-dipath `i → e_{ij} → j`. -/
@[expose] def oneSubdivisionCliqueDigraph (t : ℕ) : Digraph (SubdivVert t) where
  Adj u v :=
    match u, v with
    | Sum.inl i, Sum.inr e => i = e.1.1
    | Sum.inr e, Sum.inl j => j = e.1.2
    | _, _ => False

/-- `oneSubdivisionCliqueDigraph t` is an orientation of `oneSubdivisionCliqueGraph t`. -/
theorem isOrientationOf_oneSubdivisionCliqueDigraph (t : ℕ) :
    (oneSubdivisionCliqueDigraph t).IsOrientationOf (oneSubdivisionCliqueGraph t) := by
  rw [Digraph.isOrientationOf_iff]
  refine ⟨fun u v huv hvu ↦ ?_, ?_⟩
  · cases u with
    | inl i =>
      cases v with
      | inl j => simp [oneSubdivisionCliqueDigraph] at huv
      | inr e =>
        simp only [oneSubdivisionCliqueDigraph] at huv hvu
        have hlt := e.2
        omega
    | inr e =>
      cases v with
      | inl j =>
        simp only [oneSubdivisionCliqueDigraph] at huv hvu
        have hlt := e.2
        omega
      | inr e' => simp [oneSubdivisionCliqueDigraph] at huv
  · ext u v
    cases u <;> cases v <;>
      simp [Digraph.toSimpleGraphInclusive, oneSubdivisionCliqueDigraph, oneSubdivisionCliqueGraph,
        or_comm]

/-- The `1`-subdivision of `K_t` is `2`-degenerate (`IsSubgraphDegenerate 2`). -/
theorem isSubgraphDegenerate_two_oneSubdivisionCliqueGraph (t : ℕ) :
    (oneSubdivisionCliqueGraph t).IsSubgraphDegenerate 2 := by
  classical
  rw [SimpleGraph.isSubgraphDegenerate_iff_forall_induce]
  intro S hS
  by_cases hex : ∃ e : {p : Fin t × Fin t // p.1 < p.2}, Sum.inr e ∈ S
  · obtain ⟨e, heS⟩ := hex
    refine ⟨⟨Sum.inr e, heS⟩, ?_⟩
    have hsub : ((oneSubdivisionCliqueGraph t).induce (S : Set (SubdivVert t))).neighborFinset
        ⟨Sum.inr e, heS⟩ ⊆
        Finset.univ.filter fun w : (S : Set (SubdivVert t)) ↦
          w.1 = Sum.inl e.1.1 ∨ w.1 = Sum.inl e.1.2 := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj] at hw
      simp only [oneSubdivisionCliqueGraph] at hw
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ w, ?_⟩
      cases hval : w.1 with
      | inl i =>
        rw [hval] at hw
        rcases hw with rfl | rfl <;> simp
      | inr e' =>
        rw [hval] at hw
        exact False.elim hw
    have hcard_le : #(Finset.univ.filter fun w : (S : Set (SubdivVert t)) ↦
        w.1 = Sum.inl e.1.1 ∨ w.1 = Sum.inl e.1.2) ≤ 2 := by
      have hsplit : (Finset.univ.filter fun w : (S : Set (SubdivVert t)) ↦
          w.1 = Sum.inl e.1.1 ∨ w.1 = Sum.inl e.1.2) =
          (Finset.univ.filter fun w : (S : Set (SubdivVert t)) ↦ w.1 = Sum.inl e.1.1) ∪
          (Finset.univ.filter fun w : (S : Set (SubdivVert t)) ↦ w.1 = Sum.inl e.1.2) := by
        ext w; simp
      rw [hsplit]
      refine (Finset.card_union_le _ _).trans ?_
      have h1 : #(Finset.univ.filter fun w : (S : Set (SubdivVert t)) ↦
          w.1 = Sum.inl e.1.1) ≤ 1 :=
        Finset.card_le_one.mpr fun a ha b hb ↦ Subtype.ext
          ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
      have h2 : #(Finset.univ.filter fun w : (S : Set (SubdivVert t)) ↦
          w.1 = Sum.inl e.1.2) ≤ 1 :=
        Finset.card_le_one.mpr fun a ha b hb ↦ Subtype.ext
          ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
      omega
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact (Finset.card_le_card hsub).trans hcard_le
  · push Not at hex
    obtain ⟨v₀, hv₀S⟩ := hS
    refine ⟨⟨v₀, hv₀S⟩, ?_⟩
    have hzero : ((oneSubdivisionCliqueGraph t).induce (S : Set (SubdivVert t))).degree
        ⟨v₀, hv₀S⟩ = 0 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj] at hw
      cases hv₀ : v₀ with
      | inr e => exact hex e (hv₀ ▸ hv₀S)
      | inl i =>
        cases hwv : w.1 with
        | inr e => exact hex e (hwv ▸ w.2)
        | inl j => simp [oneSubdivisionCliqueGraph, hv₀, hwv] at hw
    omega

/-- The `1`-subdivision of `K_t` has `maxAverageDegree < 4`. -/
theorem maxAverageDegree_oneSubdivisionCliqueGraph_lt_four (t : ℕ) :
    (oneSubdivisionCliqueGraph t).maxAverageDegree < 4 := by
  cases t with
  | zero =>
    have hempty : IsEmpty (SubdivVert 0) := by
      refine ⟨fun v ↦ ?_⟩
      rcases v with i | ⟨⟨i, _⟩, _⟩ <;> exact Fin.elim0 i
    rw [SimpleGraph.maxAverageDegree_eq_zero_of_isEmpty]
    norm_num
  | succ m =>
    have : Nonempty (SubdivVert (m + 1)) := ⟨Sum.inl 0⟩
    have hlt := mad_lt_two_mul_of_isDegenerate (by omega : 1 ≤ 2)
      (isSubgraphDegenerate_two_oneSubdivisionCliqueGraph (m + 1))
    norm_num at hlt
    linarith

/-- The `1`-subdivision of `K_t` requires at least `t` colors in any oriented coloring. -/
theorem le_simpleOrientedChromaticNumber_oneSubdivisionCliqueGraph (t : ℕ) :
    t ≤ simpleOrientedChromaticNumber (oneSubdivisionCliqueGraph t) := by
  have hle :=
    orientedChromaticNumber_le_simple (isOrientationOf_oneSubdivisionCliqueDigraph t)
  refine le_trans ?_ hle
  by_contra hlt
  push Not at hlt
  set k := (oneSubdivisionCliqueDigraph t).orientedChromaticNumber
  have hOr := (isOrientationOf_oneSubdivisionCliqueDigraph t).isOriented
  have hk_col : (oneSubdivisionCliqueDigraph t).OrientedColorable k :=
    hOr.orientedChromaticNumber_le_iff_orientedColorable.mp le_rfl
  obtain ⟨T, hT, ⟨φ⟩⟩ := Digraph.orientedColorable_iff_exists_isOriented_hom.mp hk_col
  have hinj : Function.Injective (fun i : Fin t ↦ φ (Sum.inl i)) := by
    intro i j hij
    dsimp only at hij
    rcases lt_trichotomy i j with hlt_ij | rfl | hgt_ij
    · let e : {p : Fin t × Fin t // p.1 < p.2} := ⟨(i, j), hlt_ij⟩
      have h1 : T.Adj (φ (Sum.inl i)) (φ (Sum.inr e)) := φ.map_rel rfl
      have h2 : T.Adj (φ (Sum.inr e)) (φ (Sum.inl j)) := φ.map_rel rfl
      rw [hij] at h1
      exact False.elim (hT.not_adj_symm h1 h2)
    · rfl
    · let e : {p : Fin t × Fin t // p.1 < p.2} := ⟨(j, i), hgt_ij⟩
      have h1 : T.Adj (φ (Sum.inl j)) (φ (Sum.inr e)) := φ.map_rel rfl
      have h2 : T.Adj (φ (Sum.inr e)) (φ (Sum.inl i)) := φ.map_rel rfl
      rw [hij] at h2
      exact False.elim (hT.not_adj_symm h1 h2)
  have hcard : t ≤ k := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective _ hinj
  omega

end OneSubdivision

end Papers.arxiv_2607_22915
