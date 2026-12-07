module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Adamczewski, William F. Klostermeyer,
   "A Counterexample to an Eternal Domination Conjecture", arXiv:2609.11500v1,
   https://arxiv.org/abs/2609.11500v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.EternalDomination
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
public import PaperLib.Combinatorics.StructuralDecomposition.WeakPerfect

/-!
# Preliminaries on Eternal Domination, the Grötzsch Graph, and the Gamma–Theta Conjecture

Formalizes the background definitions, bounds, concrete small-graph witnesses, and conjecture
statement from Sections 1–3 of Tom Adamczewski and William F. Klostermeyer, *"A Counterexample to
an Eternal Domination Conjecture"* (`arXiv:2609.11500v1`), on canonical `SimpleGraph` carriers in
Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Clique covering duality and perfect graphs (Section 1)**:
   `Papers.arxiv_2609_11500.cliqueCoverNumber_eq_chromaticNumber_compl` ($\theta(G) =
   \chi(\overline{G})$), `Papers.arxiv_2609_11500.perfect_indepNum_eq_cliqueCoverNumber`, and
   `Papers.arxiv_2609_11500.perfect_indepNum_eq_toNat_cliqueCoverNumber` ($\alpha(G) =
   \theta(G)$ for finite Berge-perfect graphs, proved unconditionally from Lovász's Weak Perfect
   Graph Theorem under standard Lean axioms).
2. **Eternal domination bounds, $C_5$, and the Grötzsch graph (Section 2)**:
   `Papers.arxiv_2609_11500.factED_bound` ($\gamma(G) \le \alpha(G) \le \gamma^\infty(G) \le
   \theta(G)$), `Papers.arxiv_2609_11500.cycleGraph_five_eternalDomination` ($\gamma(C_5) =
   \alpha(C_5) = 2$ and $\gamma^\infty(C_5) = 3$), and the invariants of the $11$-vertex Grötzsch
   graph `SimpleGraph.grotzschGraph` and its complement `grotzschGraphᶜ` ($\alpha(\overline{G})
   = 2 < \gamma^\infty(\overline{G}) = 3 < \theta(\overline{G}) = 4$).
3. **The Gamma–Theta Conjecture (Section 3)**:
   `Papers.arxiv_2609_11500.GammaThetaConjecture` (universe-polymorphic statement that
   $\gamma(G) = \gamma^\infty(G)$ implies $\gamma(G) = \theta(G)$ for all finite simple graphs),
   together with `Papers.arxiv_2609_11500.gammaThetaConjecture_def`,
   `Papers.arxiv_2609_11500.gammaThetaConjecture_iff`,
   `Papers.arxiv_2609_11500.not_gammaThetaConjecture_of_counterexample` (lifting a finite
   counterexample in `Type` to refute `Papers.arxiv_2609_11500.GammaThetaConjecture.{u}` via
   `ULift`), and `Papers.arxiv_2609_11500.gammaThetaConjecture_of_isPerfect` (verifying the
   conjecture on finite Berge-perfect graphs).

## Main declarations

- `Papers.arxiv_2609_11500.cliqueCoverNumber_eq_chromaticNumber_compl`,
  `Papers.arxiv_2609_11500.perfect_indepNum_eq_cliqueCoverNumber`,
  `Papers.arxiv_2609_11500.perfect_indepNum_eq_toNat_cliqueCoverNumber`.
- `Papers.arxiv_2609_11500.factED_bound`,
  `Papers.arxiv_2609_11500.cycleGraph_five_eternalDomination`.
- `Papers.arxiv_2609_11500.grotzschGraph_triangleFree`,
  `Papers.arxiv_2609_11500.grotzschGraph_cliqueNum`,
  `Papers.arxiv_2609_11500.grotzschGraph_chromaticNumber`,
  `Papers.arxiv_2609_11500.grotzschCompl_indepNum`,
  `Papers.arxiv_2609_11500.grotzschCompl_cliqueCoverNumber`,
  `Papers.arxiv_2609_11500.grotzschCompl_eternalDominationNumber`,
  `Papers.arxiv_2609_11500.grotzschCompl_separation`.
- `Papers.arxiv_2609_11500.GammaThetaConjecture`,
  `Papers.arxiv_2609_11500.gammaThetaConjecture_def`,
  `Papers.arxiv_2609_11500.gammaThetaConjecture_iff`,
  `Papers.arxiv_2609_11500.not_gammaThetaConjecture_of_counterexample`,
  `Papers.arxiv_2609_11500.gammaThetaConjecture_of_isPerfect`.

## Source correspondence

Corresponds to `counterexample.tex` (`arXiv:2609.11500v1`, lines
80–167):
- Section 1 (`Definitions`, lines 80–94):
  `Papers.arxiv_2609_11500.cliqueCoverNumber_eq_chromaticNumber_compl`,
  `Papers.arxiv_2609_11500.perfect_indepNum_eq_cliqueCoverNumber`,
  `Papers.arxiv_2609_11500.perfect_indepNum_eq_toNat_cliqueCoverNumber`.
- Section 2 (`Eternal Domination`, lines 95–154):
  `Papers.arxiv_2609_11500.factED_bound`,
  `Papers.arxiv_2609_11500.cycleGraph_five_eternalDomination`,
  `Papers.arxiv_2609_11500.grotzschGraph_triangleFree`,
  `Papers.arxiv_2609_11500.grotzschGraph_cliqueNum`,
  `Papers.arxiv_2609_11500.grotzschGraph_chromaticNumber`,
  `Papers.arxiv_2609_11500.grotzschCompl_indepNum`,
  `Papers.arxiv_2609_11500.grotzschCompl_cliqueCoverNumber`,
  `Papers.arxiv_2609_11500.grotzschCompl_eternalDominationNumber`,
  `Papers.arxiv_2609_11500.grotzschCompl_separation`.
- Section 3 (`The Gamma-Theta Conjecture`, lines 156–167):
  `Papers.arxiv_2609_11500.GammaThetaConjecture`,
  `Papers.arxiv_2609_11500.gammaThetaConjecture_def`,
  `Papers.arxiv_2609_11500.gammaThetaConjecture_iff`,
  `Papers.arxiv_2609_11500.not_gammaThetaConjecture_of_counterexample`,
  `Papers.arxiv_2609_11500.gammaThetaConjecture_of_isPerfect`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_11500

open SimpleGraph
open PaperLib.SimpleGraph (cliqueCoverNumber cliqueCoverNumber_def)

/-! ### 1. Clique Covering Duality and Perfect Graphs -/

section DefinitionsAndPerfect

/-- The clique covering number $\theta(G)$ of any simple graph `G` equals the chromatic number
$\chi(\overline{G})$ of its complement `Gᶜ`. -/
theorem cliqueCoverNumber_eq_chromaticNumber_compl {V : Type*} (G : SimpleGraph V) :
    cliqueCoverNumber G = Gᶜ.chromaticNumber :=
  cliqueCoverNumber_def G

/-- For every finite Berge-perfect simple graph `G`, its independence number equals its clique
covering number in `ℕ∞` (proved under standard Lean axioms). -/
theorem perfect_indepNum_eq_cliqueCoverNumber {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsPerfect) : (G.indepNum : ℕ∞) = cliqueCoverNumber G :=
  PaperLib.SimpleGraph.IsPerfect.indepNum_eq_cliqueCoverNumber hG

/-- Natural-number form of $\alpha(G) = \theta(G)$ for every finite Berge-perfect simple graph `G`
(proved under standard Lean axioms). -/
theorem perfect_indepNum_eq_toNat_cliqueCoverNumber {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsPerfect) : G.indepNum = (cliqueCoverNumber G).toNat :=
  PaperLib.SimpleGraph.IsPerfect.indepNum_eq_toNat_cliqueCoverNumber hG

end DefinitionsAndPerfect

/-! ### 2. Eternal Domination Bounds, $C_5$, and the Grötzsch Graph -/

section EternalDominationPrelims

/-- For every finite simple graph `G`, the domination, independence, eternal domination, and clique
covering numbers satisfy $\gamma(G) \le \alpha(G) \le \gamma^\infty(G) \le \theta(G)$. -/
theorem factED_bound {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.dominationNumber ≤ G.indepNum ∧
      G.indepNum ≤ G.eternalDominationNumber ∧
      G.eternalDominationNumber ≤ (cliqueCoverNumber G).toNat :=
  G.eternalDominationNumber_bounds

/-- The $5$-cycle satisfies $\gamma(C_5) = \alpha(C_5) = 2$ and $\gamma^\infty(C_5) = 3$. -/
theorem cycleGraph_five_eternalDomination :
    (cycleGraph 5).dominationNumber = 2 ∧
      (cycleGraph 5).indepNum = 2 ∧
      (cycleGraph 5).eternalDominationNumber = 3 :=
  ⟨eternalDomination_cycleGraph_five_separation.1,
    eternalDomination_cycleGraph_five_separation.2.1,
    eternalDomination_cycleGraph_five_separation.2.2.1⟩

/-! #### The 11-Vertex Grötzsch Graph and Its Complement -/

/-- The $11$-vertex Grötzsch graph is triangle-free. -/
theorem grotzschGraph_triangleFree : grotzschGraph.CliqueFree 3 :=
  cliqueFree_three_grotzschGraph

/-- The $11$-vertex Grötzsch graph has clique number $\omega(G) = 2$. -/
theorem grotzschGraph_cliqueNum : grotzschGraph.cliqueNum = 2 := by
  have hup : grotzschGraph.cliqueNum ≤ 2 :=
    (cliqueFree_three_iff_cliqueNum_le_two grotzschGraph).mp cliqueFree_three_grotzschGraph
  have hcl : grotzschGraph.IsClique (({0, 1} : Finset (Fin 11)) : Set (Fin 11)) := by
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | exact absurd rfl hab | exact grotzschGraph_adj.mpr (by decide)
  have hlow : 2 ≤ grotzschGraph.cliqueNum := by
    simpa using hcl.card_le_cliqueNum
  exact le_antisymm hup hlow

/-- The $11$-vertex Grötzsch graph has chromatic number $\chi(G) = 4$. -/
theorem grotzschGraph_chromaticNumber : grotzschGraph.chromaticNumber = 4 := by
  let c : Fin 11 → Fin 4
    | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 2
    | 5 => 0 | 6 => 1 | 7 => 0 | 8 => 1 | 9 => 2
    | 10 => 3
  have hcol4 : grotzschGraph.Colorable 4 := by
    refine ⟨Coloring.mk c fun {u v} huv ↦ ?_⟩
    revert u v huv
    decide
  have hup : grotzschGraph.chromaticNumber ≤ 4 := hcol4.chromaticNumber_le
  have hnot3 : ¬ grotzschGraph.Colorable 3 := not_colorable_three_grotzschGraph
  have hgt3 : (3 : ℕ∞) < grotzschGraph.chromaticNumber :=
    not_le.mp fun hle ↦ hnot3 (chromaticNumber_le_iff_colorable.mp hle)
  have hlow : (4 : ℕ∞) ≤ grotzschGraph.chromaticNumber := Order.add_one_le_of_lt hgt3
  exact le_antisymm hup hlow

/-- The complement of the Grötzsch graph has independence number $\alpha(\overline{G}) = 2$. -/
theorem grotzschCompl_indepNum : grotzschGraphᶜ.indepNum = 2 := by
  rw [indepNum_compl, grotzschGraph_cliqueNum]

/-- The complement of the Grötzsch graph has clique covering number $\theta(\overline{G}) = 4$. -/
theorem grotzschCompl_cliqueCoverNumber : cliqueCoverNumber grotzschGraphᶜ = 4 := by
  rw [cliqueCoverNumber_def, compl_compl, grotzschGraph_chromaticNumber]

private lemma exists_common_neighbor_grotzschGraph_of_not_adj_aux {u v : Fin 11}
    (hu : u.val < 5) (hne : u ≠ v) (hnadj : ¬ grotzschGraph.Adj u v) :
    ∃ w : Fin 11, w ≠ u ∧ w ≠ v ∧ grotzschGraph.Adj u w ∧ grotzschGraph.Adj v w := by
  by_cases hv5 : v.val < 5
  · let w₁ : Fin 11 := ⟨(u.val + 1) % 5, by omega⟩
    let w₂ : Fin 11 := ⟨(u.val + 4) % 5, by omega⟩
    have huv : u.val ≠ v.val := Fin.val_ne_of_ne hne
    have hnot : ¬ ((u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val) := fun h ↦
      hnadj (grotzschGraph_adj.mpr (Or.inl ⟨hu, hv5, h⟩))
    by_cases h1 : (w₁.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = w₁.val
    · refine ⟨w₁, Fin.ne_of_val_ne (by dsimp [w₁]; omega),
        Fin.ne_of_val_ne (by dsimp [w₁]; omega), ?_, ?_⟩
      · exact grotzschGraph_adj.mpr (Or.inl ⟨hu, by dsimp [w₁]; omega, Or.inl rfl⟩)
      · exact grotzschGraph_adj.mpr (Or.inl ⟨hv5, by dsimp [w₁]; omega, h1.symm⟩)
    · refine ⟨w₂, Fin.ne_of_val_ne (by dsimp [w₂]; omega),
        Fin.ne_of_val_ne (by dsimp [w₂]; omega), ?_, ?_⟩
      · exact grotzschGraph_adj.mpr
          (Or.inl ⟨hu, by dsimp [w₂]; omega, Or.inr (by dsimp [w₂]; omega)⟩)
      · exact grotzschGraph_adj.mpr
          (Or.inl ⟨hv5, by dsimp [w₂]; omega, by dsimp [w₁, w₂] at h1 ⊢; omega⟩)
  · by_cases hv10 : v.val < 10
    · let w₁ : Fin 11 := ⟨(u.val + 1) % 5, by omega⟩
      let w₂ : Fin 11 := ⟨(u.val + 4) % 5, by omega⟩
      have hnot : ¬ ((u.val + 1) % 5 = v.val - 5 ∨ (v.val - 5 + 1) % 5 = u.val) := fun h ↦
        hnadj (grotzschGraph_adj.mpr (Or.inr (Or.inl ⟨hu, by omega, hv10, h⟩)))
      by_cases h1 : (w₁.val + 1) % 5 = v.val - 5 ∨ (v.val - 5 + 1) % 5 = w₁.val
      · refine ⟨w₁, Fin.ne_of_val_ne (by dsimp [w₁]; omega),
          Fin.ne_of_val_ne (by dsimp [w₁]; omega), ?_, ?_⟩
        · exact grotzschGraph_adj.mpr (Or.inl ⟨hu, by dsimp [w₁]; omega, Or.inl rfl⟩)
        · exact grotzschGraph_adj.mpr
            (Or.inr (Or.inr (Or.inl ⟨by omega, hv10, by dsimp [w₁]; omega, h1⟩)))
      · refine ⟨w₂, Fin.ne_of_val_ne (by dsimp [w₂]; omega),
          Fin.ne_of_val_ne (by dsimp [w₂]; omega), ?_, ?_⟩
        · exact grotzschGraph_adj.mpr
            (Or.inl ⟨hu, by dsimp [w₂]; omega, Or.inr (by dsimp [w₂]; omega)⟩)
        · exact grotzschGraph_adj.mpr
            (Or.inr (Or.inr (Or.inl ⟨by omega, hv10, by dsimp [w₂]; omega,
              by dsimp [w₁, w₂] at h1 ⊢; omega⟩)))
    · have hv_eq : v.val = 10 := by omega
      let w : Fin 11 := ⟨(u.val + 1) % 5 + 5, by omega⟩
      refine ⟨w, Fin.ne_of_val_ne (by dsimp [w]; omega),
        Fin.ne_of_val_ne (by dsimp [w]; omega), ?_, ?_⟩
      · exact grotzschGraph_adj.mpr
          (Or.inr (Or.inl ⟨hu, by dsimp [w]; omega, by dsimp [w]; omega,
            Or.inl (by dsimp [w]; omega)⟩))
      · exact grotzschGraph_adj.mpr
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨hv_eq, by dsimp [w]; omega, by dsimp [w]; omega⟩))))

private lemma exists_common_neighbor_grotzschGraph_of_not_adj {u v : Fin 11}
    (hne : u ≠ v) (hnadj : ¬ grotzschGraph.Adj u v) :
    ∃ w : Fin 11, w ≠ u ∧ w ≠ v ∧ grotzschGraph.Adj u w ∧ grotzschGraph.Adj v w := by
  by_cases hu5 : u.val < 5
  · exact exists_common_neighbor_grotzschGraph_of_not_adj_aux hu5 hne hnadj
  · by_cases hv5 : v.val < 5
    · obtain ⟨w, hwu, hwv, hvw, huw⟩ :=
        exists_common_neighbor_grotzschGraph_of_not_adj_aux hv5 hne.symm
          (fun h ↦ hnadj h.symm)
      exact ⟨w, hwv, hwu, huw, hvw⟩
    · by_cases hu10 : u.val < 10
      · by_cases hv10 : v.val < 10
        · refine ⟨10, Fin.ne_of_val_ne (by simp; omega), Fin.ne_of_val_ne (by simp; omega), ?_, ?_⟩
          · exact grotzschGraph_adj.mpr
              (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, hu10, rfl⟩))))
          · exact grotzschGraph_adj.mpr
              (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, hv10, rfl⟩))))
        · exfalso
          exact hnadj (grotzschGraph_adj.mpr
            (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, hu10, by omega⟩)))))
      · by_cases hv10 : v.val < 10
        · exfalso
          exact hnadj (grotzschGraph_adj.mpr
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, hv10⟩)))))
        · exfalso
          exact hne (Fin.ext (by omega))

private lemma exists_common_nonneighbor_grotzschGraph_of_adj_aux {u v : Fin 11}
    (hu : u.val < 5) (hadj : grotzschGraph.Adj u v) :
    ∃ r : Fin 11, r ≠ u ∧ r ≠ v ∧ ¬ grotzschGraph.Adj u r ∧ ¬ grotzschGraph.Adj v r := by
  have hcases := grotzschGraph_adj.mp hadj
  by_cases hv5 : v.val < 5
  · refine ⟨10, Fin.ne_of_val_ne (by simp; omega), Fin.ne_of_val_ne (by simp; omega), ?_, ?_⟩
    · intro h; have hadj' := grotzschGraph_adj.mp h; simp at hadj'; omega
    · intro h; have hadj' := grotzschGraph_adj.mp h; simp at hadj'; omega
  · have hv10 : 5 ≤ v.val ∧ v.val < 10 := by omega
    let r : Fin 11 := ⟨u.val + 5, by omega⟩
    have hr_ne_v : r ≠ v := Fin.ne_of_val_ne fun h ↦ by
      dsimp [r] at h
      rcases hcases with h1 | h2 | h3 | h4 | h5
      · omega
      · rcases h2.2.2.2 with hmod | hmod <;> omega
      · omega
      · omega
      · omega
    refine ⟨r, Fin.ne_of_val_ne (by dsimp [r]; omega), hr_ne_v, ?_, ?_⟩
    · intro h; have hadj' := grotzschGraph_adj.mp h; dsimp [r] at hadj'; omega
    · intro h; have hadj' := grotzschGraph_adj.mp h; dsimp [r] at hadj'; omega

private lemma exists_common_nonneighbor_grotzschGraph_of_adj {u v : Fin 11}
    (hadj : grotzschGraph.Adj u v) :
    ∃ r : Fin 11, r ≠ u ∧ r ≠ v ∧ ¬ grotzschGraph.Adj u r ∧ ¬ grotzschGraph.Adj v r := by
  by_cases hu5 : u.val < 5
  · exact exists_common_nonneighbor_grotzschGraph_of_adj_aux hu5 hadj
  · by_cases hv5 : v.val < 5
    · obtain ⟨r, hrv, hru, hvr, hur⟩ :=
        exists_common_nonneighbor_grotzschGraph_of_adj_aux hv5 hadj.symm
      exact ⟨r, hru, hrv, hur, hvr⟩
    · have hcases := grotzschGraph_adj.mp hadj
      by_cases hu10 : u.val = 10
      · have hv10 : 5 ≤ v.val ∧ v.val < 10 := by omega
        let r : Fin 11 := ⟨v.val - 5, by omega⟩
        refine ⟨r, Fin.ne_of_val_ne (by dsimp [r]; omega),
          Fin.ne_of_val_ne (by dsimp [r]; omega), ?_, ?_⟩
        · intro h; have hadj' := grotzschGraph_adj.mp h; dsimp [r] at hadj'; omega
        · intro h; have hadj' := grotzschGraph_adj.mp h; dsimp [r] at hadj'; omega
      · have hu_mid : 5 ≤ u.val ∧ u.val < 10 := by omega
        have hv10 : v.val = 10 := by omega
        let r : Fin 11 := ⟨u.val - 5, by omega⟩
        refine ⟨r, Fin.ne_of_val_ne (by dsimp [r]; omega),
          Fin.ne_of_val_ne (by dsimp [r]; omega), ?_, ?_⟩
        · intro h; have hadj' := grotzschGraph_adj.mp h; dsimp [r] at hadj'; omega
        · intro h; have hadj' := grotzschGraph_adj.mp h; dsimp [r] at hadj'; omega

private lemma grotzschGraph_adj_of_isDominatingSet_pair {T : Finset (Fin 11)}
    (hdom : grotzschGraphᶜ.IsDominatingSet (T : Set (Fin 11))) (hcard : T.card = 2)
    {a b : Fin 11} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b) : grotzschGraph.Adj a b := by
  by_contra hnadj
  obtain ⟨w, hwa, hwb, haw, hbw⟩ := exists_common_neighbor_grotzschGraph_of_not_adj hab hnadj
  have hT_eq : T = {a, b} := by
    have hsub : {a, b} ⊆ T := Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_pair hab])).symm
  have hw_not : w ∉ (T : Set (Fin 11)) := by
    rw [hT_eq]
    simp [hwa, hwb]
  obtain ⟨z, hz, hadj_compl⟩ := hdom w hw_not
  rw [hT_eq] at hz
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl
  · exact hadj_compl.2 haw.symm
  · exact hadj_compl.2 hbw.symm

private lemma not_adj_both_of_cliqueFree_three {V : Type*} {G : SimpleGraph V}
    (hcf : G.CliqueFree 3) {u v x : V} (hadj : G.Adj u v) :
    ¬ (G.Adj u x ∧ G.Adj v x) := by
  classical
  rintro ⟨hux, hvx⟩
  have huv : u ≠ v := G.ne_of_adj hadj
  have hxu : x ≠ u := (G.ne_of_adj hux).symm
  have hxv : x ≠ v := (G.ne_of_adj hvx).symm
  refine hcf {u, v, x} ⟨?_, ?_⟩
  · intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact (hab rfl).elim
    · exact hadj
    · exact hux
    · exact hadj.symm
    · exact (hab rfl).elim
    · exact hvx
    · exact hux.symm
    · exact hvx.symm
    · exact (hab rfl).elim
  · rw [Finset.card_insert_of_notMem (by simp [huv, hxu.symm]), Finset.card_pair hxv.symm]

private lemma eternalDominationNumber_compl_le_three_of_cliqueFree {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hcf : G.CliqueFree 3) {u₀ v₀ w₀ : V}
    (hadj₀ : G.Adj u₀ v₀) (hwu : w₀ ≠ u₀) (hwv : w₀ ≠ v₀) :
    Gᶜ.eternalDominationNumber ≤ 3 := by
  classical
  let ℱ : Set (Finset V) := {D | D.card = 3 ∧ ∃ u ∈ D, ∃ v ∈ D, G.Adj u v}
  have huv₀ : u₀ ≠ v₀ := G.ne_of_adj hadj₀
  have hD₀_card : ({u₀, v₀, w₀} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [huv₀, hwu.symm]), Finset.card_pair hwv.symm]
  have hD₀_mem : ({u₀, v₀, w₀} : Finset V) ∈ ℱ :=
    ⟨hD₀_card, u₀, by simp, v₀, by simp, hadj₀⟩
  have hℱ : Gᶜ.IsEternalDominatingFamily 3 ℱ := by
    refine ⟨⟨{u₀, v₀, w₀}, hD₀_mem⟩, ?_, ?_⟩
    · rintro D ⟨hcard, u, hu, v, hv, hadj⟩
      rw [Gᶜ.mem_dominatingSetsOfCard]
      refine ⟨fun x hx ↦ ?_, hcard⟩
      have hxu : x ≠ u := fun h ↦ hx (h ▸ hu)
      have hxv : x ≠ v := fun h ↦ hx (h ▸ hv)
      have htri : ¬ (G.Adj u x ∧ G.Adj v x) := not_adj_both_of_cliqueFree_three hcf hadj
      by_cases hux : G.Adj u x
      · exact ⟨v, hv, ⟨hxv, fun h ↦ htri ⟨hux, h.symm⟩⟩⟩
      · exact ⟨u, hu, ⟨hxu, fun h ↦ hux h.symm⟩⟩
    · rintro D ⟨hcard, u, hu, v, hv, hadj⟩ r hr
      have huv : u ≠ v := G.ne_of_adj hadj
      have hsub : {u, v} ⊆ D :=
        Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hv⟩
      have hdiff_card : (D \ {u, v}).card = 1 := by
        rw [Finset.card_sdiff_of_subset hsub, hcard, Finset.card_pair huv]
      obtain ⟨w, hw_mem⟩ := Finset.card_pos.mp (by omega : 0 < (D \ {u, v}).card)
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hw_mem
      obtain ⟨hwD, hwu, hwv⟩ := hw_mem
      by_cases hwr : G.Adj w r
      · have hnot_both : ¬ (G.Adj u r ∧ G.Adj v r) := not_adj_both_of_cliqueFree_three hcf hadj
        by_cases hur : G.Adj u r
        · have hv_ne_r : v ≠ r := fun h ↦ hr (h ▸ hv)
          have hmove : Gᶜ.IsEternalDomMove D r (insert r (D.erase v)) :=
            (isEternalDomMove_iff_eq_insert_erase Gᶜ D r _).mpr
              ⟨hr, v, hv, ⟨hv_ne_r, fun h ↦ hnot_both ⟨hur, h⟩⟩, rfl⟩
          refine ⟨insert r (D.erase v), hmove, hmove.card_eq.trans hcard,
            w, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hwv, hwD⟩),
            r, Finset.mem_insert_self _ _, hwr⟩
        · have hu_ne_r : u ≠ r := fun h ↦ hr (h ▸ hu)
          have hmove : Gᶜ.IsEternalDomMove D r (insert r (D.erase u)) :=
            (isEternalDomMove_iff_eq_insert_erase Gᶜ D r _).mpr
              ⟨hr, u, hu, ⟨hu_ne_r, hur⟩, rfl⟩
          refine ⟨insert r (D.erase u), hmove, hmove.card_eq.trans hcard,
            w, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hwu, hwD⟩),
            r, Finset.mem_insert_self _ _, hwr⟩
      · have hw_ne_r : w ≠ r := fun h ↦ hr (h ▸ hwD)
        have hmove : Gᶜ.IsEternalDomMove D r (insert r (D.erase w)) :=
          (isEternalDomMove_iff_eq_insert_erase Gᶜ D r _).mpr
            ⟨hr, w, hwD, ⟨hw_ne_r, hwr⟩, rfl⟩
        refine ⟨insert r (D.erase w), hmove, hmove.card_eq.trans hcard,
          u, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hwu, hu⟩),
          v, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hwv, hv⟩), hadj⟩
  exact Gᶜ.eternalDominationNumber_le_of_isEternalDominatingFamily hℱ

/-- The complement of the Grötzsch graph has eternal domination number
$\gamma^\infty(\overline{G}) = 3$. -/
theorem grotzschCompl_eternalDominationNumber :
    grotzschGraphᶜ.eternalDominationNumber = 3 := by
  have hup : grotzschGraphᶜ.eternalDominationNumber ≤ 3 :=
    eternalDominationNumber_compl_le_three_of_cliqueFree cliqueFree_three_grotzschGraph
      (u₀ := 0) (v₀ := 1) (w₀ := 2) (grotzschGraph_adj.mpr (by decide)) (by decide) (by decide)
  obtain ⟨D, hcard, hD⟩ :=
    grotzschGraphᶜ.exists_isEternalDominatingSet_card_eq_eternalDominationNumber
  have hlow : 3 ≤ D.card := by
    by_contra hlt
    have hge2 : 2 ≤ D.card := by
      have h := grotzschGraphᶜ.indepNum_le_eternalDominationNumber
      rw [grotzschCompl_indepNum, ← hcard] at h
      exact h
    have hD2 : D.card = 2 := by omega
    obtain ⟨ℱ, hD_mem, hℱ⟩ := hD
    rw [hD2] at hℱ
    obtain ⟨u, v, huv, hD_eq⟩ := Finset.card_eq_two.mp hD2
    have huD : u ∈ D := hD_eq ▸ Finset.mem_insert_self u {v}
    have hvD : v ∈ D := hD_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
    have hadj : grotzschGraph.Adj u v :=
      grotzschGraph_adj_of_isDominatingSet_pair (hℱ.isDominatingSet hD_mem) hD2 huD hvD huv
    obtain ⟨r, hru, hrv, hur, hvr⟩ := exists_common_nonneighbor_grotzschGraph_of_adj hadj
    have hrD : r ∉ D := by
      rw [hD_eq]
      simp [hru, hrv]
    obtain ⟨D', hmove, hD'_mem⟩ := hℱ.exists_move hD_mem hrD
    have hD'_dom : grotzschGraphᶜ.IsDominatingSet (D' : Set (Fin 11)) :=
      hℱ.isDominatingSet hD'_mem
    have hD'_card : D'.card = 2 := hℱ.card_eq hD'_mem
    rw [isEternalDomMove_iff_eq_insert_erase] at hmove
    obtain ⟨_, x, hxD, _, rfl⟩ := hmove
    have hx_cases : x = u ∨ x = v := by
      rw [hD_eq] at hxD
      simpa using hxD
    rcases hx_cases with hxu | hxv
    · have hv' : v ∈ insert r (D.erase u) :=
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hvD⟩)
      have hr' : r ∈ insert r (D.erase u) := Finset.mem_insert_self _ _
      rw [hxu] at hD'_dom hD'_card
      exact hvr (grotzschGraph_adj_of_isDominatingSet_pair hD'_dom hD'_card hv' hr' hrv.symm)
    · have hu' : u ∈ insert r (D.erase v) :=
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨huv, huD⟩)
      have hr' : r ∈ insert r (D.erase v) := Finset.mem_insert_self _ _
      rw [hxv] at hD'_dom hD'_card
      exact hur (grotzschGraph_adj_of_isDominatingSet_pair hD'_dom hD'_card hu' hr' hru.symm)
  exact le_antisymm hup (hcard ▸ hlow)

/-- The complement of the Grötzsch graph strictly separates independence, eternal domination, and
clique covering numbers:
$\alpha(\overline{G}) < \gamma^\infty(\overline{G}) < \theta(\overline{G})$. -/
theorem grotzschCompl_separation :
    grotzschGraphᶜ.indepNum < grotzschGraphᶜ.eternalDominationNumber ∧
      (grotzschGraphᶜ.eternalDominationNumber : ℕ∞) < cliqueCoverNumber grotzschGraphᶜ := by
  rw [grotzschCompl_indepNum, grotzschCompl_eternalDominationNumber,
    grotzschCompl_cliqueCoverNumber]
  norm_num

end EternalDominationPrelims

/-! ### 3. The Gamma–Theta Conjecture -/

section GammaThetaConjecture

/-- The **$\gamma$–$\theta$ Conjecture**: for every finite simple graph `G`, if
$\gamma(G) = \gamma^\infty(G)$, then $\gamma(G) = \theta(G)$. -/
@[expose] def GammaThetaConjecture.{u} : Prop :=
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
    G.dominationNumber = G.eternalDominationNumber →
      G.dominationNumber = (cliqueCoverNumber G).toNat

/-- Definitional expansion of `Papers.arxiv_2609_11500.GammaThetaConjecture`. -/
lemma gammaThetaConjecture_def.{u} :
    GammaThetaConjecture.{u} =
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
        G.dominationNumber = G.eternalDominationNumber →
          G.dominationNumber = (cliqueCoverNumber G).toNat :=
  rfl

/-- Logical characterization of `Papers.arxiv_2609_11500.GammaThetaConjecture`. -/
@[simp, grind =]
lemma gammaThetaConjecture_iff.{u} :
    GammaThetaConjecture.{u} ↔
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
        G.dominationNumber = G.eternalDominationNumber →
          G.dominationNumber = (cliqueCoverNumber G).toNat :=
  Iff.rfl

/-- Any finite graph `G` on `V : Type` satisfying $\gamma(G) = \gamma^\infty(G)$ and
$\gamma(G) \ne \theta(G)$ lifts via `ULift` to refute
`Papers.arxiv_2609_11500.GammaThetaConjecture.{u}` in every universe `u`. -/
theorem not_gammaThetaConjecture_of_counterexample.{u} {V : Type} [Fintype V]
    {G : SimpleGraph V} (heq : G.dominationNumber = G.eternalDominationNumber)
    (hne : G.dominationNumber ≠ (cliqueCoverNumber G).toNat) :
    ¬ GammaThetaConjecture.{u} := by
  intro hconj
  let G' : SimpleGraph (ULift.{u} V) := G.comap ULift.down
  let e : G' ≃g G := ⟨Equiv.ulift, Iff.rfl⟩
  have h1 : G'.dominationNumber = G'.eternalDominationNumber := by
    rw [e.dominationNumber_eq, e.eternalDominationNumber_eq, heq]
  have h2 := hconj (ULift.{u} V) G' h1
  rw [e.dominationNumber_eq, PaperLib.SimpleGraph.Iso.cliqueCoverNumber_eq e] at h2
  exact hne h2

/-- Every finite Berge-perfect simple graph satisfies the $\gamma$–$\theta$ property
(proved under standard Lean axioms). -/
theorem gammaThetaConjecture_of_isPerfect {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hperf : G.IsPerfect) (heq : G.dominationNumber = G.eternalDominationNumber) :
    G.dominationNumber = (cliqueCoverNumber G).toNat := by
  have hbounds := G.eternalDominationNumber_bounds
  have halpha_theta : G.indepNum = (cliqueCoverNumber G).toNat :=
    PaperLib.SimpleGraph.IsPerfect.indepNum_eq_toNat_cliqueCoverNumber hperf
  omega

end GammaThetaConjecture

end Papers.arxiv_2609_11500
