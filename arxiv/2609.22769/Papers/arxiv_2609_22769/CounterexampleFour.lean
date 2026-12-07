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
public import Papers.arxiv_2609_22769.NikandishRing
public import Papers.arxiv_2609_22769.OrthogonalityGraph
public import Papers.arxiv_2609_22769.SubgraphH
public import Papers.arxiv_2609_22769.Table1Coloring

/-!
# The Four-Dimensional Counterexample $\mathbb{AG}(R_4)$ to Weak Perfection

This module establishes the graph isomorphism $\mathbb{AG}(R_n) \cong \mathcal{O}_n$ between the
annihilating-ideal graph of the finite local ring $R_n$ and the subspace orthogonality graph over
$\mathbb{F}_2^n$, proves the universal-socle reduction formulas relating $\mathbb{AG}(R_n)$ to
$\mathcal{O}_n^*$, and evaluates the clique and chromatic numbers at $n = 4$ to obtain
$$\omega(\mathbb{AG}(R_4)) = 5 < 6 = \chi(\mathbb{AG}(R_4)),$$
refuting weak perfection of annihilating-ideal graphs for non-reduced finite commutative local
rings (`arXiv:2609.22769v2`; all declarations in `namespace Papers.arxiv_2609_22769`, proved
under standard Lean axioms).

## Main declarations

- `NikandishRing.annihilatingIdealGraphIso`,
  `NikandishRing.natCard_annihilatingIdeal_eq_sum_qBinom`,
  `NikandishRing.spanZVertex`, `NikandishRing.isUniversal_spanZVertex`,
  `NikandishRing.chromaticNumber_annihilatingIdealGraph`,
  `NikandishRing.cliqueNum_annihilatingIdealGraph`,
  `NikandishRing.isWeaklyPerfect_annihilatingIdealGraph_iff`: the graph isomorphism
  $\mathbb{AG}(R_n) \simeq_g \mathcal{O}_n$, Gaussian $2$-binomial vertex count, universal socle
  vertex $(z)$, and chromatic, clique, and weak-perfection descent to $\mathcal{O}_n^*$.
- `NikandishRing.card_four`, `NikandishRing.natCard_four`,
  `natCard_submodule_f2_four`, `natCard_nonzero_submodule_f2_four`,
  `NikandishRing.natCard_annihilatingIdeal_four`,
  `NikandishRing.cliqueNum_annihilatingIdealGraph_four`: exact cardinalities $|R_4| = 64$,
  $|V(\mathcal{O}_4^*)| = 66$, $|V(\mathbb{AG}(R_4))| = 67$, and clique number
  $\omega(\mathbb{AG}(R_4)) = 5$.
- `chromaticNumber_nonzeroSubspaceOrthogGraph_four`,
  `chromaticNumber_vectorOrthogGraph_four` (combining the subgraph-$H$ lower bound from `SubgraphH`
  with the Table 1 $5$-coloring imported from `Table1Coloring`): exact chromatic evaluations
  $\chi(\mathcal{O}_4^*) = 5$ and $\chi(\Gamma_4) = 5$.
- `NikandishRing.chromaticNumber_annihilatingIdealGraph_four`,
  `NikandishRing.cliqueNum_lt_chromaticNumber_annihilatingIdealGraph_four`,
  `NikandishRing.not_isWeaklyPerfect_annihilatingIdealGraph_four`,
  `NikandishRing.nikandishRing_four_summary`,
  `exists_commRing_not_isWeaklyPerfect_annihilatingIdealGraph`,
  `not_forall_commRing_isWeaklyPerfect_annihilatingIdealGraph`: main counterexample theorems
  establishing $\chi(\mathbb{AG}(R_4)) = 6$, $\omega(\mathbb{AG}(R_4)) < \chi(\mathbb{AG}(R_4))$,
  and failure of weak perfection for non-reduced commutative rings.

## Source correspondence

- `counter_example.tex` (`arXiv:2609.22769v2`):
  - Section 1 (`lines 121–128`, `156–174`):
    `exists_commRing_not_isWeaklyPerfect_annihilatingIdealGraph`,
    `not_forall_commRing_isWeaklyPerfect_annihilatingIdealGraph`.
  - Section 2, Equation  (`lines 289–296`), graph isomorphism theorem
    (`lines 317–348`), universal vertex $(z)$ (`lines 350–352`), and Equations  and
     (`lines 353–366`):
    `NikandishRing.natCard_annihilatingIdeal_eq_sum_qBinom`,
    `NikandishRing.annihilatingIdealGraphIso`, `NikandishRing.spanZVertex`,
    `NikandishRing.isUniversal_spanZVertex`,
    `NikandishRing.chromaticNumber_annihilatingIdealGraph`,
    `NikandishRing.cliqueNum_annihilatingIdealGraph`,
    `NikandishRing.isWeaklyPerfect_annihilatingIdealGraph_iff`.
  - Section 3, cardinalities (`lines 396–415`) and
    (`lines 552–603`): `NikandishRing.card_four`, `NikandishRing.natCard_four`,
    `natCard_submodule_f2_four`, `natCard_nonzero_submodule_f2_four`,
    `NikandishRing.natCard_annihilatingIdeal_four`,
    `NikandishRing.cliqueNum_annihilatingIdealGraph_four`.
  - Section 3, combining Proposition 3.4 (`SubgraphH`) and Table 1 (,
    formalized in `Table1Coloring`), Section 4 line-graph obstruction (`line 967`), and main
    counterexample theorem (`lines 740–797`):
    `chromaticNumber_nonzeroSubspaceOrthogGraph_four`,
    `chromaticNumber_vectorOrthogGraph_four`,
    `NikandishRing.chromaticNumber_annihilatingIdealGraph_four`,
    `NikandishRing.cliqueNum_lt_chromaticNumber_annihilatingIdealGraph_four`,
    `NikandishRing.not_isWeaklyPerfect_annihilatingIdealGraph_four`,
    `NikandishRing.nikandishRing_four_summary`.
-/

public section

namespace Papers.arxiv_2609_22769

/-! ### 1. Graph Isomorphism $\mathbb{AG}(R_n) \cong \mathcal{O}_n$ and Universal Socle Reduction -/

namespace NikandishRing

private def idealAnnEquivNonzeroProper (n : ℕ) :
    {I : Ideal (NikandishRing n) // I ≠ ⊥ ∧ I.annihilator ≠ ⊥} ≃
      CommRing.annihilatingNonzeroProperIdeals (NikandishRing n) where
  toFun I := ⟨I.1, I.2.1,
    (ne_bot_and_annihilator_ne_bot_iff_ne_bot_and_ne_top.mp I.2).2, I.2.2⟩
  invFun I := ⟨I.1, I.2.1, I.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical graph isomorphism $\mathbb{AG}(R_n) \simeq_g \mathcal{O}_n$ between the
annihilating-ideal graph of `NikandishRing n` and the subspace orthogonality graph over
$\mathbb{F}_2^n$, induced by $U \mapsto I_U = (z) + U$. -/
noncomputable def annihilatingIdealGraphIso (n : ℕ) :
    annihilatingIdealGraph (NikandishRing n) ≃g subspaceOrthogGraph n where
  toEquiv := ((idealOfSubspaceAnnEquiv n).trans (idealAnnEquivNonzeroProper n)).symm
  map_rel_iff' {I J} := by
    let e := (idealOfSubspaceAnnEquiv n).trans (idealAnnEquivNonzeroProper n)
    let U := e.symm I
    let W := e.symm J
    have hI : I = e U := (e.apply_symm_apply I).symm
    have hJ : J = e W := (e.apply_symm_apply J).symm
    change (subspaceOrthogGraph n).Adj U W ↔
      (annihilatingIdealGraph (NikandishRing n)).Adj I J
    rw [subspaceOrthogGraph_adj, CommRing.annihilatingIdealGraph_adj, hI, hJ]
    have hvalU : ((e U : CommRing.annihilatingNonzeroProperIdeals (NikandishRing n)) :
        Ideal (NikandishRing n)) = idealOfSubspace U := rfl
    have hvalW : ((e W : CommRing.annihilatingNonzeroProperIdeals (NikandishRing n)) :
        Ideal (NikandishRing n)) = idealOfSubspace W := rfl
    rw [hvalU, hvalW, idealOfSubspace_mul_eq_bot_iff]
    exact and_congr_left' (not_congr e.injective.eq_iff.symm)

@[simp, grind =]
theorem annihilatingIdealGraphIso_apply (n : ℕ)
    (I : CommRing.annihilatingNonzeroProperIdeals (NikandishRing n)) :
    annihilatingIdealGraphIso n I = subspaceOfIdeal I.1 := by
  dsimp [annihilatingIdealGraphIso]
  rfl

@[grind =]
theorem annihilatingIdealGraphIso_symm_apply (n : ℕ)
    (U : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    (annihilatingIdealGraphIso n).symm U =
      ⟨idealOfSubspace U, idealOfSubspace_ne_bot U, idealOfSubspace_ne_top U,
        annihilator_idealOfSubspace_ne_bot U⟩ := by
  dsimp [annihilatingIdealGraphIso]
  rfl

@[simp, grind =]
theorem coe_annihilatingIdealGraphIso_symm_apply (n : ℕ)
    (U : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    ((annihilatingIdealGraphIso n).symm U : Ideal (NikandishRing n)) = idealOfSubspace U := by
  rw [annihilatingIdealGraphIso_symm_apply]

/-- The number of vertices of $\mathbb{AG}(R_n)$ equals the sum of the Gaussian $2$-binomial
coefficients $\sum_{k=0}^n \binom{n}{k}_2$. -/
theorem natCard_annihilatingIdeal_eq_sum_qBinom (n : ℕ) :
    Nat.card (CommRing.annihilatingNonzeroProperIdeals (NikandishRing n)) =
      ∑ k ∈ Finset.range (n + 1), qBinom 2 n k := by
  rw [← Nat.card_congr ((idealOfSubspaceAnnEquiv n).trans (idealAnnEquivNonzeroProper n)),
    natCard_submodule_f2]

/-- The socle ideal vertex $(z)$ of $\mathbb{AG}(R_n)$, corresponding to the zero subspace
$\bot \le \mathbb{F}_2^n$ under `idealOfSubspaceAnnEquiv n`. -/
noncomputable def spanZVertex (n : ℕ) :
    CommRing.annihilatingNonzeroProperIdeals (NikandishRing n) :=
  idealAnnEquivNonzeroProper n (idealOfSubspaceAnnEquiv n ⊥)

/-- Unfolding equation for `spanZVertex`. -/
theorem spanZVertex_def (n : ℕ) :
    spanZVertex n =
      ⟨idealOfSubspace ⊥, idealOfSubspace_ne_bot ⊥, idealOfSubspace_ne_top ⊥,
        annihilator_idealOfSubspace_ne_bot ⊥⟩ := by
  dsimp [spanZVertex]
  rfl

@[simp, grind =]
theorem spanZVertex_coe (n : ℕ) :
    (spanZVertex n : Ideal (NikandishRing n)) = Ideal.span {z n} := by
  rw [spanZVertex_def]
  exact idealOfSubspace_bot n

@[simp, grind =]
theorem subspaceOfIdeal_span_z (n : ℕ) :
    subspaceOfIdeal (Ideal.span {z n}) = ⊥ := by
  rw [← idealOfSubspace_bot, subspaceOfIdeal_idealOfSubspace]

/-- `annihilatingIdealGraphIso n` maps the socle vertex `spanZVertex n` to `⊥`. -/
@[grind =]
theorem annihilatingIdealGraphIso_spanZVertex (n : ℕ) :
    annihilatingIdealGraphIso n (spanZVertex n) = ⊥ :=
  ((idealOfSubspaceAnnEquiv n).trans (idealAnnEquivNonzeroProper n)).symm_apply_apply ⊥

/-- The socle ideal `(z)` (`spanZVertex n`) is a universal vertex of
`annihilatingIdealGraph (NikandishRing n)`. -/
theorem isUniversal_spanZVertex (n : ℕ) :
    (annihilatingIdealGraph (NikandishRing n)).IsUniversal (spanZVertex n) := by
  intro J hJ
  rw [← (annihilatingIdealGraphIso n).map_adj_iff, annihilatingIdealGraphIso_spanZVertex]
  refine isUniversal_bot_subspaceOrthogGraph n ?_
  intro hbot
  apply hJ
  apply (annihilatingIdealGraphIso n).injective
  rw [annihilatingIdealGraphIso_spanZVertex, ← hbot]

/-- Universal-socle reduction for chromatic number:
$\chi(\mathbb{AG}(R_n)) = \chi(\mathcal{O}_n^*) + 1$. -/
theorem chromaticNumber_annihilatingIdealGraph (n : ℕ) :
    (annihilatingIdealGraph (NikandishRing n)).chromaticNumber =
      (nonzeroSubspaceOrthogGraph n).chromaticNumber + 1 := by
  rw [SimpleGraph.chromaticNumber_congr (annihilatingIdealGraphIso n),
    isUniversal_chromaticNumber_eq_induce_ne_add_one (isUniversal_bot_subspaceOrthogGraph n),
    ← SimpleGraph.chromaticNumber_congr (nonzeroSubspaceOrthogGraphIsoInduce n)]

/-- Universal-socle reduction for clique number:
$\omega(\mathbb{AG}(R_n)) = \omega(\mathcal{O}_n^*) + 1$. -/
theorem cliqueNum_annihilatingIdealGraph (n : ℕ) :
    (annihilatingIdealGraph (NikandishRing n)).cliqueNum =
      (nonzeroSubspaceOrthogGraph n).cliqueNum + 1 := by
  rw [SimpleGraph.cliqueNum_congr (annihilatingIdealGraphIso n),
    isUniversal_cliqueNum_eq_induce_ne_add_one (isUniversal_bot_subspaceOrthogGraph n),
    ← SimpleGraph.cliqueNum_congr (nonzeroSubspaceOrthogGraphIsoInduce n)]

/-- The annihilating-ideal graph $\mathbb{AG}(R_n)$ is weakly perfect if and only if the reduced
subspace orthogonality graph $\mathcal{O}_n^*$ is weakly perfect. -/
theorem isWeaklyPerfect_annihilatingIdealGraph_iff (n : ℕ) :
    IsWeaklyPerfect (annihilatingIdealGraph (NikandishRing n)) ↔
      IsWeaklyPerfect (nonzeroSubspaceOrthogGraph n) := by
  rw [isWeaklyPerfect_iff_of_iso (annihilatingIdealGraphIso n),
    isUniversal_isWeaklyPerfect_iff_induce_ne (isUniversal_bot_subspaceOrthogGraph n),
    isWeaklyPerfect_iff_of_iso (nonzeroSubspaceOrthogGraphIsoInduce n)]

end NikandishRing

/-! ### 2. Cardinalities and Clique Number at $n = 4$ -/

/-- Over $\mathbb{F}_2^4$, the total number of subspaces is $1 + 15 + 35 + 15 + 1 = 67$. -/
theorem natCard_submodule_f2_four :
    Nat.card (Submodule (ZMod 2) (Fin 4 → ZMod 2)) = 67 := by
  rw [natCard_submodule_f2]
  decide

/-- Over $\mathbb{F}_2^4$, the number of nonzero subspaces (`|V(\mathcal{O}_4^*)|`) is $66$. -/
theorem natCard_nonzero_submodule_f2_four :
    Nat.card {U : Submodule (ZMod 2) (Fin 4 → ZMod 2) // U ≠ ⊥} = 66 := by
  rw [natCard_nonzero_submodule_f2]
  decide

namespace NikandishRing

/-- The finite local ring `NikandishRing 4` has `Fintype.card` equal to $64$. -/
theorem card_four : Fintype.card (NikandishRing 4) = 64 := by
  rw [card_eq]
  decide

/-- The finite local ring `NikandishRing 4` has `Nat.card` equal to $64$. -/
theorem natCard_four : Nat.card (NikandishRing 4) = 64 := by
  rw [natCard_eq]
  decide

/-- The annihilating-ideal graph $\mathbb{AG}(R_4)$ has $67$ vertices. -/
theorem natCard_annihilatingIdeal_four :
    Nat.card (CommRing.annihilatingNonzeroProperIdeals (NikandishRing 4)) = 67 := by
  rw [natCard_annihilatingIdeal_eq_sum_qBinom]
  decide

/-- The clique number of $\mathbb{AG}(R_4)$ equals $5$. -/
theorem cliqueNum_annihilatingIdealGraph_four :
    (annihilatingIdealGraph (NikandishRing 4)).cliqueNum = 5 := by
  rw [cliqueNum_annihilatingIdealGraph, cliqueNum_nonzeroSubspaceOrthogGraph_four]

end NikandishRing


/-! ### 3. Main Counterexample Theorems for $n = 4$ -/

section FiveColoring

/-- The chromatic number of the reduced subspace orthogonality graph $\mathcal{O}_4^*$ is $5$. -/
theorem chromaticNumber_nonzeroSubspaceOrthogGraph_four :
    (nonzeroSubspaceOrthogGraph 4).chromaticNumber = 5 :=
  le_antisymm colorable_five_nonzeroSubspaceOrthogGraph_four.chromaticNumber_le
    five_le_chromaticNumber_nonzeroSubspaceOrthogGraph_four

/-- The chromatic number of the nonzero vector orthogonality graph $\Gamma_4$ is $5$. -/
theorem chromaticNumber_vectorOrthogGraph_four :
    (vectorOrthogGraph 4).chromaticNumber = 5 :=
  le_antisymm
    ((chromaticNumber_vectorOrthogGraph_le 4).trans
      colorable_five_nonzeroSubspaceOrthogGraph_four.chromaticNumber_le)
    five_le_chromaticNumber_vectorOrthogGraph_four

namespace NikandishRing

/-- The chromatic number of $\mathbb{AG}(R_4)$ equals $6$. -/
theorem chromaticNumber_annihilatingIdealGraph_four :
    (annihilatingIdealGraph (NikandishRing 4)).chromaticNumber = 6 := by
  rw [chromaticNumber_annihilatingIdealGraph,
    chromaticNumber_nonzeroSubspaceOrthogGraph_four]
  rfl

/-- Strict chromatic-clique gap for $R_4$:
$\omega(\mathbb{AG}(R_4)) < \chi(\mathbb{AG}(R_4))$ in `ℕ∞` ($5 < 6$). -/
theorem cliqueNum_lt_chromaticNumber_annihilatingIdealGraph_four :
    ((annihilatingIdealGraph (NikandishRing 4)).cliqueNum : ℕ∞) <
      (annihilatingIdealGraph (NikandishRing 4)).chromaticNumber := by
  rw [cliqueNum_annihilatingIdealGraph_four, chromaticNumber_annihilatingIdealGraph_four]
  decide

/-- The annihilating-ideal graph $\mathbb{AG}(R_4)$ is not weakly perfect. -/
theorem not_isWeaklyPerfect_annihilatingIdealGraph_four :
    ¬ IsWeaklyPerfect (annihilatingIdealGraph (NikandishRing 4)) := by
  rw [isWeaklyPerfect_iff_eq_cliqueNum]
  exact cliqueNum_lt_chromaticNumber_annihilatingIdealGraph_four.ne'

/-- Combined invariants of the four-dimensional counterexample ring $R_4$:
$|R_4| = 64$, $|V(\mathbb{AG}(R_4))| = 67$, $\omega(\mathbb{AG}(R_4)) = 5$,
$\chi(\mathbb{AG}(R_4)) = 6$, and $\mathbb{AG}(R_4)$ is not weakly perfect. -/
theorem nikandishRing_four_summary :
    Fintype.card (NikandishRing 4) = 64 ∧
      Nat.card (CommRing.annihilatingNonzeroProperIdeals (NikandishRing 4)) = 67 ∧
      (annihilatingIdealGraph (NikandishRing 4)).cliqueNum = 5 ∧
      (annihilatingIdealGraph (NikandishRing 4)).chromaticNumber = 6 ∧
      ¬ IsWeaklyPerfect (annihilatingIdealGraph (NikandishRing 4)) :=
  ⟨card_four, natCard_annihilatingIdeal_four, cliqueNum_annihilatingIdealGraph_four,
    chromaticNumber_annihilatingIdealGraph_four, not_isWeaklyPerfect_annihilatingIdealGraph_four⟩

end NikandishRing

/-- There exists a finite non-reduced commutative local ring (`NikandishRing 4`, of cardinality
$64$) whose annihilating-ideal graph is not weakly perfect. -/
theorem exists_commRing_not_isWeaklyPerfect_annihilatingIdealGraph :
    ∃ (R : Type) (_ : CommRing R) (_ : Fintype R),
      ¬ IsReduced R ∧ IsLocalRing R ∧ ¬ IsWeaklyPerfect (annihilatingIdealGraph R) :=
  ⟨NikandishRing 4, inferInstance, inferInstance, NikandishRing.not_isReduced 4,
    inferInstance, NikandishRing.not_isWeaklyPerfect_annihilatingIdealGraph_four⟩

/-- Not every commutative ring with unity has a weakly perfect annihilating-ideal graph. -/
theorem not_forall_commRing_isWeaklyPerfect_annihilatingIdealGraph :
    ¬ ∀ (R : Type) [CommRing R], IsWeaklyPerfect (annihilatingIdealGraph R) := by
  intro hall
  exact NikandishRing.not_isWeaklyPerfect_annihilatingIdealGraph_four
    (hall (NikandishRing 4))

end FiveColoring

end Papers.arxiv_2609_22769

end
