# $\varkappa$-Fréchet–Urysohn and Baire Subgroups of Free Topological Groups

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Arkady Leiderman, Evgenii Reznichenko, and Ol'ga Sipacheva,
*"$\varkappa$-Fréchet--Urysohn and Baire subgroups of free topological groups"* (`arXiv:2610.07401`).

## Source & Attribution

- **Title**: *$\varkappa$-Fréchet--Urysohn and Baire subgroups of free topological groups*
- **Author(s)**: Arkady Leiderman, Evgenii Reznichenko, Ol'ga Sipacheva
- **Copyright**: Copyright © 2026 Arkady Leiderman, Evgenii Reznichenko, Ol'ga Sipacheva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.07401 (`arXiv:2610.07401v1`); arXiv math.GN (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, propositions, lemmas, theorems, corollaries, and open
questions in Sections 1–6 of `arXiv:2610.07401` (`GR-ArX.tex`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- **$\varkappa$-Fréchet–Urysohn and strongly $\varkappa$-Fréchet–Urysohn spaces (Section 2)**:
  definitions, characterizations via strictly increasing sequences of open sets and open-set
  convergent sequences (Propositions 2.2 and 2.3), and the dichotomy that every
  $\varkappa$-Fréchet–Urysohn topological group is strongly $\varkappa$-Fréchet–Urysohn
  (Theorem 2.4).
- **Families absorbing convergent sequences (Section 3)**: inductive limit topologies,
  subspace/finer-topology stability (Remark 1), sequence absorption in countable closed inductive
  limits (Lemma 3.1), density and full coverage of interiors in (strongly)
  $\varkappa$-Fréchet–Urysohn spaces (Proposition 3.2), local compactness criteria for hemicompact
  and homogeneous spaces (Corollaries 3.3 and 3.4), and identity-neighborhood / local
  precompactness criteria for $\varkappa$-Fréchet–Urysohn topological groups (Propositions 3.5
  and 3.6).
- **Free groups in a variety and canonical supports (Sections 1 & 4)**: the $\Delta$-system lemma
  for finite sets of bounded cardinality (Proposition 1.1), Birkhoff's abstract free group
  $F^{\mathscr{V}}(X)$ in a group variety $\mathscr{V}$ with universal properties
  $(\mathscr{F}_1)$–$(\mathscr{F}_3)$, canonical supports $\operatorname{supp}(u)$
  (Definition 4.1), subgroup-intersection and bounded-word-length support properties
  (Propositions 4.2, 4.4, and Lemma 4.3), and the power-growth theorem
  $M^{n+1} \not\subseteq F_{n}^{\mathscr{V}}(X)$ for infinite subsets $M \subseteq F^{\mathscr{V}}(X)$
  (Proposition 4.5).
- **Free topological groups in a full variety and main discreteness theorems (Section 5)**:
  free topological groups $F^{\mathscr{V}}(X)$ with universal properties
  $(\mathscr{F\!T}_1)$–$(\mathscr{F\!T}_3)$, identifications with the Markov free topological
  group $F(X)$, free abelian topological group $A(X)$, and free Boolean topological group $B(X)$,
  Morris's Hausdorffness and topological embedding theorems for nontrivial varieties $\mathscr{V}$
  and Tychonoff spaces $X$, compactness of word balls $F_n^{\mathscr{V}}(K)$ and Mal'tsev's
  inductive limit theorem for compact Hausdorff $K$, closedness and sequence absorption of
  $F_n^{\mathscr{V}}(X)$ for Tychonoff $X$ (Theorem 5.1), nowhere-density of
  $F_n^{\mathscr{V}}(X) \cap G$ in nondiscrete subgroups $G$ (Proposition 5.2), and discreteness
  of all Baire and all $\varkappa$-Fréchet–Urysohn subgroups of $F^{\mathscr{V}}(X)$, $F(X)$,
  $A(X)$, and $B(X)$ (Theorems 5.3 and 5.4, Corollaries 5.5 and 5.6).
- **Open questions (Section 6)**: canonical `Prop` formulations of Questions 1–4 (`[AT, Problems
  4.1.1 and 4.1.2]`) together with the proved logical implications between them.

## Module Structure

All declarations live in `namespace Papers.arxiv_2610_07401` and are re-exported by
[`Papers/arxiv_2610_07401.lean`](Papers/arxiv_2610_07401/):

| Module | Paper Section | Key Formalized Results |
|:--- |:--- |:--- |
| [`KappaFrechetUrysohn.lean`](Papers/arxiv_2610_07401/KappaFrechetUrysohn.lean) | Intro & §2 | `KappaFrechetUrysohnAt`, `KappaFrechetUrysohnSpace`, Def. 2.1 (`StronglyKappaFrechetUrysohnAt`, `StronglyKappaFrechetUrysohnSpace`), Prop. 2.2 (`stronglyKappaFrechetUrysohnSpace_iff_exists_strictMono`), Prop. 2.3 (`stronglyKappaFrechetUrysohnSpace_tfae`), Thm. 2.4 (`stronglyKappaFrechetUrysohnSpace_of_isTopologicalGroup`, `IsTopologicalGroup.toStronglyKappaFrechetUrysohnSpace`) |
| [`AbsorbingFamilies.lean`](Papers/arxiv_2610_07401/AbsorbingFamilies.lean) | §1 & §3 | `IsInductiveLimitOf`, `IsPrecompactSet`, `IsLocallyPrecompactGroup`, `AbsorbsConvergentSequences`, Rem. 1 (`of_le`, `inter_subtype`), Lem. 3.1 (`IsInductiveLimitOf.absorbsConvergentSequences`), Prop. 3.2 (`absorbsConvergentSequences_dense_iUnion_interior`, `absorbsConvergentSequences_iUnion_interior_eq_univ`), Cor. 3.3 (`HemicompactSpace.dense_isCompact_nhds`, `HemicompactSpace.locallyCompactSpace`), Cor. 3.4 (`HemicompactSpace.locallyCompactSpace_of_homogeneous`), Prop. 3.5 (`KappaFrechetUrysohnSpace.exists_mem_nhds_one_of_absorbs`), Prop. 3.6 (`IsLocallyPrecompactGroup.of_subgroup_absorbs`) |
| [`VarietyFreeGroup.lean`](Papers/arxiv_2610_07401/VarietyFreeGroup.lean) | §1 | Prop. 1.1 (`exists_infinite_deltaSystem`), `IsNontrivialVariety`, `VarietyFreeGroup`, $(\mathscr{F}_1)$–$(\mathscr{F}_3)$ (`VarietyFreeGroup.mem_variety`, `VarietyFreeGroup.closure_range_of`, `VarietyFreeGroup.lift`, `VarietyFreeGroup.liftEquiv`), `VarietyFreeGroup.of_injective` |
| [`VarietyFreeGroupSupport.lean`](Papers/arxiv_2610_07401/VarietyFreeGroupSupport.lean) | §4 | `VarietyFreeGroup.wordLength`, `VarietyFreeGroup.wordBall`, Def. 4.1 (`VarietyFreeGroup.supp`), Lem. 4.3 (`VarietyFreeGroup.genSubgroup_inf`), Prop. 4.2 (`VarietyFreeGroup.mem_genSubgroup_supp`, `VarietyFreeGroup.supp_eq_range_of_wordLength`), Prop. 4.4 (`VarietyFreeGroup.genSubgroupEquiv`, `VarietyFreeGroup.finite_genSubgroup_inter_wordBall`), Prop. 4.5 (`VarietyFreeGroup.not_pow_subset_wordBall_of_infinite`) |
| [`FreeTopologicalGroup.lean`](Papers/arxiv_2610_07401/FreeTopologicalGroup.lean) | §5 | `FreeTopologicalGroup`, $(\mathscr{F\!T}_1)$–$(\mathscr{F\!T}_3)$ (`FreeTopologicalGroup.mem_variety`, `FreeTopologicalGroup.closure_range_of`, `FreeTopologicalGroup.lift`, `FreeTopologicalGroup.liftEquiv`), `FreeTopologicalGroup.discreteTopology_of_discreteTopology`, `FreeTopologicalGroup.topEquivMarkov`, `FreeTopologicalGroup.abelianEquivFreeAbelian`, `BooleanFreeTopologicalGroup`, Morris's theorems (`FreeTopologicalGroup.instT2Space`, `FreeTopologicalGroup.isEmbedding_of`) |
| [`FreeTopologicalGroupMaltsev.lean`](Papers/arxiv_2610_07401/FreeTopologicalGroupMaltsev.lean) | §5 | `FreeTopologicalGroup.wordBall`, `FreeTopologicalGroup.isCompact_wordBall`, Mal'tsev's inductive limit theorem (`FreeTopologicalGroup.isInductiveLimitOf_wordBall`), Thm. 5.1 (`FreeTopologicalGroup.isClosed_wordBall`, `FreeTopologicalGroup.absorbsConvergentSequences_wordBall`) |
| [`MainTheorems.lean`](Papers/arxiv_2610_07401/MainTheorems.lean) | §5 & §6 | Prop. 5.2 (`FreeTopologicalGroup.isClosed_and_isNowhereDense_preimage_wordBall`), Thm. 5.3 (`FreeTopologicalGroup.discreteTopology_of_baireSpace_subgroup`), Thm. 5.4 (`FreeTopologicalGroup.discreteTopology_of_kappaFrechetUrysohnSpace_subgroup`), Cor. 5.5 (`MarkovFreeTopologicalGroup.discreteTopology_of_*`, `FreeAbelianTopologicalGroup.discreteTopology_of_*`, `BooleanFreeTopologicalGroup.discreteTopology_of_*`), Cor. 5.6 (`FreeTopologicalGroup.tfae_discreteTopology_kappaFrechetUrysohnSpace_baireSpace`), §6 Open Questions 1–4 (`Question1_DenseFrechetUrysohnOfKappaFrechetUrysohnGroup` through `question2_implies_question3`) |

## Formalization Notes

All 20 numbered statements (together with definitions, remarks, and the Section 6 open questions) of `arXiv:2610.07401v1` are formalized directly without `sorry`, using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Weakened standing hypotheses**: While Section 1 of the paper adopts a standing Tychonoff assumption for all topological spaces, the Lean statements record the minimal separation assumptions actually used in each proof: Lemma 3.1 requires only `[T1Space Z]`, Proposition 3.2 and Corollaries 3.3–3.4 require `[T2Space X]`, and Theorem 2.4 holds for arbitrary topological groups (without Hausdorff or $T_0$ separation) and is also stated in additive form. Likewise, Proposition 4.2, Lemma 4.3, and Theorem 5.1 hold without requiring `[IsNontrivialVariety V]`, and Lemma 4.3 holds without requiring `X` to be nonempty.
- **Explicit finiteness in Proposition 1.1**: In Mathlib, `Set.ncard` returns `0` on infinite sets, so `exists_infinite_deltaSystem` pairs `M.Finite` with `M.ncard ≤ n` to faithfully express $|M| \le n$.
