# Linear representation of groups associated to graphs (`arXiv:2607.15287`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of *Linear representation of groups associated to graphs*
(`arXiv:2607.15287`, 2026-06-18), by Alain Bretto, Alain Faisant, Neda Moradi, and
Mehrdad Nasernejad.

## Source & Attribution

- **Title**: *Linear representation of groups associated to graphs*
- **Author(s)**: Alain Bretto, Alain Faisant, Neda Moradi, Mehrdad Nasernejad
- **Copyright**: Copyright © 2026 Alain Bretto, Alain Faisant, Neda Moradi, Mehrdad Nasernejad (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.15287 (`arXiv:2607.15287v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

For a finite graph $\Gamma = (V; E; \varepsilon)$ and an odd prime $p$, the paper associates to
$E$ the elementary abelian $2$-group $\mathbb{E} = \mathbb{F}_2[E]$ and to $V$ the
$\overline{\mathbb{F}}_p$-vector space $\mathbb{V}(\Gamma) = \overline{\mathbb{F}}_p[V]$.
Using the incidence map $\gamma : V \to \mathbb{E}$, $\gamma(x) = \bigoplus_{x \in \varepsilon(e)} e$,
and the explicit dual isomorphism $\psi_E : \mathbb{E} \xrightarrow{\sim} X(\mathbb{E})$, each
vertex $x$ affords a $1$-dimensional character $\chi_{\gamma(x)}$ and hence a diagonal linear
representation $\rho_\Gamma : \mathbb{E} \to \mathrm{GL}(\mathbb{V}(\Gamma))$ turning
$\mathbb{V}(\Gamma)$ into an $R$-module for $R = \overline{\mathbb{F}}_p[\mathbb{E}]$.

The paper decomposes $\mathbb{V}(\Gamma)$ canonically into simple principal-ideal modules
$(\xi_u)$ partitioned across isolated vertices $I_V$, isolated edges $I_E$, and the remaining
vertices $V_\gamma$; establishes the triple equivalence between $m$-isomorphism of simple
$m$-graphs, $R_m$-module isomorphism, and representation equivalence (as well as character
rigidity for $p > \max(|V|, |V'|)$); characterizes matchings, Eulerian graphs, and edge covers via
the character $\chi_\rho$ and signature $s_\rho$; and illustrates the theory on explicit $m \le 3$
examples.

All compiled definitions, propositions, theorems, corollaries, examples, and tables from the
paper are formalized inside `namespace Papers.arxiv_2607_15287` using `Mathlib` graphs,
`Representation`, `MonoidAlgebra`, `AlgebraicClosure (ZMod p)`, `TauCeti` graph matchings and
isomorphisms, and `PaperLib` graph degree and Eulerian trail results.

## Modules

- `Papers/arxiv_2607_15287.lean`: root umbrella module re-exporting the package.
- `Papers/arxiv_2607_15287/Defs.lean`: $\overline{\mathbb{F}}_p$ arithmetic, $\mathbb{E} = \mathbb{F}_2[E]$,
  dual group isomorphism $\psi_E$ (Proposition 2.1), edge-induced subgraphs $\Gamma(a)$, $\gamma$,
  $\rho_\Gamma$, $R$-module $\mathbb{V}(\Gamma)$, character $\chi_\rho$, signature $s_\rho$,
  thinness $t$, `m`-graphs, `m`-isomorphisms, and $\mathbb{E}_m$-representations.
- `Papers/arxiv_2607_15287/CanonicalDecomposition.lean`: principal-ideal simple $R$-modules
  $(\xi_u)$ (Lemma 5.1), vertex-to-ideal isomorphisms (Proposition 5.2), canonical decomposition
  (Theorem 5.3), vertex-count identity, and `m`-graph multiplicity decompositions.
- `Papers/arxiv_2607_15287/ModuleEquivalence.lean`: Remark 1, graph isomorphism via
  `m`-isomorphic copies (Proposition 6.1), completeness of the simple system $\{(\xi_u)\}$,
  Frobenius multiplicity congruence (Theorem 6.2), the 3-way equivalence of Theorem 6.3, and
  character rigidity for $p > \max(|V|, |V'|)$ (Theorem 7.1).
- `Papers/arxiv_2607_15287/CharacterTheory.lean`: character/signature evaluations on paths,
  cycles, and complete graphs (Proposition 7.2 and Corollary 7.3, in repaired form) and
  characterizations of matchings, Eulerian graphs, and edge covers (Proposition 7.4).
- `Papers/arxiv_2607_15287/Examples.lean`: Examples 1 and 2, Section 8.1 ($m = 2$) table and
  Remark 2, and Section 8.2 ($m = 3$) character table of $L_3$ and summary table.
- `Papers/arxiv_2607_15287/ErrataCounterexamples.lean`: compiling genuine-carrier counterexamples
  under standard Lean axioms to all five mathematical slips in the compiled source.

## Statement Mapping

| Source item | File & line | Lean declaration(s) |
|---|---|---|
| §2.1 Graph, degree, matching, iso | `18-6-2026-linearRepresentationJA.tex`:204–257 | `Mathlib` `Graph`, `Graph.degree`, `TauCeti` `Graph.IsMatching`, `Graph.Iso` |
| §2.2 Linear representation, char, $k[G]$ | `18-6-2026-linearRepresentationJA.tex`:261–299 | `Mathlib` `Representation`, `Representation.character`, `MonoidAlgebra` |
| §2.3 Prop 2.1 ($\psi_E : \mathbb{E} \xrightarrow{\sim} X(\mathbb{E})$) | `18-6-2026-linearRepresentationJA.tex`:312–336 | `dualEquiv`, `dualChar_apply_eq_neg_one_pow_inter` |
| §3 $\mathbb{E}, \mathbb{V}, \gamma, \chi_{\gamma(x)}, \rho_\Gamma$ | `18-6-2026-linearRepresentationJA.tex`:343–411 | `AlgBar`, `EdgeGroup`, `gamma`, `dualChar_gamma_eq_neg_one_pow_degree`, `graphRep`, `graphRep_sq`, `finrank_vertexSpace` |
| §4 $R$-module $\mathbb{V}(\Gamma)$ | `18-6-2026-linearRepresentationJA.tex`:416–430 | `GroupAlgebra`, `GraphModule`, `charP_monoidAlgebra_algBar` |
| §5 Lemma 5.1 ($\xi_u, (\xi_u)$ simple, char $\chi_u$) | `18-6-2026-linearRepresentationJA.tex`:445–464 | `xi`, `xiIdeal`, `xi_mul_single`, `isSimpleModule_xiIdeal`, `character_xiRep` |
| §5 Prop 5.2 ($\overline{\mathbb{F}}_p x \simeq (\xi_{\gamma(x)})$) | `18-6-2026-linearRepresentationJA.tex`:470–496 | `vertexSubmoduleEquivXiIdeal`, `isSimpleModule_vertexSubmodule`, `character_vertexSubrep`, `graphModuleEquivDirectSum` |
| §5 Thm 5.3 & Eq. (8) (canonical decomp.) | `18-6-2026-linearRepresentationJA.tex`:510–539 | `canonicalDecompositionEquiv`, `canonicalStratum_not_nonempty_linearEquiv`, `card_vertexSet_eq_isolated_add_two_mul_isolatedEdges_add_nonIsolated` |
| §6.1 Remark 1 ($L_2$ iso $\neq 2$-iso) | `18-6-2026-linearRepresentationJA.tex`:566–572 | `remark61Graph`, `remark61Auto`, `remark61Auto_edgeEquiv_ne_id` |
| §6.1 Prop 6.1 (graph iso vs. $m$-iso copies) | `18-6-2026-linearRepresentationJA.tex`:577–607 | `mGraphIsoOfGraphIso`, `mGraphIsoOfGraphIso_comm`, `graphIso_iff_exists_mGraphIso` |
| §6.4 Thm 6.2 (Frobenius mod $p$) | `18-6-2026-linearRepresentationJA.tex`:630–640 | `frobenius_multiplicity_modEq` |
| §6.5 Complete system $\{(\xi_u)\}$ & Thm 6.3 | `18-6-2026-linearRepresentationJA.tex`:645–712 | `existsUnique_linearEquiv_xiIdeal`, `simpleModule_linearEquiv_iff_character_eq`, `mGraphEquivModules_tfae` |
| §7 Eqs. (9)–(13) ($\chi_\rho, s_\rho, t$) | `18-6-2026-linearRepresentationJA.tex`:724–745 | `graphChar`, `signature`, `thinness`, `graphChar_eq_signature_add_thinness` |
| §7 Thm 7.1 (character rigidity) | `18-6-2026-linearRepresentationJA.tex`:749–770 | `mGraphIso_iff_mGraphChar_eq`, `graphIso_iff_exists_copyToMGraph_char_eq` |
| §7 Prop 7.2 (i)–(v) (repaired) | `18-6-2026-linearRepresentationJA.tex`:778–804 | `graphChar_one`, `sum_evalChar_gamma_eq`, `graphChar_of_iso_pathGraph`, `graphChar_of_iso_cycleGraph`, `graphChar_of_iso_completeGraph` |
| §7 Cor 7.3 (i)–(iii) (repaired) | `18-6-2026-linearRepresentationJA.tex`:811–818 | `graphChar_allEdges_of_iso_pathGraph`, `graphChar_allEdges_of_iso_cycleGraph`, `graphChar_allEdges_of_iso_completeGraph` |
| §7 Prop 7.4 (i)–(iii) | `18-6-2026-linearRepresentationJA.tex`:822–855 | `signature_eq_neg_two_mul_card_iff_isMatching`, `graphChar_allEdges_eq_card_iff_exists_closed_isEulerian`, `graphChar_eq_signature_iff_isEdgeCover` |
| §8 Example 1 & Example 2 | `18-6-2026-linearRepresentationJA.tex`:865–1006 | `exL1_*`, `exL2_e1_invariants`, `exL2_e2_invariants`, `exL2_e12_invariants` |
| §8.1 $m = 2$ table & Remark 2 | `18-6-2026-linearRepresentationJA.tex`:1010–1043 | `exL2_multiplicities`, `exL2PlusI1_*`, `exTwoL1_*`, `exTwoL1PlusI1_*`, `mGraph_card_vertexSet_eq_multiplicity_counts` |
| §8.2 $m = 3$ $L_3$ table & summary table | `18-6-2026-linearRepresentationJA.tex`:1045–1094 | `exL3_vertex_char_table`, `exL3_full_char_row`, `exC3_*`, `exK13_*`, `exL2PlusL1_*` |

## Formalization Notes

Five minor computational or terminological slips in the compiled source
(`18-6-2026-linearRepresentationJA.tex`, `arXiv:2607.15287`) are documented below; in each case
both a genuine-carrier counterexample (under standard Lean axioms) and the repaired statement are
formalized:

1. **Proposition 7.2 (ii) full edge-set sum** (`18-6-2026-linearRepresentationJA.tex`:783):
   The paper writes $\sum_{e \in E} \chi_{\gamma(x)}(e) = \overline{-\deg(x) + t(a)}$ with an
   unbound variable $a$ and misses the factor of $2$ and edge count $|E|$. Because $\chi_{\gamma(x)}(e)$
   equals $-1$ on the $\deg(x)$ incident edges and $+1$ on the $|E| - \deg(x)$ non-incident edges,
   the true sum is $|E| - 2\deg(x) \pmod p$ (`sum_evalChar_gamma_eq`). Counterexamples are proved
   on $K_4$ for all $p \ge 5$ and all $a \in \mathbb{E}$ (`erratum_prop72_ii_K4`) and on $L_2$ for
   all odd primes $p$ (`erratum_prop72_ii_L2`).
2. **Proposition 7.2 (iii) and Corollary 7.3 (i) for $L_k$** (`18-6-2026-linearRepresentationJA.tex`:784, 800, 812):
   In the proof at L800, the $k$-edge path $L_k$ ($k + 1$ vertices) is written with $k - 2$ internal
   degree-$2$ vertices instead of $k - 1$, producing $|\sigma(a)| - 4$ in place of the true
   signature $|\sigma(a)| - 3$ (`signature_of_iso_pathGraph_card`, `graphChar_of_iso_pathGraph`,
   `graphChar_allEdges_of_iso_pathGraph`). A counterexample on $L_2$ for all primes $p$ is proved in
   `erratum_prop72_iii_and_cor73_i_L2`.
3. **Proposition 7.2 (v) and Corollary 7.3 (iii) for $K_k$** (`18-6-2026-linearRepresentationJA.tex`:786–787, 814):
   Both statements multiply $(-1)^{k - 1}$ by the edge count $|\sigma(a)| = \binom{k}{2}$ rather
   than the vertex count $k$, and Proposition 7.2 (v) writes $s_\rho(a)$ on the LHS while
   retaining the thinness term $\overline{t(a)}$ on the RHS. The repaired statements are
   `signature_of_iso_completeGraph`, `graphChar_of_iso_completeGraph`, and
   `graphChar_allEdges_of_iso_completeGraph`, with counterexamples on $K_4$ (`erratum_prop72_v_and_cor73_iii_K4`)
   and on a triangle $K_3 \subseteq K_4$ (`erratum_prop72_v_thinness_K3_in_K4`).
4. **Section 8.2, $m = 3$ summary table, row $L_2 + L_1$** (`18-6-2026-linearRepresentationJA.tex`:1091):
   The printed multiplicity vector $(0, 1, 2, 1, 1, 0, 0, 0)$ swaps $m_{e_2}$ and $m_{e_3}$; since
   $e_2$ has two endpoints, the multiplicities supported on $e_2$ must sum to $2$
   (`sum_mCanonicalMultiplicity_mem_edgeSupport_eq_two`), making $(0, 1, 2, 1, 1, 0, 0, 0)$
   impossible for any loopless finite-vertex $3$-graph (`erratum_sec82_table_m3_L2_plus_L1`,
   `no_simple_3graph_with_isolated_e2_and_e12`). The consistent vector matching the row's character
   values $[1, 1, 1; 1, -3, -3; -3]$ is $(0, 1, 1, 2, 1, 0, 0, 0)$ (`exL2PlusL1_multiplicities`).
5. **Section 2.1 "Eulerian" definition vs. Proposition 7.4 (ii)** (`18-6-2026-linearRepresentationJA.tex`:224, 826, 847):
   The introductory prose at L224 defines "Eulerian" as having a cycle through every vertex once
   (Hamiltonian), whereas Proposition 7.4 (ii) uses the standard even-degree / closed Eulerian
   trail characterization (`graphChar_allEdges_eq_card_iff_exists_closed_isEulerian`). As
   witnessed by $K_4$ (`completeGraph4_isHamiltonian`, `erratum_eulerian_vs_hamiltonian_K4`,
   `erratum_eulerian_vs_hamiltonian_K4_exists_prime`), Hamiltonian graphs need not satisfy
   $\chi_\rho(a_m) = |V| \pmod p$.

Three minor notational slips in the source (such as the prose comment `(-1)^{deg_\emptyset(x)} = 0` at
L731 vs. `1` at L796, the arrow label $\psi^{\#}$ vs. $(\psi^{\#})^{-1}$ in the commuting diagram at
L602, and connectedness in Theorem 7.1 which is unnecessary in `mGraphIso_iff_mGraphChar_eq`) are
handled transparently in the corresponding module proofs.
