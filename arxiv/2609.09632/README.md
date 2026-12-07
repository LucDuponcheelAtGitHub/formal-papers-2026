# Stabilization Index of V-Number of Powers of Edge Ideals of Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Ha Thi Thu Hien and Thanh Vu**, *"Stabilization index of V-number of
powers of edge ideals of graphs"* (`arXiv:2609.09632v1`). Every definition, lemma, claim, and
theorem in the paper is formalized and proved with zero `sorry`s and zero custom axioms under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: Stabilization index of V-number of powers of edge ideals of graphs
- **Author(s)**: Ha Thi Thu Hien, Thanh Vu
- **Copyright**: Copyright (c) 2026 Ha Thi Thu Hien, Thanh Vu (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2609.09632 (`arXiv:2609.09632v1`)
- **Source Paper License**: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/; full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided without warranties of any kind (Section 5 of CC BY 4.0; https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying `README.md` are
  an AI-generated formalization adapted from the source e-print; mathematical statements and
  proofs were translated and formalized in Lean 4. No endorsement by or affiliation with the
  original authors or copyright holders is implied.

## Formalization Notes

- **Intermediate proof-step discrepancy in Lemma 3.3 (`stablizationVNumber.tex:538`, `arXiv:2609.09632v1`)**:
  In the proof of Lemma 3.3, to justify $I(G)^t : f \subseteq P_C$
  for $t = \lambda(U, V)$ and $C = N_G[U] \cup N_G(V)$, line 538 states that if $c \notin C$ then
  $c \notin N_G(\operatorname{supp}(f))$, which would imply $x_c f \notin I(G)^t$. Because the
  spanning-tree witness monomial $f$ includes bridge variables $x_{c(v)}$ with
  $c(v) \in C \setminus (U \cup V)$, a vertex $c \notin C$ can still be adjacent to a bridge
  vertex $c(v) \in \operatorname{supp}(f)$. The theorem `Papers.arxiv_2609_09632.line538_proof_step_counterexample`
  (`Papers/arxiv_2609_09632/MainTheorem.lean`) verifies this on the connected 6-vertex graph
  `line538CounterexampleGraph` with edges $\{0,1\}, \{1,2\}, \{0,2\}, \{2,3\}, \{3,4\}, \{3,5\}$,
  admissible pair $(U, V) = (\{0,1,2\}, \{4\})$, witness $f = x_0 x_1 x_2 x_3 x_4$, cover
  $C = \{0,1,2,3\}$, and $5 \notin C$ adjacent to $3 \in \operatorname{supp}(f)$.
  Lemma 3.3 itself (`Papers.arxiv_2609_09632.lem_admissible`) holds unconditionally and is proved
  directly for all exterior monomials supported outside $C$ via the Tutte odd-component matching
  obstruction (`Papers.arxiv_2609_09632.tutte_obstruction_no_matching`).

## Mathematical Scope

Let $G$ be a finite simple graph on vertex type $V$ and let $I(G) \subseteq k[x_v : v \in V]$
(`SimpleGraph.edgeIdeal k`) be its edge ideal over a field $k$. For a homogeneous ideal $I$ and an
associated prime $P \in \operatorname{Ass}(I)$, the local $v$-number
$v_P(I) = \min\{\deg f \mid f \text{ homogeneous},\ I : f = P\}$ (`MvPolynomial.localVNumber`) and
global $v$-number $v(I) = \min_{P \in \operatorname{Ass}(I)} v_P(I)$ (`MvPolynomial.vNumber`) are
recalled from `PaperLib.RingTheory.MvPolynomial.VNumber`, and the $v$-stabilization index
$\operatorname{vstab}(I)$ (`vStabIndex`) is the smallest $t_0 \ge 1$ such that $t \mapsto v(I^t)$ is
linear for all $t \ge t_0$.

This formalization establishes the complete combinatorial characterization of
$\operatorname{vstab}(I(G))$ across all sections of the paper:

1. **Monomial Associated Primes, Parallelization Matching, and Persistence**:
   Every associated prime of a monomial ideal in finitely many variables over a field $k$ is a
   coordinate prime $P_C = (x_c : c \in C)$, and both $v_P(I)$ and $v(I)$ are attained by monic
   monomials. Membership $x^{\mathbf{a}} \in I(G)^t$ is equivalent to the vertex parallelization
   $G_{\mathbf{a}}$ having matching number at least $t$ (`2 * t ≤ maxMatchedOn`). Combining this
   with the Gallai–Edmonds decomposition proves natively that whenever $G$ is connected with
   $|V| \ge 2$ and $v(I(G)^t) = 2t - 1$, one has $v(I(G)^{t+1}) = 2(t+1) - 1$, yielding Lemma 2.2
   (`lem_index_0`): $\operatorname{vstab}(I(G)) = \min\{t \ge 1 \mid v(I(G)^t) = 2t - 1\}$.
2. **Even Connections and Minimal Associated Primes (Section 2)**:
   Proves Banerjee's even-connection lemma (`lem_even`), the minimal-cover degree identity
   $\deg_C(x^{\mathbf{a}}) = t - 1$ (`deg_cover_eq_sub_one_of_colon_eq`), and the sharp minimal-prime
   threshold (`lem_kappa_1`, `lem_kappa_2`, `lem_kappa_min_prime`) in terms of
   $$\kappa(G) = \min\{|X| \mid X \text{ independent},\ G^2[X] \text{ connected},\ N_G(X) \text{ a vertex cover}\}.$$
3. **Factor-Critical Parallelizations, Admissible Pairs, and Main Connected Theorem (Section 3)**:
   Defines the factor-critical parallelization invariant $\mu^*(H)$, proves existence and
   attainment of $\mu^*(H)$ on connected non-bipartite graphs, proves the four-part Gallai–Edmonds
   Structure Theorem (`thm_GE_structure`), constructs spanning-tree parallelization witnesses with
   Tutte odd-component obstructions (`lem_admissible`), extracts admissible pairs $(U, V)$ from
   minimal-degree colon primes via twin saturation of Gallai–Edmonds components (`lem_construct_U_V`),
   and proves **Theorem 1.2 (`thm_main`)**:
   $$\operatorname{vstab}(I(G)) = \min\{\mu^*(G[U]) + c(G[U]) + |V| \mid (U, V) \text{ admissible}\}.$$
4. **Disjoint Monomial Sums and Disconnected Graphs (Section 4)**:
   Formalizes the Ficarra–Marques disjoint-variable sum formula (`localVNumber_sumLift_pow`,
   `vNumber_sumLift_pow`), proves Lemma 2.3 (`lem_index_1`), and establishes **Theorem 1.3
   (`thm_discon`)** for arbitrary finite simple graphs $G$ with $c$ connected components
   $G_1, \dots, G_c$:
   $$\operatorname{vstab}(I(G)) = \sum_{i=1}^c \operatorname{vstab}(I(G_i)) - c + 1.$$
5. **Concrete Non-Vacuity Witnesses and Proof-Step Counterexample**:
   Includes explicit evaluations on $K_3$ ($\operatorname{vstab} = 1$), the bipartite path $P_6$
   ($\operatorname{vstab} = 2$), the disconnected graph $P_6 \sqcup P_6$ ($c = 2$,
   $\operatorname{vstab} = 3$), and a connected $6$-vertex graph exhibiting an embedded associated
   prime of $I(G)^3$ while refuting the intermediate proof-step assertion at
   `stablizationVNumber.tex:538` (`line538_proof_step_counterexample`; see `## Formalization Notes`).

## Source-to-Lean Correspondence

| Paper Item (`stablizationVNumber.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| $v_P(I)$, $v(I)$, $\operatorname{vstab}(I)$ (lines 280–288) | `localVNumber`, `vNumber`, `vStabIndex`, `vNumber_eq_sInf_localVNumber` | `Defs.lean`, `MonomialVNumber.lean` |
| $\kappa(G)$ (lines 300–302, 440–444) | `kappaInvariant`, `kappaInvariant_spec` | `Defs.lean`, `EvenConnection.lean` |
| Minimal-prime threshold eq. (line 305) | `lem_kappa_min_prime` | `MinimalPrimes.lean` |
| Definition 1.1: Admissible pair & $\lambda(U, V)$ (lines 312–326) | `IsAdmissiblePair`, `lambdaInvariant` | `Defs.lean` |
| **Theorem 1.2 (`thm_main`)** (lines 329–334) | `thm_main` | `MainTheorem.lean` |
| **Theorem 1.3 (`thm_discon`)** (lines 340–345, 597–620) | `thm_discon`, `vStabIndex_noIsolated_eq` | `DisconnectedGraphs.lean` |
| Definition 2.1: Graph preliminaries (lines 352–388) | `openNbhd`, `closedNbhd`, `IsStronglyNonBipartite`, `componentCount` | `Defs.lean` |
| Lemma 2.2 (`lem_index_0`) (lines 402–415) | `lem_index_0`, `persistence_of_colon_eq`, `vNumber_edgeIdeal_pow_eq_of_le` | `MinimalPrimes.lean`, `Persistence.lean` |
| Lemma 2.3 (`lem_index_1`) (lines 417–428) | `lem_index_1` | `DisconnectedGraphs.lean` |
| Lemma 2.4 (`lem_even`, Banerjee) (lines 432–438) | `IsEvenConnection`, `lem_even`, `lem_even_span`, `lem_even_walk` | `EvenConnection.lean` |
| Lemma 2.6 (`lem_kappa_1`) & `[CHJV, Lemma 2.1]` (lines 447–463) | `lem_kappa_1`, `deg_cover_eq_sub_one_of_colon_eq` | `MinimalPrimes.lean` |
| Lemma 2.7 (`lem_kappa_2`) (lines 465–485) | `lem_kappa_2`, `lem_kappa_2_witness`, `vNumber_le_two_mul_kappa_sub_one` | `MinimalPrimes.lean`, `EvenConnection.lean` |
| Definition 3.1: Parallelization $G_{\mathbf{a}}$ (lines 490–492) | `parallelization`, `parallelizationProj`, `monomial_one_mem_edgeIdeal_pow_iff_parallelization` | `Defs.lean`, `MonomialVNumber.lean` |
| Definition 3.2: Invariant $\mu^*(G)$ (lines 496–502) | `muStarConnected`, `muStar`, `muStarConnected_spec` | `Defs.lean`, `GallaiEdmondsBridge.lean` |
| Lemma 3.3 (`lem_admissible`) (lines 504–553) | `lem_admissible`, `lem_admissible_witness_of_nonempty` | `EmbeddedPrimes.lean` |
| Theorem 3.4 (`thm_GE`, Gallai–Edmonds) (lines 557–565) | `gallaiEdmondsC`, `thm_GE_structure`, `maxMatch_gallaiEdmondsA_inj_comps` | `GallaiEdmondsBridge.lean` |
| Lemma 3.5 (`lem_construct_U_V`) & Claims 1–2 (lines 567–595) | `claim1_mem_cover_iff_mem_openNbhd_D`, `claim2_gallaiEdmondsC_eq_empty`, `construct_U_V_of_colon_eq`, `lem_construct_U_V_admissible`, `lem_construct_U_V` | `Persistence.lean`, `EmbeddedPrimes.lean` |
| `[FM, Theorem 4.1]` sum formula (lines 606–620) | `sumLift`, `mem_associatedPrimes_sumLift_pow_iff`, `localVNumber_sumLift_pow`, `vNumber_sumLift_pow` | `DisjointSum.lean` |
| Concrete witnesses & line-538 counterexample | `completeThree_vStabIndex_eq_one`, `pathSix_vStabIndex_eq_two`, `disjointTwoPathSix_vStabIndex_eq_three`, `line538Counterexample_embedded`, `line538_proof_step_counterexample` | `MainTheorem.lean` |

## Module Structure

- `Papers/arxiv_2609_09632.lean`: Root umbrella module re-exporting all submodules.
- `Papers/arxiv_2609_09632/Defs.lean`: Core algebraic and graph-theoretic definitions (`localVNumber`, `vNumber`, `vStabIndex`, `parallelization`, `muStar`, `kappaInvariant`, `IsAdmissiblePair`, `lambdaInvariant`).
- `Papers/arxiv_2609_09632/MonomialVNumber.lean`: Monomial associated primes, monic monomial witness attainment, minimal vertex covers, degree lower bounds, and parallelization matching equivalence.
- `Papers/arxiv_2609_09632/GallaiEdmondsBridge.lean`: Four-part Gallai–Edmonds Structure Theorem, factor-critical odd cycles and parallelization extensions, `muStarConnected_spec`, and Tutte odd-component obstructions.
- `Papers/arxiv_2609_09632/Persistence.lean`: Gallai–Edmonds Claims 1 and 2 on minimal-degree colon ideals and persistence of $v(I(G)^t) = 2t - 1$ across higher powers.
- `Papers/arxiv_2609_09632/EvenConnection.lean`: Banerjee's even-connection lemma (`lem_even`) and spanning-tree witness construction for $\kappa(G)$.
- `Papers/arxiv_2609_09632/MinimalPrimes.lean`: Zero-ideal stabilization, `lem_index_0`, `deg_cover_eq_sub_one_of_colon_eq`, `lem_kappa_1`, `lem_kappa_2`, and `lem_kappa_min_prime`.
- `Papers/arxiv_2609_09632/EmbeddedPrimes.lean`: Admissible-pair upper bound (`lem_admissible`) and embedded-prime decomposition (`construct_U_V_of_colon_eq`, `lem_construct_U_V`).
- `Papers/arxiv_2609_09632/DisjointSum.lean`: Disjoint-variable ideal sums (`sumLift`), variable-renaming and inert-variable invariance, and the Ficarra–Marques sum formula.
- `Papers/arxiv_2609_09632/DisconnectedGraphs.lean`: Component induction, `lem_index_1`, and `thm_discon` for general finite simple graphs.
- `Papers/arxiv_2609_09632/MainTheorem.lean`: Proof of `thm_main`, concrete witnesses (`K_3`, `P_6`, `P_6 ⊔ P_6`, embedded-prime witness), and `line538_proof_step_counterexample`.
