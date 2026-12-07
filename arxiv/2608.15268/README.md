# V-Numbers of Symbolic Powers of Cover Ideals of Graphs (`arXiv:2608.15268`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Thanh Vu, *"V-numbers of symbolic powers of cover ideals of graphs"* (`arXiv:2608.15268`; compiled LaTeX source `vNumberSymbolic.tex`).

## Scope

All definitions, intermediate lemmas, propositions, theorems, and corollaries in the compiled paper are formalized and proved in full strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external axioms or megatheorems, and zero conjecture axioms. The open question posed in Section 3 (`vNumberSymbolic.tex:547-548`) is formalized as a `Prop` predicate (`Papers.arxiv_2608_15268.BipartiteOrdinaryPowerVNumberLinearQuestion`).

## Source & Attribution

- **Title**: *V-numbers of symbolic powers of cover ideals of graphs*
- **Author(s)**: Thanh Vu
- **Copyright**: Copyright © 2026 Thanh Vu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.15268 (`arXiv:2608.15268v1`); arXiv math.AC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Inventory

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv-2608.15268.lean` | Root umbrella re-exporting all five paper modules |
| `Papers/arxiv-2608.15268/Defs.lean` | `localVNumber`, `vNumber`, `primeDegree`, `IsTCover`, `IsPTightCover`, `IsPAlmostCover`, `gamma`, `IsPAdmissible`, `BipartiteOrdinaryPowerVNumberLinearQuestion` |
| `Papers/arxiv-2608.15268/Criterion.lean` | `lem_criterion`, associated primes and symbolic power intersection formula for `SimpleGraph.coverIdeal`, `lem_int_prog` |
| `Papers/arxiv-2608.15268/BipartiteLocal.lean` | `lem_decomp1`, `thm_local_bipartite`, `lem_v_1`, `lem_gamma_1`, path graph `P_n` and even cycle `C_{2m}` corollaries |
| `Papers/arxiv-2608.15268/NonBipartiteLocal.lean` | `lem_decomp`, `thm_local_nonbipartite`, odd cycle `C_{2m+1}` corollary, `lem_2_P` |
| `Papers/arxiv-2608.15268/GlobalVNumber.lean` | `tau(G) = min_P gamma_{1,P}`, `lem:2`, `lem:3`, non-vacuity witnesses on `P_4` and `C_5` |

## Source Correspondence

| Source Reference (`vNumberSymbolic.tex`) | Lean Declaration (`Papers.arxiv_2608_15268`) |
| :--- | :--- |
| Section 1 (`:120-126`) | `localVNumber`, `vNumber` |
| Section 1 Definitions (`:130-146`) | `IsTCover`, `IsPTightCover`, `IsPAlmostCover`, `gamma` |
| Section 2.1 (`:168-171`) | `primeDegree`, `primeDegree_coordVarIdeal_pair` |
| Lemma `lem_criterion` (`:175-187`) | `colon_minimalSymbolicPow_monomial_eq_iff` |
| Section 2.2 (`:226-261`) | `SimpleGraph.coverIdeal` (via PaperLib), `minimalPrimes_coverIdeal`, `associatedPrimes_coverIdeal`, `minimalSymbolicPow_coverIdeal` |
| Lemma `lem_int_prog` (`:266-279`) | `localVNumber_minimalSymbolicPow_coverIdeal_eq_sInf` |
| Lemma `lem_decomp1` (`:291-293`) | `exists_isTCover_isPAlmostCover_of_isBipartite`, `exists_isPTightCover_isPAlmostCover_of_isBipartite` |
| Theorem `thm_local_bipartite` (`:150-153`) | `localVNumber_coverIdeal_minimalSymbolicPow_of_isBipartite` |
| Lemma `lem_v_1` (`:335-340`) | `localVNumber_coverIdeal_eq_ncard_add_vertexCoverNum`, `localVNumber_coverIdeal_eq_degree_add_vertexCoverNum` |
| Lemma `lem_gamma_1` (`:346-350`) | `gamma_one_eq_min_ncard_add_vertexCoverNum`, `gamma_one_eq_min_degree_add_vertexCoverNum` |
| Path Graph Corollary (`:359-364`) | `vNumber_minimalSymbolicPow_coverIdeal_pathGraph` |
| Even Cycle Corollary (`:387-392`) | `vNumber_minimalSymbolicPow_coverIdeal_even_cycleGraph` |
| Lemma `lem_decomp` (`:404-406`) | `exists_isPTightCover_two_isPAlmostCover` |
| Theorem `thm_local_nonbipartite` (`:155-158`) | `localVNumber_minimalSymbolicPow_coverIdeal_add_two`, `localVNumber_minimalSymbolicPow_coverIdeal_add_two_mul` |
| Odd Cycle Corollary (`:475-483`) | `vNumber_minimalSymbolicPow_coverIdeal_odd_cycleGraph`, `vNumber_minimalSymbolicPow_coverIdeal_odd_cycleGraph_even`, `vNumber_minimalSymbolicPow_coverIdeal_odd_cycleGraph_odd` |
| $P$-Admissible Definition (`:497-499`) | `IsPAdmissible` |
| Lemma `lem_2_P` (`:501-505`) | `gamma_two_eq_card_sub_sSup_isPAdmissible` |
| Section 3 Identity (`:536`) | `vertexCoverNum_eq_iInf_gamma` |
| Lemma `lem:2` (`:531-533`) | `vNumber_minimalSymbolicPow_coverIdeal_linear_of_isBipartite`, `vNumber_minimalSymbolicPow_coverIdeal_linear_of_isBipartite_no_isolated` |
| Section 3 Question (`:547-548`) | `BipartiteOrdinaryPowerVNumberLinearQuestion` |
| Lemma `lem:3` (`:550-552`) | `vNumber_minimalSymbolicPow_coverIdeal_quasiLinear_of_not_isBipartite` |
| Non-vacuity witnesses | `pathGraph_four_witness`, `cycleGraph_five_witness` |

## Formalization Notes

Source: Thanh Vu, *V-numbers of symbolic powers of cover ideals of graphs*, `arXiv:2608.15268` (`vNumberSymbolic.tex`).

- **Standing boundary clarifications (Section 2.2 no-isolated-vertices convention)**:
  - **Path graphs (Corollary 2.7, `vNumber_minimalSymbolicPow_coverIdeal_pathGraph`)**: Explicitly assumes `2 ≤ n` and `1 ≤ t`, reflecting the standing assumption of no isolated vertices (`pathGraph 0` is empty and `pathGraph 1` is edgeless with `vNumber = ⊤`).
  - **Odd cycles (Corollary 2.10, `vNumber_minimalSymbolicPow_coverIdeal_odd_cycleGraph`)**: Explicitly assumes `1 ≤ m` and `1 ≤ t`, excluding the single-vertex edgeless `cycleGraph 1`.
  - **Bipartite global linearity (Lemma `lem:2`, `vNumber_minimalSymbolicPow_coverIdeal_linear_of_isBipartite`)**: Explicitly assumes `G ≠ ⊥` (with a `[Nonempty V]` + no-isolated-vertices variant `vNumber_minimalSymbolicPow_coverIdeal_linear_of_isBipartite_no_isolated`) and `1 ≤ t` (guarding `n = 2` where `n - 2 = 0` and `minimalSymbolicPow 0 = ⊤`).
- **Proof note on Lemma `lem:3` (`vNumberSymbolic.tex:563`, `vNumber_minimalSymbolicPow_coverIdeal_quasiLinear_of_not_isBipartite`)**: In the source proof, the upper bound $f_P(3) \le 2n - 3$ written via $(1, 2, 2, \dots, 2)$ actually evaluates to $2n - 1$, whereas setting $b_i = b_j = 1$ and $b_\ell = 2$ for $\ell \notin \{i, j\}$ gives the sharp bound $f_P(3) \le 2n - 2$, which still yields the exact stated threshold $t \ge 4n - 5$ using $f_P(3) \ge 2$ (and taking $Q_1$ minimizing $f_Q(3)$ among edges minimizing $\gamma_{2,Q}$).
