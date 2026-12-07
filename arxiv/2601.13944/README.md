# Gallai–Ramsey Numbers for $\ell$-Connected Graphs (`arXiv:2601.13944v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zhao Wang, Lanyanni Zhang, Meiqin Wei, and Mark Budden, *Gallai-Ramsey Numbers for $\ell$-Connected Graphs* (`arXiv:2601.13944v1`, submitted 2026-01-20), verified strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero external axioms or megatheorems, and zero conjecture axioms.

## Scope & Summary

Every sound definition, structural theorem, constructive example, upper bound, and exact parameter regime from the paper is proved in full inside `namespace Papers.arxiv_2601_13944`. In particular:

- **Section 1** proves Matula's Theorem 1.1, Thomason–Wagner's Theorem 1.2, and the rainbow-$K_{1,3}$-free structural classification Theorem 1.3, together with repairs for two local hypothesis omissions (`2 \le |E(H)|` in lines 114–115 and `IsExactEdgeLabeling` in Theorem 1.3).
- **Section 2** proves Theorem 2.1, Theorem 2.2, Theorem 2.3, Theorem 2.4, the $k=3$ bounds, and all valid parts of Theorem 2.5 and Theorem 2.6 (upper bounds, monotone-threshold lower bounds, `k \le 5` cases of Theorem 2.5, and `k = 5, \ell = 2` sharpness of Theorem 2.6).
- **Section 3** proves Theorem 3.1 for `k = 3`, all upper bounds, the monotone-threshold lower bound `2\ell \le n_0`, and the exact value `basicLowerBound k` for all `k \ge 4`.
- Four literal equality/lower-bound claims in Theorems 2.5, 2.6, and 3.1 fail under the paper's definition of `gr_k(G : \mathcal{H})` (and the lower-bound coloring on line 297 for Theorem 2.6 contains a rainbow `P_5` when `\ell \ge 3`); these literal claims are formally refuted under standard Lean axioms and omitted as positive universal statements below (see `## Formalization Notes`).

## Formalization Notes

All references cite `Gallai_Ramsey_Number_for_Connected_Graphs_5.tex` (`arXiv:2601.13944v1`). All counterexample, refutation, and non-vacuity proofs below are formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

Because `gr_k(G : \mathcal{H})` is defined as the **least** integer `n \ge 1` (admitting an exact `k`-coloring of `K_n`) at which every exact `k`-coloring of `K_n` contains a rainbow `G` or a monochromatic `H \in \mathcal{H}` (`Gallai_Ramsey_Number_for_Connected_Graphs_5.tex:108`), and exact `k`-colorings on small complete graphs (`K_{basicLowerBound k}` or `K_5`) can already force rainbow `K_{1,3}` or rainbow `P_5` unconditionally, four literal claims in Sections 2–3 do not hold as stated and are formally refuted alongside non-vacuity witnesses and amended statements.

### 1. Section 1, `Gallai_Ramsey_Number_for_Connected_Graphs_5.tex:114–115`: Comparison Between $\mathrm{gr}_k(G : \mathcal{H})$ and $\mathrm{R}_k(\mathcal{H})$

- **Source statement**: For any nonempty graph `G` and graph family `\mathcal{H}`, `Gallai_Ramsey_Number_for_Connected_Graphs_5.tex:114` asserts `\mathrm{gr}_k(G : \mathcal{H}) \le \mathrm{R}_k(\mathcal{H})` in general and `\mathrm{gr}_k(G : \mathcal{H}) = \mathrm{R}_k(\mathcal{H})` when `k < |E(G)|`.
- **Note**: `R_k(\mathcal{H})` does not require exact (surjective) `k`-colorings, whereas `gr_k(G : \mathcal{H})` ranges only over `n` admitting an exact `k`-coloring of `K_n` (necessitating `k \le \binom{n}{2}`). When `\mathcal{H}` contains graphs with only `1` edge (e.g., `\mathcal{H} = \{K_2\}`), `R_3(\{K_2\}) = 2`, whereas `K_2` admits no exact `3`-coloring, forcing `gr_3(P_5 : \{K_2\}) = 3 > 2`.
- **Formalization**: Refuted in `Papers.arxiv_2601_13944.gallaiRamseyNumber_gt_familyRamseyNumber_singleton_completeGraph_two` (`Defs.lean`). Amended in `gallaiRamseyNumber_le_familyRamseyNumber` and `gallaiRamseyNumber_eq_familyRamseyNumber_of_lt_card_edgeFinset` under the side condition `2 \le |E(H)|` for all `H \in \mathcal{H}`, which holds automatically for `\mathcal{F}^\ell` and `\mathcal{F}_n^\ell` (`\ell \ge 2`).

### 2. Section 1, Theorem 1.3 (`Gallai_Ramsey_Number_for_Connected_Graphs_5.tex:143–150`): Exactness in the Rainbow-$K_{1,3}$-Free Classification

- **Source statement**: Theorem 1.3 (`Gallai_Ramsey_Number_for_Connected_Graphs_5.tex:143`) states a trichotomy `(i)–(iii)` for any "`k`-edge-coloring of `K_n` that avoids a rainbow `K_{1,3}`", after defining a `k`-edge-coloring at `Gallai_Ramsey_Number_for_Connected_Graphs_5.tex:85` without surjectivity.
- **Note**: Viewing a `3`-color `G_1(4)` rainbow-triangle coloring of `K_4` as a non-exact `4`-edge-coloring leaves color `4` unused, avoids rainbow `K_{1,3}`, and satisfies none of `(i)` (`k \le 2` or `n \le 3`), `(ii)` (`k = 3`), or `(iii)` (color `4` has empty incident set, or after renumbering colors it still uses only `3` colors rather than an exact `4`-coloring).
- **Formalization**: Witnessed by `Papers.arxiv_2601_13944.exists_nonExact_rainbow_clawGraph_free_fin_four` (`RainbowStarStructure.lean`). Both the used-color form (`rainbow_clawGraph_free_structure`) and the exact-coloring form (`rainbow_clawGraph_free_exact_structure`) are proved.

### 3. Section 2, Theorem 2.5 (`Gallai_Ramsey_Number_for_Connected_Graphs_5.tex:262–289`): Non-Monotonicity Under Exact-Coloring Minimality for `k \ge 6`

- **Source statements**: For `\ell \ge 5`:
  - Case 1 (`Gallai_Ramsey_Number_for_Connected_Graphs_5.tex:263`, proof at `Gallai_Ramsey_Number_for_Connected_Graphs_5.tex:275`): `2\ell \le \mathrm{gr}_k(P_5 : \mathcal{F}^\ell)` for `4 \le k \le \lceil \ell/2 \rceil + 1`.
  - Case 2 (`Gallai_Ramsey_Number_for_Connected_Graphs_5.tex:266`, proof at `Gallai_Ramsey_Number_for_Connected_Graphs_5.tex:281`): `\mathrm{gr}_k(P_5 : \mathcal{F}^\ell) = \ell + 2` for `\lceil \ell/2 \rceil + 2 \le k \le \ell + 1`.
- **Note**: For `k \ge 6`, every exact `k`-edge-coloring of `K_5` (when `k = 6`, by Theorem 2.1) or `K_{\mathrm{basicLowerBound}\, k}` (when `k \ge 7`, since `\mathrm{basicLowerBound}\, k \le k - 1 < 2(k - 1)` excludes both Thomason–Wagner templates `(b)` and `(c)`) already contains a rainbow `P_5`. Hence `gr_6(P_5 : \mathcal{F}^\ell) = 5` and `gr_k(P_5 : \mathcal{F}^\ell) = \mathrm{basicLowerBound}\, k` for all `k \ge 7`, strictly below both `2\ell` (Case 1) and `\ell + 2` (Case 2) whenever `k \ge 6`. (Note also `Gallai_Ramsey_Number_for_Connected_Graphs_5.tex:284` and `Gallai_Ramsey_Number_for_Connected_Graphs_5.tex:288` write `2(k-2) \ge 2\ell` instead of `2(k-1) \ge 2\ell` in Case 3 and write `S \ge \dots` for `|S| \ge \dots`, and `Gallai_Ramsey_Number_for_Connected_Graphs_5.tex:260` adds "when `k \ge 4` and `\ell \ge 4`" although Theorem 2.5 assumes `\ell \ge 5`.)
- **Formalization**:
  - Case 1 disproof (`k = 6, \ell = 9` non-vacuity witness `Papers.arxiv_2601_13944.exists_thm25_case1_ge_six_witness`): `Papers.arxiv_2601_13944.not_thm25_case1_lower_literal` and `gallaiRamseyConnectivity_pathGraph_five_lt_two_mul_of_six_le` (`GallaiRamseyP5General.lean`). Valid literal Case 1 lower bound for `k \in \{4, 5\}`: `le_gallaiRamseyConnectivity_pathGraph_five_case1_of_le_five`; monotone-threshold lower bound `2\ell \le n_0`: `two_mul_le_of_forall_ge_rainbow_pathGraph_five_or_vertexConnected`.
  - Case 2 disproof (`k = 6, \ell = 5` non-vacuity witness `Papers.arxiv_2601_13944.exists_thm25_case2_ge_six_witness`): `Papers.arxiv_2601_13944.not_thm25_case2_literal` and `gallaiRamseyConnectivity_pathGraph_five_lt_add_two_of_six_le` (`GallaiRamseyP5General.lean`). Valid literal Case 2 equality at `k = 5`: `gallaiRamseyConnectivity_five_pathGraph_five_case2_eq`; monotone-threshold lower bound `\ell + 2 \le n_0`: `add_two_le_of_forall_ge_rainbow_pathGraph_five_or_vertexConnected`.

### 4. Section 2, Theorem 2.6 (`Gallai_Ramsey_Number_for_Connected_Graphs_5.tex:293–302`): Fixed-Order Equality and Line-297 Coloring

- **Source statement**: For `n \ge \ell + 3`, `2 \le \ell \le 2k - 4`, and `n \ge k \ge 5`, Theorem 2.6 (`Gallai_Ramsey_Number_for_Connected_Graphs_5.tex:293`, statement at `Gallai_Ramsey_Number_for_Connected_Graphs_5.tex:294`) states `\mathrm{gr}_k(P_5 : \mathcal{F}_n^\ell) = n + \ell - 1`, constructing a `k`-edge-coloring of `K_{n+\ell-2}` at `Gallai_Ramsey_Number_for_Connected_Graphs_5.tex:297` claimed to avoid rainbow `P_5` and monochromatic `\mathcal{F}_n^\ell`.
- **Note**:
  1. For `\ell \ge 3`, the coloring at `Gallai_Ramsey_Number_for_Connected_Graphs_5.tex:297` always contains the rainbow `P_5` path `u_1 v_1 u_2 u_3 v_2` with edge colors `2, 3, 1, 4` (`1, 2, 0, 3` in `0`-based indices).
  2. Furthermore, on `m = n + 1` vertices (and all `m \ge n + 1`), any rainbow-`P_5`-free exact `k`-coloring (`k \ge 5`) satisfies Thomason–Wagner `(b)` or `(c)`; both yield a monochromatic `\ell`-connected subgraph of order `n`, proving `\mathrm{gr}_k(P_5 : \mathcal{F}_n^\ell) \le n + 1 < n + \ell - 1` for every `\ell \ge 3` (including `k = 5, \ell = 3, n = 6`, where `gr_5 \le 7 < 8` even as a monotone threshold).
  3. For `k \ge 6` (including `\ell = 2`), `gr_6 \le 5` and `gr_k \le \mathrm{basicLowerBound}\, k < n + \ell - 1` as in Section 2 above. Only `(k, \ell) = (5, 2)` achieves `n + \ell - 1 = n + 1`.
- **Formalization**: Upper bound `\le n + \ell - 1`: `gallaiRamseyConnectivityOrder_pathGraph_five_le`; exactness for `k = 5, \ell = 2`: `gallaiRamseyConnectivityOrder_five_pathGraph_five_two`; disproofs and non-vacuity witness (`k = 5, \ell = 3, n = 6`): `Papers.arxiv_2601_13944.exists_thm26_hypothesis_witness`, `Papers.arxiv_2601_13944.not_thm26_literal`, `Papers.arxiv_2601_13944.not_thm26_monotone_threshold_eq_literal`, and `Papers.arxiv_2601_13944.thm26Line297Coloring_hasRainbowCopy_pathGraph_five` (`GallaiRamseyP5General.lean`).

### 5. Section 3, Theorem 3.1 (`Gallai_Ramsey_Number_for_Connected_Graphs_5.tex:313–334`): Case 2 Lower Bound for Rainbow `K_{1,3}`

- **Source statement**: For `\ell \ge 3` and `4 \le k \le \lceil \ell/2 \rceil + 1`, Case 2 (`Gallai_Ramsey_Number_for_Connected_Graphs_5.tex:314`, proof at `Gallai_Ramsey_Number_for_Connected_Graphs_5.tex:325`) states `2\ell \le \mathrm{gr}_k(K_{1,3} : \mathcal{F}^\ell)`.
- **Note**: Because `\mathrm{basicLowerBound}\, k < 2(k - 1)` for all `k \ge 4`, Theorem 1.3 forces every exact `k`-edge-coloring of `K_{\mathrm{basicLowerBound}\, k}` to contain a rainbow `K_{1,3}`, so `\mathrm{gr}_k(K_{1,3} : \mathcal{F}^\ell) = \mathrm{basicLowerBound}\, k < 2\ell` for every `(k, \ell)` in Case 2 (e.g., `gr_4(K_{1,3} : \mathcal{F}^5) = 4 < 10`). The `K_{2\ell-1}` coloring instead establishes `2\ell \le n_0` for the monotone threshold `n_0` valid for all `n \ge n_0`.
- **Formalization**: Disproof `Papers.arxiv_2601_13944.not_theorem_K13_case2_lower_literal`, standing-hypothesis non-vacuity witness `Papers.arxiv_2601_13944.exists_case2_hypothesis_witness`, exact formula `gallaiRamseyConnectivity_clawGraph_eq_basicLowerBound`, and monotone-threshold repair `two_mul_le_of_forall_ge_rainbow_or_vertexConnected` (`GallaiRamseyClaw.lean`).

### 6. Minor Proof Typographical Notes (Statements Unaffected)

- `Gallai_Ramsey_Number_for_Connected_Graphs_5.tex:228` (proof of Theorem 2.3): `1 + 8c` stands for `1 + 8k`.
- `Gallai_Ramsey_Number_for_Connected_Graphs_5.tex:253` (proof of Theorem 2.4): `\mathrm{gr}_6(P_5 : \mathcal{F}^3) \le 5` stands for `\mathrm{gr}_6(P_5 : \mathcal{F}^4) \le 5`.
- `Gallai_Ramsey_Number_for_Connected_Graphs_5.tex:320` (proof of Theorem 3.1, Case 1): the lower-bound construction on `K_{4(\ell-2)+2}` takes a two-color coloring of `K_{4(\ell-2)}` avoiding monochromatic `(\ell - 1)`-connected subgraphs (existing by Matula's two-color bound `R_2(\mathcal{F}^{\ell-1}) \ge 4(\ell - 2) + 1` from Theorem 1.1) and adds two vertices `v_1, v_2` joined by color `3` (with remaining edges at `v_1` in color `1` and at `v_2` in color `2`), yielding `4(\ell - 2) + 3 \le \mathrm{gr}_3(K_{1,3} : \mathcal{F}^\ell)` as stated (the proof also writes `\mathrm{gr}_k` in place of `\mathrm{gr}_3` at lines 320 and 322).

## Source & Attribution

- **Title**: *Gallai-Ramsey Numbers for $\ell$-Connected Graphs*
- **Author(s)**: Zhao Wang, Lanyanni Zhang, Meiqin Wei, Mark Budden
- **Copyright**: Copyright © 2026 Zhao Wang, Lanyanni Zhang, Meiqin Wei, Mark Budden (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.13944 (`arXiv:2601.13944v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- `Papers/arxiv_2601_13944.lean`: top-level umbrella importing all modules below.
- `Papers/arxiv_2601_13944/Defs.lean`: target graphs (`clawGraph`, `SimpleGraph.pathGraph 5`), exact edge-colorings, connectivity families (`vertexConnectedFamily`, `vertexConnectedOrderFamily`), Ramsey/Gallai–Ramsey invariants, Section 1 bounds + `\{K_2\}` counterexample, and coloring templates.
- `Papers/arxiv_2601_13944/MatulaConnectivity.lean`: Mader/Matula extremal edge bounds, Walecki lower-bound construction, and Theorem 1.1.
- `Papers/arxiv_2601_13944/ConnectivityAndK5.lean`: connectivity builders and obstructions, `connectivityRamseyNumber` bridges, and Theorem 2.1.
- `Papers/arxiv_2601_13944/RainbowStarStructure.lean`: Theorem 1.3, forward criteria, exact/used-color forms, and non-exact `K_4, k = 4` counterexample.
- `Papers/arxiv_2601_13944/GallaiRamseyClaw.lean`: Section 3 Theorem 3.1, `K_{2\ell-1}` construction, monotone repair, literal Case 2 disproof, and concrete benchmarks.
- `Papers/arxiv_2601_13944/RainbowP5Structure.lean`: forward rainbow-`P_5`-freeness of templates `(a)–(f)` and `|V| = 5` base case of Theorem 1.2.
- `Papers/arxiv_2601_13944/RainbowP5Induction.lean`: inductive proof of Theorem 1.2 and exact `k = 4`, `k \ge 5` specializations.
- `Papers/arxiv_2601_13944/RainbowP5Extraction.lean`: connectivity and fixed-order connectivity extraction lemmas for templates `(b)–(e)` and color-count bound `k \le n` for nearly monochromatic exact colorings.
- `Papers/arxiv_2601_13944/GallaiRamseyP5Small.lean`: Theorem 2.2, `gr_3(P_5 : \mathcal{F}^3) \in [13, 20]`, Theorem 2.3, `gr_3(P_5 : \mathcal{F}^4) \in [19, 30]`, and Theorem 2.4.
- `Papers/arxiv_2601_13944/GallaiRamseyP5General.lean`: `gr_3(P_5 : \mathcal{F}^\ell) \in [6\ell - 5, 10\ell - 10]`, line 291 inequality, exact `gr_6 = 5` and `gr_k = \mathrm{basicLowerBound}\, k` (`k \ge 7`), Theorem 2.5, and Theorem 2.6, together with formal disproofs and amended statements.
