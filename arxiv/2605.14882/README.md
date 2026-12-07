# Perturbation of the Largest Matching Root of Hypergraphs (`arXiv:2605.14882v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Perturbation of the largest matching root of hypergraphs*
- **Author(s)**: Jiang-Chao Wan, Yi Wang
- **Copyright**: Copyright © 2026 Jiang-Chao Wan, Yi Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.14882 (`arXiv:2605.14882v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory formalizes Jiang-Chao Wan and Yi Wang, *Perturbation of the largest matching root of
hypergraphs* (`arXiv:2605.14882v1`, compiled source
`MatchingII-pert20260514.tex`), in Lean 4 on the canonical
hypergraph carrier `Hypergraph` (`PaperLib.Combinatorics.Hypergraph.Metric`).

Every compiled definition, observation, remark, lemma, theorem, and corollary in the paper —
including the cited background results (Theorem 1.2, Lemma 2.1, Theorem 2.2, Theorem 2.4,
Lemma 3.3, and Corollary 4.3) — is proved from scratch in `namespace Papers.arxiv_2605_14882`
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no external
axioms or megatheorems.

## Formalization Notes

### Missing partner-edge guard in strict shifting (`Theorem 1.4`, `Corollary 1.6`, `Theorem 3.7`)

- **Compiled locations (`arXiv:2605.14882v1`, `MatchingII-pert20260514.tex`)**:
  - Theorem 1.4 (`moreover` clause), lines 717–725.
  - Pre-corollary claim and Corollary 1.6, lines 808 and 823–834.
  - Theorem 3.7 (`moreover` clause), line 1277, and its proof step
    at line 1296 claiming $\mathbb{S}_{uv}(\mathcal{H} \setminus e) = \mathbb{S}_{uv}(\mathcal{H}) \setminus e$
    for any $e \in E_{\mathcal{H}}(u) \setminus E_{\mathcal{H}}(v)$.
- **Mathematical note**:
  1. In the proof of Theorem 3.7 (`MatchingII-pert20260514.tex:1296`), given
     $e \in E_{\mathcal{H}}(u) \setminus E_{\mathcal{H}}(v)$, the partner edge
     $e^* = (e \setminus \{u\}) \cup \{v\}$ may already belong to $E(\mathcal{H})$. When
     $e^* \in E(\mathcal{H})$, we have $\mathbb{S}_{uv}(e^*) = e^*$ inside $\mathcal{H}$
     (since $e = (e^* \setminus \{v\}) \cup \{u\} \in E(\mathcal{H})$ blocks shifting $e^*$),
     whereas deleting $e$ first removes that obstruction so that
     $\mathbb{S}_{uv}^{\mathcal{H} \setminus e}(e^*) = e \in E(\mathbb{S}_{uv}(\mathcal{H} \setminus e))$,
     while $e \notin E(\mathbb{S}_{uv}(\mathcal{H}) \setminus e)$. Thus
     $\mathbb{S}_{uv}(\mathcal{H} \setminus e) \ne \mathbb{S}_{uv}(\mathcal{H}) \setminus e$
     whenever $(e \setminus \{u\}) \cup \{v\} \in E(\mathcal{H})$.
  2. Consequently, the literal `moreover` clauses of Theorem 3.7 (`line 1277`) and Theorem 1.4
     (`lines 723–725`) — and likewise Corollary 1.6 (`lines 823–834`, which additionally writes
     $\mathbb{S}_{uv}(f) \notin E_{\mathcal{H}}(u)$ instead of $\mathbb{S}_{uv}(f) \notin E(\mathcal{H})$,
     and even with the stronger condition $\mathbb{S}_{uv}(f) \notin E(\mathcal{H})$) — require
     excluding the partner edge $(e \setminus \{u\}) \cup \{v\} \in E(\mathcal{H})$.
  3. The non-strict inequalities $\mathcal{H} \preccurlyeq \mathbb{S}_{uv}(\mathcal{H})$
     (Theorem 3.7) and $\lambda(\mathcal{H}) \le \lambda(\mathbb{S}_{uv}(\mathcal{H}))$
     (Theorem 1.4) **hold unconditionally** without any extra hypothesis, because whenever
     $\mathbb{S}_{uv}(\mathcal{H}) \not\simeq \mathcal{H}$, one can always select an unmatched
     edge $e \in E_{\mathcal{H}}(u) \setminus E_{\mathcal{H}}(v)$ satisfying
     $(e \setminus \{u\}) \cup \{v\} \notin E(\mathcal{H})$
     (`Papers.arxiv_2605_14882.not_iso_shiftHypergraph_of_exists_unmatched_edges` /
     `Papers.arxiv_2605_14882.exists_unmatched_incEdge_of_not_iso_shiftHypergraph` in
     `Shifting.lean`).
- **Formalized counterexample (`Papers/arxiv_2605_14882/ShiftingCounterexample.lean`)**:
  Let `H = shiftCounterexample` be the connected `3`-graph on `Fin 7` with vertex set `Fin 7`,
  chosen vertices `u = 0`, `v = 1`, and `5` edges
  `{0, 3, 4}`, `{1, 3, 4}`, `{0, 5, 6}`, `{1, 2, 5}`, `{0, 1, 2}`,
  with witness edges `e = {0, 3, 4} ∈ E_H(0) \ E_H(1)` and `f = {1, 2, 5} ∈ E_H(1) \ E_H(0)`:
  - `H` is a connected `3`-graph (`isKGraph_shiftCounterexample`, `isConnected_shiftCounterexample`),
    `𝕊_{01}(H)` is not isomorphic to `H` (`not_iso_shift_shiftCounterexample`),
    `e ∩ f = ∅` and `𝕊_{01}(f) = {0, 2, 5} ∉ E(H)` (`shiftCounterexample_disjoint`,
    `shiftCounterexample_shift_f_notMem`), and `𝕊_{01}(H) - e` is a proper spanning subhypergraph
    of `H - e` (`shiftCounterexample_deleteEdgeVerts_proper`).
  - Yet `μ(H, x) = μ(𝕊_{01}(H), x) = x^7 - 5x^4 + 2x` and hence `λ(𝕊_{01}(H)) = λ(H)`
    (`matchingPoly_shiftCounterexample`, `matchingPoly_shift_shiftCounterexample`,
    `largestMatchingRoot_shift_shiftCounterexample`).
  - Public refutation theorems under standard Lean axioms:
    `Papers.arxiv_2605_14882.not_literal_eq_shift_deleteEdge` (`line 1296`),
    `Papers.arxiv_2605_14882.not_literal_thm_3_7_moreover` (Theorem 3.7 `moreover`, `line 1277`),
    `Papers.arxiv_2605_14882.not_literal_thm_1_4_moreover` (Theorem 1.4 `moreover`, `lines 723–725`),
    `Papers.arxiv_2605_14882.not_literal_cor_1_6`, and
    `Papers.arxiv_2605_14882.not_literal_cor_1_6_strong` (Corollary 1.6, `lines 823–834`).
- **Sharp repair and downstream preservation (`Papers/arxiv_2605_14882/Shifting.lean`)**:
  - Adding the partner-edge guard `(e \ {u}) ∪ {v} ∉ E(H)` restores the exact deletion identity
    `𝕊_{uv}(H \ e) = 𝕊_{uv}(H) \ e` (`shiftHypergraph_deleteEdge`), the strict polynomial
    ordering `matchingLt k H (shiftHypergraph H u v)` (`matchingLt_shiftHypergraph`, Theorem 3.7
    `moreover`), and the strict root inequality
    `largestMatchingRoot k H < largestMatchingRoot k (shiftHypergraph H u v)`
    (`largestMatchingRoot_lt_shiftHypergraph`, Theorem 1.4 `moreover`).
  - For Corollary 1.6 (`largestMatchingRoot_lt_shiftHypergraph_of_disjoint_edges`), adding both
    `(e \ {u}) ∪ {v} ∉ E(H)` and `(f \ {v}) ∪ {u} ∉ E(H)` (equivalently `𝕊_{uv}(f) ∉ E(H)`)
    yields `λ(H) < λ(𝕊_{uv}(H))`.
  - Every downstream application in Remark 1.5(a), Theorem 1.2 (`kelmans_largestMatchingRoot_lt`),
    Section 4 (Lemmas 4.1–4.4, Theorems 4.5, 4.6, 4.9, and Theorem 1.1), and Section 5
    (Theorem 5.1) satisfies these partner-edge guards automatically and holds verbatim as stated.

### Non-empty subhypergraph guard in Lemma 3.3 (`WalkTreeSpectrum.lean`)

- **Compiled location (`arXiv:2605.14882v1`, `MatchingII-pert20260514.tex`)**:
  Lemma 3.3, lines 1147–1152.
- **Mathematical note**:
  In standard hypergraph theory, every hypergraph and subhypergraph is implicitly assumed to have a
  non-empty vertex set (`V(G) ≠ ∅`). On the canonical carrier `Hypergraph V` (`PaperLib`), the
  empty hypergraph `⊥` (`V(⊥) = ∅`, `E(⊥) = ∅`) is a subhypergraph of the isolated-vertex
  connected `k`-graph `H = trivialOn {()}` (`V(H) = {()}`, `E(H) = ∅`), and both satisfy
  `λ(⊥) = sSup ∅ = 0 = λ(H)` while `⊥ ≠ H`
  (`Papers.arxiv_2605_14882.not_literal_lemma_3_3_unguarded` in
  `Papers/arxiv_2605_14882/WalkTreeSpectrum.lean`).
- **Sharp guard (`Papers/arxiv_2605_14882/WalkTreeSpectrum.lean`)**:
  `IsConnected.largestMatchingRoot_eq_iff_of_isSubhypergraph` adds the sharp non-degeneracy
  hypothesis `V(G).Nonempty ∨ E(H).Nonempty` (weaker than `V(G).Nonempty`, since `E(H).Nonempty`
  already ensures `0 < λ(H)`). All downstream applications satisfy `E(H).Nonempty` or
  `V(G).Nonempty`.

## Module Map

This formalization comprises 25 Lean 4 modules under
[`Papers/arxiv_2605_14882/`](Papers/arxiv_2605_14882/):

| Module | Contents & Source Correspondence |
| :--- | :--- |
| `Defs.lean` | Uniform `k`-graphs, matchings, matching polynomial `μ(H, x)`, largest matching root `λ(H)`, Lemma 2.1, `(u, v)`-shifting `𝕊_{uv}(H)` (Definition 1.3), and coalescence `H₁(u) * H₂(v)` / multi-coalescence |
| `SpectralEdgeMove.lean` | Adjacency tensor form, hypergraph spectral radius `ρ(H)`, Perron eigenvector, and Theorem 2.2 (Li–Shao–Qi edge-moving theorem) |
| `BergeCycles.lean` | Berge paths and unrooted Berge cycles `BergeCycle H`, `k`-cacti (`IsKCactus`), and linear `k`-cacti (`IsLinearKCactus`) |
| `CactusCycles.lean` | Observation 2.6, cycle disjointness and `cycleCount` |
| `CactusStructure.lean` | Lemma 2.7, cycle-branch decomposition `branchAt` |
| `HypertreeBasics.lean` | `k`-trees (`IsKTree`), connectivity, edge/vertex counts, and leaf structure |
| `HypertreeDecomp.lean` | Rooted hypertree decompositions and child subtrees (`childTree`) |
| `GraphPower.lean` | `k`-th power `graphPower k G` (`G^{(k)}`), isomorphism functoriality, and Lemma 4.8 |
| `GraphPowerCycles.lean` | Cycle bijection under `graphPower` and characterization of `k`-th powers via degree-one vertices |
| `HypertreeSpectrum.lean` | Equivalence `λ(T) = ρ(T)` on `k`-trees, simplicity of `λ(T)`, and strict subgraph monotonicity on `k`-trees |
| `StarAndPendant.lean` | `k`-stars `kStar k m` (`𝒮_m^{(k)}`), pendant edges (`IsPendantEdge`), and degree invariance under isomorphism |
| `ExtremalCactusModels.lean` | Extremal `k`-cactus `extCactus k m t` (`ℋ_{m,t}^{(k)}`, Figure 1) and its structural characterization (`iso_extCactus_of_prop`) |
| `ExtremalLinearModels.lean` | Extremal linear `k`-cactus `extLinearCactus k m t` (`ℒ_{m,t}^{(k)}`, Figure 1), power isomorphism `ℒ_{m,t}^{(k)} ≃ (ℒ_{m,t}^{(2)})^{(k)}`, and characterization (`iso_extLinearCactus_two_of_prop`) |
| `SmallCacti.lean` | Feasibility bounds `2t ≤ m` / `3t ≤ m`, `m ∈ {1, 2}` and `(3, 1)` classifications, non-extremal model `pendantTwoCycle k` (`𝒢`), and explicit `(3, 1)` matching roots |
| `ShiftingCounterexample.lean` | Remark 1.5(b) (`remark15G`, `remark15Family`) and the `Fin 7` counterexample refuting literal Theorem 1.4 `moreover`, Corollary 1.6, Theorem 3.7 `moreover`, and the unguarded deletion identity |
| `WalkTree.lean` | Definition 2.3 (`k`-walk-tree `walkTree`) and child-tree isomorphism |
| `WalkTreeSpectrum.lean` | Theorem 2.4 (`λ(H) = ρ(T(H, u))` and simplicity of `λ(H)`) and Lemma 3.3 |
| `CoalesceMonotonicity.lean` | Lemma 2.5 (moving connected `k`-graphs across a `k`-tree strictly increases `λ`) |
| `Shifting.lean` | Matching-polynomial order `≼` / `≺` (Definition 3.1); Lemma 3.2, Lemma 3.4, Corollary 3.5, Lemma 3.6, Theorem 3.7, Theorem 1.4, repaired Corollary 1.6, Remark 1.5(a), and Theorem 1.2 |
| `CactusShift.lean` | Pendant `k`-trees, maximal pendant `k`-tree decomposition, coalescence preservation of `k`-cacti, and Remark 4.7 (shifting a linear `3`-cycle for `k ≥ 3` vs `k = 2`) |
| `MaxPendantEdges.lean` | Complete `k`-graphs `completeKGraph`, extremal model `completeKGraphStar` (`𝒦_{n,p}^{(k)}`), and Theorem 5.1 |
| `CactusCycleShift.lean` | Cycle-shortening and hub-concentration shifts for `k`-cacti (`ℓ ≥ 4`, `ℓ = 3`, `ℓ = 2`) and linear `2`-cacti (`ℓ = 3`) |
| `PendantTrees.lean` | Section 4.1: Lemma 4.1, Lemma 4.2, and Corollary 4.3 |
| `CactusStructural.lean` | Maximality predicates `IsMaxKCactus` / `IsMaxLinearKCactus`, Lemma 4.4, and Theorem 4.5 |
| `ExtremalCacti.lean` | Theorem 4.6, Theorem 4.9, and the main Theorem 1.1 (parts (a), (b), and (c)) |

## Key Theorem Index

All declarations live in `namespace Papers.arxiv_2605_14882`:

- **Theorem 1.1(a)** (`ExtremalCacti.lean`):
  `largestMatchingRoot_le_extCactus`, `largestMatchingRoot_eq_extCactus_iff`, `isMaxKCactus_iff_iso_extCactus`
- **Theorem 1.1(b)** (`ExtremalCacti.lean`):
  `largestMatchingRoot_le_extCactus_three_one`, `largestMatchingRoot_eq_extCactus_three_one_iff`,
  `isMaxKCactus_three_one_iff`, `isMaxKCactus_extCactus_three_one`, `isMaxKCactus_extLinearCactus_three_one`
- **Theorem 1.1(c)** (`ExtremalCacti.lean`):
  `largestMatchingRoot_le_extLinearCactus`, `largestMatchingRoot_eq_extLinearCactus_iff`,
  `isMaxLinearKCactus_iff_iso_extLinearCactus`
- **Theorem 1.2 & Remark 1.5(a)** (`Shifting.lean`):
  `kelmans_largestMatchingRoot_lt`, `kelmans_largestMatchingRoot_eq_iff`
- **Theorem 1.4** (`Shifting.lean`):
  `largestMatchingRoot_le_shiftHypergraph`, `largestMatchingRoot_lt_shiftHypergraph` (with partner-edge guard; see `## Formalization Notes`)
- **Remark 1.5(b)** (`ShiftingCounterexample.lean`):
  `remark_1_5_b_family`, `not_iso_shift_remark15G`, `largestMatchingRoot_shift_remark15G`
- **Corollary 1.6** (`Shifting.lean`):
  `largestMatchingRoot_lt_shiftHypergraph_of_disjoint_edges` (repaired; see `## Formalization Notes`)
- **Theorem 2.2** (`SpectralEdgeMove.lean`), **Theorem 2.4** (`WalkTreeSpectrum.lean`), **Lemma 2.5** (`CoalesceMonotonicity.lean`), **Observation 2.6** (`CactusCycles.lean`), **Lemma 2.7** (`CactusStructure.lean`)
- **Theorem 3.7** (`Shifting.lean`):
  `matchingLe_shiftHypergraph`, `matchingLt_shiftHypergraph` (with partner-edge guard; see `## Formalization Notes`)
- **Lemmas 4.1–4.2 & Corollary 4.3** (`PendantTrees.lean`), **Lemma 4.4 & Theorem 4.5** (`CactusStructural.lean`), **Theorem 4.6 & Theorem 4.9** (`ExtremalCacti.lean`), **Remark 4.7** (`CactusShift.lean`), **Lemma 4.8** (`GraphPower.lean`)
- **Theorem 5.1** (`MaxPendantEdges.lean`):
  `largestMatchingRoot_le_completeKGraphStar`, `largestMatchingRoot_eq_completeKGraphStar_iff`
