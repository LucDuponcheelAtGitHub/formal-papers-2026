# Clean Handshake Sequences (`arXiv:2610.17602v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Clean handshake sequences*
- **Author(s)**: John Byrne, Colby Sherwood, Brian Wilmarth
- **Copyright**: Copyright © 2026 John Byrne, Colby Sherwood, Brian Wilmarth (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.17602 (`arXiv:2610.17602v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the mathematical definitions, lemmas, propositions, theorems, examples,
and open conjectures of John Byrne, Colby Sherwood, and Brian Wilmarth, *Clean handshake sequences*
(`arXiv:2610.17602v2`, compiled source `revised.tex`), inside
`namespace Papers.arxiv_2610_17602`.

**Refutation notice:** All sound definitions, lemmas, propositions, and main asymptotic/extremal
theorems of the paper are formalized and proved, while the necessity (`→`) directions of Theorem 5
(glove-optimal graphs, `revised.tex:275-281`, `arXiv:2610.17602v2`) do not hold for
$n = 4$ and $n = 5$ and are formally refuted under all standing hypotheses (see
**Formalization Notes** below).

## Formalization Notes

1. **Theorem 5 (glove-optimal graphs, `revised.tex:275-281`, proof `revised.tex:514-523`, `arXiv:2610.17602v2`) (Case 2):**
   The necessity (`→`) directions of both (a) and (b) do not hold under the stated hypotheses
   (no isolated vertices, $n$ even or $n$ odd), while the valid sufficiency (`←`) directions are
   proved in `Papers.arxiv_2610_17602.gloveNumber_eq_half_of_hasBalancedMatchingBipartition` and
   `Papers.arxiv_2610_17602.gloveNumber_eq_succ_half_of_hasApexBalancedMatchingBipartition`:
   - In Part (a) ($n = 4$ even, `revised.tex:278`), `Papers.arxiv_2610_17602.pawGraph` (triangle on
     $\{0, 1, 2\}$ plus pendant edge $\{0, 3\}$) has no isolated vertices and satisfies
     $\mathrm{gl}(\mathrm{pawGraph}) = 2 = n/2$ via the 4-handshake clean sequence
     `Papers.arxiv_2610_17602.pawWitness` using 2 gloves. Because vertex `0` has degree $3$, no
     balanced bipartition $(X, Y)$ with $|X| = |Y| = 2$ yields a cross-matching plus isolated
     vertices (`Papers.arxiv_2610_17602.not_hasBalancedMatchingBipartition_pawGraph`). At
     `revised.tex:520`, the proof of Case 1 assumes that covering $\{x, z\}$ before $\{x, y\}$
     forces $z$ to be the first endpoint of its matching edge $M_z$, overlooking that $z$ may
     contact the opposite side of $M_z$'s glove after its partner first touched the other side.
   - In Part (b) ($n = 5$ odd, `revised.tex:279`), `Papers.arxiv_2610_17602.k5MinusTwo` ($K_5$ minus
     edges $\{0, 3\}$ and $\{0, 4\}$) has no isolated vertices and satisfies
     $\mathrm{gl}(\mathrm{k5MinusTwo}) = 3 = (n+1)/2$ via the 8-handshake clean sequence
     `Papers.arxiv_2610_17602.k5MinusTwoWitness` using 3 gloves, while every vertex deletion
     leaves a 4-vertex graph with a degree-3 dominating vertex
     (`Papers.arxiv_2610_17602.not_hasApexBalancedMatchingBipartition_k5MinusTwo`).
   - Formal disproofs (`Papers.arxiv_2610_17602.not_gloveOptimalGraphs_even`,
     `Papers.arxiv_2610_17602.pawGraph_counterexample_even_optimal`,
     `Papers.arxiv_2610_17602.not_gloveOptimalGraphs_odd`,
     `Papers.arxiv_2610_17602.k5MinusTwo_counterexample_odd_optimal`) and non-vacuity
     (`Papers.arxiv_2610_17602.gloveOptimalGraphs_hypotheses_nonvacuous`) are proved under
     standard Lean axioms in `Papers/arxiv_2610_17602/GloveOptimal.lean`. All subsequent results
     in `revised.tex` are independent of these necessity directions and are formalized in full.

2. **Lemma 6 ($\mathrm{moc}(K_n) = n$, `revised.tex:447-452`, `arXiv:2610.17602v2`) (Case 1):**
   The statement $\mathrm{moc}(K_n) = n$ fails at the boundary $n = 1$ because $K_1$ has only an
   isolated vertex and no edges, giving $\mathrm{moc}(K_1) = 0 \ne 1$
   (`Papers.arxiv_2610_17602.moc_completeGraph_one`,
   `Papers.arxiv_2610_17602.moc_completeGraph_one_ne_one`). The sharp repair
   `Papers.arxiv_2610_17602.moc_completeGraph_eq_ite` (`if n = 1 then 0 else n`) and
   `Papers.arxiv_2610_17602.moc_completeGraph` (`n ≠ 1 → moc (completeGraph (Fin n)) = n`)
   are proved in `DeterministicBounds.lean` together with all downstream claims
   (`isMocStable_completeGraph`, `complete_graph`).

3. **Definition 1 (handshake sequence and glove number, `revised.tex:165` and `revised.tex:180-185`, `arXiv:2610.17602v2`) (Case 1):**
   Double-gloved handshakes write $a \ne b$ in $\overrightarrow{\mathcal G}^2$ rather than distinct
   physical gloves $\gamma(a) \ne \gamma(b)$. Allowing $b = \overline{a}$ makes the recursive
   updates at `revised.tex:182-184` mutually inconsistent
   (`Papers.arxiv_2610_17602.same_glove_double_equations_inconsistent`). Accordingly,
   `Papers.arxiv_2610_17602.Handshake.double` requires `hab : a.glove ≠ b.glove`
   (`Handshake.lean`).

4. **Proof-sketch completions:**
   In Lemma 1 (general upper bound $\mathrm{gl}(G) \le \mathrm{moc}(G)$, `revised.tex:297-312`), the explicit sequence lists
   only cross-edges between $K_s$ and the two copies of $K_t$; `gloveNumber_twoCliqueJoin_le`
   (`Moc.lean`) includes the intra-clique phases as well. In Lemma 9 ($\mathrm{moc}(G_{n,1/2}) = n - o(n)$ whp,
   `revised.tex:487`), $(1/2)^{t^2}$ for $t = \lceil \varepsilon n \rceil$ is bounded by
   $(1/2)^{\varepsilon^2 n^2}$ rather than $(1/2)^{\varepsilon n^2}$, and the union bound
   $4^n (1/2)^{\varepsilon^2 n^2} \to 0$ holds identically (`RandomGraph.lean`).

## Module Map

- `Papers/arxiv_2610_17602.lean` — Umbrella module re-exporting all 12 submodules.
- `Papers/arxiv_2610_17602/Handshake.lean` — Gloves, oriented glove sides (`+`/`-`), single- and
  double-gloved handshakes, contamination evolution (`stepContam`, `contamAfter`), cleanliness
  (`stepIsClean`, `IsCleanFrom`, `IsClean`), mirror symmetry (`Handshake.flip`), and the
  at-most-two-touched-vertices bound (`IsClean.ncard_touchedByGlove_le_two`).
- `Papers/arxiv_2610_17602/GloveNumber.lean` — Used gloves, sequence cost, valid handshake
  sequences (`IsHandshakeSeq`), glove number `gloveNumber` ($\mathrm{gl}(H)$), subgraph and
  embedding monotonicity, general lower bound $\lceil v(G)/2 \rceil \le \mathrm{gl}(G)$, and the
  explicit witnesses for $K_{2,2}$ (Figure 1 / `handshake.png`, Example 1) and $K_{1,3}$.
- `Papers/arxiv_2610_17602/Moc.lean` — Minimum order of covering by two cliques `moc`
  ($\mathrm{moc}(G)$), all equivalent characterizations (`moc_eq_sInf_equal_card`,
  `moc_eq_sInf_twoCliqueJoin`, `moc_eq_sub_maxComplBipartite`), the general upper bound
  `gloveNumber_le_moc` ($\mathrm{gl}(G) \le \mathrm{moc}(G)$), and `IsMocStable`.
- `Papers/arxiv_2610_17602/CrossMatching.lean` — Cross-matchings (`IsCrossMatching`), balanced
  and apex-balanced cross-matching bipartitions, the matched-cliques prism family `matchedCliques`
  ($\mathrm{gl}(\mathrm{matchedCliques}(p)) = p$), and the sufficiency (`←`) directions of
  Theorem 5(a) and (b).
- `Papers/arxiv_2610_17602/GloveOptimal.lean` — Even-optimal glove pairing lemma, formal
  counterexamples (`pawGraph`, `k5MinusTwo`) and negated universal refutations
  (`not_gloveOptimalGraphs_even`, `not_gloveOptimalGraphs_odd`) for Theorem 5, non-vacuity witness,
  and boundary/definition-repair witnesses.
- `Papers/arxiv_2610_17602/RegularExtremal.lean` — Conjecture definitions
  (`BalancedBipartiteGloveConjecture`, `CompleteGraphGloveConjecture`), small complete-graph
  values ($n \le 3$), extremal $d$-regular glove functions `mglNat` and `mgl` ($\mathrm{Mgl}(d)$),
  exact values $\mathrm{Mgl}(0) = 0$ and $\mathrm{Mgl}(1) = 1/2$, and the general upper bound
  $\mathrm{Mgl}(d) \le 1 - \frac{1}{d+2}$.
- `Papers/arxiv_2610_17602/ContamType.lean` — Contamination-type classification (`ContamType`,
  `ContamType.IsStable`, `pairContamType`, `handshakeContamType`), pre-step states `contamBefore`,
  subgraph cleanliness (`subseq_isClean_of_subgraph`), and double-counting bounds on high-touch
  vertices and single-gloved edges.
- `Papers/arxiv_2610_17602/DirectContam.lean` — Fresh-glove contact (`GetsFreshSide`,
  `GetsFreshGlove`), direct contamination (`SideContamDirectly`, `ReceivesDirectly`), the
  reordering lemma (`exists_clean_seq_direct_sameSingle`), and quantitative upper bounds on
  `(α, α)` handshakes (`count_sameSingle_le`) and unstable handshakes (`count_unstable_double_le`).
- `Papers/arxiv_2610_17602/Stability.lean` — Quantitative induced-subgraph reduction to `moc`
  (`exists_induced_subgraph_moc_le_gloveNumber`), the main asymptotic theorem for `moc`-stable
  sequences (`generalization`, Theorem 1), and the non-$\mathrm{moc}$-stable prism counterexample
  (`moc_matchedCliques`, `not_isMocStable_matchedCliques`).
- `Papers/arxiv_2610_17602/DeterministicBounds.lean` — Exact `moc` formulas, `moc`-stability, and
  explicit upper bounds for $K_{n,n}$ (`moc_completeBipartiteGraph`,
  `isMocStable_completeBipartiteGraph`, `gloveNumber_completeBipartiteGraph_le`) and $K_n$
  (`moc_completeGraph_eq_ite`, `moc_completeGraph`, `isMocStable_completeGraph`,
  `gloveNumber_completeGraph_le`, `gloveNumber_completeGraph_four`).
- `Papers/arxiv_2610_17602/RandomGraph.lean` — Gilbert–Erdős–Rényi random graph $G(n, 1/2)$
  (`halfProb`), absence of isolated vertices with high probability, $\mathrm{moc}(G_{n,1/2}) =
  n - o(n)$ whp, weak $\mathrm{moc}$-stability whp (`weak_moc_stability_binomialRandom_half`),
  and diagonalization from $\varepsilon$-quantified whp bounds to a single $o(n)$ error term.
- `Papers/arxiv_2610_17602/AsymptoticBounds.lean` — Main asymptotic theorems for $K_{n,n}$
  (`balanced_complete_bipartite`), $K_n$ (`complete_graph`), and $G_{n, 1/2}$ (`random_graph`),
  plus the exact extremal density $\mathrm{Mgl}(2) = 1/2$ (`mgl_two`).

## Formalized Results & Source Correspondence

| Source Item (`revised.tex`) | Lean Declaration (`Papers.arxiv_2610_17602.*`) | Module | Status |
| --- | --- | --- | --- |
| Definition 1 (handshake sequence & glove number, lines 152–196) | `Handshake`, `stepContam`, `stepIsClean`, `IsClean`, `gloveNumber` | `Handshake.lean`, `GloveNumber.lean` | Proved (with `a.glove ≠ b.glove` repair; Case 1) |
| Figure 1 (`handshake.png`) & Example 1 (lines 135–140, 198–212) | `k22Witness`, `k22Witness_isClean`, `k22Witness_trace`, `gloveNumber_completeBipartite_two_two` | `GloveNumber.lean` | Proved |
| Remark 1 (mirror symmetry, lines 214–216) | `Handshake.flip`, `stepContam_flip`, `isClean_flip` | `Handshake.lean` | Proved |
| Historical remark ($\mathrm{gl}(K_{1,3}) \le 2$, line 222) | `gloveNumber_completeBipartite_one_three` | `GloveNumber.lean` | Proved |
| Equations (1) & (2) ($\mathrm{moc}$ equivalences, lines 230–241) | `moc`, `moc_eq_sInf_equal_card`, `moc_eq_sInf_twoCliqueJoin`, `moc_eq_sub_maxComplBipartite` | `Moc.lean` | Proved |
| $\mathrm{moc}$-stability definition (line 243) | `IsMocStable` | `Moc.lean` | Proved |
| Theorem 1 ($\mathrm{moc}$-stability theorem, lines 244–247, 399–403) | `generalization`, `isLittleO_moc_sub_gloveNumber_of_isMocStable` | `Stability.lean` | Proved |
| Prism non-example (line 248) | `matchedCliques`, `gloveNumber_matchedCliques`, `moc_matchedCliques`, `not_isMocStable_matchedCliques` | `CrossMatching.lean`, `Stability.lean` | Proved |
| Theorem 2 ($K_{n,n}$ asymptotic bound, lines 252–255, 405–441) | `balanced_complete_bipartite` | `AsymptoticBounds.lean` | Proved |
| Theorem 3 ($K_n$ asymptotic bound, lines 259–262, 443–473) | `complete_graph` | `AsymptoticBounds.lean` | Proved |
| Theorem 4 ($G_{n,1/2}$ asymptotic bound, lines 268–271, 510–512) | `random_graph` | `AsymptoticBounds.lean` | Proved |
| Theorem 5 (glove-optimal graphs, `←` directions, lines 275–281, 524–534) | `gloveNumber_eq_half_of_hasBalancedMatchingBipartition`, `gloveNumber_eq_succ_half_of_hasApexBalancedMatchingBipartition` | `CrossMatching.lean` | Proved |
| Theorem 5 (glove-optimal graphs, `→` directions, lines 275–281, 514–523) | `not_gloveOptimalGraphs_even`, `not_gloveOptimalGraphs_odd`, `gloveOptimalGraphs_hypotheses_nonvacuous` | `GloveOptimal.lean` | **Refuted (Case 2)** |
| Lemma 1 ($\mathrm{gl}(G) \le \mathrm{moc}(G)$, lines 289–313) | `gloveNumber_le_moc` | `Moc.lean` | Proved |
| Lemma 2 (cleanness preserved by subgraphs, lines 342–344) | `subseq_isClean_of_subgraph` | `ContamType.lean` | Proved |
| Lemma 3 (direct contamination in $(\alpha,\alpha)$, lines 354–376) | `exists_clean_seq_direct_sameSingle` | `DirectContam.lean` | Proved |
| Lemma 4 (few $(\alpha,\alpha)$ handshakes, lines 378–385) | `count_sameSingle_le` | `DirectContam.lean` | Proved |
| Lemma 5 (few unstable handshakes, lines 387–397) | `count_unstable_double_le` | `DirectContam.lean` | Proved |
| Proposition 1 ($\mathrm{moc}(K_{n,n}) = \lceil 3n/2 \rceil$, lines 411–417) | `moc_completeBipartiteGraph` | `DeterministicBounds.lean` | Proved |
| Proposition 2 ($K_{n,n}$ is $\mathrm{moc}$-stable, lines 419–425) | `isMocStable_completeBipartiteGraph` | `DeterministicBounds.lean` | Proved |
| Lemma 6 ($\mathrm{moc}(K_n) = n$, lines 447–452) | `moc_completeGraph` ($n \ne 1$), `moc_completeGraph_eq_ite`, `moc_completeGraph_one` | `DeterministicBounds.lean`, `GloveOptimal.lean` | Repaired at $n = 1$ (Case 1) |
| Lemma 7 ($K_n$ is $\mathrm{moc}$-stable, lines 454–461) | `isMocStable_completeGraph` | `DeterministicBounds.lean` | Proved |
| Lemma 8 (isolated vertices of $G_{n,1/2}$, lines 477–481) | `tendsto_noIsolated_binomialRandom_half` | `RandomGraph.lean` | Proved |
| Lemma 9 ($\mathrm{moc}(G_{n,1/2}) = n - o(n)$, lines 483–491) | `tendsto_moc_binomialRandom_half_eps`, `tendsto_moc_binomialRandom_half_isLittleO` | `RandomGraph.lean` | Proved |
| Lemma 10 (weak $\mathrm{moc}$-stability of $G_{n,1/2}$, lines 495–508) | `weak_moc_stability_binomialRandom_half` | `RandomGraph.lean` | Proved |
| Conjectures 1 & 2 (lines 540–548) | `BalancedBipartiteGloveConjecture`, `CompleteGraphGloveConjecture` | `RegularExtremal.lean` | Stated as `Prop` |
| $\mathrm{Mgl}(1) = \mathrm{Mgl}(2) = 1/2$ (line 554) | `mgl_one`, `mgl_two` | `RegularExtremal.lean`, `AsymptoticBounds.lean` | Proved |
| Proposition 3 ($\mathrm{Mgl}(d) \le 1 - \frac{1}{d+2}$, lines 555–560) | `mgl_le_one_sub_inv` | `RegularExtremal.lean` | Proved |
