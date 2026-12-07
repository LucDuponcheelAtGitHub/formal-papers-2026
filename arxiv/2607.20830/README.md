# An Improved Linear Extractable Sketch Data Structure for Flow Count Statistics

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Patthadon Tantiameorn, Grittin Nuntasombat, and Jittat Fakcharoenphol,
*An Improved Linear Extractable Sketch Data Structure for Flow Count Statistics*
(`arXiv:2607.20830`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *An Improved Linear Extractable Sketch Data Structure for Flow Count Statistics*
- **Author(s)**: Patthadon Tantiameorn, Grittin Nuntasombat, Jittat Fakcharoenphol
- **Copyright**: Copyright © 2026 Patthadon Tantiameorn, Grittin Nuntasombat, Jittat Fakcharoenphol (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.20830 (`arXiv:2607.20830v1`); DOI: https://doi.org/10.1109/ICSEC67360.2025.11298010
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, algorithms, correctness proofs,
solvability-probability analyses, and running-time bounds in Sections 2, 3, and 4 of
`arXiv:2607.20830` (`main.tex`):

- **Section 2 & 2.1 (`Sketch.lean`)**: Flow multisets and `ZMod p`-valued flow-count maps,
  `FermatSketch` linearity, bucket purity, and flow recovery via Fermat's Little Theorem.
- **Section 3 & 4.1 (`Sketch.lean`, `Extraction.lean`)**: The illustrative two-flow example,
  the improved `k`-slot sketch `FlowSketch`, full `ZMod p`-linearity (including stream
  differences such as $S_A - (S_B + S_C + S_D)$ and flow removal), bucket linear systems
  $M \mathbf{c} = \mathbf{b}$ and $M \mathbf{y} = \mathbf{b}'$, Algorithm 1 (`extractBucket`)
  over the $L^{k^2}$-element candidate-matrix space, peeling progress, and exact recovery on
  pure buckets.
- **Section 4.2 (`SolvabilityCounterexamples.lean`, `SolvabilityRepair.lean`, `SymbolicSolvability.lean`)**: Both the
  literal fixed-sets probability model and the random-sets probability model for $M$, counterexamples
  clarifying two hypotheses in the Section 4.2 solvability Lemma (see `## Formalization Notes`
  below), the sharp repaired solvability lower bound for all $k > 1$, and unconditional
  assumption-free bounds for $k = 2$, $k = 3$, and general $k$ via a multilinear
  without-replacement Schwartz–Zippel lemma.
- **Section 4.3 (`Extraction.lean`)**: Operation-count bounds $O(dk)$ for `addFlow`,
  $O(k^3 L^{k^2})$ for `extractBucket`, $O(k^3 L^{k^2} N)$ for $N$ calls, and the affected-bucket
  worklist invariant $N \le (1 + kd)md$ ($O(md)$ for fixed $k, d$).
- **Section 5**: Empirical simulation plots and benchmark measurements (not formalized).

## Modules and Main Declarations

| Source section (`main.tex`) | Module | Key declarations (`Papers.arxiv_2607_20830.*`) |
| :--- | :--- | :--- |
| Section 2.1 (FermatSketch) | `Sketch.lean` | `FermatSketch`, `FermatSketch.ofCounts`, `FermatSketch.pure_bucket_equations`, `FermatSketch.pure_bucket_recover` |
| Section 3 (2-flow example & `k`-slot sketch) | `Sketch.lean` | `twoFlow_example_recovery`, `FlowSketch`, `FlowSketch.ofCounts`, `FlowSketch.bucket_linear_systems`, `FlowSketch.bucket_linear_systems_recovery`, `FlowSketch.bucket_recovery_nonvacuity` |
| Section 3 (Algorithm 1) | `Extraction.lean` | `candidateMatrices`, `card_candidateMatrices`, `solveCandidate`, `verifyCandidate`, `extractBucket`, `extractBucket_complete_pure`, `removeExtracted_true_peel` |
| Section 4.1 (Linearity) | `Sketch.lean` | `FlowSketch.addFlow_addFlow_same`, `FlowSketch.addFlow_neg_cancel`, `FlowSketch.ofMultiset_linear_comb`, `FlowSketch.interconnect_difference` |
| Section 4.2 (Clarifying counterexamples) | `SolvabilityCounterexamples.lean` | `ValidCoeffSets`, `fixedSetsPMF`, `randomSetsPMF`, `HasAffineColDep`, `fixedSets_lemma_counterexample`, `fixedSets_lemma_counterexample_p37`, `k3_L3_twoConstRows_counterexample` |
| Section 4.2 (Repaired bounds & `k = 2`) | `SolvabilityRepair.lean` | `card_embedding_filter_le_of_adaptive_unique`, `card_hasEqualCols_mul_pow_le`, `randomSets_fullRank_prob_ge`, `randomSets_fullRank_prob_ge_paper_bound`, `randomSets_fullRank_prob_ge_k2` |
| Section 4.2 (Symbolic & unconditional `k = 3`) | `SymbolicSolvability.lean` | `card_embedding_multilinear_zero_le`, `symbolicDet`, `eval_symbolicDet`, `randomSets_fullRank_prob_ge_symbolic`, `HasTwoConstRows`, `randomSets_fullRank_prob_ge_k3`, `randomSets_repair_nonvacuity` |
| Section 4.3 (Running time) | `Extraction.lean` | `addFlowOps_isBigO`, `extractBucketOps_le`, `extractBucketOps_isBigO`, `totalExtractOps_isBigO`, `worklist_calls_bound`, `worklist_calls_le_linear_md` |

## Formalization Notes

1. **Random-sets hypothesis in the Section 4.2 solvability Lemma (`main.tex:299`, `main.tex:306–309`, `main.tex:339`, `arXiv:2607.20830`)**:
   In Section 4.2, `main.tex:299` describes $P_1, \ldots, P_k$ as disjoint $L$-element subsets of
   $\mathbb{Z}_p \setminus \{0\}$ and draws each row-$i$ entry uniformly from $P_i$, while the
   proof step at `main.tex:339` uses that the unrevealed entry $C_i[k]$ is chosen from a pool of
   at least $p - 1 - (k^2 - 1) = p - k^2$ values. For fixed arbitrary disjoint sets $P_1, \ldots, P_k$,
   the bound $1 - \binom{k}{2}/L^k - 2^k/(p - k^2)$ does not hold in general even at $k = 2$,
   $L = 2$ (where the Section 4.2 Assumption requiring at least two nonzero $\alpha_j$ holds
   vacuously with probability $0$): taking $P_1 = \{1, 2\}$ and $P_2 = \{3, 6\}$ in
   $\mathbb{Z}_p \setminus \{0\}$ yields full-rank probability $10/16 = 5/8 < 3/4 - 4/(p - 4)$
   for every prime $p \ge 37$. This is formalized in
   `Papers.arxiv_2607_20830.fixedSets_lemma_counterexample` (with concrete standing-hypothesis
   witness `Papers.arxiv_2607_20830.fixedSets_lemma_counterexample_p37`). Making the uniform
   random choice of disjoint sets $P_1, \ldots, P_k \subseteq (\mathbb{Z}_p)^\times$ explicit
   (`randomSetsPMF`) validates the $p - k^2$ pool-size argument.

2. **Explicit quantitative role of the Section 4.2 Assumption (`main.tex:303–309`, `arXiv:2607.20830`)**:
   In the Section 4.2 Assumption (`main.tex:303–304`), the probability of an affine column
   dependence (`HasAffineColDep`, where $\sum_j \alpha_j \equiv 1 \pmod p$ with at least two
   nonzero $\alpha_j$) is treated as negligible and dropped from the Lemma's stated bound. At
   $k = 3$, $L = 3$, index patterns having two constant rows and a permutation on the remaining
   row produce $162$ identically singular matrices disjoint from the $2133$ equal-column matrices
   out of $3^9 = 19683$. Every such pattern realizes `HasAffineColDep` independently of $p$,
   yielding $\Pr[\mathrm{HasAffineColDep}] \ge 162/19683 = 2/243$ and full-rank probability at
   most $644/729 < 1 - \binom{3}{2}/3^3 - 2^3/(p - 9)$ for every prime $p > 1467$, both in the
   Random-Sets Model and for every fixed valid choice of $P_1, P_2, P_3$
   (`Papers.arxiv_2607_20830.k3_L3_twoConstRows_counterexample`). Keeping the Assumption event
   explicit as an additive term yields the sharp repaired bound
   $$\Pr[M \text{ is full-rank}] \ge 1 - \frac{\binom{k}{2}}{L^k} - \frac{2^k - 2}{p - k^2} - \Pr[\mathrm{HasAffineColDep}(M)]$$
   for all $k > 1$, $L \ge 1$, and primes $p$ with $kL \le p - 1$ and $k^2 < p$
   (`Papers.arxiv_2607_20830.randomSets_fullRank_prob_ge`), recovering the exact stated bound
   whenever $\Pr[\mathrm{HasAffineColDep}(M)] \le 2/(p - k^2)$
   (`Papers.arxiv_2607_20830.randomSets_fullRank_prob_ge_paper_bound`) and unconditionally for
   $k = 2$ (`Papers.arxiv_2607_20830.randomSets_fullRank_prob_ge_k2`). Additionally, using a
   multilinear without-replacement Schwartz–Zippel lemma
   (`Papers.arxiv_2607_20830.card_embedding_multilinear_zero_le`), we establish the
   assumption-free general bound `Papers.arxiv_2607_20830.randomSets_fullRank_prob_ge_symbolic`
   and the explicit assumption-free $k = 3$ bound
   $1 - 3/L^3 - 3/L^4 - 3/(p - 9)$ (`Papers.arxiv_2607_20830.randomSets_fullRank_prob_ge_k3`).

3. **Worklist extraction call bound (`main.tex:365–372`, `arXiv:2607.20830`)**:
   In the Section 4.3 running-time analysis, each of at most $md$ successful bucket extractions
   removes at most $k$ flows and marks at most $d$ buckets per removed flow, giving at most
   $(1 + kd)md$ total calls to `extractBucket` (`Papers.arxiv_2607_20830.worklist_calls_le_linear_md`),
   which is $O(md)$ when $k$ and $d$ are treated as fixed constants as in `main.tex:356`.
