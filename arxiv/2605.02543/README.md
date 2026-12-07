# Proof of Thomassen's Conjecture on Highly Connected Subgraphs with Large Chromatic Number

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Achintya Raya Polavarapu, *"Proof of
Thomassen's Conjecture on Highly connected subgraphs with large chromatic number"*
(`arXiv:2605.02543v1`), proving that

$$g(k, m) \le \max(m + 2k - 2,\, 3k + 1)$$

for all integers $k \ge 1$ and $m \ge 2$, and establishing Thomassen's 1983 conjecture that every
graph with chromatic number greater than $3k$ contains a $(k+1)$-connected subgraph with chromatic
number greater than $k$ ($g(k, k + 1) \le 3k + 1$).

## Formalization Notes

This file documents the statement discrepancies identified while formalizing the compiled source
`main.tex` (`arXiv:2605.02543v1`) in Lean 4. Every discrepancy
below is accompanied by a compiling Lean counterexample on genuine simple graphs satisfying all
standing and local hypotheses of the source statement, together with the repaired Lean theorem.

### 1. Missing `|C| ≥ 3k - 1` Hypothesis in the Good Template Principle

- **Source location (`arXiv:2605.02543v1`)**: `main.tex`, Section 2,
  Lemma `\ref{lem:good-template}` (lines 145–151).
- **Note**: The compiled statement reads: *"Let $G$ be $C$-inextensible. Among all
  witnessing templates, choose one with $|S|$ maximal. Then every uncolored vertex satisfies
  $|F(v)| \le k - 1$."* Neither Section 1 nor Section 2 imposes the lower bound $|C| \ge 3k - 1$ on
  the palette $C$ (which is first stated only in Section 4 under standing assumptions for the Hall
  analysis, while Section 3 explicitly assumes $|C| \ge 3k$ in its recoloring lemma). Extending an
  $|S|$-maximal witnessing template $T$ by an uncolored vertex $v$ with $|F(v)| = k$ requires an
  available color in $C \setminus (c(S) \cup F(v))$; since $\mathrm{cost}_k(T) < 2k^2$ implies
  $|S| \le 2k - 2$, one only guarantees $|c(S) \cup F(v)| \le 3k - 2 < |C|$ when $|C| \ge 3k - 1$.
  (In Sections 3 and 5 of `main.tex`, the lemma is only invoked with $|C| \ge 3k \ge 3k - 1$, so the
  downstream proofs of Theorem `\ref{thm:reduction-to-decomposition}` and Theorem `\ref{thm:main}`
  are unaffected.)
- **Compiling Lean counterexample (`Papers/arxiv_2605_02543/Template.lean`)**:
  - `Papers.arxiv_2605_02543.not_goodTemplate_without_color_bound` exhibits $G = K_3$
    (`⊤ : SimpleGraph (Fin 3)`), $C = \mathrm{Fin}\;4$, and $k = 2$ (so $k \ge 1$ and
    $|C| = 4 < 3k - 1 = 5$). It proves `IsInextensible G (Fin 4) 2` via the witnessing template
    $T_0$ with $S = \{0, 1\}$, $c(0) = 0$, $c(1) = 1$, and $F(2) = \{2, 3\}$ (so
    $\mathrm{cost}_2(T_0) = 2 \cdot 2 + 2 = 6 < 2 \cdot 2^2 = 8$, $|F(v)| \le 2$, and no proper
    $4$-coloring respects $T_0$), proves that $T_0$ maximizes $|S|$ among all witnessing templates
    (since $|S| = 3$ yields a full respecting coloring), and exhibits the uncolored vertex $2 \notin T_0.S$
    with $|T_0.F(2)| = 2 > k - 1 = 1$.
  - `Papers.arxiv_2605_02543.not_exists_isGood_without_color_bound` further rules out any existential
    variant of the good template principle on $(K_3, \mathrm{Fin}\;4, k = 2)$, proving
    `¬ ∃ T : Template (⊤ : SimpleGraph (Fin 3)) (Fin 4), T.IsGood 2` (since every uncolored
    vertex of $K_3$ has at most $2$ neighbors and at most $1$ forbidden color, leaving at least one
    color in $\mathrm{Fin}\;4$ for greedy extension).
- **Amended Lean statement (`Papers/arxiv_2605_02543/Template.lean`)**:
  `Papers.arxiv_2605_02543.isGood_of_isWitness_card_max` and
  `Papers.arxiv_2605_02543.exists_isWitness_card_max_isGood` (along with the existential corollary
  `Papers.arxiv_2605_02543.exists_isGood_of_isInextensible`) restore the required hypotheses
  `(hk : 1 ≤ k)` and `(hC : 3 * k - 1 ≤ Fintype.card C)` and prove that every `|S|`-maximal
  witnessing template exists and is good.

### 2. Missing `|C| ≥ 3k - 1` Hypothesis in Nguyen's Connectivity Theorem

- **Source location (`arXiv:2605.02543v1`)**: `main.tex`, Section 2,
  Theorem `\ref{thm:nguyen-connectivity}` (lines 155–161).
- **Note**: The compiled statement reads: *"Let $H$ be an induced subgraph minimal with
  respect to being $C$-inextensible. Then $H$ is $(k+1)$-connected. Moreover,
  $|H| > |C| - k + 1$."* Because the argument depends on Lemma `\ref{lem:good-template}` to equip
  $H$ with a good witnessing template, it likewise requires $|C| \ge 3k - 1$ (together with standing
  $k \ge 1$). Without $|C| \ge 3k - 1$, minimal $(C, k)$-inextensible graphs need not even have
  $k + 2$ vertices.
- **Compiling Lean counterexample (`Papers/arxiv_2605_02543/Connectivity.lean`)**:
  `Papers.arxiv_2605_02543.not_nguyen_connectivity_without_color_bound` takes $G = K_3$,
  $C = \mathrm{Fin}\;4$, and $k = 2$ ($|C| = 4 < 3k - 1 = 5$), derives from
  `not_goodTemplate_without_color_bound.1` that $K_3$ contains a minimal `(Fin 4, 2)`-inextensible
  induced subgraph $H = K_3[U]$, and proves that every such $H$ has $|V(H)| \le 3$, violating both
  $(2 + 1)$-vertex-connectivity (which requires $|V(H)| \ge 4$) and the vertex-count lower bound
  $|V(H)| > |C| - k + 1 = 4 - 2 + 1 = 3$.
- **Amended Lean statement (`Papers/arxiv_2605_02543/Connectivity.lean`)**:
  `Papers.arxiv_2605_02543.IsMinInextensible.isVertexConnected_and_card_gt` (with projections
  `.isVertexConnected` and `.card_gt`) includes `(hk : 1 ≤ k)` and `(hC : 3 * k - 1 ≤ Fintype.card C)`
  and proves both conclusions in full generality.

### Formalization Notes (Routine Standing Hypotheses)

The following standard standing assumptions from `arXiv:2605.02543v1` are made explicit in the
Lean signatures and are not formalization notes:

- Section 1 fixes $k \ge 1$ and $m \ge 2$ as standing parameter ranges; Theorem
  `\ref{thm:reduction-to-decomposition}` ("for all $k, m$") and the Section 4 lemmas pass `1 ≤ k`
  (and `2 ≤ m`) explicitly.
- Section 4 specifies $|C| \ge 3k - 1$ in its standing assumptions for the Hall analysis; in Lean,
  `exists_residualReduction`, `ResidualReduction.claim410`, and the Section 4 obstruction theorems
  carry `3 * k - 1 ≤ Fintype.card C` (or `Fintype.card C = 3 * k - 1 + d`) explicitly.

## Source & Attribution

- **Title**: Proof of Thomassen's Conjecture on Highly connected subgraphs with large chromatic number
- **Author**: Achintya Raya Polavarapu
- **Copyright**: Copyright © 2026 Achintya Raya Polavarapu (retained by the author under the source license).
- **Source**: https://arxiv.org/abs/2605.02543 (`arXiv:2605.02543v1`, arXiv `math.CO`, 2026-05-04).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided on an "as-is" basis without warranties of any kind; see
  Section 5 of the CC BY 4.0 license at https://creativecommons.org/licenses/by/4.0/legalcode.
- **Adaptation / Modification Notice**: These Lean 4 modules (`Papers/arxiv_2605_02543.lean`,
  `Papers/arxiv_2605_02543/*.lean`), and `README.md` are an AI-generated formalization
  adapted from `arXiv:2605.02543v1`, translating all definitions, lemmas, theorems, and proofs into
  Lean 4 and explicitly recording two missing Section 2 lower-bound hypotheses in `## Formalization Notes`.
- **Non-Endorsement Notice**: No endorsement by or affiliation with the original author or copyright
  holder is implied.

## Scope

All definitions, lemmas, and theorems from Sections 1–5 of the compiled preprint
`main.tex` (`arXiv:2605.02543v1`) are formalized unconditionally under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and
zero external axiom pillars (`megatheorem`s). In particular:

- **Nguyen's reduction machinery** (`\ref{lem:nguyen-reduction-package}`, Lemma 4.5, Claim 4.8, and
  Claim 4.10 from Nguyen 2024) is proved constructively and unconditionally inside the formalization
  rather than assumed as an external black box.
- **Equivalence between subgraph and induced-subgraph formulations** of $g(k, m)$ is explicitly
  verified in `hasHighlyConnectedHighChromaticSubgraph_iff_exists_subgraph`.
- **Formalization notes**: Two Section 2 statements (`\ref{lem:good-template}` and
  `\ref{thm:nguyen-connectivity}`) omit the hypothesis $|C| \ge 3k - 1$ required in their proofs;
  both are repaired with explicit `3 * k - 1 ≤ Fintype.card C` hypotheses and accompanied by
  compiling `K₃` sharpness counterexamples (`k = 2`, `|C| = 4`) in
  [Formalization Notes](#formalization-notes).

## Module Structure and Source Correspondence

Umbrella entrypoint: `Papers/arxiv_2605_02543.lean` (exports all declarations in
`namespace Papers.arxiv_2605_02543`).

| Module | Source Section / Labels | Key Lean Declarations |
|:--- |:--- |:--- |
| `Template.lean` | Sec. 1 (`g(k, m)`), Sec. 2 (Templates, Empty template, `\ref{lem:good-template}`) | `Template`, `Template.Respects`, `Template.forbiddenWeight`, `Template.cost`, `IsInextensible`, `IsMinInextensible`, `isInextensible_of_chromaticNumber_eq_add_one`, `isGood_of_isWitness_card_max`, `exists_isWitness_card_max_isGood`, `exists_isGood_of_isInextensible`, `not_goodTemplate_without_color_bound`, `not_exists_isGood_without_color_bound`, `HasHighlyConnectedHighChromaticSubgraph`, `hasHighlyConnectedHighChromaticSubgraph_iff_exists_subgraph`, `thomassenBound`, `thomassenG` |
| `Connectivity.lean` | Sec. 2 (`\ref{thm:nguyen-connectivity}`) | `IsMinInextensible.isVertexConnected_and_card_gt`, `IsMinInextensible.isVertexConnected`, `IsMinInextensible.card_gt`, `not_nguyen_connectivity_without_color_bound` |
| `Decomposition.lean` | Sec. 3 (Admissible light decompositions, Recoloring lemma, `\ref{thm:reduction-to-decomposition}`) | `AdmissibleLightDecomposition`, `AdmissibleLightDecomposition.IsExact`, `AdmissibleLightDecomposition.exists_coloring_respects`, `reduction_to_exact_decomposition`, `exists_isMinInextensible_and_good_complete_fin4`, `exists_exact_admissibleLightDecomposition_complete_fin4` |
| `Lemma45.lean` | Sec. 4 (`\ref{lem:nguyen-reduction-package}`, Nguyen Lemma 4.5) | `pigeonhole_two_parts_avoid_color`, `nguyen_lemma45_single` |
| `NguyenReduction.lean` | Sec. 4 (`\ref{lem:nguyen-reduction-package}`) | `ResidualReduction`, `ResidualReduction.mem_c3UsedOutside_iff`, `ResidualReduction.c3_X_diff_Y_image_card_le`, `exists_residualReduction`, `exists_residualReduction_complete_fin4` |
| `ResidualClaims.lean` | Sec. 4 (`\ref{lem:nguyen-claim48}`, `\ref{lem:nguyen-claim410}`) | `ResidualReduction.claim48`, `ResidualReduction.claim410` |
| `HallObstruction.lean` | Sec. 4 (Hall feasibility, `\ref{thm:no-large-hall-obstruction}` – `\ref{thm:exact-nguyen-chromatic}`) | `IsHallFeasible`, `IsHallBad`, `no_large_hall_obstruction`, `parametric_I1_numerical`, `parametric_I1_exclusion`, `no_middle_I0_parametric`, `residual_hall_feasible_parametric`, `exact_nguyen_chromatic` |
| `Main.lean` | Sec. 1 & Sec. 5 (`\ref{thm:main}`, `\ref{conj:thomassen}`) | `exists_highlyConnectedHighChromaticSubgraph_of_chromaticNumber`, `thomassen_bound_main`, `thomassen_conjecture_main` |
