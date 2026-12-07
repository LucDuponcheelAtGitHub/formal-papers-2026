# Rainbow Paths in Directed Graphs (`arXiv:2609.06706v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Chase Wilson**, *"Rainbow paths in directed graphs"* (`arXiv:2609.06706v2`), proved under standard Lean axioms.

## Formalization Notes

This note records two repairable statement discrepancies encountered when formalizing **Chase Wilson**, *"Rainbow paths in directed graphs"* (`arXiv:2609.06706v2`). Both items concern intermediate steps whose intended hypotheses are stated elsewhere in the same paper; both amended statements and both downstream main theorems (`\label{main}` and `\label{main_group}`) are proved under standard Lean axioms.

### 1. Standing Large-Degree Hypothesis in `\label{sec_1_main}` (`rainbow_path_final_paper.tex:139`)

- **Source location**: Theorem 3 (`\label{sec_1_main}`, `rainbow_path_final_paper.tex:139–145`, `arXiv:2609.06706v2`), compared with the Section 4 preamble (`rainbow_path_final_paper.tex:183`).
- **Observation**: In Section 3 (`rainbow_path_final_paper.tex:139`), `\label{sec_1_main}` is stated for an arbitrary `n`-vertex properly colored `d`-regular directed graph with no rainbow path of length `(1 - ε) d`, without mentioning that `d` is sufficiently large relative to `ε` and `γ`. Section 4 (`rainbow_path_final_paper.tex:183`), which proves `\label{sec_1_main}`, explicitly introduces `"with d sufficiently large"` as a standing assumption (used for instance on lines 281 and 386 so that constant additive degree losses are absorbed into `ε d` and `γ d'`).
- **Counterexample at small `d`**: On the `4`-vertex, `3`-regular Maamoun–Meyniel loopless Cayley digraph `Cay((ZMod 8)ˣ, (ZMod 8)ˣ \ {1})` with canonical proper arc coloring `cayleyColor`, the product of the three non-identity elements is `1`, so every rainbow directed path has length at most `2 < (1 - 1/10) · 3 = 2.7`. However, for any rainbow path `P` and any nonempty vertex subset `U ⊆ V \ V(P)`, we have `|U| ≤ 4 - (|E(P)| + 1) = 3 - |E(P)| = d'`. By looplessness, the minimum out-degree of any induced subdigraph on `U` is at most `|U| - 1 ≤ d' - 1 < (1 - 1/10) d'` (since `1 ≤ d' ≤ 3`), regardless of the choice of `K > 0`.
- **Lean declarations** (`Papers/arxiv_2609_06706/Counterexamples.lean` and `DenseSubgraph.lean`):
  - Non-vacuity witness: `Papers.arxiv_2609_06706.nonvacuity_sec_1_main_small_d`
  - Disproof without large-`d` threshold: `Papers.arxiv_2609_06706.counterexample_sec_1_main_small_d`
  - Amended theorem (`sec1MainD0 ε γ ≤ d`): `Papers.arxiv_2609_06706.theorem_sec_1_main`

### 2. Linear In-Degree Scaling in the Section 5.2 Routing Claim (`rainbow_path_final_paper.tex:545`)

- **Source location**: Unnumbered Claim in Section 5.2 (`rainbow_path_final_paper.tex:545`, `arXiv:2609.06706v2`), compared with lines 174, 519, 547, and 555.
- **Observation**: Line 545 writes the hypothesis on `v ∈ V(G)` as `\deg^-(v) ≥ 3(τ + ν)`, omitting the factor `n = |V(G)|`. Two lines later (`rainbow_path_final_paper.tex:547`) the proof writes `"Since \deg^-(v) ≥ (τ + ν) n"`, and both the proof conclusion on line 555 and item **B3** of `\label{path_connecter}` (`rainbow_path_final_paper.tex:174, 519`) state `\deg^-(v) ≥ (τ + ν) n`.
- **Counterexample without factor `n`**: For every `M : ℕ` and every `n ≥ unscaledCounterexampleN0 M`, the loopless digraph `unscaledInDigraph n` on `Fin n` containing all arcs `(x, y)` (`x ≠ y`) except into vertex `0`, where only `(1, 0)` is present, with distinct arc colors `c(x, y) = (x, y)`, is a properly arc-colored robust `(1/16, 1/8)`-out-expander with minimum out-degree at least `n / 2`, empty heavy color-conflict sets, and full candidate counts for `V₀ = univ`, `C₀ = univ`. Vertex `0` satisfies `\deg^-(0) = 1 ≥ 9/16 = 3(1/8 + 1/16)`, yet every directed path from `u = 2` to `v = 0` must traverse vertex `1` as its penultimate (internal) vertex and therefore cannot avoid `V₁ = {1}`.
- **Lean declarations** (`Papers/arxiv_2609_06706/Counterexamples.lean` and `ConnectorRouting.lean`):
  - Non-vacuity witness: `Papers.arxiv_2609_06706.nonvacuity_claim_path_connecter_unscaled`
  - Disproof with unscaled bound: `Papers.arxiv_2609_06706.counterexample_claim_path_connecter_unscaled`
  - Amended claim (`(τ + ν) * n ≤ inDegree v`): `Papers.arxiv_2609_06706.claim_path_connecter`

## Source & Attribution

- **Title**: *Rainbow paths in directed graphs*
- **Author(s)**: Chase Wilson
- **Copyright**: Copyright © 2026 Chase Wilson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.06706 (`arXiv:2609.06706v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers the definitions, intermediate reductions, probabilistic and extremal lemmas, and main graph-theoretic and group-theoretic theorems of `arXiv:2609.06706v2`:

1. **Asymptotic rearrangeable subsets in finite groups** (`\label{main_group}`, `rainbow_path_final_paper.tex:88`): For any finite group `Γ` and any subset `S : Finset Γ`, there exists a rearrangeable subset `S' ⊆ S` satisfying `|S'| = |S| - o(|S|)` (`Papers.arxiv_2609_06706.theorem_main_group` with universal sublinear envelope `groupError`, and quantitative threshold form `Papers.arxiv_2609_06706.theorem_main_group_eps`).
2. **Asymptotic rainbow paths in regular properly colored digraphs** (`\label{main}`, `rainbow_path_final_paper.tex:107`): Every finite nonempty loopless `d`-regular properly arc-colored directed graph contains a rainbow directed path of length `d - o(d)` (`Papers.arxiv_2609_06706.theorem_main` with universal sublinear envelope `mainError`, and quantitative threshold form `Papers.arxiv_2609_06706.theorem_main_eps`).
3. **Reduction to linear-density subdigraphs** (`\label{sec_1_main}`, `rainbow_path_final_paper.tex:139` and Section 4): Short-ends path covers, heavy intersector sets, bounded-hit path extensions, and dense residual subdigraph extraction assembling `Papers.arxiv_2609_06706.theorem_sec_1_main` for `d ≥ sec1MainD0 ε γ`.
4. **Robust out-expanders, random connector reservoirs, and rainbow path forests** (Sections 3 and 5): Robust `(ν, τ)`-out-expander extraction (`\label{expander_finder}`, `Papers.arxiv_2609_06706.lemma_expander_finder`), multiplicative-Chernoff concentration of `p`-random vertex/color connector reservoirs (`\label{path_connecter}`, `Papers.arxiv_2609_06706.lemma_path_connecter` and `exists_path_connecter_avoiding`), and rainbow path forest construction (`\label{path_forest}`, `Papers.arxiv_2609_06706.lemma_path_forest`).

Two minor statement discrepancies in intermediate results (`\label{sec_1_main}` in `rainbow_path_final_paper.tex:139` omitting Section 4's standing large-degree hypothesis, and a missing factor of `n` in the in-degree hypothesis of a routing claim at `rainbow_path_final_paper.tex:545`) are documented with machine-checked counterexamples, non-vacuity witnesses, and adjusted formulations in `## Formalization Notes`; neither affects the main theorems `\label{main}` or `\label{main_group}`.

## Module Structure

All declarations live in `namespace Papers.arxiv_2609_06706` and are re-exported by `Papers/arxiv_2609_06706.lean`:

| Module | Contents |
|:--- |:--- |
| `Defs.lean` | Proper arc colorings (`IsProperArcColoring`), rainbow directed paths (`IsRainbowPath`, `IsRainbowPathFromTo`), vertex-color subdigraphs (`restrictVC`), robust `(ν, τ)`-out-expanders (`IsRobustExtOutExpander`), rearrangeable group subsets (`IsRearrangeable`), and Cayley digraphs (`cayleyDigraph`, `cayleyColor`). |
| `Cover.lean` | Terminal, strong-terminal, weak-terminal, and valid rainbow paths; path covers (`IsPathCover`); and the short-ends cover lemma (`lemma_short_ends`). |
| `HeavyIntersecter.lean` | Heavy suffix-intersector extraction (`lemma_heavy_intersecter`) and bounded-intersection extension (`lemma_avoiding_extension`). |
| `DenseSubgraph.lean` | Good extensions (`IsGoodExt`), layered expansion bounds, dense residual extraction (`lemma_dense_extraction`), and `theorem_sec_1_main`. |
| `ExpanderFinder.lean` | Boundary-shrinking iteration (`claim_expander_set_size`) and robust out-expander extraction (`lemma_expander_finder`). |
| `ConnectorRouting.lean` | Iterated robust out-neighborhoods (`iterRobustOut`), heavy two-step color-conflict sets (`heavyConflictOut`, `heavyConflictIn`), deterministic backward routing (`claim_path_connecter`), and `IsPathConnecterSample`. |
| `PathConnecterProb.lean` | Product-Bernoulli probability space (`piBernoulliMeasure`, `randV₀`, `randC₀`), block-indicator multiplicative Chernoff bounds, and conflict-free subset extraction (`exists_conflict_free_subset`). |
| `PathConnecter.lean` | Probabilistic proof of the random connector reservoir lemma (`lemma_path_connecter`) and forbidden-set avoidance (`exists_path_connecter_avoiding`). |
| `PathForest.lean` | Augmenting color-cascade proof of the rainbow path forest lemma (`lemma_path_forest`). |
| `ForestStitching.lean` | Digraph equivalence transfers, minimal rainbow path extension into a target vertex set, high in-degree vertex counting, and sequential connector stitching across a rainbow path forest. |
| `Main.lean` | Quantitative and asymptotic proofs of `theorem_main_eps`, `theorem_main`, `theorem_main_group_eps`, `theorem_main_group`, and non-vacuity witnesses. |
| `Counterexamples.lean` | Machine-checked counterexamples and non-vacuity witnesses (`counterexample_sec_1_main_small_d`, `counterexample_claim_path_connecter_unscaled`) accompanying `## Formalization Notes`. |
