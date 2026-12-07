# Proper Hat Guessing Number Upper Bound (`arXiv:2610.04124`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Title**: *An upper bound on the proper hat guessing number of graphs*
- **Author**: Ioannis Kakatelis
- **Source**: `arXiv:2610.04124v2` (staged source dated `2026-10-06`; compiled `main.tex`, licensed under CC BY 4.0)
- **Lean Modules**: `Papers.arxiv_2610_04124.AuxiliaryGraph`, `Papers.arxiv_2610_04124.MainBound`, `Papers.arxiv_2610_04124.RandomGraph`, `Papers.arxiv_2610_04124.Errata`
- **Axiom Profile**: standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry` and zero extra axioms.

## Formalization Notes

Source reference: Ioannis Kakatelis, *An upper bound on the proper hat guessing number of graphs*, `arXiv:2610.04124v2` (staged source dated `2026-10-06`; compiled `main.tex`).

Every statement discrepancy below is witnessed by a compiling Lean counterexample on genuine finite `SimpleGraph` carriers in `Papers.arxiv_2610_04124.Errata` (`Papers/arxiv_2610_04124/Errata.lean`), and the sharpened amended statements are proved in `Papers.arxiv_2610_04124.AuxiliaryGraph` and `Papers.arxiv_2610_04124.MainBound`.

---

### 1. Omitted neighbor-avoiding normalization hypothesis in Claim 3.4, Lemma 3.2, and Lemma 3.5

- **Source location**: `main.tex`, Section 2 Definition 2.1 of `H` (lines 156–163), Lemma 3.2 (lines 196–198), Claim 3.4 and proof (lines 218–228), Lemma 3.5 and Equation (1) (lines 240–247).
- **Note**: In Section 2, the auxiliary bipartite graph `H` is constructed for an arbitrary proper winning strategy `S` without normalizing `S` to avoid neighbor colors (`SimpleGraph.HatStrategy.AvoidsNeighbors`, meaning `S.eval c u ≠ c w` whenever `G.Adj u w`). In the proof of Claim 3.4 (lines 223–227), for `c ∈ X₁` with unique correct vertex `v` and non-neighbor `u ≠ v`, modifying `c(u)` to `u`'s guess `a_u = S.eval c u` need not produce a proper coloring `c_u ∈ C` if `a_u` equals the color of some neighbor of `u` in `G`. Without assuming `S.AvoidsNeighbors`, Claim 3.4, the lower bound of Lemma 3.2, and Lemma 3.5 can fail strictly even when `n = 4`, `Δ = 2`, and `k = 3` (`Δ < k`, `2 < k`).
- **Lean counterexample**: `Papers.arxiv_2610_04124.path4_counterexample_unnormalized` (`Papers/arxiv_2610_04124/Errata.lean`). On `SimpleGraph.pathGraph 4` (`n = 4`, `Δ = 2`, `k = 3`), vertices `0` and `1` implement a `3`-color proper winning strategy (`S.guess 0 σ = σ 1 + 1`, `S.guess 1 σ = σ 0 + 1`) while `S.guess 2 σ = σ 1` and `S.guess 3 σ = σ 2`. Then `S.IsProperWinning` holds, `¬ S.AvoidsNeighbors` (on `[0, 2, 0, 1]`, vertex `2` guesses `2 = c 1`), and:
  - `(auxGraph (SimpleGraph.pathGraph 4) S).degree c = 0 < 1 = n - 1 - Δ` for `c ∈ X₁`,
  - `e(H) = 0 < (n - 1 - Δ) * |X₁|`,
  - `∑_{i=1}^4 i * |Xᵢ| = |X₁| < ∑_{i=1}^4 |Xᵢ| + (1 / 2) * |X₁| * ((n - 1 - Δ) / (k - 2))`.
- **Amended formalization**: Every proper winning strategy normalizes without changing the number of colors via `SimpleGraph.HatStrategy.IsProperWinning.exists_avoidsNeighbors` (`HatGuessing.lean`). Adding `S.AvoidsNeighbors` as an explicit hypothesis yields `Papers.arxiv_2610_04124.card_sub_one_sub_maxDegree_le_degree_auxGraph`, `Papers.arxiv_2610_04124.edgeFinset_auxGraph_bounds`, `Papers.arxiv_2610_04124.sum_X_two_le_ge`, and `Papers.arxiv_2610_04124.weightedXSum_ge_sumX_add`. Because `card_div_card_sub_maxDegree_ge_min` (Lemma 3.7) applies this normalization internally, Lemma 3.7 (with `2 < k`) and Theorem 1.1 (where `0 ≤ 2n² + 2nΔ - 10n + 9`) remain valid without adding `AvoidsNeighbors` to the theorem statements.

### 2. Unstated `2 < k` (or `S.AvoidsNeighbors`) guard and isolated-vertex handling in Claim 3.3, Lemma 3.2, and Lemma 3.5

- **Source location**: `main.tex`, Lemma 3.2 (lines 196–198), Claim 3.3 and proof (lines 203–217), Lemma 3.5 and Equation (1) (lines 240–247), Lemma 3.7 (lines 296–303).
- **Note**: The proof of Claim 3.3 subtracts `|c'(N(u))|` colors when changing a correct vertex `u` of `c' ∈ Xᵢ` (`i ≥ 2`) to arrive at `deg_H(c') ≤ i(k - 2)`, implicitly assuming both `2 < k` (i.e., `3 ≤ k`) and that every correct vertex has a neighbor (whereas an isolated vertex has `|c'(N(u))| = 0` and must be handled separately). When `k = 2` and `G` contains an isolated vertex under an unnormalized strategy `S` (`Δ = 1 < 2 = k`), changing the color of the isolated vertex produces a valid `H`-neighbor, so `deg_H(c') ≥ 1 > i(k - 2) = 0`, contradicting Claim 3.3 and the RHS of Lemma 3.2, and making the division by `k - 2 = 0` in Equation (1), Lemma 3.5, and Lemma 3.7 degenerate.
- **Lean counterexample**: `Papers.arxiv_2610_04124.k2_plus_k1_counterexample_k_two` (`Papers/arxiv_2610_04124/Errata.lean`). On `K₂ ⊔ K₁` (`Fin 3` with edge `0 ~ 1`, `Δ = 1 < 2 = k`) and the proper winning strategy `S.guess 0 σ = 1 - σ 1`, `S.guess 1 σ = σ 0`, `S.guess 2 σ = 0`, the coloring `[0, 1, 0]` belongs to `X₂` and has `(auxGraph G S).degree [0, 1, 0] ≥ 1 > 2 * (2 - 2) = 0`, and `#(auxGraph G S).edgeFinset > 0 = ∑_{i=2}^3 i(2 - 2)|Xᵢ|`.
- **Amended formalization**: `Papers.arxiv_2610_04124.degree_auxGraph_le_of_mem_X` (Claim 3.3) assumes `2 < k ∨ S.AvoidsNeighbors` and handles isolated correct vertices explicitly; Equation (1), Lemma 3.5, and Lemma 3.7 assume `2 < k` (equivalently `3 ≤ k`) explicitly (all graphs with `HG_P(G) ≤ Δ + 2` are handled directly in `Papers.arxiv_2610_04124.properHatGuessingNumber_le`).

### 3. Negative radicand in Theorem 1.1 and its proof when `(n, Δ) ∈ {(2, 0), (3, 0)}`

- **Source location**: `main.tex`, Theorem 1.1 (lines 117–120) and the first case of its proof (lines 329–330).
- **Note**: Theorem 1.1 states `HG_P(G) ≤ 3 / 2 + Δ + √(2n² + 2nΔ - 10n + 9) / 2` for every graph `G` on `n` vertices, and lines 329–330 state `n / 2 + Δ ≤ Δ + 3 / 2 + √(2n² + 2nΔ - 10n + 9) / 2` for all `n ≥ 2` and `0 ≤ Δ ≤ n - 1`. For `(n, Δ) = (2, 0)` and `(n, Δ) = (3, 0)` (the edgeless graphs `⊥` on `2` and `3` vertices, `K̄₂` and `K̄₃`), the radicand `2n² + 2nΔ - 10n + 9` equals `-3 < 0`, so the real square root `√(2n² + 2nΔ - 10n + 9)` is undefined over `ℝ` in both the theorem statement and the intermediate inequality (in Lean, `Real.sqrt (-3) = 0` would otherwise silently evaluate the RHS to `3/2`).
- **Lean witness**: `Papers.arxiv_2610_04124.radicand_neg_on_bot_fin_two_and_three` (`Papers/arxiv_2610_04124/Errata.lean`) verifies that `2n² + 2nΔ - 10n + 9 = -3` and `properHatGuessingNumber = 1` on `⊥ : SimpleGraph (Fin 2)` and `⊥ : SimpleGraph (Fin 3)`.
- **Amended formalization**: `Papers.arxiv_2610_04124.properHatGuessingNumber_le` (`Papers/arxiv_2610_04124/MainBound.lean`) makes the real-square-root domain hypothesis `0 ≤ 2n² + 2nΔ - 10n + 9` explicit (which holds for every finite graph except `(n, Δ) ∈ {(2, 0), (3, 0)}`, where `SimpleGraph.properHatGuessingNumber_bot` gives exact value `HG_P(⊥) = 1`), and `Papers.arxiv_2610_04124.properHatGuessingNumber_le_linear` handles `(n, Δ) ∈ {(2, 0), (3, 0)}` separately so it remains valid for all finite graphs.

---

### Formalization and Notation Notes

- **Standing parameter hypothesis**: Lemma 1.4 (`main.tex` L144–152), Lemma 2.2 (L173–175), Lemma 3.6 (L267–270), and Lemma 3.7 (L296–303) implicitly assume `G.maxDegree < k` so that proper `k`-colorings exist and `k - Δ > 0`; the Lean statements make `G.maxDegree < k` explicit.
- **Typographical slips**: In Lemma 2.2 (`main.tex` L174), the denominator reads `X_{1}| + |X_{2}| + \ldots+|X_{n}|` (missing leading `|`); in its proof, the expectation over `B` (that is, `Y`) is introduced as `b` on L177 and written `y` on L182; and Definition 2.1 of `C` on L157 refers to all colorings before L170 clarifies that `C` denotes proper `k`-colorings (`|C| = P(G, k)`).

## Source & Attribution

- **Title**: *An upper bound on the proper hat guessing number of graphs*
- **Author(s)**: Ioannis Kakatelis
- **Copyright**: Copyright © 2026 Ioannis Kakatelis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.04124v2 (`arXiv:2610.04124v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, lemmas, claims, observations, theorems, and corollaries proved in `main.tex`, built directly over Mathlib's `SimpleGraph`, `SimpleGraph.Coloring`, `SimpleGraph.maxDegree`, and `SimpleGraph.binomialRandom` (`G(Fin n, 1/2)`):

1. **General Hat Guessing Framework** (`PaperLib/Combinatorics/SimpleGraph/HatGuessing.lean`):
   deterministic neighborhood-local strategies (`SimpleGraph.HatStrategy`), winning and proper winning predicates (`IsWinning`, `IsProperWinning`), neighbor-avoiding normalization (`IsProperWinning.exists_avoidsNeighbors`), the graph invariants `SimpleGraph.hatGuessingNumber` and `SimpleGraph.properHatGuessingNumber`, neighborhood-fiber upper bounds (`HG(G) ≤ n`, `HG_P(G) ≤ n + Δ`), and exact values on `⊥`, `K₂`, and `K₃`.
2. **Expectation and Auxiliary Bipartite Graph `H`** (`Papers/arxiv_2610_04124/AuxiliaryGraph.lean`):
   correct-guess count `correctCount`, uniform expectation bound `exp_correctCount_le`, auxiliary bipartite graph `auxGraph`, partition `X` and `Y` (`sum_card_X_add_card_Y_eq`), ratio bound `weightedXSum_div_sumX_le`, edge double-counting identities, and degree bounds.
3. **Main Upper Bound, Linear Corollaries, and Sharpness** (`Papers/arxiv_2610_04124/MainBound.lean`):
   remainder of the edge-counting inequalities, the main theorem `properHatGuessingNumber_le` ($\mathrm{HG}_P(G) \le \frac{3}{2} + \Delta + \frac{1}{2}\sqrt{2n^2 + 2n\Delta - 10n + 9}$ under the radicand nonnegativity guard $0 \le 2n^2 + 2n\Delta - 10n + 9$, excluding only $(n, \Delta) \in \{(2, 0), (3, 0)\}$ where `properHatGuessingNumber_bot` gives $\mathrm{HG}_P(\bot) = 1$), the unconditional linear upper bound `properHatGuessingNumber_le_linear`, the asymptotic `(2 - ζ)n` corollaries, sharpness witnesses for `K₂` and `K₃`, and a non-complete joint-hypothesis witness `K₃ ⊔ K₁` (`k = 5`).
4. **Random Graph Application** (`Papers/arxiv_2610_04124/RandomGraph.lean`):
   asymptotic almost sure bound for `G(Fin n, 1/2)` (`tendsto_binomialRandom_half_properHatGuessingNumber_le`) and numerical verification `1.366 < (1 + √3) / 2 < 1.3661`.
5. **Counterexamples and Discrepancy Notes** (`Papers/arxiv_2610_04124/Errata.lean`, `## Formalization Notes`):
   compiling counterexamples documenting the omitted neighbor-avoiding normalization hypothesis, the `k = 2` boundary case, and negative radicand values at `(n, Δ) ∈ {(2, 0), (3, 0)}`.

Section 1 of the paper also summarizes prior background bounds from the literature (including $\mathrm{HG}(G) < e\Delta$, $\mathrm{HG}_P(G) < (e + 1)\Delta$, prior random-graph bounds, and the general-$n$ formula $\mathrm{HG}_P(K_n) = 2n - 1$ cited at the end of the proof of Theorem 1.1); these external background results are not formalized here beyond the concrete `K₂` and `K₃` values needed for sharpness.

## Section-to-Module Mapping

| Compiled TeX location | Description | Lean declaration(s) |
|:--- |:--- |:--- |
| Section 1 (`main.tex` L103–106) | Ordinary and proper hat guessing numbers | `SimpleGraph.HatStrategy`, `SimpleGraph.IsProperWinning`, `SimpleGraph.hatGuessingNumber`, `SimpleGraph.properHatGuessingNumber` (`HatGuessing.lean`) |
| Theorem 1.1 (L117–120) | Main upper bound in terms of $n$ and $\Delta$ (guarded by $0 \le 2n^2 + 2n\Delta - 10n + 9$; $\mathrm{HG}_P(\bot) = 1$ at $(2,0),(3,0)$) | `Papers.arxiv_2610_04124.properHatGuessingNumber_le` (`MainBound.lean`), sharpness on `K₂`, `K₃` |
| Corollary 1.2 (L133–136) | Whp upper bound on $G_{n, 1/2}$ ($\approx 1.366n$) | `Papers.arxiv_2610_04124.tendsto_binomialRandom_half_properHatGuessingNumber_le`, `Papers.arxiv_2610_04124.one_add_sqrt_three_div_two_approx` (`RandomGraph.lean`) |
| Corollary 1.3 (L137–140) | Linear bound $\frac{5\Delta}{4} + \frac{3n}{4} + \frac{3}{2}$ | `Papers.arxiv_2610_04124.properHatGuessingNumber_le_linear` (`MainBound.lean`) |
| Section 1 $\gamma/\zeta$ corollary (L141, L384–386) | $\Delta(G) \le (1-\gamma)n \implies \mathrm{HG}_P(G) \le (2-\zeta)n$ | `Papers.arxiv_2610_04124.properHatGuessingNumber_le_two_sub_zeta`, `Papers.arxiv_2610_04124.exists_zeta_properHatGuessingNumber_le` (`MainBound.lean`) |
| Lemma 1.4 (L143–152) | Expectation bound $\mathbb{E}[R_S(c)] \le \frac{n}{k-\Delta}$ | `Papers.arxiv_2610_04124.correctCount`, `Papers.arxiv_2610_04124.expectedCorrectGuesses`, `Papers.arxiv_2610_04124.exp_correctCount_le` (`AuxiliaryGraph.lean`) |
| Section 2, Definition 2.1 (L156–171) | Auxiliary graph $H$, $X_1$, $X_i$, $Y$, partition identity | `Papers.arxiv_2610_04124.X1`, `Papers.arxiv_2610_04124.auxDirAdj`, `Papers.arxiv_2610_04124.auxGraph`, `Papers.arxiv_2610_04124.X`, `Papers.arxiv_2610_04124.Y`, `Papers.arxiv_2610_04124.sum_card_X_add_card_Y_eq` (`AuxiliaryGraph.lean`) |
| Lemma 2.2 (L173–187) | Weighted ratio bound when $\frac{n}{k-\Delta} < 2$ | `Papers.arxiv_2610_04124.weightedXSum_div_sumX_le` (`AuxiliaryGraph.lean`) |
| Observation 3.1 (L192–194) | Edge double counting in $H$ | `Papers.arxiv_2610_04124.card_edgeFinset_auxGraph_eq_sum_X1`, `card_edgeFinset_auxGraph_eq_sum_not_X1`, `card_edgeFinset_auxGraph_eq_sum_X` (`AuxiliaryGraph.lean`) |
| Claim 3.3 (L203–217) | Right-side degree bound $\deg_H(c') \le i(k-2)$ | `Papers.arxiv_2610_04124.degree_auxGraph_le_of_mem_X` (`AuxiliaryGraph.lean`) |
| Claim 3.4 (L218–228) | Left-side degree bound $\deg_H(c) \ge n - 1 - \Delta$ | `Papers.arxiv_2610_04124.card_sub_one_sub_maxDegree_le_degree_auxGraph` (`AuxiliaryGraph.lean`) |
| Lemma 3.2 (L196–201) | Edge sandwich for $e(H)$ | `Papers.arxiv_2610_04124.edgeFinset_auxGraph_bounds` (`AuxiliaryGraph.lean`) |
| Equation (1) (L245–247) | Divided edge inequality | `Papers.arxiv_2610_04124.sum_X_two_le_ge` (`MainBound.lean`) |
| Lemma 3.5 (L240–265) | Weighted $X$-sum lower bound | `Papers.arxiv_2610_04124.weightedXSum_ge_sumX_add` (`MainBound.lean`) |
| Lemma 3.6 (L267–291) | Denominator bound on $\sum |X_i|$ | `Papers.arxiv_2610_04124.sumX_le_card_X1_div` (`MainBound.lean`) |
| Lemma 3.7 (L296–313) | Min rational lower bound on $\frac{n}{k-\Delta}$ | `Papers.arxiv_2610_04124.card_div_card_sub_maxDegree_ge_min` (`MainBound.lean`) |

## Build and Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2610_04124.MainBound --module Papers.arxiv_2610_04124.RandomGraph --module Papers.arxiv_2610_04124.Errata
```
