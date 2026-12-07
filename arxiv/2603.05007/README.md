# Formalization of *Positional $s$-of-$k$ games* (`arXiv:2603.05007v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Eric Duchêne, Valentin Gledel, and Miloš Stojaković, *"Positional $s$-of-$k$ games"* (`arXiv:2603.05007v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Positional s-of-k games*
- **Author(s)**: Eric Duchêne, Valentin Gledel, Miloš Stojaković
- **Copyright**: Copyright © 2026 Eric Duchêne, Valentin Gledel, Miloš Stojaković (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.05007 (`arXiv:2603.05007v1`); arXiv cs.DM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Carriers

All declarations live in `namespace Papers.arxiv_2603_05007` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Positional game framework & library bridges**: `PositionalGame` models finite positional games $(V, \mathcal{F})$ together with bridges to Mathlib's `Hypergraph` (`PositionalGame.toHypergraph`) and `TauCeti.UniformHypergraph` (`PositionalGame.toUniformHypergraph`, `PositionalGame.ofUniformHypergraph`).
- **Optimal and pairing scores**: Exact minimax values `PositionalGame.score` ($\mathrm{SC}(\mathcal{G}, s)$), Breaker-first minimax `PositionalGame.scoreBreakerFirst`, and worst-case transversal pairing score `PositionalGame.pairingScore` ($\mathrm{SC}_2(\mathcal{G}, s)$).
- **Toroidal and finite planar grids**: Sections 3–6 are formalized on both:
  1. **Toroidal regular hypergraphs** (`toroidalTriangularGridGame`, `toroidalSquareGridGame`, `toroidalRhombusGridGame`, `toroidalHexagonalGridGame` on `ZMod R × ZMod C`), where every grid is genuinely $\ell$-regular and satisfies the exact rational fractions of Table 1 and Table 2 with zero boundary error.
  2. **Finite planar grids** (`triangularGridGame`, `squareGridGame`, `rhombusGridGame`, `hexagonalGridGame` on `ℤ × ℤ`), establishing explicit $O(R + C)$ linear boundary-error inequalities together with $\varepsilon$-$N_0$ asymptotic $o(n)$ theorems.
- **Note on statement numbering and prose remarks**: In `main_journal.tex`, `\newtheorem{observation}[theorem]{Observation}` shares the theorem counter, whereas Sections 2–6 also refer to the Section 2 results as Theorems 1–2 before continuing sequentially; the coverage table below records both the LaTeX `\label{...}` and compiled position (`main_journal.tex:line`). All 22 formal theorem, lemma, observation, and corollary statements and Tables 1–2 are formalized; the Section 1.2 prose example citing $\mathrm{SC}(C_{14}, 2) = 3$ and an external Python enumeration for $\mathrm{SC}_2(C_{14}, 2) = 2$, together with the two open questions posed in prose, are motivating remarks rather than theorem claims.
- **Discrepancies repaired**: Three statement discrepancies in the preprint (Maker-first Erdős–Selfridge bound at $s = k$, Table 1/Table 2 square $s = 2$ probability $p_{2,4} = 11/16$, and Table 1/Table 2 rhombus codegree $q = 5$) are witnessed by counterexamples and proved in repaired form; see [Formalization Notes](#formalization-notes).

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_2603_05007.lean`](Papers/arxiv_2603_05007/) | Root export importing all 18 modules |
| [`Basic.lean`](Papers/arxiv_2603_05007/Basic.lean) | `PositionalGame`, minimax scores, non-zugzwang, Observations 1–2, Lemma 5, `Pairing`, Hales–Jewett criteria, disjoint-subgame superadditivity |
| [`GameMaps.lean`](Papers/arxiv_2603_05007/GameMaps.lean) | `Hypergraph` / `TauCeti.UniformHypergraph` bridges, embedding invariance `PositionalGame.map`, shared-pairs + disjoint-interior combinator |
| [`GeneralBounds.lean`](Papers/arxiv_2603_05007/GeneralBounds.lean) | Theorem 1 (Erdős–Selfridge + counterexample family), Theorem 2 (LP upper bound), Table 2 evaluations (with square $s=2$ and rhombus $q=5$ repairs), Lemma 5 real form |
| [`TriangularGrid.lean`](Papers/arxiv_2603_05007/TriangularGrid.lean) | Planar triangular grid carrier `triangularGridGame`, abstract $s = 1, 2, 3$ block lemmas |
| [`TriangularGridBounds.lean`](Papers/arxiv_2603_05007/TriangularGridBounds.lean) | Toroidal carrier `toroidalTriangularGridGame`, Table 2 & Lemma 5 instantiation, planar & toroidal Theorem 3 ($s=1$) and Theorem 4 ($s=2$) |
| [`TriangularGridS3.lean`](Papers/arxiv_2603_05007/TriangularGridS3.lean) | Planar & toroidal Theorem 5 ($s = 3$, $n/28$) and dual $s = 1$ upper bound ($27n/28$) |
| [`SquareGrid.lean`](Papers/arxiv_2603_05007/SquareGrid.lean) | Planar & toroidal square grid carriers, Table 2 instantiation, Observation 6 ($s \in \{1, 4\}$), Theorem 7 ($s = 2$, $2n/3$, and dual $s = 3 \le n/3$) |
| [`SquareGridS3Base.lean`](Papers/arxiv_2603_05007/SquareGridS3Base.lean) | Recursive $3 \times 3$ fractal pairing and Theorem 8 ($s = 3$ pairing, $n/8 + o(n)$) |
| [`SquareGridS3.lean`](Papers/arxiv_2603_05007/SquareGridS3.lean) | $G_{3,5}$ Lemma (`scoreBreakerFirst 3 ≥ 2`) and Theorem 10 ($s = 3$, $2n/15$, dual $s = 2 \le 13n/15$) |
| [`RhombusGrid.lean`](Papers/arxiv_2603_05007/RhombusGrid.lean) | Planar & toroidal rhombus grid carriers (3 orientations), codegree $q = 5$ witness |
| [`RhombusGridS12.lean`](Papers/arxiv_2603_05007/RhombusGridS12.lean) | Planar & toroidal Theorem 11 ($s = 1$ pairing, $11n/12$) |
| [`RhombusGridS2.lean`](Papers/arxiv_2603_05007/RhombusGridS2.lean) | Planar & toroidal Theorem 12 ($s = 2$ pairing, $19n/36$, dual $s = 3 \le 17n/36$) |
| [`RhombusGridS3.lean`](Papers/arxiv_2603_05007/RhombusGridS3.lean) | Planar & toroidal Theorem 13 ($s = 3$ pairing, $7n/96$, dual $s = 2 \le 89n/96$) |
| [`RhombusGridS4.lean`](Papers/arxiv_2603_05007/RhombusGridS4.lean) | Canonical 6-star subgame, planar & toroidal Theorem 14 ($s = 4$, $n/78$, dual $s = 1 \le 77n/78$), toroidal Table 2 instantiation |
| [`HexagonalGrid.lean`](Papers/arxiv_2603_05007/HexagonalGrid.lean) | Planar & toroidal hexagonal grid carriers, Table 2 instantiation, Observation 15 ($s \in \{1, 2, 5, 6\}$) |
| [`HexagonalGridS3.lean`](Papers/arxiv_2603_05007/HexagonalGridS3.lean) | Flower pairing configuration and planar & toroidal Theorem 16 ($s = 3$, $3n/4$, dual $s = 4 \le n/4$) |
| [`HexagonalGridS4.lean`](Papers/arxiv_2603_05007/HexagonalGridS4.lean) | Planar & toroidal Theorem 18 ($s = 4$ pairing, $n/10$) |
| [`HexagonalGridS4Maker.lean`](Papers/arxiv_2603_05007/HexagonalGridS4Maker.lean) | Canonical $2 \times 2$ interior subgame, planar & toroidal Theorem 19 ($s = 4$, $n/6$) and Corollary 17 ($s = 3 \le 5n/6$) |

## Theorem Coverage

Every theorem, lemma, observation, corollary, and summary table in `main_journal.tex` (`arXiv:2603.05007v1`) is mapped below inside `namespace Papers.arxiv_2603_05007`:

| Source Item (`main_journal.tex`) | Description | Lean Declaration(s) |
| :--- | :--- | :--- |
| Obs 1 (`\label{obs:1}`, L151) | Duality $\mathrm{SC}(\mathcal{G}, s) = \lvert\mathcal{F}\rvert - \mathrm{SC}(\mathcal{G}, k-s+1) + O(\Delta)$ | `PositionalGame.obs_one_exact_duality`, `PositionalGame.obs_one_bounds` |
| Obs 2 (`\label{obs:2}`, L163) | Pairing restriction $\mathrm{SC}_2(\mathcal{G}, s) \le \mathrm{SC}(\mathcal{G}, s)$ | `PositionalGame.obs_two_pairingScore_le` |
| Thm 1 / compiled #3 (`\label{thm:ES}`, L249) | Erdős–Selfridge bounds at $s \in \{1, k\}$ (with Maker-first repair) | `PositionalGame.thm_ES_scoreBreakerFirst`, `PositionalGame.thm_ES_score_one`, `PositionalGame.thm_ES_score_k`, `esMakerFirstBoundedCounterexample_exceeds_unshifted_bound` |
| Thm 2 / compiled #4 (`\label{thm:upper_pairing}`, L261) | Probabilistic LP upper bound on $\mathrm{SC}_2(H, s)$ | `PositionalGame.thm_upper_pairing`, `IsPairingLPFeasible`, `pairingLPObjective` |
| Table 2 (`\label{tab:upper_bounds}`, L288) | LP upper bounds on the 4 grids (repaired at Square $s=2$ and Rhombus $q=5$) | `PositionalGame.table2_*`, `table2_square_s2_errata_witness`, `toroidalTriangularGridGame_table2`, `toroidalSquareGridGame_table2`, `toroidalRhombusGridGame_table2`, `toroidalHexagonalGridGame_table2` |
| Lemma 5 (`\label{lem:kodd}`, L322) | Odd $k$, $s = (k+1)/2$: $\mathrm{SC}(\mathcal{G}, s) = n/2 + O(\Delta)$ | `PositionalGame.lem_kodd_bounds`, `PositionalGame.lem_kodd_real_bounds`, `triangularGrid_score_s2_bounds`, `toroidalTriangularGrid_score_s2_bounds` |
| Thm 3 / compiled #6 (`\label{thm:scrp-trig-s1}`, L347) | Triangular $s = 1$: $3n/4 \le \mathrm{SC}_2$ | `thm_scrp_trig_s1`, `thm_scrp_trig_s1_torus`, `thm_scrp_trig_s1_planar`, `thm_scrp_trig_s1_planar_asymptotic` |
| Thm 4 / compiled #7 (`\label{thm:scrp-trig-s2}`, L385) | Triangular $s = 2$: $3n/8 \le \mathrm{SC}_2$ | `thm_scrp_trig_s2`, `thm_scrp_trig_s2_torus`, `thm_scrp_trig_s2_planar`, `thm_scrp_trig_s2_planar_asymptotic` |
| Thm 5 / compiled #8 (`\label{thm:Maker-s3}`, L437) | Triangular $s = 3$: $n/28 \le \mathrm{SC}_2$ (and dual $s = 1 \le 27n/28$) | `thm_Maker_s3`, `thm_Maker_s1_upper`, `thm_Maker_s3_torus`, `thm_Maker_s1_upper_torus`, `thm_Maker_s3_planar`, `thm_Maker_s3_planar_asymptotic`, `thm_Maker_s1_upper_planar`, `thm_Maker_s1_upper_planar_asymptotic` |
| Obs 6 / compiled #9 (`\label{obs:square-s14}`, L460) | Square $s \in \{1, 4\}$: $\mathrm{SC} = \mathrm{SC}_2 = n$ and $0$ | `obs_square_s14`, `toroidal_obs_square_s14` |
| Thm 7 / compiled #10 (`\label{thm:square-s2}`, L476) | Square $s = 2$: $2n/3 \le \mathrm{SC}_2$ (and dual $s = 3 \le n/3$) | `thm_square_s2`, `thm_square_s2_general`, `cor_square_s3_upper`, `toroidal_thm_square_s2` |
| Thm 8 / compiled #11 (`\label{thm:fractal-pairing}`, L499) | Square $s = 3$: $n/8 + o(n) \le \mathrm{SC}_2$ | `thm_fractal_pairing_pow`, `thm_fractal_pairing_planar`, `thm_fractal_pairing_asymptotic` |
| $G_{3,5}$ Lemma / compiled #12 (L534) | $2 \le \mathrm{SC}(G_{3,5}, 3)$ regardless of first player | `lem_G35_breakerFirst`, `lem_G35` |
| Thm 10 / compiled #13 (`\label{thm:SCsquares=3}`, L578) | Square $s = 3$: $2n/15 \le \mathrm{SC}$ (and dual $s = 2 \le 13n/15$) | `thm_SCsquares_eq_3`, `thm_SCsquares_eq_3_asymptotic` |
| Thm 11 / compiled #14 (`\label{thm:rhombus-pairing-s1}`, L604) | Rhombus $s = 1$: $11n/12 \le \mathrm{SC}_2$ | `thm_rhom_pairing_s1_torus`, `thm_rhom_pairing_s1_planar`, `thm_rhom_pairing_s1_planar_asymp` |
| Thm 12 / compiled #15 (`\label{thm:rhom-pairing-LB}`, L652) | Rhombus $s = 2$: $19n/36 \le \mathrm{SC}_2$ (and dual $s = 3 \le 17n/36$) | `thm_rhom_pairing_s2_torus`, `thm_rhom_s3_upper_torus`, `thm_rhom_pairing_s2_planar`, `thm_rhom_s2_planar`, `thm_rhom_s3_upper_planar`, `thm_rhom_s2_s3_planar_asymp` |
| Thm 13 / compiled #16 (`\label{thm:rhombus-pairing-s3}`, L712) | Rhombus $s = 3$: $7n/96 \le \mathrm{SC}_2$ (and dual $s = 2 \le 89n/96$) | `thm_rhom_pairing_s3_torus`, `thm_rhom_s2_upper_torus`, `thm_rhom_pairing_s3_planar`, `thm_rhom_s2_upper_planar`, `thm_rhom_s3_s2_planar_asymp` |
| Thm 14 / compiled #17 (`\label{thm:rhombus-maker-s4}`, L752) | Rhombus $s = 4$: $n/78 \le \mathrm{SC}$ (and dual $s = 1 \le 77n/78$) | `thm_rhom_maker_s4_torus`, `thm_rhom_s1_upper_torus`, `thm_rhom_maker_s4_planar`, `thm_rhom_s1_upper_planar`, `thm_rhom_s4_s1_planar_asymp` |
| Obs 15 / compiled #18 (`\label{obs:hexa-s1256}`, L778) | Hexagonal $s \in \{1, 2, 5, 6\}$: $\mathrm{SC} = \mathrm{SC}_2 = n$ and $0$ | `obs_hexa_s1256`, `obs_hexa_s1256_torus` |
| Thm 16 / compiled #19 (`\label{thm:hex-s3-pairing}`, L824) | Hexagonal $s = 3$: $3n/4 \le \mathrm{SC}_2$ (and dual $s = 4 \le n/4$) | `thm_hex_s3_pairing_nat`, `thm_hex_s3_pairing`, `thm_hex_s4_upper_of_flowerPairing`, `thm_hex_s3_pairing_torus`, `thm_hex_s3_pairing_planar` |
| Cor 17 / compiled #20 (`\label{cor:hex-s3-ub}`, L860) | Hexagonal $s = 3$: $\mathrm{SC} \le 5n/6$ | `cor_hex_s3_upper_torus`, `cor_hex_s3_upper_planar`, `thm_hex_s4_s3_planar_asymp` |
| Thm 18 / compiled #21 (`\label{thm:hex-s4-Maker-pairing}`, L903) | Hexagonal $s = 4$: $n/10 \le \mathrm{SC}_2$ | `thm_hex_s4_pairing_torus`, `thm_hex_s4_pairing_planar`, `thm_hex_s4_pairing_planar_asymptotic` |
| Thm 19 / compiled #22 (`\label{thm:hex-s4-Maker-nopairing}`, L928) | Hexagonal $s = 4$: $n/6 \le \mathrm{SC}$ | `thm_hex_s4_maker_torus`, `thm_hex_s4_maker_planar`, `thm_hex_s4_s3_planar_asymp` |

## Formalization Notes

Three statement discrepancies were identified and verified with explicit counterexamples and repaired bounds in [Formalization Notes](#formalization-notes):

1. **Theorem 1 (`\label{thm:ES}`, `main_journal.tex:249–252`)**: The Maker-first upper bound at $s = k$ requires an additive $+\Delta(\mathcal{F}) 2^{-k}$ first-move term (or Breaker-first play), witnessed by `Papers.arxiv_2603_05007.esMakerFirstCounterexample_exceeds_unshifted_bound` and `Papers.arxiv_2603_05007.esMakerFirstBoundedCounterexample_exceeds_unshifted_bound`.
2. **Table 1 & Table 2 — Square Grid $s = 2$ (`main_journal.tex:195, 297`)**: $p_{2, 4} = \mathbb{P}(\mathcal{B}(4, 1/2) \ge 2) = 11/16$ rather than $1/2$, making the true LP optimum $27/32 > 3/4$, witnessed by `Papers.arxiv_2603_05007.PositionalGame.table2_square_s2_errata_witness`.
3. **Table 1 & Table 2 — Rhombus Grid $q = 5$ Codegree (`main_journal.tex:198–199, 300–301`)**: Adjacent vertices $(0, 0)$ and $(1, 1)$ share $5$ unit rhombi rather than at most $2$ (`Papers.arxiv_2603_05007.toroidalRhombusGridGame_codegree_origin_one_one`, `Papers.arxiv_2603_05007.toroidalRhombusGridGame_not_hasMaxCodegree_two`, `Papers.arxiv_2603_05007.toroidalRhombusGridGame_hasMaxCodegree_five`), changing the LP upper bounds to $95n/96$ ($s = 1$) and $157n/192$ ($s = 2$).

This note documents statement discrepancies found while formalizing Eric Duchêne, Valentin Gledel, and Miloš Stojaković, *"Positional $s$-of-$k$ games"* (`main_journal.tex`, `arXiv:2603.05007v1`). Every counterexample witness and repaired theorem below is formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Theorem 1 (`\label{thm:ES}`, `main_journal.tex:249–252`): First-Move Term in Maker-First Erdős–Selfridge Upper Bound

### Discrepancy

Theorem 1 (`\label{thm:ES}`, compiled as Theorem 3 due to `\newtheorem{observation}[theorem]{Observation}`, citing Theorem 10 of Bagan et al., *Discrete Math.* 347 (2024), 113570) states for every $k$-uniform hypergraph $\mathcal{G} = (V, \mathcal{F})$ with $n = |\mathcal{F}|$ winning sets that

$$\mathrm{SC}(\mathcal{G}, k) \le n 2^{-k} \qquad \text{and} \qquad \mathrm{SC}(\mathcal{G}, 1) \ge n(1 - 2^{-k}).$$

Under the paper's convention that Maker plays first (`main_journal.tex:146`), the lower bound $\mathrm{SC}(\mathcal{G}, 1) \ge n(1 - 2^{-k})$ holds unconditionally, whereas the unshifted upper bound $\mathrm{SC}(\mathcal{G}, k) \le n 2^{-k}$ fails whenever Maker's opening move doubles the potential on the $\mathrm{deg}(m_0)$ hyperedges containing $m_0$. In particular, for any bounded maximum degree $\Delta = 2$ and arbitrarily large $n = 4m + 2$, Maker can strictly exceed $n 2^{-k}$.

### Verified Counterexamples & Sharp Repairs (`GeneralBounds.lean`)

1. **Minimal counterexample (`Papers.arxiv_2603_05007.esMakerFirstCounterexample_exceeds_unshifted_bound`)**: On `esMakerFirstCounterexample` ($V = \{0, 1, 2\}$, $\mathcal{F} = \{\{0, 1\}, \{0, 2\}\}$, $k = 2$, $n = 2$), Maker claims `0` on turn 1 and then one of `{1, 2}`, achieving $\mathrm{SC}(\mathcal{G}, 2) = 1 > 2 \cdot 2^{-2} = 1/2$.
2. **Infinite bounded-degree family (`Papers.arxiv_2603_05007.esMakerFirstBoundedCounterexample_exceeds_unshifted_bound`)**: For every $m \in \mathbb{N}$, `esMakerFirstBoundedCounterexample m` is the disjoint union of $m$ copies of $C_4$ and one cherry $P_3$, a $2$-uniform hypergraph with $n = 4m + 2$ edges and constant maximum degree $\Delta(\mathcal{F}) = 2$, for which Maker achieves $\mathrm{SC}(\mathcal{G}_m, 2) = m + 1 > (4m + 2) / 4 = n 2^{-k}$.
3. **Repaired forms**:
   - **Breaker-first exact bound (`Papers.arxiv_2603_05007.PositionalGame.thm_ES_scoreBreakerFirst`)**: $\mathrm{scoreBreakerFirst}(\mathcal{G}, k) \le n 2^{-k}$.
   - **Sharp Maker-first upper bound (`Papers.arxiv_2603_05007.PositionalGame.thm_ES_score_k`)**: $\mathrm{SC}(\mathcal{G}, k) \le (n + \Delta(\mathcal{F})) 2^{-k}$, which holds with equality on `esMakerFirstBoundedCounterexample m`.
   - **Maker-first $s = 1$ lower bound (`Papers.arxiv_2603_05007.PositionalGame.thm_ES_score_one`)**: $\mathrm{SC}(\mathcal{G}, 1) \ge n(1 - 2^{-k})$ holds unconditionally as stated.

---

### 2. Table 1 & Table 2 (`main_journal.tex:195, 297`): Square Grid $s = 2$ Pairing LP Value

### Discrepancy

In Table 2 (`\label{tab:upper_bounds}`, `main_journal.tex:297`), for the square grid ($k = 4, \ell = 4, q = 2$) at $s = 2$, the objective function is written as

$$m_0 + \frac{3}{4} m_2 + \frac{1}{2} m_4$$

with stated upper bound $\mathrm{SC}_2(\mathcal{G}_\square, 2) \le \frac{3}{4} n$ (repeated in Table 1, `main_journal.tex:195`). However, by the definition $p_{s, i} := \mathbb{P}(\frac{k - i}{2} + X_i \ge s)$ with $X_i \sim \mathcal{B}(i, 1/2)$ (`main_journal.tex:263`),

$$p_{2, 4} = \mathbb{P}(X_4 \ge 2) = \frac{\binom{4}{2} + \binom{4}{3} + \binom{4}{4}}{16} = \frac{6 + 4 + 1}{16} = \frac{11}{16} \ne \frac{1}{2}.$$

With $p_{2, 4} = \frac{11}{16}$, the linear program (\ref{eq:LP}) maximizes $m_0 + \frac{3}{4} m_2 + \frac{11}{16} m_4$ subject to $m_0 + m_2 + m_4 = 1$, $m_i \ge 0$, and $2 m_2 + 4 m_4 \ge 2$. At $(m_0, m_2, m_4) = (1/2, 0, 1/2)$, the objective attains $\frac{1}{2} + \frac{11}{32} = \frac{27}{32} > \frac{3}{4}$. (The complementary probability $\mathbb{P}(X_4 \le 2) = 11/16$ gives $\frac{5}{16}$ for $s = 3$, which is consistent with line 298.)

### Verified Witness & Repair (`GeneralBounds.lean`, `SquareGrid.lean`)

- **Witness (`Papers.arxiv_2603_05007.PositionalGame.table2_square_s2_errata_witness`)**: Proves `pairingWinProb 4 2 4 = 11 / 16` and constructs the feasible LP point $(m_0, m_2, m_4) = (1/2, 0, 1/2)$ with `IsPairingLPFeasible 4 4 2 m` and `pairingLPObjective 4 2 m = 27 / 32 > 3 / 4`.
- **Repaired bounds (`Papers.arxiv_2603_05007.PositionalGame.table2_square_s2`, `Papers.arxiv_2603_05007.toroidalSquareGridGame_table2`)**: Prove $\mathrm{SC}_2(\mathcal{G}, 2) \le \frac{27}{32} n$ in general for $(k, \ell, q) = (4, 4, 2)$ and concretely on `toroidalSquareGridGame R C` ($R, C \ge 3$).

---

### 3. Table 1 & Table 2 (`main_journal.tex:198–199, 300–301`): Rhombus Grid Maximum Codegree ($q = 5$)

### Discrepancy

Table 2 (`\label{tab:upper_bounds}`, `main_journal.tex:300–303`) applies Theorem 2 to the rhombus grid $\mathcal{G}_\lozenge$ ($k = 4, \ell = 12$) using the codegree parameter $q = 2$ (constraint $2 m_2 + 4 m_4 \ge \frac{4(12 - 2)}{12} = \frac{10}{3}$), yielding $\mathrm{SC}_2(\mathcal{G}_\lozenge, 1) \le \frac{23}{24} n$ and $\mathrm{SC}_2(\mathcal{G}_\lozenge, 2) \le \frac{71}{96} n$ (also listed in Table 1 at `main_journal.tex:198–199`; additionally, line 301 displays $\frac{1}{2} m_4$ instead of $\frac{11}{16} m_4$, although $\frac{71}{96} = \frac{1}{6} + \frac{5}{6} \cdot \frac{11}{16}$ corresponds to $p_{2,4} = \frac{11}{16}$ under $q = 2$).

However, in the three-orientation rhombus grid $\mathcal{G}_\lozenge$, the vertices $(0, 0)$ and $(1, 1)$ (a short grid edge across two triangles, appearing as a side or short diagonal in all three rhombus orientations) belong simultaneously to **five** distinct unit rhombi: `rhombusDir1 0 0`, `rhombusDir2 0 0`, `rhombusDir2 (-1) 0`, `rhombusDir3 0 0`, and `rhombusDir3 0 (-1)`, while no distinct pair of vertices belongs to more than $5$. Consequently, the true maximum codegree is $q = 5$, not $q = 2$, so the LP constraint of (\ref{eq:LP}) is $2 m_2 + 4 m_4 \ge \frac{4(12 - 5)}{12} = \frac{7}{3}$.

Under $q = 5$:
- For $s = 1$: the LP optimum of $m_0 + m_2 + \frac{15}{16} m_4$ is $\frac{95}{96}$ (attained at $m_0 = 0, m_2 = \frac{5}{6}, m_4 = \frac{1}{6}$), replacing $\frac{23}{24}$.
- For $s = 2$: the LP optimum of $m_0 + \frac{3}{4} m_2 + \frac{11}{16} m_4$ is $\frac{157}{192}$ (attained at $m_0 = \frac{5}{12}, m_2 = 0, m_4 = \frac{7}{12}$), replacing $\frac{71}{96}$.
- For $s = 3$ and $s = 4$: the LP optima $\frac{5}{16}$ and $\frac{1}{16}$ (attained at $m_4 = 1$) remain unaffected.

### Verified Witness & Repair (`RhombusGrid.lean`, `GeneralBounds.lean`, `RhombusGridS4.lean`)

- **Witness (`Papers.arxiv_2603_05007.toroidalRhombusGridGame_codegree_origin_one_one`, `Papers.arxiv_2603_05007.toroidalRhombusGridGame_not_hasMaxCodegree_two`, `Papers.arxiv_2603_05007.toroidalRhombusGridGame_hasMaxCodegree_five`)**: For all $R, C \ge 4$ on `toroidalRhombusGridGame R C`, prove `codegree (0, 0) (1, 1) = 5`, refute `HasMaxCodegree 2`, and establish `HasMaxCodegree 5`.
- **Repaired bounds (`Papers.arxiv_2603_05007.PositionalGame.table2_rhombus_q5_s1`, `Papers.arxiv_2603_05007.PositionalGame.table2_rhombus_q5_s2`, `Papers.arxiv_2603_05007.toroidalRhombusGridGame_table2`)**: Prove the valid $(k, \ell, q) = (4, 12, 5)$ LP bounds $\frac{95}{96} n$ ($s = 1$), $\frac{157}{192} n$ ($s = 2$), $\frac{5}{16} n$ ($s = 3$), and $\frac{1}{16} n$ ($s = 4$).

---

### 4. Minor Presentation Notes (`main_journal.tex:279`)

- **Proof of Theorem 2 (`\label{thm:upper_pairing}`, `main_journal.tex:279`)**: In the double-counting step, the displayed sums write $\sum_i |M_i| \ge (\ell - q) \cdot |V|$ and $\sum_i m_i \ge (\ell - q)\frac{k}{\ell}$, omitting the factor $i$ inside each sum; the theorem statement (`main_journal.tex:270`) and the formalized proof in `GeneralBounds.lean` (`empiricalPairingDist_isPairingLPFeasible`) include the weight $i$.
