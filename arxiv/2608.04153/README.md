# All Parallel Chip-Firing Games with $2|E|-|V|<|\sigma|<2|E|$ Have Period $2$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Daniel Wang and Nathan Lannan, *All parallel chip-firing games with $2|E|-|V|<|\sigma|<2|E|$ have period $2$* (`arXiv:2608.04153`, canonical TeX source `bjourdoc.tex`).

Every compiled definition, lemma, and theorem in `bjourdoc.tex` is formalized and verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems, zero conjecture axioms, and zero `sorry`s.

## Source & Attribution

- **Title**: *All parallel chip-firing games with $2|E|-|V|<|\sigma|<2|E|$ have period $2$*
- **Author(s)**: Daniel Wang, Nathan Lannan
- **Copyright**: Copyright © 2026 Daniel Wang, Nathan Lannan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.04153 (`arXiv:2608.04153v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Mathematical Structure

1. **Parallel Chip-Firing Foundations** (`PaperLib.Combinatorics.ChipFiring.Parallel.Defs` and `PaperLib.Combinatorics.ChipFiring.Parallel.Nonclumpy`):
   - Single-step firing indicator `SimpleGraph.chipFireInd`, synchronous parallel update `SimpleGraph.chipStep`, matrix-vector graph Laplacian update (`SimpleGraph.lapMatrix ℤ`), total chip conservation `SimpleGraph.chipCount_chipStep`, cumulative firing counts `SimpleGraph.chipCumFire`, and telescoping.
   - Bitar–Goles eventual periodicity (`SimpleGraph.chipPeriod`, `SimpleGraph.chipPreperiod`), Jiang's common firing count characterization on connected graphs (`SimpleGraph.chipCommonFire`, `SimpleGraph.chipActivity`), Kominers–Kominers non-abundance (`SimpleGraph.IsChipNonAbundant`), and Jiang's complementation involution (`SimpleGraph.chipComplement`).
   - Full proof of the Jiang–Scully–Zhang non-clumpiness theorem (`SimpleGraph.not_isChipClumpy_of_iterate_eq`, `SimpleGraph.not_isChipClumpy_attractor`) via connected-component restriction, backward Lindley excess, and parity-corrected quadratic Lyapunov descent, together with strict alternation and period `2` at activity `1/2` (`SimpleGraph.chipPeriod_eq_two_of_chipActivity_eq_half`).
2. **Paper Setting & Ji–Li–Wang Conjecture** (`Papers.arxiv_2608_04153.Setting`):
   - `JiLiWangConjecture` and Section 2 equations and cited lemmas (`\eqref{eq:indicator}`, `\eqref{eq:update}`, `\eqref{eq:telescoping}`, `\eqref{eq:complement}`).
3. **Prefix Height, Waiting Rounds & Edge Charge** (`Papers.arxiv_2608_04153.WaitingRound`):
   - `prefixHeight` (`\eqref{eq:prefix}`), `waitingRound` (`\label{lem:selection}`, `\eqref{eq:selected-waits}`, `\eqref{eq:selected-min}`), `edgeCharge` / `sym2EdgeCharge` (`\eqref{eq:edge-charge}`, `\eqref{eq:K-as-h}`), and nonpositivity under `2 * q < T`.
4. **Density Bounds & Tightness** (`Papers.arxiv_2608_04153.DensityBounds`):
   - Edge-charge summation bound `chipCount_le_add_sum_sym2EdgeCharge`, low-density bound `chipCount_le_of_chipActivity_lt_half`, high-density bound `two_mul_edges_le_chipCount_of_half_lt_chipActivity`, and tightness configurations `lowTightConfig` (`\sigma(v) = d_v - 1`) and `highTightConfig` (`\sigma(v) = d_v`).
5. **Main Theorem & Conjecture Resolution** (`Papers.arxiv_2608_04153.MainTheorem`, exported via `Papers.arxiv_2608_04153`):
   - `main_theorem`: for every finite connected simple graph `G = (V, E)` and initial chip configuration `σ : V → ℕ` with `2 * |E| - |V| < |σ| < 2 * |E|`, `G.chipPeriod σ = 2 ∧ G.chipActivity σ = 1 / 2`.
   - `jiLiWangConjecture_holds`: full proof of `JiLiWangConjecture`.
   - `main_theorem_witness_cycleFour`: explicit non-vacuity verification on `C_4`.
