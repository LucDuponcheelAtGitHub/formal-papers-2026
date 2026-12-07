# Finiteness of the Chromatic Number of Two-Dimensional Lacunary Integer Distance Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nabh Singh, *"Proof of the Finiteness of the Chromatic Number of Two-Dimensional Lacunary Integer Distance Graphs"* (`arXiv:2606.22539`; May 5, 2026).

## Formalization Notes

- Infinite displacement sequences are indexed over `ℕ` (`0`-based); any `1`-based sequence corresponds by the index shift `k ↦ d (k + 1)`.
- By `IsLacunary2D.strictMono_norm` and `IsLacunary2D.injective`, exponential Euclidean-norm growth from nonzero terms implies pairwise distinctness of all displacement vectors.
- All paper-specific declarations live inside `namespace Papers.arxiv_2606_22539`.

Source checked: `main-paper.tex` (`arXiv:2606.22539`, dated May 5, 2026; `SOURCE_LICENSE.txt` publication date June 21, 2026).

### 1. Theorem 1 (Section 3, `main-paper.tex` lines 244–255): Uniform separation across $k$

- **Compiled source statement**: Theorem 1 (*Broderick–Fishman–Kleinbock, lacunary matrix case*) assumes: *"Let $(M_k)_{k=1}^\infty$ be a lacunary sequence of real $m \times n$ matrices. Let $(Z_k)_{k=1}^\infty$ be a sequence of uniformly discrete subsets of $\mathbb{R}^m$. Then, the set $\widetilde{E}(M, Z) = \{\mathbf{x} \in \mathbb{R}^n : \inf_{k \ge 1} \mathrm{dist}(M_k \mathbf{x}, Z_k) > 0\}$ is nonempty."*
- **Note**: Interpreting *"sequence of uniformly discrete subsets"* literally as each $Z_k$ being individually uniformly discrete (`∀ k, Metric.IsUniformlyDiscrete (Z k)`) without requiring a uniform separation constant $\rho > 0$ independent of $k$ permits the pairwise separation of $Z_k$ to shrink to $0$ as $k \to \infty$, in which case $\widetilde{E}(M, Z)$ can be empty. (Broderick, Fishman, and Kleinbock's theorem requires a uniform separation lower bound across $k$; Proposition 1 of the paper applies Theorem 1 only with constant $Z_k = \mathbb{Z}$, which satisfies $\rho = 1$.)
- **Lean counterexample**: `Papers.arxiv_2606_22539.bfk_per_k_uniformly_discrete_counterexample` (in [`LacunaryChromatic.lean`](Papers/arxiv_2606_22539/LacunaryChromatic.lean), backed by `Real.lacunaryAvoidanceSet_inv_nat_eq_empty` in [`PaperLib/NumberTheory/LacunaryMatrix/Avoidance.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/DiophantineApproximation/LacunaryMatrix/Avoidance.lean)) takes the $1 \times 1$ lacunary matrix sequence $M_k = (2^k)$ (with $\|M_k\|_{\mathrm{op}} = 2^k$, positive initial norm $1$, and growth ratio $r = 2$) and the sequence
  $$Z_k = \{ m / (k + 1) : m \in \mathbb{Z} \} \subset \mathbb{R}.$$
  Each $Z_k$ is $(k+1)^{-1}$-uniformly discrete (`∀ k, Metric.IsUniformlyDiscrete (Z k)`), yet for every $x \in \mathbb{R}$, $\mathrm{dist}(2^k x, Z_k) \le \frac{1}{2(k+1)} \to 0$, so `Matrix.lacunaryAvoidanceSet M Z = ∅`.
- **Amended formalization**: `Papers.arxiv_2606_22539.bfk_lacunary_matrix` (via `Matrix.nonempty_lacunaryAvoidanceSet`) adds the uniform separation hypothesis `∃ ρ : ℝ, ∀ k : ℕ, Metric.IsUniformlyDiscreteWith ρ (Z k)` (where `Metric.IsUniformlyDiscreteWith ρ s` includes `0 < ρ` and pairwise separation `≥ ρ`).
- **Scope note on initial norm and downstream results**: Consistent with Definition 1 ($\mathbf{d}_k \neq \mathbf{0}$), `Matrix.IsLacunaryMatrixSeq M` also encodes the standard nonzero leading-norm assumption $0 < \|M_0\|_{\mathrm{op}}$. Proposition 1 (`isLonely_of_isLacunary2D`) and Theorem 2 (`chromaticNumber_ne_top_of_isLacunary2D`) apply Theorem 1 solely to the constant uniformly $1$-separated sequence $Z_k = \mathbb{Z}$ and hold as stated.

## Source & Attribution

- **Title**: *Proof of the Finiteness of the Chromatic Number of Two-Dimensional Lacunary Distance Graphs* (preprint manuscript title: *Proof of the Finiteness of the Chromatic Number of Two-Dimensional Lacunary Integer Distance Graphs*)
- **Author(s)**: Nabh Singh
- **Copyright**: Copyright © 2026 Nabh Singh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.22539 (`arXiv:2606.22539v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, and theorems in `main-paper.tex` are formalized and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Torus-bin colouring lemma (Section 2)**: proved directly using `UnitAddTorus (Fin 2)` and an explicit partition of $[0, 1)^2$ into $M^2$ half-open square bins with $M = \lfloor 2/\delta \rfloor + 1$.
- **Broderick–Fishman–Kleinbock lacunary matrix theorem (Section 3, Theorem 1)**: proved constructively under standard Lean axioms via nested coordinate subcubes and an orthogonal Fubini slice measure estimate (`PaperLib.NumberTheory.LacunaryMatrix`). Theorem 1 is formalized with a uniform separation lower bound $\rho > 0$ across all $k$ (`Metric.IsUniformlyDiscreteWith ρ (Z k)`), since per-$k$ uniform discreteness alone allows an empty avoidance set; see `## Formalization Notes` and `bfk_per_k_uniformly_discrete_counterexample`.
- **Proposition 1 and Main Theorem (Sections 3–4, Theorem 2)**: apply Theorem 1 solely to the constant target sequence $Z_k = \mathbb{Z}$ (uniformly $1$-separated) and hold unconditionally under standard Lean axioms.

## Module Structure & Source Correspondence

| Module | Source Location | Key Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2606_22539.lean`](Papers/arxiv_2606_22539/) | Umbrella export | Re-exports `Defs`, `TorusBinColoring`, `LacunaryChromatic` |
| [`Defs.lean`](Papers/arxiv_2606_22539/Defs.lean) | Section 1 (`main-paper.tex` lines 33–58), Section 2 (lines 60–80) | `toEuclidean`, `intDistanceGraph`, `IsLacunary2D`, `IsLonelyWith`, `IsLonely` |
| [`TorusBinColoring.lean`](Papers/arxiv_2606_22539/TorusBinColoring.lean) | Section 2 (Lemma 1, `main-paper.tex` lines 84–238) | `torusMap`, `torusBinColor`, `dist_torusMap_ge_of_adj`, `torusBinColoring`, `colorable_of_isLonelyWith`, `chromaticNumber_le_of_isLonelyWith` |
| [`LacunaryChromatic.lean`](Papers/arxiv_2606_22539/LacunaryChromatic.lean) | Section 3 (Theorem 1, Proposition 1, lines 244–342) and Section 4 (Theorem 2, lines 346–374) | `bfk_lacunary_matrix`, `bfk_per_k_uniformly_discrete_counterexample`, `isLonely_of_isLacunary2D`, `exists_colorable_of_isLacunary2D`, `chromaticNumber_lt_top_of_isLacunary2D`, `chromaticNumber_ne_top_of_isLacunary2D`, `isLacunary2D_two_three_pow`, `chromaticNumber_intDistanceGraph_two_three_pow_ne_top` |

Supporting reusable results on lacunary operator/matrix sequences and avoidance sets live in `PaperLib.NumberTheory.LacunaryMatrix` (`PaperLib/NumberTheory/LacunaryMatrix/Defs.lean` and `Avoidance.lean`).
