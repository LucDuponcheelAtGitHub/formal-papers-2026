# Almost-Uniform Bayesian Convergence to the Truth Is Not Characterized by Countable Additivity on Conditional Hitting Times (`arXiv:2609.20683`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None.

All definitions, lemmas, propositions, corollaries, and theorems in `main.tex` (`arXiv:2609.20683`) are formalized faithfully under standard Lean axioms with no mathematical discrepancies identified in the source text.

## Source & Attribution

- **Title**: *Almost-Uniform Bayesian Convergence to the Truth Is Not Characterized by Countable Additivity on Conditional Hitting Times*
- **Author(s)**: M. Ali Khan, Arthur Paul Pedersen, Maxwell B. Stinchcombe
- **Copyright**: Copyright © 2026 M. Ali Khan, Arthur Paul Pedersen, Maxwell B. Stinchcombe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.20683 (`arXiv:2609.20683v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the complete mathematical content of `arXiv:2609.20683` (`main.tex`) on Cantor space `ℕ → Bool` equipped with its product topology and Borel $\sigma$-algebra, using finitely additive probability charges (`MeasureTheory.BoundedCharge (ℕ → Bool)`), Borel probability measures (`MeasureTheory.Measure (ℕ → Bool)`), the fair-coin measure (`MeasureTheory.fairCoinMeasure`), and ultrafilters on `ℕ` (`Ultrafilter ℕ`).

All definitions, lemmas, propositions, corollaries, theorems, and mathematical remarks in Sections 2–8 are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or megatheorems. All declarations live inside `namespace Papers.arxiv_2609_20683`.

## Indexing Convention

The paper indexes coordinates, observation times, shells, distinguished paths, and dyadic blocks starting at `1`. In Lean (`ℕ = {0, 1, 2, ...}`):

- Length-`n` cylinders `PiNat.cylinder ω n` match $[\omega \upharpoonright n]$ directly (with `n = 0` giving `Set.univ`).
- Hitting-time events start at observation time `n = 1`: `firstHitEvent P A δ k` represents $D_{k+1}(A, \delta)$, `partialHitUnion P A δ N` represents $O_N(A, \delta) = \bigcup_{n=1}^N C_n(A, \delta)$, and `totalHitUnion P A δ` represents $O(A, \delta) = \bigcup_{n=1}^\infty C_n(A, \delta)$.
- Shells, distinguished paths, weights, blocks, and diffuse fractions are 0-indexed: `shell k`, `distinguishedPath k`, `shellWeight k = 2^{-(k+1)}`, `block i`, and `etaSeq k = 1 / (blockIndex k + 2)` correspond to $S_{k+1}$, $d_{k+1}$, $t_{k+1}$, $I_{i+1}$, and $\eta_{k+1}$ in the paper.

## Module Map

| Module | Paper Section(s) | Key Results Formalized |
|:--- |:--- |:--- |
| [`Papers/arxiv_2609_20683/Basic.lean`](Papers/arxiv_2609_20683/Basic.lean) | §2.1–2.2, §5.3 (`def:ultrafilter`) | Finite-information $\sigma$-algebras (`lem:finite-info`), probability charges, cylinder positivity (`eq:posi`), elementary posteriors (`eq:posterior`), free ultrafilters |
| [`Papers/arxiv_2609_20683/Convergence.lean`](Papers/arxiv_2609_20683/Convergence.lean) | §2.3–2.4 | Almost-uniform and almost-sure convergence (`def:au-general`, `def:convergence`), clopen approximation (`def:approx`), conditional hitting times (`def:cht`, `eq:cht-continuity`), AU $\Rightarrow$ AS |
| [`Papers/arxiv_2609_20683/Necessity.lean`](Papers/arxiv_2609_20683/Necessity.lean) | §3–4 | Tail control (`lem:au-tail`), necessity of approximation and CHT (`prop:necessity`), Lévy upward theorem & Egorov (`lem:standard-facts`), Borel regularity (`lem:regularity`), clopen approximation (`lem:clopen-regular`), weak quantifier-order bound (`eq:weak-quantifiers`) |
| [`Papers/arxiv_2609_20683/Ultrafilter.lean`](Papers/arxiv_2609_20683/Ultrafilter.lean) | §5.3 | Ultrafilter limits (`eq:ulimit`), dyadic block partition (`lem:partition`), block filter (`def:blockfilter`, `lem:blockfilter`), sequence resisting diagonalization (`lem:diagonal-ultrafilter`), Fréchet and P-point obstructions (`rem:frechet`, `rem:ppoint`) |
| [`Papers/arxiv_2609_20683/Construction.lean`](Papers/arxiv_2609_20683/Construction.lean) | §5.2, §5.4–5.7 | Shell geometry and shell measures (`lem:nu`), atom posterior bound (`lem:atom`), ultrafilter probability (`lem:u-properties`), mixed charges (`prop:basic-properties`), shell estimate (`cor:shell`), countably additive companion (`lem:companion`) |
| [`Papers/arxiv_2609_20683/MainCounterexample.lean`](Papers/arxiv_2609_20683/MainCounterexample.lean) | §6 | Approximation (`prop:approximation`), CHT (`prop:cht`), no-atoms obstruction (`prop:noatom`), uncountable fair-coin family (`cor:nielsen-thm5`) and Borel-ultrafilter pullback (`rem:nielsen-thm5`), failure of almost-uniform convergence (`prop:not-au`), CHT forces almost-sure convergence (`prop:cht-as`, `prop:as`), main refutation (`thm:counterexample`) |
| [`Papers/arxiv_2609_20683/Existence.lean`](Papers/arxiv_2609_20683/Existence.lean) | §7 | Uniqueness from agreement on open sets (`prop:open-uniqueness`), singleton extension set (`cor:singleton-extension`), failure of the proposed extension formula (`eq:bad-extension`), uncountable almost-uniformly convergent family (`thm:positive`) |
| [`Papers/arxiv_2609_20683/ASLearning.lean`](Papers/arxiv_2609_20683/ASLearning.lean) | §8 | Almost-sure learning vs. countable additivity conjecture (`conj:as-iff-ca`), classical forward direction, elementary merely finitely additive counterexample with exact finite-data companion agreement (`thm:as-learning-not-ca`) |
| [`Papers/arxiv_2609_20683.lean`](Papers/arxiv_2609_20683/) | Umbrella | Re-exports all eight modules of the formalization |

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2609_20683'
lake exe axioms --module 'Papers.arxiv_2609_20683'
```
