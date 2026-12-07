# Formalization of `arXiv:2609.20018`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Shida Cao, Bin Zhou, and Guang-Ren Duan, *Determination of the output injection of invertible linear systems for guaranteeing a regular relative degree* (`arXiv:2609.20018`, compiled source `LAA-submission.tex`).

## Source & Attribution

- **Title**: *Determination of the output injection of invertible linear systems for guaranteeing a regular relative degree*
- **Author(s)**: Shida Cao, Bin Zhou, Guang-Ren Duan
- **Copyright**: Copyright © 2026 Shida Cao, Bin Zhou, Guang-Ren Duan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.20018 (`arXiv:2609.20018v1`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, lemma, proposition, theorem, and numerical verification in `LAA-submission.tex` (Sections 2–5 and the Appendix) is formalized inside `namespace Papers.arxiv_2609_20018` on top of canonical reusable control-theoretic and matrix-theoretic carriers in `PaperLib`. All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms. A minor display sign typo in the Section 4 Step 7 general gain matrix (`LAA-submission.tex:1476`, `-a` vs `+a`) is documented under `## Formalization Notes` below, with both a counterexample disproof (`Papers.arxiv_2609_20018.examplePrintedL_not_satisfies_equations`, `Papers.arxiv_2609_20018.examplePrintedL_not_hasRegularRelativeDegree`) for `a ≠ 0` and a sharp repair (`Papers.arxiv_2609_20018.exampleRepairedL`) for all `a : ℚ`.

## Formalization Notes

One minor display typo was identified in `LAA-submission.tex` (`arXiv:2609.20018`) and formalized with an explicit counterexample and sharp repair under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Section 4, Step 7 — sign typo in displayed general Luenberger gain (`LAA-submission.tex:1476`, `arXiv:2609.20018`)**:
   - **Source statement**: In Step 7, the linear constraint $l_{51} - l_{91} = 0$ is derived at lines 1468 and 1472, after which the displayed general form of $L$ at lines 1475–1479 prints $l_{51} = a$ and $l_{91} = -a$ for arbitrary $a \in \mathbf{R}$.
   - **Counterexample**: `Papers.arxiv_2609_20018.examplePrintedL_not_satisfies_equations` and `Papers.arxiv_2609_20018.examplePrintedL_not_hasRegularRelativeDegree` (`Papers/arxiv_2609_20018/NumericalExample.lean`) prove that for every $a \ne 0$, the literally displayed matrix `examplePrintedL a` fails the linear Luenberger equations (`\label{eqn: example n=9 m=3 solve L}`, `LAA-submission.tex:1422`) and fails to admit any rational output transformation $T_y \in \mathbb{Q}^{3 \times 3}$ yielding a regular relative degree for `(A + examplePrintedL a * C, B, Ty * C)` (at $a = 0$, `-0 = 0`, so `exampleL = examplePrintedL 0` satisfies both).
   - **Formalization repair**: `Papers.arxiv_2609_20018.exampleRepairedL` sets $l_{91} = a$ to satisfy $l_{51} - l_{91} = 0$; `Papers.arxiv_2609_20018.exampleRepairedL_satisfies_equations`, `Papers.arxiv_2609_20018.exampleRepairedL_hasRegularRelativeDegreeWith`, and `Papers.arxiv_2609_20018.exampleRepairedL_hasRegularRelativeDegree` establish that `(A + exampleRepairedL a * C, B, R_1 * C)` satisfies the linear Luenberger equations and achieves regular relative degree `![1, 3, 5]` for every $a \in \mathbb{Q}$.

## Module Inventory

### Paper Modules (`Papers/arxiv_2609_20018/`)

- [`Papers/arxiv_2609_20018.lean`](Papers/arxiv_2609_20018/): Root module re-exporting all seven paper modules below.
- [`BlockSlice.lean`](Papers/arxiv_2609_20018/BlockSlice.lean): First- and second-order backward differences `∇`, `∇²`, partition prefix/range sums, extraction matrices `Φ_{p ~ q}`, `Ψ_{q₁ ~ q₂}`, `Φ_p`, `Ψ_q`, and block-slice operator `X|_{p₁ ~ p₂}^{q₁ ~ q₂}`.
- [`Operators.lean`](Papers/arxiv_2609_20018/Operators.lean): Output-injection transformation matrix `Ω_o^{[i]}(L)`, block multipliers `R`, `S_j(L)`, `S(L)`, recursive auxiliary blocks `H_i` with nonsingularity of stacked `H`, output-injection power expansion (Lemma 11), and skew-lower Hankel factorization (Lemma 12).
- [`CaseLowIndex.lean`](Papers/arxiv_2609_20018/CaseLowIndex.lean): Minimal invertibility index `nSharp` (`n_i^*`), Proposition 1 (`exists_outputInjection_hasRegularRelativeDegree_iff`), Remark 4 (`rmk4_item1`–`rmk4_item3`), Proposition 2 (`n_i^* = 1`), Lemma 7 (`outputControllabilityIndex_eq_two_of_nSharp_eq_two`), Proposition 3, Theorem 1, and Proposition 4 (`n_i^* = 2`).
- [`Preparation.lean`](Papers/arxiv_2609_20018/Preparation.lean): Partition `ψ_i = ∇ φ_i^{[i]}` (`psiOfInvertibility`), admissible `(F, RBlocks)` multiplier existence (`exists_admissible_hankel_blocks`, `exists_admissibleRMultiplier`), linear matrix equations `LuenbergerCondition`, Section 5.1 specializations of Lemmas 8–12, inverse operator `Π_o^{[i]}(L)` (`piObs`), and the fundamental Markov relation (`extract_outputInjection_markov_relation`).
- [`MainResults.lean`](Papers/arxiv_2609_20018/MainResults.lean): Section 3.2 and Sections 5.2–5.3 results for `n_i^* ≥ 3`: Markov block upper-triangularization, Theorem 2 (`hasRegularRelativeDegree_add_mul_right_iff_luenbergerCondition`, plus existential instantiation `exists_luenbergerCondition_of_isInvertibleMimoSystem`), Theorem 3 (`hasRegularRelativeDegree_add_mul_right_mul_left_iff`), Proposition 5 (`hasRegularRelativeDegree_add_mul_right_iff_of_luenbergerCondition`), and Proposition 6 (`relativeDegree_card_filter_eq_psi`, `relativeDegree_card_filter_eq_psi_of_eq`).
- [`NumericalExampleSetup.lean`](Papers/arxiv_2609_20018/NumericalExampleSetup.lean): Section 4 concrete `9 × 9`, `9 × 3`, `3 × 9` rational system `(A, B, C)` verifying Steps 1–5 (`n_i^* = 5`, `ψ = ![1, 0, 1, 0, 1]`, `F`, `R`, `R_1`, and `T_y = P U R_1`).
- [`NumericalExample.lean`](Papers/arxiv_2609_20018/NumericalExample.lean): Section 4 Steps 6–7 linear constraints on `L`, display sign-typo disproof (`examplePrintedL`) for `LAA-submission.tex:1476` when `a ≠ 0`, and general-`a` joint satisfiability witness (`exampleRepairedL`) achieving regular relative degree `![1, 3, 5]`.

### Reusable Upstream Modules (`PaperLib/`)

- `PaperLib.LinearAlgebra.Matrix.BlockHankelRref`: Block skew lower-triangular Hankel matrices, RREF rank invariants (Lemma 5), and prescribed diagonal-block left multipliers (Lemma 6).
- `PaperLib.Optimization.Control.MimoRelativeDegree`: MIMO row/vector/regular relative degree, coupling matrix `Γ`, output controllability and invertibility matrices, invertibility indices, system invertibility, and invariance lemmas (Lemma 2).
- `PaperLib.Optimization.Control.MimoInvertibility`: Sain–Massey invertibility criterion and invertibility index monotonicity/bounds (Lemma 1).
- `PaperLib.Optimization.Control.MimoOutputTransform`: Invertible block upper-triangular matrices, output controllability index `n_oc^*`, RREF/block-upper parameterization (Lemmas 8–9), row-space disjointness (Lemma 10), and output-transformation rank criterion (Lemma 3).
- `PaperLib.Optimization.Control.MorseNormalForm`: Prime integrator chains, Morse normal form (Lemma 4, building on `PaperLib.LinearAlgebra.RealJordan.NormalForm`), and regularizability via output injection iff invertible (Proposition 1).

## Verification

```bash
lake build \
  PaperLib.LinearAlgebra.Matrix.BlockHankelRref \
  PaperLib.Optimization.Control.MimoRelativeDegree \
  PaperLib.Optimization.Control.MimoInvertibility \
  PaperLib.Optimization.Control.MimoOutputTransform \
  PaperLib.Optimization.Control.MorseNormalForm
lake exe runLinter --no-build \
  PaperLib.LinearAlgebra.Matrix.BlockHankelRref \
  PaperLib.Optimization.Control.MimoInvertibility \
  PaperLib.Optimization.Control.MimoOutputTransform \
  PaperLib.Optimization.Control.MimoRelativeDegree \
  PaperLib.Optimization.Control.MorseNormalForm
lake exe module-system 'Papers.arxiv_2609_20018' \
  PaperLib.LinearAlgebra.Matrix.BlockHankelRref \
  PaperLib.Optimization.Control.MimoInvertibility \
  PaperLib.Optimization.Control.MimoOutputTransform \
  PaperLib.Optimization.Control.MimoRelativeDegree \
  PaperLib.Optimization.Control.MorseNormalForm
```
