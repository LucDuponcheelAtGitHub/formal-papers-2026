# Orthograph Related to Mutual (Strong) Numerical Radius Orthogonality (`arXiv:2610.33422`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of every compiled definition, proposition, theorem, corollary, and proof
across Sections 1–5 of Shaoxing Sun, Jinchuan Hou, and Xiaofei Qi, *Orthograph related to mutual
(strong) numerical radius orthogonality on operator algebra* (`arXiv:2610.33422v1`), located in
`namespace Papers.arxiv_2610_33422`.

All declarations are proved with zero `sorry`s strictly **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or unproven hypotheses.

## Source & Attribution

- **Title**: *Orthograph related to mutual (strong) numerical radius orthogonality on operator algebra*
- **Author(s)**: Shaoxing Sun, Jinchuan Hou, Xiaofei Qi
- **Copyright**: Copyright © 2026 Shaoxing Sun, Jinchuan Hou, Xiaofei Qi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.33422v1 (`arXiv:2610.33422v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Notes

- **Verified scope**: All compiled definitions, propositions, lemmas, claims, corollaries, and main
  theorems of `orthograph-SQH.tex` are formalized unconditionally
  under standard Lean axioms on canonical inner-product-space, bounded-operator, matrix,
  self-adjoint/Hermitian, numerical-range, and projective-orthograph carriers from `Mathlib` and
  `PaperLib`.

## Module Map

| Module | Paper Section | Key Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2610_33422.lean` | Root umbrella | Public re-export of all paper modules |
| `Papers/arxiv_2610_33422/Defs.lean` | §1 & §4 (`NI₁`, `NI₂`) | `unitSphere`, `BoundedOp`, `SelfAdjointOp`, `ComplexMat`, `HermitianMat`, `nonInvertibleSet`, `nonInvertibleMatTwoOne`, `nonInvertibleMatTwoTwo`, `opNumRadiusGraph`, `saStrongNumRadiusGraph`, `matStrongNINumRadiusGraph`, `hermStrongNumRadiusGraph` |
| `Papers/arxiv_2610_33422/Properties.lean` | §2 (Propositions 2.1–2.9, Corollary 2.5) | `prop_1_1`, `prop_2_0`, `prop_2_1`, `matTwo_sq_eq_zero_rankOne_decomp`, `prop_2_01_i`, `prop_2_01_ii`, `prop_2_01_iii`, `cor_2_011`, `prop_4_1`, `prop_2_3`, `prop_2_4`, `prop_3_1_of_normaloid`, `prop_3_1_selfAdjoint_separation` |
| `Papers/arxiv_2610_33422/DimTwoNumGraph.lean` | §3 (Theorem 3.1, Propositions 3.2–3.5) | `prop_6_1`, `prop_4_2`, `prop_6_2`, `prop_7_1`, `claim_prop6_3`, `thm_3_1_mat`, `thm_3_1_herm` |
| `Papers/arxiv_2610_33422/MatrixStrongGraphHighDim.lean` | §4 (`n ≥ 3`, Proposition 4.1, Theorems 4.2–4.3) | `prop_4_3`, `thm_4_2_connected`, `thm_4_2_isolated_iff`, `thm_4_2_components`, `thm_4_3_diam_le_four` |
| `Papers/arxiv_2610_33422/MatrixStrongGraphTwoDimDecomp.lean` | §4 (`n = 2`, Proposition 4.4) | `singular_finTwo_rankOne_decomp`, `singular_finTwo_unitNorm_rankOne_decomp`, `prop_3_2_i`, `prop_3_2_ii` |
| `Papers/arxiv_2610_33422/MatrixStrongGraphTwoDimProps.lean` | §4 (`n = 2`, Propositions 4.6–4.7) | `prop_3_4`, `prop_3_5` |
| `Papers/arxiv_2610_33422/MatrixStrongGraphTwoDim.lean` | §4 (`n = 2`, Theorems 4.5, 4.8) | `thm_3_3_isolated_iff`, `thm_3_3_connected`, `thm_3_3_components`, `thm_3_6` |
| `Papers/arxiv_2610_33422/SelfAdjointStrongProps.lean` | §5 (Proposition 5.1) | `basisWitnessSelfAdjoint`, `basisWitnessVertex`, `claim_5_1_1`, `claim_5_1_2`, `claim_5_1_3`, `prop_5_1_rank_ge_three`, `prop_5_1_rank_eq_three` |
| `Papers/arxiv_2610_33422/SelfAdjointStrongDiam.lean` | §5 (Theorem 5.2) | `thm_5_2_rank_ge_four`, `thm_5_2_rank_eq_three` |
| `Papers/arxiv_2610_33422/SelfAdjointStrongComponents.lean` | §5 (Theorems 5.3–5.4) | `thm_5_3_connected`, `thm_5_3_isolated_iff`, `thm_5_3_components`, `hermTwoRankOneSet`, `thm_5_4_isolated_iff`, `thm_5_4_components`, `thm_5_4_diam_eq_one` |

## Upstream Reusable Modules

The formalization reuses shared, paper-independent foundations in:
- `Mathlib.Combinatorics.SimpleGraph.Diam`
- `PaperLib.Analysis.InnerProductSpace.NumericalRange`
- `PaperLib.Analysis.NormedSpace.Orthogonality`
- `PaperLib.Analysis.CStarAlgebra.StrongBirkhoff`
- `PaperLib.Analysis.Matrix.NumericalRange`
- `PaperLib.Analysis.Matrix.NumericalRangeTwo`
- `PaperLib.Analysis.InnerProductSpace.NumericalRadiusOrthogonality.{Defs,Graphs,Characterizations,TwoDimNum,TwoDimNilpotent,TwoDimStrong}`

## Build Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2610_33422
```

## Formalization Notes

The following notes document minor proof adjustments and source-file conventions encountered while
formalizing Shaoxing Sun, Jinchuan Hou, and Xiaofei Qi, *Orthograph related to mutual (strong)
numerical radius orthogonality on operator algebra* (`arXiv:2610.33422v1`, `orthograph-SQH.tex`):

- **Bloch-sphere proof note (Theorem 3.1, `claim_prop6_3`)**: Both the intermediate claim
  (`A ⊥⊥_w C ⊥⊥_w B → C = 0` for the witness pair `A = !![5, i; i, 1]`, `B = !![2, 1; 0, 4]`)
  and Theorem 3.1 (`Diam Γ(M₂(ℂ), ⊥⊥_w) = 3`, `Diam Γ(ℍ₂, ⊥⊥_w) = 2`) are true and proved in full.
  In the informal preprint (`orthograph-SQH.tex`, Case 1 of Theorem 3.1, lines 501–505), the
  argument assumes that any `C` whose numerical range `W(C)` has nonzero center attains `w(C)` on
  a unique unit ray, which fails in general (for example, `diag(1 + 2i, 1 - 2i)`);
  `claim_prop6_3_c11_ne_zero` replaces Case 1 with an unconditional Bloch-sphere extremal analysis
  while keeping the exact compiled claim and Theorem 3.1 statements unchanged.
- **Uncompiled LaTeX block (between Proposition 4.7 and Theorem 4.8)**: In `orthograph-SQH.tex`
  (lines 773–777), a standalone proposition stating that there exist two vertices in
  `Γ(NI(M₂(ℂ)), ⊥⊥_w^s)` at distance greater than `3` is wrapped inside `\if false ... \fi` and
  does not appear in the compiled paper. Its mathematical content is directly proved inside
  Theorem 4.8 (`thm_3_6`).
