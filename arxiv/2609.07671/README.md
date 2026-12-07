# On Minimax Optimality and Uniqueness of Fixed-Step First-Order Methods for Smooth Convex Optimization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Benjamin Grimmer, Sunghyeon Jo, and Chanwoo Park, *"On Minimax Optimality and Uniqueness of Fixed-Step First-Order Methods for Smooth Convex Optimization"* (`arXiv:2609.07671`).

## Source & Attribution

- **Title**: *On Minimax Optimality and Uniqueness of Fixed-Step First-Order Methods for Smooth Convex Optimization*
- **Author(s)**: Benjamin Grimmer, Sunghyeon Jo, Chanwoo Park
- **Copyright**: Copyright © 2026 Benjamin Grimmer, Sunghyeon Jo, Chanwoo Park (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.07671 (`arXiv:2609.07671v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, and appendix proofs in `arXiv:2609.07671` (26 main lemmas, propositions, and theorems plus Appendices A–E) are formalized without `sorry` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized theorems or open-conjecture assumptions.

- **Normalization**: Matching the paper's normalization ($L = R = 1$), `probClassDist`, `probClassSubopt`, and the worst-case functionals normalize smoothness $L = 1$ and initial distance/suboptimality bound $R = 1$, while `IsSmoothConvex L` and `fixedStepIterScaled L` preserve arbitrary positive smoothness parameters.
- **Horizon generality**: Main statements hold for all `N : ℕ` (including `N = 0` for single-step methods, strictly generalizing `N ≥ 1`), with exact minimax rates and uniqueness established whenever `d ≥ N + 2`, and asymptotic rates $\Theta(1/N^2)$ and $\Theta(1/N^4)$ proven on `Filter.atTop`.

## Main Theorems

- **Theorem 1.1 (Minimax optimality and uniqueness of OGM, `Papers/arxiv_2609_07671/OGM.lean`)**:
  - `minimaxDistToSubopt_eq_ogmRate`: for `N + 2 ≤ d`, `minimaxDistToSubopt N d = ogmRate N`.
  - `worstCaseDistToSubopt_eq_minimax_iff_eq_ogmMatrix`: a fixed-step method `W ∈ fixedStepMethods N` achieves `minimaxDistToSubopt N d` if and only if `W = ogmMatrix N`.
  - `minimaxDistToSubopt_isTheta`, `minimaxDistToSubopt_isTheta_of_eventually_ge`: asymptotic $\Theta(1/N^2)$ decay.
- **Theorem 1.2 (Minimax optimality and uniqueness of OGM-G, `Papers/arxiv_2609_07671/OGMG.lean`)**:
  - `minimaxSuboptToGrad_eq_ogmRate`: for `N + 2 ≤ d`, `minimaxSuboptToGrad N d = ogmRate N`.
  - `worstCaseSuboptToGrad_eq_minimax_iff_eq_ogmgMatrix`: a fixed-step method `W ∈ fixedStepMethods N` achieves `minimaxSuboptToGrad N d` if and only if `W = ogmgMatrix N`.
  - `minimaxSuboptToGrad_isTheta`, `minimaxSuboptToGrad_isTheta_of_eventually_ge`: asymptotic $\Theta(1/N^2)$ decay.
- **Theorem 1.3 (Minimax optimality and uniqueness of Lemniscate acceleration, `Papers/arxiv_2609_07671/Lemniscate.lean`)**:
  - `minimaxDistToGrad_eq_lemniRate`: for `N + 2 ≤ d`, `minimaxDistToGrad N d = lemniRate N`.
  - `worstCaseDistToGrad_eq_minimax_iff_eq_lemniMatrix`: a fixed-step method `W ∈ fixedStepMethods N` achieves `minimaxDistToGrad N d` if and only if `W = lemniMatrix N`.
  - `minimaxDistToGrad_isTheta`, `minimaxDistToGrad_isTheta_of_ge`: asymptotic $\Theta(1/N^4)$ decay.

## Module Map

### Paper Modules (`Papers/arxiv_2609_07671/`)

| Module | Contents | Source Reference |
| :--- | :--- | :--- |
| `Defs.lean` | Smooth convex classes, fixed-step iterations, minimax objectives, primal and compact-dual PEPs | Sections 1–2, 4–5 |
| `PrimalPep.lean` | Gram factorization, Taylor–Hendrickx–Glineur interpolation equivalence (`d ≥ N + 2`), zero-trace feasibility, objective boundedness | Sections 2, 4–5; Appendix B |
| `PartialSlater.lean` | Coercive gradient combinations and strict partial-Slater positive-definite dual PEP certificates | Appendix B |
| `DualPeps.lean` | Identity-based dual PEPs, compact dual reductions, and weak duality | Props 2.1, 4.1, 5.1; Appendix A |
| `StrongDuality.lean` | Zero duality gap, positive (`r > 0`) dual minimizing sequences, joint dual minimax reformulations | Props 2.2, 4.2, 5.2; Appendix B |
| `MMatrixFactor.lean` | Triangular inverse nonnegativity and singular $M$-matrix $TC$ factorizations | Prop 2.3; Appendix C |
| `MMatrixInverseBound.lean` | Quadratic-form decomposition, kernel/range symmetry, inverse-entry bounds, backward substitution | Lemma 2.4; Appendix C |
| `SimplexProblem.lean` | OGM/OGM-G parameters, cumulative reversal $H$-duality, Simplex Problem optimality and stability | Lemma 3.1; Appendices D, E |
| `OGM.lean` | $TC$ reformulation, $W$-elimination, simplex projection, limiting factors, $W_{\mathtt{OGM}}$ recovery, Theorem 1.1 | Section 3; Appendices D.1, E.1 |
| `OGMG.lean` | Reversed $TC$ reformulation, $W$-elimination, reversed projection, limiting factors, $W_{\mathtt{OGM\text{-}G}}$ recovery, Theorem 1.2 | Section 4; Appendices D.2, E.2 |
| `LemniscateScalar.lean` | Lemniscate parameters $(\Omega_N, \rho, \varphi)$, scalar path problem, stability, $\Theta(1/N^4)$ asymptotics | Lemma 5.5; Appendices D.3, E.3 |
| `LemniscateTC.lean` | Distance-to-gradient $TC$ reformulation and $W$-elimination | Lemmas 5.3, 5.4 |
| `LemniscateProjection.lean` | Optimal factors $(C_L^\star, T_L^\star)$ and half-angle projection onto the Lemniscate problem | Lemma 5.6 |
| `Lemniscate.lean` | Limiting-factor uniqueness, algebraic recovery of $W_{\mathtt{Lemni}}$, Theorem 1.3 | Prop 5.7; Appendices D.3, E.3 |

### Shared Optimization Library Module

- `PaperLib/Optimization/Conic/PartialSlater.lean`: Coordinate-free affine Farkas lemma and Rockafellar partial-Slater strong duality for mixed polyhedral and spectrahedral conic programs, reused in `StrongDuality.lean`.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2609_07671'
lake exe axioms --module 'Papers.arxiv_2609_07671'
```

## Formalization Notes

### Formalization Errata: `arxiv-2609.07671`

Source paper: Benjamin Grimmer, Sunghyeon Jo, Chanwoo Park, *"On Minimax Optimality and Uniqueness of Fixed-Step First-Order Methods for Smooth Convex Optimization"*, `arXiv:2609.07671`.
