# Lyapunov Stability of Polynomial Vector Fields Is Undecidable

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Milan Korda, *"Lyapunov stability of polynomial vector fields is
undecidable"*, [`arXiv:2609.22058v2`](https://arxiv.org/abs/2609.22058) (`math.DS`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Lyapunov stability of polynomial vector fields is undecidable*
- **Author(s)**: Milan Korda
- **Copyright**: Copyright © 2026 Milan Korda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.22058 (`arXiv:2609.22058v2`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Scope

This formalization covers all definitions, constructions, lemmas, propositions, and theorems in
the main body of `arnold_arxiv_v2.tex` (`arXiv:2609.22058v2`,
Sections 1–7, ending with the unique-equilibrium Main Theorem corollary in Section 7), verified
entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Per Section 1.1 of the source article, the remarks summarizing external supplementary results
(minimal dimension $N = 5$, decidability in dimensions $N = 1$ and $N = 2$ for homogeneous fields,
and undecidability of global asymptotic/exponential stability for non-homogeneous polynomial fields)
have proofs in separate supplementary material outside the source manuscript and are not formalized
here.

## Module Map

- `Papers/arxiv-2609.22058.lean` — Top-level umbrella module re-exporting all 14 modules below.
- `Papers/arxiv-2609.22058/LyapunovLift.lean` — Section 1–2: Lyapunov stability equivalence
  (`def:stab`), homogeneous scaling (`lem:scaling`), accumulated output $\mathcal{B}(P,b)$
  (`def:B`), polar decomposition (`lem:polar`), and the projective lift (`prop:lift`).
- `Papers/arxiv-2609.22058/RegisterMachine.lean` — Section 3: Minsky register machines,
  undecidable halting (`fact:minsky`), restarting machine with growing budgets, and the piecewise-
  linear real extension $H$ (`lem:H`).
- `Papers/arxiv-2609.22058/MonitorBase.lean` — Section 4: Clock, two-copy monitor ODE $(f,o)$
  on $\mathbb{R}^{d_0}$, cubic relaxation (`lem:cubic`), middle-third geometry, and summable
  error series (`lem:summable`).
- `Papers/arxiv-2609.22058/MonitorTurn.lean` — Section 4: One-turn Lipschitz/budget estimates
  (`lem:turn`) and inductive tracking of regular orbits (`lem:track`).
- `Papers/arxiv-2609.22058/MonitorODE.lean` — Section 4: Uniform halting bound (`prop:halt`),
  no finite-time blow-up (`lem:noblowup`), global solutions, and non-halting divergence
  (`prop:nonhalt`).
- `Papers/arxiv-2609.22058/FormulaSmooth.lean` — Section 5: Symbolic formula AST, smooth
  approximation of $|\cdot|$ (`lem:smooth`), and smoothed monitor system $(\hat{f}, \hat{o})$.
- `Papers/arxiv-2609.22058/ParamFormula.lean` — Section 5–6: Parametric formula AST capturing
  `n`-independent shape of $(f_n, o_n)$ for uniform computability and degree bounds.
- `Papers/arxiv-2609.22058/SymbolicPoly.lean` — Section 5: Effective partial derivatives,
  coefficientwise absolute value majorants, and uniform degree combinators on `MvPolynomial`.
- `Papers/arxiv-2609.22058/RadicalChain.lean` — Section 5: Radical extraction compiler, rational
  auxiliary ODE $G$, first integrals (`lem:integrals`), and polynomial numerators.
- `Papers/arxiv-2609.22058/MonitorRadicals.lean` — Section 5–6: Monitor radical system
  compilation, agreement on $\{R = 0\}$, and parametric computability/degree bounds.
- `Papers/arxiv-2609.22058/DefectBounds.lean` — Section 5: Polynomial increment and radical
  majorants and global defect estimate (`lem:defects`).
- `Papers/arxiv-2609.22058/PenaltyAndClear.lean` — Section 5: Quadratic defect penalty
  (`prop:G`) and denominator clearing time-reparametrization (`lem:timechange`).
- `Papers/arxiv-2609.22058/UniqueEquilibrium.lean` — Section 7: Rotating-frame extension
  removing all nonzero equilibria (`lem:unique`) and invariant-subspace periodic orbits.
- `Papers/arxiv-2609.22058/MainTheorem.lean` — Section 6 & 7: Computable projective lift,
  reduction equivalence (*U* halts on *n* ⇔ 0 is Lyapunov stable for *dY/dt* = *Fₙ*(*Y*)),
  Main Theorem confirming Arnold's conjecture, and unique-equilibrium Main Theorem corollary.

## Verification

Verified under Lean `v4.36.0` (`Mathlib`, `TauCeti`, and `PaperLib`) via:
- `lake build`
- `lake exe runLinter --no-build`
- `lake env .lake/build/bin/module-system 'Papers.arxiv_2609_22058'`
