# Exact Solution of Three-Point Functions in Critical Loop Models (`arXiv:2604.05503v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the exact three-point structure constant formula, combinatorial map classification, lattice transfer-matrix framework, four-point conformal bootstrap structure, and $\mathrm{CLE}_\kappa$ / Liouville quantum gravity (LQG) conformal welding equations from:

> Morris Ang, Gefei Cai, Jesper Lykke Jacobsen, Rongvoram Nivesvivat, Paul Roux, Xin Sun, and Baojun Wu,
> *Exact solution of three-point functions in critical loop models*, `arXiv:2604.05503v1` (2026).

## Formalization Notes

1. **Missing factor of 2 on $\Delta_{(1,0)}$ in the two-leg KPZ equation (`main-text.tex`, lines 572–576 of `arXiv:2604.05503v1`)**
   - **Original statement**: The text writes the KPZ relation for the $e^{\alpha \phi}$-insertion dressing the two-leg operator $V_{(1,0)}$ as
     $$2 d_{\mathrm{L}}(\alpha) + \Delta_{(1,0)} = 2$$
     and states that "$2 - \Delta_{(1,0)} = 1 + \frac{\kappa}{8}$ is the fractal dimension of an $\mathrm{SLE}_\kappa$ curve... This yields $\alpha = b$."
   - **Note**: By `\label{Drs}` (`main-text.tex`, line 148), $\Delta_{(1,0)} = P_{(1,0)}^2 - P_{(1,1)}^2 = \frac{1}{2} - \frac{1}{4}\beta^{-2} = \frac{1}{2} - \frac{\kappa}{16}$ is the chiral (holomorphic) conformal dimension, so the bulk scaling dimension (the sum of left and right conformal dimensions $\Delta_{(1,0)} + \bar\Delta_{(1,0)}$) is $2\Delta_{(1,0)} = 1 - \frac{\kappa}{8}$. Consequently, the Beffara Hausdorff dimension of an $\mathrm{SLE}_\kappa$ curve ($\kappa \le 8$) is $2 - 2\Delta_{(1,0)} = 1 + \frac{\kappa}{8}$ rather than $2 - \Delta_{(1,0)} = \frac{3}{2} + \frac{\kappa}{16}$, and the KPZ equation satisfied by $\alpha = b$ (where $d_{\mathrm{L}}(b) = \frac{1}{2} + \frac{b^2}{4}$ and $\Delta_{(1,0)} = \frac{1}{2} - \frac{b^2}{4}$ for $b = \beta^{-1}$) is $2 d_{\mathrm{L}}(\alpha) + 2\Delta_{(1,0)} = 2$ (equivalently $d_{\mathrm{L}}(\alpha) + \Delta_{(1,0)} = 1$).
   - **Counterexample (`kpz_unscaled_conformalDim_counterexample` in `ProbabilisticLQG.lean`)**: At $\kappa = 3$ ($\beta = \sqrt{4/3}$, dilute Ising domain walls), $\Delta_{(1,0)} = 5/16$, so the unscaled expression $2 - \Delta_{(1,0)}$ evaluates to $27/16$, whereas `ProbabilityTheory.beffaraDimension 3 = 11/8 ≠ 27/16`. Likewise, substituting $\alpha = b = \sqrt{3}/2$ into $2 d_{\mathrm{L}}(\alpha) + \Delta_{(1,0)}$ gives $1 + \frac{5}{16} + \frac{3}{8} = \frac{27}{16} \neq 2$.
   - **Formalized statement**: Proved in `ProbabilisticLQG.lean` as `two_sub_two_mul_conformalDim_twoLeg_eq_beffaraDimension` ($2 - 2\Delta_{(1,0)} = d_{\mathrm{SLE}}(\kappa)$) and `kpz_twoLeg_quadratic_iff` / `kpz_twoLeg_solves_at_b` ($d_{\mathrm{L}}(\alpha) + \Delta_{(1,0)} = 1 \iff \alpha = b \lor \alpha = 2Q - b$).

2. **Parity of excluded diagonal parameters in the spectrum disjointness hypothesis (`main-text.tex`, lines 434–442 of `arXiv:2604.05503v1`)**
   - **Original statement**: For $s_0 \in \mathbb{C} \setminus (2\mathbb{N} - \beta^2)$, the spectrum $\mathcal{S}^{\mathrm{loop}}_{s_0}$ is written as a "disjoint union" of $\{V_{(0,s)} : s + \beta^2 \in 2\mathbb{N} + 1\}$, $\{V_{(0,s)} : s \in s_0 + 2\mathbb{Z}\}$, and $\{V_{(r,s)} : r \in \frac{1}{2}\mathbb{N}^*, s \in \frac{\mathbb{Z}}{r}\}$.
   - **Note**: Because the generic diagonal set allows shifts by $2\mathbb{Z}$ while the degenerate diagonal set has $s + \beta^2 \in 2\mathbb{N} + 1$ (odd positive integers), overlapping happens precisely when $s_0 + \beta^2 \in (2\mathbb{N} + 1) - 2\mathbb{Z} = 2\mathbb{Z} + 1$ (odd integers), not when $s_0 + \beta^2 \in 2\mathbb{N}$ (even non-negative integers).
   - **Counterexample (`loopSpectrum_not_disjoint_at_neg_one_sub_sq` in `TransferMatrixAndBootstrap.lean`)**: Setting $s_0 = -1 - \beta^2$ satisfies $s_0 \notin 2\mathbb{N} - \beta^2$ for every $n \in \mathbb{N}$ (since $-1 = 2n$ is impossible), yet the degenerate identity field $V_{(0, 1 - \beta^2)}$ belongs to both `degenerateDiagonalSpectrum β` (at $k = 0$) and `genericDiagonalSpectrum s₀` (at $m = 1$), violating disjointness.
   - **Formalized statement**: Proved in `TransferMatrixAndBootstrap.lean` as the exact equivalence `disjoint_degenerate_generic_iff` (`Disjoint` iff $\forall m \in \mathbb{Z}, k \in \mathbb{N}, s_0 + \beta^2 \neq (2k + 1) - 2m$, i.e. $s_0 \notin (2\mathbb{Z} + 1) - \beta^2$).

## Source & Attribution

- **Title**: *Exact solution of three-point functions in critical loop models*
- **Author(s)**: Morris Ang, Gefei Cai, Jesper Lykke Jacobsen, Rongvoram Nivesvivat, Paul Roux, Xin Sun, Baojun Wu
- **Copyright**: Copyright © 2026 Morris Ang, Gefei Cai, Jesper Lykke Jacobsen, Rongvoram Nivesvivat, Paul Roux, Xin Sun, Baojun Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.05503 (`arXiv:2604.05503v1`); arXiv cond-mat.stat-mech (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, constructions, and proved theorems in `Papers.arxiv_2604_05503` compile under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero `megatheorem` axioms.

- **Exact formulas, symmetries, combinatorial maps, transfer-matrix algebra, and KPZ/LQG identities**: All algebraic, combinatorial, spectral-disjointness, Temperley–Lieb, double-gamma shift, and KPZ/DOZZ identities in `main-text.tex` are proved unconditionally under standard Lean axioms (with `structureConstant` and `dozzThreePointCore` parameterized over real coupling `β : ℝ` / `b : ℝ`, matching `PaperLib`'s `Complex.doubleGamma` and covering the physical critical loop regime $\beta^2 \in [1/2, 3/2]$).
- **Bootstrap conjecture & physical/scaling-limit hypotheses**: Following the source preprint (`arXiv:2604.05503v1`), the paper presents its general formula as a unifying proposal supported by three lines of evidence (finite-size transfer matrix extrapolation in Fig. 1, four-point conformal bootstrap in Eq. `\label{ex1}`, and LQG conformal welding in Fig. 2). Accordingly, the four-point bootstrap relation $A = (C_{(1,0)(1,0)(1,0)}/n)^2$ is formalized as an explicit predicate `BootstrapFourPointConjecture` whose equivalence and extraction consequences are proved, while numerical $L \to \infty$ extrapolations (Fig. 1) and unformalized continuum CFT/LQG scaling-limit equivalences (convergence of the 9-vertex lattice model to CFT, construction of full interchiral conformal blocks, and the full LQG disk welding measure identity) remain outside the scope of these finite/algebraic identities.

## Module Map

| Module | Mathematical Content |
|:--- |:--- |
| [Defs.lean](Papers/arxiv_2604_05503/Defs.lean) | Couplings (`centralCharge`, `loopFugacity`, `pottsStates`, `loopWeight`), primary labels `PrimaryLabel`, Kac conformal dimensions `conformalDim` / `antiConformalDim` / `conformalSpin`, Barnes double-gamma structure constant `structureConstant`, sphere correlator `threePointCorrelator`, and normalized ratio `normalizedThreePointRatio`. |
| [StructureConstants.lean](Papers/arxiv_2604_05503/StructureConstants.lean) | $S_3$ and sign-reflection symmetries of $C_{123}$ and $\omega_{123}^2$, diagonal reduction to `imaginaryDOZZ`, field-renormalization invariance (`renormalizedRatioSq_invariant`), closed-form 8-factor formulas for $C_{(1,0)(1,0)(1,0)}$, $C_{000}$, and $C_{0,(1,0),(1,0)}$, non-vacuity evaluations at $\beta = 1$, Barnes shift identities, and conformal covariance. |
| [CombinatorialMaps.lean](Papers/arxiv_2604_05503/CombinatorialMaps.lean) | Handshake parity lemma, edge-multiplicity / separating self-loop decompositions, existence & uniqueness of 3-punctured maps, explicit `(3,3,2)`, `(4,1,1)`, `(6,2,0)` maps, bijection classifying the 6 four-punctured 2-leg maps, and concrete `PaperLib.RibbonGraph` / `CombinatorialMap.SphericalGraph` realization of the 4-cycle. |
| [TransferMatrixAndBootstrap.lean](Papers/arxiv_2604_05503/TransferMatrixAndBootstrap.lean) | 9-vertex $O(n)$ model (`SquareVertexConfig`), Temperley–Lieb algebra `TauCeti.TemperleyLieb` and unitary braiding, cylinder cyclic shift group `ZMod twoR₁ × ZMod twoR₂ × ZMod twoR₃`, Fourier orthogonality and $2r_i$-periodicity equivalence (`r_i s_i ∈ ℤ`), crossing channels `{s, t, u}`, loop spectrum disjointness, and `BootstrapFourPointConjecture`. |
| [ProbabilisticLQG.lean](Papers/arxiv_2604_05503/ProbabilisticLQG.lean) | $\mathrm{CLE}_\kappa$ correspondence (`\kappa = 4 / \beta^2`), critical bosonic string balance $c_{\mathrm{L}} + c_\beta = 26$, Beffara Hausdorff dimension `ProbabilityTheory.beffaraDimension`, KPZ quadratic equation (`\alpha = b`) with compiling formalization note counterexample, DOZZ `upsilonB`, and Barnes double-gamma LQG welding cancellation. |

## Verification Notes

See `## Formalization Notes` for two statement discrepancies identified in `main-text.tex` (`arXiv:2604.05503v1`), together with compiling counterexamples and amended formulations proved in Lean.
