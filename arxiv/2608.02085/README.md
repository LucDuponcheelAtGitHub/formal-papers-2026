# Counterexamples to the Minimum Period Conjecture for Restricted Partition Functions (`arXiv:2608.02085`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record typographical discrepancies identified during formalization of `PeriodCollapseBeck5.tex` (`arXiv:2608.02085`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Typographical discrepancy in Section 6, Examples 7 and 8 (`PeriodCollapseBeck5.tex`, lines 1058 and 1060)

- **Source location**: `PeriodCollapseBeck5.tex`, Section 6, item 7 (line 1058) and item 8 (line 1060).
- **Source statement**:
  - Example 7 (line 1058): states that for $\boldsymbol{a} = (3, 3, 3, 3, 4, 70, 325, 2, \dots, 128)$, "the minimum period of the periodic function $c_0(k)$ is $3203200$, while $p_0 = 9609600 = 3 c_0(k)$."
  - Example 8 (line 1060): states that for $\boldsymbol{a} = (3, 3, 3, 3, 4, 130, 520, 2, \dots, 245)$, "the minimum period of the periodic function $c_0(k)$ is $8688680$, while $p_0 = 26066040 = 3 c_0(k)$."
- **Mathematical note**: Both occurrences of $3 c_0(k)$ are typographical slips for $3 \operatorname{per}(c_0)$. Because $\operatorname{per}(c_0) = 3203200 > 1$ in Example 7 and $\operatorname{per}(c_0) = 8688680 > 1$ in Example 8, the periodic function $c_0(k)$ cannot be identically equal to $\frac{9609600}{3} = 3203200$ or $\frac{26066040}{3} = 8688680$ across all $k \in \mathbb{Z}$.
- **Formalized counterexamples and amended statements** (in `Papers/arxiv_2608_02085/CoprimeThirdMultipleExamples.lean`):
  - Counterexamples refuting the literal equations: `concluding_example_seven_erratum_witness` (`¬ ∀ k : ℤ, (9609600 : ℂ) = 3 * restrictedPartitionCoeff ex7List 0 k`) and `concluding_example_eight_erratum_witness` (`¬ ∀ k : ℤ, (26066040 : ℂ) = 3 * restrictedPartitionCoeff ex8List 0 k`).
  - Repaired period equalities (`p_0 = 3 * per(c_0)`): `concluding_example_seven` (`minPeriodZ (restrictedPartitionCoeff ex7List 0) = 3203200` and `bswPredictedPeriod ex7List 0 = 9609600`) and `concluding_example_eight` (`minPeriodZ (restrictedPartitionCoeff ex8List 0) = 8688680` and `bswPredictedPeriod ex8List 0 = 26066040`).

### 2. Standing Conventions Formalized Explicitly

- **Nonemptiness of the part sequence $\boldsymbol{a}$**: Section 1.3 defines $\boldsymbol{a} = (a_1, \dots, a_n) \in \mathbb{Z}_{>0}^n$ with $0 \le j \le n - 1$, implicitly requiring $n \ge 1$. Lean theorems make `(ha : ∀ x ∈ a, 0 < x)` and `(hne : a ≠ [])` (or `j < a.length`) explicit.
- **Zero-function convention for $\operatorname{per}(f)$**: Section 1.2 explicitly adopts $\operatorname{per}(0) = 1$, which holds directly for `minPeriodZ` via `minPeriodZ_zero` (`minPeriodZ_const`).

## Source & Attribution

- **Title**: *Counterexamples to the Minimum Period Conjecture for Restricted Partition Functions*
- **Author(s)**: Feihu Liu, Jinlong Tang, Guoce Xin, Chen Zhang
- **Copyright**: Copyright © 2026 Feihu Liu, Jinlong Tang, Guoce Xin, Chen Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.02085 (`arXiv:2608.02085v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all formalizable definitions, lemmas, propositions, theorems, corollaries, and concrete counterexamples in `PeriodCollapseBeck5.tex` (`arXiv:2608.02085`, 1,136 compiled lines; zero figures or ancillary files).

- **Typographical discrepancies**: Two minor source typographical slips in Section 6 (Examples 7 and 8, where $3 c_0(k)$ was written in place of $3 \operatorname{per}(c_0)$) are documented in `## Formalization Notes` and accompanied by formal counterexamples (`concluding_example_seven_erratum_witness` and `concluding_example_eight_erratum_witness`).

## Upstream Carriers & Reused Library Components

All statements are formulated on canonical upstream carriers in `namespace Papers.arxiv_2608_02085`:

- `PaperLib.Algebra.LinearRecurrence.AffineStep`: `Function.IsLeastPosPeriod` and minimal-period divisibility theory.
- `PaperLib.Combinatorics.Enumerative.QuasiPolynomial`: `IsQuasiPolynomial` and uniqueness of constituents (`EventuallyIsQuasiPolynomialOfPeriod.unique_constituents`).
- `PaperLib.Combinatorics.Enumerative.WeightedPartitionAnalytic`: `Combinatorics.weightedPartitionCount`, generating function summation, and polynomial weight growth bounds.
- `TauCeti.Analysis.Analytic.TaylorSeries`: `TauCeti.taylorSeries` and analytic Taylor coefficient API.
- `TauCeti.Analysis.Contour.Residue.{Basic,ChangeOfVariables,Theorem}`: `TauCeti.Contour.residue`, change-of-variables lemma (`TauCeti.Contour.residue_comp_mul_deriv`), and circle residue theorem (`TauCeti.Contour.classicalResidueTheorem_circle_of_meromorphicOrderAt_neg`).
- `Mathlib`: `ℤ√3` (`Mathlib.NumberTheory.Zsqrtd.Basic`), complex roots of unity (`Mathlib.RingTheory.RootsOfUnity.Complex`), meromorphic orders (`Mathlib.Analysis.Meromorphic.Order`), and real trigonometric/pi bounds (`Mathlib.Analysis.Real.Pi.Bounds`).

## Module Map

| Module | Source Correspondence | Summary |
|:--- |:--- |:--- |
| `FourierPeriod.lean` | Sec. 1.2 & Sec. 2 | Discrete Fourier expansion on $\mu_N$ and LCM formula for `minPeriodZ` |
| `PellSeq.lean` | Sec. 5 (Lem. 5.1, Prop. 5.2) | Negative-Pell reduction and integer sequence $(Y_r, X_r)$ in $\mathbb{Z}[\sqrt{3}]$ |
| `QuasiPolynomial.lean` | Sec. 1.1 | Quasi-polynomial degree, constituent uniqueness, and periodic coefficient representation |
| `Defs.lean` | Sec. 1.3–1.4 | `restrictedPartition`, generating series `restrictedPartitionGenFun`, `divMultiplicity`, `bswPredictedPeriod`, `BeckSamWoodsConjecture` |
| `PhiFun.lean` | Sec. 3.1 (Lems. 3.1–3.2) | Pole order $b_{\mathrm{ord}(\zeta)}$ and analyticity/nonvanishing of $\Phi_\zeta(t)$ |
| `LocalResidueFormula.lean` | Sec. 1.4 & Sec. 3.1 (Thms. 1.2, 3.4, Cor. 3.5) | Local residue formula for $c_j(k)$ and exact period characterization |
| `LogDerivTaylor.lean` | Sec. 3.2 (Lem. 3.6) | Logarithmic-derivative Taylor recurrence and positive real part of $\Phi_\zeta'(0)/\Phi_\zeta(0)$ |
| `PeriodBounds.lean` | Sec. 1.5 & Sec. 3.2 (Thms. 1.3, 3.7, Cor. 3.8) | Divisibility sandwich bounds and distinct-parts equality |
| `SharpnessExamples.lean` | Sec. 3.2 | Equality and strict-inequality witnesses for the period sandwich bounds |
| `TwoParameterFamily.lean` | Sec. 4 (Props. 4.1–4.2, Thm. 4.3) | Explicit `-1` Fourier coefficient, nonvanishing at $M$-th roots, and period-collapse criterion |
| `PellFamily.lean` | Sec. 1.5 & Sec. 5 (Thms. 1.4, 5.3 & $(2,13)$) | Infinite counterexample family, refutation of `BeckSamWoodsConjecture`, and base example $(2, 13)$ |
| `ConcludingExamples.lean` | Sec. 6 (Examples 1–6) | Counterexamples with parts $> 1$, distinct parts, and collapse to period $1$ |
| `CoprimeThirdMultipleExamples.lean` | Sec. 6 (Examples 7–8) | Coprime third-multiple counterexamples and formalization note witnesses for $3 c_0(k)$ |

## Verification

Build, linter, module-system, and axiom checks run against `Papers.arxiv_2608_02085`:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2608_02085'
lake exe axioms --module 'Papers.arxiv_2608_02085'
```
