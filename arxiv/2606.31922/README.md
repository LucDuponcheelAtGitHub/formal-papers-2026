# Solvability in the Sense of Sequences for Fourth-Order Operators with Drift (`arXiv:2606.31922v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vitali Vougalter, *"Solvability in the sense of sequences for certain non-Fredholm operators with a drift and Laplace and bi-Laplace operators"* (`arXiv:2606.31922v1`). All definitions, intermediate estimates, and main theorems (Theorems 1.1–1.4) are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

- **Paper**: Vitali Vougalter, *Solvability in the sense of sequences for certain non-Fredholm operators with a drift and Laplace and bi-Laplace operators*, `arXiv:2606.31922v1` (`arXiv:2606.31922v1`, `seqdrnbif.tex`).

None.

## Source & Attribution

- **Title**: *Solvability in the sense of sequences for certain non-Fredholm operators with a drift and Laplace and bi-Laplace operators*
- **Author(s)**: Vitali Vougalter
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2606.31922 (`arXiv:2606.31922v1`, formalized version `arXiv:2606.31922v1`); arXiv math.AP (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope and Carriers

The paper studies linear fourth-order elliptic equations with a non-vanishing transport term ($a \ge 0$, $b \in \mathbb{R} \setminus \{0\}$) in two settings:

1. **Whole real line $\mathbb{R}$** (Section 2, Theorems 1.1 and 1.2):
   $$L_{a,b} u := -\frac{d^2 u}{dx^2} + \frac{d^4 u}{dx^4} - b\frac{du}{dx} - a u = f(x), \quad x \in \mathbb{R},$$
   modeled on the Bessel potential Sobolev space `BesselPotentialSpace ℝ ℂ 4 2` (`H^{4}(ℝ)`) and `Lp ℂ 2 (volume : Measure ℝ)`. Weak derivatives up to order four and agreement with $-\Delta u + \Delta^2 u - b\partial_1 u - a u$ in tempered distributions `𝓢'(ℝ, ℂ)` are established alongside equivalence of the paper's norm $\sqrt{\|u\|_{L^2(\mathbb{R})}^2 + \|u^{(4)}\|_{L^2(\mathbb{R})}^2}$ (`realH4PaperNorm`) with the canonical `H^{4}(ℝ)` norm. Under Mathlib's unitary Fourier convention $(\mathcal{F}f)(\xi) = \int_{\mathbb{R}} f(x) e^{-2\pi i \xi x}\,dx$, the paper's frequency variable $p$ corresponds to $p = 2\pi \xi$, so $L_{a,b}$ acts as the Fourier multiplier $\lambda_{a,b}(2\pi \xi)$ where $\lambda_{a,b}(p) = p^2 + p^4 - a - i b p$.

2. **Finite interval $I = [0, 2\pi]$ with periodic boundary conditions** (Section 3, Theorems 1.3 and 1.4):
   $$l_{a,b} u := -\frac{d^2 u}{dx^2} + \frac{d^4 u}{dx^4} - b\frac{du}{dx} - a u = f(x), \quad x \in [0, 2\pi],$$
   modeled with continuous right-hand sides `f : C(Set.Icc (0 : ℝ) (2 * Real.pi), ℂ)` satisfying $f(0) = f(2\pi)$ (`IsPeriodicOnI`), lifted to `AddCircle (2 * Real.pi)`, and periodic Sobolev spaces `TauCeti.CircleSobolev 4 ℂ` ($H^4(I)$) and `periodicH4ZeroMean` ($H_0^4(I)$). Every $u \in H^4(I)$ is shown to admit a $C^3(\mathbb{R})$ representative satisfying $u^{(k)}(0) = u^{(k)}(2\pi)$ for $k = 0, 1, 2, 3$ with fourth derivative in $L^2$, and the paper's norm $\sqrt{\|u\|_{L^2(I)}^2 + \|u^{(4)}\|_{L^2(I)}^2}$ (`periodicH4PaperNorm`, accounting for the $2\pi$ factor between Lebesgue measure on $[0, 2\pi]$ and probability Haar measure `AddCircle.haarAddCircle`) is proved equivalent to the canonical norm on `TauCeti.CircleSobolev 4 ℂ`.

## Module Map

- `Papers/arxiv_2606_31922/SymbolBounds.lean`: Characteristic symbol `symbol`, positive-parameter coercivity, zero-mass multiplier bounds, integrability of $f \in L^2(\mathbb{R})$ with $x f \in L^1(\mathbb{R})$, and preservation of $\int_{\mathbb{R}} f(x)\,dx = 0$ under simultaneous $L^2(\mathbb{R})$ and weighted $L^1(\mathbb{R})$ convergence.
- `Papers/arxiv_2606_31922/RealLineOperator.lean`: Construction of `realLineOp`, weak-derivative (`TauCeti.HasWeakLineDerivOn`) and tempered-distribution identities, Fourier multiplier formula, and equivalence of `realH4PaperNorm` with the canonical `H^{4}(ℝ)` norm.
- `Papers/arxiv_2606_31922/RealLinePositiveMass.lean`: $L^2(\mathbb{R}) \to H^4(\mathbb{R})$ elliptic regularity, $L^2 \to H^4$ sequence bootstrap, injectivity of `realLineOp` for $b \ne 0$, and positive-parameter unique solvability and sequence convergence (Theorems 1.1(a) and 1.2(a)).
- `Papers/arxiv_2606_31922/RealLineZeroMass.lean`: Agreement of $L^2$ and integral Fourier transforms on $L^1(\mathbb{R}) \cap L^2(\mathbb{R})$, Fourier differentiability under $x f \in L^1(\mathbb{R})$, low-frequency non-square-integrability when $\widehat{f}(0) \ne 0$, split-frequency $L^2(\mathbb{R})$ stability, Theorems 1.1(b) and 1.2(b), and concrete non-degenerate real-line zero-mass witnesses.
- `Papers/arxiv_2606_31922/PeriodicInterval.lean`: Endpoint periodicity and lifts from $C([0, 2\pi])$ to `AddCircle (2 * Real.pi)`, $L^1(I) \cap L^2(I)$ estimates, classical $C^3$ periodic boundary conditions, `periodicH4PaperNorm` equivalence, `periodicH4ZeroMean`, operator `periodicOp`, and Theorems 1.3(a,b) and 1.4(a,b).
- `Papers/arxiv_2606_31922/SpectralAndExamples.lean`: Fourier harmonic eigenfunctions `periodicHarmonic`, eigenvalue characterization and simplicity for $b \ne 0$, drift regularization versus driftless resonant kernel modes ($b = 0$, $a = n_0^2 + n_0^4$), and concrete non-degenerate witnesses on $\mathbb{R}$ and $[0, 2\pi]$.
- `Papers/arxiv_2606_31922.lean`: Umbrella module re-exporting all six modules.

## Main Theorem Correspondence

| Source result (`seqdrnbif.tex`) | Lean declaration(s) in `namespace Papers.arxiv_2606_31922` | Module |
|:--- |:--- |:--- |
| Operator $L_{a,b}$ and $H^4(\mathbb{R})$ norm | `realLineOp`, `toTemperedDistribution_realLineOp`, `hasWeakLineDerivOn_realH4`, `realH4PaperNorm`, `realH4PaperNorm_equiv` | `RealLineOperator.lean` |
| Theorem 1.1(a) ($a > 0$ unique solvability on $\mathbb{R}$) | `realLine_exists_unique_of_pos` | `RealLinePositiveMass.lean` |
| Theorem 1.1(b) ($a = 0$ orthogonality criterion on $\mathbb{R}$) | `realLine_exists_unique_zero_iff`, `realLine_exists_zero_iff` | `RealLineZeroMass.lean` |
| Theorem 1.2(a) ($a > 0$ sequence solvability on $\mathbb{R}$) | `realLine_tendsto_of_pos` | `RealLinePositiveMass.lean` |
| Theorem 1.2(b) ($a = 0$ sequence solvability on $\mathbb{R}$) | `realLine_tendsto_of_zero`, `realLine_tendsto_of_zero_lp1` | `RealLineZeroMass.lean` |
| Operator $l_{a,b}$, $H^4(I)$, and $H_0^4(I)$ | `periodicOp`, `periodicH4_boundary_conditions`, `periodicH4PaperNorm_equiv`, `periodicH4ZeroMean` | `PeriodicInterval.lean` |
| Theorem 1.3(a) ($a > 0$ unique solvability on $I = [0, 2\pi]$) | `periodic_exists_unique_of_pos` | `PeriodicInterval.lean` |
| Theorem 1.3(b) ($a = 0$ orthogonality criterion in $H_0^4(I)$) | `periodic_exists_unique_zero_iff`, `periodic_exists_zero_iff` | `PeriodicInterval.lean` |
| Theorem 1.4(a) ($a > 0$ sequence solvability on $I = [0, 2\pi]$) | `periodic_tendsto_of_pos` | `PeriodicInterval.lean` |
| Theorem 1.4(b) ($a = 0$ sequence solvability in $H_0^4(I)$) | `periodic_tendsto_of_zero` | `PeriodicInterval.lean` |
| Eigenfunctions, simple spectrum, and drift regularization (Section 1) | `periodicOp_periodicHarmonic`, `periodicOp_eigenvector_eq_smul_periodicHarmonic`, `drift_regularizes_essential_spectrum`, `periodicOp_zero_drift_resonant_kernel` | `SpectralAndExamples.lean` |
