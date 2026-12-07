# Discrete Space-Time Wave Kernels on Regular Trees (`arXiv:2606.27083v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Amar Bašić, Lejla Smajlović, and Zenan Šabanac, *"Discrete space-time wave
kernels on regular trees"* (`arXiv:2606.27083v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: Amar Bašić, Lejla Smajlović, and Zenan Šabanac, *"Discrete space-time wave kernels on
regular trees"*, `arXiv:2606.27083v1` (`arXiv_Wave_Kernels_on_Trees.tex`).

### 1. Stationary-Phase Cancellation in Four-Step $J$-Bessel Differences and $q \ge 2$ Boundary Wave Kernels

- **Compiled location**: Section 6.2, Lemma 6.2 (eq. (6.1), lines 919–928) and Corollary 6.3 (eq. (6.2), lines 953–980), as well as the introductory summary in Section 1.4 (lines 232–238) of `arXiv:2606.27083v1`.
- **Source statement**: For $n, t \in \mathbb{N}_0$, $c \in (0, \infty)$, and $\theta = \arccos((1 + c^2)^{-1/2}) \in (0, \pi / 2)$, Lemma 6.2 states
  $$J_{2n}^c(t) - J_{2n+4}^c(t) = \frac{(-1)^n}{\sqrt{\pi t \sin\theta}} (1 + c^2)^{t/2} \cos\!\left(\left(t + \frac{1}{2}\right)\theta - \frac{\pi}{4}\right) \frac{(c/2)_{2n} t^{2n}}{(c/2)^{2n} (t + 1)_{2n}} \left[ 1 - \frac{t^4 (2n - c/2)(2n + 1 - c/2)(2n + 2 - c/2)(2n + 3 - c/2)}{(t + 2n + 1)(t + 2n + 2)(t + 2n + 3)(t + 2n + 4)(c/2)^4} + O\!\left(\frac{1}{t^{3/2}}\right) \right].$$
  Using this formula in the four-step telescoping identity (6.2), Corollary 6.3 concludes that for $q \ge 2$, $b > 0$, and fixed $r \in \mathbb{N}_0$,
  $$W_{q+1}^{b(q+1-2\sqrt{q}),b}(r; t) \sim \frac{(-1)^r q^{-r/2}}{\sqrt{\pi t \sin\theta}} C_b(r; t) (1 + 4b\sqrt{q})^{t/2} \cos\!\left(\left(t + \frac{1}{2}\right)\theta - \frac{\pi}{4}\right) \qquad (t \to \infty)$$
  for a function $C_b(r; t)$ eventually bounded away from zero in absolute value.
- **Note**: By the stationary-phase asymptotic for individual discrete $J$-Bessel functions (`Real.isBigO_discreteBesselJ_sub_cos`, matching Bašić–Smajlović–Šabanac [BSS24, Theorem 2]),
  $$J_{2m}^c(t) = (-1)^m \sqrt{\frac{2}{\pi t \sin\theta}} (1 + c^2)^{t/2} \cos\!\left(\left(t + \frac{1}{2}\right)\theta - \frac{\pi}{4}\right) + O\!\left(t^{-3/2} (1 + c^2)^{t/2}\right).$$
  When $2m$ increases by $4$ from $2n$ to $2n + 4$, the phase shift $(2m)\pi/2$ changes by $2\pi$, so $(-1)^{n+2} = (-1)^n$ and the $O(t^{-1/2} (1 + c^2)^{t/2})$ main terms of $J_{2n}^c(t)$ and $J_{2n+4}^c(t)$ cancel identically. Specifically, the Legendre representation in [BSS24, Proof of Theorem 2] is $J_{2m}^c(t) = \frac{t!}{(t + 2m)!}(1 + c^2)^{t/2} P_t^{2m}(\cos\theta)$, whereas line 932 of `arXiv_Wave_Kernels_on_Trees.tex` includes an extraneous $m$-dependent factor $\frac{(-c/2)_{2m}}{(c/2)^{2m}}$ (which vanishes at $c = 2, m = 1$ even though $J_2^2(2) = 1$) and omits the $\sqrt{2}$ prefactor from Gradshteyn–Ryzhik 8.721.4, preventing the identical $m = n$ and $m = n + 2$ leading $O(t^{-1/2}(1 + c^2)^{t/2})$ terms from cancelling (moreover, at $n = 0$ and $c = 2$, the displayed rational bracket in (6.1) equals $1$ identically because $1 - c/2 = 0$, whereas $\sqrt{t}\, 5^{-t/2} (J_0^2(t) - J_4^2(t)) \to 0$). Consequently, both $J_{2n}^c(t) - J_{2n+4}^c(t)$ and, for every $q \ge 2$, the boundary wave kernel $W_{q+1}^{b(q+1-2\sqrt{q}),b}(r; t)$ decay relative to $(1 + 4b\sqrt{q})^{t/2}$ as $t^{-3/2}$ with phase $(t + 3/2)\theta - 3\pi/4$, rather than as $t^{-1/2}$ with phase $(t + 1/2)\theta - \pi/4$ (whereas $q = 1$, where the $(q - 1)$ correction sum in Proposition 5.1 vanishes, retains order $t^{-1/2}$).
- **Counterexamples & adjusted formulations in Lean**:
  - Counterexamples: `Papers.arxiv_2606_27083.counterexample_discreteBesselJ_four_step_sqrt` ($n = 0, c = 2$), `Papers.arxiv_2606_27083.not_exists_boundaryWaveKernelW_sqrt_asymptotic` (all $q \ge 2, b > 0, r \in \mathbb{N}$), and `Papers.arxiv_2606_27083.counterexample_boundaryWaveKernelW_cubic_tree` ($T_3 = \text{SimpleGraph.regularTreeGraph } 3$, $q = 2, b = 1, r = 1$) in `Papers/arxiv_2606_27083/Asymptotics.lean`.
  - Sharp $t^{-3/2}$ asymptotic expansions (and $q = 1$ $t^{-1/2}$ expansion): `Papers.arxiv_2606_27083.exists_abs_discreteBesselJ_four_step_le`, `Papers.arxiv_2606_27083.discreteBesselJ_four_step_asymptotic`, `Papers.arxiv_2606_27083.boundaryWaveKernelW_one_large_time_asymptotic`, `Papers.arxiv_2606_27083.boundaryWaveKernelW_large_time_asymptotic`, and `Papers.arxiv_2606_27083.tendsto_sqrt_mul_boundaryWaveKernelW_zero` in `Papers/arxiv_2606_27083/Asymptotics.lean` (built on `Real.exists_abs_discreteBesselJ_two_mul_sub_add_four_le` and `Real.isBigO_discreteBesselJ_two_mul_sub_add_four` in `PaperLib/Analysis/SpecialFunctions/DiscreteBessel/Asymptotics.lean`).

### 2. Branching-Number Condition $q \ge 4$ for Equal Parameters $a = b > 0$

- **Compiled location**: Section 6.3, line 1044 of `arXiv:2606.27083v1`.
- **Source statement**: Under Section 6.3's standing assumption $b > 0$ (line 993), line 1044 states without restricting $q$: *"We note that, when $a = b$, condition (1.1) is fulfilled and $\lambda_{\max} = a(q + 2\sqrt{q})$. Therefore, for any given $\delta > 0$, by taking $a = b \in (0, \frac{\delta}{q + 2\sqrt{q}})$, the maximal $L^2$-eigenvalue of $\Delta_{q+1}^{a,b}$ is less than $\delta$."*
- **Note**: Substituting $a = b > 0$ into condition (1.1) ($b(q + 1) - a \ge 2|b|\sqrt{q}$) gives $a q \ge 2 a \sqrt{q}$, i.e., $q \ge 2\sqrt{q}$. For $q \ge 1$, this inequality holds if and only if $q \ge 4$ (as in the quintic tree $T_5$, $q = 4$ example of Figure 7 on the same line) and fails for $q \in \{1, 2, 3\}$, where the $\ell^2$ spectrum $\sigma_2(\Delta_{q+1}^{a,a}) = [a(q - 2\sqrt{q}), a(q + 2\sqrt{q})]$ contains strictly negative values.
- **Counterexample & adjusted formulation in Lean**:
  - Exact characterization and $T_3$ ($q = 2$) counterexample: `Papers.arxiv_2606_27083.equal_param_spec_nonneg_iff` and `Papers.arxiv_2606_27083.counterexample_equal_param_cubic_tree` in `Papers/arxiv_2606_27083/SpectralAsymptotics.lean`.
  - Sharp $q \ge 4$ spectral localization and $(1 + \delta)^{t/2}$ wave-operator/kernel bounds (plus $T_5$ specialization): `Papers.arxiv_2606_27083.small_param_spectrum_and_waveOpW_bound` and `Papers.arxiv_2606_27083.small_param_quintic_tree_witness` in `Papers/arxiv_2606_27083/SpectralAsymptotics.lean`.

## Source & Attribution

- **Title**: *Discrete space-time wave kernels on regular trees*
- **Author(s)**: Amar Bašić, Lejla Smajlović, and Zenan Šabanac
- **Copyright**: Copyright © 2026 Amar Bašić, Lejla Smajlović, and Zenan Šabanac (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.27083 (`arXiv:2606.27083v1`); arXiv `math.SP` (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: Every definition, lemma, proposition, theorem, corollary, and mathematical remark across Sections 1–7 of `arXiv:2606.27083v1` is formalized inside `namespace Papers.arxiv_2606_27083` on canonical `SimpleGraph` and `lp` ($\ell^2$) carriers, including concrete specializations to the homogeneous trees $T_2$, $T_3$, and $T_5$. Two mathematical misstatements in Section 6 of `arXiv:2606.27083v1` (a $2\pi$ stationary-phase cancellation in Lemma 6.2 and Corollary 6.3 shifting the $q \ge 2$ boundary decay factor from $t^{-1/2}$ to $t^{-3/2}$, and the $q \ge 4$ requirement for spectral nonnegativity when $a = b > 0$ in Section 6.3) are documented in `## Formalization Notes` together with compiling counterexamples and sharp amended theorems. Empirical numerical plots (Figures 1–9) and Appendix A numerical data tables (Tables A.1–A.4) are visual and tabular illustrations of the formalized kernels rather than theorem statements, while the concrete parameter choices highlighted in those examples ($T_3$ standard, boundary, and non-semipositive regimes, and $T_5$ small-parameter regime $a = b = 1/100$) are formalized as explicit theorems.

## Module Structure

All paper-specific declarations reside in `namespace Papers.arxiv_2606_27083` and are exported by `Papers/arxiv_2606_27083.lean`:

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2606_27083/Defs.lean` | Second-order forward differences (`fwdDiff 1`), generalized Laplacians $\Delta_G^{a,b}$ and named parameter specializations (Section 1.2), discrete wave Cauchy problem and uniqueness, bounded $\ell^2$ wave operators $\mathcal{W}_t^{a,b}$ and $\mathcal{V}_t^{a,b}$ with norm bounds (Section 2.1), and explicit discrete $I$-Bessel radial wave kernels $W_{q+1}^{a,b}(r; t)$ and $V_{q+1}^{a,b}(r; t)$ (Section 1.4). |
| `Papers/arxiv_2606_27083/ConvolutionKernels.lean` | Radial convolution algebra on $(q + 1)$-regular trees, convolution wave kernels via iterated step kernels (Section 2.2), and piecewise trigonometric integral representations of discrete $I$- and $J$-Bessel functions (Section 3, Proposition 3.1 and Lemma 3.2). |
| `Papers/arxiv_2606_27083/SphericalFourier.lean` | Harish-Chandra $\mathbf{c}$-function, spherical functions $\phi_z$, Plancherel inversion change of variables, geometric-series evaluation of the spherical inversion integral ($q \ge 2$), and classical Fourier transform and inversion on $T_2 \cong \mathbb{Z}$ ($q = 1$) (Section 4.1). |
| `Papers/arxiv_2606_27083/MainTheorem.lean` | Fundamental wave-kernel characterizations and operator/convolution bridges (Theorem 1.1), boundary Cauchy problem bridges, concrete cubic-tree ($T_3$) instantiation, and general initial value problem radial-shell solution formula (Corollary 4.1, Section 4.2). |
| `Papers/arxiv_2606_27083/BoundaryCase.lean` | Boundary parameter regime $a = b(q + 1 - 2\sqrt{q})$ ($b > 0$), explicit discrete $J$-Bessel formulas via trigonometric Fourier evaluation and binomial identities (Proposition 5.1, Remark 5.3), and the discrete $I$–$J$ Bessel identity (Corollary 5.4). |
| `Papers/arxiv_2606_27083/Asymptotics.lean` | Large-radius limits (Corollary 6.1), four-step discrete $J$-Bessel difference counterexample at order $t^{-1/2}$ and sharp $t^{-3/2}$ asymptotic expansion (Lemma 6.2), and boundary wave-kernel large-time asymptotics for $q = 1$ ($t^{-1/2}$) and $q \ge 2$ ($t^{-3/2}$) with cubic-tree counterexample (Corollary 6.3). |
| `Papers/arxiv_2606_27083/SpectralAsymptotics.lean` | Spectral wave-polynomial identity and discrete wave-energy $(1 + \lambda_{\max})^{t/2}$ operator-norm and radial kernel bounds (Remark 6.4, Section 6.3), $q \ge 4$ characterization and cubic-tree counterexample for $a = b > 0$ with quintic-tree ($T_5$) witness (Section 6.3), and large-$q$ probabilistic boundary asymptotics (Corollary 6.5, Section 6.4). |
| `Papers/arxiv_2606_27083/ArbitraryParameters.lean` | Arbitrary-parameter fundamental solutions for $d_{a,b} \neq 0$ and pure-adjacency ballot-number kernels for $d_{a,b} = 0$ (Proposition 7.1), plus coercive lower bounds and strictly positive exponential growth when the $\ell^2$ spectrum extends below $0$ (Remark 7.2). |

## Shared `PaperLib` Prerequisites

Paper-independent spectral graph and special-function results developed for this formalization live in:

- `PaperLib/Combinatorics/SpectralGraph/RegularTree.lean`: bounded $\ell^2$ adjacency, combinatorial Laplacian, and generalized Laplacian operators on regular graphs and Kesten's spectral theorem $\sigma_{\ell^2}(A_G) = [-2\sqrt{q}, 2\sqrt{q}]$ on $(q + 1)$-regular trees ($q \ge 1$).
- `PaperLib/Analysis/SpecialFunctions/DiscreteBessel/Defs.lean`: complex and real discrete $I$- and $J$-Bessel functions, parity/support identities, and combinatorial power-sum formulas.
- `PaperLib/Analysis/SpecialFunctions/DiscreteBessel/Integral.lean`: Fourier integral representations, generating identities, and pointwise bounds for discrete Bessel functions.
- `PaperLib/Analysis/SpecialFunctions/DiscreteBessel/Asymptotics.lean`: stationary-phase large-time asymptotic expansions for $J_n^c(t)$ and four-step differences $J_{2n}^c(t) - J_{2n+4}^c(t)$ ($c > 0$).
