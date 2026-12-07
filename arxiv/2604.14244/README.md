# Higher Regularity of Solutions of an Iterative Functional Equation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source file: `Smooth_solu._func._equa.-latex-FT.tex` (`arXiv:2604.14244v1`, Liang Feng and Xiao Tang, *Higher regularity of solutions of an iterative functional equation*).

### 1. Duplicated Principal Term in Eq. (3.4) at $k = 1$ (Section 3, lines 369–374)

- **Source location**: Section 3 (*Proof of Theorem 1*), Eq. (3.4), lines 369–374:
  $$\Psi_k(\phi,\phi_1,\dots,\phi_k) := (h^{-1})'\circ(\phi^2-g)\circ f^{-1}\cdot\Big((\phi_k\circ\phi\circ f^{-1})\cdot(\phi_1\circ f^{-1})^k + (\phi_1\circ\phi\circ f^{-1})\cdot(\phi_k\circ f^{-1})\Big)\cdot((f^{-1})')^k + H_k(\phi,\phi_1,\dots,\phi_{k-1}).$$
- **Note**: For $k \ge 2$, the two terms inside the large parentheses correspond to the two distinct extremal integer partitions $(k, 0, \dots, 0)$ and $(0, \dots, 0, 1)$ of $k$ in the $k$-th derivative of $\phi \circ (\phi \circ f^{-1})$. At $k = 1$, however, those two partitions coincide, so summing both terms doubles the principal contribution to $2(h^{-1})'\circ(\phi^2-g)\circ f^{-1}\cdot(\phi_1\circ\phi\circ f^{-1})\cdot(\phi_1\circ f^{-1})\cdot(f^{-1})'$, whereas differentiating $\Lambda(\phi) = h^{-1} \circ (\phi^2 - g) \circ f^{-1}$ once gives a single copy:
  $$(\Lambda(\phi))' = (h^{-1})'\circ(\phi^2-g)\circ f^{-1}\cdot\Big((\phi'\circ\phi\circ f^{-1})\cdot(\phi'\circ f^{-1})\cdot(f^{-1})' - (g\circ f^{-1})'\Big).$$
  The subsequent invariance estimate in Eq. (3.7) ($\rho_1^2 - m\alpha\rho_1 + \beta \le 0$) and line 429 of the paper use this un-doubled $k = 1$ formula.
- **Lean counterexample**: `Papers.arxiv_2604_14244.counterexample_psik_k_eq_one` (`Papers/arxiv_2604_14244/Errata.lean`), evaluated on $h(x) = 2x$, $f(x) = 3x$, $g(x) = 0$, $\phi(x) = \sin x$, $\phi_1(x) = \cos x$ at $x = 0$, where the doubled formula gives $\frac{1}{3}$ while $(\Lambda(\phi))'(0) = \frac{1}{6}$.
- **Formalized statement**: `Papers.arxiv_2604_14244.repaired_psik_k_eq_one` (`Papers/arxiv_2604_14244/Errata.lean`), defining $\Psi_1(\phi, \phi_1)$ with a single principal product.

### 2. Partition Weight $k - 1$ Instead of $k$ in Eq. (3.5) (Section 3, lines 378–392)

- **Source location**: Section 3 (*Proof of Theorem 1*), Eq. (3.5), lines 378–392 (specifically the second and third multi-index sums on lines 383 and 386).
- **Note**: In Eq. (3.5), the last two multi-index sums are written over integer partitions of weight $k - 1$:
  $$\sum_{t_1+2t_2+\dots+(k-1)t_{k-1}=k-1} \frac{(k-1)!}{t_1!\cdots t_{k-1}!(1!)^{t_1}\cdots((k-1)!)^{t_{k-1}}}\cdots$$
  and
  $$\sum_{l_1+2l_2+\dots+(k-1)l_{k-1}=k-1} \frac{(k-1)!}{l_1!\cdots l_{k-1}!(1!)^{l_1}\cdots((k-1)!)^{l_{k-1}}}\cdots$$
  In the $k$-th derivative $(h^{-1} \circ u)^{(k)}$ where $u = \phi \circ \phi \circ f^{-1} - g \circ f^{-1}$, Faà di Bruno's formula sums over integer partitions of weight $k$ (with $l_k = 0$ and $t_k = 0$, and $(t_1, \dots, t_k) \ne (k, 0, \dots, 0)$ in the inner sum), not weight $k - 1$. Because Eq. (3.5) is used in the proof only to conclude that $H_k(\phi, \phi_1, \dots, \phi_{k-1})$ depends only on derivatives up to order $k - 1$ and is uniformly bounded by a finite constant $\lambda_k$ (lines 433–435), Theorem 1 itself remains unaffected once weight-$k$ partitions are used.
- **Lean counterexample**: `Papers.arxiv_2604_14244.counterexample_Hk_weight_k_sub_one` (`Papers/arxiv_2604_14244/Errata.lean`), evaluated at $k = 2$, $x = 0$ on $h(x) = 2x + \frac{1}{10}\sin x$, $f(x) = 3x$, $g(x) = 0$, $\phi(x) = \sin x$, $\phi_1(x) = \cos x$, $\phi_2(x) = -\sin x$, where the displayed weight-$(k-1) = 1$ sums in Eq. (3.5) evaluate to $\frac{20}{63}$ while $(\Lambda(\phi))''(0) = 0$.
- **Formalized statement**: `Papers.arxiv_2604_14244.repaired_psik_succ` (`Papers/arxiv_2604_14244/Errata.lean`), defining `hkExpr` via weight-$k$ integer partitions in `Analysis.faaDiBrunoPartitions k`.

## Source & Attribution

- **Title**: *Higher regularity of solutions of an iterative functional equation*
- **Author(s)**: Liang Feng, Xiao Tang
- **Copyright**: Copyright © 2026 Liang Feng, Xiao Tang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.14244 (`arXiv:2604.14244v1`); arXiv math.GM (2026); compiled source `Smooth_solu._func._equa.-latex-FT.tex`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
- **Axioms**: Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)

## Mathematical Overview and Scope

This formalization covers all mathematical definitions, lemmas, Theorem 1, and the concrete example (Eq. (1.8)) of `arXiv:2604.14244v1` under standard Lean axioms:

1. **Function Spaces and Global Diffeomorphism Inversion** (`Papers/arxiv_2604_14244/Preliminaries.lean`):
   - Models $C_b^0(\mathbb{R})$ via `BoundedContinuousFunction ℝ ℝ` (`ℝ →ᵇ ℝ`), the closed ball $C_{b,\rho}^0(\mathbb{R})$ via `ClosedBallBcf ρ`, and the Lipschitz space $C_b^{0,1}(\mathbb{R}; L)$ via `LipBcf L`.
   - Proves continuity of addition, scalar multiplication, and pointwise multiplication on `ℝ →ᵇ ℝ` (Lemma 3), global $C^n$ diffeomorphism inversion `globalDiffeoOfDerivBound` for $C^n$ maps $h : \mathbb{R} \to \mathbb{R}$ with $|h'(x)| \ge m > 0$ (via `PaperLib.Analysis.Calculus.GlobalInverse.HadamardLevy`), global Lipschitz bound $m^{-1}$ for $h^{-1}$, uniform bounds on $(h^{-1})^{(j)}$ ($1 \le j \le n$), and continuity of $\mathcal{F}_j$, $\mathcal{G}$, and $\mathcal{B}$ (Lemma 4).

2. **Operators, Parameter Selection, and Fiber-Contraction Estimates** (`Papers/arxiv_2604_14244/Operators.lean` and `Papers/arxiv_2604_14244/JetDerivative.lean`):
   - Proves equivalence between $\phi(\phi(x)) = h(\phi(f(x))) + g(x)$ and $\phi = h^{-1} \circ (\phi^2 - g) \circ f^{-1}$ (`eq_iter_iff_eq_symm_comp`, Eq. (3.1)).
   - Proves existence of $\beta_0 > 0$ such that every $0 < \beta < \beta_0$ admits $L, \rho_1 > 0$ satisfying Eqs. (3.6), (3.7), and (3.8) (`exists_small_beta_params`), and inductive existence of $\rho_k > 0$ satisfying Eq. (3.9) (`exists_rho_k_of_bound`).
   - Defines $\Lambda(\phi) := h^{-1} \circ (\phi^2 - g) \circ f^{-1}$ (`lambdaOp`, Eq. (3.3)), proves `(A1)` that $\Lambda$ is a contraction on $C_b^{0,1}(\mathbb{R}; L)$ with factor $(L + 1)/m < 1$ (`contractingWith_lambdaOp`), constructs the higher-order coordinate maps $\Psi_{k+1}$ (`psiOp`, Eq. (3.4)) and jet terms $H_{k+1}$ (`hkExpr`, Eq. (3.5)), proves uniform fiber contractivity `(A2)` (`norm_psiOp_sub_le`), fiber continuity `(A3)` (`continuous_psiOp_fixed_last`), and the exact jet derivative identity $(\Lambda(\phi))^{(k+1)} = \Psi_{k+1}(\phi, \phi', \dots, \phi^{(k+1)})$ (`iteratedDeriv_lambdaOp_eq_psiOp`) using `PaperLib.Analysis.Calculus.FaaDiBruno` (Lemma 2).

3. **Bundle Fixed Point, Higher Regularity, and Concrete Example** (`Papers/arxiv_2604_14244/MainTheorem.lean`):
   - Applies the finite-product Fiber Contraction Theorem (`PaperLib.Topology.FixedPoint.FiberContraction`, Lemma 1) to the triangular bundle operator $\Gamma$ (`gammaMap`, Eq. (3.2)) on $C_b^{0,1}(\mathbb{R}; L) \times \prod_{k=1}^n C_{b,\rho_k}^0(\mathbb{R})$.
   - Proves $\phi_m \in C^n(\mathbb{R})$ and $\phi_m^{(k)} = \phi_{k,m}$ along $\Gamma^m(0)$ (`iterate_gammaMap_deriv`, Eq. (3.12)), passes to the uniform limit to establish $\phi \in C^n(\mathbb{R})$ with bounded derivatives up to order $n$ (`exists_contDiff_sol_of_params`), deduces **Theorem 1** (`exists_contDiff_sol_iter_func_eq`), and instantiates the example $\phi(\phi(x)) = 2\phi(3x) + \frac{\sin x}{100}$ (`exists_contDiff_sol_example_equation`, Eq. (1.8)).

4. **Source Display-Formula Counterexamples and Amended Identities** (`Papers/arxiv_2604_14244/Errata.lean`, documented in `## Formalization Notes`):
   - Documents two display-formula discrepancies in Eq. (3.4) (at $k = 1$) and Eq. (3.5) (partition weight $k - 1$ vs $k$), with compiling counterexamples on genuine Theorem 1 functions and amended identities.

## Source-to-Formalization Correspondence

| Source Reference | Source Statement / Object | Lean Identifier | Module | Status | Binding / Hypothesis Notes | Proof Fidelity |
| --- | --- | --- | --- | --- | --- | --- |
| Sec. 1, Theorem 1 (lines 142–157) | Existence of bounded $C^n$ solution $\phi$ with bounded derivatives $1 \le k \le n$ for small $\beta > 0$ | `Papers.arxiv_2604_14244.exists_contDiff_sol_iter_func_eq` | `Papers/arxiv_2604_14244/MainTheorem.lean` | Formalized | Exact hypotheses ($n \ge 2$, $m > 1$, $\alpha > 0$, $\|h^{(k)}\|, \|f^{(k)}\| < \infty$, $\|g\| < \infty$, $\|g^{(k)}\| \le \beta$) | Faithful proof via `gammaMap`, fiber contraction, and uniform derivative convergence |
| Sec. 1, Example, Eq. (1.8) (lines 163–175) | Bounded $C^n$ solution for $\phi(\phi(x)) = 2\phi(3x) + \frac{\sin x}{100}$ ($m = \frac{3}{2}, \alpha = 2, \beta = \frac{1}{100}, L = \frac{1}{100}, \rho_1 = \frac{1}{2}$) | `Papers.arxiv_2604_14244.exists_contDiff_sol_example_equation` | `Papers/arxiv_2604_14244/MainTheorem.lean` | Formalized | Matches the exact functions and numerical parameters from the paper | Instantiates `exists_contDiff_sol_of_params` directly |
| Sec. 2, Lemma 1 (lines 182–188) | Fiber Contraction Theorem on finite products of complete metric spaces | `Topology.existsUnique_fixedPoint_of_fiberContraction`, `Topology.tendsto_iterate_of_fiberContraction` | `PaperLib/Topology/FixedPoint/FiberContraction.lean` | Formalized | Universe-polymorphic finite-product formulation | Complete proof via strong induction on coordinates |
| Sec. 2, Lemma 2 (lines 190–194) | Univariate $n$-th derivative of composition $h \circ g$ (Faà di Bruno's formula) | `Analysis.iteratedDeriv_comp_eq_faaDiBruno`, `Analysis.iteratedDeriv_comp_eq_principal_add` | `PaperLib/Analysis/Calculus/FaaDiBruno.lean` | Formalized | Stated over any `NontriviallyNormedField 𝕜` | Complete partition-based proof |
| Sec. 2, Spaces $C_b^0, C_{b,\rho}^0, C_b^{0,1}$ (lines 199–213) | Bounded continuous functions, closed $\rho$-ball, and $L$-Lipschitz bounded continuous functions | `BoundedContinuousFunction ℝ ℝ`, `ClosedBallBcf`, `LipBcf` | `Papers/arxiv_2604_14244/Preliminaries.lean` | Formalized | Standard `ℝ →ᵇ ℝ` carrier and subtypes | Complete metric space instances verified |
| Sec. 2, Lemma 3 (lines 226–258) | Continuity preservation under $\oplus$, $\bullet$, and $\odot$ with respect to the first $k$ coordinates | `opAdd`, `opScalarMul`, `opMul`, `continuous_opAdd_of_continuous`, `continuous_opMul_of_continuous` | `Papers/arxiv_2604_14244/Preliminaries.lean` | Formalized | Both general topological and product-space fiber-continuity forms | Complete norm-estimate proof |
| Sec. 2, Lemma 4 (lines 261–329) | Continuity of $\mathcal{F}_j$, $\mathcal{G}$, and $\mathcal{B}$ | `continuous_fOp`, `continuous_gOp`, `continuous_bOp` | `Papers/arxiv_2604_14244/Preliminaries.lean` | Formalized | Exact domains and codomains | Compact-interval uniform continuity proof |
| Sec. 3, Eq. (3.1) & Bijectivity (lines 338–350) | Global diffeomorphism inversion of $h, f$ and equivalence $\phi(\phi(x)) = h(\phi(f(x))) + g(x) \iff \phi = h^{-1}\circ(\phi^2 - g)\circ f^{-1}$ | `globalDiffeoOfDerivBound`, `eq_iter_iff_eq_symm_comp`, `isFixedPt_lambdaOp_iff` | `Papers/arxiv_2604_14244/Preliminaries.lean` & `Papers/arxiv_2604_14244/Operators.lean` | Formalized | Uses Hadamard–Lévy global inverse theorem | Complete proof including derivative bounds for $h^{-1}, f^{-1}$ |
| Sec. 3, Eqs. (3.2), (3.3), (3.4), (3.5) (lines 354–393) | Operators $\Lambda$, $\Psi_k$, $H_k$, and bundle map $\Gamma$ | `lambdaOp`, `psiOp`, `hkExpr`, `gammaMap` | `Papers/arxiv_2604_14244/Operators.lean` & `Papers/arxiv_2604_14244/MainTheorem.lean` | Formalized | Repaired $k = 1$ formula and weight-$k$ partition sums (see `## Formalization Notes`) | Exact structural jet representation |
| Sec. 3, Eqs. (3.6)–(3.9) (lines 395–435) | Existence of $L, \rho_1, \dots, \rho_n > 0$ for sufficiently small $\beta > 0$ | `exists_small_beta_params`, `exists_rho_k_of_bound`, `exists_rhoSeq` | `Papers/arxiv_2604_14244/Operators.lean` & `Papers/arxiv_2604_14244/MainTheorem.lean` | Formalized | Explicit quadratic root and geometric-growth threshold $\beta_0$ | Constructive algebraic proof |
| Sec. 3, (A1)–(A3) & Eq. (3.12) (lines 437–468) | Contractivity of $\Lambda$, uniform fiber contractivity and fiber continuity of $\Psi_k$, and derivative preservation along $\Gamma^m(0)$ | `contractingWith_lambdaOp`, `norm_psiOp_sub_le`, `continuous_psiOp_fixed_last`, `iteratedDeriv_lambdaOp_eq_psiOp`, `iterate_gammaMap_deriv` | `Papers/arxiv_2604_14244/Operators.lean`, `Papers/arxiv_2604_14244/JetDerivative.lean`, `Papers/arxiv_2604_14244/MainTheorem.lean` | Formalized | Contraction factors $(L+1)/m$ and $(\rho_1^k + \rho_1)/(m\alpha^k)$ | Complete proof |
