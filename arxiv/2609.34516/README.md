# On the Nazarov--Shcheglova Conjecture for Sharp Sobolev Inequalities: The Case $(n,p)=(3,2)$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the Nazarov--Shcheglova Conjecture for Sharp Sobolev Inequalities: The Case (n,p)=(3,2)*
- **Author(s)**: Mohamed Jleli, Bessem Samet
- **Copyright**: Copyright © 2026 Mohamed Jleli, Bessem Samet (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.34516 (`arXiv:2609.34516v1`); arXiv math.CA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization establishes Theorem 1.1 and every supporting definition, lemma, proposition, and corollary of Jleli and Samet (`arXiv:2609.34516v1`) in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

1. **Sharp constant**:
   $$\lambda_3(3, 1, 2, 1) = \frac{1}{32\sqrt{5}}, \qquad \lambda_3(3, 0, 2, \infty) = \frac{1}{64\sqrt{5}}.$$
2. **Coincidence of extremal families**: The extremal functions in $\mathring W_2^3(0, 1)$ for $\lambda_3(3, 1, 2, 1)$ and $\lambda_3(3, 0, 2, \infty)$ are precisely the nonzero scalar multiples $\{c U_* : c \ne 0\}$ of the piecewise quintic extremal function
   $$U_*(x) = \begin{cases} x^3(16x^2 - 25x + 10), & 0 \le x \le \tfrac{1}{2}, \\ (1-x)^3\bigl(16(1-x)^2 - 25(1-x) + 10\bigr), & \tfrac{1}{2} \le x \le 1. \end{cases}$$
3. **Midpoint symmetry**: Every extremal function satisfies $u(1 - x) = u(x)$ for all $x \in [0, 1]$.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2609_34516` and are re-exported by `Papers/arxiv_2609_34516.lean`:

- **`Papers/arxiv_2609_34516/SobolevSpace.lean`**: One-dimensional Sobolev spaces $W_p^n(a, b)$ and $\mathring W_p^n(0, 1)$, iterated weak derivatives (`sobolevDerivL`, `sobolevDerivW1pL`), sharp Sobolev constants $\lambda_3(n, k, p, q)$ (`lambda3`), extremal predicates (`IsExtremalLambda3`), midpoint symmetry (`IsSymmetricMidpoint01`), the constrained Sobolev space $X \subset H_0^2(-1, 1)$ (`spaceX`), the second-derivative operator $D^2$ (`operatorD2`), and the reduced constant $C_*$ (`constantCStar`).
- **`Papers/arxiv_2609_34516/Primitives.lean`**: Iterated integral primitive constructors in $W_2^2(a, b)$ (`exists_wkp2_of_primitive`) and $W_2^3(0, 1)$ (`exists_wkp3_of_primitive`), together with the affine rescaling operator $T : \mathring W_2^3(0, 1) \to X$ (`rescaleOpT`) and its derivative identities.
- **`Papers/arxiv_2609_34516/Rescaling.lean`**: Lemma 2.2(iii)--(iv): bijectivity of $T$ (`rescaleOpT_bijective`), the norm rescaling identity (2.12) (`rescaleOpT_norm_ratio`), $\lambda_3(3, 1, 2, 1) = C_* / (4\sqrt{2})$ (`lambda3_3_1_2_1_eq_of_CStar`), and the equivalence of extremals (`isExtremalLambda3_3_1_2_1_iff_isExtremalCStar`).
- **`Papers/arxiv_2609_34516/OperatorReduction.lean`**: The quadratic polynomial subspace $\mathcal{P}_2 = \operatorname{span}\{1, t, t^2\} \subset L^2(-1, 1)$ (`poly2Submodule`), orthogonal projection $\Pi_2$ (`projPoly2`), truncated ramp functions $\phi_x(t) = (x - t)_+$ (`rampPhi`) and projections $r_x = (I - \Pi_2)\phi_x$ (`projRampR`), Lemma 2.1 (boundedness of $A : L^2(-1, 1) \to L^1(-1, 1)$, `operatorA`, `norm_operatorA_le`) and its adjoint $A^* : L^\infty(-1, 1) \to L^2(-1, 1)$ (`operatorAStar`), and Lemma 2.2(i)--(ii) (`operatorD2_bijective_onto_orthogonal`, `operatorA_comp_operatorD2`, `constantCStar_eq_opNorm_operatorA`, `opNorm_operatorAStar_eq_opNorm_operatorA`).
- **`Papers/arxiv_2609_34516/ReflectionAndKernels.lean`**: Reflection operators $R_2$ and $R_\infty$ (`reflectL2`, `reflectLInfty`), Lemma 2.3 (`projPoly2_comm_reflectL2`, `projRampR_neg`), Lemma 2.4 (`oddPart`, `evenPart`, `operatorAStar_comm_reflect`, `norm_sq_operatorAStar_decomp`), Gram kernels $K, K_-, K_+$ and functions $\kappa_-, \kappa_+$, and Lemma 2.5 (`gramKernelMinus_eq`, `gramKernelMinus_pos`, `kappaMinus_eq`, `kappaPlus_sq_eq`).
- **`Papers/arxiv_2609_34516/ComponentEstimates.lean`**: Lemma 2.6 (`odd_component_norm_sq_le`, `odd_component_norm_sq_eq_iff`), cumulative weight $W(x) = \int_0^x \kappa_-(s)\,ds$ (`weightW`), Bernstein polynomial expansions of $R_-$ and $R_+$ (`polyRMinus_bernstein`, `polyRPlus_bernstein`), and strict tail inequalities (2.32)--(2.33) (`rhoFn_sq_mul_weightW_lt`, `rhoFn_sq_mul_weightW_compl_lt`).
- **`Papers/arxiv_2609_34516/EvenEstimate.lean`**: Lemma 2.7 (`even_integral_strict_lt`) and Corollary 2.8 (`even_component_norm_sq_lt`).
- **`Papers/arxiv_2609_34516/SharpConstant.lean`**: Section 3, Step 1: $\|A^*\|_{\infty\to 2} = C_* = \frac{1}{4\sqrt{10}}$ (`opNorm_operatorAStar_eq`, `constantCStar_eq`), $\lambda_3(3, 1, 2, 1) = \frac{1}{32\sqrt{5}}$ (`lambda3_3_1_2_1_eq`), and uniqueness of $\pm g_0$ as extremals for $A^*$ (`extremal_operatorAStar_iff`).
- **`Papers/arxiv_2609_34516/ExtremalFunctions.lean`**: Section 3, Step 2: explicit extremals $f_0 = A^* g_0$ (`extremalFunctionF0`), $V_0 \in X$ (`extremalFunctionV0`), and $U_* \in \mathring W_2^3(0, 1)$ (`extremalFunctionUStar`), uniqueness of extremals up to nonzero scalar multiples for $C_*$ and $\lambda_3(3, 1, 2, 1)$ (`isExtremalCStar_iff`, `isExtremalLambda3_3_1_2_1_iff`), and midpoint symmetry of $U_*$ (`isSymmetricMidpoint01_extremalFunctionUStar`).
- **`Papers/arxiv_2609_34516/MainTheorem.lean`**: Section 3, Step 3 and Theorem 1.1: Riesz kernel $\sigma_x$ on $(0, 1)$ (`sigmaKernel`, `norm_sq_sigmaKernel_eq`, `norm_sigmaKernel_le`, `norm_sigmaKernel_eq_iff`), $\lambda_3(3, 0, 2, \infty) = \frac{1}{64\sqrt{5}}$ (`lambda3_3_0_2_top_eq`), characterization of extremals for $\lambda_3(3, 0, 2, \infty)$ (`isExtremalLambda3_3_0_2_top_iff`), and the full statement of Theorem 1.1 (`main_theorem`).
