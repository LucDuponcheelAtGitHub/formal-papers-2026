# Formalization of `arXiv:2602.04576`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Lifting solutions of polynomial equations on matrices over field to complete local principal ideal rings*
- **Author(s)**: Saikat Panja, Ayon Roy, Anupam Singh
- **Copyright**: Copyright © 2026 Saikat Panja, Ayon Roy, Anupam Singh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.04576v1 (`arXiv:2602.04576v1`); arXiv math.GR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
- **Status**: Complete formalization of all compiled definitions, propositions, lemmas, corollaries, examples, and theorems in Sections 1 and 2, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Mathematical Overview

Let $\widehat{\mathscr{O}}$ be a local principal ideal ring complete with respect to its unique maximal ideal $\mathfrak{m}$ whose residue field $k$ has characteristic different from $2$, and let $\mathscr{O}_\ell = \widehat{\mathscr{O}} / \mathfrak{m}^\ell$ for $\ell \ge 1$. For a cyclic matrix $A \in \mathrm{M}_n(\widehat{\mathscr{O}})$ (meaning $\overline{A} \in \mathrm{M}_n(k)$ admits a cyclic vector), this formalization establishes:

1. **Null Ideals & Centralizers (`Basic.lean`, `CyclicNullIdeal.lean`)**:
   - The canonical inverse-limit ring isomorphism $\mathscr{T}^* : \mathrm{M}_n(\widehat{\mathscr{O}}) \simeq+* \varprojlim_{j \ge 1} \mathrm{M}_n(\mathscr{O}_j)$ and its compatibility with univariate and multivariable polynomial evaluation.
   - Characterization of cyclic matrices via Krylov matrix invertibility (`isCyclicMatrix_iff_exists_isUnit_krylov`) and cyclic module generation over $\mathscr{R}[t]$ (`isCyclicMatrix_iff_exists_span_range_eq_top`), generation of the null ideal $N_A^{\mathscr{R}} = \langle \chi(A) \rangle$, and equality of the centralizer algebra $\mathscr{Z}_{\mathrm{M}_n(\mathscr{R})}(A) = \mathscr{R}[A]$.
   - **Proposition `Null ideal`** (`proposition_nullIdeal`): for monic $F(t) \in N_A^{\widehat{\mathscr{O}}}$ with $\deg(\overline{F}) = \deg(\mathrm{Min}_{k,\overline{A}})$, $N_{A_{i+1}}^{\mathscr{O}_{i+1}} = \langle F_{i+1}(t) \rangle$ for all $i \in \mathbb{N}$.
   - **Corollary `char poly and null ideal`** (`corollary_charpoly_and_nullIdeal`): for cyclic $A$, $\chi(A_{j+1})(t)$ generates $N_{A_{j+1}}^{\mathscr{O}_{j+1}}$ and is the unique monic annihilating polynomial of minimal degree.

2. **Univariate Hensel Lifting on Cyclic Matrices (`UnivariateLifting.lean`)**:
   - First-order matrix Taylor expansion $F(B + D) = F(B) + F'(B)D$ for commuting matrices with $D^2 = 0$ (`aeval_add_of_commute_of_sq_eq_zero`), and Cayley–Hamilton representation of $M^{-1}$ as a polynomial in $M$ (`exists_aeval_inv_of_isUnit`).
   - **Proposition `prop:hens-root-full`** (`proposition_hens_root_full`): lifting simple roots $\widetilde{B} \in \mathrm{M}_n(k)$ of $\overline{F}(\widetilde{B}) = \overline{A}$ to $\mathrm{M}_n(\mathscr{O}_2)$.
   - **Claim 1** (`univariate_step_lift`): inductive step lifting solutions from $\mathscr{O}_i$ to $\mathscr{O}_{i+1}$.
   - **Theorem `lift-length two`** (`theorem_lift_univariate`): full Hensel lifting of a solution $\widetilde{B} \in \mathrm{M}_n(k)$ with $\overline{F}'(\widetilde{B}) \in \mathrm{GL}_n(k)$ to $B \in \mathrm{M}_n(\widehat{\mathscr{O}})$ satisfying $\overline{B} = \widetilde{B}$ and $F(B) = A$.

3. **Multivariable Lifting, $5$-adic Examples, and Group Word Maps (`MultivariateLifting.lean`, `Examples.lean`)**:
   - First-order multivariable matrix Taylor expansion (`evalMvMatrix_add_of_mul_eq_zero`).
   - **Theorem `thm:n-var`** (`theorem_lift_multivariate`): lifting a pairwise commuting tuple $(\widetilde{B}_1, \dots, \widetilde{B}_m) \in \mathrm{M}_n(k)^m$ solving $\overline{F}(\widetilde{\mathbf{B}}) = \overline{A}$ with $\frac{\partial \overline{F}}{\partial x_i}(\widetilde{\mathbf{B}}) \in \mathrm{GL}_n(k)$ for $1 \le i \le r$ ($1 \le r \le m$) to a pairwise commuting tuple $\mathbf{B} \in \mathrm{M}_n(\widehat{\mathscr{O}})^m$ solving $F(\mathbf{B}) = A$, covering both Case I ($\operatorname{char}(k) \nmid r$) and Case II ($\operatorname{char}(k) \mid r$, $\operatorname{char}(k) \neq 2$).
   - **Section 2 Example** (`example_padic_five_lift`, `example_padic_five_concrete_lift`): worked $5$-adic example over $\mathbb{Z}_5$ for $F(x, y) = xy + y^2$ and $A = \operatorname{diag}(0, 9)$, verifying all hypotheses of Theorem `thm:n-var` (including cyclicity of $A$, $\operatorname{char}(k) \neq 2$, and invertibility of the partial-derivative matrices $\frac{\partial \overline{F}}{\partial x}(\widetilde{\mathbf{B}}) = \widetilde{B}_2$ and $\frac{\partial \overline{F}}{\partial y}(\widetilde{\mathbf{B}}) = \widetilde{B}_2^2$) alongside the explicit lifted matrices, plus a univariate witness (`example_padic_five_univariate_lift`) and the Section 1 non-lifting counterexample over $\mathbb{Z}/9\mathbb{Z}$ (`example_zmod9_no_square_root`).
   - **Section 2 Remark** (`corollary_positive_word_lift`): lifting pairwise commuting solutions of positive group word equations $\widetilde{w}(x_1, \dots, x_m) = \overline{A}$ from $\mathrm{GL}_n(k)^m$ to $\mathrm{GL}_n(\widehat{\mathscr{O}})^m$.

## Section-to-Module Mapping

| Paper Location | Statement / Construction | Lean Module & Declaration |
|:--- |:--- |:--- |
| Section 1 (`sec-intro.tex`) | Non-lifting counterexample $B^2 = \operatorname{diag}(5,2)$ over $\mathbb{Z}/9\mathbb{Z}$ | [`Examples.lean`](Papers/arxiv_2602_04576/Examples.lean) (`example_zmod9_no_square_root`) |
| Section 1.1 (`sec-intro.tex`) | Quotient tower $\mathscr{O}_\ell$, reductions $\theta_\ell, \widehat{\theta}_\ell$ | [`Basic.lean`](Papers/arxiv_2602_04576/Basic.lean) (`levelRing`, `levelProj`, `levelMap`, `levelToResidue`, `residueRingEquiv`) |
| Section 1.1 (`sec-intro.tex`) | Multivariable polynomial evaluation on matrices | [`Basic.lean`](Papers/arxiv_2602_04576/Basic.lean) (`evalMvMatrix`, `evalMvMatrix_mul_of_commute`) |
| Section 1.1 (`sec-intro.tex`) | Null ideal $N_A^{\mathscr{R}}$, centralizer $\mathscr{Z}_{\mathrm{M}_n(\mathscr{R})}(A)$, cyclic matrices | [`CyclicNullIdeal.lean`](Papers/arxiv_2602_04576/CyclicNullIdeal.lean) (`nullIdeal`, `IsCyclicMatrix`, `isCyclicMatrix_iff_exists_span_range_eq_top`, `nullIdeal_eq_span_charpoly_of_isCyclic`, `centralizer_eq_adjoin_of_isCyclic`) |
| Section 2 (`sec-res.tex`) | Proposition `prop:hens-root-full` | [`UnivariateLifting.lean`](Papers/arxiv_2602_04576/UnivariateLifting.lean) (`proposition_hens_root_full`) |
| Section 2 (`sec-res.tex`) | Proposition `Null ideal` | [`CyclicNullIdeal.lean`](Papers/arxiv_2602_04576/CyclicNullIdeal.lean) (`proposition_nullIdeal`) |
| Section 2 (`sec-res.tex`) | Corollary `char poly and null ideal` | [`CyclicNullIdeal.lean`](Papers/arxiv_2602_04576/CyclicNullIdeal.lean) (`corollary_charpoly_and_nullIdeal`) |
| Section 2 (`sec-res.tex`) | Inverse-limit isomorphism $\mathscr{T}^*$ | [`Basic.lean`](Papers/arxiv_2602_04576/Basic.lean) (`CompatibleMatrixSeq`, `matrixProjLimEquiv`, `matrixProjLimEquiv_aeval`, `matrixProjLimEquiv_mvAeval`) |
| Section 2 (`sec-res.tex`) | Claim 1 & Theorem `lift-length two` | [`UnivariateLifting.lean`](Papers/arxiv_2602_04576/UnivariateLifting.lean) (`univariate_step_lift`, `theorem_lift_univariate`) |
| Section 2 (`sec-res.tex`) | Theorem `thm:n-var` | [`MultivariateLifting.lean`](Papers/arxiv_2602_04576/MultivariateLifting.lean) (`theorem_lift_multivariate`) |
| Section 2 (`sec-res.tex`) | Example over $\mathbb{Z}_5$ & univariate witness | [`Examples.lean`](Papers/arxiv_2602_04576/Examples.lean) (`example_padic_five_lift`, `example_padic_five_concrete_lift`, `example_padic_five_univariate_lift`) |
| Section 2 (`sec-res.tex`) | Remark on positive word maps in $\mathrm{GL}_n$ | [`MultivariateLifting.lean`](Papers/arxiv_2602_04576/MultivariateLifting.lean) (`corollary_positive_word_lift`) |
