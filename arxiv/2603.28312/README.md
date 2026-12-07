# Coxeter Graphs for Super Weyl Groups of Exceptional Classical Lie Superalgebras (`arXiv:2603.28312v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Section 3.2, Case 4 of the fundamental systems of $F(4)$ (`Exceptional.tex`, line 550)**:
   - **Printed statement**: The fourth family in the classification of fundamental systems of $F(4)$ is printed as
     $$\widetilde{\Pi}' = \left\{\tfrac{1}{2}(s\delta + t_i\varepsilon_i - t_j\varepsilon_j - t_k\varepsilon_k),\; \tfrac{1}{2}(-s\delta + t_i\varepsilon_i - t_j\varepsilon_j + t_k\varepsilon_k),\; t_i\varepsilon_i - t_j\varepsilon_j,\; \tfrac{1}{2}(s\delta - t_i\varepsilon_i + t_j\varepsilon_j + t_k\varepsilon_k)\right\},$$
     where $s, t_i, t_j, t_k \in \{1, -1\}$ and $\{i, j, k\} = \{1, 2, 3\}$.
   - **Note**: The sum of the first two roots is
     $$\tfrac{1}{2}(s\delta + t_i\varepsilon_i - t_j\varepsilon_j - t_k\varepsilon_k) + \tfrac{1}{2}(-s\delta + t_i\varepsilon_i - t_j\varepsilon_j + t_k\varepsilon_k) = t_i\varepsilon_i - t_j\varepsilon_j,$$
     which coincides with the third listed element. Consequently, the four listed vectors span a $3$-dimensional subspace rather than the $4$-dimensional Cartan dual $\mathfrak{h}^*$ and are linearly dependent, so they do not form a fundamental system of $F(4)$.
   - **Counterexample & Formalization**:
     - `Papers.arxiv_2603_28312.case4_source_typo_linear_dependent` (`Papers/arxiv_2603_28312/F4Basic.lean`) proves the linear dependence relation $\tfrac{1}{2}(d + e_1 - e_2 - e_3) + \tfrac{1}{2}(-d + e_1 - e_2 + e_3) = e_1 - e_2$ over any characteristic-zero field.
     - `Papers.arxiv_2603_28312.case4_source_typo_not_linearIndependent` (`Papers/arxiv_2603_28312/F4Basic.lean`) exhibits an explicit counterexample over $\mathbb{Q}$ for $(s, t_1, t_2, t_3) = (1, 1, 1, 1)$ and $(i, j, k) = (1, 2, 3)$, proving `¬ LinearIndependent ℚ ...`.
     - Replacing the third root $t_i\varepsilon_i - t_j\varepsilon_j$ by $t_j\varepsilon_j - t_k\varepsilon_k$ (`Papers.arxiv_2603_28312.fundamentalSystemCase4F4` in `Papers/arxiv_2603_28312/F4Basic.lean`) yields the $96$ linearly independent fundamental systems of Case 4, completing the $576$-element orbit of fundamental systems closed under all even and odd reflections (`fundamentalSystemsF4_card`, `reflectionFinsetF4_mem_fundamentalSystemsF4`).

2. **Section 3.2, Cases (iii) and (iv) for the orbit period of $\widehat{r}_\delta \cdot \widehat{r}_\gamma$ in $F(4)$ (`Exceptional.tex`, lines 687–711)**:
   - **Printed statement**: In Case (iii), the text states that if $\widetilde{\Pi}' = \{s\gamma, \alpha_1, \alpha_2, \alpha_3\}$ with $\alpha_i \ne \pm\delta$ ($i = 1, 2, 3$), then $\widehat{r}_\delta(\alpha_i), \widehat{r}_\delta \cdot \widehat{r}_\gamma(\alpha_i) \ne \pm\gamma$ and the order of $\widehat{r}_\delta \cdot \widehat{r}_\gamma$ on $\widetilde{\Pi}'$ is $4$; Case (iv) makes the analogous claim for $\widetilde{\Pi}' = \{s(\gamma - \delta), \alpha_1, \alpha_2, \alpha_3\}$ with $\alpha_i \ne \pm\delta$.
   - **Note**: Excluding $\pm\delta$ from $\widetilde{\Pi}'$ alone is insufficient when $\widetilde{\Pi}'$ belongs to Family 4 and contains both $\pm\gamma$ and $\pm(\gamma - \delta)$: in that case $\widehat{r}_\gamma(\widetilde{\Pi}')$ contains $\pm\delta$, so the orbit falls into Cases (i)–(ii) and has period $6$ rather than $4$.
   - **Counterexample & Formalization**:
     - `Papers.arxiv_2603_28312.orbit_four_mul_three_case_iii_counterexample` (`Papers/arxiv_2603_28312/F4.lean`) constructs the Family 4 fundamental system $F = \{\gamma, \tfrac{1}{2}(-\delta - \varepsilon_1 - \varepsilon_2 + \varepsilon_3), \varepsilon_2 - \varepsilon_3, \tfrac{1}{2}(\delta - \varepsilon_1 - \varepsilon_2 - \varepsilon_3)\}$, proving $\gamma \in F$ and $\pm\delta \notin F$, while $\delta \in \widehat{r}_\gamma(F)$, $(\widehat{r}_\delta \cdot \widehat{r}_\gamma)^4(F) \ne F$, and $(\widehat{r}_\delta \cdot \widehat{r}_\gamma)^6(F) = F$.
     - `Papers.arxiv_2603_28312.orbit_four_mul_three_case_iv_counterexample` (`Papers/arxiv_2603_28312/F4.lean`) constructs the Family 4 fundamental system $F' = \{\gamma - \delta, \tfrac{1}{2}(\delta + \varepsilon_1 + \varepsilon_2 - \varepsilon_3), -\varepsilon_2 + \varepsilon_3, -\gamma\}$, proving $\gamma - \delta \in F'$ and $\pm\delta \notin F'$, while $-\delta \in \widehat{r}_\gamma(F')$, $(\widehat{r}_\delta \cdot \widehat{r}_\gamma)^4(F') \ne F'$, and $(\widehat{r}_\delta \cdot \widehat{r}_\gamma)^6(F') = F'$.
     - `Papers.arxiv_2603_28312.orbit_four_mul_three_case_iii` and `Papers.arxiv_2603_28312.orbit_four_mul_three_case_iv` (`Papers/arxiv_2603_28312/F4.lean`) include the sharp exclusion $\pm\delta \notin \widehat{r}_\gamma(\widetilde{\Pi}')$, establishing exact orbit period $4$ on the remaining systems.

3. **Section 2, Non-degeneracy parameters $\alpha \ne 0$ and $\alpha + 1 \ne 0$ for $D(2,1;\alpha)$ (`Exceptional.tex`, lines 234–240, 266)**:
   - **Printed statement**: Section 2.1 recalls that $D(2,1;\alpha)$ is a family of simple contragredient Lie superalgebras depending on $\alpha$ (noting $\alpha \ne 0$ in the parameter isomorphisms), and Theorem 2.1 states the Coxeter graph of $\widehat{\mathscr{C}}$ without repeating parameter exclusions in its theorem block.
   - **Note & Formalization**: Simplicity of $D(2,1;\alpha)$ and non-degeneracy of the invariant bilinear form $(\delta, \delta) = -(1+\alpha)$, $(\varepsilon_1, \varepsilon_1) = 1$, $(\varepsilon_2, \varepsilon_2) = \alpha$ require $\alpha \ne 0$ and $\alpha + 1 \ne 0$ (otherwise $2\varepsilon_2$ or $2\delta$ becomes isotropic and the corresponding orthogonal reflection degenerates). `Papers/arxiv_2603_28312/D21Alpha.lean` makes `hα₀ : α ≠ 0` and `hα₁ : α + 1 ≠ 0` explicit in `genD21`, `thm_excep_d`, and `coxeterQuotientD21_surjective`, and proves sharpness at the excluded values in `reflectionD21_degenerate_zero` and `reflectionD21_degenerate_add_one_zero`.

## Source & Attribution

- **Title**: *Coxeter Graphs for Super Weyl Groups of Exceptional Classical Lie Superalgebras*
- **Author(s)**: Yuhui Shen, Zhiyang Tan
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2603.28312 (`arXiv:2603.28312v2`); arXiv math.RT (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors is implied.

## Overview & Mathematical Scope

This directory contains a complete Lean 4 formalization of Yuhui Shen and Zhiyang Tan, *Coxeter Graphs for Super Weyl Groups of Exceptional Classical Lie Superalgebras* (`arXiv:2603.28312v2`), establishing the Coxeter matrices, Coxeter graphs, and canonical surjective Coxeter group quotient homomorphisms for the super Weyl groups $\widehat{\mathscr{C}}$ of the three exceptional basic classical Lie superalgebras $D(2,1;\alpha)$, $F(4)$, and $G(3)$ over an arbitrary field $K$ of characteristic zero (`[Field K] [DecidableEq K] [CharZero K]`).

All declarations and proofs in this formalization are verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Module Structure

- **`PaperLib.Algebra.LieSuperalgebra.SuperWeylGroup`** (`PaperLib/Algebra/LieSuperalgebra/SuperWeylGroup.lean`): General universe-polymorphic theory of even orthogonal reflections $r_\alpha$, isotropic odd reflections $\widehat{r}_\beta$ on finite root sets, involutivity on opposite-free fundamental systems, commutation of orthogonal even and odd reflections, the super Weyl group $\widehat{\mathscr{C}}$ generated by involutive reflections, its associated `CoxeterMatrix`, the canonical surjective homomorphism from `CoxeterMatrix.Group` onto $\widehat{\mathscr{C}}$, and orbit-period order criteria.
- **`Papers/arxiv_2603_28312/D21Alpha.lean`** (`Papers.arxiv_2603_28312.D21Alpha`): Formalizes Section 2 (Theorem 2.1):
  - Weight space $\mathfrak{h}^* \cong K^3$, symmetric bilinear form `bilinFormD21` with $(\delta, \delta) = -(1+\alpha)$, $(\varepsilon_1, \varepsilon_1) = 1$, $(\varepsilon_2, \varepsilon_2) = \alpha$ for $\alpha \notin \{0, -1\}$, the $6$ even roots and $8$ isotropic odd roots (`rootsD21_card`), and the $32$ fundamental systems partitioned into $4$ families (`fundamentalSystemsD21_card`).
  - Case-by-case orbit period analysis ($6, 4, 2 \implies \mathrm{lcm} = 12$) for $\widehat{r}_{\delta+\varepsilon_1+\varepsilon_2} \cdot \widehat{r}_{2\delta}$, $\widehat{r}_{\delta+\varepsilon_1+\varepsilon_2} \cdot \widehat{r}_{2\varepsilon_1}$, and $\widehat{r}_{\delta+\varepsilon_1+\varepsilon_2} \cdot \widehat{r}_{2\varepsilon_2}$.
  - `thm_excep_d` & `coxeterQuotientD21_surjective`: proves that the Coxeter graph of $\widehat{\mathscr{C}}(D(2,1;\alpha))$ is the $4$-vertex star graph with center $\widehat{r}_{\delta+\varepsilon_1+\varepsilon_2}$ and edge labels $12$, and constructs the canonical surjective quotient from its Coxeter group.
- **`Papers/arxiv_2603_28312/F4Basic.lean`** (`Papers.arxiv_2603_28312.F4Basic`): Formalizes Section 3.1 and the fundamental-system classification of Section 3.2:
  - Weight space $\mathfrak{h}^* \cong K^4$, symmetric bilinear form `bilinFormF4` with $(\varepsilon_i, \varepsilon_i) = 1$ and $(\delta, \delta) = -3$, the $20$ even roots and $16$ isotropic odd roots (`rootsF4_card`), and the $576$ fundamental systems partitioned into $6$ parametric families (`fundamentalSystemsF4_card`).
  - Documents and proves the linear dependence of the printed Case 4 quadruple in `case4_source_typo_linear_dependent` and `case4_source_typo_not_linearIndependent` (see `## Formalization Notes`).
- **`Papers/arxiv_2603_28312/F4Action.lean`** (`Papers.arxiv_2603_28312.F4Action`): Reflection actions on the $576$ fundamental systems of $F(4)$ (`reflectionFinsetF4`, `stepParamF4`, `genF4`, `superWeylGroupF4`).
- **`Papers/arxiv_2603_28312/F4.lean`** (`Papers.arxiv_2603_28312.F4`): Formalizes the orbit periods and Theorem 3.1 of Section 3.2:
  - Closure and involutivity of the $5$ generating reflections on the $576$ fundamental systems (`genF4`), case-by-case orbit period analysis ($6, 4, 2 \implies \mathrm{lcm} = 12$) for $\widehat{r}_\delta \cdot \widehat{r}_\gamma$ and $\widehat{r}_{\varepsilon_3} \cdot \widehat{r}_\gamma$.
  - `thm_excep_f` & `coxeterQuotientF4_surjective`: proves that the Coxeter graph of $\widehat{\mathscr{C}}(F(4))$ is the $5$-vertex path graph $\widehat{r}_{\varepsilon_1-\varepsilon_2} - \widehat{r}_{\varepsilon_3-\varepsilon_1} - \widehat{r}_{\varepsilon_3} - \widehat{r}_\gamma - \widehat{r}_\delta$ with consecutive edge labels $3, 4, 12, 12$, and constructs the canonical surjective Coxeter quotient.
- **`Papers/arxiv_2603_28312/G3.lean`** (`Papers.arxiv_2603_28312.G3`): Formalizes Section 4 (Theorem 4.1):
  - Weight space `VG3 K` (`{v : Fin 4 → K // v 1 + v 2 + v 3 = 0}` realizing $\varepsilon_1 + \varepsilon_2 + \varepsilon_3 = 0$), symmetric bilinear form `bilinFormG3` with $(\delta, \delta) = 2$, $(\varepsilon_i, \varepsilon_i) = -2$, $(\varepsilon_i, \varepsilon_j) = 1$ ($i \ne j$), the $14$ even roots and $14$ odd roots (`rootsG3_card`), and the $96$ fundamental systems partitioned into $8$ families (`fundamentalSystemsG3_card`).
  - Case-by-case orbit period analysis for $\widehat{r}_{-\varepsilon_2} \cdot \widehat{r}_{\delta-\varepsilon_1}$ ($6, 4, 2 \implies \mathrm{lcm} = 12$) and $\widehat{r}_{-2\delta} \cdot \widehat{r}_{\delta-\varepsilon_1}$ ($4, 2 \implies \mathrm{lcm} = 4$).
  - `thm_excep_g` & `coxeterQuotientG3_surjective`: proves that the Coxeter matrix of $\widehat{\mathscr{C}}(G(3))$ equals `expectedCoxeterMatrixG3`, that its Coxeter graph is the $4$-vertex path graph $\widehat{r}_{\varepsilon_2-\varepsilon_3} - \widehat{r}_{-\varepsilon_2} - \widehat{r}_{\delta-\varepsilon_1} - \widehat{r}_{2\delta}$ with consecutive edge labels $6, 12, 4$ (and commuting non-edges `2`), and that the canonical Coxeter quotient `coxeterQuotientG3` is surjective.
