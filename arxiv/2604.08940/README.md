# Linear Systems as Representations of Time Groups (`arXiv:2604.08940v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Proof of Proposition 6, Equations (19)–(20) (`main.tex:439–445`, `arXiv:2604.08940v1`) — minor repairable proof slip**:
   - **Original claim**: Inside the proof of Proposition 6 (primary decomposition), the text writes that because $p_1(t)^{e_1}, \dots, p_r(t)^{e_r}$ are pairwise coprime, there exist polynomials $q_1(t), \dots, q_r(t)$ such that
     $q_1(t) p_1(t)^{e_1} + \cdots + q_r(t) p_r(t)^{e_r} = 1$,
     and evaluating at $A$ gives
     $q_1(A) p_1(A)^{e_1} + \cdots + q_r(A) p_r(A)^{e_r} = I$,
     claiming this expresses every $v \in V$ as a sum of vectors in the primary subspaces $V_i = \ker\bigl(p_i(A)^{e_i}\bigr)$.
   - **Counterexample**: When $r = 1$ (e.g., $A = I \in \mathrm{GL}_{\mathbb{R}}(\mathbb{R})$, where $m_A(t) = t - 1$ is a single irreducible factor with $e_1 = 1$), no polynomial $q_1 \in k[t]$ satisfies $q_1(t) p_1(t)^{e_1} = 1$ because $p_1$ is irreducible (not a unit) and $e_1 \ge 1$. Moreover, for $r \ge 3$, the terms $q_i(A) p_i(A)^{e_i} v$ need not lie in $V_i = \ker\bigl(p_i(A)^{e_i}\bigr)$. Formalized under standard Lean axioms in `Papers.arxiv_2604_08940.not_exists_bezout_single_irreducible_factor` and `Papers.arxiv_2604_08940.not_exists_bezout_single_factor_id_matrix`.
   - **Formalization**: Replace $p_i(t)^{e_i}$ with the complementary product $M_i(t) = \prod_{j \neq i} p_j(t)^{e_j}$, which yields $\sum_{i=1}^r q_i(t) M_i(t) = 1$ for every $r \ge 1$ and places each summand $q_i(A) M_i(A) v$ in $V_i = \ker\bigl(p_i(A)^{e_i}\bigr)$ since $p_i^{e_i} M_i = m_A$. Proposition 6 itself holds unmodified; see `Papers.arxiv_2604_08940.exists_bezout_sum_aeval_pow_eq_one`, `Papers.arxiv_2604_08940.aeval_complementary_prod_mem_primarySubmodule`, `Papers.arxiv_2604_08940.isInternal_primarySubrepresentation`, and `Papers.arxiv_2604_08940.isInternal_canonicalPrimarySubrepresentation`.

## Source & Attribution

- **Title**: *Linear Systems as Representations of Time Groups*
- **Author(s)**: Subhrajit Sinha
- **Copyright**: Copyright © 2026 Subhrajit Sinha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.08940 (`arXiv:2604.08940v1`); arXiv eess.SY (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory contains a formalization of all definitions, lemmas, propositions, theorems, and
remarks in `arXiv:2604.08940v1`. All results are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2604_08940`. A minor repairable
proof slip in Equations (19)–(20) (`main.tex:439–445`, inside the proof of Proposition 6) is
documented with a counterexample and adjusted formulation in `## Formalization Notes`; Proposition 6 itself holds
unmodified.

## Section-to-Module Mapping

| Paper Section | Content | Lean 4 Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section II | Discrete-time linear systems $x_{t+1} = A x_t$, time action $\rho(t) = A^t$, Lemma 1, converse unit-step determination, Remark 2 on semigroup action $(\mathbb{N}, +) \to \mathrm{End}_k(V)$ | `Papers/arxiv_2604_08940/TimeRepresentation.lean` | `intTrajectory`, `intTimeAction`, `intTimeAction_add`, `intTimeAction_zero`, `eq_zpow_one_of_map_add`, `intTimeHomEquivGL`, `natTimeAction`, `natTimeRepresentation` |
| Section III | Group representations $\rho : G \to \mathrm{Aut}(X)$ (Definition 3), Proposition 4 on equivalence between linear representations $\rho : G \to \mathrm{GL}_k(V)$ and left $k[G]$-modules | `Papers/arxiv_2604_08940/TimeRepresentation.lean` | `GroupRepresentation`, `mulActionEquivGroupRepresentation`, `LinearSystem`, `linearSystemEquivRepresentation`, `linearSystemEquivGroupAlgebraHom`, `representationEquivGroupAlgebraModule`, `linearSystemEquivGroupAlgebraModule`, `asAlgebraHom_sum_single_apply` |
| Section IV | Generalized eigenspace decomposition over algebraically closed fields (Proposition 5), primary decomposition via the minimal polynomial over arbitrary fields (Proposition 6), real primary decomposition into linear and irreducible quadratic factors (Lemma 7), and planar $2 \times 2$ realization of complex conjugate eigenvalue pairs (Lemma 8) | `Papers/arxiv_2604_08940/CharacteristicZero.lean` | `genEigenspaceSubrepresentation`, `isInternal_genEigenspaceSubrepresentation`, `primarySubrepresentation`, `not_exists_bezout_single_irreducible_factor`, `not_exists_bezout_single_factor_id_matrix`, `exists_bezout_sum_aeval_pow_eq_one`, `aeval_complementary_prod_mem_primarySubmodule`, `isInternal_primarySubrepresentation`, `isInternal_canonicalPrimarySubrepresentation`, `real_primary_decomposition_linear_or_quadratic`, `planarRotationMatrix`, `toMatrix_planarBasis_eq_planarRotationMatrix`, `hasEigenvalue_conj_of_real_matrix`, `exists_two_dim_subrepresentation_toMatrix_eq_planarRotationMatrix`, `exists_two_dim_subrepresentation_of_hasEigenvalue`, `rotation90_hasEigenvalue_I` |
| Section V | Root-of-unity and $\mathrm{GL}_2(\mathbb{F}_2)$ observations (Subsection V-A), periodicity $A^T = I$ over finite fields (Lemma 9), factoring $\tilde{\rho} : \mathbb{Z} \to \mathrm{GL}_n(\mathbb{F}_p)$ through $\mathbb{Z}/T\mathbb{Z}$ (Lemma 10), equality of trajectories with $(\mathbb{Z}/T\mathbb{Z})$-orbits and state-space partition (Proposition 11), and Chinese Remainder decomposition of $\mathbb{Z}/T\mathbb{Z}$ (Remark 12) | `Papers/arxiv_2604_08940/FiniteFields.lean` | `exists_pos_period_pow_eq_one`, `matrix_exists_pos_period_pow_eq_one`, `intTrajectory_add_nat_period`, `cyclicTimeAction`, `cyclicTimeAction_intCast`, `cyclicTimeHom`, `cyclicTimeHom_comp_intCast`, `trajectory_eq_cyclicOrbit`, `iUnion_trajectory_eq_univ`, `trajectory_eq_or_disjoint`, `cyclicTimeGroup_chineseRemainder`, `cyclicTimeGroup_primePower_chineseRemainder`, `eigenvalue_pow_eq_one_of_pow_eq_one`, `companionF2_period_three_and_no_eigenvalue` |
| Section VI | Polynomial evaluation algebra homomorphism $\Phi : k[x] \to \mathrm{End}_k(V)$ (Proposition 13), group-algebra isomorphism $k[\mathbb{Z}/T\mathbb{Z}] \simeq_k k[x]/(x^T - 1)$ and equivalence between $T$-periodic linear systems and $k[x]/(x^T - 1)$-modules (Theorem 14), and invariant-factor decomposition $V \simeq_{k[x]} \bigoplus_{i=1}^r k[x]/(f_i(x))$ with $f_1 \mid \cdots \mid f_r \mid x^T - 1$ (Proposition 15) | `Papers/arxiv_2604_08940/FiniteFields.lean` | `polyActionAlgHom`, `cyclicGroupAlgebraEquivQuotient`, `cyclicGroupAlgebraEquivQuotient_of_one`, `quotientPolyActionAlgHom`, `quotientModuleOfPeriodicEnd`, `evolutionOperatorOfQuotientModule`, `periodicEndEquivQuotientModule`, `periodicGLEquivQuotientModule`, `cyclicTimeHom_groupAlgebra_compat`, `invariantSubmoduleOrderIsoPolynomialSubmodule`, `invariantFactors_monic_and_chain`, `stateSpaceEquivDirectSumInvariantFactors`, `invariantFactors_dvd_X_pow_sub_one_of_pow_eq_one` |
| Section VII | Intrinsic coordinate-free definition of a linear dynamical system with time group $G$ (Definition 16), $k[\mathbb{Z}] \simeq_k k[T, T^{-1}]$, and $k[\mathbb{Z}/T\mathbb{Z}] \simeq_k k[x]/(x^T - 1)$ | `Papers/arxiv_2604_08940/TimeRepresentation.lean`, `Papers/arxiv_2604_08940/FiniteFields.lean` | `LinearSystem`, `LinearSystem.evolve`, `LinearSystem.trajectory`, `LinearSystem.trajectory_eq_orbit`, `intGroupAlgebraEquivLaurent`, `intTimeLaurentAlgebraHom`, `intTimeLaurentEquivGL`, `cyclicGroupAlgebraEquivQuotient` |
