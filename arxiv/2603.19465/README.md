# Global Convergence of Multiplicative Updates for the Matrix Mechanism

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Global Convergence of Multiplicative Updates for the Matrix Mechanism: A Collaborative Proof with Gemini 3*
- **Author(s)**: Keith Rush
- **Copyright**: Copyright © 2026 Keith Rush (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.19465 (`arXiv:2603.19465v2`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Scope & Mathematical Summary

This directory formalizes all formal mathematical statements of Keith Rush (*"Global Convergence of Multiplicative Updates for the Matrix Mechanism: A Collaborative Proof with Gemini 3"*, `arXiv:2603.19465v2`) inside `namespace Papers.arxiv_2603_19465` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s or additional axioms.

For a symmetric positive definite matrix $M \in \mathbb{R}^{\iota \times \iota}$ ($M \succ 0$) on a finite index set $\iota$, consider the regularized nuclear-norm potential on the positive orthant $\mathbb{R}_{++}^\iota = \{v \in \mathbb{R}^\iota \mid \forall i,\, v_i > 0\}$:
$$J(v) = 2 \operatorname{Tr}\!\left(\left(D_v^{1/2} M D_v^{1/2}\right)^{1/2}\right) - \sum_{i \in \iota} v_i,$$
where $D_v = \operatorname{diag}(v)$, together with the multiplicative update $\phi : \mathbb{R}_{++}^\iota \to \mathbb{R}_{++}^\iota$ and the surrogate-maximizing Bures–Wasserstein jump update $\psi : \mathbb{R}_{++}^\iota \to \mathbb{R}_{++}^\iota$:
$$\phi(v) = \operatorname{diag}\!\left(\left(D_v^{1/2} M D_v^{1/2}\right)^{1/2}\right), \qquad \psi(v)_i = \frac{\phi(v)_i^2}{v_i}.$$

The formalization establishes:
1. **Variational nuclear-norm duality & invariance (Section 2.1, Definition 1, Lemmas 1 and 4)**: $\|A\|_* = \operatorname{Tr}((A^\top A)^{1/2})$ (`Matrix.nuclearNorm`) satisfies $J(v) = 2 \|M^{1/2} D_v^{1/2}\|_* - \sum_i v_i$ and $\|A\|_* = \sup_{O \in \mathcal{O}(\iota)} \operatorname{Tr}(O^\top A) = \sup_{U \in \mathcal{U}(\iota)} \operatorname{Re}\operatorname{Tr}(U^\top A)$, attained at the orthogonal polar factor of $A$, and both $\phi$ and $\psi$ map $\mathbb{R}_{++}^\iota$ into $\mathbb{R}_{++}^\iota$.
2. **Strict concavity, coercivity & unique maximizer (Section 2.1, Lemmas 2 and 3; Section 1)**: $J$ is strictly concave on $\mathbb{R}_{++}^\iota$ (via canonical `Matrix.strictConcaveOn_re_trace_cfc_sqrt`) and coercive on $\mathbb{R}_+^\iota$ ($J(v) \to -\infty$ as $\|v\|_1 \to \infty$), attaining its global maximum over both $\mathbb{R}_+^\iota$ and $\mathbb{R}_{++}^\iota$ at a unique point $v^* \in \mathbb{R}_{++}^\iota$ characterized by $\nabla J(v^*) = 0$ and $\phi(v^*) = v^*$.
3. **Scalar factorization & Majorization–Minimization monotonic ascent (Sections 2.2, 2.3, and 2.4)**: For $z > 0$, $z^4 - 3z^2 + 2z = z(z-1)^2(z+2) \ge 0$ with equality iff $z = 1$. Freezing the canonical polar factor `Matrix.polarFactor` of $M^{1/2} D_{v^{(k)}}^{1/2}$ yields the separable minorizer $G(v; v^{(k)}) = 2 \operatorname{Tr}(U_k^\top M^{1/2} D_v^{1/2}) - \sum_i v_i \le J(v)$ matching $J$ in value and Fréchet derivative at $v^{(k)}$, giving strict monotonic ascent $J(\phi(v)) > J(v)$ and $J(\psi(v)) > J(v)$ whenever $v \neq v^*$.
4. **Global convergence (Section 2.3 Theorem 1 & Section 2.4 Proposition 1)**: Using Loewner–Heinz operator monotonicity to establish a uniform positive lower bound $\delta > 0$ along trajectories and coercivity for a uniform upper bound $R > 0$, both $\phi^{(k)}(v_0)$ and $\psi^{(k)}(v_0)$ converge to $v^*$ for every $v_0 \in \mathbb{R}_{++}^\iota$.
5. **Bures–Wasserstein geometry, quantum fidelity, Log-Euclidean half-step & Jacobian relation (Section 2.4)**:
   - $d_{\mathrm{BW}}^2(D_v, M) = W_2^2(\mathcal{N}(0, D_v), \mathcal{N}(0, M)) = \operatorname{Tr}(M) - J(v) = \operatorname{Tr}(D_v) + \operatorname{Tr}(M) - 2\,\mathrm{rootFidelity}(M, D_v)$, so maximizing $J$ over $\mathbb{R}_{++}^\iota$ is equivalent to Bures–Wasserstein projection onto diagonal matrices and closest incoherent quantum state approximation.
   - The map $T = D_v^{-1/2}(D_v^{1/2} M D_v^{1/2})^{1/2} D_v^{-1/2}$ coincides with `TauCeti.Probability.affineGeometricMean` and is the Kantorovich optimal transport map pushing $\mathcal{N}(0, D_v)$ forward to $\mathcal{N}(0, M)$; projecting onto the diagonal yields $T_{\mathrm{diag}} = D_v^{-1/2} D_{\phi(v)} D_v^{-1/2}$ and $T_{\mathrm{diag}} D_v T_{\mathrm{diag}} = D_v^{-1/2} D_{\phi(v)}^2 D_v^{-1/2} = D_{\psi(v)}$.
   - $\phi(v)_i = \sqrt{v_i \psi(v)_i}$ is the element-wise geometric mean of $v$ and $\psi(v)$, corresponding in log-coordinates $y = \log v$ to an under-relaxed step of size $1/2$ versus step size $1$ for $\psi$.
   - Fréchet differentiability of $\phi$ and $\psi$ on $\mathbb{R}_{++}^\iota$, the fixed-point Jacobian relation $D\psi(v^*) = 2 D\phi(v^*) - I$, and the eigenvalue contraction correspondence $1 - c \mapsto 1 - 2c$.
6. **Non-commuting `Fin 2` convergence witness and Appendix B counterexample**: Explicit verification of the hypotheses and convergence on a non-commuting $2 \times 2$ positive definite matrix, and formal disproof of operator concavity of $v \mapsto \sqrt{v}\sqrt{v}^\top$ at $v = (1, 4)$, $w = (4, 1)$.

Sections 3, 4 (narrative commentary on AI-assisted mathematical workflows), Appendix A (prompting logs and Python numerical experiments), and Figure 1 (empirical iteration counts) contain narrative and numerical commentary rather than additional formal theorems.

## Module Overview

| Module | Role |
| :--- | :--- |
| `Papers.arxiv_2603_19465` (`Papers/arxiv_2603_19465.lean`) | Umbrella re-export of all formalization modules |
| `Papers.arxiv_2603_19465.Defs` | Definitions (`potentialJ`, `phiMap`, `phiIter`, `psiMap`, `psiIter`, `surrogateCoeff`, `surrogateG`), Definition 1 recall, variational nuclear-norm duality (Lemma 1), and positive invariance (Lemma 4) |
| `Papers.arxiv_2603_19465.ConcavityAndCoercivity` | Continuity, strict concavity on $\mathbb{R}_{++}^\iota$ (Lemma 2), and coercivity on $\mathbb{R}_+^\iota$ (Lemma 3) |
| `Papers.arxiv_2603_19465.MaximizerAndStationarity` | Boundary exclusion, unique global maximizer $v^* \in \mathbb{R}_{++}^\iota$ (Lemma 3), Fréchet gradient $\nabla J(v)$, and fixed-point stationarity |
| `Papers.arxiv_2603_19465.MonotonicAscent` | Scalar polynomial factorization (Section 2.2), MM surrogate minorizer properties, and strict monotonic ascent for $\phi$ and $\psi$ |
| `Papers.arxiv_2603_19465.GlobalConvergence` | Uniform trajectory lower/upper bounds, global convergence of $\phi^{(k)}(v_0)$ (Theorem 1) and $\psi^{(k)}(v_0)$ (Proposition 1), and non-commuting `Fin 2` witness |
| `Papers.arxiv_2603_19465.OptimalTransport` | Bures–Wasserstein / Gaussian $W_2$ / quantum fidelity identities, Kantorovich optimal transport map, WGD congruence step, Log-Euclidean half-step, Jacobian identity $J_\psi = 2 J_\phi - I$, and Appendix B counterexample |

## Source Correspondence

| Source Reference (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_2603_19465` |
| :--- | :--- |
| Section 1, Eqs. (1)–(3) | `potentialJ`, `phiMap`, `phiIter`, `hasFDerivAt_potentialJ`, `phiMap_eq_self_iff_eq_uniqueMaximizer`, `existsUnique_phiMap_fixedPoint` |
| Section 2.1, Definition 1 | `Matrix.nuclearNorm`, `nuclearNorm_eq_trace_sqrt_transpose_mul_self`, `potentialJ_eq_two_mul_nuclearNorm_sub_sum` |
| Section 2.1, Lemma 1 (Variational nuclear norm) | `trace_polarFactor_transpose_mul`, `exists_orthogonal_trace_transpose_mul_eq_nuclearNorm`, `isGreatest_trace_orthogonal_nuclearNorm`, `iSup_trace_orthogonal_eq_nuclearNorm`, `isGreatest_re_trace_unitary_nuclearNorm`, `iSup_re_trace_unitary_eq_nuclearNorm` |
| Section 2.1, Lemma 2 (Strict concavity) | `strictConcaveOn_trace_sqrt_posDef`, `strictConcaveOn_potentialJ`, `concaveOn_potentialJ` |
| Section 2.1, Lemma 3 (Coercivity & unique maximizer) | `potentialJ_le_of_nonneg`, `potentialJ_le_of_nonneg_l1`, `tendsto_potentialJ_atBot`, `tendsto_potentialJ_atBot_l1`, `exists_isMaxOn_potentialJ`, `not_isMaxOn_potentialJ_of_eq_zero`, `uniqueMaximizer`, `uniqueMaximizer_pos`, `uniqueMaximizer_isMaxOn`, `uniqueMaximizer_isMaxOn_posOrthant`, `eq_uniqueMaximizer_of_isMaxOn`, `existsUnique_isMaxOn_posOrthant` |
| Section 2.1, Lemma 4 (Positive invariance) | `phiMap_pos`, `phiIter_pos` |
| Section 2.2, Eqs. (4)–(5) | `scalar_ascent_poly_factor`, `scalar_ascent_poly_nonneg`, `scalar_ascent_poly_pos`, `scalar_potential_ascent_eq`, `scalar_potential_ascent_nonneg`, `scalar_potential_ascent_eq_zero_iff`, `potentialJ_fin_one`, `phiMap_fin_one` |
| Section 2.3, Steps 1–2 (Sections 2.3.1–2.3.2, Eqs. (14) and (16)) | `surrogateCoeff`, `surrogateG`, `surrogateG_le_potentialJ`, `surrogateG_self_eq_potentialJ`, `fderiv_surrogateG_self_eq_fderiv_potentialJ`, `phiMap_eq_surrogateCoeff_mul_sqrt`, `ascent_chain_phiMap`, `potentialJ_le_potentialJ_phiMap`, `potentialJ_lt_potentialJ_phiMap_of_ne`, `monotone_potentialJ_phiIter` |
| Section 2.3, Theorem 1 (Global convergence of $\phi$) | `exists_lower_bound_phiIter`, `exists_upper_bound_of_potentialJ_ge`, `tendsto_phiIter_uniqueMaximizer`, `tendsto_phiIter_of_fixedPoint`, `existsUnique_fixedPoint_and_tendsto_phiIter`, `tendsto_potentialJ_phiIter`, `witness_tendsto_phiIter_and_psiIter` |
| Section 2.4, Proposition 1 (Surrogate maximizer jump) | `psiMap`, `psiIter`, `psiMap_pos`, `psiIter_pos`, `isMaxOn_surrogateG_psiMap`, `existsUnique_isMaxOn_surrogateG`, `ascent_chain_psiMap`, `monotone_potentialJ_psiIter`, `exists_lower_bound_psiIter`, `tendsto_psiIter_uniqueMaximizer`, `tendsto_psiIter_of_fixedPoint`, `existsUnique_fixedPoint_and_tendsto_psiIter`, `tendsto_potentialJ_psiIter` |
| Section 2.4: Bures–Wasserstein, quantum fidelity, transport map, Log-Euclidean step & Jacobians | `gaussianWassersteinSq_diagonal_eq_trace_sub_potentialJ`, `potentialJ_eq_two_mul_rootFidelity_sub_sum`, `wassersteinEDist_two_diagonal_multivariateGaussian_rpow_two`, `wassersteinEDist_two_diagonal_multivariateGaussian`, `isMinOn_gaussianWassersteinSq_iff_isMaxOn_potentialJ`, `isMinOn_gaussianWassersteinSq_uniqueMaximizer`, `isMinOn_posOrthant_gaussianWassersteinSq_uniqueMaximizer`, `buresTransportMap`, `buresTransportMap_toEuclideanLin_eq_affineGeometricMean`, `map_buresTransportMap_multivariateGaussian`, `isKantorovichOptimalTransportMap_buresTransportMap`, `diagBuresTransportMap`, `diagBuresTransportMap_mul_diag_mul_eq_inv_sqrt_mul_phi_sq_mul_inv_sqrt`, `wgd_congruence_step`, `phiMap_eq_sqrt_mul_psiMap`, `log_psiMap_exp_eq`, `log_phiMap_exp_eq`, `exists_hasFDerivAt_phiMap`, `hasFDerivAt_psiMap_of_hasFDerivAt_phiMap`, `fderiv_psiMap_eq_two_mul_fderiv_phiMap_sub_id`, `fderiv_psiMap_apply_of_eigenvec` |
| Section 4 / Appendix B (Operator-concavity counterexample) | `not_concaveOn_outerSqrt_fin_two` |
