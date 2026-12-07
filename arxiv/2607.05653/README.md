# Orthogonal Dendritic Intrinsic Networks (`arXiv:2607.05653v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms of the mathematical theory of **Orthogonal
Dendritic Intrinsic Networks (ODIN)** and significance-ordered Principal Component Analysis (PCA)
from Jeanie Schreiber, Tyrus Berry, and Zeeshan Ahmed, `arXiv:2607.05653v1`.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing
Jeanie Schreiber, Tyrus Berry, and Zeeshan Ahmed, *Orthogonal Dendritic Intrinsic Networks:
An Architecture for Significance-Ordered, Orthogonal Latent Spaces*, `arXiv:2607.05653v1`
(`ODIN_JMLR.tex`). Each item below is accompanied by a compiling
counterexample on concrete real matrices in `Papers/arxiv_2607_05653/ErrataCounterexamples.lean`
and its sharp amended statement in the main formalization modules.

1. **Spectral gap at the truncation boundary `k` (`ODIN_JMLR.tex`, Theorem 1, Theorem 3,
   Theorem 4, Theorem 9, Theorem 12, and Theorem 13)**
   - *Source statements*: Theorem 1 states without a spectral-gap condition that the
     maximizers of $\mathrm{Tr}(W^\top X^\top X W)$ over $W^\top W = I_k$ are $W = V_{[k]} Q$
     ($Q \in O(k)$). Theorems 3, 4, 9, 12, and 13 assume $s_1 > s_2 > \cdots > s_k > 0$ without
     explicitly stating $s_k > s_{k+1}$ when $k < n$ (compare the prose in Section 3.1 assuming
     all nonzero singular values of $X$ are distinct).
   - *Counterexamples*:
     - `counterexample_pca1_degenerate_spectrum`: for $X = I_2$ ($N = n = 2, k = 1$,
       $s_1 = s_2 = 1$), $W = e_2$ satisfies $W^\top W = 1$ and achieves the maximum variance $1$,
       yet $W \neq V_{[1]} Q$ for any $Q \in O(1)$.
     - `counterexample_dendritic_odin_boundary_tie`: for $X = \mathrm{diag}(3, 2, 2)$
       ($N = n = 3, k = 2$, satisfying $s_1 = 3 > s_2 = 2 > 0$ with $s_2 = s_3 = 2$),
       $W = [e_1, e_3]$ globally minimizes $\mathcal{L}_{\mathrm{Dend}}$,
       $\mathcal{L}_{\mathrm{ODIN}}$, and $\mathcal{L}_{\mathrm{MSE}} + \mathcal{L}_{\mathrm{orth}}$,
       yet $W$ does not lie in the column span of $V_{[2]} = [e_1, e_2]$.
   - *Repair*: Every candidate $W = V_{[k]} Q$ (resp. $V_{[k]} P \Sigma$, $V_{[k]} \Sigma$)
     achieves the global optimum unconditionally for $k \le n$. Converse uniqueness of the optimal
     subspace / basis holds under the boundary gap $s_k > s_{k+1}$ when $1 \le k < n$ (proved in
     `pcaVariance_eq_max_iff_exists_orthogonal`, `dendriticLoss_eq_min_iff_exists_signDiagonal`,
     `mseOrthLoss_eq_min_iff_exists_signedPerm`, and `odinLoss_eq_min_iff_exists_signDiagonal`,
     with corollaries under distinctness of all positive singular values).

2. **Data rank condition `k ≤ X.rank` in the orthogonal-projector lemmas and variance–MSE
   equivalence (`ODIN_JMLR.tex`, Proposition 2, Lemma 7, Theorem 8, and Lemma 10)**
   - *Source statements*: Lemma 7 and Lemma 10 state for arbitrary $X \in \mathbb{R}^{N \times n}$
     that every global minimizer $W \in \mathbb{R}^{n \times k}$ of
     $\|X^\top - W W^\top X^\top\|_F^2$ (resp. with $\mathcal{L}_{\mathrm{orth}}$) satisfies that
     $W W^\top$ is the orthogonal projector onto $\mathrm{range}(W)$, and hence has orthonormal
     columns when $\mathrm{rank}(W) = k$ (note the proof of Lemma 7 observes that strictness on
     $\mathrm{range}(W)$ uses positive definiteness of $X^\top X$ on $\mathrm{range}(W)$).
   - *Counterexample*: `counterexample_orth_projector_rank_deficient` exhibits
     $X = \mathrm{diag}(1, 0) \in \mathbb{R}^{2 \times 2}$ ($\mathrm{rank}(X) = 1 < 2 = k$) and
     full-rank $W = \mathrm{diag}(1, 2)$ ($\mathrm{rank}(W) = 2$), which achieves exact zero loss
     $\|X^\top - W W^\top X^\top\|_F^2 = 0$ and $\mathcal{L}_{\mathrm{orth}}(X W) = 0$, while
     $W W^\top = \mathrm{diag}(1, 4)$ is not idempotent and the columns of $W$ are not orthonormal.
   - *Repair*: Under $k \le \mathrm{rank}(X)$ (which holds automatically whenever $s_k > 0$), every
     global minimizer automatically has $\mathrm{rank}(W) = k$, satisfies
     $W W^\top = P_{\mathrm{range}(W)}$, and has orthonormal columns
     (`mseLoss_minimizer_isProjector_and_isOrthonormalCols`,
     `mseOrthLoss_minimizer_isProjector_and_isOrthonormalCols`,
     `mseLoss_minimizer_iff_pcaVariance_maximizer`).

3. **Complementary optimal values for reconstruction vs. projected variance (`ODIN_JMLR.tex`,
   Proposition 2, Theorem 3, Theorem 4, Theorem 8, Theorem 9, Theorem 12, and Theorem 13)**
   - *Source statements*: Proposition 2 and Theorem 8 write `$=$` between
     $\max_{W^\top W = I} \mathrm{Tr}(W^\top X^\top X W)$ and
     $\min_W \|X^\top - W W^\top X^\top\|_F^2$ (clarified as equivalence `$\iff$` of optimization
     problems in the proof of Theorem 8); Theorem 12 equates the minimum MSE + orthogonality loss
     (written without subscript $F$ / exponent $2$ on the norm) to $\sum_{i=1}^k s_i^2$; and
     Theorems 3, 4, 9, and 13 write $k s_1^2 + (k - 1) s_2^2 + \cdots + s_k^2$ (the maximum of the
     dual nested projected variance $\sum_{i=1}^k \|X W_{[i]}\|_F^2$) as the minimum value of
     $\mathcal{L}_{\mathrm{Dend}}$ and $\mathcal{L}_{\mathrm{ODIN}}$.
   - *Counterexample*: `counterexample_optimal_values_discrepancy` evaluates
     $X = \mathrm{diag}(3, 2)$ ($N = n = k = 2$, $s_1 = 3 > s_2 = 2 > 0$):
     $\sum_{i=1}^2 s_i^2 = 13$ whereas the minimum MSE / MSE+Orth value (squared or unsquared) is
     $0 \neq 13$; and $2 s_1^2 + s_2^2 = 22$ whereas the minimum of $\mathcal{L}_{\mathrm{Dend}}$
     and $\mathcal{L}_{\mathrm{ODIN}}$ is $2 \|X\|_F^2 - 22 = 4 \neq 22$.
   - *Repair*: Formalized with exact complementary minimum values
     $\|X\|_F^2 - \sum_{i=1}^k s_i^2$ (`isLeast_mseLoss`, `isLeast_mseOrthLoss`) and
     $k \|X\|_F^2 - \sum_{j=1}^k (k - j + 1) s_j^2 = \sum_{i=1}^k \sum_{j=i+1}^n s_j^2$
     (`isLeast_dendriticLoss`, `isLeast_odinLoss`, alongside
     `isGreatest_nestedPcaVariance_of_isOrthonormalCols` attaining
     $\sum_{j=1}^k (k - j + 1) s_j^2$).

4. **Signed permutation matrices vs. `{0, 1}` permutation matrices (`ODIN_JMLR.tex`, Lemma 11 and
   Theorem 12)**
   - *Source statements*: Lemma 11 and Theorem 12 state that $Q$ (resp. $A$) is a "permutation
     matrix", whereas the proof of Lemma 11 notes the nonzero entries are $\pm 1$, Table 1 writes
     $V_{[k]} P \Sigma$, and the proof of Theorem 13 writes $A = P \Sigma$ for a permutation
     matrix $P$ and sign matrix $\Sigma$.
   - *Counterexamples*: `counterexample_lem_diagonals_signed_not_perm` and
     `counterexample_mseOrth_signed_not_perm` show that $Q = -I_2$ is orthogonal, conjugates
     $\mathrm{diag}(9, 4)$ to itself, and globally minimizes $\mathcal{L}_{\mathrm{MSE}} +
     \mathcal{L}_{\mathrm{orth}}$ for $X = \mathrm{diag}(3, 2)$, while having negative entries so
     it is a signed permutation matrix (`IsSignedPermMatrix`) rather than a $\{0, 1\}$ permutation
     matrix (`Matrix.IsPermutationMatrix`).
   - *Repair*: Stated using `IsSignedPermMatrix` (`isSignedPermMatrix_of_orthogonal_conj_diagonal`,
     `mseOrthLoss_eq_min_iff_exists_signedPerm`), paired with
     `isPermutationMatrix_iff_isSignedPermMatrix_and_nonneg`.

5. **PCA Lagrangian off-feasible transformation and unconstrained supremum (`ODIN_JMLR.tex`,
   Lemma 5 and Theorem 6)**
   - *Source statements*: Lemma 5 states without qualification that $\mathcal{L}(W, \Lambda)$ is
     invariant to right-multiplication of $W$ by $Q \in O(k)$ (its proof assumes $W^\top W = I_k$),
     and Theorem 6 writes an unconstrained
     $\max_{W \in \mathbb{R}^{n \times k}} \mathrm{Tr}(W^\top X^\top X W) +
     \mathrm{Tr}(\Lambda(W^\top W - I)) = \sum_{i=1}^k s_i^2$.
   - *Counterexample*: `counterexample_lagrangian_off_feasible_and_unbounded` shows off-feasible
     non-invariance $\mathcal{L}(W_0 Q_0, \Lambda_0) \neq \mathcal{L}(W_0, \Lambda_0)$ when
     $W_0^\top W_0 \neq I_2$, and proves that for $X = \mathrm{diag}(3, 2)$ and stationary
     multiplier $\Lambda = \mathrm{diag}(9, 4)$, $W \mapsto \mathcal{L}(W, \Lambda)$ (under both
     `-` and `+` sign conventions) takes arbitrarily large real values on $\mathbb{R}^{2 \times 2}$.
   - *Repair*: Off-feasible equivariance $\mathcal{L}(W Q, \Lambda) = \mathcal{L}(W, Q \Lambda Q^\top)$
     and feasible-set invariance (`pcaLagrangian_mul_orthogonal`,
     `pcaLagrangian_mul_orthogonal_of_isOrthonormalCols`), constrained variance maximization
     (`isGreatest_pcaVariance_of_isOrthonormalCols`), and Lagrangian stationarity
     $X^\top X W = W \Lambda$ (`pcaLagrangian_stationarity_eigenproblem`,
     `pcaLagrangian_stationarity_prefixCols_mul_orthogonal`).

## Source & Attribution

- **Title**: *Orthogonal Dendritic Intrinsic Networks: An Architecture for Significance-Ordered, Orthogonal Latent Spaces*
- **Author(s)**: Jeanie Schreiber, Tyrus Berry, Zeeshan Ahmed
- **Copyright**: Copyright © 2026 Jeanie Schreiber, Tyrus Berry, Zeeshan Ahmed (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.05653 (`arXiv:2607.05653v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, lemmas, propositions, theorems, and counterexamples are proved under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms,
megatheorems, or conditional conjecture hypotheses:

- **Section 3 & Section 4.1 algebraic framework (`Defs.lean`, `OrderedPCA.lean`,
  `OdinCombined.lean`)**: linear encoder/decoder maps, mean-centered affine bias elimination,
  zero-padded vs. prefix-sliced dendritic reconstructions, latent-mode extraction $R = Z^\top X$,
  principal-axis cross-correlation alignment (Equation (10)), and Frobenius off-diagonal
  reformulation of $\mathcal{L}_{\mathrm{orth}}$.
- **Section 3.1 & Appendix A.1 standard PCA (`StandardPCA.lean`)**: symmetric-part and
  right-orthogonal transformation properties of the PCA Lagrangian (Lemma 5), SVD diagonalization
  of $X^\top X$, Ky Fan trace maximization, Lagrangian eigenproblem reduction (Theorem 6), and
  characterization of standard PCA maximizers $W = V_{[k]} Q$ (Theorem 1).
- **Section 3.1 & Appendix A.2 projector lemma & variance–MSE equivalence
  (`ProjectorEquivalence.lean`)**: positive-semidefinite trace splitting of the reconstruction
  objective, global minimum value $\|X\|_F^2 - \sum_{i=1}^k s_i^2$, repaired orthogonal-projector
  and column-orthonormality lemma (Lemma 7), and solution-set equivalence between maximum-variance
  PCA and minimum-MSE reconstruction (Proposition 2 and Theorem 8).
- **Section 3.1, Appendix A.2 & Appendix B.2 ordered PCA (`OrderedPCA.lean`)**: equivalence with
  weighted nested variance maximization, global minimum and sign-diagonal uniqueness $W = V_{[k]}
  \Sigma$ for the dendritic loss (Theorem 3 and Theorem 9), and Appendix B.2.1 Eckart–Young /
  covariance eigenvalue residual lower bounds.
- **Appendix B.1 plain MSE with orthogonality (`MseOrthogonality.lean`)**: orthogonal-rotation
  decorrelation lemma (Lemma 10), diagonal-conjugation characterization of signed permutation
  matrices (Lemma 11), and signed-permutation minimizer characterization $W = V_{[k]} P \Sigma$
  (Theorem 12).
- **Section 3.2, Appendix B.3 & Table 1 combined ODIN objective (`OdinCombined.lean`)**: explicit
  signed-permutation rearrangement identity and strict optimality at the identity permutation,
  sign-diagonal minimizer characterization for $\mathcal{L}_{\mathrm{Dend}} + \lambda_{\mathrm{orth}}
  \mathcal{L}_{\mathrm{orth}}$ ($\lambda_{\mathrm{orth}} \ge 0$, including $\lambda_{\mathrm{orth}}
  = 1$ in Theorem 4 and Theorem 13), and the strict solution-set hierarchy of Table 1 for $k \ge 2$.
- **Empirical experiments in Section 4**: numerical neural-network training runs, AUC-ROC scores,
  and spectroscopy regression plots in Sections 4.1–4.3 are empirical evaluations rather than
  mathematical theorems; the algebraic latent-mode and cross-correlation formulas from Section 4.1
  are formalized in `Defs.lean` and `OdinCombined.lean`.

Statement discrepancies in the preprint (missing boundary singular-value gap $s_k > s_{k+1}$,
rank condition $k \le \mathrm{rank}(X)$, complementary optimal-value formulas, signed vs.
nonnegative permutation matrices, and off-feasible Lagrangian behavior) are documented in
`## Formalization Notes` and verified by compiling counterexamples in
[`ErrataCounterexamples.lean`](Papers/arxiv_2607_05653/ErrataCounterexamples.lean).
