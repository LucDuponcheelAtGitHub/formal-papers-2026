# Bernoulli cylinder frame operators: filtration, Haar structure, and self-similarity

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of James Tian's preprint *"Bernoulli cylinder frame operators: filtration, Haar structure, and self-similarity"* (`arXiv:2604.04257`, `math.FA`, submitted `2026-04-05`), verified end-to-end under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external axioms or `sorry`s.

All declarations live in `namespace Papers.arxiv_2604_04257` and are built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers. Every formalizable definition, lemma, proposition, theorem, and corollary in Sections 2–7 of `cantor.tex` is proved completely, with zero statement discrepancies recorded in `## Formalization Notes`.

## Formalization Notes

Verification of every formalizable definition, lemma, proposition, theorem, and corollary in James Tian's *"Bernoulli cylinder frame operators: filtration, Haar structure, and self-similarity"* (`arXiv:2604.04257`, `math.FA`, submitted `2026-04-05`, `cantor.tex`) under standard Lean axioms found **no mathematical statement discrepancies**.

### Minor Lean Formalization Conventions

- **Binary words**: Words in $\{0, 2\}^m$ and $\{0, 2\}^{<\infty}$ are indexed over `Bool` (`false` corresponding to letter $0$ and branch contraction $S_0(x) = x/3$, `true` corresponding to letter $2$ and branch contraction $S_2(x) = (x+2)/3$) as `List Bool`.
- **Complex $L^2$ carrier**: The ambient Hilbert space `CantorL2 p := MeasureTheory.Lp ℂ 2 (bernoulliCantorMeasure p)` is formalized over `ℂ` so spectral theory, C*-algebra functional calculus, Schatten ideals, and complex resolvents apply directly; all real-valued inner products, matrix entries, eigenvalues, moments, and compression matrices are proved real-valued via explicit real-cast equalities (`(_ : ℝ) : ℂ`).
- **Standing parameter assumptions**: Ambient section assumptions $0 < p < 1$ (and $m \ge 1$ where non-triviality of level-$m$ Haar differences is used, such as the uniqueness of $p = 1/2$ for matrix diagonality in Section 4) are carried explicitly in theorem binders; base cases valid on the closed range $0 \le p \le 1$ or for all $m \ge 0$ are stated at that fuller generality.

## Source & Attribution

- **Title**: *Bernoulli cylinder frame operators: filtration, Haar structure, and self-similarity*
- **Author(s)**: James Tian
- **Copyright**: Copyright © 2026 James Tian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.04257 (`arXiv:2604.04257v1`, submitted `2026-04-05`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

The root umbrella [`Papers/arxiv_2604_04257.lean`](Papers/arxiv_2604_04257/) re-exports nine modules under `Papers.arxiv_2604_04257`:

| Module | Source Section(s) | Key Contents |
|:--- |:--- |:--- |
| [`CantorCylinders.lean`](Papers/arxiv_2604_04257/CantorCylinders.lean) | Sec 2.1 | Triadic contractions $S_0, S_2$, binary word sets, cylinder intervals $I_w$, Cantor cylinders $C_w$, disjointness and nesting |
| [`CantorMeasure.lean`](Papers/arxiv_2604_04257/CantorMeasure.lean) | Sec 2.1, Sec 4 | Bernoulli Cantor measure $\mu_p$, self-similarity `\eqref{eq:2-1a}`, uniqueness, support $C$, branch change-of-variables, descendant sum lemma |
| [`CylinderFrame.lean`](Papers/arxiv_2604_04257/CylinderFrame.lean) | Sec 2.2 | `CantorL2 p`, cylinder filtration $\mathcal{G}_n$, conditional expectations $E_n$, mass operators $D_n$, finite frame operators $K_m$, density of indicators |
| [`SymmetricHaar.lean`](Papers/arxiv_2604_04257/SymmetricHaar.lean) | Sec 3 | Symmetric Haar basis ($p = 1/2$), martingale difference projections $d_n$ and subspaces $\mathcal{D}_n$, spectrum of $K_m$ and $K_\infty$, Schatten threshold $r > 1$ |
| [`WeightedHaar.lean`](Papers/arxiv_2604_04257/WeightedHaar.lean) | Sec 4 | Weighted Haar basis ($0 < p < 1$), finite matrix entries, uniqueness of $p = 1/2$ for diagonality, filtration $K_m = \sum_{n=0}^m D_n E_n$, incomparable vanishing, normalized entries |
| [`LimitOperator.lean`](Papers/arxiv_2604_04257/LimitOperator.lean) | Sec 5 | Norm-convergent limit $K_\infty = \sum_{n=0}^\infty D_n E_n$, error bounds, compactness/positivity/self-adjointness, full weighted Haar `HilbertBasis`, infinite matrix of $K_\infty$, $2 \times 2$ compression bound |
| [`SelfSimilar.lean`](Papers/arxiv_2604_04257/SelfSimilar.lean) | Sec 6 | Branch isometries $U_0, U_2$, Cuntz relations, affine contraction $\Psi$ and fixed-point uniqueness, unitary block decomposition $W^* K_\infty W$, normal CP map $\Phi$ and potential series |
| [`Resolvent.lean`](Papers/arxiv_2604_04257/Resolvent.lean) | Sec 7 (`thm:7-1`, `prop:7-2`, `cor:7-3`) | Scalar rooted resolvent $m(z)$, nonlinear renormalization formula, Neumann series, universal polynomial recursion in $\mathbb{Q}[p][X_0,\dots,X_{n-1}]$, closed forms $\mu_0, \dots, \mu_3$ |
| [`SpectralMeasure.lean`](Papers/arxiv_2604_04257/SpectralMeasure.lean) | Sec 7 (`cor:7-4`, `cor:7-5`, `thm:7-6`) | Rooted spectral measure $\nu_\phi$ on $[0, \|K_\infty\|]$ and Hausdorff moment uniqueness, symmetric collapse $\nu_\phi = \delta_2$, Birman–Schwinger equation and simplicity of $\lambda_{\max}(K_\infty)$ |

## Section-by-Section Correspondence

### Section 2: Cantor Cylinders, Bernoulli Measure, and Frame Operators

- **Bernoulli Cantor measure (`CantorCylinders.lean`, `CantorMeasure.lean`)**: Triadic contractions `cantorContraction` ($S_0(x) = x/3$, $S_2(x) = (x+2)/3$), word maps `cantorWordMap`, triadic intervals `cantorInterval`, Cantor cylinders `cantorCylinder`, and `bernoulliCantorMeasure p` (constructed via `MeasureTheory.cantorBernoulliMeasure` and `cantorSetHomeomorphNatToBool`), satisfying `bernoulliCantorMeasure_selfSimilar`, uniqueness among self-similar Borel probability measures on $[0, 1]$ (`bernoulliCantorMeasure_unique`), topological support `cantorSet` (`support_bernoulliCantorMeasure`), identification with `TauCeti.cantorStieltjesFunction.measure` at $p = 1/2$ (`bernoulliCantorMeasure_half_eq_cantorMeasure`), and branch change-of-variables formulas (`bernoulliCantorMeasure_restrict_false`, `bernoulliCantorMeasure_restrict_true`).
- **Filtration and finite frame operators (`CylinderFrame.lean`)**: `CantorL2 p := MeasureTheory.Lp ℂ 2 (bernoulliCantorMeasure p)`, cylinder indicators `cantorIndicator p w`, root vector `rootVector p` ($\phi = 1_C$) and rank-one projection `rootProj p`, cylinder $\sigma$-algebra filtration `cantorSigmaAlg n` ($\mathcal{G}_n$), conditional expectations `cantorCondExp p n` ($E_n = \mathrm{starProjection}$ onto $\mathcal{F}_n$), mass operators `cantorMassOp p n` ($D_n$), finite cylinder subspace `cantorFrameSubspace p m` ($\mathcal{F}_m$, $\dim \mathcal{F}_m = 2^m$), synthesis/analysis operators `cantorSynthesisOp` ($\Phi_m$) and `cantorAnalysisOp` ($\Phi_m^*$), compact positive self-adjoint finite frame operators `cantorFrameOp p m` ($K_m = \Phi_m \Phi_m^*$), and density `dense_span_cantorIndicators`.

### Section 3: Symmetric Case ($p = 1/2$) and Schatten Class Threshold (`SymmetricHaar.lean`)

- **Proposition 3.1 (`prop:3-1`)**: Symmetric Haar differences `symmHaarVec`, orthonormal family `symmHaarUnit` and `symmHaarOrthonormalBasis` / `symmHaarHilbertBasis`, eigenvector equations `cantorFrameOp_half_rootVector` and `cantorFrameOp_half_symmHaarVec`, and filtration decomposition `cantorFrameOp_half_eq_sum_condExp`.
- **Proposition 3.4 & Corollary 3.5 (`prop:3-4`, `cor:3-5`)**: Martingale difference projections `symmMartingaleDiffProj` ($d_n$), subspaces `symmMartingaleSubspace` ($\mathcal{D}_n$), finite-level spectral decomposition `cantorFrameOp_half_eq_martingaleDiff`, Hilbert direct sum $L^2(\mu) = \bigoplus_{n=0}^\infty \mathcal{D}_n$ (`isHilbertSum_symmMartingaleSubspace`), subspace dimensions `finrank_symmMartingaleSubspace_of_pos`, and exact eigenspaces and nonzero spectrum of $K_m$ (`spectrum_cantorFrameOp_half_diff_zero`).
- **Corollary 3.6 & Corollary 3.7 (`cor:3-6`, `cor:3-7`)**: Operator-norm convergence of $K_m$ to `symmLimitOp` ($K_\infty$), martingale difference series `symmLimitOp_eq_martingaleDiff`, exact spectrum and norm `norm_symmLimitOp` ($\|K_\infty\| = 2$), and the Schatten class threshold `symmLimitOp_mem_schatten_iff` ($K_\infty \in S_r \iff r > 1$, so `symmLimitOp_mem_hilbertSchmidt` and `symmLimitOp_notMem_traceClass`).

### Section 4: Weighted Haar Basis and Filtration Representation (`WeightedHaar.lean`)

- **Theorem 4.1 (`thm:4-1`)**: Weighted sibling differences `weightedHaarVec p w` ($h_w^{(p)}$) and unit vectors `weightedHaarUnit p w` ($e_w$), finite-level orthonormal basis `weightedHaarOrthonormalBasis`, invariance and $\mathcal{F}_m^\perp$ vanishing of $K_m$, exact matrix entry formulas (`inner_weightedHaarVec_cantorFrameOp_rootVector`, `inner_weightedHaarVec_cantorFrameOp_self`, `inner_weightedHaarVec_cantorFrameOp_of_incomparable`, `inner_weightedHaarVec_cantorFrameOp_of_append_false_prefix`, `inner_weightedHaarVec_cantorFrameOp_of_append_true_prefix`), tree-bandedness, and uniqueness of $p = 1/2$ for diagonality when $m \ge 1$ (`weightedHaarFiniteUnit_cantorFrameOp_diag_iff`).
- **Proposition 4.3, Corollary 4.4 & Corollary 4.5 (`prop:4-3`, `cor:4-4`, `cor:4-5`)**: Filtration identity `cantorFrameOp_eq_sum_massOp_comp_condExp` ($K_m = \sum_{n=0}^m D_n E_n$), structural support proof of incomparable vanishing `inner_weightedHaarUnit_cantorFrameOp_of_incomparable`, and all normalized orthonormal matrix entries in terms of `cantorSqWeightParam p` ($q = p^2 + (1-p)^2$) and `weightedHaarBranchSign`.

### Section 5: Limit Operator $K_\infty$ for $0 < p < 1$ (`LimitOperator.lean`)

- **Proposition 5.1 (`prop:5-1`)**: Exact mass operator norm `norm_cantorMassOp` ($\|D_n\| = \alpha^n$ where $\alpha = \max(p, 1-p)$), norm-convergent limit `cantorLimitOp p` ($K_\infty = \sum_{n=0}^\infty D_n E_n$), approximation bound `norm_cantorLimitOp_sub_cantorFrameOp_le` ($\|K_\infty - K_m\| \le \alpha^{m+1}/(1 - \alpha)$), compactness/positivity/self-adjointness of $K_\infty$, and quantitative top-eigenvalue convergence `abs_topEigenvalue_cantorLimitOp_sub_cantorFrameOp_le` and `tendsto_topEigenvalue_cantorFrameOp` (built via a general `topEigenvalue_eq_norm` API for compact positive operators).
- **Proposition 5.2 & Corollary 5.3 (`prop:5-2`, `cor:5-3`)**: Full weighted Haar Hilbert basis `weightedHaarHilbertBasis`, complete real symmetric tree-banded infinite matrix of $K_\infty$ (`weightedHaarLimitMatrix` and normalized entry lemmas), two-dimensional root compression `rootCompressionMatrix p` ($M(p)$) with closed-form top eigenvalue `rootCompressionTopEigenvalue p`, and variational bound `rootCompressionTopEigenvalue_le_topEigenvalue_cantorLimitOp`.

### Section 6: Self-Similar Fixed-Point Identity (`SelfSimilar.lean`)

- **Lemma 6.1 & Remark 6.2 (`lem:6-1`, `rem:6-2`)**: Branch isometries `cantorBranchOpLeft` ($U_0$) and `cantorBranchOpRight` ($U_2$), explicit a.e. adjoint formulas, orthogonal ranges, projection identities $U_0 U_0^* = M_{1_{C_0}}$, $U_2 U_2^* = M_{1_{C_2}}$, $U_0 U_0^* + U_2 U_2^* = I$, cylinder indicator transport, and Cuntz relations (`cantorBranchOp_adjoint_comp_cantorBranchOp`, `sum_cantorBranchOp_comp_adjoint`).
- **Theorem 6.3 (`thm:6-3`)**: Affine map `cantorSelfSimilarMap p` ($\Psi(T) = P_\phi + p U_0 T U_0^* + (1 - p) U_2 T U_2^*$), finite iteration `cantorFrameOp_eq_iterate_cantorSelfSimilarMap`, fixed-point equation `cantorLimitOp_eq_cantorSelfSimilarMap`, exact contraction rate `norm_cantorSelfSimilarMap_sub` ($\alpha = \max(p, 1-p)$), and fixed-point uniqueness `cantorSelfSimilarMap_fixedPoint_iff`.
- **Corollary 6.4 & Corollary 6.6 (`cor:6-4`, `cor:6-6`)**: Unitary `cantorBranchUnitary` ($W : L^2(\mu_p) \oplus L^2(\mu_p) \simeq_{\ell^2} L^2(\mu_p)$) and block form `cantorBranchUnitary_conj_cantorLimitOp`, normal completely positive map `cantorLinearSelfSimilarCP` ($\Phi$, ultraweak continuity `continuous_ultraweak_cantorLinearSelfSimilarCLM`), exact operator norm `norm_cantorLinearSelfSimilarCLM` ($\|\Phi\| = \alpha < 1$), potential series `hasSum_pow_cantorLinearSelfSimilarCLM_rootProj`, and Neumann inverse `inverse_one_sub_cantorLinearSelfSimilarCLM_rootProj`.

### Section 7: Resolvent Renormalization, Rooted Spectral Measure, and Top Eigenvalue (`Resolvent.lean`, `SpectralMeasure.lean`)

- **Theorem 7.1, Proposition 7.2 & Corollary 7.3 (`thm:7-1`, `prop:7-2`, `cor:7-3`)**: Scalar rooted resolvent `cantorRootResolvent p z` ($m(z) = \langle \phi, (z I - K_\infty)^{-1} \phi \rangle$), nonlinear renormalization `cantorRootResolvent_renorm` for $|z| > \|K_\infty\| + 1$, Neumann series `hasSum_cantorRootResolvent`, explicit universal recursion polynomial `cantorMomentRecurrencePoly n : MvPolynomial (Fin n) (Polynomial ℚ)` and recurrence `cantorRootMoment_recurrence`, positivity `one_sub_pow_sub_one_sub_pow_pos`, recursive uniqueness, closed forms for $\mu_0, \mu_1, \mu_2, \mu_3$, agreement with $\langle \phi, K_\infty \phi \rangle = 1/(1-q)$, and symmetric values $\mu_1 = 2, \mu_2 = 4, \mu_3 = 8$.
- **Corollary 7.4, Corollary 7.5 & Theorem 7.6 (`cor:7-4`, `cor:7-5`, `thm:7-6`)**: Rooted spectral probability measure `cantorRootSpectralMeasure` ($\nu_\phi$ on $[0, \|K_\infty\|]$), Cauchy–Stieltjes and moment integral representations, Hausdorff moment and resolvent uniqueness (`eq_cantorRootSpectralMeasure_of_moments`, `existsUnique_cantorRootSpectralMeasure`), symmetric collapse `cantorRootSpectralMeasure_half` ($\nu_\phi = \delta_2$, $K_\infty \phi = 2\phi$, $\mu_n = 2^n$), and Birman–Schwinger characterization `hasEigenvalue_cantorLimitOp_iff_resolvent_sum_eq_one` and geometric simplicity `finrank_eigenspace_topEigenvalue_cantorLimitOp` of $L = \lambda_{\max}(K_\infty)$ as the largest real solution $> \alpha L$ to $m(\lambda/p) + m(\lambda/(1-p)) = 1$.

## Building and Checking

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2604_04257'
```
