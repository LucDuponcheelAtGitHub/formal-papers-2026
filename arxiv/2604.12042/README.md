# Karhunen–Loève Expansions of Hilbert Space-Valued Random Elements (`arXiv:2604.12042`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Trajan Murphy**, *Karhunen Loève Expansions of Hilbert Space-Valued Random Elements* (`arXiv:2604.12042v1`, `math.FA`, 2026-04-13).

## Formalization Notes

**Paper**: Trajan Murphy, *Karhunen Loève Expansions of Hilbert Space-Valued Random Elements*, `arXiv:2604.12042v1` (`math.FA`, 2026-04-13).

The notes below record three mathematical statement and proof discrepancies encountered in the compiled LaTeX source of `arXiv:2604.12042v1`, together with their Lean 4 counterexamples on canonical carriers and their amended statements.

---

### 1. Uniqueness of the Optimal $M$-Term Truncation Subspace When $\lambda_M = \lambda_{M+1}$

- **Source location**: `H-valued_functions/Properties_of_the_KL-Expansion.tex`, lines 151–153 (Theorem 2.6) and proof in `H-valued_functions/Naturality_and_Finite_Dimensional_Computation.tex`, lines 61–90.
- **Source statement**: For $v \in L^2(\Omega, \mathcal{H})$ with Karhunen–Loève expansion $v = \mathbb{E}(v) + \sum_{r=1}^R \lambda_r^{1/2} Y_r \phi_r$, $v_0 := v - \mathbb{E}(v)$, and any $M$-dimensional subspace $\mathcal{S} \subseteq \mathcal{H}$ with $M \le R$,
  $$\|(\mathrm{id}_{\mathcal{H}} - \mathbf{P}_{\mathcal{S}}) v_0\|_{L^2(\Omega, \mathcal{H})}^2 \ge \sum_{r > M} \lambda_r$$
  "with equality iff $\mathcal{S} = \mathrm{Span}\{\phi_r\}_{r=1}^M$."
- **Note**: The lower bound holds unconditionally for every $M$-dimensional subspace $\mathcal{S} \subseteq \mathcal{H}$ and is attained at $\Phi_M = \mathrm{Span}\{\phi_r\}_{r=1}^M$, as does the "if" direction of equality. However, the "only if" uniqueness claim fails whenever $1 \le M < R$ and $\lambda_M = \lambda_{M+1}$ (repeated eigenvalues at the truncation cutoff; cf. Schwab & Todor, *J. Comput. Phys.* 217 (2006), Theorem 2.7, cited at `Naturality_and_Finite_Dimensional_Computation.tex` line 83): any $M$-dimensional subspace $\mathcal{S}$ containing the modes strictly above $\lambda_M$ and spanned in the remaining coordinates by orthonormal vectors inside the $\lambda_M$-eigenspace achieves the same minimum residual $\sum_{r > M} \lambda_r$.
- **Lean counterexample & amended statements** (`Papers/arxiv_2604_12042/OptimalTruncation.lean`):
  - Counterexample under all standing and local assumptions (complete probability space $\Omega = \mathrm{Fin}\, 2 \times \mathrm{Fin}\, 2$ with uniform probability measure, $\mathcal{H} = \mathbb{R}^2$, $R = 2$, $\lambda_0 = \lambda_1 = 1$, $M = 1$, $\mathcal{S} = \mathbb{R} e_1 \ne \mathbb{R} \phi_0$): `Papers.arxiv_2604_12042.optimal_truncation_nonunique_counterexample`.
  - Unconditional lower bound and attainment at $\Phi_M$: `Papers.arxiv_2604_12042.optimal_truncation_ineq`, `Papers.arxiv_2604_12042.optimal_truncation_attained`.
  - Repaired uniqueness biconditional under the spectral-gap condition ($\lambda_s < \lambda_r$ for all $r < M \le s$, which also covers the boundary cases $M = 0$ and $M = R < \infty$): `Papers.arxiv_2604_12042.optimal_truncation_eq_iff_of_spectralGap`.

---

### 2. Continuity of the Bilinear Tensor Map $\otimes$ in Appendix A

- **Source location**: `Appendix.tex`, lines 19–22 (Section A, *The Failure of the Categorical Tensor Product*).
- **Source statement**: Discussing Diagram (5) ($\mathcal{H} \times \mathcal{H} \xrightarrow{\otimes} \mathcal{H} \otimes \mathcal{H} \xrightarrow{\varphi} \mathbb{R}$ factoring $(u, v) \mapsto \langle u, v \rangle_{\mathcal{H}}$), lines 19–22 state that when each object is endowed with its inner product structure, "the maps $\otimes$ and $\varphi$ fail to be continuous," and attempt to witness discontinuity of $\otimes$ via $T_N = \sum_{n=1}^N \frac{1}{n}(e_n, e_n) \in \mathcal{H} \times \mathcal{H}$ by claiming $\lim_{N \to \infty} \|\varphi(T_N)\|_{\mathcal{H} \otimes \mathcal{H}} = \sum_{n=1}^\infty \frac{1}{n} = \infty$.
- **Note**: Because $\|u \otimes v\|_{\mathcal{H} \otimes \mathcal{H}} = \|u\|_{\mathcal{H}} \|v\|_{\mathcal{H}}$, the bilinear tensor map $(u, v) \mapsto u \otimes v$ is jointly continuous both into the pre-Hilbert algebraic tensor product $\mathcal{H} \otimes_{\mathbb{R}} \mathcal{H}$ and into its Hilbert completion $\mathcal{H} \widehat{\otimes} \mathcal{H}$ (whereas $\otimes$ is bilinear rather than additive on $\mathcal{H} \times \mathcal{H}$, so $\otimes(T_N) = t_N \otimes t_N$ with $t_N = \sum_{n=1}^N \frac{1}{n} e_n$ converges in $\mathcal{H} \widehat{\otimes} \mathcal{H}$ with bounded norm $\|t_N\|_{\mathcal{H}}^2 = \sum_{n=1}^N \frac{1}{n^2} \le \sum_{k=0}^\infty \frac{1}{(k+1)^2} < \infty$). By contrast, Garrett's diagonal tensor series $S_N = \sum_{n=1}^N \frac{1}{n} e_n \otimes e_n$ in `Appendix.tex` line 24 does converge in $\mathcal{H} \widehat{\otimes} \mathcal{H}$ while $\varphi(S_N) = \sum_{n=1}^N \frac{1}{n} \to \infty$, establishing both discontinuity of $\varphi$ and the main conclusion of Appendix A that the completed Hilbert tensor product fails the categorical tensor-product universal property in the category of Hilbert spaces.
- **Lean disproof & amended statements** (`Papers/arxiv_2604_12042/CategoricalTensor.lean`):
  - Joint continuity of $\otimes$ and convergence of $T_N$ and $\otimes(T_N)$ (including explicit instantiation on $\ell^2(\mathbb{N})$): `Papers.arxiv_2604_12042.continuous_tmul_alg`, `Papers.arxiv_2604_12042.continuous_tmul_hilbertTensor`, `Papers.arxiv_2604_12042.tendsto_T_partial`, `Papers.arxiv_2604_12042.T_partial_l2_converges`.
  - Discontinuity of $\varphi$ and nonexistence of a continuous linear factorization of the inner product through $\mathcal{H} \widehat{\otimes} \mathcal{H}$ on every infinite-dimensional real inner product space: `Papers.arxiv_2604_12042.not_continuous_innerTensorLift`, `Papers.arxiv_2604_12042.no_continuousLinearMap_factoring_inner`.

---

### 3. Continuum Hypothesis and Measure Hypotheses in Lemma 2.2

- **Source location**: `H-valued_functions/Borel-measurable_functions.tex`, lines 71–77 (Lemma 2.2) and lines 90–99 (Definition 2.6 and Proposition 2.2).
- **Note**: The source proof of Lemma 2.2 deduces $\# I \le \aleph_0$ from $2^{\# I} \le 2^{\aleph_0}$, which requires the Continuum Hypothesis (`Cardinal.ContinuumHypothesis`), and treats $v^{-1}(O_J)$ as Borel under the hypothesis $\mathcal{B}(\Omega) \subseteq \mathcal{F}$. Accordingly, `Papers.arxiv_2604_12042.isAESeparablyValued_of_separable_borel_of_ch` (`Papers/arxiv_2604_12042/BorelMeasurability.lean`) assumes `[BorelSpace Ω]` and `hCH : Cardinal.ContinuumHypothesis`, while Ulam's $\omega_1$-matrix theorem `Papers.arxiv_2604_12042.isAESeparablyValued_of_separable_of_ch` (`Papers/arxiv_2604_12042/TightMeasures.lean`) covers arbitrary $\sigma$-algebras under `[IsFiniteMeasure P]` and `hCH`; when both `[BorelSpace Ω]` and `[IsFiniteMeasure P]` are dropped, `Papers.arxiv_2604_12042.not_isAESeparablyValued_of_top_sigmaAlgebra` provides a counterexample on $(\mathbb{R}, \top, \mathrm{count})$. Proposition 2.2 (`Papers.arxiv_2604_12042.isAESeparablyValued_of_isTightMeasure`) is proved unconditionally under standard Lean axioms without assuming the Continuum Hypothesis; see `## Verification Scope & Assumptions`.

## Source & Attribution

- **Title**: *Karhunen Loève Expansions of Hilbert Space-Valued Random Elements*
- **Author(s)**: Trajan Murphy
- **Copyright**: Copyright © 2026 Trajan Murphy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.12042 (`arXiv:2604.12042v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Verification Scope & Assumptions

All Lean modules in `Papers/arxiv_2604_12042/` compile with zero `sorry`s inside `namespace Papers.arxiv_2604_12042` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom or literature axioms:

- **Unconditional core theory (Sections 2.1–2.4, 2.6, 3, and Appendix A)**: Pettis' measurability theorem, Bochner integrability and expectation, compactness and basis-independent inner-product structure of Hilbert–Schmidt operators, Hille's theorem for closed partial linear operators, existence and necessity of the Karhunen–Loève expansion in arbitrary (possibly non-separable) real Hilbert spaces, the natural isometric isomorphisms $L^2(\Omega, \mathcal{H}) \simeq_{\ell i} \mathrm{HS}(\mathcal{H}, L^2(\Omega)) \simeq_{\ell i} L^2(\Omega) \widehat{\otimes} \mathcal{H}$, optimal $M$-term truncation, Nedoma's pathology, essential separability under tight finite Borel measures, vector-field vs component-wise KL truncation dominance, and failure of the categorical tensor-product universal property in the category of Hilbert spaces are all proved unconditionally under standard Lean axioms.
- **Explicit set-theoretic hypothesis on Lemma 2.2 (Section 2.5)**: In Lemma 2.2 (`Borel-measurable_functions.tex`, lines 71–77), the source proof deduces $\# I \le \aleph_0$ from $2^{\# I} \le 2^{\aleph_0}$. Accordingly, `isAESeparablyValued_of_separable_borel_of_ch` and Ulam's $\omega_1$-matrix theorem `isAESeparablyValued_of_separable_of_ch` take `Cardinal.ContinuumHypothesis : Prop` as an explicit hypothesis, while the tight-measure Proposition in Section 2.5 (`isAESeparablyValued_of_isTightMeasure`) is proved unconditionally under standard Lean axioms without assuming the Continuum Hypothesis.
- **Numerical illustration (Section 3, Figure 1)**: Section 3's mathematical truncation operators, subspace projections, mean-squared/relative-error optimality inequalities, and an explicit correlated witness on the Japanese mortality dimensions ($\mathcal{I} = \mathrm{Fin}\, 111$, $Q = 5$) are formalized in `VectorFieldKLE.lean`; the empirical error curve plotted on external Japanese mortality data (`Japanese_Mortality_Data.pdf`, `Example.tex` lines 40–45) is a numerical experiment outside theorem scope.
- **Statement discrepancies**: Three statement and proof discrepancies in the compiled source (repeated-eigenvalue non-uniqueness in Theorem 2.6, joint continuity of $\otimes$ in Appendix A, and the implicit Continuum Hypothesis and Borel/finite-measure hypotheses in Lemma 2.2) are documented with counterexamples and amended theorems in `## Formalization Notes`.

---

## Conditional Hypotheses

The following declarations take the Continuum Hypothesis (`Cardinal.ContinuumHypothesis : Prop` from `PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom`) as an explicit hypothesis rather than a kernel axiom, faithfully matching Lemma 2.2's cardinality argument (`H-valued_functions/Borel-measurable_functions.tex`, lines 71–77):

- `Papers.arxiv_2604_12042.isSeparable_range_of_separable_borel_of_ch` (`BorelMeasurability.lean`): assumes `hCH : Cardinal.ContinuumHypothesis` on a separable pseudometric Borel space.
- `Papers.arxiv_2604_12042.isAESeparablyValued_of_separable_borel_of_ch` (`BorelMeasurability.lean`): assumes `hCH : Cardinal.ContinuumHypothesis` on a separable pseudometric Borel space.
- `Papers.arxiv_2604_12042.isAESeparablyValued_of_separable_of_ch` (`TightMeasures.lean`): assumes `hCH : Cardinal.ContinuumHypothesis` and `[IsFiniteMeasure P]` on a separable metric space with arbitrary $\sigma$-algebra (Ulam's $\omega_1$-matrix theorem).

By contrast, Proposition 2.2 (`Papers.arxiv_2604_12042.isAESeparablyValued_of_isTightMeasure` and `Papers.arxiv_2604_12042.isAESeparablyValued_of_isTightMeasureSet` in `TightMeasures.lean`) is proved unconditionally under standard Lean axioms without assuming `Cardinal.ContinuumHypothesis`.

---

## Module Map

| Module | Paper Section(s) | Main Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2604_12042/BochnerExpectation.lean` | §§2.1–2.2 | `IsSimpleAE`, `IsBochnerMeasurable`, `pettis_theorem_general`, `pettis_theorem`, `IsBochnerIntegrable`, `expectationLp`, `expectationCLM`, `constLp`, `rankLp`, `KLE` |
| `Papers/arxiv_2604_12042/HilbertSchmidtIso.lean` | §2.3 | `hsSubmodule`, `hs_approx_finset_sum_rankOne`, `hs_isCompactOperator`, `hsEnergy_independent_of_hilbertBasis`, `sq_hilbertSchmidtNorm_eq_tsum_singularValue_sq`, `hsInner_eq_tsum`, `inducedCLM`, `inducedOp` |
| `Papers/arxiv_2604_12042/KarhunenLoeve.lean` | §§2.4 & 2.6 | `hille_closed_setIntegral_comm`, `exists_kle_of_mem_L2`, `kleFromData_necessity`, `hasSum_kle_iff_tendsto_partialSum`, `inducedEquiv`, `tensorToL2Equiv`, `tensorToHSEquiv`, `inducedEquiv_naturality`, `tensorToL2Equiv_naturality` |
| `Papers/arxiv_2604_12042/OptimalTruncation.lean` | §§2.4 & 2.6 | `KLE.principalSubspace`, `optimal_truncation_ineq`, `optimal_truncation_attained`, `optimal_truncation_eq_iff_of_spectralGap`, `optimal_truncation_nonunique_counterexample` |
| `Papers/arxiv_2604_12042/BorelMeasurability.lean` | §2.5 | `nedoma_diagonal_not_measurable_prod`, `not_measurable_add_lpSingle`, `not_measurable_add_lpSingle_real_to_bool`, `mk_borel_le_continuum`, `isAESeparablyValued_of_separable_borel_of_ch`, `not_isAESeparablyValued_of_top_sigmaAlgebra` |
| `Papers/arxiv_2604_12042/TightMeasures.lean` | §2.5 | `IsTightBorelMeasure`, `isTightBorelMeasure_iff_isTightMeasureSet`, `isAESeparablyValued_of_separable_of_ch`, `isAESeparablyValued_of_compactSpace`, `isAESeparablyValued_of_isTightMeasure` |
| `Papers/arxiv_2604_12042/VectorFieldKLE.lean` | §3 | `VecFieldSpace`, `coordProj`, `coordIncl`, `componentWiseTruncation`, `vectorFieldTruncation`, `vectorFieldTruncation_mse_le`, `vectorFieldTruncation_relError_le`, `japaneseMortality_strict_suboptimality` |
| `Papers/arxiv_2604_12042/CategoricalTensor.lean` | Appendix A | `innerTensorLift`, `continuous_tmul_alg`, `continuous_tmul_hilbertTensor`, `tendsto_T_partial`, `T_partial_l2_converges`, `not_continuous_innerTensorLift`, `no_continuousLinearMap_factoring_inner` |
