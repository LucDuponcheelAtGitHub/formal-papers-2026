# Hardy Subspaces with Sparse Fourier Spectrum and Müntz Spaces (`arXiv:2606.01105`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Elias Zikkos, *Hardy Subspaces with Sparse Fourier Spectrum and Müntz Spaces* (`arXiv:2606.01105v1`, https://arxiv.org/abs/2606.01105).

## Scope

All definitions, lemmas, and theorems from `arXiv:2606.01105` (Theorems 1.1, 1.2, 2.1, and 2.2, together with Lemmas 3.1 and 3.2 and all supporting Müntz distance, subexponential growth, and Hilbert inequality results) are completely formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms:

- **Definitions (`Papers.arxiv_2606_01105.Defs`)**: $L^2(0, 1)$ (`UnitIntervalL2`), Müntz monomials $t^{\lambda_n}$ (`muntzMonomial`, `muntzMonomialLp`), Müntz closed linear spans $\overline{M_A}$ and $\overline{M_\Lambda}$ (`muntzClosedSpan`, `muntzClosedSpanSeq`), Müntz and lacunary exponent predicates (`IsMuntzSequence`, `IsLacunaryNatSeq`), sparse Hardy subspaces $H^2(\mathbb{D}, A)$ and $H^2(\mathbb{D}, \Lambda)$ (`hardySubspaceLambda`, `hardySubspaceLambdaSeq`), biorthogonal system predicate (`IsBiorthogonalInMuntzSpan`), and analytic Müntz spaces $\overline{M_\Lambda}(\mathbb{D})$ and $\overline{M^2_\Lambda}(\mathbb{D})$ (`muntzAnalyticSpace`, `muntzHardyAnalyticSpace`).
- **Hilbert's Inequality (`Papers.arxiv_2606_01105.HilbertInequality`)**: Finite and infinite forms of Hilbert's double-series inequality $\sum_{n,k=0}^\infty \frac{|c_n||c_k|}{n+k+1} \le \pi \sum_{n=0}^\infty |c_n|^2$ (`hilbert_inequality_finset`, `hilbert_inequality_tsum`).
- **Lemma 3.1 & Lemma 3.2 (`Papers.arxiv_2606_01105.RadialAndClarksonErdos`)**:
  - **Lemma 3.1** (`\label{1}`, `radial_memLp`, `radial_integral_norm_sq_le`): For every $f \in H^2(\mathbb{D})$ and every $\theta \in \mathbb{R}$, $t \mapsto f(te^{i\theta})$ lies in $L^2(0, 1)$ with $\int_0^1 |f(te^{i\theta})|^2\,dt \le \pi \|f\|_{H^2}^2$.
  - **Lemma 3.2** (`\label{converse}`, `mem_muntzClosedSpanSeq_of_tendstoLocallyUniformlyOn`): Converse to the Clarkson–Erdős theorem for any sequence $\Lambda : \mathbb{N} \to \mathbb{N}$ (strictly generalizing the strictly increasing hypothesis without assuming $\sum \lambda_n^{-1} < \infty$).
- **Theorem 2.1 & Theorem 2.2 (`Papers.arxiv_2606_01105.SparseAndLacunary`)**:
  - **Theorem 2.1** (`\label{first}`, `restrict_mem_muntzClosedSpan_of_mem_hardySubspaceLambda`, `restrict_mem_muntzClosedSpanSeq_of_mem_hardySubspaceLambdaSeq`): For any $A \subseteq \mathbb{N}$ and $f \in H^2(\mathbb{D}, A)$, the restriction of $f$ to $(0, 1)$ belongs to $\overline{M_A}$ in $L^2(0, 1)$.
  - **Theorem 2.2** (`\label{lacunary}`, `analyticOnNhd_lacunarySeries`, `lacunarySeries_not_represented_by_hardySpace`, `lacunarySeries_memLp`, `lacunarySeries_mem_muntzClosedSpanSeq`, `lacunarySeries_mem_muntzAnalyticSpace`): For any lacunary sequence $\Lambda \subset \mathbb{N}$, $g(z) = \sum_{n=0}^\infty z^{\lambda_n}$ is analytic on $\mathbb{D}$, does not belong to $H^2(\mathbb{D})$, restricts to $L^2(0, 1)$ in $\overline{M_\Lambda}$, and hence lies in $\overline{M_\Lambda}(\mathbb{D})$.
- **Müntz Distance & Growth (`Papers.arxiv_2606_01105.MuntzDistance`, `Papers.arxiv_2606_01105.MuntzGrowth`)**: Partial-fraction polynomial identity and $L^2(0, 1)$ distance lower bound (`dist_muntzMonomialLp_span_sq_ge`, `dist_muntzMonomialLp_closedSpan_ge`), together with the Clarkson–Erdős subexponential bound `muntzNormBound Λ n ≤ C * (1 + ε) ^ Λ n` (`exists_muntzNormBound_le_mul_pow`).
- **Theorem 1.1 (`Papers.arxiv_2606_01105.MuntzBiorthogonal`)**: Existence, uniqueness, norm bound, and compact-uniform analytic extension `muntzExtension` for the biorthogonal family $r_\Lambda = \{r_n\}_{n \in \mathbb{N}} \subset \overline{M_\Lambda}$ (`biorthogonalSeq`, `biorthogonalSeq_isBiorthogonal`, `eq_biorthogonalSeq_of_isBiorthogonal`, `tendstoUniformlyOn_muntzExtension_isCompact`, `muntzExtension_toLp_eq`, `eqOn_ball_of_toLp_eq`, `theorem_1_1_biorthogonal_system`).
- **Theorem 1.2 (`Papers.arxiv_2606_01105.HardyMuntzEquivalence`)**: Space equality $H^2(\mathbb{D}, \Lambda) = \overline{M^2_\Lambda}(\mathbb{D})$ (`hardySubspaceLambdaSeq_eq_muntzHardyAnalyticSpace`), Hardy norm identity $\|f\|_{H^2}^2 = \sum_{n=0}^\infty |\langle f|_{(0,1)}, r_n\rangle_{L^2(0,1)}|^2$ (`norm_sq_eq_tsum_inner_biorthogonal`), radial biorthogonal coefficient formula (`fourierCoeff_eq_radial_biorthogonal_intervalIntegral`), bundled `theorem_1_2_hardy_muntz_equivalence`, and concrete nontrivial witness `joint_nonvacuity_hardy_muntz_witness`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2606_01105.lean` | Root umbrella module exporting all eight submodules |
| `Papers/arxiv_2606_01105/Defs.lean` | Core definitions (`UnitIntervalL2`, `muntzClosedSpan`, `hardySubspaceLambda`, `IsLacunaryNatSeq`, `muntzAnalyticSpace`, `muntzHardyAnalyticSpace`) |
| `Papers/arxiv_2606_01105/HilbertInequality.lean` | Hilbert's double-series inequality (`hilbert_inequality_finset`, `hilbert_inequality_tsum`) |
| `Papers/arxiv_2606_01105/RadialAndClarksonErdos.lean` | Radial $L^2(0,1)$ bound (Lemma 3.1) and converse to Clarkson–Erdős (Lemma 3.2) |
| `Papers/arxiv_2606_01105/SparseAndLacunary.lean` | Sparse Hardy restriction (Theorem 2.1) and lacunary series counterexample (Theorem 2.2) |
| `Papers/arxiv_2606_01105/MuntzDistance.lean` | Partial-fraction identity and finite-dimensional Müntz distance lower bound |
| `Papers/arxiv_2606_01105/MuntzGrowth.lean` | Closed-span distance bound and subexponential $\exp(o(\lambda_n))$ bound under the Müntz condition |
| `Papers/arxiv_2606_01105/MuntzBiorthogonal.lean` | Existence/uniqueness of `biorthogonalSeq`, compact-uniform analytic extension, identity principle, and Theorem 1.1 |
| `Papers/arxiv_2606_01105/HardyMuntzEquivalence.lean` | Space equivalence $H^2(\mathbb{D}, \Lambda) = \overline{M^2_\Lambda}(\mathbb{D})$, norm identity, radial coefficient formula (Theorem 1.2), and joint non-vacuity witness |

## Source & Attribution

- **Title**: *Hardy Subspaces with Sparse Fourier Spectrum and Müntz Spaces* (arXiv metadata title: *Hardy Subspaces with Sparse Fourier Spectrum and Muntz Space*)
- **Author / Creator**: Elias Zikkos
- **Copyright**: Copyright © 2026 the author(s)
- **Source e-print**: `arXiv:2606.01105` — https://arxiv.org/abs/2606.01105
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), canonical URL https://creativecommons.org/licenses/by/4.0/, legal code https://creativecommons.org/licenses/by/4.0/legalcode
- **Warranty Disclaimer**: As provided in CC BY 4.0 Section 5 (*Disclaimer of Warranties and Limitation of Liability*), the source work and this adaptation are provided as-is without warranties of any kind.
- **Adaptation / Modification Notice**: This directory contains an AI-generated Lean 4 formalization and accompanying documentation adapted from the original LaTeX preprint `arXiv:2606.01105` by translating the mathematical definitions, theorem statements, and proofs into formal Lean 4 modules.
- **Non-Endorsement Notice**: No endorsement of this adaptation by the original author is implied.
