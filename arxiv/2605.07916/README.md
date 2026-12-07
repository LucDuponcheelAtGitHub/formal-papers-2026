# A Strengthening of Chang's Lemma (`arXiv:2605.07916`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gaia Carenini and Leonardo Franchi, *A strengthening of Chang's lemma*
(`arXiv:2605.07916`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *A strengthening of Chang's lemma*
- **Author(s)**: Gaia Carenini, Leonardo Franchi
- **Copyright**: Copyright © 2026 Gaia Carenini, Leonardo Franchi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.07916 (`arXiv:2605.07916v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, propositions, theorems, and mathematical remarks across Sections 1–4 of
`arXiv:2605.07916` are formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with no external axiomatized pillars or open-conjecture hypotheses:

1. **Strengthened Chang's lemma over $\mathbb{F}_p^n$ (Sections 1, 1.1, and 2)**:
   For any prime $p$, non-empty subset $A \subseteq \mathbb{F}_p^n$ of density $\alpha = |A|/p^n$,
   and $\varepsilon \in (0, 1)$, there exists a linear subspace $V \le \mathbb{F}_p^n$ with
   $\dim(V) \le \frac{2}{\varepsilon^2}\log\frac{1}{\alpha}$ such that every frequency
   $\xi \notin V$ satisfies cosetwise $\ell^1$ cancellation along the fibers of $V^\perp$:
   $$\mathbb{E}_{y \in \mathbb{F}_p^n / V^\perp}
     \left|\mathbb{E}_{x \in y + V^\perp} \mathbf{1}_A(x)\,\overline{\chi_\xi(x)}\right|
     \le \varepsilon \alpha.$$
   The formalization includes the iterative Kullback–Leibler divergence proof on uniform subset
   conditional expectations, recovery of the coset-form and classical Chang's lemma, the Parseval
   cardinality bound on $\mathrm{Spec}_\varepsilon(A)$, monotonicity of the cosetwise $\ell^1$
   quantity under subspace enlargement, and the general subspace $L^1$-stability theorem for
   coset-averaged non-negative unit-mean densities under rank-$r$ refinements.
2. **Localized counting lemma for additive energy (Sections 1.2 and 3)**:
   Establishes the multilinear 4-point additive-quadruple functional $\Lambda_4(f_1, f_2, f_3, f_4)$,
   its relation to `Finset.addEnergy` and expectation-normalized Fourier transforms, the global
   additive-energy counting lemma, the classical Fourier $\ell^1$-weighted bound, and the uniform
   localized counting estimate
   $$\left|\Lambda_4(q_1\mathbf{1}_A, q_2\mathbf{1}_A, q_3\mathbf{1}_A, q_4\mathbf{1}_A)
     - \Lambda_4(q_1 g, q_2 g, q_3 g, q_4 g)\right| \le \varepsilon^2 \alpha^3$$
   over all coset-constant weights $q_1, q_2, q_3, q_4 \colon \mathbb{F}_p^n \to \mathbb{C}$ with
   $\|q_i\|_\infty \le 1$, where $\mathrm{codim}(W) \le \frac{2}{\varepsilon^2}\log\frac{1}{\alpha}$
   and $g(x) = \mathbb{E}_{y \in x + W} \mathbf{1}_A(y)$.
3. **Finite abelian group extension (Section 4)**:
   Proves both Chang's lemma for arbitrary finite additive abelian groups $G$ (via Riesz-product
   KL-divergence descent) and the refined Chang's lemma on $G$ (via dyadic weight splitting over the
   sign hypercube $\Sigma_r = \{\pm 1\}^r$ and relative-entropy ascent), constructing an additively
   dissociated set $\Delta \subseteq \widehat{G}$ of size $r \le \frac{2}{\varepsilon^2}\log\frac{1}{\alpha}$
   and non-negative unit-mean functions $g_\sigma \colon G \to [0, \infty)$ ($\sigma \in \Sigma_r$)
   supported in Fourier space on $\langle \Delta \rangle$ with $\mathbb{E}_\sigma g_\sigma(x) = 1$
   and $\mathbb{E}_{\sigma \in \Sigma_r} |\mathbb{E}_{x \in A} g_\sigma(x)\,\overline{\eta(x)}| \le \varepsilon$
   for every $\eta \notin \langle \Delta \rangle$.

## Section-to-Module Mapping

| Source section | Lean module | Main declarations |
|:--- |:--- |:--- |
| §1, §1.1, §2, §4 setup | `Papers/arxiv_2605_07916/FiniteFieldSetup.lean` | `fpInner`, `fpChar`, `fpCharAddEquiv`, `fpChar_orthonormal`, `fpFourier`, `sum_norm_fpFourier_sq`, `fpIndicator`, `fpLargeSpectrum`, `card_fpLargeSpectrum_le`, `orthogonalSubspace`, `cosetFiber`, `forall_notMem_coset_bound_iff_subset`, `expect_norm_expect_cosetFiber_mono`, `uniformMass`, `subsetProb`, `condExpectMu`, `cosetWeight` |
| §1, §1.1, §2 (`theo:Chang-original`, `theo:chang-reformulated`, `theo:main`, `theo:main-restated`, Remark 2.2) | `Papers/arxiv_2605_07916/FiniteFieldChang.lean` | `chang_strengthened_restated`, `chang_strengthened`, `chang_strengthened_cosetWeight`, `chang_coset_form`, `chang_original`, `cosetDensityAvg`, `exists_subspace_expect_abs_cosetDensityAvg_sub_le`, `sum_subsetProb_norm_condExpectMu_le_expect_abs_cosetDensityAvg_sub`, `chang_strengthened_restated_of_cosetDensityAvg`, `chang_strengthened_f3Hyperplane` |
| §1.2, §3 (`prop:counting-lemma`, `prop:localized-counting`) | `Papers/arxiv_2605_07916/LocalizedCounting.lean` | `addQuadruples`, `lambda4Form`, `lambda4`, `lambda4_fpIndicator_eq_addEnergy_div`, `lambda4Form_eq_sum_fpFourier`, `lambda4_eq_sum_norm_fpFourier_pow_four`, `fibreDensityModel`, `localized_counting`, `counting_lemma`, `norm_lambda4Form_sub_le_inf_fpSpectralNorm`, `classical_weighted_counting`, `localized_counting_f3Hyperplane` |
| §4 (`Chang-general`, `thm:refined-chang-general`) | `Papers/arxiv_2605_07916/AbelianGroupChang.lean` | `SigmaCube`, `chang_finite_abelian`, `chang_finite_abelian_fourierTransform`, `refined_chang_finite_abelian`, `norm_expect_le_of_decomposition_of_unity`, `chang_finite_abelian_of_refined`, `witness_chang_finite_abelian`, `witness_refined_chang_finite_abelian` |
| Paper umbrella | `Papers/arxiv_2605_07916.lean` | Re-exports all four modules above |
