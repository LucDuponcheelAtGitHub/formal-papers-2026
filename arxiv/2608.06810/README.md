# A Spectral Hilton--Milner--Frankl Theorem for $t$-Intersecting Families (`arXiv:2608.06810`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, propositions, main theorem, and appendix argument of `arXiv:2608.06810`.

## Formalization Notes

- **Paper**: Xucheng Bu, Lihua Feng, Lu Lu, and Rongrong Lu, *A Spectral Hilton--Milner--Frankl Theorem for $t$-Intersecting Families*, `arXiv:2608.06810` (2026).

None. All definitions, lemmas, propositions, theorems, and appendix arguments in `SpectraHMFtheoremFinal.tex` hold verbatim as stated on their mathematical domains without statement modifications.

## Source & Attribution

- **Title**: *A Spectral Hilton--Milner--Frankl Theorem for $t$-Intersecting Families*
- **Author(s)**: Xucheng Bu, Lihua Feng, Lu Lu, Rongrong Lu
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2608.06810 (`arXiv:2608.06810v2`); arXiv math.CO (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Finite-$n$ spectral theory and main extremal theorem (standard Lean axioms)**: Every definition, intermediate lemma, proposition, finite-$n$ variational identity, sufficient comparison certificate, and the finite-$n$ extremal bound and equality characterization are formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). The continuous phase-transition analysis (strict antitonicity of $\Phi_t$, existence and uniqueness of the real transition root $\kappa_t > t + 2$, asymptotic expansion $\kappa_t = 2t + \frac{1}{2}\log t + \frac{1}{2} + O((\log t)^2 / t)$, and the asymptotic ratio limit $\rho(\mathcal{A}_{n,k,t}) / \rho(\mathcal{H}_{n,k,t}) \to \exp(\Phi_t(k)/k)$ as $n \to \infty$) is likewise proved under **standard Lean axioms**.
- **Appendix non-integrality via Catalan's theorem (`Nat.mihailescu_catalan`)**: Following Appendix A of the source paper, the theorem `kappaTransition_not_int` ($\kappa_t \notin \mathbb{Z}$) and its integer floor/ceiling sign corollaries (`phiFun_pos_of_le_floor_kappa`, `phiFun_neg_of_ceil_le_kappa`, `eventually_hiltonMilnerT_lt_franklT_of_le_floor`, `eventually_franklT_lt_hiltonMilnerT_of_ceil_le`) additionally invoke Mihăilescu's Catalan theorem `Nat.mihailescu_catalan` from `PaperLib.NumberTheory.ExponentialEquation.Catalan`.
- **Formalization notes**: None (see `## Formalization Notes`).

## Mathematical Carriers

All declarations live in `namespace Papers.arxiv_2608_06810` and state hypergraph, intersection, and spectral properties directly on shared upstream carriers:

- Uniform hypergraphs and isomorphism: `TauCeti.UniformHypergraph`, `TauCeti.UniformHypergraph.IsIso`, `TauCeti.UniformHypergraph.completeOn`
- Adjacency tensor and spectral radius: `Hypergraph.adjTensor`, `Hypergraph.spectralRadius`, `Hypergraph.nikiforovSpectralRadius`, `Hypergraph.primalGraph`, `Hypermatrix.unitSphereNonneg`
- Nontrivial $t$-intersection and $t$-transversals: `Finset.IsNontriviallyTIntersecting`, `Set.IsTriviallyTIntersecting`, `Finset.akFirstFamily`, `Finset.trivialIntersectingStar`, `TauCeti.UniformHypergraph.IsTIntersecting`, `TauCeti.UniformHypergraph.tTransversalNum`

## Module Overview & Source Correspondence

| Module | Source section(s) | Main Lean declarations |
|:--- |:--- |:--- |
| `Defs.lean` | Sections 1–3 | `lpRadius`, `lpRadius_eq_nikiforovSpectralRadius`, `lpRadius_eq_mul_spectralRadius`, `tStar`, `franklFamily`, `franklT`, `hiltonMilnerFamilyT`, `hiltonMilnerT`, `kernelOf`, `liftOf`, `pureProductLayer`, `rStar`, `completePlusOne`, `phiFun` |
| `SpectralBounds.lean` | Sections 2 & 3.2 | `lpRadius_mono`, `lpRadius_le_sum_of_edges_subset_biUnion`, `lpRadius_lt_of_ssubset`, `spectralRadius_lt_of_ssubset`, `lpRadius_le_card_edges_rpow`, `exists_isMaxOn_lpRadius_invariant`, `lpRadius_pureProductLayer`, `betaCoeff_lower`, `lpRadius_rStar`, `lpRadius_completePlusOne`, `lpRadius_proper_completePlusOne_le`, `lpRadius_tStar_le_constZ` |
| `KernelReduction.lean` | Sections 3.1 & 4 (, residual star coverings, two-section connectedness) | `IsMaximalTIntersecting`, `exists_maximal_isNontriviallyTIntersecting`, `cover_kernel_case_ge`, `cover_kernel_case_eq`, `isIso_franklT_of_kernel_eq_completePlusOne`, `isIso_hiltonMilnerT_of_kernel_eq_rStar`, `franklT_primalGraph_connected`, `hiltonMilnerT_primalGraph_connected` |
| `Asymptotics.lean` | Section 4 & Appendix A | `lossS_ge_constP_div`, `lossT_ge_constP_div`, `absorption_inequalities`, `constA0_div_constH0_eq_exp`, `phiFun_strictAntiOn`, `existsUnique_transition_eq`, `kappaTransition`, `kappaTransition_asymptotic`, `kappaTransition_not_int` |
| `MainTheorem.lean` | Sections 1 & 4 | `spectral_hilton_milner_frankl`, `spectral_hilton_milner_frankl_bound`, `spectral_hilton_milner_frankl_eq_iff`, `spectralRadius_hiltonMilnerT_eq`, `spectralRadius_franklT_eq`, `certificate_hiltonMilner_gt_frankl`, `certificate_frankl_gt_hiltonMilner`, `tendsto_spectralRadius_ratio`, `eventually_hiltonMilnerT_lt_franklT_of_le_floor`, `eventually_franklT_lt_hiltonMilnerT_of_ceil_le` |
