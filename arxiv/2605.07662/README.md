# Direction-Preserving Number Representations (`arXiv:2605.07662v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Direction-Preserving Number Representations*
- **Author(s)**: Bardia Zadeh, George A. Constantinides
- **Copyright**: Copyright © 2026 Bardia Zadeh, George A. Constantinides (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.07662 (`arXiv:2605.07662v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This Lean 4 formalization covers all definitions, lemmas, propositions, theorems, and corollaries of `arXiv:2605.07662v1` unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including an end-to-end proof of Wyner's asymptotic spherical cap covering theorem in `PaperLib.Geometry.Sphere.WynerCovering`. The empirical derivative-free alphabet search and sampled angular error tables in Section VIII are numerical experiments rather than mathematical theorems, while the theoretical nearest-codeword reduction and the concrete 4-bit benchmark alphabets (`E2M1`, `E3M0`, `E1M2`, `INT4`, and the $d=16$ optimized alphabet) are formally defined and verified.

## Module Map

- [`Papers/arxiv_2605_07662.lean`](Papers/arxiv_2605_07662/) — Top-level entry module importing all sections of `Papers.arxiv_2605_07662`.
- [`Papers/arxiv_2605_07662/Defs.lean`](Papers/arxiv_2605_07662/Defs.lean) — Finite scalar alphabets $\mathcal{A}_q$, product code direction sets $\mathcal{P}_n(A)$, positive-scaling invariance, collision cardinality bounds, canonical floating-point and fixed-point alphabets $\Phi_{e,t}$, harmonic numbers $H_n$ and harmonic witness directions $u^{(n)}$, sign counts, elementwise nearest-neighbor quantizers, and 4-bit benchmark alphabets (Sections II, III, V, VII, VIII, and Appendices A, D).
- [`Papers/arxiv_2605_07662/DimTwoClassification.lean`](Papers/arxiv_2605_07662/DimTwoClassification.lean) — Product code covering objective $F_n(A)$, optimal fixed-size objective $w_{n,q}$, pointwise comparison with optimal spherical codes, exact circle covering optimum $\rho_{\mathrm{sph}}(2, m) = \pi / m$, dimension-2 collision and binary no-collision characterizations, complete dimension-2 classification (`dim2_classification`), exact-bit consequences, uniform $q \ge 3$ strict separation, and `E2M1` suboptimality in dimension 2 (Sections III–IV and Appendix A).
- [`Papers/arxiv_2605_07662/HarmonicLowerBound.lean`](Papers/arxiv_2605_07662/HarmonicLowerBound.lean) — Hardy–Littlewood–Pólya rearrangement inequality (`rearrangement_antitone_le`), partial-sum estimates on $u^{(n)}$, step-vector inner-product bound (`harmonicWitness_step_vector_le`), sign-count lower bound (`sign_count_bound`), and uniform $q$-element harmonic lower bound (`q_uniform_harmonic_bound`) (Section V and Appendix B).
- [`Papers/arxiv_2605_07662/AsymptoticSeparation.lean`](Papers/arxiv_2605_07662/AsymptoticSeparation.lean) — Wyner's asymptotic spherical cap covering theorem (`wyner_asymptotic_cap_covering`), exponential spherical covering upper bounds (`exponential_spherical_upper_bound`), asymptotic strict separation $\rho_{\mathrm{sph}}(n, q^n) < F_n(A)$ and $\rho_{\mathrm{sph}}(n, q^n) < w_{n,q}$ (`asymptotic_strict_separation`), and exact-bit specialization (`asymptotic_exact_bits`) (Section VI and Appendix C).
- [`Papers/arxiv_2605_07662/ProductCodeLimit.lean`](Papers/arxiv_2605_07662/ProductCodeLimit.lean) — Complementary cosine covering objective $\alpha_n(A) = \cos F_n(A)$, optimal $b$-bit floating-point covering objective $F^{\mathrm{fp}}_{n,b}$, high-dimensional limit $\lim_{n\to\infty} F_n(A) = \pi / 2$ (`tendsto_prodCovObj_pi_div_two`), and unmatched-scalar invariance equating two's-complement and symmetric fixed-point coverage (`prodCovObj_insert_of_neg_mem`, `prodCovObj_twos_complement_eq_fp_one`) (Section VII and Appendix D).
- [`Papers/arxiv_2605_07662/ScalingMinCodeword.lean`](Papers/arxiv_2605_07662/ScalingMinCodeword.lean) — Exact 1D scale-sweep nearest-codeword reduction equating $\min_{x \in A^n \setminus \{0\}} \angle(u, x)$ with $\min_{s > 0,\, Q(su) \ne 0} \angle(u, Q(su))$ (`scale_min_codeword`, `scale_min_codeword_nearestNeighbor`) (Appendix E).
- [`Papers/arxiv_2605_07662/FloatingPointObstruction.lean`](Papers/arxiv_2605_07662/FloatingPointObstruction.lean) — Step-matrix positive definiteness and inverse quadratic form identity (`stepQuadMatrix_posDef`, `stepQuadMatrix_inv_mulVec_self_dotProduct`), general sign-symmetric normalized obstruction (`fixed_sign_symmetric_bound`), and canonical $b$-bit floating-point normalized obstruction (`limsup_sqrt_harmonicNum_mul_cos_fpBestCovObj_le`) (Section VII and Appendix D).
- [`Papers/arxiv_2605_07662/ArbitraryAlphabetSeparation.lean`](Papers/arxiv_2605_07662/ArbitraryAlphabetSeparation.lean) — Geometric-progression $m$-level cosine lower bound (`blockAlphabet_cos_prodCovObj_liminf_lower_bound`), arbitrary $2^b$-alphabet normalized lower bound (`arbitrary_alphabet_lower_bound`), strict superiority of arbitrary $2^b$-symbol alphabets over $b$-bit floating-point formats for every $b \ge 3$ (`arbitrary_alphabet_superiority`), and quantitative 4-bit separation constants (`four_bit_prod_code_separation`) (Section VII and Appendix D).

### Supporting Spherical Covering Library Modules

- [`PaperLib/Geometry/Sphere/CoveringRadius.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Sphere/CoveringRadius.lean) — Angular distance, spherical covering radius, cosine covering radius, and optimal $m$-point spherical covering radius $\rho_{\mathrm{sph}}(n, m)$.
- [`PaperLib/Geometry/Sphere/CircleCovering.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Sphere/CircleCovering.lean) — Great-circle parametrization of $\mathbb{S}^1$, sharp $\pi / |C|$ covering lower bound, regular $m$-gon rigidity, and $\rho_{\mathrm{sph}}(2, m) = \pi / m$.
- [`PaperLib/Geometry/Sphere/WynerCovering.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Sphere/WynerCovering.lean) — Spherical cap covering numbers $M_c(n, \theta)$, uniform sphere Beta slice cap measure asymptotics, Wyner's theorem $\log M_c(n, \theta) / n \to -\log(\sin\theta)$, and exponential covering-radius upper bounds.

## Related formalizations

- [https://github.com/bardia01/Direction-Preserving-Number-Representations](https://github.com/bardia01/Direction-Preserving-Number-Representations) — Independent Lean 4 formalization referencing arXiv:2605.07662.
