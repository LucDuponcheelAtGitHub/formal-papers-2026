# A class of non-cylindrical domains for parabolic equations (`arXiv:2601.12609`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A class of non-cylindrical domains for parabolic equations*
- **Author(s)**: Alberto Domínguez Corella, Jorge Rivera-Noriega
- **Copyright**: Copyright © 2026 Alberto Domínguez Corella, Jorge Rivera-Noriega (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.12609 (`arXiv:2601.12609v1`); *Lect. Mat.* **38** (2017), no. 2, 49–63
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`/`formalization.yaml` files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

All definitions, lemmas, and theorems of `arXiv:2601.12609v1` (Sections 1 and 2, Definitions 1–5, Lemma 1, and Theorems 1–6) are formalized with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Structure

- [`Papers/arxiv_2601_12609.lean`](Papers/arxiv_2601_12609/): top-level module re-exporting all formalization files.
- [`Papers/arxiv_2601_12609/SphericalGeometry.lean`](Papers/arxiv_2601_12609/SphericalGeometry.lean):
  - **Lemma 1** (`norm_smul_sub_smul_sq_sub_sq`, `spherical_sub_norm_sq`): spherical distance identity on $S^{n-1}$.
  - Coordinate splitting (`splitLast`, `joinLast`), space-time Euclidean balls (`euclidBallSpaceTime`), and shared spherical/rotation helpers (`Papers.arxiv_2601_12609.Internal`).
- [`Papers/arxiv_2601_12609/LipschitzIFT.lean`](Papers/arxiv_2601_12609/LipschitzIFT.lean):
  - **Theorem 2** (`lipschitz_implicitFunctionTheorem`, `lipschitz_implicitFunctionTheorem_euclid`): implicit function theorem for Lipschitz mappings on open subsets of $\mathbb{R}^m \times \mathbb{R}^n$, proved via Brouwer invariance of domain, plus the concrete non-$C^1$ witness `lipschitz_implicitFunctionTheorem_witness`.
- [`Papers/arxiv_2601_12609/LipschitzDomains.lean`](Papers/arxiv_2601_12609/LipschitzDomains.lean):
  - **Definition 1** (`IsStarlikeLipschitzDomain`), radial generation (`isStarlikeLipschitzDomain_of_radialFun`), closure/boundary formulas (`closure_eq_of_isStarlikeLipschitzDomain`, `frontier_eq_of_isStarlikeLipschitzDomain`, `frontier_closure_eq_frontier_of_isStarlikeLipschitzDomain`), and the planar polar example `r < 2 + cos θ` (`cardioidLikeDisk`, `isStarlikeLipschitzDomain_cardioidLikeDisk`).
  - **Definition 2** (`IsLipschitzDomain`) for open subsets of $\mathbb{R}^{m+1}$ locally represented as rotated/translated Lipschitz graphs.
  - **Theorem 1** (`IsStarlikeLipschitzDomain.isLipschitzDomain` and `IsStarlikeLipschitzDomain.tauCeti_isLipschitzDomain`): every star-like Lipschitz domain is a Lipschitz domain (and satisfies `TauCeti`'s `Set.IsLipschitzDomain`).
- [`Papers/arxiv_2601_12609/ParabolicMetric.lean`](Papers/arxiv_2601_12609/ParabolicMetric.lean):
  - **Section 2.1**: heat operator and parabolic scaling (`heatOperator`, `heatOperator_scaling_eq`, `heatOperator_scaling_eq_of_eq_two_mul`, `heatOperator_parabolicDilation_eq`), non-isotropic parabolic dilation $T_\lambda(t, x) = (\lambda^2 t, \lambda x)$ and its operator norms (`parabolicDilation`, `parabolicDilationCLM`, `norm_parabolicDilationCLM`, `parabolicDilationEuclidCLM`, `norm_parabolicDilationEuclidCLM`), defining function $F(t, x, \rho)$ and parabolic quasi-norm $\rho(t, x)$ (`parabolicDefiningFun`, `parabolicNorm`, `parabolicDefiningFun_parabolicNorm_eq_one`, `parabolicNorm_unique_of_parabolicDefiningFun_eq_one`, `parabolicNorm_parabolicDilation`).
  - **Theorem 3** (`parabolicDist`, `parabolicNorm_add_le`, `parabolicDist_triangle`, `parabolicMetricSpace`, `parabolicMetricSpace_toTopologicalSpace_eq`): the parabolic metric on $\dot{\mathbb{R}}^{n+1}$ and its topological equivalence with the Euclidean product topology, plus comparability with $|t|^{1/2} + \|x\|$ (`parabolicNorm_comparability`).
- [`Papers/arxiv_2601_12609/ParabolicIFT.lean`](Papers/arxiv_2601_12609/ParabolicIFT.lean):
  - **Definition 3** (`IsLipOneHalfOn`, `isLipOneHalfOn_iff_exists_parabolicDist_bound`, `IsLipOneHalfOn.continuousOn`): $\mathrm{Lip}(1, 1/2)$ regularity.
  - **Theorem 4** (`parabolic_biLipschitz_bijection_open_image`): open image and bi-Lipschitz inverse for parabolically bi-Lipschitz maps on open subsets of $\dot{\mathbb{R}}^{m+1}$.
  - **Theorem 5** (`parabolic_implicitFunctionTheorem`): implicit function theorem for $\mathrm{Lip}(1, 1/2)$ maps, plus the concrete non-$C^1$ witness (`parabolic_implicitFunctionTheorem_witness`, `parabolic_implicitFunctionTheorem_witness_not_lipschitz_in_time`).
- [`Papers/arxiv_2601_12609/NonCylindricalDefs.lean`](Papers/arxiv_2601_12609/NonCylindricalDefs.lean):
  - **Definition 4** (`IsLipOneHalfDomain`): space-time $\mathrm{Lip}(1, 1/2)$ domains.
  - **Definition 5** (`IsNonCylindricalStarlikeLipOneHalfDomain`), radial generation (`isNonCylindricalStarlikeLipOneHalfDomain_of_radialFun`), path-connectedness (`isConnected_of_isNonCylindricalStarlikeLipOneHalfDomain`), fixed-time slice regularity (`timeSlice_isStarlikeLipschitzDomain`), and closure/boundary identities (`closure_eq_of_isNonCylindricalStarlikeLipOneHalfDomain`, `frontier_eq_of_isNonCylindricalStarlikeLipOneHalfDomain`, `frontier_closure_eq_frontier_of_isNonCylindricalStarlikeLipOneHalfDomain`).
- [`Papers/arxiv_2601_12609/NonCylindricalDomains.lean`](Papers/arxiv_2601_12609/NonCylindricalDomains.lean):
  - **Theorem 6** (`IsNonCylindricalStarlikeLipOneHalfDomain.isLipOneHalfDomain`): every non-cylindrical star-like domain of class $\mathrm{Lip}(1, 1/2)$ is a $\mathrm{Lip}(1, 1/2)$ domain, instantiated on the time-varying cylinder $r < 2 + \tfrac{1}{2}\max(-1, \min(1, s))$ (`parabolicOscillatingCylinder`, `isNonCylindricalStarlikeLipOneHalfDomain_parabolicOscillatingCylinder`, `isLipOneHalfDomain_parabolicOscillatingCylinder`).
