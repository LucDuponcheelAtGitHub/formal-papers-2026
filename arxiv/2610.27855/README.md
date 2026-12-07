# Plasticity of the unit sphere of the space $c_0$ (`arXiv:2610.27855v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Plasticity of the unit sphere of the space $c_0$*
- **Author(s)**: Olesia Zavarzina
- **Copyright**: Copyright © 2026 Olesia Zavarzina (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.27855 (`arXiv:2610.27855v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

- **Axioms:** Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)

## Overview

This directory contains a complete Lean 4 formalization of Olesia Zavarzina's proof that the unit sphere $S_{c_0}$ of the classical real sequence space $c_0$ is expand-contract plastic: every bijective non-expansive (`1`-Lipschitz) self-map $F \colon S_{c_0} \to S_{c_0}$ is a surjective isometry (in fact, the restriction of a signed coordinate permutation linear isometry of $c_0$).

All results are formalized on the canonical carrier `Metric.sphere (0 : C₀(I, ℝ)) 1` over a general discrete topological space `I`, specializing directly at `I = ℕ` to the classical sequence space $c_0 = C_0(\mathbb{N}, \mathbb{R})$, and using the canonical metric-space plasticity predicate `Metric.IsExpandContractPlastic` in `PaperLib.Analysis.Normed.Plasticity`.

## Paper-to-Lean Mapping

| Paper (`arXiv:2610.27855v1`) | Lean Declaration | Module |
| --- | --- | --- |
| Definition of expand-contract plastic metric space (Sec. 1) | `Metric.IsExpandContractPlastic`, `Metric.isExpandContractPlastic_iff_dist` | `PaperLib/Analysis/Normed/Plasticity.lean` |
| Finite-dimensional ball/sphere plasticity & Mazur–Ulam–Mankiewicz (Sec. 1) | `NormedSpace.isExpandContractPlastic_closedUnitBall_of_finiteDimensional`, `NormedSpace.isExpandContractPlastic_unitSphere_of_finiteDimensional`, `NormedSpace.existsUnique_linearIsometryEquiv_of_closedUnitBall_bijective_lipschitzWith_one` | `PaperLib/Analysis/Normed/Plasticity.lean` |
| Open Banach-space plasticity & Tingley problems (Sec. 1) | `NormedSpace.UnitBallPlasticityConjecture`, `NormedSpace.TingleyProblem`, `NormedSpace.UnitSpherePlasticityConjecture` | `PaperLib/Analysis/Normed/Plasticity.lean` |
| Dense finite-support subset $S_{c_0}^*$ (Sec. 1) | `Papers.arxiv_2610_27855.finiteSupportSphere`, `dense_finiteSupportSphere` | `Papers/arxiv_2610_27855/Defs.lean` |
| Standard unit vectors $e_n$ and signed basis set $E = \{\pm e_n\}$ (Sec. 1) | `Papers.arxiv_2610_27855.basisSphere`, `Papers.arxiv_2610_27855.signedBasisSet` | `Papers/arxiv_2610_27855/Defs.lean` |
| Signed coordinate permutation isometries $A$ on $c_0$ and $G$ on $S_{c_0}$ (Sec. 2) | `Papers.arxiv_2610_27855.signedPermLIE`, `Papers.arxiv_2610_27855.signedPermSphere` | `Papers/arxiv_2610_27855/Defs.lean` |
| Lemma 2.1: two-ball covering characterization of $\{\pm e_n\}$ | `Papers.arxiv_2610_27855.two_ball_cover_sphere_iff` | `Papers/arxiv_2610_27855/CoordinateSigns.lean` |
| Lemma 2.2: invariance of $E$ and $F(-x) = -F(x)$ on $E$ | `Papers.arxiv_2610_27855.mapsTo_signedBasisSet_and_map_neg_of_bijective_lipschitzWith_one` | `Papers/arxiv_2610_27855/CoordinateSigns.lean` |
| Lemma 2.3: existence of adapted bijection $\sigma$ and signs $\alpha$ | `Papers.arxiv_2610_27855.exists_perm_sign_of_bijective_lipschitzWith_one` | `Papers/arxiv_2610_27855/CoordinateSigns.lean` |
| Reduced self-map $\widetilde{F} = G^{-1} \circ F$ (Sec. 2) | `Papers.arxiv_2610_27855.normalizedSphereMap` | `Papers/arxiv_2610_27855/CoordinateSigns.lean` |
| Lemma 2.4: sign preservation for $\widetilde{F}$ | `Papers.arxiv_2610_27855.normalizedSphereMap_apply_eq_zero`, `normalizedSphereMap_apply_nonpos`, `normalizedSphereMap_apply_nonneg` | `Papers/arxiv_2610_27855/CoordinateSigns.lean` |
| Lemma 2.5: strict sign preservation for $\widetilde{F}^{-1}$ | `Papers.arxiv_2610_27855.normalizedSphereMap_symm_apply_neg`, `normalizedSphereMap_symm_apply_pos` | `Papers/arxiv_2610_27855/CoordinateSigns.lean` |
| Lemma 2.6: modulus contraction $\|(\widetilde{F} x)^k\| \le \|x^k\|$ and sign compatibility | `Papers.arxiv_2610_27855.abs_normalizedSphereMap_apply_le`, `sign_mul_sign_normalizedSphereMap_apply_nonneg` | `Papers/arxiv_2610_27855/CoordinateSigns.lean` |
| Subset $K$ of finitely supported unimodular sphere elements (Sec. 3) | `Papers.arxiv_2610_27855.unitSupportSphere` | `Papers/arxiv_2610_27855/Defs.lean` |
| Lemma 3.1: $\widetilde{F}$ restricts to the identity on $K$ | `Papers.arxiv_2610_27855.eqOn_unitSupportSphere_normalizedSphereMap` | `Papers/arxiv_2610_27855/SpherePlasticity.lean` |
| Lemma 3.2: single-coordinate rigidity | `Papers.arxiv_2610_27855.normalizedSphereMap_apply_eq_of_eq_of_ne_of_abs_lt` | `Papers/arxiv_2610_27855/SpherePlasticity.lean` |
| Theorem 3.1: $\widetilde{F} = \mathrm{id}_{S_{c_0}}$ | `Papers.arxiv_2610_27855.normalizedSphereMap_eq_id` | `Papers/arxiv_2610_27855/SpherePlasticity.lean` |
| Main Theorem (Abstract & Sec. 1–3): $F = G$ and expand-contract plasticity of $S_{c_0}$ | `Papers.arxiv_2610_27855.eq_signedPermSphere_of_bijective_lipschitzWith_one`, `isPlastic_unitSphere_zeroAtInfty`, `isPlastic_unitSphere_c0` | `Papers/arxiv_2610_27855/SpherePlasticity.lean` |
