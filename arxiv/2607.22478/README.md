# ReLU$^k$ Neural de Rham Complexes (`arXiv:2607.22478`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Kaibo Hu, Jindong Wang, and Jinchao Xu**, *"ReLU$^k$ Neural de Rham Complexes"* (`arXiv:2607.22478`).

## Formalization Notes

Source paper: Kaibo Hu, Jindong Wang, Jinchao Xu, *"ReLU$^k$ Neural de Rham Complexes"*, `arXiv:2607.22478`.

None.

## Source & Attribution

- **Title**: *ReLU$^k$ Neural de Rham Complexes*
- **Author(s)**: Kaibo Hu, Jindong Wang, Jinchao Xu
- **Copyright**: Copyright © 2026 Kaibo Hu, Jindong Wang, Jinchao Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.22478 (`arXiv:2607.22478v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Given a bounded or arbitrary open domain $\Omega \subset \mathbb{R}^d$, neuron parameters $\theta_i = (\omega_i, b_i) \in \mathbb{R}^d \times \mathbb{R}$ ($i = 1, \dots, n$) defining affine ridge functions $s_i(x) = \langle \omega_i, x \rangle + b_i$, and regularity order $k \ge d$, the paper constructs finite-dimensional spaces of $\mathrm{ReLU}^k$ neural differential $p$-forms
$$\mathcal{C}^p = \left\{ \sum_{i=1}^n \sigma_{k-p}(s_i)\,\alpha_i : \alpha_i \in \Lambda^p \right\}, \qquad 0 \le p \le d,$$
where $\sigma_r(t) = \max(0, t)^r$ (with $\sigma_0(t) = \mathbf{1}_{t \ge 0}$) and $\Lambda^p$ denotes constant-coefficient alternating $p$-forms on $\mathbb{R}^d$. The weak exterior derivative lowers the $\mathrm{ReLU}$ power by one and wedges with $ds_i$:
$$d\bigl(\sigma_{k-p}(s_i)\,\alpha\bigr) = (k - p)\,\sigma_{k-p-1}(s_i)\,ds_i \wedge \alpha,$$
yielding a finite-dimensional cochain subcomplex
$$0 \longrightarrow \mathcal{C}^0 \xrightarrow{\;d\;} \mathcal{C}^1 \xrightarrow{\;d\;} \cdots \xrightarrow{\;d\;} \mathcal{C}^d \longrightarrow 0.$$
When the terminal family $\{\sigma_{k-d}(s_i)\}_{i=1}^n$ is linearly independent on $\Omega$ (which holds in particular under the geometric nondegeneracy condition $\|\theta_i\| = 1$, $\theta_i \neq \pm \theta_j$ for $i \neq j$, and $\{s_i = 0\} \cap \Omega \neq \emptyset$), this complex is exact in every degree.

## Module Map & Paper Correspondence

| Lean Module | Paper Reference | Key Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2607_22478/Preliminaries.lean`](Papers/arxiv_2607_22478/Preliminaries.lean) | Section 2 | `neuronWeight`, `neuronBias`, `ridgeAffine`, `ridgeParam`, `shallowNetworkSet`, `shallowNetworkSubmodule`, `ridgeCovector`, `linearizedSpaceOn`, `linearizedSpaceAE`, `polySpaceOn`, `polySpaceAE`, `linearIndependent_neuronActivationAE_iff_on` |
| [`Papers/arxiv_2607_22478/WeakDeRham.lean`](Papers/arxiv_2607_22478/WeakDeRham.lean) | Section 3 | `HasWeakExtDerivOn`, `hasWeakExtDerivOn_extDeriv_of_locallyLipschitzOn`, `HasWeakExtDerivOn.hasWeakExtDerivOn_zero`, `AEEqForm`, `WeakExtDerivAE`, `weakDeRhamSubmodule`, `weakExtDerivLinear`, `weakDeRhamComplex` |
| [`Papers/arxiv_2607_22478/KoszulComplex.lean`](Papers/arxiv_2607_22478/KoszulComplex.lean) | Section 6, Lemma 6.1, eq. (6.1) | `covectorWedge`, `covectorWedgeLinear`, `koszul_homotopy_zero`, `koszul_homotopy_succ`, `koszulCochainComplex`, `koszulContractingHomotopy`, `koszulCochainComplex_exactAt`, `koszulCochainComplex_acyclic` |
| [`Papers/arxiv_2607_22478/EuclideanForms3D.lean`](Papers/arxiv_2607_22478/EuclideanForms3D.lean) | Sections 2 & 5 | `cross3D`, `zeroFormEquiv3D`, `oneFormEquiv3D`, `twoFormEquiv3D`, `threeFormEquiv3D`, `oneFormEquiv3D_covectorWedge_zero`, `twoFormEquiv3D_covectorWedge_one`, `threeFormEquiv3D_covectorWedge_two`, `cross3D_eq_zero_iff`, `inner_eq_zero_iff_mem_range_cross3D` |
| [`Papers/arxiv_2607_22478/LinearIndependence.lean`](Papers/arxiv_2607_22478/LinearIndependence.lean) | Section 4: Assumption 4.1 (and the remark on antipodal pairs), Lemma 4.3, Lemma 4.4 | `IsNondegenerateNeurons`, `IsNondegenerateNeurons.hyperplane_ne`, `IsNondegenerateNeurons.exists_mem_open_hyperplane_diff`, `posPow_add_neg_eq_pow`, `linearIndependent_neuronActivationAE_of_le`, `linearIndependent_neuronActivationOn_of_le`, `disjoint_linearizedSpaceOn_polySpaceOn`, `disjoint_linearizedSpaceAE_polySpaceAE`, `linearIndependent_neuronActivationAE_of_nondegenerate`, `exists_nondegenerateNeurons_unitBall_two` |
| [`Papers/arxiv_2607_22478/NeuralDeRhamComplex.lean`](Papers/arxiv_2607_22478/NeuralDeRhamComplex.lean) | Section 3: Proposition 3.1, eq. (3.5); Section 6: Theorem 6.2 | `ridgeFormOn`, `neuronFormAE`, `hasWeakExtDerivOn_ridgeFormOn_succ`, `weakExtDerivAE_neuronFormAE_succ`, `neuralFormSubmoduleAE`, `weakExtDerivLinear_mem_neuralFormSubmoduleAE`, `neuralExtDerivLinear`, `neuralDeRhamComplex`, `eq_zero_of_sum_neuronFormAE_eq_zero`, `ker_neuralExtDerivLinear_zero`, `range_neuralExtDerivLinear_eq_ker`, `surjective_neuralExtDerivLinear_pred`, `neuralDeRhamComplex_exactAt`, `neuralDeRhamComplex_acyclic`, `neuralDeRhamComplex_acyclic_of_nondegenerate` |
| [`Papers/arxiv_2607_22478/ThreeDimComplex.lean`](Papers/arxiv_2607_22478/ThreeDimComplex.lean) | Section 5: eqs. (5.1)–(5.3), Proposition 5.1 | `neural3DScalarSpace`, `neural3DVectorSpace`, `neural3DEquiv0`, `neural3DEquiv1`, `neural3DEquiv2`, `neural3DEquiv3`, `relu3DGrad`, `relu3DCurl`, `relu3DDiv`, `relu3DGrad_neuron`, `relu3DCurl_neuron`, `relu3DDiv_neuron`, `relu3DGrad_injective`, `range_relu3DGrad_eq_ker_relu3DCurl`, `range_relu3DCurl_eq_ker_relu3DDiv`, `relu3DDiv_surjective`, `relu3DComplex`, `relu3DComplex_acyclic`, `exists_nondegenerateNeurons_unitBall_three` |

## Scope & Verification

- **Axioms**: Every theorem in `Papers.arxiv_2607_22478` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Scope**: Formalizes all definitions, lemmas, propositions, and theorems in Sections 2–6 of `arXiv:2607.22478`. Sections 7 and 8 present numerical PDE discretization experiments and concluding remarks with no formal mathematical theorems.
