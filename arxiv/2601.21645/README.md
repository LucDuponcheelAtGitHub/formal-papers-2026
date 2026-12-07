# Formalization of *Identifiable Equivariant Networks are Layerwise Equivariant* (`arXiv:2601.21645v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Identifiable Equivariant Networks are Layerwise Equivariant*
- **Author(s)**: Vahid Shahverdi, Giovanni Luca Marchetti, Georg Bökman, Kathlén Kohn
- **Copyright**: Copyright © 2026 Vahid Shahverdi, Giovanni Luca Marchetti, Georg Bökman, Kathlén Kohn (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.21645 (`arXiv:2601.21645v2`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, theorems, corollaries, examples, and proofs compiled in `Main_icml_camera_ready.tex` (`arXiv:2601.21645v2`).

- **Empirical & Prose Sections**: Section 6 (Illustrative Experiments, including quantitative `Table 1` filter-equivariance comparisons) and Appendix C (Experimental Details) describe CIFAR10 training experiments without formal mathematical theorems or lemmas; Section 7 contains conclusions and future-work discussion.
- **Sharp Repairs & Formalized Counterexamples**: Remark 4.2 (`i = L` endpoint factorization), the `L = 1` branch of Appendix A, Section 5.2 positional encodings (`HasEndpointAdjunction`, Eq. (5), replaced by `HasLayerwiseAdjunction`, Eq. (6), plus layer-0 nondegeneracy for positional-encoding invariance), and typographical slips in Section 5.1 and Appendix B (`smallDiagramLayer2_literal_counterexample`) are documented with standard-Lean-axioms counterexamples and sharp repairs in [Formalization Notes](#formalization-notes).

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** Section 5.1's weak identifiability conjecture (Conjecture 5.1) is represented as an explicit predicate `Papers.arxiv_2601_21645.MLPWeakIdentifiabilityConjecture` (`Prop`) passed as an explicit binder `(hconj : MLPWeakIdentifiabilityConjecture σ)` to `Papers.arxiv_2601_21645.mlp_equivariant_corollary_of_conjecture`.

## Module Map

| Module | Paper Section | Key Declarations |
| :--- | :--- | :--- |
| `Papers.arxiv_2601_21645` ([`Papers/arxiv_2601_21645.lean`](Papers/arxiv_2601_21645/)) | Umbrella export | Re-exports all six paper modules |
| [`Defs.lean`](Papers/arxiv_2601_21645/Defs.lean) | Section 3 (Formalism) | `DeepModel`, `Submodel`, `LatentSymmetry`, `LatentSymmetry.toPermHom`, `SymmSubmodel`, `IsIdentifiable`, `IsWeaklyIdentifiable`, `IsWeaklyIdentifiableIn`, `IsEquivariant`, `IsLayerEquivariant`, `HasEndpointAdjunction`, `HasLayerwiseAdjunction` |
| [`MainTheorem.lean`](Papers/arxiv_2601_21645/MainTheorem.lean) | Section 4, Appendix A (Theorem 4.1, Remarks 4.2–4.3, Proof of Theorem 4.1) | `mainTheorem_generalized`, `mainTheorem_hom`, `mainTheorem`, `mainTheorem_of_identifiable`, `remark_hom_last_layer_counterexample`, `generalized_adjunction_nonvacuous`, `deepSetsLinearModel`, `deepSets_perm_hasLayerwiseAdjunction`, `deepSets_scale_not_hasLayerwiseAdjunction` |
| [`MLP.lean`](Papers/arxiv_2601_21645/MLP.lean) | Section 5.1 (MLPs, Conjecture 5.1, Corollary 5.3) | `mlpModel`, `mlpToANN`, `mlpModel_eval_eq_annRealize`, `mlpLatentSymmetry`, `mlpSubmodelOfRectangularIntertwiner`, `mlpSubmodelOfRowMonomial`, `mlpSymmSubmodelOfCoordInjection`, `mlp_hasEndpointAdjunction`, `MLPWeakIdentifiabilityConjecture`, `mlp_equivariant_corollary_of_conjecture`, `mlp_nonvacuous_identifiable`, `mlpBypassParam`, `mlp_bypass_identity`, `mlp_relu_bypass_not_identifiable` |
| [`MHA.lean`](Papers/arxiv_2601_21645/MHA.lean) | Section 5.2 (Multi-Head Attention, Remark 4.3) | `MHAWeights`, `mhaProject`, `mhaLayerMap`, `mhaModel`, `mhaWreathAction`, `mhaLatentSymmetry`, `mha_hasEndpointAdjunction`, `mha_tokenPerm_hasLayerwiseAdjunction`, `mha_endpoint_nonvacuous`, `mha_tokenPerm_nonvacuous` |
| [`MHAPosEnc.lean`](Papers/arxiv_2601_21645/MHAPosEnc.lean) | Section 5.2 positional encodings | `mhaPosEncModel`, `mhaPosEnc_hasLayerwiseAdjunction`, `mhaPosEnc_layer_equivariant_of_identifiable`, `mhaPosEnc_not_hasEndpointAdjunction`, `mhaPosEnc_posEnc_equivariant_of_identifiable`, `mhaPosEnc_posEnc_equivariant_of_depth_one`, `mhaPosEnc_posEnc_not_equivariant_of_degenerate`, `mhaPosEnc_posEnc_nonvacuous` |
| [`SmallExample.lean`](Papers/arxiv_2601_21645/SmallExample.lean) | Appendix B (Small Example, layer-1 diagram, Eq. (21)) | `shallowBiasFreeMLP`, `smallTheta0_equivariant`, `smallTheta0_layer0_not_equivariant`, `smallTheta0_not_identifiable`, `smallTheta0_not_weaklyIdentifiableIn`, `smallExampleSymmSubmodel`, `smallDiagramLayer1_comm`, `smallDiagramLayer2_comm`, `smallDiagramLayer2_literal_counterexample`, `smallThetaTildePrime0_identifiable`, `smallThetaPrime0_weaklyIdentifiable`, `smallThetaPrime0_layerwise_equivariant` |
| [`../../PaperLib/NumericalAnalysis/NeuralNetwork/Intertwiner.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/NeuralNetwork/Intertwiner.lean) | Reusable intertwiner groups (Eq. (8)) | `NeuralNetwork.intertwinerSubgroup`, `NeuralNetwork.IsRectangularIntertwiner`, coordinate-permutation/monomial/ReLU inclusions, `intertwinerSubgroup_quadAddId_eq_permutationGroup` |

## Upstream Carriers Used

- `PaperLib.NumericalAnalysis.NeuralNetwork.Defs` (`NeuralNetwork.AffineLayer`, `NeuralNetwork.ANNChain`, `NeuralNetwork.ANN`, `NeuralNetwork.multidimAct`)
- `PaperLib.NumericalAnalysis.NeuralNetwork.Intertwiner` (`NeuralNetwork.intertwinerSubgroup`, `NeuralNetwork.IsRectangularIntertwiner`, `NeuralNetwork.intertwinerSubgroup_quadAddId_eq_permutationGroup`)
- `TauCeti.LinearAlgebra.Monomial` (`TauCeti.monomialEquiv`, `TauCeti.monomialGroup`, `TauCeti.permutationGroup`)
- `TauCeti.GroupTheory.Perm.WreathProduct.Basic` (`TauCeti.WreathProduct`, `TauCeti.WreathProduct.product_smul`)
- `PaperLib.InformationTheory.Softmax.Basic` (`InformationTheory.softmax`, `InformationTheory.softmax_comp_equiv`)
- `Mathlib.RepresentationTheory.Basic` (`Representation`) and `Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs` (`Matrix.GeneralLinearGroup`)

## Formalization Notes

All notes below refer to the compiled source `Main_icml_camera_ready.tex` (`arXiv:2601.21645v2`).

### Statement Discrepancies and Sharp Repairs

1. **Remark 4.2 (`Main_icml_camera_ready.tex:404-406`, `arXiv:2601.21645v2`) — Endpoint factorization at `i = L`**:
   - *Source statement*: Remark 4.2 writes that for $i = 1, \ldots, L$, the group action by $G$ on $V_i$ is induced by a group homomorphism $G \to K_i$.
   - *Discrepancy*: Section 3.2 (`Main_icml_camera_ready.tex:329`) specifies that $K_0$ and $K_L$ are the trivial group, whereas Section 3.3 (`Main_icml_camera_ready.tex:368`) equips $V_L$ with a given output $G$-action (`actOut`). Whenever `actOut` is nontrivial, no homomorphism $G \to K_L$ can induce `actOut`.
   - *Formalized counterexample & repair*: Under standard Lean axioms only, `Papers.arxiv_2601_21645.remark_hom_last_layer_counterexample` constructs an explicit depth-2 identifiable `Equiv.Perm Bool`-equivariant model satisfying `HasEndpointAdjunction` whose output action fails to factor through `K_L`. The sharp statement `Papers.arxiv_2601_21645.mainTheorem_hom` establishes homomorphism factorization $G \to^* K_i$ for all intermediate layers $i = 1, \ldots, L - 1$, while retaining `actOut` at the output endpoint $i = L$ (equivalently, `Papers.arxiv_2601_21645.mainTheorem_generalized` gives combined actions `g •_base (ρ_i(g) •_K _)` for all $i$).

2. **Appendix A (`Main_icml_camera_ready.tex:1803-1815`, `arXiv:2601.21645v2`) — Depth `L = 1` case collapse**:
   - *Source statement*: The shifted parameter tuple $\widetilde{\theta}'_i$ in Appendix A writes separate cases for $i = 1, L$ versus $i \neq 1, L$ and proceeds to verify equivariance across $i = 1, \ldots, L - 1$.
   - *Discrepancy & repair*: When $L = 1$, layer $1$ coincides with layer $L$, leaving no intermediate latent spaces $V_1, \ldots, V_{L-1}$. In `Papers.arxiv_2601_21645.mainTheorem_hom` and `mainTheorem`, the $L = 1$ branch is proved directly from end-to-end $G$-equivariance without invoking parameter shifting, while the $L \ge 2$ branch applies the generalized adjunction proof.

3. **Section 5.2 (`Main_icml_camera_ready.tex:731-732`, `arXiv:2601.21645v2`) — Positional encodings, Eq. (5), and positional-encoding equivariance**:
   - *Source statement*: Section 5.2 writes: *"With positional encodings, the standard adjunction property (5) holds so that equivariance under $G\subseteq S_n$ of an identifiable model implies equivariance of the positional encodings by our main result."*
   - *Discrepancy*: Adding an absolute positional encoding $P \in \mathbb{R}^{n \times d_0}$ at the input of layer 1 yields $f_1(g \cdot x; \theta_1, P) = g \cdot f_1(x; \theta_1, g^{-1} \cdot P)$ (`mhaLayerMap_tokenPerm`), which retains an outer token-permutation action on $V_1$ rather than matching Eq. (5). Under standard Lean axioms only, `Papers.arxiv_2601_21645.mhaPosEnc_not_hasEndpointAdjunction` disproves `HasEndpointAdjunction` for `mhaPosEncModel` under `G = Equiv.Perm (Fin 2)` for every depth $L \ge 1$ ($n = 2$, $d_i = 1$, $h_i = 1$). Furthermore, bare `IsIdentifiable` and `IsEquivariant` do not force $g \cdot P = P$ without layer-0 nondegeneracy, as shown by `Papers.arxiv_2601_21645.mhaPosEnc_posEnc_not_equivariant_of_degenerate` ($L = 1$, $W_O^1 = 0$).
   - *Formalized repair*: `Papers.arxiv_2601_21645.mhaPosEnc_hasLayerwiseAdjunction` establishes generalized layerwise adjunction Eq. (6) (`HasLayerwiseAdjunction`) via $g \cdot (\theta_1, P) = (\theta_1, g \cdot P)$ and trivial actions on higher layers, and `Papers.arxiv_2601_21645.mhaPosEnc_layer_equivariant_of_identifiable` derives layerwise equivariance. Under layer-0 shift separation modulo $K_1$, `Papers.arxiv_2601_21645.mhaPosEnc_posEnc_equivariant_of_identifiable` (and `mhaPosEnc_posEnc_equivariant_of_depth_one` for $L = 1$) proves $g \cdot P = P$ for all $g \in G$, witnessed non-vacuously by `Papers.arxiv_2601_21645.mhaPosEnc_posEnc_nonvacuous`.

### Minor Typographical Notes

- **Section 5.1 (`Main_icml_camera_ready.tex:481`, `arXiv:2601.21645v2`)**: The rectangular intertwiner condition writes $A_i \sigma(y) = \sigma(B_i y)$ "for every $y \in \mathbb{R}^{d_i}$"; the domain of $A_i, B_i \colon \mathbb{R}^{\tilde{d}_i} \to \mathbb{R}^{d_i}$ is $\mathbb{R}^{\tilde{d}_i}$ (formalized accurately in `Papers.arxiv_2601_21645.mlpSubmodelOfRectangularIntertwiner`).
- **Appendix B (Eq. (21), `Main_icml_camera_ready.tex:1965,1974`, `arXiv:2601.21645v2`)**: The output nodes of the layer-2 diagram display $-2\sigma(z_1)$, whereas the second layer $f_2$ of the shallow MLP is linear and evaluates to $-2 z_1$ (since $\sigma$ is applied in layer 1 per line 1916; formalized in `Papers.arxiv_2601_21645.smallDiagramLayer2_comm`, with the literal $-2\sigma(z_1)$ equality refuted for $\sigma(t) = t + t^2$ at $z = [1, 0]^\top$ under standard Lean axioms in `Papers.arxiv_2601_21645.smallDiagramLayer2_literal_counterexample`).
