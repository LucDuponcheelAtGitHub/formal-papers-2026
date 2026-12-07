# Every Feedforward Neural Network Definable in an o-Minimal Structure Has Finite Sample Complexity

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2605.07097v1` in `namespace Papers.arxiv_2605_07097`, verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Every Feedforward Neural Network Definable in an o-Minimal Structure Has Finite Sample Complexity*
- **Author(s)**: Anastasis Kratsios, Gregory Cousins, Haitz Sáez de Ocáriz Borde, Bum Jun Kim, Simone Brugiapaglia
- **Copyright**: Copyright © 2026 Anastasis Kratsios, Gregory Cousins, Haitz Sáez de Ocáriz Borde, Bum Jun Kim, Simone Brugiapaglia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.07097 (`arXiv:2605.07097v1`); arXiv stat.ML (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized target**: All compiled definitions, examples, remarks, lemmas, propositions, theorems, and corollaries in `00___arxiv.tex` (`arXiv:2605.07097v1`).
- **Refined boundary/regularity statements**: Three statements in `arXiv:2605.07097v1` (Proposition 4.13, Theorem B.5, and Lemma B.7) require sharp boundary or regularity conditions; for each, both a counterexample to the literal formulation and the repaired theorem are formalized and documented under `## Formalization Notes` below.

## Module Map

| Module | Paper Coverage (`arXiv:2605.07097v1`) |
| --- | --- |
| `Papers/arxiv-2605.07097.lean` | Root re-export of all paper modules |
| `Papers/arxiv-2605.07097/Defs.lean` | Section 2 & Appendix B.1: DAGs (`def:dag`), o-minimal structures (`def:o-minimal-structure`), definable maps (`def:definable-map`), gate dictionaries (`eq:layer_dict`), `𝔾`-neural networks (`defn:ANN`), Proposition 2.5 (`prop:key_insight`), Assumption 2.6 (`ass:bigass`), and partial-domain gate networks (Remark B.1) |
| `Papers/arxiv-2605.07097/DefsWitnesses.lean` | Unconditional non-degenerate joint witnesses for `DefinableGateDictionary ∧ IsGNeuralNetwork` and `DefinablePartialGateDictionary ∧ IsPartialGNeuralNetwork` |
| `Papers/arxiv-2605.07097/OMinimalVC.lean` | Appendix A.2 & B.2: uniform connected-component finiteness (Lemma B.2), uniform cell decomposition VC bounds (Lemma B.3), 1D refinement (Remark B.4), and the subgraph lifting trick for pseudo-dimension and fat-shattering dimension (Lemma B.6) |
| `Papers/arxiv-2605.07097/PfaffianAndActivations.lean` | Appendix A.1 & Section 4.1: Pfaffian chains and formats (`def:pfaffian_chain`, `defn:PfaffianFunctionFormat`), elementary Pfaffian functions (`ex:Pfaffians`), bounded-domain sine (`ex:bounded_sine_pfaffian`), polynomial maps (Proposition 4.1), linear/affine layers (Corollary 4.2), convolutional layers (Corollary 4.3), and residual/gated polynomial blocks (Corollary 4.4) |
| `Papers/arxiv-2605.07097/ModernActivations.lean` | Section 4.1 & Appendix B.3: coordinatewise activation composition, Proposition 4.5 (`prop:modern_activations_definable__compressed`), and Proposition B.11 parts `(i)`–`(x)` (`prop:modern_activations_definable`: sigmoid, tanh, softplus, piecewise-polynomial/ReLU/LeakyReLU/PReLU/ReLU^p/hard-threshold/hard-tanh/hard-sigmoid/finite-knot splines, ELU/SELU, GELU and `GELU_tanh`, Swish, SwiGLU, Softsign, Mish) |
| `Papers/arxiv-2605.07097/Layers.lean` | Section 4.1 & Appendix B.3: multivariate piecewise-affine gating (`Maxout` and `WTA`, Proposition 4.6), softmax (Proposition B.12), multi-head self-attention (Proposition 4.7), multi-head cross-attention (Corollary B.13), and sliding-window self-attention (Corollary B.14) |
| `Papers/arxiv-2605.07097/StructuredLayers.lean` | Section 4.1 & Appendix B.3: normalization layers (LayerNorm, GroupNorm, InstanceNorm, BatchNorm inference, RMSNorm; Proposition 4.8), embedding layers (Proposition 4.9), bounded Fourier positional encodings (Definition 4.10, Proposition 4.11, Remark B.15), pooling layers (Proposition 4.12), and deep equilibrium layers (Proposition 4.13, both unique-equilibrium and definable-Skolem forms, plus non-unique selection counterexample) |
| `Papers/arxiv-2605.07097/SymmetrizationBounds.lean` | Borel measurability of definable sets/maps and definable double-sample Rademacher symmetrization for i.i.d. probability laws |
| `Papers/arxiv-2605.07097/ClassificationGuarantees.lean` | Section 3 & Appendix B.2: binary classification sample complexity for definable families (Theorem B.5 repaired with `max K 1`, plus `K = 0` counterexample) and for `𝔾`-neural networks (Theorem 3.1) |
| `Papers/arxiv-2605.07097/RegressionGuarantees.lean` | Section 3 & Appendix B.2: covering-number Rademacher bounds for finite pseudo-dimension classes, repaired Lemma B.7 (+ `Pdim = 0`, `Pdim = 1`, and Vitali non-measurability counterexamples), Remark B.8 (`sin` Lipschitz loss yielding `Pdim = ∞`), definable regression generalization (Theorem B.10), and `𝔾`-neural network regression sample complexity (Theorem 3.2) |
| `Papers/arxiv-2605.07097/Architectures.lean` | Section 4.2: fixed-architecture MLP (Corollary 4.14) and Transformer (Corollary 4.15) definability in `ℝ_{an,exp}` and finite classification/regression sample complexity, plus concrete non-degenerate architectural witnesses |

## Shared Reusable Modules

One reusable background module was added to `PaperLib/` to support the formalization:

- `PaperLib/Analysis/AnalyticOMinimality/PfaffianChain.lean`: Khovanskii Pfaffian chains and functions of format `(q, D, d)` on open domains in `ℝ^n`, finite open connected-component decomposition of open definable sets, and Rolle-leaf definability in Pfaffian-closed o-minimal structures.

## Formalization Notes

Three statements in `00___arxiv.tex` (`arXiv:2605.07097v1`) require sharp boundary or regularity conditions; for each, both a formalized counterexample to the literal formulation (under standard Lean axioms) and the repaired theorem are proved in `namespace Papers.arxiv_2605_07097`:

1. **Proposition 4.13 (`prop:deq_layers_definable`, `00___arxiv.tex:889–914`, proof `L2947–2983`)**:
   - *Observation*: The statement assumes only that for every $x \in X$ there exists $z_x \in Z$ satisfying $z_x = F(x, z_x)$, and concludes that $\mathrm{DEQ}(x) := G(x, z_x)$ is definable, while the proof (`00___arxiv.tex:2958–2968`) uses uniqueness of each equilibrium fiber $\Gamma_x$. Without uniqueness (or a definable selector), an arbitrary equilibrium choice $x \mapsto z_x$ need not be definable.
   - *Counterexample*: `Papers.arxiv_2605_07097.deq_nonunique_counterexample` (`Papers/arxiv-2605.07097/StructuredLayers.lean`). For every o-minimal structure $\mathfrak{S}$ expanding $\mathbb{R}$, taking $X = Z = \mathbb{R}$, $F(x, z) = z$, $G(x, z) = z$, and $z_x = \sin(x)$ satisfies every literal hypothesis, yet $\mathrm{DEQ}(x) = \sin(x)$ is not definable in $\mathfrak{S}$.
   - *Repair*: Adding the uniqueness hypothesis from the proof gives definability of $\mathrm{DEQ}(x) = G(x, z_x)$ (`deq_layer_definable_of_unique`, `deq_layer_definable_of_unique_exp`); keeping only pointwise existence yields a definable equilibrium selector and definable map $\mathrm{DEQ}$ via o-minimal definable Skolem choice (`deq_layer_definable_exists_skolem`).

2. **Theorem B.5 (`thrm:class___generalized`, `00___arxiv.tex:1578–1625`)**:
   - *Observation*: Theorem B.5 sets $K := \mathrm{VCdim}(\mathcal{F}^\star) < \infty$ and requires $N \ge C \frac{K + \log(1/\delta)}{\varepsilon^2}$. When $K = 0$ (a singleton classifier family), as $\delta \to 1^-$ we have $C \frac{0 + \log(1/\delta)}{\varepsilon^2} < 1$, so $N = 1$ satisfies the threshold for every $C > 0$, even though one sample cannot estimate a $\mathrm{Bernoulli}(1/2)$ risk within $\varepsilon = 1/4$.
   - *Counterexample*: `Papers.arxiv_2605_07097.definable_binary_classification_counterexample_vcDim_zero` (`Papers/arxiv-2605.07097/ClassificationGuarantees.lean`). For every o-minimal structure $\mathcal{S}$ and every $C > 0$, $f(x, \theta) = 1$ on $\mathbb{R} \times \mathbb{R}$ gives $\mathrm{VCdim}(\mathcal{F}^\star) = 0$; under $\mathbb{P} = \tfrac{1}{2}\delta_{(0,0)} + \tfrac{1}{2}\delta_{(0,1)}$, $N = 1$, $\varepsilon = 1/4$, and $\delta = \max(1/2, \exp(-1/(32C))) \in (0, 1)$, the threshold holds while the empirical deviation equals $1/2 > \varepsilon$ deterministically.
   - *Repair*: Replacing $K$ by $\max(K, 1)$ repairs Theorem B.5 for all $K \in \mathbb{N}$ (`definable_binary_classification_generalized`). Theorem 3.1 (`thrm:class`) quantifies $\exists K > 0$ existentially and holds as stated (`gnn_binary_classification_sample_complexity`).

3. **Lemma B.7 (`lem:Pd_2_Gen`, `00___arxiv.tex:1713–1818`)**:
   - *Observation*: For Borel measurable families with $d := \mathrm{Pdim}(\mathcal{F}_\ell) < \infty$, the literal threshold $N \ge c_1 \frac{d \ln^2(d/\varepsilon) + \ln(1/\delta)}{\varepsilon^2}$ faces three boundary/measurability obstructions: (a) at $d = 0$, $d \ln^2(d/\varepsilon) = 0$ allows $N = 1$ as $\delta \to 1^-$ on a $\mathrm{Bernoulli}(1/2)$ target; (b) at $d = 1$ as $\varepsilon \to 1^-$, $\ln^2(1/\varepsilon) \to 0$ allows $N = 1$ for point indicators on $[0, 1]$ under Lebesgue measure; (c) without a measurability/permissibility hypothesis (such as countability or o-minimal definability), the uncountable supremum event need not be Borel or Lebesgue null-measurable.
   - *Counterexamples* (`Papers/arxiv-2605.07097/RegressionGuarantees.lean`): `Papers.arxiv_2605_07097.lem_Pd_2_Gen_counterexample_pdim_zero` ($d = 0$), `Papers.arxiv_2605_07097.lem_Pd_2_Gen_counterexample_pdim_one` ($d = 1$), and `Papers.arxiv_2605_07097.lem_Pd_2_Gen_counterexample_nonmeasurable` (point indicators indexed by a Vitali set $V \subseteq [0, 1)$).
   - *Repair*: Assuming $\mathcal{F}$ is countable (or jointly definable in an o-minimal structure, as in Theorem B.10) and replacing $d$ by $\max(d, 2)$ yields a valid bound for all $d \in \mathbb{N}$, $\varepsilon > 0$, and $\delta \in (0, 1]$ (`countable_pseudoDim_generalization_bound`). Theorem B.10 (`definable_regression_generalized`) and Theorem 3.2 (`gnn_regression_sample_complexity`) quantify $\exists K > 0$ existentially over definable families and hold as stated.

## Verification

Build and check the paper target from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2605_07097'
```
