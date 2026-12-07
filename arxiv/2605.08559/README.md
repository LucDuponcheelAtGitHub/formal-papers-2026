# Structure-Preserving Reconstruction of Convex Lipschitz Functionals on Hilbert Spaces from Finite Samples

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, and main theorems of `arXiv:2605.08559`.

## Formalization Notes

**Source**: Anastasis Kratsios, *"Structure-Preserving Reconstruction of Convex Lipschitz Functionals on Hilbert Spaces from Finite Samples"*, `arXiv:2605.08559v1` (`Main.tex`, 2026).

---

### 1. Hidden-Layer vs. Affine-Layer Depth Convention in the Proof of Theorem 3.2

- **Source location**: `Main.tex` (`arXiv:2605.08559`), Section 5.2 (proof of Theorem 3.2), in relation to Section 2.2 (Definition 2.1) and Section 3 (Theorem 3.2).
- **Note**:
  In Definition 2.1 (Section 2.2), a fully connected `ReLU`-MLP $\Phi : \mathbb{R}^d \to \mathbb{R}^D$ of depth $L \in \mathbb{N}_+$ is defined iteratively by applying $L - 1$ `ReLU`-activated hidden affine maps ($j = 0, \dots, L - 2$) followed by one unactivated output affine map $\Phi(x) = \mathbf{A}^{(L-1)} x^{(L-1)} + b^{(L-1)}$. Under this indexing, $L = 1$ has zero hidden `ReLU` layers and defines a purely affine map $x \mapsto \mathbf{A}^{(0)} x + b^{(0)}$.

  In the proof of Theorem 3.2 (Section 5.2), the paper cites Lemma 5.11 of Petersen and Zech (*Mathematical Theory of Deep Learning*, `arXiv:2407.18384`, 2024) as asserting that for every $q \ge 2$ there exists a `ReLU`-MLP realizing the coordinatewise minimum (and maximum) of $q$ inputs with size at most $16 q$, width at most $3 q$, and depth at most $\lceil \log_2(q) \rceil$. In Petersen and Zech (2024), the depth invariant counts hidden `ReLU` layers (or equivalently equals $\lceil \log_2(q) \rceil + 1$ when counting total affine maps as in Definition 2.1). For $q = 2$, $\lceil \log_2(2) \rceil = 1$, and no single-affine-layer network ($L = 1$ in Definition 2.1) can realize $(x_1, x_2) \mapsto \max\{x_1, x_2\}$ or $(x_1, x_2) \mapsto \min\{x_1, x_2\}$ on $\mathbb{R}^2$, since both functions violate the affine parallelogram identity at $(0, 0)$, $(1, 0)$, $(0, 1)$, and $(1, 1)$.
- **Compiling Lean counterexamples**:
  In `Papers/arxiv_2605_08559/RepresentationCertificate.lean`:
  - `Papers.arxiv_2605_08559.not_exists_length_one_realize_max_two` proves that no `Φ : NeuralNetwork.ANN` with `Φ.inDim = 2`, `Φ.outDim = 1`, and `Φ.length = 1` realizes `x ↦ max (x 0) (x 1)` on `Fin 2 → ℝ`.
  - `Papers.arxiv_2605_08559.not_exists_length_one_realize_min_two` proves that no `Ψ : NeuralNetwork.ANN` with `Ψ.inDim = 2`, `Ψ.outDim = 1`, and `Ψ.length = 1` realizes `x ↦ min (x 0) (x 1)` on `Fin 2 → ℝ`.
- **Amended formal statement**:
  `Papers.arxiv_2605_08559.maxReluANN`, `Papers.arxiv_2605_08559.minReluANN`, `Papers.arxiv_2605_08559.exists_max_min_relu_mlp`, and `Papers.arxiv_2605_08559.relu_mlp_computation` construct explicit sparse binary-tree `ReLU`-MLPs for all $q \ge 1$ and record both complexity invariants simultaneously: hidden-layer count `ANN.hiddenLength ≤ Nat.clog 2 q` ($\lceil \log_2(q) \rceil$) and total affine-layer count `ANN.length ≤ Nat.clog 2 q + 1` ($\lceil \log_2(q) \rceil + 1$), together with hidden width `ANN.maxHiddenWidth ≤ 3 * q` and sparse nonzero parameter count `nnzCount ≤ 16 * q`.

## Source & Attribution

- **Title**: *Structure-Preserving Reconstruction of Convex Lipschitz Functionals on Hilbert Spaces from Finite Samples*
- **Author(s)**: Anastasis Kratsios
- **Copyright**: Copyright © 2026 Anastasis Kratsios (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.08559 (`arXiv:2605.08559`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalizable mathematical definitions, intermediate lemmas, quantitative complexity estimates, and main theorems of `arXiv:2605.08559` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom or external axioms:

- **Preliminaries and neural functional architectures (Section 2)**:
  - Euclidean operator norm $\|A\|_{2 \to 2}$ (`euclidOpNorm`), optimal Lipschitz constant $\mathrm{Lip}(f)$ (`optimalLip`), and sparse nonzero parameter count (`nnzCount`) on feedforward `ReLU`-MLPs (`NeuralNetwork.ANN`).
  - Scalar and vector parametric ReLU activations (`prelu`, `preluVec`), non-empty pairwise-disjoint pooling partitions (`IsLayerPartition`), and coordinatewise max-pooling layers (`maxPool`), together with monotonicity, convexity, and Euclidean $1$-Lipschitz contractivity.
  - Infinite-dimensional Convex Neural Functionals (`ConvexNeuralFunctional`, `IsCNF`, Definition 2.2) combining finite-dimensional Hilbert-space inner-product measurements with positive-weight PReLU–max chains (`PReLUMaxHiddenLayer`, `PReLUMaxChain`).
- **Primal-dual convexified Whitney–McShane extension and discretization (Section 5.1.1–5.1.2)**:
  - Closed-ball $\delta$-nets (`IsNet`) and the upper McShane extension $g_N(x) = \min_{1 \le n \le N}(\rho(\xi_n) + L \|x - \xi_n\|)$ (`upperMcShane`).
  - Lemma 5.1 (`convexification_finite_whitney_mcshane`): the Fenchel biconjugate $f_N = g_N^{\star\star}$ (`whitneyMcShaneExt`, defined via `TauCeti.fenchelConjugate (innerₗ H)`) is globally convex, globally $L$-Lipschitz, interpolates $f_N(\xi_n) = \rho(\xi_n)$ at every sample, and equals an attained minimum over the standard probability simplex $\Delta_N$ (`Convexity.StdSimplex ℝ (Fin N)`).
  - Lemma 5.2 (`whitneyMcShaneExt_eq_sSup_closedBall`): dual representation $f_N(x) = \sup_{\|p\| \le L} \bigl\{\langle p, x \rangle + \min_{1 \le n \le N}(\rho(\xi_n) - \langle p, \xi_n \rangle)\bigr\}$.
  - Lemma 5.3 (`exists_discretizedDual_approx`, `sSup_dualObjective_sub_discretizedDual_le`): finite-dimensional subspace projection and dual-ball $\eta$-net discretization (`discretizedDual`), preserving global convexity and $L$-Lipschitz regularity with uniform compact approximation.
- **Quantitative complexity bounds and structure-preserving reconstruction (Sections 3 & 5.1.3–5.1.4)**:
  - Internal open-ball covering numbers $N_\delta(C)$ (`IsOpenCoverNet`, `openCoveringNumber`) and effective linear dimension $d_C(\alpha)$ (`effectiveLinearDim`).
  - Lemma 5.4 (`finite_d_M_estimates`, `effectiveLinearDim_le_openCoveringNumber`, `exists_isNet_subspace_closedBall_card_le`): subspace dimension bound $d_C(\alpha) \le N_\alpha(C)$ and Euclidean Haar-volume packing/covering bound $M \le (1 + 2L/\eta)^d$ on $V_d \cap \overline{B}_H(0, L)$.
  - Theorem 5.1 (`reconstruction_full`, `exists_reconstruction_full`, `reconstruction_of_isNet`) and Theorem 3.1 (`reconstruction_from_finite_data`): explicit finite-sample reconstruction on real Hilbert spaces (valid without requiring ambient separability, since compactness of $C$ suffices) achieving $\sup_{\xi \in C} |\rho(\xi) - f_{\varepsilon, d}(\xi)| < \varepsilon$ with $N = N_{\varepsilon/(4L)}(C)$, $d = d_C(\varepsilon/(16L)) \le N_{\varepsilon/(16L)}(C)$, and $M \le (1 + 16LD/\varepsilon)^d$.
  - Infinite-dimensional Hilbert-space verification (`hilbertCubeL2_reconstruction_witness`): instantiates Theorem 5.1 on the infinite-dimensional Hilbert cube $\prod_{k=0}^\infty [0, (k+1)^{-1}] \subseteq \ell^2(\mathbb{N}; \mathbb{R})$ (`lp (fun _ : ℕ ↦ ℝ) 2`), which is not contained in any finite-dimensional subspace, for the convex $1$-Lipschitz norm functional $x \mapsto \|x\|$.
- **Sparse `ReLU`-MLP representability and CNF certification (Sections 3, 5.2 & 5.3)**:
  - Explicit sparse binary-tree `ReLU`-MLP constructions (`maxReluANN`, `minReluANN`, `exists_max_min_relu_mlp`) realizing exact coordinatewise `max` and `min` on $\mathbb{R}^q$ with `hiddenLength = Nat.clog 2 q` (`length = Nat.clog 2 q + 1`; see `## Formalization Notes`), `maxHiddenWidth ≤ 3 * q`, and `nnzCount ≤ 16 * q`.
  - Theorem 3.2 (`relu_mlp_computation`): finite-sample `< ε` representability by composed convex/concave `ReLU`-MLPs and uniform `< ε` approximation over $C$ when the sample inputs contain an $\varepsilon/(4L)$-net of $C$.
  - Lemma 5.5 (`PReLUMaxChain.convexOn_eval`, `PReLUMaxChain.monotone_eval`, `PReLUMaxChain.optimalLip_evalEuclid_le`) and Theorem 3.3 (`certificate_convex_lipschitz_and_computable`, `ConvexNeuralFunctional.convexOn_eval`, `ConvexNeuralFunctional.optimalLip_eval_le`, `isCNF_discretizedDual`, `isCNF_reluMLPReconstruction_max_min`): every admissible CNF is convex and Lipschitz with explicit constant $\|A^{(L-1)}\|_{2\to 2} \bigl(\prod_{\ell=0}^{L-2} \|A^{(\ell)}\|_{2\to 2}\bigr) \bigl(\sum_{m=1}^M \|p_m\|_H^2\bigr)^{1/2}$, and every finite-sample reconstruction functional from Theorem 3.2 is realized by an admissible depth-$2$ CNF.

Section 3.1 (*Does it Work? A Toy Numerical Validation*) reports illustrative synthetic gradient-descent experiments and contains no formal mathematical theorems.

## Module Mapping

| Source section / statement | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 2.1–2.2 (Notation, Deep Learning Models, Definitions 2.1–2.2), Section 5.3 (Lemma 5.5) | `Papers/arxiv_2605_08559/Defs.lean` | `euclidOpNorm`, `optimalLip`, `nnzCount`, `prelu`, `preluVec`, `IsLayerPartition`, `maxPool`, `PReLUMaxHiddenLayer`, `PReLUMaxChain`, `PReLUMaxChain.convexOn_eval`, `PReLUMaxChain.monotone_eval`, `PReLUMaxChain.optimalLip_evalEuclid_le`, `ConvexNeuralFunctional`, `IsCNF`, `coordMaxCNF₂` |
| Section 5.1.1–5.1.2 (Lemmas 5.1–5.3) | `Papers/arxiv_2605_08559/PrimalDual.lean` | `IsNet`, `upperMcShane`, `whitneyMcShaneExt`, `simplexPrimalObjective`, `convexification_finite_whitney_mcshane`, `dualObjective`, `whitneyMcShaneExt_eq_sSup_closedBall`, `discretizedDual`, `sSup_dualObjective_sub_discretizedDual_le`, `exists_discretizedDual_approx` |
| Section 3 (Setting 1, Theorem 3.1), Section 5.1.3–5.1.4 (Theorem 5.1, Lemma 5.4) | `Papers/arxiv_2605_08559/Reconstruction.lean` | `IsOpenCoverNet`, `openCoveringNumber`, `effectiveLinearDim`, `effectiveLinearDim_le_openCoveringNumber`, `exists_isNet_subspace_closedBall_card_le`, `finite_d_M_estimates`, `reconstruction_of_isNet`, `reconstruction_full`, `exists_reconstruction_full`, `reconstruction_from_finite_data`, `hilbertCubeL2`, `hilbertCubeL2_reconstruction_witness` |
| Section 3 (Theorems 3.2–3.3), Section 5.2–5.3 | `Papers/arxiv_2605_08559/RepresentationCertificate.lean` | `maxReluANN`, `minReluANN`, `exists_max_min_relu_mlp`, `not_exists_length_one_realize_max_two`, `not_exists_length_one_realize_min_two`, `reluMLPFormula`, `reluMLPReconstruction`, `relu_mlp_computation`, `ConvexNeuralFunctional.convexOn_eval`, `ConvexNeuralFunctional.optimalLip_eval_le`, `maxAffineCNF`, `isCNF_discretizedDual`, `isCNF_reluMLPReconstruction_max_min`, `certificate_convex_lipschitz_and_computable` |
| Paper umbrella | `Papers/arxiv_2605_08559.lean` | Re-exports all four modules above |
