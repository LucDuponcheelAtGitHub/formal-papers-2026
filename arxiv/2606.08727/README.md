# Compositional Approximation Can Strictly Outperform Superpositional Approximation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dennis Elbrächter and Philipp Petersen, *Compositional Approximation Can Strictly Outperform Superpositional Approximation* (`arXiv:2606.08727v1`).

## Formalization Notes

The notes below record minor mathematical adjustments between the compiled source `arxiv_version.tex` (`arXiv:2606.08727v1`) and the formalized statements.

### 1. ReLU Linear-Combination Bounds (Lemma B.2, Appendix B)

#### Compiled Statement in `arXiv:2606.08727v1`

Lemma B.2 (Appendix B) states that for $n, d, d', L \in \mathbb{N}$, scalars $a_1, \dots, a_n \in \mathbb{R}$, and networks $\Phi_1, \dots, \Phi_n \in \mathcal{N}_{d, d'}$ with $\mathcal{L}(\Phi_i) \le L$, there exists $\Psi \in \mathcal{N}_{d, d'}$ with $\mathcal{L}(\Psi) = L$, $\mathcal{R}_\rho(\Psi) = \sum_{i=1}^n a_i \mathcal{R}_\rho(\Phi_i)$,
$$\mathcal{M}(\Psi) \le 2 \sum_{i=1}^n \bigl(\mathcal{M}(\Phi_i) + \mathcal{L}(\Phi_i)\bigr), \qquad \mathcal{B}(\Psi) \le \max_{i \in [n]} \bigl(|a_i| \max\{1, \mathcal{B}(\Phi_i)\}\bigr).$$

#### Counterexamples (`Papers/arxiv_2606_08727/Errata.lean`)

Three aspects of the stated bounds fail as written:

1. **Connectivity dependence on $d'$ and $L - \mathcal{L}(\Phi_i)$** (`nn_lincomb_connectivity_counterexample`):
   Padding a network $\Phi$ of depth $\mathcal{L}(\Phi) < L$ to depth $L$ via the identity requires $2 d' (L - \mathcal{L}(\Phi))$ nonzero entries across the intermediate padding layers, which can exceed $2(\mathcal{M}(\Phi) + \mathcal{L}(\Phi))$ when $d'$ or $L - \mathcal{L}(\Phi)$ is large. Concretely, for $n = 1$, $d = d' = 1$, $L = 10$, $a_1 = 1$, and $\Phi_1 = \mathrm{idNet}\ 1$ ($\mathcal{L}(\Phi_1) = 1$, $\mathcal{M}(\Phi_1) = 1$), any depth-$10$ network $\Psi$ realizing $\mathrm{id}$ has no all-zero layer (`realize_const_of_exists_zero_layer`), hence $\mathcal{M}(\Psi) \ge 10 > 4 = 2(1 + 1)$.
2. **Depth-$1$ output bias summation** (`nn_lincomb_weightBound_depthOne_counterexample`):
   When $L = 1$, a depth-$1$ network has no hidden ReLU layer, so summing $n$ networks adds their output weights/biases directly rather than taking a maximum. For $n = 2$, $d = d' = 1$, $L = 1$, $a_1 = a_2 = 1$, and $\Phi_1 = \Phi_2 = \mathrm{idNet}\ 1$, any depth-$1$ network $\Psi$ realizing $x \mapsto 2x$ satisfies $\mathcal{B}(\Psi) \ge 2 > 1 = \max_{i \in \{1, 2\}} (1 \cdot \max\{1, 1\})$.
3. **Rescaling when $|a_i| < 1$ and $\mathcal{B}(\Phi_i) > 1$** (`nn_lincomb_joint_counterexample`):
   When $L \ge 2$, scaling the output layer of $\Phi_i$ by $a_i$ preserves inner-layer weights of magnitude $\mathcal{B}(\Phi_i) > 1$; if $|a_i| < 1$, the factor $|a_i| \max\{1, \mathcal{B}(\Phi_i)\}$ can fall strictly below $\mathcal{B}(\Phi_i)$ while still requiring inner-layer weights of magnitude $\mathcal{B}(\Phi_i)$ to represent sharp transitions. Concretely, for $n = 1$, $L = 2$, $a_1 = 1/10$, and $\Phi_1 = \mathrm{sharpReLUNet}$ (realizing $x \mapsto 10 \max\{0, 10x - 10\}$ with $\mathcal{L}(\Phi_1) = 2$, $\mathcal{M}(\Phi_1) = 3$, $\mathcal{B}(\Phi_1) = 10$), no depth-$2$ ReLU network $\Psi$ realizing $x \mapsto \max\{0, 10x - 10\}$ satisfies both $\mathcal{M}(\Psi) \le 10$ and $\mathcal{B}(\Psi) \le 1$.

#### Adjusted formulation (`Papers/arxiv_2606_08727/NeuralNetLinComb.lean`)

Theorem `exists_reluLinComb` proves the corrected bounds for any $L \ge 1$:
$$\mathcal{M}(\Psi) \le \sum_{i=1}^n \bigl(2 \mathcal{M}(\Phi_i) + 8 d' (L - \mathcal{L}(\Phi_i))\bigr),$$
$$\mathcal{B}(\Psi) \le \max\Bigl(\max\bigl(\{1\} \cup \{\max\{1, |a_i|\} \max\{1, \mathcal{B}(\Phi_i)\} : i \in [n]\}\bigr),\ \sum_{i=1}^n |a_i| \max\{1, \mathcal{B}(\Phi_i)\}\Bigr).$$
All downstream applications in `ExcessiveOrthogonality.lean` (`nnApproxRateFun_excessiveOrthClass_ge`) absorb these polynomial factors into $\pi' \in \mathcal{P}_+$ without affecting any asymptotic rates.

### 2. Log-Domain Singularity at $k = 1$ in Lemma A.1 (Appendix A)

#### Compiled Statement in `arXiv:2606.08727v1`

Lemma A.1 (Appendix A) states the logarithmic bounds $\delta_k \in (c_1 \log(k)^{-b}, c_2 \log(k)^{-b})$, $s_k \in [1, c_3 \log(k)^a)$, and $\mathcal{M}(\psi_{\varepsilon, k}) \le c \varepsilon^{-q} \log(k)^p$ for all $k \in \mathbb{N} = \{1, 2, \dots\}$. At $k = 1$, $\log(1) = 0$, which makes the interval $[1, c_3 \log(1)^a) = [1, 0)$ empty, renders $\log(1)^{-b}$ singular, and forces the connectivity bound at $k = 1$ to vanish.

#### Adjusted formulation (`Papers/arxiv_2606_08727/ExcessiveOrthogonality.lean`)

In `superApproxRate_excessiveOrthClass_eq_bot` and `nnApproxRateFun_excessiveOrthClass_ge`, the $\log(k)$ bounds on $\delta_k$, $s_k$, and $\mathcal{M}(\psi_{\varepsilon, k})$ are restricted to $k \ge 2$, and the $k = 1$ term is separated via an explicit non-singular approximation hypothesis (`happrox1`) without the $\log(1)^p$ factor (the unused monotonicity assumption on $s_k$ is also omitted). Both conclusions—$\gamma^{\mathrm{super}}(\mathcal{C}_{s, \delta}) = -\infty$ and $\gamma^{\mathcal{N}}_\rho(\mathcal{C}_{s, \delta}) \ge \frac{b - a}{a + p + q b}$—hold unchanged.

## Source & Attribution

- **Title**: *Compositional Approximation Can Strictly Outperform Superpositional Approximation*
- **Author(s)**: Dennis Elbrächter, Philipp Petersen
- **Copyright**: Copyright © 2026 Dennis Elbrächter, Philipp Petersen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.08727 (`arXiv:2606.08727v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every definition, lemma, proposition, and theorem in `arxiv_version.tex` (`arXiv:2606.08727v1`, Sections 2–4 and Appendices A–B) is formalized in `namespace Papers.arxiv_2606_08727`.
- All proofs are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.
- Lemma B.2 (Appendix B) has minor bound-constant discrepancies in the preprint statement, and Lemma A.1 (Appendix A) has a $\log(1) = 0$ domain singularity at $k = 1$; see `## Formalization Notes` for the exact counterexamples (`Errata.lean`), the corrected linear-combination theorem (`exists_reluLinComb` in `NeuralNetLinComb.lean`), and the $k = 1$ / $k \ge 2$ separation (`ExcessiveOrthogonality.lean`).

## Module Map

- [`Papers/arxiv_2606_08727.lean`](Papers/arxiv_2606_08727/): Root umbrella importing all submodules.
- [`Defs.lean`](Papers/arxiv_2606_08727/Defs.lean): Nonnegative-coefficient polynomials (`IsNonnegPoly`), worst-case approximation error and rates (`schemeError`, `approxRate`), superpositional approximation (`superApproxScheme`, `superApproxRate`), optimal covering-number rates (`optimalApproxRate`), `c`-Riesz dictionaries (`IsRieszDictionary`, `rieszApproxRate`), and `(μ, ν)`-SPOONs (`IsSpoon`, `spoonUnion`).
- [`ReachBound.lean`](Papers/arxiv_2606_08727/ReachBound.lean): Almost-orthogonal reachability (`exists_abs_inner_le_of_almostOrthogonal`, `card_filter_abs_inner_gt_lt`), Riesz coefficient lower bound (`exists_abs_inner_ge_sqrt_div_of_riesz`), and orthogonal subspace distance bound (`exists_infDist_ge_of_orthogonal`).
- [`CombinatorialSpoon.lean`](Papers/arxiv_2606_08727/CombinatorialSpoon.lean): Greedy pairwise-unrelated extraction (`exists_subset_pairwise_not_rel`), almost-disjoint uniform set packing (`exists_packing_subset_Q`), and disjoint-coordinate tuple extraction (`exists_disjoint_coord_tuple_family`).
- [`MainTheorem.lean`](Papers/arxiv_2606_08727/MainTheorem.lean): Main Riesz approximation rate upper bound for `(μ, ν)`-SPOONs (`rieszApproxRate_le_of_isSpoon`, Theorem 3.4).
- [`HatConstruction.lean`](Papers/arxiv_2606_08727/HatConstruction.lean): Sawtooth hat function (`hatFn`), Kronecker-scaled multi-hat functions (`multiHatFn`), compositional hat functions (`composedHatFn`), $L^2([0, 1])$ embedding (`composedHatLp`), exact Gram formulas (`inner_composedHatLp`, `norm_composedHatLp`, `normalizedInner_composedHatLp`), and injectivity (`composedHatLp_injective`).
- [`NeuralNets.lean`](Papers/arxiv_2606_08727/NeuralNets.lean): Feedforward neural networks (`NeuralNet`, bridged to `TauCeti.Neuromanifold.MLPSpec`), neural network approximation schemes and rates (`nnApproxSchemeFun`, `nnApproxRateFun`, `nnApproxScheme1D`, `nnApproxRate1D`), elementary networks (`zeroNet`, `idNet`, `reluScale`), and ReLU network composition (`reluComp`, Lemma B.1).
- [`NeuralNetOps.lean`](Papers/arxiv_2606_08727/NeuralNetOps.lean): Explicit ReLU realizations of multi-hat and compositional hat functions (`multiHatNet`, `composedHatNet`) and depth-preserving identity padding (`reluIdNet`, `padToDepth`).
- [`NeuralNetLinComb.lean`](Papers/arxiv_2606_08727/NeuralNetLinComb.lean): Parallel network summation (`parallelNet`, `parallelAddSameDepth`) and the corrected ReLU linear-combination theorem (`exists_reluLinComb`).
- [`ToySpoon.lean`](Papers/arxiv_2606_08727/ToySpoon.lean): Large almost-orthogonal compositional hat sets (`exists_almostOrthogonal_hatSet`, Lemma 4.4), the toy SPOON family $V(k, \alpha, \beta, \mu)$ (`toySpoonFamily`, `isSpoon_toySpoonFamily`), compositional vs. Riesz rate separation (`nnApproxRate1D_toySpoonFamily_ge`, `rieszApproxRate_toySpoonFamily_le`, Proposition 4.6), the $\mu = \sqrt{k}$ limit, and the $1/2$ Riesz rate cap on $\mathcal{C}_{\rho,\gamma}$ (`rieszApproxRate_compositionalRateClass_le`).
- [`ExcessiveOrthogonality.lean`](Papers/arxiv_2606_08727/ExcessiveOrthogonality.lean): Excessive orthogonality class $\mathcal{C}_{s,\delta}$ (`excessiveOrthClass`), superpositional rate collapse to $-\infty$ (`superApproxRate_excessiveOrthClass_eq_bot`, Lemma A.1), and positive ReLU approximation rate lower bound (`nnApproxRateFun_excessiveOrthClass_ge`, Lemma A.1).
- [`Errata.lean`](Papers/arxiv_2606_08727/Errata.lean): Counterexamples witnessing the statement discrepancies in Lemma B.2 (Appendix B) (`nn_lincomb_connectivity_counterexample`, `nn_lincomb_weightBound_depthOne_counterexample`, `nn_lincomb_joint_counterexample`).
