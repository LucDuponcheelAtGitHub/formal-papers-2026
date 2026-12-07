# Formalization of `arXiv:2608.18048v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`) formalization of **An Approximate Cauchy-Schwarz Inequality and Improved Bounds for Sherali-Adams Refutation of Semirandom CSPs** by Pravesh K. Kothari and Andrew D. Lin (`arXiv:2608.18048v1`, RANDOM 2026), proved under **standard Lean axioms** with zero `sorry`s, zero `admit`s, and zero megatheorems.

## Source & Attribution

- **Title**: *An Approximate Cauchy-Schwarz Inequality and Improved Bounds for Sherali-Adams Refutation of Semirandom CSPs*
- **Author(s)**: Pravesh K. Kothari, Andrew D. Lin
- **Copyright**: Copyright © 2026 Pravesh K. Kothari, Andrew D. Lin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.18048 (`arXiv:2608.18048v1`); RANDOM 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live inside `namespace Papers.arxiv_2608_18048`.

| Module | Contents & Source Correspondence |
| :--- | :--- |
| `ApproxCauchySchwarz.lean` | $R$-local Sherali–Adams pseudo-distributions (**Definition 1.1**), marginal characterization, Walsh–Fourier moment gluing, pushforward lemma, and **Theorem 1.3 / 2.1** (`approx_cauchy_schwarz`, `approx_cauchy_schwarz_asymmetric`). Built on `CslibFrontier.Foundations.BooleanAnalysis.{Fourier,Degree}`. |
| `MatchingLowerBound.lean` | Symmetric permutation-invariant local distribution construction and **Theorem 1.2 / 2.2** (`sa_matching_lower_bound`, `sa_cannot_satisfy_cauchy_schwarz_exactly`, `no_multiplicative_approx_cauchy_schwarz`, `sa_approx_cs_tight_sandwich`). |
| `XORInstances.lean` | Clause tuples, parity sets, XOR value polynomials, random (`IsRandomKXOR`) and semirandom (`IsSemirandomKXOR`) probability models, peeling (`exists_peel_keep_le`), degree/walk matrices, spectral radius bounds, and even-power trace identities. |
| `KikuchiMatrices.lean` | Random Kikuchi matrix $A(\psi)$, regular slice partitions (`RegularPartition`, `exists_regularPartition`), partitioned Kikuchi matrix $A'_P(\psi)$, induced $2$-XOR instances (`InducedTwoXOR`, `evenInducedTwoXOR`), and spectral certificates. |
| `OS19Refutation.lean` | Full first-principles proof of **Fact A.3** (`os19_two_xor_refutation`) via random walks on signed multigraphs and local Sherali–Adams moment inequalities. |
| `OS19Counterexample.lean` | Sharp threshold counterexample for the unscaled $\eta > \rho$ hypothesis in **Fact A.3 / Lemma 3.9** (`exists_counterexample_os19_unscaled_threshold`). |
| `OS19TensorRefutation.lean` | **Lemma 3.9** (`os19_tensor_quadForm_refutation_allow_zero_rows`) lifting $2$-XOR refutation to $t$-tensor quadratic forms $(x^{\odot t})^\top A x^{\odot t}$ and zero-padded submatrices. |
| `SpectralRefutation.lean` | **Lemma 3.10** (`random_xor_refutation_of_certificate`), **Lemma 4.7** (`semirandom_odd_xor_refutation_of_certificate`), **Lemma 4.10** (`induced_two_xor_to_orig`), **Lemma 4.11** (`refute_of_induced_spectral_certificate`), and explicit $n$-independent locality bounds (`os19PosLocality_le_const_of_int`). |
| `FunctionalEntropy.lean` | Functional entropy inequalities and tensorization on `TauCeti.MeasureTheory.Integral.Entropy`. |
| `ReadKChernoff.lean` | Full first-principles proof of **Fact A.4** (`readK_chernoff_sum_le_of_mean_ge_onProbSpace`, read-$K$ Chernoff bound of `[GLSS15]`) and Rademacher anti-concentration helpers. |
| `TraceMethod.lean` | Closed-walk Rademacher expected-trace bounds for single-clause $2$-XOR (`expected_trace_bound_single_half`, `expected_trace_bound_single`) and 3-class pair-clause Kikuchi matrices (`expected_trace_bound_pair`). |
| `SemirandomPruning.lean` | **Lemma 4.13** (`exists_semirandom_pruned_submatrix`) via read-$K$ Chernoff and entrywise Hoeffding bounds. |
| `SemirandomKikuchiCert.lean` | **Lemma 4.8** (`exists_semirandom_spectral_certificate_whp` and sharp $\delta / 4$ variant `exists_semirandom_spectral_certificate_whp_quarter`). |
| `InducedCertificates.lean` | **Lemma 4.12** (`exists_induced_spectral_certificate_whp_of_no_double_edges` and general opposing-pair form `exists_induced_spectral_certificate_whp`). |
| `SemirandomPartition.lean` | Greedy hypergraph peeling (`exists_peel_family`) and injective, double-edge-free odd-$k$ induced $2$-XOR constructions (`oddLeftInducedTwoXOR`, `oddRightInducedTwoXOR`, `oddPairInducedTwoXOR`). |
| `SemirandomRefutation.lean` | **Theorem 4.2** (`semirandom_xor_refutation_whp`) for all $k \ge 2$ via even halving and odd-$k$ greedy hypergraph decomposition, plus the compiling $k = 1$ counterexample (`exists_counterexample_semirandom_k_eq_one`). |
| `RandomCertHelpers.lean` | Multiplicative Chernoff bounds, adapted slice-peeling Chernoff bound, and exact `Measure.pi` conditioning decomposition for `IsRandomKXOR`. |
| `RandomSpecNorm.lean` | **Fact A.1** (`random_kikuchi_spectral_norm_whp`, `[AOW15, Lemma A.5]`) proved via `expected_trace_bound_pair` conditioned on $\mathcal{H}$. |
| `RandomCertificates.lean` | **Proposition A.2** (`random_kikuchi_minRowL1Norm_whp`) and **Lemma 3.7** (`exists_random_spectral_certificate_whp`). |
| `RandomRefutation.lean` | **Theorem 3.4** (`random_xor_refutation_whp`), **Theorem 1.5** (`sherali_adams_refutation_random_and_semirandom`), and joint non-vacuity witnesses (`nonvacuity_random_and_semirandom_models`). |

## Formalization Notes

Three minor source discrepancies in `main.tex` (`arXiv:2608.18048v1`) were identified during formalization and repaired cleanly under **standard Lean axioms**:

1. **Threshold scaling in Lemma 3.9 / Fact A.3 (`main.tex:462, 723`)**:
   The source states $\eta > \min(\pi_*^{-1/2}, \rho(D^{-1}A))$ (and $\gamma > \min(\pi_*^{-1/2}, \rho(\overline{K}))$) with $\ell = \lceil \frac{1}{4}\frac{\log (4\eta^2 \pi_*/25)}{\log (5\rho(D^{-1}A)/(2\eta))} \rceil$. When $\rho(D^{-1}A) < \eta \le \frac{5}{2}\rho(D^{-1}A)$, the denominator $\log(5\rho / (2\eta))$ is non-negative (and strictly positive for $\eta < \frac{5}{2}\rho$), so the ratio is negative and yields step count $\ell \le 0$ and locality $R = 1$. Concretely, the $4 \times 4$ zero-diagonal symmetric signed $4$-cycle matrix (`signedCycleFourMatrix`, with $\|A\|_1 = 8$, $\pi_* = 1/4$, and $\rho(D^{-1}A) = 1/\sqrt{2}$) satisfies $\min(\pi_*^{-1/2}, \rho(D^{-1}A)) = 1/\sqrt{2} < 3/4 = \eta < \frac{5}{2\sqrt{2}} = \frac{5}{2}\rho(D^{-1}A)$, yet the explicit $1$-local Sherali–Adams pseudo-distribution `pseudoDistOfMoments signedCycleFourMoments` attains $\tilde{\mathbb{E}}_D[x^\top A x] = 8 > 6 = \frac{3}{4} \cdot 8 = \eta \|A\|_1$.
   - **Witness**: `Papers.arxiv_2608_18048.exists_counterexample_os19_unscaled_threshold` and `Papers.arxiv_2608_18048.exists_counterexample_os19_tuple_unscaled_threshold` (`OS19Counterexample.lean`).
   - **Repair**: Strengthen the threshold hypothesis to $(5/2)\,\rho(D^{-1}A) < \eta$ in `os19_two_xor_refutation`, `os19_two_xor_refutation_allow_zero_rows`, and `os19_tensor_quadForm_refutation_allow_zero_rows`. All downstream refutation theorems (Lemmas 3.10, 4.7, 4.11 and Theorems 3.4, 4.2, 1.5) satisfy this sharp threshold with ample room.

2. **Arity lower bound $k \ge 2$ in Theorem 4.2 (`main.tex:491`)**:
   Theorem 4.2 states *"Let $k$ be an integer"* without specifying $k \ge 2$ (whereas Section 3 explicitly assumes $k \ge 2$ and Section 4.2 splits into even $k$ and odd $k \ge 3$). For $k = 1$, every $1$-XOR instance $\psi(x) = \sum_{U \in \mathcal{H}} b_U x^U$ with $\pm 1$ signs is completely satisfiable by setting $x_i = b_{\{i\}}$, achieving $\psi(x) = |\mathcal{H}| > 2\gamma |\mathcal{H}|$ for every $\gamma < 1/2$ and every Sherali–Adams locality $R$.
   - **Witness**: `Papers.arxiv_2608_18048.exists_counterexample_semirandom_k_eq_one` (`SemirandomRefutation.lean`).
   - **Repair**: State `semirandom_xor_refutation_whp` (Theorem 4.2) with the explicit hypothesis `2 ≤ k`, covering all even $k \ge 2$ and all odd $k \ge 3$.

3. **Opposing-pair cancellation and peeling in Lemma 4.12 (`main.tex:600-603, 673-686`)**:
   Lemma 4.12 states the logarithmic hypothesis $4\sqrt{k \log n} \le n^{\delta / 20}$, and its proof (`main.tex:675-685`) assumes entries of $A'(\phi)$ have magnitude $1$ and peels rows adaptively on $A'(\phi)$ itself. For induced $2$-XOR instances with no opposing pairs $(S, T), (T, S) \in \mathcal{B}$ (such as the odd-$k$ partitions $\mathcal{H}'$ and $\mathcal{H}''$), `exists_induced_spectral_certificate_whp_of_no_double_edges` (`InducedCertificates.lean`) proves the exact hypothesis $4\sqrt{k \ln n} \le n^{\delta / 20}$ (using the $\le \ell / 2$ distinct-clause bound `expected_trace_bound_single_half`). In the general case allowing opposing pairs $(S, T), (T, S) \in \mathcal{B}$ (as in `evenInducedTwoXOR`), opposing pairs cancel ($b_{f(S,T)} + b_{f(T,S)} = 0$) with probability $1/2$, and adaptive peeling on $A'(\phi)$ would break Rademacher independence in the trace bound. Deterministically peeling the all-ones adjacency matrix $A'(\phi^{\mathbf{1}})$ at $(1/8) n^{\delta/2}$ and applying a read-$1$ Chernoff union bound across surviving rows yields `exists_induced_spectral_certificate_whp` with the tightened constant $96\sqrt{k \ln n} \le n^{\delta / 20}$ and additive failure term $n^k \exp(-n^{\delta / 2} / 288)$; both are absorbed cleanly by Theorem 4.2's hypothesis $16384 k^4 \log^3 n \le \gamma^{1/18} n^{\delta/18}$ (`semirandom_xor_refutation_whp`).
