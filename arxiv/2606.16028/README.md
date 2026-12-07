# Formalization of `arXiv:2606.16028v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The Information-Theoretic Benefit of Shared Representations under Orthogonality Constraints*
- **Author(s)**: Thomas Dittrich, Oliver Potocki, Philipp Grohs
- **Copyright**: Copyright © 2026 Thomas Dittrich, Oliver Potocki, Philipp Grohs (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.16028 (`arXiv:2606.16028v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This Lean 4 formalization covers the definitions, constructions, lemmas, propositions, theorems, and corollaries of `main.tex` (`arXiv:2606.16028v1`) inside namespace `Papers.arxiv_2606_16028` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external conjecture axioms, and zero custom axioms.

- **Pointwise zero-denominator guard (`thm:approximation_gap`)**: In `main.tex:478–483` and `1225–1231` (and the informal summary at `215–224`), `thm:approximation_gap` is mathematically sound: on the branch $N/M = 2^K - 2^L$, an optimal joint codec may assign an unused codeword slot to an isolated target $h_0 \in \mathcal{F}$ with zero pointwise error (`‖h₀ - cJ.apply h₀‖ = 0`) while the separate codec still incurs positive error (so the cleared-denominator inequality holds and the extended-real ratio is $+\infty$). In Lean's real-valued arithmetic, `ApproximationGap.lean` states the exact cleared-denominator inequality unconditionally (`thm_approximation_gap_pointwise_mul`), the quotient form with the benign nonzero-denominator guard `cJ.apply h ≠ h.1` (`thm_approximation_gap_pointwise_guarded`), and the universal existential form (`thm_approximation_gap_exists`), while `MinimaxGap.lean` proves the minimax distortion ratio bounds (`thm_approximation_gap_minimax`, `thm_approximation_gap_minimax_ratio`) and records the zero-error witness (`exists_optimal_joint_codec_zero_pointwise_error`). See [Formalization Notes](#formalization-notes) for details.
- **Diagrams and figures**: The three mathematical figures in `main.tex` (`fig:rad_haar_wavelet`, `fig:abs_approx_functions`, `fig:abs_approx`) illustrate the Rademacher–Haar series/tails and the recursive Heaviside `|x|` network; their mathematical definitions and bounds are formalized in `Basis.lean` and `HeavisideProduct.lean`.

## Module Map

| Module | Source Correspondence (`main.tex`) | Key Lean Declarations |
| --- | --- | --- |
| [`../arxiv-2606.16028.lean`](Papers/arxiv_2606_16028/) | Full paper root umbrella | Exports all ten leaf modules |
| [`Defs.lean`](Papers/arxiv_2606_16028/Defs.lean) | Section 2 (`def:prelim_codec`, `def:disc_maps`, dyadic intervals, `def` of joint/separate coding) | `Codec`, `JointCodec`, `SeparateCodec`, `projError`, `projDiscretization`, `dyadicU`, `unitMeasure` |
| [`Basis.lean`](Papers/arxiv_2606_16028/Basis.lean) | Section 3 (Rademacher–Haar wavelets, Sawtooth–Walsh readouts, target class `\mathcal{F}`) | `haarMother`, `haarChild`, `waveletSeries`, `sawtoothFactor`, `walshStretched`, `sawtoothWalsh`, `targetLevel`, `orthTargetElem`, `orthTargetClass` |
| [`WaveletBounds.lean`](Papers/arxiv_2606_16028/WaveletBounds.lean) | Section 3.1 (`thm:truncation_error`, `thm:wavelet_distance_lower`, `thm:discretization_map_bound`, `thm:optimal_codec`, General Rate Bounds at `main.tex:745`) | `essSup_waveletSeries_sub_waveletPartial`, `wavelet_distance_lower_of_level`, `discretization_map_bound`, `optimal_codec`, `general_rate_bounds_shifted`, `general_rate_bounds_poly` |
| [`WalshModes.lean`](Papers/arxiv_2606_16028/WalshModes.lean) | Section 3.1 (`thm:walsh_modes`) | `norm_walsh_comp_sub_eq_zero`, `norm_sawtoothWalsh_comp_sub_eq_zero`, `integral_sawtoothWalsh_comp_mul`, `inner_sawtoothWalsh_comp_lp2` |
| [`CodingGap.lean`](Papers/arxiv_2606_16028/CodingGap.lean) | Section 3.2 (`thm:wavelet_separated`, `thm:wavelet_joint`) | `norm_orthTargetElem_le`, `wavelet_separated`, `jointTruncationCodec`, `wavelet_joint` |
| [`MinimaxGap.lean`](Papers/arxiv_2606_16028/MinimaxGap.lean) | Section 3 / 3.3 (`thm:approximation_gap`, minimax & zero-denominator witness) | `jointMinimaxDistortion_pos`, `sepMinimaxDistortion_eq_of_eq_two_pow_sub`, `exists_optimal_joint_codec_zero_pointwise_error`, `thm_approximation_gap_minimax`, `thm_approximation_gap_minimax_ratio` |
| [`ApproximationGap.lean`](Papers/arxiv_2606_16028/ApproximationGap.lean) | Section 3 / 3.3 (`thm:approximation_gap`, pointwise & existential) | `thm_approximation_gap_pointwise_mul`, `thm_approximation_gap_pointwise_guarded`, `thm_approximation_gap_exists` |
| [`HeavisideProduct.lean`](Papers/arxiv_2606_16028/HeavisideProduct.lean) | Section 4 (`fig:abs_approx_functions`, `fig:abs_approx`, `thm:product`) | `ShallowHeavisideNet`, `SkipHeavisideNet`, `QuantizedParams`, `psiApprox`, `absHeavisideNet`, `prodHeavisideNet`, `thm_product`, `mulScaledHeavisideNet` |
| [`HeavisideJoint.lean`](Papers/arxiv_2606_16028/HeavisideJoint.lean) | Section 4 (`thm:heaviside_joint`) | `dyadicStepShallowNet`, `jointInputNet`, `jointOutputNet`, `jointHeavisideLp`, `thm_heaviside_joint`, `jointHeaviside_range_ncard_le` |
| [`HeavisideNetworks.lean`](Papers/arxiv_2606_16028/HeavisideNetworks.lean) | Section 4 (`thm:network_gap`) | `network_gap_separate`, `network_gap_joint_explicit`, `network_gap_joint`, `thm_network_gap` |

## Upstream Carrier Reuse

Target functions and norms are formulated in Mathlib's `MeasureTheory.Lp (Fin M → ℝ) ⊤ unitMeasure` and `MeasureTheory.MemLp.toLp` spaces. Hadamard readout matrices reuse Mathlib's `Matrix.IsHadamard` (`Mathlib.LinearAlgebra.Matrix.HadamardMatrix`). Heaviside neural network layers, activations, and triangle-wave identities reuse `NeuralNetwork.AffineLayer` and `NeuralNetwork.multidimAct` (`PaperLib.NumericalAnalysis.NeuralNetwork.Defs`), `NeuralNetwork.heaviside` and `NeuralNetwork.measurable_heaviside` (`PaperLib.NumericalAnalysis.NeuralNetwork.JumpRelu`), and `NeuralNetwork.tentMap`, `NeuralNetwork.sawtooth`, and `NeuralNetwork.yarotsky_sum_sub_sq` (`PaperLib.NumericalAnalysis.NeuralNetwork.ReluArithmetic`).

## Build & Verification

```bash
lake build
lake exe module-system 'Papers.arxiv_2606_16028'
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2606_16028'
```

## Formalization Notes

All theorem statements in Thomas Dittrich, Oliver Potocki, and Philipp Grohs, *The Information-Theoretic Benefit of Shared Representations under Orthogonality Constraints* (`arXiv:2606.16028v1`), `main.tex`, hold as formalized. The notes below record a benign nonzero-denominator well-definedness guard in `thm:approximation_gap` together with minor notational and intermediate-proof clarifications.

### 1. Nonzero-Denominator Guard in the Pointwise Ratio of `thm:approximation_gap`

- **Source location**: `main.tex`, `thm:approximation_gap`, lines 478–483 and proof lines 1225–1231 (also summarized informally at lines 215–224) in `arXiv:2606.16028v1`.
- **Remark**: For $M \in \mathbb{N}$, $n \in \mathbb{N}^M$ with $n_i \ge 2$, $N = M \min_i n_i$, and minimax-optimal separate and joint codecs $(\delta_{E,n}^{(S)}, \delta_{D,n}^{(S)})$ and $(\delta_{E,N}^{(J)}, \delta_{D,N}^{(J)})$ over the orthogonal Sawtooth–Walsh class $\mathcal{F} \subset L^\infty([0,1]; \mathbb{R}^M)$, minimax optimality of a joint codec constrains its worst-case distortion over $\mathcal{F}$ and does not preclude exact reconstruction of an isolated target $h_0 \in \mathcal{F}$ when unused codeword slots exist. For example, at $M = 2$, $n = (2, 2)$, and $N = 4$ ($L = 1$, $K = 2$, so $N/M = 2 = 2^2 - 2^1$), a $4$-bit codebook has $2^4 = 16$ slots while the level-$2$ joint truncation scheme uses $2^{1+2} = 8$ slots and already attains the joint minimax distortion $\sqrt{3} / 2$; assigning an unused slot to $h_0 \in \mathcal{F}$ yields a minimax-optimal joint codec with $\|h_0 - (\delta_{D,4}^{(J)} \circ \delta_{E,4}^{(J)})(h_0)\|_\infty = 0$ while the separate codec still has error $\ge \sqrt{3} / 2 > 0$. Mathematically this represents exact reconstruction by the joint codec (the cleared-denominator inequality holds and the extended-real ratio is $+\infty$), so `thm:approximation_gap` is completely sound; in real-valued arithmetic the pointwise quotient simply carries the tacit well-definedness condition $\|h - (\delta_{D,N}^{(J)} \circ \delta_{E,N}^{(J)})(h)\|_\infty \ne 0$.
- **Formalized statements**:
  - Zero-error witness (`MinimaxGap.lean`): [`Papers.arxiv_2606_16028.exists_optimal_joint_codec_zero_pointwise_error`](Papers/arxiv_2606_16028/MinimaxGap.lean) witnesses an explicit $2 \times 2$ Hadamard matrix `W`, minimax-optimal codecs `cJ` and `cS` at `M = 2`, `n = ![2, 2]`, `N = 4`, and `h₀ ∈ orthTargetClass 2 W hW` with `cJ.apply ⟨h₀, hh₀⟩ = h₀` (`‖h₀ - cJ.apply ⟨h₀, hh₀⟩‖ = 0`).
  - Minimax ratio forms (`MinimaxGap.lean`): `thm_approximation_gap_minimax` and `thm_approximation_gap_minimax_ratio` prove the worst-case distortion ratio bound unconditionally for all `M > 0`, `∀ i, 2 ≤ n i`, and `N = M * min_i n i`, using `jointMinimaxDistortion_pos`.
  - Pointwise multiplicative and guarded quotient forms (`ApproximationGap.lean`): `thm_approximation_gap_pointwise_mul` proves the cleared-denominator inequality `factor * ‖h.1 - cJ.apply h‖ ≤ ‖h.1 - cS.apply h‖` unconditionally for all `h ∈ orthTargetClass M W hW` on the `N / M = 2^K - 2^L` branch, and `thm_approximation_gap_pointwise_guarded` proves the quotient inequality for all `h` with nonzero denominator `cJ.apply h ≠ h.1`.
  - Unconditional existential pointwise form (`ApproximationGap.lean`): `thm_approximation_gap_exists` constructs for every `M > 0`, `∀ i, 2 ≤ n i`, `N = M * min_i n i`, and every separate/joint pair `(cS, cJ)` (with `cJ` satisfying the joint truncation bound) an explicit `h ∈ orthTargetClass M W hW` with `cJ.apply h ≠ h.1` achieving the pointwise ratio bound.

### 2. Minor Notational & Proof-Text Clarifications

These notes concern local notation or intermediate expressions in `main.tex`; the corresponding theorem statements remain valid as formalized:

1. **Codomain and $L^\infty$ norm notation (`main.tex:461, 479–480`)**: Line 461 writes $(f_0, \ldots, f_{M-1}) : \mathbb{R} \to \mathbb{R}$ for the vector-valued Sawtooth–Walsh map $\mathbb{R} \to \mathbb{R}^M$, and lines 479–480 write $L^\infty([0,1])$ rather than $L^\infty([0,1]; \mathbb{R}^M)$ (cf. lines 469 and 475). The formalization works throughout in `Lp (Fin M → ℝ) ⊤ unitMeasure` equipped with the essential supremum of the $\ell^\infty$ coordinate norm.
2. **Intermediate index and constant slips in Section 4 (`main.tex:1267, 1371`)**: The recursion for $\varphi_i$ at `main.tex:1267` writes $1 \le i \le L$ where $K$ is meant (following $K \in \mathbb{N}$ on line 1264), and line 1371 writes $2(|1| - \Psi_K(1)) = 2(1 - 1 + 2^{-K-1}) = 2^{-K}$ whereas $\Psi_K(x) = \sum_{l=0}^{K-1} 2^{-l-1} \psi_l(x)$ satisfies $|x| - \Psi_K(x) \in [0, 2^{-K}]$ (`abs_sub_psiApprox_bounds` in `HeavisideProduct.lean`), giving $|\delta(x) - \hat{\delta}_K(x)| \le 2 \cdot 2^{-K}$. Since $2 \cdot 2^{-2S} + 4^{-S-1} \le 2 \cdot 2^{-S} + \frac{1}{4} \cdot 2^{-S} = \frac{9}{4} \cdot 2^{-S}$ still yields $|ab - \hat{\times}_S(a, b)| \le 7 \cdot 2^{-S} \le 7 S \cdot 2^{-S}$, `thm:product` holds untouched.
3. **Small-$N$ regime in `thm:network_gap` (`main.tex:1477`)**: The proof applies `thm:heaviside_joint` directly for general $N \in \mathbb{N}$ without explicitly separating $N < 2^{L+1} - 1$. In `HeavisideNetworks.lean`, `network_gap_joint` and `thm_network_gap` verify the full `0 < N` bound unconditionally by using the explicit joint Heaviside architecture (`network_gap_joint_explicit`) when `2^{L+1} - 1 ≤ N` and noting that when `0 < N < 2^{L+1} - 1 < 4M`, the zero map in $L^\infty$ already satisfies `≤ √3 ≤ 128 M / N` with cardinality `1 ≤ 2^N`.
