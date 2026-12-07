# Bridging the Compression-Precision Paradox (`arXiv:2602.10544v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Theorem 1 (`sections/3_Problem_Formulation.tex`, lines 19–21)**:
   - *Source statement*: Theorem 1 states that for any encoder
     $f_\theta : \mathbb{R}^{C \times T} \to \mathbb{R}^d$ with compression ratio $\rho > 100$,
     distinct signals $\mathbf{X}_1, \mathbf{X}_2$ with $|v_1 - v_2| > \epsilon_{\mathrm{clinical}}$
     satisfy $\|f_\theta(\mathbf{X}_1) - f_\theta(\mathbf{X}_2)\|_2 < \delta$ for arbitrarily small
     $\delta > 0$.
   - *Discrepancy*: The theorem statement omits the quantization bitwidths $(b, b')$ (or range
     bound) invoked in the accompanying proof ("By pigeonhole principle, $2^{C \times T \times b}$
     inputs map to $\approx 2^{d \times b'}$ embeddings"). Without finite-precision quantization or
     bounded range on $f_\theta$, an unquantized real encoder such as
     $f_\theta(\mathbf{X}) = (X_{0,0}, 0, \dots, 0)$ with $C = 1$, $T = 101$, $d = 1$ achieves
     $\rho = 101 > 100$ while satisfying $\|f_\theta(\mathbf{X}_1) - f_\theta(\mathbf{X}_2)\|_2 =
     |v(\mathbf{X}_1) - v(\mathbf{X}_2)| > \epsilon_{\mathrm{clinical}}$ for all clinically separated
     signals, giving a counterexample to $\|f_\theta(\mathbf{X}_1) - f_\theta(\mathbf{X}_2)\|_2 < \delta$ whenever
     $\delta \le \epsilon_{\mathrm{clinical}}$.
   - *Formalization*: `Papers.arxiv_2602_10544.unquantized_encoder_counterexample` constructs this
     explicit real-valued counterexample, while `theorem1_quantized_pigeonhole` (together with
     `exists_separated_quantized_signals`) and `theorem1_bounded_continuous_pigeonhole` prove the
     sharp amended results under explicit codebook-precision and $\ell^\infty$-bounded range
     hypotheses, respectively.

## Source & Attribution

- **Title**: *Bridging the Compression-Precision Paradox: A Hybrid Architecture for Clinical EEG Report Generation with Guaranteed Measurement Accuracy*
- **Author(s)**: Wuyang Zhang, Zhen Luo, Chuqiao Gu, Jianming Ma, Yebo Cao, Wangming Yuan, Yinzhi Jin
- **Copyright**: Copyright © 2026 Wuyang Zhang, Zhen Luo, Chuqiao Gu, Jianming Ma, Yebo Cao, Wangming Yuan, Yinzhi Jin
- **Source**: https://arxiv.org/abs/2602.10544 (`arXiv:2602.10544v1`); arXiv cs.LG / cs.NA / math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Scope

This directory contains a Lean 4 formalization of the mathematical definitions, formulas, and theoretical guarantees in Sections 3 and 4 of `arXiv:2602.10544v1`, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Empirical evaluations, dataset benchmarks, and ablation plots in Sections 5–6 of the preprint are outside the scope of mathematical formalization.

## Module Map

- `Papers/arxiv_2602_10544.lean`: Root module re-exporting all formalization submodules.
- `Papers/arxiv_2602_10544/CompressionParadox.lean`: Multi-channel EEG task definitions, clinical tolerances ($\epsilon_f, \epsilon_d, \epsilon_a$), mutual-information bit-budget bounds ($I(X; Z) \le \log_2 |\mathcal{Z}|$), spectral/temporal resolution inequalities, the unquantized counterexample to Theorem 1, and repaired quantized-codebook and bounded-range pigeonhole theorems.
- `Papers/arxiv_2602_10544/HybridArchitecture.lean`: High-rate event window cropping (`eq:gating`), cross-modal bridge concatenation with exact invariance of frozen measurement slots (`sections/4_3_Cross_Modal_Bridge.tex`), and channel-graph biased softmax attention (`eq:graph-attn`).
- `Papers/arxiv_2602_10544/LossesAndCalibration.lean`: Quantile pinball loss (`eq:pinball`), 1D Earth Mover's Distance Wasserstein-1 identity (`eq:emd`), split-conformal quantile coverage (`eq:conformal`), and Welch power spectral density Parseval identity (`eq:welch`).
- `## Formalization Notes`: Formalization note and counterexample regarding the omitted finite-precision/range hypothesis in Theorem 1.
