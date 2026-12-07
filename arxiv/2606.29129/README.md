# Improved Scaling for Fast Mode of Ozaki Scheme II

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, algorithms, and theorems of Shota Kawakami
and Daisuke Takahashi, *Improved Scaling for Fast Mode of Ozaki Scheme II* (`arXiv:2606.29129v2`).

## Formalization Notes

1. **Single-radical form of the Cauchy–Schwarz bounds in Section 4 (Equations (16)–(18))**
   - **Source location**: Section 4, Equations (16)–(18) of `arXiv:2606.29129v2`.
   - **Note**: From the Cauchy–Schwarz condition
     $$2 \mu_i \|a_{i,:}\|_2 \|b_{:,j}\|_2 \nu_j \leq P - 1,$$
     Equations (16)–(18) of `arXiv:2606.29129v2` state the sufficient row and column bounds with the Euclidean norm outside the square root:
     $$\mu_i \leq \sqrt{\frac{P - 1}{2}} \cdot \frac{1}{\|a_{i,:}\|_2}, \qquad \nu_j \leq \sqrt{\frac{P - 1}{2}} \cdot \frac{1}{\|b_{:,j}\|_2}.$$
     For nonzero rows and columns ($\|a_{i,:}\|_2 > 0$, $\|b_{:,j}\|_2 > 0$), these bounds are algebraically equivalent to the single-radical inequalities with squared denominators
     $$\mu_i \leq \sqrt{\frac{P - 1}{2 \|a_{i,:}\|_2^2}}, \qquad \nu_j \leq \sqrt{\frac{P - 1}{2 \|b_{:,j}\|_2^2}},$$
     matching the logarithm expansion $-0.5 \cdot \log_2\bigl(\sum_{h=1}^k a_{ih}^2\bigr)$ in Section 4. `Papers.arxiv_2606_29129.propModeMu_le_sqrt_bound` and `Papers.arxiv_2606_29129.propModeNu_le_sqrt_bound` (`ProposedScaling.lean`) state and prove these sharp inequalities directly in terms of `rowSqNorm A i = ‖a_{i,:}‖₂²` and `colSqNorm B j = ‖b_{:,j}‖₂²`.
   - **Sanity counterexamples for an un-squared radical**:
     - `Papers.arxiv_2606_29129.errata_unSquared_norm_counterexample` (`ProposedScaling.lean`): confirms that moving the un-squared norm inside the radical fails for $P = 3$ and $A = [2^{-10}]$ ($\|a_{0,:}\|_2 = 2^{-10} > 0$), where $\sqrt{(P - 1) / (2 \|a_{0,:}\|_2)} = 2^5$, whereas `propModeMu (Real.logb 2) 3 A 0` satisfies $\mu_0 \geq 2^9 > 2^5$.
     - `Papers.arxiv_2606_29129.errata_unSquared_norm_insufficient` (`ProposedScaling.lean`): confirms that an un-squared radical bound would be insufficient for CRT uniqueness: for $P = 3$ and $\|a_{i,:}\|_2 = \|b_{:,j}\|_2 = 4$, setting $\mu_i = \nu_j = \sqrt{2 / (2 \cdot 4)} = 1/2$ yields $2 \mu_i \|a_{i,:}\|_2 \|b_{:,j}\|_2 \nu_j = 8 > 2 = P - 1$.
2. **Accurate mode scaling factors and explicit hypotheses (Sections 2.3 and 4)**
   - **Source location**: Section 2.3, Equations (4)–(5) (`main.tex:206-207`) and Equations (8)–(9) (`main.tex:231-232`) of `arXiv:2606.29129v2`.
   - **Note**: Equations (4)–(5) define $\mu_i := \mu'_i \cdot 2^{\lfloor P'_{\mathrm{accu}} - 0.5 \cdot \log_2(\max_h \bar{c}_{ih}) \rfloor}$ and $\nu_j := \nu'_j \cdot 2^{\lfloor P'_{\mathrm{accu}} - 0.5 \cdot \log_2(\max_h \bar{c}_{hj}) \rfloor}$, so that $\mu'_i$ and $\nu'_j$ cancel $\mu^{\prime -1}_i$ and $\nu^{\prime -1}_j$ in the CRT uniqueness derivation (`main.tex:236-239`). Equations (8)–(9) (`main.tex:231-232`) contain a sign typo writing $\mu^{\prime -1}_i$ and $\nu^{\prime -1}_j$ in place of $\mu'_i$ and $\nu'_j$. `Papers.arxiv_2606_29129.accuMu` and `Papers.arxiv_2606_29129.accuNu` (`OzakiScheme.lean`) follow Equations (4)–(5) with the canceling factors $\mu'_i$ and $\nu'_j$, so `Papers.arxiv_2606_29129.accuMode_os2Condition` holds for all matrices $A, B$ without any restriction on $\mu'_i$ or $\nu'_j$, surfacing only the entrywise conservative logarithm upper bound on $\bar{C}_{i,j}$.
   - **Counterexample for the literal sign typo in Equations (8)–(9)**: `Papers.arxiv_2606_29129.accuMode_eqs8_9_literal_sign_counterexample` (`OzakiScheme.lean`) confirms that the literal $\mu^{\prime -1}_i, \nu^{\prime -1}_j$ formula from `main.tex:231-232` violates `os2Condition` on $A = [2^{10}]$, $B = [2^{10}]$ ($\mu'_0 = \nu'_0 = 2^{-5} < 1$), while `accuMu` and `accuNu` satisfy `os2Condition` on the same inputs.
   - In Section 4 (Algorithm 2 and effective precision analysis), `Papers.arxiv_2606_29129.algProp_scale_invariant_entries`, `Papers.arxiv_2606_29129.algProp_effectivePrecision_scale_invariant`, and `Papers.arxiv_2606_29129.propMode_effectivePrecision_zpow_smul` (`ProposedScaling.lean`) explicitly surface the FP32 non-precision-loss shift hypotheses (`hw` for `singleDown` and `hflog` for `flog2`) under dyadic scalings $2^r \cdot \hat{A}$.

## Source & Attribution

- **Title**: *Improved Scaling for Fast Mode of Ozaki Scheme II*
- **Author(s)**: Shota Kawakami, Daisuke Takahashi
- **Copyright**: Copyright © 2026 Shota Kawakami, Daisuke Takahashi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.29129 (`arXiv:2606.29129v2`); arXiv cs.MS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All formalized definitions, algorithms, and theorems are proved under standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.
- Every declaration lives inside `namespace Papers.arxiv_2606_29129`.
- Sections 2, 3.1, and 4 contain all mathematical theorems, algorithms, and analytical
  derivations in `arXiv:2606.29129v2` and are formalized in full; Sections 3.2 and 5 report
  empirical GPU accuracy and throughput benchmarks on NVIDIA GH200 hardware rather than
  mathematical theorems.
- Formalization conventions for Section 2.3 (Equations (4)–(9)) and Section 4 (Equations (16)–(18)
  and Algorithm 2) are documented in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section (`arXiv:2606.29129v2`) | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Section 2.1 — Notations, symmetric `rmod`, rounding, `flog2` bound (Equations (6)–(7)) | [`Basic.lean`](Papers/arxiv_2606_29129/Basic.lean) | `u32`, `single`, `singleDown`, `singleUp`, `truncTowardZero`, `rmod`, `rowMaxAbs`, `colMaxAbs`, `rowSqNorm`, `colSqNorm`, `effectivePrecision`, `Log2fApprox`, `flog2`, `logb_two_le_flog2_add_four_u32` |
| Section 2.2 — Chinese remainder theorem & Ozaki Scheme II Steps 1–4 (Theorem 1, Equations (1)–(3)) | [`OzakiScheme.lean`](Papers/arxiv_2606_29129/OzakiScheme.lean) | `os2ModulusProduct`, `os2Cofactor`, `os2ModularInverse`, `chinese_remainder_theorem` (Theorem 1), `os2ScaleLeft`, `os2ScaleRight`, `os2Condition`, `os2CPrime`, `os2CDoublePrime`, `os2Rescale`, `os2CDoublePrime_eq_mul_of_os2Condition` |
| Section 2.3 — Accurate mode & fast mode scaling (Equations (4)–(12), Algorithm 1) | [`OzakiScheme.lean`](Papers/arxiv_2606_29129/OzakiScheme.lean) | `accuInt8Left`, `accuInt8Right`, `accuInt8Left_bounds`, `accuMu`, `accuNu`, `accuMode_os2Condition`, `accuMode_eqs8_9_literal_sign_counterexample`, `pPrimeFast`, `fastModeMu`, `fastModeNu`, `algFastModeExp` (Algorithm 1), `two_mul_sum_abs_mul_le_cauchySchwarz` |
| Section 3.1 — Theoretical analysis of fast mode limitations (Equations (13)–(14), Fig. 1) | [`FastModeLimitation.lean`](Papers/arxiv_2606_29129/FastModeLimitation.lean) | `effectivePrecision_fastModeMu`, `IsScaleInvariantScaling`, `IsEffectivePrecisionScaleInvariant`, `effectivePrecision_fastModeMu_zpow_smul`, `fastMode_not_scaleInvariant`, `fastMode_allOnes_scaled_prod_entry`, `fastMode_allOnes_crt_failure`, `gemmul8Moduli20_pairwise_coprime`, `gemmul8Moduli20_allOnes_crt_failure_1024`, `gemmul8Moduli20_allOnes_crt_failure_16384` |
| Section 4 — Proposed scale-invariant fast mode scaling (Equations (16)–(18), Algorithm 2) | [`ProposedScaling.lean`](Papers/arxiv_2606_29129/ProposedScaling.lean) | `pPrimeProp`, `propModeExp`, `propModeMu`, `propModeNu`, `algPropExp` (Algorithm 2), `propModeMu_le_sqrt_bound`, `propMode_os2Condition`, `algProp_os2Condition`, `propMode_exact_crt_recovery`, `algProp_scale_invariant_entries`, `algProp_effectivePrecision_scale_invariant`, `propMode_effectivePrecision_zpow_smul`, `errata_unSquared_norm_counterexample`, `errata_unSquared_norm_insufficient`, `proposedMethod_joint_nonvacuity` |

## Building

```bash
lake build
```
