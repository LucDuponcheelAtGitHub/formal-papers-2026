# Formalization of *Existence of stable Lur'e systems for which the O'Shea-Zames-Falb stability test fails*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Andrey Kharitenko, *"Existence of stable Lur'e systems for which the O'Shea-Zames-Falb stability test fails"* (`arXiv:2607.23599v1`, `counterexample.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: counterexample.tex (`arXiv:2607.23599v1`, Andrey Kharitenko, *"Existence of stable Lur'e systems for which the O'Shea-Zames-Falb stability test fails"*).

All notes below refer strictly to the compiled text of `counterexample.tex`.

### 1. Trace normalization of $\mathcal{X}$ in Appendix A

- **Source location**: Section 4, Theorem 3, Eq. (7), and Appendix A of `counterexample.tex` (`arXiv:2607.23599v1`).
- **Note**: Eq. (7) explicitly requires $\mathrm{tr}(\mathcal{X}) = 1$, whereas the rational matrix $\mathcal{X} = 10^{-5}\begin{pmatrix}\mathcal{X}_{11} & \mathcal{X}_{12} \\ \mathcal{X}_{12}^\top & \mathcal{X}_{22}\end{pmatrix}$ printed in Appendix A has diagonal sum
  $$\mathrm{tr}(\mathcal{X}) = \frac{638191016}{100000} = 6381.91016 \neq 1.$$
- **Lean counterexample**: [`xCertRaw_trace_eq`](Papers/arxiv_2607_23599/CertificateData.lean) and [`xCertRaw_trace_ne_one`](Papers/arxiv_2607_23599/CertificateData.lean) in `Papers/arxiv_2607_23599/CertificateData.lean` prove `xCertRaw.trace = 638191016 / 100000` and `xCertRaw.trace ≠ 1`.
- **Formalization**: Divide both $\Pi$ and $\mathcal{X}$ by $\mathrm{tr}(\mathcal{X}) = 638191016 / 100000$ (equivalently replace the $10^{-5}$ prefactor by $638191016^{-1}$). Because the copositivity and strict LMI conditions in Eq. (7) and Eq. (9) are positively homogeneous of degree $1$, this scaling preserves positive definiteness and SDP-relaxed copositivity while enforcing `xCertNorm.trace = 1` ([`xCertNorm_trace_eq_one`](Papers/arxiv_2607_23599/MainExample.lean)).

### 2. State-block ordering $(x^G, \xi^\Psi)$ vs $(\xi^\Psi, x^G)$ in Appendix A

- **Source location**: Section 4 product realization $\Psi\binom{G}{1}$, Lemma 4, and Appendix A of `counterexample.tex` (`arXiv:2607.23599v1`).
- **Note**: In Section 4, the product realization $\Psi\binom{G}{1}$ orders the composite state vector as $(\xi^\Psi, x^G) \in \mathbb{R}^{2(N-1) + n} = \mathbb{R}^{6 + 2}$, with $\xi^\Psi = (x_{t-1}, x_{t-2}, x_{t-3}, y_{t-1}, y_{t-2}, y_{t-3})$ in coordinates $0..5$ and plant state $x^G \in \mathbb{R}^2$ in coordinates $6..7$. However, the matrix $\mathcal{X}$ printed in Appendix A uses the reverse state-block ordering $(x^G, \xi^\Psi)$, placing $x^G$ in rows/columns $0..1$ and $\xi^\Psi$ in rows/columns $2..7$. Substituting the unpermuted matrix $\mathcal{X}$ directly into the Section 4 LMI Eq. (7) causes the $(1, 1)$ diagonal entry of the negated LMI matrix to equal
  $$\mathcal{X}_{11} - \mathcal{X}_{22} - \Pi_{22} = \frac{77659559 - 209670599 - 26004}{100000} = -\frac{33009261}{25000} < 0$$
  (independently of the plant $G$), violating negative definiteness of the LMI (and similarly $-\frac{132037044}{638191016} < 0$ after scalar trace normalization without block permutation).
- **Lean counterexamples**: [`not_posDef_hardIQCLMI_unpermuted`](Papers/arxiv_2607_23599/MainExample.lean) and [`not_posDef_hardIQCLMI_unpermuted_traceNorm`](Papers/arxiv_2607_23599/MainExample.lean) in `Papers/arxiv_2607_23599/MainExample.lean` prove that for every $2$-state plant `G : SisoSS 2`, the unpermuted matrices `xCertRawBlock` and `xCertUnpermNormBlock` fail negative definiteness of `hardIQCLMI (delayFilterSS 4) G ...`.
- **Formalization**: Conjugating Appendix A's matrix $\mathcal{X}$ by the block permutation `[2, 3, 4, 5, 6, 7, 0, 1]` (`statePermIdx` / `prodStateEquiv` in [`MainExample.lean`](Papers/arxiv_2607_23599/MainExample.lean)) aligns it with the $(\xi^\Psi, x^G)$ ordering of Section 4 and normalizing by `trXInt = 638191016` yields `(piCertBlockNorm, xCertNorm)`, which satisfies symmetry, `120`-permutation SDP-relaxed copositivity ([`piCertBlockNorm_copositive`](Papers/arxiv_2607_23599/MainExample.lean)), `xCertNorm.trace = 1` ([`xCertNorm_trace_eq_one`](Papers/arxiv_2607_23599/MainExample.lean)), `xCertNorm.PosDef` ([`xCertNorm_posDef`](Papers/arxiv_2607_23599/MainExample.lean)), and strict negative definiteness of the hard IQC dissipation LMI ([`neg_hardIQCLMI_mainExample_posDef`](Papers/arxiv_2607_23599/MainExample.lean)), thereby establishing [`mainExample_robustlyStable`](Papers/arxiv_2607_23599/MainExample.lean).

## Source & Attribution

- **Title**: *Existence of stable Lur'e systems for which the O'Shea-Zames-Falb stability test fails*
- **Author(s)**: Andrey Kharitenko
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2607.23599v1 (`arXiv:2607.23599v1`); arXiv math.OC (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled definitions, theorems, lemmas, corollaries, and verified examples of `counterexample.tex` (`arXiv:2607.23599v1`) unconditionally under standard Lean axioms, exporting everything via [`Papers/arxiv_2607_23599.lean`](Papers/arxiv_2607_23599/).

Scope notes for readers:
- Two presentation discrepancies in Appendix A concerning the trace normalization and row/column block ordering of $\mathcal{X}$ are verified by Lean counterexamples and resolved via trace normalization and state-block permutation (`piCertBlockNorm`, `xCertNorm`); see `## Formalization Notes`.
- Floating-point SDP bisection tables in Example 2 (`N = 2..6`) and external historical claims cited from earlier works (such as nonexistence of an OZF multiplier for `G₁` above `κ ≈ 1.8408` or instability above `κ ≥ 2.1471`) are outside the formalized theorems, whereas robust stability of `G₁` at `κ = 2` is proved unconditionally from the exact rational Appendix A certificates (`mainExample_robustlyStable`).

## Section-to-Module Mapping

| Paper Section / Result | Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2.1 (Notation, signals, nonlinearities, $\mathcal{H}_\infty$, Lur'e loops, Eq. (1)) | [`Signals.lean`](Papers/arxiv_2607_23599/Signals.lean) | `Seq`, `L2`, `truncL2`, `InSlopeClass`, `IsDoublyHyperdominantOp`, `CausalL2System`, `IsWellPosedFor`, `IsRobustlyStable`, `ozfQuadForm` |
| Section 2.2, Theorem 1 (OZF stability test, Eq. (2)) | [`OZFTest.lean`](Papers/arxiv_2607_23599/OZFTest.lean) | `inner_op_nonneg_of_isDoublyHyperdominantOp`, `ozf_stability_test`, `ozf_stability_test_of_adjoint`, `isRobustlyStable_halfRightShift_one` |
| Section 2.1 ($\mathcal{H}_N$), Section 3, Example 1, Theorem 2 (Eq. (3)–(4)) | [`FiniteHorizon.lean`](Papers/arxiv_2607_23599/FiniteHorizon.lean) | `IsDoublyHyperdominant`, `simOrderedCone`, `fullBlockMultCone`, `ozfMultCone`, `exampleSmallPi_mem_fullBlockMultCone`, `exampleSmallPi_notMem_posSemidef_add_ozf`, `permBlockMat`, `fullBlockMultCone_eq_copositive` |
| Section 4, Eq. (5)–(6), Theorem 3 (Eq. (7)), Lemma 4, Corollary 1 (Eq. (8)), Eq. (9) | [`HardIQC.lean`](Papers/arxiv_2607_23599/HardIQC.lean) | `FilterSS`, `SisoSS`, `SatisfiesHardIQC`, `hardIQCLMI`, `stabilityHard_gain`, `stabilityHard`, `delayFilterSS`, `delayFilterSS_satisfiesHardIQC`, `stabilityTestConcrete`, `isCopositive_add_of_posSemidef_of_nonneg` |
| Section 4, Remark 5, Eq. (11) (Hard IQC with terminal cost) | [`TerminalCost.lean`](Papers/arxiv_2607_23599/TerminalCost.lean) | `SatisfiesTerminalCostIQC`, `satisfiesTerminalCostIQC_zero`, `stabilityHard_terminalCost_gain`, `stabilityHard_terminalCost` |
| Appendix A, exact `120` permutation certificates & PD checkers | [`CertificateData.lean`](Papers/arxiv_2607_23599/CertificateData.lean) | `piCertInt`, `xCertInt`, `piCertRaw`, `xCertRaw`, `xCertRaw_trace_ne_one`, `xCertRaw_posDef`, `perm5Equiv`, `rCertMat_gram_le` |
| Section 4, Example 2 (Eq. (10)) & Appendix A LMI/stability verification | [`MainExample.lean`](Papers/arxiv_2607_23599/MainExample.lean) | `mainPlant1`, `mainPlantLoop`, `mainPlant1_isSchurStable`, `piCertBlockNorm_copositive`, `xCertNorm_trace_eq_one`, `xCertNorm_posDef`, `neg_hardIQCLMI_mainExample_posDef`, `mainExample_robustlyStable`, `not_posDef_hardIQCLMI_unpermuted` |
