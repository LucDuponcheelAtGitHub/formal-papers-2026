# Fredholm Theory on Twisted Hilbert Scales (`arXiv:2601.10753v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Fredholm Theory on Twisted Hilbert Scales: A Frame-Theoretic Approach to Half-Integer Fourier Modes*
- **Author(s)**: Anik Chakraborty, Varinder Kumar
- **Copyright**: Copyright © 2026 Anik Chakraborty, Varinder Kumar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.10753 (`arXiv:2601.10753v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, propositions, theorems, corollaries, and examples from Sections 2–8 and Appendix A of `Main.tex` (`arXiv:2601.10753v1`) are formalized in Lean 4 inside `namespace Papers.arxiv_2601_10753` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Three statements in `arXiv:2601.10753v1` (Corollary 7.4, Section A.4's formula for $\zeta_{|D|}(s)$, and Proposition A.7, together with the factor-of-2 Jacobi theta convention on line 835) exhibit mathematical discrepancies under their literal compiled statements; for each, concrete standard-Lean-axioms counterexamples and proved sharp repairs are documented under `## Formalization Notes` below. No downstream claims in `Main.tex` depend on these statements.

## Formalization Notes

1. **Corollary 7.4 (`Main.tex:561–567`, `arXiv:2601.10753v1`)**:
   - Compiled claim: *"If $B_t$ is compact for all $t \in [0,1]$, then $\operatorname{sf}\{\widetilde{A}_t\}_{t \in [0,1]} = 0$."*
   - Discrepancy & counterexample: Compact perturbations preserve the essential spectrum, yet can move discrete eigenvalues across $0$ and produce non-zero Phillips spectral flow. Taking the norm-continuous rank-one self-adjoint compact family $B_t = -t P_0$ on $H^s_{1/2}$ moves the $k = 0$ eigenvalue $\frac{1}{2} - t$ downward across $0$ at $t = \frac{1}{2}$, yielding `Papers.arxiv_2601_10753.corollary_7_4_counterexample` with `twistedSpectralFlow B = -1 ≠ 0` (`0` downstream dependencies; all remaining claims in `Main.tex` are formalized).
   - Sharp repair: `Papers.arxiv_2601_10753.corollary_7_4_repair` proves $\operatorname{sf}\{\widetilde{A}_t\}_{t \in [0,1]} = 0$ whenever $\|B_t\| < \frac{1}{2}$ for all $t \in [0,1]$ (since $\|(\widetilde{A}_s)^{-1}\| \le 2$), and `Papers.arxiv_2601_10753.corollary_7_4_repair_of_zero_mem_resolventSet` proves vanishing whenever $0 \in \rho(\widetilde{A}_t)$ for all $t \in [0,1]$.

2. **Section A.4 (`Main.tex:780–789`, `arXiv:2601.10753v1`)**:
   - Compiled claim: $\zeta_{|D|}(s) = 1 + 2\sum_{n=1}^{\infty} (2\pi n)^{-s} = 1 + 2(2\pi)^{-s}[\zeta(s) - 1]$ and $\det_\zeta(|D|) = 2\pi$.
   - Discrepancy & evaluation: Because the sum already starts at $n = 1$, $1 + 2\sum_{n=1}^\infty (2\pi n)^{-s} = 1 + 2(2\pi)^{-s}\zeta(s) \neq 1 + 2(2\pi)^{-s}[\zeta(s) - 1]$ (`Papers.arxiv_2601_10753.secA4_line784_algebraic_counterexample`). Moreover, the literal expression $f(s) = 1 + 2(2\pi)^{-s}(\zeta(s) - 1)$ satisfies $\exp(-f'(0)) = (2\pi)^{-2} \neq 2\pi$, while the zero-mode-excluded operator on $[0,1]$ has $\zeta_{|D|}(s) = 2(2\pi)^{-s}\zeta(s)$ and $\exp(-\zeta'_{|D|}(0)) = 1 \neq 2\pi$ (`Papers.arxiv_2601_10753.secA4_stdZeta_counterexample`, `Papers.arxiv_2601_10753.stdDerivativeZetaDet_eq`); the value $2\pi$ arises on $[0,2\pi]$ (`Papers.arxiv_2601_10753.unitModeZetaDet_eq`).

3. **Section A.6 and Proposition A.7 (`Main.tex:835, 839–852`, `arXiv:2601.10753v1`)**:
   - Compiled claims: Line 835 writes $\operatorname{Tr}(e^{-t|\widetilde{A}|^2}) = 2\vartheta_2(0, e^{-t})$, and Proposition A.7 (`Main.tex:842`) states $\operatorname{Tr}(e^{-t|\widetilde{A}|^2}) \sim \frac{1}{\sqrt{\pi t}} + O(1)$ as $t \to 0^+$ (with proof line 849 writing $\frac{1}{2\sqrt{t}}$).
   - Discrepancies & repairs: Under the standard Jacobi theta normalization $\vartheta_2(0, q) = 2 q^{1/4} \sum_{n=0}^\infty q^{n(n+1)}$ (`Real.jacobiTheta2`), the exact heat trace equals $\vartheta_2(0, e^{-t})$ without an extra factor of $2$ (`Papers.arxiv_2601_10753.twistedHeatTrace_eq_jacobiTheta2`, `Papers.arxiv_2601_10753.twistedHeatTrace_ne_two_mul_jacobiTheta2`). By the modular identity (`Papers.arxiv_2601_10753.twistedHeatTrace_modular`), $\operatorname{Tr}(e^{-t|\widetilde{A}|^2}) - \sqrt{\pi/t} \to 0$ (`Papers.arxiv_2601_10753.twistedHeatTrace_sub_sqrt_pi_div_tendsto_zero`, `Papers.arxiv_2601_10753.twistedHeatTrace_isLittleO_sub_sqrt_pi_div`, `Papers.arxiv_2601_10753.proposition_A_7_repair`), refuting both $\sqrt{t}\operatorname{Tr}(e^{-t|\widetilde{A}|^2}) \to 1/\sqrt{\pi}$ (`Papers.arxiv_2601_10753.proposition_A_7_counterexample`) and $\operatorname{Tr}(e^{-t|\widetilde{A}|^2}) - 1/\sqrt{\pi t} = O(1)$ (`Papers.arxiv_2601_10753.proposition_A_7_isBigO_counterexample`) (`0` downstream dependencies; all remaining claims in `Main.tex` are formalized).

## Module Map

| Module | Paper Section | Key Formalized Results |
| :--- | :--- | :--- |
| `Papers/arxiv_2601_10753/TwistedHilbert.lean` | Section 2 | Unitary twist operator $U$ (`twistEquiv`), half-integer Fourier modes $\psi_k$ (`twistedMode`), completeness of $H_{1/2}$ (`twistedHilbertSpace_eq_top`), orthonormal basis (`twistedHilbertBasis`), and unitary map $\mathcal{F}_{1/2} : H_{1/2} \simeq \ell^2(\mathbb{Z})$ (`twistedFourierMap`). |
| `Papers/arxiv_2601_10753/WeightedScale.lean` | Section 3 | Weighted sequence spaces $\ell^2_s(\mathbb{Z})$ (`WeightedL2Seq`), twisted Hilbert scale $H^s_{1/2}$ (`TwistedSobolevSpace`), Hilbert space and unitary equivalence (`twistedScaleFourierMap`), continuous scale embeddings (`twistedScaleEmbed`), and compact embeddings $H^{s+1}_{1/2} \hookrightarrow H^s_{1/2}$ (`isCompactOperator_twistedScaleEmbedSucc`). |
| `Papers/arxiv_2601_10753/CanonicalOperator.lean` | Sections 4–5 | Bounded scale operator $\widetilde{A} : H^{s+1}_{1/2} \to H^s_{1/2}$ (`liftedOp`, `liftedOpEquiv`, `liftedOp_selfAdjoint`), compact resolvent (`isCompactOperator_liftedResolvent`), and comparison with the standard periodic scale (`stdDerivativeOp_ker_nontrivial`, `ker_stdDerivativeOp_eq_span`, `twistedDerivativeOp`, `ker_twistedDerivativeOp_eq_bot`, `twistedHalfIntExp_add_one`). |
| `Papers/arxiv_2601_10753/CanonicalUnbounded.lean` | Section 4 | Unbounded `LinearPMap` realizations `seqDiagPMap`, `liftedPMap`, `liftedPMapScale`, and `twistedHilbertPMap` with dense domains, `IsSelfAdjoint`, `HasCompactResolvent`, exact spectrum $\{k + \tfrac{1}{2}\}_{k \in \mathbb{Z}}$, resolvent norm bound $\|(\widetilde{A}_s)^{-1}\| \le 2$, and orthonormal eigenbasis `twistedSobolevBasis`. |
| `Papers/arxiv_2601_10753/FredholmSpectralFlow.lean` | Sections 6–8 | Fredholmness of $\widetilde{A}$ with index $0$ (`liftedOp_isFredholm`, `liftedOp_index_eq_zero`), bounded perturbation stability (`perturbedLiftedOp_isFredholm`, `perturbedLiftedOp_index_eq_zero`), genuine Phillips spectral flow (`twistedSpectralFlow`, `twistedSpectralFlow_eq_flowSum`, `twistedSpectralFlow_eq_ncard_of_eigenbasis`, building on `PaperLib.Analysis.Spectral.CompactResolventCount` and `PaperLib.Analysis.Spectral.CompactResolventFlow`), counterexample and repair for Corollary 7.4 (`corollary_7_4_counterexample`, `corollary_7_4_repair`), and antiperiodic BVP $\widetilde{A}u = g$ with $L^2([0,1])$ series and a.e. continuous-representative identification (`solveTwistedBVP`, `solveTwistedBVP_hasSum_L2`, `twistedSobolevSpaceToTwistedHilbert_ae_eq_twistedContinuousRep`, `twistedContinuousRep_solveTwistedBVP_example`, `twistedContinuousRep_add_one`). |
| `Papers/arxiv_2601_10753/ZetaDeterminant.lean` | Appendix A | Multiplicity-2 singular-value spectrum (`abs_halfInt_multiplicity_two`), $\zeta_{|\widetilde{A}|}(s) = 2\zeta(s,\tfrac{1}{2}) = 2(2^s-1)\zeta(s)$ (`twistedSpectralZeta_eq_riemannZeta`), $\det_\zeta(|\widetilde{A}|) = 2$ (`twistedZetaDet_eq_two`), Section A.4 comparison and counterexamples (`stdDerivativeZetaDet_eq`, `secA4_line784_algebraic_counterexample`, `secA4_stdZeta_counterexample`), and heat trace Jacobi theta identity and asymptotics (`twistedHeatTrace_eq_jacobiTheta2`, `twistedHeatTrace_modular`, `proposition_A_7_repair`, `proposition_A_7_counterexample`, `proposition_A_7_isBigO_counterexample`). |
| `Papers/arxiv_2601_10753.lean` | Umbrella export | Publicly imports all six modules above. |
