# Temporal Invariance of Evolutionary Entropy and Comparative Demographic Analysis (`arXiv:2610.15466v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jorge Buescu and Henrique M. Oliveira, *Temporal invariance of evolutionary entropy and comparative demographic analysis* (`arXiv:2610.15466v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

**Paper**: Jorge Buescu, Henrique M. Oliveira, *Temporal invariance of evolutionary entropy and comparative demographic analysis*, `arXiv:2610.15466v1` (https://arxiv.org/abs/2610.15466).

None.

## Source & Attribution

- **Title**: *Temporal invariance of evolutionary entropy and comparative demographic analysis*
- **Author(s)**: Jorge Buescu, Henrique M. Oliveira
- **Copyright**: Copyright © 2026 Jorge Buescu, Henrique M. Oliveira (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.15466 (`arXiv:2610.15466v1`); arXiv q-bio.PE (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All compiled mathematical definitions, remarks, propositions, theorems, corollaries, and diagrams in Sections 2–9 and Appendix A of `arXiv:2610.15466v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or conditional conjecture hypotheses:

- **Continuous reproductive-age demography and linear time-unit scaling (Sections 2–3, Appendix A)**: net reproductive functions, strict monotonicity, asymptotic limits, and unique real root of the continuous Euler–Lotka equation for bounded reproductive lifespans, degree-zero amplitude homogeneity, bridges to `InformationTheory.diffEntropy` and `InformationTheory.shannonEntropy`, sign comparison on uniform windows versus discrete Shannon entropy (Remark 1), Demetrius's growth decomposition $r = H_\tau + \Phi_\tau$ (Proposition 1), coordinate transformation laws under $\widetilde a = c a$ (Theorem 1), and reproductive potential transformations under changes of unit and reference duration (Corollary 1).
- **Temporal aggregation, continuous reconstruction, and change of mesh (Sections 4–5, Appendix A)**: half-open temporal age-class partitions at zero and translated origins (Remark 3), conditional within-class densities, exact decomposition of continuous cycle entropy and generation time (Theorem 2, Proposition 2) and exact reconstruction of evolutionary entropy and reproductive potential (Corollary 2), nested coarse/fine mesh splitting coefficients and refinement entropy decomposition $S_{h_f} = S_{h_c} + \sum_j P_j^{(h_c)} E_j^{(h_c, h_f)}$ with $0 \le E_j^{(h_c, h_f)} \le \log m$ (Theorem 3), mesh invariance of reconstructed cycle entropy, generation time, evolutionary entropy, and reproductive potential (Theorems 4–5, Proposition 3, Corollary 3), and invariance of $S_h + \log h$ under uniform refinement.
- **Unresolved within-class structure and continuous limits (Section 6, Appendix A)**: piecewise uniform density reconstruction $p_h^{\mathrm{unif}}$ with cycle entropy $S_h + \log h$, within-class and global Kullback–Leibler divergence identity $S_h + \log h - S = D_{\mathrm{KL}}(p \Vert p_h^{\mathrm{unif}})$ bridged to `InformationTheory.klDiv`, monotonicity under nested mesh refinement, fine-mesh convergence $S_h + \log h \to S$ and $D_{\mathrm{KL}}(p \Vert p_h^{\mathrm{unif}}) \to 0$ for compactly supported continuous densities on $[0, \infty)$ (Theorem 6), midpoint generation-time error bound $\lvert T_h^{\mathrm{unif}} - T \rvert \le h / 2$, and fine-mesh convergence of $H_h^{\mathrm{unif}} \to H$ and $\Phi_h^{\mathrm{unif}} \to \Phi$ (Corollaries 4–5).
- **Constant-hazard reproductive model (Section 7, Appendix A)**: post-maturity constant mortality and fertility leading to the shifted exponential reproductive density, closed-form Lebesgue integral evaluations of $S$, $T$, and $H$, exact geometric class aggregation $P_k^{(h)} = (1 - q_h) q_h^k$ with $q_h = e^{-\beta h}$ on $[A + k h, A + (k + 1) h)$, exact finite-mesh reconstruction (Theorem 7), mesh-independent scaled sensitivities of evolutionary entropy and reproductive potential (Remark 5, Corollary 6), truncated-geometric mesh-splitting coefficients, and commutativity of the continuous–discrete summary diagram.
- **Critical entropy thresholds and Greenland shark representations (Sections 8–9, Appendix A)**: unique global maximum of $H(A, \beta)$ at $\beta_c(A) = W(A) / A$ via `Real.lambertW` with $H(A, \beta_c(A)) = \beta_c(A)$ (Theorem 8), exact mesh transport $q_{c,h}^{\mathrm{exact}} = e^{-\beta_c(A) h}$ and potential minimum transport (Corollary 7), unique maximum $q_{c,h}^{\mathrm{disc}} \in (0, 1)$ of the logarithmically corrected conventional discrete quotient solving $1 - q = h q^{A / h}$ (Theorem 9), strict ordering $q_{c,h}^{\mathrm{disc}} < q_{c,h}^{\mathrm{exact}}$ and $\beta_c(A) < \beta_{c,h}^{\mathrm{disc}}$, first-order asymptotic expansion $\beta_{c,h}^{\mathrm{disc}} = \beta_c(A) + \frac{\beta_c(A)^2}{2(1 + A \beta_c(A))} h + O(h^2)$ as $h \to 0^+$ (Theorem 10), and exact analytical invariance alongside strict raw-quantity discrepancies across annual ($h = 1$) and twenty-year ($h = 20$) meshes for the Greenland shark maturity parameter $A = 156$ and calibrated persistence scenarios. (Rounded decimal floating-point entries displayed in Tables 2 and 3 of Section 9 are numerical illustrations of these exact formulas.)

## Module Structure

All declarations reside in `namespace Papers.arxiv_2610_15466` and are re-exported by `Papers/arxiv_2610_15466.lean`:

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2610_15466/Defs.lean` | Core continuous demographic functionals, time-unit scaling maps, temporal partitions (at zero and translated origins), conditional densities, discrete and reconstructed entropies/generation times, mesh-refinement quantities, and piecewise uniform reconstructions. |
| `Papers/arxiv_2610_15466/ContinuousScale.lean` | Sections 2–3 and Appendix A (Proposition 1, Theorem 1, Corollary 1, Remark 1): Euler–Lotka existence and uniqueness, normalization, bridges to `diffEntropy` and `shannonEntropy`, growth decomposition, and time-unit/reference transformations. |
| `Papers/arxiv_2610_15466/TemporalAggregation.lean` | Section 4 and Appendix A (Remark 3, Theorem 2, Proposition 2, Corollary 2): zero-origin and translated temporal partitions, exact continuous entropy, generation-time, evolutionary-entropy, and potential reconstruction. |
| `Papers/arxiv_2610_15466/MeshRefinement.lean` | Section 5 and Appendix A (Theorems 3–5, Proposition 3, Corollary 3): nested mesh coarsening/refinement, splitting coefficients, refinement entropy bounds, mesh invariance of reconstructed functionals, and uniform-refinement logarithmic invariance. |
| `Papers/arxiv_2610_15466/UniformLimit.lean` | Section 6 and Appendix A (Theorem 6, Corollaries 4–5): piecewise uniform reconstruction, Kullback–Leibler divergence decomposition bridged to `InformationTheory.klDiv`, and fine-mesh convergence of entropy, generation time, evolutionary entropy, and potential. |
| `Papers/arxiv_2610_15466/ConstantHazard.lean` | Section 7 and Appendix A (Theorem 7, Remark 5, Corollary 6): constant-hazard shifted-exponential model, exact geometric aggregation and reconstruction, mesh-invariant scaled sensitivities, and the continuous–discrete commutative diagram. |
| `Papers/arxiv_2610_15466/CriticalThresholds.lean` | Sections 8–9 and Appendix A (Theorems 8–10, Corollary 7): Lambert-$W$ continuous critical threshold, exact mesh transport, conventional discrete threshold, $O(h^2)$ fine-mesh asymptotics, and Greenland shark ($A = 156$, $h = 1$ vs. $h = 20$) correspondence results. |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2610_15466
```
