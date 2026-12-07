# Lean 4 Formalization of `arXiv:2604.10922v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of Mohammad Milanian, Alex Dytso, and
Martina Cardone, *"$\alpha$-Mutual Information for the Gaussian Noise Channel"*
(`arXiv:2604.10922v3`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) across 20 modular Lean files in `namespace Papers.arxiv_2604_10922` on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Source & Attribution

- **Title**: *$\alpha$-Mutual Information for the Gaussian Noise Channel*
- **Author(s)**: Mohammad Milanian, Alex Dytso, Martina Cardone
- **Copyright**: Copyright © 2026 Mohammad Milanian, Alex Dytso, Martina Cardone (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.10922 (`arXiv:2604.10922v3`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source
  preprint. No endorsement by or affiliation with the original authors or copyright holders is
  implied.

## Formalization Notes

Every compiled definition, lemma, proposition, theorem, corollary, remark, and example in
`ArXiv_Revision_v2.tex` (`arXiv:2604.10922v3`) is formalized.

- **Wu–Verdú ($\alpha = 1$) theorem**: The Wu–Verdú (2010) information-dimension limit at
  $\alpha = 1$ in `HighSNRPhaseTransition.lean` is proved directly from first principles under
  standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **General probability laws**: All main theorems hold for arbitrary Borel probability laws `P`
  on `ℝ` (including heavy-tailed laws with no finite first moment), while the counterexamples below
  are symmetric around `0` (and carry explicit `Integrable id P` and `∫ x, x ∂P = 0` hypotheses).
- **Numerical figures**: Figures 1, 2, and 3 (`ArXiv_Revision_v2.tex:804-841, 1284-1298`, plotting
  precomputed `.csv` data via `pgfplots` in `I-MMSE-*.tex` and
  `Corollary3-Mixed-HighSNR_MC.tex`) are numerical illustrations and are not replicated as numeric
  plots; the closed-form Gaussian, binary, and mixed-distribution formulas they visualize are
  formalized in `GaussianChannelExamples.lean`, `LowSNR.lean`, and `HighSNRPhaseTransition.lean`
  (`highSNR_phase_transition_gaussian_rademacher_mixture`).
- **Existence of tilted output PDF in Proposition 7 ($\alpha > 1$)**: In Proposition 7
  (`ArXiv_Revision_v2.tex:1035-1044`), the integral identity
  $H_{1/\alpha}(\mathsf{X}) = \frac{\alpha}{2} \int_0^\infty \mathrm{mmse}_\alpha(\mathsf{X}; \gamma)\,d\gamma$
  combines the integral $\alpha$-I-MMSE identity from $\mathrm{snr} = 0$ (Theorem 4 and
  Proposition 2, which requires $f_{\mathsf{Y}_\alpha}$ to exist) with Proposition 6. In
  `EntropicIdentities.lean`, `renyiEntropyRV_eq_lintegral_mmseAlpha_of_lt_one` holds
  unconditionally for every purely atomic law `P` (`P.diffusePart = 0`) when $\alpha \in (0, 1)$,
  while `renyiEntropyRV_eq_lintegral_mmseAlpha_of_one_lt` explicitly includes
  `∃ δ > 0, HasTiltedOutputPDF α P δ` (equivalently $H_{1/\alpha}(\lfloor \mathsf{X} \rfloor) < \infty$)
  so that $f_{\mathsf{Y}_\alpha}$ and $\mathrm{mmse}_\alpha(\mathsf{X}; \gamma)$ are well-defined
  without zero-measure totalization artifacts.
- **Remark 3 boundary at $k = 0$**: In Remark 3 following Proposition 1
  (`ArXiv_Revision_v2.tex:497-505`), the constraint $\mathbb{E}[|\mathsf{X}|^0] = 1 \le P_0$ is
  nonempty precisely when $P_0 \ge 1$; `iSup_awgnAlphaMI_moment_le_eq_top_of_zero_le` in
  `Finiteness.lean` formalizes the full range $0 \le k \le \alpha - 1$ with the exact guard
  `k = 0 → 1 ≤ P₀`.
- **Statement adjustments and sharp repairs (`arXiv:2604.10922v3`)**: Two statements in
  `ArXiv_Revision_v2.tex` admit counterexamples as written and are paired with explicit disproof
  theorems, sharp mathematical repairs, and all downstream proofs:
  1. **Uniform-factor normalization in the Gaussian fractional density bound**
     (Eq. (191) in Appendix E, `ArXiv_Revision_v2.tex:1536-1538`, `arXiv:2604.10922v3`):
     Inside Appendix E (the proof of Lemma 5), the intermediate density bound writes
     $e^{-|t|}\,\mathbf{1}_{\{|w| \le 1/2\}} \le f_t(w) \le e^{|t|}\,\mathbf{1}_{\{|w| \le 1/2\}}$
     for $f_t(w) = \phi(t + w) / \int_{-1/2}^{1/2} \phi(t + z)\,dz$. At $t = 0$ and $w = 1/2$,
     $f_0(1/2) < 1 = e^{-|0|}$ (`Papers.arxiv_2604_10922.gaussFracPDF_zero_half_lt_one` in
     `UniformNoiseChannel.lean`). Restoring the $e^{\pm 1/2}$ normalization factor gives
     $e^{-|t| - 1/2} \le f_t(w) \le e^{|t| + 1/2}$ (`le_gaussFracPDF`, `gaussFracPDF_le`), under
     which Lemma 5 holds verbatim (`exp_div_mul_awgnAlphaMI_bounds_uniformAlphaMI`,
     `real_exp_div_mul_awgnAlphaMI_bounds_uniformAlphaMI`).
  2. **Density $L^\alpha$ / $L^{1/\alpha}$ integrability for absolutely continuous laws**
     (Proposition 10 item 2 and Corollary 3, `ArXiv_Revision_v2.tex:1217-1220, 1242-1263`,
     `arXiv:2604.10922v3`): Proposition 10 item 2 states $d_\alpha(\mathsf{X}_C) = 1$ for
     $\alpha \in (0, 1) \cup (1, \infty)$ under only $\mathsf{X}_C \ll \mathrm{Leb}$ and
     $H_\alpha(\lfloor \mathsf{X}_C \rfloor) < \infty$, and Corollary 3 inherits this at order
     $1/\alpha$ for $\alpha \in (0, 1), \rho = 0$. For $\alpha > 1$ in Proposition 10
     (corresponding to order $1/\alpha > 1$ when $0 < \alpha < 1, \rho = 0$ in Corollary 3), a
     symmetric integrable zero-mean density on $[-1, 1]$ proportional to
     $|x|^{(\alpha - 1)/(2\alpha) - 1}$ (respectively $|x|^{(1 - \alpha)/2 - 1}$ in Corollary 3)
     satisfies $P_C \ll \mathrm{Leb}$, $\mathbb{E}[|\mathsf{X}_C|] < \infty$, and
     $H_\alpha(\lfloor \mathsf{X}_C \rfloor) < \infty$ (respectively
     $H_{1/\alpha}(\lfloor \mathsf{X}_C \rfloor) < \infty$), yet
     $\overline{d}_\alpha(\mathsf{X}_C) \le 1/2 < 1$
     (`Papers.arxiv_2604_10922.exists_ac_zero_mean_floor_lt_top_upperRenyiInfoDim_lt_one` in
     `InformationDimension.lean`) and, for $0 < \alpha < 1$,
     $\limsup_{\mathrm{snr} \to \infty} I_\alpha(\mathsf{X}_C; \mathrm{snr}) /
     (\frac{1}{2}\log \mathrm{snr}) \le 1/2$
     (`Papers.arxiv_2604_10922.exists_ac_zero_mean_limsup_awgnAlphaMI_div_half_log_le_half_of_lt_one`
     in `HighSNRPhaseTransition.lean`). Adding Csiszár's (1962) density integrability condition
     $\int (dP_C / d\mathrm{Leb})^\alpha\,dx < \infty$ (respectively $L^{1/\alpha}$ in Corollary 3)
     restores $d_\alpha(\mathsf{X}_C) = 1$ (`hasRenyiInfoDim_one_of_ac_of_one_lt`) and
     $I_\alpha(\mathsf{X}_C; \mathrm{snr}) / (\frac{1}{2}\log \mathrm{snr}) \to 1$
     (`tendsto_awgnAlphaMI_div_half_log_of_ac_of_lt_one`). All remaining branches of Proposition 10
     and Corollary 3 hold verbatim.

## Module Map

Root export module: `Papers/arxiv_2604_10922.lean` (`Papers.arxiv_2604_10922`).

- `Defs.lean` — Closed $\ell_\infty$ balls, uniform quantizer, Rényi information dimension
  (`lowerRenyiInfoDim`, `upperRenyiInfoDim`, `HasRenyiInfoDim`), AWGN and uniform-noise channels,
  Sibson $\alpha$-mutual information, tilted output/joint/input measures, $\alpha$-MMSE, score, and
  Rényi–Fisher information.
- `RenyiEntropyBounds.lean` — Discrete Rényi entropy finiteness for $\alpha > 1$, sharp Hölder
  moment criteria ($k > (1 - \alpha) / \alpha$) and non-negative integer critical-exponent
  Bertrand-series tightness ($k = (1 - \alpha) / \alpha$, Lemma 1), standard Gaussian differential
  Rényi entropy, and uniform-quantizer entropy sandwich bounds (Lemma 2).
- `QuantizerInfoDim.lean` — Equivalence between ball and uniform-quantizer definitions of Rényi
  information dimension and equivalence $H_\alpha(\lfloor \mathsf{X} \rfloor) < \infty
  \leftrightarrow \overline{d}_\alpha(\mathsf{X}) \le 1$.
- `ChannelRepresentations.lean` — Dominated Sibson–Pythagorean mutual information representation,
  all five AWGN $\alpha$-mutual information representations (Lemma 3), and SNR monotonicity.
- `GaussianChannelExamples.lean` — Closed-form tilted Gaussian input variance (Example 1) and
  Examples 2–3 (Gaussian and equiprobable binary inputs).
- `UniformNoiseChannel.lean` — Uniform noise $\alpha$-mutual information formulas (Lemma 4),
  Gaussian–uniform exponential comparison (Lemma 5), and the Appendix E fractional-density bound
  repair (Eq. (191)).
- `ConcavityOptimization.lean` — Gaussian deconvolution injectivity, Proposition 3 ($\zeta_\alpha$
  strict concavity on $\mathcal{D}_\alpha$ for $\alpha > 1$ with sharpness witness outside
  $\mathcal{D}_\alpha$, and unconditional strict convexity for $\alpha \in (0, 1)$), and Ho–Verdú
  strict concavity.
- `AlphaIMMSE.lean` — Propagation of `HasTiltedOutputPDF`, generalized Brown identity (Theorem 3)
  and $\alpha$-MMSE upper bound (Corollary 1), Appendix J residual and heat-flow differentiation
  lemmas (Lemmas 9, 10, and 11), differential and integral $\alpha$-I-MMSE (Theorem 4), and
  generalized de Bruijn identities (Section IV-C).
- `Finiteness.lean` — Theorem 1 finiteness characterizations ($\alpha \in (0, 1)$ and 8-way TFAE
  for $\alpha > 1$), Proposition 1 sharp $k = \alpha - 1$ moment dichotomy, and moment-constrained
  supremum bounds (Remark 3).
- `ZeroSNRContinuity.lean` — Proposition 2 ($\mathrm{snr} \to 0^+$ limit for all $\alpha > 0$) and
  integral $\alpha$-I-MMSE from $\mathrm{snr} = 0$.
- `ContinuityOptimizer.lean` — Weak continuity in input distribution (Theorem 2) and bundled weak
  continuity plus unique optimizer existence for $\alpha \in (0, 1) \cup (1, \infty)$ (Lemma 6).
- `OptimizerAlphaOne.lean` — Complementary Shannon-case ($\alpha = 1$) optimizer existence and
  uniqueness under moment control and weakly compact convex uniformization.
- `OptimizerAlphaOneCounterexample.lean` — Complementary symmetric purely atomic weakly compact
  convex sharpness construction explaining why Lemma 6 excludes $\alpha = 1$ without moment control.
- `LowSNRTiltedVariance.lean` — Rescaled tilted output PDF $u = \sqrt{\alpha\,\mathrm{snr}}\,y$,
  Fatou lower bound, tilted total-variance upper bound, and Appendix K moment convergence for
  $\alpha \in (0, 1)$.
- `LowSNR.lean` — Appendix K moment/variance convergence for $\alpha > 1$, Proposition 4
  ($\mathrm{mmse}_\alpha(\mathsf{X}; \mathrm{snr}) \to \mathrm{Var}(\mathsf{X})$ for all
  $\alpha > 0$), Proposition 5 (first-order low-SNR expansion), and $\mathcal{N}(0, 1)$ check.
- `HighSNRDiscrete.lean` — General discrete high-SNR limit
  $\lim_{\mathrm{snr} \to \infty} I_\alpha(\mathsf{X}; \mathrm{snr}) = H_{1/\alpha}(\mathsf{X})$
  for arbitrary purely atomic laws (`P.diffusePart = 0`) and all $\alpha \in (0, 1) \cup (1, \infty)$
  for Proposition 6 (proved in Appendix L).
- `EntropicIdentities.lean` — Full Shannon ($\alpha = 1$) I-MMSE without moment assumptions,
  discrete $\alpha = 1$ high-SNR limit, Proposition 7 for arbitrary purely atomic laws, and
  Proposition 8 with exact $\mathcal{N}(0, 1)$ verification.
- `UniformBallBounds.lean` — Scale-tripling bounds (Lemma 7), closed-ball functional $g_\alpha$
  bounds (Lemma 8), Gaussian comparison (Proposition 9), and high-SNR $d_{1/\alpha}(\mathsf{X})$
  limit (Corollary 2).
- `InformationDimension.lean` — Proposition 10 across discrete, absolutely continuous (with
  $L^\alpha$ repair and zero-mean counterexample for $\alpha > 1$), and mixed distributions.
- `HighSNRPhaseTransition.lean` — Direct Wu–Verdú theorem ($\alpha = 1$), Corollary 3 high-SNR
  phase transition across all $\alpha > 0$ and $\rho \in [0, 1]$ (with $L^{1/\alpha}$ repair and
  counterexample at $\alpha < 1, \rho = 0$), and Example 4 verification on Gaussian–Rademacher
  mixtures.
