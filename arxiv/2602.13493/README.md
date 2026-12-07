# Convergence of Differential Entropies -- II (`arXiv:2602.13493v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Convergence of Differential Entropies -- II*
- **Author(s)**: Mahesh Godavarti
- **Copyright**: Copyright © 2026 Mahesh Godavarti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.13493 (`arXiv:2602.13493v2`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, theorem, corollary, table criterion, and counterexample in `arXiv:2602.13493v2` is formalized and proved on canonical measure-theoretic and information-theoretic carriers:

- Differential entropy and Lebesgue probability densities on finite-dimensional real inner product spaces `E`: `InformationTheory.shannonDiffEntropy` and `InformationTheory.IsProbabilityDensity` from `PaperLib/InformationTheory/Entropy/Euclidean.lean`.
- Uniform integrability, equi-integrability, tail concentration (`UI&T`), and Bochner–Vitali `L¹` convergence: `MeasureTheory.UniformIntegrable`, `MeasureTheory.UnifTight`, `MeasureTheory.TendstoInMeasure`, `MeasureTheory.IsEquiIntegrable`, `MeasureTheory.IsTailConcentrated`, and `MeasureTheory.IsUIAndTight` from `Mathlib` and `PaperLib/MeasureTheory/Function/{VitaliTightness,ValleePoussin}.lean`.

## Formalization Notes

- **Table 2 (`\label{tab:roadmap}`, "Checkable criteria", second entry; `convergence_II_v28.tex:513-514` of `arXiv:2602.13493v2`) — additive-noise convolution criterion:** Under $f_n \to f$ in measure with $H(f)$ finite, Table 2 lists the checkable criterion $f_n = f_{X_n} * f_Z$, $\|f_Z\|_\infty < \infty$, $\sup_n \int |x|^\beta f_{X_n}(x)\,dx < \infty$, referencing Corollary 11, without stating a finite $\beta$-moment condition on the noise density $f_Z$. While $\|f_Z\|_\infty < \infty$ ensures the uniform upper bound $f_n \le \|f_Z\|_\infty$, reducing to Corollary 11 also requires $\sup_n \int |x|^\beta f_n(x)\,dx < \infty$, which needs $\int |z|^\beta f_Z(z)\,dz < \infty$.
  - **Counterexample to the literal table row:** `Papers.arxiv_2602_13493.convolution_without_noise_moment_counterexample` in `Papers/arxiv_2602_13493/ConvolutionCounterexample.lean` (proved under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`) constructs probability densities $f_{X_n}$ and $f_Z$ on $\mathbb{R}$ with $0 \le f_Z \le 1$, $H(f_Z) = 0$, and $\int |y|^\beta f_{X_n}(y)\,dy \le 1$ for every $\beta > 0$ and every $n$, such that $f_n = f_{X_n} * f_Z$ satisfies $0 \le f_n \le 1$ and $f_n \to f_Z$ almost everywhere, in $L^1$, and in measure, yet for every $n$ the entropy integral diverges ($\int_{\mathbb{R}} (-f_n \log f_n)\,dx = +\infty$), $f_n \log f_n \notin L^1$, and $\{f_n |\log f_n|\}$ is not UI&T.
  - **Sharp repaired theorem:** Adding the missing finite noise-moment hypothesis $\int \|z\|^\beta f_Z(z)\,dz < \infty$ (`Integrable (fun z ↦ ‖z‖ ^ β * f_Z z) volume`) restores the reduction to Corollary 11 and yields both finiteness of every $H(f_n)$ and $H(f_n) \to H(f)$, formalized as `Papers.arxiv_2602_13493.convolution_bounded_moment_entropy_tendsto` in `Papers/arxiv_2602_13493/Corollaries.lean`.

## Section-to-Module Mapping

| Paper Section / Statement | Label | Lean Module | Main Declarations |
| :--- | :--- | :--- | :--- |
| Section 2.1 (a.e. / TV convergence implies convergence in measure) | `\label{sec:prelim}` | `Papers/arxiv_2602_13493/Preliminaries.lean` | `tendstoInMeasure_of_l1_tendsto`, `tendstoInMeasure_of_tendsto_ae_pdf` |
| Section 2.2, Definition 1 (UI&T) | `\label{def:UI}` | `Papers/arxiv_2602_13493/Preliminaries.lean` | `uiAndTight_characterization`, `uiAndTight_of_finiteMeasure` |
| Section 2.3, Theorem 2 (de la Vallée–Poussin) | `\label{thm:dVP}` | `Papers/arxiv_2602_13493/Preliminaries.lean` | `deLaValleePoussin_finiteMeasure` |
| Section 2.3, Theorem 3 (Vitali) | `\label{thm:Vitali}` | `Papers/arxiv_2602_13493/Preliminaries.lean` | `vitali_convergence` |
| Section 2.4, Lemma 4 (Densities under convergence in measure) | `\label{lem:density-UIT}` | `Papers/arxiv_2602_13493/Preliminaries.lean` | `density_l1_tendsto_and_isUIAndTight` |
| Section 2.5, Lemma 5 (Entropy convergence via UI&T) | `\label{thm:NS}` | `Papers/arxiv_2602_13493/Preliminaries.lean` | `isUIAndTight_mul_log_iff_mul_abs_log`, `entropy_tendsto_of_isUIAndTight` |
| Section 2.5, Example 6 (Converse fails on $\mathbb{R}^d$) | `\label{ex:converse-fails}` | `Papers/arxiv_2602_13493/Preliminaries.lean` | `converseFailsLimit`, `converseFailsSeq`, `converse_fails_on_real` |
| Section 2.5, Theorem 7 (Bounded / finite-measure domains iff) | `\label{prop:compact-iff}` | `Papers/arxiv_2602_13493/BoundedDomain.lean` | `finite_measure_domain_entropy_tendsto_iff`, `bounded_domain_entropy_tendsto_iff` |
| Section 3, Theorem 8 (Orlicz-type sufficient condition) | `\label{thm:orlicz}` | `Papers/arxiv_2602_13493/Orlicz.lean` | `isUIAndTight_mul_abs_log_of_orlicz_bound`, `orlicz_entropy_tendsto_of_superlinear`, `orlicz_entropy_tendsto` |
| Section 3, Example 9 & Table 1 (Orlicz test functions) | `\label{ex:orlicz-examples}`, `\label{tab:Psi}` | `Papers/arxiv_2602_13493/Orlicz.lean` | `orliczLogAdd_properties`, `orliczLogOneAdd_properties`, `orliczLogExpAdd_properties`, `orliczLogExpAddPow_properties`, `orliczIterLog_properties` |
| Section 3, Example 9 (Strictly weaker than any fixed $\alpha > 1$) | `\label{ex:orlicz-examples}` | `Papers/arxiv_2602_13493/OrliczExample.lean` | `orliczExampleLimit`, `orliczExampleDelta`, `orliczExampleDensity`, `orlicz_strictly_weaker_example` |
| Section 4.1, Corollary 10 (Recovering Godavarti–Hero Theorem 4) | `\label{cor:GH4}` | `Papers/arxiv_2602_13493/Corollaries.lean` | `godavarti_hero_fixed_exponent_entropy_tendsto` |
| Section 4.1, Corollary 11 (Recovering Godavarti–Hero Theorem 1) | `\label{cor:GH1}` | `Papers/arxiv_2602_13493/Corollaries.lean` | `godavarti_hero_bounded_moment_entropy_tendsto` |
| Section 4.2, Corollary 12 (Recovering Piera–Parada Theorem IV.1) | `\label{cor:PP}` | `Papers/arxiv_2602_13493/Corollaries.lean` | `piera_parada_dominated_entropy_tendsto`, `piera_parada_density_ratio_entropy_tendsto` |
| Section 4.3, Corollary 13 (Recovering Ghourchian–Gohari–Amini Theorem 1) | `\label{cor:GGA}` | `Papers/arxiv_2602_13493/Corollaries.lean` | `ghourchian_gohari_amini_tv_entropy_tendsto` |
| Section 4, Table 2 (Checkable criteria & convolution counterexample/repair) | `\label{tab:roadmap}` | `Papers/arxiv_2602_13493/Corollaries.lean`, `BoundedDomain.lean`, `ConvolutionCounterexample.lean` | `finite_measure_domain_entropy_tendsto_iff`, `convolution_bounded_moment_entropy_tendsto`, `convolution_without_noise_moment_counterexample`, `subexponential_orlicz_entropy_tendsto`, `stretched_exponential_tail_entropy_tendsto`, `barely_superlinear_orlicz_entropy_tendsto` |
| Section 5, Theorem 15 (Counterexample to the GH Conjecture) | `\label{thm:counter}` | `Papers/arxiv_2602_13493/Counterexample.lean` | `GodavartiHeroMovingExponentConjecture`, `ghCounterLimit`, `ghCounterExponent`, `ghCounterDensity`, `godavarti_hero_counterexample`, `not_godavartiHeroMovingExponentConjecture`, `not_exists_superlinear_le_ghCounterExponent`, `not_uniformIntegrable_ghCounterDensity_entropy`, `tendsto_rpow_moment_ghCounterDensity_atTop` |
