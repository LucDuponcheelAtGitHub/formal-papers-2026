# Spectral Numbers in Tate Rabinowitz Floer Homology (`arXiv:2609.39951v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kai Cieliebak and Urs Frauenfelder, *"Spectral Numbers in Tate Rabinowitz Floer Homology"* (`arXiv:2609.39951v2`, *SIGMA* 22 (2026), 098, 18 pages).

## Formalization Notes

All theorem, proposition, and lemma statements in Kai Cieliebak and Urs Frauenfelder, *"Spectral Numbers in Tate Rabinowitz Floer Homology"* (`arXiv:2609.39951v2`) — including Theorems 1.2 and 1.3, Lemmas 4.1–4.3, Proposition 4.4, Lemma 6.1, and Propositions 6.2 and 6.3 — hold as stated without modification.

During formalization of the proof of Proposition 6.3 (Section 6), two intermediate inequalities required minor refinements to cover rational frequency ties and small auxiliary parameters `0 < \kappa_i < \hbar / 2`. Neither affects the conclusion of Proposition 6.3 or Theorem 1.3, which rely only on uniform boundedness of `\Gamma(\ell)`.

---

### 1. Non-strict upper inequality in equation (6.9) at rational frequency ties

- **Source location**: Section 6 (`arXiv:2609.39951v2`), inside the proof of Proposition 6.3, equation (6.9).
- **Note**: For `\ell \in \mathbb{N}` and `1 \le i \le m`, the proof defines `\lambda_i` by
  $$\frac{\lambda_i}{\varpi_i} \le \Omega_{\frac{m-1}{2}+\ell} < \frac{\lambda_i + 1}{\varpi_i}$$
  (also referring to `\lambda_i` as a positive integer, whereas `\lambda_i = 0` occurs before the `i`-th oscillator's fundamental period `1/\varpi_i` is reached), identifies `\lambda_i` with the staircase coordinate count
  $$\bigl\langle \beta^+_{-\frac{m+1}{2}}(\ell), e_i \bigr\rangle = \#\bigl\{j \in \{1, \dots, \ell\} \;\big|\; \varepsilon\bigl(\tfrac{m-1}{2}+j\bigr) = e_i\bigr\},$$
  and writes the strict upper bound (6.9)
  $$\bigl\langle \beta^+_{-\frac{m+1}{2}}(\ell), e_i \bigr\rangle \le \varpi_i \cdot \Omega_{\frac{m-1}{2}+\ell} < \bigl\langle \beta^+_{-\frac{m+1}{2}}(\ell), e_i \bigr\rangle + 1.$$
  When `\varpi_i / \varpi_j \in \mathbb{Q}` for some `i \ne j`, the nondecreasing sequence `(\Omega_\nu)` contains repeated period values. If `\ell` lands inside a tie block of common period `T = (c_i + 1) / \varpi_i` before the `i`-th oscillator's copy of `T` has been enumerated among `j \in \{1, \dots, \ell\}`, then `\langle \beta^+_{-(m+1)/2}(\ell), e_i \rangle = c_i` while `\varpi_i \Omega_{(m-1)/2+\ell} = c_i + 1`, so equality holds in the upper bound rather than strict inequality.
- **Counterexample on intended carriers**: `Papers.arxiv_2609_39951.not_strict_upper_mainest_isotropic_two` (`Papers/arxiv_2609_39951/OscillatorSpectrum.lean`) shows that for the two-dimensional isotropic harmonic oscillator (`m = 2`, `\varpi = (1, 1) \in (0, \infty)^2`) and any valid period spectrum `S : MultiOscillatorSpectrum ![1, 1]`, at `\ell = 1` we have `\Omega_{1/2 + 1} = 1` and there exists `i \in \{0, 1\}` with `\langle \beta^+_{-3/2}(1), e_i \rangle = 0`, so `\varpi_i \Omega_{1/2 + 1} = 1 = \langle \beta^+_{-3/2}(1), e_i \rangle + 1`.
- **Amended intermediate bound**: `MultiOscillatorSpectrum.betaPlus_le_mul_omegaSeq` and `MultiOscillatorSpectrum.mul_omegaSeq_le_betaPlus_add_one` (`Papers/arxiv_2609_39951/OscillatorSpectrum.lean`) establish the non-strict two-sided estimate
  $$\bigl\langle \beta^+_{-\frac{m+1}{2}}(\ell), e_i \bigr\rangle \le \varpi_i \cdot \Omega_{\frac{m-1}{2}+\ell} \le \bigl\langle \beta^+_{-\frac{m+1}{2}}(\ell), e_i \bigr\rangle + 1$$
  for all `\varpi \in (0, \infty)^m` and `\ell \in \mathbb{N}`, while `MultiOscillatorSpectrum.mul_omegaSeq_lt_betaPlus_add_one_of_irrational` proves the strict upper inequality when `\varpi_i / \varpi_j \notin \mathbb{Q}` for all `i \ne j` and `\ell \ge 1`.

---

### 2. Sign of `\kappa_i - \hbar / 2` in the one-sided bounds on `\Gamma(\ell)`

- **Source location**: Section 6 (`arXiv:2609.39951v2`), inside the proof of Proposition 6.3, immediately following equations (6.8)–(6.9).
- **Note**: Using equations (6.9) and (6.8), the proof states the one-sided upper and lower estimates
  $$\kappa_{\iota(\frac{m-1}{2})} - \kappa_{\iota(\frac{m-1}{2}+\ell)} - \sum_{i=1}^m \bigl(\kappa_i - \tfrac{\hbar}{2}\bigr) \le \Gamma(\ell) \le \kappa_{\iota(\frac{m-1}{2})} - \kappa_{\iota(\frac{m-1}{2}+\ell)}.$$
  Because
  $$\Gamma(\ell) = \kappa_{\iota(\frac{m-1}{2})} - \kappa_{\iota(\frac{m-1}{2}+\ell)} - \sum_{i=1}^m \bigl(\kappa_i - \tfrac{\hbar}{2}\bigr)\Bigl(\varpi_i \Omega_{\frac{m-1}{2}+\ell} - \bigl\langle \beta^+_{-\frac{m+1}{2}}(\ell), e_i \bigr\rangle\Bigr),$$
  multiplying `0 \le \varpi_i \Omega_{(m-1)/2+\ell} - \langle \beta^+_{-(m+1)/2}(\ell), e_i \rangle \le 1` by `\kappa_i - \hbar / 2` preserves the inequality direction when `\kappa_i \ge \hbar / 2` for all `i`, whereas for `0 < \kappa_i < \hbar / 2` the factor `\kappa_i - \hbar / 2` is negative and reverses the inequality.
- **Counterexample on intended carriers**: `Papers.arxiv_2609_39951.not_gammaAux_upper_bound_small_kappa_isotropic_two` (`Papers/arxiv_2609_39951/OscillatorSpectrum.lean`) evaluates the two-dimensional isotropic harmonic oscillator (`m = 2`, `\varpi = (1, 1) \in (0, \infty)^2`) at standing-valid positive parameters `E = 1 > 0`, `\hbar = 2 > 0`, and `\kappa = (1/2, 1/2) \in (0, \infty)^2`, showing that at `\ell = 1` we have `\Gamma(1) = 1/2 > 0 = \kappa_{\iota(1/2)} - \kappa_{\iota(1/2+1)}`.
- **Amended intermediate bound**: `MultiOscillatorSpectrum.abs_gammaAux_sub_coord_diff_le` and `MultiOscillatorSpectrum.exists_abs_gammaAux_le` (`Papers/arxiv_2609_39951/OscillatorSpectrum.lean`) prove the unconditional two-sided bound
  $$\Bigl|\Gamma(\ell) - \bigl(\kappa_{\iota(\frac{m-1}{2})} - \kappa_{\iota(\frac{m-1}{2}+\ell)}\bigr)\Bigr| \le \sum_{i=1}^m \bigl|\kappa_i - \tfrac{\hbar}{2}\bigr|$$
  for all `\kappa \in \mathbb{R}^m` (alongside the one-sided bounds `MultiOscillatorSpectrum.gammaAux_le_of_half_hbar_le` and `MultiOscillatorSpectrum.le_gammaAux_of_half_hbar_le` under `\hbar / 2 \le \kappa_i`), establishing uniform boundedness of `\Gamma(\ell)` and hence Proposition 6.3 (`MultiOscillatorSpectrum.staircaseSpectral_isFinite_iff`) and Theorem 1.3 (`multiOscillator_quantized_energy_iff`) unconditionally for all `\kappa \in (0, \infty)^m`.

## Source & Attribution

- **Title**: *Spectral Numbers in Tate Rabinowitz Floer Homology*
- **Author(s)**: Kai Cieliebak, Urs Frauenfelder
- **Copyright**: Copyright © 2026 Kai Cieliebak, Urs Frauenfelder (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.39951v2 (`arXiv:2609.39951v2`); DOI: https://doi.org/10.3842/SIGMA.2026.098; SIGMA 22 (2026), 098, 18 pages
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in `Papers.arxiv_2609_39951` compile with zero `sorry`s in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), without custom axioms, external megatheorems, or open-conjecture hypotheses.

- **Variational and critical-manifold geometry (Sections 2, 3, and 5)**: Formalized directly on smooth manifolds and smooth free loop spaces `SmoothLoopSpace I M = ContMDiffMap 𝓘(ℝ, ℝ) I (AddCircle (1 : ℝ)) M ∞`. This covers exact symplectic forms `ω = dλ`, implicitly defined Hamiltonian vector fields `dH = ω(·, X_H)`, the Rabinowitz action functional
  $$\mathcal{A}^H(v, \tau) = \int_{S^1} v^*\lambda - \tau \int_0^1 H(v(t))\,dt,$$
  the full first-variation equivalence between vanishing directional derivatives along smooth loop-and-Lagrange-multiplier variations and the critical-point equation `(\partial_t v = \tau X_H(v),\; H(v) = 0)`, domain-reparametrization `S¹`- and `T^m`-invariance, time-reversal anti-invariance `\mathcal{A}^H \circ I = -\mathcal{A}^H`, the Tate space `\mathfrak{T}_M` and `m`-fold iterated Tate space `\mathfrak{T}^m_M`, the critical-circle bijections on `\mathbb{C}` and `\mathfrak{T}_{\mathbb{C}}`, the compact convex ellipsoid sublevel sets `\{\mu_{E,\varpi} \le 0\} \subset \mathbb{C}^m`, classification of nonconstant critical orbits under irrational frequency ratios, critical action evaluations, and the symplectic Conley–Zehnder index `\mu_{\mathrm{CZ}}(\Phi_\nu) = 2\nu` of the linearized harmonic-oscillator flow.
- **Morse–Bott Tate Rabinowitz Floer chain complexes, spectral numbers, and quantized energies (Sections 4 and 6, Theorems 1.2 and 1.3)**: Following the source paper — which takes as input the explicit Morse–Bott cascade boundary formulas computed for a single oscillator in Albers–Cieliebak–Frauenfelder (*Proc. Lond. Math. Soc.* 112 (2016), §3.2) and for ellipsoids in Floer–Hofer–Wysocki (*Math. Z.* 217 (1994)) rather than developing infinite-dimensional `\mathrm{sc}^\infty`-Fredholm gradient-cascade moduli theory in situ — the formalization defines the doubly infinite chain complexes `(C_*, \partial)` directly from those generator boundary formulas (deriving the `m`-oscillator formula in Lemma 6.1 from the non-equivariant ellipsoid differential combined with `T^m`-equivariant lens-space `S^\infty_\infty / \mathbb{Z}_{\mu(\nu)}` and `\mathbb{C}P^\infty_\infty` factor differentials), proves that generator actions and Maslov shifts equal the smooth Tate Rabinowitz action values and quarter Conley–Zehnder indices on `\mathfrak{T}_{\mathbb{C}}` and `\mathfrak{T}^m_{\mathbb{C}^m}`, and proves all homological structure theorems, spectral-number trichotomies, group-ring shift laws, and energy quantization theorems under standard Lean axioms.

## Section-to-Module Mapping

All declarations live in `namespace Papers.arxiv_2609_39951` and are re-exported by `Papers/arxiv_2609_39951.lean`:

| Source section (`arXiv:2609.39951v2`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| **Section 2**: The Rabinowitz action functional (critical-point equations, equation (2.1), involution `I`) | `Papers/arxiv_2609_39951/RabinowitzAction.lean` | `SmoothLoopSpace`, `IsExactSymplecticForm`, `rabinowitzHamVectorField`, `rabinowitzAction`, `IsRabinowitzCriticalPoint`, `hasDerivAt_rabinowitzAction_variation`, `isRabinowitzCriticalPoint_iff_deriv_variation_eq_zero`, `rabinowitzAction_reparamPair`, `rabinowitzAction_involution` |
| **Section 3**: The Tate Rabinowitz action functional (equations (3.1)–(3.3), `\mathfrak{T}_M`, `\mathfrak{A}^H_\kappa`) | `Papers/arxiv_2609_39951/TateRabinowitzAction.lean` | `complexSymplecticForm`, `complexLiouvilleForm`, `planeMomentHamiltonian`, `planeWindingLoop`, `planeCriticalEquiv`, `rabinowitzAction_planeCritical`, `TateSpace`, `tateRabinowitzAction` |
| **Section 4 & Theorem 1.2**: The harmonic oscillator (equations (4.1)–(4.2), Lemmas 4.1–4.3, Proposition 4.4, equation (4.8), Theorem 1.2, Remark 4.5) | `Papers/arxiv_2609_39951/HarmonicOscillator.lean` | `oscillatorTateAction`, `oscillatorTateCriticalEquiv`, `conleyZehnderIndex_oscillatorLinearizedFlowLoop`, `OscillatorChain`, `oscillatorBoundary`, `OscillatorHomology`, `instModuleAddMonoidAlgebraOscillatorHomology`, `mem_range_oscillatorBoundary_of_hasFinitePosSupport`, `notMem_range_oscillatorBoundary_of_hasInfinitePosSupport`, `ker_oscillatorBoundary_even_eq_bot`, `ker_oscillatorRatBoundary_even_ne_bot`, `oscillatorSpectralNumber_eq`, `oscillatorSpectralNumber_shift`, `IsOscillatorQuantizedEnergy`, `oscillator_quantized_energy_iff` |
| **Section 5 & Section 6 (smooth geometry)**: Iterated Tate space `\mathfrak{T}^m_M`, `\mathfrak{A}^H_\kappa`, ellipsoid `\mu_{E,\varpi}`, smooth critical orbits (product decomposition, equation (6.3)) | `Papers/arxiv_2609_39951/IteratedTateAction.lean` | `isExactSymplecticForm_pi`, `RealTorus`, `torusReparamLoop`, `IteratedTateSpace`, `iteratedTateRabinowitzAction`, `multiOscillatorHamiltonian`, `isCompact_and_convex_sublevel_multiOscillatorHamiltonian`, `multiOscillatorIteratedTateAction`, `MultiOscillatorSpectrum.criticalTatePoint`, `MultiOscillatorSpectrum.iteratedTateAction_criticalTatePoint_eq_genAction`, `nonconstMultiOscillatorCriticalEquiv` |
| **Section 6 (period spectrum & counting bounds)**: Shifted lattice `\mathbb{Z} + \frac{m-1}{2}`, ordered spectrum `\Omega_\nu`, staircase maps `\beta^\pm_\nu`, `\Sigma(\ell)`, `\Gamma(\ell)` (equations (6.1)–(6.10)) | `Papers/arxiv_2609_39951/OscillatorSpectrum.lean` | `ShiftedIndex`, `ZeroSumSubgroup`, `MultiOscillatorSpectrum`, `MultiOscillatorSpectrum.canonicalSpectrum`, `MultiOscillatorSpectrum.betaPlus`, `MultiOscillatorSpectrum.betaPlusCosetEquiv`, `MultiOscillatorSpectrum.betaPlus_le_mul_omegaSeq`, `MultiOscillatorSpectrum.mul_omegaSeq_le_betaPlus_add_one`, `MultiOscillatorSpectrum.abs_gammaAux_sub_coord_diff_le` |
| **Section 6 (Floer chain complex & group-ring action)**: Lemma 6.1, `(C_n, \partial)`, `\mathfrak{U}_i`, `\mathbb{Z}[\mathbb{Z}^m]` and `\mathbb{Z}[U]` module structures | `Papers/arxiv_2609_39951/MultiOscillatorComplex.lean` | `MultiOscillatorChain`, `torusLensBoundary`, `MultiOscillatorSpectrum.multiBoundary`, `MultiOscillatorSpectrum.multiBoundary_multiGenMinus`, `MultiOscillatorSpectrum.MultiHomology`, `MultiOscillatorSpectrum.instModuleAddMonoidAlgebraMultiHomology`, `MultiOscillatorSpectrum.instModuleZeroSumHomology` |
| **Section 6 (staircase subcomplex & Proposition 6.2)**: Subcomplex `(B_n, \partial^B)`, `U`-coset decompositions, Proposition 6.2 | `Papers/arxiv_2609_39951/MultiOscillatorStaircase.lean` | `StaircaseChain`, `MultiOscillatorSpectrum.staircaseBoundary`, `MultiOscillatorSpectrum.StaircaseHomology`, `MultiOscillatorSpectrum.chainDecompEquiv`, `MultiOscillatorSpectrum.homologyDecompEquiv`, `MultiOscillatorSpectrum.instSubsingletonMultiHomologyEven`, `MultiOscillatorSpectrum.instNontrivialMultiHomologyOdd` |
| **Section 6 (spectral numbers, Proposition 6.3 & Theorem 1.3)**: Shifted action `\widetilde{\mathfrak{A}}^E_\kappa`, Proposition 6.3, shift law, Theorem 1.3 | `Papers/arxiv_2609_39951/MultiOscillatorSpectral.lean` | `MultiOscillatorSpectrum.shiftedGenAction`, `MultiOscillatorSpectrum.multiSpectralNumber`, `MultiOscillatorSpectrum.staircaseSpectral_isFinite_iff`, `MultiOscillatorSpectrum.multiSpectralNumber_trichotomy`, `MultiOscillatorSpectrum.multiSpectralNumber_shift`, `IsMultiOscillatorQuantizedEnergy`, `multiOscillator_quantized_energy_iff` |
| **Sections 1, 4 & 6 (smooth–Floer bridge, `m = 1` specialization & `\mathbb{C}^2` benchmarks)**: Smooth action identification, reduction of Theorem 1.3 to Theorem 1.2, `\mathbb{C}^2` witnesses | `Papers/arxiv_2609_39951/MultiOscillator.lean` | `MultiOscillatorSpectrum.shiftedGenAction_eq_iteratedTateAction`, `singleOscillatorChainEquiv`, `MultiOscillatorSpectrum.singleOscillatorHomologyEquiv`, `isMultiOscillatorQuantizedEnergy_unitFreqVec_iff`, `twoOscillator_irrational_quantized_benchmark`, `isMultiOscillatorQuantizedEnergy_twoOscIsotropic_iff` |

## Headlines

- **Theorem 1.2** (`Papers.arxiv_2609_39951.oscillator_quantized_energy_iff` in `HarmonicOscillator.lean`):
  For `\hbar > 0`, the Tate Rabinowitz quantized energy values of the single harmonic oscillator are precisely `(n - \tfrac{1}{2})\hbar` for `n \in \mathbb{N}^+`.
- **Theorem 1.3** (`Papers.arxiv_2609_39951.multiOscillator_quantized_energy_iff` in `MultiOscillatorSpectral.lean`):
  For `m \ge 1`, positive frequencies `\varpi_1, \dots, \varpi_m > 0`, and `\hbar > 0`, the Tate Rabinowitz quantized energy values of `m` uncoupled harmonic oscillators are precisely
  $$E_n = \sum_{i=1}^m \bigl(n_i - \tfrac{1}{2}\bigr)\varpi_i \hbar, \qquad n = (n_1, \dots, n_m) \in (\mathbb{N}^+)^m.$$

See `## Formalization Notes` for formalization notes on two intermediate inequalities in the proof of Proposition 6.3.
