# Diagonal Recovery from Noisy Fourier--Hermite Coefficients (`arXiv:2610.15610`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of S. G. Solodky and Y. A. Volynets, *"Diagonal recovery from noisy Fourier--Hermite coefficients: exact orders of the error"* (`arXiv:2610.15610v1`, compiled source `HerMin_20261011_en.tex`, dated `2026-10-11`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms.

## Formalization Notes

Compiled source audited: `HerMin_20261011_en.tex` (`arXiv:2610.15610v1`, dated `2026-10-11`).

No substantive adjustments were required in formalizing the compiled source. Every definition, exponent ($a(s)$, $b(s)$, $\bar{a}(s)$, $a_+(p)$, $\beta$, $\rho$, $e_{\mathrm{tr}}$), logarithmic threshold factor $L_s(N)$, intermediate estimate (Lemma 4.1, Theorem 4.2, Lemmas 4.3–4.6, Theorem 4.7, Remark 4.8, Lemma 5.1, Remark 5.2), numerical parameter evaluation (§6), and main diagonal recovery theorem (Theorem 3.1) holds verbatim as stated in `HerMin_20261011_en.tex` and is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Diagonal recovery from noisy Fourier--Hermite coefficients: exact orders of the error*
- **Author(s)**: S. G. Solodky, Y. A. Volynets
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2610.15610 (`arXiv:2610.15610v1`); arXiv math.NA (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Architecture

All paper-specific declarations are isolated inside `namespace Papers.arxiv_2610_15610` and stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:
- `TauCeti.hermiteFunction`, `TauCeti.hermiteFunctionLp ℝ`, and `TauCeti.hermiteHilbertBasis ℝ` (`TauCeti.Analysis.SpecialFunctions.Hermite.Function.Parseval`) for orthonormal Hermite functions on $\mathbb{R}$;
- `SequenceSpace.WeightedLp s (polyWeight μ) (polyWeight_pos μ) ℝ` (`PaperLib.Analysis.SequenceSpace.WeightedLp`) for the generalized Wiener-type weighted sequence spaces $W_s^\mu$;
- `lp (fun _ : ℕ ↦ ℝ) p` and `ContinuousMap ℝ ℝ` (`C(ℝ, ℝ)`), with the $L^\infty(\mathbb{R})$ norm expressed via `MeasureTheory.eLpNorm g ⊤ volume`.

General, paper-independent Hermite function asymptotics and Muckenhoupt-type estimates are provided in three reusable `PaperLib` leaf modules:
- `PaperLib/Analysis/SpecialFunctions/HermiteAsymptotics/ZeroValues.lean` — exact origin values $h_{2m}(0)$, $h_{2m+1}(0) = 0$, Wallis-type bounds $|h_{2m}(0)| \asymp (2m+1)^{-1/4}$, and Gaussian/Fourier moments;
- `PaperLib/Analysis/SpecialFunctions/HermiteAsymptotics/Muckenhoupt.lean` — Muckenhoupt-type uniform bounds $|h_k(x)| \le C (|x^2 - (2k+1)| + k^{1/3})^{-1/4}$, supremum lower bounds $\|h_k\|_{L^\infty(\mathbb{R})} \asymp k^{-1/12}$, and turning-point level-set counts;
- `PaperLib/Analysis/SpecialFunctions/HermiteAsymptotics/UniformEdgeBulk.lean` — bulk oscillatory lower bounds $|h_k(x)| \ge c k^{-1/4}$ for $|x| \le \sqrt{k}$ and Airy edge asymptotics $|h_k(x)| \ge c k^{-1/12}$ on the turning-point scale $|x - \sqrt{2k+1}| \le c k^{-1/6}$.

## Paper-to-Lean Declaration Map

| Paper Reference (`HerMin_20261011_en.tex`) | Lean Module | Key Declarations (`Papers.arxiv_2610_15610.*`) |
|:--- |:--- |:--- |
| §2.1–§2.2, Eqs. (2.1)–(2.6): Fourier--Hermite coefficients, $W_s^\mu$, and unit ball $W_s^\mu$ | `Defs.lean` | `hermiteCoeff`, `hermiteSeq`, `polyWeight`, `memWeightedWienerSpace`, `toWeightedLp`, `weightedWienerNorm`, `weightedWienerBall` |
| §2.3 & §3, Eqs. (2.8)–(2.11) and (3.1)–(3.4): Diagonal recovery, summation methods $S_N^\nu$, minimax & diagonal errors | `Defs.lean` | `IsThetaMethod`, `fourierMultiplier`, `zygmundMultiplier`, `diagMethod`, `summationMethod`, `diagMethodOp`, `recoveryError`, `minimaxError`, `diagError` |
| §2.2 & §2.4, Eqs. (2.7) and (2.12): Exponents $a(s), b(s), \bar{a}(s), a_+(p), \beta, \rho, e_{\mathrm{tr}}$, log factor $L_s(N)$, optimal truncation $N_*$ | `Defs.lean` | `aExp`, `bExp`, `barAExp`, `aPlusExp`, `logFactor`, `betaExp`, `rhoExp`, `trExp`, `optTruncation` |
| §3, Theorem 3.1 (Eqs. (3.5)–(3.6)): Exact orders of diagonal and minimax recovery | `MainResults.lean` | `diagError_lower_bound`, `minimaxError_lower_bound`, `minimaxError_order`, `thetaMethod_optTruncation_upper`, `main_diagonal_recovery_theorem` |
| §4.1, Lemma 4.1 (Eqs. (4.1)–(4.3)): Pointwise Hermite estimates | `KernelBounds.lean` | `hermiteFunction_supNorm`, `pointwise_hermite_estimates` |
| §4.1, Theorem 4.2 (Eqs. (4.4)–(4.6)): Power kernel $K_{N,q}$ asymptotics | `KernelBounds.lean` | `powerKernel`, `powerKernel_asymp_sum`, `powerKernel_asymp_gt_four`, `powerKernel_asymp_eq_four`, `powerKernel_asymp_lt_four`, `powerKernel_asymp_cases` |
| §4.1, Lemma 4.3 (Eq. (4.7)): Dyadic block estimate | `KernelBounds.lean` | `blockHermiteNorm`, `block_hermite_estimate`, `subblock_hermite_estimate` |
| §4.2, Eq. (4.8): Three-term error decomposition | `UpperBounds.lean` | `summation_error_decomp` |
| §4.2, Lemma 4.4 (Eq. (4.9)): Series convergence and Fourier tail error bound | `UpperBounds.lean` | `hermiteSeriesFun`, `hermiteSeries_uniform_continuous_ae`, `fourier_tail_error_bound` |
| §4.2, Lemma 4.5: Multiplier smoothing error bound | `UpperBounds.lean` | `smoothing_error_bound` |
| §4.2, Lemma 4.6 (Eq. (4.10)): Noise propagation bound | `UpperBounds.lean` | `noise_error_bound_via_powerKernel`, `noise_error_bound` |
| §4.2, Theorem 4.7 (Eq. (4.11)): Accuracy of $\mathcal{S}^\theta$ summation methods | `UpperBounds.lean` | `accuracy_error_bound`, `optTruncation_accuracy_bound` |
| §4.2, Remark 4.8: Comparison with the standard maximum-norm estimation scheme | `KernelBounds.lean`, `UpperBounds.lean` | `sum_hermiteFunction_supNorm_asymp`, `sum_block_hermiteFunction_supNorm_asymp`, `std_scheme_exponent_comparison` |
| §5, Lemma 5.1 (Eqs. (5.1)–(5.5)): Block lower bounds for Hermite sums | `BlockLowerBound.lean` | `blockTestFn`, `blockTestFn_mem_weightedWienerBall`, `blockTestFn_eLpNorm_lower`, `exists_block_hermite_lower_bounds` |
| §5, Remark 5.2: Well-posedness and ill-posedness dichotomy | `MainResults.lean` | `wellPosed_order_delta_of_lt_four_thirds`, `illPosed_strict_exponent_of_gt_four_thirds` |
| §6: Numerical illustration ($s=2, p=2, \mu=4$) | `MainResults.lean` | `numerical_example_s2_p2_mu4_params` |
