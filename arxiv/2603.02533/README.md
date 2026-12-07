# Functional Properties of the Focal-Entropy (`arXiv:2603.02533v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Functional Properties of the Focal-Entropy* by Jaimin Shah, Martina
Cardone, and Alex Dytso (`arXiv:2603.02533v1`). All formalized definitions, propositions, lemmas,
theorems, corollaries, and boundary-case witnesses reside in namespace `Papers.arxiv_2603_02533`,
re-exported by [`Papers/arxiv_2603_02533.lean`](Papers/arxiv_2603_02533/), and are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero
custom axioms.

## Source & Attribution

- **Title**: *Functional Properties of the Focal-Entropy*
- **Author(s)**: Jaimin Shah, Martina Cardone, Alex Dytso
- **Copyright**: Copyright © 2026 Jaimin Shah, Martina Cardone, Alex Dytso (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.02533 (`arXiv:2603.02533v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Open-Conjecture Boundary

- **Proved theory (Sections 1–4 and Appendices A–C)**: All mathematical definitions, propositions,
  theorems, corollaries, lemmas, and analytical examples in `AISTATS_arXiv_v2.tex`
  (`arXiv:2603.02533v1`) are formalized and proved under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`), respecting the paper's standing finite-entropy assumption
  (Section 3.2, line 475: $H(P_X) < \infty$).
- **Open Conjecture 1 (`conj:S3`, Section 4.3)**: The ternary no-over-suppression conjecture
  ($|\mathcal{S}| = 3 \implies p_{\gamma,a} < p_{\min}$ for all $\gamma > 0$) is explicitly stated as
  an open conjecture in the source paper and is defined as a `Prop` predicate
  `ternaryNoOversuppressionConjecture` (together with its universe-polymorphic characterization
  `ternaryNoOversuppressionConjecture_iff_forall`) without postulating any axiom. Unconditional
  partial results (`ternary_regime_first_diff_nonneg`, `ternary_lowerRoot_lt_min_of_uniform`,
  `ternary_lowerRoot_lt_min_iff_third_diff_neg`, `ternary_lowerRoot_lt_min_of_second_diff_nonneg`)
  and the $|\mathcal{S}| = 4$ over-suppression counterexample (`oversuppressionExamplePMF` at
  $\gamma = 1/5$ from Appendix C.5) are proved under standard Lean axioms.
- **Boundary refinements**: Four small-support / boundary refinements relative to
  `arXiv:2603.02533v1` (at $\gamma = 0$, on $|\mathcal{S}| = 1$, on non-uniform fixed points for
  $|\mathcal{S}| = 4$, and equality on uniform distributions) are documented and accompanied by
  compiling witnesses in [Formalization Notes](#formalization-notes) and [`Counterexamples.lean`](Papers/arxiv_2603_02533/Counterexamples.lean).
- **Empirical validation (Section 5 and Appendix D)**: Numerical NN/MNIST experiment plots
  contain no mathematical definitions, propositions, lemmas, theorems, or corollaries.

## Shared Upstream Carriers

- Real Lambert $W_0$ and $W_{-1}$ branches:
  `PaperLib.Analysis.SpecialFunctions.LambertW`,
  `PaperLib.Analysis.SpecialFunctions.LambertWBranches`
- Majorization, descending rearrangement, and Schur-concavity:
  `PaperLib.Analysis.Convex.Majorization`,
  `PaperLib.Analysis.Convex.SchurConcave`
- Shannon entropy, Rényi entropy, cross-entropy, and KL divergence:
  `PaperLib.InformationTheory.Entropy.Shannon`,
  `PaperLib.InformationTheory.Renyi.Entropy`,
  `PaperLib.InformationTheory.SeparableCode.EntropyBound`,
  `TauCeti.InformationTheory.KullbackLeibler.Finite`
- Sign variations: `Mathlib.Data.List.SignVariations`, `TauCeti.Data.List.SignVariations`

## Section-to-Module Mapping

| Source Section / Appendix | Module | Main Declarations |
| :--- | :--- | :--- |
| Sec. 1 (`def:FocalLoss`), Sec. 2, App. A | [`FocalLoss.lean`](Papers/arxiv_2603_02533/FocalLoss.lean) | `logLoss`, `focalLoss`, `focalLossDeriv`, `focalLossDerivInv`, `phiFocal`, `kappaFocal`, `wConst`, `phiFocalPeak`, `phiFocal_le_phiFocal_one_sub_div_two` |
| Sec. 1 (`def:FocalEntropy`), Secs. 3.1–3.2, App. B.1–B.4 | [`FocalEntropy.lean`](Papers/arxiv_2603_02533/FocalEntropy.lean) | `focalEntropy`, `focalEntropyReal`, `focalEntropy_antitoneOn_gamma`, `focalEntropy_convexOn_gamma`, `tendsto_focalEntropy_rpow_inv_sSup`, `tendsto_focalEntropy_rpow_inv_finset_sup'`, `tendsto_focalEntropy_rpow_inv_infinite`, `focalEntropy_lt_top_iff_crossEntropy_lt_top`, `focalEntropy_liminf_le_of_tendsto_measure`, `focalEntropy_strictConvex_right`, `focalEntropy_not_weakly_continuous_nat` |
| Sec. 3.3, App. B.5–B.6 (`thm:MinimizationFocalEntropy`, `cor:ConseqTheorem1`, Eq. (24)) | [`FocalMinimizer.lean`](Papers/arxiv_2603_02533/FocalMinimizer.lean) | `focalNormFunc`, `focalAlphaStar`, `focalOptim`, `focalEntropy_ge_focalOptim_add_sub`, `focalEntropy_focalOptim_le`, `focalOptim_eq_of_focalEntropy_le`, `focalOptim_mono_of_le`, `focalOptim_eq_self_iff`, `focalOptim_eq_self_iff_uniform_of_encard_le_three`, `focalOptim_inverse_formula` |
| Sec. 3.4, App. B.7–B.8 (`prop:BoundsAlpha`, Rem. 4, `prop:binary-focal-minimizer`) | [`FocalMinimizerBounds.lean`](Papers/arxiv_2603_02533/FocalMinimizerBounds.lean) | `supportMinProb`, `supportMaxProb`, `focalAlphaStar_le_sSup_phiFocal`, `supportMinProb_mul_le_focalAlphaStar`, `phiFocal_supportMaxProb_le_focalAlphaStar`, `focalOptim_not_idempotent`, `binaryPowerLawProb`, `binary_focalOptim_bounds`, `binaryPowerLawProb_diff_le` |
| Sec. 4.1, App. C.1 (`eq:PGmmaStar0Inft`) | [`OptimizerAsymptotics.lean`](Papers/arxiv_2603_02533/OptimizerAsymptotics.lean) | `supportHarmonicMean`, `focalOptim_sub_inv_card_isBigO`, `tendsto_focalOptim_inv_card`, `focalAlphaStar_asymptotics_isBigO` |
| Sec. 4.2, App. C.2 (`lemma:Roots`, `lem:minimum_num_sign_change`, `thm:Signdi`, `cor:NumberOfSignChanges`) | [`ThreeBins.lean`](Papers/arxiv_2603_02533/ThreeBins.lean) | `focalLowerRoot`, `focalUpperRoot`, `focalPointwiseDiff`, `supportSortedProb`, `supportSortedOptimProb`, `supportDiffVec`, `one_le_signVariations_supportDiffVec`, `signVariations_supportDiffVec_bounds`, `signVariations_focalPointwiseDiff_infinite_bounds` |
| Secs. 4.3–4.4, App. C.3–C.7 (`prop:binary_regime`, `conj:S3`, `prop:ternary_regime`, `prop:SuffCond1Pa=0`, `thm:SuffCondGammaMajor`, `prop:SuffCond1Positive`) | [`OversuppressionRegime.lean`](Papers/arxiv_2603_02533/OversuppressionRegime.lean) | `binary_lowerRoot_lt_min`, `binary_regime_strict_of_nonuniform`, `ternaryNoOversuppressionConjecture`, `ternary_regime_first_diff_nonneg`, `oversuppressionExamplePMF`, `oversuppressionExample_min_lt_lowerRoot`, `focalLowerRoot_eq_zero_of_max_mul_deriv_lt_one`, `focalLowerRoot_lt_supportMinProb_of_kappa_lt`, `focalGammaZero`, `focalUpperRoot_lt_supportMaxProb_of_gammaZero_lt` |
| Sec. 4.5, App. C.8 (`prop:Majorization`, `cor:SchurConvexity`) | [`Majorization.lean`](Papers/arxiv_2603_02533/Majorization.lean) | `focalOptim_majorizedBy_support`, `focalOptim_majorizedBy_fintype`, `isSchurConcaveOn_shannonSum`, `pmfShannonEntropy_le_focalOptim_of_finite`, `pmfRenyiEntropy_le_focalOptim_of_finite`, `klDiv_focalOptim_uniformFintype_le`, `discreteKLDiv_focalOptim_uniform_le` |
| Sec. 4.6, App. C.9–C.11 (`lemma:Prophgamma`, `prop:RelatEntropyRelation`, `prop:MinFocalCrossRel`) | [`RelativeEntropy.lean`](Papers/arxiv_2603_02533/RelativeEntropy.lean) | `focalLogPartition`, `focalTiltedPMF`, `focalRho`, `focalRatioPMF`, `focalLogPartition_strictMonoOn`, `focalLogPartition_le`, `focalEntropy_add_focalLogPartition_eq_shannon_add_klDiv`, `focalEntropyReal_eq_focalRho_mul_klDiv_add_shannon`, `sub_iInf_focalEntropy_nonneg_and_le` |
| Boundary witnesses & joint non-vacuity | [`Counterexamples.lean`](Papers/arxiv_2603_02533/Counterexamples.lean) | `focalLossDeriv_zero_range_counterexample`, `phiFocal_zero_boundary_witness`, `nonuniform_fin6_zero_boundsAlpha_eq`, `pure_bool_no_focalAlphaStar`, `exists_nonuniform_fin4_focalOptim_eq_self`, `uniform_fin6_boundsAlpha_eq`, `uniform_fin5_roots_coalesce`, `uniform_bool_binary_and_gammaZero_witness`, `intendedTernaryPMF_joint_nonvacuity` |

## Verification

Verified on the full umbrella target `Papers.arxiv_2603_02533`:
- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system 'Papers.arxiv_2603_02533'`
- `lake exe axioms --module 'Papers.arxiv_2603_02533'` (standard Lean axioms `propext`,
  `Classical.choice`, `Quot.sound` only)

## Formalization Notes

All line numbers and labels below refer to the compiled LaTeX source
`AISTATS_arXiv_v2.tex` (`arXiv:2603.02533v1`). All boundary-case
witnesses are constructed on canonical `PMF` and `ℝ` carriers satisfying the paper's standing
finite-entropy assumption (`AISTATS_arXiv_v2.tex`, line 475) and are proved under standard Lean
axioms in [`Papers/arxiv_2603_02533/Counterexamples.lean`](Papers/arxiv_2603_02533/Counterexamples.lean).

### 1. Analytical Properties and Bounds at $\gamma = 0$ (Sections 2 and 3.4)

- **Source location**: `prop:AnalyticalPropFocalLossInverse` (ll. 378–397, Eq. (13)),
  `prop:properties_of_phi_gamma` (ll. 405–433, Properties 1, 2, and 4), and `prop:BoundsAlpha`
  Bullet 3 (ll. 629–633, Eq. (29)).
- **Statement discrepancy**:
  1. Proposition 2 asserts that $(\mathsf{L}_\gamma')^{-1} : (-\infty, 0) \to (0, 1)$ is well
     defined for $\gamma \ge 0$, satisfies $(\mathsf{L}_\gamma')^{-1}(0^-) = 1$, and equals
     $-1/t$ at $\gamma = 0$. At $\gamma = 0$, however, $\mathsf{L}_0'(p) = -1/p$ maps $(0, 1)$
     bijectively onto $(-\infty, -1)$ rather than $(-\infty, 0)$, so $-1/2 \in (-\infty, 0)$ lies
     outside its range and $\lim_{t \to 0^-} (-1/t) = +\infty \ne 1$.
  2. Proposition 3 states Properties 1–5 for all $\gamma \ge 0$. At $\gamma = 0$, $\phi_0(p) =
     -p \mathsf{L}_0'(p) = 1$ identically on $(0, 1)$, so $\lim_{p \to 1^-} \phi_0(p) = 1 \ne 0$,
     $\phi_0$ is constant rather than strictly monotone on $\gamma > \kappa(p)$ or $\gamma <
     \kappa(p)$, and $\arg\max_{p \in (0, 1)} \phi_0(p)$ is the entire interval $(0, 1)$ rather
     than a unique point $p_0^+$.
  3. Proposition 8 Bullet 3 (Eq. (29)) states strict inequalities $\phi_\gamma(p_{\min}) <
     \alpha_\gamma^\star < \phi_\gamma(p_{\max})$ for $\gamma < \kappa(p_{\max})$. Even for a
     non-uniform full-support distribution on `Fin 6` with weights
     $(1/5, 1/5, 1/5, 1/5, 3/20, 1/20)$ (where $p_{\min} = 1/20 < 1/5 = p_{\max} < \mathrm{w}$,
     so $0 < \kappa(p_{\max})$), at $\gamma = 0$ one obtains $\phi_0(p_{\min}) = \alpha_0^\star =
     \phi_0(p_{\max}) = 1$. Thus Eq. (29) requires $0 < \gamma$ as well as non-uniformity.
- **Lean witness**: `focalLossDeriv_zero_range_counterexample`,
  `phiFocal_zero_boundary_witness`, and `nonuniform_fin6_zero_boundsAlpha_eq`.
- **Sharp formalization**: `focalDerivUpper γ := if γ = 0 then -1 else 0` tracks the exact upper
  endpoint of the range of `focalLossDeriv γ` on $(0, 1)$ in `FocalLoss.lean` (`mapsTo_focalLossDeriv`,
  `surjOn_focalLossDeriv`, `tendsto_focalLossDerivInv_nhdsLT`), strict monotonicity and
  maximizer uniqueness of $\phi_\gamma$ take the sharp hypothesis `0 < γ`, and the strict bounds
  in Proposition 8 Bullet 3 (`phiFocal_supportMinProb_lt_focalAlphaStar`,
  `focalAlphaStar_lt_phiFocal_supportMaxProb` in `FocalMinimizerBounds.lean`) take both `0 < γ`
  and `supportMinProb P hS < supportMaxProb P hS`.

### 2. Point-Mass Distributions ($|\mathcal{S}| = 1$)

- **Source location**: `thm:MinimizationFocalEntropy` (ll. 515–534, Eq. (19)),
  `eq:PGmmaStar0Inft` (ll. 711–720, Eq. (35)), `lemma:Prophgamma` Property 1 (ll. 997–1004), and
  `prop:RelatEntropyRelation` (ll. 1008–1030, Eq. (69)).
- **Statement discrepancy**: When $P_X = \delta_{x_0}$ is a Dirac mass ($|\mathcal{S}| = 1$),
  $P_\gamma^\star = P_X$ remains the unique minimizer of $H_\gamma(P_X, \cdot)$, but for every
  $\gamma > 0$ and $\alpha > 0$ the normalization sum satisfies $F(\alpha) =
  (\mathsf{L}_\gamma')^{-1}(-\alpha) < 1$, so no finite multiplier $0 < \alpha_\gamma^\star <
  \infty$ solves $F(\alpha) = 1$ (leaving Eq. (35)'s $\alpha_\gamma^\star$ expansion without a
  finite $\alpha_\gamma^\star$). In addition, $h_\gamma(\delta_{x_0}) = \log(1^{0^\gamma}) = 0$
  for all $\gamma \ge 0$ (constant rather than strictly increasing in Lemma 3 Property 1), and the
  normalizing constant $\rho_\gamma(\delta_{x_0}, \delta_{x_0}) = 0$ vanishes for every
  $\gamma > 0$ in Eq. (69) whenever $Q_X(X) = 1$ $P_X$-a.s.
- **Lean witness**: `pure_bool_no_focalAlphaStar`,
  `pure_bool_focalOptim_and_supportHarmonicMean`, and
  `pure_bool_focalLogPartition_const_and_focalRho_zero` on `PMF.pure true : PMF Bool`.
- **Sharp formalization**: Theorems involving `focalAlphaStar` (for $\gamma > 0$) and strict
  monotonicity of `focalLogPartition` take `P.support.Nontrivial` ($|\mathcal{S}| \ge 2$),
  `focalOptim γ P = P` is proved unconditionally for subsingleton support
  (`focalOptim_of_subsingleton`), and Eq. (69) characterizes `0 < focalRho γ P Q` via
  `focalRho_pos_iff`.

### 3. Non-Uniform Fixed Point and Zero Sign Changes for $|\mathcal{S}| = 4$

- **Source location**: `cor:ConseqTheorem1` Property 3 (l. 590), `lem:minimum_num_sign_change`
  (ll. 757–759), and `cor:NumberOfSignChanges` (ll. 823–827).
- **Statement discrepancy**: Corollary 1 Property 3 asserts that $P_\gamma^\star = P_X$ if and only
  if $\gamma = 0$ or $P_X$ is uniform on $\mathcal{S}$, and Lemma 1 / Corollary 2 conclude that
  whenever $P_X$ is non-uniform and $\gamma > 0$, the difference sequence $\{d_i\}$ has at least
  one sign change. In fact, Eq. (20) gives $P_\gamma^\star = P_X$ if and only if $\gamma = 0$ or
  $\phi_\gamma(P_X(x))$ is constant on $\mathcal{S}$. Because $\phi_\gamma$ is unimodal on
  $(0, 1)$, constancy forces uniformity whenever $|\mathcal{S}| \le 3$, whereas for
  $|\mathcal{S}| = 4$ and $\gamma = 1$, there exists $b \in (1/4, 1/3)$ with $\phi_1(1 - 3b) =
  \phi_1(b)$, yielding a full-support non-uniform distribution $P_X = (b, b, b, 1 - 3b)$ on
  `Fin 4` with $P_1^\star = P_X$ and $d = 0$ ($0$ sign variations).
- **Lean witness**: `exists_nonuniform_fin4_focalOptim_eq_self`.
- **Sharp formalization**: `focalOptim_eq_self_iff` gives the exact equivalence with constancy of
  `phiFocal γ` on `P.support`, `focalOptim_eq_self_iff_uniform_of_encard_le_three` establishes the
  source equivalence for $|\mathcal{S}| \le 3$, and Lemma 1 / Corollary 2 (`one_le_signVariations_supportDiffVec`,
  `signVariations_supportDiffVec_bounds`) take `focalOptim γ P ≠ P`.

### 4. Strictness on Uniform Distributions (Sections 3.4, 4.2, 4.3, 4.4)

- **Source location**: `prop:BoundsAlpha` Bullet 3 (ll. 629–634, Eq. (29)), `lemma:Roots`
  (ll. 765–772), `prop:binary_regime` (ll. 833–836), and `prop:SuffCond1Positive` (ll. 919–927).
- **Statement discrepancy**:
  1. Proposition 8 Eq. (29) writes strict inequalities $\phi_\gamma(p_{\min}) < \alpha_\gamma^\star
     < \phi_\gamma(p_{\max})$ for $\gamma < \kappa(p_{\max})$, and Remark 3 (ll. 637–639) itself
     notes that the bounds collapse to equality when $P_X$ is uniform (as on `PMF.uniformFintype
     (Fin 6)` with $\gamma = \kappa(1/6)/2 > 0$); as documented in Section 1, strictness also
     requires $0 < \gamma$ (`nonuniform_fin6_zero_boundsAlpha_eq`).
  2. Lemma 2 asserts $p_{\gamma,b} \in (p_\gamma^+, 1)$ strictly. On `PMF.uniformFintype (Fin 5)`
     with $\gamma = \kappa(1/5) > 0$, $p_\gamma^+ = 1/5$ and $\alpha_\gamma^\star =
     \phi_\gamma(p_\gamma^+)$, so $p_{\gamma,a} = p_{\gamma,b} = p_\gamma^+$ coalesce at $p_\gamma^+$.
  3. Proposition 11 asserts $d_2 < 0$ for all binary distributions with $\gamma > 0$, and
     Proposition 15 asserts $p_{\max} > p_{\gamma,b}$ and $d_1 > 0$ for $\gamma > \gamma_0(|\mathcal{S}|)$.
     On `PMF.uniformFintype Bool` ($|\mathcal{S}| = 2$, $p_{\max} = 1/2$) at $\gamma = 2 > 1 =
     \gamma_0(2)$, we have $P_2^\star = P_X$, $p_{2,b} = p_{\max} = 1/2$, and $d = 0$, so only the
     non-strict bounds $d_1 \ge 0$, $d_2 \le 0$, and $p_{\gamma,b} \le p_{\max}$ hold without a
     non-uniformity assumption.
- **Lean witness**: `uniform_fin6_boundsAlpha_eq`, `uniform_fin5_roots_coalesce`, and
  `uniform_bool_binary_and_gammaZero_witness`.
- **Sharp formalization**: Strict inequalities are proved under `supportMinProb P hS <
  supportMaxProb P hS` (or non-uniformity), while non-strict inequalities are proved for all
  distributions (including uniform ones).
