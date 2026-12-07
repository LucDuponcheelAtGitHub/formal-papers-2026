# On Anti-Confinement Estimates for Self-Repelling Random Walks (`arXiv:2602.14497`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two minor statement discrepancies identified while formalizing the compiled source `main.tex` (`arXiv:2602.14497`) by Tobias Schmidt and Mark Sellke, together with compiling Lean 4 counterexamples in [`Errata.lean`](Papers/arxiv_2602_14497/Errata.lean) and brief formalization notes.

### Statement Discrepancies (with Compiling Counterexamples)

#### 1. Closed vs. open half-line in the GKS basic function class

- **Source location**: `main.tex`, lines 562–578 (`\label{thm:gks}`, defining `\mathcal{F}_0`).
- **Note**: The text defines `f \in \mathcal{F}_0` by requiring `f : \mathbb{R} \to \mathbb{R}` to be "increasing and non-negative on `(0, \infty)` and even or odd." When the symmetric single-coordinate step measure `\nu` has an atom at `0`, imposing monotonicity only on the open half-line `(0, \infty)` allows `f(0) > f(x)` for `x > 0`.
- **Counterexample ([`Errata.lean`](Papers/arxiv_2602_14497/Errata.lean))**: Take the symmetric, compactly supported probability measure
  $$\nu = \frac{1}{2}\delta_0 + \frac{1}{4}\delta_1 + \frac{1}{4}\delta_{-1}$$
  (`errataThreePointMeasure`), `T = 2`, `d = 1`, `\alpha = 1`, `errataEvenShortRangeCoeff` (`q = 2`, `c_{2,2} = 1`), `f(\varphi) = \mathbf{1}_{\{\varphi(0,0) = 0\}}` (`errataZeroIndicator`), and `g(\varphi) = |\varphi(0,0)|`. Both `1_{\{0\}}` and `|\cdot|` satisfy `IsOpenHalfLineGKSBasicFun` (since `1_{\{0\}} \equiv 0` on `(0, \infty)` and is even), yet `f \cdot g \equiv 0` while both expectations are strictly positive, yielding negative covariance (`openHalfLine_gks_cov_counterexample`, `not_forall_openHalfLine_gks_cov`).
- **Resolution**: Requiring nonnegativity and monotonicity on the closed half-line `[0, \infty)` (`ProbabilityTheory.IsGKSBasicFun` in [`RealSpinGinibre.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/StatisticalMechanics/RealSpinGinibre.lean)) ensures `\lambda(\{0\} \times (0, \infty))` behavior in Simon's duplication argument works identically at `0`, and restores `\label{thm:gks}` unconditionally (`perturbedWalk_gks_cov` in [`Model.lean`](Papers/arxiv_2602_14497/Model.lean)).

#### 2. Time-horizon guard `2 \le T` in odd-interaction ballisticity

- **Source location**: `main.tex`, lines 442–450.
- **Note**: The proposition assumes an odd `q` and odd `\ell` with `c_{\ell, 2} > 0`, and asserts that there exists `c > 0` such that `\mathbb{E}^{\hat{\mathbb{P}}_{\alpha, T}}[x_T^i] \ge c T` and `\mathbb{E}^{\hat{\mathbb{P}}_{\alpha, T}}[\|x_T\|^2] \ge c^2 T^2` for all `T \in \mathbb{N}` (`T \ge 1`). When `T = 1`, the Hamiltonian sums over `0 \le i < j \le 1`, so only `j - i = 1` appears; if the lag-`1` potential vanishes (`c_{i,1} = 0`), the lag-`2` coefficient `c_{\ell, 2} > 0` never enters `\hat{\mathbb{P}}_{\alpha, 1}`, leaving `x_1 = \phi_1` centered by symmetry of `\nu`.
- **Counterexample ([`Errata.lean`](Papers/arxiv_2602_14497/Errata.lean))**: For `\nu` equal to the standard Rademacher law, `\alpha = 1`, `d = 1`, and `errataOddShortRangeCoeff` (`q = 1`, `deg(2) = 1`, `deg(t) = 0` for `t \ne 2`, `c_{1,2} = 1`), all stated odd-interaction hypotheses hold (`errataOddShortRangeCoeff_hypotheses`), yet `shortRangeHamiltonian` vanishes identically at `T = 1` (`shortRangeHamiltonian_errataOddShortRangeCoeff_one`) and `\mathbb{E}[x_1^0] = 0` (`odd_interaction_T_eq_one_counterexample`).
- **Resolution**: Restricting the conclusion to `2 \le T` (and `1 \le d` for the norm-square bound, corresponding to `d \in \mathbb{N}_{>0}` in the paper) yields the faithful theorem `odd_interaction_ballistic` in [`ShortRange.lean`](Papers/arxiv_2602_14497/ShortRange.lean).

### Formalization & Scope Notes

- **Asymptotic `limsup` codomain (`\label{thm:short_range}`, `main.tex` line 427)**: In [`ShortRange.lean`](Papers/arxiv_2602_14497/ShortRange.lean), `short_range_diffusion_lower_bound` interprets `\limsup_{T \to \infty} \frac{1}{dT} \mathbb{E}[\|x_T\|^2]` in `EReal` so that superdiffusive or ballistic growth (where `\frac{1}{dT}\mathbb{E}[\|x_T\|^2]` may be unbounded above) behaves faithfully without falling back to real-valued default values; the stronger eventual bound `\forall^\infty T,\; C e^{a \zeta \alpha} \le \frac{1}{dT}\mathbb{E}[\|x_T\|^2]` is also proved directly (`short_range_diffusion_eventually_ge`).
- **Positivity range of `\alpha_*(c)`, critical boundary `\alpha = \alpha_*(c)`, and general step laws (`\label{lemma:Vn_growth}` lines 1065–1108, `\label{thm:long_range_superdiffusive_behavior}` line 465, `683`)**: While the explicit threshold formula `\alpha_*(c) = 2^c \operatorname{arctanh}(2^c - 1)` in the proof of `\label{lemma:Vn_growth}` is positive specifically for `c \in (0, c_{\mathrm{crit}})` (`vn_growth`), the stated existential conclusion (`\exists \alpha_0 > 0, \forall \alpha > \alpha_0, V_n \to \infty`) holds for all `c < c_{\mathrm{crit}}` (`vn_growth_exists_pos`). At the critical coupling `\alpha = \alpha_*(c)`, the abstract sequence `V_n = 2^{c(n-1)}` stays below `2^{c_{\mathrm{crit}} n}`, so `long_range_superdiffusive_behavior_srw` in [`LongRange.lean`](Papers/arxiv_2602_14497/LongRange.lean) recovers strict exponential excess by retaining the omitted middle adjacent-pair term `(x_3 - x_1)^2` at `T = 4`. Finally, [`Superdiffusive.lean`](Papers/arxiv_2602_14497/Superdiffusive.lean) establishes the full general-`\nu` statement `long_range_superdiffusive_behavior` for all `\alpha \ge \alpha_*(c)` with uniform constant `C > 0` (`long_range_1d_quad_rademacher_pos`), alongside the Wells-rescaled dyadic bound `long_range_superdiffusive_behavior_wells_dyadic`.

## Source & Attribution

- **Title**: *On Anti-Confinement Estimates for Self-Repelling Random Walks*
- **Author(s)**: Tobias Schmidt, Mark Sellke
- **Copyright**: Copyright © 2026 Tobias Schmidt, Mark Sellke (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.14497 (`arXiv:2602.14497v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results in Sections 1–4 of the compiled LaTeX source (`main.tex`, `arXiv:2602.14497`) are formalized in Lean 4 with zero `sorry`s and solely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms. Both the general real-spin Ginibre–GKS correlation inequalities and Wells' reduction to scaled Rademacher spins are proved in full in the shared prerequisite modules:

- [`PaperLib/Probability/StatisticalMechanics/RealSpinGinibre.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/StatisticalMechanics/RealSpinGinibre.lean): real-spin Ginibre–GKS inequalities (`IsGKSBasicFun`, `IsGKSConeFun`, `gksTiltMeasure`, `gksTiltMeasure_expect_mul_ge`, `gksTiltMeasure_expect_mono`).
- [`PaperLib/Probability/StatisticalMechanics/WellsInequality.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/StatisticalMechanics/WellsInequality.lean): Wells' domination inequality comparing arbitrary compactly supported symmetric step laws to scaled Rademacher spins (`scaledRademacherMeasure`, `IsGKSMonomialConeFun`, `wells_gksTiltMeasure_ge`).

Two minor statement-level hypotheses clarified during formalization are documented with compiling counterexamples in `## Formalization Notes` and [`Errata.lean`](Papers/arxiv_2602_14497/Errata.lean):
1. The GKS basic function class in `\label{thm:gks}` (`IsGKSBasicFun`) requires monotonicity and nonnegativity on `[0, \infty)` rather than `(0, \infty)` when the step measure `\nu` has an atom at `0`.
2. The odd-interaction ballistic lower bound (`odd_interaction_ballistic`) requires horizon `T \ge 2` when the pair potential is supported only at temporal separation `t \ge 2`.

In addition:
- The asymptotic short-range diffusivity lower bound (`short_range_diffusion_lower_bound`) states the `\limsup_{T \to \infty}` bound in `EReal` alongside the stronger eventual bound (`short_range_diffusion_eventually_ge`), avoiding boundedness artifacts in `ℝ` when the walk is superdiffusive or ballistic.
- The long-range superdiffusivity theorem is proved with uniform constant `C > 0` over all `\alpha \ge \alpha_*(c)` and `T \ge 1`: for the simple random walk via the paper's dyadic variance recursion (`long_range_superdiffusive_behavior_srw`), and for arbitrary symmetric compactly supported step laws `\nu \ne \delta_0` at all `\alpha \ge \alpha_*(c)` without extra rescaling restrictions (`long_range_superdiffusive_behavior` in [`Superdiffusive.lean`](Papers/arxiv_2602_14497/Superdiffusive.lean), alongside the Wells-rescaled dyadic counterpart `long_range_superdiffusive_behavior_wells_dyadic`).

## Module Layout & Result Map

| Module | Source correspondence | Key declarations (`Papers.arxiv_2602_14497`) |
|:--- |:--- |:--- |
| [`../arxiv-2602.14497.lean`](Papers/arxiv_2602_14497/) | Umbrella re-export | Imports all six paper modules |
| [`Model.lean`](Papers/arxiv_2602_14497/Model.lean) | Sections 1–2 | `walkPos`, `walkDisp`, `walkEndpoint`, `ShortRangeCoeff`, `perturbedWalkMeasure`, `longRangeWalkMeasure`, `perturbedWalk_gks_cov`, `oneDim_suffices`, `oneDim_suffices_longRange`, `omitting_interactions`, `perturbedWalk_ge_nnWalk1D`, `wells_inequality_perturbedWalk`, `wells_inequality_longRangeWalk` |
| [`ShortRange.lean`](Papers/arxiv_2602_14497/ShortRange.lean) | Sections 1 & 3 | `nnQuadHamiltonian1D`, `nnQuadMeasure1D`, `short_range_prob_exponential_decay`, `short_distance_probability`, `short_range_diffusion_eventually_ge`, `short_range_diffusion_lower_bound`, `odd_interaction_ballistic` |
| [`LongRange.lean`](Papers/arxiv_2602_14497/LongRange.lean) | Sections 1 & 3 (`\label{eq:csat-def}`, SRW `\label{thm:long_range_superdiffusive_behavior}`) | `cCrit`, `alphaStar`, `vnSeq`, `vn_growth`, `vn_growth_exists_pos`, `gamma_square_polynomial_positivity`, `gamma_two_suffices`, `dyadicNormVar_succ_ge`, `long_range_superdiffusive_behavior_1d_quad`, `long_range_superdiffusive_behavior_srw` |
| [`Superdiffusive.lean`](Papers/arxiv_2602_14497/Superdiffusive.lean) | Section 1 (`\label{thm:long_range_superdiffusive_behavior}` for arbitrary symmetric compactly supported `\nu \ne \delta_0`, uniform `C > 0` for all `\alpha \ge \alpha_*(c)`) | `long_range_1d_quad_rademacher_pos`, `long_range_superdiffusive_behavior`, `long_range_superdiffusive_behavior_wells_dyadic` |
| [`ConvexTilt.lean`](Papers/arxiv_2602_14497/ConvexTilt.lean) | Sections 3 & 4 (`\label{lemma:AB-tanh_bound}`, extreme points of `S_{V^2}`) | `ratio_extreme_attained`, `symmetricMomentSet`, `symmetricMomentSet_extreme_at_most_two_abs`, `minimiser_is_two_point`, `minimiser_is_two_point_eq_iff`, `twoBlockTiltMeasure`, `ab_tanh_bound`, `ab_tanh_bound_variance` |
| [`Errata.lean`](Papers/arxiv_2602_14497/Errata.lean) | Counterexamples & joint non-vacuity witnesses | `IsOpenHalfLineGKSBasicFun`, `openHalfLine_gks_cov_counterexample`, `not_forall_openHalfLine_gks_cov`, `odd_interaction_T_eq_one_counterexample`, `shortRange_nonvacuity_witness` |
