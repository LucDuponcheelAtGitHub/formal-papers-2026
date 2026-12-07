# Smoothness of the Survival Probability in Models with a Random Environment

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Platon Promyslov, *"Smoothness of the survival probability in models with a
random environment: the annuity and mixed cases"* (`arXiv:2608.06565v1`, compiled English LaTeX
source `VK2311_arXiv_v1.0.tex`; no mathematical figures,
diagrams, or `anc/` ancillary files appear in the source).

All definitions, lemmas, propositions, theorems, remarks, and explicit witnesses are proved under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional
axioms or `sorry`. One Section 2 remark on scalar non-triviality (`VK2311_arXiv_v1.0.tex:131-134`)
is documented with a counterexample and sharp repair under `## Formalization Notes` below.

## Source & Attribution

- **Title**: *Smoothness of the survival probability in models with a random environment: the annuity and mixed cases*
- **Author(s)**: Platon Promyslov
- **Copyright**: Copyright © 2026 Platon Promyslov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.06565 (`arXiv:2608.06565`, formalized from `arXiv:2608.06565v1` / `VK2311_arXiv_v1.0.tex`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

1. **Section 2 scalar non-triviality sufficiency (`VK2311_arXiv_v1.0.tex:131-134`, `arXiv:2608.06565v1`)**:
   - *Compiled statement*: Section 2 sets up the general mixed model without moment restrictions on `F_i` (`VK2311_arXiv_v1.0.tex:127-128`) and writes: *"In what follows we assume, for every regime $i \in E$, the non-degeneracy of the diffusion, $\sigma_i > 0$, and the non-triviality, $\Phi_i \not\equiv 0$. In the scalar case the condition $a_i > \sigma_i^2 / 2$ is sufficient for the latter; it is equivalent to the integrability of the scale function at infinity, see [Kabanov] for the annuity model."*
   - *Note*: While `σ² / 2 < a` is equivalent to integrability of the jump-free diffusion's scale density at infinity (`Papers.arxiv_2608_06565.integrableOn_Ioi_scaleDeriv_iff`, `Papers.arxiv_2608_06565.scaleFunction_tendsto_iff`) and implies non-triviality in the annuity case where jumps are positive (`Papers.arxiv_2608_06565.scalar_nontrivial_of_support_pos`), in the general scalar mixed model without downward-jump tail bounds `σ² / 2 < a` alone does not prevent almost-sure ruin.
   - *Counterexample*: `Papers.arxiv_2608_06565.scalar_nontriviality_counterexample` (proved under standard Lean axioms) constructs a scalar `RandomEnvModel Unit (PathSpace Unit)` satisfying all Section 2 standing assumptions (`σ = 1 > 0`, `a = 1 > 1/2 = σ²/2`, `c = 0`, `α = 2`, and a probability measure `jumpDist` supported on `ℝ \ {0}` with heavy negative tail `P(Z ≤ -exp(4(m+1))) ≥ 1/(m+1)`) for which `m.survivalProb () u = 0` for every `u : ℝ`.
   - *Sharp repair & downstream impact*: `Papers.arxiv_2608_06565.scalar_nontrivial_of_bdd_below` establishes the sufficient condition `σ² / 2 < a` together with a lower bound on jump sizes (`∃ B ≥ 0, jumpDist i (Iio (-B)) = 0`), guaranteeing `∃ u₀ > 0, 0 < m.survivalProb i u₀` (covering both the annuity case `scalar_nontrivial_of_support_pos` and all finite-support Section 6 witnesses). Downstream Section 6 results requiring non-triviality (`survivalProb_pos_of_nontrivial_of_nonneg_drift`, `survZeroLimit_pos_of_pos_drift`, `survZeroLimit_pos_iff_jumpDist_Ioi_pos_of_zero_drift`, `prop_counterexample_of_pos_drift`) retain the standing non-triviality assumption `∃ u₁ > 0, 0 < m.survivalProb i u₁`, and every section of the paper is realized by concrete non-vacuous witnesses (`exists_nontrivial_twoRegime_model`, `exists_annuity_smooth_survival_witness`, `exists_mixed_nontrivial_smooth_survival_witness`, `exists_nonconstant_annuity_orderReduction_witness`, `exists_posDrift_twoPoint_nonC2_counterexample`, `exists_zeroDrift_twoPoint_nonC2_counterexample`, `exists_zeroDrift_negAtom_smooth_witness`).

## Module Map

- **Root export**: `Papers/arxiv_2608_06565.lean` (`Papers.arxiv_2608_06565`)
- **Paper modules (`Papers/arxiv-2608.06565/`)**:
  - `Convolution.lean`: jump convolution operator `jumpConvolutionTerm`, continuity criteria (`lem:convolution`), negative-atom jump decomposition, and non-differentiability witnesses (`rem:nodiff`).
  - `OrderReduction.lean`: exponential and mixed-exponential jump measures, differential annihilators `D_±`, and third/fourth-order ODE reductions (`prop:order`).
  - `Environment.lean`: Markov generator regime environment `RegimeEnv`, total event rate, coupling operator `couplingOperator`, mark distribution, and affine path shift properties.
  - `PathwiseProcess.lean`: pathwise regime-switching affine jump-diffusion trajectory `capitalPath` and comparison lemmas.
  - `Model.lean`: filtered Brownian model `RandomEnvModel`, ruin time `ruinTime`, survival probability `survivalProb`, monotonicity, measurability, and right-hand zero limit `survZeroLimit`.
  - `PathRenewal.lean`: canonical path space `PathSpace` and measurable event-sequence projections.
  - `Renewal.lean`: monotonicity/measurability of `couplingOperator` and the first-event killed-diffusion renewal formula (`survivalProb_eq_integral_firstEvent`, `survivalProb_eq_integral_killed_coupling`).
  - `MarkovRegime.lean`: Borel measurability of `theta`, continuous-time Markov transition law `P(θ_t = j | θ_0 = i) = exp(t Λ)_{ij}` (`probReal_theta_eq_exp`), and infinitesimal generator derivative (`tendsto_probReal_theta_sub_div`).
  - `JumpPointMeasure.lean`: jump point measure `jumpPointMeasure` (`π(dt, dz)`), local finiteness and finite-sum integral formula, predictable compensator `α_{θ_t} F_{θ_t}(dz) dt` (`lintegral_jumpPointMeasure_prod`), and single-regime Poisson random measure characterization (`isPoissonRandomMeasure_jumpPointMeasure_of_subsingleton`).
  - `InterEventSDE.lean`: inter-event Brownian Itô SDE `dY_t = (a_i Y_t + c_i) dt + σ_i Y_t dW_t` (`isItoProcess_preEvent_diffusion`), left-hand limit `X^{i,u}_{τ_{n+1}-}`, and càdlàg jump identity at arrival times (`capitalProcess_at_arrivalTime`).
  - `NonTriviality.lean`: canonical path-space realization `canonicalRandomEnvModel`, Feller scale-function integrability criterion, sharp scalar non-triviality for bounded-below jumps, general mixed-jump counterexample (`scalar_nontriviality_counterexample`), and coupled two-regime witness.
  - `Representation.lean`: resolvent representation `Φ_i = K_i[H_i(Φ)]` (`lem:repr`), `C^1`/`C^2`/ODE inversion (`lem:LtoC`), unconditional `C^1(0, ∞)` regularity, and one-sided second-derivative jump bridge.
  - `AnnuityMixed.lean`: annuity smoothness (`thm:annuity_case`), mixed-case smoothness (`thm:mixed_case`), negative-drift condition `Φ_i(0+) = 0`, multi-regime IDE system, scalar order-reduction corollaries, and two-regime non-vacuity witnesses.
  - `Counterexample.lean`: time-one Markov lower bound, positivity of `Φ` and `Φ(0+)` under `c ≥ 0` / `c > 0`, second-derivative jump formula and failure of `C^2` at an isolated negative atom (`prop:counterexample`, `eq:jump`), zero-drift integral characterization of `Φ(0+)`, and concrete two-point (`twoPointJumpDist`) and negative-atom witnesses.
  - `AsymptoticsAndCorollaries.lean`: 1-to-1 assembly of `lem:asymptotics`, literal `L^∞(0, ∞)` (`MemLp f ⊤`) resolvent mapping (`lem:LtoC`), `t > 0` ruin-time equivalence (`survivalProb_eq_probReal_forall_gt_zero`), non-life order reduction (`survivalProb_orderReduction_nonlife`), non-constant annuity witness (`exists_nonconstant_annuity_orderReduction_witness`), and positive-drift counterexample (`prop_counterexample_of_pos_drift`).
- **Reusable diffusion library (`PaperLib/Probability/Diffusion/AffineResolvent/`)**:
  - `Kummer.lean`, `Fundamental.lean`, `Asymptotics.lean`, `Wronskian.lean`, `Green.lean`, `Resolvent.lean`, `KilledDiffusion.lean`: Kummer/Tricomi confluent hypergeometric solutions, fundamental eigenfunctions `affineEigenUp`/`affineEigenDown`, zero/infinity asymptotics (`lem:asymptotics`, `eq:psi_asympt`), Liouville Wronskian identity (`eq:liouville`), Green kernel `affineGreenKernel` (`eq:green`), resolvent operator `affineResolventOp`, and killed-diffusion representation.

## Source Coverage

| Compiled Section / Label | Lean Module & Key Declarations | Notes |
| :--- | :--- | :--- |
| §2 (`s2`, `eq:dP`), `RandomEnvModel`, `Φ_i`, `H_i(Φ)` | `Environment.lean`, `PathwiseProcess.lean`, `Model.lean`, `PathRenewal.lean`, `Renewal.lean`, `MarkovRegime.lean`, `JumpPointMeasure.lean`, `InterEventSDE.lean`, `NonTriviality.lean`, `AsymptoticsAndCorollaries.lean`: `RegimeEnv`, `capitalPath`, `RandomEnvModel`, `probReal_theta_eq_exp`, `jumpPointMeasure`, `lintegral_jumpPointMeasure_prod`, `isPoissonRandomMeasure_jumpPointMeasure_of_subsingleton`, `isItoProcess_preEvent_diffusion`, `capitalProcess_at_arrivalTime`, `survivalProb`, `survivalProb_eq_probReal_forall_gt_zero`, `monotone_survivalProb`, `measurable_survivalProb`, `tendsto_survivalProb_zero`, `couplingOperator`, `canonicalRandomEnvModel` | Exact §2 construction, CTMC transition law, jump compensator, and inter-event Itô SDE; scalar `a > σ²/2` note in `## Formalization Notes`. |
| §2 scalar non-triviality (`VK2311_arXiv_v1.0.tex:131-134`) | `NonTriviality.lean`: `integrableOn_Ioi_scaleDeriv_iff`, `scaleFunction_tendsto_iff`, `scalar_nontrivial_of_bdd_below`, `scalar_nontrivial_of_support_pos`, `scalar_nontriviality_counterexample`, `exists_nontrivial_twoRegime_model` | Counterexample for unrestricted negative jumps; repaired for bounded-below/positive-support jumps. |
| §3 `lem:asymptotics`, `eq:psi_asympt`, `eq:liouville` | `PaperLib.Probability.Diffusion.AffineResolvent.{Fundamental,Asymptotics,Wronskian}` & `AsymptoticsAndCorollaries.lean`: `lem_asymptotics`, `contDiffOn_and_ode_affineEigenUp`, `contDiffOn_and_ode_affineEigenDown`, `isBigO_affineEigenUp_zero_of_neg`, `tendsto_affineEigenDown_zero_of_neg`, `tendsto_affineEigenUp_zero_of_pos`, `tendsto_affineEigenDown_zero_of_pos`, `tendsto_affineEigenDown_zero_of_nonneg`, `affineWronskian_neg`, `affineWronskian_eq_liouville` | Proved via Tricomi/Kummer integral representations for all signs of `c`, with 1-to-1 assembly in `lem_asymptotics`. |
| §3 `lem:convolution` (i)–(iii) | `Convolution.lean`: `jumpConvolutionTerm`, `continuousAt_jumpConvolutionTerm_of_support_pos`, `continuousAt_jumpConvolutionTerm_of_no_atom`, `continuousAt_jumpConvolutionTerm_of_tendsto_zero`, `continuousAt_jumpConvolutionTerm` | Full continuity criteria on `(0, ∞)`. |
| §3 `rem:nodiff` | `Convolution.lean`: `remark_nodiff_dirac`, `remark_nodiff_atomless`, `remark_nodiff_counterexample` | Witnesses for failure of differentiation under the integral sign. |
| §4 `prop:order`, `eq:general_scalar` | `OrderReduction.lean`: `scalarIDELHS`, `nonlifeThirdOrderLHS`, `annuityThirdOrderLHS`, `mixedFourthOrderLHS`, `orderReduction_nonlife`, `orderReduction_annuity`, `orderReduction_mixed`; `AnnuityMixed.lean` & `AsymptoticsAndCorollaries.lean`: `survivalProb_orderReduction_nonlife`, `survivalProb_orderReduction_annuity`, `survivalProb_orderReduction_mixed`, `exists_nonconstant_annuity_orderReduction_witness` | 3rd- and 4th-order ODE reductions plus model specializations across non-life, annuity, and mixed cases. |
| §5 `eq:green`, `lem:repr`, `lem:LtoC`, `eq:resolvent_ode` | `PaperLib.Probability.Diffusion.AffineResolvent.{Green,Resolvent,KilledDiffusion}`, `Representation.lean` & `AsymptoticsAndCorollaries.lean`: `survivalProb_eq_affineResolventOp`, `contDiffOn_one_resolvent`, `contDiffOn_two_resolvent`, `affineDiffOp_resolvent_eq`, `contDiffOn_one_resolvent_of_memLp`, `contDiffOn_two_resolvent_of_memLp`, `affineDiffOp_resolvent_eq_of_memLp`, `contDiffOn_one_survivalProb` | Holds for arbitrary drift `c_i : ℝ` and arbitrary jump law `F_i`, including literal `MemLp f ⊤` versions. |
| §5 `thm:annuity_case` | `AnnuityMixed.lean`: `thm_annuity_case`, `exists_annuity_smooth_survival_witness` | `C²(0, ∞)` smoothness plus two-regime witness. |
| §6 `thm:mixed_case` & Condition `(B)` for `c_i < 0` | `AnnuityMixed.lean`: `survZeroLimit_eq_zero_of_neg_drift`, `thm_mixed_case`, `thm_mixed_case_of_no_neg_atom_or_neg_drift`, `exists_mixed_nontrivial_smooth_survival_witness` | Smoothness under `(A)` or `(B)` plus coupled witness. |
| §6 `prop:counterexample`, `eq:jump`, `c > 0 ⇒ Φ(0+) > 0` | `Counterexample.lean` & `AsymptoticsAndCorollaries.lean`: `timeOneMarkov_lower`, `survivalProb_pos_of_nontrivial_of_nonneg_drift`, `survZeroLimit_pos_of_pos_drift`, `eq_jump`, `prop_counterexample`, `prop_counterexample_of_pos_drift` | Explicit second-derivative jump and `¬ ContDiffOn ℝ 2`. |
| §6 `c = 0` Remark & `½ δ_{-b} + ½ δ_b` witness | `Counterexample.lean`: `survZeroLimit_eq_integral_Ioi_of_zero_drift`, `survZeroLimit_pos_iff_jumpDist_Ioi_pos_of_zero_drift`, `twoPointJumpDist`, `exists_posDrift_twoPoint_nonC2_counterexample`, `exists_zeroDrift_twoPoint_nonC2_counterexample`, `exists_zeroDrift_negAtom_smooth_witness` | Covers both `c = 0, Φ(0+) > 0` non-`C²` and `c = 0, Φ(0+) = 0` `C²` cases. |
| §6 multi-regime IDE system | `AnnuityMixed.lean`: `survivalProb_satisfies_ide_at`, `survivalProb_satisfies_ide`, `survivalProb_satisfies_ide_of_annuity`, `survivalProb_satisfies_scalarIDELHS` | Multi-regime IDE system and scalar `[Subsingleton E]` reduction. |

## Verification

Verified with scoped `lake build`, Lean linter and module-system checks: zero `sorry`s, zero linter warnings, and all declarations depend exclusively on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
