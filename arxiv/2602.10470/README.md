# Formalization of `arXiv:2602.10470v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Revisiting Superlinear Convergence of Proximal Newton-Like Methods to Degenerate Solutions* by Ching-pei Lee and Stephen J. Wright (`arXiv:2602.10470v1`), verified entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems and zero `sorry`s.

## Source & Attribution

- **Title**: *Revisiting Superlinear Convergence of Proximal Newton-Like Methods to Degenerate Solutions*
- **Author(s)**: Ching-pei Lee, Stephen J. Wright
- **Copyright**: Copyright © 2026 Ching-pei Lee, Stephen J. Wright (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.10470 (`arXiv:2602.10470v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized content**: Formalizes all mathematical definitions, intermediate estimates, lemmas, propositions, theorems, corollaries, convergence regime remarks, and algorithms from Sections 1–4 and Appendices A–B of `degeneratePN_new.tex` (`arXiv:2602.10470v1`), including direct first-principles proofs of the cited convex-analytic and variational tools (`[DruL16a]` Theorem 3.5, `[TseY09a]` Lemma 3, `[BecT09a]` Lemma 2.3, `[LeeW19a]` (34), `[MorO15a]` Theorem 3.4 via Ekeland's variational principle and Moreau–Rockafellar calculus, and `[XiaLWZ16a]` Lemma 3.5), as well as unconditional non-degenerate joint-hypothesis witness theorems covering Algorithm 1, Algorithm 2, Algorithm 3, and the local/uniform-continuity theorems.

## Formalization Notes

Two statement discrepancies in `degeneratePN_new.tex` (`arXiv:2602.10470v1`) are resolved via sharp repaired theorems together with compiling counterexamples under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in [SmoothCase.lean](Papers/arxiv_2602_10470/SmoothCase.lean):

1. **Objective-gap exponent index in `eq:super2` (`lemma:unit2` and `cor:smooth`)** (`degeneratePN_new.tex:1353–1354`, inherited in `cor:smooth` at `degeneratePN_new.tex:1588`, `arXiv:2602.10470v1`):
   - In `eq:super2`, the third convergence-rate display writes $F(x_{t+1}) - F^* = O\big((F(x_{t+1}) - F^*)^{1+s}\big)$ with $x_{t+1}$ on both sides rather than $x_t$ on the right-hand side. Whenever $F(x_{t+1}) > F^*$ for all $t$ and $F(x_{t+1}) \to F^*$ with $s > 0$, no constant $C > 0$ can satisfy $F(x_{t+1}) - F^* \le C (F(x_{t+1}) - F^*)^{1+s}$ eventually. The paper's own derivation at `degeneratePN_new.tex:1468–1470` proves the intended bound $F(x_{t+1}) - F^* = O\big((F(x_t) - F^*)^{1+s}\big)$.
   - **Counterexamples**: `Papers.arxiv_2602_10470.erratum_eq_super2_counterexample` (Algorithm 2 on $H = \mathbb{R}$ with $f(z) = z^2 / 2$, $\Psi \equiv 0$, $L = 2$, $\delta = 2$, $q = 1$, $x_0 = 1/4$) and `Papers.arxiv_2602_10470.erratum_cor_smooth_counterexample` (Algorithm 3 on $H = \mathbb{R}$ with $L = 1$, $\delta = 2$, $q = 1$, $x_0 = 1/4$) verify all standing and local hypotheses of `lemma:unit2` and `cor:smooth`, respectively, while refuting the literal $(F(x_{t+1}) - F^*)^{1+s}$ right-hand side.
   - **Repaired theorems**: `Papers.arxiv_2602_10470.lemma_unit2`, `Papers.arxiv_2602_10470.lemma_unit2_of_eq_delta` ([GlobalUnitStep.lean](Papers/arxiv_2602_10470/GlobalUnitStep.lean)), `Papers.arxiv_2602_10470.cor_smooth`, and `Papers.arxiv_2602_10470.cor_smooth_delta_two` ([SmoothCase.lean](Papers/arxiv_2602_10470/SmoothCase.lean)) establish both the repaired $(F(x_t) - F^*)^{1+s}$ `IsBigO` bound and `Optimization.ConvergesQSuperlinearlyTo (fun t ↦ F (x t) - F^*) 0`.

2. **Omitted step-growth and exponent hypotheses in `cor:smooth`** (`degeneratePN_new.tex:1581–1590`, `arXiv:2602.10470v1`):
   - Corollary `cor:smooth` asserts eventual unit step acceptance ($\alpha_t = 1$) and superlinear convergence (`eq:super2`) under `eq:qmetricmono` ($q \in (0, 1]$) and `eq:ineqmono`, without restating `lemma:unit2`'s conditions $\delta > 0$ and $\|\tilde{p}_t\|^{2+\delta} = o(d_t^{(q+1)/q})$ (along with $\theta \le 1$ and $\delta \le 2$ from `lemma:global`, or the sufficient condition `eq:delta` such as $\delta = 2$ when $q \le 1$). Since `alg:newton1` (`degeneratePN_new.tex:1560`) allows any $\delta \ge 0$, taking $\delta = 0$ can prevent unit step sizes from ever being accepted, causing superlinear convergence to fail even for the repaired $(F(x_t) - F^*)^{1+s}$ bound.
   - **Counterexample**: `Papers.arxiv_2602_10470.erratum_cor_smooth_missing_hp_o_counterexample` constructs an `IsAlg3Trace` instance on $H = \mathbb{R}$ ($f(z) = z^2 / 2$, $L = 1$, $\beta = 1/2$, $\gamma = 3/4$, $\delta = 0$, $\rho = \theta = q = p = 1$, $x_0 = 1/8$) satisfying every hypothesis of `cor:smooth` (including $\theta \le 1$, $\delta \le 2$, $q \le 1$, and `eq:ineqmono`), where $\alpha_t = 1/2$ for all $t \ge 0$ and both eventual unit-step acceptance and superlinear convergence of $d_t$, $\|\nabla f(x_t)\|$, and $f(x_t) - f^*$ fail.
   - **Repaired theorems**: `Papers.arxiv_2602_10470.cor_smooth` explicitly includes `hp_o : ‖xtilde t - x t‖ ^ (2 + δ) =o[atTop] (d t ^ ((q + 1) / q))` (along with $\theta \le 1$ and $\delta \le 2$), while `Papers.arxiv_2602_10470.cor_smooth_delta_two` discharges `hp_o` unconditionally in the $\delta = 2, q \le 1$ regime highlighted at `degeneratePN_new.tex:1334–1337`.

## Module Map

| Module | Contents | Source Sections |
| :--- | :--- | :--- |
| [Defs.lean](Papers/arxiv_2602_10470/Defs.lean) | Hölder/modulus Taylor remainders, subadditivity `O`-preservation, `fbStep`, `fbResNorm`, `solSet`, `HasHolderErrorBound`, `HasHolderDerivOn`, `inexactStep`, `inexactResNorm`, `exactNextIterate`, `lem:rtbound` (`fbResNorm_le_norm_sub_of_stop`), proximal/subdifferential bridges, quadratic models, `IsInexactFBSeq`, Algorithm 1/2/3 specs | Sec. 1–4, App. A–B |
| [VariationalTools.lean](Papers/arxiv_2602_10470/VariationalTools.lean) | Direct proofs of `[DruL16a]` Thm 3.5 (`eq:rtosubgrad`), `[TseY09a]` Lem 3 (`eq:RL`), `[BecT09a]` Lem 2.3 (`eq:pgbound`), `eq:pg`, `eq:easy`, `[LeeW19a]` (34), `eq:subdiff`, `[MorO15a]` Thm 3.4 (`eq:sharp`), `[XiaLWZ16a]` Lem 3.5, and subproblem quadratic decrease | Sec. 1, Sec. 3–4 |
| [LocalRates.lean](Papers/arxiv_2602_10470/LocalRates.lean) | Single-step and sequence bounds (`oneStep_ptmono`, `oneStep_rsuper`, `oneStep_ytmono`, `lemma_ptmono`, `lemma_ytmono`), residual sublevel ball trapping (`ball_trap_holder_pos`), and `eq:pbmono` (`oneStep_pbmono`) | Sec. 2 (`lemma:ptmono`, `lemma:ytmono`, `eq:pbmono`) |
| [LocalConvergence.lean](Papers/arxiv_2602_10470/LocalConvergence.lean) | Local Q-superlinear (`thm_supermono`), R-superlinear (`thm_supermono2`), and strong iterate convergence (`thm_iterate`), plus convergence regime characterizations (`ex_ratesmono_item1`–`ex_ratesmono_item3`) | Sec. 2 (`thm:supermono`, `thm:supermono2`, `thm:iterate`, `ex:ratesmono`) |
| [GlobalConvergence.lean](Papers/arxiv_2602_10470/GlobalConvergence.lean) | Domain preservation (`alg2_psi_ne_top`), backtracking termination (`alg2_backtrack_terminates`), step-size bound (`lemma_ls`), global convergence (`lemma_global`, `alg2_mapClusterPt_mem_solSet`), and exponent conditions (`eq_delta_suffices`, `eq_so1_of_delta_two`) | Sec. 3 (`lemma:ls`, `lemma:global`, `eq:so1`, `eq:delta`) |
| [GlobalUnitStep.lean](Papers/arxiv_2602_10470/GlobalUnitStep.lean) | Algorithm 1 trace & asymptotic unit-step convergence under both `thm:supermono` and `thm:supermono2` (`IsAlg1Trace`, `alg1_local_unit_step`, `alg1_eventually_unit_step_of_tendsto`, `alg1_local_unit_step_of_ineqmono2`, `alg1_eventually_unit_step_of_tendsto_of_ineqmono2`), eventual unit-step & repaired superlinear objective/residual/distance convergence for Algorithm 2 (`lemma_unit2`, `lemma_unit2_of_eq_delta`), and fast arbitrary directions (`cor_unit3`) | Sec. 3 (`alg:gdnm`, `lemma:unit2`, `cor:unit3`) |
| [SmoothCase.lean](Papers/arxiv_2602_10470/SmoothCase.lean) | Smooth unconstrained specialization (`Ψ ≡ 0`, `alg:newton1`): `alg3_backtrack_terminates`, `alg3_lsbound`, `alg3_globalconv`, `cor_smooth`, `cor_smooth_delta_two`, and compiling counterexamples (`erratum_eq_super2_counterexample`, `erratum_cor_smooth_counterexample`, `erratum_cor_smooth_missing_hp_o_counterexample`) | Sec. 4 (`alg:newton1`, `cor:smooth`) |
| [UniformContinuity.lean](Papers/arxiv_2602_10470/UniformContinuity.lean) | Superlinear convergence and strong iterate convergence when `q = 1` and `DA` is uniformly continuous (`oneStep_unicont`, `cor_cont`) | App. A (`cor:cont`, `eq:damp`, `eq:omegas`) |
| [NonVacuityWitnesses.lean](Papers/arxiv_2602_10470/NonVacuityWitnesses.lean) | Unconditional non-degenerate joint-hypothesis witnesses (`nonvacuity_composite_l1_witness` on nonsmooth $\ell_1$-regularized quadratic optimization, `nonvacuity_smooth_witness` on smooth unconstrained optimization, and `nonvacuity_alg1_witness` for Algorithm 1) | Sec. 1–4, App. A |

## Verification

- All modules live inside `namespace Papers.arxiv_2602_10470` and use canonical shared carriers from `Mathlib`, `TauCeti`, and `PaperLib` (monotone operators, resolvents, Moreau–Yosida proximal operators, subdifferentials, Lipschitz gradients, and Q-/R-superlinear convergence predicates).
- Verified with `lake build`, `runLinter --no-build 'Papers.arxiv_2602_10470'`, and `module-system 'Papers.arxiv_2602_10470'` (axioms: `propext`, `Classical.choice`, `Quot.sound`).
