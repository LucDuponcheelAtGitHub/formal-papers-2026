# Non-Unique Solutions to the Periodic gKdV Equation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of *Non-unique solutions to the periodic gKdV equation* by
Nicholas Gismondi, Kunyi (Mark) Ma, Mandon Pathak, and Alexandru F. Radu (`arXiv:2606.06916`,
2026-06-05), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with
zero `sorry`s.

## Scope

- **Open Conjecture**: The unconditional local well-posedness conjecture for $k$-gKdV ($k \ge 3$)
  from Section 1.3 (`gkdv.tex`, L365–367) is defined as a canonical `Prop` in
  `PaperLib.Analysis.PDE.PeriodicGkdv` (`PeriodicGKdV.GKdVUnconditionalLWPConjecture`).
- **Formalization notes**: Two minor indexing issues in the source preprint (`def:projs` L520 starting the
  dyadic shell sum at $k = 1$ instead of $k = 0$, and `\eqref{eq:support_cond}` L1280 at $q = 0$
  with $\epsilon_1 = 1/2$) are formally witnessed and repaired without changing any headline
  theorem; see `## Formalization Notes`.

## Module Map

### Shared Foundation (`PaperLib/`)

| Module | Contents |
| --- | --- |
| `PaperLib.Analysis.PDE.PeriodicGkdv` | Real-valued periodic Sobolev spaces `RealCircleSobolev s`, smooth periodic time-compactly-supported test functions `SmoothPeriodicTimeTestFun T`, classical weak $k$-gKdV solutions (`IsClassicalGKdVWeakSol`, `IsClassicalGKdVWeakSolInHs`), threshold $s_k = \frac{1}{2} - \frac{1}{k}$, and `GKdVUnconditionalLWPConjecture`. |

### Paper Modules (`Papers/arxiv_2606_06916/`, `namespace Papers.arxiv_2606_06916`)

| Module | Source Correspondence (`gkdv.tex`) | Key Declarations |
| --- | --- | --- |
| `Defs.lean` | `\label{eq:gkdv}`, Sec. 6.1–6.3, App. | `IsAbsSummableProduct`, `nonZeroFourierProd`, `IsWeakSingularGKdVSol`, `IsWeakSingularDispersiveSol`, `IsRelaxedGKdVSol`, `IsWeakStationaryGKdVSol`, `IsWeakSingularStationaryGKdVSol`, `IsChristCutoffSeq` |
| `LittlewoodPaley.lean` | `\label{def:projs}`, `\label{lem:proj}` (L505–536) | `lpProj`, `lpProj_eLpNorm_le`, `lpProj_lp_tendsto`, `lpProjPaperDef_unitCircleCos_ne`, `lpProj_two_pow_unitCircleCos` |
| `WienerSpace.lean` | Sec. 2.1 `\label{sec:wws}`, `\label{lem:pseudo_diff_cont_Wiener}` (L566–769) | `dotWienerNorm`, `dotWienerSTNorm`, `wienerNorm`, `wienerSTNorm`, `peetre_dot_ineq`, `SmoothSpacetimeFun.wienerSTNorm_zero_mul_le`, `SmoothPeriodicFun.dotWienerNorm_mul_le`, `SmoothSpacetimeFun.dotWienerSTNorm_mul_le` |
| `IntermittentSlab.lean` | Sec. 2.2 `\label{subsec:intermittency}`, `\label{lem:freq_proj_rho}` (L774–849) | `intermittentSlab`, `intermittentSlab_eLpNorm_le`, `realFourierCoeff_intermittentSlab`, `intermittentSlab_highFreq_tsum_le`, `slabProfileHat_discrete_conv_le` |
| `Increment.lean` | Sec. 5.1–5.3 `\label{subsec:param}`, Items 1–3 (L1081–2126) | `stageIncrement`, `stageAntideriv`, `stageIncrement_eLpNorm_le`, `stageIncrement_dotSobolev_le`, `exists_N_freq_annulus`, `support_cond_fails_at_q_zero`, `item3_eLpNorm_one_lower_step` |
| `ErrorEstimates.lean` | Sec. 5.4 Item 4 ($E_D, E_N, E_O, E_T$), Sec. 6.2–6.3 (L2127–2429) | `dispErrorSymbol_dotWienerST_le`, `nashError_dotWienerST_le`, `exists_N_oscError_small`, `tempError_dotWienerST_le`, `exists_N_nextErrorDispersive_item4`, `exists_N_nextError_item4` |
| `AbsSummability.lean` | Sec. 5.5 `\label{subsec:i5}`, Item 5 (L2431–3352) | `afSum`, `zfSum`, `pureErrorCoeff`, `pureErrorCoeff_le_one`, `afSum_stageIncrement_k_le`, `afSum_stageIncrement_le`, `zfSum_stageIncrement_le`, `exists_A_and_N_item5_step` |
| `ConvexIntegrationStep.lean` | Sec. 4 `\label{prop:ind}` (L938–991) | `IsRelaxedDispersiveSol`, `relaxedDispersive_weak_identity`, `inductive_proposition_dispersive`, `inductive_proposition` |
| `ConvexIntegration.lean` | Sec. 1.4 `\label{thm:main}`, Sec. 4 proof (L992–1077), Sec. 6.2 `\label{sec:gBO-variant}`, Sec. 6.3 `\label{sec:other-dispersive-variants}` | `non_uniqueness_dispersive`, `non_uniqueness_gkdv`, `non_uniqueness_gkdv_k2`, `non_uniqueness_gkdv_ge3`, `non_uniqueness_gbo`, `non_uniqueness_molinet_tanaka`, `non_uniqueness_mixed_dispersive`, `non_uniqueness_fifth_order_kdv` |
| `StationaryRigidity.lean` | Sec. 6.1 `\label{thm:stat-gkdv-rig}` (L3432–3489) | `stationary_gkdv_integrated_weak`, `exists_contDiff_of_weak_second_deriv`, `stationary_gkdv_rigidity` |
| `StationaryFlexibility.lean`, `StationaryAbsSummability.lean`, `StationaryFlexibilityMain.lean` | Sec. 6.1 `\label{thm:stat-gkdv-flex}` (L3491–3525) | `IsRelaxedStat`, `statIncrement_Lk_lower`, `statNextError_dotWiener_eventually_le`, `stationary_gkdv_flexibility`, `stationary_gkdv_flexibility_sobolev` |
| `Appendix.lean` | Appendix `\label{sec:appendix}`: `\label{lem:mean-conservation}`, `\label{prop:singular-implies-classical}` (L3987–4393) | `weakSingularGKdVSol_mean_conservation`, `absolute_implies_paraproduct`, `absolute_implies_christ_cutoff`, `weakSingularGKdVSol_implies_classical_of_mem_Lp`, `weakSingularGKdVSol_implies_classical_k_two`, `weakSingularGKdVSol_implies_classical_gt_half` |

## Formalization Notes

Source: Nicholas Gismondi, Kunyi (Mark) Ma, Mandon Pathak, and Alexandru F. Radu,
*Non-unique solutions to the periodic gKdV equation*, `arXiv:2606.06916` (`gkdv.tex`, 2026-06-05).

### 1. Littlewood–Paley low-pass projector index (`\label{def:projs}`, `gkdv.tex` L520)

- **Printed statement**: In Definition `def:projs` (`gkdv.tex`, L520), the low-pass projector
  $\mathbb{P}_{\le 2^j}$ is written as summing the dyadic shell multipliers $\varphi_k(\xi) =
  \varphi(2^{-k}\xi)$ from $k = 1$ to $j$ together with the zero-frequency mode $\xi = 0$:
  $$\mathbb{P}_{\le 2^j} f = \hat{f}(0) + \sum_{k=1}^{j} \mathbb{P}_{2^k} f.$$
  Since $\varphi$ is supported in $\{\frac{6}{7} \le |\xi| \le 2\}$ (with $\varphi(\xi) = 1$ on
  $\{1 \le |\xi| \le \frac{12}{7}\}$), every shell with $k \ge 1$ vanishes at $|\xi| = 1$ (as
  $|2^{-k} \cdot 1| \le \frac{1}{2} < \frac{6}{7}$), so this formula annihilates the modes
  $\xi = \pm 1$ for every $j \ge 0$ and fails to recover low-frequency functions such as
  $\cos(2\pi x)$.
- **Formal counterexample**: In `Papers/arxiv_2606_06916/LittlewoodPaley.lean`,
  `lpCutoffPaperMult_one_eq_zero`, `lpProjPaperDef_unitCircleCos`, and
  `lpProjPaperDef_unitCircleCos_ne` verify on the smooth periodic function
  `unitCircleCos x = cos(2π x)` that the printed $k = 1$ projector gives
  `lpProjPaperDef j unitCircleCos = 0 ≠ unitCircleCos` for every `j : ℕ`.
- **Formalization**: Starting the dyadic shell sum at $k = 0$ (equivalently defining the low-pass
  multiplier directly via the radial bump $\chi(\xi / (2 \Lambda))$) includes the $|\xi| = 1$
  shell and restores $\mathbb{P}_{\le 2^j}(\cos(2\pi x)) = \cos(2\pi x)$ for all $j \ge 0$
  (`lpCutoffMult_two_pow_one`, `lpProj_two_pow_unitCircleCos`), as well as $L^p$ strong
  convergence (`lpProj_lp_tendsto`) and uniform $L^p$ boundedness (`lpProj_eLpNorm_le`).

### 2. Stage-0 frequency-support upper inequality (`\eqref{eq:support_cond}`, `gkdv.tex` L1280)

- **Printed statement**: In Section 5.1 (`\label{subsec:param}`, L1081), the intermittency
  parameters are set to $\epsilon_q = 2^{-q}$ and $\gamma_q = 1 + \epsilon_q$, with
  $\nu_{q+1} = \lambda_{q+1}^{\gamma_{q+1}}$ and $\mu_{q+1} = \lambda_{q+1}^{\epsilon_{q+1}}$.
  In Section 5.3 (`\eqref{eq:support_cond}`, L1280), the frequency support of $w_{q+1}$ is bounded
  above by requiring
  $$2(\nu_{q+1} + \mu_{q+1}^{1/2}) < \lambda_{q+1}^{3/2}.$$
  At $q = 0$, however, $\epsilon_1 = 2^{-1} = \frac{1}{2}$ gives $\gamma_1 = \frac{3}{2}$ and
  $\nu_1 = \lambda_1^{3/2}$, so $2(\nu_1 + \mu_1^{1/2}) = 2\lambda_1^{3/2} + 2\mu_1^{1/2} >
  \lambda_1^{3/2}$ for every $\lambda_1 > 0$.
- **Formal counterexample**: In `Papers/arxiv_2606_06916/Increment.lean`,
  `support_cond_fails_at_q_zero` proves
  `stageLam 0 N ^ (3 / 2) < 2 * (stageNu 0 N + stageMuSqrt 0 N)` for every `N : ℕ`.
- **Formalization**: Shifting the intermittency exponent index by one at stage $q \to q + 1$ so that
  $\epsilon_{\text{stage}} = 2^{-(q+2)} \le \frac{1}{4}$ (hence $\gamma_{\text{stage}} \le
  \frac{5}{4} < \frac{3}{2}$ for all $q \ge 0$) makes `\eqref{eq:support_cond}` hold for every
  $q \ge 0$ (`exists_N_freq_annulus` in `Increment.lean`), preserving the exact verbatim frequency
  annulus $2\lambda_{q'-1}^{3/2} < |\xi| < \lambda_{q'}^{3/2}$ of Proposition `prop:ind` Item 3
  for all $q' \ge 0$ (`inductive_proposition_dispersive` and `inductive_proposition` in
  `ConvexIntegrationStep.lean`).

## Source & Attribution

- **Title**: *Non-unique solutions to the periodic gKdV equation*
- **Author(s)**: Nicholas Gismondi, Kunyi, Ma, Mandon Pathak, Alexandru F. Radu
- **Copyright**: Copyright © 2026 Nicholas Gismondi, Kunyi, Ma, Mandon Pathak, Alexandru F. Radu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.06916 (`arXiv:2606.06916v1`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
