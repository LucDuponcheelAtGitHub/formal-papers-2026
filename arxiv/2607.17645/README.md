# Macroscopic Multistability and Bifurcations in Theta-Neuron Networks with Distributed Delays

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lavinia Bîrdac, Alexandru Fikl, Eva Kaslik, and Raluca Mureșan,
*Macroscopic Multistability and Bifurcations in Theta-Neuron Networks with Distributed Delays*
(`arXiv:2607.17645`, July 2026).

## Scope & Verification Status

All compiled mathematical definitions, propositions, remarks, examples, and proofs in
`article_theta.tex` (Sections 2–5 and Appendices A–B) are formalized
in `Papers/arxiv_2607_17645/` and proved **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero external megatheorems and zero open-conjecture axioms.

* **Numerical simulations and discussion**: Section 6 (graphical synthesis figures), Section 7
  (numerical trajectory/basin plots), and Section 8 (concluding prose) contain illustrative plots
  and discussion rather than formal theorems. Concrete intended-domain parameter witnesses sampling
  all four quadrants of the $(\kappa, \eta)$-plane (including Table 1 Set 2) are formally verified
  in `Papers/arxiv_2607_17645/Witnesses.lean`.

## Formalization Notes

* **Parity restriction on fourth-quadrant type 1 Hopf branches** (Section 4.3,
  `\eqref{eq:kappa.eta.system}` and `\eqref{eq:kappa.eta.dirac}`,
  `article_theta.tex:968-993, 1051-1063`, `arXiv:2607.17645`): when deriving the parametric Hopf
  curves $\Gamma_{\mathrm{H},n}^{(1)}(l_\tau)$ at the lower-semicircle equilibrium
  $z_a^\star = e^{i\phi^\star}$ ($\phi^\star \in (-\pi, 0)$) in the fourth quadrant
  ($\kappa > 0$, $\eta < 0$), dividing the real and imaginary parts in `\eqref{eq:real.imag.parts}`
  (`article_theta.tex:950-957`) gives $\tan(a(\nu)) < 0$ across all intervals
  $I_n = a^{-1}((\frac{\pi}{2} + n\pi, \pi + n\pi))$ ($n \ge 0$), which does not preserve the
  separate signs of $\cos(a(\nu))$ and $\sin(a(\nu))$. Because $\sin^3(\phi^\star) < 0$,
  $-\tan(\phi^\star / 2) > 0$, $r(\nu) > 0$, and $-\nu/(2\tau) < 0$, having $\kappa > 0$ requires
  $\cos(a(\nu)) < 0$ and $\sin(a(\nu)) > 0$ simultaneously. This holds precisely for **even**
  indices $n = 2m$ (yielding $\kappa > 0$, $\eta < 0$, and $\phi^\star = z_a^\star$), whereas
  **odd** indices $n = 2m + 1$ yield $\kappa < 0$ strictly outside the fourth quadrant.
  * **Counterexample**: `Papers.arxiv_2607_17645.dirac_type1Hopf_odd_branch_counterexample`
    (`Papers/arxiv_2607_17645/Type1Stability.lean`) exhibits the Dirac kernel at $\tau = 1$,
    $n = 1$, and $\nu = \frac{7\pi}{4} \in I_1$, where `\eqref{eq:kappa.eta.dirac}` yields
    $\kappa < 0$.
  * **Sharp repair & downstream results**: `Papers.arxiv_2607_17645.type1Hopf_sign_dichotomy` and
    `Papers.arxiv_2607_17645.type1CharDelta_fourthQuadrant_imag_iff`
    (`Papers/arxiv_2607_17645/Type1Stability.lean`) establish that for every phase-regular
    admissible delay kernel and $\tau > 0$, even indices $n = 2m$ lie in the fourth quadrant at
    $z_a^\star$ while odd indices give $\kappa < 0$, and conversely every fourth-quadrant purely
    imaginary root $i\nu/\tau$ lies on an even branch $\Gamma_{\mathrm{H},2m}^{(1)}(l_\tau)$. All
    downstream results in Section 4.3 (weak Gamma, strong Gamma with unique branch $n = 0$, and
    Dirac) and Section 4.4 (Proposition 4.3) are unaffected and proved in full.

## Module Map & Paper Correspondence

| Module | Paper Sections & Results | Key Declarations (`Papers.arxiv_2607_17645.*`) |
| --- | --- | --- |
| `Kernels.lean` | Sec. 2.2: Def. 2.1, Rem. 2.2, Rem. 2.3, Def. 2.4 | `delayConvolution`, `laplaceStieltjes`, `IsAdmissibleDelayKernel`, `isAdmissibleDelayKernel_of_density`, `IsPhaseRegularKernel` |
| `Model.lean` | Sec. 2.1, 2.3, 3.1: Eqs. (2.1)–(2.6), (3.1)–(3.3) | `IsThetaNetworkSolution`, `IsReducedComplexSol`, `IsReducedPolarSol`, `isReducedComplexSol_iff_polar`, `isReducedEquilibrium_dichotomy`, `polyP1`, `polyP2`, `charDelta` |
| `KernelExamples.lean` | Sec. 2.2, 4.3: Dirac, weak Gamma, strong Gamma | `isAdmissibleDelayKernel_dirac`, `isPhaseRegularKernel_dirac`, `isAdmissibleDelayKernel_weakGamma`, `isPhaseRegularKernel_weakGamma`, `isAdmissibleDelayKernel_strongGamma`, `isPhaseRegularKernel_strongGamma` |
| `Linearization.lean` | Sec. 3.2, 4, 5: Jacobians, char. dets, $z^\star = 0$ | `hasFDerivAt_polarRHS`, `exists_exp_ansatz_polar_iff`, `polarCharDet_type1_eq`, `polarCharDet_type2_eq`, `hasFDerivAt_cartesianRHS`, `cartesianCharDet_type2_eq` |
| `GeneralCharacteristic.lean` | Sec. 3.2, App. A: Prop. 3.1(i)–(iii) | `charDelta_zero_simple_iff`, `exists_pos_real_root_charDelta_of_lt`, `charDelta_one_dirac_imag_eq_zero_iff`, `exists_branch_charDelta_one_dirac_transverse`, `charDelta_two_dirac_imag_eq_zero_iff`, `exists_branch_charDelta_two_dirac_transverse` |
| `Type1DelayFree.lean` | Sec. 4, 4.1: Rem. 4.1, Prop. 4.1 | `upperType1_unstable_for_all_admissible_kernels`, `type1SaddleNodeCurve`, `type1_delayFree_count_and_stability`, `existsUnique_lowerType1Equilibrium_fourthQuadrant` |
| `Type1Stability.lean` | Sec. 4.2–4.4: Prop. 4.2, Exs. 4.1–4.3, Prop. 4.3 | `type1_delayIndep_asympStable`, `type1_delayIndep_unstable`, `type1Hopf_sign_dichotomy`, `dirac_type1Hopf_odd_branch_counterexample`, `weakGamma_type1_asympStable`, `strongGammaType1HopfKappa_ge`, `type1_dirac_asympStable_iff`, `type1_dirac_unstable_of_gt_first_crit` |
| `Type2DelayFree.lean` | Sec. 5.1: Prop. 5.1 | `type2SaddleNodeCurve`, `contDiffOn_type2SaddleNodeEtaFn`, `type2_delayFree_count`, `existsUnique_type2_of_eta_pos`, `type2_delayFree_two_equilibria`, `type2CenterEquil`, `type2SaddleEquil` |
| `Type2Stability.lean` | Sec. 5.2–5.5: Props. 5.2, 5.3, 5.4, Exs. 5.1–5.3 | `type2_saddle_delayIndep_unstable`, `type2_center_small_delay_effect`, `type2_weakGamma_all_delays_stable_of_kappa_pos`, `type2_strongGamma_all_delays_stable_of_kappa_pos`, `type2_dirac_hopf_transversality`, `type2CenterEquil_dirac_hopf` |
| `DiracRootCount.lean` | Sec. 5.5 support: Rouché RHP root-multiplicity engine | `diracTwoRhpMult`, `diracTwoRhpMult_eq_zero_iff_isSpectrallyAsympStable`, `diracTwoRhpMult_jump_of_pos_transverse`, `diracTwoRhpMult_jump_of_neg_transverse`, `diracTwoRhpMult_count_formula` |
| `Type2Switching.lean` | Sec. 5.5: Rem. 5.5 ($\Gamma_{\mathrm{sw}}^{(2,\pm)}$) | `type2SwitchPosCurve_iff`, `type2SwitchNegCurve_iff`, `type2_dirac_kappa_pos_restabilization`, `type2_dirac_kappa_pos_regain_stability_iff`, `type2_dirac_kappa_neg_stabilization`, `type2_dirac_kappa_neg_stabilization_iff` |
| `UnitCirclePeriodicOrbit.lean` | App. B: Prop. B.1 ($\rho = 1$ periodic orbit) | `unitCircleHistorySet`, `isCompact_unitCircleHistorySet`, `exists_fixedPt_unitCirclePoincareMap`, `exists_unitCircle_periodicOrbit_dirac` |
| `Witnesses.lean` | Sec. 6–7: Table 1 & four-quadrant joint witnesses | `witness_quadrantI_type2_switching`, `witness_quadrantII_stabilization_and_unitCircle`, `witness_table1_set2_unitCircle`, `witness_quadrantIII_six_type1_delayIndep`, `witness_quadrantIV_coexistence_hopf` |

## Source & Attribution

- **Title**: *Macroscopic Multistability and Bifurcations in Theta-Neuron Networks with Distributed Delays*
- **Author(s)**: Lavinia Bîrdac, Alexandru Fikl, Eva Kaslik, Raluca Mureșan
- **Copyright**: Copyright © 2026 Lavinia Bîrdac, Alexandru Fikl, Eva Kaslik, Raluca Mureșan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.17645 (`arXiv:2607.17645v1`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`/`formalization.yaml` files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
