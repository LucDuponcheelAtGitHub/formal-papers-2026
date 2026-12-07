# Singular Stability Estimates for Passive Gamma Emission Tomography of Spent Nuclear Fuel

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2610.26276v1` in `namespace Papers.arxiv_2610_26276`, exported via
`Papers/arxiv_2610_26276.lean` (with package metadata in `Papers/arxiv_2610_26276/formalization.yaml`).

## Formalization Notes

### 1. Missing Outer Minus Sign in Section 5, Eq. (5.2)

- **Location in `arXiv:2610.26276v1`**: Section 5, Eq. (5.2), compared with Definition 2.17
  (defining $\Phi_N[H]$).
- **Statement in source**: Definition 2.17 defines the Neumann-type singular functional with an
  outer minus sign:
  $$\Phi_N[H] := -\lim_{\omega \to \omega_0^{\epsilon_\tau}} \left(|\omega - \omega_0|\,H''(\omega) + \frac{\epsilon_\tau}{2}\bigl(H'(\omega) - H'(2\omega_0 - \omega)\bigr)\right).$$
  In Section 5, Eq. (5.2), substituting
  $\varphi_\pm(\gamma) := H(\omega_0 \pm \epsilon_\tau \gamma^2)$ omits this outer minus sign and
  writes
  $$\lim_{\gamma \to 0^+} \left(\frac{1}{4}\varphi_+''(\gamma) + \frac{1}{4\gamma}\varphi_-'(\gamma)\right) = \Phi_N[H].$$
- **Formalization note & counterexample witness**: Differentiating $\varphi_\pm(\gamma)$ for
  $\gamma > 0$ gives
  $$\frac{1}{4}\varphi_+''(\gamma) + \frac{1}{4\gamma}\varphi_-'(\gamma) = \gamma^2 H''(\omega_0 + \epsilon_\tau \gamma^2) + \frac{\epsilon_\tau}{2}\bigl(H'(\omega_0 + \epsilon_\tau \gamma^2) - H'(\omega_0 - \epsilon_\tau \gamma^2)\bigr),$$
  which equals the negative of `phiNIntegrand` at $\omega = \omega_0 + \epsilon_\tau \gamma^2$. Under
  Definition 2.17, its limit as $\gamma \to 0^+$ is therefore $-\Phi_N[H]$ rather than $+\Phi_N[H]$
  whenever $\Phi_N[H] \ne 0$.
  - **Discrepancy witness under standard Lean axioms**:
    `Papers.arxiv_2610_26276.sample_prop_HR_and_sec5_sign_discrepancy`
    (`Papers/arxiv_2610_26276/SingularAsymptotics.lean`) exhibits an admissible configuration
    (`sampleRodGeometry`, `sampleParameterBox`, `sampleCoeffs`) and simple tangency $\tau$ for which
    $\Phi_N[H] > 0$, the exact left-hand side of Eq. (5.2) converges to $-\Phi_N[H]$, and
    $-\Phi_N[H] \ne \Phi_N[H]$.
  - **Amended identities**:
    `Papers.arxiv_2610_26276.RodGeometry.tendsto_quarter_second_deriv_varphiPlus_add_varphiMinus`
    (`Papers/arxiv_2610_26276/SingularFunctionals.lean`) proves convergence of the unnegated
    expression to $-\Phi_N[H]$ for every $H \in \mathcal{V}_\tau$, and
    `Papers.arxiv_2610_26276.RodGeometry.tendsto_neg_quarter_second_deriv_varphiPlus_add_varphiMinus`
    (`Papers/arxiv_2610_26276/SingularAsymptotics.lean`) proves that restoring the outer minus sign
    yields convergence to $\Phi_N[H]$.
  - **Downstream impact**: None. Proposition 2.19 (Section 2), Theorem 3.5 (Section 3), and
    Theorem 4.7 (Section 4) all use Definition 2.17 directly with its outer minus sign intact.

## Source & Attribution

- **Title**: *Singular Stability Estimates for Passive Gamma Emission Tomography of Spent Nuclear Fuel*
- **Author(s)**: Tommi Heikkilä, Tapio Helin, Sean Holman, Shubham R. Jathar, Jesse Railo
- **Copyright**: Copyright © 2026 Tommi Heikkilä, Tapio Helin, Sean Holman, Shubham R. Jathar, Jesse Railo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.26276 (`arXiv:2610.26276v1`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Foundations

All mathematical definitions, lemmas, propositions, corollaries, remarks, and theorems from
Sections 2–4 of `arXiv:2610.26276v1`, together with the analytic square-root coordinate limit
identities and single-rod source reconstruction formula in Section 5, are formalized under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Shared attenuated X-ray foundation** (`PaperLib.Analysis.RadonTransform.AttenuatedXRay`):
  forward beam transform $Da$, attenuated X-ray transform $R_a f$, backward transport integral $u$,
  transport splitting identity, convex-support boundary reduction, integrating-factor FTC, and
  uniform $f_{\max}/a_{\min}$ transport bounds on $\mathbb{R}^n$.
- **Geometry, tangency submanifolds, and chord calculus** (Section 2, `Geometry.lean`,
  `Tangency.lean`, `Chords.lean`): planar disk-rod assembly $\mathcal{G}$ inside
  $\Omega = B(0, r_{\mathrm{out}})$, 1D real-analytic submanifold structure of $\mathcal{T}_p \subset
  (\mathbb{R}/2\pi\mathbb{Z})^2$ (`isMAnalyticSubmanifold_tangencySet`), exact common-tangency count
  $|\mathcal{T}_p \cap \mathcal{T}_q| = 8$ for $p \ne q$ (`ncard_inter_tangencySet_eq_eight`),
  finiteness of non-simple tangencies (Lemma 2.2), isolated angular windows (Lemma 2.3), singular
  side (Lemma 2.5), uniform tangency-length bounds (Lemma 2.7), and real-analytic backward-ray chord
  geometry (Lemma 2.8, Remark 2.9).
- **Piecewise constant parameter space, transport trace, and singular asymptotics** (Section 2,
  `ParameterSpace.lean`, `Transport.lean`, `SingularFunctionals.lean`, `SingularDecomp.lean`,
  `SingularAsymptotics.lean`): compact parameter space $X$ with $L^\infty(\Omega)$ norm
  identities (Definition 2.10, Remark 2.11), backward transport chord sum and tangential trace
  (Lemma 2.12, Definition 2.13, Corollary 2.14, Remark 2.15), singular space $\mathcal{V}_\tau$ and
  linear functionals $\Phi_D, \Phi_N$ with local seminorm $\|\cdot\|_\tau$ (Definition 2.17,
  Remark 2.18), and Proposition 2.19 (`prop_HR`) evaluating $\Phi_D[H]$, $\Phi_N[H]$, and the
  attenuation jump quotient.
- **Non-cancellation and unique joint recovery** (Section 3, `NonCancellation.lean`,
  `Uniqueness.lean`): positive-branch boundary tangency homeomorphism
  `tangentPosBranchHomeomorph`, common-tangent perturbation Lemma 3.3
  (`exists_relOpen_nonCancelling`), extreme-rod peeling injectivity for piecewise constant rod
  sources (`source_unique_of_rayTransform_eq`), and Theorem 3.5 (`unique_recovery`,
  `unique_recovery_Ico`, `unique_recovery_funSet`, `reconstructFromData_rayTransform`).
- **Admissible tangencies and uniform singular stability** (Section 4, `Stability.lean`):
  admissible tangencies (`IsAdmissibleTangency`), row-separation tilting construction for
  Proposition 4.4 (`exists_isAdmissibleTangency`,
  `tangentialTrace_and_nonCancelCoeff_of_isAdmissibleTangency`), stability seminorms $\|\cdot\|_\star$
  on both full 2-angle functions and partial-window measurement sets $\mathcal{M}$ (`dataSeminorm`,
  `measSeminorm`), $2K$-functional reconstruction formulas (`reconstruct_of_isAdmissibleTangency`),
  and Theorem 4.7 (`norm_atten_and_source_sub_le_dataSeminorm`,
  `norm_atten_and_source_sub_le_measSeminorm`, `eLpNorm_atten_and_source_sub_le_dataSeminorm`,
  `exists_stability_constants_independent_of_selection`) with explicit selection-independent
  constants $\mathscr{C}_a, \mathscr{C}_f$.
- **Section 5 numerical experiment note**: the analytic square-root coordinate identities
  (Section 5, Eqs. (5.1)–(5.2)) and single-rod source formula used in Section 5 are formalized in
  `SingularFunctionals.lean` and `SingularAsymptotics.lean` (see
  [Formalization Notes](#formalization-notes) for a minor sign note on Eq. (5.2)); the
  finite-difference grid approximations and phantom plots (Figures 5.1–5.4) are numerical
  illustrations and are not formalized as empirical computations.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2610_26276/Geometry.lean` | Planar rod geometry $\mathcal{G}$, tangency sets $\mathcal{T}_m, \mathcal{S}_m$, singular side $\epsilon_\tau$, $L_{\min}/L_{\max}$ bounds |
| `Papers/arxiv_2610_26276/Tangency.lean` | Real-analytic submanifold $\mathcal{T}_p$, $\|\mathcal{T}_p \cap \mathcal{T}_q\| = 8$, angular window $\delta_\tau$, singular-side cut |
| `Papers/arxiv_2610_26276/Chords.lean` | Backward rays $\mathcal{R}(y, \omega)$, $(\sigma_q, \rho_q)$, $d_q, \ell_q$, $\mathcal{C}(y, \omega)$, analyticity & ordering |
| `Papers/arxiv_2610_26276/ParameterSpace.lean` | Piecewise constant fields $(a, f)$, compact box $X$, $L^\infty(\Omega)$ norm identities |
| `Papers/arxiv_2610_26276/Transport.lean` | Chord-sum transport representation, tangential trace $u_{\mathrm{tan}}$, boundary data map $R_a f$ |
| `Papers/arxiv_2610_26276/SingularFunctionals.lean` | Singular space $\mathcal{V}_\tau$, functionals $\Phi_D, \Phi_N$, seminorm $\|\cdot\|_\tau$, $\varphi_\pm(\gamma)$ limits |
| `Papers/arxiv_2610_26276/SingularDecomp.lean` | Boundary-line chord sum, punctured-window $C^2$ regularity, neutralized background analyticity |
| `Papers/arxiv_2610_26276/SingularAsymptotics.lean` | $F_m^{(a,f)}(\tau)$, local ray splitting, Proposition 2.19 (`prop_HR`), jump recovery & Section 5 sign witness |
| `Papers/arxiv_2610_26276/NonCancellation.lean` | Positive-branch homeomorphism, `EssentialNonCancel`, Lemma 3.3 (`exists_relOpen_nonCancelling`) |
| `Papers/arxiv_2610_26276/Uniqueness.lean` | Extreme-rod source injectivity, Theorem 3.5 (`unique_recovery`, `unique_recovery_Ico`), witnesses |
| `Papers/arxiv_2610_26276/Stability.lean` | Admissible tangencies, Proposition 4.4, seminorm $\|\cdot\|_\star$, Theorem 4.7, 2-row witness |
