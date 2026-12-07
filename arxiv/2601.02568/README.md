# Travelling Waves in a Mathematical Model for Oncolytic Virotherapy (`arXiv:2601.02568v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model, dispersion relations, upper/lower solution
construction, integral operator estimates, and main travelling-wave existence theorem for
$c \ge \bar c$ from Negar Mohammadnejad and Thomas Hillen, *"Travelling waves in a mathematical model
for oncolytic virotherapy"* (`arXiv:2601.02568v2`, DOI: `10.1016/j.jde.2026.114593`).

All definitions, intermediate lemmas, discrepancy counterexamples, and main theorems compile with
zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with no external axiomatic assumptions or open-conjecture hypotheses.

## Source & Attribution

- **Title**: *Travelling waves in a mathematical model for oncolytic virotherapy*
- **Author(s)**: Negar Mohammadnejad, Thomas Hillen
- **Copyright**: Copyright © 2026 Negar Mohammadnejad, Thomas Hillen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.02568 (`arXiv:2601.02568v2`); DOI: https://doi.org/10.1016/j.jde.2026.114593; *Journal of Differential Equations* (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Upstream Reuse

- **Formalized mathematics (Sections 2–4)**: Every compiled mathematical definition,
  lemma, and theorem in `main.tex` (Sections 2–4) is formalized in
  `namespace Papers.arxiv_2601_02568` and re-exported by `Papers/arxiv_2601_02568.lean`, with
  explicit counterexamples and repaired analogues for the minor source discrepancies noted below.
  In particular, because $T$ fails invariance on $\Gamma$ (`ovtOp_gamma_not_invariant`, Section 4.1 /
  Lemma 4.1), the endomorphism invariance, continuity, and compactness statements needed for
  Schauder's theorem (Lemmas 4.1–4.3, `main.tex:1733-2030`) are formalized on the invariant subset
  $\tilde\Gamma = \{\Phi \in \Gamma : I \le B\}$ (`mapsTo_ovtOp_ovtGammaTilde`,
  `continuousOn_ovtOp_ovtGammaTilde`, `isCompact_closure_ovtOp_image`), while continuity and
  precompactness as maps $\Gamma \to \chi$ hold on all of $\Gamma$ without requiring
  $I \le B$ (`continuousOn_ovtOp_ovtGamma`, `isCompact_closure_ovtOp_ovtGamma_image`).
- **Numerical simulations and prose (Sections 5–6)**: Section 5 (`Numerics`, presenting MATLAB
  `pdepe` simulations in Figure 4 and numerical vs. theoretical wave speed comparisons in Table 1)
  and Section 6 (`Conclusion`) consist of numerical experiments and concluding discussion.
- **Canonical upstream infrastructure reused**:
  - `TauCeti.Analysis.Convex.SchauderFixedPoint` (`TauCeti.schauderFixedPoint_closedConvex_continuousOn`)
  - `PaperLib.Dynamics.CenterManifoldReduction.WeightedSpace.Basic` (`Dynamics.ExpWeightedMap`)
  - `PaperLib.Analysis.ODE.DriftSecondOrder.{Kernel, Comparison, WeightedCompactness}`
    (`ODE.driftResolvent`, `ODE.driftResolventBCF`, `ODE.driftBarrier`,
    `ODE.nonpos_of_bddAbove_of_driftEllipticOp_nonpos`,
    `ODE.isCompact_closure_of_expDecay_of_lipschitz`)

## Formalization Notes

Several minor statement discrepancies in `main.tex` were refuted
by explicit counterexamples and repaired while preserving all downstream theorems:

1. `ovtOp_gamma_not_invariant` / `ovtOp_gamma_counterexample` (`main.tex:1733-1739`, Lemma 4.1,
   and Lemmas 4.2–4.3 at `main.tex:1865-2030`): $T$ does not map $\Gamma$ into itself because
   $(0, \bar I, \bar V) \in \Gamma$ violates $I \le B$. As maps $\Gamma \to \chi$ into the ambient
   weighted space $\chi = \mathrm{ovtSpace}\,\mu$, continuity (`continuousOn_ovtOp_ovtGamma`) and
   precompactness (`isCompact_closure_ovtOp_ovtGamma_image`) hold on all of $\Gamma$ without
   $I \le B$; as endomorphisms, invariance, continuity, and compactness are repaired on
   $\tilde\Gamma = \{\Phi \in \Gamma : I \le B\}$ (`mapsTo_ovtOp_ovtGammaTilde`,
   `continuousOn_ovtOp_ovtGammaTilde`, `isCompact_closure_ovtOp_image`).
2. `lower_piecewise_sign_counterexample` (`main.tex:1027, 1370`): $\underline I$ is positive for
   $\xi < \underline\xi_2$, opposite to the printed $\xi \ge \underline\xi_2$.
3. `lower_condition_missing_D_counterexample` (Lemma 3.8, `main.tex:1386`): missing diffusion
   coefficient $D$ before $\underline I''$ at $(D, a, \gamma, \theta) = (2, 1, 1, 2)$; repaired in
   `lower_condition_lemma`.
4. `lower_condition_step5_counterexample` (`main.tex:1608-1618`): dropping $-\underline V$ breaks
   $c\underline I' - D\underline I'' + a\underline I \le 0$ for $\xi \ll 0$; repaired alongside the
   tightened $\kappa$ bound (`exists_tight_kappa`, `lower_condition_I_sharp`).
5. `lem_cases_boundary_counterexample` (Lemma 3.4, `main.tex:618-640`): in Case (4) of Lemma 3.4,
   the denominator of the first component of $\nu_2$ vanishes at $\rho = \rho_*$; `lem_cases`
   repairs this to strict $0 < \rho < \rho_*$.

Detailed statement discrepancies and proof-argument notes identified while formalizing Negar
Mohammadnejad and Thomas Hillen, *"Travelling waves in a mathematical model for oncolytic
virotherapy"* (`arXiv:2601.02568v2`, DOI: `10.1016/j.jde.2026.114593`, *Journal of Differential
Equations*, 2026) from `main.tex` are proved below strictly under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Statement Discrepancies (Counterexamples and Repairs)

1. **Non-invariance of $T$ on $\Gamma$ (`main.tex:1733-1739`, Lemma 4.1; Lemmas 4.2–4.3 at `main.tex:1865-2030`)**
   - *Printed statement*: For $c > \bar c$, Lemma 4.1 asserts $T : \Gamma \to \Gamma$ maps the
     pointwise interval $\Gamma = \{(B, I, V) \in \chi : (\underline B, \underline I, \underline V)
     \le (B, I, V) \le (\bar B, \bar I, \bar V)\}$ into itself, and Lemmas 4.2–4.3 state continuity
     and compactness of $T : \Gamma \to \Gamma$ in $\|\cdot\|_\mu$.
   - *Discrepancy*: Under all standing and local hypotheses ($D, a, \gamma > 0$, $\theta > a\gamma$,
     $\rho \in (0, \bar\rho)$, $\varepsilon \in (0, \bar\rho - \rho)$, valid $\kappa > 0$, and
     $\alpha \ge \max\{\gamma, a, 2 + \theta/\gamma\}$), the profile $\Phi_0 = (0, \bar I, \bar V)
     \in \Gamma$ satisfies $\lim_{\xi \to +\infty} T_2[\Phi_0](\xi) = 1 + (\theta/\gamma - a)/\alpha
     > 1 = \bar I(\xi)$, so $T[\Phi_0] \notin \Gamma$ and $T$ is not an endomorphism $\Gamma \to \Gamma$.
     (Relatedly, the pointwise estimate $F_1(B,I,V) \le \alpha B - B + I + V$ at `main.tex:1742`
     fails at $(1, 0, 0) \in \Gamma$.)
   - *Formalization*: Disproved generally by
     `Papers.arxiv_2601_02568.ovtOp_gamma_not_invariant` and witnessed on concrete parameters
     $(D, a, \gamma, \theta) = (1, 1, 1, 2)$ in
     `Papers.arxiv_2601_02568.ovtOp_gamma_counterexample` (`Operator.lean`). Continuity and
     precompactness as maps $\Gamma \to \chi$ hold on all of $\Gamma$ without requiring $I \le B$
     (`continuousOn_ovtOp_ovtGamma`, `isCompact_closure_ovtOp_ovtGamma_image`).
   - *Repair*: Restrict to the closed convex invariant subset
     $\tilde\Gamma = \{(B, I, V) \in \Gamma : I \le B\}$ (corresponding to $C + I \le 1$), where
     monotonicity of $F_1$ (`ovtF1_mono_of_le`) applies first and `ovtF2_le_alpha_of_le` gives
     $T(\tilde\Gamma) \subseteq \tilde\Gamma$ (`mapsTo_ovtOp_ovtGammaTilde`, `Operator.lean`),
     together with continuity and precompactness on $\tilde\Gamma$
     (`continuousOn_ovtOp_ovtGammaTilde`, `isCompact_closure_ovtOp_image`).

2. **Reversed inequality sign in piecewise definition of $\underline I$ (`main.tex:1027, 1370`)**
   - *Printed statement*: Both piecewise displays of the lower solutions in Section 3.3 (the first
     display at `main.tex:1027` and the repeated display immediately preceding Lemma 3.8 at
     `main.tex:1370`) write the nonzero exponential difference branch of $\underline I(\xi)$ for
     $\xi \ge \underline\xi_2$ and $0$ for $\xi < \underline\xi_2$.
   - *Discrepancy*: The $\max\{\cdot, 0\}$ definition of the lower solutions in Section 3.3
     (`main.tex:993`) is strictly positive precisely for $\xi < \underline\xi_2$ and vanishes for
     $\xi \ge \underline\xi_2$ (matching how Steps 8–9 at `main.tex:1841-1848` use $\underline I$).
   - *Formalization*: `Papers.arxiv_2601_02568.lower_piecewise_sign_counterexample` (`Lower.lean`)
     proves that $\underline I(\xi) > 0$ for all $\xi < \underline\xi_2$ under all standing and
     local hypotheses.
   - *Repair*: Formalized using the $\max\{\cdot, 0\}$ definition (`main.tex:993`) with piecewise
     branches $\xi \le \underline\xi_2$ and $\xi > \underline\xi_2$ (`lowerI_eq_exp_of_le`,
     `lowerI_eq_zero_of_ge`).

3. **Omitted diffusion coefficient $D$ in subsolution inequality (Lemma 3.8, `main.tex:1386`)**
   - *Printed statement*: Writes $c \underline I' - \underline I'' \le -a \underline I +
     (1 - \underline B) \underline V$ without the diffusion coefficient $D$ in front of
     $\underline I''$.
   - *Discrepancy*: For $D \ne 1$, the differential operator in the travelling-wave ODE system in
     $(B, I, V)$ variables (Section 3.1) has $-D \underline I''$, and omitting $D$ falsifies the
     inequality for $\xi \ll 0$.
   - *Formalization*: `Papers.arxiv_2601_02568.lower_condition_missing_D_counterexample`
     (`Lower.lean`) exhibits a concrete witness at $(D, a, \gamma, \theta) = (2, 1, 1, 2)$ satisfying
     all hypotheses where $c \underline I'(\xi) - \underline I''(\xi) > -a \underline I(\xi) +
     (1 - \underline B(\xi)) \underline V(\xi)$.
   - *Repair*: Restored $D$ as $c \underline I' - D \underline I'' \le -a \underline I +
     (1 - \underline B) \underline V$ in `lower_condition_lemma` (`Lower.lean`).

4. **Dropped $-\underline V$ term in Step 5 of the subsolution proof (`main.tex:1608-1618`) and $\kappa$ bound for $T_2 \ge \underline I$ (`main.tex:1382, 1844`)**
   - *Printed statement*: On $\xi < \min\{\underline\xi_2, \underline\xi_3\}$, Step 5 bounds
     $c \underline I' - D \underline I'' + a \underline I - \underline V \le c \underline I' -
     D \underline I'' + a \underline I$ and claims $c \underline I' - D \underline I'' +
     a \underline I \le 0$.
   - *Discrepancy*: Under all standing and local hypotheses, $c \underline I'(\xi) -
     D \underline I''(\xi) + a \underline I(\xi) = e^{\rho \xi}(\kappa - R e^{\varepsilon \xi}) > 0$
     for $\xi \ll 0$.
   - *Formalization*: `Papers.arxiv_2601_02568.lower_condition_step5_counterexample` (`Lower.lean`)
     proves that such a $\xi < \min\{\underline\xi_2, \underline\xi_3\}$ always exists.
   - *Repair*: Retaining $-\underline V$ cancels the $\kappa e^{\rho \xi}$ term identically
     (`lower_condition_lemma`, `Lower.lean`). Furthermore, for $T_2[(B, I, V)] \ge \underline I$ on
     all $(B, I, V) \in \tilde\Gamma$ (Step 8, `main.tex:1844`, where $(1 - B)V \ge (1 - \bar B)
     \underline V$), `exists_tight_kappa` and `lower_condition_I_sharp` (`Lower.lean`) choose $0 <
     \varepsilon < \min\{\bar\rho - \rho, \rho\}$ and $\kappa > 0$ small enough that $A_1 e^{\rho
     \underline\xi_3} \le R - 1$.

5. **Endpoint $\rho = \rho_*$ in Lemma 3.4 Case (4) (`main.tex:618-640`)**
   - *Printed statement*: Case (4) assumes $a > 1$ and $\rho_* < \rho_m$ and asserts positivity of
     all components of the eigenvector $\nu_2(\rho)$ (Section 3.2, `main.tex:415`) for
     $\rho \le \rho_*$ (while omitting the borderline case $\rho_* = \rho_m$).
   - *Discrepancy*: At $\rho = \rho_*$, the defining intersection equation $H_1(\rho_*) =
     S(\rho_*)$ gives $\lambda_2(\rho_*) + 1 - D \rho_*^2 = 0$, so the denominator factor in the
     first component of $\nu_2(\rho_*)$ (`main.tex:415`) vanishes and no eigenvector of that form
     has positive first component at $\rho_*$.
   - *Formalization*: `Papers.arxiv_2601_02568.lem_cases_boundary_counterexample`
     (`Dispersion.lean`) gives an explicit parameter tuple $(D, a, \gamma, \theta) = (5, 21, 1, 80)$
     satisfying all assumptions of Case (4) with $\rho_* = 1 < \rho_m$, proving both
     $\lambda_2(\rho_*) + 1 - D \rho_*^2 = 0$ and failure of positivity of $\nu_2(\rho_*)$.
   - *Repair*: `Papers.arxiv_2601_02568.lem_cases` (`Dispersion.lean`) restricts Case (4) to
     strict $0 < \rho < \rho_*$ and incorporates the borderline equality $\rho_* = \rho_m$.

### Proof-Argument Notes

- **Monotonicity direction of $S(\rho)$ (`main.tex:939`)**: The text states that $S(\rho)$ is
  increasing on $(0, \bar\rho]$, whereas $S(\rho) \to +\infty$ and decreases near $0^+$
  (`exists_strictAntiOn_speedCurve_near_zero`, `Dispersion.lean`; consistent with Figure 3 left).
  `exists_rho_eps_of_gt_admissibleSpeedBar` (`Dispersion.lean`) sets
  $\rho = \sup \{r \in (0, \bar\rho] : c \le S(r)\}$, yielding $0 < \rho < \bar\rho$, $S(\rho) = c$,
  and $S(\rho + \varepsilon) < c$ for every $0 < \varepsilon < \bar\rho - \rho$.
- **Normalization and tail vanishing at the critical speed $c = \bar c$ (`main.tex:2040-2225`)**:
  Extracting a subsequence $(B^n, I^n, V^n)$ directly without spatial translation does not prevent
  collapse to $(0, 0, 0)$, and bounding $\limsup_n \bar B^n(\xi)$ does not preserve the
  $\xi \to -\infty$ decay when $(c_n, \rho_n, \kappa_n)$ vary with $n$. `Vanishing.lean`,
  `CriticalLimit.lean`, and `exists_travellingWaveOde_of_eq` (`Existence.lean`) implement the
  normalized Fang–Zhao argument: shifting each $B_n$ so that $B_n(\xi_n) = (1 - a\gamma/\theta)/2$
  and $B_n \le (1 - a\gamma/\theta)/2$ on $(-\infty, \xi_n]$, passing to the limit via weighted
  Arzelà–Ascoli and dominated convergence, ruling out collapse via `nontrivial_IV_of_normalized_ode`,
  and proving $(B, I, V)(-\infty) = (0, 0, 0)$ via `eq_zero_of_bounded_ode_of_le` on backward
  translates.
- **Uniform box-bound formulation of Theorem 4.4 (`exists_travellingWaveOde`)**: Because the profile
  set $\Gamma$ depends on the supercritical parameters $\rho \in (0, \bar\rho)$, $\varepsilon$, and
  $\kappa$ (which are undefined at the critical speed $c = \bar c$), Theorem 4.4's informal
  "$(B, I, V) \in \Gamma$" condition is formalized uniformly for all $c \ge \bar c$ via the box
  bounds $0 \le B, I \le 1$, $0 \le V \le \theta/\gamma$, and $I \le B$ (while constructing the
  solution inside $\tilde\Gamma$ for $c > \bar c$).

## Module Map

| Module | Contents | Main declarations |
| :--- | :--- | :--- |
| `Papers.arxiv_2601_02568.Defs` | Dimensional/non-dimensional/shifted PDEs, equilibria, reaction nonlinearities, linearization spectra, speed curve, thresholds | `IsDimOvtPDE`, `IsOneDimOvtPDE`, `isOneDimOvtPDE_of_isDimOvtPDE`, `IsShiftedOvtPDE`, `baseOvtField`, `eqE2`, `IsTravellingWaveOde`, `linMat`, `lambda2`, `nu2`, `speedCurve`, `H1`–`H4`, `minSpeedRho`, `admissibleRhoBar`, `admissibleSpeedBar` |
| `Papers.arxiv_2601_02568.Dispersion` | Spectral bounds, coercivity/minimum of `S`, repaired Lemma 3.4, `H₄ > S` near `0⁺`, `(ρ, ε)` choice | `lambda2_gt_quad`, `lambda2_pos`, `minSpeedRho_mem`, `lem_cases`, `lem_cases_boundary_counterexample`, `speedCurve_lt_H4_near_zero`, `adm_bounds_of_lt_bar`, `exists_rho_eps_of_gt_admissibleSpeedBar` |
| `Papers.arxiv_2601_02568.Upper` | Upper solutions `(B̄, Ī, V̄)`, switch-point order, piecewise `C²` & corner estimates | `upperB`, `upperI`, `upperV`, `upperXi1_le_upperXi2`, `upperXi2_lt_upperXi3`, `upperI_le_upperB`, `upperB_le_upperI_add_upperV`, `upper_condition_lemma` |
| `Papers.arxiv_2601_02568.Lower` | Lower solutions `(B̲, I̲, V̲)`, subsolution disproofs, repaired bounds, tight `κ` | `lowerB`, `lowerI`, `lowerV`, `lower_piecewise_sign_counterexample`, `lower_condition_missing_D_counterexample`, `lower_condition_step5_counterexample`, `lower_condition_lemma`, `exists_tight_kappa`, `lower_condition_I_sharp` |
| `Papers.arxiv_2601_02568.Operator` | Weighted space `χ`, sets `Γ`/`Γ̃`, operator `T`, `Γ` counterexample, `Γ̃` invariance, `Γ` & `Γ̃` continuity/compactness | `ovtSpace`, `ovtGamma`, `ovtGammaTilde`, `ovtOp`, `ovtOp_gamma_not_invariant`, `ovtOp_gamma_counterexample`, `mapsTo_ovtOp_ovtGammaTilde`, `continuousOn_ovtOp_ovtGamma`, `continuousOn_ovtOp_ovtGammaTilde`, `isCompact_closure_ovtOp_ovtGamma_image`, `isCompact_closure_ovtOp_image` |
| `Papers.arxiv_2601_02568.Vanishing` | Whole-line resolvent representation, uniform `C¹` estimates, weighted vanishing theorem | `ovtF_abs_bounds`, `bounded_ode_eq_driftResolvent`, `abs_deriv_le_of_bounded_ode`, `eq_zero_of_bounded_ode_of_le` |
| `Papers.arxiv_2601_02568.CriticalLimit` | Weighted Arzelà–Ascoli subsequence extraction, DCT limit, Fang–Zhao non-collapse | `exists_subseq_travellingWaveOde_limit`, `not_I_and_V_eq_zero_of_bounded_ode`, `nontrivial_IV_of_normalized_ode` |
| `Papers.arxiv_2601_02568.Existence` | Existence for `c > c̄`, normalized critical wave at `c = c̄`, main theorem & witness | `exists_travellingWaveOde_of_gt`, `exists_travellingWaveOde_of_eq`, `exists_travellingWaveOde`, `mainTheorem`, `mainTheorem_witness` |
| `Papers.arxiv_2601_02568` | Public re-export umbrella for the formalization | Re-exports all eight submodules above |
