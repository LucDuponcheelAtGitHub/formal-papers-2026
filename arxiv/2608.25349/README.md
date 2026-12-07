# Well and Badly Approximable Sets, and Rapid Winning (`arXiv:2608.25349`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the compiled text of Mumtaz Hussain and David Simmons, *Well and badly approximable sets, and rapid winning* (`arXiv:2608.25349`, `New_file.tex`, lines 1–1526 up to `\end{document}`).

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms and no `sorry`s. Every declaration is scoped inside `namespace Papers.arxiv_2608_25349` and exported via `Papers/arxiv-2608.25349.lean`.

## Formalization Notes

This document records verified mathematical discrepancies found in the compiled text of Mumtaz Hussain and David Simmons, *Well and badly approximable sets, and rapid winning* (`arXiv:2608.25349`, `New_file.tex`, lines 1–1526 up to `\end{document}`). Each entry is accompanied by a formally proved counterexample theorem and an adjusted formulation inside `namespace Papers.arxiv_2608_25349` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All downstream results, including the paper's main Hausdorff-dimension theorem (Theorem 1.3), are fully recovered.

---

### 1. Theorem 1.4 (`New_file.tex:233–241, 252–257`, `arXiv:2608.25349`)

### (a) Missing hypothesis $\gamma \ne 0$ in $\mathbb{R}/\mathbb{Z}$

- **Compiled statement**: Theorem 1.4 states "Let $\gamma \in \mathbb{R}/\mathbb{Z}$ and let $\psi : \mathbb{N} \to (0, \infty)$ be an approximation function. Let $\Psi_\psi$ be defined as above. Then $\mathcal{W}(\psi) \cap \mathbf{Bad}^\gamma$ is strong $\Psi_\psi$-rapid winning on every nonempty interval."
- **Issue**: When $\gamma = 0 \in \mathbb{R}/\mathbb{Z}$ (so $\mathbf{Bad}^0 = \mathbf{Bad}$) and $\psi(q) = q^{-2}$, the target set $\mathcal{W}(2) \cap \mathbf{Bad}^0$ is empty (as noted in Remark 1.4, `New_file.tex:142–146`), and the empty set is not strong $(\Psi, \alpha, \beta)$-rapid winning on any nondegenerate closed interval $[a_0, b_0]$ for any gauge $\Psi$ positive on $(0, \rho_1]$.
- **Formal counterexamples**:
  - `Papers.arxiv_2608_25349.not_theorem_main_zero_shift` (`MainErrata.lean`)
  - `Papers.arxiv_2608_25349.not_theorem_main_zero_shift_eventually` (`MainErrata.lean`)

### (b) Quantifier order between window constants $(a, b, c_*)$ and $\beta > 0$

- **Compiled statement**: Lines 233–241 fix constants $0 < a < b < \infty$ and $c_* > 0$ independently of $\beta$, define $\Phi_\psi(Q) = \inf_{aQ \le q \le bQ} q\psi(q)$ and $\Psi_\psi(\rho) = c_* \Phi_\psi(\rho^{-1/2})$, and Theorem 1.4 (`New_file.tex:252–257`) asserts that $\mathcal{W}(\psi) \cap \mathbf{Bad}^\gamma$ is strong $\Psi_\psi$-rapid winning (i.e., strong $(\Psi_\psi, \alpha, \beta)$-rapid winning for all sufficiently small $\beta > 0$) for every approximation function $\psi : \mathbb{N} \to (0, \infty)$ with $\psi(q) \to 0$.
- **Issue**: In the Section 4 proof, the default-strategy recovery threshold $\zeta = \zeta(\alpha, \beta)$ shrinks as $\beta \to 0$, causing the auxiliary-move denominator window $[c_1(\zeta), D(\zeta)]$ from Lemma 7 to expand unboundedly as $\beta \to 0$. For fixed $0 < a < b$, $c_* > 0$, $a_0 < b_0$, and any $\gamma \in \mathbb{R}/\mathbb{Z}$, the lacunary approximation function `lacunaryPsi a b` (which takes value $1 / (q (k + 1))$ on windows $[a Q_k, b Q_k]$ and $2^{-q}$ on the gaps between consecutive windows) satisfies $\psi(q) > 0$ and $\psi(q) \to 0$, yet for every $\alpha \in (0, 1)$ and $\beta_0 > 0$ there exists $\beta \in (0, \beta_0)$ for which Bob has a legal $\Psi_{\psi, a, b, c_*}$-rapid strategy keeping the limit point outside $\mathcal{W}(\psi)$.
- **Formal counterexample**:
  - `Papers.arxiv_2608_25349.not_theorem_main_fixed_window_all_beta` (`FixedWindowErrata.lean`)

### Adjusted formulations

1. **General positive $\psi$ at fixed $(\alpha, \beta)$**: `Papers.arxiv_2608_25349.theorem_main_fixed_beta` (`WinningStrategy.lean`) proves that for every $0 < \alpha < 1/4$ and $0 < \beta < 1$, there exist universal window constants $0 < a < b$ and $c_* > 0$ (depending only on $\alpha, \beta$) such that for every $\gamma \in (\mathbb{R}/\mathbb{Z}) \setminus \{0\}$, every $\psi : \mathbb{N} \to (0, \infty)$, and every $a_0 < b_0$, the set $\mathcal{W}(\psi) \cap \mathbf{Bad}^\gamma$ is strong $(\Psi_{\psi, a, b, c_*}, \alpha, \beta)$-rapid winning on $[a_0, b_0]$.
2. **Window-comparable $\psi$ with fixed $(a, b, c_*)$ across all small $\beta > 0$**: `Papers.arxiv_2608_25349.theorem_main_window_comparable` (`WinningStrategy.lean`) proves that whenever $\gamma \ne 0$ and $\psi$ is window-comparable across dilations (for every $0 < a' < b'$, $\Phi_\psi(Q; a, b) \ll \Phi_\psi(Q; a', b')$ for all large $Q$), $\mathcal{W}(\psi) \cap \mathbf{Bad}^\gamma$ is eventually strong $\Psi_{\psi, a, b, c_*}$-rapid winning on $[a_0, b_0]$ for any fixed $0 < a < b$ and $c_* > 0$.
3. **Power-law case $\psi(q) = q^{-\tau}$ ($\tau \ge 1$)**: `Papers.arxiv_2608_25349.theorem_main_rpow` and `theorem_main_rpowGauge` (`WinningStrategy.lean`) verify the window-comparability hypothesis for $\psi(q) = q^{-\tau}$ and yield Theorem 1.3 (`theorem_jarnik_besicovitch_inter_inhomBad`) verbatim.

---

### 2. Proposition 1 (`New_file.tex:328–331, 358–360, 513–519`, `arXiv:2608.25349`)

- **Compiled statement**: In the fixed-$\beta$ formula of Proposition 1 and its proof, the branching factor for pairwise disjoint closed subballs of radius $\ge \beta r(A_n)$ inside Alice's ball $A_n$ of radius $r(A_n)$ is written as $m_\beta = \lfloor 1 / (4 \alpha_0 \beta) \rfloor$ (with $\Delta_\beta = \log m_\beta / \log(1 / (\alpha_0 \beta))$).
- **Issue**: Inside a closed interval $A_n = B(y, r')$ of length $2 r'$, pairwise disjoint closed subintervals of radius $\ge \beta r'$ (length $\ge 2 \beta r'$) have count bounded above by $1 / \beta$, not $1 / (4 \alpha_0 \beta)$. At $\alpha_0 = 1/10$ and $\beta = 1/20 < 1 / (10 \alpha_0)$, one has $m_\beta = \lfloor 1 / (4 \alpha_0 \beta) \rfloor = 50$, whereas $50$ disjoint intervals of radius $\ge 1/20$ have total Lebesgue measure $\ge 5 > 2 = \lambda([-1, 1])$.
- **Formal counterexample**:
  - `Papers.arxiv_2608_25349.not_exists_disjoint_closedBalls_packCount_alpha0` (`CantorSchedule.lean`)
- **Formalization**: Replacing $m_\beta$ by $m_\beta = \lfloor 1 / (4 \beta) \rfloor$ yields $m_\beta$ pairwise disjoint closed subballs of radius $\beta r'$ separated by gaps of at least $2\beta r'$ inside $B(y, r')$ for all $0 < \beta \le 1/8$, while still satisfying $\Delta_\beta = \log \lfloor 1 / (4 \beta) \rfloor / \log(1 / (\alpha_0 \beta)) \to 1$ as $\beta \to 0^+$. This preserves the main dimension bound $\dim_{\mathrm{H}} S \ge 1 / (1 + \omega)$ of Proposition 1 verbatim (`proposition_dimension_general`, `proposition_dimension_fixed_beta`, `proposition_dimension` in `Dimension.lean`).

---

### 3. Lemma 1 (`New_file.tex:666–675`, `arXiv:2608.25349`)

- **Compiled statement**: The second sentence of Lemma 1 states: "Moreover, $x \in \mathbf{Bad}^\gamma$ if and only if there exists $\varepsilon > 0$ such that $g_t \Lambda_x^\gamma \in \mathcal{F}_\varepsilon$ for all sufficiently large $t \ge 0$."
- **Issues**:
  1. **Zero shift ($\gamma \in \mathbb{Z}$)**: At $\gamma = 0$, $x = \sqrt{2} \in \mathbf{Bad}^0 = \mathbf{Bad}$, yet $0 = g_t u_{\sqrt{2}}(0, 0) \in g_t \Lambda_{\sqrt{2}}^0$ for all $t$, so $g_t \Lambda_{\sqrt{2}}^0 \notin \mathcal{F}_\varepsilon$ for every $\varepsilon > 0$.
  2. **Negative denominators ($q < 0$) for $\gamma \notin \mathbb{Z}$**: The grid $g_t \Lambda_x^\gamma = \{(e^t(p + \gamma - qx), e^{-t} q) : (p, q) \in \mathbb{Z}^2\}$ ranges over all $q \in \mathbb{Z}$, not only $q \ge 1$. Points with $q < 0$ correspond to $\|-q x - (-\gamma)\|_{\mathbb{Z}}$, so $g_t \Lambda_x^\gamma \in \mathcal{F}_\varepsilon$ eventually is equivalent to $x \in \mathbf{Bad}^\gamma \cap \mathbf{Bad}^{-\gamma}$ rather than $x \in \mathbf{Bad}^\gamma$ alone. Specifically, for $x = \sqrt{2}$ and $\gamma = 1 - \sqrt{2} \notin \mathbb{Z}$, one has $x \in \mathbf{Bad}^\gamma$ (since $\|q\sqrt{2} - (1 - \sqrt{2})\|_{\mathbb{Z}} = \|(q + 1)\sqrt{2}\|_{\mathbb{Z}}$), while $(p, q) = (-1, -1)$ gives $(0, -e^{-t}) \in g_t \Lambda_x^\gamma$ with norm $e^{-t} \to 0$.
- **Formal counterexamples**:
  - `Papers.arxiv_2608_25349.not_dani_inhomogeneous_zero` (`LatticeGrid.lean`)
  - `Papers.arxiv_2608_25349.not_dani_inhomogeneous_one_sided` (`LatticeGrid.lean`)
- **Adjusted formulations**:
  - `Papers.arxiv_2608_25349.lemma_dani_inhomogeneous` and `lemma_dani_inhomogeneous_circle` (`LatticeGrid.lean`) prove that for $\gamma \notin \mathbb{Z}$ (equivalently $\gamma \ne 0$ in $\mathbb{R}/\mathbb{Z}$), $x \in \mathbf{Bad}^\gamma \cap \mathbf{Bad}^{-\gamma}$ if and only if there exist $\varepsilon > 0$ and $T_0 \in \mathbb{R}$ with $g_t \Lambda_x^\gamma \in \mathcal{F}_\varepsilon$ for all $t \ge T_0$.
  - `Papers.arxiv_2608_25349.lemma_dani_inhomogeneous_of_gridAvoidance` (`LatticeGrid.lean`) proves the implication needed in Subsection 4.3 directly: if $g_t \Lambda_x^\gamma \in \mathcal{F}_\varepsilon$ for all $t \ge T_0$ (with $\varepsilon > 0$), then $x \in \mathbf{Bad}^\gamma$.

---

### 4. Lemma 6 (`New_file.tex:1079–1097`, `arXiv:2608.25349`)

- **Compiled statement**: Lemma 6 states that after Alice's auxiliary cusp-entry move $z = a_1 / a_2 + \alpha$ from a state in $\mathcal{K}_\delta \cap \mathcal{F}_\delta$, "the resulting homogeneous trajectory enters a cusp corridor $\mathcal{K}_\theta$, with $\theta = \theta(\delta)$, and the inhomogeneous trajectory remains in $\mathcal{F}_{\theta'}$, with $\theta' = \theta'(\delta)$."
- **Issue**: Applying $g_{t(\alpha)} u_{a_1/a_2 + \alpha}$ to the chosen primitive vector $a = (a_1, a_2) \in \Lambda$ produces a vector of exact sup-norm $\sqrt{\alpha} |a_2|$ (`norm_diagFlow_horocycle_auxShift`). For $\Lambda_0 = \mathbb{Z}^2 \in \mathcal{K}_\delta$ ($\delta \le 1$) and any bound $C > 0$ on $|a_2|$, $\sqrt{\alpha} |a_2| \to 0$ as $\alpha \to 0^+$, so no positive threshold $\theta = \theta(\delta)$ independent of $\alpha$ can contain the post-step homogeneous lattice across all $\alpha \in (0, 1/4)$.
- **Formal counterexample**:
  - `Papers.arxiv_2608_25349.not_auxiliary_cusp_uniform_hom_corridor` (`AuxiliaryStrategy.lean`)
- **Formalization**: `Papers.arxiv_2608_25349.lemma_auxiliary_cusp` (`AuxiliaryStrategy.lean`) proves the exact $\alpha$-dependent post-step homogeneous bound $\mathcal{K}_{\delta \sqrt{\beta \alpha} / 2}$ together with the **uniform** ($\alpha$-independent) inhomogeneous avoidance threshold $\mathcal{F}_{\eta_{\mathrm{aux}}(\delta, \delta', \beta)}$ and uniform wedge separation $\Delta_{a'}(H') \ge w_0(\delta, \delta')$. In `CombinedStrategy.lean`, `cuspRecovery_oneStep` (`OneStepDefault.lean`) uses the $\mathrm{SL}_2(\mathbb{R})$-invariance of wedge separation to return the homogeneous lattice from arbitrary cusp depth $\mathcal{K}_{\delta \sqrt{\beta \alpha}/2}$ back to a uniform compact set $\mathcal{K}_{\theta_{\mathrm{exit}}}$ while keeping the inhomogeneous grid inside a uniform avoidance region throughout.

## Source & Attribution

- **Title**: *Well and badly approximable sets, and rapid winning*
- **Author(s)**: Mumtaz Hussain, David Simmons
- **Copyright**: Copyright © 2026 Mumtaz Hussain, David Simmons (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.25349v2 (`arXiv:2608.25349v2`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary of Results

Every compiled definition, theorem, proposition, lemma, corollary, and mathematical remark in Sections 1–6 of `New_file.tex` (lines 1–1526) is formalized on canonical shared carriers (`Real.distInt`, `TauCeti.BadlyApproximable`, `TauCeti.psiApproximableSet`, `MeasureTheory.dimH`, `MeasureTheory.IsFrostmanMeasure`, `Dynamics.specialLinearIntSubgroup`, `Dynamics.unimodularLatticeOfCoset`, and `UnitAddCircle` for $\mathbb{R}/\mathbb{Z}$).

In particular, the main Hausdorff-dimension theorem (Theorem 1.3),
$$\dim_{\mathrm{H}}\bigl(\mathcal{W}(\tau) \cap \mathbf{Bad}^\gamma\bigr) = \frac{2}{\tau + 1} \qquad (\gamma \in (\mathbb{R}/\mathbb{Z}) \setminus \{0\},\ \tau \ge 1),$$
is proved verbatim as `theorem_jarnik_besicovitch_inter_inhomBad`. Five local discrepancies in intermediate statements and quantifiers of the preprint (including the missing $\gamma \ne 0$ and window/$\beta$ quantifier-order conditions in Theorem 1.4, the packing count $m_\beta = \lfloor 1/(4\alpha_0\beta)\rfloor$ in Proposition 1, the inhomogeneous Dani correspondence for $\gamma = 0$ and negative $q$ in Lemma 1, and the $\alpha$-dependence of the homogeneous cusp corridor in Lemma 6) are formally witnessed by counterexample theorems and paired with adjusted formulations that recover the full proof chain and Theorem 1.3; see [Formalization Notes](#formalization-notes). Section 6's open problems for future work are prose discussion items and are not formalized as axioms or theorems; the arithmetic obstructions proved in Section 6 are formalized in `Khintchine.lean`.

## Module Map

| Module | Contents |
|---|---|
| `Papers/arxiv-2608.25349.lean` | Umbrella export module for `Papers.arxiv_2608_25349`. |
| `Papers/arxiv-2608.25349/Defs.lean` | $\mathcal{W}(\psi)$, $\mathcal{W}(\tau)$, $\mathbf{Bad}$, $\mathbf{Bad}^\gamma$, $W^{\gamma_0}(\psi)$, $W^{\gamma_0}(\tau)$, $\Phi_\psi$, $\Psi_\psi$, and the strong $\Psi$-rapid game (`RapidBall`, `BobMove`, `AliceMove`, strategies, legal plays, Cantor intersection, `IsPsiRapidPlay`, `IsStrongPsiRapidWinningOn`, `IsEventuallyStrongPsiRapidWinningOn`). |
| `Papers/arxiv-2608.25349/Khintchine.lean` | Theorem 1.1 (`theorem_khintchine`), Theorem 1.2 (`theorem_jarnik_besicovitch`), Remark 1.4 (`wellApproxRpow_inter_badSet_eq_empty`), Remark 1.7 (`isPsiRapidPlay_const_one_iff`), Remark 1.8 (`IsStrongPsiRapidWinningOn.to_ordinary`, `IsEventuallyStrongPsiRapidWinningOn.to_ordinary`), and Section 6 arithmetic obstructions. |
| `Papers/arxiv-2608.25349/CantorSchedule.lean` | Power gauge `rpowGauge`, closed-ball packing `packCount`/`packBall`, packing counterexample (`not_exists_disjoint_closedBalls_packCount_alpha0`), and Section 2 ordinary/microscopic round schedule. |
| `Papers/arxiv-2608.25349/Dimension.lean` | Cantor play tree, Frostman pushforward measure, Proposition 1 (`proposition_dimension_general`, `proposition_dimension_fixed_beta`, `proposition_dimension`), and Corollary 1 (`corollary_gauge_comparable`). |
| `Papers/arxiv-2608.25349/SL2Dynamics.lean` | $G = \mathrm{SL}_2(\mathbb{R})$, $\Gamma = \mathrm{SL}_2(\mathbb{Z})$, $X = G/\Gamma$, unimodular grids $Y$, $g_t$, $u_x$, $\mathcal{K}_\delta$, $\mathcal{F}_\delta$, wedge separation $\Delta_a$, primitive lattice vectors, and Subsection 3.2 ball-grid correspondence. |
| `Papers/arxiv-2608.25349/LatticeGrid.lean` | Lemma 1 (`lemma_dani_homogeneous`, `lemma_dani_homogeneous_isCompact_closure`, `lemma_dani_inhomogeneous_of_gridAvoidance`, `lemma_dani_inhomogeneous`, `lemma_dani_inhomogeneous_circle`), Dani sharpness counterexamples (`not_dani_inhomogeneous_zero`, `not_dani_inhomogeneous_one_sided`), and Lemma 2 (`lemma_lattice_minimum`). |
| `Papers/arxiv-2608.25349/OneStepDefault.lean` | One-step $\mathrm{SL}_2(\mathbb{R})$ distortion bounds, sign-aligned horocycle shifts, homogeneous default step, cusp-recovery step (`cuspRecovery_oneStep`), and Lemma 3 (`lemma_homogeneous`). |
| `Papers/arxiv-2608.25349/DefaultStrategy.lean` | Inhomogeneous default step, interleaved default strategy, finite-segment and infinite-tail recovery, Lemma 4 (`lemma_inhomogeneous`), and Lemma 5 (`lemma_default_recovery`). |
| `Papers/arxiv-2608.25349/AuxiliaryStrategy.lean` | Auxiliary primitive vector selection, Lemma 6 (`lemma_auxiliary_cusp`), homogeneous cusp-corridor sharpness counterexample (`not_auxiliary_cusp_uniform_hom_corridor`), and Lemma 7 (`lemma_auxiliary_Psi`). |
| `Papers/arxiv-2608.25349/CombinedStrategy.lean` | Four-mode combined winning strategy (Subsection 4.3), discrete/continuous grid avoidance, and fixed-$(\alpha, \beta)$ winning theorem `isStrongPsiRapidWinningOn_wellApprox_inter_inhomBad`. |
| `Papers/arxiv-2608.25349/WinningStrategy.lean` | Amended Theorem 1.4 (`theorem_main_fixed_beta`, `theorem_main_window_comparable`, `theorem_main_rpow`, `theorem_main_rpowGauge`), Theorem 1.3 (`theorem_jarnik_besicovitch_inter_inhomBad`), and concrete joint witness (`theorem_main_and_jb_nonvacuous`). |
| `Papers/arxiv-2608.25349/MainErrata.lean` | Zero-shift sharpness counterexamples for Theorem 1.4 (`not_theorem_main_zero_shift`, `not_theorem_main_zero_shift_eventually`) and lacunary counterexample construction (`lacunaryQ`, `lacunaryPsi`). |
| `Papers/arxiv-2608.25349/FixedWindowErrata.lean` | Fixed-window sharpness counterexample for Theorem 1.4 across all small $\beta > 0$ (`not_theorem_main_fixed_window_all_beta`). |

## Source-to-Lean Correspondence

| Paper Item (`New_file.tex`) | Lean Declaration(s) (`Papers.arxiv_2608_25349`) | Status |
|---|---|---|
| Theorem 1.1 (L67–79) | `theorem_khintchine`, `theorem_khintchine_zero`, `theorem_khintchine_one` | Exact |
| Theorem 1.2 (L87–93) | `theorem_jarnik_besicovitch` | Exact |
| Theorem 1.3 (L124–128; Sec. 5, L1315–1348) | `theorem_jarnik_besicovitch_inter_inhomBad`, `theorem_main_and_jb_nonvacuous` | Exact |
| Remark 1.4 (L142–146) | `wellApproxRpow_inter_badSet_eq_empty` | Exact |
| Definitions 1.5–1.6 (L157–197) | `RapidBall`, `BobMove`, `AliceMove`, `IsLegalPlay`, `IsPsiRapidPlay`, `AliceWinsPlay`, `IsStrongPsiRapidWinningOn`, `IsEventuallyStrongPsiRapidWinningOn` | Exact |
| Remarks 1.7–1.8 (L199–217) | `isPsiRapidPlay_const_one_iff`, `IsStrongPsiRapidWinningOn.to_ordinary`, `IsEventuallyStrongPsiRapidWinningOn.to_ordinary` | Exact |
| Theorem 1.4 (L252–257; Subsec. 4.3, L1244–1314) | `theorem_main_fixed_beta`, `theorem_main_window_comparable`, `theorem_main_rpow`, `theorem_main_rpowGauge`; counterexamples `not_theorem_main_zero_shift`, `not_theorem_main_zero_shift_eventually`, `not_theorem_main_fixed_window_all_beta` | Repaired (see `## Formalization Notes`) |
| Proposition 1 (L310–338) | `proposition_dimension`, `proposition_dimension_general`, `proposition_dimension_fixed_beta`; counterexample `not_exists_disjoint_closedBalls_packCount_alpha0` | Conclusion exact; intermediate packing count repaired (see `## Formalization Notes`) |
| Corollary 1 (L537–545) | `corollary_gauge_comparable` | Exact |
| Lemma 1 (L666–675) | `lemma_dani_homogeneous`, `lemma_dani_homogeneous_isCompact_closure`, `lemma_dani_inhomogeneous_of_gridAvoidance`, `lemma_dani_inhomogeneous`, `lemma_dani_inhomogeneous_circle`; counterexamples `not_dani_inhomogeneous_zero`, `not_dani_inhomogeneous_one_sided` | Homogeneous exact; inhomogeneous repaired (see `## Formalization Notes`) |
| Lemma 2 (L691–700) | `lemma_lattice_minimum` | Exact |
| Lemma 3 (L864–873) | `lemma_homogeneous` | Exact |
| Lemma 4 (L957–964) | `lemma_inhomogeneous` | Exact |
| Lemma 5 (L1052–1059) | `lemma_default_recovery` | Exact |
| Lemma 6 (L1079–1097) | `lemma_auxiliary_cusp`; counterexample `not_auxiliary_cusp_uniform_hom_corridor` | Repaired (see `## Formalization Notes`) |
| Lemma 7 (L1216–1227) | `lemma_auxiliary_Psi` | Exact |
| Section 6 arithmetic obstructions (L1373–1392) | `inhomWellApproxSet_inter_inhomBadSet_eq_empty`, `inhomWellApproxCircleSet_inter_inhomBadCircleSet_eq_empty`, `inhomWellApproxRpow_rat_inter_badSet_eq_empty` | Exact |

## Verification

Verify the entire formalization from the repository root with:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2608_25349'
```
