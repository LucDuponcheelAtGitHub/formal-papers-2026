# Formalization of `arXiv:2608.11771` — *Bijective proofs of several conjectures on Jacobi permutations*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Notes on minor statement discrepancies observed in `Jacobi-V0804.tex`
(`arXiv:2608.11771`, staged 2026-08-12), together with compiling counterexamples and sharp
amended identities in [`ErrataCounterexamples.lean`](Papers/arxiv_2608_11771/ErrataCounterexamples.lean) and
[`SimsunPsiBijection.lean`](Papers/arxiv_2608_11771/SimsunPsiBijection.lean).

1. **Complementation offset in the proof of Lemma `lem-Alt` (`Jacobi-V0804.tex`, Section 2, line 1181)**:
   - **Printed statement**: In the base case $i = 1$, after removing $\sigma_1 = k$ and decrementing each letter $> k$ by $1$ to obtain $\tau = \tau_1 \tau_2 \cdots \tau_{n-1} \in \mathfrak{S}_{n-1}$, the proof defines $\eta(\sigma) = (n + 1 - \tau_1)(n + 1 - \tau_2) \cdots (n + 1 - \tau_{n-1})$ and asserts that $\eta(\sigma) \in \mathrm{Alt}_{n-1}$ with first letter $n - k$.
   - **Note**: Since $\tau$ is a permutation of $[n - 1]$, complementing by $n + 1 - \tau_j$ maps $[n - 1]$ onto $\{2, \dots, n\}$ rather than $[n - 1]$, and maps $\tau_1 = k$ to $n + 1 - k$ rather than $n - k$. At $n = 4, i = 1, k = 2$, taking $\sigma = 2\,3\,1\,4 \in \mathrm{Alt}_{4, 1, 2}$ gives $\tau = 2\,1\,3$; the printed formula yields $3\,4\,2 \notin \mathrm{Alt}_3$ with first letter $3 \ne 4 - 2 = 2$ (verified in `eta_line1181_offset_counterexample` in `ErrataCounterexamples.lean`).
   - **Formalization**: The complementation on $\mathfrak{S}_{n-1}$ is $n - \tau_j$ (`eta`, `etaEquiv` in `KppForestBijection.lean`), which maps $2\,3\,1\,4$ to $2\,3\,1 \in \mathrm{Alt}_3$ with first letter $n - k = 2$ and proves $|\mathrm{Alt}_{n,1,k}| = E_{n-1, n-k}$ (`lem_Alt`).

2. **Sign and domain lower bound in Theorem `thm-main2` (`Jacobi-V0804.tex`, Section 1, lines 385–387, and Section 4.1, lines 2791, 2796)**:
   - **Printed statements**: On line 2796, the proof of the second identity of `eq-equidistribution` writes $\mathrm{last}(\pi) = \mathrm{last}(\Theta(\pi)) - 1$. In addition, Theorem `thm-main2` (lines 385–387) states both identities of `eq-equidistribution` for $n \ge 1$, whereas Section 4.1 (line 2791) sets $n \ge 2$ and Section 1 (line 306) defines $\mathcal{RS}_m$ for $m \ge 1$.
   - **Note**:
     - Under $\Theta = \theta^{-1} \circ \psi \circ \lambda \circ \theta$, $\lambda$ decreases every label by $1$ while $\theta$, $\psi$, and $\theta^{-1}$ preserve $\mathrm{last}$, so $\mathrm{last}(\Theta(\pi)) = \mathrm{last}(\pi) - 1$, i.e., $\mathrm{last}(\pi) = \mathrm{last}(\Theta(\pi)) + 1$ (which is what gives $n + 1 - \mathrm{last}(\pi) = n - \mathrm{last}(\Theta(\pi))$ in `eq-equidistribution`). At $n = 2$ on $\pi = 1\,2 \in \mathcal{A}^{\mathrm{II}}_2$, $\Theta(1\,2) = 1 \in \mathcal{RS}_1$, giving $\mathrm{last}(\pi) = 2 \ne 1 - 1 = 0$ (verified in `thetaSimsun_line2796_sign_counterexample` in `SimsunPsiBijection.lean`).
     - At $n = 1$, $\mathcal{RS}_{n-1} = \mathcal{RS}_0$ consists only of the empty permutation $\varepsilon$, whose last letter is undefined (`eq_equidistribution_second_n_one_boundary` in `SimsunPsiBijection.lean`).
   - **Formalization**: `thetaSimsun_stats` proves $\mathrm{last}(\pi) = \mathrm{last}(\Theta(\pi)) + 1$ and $n + 1 - \mathrm{last}(\pi) = n - \mathrm{last}(\Theta(\pi))$ for all $n \ge 2$, yielding `eq_equidistribution_second` and `thm_main2` for $n \ge 2$; under the empty-word convention $\mathrm{last}(\varepsilon) = 0$ (`(last? u).getD 0`), `thm_main2_all_pos` extends both identities to all $n \ge 1$.

3. **Constant-term mismatch in the cited Foata–Schützenberger generating function (`Jacobi-V0804.tex`, Section 1, lines 408–410)**:
   - **Printed statement**: Lines 408 and 410 recall
     $$\sum_{n\ge 0}\sum_{\pi\in \mathcal{A}^{\mathrm{I}}_n} t^{\mathrm{des}(\pi)+1} \frac{z^n}{n!} = \frac{\rho(1 + w e^{\rho z})}{1 - w e^{\rho z}}, \qquad D(t; z) - 1 = \frac{1}{t}\!\left(\frac{\rho(1 + w e^{\rho z})}{1 - w e^{\rho z}} - 1\right),$$
     where $\rho = \sqrt{1 - 2t}$ and $w = (1 - \rho)/(1 + \rho)$.
   - **Note**: For $n = 0$, $\mathcal{A}^{\mathrm{I}}_0 = \{\varepsilon\}$ with $\mathrm{des}(\varepsilon) = 0$, so the $z^0$ coefficient of the left-hand sum on line 408 is $t^1 = t \ne 1$, whereas $\rho(1 + w e^{\rho z})/(1 - w e^{\rho z}) = 1 + t(D(t; z) - 1)$ has $z^0$ coefficient $1$ (verified in `foataSchutzenberger_line408_counterexample` in `ErrataCounterexamples.lean`).
   - **Formalization**: Replacing the $n = 0$ summand $t$ by $1$ (i.e., taking the sum over $n \ge 1$ plus $1$) yields the exact power-series identity `(andreIDesPlusOneEGF + C (1 - t)) * M_D = C ρ * (C (1 + ρ) + C (1 - ρ) * Eρ)` (`foataSchutzenberger_series_repaired`) and `C t * (D_series - 1) = (andreIDesPlusOneEGF + C (1 - t)) - 1` (`eq_jacobi_D_sub_one_repaired`).

## Source & Attribution

- **Title**: *Bijective proofs of several conjectures on Jacobi permutations*
- **Author(s)**: Zhicong Lin, Yongzhou Wen, Sherry H. F. Yan
- **Copyright**: Copyright © 2026 Zhicong Lin, Yongzhou Wen, Sherry H. F. Yan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.11771 (`arXiv:2608.11771v1`, staged `Jacobi-V0804.tex`, 2026-08-12); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Complete Lean 4 (`v4.36.0`, `module` system) formalization of Zhicong Lin, Yongzhou Wen, and Sherry H. F. Yan, *Bijective proofs of several conjectures on Jacobi permutations* (`Jacobi-V0804.tex`), exported from [`Papers/arxiv_2608_11771.lean`](Papers/arxiv_2608_11771/) inside `namespace Papers.arxiv_2608_11771`.

- **Reused Shared Libraries**:
  - `PaperLib.Combinatorics.AlternatingPerm.Basic` (`Equiv.Perm.IsUpDown`, `Equiv.Perm.upDownPerms`, `Nat.eulerZigzag`, `Nat.eulerZigzag_def`)
  - `PaperLib.Combinatorics.PermutationPattern.TopStatistics` (`Equiv.Perm.toWord`, `Equiv.Perm.ofWord`, `Equiv.Perm.ascentCount`, `Equiv.Perm.descentCount`)
  - `PaperLib.Combinatorics.RecursiveTree.OrderedTree` and `PaperLib.Combinatorics.RecursiveTree.OrderedForest` (`OrderedTree`, `OrderedForest`, preorder traversals, heap/child-order API)
  - `PaperLib.Combinatorics.Analytic.GeneratingSeries` (`PowerSeries.egf` and `MvPowerSeries` EGF machinery)
  - `PaperLib.RingTheory.PowerSeries.Sqrt` (`PowerSeries.posSqrt`)
  - `TauCeti.RingTheory.PowerSeries.Exp` and `TauCeti.RingTheory.MvPowerSeries.Derivative`
- **Truthful Scope**: All definitions, constructions, figure verifications, intermediate lemmas, the three resolved Henke–Hoffman–Stephens–Yuan–Zhuang conjectures (`con1`, `con2`, `con3`), Theorems `thm-main`, `thm-main2`, and `thm:jacobi-F-closed`, and the bijective proofs of Sections 2–5 are formalized in full, including `## Formalization Notes` counterexamples and amended statements for three minor clerical discrepancies in the source preprint.

## Mathematical Summary

1. **Permutation Carriers, Statistics & Standardization (`Defs.lean`, `Standardization.lean`)**:
   - Defines `IsPermOf`, `permFinset`, `permFinsetN`, and the explicit equivalence `oneBasedWordEquivPerm` to `Equiv.Perm (Fin n)`.
   - Defines `firstLetter`, `lastLetter`, `cpen`, `ascbot`, `desbot`, `asc`, `des`, `splitMin`, alternating words (`altPerms`, `altPermsEquivUpDownPerms`, `card_altPerms`), Entringer numbers (`entringer`, `entringer_eq_card_altPerms`, `sum_entringer_eq_eulerZigzag`), Jacobi permutations (`isJacobiDirect_iff_isJacobiRec`, `jacobiPerms`), André I/II permutations (`IsAndreIPerm`, `IsAndreIIPerm`), Simsun permutations (`IsSimsunPerm`, `simsunPerms`), counting functions, and generating polynomials `jacobiAscPoly` / `jacobiLastAscPoly`.
   - Builds `orderTransfer` invariance across order-isomorphic finite sets of natural numbers.
2. **KPP Forest Bijection & Conjectures 1 and 2 (`KppConjecture2.lean`, `KppForestBijection.lean`)**:
   - Formalizes increasing trees (`IsIncreasingTree`), increasing even trees (`IsEvenIncreasingTree`), `fleaf`, `sleaf`, the bijection `κ` (`lem_kappa`), the KPP sequence encoding `ω` (`IsZSeq`, `lem_omega`), and the forest insertion bijection `μ : Z_n ≃ ET_n` (`lem_mu`, Figure 2 `fig:kpp-forward-process`).
   - Proves `lem_comp` (`ν = μ ∘ ω`), `lem_Alt` (with repaired `n - τ_j` complementation), the bijective Entringer recurrence (`entringer_recurrence`), `delta = κ⁻¹ ∘ ν`, `conjecture_2`, `jCpenLast_symm`, `eq_J_last_left`, `conjecture_1`, and `card_jacobiPermsN_eq_eulerZigzag`.
3. **Tree Bijection `Φ` and Main Bijection `Ω` (`BinaryTree.lean`, `ThetaBijections.lean`, `PhiTransform.lean`, `MainBijectionOmega.lean`)**:
   - Formalizes increasing binary trees, `theta`, `lem_theta_andre1`, `lem_theta_andre2`, `lem_theta_simsun`, and concrete figure checks (`fig2_checks` for Figure 3 `fig:increasing-binary-tree-19-reference-proportion`, `fig3_checks` for Figure 6 `fig:tree-psi`).
   - Formalizes the root-repair transformation `phiTransform` (`α`/`β` steps, `lem_phi`), its step-recovery inverse `phiTransformInv` (`lem_phi_reverse`), the Jacobi tree bijection `xi` (`lem_xi`), the recursive tree bijection `phiMap` (`thm_Phi`, `lem_Phi`), and `omegaMain = θ⁻¹ ∘ Φ ∘ ξ` (`thm_main`, `eq_Omega`, `conjecture_3`, `eq_J_last_right`).
4. **André–Entringer Equidistributions (`SimsunPsiBijection.lean`, `FoataHanBijection.lean`, `AndreEquidistribution.lean`)**:
   - Formalizes Schützenberger-type *jeu de taquin* `psi` (`lem_psi`), label decrement `lambdaEquiv`, and `thetaSimsunEquiv` (`eq_equidistribution_second` for `n ≥ 2`).
   - Formalizes the left-to-right minima factorization `ltrFactor`, `spike`, the Foata–Han involution `foataHanG`, the recursive bijection `foataHanH`, `gammaBijection = h ∘ g` (`prop_Gamma`, `eq_equidistribution_first`), combined `thm_main2` / `thm_main2_all_pos`, Euler-number cardinalities (`card_andreIPermsN_eq_eulerZigzag`, `card_andreIIPermsN_eq_eulerZigzag`, `card_simsunPerms_eq_eulerZigzag_succ`), and `andre_entringer_equidistribution`.
5. **Exponential Generating Functions (`PolynomialRecurrences.lean`, `GeneratingFunction.lean`)**:
   - Proves polynomial recurrences `jacobiAscPoly_succ`, `card_andreIPermsN_succ`, and `eq_jacobi_J_recurrence`.
   - Proves the differential/Pythagorean system `lem_jacobi_D`, equinumerosity `card_jacobiPerms_eq_card_andreIPerms`, the closed form `eq_jacobi_D_closed` for $D(t; z)$, the PDE system `eq_jacobi_F_boundary` / `eq_jacobi_F_differential` / `eq_jacobi_H_formula` / `eq_jacobi_F_in_D`, and the closed form for $F(t; x, y)$ in both iterated (`thm_jacobi_F_closed`) and flat 3-variable (`thm_jacobi_F_closed_mv3`) formal power series.

## Source Correspondence

| Source Item (`Jacobi-V0804.tex`) | Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1, Permutations, stats, $E_{n,k}$ (L259–340) | `Defs.lean` | `IsPermOf`, `altPerms`, `entringer`, `IsJacobiPerm`, `IsAndreIPerm`, `IsAndreIIPerm`, `IsSimsunPerm`, `jacobiAscPoly`, `jacobiLastAscPoly` |
| Sec. 1, Conj. 1 (`\label{con1}`, L348–349) | `KppForestBijection.lean` | `conjecture_1`, `eq_J_last_left`, `jCpenLast_symm` |
| Sec. 1, Conj. 2 (`\label{con2}`, L352–354) | `KppForestBijection.lean` | `conjecture_2`, `deltaRefinedEquiv` |
| Sec. 1, Conj. 3 (`\label{con3}`, L357–358) & `eq-J-last` | `MainBijectionOmega.lean` | `conjecture_3`, `conjecture_3_guarded`, `eq_J_last_right` |
| Sec. 1, Thm. `thm-main` (`eq-omega`, `eq-Omega`, L365–375) | `MainBijectionOmega.lean` | `omegaMainEquiv`, `thm_main`, `thm_main_guarded`, `eq_Omega` |
| Sec. 1, Thm. `thm-main2` (`eq-equidistribution`, L384–389) | `SimsunPsiBijection.lean`, `AndreEquidistribution.lean` | `eq_equidistribution_second`, `eq_equidistribution_first`, `thm_main2`, `thm_main2_all_pos` |
| Sec. 1, `eq:jacobi-D-closed` (L390–404) & Sec. 5 `lem:jacobi-D` | `GeneratingFunction.lean` | `D_series`, `lem_jacobi_D`, `eq_jacobi_D_closed` |
| Sec. 1, `thm:jacobi-F-closed` (L419–447) & Sec. 5 (L3030–3145) | `GeneratingFunction.lean` | `F_series`, `eq_jacobi_F_in_D`, `thm_jacobi_F_closed`, `thm_jacobi_F_closed_mv3` |
| Sec. 2, `lem-kappa`, `lem-omega`, `lem-mu`, `lem-comp`, `lem-Alt` | `KppConjecture2.lean`, `KppForestBijection.lean` | `lem_kappa`, `lem_omega`, `lem_mu`, `lem_comp`, `lem_Alt`, `entringer_recurrence` |
| Sec. 3, `thm-xi`, `thm-theta`, `lem-phi`, `lem-phi-reverse`, `lem-Phi`, `thm-Phi` | `ThetaBijections.lean`, `PhiTransform.lean`, `MainBijectionOmega.lean` | `lem_theta_andre1`, `lem_xi`, `lem_phi`, `lem_phi_reverse`, `lem_Phi`, `thm_Phi` |
| Sec. 4.1, `lem-theta-andre2`, `lem-theta-simsun`, `lem-psi` | `ThetaBijections.lean`, `SimsunPsiBijection.lean` | `lem_theta_andre2`, `lem_theta_simsun`, `lem_psi`, `thetaSimsunEquiv` |
| Sec. 4.2, `g`, `h`, `prop:Gamma` (L2802–2955) | `FoataHanBijection.lean`, `AndreEquidistribution.lean` | `foataHanGEquiv`, `spike_foataHanG`, `des_foataHanG`, `foataHanHEquiv`, `gammaBijectionEquiv`, `prop_Gamma` |
| Sec. 1 & 4.1 & 2 Formalization notes | `ErrataCounterexamples.lean`, `SimsunPsiBijection.lean` | `eta_line1181_offset_counterexample`, `foataSchutzenberger_line408_counterexample`, `thetaSimsun_line2796_sign_counterexample` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| [`Papers/arxiv_2608_11771/Defs.lean`](Papers/arxiv_2608_11771/Defs.lean) | 1,286 |
| [`Papers/arxiv_2608_11771/Standardization.lean`](Papers/arxiv_2608_11771/Standardization.lean) | 392 |
| [`Papers/arxiv_2608_11771/BinaryTree.lean`](Papers/arxiv_2608_11771/BinaryTree.lean) | 1,041 |
| [`Papers/arxiv_2608_11771/ThetaBijections.lean`](Papers/arxiv_2608_11771/ThetaBijections.lean) | 721 |
| [`Papers/arxiv_2608_11771/KppConjecture2.lean`](Papers/arxiv_2608_11771/KppConjecture2.lean) | 1,150 |
| [`Papers/arxiv_2608_11771/PolynomialRecurrences.lean`](Papers/arxiv_2608_11771/PolynomialRecurrences.lean) | 1,173 |
| [`Papers/arxiv_2608_11771/KppForestBijection.lean`](Papers/arxiv_2608_11771/KppForestBijection.lean) | 1,488 |
| [`Papers/arxiv_2608_11771/GeneratingFunction.lean`](Papers/arxiv_2608_11771/GeneratingFunction.lean) | 1,482 |
| [`Papers/arxiv_2608_11771/PhiTransform.lean`](Papers/arxiv_2608_11771/PhiTransform.lean) | 1,485 |
| [`Papers/arxiv_2608_11771/MainBijectionOmega.lean`](Papers/arxiv_2608_11771/MainBijectionOmega.lean) | 915 |
| [`Papers/arxiv_2608_11771/SimsunPsiBijection.lean`](Papers/arxiv_2608_11771/SimsunPsiBijection.lean) | 666 |
| [`Papers/arxiv_2608_11771/FoataHanBijection.lean`](Papers/arxiv_2608_11771/FoataHanBijection.lean) | 1,137 |
| [`Papers/arxiv_2608_11771/AndreEquidistribution.lean`](Papers/arxiv_2608_11771/AndreEquidistribution.lean) | 1,098 |
| [`Papers/arxiv_2608_11771/ErrataCounterexamples.lean`](Papers/arxiv_2608_11771/ErrataCounterexamples.lean) | 238 |
| [`Papers/arxiv_2608_11771.lean`](Papers/arxiv_2608_11771/) | 80 |
| **Total (`Papers/arxiv-2608.11771*`)** | **14,352** |
