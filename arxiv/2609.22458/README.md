# `arxiv-2609.22458`: On the Zero-Mass Problem of Bandle, Levine, and Zhang

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of:

> **Mohamed Jleli and Bessem Samet**, *On the Zero-Mass Problem of Bandle, Levine, and Zhang* (`arXiv:2609.22458`, staged source `paper.tex`, dated 2026-09-18; no separate version metadata JSON is staged).

All declarations reside in `namespace TauCeti.PDE`, compile with zero `sorry`s, and depend strictly on standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).

---

## Formalization Notes

Source: `arXiv:2609.22458` (`paper.tex`, dated 2026-09-18; no separate version metadata file is staged), Mohamed Jleli and Bessem Samet, *On the Zero-Mass Problem of Bandle, Levine, and Zhang*.

None.

## Source & Attribution

- **Title**: *On the Zero-Mass Problem of Bandle, Levine, and Zhang*
- **Author(s)**: Mohamed Jleli, Bessem Samet
- **Copyright**: Copyright © 2026 Mohamed Jleli, Bessem Samet (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.22458 (`arXiv:2609.22458v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Notes

- **Main zero-mass theorem and proof**: Covers Definition `\label{D-weak}` (`TauCeti.PDE.IsGlobalWeakSemilinearHeat`), the initial-trace remark, Theorem `\label{T-main}` (`TauCeti.PDE.not_isGlobalWeakSemilinearHeat_zero_mass`, plus a generalization to arbitrary finite-dimensional real inner product spaces in `TauCeti.PDE.not_isGlobalWeakSemilinearHeat_of_integral_zero_not_ae_zero`), and every step of the Section 2 proof. Following standard $L^1(\mathbb{R}^N)$ PDE convention, $w \not\equiv 0$ is formalized as `¬ w =ᵐ[volume] 0` (with an accompanying pointwise corollary `not_isGlobalWeakSemilinearHeat_zero_mass_of_continuous` when `w` is continuous).
- **Bandle--Levine--Zhang regimes and supercritical sharpness**: Covers all four regimes of Theorem `\label{T-BLZ}` for global weak solutions: subcritical and critical positive-mass nonexistence (`T-BLZ`(i)–(ii)), supercritical ($p > N / (N - 2)$) global weak-solution existence across positive-mass, zero-mass (`TauCeti.PDE.blz_supercritical_zero_mass_existence`), and negative-mass continuous integrable forcings via explicit steady-state solutions $u(t, x) = v(x)$ (matching the Cauchy existence regimes of `T-BLZ`(iii) via steady profiles), and unconditional negative-mass existence (`T-BLZ`(iv)).
- **Section 1 remark and 3D witnesses**: Includes the proof that $w^- \notin L^1((0, \infty) \times \mathbb{R}^N)$ for every nontrivial integrable zero-mass forcing $w$ (lines 254–277), together with explicit 3D two-bump zero-mass witnesses at $p = 2$ and $p = 3$.

---

## Module Architecture

| Module | Scope |
|:--- |:--- |
| `Papers/arxiv_2609_22458.lean` | Umbrella module re-exporting the formalization |
| `Papers/arxiv_2609_22458/PerturbedCutoff.lean` | Perturbed unit test function $H_\varepsilon = 1 + \varepsilon\psi$, uniform bounds, $K_2(H_\varepsilon)$ estimate, disjoint-support $K_2$ splitting $K_2(H_\varepsilon \theta) = K_2(\theta) + K_2(H_\varepsilon)$, dominated convergence, and uniform $\frac{1}{2}\varepsilon A$ lower bounds |
| `Papers/arxiv_2609_22458/ZeroMass.lean` | Test-function vanishing at $t = 0$, subcritical and critical zero-mass nonexistence on general inner product spaces, and Euclidean specialization |
| `Papers/arxiv_2609_22458/ThresholdAndWitnesses.lean` | Critical exponent $p_c(N) = N / (N - 2)$, Bandle--Levine--Zhang regimes, sharp zero-mass critical dichotomy, $w^-$ space-time non-integrability remark, and 3D zero-mass witnesses |
| `## Formalization Notes` | Formalization notes record (`None.`) |

Foundational parabolic capacity infrastructure (`MemLpLoc`, `IsParabolicTestFun`, `IsGlobalWeakSemilinearHeat`, capacity functionals $J_1, J_2, I_0, I_1, K_0, K_2$, a priori estimates, rescaled time and radial/logarithmic cutoffs, positive-mass nonexistence, and steady-state witnesses) is imported from `PaperLib.Analysis.PDE.ParabolicCapacity`.

---

## Source Correspondence (`paper.tex`)

| Source Location (`paper.tex`) | Mathematical Content | Lean Declarations (`TauCeti.PDE`) | Module |
|:--- |:--- |:--- |:--- |
| Section 1, `\label{T-BLZ}`(i)–(ii) (L159–184) | Subcritical & critical positive-mass nonexistence ($N \ge 3$) | `blz_subcritical_pos_mass_nonexistence`, `blz_critical_pos_mass_nonexistence` | `ThresholdAndWitnesses` |
| Section 1, `\label{T-BLZ}`(iii) (L188–196) | Supercritical ($p > \frac{N}{N-2}$) global weak existence (positive & zero mass) | `blz_supercritical_pos_mass_existence`, `blz_supercritical_zero_mass_existence` | `ThresholdAndWitnesses` |
| Section 1, `\label{T-BLZ}`(iv) (L201–205) | Negative-mass global weak existence for all $p > 1$ | `blz_neg_mass_existence` | `ThresholdAndWitnesses` |
| Section 1, lines 254–277 | Infinite space-time integral of $w^-$ for zero-mass $w \not\equiv 0$ | `integral_negPart_pos_of_integral_zero_not_ae_zero`, `lintegral_Ioi_prod_negPart_eq_top_of_integral_zero_not_ae_zero`, `not_integrableOn_negPart_Ioi_prod_of_integral_zero_not_ae_zero` | `ThresholdAndWitnesses` |
| Section 1, `\label{T-main}` & lines 132–138, 282–312 | Main zero-mass nonexistence theorem & critical threshold $p_c = \frac{N}{N-2}$ | `not_isGlobalWeakSemilinearHeat_zero_mass`, `not_isGlobalWeakSemilinearHeat_zero_mass_of_continuous`, `not_isGlobalWeakSemilinearHeat_of_integral_zero_not_ae_zero`, `zero_mass_critical_dichotomy` | `ZeroMass`, `ThresholdAndWitnesses` |
| Section 2, `\label{D-weak}` & Remark (L387–415) | Global weak solution in $L^p_{\mathrm{loc}}((0,\infty)\times\mathbb{R}^N)$ & $t = 0$ test trace | `IsGlobalWeakSemilinearHeat`, `IsParabolicTestFun.apply_zero_eq_zero` | `ParabolicCapacity.Defs`, `ZeroMass` |
| Section 2, `\label{J1}`–`\label{apriori}` (L422–462) | Capacity functionals $J_1, J_2$ and Young a priori bound | `parabolicTimeCapJ1`, `parabolicSpaceCapJ2`, `IsGlobalWeakSemilinearHeat.integral_forcing_mul_le`, `integral_forcing_mul_le_separable` | `ParabolicCapacity.Defs`, `ParabolicCapacity.Estimate` |
| Section 2, `\label{def-A}`–`\label{Heps-error}` (L464–497) | Perturbation $H_\varepsilon = 1 + \varepsilon\psi$, bounds, mass pairing, & $K_2$ error | `perturbedUnitTest`, `exists_perturbedUnitTest_mem_Icc`, `integral_mul_perturbedUnitTest_eq`, `spaceProfileCapK2_perturbedUnitTest_le` | `PerturbedCutoff` |
| Section 2, `\label{etaT-int}`–`\label{etaT-der}` (L499–519) | Power-rescaled temporal cutoff $\eta_T(t) = \eta^k(t / T)$ | `timePowerCutoff`, `timeProfileCapI0_timePowerCutoff`, `timeProfileCapI1_timePowerCutoff` | `ParabolicCapacity.Cutoffs` |
| Section 2, `\label{supp-psi-ball}`–`\label{J2-sub}`, `\label{w-varphi-lower}` (L521–725) | Subcritical radial cutoff, disjoint-support $K_2$ splitting, & $R \to \infty$ contradiction | `perturbedCutoff`, `perturbedCutoff_eq_add`, `spaceProfileCapK2_perturbedCutoff_eq_add`, `exists_integral_mul_perturbedCutoff_subcritical_ge`, `not_isGlobalWeakSemilinearHeat_of_integral_zero_not_ae_zero_subcritical` | `PerturbedCutoff`, `ZeroMass` |
| Section 2, `\label{bar-theta-one}`–`\label{w-bar-phiR-lower}` (L727–913) | Critical logarithmic radial cutoff, $T = R^2 \ln R$ scaling, & $R \to \infty$ contradiction | `criticalLogRadialCutoff`, `exists_spaceProfileCapK2_criticalLogRadialCutoff_le_of_exp_le`, `exists_integral_mul_perturbedCutoff_critical_ge`, `not_isGlobalWeakSemilinearHeat_of_integral_zero_not_ae_zero_critical` | `ParabolicCapacity.CriticalCutoffs`, `PerturbedCutoff`, `ZeroMass` |
