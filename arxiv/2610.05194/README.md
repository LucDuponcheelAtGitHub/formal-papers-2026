# Bohr-Type Inequalities for Integral Transforms of Operator-Valued Analytic Functions on Shifted Disks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Bohr-type inequalities for certain integral transforms of operator-valued analytic functions on shifted disc*
- **Author(s)**: Goutam Haldar, Kawsar Ali, Sujoy Majumder, Dilip Chandra Pramanik
- **Copyright**: Copyright © 2026 Goutam Haldar, Kawsar Ali, Sujoy Majumder, Dilip Chandra Pramanik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.05194 (`arXiv:2610.05194v1`); arXiv math.CV (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Mathematical Scope

This repository directory formalizes in Lean 4 (`v4.36.0`, using only standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`) the paper *Bohr-type inequalities for certain integral transforms of operator-valued analytic functions on shifted disc* (`arXiv:2610.05194`) by Goutam Haldar, Kawsar Ali, Sujoy Majumder, and Dilip Chandra Pramanik.

All compiled theorems, corollaries, applications, remarks, and supporting Schwarz–Pick lemmas from Sections 1–5 of the preprint are formalized, together with:
- Complete proofs of the underlying Hilbert-space defect operator calculus, Potapov–Halmos unit-ball Möbius transform, and finite-horizon Toeplitz Parseval contraction estimate in `PaperLib.Analysis.Complex.OperatorSchwarzPick.DefectMobius`, and of the Anderson–Rovnyak higher-order operator Schwarz–Pick inequality and Allu–Halder shifted-disk Taylor coefficient bound in `PaperLib.Analysis.Complex.OperatorSchwarzPick.AndersonRovnyak`.
- Full formalization of the $\beta$-Cesàro Bohr theorem and sharpness on $\Omega_\gamma$, its $\beta \to 1$ limit giving the classical Cesàro Bohr theorem on $\Omega_\gamma$, and its scalar and unit-disk specializations.
- Repaired formalization of the operator-valued Volterra Bohr theorem on $\Omega_\gamma$ under the unitarity condition $U \in \mathcal{U}(\mathcal{H})$ on $A_0 = a_0 U$, together with explicit counterexamples on $\ell^2(\mathbb{N})$ and $\mathbb{C}^2$ demonstrating why the un-repaired statement fails without unitarity (see `## Formalization Notes`).
- Explicit non-degenerate witnesses on $\mathcal{H} = \ell^2(\mathbb{N})$ with $\gamma = 1/2$ confirming joint satisfiability of all hypotheses and conclusions of both main theorems (`exists_nondegenerate_betaCesaroBohr_witness` and `exists_nondegenerate_volterraBohr_witness`).

---

## Section-to-Module Mapping

| Source Section & Results | Lean Module(s) | Key Declarations |
| :--- | :--- | :--- |
| **Sections 1–3**: Shifted disk $\Omega_\gamma$, affine biholomorphism $L_\gamma$, Taylor series, $\beta$-Cesàro / Cesàro / Volterra integral operators and majorants, critical radii $R_\beta, R, R_\gamma$, numerical enclosure $0.5828 < R_0 < 0.5829$ | `Papers.arxiv_2610_05194.Preliminaries` | `shiftedDisk`, `shiftedDiskToBall`, `ballToShiftedDisk`, `taylorCoeff`, `hasSum_taylorCoeff_of_differentiableOn_shiftedDisk`, `betaWeight`, `betaCesaroMajorant`, `cesaroMajorant`, `volterraMajorant`, `betaCesaroTransform`, `cesaroTransform`, `volterraTransform`, `hasSum_betaCesaroTransform`, `hasSum_cesaroTransform`, `hasSum_volterraTransform`, `betaCesaroRadius`, `cesaroRadius`, `volterraRadius`, `tendsto_betaCesaroRadius_nhdsWithin_one`, `volterraRadius_zero_gt`, `volterraRadius_zero_lt` |
| **Section 4**: Lemma 4.2 (Anderson–Rovnyak) & Lemma 4.1 (Allu–Halder) | `PaperLib.Analysis.Complex.OperatorSchwarzPick.DefectMobius`, `PaperLib.Analysis.Complex.OperatorSchwarzPick.AndersonRovnyak`, `Papers.arxiv_2610_05194.BetaCesaroBohr` | `ContinuousLinearMap.norm_iteratedDeriv_div_factorial_le_of_mapsTo_ball`, `ContinuousLinearMap.norm_iteratedDeriv_div_factorial_shiftedDisk_le`, `norm_iteratedDeriv_div_factorial_ball_le`, `norm_taylorCoeff_shiftedDisk_le`, `norm_taylorCoeff_shiftedDisk_le_of_scalar` |
| **Sections 3 & 5**: Extremal Möbius family $\chi_\gamma$, $a \to 1^-$ sharpness estimates, $R_{9/10} < 9/10$, and non-unitary Volterra counterexamples | `Papers.arxiv_2610_05194.ExtremalFunctions` | `extremalScalar`, `extremalOp`, `differentiableOn_extremalOp`, `norm_extremalOp_le_one`, `extremalScalar_eq_tsum`, `exists_extremalOp_betaCesaroMajorant_gt`, `exists_extremalOp_cesaroMajorant_gt`, `exists_extremalOp_volterraMajorant_gt`, `volterraRadius_nine_tenths_lt`, `counterexample_volterra_shift`, `counterexample_volterra_normal_proj` |
| **Sections 3 & 5**: Theorem 3.1, Application 1 ($\beta \to 1$ & classical Cesàro Bohr theorem), Corollary 3.1, Remark 3.1 | `Papers.arxiv_2610_05194.BetaCesaroBohr` | `betaCesaroBohr_le`, `betaCesaroBohr_le_of_nonneg`, `betaCesaroBohr_sharp`, `forall_radius_le_betaCesaroRadius`, `betaCesaroRadius_le_of_forall`, `theorem_betaCesaroBohr`, `tendsto_betaCesaroBound_nhdsWithin_one`, `tendsto_betaCesaroMajorant_nhdsWithin_one`, `cesaroEq_iff_paper_form`, `cesaroBohr_le`, `cesaroBohr_sharp`, `application_cesaroBohr`, `corollary_scalar_betaCesaroBohr`, `remark_unitDisc_betaCesaroEq`, `corollary_unitDisc_scalar_betaCesaroBohr`, `exists_nondegenerate_betaCesaroBohr_witness` |
| **Sections 3 & 5**: Repaired Theorem 3.2, Remark 3.2, Corollary 3.2, Remark 3.3, Counterexamples, non-degenerate witness | `Papers.arxiv_2610_05194.VolterraBohr` | `volterraBohr_le`, `volterraBohr_sharp`, `forall_radius_le_volterraRadius`, `theorem_volterraBohr`, `shiftedDisk_zero_eq_ball`, `existsUnique_volterraRadius_zero`, `corollary_scalar_volterraBohr_le`, `corollary_scalar_volterraBohr_sharp`, `corollary_scalar_volterraBohr`, `remark_volterraRadius_zero_enclosure`, `erratum_volterraBohr_fails_isometry`, `erratum_volterraBohr_fails_normal_contraction`, `erratum_volterra_sharpness_param_range`, `exists_nondegenerate_volterraBohr_witness` |
| **Umbrella Export** | `Papers.arxiv_2610_05194` | Publicly re-exports all four paper modules |

---

## Key Formalization Details

1. **Removable Singularity at $r = 0$ for $\beta$-Cesàro and Cesàro Majorants**:
   In Lean, division by $0$ returns $0$. For $0 < r \le R_\beta$ (resp. $0 < r \le R$), `betaCesaroBohr_le` and `cesaroBohr_le` state the exact formula $\frac{1 - (1 - r)^{1-\beta}}{r(1 - \beta)}$ (resp. $\frac{-\ln(1-r)}{r}$), while `betaCesaroBohr_le_of_nonneg` and `cesaroBohr_le_of_nonneg` extend the bound to $r = 0$ using the continuous limit value $1$ at $r = 0$.
2. **Unitarity Hypothesis and Counterexamples for the Volterra Bohr Inequality**:
   As detailed under `## Formalization Notes` below, Theorem 3.2 in `arXiv:2610.05194` requires $U$ in $A_0 = a_0 U$ to be unitary ($U^* U = U U^* = I$). Both non-normal isometries (such as the unilateral right shift on $\ell^2(\mathbb{N})$) and normal rank-one orthogonal projections (on $\mathbb{C}^2$) satisfy $\|U\| = 1$ yet violate $M_V^f(R_0) \le R_0$. Under `U ∈ unitary (H →L[ℂ] H)`, `theorem_volterraBohr` establishes both the upper bound on $[0, R_\gamma]$ and sharpness on $(R_\gamma, 1)$.
3. **Boundary Constant Maps in Scalar Specializations**:
   Corollaries 3.1 and 3.2 assume $|f(z)| \le 1$ on $\Omega_\gamma$ (resp. $\mathbb{D}$) without restricting $|f(0)| < 1$. Because the shifted-disk coefficient bound in `PaperLib.Analysis.Complex.OperatorSchwarzPick.AndersonRovnyak` holds up to $\|f(0)\| = 1$ via radial contraction $t \cdot B$ ($t \to 1^-$), `corollary_scalar_betaCesaroBohr` and `corollary_scalar_volterraBohr` hold for all holomorphic contractions $f : \Omega_\gamma \to \overline{\mathbb{D}}$ (including boundary constants $|f(0)| = 1$).

---

## Formalization Notes

### 1. Omitted Unitarity Hypothesis on $U$ in Theorem 3.2

- **Source location**: Section 3, Theorem 3.2, and Section 5, proof of Theorem 3.2, in `arXiv:2610.05194`.
- **Mathematical note**: Theorem 3.2 states that if $f \in H^\infty(\Omega_\gamma, \mathcal{B}(\mathcal{H}))$ satisfies $\|f\|_{H^\infty(\Omega_\gamma, \mathcal{B}(\mathcal{H}))} \le 1$ ($0 \le \gamma < 1$) and $A_0 = a_0 U$ where $a_0 \in \mathbb{C}$ and $|a_0| < 1$, then $M_V^f(r) \le r$ for all $r \le R_\gamma$, without placing a unitarity or normality hypothesis on $U \in \mathcal{B}(\mathcal{H})$. In the proof, applying Lemma 4.1 to conclude $\|A_n\| \le \frac{1 - |a_0|^2}{1 + \gamma}$ for all $n \ge 1$ and writing $\|A_0\| = |a_0|$ requires $U$ to be unitary ($U^* U = U U^* = I$):
  1. *Non-normal isometry*: On $\mathcal{H} = \ell^2(\mathbb{N})$ with $\gamma = 0$ ($\Omega_0 = \mathbb{D}$), $U = S$ the unilateral right shift ($S^* S = I$, $\|S\| = 1$, non-normal), $a_0 = \sqrt{1 - R_0^2/4} \in (0, 1)$, and $f(z) = a_0 S + \frac{R_0}{2} z (e_0 \otimes e_0^*)$, orthogonality gives $\|f(z)\| \le 1$ on $\mathbb{D}$, whereas $M_V^f(R_0) = \sqrt{1 - R_0^2/4}\,R_0 + R_0^3/4 > R_0$.
  2. *Normal non-unitary contraction*: On $\mathcal{H} = \mathbb{C}^2$ with $\gamma = 0$, $U = e_0 \otimes e_0^*$ (self-adjoint, $\|U\| = 1$), $a_0 = 99/100$, and $f(z) = \frac{99}{100}(e_0 \otimes e_0^*) + z(e_1 \otimes e_1^*)$, $\|f(z)\| \le 1$ on $\mathbb{D}$, whereas $M_V^f(R_0) = \frac{99}{100} R_0 + \frac{1}{2} R_0^2 > R_0$ since $R_0 > 0.5828$.
- **Lean counterexamples & repair**:
  - Counterexamples on genuine Hilbert spaces: `Papers.arxiv_2610_05194.ExtremalFunctions.counterexample_volterra_shift`, `Papers.arxiv_2610_05194.ExtremalFunctions.counterexample_volterra_normal_proj`, `Papers.arxiv_2610_05194.VolterraBohr.erratum_volterraBohr_fails_isometry`, and `Papers.arxiv_2610_05194.VolterraBohr.erratum_volterraBohr_fails_normal_contraction`.
  - Repaired statements adding `U ∈ unitary (H →L[ℂ] H)`: `Papers.arxiv_2610_05194.VolterraBohr.volterraBohr_le`, `Papers.arxiv_2610_05194.VolterraBohr.volterraBohr_sharp`, `Papers.arxiv_2610_05194.VolterraBohr.forall_radius_le_volterraRadius`, and `Papers.arxiv_2610_05194.VolterraBohr.theorem_volterraBohr`.

### 2. Parameter Range $a \in (0, R_\gamma)$ in the Sharpness Proof of Theorem 3.2

- **Source location**: Section 5, sharpness proof of Theorem 3.2, in `arXiv:2610.05194`.
- **Mathematical note**: The sharpness proof considers the extremal family $\chi_\gamma(z) = \frac{a - \gamma - (1 - \gamma)z}{1 - a\gamma - a(1 - \gamma)z} I$ with $a \in (0, R_\gamma)$ (and prints $\frac{r(a - r)}{1 - ar}$ for $\frac{r(a - \gamma)}{1 - a\gamma}$). When $\gamma \ge R_\gamma$ (for instance at $\gamma = 9/10$, where $R_{9/10} < 9/10$), the interval $(0, R_\gamma)$ does not approach $1$ and every $a \in (0, R_\gamma)$ yields a strictly negative scalar factor $\frac{a - \gamma}{1 - a\gamma} < 0$. Taking $a \in (\gamma, 1)$ with $a \to 1^-$ ensures $0 < \frac{a - \gamma}{1 - a\gamma} < 1$ and $M_V^{\chi_\gamma}(r) > r$ for every $r \in (R_\gamma, 1)$ and $0 \le \gamma < 1$.
- **Lean verification & repair**:
  - Obstruction and repair: `Papers.arxiv_2610_05194.ExtremalFunctions.volterraRadius_nine_tenths_lt`, `Papers.arxiv_2610_05194.VolterraBohr.erratum_volterra_sharpness_param_range`, `Papers.arxiv_2610_05194.ExtremalFunctions.exists_extremalOp_volterraMajorant_gt`, and `Papers.arxiv_2610_05194.VolterraBohr.volterraBohr_sharp`.

### 3. Radius Subscript Typography in Corollary 3.2

- **Source location**: Section 3, Corollary 3.2, in `arXiv:2610.05194`.
- **Mathematical note**: On $\mathbb{D} = \Omega_0$ ($\gamma = 0$), Corollary 3.2 writes "$M_V^f(r) \le r$ for $r \le R_\gamma$, where $R \in (0, 1)$ is the root of the equation $3x + 2\ln(1 - x) = 0$." The critical radius on $\Omega_0$ is $R_0 = R \in (0, 1)$, formalized as `volterraRadius 0` in `Papers.arxiv_2610_05194.VolterraBohr.corollary_scalar_volterraBohr`.
