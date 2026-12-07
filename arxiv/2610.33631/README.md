# On Lehmer's Problem (`arXiv:2610.33631v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On Lehmer's Problem* by Piyush Kumar Jha and R. Thangadurai (`arXiv:2610.33631`, `arXiv:2610.33631v1`).

## Source & Attribution

- **Title**: *On Lehmer's Problem*
- **Author(s)**: Piyush Kumar Jha, R. Thangadurai
- **Copyright**: Copyright © 2026 Piyush Kumar Jha, R. Thangadurai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.33631 (`arXiv:2610.33631`, version `arXiv:2610.33631v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers Sections 1 through 10 of `Piyush-Thanga-corrected.tex` (`arXiv:2610.33631v1`) inside `namespace Papers.arxiv_2610_33631`, including background congruence Mahler-measure bounds in `PaperLib.NumberTheory.Height.CongruenceMahler` (Borwein–Dobrowolski–Mossinghoff, *Ann. of Math.* **166** (2007), 347–366 for all $m \ge 2$, and Silverman, *J. Théor. Nombres Bordeaux* **24** (2012), 751–772).

## Formalization Notes

- In `Papers.arxiv_2610_33631.weighted_log_one_sub_pow_le` (Lemma 2.5, Silverman's Fejér-weighted trigonometric sum $\sum_{j=1}^J (1 - \frac{j}{J+1}) \log |1 - z^j|$), the hypothesis $\forall j \in \{1, \dots, J\},\, z^j \ne 1$ excludes $\log 0$ points (where Lean totalizes `Real.log 0 = 0` instead of $-\infty$); an unguarded multiplicative bound `weighted_prod_one_sub_pow_le` holds unconditionally for all $|z| \le 1$.

## Mathematical Overview

Lehmer's problem asks whether there exists an absolute constant $c > 1$ such that every non-cyclotomic polynomial $P \in \mathbb{Z}[X]$ with $P(0) \ne 0$ satisfies $M(P) \ge c$. By Smyth's theorem for non-reciprocal polynomials, the problem reduces to the class $\mathscr{P}$ of monic, irreducible, reciprocal integer polynomials having no cyclotomic factors (all of even degree $d \ge 2$, except $X$ which is excluded by reciprocity).

Jha and Thangadurai resolve Lehmer's problem within two natural modular congruence families of $\mathscr{P}$:

1. **Single-residue interior coefficients ($\mathscr{P}_{m,r}$, Theorem 1.1 & Corollary 1.1)**: For every $m \ge 2$ and $0 \le r < m$, there exists an explicit constant $c_{r,m} > 1$ (`singleResidueBound m r`) such that $M(P) \ge c_{r,m}$ for all $P \in \mathscr{P}$ whose interior coefficients $a_1, \dots, a_{d-1}$ satisfy $a_j \equiv r \pmod m$.
2. **Sharper resultant bounds for $r \in \{2, 3, m - 1\}$ (Theorem 1.2)**: Using auxiliary polynomial families of small unit-circle supremum norm and modular resultant divisibility, substantially stronger explicit lower bounds hold for $r = 2$, $r = 3$, and $r = m - 1$.
3. **Alternating two-residue interior coefficients ($\mathscr{P}_{m,a,b}$, Theorem 1.3)**: For every $m \ge 3$ and $a, b \in \mathbb{Z}$, $\inf_{P \in \mathscr{P}_{m,a,b}} M(P) > 1$, where interior coefficients alternate mod $m$ by parity ($a_{2j+1} \equiv a$, $a_{2j} \equiv b \pmod m$); for $(m, a, b) = (5, 4, 2)$, $M(P) \ge (976/975)^{1/3}$.
4. **Non-vacuity and infinitude of both congruence classes (Theorems 1.4 & 1.5)**: Explicit parametric families $P_{N,A}$ and $P_{N,A,E}$ of arbitrarily large degree are proved irreducible and free of cyclotomic factors via Blaschke angular-derivative root counting and prime-power modular reductions, showing that $\mathscr{P}_{m,r}$ and $\mathscr{P}_{m,a,b}$ are infinite.

## Section-to-Module Mapping

| Paper Section & Results | Lean Module | Key Declarations in `Papers.arxiv_2610_33631` |
|:--- |:--- |:--- |
| §1 Setup, classes $\mathscr{P}, \mathscr{P}_{m,r}, \mathscr{P}_{m,a,b}$, explicit constants $\eta(m,\delta)$, $c_{r,m}$, $\rho$ | `Papers/arxiv_2610_33631/Defs.lean` | `classP`, `singleResidueClass`, `twoResidueClass`, `minModRep`, `minModDist`, `eta`, `singleResidueBound`, `comparisonPoly`, `auxSparsePoly`, `quarticRho` |
| §2 Blaschke angular derivative, $P_{N,A}$ root distribution, prime-power roots of unity, smooth annular cutoff | `Papers/arxiv_2610_33631/BlaschkeCyclotomic.lean` | `blaschke_continuous_arg_deriv_and_winding`, `singleClassFamilyPoly_root_distribution`, `eq_one_of_rootOfUnity_sub_one_mem_ideal`, `proposition_annularCutoff` |
| §2 Resultant–Mahler inequalities, height/equidistribution pillars, Theorem 2.6 | `Papers/arxiv_2610_33631/SmallMahlerEquidistribution.lean` | `length_pow_rpow_tendsto_circleSupNorm`, `abs_resultant_le_circleSupNorm_pow_mul_mahlerMeasure_pow_int`, `weighted_log_one_sub_pow_le`, `borwein_congruence_bound`, `silverman_congruence_bound`, `small_mahler_equidistribution` |
| §3 Single-residue class bounds (`r = 0`, resultant pairing, qualitative & effective bounds), Theorem 1.1, Corollary 1.1 | `Papers/arxiv_2610_33631/SingleResidueClass.lean` | `mahlerMeasure_ge_of_mod_X_pow_add_one`, `resultant_comparisonPoly_and_auxSparsePoly_ge`, `mahlerMeasure_comparisonPoly_ge_three_div_two`, `log_resultant_auxSparsePoly_bounds`, `sInf_mahlerMeasure_singleResidueClass_gt_one`, `mahlerMeasure_ge_exp_eta`, `singleResidueBound_le_mahlerMeasure`, `single_residue_class_mahler_inf_ge` |
| §§4–5 Sharper resultant bounds for $r = 2$ and $r = 3$ | `Papers/arxiv_2610_33631/ResidueTwoAndThree.lean` | `resultant_X_pow_mul_sub_one_ge_of_mod_eq_two`, `log_mahlerMeasure_ge_of_mod_eq_two`, `mahlerMeasure_ge_exp_of_mod_eq_two`, `mahlerMeasure_ge_div_four_rpow_of_mod_eq_two`, `mahlerMeasure_ge_of_mod_five_eq_three`, `mahlerMeasure_ge_of_mod_ge_seven_eq_three` |
| §6 Sharper resultant bounds for $r = m - 1$, Theorem 1.2 | `Papers/arxiv_2610_33631/ResidueMinusOne.lean` | `circleSupNorm_auxPolyNegOne5C_mul_D_le`, `mahlerMeasure_ge_of_mod_five_neg_one`, `circleSupNorm_auxPolyNegOne3EFG_le`, `mahlerMeasure_ge_of_mod_three_neg_one`, `mahlerMeasure_ge_of_mod_ge_seven_neg_one`, `special_residues_mahler_bounds` |
| §§7–8 Explicit $(5,4,2)$ bound, bivariate Jensen slice, Theorem 1.3 | `Papers/arxiv_2610_33631/TwoResidueClasses.lean` | `circleSupNorm_auxAlt5A_mul_B_le`, `mahlerMeasure_ge_of_mod_five_alt`, `exists_quadratic_mahler_lt_and_nonzero_rem`, `logMahlerMeasure_twoVarAuxPoly`, `two_residue_classes_mahler_inf_gt_one` |
| §§9–10 Irreducibility and infinitude of $\mathscr{P}_{m,r}$ & $\mathscr{P}_{m,a,b}$, Theorems 1.4 & 1.5 | `Papers/arxiv_2610_33631/IrreducibleFamilies.lean` | `general_irreducibility`, `twoClassFamilyPoly_root_distribution`, `hasNoCyclotomicFactors_twoClassFamilyPoly`, `support_twoResidueClass_family`, `singleResidueClass_infinite`, `twoResidueClass_infinite` |
