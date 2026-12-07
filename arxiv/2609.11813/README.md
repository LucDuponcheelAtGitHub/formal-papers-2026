# Generalized Frobenius Partitions Modulo Powers of $2$ (`arXiv:2609.11813`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Manjil P. Saikia, *Generalized Frobenius Partitions Modulo Powers of $2$* (`arXiv:2609.11813`, `frobenius.tex`), formalized strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Generalized Frobenius Partitions Modulo Powers of $2$*
- **Author(s)**: Manjil P. Saikia
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2609.11813 (`arXiv:2609.11813v1`); arXiv math.NT (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled definition, lemma, theorem, corollary, conjecture resolution, remark, and exact sharpness computation in `frobenius.tex` (`arXiv:2609.11813`) is proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Canonical shared carriers and textbook identities are reused directly from `Mathlib` and `PaperLib` (`Combinatorics.cphi`, `PowerSeries.CPhi`, `PowerSeries.jSeries`, `PowerSeries.thetaZ`, `PowerSeries.ramanujanPhi`, `PowerSeries.ramanujanPsi`, `PowerSeries.etaFactor`, `PowerSeries.invEtaFactor`, `PowerSeries.borweinCubicA`, `Nat.Partition.restricted`, `Nat.Partition.restrictedCount`).
- Concluding Remark 1 leaves an explicit characterization of $\mathrm{C}\Phi_9(q) \pmod{16}$ unpursued in the source paper, and Concluding Remark 2 leaves the explicit evaluation of $\mathrm{C}\Phi_{13}(q) \pmod{2}$ and $\mathrm{C}\Phi_{17}(q) \pmod{4}$ to future work; the formalization establishes all stated modular reductions for both remarks.

## Module Map

- `Papers.arxiv_2609_11813` (`Papers/arxiv_2609_11813.lean`): umbrella module re-exporting all paper modules.
- `Papers.arxiv_2609_11813.Basic` (`Papers/arxiv_2609_11813/Basic.lean`): Atkin's $U_3$ operator (`u3Op`), $3$-dissection of $\psi(q)$, $f_1^3 \equiv \psi(q) \pmod{4}$, and `lem:binomial` (`eq:bin2m`, `eq:fr2m`, `eq:Eunit`).
- `Papers.arxiv_2609_11813.GeneralModPowTwo` (`Papers/arxiv_2609_11813/GeneralModPowTwo.lean`): `thm:general` (`eq:general`, `eq:prefactor`, `eq:general-parts`) and `rem:general` (i), (ii).
- `Papers.arxiv_2609_11813.EighteenColors` (`Papers/arxiv_2609_11813/EighteenColors.lean`): `eq:C9-exact`, `lem:C9mod4`, `rem:CGT`, `thm:odd18`, `thm:strong`, `cor:sharp` (`conj:DNS`), `cor:mod8`, and Concluding Remark 1 ($k = 18$).
- `Papers.arxiv_2609_11813.EighteenSharpness` (`Papers/arxiv_2609_11813/EighteenSharpness.lean`): exact computation $c\phi_{18}(19) = 1201156217053086096 \equiv 16 \pmod{32}$ and proof that `thm:strong` fails modulo $32$.
- `Papers.arxiv_2609_11813.TenColors` (`Papers/arxiv_2609_11813/TenColors.lean`): `lem:C5mod2`, `thm:ten`, and Concluding Remark 2 (restricted partitions with no part divisible by $8$, plus $k = 26 \pmod{8}$ and $k = 34 \pmod{16}$ reductions).

Supporting canonical carriers and identities live in `PaperLib`:
- `PaperLib.Combinatorics.Enumerative.FrobeniusPartition` ($k$-colored generalized Frobenius partitions, `cphi`, `CPhi`, `jSeries`, `rowGenFun`, Andrews' constant-term representation).
- `PaperLib.Combinatorics.Enumerative.FrobeniusNineColors` (Chan--Wang--Yang and Cui--Gu--Tang exact identities for $\mathrm{C}\Phi_9(q)$).
- `PaperLib.NumberTheory.QSeries.JacobiThetaZ` (bilateral Jacobi theta series $\Theta(z, q)$ and Jacobi triple product).
- `PaperLib.NumberTheory.QSeries.JacobiThetaSquare` ($2$-dissection of $\Theta(z, q)^2$).
- `PaperLib.NumberTheory.QSeries.BorweinCubicThetaExt` & `BorweinCubicIdentities` (Borwein cubic theta functions $a(q)$, $c_0(q)$ and $3$-dissections).

## Source Correspondence

| Source item (`frobenius.tex`) | Lean declaration(s) |
| :--- | :--- |
| `cphi_k(n)`, `CPhi_k(q)`, `eq:row-generating-function`, `eq:general-principle-specialized`, `eq:Andrews-CT`, `eq:J-theta` | `Combinatorics.cphi`, `PowerSeries.CPhi`, `PowerSeries.rowGenFun`, `PowerSeries.CPhi_eq_constantTermZ_rowGenFun`, `PowerSeries.CPhi_eq_constantTermZ_jSeries_pow`, `PowerSeries.pentagonalSeries_mul_jSeries_eq_thetaZ` |
| `eq:JTP-theta`, `eq:phi-product`, `eq:two-dissection`, `eq:cubic-dissection` | `PowerSeries.thetaZ_eq_tprod`, `PowerSeries.ramanujanPhi_eq_etaFactor_mul_invEtaFactor`, `PowerSeries.ramanujanPsi_eq_etaFactor_sq_mul_invEtaFactor`, `PowerSeries.invEtaFactor_pow_four_eq`, `PowerSeries.pentagonalSeries_cube_eq_borweinCubicA` |
| `lem:theta-square` (`eq:theta-square`) | `PowerSeries.thetaZ_sq`, `PowerSeries.constantTermZ_thetaZ_sq_mul_laurentMulPow_two` |
| `U_3 F(q)` (`294-297`) | `Papers.arxiv_2609_11813.u3Op`, `u3Op_mul_expand_three`, `u3Op_modEq` |
| `eq:psi-3dissection` (`326-327`) | `Papers.arxiv_2609_11813.ramanujanPsi_three_dissect_eta` |
| `eq:f13-psi` (`336-340`) | `Papers.arxiv_2609_11813.pentagonalSeries_cube_zmod_four`, `etaFactor_one_cube_zmod_four`, `coeff_pentagonalSeries_cube_modEq_ramanujanPsi` |
| `lem:binomial` (`eq:bin2m`, `eq:fr2m`, `eq:Eunit`) | `Papers.arxiv_2609_11813.add_pow_two_pow_sub_dvd`, `one_add_X_pow_two_pow_zmod`, `coeff_one_add_X_pow_two_pow_modEq`, `etaFactor_pow_two_pow_zmod`, `invEtaFactor_pow_two_pow_zmod`, `coeff_etaFactor_pow_two_pow_modEq`, `coeff_invEtaFactor_pow_two_pow_modEq`, `prefactor_zmod_four`, `coeff_prefactor_modEq_one` |
| `thm:general` (`eq:general`, `eq:prefactor`, `eq:general-parts`) | `Papers.arxiv_2609_11813.jSeries_pow_two_pow_zmod`, `cphi_generating_mod_two_pow_zmod`, `coeff_cphi_generating_mod_two_pow`, `prefactor_two_dissect`, `odd_part_cphi_mod_two_pow_zmod`, `even_part_cphi_mod_two_pow_zmod`, `coeff_cphi_two_mul_add_one_modEq`, `coeff_cphi_two_mul_modEq` |
| `rem:general` (i) and (ii) (`501-513`) | `Papers.arxiv_2609_11813.cphi_generating_mod_four_of_mod_four`, `cphi_two_mul_add_one_mod_four`, `cphi_two_mul_mod_four`, `even_z_thetaZ_not_scalar_mul_thetaZ_two`, `coeff_one_constantTermZ_thetaZ_cube`, `coeff_one_constantTermZ_thetaZ_sq_even_mul`, `coeff_one_constantTermZ_thetaZ_sq_odd_mul_ne_zero`, `cphi_pow_two_mod_two_pow_zmod`, `two_pow_lt_two_pow_two_mul` |
| `eq:C9-exact` (`523-532`) | `PowerSeries.CPhi_nine_eq_CWY`, `Papers.arxiv_2609_11813.cphi_nine_exact` |
| `lem:C9mod4` (`eq:C9-intermediate`, `eq:C9mod4`) | `Papers.arxiv_2609_11813.etaFactor_one_pow_nine_mul_CPhi_nine_intermediate_zmod_four`, `etaFactor_one_pow_nine_mul_CPhi_nine_zmod_four`, `coeff_etaFactor_one_pow_nine_mul_CPhi_nine_mod_four` |
| `rem:CGT` (`563-571`) | `PowerSeries.CPhi_nine_eq_CGT`, `Papers.arxiv_2609_11813.borweinCubicA_eq_expand_three_add`, `invEtaFactor_cube_eq`, `etaFactor_one_pow_nine_mul_CPhi_nine_zmod_four_of_CGT` |
| `thm:odd18` (`eq:odd18`, `eq:H`, `eq:oddpart`, `eq:H-via-psi`, `eq:H-final`) | `Papers.arxiv_2609_11813.hSeries`, `odd_part_cphi_18_eq_four_mul_hSeries`, `borweinCubicA_sq_zmod_four`, `borweinCubicA_pow_four_zmod_eight`, `hSeries_zmod_four_via_psi`, `hSeries_zmod_four`, `odd_part_cphi_18_zmod_16`, `coeff_cphi_18_two_mul_add_one_mod_16` |
| `thm:strong` (`eq:strong`, `eq:psi-RS`, `eq:C18-6n1-product`, `eq:pentagonal-theta`) | `Papers.arxiv_2609_11813.rSeries`, `ramanujanPsi_eq_rSeries_expand_three`, `u3Op_ramanujanPsi_eq_rSeries`, `u3Op_odd_part_cphi_18_zmod_16`, `unsignedPentagonalSeries`, `rSeries_eq_unsignedPentagonalSeries`, `dissect_six_one_cphi_18_zmod_16`, `cphi_18_6n_add_1_zmod_16`, `coeff_cphi_18_six_mul_add_one_mod_16` |
| `cor:sharp` & `conj:DNS` (`eq:conjecture`, `eq:cor-p5`, `eq:cor-p7`) | `Papers.arxiv_2609_11813.cphi_18_6n_add_1_mod_16`, `cphi_18_6n_add_1_mod_16_of_legendreSym_eq_neg_one`, `conj_DNS`, `cphi_18_30n_add_19_mod_16`, `cphi_18_30n_add_25_mod_16`, `cphi_18_42n_add_19_mod_16`, `cphi_18_42n_add_25_mod_16`, `cphi_18_42n_add_37_mod_16` |
| Sharpness witness (`229-235`) | `Papers.arxiv_2609_11813.cphi_18_19_eq`, `cphi_18_19_mod_32`, `coeff_three_four_unsignedPentagonalSeries`, `dissect_six_one_cphi_18_ne_zmod_32` |
| `cor:mod8` (`eq:cor-mod8`) | `Papers.arxiv_2609_11813.cphi_18_2n_add_1_mod_8`, `cphi_18_2n_add_1_mod_8_of_legendreSym_eq_neg_one`, `cphi_18_6n_add_5_mod_8`, `cphi_18_10n_add_5_mod_8`, `cphi_18_10n_add_9_mod_8` |
| `eq:ten-odd` & `lem:C5mod2` (`eq:C5mod2`) | `Papers.arxiv_2609_11813.odd_part_cphi_10_zmod_8`, `coeff_cphi_10_two_mul_add_one_mod_8_of_cphi_5`, `constantTermZ_thetaZ_mul_laurentMulPow_four_thetaZ`, `cphi_5_zmod_two`, `coeff_cphi_5_mod_two` |
| `thm:ten` (`eq:ten`) | `Papers.arxiv_2609_11813.odd_part_cphi_10_zmod_8_eq`, `coeff_cphi_10_two_mul_add_one_mod_8` |
| Concluding Remark 1 (`783-790`) | `Papers.arxiv_2609_11813.odd_part_cphi_18_zmod_16_simplified`, `coeff_cphi_18_two_mul_add_one_simplified_mod_16`, `even_part_cphi_18_zmod_16`, `coeff_cphi_18_two_mul_mod_16` |
| Concluding Remark 2 (`791-797`) | `Papers.arxiv_2609_11813.powerSeriesMk_card_restricted_not_dvd_eq`, `powerSeriesMk_restrictedCount_not_dvd_eq`, `cphi_10_two_mul_add_one_mod_eight_eq_four_iff`, `cphi_10_two_mul_add_one_mod_eight_eq_zero_iff`, `cphi_10_two_mul_add_one_mod_eight_eq_four_iff_restrictedCount`, `cphi_10_two_mul_add_one_mod_eight_eq_zero_iff_restrictedCount`, `odd_part_cphi_26_zmod_8_of_mod_two`, `coeff_cphi_26_two_mul_add_one_mod_8_of_mod_two`, `odd_part_cphi_34_zmod_16_of_mod_four`, `coeff_cphi_34_two_mul_add_one_mod_16_of_mod_four` |

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2609_11813'
```

## Formalization Notes

Source: Manjil P. Saikia, *Generalized Frobenius Partitions Modulo Powers of $2$* (`arXiv:2609.11813`, `frobenius.tex`).
