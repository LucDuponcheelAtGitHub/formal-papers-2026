# A $q$-Microscope for Mock-Theta Denominator Patterns

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Mohamed El Bachraoui**, *"A $q$-microscope for mock-theta denominator patterns"* (`arXiv:2609.05961v1`).

## Source & Attribution

- **Title**: A $q$-microscope for mock-theta denominator patterns
- **Author(s)**: Mohamed El Bachraoui (Department of Mathematical Sciences, United Arab Emirates University, Al-Ain, UAE)
- **Copyright**: Copyright © 2026 Mohamed El Bachraoui, retained by the author under CC BY 4.0
- **Source**: <https://arxiv.org/abs/2609.05961> (`arXiv:2609.05961v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), <https://creativecommons.org/licenses/by/4.0/> (legalcode: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The original work is provided by the author without warranties of any kind (see Section 5 of CC BY 4.0 at <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2609_05961.lean`, `Papers/arxiv_2609_05961/*.lean`, and `README.md`) is an AI-generated adaptation translating the mathematical definitions, theorem statements, corollaries, remarks, and proofs of `arXiv:2609.05961v1` into Lean 4. No endorsement by or affiliation with the original author is implied.

## Scope

All proved theorems, corollaries, and remarks in Sections 1–7 of `arXiv:2609.05961v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), faithfully following the paper's WZ telescoping recurrences, terminating ${}_2\phi_1$ summation, creative microscoping modulo $(a - q^{2m+1})(1 - a q^{2m+1})$, cyclotomic specialization at $a = 1$ modulo $\Phi_{2m+1}(q)^2$, and $q \to 1$ prime specializations modulo $p^2$. Section 7 (`Conjecture 1`) is an open speculative research problem in the source paper without a closed-form statement; we formalize the truncated two-color series $\mathcal{C}_k$, $\mathcal{G}_k$, and $\mathcal{H}_k$ alongside the denominator-clearing identity for $\mathcal{C}_k$.

## Module & Declaration Map

| Source Reference (`arXiv:2609.05961v1`) | Lean Module | Key Declarations (`Papers.arxiv_2609_05961.*`) |
|:--- |:--- |:--- |
| Section 1 (`eq:Sa`) | `FiniteTheta` | `phiTruncatedSum`, `phiTruncatedLaurent`, `phiTruncatedIntLaurent`, `phiThetaPoly` |
| Theorem 1 & Section 3 (`thm:finite-theta`) | `FiniteTheta` | `phiTruncatedSum_q_pow_odd`, `phiTruncatedSum_q_inv_pow_odd` |
| Corollary 1 & Section 3 (`cor:microS`) | `FiniteTheta` | `microscopeModulus_dvd_phiTruncatedLaurent_sub`, `microscopeModulus_dvd_phiTruncatedLaurent_sub_iff`, `modEqInt_cyclotomic_sq_phiTruncatedSum_one` |
| Theorem 2 & Section 4 (`thm:nu-finite-theta`) | `FiniteTheta` | `nuTruncatedSum_q_pow_odd`, `nuTruncatedSum_q_inv_pow_odd` |
| Corollary 2 & Section 4 (`cor:nu-micro`) | `FiniteTheta` | `microscopeModulus_dvd_nuTruncatedLaurent_sub`, `microscopeModulus_dvd_nuTruncatedLaurent_sub_iff`, `modEqInt_cyclotomic_sq_nuTruncatedSum_one` |
| Remark 5 (`rem:harmless-limits`) | `FiniteTheta` | `phiThetaPoly_one`, `nuThetaPoly_one`, `phiTruncatedSum_one`, `nuTruncatedSum_one` |
| Section 1 (`eq:Tmb`) & Section 5 | `DenominatorFamily` | `terminating_twoPhiOne_sum`, `denomFamilyTerm`, `denomFamilyTruncated`, `denomFamilyTruncatedLaurent` |
| Theorem 3 & Section 5 (`thm:free-b`) | `DenominatorFamily` | `denomFamilyTruncated_q_pow_odd`, `denomFamilyTruncated_q_inv_pow_odd`, `denomFamilyTruncated_generic_q_pow_odd`, `denomFamilyTruncated_generic_q_inv_pow_odd` |
| Corollary 3 & Section 5 (`cor:Tmb-micro`) | `DenominatorFamily` | `microscopeModulus_dvd_denomFamilyTruncatedLaurent_sub`, `microscopeModulus_dvd_denomFamilyTruncatedLaurent_generic_sub` |
| Remark 1 (Cauchy convolution square) | `DenominatorFamily` | `denomFamilyTerm_q_pow_odd_eq_zero_of_gt`, `denomFamilyTerm_convolution_q_pow_odd`, `denomFamilyTerm_convolution_q_inv_pow_odd`, `denomFamilyConvolutionLaurent`, `microscopeModulus_dvd_denomFamilyTerm_convolution_sub` |
| Corollary 4 & Section 6 (`cor:mock-specializations`) | `DenominatorFamily` | `microscopeModulus_dvd_denomFamilyTruncatedLaurent_zero`, `modEqInt_cyclotomic_sq_denomFamily_zero`, `omegaShifted_q_pow_odd_exact`, `microscopeModulus_dvd_omegaShiftedLaurent`, `modEqInt_cyclotomic_sq_omegaShifted`, `microscopeModulus_dvd_denomFamilyTruncatedLaurent_neg_sq`, `modEqInt_cyclotomic_sq_denomFamily_neg_sq` |
| Corollary 5 & Section 6 (`cor:aux-specializations`) | `DenominatorFamily` | `microscopeModulus_dvd_denomFamilyTruncatedLaurent_q`, `modEqInt_cyclotomic_sq_denomFamily_q`, `microscopeModulus_dvd_denomFamilyTruncatedLaurent_neg_q`, `modEqInt_cyclotomic_sq_denomFamily_neg_q` |
| Section 2 (shared helpers) | `TwoColorHelpers` | `qIntPoly`, `modEqInt_cyclotomic_sq_of_microscopeRat`, `cyclotomic_eq_reverse` |
| Corollary 6 (`cor:Fk`) | `TwoColorSubfamily` | `twoColorSubfamilyTruncated`, `twoColorSubfamilyTruncatedLaurent`, `twoColorSubfamilyOne`, `microscopeModulus_dvd_twoColorSubfamilyTruncatedLaurent_sub`, `modEqInt_cyclotomic_sq_twoColorSubfamily_of_isRelPrime`, `modEqInt_cyclotomic_sq_twoColorSubfamily` |
| Remark 4 (`rem:zero-family`) | `TwoColorSubfamily` | `modEqInt_cyclotomic_sq_twoColorSubfamily_zero`, `twoColorSubfamily_k_limit_denom_compare` |
| Remark 3 (`rem:k1-gz`) | `TwoColorSubfamily` | `qPochhammer_inv_odd_base`, `qPochhammer_inv_even_base`, `twoColorSubfamily_k1_term_inv`, `modEqInt_cyclotomic_sq_twoColorSubfamily_k1_inverted` |
| Corollary 7 (`cor:padic-k`) | `PadicDescents` | `padic_twoColorSubfamily_k_one`, `padic_twoColorSubfamily_zero`, `padic_twoColorSubfamily` |
| Corollary 8 (`cor:padic-q`) | `PadicDescents` | `padic_denomFamily_q` |
| Remark 2 (`rem:nu-renormalized`) | `PadicDescents` | `nuTerm_renormalize_twoColor_one`, `nuTerm_renormalize_denomFamily_q` |
| Corollary 9 (`cor:padic-q3`) | `PadicDescents` | `padic_omegaShifted` |
| Section 7 (`sec:outlook`) | `BroaderTwoColor` | `twoColorFamilyCTruncated`, `twoColorFamilyCAExtension`, `twoColorFamilyGTruncated`, `twoColorFamilyHTruncated`, `twoColorFamilyCAExtension_one`, `twoColorFamilyC_term_mul_qPochhammer` |
