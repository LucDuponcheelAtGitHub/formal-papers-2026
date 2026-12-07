# Extensions of Several Famous Combinatorial Identities via Hypergeometric Functions

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Arjun Kumar Rathie, Feng Qi, Dongkyu Lim
- **Source**: `arXiv:2608.05192v2` (`Lim-Rathie-Gauss.tex`, submitted 2026-08-31)
- **Root Module**: `Papers.arxiv_2608_05192` (`Papers/arxiv_2608_05192.lean`)
- **Namespace**: `Papers.arxiv_2608_05192`
- **Axioms**: Proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.

## Mathematical Scope

This formalization covers the entire compiled mathematical content of `arXiv:2608.05192v2` (all 10 theorems and all 13 remarks across Sections 1–5):

1. **Section 1 Preliminaries & Classical Identities**:
   - Pochhammer duplication, factorial identities, and binomial/Catalan conversions `(1.22)`–`(1.26)`.
   - Gauss's first summation theorem `(1.1)`, Gauss's second summation theorem `(1.2)` (via the quadratic transformation and radial boundary limit `x → 1⁻`), and the extended Gauss summation theorem `(1.3)` together with its `d = c` reduction.
   - Cauchy-product power-series extraction for `exp (-x / 2) * ₚF_q(a; b; x)` and contiguous `₂F₂` / `₁F₂` decompositions.
   - Kummer's second theorem `(1.4)` and terminating `₂F₁(2)` formulas `(1.5)`–`(1.6)`; contiguous Kummer identities of Rathie–Nagar `(1.7)`–`(1.10)` and Kim–Rakha–Rathie `(1.12)`; `₂F₂` extensions of Rathie–Pogány `(1.11)` and Awad et al. `(1.15)`; terminating `₃F₂(2)` formulas `(1.13)`–`(1.14)` and `(1.16)`–`(1.17)`.
   - Four classical combinatorial identities: Knuth's old sum / Reed–Dawson identity `(1.18)`, Riordan's combinatorial identity `(1.19)`, Gould's combinatorial identity `(1.20)`, and Touchard's combinatorial identity `(1.21)`.
2. **Section 2 — Extension of Kummer's Second Theorem**:
   - **Theorem 2.1** (`kummer_second_extension`, Eq. `(2.1)`), proved via the contiguous decomposition `(2.2)` (`twoF2_contiguous_decomp`), intermediate expansion `(2.3)` (`exp_neg_half_mul_twoF2_expand`), and `₁F₂` combination (`zeroF1_comb_eq_oneF2`).
   - **Remark 2.1** (`tendsto_kummer_second_extension_atTop`): limit `d → ∞` recovering Kummer's second theorem `(1.4)`.
   - **Remark 2.2** (`kummer_second_extension_two_mul_sub_one`): specialization `d = 2a - 1` recovering Rathie–Nagar's identity `(1.8)`.
3. **Section 3 — Terminating `₃F₂(2)` Formulas**:
   - **Theorem 3.1** (`terminating_3F2_two_even`, `terminating_3F2_two_odd`, Eqs. `(3.1)`–`(3.2)`).
   - **Remark 3.1** (`tendsto_terminating_3F2_two_even_atTop`, `tendsto_terminating_3F2_two_odd_atTop`): limit `d → ∞` recovering `(1.5)`–`(1.6)`.
   - **Remark 3.2** (`terminating_2F1_two_sub_two_even`, `terminating_2F1_two_sub_two_odd`): specialization `d = a` with `a ↦ a - 1`.
4. **Section 4 — Extensions of Four Famous Combinatorial Identities**:
   - **Theorem 4.1** (`extended_knuth_sum`, Eq. `(4.1)`) and **Remark 4.1** (`d → ∞` and `d = 1`).
   - **Theorem 4.2** (`extended_riordan_identity`, Eq. `(4.2)`) and **Remarks 4.2–4.3** (`d = 1` and `d = 2`).
   - **Theorem 4.3** (`extended_gould_identity`, Eq. `(4.3)`) and **Remark 4.4** (`d → ∞` and `d = 1`).
   - **Theorem 4.4** (`extended_touchard_identity`, Eq. `(4.4)`) and **Remark 4.5** (`d = 1`).
5. **Section 5 — Unified Extensions**:
   - **Theorem 5.1** (`unified_knuth_riordan`, Eq. `(5.1)`) and **Remarks 5.1–5.3** (`d`-independence at `n = 2ν`, `d = 1` recovering Knuth's old sum, `d → ∞` scaled by `n + 1` recovering Riordan's identity, and `d = 1/2`).
   - **Theorem 5.2** (`unified_gould_touchard`, Eq. `(5.2)`) and **Remark 5.4** (`d = 1` recovering Gould's identity and `d → ∞` recovering Touchard's identity).

## Section-to-Module Map

| Paper Section | Lean Module | Key Declarations |
|---|---|---|
| Sec. 1.1–1.2, 1.4 (`(1.1)`–`(1.3)`, `(1.22)`–`(1.26)`) | `Papers/arxiv_2608_05192/Background.lean` | `gauss_first_summation`, `gauss_second_summation`, `extended_gauss_summation`, `ascPochhammer_duplication`, `centralBinom_eq_ascPochhammer`, `catalan_eq_ascPochhammer` |
| Cauchy-product & `₂F₂`/`₁F₂` tools | `Papers/arxiv_2608_05192/SeriesExtraction.lean` | `exp_neg_half_mul_generalized_even_coeff`, `exp_neg_half_mul_generalized_odd_coeff`, `generalized_two_two_succ_div_eq`, `generalized_one_two_succ_div_eq` |
| Sec. 1.3 (`(1.4)`–`(1.17)`) | `Papers/arxiv_2608_05192/KummerRelatives.lean` | `kummer_second_theorem`, `rathie_nagar_kummer_plus_one`, `rathie_nagar_kummer_minus_one`, `rathie_pogany_2F2`, `kim_choi_rathie_3F2_even`, `kim_choi_rathie_3F2_odd`, `kim_rakha_rathie_kummer_plus_two`, `awad_2F2`, `awad_3F2_even`, `awad_3F2_odd` |
| Sec. 1.4 (`(1.18)`–`(1.21)`) | `Papers/arxiv_2608_05192/ClassicalIdentities.lean` | `knuth_old_sum`, `riordan_identity`, `gould_identity`, `touchard_identity` |
| Sec. 2–3 (Thm 2.1, Thm 3.1, Rems 2.1–3.2) | `Papers/arxiv_2608_05192/KummerExtension.lean` | `twoF2_contiguous_decomp`, `exp_neg_half_mul_twoF2_expand`, `kummer_second_extension`, `tendsto_kummer_second_extension_atTop`, `kummer_second_extension_two_mul_sub_one`, `terminating_3F2_two_even`, `terminating_3F2_two_odd` |
| Sec. 4 (Thms 4.1–4.4, Rems 4.1–4.5) | `Papers/arxiv_2608_05192/CombinatorialExtensions.lean` | `extended_knuth_sum`, `extended_riordan_identity`, `extended_gould_identity`, `extended_touchard_identity` |
| Sec. 5 (Thms 5.1–5.2, Rems 5.1–5.4) | `Papers/arxiv_2608_05192/UnifiedExtensions.lean` | `unified_knuth_riordan`, `unified_knuth_riordan_even_indep_d`, `unified_gould_touchard`, `unified_knuth_riordan_witness_even`, `unified_gould_touchard_witness` |

## Source & Attribution

- **Title**: *Extensions of several famous combinatorial identities via hypergeometric functions*
- **Author(s)**: Arjun Kumar Rathie, Feng Qi, Dongkyu Lim
- **Copyright**: Copyright © 2026 Arjun Kumar Rathie, Feng Qi, Dongkyu Lim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.05192 (`arXiv:2608.05192v2`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
