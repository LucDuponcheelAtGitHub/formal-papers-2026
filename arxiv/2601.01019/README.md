# The Transcendence of $\mathrm{e}$ via Formal Power Series

> This formalization is of v8 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Martin Klazar's paper *"The transcendence of $\mathrm{e}$ via formal power series"* (`SFtwoP.tex`, `arXiv:2601.01019v8`).

## Formalization Notes

### 1. Missing Alternating Sign in Partial Fraction Binomial Series (`SFtwoP.tex`, Section 2, line 252, `arXiv:2601.01019v8`)

In `SFtwoP.tex` (Section 2, lines 249–254), the paper states:

> The partial fractions are the formal power series
>
> $$\frac{\beta_{j,i}}{(1-\alpha_j x)^i} = \sum_{n\ge 0} \binom{-i}{n} \beta_{j,i} (\alpha_j)^n \cdot x^n\,.$$

- **Mathematical note**: Substituting $y = -\alpha_j x$ into the generalized binomial expansion $(1 + y)^{-i} = \sum_{n\ge 0} \binom{-i}{n} y^n$ gives $(-\alpha_j x)^n = (-1)^n \alpha_j^n x^n$, so the displayed right-hand side omits $(-1)^n$. Later in the same section (line 366), the paper uses the signed identity $\binom{n}{r} = (-1)^{n-r}\binom{-r-1}{n-r}$, and the remainder of Section 2 does not depend on the unsigned display.
- **Counterexample** ($t = 1$, $\alpha_1 = 1 \ne 0$, $m_1 = 1$, $\beta_{1,1} = 1 \ne 0$, realized by `geomPartialFractionRep`, where at degree $n = 1$ the left-hand side $(1 - x)^{-1}$ has coefficient $1$ whereas $\binom{-1}{1} \cdot 1 \cdot 1^1 = -1$): `Papers.arxiv_2601_01019.partialFraction_binomial_sign_counterexample` and `Papers.arxiv_2601_01019.not_forall_invOneSubPowSeries_eq_mk_ring_choose` (`Papers/arxiv_2601_01019/BeukersBezivinRobba.lean`).
- **Formalized statement**: `Papers.arxiv_2601_01019.coeff_invOneSubPowSeries` (`Papers/arxiv_2601_01019/Defs.lean`) and `Papers.arxiv_2601_01019.invOneSubPowSeries_eq_mk_neg_one_pow_ring_choose` (`Papers/arxiv_2601_01019/BeukersBezivinRobba.lean`), establishing $\beta (1 - \alpha x)^{-i} = \sum_{n \ge 0} (-1)^n \binom{-i}{n} \beta \alpha^n x^n$ for all $\alpha, \beta \in \mathbb{C}$ and $i \in \mathbb{N}$.

## Source & Attribution

- **Title**: *The transcendence of $\mathrm{e}$ via formal power series*
- **Author(s)**: Martin Klazar
- **Copyright**: Copyright © 2026 Martin Klazar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.01019 (`arXiv:2601.01019v8`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All sections, definitions, propositions, and theorems of `SFtwoP.tex` (`arXiv:2601.01019v8`, Sections 1–3) are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms:

1. **Section 1 (`\ref{sec_intro}`)**: Hilbert's classical analytic proof of the transcendence of $\mathrm{e}$ via improper Lebesgue integrals $\int_0^{+\infty} p_r(x) \mathrm{e}^{-x} \,\mathrm{d}x$, Euler's identity and its polynomial generalization (`integral_Ioi_pow_mul_exp_neg`, `integral_Ioi_poly_mul_exp_neg`), and factorial divisibility of $B_r$.
2. **Section 2 (`\ref{sec_beukers}`)**: Specialization of the algebraic formal-power-series proof of Beukers, Bézivin, and Robba using canonical partial fraction decompositions (`PartialFractionRep`) in $\mathbb{C}\llbracket x \rrbracket$, pole-order amplification under $p(x)A(x) + c x^m A'(x)$ (Proposition `\ref{prop_oPolech}`), and the rationality criterion for $V(x) = \sum_{n \ge 0} v_n x^n$ where $v_n = n! \sum_{r=0}^n u_r / r! = O(A^n)$ (Theorem `\ref{thm_rational}`). The alternating-sign omission in the displayed partial fraction binomial expansion (`SFtwoP.tex`, Section 2, line 252) is documented with compiling counterexamples and the repaired identity in `## Formalization Notes` above.
3. **Section 3 (`\ref{sec_klazar}`)**: Klazar's semiformal integration proof translating Hilbert's argument into convergent formal power series $\mathbb{R}\{x\}$ (`PowerSeries.IsEntire`), formal derivatives and `TauCeti`'s `MvPowerSeries.primitive ()`, the formal exponential $\mathrm{Exp}(x)$ (`formalExp`), Taylor shifts $f(x + b)$, Newton integrals $\int_u^v f$, improper Newton integrals $\int_u^{+\infty} f$, and the semiformal Euler identity $\int_0^{+\infty} x^k \mathrm{Exp}(-x) = \int_0^{+\infty} \sum_{n \ge k} \frac{(-1)^{n-k}}{(n-k)!} x^n = k!$.

## Module Architecture

- [`Papers/arxiv_2601_01019.lean`](Papers/arxiv_2601_01019/): Root umbrella module exporting all eight submodules.
- [`Papers/arxiv_2601_01019/Defs.lean`](Papers/arxiv_2601_01019/Defs.lean): Partial fraction atoms `invOneSubPowSeries`, their coefficient/derivative/rationality API (`coeff_invOneSubPowSeries`, `derivative_invOneSubPowSeries`, `isRational_invOneSubPowSeries`), and canonical partial fraction representation `PartialFractionRep` with evaluation `PartialFractionRep.toPowerSeries`.
- [`Papers/arxiv_2601_01019/HilbertAux.lean`](Papers/arxiv_2601_01019/HilbertAux.lean): Hilbert's auxiliary polynomial $p_r(x)$, Taylor expansions, degree and coefficient bounds, factorial-divisible integer sums $B_r$, transcendence bridges over $\mathbb{Z}$ and $\mathbb{Q}$ in $\mathbb{R}$ and $\mathbb{C}$, Euler's integral and its polynomial generalization (`integral_Ioi_poly_mul_exp_neg`), and Section 1's classical analytic proof.
- [`Papers/arxiv_2601_01019/PartialFractions.lean`](Papers/arxiv_2601_01019/PartialFractions.lean): Normalized and coprime rationality (`isRational_iff_exists_eval_zero_eq_one`, `isRational_iff_exists_isCoprime_eval_zero_eq_one`), closure under formal differentiation, denominator factorization (`exists_prod_one_sub_C_mul_X_of_eval_zero_eq_one`), existence and uniqueness of `PartialFractionRep` decompositions over $\mathbb{C}$, and order-one pole obstruction.
- [`Papers/arxiv_2601_01019/PoleAmplification.lean`](Papers/arxiv_2601_01019/PoleAmplification.lean): Pole-order amplification theorem `poly_mul_add_pow_mul_derivative_poles` (Proposition `\ref{prop_oPolech}`) and concrete non-degenerate partial fraction witness instantiations (`geomPartialFractionRep`, `twoPolePartialFractionRep`, `twoPolePropWitnessRep`).
- [`Papers/arxiv_2601_01019/BeukersRationality.lean`](Papers/arxiv_2601_01019/BeukersRationality.lean): Exponential sum sequences `beukersU`, `beukersV`, denominator polynomial `beukersQ`, falling-factorial expansions, rationality criterion (`isRational_sum_factorial_mul_partial_sum`, `isRational_sum_factorial_mul_partial_sum_of_isBigO`), and benchmark evaluations.
- [`Papers/arxiv_2601_01019/BeukersBezivinRobba.lean`](Papers/arxiv_2601_01019/BeukersBezivinRobba.lean): Nonvanishing of integer exponential combinations $\sum_{j=1}^t b_j \mathrm{e}^{\alpha_j}$, Beukers–Bézivin–Robba transcendence of $\mathrm{e}$ (`beukers_transcendental_exp_one`), and the line-252 sign counterexamples and repair (`partialFraction_binomial_sign_counterexample`, `not_forall_invOneSubPowSeries_eq_mk_ring_choose`, `invOneSubPowSeries_eq_mk_neg_one_pow_ring_choose`).
- [`Papers/arxiv_2601_01019/SemiformalCalculus.lean`](Papers/arxiv_2601_01019/SemiformalCalculus.lean): Convergent formal power series $K\{x\}$, rescaling $f(ax)$ (`isEntire_rescale`), formal differentiation (`isEntire_derivative_real`) and formal integration via `TauCeti`'s `MvPowerSeries.primitive ()` (`primitive_*`), $\mathrm{Exp}(x)$, shifts $f(x + b)$ (`shift_polynomial_eq_comp`), proper Newton integrals $\int_u^v f$, and improper Newton integrals $\int_u^{+\infty} f$.
- [`Papers/arxiv_2601_01019/SemiformalTranscendence.lean`](Papers/arxiv_2601_01019/SemiformalTranscendence.lean): Exponential Newton-integral bound, semiformal Euler identity (`X_pow_mul_rescale_neg_one_formalExp_eq_mk`, `improperNewtonInt_mk_alternating_factorial`), Klazar's semiformal proof of the transcendence of $\mathrm{e}$, and concrete benchmark instantiations.

## Section-to-Declaration Mapping

All declarations live in `namespace Papers.arxiv_2601_01019`.

| Source Item (`SFtwoP.tex`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section 1 (`\ref{sec_intro}`): Euler integrals & Hilbert proof | `HilbertAux.lean` | `integral_Ioi_pow_mul_exp_neg`, `integral_Ioi_poly_mul_exp_neg`, `hilbert_exp_relation_ne_zero`, `hilbert_transcendental_exp_one` |
| Auxiliary polynomial $p_r(x)$, bounds, and $B_r$ | `HilbertAux.lean` | `hilbertPoly`, `X_pow_succ_dvd_taylor_hilbertPoly`, `coeff_taylor_hilbertPoly_lt`, `natDegree_hilbertPoly_le`, `exists_coeff_bound_hilbertPoly`, `hilbertB`, `factorial_dvd_hilbertB`, `exists_hilbertB_ne_zero` |
| Transcendence bridges ($\mathbb{Z}$, $\mathbb{Q}$ in $\mathbb{R}$, $\mathbb{C}$) | `HilbertAux.lean` | `exists_nonzero_const_exp_relation_of_not_transcendental`, `transcendental_exp_one_of_forall_relation_ne_zero` |
| Section 2: Partial fraction atoms & `PartialFractionRep` | `Defs.lean` | `invOneSubPowSeries`, `coeff_invOneSubPowSeries`, `derivative_invOneSubPowSeries`, `isRational_invOneSubPowSeries`, `PartialFractionRep`, `PartialFractionRep.toPowerSeries`, `PartialFractionRep.isRational_toPowerSeries` |
| Section 2: Rational series, factorization, existence & uniqueness | `PartialFractions.lean` | `isRational_iff_exists_eval_zero_eq_one`, `isRational_iff_exists_isCoprime_eval_zero_eq_one`, `isRational_derivative`, `exists_prod_one_sub_C_mul_X_of_eval_zero_eq_one`, `exists_partialFraction_of_isRational`, `partialFraction_unique`, `not_all_poles_ge_two_of_pole_order_one` |
| Section 2, line 252: Binomial partial fraction identity | `Defs.lean`, `BeukersBezivinRobba.lean` | `coeff_invOneSubPowSeries`, `invOneSubPowSeries_eq_mk_neg_one_pow_ring_choose`, `partialFraction_binomial_sign_counterexample`, `not_forall_invOneSubPowSeries_eq_mk_ring_choose` |
| Section 2, Proposition `\ref{prop_oPolech}` | `PoleAmplification.lean` | `poly_mul_add_pow_mul_derivative_poles`, `geomPartialFractionRep`, `twoPolePartialFractionRep`, `twoPolePropWitnessRep`, `twoPole_poly_mul_add_pow_mul_derivative_poles_unique` |
| Section 2, Theorem `\ref{thm_rational}` | `BeukersRationality.lean` | `beukersU`, `beukersV`, `beukersV_eq_sum_descFactorial`, `beukersQ`, `beukersQ_eq_one_sub`, `isRational_sum_factorial_mul_partial_sum`, `isRational_sum_factorial_mul_partial_sum_of_isBigO` |
| Section 2: Beukers–Bézivin–Robba transcendence of $\mathrm{e}$ | `BeukersBezivinRobba.lean` | `beukers_exp_linear_combination_ne_zero`, `beukers_complex_exp_linear_combination_ne_zero`, `beukers_exp_relation_ne_zero`, `beukers_transcendental_exp_one` |
| Section 3: Convergent series $K\{x\}$ & rescaling | `SemiformalCalculus.lean` | `isEntire_iff_tendsto_coeff_mul_pow`, `isEntire_iff_infinite_radius`, `rescale_linear_comb`, `isEntire_rescale` |
| Section 3, Proposition `\ref{prop_formDeri}` | `SemiformalCalculus.lean` | `derivative_linear_comb`, `derivative_mul_leibniz`, `derivative_rescale_smul`, `constantCoeff_primitive`, `coeff_primitive_succ`, `coeff_primitive_eq`, `primitive_linear_comb`, `primitive_rescale_inv`, `isEntire_derivative`, `isEntire_derivative_real`, `isEntire_primitive`, `isEntire_primitive_real`, `isEntire_primitive_complex`, `derivative_primitive_eq`, `primitive_derivative_eq` |
| Section 3, Definition `\ref{def_formExp}` | `SemiformalCalculus.lean` | `formalExp`, `isEntire_formalExp`, `derivative_formalExp`, `primitive_formalExp`, `evalAt_formalExp`, `evalAt_rescale_formalExp` |
| Section 3, Definition `\ref{def_formShif}` & Propositions `\ref{prop_repeAdd}`, `\ref{prop_AddaSoucin}`, `\ref{prop_expIdenForm}` | `SemiformalCalculus.lean` | `shift`, `coeff_shift_eq_tsum`, `isEntire_shift`, `shift_zero`, `evalAt_shift`, `derivative_shift`, `shift_polynomial`, `shift_polynomial_eq_comp`, `shift_linear_comb`, `shift_shift`, `shift_mul`, `shift_rescale_formalExp` |
| Section 3, Definition `\ref{def_NewtonInt}` & Propositions `\ref{prop_lineInte3}`, `\ref{prop_addiInte3}`, `\ref{prop_shifInte3}` | `SemiformalCalculus.lean` | `newtonInt`, `evalAt_primitive`, `newtonInt_eq_tsum_sub`, `newtonInt_self`, `newtonInt_derivative`, `newtonInt_linear_comb`, `newtonInt_add_adjacent`, `newtonInt_shift`, `newtonInt_formalExp`, `primitive_rescale_neg_one_formalExp` |
| Section 3, Definition `\ref{def_imprNewtonInt}` & Propositions `\ref{prop_linInt4}`, `\ref{prop_addiInte4}`, `\ref{prop_shift4}` | `SemiformalCalculus.lean` | `HasImproperNewtonInt`, `ImproperNewtonIntExists`, `improperNewtonInt`, `hasImproperNewtonInt_iff_forall_seq`, `improperNewtonIntExists_iff_forall_seq_converges`, `hasImproperNewtonInt_linear_comb`, `improperNewtonIntExists_linear_comb`, `improperNewtonInt_linear_comb`, `hasImproperNewtonInt_add_adjacent_iff`, `improperNewtonIntExists_add_adjacent_iff`, `improperNewtonInt_add_adjacent`, `hasImproperNewtonInt_shift_iff`, `improperNewtonIntExists_shift_iff`, `improperNewtonInt_shift` |
| Section 3, Proposition `\ref{prop_fakeLM}` | `SemiformalTranscendence.lean` | `isEntire_X_pow_mul_rescale_neg_one_formalExp`, `abs_newtonInt_X_pow_mul_exp_neg_le_of_nonneg`, `abs_newtonInt_X_pow_mul_exp_neg_le` |
| Section 3, Proposition `\ref{prop_formalEuId}` | `SemiformalTranscendence.lean` | `X_pow_mul_rescale_neg_one_formalExp_eq_mk`, `hasImproperNewtonInt_X_pow_mul_exp_neg`, `improperNewtonIntExists_X_pow_mul_exp_neg`, `improperNewtonInt_X_pow_mul_exp_neg`, `improperNewtonInt_mk_alternating_factorial` |
| Section 3: Semiformal transcendence of $\mathrm{e}$ | `SemiformalTranscendence.lean` | `klazar_exp_relation_ne_zero`, `klazar_transcendental_exp_one`, `benchmark_improperNewtonInt_sq_exp_neg`, `benchmark_exp_quadratic_relation_ne_zero` |
