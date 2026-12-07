# Coincidence of Invariant Measure for the Alternate Base Transformations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Karma Dajani and Niels Langeveld, *"Coincidence of invariant measure for the alternate base transformations"* (`arXiv:2603.12877v1`, March 2026).

## Source & Attribution

- **Title**: *Coincidence of invariant measure for the alternate base transformations*
- **Author(s)**: Karma Dajani, Niels Langeveld
- **Copyright**: Copyright © 2026 Karma Dajani, Niels Langeveld (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.12877 (`arXiv:2603.12877v1`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

For a real base $\beta > 1$ and an integer $n \ge 2$, the alternate $(\beta, n)$-transformation
$$K_{(\beta, n)} : \{0, 1\} \times [0, 1) \to \{0, 1\} \times [0, 1), \qquad K_{(\beta, n)}(i, x) = (i + 1 \bmod 2,\, T_i(x))$$
with $T_0 = T_\beta$ and $T_1 = T_n$ admits a unique absolutely continuous invariant probability measure
$$\mu_{(\beta, n)}(\{0\} \times A_0 \cup \{1\} \times A_1) = \tfrac{1}{2}\mu_{n \circ \beta}(A_0) + \tfrac{1}{2}\mu_{\beta \circ n}(A_1),$$
where $\mu_{n \circ \beta}$ and $\mu_{\beta \circ n}$ are the unique absolutely continuous invariant probability measures of $T_n \circ T_\beta$ and $T_\beta \circ T_n$ on $[0, 1)$.

When both $\beta, \beta' \ge 2$ are integers, all component compositions preserve Lebesgue measure on $[0, 1)$, so $\mu_{(\beta, n)} = \mu_{(\beta', m)}$ holds unconditionally (`pairAlternateBaseMeasure_natCast_eq`, `pairAlternateBaseMeasure_natCast_eq_natCast`). For real non-integers $\beta, \beta' > 1$ and integers $n, m \ge 2$, the sharp characterization (`pairAlternateBaseMeasure_eq_iff_of_not_nat`) establishes that $\mu_{(\beta, n)} = \mu_{(\beta', m)}$ if and only if either $(\beta, n) = (\beta', m)$ or $\beta = \beta' = p/q$ with $p > q > 1$ coprime and $n, m \in \{kq : k \ge 1\}$.

## Formalization Notes

All compiled definitions, lemmas, propositions, theorems, and examples in `arXiv:2603.12877v1` are formalized faithfully under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with three mathematical refinements/counterexamples and minor typographical proof notes documented below:

1. **Omitted diagonal case $(\beta, n) = (\beta', m)$ in Theorems 1.2, 3.2, and 3.6** (`coincidence_of_invariant_measures.tex:136–139`, `:369–372`, `:540–543`, `arXiv:2603.12877v1`):
   - Theorem 1.2, Theorem 3.2, and Theorem 3.6 omit the diagonal $(\beta, n) = (\beta', m)$ whenever $\beta$ is irrational or $\beta = p/q$ with $q \nmid n$.
   - `Papers.arxiv_2603_12877.counterexample_rational_theorem_diagonal`, `Papers.arxiv_2603_12877.not_theorem_rat_eq_iff_literal`, and `Papers.arxiv_2603_12877.not_mainTheorem_literal` exhibit $(\beta, n) = (\beta', m) = (3/2, 3)$ ($p = 3, q = 2$ coprime), proving $\mu_{(3/2, 3)} = \mu_{(3/2, 3)}$ while refuting $3 \in \{2k : k \ge 1\}$ and the un-repaired equivalences.
   - `Papers.arxiv_2603_12877.pairAlternateBaseMeasure_rat_eq_iff` (sharp Theorem 3.2) and `Papers.arxiv_2603_12877.pairAlternateBaseMeasure_eq_iff_of_not_nat` (sharp Theorems 1.2 and 3.6) prove the repaired equivalences incorporating the diagonal $(\beta, n) = (\beta', m)$.

2. **Prose remark following Lemma 4.1** (`coincidence_of_invariant_measures.tex:577`, `arXiv:2603.12877v1`):
   - Line 577 states that any rational $t_1/s_1$ with $t_1/q_2 = p/z$ ($\gcd(p, z) = 1$, $z > 1$) has an infinite orbit, and in particular that for $\beta_1 = p_1 / q_1$ with $p_1 = d q_1 + j$ and $\beta_2 = p_2 / q_2$, the discontinuity $j / q_1$ has an infinite orbit whenever $j \ne k q_2$ for all $k \in \mathbb{N}$. Both claims fail when $q_2 \mid p_1$: `Papers.arxiv_2603_12877.counterexample_remark_after_lemma41_finite_orbit` exhibits $\beta_1 = 3/2, \beta_2 = 4/3$, and $t_1/s_1 = j/q_1 = 1/2$ ($1/3$ has $z = 3 > 1$ and $j = 1 \notin \{3k : k \in \mathbb{N}\}$), proving $T_{3/2 \circ 4/3}(1/2) = 0$ and that $O_{T_{3/2 \circ 4/3}}(1/2) = \{1/2, 0\}$ is finite. The sharp repaired sufficient conditions ($q_2 \nmid p_1$ and $\gcd(t_0, q_2 / \gcd(p_1, q_2)) = 1$) are proved in `Papers.arxiv_2603_12877.betaComp_rat_orbit_denom_blowup` and `Papers.arxiv_2603_12877.betaComp_rat_orbit_discontinuity_infinite`.
   - Line 577 also states that for $\beta_1 = 7/4$ and $\beta_2 = 5/3$, $T_{7/4}(1) = 3/4$ and $T_{7/4 \circ 5/3}(3/4) = 0$. In fact, `Papers.arxiv_2603_12877.counterexample_remark_after_lemma41_seven_fourths` proves $T_{7/4}(1) = 3/4$, $T_{7/4 \circ 5/3}(3/4) = 7/16 \ne 0$, and that $O_{T_{7/4 \circ 5/3}}(3/4)$ is infinite (by Lemma 4.1 denominator blow-up starting from $7/16$ with $z = 3$).

3. **Refutation of Section 4 Conjecture 1** (`coincidence_of_invariant_measures.tex:658–660`, `arXiv:2603.12877v1`):
   - Conjecture 1 asserts that all pairs of pairs $(\beta_1, \beta_2), (\beta_3, \beta_4) \in \mathbb{R}_{>1}^2$ with $\mu_{(\beta_1, \beta_2)} = \mu_{(\beta_3, \beta_4)}$ are characterized by Theorem 1.2.
   - `Papers.arxiv_2603_12877.AlternateBaseCoincidenceConjecture` states Conjecture 1 (inclusively allowing all-integer pairs $\ge 2$, the diagonal $(\beta_1, \beta_2) = (\beta_3, \beta_4)$, and both coordinate orientations).
   - `Papers.arxiv_2603_12877.not_alternateBaseCoincidenceConjecture` refutes Conjecture 1 (`¬ AlternateBaseCoincidenceConjecture`) via `Papers.arxiv_2603_12877.pairAlternateBaseMeasure_eq_of_parryMeasure_eq` and `Papers.arxiv_2603_12877.pairAlternateBaseMeasure_goldenRatio_eq`: for $\varphi = \frac{1 + \sqrt{5}}{2}$ and $\psi = \varphi + 1 = \frac{3 + \sqrt{5}}{2}$, Huang–Wang's theorem (`parryMeasure_goldenRatio_eq`) gives $\mu_\varphi = \mu_\psi$, whence $\mu_{(\varphi, \varphi)} = \mu_{(\varphi, \psi)} = \mu_{(\psi, \varphi)} = \mu_{(\psi, \psi)}$ even though $\varphi \ne \psi$ are both irrational.

4. **Minor typographical corrections in proofs**:
   - In Section 1 (`coincidence_of_invariant_measures.tex:118`), the classical Rényi–Parry density carries the factor $\beta^{-n}$ (`parryDensity` in `PaperLib.Dynamics.IntervalMap.BetaTransformation`).
   - In Section 2 (`coincidence_of_invariant_measures.tex:151`), $T_{n\circ\beta}(x) = n\beta x \bmod 1$ (`betaMap_natCast_comp_betaMap`).
   - In the proofs of Proposition 2.1 (`coincidence_of_invariant_measures.tex:346`) and Proposition 3.1 (`coincidence_of_invariant_measures.tex:364`), the normalizing prefactor is $\frac{p-r}{p}$ as stated in Proposition 2.1 (`:318`) and Theorem 3.2 (`:381`) (`rationalNatCompDensity`); at `:362`, $(\frac{p}{q})(kq) = kp$ and $(\frac{p}{q})(lq) = lp$; and in Theorem 3.2 (`:378`), $\beta' = \frac{p'}{q'}$.
   - In Theorem 3.4 (`:507`), $n\beta = p + \frac{q}{n\beta}$ (`:525` uses the corrected $\frac{q}{nm\beta}$).
   - In Lemma 4.1 (`:566`, `:571`), the affine constant term is $kp_1 + lq_1$; in Lemma 4.2 (`:593`), the fourth orbit is $O_{T_{\beta_2\circ\beta_1}}(j_2/q_2)$ as stated in the lemma (`:581`) (`betaComp_rat_orbit_finite_of_cross_dvd`); and in Example 1 (`:601`), the half-open interval $[0, 1/2)$ matches eq. (`:305`) (`exampleDensityOne`, `exampleDensityTwo`).

## Canonical Shared Carriers

All statements and proofs use the canonical shared dynamical carriers in `PaperLib.Dynamics.IntervalMap`:
- `PaperLib.Dynamics.IntervalMap.BetaTransformation` (`betaMap`, `upperBetaOrbit`, `parryDensity`, `parryMeasure`)
- `PaperLib.Dynamics.IntervalMap.PiecewiseSlope` (`IsPiecewiseSlopeWith`, existence and uniqueness of ACIPs)
- `PaperLib.Dynamics.IntervalMap.ParryCoincidence` (jump-discontinuity identification and the Huang–Wang characterization of $\mu_\beta = \mu_{\beta'}$)
- `PaperLib.Dynamics.IntervalMap.AlternateBase` (`betaComp`, `betaCompMeasure`, `alternateBaseMap`, `alternateBaseMeasure`, `pairAlternateBaseMap`, `pairAlternateBaseMeasure`)

## Module Map

| Paper Section & Result | Lean Module | Key Declarations |
| --- | --- | --- |
| Root export | `Papers/arxiv_2603_12877.lean` | Re-exports all paper modules |
| Sec. 1–2: $T_{n\circ\beta} = T_{n\beta}$, $(T_\delta)_* \mu_\gamma$, Equal-Product Exclusion | `Papers/arxiv_2603_12877/PushforwardDensity.lean` | `betaMap_natCast_comp_betaMap`, `betaCompMeasure_natCast_left`, `betaCompMeasure_natCast_right`, `pairAlternateBaseMeasure_natCast_eq`, `pairAlternateBaseMeasure_natCast_eq_natCast`, `pushParryDensity`, `map_betaMap_parryMeasure_eq_withDensity`, `map_betaMap_parryMeasure_ne_of_nat_ne` |
| Sec. 2 Prop. 2.1, Sec. 3 Prop. 3.1 & Thm. 3.2 | `Papers/arxiv_2603_12877/RationalBase.lean` | `rationalNatCompDensity`, `betaCompMeasure_rat_natCast_mul`, `pairAlternateBaseMeasure_rat_eq`, `counterexample_rational_theorem_diagonal`, `not_theorem_rat_eq_iff_literal`, `pairAlternateBaseMeasure_rat_eq_iff` |
| Sec. 1 Thm. 1.2, Sec. 3 Thms. 3.3–3.4, Rem. 3.5 & Thms. 3.6–3.7 | `Papers/arxiv_2603_12877/MainCharacterization.lean` | `pairAlternateBaseMeasure_ne_of_irrational_same_nat`, `pairAlternateBaseMeasure_ne_of_irrational`, `pairAlternateBaseMeasure_ne_of_irrational_nat_ne`, `pairAlternateBaseMeasure_eq_iff_of_not_nat`, `not_mainTheorem_literal`, `pairAlternateBaseMeasure_ne_of_coprime` |
| Sec. 4 Lemmas 4.1–4.2 & Remark Counterexamples | `Papers/arxiv_2603_12877/NonIntegerBases.lean` | `betaComp_rat_orbit_denom_blowup`, `betaComp_rat_orbit_one_infinite`, `betaComp_rat_orbit_discontinuity_infinite`, `counterexample_remark_after_lemma41_finite_orbit`, `counterexample_remark_after_lemma41_seven_fourths`, `betaComp_rat_orbit_finite_of_cross_dvd_of_nat`, `betaComp_rat_orbit_finite_of_cross_dvd` |
| Sec. 4 Example 1 & Conjecture 1 Disproof | `Papers/arxiv_2603_12877/NonIntegerExample.lean` | `exampleDensityOne`, `exampleDensityTwo`, `example_same_discontinuity_orbits`, `betaCompMeasure_three_half_four_thirds`, `betaCompMeasure_nine_half_four_thirds`, `example_nonequal_measures`, `AlternateBaseCoincidenceConjecture`, `pairAlternateBaseMeasure_eq_of_parryMeasure_eq`, `pairAlternateBaseMeasure_goldenRatio_eq`, `not_alternateBaseCoincidenceConjecture` |
