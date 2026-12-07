# Formalization of *On a Notion of Density Related to Restricted Diophantine Approximation* (`arXiv:2610.27497v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of:

> Chance Sanford, *On a Notion of Density Related to Restricted Diophantine Approximation*,
> `arXiv:2610.27497v1` (`main_generalized.tex`).

## Formalization Notes

Source file: `main_generalized.tex` (Chance Sanford, *On a Notion of Density Related to Restricted
Diophantine Approximation*, `arXiv:2610.27497v1`).

---

### Note 1: Missing Non-Emptiness Hypothesis ($\mathcal{A}(q) < q - 1$) in Lemma 1

1. **Source location and statement (`main_generalized.tex`, Section 3, lines 285–290)**:
   > **Lemma 1.** Let $\mathcal{A} \subseteq \mathbb{N}$. Then for any coprime pair
   > $(p, q) \in \mathbb{Z} \times \mathbb{N}$,
   > $$\min_{v \in \mathbb{N} \setminus \mathcal{A},\, v < q} \left\|\frac{vp}{q}\right\| \le \frac{\mathcal{A}(q) + 1}{q}.$$

2. **Mathematical explanation**:
   Because $\mathbb{N}$ denotes the positive integers $\mathbb{N}^+ = \{1, 2, \dots\}$ throughout the
   paper, there are exactly $q - 1$ positive integers strictly below $q$. The minimum in the
   statement is taken over $\{v \in \mathbb{N}^+ \setminus \mathcal{A} : v < q\}$, which is empty
   whenever $\mathcal{A}(q) = q - 1$ (equivalently, whenever $\{1, \dots, q - 1\} \subseteq
   \mathcal{A}$, or when $q = 1$). In particular:
   - Taking $\mathcal{A} = \{1, 2\}$ and $(p, q) = (1, 3)$ satisfies $\mathcal{A} \neq \varnothing$,
     $\mathbb{N}^+ \setminus \mathcal{A}$ infinite, $q \ge 2$, and $\gcd(p, q) = 1$, yet
     $\{v \in \mathbb{N}^+ \setminus \mathcal{A} : v < 3\} = \varnothing$.
   - Likewise, for $\mathcal{A} = \mathbb{N}^+$ and $(p, q) = (1, 2)$, the complement is empty.

   In the proof of Lemma 1 (`main_generalized.tex:293-321`), removing the $\mathcal{A}(q)$ elements
   corresponding to $\mathcal{A} \cap \{1, \dots, q - 1\}$ from $D(p, q)$ leaves at least one
   remaining element precisely when $\mathcal{A}(q) < q - 1$ (which also implies $q \ge 2$). Adding
   this condition leaves Theorem 4 unaffected, because whenever $\overline{\varepsilon}(\mathcal{A})
   < 1$ we have $\mathcal{A}(q) = o(q)$, so $\mathcal{A}(q) < q - 1$ holds automatically for all
   sufficiently large $q$.

3. **Compiling Lean counterexamples (`Papers/arxiv_2610_27497/LogarithmicBounds.lean`)**:
   - `Papers.arxiv_2610_27497.not_forall_complement_bound_without_nonempty`: refutes the unqualified
     universal bound even under `A.Nonempty`, `Aᶜ.Infinite`, `2 ≤ (q : ℕ)`, and `IsCoprime p (q : ℤ)`,
     via `A = {1, 2}`, `p = 1`, `q = 3`.
   - `Papers.arxiv_2610_27497.not_forall_complement_bound_univ`: refutes the unqualified universal
     bound via `A = Set.univ`, `p = 1`, `q = 2`.

4. **Sharp amended Lean declarations (`Papers/arxiv_2610_27497/LogarithmicBounds.lean`)**:
   - `Papers.arxiv_2610_27497.complement_bound_nonempty_iff`: proves
     `(Aᶜ ∩ {v : ℕ+ | (v : ℕ) < (q : ℕ)}).Nonempty ↔ countingFn A q < (q : ℕ) - 1`.
   - `Papers.arxiv_2610_27497.exists_compl_distInt_le_of_countingFn_lt` and
     `Papers.arxiv_2610_27497.sInf_compl_distInt_le_of_countingFn_lt`: prove the existential and
     `sInf` forms of Lemma 1 under the sharp hypothesis `countingFn A q < (q : ℕ) - 1`.

## Source & Attribution

- **Title**: *On a Notion of Density Related to Restricted Diophantine Approximation*
- **Author(s)**: Chance Sanford
- **Copyright**: Copyright © 2026 Chance Sanford (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.27497v1 (`arXiv:2610.27497v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Axioms

- **Foundational Lean axioms**: `propext`, `Classical.choice`, `Quot.sound`.
- **External `PaperLib` megatheorem**: `PaperLib.Real.zaharescu_quad_distInt_bound` (Zaharescu 1995,
  *Invent. Math.* 121, 379–388; Theorem 2 of the source paper), used via
  `PaperLib.Real.zaharescu_quad_distInt_rat_bound` solely for the perfect-squares lower bound
  $2 / 7 \le \delta(\mathcal{S}_2)$ in Proposition 8
  (`Papers.arxiv_2610_27497.two_div_seven_le_diophantineDensity_piatetskiShapiroSet_two` and
  `Papers.arxiv_2610_27497.diophantineDensity_piatetskiShapiroSet_two_bounds`).
- Every other declaration in this formalization (Sections 1–5, Section 6 upper and complement bounds,
  and Section 7) uses only standard Lean foundational axioms with zero `sorry`s.

## Scope

- **Sections 1–7**: all 19 theorems, propositions, lemmas, and corollaries, together with the
  accompanying definitions, remarks, and concrete examples, are formalized with zero `sorry`s.
- **Section 7 open problems**: the four open questions posed in Section 7 (atomlessness, strict
  super-additivity of unions / failure of subadditivity, existence of minimally dense sets, and
  whether $\delta(\mathcal{A}) < \alpha$ can occur when $\mathcal{A}(q) \asymp q^\alpha$) remain
  open, while all stated definitions and results in Section 7 are formalized.
- **Statement discrepancy (`## Formalization Notes`)**: Section 3, Lemma 1 omits the non-emptiness
  condition $\mathcal{A}(q) < q - 1$ for $\{v \in \mathbb{N}^+ \setminus \mathcal{A} : v < q\}$,
  documented with compiling counterexamples and sharp amended theorems in
  `Papers/arxiv_2610_27497/LogarithmicBounds.lean`.

## Module Architecture

All paper-specific declarations live in `namespace Papers.arxiv_2610_27497`, building on `Mathlib`
(Dirichlet's theorem, Bertrand's postulate, geometric sums), `TauCeti` (continued-fraction
convergents and `TauCeti.irrationalityExponent`), and reusable `PaperLib` components
(`PNat.IsAbstractDensity`, `PNat.IsRich`, `Real.distInt`, and
`PaperLib.Real.zaharescu_quad_distInt_rat_bound`).

| Module (`Papers/arxiv_2610_27497/`) | Contents |
|:--- |:--- |
| `Defs.lean` | Dirichlet's theorem (`dirichlet_distInt_bound`), admissibility (`IsDiophantineExp`), Diophantine density (`diophantineDensity`), abstract density axioms (`isAbstractDensity_diophantineDensity`), multiples $m\mathbb{N}^+$, failure of $(-1)$-homogeneity and translation invariance, and Iyer strong approximating sets. |
| `LogarithmicDensity.lean` | Counting function (`countingFn`), lower and upper logarithmic densities (`lowerLogDensity`, `upperLogDensity`), asymptotic `IsBigO` characterizations, complement rigidity, and the Dirichlet-series abscissa identity (`upperLogDensity_eq_sInf_summable`). |
| `LogarithmicBounds.lean` | Lemma 1 sharpness counterexamples and amended bounds (`exists_compl_distInt_le_of_countingFn_lt`), complement lower bound $1 - \overline{\varepsilon}(\mathcal{A}) \le \delta(\mathcal{A}^c)$, logarithmic upper bound $\delta(\mathcal{A}) \le \underline{\varepsilon}(\mathcal{A})$, non-simultaneity rigidity, and Dirichlet-series bridge. |
| `Richness.lean` | Prescribed-density block construction $\mathcal{A}_x$, lower bound $x \le \delta(\mathcal{A}_x)$, prefix bound $\mathcal{A}_x(n) = O(n^x)$, exact equality $\delta(\mathcal{A}_x) = x$ for $x \in (0, 1)$, richness (`isRich_diophantineDensity`), and concrete verification at $x = 1/2$. |
| `RestrictedApproximation.lean` | Restricted Dirichlet approximation (`infinite_restricted_approx_of_lt_diophantineDensity`), restricted irrationality exponent (`restrictedIrrationalityExponent`), coincidence with `TauCeti.irrationalityExponent` on $\mathbb{N}^+$, and lower bound $1 + \delta(\mathcal{A}) \le \mu_{\mathcal{A}}(\xi)$. |
| `PiatetskiShapiro.lean` | Piatetski-Shapiro sets $\mathcal{S}_\tau$ and Lemma 2 counting asymptotics $\mathcal{S}_\tau(n) \asymp n^{1/\tau}$, Proposition 7 upper bound $\delta(\mathcal{S}_\tau) \le \tau^{-1}$, Proposition 8 perfect-square bounds $2/7 \le \delta(\mathcal{S}_2) \le 1/2$ via Zaharescu's theorem, Proposition 9 and Example 2 restricted approximation by complements $\mathcal{S}_\tau^c$ and non-squares (plus $\sqrt{2}$ witness), union inequality, minimal density, and asymptotic bounds. |

## Source Correspondence

All paper declarations below are in `namespace Papers.arxiv_2610_27497` unless prefixed with
`PaperLib.`.

| Source item (`main_generalized.tex`) | Lean declaration(s) | Notes |
|:--- |:--- |:--- |
| Section 1, Theorem 1 (`44–49`) | `dirichlet_distInt_bound`, `dirichlet_distInt_nat` | Nearest-integer Dirichlet bounds (`Defs.lean`). |
| Section 1, Theorem 2 (`62–67`) | `PaperLib.Real.zaharescu_quad_distInt_bound`, `PaperLib.Real.zaharescu_quad_distInt_rat_bound` | External `PaperLib` pillar (`PiatetskiShapiro.lean`). |
| Section 2, Definition 1 (`78–84`) | `IsDiophantineExp`, `diophantineDensity` | Admissible exponents and supremum definition (`Defs.lean`). |
| Section 2, Theorem 3 & Propositions 1–4 (`88–158`) | `diophantineDensity_univ`, `diophantineDensity_eq_zero_of_finite`, `diophantineDensity_mono`, `diophantineDensity_nonneg`, `diophantineDensity_le_one`, `isAbstractDensity_diophantineDensity` | Di Nasso–Jin abstract density axioms (`Defs.lean`). |
| Section 2, Proposition 5 (`185–221`) | `diophantineDensity_dilate_univ`, `not_isNegOneHomogeneous_diophantineDensity`, `not_isUpperDensity_diophantineDensity` | Full density on $m\mathbb{N}^+$ ($m \ge 1$); refutes $(-1)$-homogeneity (`Defs.lean`). |
| Section 2, Proposition 6 (`226–245`) | `diophantineDensity_shiftRight_two_mul_dilate`, `not_isTranslationInvariant_diophantineDensity` | Vanishing on $2m\mathbb{N}^+ + m$ for $m \ge 2$ (`Defs.lean`). |
| Section 2, Iyer comparison (`247–265`) | `IsHeilbronnSet`, `IsHSet`, `IsStrongApproxSet`, `IsStrongApproxSet.diophantineDensity_eq_one` | Strong approximating sets have $\delta(\mathcal{A}) = 1$ (`Defs.lean`). |
| Section 3, Lemma 1 (`285–322`) | `not_forall_complement_bound_without_nonempty`, `not_forall_complement_bound_univ`, `complement_bound_nonempty_iff`, `exists_compl_distInt_le_of_countingFn_lt`, `sInf_compl_distInt_le_of_countingFn_lt` | Counterexamples and sharp adjusted formulation under $\mathcal{A}(q) < q - 1$ (`LogarithmicBounds.lean`, `## Formalization Notes`). |
| Section 3, Theorem 4 (`324–361`) | `one_sub_upperLogDensity_le_diophantineDensity_compl`, `one_sub_upperLogDensity_le_diophantineDensity_compl'` | Complement lower bound $1 - \overline{\varepsilon}(\mathcal{A}) \le \delta(\mathcal{A}^c)$ (`LogarithmicBounds.lean`). |
| Section 3, Theorem 5 (`363–436`) | `diophantineDensity_le_lowerLogDensity`, `diophantineDensity_le_lowerLogDensity'` | Upper bound $\delta(\mathcal{A}) \le \underline{\varepsilon}(\mathcal{A})$ via Bertrand's postulate (`LogarithmicBounds.lean`). |
| Section 3, Remarks 2–3 (`439–472`) | `one_sub_upperLogDensity_compl_le_diophantineDensity_le_lowerLogDensity`, `lowerLogDensity_eq_one_of_one_sub_upperLogDensity_compl_pos`, `one_sub_upperLogDensity_compl_eq_zero_of_lowerLogDensity_lt_one`, `one_sub_sInf_summable_le_diophantineDensity_compl` | Sandwich bounds, non-simultaneity rigidity, and Dirichlet-series abscissa form (`LogarithmicBounds.lean`, `LogarithmicDensity.lean`). |
| Section 4, Theorem 6 & Example 1 (`476–558`) | `prescribedSeqN`, `prescribedStep`, `prescribedBlock`, `prescribedDensitySet`, `le_diophantineDensity_prescribedDensitySet`, `countingFn_prescribedDensitySet_isBigO`, `diophantineDensity_prescribedDensitySet`, `exists_diophantineDensity_eq`, `isRich_diophantineDensity`, `diophantineDensity_prescribedDensitySet_half`, `one_mem_prescribedDensitySet_half`, `two_mem_prescribedDensitySet_half`, `four_mem_prescribedDensitySet_half`, `three_notMem_prescribedDensitySet_half` | Prescribed-density construction, richness on $[0, 1]$, and $x = 1/2$ witness (`Richness.lean`). |
| Section 5, Theorem 7 (`562–607`) | `infinite_restricted_approx_of_lt_diophantineDensity`, `infinite_restricted_approx_mem_of_lt_diophantineDensity` | Infinitely many restricted approximations for $0 < \delta < \delta(\mathcal{A})$ (`RestrictedApproximation.lean`). |
| Section 5, Definition & Corollary 1 (`609–631`) | `restrictedIrrationalityExponent`, `restrictedIrrationalityExponent_univ_eq_irrationalityExponent`, `one_add_diophantineDensity_le_restrictedIrrationalityExponent`, `ofReal_one_add_diophantineDensity_le_restrictedIrrationalityExponent` | Restricted irrationality exponent $\mu_{\mathcal{A}}(\xi) \ge 1 + \delta(\mathcal{A})$ (`RestrictedApproximation.lean`). |
| Section 6, Lemma 2 (`637–660`) | `piatetskiShapiroSet`, `piatetskiShapiroSet_nonempty`, `countingFn_piatetskiShapiroSet`, `countingFn_piatetskiShapiroSet_isBigO`, `rpow_inv_isBigO_countingFn_piatetskiShapiroSet`, `lowerLogDensity_piatetskiShapiroSet`, `upperLogDensity_piatetskiShapiroSet` | Exact counting formula and asymptotics $\mathcal{S}_\tau(n) \asymp n^{1/\tau}$ (`PiatetskiShapiro.lean`). |
| Section 6, Proposition 7 (`662–670`) | `diophantineDensity_piatetskiShapiroSet_le`, `diophantineDensity_piatetskiShapiroSet_le_of_one_le` | Upper bound $\delta(\mathcal{S}_\tau) \le \tau^{-1}$ (`PiatetskiShapiro.lean`). |
| Section 6, Proposition 8 (`672–694`) | `two_div_seven_le_diophantineDensity_piatetskiShapiroSet_two`, `diophantineDensity_piatetskiShapiroSet_two_bounds` | Bounds $2/7 \le \delta(\mathcal{S}_2) \le 1/2$ using Zaharescu's theorem (`PiatetskiShapiro.lean`). |
| Section 6, Proposition 9 & Example 2 (`704–731`) | `one_sub_inv_le_diophantineDensity_piatetskiShapiroSet_compl`, `infinite_piatetskiShapiroSet_compl_approx`, `infinite_non_square_approx`, `infinite_non_square_approx_sqrt_two` | Restricted approximation off $\mathcal{S}_\tau$ and off perfect squares (`PiatetskiShapiro.lean`). |
| Section 7, open questions & remarks (`736–791`) | `max_diophantineDensity_le_union`, `IsMinimallyDense`, `not_isMinimallyDense_univ`, `diophantineDensity_le_of_isBigO`, `diophantineDensity_le_of_asymp` | Union monotonicity, minimal density, non-minimality of $\mathbb{N}^+$, and asymptotic bounds (`PiatetskiShapiro.lean`). |
