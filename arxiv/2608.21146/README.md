# On the $p$-variation of Riemann's "nondifferentiable'' function

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record four statement discrepancies observed when formalizing Martin Lind, *On the $p$-variation of Riemann's ``nondifferentiable'' function* (`arXiv:2608.21146`, compiled source `main__6_.tex`). Every discrepancy is witnessed by a compiling Lean 4 counterexample on genuine periodic/analytic objects in [`Papers/arxiv_2608_21146/LiouvilleCounterexample.lean`](Papers/arxiv_2608_21146/LiouvilleCounterexample.lean) and repaired in [`Papers/arxiv_2608_21146/ConjugateVariation.lean`](Papers/arxiv_2608_21146/ConjugateVariation.lean) and [`Papers/arxiv_2608_21146/HardyOscillation.lean`](Papers/arxiv_2608_21146/HardyOscillation.lean) without affecting the paper's main theorems.

---

### 1. Translation Non-Invariance of $p$-Variation on $[0, P]$ for $p > 1$ (Section 2, Eq. `(2.1)`)

- **Source location**: `main__6_.tex`, lines 127–130.
- **Compiled source claim**: For a $P$-periodic function $f : \mathbb{R} \to \mathbb{C}$ and shift $\tau_h f(x) = f(x + h)$,
  $$\mathcal{V}_p(\tau_h f; [0, P]) = \mathcal{V}_p(f; [0, P]).$$
- **Note**: While exact translation invariance holds at $p = 1$, it does not hold in general for $p > 1$ on a fixed period interval $[0, P]$. A partition of $[0, P]$ for $\tau_h f$ corresponds to a partition of $[h, h + P]$ for $f$, which can split a single large oscillation across the period endpoint $P$ (or merge two adjacent oscillations around $P$), strictly changing the $\ell^p$-sum because $(a + b)^p > a^p + b^p$ for $a, b > 0$ and $p > 1$.
- **Lean counterexample** (`LiouvilleCounterexample.lean`): The continuous $2$-periodic function `sinPi x := (Real.sin (Real.pi * x) : ℂ)` (`continuous_sinPi`, `periodic_sinPi`, `hasFinitePVariationOn_sinPi`) satisfies
  $$V_p(\mathrm{sinPi}; [0, 2])^p \le 2^p + 2 < 2^{p + 1} \le V_p(\tau_{1/2}\mathrm{sinPi}; [0, 2])^p$$
  for every $p > 1$, proved in `pVariationSeminorm_sinPi_lt_shift`, `ePVariationOn_sinPi_shift_ne`, and `exists_periodic_continuous_pVariationSeminorm_shift_ne`.
- **Amended statement** (`ConjugateVariation.lean`): `ePVariationOn_translate_le` and `pVariationSeminorm_translate_le` establish the sharp bound
  $$\mathcal{V}_p(\tau_h f; [0, P]) \le 2^{1/p} \mathcal{V}_p(f; [0, P]) \quad (p > 0,\ P > 0),$$
  from which `hasFinitePVariationOn_translate_iff` recovers exact invariance of $\mathcal{BV}_p(0, P)$ membership under periodic translation.

---

### 2. Dilation Inequality $\mathcal{V}_p(\delta_m f; [0, P]) \le m^{1/p}\mathcal{V}_p(f; [0, P])$ for $m \ge 2$ and $p > 1$ (Section 2, Eq. `(2.2)`)

- **Source location**: `main__6_.tex`, lines 131–135.
- **Compiled source claim**: For a $P$-periodic function $f : \mathbb{R} \to \mathbb{C}$, $\delta_m f(x) = f(m x)$, and $m \in \mathbb{N}$,
  $$\mathcal{V}_p(\delta_m f; [0, P]) \le m^{1/p} \mathcal{V}_p(f; [0, P]).$$
- **Note**: The bound holds trivially for $m = 0$ and $m = 1$ (and at $p = 1$), but fails for $m \ge 2$ and $p > 1$. Up to $m - 1$ partition subintervals of $[0, P]$ may straddle the $m - 1$ interior period boundaries $k P / m$ ($1 \le k \le m - 1$), contributing up to $m - 1$ additional oscillation terms of size at most $\mathcal{V}_p(f; [0, P])^p$.
- **Lean counterexample** (`LiouvilleCounterexample.lean`): For `sinPi` ($P = 2$) at $m = 2$ and every $p > 1$, `three_mul_two_rpow_add_two_le_pVariationSeminorm_sinPi_dilate_rpow` and `rpow_one_div_mul_pVariationSeminorm_sinPi_lt_dilate` prove
  $$2^{1/p}\,\mathcal{V}_p(\mathrm{sinPi}; [0, 2]) < \mathcal{V}_p(\delta_2\,\mathrm{sinPi}; [0, 2])$$
  via $2(2^p + 2) < 3 \cdot 2^p + 2$ (existentially `exists_periodic_continuous_pVariationSeminorm_dilate_gt`).
- **Amended statement** (`ConjugateVariation.lean`): `ePVariationOn_nat_mul_le` and `pVariationSeminorm_nat_mul_le` prove the sharp bound
  $$\mathcal{V}_p(\delta_m f; [0, P]) \le (2m - 1)^{1/p}\,\mathcal{V}_p(f; [0, P]) \quad (m \ge 1,\ p > 0),$$
  and `hasFinitePVariationOn_nat_mul` gives $\mathcal{BV}_p(0, P)$ invariance for all $m \in \mathbb{N}$. For $m = 2^{2l}$, $(2 \cdot 2^{2l} - 1)^{1/p} \le 2^{(2l+1)/p}$, so the Section 2 dyadic series acquires only a constant factor and remains convergent for all $p > 1$.

---

### 3. Divergence at $p = 1$ of the Section 2 Dyadic Series in the Proof of Theorem 1.1 (Section 2)

- **Source location**: `main__6_.tex`, Theorem 1.1 (`\label{phi-r-relationTeo}`, lines 75–82) and its proof (lines 171–178).
- **Compiled source claim**: Theorem 1.1 asserts $\mathcal{V}_p(\Phi; [0, 2]) < \infty \iff \mathcal{V}_p(R; [0, 2]) < \infty$ for all $p \ge 1$, and its proof estimates
  $$\mathcal{V}_p(\widetilde{R}; [0, 2]) \le \sum_{l=0}^\infty 2^{-2l(1 - 1/p)} \mathcal{V}_p(R; [0, 2]) = c_p \mathcal{V}_p(R; [0, 2]).$$
- **Formalization note**: At $p = 1$, $2^{-2l(1 - 1/1)} = 1$ for every $l \ge 0$, so the geometric series diverges and cannot by itself yield $R \in \mathcal{BV}_1(0, 2) \implies \widetilde{R} \in \mathcal{BV}_1(0, 2)$. The statement of Theorem 1.1 remains true at $p = 1$ because both $R$ and $\Phi$ have infinite $1$-variation on $[0, 2]$.
- **Lean witness and repair**: `not_summable_dyadic_coeff_at_one` (`LiouvilleCounterexample.lean`) verifies the divergence of $\sum_{l=0}^\infty 2^{-2l(1 - 1/1)}$. In `ConjugateVariation.lean`, `hasFinitePVariationOn_riemannRConj_of_riemannR` carries out the dyadic-series proof for $p > 1$ (with the sharp translation and dilation constants from Items 1–2), while `not_hasFinitePVariationOn_one_riemannPhi` and `not_hasFinitePVariationOn_one_riemannR` handle $p = 1$ by embedding $\mathcal{BV}_1(0, 2) \subset \mathcal{BV}_{7/6}(0, 2)$ and applying the $p = 7/6 > 1$ result against Theorem 1.2(a), completing `hasFinitePVariationOn_riemannPhi_iff_riemannR` for all $p \ge 1$.

---

### 4. `liminf > 0` vs. `limsup > 0` in the Section 3 Citation of Hardy (Section 3, Proof of Theorem 1.2(a))

- **Source location**: `main__6_.tex`, lines 240–245 (contrast with Section 1, lines 107–112).
- **Compiled source claim**: The proof of Theorem 1.2(a) writes that Hardy (1916, p. 323) observed
  $$\liminf_{h \to 0} \frac{|\Phi(x + h) - \Phi(x)|}{|h|^{3/4}} > 0$$
  for every irrational $x$.
- **Note**: For irrational numbers $x$ admitting super-exponentially accurate rational approximations $p_k / q_k$ with odd numerator and odd denominator, one has $\liminf_{h \to 0} |\Phi(x + h) - \Phi(x)| / |h|^{3/4} = 0$. As stated earlier in Section 1 (line 110), Hardy's theorem is $\Phi(x + h) - \Phi(x) \neq o(|h|^{3/4})$, i.e., $\limsup_{h \to 0} |\Phi(x + h) - \Phi(x)| / |h|^{3/4} > 0$ for every irrational $x$. This `limsup` property already implies $x \in E(\Phi, \beta)$ for all $\beta > 3/4$, so Theorem 1.2(a) is unchanged.
- **Lean counterexample** (`LiouvilleCounterexample.lean`): The explicit series
  `oddDenomLiouville := 1 + ∑' k : ℕ, (2 : ℝ) / (3 : ℝ) ^ (16 ^ (k + 1))`
  is irrational (`irrational_oddDenomLiouville`), satisfies an odd/odd Abel-summation bound `norm_riemannPhi_rat_add_sub_le`, and achieves `liminf_eHolderQuotient_riemannPhi_eq_zero_of_oddDenomLiouville` (existentially `exists_irrational_liminf_eHolderQuotient_riemannPhi_eq_zero` and negated as `not_liminf_eHolderQuotient_riemannPhi_pos_of_oddDenomLiouville`).
- **Amended theorem** (`HardyOscillation.lean`): `limsup_eHolderQuotient_riemannPhi_pos_of_irrational` establishes the `limsup > 0` oscillation bound for every irrational $x \in \mathbb{R}$, from which `measure_exceptionalSet_riemannPhi` and `not_hasFinitePVariationOn_riemannPhi_of_lt_four_thirds` follow.

## Source & Attribution

- **Title**: *On the $p$-variation of Riemann's "nondifferentiable'' function*
- **Author(s)**: Martin Lind
- **Copyright**: Copyright © 2026 Martin Lind (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.21146 (`arXiv:2608.21146v2`); arXiv math.CA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

This formalization covers all definitions, propositions, theorems, remarks, and proofs in Abstract and Sections 1–4 of the compiled preprint (`main__6_.tex`, `arXiv:2608.21146`, publication date 2026-08-31; the staged source metadata carries no separate `v1`/`v2` suffix). Every result is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.

- **Critical exponent $p = 4/3$**: As noted in Section 1 of the preprint, whether $\Phi \in \mathcal{BV}_{4/3}(0, 2)$ remains an open problem. It is formalized as the explicit predicate [`CriticalPVariationConjecture`](Papers/arxiv_2608_21146/Defs.lean), shown equivalent to $R \in \mathcal{BV}_{4/3}(0, 2)$ via Theorem 1.1 in [`criticalPVariationConjecture_iff_riemannR`](Papers/arxiv_2608_21146/MainTheorems.lean), with conditional finite-variation consequences for $p \ge 4/3$ proved under that hypothesis.
- **Auxiliary statement discrepancies**: Four auxiliary statements or intermediate proof steps in Sections 2 and 3 (Eqs. `(2.1)` and `(2.2)`, the $p = 1$ divergence of the Section 2 dyadic geometric series, and the Section 3 `liminf > 0` display attributed to Hardy) do not hold literally as written. Each is documented with a compiling Lean 4 counterexample in [`LiouvilleCounterexample.lean`](Papers/arxiv_2608_21146/LiouvilleCounterexample.lean) and repaired in [`ConjugateVariation.lean`](Papers/arxiv_2608_21146/ConjugateVariation.lean) and [`HardyOscillation.lean`](Papers/arxiv_2608_21146/HardyOscillation.lean), leaving all main theorems (Theorems 1.1 and 1.2) intact. See `## Formalization Notes`.

---

## Main Mathematical Results

1. **Equivalence of $R$ and $\Phi$ (Theorem 1.1, Eq. `(1.6)`)**: For every $p \ge 1$,
   $$\mathcal{V}_p(\Phi; [0, 2]) < \infty \iff \mathcal{V}_p(R; [0, 2]) < \infty,$$
   proved both for `HasFinitePVariationOn` ([`hasFinitePVariationOn_riemannPhi_iff_riemannR`](Papers/arxiv_2608_21146/ConjugateVariation.lean)) and directly for the disjoint-interval oscillation variation `(1.2)` ([`eDisjointIntervalPVar_riemannPhi_lt_top_iff_riemannR`](Papers/arxiv_2608_21146/MainTheorems.lean)).
2. **Sharp $p$-variation dichotomy (Theorem 1.2 and Abstract)**:
   - **Infinite variation for $0 < p < 4/3$**: [`not_hasFinitePVariationOn_riemannPhi_of_lt_four_thirds`](Papers/arxiv_2608_21146/HardyOscillation.lean) and [`not_hasFinitePVariationOn_riemannR_of_lt_four_thirds`](Papers/arxiv_2608_21146/MainTheorems.lean).
   - **Finite variation for $p > 4/3$**: [`hasFinitePVariationOn_riemannPhi_of_four_thirds_lt`](Papers/arxiv_2608_21146/IntegralSmoothness.lean) and [`hasFinitePVariationOn_riemannR_of_four_thirds_lt`](Papers/arxiv_2608_21146/MainTheorems.lean).
3. **Vitali covering criterion (Proposition 3.1)**: If $E(f, \beta) \subseteq [0, P]$ has positive outer Lebesgue measure ($0 < \beta$), then $f \notin \mathcal{BV}_{1/\beta}(0, P)$ ([`not_hasFinitePVariationOn_of_measure_exceptionalSet_pos`](Papers/arxiv_2608_21146/VitaliCriterion.lean)).
4. **Hardy's $3/4$-oscillation theorem**: For every irrational $x \in \mathbb{R}$, $\Phi(x + h) - \Phi(x) \neq o(|h|^{3/4})$ ([`limsup_eHolderQuotient_riemannPhi_pos_of_irrational`](Papers/arxiv_2608_21146/HardyOscillation.lean)), proved from scratch via the Jacobi theta series [`thetaUpper`](Papers/arxiv_2608_21146/ThetaPoisson.lean), Poisson-derivative boundary bridge, continued-fraction convergents, and quadratic Gauss sums.
5. **Terekhin embedding `(4.1)`, $L^p$ modulus of continuity (Proposition 4.1), and Hausdorff dimension (Remark 4.2, Eq. `(1.8)`)**: Terekhin's Besov-to-Wiener inequality ([`pVariationSeminorm_le_terekhin_integral`](Papers/arxiv_2608_21146/TerekhinEmbedding.lean)), $\omega(\Phi; \delta)_p \le 6\delta^{3/4}$ for $1 \le p \le 2$ and $\delta \in (0, 1]$ ([`lpModulus_riemannPhi_le`](Papers/arxiv_2608_21146/IntegralSmoothness.lean)), $\dim_H f([0, P]) \le \min(p, 2)$ ([`dimH_image_Icc_le_min`](Papers/arxiv_2608_21146/IntegralSmoothness.lean)), and Eceizabarrena's upper bound $\dim_H \Phi([0, 2]) \le 4/3$ ([`dimH_riemannPhi_image_Icc_le`](Papers/arxiv_2608_21146/IntegralSmoothness.lean)).

---

## Section-to-Module Mapping

| Source Section / Content | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella re-export | [`../arxiv-2608.21146.lean`](Papers/arxiv_2608_21146/) | Imports and re-exports all 9 submodules |
| Section 1: Oscillation, Eq. `(1.2)`–`(1.5)`, `(1.7)`, `(2.3)`, `BV_2`, $p=4/3$ conjecture | [`Defs.lean`](Papers/arxiv_2608_21146/Defs.lean) | `eOscOn`, `eDisjointIntervalPVar`, `disjointIntervalPVar`, `hasFinitePVariationOn_of_lt`, `riemannR`, `riemannRConj`, `riemannPhi`, `pi_mul_riemannPhi`, `norm_riemannPhi_sub_le`, `hasFinitePVariationOn_two_riemannPhi`, `CriticalPVariationConjecture` |
| Section 2: Sharp `(2.1)`–`(2.2)`, Eq. `(2.4)`, dyadic series, Theorem 1.1 | [`ConjugateVariation.lean`](Papers/arxiv_2608_21146/ConjugateVariation.lean) | `pVariationSeminorm_translate_le`, `pVariationSeminorm_nat_mul_le`, `riemannR_add_half_sub_sub_half`, `riemannRConj_eq_neg_tsum_dyadic`, `hasFinitePVariationOn_riemannRConj_of_riemannR`, `not_hasFinitePVariationOn_one_riemannR`, `hasFinitePVariationOn_riemannPhi_iff_riemannR` |
| Section 3: Exceptional set and Vitali covering criterion (Prop. 3.1) | [`VitaliCriterion.lean`](Papers/arxiv_2608_21146/VitaliCriterion.lean) | `eHolderQuotient`, `exceptionalSet`, `exceptionalSet_mono_exponent`, `not_hasFinitePVariationOn_of_measure_exceptionalSet_pos` |
| Section 3: Jacobi theta series and Poisson-derivative bridge | [`ThetaPoisson.lean`](Papers/arxiv_2608_21146/ThetaPoisson.lean) | `thetaUpper`, `integral_poissonKernel_mul_exp`, `thetaUpper_sub_one_div_two_eq_integral`, `tendsto_rpow_quarter_mul_norm_thetaUpper_of_limsup_eq_zero` |
| Section 3: Gauss sums, Hardy $3/4$-oscillation, and Theorem 1.2(a) | [`HardyOscillation.lean`](Papers/arxiv_2608_21146/HardyOscillation.lean) | `exists_even_mul_convergent`, `norm_gaussSumEven`, `limsup_eHolderQuotient_riemannPhi_pos_of_irrational`, `measure_exceptionalSet_riemannPhi`, `not_hasFinitePVariationOn_riemannPhi_of_lt_four_thirds` |
| Section 4: $L^p(0, P)$ modulus of continuity and Terekhin embedding `(4.1)` | [`TerekhinEmbedding.lean`](Papers/arxiv_2608_21146/TerekhinEmbedding.lean) | `eLpNormOn`, `lpNormOn`, `eLpModulus`, `lpModulus`, `ePVariationOn_le_terekhin_lintegral`, `pVariationSeminorm_le_terekhin_integral` |
| Section 4: Parseval `(4.3)`, Prop. 4.1, Theorem 1.2(b), Remark 4.2, Eq. `(1.8)` | [`IntegralSmoothness.lean`](Papers/arxiv_2608_21146/IntegralSmoothness.lean) | `lpNormOn_riemannPhi_sub_sq`, `lpModulus_riemannPhi_le`, `hasFinitePVariationOn_riemannPhi_of_four_thirds_lt`, `dimH_image_Icc_le_min`, `dimH_riemannPhi_image_Icc_le` |
| Counterexamples to auxiliary Section 2–3 claims | [`LiouvilleCounterexample.lean`](Papers/arxiv_2608_21146/LiouvilleCounterexample.lean) | `oddDenomLiouville`, `liminf_eHolderQuotient_riemannPhi_eq_zero_of_oddDenomLiouville`, `pVariationSeminorm_sinPi_lt_shift`, `rpow_one_div_mul_pVariationSeminorm_sinPi_lt_dilate`, `not_summable_dyadic_coeff_at_one` |
| Synthesis: Direct `(1.2)` theorems, `riemannR` dichotomy, critical equivalence, witnesses | [`MainTheorems.lean`](Papers/arxiv_2608_21146/MainTheorems.lean) | `eDisjointIntervalPVar_riemannPhi_lt_top_iff_riemannR`, `riemannPhi_pVariation_dichotomy`, `riemannR_pVariation_dichotomy`, `criticalPVariationConjecture_iff_riemannR`, `dimH_riemannR_image_Icc_le_one`, `riemannPhi_and_riemannR_concrete_samples` |
| Statement discrepancies and formalization notes | `## Formalization Notes` | 4 documented discrepancies with Lean counterexamples and adjusted formulations |

---
