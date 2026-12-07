# Prime and Touchard Congruences of Mixed-Type Bell Numbers (`arXiv:2608.30097v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All entries below apply to compiled LaTeX in `Mixed_bellModularv1.tex` (`arXiv:2608.30097v1`). Each entry documents a statement discrepancy in the preprint together with a formal Lean 4 counterexample and a proved adjusted formulation under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2608_30097`.

1. **Table 2 (`Mixed_bellModularv1.tex:156-175`) — `(n, k) = (0, 0)` boundary entry**:
   - **Preprint statement**: Table 2 lists the `(0, 0)` entry of $\mathcal{MB}_{n,k}$ as `1`.
   - **Discrepancy & counterexample**: By Definition 1.2 (`Mixed_bellModularv1.tex:78-82`, $m \ge 1$) and the EGF $\Phi_0(x) = (e^x - 1)^0 (e^{e^x-1} - 1) = e^{e^x-1} - 1$, $\mathcal{MB}_{0,0} = 0$, whereas the extended count including $m = 0$ is $\widehat{\mathcal{MB}}_{0,0} = 1$. Moreover, Theorem 2.1(2) at `n = 0, k = 1` (`Mixed_bellModularv1.tex:117`) requires $\mathcal{MB}_{0,0} = 0$.
   - **Lean formalization**: `Papers.arxiv_2608_30097.mixedBellOrder_zero_zero_ne_ext` (`Defs.lean`) proves `mixedBellOrder 0 0 = 0`, `extMixedBellOrder 0 0 = 1`, and `mixedBellOrder 0 0 ≠ extMixedBellOrder 0 0`; `Papers.arxiv_2608_30097.mixedBellOrder_succ` (`GeneratingFunctions.lean`) verifies Theorem 2.1(2) for all `n, k`.

2. **Theorem 3.3(4) (Eq. (43), `Mixed_bellModularv1.tex:531-535`) — duplicate `k!` factor**:
   - **Preprint statement**: Defines $\mathcal{MF}_{n,m}(x) = \sum_{k \ge 0} k!\, x^k \mathcal{S}(n; (m, 1^k))$ and states its EGF is $\frac{E(z)^m}{m!(1 - x E(z))}$.
   - **Discrepancy & counterexample**: The mixed Stirling number $\mathcal{S}(n; (m, 1^k)) = k!\binom{m+k}{k}\genfrac{\{}{\}}{0pt}{}{n}{m+k}$ already incorporates the $k!$ labeling factor (`Mixed_bellModularv1.tex:507`). Multiplying again by $k!$ produces $(k!)^2$ weights; at `m = 1, n = 3, x = 1`, the literal formula gives `19`, whereas $[z^3/3!] \frac{E(z)}{1 - E(z)} = \mathcal{MF}_{3,1} = 13$.
   - **Lean formalization & repair**: `Papers.arxiv_2608_30097.mixedFubiniPaperPoly_one_three_one_ne` (`GeneratingFunctions.lean`) proves `19 ≠ 13` and provides a counterexample to the literal EGF identity; `Papers.arxiv_2608_30097.powerSeries_mixedFubiniPoly_mul` and `Papers.arxiv_2608_30097.powerSeries_one_sub_mul_mixedFubiniPoly` prove the amended identity without the extra $k!$.

3. **Theorem 3.2(2) (Eqs. (22)–(23), `Mixed_bellModularv1.tex:380-389`)**:
   - **Preprint statement**: States $\mathcal{MB}_{n,k} = \left.\frac{d^k}{dy^k}T_n(y)\right|_{y=1} = \sum_{j=0}^{k}(-1)^{k-j}\binom{k}{j}T_n(j)$ and equates this to the double series $\sum_{j=0}^{k}(-1)^{k-j}\binom{k}{j} e^{-j} \sum_{r=0}^{\infty} \frac{r^n j^r}{r!}$.
   - **Discrepancy & counterexamples**: Both equalities fail in general. First, $\left.\frac{d^k}{dy^k} T_n(y)\right|_{y=1} = \widehat{\mathcal{MB}}_{n,k} = \mathcal{MB}_{n,k} + k!\genfrac{\{}{\}}{0pt}{}{n}{k}$; at `n = 1, k = 1`, $\mathcal{MB}_{1,1} = 0 \ne 1 = T_1'(1)$. Second, the derivative at $y = 1$ does not equal the forward difference $\Delta^k T_n(0)$ (proof line 440 conflates $\frac{d^k}{dy^k} P(1)$ with $\Delta^k P(0)$); at `n = 2, k = 1`, $T_2'(1) = 3 \ne 2 = \Delta^1 T_2(0)$, and at `n = 4, k = 2` all three quantities are distinct: $\mathcal{MB}_{4,2} = 48$, $T_4''(1) = 62$, and $\Delta^2 T_4(0) = 64$.
   - **Lean formalization & repairs**: `Papers.arxiv_2608_30097.mixedBellOrder_eq_iterate_derivative_false_one_one`, `Papers.arxiv_2608_30097.iterate_derivative_touchardPoly_eq_forwardDiff_false_two_one`, and `Papers.arxiv_2608_30097.mixedBellOrder_dobinski_double_false` (`DobinskiPoisson.lean`) disprove all literal equalities; `Papers.arxiv_2608_30097.extMixedBellOrder_eq_iterate_derivative_touchardPoly` and `Papers.arxiv_2608_30097.mixedBellOrder_eq_iterate_derivative_sub` repair the derivative identity, while `Papers.arxiv_2608_30097.forwardDiff_touchardBellPoly_eq_sum_stirlingSecond` and `Papers.arxiv_2608_30097.forwardDiff_touchardBellPoly_eq_dobinski` establish $\Delta^k T_n(0) = \sum_{m=0}^{n} k!\genfrac{\{}{\}}{0pt}{}{m}{k}\genfrac{\{}{\}}{0pt}{}{n}{m}$ and its Dobiński double-series form.

4. **Theorem 3.2(3) (Eq. (24), `Mixed_bellModularv1.tex:391-396`)**:
   - **Preprint statement**: States $\mathcal{TB}_n = \frac{1}{e}\sum_{r=0}^{\infty}\frac{r^n}{r!}(2^r-1) = \mathbb{E}[X^n(2^X-1)]$ for $X \sim \mathrm{Poisson}(1)$.
   - **Discrepancy & counterexamples**: The EGF of $\mathbb{E}[X^n(2^X-1)]$ is $e^{2e^x - 1} - e^{e^x - 1} = e^{e^x - 1}(e^{e^x} - 1)$ (rather than $(e^{e^x-1}-1)\frac{e^x-1}{2-e^x}$; note also that the preprint's proof at line 460 mis-factors $e^{2e^x - 1} - e^{e^x - 1}$ as $e^{e^x - 1}(e^{e^x - 1} - 1)$), so the series evaluates to $e\,\mathcal{GB}_n^{(2)} - B_n \ne \mathcal{TB}_n$ (strictly larger already at `n = 0, 1, 2`: `0 < e - 1`, `0 < 2e - 1`, `2 < 6e - 2`).
   - **Lean formalization & repair**: `Papers.arxiv_2608_30097.integral_pow_mul_two_pow_sub_one_poissonMeasure` and `Papers.arxiv_2608_30097.totalMixedBell_poisson_rhs_ne` (`DobinskiPoisson.lean`) prove the exact RHS evaluation and disproofs at `n = 0, 1, 2`; `Papers.arxiv_2608_30097.totalMixedBell_eq_integral_poisson_prod_geometric` establishes the sharp probabilistic representation $\mathcal{TB}_n = \mathbb{E}[(X + Y)^n - X^n - Y^n]$ ($n \ge 1$) for independent $X \sim \mathrm{Poisson}(1)$ and $Y \sim \mathrm{Geometric}(1/2)$.

5. **Theorem 3.1(2) (`Mixed_bellModularv1.tex:360`) — extraneous `1 / k!` factor**:
   - **Preprint statement**: States $\mathcal{MB}_{n,k} \sim \frac{1}{k!}(n / W(n))^k B_n$ for fixed $k \ge 1$.
   - **Discrepancy & counterexamples**: Proof line 367 uses $\mathbb{E}[\binom{J_n}{k}] = D(n,k)/B_n \sim \frac{1}{k!}(n/W(n))^k$, overlooking the factor $k!$ in $\mathcal{MB}_{n,k} = k!(D(n,k) - \genfrac{\{}{\}}{0pt}{}{n}{k})$. Since $k!\genfrac{\{}{\}}{0pt}{}{n}{k} \le k^n = o(B_n)$, $\mathcal{MB}_{n,k} \sim (n/W(n))^k B_n$, so the ratio of $\mathcal{MB}_{n,k}$ to the preprint's formula tends to $k! \neq 1$ for every $k \ge 2$.
   - **Lean formalization & repairs**: `Papers.arxiv_2608_30097.mixedBellOrder_asymptotic_literal_false` (and `mixedBellOrder_asymptotic_literal_false_two`) (`Asymptotics.lean`) disproves the $1 / k!$ formula for all $k \ge 2$; `Papers.arxiv_2608_30097.mixedBellOrder_isEquivalent` proves the sharp asymptotic $\mathcal{MB}_{n,k} \sim (n/W(n))^k B_n$, alongside `Papers.arxiv_2608_30097.distinguishedPartitionCount_isEquivalent` ($D(n,k) \sim \frac{1}{k!}(n/W(n))^k B_n$).

6. **Theorem 3.4(4) (`Mixed_bellModularv1.tex:559`) — missing `m < p` hypothesis**:
   - **Preprint statement**: States $\mathcal{MF}_{n+p, m} \equiv \mathcal{MF}_{n+1, m} \pmod p$ for every odd prime $p$ and all $m \ge 0, n \ge 0$.
   - **Discrepancy & counterexamples**: The EGF $\frac{(e^x-1)^m}{m!(2-e^x)}$ has $m!$ in the denominator, which is not a $p$-adic unit when $m \ge p$. For every prime $p$, at `m = p, n = 0` one has $\mathcal{MF}_{p, p} = 1 \not\equiv 0 = \mathcal{MF}_{1, p} \pmod p$; it also fails for $n \ge m$, e.g. at `p = 3, m = 3, n = 3` where $\mathcal{MF}_{6,3} = 770 \equiv 2 \not\equiv 1 \equiv 10 = \mathcal{MF}_{4,3} \pmod 3$.
   - **Lean formalization & repair**: `Papers.arxiv_2608_30097.mixedFubini_add_prime_false_of_odd` and `Papers.arxiv_2608_30097.mixedFubini_add_prime_counterexamples` (`Congruences.lean`) establish the counterexamples; `Papers.arxiv_2608_30097.mixedFubini_add_prime_modEq` proves the adjusted formulation $\mathcal{MF}_{n+p, m} \equiv \mathcal{MF}_{n+1, m} \pmod p$ for **all** primes $p$ (including $p = 2$) under the sharp condition `m < p`.

7. **Theorem 3.6(2)–(4) (`Mixed_bellModularv1.tex:605-608`)**:
   - **Preprint statements & discrepancies** (for prime $p \ge 5$, $1 \le k, r \le p - 1$):
     - **Part (2)**: Writes $\widehat{\mathcal{MB}}_{p,k} \equiv k![\genfrac{\{}{\}}{0pt}{}{p}{k} + p\sum_{j=k}^{p-1}\genfrac{\{}{\}}{0pt}{}{j}{k}\Lambda_j] \pmod{p^2}$, writing $\genfrac{\{}{\}}{0pt}{}{j}{k}$ instead of $\binom{j}{k}$ and omitting the $j = p$ boundary term $k!\binom{p}{k}$; at `p = 5, k = 2`, $\widehat{\mathcal{MB}}_{5,2} = 320 \equiv 20 \not\equiv 0 \equiv 350 \pmod{25}$.
     - **Part (3)**: Redefines $W_j$ parenthetically on line 606 as $\sum_{k=1}^j \genfrac{\{}{\}}{0pt}{}{j}{k} k! = \mathcal{F}_j$ instead of the Section 2.1 weight $\sum_{k=1}^{j-1}\binom{j}{k} k!$ (`Mixed_bellModularv1.tex:204`). With $\mathcal{F}_j$, at `p = 5` the RHS gives `1100 ≡ 0 ≢ 10 ≡ 860 = TB_5 (mod 25)`; with the true Section 2.1 weight `tbWeight j`, the congruence holds for all primes $p$.
     - **Part (4)**: Writes $\mathcal{MF}_{p,r} \equiv \genfrac{\{}{\}}{0pt}{}{p}{r} + p\sum_{j=r}^{p-1} \frac{j!}{r!(j-r)!}\Lambda_j \pmod{p^2}$, using $\binom{j}{r}$ instead of $\frac{j!}{r!} = \binom{j}{r}(j-r)!$ and omitting the $j = p$ boundary term $\frac{p!}{r!}$; at `p = 5, r = 2`, $\mathcal{MF}_{5,2} = 270 \equiv 20 \not\equiv 15 \equiv 165 \pmod{25}$.
   - **Lean formalization & repairs**: `Papers.arxiv_2608_30097.mixed_p2_order_false`, `Papers.arxiv_2608_30097.totalMixedBell_prime_sq_orderedBell_false`, and `Papers.arxiv_2608_30097.mixedFubini_prime_sq_false` (`Congruences.lean`) prove all three counterexamples; `extMixedBellOrder_prime_sq_modEq`, `mixedBellOrder_prime_sq_modEq`, `totalMixedBell_prime_sq_modEq`, and `mixedFubini_prime_sq_modEq` prove the exact integer identities and modulo-$p^2$ repairs.

8. **Table 5 (`Mixed_bellModularv1.tex:710-728`) — Section 4 summary table misprints**:
   - **Preprint statement**: Summarizes $\mathcal{S}(n;(1^k)) = \genfrac{\{}{\}}{0pt}{}{n}{k}$ (row 2), $\mathcal{MB}_{n,1} + 1 = B_{n+1} - B_n$ (row 4), and $\mathcal{TB}_n = \sum_{r=2}^n \binom{n}{r} r! \sum_{j=1}^{r-1} \frac{1}{j!}$ (row 6).
   - **Discrepancies & counterexamples**: Row 2 omits the $k!$ labeling factor in $\mathcal{S}(n;(0, 1^k)) = k!\genfrac{\{}{\}}{0pt}{}{n}{k}$ (`Mixed_bellModularv1.tex:68`), failing at `n = 2, k = 2` (`2 ≠ 1`); row 4 requires `n ≥ 1` (`1 ≠ 0` at `n = 0`); and row 6 prints $\binom{n}{r}$ in place of $\genfrac{\{}{\}}{0pt}{}{n}{r}$ from Eq. (8) (`Mixed_bellModularv1.tex:201-204`), giving `88 ≠ 108` at `n = 4`.
   - **Lean formalization & repairs**: `Papers.arxiv_2608_30097.tableFT_summary_discrepancies` (`Defs.lean`) proves all three finite counterexamples; `mixedStirlingSecond_zero_middle`, `mixedBellOrder_one_right` (`n ≥ 1`), and `totalMixedBell_eq_sum_stirlingSecond_mul_tbWeight` + `tbWeight_eq_sum_inv_factorial` prove the amended identities.

## Source & Attribution

- **Title**: *Prime and Touchard Congruences of Mixed-Type Bell Numbers*
- **Author(s)**: Daniel Yaqubi, Madjid Mirzavaziri
- **Copyright**: Copyright © 2026 Daniel Yaqubi, Madjid Mirzavaziri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.30097 (`arXiv:2608.30097`, formalized from `arXiv:2608.30097v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

This repository provides a complete, `sorry`-free Lean 4 formalization of `Mixed_bellModularv1.tex` (`arXiv:2608.30097v1`) strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with all paper-specific declarations placed inside `namespace Papers.arxiv_2608_30097`. All results build on canonical shared definitions from Mathlib, TauCeti, and PaperLib (`Nat.stirlingSecond`, `Nat.signedStirlingFirst`, `Nat.bell`, `Finpartition`, `Combinatorics.touchardBellPoly`, `Polynomial.touchardPoly`, `Nat.orderedBell`, `fubiniPoly`, `PowerSeries.stirlingSecondPow`, `Real.lambertW`, `PowerSeries.isEquivalent_coeff_seq_of_exp_analytic`, `PowerSeries.isEquivalent_of_eq_choose_mul_inv_pow_add_coeff_complex`, `ProbabilityTheory.poissonMeasure`, and `ProbabilityTheory.geometricMeasure`).

All statement discrepancies discovered during formalization are proved false in Lean 4 on their exact literal statements and paired with proved adjusted formulations (details in `## Formalization Notes`):
- Table 2 `(0, 0)` boundary entry (`mixedBellOrder_zero_zero_ne_ext`);
- Theorem 3.3(4) (Eq. (43), `mixedFubiniPaperPoly_one_three_one_ne` and `powerSeries_one_sub_mul_mixedFubiniPoly`);
- Theorem 3.2(2) (Eqs. (22)–(23): `mixedBellOrder_eq_iterate_derivative_false_one_one`, `iterate_derivative_touchardPoly_eq_forwardDiff_false_two_one`, `mixedBellOrder_dobinski_double_false`, repaired by `extMixedBellOrder_eq_iterate_derivative_touchardPoly` and `forwardDiff_touchardBellPoly_eq_dobinski`);
- Theorem 3.2(3) (Eq. (24): `integral_pow_mul_two_pow_sub_one_poissonMeasure`, `totalMixedBell_poisson_rhs_ne`, repaired on the independent product measure by `totalMixedBell_eq_integral_poisson_prod_geometric`);
- Theorem 3.1(2) (`mixedBellOrder_asymptotic_literal_false`, repaired by `mixedBellOrder_isEquivalent` and `distinguishedPartitionCount_isEquivalent`);
- Theorem 3.4(4) (`mixedFubini_add_prime_false_of_odd`, `mixedFubini_add_prime_counterexamples`, repaired for `m < p` by `mixedFubini_add_prime_modEq`);
- Theorem 3.6(2)–(4) (`mixed_p2_order_false`, `totalMixedBell_prime_sq_orderedBell_false`, `mixedFubini_prime_sq_false`, repaired by `extMixedBellOrder_prime_sq_modEq`, `mixedBellOrder_prime_sq_modEq`, `totalMixedBell_prime_sq_modEq`, and `mixedFubini_prime_sq_modEq`);
- Section 4 summary table (Table 5: `tableFT_summary_discrepancies`, alongside the exact amended identities `mixedStirlingSecond_zero_middle`, `mixedBellOrder_one_right`, and `totalMixedBell_eq_sum_stirlingSecond_mul_tbWeight`).

Note: Section 4 of the preprint (`Conclusions and Further Directions`) contains expository prose open research directions and summary Table 5; all concrete identities and summary misprints in Table 5 are accounted for across `Defs.lean`, `GeneratingFunctions.lean`, and `Congruences.lean`.

## Module Map

| Module | File | Contents |
|:--- |:--- |:--- |
| Root umbrella | [Papers/arxiv_2608_30097.lean](Papers/arxiv_2608_30097/) | Re-exports all 5 submodules under `Papers.arxiv_2608_30097`. |
| Core definitions & combinatorics | [Defs.lean](Papers/arxiv_2608_30097/Defs.lean) | `mixedStirlingVec`, `mixedStirlingSecond`, `generalMixedBell`, `distinguishedPartitionCount`, `mixedBellOrder`, `extMixedBellOrder`, `tbWeight`, `totalMixedBell`, `mixedFubini`, `totalMixedFubini`, `Finpartition` counting theorems, initial-value checks for Tables 1–4, and `tableFT_summary_discrepancies`. |
| Generating functions & recurrences | [GeneratingFunctions.lean](Papers/arxiv_2608_30097/GeneratingFunctions.lean) | Formal `PowerSeries` and real/complex `HasSum` EGFs, Section 2 binomial convolutions & recurrences (Theorem 2.1, Theorem 2.3, Theorem 2.4, Corollaries 2.5, 2.6, 2.8, and 2.10, Eq. (19), Remark 2.9), and Theorem 3.3(1)–(4) with counterexample and repair for Part (4). |
| Dobiński & Poisson representations | [DobinskiPoisson.lean](Papers/arxiv_2608_30097/DobinskiPoisson.lean) | Unified Dobiński theorem (Theorem 3.2): Touchard Dobiński series, `Poisson(k)` and `Geometric(1/2)` moment integrals, mixed Fubini double-series, and counterexamples/repairs for Parts (2) and (3). |
| Asymptotic analysis | [Asymptotics.lean](Papers/arxiv_2608_30097/Asymptotics.lean) | Theorem 3.1: Hayman saddle-point asymptotic for $\mathcal{GB}_n^{(k)}$, Bell-shift ratios via Lambert $W$, counterexample and adjusted formulations for $\mathcal{MB}_{n,k}$ & $D(n,k)$, and $\log 2$ pole transfer for $\mathcal{F}_n$, $\mathcal{TB}_n$, and $\mathcal{MF}_{n,m}$. |
| Prime & prime-square congruences | [Congruences.lean](Papers/arxiv_2608_30097/Congruences.lean) | Foundational Stirling congruences, Theorem 3.4(1)–(4) (with counterexample and `m < p` repair for Part (4)), Theorem 3.5(1)–(4), Fermat-quotient $\pmod{p^2}$ identities in Theorem 3.6(1)–(4) (with counterexamples and repairs for Parts (2)–(4)), Lemma 3.7, and Theorem 3.8 (`mixedStirlingSecond_p2_lifting`, `m + k < p`) with sharpness witnesses. |
