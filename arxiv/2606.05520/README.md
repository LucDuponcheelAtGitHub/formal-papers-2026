# Cohomology of Trivial Linear Cycle Sets (`arXiv:2606.05520v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Cohomology of Trivial Linear Cycle Sets* (`arXiv:2606.05520v1`,
2026-06-03) inside `namespace Papers.arxiv_2606_05520`.

All definitions, lemmas, propositions, theorems, remarks, and repaired statements in
`cohomology_of_trivial_linear_cycle_sets_03_06_2026.tex`
are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with zero megatheorems and zero conjecture or preprint axioms. Minor compiled statement
discrepancies discovered during formalization are paired with genuine-carrier counterexamples,
sharp repairs, and full downstream proofs under [Formalization Notes](#formalization-notes) below.

## Source & Attribution

- **Title**: *Cohomology of Trivial Linear Cycle Sets*
- **Author(s)**: Jorge Guccione, Juan José Guccione, Christian Valqui
- **Copyright**: Copyright © 2026 Jorge Guccione, Juan José Guccione, Christian Valqui (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.05520 (`arXiv:2606.05520`, version `arXiv:2606.05520v1`, `2026-06-03`); arXiv math.GR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Statement Repairs

- **Extension cohomology and cyclic reductions (Section 1)**: short exact sequences and
  equivalence of linear cycle set extensions, section-induced actions, factor systems, the
  normalized 2-cochain complex and bijection `h2EquivExt : H2 hAct ≃ ExtWithActions ...`, the
  cyclic endomorphism reduction `(A, B)`, the isomorphism `TBarEquiv`, shear equivalences
  `PhiABarEquiv` and `PhiBBarEquiv`, and the prime-power lifting-of-exponents and binomial
  divisibility lemmas (`lemma_para_ejemplos`, `remark_complemento_para_ejemplos`,
  `remark_valuacion_de_p_en_combinatorio`).
- **Prime-power cyclic extensions $H = \mathbb{Z}/p^\eta\mathbb{Z}$ by $I = \mathbb{Z}/p^r\mathbb{Z}$ (Section 2)**:
  - **Small-modulus regime (Subsection 2.1)**: $r \le \eta$ for odd $p$ and $r \le \min(2, \eta)$
    for $p = 2$. Proves Theorem 2.3 (`theorem_prop_4_10`), `h2ModelZpEquivSubsec21`, the underlying additive
    group structure `extCycleSet_addEquiv_subsec21`, the odd-$p$ socle (`mem_socle_subsec21_odd`),
    the sharply repaired odd-$p$ center (`mem_center_subsec21_odd`, adding the omitted condition
    $b h = 0$), the verbatim $\xi'$ remark on `paramSet21`, and the sharply repaired
    $p = 2, r \in \{1, 2\}$ socle and center classifications (`SmallModulusDyadicStructure.lean`).
  - **Large-modulus regime (Subsection 2.2)**: $\eta < r$ for odd $p$ and $(\eta, r) = (1, 2)$
    for $p = 2$. Proves all 11 complete-coset-representative cases of Theorem 2.15,
    all 8 cohomology group structure classifications of Theorem 2.19 (with sharp repairs replacing the false
    stated formulas in odd-$p$ $\eta \le q, q' > \beta$ and odd-$p$ $q < \eta, q' = \beta < q$),
    the underlying additive group remarks (Subsubsection 2.2.1), the odd-$p$ socle, the sharply
    repaired odd-$p$ center (adding $b h = 0$ and $r - \beta$ in $\xi'$), and the sharply repaired
    dyadic $(1, 2)$ center table (Subsubsection 2.2.2).
- **Statement discrepancies**: Eight compiled statement discrepancies (two cohomology group
  structure formulas, four dyadic socle/center table entries, and the omitted $b h = 0$ condition
  in both odd-$p$ center propositions and their remarks) are refuted on genuine carriers under all
  standing parameter-set hypotheses and repaired in full; see
  [Formalization Notes](#formalization-notes).

## Shared Mathematical Foundations

- `PaperLib/Algebra/LeftBrace/LinearCycleSet.lean`: canonical `LeftBrace.LinearCycleSet` and
  `LeftBrace.TrivialLinearCycleSet` carriers, morphisms/equivalences (`LinearCycleSetHom`,
  `LinearCycleSetEquiv`), Rump's equivalence with `LeftBrace`, ideals, `LinearCycleSet.socle`, and
  `LinearCycleSet.center`.
- `PaperLib/NumberTheory/Cyclotomic/PrimePowerMod.lean`: truncated $p$-adic valuation
  `ZMod.pVal` on `ZMod (p ^ r)`, rank-$\le 2$ finite abelian $p$-group classification, LTE
  prime-power root-of-unity equivalences, binomial $p$-adic divisibility `Nat.pow_sub_dvd_choose`,
  and Spivey's weighted hockey-stick identity `Nat.sum_mul_choose_eq_ring`.

## Module Map

| Module | Source Coverage | Key Declarations |
| :--- | :--- | :--- |
| [Papers/arxiv_2606_05520.lean](Papers/arxiv_2606_05520/) | Root export | Re-exports all 14 modules |
| [Extensions.lean](Papers/arxiv_2606_05520/Extensions.lean) | Sec. 1.1–1.3 | `IsShortExact`, `Extension`, `ExtWithActions`, `BuiltExtCarrier`, `IsAdmissibleAction`, `IsFactorSystem`, `builtExtension` |
| [Cohomology.lean](Papers/arxiv_2606_05520/Cohomology.lean) | Sec. 1.3–1.4 | `Extension.exists_builtExtension_equiv`, `Cochain1`, `Cochain2`, `Cocycle2`, `H2`, `h2EquivExt` |
| [EndomorphismReduction.lean](Papers/arxiv_2606_05520/EndomorphismReduction.lean) | Sec. 1.5, 1.5.1 | `IsCyclicEndPair`, `T1End`, `T2End`, `SEnd`, `PhiABarEquiv`, `PhiBBarEquiv`, `T1Zp`, `T2Zp`, `SZp`, `H2ModelZp`, `IsCompleteCosetRepSet` |
| [CyclicBridge.lean](Papers/arxiv_2606_05520/CyclicBridge.lean) | Sec. 1.5, Sec. 2 setup | `TBarEquiv`, `h2ModelZpEquivH2`, `h2ModelZpEquivExt`, `ExtCycleSet`, `extCycleSetEquivBuilt`, `mem_socle_extCycleSet_iff_one`, `mem_center_extCycleSet_iff` |
| [PrimePowerSetup.lean](Papers/arxiv_2606_05520/PrimePowerSetup.lean) | Sec. 1.6, Sec. 2 setup | `lemma_para_ejemplos`, `remark_valuacion_de_p_en_combinatorio`, `IsAdmissiblePrimePowerPair`, `betaParam`, `qParam`, `qPrimeParam`, `uParam21`, `uParam22`, `kappaUnit`, `remark_caso_eta_le_q`, `remark_caso_q_lt_eta` |
| [SmallModulusCohomology.lean](Papers/arxiv_2606_05520/SmallModulusCohomology.lean) | Subsec. 2.1 | `action_subsec21`, `fCocycle_subsec21`, `theorem_prop_4_10`, `h2ModelZpEquivSubsec21` |
| [SmallModulusStructure.lean](Papers/arxiv_2606_05520/SmallModulusStructure.lean) | Subsec. 2.1.1, 2.1.2 (odd $p$) | `extCycleSet_addEquiv_subsec21`, `mem_socle_subsec21_odd`, `mem_center_subsec21_odd`, `counterexample_center_subsec21_odd_unrepaired`, `mem_center_subsec21_odd_of_paramSet21_of_f₀_ne_zero_of_delta_eq_min` |
| [SmallModulusDyadicStructure.lean](Papers/arxiv_2606_05520/SmallModulusDyadicStructure.lean) | Subsec. 2.1.2 ($p = 2, r \le 2$) | `center_eq_socle_dyadic_r1`, `mem_socle_dyadic_r2_classification`, `mem_center_dyadic_r2_classification`, `counterexample_socle_dyadic_r2_3_1_0`, `counterexample_socle_dyadic_r2_2_3_2`, `counterexample_center_dyadic_r2_0_1_2` |
| [LargeModulusDyadic.lean](Papers/arxiv_2606_05520/LargeModulusDyadic.lean) | Subsec. 2.2 ($p = 2$, simplifications) | `action_subsec22_eq`, `fCocycle_subsec22_eq`, `prop_4_10_prime_dyadic_*`, `h2ModelZp_dyadic_*_equiv` |
| [LargeModulusGeEta.lean](Papers/arxiv_2606_05520/LargeModulusGeEta.lean) | Subsec. 2.2 (odd $p, \eta \le q$) | `prop_4_10_prime_ge_le`, `h2ModelZp_ge_le_equiv`, `prop_4_10_prime_ge_gt`, `h2ModelZp_ge_gt_equiv`, `h2ModelZp_ge_gt_paper_claim_false`, `h2ModelZp_ge_gt_counterexample` |
| [LargeModulusLtEta.lean](Papers/arxiv_2606_05520/LargeModulusLtEta.lean) | Subsec. 2.2 (odd $p, q < \eta$, 1–3) | `theorem_prop_4_10_prime_lt_eq`, `theorem_prop_4_10_prime_lt_lt`, `theorem_prop_4_10_prime_lt_q'_eq_β`, `h2ModelZp_lt_q'_eq_β_equiv`, `isEmpty_h2ModelZp_lt_q'_eq_β_paper_formula`, `counterexample_h2ModelZp_lt_q'_eq_β` |
| [LargeModulusLtEtaQBeta.lean](Papers/arxiv_2606_05520/LargeModulusLtEtaQBeta.lean) | Subsec. 2.2 (odd $p, q < \eta$, 4–5) | `theorem_prop_4_10_prime_lt_q_eq_β_le`, `h2ModelZp_lt_q_eq_β_le_*_equiv`, `theorem_prop_4_10_prime_lt_q_eq_β_gt`, `h2ModelZp_lt_q_eq_β_gt_*_equiv`, `witness_subcase4_lt_q_eq_β_le`, `witness_subcase5_lt_q_eq_β_gt` |
| [LargeModulusAdditive.lean](Papers/arxiv_2606_05520/LargeModulusAdditive.lean) | Subsec. 2.2.1 | `extCycleSet_dyadic_addEquiv_*`, `extCycleSet_subsec22_ge_addEquiv`, `extCycleSet_subsec22_lt_case1_addEquiv_*`, `extCycleSet_subsec22_lt_case2_addEquiv_*` |
| [LargeModulusStructure.lean](Papers/arxiv_2606_05520/LargeModulusStructure.lean) | Subsec. 2.2.2 | `mem_socle_subsec22_odd`, `mem_center_subsec22_odd`, `prop_centro_subsec22_odd_paper_claim_counterexample`, `counterexample_center_subsec22_odd_xi_prime_unrepaired`, `mem_socle_dyadic_cases`, `mem_center_dyadic_cases`, `dyadic_center_paper_errata_witnesses` |

## Formalization Notes

All eight compiled statement discrepancies below from
`cohomology_of_trivial_linear_cycle_sets_03_06_2026.tex` (`arXiv:2606.05520v1`, 2026-06-03) are
repairable: minor typographical entries, an algebraic omission of $b h = 0$ when evaluating
$(z + w_l) \cdot (y + w_h)$, and two exponent/divisor calculations in the Subsection 2.2 cohomology
group classification. For each item, the Lean formalization establishes the sharp repaired
statement, proves equivalence with the original formula on the parameter regime where it holds, and
commits a zero-`sorry` counterexample theorem under all standing parameter-set hypotheses and
standard Lean axioms in `namespace Papers.arxiv_2606_05520`.

1. **Small-modulus odd-prime center omission ($b h = 0$)** — Subsubsection 2.1.2, Proposition 2.9
   (`cohomology_of_trivial_linear_cycle_sets_03_06_2026.tex:801-806`, proof L810) and Remark 2.10
   (`cohomology_of_trivial_linear_cycle_sets_03_06_2026.tex:831-839`, `arXiv:2606.05520v1`).
   - *Note*: Line 810 evaluates $(z + w_l) \cdot (y + w_h)$ as $a^l y + f_{\mathfrak{f}_0}(l, h)
     + b a^l y h + w_h$ rather than $+ b a^l z h + w_h$. Setting $l = 0, z = 1$ therefore requires
     $b h = 0$ (equivalently $p^{r - \beta} \mid h$), not $b y h = 0$. Consequently, the condition
     $p^{r - \beta} \mid h$ is omitted from Proposition 2.9 and from Remark 2.10's general display
     (L833) and $\mathfrak{f}_0 = 0$ specialization (L835–839). When $u + 1 \le \beta$ the extra
     condition is redundant (`Papers.arxiv_2606_05520.mem_center_subsec21_odd_of_u_add_one_le_beta`),
     and when $\mathfrak{f}_0 \ne 0$ on Theorem 2.3's parameter set `paramSet21`
     the bound $\mathfrak{f}_0 < p^q$ forces $r - \beta < r - u_2$ whenever $\beta < u + 1$, so
     Remark 2.10's $\xi' = \max(r - u - 1, r - u_2)$ formula at L843–847 holds verbatim on `paramSet21`
     (`Papers.arxiv_2606_05520.mem_center_subsec21_odd_of_paramSet21_of_f₀_ne_zero_of_delta_eq_min`,
     `Papers.arxiv_2606_05520.natCard_center_subsec21_odd_of_paramSet21_of_f₀_ne_zero_of_delta_eq_min`).
     When $\beta < u + 1$ and $\mathfrak{f}_0 = 0$, the omission is essential on `paramSet21`.
   - *Sharp repair & counterexample*: `Papers.arxiv_2606_05520.mem_center_subsec21_odd`,
     `Papers.arxiv_2606_05520.mem_center_subsec21_odd_iff_max`,
     `Papers.arxiv_2606_05520.mem_center_subsec21_odd_of_f₀_eq_zero`,
     `Papers.arxiv_2606_05520.natCard_center_subsec21_odd_of_f₀_eq_zero`,
     `Papers.arxiv_2606_05520.mem_center_subsec21_odd_of_f₀_ne_zero_of_delta_eq_min`,
     `Papers.arxiv_2606_05520.natCard_center_subsec21_odd_of_f₀_ne_zero_of_delta_eq_min`,
     `Papers.arxiv_2606_05520.mem_center_subsec21_odd_of_f₀_ne_zero`; counterexample on
     `paramSet21 3 2 1 3` at $(p, \eta, r, a, b, \gamma, \mathfrak{f}_0) = (3, 2, 2, 1, 3, 0, 0)$
     (element $0 + w_1 \notin \mathcal{Z}(E)$ and true $|\mathcal{Z}(E)| = 3^2 \ne 3^3$) in
     `Papers.arxiv_2606_05520.counterexample_center_subsec21_odd_unrepaired`.

2. **Small-modulus dyadic ($p = 2, r = 2$) socle entry for $(\mathfrak{f}_0, a, b) = (3, 1, 0)$** —
   Subsubsection 2.1.2, Remark 2.11, eq. (2.16)
   (`cohomology_of_trivial_linear_cycle_sets_03_06_2026.tex:915`, `arXiv:2606.05520v1`).
   - *Note*: The displayed table lists $\{y + w_h : 2 \mid h\}$, whereas $3 h = 0$ in $\mathbb{Z}_4$
     requires $4 \mid h$.
   - *Sharp repair & counterexample*: `Papers.arxiv_2606_05520.mem_socle_dyadic_r2_3_1_0`,
     `Papers.arxiv_2606_05520.mem_socle_dyadic_r2_classification`; counterexample on
     `paramSet21 2 2 1 0` at $\eta = 2, \gamma = 0$ (element $0 + w_2$) in
     `Papers.arxiv_2606_05520.counterexample_socle_dyadic_r2_3_1_0`.

3. **Small-modulus dyadic ($p = 2, r = 2$) socle entry for $(\mathfrak{f}_0, a, b) = (2, 3, 2)$** —
   Subsubsection 2.1.2, Remark 2.11, eq. (2.16)
   (`cohomology_of_trivial_linear_cycle_sets_03_06_2026.tex:915`, `arXiv:2606.05520v1`).
   - *Note*: The displayed table lists $\{y + w_h : 2 \mid y\}$, whereas $a = 3$ forces $a^h = 1$,
     i.e. $2 \mid h$, in addition to $2 \mid y$.
   - *Sharp repair & counterexample*: `Papers.arxiv_2606_05520.mem_socle_dyadic_r2_2_3_2`,
     `Papers.arxiv_2606_05520.mem_socle_dyadic_r2_classification`; counterexample on
     `paramSet21 2 2 3 2` at $\eta = 2, \gamma = 0$ (element $0 + w_1$) in
     `Papers.arxiv_2606_05520.counterexample_socle_dyadic_r2_2_3_2`.

4. **Small-modulus dyadic ($p = 2, r = 2$) center entry for $(\mathfrak{f}_0, a, b) = (0, 1, 2)$** —
   Subsubsection 2.1.2, Remark 2.11, center display
   (`cohomology_of_trivial_linear_cycle_sets_03_06_2026.tex:923`, `arXiv:2606.05520v1`).
   - *Note*: The displayed table lists $\{y + w_h : 2 \mid y\}$, whereas $b h = 2 h = 0$ in
     $\mathbb{Z}_4$ requires $2 \mid h$ in addition to $2 \mid y$.
   - *Sharp repair & counterexample*: `Papers.arxiv_2606_05520.mem_center_dyadic_r2_0_1_2`,
     `Papers.arxiv_2606_05520.mem_center_dyadic_r2_classification`; counterexample on
     `paramSet21 2 2 1 2` at $\eta = 2, \gamma = 0$ (element $0 + w_1$) in
     `Papers.arxiv_2606_05520.counterexample_center_dyadic_r2_0_1_2`.

5. **Large-modulus odd-prime $\eta \le q, q' > \beta$ cohomology group structure** —
   Subsection 2.2, Theorem 2.19, First Case
   (`cohomology_of_trivial_linear_cycle_sets_03_06_2026.tex:1565-1568`, proof L1594–1605,
   `arXiv:2606.05520v1`).
   - *Note*: The stated formula $H^2_{\blackdiamond, \Yleft}(H, I) \simeq
     \mathbb{Z}_{p^\eta} \oplus \mathbb{Z}_{p^{\eta + q' - r}}$ (and non-cyclicity claim) arises
     from dropping the term $-p^{r - q' + \beta - \eta} k' x'$ when checking $p^r \mid p^j y$ at
     L1602; since $q' > \beta$, the exponent is $p^{q' + \eta - \beta} > p^\eta$ and $H^2$ can be
     cyclic.
   - *Sharp repair & refutation*: True isomorphism
     $H^2_{\blackdiamond, \Yleft}(H, I) \simeq
     \mathbb{Z}_{p^{q' + \eta - \beta}} \oplus \mathbb{Z}_{p^{\eta + \beta - r}}$ in
     `Papers.arxiv_2606_05520.h2ModelZp_ge_gt_equiv`,
     `Papers.arxiv_2606_05520.exponent_h2ModelZp_ge_gt`,
     `Papers.arxiv_2606_05520.natCard_h2ModelZp_ge_gt`; universal refutation in
     `Papers.arxiv_2606_05520.h2ModelZp_ge_gt_paper_claim_false`; concrete cyclic counterexample
     at $(p, \eta, r, a, b) = (3, 1, 2, 4, 3)$ where
     $H^2(\mathbb{Z}_3, \mathbb{Z}_9) \simeq \mathbb{Z}_9 \not\simeq \mathbb{Z}_3 \oplus \mathbb{Z}_3$
     in `Papers.arxiv_2606_05520.h2ModelZp_ge_gt_counterexample`.

6. **Large-modulus odd-prime $q < \eta, q' = \beta < q$ cohomology group structure** —
   Subsection 2.2, Theorem 2.19, Second Case
   (`cohomology_of_trivial_linear_cycle_sets_03_06_2026.tex:1570-1573`, proof L1609–1633,
   `arXiv:2606.05520v1`).
   - *Note*: The stated formula
     $\mathbb{Z}_{p^{\max(\beta, q - r + \eta)}} \oplus
     \mathbb{Z}_{p^{\beta + q - r + \eta - \max(\beta, q - r + \eta)}}$ stems from factoring
     $p^{r - \beta}$ out of $p^{r - \beta} z_1 - p^{r - q} \kappa z_2$ at L1611 despite
     $r - q < r - \beta$, underestimating the true order $p^q$.
   - *Sharp repair & refutation*: True isomorphism
     $H^2_{\blackdiamond, \Yleft}(H, I) \simeq
     \mathbb{Z}_{p^q} \oplus \mathbb{Z}_{p^{\beta + \eta - r}}$ in
     `Papers.arxiv_2606_05520.h2ModelZp_lt_q'_eq_β_equiv`; universal refutation in
     `Papers.arxiv_2606_05520.isEmpty_h2ModelZp_lt_q'_eq_β_paper_formula`; concrete counterexample
     at $(p, \eta, r, a, b) = (3, 5, 6, 55, 27)$ where
     $H^2(\mathbb{Z}_{3^5}, \mathbb{Z}_{3^6}) \simeq \mathbb{Z}_{3^4} \oplus \mathbb{Z}_{3^2}
     \not\simeq \mathbb{Z}_{3^3} \oplus \mathbb{Z}_{3^3}$ in
     `Papers.arxiv_2606_05520.counterexample_h2ModelZp_lt_q'_eq_β`.

7. **Large-modulus odd-prime center omission ($b h = 0$)** — Subsubsection 2.2.2, Proposition 2.26
   (`cohomology_of_trivial_linear_cycle_sets_03_06_2026.tex:1891-1896`) and Remark 2.27
   (`cohomology_of_trivial_linear_cycle_sets_03_06_2026.tex:1932-1949`, `arXiv:2606.05520v1`).
   - *Note*: Analogously to Item 1, $b h = 0$ ($p^{r - \beta} \mid h$) is omitted from
     Proposition 2.26 and from $\xi' = \max(\eta - u, r - u_2)$ in Remark 2.27. When
     $r - \eta + u \le \beta$ the condition is redundant
     (`Papers.arxiv_2606_05520.mem_center_subsec22_odd_of_le_beta`),
     whereas when $\beta < r - \eta + u$ it is essential on Theorem 2.15's own
     parameter set `paramSet22_ge_le` both for $\mathfrak{f}_0 = 0$ (L1936–1940) and for
     $\mathfrak{f}_0 \ne 0$ (L1944–1948, since $p^{r - \eta} z_2$ can have $u_2 > \beta$ when
     $\eta \le q$).
   - *Sharp repair & counterexamples*: `Papers.arxiv_2606_05520.mem_center_subsec22_odd`,
     `Papers.arxiv_2606_05520.mem_center_subsec22_odd_iff_max`,
     `Papers.arxiv_2606_05520.mem_center_subsec22_odd_ne_zero`,
     `Papers.arxiv_2606_05520.mem_center_subsec22_odd_ne_zero_of_delta_eq_min`,
     `Papers.arxiv_2606_05520.natCard_center_subsec22_odd_ne_zero_of_delta_eq_min`;
     counterexample on `paramSet22_ge_le 3 1 2 1 3` to Proposition 2.26 and the $\mathfrak{f}_0 = 0$
     specialization of Remark 2.27 at $(p, \eta, r, a, b, \gamma, \mathfrak{f}_0) = (3, 1, 2, 1, 3, 0, 0)$ (element
     $0 + w_1 \notin \mathcal{Z}(E)$, true $|\mathcal{Z}(E)| = 3^1 \ne 3^2$) in
     `Papers.arxiv_2606_05520.prop_centro_subsec22_odd_paper_claim_counterexample`;
     counterexample on `paramSet22_ge_le 3 2 4 1 9` to the $\xi'$ remark at
     $(p, \eta, r, a, b, \gamma, \mathfrak{f}_0) = (3, 2, 4, 1, 9, 0, 27)$ (element
     $0 + w_3 \notin \mathcal{Z}(E)$, true $|\mathcal{Z}(E)| = 3^2 \ne 3^3$) in
     `Papers.arxiv_2606_05520.counterexample_center_subsec22_odd_xi_prime_unrepaired`.

8. **Large-modulus dyadic ($p = 2, \eta = 1, r = 2$) center table parameter typo ($a = 2$) and
   omitted $h = 0$ condition** — Subsubsection 2.2.2, Remark 2.28, center display
   (`cohomology_of_trivial_linear_cycle_sets_03_06_2026.tex:2002`, `arXiv:2606.05520v1`).
   - *Note*: Branch 3 writes $a = 2 \in \mathbb{Z}_4$, which is never admissible ($2^2 = 0 \ne 1$);
     the intended parameter is $a = 3$. Branch 4 writes $\{y + w_h : 2 \mid y\}$ for
     $(\mathfrak{f}_0, a, b) = (0, 1, 2)$, whereas $b h = 2 h = 0$ in $\mathbb{Z}_4$ also forces
     $h = 0 \in \mathbb{Z}_2$ (giving cardinality $2$, not $4$).
   - *Sharp repair & witnesses*: `Papers.arxiv_2606_05520.mem_center_dyadic_iff`,
     `Papers.arxiv_2606_05520.mem_center_dyadic_cases`, and combined witness
     `Papers.arxiv_2606_05520.dyadic_center_paper_errata_witnesses`.
