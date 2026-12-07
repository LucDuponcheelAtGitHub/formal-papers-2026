# Formalization of `arXiv:2602.07727`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record the three discrepancies identified while formalizing Gennady Bachman, *On Heights and Diameters of Ternary Cyclotomic and Inclusion-Exclusion Polynomials* (`arXiv:2602.07727`, `main.tex`), together with the corresponding compiling Lean counterexamples in [`Errata.lean`](Papers/arxiv_2602_07727/Errata.lean) and repaired formal theorems.

### 1. Lemma 12 `(4.12)`: Omitted Lower Bound $r > \max(p, q)$

- **Source location**: `main.tex:411-415` (`arXiv:2602.07727`, Section 4, Lemma 12).
- **Note**: In Section 2 (`main.tex:124`), $p, q, r \ge 3$ are unordered pairwise coprime integers. While equation `(4.11)` explicitly states $r > \max(p, q)$, equation `(4.12)` states that if $r' \equiv -r \pmod{pq}$ and $r' > p, q$, then $\mathcal{A}_{\{p,q,r'\}} = -\mathcal{A}_{\{p,q,r\}}$, omitting the symmetric condition $r > \max(p, q)$ on $r$ (compare Kaplan's assumption $r, r' > pq$ noted at `main.tex:417`).
- **Counterexample**: Take $(p, q, r, r') = (3, 11, 4, 29)$. All standing assumptions hold ($p, q, r, r' \ge 3$ are pairwise coprime), $r' = 29 > 11 = \max(p, q)$, and $29 \equiv -4 \pmod{33}$. However, $Q_{\{3,11,4\}} = Q_{\{3,4,11\}}$ is flat ($A(3,4,11) = 1$ by Theorem 4 since $11 \equiv -1 \pmod{12}$), whereas $a_{320}(3, 11, 29) = 2 \in \mathcal{A}_{\{3,11,29\}}$, so $\mathcal{A}_{\{3,11,29\}} \ne -\mathcal{A}_{\{3,11,4\}}$.
- **Formal verification**: Verified in [`Errata.lean`](Papers/arxiv_2602_07727/Errata.lean) as `errata_lemma4_neg_modEq_counterexample`.
- **Formalized statement**: [`Theorem4.lean`](Papers/arxiv_2602_07727/Theorem4.lean) proves `coeffSet_inclusionExclusionTernary_neg_modEq` (and derived `coeffMax`/`coeffMin`/`coeffHeight` identities) under the explicit hypotheses `max p q < r` and `max p q < r'` (and note that in all downstream applications in Theorem 3 and Theorem 4, $r > q > p^2$ satisfies this condition).

### 2. Lemma 14 `(4.15)`: Omitted Ordering $p < \min(q, r)$ and Index Bound $m < pqr$

- **Source location**: `main.tex:432-450` (`arXiv:2602.07727`, Section 4, Lemma 14).
- **Note**: Under Section 2's unordered pairwise coprime convention $p, q, r \ge 3$ (without yet assuming $p < q < r$ or $m \le \varphi(p,q,r)$), the statement of Lemma 14 omits:
  1. the upper index bound $m < pqr$ (needed so that $a_m$ matches the shifted sum `(4.6)` of $\chi(n)$); and
  2. the ordering condition $p < \min(q, r)$ (needed so that no $I$-subrange of length $p$ can contain two distinct multiples of $r$ or $q$, and so that `I_m` and `I_{m-q}` are disjoint).
- **Counterexamples**:
  1. **Index bound omitted** (`m = 106 > pqr = 105`): For the distinct odd primes $(p, q, r) = (3, 5, 7)$ and $m = 106$, $\mathcal{N}_{106}$ contains exactly two multiples of $r = 7$ ($105 \in I_{106}$ and $98 \in I_{99}$), yet $a_{106} - a_{106 - 15} = 0 - 0 = 0 \ne -1 = 0 - 1 = \chi(105) - \chi(98)$.
  2. **Ordering omitted** (`p = 11 > q = 8`): For the unordered pairwise coprime triple $(p, q, r) = (11, 8, 17)$ and $m = 25 \le \varphi(11, 8, 17) = 1120$, $\mathcal{N}_{25}$ contains exactly two multiples of $r = 17$ ($17 \in I_{25}$ and $0 \in I_8 \cap I_{17}$), yet $a_{25} - a_{25 - 88} = 0 - 0 = 0 \ne -1 = \chi(17) - \chi(0)$.
- **Formal verification**: Verified in [`Errata.lean`](Papers/arxiv_2602_07727/Errata.lean) as `errata_lemma6_index_bound_counterexample` and `errata_lemma6_ordering_counterexample`.
- **Amended statements**: [`ShiftLemmas.lean`](Papers/arxiv_2602_07727/ShiftLemmas.lean) proves `existsUnique_pair_dvd_r_of_card_eq_two`, `ieCoeff_sub_pq_of_two_dvd`, `existsUnique_pair_dvd_q_of_card_eq_two`, and `ieCoeff_sub_pr_of_two_dvd` under explicit `p < q`, `p < r`, and `m < p * q * r`.

### 3. Proof of Corollary 5: Case $h = 2$

- **Source location**: `main.tex:291-293` (`arXiv:2602.07727`, Section 3.1, Proof of Corollary 5).
- **Note**: While the statement of **Corollary 5** (`main.tex:231-237`) is completely valid, its proof chooses $1 \le t < p$ satisfying $t(h - 1) \equiv 1 \pmod p$ for all $h$ with $1 \le h - 1 < p / 2$ and $\gcd(h - 1, p) = 1$, and then applies Theorem 3 to conclude $A(p, q, r) = h$. When $h = 2$ ($h - 1 = 1$), the congruence forces $t = 1$, which falls into **Theorem 3(i)** rather than Theorem 3(ii)–(iv) and yields $A(p, q, r) = 1 \ne 2$ by Theorem 4.
- **Counterexample**: For every $p \ge 3$ and $q, r$ satisfying `(6)` with $t = 1$ (for instance, the primes $(p, q, r) = (3, 13, 79)$, where $13 > 3^2$, $13 \equiv 1 \pmod 3$, and $79 \cdot 1 \equiv 1 \pmod{39}$), Theorem 4 gives $A(3, 13, 79) = 1 \ne 2$.
- **Formal verification**: Verified in [`Errata.lean`](Papers/arxiv_2602_07727/Errata.lean) as `errata_corollary5_proof_h2_counterexample`.
- **Amended proof**: For $h = 2$, taking $t = p - 1 \ge 2$ (so that $t(h - 1) \equiv -1 \pmod p$, $s = p - 1$, and $\underline{t} = \underline{s} = 1$) places the triple into **Theorem 3(iii)** and yields $A(p, q, r) = \underline{s} + 1 = 2$, establishing Corollary 5 unconditionally (`corollary5_general` and `corollary5` in [`Corollaries.lean`](Papers/arxiv_2602_07727/Corollaries.lean)).

## Source & Attribution

- **Title**: *On Heights and Diameters of Ternary Cyclotomic and Inclusion-Exclusion Polynomials*
- **Author(s)**: Gennady Bachman
- **Copyright**: Copyright © 2026 Gennady Bachman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.07727 (`arXiv:2602.07727v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

This formalization covers all definitions, lemmas, theorems, corollaries, and worked examples in `main.tex` (`arXiv:2602.07727`):

- **Axioms and Scope**: Complete and **unconditional under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms. All statements are formulated directly over canonical `Mathlib` and `PaperLib` carriers (`Polynomial.cyclotomic`, `Polynomial.inclusionExclusionTernary`, `Polynomial.coeffSet`, `Polynomial.coeffMax`, `Polynomial.coeffMin`, `Polynomial.coeffDiameter`, `Polynomial.coeffHeight`, `Polynomial.cyclotomicHeight`, `Polynomial.cyclotomicDiameter`, `Polynomial.ternaryCyclotomicMaxHeight`, and `Polynomial.TernaryCyclotomicHeightConjecture`).
- **Source Discrepancies**: Three minor omitted-hypothesis or proof-step discrepancies in Section 4 (`Lemma 12 (4.12)`, `Lemma 14 (4.15)`) and Section 3.1 (`Proof of Corollary 5`, `h = 2` case) are repaired and accompanied by Lean counterexamples; see `## Formalization Notes` and [`Errata.lean`](Papers/arxiv_2602_07727/Errata.lean).

## Module & Source Correspondence

### Shared `PaperLib` Foundations

| Module | Declarations | Source correspondence |
|:--- |:--- |:--- |
| [`PaperLib/NumberTheory/Cyclotomic/TernaryHeight.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/Cyclotomic/TernaryHeight.lean) | `Polynomial.coeffSet`, `Polynomial.coeffMax`, `Polynomial.coeffMin`, `Polynomial.coeffDiameter`, `Polynomial.coeffHeight`, `Polynomial.cyclotomicHeight`, `Polynomial.cyclotomicDiameter`, `Polynomial.inclusionExclusionTernary`, `Polynomial.ternaryCyclotomicMaxHeight`, `Polynomial.TernaryCyclotomicHeightConjecture` | Definitions `(3)–(4)`, Conjecture 1 (`main.tex:112–146`, `241–244`) |
| [`PaperLib/NumberTheory/ExplicitPrimeBounds/Hanson.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/ExplicitPrimeBounds/Hanson.lean) | Hanson's explicit prime product bound | Used in the proof of Lemma 9 (`LaishramShorey.lean`) |

### Paper Modules (`Papers.arxiv_2602_07727`)

| Module | Key Declarations | Source correspondence |
|:--- |:--- |:--- |
| [`Papers/arxiv_2602_07727.lean`](Papers/arxiv_2602_07727/) | Umbrella re-export | Entrypoint for all paper declarations |
| [`Defs.lean`](Papers/arxiv_2602_07727/Defs.lean) | `phiTriple`, `ieCoeff`, `leastResidue`, `xCoord`, `yCoord`, `zCoord`, `deltaCoord`, `chi`, `fWeight`, `rInv`, `subRange`, `argRange`, `shiftSum`, `memM`, `sParam`, `utParam`, `usParam`, `vtaParam`, `etaParam`, `etaSigned`, `xPrime`, `yPrime` | Sections 2, 4, 5.1 (`main.tex:131–163`, `340–427`, `490–593`) |
| [`LaishramShorey.lean`](Papers/arxiv_2602_07727/LaishramShorey.lean) | `laishramShoreyF`, `laishramShorey_exists_prime_gt`, `laishramShorey_exists_witness` | Section 3.4, Lemma 9 (`main.tex:327–330`) |
| [`Preliminaries.lean`](Papers/arxiv_2602_07727/Preliminaries.lean) | `ieCoeff_eq_coeff_expansion`, `ieCoeff_eq_sum_chi`, `chi_eq_one_iff_fWeight`, `mem_coeffSet_iff_coeffMin_le_le_coeffMax` | Section 2 `(5)` (`main.tex:147–150`), Section 4 `(4.1)`, Lemmas 10–11 (`main.tex:336–402`) |
| [`ShiftLemmas.lean`](Papers/arxiv_2602_07727/ShiftLemmas.lean) | `ieCoeff_eq_sub_pq`, `ieCoeff_eq_sub_pr`, `existsUnique_pair_dvd_r_of_card_eq_two`, `ieCoeff_sub_pq_of_two_dvd`, `existsUnique_pair_dvd_q_of_card_eq_two`, `ieCoeff_sub_pr_of_two_dvd` | Section 4, Lemmas 13–14 (`main.tex:425–453`) |
| [`KaplanConvolution.lean`](Papers/arxiv_2602_07727/KaplanConvolution.lean) | `binIE`, `kerPoly`, `binIE_mul_kerPoly`, `ieCoeff_eq_sum_binIE`, `sInd`, `binIE_coeff_eq_sInd_sub`, `chi_mul_eq_sInd` | Kaplan convolution machinery (`main.tex:216–220`, `404–417`) |
| [`KaplanShift.lean`](Papers/arxiv_2602_07727/KaplanShift.lean) | `coeffSet_inclusionExclusionTernary_add_mul`, `coeffSet_inclusionExclusionTernary_add_mul_nat`, `coeffMax_inclusionExclusionTernary_add_mul`, `coeffMin_inclusionExclusionTernary_add_mul`, `coeffHeight_inclusionExclusionTernary_add_mul` | Section 4, Lemma 12 `(4.11)` (`main.tex:406–411`) |
| [`Theorem4.lean`](Papers/arxiv_2602_07727/Theorem4.lean) | `coeffSet_inclusionExclusionTernary_neg_modEq`, `coeffMax_inclusionExclusionTernary_neg_modEq`, `coeffMin_inclusionExclusionTernary_neg_modEq`, `coeffHeight_inclusionExclusionTernary_neg_modEq`, `coeffHeight_eq_one_of_modEq_pm_one`, `cyclotomicHeight_eq_one_of_modEq_pm_one` | Section 4, Lemma 12 `(4.12)` (`main.tex:411–417`), Section 2, Theorem 4 (`main.tex:216–218`) |
| [`CoordinateEvaluations.lean`](Papers/arxiv_2602_07727/CoordinateEvaluations.lean) | `exists_gt_mul_same_coeffSet`, `rInv_eq_t`, `xUnit_eq_one`, `yUnit_eq_sub_vta`, `xCoord_eq_leastResidue_self`, `yCoord_eq_leastResidue_neg_vta`, `fWeight_R_eq`, `xCoord_R_mul_vta_add_yCoord_R`, `yPrime_R_eq`, `yCoord_R_eq`, `chi_add_pos_eq_zero_of_dvd_r` | Section 5.1, coprimality reductions, `(6.17)–(6.29)`, Lemmas 17–18 (`main.tex:455–459`, `530–625`) |
| [`Reductions.lean`](Papers/arxiv_2602_07727/Reductions.lean) | `card_dvd_r_eq_two_of_exists`, `card_dvd_q_eq_two_of_exists`, `lemma7_coeffMax`, `lemma7_coeffMin`, `isGreatest_coeffMax_shiftSum`, `isGreatest_neg_coeffMin_shiftSum` | Section 5.1, Lemmas 15–16, `(6.1)–(6.12)` (`main.tex:459–526`) |
| [`CasesOneTwo.lean`](Papers/arxiv_2602_07727/CasesOneTwo.lean) | `memM_trichotomy`, `case1_constraints`, `shiftSum_le_of_case1`, `case1_max`, `case2_decomp_and_constraints`, `shiftSum_le_zero_of_case2`, `case2_nonempty_iff`, `case2_max_eq_zero`, `case2_max_eq_zero_all` | Sections 5.2–5.3, Lemmas 19–20 (`main.tex:626–877`) |
| [`CaseThree.lean`](Papers/arxiv_2602_07727/CaseThree.lean) | `exists_ab_case3_iff`, `case3_decomp`, `case3_of_ab`, `case3_exists_of_memM`, `shiftSum_le_of_case3`, `shiftSum_le_case3_bound`, `exists_memM_case3_eq_bound`, `case3_max` | Section 5.4, Lemmas 21–22 (`main.tex:878–1241`) |
| [`MainTheorem.lean`](Papers/arxiv_2602_07727/MainTheorem.lean) | `shiftSum_max_eq`, `shiftSum_max_neg_neg`, `theorem3_neg_coeffSet`, `theorem3_part_i`–`theorem3_part_iv`, `theorem3_height_and_diameter_of_gt_one`, `theorem3`, `example1_phi105`, `example1_Q358` | Section 5.5 (`main.tex:1242–1276`), Section 2, Theorem 3 & Example 1 (`main.tex:152–206`) |
| [`Corollaries.lean`](Papers/arxiv_2602_07727/Corollaries.lean) | `corollary5_general`, `corollary5`, `theorem2`, `le_ternaryCyclotomicMaxHeight_half`, `theorem2_toward_conjecture`, `example2_a`–`example2_d_neg`, `corollary6`, `corollary7`, `corollary8` | Sections 1–3, Theorem 2, Example 2, Corollaries 5–8 (`main.tex:112–120`, `229–333`) |
| [`Errata.lean`](Papers/arxiv_2602_07727/Errata.lean) | `errata_lemma4_neg_modEq_counterexample`, `errata_lemma6_index_bound_counterexample`, `errata_lemma6_ordering_counterexample`, `errata_corollary5_proof_h2_counterexample` | Formal counterexamples to omitted hypotheses/steps (see `## Formalization Notes`) |
