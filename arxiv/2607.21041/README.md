# Formalization of `arXiv:2607.21041`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Michael Vaughan-Lee, *"The exponents of $p$-groups of maximal class and their Schur multipliers"* (`arXiv:2607.21041`, July 2026), proved in full under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

No theorem-statement discrepancies were found in maxclassexp.tex (`arXiv:2607.21041`, July 2026).

### Formalization Notes

* **Proof-prose phrasing in Section 4 (`maxclassexp.tex:173`)**: In the $n \le p + 1$ case of the proof of Theorem 2, the prose writes *"We will show that $\mathcal{M}(P)$ has exponent $p$"* before immediately reducing this to $\gamma_3(F)^p \le [R, F]$, which establishes $\exp(\mathcal{M}(P)) \mid p$ (and hence $\exp(\mathcal{M}(P)) \le p$, matching the statement of Theorem 2). `Papers.arxiv_2607_21041.exponent_schurMultiplier_dvd_prime_of_le_prime_add_one` formalizes the exact divisibility `AddMonoid.exponent (Group.SchurMultiplier P) ∣ p`.

## Source & Attribution

- **Title**: *The exponents of $p$-groups of maximal class and their Schur multipliers*
- **Author(s)**: Michael Vaughan-Lee
- **Copyright**: Copyright © 2026 Michael Vaughan-Lee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.21041 (`arXiv:2607.21041v1`); arXiv math.GR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all compiled definitions, constructions, intermediate arguments, Theorem 1, and Theorem 2 of maxclassexp.tex (`arXiv:2607.21041`, Sections 1–4), together with the cited Chapter 3 results of Leedham-Green and McKay (*The structure of groups of prime power order*, 2002: Lemma 3.3.1, Proposition 3.3.2, Theorem 3.3.5, and Corollary 3.3.6) and Hall's nilpotency-class $< p$ exponent criterion, plus intended-domain non-vacuity specializations across every order regime. (The remark at `maxclassexp.tex:52–57` citing Vaughan-Lee & Hadi Jafari 2026 for sharpness of Theorem 2 is an external literature citation rather than a theorem proved in this note.)

## Main Results

All declarations live in `namespace Papers.arxiv_2607_21041` and are exported by [Papers/arxiv_2607_21041.lean](Papers/arxiv_2607_21041/) on canonical shared carriers (`IsMaximalClassPGroup`, `Group.twoStepCentralizer`, `Group.firstTwoStepCentralizer`, `Group.blackburnSeq`, `Subgroup.agemo`, `Group.SchurMultiplier`, `Monoid.exponent` / `AddMonoid.exponent`):

| Source item (`maxclassexp.tex`) | Lean declaration | Module |
|:--- |:--- |:--- |
| Section 2 series $P_i$, $K_2 = \dots = K_{n-3}$, generators $s, s_1$ (`lines 64–89`) | `maximalClassSeries`, `twoStepCentralizer_eq_firstTwoStepCentralizer_prelim`, `exists_preliminary_generators` | [Prelims.lean](Papers/arxiv_2607_21041/Prelims.lean) |
| Leedham-Green & McKay Lemma 3.3.1 & Prop. 3.3.2 (`lines 94–101, 150–152`) | `pow_prime_sq_eq_one_of_forall_twoStepCentralizer_eq`, `exponent_quotient_last_eq_prime_of_le_prime_add_one`, `exponent_dvd_prime_sq_of_le_prime_add_one` | [Prelims.lean](Papers/arxiv_2607_21041/Prelims.lean) |
| Section 3, $3 \le n \le p$ exponent-$p$ witness (`lines 152–157`) | `MaximalClassExpPrime`, `isMaximalClassPGroup_maximalClassExpPrime`, `exponent_maximalClassExpPrime`, `maximalClassExpPrime_generators_relations` | [PrimeExpGroup.lean](Papers/arxiv_2607_21041/PrimeExpGroup.lean) |
| Section 3, $3 \le n \le p$ exponent-$p^2$ witness (`lines 158–162`) | `MaximalClassExpPrimeSq`, `isMaximalClassPGroup_maximalClassExpPrimeSq`, `exponent_maximalClassExpPrimeSq`, `maximalClassExpPrimeSq_generators_relations` | [PrimeSqExpGroup.lean](Papers/arxiv_2607_21041/PrimeSqExpGroup.lean) |
| Section 3, $n = p + 1$ Hall–Petrescu case (`lines 99–148`) | `hallPetrescu_pow_prime_of_lowerCentralSeries_eq_bot`, `exponent_eq_prime_sq_of_natCard_eq_prime_pow_succ` | [ExponentSmall.lean](Papers/arxiv_2607_21041/ExponentSmall.lean) |
| LGM Thm. 3.3.5 & Cor. 3.3.6; Theorem 1 ($n > p + 1$ and full theorem) (`lines 40–44, 92–98`) | `twoStepCentralizer_eq_firstTwoStepCentralizer_of_prime_add_one_lt`, `agemo_maximalClassSeries_eq_of_prime_add_one_lt`, `exponent_eq_prime_pow_ceil_of_prime_add_one_lt`, `theorem_one` | [ExponentMain.lean](Papers/arxiv_2607_21041/ExponentMain.lean) |
| Theorem 2 & Section 4 (`lines 46–50, 164–214`) | `exponent_schurMultiplier_dvd_prime_of_le_prime_add_one`, `exponent_schurMultiplier_dvd`, `exponent_schurMultiplier_le` | [SchurMultiplier.lean](Papers/arxiv_2607_21041/SchurMultiplier.lean) |
| Joint non-vacuity checks ($n = 3$, $(p, n) = (5, 4)$, $(p, n) = (3, 5)$) | `exponent_schurMultiplier_heisenbergGroup_dvd`, `exponent_schurMultiplier_unipotentShiftFiveThree_dvd`, `maximalClassThreeFive_spec` | [SchurMultiplier.lean](Papers/arxiv_2607_21041/SchurMultiplier.lean), [ExponentMain.lean](Papers/arxiv_2607_21041/ExponentMain.lean) |
