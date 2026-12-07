# Formalization of *A $q$-recurrence for a finite Apéry limit* (`arXiv:2609.18271`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Henrik Bachmann,
*A $q$-recurrence for a finite Apéry limit* (`arXiv:2609.18271`, v4, compiled source
`Bachmann_qRecForFiniteAperyLimit_V4.tex`).

## Scope

Every definition, construction, lemma, proposition, corollary, and theorem in the paper is
formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero additional axioms or `sorry`s. In particular, the binomial double-sum
representation of $A_n$ (`seqA_eq_aperyDoubleSum`, cited from entry no. 28 of `[AESZ]` in the
paper) is proved directly in Lean via two-dimensional creative telescoping.

All declarations live in `namespace Papers.arxiv_2609_18271` and are re-exported by
`Papers/arxiv_2609_18271.lean`.

## Source & Attribution

- **Title**: *A $q$-recurrence for a finite Apéry limit*
- **Author(s)**: Henrik Bachmann
- **Copyright**: Copyright © 2026 Henrik Bachmann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.18271 (`arXiv:2609.18271v1`, v4); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- `Papers/arxiv_2609_18271/Recurrence.lean` — Apéry recurrence (`IsAperyRecurrence`, `seqA`,
  `seqC`), classical two-index family (`classicalPair`), row recurrence
  (`classicalPair_recurrence`), and diagonal identification (`classicalDiag_eq`).
- `Papers/arxiv_2609_18271/DoubleSumAndWronskian.lean` — Binomial double-sum representation of
  $A_n$ (`seqA_eq_aperyDoubleSum`), endpoint congruence $A_{p-1} \equiv -3p \pmod{p^2}$
  (`aperyDoubleSum_pred_mod_prime_sq`), closed-form Wronskian (`wronskian_eq`), and
  $p^2 W_{p-1} \equiv -3 \pmod{p}$ (`prime_sq_mul_wronskian_pred_zmod`).
- `Papers/arxiv_2609_18271/CyclotomicLocalRing.lean` — Primitive roots of unity
  $q_N = e^{2\pi i/N}$ (`qRoot`), sign-extended $q$-brackets (`qBracket`), cyclotomic local
  ring $\mathcal{O}_p = \mathbb{Z}[q_p]_{(1 - q_p)}$ (`cyclotomicLocalRing`), residue field
  isomorphism $\mathcal{O}_p / (1 - q_p) \simeq \mathbb{Z}/p\mathbb{Z}$
  (`cyclotomicResidueEquiv`), and reduction homomorphism (`cyclotomicLocalToZMod`,
  `cyclotomicMod`).
- `Papers/arxiv_2609_18271/QuarterRange.lean` — $p$-integrality (`IsPIntegral`,
  `isPIntegral_seqA`, `isPIntegral_seqC`, `isPIntegral_classicalPair`), quarter-range
  reduction (`quarter_ratio_zmod`), and odd-weight alternating half-sum Bernoulli congruences
  (`altOddSum_half_zmod`, `altCubicSum_half_zmod`, `quarter_lambda_zmod`).
- `Papers/arxiv_2609_18271/ClassicalLimit.lean` — Proof of Panzer's classical Apéry limit
  $\lim_{n \to \infty} C_n / A_n = \zeta(3) / 7$ (`tendsto_seqC_div_seqA_real`,
  `tendsto_seqC_div_seqA_complex`) and the alternating zeta identity (`tsum_altOdd_eq_riemannZeta`).
- `Papers/arxiv_2609_18271/EndpointAlgebraic.lean` — Freezing and collapse modulo $p$
  (`seqC_eq_quarterLambda_mul_seqA_zmod`, `seqA_zmod_eq_zero_of_mirror_le`,
  `seqC_zmod_eq_zero_of_mirror_le`), reversed-recurrence reflection (`revSeq_reflection`),
  $C_{p-1} \equiv -\frac{2p}{21} B_{p-3} \pmod{p^2}$ (`seqC_pred_mod_prime_sq`), and Tasaka's
  conjecture in `MultipleZeta.KanekoZagierRing` (`tasaka_conjecture`).
- `Papers/arxiv_2609_18271/QRecurrence.lean` — Two-index $q$-family $U_m^{(k,w)}(q)$
  (`qOddPair`, `qPair`), $q = 1$ specialization (`qPair_one`, `qPair_diag_one`), and
  root-of-unity ratio evaluation (`qPair_quarter_root_of_unity`,
  `qOddPair_quarter_root_of_unity`).
- `Papers/arxiv_2609_18271/MainTheorems.lean` — Algebraic limits in $\mathcal{O}_p / (1 - q_p)$
  and `MultipleZeta.KanekoZagierRing` (`qFiniteLimitOddKZ_eq`,
  `qFiniteLimitKZ_eq_aperyEndpointRatioKZ`, `qFiniteLimitKZ_eq_bernoulliKZ`), sine lower bound
  (`two_mul_div_pi_le_norm_qInt_qRoot`), dominated convergence analytic limits
  (`tendsto_qFiniteLimitOdd`, `tendsto_qFiniteLimit`), general odd-weight proposition
  (`proposition_odd_weights`), and main theorem (`main_theorem`).

## Result Correspondence

| Paper Item | Lean Declaration (`Papers.arxiv_2609_18271`) |
|---|---|
| Main Theorem (i)–(ii) (`thm:main`) | `main_theorem` |
| Tasaka's conjecture (Sec. 1, Sec. 3.3) | `tasaka_conjecture` |
| Definition 2.1 (`def:classical-family`) | `classicalPair` |
| Lemma 2.2 (`lem:BM`) | `classicalPair_recurrence` |
| Proposition 2.3 (`prop:diagonal`) | `classicalDiag_eq` |
| Corollary 2.4 (`cor:classical-limit`) | `tendsto_seqC_div_seqA_real`, `tendsto_seqC_div_seqA_complex` |
| Lemma 3.1 (`lem:integrality`) | `isPIntegral_seqA`, `isPIntegral_seqC`, `isPIntegral_classicalPair` |
| Proposition 3.2 (`prop:endpoint`) | `seqA_quarter_zmod_ne_zero`, `quarter_ratio_zmod` |
| Lemma 3.4 (`lem:half-sum`) | `altCubicSum_half_zmod` |
| Lemma 3.5 (`lem:A-endpoint`) | `seqA_eq_aperyDoubleSum`, `aperyDoubleSum_pred_mod_prime_sq` |
| Lemma 3.6 (`lem:W`) | `wronskian_eq`, `prime_sq_mul_wronskian_pred_zmod` |
| Lemma 3.7 (`lem:collapse`) | `seqA_zmod_eq_zero_of_mirror_le`, `seqC_zmod_eq_zero_of_mirror_le`, `seqC_eq_quarterLambda_mul_seqA_zmod` |
| Lemma 3.8 (`lem:reflection`) | `revSeq_reflection` |
| Definition 4.1 (`def:q-family`) | `qPair` |
| Proposition 4.2 (`prop:q-root`) | `qPair_quarter_root_of_unity` |
| Proposition 5.1 (`prop:odd-weights`) | `proposition_odd_weights` |
