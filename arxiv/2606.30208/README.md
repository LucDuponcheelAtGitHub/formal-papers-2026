# Formalization of *On a two-color partition series and its companions* (`arXiv:2606.30208`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of George E. Andrews and Mohamed El Bachraoui, *"On a two-color partition series and its companions"* (`arXiv:2606.30208`), proved entirely under standard Lean axioms.

## Overview

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, examples, and remark identities in `arXiv:2606.30208`, together with formal statements of the paper's two open conjectures (Section 11).

- **Main series & analytic companion identities**: equivalence between the two-color distinct-part series $S_1(q)$ and Andrews' strictly concave composition series $v_d(q)$; the variant $S_2(q) = 3(-q; q)_\infty^2 - 1 - 2S_1(q)$ (Remark 1); Lemma 1 ($H(q) = \Theta(q)$); Proposition 1 ($S_1(q) = \Psi(q) T_e(q) + 2q T_o(q) = \Theta(q) + 4q T_o(q)$ and $\Psi(q) T_e(q) = \Theta(q) + 2q T_o(q)$); Proposition 2 ($T_e(q) = P(q) / (q; q)_\infty$) via Heine's first transformation and Ramanujan's false theta evaluation; the basic equation $2q C(q) = \Psi(q) P(q) - (q; q)_\infty \Theta(q)$; and Andrews' formula (Remark 2 & Remark 5).
- **Modulo-four congruences & Ramanujan-type progressions**: Theorem 1 ($s_1(n) \equiv (-1)^r \pmod{4}$ for $n = r(r+1)/2$, else $0 \pmod{4}$, and $s_1(n)$ odd iff $n$ is triangular); Corollary 1 (criterion modulo $8A$); Corollary 2 (Legendre-symbol criterion $\bigl(\frac{8B+1}{p}\bigr) = -1$ for odd primes $p$, exact count $(p-1)/2$, and explicit progressions for $p \in \{3, 5, 7\}$); the Section 11 transfer relation $4 t_o(n) = s_1(n+1) - \varepsilon(n+1)$; the quadratic-form equivalence for $x^2 + 2y^2$; and Conjecture 2 (`ToParityConjecture`).
- **Quintic self-similarity, parity split & local obstructions for $C(q)$**: Lemma 2 (modulo-$5$ residue extractions for $(q; q)_\infty$, $\Psi(q)$, $\Theta(q)$, $P(q)$); Lemma 3 ($\sum_{n \ge 0} c(5n+3) q^n = -q^5 C(q^5)$); Theorem 2 ($c(25n+8) = c(25n+13) = c(25n+18) = c(25n+23) = 0$, $c(25n+28) = -c(n)$, and infinite sign changes); Proposition 3 (parity-split representation of $C(q)$); Theorem 3 ($24n + 28 = x^2 + 3y^2$ support and odd-order vanishing for primes $p \equiv 2 \pmod{3}$); Corollary 3 (unique residue modulo $p$ and $p-1$ vanishing lifts modulo $p^2$, plus the explicit $p = 11$ family); explicit Section 11 values $c(9884) = 3$, $c(11956) = -3$, $c(94836) = 4$, $c(310324) = -5$; and Conjecture 1 (`CCoeffUnboundedConjecture`).
- **Even-companion partition identities**: overpartition interpretation of $t_e(N)$ and free overline-toggling involution $t_e(N) = 2 b_e(N)$; unilateral pentagonal identity; generating function for $a_e(N)$; Theorem 4 ($a_e(N) = b_e(N) = t_e(N) / 2$); and the $N = 6$ example (Remark 3).
- **Strict odd-length partitions & OEIS A344650**: staircase bijection and Lemma 4 for $p_d(k, n)$; Theorem 5 identities for $P_{\mathrm{odd}}(q)$ and $A(q)$; Section 3 small values ($p_{\mathrm{odd}}(8) = 3$, $a(4) = 3$, $A(q) = q + q^2 + 2q^3 + 3q^4 + O(q^5)$); and Remark 4 coefficient comparison between $T_o(q)$ and $q^{-1} A(q)$ through $q^{15}$ ($t_o(n) = a(n+1)$ for $n \le 12$, first differing at $t_o(13) = 110 \ne 111 = a(14)$).

## Module Map

### Reusable Library Module (`PaperLib`)

- `PaperLib/NumberTheory/QSeries/HeineTransform.lean`: formal infinite $q$-Pochhammer product `PowerSeries.qPochInf`, Euler's reciprocity and second $q$-exponential identity, Gauss's triangular product, the formal $q$-binomial theorem (`PowerSeries.qBinomSeries`), formal ${}_2\phi_1$ series and Heine's first transformation (`PowerSeries.formalPhi21`, `PowerSeries.heine_first_formalPhi21_of_mul`, `PowerSeries.heine_first_formalPhi21_zero_c`), and Ramanujan's false theta evaluation (`PowerSeries.falseThetaSeries_eq_pentagonalFalseTheta`), all proved under standard Lean axioms.

### Paper Modules (`Papers/arxiv_2606_30208`)

- `Papers/arxiv_2606_30208.lean`: top-level module importing and exporting all paper modules.
- `Papers/arxiv_2606_30208/Defs.lean`: formal power series ($S_1, S_2, T_o, T_e, C, \Theta, \Psi, P, G, H, v_d, P_{\mathrm{odd}}, A$), coefficient extractors, strictly concave compositions, and partition/overpartition families.
- `Papers/arxiv_2606_30208/Analytic.lean`: $v_d(q) = S_1(q)$, Remark 1 ($S_2$), Lemma 1 ($H = \Theta$), Proposition 1, Proposition 2 ($T_e = P / (q; q)_\infty$), the basic equation for $C(q)$, and Remark 2 / Remark 5 (Andrews' formula).
- `Papers/arxiv_2606_30208/ModFour.lean`: Theorem 1, Corollaries 1 & 2 (plus $p \in \{3, 5, 7\}$ progressions), Section 11 companion transfer, the $x^2 + 2y^2$ characterization, and Conjecture 2 (`ToParityConjecture`).
- `Papers/arxiv_2606_30208/QuinticLocal.lean`: modulo-$5$ residue operator, Lemma 2, Lemma 3, Theorem 2, Proposition 3, Theorem 3, Corollary 3 (plus $p = 11$), Section 11 explicit values, and Conjecture 1 (`CCoeffUnboundedConjecture`).
- `Papers/arxiv_2606_30208/Partitions.lean`: overpartition interpretation of $t_e(N)$, free involution $t_e(N) = 2 b_e(N)$, unilateral pentagonal identity, Theorem 4 ($a_e(N) = b_e(N) = t_e(N) / 2$), and Remark 3 ($N = 6$).
- `Papers/arxiv_2606_30208/StrictOddPartitions.lean`: staircase bijection, Lemma 4, and Theorem 5 for $P_{\mathrm{odd}}(q)$ and $A(q)$ (OEIS A344650).
- `Papers/arxiv_2606_30208/Comparison.lean`: Section 3 $n = 8$ / $O(q^5)$ evaluations and Remark 4 comparison through $q^{15}$ ($t_o(13) = 110$, $a(14) = 111$).

## Scope

- Every theorem, proposition, lemma, corollary, and remark identity in the paper is proved with zero `sorry`s solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- The two open conjectures in Section 11 (`CCoeffUnboundedConjecture` and `ToParityConjecture`) are formalized as named `Prop` definitions (with the arithmetic equivalence in Conjecture 2 proved in `ModFour.lean`); the two open combinatorial bijection requests (Problems 1 and 2 in Section 11) are open research problems rather than claimed theorems.
- See [Formalization Notes](#formalization-notes) below.

## Formalization Notes

None.

## Source & Attribution

- **Title**: *On a two-color partition series and its companions*
- **Author(s)**: George E. Andrews, Mohamed El Bachraoui
- **Copyright**: Copyright © 2026 George E. Andrews, Mohamed El Bachraoui (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.30208v1 (`arXiv:2606.30208v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
