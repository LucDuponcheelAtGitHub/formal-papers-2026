# Kernel-Checked Frontier Certificates for Erdős Problem 414

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of:

- **Title**: Kernel-Checked Frontier Certificates for Erdős Problem 414
- **Authors**: Ibrahim Mian and Shayaan Siddique
- **Preprint**: `arXiv:2609.22298v1` ([https://arxiv.org/abs/2609.22298](https://arxiv.org/abs/2609.22298))

All declarations live in `namespace Papers.arxiv_2609_22298` and are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- [`Defs.lean`](Papers/arxiv_2609_22298/Defs.lean): Canonical divisor-count function $\tau(n)$ (`tau`), divisor-step map
  $h(n) = n + \tau(n)$ (`h`), orbit-coalescence relation $a \sim b$ (`Coal`), the open Erdős–Graham
  question `ErdosProblem414Conjecture`, the frontier crossing set $F_N$ (`crossingSet`), and Li's
  square-annular exit set $E_k$ (`exitSet`) and active-deficit count $a_k$ (`activeDeficitCount`)
  together with $|E_k| \le a_k$ (`card_exitSet_le_activeDeficitCount`).
- [`Elementary.lean`](Papers/arxiv_2609_22298/Elementary.lean): Section 2 and Section 5 structural theorems:
  - **Lemma 2.1**: `coal_refl`, `coal_symm`, `coal_trans`, `coal_equivalence`, and the 1-orbit
    reduction `not_coal_one_or_not_coal_one_of_not_coal`.
  - **Lemma 2.2**: Odd divisor count iff square (`odd_card_divisors_iff`, `odd_tau_iff`,
    `even_card_divisors_iff`), parity collision constraint (`h_eq_of_parity`), and square parity
    obstruction (`h_ne_of_parity_square`).
  - **Li Proposition 6.2**: Parity preservation outside squares (`iterate_h_mod_two_of_not_isSquare`)
    and opposite-parity coalescence requiring square passage
    (`exists_isSquare_iterate_of_iterate_eq_of_parity`,
    `exists_isSquare_iterate_of_coal_of_parity`,
    `not_coal_of_not_isSquare_iterate_of_parity`).
  - **Lemma 2.3**: Elementary divisor and step bounds $\tau(n) \le 2\lfloor\sqrt{n}\rfloor$
    (`card_divisors_le_two_mul_sqrt`, `tau_le_two_mul_sqrt`), $h(n) < (\lfloor\sqrt{n}\rfloor + 2)^2$
    (`h_lt_sqrt_add_two_sq`), $h(12) \ge (\lfloor\sqrt{12}\rfloor + 1)^2$
    (`h_twelve_ge_sqrt_add_one_sq`), and the window bound $\tau(m) < W$ for $4N \le W^2$ and
    $m < N$ (`card_divisors_lt_of_lt`, `tau_lt_of_lt`).
- [`Certificate.lean`](Papers/arxiv_2609_22298/Certificate.lean): Section 3 frontier certificate framework:
  - Window capture (`exists_iterate_mem_window`) and frontier crossing capture
    (`exists_iterate_mem_window_and_crossing`), reducing coalescence of all $0 < a, b < N$ to
    coalescence within the window $[N - W, N)$ (`coal_of_window`).
  - Pending-set tracker `insertPend`, backward-window replay `winPend`, forward-frontier replay
    `abovePend`, certificate validity `certOk`, soundness lemmas (`abovePend_sound`,
    `winPend_sound`), and **Theorem 3.1** (`coal_below_of_cert`).
  - Multiplicative prime-power pair divisor verification (`tau_of_pairs`, `tau_eq_of_pairs`).
- [`Primorial10009.lean`](Papers/arxiv_2609_22298/Primorial10009.lean): Primality certification below $10037^2 = 100741369$
  using the primorial $\prod_{p \le 10009} p$ (`primorial10009`, `prime_dvd_primorial10009`,
  `prime_of_coprime_primorial10009`, `coprime_of_mul_mod_primorial10009`).
- [`RungEngine.lean`](Papers/arxiv_2609_22298/RungEngine.lean): Packed 256-bit hex-word certificate decoder (`decodeNode`,
  `decodeNode_spec`), compositional window and frontier segment relations (`ValidWinRun`,
  `ValidAboveRun`), checkpointed 32-word batch replay (`checkWinSegment`,
  `validWinRun_of_checkWinSegment`, `checkAboveSegment`, `validAboveRun_of_checkAboveSegment`), and
  overall bridge theorems (`coal_below_of_packedCert`, `coal_below_of_validRuns`).
- [`Rung1e5.lean`](Papers/arxiv_2609_22298/Rung1e5.lean): **Theorem 4.1** ($N = 10^5$ rung): `coal_below_1e5`.
- [`Rung1e6.lean`](Papers/arxiv_2609_22298/Rung1e6.lean): **Theorem 4.1** ($N = 10^6$ rung): `coal_below_1e6`.
- [`Rung1e7Win.lean`](Papers/arxiv_2609_22298/Rung1e7Win.lean) and [`Rung1e7.lean`](Papers/arxiv_2609_22298/Rung1e7.lean): **Theorem 4.1**
  ($N = 10^7$ rung): `rung1e7_winRun`, `rung1e7_aboveRun`, and `coal_below_1e7`.
- [`Rung1e8Win1.lean`](Papers/arxiv_2609_22298/Rung1e8Win1.lean)–[`Rung1e8Win4.lean`](Papers/arxiv_2609_22298/Rung1e8Win4.lean),
  [`Rung1e8Above1.lean`](Papers/arxiv_2609_22298/Rung1e8Above1.lean)–[`Rung1e8Above5.lean`](Papers/arxiv_2609_22298/Rung1e8Above5.lean), and
  [`Rung1e8.lean`](Papers/arxiv_2609_22298/Rung1e8.lean): **Theorem 4.1** ($N = 10^8$ rung): `coal_below_1e8` and counterexample
  exclusion below $10^8$ (`not_coal_below_1e8_of_not_coal`).

## Scope Notes

- All mathematical definitions, lemmas, propositions, and theorems in Sections 1–6 of
  `arXiv:2609.22298v1`, including the four frontier certificate rungs
  $N \in \{10^5, 10^6, 10^7, 10^8\}$ of Theorem 4.1, are formalized and verified in the Lean kernel
  under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Empirical measurements ($2 \le k \le 5000$ in Section 6), uncertified $10^9$ ledger runtime
  summaries (Section 4), cited external results from Li (`arXiv:2606.17926`) recorded as context
  in Sections 5–7, and prose commentary in Section 7 ("What remains") are non-theorem prose.

## Source & Attribution

- **Title**: Kernel-Checked Frontier Certificates for Erdős Problem 414
- **Authors / Creators**: Ibrahim Mian and Shayaan Siddique
- **Copyright Notice**: Copyright © 2026 Ibrahim Mian and Shayaan Siddique.
- **Source**: [https://arxiv.org/abs/2609.22298](https://arxiv.org/abs/2609.22298) (`arXiv:2609.22298v1`)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (full legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work is licensed under CC BY 4.0 without warranties or
  representations of any kind, as described in Section 5 of the
  [CC BY 4.0 Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Adaptation / Modification Notice**: This directory contains an AI-generated Lean 4
  formalization and accompanying documentation adapted from the source preprint
  `arXiv:2609.22298v1` by Ibrahim Mian and Shayaan Siddique. Mathematical definitions, theorem
  statements, and proofs have been translated into Lean 4.
- **Non-Endorsement Notice**: Nothing in this adaptation constitutes or implies that the original
  authors endorse this formalization or any use made of the work.
