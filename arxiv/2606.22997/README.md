# Formalization of `arXiv:2606.22997`: *A Greatest Common Divisor Criterion of Certain Binomial Coefficients*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Greatest Common Divisor Criterion of Certain Binomial Coefficients*
- **Author(s)**: Dakai Guo, Ruichen Qiu, Yichuan Cao, Ruyong Feng, Xiao-Shan Gao
- **Copyright**: Copyright © 2026 Dakai Guo, Ruichen Qiu, Yichuan Cao, Ruyong Feng, Xiao-Shan Gao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.22997 (`arXiv:2606.22997v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

This directory formalizes the mathematical content of `arXiv:2606.22997` (`main.tex`) in Lean 4 (`v4.36.0`, `module` system) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero `megatheorem` axioms, and zero open-conjecture hypotheses:

- **Finite-difference reduction & preliminaries**: Defines $D(k) = \gcd_{2 \le q \le k+1} \binom{qk}{k}$, the largest exact prime-power component $\mathrm{ppart}(n) = \max \{ p^a : p^a \parallel n \}$, and the benchmark predicates `GCDCondition` and `PrimePowerCondition` together with their compatibility equivalences (`gcdCondition_iff_D_eq_one`, `max_primePow_divisor_eq_ppart`, `primePowerCondition_iff_ppart`). Proves Newton forward-difference polynomial interpolation (`newton_interpolation`), the base-$p$ digitwise Lucas non-vanishing criterion (`lucas_nonvanishing`), and the finite-difference prime bound $p \mid D(k) \implies p \mid k + 1$ (`prime_dvd_succ_of_dvd_D`).
- **Base-$p$ digit boxes & stabilizer theorem**: Defines the digit box `digitBox p L c` ($\mathcal{D}_c$) of integers below $p^L$ dominated digitwise by $c$, proves the consecutive-gap bound $\le p^L / p$ (`exists_mem_digitBox_Ioo`, `gap_bound`), proves nonexistence of nonzero additive translations modulo $p^L$ when $c < p^L - p^L / p$ (`no_nonzero_translation`), and establishes the multiplicative stabilizer characterization modulo $p^{L - \mathrm{ord}_p(c)}$ (`digitBox_stabilizer`).
- **Zero-run lemma, primary criterion & main theorem**: Establishes the carry-free digit-box bridges (`noCarry_iff_mem_box`, `not_dvd_choose_iff_no_carry`, `not_dvd_choose_iff_mem_box`), proves the zero-run modular rigidity lemma (`zero_run`), proves the local $p$-primary criterion $p \mid D(n - 1) \iff n / p^a \le p^a$ (`primary_criterion`), and concludes the OEIS A080170 criterion $D(k) = 1 \iff (k+1)/\mathrm{ppart}(k+1) > \mathrm{ppart}(k+1)$ (`a080170`) and the benchmark equivalence (`gcdCondition_iff_primePowerCondition`), along with concrete witnesses at $k = 5$ and $k = 29$ (`example_D_five`, `example_a080170_29`).

## Module Mapping

| Source Section (`main.tex`) | Mathematical Content | Lean Module |
|:--- |:--- |:--- |
| §1, §2.1–2.2, §3.1–3.2 | $D(k)$, $\mathrm{ppart}(n)$, benchmark bridges, Newton interpolation, Lucas non-vanishing, $p \mid D(k) \implies p \mid k+1$ | [`Preliminaries.lean`](Papers/arxiv_2606_22997/Preliminaries.lean) |
| §2.3, §3.3 | Base-$p$ digit boxes $\mathcal{D}_c$, gap bound, no nonzero translation, stabilizer theorem | [`DigitBox.lean`](Papers/arxiv_2606_22997/DigitBox.lean) |
| §1, §2.4–2.6, §3.1, §3.3–3.4 | Carry/box bridges, zero-run lemma, $p$-primary criterion, main theorem `a080170`, benchmark theorem, concrete witnesses | [`MainTheorem.lean`](Papers/arxiv_2606_22997/MainTheorem.lean) |
| Umbrella re-export | Re-exports all modules under `namespace Papers.arxiv_2606_22997` | [`Papers/arxiv_2606_22997.lean`](Papers/arxiv_2606_22997/) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2606_22997'
lake exe module-system 'Papers.arxiv_2606_22997'
```

## Related formalizations

- **Companion Lean formalization (Dakai Guo, Ruichen Qiu, Yichuan Cao et al.)** ([https://github.com/guodk/formal-conjectures](https://github.com/guodk/formal-conjectures)) — Original Lean formalization referenced in arXiv:2606.22997; this Lean 4 package is an independent AI-generated formalization from the paper.
- [https://github.com/MechMath/binomial-gcd](https://github.com/MechMath/binomial-gcd) — Independent Lean 4 formalization referencing arXiv:2606.22997.
