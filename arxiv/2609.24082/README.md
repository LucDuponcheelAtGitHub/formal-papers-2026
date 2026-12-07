# On Existence of Generalised Lehmer Numbers Modulo Primes (`arXiv:2609.24082`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bikram Misra, Bidisha Roy, and B. Sury, *On existence of generalised Lehmer numbers modulo primes* (`arXiv:2609.24082v1`), covering all compiled definitions, lemmas, propositions, theorems, corollaries, and mathematical remarks in `main.tex` (lines 1–896 up to `\end{document}`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axiom extensions.

## Source & Attribution

- **Title**: *On existence of generalised Lehmer numbers modulo primes*
- **Author(s)**: Bikram Misra, Bidisha Roy, B. Sury
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2609.24082v1 (`arXiv:2609.24082v1`); arXiv math.NT (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- Every compiled definition, auxiliary lemma, proposition, theorem, corollary, and mathematical remark up to `\end{document}` (`main.tex`, lines 1–896) is formalized inside `namespace Papers.arxiv_2609_24082` and proved strictly under standard Lean axioms.
- Deligne's bound for prime-modulus hyper-Kloosterman sums (Lemma 2.4) is obtained under standard Lean axioms by bridging `Papers.arxiv_2609_24082.lehmerHyperKloosterman` to `AddChar.hyperKloostermanSum` and applying `AddChar.norm_hyperKloostermanSum_zmod_prime_le_deligne` from `PaperLib.NumberTheory.LanglandsTrace.DeligneHyperKloosterman`.
- Theorem 1.1 (`Papers.arxiv_2609_24082.abs_lehmerTupleCount_asymptotic`, `Papers.arxiv_2609_24082.generalisedLehmerTuple_asymptotic`) is established for all primes $p, q$ with $p$ odd, $1 \le h \le q - 1$, and $p \equiv h \pmod{q}$ (strictly generalizing $q > 2$ odd and $p > q$). Corollary 1.1 (`Papers.arxiv_2609_24082.abs_lehmerTupleCount_three_modEq_one`, `Papers.arxiv_2609_24082.abs_lehmerTupleCount_three_modEq_two`) is established for all primes $p \equiv 1 \pmod{3}$ and $p \equiv 2 \pmod{3}$ (including $p = 2$).
- Two minor compiled-source discrepancies (the printed denominator $1 - \zeta^q$ in the cyclotomic trace display and the lower summation index $k = 1$ in an intermediate harmonic-sum inequality in the proof of Lemma 2.2) are documented with formal counterexamples and repairs in [Formalization Notes](#formalization-notes); all main theorem, lemma, proposition, and corollary statements hold verbatim.

## Module Structure

- `Papers/arxiv_2609_24082.lean`: top-level module importing all five paper modules.
- `Papers/arxiv_2609_24082/Defs.lean`: classical Lehmer numbers (`IsLehmerNumber`, `lehmerNumberCount`, small-prime checks at $p = 3, 5, 7$), generalised Lehmer $q$-tuples (`lehmerTupleSum`, `IsGeneralisedLehmerTuple`, `lehmerTupleCount`, check $\mathcal{M}_{5,3} = 6$), roots of unity and character sums (`primRootUnity`, `lehmerPartialRootSum`, `lehmerRootPowerSum`, `lehmerMixedGaussSum`, `lehmerMixedTotalSum`, `lehmerMixedAbsSum`, `lehmerHyperKloosterman`, `lehmerExpSum`, `lehmerFreqTerm`, `tupleSupport`), indicator/orthogonality identities (equations (2.1), (2.2), (2.3), (2.4)), zero-frequency evaluation $S_{q,m}(0) = c_{q,m}(h)$ (equation (3.4)), and Lemma 2.1 ($T_{q,m} = -c_{q,m}(h)$).
- `Papers/arxiv_2609_24082/CotangentBound.lean`: sine-ratio evaluation (equation (2.6)), pointwise and summed cotangent estimates via `Real.distInt` (`PaperLib.NumberTheory.Analytic.FareyArcs.Defs`), shifted harmonic-logarithmic bound (`harmonicSum_add_tail_le_two_log`) with counterexamples to the unshifted tail inequality at $p = 5, 7$, Lemma 2.2 (`lehmerMixedAbsSum_le_refined`, `lehmerMixedAbsSum_le`, `lehmerMixedAbsSum_lt_coarse`), and Remark 2.1 (`lehmerMixedAbsSum_three_le`).
- `Papers/arxiv_2609_24082/CombinatorialSum.lean`: cyclotomic trace evaluation of $\mathcal{C}_q(h)$ over `CyclotomicField q ℚ` (`lehmerRootPowerSum_eq_trace_cyclotomic`), special value $\mathcal{C}_q(2) = q - 1$, reflection symmetry $\mathcal{C}_q(h) = -\mathcal{C}_q(q + 2 - h)$, orthogonality (equation (2.8)), congruence count $N_q(h)$ (equation (2.9)), and Lemma 2.3 (`lehmerRootPowerSum_eq_intCast`, `lehmerRootPowerSum_eq_formula`).
- `Papers/arxiv_2609_24082/FourierDecomposition.lean`: Lemma 2.4 (`lehmerHyperKloosterman_eq_hyperKloostermanSum`, `norm_lehmerHyperKloosterman_le_deligne`), Fourier decomposition of $\mathcal{M}_{p,q}$ (equations (3.1), (3.2), (3.3)), Remark 3.1, Proposition 3.1, Corollary 3.1, and nonzero-frequency bound (equation (3.9), `norm_lehmerTupleCount_shifted_le_sum_absSum_pow`).
- `Papers/arxiv_2609_24082/MainTheorem.lean`: Theorem 1.1 (`norm_lehmerTupleCount_asymptotic`, `abs_lehmerTupleCount_asymptotic`, `generalisedLehmerTuple_asymptotic`), Remark 1.1 (`abs_lehmerTupleCount_asymptotic_modEq_one`), Corollary 1.1 (`abs_lehmerTupleCount_three_modEq_one`, `abs_lehmerTupleCount_three_modEq_two`), and concrete intended-domain non-vacuity witness (`exists_odd_primes_asymptotic_witness`).

## Formalization Notes

The following minor statement discrepancies were noted in the compiled LaTeX source `main.tex` (lines 1–896 up to `\end{document}`) of Bikram Misra, Bidisha Roy, and B. Sury, *On existence of generalised Lehmer numbers modulo primes* (`arXiv:2609.24082v1`). All numbered lemmas, propositions, theorems, and corollaries in the article hold verbatim; both discrepancies below are local display/proof slips with formal counterexamples and repairs proved under standard Lean axioms.

### 1. Denominator in the Cyclotomic Trace Display (Section 1.1, `main.tex:170`; Section 2, `main.tex:568`)

- **Printed display**: The unnumbered trace formula in Section 1.1 (`main.tex:170`) and Section 2 (`main.tex:568`) is printed as
  $$\mathcal{C}_q(h) = \mathrm{tr}\!\left(\frac{1 - \zeta_q^{h-1}}{1 - \zeta^q}\right)^q.$$
- **Discrepancy**: In $\mathbb{Q}(\zeta_q)$, the element $\zeta_q$ satisfies $\zeta_q^q = 1$, so the literal denominator $1 - \zeta_q^q$ vanishes identically (formally proved in `Papers.arxiv_2609_24082.cyclotomic_one_sub_zeta_pow_eq_zero` in `CombinatorialSum.lean`).
- **Repair**: Replacing the denominator by $1 - \zeta_q$ (which is nonzero for every prime $q$, `Papers.arxiv_2609_24082.cyclotomic_one_sub_zeta_ne_zero`) yields the exact Galois trace identity
  $$\mathcal{C}_q(h) = \mathrm{Tr}_{\mathbb{Q}(\zeta_q)/\mathbb{Q}}\!\left(\left(\frac{1 - \zeta_q^{h-1}}{1 - \zeta_q}\right)^q\right)$$
  for every prime $q$ and $h \ge 1$, proved in `Papers.arxiv_2609_24082.lehmerRootPowerSum_eq_trace_cyclotomic`.

### 2. Lower Summation Index in the Harmonic-Logarithmic Step of Lemma 2.2 (Section 2, `main.tex:486–487`)

- **Printed step**: In the proof of Lemma 2.2 (`main.tex:480–488`), with $p = 2N + 1$, the bound $\frac{1}{k+\theta} + \frac{1}{k+1-\theta} \le \frac{1}{k} + \frac{1}{k+1}$ summed over $1 \le k \le N$ is written as
  $$\sum_{k=1}^{N}\left(\frac{1}{k+\theta} + \frac{1}{k+1-\theta}\right) \le \sum_{k=1}^{N}\frac{1}{k} + \sum_{k=1}^{N+1}\frac{1}{k} \le 2 \log p.$$
- **Discrepancy**: Reindexing $\sum_{k=1}^{N} \frac{1}{k+1}$ gives $\sum_{k=2}^{N+1} \frac{1}{k}$ rather than $\sum_{k=1}^{N+1} \frac{1}{k}$. With the printed lower index $k = 1$, the inequality $\sum_{k=1}^{N} \frac{1}{k} + \sum_{k=1}^{N+1} \frac{1}{k} \le 2 \log(2N+1)$ fails for the odd primes $p = 5$ ($N = 2$: $\frac{10}{3} > 2 \log 5$, proved in `Papers.arxiv_2609_24082.harmonicSum_two_add_three_gt_two_log_five`) and $p = 7$ ($N = 3$: $\frac{47}{12} > 2 \log 7$, proved in `Papers.arxiv_2609_24082.harmonicSum_three_add_four_gt_two_log_seven`) in `CotangentBound.lean`.
- **Repair**: Keeping the exact shifted lower index $k = 2$, the inequality
  $$\sum_{k=1}^{N}\frac{1}{k} + \sum_{k=2}^{N+1}\frac{1}{k} \le 2 \log(2N + 1)$$
  holds for every $N \ge 1$ (`Papers.arxiv_2609_24082.harmonicSum_add_tail_le_two_log`), and the statement of Lemma 2.2 (including equation (2.5)) holds verbatim (`Papers.arxiv_2609_24082.lehmerMixedAbsSum_le_refined`, `Papers.arxiv_2609_24082.lehmerMixedAbsSum_le`, `Papers.arxiv_2609_24082.lehmerMixedAbsSum_lt_coarse`).
