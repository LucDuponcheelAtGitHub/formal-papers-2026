# Submultiplicative Polynomials in Combinatorics (`arXiv:2607.11568`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Krystian Gajdzica, Bernhard Heim, Markus Neuhauser, Błażej Żmija
- **Source**: *Submultiplicative Polynomials in Combinatorics*, `arXiv:2607.11568v1` (compiled manuscript `GHNZ_09072026.tex`; published in *The Ramanujan Journal*, 2026, DOI `10.1007/s11139-026-01475-6`)

## Formalization Notes

Source checked: compiled text of `GHNZ_09072026.tex` (`arXiv:2607.11568`, DOI `10.1007/s11139-026-01475-6`). All Lean counterexamples and amended statements below live in `Papers/arxiv_2607_11568/ErrataCounterexamples.lean` (under `namespace Papers.«arxiv_2607_11568»`) and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Off-by-one index in the recalled Bryan–Fulman commuting-permutation formula (Section 4.1, line 643)

- **Source statement**: In Section 4.1 (lines 639–643), after recalling the generating-series identity
  $$\sum_{n=0}^{\infty} P_n^{\lambda_\ell}(x) q^n = \prod_{n=1}^{\infty} \frac{1}{(1 - q^n)^{x \lambda_{\ell-1}(n)}} = \exp\left( x \sum_{n=1}^{\infty} \lambda_\ell(n) \frac{q^n}{n} \right) \qquad (\ell \ge 1),$$
  the text states $P_n^{\lambda_\ell}(1) = \# C_{\ell, n} / n!$, where $C_{\ell, n} \subseteq S_n^\ell$ is the set of pairwise commuting $\ell$-tuples in $S_n$.
- **Note**: The index $\ell$ is shifted by $1$. Setting $x = 1$ in the Bryan–Fulman generating function for $C_{\ell, n}$ matches $\lambda_{\ell - 1}$ rather than $\lambda_\ell$ (for instance, at $\ell = 1$, $C_{1, n} = S_n$ has $\# C_{1, n}/n! = 1 = P_n^{\lambda_0}(1)$, whereas $P_n^{\lambda_1}(1) = p(n)$ is the integer partition function).
- **Lean counterexample**: `Papers.arxiv_2607_11568.errata_bryan_fulman_shift_counterexample` verifies on `Equiv.Perm (Fin 2)` that $\# C_{1, 2} / 2! = 1 \ne 2 = P_2^{\lambda_1}(1)$ and $\# C_{2, 2} / 2! = 2 \ne 4 = P_2^{\lambda_2}(1)$.
- **Formalized statement**: `Papers.arxiv_2607_11568.errata_bryan_fulman_shift_repaired` (and `Papers.arxiv_2607_11568.card_commutingPermTuples_div_factorial_eq_darcaisPoly`) establishes $\# C_{\ell, n} / n! = P_n^{\lambda_{\ell - 1}}(1)$ for all $\ell \ge 1$ and $n \ge 0$ (equivalently, $P_n^{\lambda_\ell}(1) = \# C_{\ell + 1, n} / n!$).

### 2. Strict inequality at $n = 1$ in the power-sum divisor bound (Section 4.1, line 670)

- **Source statement**: In Section 4.1 (lines 669–676), the proof states
  $$n^d \le \sigma_d(n) \le n^d + n^d \int_1^n \frac{\mathrm{d}x}{x^d} = \frac{n}{d - 1}(d n^{d - 1} - 1) < n^{d + 1}$$
  for $n \in \mathbb{N}$ ($\mathbb{N}_{\ge 1}$) and $d \in \mathbb{N}_{\ge 2}$.
- **Note**: At $n = 1$, both $\sigma_d(1) = 1$ and $\frac{1}{d - 1}(d \cdot 1^{d - 1} - 1) = 1$ equal $1^{d + 1} = 1$, so the strict inequality `<` does not hold at $n = 1$. (Strict inequality holds for $n \ge 2$, and non-strict $\le n^{d + 1}$ is all that Theorem 1.1 requires.)
- **Lean counterexample**: `Papers.arxiv_2607_11568.errata_sigma_strict_at_one_counterexample` proves that for every $d \ge 2$, both the bound and $\sigma_d(1)$ equal $1^{d + 1} = 1$.
- **Formalized statement**: `Papers.arxiv_2607_11568.errata_sigma_integral_bound_repaired` (alongside `Papers.arxiv_2607_11568.sigma_le_pow_succ` and `Papers.arxiv_2607_11568.sigma_lt_pow_succ`) proves $\sigma_d(n) \le \frac{n}{d - 1}(d n^{d - 1} - 1) \le n^{d + 1}$ for all $d \ge 2$ and $n \ge 1$, with strict inequality on both when $n \ge 2$.

### 3. Fixed-$n$ vs. global equality condition in Lemma 2.3 (Section 2.1, line 318)

- **Source statement**: Lemma 2.3 (lines 313–319) states that for a sequence $(g(n))_{n \ge 1}$ with $g(n) \ge 1$ for all $n \ge 1$, $P_n^g(x) \ge P_n^{\psi_0}(x)$ for every $n \in \mathbb{N}$ and $x > 0$ "with the equality only for $g \equiv \psi_0$."
- **Note**: Since $P_n^g(x)$ depends only on $g(1), \dots, g(n)$, equality at a fixed $n \ge 1$ holds whenever $g(k) = 1$ for $1 \le k \le n$, even if $g(k) > 1$ for some $k > n$. For instance, at $n = 1$, every normalized sequence satisfies $P_1^g(x) = x = P_1^{\psi_0}(x)$ regardless of $g(2)$. The conclusion $g \equiv \psi_0$ requires equality to hold simultaneously for all $n \ge 1$.
- **Lean counterexample**: `Papers.arxiv_2607_11568.errata_lemma_psi_zero_fixed_n_counterexample` constructs, for any $n \ge 1$ and $x > 0$, the normalized sequence $g(k) := \text{if } k = n + 1 \text{ then } 2 \text{ else } 1$, which satisfies $g(1) = 1$, $g(k) \ge 1$ for all $k \ge 1$, and $P_n^g(x) = P_n^{\psi_0}(x)$ while $g(n + 1) = 2 \ne \psi_0(n + 1)$.
- **Formalized statement**: `Papers.arxiv_2607_11568.errata_lemma_psi_zero_repaired_prefix` (`Papers.arxiv_2607_11568.eval_darcaisPoly_eq_psiSeq_zero_iff`) gives the exact pointwise characterization $P_n^g(x) = P_n^{\psi_0}(x) \iff \forall k \in [1, n], g(k) = 1$, and `Papers.arxiv_2607_11568.errata_lemma_psi_zero_repaired_global` (`Papers.arxiv_2607_11568.forall_eval_darcaisPoly_eq_psiSeq_zero_iff`) proves $(\forall n \ge 1,\ P_n^g(x) = P_n^{\psi_0}(x)) \iff \forall k \ge 1,\ g(k) = 1$.

### Minor Editorial Note

- In Section 1 (line 241), the sentence *"This implies that the sequence of $k$-regular and $k$-colored partitions is submultiplicative for all $k > 1$ and $r \ge 3$"* contains a letter typo (`$k$-colored` for `$r$-colored`, matching $P_n^{g^{(k)}}(r)$ in the preceding sentence). The formalization proves the intended statement for $k$-regular $r$-colored partitions (`Papers.arxiv_2607_11568.kRegularColoredPartition_submultiplicative`, $k > 1$ and $r \ge 3$).

## Source & Attribution

- **Title**: *Submultiplicative Polynomials in Combinatorics*
- **Author(s)**: Krystian Gajdzica, Bernhard Heim, Markus Neuhauser, Błażej Żmija
- **Copyright**: Copyright © 2026 Krystian Gajdzica, Bernhard Heim, Markus Neuhauser, Błażej Żmija (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.11568 (`arXiv:2607.11568`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This Lean 4 formalization covers all formalizable definitions, lemmas, propositions, theorems, and corollaries in Sections 1–5 of the compiled manuscript `GHNZ_09072026.tex` (excluding `%`-commented remarks and `\iffalse` blocks). All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.

The formalization models all objects on canonical mathematical types: generalized D'Arcais polynomials `P_n^g(X)` as elements of `Polynomial A` over commutative `\mathbb{Q}`-algebras (including `Polynomial ℝ`), associated Laguerre polynomials via `Polynomial.genLaguerre`, formal generating series via `PowerSeries`, arithmetic divisor functions via `ArithmeticFunction`, commuting permutation tuples `C_{\ell, n}` via `Fin ℓ → Equiv.Perm (Fin n)`, and partition/overpartition counts via `Combinatorics.ColoredPartition`, `Combinatorics.weightedPartitionCount`, and `Nat.Partition.overpartitionCount`.

Three minor compiled-source statement discrepancies—most notably an off-by-one index shift in the recalled Bryan–Fulman formula (`P_n^{\lambda_\ell}(1) = \#C_{\ell,n}/n!` vs. the true identity `#C_{\ell,n}/n! = P_n^{\lambda_{\ell-1}}(1)`)—are documented in `## Formalization Notes` with compiling counterexamples and amended theorems in `ErrataCounterexamples.lean`.

## Section-to-Module Mapping

| Source Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1 (Eq. 1.1, 1.3), Sec. 2 (Lem. 2.1, Subsec. 2.1–2.2: Eq. 2.2, Cor. 2.2, Lem. 2.3, Laguerre link) | `DarcaisPolynomials.lean` | `IsSubmultiplicativeSeq`, `darcaisPoly`, `degree_darcaisPoly`, `leadingCoeff_darcaisPoly`, `derivative_darcaisPoly`, `psiSeq`, `darcaisPoly_psiSeq_zero`, `darcaisPoly_psiSeq_zero_submultiplicative`, `darcaisPoly_psiSeq_zero_mul_eq_iff`, `darcaisPoly_psiSeq_zero_le`, `eval_darcaisPoly_eq_psiSeq_zero_iff`, `genLaguerre_mul_add_two`, `darcaisPoly_psiSeq_one_eq_genLaguerre` |
| Sec. 3 (Thm. 3.1, Lem. 3.2–3.4) & Sec. 1 Thm. 1.1 (`thm:main`) | `GeneralCriterion.lean` | `maxQuotientRatio`, `SatisfiesMaxQuotientBound`, `darcaisPoly_submultiplicative_at`, `darcaisPoly_submultiplicative_of_ge`, `maxQuotientRatio_le_of_pow_bounds`, `mainSubmultiplicativeCutoff`, `add_one_pow_le_eval_darcaisPoly`, `darcaisPoly_submultiplicative_of_pow_bounds`, `darcaisPoly_submultiplicative_of_pow_bounds_ge_four` |
| Sec. 4.1 (`\lambda_\ell` growth bounds & commuting permutation tuples `C_{\ell,n}`) | `CommutingPermutations.lean` | `iteratedDivisorSum`, `iteratedDivisorArithFn_isMultiplicative`, `pow_le_iteratedDivisorSum`, `iteratedDivisorSum_le_pow_succ`, `commutingPermTuples`, `natCard_addSubgroup_index_eq`, `card_commutingPermTuples_div_factorial_recurrence` |
| Sec. 4.1–4.3 (Cor. 4.2, Cor. 4.3, Rem. 4.1, Cor. 4.4, overpartitions & Thm. of Li) | `DivisorAndPartitionApplications.lean` | `pow_le_sigma`, `sigma_le_pow_succ`, `darcaisPoly_sigma_two_eval_one_eq_planePartition`, `darcaisPoly_sigma_submultiplicative`, `eval_natCast_darcaisPoly_iteratedDivisorSum_eq_card_coloredPartition`, `darcaisPoly_iteratedDivisorSum_series_eq_tprod`, `mk_eval_darcaisPoly_iteratedDivisorSum_eq_subst_exp`, `card_commutingPermTuples_div_factorial_eq_darcaisPoly`, `darcaisPoly_iteratedDivisorSum_submultiplicative`, `darcaisPoly_psiSeq_submultiplicative`, `overpartitionDivisorWeight`, `halfOverpartitionDivisorWeight`, `eval_one_darcaisPoly_overpartitionDivisorWeight`, `darcaisPoly_overpartition_submultiplicative`, `overpartitionCount_submultiplicative` |
| Sec. 1 Thm. 1.2 (`thm:main 2`), Rem. 1.3, `k`-regular `r`-colored partitions, Sec. 5 (Rem. 5.1) | `BoundedSigmaCriterion.lean` | `sigma_one_le_mul_one_add_log`, `subsetDivisorSum`, `SatisfiesSmallSigmaConditions`, `choose_add_two_ge_max_sigma`, `two_mul_one_add_log_le_choose_add_two`, `two_mul_one_add_log_le_choose_add_three`, `satisfiesSmallSigmaConditions_of_two_ge_two_or`, `darcaisPoly_submultiplicative_of_le_sigma_ge_three`, `darcaisPoly_submultiplicative_of_le_sigma_ge_four`, `kRegularWeight`, `kRegularColoredPartition_submultiplicative`, `kRegularColoredPartition_card_mul_le` |
| Compiled-source discrepancy witnesses, repairs, & intended-domain non-vacuity | `ErrataCounterexamples.lean` | `errata_bryan_fulman_shift_counterexample`, `errata_bryan_fulman_shift_repaired`, `errata_sigma_strict_at_one_counterexample`, `errata_sigma_integral_bound_repaired`, `errata_lemma_psi_zero_fixed_n_counterexample`, `intended_domain_joint_witness_theorem_main`, `intended_domain_joint_witness_theorem_main_two` |
