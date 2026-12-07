# Improved Bound on Symmetric Differences of Intersecting Families (`arXiv:2606.20043`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of all definitions, claims, lemmas, and theorems in Lihua Feng, Zejun Huang,
Qifan Wang, and Yongjiang Wu, *Improved bound on symmetric differences of intersecting families*
(`arXiv:2606.20043`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Scope

- **Axioms**: Every theorem in `Papers.arxiv_2606_20043` is proved strictly under standard Lean
  axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms and no megatheorems.
  In particular, the cited Section 2 tools — Lovász's Kruskal–Katona theorem (Theorem 2.1), the
  Katona–Lovász cross-intersecting shadow bound (Theorem 2.2), and the Frankl–Kiselev–Kupavskii
  concentration inequality (Theorem 2.3) — are all proved under standard Lean axioms.
- **Main theorem (`theorem_M1`)**: For every intersecting $k$-uniform family
  $\mathcal{F} \subseteq \binom{[n]}{k}$ with $k \ge 50$ and $n \ge 100 k \ln k$,
  $$
  |\mathcal{SD}(\mathcal{F})| \le \sum_{\ell=0}^{k-1} \binom{n-1}{2\ell},
  $$
  with equality if and only if $\mathcal{F} \subseteq \mathcal{S}_x$ and
  $|\mathcal{SD}(\mathcal{F})| = |\mathcal{SD}(\mathcal{S}_x)|$ for some $x \in [n]$.
- **Open conjecture**: The Frankl–Kiselev–Kupavskii conjecture (Conjecture 1.1, `wqf1.tex:107-112`)
  is recorded as the `Prop` definition `Papers.arxiv_2606_20043.fkkConjecture` for reference; no
  result in this formalization assumes it.
- **Minor boundary repair**: One boundary sign issue in the real-binomial inequality of Claim 3.2
  (`wqf1.tex:367-372`, when $2k - 1 - |A| < \sqrt{k}$ and $\sqrt{k} \notin \mathbb{N}$) is
  documented with a formal counterexample and adjusted formulation in `## Formalization Notes`;
  Claim 3.3, Lemma 3.1, and Theorem 1.2 hold verbatim. Lemma 4.2 (`lemma_lem4`) is proved in
  slightly greater generality for all $n \ge 100 k \ln k$ ($k \ge 50$) without requiring the upper
  bound $n < 60 k^{3/2}$, using direct integer-index product reindexing in place of real-index
  Gamma binomial notation.

## Module Map

- `Papers/arxiv_2606_20043.lean`: Umbrella export for `Papers.arxiv_2606_20043`.
- `Papers/arxiv_2606_20043/Defs.lean`: Core set-family definitions (`fullStar`, `symmDiffSet`,
  `levelSlice`, `sectionFamily`, `avoidFamily`, `linkElem`, `avoidElem`, `shade`, `shadowLevel`,
  `fkkConjecture`), full-star symmetric-difference counts (`card_symmDiffSet_fullStar`,
  `card_symmDiffSet_le_of_isStarFamily`), shade/shadow/diversity lemmas, and shared lower bounds
  `(3.1)`–`(3.3)` (`card_symmDiffSet_top_lower`, `card_shade_lower`,
  `density_symmDiffSet_top_lower`).
- `Papers/arxiv_2606_20043/Tools.lean`: Section 2 tools — `theorem_L79` (Theorem 2.1),
  `theorem_cros` (Theorem 2.2), and `theorem_concen` / `card_avoidFamily_concentration`
  (Theorem 2.3, proved via reverse-martingale / Freedman-style concentration).
- `Papers/arxiv_2606_20043/Estimates.lean`: Analytic and numerical inequalities, including
  Lemma 4.3 (`lemma_le5`, parts 1–3) and Section 3 exponential/harmonic bounds.
- `Papers/arxiv_2606_20043/LargeRangeLem1.lean`: Section 3.2 — `claim_cl1`, `claim_cl2_of_ge_sqrt`,
  `claim_cl2_empty_of_lt_sqrt`, `claim_cl2_ceil`, `claim_cl2_literal_counterexample`, `claim_cl3`,
  and `lemma_lem1` (Lemma 3.1).
- `Papers/arxiv_2606_20043/LargeRangeLem2.lean`: Section 3.3 — `claim_cl4`, `claim_cl6`,
  `lemma_lem2` (Lemma 3.2), `card_symmDiffSet_lt_of_diversity_pos_large`, and `theorem_M1_large`
  (Theorem 1.2 for $n \ge 60 k^{3/2}$).
- `Papers/arxiv_2606_20043/LogRangeLem3.lean`: Section 4.2 — `lemma_lem3` (Lemma 4.1).
- `Papers/arxiv_2606_20043/LogRangeLem4.lean`: Section 4.3 — `lemma_lem4` (Lemma 4.2, generalized
  to all $n \ge 100 k \ln k$) and `theorem_M1_log` (strict bound for non-star families in
  $100 k \ln k \le n < 60 k^{3/2}$).
- `Papers/arxiv_2606_20043/Main.lean`: Theorem 1.2 (`theorem_M1`) over the full range
  $n \ge 100 k \ln k$, $k \ge 50$, full-carrier Claim 3.2 counterexample
  (`claim_cl2_full_counterexample`), and intended-domain non-vacuity witnesses
  (`theorem_M1_nonvacuous_star`, `theorem_M1_nonvacuous_log_nonstar`,
  `theorem_M1_nonvacuous_large_nonstar`).

## Formalization Notes

Source: Lihua Feng, Zejun Huang, Qifan Wang, and Yongjiang Wu,
*Improved bound on symmetric differences of intersecting families* (`arXiv:2606.20043`,
`wqf1.tex`).

### 1. Claim 3.2 (`\ref{cl2}`, `wqf1.tex:367-372`): Boundary Sign of Real-Argument Binomial Coefficient

**Source statement (`wqf1.tex:367-372`)**: In Section 3.2, with $n \ge 60 k^{3/2}$, $k \ge 50$,
$m = n - 2k + 1$, and $F' \in \mathcal{F}' = \nabla^{2k-1}\mathcal{F}$ (with index $i \in F'$
labeled $1$ satisfying Claim 3.1), Claim 3.2 states that for every $A \subseteq F'$ with
$1 \notin A$,
$$
|\mathcal{F}'(A, F')| \le \binom{m - \sqrt{k}}{m - 2k + 1 + |A|}.
$$

**Discrepancy**: For real $x$ and integer $r \ge 0$, the falling-factorial binomial coefficient
$\binom{x}{r} = \frac{1}{r!}\prod_{j=0}^{r-1}(x - j)$ (`Ring.choose x r`) can be strictly negative
when $r > x + 1$ and $x \notin \mathbb{Z}$. Taking $r = m - 2k + 1 + |A|$, the condition
$2k - 1 - |A| < \sqrt{k}$ puts $r - 1 > m - \sqrt{k}$. For example, at $k = 50$, $n = 24000$
($n \ge 60 k^{3/2}$), $m = 23901$, and $|A| = 93 \le 2k - 2 = 98$, we have
$m - \sqrt{50} \in (23893, 23894)$ and $r = 23895$, so the last factor $(m - \sqrt{50} - 23894)$
is strictly negative while the preceding $23894$ factors are strictly positive, yielding
$\binom{m - \sqrt{50}}{23895} < 0$. Meanwhile, every family cardinality satisfies
$|\mathcal{F}'(A, F')| \ge 0$ (in fact $|\mathcal{F}'(A, F')| = 0$ in this boundary regime).

**Formal disproof (under standard Lean axioms)**:
- `Papers.arxiv_2606_20043.claim_cl2_literal_counterexample` (`LargeRangeLem1.lean`): proves
  explicitly that $k = 50$, $n = 24000$, $m = 23901$, $a = 93$ satisfy $50 \le k$,
  $60 k \sqrt{k} \le n$, $a \le 2k - 2$, and
  `Ring.choose (m - Real.sqrt k) (m - 2 * k + 1 + a) < 0`.
- `Papers.arxiv_2606_20043.claim_cl2_full_counterexample` (`Main.lean`): constructs a full
  intersecting $50$-uniform family $\mathcal{F} = \mathcal{S}_0 \subseteq \binom{[24000]}{50}$
  satisfying all standing hypotheses of Section 3.2 (including
  $|\mathcal{SD}(\mathcal{F})| \ge \sum_{\ell=0}^{k-1}\binom{n-1}{2\ell}$), obtains $F' \in
  \mathcal{F}'$, $i \in F'$, and $\mathcal{E}_i$ satisfying Claim 3.1, and exhibits a subset
  $A \subseteq F' \setminus \{i\}$ with $|A| = 93$ for which
  `¬ ((#(sectionFamily (shade (2 * k - 1) ℱ) A F') : ℝ) ≤ Ring.choose (m - Real.sqrt k) (m - 2 * k + 1 + #A))`.

**Repair and downstream impact**:
- For $2k - 1 - |A| \ge \sqrt{k}$, the literal real-binomial inequality holds verbatim
  (`Papers.arxiv_2606_20043.claim_cl2_of_ge_sqrt`).
- For $2k - 1 - |A| < \sqrt{k}$, the section family is empty, i.e.
  $\mathcal{F}'(A, F') = \emptyset$ (`Papers.arxiv_2606_20043.claim_cl2_empty_of_lt_sqrt`).
- Replacing $\sqrt{k}$ by its integer ceiling $r_0 = \lceil \sqrt{k} \rceil$ gives the uniform
  natural-number bound
  $|\mathcal{F}'(A, F')| \le \binom{m - \lceil\sqrt{k}\rceil}{m - 2k + 1 + |A|}$ for all
  $A \subseteq F' \setminus \{i\}$ (`Papers.arxiv_2606_20043.claim_cl2_ceil`), which via
  Chu–Vandermonde and monotonicity of `Ring.choose` yields Claim 3.3
  (`Papers.arxiv_2606_20043.claim_cl3`), Lemma 3.1 (`Papers.arxiv_2606_20043.lemma_lem1`),
  and Theorem 1.2 (`Papers.arxiv_2606_20043.theorem_M1`) verbatim for real $\sqrt{k}$.

## Source & Attribution

- **Title**: *Improved bound on symmetric differences of intersecting families*
- **Author(s)**: Lihua Feng, Zejun Huang, Qifan Wang, Yongjiang Wu
- **Copyright**: Copyright © 2026 Lihua Feng, Zejun Huang, Qifan Wang, Yongjiang Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.20043 (`arXiv:2606.20043v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
