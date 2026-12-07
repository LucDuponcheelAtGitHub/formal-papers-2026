# An Exposition of Five Candidates Suffice for a Majority (`arXiv:2606.14666v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Moses Charikar, Prasanna Ramakrishnan, and Kangning Wang, *An Exposition of Five Candidates Suffice
for a Majority* (`arXiv:2606.14666v2`).

## Formalization Notes

1. **Section 3 proof sketch (`main.tex`, `arXiv:2606.14666v2`, line 414) — truncated constant in the recurrence supremum**:
   - **Compiled source claim**: In the proof sketch of Theorem `thm:apx-stable` (line 414), after
     establishing the recurrence $\alpha(k) \le \min_{1 \le \ell \le k,\, t \in [0, 1]} (1 - t +
     \alpha(k - \ell) \cdot t^\ell)$ with $\alpha(0) = 1$ (line 410), the source states that
     "Using the recurrence, we can show that $\sup_k \alpha(k) \cdot k \le 4.9108$" (and line 404
     informally refers to "$4.91$-stable committees").
   - **Note**: Let $\alpha_{\mathrm{rec}}$ be the exact recurrence sequence satisfying
     $\alpha_{\mathrm{rec}}(0) = 1$ and $\alpha_{\mathrm{rec}}(k) = \inf_{1 \le \ell \le k,\,
     t \in [0, 1]} (1 - t + \alpha_{\mathrm{rec}}(k - \ell) t^\ell)$ (`alphaRec`). Its asymptotic
     supremum is the transcendental constant $c^* = (u^*)^2 / (u^* - 1) \approx 4.91081496\ldots$,
     where $u^* \in [3.51286, 3.51287]$ solves $\exp(u - 1) = u^2$. Because $c^* > 4.9108$
     (`optimalStabilityConst_gt`), the recurrence inequality alone does not imply
     $k \cdot \alpha_{\mathrm{rec}}(k) \le 4.9108$ for all $k \ge 1$ (nor $\le 4.91$). Note that
     this concerns the recurrence upper bound $\alpha_{\mathrm{rec}}(k)$ deduced from line 410;
     the main theorem statement `thm:apx-stable` (line 401), which writes $\frac{4.910\dots}{k}$,
     is accurate with $c^* \in (4.9108, 4.91085)$.
   - **Formalized counterexample**: `Papers.arxiv_2606_14666.not_forall_nat_mul_alphaRec_le`
     (in `Papers/arxiv_2606_14666/RecurrenceLowerBound.lean`) proves
     `¬ ∀ k : ℕ, 1 ≤ k → (k : ℝ) * alphaRec k ≤ 49108 / 10000` by exhibiting $k = 10^{14}$ via
     the lower bound `alphaRecLower_le_alphaRec` (`not_forall_nat_mul_alphaRec_le_491` gives the
     corresponding refutation for `4.91`), and `Papers.arxiv_2606_14666.iSup_pnat_mul_alphaRec_eq`
     proves the exact supremum $\sup_{k \ge 1} k \cdot \alpha_{\mathrm{rec}}(k) = c^*$.
   - **Formalized statement**: Using the sharp recurrence bound `alphaRec_le_optimalStabilityConst_div`
     ($\alpha_{\mathrm{rec}}(k) \le c^* / k$) and `optimalStabilityConst_lt` ($c^* < 4.91085$),
     `Papers.arxiv_2606_14666.exists_committee_card_le_optimalStabilityConst_div` and
     `Papers.arxiv_2606_14666.exists_committee_card_le_approx_bound` prove that every finite
     nonempty election admits a committee $S$ of size at most $k \ge 1$ with beat fraction at
     most $c^* / k \le 4.91085 / k$.

## Source & Attribution

- **Title**: *An Exposition of Five Candidates Suffice for a Majority*
- **Author(s)**: Moses Charikar, Prasanna Ramakrishnan, Kangning Wang
- **Copyright**: Copyright © 2026 Moses Charikar, Prasanna Ramakrishnan, Kangning Wang (retained
  under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.14666 (`arXiv:2606.14666v2`); arXiv cs.GT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion
  `README.md` files are an AI-generated mathematical formalization adapted from the
  source preprint. No endorsement by or affiliation with the original authors or copyright holders
  is implied.

## Scope & Main Results

All formalizable definitions, lemmas, theorems, worked diagram examples (Figures 1 and 2), and
section arguments from `main.tex` and
`diagram-together.tex` are formalized unconditionally under
standard Lean axioms:

- **Section 1** (`Election.lean`, `Examples.lean`):
  - `prefersCommittee`, `committeeBeatFrac`, `IsCondorcetWinningSet`
  - `candidateRank`, `candidateUpperRank`, `candidateMinRankAbove`, and
    `candidateMinRankAbove_eq_candidateUpperRank` (Footnote 1)
  - Stochastic dominance comparisons against $\mathrm{Unif}(0, 1)$ (`pmf_rank_ge_le`,
    `pmf_rank_gt_le`, `pmf_upperRank_le_le`, `pmf_upperRank_gt_ge`, and explicit Lebesgue
    interval-volume bounds `pmf_rank_ge_le_volume`, `pmf_minRankAbove_gt_ge_volume`)
  - Concrete worked examples: 3-voter Condorcet cycle, Figure 1 (`fig1Dist`, `fig1Pref`), and
    Figure 2 (`fig2Pref`, including `{b, c}` and `{a, b}` winning sets and the threshold
    fractions $3/9 = 1 - t$ and $4/9 = t^2$)
- **Section 2** (`KeyLemma.lean`, `CommitteeBound.lean`):
  - Kakutani fixed-point theorem bridge on $\mathbb{R}^n$ (`kakutani_fixedPoint_euclidean`,
    proved via `PaperLib.Topology.FixedPoint.Kakutani`)
  - Key Lemma (`exists_pmf_rank_gt_le`, `exists_pmf_rank_gt_le_of_mem_Icc`) and its continuous
    non-decreasing extension (`exists_pmf_expectation_rank_le_integral`)
  - Probabilistic covering lemma (`exists_committee_uncovered_le`)
  - Closed-form optimization (`isLeast_one_sub_add_pow`, `min_one_sub_add_pow_eq`), the
    $k$-candidate bound (`exists_committee_card_le_min_bound`), and the five-candidate Condorcet
    winning set theorem (`exists_condorcetWinningSet_card_le_five`)
- **Section 3** (`CommitteeBound.lean`, `StabilityRecurrence.lean`, `StabilityPolynomials.lean`,
  `RecurrenceLowerBound.lean`, `ApproximatelyStable.lean`):
  - Asymptotic $\Theta((\log k)/k)$ growth of the one-shot bound
    (`one_sub_add_pow_min_ge_log_div`, `one_sub_add_pow_min_le_log_div`)
  - Optimal constant $c^* = (u^*)^2 / (u^* - 1) \in (4.9108, 4.91085)$, recurrence `alphaRec`,
    and sharp bound `alphaRec_le_optimalStabilityConst_div`
  - Analytical lower bound (`alphaRecLower_le_alphaRec`), exact recurrence supremum
    `iSup_pnat_mul_alphaRec_eq`, and counterexample at $k = 10^{14}$ to the truncated
    proof-sketch bound $k \cdot \alpha_{\mathrm{rec}}(k) \le 4.9108$ (see `## Formalization Notes`)
  - Worst-case election minimax `worstCaseStability`, recurrence inequality
    (`worstCaseStability_rec_le`), and the recursive approximately stable committee theorem
    (`exists_committee_card_le_optimalStabilityConst_div`, `exists_committee_card_le_approx_bound`)
