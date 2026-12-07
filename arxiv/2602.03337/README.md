# Vigemers: on the number of $k$-mers sharing the same XOR-based minimizer

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2602.03337v1` inside `namespace Papers.arxiv_2602_03337` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record two statement discrepancies encountered while formalizing the compiled LaTeX
source of Florian Ingels, Antoine Limasset, Camille Marchet, and Mikaël Salson, *Vigemers: on the
number of $k$-mers sharing the same XOR-based minimizer* (`arXiv:2602.03337v1`,
https://arxiv.org/abs/2602.03337), together with concrete counterexamples and the repaired
statements proved under standard Lean axioms in `namespace Papers.arxiv_2602_03337`.

---

### 1. Typographical Sign in the Small-Postmer Inner Recurrence (Lemma 5)

- **Source location**: `postmers.tex`, lines 7–11
  (Section 4.1, Lemma 5, citing Proposition 7 of Ingels, Marchet, and Salson (2024)).
- **Note**: For $0 < i < \beta \le m - 1$, the displayed recurrence writes
  $P_{i'}(\beta + \mathbf{T}_i(a) + 1)$ inside the double sum:
  $$P_i(\beta) = |\Sigma_D^{=0}(i)| \cdot P(\beta - (i + 1)) +
    \sum_{a \in \Sigma_D^{\neq 0}(i)}
      \sum_{i' = i - \mathbf{T}_i(a) + 2}^{\beta - \mathbf{T}_i(a) + 1}
        P_{i'}(\beta + \mathbf{T}_i(a) + 1).$$
  Because dropping the leading $\mathbf{T}_i(a) - 1$ characters of a length-$\beta$ postmer leaves a
  postmer of length $\beta - \mathbf{T}_i(a) + 1$ (matching the upper summation bound
  $\beta - \mathbf{T}_i(a) + 1$ and the antemer analogue in Proposition 2), the argument of
  $P_{i'}$ should have a minus sign rather than a plus sign.
- **Concrete counterexample**: `Papers.arxiv_2602_03337.erratum_postmers_small_values`
  (`Counterexamples.lean`) on the four-letter DNA alphabet `DNABase` with $m = 3$,
  $w = \mathrm{ACA}$, $\gamma = \mathrm{AAA}$, $i = 1$, and $\beta = 2$ ($0 < 1 < 2 \le 2$):
  the true count is $P_1(2) = 3$, whereas the displayed formula with $\beta + \mathbf{T}_1(a) + 1$
  evaluates $2 + P_1(5) \ge 4 > 3$.
- **Formalized statement**: `Papers.arxiv_2602_03337.postmerCountPrefix_small`
  (`PostmerEdgeCases.lean`) proves the recurrence with $P_{i'}(\beta - \mathbf{T}_i(a) + 1)$ for all
  $0 < i < \beta < m$.

---

### 2. Threshold Condition in the Postmer Transition Alphabet $L_i(\beta)$ (Lemma 8 and Proposition 3)

- **Source location**: `postmers.tex`, lines 49–57
  (Section 4.2, Lemma 8 and Proposition 3).
- **Note**: In Section 4.2 (`postmers.tex`, lines 28–43), a candidate postmer
  $z = a_1 \cdots a_i b_{i+1} \cdots b_\beta$ ($\beta > m$, $1 \le i \le m$) must satisfy:
  1. $b_{i+1} \in \Sigma_{i+1}$ (from $j = 1$ since $\beta > m$);
  2. $b_{i+1} \in \Sigma_1 \cup \{a_1\}$ when $\beta \ge m + i$; and
  3. for $2 \le j \le i$ with $\mathbf{R}_{i,j}^= = 1$,
     $b_{i+1} \in \Sigma_{i-j+2} \cup \{a_{i-j+2}\}$ when $\beta \ge m - 1 + j$.

  However, Lemma 8 rewrites these constraints via the single index set
  $$L_i(\beta) = \left\{ l \in \{1\} \cup \{i - j + 2 : (2 \le j \le m) \wedge \mathbf{R}_{i,j}^=\}
    : \widetilde{\mathbf{T}}_i(a_l, \beta) \neq 0 \right\}.$$
  Aside from the typographical upper limit $2 \le j \le m$ in place of $2 \le j \le i$, when $w$
  contains repeated letters ($a_{i-j+2} = a_{i-j'+2}$ for $2 \le j' < j \le i$ with
  $\mathbf{R}_{i,j}^= = \mathbf{R}_{i,j'}^= = 1$, or $a_1 = a_{i-j'+2}$), the minimum in
  $\mathbf{T}_i(a_l)$ selects the smaller index $j' < j$. Consequently, when
  $m - 1 + j' \le \beta < m - 1 + j$ (or $m - 1 + j' \le \beta < m + i$ for $l = 1$),
  $\widetilde{\mathbf{T}}_i(a_l, \beta) = j' \neq 0$ even though the $m$-mer starting at position
  $j$ (or at position $i + 1$) does not fit inside a word of length $\beta$, over-constraining
  $b_{i+1}$ and undercounting $P_i(\beta)$ in Proposition 3.
  In addition, in line 53 of `postmers.tex`, the partition of $\Sigma_P(i, \beta)$ into
  $\Sigma_P^{=0}(i, \beta)$ and $\Sigma_P^{\neq 0}(i, \beta)$ tests $\widetilde{\mathbf{T}}_i(a, \beta)$
  on the candidate letter $a \in \Sigma_P(i, \beta)$ (matching Proposition 3, line 56) rather than $a_l$.
- **Concrete counterexamples**: `Papers.arxiv_2602_03337.erratum_postmers_letters_possible` and
  `Papers.arxiv_2602_03337.erratum_postmers_general_case` (`Counterexamples.lean`) on `DNABase`
  with $m = 5$, $w = \mathrm{ACACA}$, $\gamma = \mathrm{AAATA}$, $i = 5$, and $\beta = 7$
  (satisfying $5 < 7$, $1 \le 5 \le 5$, $7 \le 5 + \beta_{\max}(w, \gamma, 10) = 10$, and
  $7 \le \beta_{\max}(w, \gamma, 15) = 10$):
  - $z = \mathrm{ACACAAA}$ is a valid postmer of length $7$ sharing a prefix of length $5$ with
    $w$, yet its sixth letter $b_6 = \mathrm{A}$ is excluded from the published
    $\Sigma_P(5, 7)$ because $a_2 = a_4 = \mathrm{C}$ yields
    $\mathbf{T}_5(\mathrm{C}) = 3$ and $\widetilde{\mathbf{T}}_5(\mathrm{C}, 7) = 3 \neq 0$,
    activating $l = 5 - 5 + 2 = 2$ despite $\beta = 7 < m - 1 + 5 = 9$.
  - For the same parameters, the true count is $P_5(7) = 8$, whereas the recurrence evaluated over
    the published $\Sigma_P(5, 7)$ gives $4 \neq 8$.
- **Amended theorems**: `Papers.arxiv_2602_03337.postmerAlphabet` (`PostmerAlphabet.lean`)
  imposes the exact per-$m$-mer existence thresholds $\beta \ge m + i$ (for $l = 1$) and
  $\beta \ge m - 1 + j$ (for $2 \le j \le i$ with $\mathbf{R}_{i,j}^= = 1$) derived in
  `postmers.tex` lines 40–43, and `Papers.arxiv_2602_03337.postmer_next_letter_mem` and
  `Papers.arxiv_2602_03337.postmerCountPrefix_general` (`Postmers.lean`) prove the repaired
  membership and recurrence identities. `Papers.arxiv_2602_03337.postmerCountPrefix_general`
  (`Postmers.lean`) makes explicit the standing Section 4 range bound `β ≤ m + betaMax w γ k`
  (whereas `postmers.tex` line 1 writes `β ≤ β_max` for `β ≤ m + β_max`);
  `Papers.arxiv_2602_03337.postmerCountPrefix_general_of_no_autocorrLt` (`Postmers.lean`) and
  `Papers.arxiv_2602_03337.buildPostmerTable_correct` (`DynamicProgramming.lean`) hold
  unconditionally for all `βmax : ℕ` (with `buildPostmerTable` detecting active
  $\mathbf{R}_{i,j}^< = 1$ in the `2..i` pass).

## Source & Attribution

- **Title**: *Vigemers: on the number of $k$-mers sharing the same XOR-based minimizer*
- **Author(s)**: Florian Ingels, Antoine Limasset, Camille Marchet, Mikaël Salson
- **Copyright**: Copyright © 2026 Florian Ingels, Antoine Limasset, Camille Marchet, Mikaël Salson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.03337 (`arXiv:2602.03337v1`); arXiv cs.DM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Open Conjecture (Section 6)**: The open complexity conjecture in Section 6 (`future.tex`,
  lines 3–7) for coordinatewise word maps $g(a_1 \cdots a_m) = g_1(a_1) \cdots g_m(a_m)$ is stated
  as the `Prop` definition `CoordinateVigeminComplexityConjecture` in `CoordinateMinimizers.lean`
  over a bounds-checked unit-cost oracle RAM (`RamStmt`, `RamMachine`, `ramExec`). Matching
  `future.tex` lines 3–7 ($O(|\Sigma| \cdot km^2)$ time and $O(km)$ space), it requires
  `st.space ≤ Cs * (k * m)` uniformly in alphabet size `σ` (whereas Theorem 5.1's concrete-table
  `dpPiCountCells_isBigO` bounds space for fixed alphabet `α` with the `|\Sigma|` precomputed
  tables).
- **On-the-fly Bounds in Preprocessing (Appendix A.1)**: `computePreprocessTablesWithCost`
  (`Preprocessing.lean`) computes $i_{\max}$ and $\beta_{\max}$ on the fly during the single
  $(m+1) \times (m+1)$ construction pass of $\mathbf{R}$, matching `appendix.tex` line 30.
- **Statement Discrepancies and Repairs**: Two postmer recurrence discrepancies in
  `arXiv:2602.03337v1` (in Lemma 5 and in Lemma 8 / Proposition 3) are documented
  in `## Formalization Notes`, witnessed by compiling counterexamples in `Counterexamples.lean`, and proved in
  amended form in `PostmerEdgeCases.lean`, `PostmerAlphabet.lean`, and `Postmers.lean`.
- **Empirical Figures and Regressions**: Empirical bucket-size plots and numerical log-linear
  regressions that state no mathematical theorems — Figure 1 (`computation.tex`, lines 12–21),
  Appendix B (`appendix.tex`, lines 44–53, Figure 2), and Appendix C (`appendix.tex`, lines 55–72,
  Figure 3) — are empirical illustrations outside the theorem scope. Table 1 (`vigemer.tex`)
  and the lexicographical, alternating, and anti-lexicographical key-order
  constructions are formalized in `DNAAlphabet.lean`.

## Module Map

| Module | Source Coverage (`arXiv:2602.03337v1`) | Principal Declarations |
|:--- |:--- |:--- |
| `Preliminaries.lean` | Section 2.1 (`vigemer.tex`) | Boolean-group alphabets (`exists_booleanGroup_of_equiv`, `exists_card_eq_two_pow`), `wordXor`, `lcp`, `factorAt` |
| `VigeminBasics.lean` | Sections 2.1–2.2 (Definitions 1 and 3) | `vigemers`, `vigemin`, `vigemin_eq_iff`, `keyXorLt`, `keyXorLt_injective`, `nonempty_vigemerOrders_equiv_fin`, `piCount`, `autocorr`, `specAlphabet` |
| `AntemerPostmerDecomp.lean` | Section 2.3 (Equation (1)) | `isAntemer`, `antemerCount`, `antemerCountPrefix`, `isPostmer`, `postmerCount`, `postmerCountPrefix`, `piCount_eq_sum_antemer_postmer` |
| `Reformulation.lean` | Section 2.3 (Equation (2), Proposition 1) | `antemerCountPrefix_eq_zero_of_autocorrLt`, `postmerCountPrefix_eq_zero_of_autocorrLt`, `iMax`, `betaMax`, `piCount_eq_sum_betaMax` |
| `AntemerBoundary.lean` | Section 3.1 (Lemmas 2–3) | `antemerCountPrefix_zero`, `antemerSuffixInd`, `antemerCountPrefix_self` |
| `PrefixLetterVec.lean` | Section 3.2 (Definition 6, Lemma 4) | `prefixLetterVec`, `antemerAlphabet`, `antemerAlphabetZero`, `antemerAlphabetNonzero`, `antemer_next_letter_mem` |
| `Antemers.lean` | Section 3.2 (Proposition 2) | `antemerCountPrefix_general` |
| `PostmerEdgeCases.lean` | Section 4.1 (Lemmas 5–7) | `postmerDisjointAlphabet`, `postmerCountPrefix_small_zero`, `postmerCountPrefix_small`, `postmerCountPrefix_small_self`, `postmerCountPrefix_m`, `postmerCountPrefix_m_self`, `postmerCountPrefix_zero_of_m_lt` |
| `PostmerAlphabet.lean` | Section 4.2 (Equation (3), Lemma 8) | `postmerNextLetterVec`, `postmerAlphabet`, `postmerAlphabetZero`, `postmerAlphabetNonzero`, `postmer_next_letter_mem` |
| `Postmers.lean` | Section 4.2 (Proposition 3) | `postmerCountPrefix_general_of_no_autocorrLt`, `postmerCountPrefix_general` |
| `ZArray.lean` | Appendix A.1 (Lemma 9) | `fastAutocorr`, `fastAutocorr_eq_autocorr`, `zArray`, `zArray_getElem`, `zArraySteps`, `zArraySteps_le` |
| `AlphabetIndexing.lean` | Appendix A (Lemmas 9 and 11) | `fastSuffixInd`, `fastSuffixInd_eq`, `alphArray`, `alphRank`, `intersectMaskWithInsert`, `partitionMaskByVec` |
| `Preprocessing.lean` | Appendix A.1 (Lemma 9) | `PreprocessTables`, `computePreprocessTablesWithCost`, `computePreprocessTables`, `preprocessSteps`, `preprocessCells` |
| `AntemerDP.lean` | Appendix A.2 (Lemma 10) | `evalSelfAntemer`, `AntemerDPTable`, `buildAntemerTableWithCost`, `buildAntemerTable`, `antemerDPSteps`, `antemerDPCells`, `buildAntemerTable_correct` |
| `DynamicProgramming.lean` | Section 5 & Appendix A.2 (Lemma 11, Theorem 5.1) | `PostmerDPTable`, `buildPostmerTableWithCost`, `buildPostmerTable`, `postmerDPSteps`, `postmerDPCells`, `buildPostmerTable_correct`, `dpPiCountWithCost`, `dpPiCount_eq_piCount` |
| `Complexity.lean` | Section 5 & Appendix A (Lemmas 9–11, Theorem 5.1) | `preprocessSteps_le`, `preprocessCells_le`, `preprocessCells_isBigO`, `antemerDPSteps_le`, `antemerDPCells_le`, `postmerDPSteps_le`, `postmerDPCells_isBigO`, `dpPiCountSteps_le`, `dpPiCountCells_isBigO` |
| `CoordinateMinimizers.lean` | Section 6 (`future.tex`) | `coordWordMap`, `coordVigemin`, `coordPiCount`, `coordPiCount_xor_eq_piCount`, `coordPiCount_orderIso`, `RamStmt`, `RamMachine`, `ramExec`, `CoordinateVigeminComplexityConjecture` |
| `DNAAlphabet.lean` | Section 2.1 (Table 1) & Joint Non-Vacuity | `DNABase`, `dnaEquiv`, `dna_xor_cayley_table`, `BitWord`, `dna_lex_vigemin_example`, `dna_alt_vigemin_example`, `dna_antilex_vigemin_example`, `intended_domain_nonvacuity` |
| `Counterexamples.lean` | Statement Discrepancy Witnesses | `erratum_postmers_small_values`, `erratum_postmers_letters_possible`, `erratum_postmers_general_case` |
