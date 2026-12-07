# Algebraic Proof of Completeness of a Positional Numeral System in the Normalized Mersenne Basis

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of E. Dyachenko, *Algebraic Proof of Completeness of a Positional Numeral System in the Normalized Mersenne Basis* (`arXiv:2609.25091v1`).

## Formalization Notes

Source inspected: E. Dyachenko, *Algebraic Proof of Completeness of a Positional Numeral System in the Normalized Mersenne Basis*, `arXiv:2609.25091v1` (`dyachenko_norm_mersenn_eng.tex`).

### 1. Upper Index of the Prefix Capacity Bound in Definition 3.3

- **Location (`arXiv:2609.25091v1`)**: Section 3.2, Definition 3.3 (*Canonical Form*, `dyachenko_norm_mersenn_eng.tex`, lines 161–171, Equation (15)), together with Section 4.2, Theorem 4.2 (lines 208–251, zero-padding step at line 217) and Section 4.3, Corollary 4.3 (*Lexicographic Prohibition Theorem*, lines 257–269, index $m + 1$ step at line 263).
- **Observation**: Definition 3.3 states the prefix condition $\sum_{j=1}^{k-1} a_j M_j < M_k$ for indices $k \le K$. In the proofs of Theorem 4.2 and Corollary 4.3, however, a finite decomposition of length $K$ is padded with zero digits above $K$ (or evaluated against the next basis element $M_{K+1}$ when $a_K = 2$), which requires the inequality also at $k = K + 1$, namely $x = \sum_{j=1}^K a_j M_j < M_{K+1}$. If Equation (15) is enforced only for $1 \le k \le K$, the positive integer $x = 5$ admits two distinct representations with nonzero leading coefficients:
  1. $K = 4$, $(a_1, a_2, a_3, a_4) = (0, 0, 0, 1)$, giving $1 \cdot M_4 = 5$, and
  2. $K = 3$, $(a_1, a_2, a_3) = (1, 0, 2)$, giving $1 \cdot M_1 + 0 \cdot M_2 + 2 \cdot M_3 = \frac{1}{3} + \frac{14}{3} = 5$, whose prefixes for $1 \le k \le 3$ satisfy $0 < \frac{1}{3} = M_1$, $\frac{1}{3} < 1 = M_2$, and $\frac{1}{3} < \frac{7}{3} = M_3$, while $a_3 = 2$ occurs alongside $a_1 = 1 \neq 0$.
- **Formalization**:
  - The literal $1 \le k \le K$ predicate is recorded as `Papers.arxiv_2609_25091.IsTruncatedCanonicalForm`, and the $x = 5$ counterexample is proved in `Papers.arxiv_2609_25091.errata_isTruncatedCanonicalForm_five_nonunique` (`Papers/arxiv_2609_25091/Uniqueness.lean`).
  - `Papers.arxiv_2609_25091.IsCanonicalForm x K a` imposes $\sum_{j=1}^{k-1} a_j M_j < M_k$ for $1 \le k \le K + 1$ (equivalently for all $k \ge 1$ under zero-padding, matching `IsCanonicalSeq` and `IsCanonicalFinsupp`), which is satisfied automatically by the greedy algorithm of Section 5 (`isCanonicalForm_greedyDigits`) and makes both Theorem 4.2 (`eq_of_isCanonicalForm`, `len_and_digits_eq_of_isCanonicalForm`, `isCanonicalFinsupp_unique`) and Corollary 4.3 (`IsCanonicalForm.eq_zero_of_lt_of_eq_two`) hold unconditionally.

### 2. Boundary Case $k_i = 1$ in Equation (29) of Section 5.1

- **Location (`arXiv:2609.25091v1`)**: Section 5.1, Step 2 (*Coefficient Determination*, `dyachenko_norm_mersenn_eng.tex`, lines 296–300, Equation (29)).
- **Observation**: To show $a_i = \lfloor R_{i-1} / M_{k_i} \rfloor \le 2$, lines 296–299 write $3 M_{k_i} = M_{k_i + 1} + 2 M_{k_i - 1}$ and invoke $M_{k_i - 1} > 0$ to deduce the strict inequality $M_{k_i + 1} < 3 M_{k_i}$. For $k_i \ge 2$ this strict inequality holds (`mersenneNorm_succ_lt_three_mul`), whereas at the boundary index $k_i = 1$ one has $M_0 = 0$ and equality $M_2 = 1 = 3 M_1$. The greedy algorithm visits $k_i = 1$ on positive natural inputs such as $x = 3$ (after Step 1 extracts $M_3 = 7/3$, leaving $R_1 = 2/3$ with $k_2 = 1$ and $a_2 = 2$) and $x = 19$ (Step 5 in Appendix B, where $R_4 = 1/3$ and $k_5 = 1$).
- **Formalization**:
  - The $x = 3$ boundary instance where $k_2 = 1$ and $M_{k_2 + 1} = 3 M_{k_2}$ is verified in `Papers.arxiv_2609_25091.mersenneNorm_greedyIndex_three_one_succ` (`Papers/arxiv_2609_25091/Existence.lean`).
  - Replacing strict inequality in Equation (29) by $M_{k + 1} \le 3 M_k$ for all $k \ge 1$ (`mersenneNorm_succ_le_three_mul`) and combining it with the strict maximality bound $R_{i-1} < M_{k_i + 1}$ from Step 1 still gives $R_{i-1} < 3 M_{k_i}$, so $a_i \in \{1, 2\}$ (`greedyCoeff_mem_one_two`) and Theorem 5.1 (`isCanonicalForm_greedyDigits`) hold without any change to their statements.

### 3. Local Splitting Normal Forms Versus Canonical Form in Section 5.4

- **Location (`arXiv:2609.25091v1`)**: Section 5.4 (*Dynamic Convergence of the Splitting Cascade*, `dyachenko_norm_mersenn_eng.tex`, lines 353–383, specifically lines 381–383).
- **Observation**: Section 5.4 analyzes repeated application of the local overflow rule $3 M_k \to M_{k+1} + 2 M_{k-1}$ whenever a digit satisfies $c_k \ge 3$ (with boundary reduction $3 M_1 \to M_2$ at $k = 1$), proves via the potentials $P_1$ and $P_2$ that the cascade terminates in finitely many steps, and remarks at line 383 that termination brings the representation to canonical form. Iterating $3 M_k \to M_{k+1} + 2 M_{k-1}$ always terminates in at most $P_1$ steps at a representation with digits in $\{0, 1, 2\}$, but a $\{0, 1, 2\}$-valued state with no digit $\ge 3$ need not yet satisfy the greedy prefix condition (15): for $x = 5$, starting from $5 M_2 = 5$, the unique local split at $k = 2$ produces $2 M_1 + 2 M_2 + M_3 = 5$, which has all digits in $\{0, 1, 2\}$ (so no further local split $3 M_k \to M_{k+1} + 2 M_{k-1}$ applies) while $2 M_1 + 2 M_2 = \frac{8}{3} > \frac{7}{3} = M_3$.
- **Formalization**:
  - Finite termination of pure local splitting into $\{0, 1, 2\}$ via $P_1$ ($\Delta P_1 = -1$) and $P_2$ ($\Delta P_2 = 3 - 2 k \le -1$ for $k \ge 2$) is proved in `Papers.arxiv_2609_25091.exists_localSplitStar_alphabet_le_two`, `wellFounded_flip_localSplitStep`, and `wellFounded_flip_regularSplitStep` (`Papers/arxiv_2609_25091/Dynamics.lean`).
  - The $x = 5$ normal-form witness $5 M_2 \to 2 M_1 + 2 M_2 + M_3$ is proved in `Papers.arxiv_2609_25091.errata_localSplit_not_canonical_five`.
  - Adjoining the carry-split family $2 M_m + M_j \to M_{m+1} + 2 M_{j-1}$ for $1 \le j \le m$ (`CarrySplitStep`, which specializes at $j = m$ to $3 M_m \to M_{m+1} + 2 M_{m-1}$) still strictly decreases $P_1$ at every step (`CarrySplitStep.linearPotentialNat_lt`) and terminates uniquely at the canonical form (`isCanonicalFinsupp_iff_carrySplitNormal`, `exists_carrySplitStar_isCanonicalFinsupp`).

## Source & Attribution

- **Title**: *Algebraic Proof of Completeness of a Positional Numeral System in the Normalized Mersenne Basis*
- **Author(s)**: E. Dyachenko
- **Copyright**: Copyright © 2026 E. Dyachenko. This work is licensed under a CC BY 4.0 International License (https://creativecommons.org/licenses/by/4.0/).
- **Source**: https://arxiv.org/abs/2609.25091 (`arXiv:2609.25091v1`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, lemma, theorem, corollary, algorithm, Lyapunov convergence argument, and worked appendix example in `dyachenko_norm_mersenn_eng.tex` (`arXiv:2609.25091v1`) is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero conditional hypotheses. All declarations reside inside `namespace Papers.arxiv_2609_25091`.

Specifically, the formalization covers:

1. **Normalized Mersenne Basis & Splitting Algebra (Sections 1–2)**: The rational sequence $M_k = (2^k - 1) / 3 \in \mathbb{Q}$ (`mersenneNorm`), its connection to classical Mersenne numbers $M^*_k = 2^k - 1$ (`mersenneNorm_eq_mersenne_div_three`, `mersenne_eq_sum_two_pow`) and to the integer alternating-bitmask sequence $\sum_{i=0}^{m-1} 4^i$ at even indices (`mersenneNorm_two_mul`) versus non-integrality at odd indices (`not_exists_int_eq_mersenneNorm_two_mul_add_one`), the first-order recurrence $M_{k+1} = 2 M_k + M_1$, and the second-order splitting identity $3 M_k = M_{k+1} + 2 M_{k-1}$ (`three_mul_mersenneNorm_eq_split`).
2. **Spectral & Canonical Representation Spaces (Section 3)**: Signed representations over $\{-1, 0, 1\}$ (`IsSpectralForm`), the binary first-difference operator $c_k = b_{k-1} - b_k$ on the binary expansion of $3 x$ (`spectralDiff`), Lemma 3.2 (`eq_evalSignedSum_spectralDiff`, `isSpectralForm_spectralCoeff`), and canonical representations over $\{0, 1, 2\}$ (`IsCanonicalForm`, `IsCanonicalSeq`, `IsCanonicalFinsupp`).
3. **Capacity Bound, Uniqueness & Regular-Language Characterization (Section 4)**: Lemma 4.1 on the supremum of lower-order digits $\sum_{j=1}^{k-1} a_j M_j \le M_k - M_1 < M_k$ and its exact attainment (`IsCanonicalForm.prefix_le_sub_one_and_lt`, `exists_isCanonicalSeq_evalBasisSum_eq_sub_one`), Theorem 4.2 on uniqueness of canonical representations (`eq_of_isCanonicalForm`, `len_and_digits_eq_of_isCanonicalForm`, `isCanonicalFinsupp_unique`), and Corollary 4.3 prohibiting nonzero lower digits beneath a coefficient equal to $2$ together with its equivalence to canonicity (`IsCanonicalForm.eq_zero_of_lt_of_eq_two`, `isCanonicalForm_iff_isLexCanonical`).
4. **Greedy Extraction Algorithm & Existence (Sections 5.1–5.3)**: Single-step greedy index (`greedyIndex`), coefficient $\lfloor R / M_k \rfloor \in \{1, 2\}$ (`greedyCoeff_mem_one_two`), remainder descent (`greedyRemSeq_succ_lt`, `exists_greedyRemSeq_eq_zero`), Theorem 5.1 establishing existence of a canonical representation for every $x \in \mathbb{N}$ (`isCanonicalForm_greedyDigits`, `exists_isCanonicalForm`), and the combined existence-and-uniqueness synthesis (`existsUnique_isCanonicalFinsupp`, `canonicalFinsuppEquiv`).
5. **Lyapunov Splitting Cascade & Worked Examples (Section 5.4 & Appendices A–C)**: Constant-gradient linear potential $P_1 = \sum_{k=1}^N c_k k$ with $\Delta P_1 = -1$ (`linearPotential_localSplitAt`), quadratic potential $P_2 = \sum_{k=1}^N c_k k^2$ with $\Delta P_2 = 3 - 2 k \le -1$ for $k \ge 2$ (`quadraticPotential_localSplitAt`), finite termination into $\{0, 1, 2\}$ (`exists_localSplitStar_alphabet_le_two`), confluent carry-split reduction to the canonical form (`exists_carrySplitStar_isCanonicalFinsupp`), and concrete decompositions for $x = 7$, $x = 19$, and $x = 27$.

Statement and proof-step notes for `arXiv:2609.25091v1` are documented in `## Formalization Notes`.

## Module Map

| Source Section (`dyachenko_norm_mersenn_eng.tex`, `arXiv:2609.25091v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sections 1–3 (Basis, Splitting Identity, Spectral & Canonical Forms) | `Papers/arxiv_2609_25091/BasisAndForms.lean` | `mersenneNorm`, `alternatingBitmask`, `three_mul_mersenneNorm_eq_split`, `IsSpectralForm`, `spectralDiff`, `eq_evalSignedSum_spectralDiff`, `IsCanonicalForm`, `IsCanonicalFinsupp` |
| Section 4 (Prefix Supremum, Uniqueness, Lexicographic Prohibition) | `Papers/arxiv_2609_25091/Uniqueness.lean` | `evalBasisSum_le_mersenneNorm_sub_one`, `IsCanonicalForm.prefix_le_sub_one_and_lt`, `eq_of_isCanonicalForm`, `isCanonicalFinsupp_unique`, `IsCanonicalForm.eq_zero_of_lt_of_eq_two`, `isCanonicalForm_iff_isLexCanonical` |
| Sections 5.1–5.3 & Appendices A–B (Greedy Algorithm, Existence, Examples) | `Papers/arxiv_2609_25091/Existence.lean` | `greedyIndex`, `greedyCoeff`, `greedyNextRem`, `greedyRemSeq`, `greedyDigits`, `isCanonicalForm_greedyDigits`, `exists_isCanonicalForm`, `isCanonicalForm_seven`, `isCanonicalForm_nineteen`, `isCanonicalForm_twentySeven` |
| Section 5.4, Section 6 & Appendix C (Lyapunov Cascade, Synthesis, Equivalence) | `Papers/arxiv_2609_25091/Dynamics.lean` | `existsUnique_isCanonicalFinsupp`, `canonicalFinsuppEquiv`, `linearPotential_localSplitAt`, `quadraticPotential_localSplitAt`, `exists_localSplitStar_alphabet_le_two`, `exists_carrySplitStar_isCanonicalFinsupp`, `appendixC_cascade_seven` |
