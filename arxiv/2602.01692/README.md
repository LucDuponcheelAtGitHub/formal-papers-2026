# On the $\ell$-th Largest Degree of an Intersecting Family (`arXiv:2602.01692`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Hao Huang and Rui Rao**, *On the $\ell$-th largest degree of an intersecting family* (`arXiv:2602.01692`).

## Source & Attribution

- **Title**: *On the $\ell$-th largest degree of an intersecting family*
- **Author(s)**: Hao Huang, Rui Rao
- **Copyright**: Copyright © 2026 Hao Huang, Rui Rao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.01692 (`arXiv:2602.01692v3`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

All main theorems of `main.tex`, Examples 1.3, 1.5, and 5.2–5.4, the odd-$k$ threshold family at $n = 2k + 1$, and all remaining intermediate propositions and lemmas hold without modification in their downstream parameter regimes. Two minor omitted boundary hypotheses in intermediate statements ( and  in `arXiv:2602.01692`) are documented below together with their Lean counterexamples and sharp repaired formulations:

1. **Missing boundary condition $k + 2 \le n$ in the upper-shadow Kruskal–Katona corollary (, Section 2, `main.tex:293-313`, `arXiv:2602.01692`)**:
   - **Source statement**: For a $k$-uniform family $\mathcal{F} \subset \binom{[n]}{k}$ with $|\mathcal{F}| > \binom{n-1}{k-1}$, the corollary concludes $|\overline{\partial}\mathcal{F}| > \binom{n-1}{k}$.
   - **Discrepancy**: The statement omits the assumption $k + 2 \le n$ (equivalently $n - k \ge 2$). When $n = k + 1$ for any $k \ge 1$, the full family $\mathcal{F} = \binom{[k+1]}{k}$ satisfies $|\mathcal{F}| = k + 1 > k = \binom{n-1}{k-1}$, whereas its upper shadow is the singleton $\{\,[k+1]\,\}$ of size $1 = \binom{k}{k} = \binom{n-1}{k}$ (rather than $> \binom{n-1}{k}$). In the proof (`main.tex:308-311`), the unique $(n - k)$-element complement containing $n$ is $\{n\}$, whose shadow $\{\emptyset\}$ contains no element containing $n$ and adds no sets beyond $\binom{[n-1]}{0}$.
   - **Lean counterexample & sharp repair (`Papers/arxiv_2602_01692/Defs.lean`)**: `Papers.arxiv_2602_01692.counterexample_upShadow_succ` proves for every $k \ge 1$ that $\mathcal{F} = \binom{\mathrm{Fin}\,(k+1)}{k}$ satisfies $|\mathcal{F}| > \binom{k}{k-1}$ and $|\overline{\partial}\mathcal{F}| = \binom{k}{k}$. The sharp repaired statements `Papers.arxiv_2602_01692.card_upShadow_gt_of_card_gt` and `Papers.arxiv_2602_01692.card_upShadow_gt_of_binom_lt` add the hypothesis $k + 2 \le n$. At the sole downstream application (, `main.tex:492`, formalized as `exists_mDegree_upwardClosure_le` in `Papers/arxiv_2602_01692/UniformDegree.lean`), the ground set $[n] \setminus \{i\}$ has size $n - 1$ with $2k < n$ and uniformity $m - 1$ with $m + 1 \le k$, so $(m - 1) + 2 \le n - 1$ holds automatically.

2. **Missing boundary condition $\ell \le k + \lfloor (\ell - 1) / 2 \rfloor$ in Corollary 4.3 (, Section 4, `main.tex:604-628`, `arXiv:2602.01692`)**:
   - **Source statement**: For an $\ell$-shifted $k$-uniform intersecting family $\mathcal{F}$ on $[n]$ with $m = \lfloor (\ell - 1) / 2 \rfloor$ and $n \ge 4k + \ell$, the corollary asserts that $\mathcal{G} := \{S \subset [\ell] \mid |S| \le m,\; d_S(\mathcal{F}) \ge 2^{k-m} \binom{n - k - \ell + m}{k - \ell + m}\}$ is intersecting.
   - **Discrepancy**: The corollary omits the condition $\ell \le k + \lfloor (\ell - 1) / 2 \rfloor$ (equivalently $0 \le k - \ell + m$). Whenever $k \ge 2$, $\ell \ge 2k$, and $n \ge 4k + \ell$, one has $k - \ell + m < 0$, so both binomial coefficients in the strict inequality $2^{k-m}\binom{n-k-\ell+m}{k-\ell+m-1} < 2^{k-m}\binom{n-k-\ell+m}{k-\ell+m}$ (`main.tex:625`) vanish under the standard convention $\binom{N}{r} = 0$ for $r < 0$. Consequently, the membership threshold is $0$, and every $S \subseteq [\ell]$ of size $\le m$ belongs to $\mathcal{G}$, including disjoint singletons.
   - **Lean counterexample & sharp repair (`Papers/arxiv_2602_01692/LargeGroundDegree.lean`)**: `Papers.arxiv_2602_01692.counterexample_largeDegreePrefixFamily` proves for every $k \ge 2$, $\ell \ge 2k$, and $n \ge 4k + \ell$ that the $k$-uniform $1$-star `oneStarFamily n k ⟨0, _⟩` is $\ell$-shifted, $k$-uniform, intersecting, and nonempty, yet `largeDegreePrefixFamily k ℓ ℱ` fails to be intersecting (containing the disjoint singletons `{⟨1, _⟩}` and `{⟨2, _⟩}`). The sharp repaired statement `Papers.arxiv_2602_01692.intersecting_largeDegreePrefixFamily` adds `ℓ ≤ k + (ℓ - 1) / 2` (and `Papers.arxiv_2602_01692.intersecting_largeDegreePrefixFamily_of_lt_two_mul` covers $1 \le \ell < 2k$). Both downstream applications ( at $\ell' = k + 2$ with $k \ge 54$ in `AddTwoDegree.lean`, and  at $\ell' = \ell + 1$ with $10 \le \ell \le k + 1$ in `LinearThresholdDegree.lean`) satisfy this boundary condition automatically.

## Mathematical Scope

All mathematical definitions, propositions, lemmas, theorems, corollaries, extremal examples, and open questions in Sections 1–5 of `main.tex` (`arXiv:2602.01692`) are formalized inside `namespace Papers.arxiv_2602_01692` and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external megatheorem axioms:

- **Degrees, shifting, and Kruskal–Katona shadows (Sections 1–2)**: Order-independent $\ell$-th largest degree $d_\ell(\mathcal{F})$ (`nthLargestDegree`), elementary $(i, j)$-shifting (`shiftSet`, `shiftFamily`) bridged to `Finset.coordShift`, preservation of $t$-intersecting and $t$-cross-intersecting families, lexicographic and co-lexicographic set-difference characterizations, Kruskal–Katona upper-shadow bound (`card_upShadow_gt_of_card_gt` on Mathlib's `Finset.upShadow` $\partial^+$), $\ell$-shifted families (`IsLShifted`), ordered and order-free shifting reductions (`exists_isLShifted_of_antitone`, `exists_isLShifted_intersecting_reduction`), and prefix-trace properties (`prefixTrace`, Lemma 2.11).
- **Spectral minimum-degree theorem and $(2k+1)$-th largest degree (Sections 1 & 3)**: Full Johnson-scheme spectral proof of the Huang–Zhao theorem $d_n(\mathcal{F}) \le \binom{n-2}{k-2}$ for $n > 2k$ (`minDegreeAt_one_le_binom_of_sized_intersecting`, `huangZhao_minDegree_le`), $m$-degrees and upward closures (`mDegree`, `upwardClosure`, bridged to Mathlib's `upperClosure` via `coe_upwardClosure_eq_upperClosure`), uniform low $m$-degree bound (`exists_mDegree_le`, Lemma 3.2), the $(2k+1)$-th largest degree bound $d_{2k+1}(\mathcal{F}) \le \binom{n-2}{k-2}$ for $n \ge 2k + 1$ (`degree_two_mul_add_one_le`, Theorem 1.2), $1$-star sharpness (`oneStarFamily`), and the Hilton–Milner degree profile bridged to `Finset.hiltonMilnerFamily` (`hiltonMilnerExample`, `hiltonMilnerExample_eq_hiltonMilnerFamily`, Example 1.3).
- **Estimating the $(k+2)$-th and $(\ell+1)$-th largest degrees (Sections 1 & 4)**: Simultaneous $\ell$-shifted and antitone-degree reduction (`exists_isLShifted_and_antitone`), prefix-set degrees (`prefixSetDegree`), cross-intersecting size bound for $n > 3 \max\{a, b\}$ (`card_le_of_isTCrossIntersecting`, Lemma 4.1), disjoint prefix-set degree dichotomy (`prefixSetDegree_le_or_le_of_disjoint`, Lemma 4.2), large-degree prefix family (`largeDegreePrefixFamily`, `intersecting_largeDegreePrefixFamily`, Corollary 4.3), the $(k+2)$-th largest degree bound $d_{k+2}(\mathcal{F}) \le \binom{n-2}{k-2}$ for $k \ge 54$ and $n > 12k$ (`exists_threshold_degree_add_two_le`, Theorem 1.4), the Frankl–Wang generalized Hilton–Milner family (`franklWangExtremalFamily`, Example 1.5), the linear-threshold $(\ell+1)$-th largest degree bound for $\varepsilon k \le \ell \le k + 1$ and $n > C_\varepsilon k$ (`exists_linear_threshold_nthLargestDegree_succ_le`, Theorem 1.6), and joint intended-domain sharpness witnesses (`largeGround_joint_witness_add_two`, `largeGround_joint_witness_succ`).
- **Concluding remarks and threshold counterexamples (Section 5)**: Formal definitions of Question 5.1 (`QuestionFiveOne`, `QuestionFiveOneThree`) and Question 5.5 (`QuestionFiveFive`), explicit construction of the $2$-$(6, 3, 2)$ block design certified as `Finset.IsBIBD 6 3 2` (`designSixThreeTwo`, `isBIBD_designSixThreeTwo`), BIBD/symmetric-BIBD certification of the Fano plane $S(2, 3, 7)$ (`SteinerTriple.fanoBlocks`, `isBIBD_fanoBlocks`, `isSymmetricBIBD_fanoBlocks`), verification of Examples 5.2–5.4 at $(k, n) \in \{(4, 10), (5, 12), (7, 16)\}$, the infinite odd-$k$ threshold family at $n = 2k + 1$ (`oddThresholdFamily`), and refutations of $M \in \{0, 1, 2\}$ (`not_questionFiveOneAt_two`, `not_questionFiveOneAt_one`, `not_questionFiveOneAt_zero`).

See `## Formalization Notes` above for the two boundary-hypothesis notes ( and ).

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2602_01692.lean` | Top-level umbrella re-exporting all modules for `arXiv:2602.01692`. |
| `Papers/arxiv_2602_01692/Defs.lean` | Binomial extension `binom`, degrees (`elemDegree`, `nthLargestDegree`), coordinate shifting, Kruskal–Katona upper shadows (`Finset.upShadow`), and $\ell$-shifted prefix traces. |
| `Papers/arxiv_2602_01692/UniformDegree.lean` | Spectral Huang–Zhao theorem, $m$-degrees, upward closures (`coe_upwardClosure_eq_upperClosure`), uniform low $m$-degree lemma, $(2k+1)$-th largest degree bound, $1$-star sharpness, and Hilton–Milner profile (`hiltonMilnerExample_eq_hiltonMilnerFamily`). |
| `Papers/arxiv_2602_01692/Counterexamples.lean` | Open questions, finite block designs (`designSixThreeTwo`, `isBIBD_designSixThreeTwo`, `SteinerTriple.fanoBlocks`, `isBIBD_fanoBlocks`, `isSymmetricBIBD_fanoBlocks`), Examples 5.2–5.4, odd-$k$ family at $n = 2k + 1$, and refutations for $M \le 2$. |
| `Papers/arxiv_2602_01692/LargeGroundDegree.lean` | Simultaneous $\ell$-shifted/antitone reduction, cross-intersecting bounds, disjoint prefix-set dichotomy, large-degree prefix family, and Frankl–Wang extremal family. |
| `Papers/arxiv_2602_01692/AddTwoDegree.lean` | Shared prefix-degree helpers and the $(k+2)$-th largest degree bound for $k \ge 54$, $n > 12k$, with $1$-star sharpness. |
| `Papers/arxiv_2602_01692/LinearThresholdDegree.lean` | Linear-threshold $(\ell+1)$-th largest degree bound for $\varepsilon k \le \ell \le k + 1$, $n > C_\varepsilon k$, and joint intended-domain witnesses. |

## Source-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Section 1 degree & $1$-star | `elemDegree`, `degreeList`, `nthLargestDegree`, `oneStarFamily`, `nthLargestDegree_oneStarFamily_of_mem_Icc` |
| Theorem 1.1 | `minDegreeAt_one_le_binom_of_sized_intersecting`, `huangZhao_minDegree_le`, `huangZhao_minDegree_le_choose` |
| Theorem 1.2 | `degree_two_mul_add_one_le`, `degree_two_mul_add_one_le_choose`, `nthLargestDegree_oneStarFamily_two_mul_add_one` |
| Example 1.3 | `hiltonMilnerExample`, `hiltonMilnerExample_eq_hiltonMilnerFamily`, `sized_hiltonMilnerExample`, `intersecting_hiltonMilnerExample`, `nthLargestDegree_hiltonMilnerExample_one`, `nthLargestDegree_hiltonMilnerExample_of_mem_Icc` |
| Theorem 1.4 | `degree_add_two_le_of_ge`, `exists_threshold_degree_add_two_le`, `exists_threshold_degree_add_two_le_choose`, `nthLargestDegree_oneStarFamily_add_two` |
| Example 1.5 | `franklWangExtremalFamily`, `sized_franklWangExtremalFamily`, `intersecting_franklWangExtremalFamily`, `nthLargestDegree_franklWangExtremalFamily_of_mem_Icc`, `nthLargestDegree_franklWangExtremalFamily` |
| Theorem 1.6 | `nthLargestDegree_succ_le_of_mul_le`, `exists_linear_threshold_nthLargestDegree_succ_le`, `exists_linear_threshold_nthLargestDegree_succ_le_choose` |
| Definition 2.1 | `shiftSet`, `shiftFamily`, `shiftFamily_eq_coordShift` |
| Lemma 2.2 | `isTIntersecting_shiftFamily`, `intersecting_shiftFamily` |
| Lemma 2.3 | `IsTCrossIntersecting`, `isTCrossIntersecting_shiftFamily` |
| Definition 2.4 (Lex & co-lex orders) | `lexLt_iff_min_sdiff`, `colexLt_iff_max_sdiff` |
| Definition 2.5 & Theorem 2.6 | `colexInitSeg`, `card_shadow_colexInitSeg_le` |
| Corollary 2.7 | `Finset.upShadow` (`∂⁺`), `card_upShadow_gt_of_card_gt`, `card_upShadow_gt_of_binom_lt`, `counterexample_upShadow_succ` |
| Definition 2.8 & Proposition 2.9 | `IsLShifted`, `exists_isLShifted_of_antitone`, `exists_isLShifted_intersecting_reduction` |
| Section 2 remark (simultaneous reduction) | `exists_isLShifted_and_antitone` |
| Proposition 2.10 | `insert_erase_mem_of_isLShifted` |
| Lemma 2.11 | `prefixTrace`, `prefixTrace_upward_closed`, `intersecting_prefixTrace`, `le_card_inter_add_of_disjoint_prefix` |
| Section 3 $m$-degree & Lemma 3.2 | `mDegree`, `upwardClosure`, `coe_upwardClosure_eq_upperClosure`, `exists_mDegree_upwardClosure_le`, `exists_mDegree_le` |
| Section 4 $d_S$ & Lemma 4.1 | `prefixSetDegree`, `card_le_choose_of_isTCrossIntersecting`, `card_le_of_isTCrossIntersecting` |
| Lemma 4.2 | `prefixSetDegree_le_or_le_of_disjoint` |
| Corollary 4.3 | `largeDegreePrefixFamily`, `intersecting_largeDegreePrefixFamily`, `intersecting_largeDegreePrefixFamily_of_lt_two_mul`, `counterexample_largeDegreePrefixFamily` |
| Question 5.1 | `QuestionFiveOneAt`, `QuestionFiveOne`, `QuestionFiveOneThree`, `not_questionFiveOneAt_two`, `not_questionFiveOneAt_one`, `not_questionFiveOneAt_zero` |
| Example 5.2 | `designSixThreeTwo`, `isBIBD_designSixThreeTwo`, `counterexampleTenFour`, `nthLargestDegree_counterexampleTenFour`, `choose_lt_nthLargestDegree_counterexampleTenFour` |
| Example 5.3 | `SteinerTriple.fanoBlocks`, `isBIBD_fanoBlocks`, `isSymmetricBIBD_fanoBlocks`, `counterexampleTwelveFive`, `nthLargestDegree_counterexampleTwelveFive`, `choose_lt_nthLargestDegree_counterexampleTwelveFive` |
| Example 5.4 | `counterexampleSixteenSevenG`, `counterexampleSixteenSeven`, `nthLargestDegree_counterexampleSixteenSeven`, `choose_lt_nthLargestDegree_counterexampleSixteenSeven` |
| Section 5 odd-$k$ family (`main.tex:830`) | `oddThresholdFamily`, `sized_oddThresholdFamily`, `intersecting_oddThresholdFamily`, `choose_lt_nthLargestDegree_oddThresholdFamily` |
| Question 5.5 | `QuestionFiveFiveAt`, `QuestionFiveFive` |
