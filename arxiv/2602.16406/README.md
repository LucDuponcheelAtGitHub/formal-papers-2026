# Bounds and Constructions of Codes for Ordered Composite DNA Sequences

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2602.16406v1` inside `namespace Papers.arxiv_2602_16406`, verified
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional
axioms or unproven hypotheses.

## Formalization Notes

The notes below record statement and construction discrepancies encountered while formalizing
*Bounds and Constructions of Codes for Ordered Composite DNA Sequences* by Zuo Ye, Yuling Li,
Zhaojun Lan, and Gennian Ge (`arXiv:2602.16406v1`), together with the repaired Lean 4 formulations
and compiling finite counterexamples in `namespace Papers.arxiv_2602_16406`.

---

### 1. Single-Channel Deletion-Code Equivalence (Section 3, Proposition 3.4 & Corollary 3.1(ii))

- **Source location (`arXiv:2602.16406v1`)**: `main.tex`, Proposition 3.4 (lines 350–365) and
  Corollary 3.1(ii) (lines 371–372).
- **Source statement**: Claims that for all $i, j \in [k]$ and $s \ge 1$, the single-channel
  composite-deletion code families $\mathscr{C}_{q,k}^D(n; s \cdot \mathbf{e}_i)$ and
  $\mathscr{C}_{q,k}^D(n; s \cdot \mathbf{e}_j)$ are equivalent via the cyclic row-shift/carry
  bijection $\varphi_{q,k,n}$ from Proposition 3.2, and consequently
  $A_{q,k}^D(n; s \cdot \mathbf{e}_i) = A_{q,k}^D(n; s \cdot \mathbf{e}_j)$ for all $i, j \in [k]$.
- **Note**: Although $\varphi_{q,k,n}$ preserves per-row Hamming distance (so Proposition 3.2
  and Corollary 3.1(i) hold for substitutions), its top-row wrap-around carry
  $(c_k[\ell] + 1) \bmod q$ depends on the column index $\ell$ where $c_k[\ell] = q - 1$ transitions,
  so deleting entries in one channel does not commute with $\varphi_{q,k,n}$. Moreover, for $k \ge 3$
  and $q \ge 3$, middle-channel deletions preserve strictly more column-monotonicity constraints
  than boundary-channel deletions, so the maximum code sizes themselves differ.
- **Formalized repair & counterexamples (`Equivalence.lean`)**:
  - **Amended equivalence**: `isCodeFamilyEquiv_delCDCC_single_of_eq_or_rev` and
    `maxDelCodeCard_single_eq_of_eq_or_rev` prove single-channel deletion equivalence and equality
    of $A_{q,k}^D(n; s \cdot \mathbf{e}_i) = A_{q,k}^D(n; s \cdot \mathbf{e}_j)$ whenever
    $j \in \{i, k + 1 - i\}$ (via `revSeqEquiv`).
  - **Proof-map counterexample**: `shiftSeqEquiv_not_delCDCC_equiv` shows that at
    $q = 2, k = 2, n = 4, s = 1$, `shiftSeqEquiv` fails to preserve $\mathbf{e}_1$- and
    $\mathbf{e}_2$-deletion-correcting codes in both directions.
  - **Optimal code-size counterexample**: `maxDelCodeCard_three_three_three_row0_ne_row1` and
    `not_isCodeFamilyEquiv_delCDCC_three_three_three` prove that at $q = 3, k = 3, n = 3, s = 1$,
    $$A_{3,3}^D(3; (1, 0, 0)) \le 364 < 368 \le A_{3,3}^D(3; (0, 1, 0)),$$
    so no cardinality-preserving bijection exists between $\mathscr{C}_{3,3}^D(3; (1, 0, 0))$ and
    $\mathscr{C}_{3,3}^D(3; (0, 1, 0))$.

---

### 2. Nonbinary Alphabet Reindexing on $\mathcal{A}_2$ (Section 6.1, Extension to Larger Alphabets)

- **Source location (`arXiv:2602.16406v1`)**: `main.tex`, Section 6.1, subsubsection
  *Extension to Larger Alphabets* (lines 1462–1472).
- **Source statement**: For $q \ge 2$ (specifically $q > 2$), partitions $\Phi_{q,k}$ into
  $\mathcal{A}_1 = \{[0, 0, a_3, \ldots, a_k]^\top \in \Phi_{q,k}\}$ ($|\mathcal{A}_1| = Q_{q,k-2}$)
  and $\mathcal{A}_2 = \Phi_{q,k} \setminus \mathcal{A}_1$ ($Q = |\mathcal{A}_2| = Q_{q,k} -
  Q_{q,k-2}$), identifies $\Phi_{q,k}$ with $\Sigma_{Q_{q,k}}$ under Section 2's fixed order,
  sets $k_0 = \min(\mathcal{A}_2)$, and subtracts $k_0$ from each symbol in $\mathcal{A}_2$ to
  obtain symbols in $\Sigma_Q = \{0, \dots, Q - 1\}$.
- **Note**: Under Section 2's radix order (`main.tex`, line 247:
  $\sigma \mapsto \sum_{i=1}^{q-1} \mathrm{wt}_i(\sigma)(k + 1)^{i-1}$), $\mathcal{A}_1$ is not a
  contiguous prefix of $\Sigma_{Q_{q,k}}$ when $q \ge 3$ and $k \ge 3$, so
  $\max(\mathcal{A}_2) - \min(\mathcal{A}_2) \ge Q$ and subtracting $k_0$ overflows $\Sigma_Q$.
- **Formalized repair & counterexample (`SubstitutionCodes10.lean`)**:
  - **Amended construction**: `qaryA2EquivFin` replaces subtraction of $k_0$ with the canonical
    order-preserving bijection between $\mathcal{A}_2$ and $\mathrm{Fin}\,Q$, yielding
    `dollCodeQ`, `isSubCECC_dollCodeQ`, and `card_dollCodeQ` for all $q \ge 2$.
  - **Counterexample**: `qaryA2_sub_min_not_lt_card_33` (with `qaryA1Fin_three_three` and
    `qaryA2Fin_three_three`) shows that at $q = 3, k = 3$, $\mathcal{A}_1$ maps to
    $\{0, 1, 4\} \subseteq \Sigma_{10}$, $\mathcal{A}_2$ maps to $\{2, 3, 5, 6, 7, 8, 9\}$,
    $k_0 = 2$, $Q = 7$, and $9 \in \mathcal{A}_2$ satisfies $9 - k_0 = 7 \notin \Sigma_7$.

---

### 3. Base-$Q_{q,k}$ Syndrome Packing Range in Construction 6.1 (Section 6.2)

- **Source location (`arXiv:2602.16406v1`)**: `main.tex`, Section 6.2, Construction 6.1
  (line 1633).
- **Source statement**: Maps $(a_2, a_3) \in \mathbb{Z}_{p_1} \times \mathbb{Z}_{p_2}$ via a
  bijection to an integer $a(\mathbf{x}) \in [1, p_1 p_2]$ and represents $a(\mathbf{x})$ in base
  $Q_{q,k}$ using $\Delta = \lceil \log_{Q_{q,k}}(p_1 p_2) \rceil$ digits (while also writing upper
  summation index $n$ instead of message length $m$ in the formula for $a_3$).
- **Note**: A $\Delta$-digit base-$Q_{q,k}$ expansion represents $[0, Q_{q,k}^\Delta - 1]$.
  Whenever $p_1 p_2 = Q_{q,k}^\Delta$, the $1$-based endpoint $a(\mathbf{x}) = p_1 p_2$ equals
  $Q_{q,k}^\Delta$ and overflows $\Delta$ digits.
- **Formalized repair & counterexample (`SubstitutionCodes1Q.lean`)**:
  - **Amended construction**: `phiOneS` sums $a_3$ over the $m$ message columns and packs
    $(a_2, a_3)$ as a $0$-based integer in $\mathrm{Fin}\,(p_1 p_2)$ (`[0, p_1 p_2 - 1]`), proving
    `decPhiOneS_phiOneS`, `isTotalSubCECC_codePhiOneS`, and `codeRedundancy_codePhiOneS`.
  - **Counterexample**: `phiOneS_oneBased_overflow_345` exhibits an explicit valid message
    $\mathbf{x} \in \Phi_{3,4}^5$ at $q = 3, k = 4, m = 5, p_1 = 5, p_2 = 3$ ($Q_{3,4} = 15 =
    p_1 p_2$, $\Delta = 1$) whose syndrome residues $(4, 2)$ map under $1$-based packing to
    $4 \cdot 3 + 2 + 1 = 15 = Q_{3,4}^\Delta \notin [0, Q_{3,4}^\Delta - 1]$.

---

### 4. Prime Threshold and Pigeonhole Redundancy in Theorem 6.3 (Section 6.3)

- **Source location (`arXiv:2602.16406v1`)**: `main.tex`, Section 6.3, Theorem 6.3 (lines
  1665–1669).
- **Source statement**: For $q \ge 2$, $2 \le t \le k$, and prime $p > 2m(q - 1)$, claims that the
  code defined in $\Phi_{q,k}^m$ (writing $n$ in the displayed set $\Phi_{q,k}^n$) by $t$
  power-sum VT syndromes $a_0, \dots, a_{t-1} \in \mathbb{Z}_p$ and $k$ row-sum syndromes
  $b_1, \dots, b_k \in \mathbb{Z}_q$ is a $k$-resolution $t$-$(1, \dots, 1)$-CECC, and concludes the
  existence of such a code of redundancy at most $t \log_{Q_{q,k}}(p q)$.
- **Discrepancies**:
  1. Invertibility of the $s \times s$ Vandermonde matrix on $1$-based channel indices in
     $[1, k]$ modulo $p$ requires those channel indices to be distinct modulo $p$, i.e., $p \ge k$
     in addition to $p > 2m(q - 1)$.
  2. There are $p^t q^k$ syndrome tuples $(a_0, \dots, a_{t-1}, b_1, \dots, b_k) \in \mathbb{Z}_p^t
     \times \mathbb{Z}_q^k$, so the pigeonhole redundancy upper bound is
     $t \log_{Q_{q,k}}(p) + k \log_{Q_{q,k}}(q)$, which equals $t \log_{Q_{q,k}}(pq)$ when $t = k$
     but can strictly exceed $t \log_{Q_{q,k}}(pq)$ when $t < k$.
- **Formalized repairs & counterexamples (`SubstitutionCodesT.lean`)**:
  - **Amended theorems**: `isTChannelSubCECC_codeQT1CECC` proves $t$-$(1, \dots, 1)$-CECC
    soundness for primes $p > \max\{k - 1, 2m(q - 1)\}$; `exists_codeQT1CECC_redundancy_le` proves
    redundancy $\le t \log_{Q_{q,k}}(p) + k \log_{Q_{q,k}}(q)$ (and
    `exists_codeQT1CECC_redundancy_le_of_eq` recovers $\le t \log_{Q_{q,k}}(pq)$ when $t = k$).
  - **Counterexample for $p < k$**: `codeQT1CECC_not_subCECC_2_12_4_2_11` shows that at
    $q = 2, k = 12, m = 4, t = 2, p = 11$ ($p = 11 > 8 = 2m(q - 1)$ is prime, with $p < k$),
    `codeQT1CECC` fails `IsTChannelSubCECC (fun _ ↦ 1)`.
  - **Counterexample for $t < k$ redundancy**: `codeQT1CECC_redundancy_gt_paperBound_2_5_3_2_7`
    proves that at $q = 2, k = 5, m = 3, t = 2, p = 7$ ($p = 7 > \max\{4, 6\}$ is prime), every
    syndrome class in $\Phi_{2,5}^3$ has size at most $1$, so every nonempty `codeQT1CECC` fiber
    has redundancy $3 > 2 \log_6(14) = t \log_{Q_{2,5}}(pq)$.

---

### 5. Block Check Indexing and Logarithm Base in Construction 6.2 & Theorem 6.4 (Section 6.3)

- **Source location (`arXiv:2602.16406v1`)**: `main.tex`, Section 6.3, Construction 6.2
  (line 1689) and Theorem 6.4 (lines 1698, 1705).
- **Source statement**: In a codeword of length $n = m + 2k + t(\Delta + k)$ with
  $\Delta = \lceil \log_{Q_{q,k}}(p) \rceil$, places the $j$-th syndrome expansion block $I_j$ at
  $[m + 2k + j(\Delta + k) + 1,\, m + 2k + (j + 1)\Delta + jk]$ and its $k$ constant-column row
  checks at $m + 2k + (j + 1)\Delta + jt + i$ ($0 \le j < t$, $1 \le i \le k$); Theorem 6.4 states
  that the resulting code $\mathcal{C}_2^S$ is a $t$-$(1, \dots, 1)$-CECC with redundancy
  $t \lceil \log_{Q_{2,k}}(p) \rceil + 2k + tk$.
- **Discrepancies**:
  1. Because each block $j$ has total width $\Delta + k$, the check-symbol offset must be $jk$
     ($m + 2k + (j + 1)\Delta + jk + i$) rather than $jt$. Whenever $2 \le t < k$ and $\Delta \ge 1$,
     the printed $jt$ index at $j = 1, i = k - t$ equals $m + 2k + 2\Delta + k \in I_1$, colliding
     with $I_1$ and leaving $(t - 1)(k - t) \ge 1$ trailing coordinates of $[1, n]$ unassigned.
  2. In Theorem 6.4, the logarithm base in $\Delta = \lceil \log_{Q_{q,k}}(p) \rceil$ is $Q_{q,k}$
     rather than $Q_{2,k}$, so the redundancy of $\mathcal{C}_2^S$ is
     $t \lceil \log_{Q_{q,k}}(p) \rceil + 2k + tk$.
- **Formalized repairs & counterexamples (`SubstitutionCodesTSys.lean`)**:
  - **Amended construction & theorem**: `phiTwoS`, `codePhiTwoS`, `decPhiTwoS`,
    `decPhiTwoS_phiTwoS_eq_of_subError`, `isTChannelSubCECC_codePhiTwoS`, and
    `codeRedundancy_codePhiTwoS` formalize Construction 6.2 and Theorem 6.4 with check offset $jk$
    and redundancy $t \lceil \log_{Q_{q,k}}(p) \rceil + 2k + tk$ (with binary specialization
    `codeRedundancy_codePhiTwoS_two`).
  - **Collision & CECC counterexamples**: `construction62_literalCheckPos_collision_and_gap` proves
    the $I_1$ overlap and $(t - 1)(k - t)$ unassigned-tail gap for all $2 \le t < k$ and
    $\Delta \ge 1$; at valid parameters $(q, k, m, t, p) = (2, 4, 3, 2, 7)$
    ($p = 7 > \max\{2m(q - 1), f(4, 2)\} = 6$), `construction62_no_simultaneous_witness_2_4_3_2_7`
    proves no codeword satisfies both colliding clauses simultaneously, and
    `codePhiTwoSLiteral_not_subCECC_2_4_3_2_7` proves that sequential assignment fails
    `IsTChannelSubCECC (fun _ ↦ 1)` for every unassigned-tail fill.
  - **Redundancy base counterexample**: `codeRedundancy_codePhiTwoS_ne_paperFormula_3_2_1_2_5`
    shows that at valid parameters $(q, k, m, t, p) = (3, 2, 1, 2, 5)$ ($Q_{3,2} = 6$,
    $Q_{2,2} = 3$), the exact redundancy of `codePhiTwoS` is $10$ whereas the printed $Q_{2,k}$
    formula evaluates to $12$.

## Source & Attribution

- **Title**: *Bounds and Constructions of Codes for Ordered Composite DNA Sequences*
- **Author(s)**: Zuo Ye, Yuling Li, Zhaojun Lan, Gennian Ge
- **Copyright**: Copyright © 2026 Zuo Ye, Yuling Li, Zhaojun Lan, Gennian Ge (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.16406 (`arXiv:2602.16406v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All mathematical definitions, constructions, algorithms, propositions, lemmas, theorems, and
corollaries from Sections 2–6 of `arXiv:2602.16406v1` are formalized in Lean 4 and proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No external `megatheorem`
axioms or conditional conjecture hypotheses are used: cited prerequisites including Hoeffding's
inequality, Janson's fractional-chromatic concentration inequality (`Janson 2004, Theorem 2.1`),
Levenshtein's deletion-ball bounds, Varshamov–Tenengolts and differential VT decoding, Jacobi's
bialternant identity and Weyl's dimension formula for bounded semistandard Young tableaux,
Schalkwijk–Kabal constant-weight coding, shortened binary Hamming codes, and Bertrand's postulate
are proved on shared upstream `Mathlib`, `TauCeti`, and `PaperLib` carriers.

Several compiled statements and index/packing formulas in `arXiv:2602.16406v1` require small
mathematical adjustments (notably single-channel deletion equivalence in Proposition 3.4 /
Corollary 3.1(ii), index subtraction on $\mathcal{A}_2$ in Section 6.1, $1$-based radix packing in
Construction 6.1, prime threshold and pigeonhole redundancy in Theorem 6.3, and parity-check block
indexing and logarithm base in Construction 6.2 / Theorem 6.4). Each is formalized both in its
amended form and with a compiling finite counterexample on the paper's carriers; see
`## Formalization Notes` for details.

## Module & Result Map

| Module | Source Section (`arXiv:2602.16406v1`) | Key Formalized Declarations |
|:--- |:--- |:--- |
| `Defs.lean` | Sec. 2 (`sec_pre`, lines 217–288) | `OrderedLetter`, `alphabetSize` ($Q_{q,k} = \binom{k+q-1}{q-1}$), `letterWeight`, `radixCode`, `orderedLetterEquivFin`, `OrderedSeq`, `seqRow`, `IsSubseqOf`, `delBall`, `delTupleBall`, `subBall`, `totalSubBall`, `IsSubCECC`, `IsTotalSubCECC`, `IsDelCDCC`, `IsTotalDelCDCC`, `IsTChannelSubCECC`, `IsTChannelDelCDCC`, `maxSubCodeCard`, `maxTotalSubCodeCard`, `maxDelCodeCard`, `codeRedundancy`, `bertrandPrime` |
| `Equivalence.lean` | Sec. 3 (`sec_equiv`, lines 289–374) | `IsCodeFamilyEquiv`, `revSeqEquiv`, `shiftSeqEquiv`, `isCodeFamilyEquiv_subCECC_rev` (Prop. 3.1), `isCodeFamilyEquiv_subCECC_single` (Prop. 3.2), `isCodeFamilyEquiv_delCDCC_rev` (Prop. 3.3), `isCodeFamilyEquiv_delCDCC_single_of_eq_or_rev` (repaired Prop. 3.4), `maxSubCodeCard_rev`, `maxSubCodeCard_single_eq`, `maxDelCodeCard_rev`, `maxDelCodeCard_single_eq_of_eq_or_rev` (Cor. 3.1), `shiftSeqEquiv_not_delCDCC_equiv`, `maxDelCodeCard_three_three_three_row0_ne_row1` |
| `SubBallAndBounds.lean` | Sec. 4.1 (`lem_subballsize`, `lem_hoeffding`, `thm_boundCECC1`, lines 378–483) | `singleCoordPerturbs`, `card_totalSubBall_one_erase`, `card_subBall_allOnes_erase`, `card_totalSubBall_ge`, `card_subBall_ge_of_antitone` (Lem. 4.1), `hoeffding_sub_le`, `card_count_lt_le_hoeffding` (Lem. 4.2), `maxSubCodeCard_le_spherePacking`, `maxTotalSubCodeCard_le_spherePacking`, `maxTotalSubCodeCard_asymptotic_le` (Thm. 4.1) |
| `SubTuplePacking.lean` | Sec. 4.1 (lines 424–669) | `asymptotic_le_of_denom_le`, `maxSubCodeCard_asymptotic_of_letterFamily`, `maxSubCodeCard_asymptotic_of_sumWeight` |
| `SubAsymptotics.lean` | Sec. 4.1 (`thm_boundCECC2`, `thm_boundCECC3`, `cor_evene`, `subsec_mdyq`, lines 486–669) | `maxSubCodeCard_asymptotic_general` (Thm. 4.2), `maxSubCodeCard_asymptotic_adjLast`, `maxSubCodeCard_asymptotic_singleChannel`, `maxSubCodeCard_asymptotic_twoAdj` (Thm. 4.3), `maxTotalSubCodeCard_asymptotic_even` (Cor. 4.1), `sum_card_singleCoordPerturbs`, `maxSubCodeCard_asymptotic_gt_q` (Subsec. 4.1.1) |
| `DeletionBallBounds.lean` | Sec. 4.2 (`eq_GSPB`, `lem_lowerbounddelball`, lines 684–702, 764–767) | `firstDelVec`, `delOutputSpace`, `card_delTupleBall_eq`, `card_delBall_one_eq_numRuns`, `choose_sub_le_card_delBall`, `card_delBall_le_choose_add`, `card_delBall_bounds` (Lem. 4.4), `maxDelCodeCard_two_le_sum_inv_numRuns` |
| `DeletionTailExt.lean` | Sec. 4.2 (`prop_GSPB1`, lines 703–731) | `delTailExtensions`, `delTailExtCount`, `card_delTailExtensions_eq` (Prop. 4.1) |
| `DeletionGSPB.lean` | Sec. 4.2 (`lem_GSPB2`, `thm_GSPBdel`, `lem_errorspace`, lines 733–777, 869–875) | `binRunWeightCount`, `card_binSeq_numRuns_hammingNorm_eq` (Lem. 4.3), `maxDelCodeCard_le_gspb` (Thm. 4.4), `card_delOutputSpace_two` (Lem. 4.5), `sum_binRunWeightCount_mul_delTailExtCount` |
| `DeletionAsymptotics.lean` | Sec. 4.2 (`lem_dependenthoeffding`, `lem_runlemma`, `thm_asymptotic1del`, lines 778–876) | `IsProperFractionalCover`, `fracChromaticNumber`, `fracChromaticNumber_eq_one_of_iIndepFun`, `dependent_hoeffding_sub_le` (Lem. 4.6), `firstRowAdjNeProb`, `card_numRuns_firstRow_lt_le` (Lem. 4.7), `maxDelCodeCard_two_asymptotic_le`, `maxDelCodeCard_two_asymptotic_le_closed` (Thm. 4.5 & Remark) |
| `VandermondeSchur.lean` | Sec. 5.2 (`def_sst`, `def_schur`, `lem_schurdivision`, `lem_subvanmatrix`, lines 974–1124) | `shapeDiagram`, `diagramSchurPoly_shapeDiagram_eq_sum`, `genVandermondeMatrix`, `det_genVandermondeMatrix_eq_mul_vandermonde` (Lem. 5.2), `card_boundedSSYT_mul_prod_sub_eq_prod_betaNumber_sub`, `eval_diagramSchurPoly_pos_and_le`, `subvanBound`, `isUnit_subVandermondeMatrix` (Lem. 5.3) |
| `DeletionCodes.lean` | Sec. 5.1 (`lem_vtcode`, `thm_1cdcc`, `alg_1cdcc`, `thm_t1cdcc`, lines 877–973) | `vt_single_deletion_unique_mod`, `vtDecodeMod` (Lem. 5.1), `codeOneCDCC`, `isTotalDelCDCC_codeOneCDCC`, `exists_codeOneCDCC_redundancy_le` (Thm. 5.1), `encOneCDCC`, `decOneCDCC`, `codeRedundancy_image_encOneCDCC` (Alg. 1 & Prop. 5.1), `codeTwoT1CDCC`, `isTChannelDelCDCC_codeTwoT1CDCC`, `exists_codeTwoT1CDCC_redundancy_le` (Thm. 5.2) |
| `DeletionCodesMarker.lean` | Sec. 5.2 (`construction_t1cdcc`, `thm_t1cdcc2`, lines 1128–1205) | `markerEncode`, `isTChannelDelCDCC_markerEncode_of_vandermonde`, `phiTwoD`, `codePhiTwoD` (Constr. 5.1), `isTChannelDelCDCC_codePhiTwoD`, `codeRedundancy_codePhiTwoD` (Thm. 5.3) |
| `DeletionCodesQary.lean` | Sec. 5.3 (`sec_qaryCDCC`, lines 1207–1285) | `psiSeq`, `psi_vt_single_deletion_unique`, `psiVTDecodeMod`, `codeQOneCDCC`, `isTotalDelCDCC_codeQOneCDCC`, `exists_codeQOneCDCC_redundancy_le` (Thm. 5.4), `phiThreeD`, `codePhiThreeD`, `isTotalDelCDCC_codePhiThreeD`, `codeRedundancy_codePhiThreeD` (Thm. 5.5), `codeQT1CDCC`, `isTChannelDelCDCC_codeQT1CDCC`, `exists_codeQT1CDCC_redundancy_le` (Thm. 5.6), `phiFourD`, `codePhiFourD`, `isTChannelDelCDCC_codePhiFourD`, `codeRedundancy_codePhiFourD` (Constr. 5.2 & Thm. 5.7) |
| `SchalkwijkCoding.lean` | Sec. 6.1 (`alg_inversef`, lines 1312–1385) | `constWeightVecs`, `schalkwijkRank`, `schalkwijkDecode`, `constWeightEquivFin` (Alg. 2 & Lem.), `finRadixEquiv`, `hammingShortenedCode`, `hammingGeneratorMatrix`, `hammingErrorCorrect` |
| `SubstitutionCodes10.lean` | Sec. 6.1 (`sec_10CECC`, `alg_encoder10CECC`, `alg_decoder10CECC`, lines 1286–1474) | `dollInnerCode`, `dollCode`, `isSubCECC_dollCode`, `card_dollCode`, `card_dollCode_lower_real`, `encDoll`, `decDoll`, `decDoll_encDoll_eq_of_subError` (Algs. 3–4), `qaryA2EquivFin`, `dollCodeQ`, `isSubCECC_dollCodeQ`, `card_dollCodeQ`, `qaryA2_sub_min_not_lt_card_33` |
| `SubstitutionCodes1.lean` | Sec. 6.2 (`lem_reduce1`, `alg_leecoder1`, `thm_leecoder1`, lines 1475–1566) | `IsOneLMECode`, `isTotalSubCECC_of_isOneLMECode` (Lem. 6.1), `codeOneLME`, `oneLMEDecode`, `isOneLMECode_codeOneLME`, `algLeecoder1`, `decLeecoder1`, `codeRedundancyBase_algLeecoder1` (Alg. 5 & Thm. 6.1), `exists_binaryOneCECC_redundancy_le`, `sysBinaryOneCECC`, `isTotalSubCECC_image_sysBinaryOneCECC` (Cor. 6.1) |
| `SubstitutionCodes1Q.lean` | Sec. 6.2 (`lem_q1CECC`, `cor_q1CECC2`, `construction_q1CECC`, `theo:1-CECC`, lines 1568–1643) | `q1CECCDecode`, `codeQ1CECC`, `isTotalSubCECC_codeQ1CECC` (Lem. 6.2), `exists_codeQ1CECC_redundancy_le` (Cor. 6.2), `phiOneS`, `codePhiOneS`, `decPhiOneS`, `isTotalSubCECC_codePhiOneS`, `codeRedundancy_codePhiOneS` (Constr. 6.1 & Thm. 6.2), `phiOneS_oneBased_overflow_345` |
| `SubstitutionCodesT.lean` | Sec. 6.3 (`sec_t1CECC`, lines 1645–1670) | `qarySingleSubDecode`, `qarySingleSub_unique` (Lem. 6.3), `overlineVT`, `codeQT1CECC`, `isTChannelSubCECC_codeQT1CECC`, `exists_codeQT1CECC_redundancy_le`, `exists_codeQT1CECC_redundancy_le_of_eq` (repaired Thm. 6.3), `codeQT1CECC_not_subCECC_2_12_4_2_11`, `codeQT1CECC_redundancy_gt_paperBound_2_5_3_2_7` |
| `SubstitutionCodesTSys.lean` | Sec. 6.3 (`construction_t1CECC`, lines 1672–1737) | `sysT1CECCLen`, `phiTwoS`, `codePhiTwoS` (repaired Constr. 6.2), `decPhiTwoS`, `decPhiTwoS_phiTwoS_eq_of_subError`, `isTChannelSubCECC_codePhiTwoS`, `codeRedundancy_codePhiTwoS` (repaired Thm. 6.4), `construction62_literalCheckPos_collision_and_gap`, `codePhiTwoSLiteral_not_subCECC_2_4_3_2_7`, `codeRedundancy_codePhiTwoS_ne_paperFormula_3_2_1_2_5` |

## Minor Typographical & Formalization Notes

- In Section 4.2, Eq. `(17)` (line 699) prints $A_{q,k}^D(n; (1, 0, \dots, 0))$ on the left-hand side while summing over the binary deletion space $\mathcal{V}_{2,k,n}$ on the right-hand side (`maxDelCodeCard_two_le_sum_inv_numRuns` in `DeletionBallBounds.lean`); Lemma 4.6 (line 792) writes $X = \sum_{i=1}^n X_i$ in prose for $X = \sum_{\alpha \in \mathscr{A}} X_\alpha$; and the binary non-independence remark in the proof of Lemma 4.7 (line 835) writes $\frac{k^2+1}{(k+1)^3} \ne \frac{1}{(k+1)^2} = m_{2,k}^2$ whereas the exact joint and squared-marginal probabilities are $\frac{k}{(k+1)^2}$ and $\frac{4k^2}{(k+1)^4}$ (`adj_firstRow_indicator_not_indepFun_two` in `DeletionAsymptotics.lean`), which remain unequal for all $k \ge 2$.
- Standing positive-length conventions ($n \ge 1$ or $n \ge 2$) left tacit in Lemmas 4.3 and 4.7 are stated explicitly in Lean.
- Statement-level discrepancies accompanied by compiling counterexamples are documented in `## Formalization Notes`.
