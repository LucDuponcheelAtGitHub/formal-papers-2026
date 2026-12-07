# Fast Tensor Transforms and Ring-Valued Orthogonal Matrices: An Application to Cryptography

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) of:

- **Title**: *Fast Tensor Transforms and Ring-Valued Orthogonal Matrices: An Application to Cryptography*
- **Author**: Jacques Peyrière
- **Source**: `arXiv:2609.14782v1` (`tensors_cryptosystem.tex`, submitted `2026-09-13`, CC-BY-4.0)

## Formalization Notes

The notes below record statement discrepancies and proof typos observed while formalizing the source `tensors_cryptosystem.tex` (lines 1–494, excluding comments after `\end{document}`) of Jacques Peyrière, *Fast Tensor Transforms and Ring-Valued Orthogonal Matrices: An Application to Cryptography* (`arXiv:2609.14782v1`, submitted `2026-09-13`, CC-BY-4.0). All witnesses and amended statements are proved under standard Lean axioms.

---

### 1. Fast Tensor Product Multiplication Count (`nq^n` vs. `nq^{n+1}`) and Section 2 Notes

- **Source locations (`arXiv:2609.14782v1`, submitted `2026-09-13`)**:
  - Abstract (`lines 64–65, 74–75`): states that FTP reduces the cost from $q^{2n}$ to $nq^n$ ring operations / byte multiplications.
  - Section 2 (`lines 176–178`): states that $X_n$ requires only $nq^n$ multiplications vs. $q^{2n}$ naively.
  - Section 4.1 (`lines 357–359`, table column 4 at `lines 369–389, 401–403`): states $nq^n$ byte multiplications and tabulates $\lceil \log_2(nq^n) \rceil$.
  - Section 4.2 Examples 1 & 3 (`lines 450–451, 462–464`): states $32(m+1)$ multiplications (Example 1, $q=4, n=2$) and $192(m+1)$ multiplications (Example 3, $q=4, n=3$), while giving $16m$ and $64m$ byte additions.
  - Section 2 proof typos (`lines 161, 169`): writes base case $m=1$ instead of $m=0$, and writes summation dummy $\sum_{i=0}^{q-1}$ (shadowing outer $i$) in place of $\sum_{j=0}^{q-1}$ on the third display line.

- **Note**:
  Each of the $n$ stages $1 \le m \le n$ of `Papers.arxiv_2609_14782.fastTensorSeq` computes $q^n$ output coordinates `(v ++ [i] ++ w)`, and each coordinate is a $q$-term sum $\sum_{j \in \mathcal{A}} \mathsf{r}_{m,i}^j X_{m-1}(jvw)$ requiring $q$ scalar multiplications and $q - 1$ scalar additions. Thus the exact FTP operation counts are $n q^{n+1}$ scalar multiplications and $n(q-1)q^n$ scalar additions (plus naive $q^{2n}$ multiplications and $q^n(q^n-1)$ additions). For every $q \ge 2$ and $n \ge 1$, $n q^n < n q^{n+1}$. In Examples 1 and 3, $m$-block CBC invokes the cipher $m+1$ times, so the exact multiplication counts are $(m+1)\cdot 2 \cdot 4^3 = 128(m+1)$ (not $32(m+1)$) and $(m+1)\cdot 3 \cdot 4^4 = 768(m+1)$ (not $192(m+1)$); moreover, $16m$ and $64m$ count only the inter-block CBC chaining additions, whereas the total additions including the $m+1$ FTP transforms are $96(m+1)+16m$ and $576(m+1)+64m$.

- **Lean witnesses & amended theorems**:
  - `Papers.arxiv_2609_14782.sum_stage_ftpMulCount`, `Papers.arxiv_2609_14782.sum_stage_ftpAddCount`: exact stage sums equal `ftpMulCount q n = n * q ^ (n + 1)` and `ftpAddCount q n = n * (q - 1) * q ^ n`.
  - `Papers.arxiv_2609_14782.paper_ftpMulCount_ne_true`: proves `n * q ^ n < ftpMulCount q n` for all `2 ≤ q` and `1 ≤ n`.
  - `Papers.arxiv_2609_14782.ftpMulCount_two_two_counterexample`: at `(q, n) = (2, 2)`, `ftpMulCount 2 2 = 16 = naiveMulCount 2 2` whereas `2 * 2 ^ 2 = 8`.
  - `Papers.arxiv_2609_14782.ftpMulCount_four_two_counterexample`, `Papers.arxiv_2609_14782.ftpMulCount_four_three_counterexample`: at `(4, 2)`, `128 ≠ 32`; at `(4, 3)`, `768 ≠ 192`.
  - `Papers.arxiv_2609_14782.ftpMulCount_lt_naiveMulCount`: proves FTP still achieves strict multiplication savings `n * q ^ (n + 1) < q ^ (2 * n)` whenever `(3 ≤ q ∧ 2 ≤ n) ∨ (q = 2 ∧ 3 ≤ n)`.
  - `Papers.arxiv_2609_14782.IsParamTableCell`, `Papers.arxiv_2609_14782.paramTable_row_two` through `Papers.arxiv_2609_14782.paramTable_row_twelve`: records both printed $\lceil \log_2(nq^n) \rceil$ and exact $\lceil \log_2(nq^{n+1}) \rceil$ across all 55 cells.
  - `Papers.arxiv_2609_14782.example1_params`, `Papers.arxiv_2609_14782.example3_params`: prove `cbcMulCount 4 2 m = 128 * (m + 1) ≠ 32 * (m + 1)`, `cbcMulCount 4 3 m = 768 * (m + 1) ≠ 192 * (m + 1)`, `cbcChainingAddCount`, and `cbcTotalAddCount`.

---

### 2. General Solution Formula Eq. (6) Over $\mathbb{Z}/256\mathbb{Z}$ (Remark 2 & Example 2)

- **Source locations (`arXiv:2609.14782v1`, submitted `2026-09-13`)**:
  - Eq. (6) (`lines 256–264`), Remark 2 (`lines 266–270`), Implementation Example 2 (`lines 453–458`).

- **Note**:
  Eq. (6) forms a bordered orthogonal matrix using $A_1^{-1}$, where $A_1 = I - (1+a_0)^{-1} L^{\mathsf{t}} L$. Over a field with $a_0 \neq 0$, this parametrization is exact (`Papers.arxiv_2609_14782.borderMatrix_mem_orthogonalGroup_iff_exists_general`), because $\det A_1 = a_0$. Over $\mathbb{Z}/256\mathbb{Z}$, however, for every admissible byte vector $b \in (\mathbb{Z}/256\mathbb{Z})^{q-1}$, the stereographic coordinate $a_0$ is always even modulo `256` (`2 ∣ a₀` via $\frac{1 - (4t+1)}{2(2t+1)} = \frac{-2t}{2t+1}$). Hence $\det A_1 = a_0$ is never a unit in $\mathbb{Z}/256\mathbb{Z}$, so $A_1^{-1}$ never exists modulo `256`. Worse, for valid admissible keys with $a_0 = 0 \pmod{256}$ — such as `b = (1, 0, 0)` at `q = 4` (Example 2) — substituting any inverse-surrogate or clearing the lower-left entry yields a zero lower-left column, which fails orthogonality for every $(q-1) \times (q-1)$ matrix $B$ and orthogonal matrix $M$.

- **Lean witnesses & amended theorems**:
  - `Papers.arxiv_2609_14782.two_mul_exists_byteStereoA0`, `Papers.arxiv_2609_14782.not_isUnit_byteStereoA0`: for every admissible byte vector `b`, `byteStereoA0 b` is even and not a unit in `ZMod 256`.
  - `Papers.arxiv_2609_14782.det_byteCompletionBlock_eq_byteStereoA0`, `Papers.arxiv_2609_14782.not_isUnit_byteCompletionBlock`: proves $\det(I - (1+a_0)^{-1} L^{\mathsf{t}} L) = a_0$ and hence the lower-right block `A₁` is never invertible in `ZMod 256`.
  - `Papers.arxiv_2609_14782.bEx2`, `Papers.arxiv_2609_14782.isAdmissibleByteVec_bEx2`, `Papers.arxiv_2609_14782.byteStereoA0_bEx2`: exhibits an admissible `q = 4` byte vector `![1, 0, 0]` with `byteStereoA0 bEx2 = 0`.
  - `Papers.arxiv_2609_14782.generalCompletion_bEx2_not_mem_orthogonalGroup`: proves that for every `B : Matrix (Fin 3) (Fin 3) (ZMod 256)` and orthogonal `M`, Eq. (6) at `bEx2` does not lie in `Matrix.orthogonalGroup (Fin 4) (ZMod 256)`.
  - **Formalization**: `Papers.arxiv_2609_14782.iteratedCompletion M ε a₀ L = borderMatrix 1 0 0 M * orthogonalCompletion ε a₀ L` avoids `A₁⁻¹` and `IsUnit a₀` altogether (`Papers.arxiv_2609_14782.iteratedCompletion_mem_orthogonalGroup`, `Papers.arxiv_2609_14782.iteratedByteOrthogonalMatrix_mem_orthogonalGroup`, `Papers.arxiv_2609_14782.iteratedCompletion_bEx2_mem_orthogonalGroup`, `Papers.arxiv_2609_14782.example2Key`, `Papers.arxiv_2609_14782.example2_params`), confirming that the intended Example 2 key space has size $(4\nu(3)\nu(4))^2$ and $84$-bit length.

---

### 3. Enumeration Formula $\nu(q) = N_{q-1}(1)$

- **Source location (`arXiv:2609.14782v1`, submitted `2026-09-13`)**:
  - Section 3.2.1 (`line 331`), following the definitions of $E_m(j)$ (`line 323`) and $N_m(x)$ (`lines 326–330`).

- **Note**:
  Line 331 writes $\nu(q) = N_{q-1}(1)$. Here $N_{q-1}(x)$ counts representations $\sum_{k=1}^{q-1} y_k^2 = x$ in $\mathbb{Z}/256\mathbb{Z}$, whereas admissibility requires $\sum_{k=1}^{q-1} y_k^2 \equiv 1 \pmod 4$, i.e., summing $N_{q-1}(x)$ over all $x \in E_{q-1}(1)$. Thus $N_{q-1}(1)$ misses all $63$ remaining residues in $\mathbb{Z}/256\mathbb{Z}$ congruent to $1$ modulo $4$.

- **Lean witnesses & amended theorems**:
  - `Papers.arxiv_2609_14782.sq_eq_one_zmod256_iff`: proves $y^2 = 1$ in `ZMod 256` iff $y \in \{1, 127, 129, 255\}$.
  - `Papers.arxiv_2609_14782.byteSumSqWays_one_one`, `Papers.arxiv_2609_14782.admissibleByteCount_two`: prove $N_1(1) = 4$ and $\nu(2) = 2^7 = 128$.
  - `Papers.arxiv_2609_14782.admissibleByteCount_two_ne_ways_one_one`: proves `admissibleByteCount 2 ≠ byteSumSqWays 1 1` ($128 \neq 4$).
  - **Formalization**: `Papers.arxiv_2609_14782.admissibleByteCount_succ_eq_sum_byteSumSqWays` proves $\nu(m + 1) = \sum_{x \in E_m(1)} N_m(x)$ for every $m \ge 0$, alongside `Papers.arxiv_2609_14782.admissibleByteCount_succ_eq_sum_choose` verifying all twelve tabulated values $\nu(2), \dots, \nu(13)$.

---

### 4. Parameter Table Column-1 Rounding

- **Source locations (`arXiv:2609.14782v1`, submitted `2026-09-13`)**:
  - Section 4.1 parameter table (`lines 369–389`) and column-1 specification (`lines 397–398`).

- **Note**:
  Line 397 defines column 1 as $n \log_2(2\nu(q))$ rounded down, i.e., $\lfloor n \log_2(2\nu(q)) \rfloor = \lfloor \log_2((2\nu(q))^n) \rfloor$. However, the printed numbers across `2 ≤ q ≤ 12` and `2 ≤ n ≤ 6` tabulate $n \lfloor \log_2(2\nu(q)) \rfloor$ instead. Since $\log_2(2\nu(q))$ has fractional part in $(0, \tfrac{1}{2})$ when $\nu(q)$ has an odd factor $3 \cdot 2^{21}$ ($q=4, 6, 7$) or exceeds a power of two modestly ($7 = 2^3 - 1$ has $\log_2 7 \approx 2.807$ for $q=8$), the two expressions agree on the 35 cells with $q \in \{2, 3, 5, 9, 10, 11, 12\}$ and differ strictly on all 20 cells with $q \in \{4, 6, 7, 8\}$ (e.g., at $(q, n) = (4, 2)$, $\lfloor \log_2((2\nu(4))^2) \rfloor = \lfloor \log_2(9 \cdot 2^{44}) \rfloor = 47$, whereas the printed entry is $2 \cdot \lfloor \log_2(3 \cdot 2^{22}) \rfloor = 46$).

- **Lean witnesses & amended theorems**:
  - `Papers.arxiv_2609_14782.paramTable_row_two` through `Papers.arxiv_2609_14782.paramTable_row_twelve`: verify both exact $\lfloor \log_2(\text{card}(\text{TensorKey } q\ n)) \rfloor$ and printed $n \lfloor \log_2(2\nu(q)) \rfloor$ for all 55 cells (`2 ≤ q ≤ 12`, `2 ≤ n ≤ 6`).
  - `Papers.arxiv_2609_14782.paramTable_agree_col1`: proves equality on all 35 cells with $q \in \{2, 3, 5, 9, 10, 11, 12\}$.
  - `Papers.arxiv_2609_14782.paramTable_erratum_col1`: proves $n \lfloor \log_2(2\nu(q)) \rfloor < \lfloor \log_2(\text{card}(\text{TensorKey } q\ n)) \rfloor$ on all 20 cells with $q \in \{4, 6, 7, 8\}$.
  - `Papers.arxiv_2609_14782.paramTable_four_two_col1_erratum`: proves at $(q, n) = (4, 2)$ that exact column 1 is `47`, printed column 1 is `46`, and `47 ≠ 46`.

## Source & Attribution

- **Title**: *Fast tensor transforms and ring-valued orthogonal matrices: an application to cryptography*
- **Author(s)**: Jacques Peyrière
- **Copyright**: Copyright © 2026 Jacques Peyrière (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.14782 (`arXiv:2609.14782v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled mathematical sections (`lines 1–494`, excluding post-`\end{document}` comments on `lines 498–501`) of `tensors_cryptosystem.tex` (Sections 2–4.2) using only standard Lean axioms and zero `sorry`s or external axiomatized pillars:

1. **Section 2 — Fast Tensor Product**: Word-index bijections, $n$-factor matrix tensor products $R_1 \otimes \cdots \otimes R_n$ over any commutative semiring (bridged to multilinear mode contraction and Kronecker powers), orthogonal-group invariance over commutative rings, the stage recurrence `Papers.arxiv_2609_14782.fastTensorSeq` and prefix-expansion invariant Eq. (1), reversal evaluation $X_n(\overleftarrow{w}) = (RX)(w)$, and exact arithmetic operation counts.
2. **Section 3.1 & Section 3.2 opening — Orthogonal Completions**: Block-bordered matrices `Papers.arxiv_2609_14782.borderMatrix`, orthogonality system Eqs. (2)–(4), unit redundancy of Eq. (2), classification of Eq. (4) up to left orthogonal factors, rank-one ansatz classification over $\mathbb{R}$, explicit rank-one completions Eq. (7), general completion parametrization Eq. (6) over a field, unit-free iterated completion `Papers.arxiv_2609_14782.iteratedCompletion`, and rational/ring stereographic parametrization Eq. (8).
3. **Section 3.2.1 — Orthogonal Matrices over $\mathbb{Z}/256\mathbb{Z}$**: Admissibility `(∑ j, (b j).val ^ 2) % 4 = 1`, reduced rational stereographic fractions with odd denominators and even first numerator, exact reductions modulo `256`, two-to-one injectivity of `Papers.arxiv_2609_14782.byteOrthogonalMatrix`, non-invertibility of `A₁` modulo `256` with counterexample and repair for Remark 2 / Example 2, closed-form binomial enumeration of $\nu(q)$ for `2 ≤ q ≤ 13`, and the additive sets $E_m(j)$ and multiplicities $N_m(x)$.
4. **Sections 4.1 & 4.2 — Symmetric Cryptosystems and Implementations**: Secret key spaces `Papers.arxiv_2609_14782.TensorKey` and `Papers.arxiv_2609_14782.IteratedTensorKey`, exact key cardinalities and bit-length bounds, block encryption/decryption and FTP equivalence, algebraic chosen-plaintext recovery of the first factor `R₁` and tail first column for `3 ≤ q` (with exact sign-collision sharpness at `q = 2`), verification of all 55 cells of the Section 4.1 parameter table (`2 ≤ q ≤ 12`, `2 ≤ n ≤ 6`), CBC multi-block and shared-IV modes, and concrete non-degenerate witnesses for Implementation Examples 1, 2, and 3.

Heuristic background prose (e.g., differential-cryptanalysis motivation referencing Biham–Shamir and informal asymptotic remarks on iterated completions) is not turned into cryptographic reduction axioms; all mathematical theorems, constructions, counts, and concrete examples stated in Sections 2–4.2 are proved directly.

## Modules

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2609_14782.FastTensorProduct` | Section 2 (`lines 100–181`), complexity claims (`lines 64–65, 74–75, 357–359`) | `Papers.arxiv_2609_14782.ofWord`, `Papers.arxiv_2609_14782.toWord`, `Papers.arxiv_2609_14782.wordIndexEquiv`, `Papers.arxiv_2609_14782.tensorProductMatrix`, `Papers.arxiv_2609_14782.fastTensorSeq`, `Papers.arxiv_2609_14782.fastTensorSeq_eq_sum_wordPrefixWeight`, `Papers.arxiv_2609_14782.fastTensorSeq_reverse`, `Papers.arxiv_2609_14782.ftpMulCount`, `Papers.arxiv_2609_14782.ftpAddCount` |
| `Papers.arxiv_2609_14782.OrthogonalCompletion` | Section 3.1 (`lines 183–270`), Section 3.2 opening (`lines 273–299`) | `Papers.arxiv_2609_14782.borderMatrix`, `Papers.arxiv_2609_14782.borderMatrix_mem_orthogonalGroup_iff`, `Papers.arxiv_2609_14782.borderMatrix_mem_orthogonalGroup_of_isUnit`, `Papers.arxiv_2609_14782.one_add_smul_vecMulVec_solves_iff_real`, `Papers.arxiv_2609_14782.orthogonalCompletion`, `Papers.arxiv_2609_14782.borderMatrix_mem_orthogonalGroup_iff_exists_general`, `Papers.arxiv_2609_14782.iteratedCompletion`, `Papers.arxiv_2609_14782.stereoA0`, `Papers.arxiv_2609_14782.stereoVec` |
| `Papers.arxiv_2609_14782.ByteOrthogonal` | Section 3.2.1 (`lines 301–333`), Remark 2 / Example 2 over `ZMod 256` (`lines 256–270, 453–458`) | `Papers.arxiv_2609_14782.IsAdmissibleByteVec`, `Papers.arxiv_2609_14782.byteStereoA0`, `Papers.arxiv_2609_14782.byteStereoVec`, `Papers.arxiv_2609_14782.byteOrthogonalMatrix`, `Papers.arxiv_2609_14782.byteOrthogonalMatrix_injective`, `Papers.arxiv_2609_14782.not_isUnit_byteCompletionBlock`, `Papers.arxiv_2609_14782.generalCompletion_bEx2_not_mem_orthogonalGroup`, `Papers.arxiv_2609_14782.admissibleByteCount_two`–`thirteen`, `Papers.arxiv_2609_14782.byteSumSqValues`, `Papers.arxiv_2609_14782.byteSumSqWays` |
| `Papers.arxiv_2609_14782.Defs` | Section 4 definitions (`lines 334–465`) | `Papers.arxiv_2609_14782.TensorKey`, `Papers.arxiv_2609_14782.keyBitLength`, `Papers.arxiv_2609_14782.IteratedTensorKey`, `Papers.arxiv_2609_14782.iteratedKeyBitLength`, `Papers.arxiv_2609_14782.cbcEncrypt`, `Papers.arxiv_2609_14782.cbcDecrypt`, `Papers.arxiv_2609_14782.cbcSingleEncrypt`, `Papers.arxiv_2609_14782.cbcSingleDecrypt`, `Papers.arxiv_2609_14782.cbcChainingAddCount`, `Papers.arxiv_2609_14782.cbcMulCount`, `Papers.arxiv_2609_14782.cbcTotalAddCount` |
| `Papers.arxiv_2609_14782.Cryptosystem` | Sections 4.1–4.2 theorems, table, and examples (`lines 334–465`) | `Papers.arxiv_2609_14782.card_tensorKey`, `Papers.arxiv_2609_14782.chosen_plaintext_first_columns_tensorKey`, `Papers.arxiv_2609_14782.tensorKey_two_first_columns_collision`, `Papers.arxiv_2609_14782.IsParamTableCell`, `Papers.arxiv_2609_14782.paramTable_row_two`–`twelve`, `Papers.arxiv_2609_14782.cbcDecrypt_cbcEncrypt`, `Papers.arxiv_2609_14782.example1_params`, `Papers.arxiv_2609_14782.example2_params`, `Papers.arxiv_2609_14782.example3_params` |
| `Papers.arxiv_2609_14782` | Full umbrella | Re-exports all five submodules |

## Concrete Implementation Witnesses

Non-degenerate keys over `ZMod 256` instantiate the main constructions and prove every claimed parameter and operation identity:

- **Example 1 (`Papers.arxiv_2609_14782.example1Key`, `Papers.arxiv_2609_14782.example1_params`)**: $q = 4, n = 2$, $16$-byte blocks, $50$-bit key space with $(2\nu(4))^2 \cdot 256^{16} = 3^2 \cdot 2^{172}$ brute-force work, full orthogonal factor verification and CBC roundtrip recovery, $16m$ chaining additions, $96(m+1)+16m$ total additions, and $128(m+1)$ multiplications.
- **Example 2 (`Papers.arxiv_2609_14782.example2Key`, `Papers.arxiv_2609_14782.example2_params`)**: $q = 4, n = 2$ iterated completion via `Papers.arxiv_2609_14782.iteratedCompletion`, $16$-byte blocks, $84$-bit key space with $(4\nu(3)\nu(4))^2 \cdot 256^{16} = 3^2 \cdot 2^{204}$ brute-force work, full orthogonality of inner $3 \times 3$ and outer $4 \times 4$ matrices, and CBC roundtrip recovery.
- **Example 3 (`Papers.arxiv_2609_14782.example3Key`, `Papers.arxiv_2609_14782.example3_params`)**: $q = 4, n = 3$, $64$-byte blocks, $75$-bit key space with $(2\nu(4))^3 \cdot 256^{64} = 3^3 \cdot 2^{578}$ brute-force work, full orthogonal factor verification and CBC roundtrip recovery, $64m$ chaining additions, $576(m+1)+64m$ total additions, and $768(m+1)$ multiplications.
