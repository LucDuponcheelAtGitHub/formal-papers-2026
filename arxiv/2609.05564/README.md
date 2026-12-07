# Constructions of Complete Permutations over $\mathbb{F}_q^n$ (`arXiv:2609.05564v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sartaj Ul Hasan, Ramandeep Kaur, Hridesh Kumar, Daniel Panario, and Qiang
Wang, *Constructions of complete permutations over $\mathbb{F}_q^n$* (`arXiv:2609.05564v1`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following three discrepancies appear in Sartaj Ul Hasan, Ramandeep Kaur, Hridesh Kumar, Daniel
Panario, and Qiang Wang, *Constructions of complete permutations over $\mathbb{F}_q^n$*,
`arXiv:2609.05564v1` (`FinalVersion.tex`). Each is accompanied by
an explicit counterexample and a sharp amended statement proved under standard Lean axioms in
`Papers/arxiv_2609_05564/`.

### 1. Sign convention in Lemma 2.4 (`FinalVersion.tex`, lines 232--285)

Section 1 (`FinalVersion.tex`, lines 154 and 163) defines a complete permutation over
$\mathbb{F}_q^n$ as a permutation $\Phi$ such that $X \mapsto \Phi(X) + X$ is also a permutation.
Lemma 2.4 (`\label{l22}`, quoting Sun--Li--Guo--Qu 2021, Theorem 1) uses the matrix
$M - \mathbf{I}_n$, which characterizes orthomorphisms ($\Psi(X)$ and $\Psi(X) - X$ both
bijective) rather than $+X$ complete permutations when $\mathrm{char}(\mathbb{F}_q) \neq 2$.

- **Counterexample (`Papers/arxiv_2609_05564/GeneralPsi.lean`)**:
  `Papers.arxiv_2609_05564.slgq_add_convention_counterexample` constructs an explicit instance
  over $\mathbb{F}_3^2$ ($n = 2$, $M = \mathbf{I}_2$, $a = (1, 0)$, $\psi = 0$) satisfying every
  standing hypothesis of Lemma 2.4: $\Psi(X) = X$ is a complete permutation over $\mathbb{F}_3^2$
  (since $X \mapsto X$ and $X \mapsto 2X$ are both bijective), yet
  $\mathrm{rank}(M - \mathbf{I}_2) = 0 \notin \{n - 1, n\} = \{1, 2\}$, so neither branch of
  Lemma 2.4 holds.
- **Exact and amended statements (`Papers/arxiv_2609_05564/GeneralPsi.lean`)**:
  `Papers.arxiv_2609_05564.slgq_complete_permutation_iff` proves the exact equivalence for the
  orthomorphism property ($\Psi(X)$ and $\Psi(X) - X$ bijective) over arbitrary finite fields
  $K$, and `Papers.arxiv_2609_05564.slgq_isCompletePermutation_iff_charTwo` derives the
  equivalence for `IsCompletePermutation` when $\mathrm{char}(K) = 2$.

### 2. Example 4.4 matrix dimension, determinant sum, and second polynomial (`FinalVersion.tex`, lines 686--715)

1. **Matrix dimension of $A$ (`FinalVersion.tex`, lines 700--704)**:
   Example 4.4 writes $A$ with $2$ rows ($m = 2$), while line 708 defines
   $\psi_1 = a_1 x_1 + a_2 x_2 + a_3 x_3$, $\psi_2 = b_1 x_1 + b_2 x_2 + b_3 x_3$,
   $\psi_3 = c_1 x_1 + c_2 x_2 + c_3 x_3$, and $\psi_i = 0$ for $i > 3$, which requires $m = 3$
   and the $3 \times n$ projection matrix
   $A = [\mathbf{I}_3 \;\; \mathbf{0}_{3 \times (n - 3)}]$ for $n \ge 4$
   (`Papers.arxiv_2609_05564.example4_3_A`).
2. **Determinant sum indices (`FinalVersion.tex`, lines 709 and 712)**:
   The double sum $\sum_{j=1}^3 \sum_{k=1}^3 (a_k b_{6 - (j + k)}) c_j$ used to denote $\det(D)$
   in characteristic $2$ omits the condition $k \neq j$ (which otherwise accesses out-of-range
   entries $b_4, b_0$ and adds $a_2 b_2 c_2$).
3. **Second non-singularity polynomial (`FinalVersion.tex`, lines 710--714)**:
   With the $n \times n$ companion matrix $M$ (`example4_3_M`),
   $A = [\mathbf{I}_3 \;\; \mathbf{0}]$ (`example4_3_A`), and $3 \times 3$ matrix
   $D = (a_i, b_i, c_i)_{1 \le i \le 3}$ (`example4_3_D`) over $\mathbb{F}_q$ ($q = 2^u$,
   $n \ge 4$), the matrix $A(M + \mathbf{I}_n)^{-1} M D_1$ equals $B_0 D$ where
   $B_0 = \begin{bmatrix} 1 & 0 & 0 \\ 1 & 1 & 0 \\ 1 & 1 & 1 \end{bmatrix}$.
   Expanding $\det(\mathbf{I}_3 + B_0 D) \neq 0$ in characteristic $2$ yields
   $$\det(D) + a_1 b_2 + a_2 b_1 + a_1 b_3 + a_3 b_1 + a_3 c_1 + a_3 c_2 + a_1 c_3 + a_2 c_3 +
     b_2 c_3 + b_3 c_2 + a_1 + a_2 + a_3 + b_2 + b_3 + c_3 + 1 \neq 0.$$
   Relative to this exact expansion, the printed inequality at `FinalVersion.tex` line 712 omits
   $a_1 b_2 + a_2 b_1 + a_2 + b_2$ and includes extraneous terms $a_2 c_1 + a_1 c_2 + c_2$.

- **Counterexample (`Papers/arxiv_2609_05564/GeneralPsiExamples.lean`)**:
  `Papers.arxiv_2609_05564.example4_3_printed_counterexample` constructs an explicit instance
  over $\mathbb{F}_2^4$ ($n = 4$, $c_2 = 1$, remaining entries of $D$ equal to $0$) satisfying
  every standing and local assumption of Example 4.4 for which $\Psi(X) = M(X + \psi(AX))$ is a
  complete permutation over $\mathbb{F}_2^4$, whereas the printed second polynomial inequality at
  `FinalVersion.tex` line 712 reduces to $0 \neq 0$ (false).
- **Amended statement (`Papers/arxiv_2609_05564/GeneralPsiExamples.lean`)**:
  `Papers.arxiv_2609_05564.example4_3_isCompletePermutation_repaired` proves the exact
  equivalence for all finite fields $K$ of characteristic $2$ and all $n \ge 4$.

### 3. Lai--Massey round sign in Section 4.2 (`FinalVersion.tex`, lines 785, 793--801 vs. Figure 1, lines 803--839)

Section 4.2 introduces the Lai--Massey cipher over a general finite field $\mathbb{F}_q$
(`FinalVersion.tex`, line 776) and writes $\Delta_i = L_{i-1} + R_{i-1}$ in the displayed
equations (lines 785 and 793--801), claiming that the boxed round map
$\mathcal{R}_{K_i}(L, R) = (\Psi(L + F_{K_i}(L + R)),\; R + F_{K_i}(L + R))$ is a permutation
for an arbitrary (not necessarily invertible) round function $F_{K_i}$. In contrast, Figure 1
(`\label{fig:enc-round}`, line 815) uses a subtraction gate `$-$` computing
$\Delta_i = L_{i-1} - R_{i-1}$. Over odd characteristic, the boxed additive formula fails to be
bijective even when $\Psi$ is a complete permutation.

- **Counterexample (`Papers/arxiv_2609_05564/LaiMassey.lean`)**:
  `Papers.arxiv_2609_05564.laiMasseyRoundAdd_not_bijective_zmod3` constructs an explicit
  instance over $\mathbb{F}_3^2$ ($n = 2$, $m = 1$, $M = \mathbf{I}_2$, $A = [1 \;\; 0]$,
  $\psi = 0$, $F_{K_i} = \mathrm{id}$) for which $\Psi(X) = X$ is a complete permutation over
  $\mathbb{F}_3^2$, yet `laiMasseyRoundAdd M A ψ id` maps both $(0, 0)$ and $((1, 0), (1, 0))$ to
  $(0, 0)$ and is therefore not bijective.
- **Amended statements (`Papers/arxiv_2609_05564/LaiMassey.lean`)**:
  `Papers.arxiv_2609_05564.bijective_laiMasseyRoundSub` and `bijective_laiMasseyCipherSub`
  prove bijectivity of Figure 1's subtraction-gate Lai--Massey round and $r$-round cascade over
  arbitrary fields $K$ whenever $\Psi$ is bijective; `bijective_laiMasseyRoundAdd_charTwo` and
  `bijective_laiMasseyCipherAdd_charTwo` recover bijectivity of the boxed additive formula when
  $\mathrm{char}(K) = 2$.

## Source & Attribution

- **Title**: *Constructions of complete permutations over $\mathbb{F}_q^n$*
- **Author(s)**: Sartaj Ul Hasan, Ramandeep Kaur, Hridesh Kumar, Daniel Panario, Qiang Wang
- **Copyright**: Copyright © 2026 Sartaj Ul Hasan, Ramandeep Kaur, Hridesh Kumar, Daniel Panario, Qiang Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.05564 (`arXiv:2609.05564v1`); arXiv cs.CR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every definition, lemma, proposition, theorem, remark, example, and cipher construction from
  Sections 1--4 of `arXiv:2609.05564v1` is formalized inside `namespace Papers.arxiv_2609_05564`
  and exported from `Papers/arxiv_2609_05564.lean`.
- All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`), with zero `sorry`s and zero custom axioms.
- Three repairable discrepancies in `arXiv:2609.05564v1` (Lemma 2.4 sign convention in odd
  characteristic, Example 4.4 matrix dimension/determinant sum/second polynomial, and Section 4.2
  additive vs. Figure 1 subtraction Lai--Massey round in odd characteristic) are documented with
  explicit counterexamples and sharp amended theorems in `## Formalization Notes`.

## Module Overview

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2609_05564/Basic.lean` | Sections 1 & 2 | Complete permutations (`IsCompletePermutation`), bridges to `Group.IsCompleteMapping` and `Group.IsOrthomorphism`, orthogonal systems (`IsOrthogonalPolySystem`, `IsOrthogonalMapSystem`, Def. 2.1), the AGW criterion (`agw_criterion`, Lemma 2.2), and matrix rank/left-annihilator lemmas |
| `Papers/arxiv_2609_05564/ExtendedDiscrete.lean` | Sections 2 & 3 | Extended discrete permutation and complete permutation criteria for $F(X) = T(X + B^t f(AX))$ (Lemma 2.3, Theorems 3.1--3.3, Remark 3.4, Theorem 3.5) |
| `Papers/arxiv_2609_05564/ExtendedExamples35_36.lean` | Section 3 | Infinite families of complete permutations in Examples 3.6 ($\mathrm{rank}(T + \mathbf{I}_n) = n$ in characteristic $2$) and 3.7 ($\mathrm{rank}(T + \mathbf{I}_n) = n - 2$ over arbitrary $\mathbb{F}_q$) |
| `Papers/arxiv_2609_05564/ExtendedExample37.lean` | Section 3 | Infinite family of complete permutations in Example 3.8 ($\mathrm{rank}(T + \mathbf{I}_n) = n - 1$ over arbitrary $\mathbb{F}_q$) |
| `Papers/arxiv_2609_05564/GeneralPsi.lean` | Sections 2 & 4.1 | Completeness criteria for $\Psi(X) = M(X + \psi(AX))$ (Theorem 4.1, Lemma 2.4 with characteristic-$2$ specialization and odd-characteristic counterexample, Theorem 4.3) |
| `Papers/arxiv_2609_05564/GeneralPsiExamples.lean` | Section 4.1 | Companion-matrix and signed-cycle constructions in Examples 4.4 and 4.5, counterexample to the printed second polynomial of Example 4.4, and $\mathbb{F}_3^3$ witness for Example 4.5 |
| `Papers/arxiv_2609_05564/LaiMassey.lean` | Section 4.2 | Lai--Massey round and multi-round cipher bijectivity, odd-characteristic counterexample to the boxed additive round formula, and differential non-triviality (Figures 1--2) |
| `Papers/arxiv_2609_05564.lean` | All | Root export module importing all leaf modules above |

## Statement Mapping

| Paper Reference | Lean Declaration (`Papers.arxiv_2609_05564`) | Module |
|:--- |:--- |:--- |
| Section 1 (Complete permutation) | `IsCompletePermutation`, `isCompletePermutation_iff_isCompleteMapping_multiplicative`, `isCompletePermutation_iff_isOrthomorphism_charTwo` | `Basic.lean` |
| Definition 2.1 (Orthogonal system) | `IsOrthogonalPolySystem`, `IsOrthogonalMapSystem`, `isOrthogonalMapSystem_iff_bijective`, `isOrthogonalPolySystem_iff_bijective` | `Basic.lean` |
| Lemma 2.2 (AGW criterion) | `agw_criterion` | `Basic.lean` |
| Lemma 2.3 | `bijective_linExtMap_of_mul_transpose_eq_zero` | `ExtendedDiscrete.lean` |
| Lemma 2.4 (SLGQ 2021, Thm. 1) | `slgq_complete_permutation_iff`, `slgq_isCompletePermutation_iff_charTwo`, `slgq_add_convention_counterexample` | `GeneralPsi.lean` |
| Theorem 3.1 | `linExtMap`, `linExtInducedG`, `bijective_linExtMap_iff` | `ExtendedDiscrete.lean` |
| Theorem 3.2 | `bijective_linExtMap_of_sub_mem_ker` | `ExtendedDiscrete.lean` |
| Theorem 3.3 | `topLeftIdBlock`, `orthogonalExtensionFun`, `bijective_linExtMap_of_orthogonalSystem`, `bijective_linExtMap_of_orthogonalPolySystem` | `ExtendedDiscrete.lean` |
| Remark 3.4 | `card_function_space_eq`, `card_orthogonal_extension_family_eq` | `ExtendedDiscrete.lean` |
| Theorem 3.5 | `linExtInducedH1`, `linExtInducedH2`, `isCompletePermutation_linExtMap_iff` | `ExtendedDiscrete.lean` |
| Example 3.6 | `ex35T`, `ex35A`, `ex35B`, `ex35f`, `example3_5_isCompletePermutation`, `example3_5_witness_zmod2` | `ExtendedExamples35_36.lean` |
| Example 3.7 | `ex36T`, `ex36A`, `ex36B`, `ex36C`, `ex36f`, `example3_6_isCompletePermutation`, `example3_6_witness_zmod3` | `ExtendedExamples35_36.lean` |
| Example 3.8 | `ex37T`, `ex37A`, `ex37B`, `ex37C`, `ex37f`, `example3_7_isCompletePermutation`, `example3_7_witness_zmod3` | `ExtendedExample37.lean` |
| Theorem 4.1 | `psiTransform`, `isCompletePermutation_psiTransform_iff` | `LaiMassey.lean`, `GeneralPsi.lean` |
| Theorem 4.3 | `linearLift`, `leftSquareBlock`, `mul_linearLift_eq_leftSquareBlock_mul`, `isCompletePermutation_psiTransform_linear_iff` | `GeneralPsi.lean` |
| Example 4.4 | `example4_3_M`, `example4_3_A`, `example4_3_D`, `example4_3_isCompletePermutation_repaired`, `example4_3_printed_counterexample` | `GeneralPsiExamples.lean` |
| Example 4.5 | `example4_4_M`, `example4_4_A`, `example4_4_D`, `example4_4_isCompletePermutation`, `example4_4_witness_zmod3` | `GeneralPsiExamples.lean` |
| Section 4.2 & Figures 1--2 | `laiMasseyRoundAdd`, `laiMasseyRoundSub`, `laiMasseyCipherAdd`, `laiMasseyCipherSub`, `bijective_laiMasseyRoundSub`, `bijective_laiMasseyRoundAdd_charTwo`, `bijective_laiMasseyCipherSub`, `bijective_laiMasseyCipherAdd_charTwo`, `laiMasseyRoundAdd_not_bijective_zmod3`, `laiMasseyRoundSub_diff_ne_of_injective_sub`, `laiMasseyRoundAdd_diff_ne_of_isCompletePermutation_charTwo` | `LaiMassey.lean` |
