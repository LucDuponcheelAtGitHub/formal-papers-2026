# Riordan Arrays and Shifted Hankel Determinants of OEIS A005773 (`arXiv:2610.00775v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of every mathematical definition, lemma, proposition, theorem, and
corollary in Daniel Yaqubi and Madjid Mirzavaziri, *"Riordan Arrays and Shifted Hankel
Determinants of OEIS A005773"*, `arXiv:2610.00775v1` (`math.CO`, `2026-09-30`), proved entirely
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`
and zero extra axioms or megatheorems.

## Source & Attribution

- **Title**: *Riordan Arrays and Shifted Hankel Determinants of OEIS A005773*
- **Author(s)**: Daniel Yaqubi, Madjid Mirzavaziri
- **Copyright**: Copyright © 2026 Daniel Yaqubi, Madjid Mirzavaziri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.00775 (`arXiv:2610.00775v1`, 2026-09-30); arXiv `math.CO` (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2610_00775`. Prose attribution of $m_{n,j} = (P_{\mathcal{MP}}^n)_{0,j} = d_{n,j}$
and $E_r(n)$ to unweighted Motzkin-prefix endpoint counts in Section 2 is recorded with explicit `n = 1`
counterexamples and the exact weighted / tail-sum interpretations in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Source Sections & Results | Key Formalized Results |
| :--- | :--- | :--- |
| [Basic.lean](Papers/arxiv_2610_00775/Basic.lean) | Sec. 1, Sec. 3 (Prop. 3.2) | `MotzkinPrefix`, `motzkinPrefixCount` ($\mathcal{MP}_n$), `perfectLatticeCount` ($a_n$), Motzkin-prefix bijection with nonnegative ternary walks, initial values, last-zero-visit convolution `perfectLatticeCount_succ_eq_sum_motzkin_mul` |
| [GeneratingFunctions.lean](Papers/arxiv_2610_00775/GeneratingFunctions.lean) | Sec. 2 (Lem. 2.1, Thm. 2.2, Cor. 2.3, Thm. 2.4, Lem. 2.5, Prop. 2.6), Sec. 3 (Props. 3.1–3.2) | Formal series $A(X)$, $g(X)$, $f(X) = X M(X)$, ODEs, coefficient recurrences, Howroyd identity, real-analytic convergent power series and ODEs, proper Riordan arrays `motzkinPrefixRiordan` ($D_{\mathcal{MP}}$) and `perfectLatticeRiordan` ($\widehat{D}$) with `A`- and `Z`-sequences |
| [ProductionAndPeriodThree.lean](Papers/arxiv_2610_00775/ProductionAndPeriodThree.lean) | Sec. 2 (Thm. 2.8, Prop. 2.9, Thm. 2.10, Cor. 2.11, Thm. 2.12, Cor. 2.13, Thm. 2.14, Cors. 2.15–2.16, Thm. 2.17, Cors. 2.18–2.20) | Production matrices $P_{\mathcal{MP}}$ (symmetric) and $P_{\widehat{D}}$ (non-symmetric), Cholesky factorization $D_{\mathcal{MP}} D_{\mathcal{MP}}^T = (\mathcal{MP}_{i+j})$, $\det(\mathcal{MP}_{i+j}) = 1$, boundary factorization $\widehat{D} = D_{\mathcal{MP}} R$, $P_{\widehat{D}} = R^{-1} P_{\mathcal{MP}} R$, weighted / tail-sum Motzkin endpoint formulas, strict endpoint inequality, $E_0(n), E_1(n), E_2(n)$, cube-root evaluations, row sums of $\widehat{D}$ |
| [InversesAndChebyshev.lean](Papers/arxiv_2610_00775/InversesAndChebyshev.lean) | Sec. 2 (Thm. 2.21, Prop. 2.22, Cor. 2.23, Rem. 2.24, Cor. 2.25, Rem. 2.26) | Explicit Lagrange-inversion & trinomial/multinomial formula for $\widehat{d}_{n,k}$, inverse arrays $D_{\mathcal{MP}}^{-1}$ & $\widehat{D}^{-1}$, period-3 first column of $D_{\mathcal{MP}}^{-1}$, orthogonal row polynomials $Q_n(t)$, J-fraction expansion & Hankel determinant, Chebyshev $U_n((t-1)/2) - U_{n-1}((t-1)/2)$ identity, non-orthogonality of $\widehat{D}^{-1}$ |
| [HankelDeterminants.lean](Papers/arxiv_2610_00775/HankelDeterminants.lean) | Subsec. 2.1 (Thm. 2.27, Rem. 2.28, Cor. 2.29, Eq. (2.1), Thm. 2.30, Lem. 2.31, Thm. 2.32) | Unified factorizations $H^{(0)} = \widehat{D}(1 \oplus T)\widehat{D}^T$ & $H^{(r)} = D_{\mathcal{MP}} P^{r-1} D_{\mathcal{MP}}^T$, minor reductions $\Delta_n^{(0)} = \det T_{n-1}$ & $\Delta_n^{(r)} = \det((P^{r-1})_n)$, $\Delta_n^{(2)} = \delta_n = 2\cos((n-1)\pi/3)$, Desnanot–Jacobi identity, explicit $\Delta_n^{(3)}$ (mod $3$) & $\Delta_n^{(4)}$ (mod $6$) |
| [Identities.lean](Papers/arxiv_2610_00775/Identities.lean) | Sec. 3 (Props. 3.1–3.7, 3.13–3.14) | Real-analytic quadratic identity, weighted compositions, binomial & inverse-binomial transforms (A001405, A001700), Catalan substitution & alternating sum, base-3 $n$-digit numbers with digit sum $n$ & trinomial binomial sum, nonconsecutive & singleton-free $n$-multisets on `Fin n`, asymptotic $a_n \sim 3^{n - 1/2} / \sqrt{\pi n}$ |
| [DirectedAnimals.lean](Papers/arxiv_2610_00775/DirectedAnimals.lean) | Sec. 1, Sec. 3 (Prop. 3.12) | Heap/cone decomposition proving `Fintype.card (OctantDirectedAnimal (n + 1)) = Nat.motzkin n` and `Fintype.card (DirectedAnimal n) = perfectLatticeCount n` |
| [CombinatorialModels.lean](Papers/arxiv_2610_00775/CombinatorialModels.lean) | Sec. 3 (Props. 3.8–3.10) | Plane rooted trees with non-root outdegree $\le 2$, symmetric Dyck paths of semilengths $2n-1$ and $2n$ avoiding even-level peaks, Dyck words avoiding `DUUU` |
| [AvoidingPermutations.lean](Papers/arxiv_2610_00775/AvoidingPermutations.lean) | Sec. 3 (Prop. 3.11) | Permutations of `Fin n` avoiding both vincular `1-23-4` (`Equiv.Perm.AvoidsVincularMid perm1234`) and classical `1-3-2` (`Equiv.Perm.AvoidsPattern PatternPerm.perm132`) |
| [../arxiv_2610_00775.lean](Papers/arxiv_2610_00775/) | Root export | Re-exports all nine modules of the formalization |

## Formalization Notes

Formalization of Daniel Yaqubi and Madjid Mirzavaziri, *"Riordan Arrays and Shifted Hankel
Determinants of OEIS A005773"* (`arXiv:2610.00775v1`), proved under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`). Except for the prose interpretation noted below,
all results across all nine modules match the source preprint directly without modification.

### 1. Section 2 (Corollary 2.16 and prose preceding Theorem 2.17): Unweighted vs. Weighted Motzkin Endpoint Interpretation of $d_{n,j}$ and $E_r(n)$

- **Source location**: Section 2 of `arXiv:2610.00775v1`, Corollary 2.16 and the defining prose immediately preceding Theorem 2.17.
- **Description**: Corollary 2.16 defines $m_{n,j} := (P_{\mathcal{MP}}^n)_{0,j} = d_{n,j}$ and describes $m_{n,j}$ in prose as *"the number of Motzkin paths of length $n$ starting at height $0$ and ending at height $j$"*, and the defining prose preceding Theorem 2.17 likewise describes $E_r(n) = \sum_{0 \le j \le n,\, j \equiv r \pmod 3} d_{n,j}$ as *"the number of Motzkin paths of length $n$ whose final height is congruent to $r$ modulo $3$"*. Because the $(0, 0)$ entry of the production matrix $P_{\mathcal{MP}}$ is $2$ rather than $1$, the algebraic quantities $m_{n,j} = (P_{\mathcal{MP}}^n)_{0,j} = d_{n,j}$ count Motzkin paths of length $n$ from height $0$ to height $j$ in which horizontal steps at height $0$ carry weight $2$ (equivalently, unweighted Motzkin prefixes of length $n$ ending at height $l \ge j$), rather than unweighted Motzkin paths ending at height $j$.
- **Compiling `n = 1` counterexamples** (all in [ProductionAndPeriodThree.lean](Papers/arxiv_2610_00775/ProductionAndPeriodThree.lean) under `namespace Papers.arxiv_2610_00775`):
  - `card_motzkinPath_one_zero_ne_motzkinPrefixEntry`: for $n = 1, j = 0$, the unweighted path count is $|\mathrm{MotzkinPath}(1, 0, 0)| = 1 \ne 2 = d_{1, 0} = (P_{\mathcal{MP}}^1)_{0,0}$.
  - `not_unweighted_endpoint_strict_ineq_one`: substituting unweighted endpoint counts $|\mathrm{MotzkinPath}(1, 0, j)|$ into Corollary 2.16 at $n = 1, k = 0$ yields $1 < 1$, which is false.
  - `unweighted_endpoint_mod3_zero_one_ne`: at $n = 1$, the unweighted residue-$0$ endpoint sum is $|\mathrm{MotzkinPath}(1, 0, 0)| = 1 \ne 2 = 3^{1-1} + a_1$ (the value asserted by Theorem 2.17 for $E_0(1)$).
- **True statements proved**:
  - `motzkinPrefixRiordan_entry_eq_motzkinWeightSum` / `motzkinPrefixEntry_eq_motzkinWeightSum`: $(D_{\mathcal{MP}})_{n,j} = d_{n,j}$ equals `motzkinWeightSum (fun i ↦ if i = 0 then 2 else 1) (fun _ ↦ 1) n 0 j` (weight $2$ on level steps at height $0$).
  - `motzkinPrefixEntry_eq_sum_Icc_card`: equivalently, $d_{n,j} = \sum_{l = j}^{n} |\mathrm{MotzkinPath}(n, 0, l)|$ counts unweighted Motzkin prefixes of length $n$ ending at height $l \ge j$ (so $d_{n,j} - d_{n,j+1} = |\mathrm{MotzkinPath}(n, 0, j)|$, `motzkinPrefixEntry_sub_succ_eq_card`).
  - Under this canonical algebraic definition $d_{n,j} = (P_{\mathcal{MP}}^n)_{0,j}$ and $E_r(n) = \sum_{0 \le j \le n,\, j \equiv r \pmod 3} d_{n,j}$, all algebraic claims and proofs in Corollary 2.16 and Theorems/Corollaries 2.17–2.20 hold without modification (`sum_mod3_one_lt_sum_mod3_zero_motzkinPrefixRiordan`, `endpointTotalMod3_zero`, `endpointTotalMod3_one`, `endpointTotalMod3_two`, `sum_period3_filter_complex`, `sum_motzkinPrefixRiordan_mul_pow_primitiveRoot_three`, `sum_range_perfectLatticeRiordan_entry`).
