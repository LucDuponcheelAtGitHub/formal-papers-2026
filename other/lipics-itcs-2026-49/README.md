# Debordering Closure Results in Determinantal and Pfaffian Ideals (`lipics-itcs-2026-49`)

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.ITCS.2026.49`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the determinantal ideal closure debordering results from *Debordering Closure Results in Determinantal and Pfaffian Ideals* (LIPIcs ITCS 2026), proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Debordering Closure Results in Determinantal and Pfaffian Ideals*
- **Author(s)**: Anakin Dey and Zeyu Guo
- **Copyright**: Copyright © Anakin Dey and Zeyu Guo (retained under CC BY 4.0).
- **Source**: `lipics-itcs-2026-49`; DOI: https://doi.org/10.4230/LIPIcs.ITCS.2026.49; LIPIcs ITCS 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

For any nonzero degree-$d$ polynomial $f(X) \in I_{n, m, r}^{\mathrm{det}}$ (with $r \ge 1$) over a field $\mathbb{F}$ of cardinality $|\mathbb{F}| \ge 100 (d + 1)^3 ((n + 1)^3 + (m + 1)^3)$, every polynomial computable by an algebraic branching program (ABP) on at most $r$ vertices can be computed (in characteristic $0$ or $> d$, and up to a Frobenius power $p^k \le d$ in characteristic $p > 0$) by a depth-$3$ $f$-oracle circuit with a top addition gate and size $O(n m d^4 \ell r (n^3 + m^3))$ (`Papers.lipics_itcs_2026_49.theorem_45_abp_oracle_circuit`). Combining this with the Mahajan–Vinay determinantal ABP construction (`Papers.lipics_itcs_2026_49.mahajanVinayABP`) yields a depth-$3$ $f$-oracle circuit of size $O(n m d^4 r^{5/3} (n^3 + m^3))$ computing the $t \times t$ determinant for $\max(2, t^3) \le r$ (`Papers.lipics_itcs_2026_49.corollary_46_det_oracle_circuit` and `Papers.lipics_itcs_2026_49.theorem_6_debordering_det`).

## Formalization Notes

- **Lemma 41 unitriangular entry degree and `unitriangularAlgEquiv` bypass**: In the source proof of Lemma 41, the polynomial degree in $\Lambda$ of each entry $(M(\Lambda))_{i,j}$ of the ordered product of elementary matrices $M(\Lambda) = \prod_{1 \le i < j \le n} E_{i,j}(\lambda_{i,j})$ is bounded as $O(1)$ before summing coordinate weights. In fact, multiplying upper unitriangular elementary matrices in lexicographic order can produce entries of total degree up to $n - 1$ in $\Lambda$: for $n = 3$, entry $(0, 2)$ equals $\lambda_{0,2} + \lambda_{0,1}\lambda_{1,2}$ and has total degree $2 = n - 1$, as verified by `Papers.lipics_itcs_2026_49.witness_elemProdLeft_n3_02` and `Papers.lipics_itcs_2026_49.witness_deg_M_mat_entry_n3` in `Papers/lipics_itcs_2026_49/Unitriangular.lean`. Applying a worst-case degree bound of $n - 1$ to all entries would inflate the weight-degree bound to $O(n d)$ instead of $O(d)$. To preserve the paper's sharp bound `isoWdegBound n m d` (matching $O(d^3 (n^3 + m^3))$), we construct the polynomial algebra automorphism `Papers.lipics_itcs_2026_49.unitriangularAlgEquiv` sending the standard coordinate matrix directly onto $M(\Lambda)$, recovering `lemma_41_isolation_poly` and `theorem_42_isolate_canonical_bideterminant` with the full strength of the source statement.
- **Boundary and characteristic hypotheses in Theorem 45 and Theorem 6**: In Theorem 45 (`theorem_45_abp_oracle_circuit`), we make explicit the standing requirement `1 ≤ r` needed for the $r \times r$ determinant matrix $A$ in Lemma 43 to have positive dimension. When the input ABP has depth `0` (computing `1`), or after homogenization has depth `0`, `abp_homogenized_matrix` supplies the explicit diagonal matrix `diag(1, …, 1, 1 + z)` with leading principal minors `< r` equal to `1`. In positive characteristic `p = ringChar F > 0`, `theorem_45_abp_oracle_circuit` proves exact computation of the $p^k$-th power for some `k ≤ Nat.log p d` with `p ^ k ≤ d`, from which `theorem_6_debordering_det` obtains exact computation of the `t × t` determinant whenever `ringChar F = 0 ∨ f.totalDegree < ringChar F`. Both characteristic branches are inhabited on non-degenerate $2 \times 2$ determinantal ideals (`n = m = r = 2`, `t = 1`) by the compiling joint witnesses `Papers.lipics_itcs_2026_49.witness_theorem_6_rat` (over `ℚ`) and `Papers.lipics_itcs_2026_49.witness_theorem_6_zmod` (over `ZMod 1000003`).
- **Scope within the LIPIcs ITCS 2026 paper**: The LIPIcs ITCS 2026 article develops the full proof of the determinantal closure theorem (`Theorem 6`, via Sections 2–3), while stating `Theorem 7` as an informal reference to an external Pfaffian analogue `[16]`. All determinantal definitions, intermediate algebraic and combinatorial lemmas, and main theorems of the source paper are formalized unconditionally under standard Lean axioms; `Conjecture 2`, `Remark 3`, `Theorem 4` (attributed background `[2, Theorem 1.1]`), `Question 5`, `Theorem 7` (external `[16]`), and `Remark 27` are background remarks/questions or external citations.

## Theorem and Definition Mapping

| Source Item | Formalized Declaration(s) | Module |
| :--- | :--- | :--- |
| Definition 1 (Approx. computation) | `ApproxComputes`, `OracleCircuit.ApproxComputes` (`approxComputes_map_C`, `witness_approxComputes_pole_cancellation`, `debordering_approx_determinantal`) | `OracleCircuit.lean`, `Main.lean` |
| Theorem 6 (Main det debordering) | `theorem_6_debordering_det`, `debordering_approx_determinantal`, `witness_theorem_6_rat`, `witness_theorem_6_zmod` | `Main.lean` |
| Definition 8 (Oracle circuit) | `OracleArithOp`, `OracleCircuit`, `OracleCircuit.computePoly`, `OracleCircuit.totalSize`, `OracleCircuit.nonInputSize` | `OracleCircuit.lean` |
| Definition 9 (Elementary matrix) | `elemMatrix`, `elemProdLeft`, `elemProdRight` | `Substitution.lean`, `StraighteningBasis.lean` |
| Definition 10 (Partition / Young diagram) | `YoungDiagram`, `sum_rowLen_eq_card` | `Basic.lean` |
| Definition 11 (Lexicographic order on partitions) | `partitionLexLe`, `partitionLexLt`, `rowLenCode` | `Basic.lean` |
| Definition 12 (Young tableau) | `Tableau` | `Basic.lean` |
| Definition 13 (Conjugate semistandard / entry sum) | `Tableau.IsConjSemistandard`, `Tableau.entrySum` | `Basic.lean` |
| Definition 14 (Canonical / anti-canonical tableau) | `canonicalTableau`, `antiCanonicalTableau`, `isConjSemistandard_canonicalTableau`, `isConjSemistandard_antiCanonicalTableau` | `Basic.lean` |
| Definition 15 (Bitableau & bideterminant) | `Bitableau`, `bideterminant`, `isHomogeneous_bideterminant` | `Basic.lean` |
| Lemma 16 (Monomial as bideterminant) | `lemma_16_monomial_eq_bideterminant` | `Basic.lean` |
| Definition 17 (Standard bitableau / bideterminant) | `Bitableau.IsStandard`, `StdBitableau` | `Basic.lean`, `StraighteningBasis.lean` |
| Theorem 18 (Straightening Law) | `theorem_18_straightening_law_int`, `theorem_18_straightening_law` | `Straightening.lean` |
| Corollary 19 (Standard bideterminants basis) | `corollary_19_standard_bideterminant_linearIndependent`, `standardBideterminantBasis`, `stdBideSpanAll_eq_top` | `StraighteningBasis.lean`, `Straightening.lean` |
| Proposition 20 (Bideterminant ideal span) | `proposition_20_determinantalIdeal_span`, `exists_stdBide_repr_of_mem_determinantalIdeal` | `StraighteningBasis.lean`, `IdealExpansion.lean` |
| Definition 21 (`ℕⁿ ⊕ ℕᵐ` multigrading) | `monomialMultidegree`, `IsMultihomogeneous`, `Tableau.content` | `Basic.lean` |
| Lemma 22 (Multihomogeneity of bideterminants) | `lemma_22_isMultihomogeneous_bideterminant` | `Basic.lean` |
| Lemma 23 (Klivans–Spielman isolation lemma) | `isolation_lemma_linear_forms`, `exists_unique_min_linearForm` | `Isolation.lean` |
| Corollary 24 (Monomial isolation) | `corollary_24_monomial_isolation`, `exists_monomialSubst_unique_min` | `Isolation.lean` |
| Definition 25 (Coefficient extraction) | `coeffPoly` | `OracleCircuit.lean` |
| Lemma 26 (Coefficient extraction by oracle circuit) | `lemma_26_coeff_extraction`, `lemma_26_coeff_extraction_topAdd` | `OracleCircuit.lean` |
| Definition 28 (Substitution operator) | `subOp`, `partialSub`, `subCount` | `Substitution.lean` |
| Lemma 29 (Injectivity of substitution operator) | `isConjSemistandard_subOp`, `subOp_injective` | `Substitution.lean` |
| Definition 30 (Lex order on pairs) | `pairLexLt`, `pairLexLe`, `orderedPairs` | `Substitution.lean` |
| Lemma 31 (Precondition for iterated substitution) | `lemma_31_iterSub_hyp` | `Substitution.lean` |
| Lemma 32 (Recovery from substitution counts) | `lemma_32_determined_by_hSeq` | `Substitution.lean` |
| Lemma 33 (Full iterated substitution equals anti-canonical) | `lemma_33_full_iterSub_eq_antiCanonical` | `Substitution.lean` |
| Lemma 34 (Action of `E_{i,j}(λ)` on bideterminants) | `lemma_34_elemMatrix_left`, `lemma_34_elemMatrix_right` | `Substitution.lean` |
| Lemma 35 (Left elementary matrix expansion) | `lemma_35_left_elem_expansion` | `IdealExpansion.lean` |
| Lemma 36 (Two-sided elementary matrix expansion) | `lemma_36_two_sided_elem_expansion` | `IdealExpansion.lean` |
| Corollary 37 (Canonical bideterminant expansion) | `corollary_37_canonical_expansion` | `IdealExpansion.lean` |
| Lemma 38 (Diagonal scaling of bideterminants) | `lemma_38_diag_bideterminant` | `Substitution.lean` |
| Lemma 39 (Weighted diagonal scaling) | `lemma_39_weightedDiag_bideterminant` | `Substitution.lean` |
| Lemma 40 (Lowest `v`-degree coefficient separation) | `lemma_40_lowest_v_degree` | `IsolateLowestDeg.lean` |
| Lemma 41 (Weighted isolation polynomial) | `lemma_41_isolation_poly`, `unitriangularAlgEquiv`, `witness_deg_M_mat_entry_n3` | `IsolateCanonical.lean`, `Unitriangular.lean` |
| Theorem 42 (Isolating canonical bideterminant `(K_σ \| K_σ)`) | `theorem_42_isolate_canonical_bideterminant` | `IsolateCanonical.lean` |
| Lemma 43 (ABP to determinant of affine matrix) | `LayeredABP.lemma_43_abp_to_det_matrix` | `ABP.lean` |
| Lemma 44 (Homogenization of layered ABP) | `LayeredABP.lemma_44_homogenize` | `ABP.lean` |
| Mahajan–Vinay ABP (used in Corollary 46) | `mahajanVinayABP`, `computePoly_mahajanVinayABP`, `numVertices_mahajanVinayABP_le` | `MahajanVinay.lean` |
| Theorem 45 (ABP oracle-circuit reduction) | `theorem_45_abp_oracle_circuit` | `Main.lean` |
| Corollary 46 (Determinant oracle-circuit reduction) | `corollary_46_det_oracle_circuit` | `Main.lean` |

## Module Structure

- `Papers/lipics_itcs_2026_49/Basic.lean` — Partitions, lexicographic order, conjugate semistandard tableaux, canonical/anti-canonical tableaux, bitableaux, bideterminants, Lemma 16, multigrading (Definition 21, Lemma 22).
- `Papers/lipics_itcs_2026_49/Isolation.lean` — Klivans–Spielman linear-form isolation (Lemma 23) and monomial substitution isolation (Corollary 24).
- `Papers/lipics_itcs_2026_49/ABP.lean` — Layered ABPs, homogenization (Lemma 44), and affine determinantal reduction (Lemma 43).
- `Papers/lipics_itcs_2026_49/OracleCircuit.lean` — Unbounded-fan-in algebraic `g`-oracle circuits (Definition 8), border approximation over `F(ε)` (`RatFunc F`, `LaurentSeries F`; Definition 1), depth-3 affine templates, and Lagrange coefficient extraction (Definition 25, Lemma 26).
- `Papers/lipics_itcs_2026_49/ClowSeq.lean` & `ClowSeqPerm.lean` — Combinatorial clow sequences and the Mahajan–Vinay determinant formula.
- `Papers/lipics_itcs_2026_49/MahajanVinay.lean` — Layered ABP of size `O(t^3)` computing the `t × t` generic determinant.
- `Papers/lipics_itcs_2026_49/LaplaceGarnir.lean`, `Straightening.lean`, `StraighteningBasis.lean` — Block Laplace expansions, Garnir relations, the Straightening Law (Theorem 18), basis theorem (Corollary 19), and determinantal ideal span (Proposition 20).
- `Papers/lipics_itcs_2026_49/Substitution.lean` & `Unitriangular.lean` — Substitution operators (Definitions 28, 30; Lemmas 29, 31–34, 38–39) and the upper-unitriangular polynomial automorphism `unitriangularAlgEquiv`.
- `Papers/lipics_itcs_2026_49/IdealExpansion.lean`, `IsolateLowestDeg.lean`, `IsolateCanonical.lean` — Elementary matrix expansions (Lemmas 35–36, Corollary 37), lowest `v`-degree isolation (Lemma 40), weighted isolation (Lemma 41), and canonical bideterminant extraction (Theorem 42).
- `Papers/lipics_itcs_2026_49/Main.lean` — Rectangular matrix padding, `theorem_45_abp_oracle_circuit`, `corollary_46_det_oracle_circuit`, `theorem_6_debordering_det`, `debordering_approx_determinantal`, and joint non-vacuity witnesses (`witness_theorem_6_rat`, `witness_theorem_6_zmod`).
