# Formalization of `arXiv:2607.01614`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

During formalization of C. L. Hu, Y. Q. Ji, and D. H. Liang, *On the Power Set of Quasinilpotent Operators in Banach Spaces* (`arXiv:2607.01614`, compiled file `PowerSet_BanachSpace.tex`), three local statement discrepancies were identified, formally refuted under standard Lean axioms, and repaired so that every downstream theorem and both main theorems (`Theorem A` and `Theorem B`) hold unconditionally.

### 1. Multiplier Bound in Terms of the Schauder Basis Constant (`Lemma 4.1`)

- **Location**: `PowerSet_BanachSpace.tex:976-981` (`arXiv:2607.01614`).
- **Source claim**: If $\{x_n\}_{n=0}^\infty$ is an unconditional basis of $X$ with Schauder basis constant $K = \sup_n \|P_n\|$, then $\|M_\xi x\| \le K \|\xi\|_\infty \|x\|$ for all $\xi \in \ell^\infty$ and $x \in X$.
- **Note**: Even when both the Schauder basis constant $\sup_n \|P_n\|$ and the unconditional projection constant $\sup_{|A| < \infty} \|P_A\|$ equal $1$, signed multipliers can double the norm.
- **Formal disproof (standard Lean axioms)**: `Papers.arxiv_2607_01614.lemma_unc_counterexample` (`Papers/arxiv-2607.01614/UnconditionalAndRightClosed.lean`) constructs the infinite-dimensional complex Banach space `TwoDimSkew × ℓ^2(ℕ, ℂ)` (`UncCounterexampleSpace`) with unconditional Schauder basis `uncCounterexampleBasis` having Schauder basis constant `1` and unconditional projection constant `1`, multiplier `ξ = (1, -1, 0, ...)`, and vector `x = ((1, -1), 0)` satisfying `‖ξ‖ = 1`, `‖x‖ = 1`, and `‖b.multiplier ξ x‖ = 2 > 1`.
- **Formal repair**: Replaced the Schauder constant $K$ by the unconditional projection bound (`unconditionalBasis_multiplier_norm_le`, factor $4K_{\mathrm{unc}}$; `unconditionalBasis_multiplier_norm_le_of_sign_bound`, factor $2K_{\mathrm{sign}}$; `unconditionalBasis_multiplier_norm_le_of_unimodular_bound`, factor $K_{\mathrm{unimod}}$) and constructed the constant-1 multiplier renorming `UnconditionalRenorm` (`exists_unconditional_renorm_constant_one` and `exists_section4_renorm`).

### 2. Spurious $\sqrt{r_j}$ Denominator in Vector Resolvent Lower Bound (`Lemma 4.5`)

- **Location**: `PowerSet_BanachSpace.tex:1125-1134, 1166` (`arXiv:2607.01614`).
- **Source claim**: For each $m \ge 0$ and all $j \ge 0$, $\|(|\lambda| - T)^{-1} e_j^{(m)}\|$ is bounded below by
  $$\frac{1}{c} \frac{(2m)! \sqrt{|\lambda|} |\lambda|^m}{\sqrt{r_j} (r_j^{m+1} + r_j^{m+1} \sqrt{|\lambda|})} \left(e^{\sqrt{r_j}/\sqrt{|\lambda|}} - \sum_{i=0}^{2m+1} \frac{\sqrt{r_j}^i}{i! \sqrt{|\lambda|}^i}\right).$$
- **Discrepancies**:
  1. When $r_j = 0$, the denominator vanishes; the estimate in `L1158-1177` requires $r_j > 0$ (and $k_T(e_j^{(m)}) \ge 0$ already holds automatically when $r_j = 0$).
  2. In `L1166`, dividing by $r_j^{m+1/2}$ drops a $\sqrt{r_j}$ factor in the numerator, leaving an extra $\sqrt{r_j}$ in the denominator (`\sqrt{r_j}(r_j^{m+1} + ...)` instead of `r_j^{m+1}(1 + \sqrt{|\lambda|})`). As $r_j \to 0^+$ with $|\lambda| = 1$, this literal lower bound diverges to $+\infty$ while $\|(1 - T)^{-1} e_j^{(m)}\| \le M \|(1 - T)^{-1}\| < \infty$.
- **Formal disproof (standard Lean axioms)**: `Papers.arxiv_2607_01614.lemma_normvector_counterexample` (`Papers/arxiv-2607.01614/ShiftOperator.lean`) exhibits `lp (fun _ : ℕ ↦ ℓ^2(ℕ, ℂ)) 2` with `r j = 4⁻¹ ^ j > 0` and `σ = Set.range (2⁻¹ ^ ·)`, showing that for $m = 0$, $\lambda = 1$, and every $c > 0$, there exists $j \in \mathbb{N}$ at which `‖resolvent T 1 (basisVec b 0 j)‖` is strictly smaller than the literal `(4.3)` expression.
- **Formal repair**: Removed the spurious $\sqrt{r_j}$ denominator and restricted to `0 < r j` in `re_lowerBoundFunctional_resolvent_basisVec_ge` and `norm_resolvent_basisVec_ge`.

### 3. Index Lower Bound $m > 0$ and Nonzero Vector Condition (`Proposition 4.9`)

- **Location**: `PowerSet_BanachSpace.tex:1289-1294` (`arXiv:2607.01614`).
- **Source claim**: For any $x \in X$, setting $l = \sup\{r_j : \exists m > 0,\ f_j^{(m)}(x) \neq 0\}$, one has $k_T(x) \le \sqrt{l}$.
- **Note**: Excluding $m = 0$ fails when $x$ has a nonzero component in the $0$-th block $\mathrm{ran}\, u_{0,0}$ with weight $r_j$ exceeding the weights appearing in blocks $m > 0$. (Additionally, the power index $k_T(x)$ requires $x \neq 0$.)
- **Formal disproof (standard Lean axioms)**: `Papers.arxiv_2607_01614.prop_subsetl_counterexample` (`Papers/arxiv-2607.01614/TheoremB.lean`) instantiates the full Section 4 setup on `lp (fun _ : ℕ ↦ ℓ^2(ℕ, ℂ)) 2` with $\sigma = \{0, 1\}$, $r_0 = 1$, $r_{n+1} = 0$, and $x = e_0^{(0)} + e_1^{(1)} \neq 0$: the $m > 0$ set is $\{0\}$ (nonempty) with $\sqrt{l} = 0$, whereas $k_T(x) = 1 > 0$.
- **Formal repair**: Extended the supremum to all $m \ge 0$ (`∃ j m : ℕ, coordFunctional b j m x ≠ 0 ∧ a = r j`) with hypothesis `x ≠ 0` in `powerIndex_le_sqrt_sup`, completing the proof of Proposition 4.11 and Theorem B for general matrix-unit bound $M = \sup_{j,k} \|u_{j,k}\|$.

## Source & Attribution

- **Title**: *On the Power Set of Quasinilpotent Operators in Banach Spaces*
- **Author(s)**: C. L. Hu, Y. Q. Ji, D. H. Liang
- **Copyright**: Copyright © 2026 C. L. Hu, Y. Q. Ji, D. H. Liang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.01614v1 (`arXiv:2607.01614v1`); arXiv math.FA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes in Lean 4 (`v4.36.0`) every compiled definition, construction, lemma, proposition, corollary, and theorem of *On the Power Set of Quasinilpotent Operators in Banach Spaces* (`PowerSet_BanachSpace.tex`, `arXiv:2607.01614`), verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms or megatheorems.

Three local statement discrepancies in Section 4 (`Lemma 4.1`, `Lemma 4.5`, and `Proposition 4.9`) are formally refuted and repaired cleanly without affecting any downstream claim; see [Formalization Notes](#formalization-notes). In addition, several Section 4 proofs are tightened where the informal preprint omits intermediate steps:

- `Proposition 4.7` (`powerIndex_basisVec`): the upper bound uses a complex-$\lambda$ lower bound on $\|( \lambda - T )^{-1}\|$ (`norm_resolvent_weightedShiftOp_ge_complex`) rather than comparing $\|( \lambda - T )^{-1}\|$ with $\|(|\lambda| - T)^{-1}\|$, and the lower bound restricts to the positive real ray $\lambda = t > 0$ (`t → 0⁺`).
- `Proposition 4.9` (`powerIndex_le_sqrt_sup`): proved for arbitrary matrix-unit bound $M = \sup_{j,k} \|u_{j,k}\| \ge 1$ via a truncated diagonal multiplier, rather than assuming an isometric shift ($M = 1$).
- `Proposition 4.10` (`sqrt_le_powerIndex_of_coordFunctional_ne_zero`): extracts the minimal index $m_0 = \min\{m : f_j^{(m)}(x) \neq 0\}$, rigorously computes the $(N+1)$-th Laurent coefficient by dominated convergence over $[0, 2\pi]$, and shows the $d = 0$ term dominates the $d \ge 1$ tail for large $N$.

## Module Map

| File | Contents | Lines |
|:--- |:--- | ---: |
| `Papers/arxiv-2607.01614.lean` | Root re-export module | 50 |
| `Papers/arxiv-2607.01614/Defs.lean` | Power index/set, hyperinvariant subspaces, right closure, matrix units | 1,406 |
| `Papers/arxiv-2607.01614/TheoremA.lean` | Lemma 2.1, nilpotent formula, Theorem A, `complexShear` witness | 899 |
| `Papers/arxiv-2607.01614/BasisMultiplicity.lean` | Carothers' Lemma, finite-index equivalences (Proposition 3.2, Proposition 3.3), Lemma 3.4, Lemma 3.9 | 1,060 |
| `Papers/arxiv-2607.01614/UnconditionalAndRightClosed.lean` | Disproof + repair of Lemma 4.1, `UnconditionalRenorm`, Lemma 4.2 | 996 |
| `Papers/arxiv-2607.01614/ClassicalSpaces.lean` | Proposition 3.5 (`ℓ^p`), `c₀`, `L^p[0, 1]`, and Proposition 3.8 (`C(𝕋)`) | 1,098 |
| `Papers/arxiv-2607.01614/ShiftOperator.lean` | `Section4Space`, `weightedShiftOp`, Lemma 4.3, (4.2), Lemma 4.5, Lemma 4.6 | 1,247 |
| `Papers/arxiv-2607.01614/TheoremB.lean` | Proposition 4.7, Proposition 4.8, Proposition 4.9 (disproof + repair), Proposition 4.10, Proposition 4.11, Theorem B, non-nilpotent `ℓ^2` witness | 1,474 |
| `## Formalization Notes` | Lean 4 counterexamples and amended statements for Section 4 discrepancies | — |

## Source Correspondence

| Source Reference | Lean Declaration(s) in `Papers.arxiv_2607_01614` |
|:--- |:--- |
| §1 Quasinilpotent op & power set (`L279–291`) | `IsQuasinilpotentOp`, `powerIndex`, `powerSet` |
| §1 Remarks (1)–(4) (`L292–308`) | `IsQuasinilpotentOp.{powerSet_subset_Icc, powerIndex_smul, powerSet_eq_image_sphere, powerSet_smul_op, powerSet_conj_equiv}` |
| Theorem 1.3 (`L313–320`) | `hyperinvSubspace`, `hyperinvSubspaceSubmodule`, `IsQuasinilpotentOp.{hyperinvSubspace_invariant, exists_nontrivial_hyperinvariant_of_two_closed}` |
| Definition 1.4 & indices (`L356–371`, `L562–564`) | `MatrixUnitSystem`, `HasUniformMultiplicityInfinity`, `HasUniformMultiplicityInfinityOfFiniteIndex`, `HasUniformMultiplicityInfinityOfInfiniteIndex` |
| Lemma 2.1 (`L388–390`) | `IsQuasinilpotentOp.isRightClosed_powerSet` |
| Nilpotent formula (`L393`, `[DY3, Ex. 6.1]`) | `isQuasinilpotentOp_of_pow_eq_zero`, `powerSet_of_pow_eq_zero`, `IsQuasinilpotentOp.{powerSet_of_nilpotent, one_mem_powerSet_of_nilpotent}` |
| Theorem A (`L351–353`, `L392–535`) | `IsQuasinilpotentOp.one_mem_powerSet`, `powerSet_complexShear`, `one_mem_powerSet_complexShear` |
| Carothers' Lemma & renorm (`L569–577`, `[CNL2005]`) | `schauderBasis_proj_uniform_bound`, `schauderBasis_norm_coord_le`, `SchauderBasisRenorm`, `exists_equiv_norm_basis_constant_one` |
| Proposition 3.2 (`L581–629`) | `hasUniformMultiplicityInfinityOfFiniteIndex_one_iff_nonempty_schauderBasis` |
| Proposition 3.3 (`L642–718`) | `not_hasUniformMultiplicityInfinityOfFiniteIndex_zero`, `hasUniformMultiplicityInfinityOfFiniteIndex_iff_one` |
| Lemma 3.4 (`L732–786`) | `hasUniformMultiplicityInfinityOfInfiniteIndex_lp`, `hasUniformMultiplicityInfinityOfInfiniteIndex_c0DirectSum` |
| Proposition 3.5 (`L790–820`) | `hasUniformMultiplicityInfinityOfInfiniteIndex_lp_nat` |
| $c_0$ Corollary (`L822–829`) | `hasUniformMultiplicityInfinityOfInfiniteIndex_c0` |
| $L^p[0,1]$ Proposition (`L831–865`) | `hasUniformMultiplicityInfinityOfInfiniteIndex_Lp_Icc` |
| Lemma 3.9 (`L873–930`) | `hasUniformMultiplicityInfinityOfInfiniteIndex_prod` |
| Proposition 3.8 (`L867–870`, `L931–969`) | `hasUniformMultiplicityInfinityOfInfiniteIndex_continuousMap_circle` |
| Lemma 4.1 (`L976–981`) & renorm (`L997`) | `lemma_unc_counterexample` (disproof), `unconditionalBasis_multiplier_norm_le*`, `UnconditionalRenorm`, `exists_unconditional_renorm_constant_one` |
| Lemma 4.2 (`L983–985`, `L990`) | `exists_seq_rightClosure_eq`, `exists_seq_rightClosure_eq_one_based`, `exists_seq_sqrt_rightClosure_eq` |
| Section 4 operator ((4.1), `L997–1002`) | `Section4Space`, `exists_section4_renorm`, `diagOpA0`, `weightedShiftOp` |
| Lemma 4.3 (`L1004–1039`) | `isQuasinilpotent_weightedShiftOp`, `isQuasinilpotentOp_weightedShiftOp` |
| Lemma 4.4 ((4.2), `L1041–1123`) | `norm_resolvent_weightedShiftOp_le` |
| Lemma 4.5 (`L1125–1134`) | `lemma_normvector_counterexample` (disproof), `re_lowerBoundFunctional_resolvent_basisVec_ge`, `norm_resolvent_basisVec_ge` |
| Lemma 4.6 (`L1191–1220`) | `norm_resolvent_weightedShiftOp_ge`, `norm_resolvent_weightedShiftOp_ge_complex` |
| Proposition 4.7 (`L1222–1276`) | `powerIndex_basisVec` |
| Proposition 4.8 (`L1278–1286`) | `subset_powerSet_weightedShiftOp` |
| Proposition 4.9 (`L1289–1326`) | `prop_subsetl_counterexample` (disproof), `powerIndex_le_sqrt_sup` (repaired `m ≥ 0`, `x ≠ 0`) |
| Proposition 4.10 (`L1328–1410`) | `sqrt_le_powerIndex_of_coordFunctional_ne_zero` |
| Proposition 4.11 (`L1412–1420`) | `powerSet_weightedShiftOp_subset` |
| Theorem B (`L374–377`, `L1422–1427`) | `theoremB_nat`, `theoremB`, `theoremB_lp_witness` |

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2607_01614'
lake exe axioms --module 'Papers.arxiv_2607_01614'
```
