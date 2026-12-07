# Formalization of *An Identity for Catalan Numbers via Restricted Dyck Paths* (`arXiv:2605.03567`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *An Identity for Catalan Numbers via Restricted Dyck Paths*
- **Author(s)**: Antonio Bernini, Stefano Bilotta, Elisa Pergola
- **Copyright**: Copyright © 2026 Antonio Bernini, Stefano Bilotta, Elisa Pergola (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.03567 (`arXiv:2605.03567v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all mathematical definitions, constructions, functional equations, linear-system proofs, and combinatorial identities in Antonio Bernini, Stefano Bilotta, and Elisa Pergola, *An Identity for Catalan Numbers via Restricted Dyck Paths* (`arXiv:2605.03567`), in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

All definitions and theorems build directly on Mathlib's canonical `DyckWord`, `DyckStep`, `catalan`, `Polynomial`, `MvPolynomial`, `PowerSeries`, and `Matrix` types inside `namespace Papers.arxiv_2605_03567`.

## Module Structure

- `Papers/arxiv_2605_03567.lean`: Root export module re-exporting all submodules below.
- `Papers/arxiv_2605_03567/RestrictedDyck.lean`: Section 2 definitions of prefix height, path height, peaks, valleys, consecutive valleys at fixed height, the restricted class $\mathcal{D}_n^{(h,k)}$ (`RestrictedDyck`), its cardinality $D_n^{(h,k)}$ (`restrictedDyckCount`), initial up-run and leading high-valley counts, and the small-semilength Catalan equality $D_n^{(h,k)} = C_n$ for $n \le h, k \ge 2$ (`main.tex:1020`).
- `Papers/arxiv_2605_03567/EcoGeneration.lean`: Section 3 `UD`-insertion (`insertUD`), leftmost-peak removal (`removeFirstPeak`), active sites (`activeSiteBound`), and the ECO operator $\theta$ (`ecoChildren`), proved disjoint (Property 1) and exhaustive (Property 2, `existsUnique_ecoParent`).
- `Papers/arxiv_2605_03567/SuccessionRules.lean`: Section 3 succession rules $\Omega_{h,k}$ (Eq. `\label{rule_hk}`, $h \ge 4, k \ge 3$) and $\Omega_{h,2}$ (Eq. `\label{rule_h2}`, $h \ge 3$), label assignment (`ecoLabel`, `ecoLabelTwo`), and exact label-count recurrences (`labelCount_num_succ`, `labelCount_high_succ`).
- `Papers/arxiv_2605_03567/PolynomialSystem.lean`: Section 4.1 Chebyshev/Fibonacci polynomials $P_m(x)$ (`fibPoly`), polynomials $S^{(r,k)}(x)$ (`sPoly`) and Eq. (`sFormulaPoly`), the $h \times h$ almost-tridiagonal matrix $A$ (`ecoMatrix`), uniqueness of solutions to $A\mathbf{F} = \mathbf{b}$ in $\mathbb{Z}\llbracket X \rrbracket$ (`ecoMatrix_mulVec_injective`), direct proof that the candidate numerator vector satisfies $A \cdot \text{candidateNum} = S^{(h,k)} \cdot \mathbf{b}$ (`ecoMatrix_mulVec_candidateNum`), and Section 5 polynomial reindexing identities (`firstRhsSum_eq_secMemberBis`, `fullRhs_eq_repaired`).
- `Papers/arxiv_2605_03567/GeneratingFunction.lean`: Section 4 $k$-variate generating functions $f, F_i, T_s$ in $(\mathbb{Z}[y, y_0, \dots, y_{k-3}])\llbracket X \rrbracket$, Eq., all multivariate functional equations (`main.tex:281–367`), univariate specialization to $\mathbb{Z}\llbracket X \rrbracket$ and $\mathbb{Q}\llbracket X \rrbracket$, systems and, and the closed-form solution Eq..
- `Papers/arxiv_2605_03567/CatalanIdentity.lean`: Section 5 generating function $D^{(h,k)}(x)$ (`main.tex:906–915`), repaired full-degree coefficient identity (`sPoly_mul_dyckSeries_coeff_eq_repaired`) with discrepancy witnesses at $(h, k) = (4, 3)$, Eqs.,,, the main Catalan identity (`main.tex:1040`, both integer-floor and rational-ceiling forms `catalan_identity` and `catalan_identity_of_ceil`), and concrete non-vacuity witnesses (`restrictedDyck_nonvacuity_witness`, `catalan_identity_example_6_4`).

## Source-to-Lean Correspondence

| Paper Reference (`main.tex`) | Description | Lean Declaration(s) (`Papers.arxiv_2605_03567.*`) |
| :--- | :--- | :--- |
| §2 (`\label{Prelim}`, L83–97) | Height, peaks, valleys, $\mathcal{D}_n^{(h,k)}$, $D_n^{(h,k)}$ | `heightAt`, `height`, `IsPeakAt`, `IsValleyAt`, `HasConsecValleysAt`, `IsRestrictedDyck`, `RestrictedDyck`, `restrictedDyckCount` |
| §3 (`\label{rule_h2}`, L103–111) | Succession rule $\Omega_{h,2}$ ($h \ge 3, k = 2$) | `ecoLabelTwo`, `omegaTwoMult`, `successionRule_omega_h2` |
| §3 (L133–202) | ECO operator $\theta$, Properties 1 & 2 | `insertUD`, `removeFirstPeak`, `activeSiteBound`, `isRestrictedDyck_insertUD_active`, `ecoChildren`, `ecoChildren_disjoint`, `existsUnique_ecoParent` |
| §3 (`\label{rule_hk}`, L209–223) | Succession rule $\Omega_{h,k}$ ($h \ge 4, k \ge 3$) | `EcoLabel`, `ecoLabel`, `labelProduction`, `activeSiteBound_eq_labelProduction`, `omegaMult`, `successionRule_omega_hk` |
| §4 (`\label{genFunk-var}`, L235–276) | $k$-variate generating function $f = \sum F_i + \sum T_s$ | `mvFSeries`, `mvTSeries`, `mvTotalSeries`, `mvTotalSeries_eq_sum` |
| §4 (L281–367) | Multivariate functional equations for $F_1,\dots,F_h, T_0,\dots,T_{k-3}$ | `mvFSeries_zero`, `mvFSeries_eq_of_pos`, `mvTSeries_zero_eq`, `mvTSeries_succ_eq` |
| §4 (`\label{F_hk}`, L392–402, 439–441) | Univariate system and $D^{(h,k)}(x)$ decomposition | `fSeries`, `tSeries`, `dyckSeries`, `tSeries_eq_X_pow_mul_fSeries_last`, `fSeries_zero`, `fSeries_eq_of_pos`, `fSeries_one_eq_X_mul_dyckSeries`, `dyckSeries_eq_sum_fSeries` |
| §4 (`\label{F2_hk}`, L404–432) | Matrix system $A\mathbf{F} = \mathbf{b}$ and uniqueness | `ecoMatrix`, `ecoRhs`, `ecoMatrix_mulVec_apply`, `ecoMatrix_mulVec_fSeries`, `ecoMatrix_mulVec_injective` |
| §4 (`\label{S}`, L452–470) | Polynomials $S^{(r,k)}(x)$ (see Formalization Notes for $r=2$) | `sFormulaPoly`, `sPoly`, `sFormulaPoly_two_ne_sPoly_two`, `isUnit_sPoly_toPowerSeries` |
| §4–4.1 (`\label{candidate}`, L445–450, 472–899) | Proof of $A\mathbf{F} = \mathbf{b}$ solution (incl. `\label{EXPR}`) | `candidateNum`, `ecoMatrix_mulVec_candidateNum`, `sPoly_mul_fSeries_eq_candidateNum`, `fSeries_rat_eq_candidate` |
| §5 (L906–915) | Generating function $D^{(h,k)}(x)$ and $S^{(h,k)}(x) D^{(h,k)}(x)$ | `sPoly_mul_dyckSeries_eq_rhs`, `dyckSeries_rat_eq`, `sPoly_mul_dyckSeries_eq_prev` |
| §5 (`\label{secondMember}`–`\label{secMemberBis}`, L953–989) | Parity simplification (L961) and reindexing of first RHS sum | `sign_exponent_parity`, `secMemberBisPoly`, `firstRhsSum_eq_secMemberBis` |
| §5 (`\label{PIPPO}`, L920–927, 994–1008) | Full-degree coefficient identity (repaired in $O(x^k)$; see Formalization Notes) | `fullRhs_eq_repaired`, `sPoly_mul_dyckSeries_coeff_eq_repaired`, `pippo_literal_lhs_ne_true_at_4_3`, `pippo2_literal_lhs_ne_rhs_at_4_3` |
| §5 (`\label{RELAZIONE}`, L1013–1017) | Coefficient identity for $n < h < k$ | `relazione_eq` |
| §5 (L1020) | $D_n^{(h,k)} = C_n$ for $n \le h$ and $k \ge 2$ | `isRestrictedDyck_of_semilength_le`, `restrictedDyckCount_eq_catalan` |
| §5 (`\label{RELAZIONE2}`, L1022–1026) | Catalan-number coefficient identity for $n < h$ | `relazione2_eq` |
| §5 (`\label{RELAZIONE3}`, L1034–1037) | Alternating vanishing relation for $\lceil(h+1)/2\rceil \le n < h$ | `relazione3_eq` |
| §5 (L1040) | Main Catalan identity $C_n = \sum_{j=1}^{\lfloor(h+1)/2\rfloor} (-1)^{j+1} \binom{h+1-j}{j} C_{n-j}$ | `catalan_identity`, `catalan_identity_of_ceil` |

## Formalization Notes

During formalization of `arXiv:2605.03567` (`main.tex`), two localized formula discrepancies were identified in intermediate displays, both cleanly repairable without affecting any downstream theorem or the main Catalan identity (`main.tex:1040`):

1. **Base case $r = 2$ of Eq. (`\label{S}`, `main.tex:460–470`) vs. `main.tex:454`**:
   Line 454 explicitly states $S^{(2,k)}(x) = 2x - x^k - 1$, which is the polynomial required by the last rows of $A\mathbf{F} = \mathbf{b}$ (Section 4.1). Evaluating the closed-form sum Eq. (`\label{S}`, `main.tex:460–470`) at $h = 2$, however, produces $2x - x^{k+1} - 1$. The theorem `Papers.arxiv_2605_03567.sFormulaPoly_two_ne_sPoly_two` proves `sFormulaPoly 2 k ≠ sPoly 2 k` for all $k : \mathbb{N}$ under standard Lean axioms. In the formalization, `sPoly r k` uses the explicit base case $2x - x^k - 1$ at $r = 2$ (matching `main.tex:454`) and Eq. for all $r \ne 2$, under which `ecoMatrix_mulVec_candidateNum` and Eq. hold for all $h \ge 4$ and $k \ge 3$.

2. **Higher-order $O(x^k)$ terms in Eqs. (`\label{PIPPO}`, `main.tex:920–927`) and (`\label{PIPPO2}`, `main.tex:946,994,1000–1008`)**:
   - On the left-hand side of `\label{PIPPO}` (`main.tex:921`) and `\label{PIPPO2}` (`main.tex:946,1003`), the $x^{k+j}$ sum is printed with binomial coefficient $\binom{h - j + 1}{j - 1}$ instead of $\binom{h - j - 1}{j - 1}$ from Eq. (`\label{S}`, `main.tex:468`).
   - On the right-hand side of `\label{PIPPO}` (`main.tex:926`), Eq. is substituted uniformly at $\ell = h - 1$ ($r = 2$) instead of $S^{(2,k)}(x) = 2x - x^k - 1$; using the true $S^{(2,k)}(x)$ yields an $x^{h+k-2}$ term that cancels $+x^h \cdot x^{k-2} (-1)^{\binom{h \bmod 2 + h + 3}{2}}$ identically (and the $n = h$ term of the first sum cancels $-x^h (-1)^{\binom{h \bmod 2 + h + 3}{2}}$).
   - In the reindexed second sum (`main.tex:994,1007`), the summation range is printed as $1 \le n \le h - 1$ with lower limit $t = n$, whereas the exact reindexing of $\ell = n + 1 - t, j = t$ for $1 \le \ell \le h - 2$ and $1 \le j \le \lfloor (h + 1 - \ell)/2 \rfloor$ gives $1 \le n \le h - 2$ with $\max(1, n + 3 - h) \le t \le \min(n, h - n)$.

   Under the standing hypotheses $h \ge 4, k \ge 3$ at $(h, k) = (4, 3)$, `Papers.arxiv_2605_03567.pippo_literal_lhs_ne_true_at_4_3` proves that the literal LHS coefficient of `\label{PIPPO}` disagrees with the true coefficient of $x^5$ in $S^{(4,3)}(x) D^{(4,3)}(x)$, and `Papers.arxiv_2605_03567.pippo2_literal_lhs_ne_rhs_at_4_3` proves that the literal LHS and literal RHS of `\label{PIPPO2}` disagree at degree $n = 6$ ($-2 \ne 0$). The sharp repaired identity holding for all $h \ge 4$, $k \ge 3$, and $n \in \mathbb{N}$ is proved in `Papers.arxiv_2605_03567.fullRhs_eq_repaired` and `Papers.arxiv_2605_03567.sPoly_mul_dyckSeries_coeff_eq_repaired`.

Because every discrepancy in `\label{PIPPO}` and `\label{PIPPO2}` occurs strictly at degrees $\ge k + 1$, extracting coefficients of $x^n$ for $n < h < k$ is completely unaffected: Eqs.,,, and the main Catalan identity (`main.tex:1040`) are proved unconditionally in `CatalanIdentity.lean` (including the direct $h = 3, n = 2$ boundary case in `relazione3_eq` and `catalan_identity`). Minor typographical slips in unreferenced intermediate displays (`main.tex:335` $+ y^{h-1}$ for $y^{h-1} \cdot \dots$, `main.tex:506` $-x^{k+1}$ vs. `main.tex:455` $+x^{k+1}$, `main.tex:555` $S^{(2,k)}$ vs. `main.tex:559` $S^{(1,k)}$, and superscripts $C_{n-j}^{(h,k)}$ in `main.tex:1023,1035` denoting Catalan numbers $C_{n-j}$) are similarly benign.
