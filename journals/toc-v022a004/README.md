# A Lower Bound for Polynomial Calculus with Extension Rule

> This formalization is of the published version of the paper (DOI `10.4086/toc.2026.v022a004`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Yaroslav Alekseev, *"A Lower Bound for Polynomial Calculus with Extension Rule"*, Theory of Computing, Vol. 22, Article 4 (2026), `doi:10.4086/toc.2026.v022a004`.

## Overview

The paper proves exponential size lower bounds for Extended Polynomial Calculus with the square root rule ($\mathrm{Ext\text{-}PC}_{\mathbb{Q}}^{\sqrt{\phantom{x}}}$) and for the linear resolution system $\mathrm{Res\text{-}Lin}$ over $\mathbb{Q}$ and $\mathbb{Z}$ on the Binary Value Principle $\mathrm{BVP}_n$:
$$1 + x_0 + 2 x_1 + \dots + 2^{n-1} x_{n-1} = 0, \qquad x_i^2 - x_i = 0 \quad (0 \le i < n).$$
It also establishes a polynomial-size simulation of $\mathrm{Res\text{-}Lin}$ in $\Sigma\Pi\Sigma\text{-PC}_{\mathbb{Q}}^{\sqrt{\phantom{x}}}$, a square-root-free polynomial-size simulation of Unary $\mathrm{Res\text{-}Lin}_{\mathbb{Z}}$ in $\Sigma\Pi\Sigma\text{-PC}_{\mathbb{Q}}$, and an exponential separation showing that square-root-free $\mathrm{Ext\text{-}PC}_{\mathbb{Q}}$ cannot polynomially simulate the square root rule.

## Modules

- `Papers/toc_v022a004.lean`: top-level module re-exporting all submodules.
- `Papers/toc_v022a004/Defs.lean`: bit-size measures, `PC`, `PC√`, `Ext-PC`, `Ext-PC√`, `ΣΠΣ-PC`, `ΣΠΣ-PC√`, `BVP_n`, and `Res-Lin` definitions, soundness, and compatibility with `Cslib.Logic.PL.PC.IsProof`, `Cslib.Logic.PL.Algebraic.boolAxioms`, and `Cslib.Logic.PL.Algebraic.subsetSumPoly`.
- `Papers/toc_v022a004/IntegerLowerBound.lean`: Claim 3.3, Chebyshev primorial bit lower bound, Theorem 3.2 (`Ω(2^n)` lower bound for `Ext-PC_ℤ^√`), and Claim 4.13.
- `Papers/toc_v022a004/CramerNormalization.lean`: polynomial denominator products and `2 × 2` Cramer scalar normalization for `MvPolynomial V ℚ` and `LinearEq n ℚ`.
- `Papers/toc_v022a004/RationalReduction.lean`: Claim 3.6, Theorem 3.4 (rational-to-integer translation), Theorem 3.5 (both line-only `Ω(2^(n/2))` and explicit-scalar `Ω(2^n)` lower bounds), Theorem 1.1, unnormalized-scalar witness, and Theorem 4.12.
- `Papers/toc_v022a004/ResLinSimulation.lean`: Theorem 4.7 (`Res-Lin_ℚ` and `Res-Lin_ℤ` simulation in `PC_ℚ^√`), Corollary 4.8 (`ΣΠΣ-PC_ℚ^√` refutation simulation), Corollary 1.2 (`Res-Lin_ℚ` lower bound), and Theorem 4.9 (`Res-Lin_ℤ` lower bound).
- `Papers/toc_v022a004/AffineSumRange.lean`: Lemma 4.11 (counterexample to the printed `+ k` sign and corrected `- k` 2D dynamic programming proof).
- `Papers/toc_v022a004/UnaryResLinSimulation.lean`: Theorem 4.10 (`ΣΠΣ-PC_ℚ` simulation of Unary `Res-Lin_ℤ`).
- `Papers/toc_v022a004/NonVacuity.lean`: concrete non-degenerate (`n = 2`, `m = 2`) witnesses for every main theorem.

## Theorem Correspondence

| Paper Item | Source Location | Lean Declaration (`Papers.toc_v022a004.*`) | Scope | Axioms | Witness | Notes |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Defs 2.1–2.8 | `paper.md:107-214` | `intBinSize`, `intUnarySize`, `ratSize`, `IsPCDerivation`, `ExtSystem`, `IsExtPCDerivation`, `IsSigmaPiSigmaPCDerivation` | Exact | Standard | `NonVacuity.lean` | Acyclic extensions typed via `Fin j.val` |
| Remark 2.7 | `paper.md:191-193` | `IsExtPCRefutation.not_exists_common_zero` | Exact | Standard | `witness_extPCSqrt_bvp2_int` | Soundness over any integral domain |
| Def 3.1 | `paper.md:218-221` | `bvpPoly`, `bvpSystem`, `bvpSystem_unsat_int` | Exact | Standard | `bvpPoly_eq_neg_subsetSumPoly` | Linked to `Cslib.Logic.PL.Algebraic.subsetSumPoly` |
| Claim 3.3 | `paper.md:232-265` | `claim_3_3_dvd_prime`, `claim_3_3_dvd_natAbs` | Exact | Standard | `witness_extPCSqrt_bvp2_int` | Every prime `p < 2^n` divides `M` |
| Theorem 3.2 | `paper.md:229-277` | `theorem_3_2_extPCSqrt_int_lower_bound` | Exact | Standard | `witness_extPCSqrt_bvp2_int` | `Ω(2^n)` via Mathlib Chebyshev `θ`/`ψ` |
| Claim 3.6 | `paper.md:303-310` | `claim_3_6_rescale_extensions` | Exact | Standard | `witness_extPCSqrt_bvp2_rat` | Both `w = true` and `w = false` |
| Theorem 3.4 | `paper.md:281-351` | `theorem_3_4_rat_to_int` | Exact | Standard | `witness_extPCSqrt_bvp2_rat` | Unused extension pruning + per-line clearing |
| Theorem 3.5 | `paper.md:288-300` | `theorem_3_5_extPCSqrt_rat_lower_bound`, `theorem_3_5_extPCSqrt_rat_fullSize_lower_bound` | Exact | Standard | `witness_extPCSqrt_bvp2_rat` | `Ω(2^(n/2))` line-only; `Ω(2^n)` explicit-scalar |
| Theorem 1.1 | `paper.md:62-63` | `theorem_1_1_bvp_lower_bound` | Exact | Standard | `witness_extPCSqrt_bvp2_rat` | `2^Ω(n)` for `Ext-PC_ℚ^√` on `BVP_n` |
| Defs 4.1–4.6 | `paper.md:505-568` | `LinearEq`, `LinearDisj`, `IsResLinProof`, `IsResLinRefutation`, `clauseProd` | Exact | Standard | `witness_resLin_bvp2_int` | Includes `IsResLinProof.satisfies` soundness |
| Theorem 4.7 | `paper.md:571-659` | `theorem_4_7_resLin_rat_to_pcSqrt`, `theorem_4_7_resLin_int_to_pcSqrt` | Exact | Standard | `witness_resLin_bvp2_rat` | `O((S + 1)^3)` via Cramer normalization |
| Corollary 4.8 | `paper.md:661-668` | `corollary_4_8_resLin_rat_refutation_to_sigmaPiSigmaPCSqrt`, `corollary_4_8_resLin_int_refutation_to_sigmaPiSigmaPCSqrt` | Exact | Standard | `witness_resLin_bvp2_rat` | `ΣΠΣ-PC_ℚ^√` refutation simulation |
| Corollary 1.2 | `paper.md:72-73` | `corollary_1_2_resLin_rat_bvp_lower_bound` | Exact | Standard | `witness_resLin_bvp2_rat` | `Ω(2^(n/6)) = 2^Ω(n)` for `Res-Lin_ℚ` |
| Theorem 4.9 | `paper.md:672-673` | `theorem_4_9_resLin_int_bvp_lower_bound` | Exact | Standard | `witness_resLin_bvp2_int` | `Ω(2^(n/6)) = 2^Ω(n)` for `Res-Lin_ℤ` |
| Lemma 4.11 | `paper.md:681-703` | `lemma_4_11_literal_plus_false`, `lemma_4_11_affine_sum_range` | Repaired | Standard | `lemma_4_11_literal_plus_false` | See Formalization Notes (`- k` vs printed `+ k`) |
| Theorem 4.10 | `paper.md:679-793` | `theorem_4_10_unaryResLin_to_sigmaPiSigmaPC` | Exact | Standard | `witness_resLin_bvp2_int` | `O((U + 2)^5)` in square-root-free `ΣΠΣ-PC_ℚ` |
| Claim 4.13 | `paper.md:813-843` | `claim_4_13_dvd_range`, `claim_4_13_dvd_prime` | Exact | Standard | `witness_extPC_bvp2Sq_int` | Every `1 ≤ d ≤ 2^n` divides `M` |
| Theorem 4.12 | `paper.md:799-816` | `theorem_4_12_no_sqrt_simulation` | Exact | Standard | `witness_extPC_bvp2Sq_rat` | `Ω(2^(n/2)) = 2^Ω(n)` without `√` |

## Formalization Notes

1. **Sign in Lemma 4.11 (`paper.md:694`, `toc-v022a004`):**
   In the printed statement of Lemma 4.11 (`paper.md:694`), the sum extension variables are written with `+ k` signs (`z_k = f(x) + g(x) + k` for `k = 0, ..., a + b`) rather than `- k` (`z_k = f(x) + g(x) - k`). With literal `+ k`, taking `a = 1`, `b = 1`, `f(x) = x_0`, `g(x) = x_1` at the Boolean assignment `x_0 = x_1 = 1` satisfies `u_0 u_1 = 0`, `v_0 v_1 = 0`, and all extension and Boolean axioms while `z_0 z_1 z_2 = 24 ≠ 0`. We commit a compiling soundness witness under standard Lean axioms (`Papers.toc_v022a004.lemma_4_11_literal_plus_false`) showing `z_0 z_1 z_2` is underivable under the literal `+ k` equations, and we prove the intended `- k` statement (`Papers.toc_v022a004.lemma_4_11_affine_sum_range`) in square-root-free `ΣΠΣ-PC_ℚ` via a 2D dynamic programming recurrence on `P(r, s) = (∏_{i < r} u_i)(∏_{j < s} v_j)(∏_{k = r + s}^{a + b} z_k)` and use it to prove Theorem 4.10.

2. **Base-case affine form and Boolean axioms in Theorem 4.10 (`paper.md:679, 742`):**
   The statement of Theorem 4.10 (`paper.md:679`) omits the Boolean axioms `{x_i^2 - x_i}` from the displayed premise list, though the proof immediately invokes them (`paper.md:706, 738, 750`); we include `boolAxioms (Fin n) ℚ` explicitly as in Corollary 4.8. Likewise, `paper.md:742` writes `g(x) = |a_{j0}|` where `-a_{j0} + |a_{j0}|` is needed to form the partial sum `a_{j1} x_1 - a_{j0} + M_1`. Starting the induction at `i = 0` (`prefixM L 0 = |a_0|`, `prefixAffineForm L 0 = -a_0 + |a_0|`) handles all `n ≥ 0` uniformly and eliminates factors `z_k` (`k ≠ M_n`) iteratively in three-monomial steps without expanding the degree-`(2 M_n + 1)` univariate polynomial `h(y)`.

3. **Linear-combination scalars and bit size in Theorems 3.5, 4.7, and 4.12 (`paper.md:149, 292`):**
   Under the literal line-only bit size `ratProofSize ls = ∑ Size(R_l)` (Definitions 2.3 and 2.6), an unnormalized valid linear-combination step `0 = (1/P) X_0 + (-1/P) X_0` can introduce arbitrarily large scalar denominators `P` while keeping `ratProofSize ls ≤ 7` (`Papers.toc_v022a004.unnormalized_linear_scalar_unbounded_den`). Applying `2 × 2` Cramer normalization (`Papers.toc_v022a004.exists_bounded_poly_linear_comb`, `exists_normalized_pcDerivation`) replaces every linear-combination pair by one whose denominators are bounded by `2 ^ (3 S + 1)`, proving the unconditional `2^Ω(n)` (`Ω(2^(n/2))`) lower bound for literal line-only size (`theorem_3_5_extPCSqrt_rat_lower_bound`, `theorem_1_1_bvp_lower_bound`, `theorem_4_12_no_sqrt_simulation`) as well as the sharp `Ω(2^n)` bound when scalar bit sizes are counted (`theorem_3_5_extPCSqrt_rat_fullSize_lower_bound`). The analogous `2 × 2` Cramer normalization for `LinearEq n ℚ` (`exists_bounded_linearEq_comb`) makes Theorem 4.7 unconditional over both `ℚ` and `ℤ`.

## Source & Attribution

- **Title**: *A Lower Bound for Polynomial Calculus with Extension Rule*
- **Author(s)**: Yaroslav Alekseev
- **Copyright**: Copyright © Yaroslav Alekseev (retained under CC BY 3.0).
- **Source**: `toc-v022a004`; DOI: https://doi.org/10.4086/toc.2026.v022a004; Theory of Computing
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
