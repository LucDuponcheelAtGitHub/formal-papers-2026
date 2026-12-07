# VP, VNP and Algebraic Branching Programs over Min-Plus Semirings (`lipics-icalp-2026-132`)

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.ICALP.2026.132`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of **VP, VNP and Algebraic Branching Programs over Min-Plus Semirings** under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), inside `namespace Papers.lipics_icalp_2026_132`.

## Source & Attribution

- **Title**: *VP, VNP and Algebraic Branching Programs over Min-Plus Semirings*
- **Author(s)**: Balagopal Komarath, Harshil Mittal, Jayalal Sarma
- **Copyright**: Copyright © Balagopal Komarath, Harshil Mittal, and Jayalal Sarma (retained under CC BY 4.0).
- **Source**: `lipics-icalp-2026-132`; DOI: https://doi.org/10.4230/LIPIcs.ICALP.2026.132; LIPIcs ICALP 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Framework

Unlike fields, polynomials over the min-plus semirings $\mathrm{R} = (\mathbb{R} \cup \{\infty\}, \min, +)$ (`MinPlusReal`) and $\mathrm{R}^+ = (\mathbb{R}_{\ge 0} \cup \{\infty\}, \min, +)$ (`MinPlusNNReal`) are governed by **functional** equivalence (`PolyFunEq` / `ComputesPolyFun`) rather than coefficient-wise formal equality, because tropical identities such as absorption ($x \oplus (x \otimes y) = x$ over $\mathrm{R}^+$) and idempotent power collapse ($(a \oplus b)^\ell = a^\ell \oplus b^\ell$ over both $\mathrm{R}$ and $\mathrm{R}^+$) hold identically as functions.

Key formalized carriers and complexity classes in `Papers/lipics_icalp_2026_132/Basic.lean`:
- **Semirings**: `MinPlusReal := MinTropical (WithTop ℝ)` and `MinPlusNNReal := MinTropical (WithTop NNReal)`, with embeddings `ofReal`, `ofNNReal`, and `nnrealToRealHom`.
- **Functional Valiant classes**:
  - `VPFun K`: $p$-families of multivariate polynomials functionally computed by polynomial-size arithmetic circuits over `K`.
  - `VNPComp K r`: `VNP^{[r(n)]}_K` — hypercube sums $\bigoplus_{y \in \{\infty, 0\}^{q(n)}} g_n(X, y, \bar{y})$ over `g ∈ VPFun K` where at most `r n` hypercube bits are allowed to be complemented.
  - `VNPFull K`: full `VNP_K` (`r n = q n`).
- **Branching programs & alternating formulas**:
  - `WeakestABP K n w`: layered width-`w` algebraic branching programs with edge labels `.const c` or `.var i` (`WeakestLabel`).
  - `GeneralABP K n w`: width-`w` ABPs with affine linear-form edge labels (`GeneralLabel`, yielding `VNBP2 K` and `VNBP1Gen K`).
  - `AltFormula K n`: depth-`2p` alternating $\bigoplus \otimes \cdots \bigoplus \otimes$ formulas with arbitrary-arity sums/products (`IsAltLevel`).

### Upstream `Cslib` & `CslibFrontier` Reuse

- `Cslib.Foundations.Data.Nat.PolynomialBound` and `CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure` (`PolynomiallyBounded` and closure lemmas).
- `CslibFrontier.Computability.Circuit.Formula` (`Formula`, `Formula.size`, `Formula.leafSize`, `Formula.depth`, `Formula.eval`, `Formula.map_eval`).
- `CslibFrontier.Computability.Circuit.DAG` (`Circuit`, `Circuit.size`, `Circuit.eval`, `Circuit.mapInputs`).
- `CslibFrontier.Computability.Circuit.Arithmetic.{Signature, VP}` (`arithSignature`, `arithInterpretation`, `arithInterpretationWith`, `PolynomialFamily`, `PolynomialFamily.IsPFamily`, `VP`).

## Result Mapping

| Source section / claim | Formalized Lean declaration(s) | Module |
| :--- | :--- | :--- |
| §2 Absorption & power identities; monotonicity | `minPlusNNReal_add_mul_self`, `absorption_nnreal`, `minTropical_sum_pow`, `sum_pow_eq_sum_pow`, `circuit_eval_mono` | `Basic.lean` |
| §3.2 / **Theorem 1** (Log-complement dichotomy over $\mathrm{R}, \mathrm{R}^+$) | `thm1_collapse_real`, `thm1_collapse_nnreal`, `thm1_separation_real`, `thm1_separation_nnreal`, `vnpComp_zero_eq_vpFun`, `vnpComp_eq_vpFun_of_log_bound` | `Dichotomy.lean`, `RectLowerBound.lean` |
| §3.2 / **Remark 7** ($o(n)$ vs $\Omega(n)$ exponential separation) | `remark7_linear_exp_separation_real`, `remark7_linear_exp_separation_nnreal`, `remark7_sublinear_no_exp_separation_real`, `remark7_sublinear_no_exp_separation_nnreal` | `Dichotomy.lean` |
| §3.2 Permanent upper & lower bounds | `permFamily_mem_vnpComp`, `permFamily_mem_vnpFull`, `permFamily_not_mem_vpFun_real`, `permFamily_not_mem_vpFun_nnreal` | `PermUpperLower.lean` |
| §3.3 $\mathrm{VNP}_{\mathrm{R}(\text{or }\mathrm{R}^+)} = \mathrm{VNBP}_{2}$ normal form | `vnpFull_eq_vnbp2_real`, `vnpFull_eq_vnbp2_nnreal` (via `DegreeTruncation`, `Homogenization`, `MDHypercube`) | `CircuitToABP.lean` |
| §3.4 $\mathrm{VNP}_{\mathrm{R}^+} = \mathrm{VNBP}_{1}^{\mathrm{g}}$ normal form | `vnpFull_eq_vnbp1Gen_nnreal` | `CircuitToABP.lean` |
| §3.5 Hamiltonian Cycle in $\mathrm{VNP}$ & Grochow non-projection | `hcFamily_mem_vnpComp`, `hcFamily_mem_vnpFull`, `not_isFunPProjection_hcFamily_permFamily_nnreal`, `permFamily_not_isVNPFunHard_nnreal` | `HamiltonianCycle.lean` |
| §1.6 / **Proposition 2** (Brent depth reduction over semirings / $\mathrm{R}^+$) | `brent_depth_reduction`, `brent_depth_reduction_size`, `prop2_brent_depth_reduction_nnreal`, `prop2_brent_depth_reduction_real` | `BrentDepthReduction.lean` |
| §4 / **Theorem 3** (Non-universality of weakest width-2 ABPs) | `no_width2_abp_matching`, `no_width2_abp_matching_real`, `no_width2_abp_matching_nnreal` | `Width2LowerBound.lean` |
| §5 / **Theorem 4** (Depth-$2p$ alternating formulas to width-$(2p+1)$ ABPs) | `thm4_altFormula_to_abp`, `thm4_altFormula_to_abp_real`, `thm4_altFormula_to_abp_nnreal` | `FormulaToABP.lean` |
| §5 / **Corollary 5** (Width reduction & quasi-poly log-width ABPs) | `cor5_abp_width_reduction`, `cor5_abp_log_width_quasipoly`, `cor5_abp_log_width_quasipoly_real`, `cor5_abp_log_width_quasipoly_nnreal` | `FormulaToABP.lean` |
| §6 / **Theorem 6** (Width-2 ABPs for $\infty$-0 bivariate polynomials over $\mathrm{R}^+$) | `IsZeroOnePoly`, `thm6_bivariate_width2_abp` | `BivariateWidth2.lean` |
| §7 Boolean subsemiring $(\{\infty, 0\}, \oplus, \otimes)$ | `boolToSemiring_or`, `boolToSemiring_and` | `Basic.lean` |
| Joint non-vacuity witnesses | `witness_minPlus_identities`, `witness_brent_depth_reduction`, `witness_thm6_bivariate_width2_abp`, `witness_width2_lower_bound`, `witness_thm4_and_cor5_abp_nnreal`, `witness_thm1_dichotomy`, `witness_vnp_normal_forms_and_hc` | `Witnesses.lean` |

## Concrete Non-Vacuity Witnesses

`Papers/lipics_icalp_2026_132/Witnesses.lean` provides explicit `sorry`-free and `native_decide`-free witness theorems exercising every headline result over `MinPlusReal` and `MinPlusNNReal`:
- `witness_minPlus_identities`: concrete tropical absorption ($3 \oplus (3 \otimes 5) = 3$) and Boolean homomorphism checks.
- `witness_brent_depth_reduction`: instantiates `prop2_brent_depth_reduction_nnreal` and `prop2_brent_depth_reduction_real` on depth-3 formulas and checks concrete point evaluation.
- `witness_thm6_bivariate_width2_abp`: certifies `IsZeroOnePoly` for $X_0^2 X_1 \oplus X_0 X_1^2$ and constructs a width-2 ABP of bounded size via `thm6_bivariate_width2_abp`.
- `witness_width2_lower_bound`: witnesses concrete width-2 ABPs separating from `targetMatchingPoly` via `no_width2_abp_matching_nnreal` and `no_width2_abp_matching_real`.
- `witness_thm4_and_cor5_abp_nnreal`: compiles a concrete depth-2 formula into a width-3 ABP (`thm4_altFormula_to_abp_nnreal`) and shrinks a width-4 ABP via `cor5_abp_log_width_quasipoly_nnreal`.
- `witness_thm1_dichotomy`: witnesses `VNPComp` collapse at `r = 0`, separation at `r = id`, and the `2 ^ (n / 4)` circuit lower bound over `MinPlusNNReal` and `MinPlusReal`.
- `witness_vnp_normal_forms_and_hc`: combines `permFamily ∈ VNPFull`, `permFamily ∉ VPFun`, `hcFamily ∈ VNBP2 ∩ VNBP1Gen`, and `¬ IsVNPFunHard (permFamily MinPlusNNReal)`.

## Formalization Notes

1. **Subtraction-free Brent depth reduction (`BrentDepthReduction.lean`)**: While the paper notes Brent's classical proof uses additive inverses (which fail over min-plus semirings) and presents a specialized argument over $\mathrm{R}^+$, tracking the path-multiplier formula $A$ and off-path summand $B$ directly along the balanced subtree decomposition avoids subtraction altogether. As a result, `brent_depth_reduction` and `brent_depth_reduction_size` hold over every `CommSemiring K` (strictly generalizing Proposition 2 to both `MinPlusNNReal` and `MinPlusReal`, as well as all commutative semirings).
2. **Self-contained proofs of referenced full-version results (§3.3–§3.5, Remark 7)**: Several intermediate constructions deferred to the cited full version in the ICALP proceedings—multiplicatively disjoint circuit conversion (`MDHypercube.lean`), degree truncation and homogenization (`DegreeTruncation.lean`, `Homogenization.lean`), hypercube sums over width-2 weakest and width-1 general ABPs (`CircuitToABP.lean`), $o(n)$ vs. $\Omega(n)$ separation bounds (`RectLowerBound.lean`, `Dichotomy.lean`), `hcFamily ∈ VNPFull`, and the tropical/Farkas polytope lower-bound derivation of Grochow's non-projection theorem (`HamiltonianCycle.lean`)—are proved unconditionally from first principles under standard Lean axioms.
3. **Functional vs. formal circuit computation**: Following Section 2 of the paper, `VPFun`, `VNPComp`, `VNPFull`, `WeakestABP.ComputesFun`, and `IsFunProjection` match evaluation equality at all points of $\mathrm{R}^n$ or $(\mathrm{R}^+)^n$, while structural theorems such as `brent_depth_reduction` preserve formal `MvPolynomial` equality as well.
