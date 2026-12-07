# Matrix Multiplication from Polynomial Packings: A Constructive Proof of $\omega \le 9/4$

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of every definition, observation, lemma, claim, theorem, corollary, and remark
of Rafael Pass, *"Matrix Multiplication from Polynomial Packings: A Constructive Proof of
$\omega \le 9/4$"* (`arXiv:2610.28627v2`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2610_28627` across the modules under
`Papers/arxiv_2610_28627/`.

## Source & Attribution

- **Title**: *Matrix Multiplication from Polynomial Packings: A Constructive Proof of $\omega\le9/4$* (PDF metadata title: *Matrix Multiplication from Polynomial Packings: A Constructive and Elementary Proof of $\omega\le9/4$*)
- **Author(s)**: Rafael Pass
- **Date**: October 30, 2026 (`MM-rewritten-updated.tex`)
- **Copyright**: Copyright © 2026 Rafael Pass (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.28627 (`arXiv:2610.28627v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper develops an elementary, constructive framework of *polynomial packings* (PPs) and
*same-left polynomial packings* (SL-PPs) over finite Laurent-monomial supports (`Shape m`,
`SelectedProd`), generalizing the three-for-one degeneration of OpenAI (2026) to a `(c + 2)`-for-`c`
same-left packing modulo a formal variable $\varepsilon$ of `c + 1` full products `Full_{a,b}[p,q,r]`
and one middle product `Mid_{a,b}[p,q,r]` into `c` full products `Full_{a,b+t}[p,q,r]` whenever
`a + 2 b - 1 ≤ c t` (Theorem 3.1). Tensoring the primal packing with its dual and filtering by
balanced words around the binomial mode (Claim 3.3) yields a symmetric same-left packing of paired
shapes `T^d_{a,b} = (Full_{a,b} ⊗ Mid_{a,b})^{⊗ d}` (Lemma 3.2), whose shared left inputs are
separated with factor `< 2` loss via univariate polynomial multiplication (Lemma 3.4).

Combining three role-permuted copies into the three-way symmetric round shape
`Q^d_{a,b} = T^d_{a,b} ⊗ (T^d_{a,b})^{12} ⊗ (T^d_{a,b})^{13}` (Lemma 4.1) and chaining two stages
gives a single round reducing `Q_{L,L}` to `Q_{L',L'}` with controlled degree growth (Lemma 4.2).
Iterating `k` rounds from `Q_{1,1}` (ordinary matrix multiplication), evaluating the residual
sources at scalar cost `eff` (Lemma 2.3), and eliminating $\varepsilon$ by Bini's Lagrange
interpolation argument (Lemma 2.4) constructs a fixed Strassen-style rational bilinear algorithm
for `v × v` matrix multiplication using `r < v^τ` multiplications for any `τ > 9 / 4` (Theorem 4.3,
Corollary 4.4, and the general dual-shape abstraction of Remark 4.5). Clearing denominators to a
fixed positive integer scale $\Delta$ and recursing on `v × v` block arrays with exact division by
$\Delta$ at every level yields both an explicit computable recursive integer matrix multiplication
algorithm and a verified family of exact-division integer arithmetic circuits of size
$O(n^{9/4 + \gamma})$ for every $\gamma > 0$, hence $\omega \le 9/4$ (Theorem 1.1).

## Module Map

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2610_28627/Shapes.lean` | Laurent-monomial supports, shapes (`fullShape`, `midShape`, `unitShape`), role exchanges (`σ ∈ S_3`), tensor products/powers, selected matrix-polynomial products (`SelectedProd`, Definition 2.1; Definition 2.6), `effort`, `totalEffort`, and `compressionRate` (§2.1–§2.2). |
| `Papers/arxiv_2610_28627/Defs.lean` | Exact and modulo-`ε` polynomial packings (`ExactPolyPacking`, `HasExactPP`, `PolyPackingModEps`, `HasModEpsPP`), same-left packings (`SameLeftWitness`, `ExactSameLeftPolyPacking`, `HasExactSLPP`, `SameLeftPolyPackingModEps`, `HasModEpsSLPP`, Definition 2.2), and rational bilinear algorithms (`HasRationalBilinearAlgo`, `HasMatMulBilinearAlgo`, `HasMatMulBilinearAlgoModEps`) (§2.2). |
| `Papers/arxiv_2610_28627/PackingBridge.lean` | Exact bidirectional equivalences between polynomial packings / same-left packings / rational bilinear algorithms and `Cslib.Tensor.{IsRestriction,IsDegen,IsSLDegen,Rank}`, plus input linearity (Lemma A.1, Appendix A). |
| `Papers/arxiv_2610_28627/BasicOps.lean` | Evaluation of bilinear forms (Lemma 2.3), Bini's conversion from modulo-`ε` to exact bilinear algorithms (Lemma 2.4), elementary operations (Observation 2.5), and composition of packings (Lemma 2.9) (§2.2). |
| `Papers/arxiv_2610_28627/Operations.lean` | Tensor-product combination of PPs and SL-PPs with compression-rate multiplicativity and `ε`-degree additivity (Lemma 2.7), role exchanges on PPs and duality on SL-PPs (Lemma 2.8), and variable renaming / isomorphism invariance (Lemma 2.10) (§2.2). |
| `Papers/arxiv_2610_28627/PrimalSeparate.lean` | Inline `(c + 2)`-for-`c` telescoping-sum primal construction (`primal_isSLDegen`, Theorem 3.1) and inline Lagrange-interpolation left-input separation (`isSLDegen_separate`, Lemma 3.4) over arbitrary commutative rings / rational numbers (§3.1, §3.3). |
| `Papers/arxiv_2610_28627/Constructions.lean` | The `(c + 2)`-for-`c` primal SL-PP modulo `ε` (`primal_packing`, Theorem 3.1), balanced-word lower bound `m^{2d} / (d + 1)` (Claim 3.3), and same-left amplification for general dual shapes and `Full`/`Mid` (Lemma 3.2) (§3.1, §3.2). |
| `Papers/arxiv_2610_28627/ComputablePoly.lean` | Purely computable `ℚ[X]` ring (`PolyQ`) and constructive `Type`-valued rank, degeneration, and shared-left degeneration witnesses (`RankData`, `DegenData`, `SLDegenData`) with computable primal packing, amplification, separation, and Bini conversion. |
| `Papers/arxiv_2610_28627/ComputableScheme.lean` | Computable balanced-word enumeration, round iteration, parameter selection, and explicit computable `fixedMatMulIdentity` constructing `MatMulBilinearScheme v r` for any rational `τ > 9 / 4` (Corollary 4.4). |
| `Papers/arxiv_2610_28627/Conversion.lean` | Converting SL-PPs to standard PPs (Lemma 3.4), round shapes `generalRoundShape` and `roundShape` (Lemma 4.1), a round (Lemma 4.2), general dual shapes (Remark 4.5), from SL-PPs to a fixed identity (Theorem 4.3), and the `τ > 9 / 4` fixed matrix multiplication identity (`fixed_matmul_identity`, Corollary 4.4) (§3.3, §4.1, §4.2). |
| `Papers/arxiv_2610_28627/MainTheorem.lean` | Cleared-denominator integer schemes (`ScaledIntBilinearScheme`, computable `ofMatMulBilinearScheme`, `intMatMulScheme`, `intMatMulAlgo`), computable exact-division block recursion (`mulPow`, `mulMat`, `AllDivisionsExact`, `opsMat`), verified exact-division integer circuits over `Cslib.Circuits` (`ComputesIntMatMulExact`), Theorem 1.1 (`int_matmul_nine_quarters`, `int_matmul_exact_circuits_nine_quarters`, `admissibleExponent_nine_quarters`, `omega_le_nine_quarters`, `admissibleExponent_rat_nine_quarters`, `omega_rat_le_nine_quarters`), and unconditional non-degenerate witnesses (§1, §4.3). |

## Source-to-Lean Correspondence

All Lean declarations reside in `namespace Papers.arxiv_2610_28627`.

| Paper item | Source location (`MM-rewritten-updated.tex`) | Lean declaration(s) |
| --- | --- | --- |
| Theorem 1.1 (`thm:main`) | L93, L1530 | `intMatMulScheme`, `intMatMulAlgo`, `intMatMulAlgo_eq`, `intMatMulAlgo_allDivisionsExact`, `intMatMulAlgo_ops_bound`, `int_matmul_nine_quarters`, `int_matmul_exact_circuits_nine_quarters`, `admissibleExponent_nine_quarters`, `omega_le_nine_quarters`, `admissibleExponent_rat_nine_quarters`, `omega_rat_le_nine_quarters` |
| Definition 2.1 (Selected matrix-polynomial product) | L647 | `Shape`, `SelectedProd`, `SelectedProd.eval`, `Shape.roleExchange`, `SelectedProd.roleExchange`, `fullShape`, `midShape`, `matMulProd`, `Shape.effort`, `SelectedProd.effort` |
| Definition 2.2 (Polynomial packings, SL-PPs, compression rate) | L745 | `ExactPolyPacking`, `HasExactPP`, `PolyPackingModEps`, `HasModEpsPP`, `SameLeftWitness`, `ExactSameLeftPolyPacking`, `HasExactSLPP`, `SameLeftPolyPackingModEps`, `HasModEpsSLPP`, `totalEffort`, `compressionRate`, `HasRationalBilinearAlgo`, `HasMatMulBilinearAlgo`, `HasMatMulBilinearAlgoModEps` |
| Lemma 2.3 (`lem:evaluation`, Evaluation of bilinear forms) | L814 | `hasRationalBilinearAlgo_effort` |
| Lemma 2.4 (`lem:bini`, Bini's conversion) | L823 | `bini_approx_to_exact`, `one_le_of_hasMatMulBilinearAlgo` |
| Observation 2.5 (`obs:elementary`, Elementary operations) | L843 | `HasExactPP.padSource`, `HasModEpsPP.padSource`, `HasExactPP.deleteTargets`, `HasModEpsPP.deleteTargets`, `HasExactPP.addUnusedSources`, `HasModEpsPP.addUnusedSources`, `HasExactPP.repeat`, `HasModEpsPP.repeat`, `compressionRate_repeatFamily` |
| Definition 2.6 (`def:tensor`, Tensor product) | L854 | `Shape.tprod`, `Shape.tpow`, `SelectedProd.tprod`, `tprodFamily` |
| Lemma 2.7 (`lem:combine`, Combining polynomial packings) | L876 | `HasExactPP.tprod`, `HasModEpsPP.tprod`, `PolyPackingModEps.tprod_with_deg`, `HasExactSLPP.tprod`, `HasModEpsSLPP.tprod`, `SameLeftPolyPackingModEps.tprod_with_deg`, `compressionRate_tprodFamily` |
| Lemma 2.8 (`lem:role-exchanges`, Role exchanges) | L902 | `HasExactPP.roleExchange`, `HasModEpsPP.roleExchange`, `compressionRate_roleExchange`, `HasExactSLPP.dual`, `HasModEpsSLPP.dual` |
| Lemma 2.9 (`lem:composition`, Composition) | L919 | `HasExactPP.comp`, `HasModEpsPP.comp`, `compressionRate_comp` |
| Lemma 2.10 (`lem:isomorphism`, Renaming of variables) | L941 | `Shape.Iso`, `SelectedProd.Iso`, `HasExactPP.congr_iso`, `HasModEpsPP.congr_iso`, `compressionRate_congr_iso`, `HasExactSLPP.rename`, `HasModEpsSLPP.rename` |
| Theorem 3.1 (`lem:primal`, The primal packing) | L970 | `primal_isSLDegen`, `primalTargetFamily`, `primalSourceFamily`, `primalTargetFamily_counts`, `primal_packing` |
| Lemma 3.2 (`lem:sl`, Same-left amplification) | L1084 | `pairedShape`, `effort_pairedShape`, `same_left_amplification_exact`, `same_left_amplification_modEps`, `generalPairedShape`, `same_left_amplification_general_exact`, `same_left_amplification_general_modEps` |
| Claim 3.3 (`lem:count-words`, Balanced word counting) | L1106 | `balancedWords`, `balanced_word_count_ge_nat`, `balanced_word_count_ge` |
| Lemma 3.4 (`lem:sl-to-pp`, From SL-PP to PP) | L1183 | `isSLDegen_separate`, `sl_to_pp`, `compressionRate_sl_to_pp` |
| Lemma 4.1 (`lem:round-shape`, The round shape) | L1291 | `roundShape`, `roundShape_iso_comm`, `effort_roundShape`, `roundShape_one_one`, `roundShape_one_one_eval`, `hasExactPP_matMulProd_unitShape`, `generalRoundShape`, `generalRoundShape_iso_comm`, `effort_generalRoundShape`, `generalRoundShape_unitShape` |
| Lemma 4.2 (`lem:round`, A round) | L1358 | `round_packing_exact`, `round_packing_modEps`, `compressionRate_round_packing`, `general_round_packing_exact`, `general_round_packing_modEps` |
| Theorem 4.3 (`thm:packing-identity`, From SL-PPs to a fixed identity) | L1407 | `packing_identity` |
| Corollary 4.4 (`thm:identity`, A fixed matrix multiplication identity) | L1506 | `MatMulBilinearScheme`, `FixedMatMulWitness`, `fixedMatMulIdentity`, `fixed_matmul_identity`, `fixed_matmul_identity_cslib` |
| Section 4.3 (Integer arithmetic block recursion) | L1524 | `ScaledIntBilinearScheme`, `ScaledIntBilinearScheme.ofMatMulBilinearScheme`, `ScaledIntBilinearScheme.ofHasMatMulBilinearAlgo`, `IntMatMulAlgoWitness`, `intMatMulScheme`, `intMatMulAlgo`, `ScaledIntBilinearScheme.block_spec`, `ScaledIntBilinearScheme.denom_dvd_block`, `ScaledIntBilinearScheme.mulPow`, `ScaledIntBilinearScheme.mulMat`, `ScaledIntBilinearScheme.mulMat_eq`, `ScaledIntBilinearScheme.allDivisionsExact_mulPow`, `ScaledIntBilinearScheme.opsMat_bound`, `ScaledIntBilinearScheme.exists_exact_int_circuits` |
| Remark 4.5 (Other products and their duals) | L1562 | `general_dual_shapes_identity` |
| Lemma A.1 (`lem:input-linearity`, Linearity in the inputs) | L1733 | `ExactPolyPacking.output_linear`, `ExactSameLeftPolyPacking.output_linear`, `PolyPackingModEps.output_and_err_linear`, `SameLeftPolyPackingModEps.output_and_err_linear` |

## Upstream `Cslib` and `CslibFrontier` Reuse

This formalization establishes exact bidirectional equivalences between Pass's Laurent-polynomial
packing definitions (`HasExactPP`, `HasModEpsPP`, `HasExactSLPP`, `HasModEpsSLPP`,
`HasMatMulBilinearAlgo`) and the bilinear-tensor framework of `CslibFrontier`, reusing:

- `Cslib.Tensor` (`Tensor`, `mm`, `unit`, `dsum`, `slSum`, `swap12`, `swap23`, `swap13`, `tprod`,
  `tpow`, `tprodPi`, `reindex`, `incl`, `restrict`, `IsRestriction`, `Rank`, `rank_mm`, `IsDegen`,
  `IsDegen.exists_rank_tpow`, `isRestriction_mm_pow_tpow`, `IsSLDegen`, `full`, `mid`, `rank_full`,
  `rank_mid`);
- `Cslib.Circuits` (`Signature`, `Interpretation`, `Wire`, `Line`, `Program`, `Program.append`,
  `Circuit`, `Circuit.eval`, `Circuit.size`) and
  `Cslib.Circuits.Arithmetic.MatrixMultiplication` (`entry`, `matrixInputs`, `ComputesMatMul`,
  `AdmissibleExponent`, `omega`, `admissibleExponent_of_rank`, `omega_le_of_admissibleExponent`).

## Formalization Notes

Every compiled definition, observation, lemma, claim, theorem, corollary, and remark in
`MM-rewritten-updated.tex` (`arXiv:2610.28627v2`) is formalized inline under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) without relying on source-specific upstream theorems:

- **Inline Section 3 constructions**: Theorem 3.1 (`primal_isSLDegen`, `primal_packing`) and
  Lemma 3.4 (`isSLDegen_separate`, `sl_to_pp`) formalize Pass's telescoping-sum packing and
  Lagrange-interpolation separation directly in `PrimalSeparate.lean`, `Constructions.lean`, and
  `Conversion.lean`.
- **Computable parameter and algorithm extraction**: `fixedMatMulIdentity`,
  `ScaledIntBilinearScheme.ofMatMulBilinearScheme`, `intMatMulScheme`, and `intMatMulAlgo`
  computably construct `(v, r)` with `2 ≤ v`, `1 ≤ r < v^τ`, the exact `ℚ`-bilinear scheme, the
  cleared-denominator integer scheme, and the recursive integer matrix multiplication algorithm for
  every rational `τ > 9 / 4` and `γ > 0`, without `Classical.choice` or `noncomputable`
  dependencies; the real-parameter statements `fixed_matmul_identity` and `int_matmul_nine_quarters`
  choose a rational threshold below `τ` or `γ` and route through those computable constructions.
- **Complementary Theorem 1.1 forms**: In Section 4.3 (`MM-rewritten-updated.tex:1530–1551`),
  Theorem 1.1 is formalized both via the computable recursive integer algorithm (`intMatMulAlgo`,
  `int_matmul_nine_quarters`, `allDivisionsExact_mulPow`, `opsMat_bound`), via machine-checked
  exact-division `Cslib.Circuits.Circuit intExactArithSignature` circuits evaluated strictly in
  `Option ℤ` (`int_matmul_exact_circuits_nine_quarters`), and via `AdmissibleExponent` and `omega`
  over every characteristic-zero field `K` derived inline from `fixedMatMulIdentity` via
  `Rat.castHom K` (`admissibleExponent_nine_quarters`, `omega_le_nine_quarters`,
  `admissibleExponent_rat_nine_quarters`, `omega_rat_le_nine_quarters`), alongside unconditional
  non-degenerate witnesses (`primal_packing_nondegenerate_witness`,
  `int_matmul_nine_quarters_nondegenerate_witness`).
