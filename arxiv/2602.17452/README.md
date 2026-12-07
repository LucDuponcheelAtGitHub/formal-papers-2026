# Jolt Atlas: Verifiable Inference via Lookup Arguments in Zero Knowledge (`arXiv:2602.17452`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical protocols, algebraic sumcheck identities,
R1CS encodings, lookup-table decompositions, and neural teleportation properties from
*Jolt Atlas: Verifiable Inference via Lookup Arguments in Zero Knowledge* (`arXiv:2602.17452v1`).

## Source & Attribution

- **Title**: *Jolt Atlas: Verifiable Inference via Lookup Arguments in Zero Knowledge*
- **Author(s)**: Wyatt Benno, Alberto Centelles, Antoine Douchet, Khalil Gibran (ICME Labs)
- **Copyright**: Copyright © 2026 Wyatt Benno, Alberto Centelles, Antoine Douchet, Khalil Gibran (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.17452 (`arXiv:2602.17452v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This package formalizes the mathematical content of Sections 2–5 of `arXiv:2602.17452v1` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on upstream
`Mathlib`, `TauCeti`, `Cslib`, and `CslibFrontier` libraries:

- **Section 2 & Section 5.4** (`ProofDAG.lean`): Algebraic sumcheck identities, completeness, and
  Schwartz–Zippel soundness across Stages 1–5 of the Jolt Atlas Proof DAG (`SpartanDag` outer
  sumcheck, inner sumcheck, product virtualisation, `PCSumcheck`, `ReadRafSumcheck`,
  `BooleanitySumcheck`, `HammingWeightSumcheck`, `RASumCheck`, and Stage 5 memory-value
  evaluation), plus multilinear Schwartz–Zippel tensor verification.
- **Section 3.1** (`RelaxedR1CS.lean`, `BlindFold.lean`): Relaxed R1CS, Nova-style cross-term
  folding, vector Pedersen commitment homomorphism, and the full BlindFold protocol with
  completeness, 3-special soundness (extracting either a standard R1CS witness or an explicit
  vector Pedersen binding collision), and exact perfect honest-verifier zero-knowledge (HVZK)
  instantiated on `Cslib.Crypto.PrimeOrderGroupFamily`.
- **Sections 3.2–3.3** (`SumcheckR1CS.lean`): Explicit R1CS matrix encoding of the multi-stage
  sumcheck verifier via Horner's rule, exact equivalence with round-polynomial verification and
  PCS joint-opening binding, circuit size count `(∑ s, n_s * (d_s + 1)) + 1` and
  `O(N · d_max)` bound, and end-to-end BlindFold integration.
- **Section 4** (`LookupTables.lean`): General `C`-chunk prefix–suffix multilinear extension
  factorization, table-size reduction, signed `2h`-bit ReLU prefix–suffix MLE decomposition,
  lossless two-sided per-neuron teleportation, and global one-sided range compression,
  saturation exactness, and quantitative `tanh` linear/saturation error bounds.

Section 6 (*Benchmarks*, Apple M3 timing tables for nanoGPT and GPT-2) consists of empirical
measurements, and Section 7 (*Future Work*) outlines open research directions; neither contains
formal mathematical claims.

## Module Structure

All declarations live in `namespace Papers.arxiv_2602_17452` and are re-exported by
`Papers/arxiv_2602_17452.lean`.

| Module | Source sections | Main formalized results |
| :--- | :--- | :--- |
| `RelaxedR1CS.lean` | §3.1.1–§3.1.2 (`main.tex:320-388`) | `isStandardR1CS_iff_isRelaxedR1CS`, `relaxedR1CS_expansion_corrected`, `relaxedR1CS_expansion_literal_counterexample`, `isRelaxedR1CS_fold`, `isRelaxedR1CS_forcedError`, `relaxedR1CS_three_special_soundness`, `VectorPedersenKey.commit_linear_comb`, `VectorPedersenKey.commit_fold_quad`, `VectorPedersenKey.commit_eq_cslib_pedersenCommit`, `nonvacuity_relaxedR1CS_fold` |
| `BlindFold.lean` | §3.1.1–§3.1.4 (`main.tex:329-437`) | `isValidRelaxedPair_makeRandomPair`, `isValidRelaxedPair_fold`, `blindFold_complete`, `blindFold_three_special_soundness`, `blindFoldSimProof_accepts`, `blindFold_perfect_hvzk`, `blindFold_perfect_hvzk_primeOrderGroupFamily`, `nonvacuity_blindFold` |
| `SumcheckR1CS.lean` | §3.2–§3.3 (`main.tex:439-589`) | `eval_zero_add_eval_one_roundPolyOfCoeffs`, `accepts_roundPolyOfCoeffs_iff`, `hornerR1CSGates_iff_hornerRecurrence`, `hornerRecurrence_eq_eval_and_intermediates`, `exists_hornerR1CSGates_iff_eval`, `sumcheckVerifierR1CS_numConstraints`, `sumcheckConstraints_le`, `sumcheckConstraints_le_two_mul`, `sumcheckVerifierR1CS_sat_iff`, `blindFold_sumcheck_complete`, `blindFold_sumcheck_three_special_soundness`, `nonvacuity_sumcheckVerifierR1CS` |
| `ProofDAG.lean` | §2.2, §5.4 (`main.tex:217-303, 706-713`) | `outerSumcheck_complete`, `outerSumcheck_soundness`, `outerSumcheck_interactive_complete`, `outerSumcheck_interactive_sound`, `innerSumcheck_identity`, `innerSumcheck_batch_soundness`, `productVirtualization_identity`, `productVirtualization_soundness`, `joltVirtualizedProducts_identities`, `pcSumcheck_identity`, `readRaf_literal_counterexample`, `readRaf_repaired_identity`, `booleanity_iff`, `hammingWeight_complete`, `hammingWeight_soundness`, `oneHot_of_boolean_and_sum_eq_one`, `ra_chunk_product_eq_indicator`, `ra_group_product`, `memoryValEval_identity`, `tensor_mle_schwartz_zippel_card`, `tensor_mle_schwartz_zippel_prob`, `nonvacuity_proofDAG` |
| `LookupTables.lean` | §4.1–§4.2 (`main.tex:590-648`) | `prefixSuffix_multilinearExtension`, `eval_prefixSuffix_multilinearExtension`, `prefixSuffix_table_size_lt`, `reluTable_eq_prefixSuffix`, `relu_prefixSuffix_mle`, `eval_multilinearExtension_sOne`, `eval_multilinearExtension_pNotMSB`, `eval_multilinearExtension_sRelu`, `twoSidedTeleportation_lossless`, `twoSidedTeleportation_relu_lossless`, `oneSidedTeleportation_range`, `oneSidedTeleportation_exact_of_saturated_pos`, `oneSidedTeleportation_exact_of_saturated_neg`, `oneSidedTeleportation_tanh_linear_bound`, `oneSidedTeleportation_tanh_saturation_bound`, `nonvacuity_lookupTables` |

## Upstream Reuse

The formalization builds directly on the following upstream declarations rather than duplicating
them:

- `Cslib.BitString.multilinearExtension`, `Cslib.BitString.indicatorPoly`,
  `Cslib.BitString.bitPoint`, `Cslib.BitString.bitVal`
  (`CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension`)
- `Cslib.Interactive.Sumcheck.accepts`, `Cslib.Interactive.Sumcheck.proof`,
  `Cslib.Interactive.Sumcheck.proof_complete`, `Cslib.Interactive.Sumcheck.proof_sound`
  (`CslibFrontier.Computability.Interactive.Sumcheck`)
- `Cslib.Interactive.GKR.LayeredCircuit.toOuterMeasure_eval_eq_zero_le`,
  `multilinearExtension_sub_ne_zero`, `totalDegree_multilinearExtension_sub_le`
  (`CslibFrontier.Computability.Interactive.GKR.Protocol`)
- `MvPolynomial.card_filter_eval_eq_zero_mul_card_le`
  (`CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel`)
- `Cslib.Crypto.PrimeOrderGroupFamily`, `Cslib.Crypto.PrimeOrderGroupFamily.pedersenCommit`,
  `smul_generator_bijective`
  (`CslibFrontier.Crypto.Computational.DiscreteLog`,
  `CslibFrontier.Crypto.Computational.PedersenCommitment`)
- `Cslib.Probability.PMF.uniformOfFintype`, `uniformOfFintype_map_equiv`
  (`Cslib.Probability.PMF`)
- `Real.tanh_add`, `Real.tanh_nonneg`, `Real.tanh_strictMono`, `Real.tanh_le_self`
  (`TauCeti.Analysis.SpecialFunctions.Hyperbolic`,
  `CslibFrontier.Foundations.Analysis.SpecialFunctions.Hyperbolic`)

## Formalization Notes

During formalization of `arXiv:2602.17452v1` (`main.tex`), two displayed equations required minor
algebraic corrections relative to the literal text; both underlying protocol steps are sound and
proved in full under the corrected formulas.

1. **Cross-term expansion in Nova-style folding (§3.1.2, Eq. (3), `main.tex:357-361`)**:
   Using the paper's exact definition of the cross-term
   `T = (A Z₁) ∘ (B Z₂) + (A Z₂) ∘ (B Z₁) - u₁ (C Z₂) - u₂ (C Z₁)` (Eq. (2), `main.tex:348-352`),
   expanding `(A (Z₁ + r Z₂)) ∘ (B (Z₁ + r Z₂))` produces
   `(A Z₁) ∘ (B Z₁) + r · (T + u₁ (C Z₂) + u₂ (C Z₁)) + r² · (A Z₂) ∘ (B Z₂)`.
   The intermediate display in Eq. (3) (`main.tex:357-361`) omits the
   `r · (u₁ (C Z₂) + u₂ (C Z₁))` term, which is needed to assemble
   `u' · (C Z') = (u₁ + r u₂) · (C Z₁ + r C Z₂)`.
   - Counterexample to literal Eq. (3): `Papers.arxiv_2602_17452.relaxedR1CS_expansion_literal_counterexample`
     (on two satisfying standard R1CS instances with `A = B = C = [1]`, `Z₁ = Z₂ = [1]`,
     `u₁ = u₂ = 1`, `E₁ = E₂ = [0]`, `r = 1` over `ℚ`, the left-hand side is `4` while the
     literal right-hand side is `2`).
   - Repaired expansion and folding completeness:
     `Papers.arxiv_2602_17452.relaxedR1CS_expansion_corrected` and
     `Papers.arxiv_2602_17452.isRelaxedR1CS_fold`.

2. **Read-checking sumcheck identity (`ReadRafSumcheck`, §2.2 Stage 3, `main.tex:261-263`)**:
   The display writes
   `LookupOutput̃(r_cycle) = ∑_{k,j} eq̃(r_addr, k) · eq̃(r_cycle, j) · val(k) · ra(k)`,
   which includes an extraneous `eq̃(r_addr, k)` factor and omits the cycle index `j` from the
   read-address indicator `ra`. Because `∑_j eq̃(r_cycle, j) = 1`, any cycle-independent `ra(k)`
   makes the right-hand side independent of `r_cycle`, and even with a cycle-dependent indicator
   `ra(k, j) = δ_{k, addr(j)}` the `eq̃(r_addr, k)` factor zeroes out addresses `k ≠ r_addr`.
   - Counterexample to the literal equation: `Papers.arxiv_2602_17452.readRaf_literal_counterexample`.
   - Repaired read-checking identity: `Papers.arxiv_2602_17452.readRaf_repaired_identity`,
     proving `LookupOutput̃(r_cycle) = ∑_{k,j} eq̃(r_cycle, j) · val(k) · ra(k, j)` for all
     `r_cycle`.

3. **Clarified standing hypotheses**:
   - In `HammingWeightSumcheck` (§2.2 Stage 3, `main.tex:270-274`), deducing one-hotness
     (`∃! k, ra(k) = 1`) from booleanity `ra(k) ∈ {0, 1}` and `∑_k ra(k) = 1` in a field `F`
     requires `CharZero F` or `|K| ≤ ringChar F` (satisfied in cryptographic fields where
     `2^8 ≪ p`); this is recorded explicitly in `oneHot_of_boolean_and_sum_eq_one`.
   - In prefix–suffix table compression (§4.1, `main.tex:618`), strict size reduction
     `C · 2^b < 2^{C b}` holds for `(2 ≤ C ∧ 2 ≤ b) ∨ (3 ≤ C ∧ 1 ≤ b)` (at `C = 2, b = 1`
     both sides equal `4`), stated sharply in `prefixSuffix_table_size_lt`.
