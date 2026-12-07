# Subgroup Accessibility in Group Order Logic (`arXiv:2609.00499v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *Subgroup Accessibility in Group Order Logic* by Anatole Dahan
(`arXiv:2609.00499v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Subgroup Accessibility in Group Order Logic*
- **Author(s)**: Anatole Dahan
- **Copyright**: Copyright © 2026 Anatole Dahan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.00499v1 (`arXiv:2609.00499v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview of Modules and Results

All declarations live in `namespace Papers.arxiv_2609_00499` under `Papers/arxiv_2609_00499/`
(re-exported by `Papers/arxiv_2609_00499/Umbrella.lean`):

- **`Logics.lean`** (§2, `prelim.tex:5-145`): Two-sorted finite structures (`VarSort`, `Tuple`,
  `TypedRelSig`, `TypedStructure`, `TypedEquiv`, `TypedLogic`), definable ordered generating sets
  (`IsPermGraph`, `definedPermSet`, `groupSpan`, `DefinesOrderedGenSet`), canonical generating-set
  extraction (`lem_canonical_generating_set`), and the centraliser characterisation
  (`lem_ordered_centralises`).
- **`TupleEncoding.lean`** (§2, `prelim.tex:25-35, 223`): Mixed-radix base-$(|A| + 1)$ numerical
  tuple encodings (`tupleVal`, `natToTupleFin`, `numbTupleVal`, `natToNumbTuple`) and second-order
  signature extensions (`sigExtendRel`, `structExtendRel`, `permGraphTuple`).
- **`FPC.lean`**, **`FPCSubst.lean`**, **`FPCSifp.lean`**, **`FPCArithmetic.lean`** (§2 & Appendix
  A, `prelim.tex:21-116`, `appendix.tex:5-205`): Unified two-sorted syntax, fragment predicates
  (`IsFO`, `IsFP`, `IsFPC`), evaluation semantics, isomorphism invariance (`evalFormula_equiv`),
  first- and second-order substitution (`substPredAt`, `substPred0`, `liftSigRelToCtx`),
  simultaneous 3-ary inflationary fixed points (`sifp3_1`, `sifp3_2`, `sifp3Third`), `FO`
  definability of `Sym(A)` and `Alt(A)` via transpositions and 3-cycles (`transpositionFormula`,
  `groupSpan_transpositionFormula`, `threeCycleFormula`, `groupSpan_threeCycleFormula`),
  numerical tuple arithmetic, and group-order membership (`memClosureOrdF`,
  `evalFormula_memClosureOrdF`).
- **`SchreierSims.lean`** (§2.3, `prelim.tex:150-232`): Left transversals, strong generating sets
  (`IsSGS`, `sift`, `IsPartialSGS`, `SuffixProdSet`), `k`-adequate and `k`-accessible subgroup
  chains (`IsKAdequateChain`, `IsKAccessibleChain`, `concatChain`), core Schreier–Sims saturation
  (`sgsCons`), and witnessed accessibility (`WitnessesAccessibility`).
- **`PermEncoding.lean`**, **`ComplexityBounds.lean`** (§2.3 & §3, `prelim.tex:206-215`,
  `limits.tex:29-51`): Polynomial-time permutation-table encodings on `CslibFrontier`'s
  `Turing.MultiTapeTM.ComputableInPolyTime`, polynomial-time generator construction for
  `Aut(K_{n,n})` (`knnGenAlg`), and the Furst–Hopcroft–Luks polynomial-time accessible
  Schreier–Sims theorem (`lem_accessible_schreier_sims`).
- **`Limits.lean`** (§3, `limits.tex:12-156`): Strict-inequality counterexample and joint
  non-vacuity for `lem_canonical_generating_set`, plus exponential lower bounds and undefinability
  in any isomorphism-invariant logic for arbitrary (including unordered) canonical generating sets
  of `Aut(K_{n,n})` (`lem_symmetric_generators_limit`) and of `strongLimitH A = Aut(A_n)` on
  the `4n`-vertex coloured complete bipartite structures `AnStruct n` (`Fin n × Fin 4`, with
  `FPC`-definable `strongLimitG` and `3`-accessibility in `thm_strong_limit` and
  `strongLimit_no_logic`).
- **`PSGS.lean`**, **`PSGSSift.lean`**, **`PSGSInsert.lean`**, **`PSGSProto.lean`**,
  **`OrderedSchreierSims.lean`** (§4 & Appendix A, `SubgroupComputation.tex:10-235`,
  `appendix.tex:38-282`): Partial strong generating sets and prototypes (`IsPSGS`,
  `IsPSGSPrototype`, `psgs_criterion`), `FPC` sifting (`lem_fpc_sift`), single-step `FP + ord` /
  `FPC` insertion (`lem_ins_psgs`), prototype construction (`corol_proto_psgs`), saturation
  (`lem_sat_sgs`), the ordered Schreier–Sims theorem in `FP + ord` (`thm_ordered_schreier_sims`),
  and the `ord`-free `FPC` corollary for abelian base groups (`corol_use_of_ord_op`).
- **`ColouredGraphs.lean`**, **`ColouredReindex.lean`**, **`ColouredAut.lean`**,
  **`ColouredCentre.lean`** (§5, `ColouredAut.tex:15-236`): Ordered polynomially bounded coloured
  graphs (`IsOPBCG`, `IsOPBCGTwo`), Babai's colour-pair tower and polynomial index bound
  (`lem_pbcg_poly_index`), `FPC` reindexing (`rem_pcbgkk`), abelianness of `Aut(A)`
  (`corol_opbcg_abelian`), `FPC` Cayley-graph enumeration (`lem_enumeration`), `FPC` ordered
  generating sets for local centres (`corol_centre_ordered`, `prop_wlog_abelian`), and `FPC`
  definability of `Aut(A)` across `oPBCG_k` (`thm_pbcg`).
- **`ConcreteModels.lean`**: Concrete intended-domain non-vacuity witnesses (`PBCG6` on `Fin 6`
  with non-abelian `Γ_0 ≅ S_3`, cyclic `Γ_1 ≅ C_3`, and `|Aut(PBCG6)| = 3 > 1` for
  `thm_pbcg_nonvacuous`, `ordered_schreier_sims_nonvacuous`, and `Stab_{S_4}(3) ≤ S_4` for
  `accessible_schreier_sims_nonvacuous`).

## Formalization Notes

1. **Non-strict bound in Lemma 2 (`lem:canonical_generating_set`, `limits.tex:12-24`, `arXiv:2609.00499v1`)**:
   In `limits.tex:12-24`, a formula `φ(a_1, ..., a_k, x, y)` parameterised by `k` domain-element
   variables `a ∈ A^k` defines at most `|A|^k` distinct permutations, so the canonical set `S^A`
   satisfies `|S| ≤ |A|^k` rather than the strict inequality `|S| < |A|^k` (`limits.tex:17`). When
   every parameter tuple defines a distinct permutation — for instance at `k = 1` on a 2-element
   structure `(Fin 2, P)` with `P = {0}` and `φ(p, s, t) := (P(p) ∧ s = t) ∨ (¬ P(p) ∧ s ≠ t)` —
   `|S| = 2 = |A|^1` is attained. The literal strict bound `|S| < |A|^k` is refuted by
   `Papers.arxiv_2609_00499.lem_canonical_generating_set_strict_lt_false`, and the sharp bound
   `|S| ≤ |A|^k` is proved in `Papers.arxiv_2609_00499.lem_canonical_generating_set` with zero
   effect on downstream complexity or definability results.
2. **Non-empty structures (`1 ≤ n`) in Lemma 3 and Theorem 1 (`lem:symmetric_generators_limit`, `thm:strong_limit`, `limits.tex:38, 87`, `arXiv:2609.00499v1`)**:
   In `limits.tex:38, 87`, the families `K = {K_{n,n} | n ∈ ℕ}` and `K = {A_n | n ∈ ℕ}` are
   intended for positive `n ≥ 1` (matching `prelim.tex:6` and the 1-indexed union in `limits.tex:88`).
   At `n = 0`, the domain `A` is empty, `Aut(K_{0,0})` and `Aut(A_0)` are trivial, and `T = ∅` is a
   canonical generating set of size `0 < (0 / 2)! = 1` and `0 < 2 ^ (0 / 4) = 1`, as witnessed by
   `Papers.arxiv_2609_00499.lem_symmetric_generators_limit_n_zero_false` and
   `Papers.arxiv_2609_00499.thm_strong_limit_n_zero_false`. Adding the explicit boundary guard
   `1 ≤ n` in `lem_symmetric_generators_limit` and `StrongLimitClass` / `thm_strong_limit` rules
   out this degenerate empty structure.
3. **Well-formed generator slices in `oPBCG_k` and `oPBCG_{k₁, k₂}` (`def:pbcg`, `rem:pcbgkk`, `ColouredAut.tex:98-101, 121-125, 176-179, 234`, `appendix.tex:274, 281`)**:
   In `IsOPBCG` (`ColouredGraphs.lean`) and `IsOPBCGTwo` (`ColouredReindex.lean`), `phi_well_formed`
   makes explicit that every slice `Φ^A(μ, ν)` is either empty or the graph of a permutation of
   colour class `A_μ` (supporting both the `A_μ × A_μ`-restricted convention and the global
   identity-extended convention). This captures the implicit well-formedness assumption relied on
   by Cayley-graph enumeration (`ColouredAut.tex:176-179`), automatic `Φ`-preservation by
   `∏_i Z(Γ_i)` (`ColouredAut.tex:234`), and parameter reindexing (`appendix.tex:274, 281`);
   without it, arbitrary non-permutation slices can exceed `(|A| + 1)^{k₁}` in `oPBCG_{k₁, k₂}`
   even when `|Γ_i| < |A|^{k₁}` (`Papers.arxiv_2609_00499.opbcgTwo_nonperm_slices_exceed_k1`).
4. **PSGS parameter bounds and irredundancy invariant (`def:psgs` and Section 4 intermediate lemmas, `SubgroupComputation.tex:50-58, 106-225`, `prelim.tex:3, 29`, `appendix.tex:119`)**:
   - In `SubgroupComputation.tex:50-58`, indexing the residual list `S` by `λ < |X|^k` gives
     `|S| ≤ |X|^k`, which fails at `k = 0` (`|S| ≤ |X|^0 = 1`) for any non-cyclic subgroup such as
     `Sym(Fin 4)` (`Papers.arxiv_2609_00499.def_psgs_literal_bound_k_zero_false`). Furthermore, at
     `k = 0`, `0`-tuples of numerical values only encode `0 < (|A| + 1)^0 = 1` and cannot represent
     the stopping level `d = |A|^0 = 1` (`Papers.arxiv_2609_00499.psgs_siftLevel_k_zero_insufficient`),
     matching the `k ≥ 1` requirement of `prelim.tex:29`.
   - The intermediate Section 4 lemmas (`lem_fpc_sift`, `lem_ins_psgs`, `corol_proto_psgs`,
     `lem_sat_sgs`) therefore take `1 ≤ k` and `[Nonempty A]` (ensuring `1 ∈ A^≤`, as standard for
     finite structures in `prelim.tex:3`), and `lem_ins_psgs` / `corol_proto_psgs` / `lem_sat_sgs`
     use `RepresentsOrdPSGSPrototype`, which makes explicit the `2^(m - 1) ≤ |⟨S⟩|` irredundancy
     invariant maintained by `insList` (`SubgroupComputation.tex:240`, `appendix.tex:119`) so `|S|`
     stays within `(|A| + 1)^{2|T|}`.
   - The headline theorems `thm_ordered_schreier_sims`, `corol_use_of_ord_op`, and `thm_pbcg`
     handle `k = 0` and empty `A` separately and hold unconditionally for all `k : ℕ` and all finite
     structures.
5. **Base-`(|A| + 1)` bit indexing in `ord` (`def:ord_operator`, `prelim.tex:29, 96`)**:
   In `FPC.lean`, `evalFormula_ord` indexes bits of `|⟨φ⟩_{p.s.t}(A)|` using the base-`(|A| + 1)`
   encoding `tupleVal (Fintype.card A)` defined in `prelim.tex:29` rather than the literal base-`|A|`
   sum written in `prelim.tex:96`. Both conventions are `FPC`-interdefinable for `|A| ≥ 2`, while
   base-`(|A| + 1)` avoids the `|A| = 1` degeneracy where `∑_{i=1}^{2|T|} 1^{2|T|-i} μ_i ≤ 2|T|`
   cannot address high bits of `|Sym(A^T)|` (for instance bit `15` of
   `|Sym((A^≤)^3)| = |Sym(Tuple (Fin 1) [.numb, .numb, .numb])| = 8! = 40320` for `A = Fin 1` and
   `T = [.numb, .numb, .numb]`, where `|A^≤| = 2` and `2|T| = 6`, witnessed by
   `Papers.arxiv_2609_00499.ord_base_card_one_insufficient`).
