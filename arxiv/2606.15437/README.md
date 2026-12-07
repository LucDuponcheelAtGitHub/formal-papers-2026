# GPU-Accelerated Search and Certification of Bounded Indistinguishability in Finite Kripke Semantics (`arXiv:2606.15437`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, unconditional Lean 4 (`v4.36.0`) formalization of all definitions, lemmas, propositions,
theorems, corollaries, and algorithms in Faruk Alpay and Baris Basaran, *GPU-Accelerated Search
and Certification of Bounded Indistinguishability in Finite Kripke Semantics* (`arXiv:2606.15437`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with bridges to
`Cslib.Logic.Modal.Unimodal` (`Cslib`).

## Source & Attribution

- **Title**: *GPU-Accelerated Search and Certification of Bounded Indistinguishability in Finite Kripke Semantics*
- **Author(s)**: Faruk Alpay, Baris Basaran
- **Copyright**: Copyright © 2026 Faruk Alpay, Baris Basaran (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.15437 (`arXiv:2606.15437v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2606_15437.Defs` | 9-constructor `ModalFormula`, Kripke frames and models, exact bridges to `Cslib.Logic.Modal.Unimodal`, frame classes `K`, `T`, `S4`, `S5` with strict inclusion chain, bounded validity `ValidUpTo`, and minimal countermodel size `IsMinCountermodelSize`. |
| `Papers.arxiv_2606_15437.Bitmask` | Bitmask truth-set encoding (`encodeSet`, `BitVec` bridge), Lemma 1 (`lem:modal`), Theorem 1 (`thm:correct`), RPN bytecode evaluator and complexity bounds (Proposition 1, `prop:complexity`), and fused layer scan (Algorithm 1, `alg:scan`). |
| `Papers.arxiv_2606_15437.Certificates` | Countermodel certificates (Definition 1), independent explicit-set checker (`checkCertificate`) and soundness/decidability (Proposition 2, `prop:cert`), unconditional filtration FMP (`fmp_of_class`) for `K`, `T`, `S4`, `S5`, and Theorem 2 (`thm:decision`). |
| `Papers.arxiv_2606_15437.NNFSmallModel` | Purely structural Negation-Normal-Form 2-world small-model theorem (`constantFree_le_seven_k_frontier`) for all constant-free formulas of at most 7 nodes over arbitrary atom types. |
| `Papers.arxiv_2606_15437.Frontier` | Named modal axioms `K, T, D, 4, 5, B, CD, C4, G, M, L`, `≤ 2`-world refutations (`named_nonK_axioms_refutable_le_two`), Proposition 3 (`prop:frontier`), and Corollary 1 (`cor:loose`). |
| `Papers.arxiv_2606_15437.Indistinguishability` | `k`-indistinguishable pairs (Definition 2, `def:mirage`), biconditional reduction (Proposition 4, `prop:mirage`), uniform directed-path family (Lemma 2, `lem:pathfamily`), exact alternation-dichotomy lower bound for all `m ≥ 1` (`alpha_indistinguishable`), and Proposition 5 (`prop:synthmirage`). |
| `Papers.arxiv_2606_15437.Correspondence` | Finite-universe correspondence recovery soundness (Proposition 6, `prop:bp`), Sahlqvist recovery for all 8 library conditions (`sahlqvist_library_recovered`), McKinsey non-recovery (`mckinsey_not_recovered_by_library`, Table 6), and unconditional joint non-vacuity witnesses (`nonvacuity_main_witnesses`). |
| `Papers.arxiv_2606_15437` | Root re-export umbrella importing all seven submodules. |

## Theorem Correspondence (`main.tex`)

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2606_15437` | Relationship |
| :--- | :--- | :--- |
| §2 Preliminaries (`main.tex:235-269`) | `ModalFormula`, `KripkeFrame`, `KripkeModel`, `Satisfies`, `FrameValid`, `FrameClass`, `frameClass_strict_chain`, `satisfies_iff_cslib`, `frameValid_on_type_iff_cslib`, `fmp_of_class` | Exact 1:1 with `Cslib.Logic.Modal.Unimodal` bridge and unconditional FMP |
| Lemma 1 (`lem:modal`, `main.tex:284-292`) | `modal_bitmask_box_iff`, `modal_bitmask_dia_iff` | Exact 1:1 |
| Theorem 1 (`thm:correct`, `main.tex:300-306`) | `bitmask_eval_correct`, `frameValid_iff_bitmask_full`, `countermodel_iff_bit_zero` | Exact 1:1 |
| Proposition 1 (`prop:complexity`, `main.tex:316-325`) | `execRpn_compile_spec`, `eval_wordOps_bound`, `scanLayer_correct_and_complexity` | Exact 1:1 with concrete RPN bytecode and explicit word-op and memory bounds |
| Algorithm 1 (`alg:scan`, `main.tex:353-375`) | `scanLayer`, `scanLayer_correct_and_complexity` | Exact 1:1 fused scan with zero truth-tensor allocation |
| Definition 1 (`main.tex:449-453`) | `Certificate`, `Certificate.IsValid`, `Certificate.isValid_iff` | Exact 1:1 |
| Proposition 2 (`prop:cert`, `main.tex:455-460`) | `certificate_sound`, `exists_valid_certificate_of_countermodel`, `checkCertificate_iff_isValid`, `evalExplicitSetRowOps_eq`, `evalExplicitSetScalarOps_le` | Exact 1:1 with independent set evaluator and both row-op and scalar-op counts |
| Theorem 2 (`thm:decision`, `main.tex:473-480`) | `bounded_decision_valid`, `validOnClassIn_iff_validUpTo_filtrationBound`, `bounded_decision_minimal_countermodel` | Exact 1:1 (including unconditional filtration bound `b_C(φ) = 2^|Sub(φ)|`) |
| Proposition 3 (`prop:frontier`, `main.tex:518-524`) | `constantFree_le_seven_k_frontier`, `single_formula_frontier`, `named_nonK_axioms_refutable_le_two` | Generalizes to arbitrary `Atom` via structural NNF 2-world small-model proof |
| Corollary 1 (`cor:loose`, `main.tex:526-533`) | `loose_filtration_bound_on_bounded_corpus`, `namedAxiom4_min_countermodel_two`, `maxFiltrationWitness` | Exact 1:1 with explicit `b_K = 128` and `minCM = 2` witnesses |
| Definition 2 (`def:mirage`, `main.tex:597-603`) | `IsKIndistinguishable`, `IsSeparationSize` | Exact 1:1 |
| Proposition 4 (`prop:mirage`, `main.tex:605-611`) | `kIndistinguishable_iff_biconditional_min_countermodel`, `kIndistinguishable_witness_certificate` | Exact 1:1 |
| Proposition 5 (`prop:synthmirage`, `main.tex:731-737`) | `sixWorldPathCert`, `sixWorldPathCert_valid`, `synthesized_late_separation` | Exact 1:1, derived from the general `m ≥ 1` lower bound |
| Lemma 2 (`lem:pathfamily`, `main.tex:751-757`) | `alpha`, `directedPathFrame`, `path_alpha_false_iff`, `path_separates_alpha`, `card_ge_of_separates_alpha`, `alpha_indistinguishable` | Generalizes with full `(2m+1)`-indistinguishability and exact separation size `2m+2` for all `m ≥ 1` |
| Proposition 6 (`prop:bp`, `main.tex:1176-1182`) | `valLe`, `extLe`, `IsRecovered`, `IsFrameCorrespondent`, `correspondence_recovery_sound` | Exact 1:1 |
| Table 6 (`tab:backproj`, `main.tex:1188-1209`) | `LibraryCondition`, `correspondence_{T,D,4,5,B,CD,C4,G}`, `sahlqvist_library_recovered`, `mckinsey_not_recovered_by_library` | Exact 1:1 reusing `Cslib` modal correspondence theorems |

## Upstream `Cslib` Reuse

The formalization preserves the paper's exact 9-constructor syntax (`ModalFormula`) so that AST
node counts (`nodeCount`), modal counts (`modalCount`), and subformula cardinalities match
`main.tex` identically, while bridging cleanly via `ModalFormula.toCslib` and
`KripkeFrame.toCslib` to `Cslib`:

- `Cslib.Logic.Modal.Unimodal.Proposition`, `Cslib.Logic.Modal.Frame`, `Cslib.Logic.Modal.Model`,
  `Cslib.Logic.Modal.Satisfies`, `Cslib.Logic.Modal.Denotation`, `Cslib.Logic.Modal.Axiom`.
- `Cslib.Logic.Modal.Unimodal.{K, T, S4, S5}` and `Cslib.Foundations.Relation.Euclidean.symm_rightEuclidean_iff_trans`
  (bridging `S5` as reflexive-symmetric-transitive vs. reflexive-transitive-Euclidean).
- `Cslib.Logic.Modal.Satisfies.{unimodal_k, d, d_serial, unimodal_five, unimodal_five_rightEuclidean, unimodal_b, unimodal_b_symm, pointTwo, pointTwo_diamond}`
  for Axiom K validity and the `D`, `5`, `B`, and `G` frame correspondences.

## Scope & Structural Notes

- **Structural proof of Proposition 3 (`prop:frontier`)**: Rather than brute-forcing the 44,678
  raw 2-variable formulas, `NNFSmallModel.lean` establishes `constantFree_le_seven_k_frontier`
  structurally for *every* atom type `Atom`: every constant-free modal formula of at most 7 nodes
  is either `K`-valid or refuted on a 2-world frame.
- **All-`m` lower bound for Lemma 2 & Proposition 5**: In addition to constructing the
  `(2m+2)`-world directed-path separation witness (`path_separates_alpha`),
  `Indistinguishability.lean` proves via an alternation-dichotomy counting argument
  (`card_ge_of_separates_alpha`, `alpha_indistinguishable`) that `α_m = (□◇)^m ⊤` and `α_{m+1}`
  are `(2m+1)`-indistinguishable with exact separation size `2m+2` for every `m ≥ 1`.
- **Complexity model in Proposition 2 (`prop:cert`)**: `Certificates.lean` proves both exact
  `|φ| · n` per-world row operations (`evalExplicitSetRowOps_eq`) and at most `|φ| · n²` scalar
  operations (`evalExplicitSetScalarOps_le`) for explicit recursive satisfaction checking of a
  certificate, together with full decidability of frame-class membership (`checkFrameClass`).
