# Towards Datalog on Quantum Annealers: Compiling Recursive Logic Programs with Bottom-up Semantics to 2-local Ising Models

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Bruno Rucy Carneiro Alves de Lima, Victor Henrique Cabral Pinheiro,
Evgenii Dolzhkov, and Joseph Haske, *Towards Datalog on Quantum Annealers: Compiling Recursive
Logic Programs with Bottom-up Semantics to 2-local Ising Models* (`arXiv:2608.04645`).

All definitions, stage preservation lemmas (Lemmas 1–3), Ising encoding and end-to-end
correspondence theorems (Theorems 1–2), gate-table characterizations (Table 1), 2-locality
extraction, finite ground-state existence, ancilla-tie non-uniqueness, and running paper examples
are verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Towards Datalog on Quantum Annealers: Compiling Recursive Logic Programs with Bottom-up Semantics to 2-local Ising Models*
- **Author(s)**: Bruno Rucy Carneiro Alves de Lima, Victor Henrique Cabral Pinheiro, Evgenii Dolzhkov, Joseph Haske
- **Copyright**: Copyright for this paper by its authors (2026). Use permitted under Creative Commons License Attribution 4.0 International (CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.04645 (`arXiv:2608.04645v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2608_04645` and are re-exported by
`Papers/arxiv_2608_04645.lean`:

- **`Papers/arxiv_2608_04645/Datalog.lean`**: Datalog signatures, terms, atoms, ground atoms,
  Herbrand interpretations, range-restriction (`Safe`), safe rules and programs, valuations and
  groundings, Herbrand models (`IsModel`), minimal Herbrand model (`minimalModel`), immediate
  consequence operator (`immediateConsequence`), Knaster–Tarski least fixpoint
  (`minimalModel_coe_eq_lfp`), finite bottom-up fixpoint iteration (`minimalModel_eq_iterate`,
  reusing `CslibFrontier.Foundations.Order.FiniteFixedPoint.OrderHom.iterate_card_bot_eq_lfp`),
  and EDB absorption (`minimalModel_edb_absorb`).
- **`Papers/arxiv_2608_04645/Binarization.lean`**: Stage 1 ($\mathcal{C}_1 : \mathcal{P} \to \mathcal{P}^{\mathrm{bin}}$)
  binary rules/programs (`BinaryRule`, `BinaryProgram`), fuel-bounded fresh auxiliary supplies
  (`AuxSupply`), split budget (`C1.excess`), right-to-left binarization (`C1.binarizeOrdered`,
  `C1.run`), single-split conservative extension (`C1.minimalModel_split`), and Lemma 1
  (`C1.correct`).
- **`Papers/arxiv_2608_04645/Grounding.lean`**: Stage 2 ($\mathcal{C}_2 : \mathcal{P}^{\mathrm{bin}} \to \mathcal{P}^{\mathrm{gnd}}$)
  ground binary rules/programs (`GroundBinaryRule`, `GroundBinaryProgram`), relevant Herbrand base
  (`C2.relevantBase`, `C2.binRelevantBase`), occurring atoms (`C2.programAtoms`), unrestricted and
  relevant grounding (`C2.fullGnd`, `C2.run`, `C2.runWithEDB`), full-grounding model equivalence
  (`C2.isModel_fullGnd_iff`), one-step closure equality (`C2.oneStep_closure_eq`), and Lemma 2
  (`C2.correct`, `C2.correct_edb`, `C2.correct_edb_empty`).
- **`Papers/arxiv_2608_04645/MinOnes.lean`**: Stage 3 ($\mathcal{C}_3 : \mathcal{P}^{\mathrm{gnd}} \to \mathrm{CNF}$)
  Horn CNF encoding (`C3.ruleToClause`, `C3.run`) reusing `Cslib.Logic.PL.Literal`,
  `Cslib.Logic.PL.ClauseSet`, and `Cslib.Logic.PL.ClauseSet.Sat` from
  `CslibFrontier.Logics.Propositional.ClauseSet.Basic`, Min-Ones SAT (`IsMinOnes`), and Lemma 3
  (`C3.sat`, `C3.minOnes`, `C3.sat_edb`, `C3.minOnes_edb`).
- **`Papers/arxiv_2608_04645/Ising.lean`**: Stage 4 ($\mathcal{C}_4 : \Phi \to \mathbb{R}^V \times \mathbb{R}^{V \times V}$)
  Ising models (`C4.Model`, `IsGroundState`, `IsTwoLocal`, `IsTwoLocalUpperTri`,
  `IsTwoLocal.toUpperTri`), finite ground-state existence (`exists_groundState`), Table 1 gate
  energies (`C4.factGate`, `C4.imply1Gate`, `C4.imply2Gate`) and canonical clause energy
  (`C4.clauseEnergy`), integer and physical rational Hamiltonians (`C4.run`, `C4.hamiltonian`),
  Theorem 1 (`C4.encode`, `C4.encode_hamiltonian`), 2-locality (`C4.twolocal`,
  `C4.twolocal_hamiltonian`), ancilla-tie energy invariance (`C4.energy_update_ancilla_of_tie`),
  and Theorem 2 (`C4.pipeline_correct_edb`, `C4.pipeline_correct_relevant`,
  `C4.pipeline_correct_relevant_edb`, `C4.pipeline_correct_atoms`, `C4.pipeline_correct_aux`).
- **`Papers/arxiv_2608_04645/Examples.lean`**: Constructive `AuxSupply` (`Examples.mkAuxSupply`)
  and concrete non-vacuity witnesses for all running examples in the paper: cycle foundedness
  (`Examples.cycle_hamiltonian_values`, `Examples.cycle_groundState_empty`), ancilla-tie
  non-uniqueness (`Examples.ancilla_tie_nonunique_groundState`), 4-body-atom binarization and full
  4-stage pipeline witness (`Examples.binEx_ordered_splits`, `Examples.binEx_end_to_end_witness`),
  and transitive closure `tc_path(4)` (`Examples.tc_minimalModel`, `Examples.tc_grounding_counts`,
  `Examples.tc_groundState_correspondence`).

## Upstream Libraries Reused

- `CslibFrontier.Foundations.Order.FiniteFixedPoint` (`OrderHom.iterate_card_bot_eq_lfp`) for
  finite-step bottom-up convergence of the immediate consequence operator $T_P$.
- `CslibFrontier.Logics.Propositional.ClauseSet.Basic` (`Cslib.Logic.PL.Literal`,
  `Cslib.Logic.PL.ClauseSet`, `Cslib.Logic.PL.ClauseSet.Sat`) for propositional Horn CNF
  satisfaction in Stage 3.
- `Mathlib` finite sets, `Fintype`, `OrderHom.lfp`, and rational/integer arithmetic.

## Correspondence with `arXiv:2608.04645`

| Source label (`main.tex`:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| §2.1–2.2 Bottom-up fixpoint (`main.tex:195-213`) | `minimalModel_coe_eq_lfp`, `minimalModel_eq_iterate` | Finite signature `S : Signature` (bundling finite `Pred`/`Const` and decidable equality); matches finite Herbrand base of §2.1 | `minimalModel P E` equals Knaster–Tarski `OrderHom.lfp` of `immediateConsequenceSet P E` and finite iterate `T_P^[|GroundAtom S|] E` | `Signature`, `Rule`, `Program`, `minimalModel`, `immediateConsequence`, `CslibFrontier` `OrderHom.iterate_card_bot_eq_lfp` | Non-vacuously inhabited on `tc_path(4)` and `binExProg`; zero extra assumptions | `FAITHFUL` |
| Appendix A EDB absorption (`main.tex:604-606, 1102-1104`) | `minimalModel_edb_absorb` | Generalizes Appendix A by dropping `[Nonempty Grounding]` via rule-scoped valuations `Valuation S r.vars` | `minimalModel (P ∪ edbRules D) ∅ = minimalModel P D` | `Program`, `Interpretation`, `edbRules`, `minimalModel` | Rule-scoped valuations agree with total groundings on nonempty universes (`Rule.satisfies_iff_forall_grounding`); exercised in `Examples.binEx_end_to_end_witness` | `GENERALIZES` |
| Lemma 1 (`lem:bin`, `app:c1-correct`, `main.tex:300-305, 1062-1066`) | `C1.correct` | Exact match: `supply : AuxSupply isAux K`, `hP` (program avoids aux), `hE` (EDB avoids aux), `hK : C1.excess P ≤ K` | `C1.restrictNonAux isAux (minimalModel (C1.run supply P hP hK).toProgram E) = minimalModel P E` | `AuxSupply`, `C1.excess`, `C1.restrictNonAux`, `C1.run`, `BinaryProgram.toProgram` | Fresh-name supply constructively inhabited via `Examples.mkAuxSupply`; genuinely consumes 2 splits in `Examples.binEx_end_to_end_witness` | `FAITHFUL` |
| §3.1 4-body-atom example (`main.tex:290-298`) | `C1.run_toProgram_of_binary`, `C1.binarizeOrdered_four`, `Examples.binEx_ordered_splits`, `Examples.binEx_excess_eq_two` | Concrete 4-body-atom rule `Q(X,W) ← S(X,Y), T(Y,Z), U(Z,W), V(W)` and fuel-2 `AuxSupply` | Already-binary programs stay unchanged; 4-body rule folds into 3 rules with `Aux₁(Z,W)` and `Aux₂(Y,W)` and `excess = 2` | `C1.binarizeOrdered`, `Examples.binExSupply`, `Examples.binExRule` | Explicit variable sets `{2,3}`, `{1,3}`, `{0,3}` and split count verified by proof | `FAITHFUL` |
| Lemma 2 (`lem:gnd`, `app:c2-correct`, `main.tex:370-375, 1072-1073`) | `C2.correct`, `C2.correct_edb`, `C2.correct_edb_empty` | Finite signature `S : Signature`; covers both empty-EDB Appendix A form and arbitrary explicit EDB `D` | `minimalModel (C2.run BP).toProgram ∅ = minimalModel BP.toProgram ∅` and `minimalModel (C2.runWithEDB BP D).toProgram D = minimalModel BP.toProgram D` | `GroundBinaryProgram`, `C2.relevantBase`, `C2.fullGnd`, `C2.run`, `C2.runWithEDB` | Proof follows §3.2 two-step structure (`C2.isModel_fullGnd_iff`, `C2.oneStep_closure_eq`); verified on `tc_path(4)` | `FAITHFUL` |
| §3.2 `tc_path(4)` grounding example (`main.tex:214-219, 355-368`) | `Examples.tc_minimalModel`, `Examples.tcExpectedModel_card`, `Examples.tc_grounding_counts` | Concrete 4-node path `Edge(0,1), Edge(1,2), Edge(2,3)` with `tcRule1`, `tcRule2` | Minimal model has 9 facts; `relevantBase` has 19 atoms; `C2.runWithEDB` produces 18 ground rules | `Examples.tcBinProg`, `Examples.tcEDB`, `Examples.tcExpectedModel`, `C2.relevantBase`, `C2.runWithEDB` | Exact counts `9`, `19`, `18` verified on actual Stage 2 output | `FAITHFUL` |
| Lemma 3 (`lem:minones`, `app:c3-sat`, `app:c3-minones`, `main.tex:419-424, 1079-1087`) | `C3.sat`, `C3.minOnes`, `C3.sat_edb`, `C3.minOnes_edb` | Any `GroundBinaryProgram S` (and arbitrary EDB `D` in `*_edb` companions) | `Sat I (C3.run P) ↔ IsModel P.toProgram ∅ I` and `IsMinOnes (C3.run P) (minimalModel P.toProgram ∅)` | `Cslib.Logic.PL.ClauseSet`, `Cslib.Logic.PL.ClauseSet.Sat`, `C3.run`, `Sat`, `IsMinOnes` | Direct delegation to `CslibFrontier` propositional clause-set satisfaction (`Sat` / `sat_iff`, delegating directly to `Cslib.Logic.PL.ClauseSet.Sat`); strict cardinality minimality | `FAITHFUL` |
| Table 1 Gate energies (`tab:gates`, `main.tex:450-506`) | `C4.factGate_spec`, `C4.imply1Gate_spec`, `C4.imply2Gate_ge_floor`, `C4.imply2Gate_violated`, `C4.imply2Gate_opt`, `C4.imply2Gate_ancilla_tie_left`, `C4.imply2Gate_ancilla_tie_right` | All Boolean spin assignments for Fact, `1`-IMPLY, and `2`-IMPLY (with ancilla `z`) | Exact floors `-5`, `-1`, `-2`; gaps `Δ = 10, 4, 4`; violations `+5`, `+3`, `+2`; ancilla tie at `h = T` and exactly one true body atom | `spinVal`, `C4.factGate`, `C4.imply1Gate`, `C4.imply2Gate`, `C4.clauseEnergy` | Exhaustive truth-table verification over all spin assignments; canonical symmetric `clauseEnergy` | `FAITHFUL` |
| Theorem 1 (`thm:ising`, `app:c4-encode`, `main.tex:539-547, 1093-1096`) | `C4.encode`, `C4.encode_hamiltonian`, `C4.isGroundState_hamiltonian_one_iff` | Exact Appendix A binders (`hN : \|M\| ≤ N`, `hW : N < W`, `IsGroundState`) plus general `ε > 0, W > 0, ε * N < 4 * W` on physical `C4.hamiltonian` | Every ground state satisfies `σ (.inl g) = true ↔ g ∈ minimalModel P.toProgram ∅`; integer `C4.run` and physical `ε = 1` Hamiltonian share identical ground states | `C4.run`, `C4.hamiltonian`, `IsGroundState`, `C4.optConfig` | Physical Hamiltonian differs from `C4.run` by exact constant `-\|GroundAtom S\| / 2` (`C4.hamiltonian_one_eq_energy_sub`); exercised on `cycleProg`, `tieProg`, `tc_path(4)` | `GENERALIZES` |
| §3.5 Cycle foundedness & ancilla tie (`main.tex:566-578, 599-601`) | `Examples.cycle_models`, `Examples.cycle_hamiltonian_values`, `Examples.cycle_groundState_empty`, `C4.energy_update_ancilla_of_tie`, `Examples.ancilla_tie_nonunique_groundState` | Cycle `p ← q, q ← p` at `W = 3, ε = 1`; tying program `{a ←, h ←, h ← a, b}` at `W = 4` | `H(∅) = -7`, `H({p,q}) = -5`, unique atom projection `∅`; two distinct ground states `σ₁ ≠ σ₂` with equal atom projections | `Examples.cycleProg`, `Examples.tieProg`, `C4.hamiltonian`, `C4.energy_update_ancilla_of_tie` | Exact rational energies `-7` and `-5` and concrete `σ₁ ≠ σ₂` witness verified | `FAITHFUL` |
| 2-locality & ground-state existence (`app:c4-twolocal`, `app:nonvacuity-exists-groundstate`, `main.tex:225-231, 1139-1160`) | `C4.twolocal`, `C4.twolocal_hamiltonian`, `IsTwoLocal.toUpperTri`, `exists_groundState` | Any `GroundBinaryProgram S` and weight `W` (and `[Finite ι]` for `exists_groundState`, dropping `[DecidableEq ι]`) | `C4.run` and `C4.hamiltonian` are 2-local over `GroundAtom S ⊕ Clause S`, convertible to strict upper-triangular couplings; every finite Ising model has a ground state | `IsTwoLocal`, `IsTwoLocalUpperTri`, `C4.Model`, `IsGroundState` | Exact `c₀, η, J` witnesses constructed compositionally; strictly generalizes `exists_groundState` to `[Finite ι]` | `GENERALIZES` |
| Theorem 2 (`thm:correspondence`, `app:c4-pipeline-correct-edb`, `app:c4-pipeline-correct-relevant`, `main.tex:591-602, 1110-1136`) | `C4.pipeline_correct_edb`, `C4.pipeline_correct_relevant`, `C4.pipeline_correct_relevant_edb`, `C4.pipeline_correct_atoms`, `C4.pipeline_correct_aux`, `Examples.binEx_end_to_end_witness`, `Examples.tc_groundState_correspondence` | Exact match to Appendix A (`supply`, `hP`, `hK`, `hN`, `hW`, `hs`, `hg`), dropping `[Nonempty Grounding]` via rule-scoped valuations; static weights `W = \|relevantBase\| + 1` and `W = \|programAtoms\| + 1` discharged automatically | For every non-auxiliary `g`, `σ (.inl g) = true ↔ g ∈ minimalModel P D`; every auxiliary atom is also pinned to its value in the binarized ground minimal model | `C1.run`, `C2.run`, `C3.run`, `C4.run`, `C2.relevantBase`, `C2.programAtoms` | End-to-end joint non-vacuity verified on `binExProg` (genuinely consuming 2 aux names, both `true` and `false` atoms) and `tc_path(4)` at `W = 20` | `GENERALIZES` |

## Implementation & Modeling Notes

All mathematical claims of `arXiv:2608.04645` hold as stated. Three small modeling
generalizations were adopted relative to the Appendix A snapshot:

1. **Rule-scoped valuations without positive-arity or nonempty-grounding assumptions**:
   Following Section 2.1 and Section 3.2 of `main.tex` ($\theta : \mathrm{vars}(r) \to \mathfrak{U}$),
   `Rule.Satisfies` quantifies over rule-scoped valuations `Valuation S r.vars`. This supports
   0-ary propositional predicates directly (as in the Section 3.5 cycle example `p ← q, q ← p`)
   and removes the `[Nonempty Grounding]` hypothesis from `minimalModel_edb_absorb` and
   `C4.pipeline_correct_edb`, while `Rule.satisfies_iff_forall_grounding` proves exact equivalence
   with total groundings `Grounding S := S.Var → S.Const` whenever `[Nonempty S.Const]`.
2. **Positive definite Horn rules**: The unused `negBody` field shown in the Appendix A `Rule`
   listing is omitted since the compiler treats positive definite Datalog programs exclusively.
3. **Order-independent `2`-IMPLY clause energy**: `C4.clauseEnergy` computes the `2`-IMPLY gate
   symmetrically over the two-element negative-atom set via `∑ b ∈ neg, s_b` and
   `∏ b ∈ neg, s_b`, avoiding any arbitrary ordering of `{l, r}` while agreeing identically with
   Table 1 (`C4.clauseEnergy_ruleToClause_two`).
