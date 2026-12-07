# From High-Level Types to Low-Level Monitors: Synthesizing Verified Runtime Checkers for MAVLink

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the formal session-type syntax, algorithmic well-formedness
decision procedures, Meta-F* extraction/reification semantics, direct C guard translation,
synthesized flat FSM monitor semantics, and MAVLink Mission Upload case study from *Platum*
(`arXiv:2604.03886`).

All definitions and theorems live inside `namespace Papers.arxiv_2604_03886`, build without
`sorry`, and depend solely on **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), reusing canonical transition-system and relation carriers from `Cslib`
(`Cslib.LTS`, `Cslib.HasTau`, `Cslib.LTS.TraceEq`, `Relation.Acyclic`, `List.IsChainFromTo`)
and `Mathlib`.

## Source & Attribution

- **Title**: *From High-Level Types to Low-Level Monitors: Synthesizing Verified Runtime Checkers for MAVLink*
- **Author(s)**: Arthur Amorim, Paul Gazzillo, Max Taylor, Lance Joneckis
- **Copyright**: Copyright © 2026 Arthur Amorim, Paul Gazzillo, Max Taylor, Lance Joneckis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.03886 (`arXiv:2604.03886v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers the complete formal and algorithmic core of `arXiv:2604.03886`
(Sections 1, 2.2, 3, and 4, together with the MAVLink Mission Upload protocol from Figure 2,
Listing 2, Listing 4, and Section 5.1):

- Global Refined Multiparty Session Type (RMPST) syntax, quantifier-free arithmetic/boolean
  refinement expressions, valuation semantics, substitution, and Intermediate Representation (IR)
  graphs (`Syntax.lean`).
- All four reflective boolean decision procedures of Section 3.3 — Label Uniqueness (Listing 3),
  Guarded Recursion, Global Progress, and Session Fidelity — with exact soundness-and-completeness
  (`↔`) theorems and four independence/sharpness witnesses (`WellFormedness.lean`).
- Meta-F* binder extraction $\mathcal{E}(b)$, reification $\mathcal{R}(\phi)$, and AST-to-IR
  graph compilation `extractIRGraph` preserving all four well-formedness invariants and
  $\varepsilon$-acyclicity (`Extraction.lean`).
- Context-sensitive direct C guard translation $\mathcal{T}(t, \Gamma)$ separating local payload
  fields (`payload.v`) from persistent monitor context (`mon->ctx.v`), semantic preservation
  across the F*-to-C pipeline, and exact Figure 3 verification (`Translation.lean`).
- Synthesized flat C FSM monitor operational semantics expressed on `Cslib.LTS`, establishing
  determinism (`Cslib.LTS.Deterministic`), closedness (`Cslib.LTS.MTrInv`), structural progress,
  bounded $\varepsilon$-reduction termination, weak trace soundness (`Cslib.LTS.SMTr`), exact
  flat trace equivalence (`Cslib.LTS.TraceEq`), and $O(1)$ telemetry pre-filter transparency
  (`Monitor.lean`).
- End-to-end MAVLink Mission Upload protocol verification: well-formedness, Listing 4 C guard
  rendering, valid $N$-waypoint upload acceptance for all $1 \le N < 65535$ (including $N = 100$),
  ArduPilot stealthy truncated-upload rejection, out-of-order sequence rejection, early `ERROR`
  acknowledgement acceptance, and formal analysis of the Figure 2 vs. Listing 2 loop bound
  (`MAVLink.lean`).

Empirical ArduPilot SITL simulation measurements (Section 5, Table 1 RSS and latency numbers),
external Python XML transpilation, and platform-specific C/FFI binary ABI details are outside
the scope of formal proof.

## Module Overview

| Module | Contents | Source Reference |
| :--- | :--- | :--- |
| `Papers/arxiv_2604_03886/Syntax.lean` | `BaseType`, `ArithExpr`, `RefProp`, `evalArith`, `evalRefProp`, `subst`, `GlobalType`, `ChoiceBranch`, `IRGraph`, `IRGraph.EpsStep` | §3.1--3.3 (`main.tex:353-374, 412-474`) |
| `Papers/arxiv_2604_03886/WellFormedness.lean` | `hasDuplicates`, `checkUniqueLabels`, `checkUniqueGlobal`, `checkGraphUniqueLabels`, `checkGuardedGlobal`, `checkGuarded`, `checkEpsAcyclic`, `checkProgress`, `checkValid`, `checkWellFormed`, sharpness witnesses | §3.3, Listing 3 (`main.tex:406-478`) |
| `Papers/arxiv_2604_03886/Extraction.lean` | `FStarTerm`, `FStarBinder`, `reifyArith`, `reifyProp`, `extractBinder`, `extractIRGraph`, structural preservation theorems | §4.1 (`main.tex:488-518`) |
| `Papers/arxiv_2604_03886/Translation.lean` | `VarContext`, `mergedEnv`, `CLoc`, `CArithExpr`, `CBoolExpr`, `translateArith`, `translateProp`, `translatePropToCString`, Figure 3 witness | §4.2, Fig. 3 (`main.tex:520-582`) |
| `Papers/arxiv_2604_03886/Monitor.lean` | `SynthesizedMonitor`, `irLTS`, `irFlatLTS`, `monitorLTS`, `monitorStep`, `monitorRun`, `preFilterRun`, determinism, closedness, progress, trace soundness, `TraceEq` | §4.2--4.3, Listing 4 (`main.tex:584-641`) |
| `Papers/arxiv_2604_03886/MAVLink.lean` | `mavlinkMissionUpload`, `mavlinkFlatIR`, `listing4_mission_count_guard`, valid upload acceptance, ArduPilot attack rejection, Figure 2 vs. Listing 2 note | §1, §2.2, §3.2, §5.1 (`main.tex:183-203, 278-295, 373-400, 593-616, 673`) |
| `Papers/arxiv_2604_03886.lean` | Public package re-export umbrella | — |

## Main Formalized Results

- **Check 1 (Label Uniqueness, `main.tex:421-448`, Listing 3):**
  - `Papers.arxiv_2604_03886.checkUniqueLabels_eq_true_iff` and `checkUniqueLabels_eq_true_iff_index`
  - `Papers.arxiv_2604_03886.checkUniqueGlobal_branch_disjoint` ($L_i \cap L_j = \emptyset$ for $i \neq j$)
  - `Papers.arxiv_2604_03886.checkGraphUniqueLabels_branch_unique`
- **Check 2 (Guarded Recursion, `main.tex:451-458`):**
  - `Papers.arxiv_2604_03886.checkGuardedGlobal_eq_true_iff`
  - `Papers.arxiv_2604_03886.checkGuarded_eq_true_iff`
  - `Papers.arxiv_2604_03886.checkEpsAcyclic_eq_true_iff` (via `Relation.Acyclic`)
- **Check 3 (Global Progress, `main.tex:461-466`):**
  - `Papers.arxiv_2604_03886.checkProgress_eq_true_iff`
- **Check 4 (Session Fidelity, `main.tex:469-474`):**
  - `Papers.arxiv_2604_03886.checkValid_eq_true_iff`
  - `Papers.arxiv_2604_03886.checkWellFormed_eq_true_iff`
- **Extraction & Compilation (`main.tex:488-518`):**
  - `Papers.arxiv_2604_03886.reifyArith_sound`, `reifyProp_sound`, `extractBinder_sound`
  - `Papers.arxiv_2604_03886.extractIRGraph_uniqueLabels_iff`, `extractIRGraph_epsAcyclic`,
    `extractIRGraph_guarded`, `extractIRGraph_progress`, `extractIRGraph_valid`,
    `extractIRGraph_wellFormed`
- **Direct C Translation (`main.tex:520-582`):**
  - `Papers.arxiv_2604_03886.translatePropToCString_and`, `translatePropToCString_or`,
    `translatePropToCString_eq`, `translatePropToCString_not`,
    `translateArithToCString_var_local`, `translateArithToCString_var_ctx`
  - `Papers.arxiv_2604_03886.evalCArith_translateArith`, `evalCBool_translateProp`,
    `evalCBool_of_reifyProp`, `evalCBool_of_extractBinder`
  - `Papers.arxiv_2604_03886.figure4_reification_and_translation` (verifying compiled Figure 3)
- **Monitor Soundness & Pre-Filter (`main.tex:584-641`):**
  - `Papers.arxiv_2604_03886.monitorLTS_deterministic`, `irFlatLTS_deterministic`
  - `Papers.arxiv_2604_03886.irLTS_validConfig_mTrInv`, `monitorLTS_validConfig_mTrInv`
  - `Papers.arxiv_2604_03886.monitorStepComm_refinement_sound`, `monitorStep_refinement_sound`
  - `Papers.arxiv_2604_03886.monitorLTS_reachable_progress`
  - `Papers.arxiv_2604_03886.resolveInternal_quiescent_of_acyclic`
  - `Papers.arxiv_2604_03886.monitorRun_trace_sound`, `monitorLTS_traceEq_irFlatLTS`
  - `Papers.arxiv_2604_03886.preFilterRun_eq_monitorRun_filter`
- **MAVLink Case Study (`main.tex:183-203, 278-295, 373-400, 593-616, 673`):**
  - `Papers.arxiv_2604_03886.mavlinkMissionUpload_wellFormed`, `mavlinkFlatIR_wellFormed`,
    `mavlinkFlatIR_traceEq`
  - `Papers.arxiv_2604_03886.listing4_mission_count_guard`
  - `Papers.arxiv_2604_03886.mavlink_valid_mission_accepted`,
    `Papers.arxiv_2604_03886.mavlink_valid_100_waypoints_accepted`
  - `Papers.arxiv_2604_03886.mavlink_stealthy_attack_rejected`,
    `Papers.arxiv_2604_03886.mavlink_out_of_order_rejected`,
    `Papers.arxiv_2604_03886.mavlink_early_error_ack_accepted`

## Formalization Notes

1. **Loop-bound discrepancy between Figure 2 (`main.tex:284`) and Listing 2 (`main.tex:389`):**
   In `arXiv:2604.03886`, Figure 2 (`main.tex:284`) writes the $\mu$-binder refinement as
   $\mu.\mathbf{T}(\mathit{curr} : \mathbb{Z}\{0 \le \mathit{curr} \land \mathit{curr} < n\})$
   while `MISSION_ACK` (`main.tex:289`) requires $\texttt{type}(ack) = \texttt{ERROR} \lor \mathit{curr} = n$.
   Under the strict upper bound $\mathit{curr} < n$, the final recursive jump $\mathbf{T}(\mathit{curr} + 1)$
   when $\mathit{curr} = n - 1$ violates the $\mu$-binder invariant, so `MISSION_ACK(SUCCESS)` is
   unreachable from the initial state; this is formally proved in
   `Papers.arxiv_2604_03886.mavlinkFig2_success_ack_unreachable`. Listing 2 (`main.tex:389`)
   writes `0 <= curr && curr <= cnt`, which resolves the boundary condition and enables every
   compliant $N$-waypoint upload ($1 \le N < 65535$) to complete successfully
   (`Papers.arxiv_2604_03886.mavlink_valid_mission_accepted`).

2. **Reserved `"RECUR"` exemption in Check 1 (`main.tex:425` vs. Listing 3 `main.tex:430-441`):**
   Listing 3's `has_duplicates` explicitly skips duplicates equal to `"RECUR"` (`hd <> "RECUR"`),
   whereas the display formula on `main.tex:425` writes $L_i \cap L_j = \emptyset$ without
   mentioning `"RECUR"`. Our formalization implements Listing 3 verbatim and states the exact
   equivalence (`checkUniqueLabels_eq_true_iff`, `checkUniqueGlobal_branch_disjoint`) for all
   non-`"RECUR"` labels, paired with the concrete witness
   `Papers.arxiv_2604_03886.checkUniqueLabels_allows_repeated_recur`.

3. **Non-empty internal paths in Check 2 (`main.tex:452-455`):**
   The display formula on `main.tex:455` writes $\nexists\,\text{path} : X \xrightarrow{\epsilon^*} X$.
   Since the reflexive-transitive closure $\epsilon^*$ trivially includes the 0-step path
   $X \to^0 X$, the surrounding text (`main.tex:452-454`) clarifies that guarded recursion rules
   out non-empty internal paths from a $\mu$-binder back to itself ($\epsilon^+$). We formalize
   this using `Relation.TransGen` and `Cslib`'s `Relation.Acyclic` (`checkGuarded_eq_true_iff`,
   `checkEpsAcyclic_eq_true_iff`).

4. **Operator coverage in $\mathcal{T}(t, \Gamma)$ (`main.tex:527-534` vs. §3.1 and Figure 3):**
   The display equations on `main.tex:527-534` show the boolean connectives, equality, and
   variable resolution, while §3.1 (`main.tex:364`), Figure 3 (`main.tex:540-582`), and
   Listing 4 (`main.tex:603`) also use arithmetic (`+`, `-`, `*`, `/`) and relational
   (`<`, `<=`, `>`, `>=`, `!=`) operators. Our `translateArith` / `translateProp` and C printer
   cover the full operator set uniformly, reproduce Figure 3 verbatim
   (`Papers.arxiv_2604_03886.figure4_reification_and_translation`), and in
   `Papers.arxiv_2604_03886.listing4_mission_count_guard` render the parenthesized form
   `((payload.count >= 1) && (payload.count < 65535))` matching $\mathcal{T}$ and Figure 3
   rather than Listing 4's unparenthesized shorthand `payload.count >= 1 && payload.count < 65535`.

5. **Monitor trace soundness (`main.tex:631-634`):**
   Section 4.3 states monitor trace inclusion informally and defers a formal C-level soundness
   proof to future work. At the level of our formalized C guard AST and flat FSM transition
   semantics, `Papers.arxiv_2604_03886.monitorRun_trace_sound` establishes weak trace inclusion
   in `Cslib.LTS.SMTr`, and `Papers.arxiv_2604_03886.monitorLTS_traceEq_irFlatLTS` establishes
   exact trace equivalence (`Cslib.LTS.TraceEq`) for flat deterministic monitors.

## Upstream Libraries Reused

- `Cslib.Foundations.Relation.Defs` (`Relation.Acyclic`)
- `Cslib.Foundations.Data.List.IsChainFromTo` (`List.IsChainFromTo`, `List.IsChainFromTo.exists_nodup`)
- `Cslib.Foundations.Semantics.LTS.Basic` (`Cslib.LTS`, `Cslib.LTS.MTr`, `Cslib.LTS.TrInv`,
  `Cslib.LTS.MTrInv`, `Cslib.LTS.mtrInv_of_trInv`, `Cslib.LTS.Deterministic`)
- `Cslib.Foundations.Semantics.LTS.HasTau` (`Cslib.HasTau`, `Cslib.LTS.τSTr`, `Cslib.LTS.STr`,
  `Cslib.LTS.SMTr`)
- `Cslib.Foundations.Semantics.LTS.TraceEq` (`Cslib.LTS.TraceEq`, `Cslib.LTS.HomTraceEq`)
- `Mathlib.Data.List.Nodup`, `Mathlib.Data.List.Dedup`, `Mathlib.Data.List.Perm.Basic`
