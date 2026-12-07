# Separation Logic for Verifying Physical Collisions of CNC Programs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Yeonseok Lee, *"Separation Logic for Verifying Physical Collisions of CNC Programs"* (`arXiv:2605.10437v1`).

Every definition, inference rule, compilation soundness proof, case study, concurrent adequacy theorem, and 5-axis kinematic result in `main.tex` is formalized inside `namespace Papers.arxiv_2605_10437` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero custom axioms, and zero megatheorems. Five edge-case discrepancies identified during formalization (in the general `G01` postcondition, the desugared `G01` clearing loop, total vs. footprint-local operational semantics for the Frame Rule, the trailing `V_cut` clearing loop in sequential compilation, and the 5-axis `G01` material-removal rule) are documented collegially in [`## Formalization Notes`](#formalization-notes), each paired with a compiling counterexample theorem and a sharp repaired theorem.

## Source & Attribution

- **Title**: *Separation Logic for Verifying Physical Collisions of CNC Programs*
- **Author(s)**: Yeonseok Lee
- **Copyright**: Copyright © 2026 Yeonseok Lee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.10437 (`arXiv:2605.10437v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Organization

All declarations live under `namespace Papers.arxiv_2605_10437` across six standalone leaf modules (import concrete leaves directly):

| Module | Paper Sections | Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2605_10437/Geometry.lean` | §§3–4 (Eqs. (1)–(7)) | Discrete `ℤ³` voxel grid, Chebyshev safety box `B_ε`, Cartesian `path_box`, integer 3D Bresenham `path_lin`, multiplier discretization `S_grid`, and Minkowski swept volumes. |
| `Papers/arxiv_2605_10437/SpatialHeap.lean` | §§6.1, 6.8, 6.10, 8.1 (Eqs. (10), (13), (14)) | `Finmap`-backed Spatial Heap, occupancy states `Status` and `DualStatus`, satisfaction relations `h ⊨ P`, iterated separating conjunction, Spatial Disjointness & Collision Axiom, and multi-heap union. |
| `Papers/arxiv_2605_10437/Semantics.lean` | §§6.2–6.10 (Eqs. (8)–(12)) | Zero-store target language `Cmd`, footprint-local big-step `Eval`, Frame Rule, Rule of Consequence, `G00`/`G01` reductions and inference rules, non-vacuity witness, and 5 counterexamples. |
| `Papers/arxiv_2605_10437/Compiler.lean` | §§4.1, 5, 7 | Raw G-code syntax, Store exhaustion, `Compile_Program` and `C_seq` soundness, trailing-`V_cut` counterexample, §5.3 1D Trace Example, and §7 Case Study (Scenarios A and B). |
| `Papers/arxiv_2605_10437/Concurrency.lean` | §8 (Eqs. (15)–(16)) | Small-step interleaving Concurrent Separation Logic with mutual-exclusion locks, Parallel Composition Rule, Critical Region Rule, Adequacy Theorem, and §8.4 Scenario C. |
| `Papers/arxiv_2605_10437/MultiAxis.lean` | §9 (Eqs. (17)–(22)) | Table-Table `SO(3)` rotation matrices `R_A, R_B, R_C`, rotational stock sweep finiteness, `90°` C-axis sweep analysis, 5-axis dual-motion `G00`/`G01` rules, and §9.3 counterexamples. |

## Paper-to-Lean Correspondence

All Lean identifiers below are in `namespace Papers.arxiv_2605_10437`.

| Source Item (`main.tex`) | Lean Declaration(s) | Notes |
| :--- | :--- | :--- |
| §3.1 Eq. (1) `main.tex:237`: Safety box `B_ε` | `chebyshevNorm`, `safetyBox`, `mem_safetyBox_iff`, `card_safetyBox` | Proves `c ∈ B_ε ↔ ‖c‖∞ ≤ ε` and `\|B_ε\| = (2ε + 1)³`. |
| §§3.3–3.4 Eqs. (2)–(3) `main.tex:247-259`: 3D Bresenham `path_lin` | `bresenham3DList`, `pathLin`, `start_mem_pathLin`, `target_mem_pathLin`, `card_pathLin`, `bresenham3DList_step_chebyshev`, `pathLin_subset_pathBox`, `pathLin_xAxis` | Purely integer 3D Bresenham trajectory with endpoint, exact cardinality, 26-connectivity, box-containment, and 1D exactness proofs. |
| §3.5 Eq. (4) `main.tex:277`: Box path `path_box` | `voxelMin`, `voxelMax`, `pathBox`, `mem_pathBox_iff`, `start_mem_pathBox`, `target_mem_pathBox`, `pathBox_symm`, `pathBox_xAxis` | Exact closed axis-aligned bounding box in `ℤ³`. |
| §4.1–§4.2 Eq. (5) `main.tex:286-308`: Raw G-code, Store `s`, and `S_grid` | `AxisExpr`, `Store`, `RawCmd`, `gridScale1D`, `gridScale`, `gridScaleFinset`, `gridScale1D_intCast`, `gridScale1D_mono` | Static variable store (`String → ℝ`) alongside `pos : Voxel` and floor multiplier discretization `⌊x · μ⌋` (see Note 6). |
| §4.3 Eqs. (6)–(7) `main.tex:317-325`: Minkowski sum & swept volume | `minkowskiSum`, `sweptVolume`, `expandedTool`, `start_footprint_subset_pathLin_swept`, `target_footprint_subset_pathLin_swept`, `start_footprint_subset_pathBox_swept`, `target_footprint_subset_pathBox_swept`, `pathLin_swept_subset_pathBox_swept`, `tool_subset_expandedTool` | Defined via Mathlib's pointwise `Finset` addition (`A + B`). |
| §5.1–§5.2 `main.tex:398-485`: `Compile_Program` and `C_seq` | `ParserState`, `CompiledTriple`, `compileSeq`, `compileProgram`, `CompileSafe`, `compileSeq_sound`, `compileProgram_sound`, `counterexample_compileSeq_trailing_cut_overwrite` | Compiles raw G-code into verified zero-store Separation Logic triples (see Note 4). |
| §5.3 `main.tex:487-530`: 1D Machining Trace Example | `trace1DWorkspace`, `trace1DProg`, `trace1D_empty`, `trace1D_valid` | End-to-end verification of `G00 X1; G01 X3 F100` on `W = {0, …, 4}`. |
| §6.1 `main.tex:539-592`: Spatial Heap & satisfaction relations | `Status`, `SpatialHeap`, `heapDisjoint`, `heapUnion`, `emp`, `pointsTo`, `region`, `sepConj`, `pure`, `entails`, `iterSepConj`, `region_iff_iterSepConj`, `region_union_of_disjoint` | `Finmap`-backed partial heap with commutative-monoid laws and `ℛ(C, θ) ↔ ⊛_{c ∈ C} (c ↦ θ)`. |
| §§6.2–6.6 `main.tex:595-680`: Target language, triples, and `G00`/`G01` reductions | `Cmd`, `Eval`, `ValidTriple`, `eval_deterministic`, `eval_total`, `eval_frame_ok`, `g00Reduction`, `g00_reduction_equiv`, `g01RepairedReduction`, `g01_repaired_reduction_equiv` | Footprint-local deterministic operational semantics and reduction equivalences (see Notes 2–3). |
| §6.7.1 Eq. (8) `main.tex:687`: The Frame Rule | `frame_rule`, `counterexample_total_mutate_breaks_frame_rule`, `counterexample_exact_assert_breaks_frame_rule` | Proved unconditionally for all commands in `Cmd` (see Note 3). |
| §6.7.2 Eq. (9) `main.tex:695`: The Rule of Consequence | `rule_of_consequence` | Soundness of precondition strengthening and postcondition weakening. |
| §§6.8 & 6.10 Eqs. (10), (13) `main.tex:703, 765`: Spatial Disjointness & Collision Axiom | `spatial_disjointness_collision`, `region_sepConj_disjoint`, `region_sepConj_satisfiable_iff` | Proved directly from `Finmap` disjointness: `C₁ ∩ C₂ ≠ ∅ → ℛ(C₁, θ₁) ∗ ℛ(C₂, θ₂) ⇒ false`. |
| §6.9.1 Eq. (11) `main.tex:719-729`: `G00` Rapid Positioning Rule | `g00_local_rule`, `g00_rule`, `g00_rule_swept`, `g00_workspace_rule`, `g00_fault_of_obstacle` | Verbatim Eq. (11) triple, Parser-swept containment-free corollary, full-workspace version, and deterministic collision fault. |
| §6.9.2 Eq. (12) `main.tex:739-749`: `G01` Linear Interpolation Rule | `g01_rule`, `g01_rule_swept`, `g01_rule_of_disjoint_empty`, `g01_fault_of_environment`, `counterexample_g01_literal_postcondition`, `counterexample_g00_g01_without_containment`, `nonvacuity_g00_g01_rules` | Sharp repaired postcondition in general, recovering verbatim Eq. (12) when `Disjoint vFinal cEmpty` (see Notes 1 and 6). |
| §7 `main.tex:775-850`: Case Study Scenarios A & B | `caseStudy_empty_eq`, `caseStudy_initHeap_satisfies_pre`, `caseStudy_scenarioA_safe`, `caseStudy_scenarioB_intersection`, `caseStudy_scenarioB_spatial_data_race`, `caseStudy_scenarioB_deterministic_fault` | Verified safe `N10 G00 X3; N20 G01 X6 F100` and deterministic collision on `N30 G00 X9` at `{8, 9}`. |
| §8.1 Eq. (14) `main.tex:926-935`: Multi-tool heap partitioning | `DualStatus`, `heapBigUnion`, `keys_heapBigUnion`, `lookup_heapBigUnion_of_pairwise` | Disjoint composition `h = h₁ ⊎ ⋯ ⊎ hₖ`. |
| §§8.2–8.3 Eqs. (15)–(16) `main.tex:937-972`: CSL, Parallel Rule, CCR Rule, Adequacy | `ConcCmd`, `CStep`, `CFaults`, `CMultiStep`, `Safe`, `ValidCSLTriple`, `csl_frame`, `csl_consequence`, `csl_seq`, `csl_par`, `csl_withRes`, `csl_mutual_exclusion`, `csl_adequacy` | Full step-indexed Concurrent Separation Logic soundness and fault-free interleaving adequacy. |
| §8.4 `main.tex:974-1036`: Scenario C (Multi-Tool & Hand-off) | `scenarioC_phase1_parallel`, `scenarioC_phase2_handoff`, `scenarioC_nonvacuous_and_adequate` | Full `pathLin`/`pathBox` trajectories across contiguous `V_localA = {10..28}×{10}×{0}` and `V_shared = {29,30}×{10}×{0}`, Phase 1 parallel execution, Phase 2 CCR hand-off, and concrete fault-freedom. |
| §9.1.1 Eqs. (17)–(22) `main.tex:1068-1138`: `SO(3)` rotations, `Stock_path`, `90°` C-axis sweep | `rotA`, `rotB`, `rotC`, `compositeRot`, `rotA_mem_SO3`, `rotB_mem_SO3`, `rotC_mem_SO3`, `compositeRot_mem_SO3`, `rot_preserves_normSq`, `rotationalStockPath`, `stockStart_subset_rotationalStockPath`, `rotationalStockPath_finite`, `cAxisSweep_formula`, `cAxisSweep_arc`, `cAxisSweep_voxels` | Rigid-body `SO(3)` membership via Mathlib `Matrix.specialOrthogonalGroup`, finiteness of continuous-to-discrete voxel projection, and exact `90°` quarter-circle sweep verification. |
| §9.2 `main.tex:1141-1172`: 5-Axis Dual-Motion `G00` Rule | `DualMotionCmd`, `Eval5Axis`, `ValidTriple5Axis`, `frame_rule_5axis`, `g00_5axis_rule` | Verbatim 5-axis rapid-transit dual-motion inference rule. |
| §9.3 `main.tex:1174-1205`: 5-Axis Material Removal `G01` Rule | `g01_5axis_rule`, `g01_5axis_rule_verbatim_post`, `counterexample_g01_5axis_env_collision`, `counterexample_g01_5axis_literal_postcondition`, `nonvacuity_5axis_rules` | Sharp repaired 5-axis cutting rule with verbatim recovery corollary and two compiling counterexamples (see Note 5). |

## Formalization Notes

During formalization of `arXiv:2605.10437v1` (`main.tex`), five edge-case discrepancies in the formal rules and algorithms were identified and resolved with sharp repairs, alongside modeling and expositional clarifications. Every discrepancy below is backed by a compiling counterexample theorem proved under standard Lean axioms in `Papers.arxiv_2605_10437`.

1. **General `G01` postcondition empty-set overlap (§6.9.2, Eq. (12), `main.tex:739-749`)**
   - *Observation:* In Eq. (12), the postcondition writes `ℛ(V_final, Tool) ∗ ℛ(C_stock \ V_path, Stock) ∗ ℛ(C_empty ∪ (V_path \ V_final), Empty) ∗ ℛ(C_env, Environment)`. Whenever a linear cutting move passes through stock and terminates in previously empty space (`V_final ∩ C_empty ≠ ∅`), the regions `V_final` and `C_empty ∪ (V_path \ V_final)` intersect, making the literal separating conjunction unsatisfiable (`False`) by the Spatial Disjointness Axiom Eq. (10).
   - *Counterexample:* `Papers.arxiv_2605_10437.counterexample_g01_literal_postcondition` (`Semantics.lean`) exhibits a concrete 1D move `V_start = {0}`, `C_stock = {1}`, `C_empty = {2}`, `V_path = {0, 1, 2}`, `V_final = {2}` satisfying every premise and precondition of Eq. (12) while falsifying the literal postcondition for every heap `h'`.
   - *Repair:* `Papers.arxiv_2605_10437.g01_rule` uses the sharp empty-space region `(C_empty \ V_final) ∪ (V_path \ V_final)`, while `Papers.arxiv_2605_10437.g01_rule_of_disjoint_empty` recovers the verbatim Eq. (12) postcondition whenever `Disjoint vFinal cEmpty` (which holds whenever cutting terminates inside `C_stock`, including Case Study Scenario A in §7.2).

2. **`G01` desugared clearing loop omits `Tool` voxels (§6.5, `main.tex:658`)**
   - *Observation:* The reduction in §6.5 clears vacated voxels via `foreach c ∈ V_path \ V_final do if [c] == Stock then [c] := Empty`. Voxels belonging to `V_start \ V_final` hold status `Tool` rather than `Stock`, so the conditional leaves them as `Tool` instead of setting them to `Empty`, diverging from the intended post-state `S_G01` (`main.tex:665`).
   - *Counterexample:* `Papers.arxiv_2605_10437.counterexample_g01_reduction_ghost_tool` (`Semantics.lean`) verifies that running the literal `if [c] == Stock` clearing loop on a simple cutting move leaves `h'(0) = some Tool` on `(0, 0, 0) ∈ V_start \ V_final`, disagreeing with `motionUpdate`.
   - *Repair:* `Papers.arxiv_2605_10437.g01RepairedReduction` clears both `Stock` and `Tool` voxels across `V_path \ V_final` (or unconditionally writes `Empty` across `V_path \ V_final`), and `Papers.arxiv_2605_10437.g01_repaired_reduction_equiv` proves exact equivalence with the atomic `G01` operational transition.

3. **Footprint-local operational semantics required for the Frame Rule (§6.2 & §6.7.1, Eq. (8), `main.tex:603, 609, 688`)**
   - *Observation:* The prose definitions in §6.2 write total map update `h[c ↦ θ]` (without faulting on `c ∉ dom(h)`) and whole-heap satisfaction `h ⊨ P` for `assert(P)`. Under either total-insert mutation or whole-heap exact assertions, the unrestricted Frame Rule Eq. (8) fails: framing `c ↦ Tool` onto `{emp} [c] := Empty {c ↦ Empty}` produces a conflicting domain, and framing `c ↦ Tool` onto `{emp} assert(emp) {emp}` causes `assert(emp)` to fault on the extended heap.
   - *Counterexamples:* `Papers.arxiv_2605_10437.counterexample_total_mutate_breaks_frame_rule` and `Papers.arxiv_2605_10437.counterexample_exact_assert_breaks_frame_rule` (`Semantics.lean`).
   - *Repair:* `Eval` adopts standard fault-avoiding footprint-local Separation Logic semantics (mutation requires `c ∈ dom(h)` and local spatial assertions check `∃ h₁ h₂, h₁ ⊥ h₂ ∧ h = h₁ ⊎ h₂ ∧ P h₁`), under which `Papers.arxiv_2605_10437.frame_rule` holds unconditionally for all commands in `Cmd`.

4. **Trailing `foreach c ∈ V_cut do [c] := Empty` in sequential compilation (§5.2 step 4, `main.tex:479-481`)**
   - *Observation:* Step 4 of `C_seq` appends `foreach c ∈ V_cut do [c] := Empty` immediately after emitting `G01(...)`, where `V_cut = (V_path \ V_start) ∩ C_stock` (`main.tex:479`). Whenever the tool ends inside the cut stock (`V_final ∩ V_cut ≠ ∅`), the trailing loop overwrites the final tool occupancy at `V_final` with `Empty`, violating the postcondition `ℛ(V_end, Tool) ∗ true` (`main.tex:442`). Notably, the paper's own §5.3 trace example (`main.tex:515-527`, where `V_final = {3} ⊆ V_cut = {2, 3}`) omits that trailing loop.
   - *Counterexample:* `Papers.arxiv_2605_10437.counterexample_compileSeq_trailing_cut_overwrite` (`Compiler.lean`) demonstrates on the exact §5.3 `G01 X3` step that appending `foreach c ∈ V_cut do [c] := Empty` overwrites voxel `(3, 0, 0)` to `Empty` and falsifies `ℛ({3}, Tool) ∗ true`.
   - *Repair:* `Papers.arxiv_2605_10437.compileSeq` emits `Cmd.g01` directly (matching §5.3) and also repairs `main.tex:481`'s `C_empty` state update across `G00` and `G01` so that vacated tool voxels are added to `C_empty` and `V_final` is excluded, and `Papers.arxiv_2605_10437.compileSeq_sound` / `Papers.arxiv_2605_10437.compileProgram_sound` prove full soundness for all `CompileSafe` programs.

5. **5-Axis material-removal `G01` premises and postcondition (§9.3, `main.tex:1179-1198`)**
   - *Observation:* The unnumbered inference rule in §9.3 has two edge-case gaps:
     1. Its premises `V_path \ V_start ⊆ C_empty ∪ V_cut` and `Stock_path \ Stock_start ⊆ C_empty ∪ V_cut` (with `V_cut = V_path ∩ Stock_path`) allow a fixture voxel `c ∈ C_env` to belong to both `V_path` and `Stock_path`, since then `c ∈ V_cut` satisfies both inclusions even though both tool and stock collide with `C_env`.
     2. Its postcondition (`main.tex:1192`) literally writes `ℛ(V_final, Tool) ∗ ℛ(Stock_final, Stock) ∗ ℛ(C_env, Environment) ∗ ℛ(C_empty ∪ (V_path \ V_final) ∪ (Stock_path \ Stock_final) ∪ V_cut, Empty)`. Adding `∪ V_cut` (and `C_empty` without subtracting `V_final ∪ (Stock_final \ V_cut)`) causes the empty region to overlap `V_final` whenever `V_final ∩ V_cut ≠ ∅`, making the literal postcondition unsatisfiable.
   - *Counterexamples:* `Papers.arxiv_2605_10437.counterexample_g01_5axis_env_collision` and `Papers.arxiv_2605_10437.counterexample_g01_5axis_literal_postcondition` (`MultiAxis.lean`).
   - *Repair:* `Papers.arxiv_2605_10437.g01_5axis_rule` requires `V_path ∪ Stock_path ⊆ V_start ∪ Stock_start ∪ C_empty` (excluding any overlap with `C_env`), explicitly subtracts `V_cut` in `remStock := stockFinal \ vCut` for the remaining stock region `ℛ(remStock, Stock)`, and gives the sharp post-empty region `(C_empty ∪ V_path ∪ Stock_path) \ (V_final ∪ remStock)`. `Papers.arxiv_2605_10437.g01_5axis_rule_verbatim_post` recovers the literal Section 9.3 postcondition whenever `Disjoint stockFinal vCut`, `Disjoint vFinal cEmpty`, `Disjoint vFinal vCut`, and `Disjoint stockFinal cEmpty`.

6. **Modeling and expositional clarifications (§4.1–§4.2, §6.9, §7.1, §9.1.1–§9.3)**
   - **Store typing (§4.1–§4.2 Eq. (5) & §5.1–§5.2):** Eq. (5) (`main.tex:298`) writes `s : Var → ℤ ∪ ℤ³`, whereas §4.1 (`X = n` updates a continuous kinematic parameter, `main.tex:289`), §4.2 (`S_grid(x, y, z) = (⌊x·μ⌋, ⌊y·μ⌋, ⌊z·μ⌋)`), and §5.2 (`c_final = S_grid(X, Y, Z)`, `main.tex:463`) store continuous real coordinates in `s` while tracking discrete `pos = (0, 0, 0) ∈ ℤ³`. `ParserState` (`Compiler.lean`) pairs `store : String → ℝ` with `pos : Voxel` to match both continuous G-code evaluation and discrete tool positioning.
   - **Standing Parser containment invariants (§6.9 Eqs. (11)–(12) & §§9.2–9.3):** `g00_rule`, `g01_rule`, `g00_5axis_rule`, and `g01_5axis_rule` state `vStart, vFinal ⊆ vPath` (and `stockStart, stockFinal ⊆ stockPath`) explicitly for arbitrary `Finset Voxel` parameters (`counterexample_g00_g01_without_containment` shows Eq. (11) and Eq. (12) fail without them), while `g00_rule_swept`, `g01_rule_swept`, `Geometry.lean`'s `*_footprint_subset_*` lemmas, and `MultiAxis.lean`'s `stockStart_subset_rotationalStockPath` discharge them automatically for Parser-generated swept footprints.
   - **Case study empty space (§7.1, `main.tex:786`):** The prose writes `C_empty = W \ (C_env ∪ C_stock)`, whereas the immediately following precondition `Σ₀` (`main.tex:791`) and §5.1 step 3 (`main.tex:419`) subtract the initial tool footprint `V_start = {0}` as well, yielding `C_empty = {1, 2, 3, 7, 10}` (`caseStudy_empty_eq`).
   - **90° C-axis sweep discretization (§9.1.1 Eq. (22), `main.tex:1135`):** The illustrative `90°` C-axis sweep of `(10, 0, 0)` lists `(10, 1, 0)` alongside `(10, 0, 0)`, `(9, 2, 0)`, `(9, 3, 0)`, and `(0, 10, 0)`. Under corner-anchored floor voxels `[v_x, v_x + 1) × [v_y, v_y + 1) × [v_z, v_z + 1)`, every point in `(10, 1, 0)` has `x² + y² ≥ 101 > 100` and misses the radius-10 arc, whereas under centered unit voxels `[v_x - 1/2, v_x + 1/2] × ⋯` the arc does intersect `(10, 1, 0)`. Both facts are verified together in `Papers.arxiv_2605_10437.cAxisSweep_voxels`.

## Upstream Dependencies

This formalization builds directly on `Mathlib` without duplicating upstream definitions:

- `Mathlib.Data.Finmap` (`Finmap` for finite partial spatial heaps)
- `Mathlib.Algebra.Group.Pointwise.Finset.Basic` (pointwise `Finset` addition for Minkowski sums)
- `Mathlib.Data.Int.Interval` (`Finset.Icc` for 3D safety boxes and Cartesian bounding boxes)
- `Mathlib.LinearAlgebra.UnitaryGroup` (`Matrix.specialOrthogonalGroup` for 5-axis `SO(3)` rotations)
- `Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic` & `.Inverse` (`Real.sin`, `Real.cos`, `Real.arcsin` for rotational kinematics and the `90°` C-axis sweep)
