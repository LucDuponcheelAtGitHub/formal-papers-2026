module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeonseok Lee, "Separation Logic for
   Verifying Physical Collisions of CNC Programs", arXiv:2605.10437v1,
   https://arxiv.org/abs/2605.10437. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10437.Semantics

import Mathlib.Tactic.Tauto

/-!
# Sequential G-Code Compilation, 1D Trace Example, and Case Study

This module formalizes Section 4.1 (Raw G-Code Input Syntax), Section 5 (`Compile_Program`,
`C_seq`, and the 1D Trace Example), and Section 7 (Case Study: Scenario A Safe Traversal &
Cutting and Scenario B Deterministic Collision Detection) of Yeonseok Lee,
*"Separation Logic for Verifying Physical Collisions of CNC Programs"*
(`arXiv:2605.10437v1`, `main.tex`).

## Main definitions

- `AxisExpr`, `Store`, `RawCmd`: raw G-code syntax with variable assignments `X = n`, rapid
  positioning `G00 X Y Z`, and linear interpolation `G01 X Y Z F` (Section 4.1,
  `main.tex:286-299`).
- `ParserState`, `CompiledTriple`, `compileSeq`, `compileProgram`: recursive compilation
  algorithm `C_seq` (Section 5.2, `main.tex:450-485`) and main program compiler
  `Compile_Program` (Section 5.1, `main.tex:401-444`).
- `CompileSafe`: inductive Parser safety condition for sequential G-code compilation.

## Main results

- `compileSeq_sound`, `compileProgram_sound`: soundness of `C_seq` and `Compile_Program` —
  every `CompileSafe` raw G-code program compiles to a valid Separation Logic triple
  `⊨ {Σ₀} C_SL {ℛ(V_end, Tool) ∗ true}` (`main.tex:442`).
- `counterexample_compileSeq_trailing_cut_overwrite`: shows why omitting the trailing
  `foreach c ∈ V_cut do [c] := Empty` in Section 5.2 step 4 (`main.tex:480`) is necessary when
  `V_final ∩ V_cut ≠ ∅` (matching the paper's own Section 5.3 trace).
- `trace1D_empty`, `trace1D_valid`: complete verification of the Section 5.3 1D Machining
  Scenario (`G00 X1; G01 X3 F100`, `main.tex:487-530`).
- `caseStudy_empty_eq`, `caseStudy_initHeap_satisfies_pre`, `caseStudy_scenarioA_safe`: complete
  verification of Scenario A (`N10 G00 X3; N20 G01 X6 F100`, Section 7.2, `main.tex:794-824`).
- `caseStudy_scenarioB_intersection`, `caseStudy_scenarioB_spatial_data_race`,
  `caseStudy_scenarioB_deterministic_fault`: complete formalization of Scenario B
  (`N30 G00 X9`, Section 7.3, `main.tex:825-850`), proving the exact intersection `{8, 9}`,
  the Spatial Data Race contradiction, and deterministic `fault` on the post-Scenario-A heap.
-/

public section

namespace Papers.arxiv_2605_10437

/-- Coordinate argument in raw G-code: either a continuous literal or a variable identifier
resolved via the transient Store `s` (Section 4.1–4.2, `main.tex:289-299`). -/
inductive AxisExpr : Type
  | lit (val : ℝ)
  | var (name : String)

/-- Transient kinematic Store `s` mapping variable identifiers to continuous coordinate values
(Section 2.3 & Section 4.2, `main.tex:225, 298`). -/
abbrev Store : Type := String → ℝ

/-- Evaluate an axis expression against the Parser Store `s`. -/
def evalAxis (s : Store) : AxisExpr → ℝ
  | .lit v => v
  | .var name => s name

/-- Raw G-code instruction syntax (Section 4.1, `main.tex:286-292`). -/
inductive RawCmd : Type
  | assign (name : String) (val : ℝ)
  | g00 (x y z : AxisExpr)
  | g01 (x y z f : AxisExpr)

/-- Parser state threaded through `C_seq`: transient Store `s`, current discrete tool position
`pos`, and tracked workspace partition `(cStock, cEmpty, cEnv)` (`main.tex:450-484`). -/
structure ParserState : Type where
  /-- Transient kinematic variable store. -/
  store : Store
  /-- Current discrete tool anchor coordinate in `ℤ³`. -/
  pos : Voxel
  /-- Remaining stock voxel set `C_stock`. -/
  cStock : Finset Voxel
  /-- Current empty-space voxel set `C_empty`. -/
  cEmpty : Finset Voxel
  /-- Static environment fixture voxel set `C_env`. -/
  cEnv : Finset Voxel

/-- Workspace spatial invariant corresponding to a `ParserState` with tool mask `vTool`. -/
def workspaceAssertion (vTool : Finset Voxel) (st : ParserState) : Assertion Status :=
  sepConj
    (sepConj
      (sepConj (region (minkowskiSum {st.pos} vTool) .tool) (region st.cStock .stock))
      (region st.cEmpty .empty))
    (region st.cEnv .environment)

/-- Output of `Compile_Program`: tool voxel mask `V_tool`, initial parser state `st₀`,
compiled zero-store command `C_SL`, and final discrete tool position `pos_final`
(Section 5.1, `main.tex:442`). -/
structure CompiledTriple : Type where
  /-- Discretized tool mask `V_tool`. -/
  vTool : Finset Voxel
  /-- Initial parser state `(pos₀, C_stock, C_empty, C_env)`. -/
  initState : ParserState
  /-- Compiled zero-store Separation Logic command sequence `C_SL`. -/
  cmd : Cmd
  /-- Final discrete tool coordinate `pos_final`. -/
  finalPos : Voxel

/-- Initial spatial precondition `Σ₀` of a compiled triple (Section 5.1, `main.tex:425`). -/
def CompiledTriple.pre (t : CompiledTriple) : Assertion Status :=
  workspaceAssertion t.vTool t.initState

/-- Final spatial postcondition `Σ_final = ℛ(V_end, Tool) ∗ true` of a compiled triple
(Section 5.1, `main.tex:437`). -/
def CompiledTriple.post (t : CompiledTriple) : Assertion Status :=
  sepConj (region (minkowskiSum {t.finalPos} t.vTool) .tool) sTrue

/-- Recursive compilation algorithm `C_seq` (Section 5.2, `main.tex:450-485`), exhausting the
Store into static discrete coordinate sets and emitting assertions paired with `G00`/`G01`.
For `G01`, `Cmd.g01` itself clears `V_path \ V_final`, matching Section 5.3 (`main.tex:519`)
and avoiding the trailing `V_cut` overwrite noted in `README.md`. -/
noncomputable def compileSeq (μ : ℕ) (vTool : Finset Voxel) :
    ParserState → List RawCmd → Cmd × ParserState
  | st, [] => (.skip, st)
  | st, .assign name val :: tail =>
      let st' : ParserState := { st with store := Function.update st.store name val }
      compileSeq μ vTool st' tail
  | st, .g00 ex ey ez :: tail =>
      let cStart := st.pos
      let cFinal := gridScale μ (evalAxis st.store ex, evalAxis st.store ey, evalAxis st.store ez)
      let vStart := minkowskiSum {cStart} vTool
      let vFinal := minkowskiSum {cFinal} vTool
      let vPath := sweptVolume (pathBox cStart cFinal) vTool
      let cCurrent : Cmd :=
        .seq (.assertLocal (sepConj (region vStart .tool) (region (vPath \ vStart) .empty)))
          (.g00 vStart vFinal vPath)
      let st' : ParserState :=
        { st with
          pos := cFinal
          cEmpty := (st.cEmpty \ vPath) ∪ (vPath \ vFinal) }
      let res := compileSeq μ vTool st' tail
      (.seq cCurrent res.1, res.2)
  | st, .g01 ex ey ez _ef :: tail =>
      let cStart := st.pos
      let cFinal := gridScale μ (evalAxis st.store ex, evalAxis st.store ey, evalAxis st.store ez)
      let vStart := minkowskiSum {cStart} vTool
      let vFinal := minkowskiSum {cFinal} vTool
      let vPath := sweptVolume (pathLin cStart cFinal) vTool
      let cCurrent : Cmd :=
        .seq (.assertLocal (workspaceAssertion vTool st))
          (.seq (.assertPure (vPath \ vStart ⊆ st.cStock ∪ st.cEmpty))
            (.g01 vStart vFinal vPath))
      let st' : ParserState :=
        { st with
          pos := cFinal
          cStock := st.cStock \ vPath
          cEmpty := (st.cEmpty \ vFinal) ∪ (vPath \ vFinal) }
      let res := compileSeq μ vTool st' tail
      (.seq cCurrent res.1, res.2)

/-- Main compilation algorithm `Compile_Program` (Section 5.1, `main.tex:401-444`): discretizes
assets, initializes `pos = (0, 0, 0)`, computes `C_empty = W \ (C_env ∪ C_stock ∪ V_start)`,
compiles the command sequence, and emits `{Σ₀} C_SL {ℛ(V_end, Tool) ∗ true}`. -/
noncomputable def compileProgram (μ : ℕ) (W : Finset Voxel)
    (envRaw stockRaw toolRaw : Finset (ℝ × ℝ × ℝ)) (prog : List RawCmd) : CompiledTriple :=
  let cEnv := gridScaleFinset μ envRaw
  let cStock := gridScaleFinset μ stockRaw
  let vTool := gridScaleFinset μ toolRaw
  let pos₀ : Voxel := (0, 0, 0)
  let vStart := minkowskiSum {pos₀} vTool
  let cEmpty := W \ (cEnv ∪ cStock ∪ vStart)
  let st₀ : ParserState :=
    { store := fun _ ↦ 0
      pos := pos₀
      cStock := cStock
      cEmpty := cEmpty
      cEnv := cEnv }
  let res := compileSeq μ vTool st₀ prog
  { vTool := vTool
    initState := st₀
    cmd := res.1
    finalPos := res.2.pos }

/-- Static geometric safety conditions checked across a raw G-code sequence during `compileSeq`. -/
inductive CompileSafe (μ : ℕ) (vTool : Finset Voxel) : ParserState → List RawCmd → Prop
  | nil (st : ParserState) : CompileSafe μ vTool st []
  | assign {st : ParserState} {name : String} {val : ℝ} {tail : List RawCmd}
      (htail : CompileSafe μ vTool { st with store := Function.update st.store name val } tail) :
      CompileSafe μ vTool st (.assign name val :: tail)
  | g00 {st : ParserState} {ex ey ez : AxisExpr} {tail : List RawCmd}
      (hinW : sweptVolume (pathBox st.pos
          (gridScale μ (evalAxis st.store ex, evalAxis st.store ey, evalAxis st.store ez))) vTool ⊆
        minkowskiSum {st.pos} vTool ∪ st.cStock ∪ st.cEmpty ∪ st.cEnv)
      (hdisj : Disjoint
        (sweptVolume (pathBox st.pos
          (gridScale μ (evalAxis st.store ex, evalAxis st.store ey, evalAxis st.store ez))) vTool)
        (st.cEnv ∪ st.cStock))
      (htail : CompileSafe μ vTool
        { st with
          pos := gridScale μ (evalAxis st.store ex, evalAxis st.store ey, evalAxis st.store ez)
          cEmpty :=
            (st.cEmpty \ sweptVolume (pathBox st.pos
              (gridScale μ (evalAxis st.store ex, evalAxis st.store ey, evalAxis st.store ez)))
              vTool) ∪
            (sweptVolume (pathBox st.pos
              (gridScale μ (evalAxis st.store ex, evalAxis st.store ey, evalAxis st.store ez)))
              vTool \
              minkowskiSum
                {gridScale μ (evalAxis st.store ex, evalAxis st.store ey, evalAxis st.store ez)}
                vTool) }
        tail) :
      CompileSafe μ vTool st (.g00 ex ey ez :: tail)
  | g01 {st : ParserState} {ex ey ez ef : AxisExpr} {tail : List RawCmd}
      (hprem : sweptVolume (pathLin st.pos
          (gridScale μ (evalAxis st.store ex, evalAxis st.store ey, evalAxis st.store ez))) vTool \
          minkowskiSum {st.pos} vTool ⊆ st.cStock ∪ st.cEmpty)
      (htail : CompileSafe μ vTool
        { st with
          pos := gridScale μ (evalAxis st.store ex, evalAxis st.store ey, evalAxis st.store ez)
          cStock := st.cStock \ sweptVolume (pathLin st.pos
            (gridScale μ (evalAxis st.store ex, evalAxis st.store ey, evalAxis st.store ez))) vTool
          cEmpty :=
            (st.cEmpty \ minkowskiSum
              {gridScale μ (evalAxis st.store ex, evalAxis st.store ey, evalAxis st.store ez)}
              vTool) ∪
            (sweptVolume (pathLin st.pos
              (gridScale μ (evalAxis st.store ex, evalAxis st.store ey, evalAxis st.store ez)))
              vTool \
              minkowskiSum
                {gridScale μ (evalAxis st.store ex, evalAxis st.store ey, evalAxis st.store ez)}
                vTool) }
        tail) :
      CompileSafe μ vTool st (.g01 ex ey ez ef :: tail)

private lemma workspaceAssertion_entails_g00_local {vStart vPath cStock cEmpty cEnv : Finset Voxel}
    (hinW : vPath ⊆ vStart ∪ cStock ∪ cEmpty ∪ cEnv)
    (hdisj : Disjoint vPath (cEnv ∪ cStock)) :
    entails
      (sepConj (sepConj (sepConj (region vStart Status.tool) (region cStock Status.stock))
        (region cEmpty Status.empty)) (region cEnv Status.environment))
      (sepConj (sepConj (region vStart Status.tool) (region (vPath \ vStart) Status.empty))
        sTrue) := by
  have hsubE : vPath \ vStart ⊆ cEmpty := by
    intro c hc
    rcases Finset.mem_sdiff.mp hc with ⟨hcp, hns⟩
    have hmem := hinW hcp
    have hnotES : c ∉ cEnv ∪ cStock := Finset.disjoint_left.mp hdisj hcp
    rw [Finset.mem_union] at hnotES
    simp only [Finset.mem_union] at hmem
    rcases hmem with ((hs | hst) | hem) | henv
    · exact absurd hs hns
    · exact absurd (Or.inr hst) hnotES
    · exact hem
    · exact absurd (Or.inl henv) hnotES
  have hEsplit : region cEmpty Status.empty =
      sepConj (region (vPath \ vStart) Status.empty)
        (region (cEmpty \ (vPath \ vStart)) Status.empty) :=
    region_sdiff_sepConj hsubE Status.empty
  have hswap : ∀ (A B C D : Assertion Status),
      sepConj (sepConj A B) (sepConj C D) = sepConj (sepConj A C) (sepConj B D) := by
    intro A B C D
    rw [sepConj_assoc, ← sepConj_assoc B C D, sepConj_comm B C, sepConj_assoc C B D,
      ← sepConj_assoc]
  rw [entails_iff]
  intro h hsat
  rw [hEsplit, hswap, sepConj_assoc] at hsat
  exact (entails_iff _ _).mp
    (sepConj_mono (entails_refl _) (entails_sTrue _)) h hsat

/-- **Soundness of Recursive Compilation (`C_seq`)**: every `CompileSafe` G-code sequence
preserves `workspaceAssertion` from the initial parser state to the final parser state. -/
theorem compileSeq_sound {μ : ℕ} {vTool : Finset Voxel} {st : ParserState} {prog : List RawCmd}
    (hsafe : CompileSafe μ vTool st prog) :
    ValidTriple
      (workspaceAssertion vTool st)
      (compileSeq μ vTool st prog).1
      (workspaceAssertion vTool (compileSeq μ vTool st prog).2) := by
  induction hsafe with
  | nil st =>
      exact skip_rule (workspaceAssertion vTool st)
  | assign htail ih =>
      exact ih
  | g00 hinW hdisj htail ih =>
      rename_i st ex ey ez tail
      dsimp only [compileSeq]
      set cFinal := gridScale μ (evalAxis st.store ex, evalAxis st.store ey, evalAxis st.store ez)
      set vStart := minkowskiSum {st.pos} vTool
      set vFinal := minkowskiSum {cFinal} vTool
      set vPath := sweptVolume (pathBox st.pos cFinal) vTool
      have hstart : vStart ⊆ vPath := start_footprint_subset_pathBox_swept st.pos cFinal vTool
      have hfin : vFinal ⊆ vPath := target_footprint_subset_pathBox_swept st.pos cFinal vTool
      have hassert : ValidTriple (workspaceAssertion vTool st)
          (.assertLocal (sepConj (region vStart .tool) (region (vPath \ vStart) .empty)))
          (workspaceAssertion vTool st) := by
        rw [validTriple_iff]
        intro h hp
        have hst := (entails_iff _ _).mp (workspaceAssertion_entails_g00_local hinW hdisj) h hp
        refine ⟨fun hf ↦ (by cases hf with | assertLocal_fault hnp => exact hnp hst),
          fun h' hh' ↦ ?_⟩
        cases hh'
        exact hp
      have hg00 : ValidTriple (workspaceAssertion vTool st) (.g00 vStart vFinal vPath)
          (workspaceAssertion vTool
            { st with pos := cFinal, cEmpty := (st.cEmpty \ vPath) ∪ (vPath \ vFinal) }) :=
        g00_workspace_rule hstart hfin hinW hdisj
      exact seq_rule (seq_rule hassert hg00) ih
  | g01 hprem htail ih =>
      rename_i st ex ey ez ef tail
      dsimp only [compileSeq]
      set cFinal := gridScale μ (evalAxis st.store ex, evalAxis st.store ey, evalAxis st.store ez)
      set vStart := minkowskiSum {st.pos} vTool
      set vFinal := minkowskiSum {cFinal} vTool
      set vPath := sweptVolume (pathLin st.pos cFinal) vTool
      have hstart : vStart ⊆ vPath := start_footprint_subset_pathLin_swept st.pos cFinal vTool
      have hfin : vFinal ⊆ vPath := target_footprint_subset_pathLin_swept st.pos cFinal vTool
      have hassert1 := assertLocal_rule (workspaceAssertion vTool st)
      have hassert2 := assertPure_rule (workspaceAssertion vTool st) hprem
      have hg01 : ValidTriple (workspaceAssertion vTool st) (.g01 vStart vFinal vPath)
          (workspaceAssertion vTool
            { st with
              pos := cFinal
              cStock := st.cStock \ vPath
              cEmpty := (st.cEmpty \ vFinal) ∪ (vPath \ vFinal) }) :=
        g01_rule hstart hfin hprem
      exact seq_rule (seq_rule hassert1 (seq_rule hassert2 hg01)) ih

/-- **Soundness of `Compile_Program`** (Section 5.1, `main.tex:401-444`): every `CompileSafe`
G-code program yields a valid Separation Logic triple
`⊨ {Σ₀} C_SL {ℛ(V_end, Tool) ∗ true}`. -/
theorem compileProgram_sound {μ : ℕ} {W : Finset Voxel}
    {envRaw stockRaw toolRaw : Finset (ℝ × ℝ × ℝ)} {prog : List RawCmd}
    (hsafe : CompileSafe μ (gridScaleFinset μ toolRaw)
      { store := fun _ ↦ 0
        pos := (0, 0, 0)
        cStock := gridScaleFinset μ stockRaw
        cEmpty := W \ (gridScaleFinset μ envRaw ∪ gridScaleFinset μ stockRaw ∪
          minkowskiSum {(0, 0, 0)} (gridScaleFinset μ toolRaw))
        cEnv := gridScaleFinset μ envRaw } prog) :
    let triple := compileProgram μ W envRaw stockRaw toolRaw prog
    ValidTriple triple.pre triple.cmd triple.post := by
  intro triple
  have hseq := compileSeq_sound hsafe
  refine rule_of_consequence (entails_refl _) hseq ?_
  rw [entails_iff]
  intro h hsat
  unfold workspaceAssertion at hsat
  rw [sepConj_assoc, sepConj_assoc] at hsat
  exact (entails_iff _ _).mp (sepConj_mono (entails_refl _) (entails_sTrue _)) h hsat

/-- **Counterexample for trailing `foreach c ∈ V_cut do [c] := Empty` after `G01`**
(Section 5.2 step 4, `main.tex:480`): on the Section 5.3 move `G01 X3` from `X = 1` with
`C_stock = {(2,0,0), (3,0,0)}`, `V_cut = {(2,0,0), (3,0,0)}` contains `V_final = {(3,0,0)}`;
appending `foreach c ∈ V_cut do [c] := Empty` after `G01` overwrites the tool at `(3, 0, 0)`
with `Empty`, violating `{ℛ({(3,0,0)}, Tool) ∗ true}` (`main.tex:529`). -/
theorem counterexample_compileSeq_trailing_cut_overwrite :
    let vStart : Finset Voxel := {(1, 0, 0)}
    let vFinal : Finset Voxel := {(3, 0, 0)}
    let vPath : Finset Voxel := {(1, 0, 0), (2, 0, 0), (3, 0, 0)}
    let cStock : Finset Voxel := {(2, 0, 0), (3, 0, 0)}
    let vCut : Finset Voxel := (vPath \ vStart) ∩ cStock
    let h0 : SpatialHeap Status :=
      heapUnion (mkRegionHeap vStart .tool) (mkRegionHeap cStock .stock)
    let cmdWithTrailing : Cmd := .seq (.g01 vStart vFinal vPath) (.foreach vCut .empty)
    ∃ h' : SpatialHeap Status,
      Eval cmdWithTrailing h0 (some h') ∧
      h'.lookup (3, 0, 0) = some .empty ∧
      ¬ sepConj (region vFinal .tool) sTrue h' := by
  intro vStart vFinal vPath cStock vCut h0 cmdWithTrailing
  have hkeys : h0.keys = {(1, 0, 0), (2, 0, 0), (3, 0, 0)} := by
    change (heapUnion (mkRegionHeap vStart Status.tool) (mkRegionHeap cStock Status.stock)).keys = _
    rw [heapUnion_keys, keys_mkRegionHeap, keys_mkRegionHeap]
    decide
  have hsafe : G01Safe h0 vFinal vPath := by
    rw [g01Safe_iff]
    refine ⟨by rw [hkeys], by decide, fun c hc ↦ ?_⟩
    simp only [vPath, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · change (heapUnion (mkRegionHeap vStart Status.tool) _).lookup (1, 0, 0) ≠ _
      rw [heapUnion_lookup_left (by rw [keys_mkRegionHeap]; decide), lookup_mkRegionHeap]
      decide
    · change (heapUnion (mkRegionHeap vStart Status.tool) _).lookup (2, 0, 0) ≠ _
      rw [heapUnion_lookup_right (by rw [keys_mkRegionHeap]; decide), lookup_mkRegionHeap]
      decide
    · change (heapUnion (mkRegionHeap vStart Status.tool) _).lookup (3, 0, 0) ≠ _
      rw [heapUnion_lookup_right (by rw [keys_mkRegionHeap]; decide), lookup_mkRegionHeap]
      decide
  have hcut_sub : vCut ⊆ (motionUpdate h0 vFinal vPath).keys := by
    rw [keys_motionUpdate_of_subset (by decide) (by rw [hkeys]), hkeys]
    decide
  let h' := overrideRegion (motionUpdate h0 vFinal vPath) vCut .empty
  refine ⟨h', .seq_ok (.g01_ok hsafe) (.foreach_ok hcut_sub), ?_, ?_⟩
  · change (overrideRegion (motionUpdate h0 vFinal vPath) vCut Status.empty).lookup (3, 0, 0) = _
    rw [lookup_overrideRegion]
    have hmem : ((3, 0, 0) : Voxel) ∈ vCut := by decide
    simp only [hmem, ↓reduceIte]
  · intro hsat
    rw [sepConj_iff] at hsat
    rcases hsat with ⟨h1, _, _, heq, hr1, _⟩
    rw [region_iff] at hr1
    have h3 : ((3, 0, 0) : Voxel) ∈ h1.keys := by rw [hr1.1]; decide
    have hlook1 : h'.lookup (3, 0, 0) = some .tool := by
      rw [heq, heapUnion_lookup_left h3, hr1.2 (3, 0, 0) (by decide)]
    have hlook2 : h'.lookup (3, 0, 0) = some .empty := by
      change (overrideRegion (motionUpdate h0 vFinal vPath) vCut Status.empty).lookup (3, 0, 0) = _
      rw [lookup_overrideRegion]
      have hmem : ((3, 0, 0) : Voxel) ∈ vCut := by decide
      simp only [hmem, ↓reduceIte]
    rw [hlook1] at hlook2
    cases hlook2

/-! ### Section 5.3 Trace Example: 1D Machining Scenario (`main.tex:487-530`) -/

/-- 1D workspace `W = {0, 1, 2, 3, 4} × {0} × {0}` (Section 5.3, `main.tex:489`). -/
def trace1DWorkspace : Finset Voxel :=
  {(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0)}

/-- Raw G-code sequence `G00 X1 ; G01 X3 F100` (Section 5.3, `main.tex:490-493`). -/
def trace1DProg : List RawCmd :=
  [.g00 (.lit 1) (.lit 0) (.lit 0), .g01 (.lit 3) (.lit 0) (.lit 0) (.lit 100)]

/-- Raw stock `{(2, 0, 0), (3, 0, 0)}` for the Section 5.3 trace (`main.tex:496`). -/
noncomputable def trace1DStockRaw : Finset (ℝ × ℝ × ℝ) := {((2 : ℝ), 0, 0), ((3 : ℝ), 0, 0)}

/-- Point tool `{(0, 0, 0)}` (`main.tex:489`). -/
def pointToolRaw : Finset (ℝ × ℝ × ℝ) := {((0 : ℝ), 0, 0)}

private lemma gridScaleFinset_pointTool :
    gridScaleFinset 1 pointToolRaw = {(0, 0, 0)} := by
  rw [pointToolRaw, gridScaleFinset_singleton]
  have h0 : gridScale 1 (((0 : ℤ) : ℝ), ((0 : ℤ) : ℝ), ((0 : ℤ) : ℝ)) = (0, 0, 0) :=
    gridScale_one_int 0 0 0
  simpa using congrArg (fun x ↦ ({x} : Finset Voxel)) h0

private lemma gridScale_1D_int (x : ℤ) :
    gridScale 1 ((x : ℝ), (0 : ℝ), (0 : ℝ)) = (x, 0, 0) := by
  have h := gridScale_one_int x 0 0
  simpa using h

/-- Phase 1 of Section 5.3 (`main.tex:496`): `C_empty = {(1, 0, 0), (4, 0, 0)}`. -/
theorem trace1D_empty :
    trace1DWorkspace \ (∅ ∪ {(2, 0, 0), (3, 0, 0)} ∪ minkowskiSum {(0, 0, 0)} {(0, 0, 0)}) =
      {(1, 0, 0), (4, 0, 0)} := by
  rw [singleton_minkowskiSum_singleton]
  decide

/-- Complete verification of Section 5.3 Trace Example (`main.tex:487-530`):
`compileProgram` computes `finalPos = (3, 0, 0)`, its precondition `Σ₀` is inhabited, and the
emitted triple `{Σ₀} C_SL {ℛ({(3, 0, 0)}, Tool) ∗ true}` is valid. -/
theorem trace1D_valid :
    let triple := compileProgram 1 trace1DWorkspace ∅ trace1DStockRaw pointToolRaw trace1DProg
    triple.finalPos = (3, 0, 0) ∧
    (∃ h : SpatialHeap Status, triple.pre h) ∧
    ValidTriple triple.pre triple.cmd (sepConj (region {(3, 0, 0)} .tool) sTrue) := by
  have htool : gridScaleFinset 1 pointToolRaw = {(0, 0, 0)} := gridScaleFinset_pointTool
  have hstock : gridScaleFinset 1 trace1DStockRaw = {(2, 0, 0), (3, 0, 0)} := by
    rw [trace1DStockRaw, gridScaleFinset_insert, gridScaleFinset_singleton]
    have h2 := gridScale_1D_int 2
    have h3 := gridScale_1D_int 3
    simp only [Int.cast_ofNat] at h2 h3
    rw [h2, h3]
  have henv : gridScaleFinset 1 (∅ : Finset (ℝ × ℝ × ℝ)) = ∅ := gridScaleFinset_empty 1
  have hg1 : gridScale 1 ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = (1, 0, 0) := by
    have h := gridScale_1D_int 1; simpa using h
  have hg3 : gridScale 1 ((3 : ℝ), (0 : ℝ), (0 : ℝ)) = (3, 0, 0) := by
    have h := gridScale_1D_int 3; simpa using h
  have hp1 : pathBox (0, 0, 0) (1, 0, 0) = {(0, 0, 0), (1, 0, 0)} := by
    rw [pathBox_xAxis (by decide)]; decide
  have hp2 : pathLin (1, 0, 0) (3, 0, 0) = {(1, 0, 0), (2, 0, 0), (3, 0, 0)} := by
    rw [pathLin_xAxis (by decide)]; decide
  have hsafe : CompileSafe 1 (gridScaleFinset 1 pointToolRaw)
      { store := fun _ ↦ 0
        pos := (0, 0, 0)
        cStock := gridScaleFinset 1 trace1DStockRaw
        cEmpty := trace1DWorkspace \ (gridScaleFinset 1 ∅ ∪ gridScaleFinset 1 trace1DStockRaw ∪
          minkowskiSum {(0, 0, 0)} (gridScaleFinset 1 pointToolRaw))
        cEnv := gridScaleFinset 1 ∅ } trace1DProg := by
    rw [htool, hstock, henv, trace1D_empty]
    apply CompileSafe.g00
    · dsimp only [evalAxis]
      rw [hg1, hp1, sweptVolume_singleton_origin, singleton_minkowskiSum_singleton]
      decide
    · dsimp only [evalAxis]
      rw [hg1, hp1, sweptVolume_singleton_origin]
      decide
    · dsimp only [evalAxis]
      rw [hg1, hp1, sweptVolume_singleton_origin, singleton_minkowskiSum_singleton]
      apply CompileSafe.g01
      · dsimp only [evalAxis]
        rw [hg3, hp2, sweptVolume_singleton_origin, singleton_minkowskiSum_singleton]
        decide
      · exact CompileSafe.nil _
  have hsound := compileProgram_sound hsafe
  dsimp only [compileProgram, CompiledTriple.pre, CompiledTriple.post] at hsound ⊢
  have hpos : (compileSeq 1 (gridScaleFinset 1 pointToolRaw)
      { store := fun _ ↦ 0
        pos := (0, 0, 0)
        cStock := gridScaleFinset 1 trace1DStockRaw
        cEmpty := trace1DWorkspace \ (gridScaleFinset 1 ∅ ∪ gridScaleFinset 1 trace1DStockRaw ∪
          minkowskiSum {(0, 0, 0)} (gridScaleFinset 1 pointToolRaw))
        cEnv := gridScaleFinset 1 ∅ } trace1DProg).2.pos = (3, 0, 0) := by
    simp only [trace1DProg, compileSeq, evalAxis, hg1, hg3]
  refine ⟨hpos, ?_, ?_⟩
  · rw [htool, hstock, henv, trace1D_empty]
    dsimp only [workspaceAssertion]
    rw [singleton_minkowskiSum_singleton]
    refine ⟨heapUnion (heapUnion (heapUnion (mkRegionHeap {(0, 0, 0)} Status.tool)
          (mkRegionHeap {(2, 0, 0), (3, 0, 0)} Status.stock))
          (mkRegionHeap {(1, 0, 0), (4, 0, 0)} Status.empty))
          (mkRegionHeap ∅ Status.environment),
      (sepConj_iff _ _ _).mpr
        ⟨heapUnion (heapUnion (mkRegionHeap {(0, 0, 0)} Status.tool)
            (mkRegionHeap {(2, 0, 0), (3, 0, 0)} Status.stock))
          (mkRegionHeap {(1, 0, 0), (4, 0, 0)} Status.empty),
          mkRegionHeap ∅ Status.environment, ?_, rfl,
          (sepConj_iff _ _ _).mpr
            ⟨heapUnion (mkRegionHeap {(0, 0, 0)} Status.tool)
              (mkRegionHeap {(2, 0, 0), (3, 0, 0)} Status.stock),
              mkRegionHeap {(1, 0, 0), (4, 0, 0)} Status.empty, ?_, rfl,
              (sepConj_iff _ _ _).mpr
                ⟨mkRegionHeap {(0, 0, 0)} Status.tool,
                  mkRegionHeap {(2, 0, 0), (3, 0, 0)} Status.stock, ?_, rfl,
                  mkRegionHeap_satisfies_region _ _, mkRegionHeap_satisfies_region _ _⟩,
              mkRegionHeap_satisfies_region _ _⟩,
          mkRegionHeap_satisfies_region _ _⟩⟩
    · rw [heapDisjoint_iff_keys, keys_mkRegionHeap]; exact Finset.disjoint_empty_right _
    · rw [heapDisjoint_iff_keys, heapUnion_keys, keys_mkRegionHeap, keys_mkRegionHeap,
        keys_mkRegionHeap]; decide
    · rw [heapDisjoint_iff_keys, keys_mkRegionHeap, keys_mkRegionHeap]; decide
  · have hend : minkowskiSum {(compileSeq 1 (gridScaleFinset 1 pointToolRaw)
        { store := fun _ ↦ 0
          pos := (0, 0, 0)
          cStock := gridScaleFinset 1 trace1DStockRaw
          cEmpty := trace1DWorkspace \ (gridScaleFinset 1 ∅ ∪ gridScaleFinset 1 trace1DStockRaw ∪
            minkowskiSum {(0, 0, 0)} (gridScaleFinset 1 pointToolRaw))
          cEnv := gridScaleFinset 1 ∅ } trace1DProg).2.pos}
        (gridScaleFinset 1 pointToolRaw) = {(3, 0, 0)} := by
      rw [hpos, htool, singleton_minkowskiSum_singleton]
      simp
    rwa [hend] at hsound

/-! ### Section 7 Case Study: Verification of Collision Scenarios (`main.tex:775-850`) -/

/-- Section 7.1 workspace `W = {0, 1, ..., 10} × {0} × {0}` (`main.tex:781`). -/
def caseStudyW : Finset Voxel := (Finset.Icc (0 : ℤ) 10).image (fun x ↦ (x, 0, 0))

/-- Section 7.1 environment fixture `C_env = {8, 9}` (`main.tex:784`). -/
def caseStudyEnv : Finset Voxel := {(8, 0, 0), (9, 0, 0)}

/-- Section 7.1 raw stock `C_stock = {4, 5, 6}` (`main.tex:785`). -/
def caseStudyStock : Finset Voxel := {(4, 0, 0), (5, 0, 0), (6, 0, 0)}

/-- Section 7.1 initial empty space `C_empty = {1, 2, 3, 7, 10}` (`main.tex:791`). -/
def caseStudyEmpty : Finset Voxel := {(1, 0, 0), (2, 0, 0), (3, 0, 0), (7, 0, 0), (10, 0, 0)}

/-- Section 7.1 initial spatial precondition `Σ₀` (`main.tex:791`):
`ℛ({0}, Tool) ∗ ℛ({4,5,6}, Stock) ∗ ℛ({1,2,3,7,10}, Empty) ∗ ℛ({8,9}, Environment)`. -/
def caseStudyPre : Assertion Status :=
  sepConj
    (sepConj
      (sepConj (region {(0, 0, 0)} .tool) (region caseStudyStock .stock))
      (region caseStudyEmpty .empty))
    (region caseStudyEnv .environment)

/-- Concrete initial heap `h₀` inhabiting `Σ₀` in Section 7.1. -/
def caseStudyInitHeap : SpatialHeap Status :=
  heapUnion
    (heapUnion
      (heapUnion (mkRegionHeap {(0, 0, 0)} .tool) (mkRegionHeap caseStudyStock .stock))
      (mkRegionHeap caseStudyEmpty .empty))
    (mkRegionHeap caseStudyEnv .environment)

/-- Section 7.1 empty-space check: `W \ (C_env ∪ C_stock ∪ {0}) = {1, 2, 3, 7, 10}`
(matching `Σ₀` at `main.tex:791` and Section 5.1 step 3 at `main.tex:419`). -/
theorem caseStudy_empty_eq :
    caseStudyW \ (caseStudyEnv ∪ caseStudyStock ∪ {(0, 0, 0)}) = caseStudyEmpty := by
  decide

/-- Non-vacuity of Section 7.1: `caseStudyInitHeap` satisfies `Σ₀`. -/
theorem caseStudy_initHeap_satisfies_pre : caseStudyPre caseStudyInitHeap := by
  refine (sepConj_iff _ _ _).mpr
    ⟨heapUnion (heapUnion (mkRegionHeap {(0, 0, 0)} Status.tool)
        (mkRegionHeap caseStudyStock Status.stock))
      (mkRegionHeap caseStudyEmpty Status.empty),
      mkRegionHeap caseStudyEnv Status.environment, ?_, rfl,
      (sepConj_iff _ _ _).mpr
        ⟨heapUnion (mkRegionHeap {(0, 0, 0)} Status.tool)
          (mkRegionHeap caseStudyStock Status.stock),
          mkRegionHeap caseStudyEmpty Status.empty, ?_, rfl,
          (sepConj_iff _ _ _).mpr
            ⟨mkRegionHeap {(0, 0, 0)} Status.tool, mkRegionHeap caseStudyStock Status.stock,
              ?_, rfl, mkRegionHeap_satisfies_region _ _, mkRegionHeap_satisfies_region _ _⟩,
          mkRegionHeap_satisfies_region _ _⟩,
      mkRegionHeap_satisfies_region _ _⟩
  · rw [heapDisjoint_iff_keys, heapUnion_keys, heapUnion_keys, keys_mkRegionHeap,
      keys_mkRegionHeap, keys_mkRegionHeap, keys_mkRegionHeap]; decide
  · rw [heapDisjoint_iff_keys, heapUnion_keys, keys_mkRegionHeap, keys_mkRegionHeap,
      keys_mkRegionHeap]; decide
  · rw [heapDisjoint_iff_keys, keys_mkRegionHeap, keys_mkRegionHeap]; decide

/-- Scenario A command `N10 G00 X3` (`main.tex:797, 804`). -/
def scenarioAN10 : Cmd :=
  .g00 {(0, 0, 0)} {(3, 0, 0)} (pathBox (0, 0, 0) (3, 0, 0))

/-- Scenario A command `N20 G01 X6 F100` (`main.tex:798, 816`). -/
def scenarioAN20 : Cmd :=
  .g01 {(3, 0, 0)} {(6, 0, 0)} (pathLin (3, 0, 0) (6, 0, 0))

/-- Scenario B erroneous command `N30 G00 X9` (`main.tex:828, 834`). -/
def scenarioBN30 : Cmd :=
  .g00 {(6, 0, 0)} {(9, 0, 0)} (pathBox (6, 0, 0) (9, 0, 0))

/-- Exact postcondition after Scenario A (`main.tex:823`): tool at `{6}`, stock empty,
`{0, 1, 2, 3, 4, 5, 7, 10}` empty, fixtures unchanged at `{8, 9}`. -/
def scenarioAPost : Assertion Status :=
  sepConj
    (sepConj
      (sepConj (region {(6, 0, 0)} .tool) (region ∅ .stock))
      (region {(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0),
        (4, 0, 0), (5, 0, 0), (7, 0, 0), (10, 0, 0)} .empty))
    (region caseStudyEnv .environment)

/-- **Scenario A: Safe Traversal and Linear Cutting** (Section 7.2, `main.tex:794-824`):
`N10 G00 X3 ; N20 G01 X6 F100` executes deterministically without fault from `Σ₀` and
establishes `scenarioAPost` (using `g00_workspace_rule` and the verbatim Eq. (12) special case
`g01_rule_of_disjoint_empty`). -/
theorem caseStudy_scenarioA_safe :
    ValidTriple caseStudyPre (.seq scenarioAN10 scenarioAN20) scenarioAPost := by
  have hp10 : pathBox (0, 0, 0) (3, 0, 0) = {(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0)} := by
    rw [pathBox_xAxis (by decide)]; decide
  have hp20 : pathLin (3, 0, 0) (6, 0, 0) = {(3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0)} := by
    rw [pathLin_xAxis (by decide)]; decide
  have hn10 : ValidTriple caseStudyPre scenarioAN10
      (sepConj
        (sepConj
          (sepConj (region {(3, 0, 0)} .tool) (region caseStudyStock .stock))
          (region ((caseStudyEmpty \ pathBox (0, 0, 0) (3, 0, 0)) ∪
            (pathBox (0, 0, 0) (3, 0, 0) \ {(3, 0, 0)})) .empty))
        (region caseStudyEnv .environment)) := by
    refine g00_workspace_rule (by rw [hp10]; decide) (by rw [hp10]; decide)
      (by rw [hp10]; decide) (by rw [hp10]; decide)
  have hemid : (caseStudyEmpty \ pathBox (0, 0, 0) (3, 0, 0)) ∪
      (pathBox (0, 0, 0) (3, 0, 0) \ {(3, 0, 0)}) =
      {(0, 0, 0), (1, 0, 0), (2, 0, 0), (7, 0, 0), (10, 0, 0)} := by
    rw [hp10]; decide
  rw [hemid] at hn10
  have hn20 : ValidTriple
      (sepConj
        (sepConj
          (sepConj (region {(3, 0, 0)} .tool) (region caseStudyStock .stock))
          (region {(0, 0, 0), (1, 0, 0), (2, 0, 0), (7, 0, 0), (10, 0, 0)} .empty))
        (region caseStudyEnv .environment))
      scenarioAN20
      (sepConj
        (sepConj
          (sepConj (region {(6, 0, 0)} .tool)
            (region (caseStudyStock \ pathLin (3, 0, 0) (6, 0, 0)) .stock))
          (region ({(0, 0, 0), (1, 0, 0), (2, 0, 0), (7, 0, 0), (10, 0, 0)} ∪
            (pathLin (3, 0, 0) (6, 0, 0) \ {(6, 0, 0)})) .empty))
        (region caseStudyEnv .environment)) := by
    refine g01_rule_of_disjoint_empty (by rw [hp20]; decide) (by rw [hp20]; decide)
      (by rw [hp20]; decide) (by decide)
  have hst_empty : caseStudyStock \ pathLin (3, 0, 0) (6, 0, 0) = ∅ := by
    rw [hp20]; decide
  have hem_final : {(0, 0, 0), (1, 0, 0), (2, 0, 0), (7, 0, 0), (10, 0, 0)} ∪
      (pathLin (3, 0, 0) (6, 0, 0) \ {(6, 0, 0)}) =
      {(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0),
        (4, 0, 0), (5, 0, 0), (7, 0, 0), (10, 0, 0)} := by
    rw [hp20]; decide
  rw [hst_empty, hem_final] at hn20
  exact seq_rule hn10 hn20

/-- **Scenario B set intersection** (Section 7.3, `main.tex:842`):
`{6, 7, 8, 9} ∩ ({8, 9} ∪ ∅) = {8, 9} ≠ ∅`. -/
theorem caseStudy_scenarioB_intersection :
    pathBox (6, 0, 0) (9, 0, 0) ∩ (caseStudyEnv ∪ ∅) = {(8, 0, 0), (9, 0, 0)} ∧
    (pathBox (6, 0, 0) (9, 0, 0) ∩ caseStudyEnv).Nonempty := by
  have hp30 : pathBox (6, 0, 0) (9, 0, 0) = {(6, 0, 0), (7, 0, 0), (8, 0, 0), (9, 0, 0)} := by
    rw [pathBox_xAxis (by decide)]; decide
  rw [hp30]
  exact ⟨by decide, ⟨(8, 0, 0), by decide⟩⟩

/-- **Scenario B Spatial Data Race** (Section 7.3, `main.tex:845-848`):
because `V_path ∩ C_env = {8, 9} ≠ ∅`, claiming `ℛ(V_path, Tool) ∗ ℛ(C_env, Environment)` entails
`false`. -/
theorem caseStudy_scenarioB_spatial_data_race :
    entails
      (sepConj (region (pathBox (6, 0, 0) (9, 0, 0)) Status.tool)
        (region caseStudyEnv Status.environment))
      sFalse :=
  spatial_disjointness_collision Status.tool Status.environment
    caseStudy_scenarioB_intersection.2

/-- **Scenario B Deterministic Collision Fault** (Section 7.3, `main.tex:849`):
starting from the concrete Section 7.1 heap `caseStudyInitHeap`, executing Scenario A
(`N10 ; N20`) terminates in a post-heap `hA`, and executing `N30 G00 X9` from `hA`
deterministically transitions to `fault` (`F_G00`). -/
theorem caseStudy_scenarioB_deterministic_fault :
    ∃ hA : SpatialHeap Status,
      Eval (.seq scenarioAN10 scenarioAN20) caseStudyInitHeap (some hA) ∧
      scenarioAPost hA ∧
      Eval scenarioBN30 hA none := by
  obtain ⟨hnf, hpost⟩ := (validTriple_iff _ _ _).mp caseStudy_scenarioA_safe caseStudyInitHeap
    caseStudy_initHeap_satisfies_pre
  obtain ⟨r, hr⟩ := eval_total (.seq scenarioAN10 scenarioAN20) caseStudyInitHeap
  cases r with
  | none => exact absurd hr hnf
  | some hA =>
      have hsatA : scenarioAPost hA := hpost hA hr
      refine ⟨hA, hr, hsatA, ?_⟩
      apply g00_fault_of_obstacle
      have hsatA' := hsatA
      unfold scenarioAPost at hsatA'
      rw [sepConj_iff] at hsatA'
      rcases hsatA' with ⟨h123, hEnv, hd, heq, _, hrEnv⟩
      rw [region_iff] at hrEnv
      have h8_env : ((8, 0, 0) : Voxel) ∈ caseStudyEnv := by decide
      have h8_keys : ((8, 0, 0) : Voxel) ∈ hEnv.keys := by rw [hrEnv.1]; exact h8_env
      have h8_path : ((8, 0, 0) : Voxel) ∈ pathBox (6, 0, 0) (9, 0, 0) := by
        rw [pathBox_xAxis (by decide)]; decide
      refine ⟨(8, 0, 0), h8_path, Or.inl ?_⟩
      rw [heq, heapUnion_lookup_right_of_disjoint hd h8_keys, hrEnv.2 (8, 0, 0) h8_env]

attribute [nolint defsWithUnderscore]
  Store evalAxis ParserState.store ParserState.pos ParserState.cStock ParserState.cEmpty
  ParserState.cEnv workspaceAssertion CompiledTriple.vTool CompiledTriple.initState
  CompiledTriple.cmd CompiledTriple.finalPos CompiledTriple.pre CompiledTriple.post compileSeq
  compileProgram trace1DWorkspace trace1DProg trace1DStockRaw pointToolRaw caseStudyW caseStudyEnv
  caseStudyStock caseStudyEmpty caseStudyPre caseStudyInitHeap scenarioAN10 scenarioAN20
  scenarioBN30 scenarioAPost

end Papers.arxiv_2605_10437
