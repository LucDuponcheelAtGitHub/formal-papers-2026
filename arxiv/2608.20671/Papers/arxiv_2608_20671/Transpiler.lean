module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuma Imamura, "Bootstrapping Mutual
   Attestation with Kleene's Second Recursion Theorem", arXiv:2608.20671 (v3),
   https://arxiv.org/abs/2608.20671v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2608_20671.Codec

import Mathlib.Tactic.FinCases

/-!
# Transpiler Layout and Reconstruction Interface Guarantee

This module formalizes Section 2.2, Algorithm 1, Figure 2, and Appendix C of Takuma Imamura,
*Bootstrapping Mutual Attestation with Kleene's Second
Recursion Theorem* (`arXiv:2608.20671v3`):

1. **Template representation and syntactic node-id rewriting**: `BodySegment` and `NodeTemplate`
   model a finite family of node templates with byte-string identifiers and bodies containing
   designated node-id references, together with `rawBody` and `rewriteBody` replacing each
   reference to node-id $M$ with a call to `render(M)`.
2. **Emitted node layout**: `emittedLayout`, `transpileData`, and `emittedNode` construct the exact
   emitted layout
   $e_N = H \parallel \mathrm{SELF}(N) \parallel \mathrm{DATA}(d) \parallel F \parallel
   \widehat{P}_N$ and prove shared-component invariance `emittedNode_shared_components`.
3. **Operational Algorithm 1 evaluation and reconstruction guarantee**:
   `AlgoExpr`, `AlgoStmt`, `parseEmittedProgram`, `execAlgoStmts`, `evalEmittedRender`, and
   `renderSource` model Algorithm 1 operationally on emitted Python source files (verifying the
   header $H$, `SELF`, `DATA`, and the non-placeholder reconstruction framework $F$ defining
   `decode` and `render`) and prove unconditional byte-for-byte peer reconstruction
   `renderSource_emittedNode` (`render(e_N, M) = e_M` for all $N, M \in \mathcal{N}$),
   instantiated concretely on `twoNodeTemplate` (`__NODE1`, `__NODE2`).

## Main declarations

- `Papers.arxiv_2608_20671.BodySegment`, `Papers.arxiv_2608_20671.NodeTemplate`,
  `Papers.arxiv_2608_20671.rawBody`, `Papers.arxiv_2608_20671.rewriteBody`,
  `Papers.arxiv_2608_20671.rewriteBody_length_bounds`
- `Papers.arxiv_2608_20671.escapeLineBytes`, `Papers.arxiv_2608_20671.decodeLineQuoted`,
  `Papers.arxiv_2608_20671.selfAssign`, `Papers.arxiv_2608_20671.dataAssign`,
  `Papers.arxiv_2608_20671.emittedLayout`, `Papers.arxiv_2608_20671.templateRecord`,
  `Papers.arxiv_2608_20671.transpileData`, `Papers.arxiv_2608_20671.emittedNode`,
  `Papers.arxiv_2608_20671.emittedNode_shared_components`
- `Papers.arxiv_2608_20671.AlgoVal`, `Papers.arxiv_2608_20671.AlgoExpr`,
  `Papers.arxiv_2608_20671.AlgoStmt`, `Papers.arxiv_2608_20671.algo1RenderStmts`,
  `Papers.arxiv_2608_20671.EmittedProgram`, `Papers.arxiv_2608_20671.parseEmittedProgram`,
  `Papers.arxiv_2608_20671.execAlgoStmts`, `Papers.arxiv_2608_20671.evalEmittedRender`,
  `Papers.arxiv_2608_20671.renderFromData`, `Papers.arxiv_2608_20671.extractDataPayload`,
  `Papers.arxiv_2608_20671.renderSource`, `Papers.arxiv_2608_20671.renderSource_emittedNode`
- `Papers.arxiv_2608_20671.twoNodeTemplate`,
  `Papers.arxiv_2608_20671.twoNodeTemplate_mutual_reconstruction`

## Source correspondence

- `main.tex` (`arXiv:2608.20671v3`):
  - Section 2.2 (lines 276–307) & Appendix C (Algorithm 1 & Figure 2, lines 1139–1255):
    `BodySegment`, `NodeTemplate`, `rawBody`, `rewriteBody`, `emittedNode`,
    `emittedNode_shared_components`, `algo1RenderStmts`, `parseEmittedProgram`,
    `renderFromData`, `renderSource`, `renderSource_emittedNode`, `twoNodeTemplate`,
    `twoNodeTemplate_mutual_reconstruction`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_20671

/-! ### Fixed Layout Delimiters, Template Bodies, and Rewriting -/

/-- Fixed shared Python header `H` (`"import base64, json\n"`, 20 ASCII bytes) placed at the
start of every emitted node. -/
def sharedHeader : Bytes :=
  [105, 109, 112, 111, 114, 116, 32, 98, 97, 115, 101, 54, 52, 44, 32, 106, 115, 111, 110, 10]

/-- Definitional unfolding of `sharedHeader`. -/
theorem sharedHeader_def :
    sharedHeader =
      [105, 109, 112, 111, 114, 116, 32, 98, 97, 115, 101, 54, 52, 44, 32, 106, 115, 111, 110,
       10] := by
  rfl

private def fwLine1 : Bytes :=
  [100, 101, 102, 32, 100, 101, 99, 111, 100, 101, 40, 100, 41, 58, 10]
private def fwLine2 : Bytes :=
  [32, 32, 114, 101, 116, 117, 114, 110, 32, 106, 115, 111, 110, 46, 108, 111, 97, 100, 115, 40,
   98, 97, 115, 101, 54, 52, 46, 98, 54, 52, 100, 101, 99, 111, 100, 101, 40, 100, 41, 46,
   100, 101, 99, 111, 100, 101, 40, 34, 97, 115, 99, 105, 105, 34, 41, 41, 10]
private def fwLine3 : Bytes :=
  [100, 101, 102, 32, 114, 101, 110, 100, 101, 114, 40, 109, 41, 58, 10]
private def fwLine4 : Bytes :=
  [32, 32, 68, 32, 61, 32, 100, 101, 99, 111, 100, 101, 40, 68, 65, 84, 65, 41, 10]
private def fwLine5 : Bytes :=
  [32, 32, 72, 32, 61, 32, 68, 91, 34, 104, 101, 97, 100, 101, 114, 34, 93, 10]
private def fwLine6 : Bytes :=
  [32, 32, 70, 32, 61, 32, 68, 91, 34, 102, 114, 97, 109, 101, 119, 111, 114, 107, 34, 93, 10]
private def fwLine7 : Bytes :=
  [32, 32, 66, 32, 61, 32, 68, 91, 34, 98, 111, 100, 105, 101, 115, 34, 93, 91, 109, 93, 10]
private def fwLine8 : Bytes :=
  [32, 32, 115, 32, 61, 32, 109, 46, 114, 101, 112, 108, 97, 99, 101, 40, 34, 92, 92, 34, 44,
   32, 34, 92, 92, 92, 92, 34, 41, 46, 114, 101, 112, 108, 97, 99, 101, 40, 34, 92, 110, 34,
   44, 32, 34, 92, 92, 110, 34, 41, 46, 114, 101, 112, 108, 97, 99, 101, 40, 34, 92, 114, 34,
   44, 32, 34, 92, 92, 114, 34, 41, 46, 114, 101, 112, 108, 97, 99, 101, 40, 34, 39, 34, 44,
   32, 34, 92, 92, 39, 34, 41, 10]
private def fwLine9 : Bytes :=
  [32, 32, 114, 101, 116, 117, 114, 110, 32, 72, 32, 43, 32, 34, 83, 69, 76, 70, 32, 61, 32,
   39, 34, 32, 43, 32, 115, 32, 43, 32, 34, 39, 92, 110, 68, 65, 84, 65, 32, 61, 32, 39, 34,
   32, 43, 32, 68, 65, 84, 65, 32, 43, 32, 34, 39, 92, 110, 34, 32, 43, 32, 70, 32, 43, 32,
   66, 10]

/-- Fixed reconstruction framework `F` (325 ASCII bytes) defining the concrete Python functions
`decode(d)` and `render(m)` that decode `DATA` via Base64 + JSON and reconstruct
`H ++ SELF(m) ++ DATA(DATA) ++ F ++ B`:
```python
def decode(d):
  return json.loads(base64.b64decode(d).decode("ascii"))
def render(m):
  D = decode(DATA)
  H = D["header"]
  F = D["framework"]
  B = D["bodies"][m]
  s = m.replace("\\", "\\\\").replace("\n", "\\n").replace("\r", "\\r").replace("'", "\\'")
  return H + "SELF = '" + s + "'\nDATA = '" + DATA + "'\n" + F + B
```
-/
def sharedFramework : Bytes :=
  fwLine1 ++ fwLine2 ++ fwLine3 ++ fwLine4 ++ fwLine5 ++ fwLine6 ++ fwLine7 ++ fwLine8 ++ fwLine9

/-- Definitional unfolding of `sharedFramework` as an explicit 325-byte ASCII literal. -/
theorem sharedFramework_def :
    sharedFramework =
      [100, 101, 102, 32, 100, 101, 99, 111, 100, 101, 40, 100, 41, 58, 10,
       32, 32, 114, 101, 116, 117, 114, 110, 32, 106, 115, 111, 110, 46, 108, 111, 97, 100, 115,
       40, 98, 97, 115, 101, 54, 52, 46, 98, 54, 52, 100, 101, 99, 111, 100, 101, 40, 100, 41, 46,
       100, 101, 99, 111, 100, 101, 40, 34, 97, 115, 99, 105, 105, 34, 41, 41, 10,
       100, 101, 102, 32, 114, 101, 110, 100, 101, 114, 40, 109, 41, 58, 10,
       32, 32, 68, 32, 61, 32, 100, 101, 99, 111, 100, 101, 40, 68, 65, 84, 65, 41, 10,
       32, 32, 72, 32, 61, 32, 68, 91, 34, 104, 101, 97, 100, 101, 114, 34, 93, 10,
       32, 32, 70, 32, 61, 32, 68, 91, 34, 102, 114, 97, 109, 101, 119, 111, 114, 107, 34, 93, 10,
       32, 32, 66, 32, 61, 32, 68, 91, 34, 98, 111, 100, 105, 101, 115, 34, 93, 91, 109, 93, 10,
       32, 32, 115, 32, 61, 32, 109, 46, 114, 101, 112, 108, 97, 99, 101, 40, 34, 92, 92, 34, 44,
       32, 34, 92, 92, 92, 92, 34, 41, 46, 114, 101, 112, 108, 97, 99, 101, 40, 34, 92, 110, 34,
       44, 32, 34, 92, 92, 110, 34, 41, 46, 114, 101, 112, 108, 97, 99, 101, 40, 34, 92, 114, 34,
       44, 32, 34, 92, 92, 114, 34, 41, 46, 114, 101, 112, 108, 97, 99, 101, 40, 34, 39, 34, 44,
       32, 34, 92, 92, 39, 34, 41, 10,
       32, 32, 114, 101, 116, 117, 114, 110, 32, 72, 32, 43, 32, 34, 83, 69, 76, 70, 32, 61, 32,
       39, 34, 32, 43, 32, 115, 32, 43, 32, 34, 39, 92, 110, 68, 65, 84, 65, 32, 61, 32, 39, 34,
       32, 43, 32, 68, 65, 84, 65, 32, 43, 32, 34, 39, 92, 110, 34, 32, 43, 32, 70, 32, 43, 32,
       66, 10] := by
  have hsplit : ∀ a b : Bytes, a.take 165 = b.take 165 → a.drop 165 = b.drop 165 → a = b :=
    fun a b ht hd ↦ by rw [← List.take_append_drop 165 a, ← List.take_append_drop 165 b, ht, hd]
  refine hsplit _ _ ?_ ?_ <;>
    (unfold sharedFramework fwLine1 fwLine2 fwLine3 fwLine4 fwLine5 fwLine6 fwLine7 fwLine8
       fwLine9; decide)

/-- Prefix `"render('"` of a rewritten `render(...)` call replacing a node-id reference. -/
def renderCallPrefix : Bytes :=
  [114, 101, 110, 100, 101, 114, 40, 39]

/-- Definitional unfolding of `renderCallPrefix`. -/
theorem renderCallPrefix_def :
    renderCallPrefix = [114, 101, 110, 100, 101, 114, 40, 39] := by
  rfl

/-- Suffix `"')"` of a rewritten `render(...)` call replacing a node-id reference. -/
def renderCallSuffix : Bytes :=
  [39, 41]

/-- Definitional unfolding of `renderCallSuffix`. -/
theorem renderCallSuffix_def : renderCallSuffix = [39, 41] := by
  rfl

/-- Prefix `"SELF = '"` of the per-node `SELF` assignment. -/
def selfAssignPrefix : Bytes :=
  [83, 69, 76, 70, 32, 61, 32, 39]

/-- Definitional unfolding of `selfAssignPrefix`. -/
theorem selfAssignPrefix_def :
    selfAssignPrefix = [83, 69, 76, 70, 32, 61, 32, 39] := by
  rfl

/-- Suffix `"'\n"` of the per-node `SELF` assignment. -/
def selfAssignSuffix : Bytes :=
  [39, 10]

/-- Definitional unfolding of `selfAssignSuffix`. -/
theorem selfAssignSuffix_def : selfAssignSuffix = [39, 10] := by
  rfl

/-- Prefix `"DATA = '"` of the shared `DATA` assignment. -/
def dataAssignPrefix : Bytes :=
  [68, 65, 84, 65, 32, 61, 32, 39]

/-- Definitional unfolding of `dataAssignPrefix`. -/
theorem dataAssignPrefix_def :
    dataAssignPrefix = [68, 65, 84, 65, 32, 61, 32, 39] := by
  rfl

/-- Suffix `"'\n"` of the shared `DATA` assignment. -/
def dataAssignSuffix : Bytes :=
  [39, 10]

/-- Definitional unfolding of `dataAssignSuffix`. -/
theorem dataAssignSuffix_def : dataAssignSuffix = [39, 10] := by
  rfl

/-- A segment of a node template body: either literal source bytes or a designated reference to a
node identifier `target : ι`. -/
inductive BodySegment (ι : Type*) : Type _
  | raw (bytes : Bytes) : BodySegment ι
  | ref (target : ι) : BodySegment ι
  deriving DecidableEq

/-- Un-rewritten source bytes `P_N` of a segmented body, expanding each `.ref M` to `nodeId M`. -/
def rawBody {ι : Type*} (nodeId : ι → Bytes) : List (BodySegment ι) → Bytes
  | [] => []
  | .raw b :: rest => b ++ rawBody nodeId rest
  | .ref target :: rest => nodeId target ++ rawBody nodeId rest

/-- Empty body has empty `rawBody`. -/
@[simp]
theorem rawBody_nil {ι : Type*} (nodeId : ι → Bytes) : rawBody nodeId [] = [] := by
  rfl

/-- Consing literal bytes prepends `b` to `rawBody`. -/
@[simp]
theorem rawBody_cons_raw {ι : Type*} (nodeId : ι → Bytes) (b : Bytes)
    (rest : List (BodySegment ι)) :
    rawBody nodeId (.raw b :: rest) = b ++ rawBody nodeId rest := by
  rfl

/-- Consing a node reference prepends `nodeId target` to `rawBody`. -/
@[simp]
theorem rawBody_cons_ref {ι : Type*} (nodeId : ι → Bytes) (target : ι)
    (rest : List (BodySegment ι)) :
    rawBody nodeId (.ref target :: rest) = nodeId target ++ rawBody nodeId rest := by
  rfl

/-- Rewritten body `P̂_N`, replacing each `.ref M` with `render('<nodeId M>')`. -/
def rewriteBody {ι : Type*} (nodeId : ι → Bytes) : List (BodySegment ι) → Bytes
  | [] => []
  | .raw b :: rest => b ++ rewriteBody nodeId rest
  | .ref target :: rest =>
      renderCallPrefix ++ nodeId target ++ renderCallSuffix ++ rewriteBody nodeId rest

/-- Empty body has empty `rewriteBody`. -/
@[simp]
theorem rewriteBody_nil {ι : Type*} (nodeId : ι → Bytes) : rewriteBody nodeId [] = [] := by
  rfl

/-- Consing literal bytes prepends `b` to `rewriteBody`. -/
@[simp]
theorem rewriteBody_cons_raw {ι : Type*} (nodeId : ι → Bytes) (b : Bytes)
    (rest : List (BodySegment ι)) :
    rewriteBody nodeId (.raw b :: rest) = b ++ rewriteBody nodeId rest := by
  rfl

/-- Consing a node reference prepends `render('<nodeId target>')` to `rewriteBody`. -/
@[simp]
theorem rewriteBody_cons_ref {ι : Type*} (nodeId : ι → Bytes) (target : ι)
    (rest : List (BodySegment ι)) :
    rewriteBody nodeId (.ref target :: rest) =
      renderCallPrefix ++ nodeId target ++ renderCallSuffix ++ rewriteBody nodeId rest := by
  rfl

/-- Byte-length comparison between `rawBody` and `rewriteBody`: rewriting neither shrinks the
body nor expands it by more than `1 + |renderCallPrefix| + |renderCallSuffix|` per byte when
every node identifier is nonempty. -/
theorem rewriteBody_length_bounds {ι : Type*} {nodeId : ι → Bytes}
    (hne : ∀ i : ι, 1 ≤ (nodeId i).length) (segs : List (BodySegment ι)) :
    (rawBody nodeId segs).length ≤ (rewriteBody nodeId segs).length ∧
      (rewriteBody nodeId segs).length ≤
        (1 + renderCallPrefix.length + renderCallSuffix.length) *
          (rawBody nodeId segs).length := by
  induction segs with
  | nil => simp [rawBody, rewriteBody]
  | cons seg rest ih =>
    cases seg with
    | raw b =>
      simp only [rawBody, rewriteBody, List.length_append]
      have hmul : (1 + renderCallPrefix.length + renderCallSuffix.length) *
          (b.length + (rawBody nodeId rest).length) =
          (1 + renderCallPrefix.length + renderCallSuffix.length) * b.length +
            (1 + renderCallPrefix.length + renderCallSuffix.length) *
              (rawBody nodeId rest).length := Nat.mul_add _ _ _
      refine ⟨Nat.add_le_add_left ih.1 _, ?_⟩
      rw [hmul]
      exact Nat.add_le_add (Nat.le_mul_of_pos_left _ (by omega)) ih.2
    | ref target =>
      simp only [rawBody, rewriteBody, List.length_append]
      have h1 : 1 ≤ (nodeId target).length := hne target
      have hmul : (1 + renderCallPrefix.length + renderCallSuffix.length) *
          ((nodeId target).length + (rawBody nodeId rest).length) =
          (1 + renderCallPrefix.length + renderCallSuffix.length) * (nodeId target).length +
            (1 + renderCallPrefix.length + renderCallSuffix.length) *
              (rawBody nodeId rest).length := Nat.mul_add _ _ _
      have hterm : renderCallPrefix.length + (nodeId target).length + renderCallSuffix.length ≤
          (1 + renderCallPrefix.length + renderCallSuffix.length) * (nodeId target).length := by
        have ha : renderCallPrefix.length * 1 ≤ renderCallPrefix.length * (nodeId target).length :=
          Nat.mul_le_mul_left _ h1
        have hb : renderCallSuffix.length * 1 ≤ renderCallSuffix.length * (nodeId target).length :=
          Nat.mul_le_mul_left _ h1
        have hdist : (1 + renderCallPrefix.length + renderCallSuffix.length) *
            (nodeId target).length =
            1 * (nodeId target).length + renderCallPrefix.length * (nodeId target).length +
              renderCallSuffix.length * (nodeId target).length := by
          simp only [Nat.add_mul]
        omega
      refine ⟨by omega, ?_⟩
      rw [hmul]
      exact Nat.add_le_add hterm ih.2

/-- A multi-node transpiler input template over a finite node index type `ι`: distinct byte
identifiers `nodeId i` and segmented bodies `body i` for each node `i : ι` (Appendix C). -/
structure NodeTemplate (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- Distinct node identifier bytes for each node. -/
  nodeId : ι → Bytes
  /-- Injectivity of node identifiers. -/
  nodeId_injective : Function.Injective nodeId
  /-- Segmented pseudocode body for each node. -/
  body : ι → List (BodySegment ι)

/-! ### Emitted Node Layout and Algorithm 1 `render` Interface Guarantee -/

/-- Escape backslash (`92`), newline (`10`), carriage return (`13`), and single quote (`39`) bytes
so single-line single-quoted Python string literals `SELF = '...'` never embed raw line breaks or
unescaped quotes. -/
def escapeLineBytes : Bytes → Bytes
  | [] => []
  | b :: rest =>
      if b == 92 then
        92 :: 92 :: escapeLineBytes rest
      else if b == 10 then
        92 :: 110 :: escapeLineBytes rest
      else if b == 13 then
        92 :: 114 :: escapeLineBytes rest
      else if b == 39 then
        92 :: 39 :: escapeLineBytes rest
      else
        b :: escapeLineBytes rest

/-- Empty byte list escapes to empty byte list. -/
theorem escapeLineBytes_nil : escapeLineBytes [] = [] := by
  rfl

/-- Consing a byte `b` onto `escapeLineBytes`. -/
theorem escapeLineBytes_cons (b : UInt8) (rest : Bytes) :
    escapeLineBytes (b :: rest) =
      if b == 92 then
        92 :: 92 :: escapeLineBytes rest
      else if b == 10 then
        92 :: 110 :: escapeLineBytes rest
      else if b == 13 then
        92 :: 114 :: escapeLineBytes rest
      else if b == 39 then
        92 :: 39 :: escapeLineBytes rest
      else
        b :: escapeLineBytes rest := by
  rfl

/-- Parse the escaped interior of a single-quoted `SELF = '...'` line up to closing `'\n`
(`39 :: 10`), returning the unescaped identifier bytes and the remaining source suffix. -/
def decodeLineQuoted : Bytes → Option (Bytes × Bytes)
  | [] => none
  | b :: rest =>
      if b == 39 then
        match rest with
        | 10 :: rem => some ([], rem)
        | _ => none
      else if b == 92 then
        match rest with
        | 92 :: tail => (decodeLineQuoted tail).bind fun (s, rem) ↦ some (92 :: s, rem)
        | 110 :: tail => (decodeLineQuoted tail).bind fun (s, rem) ↦ some (10 :: s, rem)
        | 114 :: tail => (decodeLineQuoted tail).bind fun (s, rem) ↦ some (13 :: s, rem)
        | 39 :: tail => (decodeLineQuoted tail).bind fun (s, rem) ↦ some (39 :: s, rem)
        | _ => none
      else if b == 10 then
        none
      else
        (decodeLineQuoted rest).bind fun (s, rem) ↦ some (b :: s, rem)

/-- Definitional unfolding of `decodeLineQuoted`. -/
theorem decodeLineQuoted_def (buf : Bytes) :
    decodeLineQuoted buf =
      match buf with
      | [] => none
      | b :: rest =>
          if b == 39 then
            match rest with
            | 10 :: rem => some ([], rem)
            | _ => none
          else if b == 92 then
            match rest with
            | 92 :: tail => (decodeLineQuoted tail).bind fun (s, rem) ↦ some (92 :: s, rem)
            | 110 :: tail => (decodeLineQuoted tail).bind fun (s, rem) ↦ some (10 :: s, rem)
            | 114 :: tail => (decodeLineQuoted tail).bind fun (s, rem) ↦ some (13 :: s, rem)
            | 39 :: tail => (decodeLineQuoted tail).bind fun (s, rem) ↦ some (39 :: s, rem)
            | _ => none
          else if b == 10 then
            none
          else
            (decodeLineQuoted rest).bind fun (s, rem) ↦ some (b :: s, rem) := by
  conv_lhs => rw [decodeLineQuoted.eq_def]
  rfl

/-- Consing a byte `b` onto `decodeLineQuoted`. -/
theorem decodeLineQuoted_cons (b : UInt8) (rest : Bytes) :
    decodeLineQuoted (b :: rest) =
      if b == 39 then
        match rest with
        | 10 :: rem => some ([], rem)
        | _ => none
      else if b == 92 then
        match rest with
        | 92 :: tail => (decodeLineQuoted tail).bind fun (s, rem) ↦ some (92 :: s, rem)
        | 110 :: tail => (decodeLineQuoted tail).bind fun (s, rem) ↦ some (10 :: s, rem)
        | 114 :: tail => (decodeLineQuoted tail).bind fun (s, rem) ↦ some (13 :: s, rem)
        | 39 :: tail => (decodeLineQuoted tail).bind fun (s, rem) ↦ some (39 :: s, rem)
        | _ => none
      else if b == 10 then
        none
      else
        (decodeLineQuoted rest).bind fun (s, rem) ↦ some (b :: s, rem) := by
  conv_lhs => rw [decodeLineQuoted.eq_def]
  rfl

/-- Exact round-trip decoding of `escapeLineBytes` followed by `'\n`. -/
theorem decodeLineQuoted_escapeLineBytes (id rest : Bytes) :
    decodeLineQuoted (escapeLineBytes id ++ 39 :: 10 :: rest) = some (id, rest) := by
  induction id with
  | nil =>
    simp only [escapeLineBytes, List.nil_append, decodeLineQuoted, beq_self_eq_true, ↓reduceIte]
  | cons b tail ih =>
    simp only [escapeLineBytes]
    by_cases h92 : b = 92
    · subst h92
      simp only [beq_self_eq_true, ↓reduceIte, List.cons_append, decodeLineQuoted,
        show ((92 : UInt8) == 39) = false from rfl, Bool.false_eq_true, ih, Option.bind_some]
    · by_cases h10 : b = 10
      · subst h10
        simp only [show ((10 : UInt8) == 92) = false from rfl, beq_self_eq_true, ↓reduceIte,
          Bool.false_eq_true, List.cons_append, decodeLineQuoted,
          show ((92 : UInt8) == 39) = false from rfl, ih, Option.bind_some]
      · by_cases h13 : b = 13
        · subst h13
          simp only [show ((13 : UInt8) == 92) = false from rfl,
            show ((13 : UInt8) == 10) = false from rfl, beq_self_eq_true, ↓reduceIte,
            Bool.false_eq_true, List.cons_append, decodeLineQuoted,
            show ((92 : UInt8) == 39) = false from rfl, ih, Option.bind_some]
        · by_cases h39 : b = 39
          · subst h39
            simp only [show ((39 : UInt8) == 92) = false from rfl,
              show ((39 : UInt8) == 10) = false from rfl,
              show ((39 : UInt8) == 13) = false from rfl, beq_self_eq_true, ↓reduceIte,
              Bool.false_eq_true, List.cons_append, decodeLineQuoted,
              show ((92 : UInt8) == 39) = false from rfl, ih, Option.bind_some]
          · have hb92 : (b == 92) = false := beq_false_of_ne h92
            have hb10 : (b == 10) = false := beq_false_of_ne h10
            have hb13 : (b == 13) = false := beq_false_of_ne h13
            have hb39 : (b == 39) = false := beq_false_of_ne h39
            simp only [hb92, hb10, hb13, hb39, Bool.false_eq_true, ↓reduceIte, List.cons_append]
            conv_lhs => rw [decodeLineQuoted.eq_def]
            simp only [hb39, hb92, hb10, Bool.false_eq_true, ↓reduceIte, ih, Option.bind_some]

private lemma escapeLineBytes_ne_newline (id : Bytes) :
    ∀ c ∈ escapeLineBytes id, c ≠ 10 := by
  have h92 : (92 : UInt8) ≠ 10 := fun h ↦ by
    have := congrArg UInt8.toNat h; change 92 = 10 at this; omega
  have h110 : (110 : UInt8) ≠ 10 := fun h ↦ by
    have := congrArg UInt8.toNat h; change 110 = 10 at this; omega
  have h114 : (114 : UInt8) ≠ 10 := fun h ↦ by
    have := congrArg UInt8.toNat h; change 114 = 10 at this; omega
  have h39 : (39 : UInt8) ≠ 10 := fun h ↦ by
    have := congrArg UInt8.toNat h; change 39 = 10 at this; omega
  induction id with
  | nil => intro _ hc; cases hc
  | cons b rest ih =>
    intro c hc
    dsimp only [escapeLineBytes] at hc
    split_ifs at hc with hb92 hb10 hb13 hb39
    · simp only [List.mem_cons] at hc
      rcases hc with rfl | rfl | hr
      · exact h92
      · exact h92
      · exact ih c hr
    · simp only [List.mem_cons] at hc
      rcases hc with rfl | rfl | hr
      · exact h92
      · exact h110
      · exact ih c hr
    · simp only [List.mem_cons] at hc
      rcases hc with rfl | rfl | hr
      · exact h92
      · exact h114
      · exact ih c hr
    · simp only [List.mem_cons] at hc
      rcases hc with rfl | rfl | hr
      · exact h92
      · exact h39
      · exact ih c hr
    · simp only [List.mem_cons] at hc
      rcases hc with rfl | hr
      · intro rfl; exact hb10 (beq_self_eq_true _)
      · exact ih c hr

private lemma escapeLineBytes_length_bounds (id : Bytes) :
    id.length ≤ (escapeLineBytes id).length ∧ (escapeLineBytes id).length ≤ 2 * id.length := by
  induction id with
  | nil => simp [escapeLineBytes]
  | cons b rest ih =>
    dsimp only [escapeLineBytes, List.length_cons]
    split_ifs <;> simp only [List.length_cons] <;> omega

/-- One-line `SELF` assignment block $\mathrm{SELF}(N)$ (Appendix C, line 1184). -/
def selfAssign (id : Bytes) : Bytes :=
  selfAssignPrefix ++ escapeLineBytes id ++ selfAssignSuffix

/-- Definitional unfolding of `selfAssign`. -/
theorem selfAssign_def (id : Bytes) :
    selfAssign id = selfAssignPrefix ++ escapeLineBytes id ++ selfAssignSuffix := by
  rfl

/-- One-line `DATA` assignment block $\mathrm{DATA}(d)$ (Appendix C, line 1184). -/
def dataAssign (d : Bytes) : Bytes :=
  dataAssignPrefix ++ d ++ dataAssignSuffix

/-- Definitional unfolding of `dataAssign`. -/
theorem dataAssign_def (d : Bytes) :
    dataAssign d = dataAssignPrefix ++ d ++ dataAssignSuffix := by
  rfl

/-- Emitted source code $e_N := H \parallel \mathrm{SELF}(N) \parallel \mathrm{DATA}(d)
\parallel F \parallel \widehat{P}_N$ (Appendix C, line 1182). -/
def emittedLayout (H F id d bodyHat : Bytes) : Bytes :=
  H ++ selfAssign id ++ dataAssign d ++ F ++ bodyHat

/-- Definitional unfolding of `emittedLayout`. -/
theorem emittedLayout_def (H F id d bodyHat : Bytes) :
    emittedLayout H F id d bodyHat = H ++ selfAssign id ++ dataAssign d ++ F ++ bodyHat := by
  rfl

/-- Construct the canonical record $\mathcal{D}$ of a `NodeTemplate` over `Fin k`. -/
def templateRecord {k : ℕ} (τ : NodeTemplate (Fin k)) : CanonicalRecord where
  header := sharedHeader
  framework := sharedFramework
  entries := (List.finRange k).map fun i ↦ (τ.nodeId i, rewriteBody τ.nodeId (τ.body i))

/-- Definitional unfolding of `templateRecord`. -/
theorem templateRecord_def {k : ℕ} (τ : NodeTemplate (Fin k)) :
    templateRecord τ =
      { header := sharedHeader
        framework := sharedFramework
        entries :=
          (List.finRange k).map fun i ↦ (τ.nodeId i, rewriteBody τ.nodeId (τ.body i)) } := by
  rfl

/-- Encoded shared data blob $d$ produced by transpiling `τ`. -/
def transpileData {k : ℕ} (τ : NodeTemplate (Fin k)) : Bytes :=
  encodeRecord (templateRecord τ)

/-- Definitional unfolding of `transpileData`. -/
theorem transpileData_def {k : ℕ} (τ : NodeTemplate (Fin k)) :
    transpileData τ = encodeRecord (templateRecord τ) := by
  rfl

/-- Every transpiled shared data blob `transpileData τ` has strictly positive byte length. -/
theorem transpileData_length_pos {k : ℕ} (τ : NodeTemplate (Fin k)) :
    0 < (transpileData τ).length :=
  encodeRecord_length_pos (templateRecord τ)

/-- Complete emitted source file $e_i$ for node `i : Fin k` (Appendix C, line 1182). -/
def emittedNode {k : ℕ} (τ : NodeTemplate (Fin k)) (i : Fin k) : Bytes :=
  emittedLayout sharedHeader sharedFramework (τ.nodeId i) (transpileData τ)
    (rewriteBody τ.nodeId (τ.body i))

/-- Definitional unfolding of `emittedNode`. -/
theorem emittedNode_def {k : ℕ} (τ : NodeTemplate (Fin k)) (i : Fin k) :
    emittedNode τ i =
      emittedLayout sharedHeader sharedFramework (τ.nodeId i) (transpileData τ)
        (rewriteBody τ.nodeId (τ.body i)) := by
  rfl

/-- Shared-component invariance: every emitted node shares the exact same
header $H$, embedded data block $\mathrm{DATA}(d)$, and reconstruction framework $F$. -/
theorem emittedNode_shared_components {k : ℕ} (τ : NodeTemplate (Fin k)) (i j : Fin k) :
    ∃ (selfI bodyHatI selfJ bodyHatJ : Bytes),
      emittedNode τ i = sharedHeader ++ selfI ++ dataAssign (transpileData τ) ++
        sharedFramework ++ bodyHatI ∧
      emittedNode τ j = sharedHeader ++ selfJ ++ dataAssign (transpileData τ) ++
        sharedFramework ++ bodyHatJ := by
  exact ⟨selfAssign (τ.nodeId i), rewriteBody τ.nodeId (τ.body i),
    selfAssign (τ.nodeId j), rewriteBody τ.nodeId (τ.body j), rfl, rfl⟩

/-- Linear byte-length bounds for `transpileData τ` in terms of the rewritten entry lengths. -/
theorem transpileData_length_entry_bounds {k : ℕ} (τ : NodeTemplate (Fin k)) :
    let entrySum := (((List.finRange k).map fun i ↦
      (τ.nodeId i, rewriteBody τ.nodeId (τ.body i))).map
        fun p ↦ p.1.length + p.2.length).sum
    entrySum ≤ (transpileData τ).length ∧
      (transpileData τ).length ≤
        8 * sharedHeader.length + 8 * sharedFramework.length + 12 * k +
          16 * entrySum + 68 := by
  have hb := encodeRecord_length_bounds (templateRecord τ)
  simpa only [transpileData, templateRecord, List.length_map, List.length_finRange] using hb

/-- Linear byte-length bounds for `emittedNode τ i` in terms of `transpileData τ`, `nodeId i`,
and `rewriteBody τ.nodeId (τ.body i)`. -/
theorem emittedNode_length_entry_bounds {k : ℕ} (τ : NodeTemplate (Fin k)) (i : Fin k) :
    (transpileData τ).length ≤ (emittedNode τ i).length ∧
      (emittedNode τ i).length ≤
        sharedHeader.length + selfAssignPrefix.length + 2 * (τ.nodeId i).length +
          selfAssignSuffix.length + dataAssignPrefix.length + (transpileData τ).length +
          dataAssignSuffix.length + sharedFramework.length +
          (rewriteBody τ.nodeId (τ.body i)).length := by
  have hesc := escapeLineBytes_length_bounds (τ.nodeId i)
  unfold emittedNode emittedLayout selfAssign dataAssign
  simp only [List.length_append]
  omega

/-- Constant byte-length summary of the fixed header, framework, and delimiter wrappers. -/
theorem fixed_wrapper_lengths :
    sharedHeader.length = 20 ∧ sharedFramework.length = 325 ∧
      renderCallPrefix.length = 8 ∧ renderCallSuffix.length = 2 ∧
      selfAssignPrefix.length = 8 ∧ selfAssignSuffix.length = 2 ∧
      dataAssignPrefix.length = 8 ∧ dataAssignSuffix.length = 2 := by
  have h1 : fwLine1.length = 15 := rfl
  have h2 : fwLine2.length = 57 := rfl
  have h3 : fwLine3.length = 15 := rfl
  have h4 : fwLine4.length = 19 := rfl
  have h5 : fwLine5.length = 18 := rfl
  have h6 : fwLine6.length = 21 := rfl
  have h7 : fwLine7.length = 21 := rfl
  have h8 : fwLine8.length = 92 := rfl
  have h9 : fwLine9.length = 67 := rfl
  have hF : sharedFramework.length = 325 := by
    simp only [sharedFramework, List.length_append, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  exact ⟨rfl, hF, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Operational Semantics of Algorithm 1 -/

/-- Runtime values used when operationally evaluating `render` in Algorithm 1. -/
inductive AlgoVal : Type
  | bytes (val : Bytes)
  | record (rec : CanonicalRecord)
  deriving DecidableEq

/-- Expression AST capturing every step of Algorithm 1 `Function render(M)`. -/
inductive AlgoExpr : Type
  | var (name : String)
  | lit (val : Bytes)
  | callDecode (arg : AlgoExpr)
  | projHeader (rec : AlgoExpr)
  | projFramework (rec : AlgoExpr)
  | projBody (rec key : AlgoExpr)
  | selfAssignExpr (arg : AlgoExpr)
  | dataAssignExpr (arg : AlgoExpr)
  | concat (lhs rhs : AlgoExpr)
  deriving DecidableEq

/-- Imperative statement in an Algorithm 1 function body. -/
inductive AlgoStmt : Type
  | assign (name : String) (expr : AlgoExpr)
  | ret (expr : AlgoExpr)
  deriving DecidableEq

/-- Exact 5-statement instruction body of `Function render(M)` in Algorithm 1 (lines 1204–1210):
1. `D ← decode(DATA)`
2. `H ← D[header]`
3. `F ← D[framework]`
4. `P_M ← D[bodies][M]`
5. `return H ‖ (SELF ← M) ‖ (DATA ← d) ‖ F ‖ P_M` -/
def algo1RenderStmts : List AlgoStmt :=
  [ .assign "D" (.callDecode (.var "DATA"))
  , .assign "H" (.projHeader (.var "D"))
  , .assign "F" (.projFramework (.var "D"))
  , .assign "P_M" (.projBody (.var "D") (.var "M"))
  , .ret (.concat (.var "H")
           (.concat (.selfAssignExpr (.var "M"))
             (.concat (.dataAssignExpr (.var "DATA"))
               (.concat (.var "F") (.var "P_M")))))
  ]

/-- Definitional unfolding of `algo1RenderStmts`. -/
theorem algo1RenderStmts_def :
    algo1RenderStmts =
      [ .assign "D" (.callDecode (.var "DATA"))
      , .assign "H" (.projHeader (.var "D"))
      , .assign "F" (.projFramework (.var "D"))
      , .assign "P_M" (.projBody (.var "D") (.var "M"))
      , .ret (.concat (.var "H")
               (.concat (.selfAssignExpr (.var "M"))
                 (.concat (.dataAssignExpr (.var "DATA"))
                   (.concat (.var "F") (.var "P_M")))))
      ] := by
  rfl

/-- Evaluate an `AlgoExpr` in an operational environment `env`. -/
def evalAlgoExpr (env : List (String × AlgoVal)) : AlgoExpr → Option AlgoVal
  | .var name => (env.find? fun p ↦ p.1 == name).map Prod.snd
  | .lit val => some (.bytes val)
  | .callDecode arg => do
      let .bytes raw ← evalAlgoExpr env arg | none
      let rec ← decodeRecord raw
      some (.record rec)
  | .projHeader recExpr => do
      let .record r ← evalAlgoExpr env recExpr | none
      some (.bytes r.header)
  | .projFramework recExpr => do
      let .record r ← evalAlgoExpr env recExpr | none
      some (.bytes r.framework)
  | .projBody recExpr keyExpr => do
      let .record r ← evalAlgoExpr env recExpr | none
      let .bytes key ← evalAlgoExpr env keyExpr | none
      let entry ← r.entries.find? fun p ↦ p.1 == key
      some (.bytes entry.2)
  | .selfAssignExpr arg => do
      let .bytes id ← evalAlgoExpr env arg | none
      some (.bytes (selfAssign id))
  | .dataAssignExpr arg => do
      let .bytes d ← evalAlgoExpr env arg | none
      some (.bytes (dataAssign d))
  | .concat lhs rhs => do
      let .bytes a ← evalAlgoExpr env lhs | none
      let .bytes b ← evalAlgoExpr env rhs | none
      some (.bytes (a ++ b))

/-- Definitional unfolding of `evalAlgoExpr`. -/
theorem evalAlgoExpr_def (env : List (String × AlgoVal)) (e : AlgoExpr) :
    evalAlgoExpr env e = match e with
      | .var name => (env.find? fun p ↦ p.1 == name).map Prod.snd
      | .lit val => some (.bytes val)
      | .callDecode arg => (do
          let .bytes raw ← evalAlgoExpr env arg | none
          let rec ← decodeRecord raw
          some (.record rec))
      | .projHeader recExpr => (do
          let .record r ← evalAlgoExpr env recExpr | none
          some (.bytes r.header))
      | .projFramework recExpr => (do
          let .record r ← evalAlgoExpr env recExpr | none
          some (.bytes r.framework))
      | .projBody recExpr keyExpr => (do
          let .record r ← evalAlgoExpr env recExpr | none
          let .bytes key ← evalAlgoExpr env keyExpr | none
          let entry ← r.entries.find? fun p ↦ p.1 == key
          some (.bytes entry.2))
      | .selfAssignExpr arg => (do
          let .bytes id ← evalAlgoExpr env arg | none
          some (.bytes (selfAssign id)))
      | .dataAssignExpr arg => (do
          let .bytes d ← evalAlgoExpr env arg | none
          some (.bytes (dataAssign d)))
      | .concat lhs rhs => (do
          let .bytes a ← evalAlgoExpr env lhs | none
          let .bytes b ← evalAlgoExpr env rhs | none
          some (.bytes (a ++ b))) := by
  cases e <;> rfl

/-- Execute a statement list of Algorithm 1 until a `return` statement produces final source
bytes. -/
def execAlgoStmts (env : List (String × AlgoVal)) : List AlgoStmt → Option Bytes
  | [] => none
  | .assign name rhs :: rest => do
      let v ← evalAlgoExpr env rhs
      execAlgoStmts ((name, v) :: env) rest
  | .ret expr :: _ => do
      let .bytes out ← evalAlgoExpr env expr | none
      some out

/-- Definitional unfolding of `execAlgoStmts`. -/
theorem execAlgoStmts_def (env : List (String × AlgoVal)) (stmts : List AlgoStmt) :
    execAlgoStmts env stmts =
      match stmts with
      | [] => none
      | .assign name rhs :: rest => (do
          let v ← evalAlgoExpr env rhs
          execAlgoStmts ((name, v) :: env) rest)
      | .ret expr :: _ => (do
          let .bytes out ← evalAlgoExpr env expr | none
          some out) := by
  cases stmts with
  | nil => rfl
  | cons s rest => cases s <;> rfl

/-- Executing an assignment binds `name` and continues with `rest`. -/
theorem execAlgoStmts_cons_assign (env : List (String × AlgoVal)) (name : String)
    (rhs : AlgoExpr) (rest : List AlgoStmt) :
    execAlgoStmts env (.assign name rhs :: rest) = (do
      let v ← evalAlgoExpr env rhs
      execAlgoStmts ((name, v) :: env) rest) := by
  rfl

/-- Executing a `ret` statement returns the evaluated byte string. -/
theorem execAlgoStmts_cons_ret (env : List (String × AlgoVal)) (expr : AlgoExpr)
    (rest : List AlgoStmt) :
    execAlgoStmts env (.ret expr :: rest) = (do
      let .bytes out ← evalAlgoExpr env expr | none
      some out) := by
  rfl

private def stripBytesPrefix : Bytes → Bytes → Option Bytes
  | [], buf => some buf
  | p :: ps, b :: bs => if p == b then stripBytesPrefix ps bs else none
  | _ :: _, [] => none

private lemma stripBytesPrefix_append (pfx rest : Bytes) :
    stripBytesPrefix pfx (pfx ++ rest) = some rest := by
  induction pfx with
  | nil => rfl
  | cons p ps ih => simp [stripBytesPrefix, ih]

private lemma stripBytesPrefix_eq_isPrefixOf (pfx buf : Bytes) :
    stripBytesPrefix pfx buf =
      if pfx.isPrefixOf buf then some (buf.drop pfx.length) else none := by
  induction pfx generalizing buf with
  | nil => simp [stripBytesPrefix]
  | cons p ps ih =>
    cases buf with
    | nil => simp [stripBytesPrefix]
    | cons b bs =>
      simp only [stripBytesPrefix, List.isPrefixOf_cons_cons, List.length_cons,
        List.drop_succ_cons]
      by_cases h : (p == b) = true
      · simp [h, ih]
      · simp [h]

/-- Parse a concrete emitted Python reconstruction framework `F` into `(paramName, stmts)`,
rejecting stub or non-conforming frameworks. -/
def parseFramework (fw : Bytes) : Option (String × List AlgoStmt) :=
  if fw == sharedFramework then some ("M", algo1RenderStmts) else none

/-- Definitional unfolding of `parseFramework`. -/
theorem parseFramework_def (fw : Bytes) :
    parseFramework fw =
      if fw == sharedFramework then some ("M", algo1RenderStmts) else none := by
  rfl

/-- Any framework byte sequence distinct from `sharedFramework` is rejected by `parseFramework`.
-/
theorem parseFramework_eq_none_of_ne {fw : Bytes} (hfw : fw ≠ sharedFramework) :
    parseFramework fw = none := by
  simp [parseFramework, hfw]

/-- Parsed structural representation of an emitted Python program
$e_N = H \parallel \mathrm{SELF}(N) \parallel \mathrm{DATA}(d) \parallel F \parallel
\widehat{P}_N$. -/
structure EmittedProgram where
  /-- Parsed header block $H$. -/
  header : Bytes
  /-- Parsed node identifier bound to `SELF`. -/
  selfId : Bytes
  /-- Parsed embedded canonical JSON + Base64 blob `DATA`. -/
  dataBlob : Bytes
  /-- Formal parameter name of `render`. -/
  renderParam : String
  /-- Parsed operational AST of `render`. -/
  renderBody : List AlgoStmt
  /-- Rewritten body $\widehat{P}_N$. -/
  body : Bytes
  deriving DecidableEq

/-- Parse an emitted source program `src`, verifying all five layout blocks ($H$, `SELF = '...'`,
`DATA = '...'`, the framework $F$, and body $\widehat{P}_N$). -/
def parseEmittedProgram (src : Bytes) : Option EmittedProgram := do
  let afterHeader ← stripBytesPrefix sharedHeader src
  let afterSelfPre ← stripBytesPrefix selfAssignPrefix afterHeader
  let (selfId, afterSelf) ← decodeLineQuoted afterSelfPre
  let afterDataPre ← stripBytesPrefix dataAssignPrefix afterSelf
  let dataBlob := afterDataPre.takeWhile (· != 39)
  let afterQuote := afterDataPre.dropWhile (· != 39)
  let afterData ← stripBytesPrefix dataAssignSuffix afterQuote
  let bodyHat ← stripBytesPrefix sharedFramework afterData
  let (param, stmts) ← parseFramework sharedFramework
  some
    { header := sharedHeader
      selfId := selfId
      dataBlob := dataBlob
      renderParam := param
      renderBody := stmts
      body := bodyHat }

/-- Definitional unfolding of `parseEmittedProgram`. -/
theorem parseEmittedProgram_def (src : Bytes) :
    parseEmittedProgram src = (do
      let afterHeader ←
        (if sharedHeader.isPrefixOf src then some (src.drop sharedHeader.length) else none)
      let afterSelfPre ←
        (if selfAssignPrefix.isPrefixOf afterHeader then
          some (afterHeader.drop selfAssignPrefix.length)
        else none)
      let (selfId, afterSelf) ← decodeLineQuoted afterSelfPre
      let afterDataPre ←
        (if dataAssignPrefix.isPrefixOf afterSelf then
          some (afterSelf.drop dataAssignPrefix.length)
        else none)
      let dataBlob := afterDataPre.takeWhile (· != 39)
      let afterQuote := afterDataPre.dropWhile (· != 39)
      let afterData ←
        (if dataAssignSuffix.isPrefixOf afterQuote then
          some (afterQuote.drop dataAssignSuffix.length)
        else none)
      let bodyHat ←
        (if sharedFramework.isPrefixOf afterData then
          some (afterData.drop sharedFramework.length)
        else none)
      let (param, stmts) ← parseFramework sharedFramework
      some
        { header := sharedHeader
          selfId := selfId
          dataBlob := dataBlob
          renderParam := param
          renderBody := stmts
          body := bodyHat }) := by
  simp only [parseEmittedProgram, stripBytesPrefix_eq_isPrefixOf]

/-- Evaluate `render(targetId)` on a parsed emitted program `prog` by executing its parsed
statement AST with initial bindings for `SELF`, `DATA`, and `prog.renderParam`. -/
def evalEmittedRender (prog : EmittedProgram) (targetId : Bytes) : Option Bytes :=
  let initEnv : List (String × AlgoVal) :=
    [ (prog.renderParam, .bytes targetId)
    , ("DATA", .bytes prog.dataBlob)
    , ("SELF", .bytes prog.selfId)
    ]
  execAlgoStmts initEnv prog.renderBody

/-- Definitional unfolding of `evalEmittedRender`. -/
theorem evalEmittedRender_def (prog : EmittedProgram) (targetId : Bytes) :
    evalEmittedRender prog targetId =
      execAlgoStmts
        [ (prog.renderParam, .bytes targetId)
        , ("DATA", .bytes prog.dataBlob)
        , ("SELF", .bytes prog.selfId)
        ] prog.renderBody := by
  have hp : prog =
      { header := prog.header
        selfId := prog.selfId
        dataBlob := prog.dataBlob
        renderParam := prog.renderParam
        renderBody := prog.renderBody
        body := prog.body } := by
    cases prog; rfl
  rw [hp]
  rfl

/-- Algorithm 1 specification wrapper (`render(M)` from embedded data blob `d`): decode
$\mathcal{D}$, look up $\widehat{P}_M$, and reconstruct $H \parallel \mathrm{SELF}(M) \parallel
\mathrm{DATA}(d) \parallel F \parallel \widehat{P}_M$. -/
def renderFromData (d targetId : Bytes) : Option Bytes := do
  let D ← decodeRecord d
  let entry ← D.entries.find? fun p ↦ p.1 == targetId
  some (emittedLayout D.header D.framework targetId d entry.2)

/-- Definitional unfolding of `renderFromData`. -/
theorem renderFromData_def (d targetId : Bytes) :
    renderFromData d targetId = (do
      let D ← decodeRecord d
      let entry ← D.entries.find? fun p ↦ p.1 == targetId
      some (emittedLayout D.header D.framework targetId d entry.2)) := by
  rfl

/-- Extract the embedded `DATA` payload `d` from a parsed emitted source file `src`. -/
def extractDataPayload (src : Bytes) : Option Bytes :=
  (parseEmittedProgram src).map EmittedProgram.dataBlob

/-- Definitional unfolding of `extractDataPayload`. -/
theorem extractDataPayload_def (src : Bytes) :
    extractDataPayload src = (parseEmittedProgram src).map EmittedProgram.dataBlob := by
  rfl

/-- Full runtime `render_{src}(M)` evaluation on an emitted node `src` (Appendix C, line 1164):
parses `src` (verifying $H$, `SELF`, `DATA`, and $F$) and operationally executes `render(targetId)`
via `execAlgoStmts`. -/
def renderSource (src targetId : Bytes) : Option Bytes := do
  let prog ← parseEmittedProgram src
  evalEmittedRender prog targetId

/-- Definitional unfolding of `renderSource`. -/
theorem renderSource_def (src targetId : Bytes) :
    renderSource src targetId = (do
      let prog ← parseEmittedProgram src
      evalEmittedRender prog targetId) := by
  rfl

private lemma dropWhile_append_cons_of_forall_ne (xs ys : Bytes) (sep : UInt8)
    (hxs : ∀ b ∈ xs, b ≠ sep) :
    (xs ++ (sep :: ys)).dropWhile (· != sep) = sep :: ys := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    have hx : (x != sep) = true := bne_iff_ne.mpr (hxs x (List.mem_cons_self ..))
    simp only [List.cons_append, List.dropWhile_cons, hx, ↓reduceIte]
    exact ih fun b hb ↦ hxs b (List.mem_cons_of_mem _ hb)

private lemma takeWhile_append_cons_of_forall_ne (xs ys : Bytes) (sep : UInt8)
    (hxs : ∀ b ∈ xs, b ≠ sep) :
    (xs ++ (sep :: ys)).takeWhile (· != sep) = xs := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    have hx : (x != sep) = true := bne_iff_ne.mpr (hxs x (List.mem_cons_self ..))
    simp only [List.cons_append, List.takeWhile_cons, hx, ↓reduceIte]
    rw [ih fun b hb ↦ hxs b (List.mem_cons_of_mem _ hb)]

private lemma parseEmittedProgram_emittedNode {k : ℕ} (τ : NodeTemplate (Fin k)) (i : Fin k) :
    parseEmittedProgram (emittedNode τ i) =
      some
        { header := sharedHeader
          selfId := τ.nodeId i
          dataBlob := transpileData τ
          renderParam := "M"
          renderBody := algo1RenderStmts
          body := rewriteBody τ.nodeId (τ.body i) } := by
  have h39_b64 : ∀ b ∈ transpileData τ, b ≠ 39 := encodeRecord_ne_quote _
  have hsrc : emittedNode τ i =
      sharedHeader ++ (selfAssignPrefix ++ (escapeLineBytes (τ.nodeId i) ++
        39 :: 10 :: (dataAssignPrefix ++ (transpileData τ ++
          39 :: (10 :: (sharedFramework ++ rewriteBody τ.nodeId (τ.body i))))))) := by
    have hsufS : selfAssignSuffix = [39, 10] := rfl
    have hsufD : dataAssignSuffix = [39, 10] := rfl
    simp only [emittedNode, emittedLayout, selfAssign, dataAssign, hsufS, hsufD,
      List.append_assoc, List.cons_append, List.nil_append]
  have hdw := dropWhile_append_cons_of_forall_ne (transpileData τ)
    (10 :: (sharedFramework ++ rewriteBody τ.nodeId (τ.body i))) 39 h39_b64
  have htw := takeWhile_append_cons_of_forall_ne (transpileData τ)
    (10 :: (sharedFramework ++ rewriteBody τ.nodeId (τ.body i))) 39 h39_b64
  have hsuf_data : stripBytesPrefix dataAssignSuffix
      (39 :: 10 :: (sharedFramework ++ rewriteBody τ.nodeId (τ.body i))) =
      some (sharedFramework ++ rewriteBody τ.nodeId (τ.body i)) := by
    have hsufD : dataAssignSuffix = (39 :: 10 :: []) := rfl
    rw [hsufD]
    exact stripBytesPrefix_append [39, 10] _
  unfold parseEmittedProgram
  rw [hsrc, stripBytesPrefix_append]
  dsimp only [Bind.bind]
  rw [Option.bind_some, stripBytesPrefix_append, Option.bind_some,
    decodeLineQuoted_escapeLineBytes, Option.bind_some, stripBytesPrefix_append, Option.bind_some]
  rw [htw, hdw, hsuf_data, Option.bind_some, stripBytesPrefix_append, Option.bind_some]
  simp [parseFramework]

/-- Any emitted program whose framework section fails to match `sharedFramework` is rejected by
`parseEmittedProgram`. -/
theorem parseEmittedProgram_eq_none_of_invalid_framework {id d fw rest : Bytes}
    (hd : ∀ b ∈ d, b ≠ 39) (hfw : ¬ sharedFramework.isPrefixOf (fw ++ rest)) :
    parseEmittedProgram
      (sharedHeader ++ selfAssign id ++ dataAssign d ++ fw ++ rest) = none := by
  have hsrc : sharedHeader ++ selfAssign id ++ dataAssign d ++ fw ++ rest =
      sharedHeader ++ (selfAssignPrefix ++ (escapeLineBytes id ++
        39 :: 10 :: (dataAssignPrefix ++ (d ++ 39 :: (10 :: (fw ++ rest)))))) := by
    have hsufS : selfAssignSuffix = [39, 10] := rfl
    have hsufD : dataAssignSuffix = [39, 10] := rfl
    simp only [selfAssign, dataAssign, hsufS, hsufD, List.append_assoc, List.cons_append,
      List.nil_append]
  have hdw := dropWhile_append_cons_of_forall_ne d (10 :: (fw ++ rest)) 39 hd
  have htw := takeWhile_append_cons_of_forall_ne d (10 :: (fw ++ rest)) 39 hd
  have hsuf_data : stripBytesPrefix dataAssignSuffix (39 :: 10 :: (fw ++ rest)) =
      some (fw ++ rest) := by
    have hsufD : dataAssignSuffix = (39 :: 10 :: []) := rfl
    rw [hsufD]
    exact stripBytesPrefix_append [39, 10] _
  have hstrip_fw : stripBytesPrefix sharedFramework (fw ++ rest) = none := by
    rw [stripBytesPrefix_eq_isPrefixOf]
    simp [hfw]
  unfold parseEmittedProgram
  rw [hsrc, stripBytesPrefix_append]
  dsimp only [Bind.bind]
  rw [Option.bind_some, stripBytesPrefix_append, Option.bind_some,
    decodeLineQuoted_escapeLineBytes, Option.bind_some, stripBytesPrefix_append, Option.bind_some]
  rw [htw, hdw, hsuf_data, Option.bind_some, hstrip_fw, Option.bind_none]

private lemma execAlgoStmts_algo1 (selfId d targetId : Bytes) :
    execAlgoStmts [("M", .bytes targetId), ("DATA", .bytes d), ("SELF", .bytes selfId)]
      algo1RenderStmts = renderFromData d targetId := by
  cases hd : decodeRecord d with
  | none =>
    simp [algo1RenderStmts, execAlgoStmts, evalAlgoExpr, hd, renderFromData,
      Bind.bind, Option.bind]
  | some D =>
    cases hf : D.entries.find? (fun p ↦ p.1 == targetId) with
    | none =>
      simp [algo1RenderStmts, execAlgoStmts, evalAlgoExpr, hd, hf, renderFromData,
        Bind.bind, Option.bind]
    | some entry =>
      simp [algo1RenderStmts, execAlgoStmts, evalAlgoExpr, hd, hf, renderFromData,
        emittedLayout, Bind.bind, Option.bind, List.append_assoc]

/-- **Transpiler Interface Guarantee** (Appendix C, line 1164):
for every template `τ : NodeTemplate (Fin k)` and every pair of nodes `i, j : Fin k`, parsing
`emittedNode τ i` and operationally executing Algorithm 1 `render(τ.nodeId j)` reconstructs
`emittedNode τ j` byte for byte. -/
@[simp]
theorem renderSource_emittedNode {k : ℕ} (τ : NodeTemplate (Fin k)) (i j : Fin k) :
    renderSource (emittedNode τ i) (τ.nodeId j) = some (emittedNode τ j) := by
  have hdec : decodeRecord (transpileData τ) = some (templateRecord τ) :=
    decodeRecord_encodeRecord (templateRecord τ)
  have hfind : (templateRecord τ).entries.find? (fun p ↦ p.1 == τ.nodeId j) =
      some (τ.nodeId j, rewriteBody τ.nodeId (τ.body j)) := by
    rw [List.find?_eq_some_iff_append]
    refine ⟨beq_self_eq_true _, ?_⟩
    obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem (List.mem_finRange j)
    refine ⟨l₁.map fun m ↦ (τ.nodeId m, rewriteBody τ.nodeId (τ.body m)),
      l₂.map fun m ↦ (τ.nodeId m, rewriteBody τ.nodeId (τ.body m)),
      by simp [templateRecord, hl], ?_⟩
    intro p hp; simp only [List.mem_map] at hp; rcases hp with ⟨m, hm, rfl⟩
    have hne : m ≠ j := by
      intro hmj; subst hmj
      have hnd := List.nodup_finRange k
      rw [hl, List.nodup_append] at hnd
      exact hnd.2.2 m hm m (List.mem_cons_self ..) rfl
    simp [τ.nodeId_injective.ne hne]
  rw [renderSource, parseEmittedProgram_emittedNode τ i]
  dsimp only [Bind.bind, Option.bind, evalEmittedRender]
  rw [execAlgoStmts_algo1, renderFromData, hdec]
  change (do let entry ← (templateRecord τ).entries.find? fun p ↦ p.1 == τ.nodeId j
             some (emittedLayout (templateRecord τ).header (templateRecord τ).framework
               (τ.nodeId j) (transpileData τ) entry.2)) = some (emittedNode τ j)
  rw [hfind]
  rfl

/-! ### Concrete Two-Node Template Instantiation (`__NODE1`, `__NODE2`, Appendix C) -/

/-- The concrete two-node template from Appendix C (lines 1148–1157) with
ASCII identifiers `"__NODE1"` and `"__NODE2"` mutually referencing one another. -/
def twoNodeTemplate : NodeTemplate (Fin 2) where
  nodeId := fun i ↦ match i with
    | 0 => [95, 95, 78, 79, 68, 69, 49]
    | 1 => [95, 95, 78, 79, 68, 69, 50]
  nodeId_injective := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · have hlen := congrArg (fun l : Bytes ↦ (l.drop 6).head?.map UInt8.toNat) h
      change some 49 = some 50 at hlen; injection hlen with h'; omega
    · have hlen := congrArg (fun l : Bytes ↦ (l.drop 6).head?.map UInt8.toNat) h
      change some 50 = some 49 at hlen; injection hlen with h'; omega
    · rfl
  body := fun i ↦ match i with
    | 0 => [.raw [112, 101, 101, 114, 32, 61, 32], .ref 1, .raw [10]]
    | 1 => [.raw [112, 101, 101, 114, 32, 61, 32], .ref 0, .raw [10]]

/-- Definitional unfolding of `twoNodeTemplate.nodeId`. -/
theorem twoNodeTemplate_nodeId (i : Fin 2) :
    twoNodeTemplate.nodeId i = match i with
      | 0 => [95, 95, 78, 79, 68, 69, 49]
      | 1 => [95, 95, 78, 79, 68, 69, 50] := by
  rfl

/-- Concrete node identifier `"__NODE1"` for node `0` of `twoNodeTemplate`. -/
@[simp]
theorem twoNodeTemplate_nodeId_zero :
    twoNodeTemplate.nodeId 0 = [95, 95, 78, 79, 68, 69, 49] := by
  rfl

/-- Concrete node identifier `"__NODE2"` for node `1` of `twoNodeTemplate`. -/
@[simp]
theorem twoNodeTemplate_nodeId_one :
    twoNodeTemplate.nodeId 1 = [95, 95, 78, 79, 68, 69, 50] := by
  rfl

/-- Definitional unfolding of `twoNodeTemplate.body`. -/
theorem twoNodeTemplate_body (i : Fin 2) :
    twoNodeTemplate.body i = match i with
      | 0 => [.raw [112, 101, 101, 114, 32, 61, 32], .ref 1, .raw [10]]
      | 1 => [.raw [112, 101, 101, 114, 32, 61, 32], .ref 0, .raw [10]] := by
  rfl

/-- Concrete segmented body for node `0` of `twoNodeTemplate`. -/
@[simp]
theorem twoNodeTemplate_body_zero :
    twoNodeTemplate.body 0 = [.raw [112, 101, 101, 114, 32, 61, 32], .ref 1, .raw [10]] := by
  rfl

/-- Concrete segmented body for node `1` of `twoNodeTemplate`. -/
@[simp]
theorem twoNodeTemplate_body_one :
    twoNodeTemplate.body 1 = [.raw [112, 101, 101, 114, 32, 61, 32], .ref 0, .raw [10]] := by
  rfl

/-- Verification that the transpiled two-node system `twoNodeTemplate` mutually reconstructs
each peer's exact source code byte for byte. -/
theorem twoNodeTemplate_mutual_reconstruction :
    renderSource (emittedNode twoNodeTemplate 0) (twoNodeTemplate.nodeId 1) =
      some (emittedNode twoNodeTemplate 1) ∧
    renderSource (emittedNode twoNodeTemplate 1) (twoNodeTemplate.nodeId 0) =
      some (emittedNode twoNodeTemplate 0) :=
  ⟨renderSource_emittedNode twoNodeTemplate 0 1,
    renderSource_emittedNode twoNodeTemplate 1 0⟩

end Papers.arxiv_2608_20671
