module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Chandelkar, Samrath Singh Chadha,
   "Quadratic bounds for uncompletable words and matrix mortality", arXiv:2609.30817 (v2),
   https://arxiv.org/abs/2609.30817. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30817.StoredCodeBridge
public import Papers.arxiv_2609_30817.CostCycleSolver
public import Papers.arxiv_2609_30817.CostPrefixPolynomial
public import Papers.arxiv_2609_30817.CostInitial
public import Papers.arxiv_2609_30817.CostTotalBounds

/-!
# Concrete Cycle-Branch Preprocessing and Solver (`arXiv:2609.30817v2`)

Connects the state-table preprocessing (`CostPreprocess.buildStatesW`, `letterMatricesW`,
`cycleIndicesAtW`), cycle compression (`CostCompression`), stored-matrix prefix search
(`CostPrefix.searchW`), and stored-matrix mass descent (`CostCycleSolver.solveW`) into the
concrete cycle-branch solver `ConcreteCycle.solveW`, certifying both functional correctness and the
polynomial register-work bound `preparationPolynomial + cycleKernelPolynomial` in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2609_30817.ConcreteCycle.stateSizeW`,
  `Papers.arxiv_2609_30817.ConcreteCycle.stateSizeW_def`,
  `Papers.arxiv_2609_30817.ConcreteCycle.stateSizeW_value`,
  `Papers.arxiv_2609_30817.ConcreteCycle.stateTableCast`,
  `Papers.arxiv_2609_30817.ConcreteCycle.stateTableCast_def`,
  `Papers.arxiv_2609_30817.ConcreteCycle.stateEquiv`,
  `Papers.arxiv_2609_30817.ConcreteCycle.stateEquiv_def`,
  `Papers.arxiv_2609_30817.ConcreteCycle.stateTableCast_equiv`
* `Papers.arxiv_2609_30817.ConcreteCycle.PreparedCode`,
  `Papers.arxiv_2609_30817.ConcreteCycle.PreparedCode_def`,
  `Papers.arxiv_2609_30817.ConcreteCycle.IsPreparedCode`,
  `Papers.arxiv_2609_30817.ConcreteCycle.IsPreparedCode_def`
* `Papers.arxiv_2609_30817.ConcreteCycle.longLengthW`,
  `Papers.arxiv_2609_30817.ConcreteCycle.longLengthW_def`,
  `Papers.arxiv_2609_30817.ConcreteCycle.longLengthW_value`,
  `Papers.arxiv_2609_30817.ConcreteCycle.longLengthBudget`,
  `Papers.arxiv_2609_30817.ConcreteCycle.longLengthBudget_def`,
  `Papers.arxiv_2609_30817.ConcreteCycle.longLengthW_cost`
* `Papers.arxiv_2609_30817.ConcreteCycle.prepareW`,
  `Papers.arxiv_2609_30817.ConcreteCycle.prepareW_def`,
  `Papers.arxiv_2609_30817.ConcreteCycle.prepareW_spec`,
  `Papers.arxiv_2609_30817.ConcreteCycle.prepareW_cost`
* `Papers.arxiv_2609_30817.ConcreteCycle.PreparedCode.rotations`,
  `Papers.arxiv_2609_30817.ConcreteCycle.PreparedCode.rotations_def`,
  `Papers.arxiv_2609_30817.ConcreteCycle.PreparedCode.mass_refine`,
  `Papers.arxiv_2609_30817.ConcreteCycle.PreparedCode.rotations_refine`,
  `Papers.arxiv_2609_30817.ConcreteCycle.PreparedCode.rotations_sum`,
  `Papers.arxiv_2609_30817.ConcreteCycle.PreparedCode.runW`,
  `Papers.arxiv_2609_30817.ConcreteCycle.PreparedCode.runW_def`,
  `Papers.arxiv_2609_30817.ConcreteCycle.PreparedCode.coefficient_refine`,
  `Papers.arxiv_2609_30817.ConcreteCycle.PreparedCode.padded_correct`,
  `Papers.arxiv_2609_30817.ConcreteCycle.PreparedCode.runW_correct`,
  `Papers.arxiv_2609_30817.ConcreteCycle.PreparedCode.runW_cost`
* `Papers.arxiv_2609_30817.ConcreteCycle.solveW`,
  `Papers.arxiv_2609_30817.ConcreteCycle.solveW_def`,
  `Papers.arxiv_2609_30817.ConcreteCycle.solveW_correct`,
  `Papers.arxiv_2609_30817.ConcreteCycle.solveW_cost`

## Source correspondence

* `code-bounds-proof.tex` (the end-to-end cycle-branch
  algorithm and polynomial work bound in Section 3, `thm:algorithm`, and ).
* `anc/proof/Proof/ConcreteCycle.lean` (adapted to
  `CostPreprocess.StateTable`, `CostPreprocess.IsStateTable`, `PreparedCode`, and
  `IsPreparedCode`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30817

namespace ConcreteCycle

open CostModel CostCodeData CostCompression CostPreprocess CodeAutomaton PrefixExtraction
open scoped BigOperators

/-- Read the stored state table's size without re-traversing its name list. -/
def stateSizeW {d : ℕ} {cs : List (List (Fin d))} (st : StateTable cs) : Work ℕ :=
  ⟨st.table.toArray.size, 1 + Nat.size st.table.toArray.size⟩

/-- Definitional unfolding of `stateSizeW`. -/
theorem stateSizeW_def {d : ℕ} {cs : List (List (Fin d))} (st : StateTable cs) :
    stateSizeW st = ⟨st.table.toArray.size, 1 + Nat.size st.table.toArray.size⟩ := rfl

/-- The value returned by `stateSizeW st` equals `st.names.length`. -/
@[simp] theorem stateSizeW_value {d : ℕ} {cs : List (List (Fin d))} (st : StateTable cs) :
    (stateSizeW st).value = st.names.length := by
  simp [stateSizeW_def]

/-- Cast `st.table` to have length `(stateSizeW st).value`. -/
def stateTableCast {d : ℕ} {cs : List (List (Fin d))} (st : StateTable cs) :
    Vector (State cs.toFinset) (stateSizeW st).value :=
  st.table.cast (stateSizeW_value st).symm

/-- Definitional unfolding of `stateTableCast`. -/
theorem stateTableCast_def {d : ℕ} {cs : List (List (Fin d))} (st : StateTable cs) :
    stateTableCast st = st.table.cast (stateSizeW_value st).symm := rfl

/-- State-numbering equivalence `Fin (stateSizeW st).value ≃ State cs.toFinset` induced by a
valid `StateTable`. -/
def stateEquiv {d : ℕ} {cs : List (List (Fin d))} (st : StateTable cs)
    (hst : IsStateTable cs st) :
    Fin (stateSizeW st).value ≃ State cs.toFinset :=
  (finCongr (stateSizeW_value st)).trans (st.equiv hst)

/-- Definitional unfolding of `stateEquiv`. -/
theorem stateEquiv_def {d : ℕ} {cs : List (List (Fin d))} (st : StateTable cs)
    (hst : IsStateTable cs st) :
    stateEquiv st hst = (finCongr (stateSizeW_value st)).trans (st.equiv hst) := rfl

/-- Each entry of `stateTableCast st` matches `stateEquiv st hst`. -/
theorem stateTableCast_equiv {d : ℕ} {cs : List (List (Fin d))} (st : StateTable cs)
    (hst : IsStateTable cs st) (i : Fin (stateSizeW st).value) :
    (stateTableCast st)[i.val] = stateEquiv st hst i := rfl

/-- Data-only stored automaton, long-power, cycle-coordinate, and marginal data constructed from
an explicit code list `cs`. -/
structure PreparedCode {d : ℕ} (cs : List (List (Fin d))) (a : Fin d) (k r : ℕ) where
  /-- Number of enumerated suffix-automaton states. -/
  N : ℕ
  /-- Equivalence identifying stored indices `Fin N` with `CodeAutomaton.State cs.toFinset`. -/
  equiv : Fin N ≃ State cs.toFinset
  /-- Stored letter transition matrices of dimension `N × N`. -/
  letters : Vector (Mat N) d
  /-- Stored long pure-power matrix `a ^ (longPowerLength k r)`. -/
  power : Mat N
  /-- Stored state indices of the `r + 1` pure-power cycle states `a ^ i`. -/
  indices : Vector (Fin N) (r + 1)
  /-- Stored marginal row weight vector along the cycle coordinates. -/
  x : Vec N
  /-- Stored marginal column weight vector along the cycle coordinates. -/
  y : Vec N

/-- Definitional eta identity for `PreparedCode`. -/
theorem PreparedCode_def {d : ℕ} {cs : List (List (Fin d))} {a : Fin d} {k r : ℕ}
    (P : PreparedCode cs a k r) :
    P = ⟨P.N, P.equiv, P.letters, P.power, P.indices, P.x, P.y⟩ := rfl

/-- Correctness specification for `PreparedCode`, certifying refinement against the code suffix
automaton, binary word products, and cycle compression. -/
structure IsPreparedCode {d : ℕ} (cs : List (List (Fin d))) (a : Fin d) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ cs.toFinset) (P : PreparedCode cs a k r) : Prop where
  /-- Each stored letter matrix denotes `letterTransition cs.toFinset b` reindexed by `P.equiv`. -/
  hletters : ∀ b, denoteLetters P.letters b =
    (letterTransition cs.toFinset b).submatrix P.equiv P.equiv
  /-- Every stored word product matrix is binary (`≤ 1`). -/
  hbinary : ∀ w i j, wordMatrix (denoteLetters P.letters) w i j ≤ 1
  /-- `P.power` denotes the word transition matrix of `a ^ (longPowerLength k r)`. -/
  hpower : matDenote P.power = wordMatrix (denoteLetters P.letters)
    (List.replicate (longPowerLength k r) a)
  /-- `P.x` equals `(rowW P.power P.indices).value`. -/
  hx : P.x = (rowW P.power P.indices).value
  /-- `P.y` equals `(columnW P.power P.indices).value`. -/
  hy : P.y = (columnW P.power P.indices).value
  /-- `vecDenote P.x` refines `compressedRow` along `P.equiv`. -/
  hrow : vecDenote P.x = compressedRow cs.toFinset a k r hpow ∘ P.equiv
  /-- `vecDenote P.y` refines `compressedColumn` along `P.equiv`. -/
  hcolumn : vecDenote P.y = compressedColumn cs.toFinset a k r hpow ∘ P.equiv
  /-- `compressedW` refines `compressed` for every word `w`. -/
  hcompressed : ∀ w, matDenote (compressedW P.letters P.power P.indices w).value =
    compressed cs.toFinset a k r hpow w

/-- Definitional characterization of `IsPreparedCode`. -/
theorem IsPreparedCode_def {d : ℕ} (cs : List (List (Fin d))) (a : Fin d) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ cs.toFinset) (P : PreparedCode cs a k r) :
    IsPreparedCode cs a k r hpow P ↔
      (∀ b, denoteLetters P.letters b =
        (letterTransition cs.toFinset b).submatrix P.equiv P.equiv) ∧
      (∀ w i j, wordMatrix (denoteLetters P.letters) w i j ≤ 1) ∧
      matDenote P.power = wordMatrix (denoteLetters P.letters)
        (List.replicate (longPowerLength k r) a) ∧
      P.x = (rowW P.power P.indices).value ∧
      P.y = (columnW P.power P.indices).value ∧
      vecDenote P.x = compressedRow cs.toFinset a k r hpow ∘ P.equiv ∧
      vecDenote P.y = compressedColumn cs.toFinset a k r hpow ∘ P.equiv ∧
      (∀ w, matDenote (compressedW P.letters P.power P.indices w).value =
        compressed cs.toFinset a k r hpow w) :=
  ⟨fun h ↦ ⟨h.hletters, h.hbinary, h.hpower, h.hx, h.hy, h.hrow, h.hcolumn, h.hcompressed⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

/-- Compute `longPowerLength k r = 2 * k * (r + 1)`, charging addition and multiplications. -/
def longLengthW (k r : ℕ) : Work ℕ :=
  bind (natAdd r 1) (fun size ↦ bind (natMul 2 k) (fun twice ↦ natMul twice size))

/-- Definitional unfolding of `longLengthW`. -/
theorem longLengthW_def (k r : ℕ) :
    longLengthW k r =
      bind (natAdd r 1) (fun size ↦ bind (natMul 2 k) (fun twice ↦ natMul twice size)) := rfl

/-- Value returned by `longLengthW k r` equals `longPowerLength k r`. -/
@[simp] theorem longLengthW_value (k r : ℕ) :
    (longLengthW k r).value = longPowerLength k r := rfl

/-- Exact register-work budget for `longLengthW k r`. -/
def longLengthBudget (k r : ℕ) : ℕ :=
  (1 + Nat.size r + Nat.size 1) + (1 + Nat.size 2) * (1 + Nat.size k) +
    (1 + Nat.size (2 * k)) * (1 + Nat.size (r + 1))

/-- Definitional unfolding of `longLengthBudget`. -/
theorem longLengthBudget_def (k r : ℕ) :
    longLengthBudget k r =
      (1 + Nat.size r + Nat.size 1) + (1 + Nat.size 2) * (1 + Nat.size k) +
        (1 + Nat.size (2 * k)) * (1 + Nat.size (r + 1)) := rfl


/-- Exact register work charged by `longLengthW k r`. -/
@[simp] theorem longLengthW_cost (k r : ℕ) :
    (longLengthW k r).cost = longLengthBudget k r := by
  simp [longLengthW_def, bind_cost, natAdd_cost, natAdd_value, natMul_cost,
    natMul_value, longLengthBudget_def, Nat.add_assoc]

private def prepareTable {d : ℕ} (cs : List (List (Fin d))) : StateTable cs :=
  (buildStatesW cs).value

private def prepareLetters {d : ℕ} (cs : List (List (Fin d))) :
    Work (Vector (Mat (stateSizeW (prepareTable cs)).value) d) :=
  letterMatricesW cs (stateTableCast (prepareTable cs))

private def preparePower {d : ℕ} (cs : List (List (Fin d))) (a : Fin d) (k r : ℕ) :
    Work (Mat (stateSizeW (prepareTable cs)).value) :=
  wordW (prepareLetters cs).value (CostCompression.replicateW a (longLengthW k r).value).value

private def prepareCycle {d : ℕ} (cs : List (List (Fin d))) (a : Fin d) (r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ cs.toFinset) :
    Work (Vector (Fin (stateSizeW (prepareTable cs)).value) (r + 1)) :=
  cycleIndicesAtW (prepareTable cs) (buildStatesW_spec cs)
    (stateSizeW (prepareTable cs)).value (stateSizeW_value (prepareTable cs)) a r hpow

private theorem prepareTableCast_equiv {d : ℕ} (cs : List (List (Fin d)))
    (i : Fin (stateSizeW (prepareTable cs)).value) :
    (stateTableCast (prepareTable cs))[i.val] =
      stateEquiv (prepareTable cs) (buildStatesW_spec cs) i :=
  stateTableCast_equiv (prepareTable cs) (buildStatesW_spec cs) i

private theorem prepareCycle_refines {d : ℕ} (cs : List (List (Fin d))) (a : Fin d) (r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ cs.toFinset) (i : Fin (r + 1)) :
    stateEquiv (prepareTable cs) (buildStatesW_spec cs)
      ((prepareCycle cs a r hpow).value[i.val]) =
      cycleState cs.toFinset a r hpow i :=
  cycleIndicesAtW_refines (prepareTable cs) (buildStatesW_spec cs)
    (stateSizeW (prepareTable cs)).value (stateSizeW_value (prepareTable cs)) a r hpow i

/-- Construct the concrete `PreparedCode` from `cs`, charging state enumeration, cycle-index
lookup, letter-matrix construction, long pure-power evaluation, and marginal projections. -/
def prepareW {d : ℕ} (cs : List (List (Fin d))) (a : Fin d) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ cs.toFinset) : Work (PreparedCode cs a k r) :=
  let numbered := buildStatesW cs
  let st := numbered.value
  let hst := buildStatesW_spec cs
  let dimension := stateSizeW st
  let ss := stateTableCast st
  let e := stateEquiv st hst
  let cycle := cycleIndicesAtW st hst dimension.value (stateSizeW_value st) a r hpow
  let letters := letterMatricesW cs ss
  let count := longLengthW k r
  let padding := CostCompression.replicateW a count.value
  let power := wordW letters.value padding.value
  let x := rowW power.value cycle.value
  let y := columnW power.value cycle.value
  ⟨{ N := dimension.value
     equiv := e
     letters := letters.value
     power := power.value
     indices := cycle.value
     x := x.value
     y := y.value },
   numbered.cost + dimension.cost + cycle.cost + letters.cost + count.cost + padding.cost +
     power.cost + x.cost + y.cost⟩

/-- Definitional unfolding of `prepareW`. -/
theorem prepareW_def {d : ℕ} (cs : List (List (Fin d))) (a : Fin d) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ cs.toFinset) :
    prepareW cs a k r hpow =
      let numbered := buildStatesW cs
      let st := numbered.value
      let hst := buildStatesW_spec cs
      let dimension := stateSizeW st
      let ss := stateTableCast st
      let e := stateEquiv st hst
      let cycle := cycleIndicesAtW st hst dimension.value (stateSizeW_value st) a r hpow
      let letters := letterMatricesW cs ss
      let count := longLengthW k r
      let padding := CostCompression.replicateW a count.value
      let power := wordW letters.value padding.value
      let x := rowW power.value cycle.value
      let y := columnW power.value cycle.value
      ⟨{ N := dimension.value
         equiv := e
         letters := letters.value
         power := power.value
         indices := cycle.value
         x := x.value
         y := y.value },
       numbered.cost + dimension.cost + cycle.cost + letters.cost + count.cost + padding.cost +
         power.cost + x.cost + y.cost⟩ := rfl

/-- Functional soundness of `prepareW`: when `cs` is duplicate-free and uniquely decipherable,
`(prepareW cs a k r hpow).value` satisfies `IsPreparedCode`. -/
theorem prepareW_spec {d : ℕ} (cs : List (List (Fin d))) (hcs : cs.Nodup)
    (hcode : Target.IsCode cs.toFinset) (a : Fin d) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ cs.toFinset) :
    IsPreparedCode cs a k r hpow (prepareW cs a k r hpow).value := by
  have hcycle : ∀ i : Fin (r + 1),
      stateEquiv (buildStatesW cs).value (buildStatesW_spec cs)
        ((cycleIndicesAtW (buildStatesW cs).value (buildStatesW_spec cs)
          (stateSizeW (buildStatesW cs).value).value
          (stateSizeW_value (buildStatesW cs).value) a r hpow).value[i.val]'i.isLt) =
        cycleState cs.toFinset a r hpow i :=
    prepareCycle_refines cs a r hpow
  rw [prepareW_def]
  dsimp only
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, ?_⟩
  · exact StoredCodeBridge.letterMatrices_refine cs hcs
      (stateTableCast (buildStatesW cs).value)
      (stateEquiv (buildStatesW cs).value (buildStatesW_spec cs))
      (prepareTableCast_equiv cs)
  · exact StoredCodeBridge.stored_word_binary cs hcs
      (stateTableCast (buildStatesW cs).value)
      (stateEquiv (buildStatesW cs).value (buildStatesW_spec cs))
      (prepareTableCast_equiv cs) hcode
  · simp only [wordW_value, CostCompression.replicateW_value, longLengthW_value]
  · simpa only [CostCompression.replicateW_value, longLengthW_value] using
      StoredCodeBridge.stored_row_refine cs hcs
        (stateTableCast (buildStatesW cs).value)
        (stateEquiv (buildStatesW cs).value (buildStatesW_spec cs))
        (prepareTableCast_equiv cs) a k r hpow _ hcycle
  · simpa only [CostCompression.replicateW_value, longLengthW_value] using
      StoredCodeBridge.stored_column_refine cs hcs
        (stateTableCast (buildStatesW cs).value)
        (stateEquiv (buildStatesW cs).value (buildStatesW_spec cs))
        (prepareTableCast_equiv cs) a k r hpow _ hcycle
  · intro w
    simpa only [CostCompression.replicateW_value, longLengthW_value] using
      StoredCodeBridge.stored_compressed_refine cs hcs
        (stateTableCast (buildStatesW cs).value)
        (stateEquiv (buildStatesW cs).value (buildStatesW_spec cs))
        (prepareTableCast_equiv cs) a k r hpow _ hcycle w

namespace PreparedCode

/-- Compute the `r + 1` compressed rotation matrices `a ^ (k - 1 + i)` for `P`. -/
def rotations {d : ℕ} {cs : List (List (Fin d))} {a : Fin d} {k r : ℕ}
    (P : PreparedCode cs a k r) : Work (Vector (Mat (r + 1)) (r + 1)) :=
  let offset := CostInitial.natSubW k 1
  let result := rotationsW P.letters P.power P.indices a offset.value
  ⟨result.value, offset.cost + result.cost⟩

/-- Definitional unfolding of `PreparedCode.rotations`. -/
theorem rotations_def {d : ℕ} {cs : List (List (Fin d))} {a : Fin d} {k r : ℕ}
    (P : PreparedCode cs a k r) :
    P.rotations =
      let offset := CostInitial.natSubW k 1
      let result := rotationsW P.letters P.power P.indices a offset.value
      ⟨result.value, offset.cost + result.cost⟩ := rfl

/-- Mass of compressed word matrix matches scalar evaluation of running `P.x` against `P.y`. -/
theorem mass_refine {d : ℕ} {cs : List (List (Fin d))} {a : Fin d} {k r : ℕ}
    {hpow : List.replicate (r + 1) a ∈ cs.toFinset}
    (P : PreparedCode cs a k r) (hP : IsPreparedCode cs a k r hpow P) (v : List (Fin d)) :
    mass (matDenote (compressedW P.letters P.power P.indices v).value) =
      scalar (run (CostPrefix.lettersDenote P.letters) (vecDenote P.x) v) (vecDenote P.y) := by
  rw [hP.hx, hP.hy]
  exact compressedW_mass_eq_scalar P.letters P.power P.indices v

/-- Each stored rotation matrix in `P.rotations` refines the compressed matrix of
`a ^ (k - 1 + i.val)`. -/
theorem rotations_refine {d : ℕ} {cs : List (List (Fin d))} {a : Fin d} {k r : ℕ}
    {hpow : List.replicate (r + 1) a ∈ cs.toFinset}
    (P : PreparedCode cs a k r) (hP : IsPreparedCode cs a k r hpow P) (i : Fin (r + 1)) :
    matDenote P.rotations.value[i.val] =
      compressed cs.toFinset a k r hpow (List.replicate (k - 1 + i.val) a) := by
  simp only [rotations_def, CostInitial.natSubW_def, rotationsW_value, hP.hcompressed]

/-- The stored rotation matrices of `P.rotations` sum to `allOnes`. -/
theorem rotations_sum {d : ℕ} {cs : List (List (Fin d))} {a : Fin d} {k r : ℕ}
    {hpow : List.replicate (r + 1) a ∈ cs.toFinset}
    (P : PreparedCode cs a k r) (hP : IsPreparedCode cs a k r hpow P)
    (hcode : Target.IsCode cs.toFinset) :
    ∑ i : Fin (r + 1), matDenote P.rotations.value[i.val] = allOnes := by
  simp only [P.rotations_refine hP]
  exact compressed_rotations_sum cs.toFinset hcode a k r hpow (k - 1)

/-- Execute the cycle-branch kernel (`CostCycleSolver.solveW`) on `P`. -/
def runW {d : ℕ} {cs : List (List (Fin d))} {a : Fin d} {k r : ℕ}
    {hpow : List.replicate (r + 1) a ∈ cs.toFinset}
    (P : PreparedCode cs a k r) (hP : IsPreparedCode cs a k r hpow P)
    (hcode : Target.IsCode cs.toFinset) : Work (Option (List (Fin d))) :=
  CostCycleSolver.solveW P.letters P.x P.y (r + 1) k a
    (compressedW P.letters P.power P.indices) P.rotations (P.mass_refine hP)
    (P.rotations_sum hP hcode)

/-- Definitional unfolding of `PreparedCode.runW`. -/
theorem runW_def {d : ℕ} {cs : List (List (Fin d))} {a : Fin d} {k r : ℕ}
    {hpow : List.replicate (r + 1) a ∈ cs.toFinset}
    (P : PreparedCode cs a k r) (hP : IsPreparedCode cs a k r hpow P)
    (hcode : Target.IsCode cs.toFinset) :
    P.runW hP hcode =
      CostCycleSolver.solveW P.letters P.x P.y (r + 1) k a
        (compressedW P.letters P.power P.indices) P.rotations (P.mass_refine hP)
        (P.rotations_sum hP hcode) := rfl

/-- Stored prefix/future scalar coefficients agree with the suffix-automaton coefficients. -/
theorem coefficient_refine {d : ℕ} {cs : List (List (Fin d))} {a : Fin d} {k r : ℕ}
    {hpow : List.replicate (r + 1) a ∈ cs.toFinset}
    (P : PreparedCode cs a k r) (hP : IsPreparedCode cs a k r hpow P) (n : ℕ) :
    scalar (vecDenote P.x) (future (CostPrefix.lettersDenote P.letters) (vecDenote P.y) n) =
      scalar (compressedRow cs.toFinset a k r hpow)
        (future (letterTransition cs.toFinset) (compressedColumn cs.toFinset a k r hpow) n) := by
  have hb : CostPrefix.lettersDenote P.letters =
      fun b ↦ (letterTransition cs.toFinset b).submatrix P.equiv P.equiv :=
    funext hP.hletters
  rw [hb, hP.hrow, hP.hcolumn]
  exact future_scalar_reindex P.equiv _ _ _ n

/-- A zero compressed rotated product for short `v` and `is` yields a padded uncompletable word
satisfying `CostInitial.ResultSpec`. -/
theorem padded_correct {d : ℕ} (cs : List (List (Fin d))) (a : Fin d) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ cs.toFinset) (hcode : Target.IsCode cs.toFinset)
    (hk : 1 ≤ k) (hpos : ∀ c ∈ cs, 0 < c.length) (hbound : ∀ c ∈ cs, c.length ≤ k)
    (v : List (Fin d)) (is : List (Fin (r + 1))) (hv : v.length < 2 * k)
    (his : is.length < r + 1)
    (hkill : rotatedProduct (compressed cs.toFinset a k r hpow v)
      (fun i : Fin (r + 1) ↦ compressed cs.toFinset a k r hpow
        (List.replicate (k - 1 + i.val) a))
      (compressed cs.toFinset a k r hpow v) is = 0) :
    CostInitial.ResultSpec cs k (some (paddedWord a (k - 1) v is)) := by
  let C := cs.toFinset
  let p := k - 1
  let T := compressed C a k r hpow v
  let R : Fin (r + 1) → Matrix (Fin (r + 1)) (Fin (r + 1)) ℕ :=
    fun i ↦ compressed C a k r hpow (List.replicate (p + i.val) a)
  have hkill' : T * (is.map (fun i ↦ R i * T)).prod = 0 := by
    rw [← rotatedProduct_eq]
    exact hkill
  have hb : ∀ c ∈ C, c.length ≤ k := fun c hc ↦ hbound c (List.mem_toFinset.mp hc)
  have hp : ∀ c ∈ C, c ≠ [] :=
    fun c hc ↦ List.length_pos_iff.mp (hpos c (List.mem_toFinset.mp hc))
  have hzero : transition C (paddedWord a p v is) = 0 := by
    rw [paddedWord_transition]
    apply padded_product_zero (cycleLeft C a k r hpow) (cycleRight C a k r hpow)
      (compressed C a k r hpow (List.replicate p a)) (transition C v)
      (transition C (List.replicate p a))
      (fun i : Fin (r + 1) ↦ transition C (List.replicate (p + i.val) a)) R
      (compressed_padding C hcode a k r p hk hpow hb (by rfl))
      (fun i ↦ compressed_padding C hcode a k r (p + i.val) hk hpow hb (by omega)) is
    exact hkill'
  rw [CostInitial.ResultSpec_def]
  constructor
  · have hrk : r + 1 ≤ k := by simpa using hb _ hpow
    have hq : is.length + 1 ≤ r + 1 := by omega
    have hrot : (is.map Fin.val).sum ≤ ((is.length + 1) - 1) * ((r + 1) - 1) := by
      simpa using rotation_sum_le r is
    rw [paddedWord_length]
    exact (parameterized_length_bound k (r + 1) (is.length + 1) v.length
      (is.map Fin.val).sum hq (by omega) hrot).trans (universal_length_bound k (r + 1) hk hrk)
  · exact (transition_zero_iff C hp _).mp hzero

/-- Functional correctness of `P.runW hP hcode` against `CostInitial.ResultSpec`. -/
theorem runW_correct {d : ℕ} {cs : List (List (Fin d))} {a : Fin d} {k r : ℕ}
    {hpow : List.replicate (r + 1) a ∈ cs.toFinset}
    (P : PreparedCode cs a k r) (hP : IsPreparedCode cs a k r hpow P)
    (hcode : Target.IsCode cs.toFinset)
    (hk : 1 ≤ k) (hpos : ∀ c ∈ cs, 0 < c.length) (hbound : ∀ c ∈ cs, c.length ≤ k) :
    CostInitial.ResultSpec cs k (P.runW hP hcode).value := by
  have hs := CostCycleSolver.solveW_spec P.letters P.x P.y (r + 1) k a
    (compressedW P.letters P.power P.indices) P.rotations (P.mass_refine hP)
    (P.rotations_sum hP hcode)
  change match (P.runW hP hcode).value with
    | none => _
    | some w => _ at hs
  cases ho : (P.runW hP hcode).value with
  | none =>
    rw [ho] at hs
    rw [CostInitial.ResultSpec_def]
    apply complete_of_no_deficient_length cs.toFinset hcode a k r hk hpow
      (fun c hc ↦ List.length_pos_iff.mp (hpos c (List.mem_toFinset.mp hc)))
      (fun c hc ↦ hbound c (List.mem_toFinset.mp hc))
    intro n hn
    simpa only [Fintype.card_fin, ← P.coefficient_refine hP] using hs n hn
  | some w =>
    rw [ho] at hs
    obtain ⟨v, is, hv, _, hi, hz, rfl⟩ := hs
    apply padded_correct cs a k r hpow hcode hk hpos hbound v is hv hi
    simpa only [hP.hcompressed, P.rotations_refine hP] using hz

/-- Register-work bound for `P.runW hP hcode` by `CostTotalBounds.cycleKernelBudget`. -/
theorem runW_cost {d : ℕ} {cs : List (List (Fin d))} {a : Fin d} {k r : ℕ}
    {hpow : List.replicate (r + 1) a ∈ cs.toFinset}
    (P : PreparedCode cs a k r) (hP : IsPreparedCode cs a k r hpow P)
    (hcode : Target.IsCode cs.toFinset) (hrk : r + 1 ≤ k) :
    (P.runW hP hcode).cost ≤ CostTotalBounds.cycleKernelBudget P.N d (r + 1) k := by
  have hPow : ∀ i j, matDenote P.power i j ≤ 1 := by
    rw [hP.hpower]
    exact hP.hbinary _
  have hx : ∀ i, vecDenote P.x i ≤ r + 1 := by
    rw [hP.hx]
    exact rowW_entry_le P.power P.indices hPow
  have hy : ∀ i, vecDenote P.y i ≤ r + 1 := by
    rw [hP.hy]
    exact columnW_entry_le P.power P.indices hPow
  have hs := CostPrefix.searchW_polynomial P.letters P.x P.y (r + 1) (2 * k) hP.hbinary hx hy
  have hc : ∀ v : List (Fin d), v.length < 2 * k →
      (compressedW P.letters P.power P.indices v).cost ≤
        compressedBudget P.N d (r + 1) (2 * k) := by
    intro v hv
    apply (compressedW_cost_le P.letters P.power P.indices v
      (List.replicate (longPowerLength k r) a) hP.hpower hP.hbinary).trans
    rw [compressedBudget_def, compressedBudget_def]
    have hv' : v.length ≤ 2 * k := hv.le
    gcongr
  have hrot₀ := rotationsW_cost_le P.letters P.power P.indices a (k - 1)
    (List.replicate (longPowerLength k r) a) hP.hpower hP.hbinary
  have hrot : P.rotations.cost ≤ (r + 1) * (rotationBudget P.N d (r + 1) (k - 1) + 1) + (k + 2) :=
    by
    have hsize := CostModel.size_le_self k
    simp only [rotations_def, CostInitial.natSubW_def, Nat.size_one]
    omega
  have hm := CostCycleSolver.solveW_cost P.letters P.x P.y (r + 1) k a
    (compressedW P.letters P.power P.indices) P.rotations (P.mass_refine hP)
    (P.rotations_sum hP hcode)
    (CostPrefix.searchPolynomial d P.N (CostPrefix.valueBits d P.N (r + 1) (2 * k)) (2 * k))
    (compressedBudget P.N d (r + 1) (2 * k))
    ((r + 1) * (rotationBudget P.N d (r + 1) (k - 1) + 1) + (k + 2)) hrk hs hc hrot
  rw [runW_def, CostTotalBounds.cycleKernelBudget_def]
  have hreord :
      CostPrefix.searchPolynomial d P.N (CostPrefix.valueBits d P.N (r + 1) (2 * k)) (2 * k) +
          compressedBudget P.N d (r + 1) (2 * k) +
          ((r + 1) * (rotationBudget P.N d (r + 1) (k - 1) + 1) + (k + 2)) +
          CostDescent.descentPolynomial (r + 1) + 4 * (r + 1 + 1) ^ 3 +
          34 * (k + 1) ^ 2 + 2 =
        CostPrefix.searchPolynomial d P.N (CostPrefix.valueBits d P.N (r + 1) (2 * k)) (2 * k) +
          compressedBudget P.N d (r + 1) (2 * k) +
          (r + 1) * (rotationBudget P.N d (r + 1) (k - 1) + 1) +
          CostDescent.descentPolynomial (r + 1) + 34 * (k + 1) ^ 2 + 2 +
          4 * (r + 1 + 1) ^ 3 + (k + 2) := by
    omega
  exact hreord ▸ hm

end PreparedCode

/-- The concrete cycle algorithm starts from the actual code list; all numbering, matrices,
long padding, compression, and rotations are computed. -/
def solveW {d : ℕ} (cs : List (List (Fin d))) (hcs : cs.Nodup)
    (hcode : Target.IsCode cs.toFinset) (a : Fin d) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ cs.toFinset) : Work (Option (List (Fin d))) :=
  let prepared := prepareW cs a k r hpow
  let hprepared := prepareW_spec cs hcs hcode a k r hpow
  let result := prepared.value.runW hprepared hcode
  ⟨result.value, prepared.cost + result.cost⟩

/-- Definitional unfolding of `solveW`. -/
theorem solveW_def {d : ℕ} (cs : List (List (Fin d))) (hcs : cs.Nodup)
    (hcode : Target.IsCode cs.toFinset) (a : Fin d) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ cs.toFinset) :
    solveW cs hcs hcode a k r hpow =
      let prepared := prepareW cs a k r hpow
      let hprepared := prepareW_spec cs hcs hcode a k r hpow
      let result := prepared.value.runW hprepared hcode
      ⟨result.value, prepared.cost + result.cost⟩ := rfl

/-- Functional correctness of `solveW` against `CostInitial.ResultSpec`. -/
theorem solveW_correct {d : ℕ} (cs : List (List (Fin d))) (hcs : cs.Nodup)
    (hcode : Target.IsCode cs.toFinset) (a : Fin d) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ cs.toFinset) (hk : 1 ≤ k)
    (hpos : ∀ c ∈ cs, 0 < c.length) (hbound : ∀ c ∈ cs, c.length ≤ k) :
    CostInitial.ResultSpec cs k (solveW cs hcs hcode a k r hpow).value := by
  rw [solveW_def]
  exact PreparedCode.runW_correct _ (prepareW_spec cs hcs hcode a k r hpow) hcode hk hpos hbound

/-- Register-work bound for `prepareW` in terms of `CostTotalBounds.preparationPolynomial`. -/
theorem prepareW_cost {d : ℕ} (cs : List (List (Fin d))) (hcs : cs.Nodup) (hne : cs ≠ [])
    (hpos : ∀ c ∈ cs, 0 < c.length) (hcode : Target.IsCode cs.toFinset)
    (a : Fin d) (k r : ℕ) (hpow : List.replicate (r + 1) a ∈ cs.toFinset)
    (hkL : k ≤ totalLength cs.toFinset) (hrL : r + 1 ≤ totalLength cs.toFinset) :
    (prepareW cs a k r hpow).cost ≤
      CostTotalBounds.preparationPolynomial (totalLength cs.toFinset) d := by
  let L := totalLength cs.toFinset
  let st := prepareTable cs
  let hst := buildStatesW_spec cs
  let dimension := stateSizeW st
  let ss := stateTableCast st
  let e := stateEquiv st hst
  let cycle := prepareCycle cs a r hpow
  let letters := prepareLetters cs
  let padding := CostCompression.replicateW a (longLengthW k r).value
  let power := preparePower cs a k r
  have hN : dimension.value ≤ L := by
    change (stateSizeW st).value ≤ L
    rw [stateSizeW_value, st.length_eq hst]
    exact state_card_le_totalLength cs.toFinset (by simpa using hne) (by simpa using hpos)
  have hq : longPowerLength k r ≤ 2 * L ^ 2 :=
    longPowerLength_le_square cs.toFinset a k r hkL hpow
  have hbinary : ∀ w i j, wordMatrix (denoteLetters letters.value) w i j ≤ 1 :=
    StoredCodeBridge.stored_word_binary cs hcs ss e (prepareTableCast_equiv cs) hcode
  have hpower : ∀ i j, matDenote power.value i j ≤ 1 := by
    simp only [power, preparePower, prepareLetters, wordW_value]
    exact hbinary padding.value
  have hn := (buildStatesW_cost cs hcs hne hpos).trans
    (CostTotalBounds.statesBudget_polynomial L d)
  have hdimension : dimension.cost ≤ 1 + L := by
    change 1 + Nat.size dimension.value ≤ 1 + L
    exact Nat.add_le_add_left ((CostModel.size_le_self dimension.value).trans hN) 1
  have hi := (cycleIndicesAtW_cost st hst dimension.value (stateSizeW_value st) a r hpow).trans
    (CostTotalBounds.indicesBudget_polynomial dimension.value r L d hN hrL)
  have hl := (letterMatricesW_cost cs hcs hne hpos ss).trans
    (CostTotalBounds.lettersBudget_polynomial dimension.value L d hN)
  have hcount : (longLengthW k r).cost ≤ CostTotalBounds.countPolynomial L := by
    rw [longLengthW_cost, longLengthBudget_def]
    have hh := CostTotalBounds.countBudget_polynomial r k L (by omega) hkL hrL
    rw [natAdd_cost, natMul_cost, natMul_cost] at hh
    exact hh
  have hp : padding.cost ≤ (2 * L ^ 2 + 1) ^ 2 := by
    dsimp only [padding]
    rw [longLengthW_value]
    exact (CostCompression.replicateW_cost_le a (longPowerLength k r)).trans
      (CostTotalBounds.replicateBudget_polynomial (longPowerLength k r) L hq)
  have hw : power.cost ≤ CostTotalBounds.powerPolynomial L d := by
    have hh := wordW_cost letters.value hbinary padding.value
    simp only [padding, CostCompression.replicateW_value,
      longLengthW_value, List.length_replicate] at hh
    dsimp only [power, preparePower, prepareLetters]
    rw [CostCompression.replicateW_value, longLengthW_value]
    exact hh.trans (CostTotalBounds.powerBudget_polynomial dimension.value
      (longPowerLength k r) L d hN hq)
  have hx := (rowW_cost_le power.value cycle.value hpower).trans
    (CostTotalBounds.marginalBudget_input dimension.value (r + 1) L hN hrL)
  have hy := (columnW_cost_le power.value cycle.value hpower).trans
    (CostTotalBounds.marginalBudget_input dimension.value (r + 1) L hN hrL)
  rw [prepareW_def]
  dsimp only
  rw [CostTotalBounds.preparationPolynomial_def]
  change (buildStatesW cs).cost + dimension.cost + cycle.cost + letters.cost +
    (longLengthW k r).cost + padding.cost + power.cost +
    (rowW power.value cycle.value).cost + (columnW power.value cycle.value).cost ≤
    CostTotalBounds.statesPolynomial L d + CostTotalBounds.lettersPolynomial L d +
      CostTotalBounds.indicesPolynomial L d + CostTotalBounds.countPolynomial L +
      (2 * L ^ 2 + 1) ^ 2 + CostTotalBounds.powerPolynomial L d +
      2 * marginalPolynomial L L + (1 + L)
  have hsum :
      (buildStatesW cs).cost + dimension.cost + cycle.cost + letters.cost +
        (longLengthW k r).cost + padding.cost + power.cost +
        (rowW power.value cycle.value).cost + (columnW power.value cycle.value).cost =
      (buildStatesW cs).cost + letters.cost + cycle.cost +
        (longLengthW k r).cost + padding.cost + power.cost +
        ((rowW power.value cycle.value).cost + (columnW power.value cycle.value).cost) +
        dimension.cost := by
    omega
  rw [hsum]
  have hxy : (rowW power.value cycle.value).cost + (columnW power.value cycle.value).cost ≤
      2 * marginalPolynomial L L := by
    omega
  dsimp only [cycle, letters, power, prepareCycle, prepareLetters, preparePower] at hi hl hw hxy ⊢
  gcongr


/-- End-to-end register-work bound for `solveW` in terms of `preparationPolynomial` and
`cycleKernelPolynomial`. -/
theorem solveW_cost {d : ℕ} (cs : List (List (Fin d))) (hcs : cs.Nodup) (hne : cs ≠ [])
    (hpos : ∀ c ∈ cs, 0 < c.length) (hcode : Target.IsCode cs.toFinset)
    (a : Fin d) (k r : ℕ) (hpow : List.replicate (r + 1) a ∈ cs.toFinset)
    (hbound : ∀ c ∈ cs, c.length ≤ k) (hkL : k ≤ totalLength cs.toFinset) :
    (solveW cs hcs hcode a k r hpow).cost ≤
      CostTotalBounds.preparationPolynomial (totalLength cs.toFinset) d +
      CostTotalBounds.cycleKernelPolynomial (totalLength cs.toFinset) d := by
  let prepared := prepareW cs a k r hpow
  let hprepared := prepareW_spec cs hcs hcode a k r hpow
  let L := totalLength cs.toFinset
  have hrk : r + 1 ≤ k := by simpa using hbound _ (List.mem_toFinset.mp hpow)
  have hrL : r + 1 ≤ L := hrk.trans hkL
  have hN : prepared.value.N ≤ L := by
    have heq : prepared.value.N = Fintype.card (State cs.toFinset) := by
      simpa using Fintype.card_congr prepared.value.equiv
    rw [heq]
    exact state_card_le_totalLength cs.toFinset (by simpa using hne) (by simpa using hpos)
  have hp := prepareW_cost cs hcs hne hpos hcode a k r hpow hkL hrL
  have hr := (prepared.value.runW_cost hprepared hcode hrk).trans
    (CostTotalBounds.cycleKernelBudget_polynomial prepared.value.N d (r + 1) k L hN hrL hkL)
  rw [solveW_def]
  dsimp only
  dsimp only [prepared, L] at hp hr ⊢
  omega

end ConcreteCycle

end Papers.arxiv_2609_30817
