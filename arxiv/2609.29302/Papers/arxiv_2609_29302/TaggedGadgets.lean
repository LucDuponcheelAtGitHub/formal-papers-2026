module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Ben Daniel, "Constant-Probability
   Witness Isolation Implies $\mathrm{NP}\subseteq\mathrm{P/poly}$", arXiv:2609.29302,
   https://arxiv.org/abs/2609.29302. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Boolean.CodeComposition
public import CslibFrontier.Computability.Circuit.Boolean.Substitution
public import CslibFrontier.Computability.Circuit.Encoding.Combinators
public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2609_29302.Defs

import CslibFrontier.Computability.Circuit.Boolean.EncodingSize
import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.AffineSpace.Restrict
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tagged Gadgets and Satisfying-Set Characterization (`§3.1`–`§3.2`, `arXiv:2609.29302`)

This module formalizes Section 3.1 (normalization) and Section 3.2 (`Definition 3.3` and
`Lemma 3.4`) of Sebastian Ben Daniel,
*"Constant-Probability Witness Isolation Implies $\mathrm{NP}\subseteq\mathrm{P/poly}$"*
(`arXiv:2609.29302`):

1. **Witness normalization (`§3.1`)**: `normWitness`, `evalNormalized`, and dummy predicate
   `evalDummy`.
2. **Guarded blocks and tagged-gadget compilation (`Definition 3.3`, `def:taggadget`)**:
   `guardedBlockCircuit`, `taggedGadgetOfTuple`, `taggedGadget`, gate-count bound
   `size_taggedGadgetOfTuple_le`, and logarithmic unpadded description-length bound
   `descLength_taggedGadgetOfTuple_le`.
3. **Satisfying sets and computable designated regions (`Lemma 3.4`, `lem:tagsets`)**:
   `chiAllYes`, `chiDesignated`, `designatedRegion`, `allYesSolSet`, and both tuple and
   canonically ordered pool characterizations (`lem_tagsets_all_yes_tuple`,
   `lem_tagsets_one_no_tuple`, `lem_tagsets_all_yes`, `lem_tagsets_one_no`).
-/

public section

namespace Papers.arxiv_2609_29302

open Cslib Cslib.Circuits Turing.MultiTapeTM PaperLib
open scoped BigOperators

/-! ### 1. Normalization, Block Indexing, and Constructive Subcircuits (`§3.1`, `Definition 3.3`) -/

/-- Normalized witness `w(E) ∈ {0, 1}^ℓ` of a `YesAt ℓ` circuit `E`, obtained by zero-extending
its unique satisfying assignment (`§3.1`). -/
noncomputable def normWitness {ℓ : ℕ} (E : CircuitDesc) (hE : E ∈ YesAt ℓ) : BitString ℓ :=
  have h1 : E.solSet.Nonempty := Finset.card_pos.mp (by rw [(mem_YesAt.mp hE).2]; decide)
  BitString.zeroExtend (Classical.choose h1)

/-- For `E ∈ YesAt ℓ`, `E.solSet = {w₀}` where `normWitness E hE = BitString.zeroExtend w₀`. -/
theorem solSet_eq_singleton_of_mem_YesAt {ℓ : ℕ} {E : CircuitDesc} (hE : E ∈ YesAt ℓ) :
    ∃ w₀ : BitString E.arity, E.solSet = {w₀} ∧
      normWitness E hE = BitString.zeroExtend w₀ := by
  have hcard : E.solSet.card = 1 := (mem_YesAt.mp hE).2
  have hne : E.solSet.Nonempty := Finset.card_pos.mp (by omega)
  let w₀ := Classical.choose hne
  have hw₀ : w₀ ∈ E.solSet := Classical.choose_spec hne
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard
  have hwu : w₀ = u := Finset.mem_singleton.mp (hu ▸ hw₀)
  exact ⟨w₀, hwu ▸ hu, rfl⟩

/-- Normalized Boolean predicate `Ê(z)` on `z : BitString ℓ` (`§3.1`):
`E(z_0, …, z_{n(E)-1}) ∧ ⋀_{j = n(E)}^{ℓ - 1} (z_j = false)`. -/
def evalNormalized (ℓ : ℕ) (E : CircuitDesc) (z : BitString ℓ) : Bool :=
  E.eval (fun j : Fin E.arity => if h : j.val < ℓ then z ⟨j.val, h⟩ else false) &&
    (List.finRange ℓ).all fun q => if E.arity ≤ q.val then !z q else true

/-- When `E ∈ YesAt ℓ`, `evalNormalized ℓ E z = true` iff `z = normWitness E hE`. -/
theorem evalNormalized_eq_true_iff_of_mem_YesAt {ℓ : ℕ} {E : CircuitDesc} (hE : E ∈ YesAt ℓ)
    (z : BitString ℓ) :
    evalNormalized ℓ E z = true ↔ z = normWitness E hE := by
  have har : E.arity ≤ ℓ := (mem_YesAt.mp hE).1 ▸ E.arity_le_descLength
  obtain ⟨w₀, hsol, hnorm⟩ := solSet_eq_singleton_of_mem_YesAt hE
  rw [hnorm, evalNormalized, Bool.and_eq_true, List.all_eq_true]
  have hmem : ∀ u : BitString E.arity, E.eval u = true ↔ u = w₀ := by
    intro u
    rw [← CircuitDesc.mem_solSet, hsol, Finset.mem_singleton]
  rw [hmem]
  constructor
  · rintro ⟨hw, hzero⟩
    funext q
    by_cases hq : q.val < E.arity
    · have h1 := congrFun hw ⟨q.val, hq⟩
      simpa [BitString.zeroExtend, hq] using h1
    · have h2 := hzero q (List.mem_finRange q)
      have hge : E.arity ≤ q.val := Nat.le_of_not_lt hq
      simp only [hge, ↓reduceIte, Bool.not_eq_true'] at h2
      simp [BitString.zeroExtend, hq, h2]
  · rintro rfl
    refine ⟨?_, fun q _ => ?_⟩
    · funext j
      have hj : j.val < ℓ := Nat.lt_of_lt_of_le j.isLt har
      simp [BitString.zeroExtend, hj, j.isLt]
    · by_cases hge : E.arity ≤ q.val
      · have hnot : ¬ q.val < E.arity := Nat.not_lt.mpr hge
        simp [BitString.zeroExtend, hge, hnot]
      · simp [hge]

/-- When `E ∈ NoAt ℓ`, `evalNormalized ℓ E z = false` for every `z : BitString ℓ`. -/
theorem evalNormalized_eq_false_of_mem_NoAt {ℓ : ℕ} {E : CircuitDesc} (hE : E ∈ NoAt ℓ)
    (z : BitString ℓ) :
    evalNormalized ℓ E z = false := by
  have hempty : E.solSet = ∅ := Finset.card_eq_zero.mp (mem_NoAt.mp hE).2
  have heval : ∀ u : BitString E.arity, E.eval u = false := by
    intro u
    by_contra hne
    have htrue : E.eval u = true := Bool.eq_true_of_not_eq_false hne
    have hmem : u ∈ E.solSet := CircuitDesc.mem_solSet.mpr htrue
    simp [hempty] at hmem
  simp [evalNormalized, heval]

/-- Dummy predicate `Z_ℓ(z) = ⋀_{j = 0}^{ℓ - 1} (z_j = false)`. -/
def evalDummy (ℓ : ℕ) (z : BitString ℓ) : Bool :=
  (List.finRange ℓ).all fun q => !z q

/-- `evalDummy ℓ z = true ↔ z = 0`. -/
@[simp]
theorem evalDummy_eq_true_iff {ℓ : ℕ} {z : BitString ℓ} :
    evalDummy ℓ z = true ↔ z = 0 := by
  rw [evalDummy, List.all_eq_true]
  constructor
  · intro h
    funext q
    have hq := h q (List.mem_finRange q)
    change z q = false
    simpa using hq
  · rintro rfl q _
    rfl

/-- Canonical ordered list of equation blocks `(i, a)` (`i : Fin F.m`, `a : Fin (F.codim i)`) for a
region family `F`. -/
noncomputable def RegionFamily.blocksList (F : RegionFamily) :
    List (Σ i : Fin F.m, Fin (F.codim i)) :=
  (List.finRange F.m).flatMap fun i => (List.finRange (F.codim i)).map fun a => ⟨i, a⟩

/-- Explicit `flatMap` presentation of `F.blocksList`. -/
theorem RegionFamily.blocksList_eq_flatMap (F : RegionFamily) :
    F.blocksList =
      (List.finRange F.m).flatMap fun i => (List.finRange (F.codim i)).map fun a => ⟨i, a⟩ := by
  unfold RegionFamily.blocksList
  rfl

/-- Total number of guarded blocks `R = ∑_i r_i = F.blocksList.length`. -/
@[expose, implicit_reducible]
noncomputable def RegionFamily.totalBlocks (F : RegionFamily) : ℕ :=
  F.blocksList.length

/-- The length of `F.blocksList` equals `F.totalBlocks`. -/
@[simp]
theorem RegionFamily.length_blocksList (F : RegionFamily) :
    F.blocksList.length = F.totalBlocks := by
  rfl

/-- `F.blocksList` contains every pair `⟨i, a⟩` without duplicates. -/
theorem RegionFamily.nodup_blocksList (F : RegionFamily) : F.blocksList.Nodup := by
  have hsub : ∀ l : List (Fin F.m), l.Nodup →
      (l.flatMap fun i =>
        (List.finRange (F.codim i)).map fun a => (⟨i, a⟩ : Σ i, Fin (F.codim i))).Nodup := by
    intro l hl
    induction l with
    | nil => simp
    | cons i l ih =>
      obtain ⟨hni, hnl⟩ := List.nodup_cons.mp hl
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨(List.nodup_finRange (F.codim i)).map (fun a₁ a₂ h =>
        eq_of_heq (Sigma.mk.inj_iff.mp h).2), ih hnl, ?_⟩
      intro p₁ hp₁ p₂ hp₂ heq
      subst heq
      obtain ⟨a₁, _, rfl⟩ := List.mem_map.mp hp₁
      obtain ⟨j, hj, hpj⟩ := List.mem_flatMap.mp hp₂
      obtain ⟨a₂, _, heq⟩ := List.mem_map.mp hpj
      exact hni ((Sigma.mk.inj_iff.mp heq).1 ▸ hj)
  exact hsub (List.finRange F.m) (List.nodup_finRange F.m)

/-- Every `p : Σ i : Fin F.m, Fin (F.codim i)` occurs in `F.blocksList`. -/
theorem RegionFamily.mem_blocksList (F : RegionFamily) (p : Σ i : Fin F.m, Fin (F.codim i)) :
    p ∈ F.blocksList := by
  rcases p with ⟨i, a⟩
  dsimp only [RegionFamily.blocksList]
  exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨a, List.mem_finRange a,
    rfl⟩⟩

/-- `F.totalBlocks = ∑ i : Fin F.m, F.codim i`. -/
theorem RegionFamily.totalBlocks_eq_sum (F : RegionFamily) :
    F.totalBlocks = ∑ i : Fin F.m, F.codim i := by
  simp [RegionFamily.totalBlocks, RegionFamily.blocksList, List.length_flatMap,
    Fin.sum_univ_def]

/-- `F.totalBlocks ≤ F.m * F.d`. -/
theorem RegionFamily.totalBlocks_le_mul (F : RegionFamily) :
    F.totalBlocks ≤ F.m * F.d := by
  rw [F.totalBlocks_eq_sum]
  calc ∑ i : Fin F.m, F.codim i
      ≤ ∑ _i : Fin F.m, F.d := Finset.sum_le_sum fun i _ => Nat.sub_le _ _
    _ = F.m * F.d := by simp

/-! ### Constructive Subcircuits for Guarded Blocks (`Definition 3.3`) -/

/-- Constant 1-output De Morgan circuit of size `1`. -/
def constCircuit1 (n : ℕ) (b : Bool) : Circuit Boolean.signature n 1 :=
  Circuit.oneGate (.const b) Fin.elim0

/-- Single-input projection circuit of size `0`. -/
def wireCircuit1 {n : ℕ} (i : Fin n) : Circuit Boolean.signature n 1 :=
  Circuit.wiring Boolean.signature fun _ => i

/-- Negation of a 1-output circuit (`size = c.size + 1`). -/
def notCircuit1 {n : ℕ} (c : Circuit Boolean.signature n 1) : Circuit Boolean.signature n 1 :=
  (Circuit.oneGate (σ := Boolean.signature) Boolean.Op.not id).comp c

/-- Binary AND of two 1-output circuits (`size = c₁.size + c₂.size + 1`). -/
def andCircuit1 {n : ℕ} (c₁ c₂ : Circuit Boolean.signature n 1) : Circuit Boolean.signature n 1 :=
  (Circuit.oneGate (σ := Boolean.signature) Boolean.Op.and id).comp (c₁.append c₂)

/-- Binary OR of two 1-output circuits (`size = c₁.size + c₂.size + 1`). -/
def orCircuit1 {n : ℕ} (c₁ c₂ : Circuit Boolean.signature n 1) : Circuit Boolean.signature n 1 :=
  (Circuit.oneGate (σ := Boolean.signature) Boolean.Op.or id).comp (c₁.append c₂)

/-- Fixed 2-input XOR De Morgan circuit of size `5`. -/
def xorOpCircuit : Circuit Boolean.signature (1 + 1) 1 :=
  orCircuit1
    (andCircuit1 (wireCircuit1 0) (notCircuit1 (wireCircuit1 1)))
    (andCircuit1 (notCircuit1 (wireCircuit1 0)) (wireCircuit1 1))

/-- Fixed 2-input AND De Morgan circuit of size `1`. -/
def andOpCircuit : Circuit Boolean.signature (1 + 1) 1 :=
  Circuit.oneGate (σ := Boolean.signature) Boolean.Op.and id

/-- `constCircuit1 n b` evaluates to `b`. -/
@[simp]
theorem eval_constCircuit1 (n : ℕ) (b : Bool) (x : BitString n) :
    (constCircuit1 n b).eval Boolean.interpretation x 0 = b := by
  simp [constCircuit1, Circuit.eval_oneGate]
  rfl

/-- `constCircuit1 n b` has size `1`. -/
@[simp]
theorem size_constCircuit1 (n : ℕ) (b : Bool) : (constCircuit1 n b).size = 1 := by
  simp [constCircuit1, Circuit.size_oneGate]

/-- `constCircuit1 n b` has code `([(.const b, [])], [n])`. -/
@[simp]
theorem code_constCircuit1 (n : ℕ) (b : Bool) :
    (constCircuit1 n b).code = ([(.const b, [])], [n]) := by
  simp [constCircuit1, Circuit.code_oneGate]

/-- `wireCircuit1 i` evaluates to `x i`. -/
@[simp]
theorem eval_wireCircuit1 {n : ℕ} (i : Fin n) (x : BitString n) :
    (wireCircuit1 i).eval Boolean.interpretation x 0 = x i := by
  simp [wireCircuit1, Circuit.eval_wiring]

/-- `wireCircuit1 i` has size `0`. -/
@[simp]
theorem size_wireCircuit1 {n : ℕ} (i : Fin n) : (wireCircuit1 i).size = 0 := by
  simp [wireCircuit1, Circuit.size_wiring]

/-- `wireCircuit1 i` has code `([], [i.val])`. -/
@[simp]
theorem code_wireCircuit1 {n : ℕ} (i : Fin n) : (wireCircuit1 i).code = ([], [i.val]) := by
  simp [wireCircuit1, Circuit.code_wiring]

/-- `notCircuit1 c` negates the output of `c`. -/
@[simp]
theorem eval_notCircuit1 {n : ℕ} (c : Circuit Boolean.signature n 1) (x : BitString n) :
    (notCircuit1 c).eval Boolean.interpretation x 0 = !(c.eval Boolean.interpretation x 0) := by
  rw [notCircuit1, Circuit.eval_comp, Circuit.eval_oneGate]
  rfl

/-- `notCircuit1 c` has size `c.size + 1`. -/
@[simp]
theorem size_notCircuit1 {n : ℕ} (c : Circuit Boolean.signature n 1) :
    (notCircuit1 c).size = c.size + 1 := by
  rw [notCircuit1, Circuit.size_comp, Circuit.size_oneGate]

/-- `notCircuit1 c` composes `.not` with `c.code`. -/
theorem code_notCircuit1 {n : ℕ} (c : Circuit Boolean.signature n 1) :
    (notCircuit1 c).code =
      Boolean.compCode n
        (Circuit.oneGate (σ := Boolean.signature) Boolean.Op.not id).code c.code := by
  rw [notCircuit1, ← Boolean.compCode_code]

/-- `andCircuit1 c₁ c₂` computes the conjunction of `c₁` and `c₂`. -/
@[simp]
theorem eval_andCircuit1 {n : ℕ} (c₁ c₂ : Circuit Boolean.signature n 1) (x : BitString n) :
    (andCircuit1 c₁ c₂).eval Boolean.interpretation x 0 =
      (c₁.eval Boolean.interpretation x 0 && c₂.eval Boolean.interpretation x 0) := by
  rw [andCircuit1, Circuit.eval_comp, Circuit.eval_oneGate, Circuit.eval_append]
  change (Fin.append (c₁.eval Boolean.interpretation x) (c₂.eval Boolean.interpretation x)
    (Fin.castAdd 1 0) &&
    Fin.append (c₁.eval Boolean.interpretation x) (c₂.eval Boolean.interpretation x)
      (Fin.natAdd 1 0)) = _
  rw [Fin.append_left, Fin.append_right]

/-- `andCircuit1 c₁ c₂` has size `c₁.size + c₂.size + 1`. -/
@[simp]
theorem size_andCircuit1 {n : ℕ} (c₁ c₂ : Circuit Boolean.signature n 1) :
    (andCircuit1 c₁ c₂).size = c₁.size + c₂.size + 1 := by
  rw [andCircuit1, Circuit.size_comp, Circuit.size_append, Circuit.size_oneGate]

/-- `andCircuit1 c₁ c₂` composes `andOpCircuit.code` with `appendCode n c₁.code c₂.code`. -/
theorem code_andCircuit1 {n : ℕ} (c₁ c₂ : Circuit Boolean.signature n 1) :
    (andCircuit1 c₁ c₂).code =
      Boolean.compCode n andOpCircuit.code (Boolean.appendCode n c₁.code c₂.code) := by
  dsimp only [andCircuit1, andOpCircuit]
  rw [← Boolean.compCode_code, ← Boolean.appendCode_code]

/-- `orCircuit1 c₁ c₂` computes the disjunction of `c₁` and `c₂`. -/
@[simp]
theorem eval_orCircuit1 {n : ℕ} (c₁ c₂ : Circuit Boolean.signature n 1) (x : BitString n) :
    (orCircuit1 c₁ c₂).eval Boolean.interpretation x 0 =
      (c₁.eval Boolean.interpretation x 0 || c₂.eval Boolean.interpretation x 0) := by
  rw [orCircuit1, Circuit.eval_comp, Circuit.eval_oneGate, Circuit.eval_append]
  change (Fin.append (c₁.eval Boolean.interpretation x) (c₂.eval Boolean.interpretation x)
    (Fin.castAdd 1 0) ||
    Fin.append (c₁.eval Boolean.interpretation x) (c₂.eval Boolean.interpretation x)
      (Fin.natAdd 1 0)) = _
  rw [Fin.append_left, Fin.append_right]

/-- `orCircuit1 c₁ c₂` has size `c₁.size + c₂.size + 1`. -/
@[simp]
theorem size_orCircuit1 {n : ℕ} (c₁ c₂ : Circuit Boolean.signature n 1) :
    (orCircuit1 c₁ c₂).size = c₁.size + c₂.size + 1 := by
  rw [orCircuit1, Circuit.size_comp, Circuit.size_append, Circuit.size_oneGate]

/-- `orCircuit1 c₁ c₂` composes `.or` with `appendCode n c₁.code c₂.code`. -/
theorem code_orCircuit1 {n : ℕ} (c₁ c₂ : Circuit Boolean.signature n 1) :
    (orCircuit1 c₁ c₂).code =
      Boolean.compCode n
        (Circuit.oneGate (σ := Boolean.signature) Boolean.Op.or id).code
        (Boolean.appendCode n c₁.code c₂.code) := by
  dsimp only [orCircuit1]
  rw [← Boolean.compCode_code, ← Boolean.appendCode_code]

/-- `xorOpCircuit` evaluates to Boolean XOR on two 1-bit inputs. -/
theorem eval_xorOpCircuit (u v : Fin 1 → Bool) :
    xorOpCircuit.eval Boolean.interpretation (Fin.append u v) = fun _ => u 0 ^^ v 0 := by
  funext j
  rw [Subsingleton.elim j 0]
  simp only [xorOpCircuit, eval_orCircuit1, eval_andCircuit1, eval_notCircuit1, eval_wireCircuit1]
  have h0 : Fin.append u v 0 = u 0 := Fin.append_left u v (0 : Fin 1)
  have h1 : Fin.append u v 1 = v 0 := Fin.append_right u v (0 : Fin 1)
  rw [h0, h1]
  cases u 0 <;> cases v 0 <;> rfl

/-- `xorOpCircuit` has gate count `5`. -/
@[simp]
theorem size_xorOpCircuit : xorOpCircuit.size = 5 := by
  simp [xorOpCircuit]

private theorem eval_andOpCircuit (u v : Fin 1 → Bool) :
    andOpCircuit.eval Boolean.interpretation (Fin.append u v) = fun _ => u 0 && v 0 := by
  funext j
  rw [Subsingleton.elim j 0]
  simp [andOpCircuit, Circuit.eval_oneGate]
  rfl

private theorem size_andOpCircuit : andOpCircuit.size = 1 := by
  simp [andOpCircuit, Circuit.size_oneGate]

/-- Balanced conjunction of a list of 1-output circuits on `n` shared inputs. -/
def balancedAnd1 (n : ℕ) (cs : List (Circuit Boolean.signature n 1)) :
    Circuit Boolean.signature n 1 :=
  Circuit.balanced andOpCircuit (constCircuit1 n true) cs

/-- Serialized `CircuitCode` of `balancedAnd1 n cs`. -/
theorem code_balancedAnd1 (n : ℕ) (cs : List (Circuit Boolean.signature n 1)) :
    (balancedAnd1 n cs).code =
      Circuit.balancedCode n andOpCircuit.code ([(.const true, [])], [n])
        (cs.map Circuit.code) := by
  dsimp only [balancedAnd1]
  rw [Circuit.code_balanced, code_constCircuit1]

/-- `balancedAnd1` evaluates to `cs.all` of the leaf circuit evaluations. -/
@[simp]
theorem eval_balancedAnd1 (n : ℕ) (cs : List (Circuit Boolean.signature n 1)) (x : BitString n) :
    (balancedAnd1 n cs).eval Boolean.interpretation x 0 =
      cs.all fun c => c.eval Boolean.interpretation x 0 := by
  have heval := congrFun (Circuit.eval_balanced Boolean.interpretation andOpCircuit
    (constCircuit1 n true) cs x) 0
  rw [balancedAnd1, heval]
  have hhom : (cs.balancedFold (fun u v : Fin 1 → Bool => fun _ => u 0 && v 0)
      (fun _ => true) (fun c => c.eval Boolean.interpretation x)) 0 =
      cs.balancedFold (· && ·) true (fun c => c.eval Boolean.interpretation x 0) :=
    List.balancedFold_hom (fun f : Fin 1 → Bool => f 0) (op' := (· && ·))
      (fun _ _ => rfl) cs
  simp only [eval_andOpCircuit]
  have hunit : (constCircuit1 n true).eval Boolean.interpretation x = fun _ => true :=
    funext fun j => by rw [Subsingleton.elim j 0]; simp
  rw [hunit, hhom, List.balancedFold_eq_foldr]
  have hfold_all : ∀ l : List (Circuit Boolean.signature n 1),
      (l.map (fun c => c.eval Boolean.interpretation x 0)).foldr (· && ·) true =
        l.all (fun c => c.eval Boolean.interpretation x 0) := by
    intro l
    induction l with
    | nil => rfl
    | cons c l ih => simp [ih]
  exact hfold_all cs

/-- Gate-count bound for `balancedAnd1`: at most `1 + (cs.map size).sum + cs.length`. -/
theorem size_balancedAnd1_le (n : ℕ) (cs : List (Circuit Boolean.signature n 1)) :
    (balancedAnd1 n cs).size ≤ 1 + (cs.map Circuit.size).sum + cs.length := by
  have h := Circuit.size_balanced_le andOpCircuit (constCircuit1 n true) cs
  simpa [balancedAnd1, size_andOpCircuit] using h

/-- Balanced parity circuit testing `(⨁_{u : Fin d} (coeff u && x (tagWire u))) == rhs` on `n`
inputs (`size ≤ 5 * d + 7`). -/
def linearEqCircuit {n d : ℕ} (tagWire : Fin d → Fin n) (coeff : Fin d → Bool) (rhs : Bool) :
    Circuit Boolean.signature n 1 :=
  let leaves : List (Circuit Boolean.signature n 1) :=
    constCircuit1 n (!rhs) ::
      ((List.finRange d).filter coeff).map fun u => wireCircuit1 (tagWire u)
  Circuit.balanced xorOpCircuit (constCircuit1 n false) leaves

/-- `linearEqCircuit` evaluates to `(!rhs) ^^ foldr (^^) false ...`. -/
theorem eval_linearEqCircuit {n d : ℕ} (tagWire : Fin d → Fin n) (coeff : Fin d → Bool)
    (rhs : Bool) (x : BitString n) :
    (linearEqCircuit tagWire coeff rhs).eval Boolean.interpretation x 0 =
      ((!rhs) ^^ (((List.finRange d).filter coeff).map (fun u => x (tagWire u))).foldr (· ^^ ·)
        false) := by
  dsimp only [linearEqCircuit]
  have heval := congrFun (Circuit.eval_balanced Boolean.interpretation xorOpCircuit
    (constCircuit1 n false)
    (constCircuit1 n (!rhs) ::
      ((List.finRange d).filter coeff).map fun u => wireCircuit1 (tagWire u)) x) 0
  rw [heval]
  simp only [eval_xorOpCircuit]
  have hunit : (constCircuit1 n false).eval Boolean.interpretation x = fun _ => false :=
    funext fun j => by rw [Subsingleton.elim j 0]; simp
  have hhom : ((constCircuit1 n (!rhs) ::
      ((List.finRange d).filter coeff).map fun u => wireCircuit1 (tagWire u)).balancedFold
        (fun u v : Fin 1 → Bool => fun _ => u 0 ^^ v 0)
        (fun _ => false) (fun C => C.eval Boolean.interpretation x)) 0 =
      (constCircuit1 n (!rhs) ::
        ((List.finRange d).filter coeff).map fun u => wireCircuit1 (tagWire u)).balancedFold
        (· ^^ ·) false (fun C => C.eval Boolean.interpretation x 0) :=
    List.balancedFold_hom (fun f : Fin 1 → Bool => f 0) (op' := (· ^^ ·)) (fun _ _ => rfl) _
  rw [hunit, hhom, List.balancedFold_eq_foldr]
  simp [List.foldr_map]

/-- Serialized `CircuitCode` of `linearEqCircuit`. -/
theorem code_linearEqCircuit {n d : ℕ} (tagWire : Fin d → Fin n) (coeff : Fin d → Bool)
    (rhs : Bool) :
    (linearEqCircuit tagWire coeff rhs).code =
      Circuit.balancedCode n xorOpCircuit.code ([(.const false, [])], [n])
        (([(.const (!rhs), [])], [n]) ::
          (((List.finRange d).filter coeff).map fun u => ([], [(tagWire u).val]))) := by
  dsimp only [linearEqCircuit]
  rw [Circuit.code_balanced]
  simp [List.map_map, Function.comp_def]

/-- Gate-count bound for `linearEqCircuit`: at most `5 * d + 1`. -/
theorem size_linearEqCircuit_le {n d : ℕ} (tagWire : Fin d → Fin n) (coeff : Fin d → Bool)
    (rhs : Bool) :
    (linearEqCircuit tagWire coeff rhs).size ≤ 5 * d + 1 := by
  dsimp only [linearEqCircuit]
  set wlist := ((List.finRange d).filter coeff).map fun u => wireCircuit1 (tagWire u)
  have h := Circuit.size_balanced xorOpCircuit (constCircuit1 n false)
    (l := constCircuit1 n (!rhs) :: wlist) (List.cons_ne_nil _ _)
  have hsum : (wlist.map Circuit.size).sum = 0 := by
    simp [wlist, Function.comp_def]
  have hlen : wlist.length ≤ d := by
    dsimp only [wlist]
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans_eq List.length_finRange
  rw [List.map_cons, size_constCircuit1, List.sum_cons, hsum,
    List.length_cons, Nat.add_sub_cancel, size_xorOpCircuit] at h
  have hmul : wlist.length * 5 ≤ d * 5 := Nat.mul_le_mul_right 5 hlen
  omega

/-- Bridge between `linearEqCircuit` on Boolean tag bits and a linear functional
`lam : (Fin d → ZMod 2) →ₗ[ZMod 2] ZMod 2` with scalar `beta : ZMod 2`. -/
theorem eval_linearEqCircuit_iff_f2 {n d : ℕ} (tagWire : Fin d → Fin n)
    (lam : (Fin d → ZMod 2) →ₗ[ZMod 2] ZMod 2) (beta : ZMod 2) (x : BitString n) :
    (linearEqCircuit tagWire (fun u => decide (lam (Pi.single u 1) = 1))
      (decide (beta = 1))).eval Boolean.interpretation x 0 = true ↔
      lam (BinaryAffine.bitVecAddEquivF2 d (fun u => x (tagWire u))) = beta := by
  rw [eval_linearEqCircuit]
  set coeff : Fin d → Bool := fun u => decide (lam (Pi.single u 1) = 1)
  set tBool : BitString d := fun u => x (tagWire u)
  set tF2 : Fin d → ZMod 2 := BinaryAffine.bitVecAddEquivF2 d tBool
  have hxor_f2 : BinaryAffine.boolRingEquivZMod2
      ((((List.finRange d).filter coeff).map tBool).foldr (· ^^ ·) false) = lam tF2 := by
    have ht_decomp : ∑ u : Fin d, tF2 u • (Pi.single u 1 : Fin d → ZMod 2) = tF2 := by
      ext v
      simp [Pi.single_apply]
    conv_rhs => rw [← ht_decomp, map_sum]
    have hterm : ∀ u : Fin d, lam (tF2 u • Pi.single u 1) =
        BinaryAffine.boolRingEquivZMod2 (coeff u && tBool u) := by
      intro u
      rw [map_smul, smul_eq_mul]
      have hlam_u : lam (Pi.single u 1) = BinaryAffine.boolRingEquivZMod2 (coeff u) := by
        dsimp only [coeff]
        exact ((BinaryAffine.boolRingEquivZMod2).right_inv (lam (Pi.single u 1))).symm
      have ht_u : tF2 u = BinaryAffine.boolRingEquivZMod2 (tBool u) := rfl
      rw [hlam_u, ht_u, ← BinaryAffine.boolRingEquivZMod2.map_mul]
      congr 1
      cases coeff u <;> cases tBool u <;> rfl
    simp_rw [hterm]
    rw [← List.toFinset_finRange d, List.sum_toFinset _ (List.nodup_finRange d)]
    generalize List.finRange d = l
    induction l with
    | nil => rfl
    | cons u l ih =>
      rw [List.map_cons, List.sum_cons, ← ih]
      by_cases hc : coeff u = true
      · simp only [List.filter_cons_of_pos hc, List.map_cons, List.foldr_cons, hc, Bool.true_and]
        exact BinaryAffine.boolRingEquivZMod2.map_add (tBool u) _
      · have hcf : coeff u = false := Bool.eq_false_iff.mpr hc
        simp [hcf]
  have hrhs_f2 : BinaryAffine.boolRingEquivZMod2 (decide (beta = 1)) = beta :=
    BinaryAffine.boolRingEquivZMod2.right_inv beta
  generalize (((List.finRange d).filter coeff).map tBool).foldr (· ^^ ·) false = p at hxor_f2 ⊢
  rw [← hxor_f2, ← hrhs_f2, BinaryAffine.boolRingEquivZMod2.injective.eq_iff]
  cases decide (beta = 1) <;> cases p <;> decide

/-- Index bound `d + k * ℓ + q < d + R * ℓ` for block `k : Fin R` and coordinate `q : Fin ℓ`. -/
theorem blockWire_lt {d R ℓ : ℕ} (k : Fin R) (q : Fin ℓ) :
    d + k.val * ℓ + q.val < d + R * ℓ := by
  have hk : k.val * ℓ + q.val < R * ℓ :=
    calc k.val * ℓ + q.val < k.val * ℓ + ℓ := Nat.add_lt_add_left q.isLt _
      _ = (k.val + 1) * ℓ := by ring
      _ ≤ R * ℓ := Nat.mul_le_mul_right ℓ k.isLt
  omega

/-- Guarded block circuit `G_{i,a}(t, x^{i,a})` on `n = d + R * ℓ` inputs (`Equation (3.1)`):
`([λ_{i,a}(t) = β_{i,a}] ∧ Z_ℓ(x^{i,a})) ∨ ([λ_{i,a}(t) ≠ β_{i,a}] ∧ Ê_i(x^{i,a}))`. -/
def guardedBlockCircuit {d R ℓ : ℕ} (k : Fin R)
    (coeff : Fin d → Bool) (rhs : Bool) (E : CircuitDesc) :
    Circuit Boolean.signature (d + R * ℓ) 1 :=
  let n := d + R * ℓ
  let tagWire : Fin d → Fin n := fun u => ⟨u.val, by omega⟩
  let blockWire : Fin ℓ → Fin n := fun q => ⟨d + k.val * ℓ + q.val, blockWire_lt k q⟩
  let eqC := linearEqCircuit tagWire coeff rhs
  let dummyC := balancedAnd1 n
    ((List.finRange ℓ).map fun q => notCircuit1 (wireCircuit1 (blockWire q)))
  let evalEC : Circuit Boolean.signature n 1 :=
    let feedE : Fin E.arity → Fin n ⊕ Bool := fun j =>
      if h : j.val < ℓ then .inl (blockWire ⟨j.val, h⟩) else .inr false
    E.circuit.comp (Boolean.substituteCircuit feedE)
  let tailZeroC := balancedAnd1 n
    (((List.finRange ℓ).filter fun q => decide (E.arity ≤ q.val)).map
      fun q => notCircuit1 (wireCircuit1 (blockWire q)))
  let normEC := andCircuit1 evalEC tailZeroC
  orCircuit1 (andCircuit1 eqC dummyC) (andCircuit1 (notCircuit1 eqC) normEC)

/-- Compositional `CircuitCode` decomposition of `guardedBlockCircuit`. -/
theorem code_guardedBlockCircuit {d R ℓ : ℕ} (k : Fin R)
    (coeff : Fin d → Bool) (rhs : Bool) (E : CircuitDesc) :
    (guardedBlockCircuit (ℓ := ℓ) k coeff rhs E).code =
      let n := d + R * ℓ
      let tagWire : Fin d → Fin n := fun u => ⟨u.val, by omega⟩
      let blockWire : Fin ℓ → Fin n := fun q => ⟨d + k.val * ℓ + q.val, blockWire_lt k q⟩
      let eqC := linearEqCircuit tagWire coeff rhs
      let dummyC := balancedAnd1 n
        ((List.finRange ℓ).map fun q => notCircuit1 (wireCircuit1 (blockWire q)))
      let evalEC : Circuit Boolean.signature n 1 :=
        let feedE : Fin E.arity → Fin n ⊕ Bool := fun j =>
          if h : j.val < ℓ then .inl (blockWire ⟨j.val, h⟩) else .inr false
        E.circuit.comp (Boolean.substituteCircuit feedE)
      let tailZeroC := balancedAnd1 n
        (((List.finRange ℓ).filter fun q => decide (E.arity ≤ q.val)).map
          fun q => notCircuit1 (wireCircuit1 (blockWire q)))
      let normEC := andCircuit1 evalEC tailZeroC
      (orCircuit1 (andCircuit1 eqC dummyC) (andCircuit1 (notCircuit1 eqC) normEC)).code := by
  unfold guardedBlockCircuit
  rfl

/-- Exact evaluation semantics of `guardedBlockCircuit` on `BitString (d + R * ℓ)`. -/
theorem eval_guardedBlockCircuit {d R ℓ : ℕ} (k : Fin R)
    (coeff : Fin d → Bool) (rhs : Bool) (E : CircuitDesc) (z : BitString (d + R * ℓ)) :
    let tagWire : Fin d → Fin (d + R * ℓ) := fun u => ⟨u.val, by omega⟩
    let blockSlice : BitString ℓ := fun q => z ⟨d + k.val * ℓ + q.val, blockWire_lt k q⟩
    let eqBit := (linearEqCircuit tagWire coeff rhs).eval Boolean.interpretation z 0
    (guardedBlockCircuit (ℓ := ℓ) k coeff rhs E).eval Boolean.interpretation z 0 =
      ((eqBit && evalDummy ℓ blockSlice) || ((!eqBit) && evalNormalized ℓ E blockSlice)) := by
  intro tagWire blockSlice eqBit
  dsimp only [guardedBlockCircuit]
  simp only [eval_orCircuit1, eval_andCircuit1, eval_notCircuit1]
  congr 2
  · rw [eval_balancedAnd1, evalDummy, List.all_map]
    exact List.all_congr rfl fun q => by simp [blockSlice]
  · congr 1
    · rw [Circuit.eval_comp, Boolean.eval_substituteCircuit]
      congr 1
      funext j
      by_cases hj : j.val < ℓ <;> simp [Boolean.substitute, blockSlice, hj]
    · rw [eval_balancedAnd1, List.all_map, List.all_filter]
      refine List.all_congr rfl fun q => ?_
      by_cases hge : E.arity ≤ q.val <;> simp [blockSlice, hge]

/-- Gate-count bound for `guardedBlockCircuit`: at most `10 * d + 6 * ℓ + E.circuit.size + 12`. -/
theorem size_guardedBlockCircuit_le {d R ℓ : ℕ} (k : Fin R)
    (coeff : Fin d → Bool) (rhs : Bool) (E : CircuitDesc) :
    (guardedBlockCircuit (ℓ := ℓ) k coeff rhs E).size ≤ 10 * d + 6 * ℓ + E.circuit.size + 12 := by
  dsimp only [guardedBlockCircuit]
  simp only [size_orCircuit1, size_andCircuit1, size_notCircuit1, Circuit.size_comp,
    Boolean.size_substituteCircuit]
  have heq := size_linearEqCircuit_le (n := d + R * ℓ) (fun u : Fin d => ⟨u.val, by omega⟩)
    coeff rhs
  have hdummy := size_balancedAnd1_le (d + R * ℓ)
    ((List.finRange ℓ).map fun q : Fin ℓ =>
      notCircuit1 (wireCircuit1 ⟨d + k.val * ℓ + q.val, blockWire_lt k q⟩))
  have hdummy_sum : (((List.finRange ℓ).map fun q : Fin ℓ =>
      notCircuit1 (wireCircuit1 ⟨d + k.val * ℓ + q.val, blockWire_lt k q⟩)).map
        Circuit.size).sum = ℓ := by
    simp [Function.comp_def]
  rw [hdummy_sum, List.length_map, List.length_finRange] at hdummy
  set flt := (List.finRange ℓ).filter fun q : Fin ℓ => decide (E.arity ≤ q.val)
  have htail := size_balancedAnd1_le (d + R * ℓ)
    (flt.map fun q =>
      notCircuit1 (wireCircuit1 ⟨d + k.val * ℓ + q.val, blockWire_lt k q⟩))
  have htail_sum : ((flt.map fun q =>
      notCircuit1 (wireCircuit1 ⟨d + k.val * ℓ + q.val, blockWire_lt k q⟩)).map
        Circuit.size).sum = flt.length := by
    simp [Function.comp_def]
  have hflt_le : flt.length ≤ ℓ := (List.length_filter_le _ _).trans_eq List.length_finRange
  rw [htail_sum, List.length_map] at htail
  omega

/-- **Definition 3.3 (`def:taggadget`)**: Compiled tagged-gadget circuit `H_ℱ(Q)` for a region
family `F`, source length `ℓ`, and ordered member tuple `members : Fin F.m → CircuitDesc`, on
`n = F.d + F.totalBlocks * ℓ` ordered input variables. -/
@[expose, implicit_reducible]
noncomputable def taggedGadgetOfTuple (F : RegionFamily) (ℓ : ℕ)
    (members : Fin F.m → CircuitDesc) : CircuitDesc where
  arity := F.d + F.totalBlocks * ℓ
  circuit :=
    balancedAnd1 (F.d + F.totalBlocks * ℓ)
      ((List.finRange F.totalBlocks).map fun k =>
        let blk := F.blocksList[k.val]'(k.isLt)
        guardedBlockCircuit (d := F.d) (R := F.totalBlocks) (ℓ := ℓ) k
          (fun u => decide (F.lam blk.1 blk.2 (Pi.single u 1) = 1))
          (decide (F.beta blk.1 blk.2 = 1))
          (members blk.1))
  pad := []

/-- Serialized `CircuitCode` of `(taggedGadgetOfTuple F ℓ members).circuit`. -/
theorem code_taggedGadgetOfTuple (F : RegionFamily) (ℓ : ℕ)
    (members : Fin F.m → CircuitDesc) :
    (taggedGadgetOfTuple F ℓ members).circuit.code =
      Circuit.balancedCode (F.d + F.totalBlocks * ℓ) andOpCircuit.code
        ([(.const true, [])], [F.d + F.totalBlocks * ℓ])
        ((List.finRange F.totalBlocks).map fun k =>
          let blk := F.blocksList[k.val]'(k.isLt.trans_eq F.length_blocksList.symm)
          (guardedBlockCircuit (d := F.d) (R := F.totalBlocks) (ℓ := ℓ) k
            (fun u => decide (F.lam blk.1 blk.2 (Pi.single u 1) = 1))
            (decide (F.beta blk.1 blk.2 = 1))
            (members blk.1)).code) := by
  dsimp only [taggedGadgetOfTuple]
  rw [code_balancedAnd1, List.map_map]
  rfl

/-- **Definition 3.3 (`def:taggadget`)**: Compiled tagged gadget `H_ℱ(Q)` on a canonically ordered
set `Q` of `m` distinct descriptions (`Q.sort (· ≤ ·)`). -/
@[expose, implicit_reducible]
noncomputable def taggedGadget (F : RegionFamily) (ℓ : ℕ) (Q : Finset CircuitDesc)
    (hcard : Q.card = F.m) : CircuitDesc :=
  taggedGadgetOfTuple F ℓ fun i =>
    (Q.sort (· ≤ ·))[i.val]'(by rw [Finset.length_sort]; exact i.isLt.trans_eq hcard.symm)

/-- Extract the `d`-bit tag `τ(z)` (`Lemma 3.6`) from a gadget witness `z`. -/
@[expose]
def tagProj {d m : ℕ} (z : BitString (d + m)) : BitString d :=
  BitString.fstBits z

/-- Pointwise evaluation of `tagProj`. -/
theorem tagProj_apply {d m : ℕ} (z : BitString (d + m)) (u : Fin d) :
    tagProj z u = z ⟨u.val, by omega⟩ := by
  unfold tagProj BitString.fstBits
  rfl

/-- Extract block `k : Fin R` (`x^{i,a} ∈ {0, 1}^ℓ`) from a gadget witness `z`. -/
@[expose]
def blockProj {d R ℓ : ℕ} (k : Fin R) (z : BitString (d + R * ℓ)) : BitString ℓ :=
  fun q => z ⟨d + k.val * ℓ + q.val, blockWire_lt k q⟩

/-- Assemble a gadget witness `(t, x) ∈ {0, 1}^{d + R * ℓ}` from a tag `t : BitString d` and block
assignments `x : Fin R → BitString ℓ`. -/
def assembleGadgetPoint {d R ℓ : ℕ} (t : BitString d) (x : Fin R → BitString ℓ) :
    BitString (d + R * ℓ) :=
  Fin.append t fun idx : Fin (R * ℓ) =>
    if hℓ : 0 < ℓ then
      x ⟨idx.val / ℓ, (Nat.div_lt_iff_lt_mul hℓ).mpr idx.isLt⟩ ⟨idx.val % ℓ, Nat.mod_lt _ hℓ⟩
    else false

/-- `assembleGadgetPoint t x` evaluates to `t ⟨i.val, hi⟩` on indices `i.val < d`. -/
theorem assembleGadgetPoint_lt {d R ℓ : ℕ} (t : BitString d) (x : Fin R → BitString ℓ)
    {i : Fin (d + R * ℓ)} (hi : i.val < d) :
    assembleGadgetPoint t x i = t ⟨i.val, hi⟩ := by
  conv_lhs => rw [show i = Fin.castAdd (R * ℓ) ⟨i.val, hi⟩ from Fin.ext rfl]
  rw [assembleGadgetPoint, Fin.append_left]

/-- `List.ofFn` decomposition of `assembleGadgetPoint t x`. -/
theorem ofFn_assembleGadgetPoint {d R ℓ : ℕ} (t : BitString d) (x : Fin R → BitString ℓ) :
    List.ofFn (assembleGadgetPoint t x) =
      List.ofFn t ++ List.ofFn (fun idx : Fin (R * ℓ) =>
        if hℓ : 0 < ℓ then
          x ⟨idx.val / ℓ, (Nat.div_lt_iff_lt_mul hℓ).mpr idx.isLt⟩
            ⟨idx.val % ℓ, Nat.mod_lt _ hℓ⟩
        else false) :=
  List.ofFn_fin_append _ _

/-- `tagProj` recovers `t` from `assembleGadgetPoint t x`. -/
@[simp]
theorem tagProj_assembleGadgetPoint {d R ℓ : ℕ} (t : BitString d) (x : Fin R → BitString ℓ) :
    tagProj (assembleGadgetPoint t x) = t := by
  simp [tagProj, assembleGadgetPoint]

/-- `blockProj k` recovers `x k` from `assembleGadgetPoint t x`. -/
@[simp]
theorem blockProj_assembleGadgetPoint {d R ℓ : ℕ} (t : BitString d) (x : Fin R → BitString ℓ)
    (k : Fin R) :
    blockProj k (assembleGadgetPoint t x) = x k := by
  funext q
  have hℓ : 0 < ℓ := Nat.zero_lt_of_lt q.isLt
  dsimp only [blockProj, assembleGadgetPoint]
  have hidx : (⟨d + k.val * ℓ + q.val, blockWire_lt k q⟩ : Fin (d + R * ℓ)) =
      Fin.natAdd d ⟨k.val * ℓ + q.val, by
        have := blockWire_lt (d := 0) k q
        omega⟩ := by
    ext
    simp [Nat.add_assoc]
  rw [hidx, Fin.append_right]
  simp only [hℓ, ↓reduceDIte]
  have hdiv : (k.val * ℓ + q.val) / ℓ = k.val := by
    rw [mul_comm, Nat.mul_add_div hℓ, Nat.div_eq_of_lt q.isLt, add_zero]
  have hmod : (k.val * ℓ + q.val) % ℓ = q.val := by
    rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod_of_dvd _ (dvd_refl ℓ),
      Nat.mod_eq_of_lt q.isLt]
  congr 1
  · exact Fin.ext hdiv
  · exact Fin.ext hmod

/-- Every `z : BitString (d + R * ℓ)` decomposes uniquely as
`assembleGadgetPoint (tagProj z) (fun k => blockProj k z)`. -/
theorem assembleGadgetPoint_tagProj_blockProj {d R ℓ : ℕ} (z : BitString (d + R * ℓ)) :
    assembleGadgetPoint (tagProj z) (fun k => blockProj k z) = z := by
  funext idx
  refine Fin.addCases (fun u => ?_) (fun v => ?_) idx
  · simp [assembleGadgetPoint, tagProj]
  · have hℓ : 0 < ℓ := by
      rcases Nat.eq_zero_or_pos ℓ with rfl | hpos
      · exact absurd v.isLt (by simp)
      · exact hpos
    simp only [assembleGadgetPoint, Fin.append_right, hℓ, ↓reduceDIte, blockProj]
    congr 1
    ext
    simp only [Fin.val_natAdd]
    have hdiv := Nat.div_add_mod v.val ℓ
    linarith

/-- Exact evaluation characterization of `taggedGadgetOfTuple`: `z` satisfies `H_ℱ(Q)` iff every
block `k : Fin F.totalBlocks` satisfies its guarded disjunction (`Equations (3.1)–(3.2)`). -/
theorem eval_taggedGadgetOfTuple_eq_true_iff (F : RegionFamily) (ℓ : ℕ)
    (members : Fin F.m → CircuitDesc) (z : BitString (F.d + F.totalBlocks * ℓ)) :
    (taggedGadgetOfTuple F ℓ members).eval z = true ↔
      ∀ k : Fin F.totalBlocks,
        let blk := F.blocksList[k.val]'(k.isLt)
        let tF2 := BinaryAffine.bitVecAddEquivF2 F.d (tagProj z)
        (F.lam blk.1 blk.2 tF2 = F.beta blk.1 blk.2 ∧ blockProj k z = 0) ∨
        (F.lam blk.1 blk.2 tF2 ≠ F.beta blk.1 blk.2 ∧
          evalNormalized ℓ (members blk.1) (blockProj k z) = true) := by
  unfold taggedGadgetOfTuple
  rw [CircuitDesc.eval_mk, eval_balancedAnd1, List.all_map, List.all_eq_true]
  refine ⟨fun h k => ?_, fun h k _ => ?_⟩
  · have hk := h k (List.mem_finRange k)
    dsimp only [Function.comp_apply] at hk
    rw [eval_guardedBlockCircuit] at hk
    set blk := F.blocksList[k.val]'(k.isLt)
    have htag_eq : (fun u : Fin F.d => z ⟨u.val, by omega⟩) = tagProj z := rfl
    have heq_iff := eval_linearEqCircuit_iff_f2
      (fun u : Fin F.d => (⟨u.val, by omega⟩ : Fin (F.d + F.totalBlocks * ℓ)))
      (F.lam blk.1 blk.2) (F.beta blk.1 blk.2) z
    rw [htag_eq] at heq_iff
    by_cases hlin : (linearEqCircuit (fun u : Fin F.d => ⟨u.val, by omega⟩)
        (fun u => decide (F.lam blk.1 blk.2 (Pi.single u 1) = 1))
        (decide (F.beta blk.1 blk.2 = 1))).eval Boolean.interpretation z 0 = true
    · simp only [hlin, Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false,
        evalDummy_eq_true_iff] at hk
      exact .inl ⟨heq_iff.mp hlin, hk⟩
    · have hlinf : (linearEqCircuit (fun u : Fin F.d => ⟨u.val, by omega⟩)
          (fun u => decide (F.lam blk.1 blk.2 (Pi.single u 1) = 1))
          (decide (F.beta blk.1 blk.2 = 1))).eval Boolean.interpretation z 0 = false :=
        Bool.eq_false_iff.mpr hlin
      simp only [hlinf, Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_or] at hk
      exact .inr ⟨mt heq_iff.mpr hlin, hk⟩
  · specialize h k
    dsimp only [Function.comp_apply]
    rw [eval_guardedBlockCircuit]
    set blk := F.blocksList[k.val]'(k.isLt)
    have htag_eq : (fun u : Fin F.d => z ⟨u.val, by omega⟩) = tagProj z := rfl
    have heq_iff := eval_linearEqCircuit_iff_f2
      (fun u : Fin F.d => (⟨u.val, by omega⟩ : Fin (F.d + F.totalBlocks * ℓ)))
      (F.lam blk.1 blk.2) (F.beta blk.1 blk.2) z
    rw [htag_eq] at heq_iff
    rcases h with ⟨h1, h0⟩ | ⟨hne, hnorm⟩
    · have hlin := heq_iff.mpr h1
      have hdum : evalDummy ℓ (blockProj k z) = true := evalDummy_eq_true_iff.mpr h0
      have hbs : (fun q : Fin ℓ => z ⟨F.d + k.val * ℓ + q.val, blockWire_lt k q⟩) =
          blockProj k z := rfl
      rw [hbs]
      simp [hlin, h0]
    · have hlinf : (linearEqCircuit (fun u : Fin F.d => ⟨u.val, by omega⟩)
          (fun u => decide (F.lam blk.1 blk.2 (Pi.single u 1) = 1))
          (decide (F.beta blk.1 blk.2 = 1))).eval Boolean.interpretation z 0 = false :=
        Bool.eq_false_iff.mpr (mt heq_iff.mp hne)
      have hbs : (fun q : Fin ℓ => z ⟨F.d + k.val * ℓ + q.val, blockWire_lt k q⟩) =
          blockProj k z := rfl
      rw [hbs]
      simp [hlinf, hnorm]

/-- Gate-count bound on `taggedGadgetOfTuple` when every member has description length `≤ ℓ`:
`(taggedGadgetOfTuple F ℓ members).circuit.size ≤ 30 * (F.d + F.totalBlocks * (ℓ + F.d) + 1)`. -/
theorem size_taggedGadgetOfTuple_le (F : RegionFamily) (ℓ : ℕ)
    (members : Fin F.m → CircuitDesc) (hlen : ∀ i, (members i).descLength ≤ ℓ) :
    (taggedGadgetOfTuple F ℓ members).circuit.size ≤
      30 * (F.d + F.totalBlocks * (ℓ + F.d) + 1) := by
  dsimp only [taggedGadgetOfTuple]
  set cs := (List.finRange F.totalBlocks).map fun k =>
    let blk := F.blocksList[k.val]'(k.isLt)
    guardedBlockCircuit (d := F.d) (R := F.totalBlocks) (ℓ := ℓ) k
      (fun u => decide (F.lam blk.1 blk.2 (Pi.single u 1) = 1))
      (decide (F.beta blk.1 blk.2 = 1))
      (members blk.1)
  have hbal := size_balancedAnd1_le (F.d + F.totalBlocks * ℓ) cs
  have hitem : ∀ c ∈ cs, c.size ≤ 29 * (ℓ + F.d) := by
    intro c hc
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hc
    dsimp only
    set blk := F.blocksList[k.val]'(k.isLt)
    have hgb := size_guardedBlockCircuit_le (d := F.d) (R := F.totalBlocks) (ℓ := ℓ) k
      (fun u => decide (F.lam blk.1 blk.2 (Pi.single u 1) = 1))
      (decide (F.beta blk.1 blk.2 = 1)) (members blk.1)
    have hmsize : (members blk.1).circuit.size ≤ ℓ :=
      ((members blk.1).size_le_descLength).trans (hlen blk.1)
    have hd1 : 1 ≤ F.d := F.one_le_d
    omega
  have hsum : (cs.map Circuit.size).sum ≤ F.totalBlocks * (29 * (ℓ + F.d)) := by
    have h := List.sum_le_length_nsmul (cs.map Circuit.size) (29 * (ℓ + F.d)) fun s hs => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs
      exact hitem c hc
    simpa [cs] using h
  have hcs_len : cs.length = F.totalBlocks := by simp [cs]
  rw [hcs_len] at hbal
  have hd1 : 1 ≤ F.d := F.one_le_d
  nlinarith

/-- Unpadded description-length bound for `taggedGadgetOfTuple` (`§3.2`, p. 6):
`descLength ≤ O((d + R(ℓ + d)) log₂(d + R(ℓ + d) + 2))` with explicit constants. -/
theorem descLength_taggedGadgetOfTuple_le (F : RegionFamily) (ℓ : ℕ)
    (members : Fin F.m → CircuitDesc) (hlen : ∀ i, (members i).descLength ≤ ℓ) :
    let M := F.d + F.totalBlocks * (ℓ + F.d) + 1
    (taggedGadgetOfTuple F ℓ members).descLength ≤
      4096 * M * (Nat.log 2 (32 * M) + 1) := by
  intro M
  have hsize := size_taggedGadgetOfTuple_le F ℓ members hlen
  have hdesc := descLength_unpadded_le_log (taggedGadgetOfTuple F ℓ members).circuit
  have hmul_le : F.totalBlocks * ℓ ≤ F.totalBlocks * (ℓ + F.d) :=
    Nat.mul_le_mul_left F.totalBlocks (Nat.le_add_right ℓ F.d)
  have htot_31 : (F.d + F.totalBlocks * ℓ) + (taggedGadgetOfTuple F ℓ members).circuit.size ≤
      31 * M := by
    dsimp only [M]
    omega
  have hM1 : 1 ≤ M := by dsimp only [M]; omega
  have hsum_le : (F.d + F.totalBlocks * ℓ) +
      (taggedGadgetOfTuple F ℓ members).circuit.size + 1 ≤ 32 * M := by omega
  have htot_le : (F.d + F.totalBlocks * ℓ) + (taggedGadgetOfTuple F ℓ members).circuit.size ≤
      32 * M := by omega
  have hlog_le : Nat.log 2 ((F.d + F.totalBlocks * ℓ) +
      (taggedGadgetOfTuple F ℓ members).circuit.size) ≤ Nat.log 2 (32 * M) :=
    Nat.log_mono_right htot_le
  change (CircuitDesc.mk (F.d + F.totalBlocks * ℓ)
    (taggedGadgetOfTuple F ℓ members).circuit []).descLength ≤ _
  refine hdesc.trans ?_
  calc 128 * ((F.d + F.totalBlocks * ℓ) +
          (taggedGadgetOfTuple F ℓ members).circuit.size + 1) *
          (Nat.log 2 ((F.d + F.totalBlocks * ℓ) +
            (taggedGadgetOfTuple F ℓ members).circuit.size) + 1)
      ≤ 128 * (32 * M) * (Nat.log 2 (32 * M) + 1) := by
          gcongr
    _ = 4096 * M * (Nat.log 2 (32 * M) + 1) := by ring

/-- Unpadded description-length bound for `taggedGadget F ℓ Q hcard` when `Q ⊆ circuitDescsOfLength
ℓ`. -/
theorem descLength_taggedGadget_le (F : RegionFamily) (ℓ : ℕ) (Q : Finset CircuitDesc)
    (hcard : Q.card = F.m) (hQ : Q ⊆ circuitDescsOfLength ℓ) :
    let M := F.d + F.totalBlocks * (ℓ + F.d) + 1
    (taggedGadget F ℓ Q hcard).descLength ≤ 4096 * M * (Nat.log 2 (32 * M) + 1) :=
  descLength_taggedGadgetOfTuple_le F ℓ _ fun i => by
    have hmem : (Q.sort (· ≤ ·))[i.val]'(by
        rw [Finset.length_sort]; exact i.isLt.trans_eq hcard.symm) ∈ Q :=
      (Finset.mem_sort _).mp (List.getElem_mem _)
    exact (mem_circuitDescsOfLength.mp (hQ hmem)).le

/-! ### 2. Satisfying Sets and Computable Designated Regions (`Lemma 3.4`, `lem:tagsets`) -/

/-- Scalar multiplication `(b : ZMod 2) • w` of a Boolean witness `w : BitString ℓ` (`w` if
`b = 1`, `0` if `b = 0`). -/
def scaleWitness {ℓ : ℕ} (b : ZMod 2) (w : BitString ℓ) : BitString ℓ :=
  fun q => decide (b = 1) && w q

/-- `scaleWitness 0 w = 0`. -/
@[simp]
theorem scaleWitness_zero {ℓ : ℕ} (w : BitString ℓ) : scaleWitness 0 w = 0 := by
  funext q
  simp [scaleWitness]
  rfl

/-- `scaleWitness 1 w = w`. -/
@[simp]
theorem scaleWitness_one {ℓ : ℕ} (w : BitString ℓ) : scaleWitness 1 w = w := by
  funext q
  simp [scaleWitness]

/-- All-YES block completion map `χ(t)` (`Lemma 3.4(a)`): block `k = (i, a)` receives
`(λ_{i,a}(t) + β_{i,a}) • w_i`. -/
noncomputable def chiAllYes (F : RegionFamily) {ℓ : ℕ} (w : Fin F.m → BitString ℓ)
    (t : BitString F.d) : Fin F.totalBlocks → BitString ℓ :=
  fun k =>
    let blk := F.blocksList[k.val]'(k.isLt)
    let tF2 := BinaryAffine.bitVecAddEquivF2 F.d t
    scaleWitness (F.lam blk.1 blk.2 tF2 - F.beta blk.1 blk.2) (w blk.1)

/-- Designated block completion map `χ_j(t)` (`Lemma 3.4`): identical to `χ(t)` on blocks `i ≠ j`
and `0^ℓ` on blocks `i = j` (hence independent of `w j`). -/
noncomputable def chiDesignated (F : RegionFamily) {ℓ : ℕ} (j : Fin F.m)
    (w : Fin F.m → BitString ℓ) (t : BitString F.d) : Fin F.totalBlocks → BitString ℓ :=
  fun k =>
    let blk := F.blocksList[k.val]'(k.isLt)
    if blk.1 = j then 0
    else
      let tF2 := BinaryAffine.bitVecAddEquivF2 F.d t
      scaleWitness (F.lam blk.1 blk.2 tF2 - F.beta blk.1 blk.2) (w blk.1)

/-- Explicit block-level evaluation of `chiDesignated`. -/
theorem chiDesignated_apply (F : RegionFamily) {ℓ : ℕ} (j : Fin F.m)
    (w : Fin F.m → BitString ℓ) (t : BitString F.d) (k : Fin F.totalBlocks) :
    chiDesignated F j w t k =
      let blk := F.blocksList[k.val]'(k.isLt.trans_eq F.length_blocksList.symm)
      if blk.1 = j then 0
      else
        scaleWitness
          (F.lam blk.1 blk.2 (BinaryAffine.bitVecAddEquivF2 F.d t) - F.beta blk.1 blk.2)
          (w blk.1) := by
  unfold chiDesignated
  rfl

/-- `chiDesignated F j w` depends only on `w i` for `i ≠ j`. -/
theorem chiDesignated_congr (F : RegionFamily) {ℓ : ℕ} (j : Fin F.m)
    {w₁ w₂ : Fin F.m → BitString ℓ} (hw : ∀ i, i ≠ j → w₁ i = w₂ i) (t : BitString F.d) :
    chiDesignated F j w₁ t = chiDesignated F j w₂ t := by
  funext k
  dsimp only [chiDesignated]
  split_ifs with h
  · rfl
  · rw [hw _ h]

/-- On `K_j`, `χ_j(t)` agrees with `χ(t)` (`Lemma 3.4` proof). -/
theorem chiDesignated_eq_chiAllYes_of_mem (F : RegionFamily) {ℓ : ℕ} (j : Fin F.m)
    (w : Fin F.m → BitString ℓ) {t : BitString F.d}
    (ht : BinaryAffine.bitVecAddEquivF2 F.d t ∈ F.subspace j) :
    chiDesignated F j w t = chiAllYes F w t := by
  funext k
  dsimp only [chiDesignated, chiAllYes]
  set blk := F.blocksList[k.val]'(k.isLt)
  split_ifs with hbj
  · subst hbj
    have hmem := (F.mem_subspace_iff blk.1 (BinaryAffine.bitVecAddEquivF2 F.d t)).mp ht blk.2
    simp [hmem]
  · rfl

private noncomputable def designatedEmbed (F : RegionFamily) {ℓ : ℕ} (j : Fin F.m)
    (w : Fin F.m → BitString ℓ) :
    (Fin F.d → ZMod 2) ↪ BitString (F.d + F.totalBlocks * ℓ) where
  toFun tF2 :=
    let t := (BinaryAffine.bitVecAddEquivF2 F.d).symm tF2
    assembleGadgetPoint t (chiDesignated F j w t)
  inj' t₁ t₂ h := by
    have ht := congrArg tagProj h
    rw [tagProj_assembleGadgetPoint, tagProj_assembleGadgetPoint] at ht
    exact (BinaryAffine.bitVecAddEquivF2 F.d).symm.injective ht

@[simp]
private theorem designatedEmbed_apply (F : RegionFamily) {ℓ : ℕ} (j : Fin F.m)
    (w : Fin F.m → BitString ℓ) (tF2 : Fin F.d → ZMod 2) :
    designatedEmbed F j w tF2 =
      assembleGadgetPoint ((BinaryAffine.bitVecAddEquivF2 F.d).symm tF2)
        (chiDesignated F j w ((BinaryAffine.bitVecAddEquivF2 F.d).symm tF2)) := rfl

/-- Designated region `R_j(Q) = {(t, χ_j(t)) : t ∈ K_j}` (`Lemma 3.4`). -/
noncomputable def designatedRegion (F : RegionFamily) {ℓ : ℕ} (j : Fin F.m)
    (w : Fin F.m → BitString ℓ) : Finset (BitString (F.d + F.totalBlocks * ℓ)) :=
  (F.regionFinset j).map (designatedEmbed F j w)

/-- `designatedRegion F j w` depends only on `w i` for `i ≠ j`. -/
theorem designatedRegion_congr (F : RegionFamily) {ℓ : ℕ} (j : Fin F.m)
    {w₁ w₂ : Fin F.m → BitString ℓ} (hw : ∀ i, i ≠ j → w₁ i = w₂ i) :
    designatedRegion F j w₁ = designatedRegion F j w₂ := by
  ext z
  simp only [designatedRegion, Finset.mem_map, designatedEmbed_apply]
  refine exists_congr fun tF2 => and_congr_right fun _ => ?_
  rw [chiDesignated_congr F j hw]

/-- Membership characterization for `designatedRegion F j w`. -/
theorem mem_designatedRegion_iff (F : RegionFamily) {ℓ : ℕ} (j : Fin F.m)
    (w : Fin F.m → BitString ℓ) (z : BitString (F.d + F.totalBlocks * ℓ)) :
    z ∈ designatedRegion F j w ↔
      ∃ tF2 ∈ F.regionFinset j,
        (let t := (BinaryAffine.bitVecAddEquivF2 F.d).symm tF2
         assembleGadgetPoint t (chiDesignated F j w t)) = z := by
  simp [designatedRegion]

private noncomputable def allYesEmbed (F : RegionFamily) {ℓ : ℕ}
    (w : Fin F.m → BitString ℓ) :
    BitString F.d ↪ BitString (F.d + F.totalBlocks * ℓ) where
  toFun t := assembleGadgetPoint t (chiAllYes F w t)
  inj' t₁ t₂ h := by
    have ht := congrArg tagProj h
    simpa using ht

@[simp]
private theorem allYesEmbed_apply (F : RegionFamily) {ℓ : ℕ}
    (w : Fin F.m → BitString ℓ) (t : BitString F.d) :
    allYesEmbed F w t = assembleGadgetPoint t (chiAllYes F w t) := rfl

/-- All-YES satisfying set `S_Q = {(t, χ(t)) : t ∈ 𝔽_2^d}` (`Lemma 3.4(a)`). -/
noncomputable def allYesSolSet (F : RegionFamily) {ℓ : ℕ} (w : Fin F.m → BitString ℓ) :
    Finset (BitString (F.d + F.totalBlocks * ℓ)) :=
  (Finset.univ : Finset (BitString F.d)).map (allYesEmbed F w)

/-- Membership characterization for `allYesSolSet F w`. -/
theorem mem_allYesSolSet_iff (F : RegionFamily) {ℓ : ℕ} (w : Fin F.m → BitString ℓ)
    (z : BitString (F.d + F.totalBlocks * ℓ)) :
    z ∈ allYesSolSet F w ↔ ∃ t : BitString F.d, assembleGadgetPoint t (chiAllYes F w t) = z := by
  simp [allYesSolSet]

/-- The graph map `tF2 ↦ bitVecAddEquivF2 _ (assembleGadgetPoint (symm tF2) (chi ...))` is an
injective affine map `(Fin F.d → ZMod 2) →ᵃ[ZMod 2] (Fin (F.d + F.totalBlocks * ℓ) → ZMod 2)`. -/
private noncomputable def graphAffineMap (F : RegionFamily) {ℓ : ℕ}
    (active : Fin F.m → Bool) (w : Fin F.m → BitString ℓ) :
    (Fin F.d → ZMod 2) →ᵃ[ZMod 2] (Fin (F.d + F.totalBlocks * ℓ) → ZMod 2) :=
  let wF2 : Fin F.m → Fin ℓ → ZMod 2 := fun i => BinaryAffine.bitVecAddEquivF2 ℓ (w i)
  let blockLin (k : Fin F.totalBlocks) : (Fin F.d → ZMod 2) →ₗ[ZMod 2] (Fin ℓ → ZMod 2) :=
    let blk := F.blocksList[k.val]'(k.isLt)
    if active blk.1 then (F.lam blk.1 blk.2).smulRight (wF2 blk.1) else 0
  let blockConst (k : Fin F.totalBlocks) : Fin ℓ → ZMod 2 :=
    let blk := F.blocksList[k.val]'(k.isLt)
    if active blk.1 then (-F.beta blk.1 blk.2) • (wF2 blk.1) else 0
  let lin : (Fin F.d → ZMod 2) →ₗ[ZMod 2] (Fin (F.d + F.totalBlocks * ℓ) → ZMod 2) :=
    { toFun := fun t idx =>
        Fin.addCases t (fun v =>
          if hℓ : 0 < ℓ then
            blockLin ⟨v.val / ℓ, (Nat.div_lt_iff_lt_mul hℓ).mpr v.isLt⟩ t ⟨v.val % ℓ,
              Nat.mod_lt _ hℓ⟩
          else 0) idx
      map_add' := fun t₁ t₂ => funext fun idx => by
        refine Fin.addCases (fun _ => by simp [Fin.addCases_left]) (fun v => ?_) idx
        simp only [Pi.add_apply, Fin.addCases_right]
        split_ifs <;> simp [map_add]
      map_smul' := fun c t => funext fun idx => by
        refine Fin.addCases (fun _ => by simp [Fin.addCases_left]) (fun v => ?_) idx
        simp only [Pi.smul_apply, Fin.addCases_right, RingHom.id_apply]
        split_ifs <;> simp [map_smul] }
  let cst : Fin (F.d + F.totalBlocks * ℓ) → ZMod 2 := fun idx =>
    Fin.addCases (fun _ => 0) (fun v =>
      if hℓ : 0 < ℓ then
        blockConst ⟨v.val / ℓ, (Nat.div_lt_iff_lt_mul hℓ).mpr v.isLt⟩ ⟨v.val % ℓ, Nat.mod_lt _ hℓ⟩
      else 0) idx
  { toFun := fun t => lin t + cst
    linear := lin
    map_vadd' := fun p v => by simp [vadd_eq_add, map_add, add_assoc] }

private theorem graphAffineMap_injective (F : RegionFamily) {ℓ : ℕ}
    (active : Fin F.m → Bool) (w : Fin F.m → BitString ℓ) :
    Function.Injective (graphAffineMap F active w) := by
  intro t₁ t₂ h
  funext u
  have hu := congrFun h (Fin.castAdd (F.totalBlocks * ℓ) u)
  simpa [graphAffineMap] using hu

private theorem scaleWitness_f2_eq {ℓ : ℕ} (lamVal betaVal : ZMod 2) (w : BitString ℓ)
    (q : Fin ℓ) :
    BinaryAffine.boolRingEquivZMod2 (scaleWitness (lamVal - betaVal) w q) =
      lamVal * BinaryAffine.boolRingEquivZMod2 (w q) +
        (-betaVal) * BinaryAffine.boolRingEquivZMod2 (w q) := by
  dsimp only [scaleWitness]
  generalize w q = b
  clear ℓ w q
  simp only [BinaryAffine.boolRingEquivZMod2_apply]
  fin_cases lamVal <;> fin_cases betaVal <;> cases b <;> rfl

private theorem graphAffineMap_all_true_eq (F : RegionFamily) {ℓ : ℕ}
    (w : Fin F.m → BitString ℓ) (tF2 : Fin F.d → ZMod 2) :
    graphAffineMap F (fun _ => true) w tF2 =
      BinaryAffine.bitVecAddEquivF2 (F.d + F.totalBlocks * ℓ)
        (assembleGadgetPoint ((BinaryAffine.bitVecAddEquivF2 F.d).symm tF2)
          (chiAllYes F w ((BinaryAffine.bitVecAddEquivF2 F.d).symm tF2))) := by
  funext idx
  refine Fin.addCases (fun u => ?_) (fun v => ?_) idx
  · have h := congrFun ((BinaryAffine.bitVecAddEquivF2 F.d).apply_symm_apply tF2) u
    simpa [graphAffineMap, assembleGadgetPoint] using h.symm
  · simp only [graphAffineMap, assembleGadgetPoint, BinaryAffine.bitVecAddEquivF2_apply,
      AffineMap.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.add_apply, Fin.addCases_right, Fin.append_right]
    by_cases hℓ : 0 < ℓ
    · simp only [hℓ, ↓reduceDIte, ↓reduceIte, chiAllYes,
        (BinaryAffine.bitVecAddEquivF2 F.d).apply_symm_apply,
        LinearMap.smulRight_apply, Pi.smul_apply, smul_eq_mul,
        BinaryAffine.bitVecAddEquivF2_apply]
      set k : Fin F.totalBlocks := ⟨v.val / ℓ, (Nat.div_lt_iff_lt_mul hℓ).mpr v.isLt⟩
      set q : Fin ℓ := ⟨v.val % ℓ, Nat.mod_lt _ hℓ⟩
      set blk := F.blocksList[k.val]'(k.isLt)
      exact (scaleWitness_f2_eq (F.lam blk.1 blk.2 tF2) (F.beta blk.1 blk.2) (w blk.1) q).symm
    · simp [hℓ]

private theorem graphAffineMap_designated_eq (F : RegionFamily) {ℓ : ℕ} (j : Fin F.m)
    (w : Fin F.m → BitString ℓ) (tF2 : Fin F.d → ZMod 2) :
    graphAffineMap F (fun i => decide (i ≠ j)) w tF2 =
      BinaryAffine.bitVecAddEquivF2 (F.d + F.totalBlocks * ℓ)
        (assembleGadgetPoint ((BinaryAffine.bitVecAddEquivF2 F.d).symm tF2)
          (chiDesignated F j w ((BinaryAffine.bitVecAddEquivF2 F.d).symm tF2))) := by
  funext idx
  refine Fin.addCases (fun u => ?_) (fun v => ?_) idx
  · have h := congrFun ((BinaryAffine.bitVecAddEquivF2 F.d).apply_symm_apply tF2) u
    simpa [graphAffineMap, assembleGadgetPoint] using h.symm
  · simp only [graphAffineMap, assembleGadgetPoint, BinaryAffine.bitVecAddEquivF2_apply,
      AffineMap.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.add_apply, Fin.addCases_right, Fin.append_right]
    by_cases hℓ : 0 < ℓ
    · simp only [hℓ, ↓reduceDIte, chiDesignated,
        (BinaryAffine.bitVecAddEquivF2 F.d).apply_symm_apply]
      set k : Fin F.totalBlocks := ⟨v.val / ℓ, (Nat.div_lt_iff_lt_mul hℓ).mpr v.isLt⟩
      set q : Fin ℓ := ⟨v.val % ℓ, Nat.mod_lt _ hℓ⟩
      set blk := F.blocksList[k.val]'(k.isLt)
      by_cases hij : blk.1 = j
      · simp [hij]
      · simp only [hij, ne_eq, not_false_eq_true, decide_true, ↓reduceIte,
          LinearMap.smulRight_apply, Pi.smul_apply, smul_eq_mul,
          BinaryAffine.bitVecAddEquivF2_apply]
        exact (scaleWitness_f2_eq (F.lam blk.1 blk.2 tF2) (F.beta blk.1 blk.2) (w blk.1) q).symm
    · simp [hℓ]

/-- **Lemma 3.4(a) (`lem:tagsets`)**: When every member `members i` of a tuple is in `YesAt ℓ` with
normalized witness `w i = normWitness (members i) (hyes i)`, the satisfying set of
`taggedGadgetOfTuple F ℓ members` is `allYesSolSet F w`, an affine space of dimension `F.d`, and
`designatedRegion F j w` equals the tag-preimage of `K_j` in `allYesSolSet F w` for every `j`. -/
theorem lem_tagsets_all_yes_tuple (F : RegionFamily) {ℓ : ℕ}
    (members : Fin F.m → CircuitDesc) (hyes : ∀ i, members i ∈ YesAt ℓ) :
    let w : Fin F.m → BitString ℓ := fun i => normWitness (members i) (hyes i)
    (taggedGadgetOfTuple F ℓ members).solSet = allYesSolSet F w ∧
    IsAffineCircuitOfDim (taggedGadgetOfTuple F ℓ members) F.d ∧
    (∀ j : Fin F.m, designatedRegion F j w =
      (allYesSolSet F w).filter fun z =>
        BinaryAffine.bitVecAddEquivF2 F.d (tagProj z) ∈ F.regionFinset j) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro w
  have hsol : (taggedGadgetOfTuple F ℓ members).solSet = allYesSolSet F w := by
    ext z
    rw [CircuitDesc.mem_solSet, eval_taggedGadgetOfTuple_eq_true_iff]
    simp only [allYesSolSet, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · intro hall
      refine ⟨tagProj z, ?_⟩
      rw [allYesEmbed_apply]
      conv_rhs => rw [← assembleGadgetPoint_tagProj_blockProj z]
      congr 1
      funext k
      specialize hall k
      dsimp only [chiAllYes]
      set blk := F.blocksList[k.val]'(k.isLt)
      set tF2 := BinaryAffine.bitVecAddEquivF2 F.d (tagProj z)
      rcases hall with ⟨heq, h0⟩ | ⟨hne, hnorm⟩
      · rw [heq, sub_self, scaleWitness_zero, h0]
      · have hw_eq := (evalNormalized_eq_true_iff_of_mem_YesAt (hyes blk.1) (blockProj k z)).mp
          hnorm
        have hdiff_one : F.lam blk.1 blk.2 tF2 - F.beta blk.1 blk.2 = 1 := by
          generalize F.lam blk.1 blk.2 tF2 = a at hne ⊢
          generalize F.beta blk.1 blk.2 = b at hne ⊢
          fin_cases a <;> fin_cases b <;> first | exact absurd rfl hne | rfl
        rw [hdiff_one, scaleWitness_one]
        exact hw_eq.symm
    · rintro ⟨t, rfl⟩ k
      rw [allYesEmbed_apply, tagProj_assembleGadgetPoint, blockProj_assembleGadgetPoint]
      dsimp only [chiAllYes]
      set blk := F.blocksList[k.val]'(k.isLt)
      set tF2 := BinaryAffine.bitVecAddEquivF2 F.d t
      by_cases heq : F.lam blk.1 blk.2 tF2 = F.beta blk.1 blk.2
      · left
        exact ⟨heq, by rw [heq, sub_self, scaleWitness_zero]⟩
      · right
        have hdiff_one : F.lam blk.1 blk.2 tF2 - F.beta blk.1 blk.2 = 1 := by
          generalize F.lam blk.1 blk.2 tF2 = a at heq ⊢
          generalize F.beta blk.1 blk.2 = b at heq ⊢
          fin_cases a <;> fin_cases b <;> first | exact absurd rfl heq | rfl
        rw [hdiff_one, scaleWitness_one]
        exact ⟨heq, (evalNormalized_eq_true_iff_of_mem_YesAt (hyes blk.1) (w blk.1)).mpr rfl⟩
  refine ⟨hsol, ?_, fun j => ?_⟩
  · -- Image of `⊤` under the injective affine map `graphAffineMap`.
    let L := graphAffineMap F (fun _ => true) w
    have hLinj := graphAffineMap_injective F (fun _ => true) w
    have hlin_inj : Function.Injective L.linear := by
      intro u₁ u₂ hu
      have h0 : L (u₁ +ᵥ (0 : Fin F.d → ZMod 2)) = L (u₂ +ᵥ (0 : Fin F.d → ZMod 2)) := by
        rw [AffineMap.map_vadd, AffineMap.map_vadd, hu]
      simpa using hLinj h0
    refine ⟨(⊤ : AffineSubspace (ZMod 2) (Fin F.d → ZMod 2)).map L, ⟨L 0, ⟨0, trivial, rfl⟩⟩,
      ?_, ?_⟩
    · rw [AffineSubspace.map_direction, AffineSubspace.direction_top, Submodule.map_top]
      exact (LinearMap.finrank_range_of_inj hlin_inj).trans
        (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
    · ext v
      rw [Finset.mem_coe, CircuitDesc.mem_solSetF2, hsol, AffineSubspace.coe_map,
        AffineSubspace.top_coe, Set.image_univ, Set.mem_range]
      change (BinaryAffine.bitVecAddEquivF2 (F.d + F.totalBlocks * ℓ)).symm v ∈
        allYesSolSet F w ↔ ∃ tF2, L tF2 = v
      simp only [allYesSolSet, Finset.mem_map, Finset.mem_univ, allYesEmbed_apply, true_and]
      constructor
      · rintro ⟨t, ht⟩
        refine ⟨BinaryAffine.bitVecAddEquivF2 F.d t, ?_⟩
        rw [graphAffineMap_all_true_eq, (BinaryAffine.bitVecAddEquivF2 F.d).symm_apply_apply, ht,
          (BinaryAffine.bitVecAddEquivF2 _).apply_symm_apply]
      · rintro ⟨tF2, rfl⟩
        refine ⟨(BinaryAffine.bitVecAddEquivF2 F.d).symm tF2, ?_⟩
        rw [graphAffineMap_all_true_eq, (BinaryAffine.bitVecAddEquivF2 _).symm_apply_apply]
  · ext z
    simp only [designatedRegion, allYesSolSet, Finset.mem_filter, Finset.mem_map, Finset.mem_univ,
      designatedEmbed_apply, allYesEmbed_apply, true_and, RegionFamily.mem_regionFinset]
    constructor
    · rintro ⟨tF2, htF2, rfl⟩
      have hchi := chiDesignated_eq_chiAllYes_of_mem F j w
        (by simpa using htF2 :
          BinaryAffine.bitVecAddEquivF2 F.d ((BinaryAffine.bitVecAddEquivF2 F.d).symm tF2) ∈
            F.subspace j)
      refine ⟨⟨(BinaryAffine.bitVecAddEquivF2 F.d).symm tF2, by rw [hchi]⟩, ?_⟩
      simpa using htF2
    · rintro ⟨⟨t, rfl⟩, ht⟩
      rw [tagProj_assembleGadgetPoint] at ht
      refine ⟨BinaryAffine.bitVecAddEquivF2 F.d t, ht, ?_⟩
      rw [(BinaryAffine.bitVecAddEquivF2 F.d).symm_apply_apply,
        chiDesignated_eq_chiAllYes_of_mem F j w ht]

/-- **Lemma 3.4(b) (`lem:tagsets`)**: When `members j ∈ NoAt ℓ` and `members i ∈ YesAt ℓ` for every
`i ≠ j`, the satisfying set of `taggedGadgetOfTuple F ℓ members` is `designatedRegion F j w`, an
affine space of dimension `F.dim j` (independent of `w j`). -/
theorem lem_tagsets_one_no_tuple (F : RegionFamily) {ℓ : ℕ}
    (members : Fin F.m → CircuitDesc) (j : Fin F.m)
    (hno : members j ∈ NoAt ℓ) (hyes : ∀ i, i ≠ j → members i ∈ YesAt ℓ)
    (w : Fin F.m → BitString ℓ)
    (hw : ∀ i (hi : i ≠ j), w i = normWitness (members i) (hyes i hi)) :
    (taggedGadgetOfTuple F ℓ members).solSet = designatedRegion F j w ∧
    IsAffineCircuitOfDim (taggedGadgetOfTuple F ℓ members) (F.dim j) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsol : (taggedGadgetOfTuple F ℓ members).solSet = designatedRegion F j w := by
    ext z
    rw [CircuitDesc.mem_solSet, eval_taggedGadgetOfTuple_eq_true_iff]
    simp only [designatedRegion, Finset.mem_map, RegionFamily.mem_regionFinset]
    constructor
    · intro hall
      set tF2 := BinaryAffine.bitVecAddEquivF2 F.d (tagProj z)
      have ht_mem : tF2 ∈ F.subspace j := by
        rw [F.mem_subspace_iff j tF2]
        intro a
        have hmem_blk := F.mem_blocksList ⟨j, a⟩
        obtain ⟨k_nat, hk_lt, hk_eq⟩ := List.getElem_of_mem hmem_blk
        let k : Fin F.totalBlocks := ⟨k_nat, hk_lt⟩
        have hall_k := hall k
        rw [show F.blocksList[k.val]'(k.isLt) = ⟨j, a⟩ from hk_eq] at hall_k
        rcases hall_k with ⟨heq, -⟩ | ⟨-, hnorm⟩
        · exact heq
        · rw [evalNormalized_eq_false_of_mem_NoAt hno] at hnorm
          exact Bool.noConfusion hnorm
      refine ⟨tF2, ht_mem, ?_⟩
      rw [designatedEmbed_apply, (BinaryAffine.bitVecAddEquivF2 F.d).symm_apply_apply]
      conv_rhs => rw [← assembleGadgetPoint_tagProj_blockProj z]
      congr 1
      funext k
      specialize hall k
      dsimp only [chiDesignated]
      set blk := F.blocksList[k.val]'(k.isLt)
      by_cases hij : blk.1 = j
      · simp only [hij, ↓reduceIte]
        rcases hall with ⟨_, h0⟩ | ⟨_, hnorm⟩
        · exact h0.symm
        · rw [hij, evalNormalized_eq_false_of_mem_NoAt hno] at hnorm
          exact Bool.noConfusion hnorm
      · simp only [hij, ↓reduceIte]
        rcases hall with ⟨heq, h0⟩ | ⟨hne, hnorm⟩
        · rw [heq, sub_self, scaleWitness_zero, h0]
        · have hw_eq := (evalNormalized_eq_true_iff_of_mem_YesAt (hyes blk.1 hij)
            (blockProj k z)).mp hnorm
          have hdiff_one : F.lam blk.1 blk.2 tF2 - F.beta blk.1 blk.2 = 1 := by
            generalize F.lam blk.1 blk.2 tF2 = a at hne ⊢
            generalize F.beta blk.1 blk.2 = b at hne ⊢
            fin_cases a <;> fin_cases b <;> first | exact absurd rfl hne | rfl
          rw [hdiff_one, scaleWitness_one, hw blk.1 hij]
          exact hw_eq.symm
    · rintro ⟨tF2, htF2, rfl⟩ k
      set t := (BinaryAffine.bitVecAddEquivF2 F.d).symm tF2
      have ht_back : BinaryAffine.bitVecAddEquivF2 F.d t = tF2 :=
        (BinaryAffine.bitVecAddEquivF2 F.d).apply_symm_apply tF2
      rw [designatedEmbed_apply, tagProj_assembleGadgetPoint, blockProj_assembleGadgetPoint]
      dsimp only [chiDesignated]
      rw [ht_back]
      set blk := F.blocksList[k.val]'(k.isLt)
      by_cases hij : blk.1 = j
      · subst hij
        left
        exact ⟨(F.mem_subspace_iff blk.1 tF2).mp htF2 blk.2, by simp⟩
      · simp only [hij, ↓reduceIte]
        by_cases heq : F.lam blk.1 blk.2 tF2 = F.beta blk.1 blk.2
        · left
          exact ⟨heq, by rw [heq, sub_self, scaleWitness_zero]⟩
        · right
          have hdiff_one : F.lam blk.1 blk.2 tF2 - F.beta blk.1 blk.2 = 1 := by
            generalize F.lam blk.1 blk.2 tF2 = a at heq ⊢
            generalize F.beta blk.1 blk.2 = b at heq ⊢
            fin_cases a <;> fin_cases b <;> first | exact absurd rfl heq | rfl
          rw [hdiff_one, scaleWitness_one, hw blk.1 hij]
          exact ⟨heq, (evalNormalized_eq_true_iff_of_mem_YesAt (hyes blk.1 hij) _).mpr rfl⟩
  refine ⟨hsol, ?_⟩
  let L := graphAffineMap F (fun i => decide (i ≠ j)) w
  have hLinj := graphAffineMap_injective F (fun i => decide (i ≠ j)) w
  have hlin_inj : Function.Injective L.linear := by
    intro u₁ u₂ hu
    have h0 : L (u₁ +ᵥ (0 : Fin F.d → ZMod 2)) = L (u₂ +ᵥ (0 : Fin F.d → ZMod 2)) := by
      rw [AffineMap.map_vadd, AffineMap.map_vadd, hu]
    simpa using hLinj h0
  refine ⟨(F.subspace j).map L, (F.nonempty_subspace j).image L, ?_, ?_⟩
  · have hcomp_inj : Function.Injective (L.linear.comp (F.subspace j).direction.subtype) :=
      hlin_inj.comp Subtype.val_injective
    have hrange : ((F.subspace j).map L).direction =
        LinearMap.range (L.linear.comp (F.subspace j).direction.subtype) := by
      rw [AffineSubspace.map_direction]
      ext v
      simp
    rw [hrange]
    exact LinearMap.finrank_range_of_inj hcomp_inj
  · ext v
    rw [Finset.mem_coe, CircuitDesc.mem_solSetF2, hsol, AffineSubspace.coe_map, Set.mem_image]
    change (BinaryAffine.bitVecAddEquivF2 (F.d + F.totalBlocks * ℓ)).symm v ∈
      designatedRegion F j w ↔ ∃ x ∈ (F.subspace j : Set (Fin F.d → ZMod 2)), L x = v
    simp only [designatedRegion, Finset.mem_map, RegionFamily.mem_regionFinset,
      designatedEmbed_apply, SetLike.mem_coe]
    constructor
    · rintro ⟨tF2, htF2, hv⟩
      refine ⟨tF2, htF2, ?_⟩
      rw [graphAffineMap_designated_eq, hv,
        (BinaryAffine.bitVecAddEquivF2 _).apply_symm_apply]
    · rintro ⟨tF2, htF2, rfl⟩
      refine ⟨tF2, htF2, ?_⟩
      rw [graphAffineMap_designated_eq, (BinaryAffine.bitVecAddEquivF2 _).symm_apply_apply]

/-- **Lemma 3.4(a) (`lem:tagsets`, canonically ordered pool form)**: For any `Q ⊆ YesAt ℓ` of size
`F.m`, `taggedGadget F ℓ Q hcard` is an affine circuit of dimension `F.d` whose satisfying set is
`allYesSolSet F w`. -/
theorem lem_tagsets_all_yes (F : RegionFamily) {ℓ : ℕ} (Q : Finset CircuitDesc)
    (hcard : Q.card = F.m) (hQ : Q ⊆ YesAt ℓ) :
    let members : Fin F.m → CircuitDesc := fun i =>
      (Q.sort (· ≤ ·))[i.val]'(by rw [Finset.length_sort]; exact i.isLt.trans_eq hcard.symm)
    have hyes : ∀ i, members i ∈ YesAt ℓ := fun i =>
      hQ ((Finset.mem_sort _).mp (List.getElem_mem _))
    let w : Fin F.m → BitString ℓ := fun i => normWitness (members i) (hyes i)
    (taggedGadget F ℓ Q hcard).solSet = allYesSolSet F w ∧
    IsAffineCircuitOfDim (taggedGadget F ℓ Q hcard) F.d ∧
    (∀ j : Fin F.m, designatedRegion F j w =
      (allYesSolSet F w).filter fun z =>
        BinaryAffine.bitVecAddEquivF2 F.d (tagProj z) ∈ F.regionFinset j) :=
  lem_tagsets_all_yes_tuple F _ _

end Papers.arxiv_2609_29302
