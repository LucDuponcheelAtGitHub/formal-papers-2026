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

public import Papers.arxiv_2609_30817.CostOutput
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cost-Accounted Initial Code Scan and Fallback Solver (`arXiv:2609.30817v2`)

Cost-accounted pure-codeword search, fallback uncompletable word construction `a ^ (2 * k - 1)`,
maximum-length scan `maxLengthW`, and top-level decision-and-search branching `solveW` over
explicit codeword lists `List (List (Fin d))`, together with correctness (`solveW_correct`) and
polynomial register-work bounds (`solveW_polynomial`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_30817.CostInitial.symbolEqW`,
  `Papers.arxiv_2609_30817.CostInitial.symbolEqW_def`,
  `Papers.arxiv_2609_30817.CostInitial.symbolEqW_cost`
* `Papers.arxiv_2609_30817.CostInitial.pureW`,
  `Papers.arxiv_2609_30817.CostInitial.pureW_def`,
  `Papers.arxiv_2609_30817.CostInitial.pureW_value`,
  `Papers.arxiv_2609_30817.CostInitial.pureW_cost`
* `Papers.arxiv_2609_30817.CostInitial.lengthW`,
  `Papers.arxiv_2609_30817.CostInitial.lengthW_def`,
  `Papers.arxiv_2609_30817.CostInitial.lengthW_value`,
  `Papers.arxiv_2609_30817.CostInitial.lengthW_cost`
* `Papers.arxiv_2609_30817.CostInitial.scanPureW`,
  `Papers.arxiv_2609_30817.CostInitial.scanPureW_def`,
  `Papers.arxiv_2609_30817.CostInitial.scanPureW_some`,
  `Papers.arxiv_2609_30817.CostInitial.scanPureW_none`,
  `Papers.arxiv_2609_30817.CostInitial.scanBudget`,
  `Papers.arxiv_2609_30817.CostInitial.scanBudget_def`,
  `Papers.arxiv_2609_30817.CostInitial.scanPureW_cost`
* `Papers.arxiv_2609_30817.CostInitial.natSubW`,
  `Papers.arxiv_2609_30817.CostInitial.natSubW_def`,
  `Papers.arxiv_2609_30817.CostInitial.fallbackW`,
  `Papers.arxiv_2609_30817.CostInitial.fallbackW_def`,
  `Papers.arxiv_2609_30817.CostInitial.fallbackW_value`,
  `Papers.arxiv_2609_30817.CostInitial.fallbackBudget`,
  `Papers.arxiv_2609_30817.CostInitial.fallbackBudget_def`,
  `Papers.arxiv_2609_30817.CostInitial.fallbackW_cost`
* `Papers.arxiv_2609_30817.CostInitial.ResultSpec`,
  `Papers.arxiv_2609_30817.CostInitial.ResultSpec_def`,
  `Papers.arxiv_2609_30817.CostInitial.solveW`,
  `Papers.arxiv_2609_30817.CostInitial.solveW_def`,
  `Papers.arxiv_2609_30817.CostInitial.solveW_correct`,
  `Papers.arxiv_2609_30817.CostInitial.solveW_cost`,
  `Papers.arxiv_2609_30817.CostInitial.pure_scan_unique`,
  `Papers.arxiv_2609_30817.CostInitial.scanBudget_polynomial`,
  `Papers.arxiv_2609_30817.CostInitial.fallbackBudget_polynomial`,
  `Papers.arxiv_2609_30817.CostInitial.initialPolynomial`,
  `Papers.arxiv_2609_30817.CostInitial.initialPolynomial_def`,
  `Papers.arxiv_2609_30817.CostInitial.solveW_polynomial`
* `Papers.arxiv_2609_30817.CostInitial.maxW`,
  `Papers.arxiv_2609_30817.CostInitial.maxW_def`,
  `Papers.arxiv_2609_30817.CostInitial.maxW_value`,
  `Papers.arxiv_2609_30817.CostInitial.maxLengthW`,
  `Papers.arxiv_2609_30817.CostInitial.maxLengthW_def`,
  `Papers.arxiv_2609_30817.CostInitial.maxLengthW_value`,
  `Papers.arxiv_2609_30817.CostInitial.maxLengthW_value_le`,
  `Papers.arxiv_2609_30817.CostInitial.maxLengthW_cost`,
  `Papers.arxiv_2609_30817.CostInitial.maxLengthW_polynomial`,
  `Papers.arxiv_2609_30817.CostInitial.maxLengthW_positive`,
  `Papers.arxiv_2609_30817.CostInitial.alphabet_positive`

## Source correspondence

* `code-bounds-proof.tex` ( and the initial
  pure-power test and maximum-length scan in Section 3, `thm:algorithm`, and ).
* `anc/proof/Proof/CostInitial.lean`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30817

namespace CostInitial

open CostModel Target

/-- Compare two symbols in `Fin d`, charging `1 + Nat.size a.val + Nat.size b.val`. -/
def symbolEqW {d : ℕ} (a b : Fin d) : Work Bool :=
  ⟨decide (a = b), 1 + Nat.size a.val + Nat.size b.val⟩

/-- Definitional unfolding of `symbolEqW`. -/
theorem symbolEqW_def {d : ℕ} (a b : Fin d) :
    symbolEqW a b = ⟨decide (a = b), 1 + Nat.size a.val + Nat.size b.val⟩ := rfl

/-- Register-work bound for `symbolEqW a b`. -/
theorem symbolEqW_cost {d : ℕ} (a b : Fin d) :
    (symbolEqW a b).cost ≤ 1 + 2 * Nat.size d := by
  have ha := Nat.size_le_size a.isLt.le
  have hb := Nat.size_le_size b.isLt.le
  rw [symbolEqW_def]
  dsimp only
  omega

/-- Test whether a codeword is a pure power of `a`, exiting early on the first mismatch. -/
def pureW {d : ℕ} (a : Fin d) : List (Fin d) → Work Bool
  | [] => ⟨true, 1⟩
  | b :: bs =>
    let checked := symbolEqW a b
    if checked.value then
      let tail := pureW a bs
      ⟨tail.value, checked.cost + tail.cost + 1⟩
    else ⟨false, checked.cost + 1⟩

/-- Definitional unfolding of `pureW`. -/
theorem pureW_def {d : ℕ} (a : Fin d) (c : List (Fin d)) :
    pureW a c =
      match c with
      | [] => ⟨true, 1⟩
      | b :: bs =>
        let checked := symbolEqW a b
        if checked.value then
          let tail := pureW a bs
          ⟨tail.value, checked.cost + tail.cost + 1⟩
        else ⟨false, checked.cost + 1⟩ := by
  cases c <;> rfl

/-- `(pureW a c).value = true` holds if and only if `c` is a replicate power of `a`. -/
theorem pureW_value {d : ℕ} (a : Fin d) (c : List (Fin d)) :
    (pureW a c).value = true ↔ c = List.replicate c.length a := by
  induction c with
  | nil => simp [pureW]
  | cons b bs ih =>
    by_cases hab : a = b
    · subst b
      simpa [pureW, symbolEqW, List.replicate_succ] using ih
    · simp [pureW, symbolEqW, hab, List.replicate_succ, Ne.symm hab]

/-- Register-work bound for `pureW a c`. -/
theorem pureW_cost {d : ℕ} (a : Fin d) (c : List (Fin d)) :
    (pureW a c).cost ≤ c.length * (2 + 2 * Nat.size d) + 1 := by
  induction c with
  | nil => simp [pureW]
  | cons b bs ih =>
    have hc := symbolEqW_cost a b
    simp only [pureW, List.length_cons]
    split <;> dsimp only <;> nlinarith

/-- Compute the length of a word over `Fin d`, charging every increment via `natAdd`. -/
def lengthW {d : ℕ} : List (Fin d) → Work ℕ
  | [] => ⟨0, 1⟩
  | _ :: bs =>
    let tail := lengthW bs
    let next := natAdd tail.value 1
    ⟨next.value, tail.cost + next.cost + 1⟩

/-- Definitional unfolding of `lengthW`. -/
theorem lengthW_def {d : ℕ} (c : List (Fin d)) :
    lengthW c =
      match c with
      | [] => ⟨0, 1⟩
      | _ :: bs =>
        let tail := lengthW bs
        let next := natAdd tail.value 1
        ⟨next.value, tail.cost + next.cost + 1⟩ := by
  cases c <;> rfl

/-- Value computed by `lengthW c` equals `c.length`. -/
@[simp] theorem lengthW_value {d : ℕ} (c : List (Fin d)) : (lengthW c).value = c.length := by
  induction c with
  | nil => rfl
  | cons b bs ih => simp [lengthW, ih]

/-- Register-work bound for `lengthW c` when `c.length ≤ k`. -/
theorem lengthW_cost {d : ℕ} (c : List (Fin d)) (k : ℕ) (hc : c.length ≤ k) :
    (lengthW c).cost ≤ c.length * (3 + Nat.size k) + 1 := by
  induction c with
  | nil => simp [lengthW]
  | cons b bs ih =>
    have ht : bs.length ≤ k := by
      simpa only [List.length_cons] using Nat.le_trans (Nat.le_succ bs.length) hc
    have hh := ih ht
    have hs := Nat.size_le_size ht
    simp only [lengthW, lengthW_value, natAdd_cost, List.length_cons, Nat.size_one]
    nlinarith

/-- Scan the explicitly supplied codeword list `cs` for the first pure power of `a`, returning
its length when found. -/
def scanPureW {d : ℕ} (a : Fin d) : List (List (Fin d)) → Work (Option ℕ)
  | [] => ⟨none, 1⟩
  | c :: cs =>
    let checked := pureW a c
    if checked.value then
      let length := lengthW c
      ⟨some length.value, checked.cost + length.cost + 1⟩
    else
      let tail := scanPureW a cs
      ⟨tail.value, checked.cost + tail.cost + 1⟩

/-- Definitional unfolding of `scanPureW`. -/
theorem scanPureW_def {d : ℕ} (a : Fin d) (cs : List (List (Fin d))) :
    scanPureW a cs =
      match cs with
      | [] => ⟨none, 1⟩
      | c :: cs =>
        let checked := pureW a c
        if checked.value then
          let length := lengthW c
          ⟨some length.value, checked.cost + length.cost + 1⟩
        else
          let tail := scanPureW a cs
          ⟨tail.value, checked.cost + tail.cost + 1⟩ := by
  cases cs <;> rfl

/-- When `scanPureW a cs` returns `some r`, `List.replicate r a` belongs to `cs`. -/
theorem scanPureW_some {d : ℕ} (a : Fin d) (cs : List (List (Fin d))) (r : ℕ)
    (h : (scanPureW a cs).value = some r) : List.replicate r a ∈ cs := by
  induction cs with
  | nil => simp [scanPureW] at h
  | cons c cs ih =>
    simp only [scanPureW] at h
    split at h
    next hc =>
      have hr : c.length = r := by simpa using h
      have hp := (pureW_value a c).mp hc
      rw [hr] at hp
      exact List.mem_cons.mpr (Or.inl hp.symm)
    next hc => exact List.mem_cons_of_mem c (ih h)

/-- When `scanPureW a cs` returns `none`, no power of `a` belongs to `cs`. -/
theorem scanPureW_none {d : ℕ} (a : Fin d) (cs : List (List (Fin d)))
    (h : (scanPureW a cs).value = none) :
    ∀ r, List.replicate r a ∉ cs := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [scanPureW] at h
    split at h
    next hc => contradiction
    next hc =>
      intro r hr
      rcases List.mem_cons.mp hr with he | hm
      · have hp : c = List.replicate c.length a := by
          subst c
          simp
        exact hc ((pureW_value a c).mpr hp)
      · exact ih h r hm

/-- Register-work budget for `scanPureW` on `q` codewords of length at most `k`. -/
def scanBudget (d k q : ℕ) : ℕ :=
  q * (k * (2 + 2 * Nat.size d) + 1 + (k * (3 + Nat.size k) + 1) + 1) + 1

/-- Definitional unfolding of `scanBudget`. -/
theorem scanBudget_def (d k q : ℕ) :
    scanBudget d k q =
      q * (k * (2 + 2 * Nat.size d) + 1 + (k * (3 + Nat.size k) + 1) + 1) + 1 := rfl

/-- Register-work bound for `scanPureW a cs`. -/
theorem scanPureW_cost {d : ℕ} (a : Fin d) (cs : List (List (Fin d))) (k : ℕ)
    (hbound : ∀ c ∈ cs, c.length ≤ k) :
    (scanPureW a cs).cost ≤ scanBudget d k cs.length := by
  induction cs with
  | nil => simp [scanPureW, scanBudget_def]
  | cons c cs ih =>
    have hl := hbound c List.mem_cons_self
    have hp := pureW_cost a c
    have hn := lengthW_cost c k hl
    have ht := ih (fun b hb ↦ hbound b (List.mem_cons_of_mem c hb))
    have hp' : (pureW a c).cost ≤ k * (2 + 2 * Nat.size d) + 1 :=
      hp.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hl) 1)
    rw [scanBudget_def] at ht ⊢
    simp only [scanPureW, List.length_cons]
    split <;> dsimp only <;> nlinarith

/-- Truncated natural subtraction `a - b`, charging operand bit sizes. -/
def natSubW (a b : ℕ) : Work ℕ := ⟨a - b, 1 + Nat.size a + Nat.size b⟩

/-- Definitional unfolding of `natSubW`. -/
theorem natSubW_def (a b : ℕ) :
    natSubW a b = ⟨a - b, 1 + Nat.size a + Nat.size b⟩ := rfl

/-- Construct the fallback uncompletable word `a ^ (2 * k - 1)`, charging arithmetic and output
writing. -/
def fallbackW {d : ℕ} (a : Fin d) (k : ℕ) : Work (List (Fin d)) :=
  let twice := natMul 2 k
  let count := natSubW twice.value 1
  let word := CostOutput.replicateW a count.value
  ⟨word.value, twice.cost + count.cost + word.cost⟩

/-- Definitional unfolding of `fallbackW`. -/
theorem fallbackW_def {d : ℕ} (a : Fin d) (k : ℕ) :
    fallbackW a k =
      let twice := natMul 2 k
      let count := natSubW twice.value 1
      let word := CostOutput.replicateW a count.value
      ⟨word.value, twice.cost + count.cost + word.cost⟩ := rfl

/-- Value returned by `fallbackW a k` equals `List.replicate (2 * k - 1) a`. -/
@[simp] theorem fallbackW_value {d : ℕ} (a : Fin d) (k : ℕ) :
    (fallbackW a k).value = List.replicate (2 * k - 1) a := by
  simp [fallbackW_def, natSubW_def]

/-- Exact register-work budget for `fallbackW a k`. -/
def fallbackBudget (k : ℕ) : ℕ :=
  (1 + Nat.size 2) * (1 + Nat.size k) +
    (1 + Nat.size (2 * k) + Nat.size 1) + (2 * k - 1 + 1)

/-- Definitional unfolding of `fallbackBudget`. -/
theorem fallbackBudget_def (k : ℕ) :
    fallbackBudget k =
      (1 + Nat.size 2) * (1 + Nat.size k) +
        (1 + Nat.size (2 * k) + Nat.size 1) + (2 * k - 1 + 1) := rfl

/-- Exact register work charged by `fallbackW a k`. -/
@[simp] theorem fallbackW_cost {d : ℕ} (a : Fin d) (k : ℕ) :
    (fallbackW a k).cost = fallbackBudget k := by
  simp [fallbackW_def, fallbackBudget_def, natSubW_def, natMul_cost, natMul_value]

/-- Decision-and-search correctness specification for `cs` with length bound `k`. -/
def ResultSpec {d : ℕ} (cs : List (List (Fin d))) (k : ℕ) : Option (List (Fin d)) → Prop
  | none => ∀ w, Completable cs.toFinset w
  | some w => w.length ≤ 4 * k ^ 2 - 3 * k ∧ ¬ Completable cs.toFinset w

/-- Definitional unfolding of `ResultSpec`. -/
theorem ResultSpec_def {d : ℕ} (cs : List (List (Fin d))) (k : ℕ)
    (res : Option (List (Fin d))) :
    ResultSpec cs k res =
      match res with
      | none => ∀ w, Completable cs.toFinset w
      | some w => w.length ≤ 4 * k ^ 2 - 3 * k ∧ ¬ Completable cs.toFinset w := by
  cases res <;> rfl

/-- Initial pure-power branch: scans `cs` for a pure power of `a`, returning fallback
`a ^ (2 * k - 1)` if absent or delegating to `cycle` if present. -/
def solveW {d : ℕ} (a : Fin d) (cs : List (List (Fin d))) (k : ℕ)
    (hpos : ∀ c ∈ cs, 0 < c.length)
    (cycle : (r : ℕ) → 0 < r → List.replicate r a ∈ cs.toFinset →
      Work (Option (List (Fin d)))) : Work (Option (List (Fin d))) :=
  let scanned := scanPureW a cs
  match hs : scanned.value with
  | none =>
    let fallback := fallbackW a k
    ⟨some fallback.value, scanned.cost + fallback.cost + 1⟩
  | some r =>
    have hr : 0 < r := by
      have hp := hpos _ (scanPureW_some a cs r hs)
      simpa using hp
    have hm : List.replicate r a ∈ cs.toFinset :=
      List.mem_toFinset.mpr (scanPureW_some a cs r hs)
    let result := cycle r hr hm
    ⟨result.value, scanned.cost + result.cost + 1⟩

/-- Definitional unfolding of `solveW`. -/
theorem solveW_def {d : ℕ} (a : Fin d) (cs : List (List (Fin d))) (k : ℕ)
    (hpos : ∀ c ∈ cs, 0 < c.length)
    (cycle : (r : ℕ) → 0 < r → List.replicate r a ∈ cs.toFinset →
      Work (Option (List (Fin d)))) :
    solveW a cs k hpos cycle =
      let scanned := scanPureW a cs
      match hs : scanned.value with
      | none =>
        let fallback := fallbackW a k
        ⟨some fallback.value, scanned.cost + fallback.cost + 1⟩
      | some r =>
        have hr : 0 < r := by
          have hp := hpos _ (scanPureW_some a cs r hs)
          simpa using hp
        have hm : List.replicate r a ∈ cs.toFinset :=
          List.mem_toFinset.mpr (scanPureW_some a cs r hs)
        let result := cycle r hr hm
        ⟨result.value, scanned.cost + result.cost + 1⟩ := rfl

/-- Correctness of `solveW` whenever the cycle-branch callback satisfies `ResultSpec`. -/
theorem solveW_correct {d : ℕ} (a : Fin d) (cs : List (List (Fin d))) (k : ℕ) (hk : 1 ≤ k)
    (hpos : ∀ c ∈ cs, 0 < c.length) (hbound : ∀ c ∈ cs, c.length ≤ k)
    (cycle : (r : ℕ) → 0 < r → List.replicate r a ∈ cs.toFinset →
      Work (Option (List (Fin d))))
    (hcycle : ∀ r hr hm, ResultSpec cs k (cycle r hr hm).value) :
    ResultSpec cs k (solveW a cs k hpos cycle).value := by
  rw [solveW_def]
  dsimp only
  split
  · rename_i hs
    rw [ResultSpec_def]
    dsimp only
    rw [fallbackW_value]
    constructor
    · simp only [List.length_replicate]
      have hh := universal_length_bound k 1 hk hk
      have hb : 2 * k - 1 + 2 * (k - 1) ≤ 4 * k ^ 2 - 3 * k := by simpa using hh
      omega
    · apply CodeAutomaton.missing_pure_power cs.toFinset a k hk
      · intro c hc
        exact List.length_pos_iff.mp (hpos c (List.mem_toFinset.mp hc))
      · intro c hc
        exact hbound c (List.mem_toFinset.mp hc)
      · intro r _ hr
        exact scanPureW_none a cs hs r (List.mem_toFinset.mp hr)
  · exact hcycle _ _ _

/-- Register-work bound for `solveW` parameterized by a uniform cycle-branch bound `B`. -/
theorem solveW_cost {d : ℕ} (a : Fin d) (cs : List (List (Fin d))) (k : ℕ)
    (hpos : ∀ c ∈ cs, 0 < c.length) (hbound : ∀ c ∈ cs, c.length ≤ k)
    (cycle : (r : ℕ) → 0 < r → List.replicate r a ∈ cs.toFinset →
      Work (Option (List (Fin d)))) (B : ℕ)
    (hcycle : ∀ r hr hm, (cycle r hr hm).cost ≤ B) :
    (solveW a cs k hpos cycle).cost ≤
      scanBudget d k cs.length + fallbackBudget k + B + 1 := by
  have hscan := scanPureW_cost a cs k hbound
  rw [solveW_def]
  dsimp only
  split
  · dsimp only
    rw [fallbackW_cost]
    omega
  · rename_i r hs
    dsimp only
    have hm : List.replicate r a ∈ cs.toFinset :=
      List.mem_toFinset.mpr (scanPureW_some a cs r hs)
    have hr : 0 < r := by simpa using hpos _ (scanPureW_some a cs r hs)
    have hc := hcycle r hr hm
    omega

/-- In a uniquely decipherable code, any pure power found by `scanPureW` is the unique pure
codeword over `a`. -/
theorem pure_scan_unique {d : ℕ} (a : Fin d) (cs : List (List (Fin d)))
    (hcode : IsCode cs.toFinset) (r : ℕ)
    (hr : (scanPureW a cs).value = some r) (s : ℕ)
    (hs : List.replicate s a ∈ cs) : r = s :=
  CodeAutomaton.pure_codeword_unique cs.toFinset hcode a r s
    (List.mem_toFinset.mpr (scanPureW_some a cs r hr)) (List.mem_toFinset.mpr hs)

/-- Polynomial upper bound on `scanBudget d k q` when `k ≤ L` and `q ≤ L`. -/
theorem scanBudget_polynomial (d k q L : ℕ) (hk : k ≤ L) (hq : q ≤ L) :
    scanBudget d k q ≤ L * (L * (2 + 2 * d) + L * (3 + L) + 3) + 1 := by
  have hdsize : Nat.size d ≤ d := size_le_self d
  have hksize : Nat.size k ≤ L := (size_le_self k).trans hk
  rw [scanBudget_def]
  calc
    q * (k * (2 + 2 * Nat.size d) + 1 + (k * (3 + Nat.size k) + 1) + 1) + 1 ≤
        L * (L * (2 + 2 * d) + 1 + (L * (3 + L) + 1) + 1) + 1 := by gcongr
    _ = _ := by ring

/-- Linear upper bound on `fallbackBudget k`. -/
theorem fallbackBudget_polynomial (k : ℕ) : fallbackBudget k ≤ 7 * k + 6 := by
  have hk : Nat.size k ≤ k := size_le_self k
  have htwice : Nat.size (2 * k) ≤ 2 * k := size_le_self (2 * k)
  have htwo : Nat.size 2 = 2 := by simpa using (@Nat.size_pow 1)
  simp only [fallbackBudget_def, htwo, Nat.size_one]
  omega

/-- Polynomial register-work overhead for the initial pure-power scan and fallback branch. -/
def initialPolynomial (L d : ℕ) : ℕ :=
  L * (L * (2 + 2 * d) + L * (3 + L) + 3) + 7 * L + 8

/-- Definitional unfolding of `initialPolynomial`. -/
theorem initialPolynomial_def (L d : ℕ) :
    initialPolynomial L d = L * (L * (2 + 2 * d) + L * (3 + L) + 3) + 7 * L + 8 := rfl

/-- Polynomial register-work bound for `solveW`. -/
theorem solveW_polynomial {d : ℕ} (a : Fin d) (cs : List (List (Fin d))) (k L : ℕ)
    (hk : k ≤ L) (hq : cs.length ≤ L)
    (hpos : ∀ c ∈ cs, 0 < c.length) (hbound : ∀ c ∈ cs, c.length ≤ k)
    (cycle : (r : ℕ) → 0 < r → List.replicate r a ∈ cs.toFinset →
      Work (Option (List (Fin d)))) (B : ℕ)
    (hcycle : ∀ r hr hm, (cycle r hr hm).cost ≤ B) :
    (solveW a cs k hpos cycle).cost ≤ initialPolynomial L d + B := by
  have hrun := solveW_cost a cs k hpos hbound cycle B hcycle
  have hscan := scanBudget_polynomial d k cs.length L hk hq
  have hfallback := fallbackBudget_polynomial k
  rw [initialPolynomial_def]
  omega

/-- Charged binary maximum of two natural numbers using `natLt`. -/
def maxW (a b : ℕ) : Work ℕ :=
  let compared := natLt a b
  ⟨if compared.value then b else a, compared.cost + 1⟩

/-- Definitional unfolding of `maxW`. -/
theorem maxW_def (a b : ℕ) :
    maxW a b =
      let compared := natLt a b
      ⟨if compared.value then b else a, compared.cost + 1⟩ := rfl

/-- Value returned by `maxW a b` equals `max a b`. -/
@[simp] theorem maxW_value (a b : ℕ) : (maxW a b).value = max a b := by
  by_cases h : a < b
  · simp [maxW_def, natLt_value, h, max_eq_right h.le]
  · simp [maxW_def, natLt_value, h, max_eq_left (Nat.le_of_not_gt h)]

/-- Compute the maximum codeword length directly from the input list `cs`. -/
def maxLengthW {d : ℕ} : List (List (Fin d)) → Work ℕ
  | [] => ⟨0, 1⟩
  | c :: cs =>
    let length := lengthW c
    let tail := maxLengthW cs
    let largest := maxW length.value tail.value
    ⟨largest.value, length.cost + tail.cost + largest.cost + 1⟩

/-- Definitional unfolding of `maxLengthW`. -/
theorem maxLengthW_def {d : ℕ} (cs : List (List (Fin d))) :
    maxLengthW cs =
      match cs with
      | [] => ⟨0, 1⟩
      | c :: cs =>
        let length := lengthW c
        let tail := maxLengthW cs
        let largest := maxW length.value tail.value
        ⟨largest.value, length.cost + tail.cost + largest.cost + 1⟩ := by
  cases cs <;> rfl

/-- Value returned by `maxLengthW cs` equals `cs.toFinset.sup List.length`. -/
@[simp] theorem maxLengthW_value {d : ℕ} (cs : List (List (Fin d))) :
    (maxLengthW cs).value = cs.toFinset.sup List.length := by
  induction cs with
  | nil => simp [maxLengthW]
  | cons c cs ih => simp [maxLengthW, ih, Finset.sup_insert]

/-- When all words in `cs` have length at most `k`, `(maxLengthW cs).value ≤ k`. -/
theorem maxLengthW_value_le {d : ℕ} (cs : List (List (Fin d))) (k : ℕ)
    (hbound : ∀ c ∈ cs, c.length ≤ k) : (maxLengthW cs).value ≤ k := by
  rw [maxLengthW_value]
  exact Finset.sup_le (fun c hc ↦ hbound c (List.mem_toFinset.mp hc))

/-- Register-work bound for `maxLengthW cs` when all words have length at most `k`. -/
theorem maxLengthW_cost {d : ℕ} (cs : List (List (Fin d))) (k : ℕ)
    (hbound : ∀ c ∈ cs, c.length ≤ k) :
    (maxLengthW cs).cost ≤
      cs.length * (k * (3 + Nat.size k) + 2 * Nat.size k + 4) + 1 := by
  induction cs with
  | nil => simp [maxLengthW]
  | cons c cs ih =>
    have hc := hbound c List.mem_cons_self
    have hcs : ∀ b ∈ cs, b.length ≤ k :=
      fun b hb ↦ hbound b (List.mem_cons_of_mem c hb)
    have ht := ih hcs
    have htv := maxLengthW_value_le cs k hcs
    have hl := lengthW_cost c k hc
    have hl' : (lengthW c).cost ≤ k * (3 + Nat.size k) + 1 :=
      hl.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hc) 1)
    have hs₁ := Nat.size_le_size hc
    have hs₂ := Nat.size_le_size htv
    simp only [maxLengthW, maxW_def, natLt_cost, lengthW_value, List.length_cons]
    nlinarith

/-- Polynomial register-work bound for `maxLengthW cs`. -/
theorem maxLengthW_polynomial {d : ℕ} (cs : List (List (Fin d))) (k L : ℕ)
    (hk : k ≤ L) (hq : cs.length ≤ L) (hbound : ∀ c ∈ cs, c.length ≤ k) :
    (maxLengthW cs).cost ≤ L * (L * (3 + L) + 2 * L + 4) + 1 := by
  have hs : Nat.size k ≤ L := (size_le_self k).trans hk
  exact (maxLengthW_cost cs k hbound).trans (by gcongr)

/-- A nonempty list of nonempty codewords has positive `(maxLengthW cs).value`. -/
theorem maxLengthW_positive {d : ℕ} (cs : List (List (Fin d))) (hne : cs ≠ [])
    (hpos : ∀ c ∈ cs, 0 < c.length) : 0 < (maxLengthW cs).value := by
  obtain ⟨c, tail, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hp := hpos c List.mem_cons_self
  rw [maxLengthW_value]
  exact hp.trans_le (Finset.le_sup (List.mem_toFinset.mpr List.mem_cons_self))

/-- A nonempty codeword list containing only positive-length words guarantees a nonempty ambient
alphabet `0 < d`. -/
theorem alphabet_positive {d : ℕ} (cs : List (List (Fin d))) (hne : cs ≠ [])
    (hpos : ∀ c ∈ cs, 0 < c.length) : 0 < d := by
  obtain ⟨c, tail, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hc : c ≠ [] := List.length_pos_iff.mp (hpos c List.mem_cons_self)
  obtain ⟨a, rest, rfl⟩ := List.exists_cons_of_ne_nil hc
  exact (Nat.zero_le a.val).trans_lt a.isLt

end CostInitial

end Papers.arxiv_2609_30817
