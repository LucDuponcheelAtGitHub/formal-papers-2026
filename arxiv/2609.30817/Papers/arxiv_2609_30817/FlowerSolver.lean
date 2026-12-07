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

public import Papers.arxiv_2609_30817.FlowerCompression
public import Papers.arxiv_2609_30817.ExecutableSolver
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Executable Solver on the Literal Flower Automaton (`arXiv:2609.30817v2`)

Total, proof-carrying decision-and-witness solver `FlowerAutomaton.solve` directly on the literal
flower automaton, equipping `FlowerAutomaton.State C` with a lexicographic linear order
`stateLinearOrder` and caching the flower transition, compression, and compressed matrices,
verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_30817.FlowerAutomaton.stateKey`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.stateKey_def`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.stateKey_injective`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.stateLinearOrder`
* `Papers.arxiv_2609_30817.FlowerAutomaton.wordMatrix_ordered`
* `Papers.arxiv_2609_30817.FlowerAutomaton.cachedLeft`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.cachedLeft_def`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.cachedLeft_eq`
* `Papers.arxiv_2609_30817.FlowerAutomaton.cachedRight`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.cachedRight_def`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.cachedRight_eq`
* `Papers.arxiv_2609_30817.FlowerAutomaton.cachedRow`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.cachedRow_def`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.cachedRow_eq`
* `Papers.arxiv_2609_30817.FlowerAutomaton.cachedColumn`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.cachedColumn_def`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.cachedColumn_eq`
* `Papers.arxiv_2609_30817.FlowerAutomaton.cachedCompressed`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.cachedCompressed_def`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.cachedCompressed_eq`
* `Papers.arxiv_2609_30817.FlowerAutomaton.certifiedCycle`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.certifiedCycle_def`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.certifiedCycle_val`
* `Papers.arxiv_2609_30817.FlowerAutomaton.complete_of_no_deficient_length`
* `Papers.arxiv_2609_30817.FlowerAutomaton.CertifiedResult`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.CertifiedResult_def`
* `Papers.arxiv_2609_30817.FlowerAutomaton.solveCycle`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.solveCycle_def`
* `Papers.arxiv_2609_30817.FlowerAutomaton.solve`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.solve_def`
* `Papers.arxiv_2609_30817.FlowerAutomaton.resultWord`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.resultWord_def`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.resultWord_inl`,
  `Papers.arxiv_2609_30817.FlowerAutomaton.resultWord_inr`
* `Papers.arxiv_2609_30817.FlowerAutomaton.solve_correct`

## Source correspondence

* `code-bounds-proof.tex` (,
  , , and ).
* `anc/proof/Proof/FlowerSolver.lean`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30817

namespace FlowerAutomaton

open scoped BigOperators
open Target

section StateOrder

/-- Lexicographic key embedding literal flower states into `List α ×ₗ ℕ`. -/
def stateKey {α : Type*} (C : Finset (List α)) : State C → List α ×ₗ ℕ
  | none => toLex ([], 0)
  | some ⟨c, j⟩ => toLex (c.val, j.val + 1)

/-- Definitional unfolding of `stateKey`. -/
theorem stateKey_def {α : Type*} (C : Finset (List α)) (s : State C) :
    stateKey C s =
      match s with
      | none => toLex ([], 0)
      | some ⟨c, j⟩ => toLex (c.val, j.val + 1) := by
  cases s <;> rfl

/-- `stateKey C` is injective on `State C`. -/
theorem stateKey_injective {α : Type*} (C : Finset (List α)) :
    Function.Injective (stateKey C) := by
  intro s t h
  cases s with
  | none =>
    cases t with
    | none => rfl
    | some t =>
      rw [stateKey_def, stateKey_def] at h
      have h0 := congrArg (fun x => (ofLex x).2) h
      simp at h0
  | some s =>
    cases t with
    | none =>
      rw [stateKey_def, stateKey_def] at h
      have h0 := congrArg (fun x => (ofLex x).2) h
      simp at h0
    | some t =>
      obtain ⟨c, i⟩ := s
      obtain ⟨d, j⟩ := t
      rw [stateKey_def, stateKey_def] at h
      change (c.val, i.val + 1) = (d.val, j.val + 1) at h
      simp only [Prod.mk.injEq, Nat.add_left_inj] at h
      have hcd : c = d := Subtype.ext h.1
      subst d
      have hij : i = j := Fin.ext h.2
      subst j
      rfl

/-- Canonical linear order on literal flower states induced by `stateKey`. -/
scoped instance stateLinearOrder {α : Type*} [LinearOrder α] (C : Finset (List α)) :
    LinearOrder (State C) :=
  LinearOrder.lift' (stateKey C) (stateKey_injective C)

end StateOrder

section CachedFlower

variable {α : Type*} [LinearOrder α]

/-- `PrefixExtraction.wordMatrix` induced by `letterTransition C` agrees with `transition C`
under the `DecidableEq (State C)` instance in scope. -/
theorem wordMatrix_ordered (C : Finset (List α)) (w : List α) :
    PrefixExtraction.wordMatrix (letterTransition C) w = transition C w := by
  convert wordMatrix_letterTransition C w using 1

/-- Cached left compression matrix on the literal flower automaton. -/
def cachedLeft (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) : Matrix (State C) (Fin (r + 1)) ℕ :=
  let L := CodeAutomaton.cachedLeft C a k r hpow
  cacheMatrix (Matrix.of (fun s i => L (projection C s) i))

/-- Definitional unfolding of `cachedLeft`. -/
theorem cachedLeft_def (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) :
    cachedLeft C a k r hpow =
      let L := CodeAutomaton.cachedLeft C a k r hpow
      cacheMatrix (Matrix.of (fun s i => L (projection C s) i)) := rfl

/-- Cached right compression matrix on the literal flower automaton. -/
def cachedRight (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) : Matrix (Fin (r + 1)) (State C) ℕ :=
  let E := PrefixExtraction.cachedWordMatrix (letterTransition C)
    (List.replicate (CodeAutomaton.longPowerLength k r) a)
  cacheMatrix (Matrix.of (fun i s => E (cycleState C a r hpow i) s))

/-- Definitional unfolding of `cachedRight`. -/
theorem cachedRight_def (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) :
    cachedRight C a k r hpow =
      let E := PrefixExtraction.cachedWordMatrix (letterTransition C)
        (List.replicate (CodeAutomaton.longPowerLength k r) a)
      cacheMatrix (Matrix.of (fun i s => E (cycleState C a r hpow i) s)) := rfl

/-- `cachedLeft` agrees extensionally with `cycleLeft`. -/
@[simp] theorem cachedLeft_eq (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) :
    cachedLeft C a k r hpow = cycleLeft C a k r hpow := by
  simp only [cachedLeft_def, cacheMatrix_eq, CodeAutomaton.cachedLeft_eq, cycleLeft_def]
  rfl

/-- `cachedRight` agrees extensionally with `cycleRight`. -/
@[simp] theorem cachedRight_eq (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) :
    cachedRight C a k r hpow = cycleRight C a k r hpow := by
  simp only [cachedRight_def, cacheMatrix_eq, PrefixExtraction.cachedWordMatrix_correct,
    wordMatrix_ordered, cycleRight_def]
  rfl

/-- Cached initial row weight vector on literal flower states. -/
def cachedRow (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) : State C → ℕ :=
  let H := cachedRight C a k r hpow
  cache (fun s => ∑ i, H i s)

/-- Definitional unfolding of `cachedRow`. -/
theorem cachedRow_def (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) :
    cachedRow C a k r hpow =
      let H := cachedRight C a k r hpow
      cache (fun s => ∑ i, H i s) := rfl

/-- Cached terminal column weight vector on literal flower states. -/
def cachedColumn (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) : State C → ℕ :=
  let L := cachedLeft C a k r hpow
  cache (fun s => ∑ i, L s i)

/-- Definitional unfolding of `cachedColumn`. -/
theorem cachedColumn_def (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) :
    cachedColumn C a k r hpow =
      let L := cachedLeft C a k r hpow
      cache (fun s => ∑ i, L s i) := rfl

/-- `cachedRow` agrees extensionally with `compressedRow`. -/
@[simp] theorem cachedRow_eq (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) :
    cachedRow C a k r hpow = compressedRow C a k r hpow := by
  rw [cachedRow_def]
  dsimp only
  rw [cache_eq, cachedRight_eq, compressedRow_def]

/-- `cachedColumn` agrees extensionally with `compressedColumn`. -/
@[simp] theorem cachedColumn_eq (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) :
    cachedColumn C a k r hpow = compressedColumn C a k r hpow := by
  rw [cachedColumn_def]
  dsimp only
  rw [cache_eq, cachedLeft_eq, compressedColumn_def]

/-- Cached cycle-compressed transition matrix on the literal flower automaton. -/
def cachedCompressed (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) (w : List α) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℕ :=
  let H := cachedRight C a k r hpow
  let L := cachedLeft C a k r hpow
  let B := PrefixExtraction.cachedWordMatrix (letterTransition C) w
  let HB := cacheMatrix (H * B)
  cacheMatrix (HB * L)

/-- Definitional unfolding of `cachedCompressed`. -/
theorem cachedCompressed_def (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) (w : List α) :
    cachedCompressed C a k r hpow w =
      let H := cachedRight C a k r hpow
      let L := cachedLeft C a k r hpow
      let B := PrefixExtraction.cachedWordMatrix (letterTransition C) w
      let HB := cacheMatrix (H * B)
      cacheMatrix (HB * L) := rfl

/-- `cachedCompressed` agrees extensionally with `compressed`. -/
@[simp] theorem cachedCompressed_eq (C : Finset (List α)) (a : α) (k r : ℕ)
    (hpow : List.replicate (r + 1) a ∈ C) (w : List α) :
    cachedCompressed C a k r hpow w = compressed C a k r hpow w := by
  rw [cachedCompressed_def]
  dsimp only
  rw [cacheMatrix_eq, cacheMatrix_eq, cachedRight_eq, cachedLeft_eq,
    PrefixExtraction.cachedWordMatrix_correct, wordMatrix_ordered, compressed_def]

end CachedFlower

section ResultType

/-- Proof-carrying literal flower solver output: either a completeness proof or a certified word
satisfying the quadratic length bound whose flower transition matrix vanishes. -/
def CertifiedResult {α : Type*} [DecidableEq α] (C : Finset (List α)) (k : ℕ) : Type _ :=
  Sum (PLift (∀ w, Completable C w))
    {w : List α // w.length ≤ 4 * k ^ 2 - 3 * k ∧ transition C w = 0}

/-- Definitional unfolding of `CertifiedResult`. -/
theorem CertifiedResult_def {α : Type*} [DecidableEq α] (C : Finset (List α)) (k : ℕ) :
    CertifiedResult C k =
      Sum (PLift (∀ w, Completable C w))
        {w : List α // w.length ≤ 4 * k ^ 2 - 3 * k ∧ transition C w = 0} := rfl

/-- Extract the optional witness word from a literal flower `CertifiedResult`. -/
def resultWord {α : Type*} [DecidableEq α] {C : Finset (List α)} {k : ℕ} :
    CertifiedResult C k → Option (List α)
  | .inl _ => none
  | .inr w => some w.val

/-- Definitional unfolding of `resultWord`. -/
theorem resultWord_def {α : Type*} [DecidableEq α] {C : Finset (List α)} {k : ℕ}
    (r : CertifiedResult C k) :
    resultWord r =
      match r with
      | .inl _ => none
      | .inr w => some w.val := by
  cases r <;> rfl

/-- `resultWord` returns `none` on a completeness certificate. -/
@[simp] theorem resultWord_inl {α : Type*} [DecidableEq α] {C : Finset (List α)} {k : ℕ}
    (h : PLift (∀ w, Completable C w)) :
    resultWord (C := C) (k := k) (.inl h) = none := rfl

/-- `resultWord` returns `some w.val` on a zero-matrix witness certificate. -/
@[simp] theorem resultWord_inr {α : Type*} [DecidableEq α] {C : Finset (List α)} {k : ℕ}
    (w : {w : List α // w.length ≤ 4 * k ^ 2 - 3 * k ∧ transition C w = 0}) :
    resultWord (C := C) (k := k) (.inr w) = some w.val := rfl

end ResultType

section CompletenessScan

/-- If the bounded scalar scan on the literal flower automaton finds no deficient length below
`2 * k`, then `C` is factor-complete. -/
theorem complete_of_no_deficient_length {α : Type*} [DecidableEq α] [Fintype α]
    (C : Finset (List α)) (hcode : IsCode C)
    (a : α) (k r : ℕ) (hk : 1 ≤ k) (hpow : List.replicate (r + 1) a ∈ C)
    (hpos : ∀ c ∈ C, c ≠ []) (hbound : ∀ c ∈ C, c.length ≤ k)
    (hscan : ∀ n < 2 * k, (r + 1) * Fintype.card α ^ n ≤
      PrefixExtraction.scalar (compressedRow C a k r hpow)
        (PrefixExtraction.future (letterTransition C) (compressedColumn C a k r hpow) n)) :
    ∀ w, Completable C w := by
  intro w
  by_contra hn
  obtain ⟨v, hv, hm⟩ := short_deficient_word C hcode a k r hk hpow hpos hbound ⟨w, hn⟩
  rw [compressed_mass_eq_scalar] at hm
  have ha := PrefixExtraction.aggregate_lt_of_deficient (letterTransition C)
    (compressedRow C a k r hpow) (compressedColumn C a k r hpow) (r + 1) v
    (fun u => by
      rw [← compressed_mass_eq_scalar]
      exact compressed_mass_le C hcode a k r hk hpow hbound u) hm
  have hb := hscan v.length (by omega)
  omega

end CompletenessScan

section FlowerSolverMain

variable {α : Type*} [LinearOrder α] [Fintype α]

/-- Cached cycle-branch witness constructor on the literal flower automaton. -/
def certifiedCycle
    (C : Finset (List α)) (hcode : IsCode C)
    (a : α) (k r : ℕ) (hk : 1 ≤ k) (hpow : List.replicate (r + 1) a ∈ C)
    (hbound : ∀ c ∈ C, c.length ≤ k)
    (hagg : ∃ n < 2 * k,
      PrefixExtraction.scalar (compressedRow C a k r hpow)
        (PrefixExtraction.future (letterTransition C)
          (compressedColumn C a k r hpow) n) <
            (r + 1) * Fintype.card α ^ n) :
    {w : List α // w.length ≤ 4 * k ^ 2 - 3 * k ∧ transition C w = 0} :=
  let B := letterTransition C
  let x := cachedRow C a k r hpow
  let y := cachedColumn C a k r hpow
  have hagg' : ∃ n < 2 * k, PrefixExtraction.scalar x (PrefixExtraction.future B y n) <
      (r + 1) * Fintype.card α ^ n := by
    simpa [x, y, B] using hagg
  let v := PrefixExtraction.extractCachedRange B x y (r + 1) (2 * k) hagg'
  have hvlen : v.length ≤ 2 * k - 1 := by
    have hvl := (PrefixExtraction.extractCachedRange_spec B x y (r + 1) (2 * k) hagg').1
    have hvlt : v.length < 2 * k := by simpa [v] using hvl
    omega
  have hvscalar : PrefixExtraction.scalar (PrefixExtraction.run B x v) y < r + 1 :=
    (PrefixExtraction.extractCachedRange_spec B x y (r + 1) (2 * k) hagg').2
  let p := k - 1
  let T := cachedCompressed C a k r hpow v
  let R : Fin (r + 1) → Matrix (Fin (r + 1)) (Fin (r + 1)) ℕ :=
    cache (fun i => cachedCompressed C a k r hpow (List.replicate (p + i.val) a))
  have hR : ∑ i, R i = allOnes := by
    simpa [R] using compressed_rotations_sum C hcode a k r hpow p
  have hT : mass T < Fintype.card (Fin (r + 1)) := by
    rw [show Fintype.card (Fin (r + 1)) = r + 1 by simp]
    simp only [T, cachedCompressed_eq]
    rw [compressed_mass_eq_scalar]
    simpa [T, v, B, x, y] using hvscalar
  let is := CachedDescent.rotations T R hR hT T
  have his : is.length < Fintype.card (Fin (r + 1)) :=
    CachedDescent.rotations_length_lt_card T R hR hT
  have hkill : T * (is.map (fun i => R i * T)).prod = 0 :=
    CachedDescent.rotations_product_zero T R hR hT
  have hzero : CodeAutomaton.transition C (CodeAutomaton.paddedWord a p v is) = 0 := by
    rw [CodeAutomaton.paddedWord_transition]
    apply padded_product_zero (CodeAutomaton.cycleLeft C a k r hpow)
      (CodeAutomaton.cycleRight C a k r hpow)
      (CodeAutomaton.compressed C a k r hpow (List.replicate p a))
      (CodeAutomaton.transition C v)
      (CodeAutomaton.transition C (List.replicate p a))
      (fun i : Fin (r + 1) => CodeAutomaton.transition C (List.replicate (p + i.val) a)) R
      (fun x y => CodeAutomaton.compressed_padding C hcode a k r p hk hpow hbound le_rfl x y)
      (fun i x y => by
        have hpad := CodeAutomaton.compressed_padding C hcode a k r (p + i.val)
          hk hpow hbound (by omega) x y
        simpa [R, compressed_eq_suffix] using hpad) is
    simpa only [T, cachedCompressed_eq, compressed_eq_suffix,
      CodeAutomaton.compressed_def] using hkill
  have hlen : (CodeAutomaton.paddedWord a p v is).length ≤ 4 * k ^ 2 - 3 * k := by
    have hrk : r + 1 ≤ k := by simpa using hbound _ hpow
    have hq : is.length + 1 ≤ r + 1 := by
      have hlt : is.length < r + 1 := by simpa using his
      omega
    have hrot : (is.map Fin.val).sum ≤ ((is.length + 1) - 1) * ((r + 1) - 1) := by
      simpa using CodeAutomaton.rotation_sum_le r is
    rw [CodeAutomaton.paddedWord_length]
    exact (parameterized_length_bound k (r + 1) (is.length + 1) v.length
      (is.map Fin.val).sum hq hvlen hrot).trans (universal_length_bound k (r + 1) hk hrk)
  ⟨CodeAutomaton.paddedWord a p v is, hlen, (transition_zero_iff_suffix C _).mpr hzero⟩

/-- Definitional unfolding of `certifiedCycle`. -/
theorem certifiedCycle_def
    (C : Finset (List α)) (hcode : IsCode C)
    (a : α) (k r : ℕ) (hk : 1 ≤ k) (hpow : List.replicate (r + 1) a ∈ C)
    (hbound : ∀ c ∈ C, c.length ≤ k)
    (hagg : ∃ n < 2 * k,
      PrefixExtraction.scalar (compressedRow C a k r hpow)
        (PrefixExtraction.future (letterTransition C)
          (compressedColumn C a k r hpow) n) <
            (r + 1) * Fintype.card α ^ n) :
    certifiedCycle C hcode a k r hk hpow hbound hagg =
      let B := letterTransition C
      let x := cachedRow C a k r hpow
      let y := cachedColumn C a k r hpow
      have hagg' : ∃ n < 2 * k, PrefixExtraction.scalar x (PrefixExtraction.future B y n) <
          (r + 1) * Fintype.card α ^ n := by
        simpa [x, y, B] using hagg
      let v := PrefixExtraction.extractCachedRange B x y (r + 1) (2 * k) hagg'
      let p := k - 1
      let T := cachedCompressed C a k r hpow v
      let R : Fin (r + 1) → Matrix (Fin (r + 1)) (Fin (r + 1)) ℕ :=
        cache (fun i => cachedCompressed C a k r hpow (List.replicate (p + i.val) a))
      have hR : ∑ i, R i = allOnes := by
        simpa [R] using compressed_rotations_sum C hcode a k r hpow p
      have hT : mass T < Fintype.card (Fin (r + 1)) := by
        rw [show Fintype.card (Fin (r + 1)) = r + 1 by simp]
        simp only [T, cachedCompressed_eq]
        rw [compressed_mass_eq_scalar]
        have hvscalar := (PrefixExtraction.extractCachedRange_spec B x y (r + 1) (2 * k) hagg').2
        simpa [T, v, B, x, y] using hvscalar
      let is := CachedDescent.rotations T R hR hT T
      ⟨CodeAutomaton.paddedWord a p v is,
        (certifiedCycle C hcode a k r hk hpow hbound hagg).property⟩ := rfl

/-- Underlying witness word returned by `certifiedCycle`. -/
theorem certifiedCycle_val
    (C : Finset (List α)) (hcode : IsCode C)
    (a : α) (k r : ℕ) (hk : 1 ≤ k) (hpow : List.replicate (r + 1) a ∈ C)
    (hbound : ∀ c ∈ C, c.length ≤ k)
    (hagg : ∃ n < 2 * k,
      PrefixExtraction.scalar (compressedRow C a k r hpow)
        (PrefixExtraction.future (letterTransition C)
          (compressedColumn C a k r hpow) n) <
            (r + 1) * Fintype.card α ^ n) :
    (certifiedCycle C hcode a k r hk hpow hbound hagg).val =
      let B := letterTransition C
      let x := cachedRow C a k r hpow
      let y := cachedColumn C a k r hpow
      have hagg' : ∃ n < 2 * k, PrefixExtraction.scalar x (PrefixExtraction.future B y n) <
          (r + 1) * Fintype.card α ^ n := by
        simpa [x, y, B] using hagg
      let v := PrefixExtraction.extractCachedRange B x y (r + 1) (2 * k) hagg'
      let p := k - 1
      let T := cachedCompressed C a k r hpow v
      let R : Fin (r + 1) → Matrix (Fin (r + 1)) (Fin (r + 1)) ℕ :=
        cache (fun i => cachedCompressed C a k r hpow (List.replicate (p + i.val) a))
      have hR : ∑ i, R i = allOnes := by
        simpa [R] using compressed_rotations_sum C hcode a k r hpow p
      have hT : mass T < Fintype.card (Fin (r + 1)) := by
        rw [show Fintype.card (Fin (r + 1)) = r + 1 by simp]
        simp only [T, cachedCompressed_eq]
        rw [compressed_mass_eq_scalar]
        have hvscalar := (PrefixExtraction.extractCachedRange_spec B x y (r + 1) (2 * k) hagg').2
        simpa [T, v, B, x, y] using hvscalar
      let is := CachedDescent.rotations T R hR hT T
      CodeAutomaton.paddedWord a p v is := rfl

/-- Executable cycle-branch decision and witness construction on the literal flower automaton. -/
def solveCycle
    (C : Finset (List α)) (hcode : IsCode C)
    (a : α) (k r : ℕ) (hk : 1 ≤ k) (hpow : List.replicate (r + 1) a ∈ C)
    (hpos : ∀ c ∈ C, c ≠ []) (hbound : ∀ c ∈ C, c.length ≤ k) :
    CertifiedResult C k :=
  let table := PrefixExtraction.futureTable (letterTransition C)
    (cachedColumn C a k r hpow) (2 * k)
  let good := Finset.univ.filter (fun n : Fin (2 * k + 1) => n.val < 2 * k ∧
    PrefixExtraction.scalar (cachedRow C a k r hpow)
      (table n) < (r + 1) * Fintype.card α ^ n.val)
  if hscan : good.Nonempty then
    .inr (certifiedCycle C hcode a k r hk hpow hbound (by
      obtain ⟨n, hn⟩ := hscan
      have hn' := (Finset.mem_filter.mp hn).2
      exact ⟨n.val, hn'.1, by simpa [table] using hn'.2⟩))
  else
    .inl ⟨complete_of_no_deficient_length C hcode a k r hk hpow hpos hbound (by
      intro n hn
      apply Nat.le_of_not_gt
      intro hd
      refine hscan ⟨⟨n, by omega⟩, ?_⟩
      simp only [good, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hn, by simpa [table] using hd⟩)⟩

/-- Definitional unfolding of `solveCycle`. -/
theorem solveCycle_def
    (C : Finset (List α)) (hcode : IsCode C)
    (a : α) (k r : ℕ) (hk : 1 ≤ k) (hpow : List.replicate (r + 1) a ∈ C)
    (hpos : ∀ c ∈ C, c ≠ []) (hbound : ∀ c ∈ C, c.length ≤ k) :
    solveCycle C hcode a k r hk hpow hpos hbound =
      let table := PrefixExtraction.futureTable (letterTransition C)
        (cachedColumn C a k r hpow) (2 * k)
      let good := Finset.univ.filter (fun n : Fin (2 * k + 1) => n.val < 2 * k ∧
        PrefixExtraction.scalar (cachedRow C a k r hpow)
          (table n) < (r + 1) * Fintype.card α ^ n.val)
      if hscan : good.Nonempty then
        .inr (certifiedCycle C hcode a k r hk hpow hbound (by
          obtain ⟨n, hn⟩ := hscan
          have hn' := (Finset.mem_filter.mp hn).2
          exact ⟨n.val, hn'.1, by simpa [table] using hn'.2⟩))
      else
        .inl ⟨complete_of_no_deficient_length C hcode a k r hk hpow hpos hbound (by
          intro n hn
          apply Nat.le_of_not_gt
          intro hd
          refine hscan ⟨⟨n, by omega⟩, ?_⟩
          simp only [good, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hn, by simpa [table] using hd⟩)⟩ := rfl

/-- Total executable flower solver returning a completeness certificate or a literal-flower
zero-matrix witness word of length at most `4 * k ^ 2 - 3 * k`. -/
def solve (C : Finset (List α)) (k : ℕ) (hk : 1 ≤ k)
    (hne : C.Nonempty) (hwords : ∀ c ∈ C, 0 < c.length ∧ c.length ≤ k)
    (hcode : IsCode C) : CertifiedResult C k :=
  have hpos : ∀ c ∈ C, c ≠ [] := fun c hc => List.length_pos_iff.mp (hwords c hc).1
  have hbound : ∀ c ∈ C, c.length ≤ k := fun c hc => (hwords c hc).2
  match C.min' hne, Finset.min'_mem C hne with
  | [], hc => (hpos [] hc rfl).elim
  | a :: _, _ =>
    let _ : Nonempty α := ⟨a⟩
    let pure := (Finset.range k).filter (fun s => List.replicate (s + 1) a ∈ C)
    if hp : pure.Nonempty then
      let s := pure.min' hp
      have hsmem : s ∈ pure := Finset.min'_mem pure hp
      have hpow : List.replicate (s + 1) a ∈ C := (Finset.mem_filter.mp hsmem).2
      solveCycle C hcode a k s hk hpow hpos hbound
    else
      .inr ⟨List.replicate (2 * k - 1) a,
        by
          have hh := universal_length_bound k 1 hk hk
          have hb : 2 * k - 1 + 2 * (k - 1) ≤ 4 * k ^ 2 - 3 * k := by simpa using hh
          rw [List.length_replicate]
          exact Nat.le_trans (by omega) hb,
        by
          apply (transition_zero_iff C hpos _).mpr
          apply CodeAutomaton.missing_pure_power C a k hk hpos hbound
          intro r hr hmem
          obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
          have hsk : s < k := by
            have hlen := hbound _ hmem
            simp only [List.length_replicate] at hlen
            omega
          exact hp ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsk, hmem⟩⟩⟩

/-- Definitional unfolding of `solve`. -/
theorem solve_def (C : Finset (List α)) (k : ℕ) (hk : 1 ≤ k)
    (hne : C.Nonempty) (hwords : ∀ c ∈ C, 0 < c.length ∧ c.length ≤ k)
    (hcode : IsCode C) :
    solve C k hk hne hwords hcode =
      have hpos : ∀ c ∈ C, c ≠ [] := fun c hc => List.length_pos_iff.mp (hwords c hc).1
      have hbound : ∀ c ∈ C, c.length ≤ k := fun c hc => (hwords c hc).2
      match C.min' hne, Finset.min'_mem C hne with
      | [], hc => (hpos [] hc rfl).elim
      | a :: _, _ =>
        let _ : Nonempty α := ⟨a⟩
        let pure := (Finset.range k).filter (fun s => List.replicate (s + 1) a ∈ C)
        if hp : pure.Nonempty then
          let s := pure.min' hp
          have hsmem : s ∈ pure := Finset.min'_mem pure hp
          have hpow : List.replicate (s + 1) a ∈ C := (Finset.mem_filter.mp hsmem).2
          solveCycle C hcode a k s hk hpow hpos hbound
        else
          .inr ⟨List.replicate (2 * k - 1) a,
            by
              have hh := universal_length_bound k 1 hk hk
              have hb : 2 * k - 1 + 2 * (k - 1) ≤ 4 * k ^ 2 - 3 * k := by simpa using hh
              rw [List.length_replicate]
              exact Nat.le_trans (by omega) hb,
            by
              apply (transition_zero_iff C hpos _).mpr
              apply CodeAutomaton.missing_pure_power C a k hk hpos hbound
              intro r hr hmem
              obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
              have hsk : s < k := by
                have hlen := hbound _ hmem
                simp only [List.length_replicate] at hlen
                omega
              exact hp ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsk, hmem⟩⟩⟩ := rfl

/-- Correctness specification for `resultWord (solve C k hk hne hwords hcode)`. -/
theorem solve_correct (C : Finset (List α)) (k : ℕ) (hk : 1 ≤ k)
    (hne : C.Nonempty) (hwords : ∀ c ∈ C, 0 < c.length ∧ c.length ≤ k)
    (hcode : IsCode C) :
    match resultWord (solve C k hk hne hwords hcode) with
    | none => ∀ w, Completable C w
    | some w => w.length ≤ 4 * k ^ 2 - 3 * k ∧ transition C w = 0 ∧ ¬ Completable C w := by
  cases solve C k hk hne hwords hcode with
  | inl h =>
    simp only [resultWord_inl]
    exact h.down
  | inr w =>
    simp only [resultWord_inr]
    exact ⟨w.property.1, w.property.2,
      (transition_zero_iff C (fun c hc => List.length_pos_iff.mp (hwords c hc).1) _).mp
        w.property.2⟩

end FlowerSolverMain

end FlowerAutomaton

end Papers.arxiv_2609_30817
