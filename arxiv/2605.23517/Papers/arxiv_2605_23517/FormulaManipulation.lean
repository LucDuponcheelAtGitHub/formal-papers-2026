module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Stade, "Probabilistically checkable
   proofs for the Existential Theory of the Reals", arXiv:2605.23517,
   https://arxiv.org/abs/2605.23517. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_23517.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shrunk Three-Type Constraints and Constraint Shrinking (Section 5, Lemma 12)

This module defines the shrunk constraint language (`x = q`, `x + y = z`,
`(1 + x)(1 + y) = 1 + z`), the four-product and interval-range gadgets, and proves
**Lemma 12 (`lem:constraintshrinking`, `main.tex` L500–617)** for every `q > 0`.
-/

public section

namespace Papers.arxiv_2605_23517

/-! ### Shrunk Three-Type Constraints (`x = q`, `x + y = z`, `(1 + x)(1 + y) = 1 + z`) -/

/-- Atomic constraint of the shrunk system `V'` in Lemmas 12 and 13 (`main.tex` L504, L625). -/
inductive ShrunkConstraint : Type
  | eqQ (x : ℕ)
  | addEq (x y z : ℕ)
  | oneAddMul (x y z : ℕ)
  deriving DecidableEq, Repr

/-- Variable-bound predicate `var < N` for `ShrunkConstraint`. -/
@[expose]
def ShrunkConstraint.WellFormed (N : ℕ) : ShrunkConstraint → Prop
  | .eqQ x => x < N
  | .addEq x y z => x < N ∧ y < N ∧ z < N
  | .oneAddMul x y z => x < N ∧ y < N ∧ z < N

instance instDecidableShrunkWellFormed (N : ℕ) (c : ShrunkConstraint) :
    Decidable (c.WellFormed N) := by
  cases c <;> dsimp only [ShrunkConstraint.WellFormed] <;> infer_instance

/-- Real evaluation of a `ShrunkConstraint` at parameter `q` and assignment `σ : ℕ → ℝ`. -/
@[expose]
def ShrunkConstraint.SatisfiedBy (q : ℝ) (σ : ℕ → ℝ) : ShrunkConstraint → Prop
  | .eqQ x => σ x = q
  | .addEq x y z => σ x + σ y = σ z
  | .oneAddMul x y z => (1 + σ x) * (1 + σ y) = 1 + σ z

/-- Tag checks for counting the three types of shrunk constraints. -/
@[expose]
def ShrunkConstraint.isEqQ : ShrunkConstraint → Bool
  | .eqQ _ => true
  | _ => false

/-- Tag check for `x + y = z`. -/
@[expose]
def ShrunkConstraint.isAddEq : ShrunkConstraint → Bool
  | .addEq _ _ _ => true
  | _ => false

/-- Tag check for `(1 + x)(1 + y) = 1 + z`. -/
@[expose]
def ShrunkConstraint.isOneAddMul : ShrunkConstraint → Bool
  | .oneAddMul _ _ _ => true
  | _ => false

/-- Concatenation `(x, y) : Fin (n + m) → α` of `x : Fin n → α` and `y : Fin m → α`, extended to
`ℕ → α` by `0` outside `n + m` when evaluating `ShrunkConstraint`. -/
@[expose]
def appendFin {α : Type*} {n m : ℕ} (x : Fin n → α) (y : Fin m → α) (i : Fin (n + m)) : α :=
  if h : i.1 < n then x ⟨i.1, h⟩ else y ⟨i.1 - n, by omega⟩

/-- Zero-extension of `z : Fin N → ℝ` to `ℕ → ℝ`. -/
@[expose]
def extendFinZero {N : ℕ} (z : Fin N → ℝ) (i : ℕ) : ℝ :=
  if h : i < N then z ⟨i, h⟩ else 0

@[simp]
theorem extendFinZero_lt {N : ℕ} (z : Fin N → ℝ) {i : ℕ} (hi : i < N) :
    extendFinZero z i = z ⟨i, hi⟩ :=
  dite_eq_left hi

@[simp]
theorem appendFin_left {α : Type*} {n m : ℕ} (x : Fin n → α) (y : Fin m → α) (i : Fin n) :
    appendFin x y ⟨i.1, by omega⟩ = x i :=
  dite_eq_left i.2

@[simp]
theorem appendFin_right {α : Type*} {n m : ℕ} (x : Fin n → α) (y : Fin m → α) (j : Fin m) :
    appendFin x y ⟨n + j.1, by omega⟩ = y j := by
  have h : ¬ n + j.1 < n := by omega
  rw [appendFin, dite_eq_right h]
  congr 1; exact Fin.ext (by simp)

/-- A finite shrunk system on `Fin N` with **exactly one** `x = q` constraint, finite lists of
`x + y = z` and `(1 + x)(1 + y) = 1 + z` constraints (used directly in Lemma 13 and Section 7). -/
structure ThreeConstraintSystem (N : ℕ) where
  /-- Index of the unique variable constrained by `z idxQ = q`. -/
  idxQ : Fin N
  /-- List of additive constraints `z i + z j = z k`. -/
  adds : List (Fin N × Fin N × Fin N)
  /-- List of shifted-multiplicative constraints `(1 + z i) * (1 + z j) = 1 + z k`. -/
  muls : List (Fin N × Fin N × Fin N)

/-- Additive part `V₁` of `sys : ThreeConstraintSystem N`. -/
@[expose]
def ThreeConstraintSystem.SatAdd {N : ℕ} (sys : ThreeConstraintSystem N) (z : Fin N → ℝ) : Prop :=
  ∀ t ∈ sys.adds, z t.1 + z t.2.1 = z t.2.2

/-- Shifted-multiplicative part `V₂` of `sys : ThreeConstraintSystem N`. -/
@[expose]
def ThreeConstraintSystem.SatMul {N : ℕ} (sys : ThreeConstraintSystem N) (z : Fin N → ℝ) : Prop :=
  ∀ t ∈ sys.muls, (1 + z t.1) * (1 + z t.2.1) = 1 + z t.2.2

/-- Constant part `V₃` (`z sys.idxQ = q`) of `sys : ThreeConstraintSystem N`. -/
@[expose]
def ThreeConstraintSystem.SatQ {N : ℕ} (sys : ThreeConstraintSystem N) (q : ℝ)
    (z : Fin N → ℝ) : Prop :=
  z sys.idxQ = q

/-- Full solution predicate `z ∈ V' = V₁ ∩ V₂ ∩ V₃` of `sys : ThreeConstraintSystem N`. -/
@[expose]
def ThreeConstraintSystem.SatisfiedBy {N : ℕ} (sys : ThreeConstraintSystem N) (q : ℝ)
    (z : Fin N → ℝ) : Prop :=
  sys.SatAdd z ∧ sys.SatMul z ∧ sys.SatQ q z

/-! ### Four-Product and Box-Bound Gadgets (`main.tex` L513–616) -/

/-- Set a contiguous slice `[base, base + vals.length)` of `σ : ℕ → ℝ` to `vals`. -/
def writeSlice (σ : ℕ → ℝ) (base : ℕ) (vals : List ℝ) (i : ℕ) : ℝ :=
  if h : base ≤ i ∧ i < base + vals.length then vals[i - base]'(by omega) else σ i

private lemma list_getElem_congr {α : Type*} {l : List α} {i j : ℕ} (h : i = j)
    (hi : i < l.length) : l[i]'hi = l[j]'(h ▸ hi) := by
  subst h; rfl

theorem sat_of_wf_eq {q : ℝ} {σ₁ σ₂ : ℕ → ℝ} {N : ℕ} {c : ShrunkConstraint}
    (hwf : c.WellFormed N) (heq : ∀ i < N, σ₁ i = σ₂ i) (hs : c.SatisfiedBy q σ₁) :
    c.SatisfiedBy q σ₂ := by
  cases c <;> simp only [ShrunkConstraint.WellFormed, ShrunkConstraint.SatisfiedBy] at hwf hs ⊢
  · rwa [← heq _ hwf]
  · rwa [← heq _ hwf.1, ← heq _ hwf.2.1, ← heq _ hwf.2.2]
  · rwa [← heq _ hwf.1, ← heq _ hwf.2.1, ← heq _ hwf.2.2]

theorem writeSlice_get (σ : ℕ → ℝ) (base : ℕ) (vals : List ℝ) {j : ℕ}
    (hj : j < vals.length) :
    writeSlice σ base vals (base + j) = vals[j] := by
  have h : base ≤ base + j ∧ base + j < base + vals.length := by omega
  rw [writeSlice, dite_eq_left h]
  congr 1; omega

theorem writeSlice_outside (σ : ℕ → ℝ) (base : ℕ) (vals : List ℝ) {i : ℕ}
    (hi : i < base ∨ base + vals.length ≤ i) :
    writeSlice σ base vals i = σ i := by
  have h : ¬ (base ≤ i ∧ i < base + vals.length) := by omega
  exact dite_eq_right h

theorem sat_congr {q : ℝ} {σ₁ σ₂ : ℕ → ℝ} {c : ShrunkConstraint} {lo hi : ℕ}
    (hdom : match c with
      | .eqQ x => x < lo ∨ hi ≤ x
      | .addEq x y z => (x < lo ∨ hi ≤ x) ∧ (y < lo ∨ hi ≤ y) ∧ (z < lo ∨ hi ≤ z)
      | .oneAddMul x y z => (x < lo ∨ hi ≤ x) ∧ (y < lo ∨ hi ≤ y) ∧ (z < lo ∨ hi ≤ z))
    (heq : ∀ i, (i < lo ∨ hi ≤ i) → σ₁ i = σ₂ i) :
    c.SatisfiedBy q σ₁ ↔ c.SatisfiedBy q σ₂ := by
  cases c with
  | eqQ x => simp only [ShrunkConstraint.SatisfiedBy, heq x hdom]
  | addEq x y z =>
    simp only [ShrunkConstraint.SatisfiedBy, heq x hdom.1, heq y hdom.2.1, heq z hdom.2.2]
  | oneAddMul x y z =>
    simp only [ShrunkConstraint.SatisfiedBy, heq x hdom.1, heq y hdom.2.1, heq z hdom.2.2]

theorem sat_of_wf_lt {q : ℝ} {σ : ℕ → ℝ} {base : ℕ} {vals : List ℝ}
    {c : ShrunkConstraint} (hwf : c.WellFormed base) (hsat : c.SatisfiedBy q σ) :
    c.SatisfiedBy q (writeSlice σ base vals) := by
  refine (sat_congr (lo := base) (hi := base + vals.length) ?_
    (fun i hi ↦ (writeSlice_outside σ base vals hi).symm)).mp hsat
  cases c <;> simp only [ShrunkConstraint.WellFormed] at hwf
  · exact Or.inl hwf
  · exact ⟨Or.inl hwf.1, Or.inl hwf.2.1, Or.inl hwf.2.2⟩
  · exact ⟨Or.inl hwf.1, Or.inl hwf.2.1, Or.inl hwf.2.2⟩

/-- Four-product gadget `u₁ * u₂ = u₃ * u₄` (`main.tex` L515–522): 5 auxiliary variables
`base … base + 4`, 4 `addEq`, and 2 `oneAddMul`. -/
def fourProdGadget (u₁ u₂ u₃ u₄ base : ℕ) : List ShrunkConstraint :=
  [ .oneAddMul u₁ u₂ base,
    .addEq (base + 1) u₁ base,
    .addEq (base + 2) u₂ (base + 1),
    .oneAddMul u₃ u₄ (base + 3),
    .addEq (base + 4) u₃ (base + 3),
    .addEq (base + 2) u₄ (base + 4) ]

/-- Witness values `[α₁, α₂, α₃, α₄, α₅]` for `fourProdGadget`. -/
private noncomputable def fourProdVals (v₁ v₂ v₃ v₄ : ℝ) : List ℝ :=
  [v₁ * v₂ + v₁ + v₂, v₁ * v₂ + v₂, v₁ * v₂, v₃ * v₄ + v₃ + v₄, v₃ * v₄ + v₄]

private lemma fourProdGadget_wf {u₁ u₂ u₃ u₄ base N : ℕ}
    (h1 : u₁ < N) (h2 : u₂ < N) (h3 : u₃ < N) (h4 : u₄ < N) (hb : base + 5 ≤ N) :
    ∀ c ∈ fourProdGadget u₁ u₂ u₃ u₄ base, c.WellFormed N := by
  intro c hc
  simp only [fourProdGadget, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [ShrunkConstraint.WellFormed] <;> omega

private lemma fourProdGadget_sound {q : ℝ} {σ : ℕ → ℝ} {u₁ u₂ u₃ u₄ base : ℕ}
    (h : ∀ c ∈ fourProdGadget u₁ u₂ u₃ u₄ base, c.SatisfiedBy q σ) :
    σ u₁ * σ u₂ = σ u₃ * σ u₄ ∧
      σ base = σ u₁ * σ u₂ + σ u₁ + σ u₂ ∧
      σ (base + 1) = σ u₁ * σ u₂ + σ u₂ ∧
      σ (base + 2) = σ u₁ * σ u₂ ∧
      σ (base + 3) = σ u₃ * σ u₄ + σ u₃ + σ u₄ ∧
      σ (base + 4) = σ u₃ * σ u₄ + σ u₄ := by
  have h0 : (1 + σ u₁) * (1 + σ u₂) = 1 + σ base :=
    h (.oneAddMul u₁ u₂ base) (by simp [fourProdGadget])
  have h1 : σ (base + 1) + σ u₁ = σ base := h (.addEq (base + 1) u₁ base) (by simp [fourProdGadget])
  have h2 : σ (base + 2) + σ u₂ = σ (base + 1) :=
    h (.addEq (base + 2) u₂ (base + 1)) (by simp [fourProdGadget])
  have h3 : (1 + σ u₃) * (1 + σ u₄) = 1 + σ (base + 3) :=
    h (.oneAddMul u₃ u₄ (base + 3)) (by simp [fourProdGadget])
  have h4 : σ (base + 4) + σ u₃ = σ (base + 3) :=
    h (.addEq (base + 4) u₃ (base + 3)) (by simp [fourProdGadget])
  have h5 : σ (base + 2) + σ u₄ = σ (base + 4) :=
    h (.addEq (base + 2) u₄ (base + 4)) (by simp [fourProdGadget])
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma fourProdGadget_box {q : ℝ} {σ : ℕ → ℝ} {u₁ u₂ u₃ u₄ base : ℕ}
    (hsat : ∀ c ∈ fourProdGadget u₁ u₂ u₃ u₄ base, c.SatisfiedBy q σ)
    (h12 : |σ u₁ * σ u₂| + |σ u₁| + |σ u₂| ≤ 6 * q)
    (h34 : |σ u₃ * σ u₄| + |σ u₃| + |σ u₄| ≤ 6 * q) :
    ∀ j < 5, |σ (base + j)| ≤ 6 * q := by
  obtain ⟨-, e0, e1, e2, e3, e4⟩ := fourProdGadget_sound hsat
  intro j hj
  have htri (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| := by
    linarith [abs_add_le (a + b) c, abs_add_le a b]
  interval_cases j
  · rw [Nat.add_zero, e0]; exact (htri _ _ _).trans h12
  · rw [e1]; linarith [abs_add_le (σ u₁ * σ u₂) (σ u₂), abs_nonneg (σ u₁)]
  · rw [e2]; linarith [abs_nonneg (σ u₁), abs_nonneg (σ u₂)]
  · simpa [e3] using (htri _ _ _).trans h34
  · rw [e4]; linarith [abs_add_le (σ u₃ * σ u₄) (σ u₄), abs_nonneg (σ u₃)]

private lemma fourProdGadget_complete {q : ℝ} {σ : ℕ → ℝ} {u₁ u₂ u₃ u₄ base : ℕ}
    (hu : u₁ < base ∧ u₂ < base ∧ u₃ < base ∧ u₄ < base)
    (hprod : σ u₁ * σ u₂ = σ u₃ * σ u₄) :
    let σ' := writeSlice σ base (fourProdVals (σ u₁) (σ u₂) (σ u₃) (σ u₄))
    ∀ c ∈ fourProdGadget u₁ u₂ u₃ u₄ base, c.SatisfiedBy q σ' := by
  dsimp only
  set vals := fourProdVals (σ u₁) (σ u₂) (σ u₃) (σ u₄)
  have hlen : vals.length = 5 := rfl
  have hu1 : writeSlice σ base vals u₁ = σ u₁ := writeSlice_outside _ _ _ (Or.inl hu.1)
  have hu2 : writeSlice σ base vals u₂ = σ u₂ := writeSlice_outside _ _ _ (Or.inl hu.2.1)
  have hu3 : writeSlice σ base vals u₃ = σ u₃ := writeSlice_outside _ _ _ (Or.inl hu.2.2.1)
  have hu4 : writeSlice σ base vals u₄ = σ u₄ := writeSlice_outside _ _ _ (Or.inl hu.2.2.2)
  have hb0 : writeSlice σ base vals base = σ u₁ * σ u₂ + σ u₁ + σ u₂ := by
    simpa [vals, fourProdVals] using writeSlice_get σ base vals (j := 0) (by omega)
  have hb1 : writeSlice σ base vals (base + 1) = σ u₁ * σ u₂ + σ u₂ := by
    simpa [vals, fourProdVals] using writeSlice_get σ base vals (j := 1) (by omega)
  have hb2 : writeSlice σ base vals (base + 2) = σ u₁ * σ u₂ := by
    simpa [vals, fourProdVals] using writeSlice_get σ base vals (j := 2) (by omega)
  have hb3 : writeSlice σ base vals (base + 3) = σ u₃ * σ u₄ + σ u₃ + σ u₄ := by
    simpa [vals, fourProdVals] using writeSlice_get σ base vals (j := 3) (by omega)
  have hb4 : writeSlice σ base vals (base + 4) = σ u₃ * σ u₄ + σ u₄ := by
    simpa [vals, fourProdVals] using writeSlice_get σ base vals (j := 4) (by omega)
  intro c hc
  simp only [fourProdGadget, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [ShrunkConstraint.SatisfiedBy, hu1, hu2, hu3, hu4, hb0, hb1, hb2, hb3, hb4] <;>
    linarith

private lemma abs_prod_sum_le_six_q {q u v : ℝ} (hq0 : 0 < q) (hq : q ≤ 1 / 2)
    (hu : |u| ≤ 2 * q) (hv : |v| ≤ 2 * q) :
    |u * v| + |u| + |v| ≤ 6 * q := by
  have hmul : |u * v| ≤ 4 * q ^ 2 := by
    rw [abs_mul]
    calc |u| * |v| ≤ (2 * q) * (2 * q) := mul_le_mul hu hv (abs_nonneg _) (by linarith)
      _ = 4 * q ^ 2 := by ring
  nlinarith

/-- Box-bound gadget `(2 * qref - x) * (x - qref / 2) = r ^ 2`: enforces `qref / 2 ≤ x ≤ 2 * qref`
using 8 auxiliary variables `base … base + 7`, 6 `addEq`, and 2 `oneAddMul`, given `q2 = 2 * qref`
and `qh = qref / 2`. -/
def boxRangeGadget (x q2 qh base : ℕ) : List ShrunkConstraint :=
  [ .addEq x base q2,
    .addEq qh (base + 1) x ] ++
  fourProdGadget base (base + 1) (base + 2) (base + 2) (base + 3)

/-- Auxiliary variable assignments witnessing completeness of `boxRangeGadget`. -/
noncomputable def boxRangeVals (xv qref : ℝ) : List ℝ :=
  let a := 2 * qref - xv
  let b := xv - qref / 2
  let r := Real.sqrt (a * b)
  [a, b, r] ++ fourProdVals a b r r

@[simp]
theorem boxRangeVals_length (xv qref : ℝ) : (boxRangeVals xv qref).length = 8 := by
  simp [boxRangeVals, fourProdVals]

theorem boxRangeGadget_wf {x q2 qh base N : ℕ}
    (hx : x < N) (hq2 : q2 < N) (hqh : qh < N) (hb : base + 8 ≤ N) :
    ∀ c ∈ boxRangeGadget x q2 qh base, c.WellFormed N := by
  intro c hc
  simp only [boxRangeGadget, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with (rfl | rfl) | hfp
  · exact ⟨hx, by omega, hq2⟩
  · exact ⟨hqh, by omega, hx⟩
  · exact fourProdGadget_wf (by omega) (by omega) (by omega) (by omega) (by omega) c hfp

theorem boxRangeGadget_sound {q : ℝ} {σ : ℕ → ℝ} {x q2 qh base : ℕ} {qref : ℝ}
    (hqref : 0 < qref) (hq2 : σ q2 = 2 * qref) (hqh : σ qh = qref / 2)
    (hsat : ∀ c ∈ boxRangeGadget x q2 qh base, c.SatisfiedBy q σ) :
    inRealBox (qref⁻¹ * σ x) ∧
      σ base = 2 * qref - σ x ∧
      σ (base + 1) = σ x - qref / 2 ∧
      σ (base + 2) ^ 2 = σ base * σ (base + 1) := by
  have ha : σ x + σ base = σ q2 := hsat (.addEq x base q2) (by simp [boxRangeGadget])
  have hb : σ qh + σ (base + 1) = σ x := hsat (.addEq qh (base + 1) x) (by simp [boxRangeGadget])
  have hfp : ∀ c ∈ fourProdGadget base (base + 1) (base + 2) (base + 2) (base + 3),
      c.SatisfiedBy q σ := fun c hc ↦ hsat c (by simp [boxRangeGadget, hc])
  obtain ⟨hprod, -⟩ := fourProdGadget_sound hfp
  have ha' : σ base = 2 * qref - σ x := by linarith
  have hb' : σ (base + 1) = σ x - qref / 2 := by linarith
  have hnn : 0 ≤ (2 * qref - σ x) * (σ x - qref / 2) := by
    rw [← ha', ← hb', hprod, ← sq]; exact sq_nonneg _
  have hlo : qref / 2 ≤ σ x := by
    by_contra hlt; push Not at hlt
    have h1 : 0 < 2 * qref - σ x := by linarith
    have h2 : σ x - qref / 2 < 0 := by linarith
    linarith [mul_neg_of_pos_of_neg h1 h2]
  have hhi : σ x ≤ 2 * qref := by
    by_contra hlt; push Not at hlt
    have h1 : 2 * qref - σ x < 0 := by linarith
    have h2 : 0 < σ x - qref / 2 := by linarith
    linarith [mul_neg_of_neg_of_pos h1 h2]
  refine ⟨⟨?_, ?_⟩, ha', hb', by linarith⟩
  · rw [show (1 / 2 : ℝ) = qref⁻¹ * (qref / 2) by field_simp]
    exact mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hqref.le)
  · rw [show (2 : ℝ) = qref⁻¹ * (2 * qref) by field_simp]
    exact mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hqref.le)

theorem boxRangeGadget_aux_le {q : ℝ} {σ : ℕ → ℝ} {x q2 qh base : ℕ}
    (hq0 : 0 < q) (hq : q ≤ 1 / 2) (hq2 : σ q2 = 2 * q) (hqh : σ qh = q / 2)
    (hsat : ∀ c ∈ boxRangeGadget x q2 qh base, c.SatisfiedBy q σ) :
    ∀ j < 8, |σ (base + j)| ≤ 6 * q := by
  obtain ⟨⟨hlo, hhi⟩, ha, hb, hr2⟩ := boxRangeGadget_sound hq0 hq2 hqh hsat
  have hxlo : q / 2 ≤ σ x := by
    have := mul_le_mul_of_nonneg_left hlo hq0.le
    rw [← mul_assoc, mul_inv_cancel₀ hq0.ne', one_mul] at this; linarith
  have hxhi : σ x ≤ 2 * q := by
    have := mul_le_mul_of_nonneg_left hhi hq0.le
    rw [← mul_assoc, mul_inv_cancel₀ hq0.ne', one_mul] at this; linarith
  have ha_abs : |σ base| ≤ 2 * q := by rw [abs_le]; constructor <;> linarith
  have hb_abs : |σ (base + 1)| ≤ 2 * q := by rw [abs_le]; constructor <;> linarith
  have hr_abs : |σ (base + 2)| ≤ 2 * q := by
    have hsq : σ (base + 2) ^ 2 ≤ (2 * q) ^ 2 := by rw [hr2, ha, hb]; nlinarith
    exact (sq_le_sq.mp hsq).trans_eq (abs_of_pos (by linarith))
  have hfp : ∀ c ∈ fourProdGadget base (base + 1) (base + 2) (base + 2) (base + 3),
      c.SatisfiedBy q σ := fun c hc ↦ hsat c (by simp [boxRangeGadget, hc])
  have hfp_b := fourProdGadget_box hfp
    (abs_prod_sum_le_six_q hq0 hq ha_abs hb_abs)
    (abs_prod_sum_le_six_q hq0 hq hr_abs hr_abs)
  intro j hj
  by_cases hj3 : j < 3
  · interval_cases j
    · rw [Nat.add_zero]; linarith
    · linarith
    · linarith
  · have := hfp_b (j - 3) (by omega)
    rwa [show base + 3 + (j - 3) = base + j by omega] at this

theorem boxRangeGadget_complete {q qref : ℝ} {σ : ℕ → ℝ} {x q2 qh base : ℕ}
    (hdom : x < base ∧ q2 < base ∧ qh < base)
    (hqref : 0 < qref) (hq2 : σ q2 = 2 * qref) (hqh : σ qh = qref / 2)
    (hx : inRealBox (qref⁻¹ * σ x)) :
    let σ' := writeSlice σ base (boxRangeVals (σ x) qref)
    ∀ c ∈ boxRangeGadget x q2 qh base, c.SatisfiedBy q σ' := by
  dsimp only
  have hxlo : qref / 2 ≤ σ x := by
    have := mul_le_mul_of_nonneg_left hx.1 hqref.le
    rw [← mul_assoc, mul_inv_cancel₀ hqref.ne', one_mul] at this; linarith
  have hxhi : σ x ≤ 2 * qref := by
    have := mul_le_mul_of_nonneg_left hx.2 hqref.le
    rw [← mul_assoc, mul_inv_cancel₀ hqref.ne', one_mul] at this; linarith
  set a := 2 * qref - σ x
  set b := σ x - qref / 2
  set r := Real.sqrt (a * b)
  have hab0 : 0 ≤ a * b := mul_nonneg (by dsimp only [a]; linarith) (by dsimp only [b]; linarith)
  have hr2 : r * r = a * b := Real.mul_self_sqrt hab0
  let σ₁ := writeSlice σ base [a, b, r]
  let σ₂ := writeSlice σ₁ (base + 3) (fourProdVals a b r r)
  have heq : writeSlice σ base (boxRangeVals (σ x) qref) = σ₂ := by
    funext i
    have hblen : (boxRangeVals (σ x) qref).length = 8 := rfl
    have hflen : (fourProdVals a b r r).length = 5 := rfl
    have h3len : ([a, b, r] : List ℝ).length = 3 := rfl
    by_cases h2 : base + 3 ≤ i ∧ i < base + 3 + 5
    · have h1 : base ≤ i ∧ i < base + (boxRangeVals (σ x) qref).length := by omega
      have h2' : base + 3 ≤ i ∧ i < base + 3 + (fourProdVals a b r r).length := h2
      dsimp only [σ₂]; rw [writeSlice, writeSlice, dite_eq_left h1, dite_eq_left h2']
      simp only [boxRangeVals]
      rw [List.getElem_append_right (by rw [h3len]; omega)]
      exact list_getElem_congr (by rw [h3len]; omega) _
    · have h2out : i < base + 3 ∨ base + 3 + (fourProdVals a b r r).length ≤ i := by
        rw [hflen]; omega
      change writeSlice σ base (boxRangeVals (σ x) qref) i =
        writeSlice σ₁ (base + 3) (fourProdVals a b r r) i
      rw [writeSlice_outside σ₁ (base + 3) (fourProdVals a b r r) h2out]
      by_cases h1 : base ≤ i ∧ i < base + 3
      · have h0 : base ≤ i ∧ i < base + (boxRangeVals (σ x) qref).length := by omega
        have h1' : base ≤ i ∧ i < base + ([a, b, r] : List ℝ).length := h1
        change writeSlice σ base (boxRangeVals (σ x) qref) i = writeSlice σ base [a, b, r] i
        rw [writeSlice, writeSlice, dite_eq_left h0, dite_eq_left h1']
        simp only [boxRangeVals]
        exact List.getElem_append_left (by rw [h3len]; omega)
      · have h0 : ¬ (base ≤ i ∧ i < base + (boxRangeVals (σ x) qref).length) := by omega
        have h1' : ¬ (base ≤ i ∧ i < base + ([a, b, r] : List ℝ).length) := h1
        change writeSlice σ base (boxRangeVals (σ x) qref) i = writeSlice σ base [a, b, r] i
        rw [writeSlice, writeSlice, dite_eq_right h0, dite_eq_right h1']
  rw [heq]
  have hs1_a : σ₁ base = a := by simpa [σ₁] using writeSlice_get σ base [a, b, r] (j := 0) (by simp)
  have hs1_b : σ₁ (base + 1) = b := by
    simpa [σ₁] using writeSlice_get σ base [a, b, r] (j := 1) (by simp)
  have hs1_r : σ₁ (base + 2) = r := by
    simpa [σ₁] using writeSlice_get σ base [a, b, r] (j := 2) (by simp)
  have hs1_x : σ₁ x = σ x := writeSlice_outside _ _ _ (Or.inl hdom.1)
  have hs1_q2 : σ₁ q2 = σ q2 := writeSlice_outside _ _ _ (Or.inl hdom.2.1)
  have hs1_qh : σ₁ qh = σ qh := writeSlice_outside _ _ _ (Or.inl hdom.2.2)
  intro c hc
  simp only [boxRangeGadget, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with (rfl | rfl) | hfp
  · refine sat_of_wf_lt (by simp [ShrunkConstraint.WellFormed]; omega) ?_
    simp only [ShrunkConstraint.SatisfiedBy, hs1_x, hs1_a, hs1_q2, hq2]; dsimp only [a]; ring
  · refine sat_of_wf_lt (by simp [ShrunkConstraint.WellFormed]; omega) ?_
    simp only [ShrunkConstraint.SatisfiedBy, hs1_qh, hs1_b, hs1_x, hqh]; dsimp only [b]; ring
  · have hfp_ok := fourProdGadget_complete (q := q) (σ := σ₁) (u₁ := base) (u₂ := base + 1)
      (u₃ := base + 2) (u₄ := base + 2) (base := base + 3) (by omega)
      (by rw [hs1_a, hs1_b, hs1_r, hr2])
    simpa only [σ₂, hs1_a, hs1_b, hs1_r] using hfp_ok c hfp

/-- Operation gadget (`main.tex` L541–565) for `op : CqOp` on scaled variables `x', y', z', w'` and
constant `aq = q`, using at most 5 auxiliary variables `base … base + 4`, at most 4 `addEq`, and
at most 2 `oneAddMul`. -/
def opGadget (op : CqOp) (x' y' z' w' aq base : ℕ) : List ShrunkConstraint :=
  match op with
  | .eqxy => [.addEq x' base y', .addEq y' base x']
  | .scaleOneAdd => [.oneAddMul aq x' base, .addEq y' aq base]
  | .add3 => [.addEq x' y' z']
  | .add4 => [.addEq x' y' base, .addEq z' w' base]
  | .mul3 => fourProdGadget x' y' z' aq base
  | .mul4 => fourProdGadget x' y' z' w' base
  | .triv => []

/-- Number of auxiliary slots used by `opGadget op` (`1` for linear ops, `5` for multiplicative). -/
@[expose]
def opGadgetAuxLen : CqOp → ℕ
  | .eqxy | .scaleOneAdd | .add3 | .add4 | .triv => 1
  | .mul3 | .mul4 => 5

/-- Auxiliary variable assignments witnessing completeness of `opGadget`. -/
noncomputable def opGadgetVals (q : ℝ) (op : CqOp) (vx vy vz vw : ℝ) : List ℝ :=
  match op with
  | .eqxy | .add3 | .triv => [0]
  | .scaleOneAdd => [vy + q]
  | .add4 => [vx + vy]
  | .mul3 => fourProdVals vx vy vz q
  | .mul4 => fourProdVals vx vy vz vw

theorem opGadgetVals_length (q : ℝ) (op : CqOp) (vx vy vz vw : ℝ) :
    (opGadgetVals q op vx vy vz vw).length = opGadgetAuxLen op := by
  cases op <;> rfl

/-- Zero-padded constraint list pinning unused slots so every variable in `[base, base + len)` is
constrained into `[-6q, 6q]`. -/
def opGadgetPinned (op : CqOp) (x' y' z' w' aq base : ℕ) : List ShrunkConstraint :=
  match op with
  | .add3 => [.addEq x' y' z', .addEq base base base]
  | .triv => [.addEq base base base]
  | _ => opGadget op x' y' z' w' aq base

theorem opGadget_wf (op : CqOp) {x' y' z' w' aq base N : ℕ}
    (hx : x' < N) (hy : y' < N) (hz : z' < N) (hw : w' < N) (haq : aq < N)
    (hb : base + opGadgetAuxLen op ≤ N) :
    ∀ c ∈ opGadgetPinned op x' y' z' w' aq base, c.WellFormed N := by
  cases op <;> intro c hc <;>
    simp only [opGadgetPinned, opGadget, opGadgetAuxLen] at hb hc
  case mul3 => exact fourProdGadget_wf hx hy hz haq hb c hc
  case mul4 => exact fourProdGadget_wf hx hy hz hw hb c hc
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simp only [ShrunkConstraint.WellFormed] <;> omega

theorem boxRangeGadget_isEqQ_false {x' q2 qh base : ℕ} :
    ∀ c ∈ boxRangeGadget x' q2 qh base, c.isEqQ = false := by
  intro c hc
  simp only [boxRangeGadget, fourProdGadget, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hc
  rcases hc with (rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl) <;> rfl

theorem opGadgetPinned_isEqQ_false (op : CqOp) {x' y' z' w' aq base : ℕ} :
    ∀ c ∈ opGadgetPinned op x' y' z' w' aq base, c.isEqQ = false := by
  cases op <;> intro c hc <;>
    simp only [opGadgetPinned, opGadget, fourProdGadget, List.mem_cons,
      List.not_mem_nil, or_false] at hc <;>
    (rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)

theorem opGadget_sound {q : ℝ} (hq0 : 0 < q) {σ : ℕ → ℝ} (op : CqOp)
    {x' y' z' w' aq base : ℕ} (haq : σ aq = q)
    (hsat : ∀ c ∈ opGadgetPinned op x' y' z' w' aq base, c.SatisfiedBy q σ) :
    (CqAtom.mk op x' y' z' w').SatisfiedBy q (fun i ↦ q⁻¹ * σ i) := by
  have hq_ne : q ≠ 0 := hq0.ne'
  cases op with
  | eqxy =>
    have h1 : σ x' + σ base = σ y' := hsat (.addEq x' base y') (by simp [opGadgetPinned, opGadget])
    have h2 : σ y' + σ base = σ x' := hsat (.addEq y' base x') (by simp [opGadgetPinned, opGadget])
    simp only [CqAtom.satisfiedBy_iff]; rw [show σ x' = σ y' by linarith]
  | scaleOneAdd =>
    have h1 : (1 + σ aq) * (1 + σ x') = 1 + σ base :=
      hsat (.oneAddMul aq x' base) (by simp [opGadgetPinned, opGadget])
    have h2 : σ y' + σ aq = σ base := hsat (.addEq y' aq base) (by simp [opGadgetPinned, opGadget])
    rw [haq] at h1 h2
    have hxy : (1 + q) * σ x' = σ y' := by linarith
    simp only [CqAtom.satisfiedBy_iff]; rw [← mul_left_comm, hxy]
  | add3 =>
    have h1 : σ x' + σ y' = σ z' := hsat (.addEq x' y' z') (by simp [opGadgetPinned])
    simp only [CqAtom.satisfiedBy_iff]; rw [← mul_add, h1]
  | add4 =>
    have h1 : σ x' + σ y' = σ base := hsat (.addEq x' y' base) (by simp [opGadgetPinned, opGadget])
    have h2 : σ z' + σ w' = σ base := hsat (.addEq z' w' base) (by simp [opGadgetPinned, opGadget])
    simp only [CqAtom.satisfiedBy_iff]; rw [← mul_add, ← mul_add, h1, h2]
  | mul3 =>
    obtain ⟨hp, -⟩ := fourProdGadget_sound hsat
    rw [haq] at hp
    simp only [CqAtom.satisfiedBy_iff]
    field_simp; linarith
  | mul4 =>
    obtain ⟨hp, -⟩ := fourProdGadget_sound hsat
    simp only [CqAtom.satisfiedBy_iff]
    field_simp; linarith
  | triv => trivial

theorem opGadget_aux_le {q : ℝ} (hq0 : 0 < q) (hq : q ≤ 1 / 2) {σ : ℕ → ℝ} (op : CqOp)
    {x' y' z' w' aq base : ℕ} (haq : σ aq = q)
    (hx : |σ x'| ≤ 2 * q) (hy : |σ y'| ≤ 2 * q) (hz : |σ z'| ≤ 2 * q) (hw : |σ w'| ≤ 2 * q)
    (hsat : ∀ c ∈ opGadgetPinned op x' y' z' w' aq base, c.SatisfiedBy q σ) :
    ∀ j < opGadgetAuxLen op, |σ (base + j)| ≤ 6 * q := by
  have haq_abs : |σ aq| ≤ 2 * q := by rw [haq, abs_of_pos hq0]; linarith
  cases op with
  | eqxy =>
    have h1 : σ x' + σ base = σ y' := hsat (.addEq x' base y') (by simp [opGadgetPinned, opGadget])
    have h2 : σ y' + σ base = σ x' := hsat (.addEq y' base x') (by simp [opGadgetPinned, opGadget])
    intro j hj; simp only [opGadgetAuxLen] at hj; interval_cases j
    rw [Nat.add_zero, show σ base = 0 by linarith, abs_zero]; linarith
  | scaleOneAdd =>
    have h2 : σ y' + σ aq = σ base := hsat (.addEq y' aq base) (by simp [opGadgetPinned, opGadget])
    intro j hj; simp only [opGadgetAuxLen] at hj; interval_cases j
    rw [Nat.add_zero, ← h2, haq]
    linarith [abs_add_le (σ y') q, abs_of_pos hq0]
  | add3 =>
    have h2 : σ base + σ base = σ base := hsat (.addEq base base base) (by simp [opGadgetPinned])
    intro j hj; simp only [opGadgetAuxLen] at hj; interval_cases j
    rw [Nat.add_zero, show σ base = 0 by linarith, abs_zero]; linarith
  | add4 =>
    have h1 : σ x' + σ y' = σ base := hsat (.addEq x' y' base) (by simp [opGadgetPinned, opGadget])
    intro j hj; simp only [opGadgetAuxLen] at hj; interval_cases j
    rw [Nat.add_zero, ← h1]; linarith [abs_add_le (σ x') (σ y')]
  | mul3 =>
    exact fourProdGadget_box hsat
      (abs_prod_sum_le_six_q hq0 hq hx hy) (abs_prod_sum_le_six_q hq0 hq hz haq_abs)
  | mul4 =>
    exact fourProdGadget_box hsat
      (abs_prod_sum_le_six_q hq0 hq hx hy) (abs_prod_sum_le_six_q hq0 hq hz hw)
  | triv =>
    have h1 : σ base + σ base = σ base := hsat (.addEq base base base) (by simp [opGadgetPinned])
    intro j hj; simp only [opGadgetAuxLen] at hj; interval_cases j
    rw [Nat.add_zero, show σ base = 0 by linarith, abs_zero]; linarith

theorem opGadget_complete {q : ℝ} (hq0 : 0 < q) {σ : ℕ → ℝ} (op : CqOp)
    {x' y' z' w' aq base : ℕ}
    (hdom : x' < base ∧ y' < base ∧ z' < base ∧ w' < base ∧ aq < base)
    (haq : σ aq = q)
    (hop : (CqAtom.mk op x' y' z' w').SatisfiedBy q (fun i ↦ q⁻¹ * σ i)) :
    let σ' := writeSlice σ base (opGadgetVals q op (σ x') (σ y') (σ z') (σ w'))
    ∀ c ∈ opGadgetPinned op x' y' z' w' aq base, c.SatisfiedBy q σ' := by
  dsimp only
  have hq_ne : q ≠ 0 := hq0.ne'
  set vals := opGadgetVals q op (σ x') (σ y') (σ z') (σ w')
  have rx : writeSlice σ base vals x' = σ x' := writeSlice_outside _ _ _ (Or.inl hdom.1)
  have ry : writeSlice σ base vals y' = σ y' := writeSlice_outside _ _ _ (Or.inl hdom.2.1)
  have rz : writeSlice σ base vals z' = σ z' := writeSlice_outside _ _ _ (Or.inl hdom.2.2.1)
  have rw' : writeSlice σ base vals w' = σ w' := writeSlice_outside _ _ _ (Or.inl hdom.2.2.2.1)
  have raq : writeSlice σ base vals aq = q :=
    (writeSlice_outside _ _ _ (Or.inl hdom.2.2.2.2)).trans haq
  cases op with
  | eqxy =>
    simp only [CqAtom.satisfiedBy_iff, inv_eq_zero, hq_ne, mul_eq_mul_left_iff, or_false] at hop
    have rb : writeSlice σ base vals base = 0 := by
      simpa [vals, opGadgetVals] using writeSlice_get σ base vals (j :=
        0) (by simp [vals, opGadgetVals])
    intro c hc; simp only [opGadgetPinned, opGadget, List.mem_cons, List.not_mem_nil,
      or_false] at hc
    rcases hc with rfl | rfl <;> simp only [ShrunkConstraint.SatisfiedBy, rx, ry, rb] <;> linarith
  | scaleOneAdd =>
    simp only [CqAtom.satisfiedBy_iff] at hop
    have hxy : (1 + q) * σ x' = σ y' := by
      have := congrArg (q * ·) hop; field_simp at this; linarith
    have rb : writeSlice σ base vals base = σ y' + q := by
      simpa [vals, opGadgetVals] using writeSlice_get σ base vals (j :=
        0) (by simp [vals, opGadgetVals])
    intro c hc; simp only [opGadgetPinned, opGadget, List.mem_cons, List.not_mem_nil,
      or_false] at hc
    rcases hc with rfl | rfl <;>
      simp only [ShrunkConstraint.SatisfiedBy, rx, ry, raq, rb]; linarith
  | add3 =>
    simp only [CqAtom.satisfiedBy_iff] at hop
    have hxyz : σ x' + σ y' = σ z' := by
      have := congrArg (q * ·) hop; field_simp at this; linarith
    have rb : writeSlice σ base vals base = 0 := by
      simpa [vals, opGadgetVals] using writeSlice_get σ base vals (j :=
        0) (by simp [vals, opGadgetVals])
    intro c hc; simp only [opGadgetPinned, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simp only [ShrunkConstraint.SatisfiedBy, rx, ry, rz,
      rb] <;> linarith
  | add4 =>
    simp only [CqAtom.satisfiedBy_iff] at hop
    have hxyzw : σ x' + σ y' = σ z' + σ w' := by
      have := congrArg (q * ·) hop; field_simp at this; linarith
    have rb : writeSlice σ base vals base = σ x' + σ y' := by
      simpa [vals, opGadgetVals] using writeSlice_get σ base vals (j :=
        0) (by simp [vals, opGadgetVals])
    intro c hc; simp only [opGadgetPinned, opGadget, List.mem_cons, List.not_mem_nil,
      or_false] at hc
    rcases hc with rfl | rfl <;>
      simp only [ShrunkConstraint.SatisfiedBy, rx, ry, rz, rw', rb]; linarith
  | mul3 =>
    simp only [CqAtom.satisfiedBy_iff] at hop
    have hp : σ x' * σ y' = σ z' * σ aq := by
      rw [haq]; have := congrArg (q ^ 2 * ·) hop; field_simp at this; linarith
    simpa only [vals, opGadgetVals, opGadgetPinned, opGadget, haq] using
      fourProdGadget_complete (q := q) (σ := σ)
        ⟨hdom.1, hdom.2.1, hdom.2.2.1, hdom.2.2.2.2⟩ hp
  | mul4 =>
    simp only [CqAtom.satisfiedBy_iff] at hop
    have hp : σ x' * σ y' = σ z' * σ w' := by
      have := congrArg (q ^ 2 * ·) hop; field_simp at this; linarith
    simpa only [vals, opGadgetVals, opGadgetPinned, opGadget] using
      fourProdGadget_complete (q := q) (σ := σ)
        ⟨hdom.1, hdom.2.1, hdom.2.2.1, hdom.2.2.2.1⟩ hp
  | triv =>
    have rb : writeSlice σ base vals base = 0 := by
      simpa [vals, opGadgetVals] using writeSlice_get σ base vals (j :=
        0) (by simp [vals, opGadgetVals])
    intro c hc; simp only [opGadgetPinned, List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc; simp [ShrunkConstraint.SatisfiedBy, rb]

/-! ### Lemma 12 (`lem:constraintshrinking`, `main.tex` L500–617) -/

/-- Concrete shrunk constraint system on `74` variables (`0..3` inputs, `4` = `aq`, `5` = `2q`,
`6` = `q/2`, `7..38` four box gadgets, `39..43` op gadget) for `q ∈ (0, 1/2]`: uses `1` `eqQ`,
at most `31 ≤ 52` `addEq`, and at most `10 ≤ 18` `oneAddMul` (also used directly in Lemma 14). -/
def shrinkOpSmall (op : CqOp) : List ShrunkConstraint :=
  [ .eqQ 4,
    .addEq 4 4 5,
    .addEq 6 6 4 ] ++
  boxRangeGadget 0 5 6 7 ++
  boxRangeGadget 1 5 6 15 ++
  boxRangeGadget 2 5 6 23 ++
  boxRangeGadget 3 5 6 31 ++
  opGadgetPinned op 0 1 2 3 4 39

theorem shrinkOpSmall_wf (op : CqOp) :
    ∀ c ∈ shrinkOpSmall op, c.WellFormed 44 := by
  intro c hc
  simp only [shrinkOpSmall, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with (((((rfl | rfl | rfl) | h0) | h1) | h2) | h3) | hop
  · simp [ShrunkConstraint.WellFormed]
  · simp [ShrunkConstraint.WellFormed]
  · simp [ShrunkConstraint.WellFormed]
  · exact boxRangeGadget_wf (by omega) (by omega) (by omega) (by omega) c h0
  · exact boxRangeGadget_wf (by omega) (by omega) (by omega) (by omega) c h1
  · exact boxRangeGadget_wf (by omega) (by omega) (by omega) (by omega) c h2
  · exact boxRangeGadget_wf (by omega) (by omega) (by omega) (by omega) c h3
  · have hlen : opGadgetAuxLen op ≤ 5 := by cases op <;> decide
    exact opGadget_wf op (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c hop

theorem shrinkOpSmall_counts (op : CqOp) :
    (shrinkOpSmall op).countP ShrunkConstraint.isEqQ = 1 ∧
      (shrinkOpSmall op).countP ShrunkConstraint.isAddEq ≤ 31 ∧
      (shrinkOpSmall op).countP ShrunkConstraint.isOneAddMul ≤ 10 := by
  cases op <;> decide

theorem shrinkOpSmall_sound {q : ℝ} (hq0 : 0 < q) (op : CqOp) {σ : ℕ → ℝ}
    (hsat : ∀ c ∈ shrinkOpSmall op, c.SatisfiedBy q σ) :
    (∀ i : Fin 4, inRealBox (q⁻¹ * σ i.1)) ∧
      (CqAtom.mk op 0 1 2 3).SatisfiedBy q (fun i ↦ q⁻¹ * σ i) := by
  have haq : σ 4 = q := hsat (.eqQ 4) (by simp [shrinkOpSmall])
  have hq2 : σ 5 = 2 * q := by
    have : σ 4 + σ 4 = σ 5 := hsat (.addEq 4 4 5) (by simp [shrinkOpSmall])
    linarith
  have hqh : σ 6 = q / 2 := by
    have : σ 6 + σ 6 = σ 4 := hsat (.addEq 6 6 4) (by simp [shrinkOpSmall])
    linarith
  have hb0 := (boxRangeGadget_sound (x := 0) (q2 := 5) (qh := 6) (base := 7) hq0 hq2 hqh
    (fun c hc ↦ hsat c (by simp [shrinkOpSmall, hc]))).1
  have hb1 := (boxRangeGadget_sound (x := 1) (q2 := 5) (qh := 6) (base := 15) hq0 hq2 hqh
    (fun c hc ↦ hsat c (by simp [shrinkOpSmall, hc]))).1
  have hb2 := (boxRangeGadget_sound (x := 2) (q2 := 5) (qh := 6) (base := 23) hq0 hq2 hqh
    (fun c hc ↦ hsat c (by simp [shrinkOpSmall, hc]))).1
  have hb3 := (boxRangeGadget_sound (x := 3) (q2 := 5) (qh := 6) (base := 31) hq0 hq2 hqh
    (fun c hc ↦ hsat c (by simp [shrinkOpSmall, hc]))).1
  refine ⟨fun i ↦ by fin_cases i <;> assumption,
    opGadget_sound (base := 39) hq0 op haq (fun c hc ↦ hsat c (by simp [shrinkOpSmall, hc]))⟩

theorem shrinkOpSmall_complete {q : ℝ} (hq0 : 0 < q) (hq : q ≤ 1 / 2) (op : CqOp)
    (x : Fin 4 → RealBox)
    (hop : (CqAtom.mk op 0 1 2 3).SatisfiedBy q
      (fun i ↦ if h : i < 4 then (x ⟨i, h⟩).1 else 1)) :
    ∃ y : Fin 70 → ℝ, (∀ j : Fin 70, |y j| ≤ 6 * q) ∧
      ∀ c ∈ shrinkOpSmall op,
        c.SatisfiedBy q (extendFinZero (appendFin (fun i : Fin 4 ↦ q * (x i).1) y)) := by
  let σ₀ : ℕ → ℝ := fun i ↦ if h : i < 4 then q * (x ⟨i, h⟩).1 else 0
  let σ₁ := writeSlice σ₀ 4 [q, 2 * q, q / 2]
  let σ₂ := writeSlice σ₁ 7 (boxRangeVals (σ₁ 0) q)
  let σ₃ := writeSlice σ₂ 15 (boxRangeVals (σ₂ 1) q)
  let σ₄ := writeSlice σ₃ 23 (boxRangeVals (σ₃ 2) q)
  let σ₅ := writeSlice σ₄ 31 (boxRangeVals (σ₄ 3) q)
  let σ₆ := writeSlice σ₅ 39 (opGadgetVals q op (σ₅ 0) (σ₅ 1) (σ₅ 2) (σ₅ 3))
  let σ₇ := writeSlice σ₆ (39 + opGadgetAuxLen op) (List.replicate (74 - (39 +
    opGadgetAuxLen op)) 0)
  have hk1 (i : ℕ) (hi : i < 4) : σ₁ i = σ₀ i := writeSlice_outside _ _ _ (Or.inl hi)
  have hk2 (i : ℕ) (hi : i < 7) : σ₂ i = σ₁ i := writeSlice_outside _ _ _ (Or.inl hi)
  have hk3 (i : ℕ) (hi : i < 15) : σ₃ i = σ₂ i := writeSlice_outside _ _ _ (Or.inl hi)
  have hk4 (i : ℕ) (hi : i < 23) : σ₄ i = σ₃ i := writeSlice_outside _ _ _ (Or.inl hi)
  have hk5 (i : ℕ) (hi : i < 31) : σ₅ i = σ₄ i := writeSlice_outside _ _ _ (Or.inl hi)
  have hk6 (i : ℕ) (hi : i < 39) : σ₆ i = σ₅ i := writeSlice_outside _ _ _ (Or.inl hi)
  have hk7 (i : ℕ) (hi : i < 39 + opGadgetAuxLen op) : σ₇ i = σ₆ i :=
    writeSlice_outside _ _ _ (Or.inl hi)
  have hlen_op : opGadgetAuxLen op ≤ 5 := by cases op <;> decide
  have hx_val (i : ℕ) (hi : i < 4) : q⁻¹ * σ₀ i = (x ⟨i, hi⟩).1 := by
    dsimp only [σ₀]; rw [dite_eq_left hi]; field_simp [hq0.ne']
  have h1_4 : σ₁ 4 = q := by simpa [σ₁] using writeSlice_get σ₀ 4 [q, 2*q, q/2] (j := 0) (by simp)
  have h1_5 : σ₁ 5 = 2 * q := by
    simpa [σ₁] using writeSlice_get σ₀ 4 [q, 2*q, q/2] (j := 1) (by simp)
  have h1_6 : σ₁ 6 = q / 2 := by
    simpa [σ₁] using writeSlice_get σ₀ 4 [q, 2*q, q/2] (j := 2) (by simp)
  have hbase_sat : ∀ c ∈ ([.eqQ 4, .addEq 4 4 5, .addEq 6 6 4] : List ShrunkConstraint),
      c.SatisfiedBy q σ₁ := by
    intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;>
      simp only [ShrunkConstraint.SatisfiedBy, h1_4, h1_5, h1_6] <;> ring
  have hs2 : ∀ c ∈ boxRangeGadget 0 5 6 7, c.SatisfiedBy q σ₂ :=
    boxRangeGadget_complete (by omega) hq0 h1_5 h1_6
      (by rw [hk1 0 (by omega), hx_val 0 (by omega)]; exact (x 0).2)
  have hs3 : ∀ c ∈ boxRangeGadget 1 5 6 15, c.SatisfiedBy q σ₃ :=
    boxRangeGadget_complete (by omega) hq0
      (by rw [hk2 5 (by omega), h1_5]) (by rw [hk2 6 (by omega), h1_6])
      (by rw [hk2 1 (by omega), hk1 1 (by omega), hx_val 1 (by omega)]; exact (x 1).2)
  have hs4 : ∀ c ∈ boxRangeGadget 2 5 6 23, c.SatisfiedBy q σ₄ :=
    boxRangeGadget_complete (by omega) hq0
      (by rw [hk3 5 (by omega), hk2 5 (by omega), h1_5])
      (by rw [hk3 6 (by omega), hk2 6 (by omega), h1_6])
      (by rw [hk3 2 (by omega), hk2 2 (by omega), hk1 2 (by omega), hx_val 2 (by omega)]
          exact (x 2).2)
  have hs5 : ∀ c ∈ boxRangeGadget 3 5 6 31, c.SatisfiedBy q σ₅ :=
    boxRangeGadget_complete (by omega) hq0
      (by rw [hk4 5 (by omega), hk3 5 (by omega), hk2 5 (by omega), h1_5])
      (by rw [hk4 6 (by omega), hk3 6 (by omega), hk2 6 (by omega), h1_6])
      (by rw [hk4 3 (by omega), hk3 3 (by omega), hk2 3 (by omega), hk1 3 (by omega),
            hx_val 3 (by omega)]; exact (x 3).2)
  have hs5_in (i : Fin 4) : q⁻¹ * σ₅ i.1 = (x i).1 := by
    have hi : i.1 < 4 := i.2
    rw [hk5 _ (by omega), hk4 _ (by omega), hk3 _ (by omega), hk2 _ (by omega), hk1 _ hi,
      hx_val i.1 hi]
  have hs5_4 : σ₅ 4 = q := by
    rw [hk5 _ (by omega), hk4 _ (by omega), hk3 _ (by omega), hk2 _ (by omega), h1_4]
  have hop5 : (CqAtom.mk op 0 1 2 3).SatisfiedBy q (fun i ↦ q⁻¹ * σ₅ i) := by
    have h0 := hs5_in 0; have h1 := hs5_in 1; have h2 := hs5_in 2; have h3 := hs5_in 3
    cases op <;> simp only [CqAtom.satisfiedBy_iff] at hop ⊢ <;> simp_all
  have hs6 : ∀ c ∈ opGadgetPinned op 0 1 2 3 4 39, c.SatisfiedBy q σ₆ :=
    opGadget_complete hq0 op (by omega) hs5_4 hop5
  have hall6 : ∀ c ∈ shrinkOpSmall op, c.SatisfiedBy q σ₆ := by
    intro c hc
    simp only [shrinkOpSmall, List.mem_append] at hc
    rcases hc with (((((hb | hb0) | hb1) | hb2) | hb3) | h_op)
    · have hwf : c.WellFormed 7 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl <;> simp [ShrunkConstraint.WellFormed]
      refine sat_of_wf_eq hwf (fun i hi ↦ ?_) (hbase_sat c hb)
      rw [hk6 _ (by omega), hk5 _ (by omega), hk4 _ (by omega), hk3 _ (by omega), hk2 _ hi]
    · have hwf := boxRangeGadget_wf (N := 15) (by omega) (by omega) (by omega) (by omega) c hb0
      refine sat_of_wf_eq hwf (fun i hi ↦ ?_) (hs2 c hb0)
      rw [hk6 _ (by omega), hk5 _ (by omega), hk4 _ (by omega), hk3 _ hi]
    · have hwf := boxRangeGadget_wf (N := 23) (by omega) (by omega) (by omega) (by omega) c hb1
      refine sat_of_wf_eq hwf (fun i hi ↦ ?_) (hs3 c hb1)
      rw [hk6 _ (by omega), hk5 _ (by omega), hk4 _ hi]
    · have hwf := boxRangeGadget_wf (N := 31) (by omega) (by omega) (by omega) (by omega) c hb2
      refine sat_of_wf_eq hwf (fun i hi ↦ ?_) (hs4 c hb2)
      rw [hk6 _ (by omega), hk5 _ hi]
    · have hwf := boxRangeGadget_wf (N := 39) (by omega) (by omega) (by omega) (by omega) c hb3
      exact sat_of_wf_eq hwf (fun i hi ↦ (hk6 i hi).symm) (hs5 c hb3)
    · exact hs6 c h_op
  have hall7 : ∀ c ∈ shrinkOpSmall op, c.SatisfiedBy q σ₇ := fun c hc ↦ by
    refine sat_of_wf_eq (N := 39 + opGadgetAuxLen op) ?_ (fun i hi ↦ (hk7 i hi).symm) (hall6 c hc)
    simp only [shrinkOpSmall, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with (((((rfl | rfl | rfl) | h0) | h1) | h2) | h3) | h_op
    · simp only [ShrunkConstraint.WellFormed]; omega
    · simp only [ShrunkConstraint.WellFormed]; omega
    · simp only [ShrunkConstraint.WellFormed]; omega
    · exact boxRangeGadget_wf (by omega) (by omega) (by omega) (by omega) c h0
    · exact boxRangeGadget_wf (by omega) (by omega) (by omega) (by omega) c h1
    · exact boxRangeGadget_wf (by omega) (by omega) (by omega) (by omega) c h2
    · exact boxRangeGadget_wf (by omega) (by omega) (by omega) (by omega) c h3
    · exact opGadget_wf op (by omega) (by omega) (by omega) (by omega) (by omega) le_rfl c h_op
  refine ⟨fun j ↦ σ₇ (4 + j.1), ?_, ?_⟩
  · have h7_4 : σ₇ 4 = q := hall7 (.eqQ 4) (by simp [shrinkOpSmall])
    have h7_5 : σ₇ 5 = 2 * q := by
      have : σ₇ 4 + σ₇ 4 = σ₇ 5 := hall7 (.addEq 4 4 5) (by simp [shrinkOpSmall]); linarith
    have h7_6 : σ₇ 6 = q / 2 := by
      have : σ₇ 6 + σ₇ 6 = σ₇ 4 := hall7 (.addEq 6 6 4) (by simp [shrinkOpSmall]); linarith
    have h7_in_eq (i : Fin 4) : σ₇ i.1 = q * (x i).1 := by
      have hi : i.1 < 4 := i.2
      rw [hk7 _ (by omega), hk6 _ (by omega), hk5 _ (by omega), hk4 _ (by omega),
        hk3 _ (by omega), hk2 _ (by omega), hk1 _ hi]
      dsimp only [σ₀]; exact dite_eq_left hi
    have h7_in (i : Fin 4) : |σ₇ i.1| ≤ 2 * q := by
      rw [h7_in_eq i, abs_of_pos (mul_pos hq0 (x i).pos)]
      have := (x i).2.2; nlinarith
    intro j
    dsimp only
    by_cases hj3 : j.1 < 3
    · have : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 := by omega
      rcases this with hj | hj | hj
      · rw [hj, Nat.add_zero, h7_4, abs_of_pos hq0]; linarith
      · rw [hj, show 4 + 1 = 5 from rfl, h7_5, abs_of_pos (by linarith)]; linarith
      · rw [hj, show 4 + 2 = 6 from rfl, h7_6, abs_of_pos (by linarith)]; linarith
    by_cases hj11 : j.1 < 11
    · have := boxRangeGadget_aux_le (x := 0) (q2 := 5) (qh := 6) (base := 7) hq0 hq h7_5 h7_6
        (fun c hc ↦ hall7 c (by simp [shrinkOpSmall, hc])) (j.1 - 3) (by omega)
      rwa [show 7 + (j.1 - 3) = 4 + j.1 by omega] at this
    by_cases hj19 : j.1 < 19
    · have := boxRangeGadget_aux_le (x := 1) (q2 := 5) (qh := 6) (base := 15) hq0 hq h7_5 h7_6
        (fun c hc ↦ hall7 c (by simp [shrinkOpSmall, hc])) (j.1 - 11) (by omega)
      rwa [show 15 + (j.1 - 11) = 4 + j.1 by omega] at this
    by_cases hj27 : j.1 < 27
    · have := boxRangeGadget_aux_le (x := 2) (q2 := 5) (qh := 6) (base := 23) hq0 hq h7_5 h7_6
        (fun c hc ↦ hall7 c (by simp [shrinkOpSmall, hc])) (j.1 - 19) (by omega)
      rwa [show 23 + (j.1 - 19) = 4 + j.1 by omega] at this
    by_cases hj35 : j.1 < 35
    · have := boxRangeGadget_aux_le (x := 3) (q2 := 5) (qh := 6) (base := 31) hq0 hq h7_5 h7_6
        (fun c hc ↦ hall7 c (by simp [shrinkOpSmall, hc])) (j.1 - 27) (by omega)
      rwa [show 31 + (j.1 - 27) = 4 + j.1 by omega] at this
    by_cases hjop : j.1 < 35 + opGadgetAuxLen op
    · have := opGadget_aux_le (x' := 0) (y' := 1) (z' := 2) (w' := 3) (aq := 4) (base := 39)
        hq0 hq op h7_4 (h7_in 0) (h7_in 1) (h7_in 2) (h7_in 3)
        (fun c hc ↦ hall7 c (by simp [shrinkOpSmall, hc])) (j.1 - 35) (by omega)
      rwa [show 39 + (j.1 - 35) = 4 + j.1 by omega] at this
    · have h0 : σ₇ (4 + j.1) = 0 := by
        let k := 4 + j.1 - (39 + opGadgetAuxLen op)
        have hjl : j.1 < 70 := j.2
        have hk : k < (List.replicate (74 - (39 + opGadgetAuxLen op)) (0 : ℝ)).length := by
          simp only [List.length_replicate]; omega
        have hws := writeSlice_get σ₆ (39 + opGadgetAuxLen op)
          (List.replicate (74 - (39 + opGadgetAuxLen op)) (0 : ℝ)) hk
        rw [List.getElem_replicate] at hws
        rwa [show (39 + opGadgetAuxLen op) + k = 4 + j.1 by omega] at hws
      rw [h0, abs_zero]; linarith
  · have hmatch : ∀ i < 44, σ₇ i =
        extendFinZero (appendFin (fun i : Fin 4 ↦ q * (x i).1)
          (fun j : Fin 70 ↦ σ₇ (4 + j.1))) i := by
      intro i hi
      rw [extendFinZero_lt _ (by omega : i < 74)]
      by_cases hi4 : i < 4
      · rw [appendFin, dite_eq_left hi4]
        have hi' : i = (⟨i, hi4⟩ : Fin 4).1 := rfl
        have heq : σ₇ i = q * (x ⟨i, hi4⟩).1 := by
          rw [hk7 _ (by omega), hk6 _ (by omega), hk5 _ (by omega), hk4 _ (by omega),
            hk3 _ (by omega), hk2 _ (by omega), hk1 _ hi4]
          dsimp only [σ₀]; exact dite_eq_left hi4
        exact heq
      · rw [appendFin, dite_eq_right hi4]; dsimp only; congr 1; omega
    exact fun c hc ↦ sat_of_wf_eq (shrinkOpSmall_wf op c hc) hmatch (hall7 c hc)

/-- Scaling gadget `(1 + s) * (1 + uhat) = 1 + (u + s)`, enforcing `uhat = u / (1 + s)` for any
`1 + s ≠ 0` (2 aux vars `tmp = base`, `uhat = base + 1`; 1 `addEq`, 1 `oneAddMul`). -/
private def scaleByInvGadget (u s base : ℕ) : List ShrunkConstraint :=
  [.addEq u s base, .oneAddMul s (base + 1) base]

/-- Shrunk constraint system on `74` variables for `q > 1/2`, using `s = √(1 + 4q) - 1`:
`4 = q`, `5 = 2q`, `6 = s`, `7..8` scale `q ↦ qh = q/(1+s)`, `9..15` (with `7` wait: `4=q, 5=2q,
6=s, 55=4q`, `7..8` `qh`, `56..63` `xh0..xh3`, `14=2*qh, 15=qh/2`, `16..47` four box gadgets,
`48..54` op gadget). Let us lay out variables consecutively:
`4=aq, 5=2q, 6=4q, 7=s, 8=tq, 9=qh, 10..17=(tx_i, xh_i), 18=2*qh, 19=qh/2, 20..51=box, 52..58=op`.
Total: `59 ≤ 74` variables, `1` `eqQ`, `≤ 38 ≤ 52` `addEq`, `≤ 17 ≤ 18` `oneAddMul`! -/
private def shrinkOpLarge (op : CqOp) : List ShrunkConstraint :=
  [ .eqQ 4,
    .addEq 4 4 5,
    .addEq 5 5 6,
    .oneAddMul 7 7 6 ] ++
  scaleByInvGadget 4 7 8 ++
  scaleByInvGadget 0 7 10 ++
  scaleByInvGadget 1 7 12 ++
  scaleByInvGadget 2 7 14 ++
  scaleByInvGadget 3 7 16 ++
  [ .addEq 9 9 18,
    .addEq 19 19 9 ] ++
  boxRangeGadget 11 18 19 20 ++
  boxRangeGadget 13 18 19 28 ++
  boxRangeGadget 15 18 19 36 ++
  boxRangeGadget 17 18 19 44 ++
  match op with
  | .eqxy => [.addEq 0 52 1, .addEq 1 52 0]
  | .add3 => [.addEq 0 1 2]
  | .add4 => [.addEq 0 1 52, .addEq 2 3 52]
  | .mul3 => fourProdGadget 11 13 15 9 52
  | .mul4 => fourProdGadget 11 13 15 17 52
  | .scaleOneAdd =>
      [.addEq 0 52 1] ++
      scaleByInvGadget 52 7 53 ++
      scaleByInvGadget 54 7 55 ++
      [.oneAddMul 9 11 57, .addEq 58 9 57, .addEq 56 11 58]
  | .triv => []

private lemma shrinkOpLarge_counts (op : CqOp) :
    (shrinkOpLarge op).countP ShrunkConstraint.isEqQ ≤ 1 ∧
      (shrinkOpLarge op).countP ShrunkConstraint.isAddEq ≤ 52 ∧
      (shrinkOpLarge op).countP ShrunkConstraint.isOneAddMul ≤ 18 := by
  cases op <;> decide

private lemma scaleByInv_sound {q : ℝ} {σ : ℕ → ℝ} {u s base : ℕ} (hs : 1 + σ s ≠ 0)
    (h : ∀ c ∈ scaleByInvGadget u s base, c.SatisfiedBy q σ) :
    σ (base + 1) = σ u / (1 + σ s) := by
  have h1 : σ u + σ s = σ base := h (.addEq u s base) (by simp [scaleByInvGadget])
  have h2 : (1 + σ s) * (1 + σ (base + 1)) = 1 + σ base :=
    h (.oneAddMul s (base + 1) base) (by simp [scaleByInvGadget])
  rw [eq_div_iff hs]; linarith

private lemma shrinkOpLarge_sound {q : ℝ} (hq0 : 0 < q) (op : CqOp) {σ : ℕ → ℝ}
    (hsat : ∀ c ∈ shrinkOpLarge op, c.SatisfiedBy q σ) :
    (∀ i : Fin 4, inRealBox (q⁻¹ * σ i.1)) ∧
      (CqAtom.mk op 0 1 2 3).SatisfiedBy q (fun i ↦ q⁻¹ * σ i) := by
  have hq_ne : q ≠ 0 := hq0.ne'
  have h4 : σ 4 = q := hsat (.eqQ 4) (by simp [shrinkOpLarge])
  have h5 : σ 5 = 2 * q := by
    have : σ 4 + σ 4 = σ 5 := hsat (.addEq 4 4 5) (by simp [shrinkOpLarge]); linarith
  have h6 : σ 6 = 4 * q := by
    have : σ 5 + σ 5 = σ 6 := hsat (.addEq 5 5 6) (by simp [shrinkOpLarge]); linarith
  have h7sq : (1 + σ 7) ^ 2 = 1 + 4 * q := by
    have : (1 + σ 7) * (1 + σ 7) = 1 + σ 6 := hsat (.oneAddMul 7 7 6) (by simp [shrinkOpLarge])
    linarith
  have hs_ne : 1 + σ 7 ≠ 0 := fun h0 ↦ by rw [h0] at h7sq; linarith
  -- Replace `σ 7` sign transparently: if `1 + σ 7 < 0`, note `boxRangeGadget` applies to `-σ`!
  have h9 : σ 9 = q / (1 + σ 7) :=
    h4 ▸ scaleByInv_sound hs_ne (fun c hc ↦ hsat c (by simp [shrinkOpLarge, hc]))
  have h11 : σ 11 = σ 0 / (1 + σ 7) :=
    scaleByInv_sound hs_ne (fun c hc ↦ hsat c (by simp [shrinkOpLarge, hc]))
  have h13 : σ 13 = σ 1 / (1 + σ 7) :=
    scaleByInv_sound hs_ne (fun c hc ↦ hsat c (by simp [shrinkOpLarge, hc]))
  have h15 : σ 15 = σ 2 / (1 + σ 7) :=
    scaleByInv_sound hs_ne (fun c hc ↦ hsat c (by simp [shrinkOpLarge, hc]))
  have h17 : σ 17 = σ 3 / (1 + σ 7) :=
    scaleByInv_sound hs_ne (fun c hc ↦ hsat c (by simp [shrinkOpLarge, hc]))
  have h18 : σ 18 = 2 * σ 9 := by
    have : σ 9 + σ 9 = σ 18 := hsat (.addEq 9 9 18) (by simp [shrinkOpLarge]); linarith
  have h19 : σ 19 = σ 9 / 2 := by
    have : σ 19 + σ 19 = σ 9 := hsat (.addEq 19 19 9) (by simp [shrinkOpLarge]); linarith
  have hbox_gen {xh base : ℕ} (hxh : σ xh = σ ((xh - 11) / 2) / (1 + σ 7))
      (hb : ∀ c ∈ boxRangeGadget xh 18 19 base, c.SatisfiedBy q σ) :
      inRealBox (q⁻¹ * σ ((xh - 11) / 2)) := by
    have ha : σ xh + σ base = σ 18 := hb (.addEq xh base 18) (by simp [boxRangeGadget])
    have hbv : σ 19 + σ (base + 1) = σ xh := hb (.addEq 19 (base + 1) xh) (by simp [boxRangeGadget])
    obtain ⟨hprod, -⟩ := fourProdGadget_sound
      (u₁ := base) (u₂ := base + 1) (u₃ := base + 2) (u₄ := base + 2) (base := base + 3)
      (fun c hc ↦ hb c (by simp [boxRangeGadget, hc]))
    set v := q⁻¹ * σ ((xh - 11) / 2)
    have hxv : σ xh = v * σ 9 := by simp only [v, hxh, h9]; field_simp
    have hnn : 0 ≤ σ 9 ^ 2 * ((2 - v) * (v - 1 / 2)) := by
      have heq : σ 9 ^ 2 * ((2 - v) * (v - 1 / 2)) = σ (base + 2) ^ 2 := by
        calc σ 9 ^ 2 * ((2 - v) * (v - 1 / 2))
            = (2 * σ 9 - v * σ 9) * (v * σ 9 - σ 9 / 2) := by ring
          _ = σ base * σ (base + 1) := by rw [← hxv]; congr 1 <;> linarith
          _ = σ (base + 2) ^ 2 := by rw [hprod, sq]
      rw [heq]; exact sq_nonneg _
    have h9sq : 0 < σ 9 ^ 2 := sq_pos_of_ne_zero (by rw [h9]; exact div_ne_zero hq_ne hs_ne)
    have hfac : 0 ≤ (2 - v) * (v - 1 / 2) := nonneg_of_mul_nonneg_right hnn h9sq
    refine ⟨?_, ?_⟩
    · by_contra hlt; push Not at hlt
      linarith [mul_neg_of_pos_of_neg (by linarith : 0 < 2 - v) (by linarith : v - 1 / 2 < 0)]
    · by_contra hlt; push Not at hlt
      linarith [mul_neg_of_neg_of_pos (by linarith : 2 - v < 0) (by linarith : 0 < v - 1 / 2)]
  have hb0 := hbox_gen (xh := 11) (base := 20) h11
    (fun c hc ↦ hsat c (by simp [shrinkOpLarge, hc]))
  have hb1 := hbox_gen (xh := 13) (base := 28) h13
    (fun c hc ↦ hsat c (by simp [shrinkOpLarge, hc]))
  have hb2 := hbox_gen (xh := 15) (base := 36) h15
    (fun c hc ↦ hsat c (by simp [shrinkOpLarge, hc]))
  have hb3 := hbox_gen (xh := 17) (base := 44) h17
    (fun c hc ↦ hsat c (by simp [shrinkOpLarge, hc]))
  refine ⟨fun i ↦ by fin_cases i <;> simpa using ‹_›, ?_⟩
  cases op with
  | eqxy =>
    have e1 : σ 0 + σ 52 = σ 1 := hsat (.addEq 0 52 1) (by simp [shrinkOpLarge])
    have e2 : σ 1 + σ 52 = σ 0 := hsat (.addEq 1 52 0) (by simp [shrinkOpLarge])
    simp only [CqAtom.satisfiedBy_iff]; rw [show σ 0 = σ 1 by linarith]
  | add3 =>
    have e1 : σ 0 + σ 1 = σ 2 := hsat (.addEq 0 1 2) (by simp [shrinkOpLarge])
    simp only [CqAtom.satisfiedBy_iff]; rw [← mul_add, e1]
  | add4 =>
    have e1 : σ 0 + σ 1 = σ 52 := hsat (.addEq 0 1 52) (by simp [shrinkOpLarge])
    have e2 : σ 2 + σ 3 = σ 52 := hsat (.addEq 2 3 52) (by simp [shrinkOpLarge])
    simp only [CqAtom.satisfiedBy_iff]; rw [← mul_add, ← mul_add, e1, e2]
  | mul3 =>
    obtain ⟨hp, -⟩ := fourProdGadget_sound (u₁ := 11) (u₂ := 13) (u₃ := 15) (u₄ := 9) (base := 52)
      (fun c hc ↦ hsat c (by simp [shrinkOpLarge, hc]))
    rw [h11, h13, h15, h9] at hp
    simp only [CqAtom.satisfiedBy_iff]; field_simp at hp ⊢; linarith
  | mul4 =>
    obtain ⟨hp, -⟩ := fourProdGadget_sound (u₁ := 11) (u₂ := 13) (u₃ := 15) (u₄ := 17) (base := 52)
      (fun c hc ↦ hsat c (by simp [shrinkOpLarge, hc]))
    rw [h11, h13, h15, h17] at hp
    simp only [CqAtom.satisfiedBy_iff]; field_simp at hp ⊢; linarith
  | scaleOneAdd =>
    have hd : σ 0 + σ 52 = σ 1 := hsat (.addEq 0 52 1) (by simp [shrinkOpLarge])
    have h54 : σ 54 = σ 52 / (1 + σ 7) :=
      scaleByInv_sound hs_ne (fun c hc ↦ hsat c (by simp [shrinkOpLarge, hc]))
    have h56 : σ 56 = σ 54 / (1 + σ 7) :=
      scaleByInv_sound hs_ne (fun c hc ↦ hsat c (by simp [shrinkOpLarge, hc]))
    have m1 : (1 + σ 9) * (1 + σ 11) = 1 + σ 57 :=
      hsat (.oneAddMul 9 11 57) (by simp [shrinkOpLarge])
    have m2 : σ 58 + σ 9 = σ 57 := hsat (.addEq 58 9 57) (by simp [shrinkOpLarge])
    have m3 : σ 56 + σ 11 = σ 58 := hsat (.addEq 56 11 58) (by simp [shrinkOpLarge])
    have hprod : σ 56 = σ 9 * σ 11 := by linarith
    rw [h56, h54, h9, h11] at hprod
    have hd_eq : σ 52 = q * σ 0 := by field_simp at hprod; linarith
    simp only [CqAtom.satisfiedBy_iff]; field_simp; linarith
  | triv => trivial

private lemma shrinkOpLarge_fourProd_le {q qh : ℝ} (hqh_lt : qh < q) (hqh_sq : qh ^ 2 ≤ q / 4)
    {u₁ u₂ u₃ u₄ : ℝ} (h1 : 0 ≤ u₁ ∧ u₁ ≤ 2 * qh) (h2 : 0 ≤ u₂ ∧ u₂ ≤ 2 * qh)
    (h3 : 0 ≤ u₃ ∧ u₃ ≤ 2 * qh) (h4 : 0 ≤ u₄ ∧ u₄ ≤ 2 * qh) :
    ∀ z ∈ fourProdVals u₁ u₂ u₃ u₄, |z| ≤ 6 * q := by
  have p12 : 0 ≤ u₁ * u₂ ∧ u₁ * u₂ ≤ q := ⟨mul_nonneg h1.1 h2.1, by nlinarith⟩
  have p34 : 0 ≤ u₃ * u₄ ∧ u₃ * u₄ ≤ q := ⟨mul_nonneg h3.1 h4.1, by nlinarith⟩
  intro z hz
  simp only [fourProdVals, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl <;>
    (rw [abs_of_nonneg (by linarith)]; linarith)

private lemma shrinkOpLarge_boxRange_le {q qh v : ℝ} (hqh0 : 0 < qh) (hqh_lt : qh < q)
    (hqh_sq : qh ^ 2 ≤ q / 4) (hv : inRealBox v) :
    ∀ z ∈ boxRangeVals (qh * v) qh, |z| ≤ 6 * q := by
  have h1 := hv.1; have h2 := hv.2
  have ha : 0 ≤ 2 * qh - qh * v ∧ 2 * qh - qh * v ≤ 2 * qh := ⟨by nlinarith, by nlinarith⟩
  have hb : 0 ≤ qh * v - qh / 2 ∧ qh * v - qh / 2 ≤ 2 * qh := ⟨by nlinarith, by nlinarith⟩
  have hr : 0 ≤ Real.sqrt ((2 * qh - qh * v) * (qh * v - qh / 2)) ∧
      Real.sqrt ((2 * qh - qh * v) * (qh * v - qh / 2)) ≤ 2 * qh :=
    ⟨Real.sqrt_nonneg _, Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩⟩
  intro z hz
  simp only [boxRangeVals, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with (rfl | rfl | rfl) | hfp
  · rw [abs_of_nonneg ha.1]; linarith
  · rw [abs_of_nonneg hb.1]; linarith
  · rw [abs_of_nonneg hr.1]; linarith
  · exact shrinkOpLarge_fourProd_le hqh_lt hqh_sq ha hb hr hr z hfp

private lemma shrinkOpLarge_complete {q : ℝ} (hq : 1 / 2 < q) (op : CqOp)
    (x : Fin 4 → RealBox)
    (hop : (CqAtom.mk op 0 1 2 3).SatisfiedBy q
      (fun i ↦ if h : i < 4 then (x ⟨i, h⟩).1 else 1)) :
    ∃ y : Fin 70 → ℝ, (∀ j : Fin 70, |y j| ≤ 6 * q) ∧
      ∀ c ∈ shrinkOpLarge op,
        c.SatisfiedBy q (extendFinZero (appendFin (fun i : Fin 4 ↦ q * (x i).1) y)) := by
  have hq0 : 0 < q := by linarith
  let S : ℝ := Real.sqrt (1 + 4 * q)
  have hS2 : S ^ 2 = 1 + 4 * q := Real.sq_sqrt (by linarith)
  have hS_gt1 : 1 < S := by
    have : (1 : ℝ) ^ 2 < S ^ 2 := by rw [hS2]; linarith
    nlinarith [Real.sqrt_nonneg (1 + 4 * q)]
  have hS_pos : 0 < S := by linarith
  let s : ℝ := S - 1
  have hs_pos : 0 < s := by linarith
  have hs_le : s ≤ 4 * q := by nlinarith
  have hS_mul : 1 + s = S := by dsimp only [s]; ring
  let qh : ℝ := q / S
  have hqh_pos : 0 < qh := div_pos hq0 hS_pos
  have hqh_lt_q : qh < q := div_lt_self hq0 hS_gt1
  have hqh_sq : qh ^ 2 ≤ q / 4 := by
    dsimp only [qh]; rw [div_pow, hS2, div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  let x' (i : Fin 4) : ℝ := q * (x i).1
  let xh (i : Fin 4) : ℝ := x' i / S
  have hxh_eq (i : Fin 4) : xh i = qh * (x i).1 := by dsimp only [xh, x', qh]; ring
  have hxh_bound (i : Fin 4) : 0 ≤ xh i ∧ xh i ≤ 2 * qh ∧ xh i ≤ 2 * q := by
    rw [hxh_eq i]
    have h1 := (x i).2.1; have h2 := (x i).2.2
    exact ⟨by positivity, by nlinarith, by nlinarith⟩
  have hfp4_le {u₁ u₂ u₃ u₄ : ℝ} (h1 : 0 ≤ u₁ ∧ u₁ ≤ 2 * qh) (h2 : 0 ≤ u₂ ∧ u₂ ≤ 2 * qh)
      (h3 : 0 ≤ u₃ ∧ u₃ ≤ 2 * qh) (h4 : 0 ≤ u₄ ∧ u₄ ≤ 2 * qh) :
      ∀ z ∈ fourProdVals u₁ u₂ u₃ u₄, |z| ≤ 6 * q :=
    shrinkOpLarge_fourProd_le hqh_lt_q hqh_sq h1 h2 h3 h4
  have hbr_le (i : Fin 4) : ∀ z ∈ boxRangeVals (xh i) qh, |z| ≤ 6 * q := by
    rw [hxh_eq i]; exact shrinkOpLarge_boxRange_le hqh_pos hqh_lt_q hqh_sq (x i).2
  let header : List ℝ :=
    [q, 2 * q, 4 * q, s, q + s, qh,
     x' 0 + s, xh 0, x' 1 + s, xh 1, x' 2 + s, xh 2, x' 3 + s, xh 3,
     2 * qh, qh / 2] ++
    boxRangeVals (xh 0) qh ++ boxRangeVals (xh 1) qh ++
    boxRangeVals (xh 2) qh ++ boxRangeVals (xh 3) qh
  let d' : ℝ := x' 1 - x' 0
  let dhat : ℝ := d' / S
  let ddhat : ℝ := dhat / S
  let opTail : List ℝ :=
    match op with
    | .eqxy | .add3 | .triv => [0]
    | .add4 => [x' 0 + x' 1]
    | .mul3 => fourProdVals (xh 0) (xh 1) (xh 2) qh
    | .mul4 => fourProdVals (xh 0) (xh 1) (xh 2) (xh 3)
    | .scaleOneAdd =>
        [d', d' + s, dhat, dhat + s, ddhat, qh * xh 0 + qh + xh 0, qh * xh 0 + xh 0]
  have hhead_len : header.length = 48 := rfl
  have htail_len : opTail.length ≤ 7 := by cases op <;> simp [opTail, fourProdVals]
  let allAux : List ℝ := header ++ opTail ++ List.replicate (70 - (header.length + opTail.length)) 0
  have hall_len : allAux.length = 70 := by
    simp only [allAux, List.length_append, List.length_replicate, hhead_len]; omega
  refine ⟨fun j ↦ allAux[j.1]'(by omega), ?_, ?_⟩
  · intro j
    have hmem : allAux[j.1]'(by omega) ∈ allAux := List.getElem_mem _
    dsimp only; generalize allAux[j.1]'(by omega) = v at hmem ⊢
    simp only [allAux, List.mem_append, List.mem_replicate] at hmem
    clear allAux hall_len hhead_len htail_len
    have hx'_b (i : Fin 4) : 0 ≤ x' i ∧ x' i ≤ 2 * q :=
      ⟨mul_nonneg hq0.le (x i).pos.le, by have := (x i).2.2; dsimp only [x']; nlinarith⟩
    rcases hmem with (hh | ht) | ⟨_, rfl⟩
    · clear opTail
      simp only [header, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hh
      clear header
      rcases hh with ((((h16 | b0) | b1) | b2) | b3)
      · have hnn_le {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 6 * q) : |z| ≤ 6 * q := by
          rwa [abs_of_nonneg h0]
        have p0 := hx'_b 0; have p1 := hx'_b 1; have p2 := hx'_b 2; have p3 := hx'_b 3
        have b0' := hxh_bound 0; have b1' := hxh_bound 1
        have b2' := hxh_bound 2; have b3' := hxh_bound 3
        rcases h16 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl
        · exact hnn_le hq0.le (by linarith)
        · exact hnn_le (by linarith) (by linarith)
        · exact hnn_le (by linarith) (by linarith)
        · exact hnn_le hs_pos.le (by linarith)
        · exact hnn_le (add_nonneg hq0.le hs_pos.le) (by linarith)
        · exact hnn_le hqh_pos.le (by linarith)
        · exact hnn_le (add_nonneg p0.1 hs_pos.le) (by linarith)
        · exact hnn_le b0'.1 (by linarith)
        · exact hnn_le (add_nonneg p1.1 hs_pos.le) (by linarith)
        · exact hnn_le b1'.1 (by linarith)
        · exact hnn_le (add_nonneg p2.1 hs_pos.le) (by linarith)
        · exact hnn_le b2'.1 (by linarith)
        · exact hnn_le (add_nonneg p3.1 hs_pos.le) (by linarith)
        · exact hnn_le b3'.1 (by linarith)
        · exact hnn_le (by linarith) (by linarith)
        · exact hnn_le (by linarith) (by linarith)
      · exact hbr_le 0 _ b0
      · exact hbr_le 1 _ b1
      · exact hbr_le 2 _ b2
      · exact hbr_le 3 _ b3
    · clear header hbr_le
      cases op <;> simp only [opTail] at ht <;> clear opTail
      case mul3 =>
        exact hfp4_le ⟨(hxh_bound 0).1, (hxh_bound 0).2.1⟩
          ⟨(hxh_bound 1).1, (hxh_bound 1).2.1⟩ ⟨(hxh_bound 2).1, (hxh_bound 2).2.1⟩
          ⟨hqh_pos.le, by linarith⟩ _ ht
      case mul4 =>
        exact hfp4_le ⟨(hxh_bound 0).1, (hxh_bound 0).2.1⟩
          ⟨(hxh_bound 1).1, (hxh_bound 1).2.1⟩ ⟨(hxh_bound 2).1, (hxh_bound 2).2.1⟩
          ⟨(hxh_bound 3).1, (hxh_bound 3).2.1⟩ _ ht
      case add4 =>
        simp only [List.mem_singleton] at ht; rw [ht]
        have p0 := hx'_b 0; have p1 := hx'_b 1
        rw [abs_of_nonneg (by linarith)]; linarith
      case scaleOneAdd =>
        have hnn_le {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 6 * q) : |z| ≤ 6 * q := by
          rwa [abs_of_nonneg h0]
        have hop' : (1 + q) * (x 0).1 = (x 1).1 := by simpa [CqAtom.satisfiedBy_iff] using hop
        have hd0 : 0 ≤ d' := by
          have : d' = q * q * (x 0).1 := by dsimp only [d', x']; rw [← hop']; ring
          rw [this]; exact mul_nonneg (mul_nonneg hq0.le hq0.le) (x 0).pos.le
        have hd_le : d' ≤ 2 * q := by have p0 := hx'_b 0; have p1 := hx'_b 1; dsimp [d']; linarith
        have hdh0 : 0 ≤ dhat := div_nonneg hd0 hS_pos.le
        have hdh_le : dhat ≤ d' := div_le_self hd0 hS_gt1.le
        have hddh0 : 0 ≤ ddhat := div_nonneg hdh0 hS_pos.le
        have hddh_le : ddhat ≤ dhat := div_le_self hdh0 hS_gt1.le
        have hx0b := hxh_bound 0
        have hqx0 : 0 ≤ qh * xh 0 := mul_nonneg hqh_pos.le hx0b.1
        have hqx : qh * xh 0 ≤ q := by nlinarith [hx0b.2.1]
        clear hfp4_le hxh_bound hx'_b hS2 hop hop'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hnn_le hd0 (by linarith)
        · exact hnn_le (add_nonneg hd0 hs_pos.le) (by linarith)
        · exact hnn_le hdh0 (by linarith)
        · exact hnn_le (add_nonneg hdh0 hs_pos.le) (by linarith)
        · exact hnn_le hddh0 (by linarith)
        · exact hnn_le (add_nonneg (add_nonneg hqx0 hqh_pos.le) hx0b.1) (by linarith)
        · exact hnn_le (add_nonneg hqx0 hx0b.1) (by linarith)
      all_goals
        simp only [List.mem_singleton] at ht; rw [ht, abs_zero]; linarith
    · rw [abs_zero]; linarith
  · have hab_nn (i : Fin 4) : 0 ≤ (2 * qh - xh i) * (xh i - qh / 2) := by
      rw [hxh_eq i]; have := (x i).2.1; have := (x i).2.2
      exact mul_nonneg (by nlinarith) (by nlinarith)
    generalize hσ_def :
      extendFinZero (appendFin x' (fun j : Fin 70 ↦ allAux[j.1]'(by omega))) = σ
    have hσ_in (i : Fin 4) : σ i.1 = x' i := by
      rw [← hσ_def, extendFinZero_lt _ (by have := i.2; omega), appendFin, dite_eq_left i.2]
    have hσ_h (j : ℕ) (hj : j < 48) : σ (4 + j) = header[j]'(by rw [hhead_len]; exact hj) := by
      have hi : 4 + j < 74 := by omega
      have hn4 : ¬ 4 + j < 4 := by omega
      rw [← hσ_def, extendFinZero_lt _ hi, appendFin, dite_eq_right hn4]
      simp only [show 4 + j - 4 = j by omega, allAux]
      rw [List.getElem_append_left (by simp [hhead_len]; omega),
        List.getElem_append_left (by rw [hhead_len]; exact hj)]
    have hσ_16 (j : ℕ) (hj : j < 16) : σ (4 + j) =
        ([ q, 2 * q, 4 * q, s, q + s, qh,
           x' 0 + s, xh 0, x' 1 + s, xh 1, x' 2 + s, xh 2, x' 3 + s, xh 3,
           2 * qh, qh / 2 ] : List ℝ)[j]'(by simp [hj]) := by
      rw [hσ_h j (by omega)]; simp only [header, List.append_assoc]
      exact List.getElem_append_left (by simp [hj])
    have hσ_t (j : ℕ) (hj : j < opTail.length) : σ (52 + j) = opTail[j] := by
      have hi : 52 + j < 74 := by omega
      have hn4 : ¬ 52 + j < 4 := by omega
      rw [← hσ_def, extendFinZero_lt _ hi, appendFin, dite_eq_right hn4]
      simp only [show 52 + j - 4 = 48 + j by omega, allAux]
      rw [List.getElem_append_left (by simp [hhead_len]; omega),
        List.getElem_append_right (by rw [hhead_len]; omega)]
      exact list_getElem_congr (by rw [hhead_len]; omega) _
    have hsc {u base : ℕ} (hs7 : σ 7 = s) (ht : σ base = σ u + s)
        (hh : σ (base + 1) = σ u / S) :
        ∀ c ∈ scaleByInvGadget u 7 base, c.SatisfiedBy q σ := by
      intro c hc
      simp only [scaleByInvGadget, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · simp [ShrunkConstraint.SatisfiedBy, hs7, ht]
      · simp only [ShrunkConstraint.SatisfiedBy, hs7, hh, ht, hS_mul]
        field_simp; ring
    have hfp_sat {u₁ u₂ u₃ u₄ base : ℕ} (hprod : σ u₁ * σ u₂ = σ u₃ * σ u₄)
        (hg : ∀ j (hj : j < 5), σ (base + j) =
          (fourProdVals (σ u₁) (σ u₂) (σ u₃) (σ u₄))[j]'(hj)) :
        ∀ c ∈ fourProdGadget u₁ u₂ u₃ u₄ base, c.SatisfiedBy q σ := by
      have g0 := hg 0 (by omega); have g1 := hg 1 (by omega); have g2 := hg 2 (by omega)
      have g3 := hg 3 (by omega); have g4 := hg 4 (by omega)
      simp only [Nat.add_zero, fourProdVals, List.getElem_cons_zero, List.getElem_cons_succ]
        at g0 g1 g2 g3 g4
      intro c hc
      simp only [fourProdGadget, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [ShrunkConstraint.SatisfiedBy, g0, g1, g2, g3, g4] <;> linarith
    have hbr_sat (i : Fin 4) {xv base : ℕ} (hxv : σ xv = xh i) (h18 : σ 18 = 2 * qh)
        (h19 : σ 19 = qh / 2)
        (hg : ∀ j (hj : j < 8), σ (base + j) = (boxRangeVals (xh i) qh)[j]'(by exact hj)) :
        ∀ c ∈ boxRangeGadget xv 18 19 base, c.SatisfiedBy q σ := by
      have g0 := hg 0 (by omega); have g1 := hg 1 (by omega); have g2 := hg 2 (by omega)
      simp only [Nat.add_zero, boxRangeVals, List.cons_append, List.nil_append,
        List.getElem_cons_zero, List.getElem_cons_succ] at g0 g1 g2
      have hab0 : 0 ≤ (2 * qh - xh i) * (xh i - qh / 2) := hab_nn i
      have hblen (v : ℝ) : (boxRangeVals v qh).length = 8 := rfl
      have hflen (v₁ v₂ v₃ v₄ : ℝ) : (fourProdVals v₁ v₂ v₃ v₄).length = 5 := rfl
      intro c hc
      simp only [boxRangeGadget, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with (rfl | rfl) | hfp
      · simp only [ShrunkConstraint.SatisfiedBy, hxv, g0, h18]; ring
      · simp only [ShrunkConstraint.SatisfiedBy, h19, g1, hxv]; ring
      · refine hfp_sat (by rw [g0, g1, g2, Real.mul_self_sqrt hab0]) (fun j hj ↦ ?_) c hfp
        rw [show base + 3 + j = base + (3 + j) by omega, hg (3 + j) (by omega)]
        simp only [g0, g1, g2, boxRangeVals]
        rw [List.getElem_append_right (by simp)]; exact list_getElem_congr (by simp) _
    have e4 : σ 4 = q := hσ_16 0 (by omega)
    have e5 : σ 5 = 2 * q := hσ_16 1 (by omega)
    have e6 : σ 6 = 4 * q := hσ_16 2 (by omega)
    have e7 : σ 7 = s := hσ_16 3 (by omega)
    have e8 : σ 8 = q + s := hσ_16 4 (by omega)
    have e9 : σ 9 = qh := hσ_16 5 (by omega)
    have e10 : σ 10 = x' 0 + s := hσ_16 6 (by omega)
    have e11 : σ 11 = xh 0 := hσ_16 7 (by omega)
    have e12 : σ 12 = x' 1 + s := hσ_16 8 (by omega)
    have e13 : σ 13 = xh 1 := hσ_16 9 (by omega)
    have e14 : σ 14 = x' 2 + s := hσ_16 10 (by omega)
    have e15 : σ 15 = xh 2 := hσ_16 11 (by omega)
    have e16 : σ 16 = x' 3 + s := hσ_16 12 (by omega)
    have e17 : σ 17 = xh 3 := hσ_16 13 (by omega)
    have e18 : σ 18 = 2 * qh := hσ_16 14 (by omega)
    have e19 : σ 19 = qh / 2 := hσ_16 15 (by omega)
    have e0 : σ 0 = x' 0 := hσ_in 0
    have e1 : σ 1 = x' 1 := hσ_in 1
    have e2 : σ 2 = x' 2 := hσ_in 2
    have e3 : σ 3 = x' 3 := hσ_in 3
    intro c hc
    simp only [shrinkOpLarge, List.mem_append] at hc
    rcases hc with ((((((((((hinit | s4) | s0) | s1) | s2) | s3) | hq2h) | b0) | b1) | b2) | b3) |
        hopc
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hinit
      rcases hinit with rfl | rfl | rfl | rfl <;>
        simp only [ShrunkConstraint.SatisfiedBy, e4, e5, e6, e7, hS_mul] <;> linarith
    · exact hsc e7 (by rw [e8, e4]) (by rw [e9, e4]) c s4
    · exact hsc e7 (by rw [e10, e0]) (by rw [e11, e0]) c s0
    · exact hsc e7 (by rw [e12, e1]) (by rw [e13, e1]) c s1
    · exact hsc e7 (by rw [e14, e2]) (by rw [e15, e2]) c s2
    · exact hsc e7 (by rw [e16, e3]) (by rw [e17, e3]) c s3
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2h
      rcases hq2h with rfl | rfl <;> simp only [ShrunkConstraint.SatisfiedBy, e9, e18, e19] <;> ring
    · exact hbr_sat 0 e11 e18 e19 (fun j hj ↦ by
        have hbl (v : ℝ) : (boxRangeVals v qh).length = 8 := rfl
        rw [show 20 + j = 4 + (16 + j) by omega, hσ_h (16 + j) (by omega)]
        simp only [header, List.append_assoc]
        rw [List.getElem_append_right (by simp), List.getElem_append_left (by simp [hbl, hj])]
        exact list_getElem_congr (by simp) _) c b0
    · exact hbr_sat 1 e13 e18 e19 (fun j hj ↦ by
        have hbl (v : ℝ) : (boxRangeVals v qh).length = 8 := rfl
        rw [show 28 + j = 4 + (24 + j) by omega, hσ_h (24 + j) (by omega)]
        simp only [header, List.append_assoc]
        rw [List.getElem_append_right (by simp; omega),
          List.getElem_append_right (by simp [hbl]; omega),
          List.getElem_append_left (by simp [hbl]; omega)]
        exact list_getElem_congr (by simp [hbl]; omega) _) c b1
    · exact hbr_sat 2 e15 e18 e19 (fun j hj ↦ by
        have hbl (v : ℝ) : (boxRangeVals v qh).length = 8 := rfl
        rw [show 36 + j = 4 + (32 + j) by omega, hσ_h (32 + j) (by omega)]
        simp only [header, List.append_assoc]
        rw [List.getElem_append_right (by simp; omega),
          List.getElem_append_right (by simp [hbl]; omega),
          List.getElem_append_right (by simp [hbl]; omega),
          List.getElem_append_left (by simp [hbl]; omega)]
        exact list_getElem_congr (by simp [hbl]; omega) _) c b2
    · exact hbr_sat 3 e17 e18 e19 (fun j hj ↦ by
        have hbl (v : ℝ) : (boxRangeVals v qh).length = 8 := rfl
        rw [show 44 + j = 4 + (40 + j) by omega, hσ_h (40 + j) (by omega)]
        simp only [header, List.append_assoc]
        rw [List.getElem_append_right (by simp; omega),
          List.getElem_append_right (by simp [hbl]; omega),
          List.getElem_append_right (by simp [hbl]; omega),
          List.getElem_append_right (by simp [hbl]; omega)]
        exact list_getElem_congr (by simp [hbl]; omega) _) c b3
    · clear hσ_def hall_len allAux header hσ_h hσ_16 hbr_sat hab_nn hhead_len htail_len hxh_bound
        hfp4_le hbr_le
      cases op <;> simp only [CqAtom.satisfiedBy_iff, Nat.reduceLT, ↓reduceDIte,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hop
      case eqxy =>
        have t0 : σ 52 = 0 := hσ_t 0 (by simp [opTail])
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hopc
        rcases hopc with rfl | rfl <;>
          simp only [ShrunkConstraint.SatisfiedBy, e0, e1, t0, x', hop] <;> ring
      case add3 =>
        simp only [List.mem_singleton] at hopc; subst hopc
        simp only [ShrunkConstraint.SatisfiedBy, e0, e1, e2, x', ← hop]; ring
      case add4 =>
        have t0 : σ 52 = x' 0 + x' 1 := hσ_t 0 (by simp [opTail])
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hopc
        rcases hopc with rfl | rfl <;>
          simp only [ShrunkConstraint.SatisfiedBy, e0, e1, e2, e3, t0, x']
        rw [← mul_add, ← mul_add, hop]
      case mul3 =>
        refine hfp_sat (by rw [e11, e13, e15, e9, hxh_eq, hxh_eq, hxh_eq, ← hop]; ring)
          (fun j hj ↦ by rw [e11, e13, e15, e9]; exact hσ_t j hj) c hopc
      case mul4 =>
        refine hfp_sat (by
            rw [e11, e13, e15, e17, hxh_eq, hxh_eq, hxh_eq, hxh_eq,
              show qh * (x 0).1 * (qh * (x 1).1) = qh ^ 2 * ((x 0).1 * (x 1).1) by ring, hop]
            ring)
          (fun j hj ↦ by rw [e11, e13, e15, e17]; exact hσ_t j hj) c hopc
      case scaleOneAdd =>
        have t0 : σ 52 = d' := hσ_t 0 (by simp [opTail])
        have t1 : σ 53 = d' + s := hσ_t 1 (by simp [opTail])
        have t2 : σ 54 = dhat := hσ_t 2 (by simp [opTail])
        have t3 : σ 55 = dhat + s := hσ_t 3 (by simp [opTail])
        have t4 : σ 56 = ddhat := hσ_t 4 (by simp [opTail])
        have t5 : σ 57 = qh * xh 0 + qh + xh 0 := hσ_t 5 (by simp [opTail])
        have t6 : σ 58 = qh * xh 0 + xh 0 := hσ_t 6 (by simp [opTail])
        have hddh : ddhat = qh * xh 0 := by
          dsimp only [ddhat, dhat, d', qh, xh, x']; rw [← hop]; field_simp; ring
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hopc
        rcases hopc with ((rfl | sd1) | sd2) | (rfl | rfl | rfl)
        · simp only [ShrunkConstraint.SatisfiedBy, e0, e1, t0, d']; ring
        · exact hsc e7 (by rw [t1, t0]) (by rw [t2, t0]) c sd1
        · exact hsc e7 (by rw [t3, t2]) (by rw [t4, t2]) c sd2
        · simp only [ShrunkConstraint.SatisfiedBy, e9, e11, t5]; ring
        · simp only [ShrunkConstraint.SatisfiedBy, t6, e9, t5]; ring
        · simp only [ShrunkConstraint.SatisfiedBy, t4, e11, t6, hddh]
      case triv => simp at hopc

/-- **Lemma 12 (`lem:constraintshrinking`, `main.tex` L500–617)**: for every `q > 0` and every
constraint `V ∈ constraintSetCq q` on `[1/2, 2]^4`, there is a subset `V' ⊆ ℝ^74` cut out by a
finite list `cs` of shrunk constraints on `Fin 74` with at most `1` constraint `x = q`, at most
`52` constraints `x + y = z`, and at most `18` constraints `(1 + x)(1 + y) = 1 + z`, such that:
* for every `x ∈ V`, there exists `y ∈ [-6q, 6q]^70` with `(q · x, y) ∈ V'`, and
* for every `(x, y) ∈ V'` (`x : Fin 4 → ℝ`, `y : Fin 70 → ℝ`), `q⁻¹ · x ∈ [1/2, 2]^4` and
  `q⁻¹ · x ∈ V`. -/
theorem constraint_shrinking {q : ℝ} (hq0 : 0 < q) {V : (Fin 4 → RealBox) → Prop}
    (hV : V ∈ constraintSetCq q) :
    ∃ cs : List ShrunkConstraint,
      (∀ c ∈ cs, c.WellFormed 74) ∧
      cs.countP ShrunkConstraint.isEqQ ≤ 1 ∧
      cs.countP ShrunkConstraint.isAddEq ≤ 52 ∧
      cs.countP ShrunkConstraint.isOneAddMul ≤ 18 ∧
      (∀ x : Fin 4 → RealBox, V x →
        ∃ y : Fin 70 → ℝ, (∀ j : Fin 70, |y j| ≤ 6 * q) ∧
          ∀ c ∈ cs, c.SatisfiedBy q (extendFinZero (appendFin (fun i ↦ q * (x i).1) y))) ∧
      (∀ (x : Fin 4 → ℝ) (y : Fin 70 → ℝ),
        (∀ c ∈ cs, c.SatisfiedBy q (extendFinZero (appendFin x y))) →
        ∃ hx : ∀ i : Fin 4, inRealBox (q⁻¹ * x i),
          V (fun i ↦ ⟨q⁻¹ * x i, hx i⟩)) := by
  obtain ⟨op, hop_iff⟩ := hV
  by_cases hq : q ≤ 1 / 2
  · obtain ⟨c1, c2, c3⟩ := shrinkOpSmall_counts op
    refine ⟨shrinkOpSmall op, fun c hc ↦ ?_, by omega, by omega, by omega,
      fun x hx ↦ shrinkOpSmall_complete hq0 hq op x ((hop_iff x).mp hx),
      fun x y hsat ↦ ?_⟩
    · have hw := shrinkOpSmall_wf op c hc
      cases c <;> simp only [ShrunkConstraint.WellFormed] at hw ⊢ <;> omega
    · obtain ⟨hbox, hop⟩ := shrinkOpSmall_sound hq0 op hsat
      have hbox' : ∀ i : Fin 4, inRealBox (q⁻¹ * x i) := fun i ↦ by
        have h := hbox i
        rwa [extendFinZero_lt _ (by have := i.2; omega), appendFin_left] at h
      refine ⟨hbox', (hop_iff _).mpr ?_⟩
      have hin (i : Fin 4) : extendFinZero (appendFin x y) i.1 = x i := by
        rw [extendFinZero_lt _ (by have := i.2; omega), appendFin_left]
      have r0 := hin 0; have r1 := hin 1; have r2 := hin 2; have r3 := hin 3
      cases op <;> simp only [CqAtom.satisfiedBy_iff] at hop ⊢ <;> simp_all
  · push Not at hq
    obtain ⟨c1, c2, c3⟩ := shrinkOpLarge_counts op
    refine ⟨shrinkOpLarge op, ?_, c1, c2, c3,
      fun x hx ↦ shrinkOpLarge_complete hq op x ((hop_iff x).mp hx),
      fun x y hsat ↦ ?_⟩
    · cases op <;> decide
    · obtain ⟨hbox, hop⟩ := shrinkOpLarge_sound hq0 op hsat
      have hbox' : ∀ i : Fin 4, inRealBox (q⁻¹ * x i) := fun i ↦ by
        have h := hbox i
        rwa [extendFinZero_lt _ (by have := i.2; omega), appendFin_left] at h
      refine ⟨hbox', (hop_iff _).mpr ?_⟩
      have hin (i : Fin 4) : extendFinZero (appendFin x y) i.1 = x i := by
        rw [extendFinZero_lt _ (by have := i.2; omega), appendFin_left]
      have r0 := hin 0; have r1 := hin 1; have r2 := hin 2; have r3 := hin 3
      cases op <;> simp only [CqAtom.satisfiedBy_iff] at hop ⊢ <;> simp_all


@[simp] theorem ShrunkConstraint.wellFormed_eqQ (N x : ℕ) :
    (ShrunkConstraint.eqQ x).WellFormed N ↔ x < N := Iff.rfl
theorem ShrunkConstraint.wellFormed_addEq (N x y z : ℕ) :
    (ShrunkConstraint.addEq x y z).WellFormed N ↔ x < N ∧ y < N ∧ z < N := Iff.rfl
theorem ShrunkConstraint.wellFormed_oneAddMul (N x y z : ℕ) :
    (ShrunkConstraint.oneAddMul x y z).WellFormed N ↔ x < N ∧ y < N ∧ z < N := Iff.rfl

@[simp] theorem ShrunkConstraint.satisfiedBy_eqQ (q : ℝ) (σ : ℕ → ℝ) (x : ℕ) :
    (ShrunkConstraint.eqQ x).SatisfiedBy q σ ↔ σ x = q := Iff.rfl
@[simp] theorem ShrunkConstraint.satisfiedBy_addEq (q : ℝ) (σ : ℕ → ℝ) (x y z : ℕ) :
    (ShrunkConstraint.addEq x y z).SatisfiedBy q σ ↔ σ x + σ y = σ z := Iff.rfl
@[simp] theorem ShrunkConstraint.satisfiedBy_oneAddMul (q : ℝ) (σ : ℕ → ℝ) (x y z : ℕ) :
    (ShrunkConstraint.oneAddMul x y z).SatisfiedBy q σ ↔ (1 + σ x) * (1 + σ y) = 1 + σ z := Iff.rfl

@[simp] theorem ShrunkConstraint.isEqQ_eqQ (x : ℕ) : (ShrunkConstraint.eqQ x).isEqQ = true := rfl
@[simp] theorem ShrunkConstraint.isEqQ_addEq (x y z : ℕ) :
    (ShrunkConstraint.addEq x y z).isEqQ = false := rfl
@[simp] theorem ShrunkConstraint.isEqQ_oneAddMul (x y z : ℕ) :
    (ShrunkConstraint.oneAddMul x y z).isEqQ = false := rfl
@[simp] theorem ShrunkConstraint.isAddEq_eqQ (x : ℕ) :
    (ShrunkConstraint.eqQ x).isAddEq = false := rfl
@[simp] theorem ShrunkConstraint.isAddEq_addEq (x y z : ℕ) :
    (ShrunkConstraint.addEq x y z).isAddEq = true := rfl
@[simp] theorem ShrunkConstraint.isAddEq_oneAddMul (x y z : ℕ) :
    (ShrunkConstraint.oneAddMul x y z).isAddEq = false := rfl
@[simp] theorem ShrunkConstraint.isOneAddMul_eqQ (x : ℕ) :
    (ShrunkConstraint.eqQ x).isOneAddMul = false := rfl
@[simp] theorem ShrunkConstraint.isOneAddMul_addEq (x y z : ℕ) :
    (ShrunkConstraint.addEq x y z).isOneAddMul = false := rfl
@[simp] theorem ShrunkConstraint.isOneAddMul_oneAddMul (x y z : ℕ) :
    (ShrunkConstraint.oneAddMul x y z).isOneAddMul = true := rfl

theorem ShrunkConstraint.wellFormed_iff (N : ℕ) (c : ShrunkConstraint) :
    c.WellFormed N ↔ match c with
      | .eqQ x => x < N | .addEq x y z | .oneAddMul x y z => x < N ∧ y < N ∧ z < N := Iff.rfl

theorem ShrunkConstraint.satisfiedBy_iff (q : ℝ) (σ : ℕ → ℝ) (c : ShrunkConstraint) :
    c.SatisfiedBy q σ ↔ match c with
      | .eqQ x => σ x = q | .addEq x y z => σ x + σ y = σ z
      | .oneAddMul x y z => (1 + σ x) * (1 + σ y) = 1 + σ z := Iff.rfl

theorem appendFin_eq_dite {α : Type*} {n m : ℕ} (x : Fin n → α) (y : Fin m → α)
    (i : Fin (n + m)) :
    appendFin x y i = if h : i.1 < n then x ⟨i.1, h⟩ else y ⟨i.1 - n, by omega⟩ := rfl

theorem extendFinZero_eq_dite {N : ℕ} (z : Fin N → ℝ) (i : ℕ) :
    extendFinZero z i = if h : i < N then z ⟨i, h⟩ else 0 := rfl

end Papers.arxiv_2605_23517
