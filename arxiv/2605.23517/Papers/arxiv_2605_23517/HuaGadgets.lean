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

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symbolic `ETR-INV` Arithmetic and Hua Multiplication Gadgets (Section 5)

This module constructs the local `[1/2, 2]` constant, shifted-addition (`x' + y' = z' + 1`),
37-constraint Hua reciprocal-squaring multiplication (`x' · y' = z'` on `[7/8, 9/8]`), and
`1 + 2^(-k)` binary-squaring gadgets used in Lemma 14 (`lem:gapetrinv`) and Lemma 27.
-/

public section

namespace Papers.arxiv_2605_23517

private lemma list_getElem_congr {α : Type*} {l : List α} {i j : ℕ} (h : i = j)
    (hi : i < l.length) : l[i]'hi = l[j]'(h ▸ hi) := by
  subst h; rfl

/-- Symbolic variable in a per-constraint `ETR-INV` gadget block: either one of the 4 input
variables `0..3` of a `CqAtom`, or local auxiliary variable `aux j`. -/
inductive SymVar : Type
  | inp (i : Fin 4)
  | aux (j : ℕ)
  deriving DecidableEq, Repr

/-- Symbolic `ETR-INV` constraint template (instantiated in `O(1)` time per `CqAtom`). -/
inductive SymInv : Type
  | eqOne (x : SymVar)
  | addEq (x y z : SymVar)
  | mulOne (x y : SymVar)
  deriving DecidableEq, Repr

/-- Resolve a symbolic gadget variable to its concrete `ℕ` variable index. -/
@[expose]
def SymVar.resolve (a : CqAtom) (base : ℕ) : SymVar → ℕ
  | .inp 0 => a.x
  | .inp 1 => a.y
  | .inp 2 => a.z
  | .inp 3 => a.w
  | .aux j => base + j

/-- Resolve a symbolic `ETR-INV` constraint to a concrete `ETRInvConstraint`. -/
@[expose]
def SymInv.resolve (a : CqAtom) (base : ℕ) : SymInv → ETRInvConstraint
  | .eqOne x => .eqOne (x.resolve a base)
  | .addEq x y z => .addEq (x.resolve a base) (y.resolve a base) (z.resolve a base)
  | .mulOne x y => .mulOne (x.resolve a base) (y.resolve a base)

/-- Auxiliary-index bound predicate `< M` for a symbolic variable `SymVar`. -/
@[expose]
def SymVar.Bound (M : ℕ) : SymVar → Prop
  | .inp _ => True
  | .aux j => j < M

/-- Auxiliary-index bound predicate `< M` for all variables in a symbolic constraint `SymInv`. -/
@[expose]
def SymInv.Bound (M : ℕ) : SymInv → Prop
  | .eqOne x => x.Bound M
  | .addEq x y z => x.Bound M ∧ y.Bound M ∧ z.Bound M
  | .mulOne x y => x.Bound M ∧ y.Bound M

/-- Satisfaction of a symbolic `ETR-INV` constraint under a real valuation `τ : SymVar → ℝ`. -/
@[expose]
def SymInv.Sat (τ : SymVar → ℝ) : SymInv → Prop
  | .eqOne x => τ x = 1
  | .addEq x y z => τ x + τ y = τ z
  | .mulOne x y => τ x * τ y = 1

theorem SymInv.sat_resolve {a : CqAtom} {base : ℕ} {σ : ℕ → ℝ} {c : SymInv} :
    (c.resolve a base).SatisfiedBy σ ↔ c.Sat (fun v ↦ σ (v.resolve a base)) := by
  cases c <;> rfl

theorem SymInv.wf_resolve {a : CqAtom} {vars base M N : ℕ}
    (ha : a.WellFormed vars) (hvars : vars ≤ base) (hM : base + M ≤ N)
    {c : SymInv} (hc : c.Bound M) :
    (c.resolve a base).WellFormed N := by
  have hv {v : SymVar} (hv : v.Bound M) : v.resolve a base < N := by
    rcases v with ⟨i, hi⟩ | j
    · interval_cases i <;> simp only [SymVar.resolve] <;>
        (have := ha.1; have := ha.2.1; have := ha.2.2.1; have := ha.2.2.2; omega)
    · simp only [SymVar.Bound] at hv; simp only [SymVar.resolve]; omega
  cases c with
  | eqOne x => exact hv hc
  | addEq x y z => exact ⟨hv hc.1, hv hc.2.1, hv hc.2.2⟩
  | mulOne x y => exact ⟨hv hc.1, hv hc.2⟩

/-- Constant symbolic variable `V_1 = aux 40` pinned to `1`. -/
@[expose] def symV1 : SymVar := .aux 40
/-- Constant symbolic variable `V_h = aux 41` pinned to `1 / 2`. -/
@[expose] def symVh : SymVar := .aux 41
/-- Constant symbolic variable `V_3h = aux 42` pinned to `3 / 2`. -/
@[expose] def symV3h : SymVar := .aux 42
/-- Constant symbolic variable `V_3q = aux 43` pinned to `3 / 4`. -/
@[expose] def symV3q : SymVar := .aux 43
/-- Constant symbolic variable `V_7q = aux 44` pinned to `7 / 4`. -/
@[expose] def symV7q : SymVar := .aux 44
/-- Constant symbolic variable `V_7e = aux 45` pinned to `7 / 8`. -/
@[expose] def symV7e : SymVar := .aux 45

/-- Six-constraint `ETR-INV` gadget pinning `(symV1, symVh, symV3h, symV3q, symV7q, symV7e)` to
`(1, 1/2, 3/2, 3/4, 7/4, 7/8)`. -/
@[expose]
def symConstGadget : List SymInv :=
  [ .eqOne symV1,
    .addEq symVh symVh symV1,
    .addEq symVh symV1 symV3h,
    .addEq symV3q symV3q symV3h,
    .addEq symV3q symV1 symV7q,
    .addEq symV7e symV7e symV7q ]

/-- Target real values `[1, 1/2, 3/2, 3/4, 7/4, 7/8]` of `symConstGadget`. -/
@[expose]
noncomputable def symConstVals : List ℝ :=
  [1, 1 / 2, 3 / 2, 3 / 4, 7 / 4, 7 / 8]

/-- Predicate asserting that `τ` assigns the exact pinned values to `symConstGadget`'s wires. -/
@[expose]
def ConstsOk (τ : SymVar → ℝ) : Prop :=
  τ symV1 = 1 ∧ τ symVh = 1 / 2 ∧ τ symV3h = 3 / 2 ∧
    τ symV3q = 3 / 4 ∧ τ symV7q = 7 / 4 ∧ τ symV7e = 7 / 8

theorem symConstGadget_sound {τ : SymVar → ℝ}
    (h : ∀ c ∈ symConstGadget, c.Sat τ) : ConstsOk τ := by
  have h0 : τ symV1 = 1 := h (.eqOne symV1) (by simp [symConstGadget])
  have h1 : τ symVh + τ symVh = τ symV1 := h (.addEq symVh symVh symV1) (by simp [symConstGadget])
  have h2 : τ symVh + τ symV1 = τ symV3h := h (.addEq symVh symV1 symV3h) (by simp [symConstGadget])
  have h3 : τ symV3q + τ symV3q = τ symV3h :=
    h (.addEq symV3q symV3q symV3h) (by simp [symConstGadget])
  have h4 : τ symV3q + τ symV1 = τ symV7q :=
    h (.addEq symV3q symV1 symV7q) (by simp [symConstGadget])
  have h5 : τ symV7e + τ symV7e = τ symV7q :=
    h (.addEq symV7e symV7e symV7q) (by simp [symConstGadget])
  exact ⟨h0, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Shifted-addition gadget `x' + y' = z' + 1` (`main.tex` L677–685): 7 aux vars
`aux b … aux (b + 6)`, 8 constraints. -/
def symShiftAdd (x' y' z' : SymVar) (b : ℕ) : List SymInv :=
  let a (i : ℕ) : SymVar := .aux (b + i)
  [ .addEq x' symVh (a 0),
    .addEq y' symVh (a 1),
    .addEq z' symVh (a 2),
    .addEq (a 3) (a 3) (a 0),
    .addEq (a 4) (a 4) (a 1),
    .addEq (a 5) (a 5) (a 2),
    .addEq (a 5) symV3q (a 6),
    .addEq (a 3) (a 4) (a 6) ]

/-- Auxiliary real assignments witnessing completeness of `symShiftAdd`. -/
noncomputable def symShiftAddVals (vx vy vz : ℝ) : List ℝ :=
  [vx + 1 / 2, vy + 1 / 2, vz + 1 / 2,
   vx / 2 + 1 / 4, vy / 2 + 1 / 4, vz / 2 + 1 / 4, vz / 2 + 1]

@[simp]
theorem symShiftAdd_length (x' y' z' : SymVar) (b : ℕ) :
    (symShiftAdd x' y' z' b).length = 8 := by simp [symShiftAdd]

@[simp]
theorem symShiftAddVals_length (vx vy vz : ℝ) : (symShiftAddVals vx vy vz).length = 7 := by
  simp [symShiftAddVals]

theorem symShiftAdd_bound {x' y' z' : SymVar} {b M : ℕ}
    (hx : x'.Bound M) (hy : y'.Bound M) (hz : z'.Bound M) (h46 : 46 ≤ M) (hb : b + 7 ≤ M) :
    ∀ c ∈ symShiftAdd x' y' z' b, c.Bound M := by
  have hv : symVh.Bound M := by simp [SymVar.Bound, symVh]; omega
  have hq : symV3q.Bound M := by simp [SymVar.Bound, symV3q]; omega
  have ha (i : ℕ) (hi : i < 7) : (SymVar.aux (b + i)).Bound M := by simp [SymVar.Bound]; omega
  intro c hc
  simp only [symShiftAdd, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨?_, ?_, ?_⟩ <;> first | exact hx | exact hy | exact hz | exact hv | exact hq |
      exact ha _ (by omega)

theorem symShiftAdd_sound {τ : SymVar → ℝ} (hc : ConstsOk τ) {x' y' z' : SymVar} {b : ℕ}
    (h : ∀ c ∈ symShiftAdd x' y' z' b, c.Sat τ) :
    (τ x' - 1) + (τ y' - 1) = τ z' - 1 := by
  rcases hc with ⟨_, hh, _, h3q, _, _⟩
  have e0 : τ x' + τ symVh = τ (.aux (b + 0)) :=
    h (.addEq x' symVh (.aux (b + 0))) (by simp [symShiftAdd])
  have e1 : τ y' + τ symVh = τ (.aux (b + 1)) :=
    h (.addEq y' symVh (.aux (b + 1))) (by simp [symShiftAdd])
  have e2 : τ z' + τ symVh = τ (.aux (b + 2)) :=
    h (.addEq z' symVh (.aux (b + 2))) (by simp [symShiftAdd])
  have e3 : τ (.aux (b + 3)) + τ (.aux (b + 3)) = τ (.aux (b + 0)) :=
    h (.addEq (.aux (b + 3)) (.aux (b + 3)) (.aux (b + 0))) (by simp [symShiftAdd])
  have e4 : τ (.aux (b + 4)) + τ (.aux (b + 4)) = τ (.aux (b + 1)) :=
    h (.addEq (.aux (b + 4)) (.aux (b + 4)) (.aux (b + 1))) (by simp [symShiftAdd])
  have e5 : τ (.aux (b + 5)) + τ (.aux (b + 5)) = τ (.aux (b + 2)) :=
    h (.addEq (.aux (b + 5)) (.aux (b + 5)) (.aux (b + 2))) (by simp [symShiftAdd])
  have e6 : τ (.aux (b + 5)) + τ symV3q = τ (.aux (b + 6)) :=
    h (.addEq (.aux (b + 5)) symV3q (.aux (b + 6))) (by simp [symShiftAdd])
  have e7 : τ (.aux (b + 3)) + τ (.aux (b + 4)) = τ (.aux (b + 6)) :=
    h (.addEq (.aux (b + 3)) (.aux (b + 4)) (.aux (b + 6))) (by simp [symShiftAdd])
  linarith

theorem symShiftAdd_complete {τ : SymVar → ℝ} (hc : ConstsOk τ) {x' y' z' : SymVar} {b : ℕ}
    (heq : (τ x' - 1) + (τ y' - 1) = τ z' - 1)
    (hx : |τ x' - 1| ≤ 3 / 8) (hy : |τ y' - 1| ≤ 3 / 8) (hz : |τ z' - 1| ≤ 3 / 8)
    (hg : ∀ j (hj : j < 7),
      τ (.aux (b + j)) = (symShiftAddVals (τ x') (τ y') (τ z'))[j]'(by simp [hj])) :
    (∀ c ∈ symShiftAdd x' y' z' b, c.Sat τ) ∧ ∀ j < 7, inRealBox (τ (.aux (b + j))) := by
  rcases hc with ⟨_, hh, _, h3q, _, _⟩
  rw [abs_le] at hx hy hz
  have g0 := hg 0 (by omega); have g1 := hg 1 (by omega); have g2 := hg 2 (by omega)
  have g3 := hg 3 (by omega); have g4 := hg 4 (by omega); have g5 := hg 5 (by omega)
  have g6 := hg 6 (by omega)
  simp only [symShiftAddVals, List.getElem_cons_zero, List.getElem_cons_succ]
    at g0 g1 g2 g3 g4 g5 g6
  refine ⟨fun c hcm ↦ ?_, fun j hj ↦ ?_⟩
  · simp only [symShiftAdd, List.mem_cons, List.not_mem_nil, or_false] at hcm
    rcases hcm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [SymInv.Sat, hh, h3q, g0, g1, g2, g3, g4, g5, g6] <;> linarith
  · interval_cases j <;> simp only [inRealBox_iff, g0, g1, g2, g3, g4, g5, g6] <;>
      constructor <;> linarith

/-- Hua reciprocal-squaring sub-gadget computing `aux (b + 8) = 3/4 - (u - 1)^2 / 12` (9 aux vars
`aux b … aux (b + 8)`, 9 constraints). -/
def symHuaSq (u : SymVar) (b : ℕ) : List SymInv :=
  let a (i : ℕ) : SymVar := .aux (b + i)
  [ .addEq u symVh (a 0),
    .addEq (a 1) (a 1) (a 0),
    .addEq (a 1) symV3q (a 2),
    .addEq (a 3) (a 1) symV3h,
    .addEq (a 3) symV3q (a 4),
    .mulOne (a 2) (a 5),
    .mulOne (a 4) (a 6),
    .addEq (a 5) (a 6) (a 7),
    .mulOne (a 7) (a 8) ]

/-- Auxiliary real assignments witnessing completeness of `symHuaSq`. -/
noncomputable def symHuaSqVals (vu : ℝ) : List ℝ :=
  let δ := vu - 1
  let p := (3 + δ) / 2
  let m := (3 - δ) / 2
  [3 / 2 + δ, 3 / 4 + δ / 2, p, 3 / 4 - δ / 2, m,
   p⁻¹, m⁻¹, p⁻¹ + m⁻¹, 3 / 4 - δ ^ 2 / 12]

theorem symHuaSq_sound {τ : SymVar → ℝ} (hc : ConstsOk τ) {u : SymVar} {b : ℕ}
    (h : ∀ c ∈ symHuaSq u b, c.Sat τ) :
    τ (.aux (b + 1)) = 3 / 4 + (τ u - 1) / 2 ∧
      τ (.aux (b + 3)) = 3 / 4 - (τ u - 1) / 2 ∧
      τ (.aux (b + 8)) = 3 / 4 - (τ u - 1) ^ 2 / 12 := by
  rcases hc with ⟨_, hh, h3h, h3q, _, _⟩
  have e0 : τ u + τ symVh = τ (.aux (b + 0)) :=
    h (.addEq u symVh (.aux (b + 0))) (by simp [symHuaSq])
  have e1 : τ (.aux (b + 1)) + τ (.aux (b + 1)) = τ (.aux (b + 0)) :=
    h (.addEq (.aux (b + 1)) (.aux (b + 1)) (.aux (b + 0))) (by simp [symHuaSq])
  have e2 : τ (.aux (b + 1)) + τ symV3q = τ (.aux (b + 2)) :=
    h (.addEq (.aux (b + 1)) symV3q (.aux (b + 2))) (by simp [symHuaSq])
  have e3 : τ (.aux (b + 3)) + τ (.aux (b + 1)) = τ symV3h :=
    h (.addEq (.aux (b + 3)) (.aux (b + 1)) symV3h) (by simp [symHuaSq])
  have e4 : τ (.aux (b + 3)) + τ symV3q = τ (.aux (b + 4)) :=
    h (.addEq (.aux (b + 3)) symV3q (.aux (b + 4))) (by simp [symHuaSq])
  have e5 : τ (.aux (b + 2)) * τ (.aux (b + 5)) = 1 :=
    h (.mulOne (.aux (b + 2)) (.aux (b + 5))) (by simp [symHuaSq])
  have e6 : τ (.aux (b + 4)) * τ (.aux (b + 6)) = 1 :=
    h (.mulOne (.aux (b + 4)) (.aux (b + 6))) (by simp [symHuaSq])
  have e7 : τ (.aux (b + 5)) + τ (.aux (b + 6)) = τ (.aux (b + 7)) :=
    h (.addEq (.aux (b + 5)) (.aux (b + 6)) (.aux (b + 7))) (by simp [symHuaSq])
  have e8 : τ (.aux (b + 7)) * τ (.aux (b + 8)) = 1 :=
    h (.mulOne (.aux (b + 7)) (.aux (b + 8))) (by simp [symHuaSq])
  set δ := τ u - 1
  have hp : τ (.aux (b + 2)) = (3 + δ) / 2 := by linarith
  have hm : τ (.aux (b + 4)) = (3 - δ) / 2 := by linarith
  have hp_ne : τ (.aux (b + 2)) ≠ 0 := left_ne_zero_of_mul_eq_one e5
  have hm_ne : τ (.aux (b + 4)) ≠ 0 := left_ne_zero_of_mul_eq_one e6
  have hs_eq : τ (.aux (b + 7)) * (τ (.aux (b + 2)) * τ (.aux (b + 4))) = 3 := by
    calc τ (.aux (b + 7)) * (τ (.aux (b + 2)) * τ (.aux (b + 4)))
        = (τ (.aux (b + 2)) * τ (.aux (b + 5))) * τ (.aux (b + 4)) +
            (τ (.aux (b + 4)) * τ (.aux (b + 6))) * τ (.aux (b + 2)) := by rw [← e7]; ring
      _ = τ (.aux (b + 4)) + τ (.aux (b + 2)) := by rw [e5, e6]; ring
      _ = 3 := by rw [hp, hm]; ring
  have hq_eq : 3 * τ (.aux (b + 8)) = τ (.aux (b + 2)) * τ (.aux (b + 4)) := by
    calc 3 * τ (.aux (b + 8))
        = (τ (.aux (b + 7)) * τ (.aux (b + 8))) * (τ (.aux (b + 2)) * τ (.aux (b + 4))) := by
          rw [← hs_eq]; ring
      _ = τ (.aux (b + 2)) * τ (.aux (b + 4)) := by rw [e8, one_mul]
  rw [hp, hm] at hq_eq
  exact ⟨by linarith, by linarith, by linarith⟩

theorem symHuaSq_complete {τ : SymVar → ℝ} (hc : ConstsOk τ) {u : SymVar} {b : ℕ}
    (hu : |τ u - 1| ≤ 1 / 8)
    (hg : ∀ j (hj : j < 9),
      τ (.aux (b + j)) = (symHuaSqVals (τ u))[j]'(by simp [symHuaSqVals]; omega)) :
    (∀ c ∈ symHuaSq u b, c.Sat τ) ∧ ∀ j < 9, inRealBox (τ (.aux (b + j))) := by
  rcases hc with ⟨_, hh, h3h, h3q, _, _⟩
  set δ := τ u - 1
  have hδ : -(1 / 8 : ℝ) ≤ δ ∧ δ ≤ 1 / 8 := abs_le.mp hu
  have hδ2 : 0 ≤ δ ^ 2 ∧ δ ^ 2 ≤ 1 / 64 := ⟨sq_nonneg δ, by nlinarith⟩
  set p := (3 + δ) / 2
  set m := (3 - δ) / 2
  have hp_pos : 0 < p := by dsimp only [p]; linarith
  have hm_pos : 0 < m := by dsimp only [m]; linarith
  have hpinv : (1 / 2 : ℝ) ≤ p⁻¹ ∧ p⁻¹ ≤ 2 :=
    ⟨by rw [le_inv_comm₀ (by norm_num) hp_pos]; dsimp only [p]; linarith,
     by rw [inv_le_comm₀ hp_pos (by norm_num)]; dsimp only [p]; linarith⟩
  have hminv : (1 / 2 : ℝ) ≤ m⁻¹ ∧ m⁻¹ ≤ 2 :=
    ⟨by rw [le_inv_comm₀ (by norm_num) hm_pos]; dsimp only [m]; linarith,
     by rw [inv_le_comm₀ hm_pos (by norm_num)]; dsimp only [m]; linarith⟩
  have hs_eq : p⁻¹ + m⁻¹ = 12 / (9 - δ ^ 2) := by
    have : 9 - δ ^ 2 ≠ 0 := by linarith
    have hp0 : p ≠ 0 := hp_pos.ne'
    have hm0 : m ≠ 0 := hm_pos.ne'
    have hpm : p * m = (9 - δ ^ 2) / 4 := by dsimp only [p, m]; ring
    have hsum : p + m = 3 := by dsimp only [p, m]; ring
    field_simp [hp0, hm0]; rw [add_comm m p, hsum, hpm]; ring
  have hs_box : inRealBox (p⁻¹ + m⁻¹) := by
    rw [hs_eq]; refine ⟨?_, ?_⟩
    · rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    · rw [div_le_iff₀ (by linarith)]; linarith
  have g0 := hg 0 (by omega); have g1 := hg 1 (by omega); have g2 := hg 2 (by omega)
  have g3 := hg 3 (by omega); have g4 := hg 4 (by omega); have g5 := hg 5 (by omega)
  have g6 := hg 6 (by omega); have g7 := hg 7 (by omega); have g8 := hg 8 (by omega)
  simp only [symHuaSqVals, List.getElem_cons_zero, List.getElem_cons_succ]
    at g0 g1 g2 g3 g4 g5 g6 g7 g8
  refine ⟨fun c hcm ↦ ?_, fun j hj ↦ ?_⟩
  · simp only [symHuaSq, List.mem_cons, List.not_mem_nil, or_false] at hcm
    rcases hcm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [SymInv.Sat, hh, h3h, h3q, g0, g1, g2, g3, g4, g5, g6, g7, g8]
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · exact mul_inv_cancel₀ hp_pos.ne'
    · exact mul_inv_cancel₀ hm_pos.ne'
    · change (p⁻¹ + m⁻¹) * (3 / 4 - δ ^ 2 / 12) = 1
      rw [hs_eq]; have : 9 - δ ^ 2 ≠ 0 := by linarith
      field_simp; ring
  · interval_cases j <;> simp only [g0, g1, g2, g3, g4, g5, g6, g7, g8]
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
    · exact hpinv
    · exact hminv
    · exact hs_box
    · exact ⟨by linarith, by linarith⟩

/-- Hua shifted-multiplication gadget `x' * y' = z'` for `x', y' ∈ [7/8, 9/8]` (`main.tex`
L688–698): 36 auxiliary variables `aux b … aux (b + 35)` and 37 `ETR-INV` constraints. -/
def symShiftMul (x' y' z' : SymVar) (b : ℕ) : List SymInv :=
  let a (i : ℕ) : SymVar := .aux (b + i)
  -- `0..8`: `huaSq x'` (`hx = a 1`, `m0x = a 3`, `qx = a 8`)
  -- `9..17`: `huaSq y'` (`hy = a 10`, `m0y = a 12`, `qy = a 17`)
  -- `18..23`: `ps, ms, pinvs, minvs, ss, qs`
  -- `24..30`: `r1, r2, r3, r4, r5, r6, r7`
  -- `31..35`: `wh, ds, lhs, tz, hz`
  symHuaSq x' b ++
  symHuaSq y' (b + 9) ++
  [ .addEq (a 1) (a 10) (a 18),
    .addEq (a 3) (a 12) (a 19),
    .mulOne (a 18) (a 20),
    .mulOne (a 19) (a 21),
    .addEq (a 20) (a 21) (a 22),
    .mulOne (a 22) (a 23),
    .addEq (a 8) (a 17) (a 24),
    .addEq (a 23) (a 25) (a 24),
    .addEq (a 25) (a 25) (a 26),
    .addEq (a 27) symV3q (a 26),
    .addEq (a 27) (a 27) (a 28),
    .addEq (a 29) symVh (a 28),
    .addEq (a 29) (a 27) (a 30),
    .addEq (a 31) (a 31) (a 30),
    .addEq (a 32) symV3q (a 18),
    .addEq (a 31) (a 32) (a 33),
    .addEq z' symVh (a 34),
    .addEq (a 35) (a 35) (a 34),
    .addEq (a 35) symV7e (a 33) ]

/-- Auxiliary real assignments witnessing completeness of `symShiftMul`. -/
noncomputable def symShiftMulVals (vx vy vz : ℝ) : List ℝ :=
  let α := vx - 1
  let β := vy - 1
  let γ := vz - 1
  let ps := (3 + α + β) / 2
  let ms := (3 - α - β) / 2
  symHuaSqVals vx ++ symHuaSqVals vy ++
  [ ps, ms, ps⁻¹, ms⁻¹, ps⁻¹ + ms⁻¹, 3 / 4 - (α + β) ^ 2 / 12,
    3 / 2 - (α ^ 2 + β ^ 2) / 12, 3 / 4 + α * β / 6, 3 / 2 + α * β / 3,
    3 / 4 + α * β / 3, 3 / 2 + 2 * (α * β) / 3, 1 + 2 * (α * β) / 3, 7 / 4 + α * β,
    7 / 8 + α * β / 2, 3 / 4 + (α + β) / 2, 13 / 8 + (α + β + α * β) / 2,
    3 / 2 + γ, 3 / 4 + γ / 2 ]

@[simp]
theorem symHuaSqVals_length (vu : ℝ) : (symHuaSqVals vu).length = 9 := by simp [symHuaSqVals]

@[simp]
theorem symShiftMul_length (x' y' z' : SymVar) (b : ℕ) :
    (symShiftMul x' y' z' b).length = 37 := by simp [symShiftMul, symHuaSq]

@[simp]
theorem symShiftMulVals_length (vx vy vz : ℝ) : (symShiftMulVals vx vy vz).length = 36 := by
  simp [symShiftMulVals]

theorem symShiftMul_bound {x' y' z' : SymVar} {b M : ℕ}
    (hx : x'.Bound M) (hy : y'.Bound M) (hz : z'.Bound M) (h46 : 46 ≤ M) (hb : b + 36 ≤ M) :
    ∀ c ∈ symShiftMul x' y' z' b, c.Bound M := by
  have hv : symVh.Bound M := by simp [SymVar.Bound, symVh]; omega
  have h3h : symV3h.Bound M := by simp [SymVar.Bound, symV3h]; omega
  have hq : symV3q.Bound M := by simp [SymVar.Bound, symV3q]; omega
  have he : symV7e.Bound M := by simp [SymVar.Bound, symV7e]; omega
  have hsq {u : SymVar} {b0 : ℕ} (hu : u.Bound M) (hb0 : b0 + 9 ≤ M) :
      ∀ c ∈ symHuaSq u b0, c.Bound M := by
    have ha (i : ℕ) (hi : i < 9) : (SymVar.aux (b0 + i)).Bound M := by simp [SymVar.Bound]; omega
    intro c hc
    simp only [symHuaSq, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hu, hv, ha 0 (by omega)⟩
    · exact ⟨ha 1 (by omega), ha 1 (by omega), ha 0 (by omega)⟩
    · exact ⟨ha 1 (by omega), hq, ha 2 (by omega)⟩
    · exact ⟨ha 3 (by omega), ha 1 (by omega), h3h⟩
    · exact ⟨ha 3 (by omega), hq, ha 4 (by omega)⟩
    · exact ⟨ha 2 (by omega), ha 5 (by omega)⟩
    · exact ⟨ha 4 (by omega), ha 6 (by omega)⟩
    · exact ⟨ha 5 (by omega), ha 6 (by omega), ha 7 (by omega)⟩
    · exact ⟨ha 7 (by omega), ha 8 (by omega)⟩
  have ha (i : ℕ) (hi : i < 36) : (SymVar.aux (b + i)).Bound M := by simp [SymVar.Bound]; omega
  intro c hc
  simp only [symShiftMul, List.mem_append] at hc
  rcases hc with (hxq | hyq) | hrest
  · exact hsq hx (by omega) c hxq
  · exact hsq hy (by omega) c hyq
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hrest
    rcases hrest with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      first
      | exact ⟨ha _ (by omega), ha _ (by omega)⟩
      | (refine ⟨?_, ?_, ?_⟩ <;>
          first | exact hz | exact hv | exact hq | exact he | exact ha _ (by omega))

theorem symShiftMul_sound {τ : SymVar → ℝ} (hc : ConstsOk τ) {x' y' z' : SymVar} {b : ℕ}
    (h : ∀ c ∈ symShiftMul x' y' z' b, c.Sat τ) :
    τ x' * τ y' = τ z' := by
  obtain ⟨hx1, hx3, hx8⟩ := symHuaSq_sound (u := x') (b := b) hc
    (fun c hcm ↦ h c (by simp [symShiftMul, hcm]))
  obtain ⟨hy1, hy3, hy8⟩ := symHuaSq_sound (u := y') (b := b + 9) hc
    (fun c hcm ↦ h c (by simp [symShiftMul, hcm]))
  have hy1' : τ (.aux (b + 10)) = 3 / 4 + (τ y' - 1) / 2 := by
    rwa [show b + 10 = b + 9 + 1 by omega]
  have hy3' : τ (.aux (b + 12)) = 3 / 4 - (τ y' - 1) / 2 := by
    rwa [show b + 12 = b + 9 + 3 by omega]
  have hy8' : τ (.aux (b + 17)) = 3 / 4 - (τ y' - 1) ^ 2 / 12 := by
    rwa [show b + 17 = b + 9 + 8 by omega]
  rcases hc with ⟨_, hh, _, h3q, _, h7e⟩
  have hmem (c : SymInv) (hcm : c ∈ (symShiftMul x' y' z' b).drop 18) : c.Sat τ :=
    h c (List.mem_of_mem_drop hcm)
  have e18 : τ (.aux (b + 1)) + τ (.aux (b + 10)) = τ (.aux (b + 18)) :=
    h (.addEq (.aux (b + 1)) (.aux (b + 10)) (.aux (b + 18))) (by simp [symShiftMul])
  have e19 : τ (.aux (b + 3)) + τ (.aux (b + 12)) = τ (.aux (b + 19)) :=
    h (.addEq (.aux (b + 3)) (.aux (b + 12)) (.aux (b + 19))) (by simp [symShiftMul])
  have e20 : τ (.aux (b + 18)) * τ (.aux (b + 20)) = 1 :=
    h (.mulOne (.aux (b + 18)) (.aux (b + 20))) (by simp [symShiftMul])
  have e21 : τ (.aux (b + 19)) * τ (.aux (b + 21)) = 1 :=
    h (.mulOne (.aux (b + 19)) (.aux (b + 21))) (by simp [symShiftMul])
  have e22 : τ (.aux (b + 20)) + τ (.aux (b + 21)) = τ (.aux (b + 22)) :=
    h (.addEq (.aux (b + 20)) (.aux (b + 21)) (.aux (b + 22))) (by simp [symShiftMul])
  have e23 : τ (.aux (b + 22)) * τ (.aux (b + 23)) = 1 :=
    h (.mulOne (.aux (b + 22)) (.aux (b + 23))) (by simp [symShiftMul])
  have e24 : τ (.aux (b + 8)) + τ (.aux (b + 17)) = τ (.aux (b + 24)) :=
    h (.addEq (.aux (b + 8)) (.aux (b + 17)) (.aux (b + 24))) (by simp [symShiftMul])
  have e25 : τ (.aux (b + 23)) + τ (.aux (b + 25)) = τ (.aux (b + 24)) :=
    h (.addEq (.aux (b + 23)) (.aux (b + 25)) (.aux (b + 24))) (by simp [symShiftMul])
  have e26 : τ (.aux (b + 25)) + τ (.aux (b + 25)) = τ (.aux (b + 26)) :=
    h (.addEq (.aux (b + 25)) (.aux (b + 25)) (.aux (b + 26))) (by simp [symShiftMul])
  have e27 : τ (.aux (b + 27)) + τ symV3q = τ (.aux (b + 26)) :=
    h (.addEq (.aux (b + 27)) symV3q (.aux (b + 26))) (by simp [symShiftMul])
  have e28 : τ (.aux (b + 27)) + τ (.aux (b + 27)) = τ (.aux (b + 28)) :=
    h (.addEq (.aux (b + 27)) (.aux (b + 27)) (.aux (b + 28))) (by simp [symShiftMul])
  have e29 : τ (.aux (b + 29)) + τ symVh = τ (.aux (b + 28)) :=
    h (.addEq (.aux (b + 29)) symVh (.aux (b + 28))) (by simp [symShiftMul])
  have e30 : τ (.aux (b + 29)) + τ (.aux (b + 27)) = τ (.aux (b + 30)) :=
    h (.addEq (.aux (b + 29)) (.aux (b + 27)) (.aux (b + 30))) (by simp [symShiftMul])
  have e31 : τ (.aux (b + 31)) + τ (.aux (b + 31)) = τ (.aux (b + 30)) :=
    h (.addEq (.aux (b + 31)) (.aux (b + 31)) (.aux (b + 30))) (by simp [symShiftMul])
  have e32 : τ (.aux (b + 32)) + τ symV3q = τ (.aux (b + 18)) :=
    h (.addEq (.aux (b + 32)) symV3q (.aux (b + 18))) (by simp [symShiftMul])
  have e33 : τ (.aux (b + 31)) + τ (.aux (b + 32)) = τ (.aux (b + 33)) :=
    h (.addEq (.aux (b + 31)) (.aux (b + 32)) (.aux (b + 33))) (by simp [symShiftMul])
  have e34 : τ z' + τ symVh = τ (.aux (b + 34)) :=
    h (.addEq z' symVh (.aux (b + 34))) (by simp [symShiftMul])
  have e35 : τ (.aux (b + 35)) + τ (.aux (b + 35)) = τ (.aux (b + 34)) :=
    h (.addEq (.aux (b + 35)) (.aux (b + 35)) (.aux (b + 34))) (by simp [symShiftMul])
  have e36 : τ (.aux (b + 35)) + τ symV7e = τ (.aux (b + 33)) :=
    h (.addEq (.aux (b + 35)) symV7e (.aux (b + 33))) (by simp [symShiftMul])
  set α := τ x' - 1
  set β := τ y' - 1
  have hps : τ (.aux (b + 18)) = (3 + (α + β)) / 2 := by linarith
  have hms : τ (.aux (b + 19)) = (3 - (α + β)) / 2 := by linarith
  have hss : τ (.aux (b + 22)) * (τ (.aux (b + 18)) * τ (.aux (b + 19))) = 3 := by
    calc τ (.aux (b + 22)) * (τ (.aux (b + 18)) * τ (.aux (b + 19)))
        = (τ (.aux (b + 18)) * τ (.aux (b + 20))) * τ (.aux (b + 19)) +
            (τ (.aux (b + 19)) * τ (.aux (b + 21))) * τ (.aux (b + 18)) := by rw [← e22]; ring
      _ = τ (.aux (b + 19)) + τ (.aux (b + 18)) := by rw [e20, e21]; ring
      _ = 3 := by rw [hps, hms]; ring
  have hqs3 : 3 * τ (.aux (b + 23)) = τ (.aux (b + 18)) * τ (.aux (b + 19)) := by
    calc 3 * τ (.aux (b + 23))
        = (τ (.aux (b + 22)) * τ (.aux (b + 23))) * (τ (.aux (b + 18)) * τ (.aux (b + 19))) := by
          rw [← hss]; ring
      _ = τ (.aux (b + 18)) * τ (.aux (b + 19)) := by rw [e23, one_mul]
  rw [hps, hms] at hqs3
  have hqs : τ (.aux (b + 23)) = 3 / 4 - (α + β) ^ 2 / 12 := by linarith
  have hsq_exp : (α + β) ^ 2 = α ^ 2 + β ^ 2 + 2 * (α * β) := by ring
  have hr2 : τ (.aux (b + 25)) = 3 / 4 + α * β / 6 := by linarith
  have hγ : τ z' - 1 = α + β + α * β := by linarith
  have : τ x' * τ y' = 1 + (α + β + α * β) := by dsimp only [α, β]; ring
  linarith

private lemma symShiftMul_tail_inRealBox {α β γ : ℝ}
    (hx : |α| ≤ 1 / 8) (hy : |β| ≤ 1 / 8) (hγ_eq : γ = α + β + α * β) :
    let ps := (3 + α + β) / 2
    let ms := (3 - α - β) / 2
    ∀ z ∈ ([ ps, ms, ps⁻¹, ms⁻¹, ps⁻¹ + ms⁻¹, 3 / 4 - (α + β) ^ 2 / 12,
      3 / 2 - (α ^ 2 + β ^ 2) / 12, 3 / 4 + α * β / 6, 3 / 2 + α * β / 3,
      3 / 4 + α * β / 3, 3 / 2 + 2 * (α * β) / 3, 1 + 2 * (α * β) / 3, 7 / 4 + α * β,
      7 / 8 + α * β / 2, 3 / 4 + (α + β) / 2, 13 / 8 + (α + β + α * β) / 2,
      3 / 2 + γ, 3 / 4 + γ / 2 ] : List ℝ), inRealBox z := by
  have hα := abs_le.mp hx
  have hβ := abs_le.mp hy
  have hαβ : -(1 / 64 : ℝ) ≤ α * β ∧ α * β ≤ 1 / 64 := ⟨by nlinarith, by nlinarith⟩
  have hα2 : 0 ≤ α ^ 2 ∧ α ^ 2 ≤ 1 / 64 := ⟨sq_nonneg α, by nlinarith⟩
  have hβ2 : 0 ≤ β ^ 2 ∧ β ^ 2 ≤ 1 / 64 := ⟨sq_nonneg β, by nlinarith⟩
  have hs2 : 0 ≤ (α + β) ^ 2 ∧ (α + β) ^ 2 ≤ 1 / 16 := ⟨sq_nonneg _, by nlinarith⟩
  have hγ : -(1 / 2 : ℝ) ≤ γ ∧ γ ≤ 1 / 2 := by rw [hγ_eq]; exact ⟨by linarith, by linarith⟩
  intro ps ms z hz
  have hps : 0 < ps := by dsimp only [ps]; linarith
  have hms : 0 < ms := by dsimp only [ms]; linarith
  have hss : ps⁻¹ + ms⁻¹ = 12 / (9 - (α + β) ^ 2) := by
    have : 9 - (α + β) ^ 2 ≠ 0 := by linarith
    have hpm : ps * ms = (9 - (α + β) ^ 2) / 4 := by dsimp only [ps, ms]; ring
    have hsum : ms + ps = 3 := by dsimp only [ps, ms]; ring
    field_simp [hps.ne', hms.ne']; rw [hsum, hpm]; ring
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by dsimp only [ps]; linarith, by dsimp only [ps]; linarith⟩
  · exact ⟨by dsimp only [ms]; linarith, by dsimp only [ms]; linarith⟩
  · exact ⟨by rw [le_inv_comm₀ (by norm_num) hps]; dsimp only [ps]; linarith,
      by rw [inv_le_comm₀ hps (by norm_num)]; dsimp only [ps]; linarith⟩
  · exact ⟨by rw [le_inv_comm₀ (by norm_num) hms]; dsimp only [ms]; linarith,
      by rw [inv_le_comm₀ hms (by norm_num)]; dsimp only [ms]; linarith⟩
  · rw [hss]; exact ⟨by rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith,
      by rw [div_le_iff₀ (by linarith)]; linarith⟩
  all_goals exact ⟨by linarith, by linarith⟩

theorem symShiftMul_complete {τ : SymVar → ℝ} (hc : ConstsOk τ) {x' y' z' : SymVar} {b : ℕ}
    (heq : τ x' * τ y' = τ z') (hx : |τ x' - 1| ≤ 1 / 8) (hy : |τ y' - 1| ≤ 1 / 8)
    (hg : ∀ j (hj : j < 36), τ (.aux (b + j)) =
      (symShiftMulVals (τ x') (τ y') (τ z'))[j]'(by simp [hj])) :
    (∀ c ∈ symShiftMul x' y' z' b, c.Sat τ) ∧ ∀ j < 36, inRealBox (τ (.aux (b + j))) := by
  have ⟨hx_sat, hx_box⟩ := symHuaSq_complete (u := x') (b := b) hc hx (fun j hj ↦ by
    rw [hg j (by omega)]; simp only [symShiftMulVals, List.append_assoc]
    exact List.getElem_append_left (by simp [hj]))
  have ⟨hy_sat, hy_box⟩ := symHuaSq_complete (u := y') (b := b + 9) hc hy (fun j hj ↦ by
    rw [show b + 9 + j = b + (9 + j) by omega, hg (9 + j) (by omega)]
    simp only [symShiftMulVals, List.append_assoc]
    rw [List.getElem_append_right (by simp), List.getElem_append_left (by simp [hj])]
    exact list_getElem_congr (by simp) _)
  set α := τ x' - 1
  set β := τ y' - 1
  set γ := τ z' - 1
  have hγ_eq : γ = α + β + α * β := by dsimp only [α, β, γ]; linarith
  have hα : -(1 / 8 : ℝ) ≤ α ∧ α ≤ 1 / 8 := abs_le.mp hx
  have hβ : -(1 / 8 : ℝ) ≤ β ∧ β ≤ 1 / 8 := abs_le.mp hy
  have hαβ : -(1 / 64 : ℝ) ≤ α * β ∧ α * β ≤ 1 / 64 := ⟨by nlinarith, by nlinarith⟩
  have hα2 : 0 ≤ α ^ 2 ∧ α ^ 2 ≤ 1 / 64 := ⟨sq_nonneg α, by nlinarith⟩
  have hβ2 : 0 ≤ β ^ 2 ∧ β ^ 2 ≤ 1 / 64 := ⟨sq_nonneg β, by nlinarith⟩
  have hs2 : 0 ≤ (α + β) ^ 2 ∧ (α + β) ^ 2 ≤ 1 / 16 := ⟨sq_nonneg _, by nlinarith⟩
  have hsq_exp : (α + β) ^ 2 = α ^ 2 + β ^ 2 + 2 * (α * β) := by ring
  set ps := (3 + α + β) / 2
  set ms := (3 - α - β) / 2
  have hps_pos : 0 < ps := by dsimp only [ps]; linarith
  have hms_pos : 0 < ms := by dsimp only [ms]; linarith
  have hss_eq : ps⁻¹ + ms⁻¹ = 12 / (9 - (α + β) ^ 2) := by
    have : 9 - (α + β) ^ 2 ≠ 0 := by linarith
    have hp0 : ps ≠ 0 := hps_pos.ne'
    have hm0 : ms ≠ 0 := hms_pos.ne'
    have hpm : ps * ms = (9 - (α + β) ^ 2) / 4 := by dsimp only [ps, ms]; ring
    have hsum : ps + ms = 3 := by dsimp only [ps, ms]; ring
    field_simp [hp0, hm0]; rw [add_comm ms ps, hsum, hpm]; ring
  have htail (k : ℕ) (hk : k < 18) :
      τ (.aux (b + (18 + k))) = ([
        ps, ms, ps⁻¹, ms⁻¹, ps⁻¹ + ms⁻¹, 3 / 4 - (α + β) ^ 2 / 12,
        3 / 2 - (α ^ 2 + β ^ 2) / 12, 3 / 4 + α * β / 6, 3 / 2 + α * β / 3,
        3 / 4 + α * β / 3, 3 / 2 + 2 * (α * β) / 3, 1 + 2 * (α * β) / 3, 7 / 4 + α * β,
        7 / 8 + α * β / 2, 3 / 4 + (α + β) / 2, 13 / 8 + (α + β + α * β) / 2,
        3 / 2 + γ, 3 / 4 + γ / 2 ] : List ℝ)[k]'(hk) := by
    rw [hg (18 + k) (by omega)]
    simp only [symShiftMulVals]
    rw [List.getElem_append_right (by simp [symHuaSqVals])]
    congr 1; simp [symHuaSqVals]
  have hx1 : τ (.aux (b + 1)) = 3 / 4 + α / 2 := (symHuaSq_sound hc hx_sat).1
  have hx3 : τ (.aux (b + 3)) = 3 / 4 - α / 2 := (symHuaSq_sound hc hx_sat).2.1
  have hx8 : τ (.aux (b + 8)) = 3 / 4 - α ^ 2 / 12 := (symHuaSq_sound hc hx_sat).2.2
  have hy1 : τ (.aux (b + 10)) = 3 / 4 + β / 2 := by
    simpa [show b + 9 + 1 = b + 10 by omega] using (symHuaSq_sound hc hy_sat).1
  have hy3 : τ (.aux (b + 12)) = 3 / 4 - β / 2 := by
    simpa [show b + 9 + 3 = b + 12 by omega] using (symHuaSq_sound hc hy_sat).2.1
  have hy8 : τ (.aux (b + 17)) = 3 / 4 - β ^ 2 / 12 := by
    simpa [show b + 9 + 8 = b + 17 by omega] using (symHuaSq_sound hc hy_sat).2.2
  rcases hc with ⟨_, hh, _, h3q, _, h7e⟩
  have t0 := htail 0 (by omega); have t1 := htail 1 (by omega); have t2 := htail 2 (by omega)
  have t3 := htail 3 (by omega); have t4 := htail 4 (by omega); have t5 := htail 5 (by omega)
  have t6 := htail 6 (by omega); have t7 := htail 7 (by omega); have t8 := htail 8 (by omega)
  have t9 := htail 9 (by omega); have t10 := htail 10 (by omega); have t11 := htail 11 (by omega)
  have t12 := htail 12 (by omega); have t13 := htail 13 (by omega); have t14 := htail 14 (by omega)
  have t15 := htail 15 (by omega); have t16 := htail 16 (by omega); have t17 := htail 17 (by omega)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at t10 t11 t12 t13 t14 t15 t16 t17
  refine ⟨fun c hcm ↦ ?_, fun j hj ↦ ?_⟩
  · simp only [symShiftMul, List.mem_append] at hcm
    rcases hcm with (hxq | hyq) | hrest
    · exact hx_sat c hxq
    · exact hy_sat c hyq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hrest
      rcases hrest with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [SymInv.Sat, hh, h3q, h7e, hx1, hx3, hx8, hy1, hy3, hy8,
          t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17]
      · dsimp only [ps]; ring
      · dsimp only [ms]; ring
      · exact mul_inv_cancel₀ hps_pos.ne'
      · exact mul_inv_cancel₀ hms_pos.ne'
      · rw [hss_eq]; have : 9 - (α + β) ^ 2 ≠ 0 := by linarith
        field_simp; ring
      · ring
      · ring
      · ring
      · ring
      · ring
      · ring
      · ring
      · ring
      · ring
      · ring
      · dsimp only [γ]; ring
      · ring
      · rw [hγ_eq]; ring
  · by_cases h9 : j < 9
    · exact hx_box j h9
    by_cases h18 : j < 18
    · have := hy_box (j - 9) (by omega)
      rwa [show b + 9 + (j - 9) = b + j by omega] at this
    rw [show j = 18 + (j - 18) by omega, htail (j - 18) (by omega)]
    exact symShiftMul_tail_inRealBox hx hy hγ_eq _ (List.getElem_mem _)

/-- Recursive dyadic constant gadget enforcing `τ target = 1 + 2^(-k)` (`k ≥ 1`) in at most
`k + 120` constraints (`2k - 2` halving constraints for `k ≤ 120`, and binary squaring
`(1 + δ) ↦ (1 + δ^2)` via one `symShiftMul` + two `symShiftAdd`s for `k > 120`), returning
`(constraints, witnessValues)` over fresh auxiliary variables `aux b, aux (b + 1), …`. -/
def symHalveChain : ℕ → SymVar → SymVar → ℕ → List SymInv
  | 0, _, _, _ => []
  | 1, src, dst, b => [.addEq (.aux b) (.aux b) src, .addEq (.aux b) symVh dst]
  | m + 2, src, dst, b =>
      [.addEq (.aux b) (.aux b) src, .addEq (.aux b) symVh (.aux (b + 1))] ++
      symHalveChain (m + 1) (.aux (b + 1)) dst (b + 2)

/-- Auxiliary real assignments witnessing completeness of `symHalveChain`. -/
noncomputable def symHalveChainVals : ℕ → ℝ → List ℝ
  | 0, _ => []
  | 1, δ => [1 / 2 + δ / 2]
  | m + 2, δ => [1 / 2 + δ / 2, 1 + δ / 2] ++ symHalveChainVals (m + 1) (δ / 2)

theorem symHalveChain_spec (m : ℕ) :
    ∀ (src dst : SymVar) (b : ℕ) (δ : ℝ),
      (symHalveChain m src dst b).length = 2 * m ∧
      (symHalveChainVals m δ).length = 2 * m - 1 ∧
      (∀ M, 46 ≤ M → src.Bound M → dst.Bound M → b + (2 * m - 1) ≤ M →
        ∀ c ∈ symHalveChain m src dst b, c.Bound M) ∧
      (∀ τ, ConstsOk τ → τ src = 1 + δ → (∀ c ∈ symHalveChain m src dst b, c.Sat τ) →
        1 ≤ m → τ dst = 1 + δ / (2 : ℝ) ^ m) ∧
      (∀ τ, ConstsOk τ → 1 ≤ m → 0 ≤ δ → δ ≤ 1 / 2 →
        τ src = 1 + δ → τ dst = 1 + δ / (2 : ℝ) ^ m →
        (∀ j (hj : j < (symHalveChainVals m δ).length),
          τ (.aux (b + j)) = (symHalveChainVals m δ)[j]'hj) →
        (∀ c ∈ symHalveChain m src dst b, c.Sat τ) ∧
          ∀ j < (symHalveChainVals m δ).length, inRealBox (τ (.aux (b + j)))) := by
  induction m with
  | zero =>
    intro src dst b δ
    refine ⟨rfl, rfl, by simp [symHalveChain], fun _ _ _ _ h ↦ by omega, fun _ _ h ↦ by omega⟩
  | succ m ih =>
    rcases m with _ | m
    · intro src dst b δ
      refine ⟨rfl, rfl, ?_, ?_, ?_⟩
      · intro M h46 hs hd hb c hc
        simp only [symHalveChain, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact ⟨by simp [SymVar.Bound]; omega, by simp [SymVar.Bound]; omega, hs⟩
        · exact ⟨by simp [SymVar.Bound]; omega, by simp [SymVar.Bound, symVh]; omega, hd⟩
      · intro τ hc hsrc hsat _
        have h1 : τ (.aux b) + τ (.aux b) = τ src :=
          hsat (.addEq (.aux b) (.aux b) src) (by simp [symHalveChain])
        have h2 : τ (.aux b) + τ symVh = τ dst :=
          hsat (.addEq (.aux b) symVh dst) (by simp [symHalveChain])
        have hh := hc.2.1; rw [pow_one]; linarith
      · intro τ hc _ hδ0 hδ1 hsrc hdst hg
        have g0 : τ (.aux b) = 1 / 2 + δ / 2 := by
          simpa [symHalveChainVals] using hg 0 (by simp [symHalveChainVals])
        have hh := hc.2.1; rw [pow_one] at hdst
        refine ⟨fun c hcm ↦ ?_, fun j hj ↦ ?_⟩
        · simp only [symHalveChain, List.mem_cons, List.not_mem_nil, or_false] at hcm
          rcases hcm with rfl | rfl <;> simp only [SymInv.Sat, g0, hh, hsrc, hdst] <;> linarith
        · simp only [symHalveChainVals, List.length_singleton] at hj
          interval_cases j; rw [Nat.add_zero, g0]; exact ⟨by linarith, by linarith⟩
    · intro src dst b δ
      obtain ⟨hl, hvl, hbd, hsd, hcp⟩ := ih (.aux (b + 1)) dst (b + 2) (δ / 2)
      refine ⟨by simp [symHalveChain, hl]; omega, by simp [symHalveChainVals, hvl]; omega,
        ?_, ?_, ?_⟩
      · intro M h46 hs hd hb c hc
        simp only [symHalveChain, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with (rfl | rfl) | hrest
        · exact ⟨by simp [SymVar.Bound]; omega, by simp [SymVar.Bound]; omega, hs⟩
        · exact ⟨by simp [SymVar.Bound]; omega, by simp [SymVar.Bound, symVh]; omega,
            by simp [SymVar.Bound]; omega⟩
        · exact hbd M h46 (by simp [SymVar.Bound]; omega) hd (by omega) c hrest
      · intro τ hc hsrc hsat _
        have h1 : τ (.aux b) + τ (.aux b) = τ src :=
          hsat (.addEq (.aux b) (.aux b) src) (by simp [symHalveChain])
        have h2 : τ (.aux b) + τ symVh = τ (.aux (b + 1)) :=
          hsat (.addEq (.aux b) symVh (.aux (b + 1))) (by simp [symHalveChain])
        have hh := hc.2.1
        have hmid := hsd τ hc (by linarith)
          (fun c hcm ↦ hsat c (by simp [symHalveChain, hcm])) (by omega)
        rw [hmid]; ring
      · intro τ hc _ hδ0 hδ1 hsrc hdst hg
        have g0 : τ (.aux b) = 1 / 2 + δ / 2 := by
          simpa [symHalveChainVals] using hg 0 (by simp [symHalveChainVals])
        have g1 : τ (.aux (b + 1)) = 1 + δ / 2 := by
          simpa [symHalveChainVals] using hg 1 (by simp [symHalveChainVals])
        have ⟨hr_sat, hr_box⟩ := hcp τ hc (by omega) (by linarith) (by linarith) g1
          (by rw [hdst]; ring) (fun j hj ↦ by
            rw [show b + 2 + j = b + (2 + j) by omega, hg (2 + j) (by
              simp only [symHalveChainVals, List.length_append, List.length_cons, List.length_nil]
              omega)]
            simp only [symHalveChainVals]
            rw [List.getElem_append_right (by simp)]; simp)
        have hh := hc.2.1
        refine ⟨fun c hcm ↦ ?_, fun j hj ↦ ?_⟩
        · simp only [symHalveChain, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false] at hcm
          rcases hcm with (rfl | rfl) | hrest
          · simp only [SymInv.Sat, g0, hsrc]; linarith
          · simp only [SymInv.Sat, g0, g1, hh]; linarith
          · exact hr_sat c hrest
        · by_cases hj2 : j < 2
          · interval_cases j
            · rw [Nat.add_zero, g0]; exact ⟨by linarith, by linarith⟩
            · rw [g1]; exact ⟨by linarith, by linarith⟩
          · have := hr_box (j - 2) (by simp only [symHalveChainVals, List.length_append,
              List.length_cons, List.length_nil] at hj; omega)
            rwa [show b + 2 + (j - 2) = b + j by omega] at this

/-- Recursive binary-squaring gadget enforcing `τ dst = 1 + 2^(-k)` (`k ≥ 2`) in `≤ k + 120`
constraints and returning `(constraints, auxCount)`. -/
def symPow2Shift (k : ℕ) (dst : SymVar) (b : ℕ) : List SymInv × ℕ :=
  if k ≤ 120 then
    (symHalveChain (k - 1) symV3h dst b, 2 * (k - 1) - 1)
  else
    let h := k / 2
    -- `aux b` holds `u = 1 + 2^(-h)`
    let (subCs, subAux) := symPow2Shift h (.aux b) (b + 1)
    let b1 := b + 1 + subAux
    -- `aux b1 = w = u^2`, `aux (b1+1) = d2 = 1 + 2*δ`, `b1+2 .. b1+37`: mul, `b1+38 .. b1+44`:
    -- add1,
    -- `b1+45 .. b1+51`: add2 (`d2 + usq = w + 1`)
    if k % 2 = 0 then
      let sqCs :=
        symShiftMul (.aux b) (.aux b) (.aux b1) (b1 + 2) ++
        symShiftAdd (.aux b) (.aux b) (.aux (b1 + 1)) (b1 + 38) ++
        symShiftAdd (.aux (b1 + 1)) dst (.aux b1) (b1 + 45)
      (subCs ++ sqCs, 1 + subAux + 52)
    else
      -- `aux (b1 + 52) = usq = 1 + 2^(-2h)`, `aux (b1 + 53) = 1/2 + 2^(-(2h+1))`
      let sqCs :=
        symShiftMul (.aux b) (.aux b) (.aux b1) (b1 + 2) ++
        symShiftAdd (.aux b) (.aux b) (.aux (b1 + 1)) (b1 + 38) ++
        symShiftAdd (.aux (b1 + 1)) (.aux (b1 + 52)) (.aux b1) (b1 + 45) ++
        [ .addEq (.aux (b1 + 53)) (.aux (b1 + 53)) (.aux (b1 + 52)),
          .addEq (.aux (b1 + 53)) symVh dst ]
      (subCs ++ sqCs, 1 + subAux + 54)
termination_by k
decreasing_by omega

/-- Auxiliary real assignments witnessing completeness of `symPow2Shift`. -/
noncomputable def symPow2ShiftVals (k : ℕ) : List ℝ :=
  if k ≤ 120 then
    symHalveChainVals (k - 1) (1 / 2)
  else
    let h := k / 2
    let δ : ℝ := (2 : ℝ) ^ (-(h : ℤ))
    let u := 1 + δ
    let w := u * u
    let d2 := 1 + 2 * δ
    let usq := 1 + δ ^ 2
    let subVals := symPow2ShiftVals h
    let core := [u] ++ subVals ++ [w, d2] ++
      symShiftMulVals u u w ++ symShiftAddVals u u d2 ++ symShiftAddVals d2 usq w
    if k % 2 = 0 then core else core ++ [usq, 1 / 2 + δ ^ 2 / 2]
termination_by k
decreasing_by omega

theorem symPow2Shift_spec (k : ℕ) (hk : 2 ≤ k) :
    ∀ (dst : SymVar) (b : ℕ),
      let res := symPow2Shift k dst b
      let vals := symPow2ShiftVals k
      res.1.length ≤ k + 120 ∧
      vals.length = res.2 ∧
      (∀ M, 46 ≤ M → dst.Bound M → b + res.2 ≤ M → ∀ c ∈ res.1, c.Bound M) ∧
      (∀ τ, ConstsOk τ → (∀ c ∈ res.1, c.Sat τ) → τ dst = 1 + (2 : ℝ) ^ (-(k : ℤ))) ∧
      (∀ τ, ConstsOk τ → τ dst = 1 + (2 : ℝ) ^ (-(k : ℤ)) →
        (∀ j (hj : j < vals.length), τ (.aux (b + j)) = vals[j]'hj) →
        (∀ c ∈ res.1, c.Sat τ) ∧ ∀ j < vals.length, inRealBox (τ (.aux (b + j)))) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro dst b
    dsimp only
    rw [symPow2Shift, symPow2ShiftVals]
    by_cases hk120 : k ≤ 120
    · simp only [hk120, ↓reduceIte]
      obtain ⟨hl, hvl, hbd, hsd, hcp⟩ := symHalveChain_spec (k - 1) symV3h dst b (1 / 2)
      have hpow : (1 / 2 : ℝ) / (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ (-(k : ℤ)) := by
        rw [one_div, div_eq_mul_inv, ← mul_inv, ← pow_succ',
          show k - 1 + 1 = k by omega, zpow_neg, zpow_natCast]
      refine ⟨by rw [hl]; omega, hvl,
        fun M h46 hd hb ↦ hbd M h46 (by simp [SymVar.Bound, symV3h]; omega) hd hb,
        fun τ hc hsat ↦ ?_, fun τ hc hdst hg ↦ ?_⟩
      · have := hsd τ hc (by linarith [hc.2.2.1]) hsat (by omega)
        rwa [hpow] at this
      · exact hcp τ hc (by omega) (by norm_num) (by norm_num)
          (by linarith [hc.2.2.1]) (by rwa [hpow]) hg
    · simp only [hk120, ↓reduceIte]
      set h := k / 2
      have hh2 : 2 ≤ h := by omega
      have hhl : h < k := by omega
      obtain ⟨sl, svl, sbd, ssd, scp⟩ := ih h hhl hh2 (.aux b) (b + 1)
      set subCs := (symPow2Shift h (.aux b) (b + 1)).1
      set subAux := (symPow2Shift h (.aux b) (b + 1)).2
      set subVals := symPow2ShiftVals h
      have svl' : (symPow2ShiftVals h).length = subAux := svl
      set b1 := b + 1 + subAux
      set δ : ℝ := (2 : ℝ) ^ (-(h : ℤ))
      have hδ_pos : 0 < δ := by positivity
      have hδ_small : δ ≤ 1 / 16 := by
        have h4 : (4 : ℤ) ≤ (h : ℤ) := by omega
        calc δ = (2 : ℝ) ^ (-(h : ℤ)) := rfl
          _ ≤ (2 : ℝ) ^ (-4 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
          _ = 1 / 16 := by norm_num
      have hδ2_eq : δ ^ 2 = (2 : ℝ) ^ (-((2 * h : ℕ) : ℤ)) := by
        dsimp only [δ]; rw [sq, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; omega
      have hcore_sat {τ : SymVar → ℝ} {usqV : SymVar} (hc : ConstsOk τ)
          (husq : τ usqV = 1 + δ ^ 2)
          (hg_core : ∀ j (hj : j < 1 + subAux + 52),
            τ (.aux (b + j)) = ([1 + δ] ++ subVals ++
              [(1 + δ) * (1 + δ), 1 + 2 * δ] ++
              symShiftMulVals (1 + δ) (1 + δ) ((1 + δ) * (1 + δ)) ++
              symShiftAddVals (1 + δ) (1 + δ) (1 + 2 * δ) ++
              symShiftAddVals (1 + 2 * δ) (1 + δ ^ 2) ((1 + δ) * (1 + δ)))[j]'(by
                simp [svl, symShiftMulVals, symHuaSqVals, symShiftAddVals]; omega)) :
          (∀ c ∈ subCs ++ (symShiftMul (.aux b) (.aux b) (.aux b1) (b1 + 2) ++
              symShiftAdd (.aux b) (.aux b) (.aux (b1 + 1)) (b1 + 38) ++
              symShiftAdd (.aux (b1 + 1)) usqV (.aux b1) (b1 + 45)), c.Sat τ) ∧
            ∀ j < 1 + subAux + 52, inRealBox (τ (.aux (b + j))) := by
        have e_u : τ (.aux b) = 1 + δ := by simpa using hg_core 0 (by omega)
        have ⟨sub_s, sub_b⟩ := scp τ hc e_u (fun j hj ↦ by
          rw [show b + 1 + j = b + (1 + j) by omega, hg_core (1 + j) (by omega)]
          simp only [List.append_assoc]
          rw [List.getElem_append_right (by simp), List.getElem_append_left (by simp [hj])]
          simp)
        have hget52 (m : ℕ) (hm : m < 52) :
            τ (.aux (b1 + m)) = ([(1 + δ) * (1 + δ), 1 + 2 * δ] ++
              symShiftMulVals (1 + δ) (1 + δ) ((1 + δ) * (1 + δ)) ++
              symShiftAddVals (1 + δ) (1 + δ) (1 + 2 * δ) ++
              symShiftAddVals (1 + 2 * δ) (1 + δ ^ 2) ((1 + δ) * (1 + δ)))[m]'(by
                simp; omega) := by
          rw [show b1 + m = b + (1 + subAux + m) by omega, hg_core (1 + subAux + m) (by omega)]
          simp only [List.append_assoc]
          rw [List.getElem_append_right (by simp; omega),
            List.getElem_append_right (by simp [svl]; omega)]
          exact list_getElem_congr (by simp [svl]; omega) _
        have e_w : τ (.aux b1) = (1 + δ) * (1 + δ) := by simpa using hget52 0 (by omega)
        have e_d2 : τ (.aux (b1 + 1)) = 1 + 2 * δ := by simpa using hget52 1 (by omega)
        have ⟨mul_s, mul_b⟩ := symShiftMul_complete hc (x' := .aux b) (y' := .aux b)
          (z' := .aux b1) (b := b1 + 2) (by rw [e_u, e_w])
          (by rw [e_u, add_sub_cancel_left, abs_of_pos hδ_pos]; linarith)
          (by rw [e_u, add_sub_cancel_left, abs_of_pos hδ_pos]; linarith)
          (fun j hj ↦ by
            rw [e_u, e_w, show b1 + 2 + j = b1 + (2 + j) by omega, hget52 (2 + j) (by omega)]
            simp only [List.append_assoc]
            rw [List.getElem_append_right (by simp),
              List.getElem_append_left (by simp [hj])]
            exact list_getElem_congr (by simp) _)
        have ⟨a1_s, a1_b⟩ := symShiftAdd_complete hc (x' := .aux b) (y' := .aux b)
          (z' := .aux (b1 + 1)) (b := b1 + 38) (by rw [e_u, e_d2]; ring)
          (by rw [e_u, add_sub_cancel_left, abs_of_pos hδ_pos]; linarith)
          (by rw [e_u, add_sub_cancel_left, abs_of_pos hδ_pos]; linarith)
          (by rw [e_d2, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith)
          (fun j hj ↦ by
            rw [e_u, e_d2, show b1 + 38 + j = b1 + (38 + j) by omega, hget52 (38 + j) (by omega)]
            simp only [List.append_assoc]
            rw [List.getElem_append_right (by simp; omega),
              List.getElem_append_right (by simp; omega),
              List.getElem_append_left (by simp; omega)]
            exact list_getElem_congr (by simp; omega) _)
        have ⟨a2_s, a2_b⟩ := symShiftAdd_complete hc (x' := .aux (b1 + 1)) (y' := usqV)
          (z' := .aux b1) (b := b1 + 45) (by rw [e_d2, husq, e_w]; ring)
          (by rw [e_d2, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith)
          (by rw [husq, add_sub_cancel_left, abs_of_nonneg (sq_nonneg δ)]; nlinarith)
          (by rw [e_w, show (1 + δ) * (1 + δ) - 1 = 2 * δ + δ ^ 2 by ring,
            abs_of_nonneg (by positivity)]; nlinarith)
          (fun j hj ↦ by
            rw [e_d2, husq, e_w, show b1 + 45 + j = b1 + (45 + j) by omega,
              hget52 (45 + j) (by omega)]
            simp only [List.append_assoc]
            rw [List.getElem_append_right (by simp; omega),
              List.getElem_append_right (by simp; omega),
              List.getElem_append_right (by simp; omega)]
            exact list_getElem_congr (by simp; omega) _)
        refine ⟨fun c hcm ↦ ?_, fun j hj ↦ ?_⟩
        · simp only [List.mem_append] at hcm
          rcases hcm with hs | ((hm | ha1) | ha2)
          · exact sub_s c hs
          · exact mul_s c hm
          · exact a1_s c ha1
          · exact a2_s c ha2
        · by_cases h0 : j = 0
          · subst h0; rw [Nat.add_zero, e_u]; exact ⟨by linarith, by linarith⟩
          by_cases hsub : j < 1 + subAux
          · have := sub_b (j - 1) (by rw [svl]; omega)
            rwa [show b + 1 + (j - 1) = b + j by omega] at this
          by_cases h2 : j < 1 + subAux + 2
          · have : j = 1 + subAux ∨ j = 1 + subAux + 1 := by omega
            rcases this with rfl | rfl
            · rw [show b + (1 + subAux) = b1 by omega, e_w]
              exact ⟨by nlinarith, by nlinarith⟩
            · rw [show b + (1 + subAux + 1) = b1 + 1 by omega, e_d2]
              exact ⟨by linarith, by linarith⟩
          by_cases h38 : j < 1 + subAux + 38
          · have := mul_b (j - (1 + subAux + 2)) (by omega)
            rwa [show b1 + 2 + (j - (1 + subAux + 2)) = b + j by omega] at this
          by_cases h45 : j < 1 + subAux + 45
          · have := a1_b (j - (1 + subAux + 38)) (by omega)
            rwa [show b1 + 38 + (j - (1 + subAux + 38)) = b + j by omega] at this
          · have := a2_b (j - (1 + subAux + 45)) (by omega)
            rwa [show b1 + 45 + (j - (1 + subAux + 45)) = b + j by omega] at this
      have hcore_sound {τ : SymVar → ℝ} {usqV : SymVar} (hc : ConstsOk τ)
          (hsat : ∀ c ∈ subCs ++ (symShiftMul (.aux b) (.aux b) (.aux b1) (b1 + 2) ++
              symShiftAdd (.aux b) (.aux b) (.aux (b1 + 1)) (b1 + 38) ++
              symShiftAdd (.aux (b1 + 1)) usqV (.aux b1) (b1 + 45)), c.Sat τ) :
          τ usqV = 1 + δ ^ 2 := by
        have hu : τ (.aux b) = 1 + δ := ssd τ hc (fun c hcm ↦ hsat c (by simp [hcm]))
        have hw : τ (.aux b) * τ (.aux b) = τ (.aux b1) :=
          symShiftMul_sound (x' := .aux b) (y' := .aux b) (z' := .aux b1) (b := b1 + 2) hc
            (fun c hcm ↦ hsat c (by simp [hcm]))
        have hd2 := symShiftAdd_sound hc (x' := .aux b) (y' := .aux b) (z' := .aux (b1 + 1))
          (b := b1 + 38) (fun c hcm ↦ hsat c (by simp [hcm]))
        have hus := symShiftAdd_sound hc (x' := .aux (b1 + 1)) (y' := usqV) (z' := .aux b1)
          (b := b1 + 45) (fun c hcm ↦ hsat c (by simp [hcm]))
        rw [hu] at hw hd2; nlinarith
      by_cases heven : k % 2 = 0
      · simp only [heven, ↓reduceIte]
        have hk_eq : 2 * h = k := by omega
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simp only [List.length_append, symShiftMul, symHuaSq, symShiftAdd, List.length_cons,
            List.length_nil]; omega
        · simp only [List.length_append, svl', symShiftMulVals_length, symShiftAddVals_length,
            List.length_cons, List.length_nil]
        · intro M h46 hd hb c hc
          simp only [List.mem_append] at hc
          rcases hc with hs | ((hm | ha1) | ha2)
          · exact sbd M h46 (by simp [SymVar.Bound]; omega) (by omega) c hs
          · exact symShiftMul_bound (by simp [SymVar.Bound]; omega) (by simp [SymVar.Bound]; omega)
              (by simp [SymVar.Bound]; omega) h46 (by omega) c hm
          · exact symShiftAdd_bound (by simp [SymVar.Bound]; omega) (by simp [SymVar.Bound]; omega)
              (by simp [SymVar.Bound]; omega) h46 (by omega) c ha1
          · exact symShiftAdd_bound (by simp [SymVar.Bound]; omega) hd
              (by simp [SymVar.Bound]; omega) h46 (by omega) c ha2
        · intro τ hc hsat
          rw [hcore_sound hc hsat, hδ2_eq, hk_eq]
        · intro τ hc hdst hg
          have hlen : ([1 + δ] ++ subVals ++ [(1 + δ) * (1 + δ), 1 + 2 * δ] ++
              symShiftMulVals (1 + δ) (1 + δ) ((1 + δ) * (1 + δ)) ++
              symShiftAddVals (1 + δ) (1 + δ) (1 + 2 * δ) ++
              symShiftAddVals (1 + 2 * δ) (1 + δ ^ 2) ((1 + δ) * (1 + δ))).length =
              1 + subAux + 52 := by
            simp [svl, symShiftMulVals, symHuaSqVals, symShiftAddVals]; omega
          rw [hlen]
          exact hcore_sat hc (by rw [hdst, hδ2_eq,
            hk_eq]) (fun j hj ↦ hg j (by rw [hlen]; exact hj))
      · simp only [heven, ↓reduceIte]
        have hk_eq : 2 * h + 1 = k := by omega
        have hhalf : δ ^ 2 / 2 = (2 : ℝ) ^ (-(k : ℤ)) := by
          rw [hδ2_eq, div_eq_mul_inv, show (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-1 : ℤ) by norm_num,
            ← zpow_add₀ (by norm_num)]; congr 1; push_cast; omega
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simp only [List.length_append, symShiftMul, symHuaSq, symShiftAdd, List.length_cons,
            List.length_nil]; omega
        · simp only [List.length_append, svl', symShiftMulVals_length, symShiftAddVals_length,
            List.length_cons, List.length_nil]
        · intro M h46 hd hb c hc
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with hs | (((hm | ha1) | ha2) | (rfl | rfl))
          · exact sbd M h46 (by simp [SymVar.Bound]; omega) (by omega) c hs
          · exact symShiftMul_bound (by simp [SymVar.Bound]; omega) (by simp [SymVar.Bound]; omega)
              (by simp [SymVar.Bound]; omega) h46 (by omega) c hm
          · exact symShiftAdd_bound (by simp [SymVar.Bound]; omega) (by simp [SymVar.Bound]; omega)
              (by simp [SymVar.Bound]; omega) h46 (by omega) c ha1
          · exact symShiftAdd_bound (by simp [SymVar.Bound]; omega)
              (by simp [SymVar.Bound]; omega) (by simp [SymVar.Bound]; omega) h46 (by omega) c ha2
          · exact ⟨by simp [SymVar.Bound]; omega, by simp [SymVar.Bound]; omega,
              by simp [SymVar.Bound]; omega⟩
          · exact ⟨by simp [SymVar.Bound]; omega, by simp [SymVar.Bound, symVh]; omega, hd⟩
        · intro τ hc hsat
          have husq : τ (.aux (b1 + 52)) = 1 + δ ^ 2 :=
            hcore_sound hc (fun c hcm ↦ by
              simp only [List.mem_append] at hcm
              rcases hcm with hs | ((h1 | h2) | h3)
              · exact hsat c (by simp [hs])
              · exact hsat c (by simp [h1])
              · exact hsat c (by simp [h2])
              · exact hsat c (by simp [h3]))
          have e1 : τ (.aux (b1 + 53)) + τ (.aux (b1 + 53)) = τ (.aux (b1 + 52)) :=
            hsat (.addEq (.aux (b1 + 53)) (.aux (b1 + 53)) (.aux (b1 + 52))) (by simp)
          have e2 : τ (.aux (b1 + 53)) + τ symVh = τ dst :=
            hsat (.addEq (.aux (b1 + 53)) symVh dst) (by simp)
          have hh := hc.2.1; rw [← hhalf]; linarith
        · intro τ hc hdst hg
          have hclen : ([1 + δ] ++ subVals ++ [(1 + δ) * (1 + δ), 1 + 2 * δ] ++
              symShiftMulVals (1 + δ) (1 + δ) ((1 + δ) * (1 + δ)) ++
              symShiftAddVals (1 + δ) (1 + δ) (1 + 2 * δ) ++
              symShiftAddVals (1 + 2 * δ) (1 + δ ^ 2) ((1 + δ) * (1 + δ))).length =
              1 + subAux + 52 := by
            simp [svl, symShiftMulVals, symHuaSqVals, symShiftAddVals]; omega
          have e52 : τ (.aux (b1 + 52)) = 1 + δ ^ 2 := by
            rw [show b1 + 52 = b + (1 + subAux + 52) by omega,
              hg (1 + subAux + 52) (by simp [svl']; omega),
              List.getElem_append_right (by simp [svl'])]
            have hidx : 1 + subAux + 52 -
                ([1 + δ] ++ subVals ++ [(1 + δ) * (1 + δ), 1 + 2 * δ] ++
                  symShiftMulVals (1 + δ) (1 + δ) ((1 + δ) * (1 + δ)) ++
                  symShiftAddVals (1 + δ) (1 + δ) (1 + 2 * δ) ++
                  symShiftAddVals (1 + 2 * δ) (1 + δ ^ 2) ((1 + δ) * (1 + δ))).length = 0 := by
              rw [hclen]; omega
            simp only [show (2 : ℝ) ^ (-(h : ℤ)) = δ from rfl,
              show symPow2ShiftVals h = subVals from rfl, hidx, List.getElem_cons_zero]
          have e53 : τ (.aux (b1 + 53)) = 1 / 2 + δ ^ 2 / 2 := by
            rw [show b1 + 53 = b + (1 + subAux + 53) by omega,
              hg (1 + subAux + 53) (by simp [svl']; omega),
              List.getElem_append_right (by simp [svl'])]
            have hidx : 1 + subAux + 53 -
                ([1 + δ] ++ subVals ++ [(1 + δ) * (1 + δ), 1 + 2 * δ] ++
                  symShiftMulVals (1 + δ) (1 + δ) ((1 + δ) * (1 + δ)) ++
                  symShiftAddVals (1 + δ) (1 + δ) (1 + 2 * δ) ++
                  symShiftAddVals (1 + 2 * δ) (1 + δ ^ 2) ((1 + δ) * (1 + δ))).length = 1 := by
              rw [hclen]; omega
            simp only [show (2 : ℝ) ^ (-(h : ℤ)) = δ from rfl,
              show symPow2ShiftVals h = subVals from rfl, hidx,
              List.getElem_cons_succ, List.getElem_cons_zero]
          have ⟨cs_s, cs_b⟩ := hcore_sat hc e52 (fun j hj ↦ by
            rw [hg j (by simp [svl']; omega),
              List.getElem_append_left (by simp [svl']; omega)])
          have hh := hc.2.1
          refine ⟨fun c hcm ↦ ?_, fun j hj ↦ ?_⟩
          · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hcm
            rcases hcm with hs | ((((h1 | h2) | h3) | (rfl | rfl)))
            · exact cs_s c (by simp [hs])
            · exact cs_s c (by simp [h1])
            · exact cs_s c (by simp [h2])
            · exact cs_s c (by simp [h3])
            · simp only [SymInv.Sat, e52, e53]; linarith
            · simp only [SymInv.Sat, e53, hh, hdst, ← hhalf]; linarith
          · simp only [List.length_append, svl', symShiftMulVals_length, symShiftAddVals_length,
              List.length_cons, List.length_nil] at hj
            by_cases hjc : j < 1 + subAux + 52
            · exact cs_b j hjc
            · have : j = 1 + subAux + 52 ∨ j = 1 + subAux + 53 := by omega
              rcases this with rfl | rfl
              · rw [show b + (1 + subAux + 52) = b1 + 52 by omega, e52]
                exact ⟨by nlinarith, by nlinarith⟩
              · rw [show b + (1 + subAux + 53) = b1 + 53 by omega, e53]
                exact ⟨by nlinarith, by nlinarith⟩


@[simp] theorem SymVar.resolve_inp0 (a : CqAtom) (b : ℕ) : (SymVar.inp 0).resolve a b = a.x := rfl
@[simp] theorem SymVar.resolve_inp1 (a : CqAtom) (b : ℕ) : (SymVar.inp 1).resolve a b = a.y := rfl
@[simp] theorem SymVar.resolve_inp2 (a : CqAtom) (b : ℕ) : (SymVar.inp 2).resolve a b = a.z := rfl
@[simp] theorem SymVar.resolve_inp3 (a : CqAtom) (b : ℕ) : (SymVar.inp 3).resolve a b = a.w := rfl
@[simp]
theorem SymVar.resolve_aux (a : CqAtom) (b j : ℕ) : (SymVar.aux j).resolve a b = b + j := rfl

@[simp]
theorem SymInv.resolve_eqOne (a : CqAtom) (b : ℕ) (x : SymVar) :
    (SymInv.eqOne x).resolve a b = .eqOne (x.resolve a b) := rfl

@[simp]
theorem SymInv.resolve_addEq (a : CqAtom) (b : ℕ) (x y z : SymVar) :
    (SymInv.addEq x y z).resolve a b =
      .addEq (x.resolve a b) (y.resolve a b) (z.resolve a b) := rfl

@[simp]
theorem SymInv.resolve_mulOne (a : CqAtom) (b : ℕ) (x y : SymVar) :
    (SymInv.mulOne x y).resolve a b = .mulOne (x.resolve a b) (y.resolve a b) := rfl

@[simp] theorem SymVar.bound_inp (M : ℕ) (i : Fin 4) : (SymVar.inp i).Bound M ↔ True := Iff.rfl
@[simp] theorem SymVar.bound_aux (M j : ℕ) : (SymVar.aux j).Bound M ↔ j < M := Iff.rfl

@[simp]
theorem SymInv.bound_eqOne (M : ℕ) (x : SymVar) : (SymInv.eqOne x).Bound M ↔ x.Bound M := Iff.rfl
theorem SymInv.bound_addEq (M : ℕ) (x y z : SymVar) :
    (SymInv.addEq x y z).Bound M ↔ x.Bound M ∧ y.Bound M ∧ z.Bound M := Iff.rfl
theorem SymInv.bound_mulOne (M : ℕ) (x y : SymVar) :
    (SymInv.mulOne x y).Bound M ↔ x.Bound M ∧ y.Bound M := Iff.rfl

@[simp] theorem SymInv.sat_eqOne (τ : SymVar → ℝ) (x : SymVar) :
    (SymInv.eqOne x).Sat τ ↔ τ x = 1 := Iff.rfl
@[simp] theorem SymInv.sat_addEq (τ : SymVar → ℝ) (x y z : SymVar) :
    (SymInv.addEq x y z).Sat τ ↔ τ x + τ y = τ z := Iff.rfl
@[simp] theorem SymInv.sat_mulOne (τ : SymVar → ℝ) (x y : SymVar) :
    (SymInv.mulOne x y).Sat τ ↔ τ x * τ y = 1 := Iff.rfl

@[simp] theorem symConstGadget_length : symConstGadget.length = 6 := rfl
@[simp] theorem symConstVals_length : symConstVals.length = 6 := rfl

theorem symConstGadget_bound {M : ℕ} (hM : 46 ≤ M) :
    ∀ c ∈ symConstGadget, c.Bound M := by
  intro c hc
  simp only [symConstGadget, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [SymInv.Bound, SymVar.Bound, symV1, symVh, symV3h, symV3q, symV7q, symV7e]; omega)

theorem symConstVals_inRealBox : ∀ v ∈ symConstVals, inRealBox v := by
  intro v hv
  simp only [symConstVals, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [inRealBox_iff]; norm_num)

theorem symConstVals_mem_algebraicSubfield (d : ℕ) :
    ∀ v ∈ symConstVals, v ∈ algebraicSubfield d := by
  intro v hv
  simp only [symConstVals, List.mem_cons, List.not_mem_nil, or_false] at hv
  have h1 : (1 : ℝ) ∈ algebraicSubfield d := (algebraicSubfield d).one_mem
  have hnat (k : ℕ) : (k : ℝ) ∈ algebraicSubfield d := (algebraicSubfield d).natCast_mem k
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1
  · exact div_mem h1 (hnat 2)
  · exact div_mem (hnat 3) (hnat 2)
  · exact div_mem (hnat 3) (hnat 4)
  · exact div_mem (hnat 7) (hnat 4)
  · exact div_mem (hnat 7) (hnat 8)

theorem symConstGadget_sat_of_vals {τ : SymVar → ℝ}
    (h : ∀ j (hj : j < 6), τ (.aux (40 + j)) = symConstVals[j]'(by simpa using hj)) :
    ∀ c ∈ symConstGadget, c.Sat τ ∧ ConstsOk τ := by
  have hok : ConstsOk τ :=
    ⟨by simpa [symV1, symConstVals] using h 0 (by decide),
     by simpa [symVh, symConstVals] using h 1 (by decide),
     by simpa [symV3h, symConstVals] using h 2 (by decide),
     by simpa [symV3q, symConstVals] using h 3 (by decide),
     by simpa [symV7q, symConstVals] using h 4 (by decide),
     by simpa [symV7e, symConstVals] using h 5 (by decide)⟩
  rcases hok with ⟨c0, c1, c2, c3, c4, c5⟩
  intro c hc
  refine ⟨?_, c0, c1, c2, c3, c4, c5⟩
  simp only [symConstGadget, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [SymInv.Sat, c0, c1, c2, c3, c4, c5]

theorem symV1_eq : symV1 = .aux 40 := rfl

end Papers.arxiv_2605_23517
