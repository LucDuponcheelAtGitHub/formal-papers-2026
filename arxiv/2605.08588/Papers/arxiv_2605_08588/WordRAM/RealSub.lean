module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shyan Akmal, Nick Fischer, "Node-Weighted
   Triangles: Faster and Simpler", arXiv:2605.08588, https://arxiv.org/abs/2605.08588. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_08588.Combinatorics
public import CslibFrontier.Computability.GenericRAM.Algebraic
public import CslibFrontier.Computability.WordRAM.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real-RAM Structured Execution and Matrix-Multiplication Callee (`RealSub`)

Provides structured programming, certified cost-exact compilation to
`Cslib.GenericRAM.Algebraic.real` (exact real arithmetic and comparison alongside `w`-bit word
addressing/arithmetic in unit time), and a `RealMMCallee` interface with a concrete `O(s^3)`
`naiveRealMMCallee` witness for **Section 4 — Real Weights** (`main.tex:495-499`).
-/

public section

namespace Papers.arxiv_2605_08588

open Cslib Cslib.GenericRAM

/-! ### 1. Structured Programs over `Cslib.GenericRAM.Algebraic.real` -/

/-- Machine state type over `Algebraic.real` with `r` registers. -/
abbrev RealData (r : ℕ) := GenericRAM.Data Algebraic.real r
/-- Conditional expression type over `Algebraic.real`. -/
abbrev RealCond (r : ℕ) := GenericRAM.Cond Algebraic.real r
/-- Primitive operation type over `Algebraic.real`. -/
abbrev RealOp (r : ℕ) := GenericRAM.Op Algebraic.real r
/-- Flat program type over `Algebraic.real`. -/
abbrev RealProgram (r : ℕ) := GenericRAM.Program Algebraic.real r

/-- Structured programs over `Cslib.GenericRAM.Algebraic.real`. -/
inductive RealCode (r : ℕ) where
  | op (o : RealOp r)
  | seq (c₁ c₂ : RealCode r)
  | branch (c : RealCond r) (pos neg : RealCode r)
  | loop (c : RealCond r) (body : RealCode r)

namespace RealCode

/-- Number of flat instructions emitted by `RealCode.assemble`. -/
@[simp] def size {r : ℕ} : RealCode r → ℕ
  | .op _ => 1
  | .seq c₁ c₂ => c₁.size + c₂.size
  | .branch _ pos neg => neg.size + pos.size + 2
  | .loop _ body => body.size + 3

theorem size_op {r : ℕ} (o : RealOp r) : (RealCode.op o).size = 1 := by rfl
theorem size_seq {r : ℕ} (c₁ c₂ : RealCode r) :
    (RealCode.seq c₁ c₂).size = c₁.size + c₂.size := by rfl
theorem size_branch {r : ℕ} (c : RealCond r) (pos neg : RealCode r) :
    (RealCode.branch c pos neg).size = neg.size + pos.size + 2 := by rfl
theorem size_loop {r : ℕ} (c : RealCond r) (body : RealCode r) :
    (RealCode.loop c body).size = body.size + 3 := by rfl

/-- Assemble a `RealCode` block at program counter `pc`. -/
@[expose] def assemble {r : ℕ} : RealCode r → ℕ → RealProgram r
  | .op o, _ => [.op o]
  | .seq c₁ c₂, pc => c₁.assemble pc ++ c₂.assemble (pc + c₁.size)
  | .branch c pos neg, pc =>
    .branch c (pc + neg.size + 2) :: neg.assemble (pc + 1) ++
      .jump (pc + neg.size + pos.size + 2) :: pos.assemble (pc + neg.size + 2)
  | .loop c body, pc =>
    .branch c (pc + 2) :: .jump (pc + body.size + 3) :: body.assemble (pc + 2) ++ [.jump pc]

@[simp] theorem length_assemble {r : ℕ} (c : RealCode r) (pc : ℕ) :
    (c.assemble pc).length = c.size := by
  induction c generalizing pc with
  | op => simp [assemble, size]
  | seq c₁ c₂ ih₁ ih₂ => simp [assemble, size, ih₁, ih₂]
  | branch c pos neg ihp ihn => simp [assemble, size, ihp, ihn]; omega
  | loop c body ih => simp [assemble, size, ih]

/-- Complete flat `Algebraic.real` program ending in `.halt out`. -/
@[expose] def program {r : ℕ} (c : RealCode r) (out : Fin r) : RealProgram r :=
  c.assemble 0 ++ [.halt out]

/-- Rename registers via `f : Fin r → Fin r'`. -/
def renameOp {r r' : ℕ} (f : Fin r → Fin r') : RealOp r → RealOp r'
  | .const d c => .const (f d) c
  | .copy d s => .copy (f d) (f s)
  | .alu fn d args => .alu fn (f d) (f ∘ args)
  | .load d a => .load (f d) (f a)
  | .store a s => .store (f a) (f s)

/-- Rename condition registers via `f : Fin r → Fin r'`. -/
def renameCond {r r' : ℕ} (f : Fin r → Fin r') : RealCond r → RealCond r'
  | .test t args => .test t (f ∘ args)

/-- Rename registers of a structured `RealCode` block via `f : Fin r → Fin r'`. -/
def rename {r r' : ℕ} (f : Fin r → Fin r') : RealCode r → RealCode r'
  | .op o => .op (renameOp f o)
  | .seq c₁ c₂ => .seq (c₁.rename f) (c₂.rename f)
  | .branch c pos neg => .branch (renameCond f c) (pos.rename f) (neg.rename f)
  | .loop c body => .loop (renameCond f c) (body.rename f)

@[simp] theorem size_rename {r r' : ℕ} (f : Fin r → Fin r') (c : RealCode r) :
    (c.rename f).size = c.size := by
  induction c with
  | op => rfl
  | seq c₁ c₂ ih₁ ih₂ => simp [rename, size, ih₁, ih₂]
  | branch _ pos neg ihp ihn => simp [rename, size, ihp, ihn]
  | loop _ body ih => simp [rename, size, ih]

end RealCode

/-- Big-step instruction-exact execution relation for `RealCode`. -/
inductive RealExec (w : ℕ) {r : ℕ} : RealCode r → RealData r → RealData r → ℕ → Prop
  | op {o : RealOp r} {x y : RealData r} :
    o.eval w x = some y → RealExec w (.op o) x y 1
  | seq {c₁ c₂ : RealCode r} {x y z : RealData r} {t₁ t₂ : ℕ} :
    RealExec w c₁ x y t₁ → RealExec w c₂ y z t₂ → RealExec w (.seq c₁ c₂) x z (t₁ + t₂)
  | branch_pos {c : RealCond r} {pos neg : RealCode r} {x y : RealData r} {t : ℕ} :
    c.eval w x = some true → RealExec w pos x y t →
    RealExec w (.branch c pos neg) x y (t + 1)
  | branch_neg {c : RealCond r} {pos neg : RealCode r} {x y : RealData r} {t : ℕ} :
    c.eval w x = some false → RealExec w neg x y t →
    RealExec w (.branch c pos neg) x y (t + 2)
  | loop_exit {c : RealCond r} {body : RealCode r} {x : RealData r} :
    c.eval w x = some false → RealExec w (.loop c body) x x 2
  | loop_iter {c : RealCond r} {body : RealCode r} {x y z : RealData r} {t₁ t₂ : ℕ} :
    c.eval w x = some true → RealExec w body x y t₁ →
    RealExec w (.loop c body) y z t₂ →
    RealExec w (.loop c body) x z (t₁ + t₂ + 2)

/-- Bounded-time execution of `RealCode`. -/
@[expose] def RealExecWithin (w : ℕ) {r : ℕ} (c : RealCode r) (x y : RealData r) (T : ℕ) : Prop :=
  ∃ t ≤ T, RealExec w c x y t

theorem RealExec.within {w T : ℕ} {r : ℕ} {c : RealCode r} {x y : RealData r}
    (h : RealExec w c x y T) : RealExecWithin w c x y T := ⟨T, le_rfl, h⟩

theorem RealExecWithin.mono {w T T' : ℕ} {r : ℕ} {c : RealCode r} {x y : RealData r}
    (h : RealExecWithin w c x y T) (hle : T ≤ T') : RealExecWithin w c x y T' :=
  let ⟨t, ht, he⟩ := h; ⟨t, ht.trans hle, he⟩

theorem RealExecWithin.seq {w T₁ T₂ : ℕ} {r : ℕ} {c₁ c₂ : RealCode r}
    {x y z : RealData r} (h₁ : RealExecWithin w c₁ x y T₁)
    (h₂ : RealExecWithin w c₂ y z T₂) :
    RealExecWithin w (.seq c₁ c₂) x z (T₁ + T₂) :=
  let ⟨t₁, ht₁, he₁⟩ := h₁
  let ⟨t₂, ht₂, he₂⟩ := h₂
  ⟨t₁ + t₂, Nat.add_le_add ht₁ ht₂, .seq he₁ he₂⟩

theorem RealExecWithin.branch_pos {w T : ℕ} {r : ℕ} {c : RealCond r}
    {pos neg : RealCode r} {x y : RealData r}
    (hc : c.eval w x = some true) (h : RealExecWithin w pos x y T) :
    RealExecWithin w (.branch c pos neg) x y (T + 1) :=
  let ⟨t, ht, he⟩ := h; ⟨t + 1, by omega, .branch_pos hc he⟩

theorem RealExecWithin.branch_neg {w T : ℕ} {r : ℕ} {c : RealCond r}
    {pos neg : RealCode r} {x y : RealData r}
    (hc : c.eval w x = some false) (h : RealExecWithin w neg x y T) :
    RealExecWithin w (.branch c pos neg) x y (T + 2) :=
  let ⟨t, ht, he⟩ := h; ⟨t + 2, by omega, .branch_neg hc he⟩

theorem RealExecWithin.loop_exit {w : ℕ} {r : ℕ} {c : RealCond r} {body : RealCode r}
    {x : RealData r} (hc : c.eval w x = some false) :
    RealExecWithin w (.loop c body) x x 2 :=
  ⟨2, le_rfl, .loop_exit hc⟩

theorem RealExecWithin.loop_iter {w T₁ T₂ : ℕ} {r : ℕ} {c : RealCond r} {body : RealCode r}
    {x y z : RealData r} (hc : c.eval w x = some true)
    (h₁ : RealExecWithin w body x y T₁) (h₂ : RealExecWithin w (.loop c body) y z T₂) :
    RealExecWithin w (.loop c body) x z (T₁ + T₂ + 2) :=
  let ⟨t₁, ht₁, he₁⟩ := h₁
  let ⟨t₂, ht₂, he₂⟩ := h₂
  ⟨t₁ + t₂ + 2, by omega, .loop_iter hc he₁ he₂⟩

theorem RealExecWithin.loop_invariant {w T : ℕ} {r : ℕ} {c : RealCond r} {body : RealCode r}
    (I : RealData r → Prop) (μ : RealData r → ℕ)
    (hbody : ∀ x, I x → c.eval w x = some true →
      ∃ y, RealExecWithin w body x y T ∧ I y ∧ μ y < μ x)
    (hfalse : ∀ x, I x → c.eval w x = some true ∨ c.eval w x = some false)
    {x : RealData r} (hx : I x) :
    ∃ y, RealExecWithin w (.loop c body) x y (μ x * (T + 2) + 2) ∧
      I y ∧ c.eval w y = some false := by
  induction hm : μ x using Nat.strong_induction_on generalizing x with
  | _ m ih =>
    subst hm
    rcases hfalse x hx with hc | hc
    · obtain ⟨y, hy, hIy, hμ⟩ := hbody x hx hc
      obtain ⟨z, hz, hIz, hcz⟩ := ih (μ y) hμ hIy rfl
      refine ⟨z, (loop_iter hc hy hz).mono ?_, hIz, hcz⟩
      have h1 : (μ y + 1) * (T + 2) ≤ μ x * (T + 2) :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hμ)
      rw [Nat.succ_mul] at h1; omega
    · exact ⟨x, (loop_exit hc).mono (by omega), hx, hc⟩

theorem RealExecWithin.loop_potential {w : ℕ} {r : ℕ} {c : RealCond r} {body : RealCode r}
    (I : RealData r → Prop) (Φ : RealData r → ℕ)
    (hbody : ∀ x, I x → c.eval w x = some true →
      ∃ y T, RealExecWithin w body x y T ∧ I y ∧ T + 2 + Φ y ≤ Φ x)
    (hfalse : ∀ x, I x → c.eval w x = some true ∨ c.eval w x = some false)
    {x : RealData r} (hx : I x) :
    ∃ y, RealExecWithin w (.loop c body) x y (Φ x + 2) ∧
      I y ∧ c.eval w y = some false := by
  induction hm : Φ x using Nat.strong_induction_on generalizing x with
  | _ m ih =>
    subst hm
    rcases hfalse x hx with hc | hc
    · obtain ⟨y, T, hy, hIy, hΦ⟩ := hbody x hx hc
      obtain ⟨z, hz, hIz, hcz⟩ := ih (Φ y) (by omega) hIy rfl
      exact ⟨z, (loop_iter hc hy hz).mono (by omega), hIz, hcz⟩
    · exact ⟨x, (loop_exit hc).mono (by omega), hx, hc⟩

/-! ### 2. Assembly Correctness into `GenericRAM.Runs` and `GenericRAM.Executes` -/

private theorem contains_getElem? {α : Type*} {p pre q post : List α} {base : ℕ}
    (hp : p = pre ++ q ++ post) (hpre : pre.length = base) {i : ℕ} (hi : i < q.length) :
    p[base + i]? = some q[i] := by
  subst hp hpre
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _)]
  simp only [Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi]

private theorem realExec_runs_aux {w : ℕ} {r : ℕ} {p : RealProgram r}
    {c : RealCode r} {x y : RealData r} {t pc : ℕ}
    (he : RealExec w c x y t) (hbound : pc + c.size < 2 ^ w)
    (hsub : ∃ pre post, p = pre ++ c.assemble pc ++ post ∧ pre.length = pc) :
    GenericRAM.Runs w p ⟨pc, x⟩ ⟨pc + c.size, y⟩ t := by
  induction he generalizing pc with
  | @op o x y ho =>
    obtain ⟨pre, post, hp, hpre⟩ := hsub
    have hget : p[pc]? = some (.op o) := by
      simpa [RealCode.assemble] using
        contains_getElem? hp hpre (i := 0) (by simp [RealCode.assemble])
    have hpc0 : pc < 2 ^ w := by simp [RealCode.size] at hbound; omega
    have hpc1 : pc + 1 < 2 ^ w := by simpa [RealCode.size] using hbound
    have hstep : GenericRAM.Next w p ⟨pc, x⟩ ⟨pc + 1, y⟩ := by
      simp [GenericRAM.Next, GenericRAM.step, Algebraic.real, hpc0, hget, ho,
        GenericRAM.Outcome.continue, hpc1]
    simpa [RealCode.size] using Relation.RelatesInSteps.single hstep
  | @seq c₁ c₂ x y z t₁ t₂ h₁ h₂ ih₁ ih₂ =>
    obtain ⟨pre, post, hp, hpre⟩ := hsub
    have hsub1 : ∃ pre1 post1, p = pre1 ++ c₁.assemble pc ++ post1 ∧ pre1.length = pc :=
      ⟨pre, c₂.assemble (pc + c₁.size) ++ post,
        by simpa [RealCode.assemble, List.append_assoc] using hp, hpre⟩
    have hsub2 : ∃ pre2 post2, p = pre2 ++ c₂.assemble (pc + c₁.size) ++ post2 ∧
        pre2.length = pc + c₁.size :=
      ⟨pre ++ c₁.assemble pc, post,
        by simpa [RealCode.assemble, List.append_assoc] using hp,
        by simp [hpre]⟩
    have hr1 := ih₁ (by simp [RealCode.size] at hbound; omega) hsub1
    have hr2 := ih₂ (by simp [RealCode.size] at hbound; omega) hsub2
    simpa [RealCode.size, Nat.add_assoc] using hr1.trans hr2
  | @branch_pos c pos neg x y t hc hp ih =>
    obtain ⟨pre, post, hp', hpre⟩ := hsub
    have hget : p[pc]? = some (.branch c (pc + neg.size + 2)) := by
      have := contains_getElem? hp' hpre (i := 0) (by simp [RealCode.assemble])
      simpa [RealCode.assemble] using this
    have hpc0 : pc < 2 ^ w := by simp [RealCode.size] at hbound; omega
    have hpcT : pc + neg.size + 2 < 2 ^ w := by simp [RealCode.size] at hbound; omega
    have hstep : GenericRAM.Next w p ⟨pc, x⟩ ⟨pc + neg.size + 2, x⟩ := by
      simp [GenericRAM.Next, GenericRAM.step, Algebraic.real, hpc0, hget, hc,
        GenericRAM.Outcome.continue, hpcT]
    have hsubPos : ∃ pre1 post1, p = pre1 ++ pos.assemble (pc + neg.size + 2) ++ post1 ∧
        pre1.length = pc + neg.size + 2 := by
      refine ⟨pre ++ [.branch c (pc + neg.size + 2)] ++ neg.assemble (pc + 1) ++
          [.jump (pc + neg.size + pos.size + 2)], post, ?_, ?_⟩
      · simpa [RealCode.assemble, List.append_assoc] using hp'
      · simp [hpre]; omega
    have hr := ih (by simp [RealCode.size] at hbound; omega) hsubPos
    have hr' : GenericRAM.Runs w p ⟨pc + neg.size + 2, x⟩
        ⟨pc + (neg.size + pos.size + 2), y⟩ t := by
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hr
    simpa [RealCode.size, Nat.add_comm] using hr'.head _ _ _ _ hstep
  | @branch_neg c pos neg x y t hc hn ih =>
    obtain ⟨pre, post, hp', hpre⟩ := hsub
    have hget0 : p[pc]? = some (.branch c (pc + neg.size + 2)) := by
      have := contains_getElem? hp' hpre (i := 0) (by simp [RealCode.assemble])
      simpa [RealCode.assemble] using this
    have hgetJ : p[pc + neg.size + 1]? = some (.jump (pc + neg.size + pos.size + 2)) := by
      have hlen : ((RealCode.branch c pos neg).assemble pc).length = neg.size + pos.size + 2 := by
        simp [RealCode.size]
      have := contains_getElem? hp' hpre (i := neg.size + 1) (by omega)
      have hass : ((RealCode.branch c pos neg).assemble pc)[neg.size + 1]'(by omega) =
          .jump (pc + neg.size + pos.size + 2) := by
        simp only [RealCode.assemble, List.cons_append, List.getElem_cons_succ]
        rw [List.getElem_append_right (by simp)]
        simp
      rwa [← Nat.add_assoc, hass] at this
    have hpc0 : pc < 2 ^ w := by simp [RealCode.size] at hbound; omega
    have hpc1 : pc + 1 < 2 ^ w := by simp [RealCode.size] at hbound; omega
    have hpcEnd : pc + neg.size + pos.size + 2 < 2 ^ w := by
      simp [RealCode.size] at hbound; omega
    have hstep1 : GenericRAM.Next w p ⟨pc, x⟩ ⟨pc + 1, x⟩ := by
      simp [GenericRAM.Next, GenericRAM.step, Algebraic.real, hpc0, hget0, hc,
        GenericRAM.Outcome.continue, hpc1]
    have hsubNeg : ∃ pre1 post1, p = pre1 ++ neg.assemble (pc + 1) ++ post1 ∧
        pre1.length = pc + 1 := by
      refine ⟨pre ++ [.branch c (pc + neg.size + 2)],
        .jump (pc + neg.size + pos.size + 2) :: pos.assemble (pc + neg.size + 2) ++ post, ?_, ?_⟩
      · simpa [RealCode.assemble, List.append_assoc] using hp'
      · simp [hpre]
    have hr := ih (by simp [RealCode.size] at hbound; omega) hsubNeg
    have hstepJ : GenericRAM.Next w p ⟨pc + 1 + neg.size, y⟩
        ⟨pc + neg.size + pos.size + 2, y⟩ := by
      have hpcJ : pc + neg.size + 1 < 2 ^ w := by simp [RealCode.size] at hbound; omega
      rw [show pc + 1 + neg.size = pc + neg.size + 1 from by omega]
      simp [GenericRAM.Next, GenericRAM.step, Algebraic.real, hpcJ, hgetJ,
        GenericRAM.Outcome.continue, hpcEnd]
    have htotal := (hr.head _ _ _ _ hstep1).trans (Relation.RelatesInSteps.single hstepJ)
    simpa [RealCode.size, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using htotal
  | @loop_exit c body x hc =>
    obtain ⟨pre, post, hp', hpre⟩ := hsub
    have hget0 : p[pc]? = some (.branch c (pc + 2)) := by
      have := contains_getElem? hp' hpre (i := 0) (by simp [RealCode.assemble])
      simpa [RealCode.assemble] using this
    have hget1 : p[pc + 1]? = some (.jump (pc + body.size + 3)) := by
      have := contains_getElem? hp' hpre (i := 1) (by simp [RealCode.assemble])
      simpa [RealCode.assemble] using this
    have hpc0 : pc < 2 ^ w := by simp [RealCode.size] at hbound; omega
    have hpc1 : pc + 1 < 2 ^ w := by simp [RealCode.size] at hbound; omega
    have hpcEnd : pc + body.size + 3 < 2 ^ w := by simp [RealCode.size] at hbound; omega
    have hstep1 : GenericRAM.Next w p ⟨pc, x⟩ ⟨pc + 1, x⟩ := by
      simp [GenericRAM.Next, GenericRAM.step, Algebraic.real, hpc0, hget0, hc,
        GenericRAM.Outcome.continue, hpc1]
    have hstep2 : GenericRAM.Next w p ⟨pc + 1, x⟩ ⟨pc + body.size + 3, x⟩ := by
      simp [GenericRAM.Next, GenericRAM.step, Algebraic.real, hpc1, hget1,
        GenericRAM.Outcome.continue, hpcEnd]
    exact (Relation.RelatesInSteps.single hstep2).head _ _ _ _ hstep1
  | @loop_iter c body x y z t₁ t₂ hc hb hl ihb ihl =>
    obtain ⟨pre, post, hp', hpre⟩ := hsub
    have hget0 : p[pc]? = some (.branch c (pc + 2)) := by
      have := contains_getElem? hp' hpre (i := 0) (by simp [RealCode.assemble])
      simpa [RealCode.assemble] using this
    have hgetJ : p[pc + 2 + body.size]? = some (.jump pc) := by
      have hlen : ((RealCode.loop c body).assemble pc).length = body.size + 3 := by
        simp [RealCode.size]
      have hsub' := contains_getElem? hp' hpre (i := 2 + body.size) (by omega)
      have hass : ((RealCode.loop c body).assemble pc)[2 + body.size]'(by omega) = .jump pc := by
        have hform : (RealCode.loop c body).assemble pc =
            ([.branch c (pc + 2), .jump (pc + body.size + 3)] ++ body.assemble (pc + 2)) ++
              [.jump pc] := by
          simp [RealCode.assemble]
        simp only [hform]
        rw [List.getElem_append_right (by simp; omega)]
        simp
      rwa [← Nat.add_assoc, hass] at hsub'
    have hpc0 : pc < 2 ^ w := by simp [RealCode.size] at hbound; omega
    have hpc2 : pc + 2 < 2 ^ w := by simp [RealCode.size] at hbound; omega
    have hpcJ : pc + 2 + body.size < 2 ^ w := by simp [RealCode.size] at hbound; omega
    have hstep1 : GenericRAM.Next w p ⟨pc, x⟩ ⟨pc + 2, x⟩ := by
      simp [GenericRAM.Next, GenericRAM.step, Algebraic.real, hpc0, hget0, hc,
        GenericRAM.Outcome.continue, hpc2]
    have hsubBody : ∃ pre1 post1, p = pre1 ++ body.assemble (pc + 2) ++ post1 ∧
        pre1.length = pc + 2 := by
      refine ⟨pre ++ [.branch c (pc + 2), .jump (pc + body.size + 3)], [.jump pc] ++ post, ?_, ?_⟩
      · simpa [RealCode.assemble, List.append_assoc] using hp'
      · simp [hpre]
    have hrB := ihb (by simp [RealCode.size] at hbound; omega) hsubBody
    have hstepJ : GenericRAM.Next w p ⟨pc + 2 + body.size, y⟩ ⟨pc, y⟩ := by
      simp [GenericRAM.Next, GenericRAM.step, Algebraic.real, hpcJ, hgetJ,
        GenericRAM.Outcome.continue, hpc0]
    have hrL := ihl hbound ⟨pre, post, hp', hpre⟩
    have hcomb := (hrB.head _ _ _ _ hstep1).trans
      ((Relation.RelatesInSteps.single hstepJ).trans hrL)
    simpa [RealCode.size, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hcomb

/-- Any `RealExec` inside a compiled `RealCode.program` yields `GenericRAM.Executes` in `t + 1`
instructions (including `.halt out`). -/
theorem RealExec.executes {w : ℕ} {r : ℕ} {c : RealCode r} {out : Fin r}
    {x y : RealData r} {t : ℕ}
    (he : RealExec w c x y t) (hbound : c.size < 2 ^ w)
    (hvalid : Algebraic.real.validMove w (y.regs out) = true) :
    GenericRAM.Executes w (c.program out) ⟨0, x⟩ (y.regs out) (t + 1) := by
  have hruns := realExec_runs_aux (p := c.program out) he (by omega : 0 + c.size < 2 ^ w)
    ⟨[], [.halt out], by simp [RealCode.program], rfl⟩
  have hget : (c.program out)[c.size]? = some (.halt out) := by
    simp [RealCode.program]
  have hv : Algebraic.admissible w (y.regs out) = true := hvalid
  have hhalt : GenericRAM.step w (c.program out) ⟨c.size, y⟩ = .halt (y.regs out) := by
    simp [GenericRAM.step, Algebraic.real, hbound, hget, hv]
  exact GenericRAM.Executes.of_runs (by simpa using hruns) (.halt hhalt)

/-! ### 3. Register Renaming and Elementary Operation Rules -/

private theorem renameOp_eval {w r r' : ℕ} {f : Fin r → Fin r'} (hf : Function.Injective f)
    {o : RealOp r} {x : RealData r'} {y : RealData r}
    (h : o.eval w ⟨x.regs ∘ f, x.mem⟩ = some y) :
    (RealCode.renameOp f o).eval w x =
      some ⟨Function.extend f y.regs x.regs, y.mem⟩ := by
  cases o with
  | const d c =>
    simp only [GenericRAM.Op.eval, GenericRAM.Data.put, Option.bind_eq_some_iff] at h
    rcases h with ⟨v, hv, hput⟩
    by_cases hadm : Algebraic.admissible w v = true
    · simp only [hadm, ↓reduceIte, Option.some.injEq] at hput
      subst hput
      have hfun : Function.extend f (Function.update (x.regs ∘ f) d v) x.regs =
          Function.update x.regs (f d) v := by
        ext i
        by_cases hi : ∃ a, f a = i
        · rcases hi with ⟨a, rfl⟩
          rw [hf.extend_apply]
          by_cases ha : a = d
          · subst ha; simp
          · simp [ha, hf.ne ha]
        · rw [Function.extend_apply' _ _ _ hi, Function.update_of_ne (fun h => hi ⟨d, h.symm⟩)]
      simp only [RealCode.renameOp, GenericRAM.Op.eval, GenericRAM.Data.put, hv, Option.bind_some,
        GenericRAM.Data.set, hadm, ↓reduceIte]
      exact congrArg (fun g => some (GenericRAM.Data.mk g x.mem)) hfun.symm
    · simp [hadm] at hput
  | copy d s =>
    simp only [GenericRAM.Op.eval, GenericRAM.Data.move] at h
    by_cases hadm : Algebraic.admissible w ((x.regs ∘ f) s) = true
    · simp only [hadm, ↓reduceIte, Option.some.injEq] at h
      subst h
      have hfun : Function.extend f (Function.update (x.regs ∘ f) d (x.regs (f s))) x.regs =
          Function.update x.regs (f d) (x.regs (f s)) := by
        ext i
        by_cases hi : ∃ a, f a = i
        · rcases hi with ⟨a, rfl⟩
          rw [hf.extend_apply]
          by_cases ha : a = d
          · subst ha; simp
          · simp [ha, hf.ne ha]
        · rw [Function.extend_apply' _ _ _ hi, Function.update_of_ne (fun h => hi ⟨d, h.symm⟩)]
      have hadm' : Algebraic.admissible w (x.regs (f s)) = true := hadm
      simp only [RealCode.renameOp, GenericRAM.Op.eval, GenericRAM.Data.move, GenericRAM.Data.set,
        hadm', ↓reduceIte]
      exact congrArg (fun g => some (GenericRAM.Data.mk g x.mem)) hfun.symm
    · have hadm' : ¬Algebraic.admissible w (x.regs (f s)) = true := hadm
      simp [hadm'] at h
  | alu fn d args =>
    simp only [GenericRAM.Op.eval, GenericRAM.Data.put, Option.bind_eq_some_iff] at h
    rcases h with ⟨v, hv, hput⟩
    by_cases hadm : Algebraic.admissible w v = true
    · simp only [hadm, ↓reduceIte, Option.some.injEq] at hput
      subst hput
      have hcomp : (x.regs ∘ f) ∘ args = x.regs ∘ (f ∘ args) := rfl
      have hfun : Function.extend f (Function.update (x.regs ∘ f) d v) x.regs =
          Function.update x.regs (f d) v := by
        ext i
        by_cases hi : ∃ a, f a = i
        · rcases hi with ⟨a, rfl⟩
          rw [hf.extend_apply]
          by_cases ha : a = d
          · subst ha; simp
          · simp [ha, hf.ne ha]
        · rw [Function.extend_apply' _ _ _ hi, Function.update_of_ne (fun h => hi ⟨d, h.symm⟩)]
      simp only [RealCode.renameOp, GenericRAM.Op.eval, ← hcomp, hv, Option.bind_some,
        GenericRAM.Data.put, GenericRAM.Data.set, hadm, ↓reduceIte]
      exact congrArg (fun g => some (GenericRAM.Data.mk g x.mem)) hfun.symm
    · simp [hadm] at hput
  | load d a =>
    simp only [GenericRAM.Op.eval, GenericRAM.Data.move, Option.bind_eq_some_iff] at h
    rcases h with ⟨addr, haddr, hval⟩
    by_cases hadm : Algebraic.admissible w (x.mem addr) = true
    · simp only [hadm, ↓reduceIte, Option.some.injEq] at hval
      subst hval
      have hfun : Function.extend f (Function.update (x.regs ∘ f) d (x.mem addr)) x.regs =
          Function.update x.regs (f d) (x.mem addr) := by
        ext i
        by_cases hi : ∃ b, f b = i
        · rcases hi with ⟨b, rfl⟩
          rw [hf.extend_apply]
          by_cases hb : b = d
          · subst hb; simp
          · simp [hb, hf.ne hb]
        · rw [Function.extend_apply' _ _ _ hi, Function.update_of_ne (fun h => hi ⟨d, h.symm⟩)]
      have haddr' : Algebraic.address w (x.regs (f a)) = some addr := haddr
      simp only [RealCode.renameOp, GenericRAM.Op.eval, haddr',
        Option.bind_some, GenericRAM.Data.move, GenericRAM.Data.set, hadm, ↓reduceIte]
      exact congrArg (fun g => some (GenericRAM.Data.mk g x.mem)) hfun.symm
    · simp [hadm] at hval
  | store a s =>
    simp only [GenericRAM.Op.eval, Option.bind_eq_some_iff] at h
    rcases h with ⟨addr, haddr, hval⟩
    by_cases hadm : Algebraic.admissible w ((x.regs ∘ f) s) = true
    · simp only [hadm, ↓reduceIte, Option.some.injEq] at hval
      subst hval
      have hfun : Function.extend f (x.regs ∘ f) x.regs = x.regs := by
        ext i
        by_cases hi : ∃ b, f b = i
        · rcases hi with ⟨b, rfl⟩; simp [hf.extend_apply]
        · simp [Function.extend_apply' _ _ _ hi]
      have hadm' : Algebraic.admissible w (x.regs (f s)) = true := hadm
      have haddr' : Algebraic.address w (x.regs (f a)) = some addr := haddr
      simp only [RealCode.renameOp, GenericRAM.Op.eval, haddr',
        Option.bind_some, GenericRAM.Data.write, hadm', ↓reduceIte]
      exact congrArg
        (fun g => some (GenericRAM.Data.mk g (Function.update x.mem addr (x.regs (f s)))))
        hfun.symm
    · have hadm' : ¬Algebraic.admissible w (x.regs (f s)) = true := hadm
      simp [hadm'] at hval

private theorem renameCond_eval {w r r' : ℕ} (f : Fin r → Fin r') (c : RealCond r)
    (x : RealData r') :
    (RealCode.renameCond f c).eval w x = c.eval w ⟨x.regs ∘ f, x.mem⟩ := by
  cases c; rfl

theorem RealExec.rename {w r r' : ℕ} {f : Fin r → Fin r'} (hf : Function.Injective f)
    {c : RealCode r} {x : RealData r'} {y : RealData r} {t : ℕ}
    (h : RealExec w c ⟨x.regs ∘ f, x.mem⟩ y t) :
    RealExec w (c.rename f) x ⟨Function.extend f y.regs x.regs, y.mem⟩ t := by
  have hmem : ∀ (u : RealData r') (y : RealData r),
      (⟨(⟨Function.extend f y.regs u.regs, y.mem⟩ : RealData r').regs ∘ f, y.mem⟩ : RealData r) =
        y := fun u y => by
    ext i <;> simp [hf.extend_apply]
  have hext_idem : ∀ (u : RealData r') (y z : RealData r),
      Function.extend f z.regs (Function.extend f y.regs u.regs) =
        Function.extend f z.regs u.regs := fun u y z => by
    ext i
    by_cases hi : ∃ a, f a = i
    · rcases hi with ⟨a, rfl⟩; simp [hf.extend_apply]
    · simp [Function.extend_apply' _ _ _ hi]
  suffices ∀ {c : RealCode r} {d y : RealData r} {t : ℕ}, RealExec w c d y t →
      ∀ (x : RealData r'), d = ⟨x.regs ∘ f, x.mem⟩ →
        RealExec w (c.rename f) x ⟨Function.extend f y.regs x.regs, y.mem⟩ t from
    this h x rfl
  intro c d y t hd
  induction hd with
  | op ho =>
    intro x hdx
    subst hdx
    exact .op (renameOp_eval hf ho)
  | @seq c₁ c₂ d₁ y z t₁ t₂ _ _ ih₁ ih₂ =>
    intro x hdx
    have r1 := ih₁ x hdx
    have r2 := ih₂ ⟨Function.extend f y.regs x.regs, y.mem⟩ (hmem x y).symm
    rw [hext_idem] at r2
    exact .seq r1 r2
  | branch_pos hc hp ih =>
    intro x hdx
    subst hdx
    exact .branch_pos (by rwa [renameCond_eval]) (ih x rfl)
  | branch_neg hc hn ih =>
    intro x hdx
    subst hdx
    exact .branch_neg (by rwa [renameCond_eval]) (ih x rfl)
  | loop_exit hc =>
    intro x hdx
    subst hdx
    have hext0 : Function.extend f (x.regs ∘ f) x.regs = x.regs := by
      ext i
      by_cases hi : ∃ a, f a = i
      · rcases hi with ⟨a, rfl⟩; simp [hf.extend_apply]
      · simp [Function.extend_apply' _ _ _ hi]
    have hxt : (⟨Function.extend f (x.regs ∘ f) x.regs, x.mem⟩ : RealData r') = x := by
      rw [hext0]
    rw [hxt]
    exact RealExec.loop_exit (by rwa [renameCond_eval])
  | @loop_iter c body d₁ y z t₁ t₂ hc hb hl ihb ihl =>
    intro x hdx
    subst hdx
    have r1 := ihb x rfl
    have r2 := ihl ⟨Function.extend f y.regs x.regs, y.mem⟩ (hmem x y).symm
    rw [hext_idem] at r2
    exact .loop_iter (by rwa [renameCond_eval]) r1 r2

theorem RealExecWithin.rename_post {w T r r' : ℕ} {f : Fin r → Fin r'} (hf : Function.Injective f)
    {c : RealCode r} {x : RealData r'} {P : RealData r → Prop}
    (h : ∃ y : RealData r, RealExecWithin w c ⟨x.regs ∘ f, x.mem⟩ y T ∧ P y) :
    ∃ z : RealData r', RealExecWithin w (c.rename f) x z T ∧
      P ⟨z.regs ∘ f, z.mem⟩ ∧ (∀ j, j ∉ Set.range f → z.regs j = x.regs j) := by
  obtain ⟨y, ⟨t, ht, he⟩, hP⟩ := h
  refine ⟨⟨Function.extend f y.regs x.regs, y.mem⟩, ⟨t, ht, he.rename hf⟩, ?_, ?_⟩
  · have : (⟨(Function.extend f y.regs x.regs) ∘ f, y.mem⟩ : RealData r) = y := by
      ext i <;> simp [hf.extend_apply]
    rwa [this]
  · intro j hj
    exact Function.extend_apply' _ _ _ (fun ⟨a, ha⟩ => hj ⟨a, ha⟩)

/-! ### 4. Primitive Operation Builders and Single-Step Lemmas -/

namespace RealOp

/-- Loads natural constant `k` into register `d`. -/
abbrev wConst {r : ℕ} (d : Fin r) (k : ℕ) : RealOp r := .const d (.word k)
/-- Loads exact real zero into register `d`. -/
abbrev rZeroConst {r : ℕ} (d : Fin r) : RealOp r := .const d (.rational 0)
/-- Adds word registers `a` and `b` into `d`. -/
abbrev wAdd {r : ℕ} (d a b : Fin r) : RealOp r := .alu .wordAdd d ![a, b]
/-- Subtracts word register `b` from `a` into `d`. -/
abbrev wSub {r : ℕ} (d a b : Fin r) : RealOp r := .alu .wordSub d ![a, b]
/-- Multiplies word registers `a` and `b` into `d`. -/
abbrev wMul {r : ℕ} (d a b : Fin r) : RealOp r := .alu .wordMul d ![a, b]
/-- Divides word register `a` by `b` into `d`. -/
abbrev wDiv {r : ℕ} (d a b : Fin r) : RealOp r := .alu .wordDiv d ![a, b]
/-- Adds real registers `a` and `b` into `d`. -/
abbrev rAdd {r : ℕ} (d a b : Fin r) : RealOp r := .alu .add d ![a, b]
/-- Subtracts real register `b` from `a` into `d`. -/
abbrev rSub {r : ℕ} (d a b : Fin r) : RealOp r := .alu .sub d ![a, b]
/-- Negates real register `a` into `d`. -/
abbrev rNeg {r : ℕ} (d a : Fin r) : RealOp r := .alu .neg d ![a]

end RealOp

namespace RealCond

/-- Tests word equality `a = b`. -/
abbrev wEq {r : ℕ} (a b : Fin r) : RealCond r := .test .wordEq ![a, b]
/-- Tests word strict inequality `a < b`. -/
abbrev wLt {r : ℕ} (a b : Fin r) : RealCond r := .test .wordLt ![a, b]
/-- Tests real equality `a = b`. -/
abbrev rEq {r : ℕ} (a b : Fin r) : RealCond r := .test .eq ![a, b]
/-- Tests real strict inequality `a < b`. -/
abbrev rLt {r : ℕ} (a b : Fin r) : RealCond r := .test .lt ![a, b]

end RealCond

theorem RealExecWithin.wConst {w r : ℕ} (x : RealData r) (d : Fin r) {k : ℕ} (hk : k < 2 ^ w) :
    RealExecWithin w (.op (RealOp.wConst d k)) x (x.set d (.inl k)) 1 := by
  refine ⟨1, le_rfl, .op ?_⟩
  simp [GenericRAM.Op.eval, Algebraic.real, Algebraic.constant, GenericRAM.Data.put,
    Algebraic.admissible, hk]

theorem RealExecWithin.rZeroConst {w r : ℕ} (x : RealData r) (d : Fin r) :
    RealExecWithin w (.op (RealOp.rZeroConst d)) x (x.set d (.inr 0)) 1 := by
  refine ⟨1, le_rfl, .op ?_⟩
  simp [GenericRAM.Op.eval, Algebraic.real, Algebraic.constant, GenericRAM.Data.put,
    Algebraic.admissible]

theorem RealExecWithin.copy {w r : ℕ} (x : RealData r) (d s : Fin r)
    (hs : Algebraic.admissible w (x.regs s) = true) :
    RealExecWithin w (.op (.copy d s)) x (x.set d (x.regs s)) 1 := by
  refine ⟨1, le_rfl, .op ?_⟩
  simp [GenericRAM.Op.eval, GenericRAM.Data.move, Algebraic.real, hs]

theorem RealExecWithin.load {w r : ℕ} (x : RealData r) (d a : Fin r) {addr : ℕ}
    (ha : x.regs a = .inl addr) (hfit : addr < 2 ^ w)
    (hmem : Algebraic.admissible w (x.mem addr) = true) :
    RealExecWithin w (.op (.load d a)) x (x.set d (x.mem addr)) 1 := by
  refine ⟨1, le_rfl, .op ?_⟩
  simp [GenericRAM.Op.eval, Algebraic.real, Algebraic.address, ha, hfit,
    GenericRAM.Data.move, hmem]

theorem RealExecWithin.store {w r : ℕ} (x : RealData r) (a s : Fin r) {addr : ℕ}
    (ha : x.regs a = .inl addr) (hfit : addr < 2 ^ w)
    (hs : Algebraic.admissible w (x.regs s) = true) :
    RealExecWithin w (.op (.store a s)) x (x.write addr (x.regs s)) 1 := by
  refine ⟨1, le_rfl, .op ?_⟩
  simp [GenericRAM.Op.eval, Algebraic.real, Algebraic.address, ha, hfit, hs]

theorem RealExecWithin.wAdd {w r : ℕ} (x : RealData r) (d a b : Fin r) {va vb : ℕ}
    (ha : x.regs a = .inl va) (hb : x.regs b = .inl vb)
    (hfa : va < 2 ^ w) (hfb : vb < 2 ^ w) (hsum : va + vb < 2 ^ w) :
    RealExecWithin w (.op (RealOp.wAdd d a b)) x (x.set d (.inl (va + vb))) 1 := by
  refine ⟨1, le_rfl, .op ?_⟩
  simp [GenericRAM.Op.eval, Algebraic.real, Algebraic.evalOp, ha, hb, hfa, hfb,
    GenericRAM.Data.put, Algebraic.admissible, hsum]

theorem RealExecWithin.wSub {w r : ℕ} (x : RealData r) (d a b : Fin r) {va vb : ℕ}
    (ha : x.regs a = .inl va) (hb : x.regs b = .inl vb)
    (hfa : va < 2 ^ w) (hfb : vb < 2 ^ w) (hle : vb ≤ va) :
    RealExecWithin w (.op (RealOp.wSub d a b)) x (x.set d (.inl (va - vb))) 1 := by
  refine ⟨1, le_rfl, .op ?_⟩
  have hsub : va - vb < 2 ^ w := by omega
  simp [GenericRAM.Op.eval, Algebraic.real, Algebraic.evalOp, ha, hb, hfa, hfb, hle,
    GenericRAM.Data.put, Algebraic.admissible, hsub]

theorem RealExecWithin.wMul {w r : ℕ} (x : RealData r) (d a b : Fin r) {va vb : ℕ}
    (ha : x.regs a = .inl va) (hb : x.regs b = .inl vb)
    (hfa : va < 2 ^ w) (hfb : vb < 2 ^ w) (hmul : va * vb < 2 ^ w) :
    RealExecWithin w (.op (RealOp.wMul d a b)) x (x.set d (.inl (va * vb))) 1 := by
  refine ⟨1, le_rfl, .op ?_⟩
  simp [GenericRAM.Op.eval, Algebraic.real, Algebraic.evalOp, ha, hb, hfa, hfb,
    GenericRAM.Data.put, Algebraic.admissible, hmul]

theorem RealExecWithin.wDiv {w r : ℕ} (x : RealData r) (d a b : Fin r) {va vb : ℕ}
    (ha : x.regs a = .inl va) (hb : x.regs b = .inl vb)
    (hfa : va < 2 ^ w) (hfb : vb < 2 ^ w) (hpos : vb ≠ 0) :
    RealExecWithin w (.op (RealOp.wDiv d a b)) x (x.set d (.inl (va / vb))) 1 := by
  refine ⟨1, le_rfl, .op ?_⟩
  have hdiv : va / vb < 2 ^ w := lt_of_le_of_lt (Nat.div_le_self va vb) hfa
  simp [GenericRAM.Op.eval, Algebraic.real, Algebraic.evalOp, ha, hb, hfa, hfb, hpos,
    GenericRAM.Data.put, Algebraic.admissible, hdiv]

theorem RealExecWithin.rAdd {w r : ℕ} (x : RealData r) (d a b : Fin r) {ra rb : ℝ}
    (ha : x.regs a = .inr ra) (hb : x.regs b = .inr rb) :
    RealExecWithin w (.op (RealOp.rAdd d a b)) x (x.set d (.inr (ra + rb))) 1 := by
  refine ⟨1, le_rfl, .op ?_⟩
  simp [GenericRAM.Op.eval, Algebraic.real, Algebraic.evalOp, ha, hb,
    GenericRAM.Data.put, Algebraic.admissible]

theorem RealExecWithin.rNeg {w r : ℕ} (x : RealData r) (d a : Fin r) {ra : ℝ}
    (ha : x.regs a = .inr ra) :
    RealExecWithin w (.op (RealOp.rNeg d a)) x (x.set d (.inr (-ra))) 1 := by
  refine ⟨1, le_rfl, .op ?_⟩
  simp [GenericRAM.Op.eval, Algebraic.real, Algebraic.evalOp, ha,
    GenericRAM.Data.put, Algebraic.admissible]

theorem RealCond.wEq_eval {w r : ℕ} (x : RealData r) (a b : Fin r) {va vb : ℕ}
    (ha : x.regs a = .inl va) (hb : x.regs b = .inl vb)
    (hfa : va < 2 ^ w) (hfb : vb < 2 ^ w) :
    (RealCond.wEq a b).eval w x = some (decide (va = vb)) := by
  have hadm : ∀ i : Fin 2, Algebraic.admissible w (x.regs (![a, b] i)) = true := by
    intro i; fin_cases i <;> simp [ha, hb, Algebraic.admissible, hfa, hfb]
  simp [GenericRAM.Cond.eval, Algebraic.real, hadm, Algebraic.evalTest, ha, hb]

theorem RealCond.wLt_eval {w r : ℕ} (x : RealData r) (a b : Fin r) {va vb : ℕ}
    (ha : x.regs a = .inl va) (hb : x.regs b = .inl vb)
    (hfa : va < 2 ^ w) (hfb : vb < 2 ^ w) :
    (RealCond.wLt a b).eval w x = some (decide (va < vb)) := by
  have hadm : ∀ i : Fin 2, Algebraic.admissible w (x.regs (![a, b] i)) = true := by
    intro i; fin_cases i <;> simp [ha, hb, Algebraic.admissible, hfa, hfb]
  simp [GenericRAM.Cond.eval, Algebraic.real, hadm, Algebraic.evalTest, ha, hb]

theorem RealCond.rEq_eval {w r : ℕ} (x : RealData r) (a b : Fin r) {ra rb : ℝ}
    (ha : x.regs a = .inr ra) (hb : x.regs b = .inr rb) :
    (RealCond.rEq a b).eval w x = some (decide (ra = rb)) := by
  have hadm : ∀ i : Fin 2, Algebraic.admissible w (x.regs (![a, b] i)) = true := by
    intro i; fin_cases i <;> simp [ha, hb, Algebraic.admissible]
  simp [GenericRAM.Cond.eval, Algebraic.real, hadm, Algebraic.evalTest, ha, hb]

theorem RealCond.rLt_eval {w r : ℕ} (x : RealData r) (a b : Fin r) {ra rb : ℝ}
    (ha : x.regs a = .inr ra) (hb : x.regs b = .inr rb) :
    (RealCond.rLt a b).eval w x = some (decide (ra < rb)) := by
  have hadm : ∀ i : Fin 2, Algebraic.admissible w (x.regs (![a, b] i)) = true := by
    intro i; fin_cases i <;> simp [ha, hb, Algebraic.admissible]
  simp [GenericRAM.Cond.eval, Algebraic.real, hadm, Algebraic.evalTest, ha, hb]

/-! ### 5. Real-RAM Square Matrix-Multiplication Callee and Concrete Witness -/

/-- Protocol register `k : Fin 5` inside a `RealMMCallee r`:
`0 = side`, `1 = baseA`, `2 = baseB`, `3 = baseC`, `4 = free`. -/
abbrev realMMArg {r : ℕ} (k : Fin 5) : Fin (r + 5) := ⟨k.val, by omega⟩

/-- Certified finite `Algebraic.real` subroutine multiplying two `s × s` 0-1 matrices `A, B`
into `C` with Boolean/support semantics, preserving all memory `< baseA`. -/
structure RealMMCallee (r : ℕ) where
  /-- Structured code implementing `s × s` Boolean matrix multiplication. -/
  code : RealCode (r + 5)
  /-- Worst-case step-count bound as a function of matrix side length `s`. -/
  time : ℕ → ℕ
  /-- Logarithmic word-width multiplier required by the subroutine. -/
  widthCoeff : ℕ
  coeff_pos : 0 < widthCoeff
  exec : ∀ (w s baseA baseB baseC free : ℕ) (x : RealData (r + 5))
    (A B : Fin s → Fin s → ℕ),
    0 < s →
    baseA + s * s ≤ baseB → baseB + s * s ≤ baseC → baseC + s * s ≤ free →
    widthCoeff * Nat.clog 2 (free + s + 2) ≤ w →
    x.regs (realMMArg 0) = .inl s →
    x.regs (realMMArg 1) = .inl baseA →
    x.regs (realMMArg 2) = .inl baseB →
    x.regs (realMMArg 3) = .inl baseC →
    x.regs (realMMArg 4) = .inl free →
    (∀ i j, A i j ≤ 1) →
    (∀ i j, B i j ≤ 1) →
    (∀ i j, x.mem (baseA + i.val * s + j.val) = .inl (A i j)) →
    (∀ i j, x.mem (baseB + i.val * s + j.val) = .inl (B i j)) →
    ∃ y : RealData (r + 5),
      RealExecWithin w code x y (time s) ∧
      (∀ i k : Fin s, ∃ v : ℕ,
        y.mem (baseC + i.val * s + k.val) = .inl v ∧
        v < 2 ^ w ∧
        (v ≠ 0 ↔ ∃ j : Fin s, A i j = 1 ∧ B j k = 1)) ∧
      ∀ a < baseA, y.mem a = x.mem a

theorem RealExec.steps_pos {w r t : ℕ} {c : RealCode r} {x y : RealData r}
    (h : RealExec w c x y t) : 1 ≤ t := by
  induction h with
  | op | loop_exit => omega
  | seq _ _ ih1 _ => omega
  | branch_pos _ _ ih | branch_neg _ _ ih => omega
  | loop_iter _ _ _ ih1 _ => omega

theorem RealMMCallee.one_le_time {r : ℕ} (mm : RealMMCallee r) {s : ℕ} (hs : 1 ≤ s) :
    1 ≤ mm.time s := by
  let x : RealData (r + 5) :=
    { regs := fun k => match k.val with
        | 0 => .inl s | 1 => .inl 0 | 2 => .inl (s * s) | 3 => .inl (2 * (s * s))
        | 4 => .inl (3 * (s * s)) | _ => .inl 0
      mem := fun _ => .inl 0 }
  obtain ⟨_, ⟨t, ht, he⟩, _⟩ := mm.exec (mm.widthCoeff * Nat.clog 2 (3 * (s * s) + s + 2))
    s 0 (s * s) (2 * (s * s)) (3 * (s * s)) x (fun _ _ => 0) (fun _ _ => 0)
    hs (by omega) (by omega) (by omega) le_rfl rfl rfl rfl rfl rfl
    (fun _ _ => Nat.zero_le 1) (fun _ _ => Nat.zero_le 1) (fun _ _ => rfl) (fun _ _ => rfl)
  exact he.steps_pos.trans ht

theorem RealMMCallee.sq_le_time {r : ℕ} (mm : RealMMCallee r)
    (hMM : IsMMMonotone mm.time) {n : ℕ} (hn : 1 ≤ n) : n ^ 2 ≤ mm.time n :=
  hMM.sq_le (mm.one_le_time le_rfl) hn

namespace NaiveRealMM

private abbrev rS : Fin 15 := realMMArg (r := 10) 0
private abbrev rA : Fin 15 := realMMArg (r := 10) 1
private abbrev rB : Fin 15 := realMMArg (r := 10) 2
private abbrev rC : Fin 15 := realMMArg (r := 10) 3
private abbrev rOne : Fin 15 := 5
private abbrev rI : Fin 15 := 6
private abbrev rJ : Fin 15 := 7
private abbrev rK : Fin 15 := 8
private abbrev rRowA : Fin 15 := 9
private abbrev rRowC : Fin 15 := 10
private abbrev rAddr : Fin 15 := 11
private abbrev rVal : Fin 15 := 12
private abbrev rTmp : Fin 15 := 13
private abbrev rAcc : Fin 15 := 14

private theorem set_regs_eq {r : ℕ} (x : RealData r) (i : Fin r) (v : ℕ ⊕ ℝ) :
    (x.set i v).regs i = v := Function.update_self ..

private theorem set_regs_ne {r : ℕ} (x : RealData r) {i j : Fin r} (v : ℕ ⊕ ℝ)
    (h : j ≠ i := by decide) : (x.set i v).regs j = x.regs j := by
  simp [GenericRAM.Data.set, Function.update_of_ne h]

private def innerBody : RealCode 15 :=
  .seq (.op (RealOp.wAdd rAddr rRowA rJ))
  (.seq (.op (.load rVal rAddr))
  (.seq (.op (RealOp.wMul rAddr rJ rS))
  (.seq (.op (RealOp.wAdd rAddr rAddr rK))
  (.seq (.op (RealOp.wAdd rAddr rB rAddr))
  (.seq (.op (.load rTmp rAddr))
  (.seq (.op (RealOp.wMul rTmp rVal rTmp))
  (.seq (.op (RealOp.wAdd rAcc rAcc rTmp))
        (.op (RealOp.wAdd rJ rJ rOne)))))))))

private def midBody : RealCode 15 :=
  .seq (.op (RealOp.wConst rAcc 0))
  (.seq (.op (RealOp.wConst rJ 0))
  (.seq (.loop (RealCond.wLt rJ rS) innerBody)
  (.seq (.op (RealOp.wAdd rAddr rRowC rK))
  (.seq (.op (.store rAddr rAcc))
        (.op (RealOp.wAdd rK rK rOne))))))

private def outerBody : RealCode 15 :=
  .seq (.op (RealOp.wConst rK 0))
  (.seq (.loop (RealCond.wLt rK rS) midBody)
  (.seq (.op (RealOp.wAdd rRowA rRowA rS))
  (.seq (.op (RealOp.wAdd rRowC rRowC rS))
        (.op (RealOp.wAdd rI rI rOne)))))

/-- Concrete 15-register `Algebraic.real` program multiplying two `s × s` 0-1 matrices. -/
def code : RealCode 15 :=
  .seq (.op (RealOp.wConst rOne 1))
  (.seq (.op (RealOp.wConst rI 0))
  (.seq (.op (.copy rRowA rA))
  (.seq (.op (.copy rRowC rC))
        (.loop (RealCond.wLt rI rS) outerBody))))

/-- Step-count bound `35 * s^3` for the naive cubic `RealMMCallee`. -/
@[expose] def timeBound (s : ℕ) : ℕ := 35 * s ^ 3

theorem timeBound_isMMMonotone : IsMMMonotone timeBound := by
  rw [isMMMonotone_iff_nat]
  intro a b ha hab
  dsimp only [timeBound]
  have hpow : a * a * (b * b) * a ≤ a * a * (b * b) * b := Nat.mul_le_mul_left _ hab
  linarith

private theorem fits_of_two_clog_lt {w m : ℕ} (hm : 2 ≤ m) (hw : 2 * Nat.clog 2 m ≤ w) :
    m < 2 ^ w := by
  have h1 : m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog (by decide) m
  have h2 : 2 ^ Nat.clog 2 m * 2 ^ Nat.clog 2 m ≤ 2 ^ w := by
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  nlinarith

private def partialDot {s : ℕ} (A B : Fin s → Fin s → ℕ) (i k : Fin s) (j : ℕ) : ℕ :=
  (Finset.univ.filter fun u : Fin s => u.val < j).sum fun u => A i u * B u k

private theorem partialDot_succ {s : ℕ} (A B : Fin s → Fin s → ℕ) (i k : Fin s)
    {j : ℕ} (hj : j < s) :
    partialDot A B i k (j + 1) = partialDot A B i k j + A i ⟨j, hj⟩ * B ⟨j, hj⟩ k := by
  unfold partialDot
  have hsplit : (Finset.univ.filter fun u : Fin s => u.val < j + 1) =
      insert ⟨j, hj⟩ (Finset.univ.filter fun u : Fin s => u.val < j) := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff]; omega
  rw [hsplit, Finset.sum_insert (by simp), Nat.add_comm]

private theorem partialDot_le {s : ℕ} (A B : Fin s → Fin s → ℕ)
    (hA : ∀ i j, A i j ≤ 1) (hB : ∀ i j, B i j ≤ 1) (i k : Fin s) (j : ℕ) :
    partialDot A B i k j ≤ s := by
  unfold partialDot
  calc (Finset.univ.filter fun u : Fin s => u.val < j).sum (fun u => A i u * B u k)
      ≤ (Finset.univ.filter fun u : Fin s => u.val < j).sum (fun _ => 1) :=
        Finset.sum_le_sum fun u _ => by have := hA i u; have := hB u k; nlinarith
    _ ≤ (Finset.univ : Finset (Fin s)).card := by
        simpa using Finset.card_le_univ (Finset.univ.filter fun u : Fin s => u.val < j)
    _ = s := Fintype.card_fin s

private theorem exec_midBody {w s baseA baseB baseC free : ℕ}
    (x m : RealData 15) (A B : Fin s → Fin s → ℕ)
    (iVal kVal : ℕ) (hi_lt : iVal < s) (hk_lt : kVal < s)
    (hAB : baseA + s * s ≤ baseB) (hBC : baseB + s * s ≤ baseC) (hCF : baseC + s * s ≤ free)
    (hfB : free + s + 2 < 2 ^ w) (hA : ∀ i j, A i j ≤ 1) (hB : ∀ i j, B i j ≤ 1)
    (hmA : ∀ i j, x.mem (baseA + i.val * s + j.val) = .inl (A i j))
    (hmB : ∀ i j, x.mem (baseB + i.val * s + j.val) = .inl (B i j))
    (hmS : m.regs rS = .inl s) (hmB' : m.regs rB = .inl baseB)
    (hm1 : m.regs rOne = .inl 1) (hmI : m.regs rI = .inl iVal)
    (hmK : m.regs rK = .inl kVal) (hmRA : m.regs rRowA = .inl (baseA + iVal * s))
    (hmRC : m.regs rRowC = .inl (baseC + iVal * s))
    (hmMem : ∀ a < baseC, m.mem a = x.mem a)
    (hmPrev : ∀ (i' k' : Fin s), i'.val < iVal →
      m.mem (baseC + i'.val * s + k'.val) = .inl (∑ j : Fin s, A i' j * B j k'))
    (hmCur : ∀ (k' : Fin s), k'.val < kVal →
      m.mem (baseC + iVal * s + k'.val) = .inl (∑ j : Fin s, A ⟨iVal, hi_lt⟩ j * B j k')) :
    ∃ m', RealExecWithin w midBody m m' (s * 11 + 8) ∧
      m'.regs rS = .inl s ∧ m'.regs rB = .inl baseB ∧ m'.regs rOne = .inl 1 ∧
      m'.regs rI = .inl iVal ∧ m'.regs rRowA = .inl (baseA + iVal * s) ∧
      m'.regs rRowC = .inl (baseC + iVal * s) ∧
      (∀ a < baseC, m'.mem a = x.mem a) ∧
      (∀ (i' k' : Fin s), i'.val < iVal →
        m'.mem (baseC + i'.val * s + k'.val) = .inl (∑ j : Fin s, A i' j * B j k')) ∧
      (∀ (k' : Fin s), k'.val < kVal + 1 →
        m'.mem (baseC + iVal * s + k'.val) = .inl (∑ j : Fin s, A ⟨iVal, hi_lt⟩ j * B j k')) ∧
      m'.regs rK = .inl (kVal + 1) := by
  have hs_pos : 0 < s := Nat.lt_of_le_of_lt (Nat.zero_le _) hi_lt
  have h1f : 1 < 2 ^ w := by omega
  have hsf : s < 2 ^ w := by have : s ≤ s * s := Nat.le_mul_self s; omega
  have hRAf : baseA + iVal * s < 2 ^ w := by
    have : iVal * s ≤ s * s := Nat.mul_le_mul_right s hi_lt.le; omega
  have hRCf : baseC + iVal * s < 2 ^ w := by
    have : iVal * s ≤ s * s := Nat.mul_le_mul_right s hi_lt.le; omega
  have hkf : kVal < 2 ^ w := by omega
  have hk1f : kVal + 1 < 2 ^ w := by omega
  have hBf : baseB < 2 ^ w := by omega
  have hif : iVal < 2 ^ w := by omega
  let m0 := (m.set rAcc (.inl 0)).set rJ (.inl 0)
  have sAcc0 := RealExecWithin.wConst (w := w) (k := 0) m rAcc (by omega)
  have sJ0 := RealExecWithin.wConst (w := w) (k := 0) (m.set rAcc (.inl 0)) rJ (by omega)
  let Inv : RealData 15 → Prop := fun u =>
    u.regs rS = .inl s ∧ u.regs rB = .inl baseB ∧ u.regs rOne = .inl 1 ∧
    u.regs rI = .inl iVal ∧ u.regs rK = .inl kVal ∧
    u.regs rRowA = .inl (baseA + iVal * s) ∧ u.regs rRowC = .inl (baseC + iVal * s) ∧
    u.mem = m.mem ∧
    ∃ jVal : ℕ, jVal ≤ s ∧ u.regs rJ = .inl jVal ∧
      u.regs rAcc = .inl (partialDot A B ⟨iVal, hi_lt⟩ ⟨kVal, hk_lt⟩ jVal)
  have hm0_inv : Inv m0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, 0, Nat.zero_le _, ?_, ?_⟩
    · dsimp only [m0]; rw [set_regs_ne, set_regs_ne, hmS]
    · dsimp only [m0]; rw [set_regs_ne, set_regs_ne, hmB']
    · dsimp only [m0]; rw [set_regs_ne, set_regs_ne, hm1]
    · dsimp only [m0]; rw [set_regs_ne, set_regs_ne, hmI]
    · dsimp only [m0]; rw [set_regs_ne, set_regs_ne, hmK]
    · dsimp only [m0]; rw [set_regs_ne, set_regs_ne, hmRA]
    · dsimp only [m0]; rw [set_regs_ne, set_regs_ne, hmRC]
    · dsimp only [m0]; rw [set_regs_eq]
    · dsimp only [m0]; rw [set_regs_ne, set_regs_eq]; simp [partialDot]
  have hstep : ∀ u, Inv u → (RealCond.wLt rJ rS).eval w u = some true →
      ∃ v, RealExecWithin w innerBody u v 9 ∧ Inv v ∧
        s - (match v.regs rJ with | .inl j => j | .inr _ => 0) <
        s - (match u.regs rJ with | .inl j => j | .inr _ => 0) := by
    intro u ⟨huS, huB, hu1, huI, huK, huRA, huRC, huMem, jVal, hjLe, huJ, huAcc⟩ hcond
    have hjf : jVal < 2 ^ w := by omega
    rw [RealCond.wLt_eval u rJ rS huJ huS hjf hsf, Option.some.injEq, decide_eq_true_eq] at hcond
    have hj_lt : jVal < s := hcond
    have hpd_le : partialDot A B ⟨iVal, hi_lt⟩ ⟨kVal, hk_lt⟩ jVal ≤ s :=
      partialDot_le A B hA hB ⟨iVal, hi_lt⟩ ⟨kVal, hk_lt⟩ jVal
    have hpd_f : partialDot A B ⟨iVal, hi_lt⟩ ⟨kVal, hk_lt⟩ jVal < 2 ^ w := by omega
    have hi_j : iVal * s + jVal < s * s := by
      have h1 : (iVal + 1) * s ≤ s * s := Nat.mul_le_mul_right s hi_lt
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    have hj_k : jVal * s + kVal < s * s := by
      have h1 : (jVal + 1) * s ≤ s * s := Nat.mul_le_mul_right s hj_lt
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    have hmemA : u.mem (baseA + iVal * s + jVal) = .inl (A ⟨iVal, hi_lt⟩ ⟨jVal, hj_lt⟩) := by
      rw [huMem, hmMem _ (by omega)]
      simpa using hmA ⟨iVal, hi_lt⟩ ⟨jVal, hj_lt⟩
    have hmemB : u.mem (baseB + (jVal * s + kVal)) = .inl (B ⟨jVal, hj_lt⟩ ⟨kVal, hk_lt⟩) := by
      rw [huMem, hmMem _ (by omega)]
      simpa [Nat.add_assoc] using hmB ⟨jVal, hj_lt⟩ ⟨kVal, hk_lt⟩
    have hmul_le : A ⟨iVal, hi_lt⟩ ⟨jVal, hj_lt⟩ * B ⟨jVal, hj_lt⟩ ⟨kVal, hk_lt⟩ ≤ 1 := by
      have := hA ⟨iVal, hi_lt⟩ ⟨jVal, hj_lt⟩; have := hB ⟨jVal, hj_lt⟩ ⟨kVal, hk_lt⟩; nlinarith
    have hsum_f : partialDot A B ⟨iVal, hi_lt⟩ ⟨kVal, hk_lt⟩ jVal +
        A ⟨iVal, hi_lt⟩ ⟨jVal, hj_lt⟩ * B ⟨jVal, hj_lt⟩ ⟨kVal, hk_lt⟩ < 2 ^ w := by omega
    have hj1f : jVal + 1 < 2 ^ w := by omega
    have ha_le1 : A ⟨iVal, hi_lt⟩ ⟨jVal, hj_lt⟩ ≤ 1 := hA _ _
    have hb_le1 : B ⟨jVal, hj_lt⟩ ⟨kVal, hk_lt⟩ ≤ 1 := hB _ _
    let u1 := u.set rAddr (.inl (baseA + iVal * s + jVal))
    have s1 : RealExecWithin w (.op (RealOp.wAdd rAddr rRowA rJ)) u u1 1 :=
      RealExecWithin.wAdd u rAddr rRowA rJ huRA huJ hRAf hjf (by omega)
    let u2 := u1.set rVal (u1.mem (baseA + iVal * s + jVal))
    have s2 : RealExecWithin w (.op (.load rVal rAddr)) u1 u2 1 :=
      RealExecWithin.load u1 rVal rAddr
        (by dsimp only [u1]; rw [set_regs_eq]) (by omega)
        (by change Algebraic.admissible w (u.mem (baseA + iVal * s + jVal)) = true
            rw [hmemA]; simp [Algebraic.admissible]; omega)
    let u3 := u2.set rAddr (.inl (jVal * s))
    have s3 : RealExecWithin w (.op (RealOp.wMul rAddr rJ rS)) u2 u3 1 :=
      RealExecWithin.wMul u2 rAddr rJ rS
        (by dsimp only [u2, u1]; rw [set_regs_ne, set_regs_ne, huJ])
        (by dsimp only [u2, u1]; rw [set_regs_ne, set_regs_ne, huS]) hjf hsf (by omega)
    let u4 := u3.set rAddr (.inl (jVal * s + kVal))
    have s4 : RealExecWithin w (.op (RealOp.wAdd rAddr rAddr rK)) u3 u4 1 :=
      RealExecWithin.wAdd u3 rAddr rAddr rK
        (by dsimp only [u3]; rw [set_regs_eq])
        (by dsimp only [u3, u2, u1]; rw [set_regs_ne, set_regs_ne, set_regs_ne, huK])
        (by omega) hkf (by omega)
    let u5 := u4.set rAddr (.inl (baseB + (jVal * s + kVal)))
    have s5 : RealExecWithin w (.op (RealOp.wAdd rAddr rB rAddr)) u4 u5 1 :=
      RealExecWithin.wAdd u4 rAddr rB rAddr
        (by dsimp only [u4, u3, u2, u1]
            rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, huB])
        (by dsimp only [u4]; rw [set_regs_eq]) hBf (by omega) (by omega)
    let u6 := u5.set rTmp (u5.mem (baseB + (jVal * s + kVal)))
    have s6 : RealExecWithin w (.op (.load rTmp rAddr)) u5 u6 1 :=
      RealExecWithin.load u5 rTmp rAddr
        (by dsimp only [u5]; rw [set_regs_eq]) (by omega)
        (by change Algebraic.admissible w (u.mem (baseB + (jVal * s + kVal))) = true
            rw [hmemB]; simp [Algebraic.admissible]; omega)
    have hu6Val : u6.regs rVal = .inl (A ⟨iVal, hi_lt⟩ ⟨jVal, hj_lt⟩) := by
      dsimp only [u6, u5, u4, u3, u2, u1]
      rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_eq]
      exact hmemA
    have hu6Tmp : u6.regs rTmp = .inl (B ⟨jVal, hj_lt⟩ ⟨kVal, hk_lt⟩) := by
      dsimp only [u6]; rw [set_regs_eq]; exact hmemB
    let u7 := u6.set rTmp (.inl (A ⟨iVal, hi_lt⟩ ⟨jVal, hj_lt⟩ * B ⟨jVal, hj_lt⟩ ⟨kVal, hk_lt⟩))
    have s7 : RealExecWithin w (.op (RealOp.wMul rTmp rVal rTmp)) u6 u7 1 :=
      RealExecWithin.wMul u6 rTmp rVal rTmp hu6Val hu6Tmp (by omega) (by omega) (by omega)
    let u8 := u7.set rAcc (.inl (partialDot A B ⟨iVal, hi_lt⟩ ⟨kVal, hk_lt⟩ jVal +
        A ⟨iVal, hi_lt⟩ ⟨jVal, hj_lt⟩ * B ⟨jVal, hj_lt⟩ ⟨kVal, hk_lt⟩))
    have s8 : RealExecWithin w (.op (RealOp.wAdd rAcc rAcc rTmp)) u7 u8 1 :=
      RealExecWithin.wAdd u7 rAcc rAcc rTmp
        (by dsimp only [u7, u6, u5, u4, u3, u2, u1]
            rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne,
              set_regs_ne, set_regs_ne, huAcc])
        (by dsimp only [u7]; rw [set_regs_eq]) hpd_f (by omega) hsum_f
    let u9 := u8.set rJ (.inl (jVal + 1))
    have s9 : RealExecWithin w (.op (RealOp.wAdd rJ rJ rOne)) u8 u9 1 :=
      RealExecWithin.wAdd u8 rJ rJ rOne
        (by dsimp only [u8, u7, u6, u5, u4, u3, u2, u1]
            rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne,
              set_regs_ne, set_regs_ne, set_regs_ne, huJ])
        (by dsimp only [u8, u7, u6, u5, u4, u3, u2, u1]
            rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne,
              set_regs_ne, set_regs_ne, set_regs_ne, hu1]) hjf h1f hj1f
    have eBody := s1.seq (s2.seq (s3.seq (s4.seq (s5.seq (s6.seq (s7.seq (s8.seq s9)))))))
    refine ⟨u9, eBody.mono (by omega), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, jVal + 1, by omega,
      ?_, ?_⟩, ?_⟩
    · dsimp only [u9, u8, u7, u6, u5, u4, u3, u2, u1]
      rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne,
        set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, huS]
    · dsimp only [u9, u8, u7, u6, u5, u4, u3, u2, u1]
      rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne,
        set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, huB]
    · dsimp only [u9, u8, u7, u6, u5, u4, u3, u2, u1]
      rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne,
        set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, hu1]
    · dsimp only [u9, u8, u7, u6, u5, u4, u3, u2, u1]
      rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne,
        set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, huI]
    · dsimp only [u9, u8, u7, u6, u5, u4, u3, u2, u1]
      rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne,
        set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, huK]
    · dsimp only [u9, u8, u7, u6, u5, u4, u3, u2, u1]
      rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne,
        set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, huRA]
    · dsimp only [u9, u8, u7, u6, u5, u4, u3, u2, u1]
      rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne,
        set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, huRC]
    · exact huMem
    · dsimp only [u9]; rw [set_regs_eq]
    · dsimp only [u9, u8]; rw [set_regs_ne, set_regs_eq]
      rw [partialDot_succ A B ⟨iVal, hi_lt⟩ ⟨kVal, hk_lt⟩ hj_lt]
    · rw [show u9.regs rJ = .inl (jVal + 1) from by dsimp only [u9]; rw [set_regs_eq], huJ]
      dsimp only
      exact Nat.sub_lt_sub_left hj_lt (Nat.lt_succ_self jVal)
  have hfalse : ∀ u, Inv u → (RealCond.wLt rJ rS).eval w u = some true ∨
      (RealCond.wLt rJ rS).eval w u = some false := by
    intro u ⟨huS, _, _, _, _, _, _, _, jVal, hjLe, huJ, _⟩
    rw [RealCond.wLt_eval u rJ rS huJ huS (by omega) hsf]
    by_cases h : jVal < s <;> simp [h]
  obtain ⟨uEnd, eLoop, ⟨huS, huB, hu1, huI, huK, huRA, huRC, huMem, jEnd, hjLe, huJ, huAcc⟩,
      hcond⟩ :=
    RealExecWithin.loop_invariant Inv
      (fun u => s - (match u.regs rJ with | .inl j => j | .inr _ => 0))
      hstep hfalse hm0_inv
  rw [RealCond.wLt_eval uEnd rJ rS huJ huS (by omega) hsf, Option.some.injEq,
    decide_eq_false_iff_not] at hcond
  have hjEnd : jEnd = s := by omega
  have huAcc_full : uEnd.regs rAcc = .inl (∑ j : Fin s, A ⟨iVal, hi_lt⟩ j * B j ⟨kVal, hk_lt⟩) := by
    rw [huAcc, hjEnd]; unfold partialDot; congr 1
    rw [Finset.sum_filter]; apply Finset.sum_congr rfl
    intro j _; simp [j.isLt]
  have hacc_f : ∑ j : Fin s, A ⟨iVal, hi_lt⟩ j * B j ⟨kVal, hk_lt⟩ < 2 ^ w := by
    have := partialDot_le A B hA hB ⟨iVal, hi_lt⟩ ⟨kVal, hk_lt⟩ s
    unfold partialDot at this
    have hsum_le : ∑ j : Fin s, A ⟨iVal, hi_lt⟩ j * B j ⟨kVal, hk_lt⟩ ≤ s := by
      calc ∑ j : Fin s, A ⟨iVal, hi_lt⟩ j * B j ⟨kVal, hk_lt⟩
          = (Finset.univ.filter fun u : Fin s => u.val < s).sum fun u =>
              A ⟨iVal, hi_lt⟩ u * B u ⟨kVal, hk_lt⟩ := by
            rw [Finset.sum_filter]; exact (Finset.sum_congr rfl fun u _ => by simp [u.isLt]).symm
        _ ≤ s := this
    omega
  have hi_k : iVal * s + kVal < s * s := by
    have h1 : (iVal + 1) * s ≤ s * s := Nat.mul_le_mul_right s hi_lt
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  let uf1 := uEnd.set rAddr (.inl (baseC + iVal * s + kVal))
  have sF1 : RealExecWithin w (.op (RealOp.wAdd rAddr rRowC rK)) uEnd uf1 1 :=
    RealExecWithin.wAdd uEnd rAddr rRowC rK huRC huK hRCf hkf (by omega)
  let uf2 := uf1.write (baseC + iVal * s + kVal)
    (.inl (∑ j : Fin s, A ⟨iVal, hi_lt⟩ j * B j ⟨kVal, hk_lt⟩))
  have sF2 : RealExecWithin w (.op (.store rAddr rAcc)) uf1
      (uf1.write (baseC + iVal * s + kVal) (uf1.regs rAcc)) 1 :=
    RealExecWithin.store uf1 rAddr rAcc (by dsimp only [uf1]; rw [set_regs_eq]) (by omega)
      (by dsimp only [uf1]; rw [set_regs_ne, huAcc_full]; simp [Algebraic.admissible, hacc_f])
  have sF2' : RealExecWithin w (.op (.store rAddr rAcc)) uf1 uf2 1 := by
    rwa [show uf1.regs rAcc = .inl (∑ j : Fin s, A ⟨iVal, hi_lt⟩ j * B j ⟨kVal, hk_lt⟩) from by
      dsimp only [uf1]; rw [set_regs_ne, huAcc_full]] at sF2
  let uf3 := uf2.set rK (.inl (kVal + 1))
  have sF3 : RealExecWithin w (.op (RealOp.wAdd rK rK rOne)) uf2 uf3 1 :=
    RealExecWithin.wAdd uf2 rK rK rOne
      (by dsimp only [uf2, uf1]; change uf1.regs rK = _; rw [set_regs_ne, huK])
      (by dsimp only [uf2, uf1]; change uf1.regs rOne = _; rw [set_regs_ne, hu1]) hkf h1f hk1f
  have eFin := sF1.seq (sF2'.seq sF3)
  have eAll : RealExecWithin w midBody m uf3 (s * 11 + 8) := by
    have hmeas : s - (match m0.regs rJ with | .inl j => j | .inr _ => 0) = s := by
      dsimp only [m0]; rw [set_regs_eq]; simp
    rw [hmeas] at eLoop
    exact (sAcc0.seq (sJ0.seq (eLoop.seq eFin))).mono (by omega)
  refine ⟨uf3, eAll, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [uf3, uf2, uf1]; change (uf1.set rK _).regs rS = _
    rw [set_regs_ne, set_regs_ne, huS]
  · dsimp only [uf3, uf2, uf1]; change (uf1.set rK _).regs rB = _
    rw [set_regs_ne, set_regs_ne, huB]
  · dsimp only [uf3, uf2, uf1]; change (uf1.set rK _).regs rOne = _
    rw [set_regs_ne, set_regs_ne, hu1]
  · dsimp only [uf3, uf2, uf1]; change (uf1.set rK _).regs rI = _
    rw [set_regs_ne, set_regs_ne, huI]
  · dsimp only [uf3, uf2, uf1]; change (uf1.set rK _).regs rRowA = _
    rw [set_regs_ne, set_regs_ne, huRA]
  · dsimp only [uf3, uf2, uf1]; change (uf1.set rK _).regs rRowC = _
    rw [set_regs_ne, set_regs_ne, huRC]
  · intro a ha
    change uf2.mem a = x.mem a
    dsimp only [uf2, uf1, GenericRAM.Data.write, GenericRAM.Data.set]
    rw [Function.update_of_ne (by omega : a ≠ baseC + iVal * s + kVal), huMem, hmMem a ha]
  · intro i' k' hi'
    have hne : baseC + i'.val * s + k'.val ≠ baseC + iVal * s + kVal := by
      intro heq
      have h1 : i'.val * s + k'.val = iVal * s + kVal := by omega
      have h2 : (i'.val + 1) * s ≤ iVal * s := Nat.mul_le_mul_right s hi'
      rw [Nat.add_mul, Nat.one_mul] at h2; have := k'.isLt; omega
    change uf2.mem (baseC + i'.val * s + k'.val) = _
    dsimp only [uf2, uf1, GenericRAM.Data.write, GenericRAM.Data.set]
    rw [Function.update_of_ne hne, huMem, hmPrev i' k' hi']
  · intro k' hk'
    by_cases hkeq : k'.val = kVal
    · have hk'_eq : k' = ⟨kVal, hk_lt⟩ := Fin.ext hkeq
      subst hk'_eq
      change uf2.mem (baseC + iVal * s + kVal) = _
      dsimp only [uf2, uf1, GenericRAM.Data.write, GenericRAM.Data.set]
      rw [Function.update_self]
    · have hk'_lt : k'.val < kVal := by omega
      have hne : baseC + iVal * s + k'.val ≠ baseC + iVal * s + kVal := by omega
      change uf2.mem (baseC + iVal * s + k'.val) = _
      dsimp only [uf2, uf1, GenericRAM.Data.write, GenericRAM.Data.set]
      rw [Function.update_of_ne hne, huMem, hmCur k' hk'_lt]
  · dsimp only [uf3]; rw [set_regs_eq]

private theorem exec_naive {w s baseA baseB baseC free : ℕ} (x : RealData 15)
    (A B : Fin s → Fin s → ℕ)
    (hs : 0 < s) (hAB : baseA + s * s ≤ baseB) (hBC : baseB + s * s ≤ baseC)
    (hCF : baseC + s * s ≤ free) (hw : 2 * Nat.clog 2 (free + s + 2) ≤ w)
    (hrS : x.regs rS = .inl s) (hrA : x.regs rA = .inl baseA)
    (hrB : x.regs rB = .inl baseB) (hrC : x.regs rC = .inl baseC)
    (hA : ∀ i j, A i j ≤ 1) (hB : ∀ i j, B i j ≤ 1)
    (hmA : ∀ i j, x.mem (baseA + i.val * s + j.val) = .inl (A i j))
    (hmB : ∀ i j, x.mem (baseB + i.val * s + j.val) = .inl (B i j)) :
    ∃ y : RealData 15,
      RealExecWithin w code x y (timeBound s) ∧
      (∀ i k : Fin s, ∃ v : ℕ,
        y.mem (baseC + i.val * s + k.val) = .inl v ∧
        v < 2 ^ w ∧
        (v ≠ 0 ↔ ∃ j : Fin s, A i j = 1 ∧ B j k = 1)) ∧
      ∀ a < baseA, y.mem a = x.mem a := by
  have hfB : free + s + 2 < 2 ^ w := fits_of_two_clog_lt (by omega) hw
  have h1f : 1 < 2 ^ w := by omega
  have hsf : s < 2 ^ w := by have : s ≤ s * s := Nat.le_mul_self s; omega
  have hAf : baseA < 2 ^ w := by omega
  have hBf : baseB < 2 ^ w := by omega
  have hCf : baseC < 2 ^ w := by omega
  let x0 := (((x.set rOne (.inl 1)).set rI (.inl 0)).set rRowA (.inl baseA)).set rRowC (.inl baseC)
  have eSetup1 := RealExecWithin.wConst (w := w) (k := 1) x rOne h1f
  have eSetup2 := RealExecWithin.wConst (w := w) (k := 0) (x.set rOne (.inl 1)) rI (by omega)
  have eSetup3 := RealExecWithin.copy (w := w) ((x.set rOne (.inl 1)).set rI (.inl 0)) rRowA rA
    (by rw [set_regs_ne, set_regs_ne, hrA]; simp [Algebraic.admissible, hAf])
  have eSetup4 := RealExecWithin.copy (w := w)
    (((x.set rOne (.inl 1)).set rI (.inl 0)).set rRowA (.inl baseA))
    rRowC rC (by
      rw [set_regs_ne, set_regs_ne, set_regs_ne, hrC]
      simp [Algebraic.admissible, hCf])
  have eSetup3' : RealExecWithin w (.op (.copy rRowA rA))
      ((x.set rOne (.inl 1)).set rI (.inl 0))
      (((x.set rOne (.inl 1)).set rI (.inl 0)).set rRowA (.inl baseA)) 1 := by
    rwa [show ((x.set rOne (.inl 1)).set rI (.inl 0)).regs rA = .inl baseA from by
      rw [set_regs_ne, set_regs_ne, hrA]] at eSetup3
  have eSetup4' : RealExecWithin w (.op (.copy rRowC rC))
      (((x.set rOne (.inl 1)).set rI (.inl 0)).set rRowA (.inl baseA)) x0 1 := by
    rwa [show (((x.set rOne (.inl 1)).set rI (.inl 0)).set rRowA (.inl baseA)).regs rC =
      .inl baseC from by rw [set_regs_ne, set_regs_ne, set_regs_ne, hrC]] at eSetup4
  let OutInv : RealData 15 → Prop := fun m =>
    m.regs rS = .inl s ∧ m.regs rB = .inl baseB ∧ m.regs rOne = .inl 1 ∧
    (∀ a < baseC, m.mem a = x.mem a) ∧
    ∃ iVal : ℕ, iVal ≤ s ∧ m.regs rI = .inl iVal ∧
      m.regs rRowA = .inl (baseA + iVal * s) ∧ m.regs rRowC = .inl (baseC + iVal * s) ∧
      ∀ (i' k' : Fin s), i'.val < iVal →
        m.mem (baseC + i'.val * s + k'.val) = .inl (∑ j : Fin s, A i' j * B j k')
  have hx0_inv : OutInv x0 :=
    ⟨by dsimp only [x0]; rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, hrS],
      by dsimp only [x0]; rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_ne, hrB],
      by dsimp only [x0]; rw [set_regs_ne, set_regs_ne, set_regs_ne, set_regs_eq],
      fun _ _ => rfl, 0, Nat.zero_le _,
      by dsimp only [x0]; rw [set_regs_ne, set_regs_ne, set_regs_eq],
      by dsimp only [x0]; rw [set_regs_ne, set_regs_eq, Nat.zero_mul, Nat.add_zero],
      by dsimp only [x0]; rw [set_regs_eq, Nat.zero_mul, Nat.add_zero],
      fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  have hOutStep : ∀ m, OutInv m → (RealCond.wLt rI rS).eval w m = some true →
      ∃ m', RealExecWithin w outerBody m m' (s * (s * 11 + 10) + 6) ∧ OutInv m' ∧
        s - (match m'.regs rI with | .inl i => i | .inr _ => 0) <
          s - (match m.regs rI with | .inl i => i | .inr _ => 0) := by
    intro m ⟨hmS, hmB', hm1, hmMem, iVal, hiLe, hmI, hmRA, hmRC, hmPrev⟩ hcond
    have hif : iVal < 2 ^ w := by omega
    rw [RealCond.wLt_eval m rI rS hmI hmS hif hsf, Option.some.injEq, decide_eq_true_eq] at hcond
    have hi_lt : iVal < s := hcond
    let m0 := m.set rK (.inl 0)
    have eK0 : RealExecWithin w (.op (RealOp.wConst rK 0)) m m0 1 :=
      RealExecWithin.wConst (w := w) (k := 0) m rK (by omega)
    let MidInv : RealData 15 → Prop := fun u =>
      u.regs rS = .inl s ∧ u.regs rB = .inl baseB ∧ u.regs rOne = .inl 1 ∧
      u.regs rI = .inl iVal ∧ u.regs rRowA = .inl (baseA + iVal * s) ∧
      u.regs rRowC = .inl (baseC + iVal * s) ∧
      (∀ a < baseC, u.mem a = x.mem a) ∧
      (∀ (i' k' : Fin s), i'.val < iVal →
        u.mem (baseC + i'.val * s + k'.val) = .inl (∑ j : Fin s, A i' j * B j k')) ∧
      ∃ kVal : ℕ, kVal ≤ s ∧ u.regs rK = .inl kVal ∧
        ∀ (k' : Fin s), k'.val < kVal →
          u.mem (baseC + iVal * s + k'.val) = .inl (∑ j : Fin s, A ⟨iVal, hi_lt⟩ j * B j k')
    have hm0_mid : MidInv m0 :=
      ⟨by dsimp only [m0]; rw [set_regs_ne, hmS], by dsimp only [m0]; rw [set_regs_ne, hmB'],
        by dsimp only [m0]; rw [set_regs_ne, hm1], by dsimp only [m0]; rw [set_regs_ne, hmI],
        by dsimp only [m0]; rw [set_regs_ne, hmRA], by dsimp only [m0]; rw [set_regs_ne, hmRC],
        hmMem, hmPrev, 0, Nat.zero_le _, by dsimp only [m0]; rw [set_regs_eq],
        fun _ h => absurd h (Nat.not_lt_zero _)⟩
    have hMidStep : ∀ u, MidInv u → (RealCond.wLt rK rS).eval w u = some true →
        ∃ v, RealExecWithin w midBody u v (s * 11 + 8) ∧ MidInv v ∧
          s - (match v.regs rK with | .inl k => k | .inr _ => 0) <
            s - (match u.regs rK with | .inl k => k | .inr _ => 0) := by
      intro u ⟨huS, huB, hu1, huI, huRA, huRC, huMem, huPrev, kVal, hkLe, huK, huCur⟩ hcK
      have hkf : kVal < 2 ^ w := by omega
      rw [RealCond.wLt_eval u rK rS huK huS hkf hsf, Option.some.injEq, decide_eq_true_eq] at hcK
      obtain ⟨v, ev, hvS, hvB, hv1, hvI, hvRA, hvRC, hvMem, hvPrev, hvCur, hvK⟩ :=
        exec_midBody x u A B iVal kVal hi_lt hcK hAB hBC hCF hfB hA hB hmA hmB
          huS huB hu1 huI huK huRA huRC huMem huPrev huCur
      refine ⟨v, ev, ⟨hvS, hvB, hv1, hvI, hvRA, hvRC, hvMem, hvPrev, kVal + 1, by omega,
        hvK, hvCur⟩, ?_⟩
      rw [huK, hvK]; dsimp only
      exact Nat.sub_lt_sub_left hcK (Nat.lt_succ_self kVal)
    have hMidFalse : ∀ u, MidInv u → (RealCond.wLt rK rS).eval w u = some true ∨
        (RealCond.wLt rK rS).eval w u = some false := by
      intro u ⟨huS, _, _, _, _, _, _, _, kVal, hkLe, huK, _⟩
      rw [RealCond.wLt_eval u rK rS huK huS (by omega) hsf]
      by_cases h : kVal < s <;> simp [h]
    obtain ⟨m1, eMid, ⟨h1S, h1B, h11, h1I, h1RA, h1RC, h1Mem, h1Prev, kEnd, hkLe, h1K, h1Cur⟩,
        hcK⟩ :=
      RealExecWithin.loop_invariant MidInv
        (fun u => s - (match u.regs rK with | .inl k => k | .inr _ => 0))
        hMidStep hMidFalse hm0_mid
    rw [RealCond.wLt_eval m1 rK rS h1K h1S (by omega) hsf, Option.some.injEq,
      decide_eq_false_iff_not] at hcK
    have hkEnd : kEnd = s := by omega
    have hRAf : baseA + iVal * s < 2 ^ w := by
      have : iVal * s ≤ s * s := Nat.mul_le_mul_right s hi_lt.le; omega
    have hRCf : baseC + iVal * s < 2 ^ w := by
      have : iVal * s ≤ s * s := Nat.mul_le_mul_right s hi_lt.le; omega
    have hRA1f : baseA + iVal * s + s < 2 ^ w := by
      have : (iVal + 1) * s ≤ s * s := Nat.mul_le_mul_right s hi_lt
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    have hRC1f : baseC + iVal * s + s < 2 ^ w := by
      have : (iVal + 1) * s ≤ s * s := Nat.mul_le_mul_right s hi_lt
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    let m2 := m1.set rRowA (.inl (baseA + iVal * s + s))
    have sRA := RealExecWithin.wAdd m1 rRowA rRowA rS h1RA h1S hRAf hsf hRA1f
    let m3 := m2.set rRowC (.inl (baseC + iVal * s + s))
    have sRC := RealExecWithin.wAdd m2 rRowC rRowC rS
      (by dsimp only [m2]; rw [set_regs_ne, h1RC])
      (by dsimp only [m2]; rw [set_regs_ne, h1S]) hRCf hsf hRC1f
    let m4 := m3.set rI (.inl (iVal + 1))
    have sI := RealExecWithin.wAdd m3 rI rI rOne
      (by dsimp only [m3, m2]; rw [set_regs_ne, set_regs_ne, h1I])
      (by dsimp only [m3, m2]; rw [set_regs_ne, set_regs_ne, h11]) hif h1f (by omega)
    have eFin := sRA.seq (sRC.seq sI)
    have eOut : RealExecWithin w outerBody m m4 (s * (s * 11 + 10) + 6) := by
      have hm0_meas : s - (match m0.regs rK with | .inl k => k | .inr _ => 0) = s := by
        dsimp only [m0]; rw [set_regs_eq]; dsimp only; rw [Nat.sub_zero]
      rw [hm0_meas] at eMid
      exact (eK0.seq (eMid.seq eFin)).mono
        (by rw [show s * 11 + 8 + 2 = s * 11 + 10 from rfl]; omega)
    refine ⟨m4, eOut,
      ⟨by dsimp only [m4, m3, m2]; rw [set_regs_ne, set_regs_ne, set_regs_ne, h1S],
        by dsimp only [m4, m3, m2]; rw [set_regs_ne, set_regs_ne, set_regs_ne, h1B],
        by dsimp only [m4, m3, m2]; rw [set_regs_ne, set_regs_ne, set_regs_ne, h11],
        h1Mem,
        iVal + 1, by omega, by dsimp only [m4]; rw [set_regs_eq],
        by dsimp only [m4, m3, m2]; rw [set_regs_ne, set_regs_ne, set_regs_eq]
           simp [Nat.add_mul, Nat.add_assoc],
        by dsimp only [m4, m3]; rw [set_regs_ne, set_regs_eq]
           simp [Nat.add_mul, Nat.add_assoc], ?_⟩, ?_⟩
    · intro i' k' hi'
      by_cases hieq : i'.val = iVal
      · have hi'_eq : i' = ⟨iVal, hi_lt⟩ := Fin.ext hieq
        subst hi'_eq; simpa [m4, m3, m2, GenericRAM.Data.set] using h1Cur k' (hkEnd ▸ k'.isLt)
      · simpa [m4, m3, m2, GenericRAM.Data.set] using h1Prev i' k' (by omega)
    · rw [hmI, show m4.regs rI = .inl (iVal + 1) from by dsimp only [m4]; rw [set_regs_eq]]
      dsimp only
      exact Nat.sub_lt_sub_left hi_lt (Nat.lt_succ_self iVal)
  have hOutFalse : ∀ m, OutInv m → (RealCond.wLt rI rS).eval w m = some true ∨
      (RealCond.wLt rI rS).eval w m = some false := by
    intro m ⟨hmS, _, _, _, iVal, hiLe, hmI, _, _, _⟩
    rw [RealCond.wLt_eval m rI rS hmI hmS (by omega) hsf]
    by_cases h : iVal < s <;> simp [h]
  obtain ⟨y, eLoop, ⟨hyS, _, _, hyMem, iEnd, hiLe, hyI, _, _, hyPrev⟩, hcI⟩ :=
    RealExecWithin.loop_invariant OutInv
      (fun m => s - (match m.regs rI with | .inl i => i | .inr _ => 0))
      hOutStep hOutFalse hx0_inv
  rw [RealCond.wLt_eval y rI rS hyI hyS (by omega) hsf, Option.some.injEq,
    decide_eq_false_iff_not] at hcI
  have hiEnd : iEnd = s := by omega
  have heAll : RealExecWithin w code x y (timeBound s) := by
    have hmeas : s - (match x0.regs rI with | .inl i => i | .inr _ => 0) = s := by
      dsimp only [x0]; rw [set_regs_ne, set_regs_ne, set_regs_eq]; simp
    rw [hmeas] at eLoop
    have hle : 4 + (s * (s * (s * 11 + 10) + 6 + 2) + 2) ≤ timeBound s := by
      dsimp only [timeBound]
      have h1 : s ≤ s ^ 2 := by nlinarith
      have h2 : s ^ 2 ≤ s ^ 3 := by nlinarith
      nlinarith
    exact (eSetup1.seq (eSetup2.seq (eSetup3'.seq (eSetup4'.seq eLoop)))).mono (by omega)
  refine ⟨y, heAll, ?_, fun a ha => hyMem a (by omega)⟩
  intro i k
  refine ⟨∑ j : Fin s, A i j * B j k, hyPrev i k (hiEnd ▸ i.isLt), ?_, ?_⟩
  · have hsum : ∑ j : Fin s, A i j * B j k ≤ s := by
      calc ∑ j : Fin s, A i j * B j k
          ≤ ∑ _j : Fin s, 1 := Finset.sum_le_sum fun j _ => by
            have := hA i j; have := hB j k; nlinarith
        _ = s := by simp
    omega
  · constructor
    · intro hne
      by_contra hno
      push Not at hno
      apply hne
      apply Finset.sum_eq_zero
      intro j _
      have ha := hA i j
      have hb := hB j k
      have hj := hno j
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with h0 | h1
      · simp [h0]
      · simp [h1]; omega
    · rintro ⟨j, hAj, hBj⟩
      have hj_le : 1 ≤ ∑ u : Fin s, A i u * B u k := by
        calc 1 = A i j * B j k := by simp [hAj, hBj]
          _ ≤ ∑ u : Fin s, A i u * B u k :=
            Finset.single_le_sum (fun u _ => Nat.zero_le (A i u * B u k)) (Finset.mem_univ j)
      omega

theorem code_size : code.size = 31 := by decide

end NaiveRealMM

/-- Concrete unconditional 10-callee-register `RealMMCallee` running in `35 * s^3` steps. -/
def naiveRealMMCallee : RealMMCallee 10 where
  code := NaiveRealMM.code
  time := NaiveRealMM.timeBound
  widthCoeff := 2
  coeff_pos := by decide
  exec := fun _w _s _baseA _baseB _baseC _free x A B hs hAB hBC hCF hw
      hrS hrA hrB hrC _hrF hA hB hmA hmB =>
    NaiveRealMM.exec_naive x A B hs hAB hBC hCF hw hrS hrA hrB hrC hA hB hmA hmB

theorem naiveRealMMCallee_widthCoeff : naiveRealMMCallee.widthCoeff = 2 := by
  unfold naiveRealMMCallee; rfl

theorem naiveRealMMCallee_code_size : naiveRealMMCallee.code.size = 31 := by
  unfold naiveRealMMCallee; exact NaiveRealMM.code_size

theorem naiveRealMMCallee_time_mono : IsMMMonotone naiveRealMMCallee.time :=
  NaiveRealMM.timeBound_isMMMonotone

end Papers.arxiv_2605_08588
