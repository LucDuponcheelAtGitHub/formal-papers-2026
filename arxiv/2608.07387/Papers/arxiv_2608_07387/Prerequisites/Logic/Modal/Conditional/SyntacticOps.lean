module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander W. Kocurek, James Walsh, Yale
   Weiss, "Stalnaker's logical problem of conditionals is unsolvable", arXiv:2608.07387,
   https://arxiv.org/abs/2608.07387v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07387.Prerequisites.Logic.Modal.Conditional.Defs
public import Papers.arxiv_2608_07387.Prerequisites.Logic.Modal.Conditional.GodelCoding
public import Mathlib.Computability.Primrec.List

/-!
# First-Order Conditional Logic: Primitive-Recursive Syntactic Operations

This module develops primitive-recursive code-level and formula-level syntactic operations for
first-order quantified conditional logic (`ConditionalLogic.CondFormula`) under standard Lean
axioms:
- Code-level free-variable test `occursFreeCode`, binary primitive recursiveness
  (`primrec₂_occursFreeCode`), agreement with `CondFormula.occursFree`
  (`occursFreeCode_encodeCondFormula`), and binary primitive recursiveness of
  `CondFormula.occursFree` (`primrec₂_occursFree`).
- Code-level capture-avoidance test `isFreeForCode`, binary primitive recursiveness
  (`primrec₂_isFreeForCode`), agreement with `CondFormula.isFreeFor`
  (`isFreeForCode_encodeCondFormula`), and primitive recursiveness of `CondFormula.isFreeFor`
  (`primrec_isFreeFor`).
- Code-level variable substitution `substVarCode`, binary primitive recursiveness
  (`primrec₂_substVarCode`), commutation with `encodeCondFormula` and `CondFormula.substVar`
  (`substVarCode_encodeCondFormula`), and primitive recursiveness of `CondFormula.substVar`
  (`primrec_substVar`).

## Main declarations

- `ConditionalLogic.occursFreeCode`, `ConditionalLogic.primrec₂_occursFreeCode`,
  `ConditionalLogic.occursFreeCode_encodeCondFormula`, `ConditionalLogic.primrec₂_occursFree`:
  primitive-recursive free-variable occurrence testing on codes and formulas.
- `ConditionalLogic.isFreeForCode`, `ConditionalLogic.primrec₂_isFreeForCode`,
  `ConditionalLogic.isFreeForCode_encodeCondFormula`, `ConditionalLogic.primrec_isFreeFor`:
  primitive-recursive capture-avoidance testing on codes and formulas.
- `ConditionalLogic.substVarCode`, `ConditionalLogic.primrec₂_substVarCode`,
  `ConditionalLogic.substVarCode_encodeCondFormula`, `ConditionalLogic.primrec_substVar`:
  primitive-recursive capture-respecting variable substitution on codes and formulas.
-/

public section

namespace ConditionalLogic

private lemma primrec_body1 : Primrec (fun c : ℕ ↦ c.unpair.2.unpair.1) :=
  Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))

private lemma primrec_body2 : Primrec (fun c : ℕ ↦ c.unpair.2.unpair.2) :=
  Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))

private lemma ge_five_ne_tags {t : ℕ} (ht : 5 ≤ t) :
    t ≠ 0 ∧ t ≠ 1 ∧ t ≠ 2 ∧ t ≠ 3 ∧ t ≠ 4 := by omega

/-! ### 1. Primitive-Recursive Free-Variable Testing -/

/-- Code-level free-variable occurrence predicate `occursFreeCode x c`. -/
def occursFreeCode (x c : ℕ) : Bool :=
  if c.unpair.1 = 0 then (Denumerable.ofNat (List ℕ) c.unpair.2.unpair.2).any (· == x)
  else if h1 : c.unpair.1 = 1 then
    have : c.unpair.2 < c := nat_unpair_right_lt_of_pos_left (by omega)
    occursFreeCode x c.unpair.2
  else if h2 : c.unpair.1 = 2 then
    have : c.unpair.2.unpair.1 < c := (nat_unpair_sub_lt (by omega)).1
    have : c.unpair.2.unpair.2 < c := (nat_unpair_sub_lt (by omega)).2
    occursFreeCode x c.unpair.2.unpair.1 || occursFreeCode x c.unpair.2.unpair.2
  else if h3 : c.unpair.1 = 3 then
    have : c.unpair.2.unpair.1 < c := (nat_unpair_sub_lt (by omega)).1
    have : c.unpair.2.unpair.2 < c := (nat_unpair_sub_lt (by omega)).2
    occursFreeCode x c.unpair.2.unpair.1 || occursFreeCode x c.unpair.2.unpair.2
  else if h4 : c.unpair.1 = 4 then
    have : c.unpair.2.unpair.2 < c := (nat_unpair_sub_lt (by omega)).2
    if c.unpair.2.unpair.1 = x then false else occursFreeCode x c.unpair.2.unpair.2
  else false
termination_by c

/-- `occursFreeCode` is binary primitive recursive. -/
theorem primrec₂_occursFreeCode : Primrec₂ occursFreeCode := by
  have hany : Primrec₂ (fun (l : List ℕ) (x : ℕ) ↦ l.any (· == x)) := by
    refine (Primrec.list_foldr .fst (.const false)
      (Primrec.or.comp (Primrec.eq.decide.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .fst))
        (Primrec.snd.comp .snd)).to₂).to₂.of_eq fun l x ↦ ?_
    induction l with
    | nil => rfl
    | cons a _ ih =>
      simp only [List.foldr_cons, List.any_cons, ih]
      by_cases h : a = x <;> simp [h]
  have hor : Primrec fun q : ℕ × ℕ × Bool × Bool ↦ q.2.2.1 || q.2.2.2 :=
    Primrec.or.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  refine primrec₂_condCode_rec occursFreeCode
    (fun x c ↦ (Denumerable.ofNat (List ℕ) c.unpair.2.unpair.2).any (· == x))
    (fun _ _ b ↦ b) (fun _ _ b₁ b₂ ↦ b₁ || b₂) (fun _ _ b₁ b₂ ↦ b₁ || b₂)
    (fun x c b ↦ if c.unpair.2.unpair.1 = x then false else b) (fun _ _ ↦ false)
    (hany.comp ((Primrec.ofNat (List ℕ)).comp (primrec_body2.comp .snd)) .fst).to₂
    (Primrec.snd.comp Primrec.snd) hor hor
    (Primrec.ite (Primrec.eq.comp (primrec_body1.comp (Primrec.fst.comp .snd)) .fst)
      (.const false) (Primrec.snd.comp .snd))
    (Primrec.const false).to₂
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro x c hc; rw [occursFreeCode]; simp [hc]
  · intro x c hc; rw [occursFreeCode]; simp [hc]
  · intro x c hc; rw [occursFreeCode]; simp [hc]
  · intro x c hc; rw [occursFreeCode]; simp [hc]
  · intro x c hc; rw [occursFreeCode]; simp [hc]
  · intro x c h5
    obtain ⟨h0, h1, h2, h3, h4⟩ := ge_five_ne_tags h5
    rw [occursFreeCode]; simp [h0, h1, h2, h3, h4]

/-- `occursFreeCode` agrees with `CondFormula.occursFree` on encoded formulas. -/
@[simp, grind =] theorem occursFreeCode_encodeCondFormula (x : ℕ) (φ : CondFormula) :
    occursFreeCode x (encodeCondFormula φ) = φ.occursFree x := by
  induction φ with
  | atom _ _ _ => rw [occursFreeCode]; simp [encodeCondFormula_atom, Denumerable.ofNat_encode]
  | neg _ ih => rw [occursFreeCode]; simp [encodeCondFormula_neg, ih]
  | imp _ _ ih₁ ih₂ => rw [occursFreeCode]; simp [encodeCondFormula_imp, ih₁, ih₂]
  | cond _ _ ih₁ ih₂ => rw [occursFreeCode]; simp [encodeCondFormula_cond, ih₁, ih₂]
  | all _ _ ih => rw [occursFreeCode]; simp [encodeCondFormula_all, ih]

/-- `CondFormula.occursFree` is binary primitive recursive. -/
theorem primrec₂_occursFree : Primrec₂ CondFormula.occursFree := by
  refine (primrec₂_occursFreeCode.comp .fst (Primrec.encode.comp .snd)).to₂.of_eq fun x φ ↦ ?_
  simp

/-! ### 2. Primitive-Recursive Capture-Avoidance Testing -/

/-- Code-level capture-avoidance predicate `isFreeForCode (y, x) c`. -/
def isFreeForCode (p : ℕ × ℕ) (c : ℕ) : Bool :=
  if c.unpair.1 = 0 then true
  else if h1 : c.unpair.1 = 1 then
    have : c.unpair.2 < c := nat_unpair_right_lt_of_pos_left (by omega)
    isFreeForCode p c.unpair.2
  else if h2 : c.unpair.1 = 2 then
    have : c.unpair.2.unpair.1 < c := (nat_unpair_sub_lt (by omega)).1
    have : c.unpair.2.unpair.2 < c := (nat_unpair_sub_lt (by omega)).2
    isFreeForCode p c.unpair.2.unpair.1 && isFreeForCode p c.unpair.2.unpair.2
  else if h3 : c.unpair.1 = 3 then
    have : c.unpair.2.unpair.1 < c := (nat_unpair_sub_lt (by omega)).1
    have : c.unpair.2.unpair.2 < c := (nat_unpair_sub_lt (by omega)).2
    isFreeForCode p c.unpair.2.unpair.1 && isFreeForCode p c.unpair.2.unpair.2
  else if h4 : c.unpair.1 = 4 then
    have : c.unpair.2.unpair.2 < c := (nat_unpair_sub_lt (by omega)).2
    if c.unpair.2.unpair.1 = p.2 then true
    else if c.unpair.2.unpair.1 = p.1 then !(occursFreeCode p.2 c.unpair.2.unpair.2)
    else isFreeForCode p c.unpair.2.unpair.2
  else false
termination_by c

/-- `isFreeForCode` is binary primitive recursive. -/
theorem primrec₂_isFreeForCode : Primrec₂ isFreeForCode := by
  have hand : Primrec fun q : (ℕ × ℕ) × ℕ × Bool × Bool ↦ q.2.2.1 && q.2.2.2 :=
    Primrec.and.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hg4 : Primrec fun q : (ℕ × ℕ) × ℕ × Bool ↦
      if q.2.1.unpair.2.unpair.1 = q.1.2 then true
      else if q.2.1.unpair.2.unpair.1 = q.1.1 then !(occursFreeCode q.1.2 q.2.1.unpair.2.unpair.2)
      else q.2.2 := by
    have py : Primrec fun q : (ℕ × ℕ) × ℕ × Bool ↦ q.1.1 := Primrec.fst.comp Primrec.fst
    have px : Primrec fun q : (ℕ × ℕ) × ℕ × Bool ↦ q.1.2 := Primrec.snd.comp Primrec.fst
    have pc : Primrec fun q : (ℕ × ℕ) × ℕ × Bool ↦ q.2.1 := Primrec.fst.comp Primrec.snd
    have pb : Primrec fun q : (ℕ × ℕ) × ℕ × Bool ↦ q.2.2 := Primrec.snd.comp Primrec.snd
    exact Primrec.ite (Primrec.eq.comp (primrec_body1.comp pc) px) (.const true)
      (Primrec.ite (Primrec.eq.comp (primrec_body1.comp pc) py)
        (Primrec.not.comp (primrec₂_occursFreeCode.comp px (primrec_body2.comp pc))) pb)
  refine primrec₂_condCode_rec isFreeForCode
    (fun _ _ ↦ true) (fun _ _ b ↦ b) (fun _ _ b₁ b₂ ↦ b₁ && b₂)
    (fun _ _ b₁ b₂ ↦ b₁ && b₂)
    (fun p c b ↦ if c.unpair.2.unpair.1 = p.2 then true
      else if c.unpair.2.unpair.1 = p.1 then !(occursFreeCode p.2 c.unpair.2.unpair.2)
      else b)
    (fun _ _ ↦ false)
    (Primrec.const true).to₂ (Primrec.snd.comp Primrec.snd) hand hand hg4
    (Primrec.const false).to₂ ?_ ?_ ?_ ?_ ?_ ?_
  · intro p c hc; rw [isFreeForCode]; simp [hc]
  · intro p c hc; rw [isFreeForCode]; simp [hc]
  · intro p c hc; rw [isFreeForCode]; simp [hc]
  · intro p c hc; rw [isFreeForCode]; simp [hc]
  · intro p c hc; rw [isFreeForCode]; simp [hc]
  · intro p c h5
    obtain ⟨h0, h1, h2, h3, h4⟩ := ge_five_ne_tags h5
    rw [isFreeForCode]; simp [h0, h1, h2, h3, h4]

/-- `isFreeForCode` agrees with `CondFormula.isFreeFor` on encoded formulas. -/
@[simp, grind =] theorem isFreeForCode_encodeCondFormula (y x : ℕ) (φ : CondFormula) :
    isFreeForCode (y, x) (encodeCondFormula φ) = φ.isFreeFor y x := by
  induction φ with
  | atom _ _ _ => rw [isFreeForCode]; simp [encodeCondFormula_atom]
  | neg _ ih => rw [isFreeForCode]; simp [encodeCondFormula_neg, ih]
  | imp _ _ ih₁ ih₂ => rw [isFreeForCode]; simp [encodeCondFormula_imp, ih₁, ih₂]
  | cond _ _ ih₁ ih₂ => rw [isFreeForCode]; simp [encodeCondFormula_cond, ih₁, ih₂]
  | all _ _ ih =>
    rw [isFreeForCode]; simp [encodeCondFormula_all, ih, occursFreeCode_encodeCondFormula]

/-- `CondFormula.isFreeFor` (uncurried on `(ℕ × ℕ) × CondFormula`) is primitive recursive. -/
theorem primrec_isFreeFor :
    Primrec (fun p : (ℕ × ℕ) × CondFormula ↦ p.2.isFreeFor p.1.1 p.1.2) := by
  refine (primrec₂_isFreeForCode.comp .fst (Primrec.encode.comp .snd)).of_eq fun ⟨⟨y, x⟩, φ⟩ ↦ ?_
  simp

/-! ### 3. Primitive-Recursive Variable Substitution and Non-Vacuity Witnesses -/

/-- Code-level variable substitution `substVarCode (x, y) c`. -/
def substVarCode (p : ℕ × ℕ) (c : ℕ) : ℕ :=
  if c.unpair.1 = 0 then
    let l := (Denumerable.ofNat (List ℕ) c.unpair.2.unpair.2).map fun v ↦
      if v = p.1 then p.2 else v
    condAtomCode c.unpair.2.unpair.1 (Encodable.encode l)
  else if h1 : c.unpair.1 = 1 then
    have : c.unpair.2 < c := nat_unpair_right_lt_of_pos_left (by omega)
    condNegCode (substVarCode p c.unpair.2)
  else if h2 : c.unpair.1 = 2 then
    have : c.unpair.2.unpair.1 < c := (nat_unpair_sub_lt (by omega)).1
    have : c.unpair.2.unpair.2 < c := (nat_unpair_sub_lt (by omega)).2
    condImpCode (substVarCode p c.unpair.2.unpair.1) (substVarCode p c.unpair.2.unpair.2)
  else if h3 : c.unpair.1 = 3 then
    have : c.unpair.2.unpair.1 < c := (nat_unpair_sub_lt (by omega)).1
    have : c.unpair.2.unpair.2 < c := (nat_unpair_sub_lt (by omega)).2
    condCondCode (substVarCode p c.unpair.2.unpair.1) (substVarCode p c.unpair.2.unpair.2)
  else if h4 : c.unpair.1 = 4 then
    have : c.unpair.2.unpair.2 < c := (nat_unpair_sub_lt (by omega)).2
    if c.unpair.2.unpair.1 = p.1 then c
    else condAllCode c.unpair.2.unpair.1 (substVarCode p c.unpair.2.unpair.2)
  else c
termination_by c

/-- `substVarCode` is binary primitive recursive. -/
theorem primrec₂_substVarCode : Primrec₂ substVarCode := by
  have hg0 : Primrec₂ fun (p : ℕ × ℕ) (c : ℕ) ↦
      condAtomCode c.unpair.2.unpair.1
        (Encodable.encode ((Denumerable.ofNat (List ℕ) c.unpair.2.unpair.2).map fun v ↦
          if v = p.1 then p.2 else v)) := by
    have px : Primrec fun q : (ℕ × ℕ) × ℕ ↦ q.1.1 := Primrec.fst.comp Primrec.fst
    have py : Primrec fun q : (ℕ × ℕ) × ℕ ↦ q.1.2 := Primrec.snd.comp Primrec.fst
    have pc : Primrec fun q : (ℕ × ℕ) × ℕ ↦ q.2 := Primrec.snd
    have hmap : Primrec fun q : (ℕ × ℕ) × ℕ ↦
        (Denumerable.ofNat (List ℕ) q.2.unpair.2.unpair.2).map fun v ↦
          if v = q.1.1 then q.1.2 else v :=
      Primrec.list_map ((Primrec.ofNat (List ℕ)).comp (primrec_body2.comp pc)) <|
        (Primrec.ite (Primrec.eq.comp .snd (px.comp .fst)) (py.comp .fst) .snd).to₂
    exact (primrec₂_condAtomCode.comp (primrec_body1.comp pc) (Primrec.encode.comp hmap)).to₂
  have hg4 : Primrec fun q : (ℕ × ℕ) × ℕ × ℕ ↦
      if q.2.1.unpair.2.unpair.1 = q.1.1 then q.2.1
      else condAllCode q.2.1.unpair.2.unpair.1 q.2.2 := by
    have px : Primrec fun q : (ℕ × ℕ) × ℕ × ℕ ↦ q.1.1 := Primrec.fst.comp Primrec.fst
    have pc : Primrec fun q : (ℕ × ℕ) × ℕ × ℕ ↦ q.2.1 := Primrec.fst.comp Primrec.snd
    have pr : Primrec fun q : (ℕ × ℕ) × ℕ × ℕ ↦ q.2.2 := Primrec.snd.comp Primrec.snd
    exact Primrec.ite (Primrec.eq.comp (primrec_body1.comp pc) px) pc
      (primrec₂_condAllCode.comp (primrec_body1.comp pc) pr)
  refine primrec₂_condCode_rec substVarCode
    (fun p c ↦
      let l := (Denumerable.ofNat (List ℕ) c.unpair.2.unpair.2).map fun v ↦
        if v = p.1 then p.2 else v
      condAtomCode c.unpair.2.unpair.1 (Encodable.encode l))
    (fun _ _ r ↦ condNegCode r)
    (fun _ _ r₁ r₂ ↦ condImpCode r₁ r₂)
    (fun _ _ r₁ r₂ ↦ condCondCode r₁ r₂)
    (fun p c r ↦ if c.unpair.2.unpair.1 = p.1 then c else condAllCode c.unpair.2.unpair.1 r)
    (fun _ c ↦ c)
    hg0
    (primrec_condNegCode.comp (Primrec.snd.comp Primrec.snd))
    (primrec₂_condImpCode.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    (primrec₂_condCondCode.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    hg4
    Primrec.snd.to₂
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro p c hc; rw [substVarCode]; simp [hc]
  · intro p c hc; rw [substVarCode]; simp [hc]
  · intro p c hc; rw [substVarCode]; simp [hc]
  · intro p c hc; rw [substVarCode]; simp [hc]
  · intro p c hc; rw [substVarCode]; simp [hc]
  · intro p c h5
    obtain ⟨h0, h1, h2, h3, h4⟩ := ge_five_ne_tags h5
    rw [substVarCode]; simp [h0, h1, h2, h3, h4]

/-- `substVarCode` agrees with `CondFormula.substVar` on encoded formulas. -/
@[simp, grind =] theorem substVarCode_encodeCondFormula (x y : ℕ) (φ : CondFormula) :
    substVarCode (x, y) (encodeCondFormula φ) = encodeCondFormula (φ.substVar x y) := by
  induction φ with
  | atom _ _ _ =>
    rw [substVarCode]
    simp only [encodeCondFormula_atom, Nat.unpair_pair, ↓reduceIte, Denumerable.ofNat_encode,
      CondFormula.substVar_atom, condAtomCode_def]
    congr 2; congr 1; rw [List.map_ofFn]; rfl
  | neg _ ih => rw [substVarCode]; simp [encodeCondFormula_neg, condNegCode_def, ih]
  | imp _ _ ih₁ ih₂ => rw [substVarCode]; simp [encodeCondFormula_imp, condImpCode_def, ih₁, ih₂]
  | cond _ _ ih₁ ih₂ =>
    rw [substVarCode]; simp [encodeCondFormula_cond, condCondCode_def, ih₁, ih₂]
  | all _ _ ih =>
    rw [substVarCode]
    simp only [encodeCondFormula_all, Nat.unpair_pair, Nat.reduceEqDiff, ↓reduceIte, ↓reduceDIte,
      CondFormula.substVar_all]
    split_ifs <;> [simp [encodeCondFormula_all]; simp [condAllCode_def, ih]]

/-- `CondFormula.substVar` commutes with `encodeCondFormula` via `substVarCode`. -/
theorem substVarCode_eq_encodeCondFormula_substVar (x y : ℕ) (φ : CondFormula) :
    substVarCode (x, y) (encodeCondFormula φ) = encodeCondFormula (φ.substVar x y) :=
  substVarCode_encodeCondFormula x y φ

/-- `CondFormula.substVar` (uncurried on `(ℕ × ℕ) × CondFormula`) is primitive recursive. -/
theorem primrec_substVar :
    Primrec (fun p : (ℕ × ℕ) × CondFormula ↦ p.2.substVar p.1.1 p.1.2) := by
  refine Primrec.encode_iff.mp <|
    (primrec₂_substVarCode.comp .fst (Primrec.encode.comp .snd)).of_eq fun ⟨⟨x, y⟩, φ⟩ ↦ ?_
  simp

/-- Non-vacuity negative witness: no variable occurs free in `condTopCode`. -/
theorem occursFreeCode_condTopCode (x : ℕ) : occursFreeCode x condTopCode = false := by
  rw [condTopCode_eq_encodeCondFormula, occursFreeCode_encodeCondFormula,
    CondFormula.occursFree_top]

/-- Non-vacuity positive witness: variable `x` occurs free in the unary atom code `P^1_idx(x)`. -/
theorem occursFreeCode_atom_self (idx x : ℕ) :
    occursFreeCode x (condAtomCode idx (Encodable.encode ([x] : List ℕ))) = true := by
  have hcode : condAtomCode idx (Encodable.encode ([x] : List ℕ)) =
      encodeCondFormula (.atom 1 idx (fun _ ↦ x)) := by
    rw [← condAtomCode_eq_encodeCondFormula]; rfl
  rw [hcode, occursFreeCode_encodeCondFormula, CondFormula.occursFree_atom]
  simp

end ConditionalLogic
