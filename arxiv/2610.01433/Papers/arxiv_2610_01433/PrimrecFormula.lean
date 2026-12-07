module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuki Nishimura, "Closure Semantics for Weak
   Modal Logics: Completeness and Representations", arXiv:2610.01433,
   https://arxiv.org/abs/2610.01433v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_01433.OnePoint
public import Mathlib.Computability.Primrec.Basic
public import Mathlib.Computability.Primrec.List

/-!
# Gödel Coding and Primitive-Recursive Combinators for Modal Formulas

This module constructs the canonical `Encodable` and `Primcodable` instances on `Formula K`
(from `[Encodable K]` and `[Primcodable K]`, respectively) and establishes primitive recursiveness
of the syntactic constructors, destructors, subformula lists (`subList`, `subBoxList`,
`subStarList`), and finite list powerset generation used in the primitive-recursive decision
procedure of Yuki Nishimura, *Closure Semantics for Weak Modal Logics: Completeness and
Representations* (`arXiv:2610.01433v2`), under standard Lean axioms.

## Main declarations

- `Formula.encodeFormula`, `Formula.decodeFormula`, `Formula.instEncodable`,
  `Formula.instPrimcodable`: explicit Cantor-pair Gödel numbering of `Formula K` and its
  `Primcodable` instance.
- `Formula.primrec_var`, `Formula.primrec_neg`, `Formula.primrec_imp`, `Formula.primrec_box`,
  `Formula.primrec_and`, `Formula.primrec_negSim`: primitive recursiveness of formula constructors
  and pseudo-negation.
- `Formula.unVar?`, `Formula.unNeg?`, `Formula.unImp?`, `Formula.unBox?`, `Formula.unAnd?`,
  `Formula.children`: syntactic destructors and their `Primrec` proofs.
- `Formula.subBoxList`, `Formula.subStarList`, `Formula.primrec_subList`,
  `Formula.primrec_subBoxList`, `Formula.primrec_subStarList`, `powersetList`,
  `primrec_powersetList`: list-level subformula closures and finite powerset enumeration.

## Source correspondence

- Subsection 3.1, Definitions at `main.tex:323-332` and
  Corollary 3.14 (`\label{cor:decidability}`, `main.tex:472-495`): `Formula.instPrimcodable`,
  `Formula.subBoxList`, `Formula.subStarList`, `Formula.primrec_subStarList`, `powersetList`,
  `primrec_powersetList`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_01433

universe u

namespace Formula

/-! ### Gödel Coding (`Encodable` and `Primcodable`) for `Formula K` -/

/-- Explicit Gödel code of a modal formula in `ℕ` using Cantor pairing tags `0..4`, shifted by
`+ 1` so every subformula code is strictly smaller than the code of its parent formula. -/
def encodeFormula {K : Type u} [Encodable K] : Formula K → ℕ
  | .var p => Nat.pair 0 (Encodable.encode p) + 1
  | .top => Nat.pair 1 0 + 1
  | .neg φ => Nat.pair 2 (encodeFormula φ) + 1
  | .imp φ ψ => Nat.pair 3 (Nat.pair (encodeFormula φ) (encodeFormula ψ)) + 1
  | .box φ => Nat.pair 4 (encodeFormula φ) + 1

/-- Partial inverse decoding `ℕ` into `Option (Formula K)` by strong recursion on codes. -/
def decodeFormula {K : Type u} [Encodable K] : ℕ → Option (Formula K)
  | 0 => none
  | m + 1 =>
    let u := Nat.unpair m
    have _hu : u.2 < m + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le m)
    if u.1 = 0 then
      (Encodable.decode (α := K) u.2).map Formula.var
    else if u.1 = 1 then
      if u.2 = 0 then some .top else none
    else if u.1 = 2 then
      (decodeFormula u.2).map Formula.neg
    else if u.1 = 3 then
      let v := Nat.unpair u.2
      have _hv₁ : v.1 < m + 1 :=
        Nat.lt_succ_of_le ((Nat.unpair_left_le u.2).trans (Nat.unpair_right_le m))
      have _hv₂ : v.2 < m + 1 :=
        Nat.lt_succ_of_le ((Nat.unpair_right_le u.2).trans (Nat.unpair_right_le m))
      (decodeFormula v.1).bind fun φ ↦ (decodeFormula v.2).map (Formula.imp φ)
    else if u.1 = 4 then
      (decodeFormula u.2).map Formula.box
    else
      none
termination_by n => n

@[simp]
theorem decodeFormula_encodeFormula {K : Type u} [Encodable K] (φ : Formula K) :
    decodeFormula (encodeFormula φ) = some φ := by
  induction φ with
  | var p => simp [encodeFormula, decodeFormula]
  | top => simp [encodeFormula, decodeFormula]
  | neg φ ih => simp [encodeFormula, decodeFormula, ih]
  | imp φ ψ ih₁ ih₂ => simp [encodeFormula, decodeFormula, ih₁, ih₂]
  | box φ ih => simp [encodeFormula, decodeFormula, ih]

/-- `Encodable` instance on `Formula K` induced by `encodeFormula` and `decodeFormula`. -/
instance instEncodable {K : Type u} [Encodable K] : Encodable (Formula K) where
  encode := encodeFormula
  decode := decodeFormula
  encodek := decodeFormula_encodeFormula

lemma encode_eq_encodeFormula {K : Type u} [Encodable K] (φ : Formula K) :
    Encodable.encode φ = encodeFormula φ := by rfl

lemma decode_eq_decodeFormula {K : Type u} [Encodable K] (n : ℕ) :
    Encodable.decode (α := Formula K) n = decodeFormula n := by rfl

private def encDecodeStep (K : Type u) [Encodable K] (T : List ℕ) : ℕ :=
  if T.length = 0 then 0
  else
    let m := T.length - 1
    let u := Nat.unpair m
    if u.1 = 0 then
      let r := Encodable.encode (Encodable.decode (α := K) u.2)
      if r = 0 then 0 else (Nat.pair 0 (r - 1) + 1) + 1
    else if u.1 = 1 then
      if u.2 = 0 then (Nat.pair 1 0 + 1) + 1 else 0
    else if u.1 = 2 then
      let r := T.getD u.2 0
      if r = 0 then 0 else (Nat.pair 2 (r - 1) + 1) + 1
    else if u.1 = 3 then
      let v := Nat.unpair u.2
      let r₁ := T.getD v.1 0
      let r₂ := T.getD v.2 0
      if r₁ = 0 ∨ r₂ = 0 then 0 else (Nat.pair 3 (Nat.pair (r₁ - 1) (r₂ - 1)) + 1) + 1
    else if u.1 = 4 then
      let r := T.getD u.2 0
      if r = 0 then 0 else (Nat.pair 4 (r - 1) + 1) + 1
    else 0

private lemma primrec_encDecodeStep (K : Type u) [Primcodable K] :
    Primrec (encDecodeStep K) := by
  have hlen : Primrec (@List.length ℕ) := Primrec.list_length
  have hm : Primrec (fun T : List ℕ ↦ T.length - 1) := Primrec.pred.comp hlen
  have hu : Primrec (fun T : List ℕ ↦ Nat.unpair (T.length - 1)) := Primrec.unpair.comp hm
  have hu₁ : Primrec (fun T : List ℕ ↦ (Nat.unpair (T.length - 1)).1) := Primrec.fst.comp hu
  have hu₂ : Primrec (fun T : List ℕ ↦ (Nat.unpair (T.length - 1)).2) := Primrec.snd.comp hu
  have hv : Primrec (fun T : List ℕ ↦ Nat.unpair (Nat.unpair (T.length - 1)).2) :=
    Primrec.unpair.comp hu₂
  have hv₁ : Primrec (fun T : List ℕ ↦ (Nat.unpair (Nat.unpair (T.length - 1)).2).1) :=
    Primrec.fst.comp hv
  have hv₂ : Primrec (fun T : List ℕ ↦ (Nat.unpair (Nat.unpair (T.length - 1)).2).2) :=
    Primrec.snd.comp hv
  have hrK : Primrec (fun T : List ℕ ↦
      Encodable.encode (Encodable.decode (α := K) (Nat.unpair (T.length - 1)).2)) :=
    Primrec.encdec.comp hu₂
  have hgetu : Primrec (fun T : List ℕ ↦ T.getD (Nat.unpair (T.length - 1)).2 0) :=
    (Primrec.list_getD 0).comp Primrec.id hu₂
  have hgetv₁ : Primrec (fun T : List ℕ ↦
      T.getD (Nat.unpair (Nat.unpair (T.length - 1)).2).1 0) :=
    (Primrec.list_getD 0).comp Primrec.id hv₁
  have hgetv₂ : Primrec (fun T : List ℕ ↦
      T.getD (Nat.unpair (Nat.unpair (T.length - 1)).2).2 0) :=
    (Primrec.list_getD 0).comp Primrec.id hv₂
  have htag0 : Primrec (fun T : List ℕ ↦
      let r := Encodable.encode (Encodable.decode (α := K) (Nat.unpair (T.length - 1)).2)
      if r = 0 then 0 else (Nat.pair 0 (r - 1) + 1) + 1) :=
    Primrec.ite (Primrec.eq.comp hrK (Primrec.const 0)) (Primrec.const 0)
      (Primrec.succ.comp (Primrec.succ.comp
        (Primrec₂.natPair.comp (Primrec.const 0) (Primrec.pred.comp hrK))))
  have htag1 : Primrec (fun T : List ℕ ↦
      if (Nat.unpair (T.length - 1)).2 = 0 then (Nat.pair 1 0 + 1) + 1 else 0) :=
    Primrec.ite (Primrec.eq.comp hu₂ (Primrec.const 0))
      (Primrec.const ((Nat.pair 1 0 + 1) + 1)) (Primrec.const 0)
  have htag2 : Primrec (fun T : List ℕ ↦
      let r := T.getD (Nat.unpair (T.length - 1)).2 0
      if r = 0 then 0 else (Nat.pair 2 (r - 1) + 1) + 1) :=
    Primrec.ite (Primrec.eq.comp hgetu (Primrec.const 0)) (Primrec.const 0)
      (Primrec.succ.comp (Primrec.succ.comp
        (Primrec₂.natPair.comp (Primrec.const 2) (Primrec.pred.comp hgetu))))
  have htag3 : Primrec (fun T : List ℕ ↦
      let r₁ := T.getD (Nat.unpair (Nat.unpair (T.length - 1)).2).1 0
      let r₂ := T.getD (Nat.unpair (Nat.unpair (T.length - 1)).2).2 0
      if r₁ = 0 ∨ r₂ = 0 then 0 else (Nat.pair 3 (Nat.pair (r₁ - 1) (r₂ - 1)) + 1) + 1) :=
    Primrec.ite
      ((Primrec.eq.comp hgetv₁ (Primrec.const 0)).or (Primrec.eq.comp hgetv₂ (Primrec.const 0)))
      (Primrec.const 0)
      (Primrec.succ.comp (Primrec.succ.comp
        (Primrec₂.natPair.comp (Primrec.const 3)
          (Primrec₂.natPair.comp (Primrec.pred.comp hgetv₁) (Primrec.pred.comp hgetv₂)))))
  have htag4 : Primrec (fun T : List ℕ ↦
      let r := T.getD (Nat.unpair (T.length - 1)).2 0
      if r = 0 then 0 else (Nat.pair 4 (r - 1) + 1) + 1) :=
    Primrec.ite (Primrec.eq.comp hgetu (Primrec.const 0)) (Primrec.const 0)
      (Primrec.succ.comp (Primrec.succ.comp
        (Primrec₂.natPair.comp (Primrec.const 4) (Primrec.pred.comp hgetu))))
  exact Primrec.ite (Primrec.eq.comp hlen (Primrec.const 0)) (Primrec.const 0)
    (Primrec.ite (Primrec.eq.comp hu₁ (Primrec.const 0)) htag0
      (Primrec.ite (Primrec.eq.comp hu₁ (Primrec.const 1)) htag1
        (Primrec.ite (Primrec.eq.comp hu₁ (Primrec.const 2)) htag2
          (Primrec.ite (Primrec.eq.comp hu₁ (Primrec.const 3)) htag3
            (Primrec.ite (Primrec.eq.comp hu₁ (Primrec.const 4)) htag4 (Primrec.const 0))))))

private lemma encDecodeStep_range {K : Type u} [Encodable K] (n : ℕ) :
    encDecodeStep K ((List.range n).map fun k ↦ Encodable.encode (decodeFormula (K := K) k)) =
      Encodable.encode (decodeFormula (K := K) n) := by
  have hget : ∀ {i : ℕ}, i < n →
      ((List.range n).map fun k ↦ Encodable.encode (decodeFormula (K := K) k)).getD i 0 =
        Encodable.encode (decodeFormula (K := K) i) := fun hi ↦ by
    simp [List.getD_eq_getElem?_getD, hi]
  cases n with
  | zero => simp [encDecodeStep, decodeFormula]
  | succ m =>
    have hu₂ : (Nat.unpair m).2 < m + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le m)
    have hv₁ : (Nat.unpair (Nat.unpair m).2).1 < m + 1 :=
      Nat.lt_succ_of_le ((Nat.unpair_left_le _).trans (Nat.unpair_right_le m))
    have hv₂ : (Nat.unpair (Nat.unpair m).2).2 < m + 1 :=
      Nat.lt_succ_of_le ((Nat.unpair_right_le _).trans (Nat.unpair_right_le m))
    dsimp only [encDecodeStep]
    rw [decodeFormula]
    simp only [List.length_map, List.length_range, Nat.add_eq_zero_iff, one_ne_zero, and_false,
       ↓reduceIte, Nat.add_sub_cancel]
    rcases htag : (Nat.unpair m).1 with _ | _ | _ | _ | _ | k
    · simp only [↓reduceIte]
      cases hd : Encodable.decode (α := K) (Nat.unpair m).2 <;>
        simp [encode_eq_encodeFormula, encodeFormula]
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      by_cases hp : (Nat.unpair m).2 = 0 <;> simp [hp, encode_eq_encodeFormula, encodeFormula]
    · simp only [Nat.reduceEqDiff, ↓reduceIte, hget hu₂]
      cases hd : decodeFormula (K := K) (Nat.unpair m).2 <;>
        simp [encode_eq_encodeFormula, encodeFormula]
    · simp only [Nat.reduceEqDiff, ↓reduceIte, hget hv₁, hget hv₂]
      cases hd₁ : decodeFormula (K := K) (Nat.unpair (Nat.unpair m).2).1 with
      | none => simp
      | some _ =>
        cases hd₂ : decodeFormula (K := K) (Nat.unpair (Nat.unpair m).2).2 with
        | none => simp [hd₂]
        | some _ => simp [hd₂, encode_eq_encodeFormula, encodeFormula]
    · simp only [Nat.reduceEqDiff, ↓reduceIte, hget hu₂]
      cases hd : decodeFormula (K := K) (Nat.unpair m).2 <;>
        simp [encode_eq_encodeFormula, encodeFormula]
    · have hk2 : k + 5 ≠ 2 := by omega
      have hk3 : k + 5 ≠ 3 := by omega
      have hk4 : k + 5 ≠ 4 := by omega
      simp [hk2, hk3, hk4]

/-- `Formula K` is `Primcodable` whenever `K` is `Primcodable`. -/
instance instPrimcodable {K : Type u} [Primcodable K] : Primcodable (Formula K) where
  prim := by
    let F : Unit → ℕ → ℕ := fun _ n ↦ Encodable.encode (decodeFormula (K := K) n)
    have hg : Primrec₂ (fun (_ : Unit) (T : List ℕ) ↦ some (encDecodeStep K T)) :=
      Primrec.option_some.comp₂ ((primrec_encDecodeStep K).comp Primrec.snd).to₂
    have hF : Primrec₂ F :=
      Primrec.nat_strong_rec F hg fun _ n ↦ congrArg some (encDecodeStep_range n)
    exact Primrec.nat_iff.mp (hF.comp (Primrec.const ()) Primrec.id)

/-! ### Syntactic Destructors and Primitive-Recursive Formula Operations -/

/-- Syntactic destructor extracting `p` from `.var p`. -/
def unVar? {K : Type u} : Formula K → Option K
  | .var p => some p
  | _ => none

@[simp] theorem unVar?_var {K : Type u} (p : K) : (var p).unVar? = some p := by rfl
@[simp] theorem unVar?_top {K : Type u} : (top : Formula K).unVar? = none := by rfl
@[simp] theorem unVar?_neg {K : Type u} (φ : Formula K) : φ.neg.unVar? = none := by rfl
@[simp] theorem unVar?_imp {K : Type u} (φ ψ : Formula K) : (φ.imp ψ).unVar? = none := by rfl
@[simp] theorem unVar?_box {K : Type u} (φ : Formula K) : φ.box.unVar? = none := by rfl

/-- Syntactic destructor extracting `ψ` from `.neg ψ`. -/
def unNeg? {K : Type u} : Formula K → Option (Formula K)
  | .neg ψ => some ψ
  | _ => none

@[simp] theorem unNeg?_var {K : Type u} (p : K) : (var p).unNeg? = none := by rfl
@[simp] theorem unNeg?_top {K : Type u} : (top : Formula K).unNeg? = none := by rfl
@[simp] theorem unNeg?_neg {K : Type u} (φ : Formula K) : φ.neg.unNeg? = some φ := by rfl
@[simp] theorem unNeg?_imp {K : Type u} (φ ψ : Formula K) : (φ.imp ψ).unNeg? = none := by rfl
@[simp] theorem unNeg?_box {K : Type u} (φ : Formula K) : φ.box.unNeg? = none := by rfl

/-- Syntactic destructor extracting `(ψ, χ)` from `.imp ψ χ`. -/
def unImp? {K : Type u} : Formula K → Option (Formula K × Formula K)
  | .imp ψ χ => some (ψ, χ)
  | _ => none

@[simp] theorem unImp?_var {K : Type u} (p : K) : (var p).unImp? = none := by rfl
@[simp] theorem unImp?_top {K : Type u} : (top : Formula K).unImp? = none := by rfl
@[simp] theorem unImp?_neg {K : Type u} (φ : Formula K) : φ.neg.unImp? = none := by rfl
@[simp] theorem unImp?_imp {K : Type u} (φ ψ : Formula K) :
    (φ.imp ψ).unImp? = some (φ, ψ) := by rfl
@[simp] theorem unImp?_box {K : Type u} (φ : Formula K) : φ.box.unImp? = none := by rfl

/-- Syntactic destructor extracting `ψ` from `.box ψ`. -/
def unBox? {K : Type u} : Formula K → Option (Formula K)
  | .box ψ => some ψ
  | _ => none

@[simp] theorem unBox?_var {K : Type u} (p : K) : (var p).unBox? = none := by rfl
@[simp] theorem unBox?_top {K : Type u} : (top : Formula K).unBox? = none := by rfl
@[simp] theorem unBox?_neg {K : Type u} (φ : Formula K) : φ.neg.unBox? = none := by rfl
@[simp] theorem unBox?_imp {K : Type u} (φ ψ : Formula K) : (φ.imp ψ).unBox? = none := by rfl
@[simp] theorem unBox?_box {K : Type u} (φ : Formula K) : φ.box.unBox? = some φ := by rfl

/-- Syntactic destructor extracting `(ψ, χ)` from `ψ.and χ = .neg (.imp ψ (.neg χ))`. -/
def unAnd? {K : Type u} (φ : Formula K) : Option (Formula K × Formula K) :=
  (φ.unNeg?).bind fun η ↦ (η.unImp?).bind fun p ↦ (p.2.unNeg?).map (p.1, ·)

theorem unAnd?_eq_some_iff {K : Type u} {φ α β : Formula K} :
    φ.unAnd? = some (α, β) ↔ φ = α.and β := by
  cases φ with
  | var _ | top | imp _ _ | box _ => simp [unAnd?, and_def]
  | neg η =>
    cases η with
    | var _ | top | neg _ | box _ => simp [unAnd?, and_def]
    | imp ψ ξ => cases ξ <;> simp [unAnd?, and_def]

/-- Immediate strict subformulas of a modal formula, used for primitive-recursive structural
recursion via `Primrec.nat_omega_rec`. -/
def children {K : Type u} : Formula K → List (Formula K)
  | .var _ => []
  | .top => []
  | .neg ψ => [ψ]
  | .imp ψ χ => [ψ, χ]
  | .box ψ => [ψ]

@[simp] theorem children_var {K : Type u} (p : K) : (var p).children = [] := by rfl
@[simp] theorem children_top {K : Type u} : (top : Formula K).children = [] := by rfl
@[simp] theorem children_neg {K : Type u} (φ : Formula K) : φ.neg.children = [φ] := by rfl
@[simp] theorem children_imp {K : Type u} (φ ψ : Formula K) :
    (φ.imp ψ).children = [φ, ψ] := by rfl
@[simp] theorem children_box {K : Type u} (φ : Formula K) : φ.box.children = [φ] := by rfl

section PrimrecOps

variable {K : Type u} [Primcodable K]

theorem primrec_var : Primrec (Formula.var : K → Formula K) :=
  Primrec.encode_iff.mp <|
    Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.const 0) Primrec.encode)

theorem primrec_neg : Primrec (Formula.neg : Formula K → Formula K) :=
  Primrec.encode_iff.mp <|
    Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.const 2) Primrec.encode)

theorem primrec_imp : Primrec₂ (Formula.imp : Formula K → Formula K → Formula K) :=
  Primrec₂.encode_iff.mp <|
    Primrec.succ.comp₂ <|
      Primrec₂.natPair.comp₂ (Primrec₂.const 3)
        (Primrec₂.natPair.comp₂ (Primrec.encode.comp Primrec.fst).to₂
          (Primrec.encode.comp Primrec.snd).to₂)

theorem primrec_box : Primrec (Formula.box : Formula K → Formula K) :=
  Primrec.encode_iff.mp <|
    Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.const 4) Primrec.encode)

theorem primrec_and : Primrec₂ (Formula.and : Formula K → Formula K → Formula K) :=
  (primrec_neg.comp₂ <|
    primrec_imp.comp₂ Primrec₂.left (primrec_neg.comp Primrec.snd).to₂).of_eq fun a b ↦
      (and_def a b).symm

theorem primrec_unVar? : Primrec (unVar? : Formula K → Option K) := by
  have hu := Primrec.unpair.comp (Primrec.pred.comp (Primrec.encode (α := Formula K)))
  have hf : Primrec (fun φ : Formula K ↦
      if (Nat.unpair (Encodable.encode φ - 1)).1 = 0 then
        Encodable.decode (α := K) (Nat.unpair (Encodable.encode φ - 1)).2
      else none) :=
    Primrec.ite (Primrec.eq.comp (Primrec.fst.comp hu) (Primrec.const 0))
      (Primrec.decode.comp (Primrec.snd.comp hu)) (Primrec.const none)
  refine hf.of_eq fun φ ↦ ?_
  cases φ <;> simp [encode_eq_encodeFormula, encodeFormula]

theorem primrec_unNeg? : Primrec (unNeg? : Formula K → Option (Formula K)) := by
  have hu := Primrec.unpair.comp (Primrec.pred.comp (Primrec.encode (α := Formula K)))
  have hf : Primrec (fun φ : Formula K ↦
      if (Nat.unpair (Encodable.encode φ - 1)).1 = 2 then
        Encodable.decode (α := Formula K) (Nat.unpair (Encodable.encode φ - 1)).2
      else none) :=
    Primrec.ite (Primrec.eq.comp (Primrec.fst.comp hu) (Primrec.const 2))
      (Primrec.decode.comp (Primrec.snd.comp hu)) (Primrec.const none)
  refine hf.of_eq fun φ ↦ ?_
  cases φ <;> simp [encode_eq_encodeFormula, decode_eq_decodeFormula, encodeFormula]

theorem primrec_unImp? : Primrec (unImp? : Formula K → Option (Formula K × Formula K)) := by
  have hu := Primrec.unpair.comp (Primrec.pred.comp (Primrec.encode (α := Formula K)))
  have hv := Primrec.unpair.comp (Primrec.snd.comp hu)
  have hd₁ : Primrec (fun φ : Formula K ↦
      Encodable.decode (α := Formula K) (Nat.unpair (Nat.unpair (Encodable.encode φ - 1)).2).1) :=
    Primrec.decode.comp (Primrec.fst.comp hv)
  have hd₂ : Primrec (fun φ : Formula K ↦
      Encodable.decode (α := Formula K) (Nat.unpair (Nat.unpair (Encodable.encode φ - 1)).2).2) :=
    Primrec.decode.comp (Primrec.snd.comp hv)
  have hpair : Primrec (fun φ : Formula K ↦
      (Encodable.decode (α := Formula K)
        (Nat.unpair (Nat.unpair (Encodable.encode φ - 1)).2).1).bind fun ψ ↦
        (Encodable.decode (α := Formula K)
          (Nat.unpair (Nat.unpair (Encodable.encode φ - 1)).2).2).map (ψ, ·)) :=
    Primrec.option_bind hd₁ <|
      (Primrec.option_map (hd₂.comp Primrec.fst)
        (Primrec₂.pair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂
  have hf := Primrec.ite (Primrec.eq.comp (Primrec.fst.comp hu) (Primrec.const 3))
    hpair (Primrec.const none)
  refine hf.of_eq fun φ ↦ ?_
  cases φ <;> simp [encode_eq_encodeFormula, decode_eq_decodeFormula, encodeFormula]

theorem primrec_unBox? : Primrec (unBox? : Formula K → Option (Formula K)) := by
  have hu := Primrec.unpair.comp (Primrec.pred.comp (Primrec.encode (α := Formula K)))
  have hf : Primrec (fun φ : Formula K ↦
      if (Nat.unpair (Encodable.encode φ - 1)).1 = 4 then
        Encodable.decode (α := Formula K) (Nat.unpair (Encodable.encode φ - 1)).2
      else none) :=
    Primrec.ite (Primrec.eq.comp (Primrec.fst.comp hu) (Primrec.const 4))
      (Primrec.decode.comp (Primrec.snd.comp hu)) (Primrec.const none)
  refine hf.of_eq fun φ ↦ ?_
  cases φ <;> simp [encode_eq_encodeFormula, decode_eq_decodeFormula, encodeFormula]

theorem primrec_unAnd? : Primrec (unAnd? : Formula K → Option (Formula K × Formula K)) := by
  have hinner : Primrec (fun η : Formula K ↦
      (η.unImp?).bind fun p ↦ (p.2.unNeg?).map (p.1, ·)) :=
    Primrec.option_bind primrec_unImp? <|
      (Primrec.option_map (primrec_unNeg?.comp (Primrec.snd.comp Primrec.snd))
        (Primrec₂.pair.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
          Primrec.snd).to₂).to₂
  exact Primrec.option_bind primrec_unNeg? (hinner.comp Primrec.snd).to₂

theorem primrec_negSim : Primrec (Formula.negSim : Formula K → Formula K) :=
  (Primrec.option_getD.comp primrec_unNeg? primrec_neg).of_eq fun φ ↦ by
    cases φ <;> simp

theorem encode_lt_of_mem_children {φ ψ : Formula K} (h : ψ ∈ φ.children) :
    Encodable.encode ψ < Encodable.encode φ := by
  cases φ with
  | var _ | top => simp at h
  | neg α =>
    simp only [children_neg, List.mem_singleton] at h; subst h
    exact Nat.lt_succ_of_le (Nat.right_le_pair 2 _)
  | box α =>
    simp only [children_box, List.mem_singleton] at h; subst h
    exact Nat.lt_succ_of_le (Nat.right_le_pair 4 _)
  | imp α β =>
    simp only [children_imp, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact Nat.lt_succ_of_le ((Nat.left_le_pair _ _).trans (Nat.right_le_pair 3 _))
    · exact Nat.lt_succ_of_le ((Nat.right_le_pair _ _).trans (Nat.right_le_pair 3 _))

theorem primrec_children : Primrec (children : Formula K → List (Formula K)) := by
  have himpL : Primrec (fun φ : Formula K ↦ (φ.unImp?.map fun p ↦ [p.1, p.2]).getD []) :=
    Primrec.option_getD.comp
      (Primrec.option_map primrec_unImp?
        (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd) (Primrec.const []))).to₂)
      (Primrec.const [])
  have hf := Primrec.list_append.comp
    (Primrec.list_append.comp (Primrec.optionToList.comp primrec_unNeg?) himpL)
    (Primrec.optionToList.comp primrec_unBox?)
  refine hf.of_eq fun φ ↦ ?_
  cases φ <;> rfl

theorem primrec_subList : Primrec (Formula.subList : Formula K → List (Formula K)) := by
  let g : Formula K → List (List (Formula K)) → Option (List (Formula K)) :=
    fun φ ls ↦ some <|
      if φ.unImp?.isSome then φ :: (ls.getD 0 [] ++ ls.getD 1 [])
      else if φ.unNeg?.isSome || φ.unBox?.isSome then φ :: ls.getD 0 []
      else [φ]
  have hg : Primrec₂ g := by
    have h0 : Primrec (fun p : Formula K × List (List (Formula K)) ↦ p.2.getD 0 []) :=
      (Primrec.list_getD []).comp Primrec.snd (Primrec.const 0)
    have h1 : Primrec (fun p : Formula K × List (List (Formula K)) ↦ p.2.getD 1 []) :=
      (Primrec.list_getD []).comp Primrec.snd (Primrec.const 1)
    have hisImp : Primrec (fun p : Formula K × List (List (Formula K)) ↦ p.1.unImp?.isSome) :=
      Primrec.option_isSome.comp (primrec_unImp?.comp Primrec.fst)
    have hisUnary : Primrec (fun p : Formula K × List (List (Formula K)) ↦
        p.1.unNeg?.isSome || p.1.unBox?.isSome) :=
      Primrec.or.comp (Primrec.option_isSome.comp (primrec_unNeg?.comp Primrec.fst))
        (Primrec.option_isSome.comp (primrec_unBox?.comp Primrec.fst))
    exact (Primrec.option_some.comp <|
      Primrec.ite (Primrec.eq.comp hisImp (Primrec.const true))
        (Primrec.list_cons.comp Primrec.fst (Primrec.list_append.comp h0 h1))
        (Primrec.ite (Primrec.eq.comp hisUnary (Primrec.const true))
          (Primrec.list_cons.comp Primrec.fst h0)
          (Primrec.list_cons.comp Primrec.fst (Primrec.const [])))).to₂
  refine Primrec.nat_omega_rec' Formula.subList Primrec.encode primrec_children hg
    (fun _ _ h ↦ encode_lt_of_mem_children h) fun φ ↦ ?_
  cases φ <;> simp [g]

end PrimrecOps

/-! ### List Presentations of $\mathsf{Sub}^\Box(\varphi)$ and $\mathsf{Sub}^*(\varphi)$ -/

/-- List presentation of $\mathsf{Sub}^\Box(\varphi)$ (without requiring `DecidableEq K`). -/
def subBoxList {K : Type u} (φ : Formula K) : List (Formula K) :=
  φ.subList ++ φ.subList.map Formula.box ++ [.top, Formula.top.box]

lemma subBoxList_def {K : Type u} (φ : Formula K) :
    φ.subBoxList = φ.subList ++ φ.subList.map Formula.box ++ [.top, Formula.top.box] := by rfl

@[simp]
theorem mem_subBoxList_iff {K : Type u} {φ ψ : Formula K} :
    ψ ∈ φ.subBoxList ↔ ψ ∈ φ.subBoxSet := by
  simp only [subBoxList_def, subBoxSet_def, List.mem_append, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false, mem_subSet_iff, Set.mem_union, Set.mem_image,
    Set.mem_insert_iff, Set.mem_singleton_iff]

/-- List presentation of $\mathsf{Sub}^*(\varphi)$ (without requiring `DecidableEq K`). -/
def subStarList {K : Type u} (φ : Formula K) : List (Formula K) :=
  φ.subBoxList ++ φ.subBoxList.map Formula.negSim

lemma subStarList_def {K : Type u} (φ : Formula K) :
    φ.subStarList = φ.subBoxList ++ φ.subBoxList.map Formula.negSim := by rfl

@[simp]
theorem mem_subStarList_iff {K : Type u} {φ ψ : Formula K} :
    ψ ∈ φ.subStarList ↔ ψ ∈ φ.subStarSet := by
  simp [subStarList_def, subStarSet_def]

theorem primrec_subBoxList {K : Type u} [Primcodable K] :
    Primrec (subBoxList : Formula K → List (Formula K)) :=
  Primrec.list_append.comp
    (Primrec.list_append.comp primrec_subList
      (Primrec.list_map primrec_subList (primrec_box.comp Primrec.snd).to₂))
    (Primrec.const [.top, Formula.top.box])

theorem primrec_subStarList {K : Type u} [Primcodable K] :
    Primrec (subStarList : Formula K → List (Formula K)) :=
  Primrec.list_append.comp primrec_subBoxList
    (Primrec.list_map primrec_subBoxList (primrec_negSim.comp Primrec.snd).to₂)

end Formula

/-! ### Primitive-Recursive Finite Powerset Enumeration on Lists -/

/-- Enumeration of all sublists of `L`, representing all candidate subsets of `{x | x ∈ L}`. -/
def powersetList {α : Type u} : List α → List (List α)
  | [] => [[]]
  | a :: tl =>
    let ps := powersetList tl
    ps ++ ps.map (a :: ·)

lemma powersetList_nil {α : Type u} : powersetList ([] : List α) = [[]] := by rfl
lemma powersetList_cons {α : Type u} (a : α) (tl : List α) :
    powersetList (a :: tl) = powersetList tl ++ (powersetList tl).map (a :: ·) := by rfl

theorem filter_mem_powersetList {α : Type u} (p : α → Bool) (L : List α) :
    L.filter p ∈ powersetList L := by
  induction L with
  | nil => simp [powersetList_nil]
  | cons a tl ih =>
    rw [powersetList_cons, List.filter_cons]
    cases p a
    · exact List.mem_append_left _ ih
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨tl.filter p, ih, rfl⟩)

theorem subset_of_mem_powersetList {α : Type u} {L Δ : List α} (h : Δ ∈ powersetList L) :
    ∀ x ∈ Δ, x ∈ L := by
  induction L generalizing Δ with
  | nil =>
    simp only [powersetList_nil, List.mem_singleton] at h
    subst h; simp
  | cons a tl ih =>
    rw [powersetList_cons, List.mem_append, List.mem_map] at h
    rcases h with htl | ⟨Δ', hΔ', rfl⟩
    · exact fun x hx ↦ List.mem_cons_of_mem a (ih htl x hx)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (ih hΔ' x hmem)

theorem exists_mem_powersetList_of_subset {α : Type u} {L : List α} {S : Set α}
    (hS : S ⊆ {x | x ∈ L}) :
    ∃ Δ ∈ powersetList L, {x | x ∈ Δ} = S := by
  classical
  refine ⟨L.filter (fun x ↦ decide (x ∈ S)), filter_mem_powersetList _ L, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h ↦ h.2, fun hx ↦ ⟨hS hx, hx⟩⟩

theorem primrec_powersetList {α : Type u} [Primcodable α] :
    Primrec (powersetList : List α → List (List α)) := by
  have hstep : Primrec₂ (fun (_ : List α) (p : α × List (List α)) ↦
      p.2 ++ p.2.map (p.1 :: ·)) :=
    (Primrec.list_append.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.list_map (Primrec.snd.comp Primrec.snd)
        (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
          Primrec.snd).to₂)).to₂
  refine (Primrec.list_foldr Primrec.id (Primrec.const [[]]) hstep).of_eq fun L ↦ ?_
  induction L with
  | nil => rfl
  | cons a tl ih => simp [powersetList_cons, ← ih]

end Papers.arxiv_2610_01433
