module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ádám Kurucz, Péter Bereczky, Dániel
   Horpácsi, "Dependently Typed Model Composition for Matching Logic", arXiv:2609.34892v1,
   https://arxiv.org/abs/2609.34892, DOI: https://doi.org/10.4204/EPTCS.452.13 (EPTCS 452, 2026,
   pp. 191-216). Original paper copyright (c) 2026 Á. Kurucz, P. Bereczky & D. Horpácsi, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.PNat.Basic
public import Papers.arxiv_2609_34892.ModelExtension
public import Papers.arxiv_2609_34892.ModelGluing

/-!
# Worked Arithmetic Composition Examples, Counterexamples, and Gluing-Based Extension

This module instantiates the dependently typed signature-combining, syntax-lifting, model-gluing,
and theory-merging framework on the multi-sorted arithmetic signatures, models, and $\mu$-logic
theories of the worked example under standard Lean axioms. In addition to establishing constituent
and glued theory satisfaction, explicit semantic evaluation formulas, and axiom deduplication under
lifting, it formalizes standing-assumption-compliant counterexamples and repairs for pattern
unlifting, shared-symbol model gluing, and overlap-agreement in model extension, and demonstrates
the reduction of model and theory extension to model gluing.

## Main declarations

* `Papers.arxiv_2609_34892.ExSort₁`, `ExSymb₁`, `exSig₁`, `ExSort₂`, `ExSymb₂`, `exSig₂`,
  `infinite_string`, `exSig₁_infinite_vars`, `exSig₂_infinite_vars`, `exModel₁`, `exModel₂`,
  `isEmpty_exModel_bool_equiv`: constituent signatures with infinite `String` variable supplies and
  standard versus C-style boolean arithmetic models over `ℕ`, `Bool`, and `ℕ+`.
* `Papers.arxiv_2609_34892.ExUnitedSort`, `ExUnitedSymb`, `exCombinable`: signature combinability
  witness uniting `nat` and `pos` into `num` and uniting `plus` and `add` while keeping `bool` and
  `cBool` separate.
* `Papers.arxiv_2609_34892.exAx₁Mult`, `exAx₁Even`, `exTheory₁`, `exAx₂Mult`, `exAx₂EvenThrice`,
  `exTheory₂`, `eval_exAx₁Mult`, `eval_exAx₁Even`, `eval_exAx₂Mult`, `eval_exAx₂EvenThrice`,
  `exModel₁_satisfies_exTheory₁`, `exModel₂_satisfies_exTheory₂`,
  `exAx₁Mult_lift_eq_exAx₂Mult_lift`, `combineT_exTheory_eq`: constituent matching $\mu$-logic
  theories, explicit set-theoretic evaluations, constituent satisfaction proofs, lifting
  deduplication of the positive-multiples axioms, and the 3-axiom merged theory characterization.
* `Papers.arxiv_2609_34892.exGluedThriceVar`, `ex_unlift_thrice_eq_none`,
  `ex_unlift_thrice_counterexample`: concrete shared-sort application pattern `thrice · ⟨fevar "x"⟩`
  over `combine exCombinable` whose argument unlifts to `exSig₁` and whose return sort lies in the
  image of `sigLeLeft exCombinable`, yet whose head symbol has no preimage in `exSig₁.Symb`.
* `Papers.arxiv_2609_34892.natEquivPNat`, `natEquivPNat_not_intertwining_plus_add`,
  `no_equiv_intertwines_plus_add`, `isEmpty_gluable_exModel₁_exModel₂_over_exCombinable`,
  `exNoIdempotentAdd`, `exAppendixFModel`, `exAppendixFModel_not_satisfies_noIdempotentAdd`:
  impossibility of intertwining `(ℕ, +)` and `(ℕ+, +)` along `natEquivPNat` or any bijection
  `ℕ ≃ ℕ+`, and failure of general theory-satisfaction preservation when gluing `(ℕ, +)` and
  `(ℕ+, +)` into `(ℕ, +)`.
* `Papers.arxiv_2609_34892.exists_extendable_isEmpty_sigLe_right`: concrete witness on
  non-degenerate signatures showing `Extendable` without `CompatibleExtendable` overlap agreement
  need not admit `SigLe sig₂ (extendSig G)`.
* `Papers.arxiv_2609_34892.pnatShiftedAdd`, `exModel₂Shifted`, `exGluable`,
  `exModel₂Shifted_satisfies_exTheory₂`, `exGluedModel_satisfies_exCombinedTheory`,
  `exCombinableSeparatePlusAdd`, `exGluableSeparatePlusAdd`,
  `exGluedModelSeparatePlusAdd_satisfies_exCombinedTheory`,
  `exExtByGluing_satisfies_combinedTheory`: repaired non-disjoint model gluings via shifted addition
  on `ℕ+` and via distinct addition symbols, together with gluing-based model and theory extension.

## Source correspondence

* Section 3.5 (`main.tex:1094–1246`) — Worked example signatures $\Sigma_1$, $\Sigma_2$, models
  $M_1$, $M_2$, combinability witness $C_\Sigma$, constituent theories $\Gamma_1$, $\Gamma_2$,
  semantic evaluations, merged theory $\mathrm{glueT}(\Gamma_1, \Gamma_2)$, axiom deduplication,
  and mixed glued patterns.
* Appendix F (`main.tex:1248–1363`) — Detailed semantic evaluation and satisfaction diagram for
  $\Sigma_1$, $\Sigma_2$, and $\mathrm{glue}(\Sigma_1, \Sigma_2)$.
* Appendix C (`main.tex:871–924`) and Section 3.3–3.5 ($G_M$, `main.tex:931–1174`) — Concrete
  counterexamples and repaired instantiations on $\Sigma_1$, $\Sigma_2$, $M_1$, and $M_2$.
* Appendix G (`main.tex:1370–1421`) — Gluing-based reduction of signature, model, and theory
  extension to disjoint-sort-extended auxiliary models and `combineM_satisfies_combineT`, plus
  counterexample to `Extendable` without overlap agreement.

## Formalization Notes

* On `H₁ = sigLeLeft exCombinable`, the pattern `exGluedThriceVar` (`thrice · ⟨fevar "x"⟩`) in
  `combine exCombinable` has return sort `num = H₁.sortPartial.toFun .nat` and its sole argument
  unlifts to `some (.fevar "x")`, yet `thrice` has no preimage in `exSig₁.Symb`
  (`unlift H₁ exGluedThriceVar = none`), confirming that `unlift` must check symbol preimages in
  addition to recursively unlifting argument lists (see `README.md#formalization-notes`).
* Standard addition `(ℕ, +)` in `exModel₁` and `(ℕ+, +)` in `exModel₂` do not commute under
  `n ↦ n + 1` (`natEquivPNat`) or under any bijection `ℕ ≃ ℕ+`, because `0 + 0 = 0` in `ℕ` is
  idempotent whereas `a + b > a` for all `a, b : ℕ+`. Consequently, the candidate glued model
  `exAppendixFModel` dispatching `num ↦ ℕ` and `plus ↦ (+)` does not preserve satisfaction of the
  `exModel₂`-valid closed pattern `exNoIdempotentAdd`. Shifting `add` on `ℕ+` to `a + b - 1`
  (`exModel₂Shifted`) or keeping `plus` and `add` separate (`exGluableSeparatePlusAdd`) yields a
  faithful `Gluable` witness satisfying `combineM_satisfies_combineT` (see
  `README.md#formalization-notes`).
* Without the overlap-agreement fields of `CompatibleExtendable`, `Extendable` alone need not
  admit `SigLe sig₂ (extendSig G)` (`exists_extendable_isEmpty_sigLe_right`; see
  `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2609_34892

/-! ### 1. Constituent Arithmetic Signatures and Models -/

/-- Sort enumeration `nat | bool` for the first constituent arithmetic signature `exSig₁`. -/
inductive ExSort₁ : Type
  /-- Natural-number sort. -/
  | nat
  /-- Standard boolean sort. -/
  | bool
  deriving DecidableEq

/-- Symbol enumeration `isEven | twice | plus` for `exSig₁`. -/
inductive ExSymb₁ : Type
  /-- Parity predicate symbol `[nat] → bool`. -/
  | isEven
  /-- Doubling operation symbol `[nat] → nat`. -/
  | twice
  /-- Addition operation symbol `[nat, nat] → nat`. -/
  | plus
  deriving DecidableEq

/-- First constituent signature with sorts `nat` and `bool`, `String` element and set variables,
and symbols `isEven : [nat] → bool`, `twice : [nat] → nat`, and `plus : [nat, nat] → nat`. -/
@[expose] def exSig₁ : Signature.{0} where
  Sorts := ExSort₁
  EV _ := String
  SV _ := String
  Symb := ExSymb₁
  params
    | .isEven => [.nat]
    | .twice => [.nat]
    | .plus => [.nat, .nat]
  ret
    | .isEven => .bool
    | .twice => .nat
    | .plus => .nat

/-- Sort enumeration `pos | bool` for the second constituent arithmetic signature `exSig₂`. -/
inductive ExSort₂ : Type
  /-- Positive-integer sort. -/
  | pos
  /-- C-style integer boolean sort. -/
  | bool
  deriving DecidableEq

/-- Symbol enumeration `isEven | thrice | add` for `exSig₂`. -/
inductive ExSymb₂ : Type
  /-- C-style parity predicate symbol `[pos] → bool`. -/
  | isEven
  /-- Tripling operation symbol `[pos] → pos`. -/
  | thrice
  /-- Addition operation symbol `[pos, pos] → pos`. -/
  | add
  deriving DecidableEq

/-- Second constituent signature with sorts `pos` and `bool`, `String` element and set variables,
and symbols `isEven : [pos] → bool`, `thrice : [pos] → pos`, and `add : [pos, pos] → pos`. -/
@[expose] def exSig₂ : Signature.{0} where
  Sorts := ExSort₂
  EV _ := String
  SV _ := String
  Symb := ExSymb₂
  params
    | .isEven => [.pos]
    | .thrice => [.pos]
    | .add => [.pos, .pos]
  ret
    | .isEven => .bool
    | .thrice => .pos
    | .add => .pos

/-- The type `String` is infinite, witnessed by the injective family `n ↦ String.ofList` of
length-`n` lists of `'a'`. -/
theorem infinite_string : Infinite String :=
  Infinite.of_injective (fun n : ℕ ↦ String.ofList (List.replicate n 'a')) fun m n h ↦ by
    have hlen := congrArg List.length (congrArg String.toList h)
    simpa [String.toList_ofList] using hlen

/-- Every sort of `exSig₁` has infinite element-variable and set-variable supplies. -/
theorem exSig₁_infinite_vars (s : exSig₁.Sorts) :
    Infinite (exSig₁.EV s) ∧ Infinite (exSig₁.SV s) :=
  ⟨infinite_string, infinite_string⟩

/-- Every sort of `exSig₂` has infinite element-variable and set-variable supplies. -/
theorem exSig₂_infinite_vars (s : exSig₂.Sorts) :
    Infinite (exSig₂.EV s) ∧ Infinite (exSig₂.SV s) :=
  ⟨infinite_string, infinite_string⟩

/-- First constituent model `exModel₁ : Model exSig₁` with standard carriers `ℕ` and `Bool`,
interpreting `isEven` via `Even`, `twice` as `{2 * n}`, and `plus` as `{n + m}`. -/
@[expose] def exModel₁ : Model exSig₁ where
  carrier
    | .nat => ℕ
    | .bool => Bool
  inh
    | .nat => (0 : ℕ)
    | .bool => true
  app
    | .isEven, .hcons n .hnil => if Even n then {true} else {false}
    | .twice, .hcons n .hnil => {2 * n}
    | .plus, .hcons n (.hcons m .hnil) => {n + m}

/-- Second constituent model `exModel₂ : Model exSig₂` with positive-integer carrier `ℕ+` for `pos`
and C-style integer boolean carrier `ℕ` for `bool`, interpreting `isEven` as `{1}` / `{0}`,
`thrice` as `{3 * n}`, and `add` as `{n + m}` on `ℕ+`. -/
@[expose] def exModel₂ : Model exSig₂ where
  carrier
    | .pos => ℕ+
    | .bool => ℕ
  inh
    | .pos => (1 : ℕ+)
    | .bool => (0 : ℕ)
  app
    | .isEven, .hcons n .hnil => if Even (n : ℕ) then {(1 : ℕ)} else {(0 : ℕ)}
    | .thrice, .hcons n .hnil => {(3 : ℕ+) * n}
    | .add, .hcons n (.hcons m .hnil) => {n + m}

/-- The boolean carriers `Bool` of `exModel₁` and `ℕ` of `exModel₂` are not in bijection, forcing
`bool` from `exSig₁` and `bool` from `exSig₂` to remain distinct sorts when gluing models. -/
theorem isEmpty_exModel_bool_equiv :
    IsEmpty (exModel₁.carrier .bool ≃ exModel₂.carrier .bool) := by
  refine ⟨fun e ↦ ?_⟩
  have h01 : e.symm (0 : ℕ) ≠ e.symm (1 : ℕ) := fun h ↦ by cases e.symm.injective h
  have h02 : e.symm (0 : ℕ) ≠ e.symm (2 : ℕ) := fun h ↦ by cases e.symm.injective h
  have h12 : e.symm (1 : ℕ) ≠ e.symm (2 : ℕ) := fun h ↦ by cases e.symm.injective h
  cases hb0 : e.symm (0 : ℕ) <;> cases hb1 : e.symm (1 : ℕ) <;> cases hb2 : e.symm (2 : ℕ)
  all_goals first | exact h01 (hb0.trans hb1.symm) | exact h02 (hb0.trans hb2.symm) |
    exact h12 (hb1.trans hb2.symm)

/-! ### 2. Signature Gluing Witness `exCombinable` -/

/-- Unified sort enumeration `num | bool | cBool` for gluing `exSig₁` and `exSig₂`, merging `nat`
and `pos` into `num` while separating standard `bool` from C-style `cBool`. -/
inductive ExUnitedSort : Type
  /-- Shared numeric sort uniting `nat` and `pos`. -/
  | num
  /-- Standard boolean sort from `exSig₁`. -/
  | bool
  /-- C-style boolean sort from `exSig₂`. -/
  | cBool
  deriving DecidableEq

/-- Unified symbol enumeration `isEven | cIsEven | twice | thrice | plus` for gluing `exSig₁` and
`exSig₂`, merging `plus` and `add` into `plus`. -/
inductive ExUnitedSymb : Type
  /-- Standard parity predicate `[num] → bool` from `exSig₁`. -/
  | isEven
  /-- C-style parity predicate `[num] → cBool` from `exSig₂`. -/
  | cIsEven
  /-- Doubling operation `[num] → num` from `exSig₁`. -/
  | twice
  /-- Tripling operation `[num] → num` from `exSig₂`. -/
  | thrice
  /-- Shared addition operation `[num, num] → num` uniting `plus` and `add`. -/
  | plus
  deriving DecidableEq

/-- Partial isomorphism embedding `ExSort₁` into `ExUnitedSort` (`nat ↦ num`, `bool ↦ bool`). -/
@[expose] def exSubSorts₁ : PartialIso ExSort₁ ExUnitedSort where
  toFun
    | .nat => .num
    | .bool => .bool
  invFun
    | .num => some .nat
    | .bool => some .bool
    | .cBool => none
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro (_ | _ | _) (_ | _) h <;> cases h <;> rfl

/-- Partial isomorphism embedding `ExSort₂` into `ExUnitedSort` (`pos ↦ num`, `bool ↦ cBool`). -/
@[expose] def exSubSorts₂ : PartialIso ExSort₂ ExUnitedSort where
  toFun
    | .pos => .num
    | .bool => .cBool
  invFun
    | .num => some .pos
    | .bool => none
    | .cBool => some .bool
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro (_ | _ | _) (_ | _) h <;> cases h <;> rfl

/-- Partial isomorphism embedding `ExSymb₁` into `ExUnitedSymb`
(`isEven ↦ isEven`, `twice ↦ twice`, `plus ↦ plus`). -/
@[expose] def exSubSymb₁ : PartialIso ExSymb₁ ExUnitedSymb where
  toFun
    | .isEven => .isEven
    | .twice => .twice
    | .plus => .plus
  invFun
    | .isEven => some .isEven
    | .twice => some .twice
    | .plus => some .plus
    | .cIsEven => none
    | .thrice => none
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _ | _ | _) (_ | _ | _) h <;> cases h <;> rfl

/-- Partial isomorphism embedding `ExSymb₂` into `ExUnitedSymb`
(`isEven ↦ cIsEven`, `thrice ↦ thrice`, `add ↦ plus`). -/
@[expose] def exSubSymb₂ : PartialIso ExSymb₂ ExUnitedSymb where
  toFun
    | .isEven => .cIsEven
    | .thrice => .thrice
    | .add => .plus
  invFun
    | .cIsEven => some .isEven
    | .thrice => some .thrice
    | .plus => some .add
    | .isEven => none
    | .twice => none
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _ | _ | _) (_ | _ | _) h <;> cases h <;> rfl

/-- Signature combinability witness uniting `nat` with `pos` and `plus` with `add` while keeping the
two boolean sorts and their parity predicates distinct. -/
@[expose] def exCombinable : Combinable exSig₁ exSig₂ where
  UnitedSorts := ExUnitedSort
  subSorts₁ := exSubSorts₁
  subSorts₂ := exSubSorts₂
  noJunkSorts
    | .num => Or.inl ⟨.nat, rfl⟩
    | .bool => Or.inl ⟨.bool, rfl⟩
    | .cBool => Or.inr ⟨.bool, rfl⟩
  evAgree _ _ _ _ _ := Equiv.refl String
  svAgree _ _ _ _ _ := Equiv.refl String
  UnitedSymb := ExUnitedSymb
  subSymb₁ := exSubSymb₁
  subSymb₂ := exSubSymb₂
  noJunkSymb
    | .isEven => Or.inl ⟨.isEven, rfl⟩
    | .cIsEven => Or.inr ⟨.isEven, rfl⟩
    | .twice => Or.inl ⟨.twice, rfl⟩
    | .thrice => Or.inr ⟨.thrice, rfl⟩
    | .plus => Or.inl ⟨.plus, rfl⟩
  argsAgree := by
    rintro (_ | _ | _ | _ | _) (_ | _ | _) (_ | _ | _) h₁ h₂
    all_goals dsimp [exSubSymb₁, exSubSymb₂] at h₁ h₂
    all_goals cases h₁
    all_goals cases h₂
    rfl
  retAgree := by
    rintro (_ | _ | _ | _ | _) (_ | _ | _) (_ | _ | _) h₁ h₂
    all_goals dsimp [exSubSymb₁, exSubSymb₂] at h₁ h₂
    all_goals cases h₁
    all_goals cases h₂
    rfl

/-- Every sort of `combine exCombinable` has infinite element-variable and set-variable supplies. -/
theorem combine_exCombinable_infinite_vars (s : (combine exCombinable).Sorts) :
    Infinite ((combine exCombinable).EV s) ∧ Infinite ((combine exCombinable).SV s) := by
  rcases s with _ | _ | _ <;> exact ⟨infinite_string, infinite_string⟩

/-! ### 3. Constituent Theories, Semantic Evaluation Formulas, Satisfaction, and Lifting -/

/-- Closed pattern $\exists_{\mathrm{nat}}.\, \mu.\, \mathrm{bevar}\, 0 \lor
\mathrm{plus}(\mathrm{bevar}\, 0, \mathrm{bsvar}\, 0)$ of sort `nat` in `exSig₁`, denoting the union
over `x : ℕ` of the positive multiples of `x`. -/
@[expose] def exAx₁Mult : Pattern exSig₁ [] [] .nat :=
  Pattern.exists_ (sig := exSig₁) ExSort₁.nat
    (Pattern.mu
      (Pattern.or (.bevar .inEq)
        (Pattern.mkApp (sig := exSig₁) .plus
          (.hcons (.bevar .inEq) (.hcons (.bsvar .inEq) .hnil)))))

/-- Closed pattern $\exists_{\mathrm{nat}}.\, \mathrm{isEven}(\mathrm{bevar}\, 0)$ of sort `bool`
in `exSig₁`. -/
@[expose] def exAx₁Even : Pattern exSig₁ [] [] .bool :=
  Pattern.exists_ (sig := exSig₁) ExSort₁.nat
    (Pattern.mkApp (sig := exSig₁) .isEven (.hcons (.bevar .inEq) .hnil))

/-- First constituent theory $\Gamma_1$ over `exSig₁`, consisting of `exAx₁Mult` and `exAx₁Even`. -/
@[expose] def exTheory₁ : Theory exSig₁ :=
  {⟨.nat, exAx₁Mult⟩, ⟨.bool, exAx₁Even⟩}

/-- Closed pattern $\exists_{\mathrm{pos}}.\, \mu.\, \mathrm{bevar}\, 0 \lor
\mathrm{add}(\mathrm{bevar}\, 0, \mathrm{bsvar}\, 0)$ of sort `pos` in `exSig₂`, denoting the union
over `x : ℕ+` of the positive multiples of `x`. -/
@[expose] def exAx₂Mult : Pattern exSig₂ [] [] .pos :=
  Pattern.exists_ (sig := exSig₂) ExSort₂.pos
    (Pattern.mu
      (Pattern.or (.bevar .inEq)
        (Pattern.mkApp (sig := exSig₂) .add
          (.hcons (.bevar .inEq) (.hcons (.bsvar .inEq) .hnil)))))

/-- Closed pattern $\mathrm{isEven}(x) \to \mathrm{isEven}(\mathrm{thrice}(x))$ of sort `bool` in
`exSig₂` (with free element variable `"x"` of sort `pos`). -/
@[expose] def exAx₂EvenThrice : Pattern exSig₂ [] [] .bool :=
  let xPat : Pattern exSig₂ [] [] .pos := .fevar "x"
  Pattern.imp
    (Pattern.mkApp (sig := exSig₂) .isEven (.hcons xPat .hnil))
    (Pattern.mkApp (sig := exSig₂) .isEven
      (.hcons (Pattern.mkApp (sig := exSig₂) .thrice (.hcons xPat .hnil)) .hnil))

/-- Second constituent theory $\Gamma_2$ over `exSig₂`, consisting of `exAx₂Mult` and
`exAx₂EvenThrice`. -/
@[expose] def exTheory₂ : Theory exSig₂ :=
  {⟨.pos, exAx₂Mult⟩, ⟨.bool, exAx₂EvenThrice⟩}

/-- Explicit semantic evaluation of `exAx₁Mult` in `exModel₁` as
$\bigcup_{x \in \mathbb{N}} \mathrm{lfp}(\lambda Y.\, \{x\} \cup \{x + y \mid y \in Y\})$. -/
theorem eval_exAx₁Mult (ρ : Valuation exSig₁ exModel₁) :
    eval exModel₁ ρ exAx₁Mult =
      ⋃ x : ℕ, lfpSet (fun Y : Set ℕ ↦ {x} ∪ { x + y | y ∈ Y }) := by
  change (⋃ x : ℕ, lfpSet fun Y : Set ℕ ↦
      (({x}ᶜ ∩ (exModel₁.appExt .plus (.hcons {x} (.hcons Y .hnil)))ᶜ)ᶜ)) = _
  refine Set.iUnion_congr fun x ↦ ?_
  congr 1
  funext Y
  ext z
  constructor
  · intro h
    by_cases hzx : z = x
    · exact Or.inl hzx
    · refine Or.inr ?_
      have happ : z ∈ exModel₁.appExt .plus (.hcons {x} (.hcons Y .hnil)) :=
        by_contra fun hn ↦ h ⟨hzx, hn⟩
      rcases (mem_appExt_iff (M := exModel₁) (σ := .plus)).mp happ with ⟨as, has, hz⟩
      match as, has, hz with
      | .hcons (a : ℕ) (.hcons (y : ℕ) .hnil), ⟨ha, hy, _⟩, hz =>
        have hax : a = x := ha
        subst hax
        exact ⟨y, hy, hz.symm⟩
  · rintro (rfl | ⟨y, hy, rfl⟩) ⟨hzx, hnot⟩
    · exact hzx rfl
    · exact hnot ((mem_appExt_iff (M := exModel₁) (σ := .plus)).mpr
        ⟨.hcons x (.hcons y .hnil), And.intro rfl (And.intro hy trivial), rfl⟩)

/-- The least fixpoint $\mathrm{lfp}(\lambda Y.\, \{x\} \cup \{x + y \mid y \in Y\})$ on `ℕ` equals
the set $\{(k + 1) \cdot x \mid k \in \mathbb{N}\}$ of positive multiples of `x`. -/
theorem lfp_exAx₁Mult_eq (x : ℕ) :
    lfpSet (fun Y : Set ℕ ↦ {x} ∪ { x + y | y ∈ Y }) = { (k + 1) * x | k : ℕ } := by
  refine Set.Subset.antisymm (lfpSet_subset_of_prefixpoint ?_) ?_
  · rintro z (hz | ⟨y, ⟨k, rfl⟩, rfl⟩)
    · rw [Set.mem_singleton_iff.mp hz]
      exact ⟨0, by simp⟩
    · refine ⟨k + 1, ?_⟩
      rw [Nat.succ_mul, Nat.add_comm]
  · refine subset_lfpSet_of_forall_prefixpoint fun A hA z hz ↦ ?_
    rcases hz with ⟨k, rfl⟩
    induction k with
    | zero =>
      simpa using hA (Or.inl rfl)
    | succ k ih =>
      have hstep : x + (k + 1) * x ∈ A := hA (Or.inr ⟨(k + 1) * x, ih, rfl⟩)
      rwa [Nat.add_comm, ← Nat.succ_mul] at hstep

/-- Explicit semantic evaluation of `exAx₁Even` in `exModel₁` as
$\bigcup_{x \in \mathbb{N}} (\text{if } \mathrm{Even}\, x \text{ then } \{\mathrm{true}\}
\text{ else } \{\mathrm{false}\})$. -/
theorem eval_exAx₁Even (ρ : Valuation exSig₁ exModel₁) :
    eval exModel₁ ρ exAx₁Even =
      ⋃ x : ℕ, (if Even x then ({true} : Set Bool) else {false}) := by
  change (⋃ x : ℕ, exModel₁.appExt .isEven (.hcons {x} .hnil)) = _
  refine Set.iUnion_congr fun x ↦ ?_
  exact appExt_singleton exModel₁ .isEven (.hcons x .hnil)

/-- Explicit semantic evaluation of `exAx₂Mult` in `exModel₂` as
$\bigcup_{x \in \mathbb{N}_+} \mathrm{lfp}(\lambda Y.\, \{x\} \cup \{x + y \mid y \in Y\})$. -/
theorem eval_exAx₂Mult (ρ : Valuation exSig₂ exModel₂) :
    eval exModel₂ ρ exAx₂Mult =
      ⋃ x : ℕ+, lfpSet (fun Y : Set ℕ+ ↦ {x} ∪ { x + y | y ∈ Y }) := by
  change (⋃ x : ℕ+, lfpSet fun Y : Set ℕ+ ↦
      (({x}ᶜ ∩ (exModel₂.appExt .add (.hcons {x} (.hcons Y .hnil)))ᶜ)ᶜ)) = _
  refine Set.iUnion_congr fun x ↦ ?_
  congr 1
  funext Y
  ext z
  constructor
  · intro h
    by_cases hzx : z = x
    · exact Or.inl hzx
    · refine Or.inr ?_
      have happ : z ∈ exModel₂.appExt .add (.hcons {x} (.hcons Y .hnil)) :=
        by_contra fun hn ↦ h ⟨hzx, hn⟩
      rcases (mem_appExt_iff (M := exModel₂) (σ := .add)).mp happ with ⟨as, has, hz⟩
      match as, has, hz with
      | .hcons (a : ℕ+) (.hcons (y : ℕ+) .hnil), ⟨ha, hy, _⟩, hz =>
        have hax : a = x := ha
        subst hax
        exact ⟨y, hy, hz.symm⟩
  · rintro (rfl | ⟨y, hy, rfl⟩) ⟨hzx, hnot⟩
    · exact hzx rfl
    · exact hnot ((mem_appExt_iff (M := exModel₂) (σ := .add)).mpr
        ⟨.hcons x (.hcons y .hnil), And.intro rfl (And.intro hy trivial), rfl⟩)

/-- The least fixpoint $\mathrm{lfp}(\lambda Y.\, \{x\} \cup \{x + y \mid y \in Y\})$ on `ℕ+` equals
the set $\{k \cdot x \mid k \in \mathbb{N}_+\}$ of positive multiples of `x`. -/
theorem lfp_exAx₂Mult_eq (x : ℕ+) :
    lfpSet (fun Y : Set ℕ+ ↦ {x} ∪ { x + y | y ∈ Y }) = { k * x | k : ℕ+ } := by
  refine Set.Subset.antisymm (lfpSet_subset_of_prefixpoint ?_) ?_
  · rintro z (hz | ⟨y, ⟨k, rfl⟩, rfl⟩)
    · rw [Set.mem_singleton_iff.mp hz]
      exact ⟨1, one_mul x⟩
    · refine ⟨k + 1, ?_⟩
      apply Subtype.ext
      change ((k : ℕ) + 1) * (x : ℕ) = (x : ℕ) + (k : ℕ) * (x : ℕ)
      rw [Nat.succ_mul, Nat.add_comm]
  · refine subset_lfpSet_of_forall_prefixpoint fun A hA z hz ↦ ?_
    rcases hz with ⟨k, rfl⟩
    induction k using PNat.recOn with
    | one =>
      simpa using hA (Or.inl rfl)
    | succ k ih =>
      have hstep : x + k * x ∈ A := hA (Or.inr ⟨k * x, ih, rfl⟩)
      have heq : (k + 1) * x = x + k * x := by
        apply Subtype.ext
        change ((k : ℕ) + 1) * (x : ℕ) = (x : ℕ) + (k : ℕ) * (x : ℕ)
        rw [Nat.succ_mul, Nat.add_comm]
      rwa [heq]

/-- Explicit semantic evaluation of `exAx₂EvenThrice` in `exModel₂` under valuation `ρ`, matching
$(\mathbb{N} \setminus \mathrm{isEven}(n)) \cup \mathrm{isEven}(3 \cdot n)$ for
`n = ρ.evarVal .pos "x"`. -/
theorem eval_exAx₂EvenThrice (ρ : Valuation exSig₂ exModel₂) :
    let n : ℕ+ := ρ.evarVal .pos "x"
    eval exModel₂ ρ exAx₂EvenThrice =
      (Set.univ \ (if Even (n : ℕ) then ({(1 : ℕ)} : Set ℕ) else {(0 : ℕ)})) ∪
        (if Even (3 * (n : ℕ)) then {(1 : ℕ)} else {(0 : ℕ)}) := by
  intro n
  have h₁ : exModel₂.appExt .isEven (.hcons ({n} : Set ℕ+) .hnil) =
      if Even (n : ℕ) then {(1 : ℕ)} else {(0 : ℕ)} :=
    appExt_singleton exModel₂ .isEven (.hcons n .hnil)
  have h₂ : exModel₂.appExt .thrice (.hcons ({n} : Set ℕ+) .hnil) = {(3 : ℕ+) * n} :=
    appExt_singleton exModel₂ .thrice (.hcons n .hnil)
  have h₃ : exModel₂.appExt .isEven (.hcons ({(3 : ℕ+) * n} : Set ℕ+) .hnil) =
      if Even (3 * (n : ℕ)) then {(1 : ℕ)} else {(0 : ℕ)} :=
    appExt_singleton exModel₂ .isEven (.hcons ((3 : ℕ+) * n) .hnil)
  have h₂₃ : exModel₂.appExt .isEven
      (.hcons (exModel₂.appExt .thrice (.hcons ({n} : Set ℕ+) .hnil)) .hnil) =
      if Even (3 * (n : ℕ)) then {(1 : ℕ)} else {(0 : ℕ)} :=
    (congrArg (fun T ↦ exModel₂.appExt .isEven (.hcons T .hnil)) h₂).trans h₃
  have himp (A B : Set ℕ) : (Aᶜᶜ ∩ Bᶜ)ᶜ = (Set.univ \ A) ∪ B := by
    ext k
    simp [or_iff_not_imp_left]
  exact (congrArg compl (congrArg₂ (· ∩ ·)
    (congrArg compl (congrArg compl h₁)) (congrArg compl h₂₃))).trans (himp _ _)

private theorem even_three_mul_iff (m : ℕ) : Even (3 * m) ↔ Even m := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k - m, by omega⟩
  · rintro ⟨k, rfl⟩
    exact ⟨3 * k, by omega⟩

private theorem ite_even_three_mul {α : Type*} (m : ℕ) (t e : α) :
    (if Even (3 * m) then t else e) = (if Even m then t else e) :=
  if_ctx_congr (even_three_mul_iff m) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Model `exModel₁` satisfies the first constituent theory `exTheory₁` (`0` covers `{0}` via
`(0 + 1) * 0 = 0`, `1` covers positive naturals via `(k + 1) * 1`, and `0, 1` cover
`{true, false}`). -/
theorem exModel₁_satisfies_exTheory₁ : SatisfiesTheory exModel₁ exTheory₁ := by
  rintro p (rfl | rfl)
  · intro ρ
    rw [eval_exAx₁Mult]
    ext (n : ℕ)
    refine ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_iUnion.mpr ?_⟩
    cases n with
    | zero =>
      refine ⟨0, ?_⟩
      rw [lfp_exAx₁Mult_eq]
      exact ⟨0, by simp⟩
    | succ m =>
      refine ⟨1, ?_⟩
      rw [lfp_exAx₁Mult_eq]
      exact ⟨m, by simp⟩
  · intro ρ
    rw [eval_exAx₁Even]
    ext (b : Bool)
    refine ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_iUnion.mpr ?_⟩
    cases b with
    | false =>
      exact ⟨1, by simp⟩
    | true =>
      exact ⟨0, by simp⟩

/-- Model `exModel₂` satisfies the second constituent theory `exTheory₂` (`1 : ℕ+` generates all
positive integers as multiples `c * 1`, and `3 * n` has the same parity as `n`). -/
theorem exModel₂_satisfies_exTheory₂ : SatisfiesTheory exModel₂ exTheory₂ := by
  rintro p (rfl | rfl)
  · intro ρ
    rw [eval_exAx₂Mult]
    ext (c : ℕ+)
    refine ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_iUnion.mpr ⟨1, ?_⟩⟩
    rw [lfp_exAx₂Mult_eq]
    exact ⟨c, mul_one c⟩
  · intro ρ
    rw [eval_exAx₂EvenThrice]
    let n : ℕ+ := ρ.evarVal .pos "x"
    ext (k : ℕ)
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    by_cases hk : k ∈ (if Even (n : ℕ) then ({(1 : ℕ)} : Set ℕ) else {(0 : ℕ)})
    · refine Or.inr ?_
      change k ∈ (if Even (3 * (n : ℕ)) then ({(1 : ℕ)} : Set ℕ) else {(0 : ℕ)})
      rwa [ite_even_three_mul]
    · exact Or.inl ⟨trivial, hk⟩

/-- Lifted positive-multiples axiom $\exists_{\mathrm{num}}.\, \mu.\, \mathrm{bevar}\, 0 \lor
\mathrm{plus}(\mathrm{bevar}\, 0, \mathrm{bsvar}\, 0)$ of sort `num` in `combine exCombinable`. -/
@[expose] def exGluedAxMult : Pattern (combine exCombinable) [] [] .num :=
  Pattern.exists_ (sig := combine exCombinable) ExUnitedSort.num
    (Pattern.mu
      (Pattern.or (.bevar .inEq)
        (Pattern.mkApp (sig := combine exCombinable) .plus
          (.hcons (.bevar .inEq) (.hcons (.bsvar .inEq) .hnil)))))

/-- Lifted boolean-coverage axiom $\exists_{\mathrm{num}}.\, \mathrm{isEven}(\mathrm{bevar}\, 0)$
of sort `bool` in `combine exCombinable`. -/
@[expose] def exGluedAxEven : Pattern (combine exCombinable) [] [] .bool :=
  Pattern.exists_ (sig := combine exCombinable) ExUnitedSort.num
    (Pattern.mkApp (sig := combine exCombinable) .isEven (.hcons (.bevar .inEq) .hnil))

/-- Lifted C-style parity-preservation axiom $\mathrm{cIsEven}(x) \to
\mathrm{cIsEven}(\mathrm{thrice}(x))$ of sort `cBool` in `combine exCombinable`. -/
@[expose] def exGluedAxCEvenThrice : Pattern (combine exCombinable) [] [] .cBool :=
  let xPat : Pattern (combine exCombinable) [] [] .num := .fevar ("x" : String)
  Pattern.imp
    (Pattern.mkApp (sig := combine exCombinable) .cIsEven (.hcons xPat .hnil))
    (Pattern.mkApp (sig := combine exCombinable) .cIsEven
      (.hcons (Pattern.mkApp (sig := combine exCombinable) .thrice (.hcons xPat .hnil)) .hnil))

/-- Lifting `⟨.nat, exAx₁Mult⟩` along `sigLeLeft exCombinable` yields `⟨.num, exGluedAxMult⟩`. -/
theorem exAx₁Mult_lift_eq :
    liftClosedPattern (sigLeLeft exCombinable) ⟨.nat, exAx₁Mult⟩ = ⟨.num, exGluedAxMult⟩ :=
  rfl

/-- Lifting `⟨.pos, exAx₂Mult⟩` along `sigLeRight exCombinable` yields the identical closed pattern
`⟨.num, exGluedAxMult⟩`. -/
theorem exAx₂Mult_lift_eq :
    liftClosedPattern (sigLeRight exCombinable) ⟨.pos, exAx₂Mult⟩ = ⟨.num, exGluedAxMult⟩ :=
  rfl

/-- Axiom deduplication under signature gluing: the positive-multiples axioms `exAx₁Mult` of
`exTheory₁` and `exAx₂Mult` of `exTheory₂` lift to the exact same closed pattern in
`combine exCombinable`. -/
theorem exAx₁Mult_lift_eq_exAx₂Mult_lift :
    liftClosedPattern (sigLeLeft exCombinable) ⟨.nat, exAx₁Mult⟩ =
      liftClosedPattern (sigLeRight exCombinable) ⟨.pos, exAx₂Mult⟩ :=
  rfl

/-- Lifting `⟨.bool, exAx₁Even⟩` along `sigLeLeft exCombinable` yields `⟨.bool, exGluedAxEven⟩`. -/
theorem exAx₁Even_lift_eq :
    liftClosedPattern (sigLeLeft exCombinable) ⟨.bool, exAx₁Even⟩ = ⟨.bool, exGluedAxEven⟩ :=
  rfl

/-- Lifting `⟨.bool, exAx₂EvenThrice⟩` along `sigLeRight exCombinable` renames `isEven` to `cIsEven`
and `bool` to `cBool`, yielding `⟨.cBool, exGluedAxCEvenThrice⟩`. -/
theorem exAx₂EvenThrice_lift_eq :
    liftClosedPattern (sigLeRight exCombinable) ⟨.bool, exAx₂EvenThrice⟩ =
      ⟨.cBool, exGluedAxCEvenThrice⟩ :=
  rfl

/-- Merging `exTheory₁` and `exTheory₂` over `exCombinable` deduplicates the two positive-multiples
axioms into the 3-element theory `{exGluedAxMult, exGluedAxEven, exGluedAxCEvenThrice}`. -/
theorem combineT_exTheory_eq :
    combineT exCombinable exTheory₁ exTheory₂ =
      {⟨.num, exGluedAxMult⟩, ⟨.bool, exGluedAxEven⟩, ⟨.cBool, exGluedAxCEvenThrice⟩} := by
  ext p
  simp only [combineT_def, exTheory₁, exTheory₂, Set.image_pair, exAx₁Mult_lift_eq,
    exAx₁Even_lift_eq, exAx₂Mult_lift_eq, exAx₂EvenThrice_lift_eq, Set.mem_union,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-! ### 4. Standing-Assumption-Compliant Counterexamples -/

/-- Application pattern $\mathrm{thrice}(\mathrm{fevar}\, \text{"x"})$ in `combine exCombinable`,
whose return sort `num` equals `(sigLeLeft exCombinable).sortPartial.toFun .nat`. -/
@[expose] def exGluedThriceVar :
    Pattern (combine exCombinable) [] [] ((sigLeLeft exCombinable).sortPartial.toFun .nat) :=
  Pattern.mkApp (sig := combine exCombinable) .thrice
    (.hcons (.fevar ("x" : String)) .hnil)

/-- The sole argument `fevar "x"` of `exGluedThriceVar` unlifts along `sigLeLeft exCombinable` to
`some (.fevar "x")`. -/
theorem ex_unlift_fevar_eq_some :
    unlift (sigLeLeft exCombinable) (ex := []) (mu := []) (s := .nat)
      (.fevar ("x" : String)) = some (.fevar "x") :=
  rfl

/-- The symbol `thrice` of `combine exCombinable` has no preimage in `exSig₁.Symb` along
`sigLeLeft exCombinable`. -/
theorem ex_thrice_invFun_eq_none :
    (sigLeLeft exCombinable).symbPartial.invFun .thrice = none ∧
      ∀ σ₁ : exSig₁.Symb, (sigLeLeft exCombinable).symbPartial.toFun σ₁ ≠ .thrice := by
  refine ⟨rfl, ?_⟩
  rintro (_ | _ | _) h <;> cases h

/-- Unlifting `exGluedThriceVar` along `sigLeLeft exCombinable` returns `none`. -/
theorem ex_unlift_thrice_eq_none :
    unlift (sigLeLeft exCombinable) (ex := []) (mu := []) (s := .nat) exGluedThriceVar = none :=
  rfl

/-- Complete worked-example witness for pattern unlifting: on `H₁ = sigLeLeft exCombinable`,
`exGluedThriceVar` has lifted return sort `H₁.sortPartial.toFun .nat` and its argument unlifts to
`some (.fevar "x")`, yet `thrice` has no preimage in `exSig₁.Symb`, so `unlift H₁` returns `none`
and no `exSig₁`-pattern lifts to `exGluedThriceVar`. -/
theorem ex_unlift_thrice_counterexample :
    let H₁ := sigLeLeft exCombinable
    unlift H₁ (ex := []) (mu := []) (s := .nat) (.fevar ("x" : String)) = some (.fevar "x") ∧
      H₁.symbPartial.invFun .thrice = none ∧
      (∀ σ₁ : exSig₁.Symb, H₁.symbPartial.toFun σ₁ ≠ .thrice) ∧
      unlift H₁ (ex := []) (mu := []) (s := .nat) exGluedThriceVar = none ∧
      ¬ ∃ φ₁ : Pattern exSig₁ [] [] .nat, lift H₁ φ₁ = exGluedThriceVar := by
  refine ⟨ex_unlift_fevar_eq_some, ex_thrice_invFun_eq_none.1, ex_thrice_invFun_eq_none.2,
    ex_unlift_thrice_eq_none, ?_⟩
  rintro ⟨φ₁, hφ₁⟩
  have hunl := unlift_lift (sigLeLeft exCombinable) φ₁
  rw [hφ₁, ex_unlift_thrice_eq_none] at hunl
  cases hunl

/-- Successor-predecessor carrier equivalence `ℕ ≃ ℕ+` (`n ↦ n + 1`, `k ↦ k - 1`) between
`exModel₁.carrier .nat` and `exModel₂.carrier .pos`. -/
@[expose] def natEquivPNat : ℕ ≃ ℕ+ where
  toFun n := ⟨n + 1, Nat.succ_pos n⟩
  invFun k := k.val - 1
  left_inv _ := by rfl
  right_inv k := Subtype.ext (Nat.sub_add_cancel k.prop)

/-- Underlying natural-number value of `natEquivPNat n`. -/
@[simp, grind =] theorem natEquivPNat_apply_coe (n : ℕ) : (natEquivPNat n : ℕ) = n + 1 := by rfl

/-- Inverse evaluation of `natEquivPNat` on `k : ℕ+`. -/
@[simp, grind =] theorem natEquivPNat_symm_apply (k : ℕ+) : natEquivPNat.symm k = k.val - 1 := by
  rfl

/-- Under `natEquivPNat` (`n ↦ n + 1`), `exModel₁.app .plus` and `exModel₂.app .add` do not commute
at `(0, 0)`: `natEquivPNat '' {0 + 0} = {1}` whereas `{1 + 1} = {2}` in `ℕ+`. -/
theorem natEquivPNat_not_intertwining_plus_add :
    natEquivPNat '' exModel₁.app .plus (.hcons (0 : ℕ) (.hcons (0 : ℕ) .hnil)) ≠
      exModel₂.app .add (.hcons (natEquivPNat 0) (.hcons (natEquivPNat 0) .hnil)) := by
  intro h
  change ⇑natEquivPNat '' ({0} : Set ℕ) = {natEquivPNat 0 + natEquivPNat 0} at h
  have hmem : natEquivPNat 0 ∈ ({natEquivPNat 0 + natEquivPNat 0} : Set ℕ+) := by
    rw [← h]
    exact ⟨0, rfl, rfl⟩
  have hval : (1 : ℕ) = 2 := congrArg Subtype.val (Set.mem_singleton_iff.mp hmem)
  omega

/-- No bijection `e : ℕ ≃ ℕ+` can intertwine `exModel₁.app .plus` (`n + m` on `ℕ`) with
`exModel₂.app .add` (`a + b` on `ℕ+`), because `0 + 0 = 0` in `ℕ` would force `e 0 = e 0 + e 0` in
`ℕ+`, contradicting `0 < (e 0 : ℕ)`. -/
theorem no_equiv_intertwines_plus_add :
    ¬ ∃ e : ℕ ≃ ℕ+, ∀ n m : ℕ,
      e '' exModel₁.app .plus (.hcons n (.hcons m .hnil)) =
        exModel₂.app .add (.hcons (e n) (.hcons (e m) .hnil)) := by
  rintro ⟨e, he⟩
  have h00 := he 0 0
  change ⇑e '' ({0} : Set ℕ) = {e 0 + e 0} at h00
  have hmem : e 0 ∈ ({e 0 + e 0} : Set ℕ+) := by
    rw [← h00]
    exact ⟨0, rfl, rfl⟩
  have hval : (e 0 : ℕ) = (e 0 : ℕ) + (e 0 : ℕ) :=
    congrArg Subtype.val (Set.mem_singleton_iff.mp hmem)
  have hpos : 0 < (e 0 : ℕ) := (e 0).prop
  omega

/-- For all `n, m : ℕ` and `a, b : ℕ+`, the singleton return subsets `exModel₁.app .plus ⟨n, m⟩`
and `exModel₂.app .add ⟨a, b⟩` are in bijection as untyped 1-element sets despite failing
carrier-equivariant agreement. -/
theorem exModel_plus_add_subset_equiv (n m : ℕ) (a b : ℕ+) :
    Nonempty (↥(exModel₁.app .plus (.hcons n (.hcons m .hnil))) ≃
      ↥(exModel₂.app .add (.hcons a (.hcons b .hnil)))) :=
  ⟨{ toFun := fun _ ↦ ⟨a + b, rfl⟩
     invFun := fun _ ↦ ⟨n + m, rfl⟩
     left_inv := fun ⟨_, hx⟩ ↦ Subtype.ext hx.symm
     right_inv := fun ⟨_, hy⟩ ↦ Subtype.ext hy.symm }⟩

/-- There is no `Gluable exSig₁ exSig₂ exModel₁ exModel₂` witness whose underlying signature
combinability witness is `exCombinable` (uniting `plus` on `ℕ` with `add` on `ℕ+`). -/
theorem isEmpty_gluable_exModel₁_exModel₂_over_exCombinable :
    IsEmpty { G : Gluable exSig₁ exSig₂ exModel₁ exModel₂ // G.combinable = exCombinable } := by
  refine ⟨fun ⟨G, hG⟩ ↦ no_equiv_intertwines_plus_add ?_⟩
  rcases G with ⟨comb, cAgree, aAgree⟩
  dsimp at hG
  subst hG
  exact ⟨cAgree .num .nat .pos rfl rfl, fun n m ↦
    aAgree .plus .plus .add rfl rfl (.hcons n (.hcons m .hnil))⟩

/-- Closed `exSig₂`-pattern
$\lnot \exists_{\mathrm{pos}}.\, \bigl(\mathrm{bevar}\, 0 \land \mathrm{add}\bigl(\mu.\,
(\mathrm{bevar}\, 0 \lor \mathrm{add}(\mathrm{bevar}\, 0, \mathrm{bsvar}\, 0)),\, \mu.\,
(\mathrm{bevar}\, 0 \lor \mathrm{add}(\mathrm{bevar}\, 0, \mathrm{bsvar}\, 0))\bigr)\bigr)$
expressing that no element `c` is the sum of two elements in the positive-multiples fixpoint of
`c`. -/
@[expose] def exNoIdempotentAdd : Pattern exSig₂ [] [] .pos :=
  let multSub : Pattern exSig₂ [.pos] [] .pos :=
    .mu
      (Pattern.or (.bevar .inEq)
        (Pattern.mkApp (sig := exSig₂) .add
          (.hcons (.bevar .inEq) (.hcons (.bsvar .inEq) .hnil))))
  Pattern.not
    (Pattern.exists_ (sig := exSig₂) ExSort₂.pos
      (Pattern.and (.bevar .inEq)
        (Pattern.mkApp (sig := exSig₂) .add (.hcons multSub (.hcons multSub .hnil)))))

/-- Candidate composite model over `combine exCombinable` displayed in the detailed example diagram,
interpreting `num` as `ℕ`, `bool` as `Bool`, `cBool` as `ℕ`, `plus` as `{n + m}`, `twice` as
`{2 * n}`, `isEven` as `{true}` / `{false}`, `thrice` as `{3 * n}`, and `cIsEven` as `{1}` /
`{0}`. -/
@[expose] def exAppendixFModel : Model (combine exCombinable) where
  carrier
    | .num => ℕ
    | .bool => Bool
    | .cBool => ℕ
  inh
    | .num => (0 : ℕ)
    | .bool => true
    | .cBool => (0 : ℕ)
  app
    | .isEven, .hcons (n : ℕ) .hnil => if Even n then {true} else {false}
    | .cIsEven, .hcons (n : ℕ) .hnil => if Even n then {(1 : ℕ)} else {(0 : ℕ)}
    | .twice, .hcons (n : ℕ) .hnil => {2 * n}
    | .thrice, .hcons (n : ℕ) .hnil => {3 * n}
    | .plus, .hcons (n : ℕ) (.hcons (m : ℕ) .hnil) => {n + m}

/-- The candidate model `exAppendixFModel` validates the specific 3-axiom merged theory
`combineT exCombinable exTheory₁ exTheory₂` displayed in the detailed example diagram. -/
theorem exAppendixFModel_satisfies_exCombinedTheory :
    SatisfiesTheory exAppendixFModel (combineT exCombinable exTheory₁ exTheory₂) := by
  rw [combineT_exTheory_eq]
  rintro p (rfl | rfl | rfl)
  · refine (satisfiesPattern_iff_mem (M := exAppendixFModel) (φ := exGluedAxMult)).mpr ?_
    intro _ (n : ℕ)
    cases n with
    | zero =>
      refine Set.mem_iUnion.mpr ⟨(0 : ℕ), ?_⟩
      exact mem_lfpSet_iff.mpr fun A hA ↦ hA fun ⟨h0, _⟩ ↦ h0 rfl
    | succ m =>
      refine Set.mem_iUnion.mpr ⟨(1 : ℕ), ?_⟩
      have hsub : { (k + 1) * 1 | k : ℕ } ⊆
          lfpSet (fun Y : Set ℕ ↦ (({(1 : ℕ)}ᶜ ∩
            (exAppendixFModel.appExt .plus (.hcons {(1 : ℕ)} (.hcons Y .hnil)))ᶜ)ᶜ)) := by
        refine subset_lfpSet_of_forall_prefixpoint fun A hA z hz ↦ ?_
        rcases hz with ⟨k, rfl⟩
        induction k with
        | zero =>
          exact hA fun ⟨h1, _⟩ ↦ h1 (by simp)
        | succ k ih =>
          refine hA fun ⟨_, hplus⟩ ↦ hplus ?_
          refine (mem_appExt_iff (M := exAppendixFModel) (σ := .plus)).mpr ?_
          refine ⟨.hcons (1 : ℕ) (.hcons ((k + 1) * 1) .hnil), ?_, ?_⟩
          · exact And.intro rfl (And.intro ih trivial)
          · change (k + 1 + 1) * 1 = 1 + (k + 1) * 1
            omega
      exact hsub ⟨m, by simp⟩
  · refine (satisfiesPattern_iff_mem (M := exAppendixFModel) (φ := exGluedAxEven)).mpr ?_
    intro _ (b : Bool)
    cases b with
    | false =>
      refine Set.mem_iUnion.mpr ⟨(1 : ℕ), ?_⟩
      refine (mem_appExt_iff (M := exAppendixFModel) (σ := .isEven)).mpr
        ⟨.hcons (1 : ℕ) .hnil, And.intro (Set.mem_singleton (1 : ℕ)) trivial, ?_⟩
      change false ∈ (if Even 1 then ({true} : Set Bool) else {false})
      simp
    | true =>
      refine Set.mem_iUnion.mpr ⟨(0 : ℕ), ?_⟩
      refine (mem_appExt_iff (M := exAppendixFModel) (σ := .isEven)).mpr
        ⟨.hcons (0 : ℕ) .hnil, And.intro (Set.mem_singleton (0 : ℕ)) trivial, ?_⟩
      change true ∈ (if Even 0 then ({true} : Set Bool) else {false})
      simp
  · refine (satisfiesPattern_iff_mem (M := exAppendixFModel) (φ := exGluedAxCEvenThrice)).mpr ?_
    intro ρ (k : ℕ) ⟨hk₁, hnot₂⟩
    let n : ℕ := ρ.evarVal .num "x"
    rcases (mem_appExt_iff (M := exAppendixFModel) (σ := .cIsEven)).mp (not_not.mp hk₁) with
      ⟨as, has, hk⟩
    match as, has, hk with
    | .hcons (m : ℕ) .hnil, ⟨hm, _⟩, hk =>
      have hmn : n = m := hm.symm
      rw [← hmn] at hk
      change k ∈ (if Even n then ({(1 : ℕ)} : Set ℕ) else {(0 : ℕ)}) at hk
      refine hnot₂ ((mem_appExt_iff (M := exAppendixFModel) (σ := .cIsEven)).mpr ?_)
      refine ⟨.hcons (3 * n) .hnil, ?_, ?_⟩
      · refine And.intro ?_ trivial
        refine (mem_appExt_iff (M := exAppendixFModel) (σ := .thrice)).mpr ?_
        refine ⟨.hcons n .hnil, ?_, rfl⟩
        exact And.intro rfl trivial
      · change k ∈ (if Even (3 * n) then ({(1 : ℕ)} : Set ℕ) else {(0 : ℕ)})
        rwa [ite_even_three_mul]

/-- Model `exModel₂` validates `{⟨.pos, exNoIdempotentAdd⟩}` because every element `u` in the
positive-multiples fixpoint of `c : ℕ+` satisfies `(c : ℕ) ≤ (u : ℕ)`, so
`(u + v : ℕ) ≥ 2 * c > c`. -/
theorem exModel₂_satisfies_noIdempotentAdd :
    SatisfiesTheory exModel₂ {⟨.pos, exNoIdempotentAdd⟩} := by
  rw [satisfiesTheory_singleton]
  refine (satisfiesPattern_iff_mem (M := exModel₂) (φ := exNoIdempotentAdd)).mpr ?_
  intro ρ (z : ℕ+) hz
  rcases Set.mem_iUnion.mp hz with ⟨c : ℕ+, hzc, hadd⟩
  have hzc_eq : z = c := hzc
  subst hzc_eq
  rcases (mem_appExt_iff (M := exModel₂) (σ := .add)).mp hadd with ⟨as, has, hsum⟩
  match as, has, hsum with
  | .hcons (u : ℕ+) (.hcons (v : ℕ+) .hnil), ⟨hu, hv, _⟩, hsum =>
    have hge : ∀ w : ℕ+,
        w ∈ lfpSet (fun Y : Set ℕ+ ↦
          (({z}ᶜ ∩ (exModel₂.appExt .add (.hcons {z} (.hcons Y .hnil)))ᶜ)ᶜ)) →
        (z : ℕ) ≤ (w : ℕ) := by
      intro w hw
      refine lfpSet_subset_of_prefixpoint (A := { w : ℕ+ | (z : ℕ) ≤ (w : ℕ) })
        (fun q hq ↦ ?_) hw
      by_cases hqz : q = z
      · rw [hqz]
        exact Nat.le_refl (z : ℕ)
      · have hq₂ : q ∈ exModel₂.appExt .add
            (.hcons {z} (.hcons { w : ℕ+ | (z : ℕ) ≤ (w : ℕ) } .hnil)) :=
          by_contra fun hn ↦ hq ⟨hqz, hn⟩
        rcases (mem_appExt_iff (M := exModel₂) (σ := .add)).mp hq₂ with ⟨bs, hbs, hqsum⟩
        match bs with
        | .hcons (a : ℕ+) (.hcons (y : ℕ+) .hnil) =>
          have ha_eq : a = z := hbs.1
          rw [ha_eq] at hqsum
          have hzy : q = z + y := hqsum
          rw [hzy]
          change (z : ℕ) ≤ (z : ℕ) + (y : ℕ)
          exact Nat.le_add_right _ _
    have hu' := hge u hu
    have hv' := hge v hv
    have hzpos : 0 < (z : ℕ) := z.prop
    have hval : (z : ℕ) = (u : ℕ) + (v : ℕ) := congrArg Subtype.val hsum
    omega

/-- Existential subpattern of `exGluedNoIdempotentAdd` over `combine exCombinable`. -/
@[expose] def exGluedIdempotentAddExists : Pattern (combine exCombinable) [] [] .num :=
  let multSub : Pattern (combine exCombinable) [.num] [] .num :=
    .mu
      (Pattern.or (.bevar .inEq)
        (Pattern.mkApp (sig := combine exCombinable) .plus
          (.hcons (.bevar .inEq) (.hcons (.bsvar .inEq) .hnil))))
  Pattern.exists_ (sig := combine exCombinable) ExUnitedSort.num
    (Pattern.and (.bevar .inEq)
      (Pattern.mkApp (sig := combine exCombinable) .plus
        (.hcons multSub (.hcons multSub .hnil))))

/-- Glued closed pattern obtained by lifting `exNoIdempotentAdd` along `sigLeRight exCombinable`. -/
@[expose] def exGluedNoIdempotentAdd : Pattern (combine exCombinable) [] [] .num :=
  exGluedIdempotentAddExists.not

private theorem exNoIdempotentAdd_lift_eq :
    liftClosedPattern (sigLeRight exCombinable) ⟨.pos, exNoIdempotentAdd⟩ =
      ⟨.num, exGluedNoIdempotentAdd⟩ :=
  rfl

/-- The candidate model `exAppendixFModel` fails to satisfy the merged theory
`combineT exCombinable ∅ {⟨.pos, exNoIdempotentAdd⟩}`, because `0 : ℕ` belongs to its own
positive-multiples fixpoint and satisfies `0 + 0 = 0`. -/
theorem not_satisfiesTheory_exAppendixFModel_noIdempotentAdd :
    ¬ SatisfiesTheory exAppendixFModel (combineT exCombinable ∅ {⟨.pos, exNoIdempotentAdd⟩}) := by
  intro hsat
  have hp : SatisfiesPattern exAppendixFModel exGluedNoIdempotentAdd := by
    have hmem : (⟨.num, exGluedNoIdempotentAdd⟩ :
        (s : (combine exCombinable).Sorts) × Pattern (combine exCombinable) [] [] s) ∈
        combineT exCombinable ∅ {⟨.pos, exNoIdempotentAdd⟩} :=
      mem_combineT_iff.mpr (Or.inr ⟨⟨.pos, exNoIdempotentAdd⟩, rfl, exNoIdempotentAdd_lift_eq⟩)
    exact hsat _ hmem
  let ρ₀ : Valuation (combine exCombinable) exAppendixFModel :=
    { evarVal := fun s _ ↦ exAppendixFModel.inh s, svarVal := fun _ _ ↦ ∅ }
  have hzero : (0 : ℕ) ∈ eval exAppendixFModel ρ₀ exGluedNoIdempotentAdd :=
    (satisfiesPattern_iff_mem.mp hp) ρ₀ (0 : ℕ)
  refine hzero (Set.mem_iUnion.mpr ⟨(0 : ℕ), rfl, ?_⟩)
  have h0lfp : (0 : ℕ) ∈ lfpSet (fun Y : Set ℕ ↦
      (({(0 : ℕ)}ᶜ ∩ (exAppendixFModel.appExt .plus (.hcons {(0 : ℕ)} (.hcons Y .hnil)))ᶜ)ᶜ)) :=
    mem_lfpSet_iff.mpr fun A hA ↦ hA fun ⟨h0, _⟩ ↦ h0 rfl
  exact (mem_appExt_iff (M := exAppendixFModel) (σ := .plus)).mpr
    ⟨.hcons (0 : ℕ) (.hcons (0 : ℕ) .hnil), And.intro h0lfp (And.intro h0lfp trivial), rfl⟩

/-- Combined satisfaction-failure witness on `exModel₁`, `exModel₂`, and `exAppendixFModel`:
`exModel₁` satisfies `∅`, `exModel₂` satisfies `{⟨.pos, exNoIdempotentAdd⟩}`, yet `exAppendixFModel`
does not satisfy `combineT exCombinable ∅ {⟨.pos, exNoIdempotentAdd⟩}`. -/
theorem exAppendixFModel_not_satisfies_noIdempotentAdd :
    SatisfiesTheory exModel₁ ∅ ∧
      SatisfiesTheory exModel₂ {⟨.pos, exNoIdempotentAdd⟩} ∧
      ¬ SatisfiesTheory exAppendixFModel (combineT exCombinable ∅ {⟨.pos, exNoIdempotentAdd⟩}) :=
  ⟨satisfiesTheory_empty exModel₁, exModel₂_satisfies_noIdempotentAdd,
    not_satisfiesTheory_exAppendixFModel_noIdempotentAdd⟩

/-- Concrete witness on non-degenerate signatures (with inhabited sorts and symbols and infinite
element and set variable supplies) showing that `Extendable` alone—without the overlap-agreement
fields of `CompatibleExtendable`—does not admit a right-hand signature embedding
`SigLe sig₂ (extendSig G)` in general. -/
theorem exists_extendable_isEmpty_sigLe_right :
    ∃ (sig₁ sig₂ : Signature.{0}) (G : Extendable sig₁ sig₂),
      (∀ s, Infinite (sig₁.EV s) ∧ Infinite (sig₁.SV s)) ∧
      (∀ s, Infinite (sig₂.EV s) ∧ Infinite (sig₂.SV s)) ∧
      Nonempty sig₁.Symb ∧ Nonempty sig₂.Symb ∧
      IsEmpty (SigLe sig₂ (extendSig G)) := by
  let sig₁ : Signature.{0} :=
    { Sorts := PUnit, EV _ := ℕ, SV _ := ℕ, Symb := PUnit,
      params _ := [PUnit.unit], ret _ := PUnit.unit }
  let sig₂ : Signature.{0} :=
    { Sorts := PUnit, EV _ := ℕ, SV _ := ℕ, Symb := PUnit,
      params _ := [], ret _ := PUnit.unit }
  let G : Extendable sig₁ sig₂ :=
    { UnitedSorts := PUnit
      subSorts₁ := PartialIso.refl PUnit
      subSorts₂ := PartialIso.refl PUnit
      evExt _ h₁ _ := False.elim (by cases h₁)
      svExt _ h₁ _ := False.elim (by cases h₁)
      UnitedSymb := PUnit
      subSymb₁ := PartialIso.refl PUnit
      subSymb₂ := PartialIso.refl PUnit
      argsExt _ h₁ _ := False.elim (by cases h₁)
      retExt _ h₁ _ := False.elim (by cases h₁) }
  refine ⟨sig₁, sig₂, G,
    fun _ ↦ ⟨inferInstance, inferInstance⟩,
    fun _ ↦ ⟨inferInstance, inferInstance⟩,
    ⟨PUnit.unit⟩, ⟨PUnit.unit⟩, ⟨fun H ↦ ?_⟩⟩
  have hpar := H.params_eq PUnit.unit
  cases hpar

/-! ### 5. Repaired Non-Disjoint Model Gluings and Gluing-Based Extension -/

/-- Shifted addition `(a, b) ↦ a + b - 1` on `ℕ+`, transporting `(ℕ, +)` across `natEquivPNat`
(`n ↦ n + 1`) so that `1 : ℕ+` is the additive identity corresponding to `0 : ℕ`. -/
@[expose] def pnatShiftedAdd (a b : ℕ+) : ℕ+ :=
  ⟨a.1 + b.1 - 1,
    Nat.sub_pos_of_lt
      (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right b.2) (Nat.add_le_add_right a.2 _))⟩

/-- Underlying natural-number value of `pnatShiftedAdd a b`. -/
@[simp, grind =] theorem pnatShiftedAdd_coe (a b : ℕ+) :
    (pnatShiftedAdd a b : ℕ) = a.1 + b.1 - 1 := by rfl

/-- `natEquivPNat` intertwines `(ℕ, +)` with `pnatShiftedAdd` on `ℕ+`. -/
theorem natEquivPNat_add (n m : ℕ) :
    natEquivPNat (n + m) = pnatShiftedAdd (natEquivPNat n) (natEquivPNat m) := by
  apply Subtype.ext
  change n + m + 1 = (n + 1) + (m + 1) - 1
  omega

/-- Repaired second constituent model `exModel₂Shifted : Model exSig₂` interpreting `add` on `ℕ+`
via `pnatShiftedAdd` (`a + b - 1`) while keeping `pos ↦ ℕ+`, `bool ↦ ℕ`, `isEven`, and `thrice`
identical to `exModel₂`. -/
@[expose] def exModel₂Shifted : Model exSig₂ where
  carrier
    | .pos => ℕ+
    | .bool => ℕ
  inh
    | .pos => (1 : ℕ+)
    | .bool => (0 : ℕ)
  app
    | .isEven, .hcons n .hnil => if Even (n : ℕ) then {(1 : ℕ)} else {(0 : ℕ)}
    | .thrice, .hcons n .hnil => {(3 : ℕ+) * n}
    | .add, .hcons a (.hcons b .hnil) => {pnatShiftedAdd a b}

/-- Non-disjoint model gluability witness `exGluable` gluing `exModel₁` and `exModel₂Shifted` over
the exact signature combinability witness `exCombinable` using `natEquivPNat` on `num`. -/
@[expose] def exGluable : Gluable exSig₁ exSig₂ exModel₁ exModel₂Shifted where
  combinable := exCombinable
  carrierAgree
    | .num, .nat, .pos, _, _ => natEquivPNat
    | .num, .bool, _, h₁, _ => by cases h₁
    | .num, .nat, .bool, _, h₂ => by cases h₂
    | .bool, _, _, _, h₂ => by cases h₂
    | .cBool, _, _, h₁, _ => by cases h₁
  appAgree := by
    rintro (_ | _ | _ | _ | _) (_ | _ | _) (_ | _ | _) h₁ h₂ xs₁
    all_goals dsimp [exCombinable, exSubSymb₁, exSubSymb₂] at h₁ h₂
    all_goals cases h₁
    all_goals cases h₂
    match xs₁ with
    | .hcons (n : ℕ) (.hcons (m : ℕ) .hnil) =>
      change ⇑natEquivPNat '' ({n + m} : Set ℕ) =
        ({pnatShiftedAdd (natEquivPNat n) (natEquivPNat m)} : Set ℕ+)
      rw [Set.image_singleton, natEquivPNat_add]

/-- The underlying signature combinability witness of `exGluable` is `exCombinable`. -/
@[simp, grind =] theorem exGluable_combinable : exGluable.combinable = exCombinable := by rfl

/-- Repaired model `exModel₂Shifted` satisfies the constituent theory `exTheory₂`. -/
theorem exModel₂Shifted_satisfies_exTheory₂ : SatisfiesTheory exModel₂Shifted exTheory₂ := by
  rintro p (rfl | rfl)
  · refine (satisfiesPattern_iff_mem (M := exModel₂Shifted) (φ := exAx₂Mult)).mpr ?_
    intro _ (c : ℕ+)
    refine Set.mem_iUnion.mpr ⟨c, ?_⟩
    exact mem_lfpSet_iff.mpr fun A hA ↦ hA fun ⟨hc, _⟩ ↦ hc rfl
  · refine (satisfiesPattern_iff_mem (M := exModel₂Shifted) (φ := exAx₂EvenThrice)).mpr ?_
    intro ρ (k : ℕ) ⟨hk₁, hnot₂⟩
    let n : ℕ+ := ρ.evarVal .pos "x"
    rcases (mem_appExt_iff (M := exModel₂Shifted) (σ := .isEven)).mp (not_not.mp hk₁) with
      ⟨as, has, hk⟩
    match as, has, hk with
    | .hcons (m : ℕ+) .hnil, ⟨hm, _⟩, hk =>
      have hmn : n = m := hm.symm
      rw [← hmn] at hk
      change k ∈ (if Even (n : ℕ) then ({(1 : ℕ)} : Set ℕ) else {(0 : ℕ)}) at hk
      refine hnot₂ ((mem_appExt_iff (M := exModel₂Shifted) (σ := .isEven)).mpr ?_)
      refine ⟨.hcons ((3 : ℕ+) * n) .hnil, And.intro ?_ trivial, ?_⟩
      · exact (mem_appExt_iff (M := exModel₂Shifted) (σ := .thrice)).mpr
          ⟨.hcons n .hnil, And.intro (Set.mem_singleton n) trivial, rfl⟩
      · change k ∈ (if Even (3 * (n : ℕ)) then ({(1 : ℕ)} : Set ℕ) else {(0 : ℕ)})
        rwa [ite_even_three_mul]

/-- End-to-end glued satisfaction over `exCombinable`: the glued model `combineM exGluable`
satisfies the merged theory `combineT exCombinable exTheory₁ exTheory₂` directly via
`combineM_satisfies_combineT`. -/
theorem exGluedModel_satisfies_exCombinedTheory :
    SatisfiesTheory (combineM exGluable) (combineT exCombinable exTheory₁ exTheory₂) :=
  combineM_satisfies_combineT exGluable exModel₁_satisfies_exTheory₁
    exModel₂Shifted_satisfies_exTheory₂

/-- Mixed-symbol closed pattern
$\exists_{\mathrm{num}}.\, \mathrm{isEven}(\mathrm{twice}(\mathrm{bevar}\, 0)) \land
\mathrm{isEven}(\mathrm{thrice}(\mathrm{bevar}\, 0))$ of sort `bool` over `combine exCombinable`,
combining `twice` from `exSig₁` with `thrice` from `exSig₂` on the shared sort `num`. -/
@[expose] def exMixedEvenTwiceThrice : Pattern (combine exCombinable) [] [] .bool :=
  Pattern.exists_ (sig := combine exCombinable) ExUnitedSort.num
    (Pattern.and
      (Pattern.mkApp (sig := combine exCombinable) .isEven
        (.hcons (Pattern.mkApp (sig := combine exCombinable) .twice
          (.hcons (.bevar .inEq) .hnil)) .hnil))
      (Pattern.mkApp (sig := combine exCombinable) .isEven
        (.hcons (Pattern.mkApp (sig := combine exCombinable) .thrice
          (.hcons (.bevar .inEq) .hnil)) .hnil)))

/-- Evaluating `exMixedEvenTwiceThrice` in `combineM exGluable` yields `{true}` (non-empty and
witnessed at `0 : ℕ`, where `twice(0) = 0` and transported `thrice(0) = 2` are both even, while
`false` is unreachable since `2 * n` is always even). -/
theorem eval_exMixedEvenTwiceThrice (ρ : Valuation (combine exCombinable) (combineM exGluable)) :
    eval (combineM exGluable) ρ exMixedEvenTwiceThrice = ({true} : Set Bool) := by
  ext (b : Bool)
  cases b with
  | false =>
    refine ⟨fun hmem ↦ ?_, fun h ↦ by cases h⟩
    rcases Set.mem_iUnion.mp hmem with ⟨n : ℕ, h₁, _⟩
    rcases (mem_appExt_iff (M := combineM exGluable) (σ := .isEven)).mp h₁ with ⟨as, has, hfalse⟩
    match as, has, hfalse with
    | .hcons (k : ℕ) .hnil, ⟨hk, _⟩, hfalse =>
      rcases (mem_appExt_iff (M := combineM exGluable) (σ := .twice)).mp hk with ⟨bs, _, hm⟩
      match bs, hm with
      | .hcons (m : ℕ) .hnil, hm =>
        rcases hm with ⟨k₀, hk₀, hkeq⟩
        have hk₀_eq : (k₀ : ℕ) = 2 * m := hk₀
        have hk2 : k = 2 * m := by
          have hkcast : (k₀ : ℕ) = k := hkeq
          exact hkcast.symm.trans hk₀_eq
        rw [hk2] at hfalse
        rcases hfalse with ⟨b₀, hb₀, hbeq⟩
        have hb₀' : (b₀ : Bool) ∈ (if Even (2 * m) then ({true} : Set Bool) else {false}) := hb₀
        rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (even_two_mul m) hnot] at hb₀'
        have hbtrue : (b₀ : Bool) = true := hb₀'
        have hbfalse : (b₀ : Bool) = false := hbeq
        cases hbtrue.symm.trans hbfalse
  | true =>
    refine ⟨fun _ ↦ rfl, fun _ ↦ Set.mem_iUnion.mpr ⟨(0 : ℕ), ?_, ?_⟩⟩
    · refine (mem_appExt_iff (M := combineM exGluable) (σ := .isEven)).mpr
        ⟨.hcons (0 : ℕ) .hnil, And.intro ?_ trivial, ?_⟩
      · refine (mem_appExt_iff (M := combineM exGluable) (σ := .twice)).mpr
          ⟨.hcons (0 : ℕ) .hnil, And.intro (Set.mem_singleton (0 : ℕ)) trivial, ?_⟩
        exact ⟨(0 : ℕ), rfl, rfl⟩
      · refine ⟨true, ?_, rfl⟩
        change true ∈ (if Even 0 then ({true} : Set Bool) else {false})
        simp
    · refine (mem_appExt_iff (M := combineM exGluable) (σ := .isEven)).mpr
        ⟨.hcons (2 : ℕ) .hnil, And.intro ?_ trivial, ?_⟩
      · refine (mem_appExt_iff (M := combineM exGluable) (σ := .thrice)).mpr
          ⟨.hcons (0 : ℕ) .hnil, And.intro (Set.mem_singleton (0 : ℕ)) trivial, ?_⟩
        exact ⟨(3 : ℕ+) * natEquivPNat 0, rfl, rfl⟩
      · refine ⟨true, ?_, rfl⟩
        change true ∈ (if Even 2 then ({true} : Set Bool) else {false})
        simp

/-- Six-symbol unified enumeration keeping `plus` (from `exSig₁`) and `add` (from `exSig₂`)
separate while uniting `nat` and `pos` into `num`. -/
inductive ExUnitedSymbSep : Type
  /-- Standard parity predicate `[num] → bool` from `exSig₁`. -/
  | isEven
  /-- C-style parity predicate `[num] → cBool` from `exSig₂`. -/
  | cIsEven
  /-- Doubling operation `[num] → num` from `exSig₁`. -/
  | twice
  /-- Tripling operation `[num] → num` from `exSig₂`. -/
  | thrice
  /-- Standard addition operation `[num, num] → num` from `exSig₁`. -/
  | plus
  /-- Transported positive-integer addition `[num, num] → num` from `exSig₂`. -/
  | add
  deriving DecidableEq

/-- Partial isomorphism embedding `ExSymb₁` into `ExUnitedSymbSep`. -/
@[expose] def exSubSymbSep₁ : PartialIso ExSymb₁ ExUnitedSymbSep where
  toFun
    | .isEven => .isEven
    | .twice => .twice
    | .plus => .plus
  invFun
    | .isEven => some .isEven
    | .twice => some .twice
    | .plus => some .plus
    | _ => none
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _ | _ | _ | _) (_ | _ | _) h <;> cases h <;> rfl

/-- Partial isomorphism embedding `ExSymb₂` into `ExUnitedSymbSep`. -/
@[expose] def exSubSymbSep₂ : PartialIso ExSymb₂ ExUnitedSymbSep where
  toFun
    | .isEven => .cIsEven
    | .thrice => .thrice
    | .add => .add
  invFun
    | .cIsEven => some .isEven
    | .thrice => some .thrice
    | .add => some .add
    | _ => none
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _ | _ | _ | _) (_ | _ | _) h <;> cases h <;> rfl

/-- Alternative signature combinability witness uniting `nat` and `pos` into `num` while keeping
`plus` and `add` distinct symbols so unmodified `exModel₁` and `exModel₂` glue directly. -/
@[expose] def exCombinableSeparatePlusAdd : Combinable exSig₁ exSig₂ where
  UnitedSorts := ExUnitedSort
  subSorts₁ := exSubSorts₁
  subSorts₂ := exSubSorts₂
  noJunkSorts
    | .num => Or.inl ⟨.nat, rfl⟩
    | .bool => Or.inl ⟨.bool, rfl⟩
    | .cBool => Or.inr ⟨.bool, rfl⟩
  evAgree _ _ _ _ _ := Equiv.refl String
  svAgree _ _ _ _ _ := Equiv.refl String
  UnitedSymb := ExUnitedSymbSep
  subSymb₁ := exSubSymbSep₁
  subSymb₂ := exSubSymbSep₂
  noJunkSymb
    | .isEven => Or.inl ⟨.isEven, rfl⟩
    | .cIsEven => Or.inr ⟨.isEven, rfl⟩
    | .twice => Or.inl ⟨.twice, rfl⟩
    | .thrice => Or.inr ⟨.thrice, rfl⟩
    | .plus => Or.inl ⟨.plus, rfl⟩
    | .add => Or.inr ⟨.add, rfl⟩
  argsAgree := by
    rintro (_ | _ | _ | _ | _ | _) (_ | _ | _) (_ | _ | _) h₁ h₂
    all_goals dsimp [exSubSymbSep₁, exSubSymbSep₂] at h₁ h₂
    all_goals cases h₁
    all_goals cases h₂
  retAgree := by
    rintro (_ | _ | _ | _ | _ | _) (_ | _ | _) (_ | _ | _) h₁ h₂
    all_goals dsimp [exSubSymbSep₁, exSubSymbSep₂] at h₁ h₂
    all_goals cases h₁
    all_goals cases h₂

/-- Non-disjoint model gluability witness gluing the unmodified models `exModel₁` and `exModel₂`
along `natEquivPNat` over `exCombinableSeparatePlusAdd`. -/
@[expose] def exGluableSeparatePlusAdd : Gluable exSig₁ exSig₂ exModel₁ exModel₂ where
  combinable := exCombinableSeparatePlusAdd
  carrierAgree
    | .num, .nat, .pos, _, _ => natEquivPNat
    | .num, .bool, _, h₁, _ => by cases h₁
    | .num, .nat, .bool, _, h₂ => by cases h₂
    | .bool, _, _, _, h₂ => by cases h₂
    | .cBool, _, _, h₁, _ => by cases h₁
  appAgree := by
    rintro (_ | _ | _ | _ | _ | _) (_ | _ | _) (_ | _ | _) h₁ h₂ _
    all_goals dsimp [exCombinableSeparatePlusAdd, exSubSymbSep₁, exSubSymbSep₂] at h₁ h₂
    all_goals cases h₁
    all_goals cases h₂

/-- Gluing the unmodified models `exModel₁` and `exModel₂` via `exGluableSeparatePlusAdd` preserves
satisfaction of `combineT exCombinableSeparatePlusAdd exTheory₁ exTheory₂`. -/
theorem exGluedModelSeparatePlusAdd_satisfies_exCombinedTheory :
    SatisfiesTheory (combineM exGluableSeparatePlusAdd)
      (combineT exCombinableSeparatePlusAdd exTheory₁ exTheory₂) :=
  combineM_satisfies_combineT exGluableSeparatePlusAdd exModel₁_satisfies_exTheory₁
    exModel₂_satisfies_exTheory₂

/-- Unlike `exAppendixFModel`, the glued model `combineM exGluableSeparatePlusAdd` also preserves
satisfaction of `exNoIdempotentAdd` from `exModel₂`. -/
theorem exGluedModelSeparatePlusAdd_satisfies_noIdempotentAdd :
    SatisfiesTheory (combineM exGluableSeparatePlusAdd)
      (combineT exCombinableSeparatePlusAdd ∅ {⟨.pos, exNoIdempotentAdd⟩}) :=
  combineM_satisfies_combineT exGluableSeparatePlusAdd (satisfiesTheory_empty exModel₁)
    exModel₂_satisfies_noIdempotentAdd

/-! ### 6. Gluing-Based Reduction of Model and Theory Extension -/

/-- Auxiliary symbols added when extending `exSig₁` with an integer sort `Unit` (`inl` = existing
sorts `nat | bool`, `inr ()` = new integer sort): `natToInt : [nat] → int`, `neg : [int] → int`, and
`isNonneg : [int] → bool`. -/
inductive ExAuxExtSymb : Type
  /-- Canonical embedding symbol `[inl nat] → inr ()`. -/
  | natToInt
  /-- Integer negation symbol `[inr ()] → inr ()`. -/
  | neg
  /-- Non-negativity predicate symbol `[inr ()] → inl bool`. -/
  | isNonneg
  deriving DecidableEq

/-- Auxiliary signature for the gluing-based extension of `exSig₁`, joining the new integer sort via
disjoint union `ExSort₁ ⊕ Unit` so new symbols can freely reference both existing and new sorts. -/
@[expose] def exAuxExtSig : Signature.{0} where
  Sorts := ExSort₁ ⊕ Unit
  EV _ := String
  SV _ := String
  Symb := ExAuxExtSymb
  params
    | .natToInt => [.inl .nat]
    | .neg => [.inr ()]
    | .isNonneg => [.inr ()]
  ret
    | .natToInt => .inr ()
    | .neg => .inr ()
    | .isNonneg => .inl .bool

/-- Auxiliary model for `exAuxExtSig` reusing `exModel₁.carrier` on `inl s`, assigning `ℤ` to the
new sort `inr ()`, and interpreting `natToInt`, `neg`, and `isNonneg` on `ℕ`, `ℤ`, and `Bool`. -/
@[expose] def exAuxExtModel : Model exAuxExtSig where
  carrier
    | .inl s => exModel₁.carrier s
    | .inr () => ℤ
  inh
    | .inl s => exModel₁.inh s
    | .inr () => (0 : ℤ)
  app
    | .natToInt, .hcons (n : ℕ) .hnil => {(n : ℤ)}
    | .neg, .hcons (z : ℤ) .hnil => {-z}
    | .isNonneg, .hcons (z : ℤ) .hnil => {decide (0 ≤ z)}

/-- Signature combinability witness reducing the extension of `exSig₁` by `exAuxExtSig` to gluing
along `inlPartial ExSort₁ Unit` on sorts and `inlPartial` / `inrPartial` on symbols. -/
@[expose] def exExtByGluingCombinable : Combinable exSig₁ exAuxExtSig where
  UnitedSorts := ExSort₁ ⊕ Unit
  subSorts₁ := inlPartial ExSort₁ Unit
  subSorts₂ := PartialIso.refl (ExSort₁ ⊕ Unit)
  noJunkSorts s := Or.inr ⟨s, rfl⟩
  evAgree _ _ _ _ _ := Equiv.refl String
  svAgree _ _ _ _ _ := Equiv.refl String
  UnitedSymb := ExSymb₁ ⊕ ExAuxExtSymb
  subSymb₁ := inlPartial ExSymb₁ ExAuxExtSymb
  subSymb₂ := inrPartial ExSymb₁ ExAuxExtSymb
  noJunkSymb
    | .inl σ₁ => Or.inl ⟨σ₁, rfl⟩
    | .inr σ₂ => Or.inr ⟨σ₂, rfl⟩
  argsAgree σ _ _ h₁ h₂ := by cases σ <;> simp at h₁ h₂
  retAgree σ _ _ h₁ h₂ := by cases σ <;> simp at h₁ h₂

/-- Model gluability witness reducing the extension of `exModel₁` by `exAuxExtModel` to `Gluable`
with `Equiv.refl` on shared sorts `inl s` and disjoint symbol sets. -/
@[expose] def exExtByGluing : Gluable exSig₁ exAuxExtSig exModel₁ exAuxExtModel where
  combinable := exExtByGluingCombinable
  carrierAgree
    | .inl s, s₁, .inl s₂, h₁, h₂ => by
      cases Option.some.inj h₁
      cases Option.some.inj h₂
      exact Equiv.refl (exModel₁.carrier s)
    | .inl _, _, .inr (), _, h₂ => by cases h₂
    | .inr (), _, _, h₁, _ => by cases h₁
  appAgree σ _ _ h₁ h₂ _ := by
    cases σ with
    | inl _ => cases h₂
    | inr _ => cases h₁

/-- Closed auxiliary axiom $\exists_{\mathrm{int}}.\, \mathrm{neg}(\mathrm{bevar}\, 0)$ asserting
surjectivity of integer negation on the new sort `inr ()`. -/
@[expose] def exAuxNegSurj : Pattern exAuxExtSig [] [] (.inr ()) :=
  Pattern.exists_ (sig := exAuxExtSig) (Sum.inr ())
    (Pattern.mkApp (sig := exAuxExtSig) .neg (.hcons (.bevar .inEq) .hnil))

/-- Cross-sort closed auxiliary axiom
$\exists_{\mathrm{int}}.\, \mathrm{isNonneg}(\mathrm{bevar}\, 0)$ of existing sort `inl .bool`,
quantifying over the newly added integer sort. -/
@[expose] def exAuxIsNonnegSurj : Pattern exAuxExtSig [] [] (.inl .bool) :=
  Pattern.exists_ (sig := exAuxExtSig) (Sum.inr ())
    (Pattern.mkApp (sig := exAuxExtSig) .isNonneg (.hcons (.bevar .inEq) .hnil))

/-- Auxiliary extension theory over `exAuxExtSig` combining `exAuxNegSurj` and
`exAuxIsNonnegSurj`. -/
@[expose] def exAuxExtTheory : Theory exAuxExtSig :=
  {⟨.inr (), exAuxNegSurj⟩, ⟨.inl .bool, exAuxIsNonnegSurj⟩}

/-- The auxiliary model `exAuxExtModel` satisfies `exAuxExtTheory` (`-z` witnesses `z` for `neg`,
and `0` / `-1` witness `true` / `false` for `isNonneg`). -/
theorem exAuxExtModel_satisfies_exAuxExtTheory :
    SatisfiesTheory exAuxExtModel exAuxExtTheory := by
  rintro p (rfl | rfl)
  · refine (satisfiesPattern_iff_mem (M := exAuxExtModel) (φ := exAuxNegSurj)).mpr ?_
    intro _ (z : ℤ)
    refine Set.mem_iUnion.mpr ⟨(-z : ℤ), ?_⟩
    exact (mem_appExt_iff (M := exAuxExtModel) (σ := .neg)).mpr
      ⟨.hcons (-z : ℤ) .hnil, And.intro (Set.mem_singleton (-z : ℤ)) trivial,
        (Int.neg_neg z).symm⟩
  · refine (satisfiesPattern_iff_mem (M := exAuxExtModel) (φ := exAuxIsNonnegSurj)).mpr ?_
    intro _ (b : Bool)
    cases b with
    | false =>
      refine Set.mem_iUnion.mpr ⟨(-1 : ℤ), ?_⟩
      exact (mem_appExt_iff (M := exAuxExtModel) (σ := .isNonneg)).mpr
        ⟨.hcons (-1 : ℤ) .hnil, And.intro (Set.mem_singleton (-1 : ℤ)) trivial, rfl⟩
    | true =>
      refine Set.mem_iUnion.mpr ⟨(0 : ℤ), ?_⟩
      exact (mem_appExt_iff (M := exAuxExtModel) (σ := .isNonneg)).mpr
        ⟨.hcons (0 : ℤ) .hnil, And.intro (Set.mem_singleton (0 : ℤ)) trivial, rfl⟩

/-- Gluing-based model and theory extension: `combineM exExtByGluing` extends `exModel₁` with the
integer sort `ℤ` and new cross-sort symbols while automatically preserving satisfaction of both
`exTheory₁` and `exAuxExtTheory` via `combineM_satisfies_combineT`. -/
theorem exExtByGluing_satisfies_combinedTheory :
    SatisfiesTheory (combineM exExtByGluing)
      (combineT exExtByGluingCombinable exTheory₁ exAuxExtTheory) :=
  combineM_satisfies_combineT exExtByGluing exModel₁_satisfies_exTheory₁
    exAuxExtModel_satisfies_exAuxExtTheory

end Papers.arxiv_2609_34892
