module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandru Oltean, Bogdan Macovei, Ioana
   Leuştean, "Formalizing a Many-Sorted Hybrid Polyadic Modal Logic in Lean", arXiv:2606.27041,
   https://arxiv.org/abs/2606.27041. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_27041.Semantics
import Mathlib.Tactic.Tauto

/-!
# Operational Semantics Application: The SMC Machine

This module formalizes Section 4.2 of *Formalizing a Many-Sorted Hybrid Polyadic Modal Logic in
Lean* (`arXiv:2606.27041`): the many-sorted hybrid signature of Plotkin's SMC machine, its
infinitary axiomatic extension specified via an inductive axiom schema family `SMCAxiom`, derived
Hoare-like structural rules (including `conditional` with side-effecting boolean conditions), and
concrete program verification (`swapCorrect`, `incrementMaxCorrect`, and `ifCorrOfAuxZero`).

We further construct a concrete Plotkin SMC Kripke frame `smcStandardFrame` and prove that every
schema in `smcAxioms` is frame-valid on `smcStandardFrame`, ensuring consistency/non-vacuity and
yielding semantic correctness of the verified programs via Theorem 1 (`soundness`).

## Main definitions

- `SMCSort`, `SMCOp`, `SMCCtNom`, `smcSymbols`: the many-sorted hybrid signature `SMC`.
- `SemAExp`, `SemBExp`, `SemStmt`, `SemCtrl`, `SemExec`, `smcStandardFrame`: concrete Plotkin SMC
  syntax trees, operational semantics, and Kripke frame.
- `swapPgm`, `incrementMax`: the variable-swap and side-effecting `incrementMax` programs.
- `SMCAxiom`, `smcAxioms`, `SMCProof`: the inductive axiom-schema family and SMC proof system.

## Main results

- `conditional`: derived Hoare-like conditional rule supporting side-effecting branch conditions.
- `swapCorrect`: syntactic correctness proof for `swapPgm`.
- `incrementMaxCorrect` and `ifCorrOfAuxZero`: syntactic correctness proofs for `incrementMax`.
- `smcStandardFrame_mem_frClass`: every axiom of `smcAxioms` is frame-valid on `smcStandardFrame`.
- `swapCorrect_semantic`, `incrementMaxCorrect_semantic`: semantic correctness via `soundness`.
-/

public section

namespace Papers.arxiv_2606_27041

/-! ### SMC Many-Sorted Signature (Section 4.2) -/

/-- The ten sorts of the SMC machine signature (Section 4.2). -/
inductive SMCSort : Type
  /-- Natural number values (`Nat`). -/
  | nat : SMCSort
  /-- Boolean values (`Bool`). -/
  | bool : SMCSort
  /-- Program variables (`Var`). -/
  | var : SMCSort
  /-- Arithmetic expressions (`AExp`). -/
  | aexp : SMCSort
  /-- Boolean expressions (`BExp`). -/
  | bexp : SMCSort
  /-- Imperative statements (`Stmt`). -/
  | stmt : SMCSort
  /-- Value stack (`ValStack`). -/
  | valStack : SMCSort
  /-- Program memory (`Mem`). -/
  | mem : SMCSort
  /-- Control stack with PDL connectives (`CtrlStack`). -/
  | ctrlStack : SMCSort
  /-- Machine configurations (`Config`). -/
  | config : SMCSort
deriving DecidableEq

/-- Primitive control-stack instructions used as constant nominals in `CtrlStack`. -/
inductive SMCCtrlAtom : Type
  /-- Pop `true` from the value stack. -/
  | popTrue : SMCCtrlAtom
  /-- Pop `false` from the value stack. -/
  | popFalse : SMCCtrlAtom
  /-- Pop two natural numbers and push their `≤` comparison. -/
  | leOp : SMCCtrlAtom
deriving DecidableEq

/-- Polyadic modal operators of the SMC machine grammar (Section 4.2). -/
inductive SMCOp : List SMCSort → SMCSort → Type
  /-- Natural-number addition `"_+_"(Nat, Nat) : Nat` (`PlusNat`). -/
  | plusNat : SMCOp [.nat, .nat] .nat
  /-- Natural-number comparison `"_<=_"(Nat, Nat) : Bool`. -/
  | leNat : SMCOp [.nat, .nat] .bool
  /-- Subsort embedding `Nat → AExp`. -/
  | nat2AExp : SMCOp [.nat] .aexp
  /-- Subsort embedding `Var → AExp`. -/
  | var2AExp : SMCOp [.var] .aexp
  /-- Side-effecting prefix increment `"++_"(Var) : AExp`. -/
  | preInc : SMCOp [.var] .aexp
  /-- Subsort embedding `Bool → BExp`. -/
  | bool2BExp : SMCOp [.bool] .bexp
  /-- Arithmetic comparison `"_<=_"(AExp, AExp) : BExp`. -/
  | leBExp : SMCOp [.aexp, .aexp] .bexp
  /-- Assignment statement `"_:=_"(Var, AExp) : Stmt`. -/
  | assignStmt : SMCOp [.var, .aexp] .stmt
  /-- Conditional statement `"if_then_else_"(BExp, Stmt, Stmt) : Stmt` (`IteStmt`). -/
  | iteStmt : SMCOp [.bexp, .stmt, .stmt] .stmt
  /-- Loop statement `"while_do_"(BExp, Stmt) : Stmt` (`WhileStmt`). -/
  | whileStmt : SMCOp [.bexp, .stmt] .stmt
  /-- Sequential composition `"_;_"(Stmt, Stmt) : Stmt` (`SeqStmt`). -/
  | seqStmt : SMCOp [.stmt, .stmt] .stmt
  /-- Push a natural number onto the value stack. -/
  | pushNat : SMCOp [.nat, .valStack] .valStack
  /-- Push a boolean onto the value stack. -/
  | pushBool : SMCOp [.bool, .valStack] .valStack
  /-- Functional memory update `set(mem, x, n)`. -/
  | setMem : SMCOp [.mem, .var, .nat] .mem
  /-- Control-stack wrapper `c(Stmt)` (`cStmt`). -/
  | cStmt : SMCOp [.stmt] .ctrlStack
  /-- Control-stack wrapper `c(AExp)`. -/
  | cAExp : SMCOp [.aexp] .ctrlStack
  /-- Control-stack wrapper `c(BExp)`. -/
  | cBExp : SMCOp [.bexp] .ctrlStack
  /-- Control-stack wrapper `c(Var)`. -/
  | cVar : SMCOp [.var] .ctrlStack
  /-- Control-stack store instruction popping a natural number into a variable. -/
  | cStore : SMCOp [.var] .ctrlStack
  /-- PDL nondeterministic choice `"_∪_"(CtrlStack, CtrlStack) : CtrlStack` (`PDLUnion`). -/
  | pdlUnion : SMCOp [.ctrlStack, .ctrlStack] .ctrlStack
  /-- PDL sequential composition `"_;_"(CtrlStack, CtrlStack) : CtrlStack` (`PDLSeq`). -/
  | pdlSeq : SMCOp [.ctrlStack, .ctrlStack] .ctrlStack
  /-- PDL Kleene star `"*"(CtrlStack) : CtrlStack` (`PDLStar`). -/
  | pdlStar : SMCOp [.ctrlStack] .ctrlStack
  /-- Configuration constructor `"<_,_>"(ValStack, Mem) : Config` (`mkConfig`). -/
  | mkConfig : SMCOp [.valStack, .mem] .config
  /-- PDL execution modality `"[_]_"(CtrlStack, Config) : Config` (`PDLOp`). -/
  | pdlOp : SMCOp [.ctrlStack, .config] .config

/-- Constant nominals for the SMC signature (`builtin Nat`, booleans, program variable names,
`skip`, and primitive control instructions). -/
@[expose] def SMCCtNom : SMCSort → Type
  | .nat => ℕ
  | .bool => Bool
  | .var => String
  | .stmt => Unit
  | .ctrlStack => SMCCtrlAtom
  | _ => PEmpty

/-- Signature of the SMC machine. -/
abbrev smcSig : Signature.{0} where
  S := SMCSort
  Op := SMCOp
  ctNom := SMCCtNom

/-- Symbol table of the SMC machine (`SMC : Symbols`). -/
abbrev smcSymbols : Symbols.{0} where
  sig := smcSig
  prop := fun _ ↦ String
  nom := fun _ ↦ String
  svar := fun _ ↦ String

/-- Formulas of sort `s` in the SMC signature (`SMCForm`). -/
abbrev SMCForm (s : SMCSort) : Type :=
  Form smcSymbols s

namespace SMC

/-- Natural number constant nominal formula. -/
@[expose] def natLit (n : ℕ) : SMCForm .nat :=
  .nom (.ctNom n)

/-- Boolean constant nominal formula. -/
@[expose] def boolLit (b : Bool) : SMCForm .bool :=
  .nom (.ctNom b)

/-- Hybrid satisfaction formula `@_b^s B` asserting `B` holds at boolean world `b`. -/
@[expose] def atBool (s : SMCSort) (b : Bool) (B : SMCForm .bool) : SMCForm s :=
  FormL.atNom (symbs := smcSymbols) (s := s) (t := SMCSort.bool) (.ctNom b) B

/-- Program variable constant nominal formula. -/
@[expose] def varLit (x : String) : SMCForm .var :=
  .nom (.ctNom x)

/-- The `skip` statement constant nominal formula. -/
@[expose] def skipStmt : SMCForm .stmt :=
  .nom (.ctNom ())

/-- Control-stack primitive constant nominal formula. -/
@[expose] def ctrlAtom (a : SMCCtrlAtom) : SMCForm .ctrlStack :=
  .nom (.ctNom a)

/-- Addition formula `n₁ +Nat n₂`. -/
@[expose] def plusNat (n₁ n₂ : SMCForm .nat) : SMCForm .nat :=
  .appl SMCOp.plusNat (.cons n₁ n₂)

/-- Boolean comparison formula `n₁ <=Nat n₂`. -/
@[expose] def leNat (n₁ n₂ : SMCForm .nat) : SMCForm .bool :=
  .appl SMCOp.leNat (.cons n₁ n₂)

/-- Arithmetic expression wrapping a natural number. -/
@[expose] def nat2AExp (n : SMCForm .nat) : SMCForm .aexp :=
  .appl SMCOp.nat2AExp n

/-- Arithmetic expression wrapping a variable. -/
@[expose] def var2AExp (x : SMCForm .var) : SMCForm .aexp :=
  .appl SMCOp.var2AExp x

/-- Prefix increment expression `++x`. -/
@[expose] def preInc (x : SMCForm .var) : SMCForm .aexp :=
  .appl SMCOp.preInc x

/-- Boolean expression wrapping a boolean literal. -/
@[expose] def bool2BExp (b : SMCForm .bool) : SMCForm .bexp :=
  .appl SMCOp.bool2BExp b

/-- Boolean expression comparing two arithmetic expressions `e₁ <= e₂`. -/
@[expose] def leBExp (e₁ e₂ : SMCForm .aexp) : SMCForm .bexp :=
  .appl SMCOp.leBExp (.cons e₁ e₂)

/-- Assignment statement `x ::= e`. -/
@[expose] def assignStmt (x : SMCForm .var) (e : SMCForm .aexp) : SMCForm .stmt :=
  .appl SMCOp.assignStmt (.cons x e)

/-- Conditional statement `if b then s₁ else s₂`. -/
@[expose] def iteStmt (b : SMCForm .bexp) (s₁ s₂ : SMCForm .stmt) : SMCForm .stmt :=
  .appl SMCOp.iteStmt (.cons b (.cons s₁ s₂))

/-- While loop statement `while b do s`. -/
@[expose] def whileStmt (b : SMCForm .bexp) (s : SMCForm .stmt) : SMCForm .stmt :=
  .appl SMCOp.whileStmt (.cons b s)

/-- Sequential composition `s₁ ; s₂`. -/
@[expose] def seqStmt (s₁ s₂ : SMCForm .stmt) : SMCForm .stmt :=
  .appl SMCOp.seqStmt (.cons s₁ s₂)

/-- Value stack push of a natural number `n ⬝ vs`. -/
@[expose] def pushNat (n : SMCForm .nat) (vs : SMCForm .valStack) : SMCForm .valStack :=
  .appl SMCOp.pushNat (.cons n vs)

/-- Value stack push of a boolean `B ⬝ vs`. -/
@[expose] def pushBool (B : SMCForm .bool) (vs : SMCForm .valStack) : SMCForm .valStack :=
  .appl SMCOp.pushBool (.cons B vs)

/-- Memory update `set(mem, x, n)`. -/
@[expose] def setMem (mem : SMCForm .mem) (x : SMCForm .var) (n : SMCForm .nat) :
    SMCForm .mem :=
  .appl SMCOp.setMem (.cons mem (.cons x n))

/-- Control stack wrapping a statement `c(s)`. -/
@[expose] def cStmt (s : SMCForm .stmt) : SMCForm .ctrlStack :=
  .appl SMCOp.cStmt s

/-- Control stack wrapping an arithmetic expression `c(e)`. -/
@[expose] def cAExp (e : SMCForm .aexp) : SMCForm .ctrlStack :=
  .appl SMCOp.cAExp e

/-- Control stack wrapping a boolean expression `c(b)`. -/
@[expose] def cBExp (b : SMCForm .bexp) : SMCForm .ctrlStack :=
  .appl SMCOp.cBExp b

/-- Control stack wrapping a variable lookup `c(x)`. -/
@[expose] def cVar (x : SMCForm .var) : SMCForm .ctrlStack :=
  .appl SMCOp.cVar x

/-- Control stack store instruction `store(x)`. -/
@[expose] def cStore (x : SMCForm .var) : SMCForm .ctrlStack :=
  .appl SMCOp.cStore x

/-- PDL union `α ∪ β`. -/
@[expose] def pdlUnion (α β : SMCForm .ctrlStack) : SMCForm .ctrlStack :=
  .appl SMCOp.pdlUnion (.cons α β)

/-- PDL sequence `α ; β`. -/
@[expose] def pdlSeq (α β : SMCForm .ctrlStack) : SMCForm .ctrlStack :=
  .appl SMCOp.pdlSeq (.cons α β)

/-- PDL Kleene star `* α`. -/
@[expose] def pdlStar (α : SMCForm .ctrlStack) : SMCForm .ctrlStack :=
  .appl SMCOp.pdlStar α

/-- Machine configuration `⟨vs, mem⟩`. -/
@[expose] def mkConfig (vs : SMCForm .valStack) (mem : SMCForm .mem) : SMCForm .config :=
  .appl SMCOp.mkConfig (.cons vs mem)

/-- PDL execution formula `[ctrl] cfg`. -/
@[expose] def pdlOp (ctrl : SMCForm .ctrlStack) (cfg : SMCForm .config) : SMCForm .config :=
  .appl SMCOp.pdlOp (.cons ctrl cfg)

/-! ### Ground Grammar ASTs and Embedding into `SMCForm` -/

/-- Ground arithmetic expressions in the SMC grammar. -/
inductive SemAExp : Type
  /-- Natural literal. -/
  | nat : ℕ → SemAExp
  /-- Variable lookup. -/
  | var : String → SemAExp
  /-- Side-effecting prefix increment. -/
  | preInc : String → SemAExp

/-- Ground boolean expressions in the SMC grammar. -/
inductive SemBExp : Type
  /-- Boolean literal. -/
  | bool : Bool → SemBExp
  /-- Arithmetic inequality test. -/
  | le : SemAExp → SemAExp → SemBExp

/-- Ground imperative statements in the SMC grammar. -/
inductive SemStmt : Type
  /-- Empty statement `skip`. -/
  | skip : SemStmt
  /-- Assignment `x := e`. -/
  | assign : String → SemAExp → SemStmt
  /-- Conditional `if b then s₁ else s₂`. -/
  | ite : SemBExp → SemStmt → SemStmt → SemStmt
  /-- Loop `while b do s`. -/
  | whileLoop : SemBExp → SemStmt → SemStmt
  /-- Sequential composition `s₁ ; s₂`. -/
  | seq : SemStmt → SemStmt → SemStmt

/-- Ground control-stack terms in the SMC grammar. -/
inductive SemCtrl : Type
  /-- Primitive atomic instruction (`popTrue`, `popFalse`, `leOp`). -/
  | atom : SMCCtrlAtom → SemCtrl
  /-- Execute a statement. -/
  | stmt : SemStmt → SemCtrl
  /-- Evaluate an arithmetic expression. -/
  | aexp : SemAExp → SemCtrl
  /-- Evaluate a boolean expression. -/
  | bexp : SemBExp → SemCtrl
  /-- Look up a variable. -/
  | var : String → SemCtrl
  /-- Pop a natural number and store it into a variable. -/
  | store : String → SemCtrl
  /-- PDL nondeterministic union. -/
  | union : SemCtrl → SemCtrl → SemCtrl
  /-- PDL sequential composition. -/
  | seq : SemCtrl → SemCtrl → SemCtrl
  /-- PDL Kleene iteration. -/
  | star : SemCtrl → SemCtrl

/-- The variable-swap subprogram `aux ::= x; x ::= y; y ::= aux` as a ground SMC statement. -/
@[expose] def swapStmt (x y aux : String) : SemStmt :=
  .seq (.assign aux (.var x)) (.seq (.assign x (.var y)) (.assign y (.var aux)))

/-- The `incrementMax` program as a ground SMC statement. -/
@[expose] def incrementMaxStmt (x y aux : String) : SemStmt :=
  .ite (.le (.var x) (.preInc y)) (swapStmt x y aux) .skip

/-- The variable-swap program as an `SMCForm .stmt` (`swapPgm`, Section 4.2). -/
@[expose] def swapPgm (x y aux : SMCForm .var) : SMCForm .stmt :=
  seqStmt (assignStmt aux (var2AExp x))
    (seqStmt (assignStmt x (var2AExp y)) (assignStmt y (var2AExp aux)))

/-- The `incrementMax` program as an `SMCForm .stmt` (`incrementMax`, Section 4.2). -/
@[expose] def incrementMax (x y aux : SMCForm .var) : SMCForm .stmt :=
  iteStmt (leBExp (var2AExp x) (preInc y)) (swapPgm x y aux) skipStmt

/-- Pure grammar term fragment for `SMC`: formulas built from nominals, state variables,
disjunctions with a term branch, and total SMC grammar operators (excluding `pdlOp`,
propositional variables, negations, `@`, and `∀`), guaranteeing world-inhabitation in
`smcStandardFrame`. -/
@[expose] def IsSMCTerm : ∀ {ss : List SMCSort}, FormL smcSymbols ss → Bool
  | _, .nom _ => true
  | _, .svar _ => true
  | _, .cons φ ψs => IsSMCTerm φ && IsSMCTerm ψs
  | _, .appl .pdlOp _ => false
  | _, .appl _ args => IsSMCTerm args
  | _, .or φ ψ => IsSMCTerm φ || IsSMCTerm ψ
  | _, _ => false

/-! ### Infinitary Axiom Schema Family `SMCAxiom` (Section 4.2) -/

/-- Inductive family specifying the infinitary axiomatic extension $\Lambda_{\mathrm{SMC}}$ via
finitely many axiom schemas (Section 4.2). -/
inductive SMCAxiom : {s : SMCSort} → SMCForm s → Type
  /-- Natural-number addition schema `APlusNat`: `(n₁ +Nat n₂) ↔ (n₁ + n₂)`. -/
  | aPlusNat (n₁ n₂ : ℕ) :
      SMCAxiom ((plusNat (natLit n₁) (natLit n₂)).iff (natLit (n₁ + n₂)))
  /-- Natural-number ordering schema `ALeNat`: `(n₁ <=Nat n₂) ↔ decide (n₁ ≤ n₂)`. -/
  | aLeNat (n₁ n₂ : ℕ) :
      SMCAxiom ((leNat (natLit n₁) (natLit n₂)).iff (boolLit (decide (n₁ ≤ n₂))))
  /-- Boolean domain exhaustion: every boolean formula holds either at `true` or at `false`. -/
  | aBoolDichotomy (B : SMCForm .bool) :
      SMCAxiom
        (B.imp
          (((boolLit true).and (atBool .bool true B)).or
            ((boolLit false).and (atBool .bool false B))))
  /-- Distinctness of the boolean constants `false` and `true`. -/
  | aBoolDistinct :
      SMCAxiom (.neg (atBool .config false (boolLit true)))
  /-- Variable lookup schema `Aid`: reading variable `x` with value `n` pushes `n`. -/
  | aId (vs : SMCForm .valStack) (mem : SMCForm .mem) (x : String) (n : ℕ) :
      SMCAxiom
        ((mkConfig vs (setMem mem (varLit x) (natLit n))).imp
          (pdlOp (cVar (varLit x))
            (mkConfig (pushNat (natLit n) vs) (setMem mem (varLit x) (natLit n)))))
  /-- Arithmetic variable evaluation `AVarAExp`. -/
  | aVarAExp (vs : SMCForm .valStack) (mem : SMCForm .mem) (x : String) (n : ℕ) :
      SMCAxiom
        ((mkConfig vs (setMem mem (varLit x) (natLit n))).imp
          (pdlOp (cAExp (var2AExp (varLit x)))
            (mkConfig (pushNat (natLit n) vs) (setMem mem (varLit x) (natLit n)))))
  /-- Side-effecting prefix increment `APreInc`: `++x` increments `x` and pushes `n + 1`. -/
  | aPreInc (vs : SMCForm .valStack) (mem : SMCForm .mem) (x : String) (n : ℕ) :
      SMCAxiom
        ((mkConfig vs (setMem mem (varLit x) (natLit n))).imp
          (pdlOp (cAExp (preInc (varLit x)))
            (mkConfig (pushNat (natLit (n + 1)) vs) (setMem mem (varLit x) (natLit (n + 1))))))
  /-- Comparison instruction `ALeOp`: pops `n₂` then `n₁` and pushes `decide (n₁ ≤ n₂)`. -/
  | aLeOp (vs : SMCForm .valStack) (mem : SMCForm .mem) (n₁ n₂ : ℕ) :
      SMCAxiom
        ((mkConfig (pushNat (natLit n₂) (pushNat (natLit n₁) vs)) mem).imp
          (pdlOp (ctrlAtom .leOp)
            (mkConfig (pushBool (boolLit (decide (n₁ ≤ n₂))) vs) mem)))
  /-- Boolean comparison evaluation `ALeBExp`. -/
  | aLeBExp (e₁ e₂ : SMCForm .aexp) (cfg : SMCForm .config) :
      SMCAxiom
        ((pdlOp (cAExp e₁) (pdlOp (cAExp e₂) (pdlOp (ctrlAtom .leOp) cfg))).imp
          (pdlOp (cBExp (leBExp e₁ e₂)) cfg))
  /-- Store instruction `AStore`: pops `n` and updates variable `x` in memory. -/
  | aStore (vs : SMCForm .valStack) (mem : SMCForm .mem) (x : String) (n : ℕ) :
      SMCAxiom
        ((mkConfig (pushNat (natLit n) vs) mem).imp
          (pdlOp (cStore (varLit x)) (mkConfig vs (setMem mem (varLit x) (natLit n)))))
  /-- Assignment evaluation `AAssign`. -/
  | aAssign (x : SMCForm .var) (e : SMCForm .aexp) (cfg : SMCForm .config) :
      SMCAxiom
        ((pdlOp (cAExp e) (pdlOp (cStore x) cfg)).imp
          (pdlOp (cStmt (assignStmt x e)) cfg))
  /-- Skip evaluation `ASkip`. -/
  | aSkip (cfg : SMCForm .config) :
      SMCAxiom (cfg.imp (pdlOp (cStmt skipStmt) cfg))
  /-- Sequential composition `ASeq`. -/
  | aSeq (s₁ s₂ : SMCForm .stmt) (cfg : SMCForm .config) :
      SMCAxiom
        ((pdlOp (cStmt s₁) (pdlOp (cStmt s₂) cfg)).imp
          (pdlOp (cStmt (seqStmt s₁ s₂)) cfg))
  /-- Popping `true` from the value stack. -/
  | aPopTrue (vs : SMCForm .valStack) (mem : SMCForm .mem) :
      SMCAxiom
        ((mkConfig (pushBool (boolLit true) vs) mem).imp
          (pdlOp (ctrlAtom .popTrue) (mkConfig vs mem)))
  /-- Popping `false` from the value stack. -/
  | aPopFalse (vs : SMCForm .valStack) (mem : SMCForm .mem) :
      SMCAxiom
        ((mkConfig (pushBool (boolLit false) vs) mem).imp
          (pdlOp (ctrlAtom .popFalse) (mkConfig vs mem)))
  /-- PDL sequential composition axiom. -/
  | aPDLSeq (α β : SMCForm .ctrlStack) (cfg : SMCForm .config) :
      SMCAxiom ((pdlOp α (pdlOp β cfg)).imp (pdlOp (pdlSeq α β) cfg))
  /-- PDL left union introduction axiom (with term-fragment right-hand control stack `β`). -/
  | aPDLUnionL (α β : SMCForm .ctrlStack) (hβ : IsSMCTerm β = true) (cfg : SMCForm .config) :
      SMCAxiom ((pdlOp α cfg).imp (pdlOp (pdlUnion α β) cfg))
  /-- PDL right union introduction axiom (with term-fragment left-hand control stack `α`). -/
  | aPDLUnionR (α β : SMCForm .ctrlStack) (hα : IsSMCTerm α = true) (cfg : SMCForm .config) :
      SMCAxiom ((pdlOp β cfg).imp (pdlOp (pdlUnion α β) cfg))
  /-- Operational decomposition of `if b then s₁ else s₂` via PDL sequence and choice. -/
  | aIfDecomp (b : SMCForm .bexp) (s₁ s₂ : SMCForm .stmt) (cfg : SMCForm .config) :
      SMCAxiom
        ((pdlOp
            (pdlSeq (cBExp b)
              (pdlUnion (pdlSeq (ctrlAtom .popTrue) (cStmt s₁))
                (pdlSeq (ctrlAtom .popFalse) (cStmt s₂))))
            cfg).imp
          (pdlOp (cStmt (iteStmt b s₁ s₂)) cfg))
  /-- Memory commutation for distinct variables. -/
  | aMemSwap (mem : SMCForm .mem) (x y : String) (hne : x ≠ y) (n₁ n₂ : ℕ) :
      SMCAxiom
        ((setMem (setMem mem (varLit x) (natLit n₁)) (varLit y) (natLit n₂)).imp
          (setMem (setMem mem (varLit y) (natLit n₂)) (varLit x) (natLit n₁)))
  /-- Memory overwrite idempotence for the same variable. -/
  | aMemOverwrite (mem : SMCForm .mem) (x : String) (n₁ n₂ : ℕ) :
      SMCAxiom
        ((setMem (setMem mem (varLit x) (natLit n₁)) (varLit x) (natLit n₂)).imp
          (setMem mem (varLit x) (natLit n₂)))

/-- The SMC axiomatic extension `SMCΛ` defined from `SMCAxiom` (Section 4.2). -/
@[expose] def smcAxioms : AxiomSet smcSymbols :=
  fun _ ↦ { φ | Nonempty (SMCAxiom φ) }

/-- Proofs in $\mathcal{H}_{\mathrm{SMC}}(@, \forall) + \Lambda_{\mathrm{SMC}}$ (`SMCProof`). -/
abbrev SMCProof {s : SMCSort} (φ : SMCForm s) : Type :=
  Proof smcAxioms s φ

/-- Helper lifting an `SMCAxiom` constructor into an `SMCProof`. -/
def ofAxiom {s : SMCSort} {φ : SMCForm s} (a : SMCAxiom φ) : SMCProof φ :=
  .ax ⟨a⟩

/-- Helper matching `aid` from Section 4.2. -/
def aid (vs : SMCForm .valStack) (mem : SMCForm .mem) (x : String) (n : ℕ) :
    SMCProof
      ((mkConfig vs (setMem mem (varLit x) (natLit n))).imp
        (pdlOp (cVar (varLit x))
          (mkConfig (pushNat (natLit n) vs) (setMem mem (varLit x) (natLit n))))) :=
  ofAxiom (.aId vs mem x n)

/-- Monotonicity of `pdlOp` in its configuration argument. -/
def pdlOpMono {ctrl : SMCForm .ctrlStack} {cfg₁ cfg₂ : SMCForm .config}
    (h : SMCProof (cfg₁.imp cfg₂)) :
    SMCProof ((pdlOp ctrl cfg₁).imp (pdlOp ctrl cfg₂)) :=
  Proof.applMono SMCOp.pdlOp (Context.tail (χ := ctrl) Context.refl) h

/-- Monotonicity of `mkConfig` in its memory argument. -/
def mkConfigMemMono {vs : SMCForm .valStack} {m₁ m₂ : SMCForm .mem}
    (h : SMCProof (m₁.imp m₂)) :
    SMCProof ((mkConfig vs m₁).imp (mkConfig vs m₂)) :=
  Proof.applMono SMCOp.mkConfig (Context.tail (χ := vs) Context.refl) h

/-- Monotonicity of `setMem` in its base memory argument. -/
def setMemMono {m₁ m₂ : SMCForm .mem} {x : SMCForm .var} {n : SMCForm .nat}
    (h : SMCProof (m₁.imp m₂)) :
    SMCProof ((setMem m₁ x n).imp (setMem m₂ x n)) :=
  Proof.applMono SMCOp.setMem Context.head h

/-- Derived rule of sequential composition in SMC. -/
def seqRule {φ ψ χ : SMCForm .config} {s₁ s₂ : SMCForm .stmt}
    (h₁ : SMCProof (φ.imp (pdlOp (cStmt s₁) ψ)))
    (h₂ : SMCProof (ψ.imp (pdlOp (cStmt s₂) χ))) :
    SMCProof (φ.imp (pdlOp (cStmt (seqStmt s₁ s₂)) χ)) :=
  Proof.impTrans h₁ (Proof.impTrans (pdlOpMono h₂) (ofAxiom (.aSeq s₁ s₂ χ)))

/-- Derived rule for variable-to-variable assignment `dst ::= src`. -/
def assignVarRule {vs : SMCForm .valStack} {mem : SMCForm .mem}
    (dst src : String) (n : ℕ) :
    SMCProof
      ((mkConfig vs (setMem mem (varLit src) (natLit n))).imp
        (pdlOp (cStmt (assignStmt (varLit dst) (var2AExp (varLit src))))
          (mkConfig vs (setMem (setMem mem (varLit src) (natLit n)) (varLit dst) (natLit n))))) :=
  Proof.impTrans
    (ofAxiom (.aVarAExp vs mem src n))
    (Proof.impTrans
      (pdlOpMono (ofAxiom (.aStore vs (setMem mem (varLit src) (natLit n)) dst n)))
      (ofAxiom (.aAssign (varLit dst) (var2AExp (varLit src)) _)))

/-- Derived **Rule of Conditional** (`conditional`, Section 4.2) supporting side-effecting
boolean conditions `b`: from `φ → [c(b)] ⟨B ⬝ vs, mem⟩`, `⟨vs, mem⟩ ∧ @_true B → [c(s₁)] χ`,
and `⟨vs, mem⟩ ∧ @_false B → [c(s₂)] χ`, derive `φ → [c(if b then s₁ else s₂)] χ` for any
term-fragment statements `s₁, s₂ : SMCForm .stmt`. -/
def conditional {φ χ : SMCForm .config} {vs : SMCForm .valStack} {mem : SMCForm .mem}
    {B : SMCForm .bool} {b : SMCForm .bexp} {s₁ s₂ : SMCForm .stmt}
    (h1 : SMCProof (φ.imp (pdlOp (cBExp b) (mkConfig (pushBool B vs) mem))))
    (h2 : SMCProof (((mkConfig vs mem).and (atBool .config true B)).imp (pdlOp (cStmt s₁) χ)))
    (h3 : SMCProof (((mkConfig vs mem).and (atBool .config false B)).imp (pdlOp (cStmt s₂) χ)))
    (hs₁ : IsSMCTerm s₁ = true := by rfl)
    (hs₂ : IsSMCTerm s₂ = true := by rfl) :
    SMCProof (φ.imp (pdlOp (cStmt (iteStmt b s₁ s₂)) χ)) := by
  let bTrue : SMCForm .bool := (boolLit true).and (atBool .bool true B)
  let bFalse : SMCForm .bool := (boolLit false).and (atBool .bool false B)
  have hPushSplit :
      SMCProof ((pushBool B vs).imp ((pushBool bTrue vs).or (pushBool bFalse vs))) := by
    have hM := Proof.applMono SMCOp.pushBool (Context.head (φ := B) (ψs := vs))
      (ofAxiom (.aBoolDichotomy B))
    have hD := Proof.applOrDistrib (Λ := smcAxioms) SMCOp.pushBool
      (Context.head (φ := bTrue.or bFalse) (ψs := vs))
    rw [Context.subst_head] at hM
    rw [Context.subst_head, Context.subst_head] at hD
    exact Proof.impTrans hM hD
  have hCfgSplit :
      SMCProof
        ((mkConfig (pushBool B vs) mem).imp
          ((mkConfig (pushBool bTrue vs) mem).or (mkConfig (pushBool bFalse vs) mem))) := by
    have hM := Proof.applMono SMCOp.mkConfig
      (Context.head (φ := pushBool B vs) (ψs := mem)) hPushSplit
    have hD := Proof.applOrDistrib (Λ := smcAxioms) SMCOp.mkConfig
      (Context.head (φ := (pushBool bTrue vs).or (pushBool bFalse vs)) (ψs := mem))
    rw [Context.subst_head] at hM
    rw [Context.subst_head, Context.subst_head] at hD
    exact Proof.impTrans hM hD
  let ctrlTrue : SMCForm .ctrlStack := pdlSeq (ctrlAtom .popTrue) (cStmt s₁)
  let ctrlFalse : SMCForm .ctrlStack := pdlSeq (ctrlAtom .popFalse) (cStmt s₂)
  let ctrlBranch : SMCForm .ctrlStack := pdlUnion ctrlTrue ctrlFalse
  have hBranch (flag : Bool) (hBranchPost : SMCProof
      (((mkConfig vs mem).and (atBool .config flag B)).imp
        (pdlOp (if flag then cStmt s₁ else cStmt s₂) χ))) :
      SMCProof
        ((mkConfig (pushBool ((boolLit flag).and (atBool .bool flag B)) vs) mem).imp
          (pdlOp ctrlBranch χ)) := by
    let bFlag : SMCForm .bool := (boolLit flag).and (atBool .bool flag B)
    have hProjFlag : SMCProof (bFlag.imp (boolLit flag)) :=
      .prop (by intro v; simp only [bFlag, FormL.propEval_imp, FormL.propEval_and]; tauto)
    have hProjAt : SMCProof (bFlag.imp (atBool .bool flag B)) :=
      .prop (by intro v; simp only [bFlag, FormL.propEval_imp, FormL.propEval_and]; tauto)
    have hGetCfg :
        SMCProof
          ((mkConfig (pushBool bFlag vs) mem).imp (mkConfig (pushBool (boolLit flag) vs) mem)) :=
      Proof.applMono SMCOp.mkConfig Context.head
        (Proof.applMono SMCOp.pushBool Context.head hProjFlag)
    have hAtVal : SMCProof ((pushBool bFlag vs).imp (atBool .valStack flag B)) :=
      Proof.impTrans
        (Proof.applMono SMCOp.pushBool Context.head hProjAt)
        (.back SMCOp.pushBool (.ctNom flag) B _ Context.head)
    have hGetAt : SMCProof ((mkConfig (pushBool bFlag vs) mem).imp (atBool .config flag B)) :=
      Proof.impTrans
        (Proof.applMono SMCOp.mkConfig Context.head hAtVal)
        (.back SMCOp.mkConfig (.ctNom flag) B _ Context.head)
    let popCtrl : SMCForm .ctrlStack := ctrlAtom (if flag then .popTrue else .popFalse)
    let stmtCtrl : SMCForm .ctrlStack := if flag then cStmt s₁ else cStmt s₂
    have hPop : SMCProof ((mkConfig (pushBool (boolLit flag) vs) mem).imp
        (pdlOp popCtrl (mkConfig vs mem))) := by
      cases flag
      · exact ofAxiom (.aPopFalse vs mem)
      · exact ofAxiom (.aPopTrue vs mem)
    have hBoth :
        SMCProof
          ((mkConfig (pushBool bFlag vs) mem).imp
            ((atBool .config flag B).and (pdlOp popCtrl (mkConfig vs mem)))) :=
      Proof.impAnd hGetAt (Proof.impTrans hGetCfg hPop)
    have hPushed :
        SMCProof
          (((atBool .config flag B).and (pdlOp popCtrl (mkConfig vs mem))).imp
            (pdlOp popCtrl ((mkConfig vs mem).and (atBool .config flag B)))) :=
      Proof.atApplPush SMCOp.pdlOp (.ctNom flag) B (Context.tail (χ := popCtrl) Context.refl)
    have hRunStmt :
        SMCProof
          ((pdlOp popCtrl ((mkConfig vs mem).and (atBool .config flag B))).imp
            (pdlOp popCtrl (pdlOp stmtCtrl χ))) :=
      pdlOpMono hBranchPost
    have hSeq :
        SMCProof ((pdlOp popCtrl (pdlOp stmtCtrl χ)).imp (pdlOp (pdlSeq popCtrl stmtCtrl) χ)) :=
      ofAxiom (.aPDLSeq popCtrl stmtCtrl χ)
    have hUnion :
        SMCProof ((pdlOp (pdlSeq popCtrl stmtCtrl) χ).imp (pdlOp ctrlBranch χ)) := by
      cases flag
      · exact ofAxiom (.aPDLUnionR ctrlTrue ctrlFalse hs₁ χ)
      · exact ofAxiom (.aPDLUnionL ctrlTrue ctrlFalse hs₂ χ)
    exact Proof.impTrans hBoth
      (Proof.impTrans hPushed (Proof.impTrans hRunStmt (Proof.impTrans hSeq hUnion)))
  have hAfterB :
      SMCProof ((mkConfig (pushBool B vs) mem).imp (pdlOp ctrlBranch χ)) :=
    Proof.impTrans hCfgSplit (Proof.orElim (hBranch true h2) (hBranch false h3))
  exact Proof.impTrans h1
    (Proof.impTrans (pdlOpMono hAfterB)
      (Proof.impTrans (ofAxiom (.aPDLSeq (cBExp b) ctrlBranch χ))
        (ofAxiom (.aIfDecomp b s₁ s₂ χ))))

/-- Correctness of the variable-swap program `swapPgm x y aux` (`swapCorrect`, Section 4.2). -/
def swapCorrect {vs : SMCForm .valStack} {mem : SMCForm .mem}
    {x y aux : String} {xn yn : ℕ}
    (neq1 : y ≠ x) (neq2 : y ≠ aux) (neq3 : x ≠ aux) :
    SMCProof
      ((mkConfig vs (setMem (setMem mem (varLit y) (natLit yn)) (varLit x) (natLit xn))).imp
        (pdlOp (cStmt (swapPgm (varLit x) (varLit y) (varLit aux)))
          (mkConfig vs
            (setMem (setMem (setMem mem (varLit x) (natLit yn)) (varLit aux) (natLit xn))
              (varLit y) (natLit xn))))) := by
  let m0 := setMem (setMem mem (varLit y) (natLit yn)) (varLit x) (natLit xn)
  let m1 := setMem m0 (varLit aux) (natLit xn)
  let m1' := setMem (setMem (setMem mem (varLit x) (natLit xn)) (varLit aux) (natLit xn))
    (varLit y) (natLit yn)
  have hm1 : SMCProof (m1.imp m1') := by
    have s1 : SMCProof (m1.imp
        (setMem (setMem (setMem mem (varLit x) (natLit xn)) (varLit y) (natLit yn))
          (varLit aux) (natLit xn))) :=
      setMemMono (ofAxiom (.aMemSwap mem y x neq1 yn xn))
    exact Proof.impTrans s1
      (ofAxiom (.aMemSwap (setMem mem (varLit x) (natLit xn)) y aux neq2 yn xn))
  have hStep1 :
      SMCProof
        ((mkConfig vs m0).imp
          (pdlOp (cStmt (assignStmt (varLit aux) (var2AExp (varLit x)))) (mkConfig vs m1'))) :=
    Proof.impTrans (assignVarRule aux x xn) (pdlOpMono (mkConfigMemMono hm1))
  let m2 := setMem m1' (varLit x) (natLit yn)
  let m2' := setMem (setMem (setMem mem (varLit y) (natLit yn)) (varLit x) (natLit yn))
    (varLit aux) (natLit xn)
  have hm2 : SMCProof (m2.imp m2') := by
    have s1 : SMCProof (m2.imp
        (setMem (setMem (setMem (setMem mem (varLit x) (natLit xn)) (varLit aux) (natLit xn))
          (varLit x) (natLit yn)) (varLit y) (natLit yn))) :=
      ofAxiom (.aMemSwap _ y x neq1 yn yn)
    have s2 : SMCProof
        ((setMem (setMem (setMem mem (varLit x) (natLit xn)) (varLit aux) (natLit xn))
            (varLit x) (natLit yn)).imp
          (setMem (setMem (setMem mem (varLit x) (natLit xn)) (varLit x) (natLit yn))
            (varLit aux) (natLit xn))) :=
      ofAxiom (.aMemSwap _ aux x neq3.symm xn yn)
    have s3 : SMCProof
        ((setMem (setMem (setMem mem (varLit x) (natLit xn)) (varLit x) (natLit yn))
            (varLit aux) (natLit xn)).imp
          (setMem (setMem mem (varLit x) (natLit yn)) (varLit aux) (natLit xn))) :=
      setMemMono (ofAxiom (.aMemOverwrite mem x xn yn))
    have s4 : SMCProof
        ((setMem (setMem (setMem mem (varLit x) (natLit yn)) (varLit aux) (natLit xn))
            (varLit y) (natLit yn)).imp
          (setMem (setMem (setMem mem (varLit x) (natLit yn)) (varLit y) (natLit yn))
            (varLit aux) (natLit xn))) :=
      ofAxiom (.aMemSwap _ aux y neq2.symm xn yn)
    have s5 : SMCProof
        ((setMem (setMem (setMem mem (varLit x) (natLit yn)) (varLit y) (natLit yn))
            (varLit aux) (natLit xn)).imp m2') :=
      setMemMono (ofAxiom (.aMemSwap mem x y neq1.symm yn yn))
    exact Proof.impTrans s1 (Proof.impTrans (setMemMono (Proof.impTrans s2 s3))
      (Proof.impTrans s4 s5))
  have hStep2 :
      SMCProof
        ((mkConfig vs m1').imp
          (pdlOp (cStmt (assignStmt (varLit x) (var2AExp (varLit y)))) (mkConfig vs m2'))) :=
    Proof.impTrans (assignVarRule x y yn) (pdlOpMono (mkConfigMemMono hm2))
  let m3 := setMem m2' (varLit y) (natLit xn)
  let mFinal := setMem (setMem (setMem mem (varLit x) (natLit yn)) (varLit aux) (natLit xn))
    (varLit y) (natLit xn)
  have hm3 : SMCProof (m3.imp mFinal) := by
    have s1 : SMCProof (m3.imp
        (setMem (setMem (setMem (setMem mem (varLit y) (natLit yn)) (varLit x) (natLit yn))
          (varLit y) (natLit xn)) (varLit aux) (natLit xn))) :=
      ofAxiom (.aMemSwap _ aux y neq2.symm xn xn)
    have s2 : SMCProof
        ((setMem (setMem (setMem mem (varLit y) (natLit yn)) (varLit x) (natLit yn))
            (varLit y) (natLit xn)).imp
          (setMem (setMem (setMem mem (varLit y) (natLit yn)) (varLit y) (natLit xn))
            (varLit x) (natLit yn))) :=
      ofAxiom (.aMemSwap _ x y neq1.symm yn xn)
    have s3 : SMCProof
        ((setMem (setMem (setMem mem (varLit y) (natLit yn)) (varLit y) (natLit xn))
            (varLit x) (natLit yn)).imp
          (setMem (setMem mem (varLit y) (natLit xn)) (varLit x) (natLit yn))) :=
      setMemMono (ofAxiom (.aMemOverwrite mem y yn xn))
    have s4 : SMCProof
        ((setMem (setMem mem (varLit y) (natLit xn)) (varLit x) (natLit yn)).imp
          (setMem (setMem mem (varLit x) (natLit yn)) (varLit y) (natLit xn))) :=
      ofAxiom (.aMemSwap mem y x neq1 xn yn)
    have s5 : SMCProof
        ((setMem (setMem (setMem mem (varLit x) (natLit yn)) (varLit y) (natLit xn))
            (varLit aux) (natLit xn)).imp mFinal) :=
      ofAxiom (.aMemSwap _ y aux neq2 xn xn)
    exact Proof.impTrans s1
      (Proof.impTrans (setMemMono (Proof.impTrans s2 (Proof.impTrans s3 s4))) s5)
  have hStep3 :
      SMCProof
        ((mkConfig vs m2').imp
          (pdlOp (cStmt (assignStmt (varLit y) (var2AExp (varLit aux)))) (mkConfig vs mFinal))) :=
    Proof.impTrans (assignVarRule y aux xn) (pdlOpMono (mkConfigMemMono hm3))
  exact seqRule hStep1 (seqRule hStep2 hStep3)

private def incrementMaxCondProof {vs : SMCForm .valStack} {mem : SMCForm .mem}
    {x y : String} (neq1 : x ≠ y) :
    let mInit := setMem (setMem mem (varLit x) (natLit 0)) (varLit y) (natLit 2)
    let mAfterIncSwap := setMem (setMem mem (varLit y) (natLit 3)) (varLit x) (natLit 0)
    SMCProof
      ((mkConfig vs mInit).imp
        (pdlOp (cBExp (leBExp (var2AExp (varLit x)) (preInc (varLit y))))
          (mkConfig (pushBool (boolLit true) vs) mAfterIncSwap))) := by
  let mInit := setMem (setMem mem (varLit x) (natLit 0)) (varLit y) (natLit 2)
  let mInitSwap := setMem (setMem mem (varLit y) (natLit 2)) (varLit x) (natLit 0)
  let mAfterInc := setMem (setMem mem (varLit x) (natLit 0)) (varLit y) (natLit 3)
  let mAfterIncSwap := setMem (setMem mem (varLit y) (natLit 3)) (varLit x) (natLit 0)
  have h1 : SMCProof ((mkConfig vs mInit).imp (mkConfig vs mInitSwap)) :=
    mkConfigMemMono (ofAxiom (.aMemSwap mem x y neq1 0 2))
  have h2 :
      SMCProof
        ((mkConfig vs mInitSwap).imp
          (pdlOp (cAExp (var2AExp (varLit x)))
            (mkConfig (pushNat (natLit 0) vs) mInit))) :=
    Proof.impTrans
      (ofAxiom (.aVarAExp vs (setMem mem (varLit y) (natLit 2)) x 0))
      (pdlOpMono (mkConfigMemMono (ofAxiom (.aMemSwap mem y x neq1.symm 2 0))))
  have h3 :
      SMCProof
        ((mkConfig (pushNat (natLit 0) vs) mInit).imp
          (pdlOp (cAExp (preInc (varLit y)))
            (mkConfig (pushNat (natLit 3) (pushNat (natLit 0) vs)) mAfterInc))) :=
    ofAxiom (.aPreInc (pushNat (natLit 0) vs) (setMem mem (varLit x) (natLit 0)) y 2)
  have h4 :
      SMCProof
        ((mkConfig (pushNat (natLit 3) (pushNat (natLit 0) vs)) mAfterInc).imp
          (pdlOp (ctrlAtom .leOp)
            (mkConfig (pushBool (boolLit true) vs) mAfterIncSwap))) :=
    Proof.impTrans
      (ofAxiom (.aLeOp vs mAfterInc 0 3))
      (pdlOpMono (mkConfigMemMono (ofAxiom (.aMemSwap mem x y neq1 0 3))))
  exact Proof.impTrans h1
    (Proof.impTrans h2
      (Proof.impTrans (pdlOpMono (Proof.impTrans h3 (pdlOpMono h4)))
        (ofAxiom (.aLeBExp (var2AExp (varLit x)) (preInc (varLit y)) _))))

/-- Correctness of `incrementMax x y aux` starting from `x ↦ 0, y ↦ 2` (Section 4.2, tracking
the mutated auxiliary variable `aux ↦ 0` explicitly in the post-state). -/
def incrementMaxCorrect {vs : SMCForm .valStack} {mem : SMCForm .mem}
    {x y aux : String} (neq1 : x ≠ y) (neq2 : y ≠ aux) (neq3 : x ≠ aux) :
    SMCProof
      ((mkConfig vs (setMem (setMem mem (varLit x) (natLit 0)) (varLit y) (natLit 2))).imp
        (pdlOp (cStmt (incrementMax (varLit x) (varLit y) (varLit aux)))
          (mkConfig vs
            (setMem (setMem (setMem mem (varLit x) (natLit 3)) (varLit aux) (natLit 0))
              (varLit y) (natLit 0))))) := by
  let mAfterIncSwap := setMem (setMem mem (varLit y) (natLit 3)) (varLit x) (natLit 0)
  let mFinal := setMem (setMem (setMem mem (varLit x) (natLit 3)) (varLit aux) (natLit 0))
    (varLit y) (natLit 0)
  have hCond := incrementMaxCondProof (vs := vs) (mem := mem) neq1
  have hTrue :
      SMCProof
        (((mkConfig vs mAfterIncSwap).and (atBool .config true (boolLit true))).imp
          (pdlOp (cStmt (swapPgm (varLit x) (varLit y) (varLit aux))) (mkConfig vs mFinal))) :=
    Proof.impTrans
      (.prop (by intro v; simp only [FormL.propEval_imp, FormL.propEval_and]; tauto))
      (swapCorrect neq1.symm neq2 neq3)
  have hFalse :
      SMCProof
        (((mkConfig vs mAfterIncSwap).and (atBool .config false (boolLit true))).imp
          (pdlOp (cStmt skipStmt) (mkConfig vs mFinal))) :=
    .mp
      (.prop (by
        intro v
        simp only [FormL.propEval_imp, FormL.propEval_and, FormL.propEval_neg]
        tauto))
      (ofAxiom .aBoolDistinct)
  exact conditional hCond hTrue hFalse

/-- When the initial memory already binds `aux ↦ 0`, `incrementMax x y aux` transitions from
`set(set(mem', x, 0), y, 2)` to `set(set(mem', x, 3), y, 0)` where `mem' = set(mem, aux, 0)`. -/
def ifCorrOfAuxZero {vs : SMCForm .valStack} {mem : SMCForm .mem}
    {x y aux : String} (neq1 : x ≠ y) (neq2 : y ≠ aux) (neq3 : x ≠ aux) :
    let mem' := setMem mem (varLit aux) (natLit 0)
    SMCProof
      ((mkConfig vs (setMem (setMem mem' (varLit x) (natLit 0)) (varLit y) (natLit 2))).imp
        (pdlOp (cStmt (incrementMax (varLit x) (varLit y) (varLit aux)))
          (mkConfig vs (setMem (setMem mem' (varLit x) (natLit 3)) (varLit y) (natLit 0))))) := by
  intro mem'
  have hMain := incrementMaxCorrect (vs := vs) (mem := mem') neq1 neq2 neq3
  have hClean :
      SMCProof
        ((setMem (setMem (setMem mem' (varLit x) (natLit 3)) (varLit aux) (natLit 0))
            (varLit y) (natLit 0)).imp
          (setMem (setMem mem' (varLit x) (natLit 3)) (varLit y) (natLit 0))) := by
    have s1 :
        SMCProof
          ((setMem (setMem mem' (varLit x) (natLit 3)) (varLit aux) (natLit 0)).imp
            (setMem (setMem mem' (varLit aux) (natLit 0)) (varLit x) (natLit 3))) :=
      ofAxiom (.aMemSwap mem' x aux neq3 3 0)
    have s2 :
        SMCProof
          ((setMem (setMem mem' (varLit aux) (natLit 0)) (varLit x) (natLit 3)).imp
            (setMem mem' (varLit x) (natLit 3))) :=
      setMemMono (ofAxiom (.aMemOverwrite mem aux 0 0))
    exact setMemMono (Proof.impTrans s1 s2)
  exact Proof.impTrans hMain (pdlOpMono (mkConfigMemMono hClean))

/-! ### Concrete Sound Plotkin SMC Kripke Frame -/

/-- Value stack entries (natural numbers or booleans). -/
abbrev SemVal : Type := ℕ ⊕ Bool

/-- Semantic machine configuration: value stack and memory function `String → ℕ`. -/
abbrev SemConfig : Type := List SemVal × (String → ℕ)

/-- Big-step operational transition relation for SMC control stacks on `SemConfig`. -/
inductive SemExec : SemCtrl → SemConfig → SemConfig → Prop
  /-- Pop `true` from the value stack. -/
  | popTrue (vs : List SemVal) (m : String → ℕ) :
      SemExec (.atom .popTrue) (Sum.inr true :: vs, m) (vs, m)
  /-- Pop `false` from the value stack. -/
  | popFalse (vs : List SemVal) (m : String → ℕ) :
      SemExec (.atom .popFalse) (Sum.inr false :: vs, m) (vs, m)
  /-- Pop `n₂`, `n₁` and push `decide (n₁ ≤ n₂)`. -/
  | leOp (vs : List SemVal) (m : String → ℕ) (n₁ n₂ : ℕ) :
      SemExec (.atom .leOp)
        (Sum.inl n₂ :: Sum.inl n₁ :: vs, m)
        (Sum.inr (decide (n₁ ≤ n₂)) :: vs, m)
  /-- Push the current memory value of `x`. -/
  | var (vs : List SemVal) (m : String → ℕ) (x : String) :
      SemExec (.var x) (vs, m) (Sum.inl (m x) :: vs, m)
  /-- Pop `n` and update memory at `x`. -/
  | store (vs : List SemVal) (m : String → ℕ) (x : String) (n : ℕ) :
      SemExec (.store x) (Sum.inl n :: vs, m) (vs, Function.update m x n)
  /-- Evaluate natural literal. -/
  | aexpNat (vs : List SemVal) (m : String → ℕ) (n : ℕ) :
      SemExec (.aexp (.nat n)) (vs, m) (Sum.inl n :: vs, m)
  /-- Evaluate variable arithmetic expression. -/
  | aexpVar (vs : List SemVal) (m : String → ℕ) (x : String) :
      SemExec (.aexp (.var x)) (vs, m) (Sum.inl (m x) :: vs, m)
  /-- Evaluate side-effecting prefix increment `++x`. -/
  | aexpPreInc (vs : List SemVal) (m : String → ℕ) (x : String) :
      SemExec (.aexp (.preInc x)) (vs, m)
        (Sum.inl (m x + 1) :: vs, Function.update m x (m x + 1))
  /-- Evaluate boolean literal. -/
  | bexpBool (vs : List SemVal) (m : String → ℕ) (b : Bool) :
      SemExec (.bexp (.bool b)) (vs, m) (Sum.inr b :: vs, m)
  /-- Evaluate arithmetic inequality `e₁ <= e₂`. -/
  | bexpLe {e₁ e₂ : SemAExp} {c₁ c₂ c₃ c₄ : SemConfig} :
      SemExec (.aexp e₁) c₁ c₂ → SemExec (.aexp e₂) c₂ c₃ →
      SemExec (.atom .leOp) c₃ c₄ → SemExec (.bexp (.le e₁ e₂)) c₁ c₄
  /-- Execute `skip`. -/
  | stmtSkip (c : SemConfig) :
      SemExec (.stmt .skip) c c
  /-- Execute assignment `x := e`. -/
  | stmtAssign {x : String} {e : SemAExp} {c₁ c₂ c₃ : SemConfig} :
      SemExec (.aexp e) c₁ c₂ → SemExec (.store x) c₂ c₃ →
      SemExec (.stmt (.assign x e)) c₁ c₃
  /-- Execute sequential composition `s₁ ; s₂`. -/
  | stmtSeq {s₁ s₂ : SemStmt} {c₁ c₂ c₃ : SemConfig} :
      SemExec (.stmt s₁) c₁ c₂ → SemExec (.stmt s₂) c₂ c₃ →
      SemExec (.stmt (.seq s₁ s₂)) c₁ c₃
  /-- Execute conditional via `b`, then either `popTrue; s₁` or `popFalse; s₂`. -/
  | stmtIte {b : SemBExp} {s₁ s₂ : SemStmt} {c₁ c₂ : SemConfig} :
      SemExec
        (.seq (.bexp b)
          (.union (.seq (.atom .popTrue) (.stmt s₁)) (.seq (.atom .popFalse) (.stmt s₂))))
        c₁ c₂ →
      SemExec (.stmt (.ite b s₁ s₂)) c₁ c₂
  /-- Execute `while b do s` via zero or more true iterations followed by a false exit. -/
  | stmtWhile {b : SemBExp} {s : SemStmt} {c₁ c₂ : SemConfig} :
      SemExec
        (.seq (.star (.seq (.bexp b) (.seq (.atom .popTrue) (.stmt s))))
          (.seq (.bexp b) (.atom .popFalse)))
        c₁ c₂ →
      SemExec (.stmt (.whileLoop b s)) c₁ c₂
  /-- PDL left union branch. -/
  | unionL {α β : SemCtrl} {c₁ c₂ : SemConfig} :
      SemExec α c₁ c₂ → SemExec (.union α β) c₁ c₂
  /-- PDL right union branch. -/
  | unionR {α β : SemCtrl} {c₁ c₂ : SemConfig} :
      SemExec β c₁ c₂ → SemExec (.union α β) c₁ c₂
  /-- PDL sequential composition. -/
  | seq {α β : SemCtrl} {c₁ c₂ c₃ : SemConfig} :
      SemExec α c₁ c₂ → SemExec β c₂ c₃ → SemExec (.seq α β) c₁ c₃
  /-- PDL Kleene star reflexivity. -/
  | starRefl (α : SemCtrl) (c : SemConfig) :
      SemExec (.star α) c c
  /-- PDL Kleene star step. -/
  | starStep {α : SemCtrl} {c₁ c₂ c₃ : SemConfig} :
      SemExec α c₁ c₂ → SemExec (.star α) c₂ c₃ → SemExec (.star α) c₁ c₃

/-- World family of the standard Plotkin SMC Kripke frame. -/
@[expose, reducible] def smcWorld : SMCSort → Type
  | .nat => ℕ
  | .bool => Bool
  | .var => String
  | .aexp => SemAExp
  | .bexp => SemBExp
  | .stmt => SemStmt
  | .valStack => List SemVal
  | .mem => String → ℕ
  | .ctrlStack => SemCtrl
  | .config => SemConfig

/-- Concrete Plotkin SMC Kripke frame interpreting every SMC sort and polyadic operator. -/
abbrev smcStandardFrame : Frame.{0, 0} smcSig where
  W := smcWorld
  wNonempty
    | .nat => ⟨0⟩
    | .bool => ⟨false⟩
    | .var => ⟨""⟩
    | .aexp => ⟨.nat 0⟩
    | .bexp => ⟨.bool false⟩
    | .stmt => ⟨.skip⟩
    | .valStack => ⟨[]⟩
    | .mem => ⟨fun _ ↦ 0⟩
    | .ctrlStack => ⟨.stmt .skip⟩
    | .config => ⟨([], fun _ ↦ 0)⟩
  R := fun {_ _} op ↦
    match op with
    | .plusNat => { p | p.1 = p.2.1 + p.2.2 }
    | .leNat => { p | p.1 = decide (p.2.1 ≤ p.2.2) }
    | .nat2AExp => { p | p.1 = .nat p.2 }
    | .var2AExp => { p | p.1 = .var p.2 }
    | .preInc => { p | p.1 = .preInc p.2 }
    | .bool2BExp => { p | p.1 = .bool p.2 }
    | .leBExp => { p | p.1 = .le p.2.1 p.2.2 }
    | .assignStmt => { p | p.1 = .assign p.2.1 p.2.2 }
    | .iteStmt => { p | p.1 = .ite p.2.1 p.2.2.1 p.2.2.2 }
    | .whileStmt => { p | p.1 = .whileLoop p.2.1 p.2.2 }
    | .seqStmt => { p | p.1 = .seq p.2.1 p.2.2 }
    | .pushNat => { p | p.1 = Sum.inl p.2.1 :: p.2.2 }
    | .pushBool => { p | p.1 = Sum.inr p.2.1 :: p.2.2 }
    | .setMem => { p | p.1 = Function.update p.2.1 p.2.2.1 p.2.2.2 }
    | .cStmt => { p | p.1 = .stmt p.2 }
    | .cAExp => { p | p.1 = .aexp p.2 }
    | .cBExp => { p | p.1 = .bexp p.2 }
    | .cVar => { p | p.1 = .var p.2 }
    | .cStore => { p | p.1 = .store p.2 }
    | .pdlUnion => { p | p.1 = .union p.2.1 p.2.2 }
    | .pdlSeq => { p | p.1 = .seq p.2.1 p.2.2 }
    | .pdlStar => { p | p.1 = .star p.2 }
    | .mkConfig => { p | p.1 = (p.2.1, p.2.2) }
    | .pdlOp => { p | SemExec p.2.1 p.1 p.2.2 }
  ctVal := fun {s} c ↦
    match s, c with
    | .nat, n => n
    | .bool, b => b
    | .var, x => x
    | .stmt, () => .skip
    | .ctrlStack, a => .atom a

private theorem sat_isSMCTerm_exists
    (vp : ∀ {s : SMCSort}, smcSymbols.prop s → Set (smcStandardFrame.W s))
    (vn : ∀ {s : SMCSort}, smcSymbols.nom s → smcStandardFrame.W s)
    (g : Assignment smcSymbols smcStandardFrame) :
    ∀ {ss : List SMCSort} (φ : FormL smcSymbols ss), IsSMCTerm φ = true →
      ∃ w : WProd smcStandardFrame.W ss,
        Sat ({ fr := smcStandardFrame, valProp := vp, valNom := vn } :
          Model.{0, 0} smcSymbols) g φ w
  | _, .prop _, hφ => by cases hφ
  | _, .nom j, _ =>
    ⟨Model.evalNom ({ fr := smcStandardFrame, valProp := vp, valNom := vn } :
      Model.{0, 0} smcSymbols) j, rfl⟩
  | _, .svar x, _ => ⟨g _ x, rfl⟩
  | _, .neg _, hφ => by cases hφ
  | _, .or ψ₁ ψ₂, hφ => by
    simp only [IsSMCTerm, Bool.or_eq_true] at hφ
    rcases hφ with h₁ | h₂
    · obtain ⟨w, hw⟩ := sat_isSMCTerm_exists vp vn g ψ₁ h₁
      exact ⟨w, Or.inl hw⟩
    · obtain ⟨w, hw⟩ := sat_isSMCTerm_exists vp vn g ψ₂ h₂
      exact ⟨w, Or.inr hw⟩
  | _, .atNom _ _, hφ => by cases hφ
  | _, .bind _ _, hφ => by cases hφ
  | _, .cons φ₁ φ₂, hφ => by
    simp only [IsSMCTerm, Bool.and_eq_true] at hφ
    obtain ⟨w₁, hw₁⟩ := sat_isSMCTerm_exists vp vn g φ₁ hφ.1
    obtain ⟨w₂, hw₂⟩ := sat_isSMCTerm_exists vp vn g φ₂ hφ.2
    exact ⟨(w₁, w₂), hw₁, hw₂⟩
  | _, .appl op args, hφ => by
    have ih := sat_isSMCTerm_exists vp vn g args
    cases op with
    | pdlOp => cases hφ
    | plusNat => obtain ⟨w', hw'⟩ := ih hφ; exact ⟨w'.1 + w'.2, w', hw', rfl⟩
    | leNat => obtain ⟨w', hw'⟩ := ih hφ; exact ⟨decide (w'.1 ≤ w'.2), w', hw', rfl⟩
    | nat2AExp => obtain ⟨w', hw'⟩ := ih hφ; exact ⟨.nat w', w', hw', rfl⟩
    | var2AExp => obtain ⟨w', hw'⟩ := ih hφ; exact ⟨.var w', w', hw', rfl⟩
    | preInc => obtain ⟨w', hw'⟩ := ih hφ; exact ⟨.preInc w', w', hw', rfl⟩
    | bool2BExp => obtain ⟨w', hw'⟩ := ih hφ; exact ⟨.bool w', w', hw', rfl⟩
    | leBExp => obtain ⟨w', hw'⟩ := ih hφ; exact ⟨.le w'.1 w'.2, w', hw', rfl⟩
    | assignStmt => obtain ⟨w', hw'⟩ := ih hφ; exact ⟨.assign w'.1 w'.2, w', hw', rfl⟩
    | iteStmt => obtain ⟨w', hw'⟩ := ih hφ; exact ⟨.ite w'.1 w'.2.1 w'.2.2, w', hw', rfl⟩
    | whileStmt => obtain ⟨w', hw'⟩ := ih hφ; exact ⟨.whileLoop w'.1 w'.2, w', hw', rfl⟩
    | seqStmt => obtain ⟨w', hw'⟩ := ih hφ; exact ⟨.seq w'.1 w'.2, w', hw', rfl⟩
    | pushNat => obtain ⟨w', hw'⟩ := ih hφ; exact ⟨Sum.inl w'.1 :: w'.2, w', hw', rfl⟩
    | pushBool => obtain ⟨w', hw'⟩ := ih hφ; exact ⟨Sum.inr w'.1 :: w'.2, w', hw', rfl⟩
    | setMem =>
      obtain ⟨w', hw'⟩ := ih hφ
      exact ⟨Function.update w'.1 w'.2.1 w'.2.2, w', hw', rfl⟩
    | cStmt => obtain ⟨w', hw'⟩ := ih hφ; exact ⟨.stmt w', w', hw', rfl⟩
    | cAExp => obtain ⟨w', hw'⟩ := ih hφ; exact ⟨.aexp w', w', hw', rfl⟩
    | cBExp => obtain ⟨w', hw'⟩ := ih hφ; exact ⟨.bexp w', w', hw', rfl⟩
    | cVar => obtain ⟨w', hw'⟩ := ih hφ; exact ⟨.var w', w', hw', rfl⟩
    | cStore => obtain ⟨w', hw'⟩ := ih hφ; exact ⟨.store w', w', hw', rfl⟩
    | pdlUnion => obtain ⟨w', hw'⟩ := ih hφ; exact ⟨.union w'.1 w'.2, w', hw', rfl⟩
    | pdlSeq => obtain ⟨w', hw'⟩ := ih hφ; exact ⟨.seq w'.1 w'.2, w', hw', rfl⟩
    | pdlStar => obtain ⟨w', hw'⟩ := ih hφ; exact ⟨.star w', w', hw', rfl⟩
    | mkConfig => obtain ⟨w', hw'⟩ := ih hφ; exact ⟨(w'.1, w'.2), w', hw', rfl⟩

/-- Soundness and consistency of `smcAxioms`: every model based on `smcStandardFrame` belongs to
$Fr(\Lambda_{\mathrm{SMC}})$. -/
theorem smcStandardFrame_mem_frClass (M : Model.{0, 0} smcSymbols)
    (hfr : M.fr = smcStandardFrame) :
    M ∈ FrClass.{0, 0} smcAxioms := by
  intro s ψ hψ M' hfr' g w
  rcases hψ with ⟨hAx⟩
  have hEqFr : M'.fr = smcStandardFrame := hfr'.trans hfr
  rcases M' with ⟨fr', vp', vn'⟩
  dsimp only at hEqFr
  subst hEqFr
  cases hAx with
  | aPlusNat n₁ n₂ =>
    rw [Sat.iff_iff]
    simp only [plusNat, natLit, Sat.appl_iff, Sat.cons_iff, Sat.nom_iff]
    refine ⟨fun ⟨⟨a, b⟩, ⟨ha, hb⟩, hr⟩ ↦ ?_, fun hw ↦ ⟨(n₁, n₂), ⟨rfl, rfl⟩, hw⟩⟩
    simp only [smcStandardFrame] at ha hb
    change w = a + b at hr; rw [hr, ha, hb]; rfl
  | aLeNat n₁ n₂ =>
    rw [Sat.iff_iff]
    simp only [leNat, natLit, boolLit, Sat.appl_iff, Sat.cons_iff, Sat.nom_iff]
    refine ⟨fun ⟨⟨a, b⟩, ⟨ha, hb⟩, hr⟩ ↦ ?_, fun hw ↦ ⟨(n₁, n₂), ⟨rfl, rfl⟩, hw⟩⟩
    simp only [smcStandardFrame] at ha hb
    change w = decide (a ≤ b) at hr; rw [hr, ha, hb]; rfl
  | aBoolDichotomy B =>
    simp only [boolLit, atBool, Sat.imp_iff, Sat.or_iff, Sat.and_iff, Sat.nom_iff, Sat.atNom_iff]
    intro hB; cases w <;> [exact Or.inr ⟨rfl, hB⟩; exact Or.inl ⟨rfl, hB⟩]
  | aBoolDistinct =>
    simp only [boolLit, atBool, Sat.neg_iff, Sat.atNom_iff, Sat.nom_iff]
    exact Bool.false_ne_true
  | aId vs mem x n =>
    rw [Sat.imp_iff]; intro hCfg
    simp only [mkConfig, setMem, varLit, natLit, Sat.appl_iff, Sat.cons_iff, Sat.nom_iff] at hCfg
    obtain ⟨⟨vsW, mW⟩, ⟨hvs, ⟨⟨m₀, xW, nW⟩, ⟨hm₀, hx, hn⟩, hmEq⟩⟩, hwEq⟩ := hCfg
    simp only [smcStandardFrame] at hx hn
    change mW = Function.update m₀ xW nW at hmEq; change w = (vsW, mW) at hwEq
    subst xW nW hmEq hwEq
    simp only [pdlOp, cVar, mkConfig, pushNat, setMem, varLit, natLit, Sat.appl_iff,
      Sat.cons_iff, Sat.nom_iff]
    refine ⟨(.var x, (Sum.inl n :: vsW, Function.update m₀ x n)), ⟨⟨x, rfl, rfl⟩,
      ⟨(Sum.inl n :: vsW, Function.update m₀ x n),
        ⟨⟨(n, vsW), ⟨rfl, hvs⟩, rfl⟩, ⟨(m₀, x, n), ⟨hm₀, rfl, rfl⟩, rfl⟩⟩, rfl⟩⟩, ?_⟩
    change SemExec (.var x) (vsW, Function.update m₀ x n)
      (Sum.inl n :: vsW, Function.update m₀ x n)
    simpa only [Function.update_self] using SemExec.var vsW (Function.update m₀ x n) x
  | aVarAExp vs mem x n =>
    rw [Sat.imp_iff]; intro hCfg
    simp only [mkConfig, setMem, varLit, natLit, Sat.appl_iff, Sat.cons_iff, Sat.nom_iff] at hCfg
    obtain ⟨⟨vsW, mW⟩, ⟨hvs, ⟨⟨m₀, xW, nW⟩, ⟨hm₀, hx, hn⟩, hmEq⟩⟩, hwEq⟩ := hCfg
    simp only [smcStandardFrame] at hx hn
    change mW = Function.update m₀ xW nW at hmEq; change w = (vsW, mW) at hwEq
    subst xW nW hmEq hwEq
    simp only [pdlOp, cAExp, var2AExp, mkConfig, pushNat, setMem, varLit, natLit, Sat.appl_iff,
      Sat.cons_iff, Sat.nom_iff]
    refine ⟨(.aexp (.var x), (Sum.inl n :: vsW, Function.update m₀ x n)),
      ⟨⟨.var x, ⟨x, rfl, rfl⟩, rfl⟩,
      ⟨(Sum.inl n :: vsW, Function.update m₀ x n),
        ⟨⟨(n, vsW), ⟨rfl, hvs⟩, rfl⟩, ⟨(m₀, x, n), ⟨hm₀, rfl, rfl⟩, rfl⟩⟩, rfl⟩⟩, ?_⟩
    change SemExec (.aexp (.var x)) (vsW, Function.update m₀ x n)
      (Sum.inl n :: vsW, Function.update m₀ x n)
    simpa only [Function.update_self] using SemExec.aexpVar vsW (Function.update m₀ x n) x
  | aPreInc vs mem x n =>
    rw [Sat.imp_iff]; intro hCfg
    simp only [mkConfig, setMem, varLit, natLit, Sat.appl_iff, Sat.cons_iff, Sat.nom_iff] at hCfg
    obtain ⟨⟨vsW, mW⟩, ⟨hvs, ⟨⟨m₀, xW, nW⟩, ⟨hm₀, hx, hn⟩, hmEq⟩⟩, hwEq⟩ := hCfg
    simp only [smcStandardFrame] at hx hn
    change mW = Function.update m₀ xW nW at hmEq; change w = (vsW, mW) at hwEq
    subst xW nW hmEq hwEq
    simp only [pdlOp, cAExp, preInc, mkConfig, pushNat, setMem, varLit, natLit, Sat.appl_iff,
      Sat.cons_iff, Sat.nom_iff]
    refine ⟨(.aexp (.preInc x), (Sum.inl (n + 1) :: vsW, Function.update m₀ x (n + 1))),
      ⟨⟨.preInc x, ⟨x, rfl, rfl⟩, rfl⟩,
      ⟨(Sum.inl (n + 1) :: vsW, Function.update m₀ x (n + 1)),
        ⟨⟨(n + 1, vsW), ⟨rfl, hvs⟩, rfl⟩, ⟨(m₀, x, n + 1), ⟨hm₀, rfl, rfl⟩, rfl⟩⟩, rfl⟩⟩, ?_⟩
    change SemExec (.aexp (.preInc x)) (vsW, Function.update m₀ x n)
      (Sum.inl (n + 1) :: vsW, Function.update m₀ x (n + 1))
    simpa only [Function.update_self, Function.update_idem] using
      SemExec.aexpPreInc vsW (Function.update m₀ x n) x
  | aLeOp vs mem n₁ n₂ =>
    rw [Sat.imp_iff]; intro hCfg
    simp only [mkConfig, pushNat, natLit, Sat.appl_iff, Sat.cons_iff, Sat.nom_iff] at hCfg
    obtain ⟨⟨vsW, mW⟩, ⟨⟨⟨a₂, vs₁⟩, ⟨ha₂, ⟨⟨a₁, vs₀⟩, ⟨ha₁, hvs₀⟩, hvs₁⟩⟩, hvsW⟩, hmW⟩, hwEq⟩ :=
      hCfg
    simp only [smcStandardFrame] at ha₁ ha₂
    change vs₁ = Sum.inl a₁ :: vs₀ at hvs₁; change vsW = Sum.inl a₂ :: vs₁ at hvsW
    change w = (vsW, mW) at hwEq; subst a₁ a₂ hvs₁ hvsW hwEq
    simp only [pdlOp, ctrlAtom, mkConfig, pushBool, boolLit, Sat.appl_iff, Sat.cons_iff,
      Sat.nom_iff]
    exact ⟨(.atom .leOp, (Sum.inr (decide (n₁ ≤ n₂)) :: vs₀, mW)),
      ⟨rfl, ⟨(Sum.inr (decide (n₁ ≤ n₂)) :: vs₀, mW),
        ⟨⟨(decide (n₁ ≤ n₂), vs₀), ⟨rfl, hvs₀⟩, rfl⟩, hmW⟩, rfl⟩⟩,
      SemExec.leOp vs₀ mW n₁ n₂⟩
  | aLeBExp e₁ e₂ cfg =>
    rw [Sat.imp_iff]; intro h
    simp only [pdlOp, cAExp, ctrlAtom, cBExp, leBExp, Sat.appl_iff, Sat.cons_iff,
      Sat.nom_iff] at h ⊢
    obtain ⟨⟨c₁, cfg₁⟩, ⟨⟨e₁W, he₁, hc₁⟩,
      ⟨⟨c₂, cfg₂⟩, ⟨⟨e₂W, he₂, hc₂⟩, ⟨⟨c₃, cfg₃⟩, ⟨hc₃, hcfg₃⟩, hr₃⟩⟩, hr₂⟩⟩, hr₁⟩ := h
    simp only [smcStandardFrame] at hc₃
    change c₁ = .aexp e₁W at hc₁; change c₂ = .aexp e₂W at hc₂; subst hc₁ hc₂ hc₃
    exact ⟨(.bexp (.le e₁W e₂W), cfg₃),
      ⟨⟨.le e₁W e₂W, ⟨(e₁W, e₂W), ⟨he₁, he₂⟩, rfl⟩, rfl⟩, hcfg₃⟩, SemExec.bexpLe hr₁ hr₂ hr₃⟩
  | aStore vs mem x n =>
    rw [Sat.imp_iff]; intro hCfg
    simp only [mkConfig, pushNat, natLit, Sat.appl_iff, Sat.cons_iff, Sat.nom_iff] at hCfg
    obtain ⟨⟨vsW, mW⟩, ⟨⟨⟨a, vs₀⟩, ⟨ha, hvs₀⟩, hvsW⟩, hmW⟩, hwEq⟩ := hCfg
    simp only [smcStandardFrame] at ha
    change vsW = Sum.inl a :: vs₀ at hvsW; change w = (vsW, mW) at hwEq; subst a hvsW hwEq
    simp only [pdlOp, cStore, mkConfig, setMem, varLit, natLit, Sat.appl_iff, Sat.cons_iff,
      Sat.nom_iff]
    exact ⟨(.store x, (vs₀, Function.update mW x n)),
      ⟨⟨x, rfl, rfl⟩, ⟨(vs₀, Function.update mW x n),
        ⟨hvs₀, ⟨(mW, x, n), ⟨hmW, rfl, rfl⟩, rfl⟩⟩, rfl⟩⟩, SemExec.store vs₀ mW x n⟩
  | aAssign x e cfg =>
    rw [Sat.imp_iff]; intro h
    simp only [pdlOp, cAExp, cStore, cStmt, assignStmt, Sat.appl_iff, Sat.cons_iff] at h ⊢
    obtain ⟨⟨c₁, cfg₁⟩, ⟨⟨eW, he, hc₁⟩, ⟨⟨c₂, cfg₂⟩, ⟨⟨xW, hx, hc₂⟩, hcfg₂⟩, hr₂⟩⟩, hr₁⟩ := h
    change c₁ = .aexp eW at hc₁; change c₂ = .store xW at hc₂; subst hc₁ hc₂
    exact ⟨(.stmt (.assign xW eW), cfg₂),
      ⟨⟨.assign xW eW, ⟨(xW, eW), ⟨hx, he⟩, rfl⟩, rfl⟩, hcfg₂⟩, SemExec.stmtAssign hr₁ hr₂⟩
  | aSkip cfg =>
    rw [Sat.imp_iff]; intro h
    simp only [pdlOp, cStmt, skipStmt, Sat.appl_iff, Sat.cons_iff, Sat.nom_iff]
    exact ⟨(.stmt .skip, w), ⟨⟨.skip, rfl, rfl⟩, h⟩, SemExec.stmtSkip w⟩
  | aSeq s₁ s₂ cfg =>
    rw [Sat.imp_iff]; intro h
    simp only [pdlOp, cStmt, seqStmt, Sat.appl_iff, Sat.cons_iff] at h ⊢
    obtain ⟨⟨c₁, cfg₁⟩, ⟨⟨s₁W, hs₁, hc₁⟩, ⟨⟨c₂, cfg₂⟩, ⟨⟨s₂W, hs₂, hc₂⟩, hcfg₂⟩, hr₂⟩⟩, hr₁⟩ := h
    change c₁ = .stmt s₁W at hc₁; change c₂ = .stmt s₂W at hc₂; subst hc₁ hc₂
    exact ⟨(.stmt (.seq s₁W s₂W), cfg₂),
      ⟨⟨.seq s₁W s₂W, ⟨(s₁W, s₂W), ⟨hs₁, hs₂⟩, rfl⟩, rfl⟩, hcfg₂⟩, SemExec.stmtSeq hr₁ hr₂⟩
  | aPopTrue vs mem =>
    rw [Sat.imp_iff]; intro hCfg
    simp only [mkConfig, pushBool, boolLit, Sat.appl_iff, Sat.cons_iff, Sat.nom_iff] at hCfg
    obtain ⟨⟨vsW, mW⟩, ⟨⟨⟨bW, vs₀⟩, ⟨hb, hvs₀⟩, hvsW⟩, hmW⟩, hwEq⟩ := hCfg
    simp only [smcStandardFrame] at hb
    change vsW = Sum.inr bW :: vs₀ at hvsW; change w = (vsW, mW) at hwEq; subst hb hvsW hwEq
    simp only [pdlOp, ctrlAtom, mkConfig, Sat.appl_iff, Sat.cons_iff, Sat.nom_iff]
    exact ⟨(.atom .popTrue, (vs₀, mW)), ⟨rfl, ⟨(vs₀, mW), ⟨hvs₀, hmW⟩, rfl⟩⟩,
      SemExec.popTrue vs₀ mW⟩
  | aPopFalse vs mem =>
    rw [Sat.imp_iff]; intro hCfg
    simp only [mkConfig, pushBool, boolLit, Sat.appl_iff, Sat.cons_iff, Sat.nom_iff] at hCfg
    obtain ⟨⟨vsW, mW⟩, ⟨⟨⟨bW, vs₀⟩, ⟨hb, hvs₀⟩, hvsW⟩, hmW⟩, hwEq⟩ := hCfg
    simp only [smcStandardFrame] at hb
    change vsW = Sum.inr bW :: vs₀ at hvsW; change w = (vsW, mW) at hwEq; subst hb hvsW hwEq
    simp only [pdlOp, ctrlAtom, mkConfig, Sat.appl_iff, Sat.cons_iff, Sat.nom_iff]
    exact ⟨(.atom .popFalse, (vs₀, mW)), ⟨rfl, ⟨(vs₀, mW), ⟨hvs₀, hmW⟩, rfl⟩⟩,
      SemExec.popFalse vs₀ mW⟩
  | aPDLSeq α β cfg =>
    rw [Sat.imp_iff]; intro h
    simp only [pdlOp, pdlSeq, Sat.appl_iff, Sat.cons_iff] at h ⊢
    obtain ⟨⟨αW, cfg₁⟩, ⟨hα, ⟨⟨βW, cfg₂⟩, ⟨hβ, hcfg₂⟩, hr₂⟩⟩, hr₁⟩ := h
    exact ⟨(.seq αW βW, cfg₂), ⟨⟨(αW, βW), ⟨hα, hβ⟩, rfl⟩, hcfg₂⟩, SemExec.seq hr₁ hr₂⟩
  | aPDLUnionL α β hβ cfg =>
    rw [Sat.imp_iff]; intro h
    simp only [pdlOp, pdlUnion, Sat.appl_iff, Sat.cons_iff] at h ⊢
    obtain ⟨⟨αW, cfg₁⟩, ⟨hα, hcfg₁⟩, hr⟩ := h
    obtain ⟨βW, hβW⟩ := sat_isSMCTerm_exists vp' vn' g β hβ
    exact ⟨(.union αW βW, cfg₁), ⟨⟨(αW, βW), ⟨hα, hβW⟩, rfl⟩, hcfg₁⟩, SemExec.unionL hr⟩
  | aPDLUnionR α β hα cfg =>
    rw [Sat.imp_iff]; intro h
    simp only [pdlOp, pdlUnion, Sat.appl_iff, Sat.cons_iff] at h ⊢
    obtain ⟨⟨βW, cfg₁⟩, ⟨hβ, hcfg₁⟩, hr⟩ := h
    obtain ⟨αW, hαW⟩ := sat_isSMCTerm_exists vp' vn' g α hα
    exact ⟨(.union αW βW, cfg₁), ⟨⟨(αW, βW), ⟨hαW, hβ⟩, rfl⟩, hcfg₁⟩, SemExec.unionR hr⟩
  | aIfDecomp b s₁ s₂ cfg =>
    rw [Sat.imp_iff]; intro h
    simp only [pdlOp, pdlSeq, pdlUnion, cBExp, cStmt, ctrlAtom, iteStmt, Sat.appl_iff,
      Sat.cons_iff, Sat.nom_iff] at h ⊢
    obtain ⟨⟨ctrlW, cfg₁⟩, ⟨⟨⟨cBW, cBranch⟩, ⟨⟨bW, hbW, hcB⟩,
      ⟨⟨cTrue, cFalse⟩, ⟨⟨⟨pT, cS₁⟩, ⟨hpT, ⟨s₁W, hs₁W, hcS₁⟩⟩, hcTrue⟩,
        ⟨⟨pF, cS₂⟩, ⟨hpF, ⟨s₂W, hs₂W, hcS₂⟩⟩, hcFalse⟩⟩, hcBranch⟩⟩, hctrlW⟩, hcfg₁⟩, hr⟩ := h
    simp only [smcStandardFrame] at hpT hpF
    change cBW = .bexp bW at hcB; change cS₁ = .stmt s₁W at hcS₁; change cS₂ = .stmt s₂W at hcS₂
    change cTrue = .seq pT cS₁ at hcTrue; change cFalse = .seq pF cS₂ at hcFalse
    change cBranch = .union cTrue cFalse at hcBranch; change ctrlW = .seq cBW cBranch at hctrlW
    subst hpT hpF hcB hcS₁ hcS₂ hcTrue hcFalse hcBranch hctrlW
    exact ⟨(.stmt (.ite bW s₁W s₂W), cfg₁),
      ⟨⟨.ite bW s₁W s₂W, ⟨(bW, s₁W, s₂W), ⟨hbW, hs₁W, hs₂W⟩, rfl⟩, rfl⟩, hcfg₁⟩,
      SemExec.stmtIte hr⟩
  | aMemSwap mem x y hne n₁ n₂ =>
    rw [Sat.imp_iff]; intro h
    simp only [setMem, varLit, natLit, Sat.appl_iff, Sat.cons_iff, Sat.nom_iff] at h ⊢
    obtain ⟨⟨m₁, yW, n₂W⟩, ⟨⟨⟨m₀, xW, n₁W⟩, ⟨hm₀, hx, hn₁⟩, hm₁⟩, hy, hn₂⟩, hwEq⟩ := h
    simp only [smcStandardFrame] at hx hy hn₁ hn₂
    change m₁ = Function.update m₀ xW n₁W at hm₁; change w = Function.update m₁ yW n₂W at hwEq
    subst xW yW n₁W n₂W hm₁ hwEq
    refine ⟨(Function.update m₀ y n₂, x, n₁),
      ⟨⟨(m₀, y, n₂), ⟨hm₀, rfl, rfl⟩, rfl⟩, rfl, rfl⟩, ?_⟩
    exact Function.update_comm hne n₁ n₂ m₀
  | aMemOverwrite mem x n₁ n₂ =>
    rw [Sat.imp_iff]; intro h
    simp only [setMem, varLit, natLit, Sat.appl_iff, Sat.cons_iff, Sat.nom_iff] at h ⊢
    obtain ⟨⟨m₁, x₂W, n₂W⟩, ⟨⟨⟨m₀, x₁W, n₁W⟩, ⟨hm₀, hx₁, hn₁⟩, hm₁⟩, hx₂, hn₂⟩, hwEq⟩ := h
    simp only [smcStandardFrame] at hx₁ hx₂ hn₁ hn₂
    change m₁ = Function.update m₀ x₁W n₁W at hm₁; change w = Function.update m₁ x₂W n₂W at hwEq
    subst x₁W x₂W n₁W n₂W hm₁ hwEq
    refine ⟨(m₀, x, n₂), ⟨hm₀, rfl, rfl⟩, ?_⟩
    exact Function.update_idem n₁ n₂ m₀

/-- Semantic correctness of `swapPgm` on the standard Plotkin SMC frame, obtained by combining
`swapCorrect`, `smcStandardFrame_mem_frClass`, and Theorem 1 (`soundness`). -/
theorem swapCorrect_semantic {vs : SMCForm .valStack} {mem : SMCForm .mem}
    {x y aux : String} {xn yn : ℕ}
    (neq1 : y ≠ x) (neq2 : y ≠ aux) (neq3 : x ≠ aux)
    (M : Model.{0, 0} smcSymbols) (hfr : M.fr = smcStandardFrame) :
    ValidInModel M
      ((mkConfig vs (setMem (setMem mem (varLit y) (natLit yn)) (varLit x) (natLit xn))).imp
        (pdlOp (cStmt (swapPgm (varLit x) (varLit y) (varLit aux)))
          (mkConfig vs
            (setMem (setMem (setMem mem (varLit x) (natLit yn)) (varLit aux) (natLit xn))
              (varLit y) (natLit xn))))) :=
  soundness (swapCorrect neq1 neq2 neq3) M (smcStandardFrame_mem_frClass M hfr)

/-- Semantic correctness of `incrementMax` on the standard Plotkin SMC frame, obtained by combining
`incrementMaxCorrect`, `smcStandardFrame_mem_frClass`, and Theorem 1 (`soundness`). -/
theorem incrementMaxCorrect_semantic {vs : SMCForm .valStack} {mem : SMCForm .mem}
    {x y aux : String} (neq1 : x ≠ y) (neq2 : y ≠ aux) (neq3 : x ≠ aux)
    (M : Model.{0, 0} smcSymbols) (hfr : M.fr = smcStandardFrame) :
    ValidInModel M
      ((mkConfig vs (setMem (setMem mem (varLit x) (natLit 0)) (varLit y) (natLit 2))).imp
        (pdlOp (cStmt (incrementMax (varLit x) (varLit y) (varLit aux)))
          (mkConfig vs
            (setMem (setMem (setMem mem (varLit x) (natLit 3)) (varLit aux) (natLit 0))
              (varLit y) (natLit 0))))) :=
  soundness (incrementMaxCorrect neq1 neq2 neq3) M (smcStandardFrame_mem_frClass M hfr)

/-! ### Counterexamples for Unguarded Section 4.2 Statements -/

private abbrev smcCounterModel (m₀ : String → ℕ) (v₀ : String) : Model.{0, 0} smcSymbols where
  fr := smcStandardFrame
  valProp := fun _ ↦ ∅
  valNom := fun {s} _ ↦
    match s with
    | .nat => 0
    | .bool => false
    | .var => v₀
    | .aexp => .nat 0
    | .bexp => .bool false
    | .stmt => .skip
    | .valStack => []
    | .mem => m₀
    | .ctrlStack => .stmt .skip
    | .config => ([], m₀)

/-- Counterexample showing why `SMCAxiom.aPDLUnionL` requires the `IsSMCTerm` guard on `β`:
under Table 1 semantics, an unsatisfiable formula `β` makes `pdlUnion α β` and hence
`pdlOp (pdlUnion α β) cfg` unsatisfiable on `smcStandardFrame`. -/
theorem aPDLUnionL_unrestricted_unsound :
    let α : SMCForm .ctrlStack := cStmt skipStmt
    let β : SMCForm .ctrlStack := FormL.and (.prop "p") (.neg (.prop "p"))
    let cfg : SMCForm .config := .nom (.nom "cfg")
    ∃ M : Model.{0, 0} smcSymbols, M.fr = smcStandardFrame ∧
      ¬ ValidInModel M ((pdlOp α cfg).imp (pdlOp (pdlUnion α β) cfg)) := by
  let M := smcCounterModel (fun _ ↦ 0) ""
  refine ⟨M, rfl, fun hVal ↦ ?_⟩
  let g : Assignment smcSymbols smcStandardFrame := fun s _ ↦ (smcStandardFrame.wNonempty s).some
  have hAt := hVal g ([], fun _ ↦ 0)
  rw [Sat.imp_iff] at hAt
  have hLhs : Sat M g (pdlOp (cStmt skipStmt) (.nom (.nom "cfg"))) ([], fun _ ↦ 0) :=
    ⟨(.stmt .skip, ([], fun _ ↦ 0)), ⟨⟨.skip, rfl, rfl⟩, rfl⟩, SemExec.stmtSkip ([], fun _ ↦ 0)⟩
  obtain ⟨⟨_, _⟩, ⟨⟨⟨_, _⟩, ⟨_, hBot⟩, _⟩, _⟩, _⟩ := hAt hLhs
  simp only [Sat.and_iff, Sat.prop_iff, Sat.neg_iff] at hBot
  exact hBot.2 hBot.1

/-- Counterexample showing why `SMC.conditional` requires `IsSMCTerm` on its branch statements:
if `s₂` is unsatisfiable, all three hypotheses of `conditional` remain derivable (when the false
branch is unreachable) while the conclusion fails on `smcStandardFrame`. -/
theorem conditional_unrestricted_unsound :
    let vs : SMCForm .valStack := .nom (.nom "vs")
    let mem : SMCForm .mem := .nom (.nom "mem")
    let φ : SMCForm .config :=
      mkConfig vs (setMem (setMem mem (varLit "x") (natLit 0)) (varLit "y") (natLit 2))
    let b : SMCForm .bexp := leBExp (var2AExp (varLit "x")) (preInc (varLit "y"))
    let B : SMCForm .bool := boolLit true
    let mAfterIncSwap : SMCForm .mem :=
      setMem (setMem mem (varLit "y") (natLit 3)) (varLit "x") (natLit 0)
    let χ : SMCForm .config := mkConfig vs mAfterIncSwap
    let s₁ : SMCForm .stmt := skipStmt
    let s₂ : SMCForm .stmt := FormL.and (.prop "p") (.neg (.prop "p"))
    Nonempty (SMCProof (φ.imp (pdlOp (cBExp b) (mkConfig (pushBool B vs) mAfterIncSwap)))) ∧
    Nonempty (SMCProof (((mkConfig vs mAfterIncSwap).and (atBool .config true B)).imp
      (pdlOp (cStmt s₁) χ))) ∧
    Nonempty (SMCProof (((mkConfig vs mAfterIncSwap).and (atBool .config false B)).imp
      (pdlOp (cStmt s₂) χ))) ∧
    ∃ M : Model.{0, 0} smcSymbols, M.fr = smcStandardFrame ∧
      ¬ ValidInModel M (φ.imp (pdlOp (cStmt (iteStmt b s₁ s₂)) χ)) := by
  let vs : SMCForm .valStack := .nom (.nom "vs")
  let mem : SMCForm .mem := .nom (.nom "mem")
  let mInit := setMem (setMem mem (varLit "x") (natLit 0)) (varLit "y") (natLit 2)
  let mAfterIncSwap := setMem (setMem mem (varLit "y") (natLit 3)) (varLit "x") (natLit 0)
  let φ : SMCForm .config := mkConfig vs mInit
  let b : SMCForm .bexp := leBExp (var2AExp (varLit "x")) (preInc (varLit "y"))
  let B : SMCForm .bool := boolLit true
  let χ : SMCForm .config := mkConfig vs mAfterIncSwap
  let s₁ : SMCForm .stmt := skipStmt
  let s₂ : SMCForm .stmt := FormL.and (.prop "p") (.neg (.prop "p"))
  have hCond := incrementMaxCondProof (vs := vs) (mem := mem) (by decide : ("x" : String) ≠ "y")
  have h2 : SMCProof (((mkConfig vs mAfterIncSwap).and (atBool .config true B)).imp
      (pdlOp (cStmt s₁) χ)) :=
    Proof.impTrans
      (.prop (by intro v; simp only [FormL.propEval_imp, FormL.propEval_and]; tauto))
      (ofAxiom (.aSkip χ))
  have h3 : SMCProof (((mkConfig vs mAfterIncSwap).and (atBool .config false B)).imp
      (pdlOp (cStmt s₂) χ)) :=
    .mp (.prop (by
      intro v; simp only [FormL.propEval_imp, FormL.propEval_and, FormL.propEval_neg]; tauto))
      (ofAxiom .aBoolDistinct)
  let M := smcCounterModel (fun _ ↦ 0) ""
  refine ⟨⟨hCond⟩, ⟨h2⟩, ⟨h3⟩, M, rfl, fun hVal ↦ ?_⟩
  let g : Assignment smcSymbols smcStandardFrame := fun s _ ↦ (smcStandardFrame.wNonempty s).some
  let w₀ : SemConfig := ([], Function.update (Function.update (fun _ ↦ 0) "x" 0) "y" 2)
  have hAt := hVal g w₀
  rw [Sat.imp_iff] at hAt
  have hPre : Sat M g φ w₀ :=
    ⟨([], w₀.2), ⟨rfl, ⟨(Function.update (fun _ ↦ 0) "x" 0, "y", 2),
      ⟨⟨((fun _ ↦ 0), "x", 0), ⟨rfl, rfl, rfl⟩, rfl⟩, rfl, rfl⟩, rfl⟩⟩, rfl⟩
  obtain ⟨⟨_, _⟩, ⟨⟨_, ⟨⟨_, _, _⟩, ⟨_, _, hBot⟩, _⟩, _⟩, _⟩, _⟩ := hAt hPre
  simp only [Sat.and_iff, Sat.prop_iff, Sat.neg_iff] at hBot
  exact hBot.2 hBot.1

private theorem semExec_incrementMax_aux_zero {vs : List SemVal} {m : String → ℕ}
    {cOut : SemConfig} (hmx : m "x" = 0) (hmy : m "y" = 2)
    (hExec : SemExec (.stmt (incrementMaxStmt "x" "y" "aux")) (vs, m) cOut) :
    cOut.2 "aux" = 0 := by
  cases hExec with | stmtIte h1 => cases h1 with | seq hBexp hBranch =>
  cases hBexp with | bexpLe hE1 hE2 hLe =>
  cases hE1; cases hE2; cases hLe
  rw [hmx, hmy] at hBranch
  cases hBranch with
  | unionL hT => cases hT with | seq hP hSw =>
    cases hP; cases hSw with | stmtSeq h1 h23 =>
    cases h1 with | stmtAssign a1 s1 => cases a1; cases s1; cases h23 with | stmtSeq h2 h3 =>
    cases h2 with | stmtAssign a2 s2 => cases a2; cases s2; cases h3 with | stmtAssign a3 s3 =>
    cases a3; cases s3; simp [Function.update, hmx]
  | unionR hF => cases hF with | seq hP _ => cases hP

/-- Counterexample showing the paper's literal `ifCorr` post-state (without tracking `aux ↦ 0`)
fails on `smcStandardFrame` when `aux` starts with a non-zero value. -/
theorem ifCorr_literal_unsound :
    let vs : SMCForm .valStack := .nom (.nom "vs")
    let mem : SMCForm .mem := .nom (.nom "mem")
    ∃ M : Model.{0, 0} smcSymbols, M.fr = smcStandardFrame ∧
      ¬ ValidInModel M
        ((mkConfig vs (setMem (setMem mem (varLit "x") (natLit 0)) (varLit "y") (natLit 2))).imp
          (pdlOp (cStmt (incrementMax (varLit "x") (varLit "y") (varLit "aux")))
            (mkConfig vs
              (setMem (setMem mem (varLit "x") (natLit 3)) (varLit "y") (natLit 0))))) := by
  let m₀ : String → ℕ := fun k ↦ if k = "aux" then 1 else 0
  let M := smcCounterModel m₀ ""
  refine ⟨M, rfl, fun hVal ↦ ?_⟩
  let g : Assignment smcSymbols smcStandardFrame := fun s _ ↦ (smcStandardFrame.wNonempty s).some
  let mInit : String → ℕ := Function.update (Function.update m₀ "x" 0) "y" 2
  have hAt := hVal g ([], mInit)
  rw [Sat.imp_iff] at hAt
  have hPre : Sat M g
      (mkConfig (.nom (.nom "vs"))
        (setMem (setMem (.nom (.nom "mem")) (varLit "x") (natLit 0)) (varLit "y") (natLit 2)))
      ([], mInit) :=
    ⟨([], mInit), ⟨rfl, ⟨(Function.update m₀ "x" 0, "y", 2),
      ⟨⟨(m₀, "x", 0), ⟨rfl, rfl, rfl⟩, rfl⟩, rfl, rfl⟩, rfl⟩⟩, rfl⟩
  obtain ⟨⟨cW, cfgOut⟩, ⟨hcW, hCfgOut⟩, hExec⟩ := hAt hPre
  simp only [cStmt, incrementMax, iteStmt, leBExp, var2AExp, preInc, swapPgm, seqStmt,
    assignStmt, skipStmt, varLit, Sat.appl_iff, Sat.cons_iff, Sat.nom_iff] at hcW
  rcases hcW with ⟨sW, ⟨⟨bW, s₁W, s₂W⟩, ⟨⟨⟨e₁W, e₂W⟩, ⟨⟨x₁, hx₁, he₁⟩, ⟨y₁, hy₁, he₂⟩⟩, hb⟩,
    ⟨⟨s₁₁, s₁₂⟩, ⟨⟨⟨a₁, e₁'⟩, ⟨ha₁, ⟨x₂, hx₂, he₁'⟩⟩, hs₁₁⟩,
      ⟨⟨s₂₁, s₂₂⟩, ⟨⟨⟨x₃, e₂'⟩, ⟨hx₃, ⟨y₂, hy₂, he₂'⟩⟩, hs₂₁⟩,
        ⟨⟨y₃, e₃'⟩, ⟨hy₃, ⟨a₂, ha₂, he₃'⟩⟩, hs₂₂⟩⟩, hs₁₂⟩⟩, hs₁⟩, hs₂⟩, hs⟩, hcEq⟩
  change e₁W = .var x₁ at he₁; change e₂W = .preInc y₁ at he₂; change bW = .le e₁W e₂W at hb
  change e₁' = .var x₂ at he₁'; change s₁₁ = .assign a₁ e₁' at hs₁₁
  change e₂' = .var y₂ at he₂'; change s₂₁ = .assign x₃ e₂' at hs₂₁
  change e₃' = .var a₂ at he₃'; change s₂₂ = .assign y₃ e₃' at hs₂₂
  change s₁₂ = .seq s₂₁ s₂₂ at hs₁₂; change s₁W = .seq s₁₁ s₁₂ at hs₁
  change sW = .ite bW s₁W s₂W at hs; change cW = .stmt sW at hcEq
  subst hx₁ hy₁ ha₁ hx₂ hx₃ hy₂ hy₃ ha₂ hs₂
  subst he₁ he₂ hb he₁' hs₁₁ he₂' hs₂₁ he₃' hs₂₂ hs₁₂ hs₁ hs hcEq
  have hAux0 : cfgOut.2 "aux" = 0 := by
    apply semExec_incrementMax_aux_zero (m := mInit) (vs := [])
    · simp [mInit, Function.update]
    · simp [mInit]
    · exact hExec
  simp only [mkConfig, setMem, varLit, natLit, Sat.appl_iff, Sat.cons_iff, Sat.nom_iff] at hCfgOut
  rcases hCfgOut with ⟨⟨vsO, mO⟩, ⟨_, ⟨⟨m₁, yW, n₂⟩,
    ⟨⟨⟨m₂, xW, n₁⟩, ⟨hm₂, hxW, hn₁⟩, hm₁⟩, hyW, hn₂⟩, hmO⟩⟩, hcfgEq⟩
  change m₂ = m₀ at hm₂; change m₁ = Function.update m₂ xW n₁ at hm₁
  change mO = Function.update m₁ yW n₂ at hmO; change cfgOut = (vsO, mO) at hcfgEq
  subst hxW hyW hn₁ hn₂ hm₂ hm₁ hmO hcfgEq
  simp only [Function.update, m₀] at hAux0
  cases hAux0

/-- Counterexample showing why `SMCAxiom.aMemSwap` requires distinct `String` constant nominals
`varLit x, varLit y` (`x ≠ y`) rather than arbitrary `x ≠ y : SMCForm .var`: distinct non-constant
nominals can alias the same variable in a model. -/
theorem memSwap_nonCtNom_unsound :
    let x : SMCForm .var := .nom (.nom "v1")
    let y : SMCForm .var := .nom (.nom "v2")
    let mem : SMCForm .mem := .nom (.nom "mem")
    x ≠ y ∧
    ∃ M : Model.{0, 0} smcSymbols, M.fr = smcStandardFrame ∧
      ¬ ValidInModel M
        ((setMem (setMem mem x (natLit 0)) y (natLit 2)).imp
          (setMem (setMem mem y (natLit 2)) x (natLit 0))) := by
  refine ⟨(by intro h; simp at h), smcCounterModel (fun _ ↦ 0) "a", rfl, fun hVal ↦ ?_⟩
  let M := smcCounterModel (fun _ ↦ 0) "a"
  let g : Assignment smcSymbols smcStandardFrame := fun s _ ↦ (smcStandardFrame.wNonempty s).some
  let w : String → ℕ := Function.update (Function.update (fun _ ↦ 0) "a" 0) "a" 2
  have hAt := hVal g w
  rw [Sat.imp_iff] at hAt
  have hLhs : Sat M g
      (setMem (setMem (.nom (.nom "mem")) (.nom (.nom "v1")) (natLit 0))
        (.nom (.nom "v2")) (natLit 2)) w :=
    ⟨(Function.update (fun _ ↦ 0) "a" 0, "a", 2),
      ⟨⟨((fun _ ↦ 0), "a", 0), ⟨rfl, rfl, rfl⟩, rfl⟩, rfl, rfl⟩, rfl⟩
  obtain ⟨⟨m₁, xW, n₁W⟩, ⟨⟨⟨m₀, yW, n₂W⟩, ⟨hm₀, hyW, hn₂⟩, hm₁⟩, hxW, hn₁⟩, hwEq⟩ := hAt hLhs
  change m₁ = Function.update m₀ yW n₂W at hm₁
  change w = Function.update m₁ xW n₁W at hwEq
  subst hm₀ hyW hn₂ hxW hn₁ hm₁
  have hwA := congrFun hwEq "a"
  simp only [w, Function.update, Model.evalNom_nom] at hwA
  change 2 = 0 at hwA
  cases hwA

end SMC

end Papers.arxiv_2606_27041

end
