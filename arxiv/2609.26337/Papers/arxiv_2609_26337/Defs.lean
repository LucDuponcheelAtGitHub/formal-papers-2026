module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robbe Van den Eede, "An Infinitary and a
   Cyclic Sequent Calculus for Non-Monotone Inductive Definitions", arXiv:2609.26337 (v1),
   https://arxiv.org/abs/2609.26337. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Equiv.List
public import Mathlib.SetTheory.Ordinal.Basic

/-!
# Syntax and Well-Founded Semantics of $\mathrm{FO(ID)}$

Arity-indexed syntactic and semantic carriers for first-order logic with non-monotone inductive
definitions ($\mathrm{FO(ID)}$), capture-avoiding substitution, and well-founded semantics via
three-valued Kleene structures and transfinite well-founded inductions.

## Main declarations

- `Papers.arxiv_2609_26337.PredSym`, `Papers.arxiv_2609_26337.FuncSym`,
  `Papers.arxiv_2609_26337.NonLogicalSym`: Vocabulary symbols with identifier and arity.
- `Papers.arxiv_2609_26337.FOTerm`, `Papers.arxiv_2609_26337.FOFormula`: Arity-indexed
  first-order terms and formulas with equality.
- `Papers.arxiv_2609_26337.FOFormula.simulSubst`: Capture-avoiding simultaneous substitution.
- `Papers.arxiv_2609_26337.DefRule`, `Papers.arxiv_2609_26337.FOIDDef`,
  `Papers.arxiv_2609_26337.FOIDFormula`: Definitional rules, definitions, and $\mathrm{FO(ID)}$
  formulas.
- `Papers.arxiv_2609_26337.ThreeVal`, `Papers.arxiv_2609_26337.ThreeValStruct`,
  `Papers.arxiv_2609_26337.TwoValStruct`, `Papers.arxiv_2609_26337.DomainAtom`: Semantics.
- `Papers.arxiv_2609_26337.IsRefinement`, `Papers.arxiv_2609_26337.IsWfInduction`,
  `Papers.arxiv_2609_26337.IsTerminalWfInduction`, `Papers.arxiv_2609_26337.IsWfModel`:
  Transfinite well-founded inductions and well-founded models.

## Source correspondence

- `foid.tex`: Section 2, Section 2.1 (Definition 2.1), Section 2.2.
- `app-well-founded-semantics.tex`: Appendix A (Definitions A.1 and A.2).

## Formalization notes

- `FOFormula.IsPositiveBody` (`foid.tex` line 53): allows `.top`, `.bot`, `.eq`, `.all`, and `.ex`
  in addition to `.atom`, `.conj`, and `.disj` (i.e., all $\lnot$- and $\Rightarrow$-free
  formulas), matching the paper's `Nat`/`Even`/`Double` examples (`\top` bodies), its prose gloss
  ("contains no negations or material implications"), and `cut-elimination.tex` lines 64–65, while
  strictly strengthening `thm_cut_free_completeness` and `thm_cut_elimination`. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2609_26337

universe u

/-! ### Section 2.1: Syntax of $\mathrm{FO}$ and $\mathrm{FO(ID)}$ -/

/-- Object symbols ($0$-ary function symbols), indexed by natural numbers. -/
abbrev ObjSym : Type := ℕ

/-- A predicate symbol $P$ with numerical identifier `name` and arity $\mathsf{ar}(P)$. -/
structure PredSym where
  /-- Identifier of the predicate symbol. -/
  name : ℕ
  /-- Arity $\mathsf{ar}(P)$ of the predicate symbol. -/
  arity : ℕ

instance instDecidableEqPredSym : DecidableEq PredSym := fun ⟨n₁, a₁⟩ ⟨n₂, a₂⟩ ↦
  if h : n₁ = n₂ ∧ a₁ = a₂ then isTrue (by rcases h with ⟨rfl, rfl⟩; rfl)
  else isFalse fun he ↦ h (by cases he; exact ⟨rfl, rfl⟩)

instance instCountablePredSym : Countable PredSym :=
  Function.Injective.countable (f := fun P : PredSym ↦ (P.name, P.arity))
    fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl

/-- A function symbol $f$ with numerical identifier `name` and arity $\mathsf{ar}(f)$. -/
structure FuncSym where
  /-- Identifier of the function symbol. -/
  name : ℕ
  /-- Arity $\mathsf{ar}(f)$ of the function symbol. -/
  arity : ℕ

instance instDecidableEqFuncSym : DecidableEq FuncSym := fun ⟨n₁, a₁⟩ ⟨n₂, a₂⟩ ↦
  if h : n₁ = n₂ ∧ a₁ = a₂ then isTrue (by rcases h with ⟨rfl, rfl⟩; rfl)
  else isFalse fun he ↦ h (by cases he; exact ⟨rfl, rfl⟩)

instance instCountableFuncSym : Countable FuncSym :=
  Function.Injective.countable (f := fun f : FuncSym ↦ (f.name, f.arity))
    fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl

/-- Embeds an object symbol $x$ as a $0$-ary function symbol. -/
@[expose] def FuncSym.ofObj (x : ObjSym) : FuncSym := ⟨x, 0⟩

@[simp] theorem FuncSym.ofObj_name (x : ObjSym) : (FuncSym.ofObj x).name = x := rfl
@[simp] theorem FuncSym.ofObj_arity (x : ObjSym) : (FuncSym.ofObj x).arity = 0 := rfl
@[simp] theorem FuncSym.ofObj_inj {x y : ObjSym} : FuncSym.ofObj x = FuncSym.ofObj y ↔ x = y := by
  simp [FuncSym.ofObj]

theorem FuncSym.eq_ofObj_of_arity_eq_zero {f : FuncSym} (hf : f.arity = 0) :
    f = FuncSym.ofObj f.name := by
  rcases f with ⟨name, arity⟩; dsimp at hf; subst hf; rfl

/-- Embeds a propositional symbol index $p$ as a $0$-ary predicate symbol. -/
@[expose] def PredSym.ofProp (p : ℕ) : PredSym := ⟨p, 0⟩

@[simp] theorem PredSym.ofProp_name (p : ℕ) : (PredSym.ofProp p).name = p := rfl
@[simp] theorem PredSym.ofProp_arity (p : ℕ) : (PredSym.ofProp p).arity = 0 := rfl

/-- Non-logical symbols $\gamma$, subdivided into predicate symbols and function symbols. -/
inductive NonLogicalSym : Type
  | pred (P : PredSym) : NonLogicalSym
  | func (f : FuncSym) : NonLogicalSym

instance instDecidableEqNonLogicalSym : DecidableEq NonLogicalSym
  | .pred p₁, .pred p₂ =>
    if h : p₁ = p₂ then isTrue (h ▸ rfl) else isFalse (by rintro ⟨⟩; exact h rfl)
  | .func f₁, .func f₂ =>
    if h : f₁ = f₂ then isTrue (h ▸ rfl) else isFalse (by rintro ⟨⟩; exact h rfl)
  | .pred _, .func _ => isFalse (by rintro ⟨⟩)
  | .func _, .pred _ => isFalse (by rintro ⟨⟩)

instance instCountableNonLogicalSym : Countable NonLogicalSym :=
  Function.Injective.countable
    (f := fun γ : NonLogicalSym ↦ match γ with | .pred P => Sum.inl P | .func f => Sum.inr f)
    fun a b h ↦ by cases a <;> cases b <;> cases h <;> rfl

/-- Arity $\mathsf{ar}(\gamma)$ of a non-logical symbol $\gamma$. -/
@[expose] def NonLogicalSym.arity : NonLogicalSym → ℕ
  | .pred P => P.arity
  | .func f => f.arity

@[simp] theorem NonLogicalSym.arity_pred (P : PredSym) :
    (NonLogicalSym.pred P).arity = P.arity := rfl
@[simp] theorem NonLogicalSym.arity_func (f : FuncSym) :
    (NonLogicalSym.func f).arity = f.arity := rfl

/-- A vocabulary $\Sigma$ is a set of non-logical symbols. -/
abbrev Vocabulary : Type := Set NonLogicalSym

/-- First-order terms $t$, applying a function symbol $f$ to an $\mathsf{ar}(f)$-tuple of terms. -/
inductive FOTerm : Type
  | app (f : FuncSym) (args : Fin f.arity → FOTerm) : FOTerm

/-- Constructive equality decision procedure on `FOTerm`. -/
@[expose] def FOTerm.decEq : (t s : FOTerm) → Decidable (t = s)
  | .app f args, .app g args' =>
    if hfg : f = g then
      let hcast : f.arity = g.arity := congrArg FuncSym.arity hfg
      let inst : ∀ i : Fin f.arity, Decidable (args i = args' (i.cast hcast)) :=
        fun i ↦ (args i).decEq (args' (i.cast hcast))
      match @Fintype.decidableForallFintype (Fin f.arity)
          (fun i ↦ args i = args' (i.cast hcast)) inst _ with
      | isTrue h => isTrue (by cases hfg; exact congrArg (FOTerm.app f) (funext h))
      | isFalse h => isFalse (fun heq ↦ by cases heq; exact h fun _ ↦ rfl)
    else isFalse (fun heq ↦ by cases heq; exact hfg rfl)

/-- Constructive `DecidableEq` instance for `FOTerm`. -/
instance instDecidableEqFOTerm : DecidableEq FOTerm := FOTerm.decEq

private def FOTerm.encodeNat : FOTerm → ℕ
  | .app f args => Encodable.encode (f.name, f.arity, List.ofFn fun i ↦ (args i).encodeNat)

private theorem FOTerm.encodeNat_injective : Function.Injective FOTerm.encodeNat := by
  intro t; induction t with
  | app f args ih =>
    rintro ⟨g, args'⟩ h
    simp only [FOTerm.encodeNat, Encodable.encode_inj, Prod.mk.injEq] at h
    rcases h with ⟨hname, harity, hlist⟩
    have hfg : f = g := by cases f; cases g; dsimp at hname harity; subst hname harity; rfl
    subst hfg; congr 1; funext i
    have hi : (List.ofFn fun j ↦ (args j).encodeNat)[i.1]'(by simp) =
        (List.ofFn fun j ↦ (args' j).encodeNat)[i.1]'(by simp) := by simp only [hlist]
    exact ih i (by simpa only [List.getElem_ofFn] using hi)

instance instCountableFOTerm : Countable FOTerm := FOTerm.encodeNat_injective.countable

/-- An object symbol $x$ viewed as a first-order term. -/
@[expose] def FOTerm.var (x : ObjSym) : FOTerm := .app (FuncSym.ofObj x) Fin.elim0

@[simp] theorem FOTerm.var_inj {x y : ObjSym} : FOTerm.var x = FOTerm.var y ↔ x = y :=
  ⟨fun h ↦ by injection h with hf; exact FuncSym.ofObj_inj.mp hf, fun h ↦ h ▸ rfl⟩
@[simp] theorem FOTerm.app_ofObj (x : ObjSym) (args : Fin 0 → FOTerm) :
    FOTerm.app (FuncSym.ofObj x) args = FOTerm.var x :=
  congrArg (FOTerm.app (FuncSym.ofObj x)) (Subsingleton.elim args Fin.elim0)

theorem FOTerm.eq_var_of_arity_eq_zero {f : FuncSym} (hf : f.arity = 0)
    (args : Fin f.arity → FOTerm) : FOTerm.app f args = FOTerm.var f.name := by
  rcases f with ⟨name, arity⟩; dsimp at hf; subst hf; exact FOTerm.app_ofObj name args

/-- Simultaneous substitution $t[\sigma]$ replacing each object symbol $x$ by $\sigma(x)$. -/
@[expose] def FOTerm.simulSubst : FOTerm → (ObjSym → FOTerm) → FOTerm
  | .app f args, σ =>
    if f.arity = 0 then σ f.name else .app f fun i ↦ (args i).simulSubst σ

@[simp] theorem FOTerm.var_simulSubst (x : ObjSym) (σ : ObjSym → FOTerm) :
    (FOTerm.var x).simulSubst σ = σ x := rfl
@[simp] theorem FOTerm.simulSubst_app_of_arity_ne_zero {f : FuncSym} (hf : f.arity ≠ 0)
    (args : Fin f.arity → FOTerm) (σ : ObjSym → FOTerm) :
    (FOTerm.app f args).simulSubst σ = .app f fun i ↦ (args i).simulSubst σ := by
  simp [FOTerm.simulSubst, hf]
@[simp] theorem FOTerm.simulSubst_var (t : FOTerm) : t.simulSubst FOTerm.var = t := by
  induction t with
  | app f args ih =>
    by_cases hf : f.arity = 0
    · rw [FOTerm.eq_var_of_arity_eq_zero hf args, FOTerm.var_simulSubst]
    · simp only [FOTerm.simulSubst_app_of_arity_ne_zero hf, ih]

/-- Single substitution $t[s/x]$ of a term $s$ for an object symbol $x$ in a term $t$. -/
@[expose] def FOTerm.subst (t : FOTerm) (x : ObjSym) (s : FOTerm) : FOTerm :=
  t.simulSubst (Function.update FOTerm.var x s)

@[simp] theorem FOTerm.subst_var_self (x : ObjSym) (s : FOTerm) :
    (FOTerm.var x).subst x s = s := by simp [FOTerm.subst]
@[simp] theorem FOTerm.subst_var_ne {x y : ObjSym} (h : x ≠ y) (s : FOTerm) :
    (FOTerm.var x).subst y s = FOTerm.var x := by simp [FOTerm.subst, h]
@[simp] theorem FOTerm.subst_app_of_arity_ne_zero {f : FuncSym} (hf : f.arity ≠ 0)
    (args : Fin f.arity → FOTerm) (x : ObjSym) (s : FOTerm) :
    (FOTerm.app f args).subst x s = .app f fun i ↦ (args i).subst x s :=
  FOTerm.simulSubst_app_of_arity_ne_zero hf args _
@[simp] theorem FOTerm.subst_self (t : FOTerm) (x : ObjSym) :
    t.subst x (FOTerm.var x) = t := by simp [FOTerm.subst]

/-- Non-logical symbols occurring in a term $t$. -/
@[expose] def FOTerm.syms : FOTerm → Finset NonLogicalSym
  | .app f args => insert (.func f) (Finset.univ.biUnion fun i ↦ (args i).syms)

@[simp] theorem FOTerm.mem_syms_var (x : ObjSym) :
    NonLogicalSym.func (FuncSym.ofObj x) ∈ (FOTerm.var x).syms :=
  Finset.mem_insert_self _ _

/-- Object symbols occurring in a term $t$. -/
@[expose] def FOTerm.freeObjs : FOTerm → Finset ObjSym
  | .app f args =>
    if f.arity = 0 then {f.name} else Finset.univ.biUnion fun i ↦ (args i).freeObjs

@[simp] theorem FOTerm.freeObjs_var (x : ObjSym) : (FOTerm.var x).freeObjs = {x} := rfl
@[simp] theorem FOTerm.freeObjs_app_of_arity_ne_zero {f : FuncSym} (hf : f.arity ≠ 0)
    (args : Fin f.arity → FOTerm) :
    (FOTerm.app f args).freeObjs = Finset.univ.biUnion fun i ↦ (args i).freeObjs := by
  simp [FOTerm.freeObjs, hf]

theorem FOTerm.simulSubst_congr_freeObjs {t : FOTerm} {σ₁ σ₂ : ObjSym → FOTerm}
    (h : ∀ z ∈ t.freeObjs, σ₁ z = σ₂ z) : t.simulSubst σ₁ = t.simulSubst σ₂ := by
  induction t with
  | app f args ih =>
    by_cases hf : f.arity = 0
    · have hm : f.name ∈ (FOTerm.app f args).freeObjs := by
        rw [FOTerm.eq_var_of_arity_eq_zero hf args]; exact Finset.mem_singleton_self _
      rw [FOTerm.eq_var_of_arity_eq_zero hf args, FOTerm.var_simulSubst, FOTerm.var_simulSubst]
      exact h f.name hm
    · simp only [FOTerm.simulSubst_app_of_arity_ne_zero hf, FOTerm.app.injEq, heq_eq_eq, true_and]
      funext i; refine ih i fun z hz ↦ h z ?_
      rw [FOTerm.freeObjs_app_of_arity_ne_zero hf]
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hz⟩

theorem FOTerm.subst_of_not_mem_freeObjs {t : FOTerm} {x : ObjSym}
    (hx : x ∉ t.freeObjs) (s : FOTerm) : t.subst x s = t := by
  refine (FOTerm.simulSubst_congr_freeObjs fun z hz ↦ ?_).trans t.simulSubst_var
  have hzx : z ≠ x := fun h ↦ hx (h ▸ hz)
  exact Function.update_of_ne hzx s FOTerm.var

theorem FOTerm.freeObjs_simulSubst (t : FOTerm) (σ : ObjSym → FOTerm) :
    (t.simulSubst σ).freeObjs = t.freeObjs.biUnion fun z ↦ (σ z).freeObjs := by
  induction t with
  | app f args ih =>
    by_cases hf : f.arity = 0
    · rw [FOTerm.eq_var_of_arity_eq_zero hf args]; simp
    · simp only [FOTerm.simulSubst_app_of_arity_ne_zero hf,
        FOTerm.freeObjs_app_of_arity_ne_zero hf, ih, Finset.biUnion_biUnion]

/-- Formulas of classical first-order logic ($\mathrm{FO}$) with equality and arity-indexed
atoms. -/
inductive FOFormula : Type
  | top : FOFormula
  | bot : FOFormula
  | eq (t s : FOTerm) : FOFormula
  | atom (P : PredSym) (args : Fin P.arity → FOTerm) : FOFormula
  | neg (φ : FOFormula) : FOFormula
  | conj (φ ψ : FOFormula) : FOFormula
  | disj (φ ψ : FOFormula) : FOFormula
  | imp (φ ψ : FOFormula) : FOFormula
  | all (x : ObjSym) (φ : FOFormula) : FOFormula
  | ex (x : ObjSym) (φ : FOFormula) : FOFormula
  deriving DecidableEq

private def FOFormula.encodeNat : FOFormula → ℕ
  | .top => Encodable.encode ((0 : ℕ), (0 : ℕ))
  | .bot => Encodable.encode ((1 : ℕ), (0 : ℕ))
  | .eq t s => Encodable.encode ((2 : ℕ), Encodable.encode (t.encodeNat, s.encodeNat))
  | .atom P args => Encodable.encode ((3 : ℕ),
      Encodable.encode (P.name, P.arity, List.ofFn fun i ↦ (args i).encodeNat))
  | .neg φ => Encodable.encode ((4 : ℕ), φ.encodeNat)
  | .conj φ ψ => Encodable.encode ((5 : ℕ), Encodable.encode (φ.encodeNat, ψ.encodeNat))
  | .disj φ ψ => Encodable.encode ((6 : ℕ), Encodable.encode (φ.encodeNat, ψ.encodeNat))
  | .imp φ ψ => Encodable.encode ((7 : ℕ), Encodable.encode (φ.encodeNat, ψ.encodeNat))
  | .all x φ => Encodable.encode ((8 : ℕ), Encodable.encode (x, φ.encodeNat))
  | .ex x φ => Encodable.encode ((9 : ℕ), Encodable.encode (x, φ.encodeNat))

private theorem FOFormula.encodeNat_injective : Function.Injective FOFormula.encodeNat := by
  intro φ; induction φ with
  | top => intro ψ h; cases ψ <;> simp_all [FOFormula.encodeNat]
  | bot => intro ψ h; cases ψ <;> simp_all [FOFormula.encodeNat]
  | eq _ _ =>
    intro ψ h; cases ψ <;> try (simp [FOFormula.encodeNat] at h; done)
    simp only [FOFormula.encodeNat, Encodable.encode_inj, Prod.mk.injEq, true_and] at h
    exact congrArg₂ FOFormula.eq
      (FOTerm.encodeNat_injective h.1) (FOTerm.encodeNat_injective h.2)
  | atom P args =>
    intro ψ h; cases ψ with
    | atom Q args' =>
      simp only [FOFormula.encodeNat, Encodable.encode_inj, Prod.mk.injEq, true_and] at h
      rcases h with ⟨hname, harity, hlist⟩
      have hPQ : P = Q := by cases P; cases Q; dsimp at hname harity; subst hname harity; rfl
      subst hPQ; congr 1; funext i
      have hi : (List.ofFn fun j ↦ (args j).encodeNat)[i.1]'(by simp) =
          (List.ofFn fun j ↦ (args' j).encodeNat)[i.1]'(by simp) := by simp only [hlist]
      exact FOTerm.encodeNat_injective (by simpa only [List.getElem_ofFn] using hi)
    | _ => simp [FOFormula.encodeNat] at h
  | neg _ ih =>
    intro ψ h; cases ψ <;> try (simp [FOFormula.encodeNat] at h; done)
    simp only [FOFormula.encodeNat, Encodable.encode_inj, Prod.mk.injEq, true_and] at h
    exact congrArg _ (ih h)
  | conj _ _ ih₁ ih₂ =>
    intro ψ h; cases ψ <;> try (simp [FOFormula.encodeNat] at h; done)
    simp only [FOFormula.encodeNat, Encodable.encode_inj, Prod.mk.injEq, true_and] at h
    exact congrArg₂ _ (ih₁ h.1) (ih₂ h.2)
  | disj _ _ ih₁ ih₂ =>
    intro ψ h; cases ψ <;> try (simp [FOFormula.encodeNat] at h; done)
    simp only [FOFormula.encodeNat, Encodable.encode_inj, Prod.mk.injEq, true_and] at h
    exact congrArg₂ _ (ih₁ h.1) (ih₂ h.2)
  | imp _ _ ih₁ ih₂ =>
    intro ψ h; cases ψ <;> try (simp [FOFormula.encodeNat] at h; done)
    simp only [FOFormula.encodeNat, Encodable.encode_inj, Prod.mk.injEq, true_and] at h
    exact congrArg₂ _ (ih₁ h.1) (ih₂ h.2)
  | all _ _ ih =>
    intro ψ h; cases ψ <;> try (simp [FOFormula.encodeNat] at h; done)
    simp only [FOFormula.encodeNat, Encodable.encode_inj, Prod.mk.injEq, true_and] at h
    exact congrArg₂ _ h.1 (ih h.2)
  | ex _ _ ih =>
    intro ψ h; cases ψ <;> try (simp [FOFormula.encodeNat] at h; done)
    simp only [FOFormula.encodeNat, Encodable.encode_inj, Prod.mk.injEq, true_and] at h
    exact congrArg₂ _ h.1 (ih h.2)

instance instCountableFOFormula : Countable FOFormula := FOFormula.encodeNat_injective.countable

/-- Connective and quantifier complexity of an $\mathrm{FO}$-formula. -/
@[expose] def FOFormula.complexity : FOFormula → ℕ
  | .top | .bot | .eq _ _ | .atom _ _ => 0
  | .neg ψ | .all _ ψ | .ex _ ψ => ψ.complexity + 1
  | .conj ψ χ | .disj ψ χ | .imp ψ χ => ψ.complexity + χ.complexity + 1

@[simp] theorem FOFormula.complexity_top : FOFormula.top.complexity = 0 := rfl
@[simp] theorem FOFormula.complexity_bot : FOFormula.bot.complexity = 0 := rfl
@[simp] theorem FOFormula.complexity_eq (t s : FOTerm) : (FOFormula.eq t s).complexity = 0 := rfl
@[simp] theorem FOFormula.complexity_atom (P : PredSym) (args : Fin P.arity → FOTerm) :
    (FOFormula.atom P args).complexity = 0 := rfl
@[simp] theorem FOFormula.complexity_neg (ψ : FOFormula) :
    (FOFormula.neg ψ).complexity = ψ.complexity + 1 := rfl
@[simp] theorem FOFormula.complexity_conj (ψ χ : FOFormula) :
    (FOFormula.conj ψ χ).complexity = ψ.complexity + χ.complexity + 1 := rfl
@[simp] theorem FOFormula.complexity_disj (ψ χ : FOFormula) :
    (FOFormula.disj ψ χ).complexity = ψ.complexity + χ.complexity + 1 := rfl
@[simp] theorem FOFormula.complexity_imp (ψ χ : FOFormula) :
    (FOFormula.imp ψ χ).complexity = ψ.complexity + χ.complexity + 1 := rfl
@[simp] theorem FOFormula.complexity_all (x : ObjSym) (ψ : FOFormula) :
    (FOFormula.all x ψ).complexity = ψ.complexity + 1 := rfl
@[simp] theorem FOFormula.complexity_ex (x : ObjSym) (ψ : FOFormula) :
    (FOFormula.ex x ψ).complexity = ψ.complexity + 1 := rfl

/-- Freely occurring object symbols $\mathrm{Free}(\varphi)$ in an $\mathrm{FO}$-formula. -/
@[expose] def FOFormula.freeObjs : FOFormula → Finset ObjSym
  | .top | .bot => ∅
  | .eq t s => t.freeObjs ∪ s.freeObjs
  | .atom _ args => Finset.univ.biUnion fun i ↦ (args i).freeObjs
  | .neg φ => φ.freeObjs
  | .conj φ ψ | .disj φ ψ | .imp φ ψ => φ.freeObjs ∪ ψ.freeObjs
  | .all x φ | .ex x φ => φ.freeObjs.erase x

@[simp] theorem FOFormula.freeObjs_top : FOFormula.top.freeObjs = ∅ := rfl
@[simp] theorem FOFormula.freeObjs_bot : FOFormula.bot.freeObjs = ∅ := rfl
@[simp] theorem FOFormula.freeObjs_eq (t s : FOTerm) :
    (FOFormula.eq t s).freeObjs = t.freeObjs ∪ s.freeObjs := rfl
@[simp] theorem FOFormula.freeObjs_atom (P : PredSym) (args : Fin P.arity → FOTerm) :
    (FOFormula.atom P args).freeObjs = Finset.univ.biUnion fun i ↦ (args i).freeObjs := rfl
@[simp] theorem FOFormula.freeObjs_neg (φ : FOFormula) :
    (FOFormula.neg φ).freeObjs = φ.freeObjs := rfl
@[simp] theorem FOFormula.freeObjs_conj (φ ψ : FOFormula) :
    (FOFormula.conj φ ψ).freeObjs = φ.freeObjs ∪ ψ.freeObjs := rfl
@[simp] theorem FOFormula.freeObjs_disj (φ ψ : FOFormula) :
    (FOFormula.disj φ ψ).freeObjs = φ.freeObjs ∪ ψ.freeObjs := rfl
@[simp] theorem FOFormula.freeObjs_imp (φ ψ : FOFormula) :
    (FOFormula.imp φ ψ).freeObjs = φ.freeObjs ∪ ψ.freeObjs := rfl
@[simp] theorem FOFormula.freeObjs_all (x : ObjSym) (φ : FOFormula) :
    (FOFormula.all x φ).freeObjs = φ.freeObjs.erase x := rfl
@[simp] theorem FOFormula.freeObjs_ex (x : ObjSym) (φ : FOFormula) :
    (FOFormula.ex x φ).freeObjs = φ.freeObjs.erase x := rfl

/-- Free object symbols $\mathrm{Free}(\Gamma)$ of a finite set of $\mathrm{FO}$-formulae. -/
@[expose] def freeObjsFinset (Γ : Finset FOFormula) : Finset ObjSym := Γ.biUnion FOFormula.freeObjs

@[simp] theorem mem_freeObjsFinset {Γ : Finset FOFormula} {x : ObjSym} :
    x ∈ freeObjsFinset Γ ↔ ∃ φ ∈ Γ, x ∈ φ.freeObjs := by simp [freeObjsFinset]

/-- Non-logical symbols occurring freely in an $\mathrm{FO}$-formula $\varphi$. -/
@[expose] def FOFormula.voc : FOFormula → Finset NonLogicalSym
  | .top | .bot => ∅
  | .eq t s => t.syms ∪ s.syms
  | .atom P args => insert (.pred P) (Finset.univ.biUnion fun i ↦ (args i).syms)
  | .neg φ => φ.voc
  | .conj φ ψ | .disj φ ψ | .imp φ ψ => φ.voc ∪ ψ.voc
  | .all x φ | .ex x φ => φ.voc.erase (.func (FuncSym.ofObj x))

@[simp] theorem FOFormula.voc_top : FOFormula.top.voc = ∅ := rfl
@[simp] theorem FOFormula.voc_bot : FOFormula.bot.voc = ∅ := rfl

/-- Capture-avoiding simultaneous substitution $\varphi[\sigma]$ replacing free occurrences of
object symbols via $\sigma : \mathrm{ObjSym} \to \mathrm{FOTerm}$ (`foid.tex` line 20). -/
@[expose] def FOFormula.simulSubst (φ : FOFormula) (σ : ObjSym → FOTerm) : FOFormula :=
  match φ with
  | .top => .top
  | .bot => .bot
  | .eq u v => .eq (u.simulSubst σ) (v.simulSubst σ)
  | .atom P args => .atom P fun i ↦ (args i).simulSubst σ
  | .neg ψ => .neg (ψ.simulSubst σ)
  | .conj ψ χ => .conj (ψ.simulSubst σ) (χ.simulSubst σ)
  | .disj ψ χ => .disj (ψ.simulSubst σ) (χ.simulSubst σ)
  | .imp ψ χ => .imp (ψ.simulSubst σ) (χ.simulSubst σ)
  | .all y ψ =>
    let captured : Finset ObjSym := (ψ.freeObjs.erase y).biUnion fun z ↦ (σ z).freeObjs
    if y ∉ captured then .all y (ψ.simulSubst (Function.update σ y (FOTerm.var y)))
    else
      let y' := (ψ.freeObjs ∪ captured).sup id + 1
      .all y' (ψ.simulSubst (Function.update σ y (FOTerm.var y')))
  | .ex y ψ =>
    let captured : Finset ObjSym := (ψ.freeObjs.erase y).biUnion fun z ↦ (σ z).freeObjs
    if y ∉ captured then .ex y (ψ.simulSubst (Function.update σ y (FOTerm.var y)))
    else
      let y' := (ψ.freeObjs ∪ captured).sup id + 1
      .ex y' (ψ.simulSubst (Function.update σ y (FOTerm.var y')))

@[simp] theorem FOFormula.simulSubst_top (σ : ObjSym → FOTerm) :
    FOFormula.top.simulSubst σ = .top := rfl
@[simp] theorem FOFormula.simulSubst_bot (σ : ObjSym → FOTerm) :
    FOFormula.bot.simulSubst σ = .bot := rfl
@[simp] theorem FOFormula.simulSubst_eq (u v : FOTerm) (σ : ObjSym → FOTerm) :
    (FOFormula.eq u v).simulSubst σ = .eq (u.simulSubst σ) (v.simulSubst σ) := rfl
@[simp] theorem FOFormula.simulSubst_atom (P : PredSym) (args : Fin P.arity → FOTerm)
    (σ : ObjSym → FOTerm) :
    (FOFormula.atom P args).simulSubst σ = .atom P fun i ↦ (args i).simulSubst σ := rfl
@[simp] theorem FOFormula.simulSubst_neg (φ : FOFormula) (σ : ObjSym → FOTerm) :
    (FOFormula.neg φ).simulSubst σ = .neg (φ.simulSubst σ) := rfl
@[simp] theorem FOFormula.simulSubst_conj (φ ψ : FOFormula) (σ : ObjSym → FOTerm) :
    (FOFormula.conj φ ψ).simulSubst σ = .conj (φ.simulSubst σ) (ψ.simulSubst σ) := rfl
@[simp] theorem FOFormula.simulSubst_disj (φ ψ : FOFormula) (σ : ObjSym → FOTerm) :
    (FOFormula.disj φ ψ).simulSubst σ = .disj (φ.simulSubst σ) (ψ.simulSubst σ) := rfl
@[simp] theorem FOFormula.simulSubst_imp (φ ψ : FOFormula) (σ : ObjSym → FOTerm) :
    (FOFormula.imp φ ψ).simulSubst σ = .imp (φ.simulSubst σ) (ψ.simulSubst σ) := rfl

private theorem fresh_sup_not_mem (S : Finset ObjSym) : S.sup id + 1 ∉ S := fun hmem ↦
  Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Finset.le_sup (f := id) hmem))

@[simp] theorem FOFormula.complexity_simulSubst (φ : FOFormula) (σ : ObjSym → FOTerm) :
    (φ.simulSubst σ).complexity = φ.complexity := by
  induction φ generalizing σ with
  | top | bot | eq _ _ | atom _ _ => rfl
  | neg _ ih => simp [ih]
  | conj _ _ ih₁ ih₂ | disj _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all _ _ ih | ex _ _ ih => simp only [FOFormula.simulSubst]; split_ifs <;> simp [ih]

@[simp] theorem FOFormula.simulSubst_var (φ : FOFormula) : φ.simulSubst FOTerm.var = φ := by
  induction φ with
  | top | bot => rfl
  | eq _ _ | atom _ _ => simp
  | neg _ ih => simp [ih]
  | conj _ _ ih₁ ih₂ | disj _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all _ _ ih | ex _ _ ih => simp [FOFormula.simulSubst, Function.update_eq_self, ih]

theorem FOFormula.simulSubst_congr_freeObjs {φ : FOFormula} {σ₁ σ₂ : ObjSym → FOTerm}
    (h : ∀ z ∈ φ.freeObjs, σ₁ z = σ₂ z) : φ.simulSubst σ₁ = φ.simulSubst σ₂ := by
  induction φ generalizing σ₁ σ₂ with
  | top | bot => rfl
  | eq u v =>
    exact congrArg₂ FOFormula.eq
      (FOTerm.simulSubst_congr_freeObjs fun z hz ↦ h z (Finset.mem_union_left _ hz))
      (FOTerm.simulSubst_congr_freeObjs fun z hz ↦ h z (Finset.mem_union_right _ hz))
  | atom P args =>
    simp only [FOFormula.simulSubst, FOFormula.atom.injEq, heq_eq_eq, true_and]; funext i
    exact FOTerm.simulSubst_congr_freeObjs fun z hz ↦
      h z (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hz⟩)
  | neg _ ih => exact congrArg FOFormula.neg (ih h)
  | conj _ _ ih₁ ih₂ | disj _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    simp only [FOFormula.simulSubst]
    rw [ih₁ (fun z hz ↦ h z (Finset.mem_union_left _ hz)),
      ih₂ (fun z hz ↦ h z (Finset.mem_union_right _ hz))]
  | all y ψ ih | ex y ψ ih =>
    have hcap : ((ψ.freeObjs.erase y).biUnion fun z ↦ (σ₁ z).freeObjs) =
        ((ψ.freeObjs.erase y).biUnion fun z ↦ (σ₂ z).freeObjs) :=
      Finset.biUnion_congr rfl fun z hz ↦ by rw [h z hz]
    have hupd : ∀ w : ObjSym, ∀ z ∈ ψ.freeObjs,
        Function.update σ₁ y (FOTerm.var w) z = Function.update σ₂ y (FOTerm.var w) z := by
      intro w z hz; by_cases hzy : z = y
      · subst hzy; simp
      · simp [hzy, h z (Finset.mem_erase.mpr ⟨hzy, hz⟩)]
    simp only [FOFormula.simulSubst, hcap]; split_ifs <;> exact congrArg _ (ih (hupd _))

theorem FOFormula.freeObjs_simulSubst (φ : FOFormula) (σ : ObjSym → FOTerm) :
    (φ.simulSubst σ).freeObjs = φ.freeObjs.biUnion fun z ↦ (σ z).freeObjs := by
  induction φ generalizing σ with
  | top | bot => simp
  | eq _ _ => ext z; simp [FOTerm.freeObjs_simulSubst, or_and_right, exists_or]
  | atom _ _ => simp [FOTerm.freeObjs_simulSubst, Finset.biUnion_biUnion]
  | neg ψ ih => exact ih σ
  | conj _ _ ih₁ ih₂ | disj _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    ext z; simp [ih₁, ih₂, or_and_right, exists_or]
  | all y ψ ih | ex y ψ ih =>
    dsimp only [FOFormula.simulSubst]
    set cap := (ψ.freeObjs.erase y).biUnion fun z ↦ (σ z).freeObjs
    have herase : ∀ w : ObjSym, w ∉ cap →
        (ψ.freeObjs.biUnion fun z ↦ (Function.update σ y (FOTerm.var w) z).freeObjs).erase w =
          cap := by
      intro w hw; ext u; simp only [Finset.mem_erase, Finset.mem_biUnion, cap]
      constructor
      · rintro ⟨huw, z, hz, huz⟩; by_cases hzy : z = y
        · subst hzy
          simp only [Function.update_self, FOTerm.freeObjs_var, Finset.mem_singleton] at huz
          exact absurd huz huw
        · rw [Function.update_of_ne hzy] at huz; exact ⟨z, ⟨hzy, hz⟩, huz⟩
      · rintro ⟨z, ⟨hzy, hz⟩, huz⟩
        refine ⟨fun huw ↦ hw ?_, z, hz, by rwa [Function.update_of_ne hzy]⟩
        subst huw; exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_erase.mpr ⟨hzy, hz⟩, huz⟩
    by_cases hy : y ∈ cap
    · rw [ite_eq_right (not_not.mpr hy)]
      simp only [FOFormula.freeObjs_all, FOFormula.freeObjs_ex, ih]
      exact herase _ fun hm ↦ fresh_sup_not_mem (ψ.freeObjs ∪ cap) (Finset.mem_union_right _ hm)
    · rw [ite_eq_left hy]; simp only [FOFormula.freeObjs_all, FOFormula.freeObjs_ex, ih]
      exact herase y hy

/-- Single capture-avoiding substitution $\varphi[t/x]$ replacing free occurrences of $x$ by $t$. -/
@[expose] def FOFormula.subst (φ : FOFormula) (x : ObjSym) (t : FOTerm) : FOFormula :=
  φ.simulSubst (Function.update FOTerm.var x t)

@[simp] theorem FOFormula.subst_top (x : ObjSym) (t : FOTerm) :
    FOFormula.top.subst x t = .top := rfl
@[simp] theorem FOFormula.subst_bot (x : ObjSym) (t : FOTerm) :
    FOFormula.bot.subst x t = .bot := rfl
@[simp] theorem FOFormula.subst_eq (u v : FOTerm) (x : ObjSym) (t : FOTerm) :
    (FOFormula.eq u v).subst x t = .eq (u.subst x t) (v.subst x t) := rfl
@[simp] theorem FOFormula.subst_atom (P : PredSym) (args : Fin P.arity → FOTerm)
    (x : ObjSym) (t : FOTerm) :
    (FOFormula.atom P args).subst x t = .atom P fun i ↦ (args i).subst x t := rfl
@[simp] theorem FOFormula.subst_neg (φ : FOFormula) (x : ObjSym) (t : FOTerm) :
    (FOFormula.neg φ).subst x t = .neg (φ.subst x t) := rfl
@[simp] theorem FOFormula.subst_conj (φ ψ : FOFormula) (x : ObjSym) (t : FOTerm) :
    (FOFormula.conj φ ψ).subst x t = .conj (φ.subst x t) (ψ.subst x t) := rfl
@[simp] theorem FOFormula.subst_disj (φ ψ : FOFormula) (x : ObjSym) (t : FOTerm) :
    (FOFormula.disj φ ψ).subst x t = .disj (φ.subst x t) (ψ.subst x t) := rfl
@[simp] theorem FOFormula.subst_imp (φ ψ : FOFormula) (x : ObjSym) (t : FOTerm) :
    (FOFormula.imp φ ψ).subst x t = .imp (φ.subst x t) (ψ.subst x t) := rfl
@[simp] theorem FOFormula.complexity_subst (φ : FOFormula) (x : ObjSym) (t : FOTerm) :
    (φ.subst x t).complexity = φ.complexity := φ.complexity_simulSubst _
@[simp] theorem FOFormula.subst_self (φ : FOFormula) (x : ObjSym) :
    φ.subst x (FOTerm.var x) = φ := by simp [FOFormula.subst]

theorem FOFormula.subst_of_not_mem_freeObjs {φ : FOFormula} {x : ObjSym}
    (hx : x ∉ φ.freeObjs) (t : FOTerm) : φ.subst x t = φ := by
  refine (FOFormula.simulSubst_congr_freeObjs fun z hz ↦ ?_).trans φ.simulSubst_var
  have hzx : z ≠ x := fun h ↦ hx (h ▸ hz)
  exact Function.update_of_ne hzx t FOTerm.var

@[simp] theorem FOFormula.subst_all_self (x : ObjSym) (ψ : FOFormula) (t : FOTerm) :
    (FOFormula.all x ψ).subst x t = .all x ψ :=
  FOFormula.subst_of_not_mem_freeObjs (Finset.notMem_erase x ψ.freeObjs) t
@[simp] theorem FOFormula.subst_ex_self (x : ObjSym) (ψ : FOFormula) (t : FOTerm) :
    (FOFormula.ex x ψ).subst x t = .ex x ψ :=
  FOFormula.subst_of_not_mem_freeObjs (Finset.notMem_erase x ψ.freeObjs) t

private theorem subst_not_captured {x y : ObjSym} {ψ : FOFormula} {t : FOTerm}
    (h : y ∉ t.freeObjs ∨ x ∉ ψ.freeObjs) :
    y ∉ (ψ.freeObjs.erase y).biUnion fun z ↦ (Function.update FOTerm.var x t z).freeObjs := by
  intro hmem; rcases Finset.mem_biUnion.mp hmem with ⟨z, hz, hyz⟩
  rcases Finset.mem_erase.mp hz with ⟨hzy, hzψ⟩
  by_cases hzx : z = x
  · subst hzx; simp only [Function.update_self] at hyz
    exact h.elim (fun h1 ↦ h1 hyz) (fun h2 ↦ h2 hzψ)
  · simp only [Function.update_of_ne hzx, FOTerm.freeObjs_var, Finset.mem_singleton] at hyz
    exact hzy hyz.symm

theorem FOFormula.subst_all_of_not_mem {x y : ObjSym} {ψ : FOFormula} {t : FOTerm}
    (hyx : y ≠ x) (h : y ∉ t.freeObjs ∨ x ∉ ψ.freeObjs) :
    (FOFormula.all y ψ).subst x t = .all y (ψ.subst x t) := by
  have hupd : Function.update (Function.update FOTerm.var x t) y (FOTerm.var y) =
      Function.update FOTerm.var x t := by
    rw [Function.update_comm hyx.symm, Function.update_eq_self]
  simp [FOFormula.subst, FOFormula.simulSubst, subst_not_captured h, hupd]

theorem FOFormula.subst_ex_of_not_mem {x y : ObjSym} {ψ : FOFormula} {t : FOTerm}
    (hyx : y ≠ x) (h : y ∉ t.freeObjs ∨ x ∉ ψ.freeObjs) :
    (FOFormula.ex y ψ).subst x t = .ex y (ψ.subst x t) := by
  have hupd : Function.update (Function.update FOTerm.var x t) y (FOTerm.var y) =
      Function.update FOTerm.var x t := by
    rw [Function.update_comm hyx.symm, Function.update_eq_self]
  simp [FOFormula.subst, FOFormula.simulSubst, subst_not_captured h, hupd]

theorem FOFormula.freeObjs_subst_subset (φ : FOFormula) (x : ObjSym) (t : FOTerm) :
    (φ.subst x t).freeObjs ⊆ φ.freeObjs.erase x ∪ t.freeObjs := by
  rw [FOFormula.subst, FOFormula.freeObjs_simulSubst]
  intro z hz; rcases Finset.mem_biUnion.mp hz with ⟨w, hw, hzw⟩
  by_cases hwx : w = x
  · subst hwx; simp only [Function.update_self] at hzw; exact Finset.mem_union_right _ hzw
  · simp only [Function.update_of_ne hwx, FOTerm.freeObjs_var, Finset.mem_singleton] at hzw
    subst hzw; exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hwx, hw⟩)

/-- Substitution $\Gamma[t/x] = \{\varphi[t/x] \mid \varphi \in \Gamma\}$ on a formula set. -/
@[expose] def substFinset (Γ : Finset FOFormula) (x : ObjSym) (t : FOTerm) : Finset FOFormula :=
  Γ.image fun φ ↦ φ.subst x t

@[simp] theorem mem_substFinset {Γ : Finset FOFormula} {x : ObjSym} {t : FOTerm} {ψ : FOFormula} :
    ψ ∈ substFinset Γ x t ↔ ∃ φ ∈ Γ, φ.subst x t = ψ := by simp [substFinset]

theorem substFinset_of_not_mem_freeObjs {Γ : Finset FOFormula} {x : ObjSym}
    (hx : x ∉ freeObjsFinset Γ) (t : FOTerm) : substFinset Γ x t = Γ := by
  ext φ; simp only [mem_substFinset]
  exact ⟨fun ⟨ψ, hψ, h⟩ ↦ h ▸ by
      rwa [FOFormula.subst_of_not_mem_freeObjs
        (fun hm ↦ hx (mem_freeObjsFinset.mpr ⟨ψ, hψ, hm⟩))],
    fun hφ ↦ ⟨φ, hφ, FOFormula.subst_of_not_mem_freeObjs
      (fun hm ↦ hx (mem_freeObjsFinset.mpr ⟨φ, hφ, hm⟩)) t⟩⟩

/-- Simultaneous substitution mapping `xs` to `ts` and fixing all other object symbols. -/
@[expose] def substMapOfLists : List ObjSym → List FOTerm → ObjSym → FOTerm
  | [], _, z | _, [], z => FOTerm.var z
  | x :: xs, t :: ts, z => if z = x then t else substMapOfLists xs ts z

@[simp] theorem substMapOfLists_nil_left (ts : List FOTerm) (z : ObjSym) :
    substMapOfLists [] ts z = FOTerm.var z := rfl
@[simp] theorem substMapOfLists_nil_right (xs : List ObjSym) (z : ObjSym) :
    substMapOfLists xs [] z = FOTerm.var z := by cases xs <;> rfl

/-- Builds a two-variable substitution $[t/x, s/y]$ for the equality rule `(=L)`. -/
@[expose] def substPairMap (x : ObjSym) (t : FOTerm) (y : ObjSym) (s : FOTerm) (z : ObjSym) : FOTerm
    :=
  if z = x then t else if z = y then s else FOTerm.var z

@[simp] theorem substPairMap_fst (x : ObjSym) (t : FOTerm) (y : ObjSym) (s : FOTerm) :
    substPairMap x t y s x = t := by simp [substPairMap]
@[simp] theorem substPairMap_snd {x y : ObjSym} (hxy : y ≠ x) (t s : FOTerm) :
    substPairMap x t y s y = s := by simp [substPairMap, hxy]

/-- Two-variable simultaneous substitution $\varphi[t/x, s/y]$. -/
@[expose] def FOFormula.substPair (φ : FOFormula) (x : ObjSym) (t : FOTerm) (y : ObjSym) (s :
    FOTerm) :
    FOFormula := φ.simulSubst (substPairMap x t y s)

/-- Unfolding lemma for `FOFormula.substPair`. -/
theorem FOFormula.substPair_def (φ : FOFormula) (x : ObjSym) (t : FOTerm) (y : ObjSym)
    (s : FOTerm) : φ.substPair x t y s = φ.simulSubst (substPairMap x t y s) := rfl
@[simp] theorem FOFormula.complexity_substPair (φ : FOFormula) (x : ObjSym) (t : FOTerm)
    (y : ObjSym) (s : FOTerm) : (φ.substPair x t y s).complexity = φ.complexity :=
  φ.complexity_simulSubst _

/-- Two-variable simultaneous substitution $\Gamma[t/x, s/y]$ on a finite set of formulas. -/
@[expose] def substPairFinset (Γ : Finset FOFormula) (x : ObjSym) (t : FOTerm)
    (y : ObjSym) (s : FOTerm) : Finset FOFormula := Γ.image fun φ ↦ φ.substPair x t y s

@[simp] theorem mem_substPairFinset {Γ : Finset FOFormula} {x y : ObjSym} {t s : FOTerm}
    {ψ : FOFormula} : ψ ∈ substPairFinset Γ x t y s ↔ ∃ φ ∈ Γ, φ.substPair x t y s = ψ := by
  simp [substPairFinset]

/-- Predicate symbols occurring positively or negatively in an $\mathrm{FO}$-formula $\varphi$. -/
@[expose] def FOFormula.predsByPolarity : Bool → FOFormula → Finset PredSym
  | _, .top | _, .bot | _, .eq _ _ | false, .atom _ _ => ∅
  | true, .atom P _ => {P}
  | pol, .neg φ => φ.predsByPolarity (!pol)
  | pol, .conj φ ψ | pol, .disj φ ψ => φ.predsByPolarity pol ∪ ψ.predsByPolarity pol
  | pol, .imp φ ψ => φ.predsByPolarity (!pol) ∪ ψ.predsByPolarity pol
  | pol, .all _ φ | pol, .ex _ φ => φ.predsByPolarity pol

/-- Predicate symbols occurring positively in $\varphi$. -/
@[expose] def FOFormula.posPreds (φ : FOFormula) : Finset PredSym := φ.predsByPolarity true
/-- Predicate symbols occurring negatively in $\varphi$. -/
@[expose] def FOFormula.negPreds (φ : FOFormula) : Finset PredSym := φ.predsByPolarity false

@[simp] theorem FOFormula.posPreds_atom (P : PredSym) (args : Fin P.arity → FOTerm) :
    (FOFormula.atom P args).posPreds = {P} := rfl
@[simp] theorem FOFormula.negPreds_atom (P : PredSym) (args : Fin P.arity → FOTerm) :
    (FOFormula.atom P args).negPreds = ∅ := rfl
@[simp] theorem FOFormula.posPreds_neg (φ : FOFormula) :
    (FOFormula.neg φ).posPreds = φ.negPreds := rfl
@[simp] theorem FOFormula.negPreds_neg (φ : FOFormula) :
    (FOFormula.neg φ).negPreds = φ.posPreds := rfl

/-- All predicate symbols occurring in $\varphi$. -/
@[expose] def FOFormula.allPreds (φ : FOFormula) : Finset PredSym := φ.posPreds ∪ φ.negPreds

@[simp] theorem FOFormula.mem_allPreds {φ : FOFormula} {P : PredSym} :
    P ∈ φ.allPreds ↔ P ∈ φ.posPreds ∨ P ∈ φ.negPreds := by simp [FOFormula.allPreds]
@[simp] theorem FOFormula.predsByPolarity_simulSubst (pol : Bool) (φ : FOFormula)
    (σ : ObjSym → FOTerm) : (φ.simulSubst σ).predsByPolarity pol = φ.predsByPolarity pol := by
  induction φ generalizing pol σ with
  | top | bot | eq _ _ => rfl
  | atom _ _ => cases pol <;> rfl
  | neg _ ih => exact ih (!pol) σ
  | conj _ _ ih₁ ih₂ | disj _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    simp [FOFormula.predsByPolarity, ih₁, ih₂]
  | all _ _ ih | ex _ _ ih => simp only [FOFormula.simulSubst]; split_ifs <;> exact ih pol _
@[simp] theorem FOFormula.allPreds_simulSubst (φ : FOFormula) (σ : ObjSym → FOTerm) :
    (φ.simulSubst σ).allPreds = φ.allPreds := by
  simp [FOFormula.allPreds, FOFormula.posPreds, FOFormula.negPreds]

/-- An $\mathrm{FO}$-formula is positive when it is free of $\lnot$ and $\Rightarrow$. -/
@[expose] def FOFormula.IsPositiveBody : FOFormula → Prop
  | .top | .bot | .eq _ _ | .atom _ _ => True
  | .neg _ | .imp _ _ => False
  | .conj φ ψ | .disj φ ψ => φ.IsPositiveBody ∧ ψ.IsPositiveBody
  | .all _ φ | .ex _ φ => φ.IsPositiveBody

@[simp] theorem FOFormula.isPositiveBody_top : FOFormula.top.IsPositiveBody := trivial
@[simp] theorem FOFormula.isPositiveBody_atom (P : PredSym) (args : Fin P.arity → FOTerm) :
    (FOFormula.atom P args).IsPositiveBody := by cases P; trivial
@[simp] theorem FOFormula.not_isPositiveBody_neg (φ : FOFormula) :
    ¬ (FOFormula.neg φ).IsPositiveBody := id
@[simp] theorem FOFormula.isPositiveBody_simulSubst (φ : FOFormula) (σ : ObjSym → FOTerm) :
    (φ.simulSubst σ).IsPositiveBody ↔ φ.IsPositiveBody := by
  induction φ generalizing σ with
  | top | bot | eq _ _ | atom _ _ | neg _ | imp _ _ => rfl
  | conj _ _ ih₁ ih₂ | disj _ _ ih₁ ih₂ => simp [FOFormula.IsPositiveBody, ih₁, ih₂]
  | all _ _ ih | ex _ _ ih => simp only [FOFormula.simulSubst]; split_ifs <;> exact ih _

/-- A definitional rule $\forall \bar{x} : P(\bar{t}) \leftarrow \varphi$ (`def:definitions`). -/
structure DefRule where
  /-- Tuple of universally quantified object symbols $\bar{x}$. -/
  vars : List ObjSym
  /-- Head predicate symbol $P$. -/
  headPred : PredSym
  /-- Tuple of argument terms $\bar{t}$ in the head $P(\bar{t})$. -/
  headArgs : Fin headPred.arity → FOTerm
  /-- Body $\mathrm{FO}$-formula $\varphi$. -/
  body : FOFormula
  deriving DecidableEq

instance instCountableDefRule : Countable DefRule :=
  Function.Injective.countable
    (f := fun r : DefRule ↦ (r.vars, r.headPred, List.ofFn r.headArgs, r.body))
    fun ⟨_, _, a₁, _⟩ ⟨_, _, a₂, _⟩ h ↦ by
      simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, hlist, rfl⟩
      congr 1; funext i
      have hi : (List.ofFn a₁)[i.1]'(by simp) = (List.ofFn a₂)[i.1]'(by simp) := by
        simp only [hlist]
      simpa using hi

/-- The head atom $P(\bar{t})$ of a definitional rule. -/
@[expose] def DefRule.headAtom (r : DefRule) : FOFormula := .atom r.headPred r.headArgs

@[simp] theorem DefRule.headAtom_def (r : DefRule) :
    r.headAtom = .atom r.headPred r.headArgs := rfl

/-- Head atom $P(\bar{t}[\bar{s}/\bar{x}])$ of a definitional rule instantiated at $\bar{s}$. -/
@[expose] def DefRule.instHead (r : DefRule) (ss : List FOTerm) : FOFormula :=
  .atom r.headPred fun i ↦ (r.headArgs i).simulSubst (substMapOfLists r.vars ss)

@[simp] theorem DefRule.instHead_def (r : DefRule) (ss : List FOTerm) :
    r.instHead ss =
      .atom r.headPred fun i ↦ (r.headArgs i).simulSubst (substMapOfLists r.vars ss) := rfl

/-- Body formula $\varphi[\bar{s}/\bar{x}]$ of a definitional rule instantiated at $\bar{s}$. -/
@[expose] def DefRule.instBody (r : DefRule) (ss : List FOTerm) : FOFormula :=
  r.body.simulSubst (substMapOfLists r.vars ss)

@[simp] theorem DefRule.instBody_def (r : DefRule) (ss : List FOTerm) :
    r.instBody ss = r.body.simulSubst (substMapOfLists r.vars ss) := rfl

/-- Free object symbols of a definitional rule $\forall \bar{x} : P(\bar{t}) \leftarrow \varphi$. -/
@[expose] def DefRule.freeObjs (r : DefRule) : Finset ObjSym :=
  (r.headAtom.freeObjs ∪ r.body.freeObjs).filter fun x ↦ x ∉ r.vars

/-- Non-logical symbols occurring in a definitional rule. -/
@[expose] def DefRule.syms (r : DefRule) : Finset NonLogicalSym :=
  (r.headAtom.voc ∪ r.body.voc).filter fun γ ↦ ∀ x ∈ r.vars, γ ≠ .func (FuncSym.ofObj x)

/-- An $\mathrm{FO(ID)}$-definition $\Phi$ is a finite set of definitional rules. -/
abbrev FOIDDef : Type := Finset DefRule

instance instCountableFOIDDef : Countable FOIDDef := inferInstance

/-- The set $\mathrm{def}(\Phi)$ of defined predicates of a definition $\Phi$. -/
@[expose] def FOIDDef.defPreds (Φ : FOIDDef) : Finset PredSym := Φ.image DefRule.headPred

@[simp] theorem FOIDDef.mem_defPreds {Φ : FOIDDef} {P : PredSym} :
    P ∈ FOIDDef.defPreds Φ ↔ ∃ r ∈ Φ, r.headPred = P := by simp [FOIDDef.defPreds]

/-- The set $\mathrm{sym}(\Phi)$ of all non-logical symbols occurring in $\Phi$. -/
@[expose] def FOIDDef.syms (Φ : FOIDDef) : Finset NonLogicalSym := Φ.biUnion DefRule.syms

/-- Parameters $\mathrm{pars}(\Phi) = \mathrm{sym}(\Phi) \setminus \mathrm{def}(\Phi)$ of $\Phi$. -/
@[expose] def FOIDDef.pars (Φ : FOIDDef) : Finset NonLogicalSym :=
  (FOIDDef.syms Φ).filter fun γ ↦ ∀ P ∈ FOIDDef.defPreds Φ, γ ≠ .pred P

@[simp] theorem FOIDDef.mem_pars {Φ : FOIDDef} {γ : NonLogicalSym} :
    γ ∈ FOIDDef.pars Φ ↔ γ ∈ FOIDDef.syms Φ ∧ ∀ P ∈ FOIDDef.defPreds Φ, γ ≠ .pred P := by
  simp [FOIDDef.pars]

/-- Free object symbols $\mathrm{Free}(\Phi)$ of a definition $\Phi$. -/
@[expose] def FOIDDef.freeObjs (Φ : FOIDDef) : Finset ObjSym := Φ.biUnion DefRule.freeObjs

@[simp] theorem FOIDDef.mem_freeObjs {Φ : FOIDDef} {x : ObjSym} :
    x ∈ FOIDDef.freeObjs Φ ↔ ∃ r ∈ Φ, x ∈ r.freeObjs := by simp [FOIDDef.freeObjs]

/-- Predicate symbols occurring negatively in the body of some rule of $\Phi$. -/
@[expose] def FOIDDef.negBodyPreds (Φ : FOIDDef) : Finset PredSym :=
 Φ.biUnion fun r ↦ r.body.negPreds

@[simp] theorem FOIDDef.mem_negBodyPreds {Φ : FOIDDef} {Q : PredSym} :
    Q ∈ FOIDDef.negBodyPreds Φ ↔ ∃ r ∈ Φ, Q ∈ r.body.negPreds := by simp [FOIDDef.negBodyPreds]

/-- A definition $\Phi$ is positive if the body of every definitional rule in $\Phi$ is positive. -/
@[expose] def FOIDDef.IsPositive (Φ : FOIDDef) : Prop := ∀ r ∈ Φ, r.body.IsPositiveBody

@[simp] theorem FOIDDef.isPositive_iff (Φ : FOIDDef) :
    FOIDDef.IsPositive Φ ↔ ∀ r ∈ Φ, r.body.IsPositiveBody := Iff.rfl

/-- Stratification $\ell : \mathrm{PredSym} \to \mathbb{N}$ of a definition $\Phi$. -/
@[expose] def FOIDDef.IsStratification (Φ : FOIDDef) (ℓ : PredSym → ℕ) : Prop :=
  ∀ r ∈ Φ, ∀ Q ∈ FOIDDef.defPreds Φ,
    (Q ∈ r.body.allPreds → ℓ Q ≤ ℓ r.headPred) ∧ (Q ∈ r.body.negPreds → ℓ Q < ℓ r.headPred)

/-- A definition $\Phi$ is stratified if it admits a stratification $\ell$. -/
@[expose] def FOIDDef.IsStratified (Φ : FOIDDef) : Prop :=
  ∃ ℓ : PredSym → ℕ, FOIDDef.IsStratification Φ ℓ

@[simp] theorem FOIDDef.isStratified_iff (Φ : FOIDDef) :
    FOIDDef.IsStratified Φ ↔ ∃ ℓ : PredSym → ℕ, FOIDDef.IsStratification Φ ℓ := Iff.rfl

/-- Formulas of $\mathrm{FO(ID)}$, extending $\mathrm{FO}$-formulas with inductive definitions. -/
inductive FOIDFormula : Type
  | fo (φ : FOFormula) : FOIDFormula
  | defn (Φ : FOIDDef) : FOIDFormula
  | neg (φ : FOIDFormula) : FOIDFormula
  | conj (φ ψ : FOIDFormula) : FOIDFormula
  | disj (φ ψ : FOIDFormula) : FOIDFormula
  | imp (φ ψ : FOIDFormula) : FOIDFormula
  | all (x : ObjSym) (φ : FOIDFormula) : FOIDFormula
  | ex (x : ObjSym) (φ : FOIDFormula) : FOIDFormula
  deriving DecidableEq

/-! ### Section 2.2 & Appendix A: Well-Founded Semantics -/

/-- Truth values $\mathbf{f}$ (false), $\mathbf{u}$ (unknown), and $\mathbf{t}$ (true). -/
inductive ThreeVal : Type
  | f : ThreeVal
  | u : ThreeVal
  | t : ThreeVal
  deriving DecidableEq

/-- Numerical rank in the truth order $\le_{\mathrm{t}}$: $\mathbf{f} < \mathbf{u} < \mathbf{t}$. -/
@[expose] def ThreeVal.rankT : ThreeVal → ℕ
  | .f => 0
  | .u => 1
  | .t => 2

@[simp] theorem ThreeVal.rankT_f : ThreeVal.f.rankT = 0 := rfl
@[simp] theorem ThreeVal.rankT_u : ThreeVal.u.rankT = 1 := rfl
@[simp] theorem ThreeVal.rankT_t : ThreeVal.t.rankT = 2 := rfl

/-- Kleene truth-value negation. -/
@[expose] def ThreeVal.neg : ThreeVal → ThreeVal
  | .f => .t
  | .u => .u
  | .t => .f

@[simp] theorem ThreeVal.neg_f : ThreeVal.f.neg = .t := rfl
@[simp] theorem ThreeVal.neg_u : ThreeVal.u.neg = .u := rfl
@[simp] theorem ThreeVal.neg_t : ThreeVal.t.neg = .f := rfl
@[simp] theorem ThreeVal.neg_neg (v : ThreeVal) : v.neg.neg = v := by cases v <;> rfl

/-- Truth order $\le_{\mathrm{t}}$ on `ThreeVal`. -/
@[expose] def ThreeVal.leT (v₁ v₂ : ThreeVal) : Prop := v₁.rankT ≤ v₂.rankT

/-- Strict truth order $<_{\mathrm{t}}$. -/
@[expose] def ThreeVal.ltT (v₁ v₂ : ThreeVal) : Prop := v₁.rankT < v₂.rankT

@[simp] theorem ThreeVal.ltT_iff (v₁ v₂ : ThreeVal) :
    v₁.ltT v₂ ↔ v₁.rankT < v₂.rankT := Iff.rfl

/-- Precision order $\le_{\mathrm{p}}$ defined by
$\mathbf{u} \le_{\mathrm{p}} \mathbf{f}, \mathbf{t}$ (and reflexivity). -/
@[expose] def ThreeVal.leP (v₁ v₂ : ThreeVal) : Prop := v₁ = .u ∨ v₁ = v₂

@[simp] theorem ThreeVal.u_leP (v : ThreeVal) : ThreeVal.u.leP v := Or.inl rfl
@[simp] theorem ThreeVal.leP_refl (v : ThreeVal) : v.leP v := Or.inr rfl

/-- A truth value is two-valued if it lies in $\{\mathbf{f}, \mathbf{t}\}$. -/
@[expose] def ThreeVal.IsTwoValued (v : ThreeVal) : Prop := v ≠ .u

@[simp] theorem ThreeVal.isTwoValued_f : ThreeVal.f.IsTwoValued := fun h ↦ by cases h
@[simp] theorem ThreeVal.isTwoValued_t : ThreeVal.t.IsTwoValued := fun h ↦ by cases h
@[simp] theorem ThreeVal.not_isTwoValued_u : ¬ ThreeVal.u.IsTwoValued := by
  simp [ThreeVal.IsTwoValued]

/-- Minimum with respect to $\le_{\mathrm{t}}$ (Kleene conjunction). -/
@[expose] def ThreeVal.minT (v₁ v₂ : ThreeVal) : ThreeVal := if v₁.rankT ≤ v₂.rankT then v₁ else v₂

/-- Maximum with respect to $\le_{\mathrm{t}}$ (Kleene disjunction). -/
@[expose] def ThreeVal.maxT (v₁ v₂ : ThreeVal) : ThreeVal := if v₁.rankT ≤ v₂.rankT then v₂ else v₁

@[simp] theorem ThreeVal.minT_t_left (v : ThreeVal) : ThreeVal.t.minT v = v := by cases v <;> rfl
@[simp] theorem ThreeVal.minT_f_left (v : ThreeVal) : ThreeVal.f.minT v = .f := by cases v <;> rfl
@[simp] theorem ThreeVal.maxT_t_left (v : ThreeVal) : ThreeVal.t.maxT v = .t := by cases v <;> rfl
@[simp] theorem ThreeVal.maxT_f_left (v : ThreeVal) : ThreeVal.f.maxT v = v := by cases v <;> rfl

/-- Infimum $\min_{\le_{\mathrm{t}}}$ of truth values (Kleene universal quantification). -/
@[expose] noncomputable def ThreeVal.infT (S : Set ThreeVal) : ThreeVal :=
  @ite _ (ThreeVal.f ∈ S) (Classical.propDecidable _) .f
    (@ite _ (ThreeVal.u ∈ S) (Classical.propDecidable _) .u .t)

/-- Supremum $\max_{\le_{\mathrm{t}}}$ of truth values (Kleene existential quantification). -/
@[expose] noncomputable def ThreeVal.supT (S : Set ThreeVal) : ThreeVal :=
  @ite _ (ThreeVal.t ∈ S) (Classical.propDecidable _) .t
    (@ite _ (ThreeVal.u ∈ S) (Classical.propDecidable _) .u .f)

/-- Embeds a classical `Bool` into `ThreeVal`. -/
@[expose] def Bool.toThreeVal : Bool → ThreeVal
  | true => .t
  | false => .f

@[simp] theorem Bool.toThreeVal_true : Bool.toThreeVal true = .t := rfl
@[simp] theorem Bool.toThreeVal_false : Bool.toThreeVal false = .f := rfl
@[simp] theorem Bool.isTwoValued_toThreeVal (b : Bool) : (Bool.toThreeVal b).IsTwoValued := by
  cases b <;> simp

/-- Three-valued structure $\mathfrak{A}$ with domain $D$ and arity-indexed interpretations. -/
@[ext]
structure ThreeValStruct (D : Type*) where
  /-- Vocabulary $\mathsf{voc}(\mathfrak{A})$ of interpreted non-logical symbols. -/
  voc : Vocabulary
  /-- Interpretation $f^{\mathfrak{A}} : D^{\mathsf{ar}(f)} \to D$ of function symbols. -/
  interpFunc : (f : FuncSym) → (Fin f.arity → D) → D
  /-- Interpretation $P^{\mathfrak{A}} : D^{\mathsf{ar}(P)} \to \mathrm{ThreeVal}$. -/
  interpPred : (P : PredSym) → (Fin P.arity → D) → ThreeVal

/-- Two-valued structure $\mathcal{I}$ with domain $D$ and arity-indexed interpretations. -/
@[ext]
structure TwoValStruct (D : Type*) where
  /-- Vocabulary $\mathsf{voc}(\mathcal{I})$ of interpreted non-logical symbols. -/
  voc : Vocabulary
  /-- Interpretation $f^{\mathcal{I}} : D^{\mathsf{ar}(f)} \to D$ of function symbols. -/
  interpFunc : (f : FuncSym) → (Fin f.arity → D) → D
  /-- Interpretation $P^{\mathcal{I}} \subseteq D^{\mathsf{ar}(P)}$ of predicate symbols. -/
  interpPred : (P : PredSym) → (Fin P.arity → D) → Bool

/-- Views a two-valued structure $\mathcal{I}$ as a maximally precise three-valued structure. -/
@[expose] def TwoValStruct.toThreeValStruct {D : Type*} (I : TwoValStruct D) :
    ThreeValStruct D where
  voc := I.voc
  interpFunc := I.interpFunc
  interpPred P args := Bool.toThreeVal (I.interpPred P args)

@[simp] theorem TwoValStruct.toThreeValStruct_voc {D : Type*} (I : TwoValStruct D) :
    I.toThreeValStruct.voc = I.voc := rfl
@[simp] theorem TwoValStruct.toThreeValStruct_interpFunc {D : Type*} (I : TwoValStruct D) :
    I.toThreeValStruct.interpFunc = I.interpFunc := rfl
@[simp] theorem TwoValStruct.toThreeValStruct_interpPred {D : Type*} (I : TwoValStruct D)
    (P : PredSym) (args : Fin P.arity → D) :
    I.toThreeValStruct.interpPred P args = Bool.toThreeVal (I.interpPred P args) := rfl

/-- $\mathfrak{A}$ is two-valued on `PSet` if every $P \in \mathrm{PSet}$ is two-valued. -/
@[expose] def ThreeValStruct.IsTwoValuedOn {D : Type*} (A : ThreeValStruct D)
    (PSet : Finset PredSym) : Prop :=
  ∀ P ∈ PSet, ∀ args : Fin P.arity → D, (A.interpPred P args).IsTwoValued

@[simp] theorem ThreeValStruct.isTwoValuedOn_iff {D : Type*} (A : ThreeValStruct D)
    (PSet : Finset PredSym) : A.IsTwoValuedOn PSet ↔
      ∀ P ∈ PSet, ∀ args : Fin P.arity → D, (A.interpPred P args).IsTwoValued := by rfl

/-- $\mathfrak{A}$ is globally two-valued if every predicate symbol takes two-valued values. -/
@[expose] def ThreeValStruct.IsTwoValued {D : Type*} (A : ThreeValStruct D) : Prop :=
  ∀ (P : PredSym) (args : Fin P.arity → D), (A.interpPred P args).IsTwoValued

@[simp] theorem TwoValStruct.isTwoValued_toThreeValStruct {D : Type*} (I : TwoValStruct D) :
    I.toThreeValStruct.IsTwoValued := fun P args ↦
  Bool.isTwoValued_toThreeVal (I.interpPred P args)

/-- Pointwise truth order $\mathfrak{A} \le_{\mathrm{t}} \mathfrak{B}$. -/
@[expose] def ThreeValStruct.leT {D : Type*} (A B : ThreeValStruct D) : Prop :=
  A.voc = B.voc ∧ A.interpFunc = B.interpFunc ∧
    ∀ (P : PredSym) (args : Fin P.arity → D), (A.interpPred P args).leT (B.interpPred P args)

@[simp] theorem ThreeValStruct.leT_refl {D : Type*} (A : ThreeValStruct D) : A.leT A :=
  ⟨rfl, rfl, fun _ _ ↦ le_rfl⟩

/-- Pointwise precision order $\mathfrak{A} \le_{\mathrm{p}} \mathfrak{B}$. -/
@[expose] def ThreeValStruct.leP {D : Type*} (A B : ThreeValStruct D) : Prop :=
  A.voc = B.voc ∧ A.interpFunc = B.interpFunc ∧
    ∀ (P : PredSym) (args : Fin P.arity → D), (A.interpPred P args).leP (B.interpPred P args)

@[simp] theorem ThreeValStruct.leP_refl {D : Type*} (A : ThreeValStruct D) : A.leP A :=
  ⟨rfl, rfl, fun _ _ ↦ ThreeVal.leP_refl _⟩

/-- Expansion $\mathfrak{A}[x : a]$ updating the interpretation of the object symbol $x$ to $a$. -/
@[expose] def ThreeValStruct.updateObj {D : Type*} (A : ThreeValStruct D) (x : ObjSym) (a : D) :
    ThreeValStruct D where
  voc := insert (.func (FuncSym.ofObj x)) A.voc
  interpFunc f args := if f = FuncSym.ofObj x then a else A.interpFunc f args
  interpPred := A.interpPred

@[simp] theorem ThreeValStruct.updateObj_interpPred {D : Type*} (A : ThreeValStruct D)
    (x : ObjSym) (a : D) : (A.updateObj x a).interpPred = A.interpPred := rfl
@[simp] theorem ThreeValStruct.updateObj_interpFunc_self {D : Type*} (A : ThreeValStruct D)
    (x : ObjSym) (a : D) (args : Fin 0 → D) :
    (A.updateObj x a).interpFunc (FuncSym.ofObj x) args = a := by
  cases A; simp [ThreeValStruct.updateObj]
@[simp] theorem ThreeValStruct.updateObj_interpFunc_ofObj_ne {D : Type*} (A : ThreeValStruct D)
    {x z : ObjSym} (hzx : z ≠ x) (a : D) (args : Fin 0 → D) :
    (A.updateObj x a).interpFunc (FuncSym.ofObj z) args =
      A.interpFunc (FuncSym.ofObj z) args := by cases A; simp [ThreeValStruct.updateObj, hzx]

theorem ThreeValStruct.updateObj_interpFunc_of_arity_ne_zero {D : Type*}
    (A : ThreeValStruct D) (x : ObjSym) (a : D) {f : FuncSym} (hf : f.arity ≠ 0) :
    (A.updateObj x a).interpFunc f = A.interpFunc f := by
  funext args; have hne : f ≠ FuncSym.ofObj x := by rintro rfl; exact hf rfl
  cases A; simp [ThreeValStruct.updateObj, hne]

@[simp] theorem ThreeValStruct.updateObj_updateObj_self {D : Type*} (A : ThreeValStruct D)
    (x : ObjSym) (a b : D) : (A.updateObj x a).updateObj x b = A.updateObj x b := by
  cases A; ext f args <;> simp [ThreeValStruct.updateObj]; split_ifs <;> rfl

theorem ThreeValStruct.updateObj_comm {D : Type*} (A : ThreeValStruct D)
    {x y : ObjSym} (hxy : x ≠ y) (a b : D) :
    (A.updateObj x a).updateObj y b = (A.updateObj y b).updateObj x a := by
  cases A; ext f args
  · simp [ThreeValStruct.updateObj, Set.insert_comm]
  · simp only [ThreeValStruct.updateObj]
    by_cases hy : f = FuncSym.ofObj y
    · subst hy; simp [hxy.symm]
    · simp [hy]
  · rfl

/-- Simultaneous expansion $\mathfrak{A}[\bar{x} : \bar{a}]$ updating a list of object symbols. -/
@[expose] def ThreeValStruct.updateObjs {D : Type*} (A : ThreeValStruct D) :
    List ObjSym → List D → ThreeValStruct D
  | [], _ | _, [] => A
  | x :: xs, a :: as => (A.updateObjs xs as).updateObj x a

@[simp] theorem ThreeValStruct.updateObjs_nil_left {D : Type*} (A : ThreeValStruct D)
    (as : List D) : A.updateObjs [] as = A := rfl
@[simp] theorem ThreeValStruct.updateObjs_nil_right {D : Type*} (A : ThreeValStruct D)
    (xs : List ObjSym) : A.updateObjs xs [] = A := by cases A; cases xs <;> rfl
@[simp] theorem ThreeValStruct.updateObjs_interpPred {D : Type*} (A : ThreeValStruct D)
    (xs : List ObjSym) (as : List D) (P : PredSym) :
    (A.updateObjs xs as).interpPred P = A.interpPred P := by
  cases A; cases P
  induction xs generalizing as with
  | nil => rfl
  | cons _ _ ih => cases as with | nil => rfl | cons _ as => exact ih as

theorem ThreeValStruct.updateObjs_interpFunc_of_arity_ne_zero {D : Type*}
    (A : ThreeValStruct D) (xs : List ObjSym) (as : List D) {f : FuncSym} (hf : f.arity ≠ 0) :
    (A.updateObjs xs as).interpFunc f = A.interpFunc f := by
  induction xs generalizing as with
  | nil => rfl
  | cons x xs ih =>
    cases as with
    | nil => rfl
    | cons a as =>
      exact ((A.updateObjs xs as).updateObj_interpFunc_of_arity_ne_zero x a hf).trans (ih as)

/-- Expansion $\mathcal{I}[x : a]$ of a two-valued structure $\mathcal{I}$. -/
@[expose] def TwoValStruct.updateObj {D : Type*} (I : TwoValStruct D) (x : ObjSym) (a : D) :
    TwoValStruct D where
  voc := insert (.func (FuncSym.ofObj x)) I.voc
  interpFunc f args := if f = FuncSym.ofObj x then a else I.interpFunc f args
  interpPred := I.interpPred

/-- Simultaneous expansion $\mathcal{I}[\bar{x} : \bar{a}]$ of a two-valued structure. -/
@[expose] def TwoValStruct.updateObjs {D : Type*} (I : TwoValStruct D) :
    List ObjSym → List D → TwoValStruct D
  | [], _ | _, [] => I
  | x :: xs, a :: as => (I.updateObjs xs as).updateObj x a

@[simp] theorem TwoValStruct.updateObjs_nil_left {D : Type*} (I : TwoValStruct D) (as : List D) :
    I.updateObjs [] as = I := rfl
@[simp] theorem TwoValStruct.toThreeValStruct_updateObj {D : Type*} (I : TwoValStruct D)
    (x : ObjSym) (a : D) :
    (I.updateObj x a).toThreeValStruct = I.toThreeValStruct.updateObj x a := rfl
@[simp] theorem TwoValStruct.toThreeValStruct_updateObjs {D : Type*} (I : TwoValStruct D)
    (xs : List ObjSym) (as : List D) :
    (I.updateObjs xs as).toThreeValStruct = I.toThreeValStruct.updateObjs xs as := by
  cases I
  induction xs generalizing as with
  | nil => rfl
  | cons _ _ ih =>
    cases as with
    | nil => rfl
    | cons _ _ => simp [TwoValStruct.updateObjs, ThreeValStruct.updateObjs, ih]

/-- Evaluation $t^{\mathfrak{A}} \in D$ of a first-order term $t$ in a function interpretation. -/
@[expose] def FOTerm.eval {D : Type*} (interpFunc : (f : FuncSym) → (Fin f.arity → D) → D) : FOTerm
    → D
  | .app f args => interpFunc f fun i ↦ (args i).eval interpFunc

@[simp] theorem FOTerm.eval_var {D : Type*} (interpFunc : ∀ f : FuncSym, (Fin f.arity → D) → D)
    (x : ObjSym) : (FOTerm.var x).eval interpFunc = interpFunc (FuncSym.ofObj x) Fin.elim0 :=
  congrArg (interpFunc (FuncSym.ofObj x)) (Subsingleton.elim _ Fin.elim0)
@[simp] theorem FOTerm.eval_app_of_arity_ne_zero {D : Type*}
    (interpFunc : ∀ f : FuncSym, (Fin f.arity → D) → D) {f : FuncSym} (_hf : f.arity ≠ 0)
    (args : Fin f.arity → FOTerm) :
    (FOTerm.app f args).eval interpFunc = interpFunc f fun i ↦ (args i).eval interpFunc := by
  conv_lhs => unfold FOTerm.eval

/-- Kleene truth evaluation $\varphi^{\mathfrak{A}}$ of an $\mathrm{FO}$-formula. -/
@[expose] noncomputable def FOFormula.eval {D : Type*} : ThreeValStruct D → FOFormula → ThreeVal
  | _, .top => .t
  | _, .bot => .f
  | A, .eq t s =>
    @ite _ (t.eval A.interpFunc = s.eval A.interpFunc) (Classical.propDecidable _) .t .f
  | A, .atom P args => A.interpPred P fun i ↦ (args i).eval A.interpFunc
  | A, .neg φ => (φ.eval A).neg
  | A, .conj φ ψ => (φ.eval A).minT (ψ.eval A)
  | A, .disj φ ψ => (φ.eval A).maxT (ψ.eval A)
  | A, .imp φ ψ => (φ.eval A).neg.maxT (ψ.eval A)
  | A, .all x φ => ThreeVal.infT { v | ∃ a : D, v = φ.eval (A.updateObj x a) }
  | A, .ex x φ => ThreeVal.supT { v | ∃ a : D, v = φ.eval (A.updateObj x a) }

@[simp] theorem FOFormula.eval_top {D : Type*} (A : ThreeValStruct D) :
    FOFormula.top.eval A = .t := rfl
@[simp] theorem FOFormula.eval_bot {D : Type*} (A : ThreeValStruct D) :
    FOFormula.bot.eval A = .f := rfl
@[simp] theorem FOFormula.eval_atom {D : Type*} (A : ThreeValStruct D) (P : PredSym)
    (args : Fin P.arity → FOTerm) :
    (FOFormula.atom P args).eval A = A.interpPred P fun i ↦ (args i).eval A.interpFunc := rfl
@[simp] theorem FOFormula.eval_neg {D : Type*} (A : ThreeValStruct D) (φ : FOFormula) :
    (FOFormula.neg φ).eval A = (φ.eval A).neg := rfl
@[simp] theorem FOFormula.eval_conj {D : Type*} (A : ThreeValStruct D) (φ ψ : FOFormula) :
    (FOFormula.conj φ ψ).eval A = (φ.eval A).minT (ψ.eval A) := rfl
@[simp] theorem FOFormula.eval_disj {D : Type*} (A : ThreeValStruct D) (φ ψ : FOFormula) :
    (FOFormula.disj φ ψ).eval A = (φ.eval A).maxT (ψ.eval A) := rfl
@[simp] theorem FOFormula.eval_imp {D : Type*} (A : ThreeValStruct D) (φ ψ : FOFormula) :
    (FOFormula.imp φ ψ).eval A = (φ.eval A).neg.maxT (ψ.eval A) := rfl

private theorem eval_eq_congr {D : Type*} {A B : ThreeValStruct D} {u₁ v₁ u₂ v₂ : FOTerm}
    (hu : u₁.eval A.interpFunc = u₂.eval B.interpFunc)
    (hv : v₁.eval A.interpFunc = v₂.eval B.interpFunc) :
    (FOFormula.eq u₁ v₁).eval A = (FOFormula.eq u₂ v₂).eval B := by
  by_cases heq : u₂.eval B.interpFunc = v₂.eval B.interpFunc <;>
    simp [FOFormula.eval, hu, hv, heq]

theorem FOTerm.eval_simulSubst {D : Type*}
    {fn₁ fn₂ : (f : FuncSym) → (Fin f.arity → D) → D} (t : FOTerm) (σ : ObjSym → FOTerm)
    (hfunc : ∀ (f : FuncSym), f.arity ≠ 0 → fn₁ f = fn₂ f)
    (hσ : ∀ z ∈ t.freeObjs, (σ z).eval fn₁ = fn₂ (FuncSym.ofObj z) Fin.elim0) :
    (t.simulSubst σ).eval fn₁ = t.eval fn₂ := by
  induction t with
  | app f args ih =>
    by_cases hf : f.arity = 0
    · have hm : f.name ∈ (FOTerm.app f args).freeObjs := by
        rw [FOTerm.eq_var_of_arity_eq_zero hf args]; exact Finset.mem_singleton_self _
      rw [FOTerm.eq_var_of_arity_eq_zero hf args, FOTerm.var_simulSubst, FOTerm.eval_var]
      exact hσ f.name hm
    · simp only [FOTerm.simulSubst_app_of_arity_ne_zero hf, FOTerm.eval_app_of_arity_ne_zero _ hf,
        hfunc f hf]
      congr 1; funext i; refine ih i fun z hz ↦ hσ z ?_
      rw [FOTerm.freeObjs_app_of_arity_ne_zero hf]
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hz⟩

theorem FOTerm.eval_congr_free {D : Type*}
    {fn₁ fn₂ : ∀ f : FuncSym, (Fin f.arity → D) → D} (t : FOTerm)
    (hfunc : ∀ f : FuncSym, f.arity ≠ 0 → fn₁ f = fn₂ f)
    (hfree : ∀ z ∈ t.freeObjs, fn₁ (FuncSym.ofObj z) Fin.elim0 = fn₂ (FuncSym.ofObj z) Fin.elim0) :
    t.eval fn₁ = t.eval fn₂ := by
  simpa only [FOTerm.simulSubst_var] using
    FOTerm.eval_simulSubst t FOTerm.var hfunc fun z hz ↦ by rw [FOTerm.eval_var, hfree z hz]

theorem FOTerm.eval_updateObj_of_not_mem_freeObjs {D : Type*} (A : ThreeValStruct D)
    {t : FOTerm} {x : ObjSym} (hx : x ∉ t.freeObjs) (a : D) :
    t.eval (A.updateObj x a).interpFunc = t.eval A.interpFunc :=
  FOTerm.eval_congr_free t (fun _ hf ↦ A.updateObj_interpFunc_of_arity_ne_zero x a hf)
    fun z hz ↦ by
      have hzx : z ≠ x := fun h ↦ hx (h ▸ hz)
      exact A.updateObj_interpFunc_ofObj_ne hzx a Fin.elim0

/-- Evaluation theorem for capture-avoiding simultaneous substitution on formulas. -/
theorem FOFormula.eval_simulSubst {D : Type*} (φ : FOFormula) (σ : ObjSym → FOTerm)
    {A B : ThreeValStruct D}
    (hfunc : ∀ (f : FuncSym), f.arity ≠ 0 → A.interpFunc f = B.interpFunc f)
    (hpred : ∀ P ∈ φ.allPreds, A.interpPred P = B.interpPred P)
    (hσ : ∀ z ∈ φ.freeObjs,
      (σ z).eval A.interpFunc = B.interpFunc (FuncSym.ofObj z) Fin.elim0) :
    (φ.simulSubst σ).eval A = φ.eval B := by
  induction φ generalizing σ A B with
  | top | bot => rfl
  | eq u v =>
    exact eval_eq_congr
      (FOTerm.eval_simulSubst u σ hfunc fun z hz ↦ hσ z (Finset.mem_union_left _ hz))
      (FOTerm.eval_simulSubst v σ hfunc fun z hz ↦ hσ z (Finset.mem_union_right _ hz))
  | atom P args =>
    have hP : A.interpPred P = B.interpPred P := hpred P (by simp [FOFormula.allPreds])
    have hargs : (fun i ↦ ((args i).simulSubst σ).eval A.interpFunc) =
        fun i ↦ (args i).eval B.interpFunc :=
      funext fun i ↦ FOTerm.eval_simulSubst (args i) σ hfunc fun z hz ↦
        hσ z (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hz⟩)
    simp only [FOFormula.simulSubst_atom, FOFormula.eval_atom, hP, hargs]
  | neg ψ ih =>
    refine congrArg ThreeVal.neg (ih σ hfunc (fun P hP ↦ hpred P ?_) hσ)
    simp only [FOFormula.mem_allPreds, FOFormula.posPreds_neg, FOFormula.negPreds_neg] at hP ⊢
    exact hP.symm
  | conj ψ χ ih₁ ih₂ | disj ψ χ ih₁ ih₂ | imp ψ χ ih₁ ih₂ =>
    have hp₁ : ∀ P ∈ ψ.allPreds, A.interpPred P = B.interpPred P := fun P hP ↦ hpred P (by
      simp only [FOFormula.allPreds, FOFormula.posPreds, FOFormula.negPreds,
        FOFormula.predsByPolarity, Finset.mem_union] at hP ⊢; tauto)
    have hp₂ : ∀ P ∈ χ.allPreds, A.interpPred P = B.interpPred P := fun P hP ↦ hpred P (by
      simp only [FOFormula.allPreds, FOFormula.posPreds, FOFormula.negPreds,
        FOFormula.predsByPolarity, Finset.mem_union] at hP ⊢; tauto)
    simp only [FOFormula.simulSubst, FOFormula.eval,
      ih₁ σ hfunc hp₁ (fun z hz ↦ hσ z (Finset.mem_union_left _ hz)),
      ih₂ σ hfunc hp₂ (fun z hz ↦ hσ z (Finset.mem_union_right _ hz))]
  | all y ψ ih | ex y ψ ih =>
    dsimp only [FOFormula.simulSubst]
    set cap := (ψ.freeObjs.erase y).biUnion fun z ↦ (σ z).freeObjs
    have hstep : ∀ (w : ObjSym), w ∉ cap → ∀ a : D,
        (ψ.simulSubst (Function.update σ y (FOTerm.var w))).eval (A.updateObj w a) =
          ψ.eval (B.updateObj y a) := by
      intro w hw a
      refine ih (Function.update σ y (FOTerm.var w)) (fun f hf ↦ ?_) hpred (fun z hz ↦ ?_)
      · rw [A.updateObj_interpFunc_of_arity_ne_zero w a hf,
          B.updateObj_interpFunc_of_arity_ne_zero y a hf]; exact hfunc f hf
      · by_cases hzy : z = y
        · subst hzy
          rw [Function.update_self, FOTerm.eval_var, A.updateObj_interpFunc_self,
            B.updateObj_interpFunc_self]
        · have hz_er : z ∈ ψ.freeObjs.erase y := Finset.mem_erase.mpr ⟨hzy, hz⟩
          have hw_not : w ∉ (σ z).freeObjs := fun hm ↦ hw (Finset.mem_biUnion.mpr ⟨z, hz_er, hm⟩)
          rw [Function.update_of_ne hzy, FOTerm.eval_updateObj_of_not_mem_freeObjs A hw_not a,
            hσ z hz_er, B.updateObj_interpFunc_ofObj_ne hzy]
    by_cases hy : y ∈ cap
    · rw [ite_eq_right (not_not.mpr hy)]
      have hw : (ψ.freeObjs ∪ cap).sup id + 1 ∉ cap := fun hm ↦
        fresh_sup_not_mem (ψ.freeObjs ∪ cap) (Finset.mem_union_right _ hm)
      simp only [FOFormula.eval, hstep _ hw]
    · rw [ite_eq_left hy]; simp only [FOFormula.eval, hstep y hy]

theorem FOFormula.eval_congr_free {D : Type*} (φ : FOFormula) {A B : ThreeValStruct D}
    (hfunc : ∀ f : FuncSym, f.arity ≠ 0 → A.interpFunc f = B.interpFunc f)
    (hpred : ∀ P ∈ φ.allPreds, A.interpPred P = B.interpPred P)
    (hfree : ∀ z ∈ φ.freeObjs,
      A.interpFunc (FuncSym.ofObj z) Fin.elim0 = B.interpFunc (FuncSym.ofObj z) Fin.elim0) :
    φ.eval A = φ.eval B := by
  simpa only [FOFormula.simulSubst_var] using
    FOFormula.eval_simulSubst φ FOTerm.var hfunc hpred fun z hz ↦ by
      rw [FOTerm.eval_var, hfree z hz]

theorem FOFormula.eval_updateObj_of_not_mem_freeObjs {D : Type*} (A : ThreeValStruct D)
    {φ : FOFormula} {x : ObjSym} (hx : x ∉ φ.freeObjs) (a : D) :
    φ.eval (A.updateObj x a) = φ.eval A :=
  FOFormula.eval_congr_free φ (fun _ hf ↦ A.updateObj_interpFunc_of_arity_ne_zero x a hf)
    (fun _ _ ↦ rfl) fun z hz ↦ by
      have hzx : z ≠ x := fun h ↦ hx (h ▸ hz)
      exact A.updateObj_interpFunc_ofObj_ne hzx a Fin.elim0

@[simp] theorem FOTerm.eval_subst {D : Type*} (A : ThreeValStruct D) (s : FOTerm) (x : ObjSym)
    (t : FOTerm) :
    (s.subst x t).eval A.interpFunc =
      s.eval (A.updateObj x (t.eval A.interpFunc)).interpFunc := by
  refine FOTerm.eval_simulSubst s _
    (fun _ hf ↦ (A.updateObj_interpFunc_of_arity_ne_zero x _ hf).symm) (fun z _ ↦ ?_)
  by_cases hzx : z = x
  · subst hzx; rw [Function.update_self, A.updateObj_interpFunc_self]
  · rw [Function.update_of_ne hzx, FOTerm.eval_var, A.updateObj_interpFunc_ofObj_ne hzx]

@[simp] theorem FOFormula.eval_subst {D : Type*} (A : ThreeValStruct D) (φ : FOFormula)
    (x : ObjSym) (t : FOTerm) :
    (φ.subst x t).eval A = φ.eval (A.updateObj x (t.eval A.interpFunc)) := by
  refine FOFormula.eval_simulSubst φ _
    (fun _ hf ↦ (A.updateObj_interpFunc_of_arity_ne_zero x _ hf).symm) (fun _ _ ↦ rfl)
    (fun z _ ↦ ?_)
  by_cases hzx : z = x
  · subst hzx; rw [Function.update_self, A.updateObj_interpFunc_self]
  · rw [Function.update_of_ne hzx, FOTerm.eval_var, A.updateObj_interpFunc_ofObj_ne hzx]

private theorem eval_substPair_eq {D : Type*} (A : ThreeValStruct D) (φ : FOFormula)
    (x : ObjSym) (t : FOTerm) (y : ObjSym) (s : FOTerm) :
    (φ.substPair x t y s).eval A =
      φ.eval ((A.updateObj y (s.eval A.interpFunc)).updateObj x (t.eval A.interpFunc)) := by
  refine FOFormula.eval_simulSubst φ _ (fun f hf ↦ ?_) (fun _ _ ↦ rfl) (fun z _ ↦ ?_)
  · rw [ThreeValStruct.updateObj_interpFunc_of_arity_ne_zero _ x _ hf,
      A.updateObj_interpFunc_of_arity_ne_zero y _ hf]
  · by_cases hzx : z = x
    · subst hzx; rw [substPairMap_fst, ThreeValStruct.updateObj_interpFunc_self]
    · rw [ThreeValStruct.updateObj_interpFunc_ofObj_ne _ hzx]
      by_cases hzy : z = y
      · subst hzy; rw [substPairMap_snd hzx, A.updateObj_interpFunc_self]
      · simp only [substPairMap, hzx, hzy, ↓reduceIte, FOTerm.eval_var]
        rw [A.updateObj_interpFunc_ofObj_ne hzy]

theorem FOFormula.eval_substPair_swap_of_eval_eq {D : Type*} (A : ThreeValStruct D)
    (φ : FOFormula) (x : ObjSym) {t s : FOTerm} (y : ObjSym)
    (hts : t.eval A.interpFunc = s.eval A.interpFunc) :
    (φ.substPair x t y s).eval A = (φ.substPair x s y t).eval A := by
  rw [eval_substPair_eq A, eval_substPair_eq A, hts]

theorem eval_substMapOfLists {D : Type*} (A : ThreeValStruct D)
    {xs : List ObjSym} {ts : List FOTerm} (hlen : ts.length = xs.length) (z : ObjSym) :
    (substMapOfLists xs ts z).eval A.interpFunc =
      (A.updateObjs xs (ts.map (FOTerm.eval A.interpFunc))).interpFunc
        (FuncSym.ofObj z) Fin.elim0 := by
  induction xs generalizing ts with
  | nil => cases ts with | nil => exact FOTerm.eval_var A.interpFunc z | cons _ _ => cases hlen
  | cons x xs ih =>
    cases ts with
    | nil => cases hlen
    | cons t ts =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [substMapOfLists, List.map_cons, ThreeValStruct.updateObjs]
      by_cases hzx : z = x
      · subst hzx; simp only [↓reduceIte, ThreeValStruct.updateObj_interpFunc_self]
      · simp only [hzx, ↓reduceIte]
        rw [ThreeValStruct.updateObj_interpFunc_ofObj_ne _ hzx, ih hlen]

theorem FOFormula.eval_simulSubst_substMapOfLists {D : Type*} (A : ThreeValStruct D)
    (φ : FOFormula) {xs : List ObjSym} {ts : List FOTerm} (hlen : ts.length = xs.length) :
    (φ.simulSubst (substMapOfLists xs ts)).eval A =
      φ.eval (A.updateObjs xs (ts.map (FOTerm.eval A.interpFunc))) :=
  FOFormula.eval_simulSubst φ _
    (fun _ hf ↦ (A.updateObjs_interpFunc_of_arity_ne_zero xs _ hf).symm)
    (fun P _ ↦ (A.updateObjs_interpPred xs _ P).symm)
    (fun z _ ↦ eval_substMapOfLists A hlen z)

/-- Three-valued satisfaction $\mathfrak{A} \models \varphi \iff
\varphi^{\mathfrak{A}} = \mathbf{t}$. -/
@[expose] def ThreeValStruct.ModelsFO {D : Type*} (A : ThreeValStruct D) (φ : FOFormula) : Prop :=
  φ.eval A = .t

@[simp] theorem ThreeValStruct.modelsFO_iff {D : Type*} (A : ThreeValStruct D) (φ : FOFormula) :
    A.ModelsFO φ ↔ φ.eval A = .t := by rfl

/-- Classical two-valued satisfaction $\mathcal{I} \models \varphi$. -/
@[expose] def TwoValStruct.ModelsFO {D : Type*} (I : TwoValStruct D) (φ : FOFormula) : Prop :=
  φ.eval I.toThreeValStruct = .t

@[simp] theorem TwoValStruct.modelsFO_iff {D : Type*} (I : TwoValStruct D) (φ : FOFormula) :
    I.ModelsFO φ ↔ φ.eval I.toThreeValStruct = .t := by rfl

/-- Every two-valued structure has a non-empty domain, witnessed by the $0$-ary object symbol
`0`. -/
theorem TwoValStruct.nonempty_domain {D : Type*} (I : TwoValStruct D) : Nonempty D :=
  ⟨I.interpFunc (FuncSym.ofObj 0) Fin.elim0⟩

/-- A domain atom $(P, \bar{a})$ over domain $D$, with $\bar{a} \in D^{\mathsf{ar}(P)}$. -/
@[ext]
structure DomainAtom (D : Type*) where
  /-- Predicate symbol $P$ of the domain atom. -/
  pred : PredSym
  /-- Argument tuple $\bar{a} \in D^{\mathsf{ar}(P)}$. -/
  args : Fin pred.arity → D

/-- Evaluates a domain atom $A = (P, \bar{a})$ in a three-valued structure $\mathfrak{A}$. -/
@[expose] def ThreeValStruct.evalAtom {D : Type*} (A : ThreeValStruct D) (atA : DomainAtom D) :
    ThreeVal :=
  A.interpPred atA.pred atA.args

@[simp] theorem ThreeValStruct.evalAtom_mk {D : Type*} (A : ThreeValStruct D) (P : PredSym)
    (args : Fin P.arity → D) : A.evalAtom ⟨P, args⟩ = A.interpPred P args := rfl

/-- The set $At_D^{\mathrm{PSet}}$ of domain atoms whose predicate symbol belongs to `PSet`. -/
@[expose] def domainAtomsOf {D : Type*} (PSet : Finset PredSym) : Set (DomainAtom D) :=
  { atA : DomainAtom D | atA.pred ∈ PSet }

@[simp] theorem mem_domainAtomsOf {D : Type*} {PSet : Finset PredSym} {atA : DomainAtom D} :
    atA ∈ domainAtomsOf (D := D) PSet ↔ atA.pred ∈ PSet := Iff.rfl

/-- Evaluates the merged body formula $\varphi_{P(\bar{a})}^{\mathfrak{A}}$ for
$A = (P, \bar{a})$. -/
@[expose] noncomputable def evalMergedBody {D : Type*} (Φ : FOIDDef) (A : ThreeValStruct D)
    (atA : DomainAtom D) : ThreeVal :=
  ThreeVal.supT { v | ∃ r ∈ Φ, ∃ hrP : r.headPred = atA.pred,
    ∃ as : List D, as.length = r.vars.length ∧
      (∀ i : Fin atA.pred.arity,
        (r.headArgs (i.cast (congrArg PredSym.arity hrP).symm)).eval
          (A.updateObjs r.vars as).interpFunc = atA.args i) ∧
      v = r.body.eval (A.updateObjs r.vars as) }

/-- Updates $\mathfrak{A}[U : v]$ by assigning truth value $v$ to all domain atoms in $U$. -/
@[expose] noncomputable def ThreeValStruct.setAtoms {D : Type*} (A : ThreeValStruct D)
    (U : Set (DomainAtom D)) (v : ThreeVal) : ThreeValStruct D where
  voc := A.voc
  interpFunc := A.interpFunc
  interpPred P args :=
    @ite _ ((⟨P, args⟩ : DomainAtom D) ∈ U) (Classical.propDecidable _) v (A.interpPred P args)

@[simp] theorem ThreeValStruct.setAtoms_voc {D : Type*} (A : ThreeValStruct D)
    (U : Set (DomainAtom D)) (v : ThreeVal) : (A.setAtoms U v).voc = A.voc := rfl
@[simp] theorem ThreeValStruct.setAtoms_interpFunc {D : Type*} (A : ThreeValStruct D)
    (U : Set (DomainAtom D)) (v : ThreeVal) : (A.setAtoms U v).interpFunc = A.interpFunc := rfl

/-- $\mathfrak{A}'$ is a $\Phi$-refinement of $\mathfrak{A}$ (`def:refinement`). -/
@[expose] def IsRefinement {D : Type*} (Φ : FOIDDef) (A A' : ThreeValStruct D) : Prop :=
  ∃ U : Set (DomainAtom D), U.Nonempty ∧ U ⊆ domainAtomsOf Φ.defPreds ∧
    (∀ atA ∈ U, A.evalAtom atA = .u) ∧
    ((A' = A.setAtoms U .t ∧ ∀ atA ∈ U, evalMergedBody Φ A atA = .t) ∨
     (A' = A.setAtoms U .f ∧ ∀ atA ∈ U, evalMergedBody Φ A' atA = .f))

/-- $\mathfrak{A}$ expands a $\Phi$-context $\mathcal{O}$ on functions and non-defined
predicates. -/
@[expose] def ThreeValStruct.ExpandsContext {D : Type*} (Φ : FOIDDef) (A : ThreeValStruct D)
    (O : TwoValStruct D) : Prop :=
  A.voc = O.voc ∧ A.interpFunc = O.interpFunc ∧
    ∀ P ∉ Φ.defPreds, ∀ args : Fin P.arity → D,
      A.interpPred P args = Bool.toThreeVal (O.interpPred P args)

/-- Initial three-valued structure $\mathfrak{A}_0$ mapping defined atoms to $\mathbf{u}$. -/
@[expose] def initThreeValStruct {D : Type*} (Φ : FOIDDef) (O : TwoValStruct D) : ThreeValStruct D
    where
  voc := O.voc
  interpFunc := O.interpFunc
  interpPred P args := if P ∈ Φ.defPreds then .u else Bool.toThreeVal (O.interpPred P args)

@[simp] theorem initThreeValStruct_evalAtom_of_mem {D : Type*} (Φ : FOIDDef) (O : TwoValStruct D)
    {atA : DomainAtom D} (hA : atA.pred ∈ FOIDDef.defPreds Φ) :
    (initThreeValStruct Φ O).evalAtom atA = .u := by
  cases O; simp only [initThreeValStruct, ThreeValStruct.evalAtom, hA, ↓reduceIte]

/-- $\mathfrak{A}_\lambda$ is the $\le_{\mathrm{p}}$-limit of $(\mathfrak{A}_i)_{i < \lambda}$. -/
@[expose] def IsPLimit {D : Type u} (Φ : FOIDDef) (O : TwoValStruct D) (lam : Ordinal.{u})
    (A : Ordinal.{u} → ThreeValStruct D) (Alam : ThreeValStruct D) : Prop :=
  Alam.ExpandsContext Φ O ∧ (∀ i < lam, (A i).leP Alam) ∧
    (∀ B : ThreeValStruct D, B.ExpandsContext Φ O → (∀ i < lam, (A i).leP B) → Alam.leP B)

/-- Transfinite well-founded induction $(\mathfrak{A}_i)_{0 \le i \le \beta}$ of $\Phi$ in
$\mathcal{O}$ (`def:well-founded-induction`). -/
structure IsWfInduction {D : Type u} (Φ : FOIDDef) (O : TwoValStruct D)
    (β : Ordinal.{u}) (A : Ordinal.{u} → ThreeValStruct D) : Prop where
  /-- Every stage $i \le \beta$ expands the $\Phi$-context $\mathcal{O}$. -/
  expands : ∀ i ≤ β, (A i).ExpandsContext Φ O
  /-- Stage $0$ maps all defined atoms of $\Phi$ to $\mathbf{u}$. -/
  init_zero : A 0 = initThreeValStruct Φ O
  /-- Every successor stage $i + 1 \le \beta$ is a $\Phi$-refinement of stage $i$. -/
  succ_step : ∀ i < β, IsRefinement Φ (A i) (A (Order.succ i))
  /-- Every limit stage $0 < \lambda \le \beta$ is the $\le_{\mathrm{p}}$-limit of earlier
  stages. -/
  limit_step : ∀ lam ≤ β, Order.IsSuccLimit lam → IsPLimit Φ O lam A (A lam)

/-- Terminal well-founded induction $(\mathfrak{A}_i)_{0 \le i \le \beta}$ of $\Phi$. -/
@[expose] def IsTerminalWfInduction {D : Type u} (Φ : FOIDDef) (O : TwoValStruct D)
    (β : Ordinal.{u}) (A : Ordinal.{u} → ThreeValStruct D) : Prop :=
  IsWfInduction Φ O β A ∧ ¬ ∃ A' : ThreeValStruct D, IsRefinement Φ (A β) A'

/-- Well-founded model $\mathcal{W}$ of $\Phi$ in context $\mathcal{O}$. -/
@[expose] def IsWfModel {D : Type u} (Φ : FOIDDef) (O : TwoValStruct D)
    (W : ThreeValStruct D) : Prop :=
  ∃ (β : Ordinal.{u}) (A : Ordinal.{u} → ThreeValStruct D),
    IsTerminalWfInduction Φ O β A ∧ W = A β

/-- Well-founded satisfaction $\mathcal{I} \models_{\mathrm{wf}} \Phi$ of a definition. -/
@[expose] def TwoValStruct.ModelsWfDef {D : Type*} (I : TwoValStruct D) (Φ : FOIDDef) : Prop :=
  IsWfModel Φ I I.toThreeValStruct

/-- $\Phi$ is total in $\mathcal{O}$ if it has a two-valued well-founded model in $\mathcal{O}$. -/
@[expose] def FOIDDef.IsTotalInContext {D : Type*} (Φ : FOIDDef) (O : TwoValStruct D) : Prop :=
  ∃ W : ThreeValStruct D, IsWfModel Φ O W ∧ W.IsTwoValued

/-- A definition $\Phi$ is total if it is total in every context. -/
@[expose] def FOIDDef.IsTotal (Φ : FOIDDef) : Prop :=
  ∀ (D : Type) (O : TwoValStruct D), Φ.IsTotalInContext O

@[simp] theorem FOIDDef.isTotal_iff (Φ : FOIDDef) :
    Φ.IsTotal ↔ ∀ (D : Type) (O : TwoValStruct D), Φ.IsTotalInContext O := by rfl

/-- Well-founded satisfaction $\mathcal{I} \models_{\mathrm{wf}} \varphi$ for $\mathrm{FO(ID)}$. -/
@[expose] def TwoValStruct.ModelsWf {D : Type*} : TwoValStruct D → FOIDFormula → Prop
  | I, .fo φ => I.ModelsFO φ
  | I, .defn Φ => I.ModelsWfDef Φ
  | I, .neg φ => ¬ I.ModelsWf φ
  | I, .conj φ ψ => I.ModelsWf φ ∧ I.ModelsWf ψ
  | I, .disj φ ψ => I.ModelsWf φ ∨ I.ModelsWf ψ
  | I, .imp φ ψ => I.ModelsWf φ → I.ModelsWf ψ
  | I, .all x φ => ∀ a : D, (I.updateObj x a).ModelsWf φ
  | I, .ex x φ => ∃ a : D, (I.updateObj x a).ModelsWf φ

@[simp] theorem TwoValStruct.modelsWf_fo {D : Type*} (I : TwoValStruct D) (φ : FOFormula) :
    I.ModelsWf (.fo φ) ↔ I.ModelsFO φ := by rfl
@[simp] theorem TwoValStruct.modelsWf_defn {D : Type*} (I : TwoValStruct D) (Φ : FOIDDef) :
    I.ModelsWf (.defn Φ) ↔ I.ModelsWfDef Φ := by rfl

/-- Validity of an $\mathrm{FO(ID)}$-formula under the well-founded semantics. -/
@[expose] def FOIDFormula.IsWfValid (φ : FOIDFormula) : Prop :=
  ∀ (D : Type) (I : TwoValStruct D), I.ModelsWf φ

@[simp] theorem FOIDFormula.isWfValid_iff (φ : FOIDFormula) :
    φ.IsWfValid ↔ ∀ (D : Type) (I : TwoValStruct D), I.ModelsWf φ := by rfl

end Papers.arxiv_2609_26337
