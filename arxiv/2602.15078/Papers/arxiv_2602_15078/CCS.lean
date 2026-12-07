module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Henson, Fabrizio Montesi,
   "Computer Science as Infrastructure: the Spine of the Lean Computer Science Library (CSLib)",
   arXiv:2602.15078, https://arxiv.org/abs/2602.15078, DOI: https://doi.org/10.4204/EPTCS.449.9.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.Sigma
public import Papers.arxiv_2602_15078.Abstractions
import Cslib.Foundations.Data.HasFresh

/-!
# CCS and Locally Nameless Binding Metatheory (`arXiv:2602.15078v2`, Sections 5.1.2–5.2)

This module formalizes Sections 5.1.2 and 5.2 of Christopher Henson and Fabrizio Montesi,
*"Computer Science as Infrastructure: the Spine of the Lean Computer Science Library (CSLib)"*
(`arXiv:2602.15078v2`), under standard Lean axioms:

1. **Calculus of Communicating Systems (Section 5.1.2)**:
   - `Act`: CCS transition labels (`tau`, `input a`, `output a`) with complementarity predicate
     `Act.IsCo` and channel-mention predicate `Act.Mentions`.
   - `Process` and `Context`: syntax of CCS processes (`nil`, `const`, `prefix`, `choice`, `par`,
     `res`) and single-hole process contexts (`hole`, `prefix`, `choiceLeft`, `choiceRight`,
     `parLeft`, `parRight`, `res`), instantiating `HasContext (Process Name Constant)`.
   - `Context.complete`: completeness theorem proving that every CCS process decomposes as a
     context filled with either `Process.nil` or `Process.const k`.
   - `CCS.Tr` and `lts`: structural operational semantics of CCS processes parameterized by a
     constant definition environment `defs : Constant → Process Name Constant`.
   - Algebraic and behavioural laws of CCS under strong bisimilarity: commutativity, associativity,
     and nil-identity laws for parallel composition (`CCS.par_comm`, `CCS.par_assoc`,
     `CCS.par_nil_right`, `CCS.par_nil_left`) and non-deterministic choice (`CCS.choice_comm`,
     `CCS.choice_assoc`, `CCS.choice_idem`, `CCS.choice_nil_right`, `CCS.choice_nil_left`),
     distributivity of restriction over choice (`CCS.res_choice_distrib`), restriction laws
     (`CCS.res_nil`, `CCS.res_comm`), and constant unfolding (`CCS.const_bisim`).
   - `bisimilarityCongruence`: the hallmark theorem that strong bisimilarity on `lts defs` is a
     `Congruence` for CCS processes regardless of the constant definitions `defs`.
2. **Lambda Calculi and Locally Nameless Binding Metatheory (Section 5.2)**:
   - `TypingContext`: locally nameless typing contexts defined as `List (Sigma fun _ : Var ↦ Ty)`,
     reusing `Mathlib.Data.List.Sigma` (`List.keys`, `List.NodupKeys`, `List.dlookup`) with scoped
     `@[grind]` rules and fresh-variable selection via `HasFresh`.
   - `freeUnion` and `free_union`: finite-set assembly of free variables from individual
     variables and finite variable sets, together with the `free_union` term elaborator from
     `Cslib.Foundations.Data.HasFresh` (`free_union_example_eq`, `fresh_free_union_example_spec`,
     `freeUnion_example_eq`, `fresh_freeUnion_example_spec`).
   - `STLC`: locally nameless simply typed $\lambda$-calculus (`STLC.Ty`, `STLC.Term`,
     free-variable collection `STLC.Term.fv`, variable opening `STLC.Term.openRec` /
     `STLC.Term.openVar`, local closure `STLC.IsLC`, small-step $\beta$-reduction
     `STLC.reductionSystem`, cofinite typing relation `STLC.HasType`, regularity
     `STLC.HasType.isLC`, and fresh witness extraction `STLC.HasType.exists_fresh_body`).

## Main declarations

- `Papers.arxiv_2602_15078.Act`: CCS actions (`tau`, `input`, `output`).
- `Papers.arxiv_2602_15078.Process`: CCS processes parameterized by `Name` and `Constant`.
- `Papers.arxiv_2602_15078.Context`: single-hole CCS contexts with `instHasContextProcess`.
- `Papers.arxiv_2602_15078.Context.complete`: completeness of CCS process contexts.
- `Papers.arxiv_2602_15078.CCS.Tr` / `Papers.arxiv_2602_15078.lts`: CCS operational semantics.
- `Papers.arxiv_2602_15078.CCS.par_comm`, `Papers.arxiv_2602_15078.CCS.par_assoc`,
  `Papers.arxiv_2602_15078.CCS.res_choice_distrib`: behavioural laws of CCS.
- `Papers.arxiv_2602_15078.bisimilarityCongruence`: `Congruence` instance for CCS bisimilarity.
- `Papers.arxiv_2602_15078.TypingContext`: locally nameless typing contexts via `List.Sigma`.
- `Papers.arxiv_2602_15078.freeUnion` / `Papers.arxiv_2602_15078.free_union_example_eq`:
  free-variable finite-set union assembly and `free_union` term-elaboration verification.
- `Papers.arxiv_2602_15078.STLC.HasType`: locally nameless typing judgment for STLC.

## Source correspondence

- Section 5.1.2 (`example.tex:210–218`): `Act`, `Process`, `Context`, `instHasContextProcess`,
  `Context.complete` (`example.tex:216–217`).
- Section 5.1.2 (`example.tex:220–224`): `CCS.Tr`, `lts`, behavioural laws of CCS,
  `CCS.Bisimilarity.context_fill`, `bisimilarityCongruence` (`example.tex:222–223`).
- Section 5.2.1 (`example.tex:230–233`): `TypingContext`, reuse of `Mathlib.Data.List.Sigma`, and
  scoped `grind` and `HasFresh` lemmas.
- Section 5.2.2 (`example.tex:228, 234–246`): `free_union` term elaborator
  (`free_union_example_eq`, `fresh_free_union_example_spec`), `freeUnion` (`freeUnion_example_eq`,
  `fresh_freeUnion_example_spec`, `example.tex:242–245`), and locally nameless `STLC` metatheory.
-/

public section

namespace Papers.arxiv_2602_15078

open scoped Papers.arxiv_2602_15078

universe u v

/-! ## Section 5.1.2: Calculus of Communicating Systems (CCS) -/

/-- An action in Milner's Calculus of Communicating Systems (CCS), parameterized by a type `Name`
of channel names: either the internal silent action `tau`, an input action `input a`, or an output
action `output a`. -/
inductive Act (Name : Type u) : Type u
  | tau : Act Name
  | input (a : Name) : Act Name
  | output (a : Name) : Act Name
  deriving DecidableEq

namespace Act

variable {Name : Type u}

/-- Two CCS actions are complementary (`IsCo`) if one is an input on a channel `a` and the other is
an output on the same channel `a`. -/
@[expose] def IsCo : Act Name → Act Name → Prop
  | .input a, .output b => a = b
  | .output a, .input b => a = b
  | _, _ => False

@[simp, grind =]
theorem isCo_input_output (a b : Name) : IsCo (.input a) (.output b) ↔ a = b :=
  Iff.rfl

@[simp, grind =]
theorem isCo_output_input (a b : Name) : IsCo (.output a) (.input b) ↔ a = b :=
  Iff.rfl

@[simp]
theorem not_isCo_tau_left (μ : Act Name) : ¬ IsCo .tau μ := by
  cases μ <;> simp [IsCo]

@[simp]
theorem not_isCo_tau_right (μ : Act Name) : ¬ IsCo μ .tau := by
  cases μ <;> simp [IsCo]

@[simp]
theorem not_isCo_input_input (a b : Name) : ¬ IsCo (.input a) (.input b) :=
  id

@[simp]
theorem not_isCo_output_output (a b : Name) : ¬ IsCo (.output a) (.output b) :=
  id

@[symm]
theorem IsCo.symm {μ₁ μ₂ : Act Name} (h : IsCo μ₁ μ₂) : IsCo μ₂ μ₁ := by
  cases μ₁ <;> cases μ₂ <;> first | exact Eq.symm h | exact False.elim h

/-- `Act.Mentions a μ` holds when the action `μ` is an input or output on channel `a`. -/
@[expose] def Mentions (a : Name) : Act Name → Prop
  | .tau => False
  | .input b => a = b
  | .output b => a = b

@[simp]
theorem not_mentions_tau (a : Name) : ¬ Mentions a .tau :=
  id

@[simp, grind =]
theorem mentions_input (a b : Name) : Mentions a (.input b) ↔ a = b :=
  Iff.rfl

@[simp, grind =]
theorem mentions_output (a b : Name) : Mentions a (.output b) ↔ a = b :=
  Iff.rfl

end Act

/-- The syntax of CCS processes, parameterized by channel names `Name` and process constants
(procedures) `Constant`. -/
inductive Process (Name : Type u) (Constant : Type u) : Type u
  | nil : Process Name Constant
  | const (k : Constant) : Process Name Constant
  | prefix (μ : Act Name) (p : Process Name Constant) : Process Name Constant
  | choice (p q : Process Name Constant) : Process Name Constant
  | par (p q : Process Name Constant) : Process Name Constant
  | res (a : Name) (p : Process Name Constant) : Process Name Constant
  deriving DecidableEq

/-- Single-hole contexts for CCS processes. -/
inductive Context (Name : Type u) (Constant : Type u) : Type u
  | hole : Context Name Constant
  | prefix (μ : Act Name) (c : Context Name Constant) : Context Name Constant
  | choiceLeft (c : Context Name Constant) (q : Process Name Constant) : Context Name Constant
  | choiceRight (p : Process Name Constant) (c : Context Name Constant) : Context Name Constant
  | parLeft (c : Context Name Constant) (q : Process Name Constant) : Context Name Constant
  | parRight (p : Process Name Constant) (c : Context Name Constant) : Context Name Constant
  | res (a : Name) (c : Context Name Constant) : Context Name Constant
  deriving DecidableEq

namespace Context

variable {Name Constant : Type u}

/-- Fills the hole of a CCS process context `c` with a process `p`. -/
@[expose] def fill : Context Name Constant → Process Name Constant → Process Name Constant
  | .hole, p => p
  | .prefix μ c, p => .prefix μ (c.fill p)
  | .choiceLeft c q, p => .choice (c.fill p) q
  | .choiceRight p c, q => .choice p (c.fill q)
  | .parLeft c q, p => .par (c.fill p) q
  | .parRight p c, q => .par p (c.fill q)
  | .res a c, p => .res a (c.fill p)

end Context

/-- Canonical `HasContext` instance for CCS processes. -/
scoped instance instHasContextProcess {Name Constant : Type u} :
    HasContext (Process Name Constant) where
  Context := Context Name Constant
  fill := Context.fill

namespace Context

variable {Name Constant : Type u}

@[simp, grind =]
theorem fill_hole (p : Process Name Constant) :
    (Context.hole : Context Name Constant)[p] = p :=
  rfl

@[simp, grind =]
theorem fill_prefix (μ : Act Name) (c : Context Name Constant) (p : Process Name Constant) :
    (Context.prefix μ c)[p] = .prefix μ (c[p]) :=
  rfl

@[simp, grind =]
theorem fill_choiceLeft (c : Context Name Constant) (q p : Process Name Constant) :
    (Context.choiceLeft c q)[p] = .choice (c[p]) q :=
  rfl

@[simp, grind =]
theorem fill_choiceRight (p : Process Name Constant) (c : Context Name Constant)
    (q : Process Name Constant) :
    (Context.choiceRight p c)[q] = .choice p (c[q]) :=
  rfl

@[simp, grind =]
theorem fill_parLeft (c : Context Name Constant) (q p : Process Name Constant) :
    (Context.parLeft c q)[p] = .par (c[p]) q :=
  rfl

@[simp, grind =]
theorem fill_parRight (p : Process Name Constant) (c : Context Name Constant)
    (q : Process Name Constant) :
    (Context.parRight p c)[q] = .par p (c[q]) :=
  rfl

@[simp, grind =]
theorem fill_res (a : Name) (c : Context Name Constant) (p : Process Name Constant) :
    (Context.res a c)[p] = .res a (c[p]) :=
  rfl

/-- Completeness of CCS process contexts: every CCS process can be obtained by filling a context
with either the inactive process `Process.nil` or a process constant `Process.const k`. -/
theorem complete (p : Process Name Constant) :
    ∃ c : Context Name Constant,
      p = c[Process.nil] ∨ ∃ k : Constant, p = c[Process.const k] := by
  induction p with
  | nil => exact ⟨.hole, Or.inl rfl⟩
  | const k => exact ⟨.hole, Or.inr ⟨k, rfl⟩⟩
  | «prefix» μ p ih =>
    rcases ih with ⟨c, rfl | ⟨k, rfl⟩⟩
    · exact ⟨.prefix μ c, Or.inl rfl⟩
    · exact ⟨.prefix μ c, Or.inr ⟨k, rfl⟩⟩
  | choice p q ihp _ =>
    rcases ihp with ⟨c, rfl | ⟨k, rfl⟩⟩
    · exact ⟨.choiceLeft c q, Or.inl rfl⟩
    · exact ⟨.choiceLeft c q, Or.inr ⟨k, rfl⟩⟩
  | par p q ihp _ =>
    rcases ihp with ⟨c, rfl | ⟨k, rfl⟩⟩
    · exact ⟨.parLeft c q, Or.inl rfl⟩
    · exact ⟨.parLeft c q, Or.inr ⟨k, rfl⟩⟩
  | res a p ih =>
    rcases ih with ⟨c, rfl | ⟨k, rfl⟩⟩
    · exact ⟨.res a c, Or.inl rfl⟩
    · exact ⟨.res a c, Or.inr ⟨k, rfl⟩⟩

end Context

/-! ### Operational Semantics of CCS -/

namespace CCS

variable {Name Constant : Type u}

/-- Structural operational semantics of CCS processes, parameterized by a constant definition
environment `defs : Constant → Process Name Constant`. -/
inductive Tr (defs : Constant → Process Name Constant) :
    Process Name Constant → Act Name → Process Name Constant → Prop
  | prefix (μ : Act Name) (p : Process Name Constant) :
      Tr defs (.prefix μ p) μ p
  | choiceLeft {p p' q : Process Name Constant} {μ : Act Name} :
      Tr defs p μ p' → Tr defs (.choice p q) μ p'
  | choiceRight {p q q' : Process Name Constant} {μ : Act Name} :
      Tr defs q μ q' → Tr defs (.choice p q) μ q'
  | parLeft {p p' q : Process Name Constant} {μ : Act Name} :
      Tr defs p μ p' → Tr defs (.par p q) μ (.par p' q)
  | parRight {p q q' : Process Name Constant} {μ : Act Name} :
      Tr defs q μ q' → Tr defs (.par p q) μ (.par p q')
  | comm {p p' q q' : Process Name Constant} {μ₁ μ₂ : Act Name} :
      Act.IsCo μ₁ μ₂ → Tr defs p μ₁ p' → Tr defs q μ₂ q' →
        Tr defs (.par p q) .tau (.par p' q')
  | res {p p' : Process Name Constant} {a : Name} {μ : Act Name} :
      ¬ Act.Mentions a μ → Tr defs p μ p' → Tr defs (.res a p) μ (.res a p')
  | const {k : Constant} {p' : Process Name Constant} {μ : Act Name} :
      Tr defs (defs k) μ p' → Tr defs (.const k) μ p'

end CCS

/-- The labelled transition system of CCS processes for a constant definition environment `defs`. -/
@[expose] def lts {Name Constant : Type u} (defs : Constant → Process Name Constant) :
    LTS (Process Name Constant) (Act Name) :=
  ⟨{p | CCS.Tr defs p.1 p.2.1 p.2.2}⟩

@[simp, grind =]
theorem lts_tr_iff {Name Constant : Type u} (defs : Constant → Process Name Constant)
    (p : Process Name Constant) (μ : Act Name) (p' : Process Name Constant) :
    (lts defs).Tr p μ p' ↔ CCS.Tr defs p μ p' :=
  Iff.rfl

namespace CCS

variable {Name Constant : Type u} {d : Constant → Process Name Constant}

@[simp]
theorem not_tr_nil (μ : Act Name) (p' : Process Name Constant) :
    ¬ Tr d .nil μ p' := by
  intro h
  cases h

@[simp, grind =]
theorem tr_prefix_iff (ν μ : Act Name) (p p' : Process Name Constant) :
    Tr d (.prefix ν p) μ p' ↔ μ = ν ∧ p' = p := by
  constructor
  · intro h
    cases h
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact Tr.prefix μ p'

@[simp, grind =]
theorem tr_choice_iff (p q r : Process Name Constant) (μ : Act Name) :
    Tr d (.choice p q) μ r ↔ Tr d p μ r ∨ Tr d q μ r := by
  constructor
  · intro h
    cases h with
    | choiceLeft hp => exact Or.inl hp
    | choiceRight hq => exact Or.inr hq
  · rintro (hp | hq)
    · exact Tr.choiceLeft hp
    · exact Tr.choiceRight hq

@[simp, grind =]
theorem tr_const_iff (k : Constant) (μ : Act Name) (p' : Process Name Constant) :
    Tr d (.const k) μ p' ↔ Tr d (d k) μ p' := by
  constructor
  · intro h
    cases h with
    | const hk => exact hk
  · exact Tr.const

@[grind =]
theorem tr_res_iff (a : Name) (p r : Process Name Constant) (μ : Act Name) :
    Tr d (.res a p) μ r ↔ ∃ p', ¬ Act.Mentions a μ ∧ Tr d p μ p' ∧ r = .res a p' := by
  constructor
  · intro h
    cases h with
    | res hnot hp => exact ⟨_, hnot, hp, rfl⟩
  · rintro ⟨p', hnot, hp, rfl⟩
    exact Tr.res hnot hp

/-! ### Behavioural Laws of CCS -/

/-- Parallel composition in CCS is commutative up to strong bisimilarity. -/
theorem par_comm (p q : Process Name Constant) :
    (lts d).Bisimilarity (.par p q) (.par q p) := by
  refine ⟨fun x y ↦ ∃ p' q', x = .par p' q' ∧ y = .par q' p', ?_, p, q, rfl, rfl⟩
  rintro _ _ ⟨p', q', rfl, rfl⟩
  constructor
  · intro μ s₁' htr
    cases htr with
    | parLeft hp =>
      exact ⟨.par q' _, Tr.parRight hp, _, q', rfl, rfl⟩
    | parRight hq =>
      exact ⟨.par _ p', Tr.parLeft hq, p', _, rfl, rfl⟩
    | comm hco hp hq =>
      exact ⟨.par _ _, Tr.comm hco.symm hq hp, _, _, rfl, rfl⟩
  · intro μ s₂' htr
    cases htr with
    | parLeft hq =>
      exact ⟨.par p' _, Tr.parRight hq, p', _, rfl, rfl⟩
    | parRight hp =>
      exact ⟨.par _ q', Tr.parLeft hp, _, q', rfl, rfl⟩
    | comm hco hq hp =>
      exact ⟨.par _ _, Tr.comm hco.symm hp hq, _, _, rfl, rfl⟩

/-- Parallel composition in CCS is associative up to strong bisimilarity. -/
theorem par_assoc (p q r : Process Name Constant) :
    (lts d).Bisimilarity (.par (.par p q) r) (.par p (.par q r)) := by
  refine ⟨fun x y ↦ ∃ p' q' r',
      x = .par (.par p' q') r' ∧ y = .par p' (.par q' r'), ?_, p, q, r, rfl, rfl⟩
  rintro _ _ ⟨p', q', r', rfl, rfl⟩
  constructor
  · intro μ s₁' htr
    cases htr with
    | parLeft hpar =>
      cases hpar with
      | parLeft hp =>
        exact ⟨.par _ (.par q' r'), Tr.parLeft hp, _, q', r', rfl, rfl⟩
      | parRight hq =>
        exact ⟨.par p' (.par _ r'), Tr.parRight (Tr.parLeft hq), p', _, r', rfl, rfl⟩
      | comm hco hp hq =>
        exact ⟨.par _ (.par _ r'), Tr.comm hco hp (Tr.parLeft hq), _, _, r', rfl, rfl⟩
    | parRight hr =>
      exact ⟨.par p' (.par q' _), Tr.parRight (Tr.parRight hr), p', q', _, rfl, rfl⟩
    | comm hco hpar hr =>
      cases hpar with
      | parLeft hp =>
        exact ⟨.par _ (.par q' _), Tr.comm hco hp (Tr.parRight hr), _, q', _, rfl, rfl⟩
      | parRight hq =>
        exact ⟨.par p' (.par _ _), Tr.parRight (Tr.comm hco hq hr), p', _, _, rfl, rfl⟩
      | comm hco' _ _ =>
        exact False.elim (Act.not_isCo_tau_left _ hco)
  · intro μ s₂' htr
    cases htr with
    | parLeft hp =>
      exact ⟨.par (.par _ q') r', Tr.parLeft (Tr.parLeft hp), _, q', r', rfl, rfl⟩
    | parRight hpar =>
      cases hpar with
      | parLeft hq =>
        exact ⟨.par (.par p' _) r', Tr.parLeft (Tr.parRight hq), p', _, r', rfl, rfl⟩
      | parRight hr =>
        exact ⟨.par (.par p' q') _, Tr.parRight hr, p', q', _, rfl, rfl⟩
      | comm hco hq hr =>
        exact ⟨.par (.par p' _) _, Tr.comm hco (Tr.parRight hq) hr, p', _, _, rfl, rfl⟩
    | comm hco hp hpar =>
      cases hpar with
      | parLeft hq =>
        exact ⟨.par (.par _ _) r', Tr.parLeft (Tr.comm hco hp hq), _, _, r', rfl, rfl⟩
      | parRight hr =>
        exact ⟨.par (.par _ q') _, Tr.comm hco (Tr.parLeft hp) hr, _, q', _, rfl, rfl⟩
      | comm hco' _ _ =>
        exact False.elim (Act.not_isCo_tau_right _ hco)

/-- The inactive process `Process.nil` is a right identity for parallel composition up to strong
bisimilarity. -/
theorem par_nil_right (p : Process Name Constant) :
    (lts d).Bisimilarity (.par p .nil) p := by
  refine ⟨fun x y ↦ x = .par y .nil, ?_, rfl⟩
  rintro _ y rfl
  constructor
  · intro μ s₁' htr
    rw [lts_tr_iff] at htr
    cases htr with
    | parLeft hy => exact ⟨_, hy, rfl⟩
    | parRight hnil => cases hnil
    | comm _ _ hnil => cases hnil
  · intro μ y' hy
    exact ⟨.par y' .nil, Tr.parLeft hy, rfl⟩

/-- The inactive process `Process.nil` is a left identity for parallel composition up to strong
bisimilarity. -/
theorem par_nil_left (p : Process Name Constant) :
    (lts d).Bisimilarity (.par .nil p) p :=
  (par_comm .nil p).trans (par_nil_right p)

/-- Non-deterministic choice in CCS is commutative up to strong bisimilarity. -/
theorem choice_comm (p q : Process Name Constant) :
    (lts d).Bisimilarity (.choice p q) (.choice q p) := by
  refine ⟨fun x y ↦ x = y ∨ (x = .choice p q ∧ y = .choice q p), ?_, Or.inr ⟨rfl, rfl⟩⟩
  rintro x y (rfl | ⟨rfl, rfl⟩)
  · exact ⟨fun μ s' h ↦ ⟨s', h, Or.inl rfl⟩, fun μ s' h ↦ ⟨s', h, Or.inl rfl⟩⟩
  · constructor
    · intro μ s' htr
      cases htr with
      | choiceLeft hp => exact ⟨s', Tr.choiceRight hp, Or.inl rfl⟩
      | choiceRight hq => exact ⟨s', Tr.choiceLeft hq, Or.inl rfl⟩
    · intro μ s' htr
      cases htr with
      | choiceLeft hq => exact ⟨s', Tr.choiceRight hq, Or.inl rfl⟩
      | choiceRight hp => exact ⟨s', Tr.choiceLeft hp, Or.inl rfl⟩

/-- Non-deterministic choice in CCS is associative up to strong bisimilarity. -/
theorem choice_assoc (p q r : Process Name Constant) :
    (lts d).Bisimilarity (.choice (.choice p q) r) (.choice p (.choice q r)) := by
  refine ⟨fun x y ↦ x = y ∨
      (x = .choice (.choice p q) r ∧ y = .choice p (.choice q r)), ?_, Or.inr ⟨rfl, rfl⟩⟩
  rintro x y (rfl | ⟨rfl, rfl⟩)
  · exact ⟨fun μ s' h ↦ ⟨s', h, Or.inl rfl⟩, fun μ s' h ↦ ⟨s', h, Or.inl rfl⟩⟩
  · constructor
    · intro μ s' htr
      cases htr with
      | choiceLeft hch =>
        cases hch with
        | choiceLeft hp => exact ⟨s', Tr.choiceLeft hp, Or.inl rfl⟩
        | choiceRight hq => exact ⟨s', Tr.choiceRight (Tr.choiceLeft hq), Or.inl rfl⟩
      | choiceRight hr =>
        exact ⟨s', Tr.choiceRight (Tr.choiceRight hr), Or.inl rfl⟩
    · intro μ s' htr
      cases htr with
      | choiceLeft hp =>
        exact ⟨s', Tr.choiceLeft (Tr.choiceLeft hp), Or.inl rfl⟩
      | choiceRight hch =>
        cases hch with
        | choiceLeft hq => exact ⟨s', Tr.choiceLeft (Tr.choiceRight hq), Or.inl rfl⟩
        | choiceRight hr => exact ⟨s', Tr.choiceRight hr, Or.inl rfl⟩

/-- Non-deterministic choice in CCS is idempotent up to strong bisimilarity. -/
theorem choice_idem (p : Process Name Constant) :
    (lts d).Bisimilarity (.choice p p) p := by
  refine ⟨fun x y ↦ x = y ∨ (x = .choice p p ∧ y = p), ?_, Or.inr ⟨rfl, rfl⟩⟩
  rintro x y (rfl | ⟨rfl, rfl⟩)
  · exact ⟨fun μ s' h ↦ ⟨s', h, Or.inl rfl⟩, fun μ s' h ↦ ⟨s', h, Or.inl rfl⟩⟩
  · constructor
    · intro μ s' htr
      cases htr with
      | choiceLeft hp => exact ⟨s', hp, Or.inl rfl⟩
      | choiceRight hp => exact ⟨s', hp, Or.inl rfl⟩
    · intro μ s' hp
      exact ⟨s', Tr.choiceLeft hp, Or.inl rfl⟩

/-- The inactive process `Process.nil` is a right identity for non-deterministic choice up to
strong bisimilarity. -/
theorem choice_nil_right (p : Process Name Constant) :
    (lts d).Bisimilarity (.choice p .nil) p := by
  refine ⟨fun x y ↦ x = y ∨ (x = .choice p .nil ∧ y = p), ?_, Or.inr ⟨rfl, rfl⟩⟩
  rintro x y (rfl | ⟨rfl, rfl⟩)
  · exact ⟨fun μ s' h ↦ ⟨s', h, Or.inl rfl⟩, fun μ s' h ↦ ⟨s', h, Or.inl rfl⟩⟩
  · constructor
    · intro μ s' htr
      cases htr with
      | choiceLeft hp => exact ⟨s', hp, Or.inl rfl⟩
      | choiceRight hnil => cases hnil
    · intro μ s' hp
      exact ⟨s', Tr.choiceLeft hp, Or.inl rfl⟩

/-- The inactive process `Process.nil` is a left identity for non-deterministic choice up to
strong bisimilarity. -/
theorem choice_nil_left (p : Process Name Constant) :
    (lts d).Bisimilarity (.choice .nil p) p :=
  (choice_comm .nil p).trans (choice_nil_right p)

/-- Channel restriction distributes over non-deterministic choice up to strong bisimilarity. -/
theorem res_choice_distrib (a : Name) (p q : Process Name Constant) :
    (lts d).Bisimilarity (.res a (.choice p q)) (.choice (.res a p) (.res a q)) := by
  refine ⟨fun x y ↦ x = y ∨
      (x = .res a (.choice p q) ∧ y = .choice (.res a p) (.res a q)), ?_, Or.inr ⟨rfl, rfl⟩⟩
  rintro x y (rfl | ⟨rfl, rfl⟩)
  · exact ⟨fun μ s' h ↦ ⟨s', h, Or.inl rfl⟩, fun μ s' h ↦ ⟨s', h, Or.inl rfl⟩⟩
  · constructor
    · intro μ s' htr
      cases htr with
      | res hnot hch =>
        cases hch with
        | choiceLeft hp =>
          exact ⟨.res a _, Tr.choiceLeft (Tr.res hnot hp), Or.inl rfl⟩
        | choiceRight hq =>
          exact ⟨.res a _, Tr.choiceRight (Tr.res hnot hq), Or.inl rfl⟩
    · intro μ s' htr
      cases htr with
      | choiceLeft hres =>
        cases hres with
        | res hnot hp =>
          exact ⟨.res a _, Tr.res hnot (Tr.choiceLeft hp), Or.inl rfl⟩
      | choiceRight hres =>
        cases hres with
        | res hnot hq =>
          exact ⟨.res a _, Tr.res hnot (Tr.choiceRight hq), Or.inl rfl⟩

/-- Restricting any channel on `Process.nil` is strongly bisimilar to `Process.nil`. -/
theorem res_nil (a : Name) :
    (lts d).Bisimilarity (.res a .nil) .nil := by
  refine ⟨fun x y ↦ x = .res a .nil ∧ y = .nil, ?_, rfl, rfl⟩
  rintro _ _ ⟨rfl, rfl⟩
  constructor
  · intro μ s' htr
    cases htr with
    | res _ hnil => cases hnil
  · intro μ s' hnil
    cases hnil

/-- Two channel restrictions commute up to strong bisimilarity. -/
theorem res_comm (a b : Name) (p : Process Name Constant) :
    (lts d).Bisimilarity (.res a (.res b p)) (.res b (.res a p)) := by
  refine ⟨fun x y ↦ ∃ p', x = .res a (.res b p') ∧ y = .res b (.res a p'), ?_, p, rfl, rfl⟩
  rintro _ _ ⟨p', rfl, rfl⟩
  constructor
  · intro μ s' htr
    cases htr with
    | res ha hres =>
      cases hres with
      | res hb hp =>
        exact ⟨.res b (.res a _), Tr.res hb (Tr.res ha hp), _, rfl, rfl⟩
  · intro μ s' htr
    cases htr with
    | res hb hres =>
      cases hres with
      | res ha hp =>
        exact ⟨.res a (.res b _), Tr.res ha (Tr.res hb hp), _, rfl, rfl⟩

/-- Every process constant `Process.const k` is strongly bisimilar to its body `d k`. -/
theorem const_bisim (k : Constant) :
    (lts d).Bisimilarity (.const k) (d k) := by
  refine ⟨fun x y ↦ x = y ∨ (x = .const k ∧ y = d k), ?_, Or.inr ⟨rfl, rfl⟩⟩
  rintro x y (rfl | ⟨rfl, rfl⟩)
  · exact ⟨fun μ s' h ↦ ⟨s', h, Or.inl rfl⟩, fun μ s' h ↦ ⟨s', h, Or.inl rfl⟩⟩
  · constructor
    · intro μ s' htr
      cases htr with
      | const hk => exact ⟨s', hk, Or.inl rfl⟩
    · intro μ s' hk
      exact ⟨s', Tr.const hk, Or.inl rfl⟩

/-! ### Congruence of CCS Bisimilarity -/

namespace Bisimilarity

variable {Name Constant : Type u} {d : Constant → Process Name Constant}

/-- Strong bisimilarity in CCS is preserved under action prefixing. -/
theorem «prefix» (μ : Act Name) {p₁ p₂ : Process Name Constant}
    (h : (lts d).Bisimilarity p₁ p₂) :
    (lts d).Bisimilarity (.prefix μ p₁) (.prefix μ p₂) := by
  refine ⟨fun x y ↦ (lts d).Bisimilarity x y ∨
      (x = .prefix μ p₁ ∧ y = .prefix μ p₂), ?_, Or.inr ⟨rfl, rfl⟩⟩
  rintro x y (hbis | ⟨rfl, rfl⟩)
  · constructor
    · intro ν x' hx
      rcases hbis.step_left hx with ⟨y', hy, hbis'⟩
      exact ⟨y', hy, Or.inl hbis'⟩
    · intro ν y' hy
      rcases hbis.step_right hy with ⟨x', hx, hbis'⟩
      exact ⟨x', hx, Or.inl hbis'⟩
  · constructor
    · intro ν x' hx
      rw [lts_tr_iff] at hx
      cases hx
      exact ⟨p₂, Tr.prefix μ p₂, Or.inl h⟩
    · intro ν y' hy
      rw [lts_tr_iff] at hy
      cases hy
      exact ⟨p₁, Tr.prefix μ p₁, Or.inl h⟩

/-- Strong bisimilarity in CCS is preserved in the left branch of non-deterministic choice. -/
theorem choice_left {p₁ p₂ : Process Name Constant} (q : Process Name Constant)
    (h : (lts d).Bisimilarity p₁ p₂) :
    (lts d).Bisimilarity (.choice p₁ q) (.choice p₂ q) := by
  refine ⟨fun x y ↦ (lts d).Bisimilarity x y ∨
      (x = .choice p₁ q ∧ y = .choice p₂ q), ?_, Or.inr ⟨rfl, rfl⟩⟩
  rintro x y (hbis | ⟨rfl, rfl⟩)
  · constructor
    · intro μ x' hx
      rcases hbis.step_left hx with ⟨y', hy, hbis'⟩
      exact ⟨y', hy, Or.inl hbis'⟩
    · intro μ y' hy
      rcases hbis.step_right hy with ⟨x', hx, hbis'⟩
      exact ⟨x', hx, Or.inl hbis'⟩
  · constructor
    · intro μ x' hx
      cases hx with
      | choiceLeft hp₁ =>
        rcases h.step_left hp₁ with ⟨p₂', hp₂, hbis'⟩
        exact ⟨p₂', Tr.choiceLeft hp₂, Or.inl hbis'⟩
      | choiceRight hq =>
        exact ⟨x', Tr.choiceRight hq, Or.inl (LTS.Bisimilarity.refl (lts d) x')⟩
    · intro μ y' hy
      cases hy with
      | choiceLeft hp₂ =>
        rcases h.step_right hp₂ with ⟨p₁', hp₁, hbis'⟩
        exact ⟨p₁', Tr.choiceLeft hp₁, Or.inl hbis'⟩
      | choiceRight hq =>
        exact ⟨y', Tr.choiceRight hq, Or.inl (LTS.Bisimilarity.refl (lts d) y')⟩

/-- Strong bisimilarity in CCS is preserved in the right branch of non-deterministic choice. -/
theorem choice_right (p : Process Name Constant) {q₁ q₂ : Process Name Constant}
    (h : (lts d).Bisimilarity q₁ q₂) :
    (lts d).Bisimilarity (.choice p q₁) (.choice p q₂) :=
  ((choice_comm p q₁).trans (choice_left p h)).trans (choice_comm q₂ p)

/-- Strong bisimilarity in CCS is preserved in the left component of parallel composition. -/
theorem par_left {p₁ p₂ : Process Name Constant} (q : Process Name Constant)
    (h : (lts d).Bisimilarity p₁ p₂) :
    (lts d).Bisimilarity (.par p₁ q) (.par p₂ q) := by
  refine ⟨fun x y ↦ ∃ p₁' p₂' q',
      (lts d).Bisimilarity p₁' p₂' ∧ x = .par p₁' q' ∧ y = .par p₂' q', ?_,
      p₁, p₂, q, h, rfl, rfl⟩
  rintro _ _ ⟨p₁', p₂', q', hbis, rfl, rfl⟩
  constructor
  · intro μ x' hx
    rw [lts_tr_iff] at hx
    cases hx with
    | parLeft hp₁ =>
      rcases hbis.step_left hp₁ with ⟨p₂'', hp₂, hbis'⟩
      exact ⟨.par p₂'' q', Tr.parLeft hp₂, _, p₂'', q', hbis', rfl, rfl⟩
    | parRight hq =>
      exact ⟨.par p₂' _, Tr.parRight hq, p₁', p₂', _, hbis, rfl, rfl⟩
    | comm hco hp₁ hq =>
      rcases hbis.step_left hp₁ with ⟨p₂'', hp₂, hbis'⟩
      exact ⟨.par p₂'' _, Tr.comm hco hp₂ hq, _, p₂'', _, hbis', rfl, rfl⟩
  · intro μ y' hy
    rw [lts_tr_iff] at hy
    cases hy with
    | parLeft hp₂ =>
      rcases hbis.step_right hp₂ with ⟨p₁'', hp₁, hbis'⟩
      exact ⟨.par p₁'' q', Tr.parLeft hp₁, p₁'', _, q', hbis', rfl, rfl⟩
    | parRight hq =>
      exact ⟨.par p₁' _, Tr.parRight hq, p₁', p₂', _, hbis, rfl, rfl⟩
    | comm hco hp₂ hq =>
      rcases hbis.step_right hp₂ with ⟨p₁'', hp₁, hbis'⟩
      exact ⟨.par p₁'' _, Tr.comm hco hp₁ hq, p₁'', _, _, hbis', rfl, rfl⟩

/-- Strong bisimilarity in CCS is preserved in the right component of parallel composition. -/
theorem par_right (p : Process Name Constant) {q₁ q₂ : Process Name Constant}
    (h : (lts d).Bisimilarity q₁ q₂) :
    (lts d).Bisimilarity (.par p q₁) (.par p q₂) :=
  ((par_comm p q₁).trans (par_left p h)).trans (par_comm q₂ p)

/-- Strong bisimilarity in CCS is preserved under channel restriction. -/
theorem res (a : Name) {p₁ p₂ : Process Name Constant}
    (h : (lts d).Bisimilarity p₁ p₂) :
    (lts d).Bisimilarity (.res a p₁) (.res a p₂) := by
  refine ⟨fun x y ↦ ∃ p₁' p₂',
      (lts d).Bisimilarity p₁' p₂' ∧ x = .res a p₁' ∧ y = .res a p₂', ?_,
      p₁, p₂, h, rfl, rfl⟩
  rintro _ _ ⟨p₁', p₂', hbis, rfl, rfl⟩
  constructor
  · intro μ x' hx
    rw [lts_tr_iff] at hx
    cases hx with
    | res hnot hp₁ =>
      rcases hbis.step_left hp₁ with ⟨p₂'', hp₂, hbis'⟩
      exact ⟨.res a p₂'', Tr.res hnot hp₂, _, p₂'', hbis', rfl, rfl⟩
  · intro μ y' hy
    rw [lts_tr_iff] at hy
    cases hy with
    | res hnot hp₂ =>
      rcases hbis.step_right hp₂ with ⟨p₁'', hp₁, hbis'⟩
      exact ⟨.res a p₁'', Tr.res hnot hp₁, p₁'', _, hbis', rfl, rfl⟩

/-- Strong bisimilarity in CCS is preserved under filling any single-hole process context `c`. -/
theorem context_fill (c : Context Name Constant) {p₁ p₂ : Process Name Constant}
    (h : (lts d).Bisimilarity p₁ p₂) :
    (lts d).Bisimilarity (c[p₁]) (c[p₂]) := by
  induction c with
  | hole => exact h
  | «prefix» μ c ih => exact «prefix» μ ih
  | choiceLeft c q ih => exact choice_left q ih
  | choiceRight p c ih => exact choice_right p ih
  | parLeft c q ih => exact par_left q ih
  | parRight p c ih => exact par_right p ih
  | res a c ih => exact res a ih

end Bisimilarity

/-- Parallel composition with `.nil` distributes over non-deterministic choice up to strong
bisimilarity, illustrating compositional equational reasoning via congruence of bisimilarity. -/
theorem par_nil_choice_distrib (p q : Process Name Constant) :
    (lts d).Bisimilarity (.par (.choice p q) .nil) (.choice (.par p .nil) (.par q .nil)) := by
  have h₁ : (lts d).Bisimilarity (.par (.choice p q) .nil) (.choice p q) :=
    par_nil_right (.choice p q)
  have h₂ : (lts d).Bisimilarity (.choice p q) (.choice (.par p .nil) q) :=
    Bisimilarity.choice_left q (par_nil_right p).symm
  have h₃ : (lts d).Bisimilarity (.choice (.par p .nil) q) (.choice (.par p .nil) (.par q .nil)) :=
    Bisimilarity.choice_right (.par p .nil) (par_nil_right q).symm
  exact (h₁.trans h₂).trans h₃

end CCS

/-- Strong bisimilarity is a congruence for CCS processes under arbitrary process contexts,
regardless of the concrete definitions `d` of process constants. -/
scoped instance bisimilarityCongruence {Name Constant : Type u}
    {d : Constant → Process Name Constant} :
    Congruence (Process Name Constant) ((lts (defs := d)).Bisimilarity) where
  refl := (lts d).instIsEquivBisimilarity.refl
  trans := (lts d).instIsEquivBisimilarity.trans
  symm := (lts d).instIsEquivBisimilarity.symm
  elim c _ _ h := CCS.Bisimilarity.context_fill c h

/-! ## Section 5.2: Lambda Calculi and Locally Nameless Binding Metatheory -/

/-! ### Section 5.2.1: Typing Contexts Reusing `Mathlib.Data.List.Sigma` -/

/-- A locally nameless typing context is a list of dependent pairs of free variables and their type
ascriptions, directly reusing `List (Sigma ...)` from `Mathlib.Data.List.Sigma`. -/
abbrev TypingContext (Var : Type u) (Ty : Type v) : Type (max u v) :=
  List (Sigma fun _ : Var ↦ Ty)

namespace TypingContext

variable {Var : Type u} {Ty : Type v}

/-- Extends a typing context `Γ` with a new binding `x : τ`. -/
@[expose] def extend (Γ : TypingContext Var Ty) (x : Var) (τ : Ty) : TypingContext Var Ty :=
  ⟨x, τ⟩ :: Γ

theorem extend_def (Γ : TypingContext Var Ty) (x : Var) (τ : Ty) :
    Γ.extend x τ = ⟨x, τ⟩ :: Γ :=
  rfl

@[simp, grind =]
theorem keys_extend (Γ : TypingContext Var Ty) (x : Var) (τ : Ty) :
    (Γ.extend x τ).keys = x :: Γ.keys :=
  rfl

@[simp, grind =]
theorem nodupKeys_extend_iff (Γ : TypingContext Var Ty) (x : Var) (τ : Ty) :
    (Γ.extend x τ).NodupKeys ↔ x ∉ Γ.keys ∧ Γ.NodupKeys :=
  List.nodupKeys_cons

/-- The finite domain of free variables bound in a typing context `Γ`. -/
@[expose] def dom [DecidableEq Var] (Γ : TypingContext Var Ty) : Finset Var :=
  Γ.keys.toFinset

theorem dom_def [DecidableEq Var] (Γ : TypingContext Var Ty) :
    Γ.dom = Γ.keys.toFinset :=
  rfl

@[simp, grind =]
theorem mem_dom_iff [DecidableEq Var] (Γ : TypingContext Var Ty) (x : Var) :
    x ∈ Γ.dom ↔ x ∈ Γ.keys :=
  List.mem_toFinset

@[simp, grind =]
theorem dom_nil [DecidableEq Var] :
    (dom ([] : TypingContext Var Ty)) = ∅ :=
  rfl

@[simp, grind =]
theorem dom_extend [DecidableEq Var] (Γ : TypingContext Var Ty) (x : Var) (τ : Ty) :
    (Γ.extend x τ).dom = insert x Γ.dom :=
  List.toFinset_cons

@[simp, grind =]
theorem dlookup_extend_eq [DecidableEq Var] (Γ : TypingContext Var Ty) (x : Var) (τ : Ty) :
    (Γ.extend x τ).dlookup x = some τ :=
  List.dlookup_cons_eq Γ x τ

@[simp, grind =]
theorem dlookup_extend_ne [DecidableEq Var] (Γ : TypingContext Var Ty) {x y : Var} (τ : Ty)
    (h : x ≠ y) :
    (Γ.extend y τ).dlookup x = Γ.dlookup x :=
  List.dlookup_cons_ne Γ ⟨y, τ⟩ h

/-- The variable selected by `HasFresh.fresh Γ.dom` does not belong to `Γ.dom`. -/
@[grind .]
theorem fresh_notMem_dom [DecidableEq Var] [HasFresh Var] (Γ : TypingContext Var Ty) :
    HasFresh.fresh Γ.dom ∉ Γ.dom :=
  HasFresh.fresh_notMem Γ.dom

/-- The variable selected by `HasFresh.fresh Γ.dom` does not belong to `Γ.keys`. -/
@[simp, grind .]
theorem fresh_notMem_keys [DecidableEq Var] [HasFresh Var] (Γ : TypingContext Var Ty) :
    HasFresh.fresh Γ.dom ∉ Γ.keys := by
  rw [← mem_dom_iff]
  exact fresh_notMem_dom Γ

/-- Looking up `HasFresh.fresh Γ.dom` in `Γ` always returns `none`. -/
@[simp, grind =]
theorem dlookup_fresh [DecidableEq Var] [HasFresh Var] (Γ : TypingContext Var Ty) :
    Γ.dlookup (HasFresh.fresh Γ.dom) = none :=
  List.dlookup_eq_none.mpr (fresh_notMem_keys Γ)

/-- Extending a duplicate-free typing context `Γ` with `HasFresh.fresh Γ.dom` preserves
`NodupKeys`. -/
theorem nodupKeys_extend_fresh [DecidableEq Var] [HasFresh Var] {Γ : TypingContext Var Ty}
    (h : Γ.NodupKeys) (τ : Ty) :
    (Γ.extend (HasFresh.fresh Γ.dom) τ).NodupKeys :=
  (nodupKeys_extend_iff Γ _ τ).mpr ⟨fresh_notMem_keys Γ, h⟩

end TypingContext

/-! ### Section 5.2.2: Free Variable Selection and Locally Nameless STLC -/

/-- Assembles a finite set of free variables from a list of individual variables `vars` and a list
of finite variable sets `sets`, modeling the term constructed by the `free_union` elaborator. -/
@[expose] def freeUnion {α : Type u} [DecidableEq α] (vars : List α) (sets : List (Finset α)) :
    Finset α :=
  vars.toFinset ∪ sets.foldl (· ∪ ·) ∅

theorem freeUnion_def {α : Type u} [DecidableEq α] (vars : List α) (sets : List (Finset α)) :
    freeUnion vars sets = vars.toFinset ∪ sets.foldl (· ∪ ·) ∅ :=
  rfl

@[grind =]
theorem mem_foldl_union_iff {α : Type u} [DecidableEq α] (sets : List (Finset α))
    (init : Finset α) (x : α) :
    x ∈ sets.foldl (· ∪ ·) init ↔ x ∈ init ∨ ∃ s ∈ sets, x ∈ s := by
  induction sets generalizing init with
  | nil => simp
  | cons s sets ih =>
    simp only [List.foldl_cons, ih, Finset.mem_union, List.mem_cons]
    constructor
    · rintro ((hx | hx) | ⟨t, ht, hxt⟩)
      · exact Or.inl hx
      · exact Or.inr ⟨s, Or.inl rfl, hx⟩
      · exact Or.inr ⟨t, Or.inr ht, hxt⟩
    · rintro (hx | ⟨t, rfl | ht, hxt⟩)
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inr hxt)
      · exact Or.inr ⟨t, ht, hxt⟩

@[grind =]
theorem mem_freeUnion_iff {α : Type u} [DecidableEq α] (vars : List α)
    (sets : List (Finset α)) (x : α) :
    x ∈ freeUnion vars sets ↔ x ∈ vars ∨ ∃ s ∈ sets, x ∈ s := by
  simp [freeUnion, mem_foldl_union_iff]

theorem mem_freeUnion_of_mem_vars {α : Type u} [DecidableEq α] {vars : List α}
    {sets : List (Finset α)} {x : α} (h : x ∈ vars) :
    x ∈ freeUnion vars sets :=
  (mem_freeUnion_iff vars sets x).mpr (Or.inl h)

theorem mem_freeUnion_of_mem_sets {α : Type u} [DecidableEq α] {vars : List α}
    {sets : List (Finset α)} {s : Finset α} {x : α} (hs : s ∈ sets) (hx : x ∈ s) :
    x ∈ freeUnion vars sets :=
  (mem_freeUnion_iff vars sets x).mpr (Or.inr ⟨s, hs, hx⟩)

/-- A fresh variable chosen outside `freeUnion vars sets` is distinct from every variable in
`vars`. -/
theorem fresh_freeUnion_ne_of_mem_vars {α : Type u} [DecidableEq α] [HasFresh α]
    {vars : List α} {sets : List (Finset α)} {x : α} (h : x ∈ vars) :
    HasFresh.fresh (freeUnion vars sets) ≠ x := by
  intro heq
  apply HasFresh.fresh_notMem (freeUnion vars sets)
  rw [heq]
  exact mem_freeUnion_of_mem_vars h

/-- A fresh variable chosen outside `freeUnion vars sets` avoids every finite set in `sets`. -/
theorem fresh_freeUnion_notMem_of_mem_sets {α : Type u} [DecidableEq α] [HasFresh α]
    {vars : List α} {sets : List (Finset α)} {s : Finset α} (hs : s ∈ sets) :
    HasFresh.fresh (freeUnion vars sets) ∉ s := by
  intro hx
  exact HasFresh.fresh_notMem (freeUnion vars sets) (mem_freeUnion_of_mem_sets hs hx)

/-- Constant function mapping any string identifier to `{1, 2, 3} : Finset ℕ` for illustrating
`freeUnion` elaboration. -/
@[expose] def freeUnionExampleFn (_ : String) : Finset ℕ :=
  {1, 2, 3}

/-- Equivalence between the elaborated union expression
`∅ ∪ {x} ∪ id xs ∪ freeUnionExampleFn var : Finset ℕ` and
`freeUnion [x] [id xs, freeUnionExampleFn var]`. -/
theorem freeUnion_example_eq (x : ℕ) (xs : Finset ℕ) (var : String) :
    (∅ ∪ ({x} : Finset ℕ) ∪ id xs ∪ freeUnionExampleFn var) =
      freeUnion [x] [id xs, freeUnionExampleFn var] ∧
    freeUnion [x] [id xs, freeUnionExampleFn var] = insert x (xs ∪ {1, 2, 3}) := by
  constructor
  · ext a
    simp only [freeUnion, freeUnionExampleFn, Finset.empty_union, Finset.mem_union,
      Finset.mem_singleton, id_eq, Finset.mem_insert, List.toFinset_cons, List.toFinset_nil,
      insert_empty_eq, List.foldl_cons, List.foldl_nil]
    tauto
  · ext a
    simp only [freeUnion, freeUnionExampleFn, List.toFinset_cons, List.toFinset_nil,
      insert_empty_eq, List.foldl_cons, List.foldl_nil, Finset.empty_union, id_eq,
      Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]

/-- Selecting a fresh natural number outside `∅ ∪ {x} ∪ id xs ∪ freeUnionExampleFn var` produces a
variable distinct from `x`, outside `xs`, and outside `freeUnionExampleFn var`. -/
theorem fresh_freeUnion_example_spec (x : ℕ) (xs : Finset ℕ) (var : String) :
    let y := HasFresh.fresh (∅ ∪ ({x} : Finset ℕ) ∪ id xs ∪ freeUnionExampleFn var)
    y ≠ x ∧ y ∉ xs ∧ y ∉ freeUnionExampleFn var := by
  intro y
  have hnot : y ∉ (∅ ∪ ({x} : Finset ℕ) ∪ id xs ∪ freeUnionExampleFn var) :=
    HasFresh.fresh_notMem _
  rw [(freeUnion_example_eq x xs var).1] at hnot
  refine ⟨?_, ?_, ?_⟩
  · intro h
    apply hnot
    rw [h]
    exact mem_freeUnion_of_mem_vars (by simp)
  · intro h
    exact hnot (mem_freeUnion_of_mem_sets (s := id xs) (by simp) h)
  · intro h
    exact hnot (mem_freeUnion_of_mem_sets (s := freeUnionExampleFn var) (by simp) h)

/-- Equivalence between the `free_union [freeUnionExampleFn] ℕ` term-elaborator output in local
context `(x : ℕ) (xs : Finset ℕ) (var : String)`, `freeUnion [x] [xs, freeUnionExampleFn var]`,
and `insert x (xs ∪ {1, 2, 3})`. -/
theorem free_union_example_eq (x : ℕ) (xs : Finset ℕ) (var : String) :
    (free_union [freeUnionExampleFn] ℕ) =
      freeUnion [x] [xs, freeUnionExampleFn var] ∧
    (free_union [freeUnionExampleFn] ℕ) = insert x (xs ∪ {1, 2, 3}) := by
  constructor <;>
  · ext a
    simp only [freeUnion, freeUnionExampleFn, Finset.empty_union, Finset.mem_union,
      Finset.mem_singleton, Finset.mem_insert, List.toFinset_cons, List.toFinset_nil,
      insert_empty_eq, List.foldl_cons, List.foldl_nil]
    tauto

/-- Selecting a fresh natural number outside `free_union [freeUnionExampleFn] ℕ` produces a
variable distinct from `x`, outside `xs`, and outside `freeUnionExampleFn var`. -/
theorem fresh_free_union_example_spec (x : ℕ) (xs : Finset ℕ) (var : String) :
    let S := (free_union [freeUnionExampleFn] ℕ)
    let y := HasFresh.fresh S
    y ≠ x ∧ y ∉ xs ∧ y ∉ freeUnionExampleFn var := by
  intro S y
  have hnot : y ∉ S := HasFresh.fresh_notMem S
  dsimp only [S] at hnot
  rw [(free_union_example_eq x xs var).1] at hnot
  refine ⟨?_, ?_, ?_⟩
  · intro h
    apply hnot
    rw [h]
    exact mem_freeUnion_of_mem_vars (by simp)
  · intro h
    exact hnot (mem_freeUnion_of_mem_sets (s := xs) (by simp) h)
  · intro h
    exact hnot (mem_freeUnion_of_mem_sets (s := freeUnionExampleFn var) (by simp) h)

/-! ### Locally Nameless Simply Typed $\lambda$-Calculus (`STLC`) -/

namespace STLC

/-- Simple types of the simply typed $\lambda$-calculus: base types indexed by `ℕ` and function
types `arrow τ₁ τ₂`. -/
inductive Ty : Type
  | base (n : ℕ) : Ty
  | arrow (τ₁ τ₂ : Ty) : Ty
  deriving DecidableEq

/-- Pre-terms of the simply typed $\lambda$-calculus in the locally nameless representation:
bound variables are represented by de Bruijn indices (`bvar i`) and free variables by names
(`fvar x`). -/
inductive Term (Var : Type u) : Type u
  | bvar (i : ℕ) : Term Var
  | fvar (x : Var) : Term Var
  | app (t₁ t₂ : Term Var) : Term Var
  | lam (τ : Ty) (t : Term Var) : Term Var
  deriving DecidableEq

namespace Term

variable {Var : Type u}

/-- The finite set of free variables occurring in a locally nameless term. -/
@[expose] def fv [DecidableEq Var] : Term Var → Finset Var
  | .bvar _ => ∅
  | .fvar x => {x}
  | .app t₁ t₂ => t₁.fv ∪ t₂.fv
  | .lam _ t => t.fv

@[simp, grind =]
theorem fv_bvar [DecidableEq Var] (i : ℕ) :
    (Term.bvar i : Term Var).fv = ∅ :=
  rfl

@[simp, grind =]
theorem fv_fvar [DecidableEq Var] (x : Var) :
    (Term.fvar x).fv = {x} :=
  rfl

@[simp, grind =]
theorem fv_app [DecidableEq Var] (t₁ t₂ : Term Var) :
    (Term.app t₁ t₂).fv = t₁.fv ∪ t₂.fv :=
  rfl

@[simp, grind =]
theorem fv_lam [DecidableEq Var] (τ : Ty) (t : Term Var) :
    (Term.lam τ t).fv = t.fv :=
  rfl

/-- Variable opening at de Bruijn depth `k`: replaces bound variable index `k` with `u`. -/
@[expose] def openRec (k : ℕ) (u : Term Var) : Term Var → Term Var
  | .bvar i => if i = k then u else .bvar i
  | .fvar x => .fvar x
  | .app t₁ t₂ => .app (openRec k u t₁) (openRec k u t₂)
  | .lam τ t => .lam τ (openRec (k + 1) u t)

/-- Opens the outermost bound variable (index `0`) of `t` with the free variable `x`. -/
@[expose] def openVar (x : Var) (t : Term Var) : Term Var :=
  openRec 0 (.fvar x) t

@[simp, grind =]
theorem openRec_bvar_eq (k : ℕ) (u : Term Var) :
    openRec k u (.bvar k) = u := by
  simp [openRec]

@[simp, grind =]
theorem openRec_bvar_ne {i k : ℕ} (u : Term Var) (h : i ≠ k) :
    openRec k u (.bvar i) = .bvar i := by
  simp [openRec, h]

@[simp, grind =]
theorem openRec_fvar (k : ℕ) (u : Term Var) (x : Var) :
    openRec k u (.fvar x) = .fvar x :=
  rfl

@[simp, grind =]
theorem openRec_app (k : ℕ) (u t₁ t₂ : Term Var) :
    openRec k u (.app t₁ t₂) = .app (openRec k u t₁) (openRec k u t₂) :=
  rfl

@[simp, grind =]
theorem openRec_lam (k : ℕ) (u : Term Var) (τ : Ty) (t : Term Var) :
    openRec k u (.lam τ t) = .lam τ (openRec (k + 1) u t) :=
  rfl

@[simp, grind =]
theorem openVar_bvar_zero (x : Var) :
    (Term.bvar 0).openVar x = .fvar x :=
  rfl

@[simp, grind =]
theorem openVar_fvar (x y : Var) :
    (Term.fvar y).openVar x = .fvar y :=
  rfl

@[simp, grind =]
theorem openVar_app (x : Var) (t₁ t₂ : Term Var) :
    (Term.app t₁ t₂).openVar x = .app (t₁.openVar x) (t₂.openVar x) :=
  rfl

end Term

/-- Locally closed terms of STLC, defined with cofinite quantification on $\lambda$-abstractions. -/
inductive IsLC {Var : Type u} : Term Var → Prop
  | fvar (x : Var) : IsLC (.fvar x)
  | app {t₁ t₂ : Term Var} : IsLC t₁ → IsLC t₂ → IsLC (.app t₁ t₂)
  | lam {τ : Ty} {t : Term Var} (L : Finset Var) :
      (∀ x ∉ L, IsLC (t.openVar x)) → IsLC (.lam τ t)

/-- Small-step $\beta$-reduction on locally closed STLC terms. -/
inductive Step {Var : Type u} : Term Var → Term Var → Prop
  | beta (τ : Ty) (t u : Term Var) :
      IsLC (.lam τ t) → IsLC u → Step (.app (.lam τ t) u) (Term.openRec 0 u t)
  | appLeft {t₁ t₁' t₂ : Term Var} :
      IsLC t₂ → Step t₁ t₁' → Step (.app t₁ t₂) (.app t₁' t₂)
  | appRight {t₁ t₂ t₂' : Term Var} :
      IsLC t₁ → Step t₂ t₂' → Step (.app t₁ t₂) (.app t₁ t₂')

/-- The abstract reduction system (`ReductionSystem`) of STLC $\beta$-reduction. -/
@[expose] def reductionSystem (Var : Type u) : ReductionSystem (Term Var) :=
  ⟨{p | Step p.1 p.2}⟩

/-- Locally nameless typing judgment `HasType Γ t τ` for the simply typed $\lambda$-calculus,
using `TypingContext Var Ty` (`List.Sigma`) and cofinite quantification for $\lambda$-binders. -/
inductive HasType {Var : Type u} [DecidableEq Var] :
    TypingContext Var Ty → Term Var → Ty → Prop
  | fvar {Γ : TypingContext Var Ty} {x : Var} {τ : Ty} :
      Γ.NodupKeys → Γ.dlookup x = some τ → HasType Γ (.fvar x) τ
  | app {Γ : TypingContext Var Ty} {t₁ t₂ : Term Var} {τ₁ τ₂ : Ty} :
      HasType Γ t₁ (.arrow τ₁ τ₂) → HasType Γ t₂ τ₁ → HasType Γ (.app t₁ t₂) τ₂
  | lam {Γ : TypingContext Var Ty} {t : Term Var} {τ₁ τ₂ : Ty} (L : Finset Var) :
      (∀ x ∉ L, HasType (Γ.extend x τ₁) (t.openVar x) τ₂) →
        HasType Γ (.lam τ₁ t) (.arrow τ₁ τ₂)

/-- Regularity of locally nameless typing: every well-typed STLC term is locally closed. -/
theorem HasType.isLC {Var : Type u} [DecidableEq Var] {Γ : TypingContext Var Ty}
    {t : Term Var} {τ : Ty} (h : HasType Γ t τ) : IsLC t := by
  induction h with
  | fvar _ _ => exact IsLC.fvar _
  | app _ _ ih₁ ih₂ => exact IsLC.app ih₁ ih₂
  | lam L _ ih => exact IsLC.lam L ih

/-- Fresh binder selection via `HasFresh` and `freeUnion`: from a cofinitely quantified
$\lambda$-body typing hypothesis, `HasFresh.fresh (freeUnion [] [L, Γ.dom, t.fv])` computes a
concrete witness variable `x` fresh with respect to `L`, `Γ.dom`, and `t.fv` for which the opened
body `t.openVar x` is well-typed in `Γ.extend x τ₁`. -/
theorem HasType.exists_fresh_body {Var : Type u} [DecidableEq Var] [HasFresh Var]
    (Γ : TypingContext Var Ty) (t : Term Var) (τ₁ τ₂ : Ty) (L : Finset Var)
    (hbody : ∀ x ∉ L, HasType (Γ.extend x τ₁) (t.openVar x) τ₂) :
    ∃ x : Var, x ∉ L ∧ x ∉ Γ.dom ∧ x ∉ t.fv ∧
      HasType (Γ.extend x τ₁) (t.openVar x) τ₂ := by
  let S := freeUnion ([] : List Var) [L, Γ.dom, t.fv]
  let x := HasFresh.fresh S
  have hxL : x ∉ L :=
    fresh_freeUnion_notMem_of_mem_sets (vars := []) (sets := [L, Γ.dom, t.fv]) (by simp)
  have hxΓ : x ∉ Γ.dom :=
    fresh_freeUnion_notMem_of_mem_sets (vars := []) (sets := [L, Γ.dom, t.fv]) (by simp)
  have hxt : x ∉ t.fv :=
    fresh_freeUnion_notMem_of_mem_sets (vars := []) (sets := [L, Γ.dom, t.fv]) (by simp)
  exact ⟨x, hxL, hxΓ, hxt, hbody x hxL⟩

/-- In any variable type equipped with `HasFresh`, every valid typing derivation `HasType Γ t τ`
takes place in a context `Γ` with duplicate-free keys (`Γ.NodupKeys`). -/
theorem HasType.nodupKeys {Var : Type u} [DecidableEq Var] [HasFresh Var]
    {Γ : TypingContext Var Ty} {t : Term Var} {τ : Ty} (h : HasType Γ t τ) :
    Γ.NodupKeys := by
  induction h with
  | fvar hnd _ => exact hnd
  | app _ _ ih₁ _ => exact ih₁
  | @lam Γ t τ₁ τ₂ L _ ih =>
    let x := HasFresh.fresh (freeUnion ([] : List Var) [L, Γ.dom])
    have hxL : x ∉ L :=
      fresh_freeUnion_notMem_of_mem_sets (vars := []) (sets := [L, Γ.dom]) (by simp)
    exact ((TypingContext.nodupKeys_extend_iff Γ x τ₁).mp (ih x hxL)).2

/-- The identity $\lambda$-term $\lambda (x : \mathsf{base}\;0).\, x$ in locally nameless form. -/
@[expose] def idTerm (Var : Type u) : Term Var :=
  .lam (.base 0) (.bvar 0)

/-- The identity term `idTerm` is locally closed. -/
theorem isLC_idTerm (Var : Type u) : IsLC (idTerm Var) :=
  IsLC.lam ∅ fun x _ ↦ IsLC.fvar x

/-- The identity term `idTerm` is well-typed in the empty context with type
`arrow (base 0) (base 0)`. -/
theorem hasType_idTerm {Var : Type u} [DecidableEq Var] :
    HasType ([] : TypingContext Var Ty) (idTerm Var) (.arrow (.base 0) (.base 0)) := by
  refine HasType.lam ∅ fun x _ ↦ ?_
  exact HasType.fvar (List.nodupKeys_singleton ⟨x, Ty.base 0⟩)
    (TypingContext.dlookup_extend_eq [] x (Ty.base 0))

/-- Applying `idTerm` to a free variable `x` reduces in one $\beta$-step to `Term.fvar x` in
`STLC.reductionSystem`. -/
theorem idTerm_beta_step {Var : Type u} (x : Var) :
    (reductionSystem Var).Red (.app (idTerm Var) (.fvar x)) (.fvar x) :=
  Step.beta (.base 0) (.bvar 0) (.fvar x) (isLC_idTerm Var) (IsLC.fvar x)

end STLC

end Papers.arxiv_2602_15078
