module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Borja Sierra Miranda, Yunsong Wang, and
   Lukas Zenger, "Proof Theory for Non-Contingency Logic", arXiv:2609.38975,
   https://arxiv.org/abs/2609.38975. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Rel
public import PaperLib.Logic.Modal.Correspondence
import Mathlib.Logic.Relation

/-!
# Generalized Path Conditions and Grammar-Theoretic Frame Closures

This module develops the general grammar-theoretic framework of Generalized Path Conditions (GPCs)
on homogeneous binary accessibility relations `SetRel`:
- Two-symbol path alphabet `SetRel.PathLetter` (`fwd` and `bwd`), letter involution
  `SetRel.PathLetter.inv`, finite path words `SetRel.PathWord`, and word converse
  `SetRel.PathWord.converse`.
- Context-free path rewrite rules `SetRel.PathRule`, path grammars `SetRel.PathGrammar`, single-GPC
  two-rule grammars `SetRel.PathGrammar.gpc`, GPC-set grammars `SetRel.PathGrammar.ofGpcSet`,
  one-step and multi-step derivations (`SetRel.PathGrammar.Step`, `SetRel.PathGrammar.Derives`),
  generated languages `SetRel.PathGrammar.lang`, concatenation congruence, monotonicity, and
  grammar symmetry `SetRel.PathGrammar.IsSymm` with converse derivation.
- Word relations `SetRel.letterRel` and `SetRel.wordRel` ($Q^\beta$), composition along append,
  converse-inverse duality, relation monotonicity, subword substitution, right-concatenation,
  disjoint-union commutation, and behavior on the universal and empty relations.
- Generalized path condition satisfaction `SetRel.GpcSatisfied`, GPC frame class
  `SetRel.IsGpcFrame`, the Finite Basis theorems (`SetRel.gpcSatisfied_iff_wordRel_subset`,
  `SetRel.isGpcFrame_iff_forall_wordRel_subset`), and derivation soundness
  `SetRel.IsGpcFrame.wordRel_subset_of_derives`.
- Grammar-theoretic frame closure `SetRel.gpcClosure`, extensivity, GPC-frame soundness, idempotence
  under symmetric grammars, minimality, fixed-point characterization, and monotonicity.
- Classical modal frame correspondences for reflexivity ($\varepsilon$), transitivity
  ($\mathrm{fwd}\,\mathrm{fwd}$), symmetry ($\mathrm{bwd}$), and Euclideanity
  ($\mathrm{bwd}\,\mathrm{fwd}$), together with non-expressibility of seriality by any set of
  generalized path conditions (`SetRel.not_isSerial_iff_isGpcFrame`).

## Main declarations

- `SetRel.PathLetter`, `SetRel.PathLetter.inv`, `SetRel.PathWord`, `SetRel.PathWord.converse`:
  path alphabet, letter involution, path words, and word converse.
- `SetRel.PathRule`, `SetRel.PathGrammar`, `SetRel.PathGrammar.gpc`,
  `SetRel.PathGrammar.ofGpcSet`, `SetRel.PathGrammar.Step`, `SetRel.PathGrammar.Derives`,
  `SetRel.PathGrammar.lang`, `SetRel.PathGrammar.IsSymm`: path grammars, derivations, and symmetry.
- `SetRel.letterRel`, `SetRel.wordRel`, `SetRel.wordRel_append`, `SetRel.wordRel_converse`,
  `SetRel.wordRel_mono`, `SetRel.wordRel_subst`: relational word semantics and algebraic laws.
- `SetRel.GpcSatisfied`, `SetRel.IsGpcFrame`, `SetRel.gpcSatisfied_iff_wordRel_subset`,
  `SetRel.isGpcFrame_iff_forall_wordRel_subset`, `SetRel.IsGpcFrame.wordRel_subset_of_derives`:
  GPC satisfaction and the Finite Basis theorem.
- `SetRel.gpcClosure`, `SetRel.subset_gpcClosure`, `SetRel.isGpcFrame_gpcClosure`,
  `SetRel.gpcClosure_gpcClosure`, `SetRel.gpcClosure_minimal`, `SetRel.gpcClosure_eq_self_iff`,
  `SetRel.gpcClosure_mono`: grammar-theoretic closure operator.
- `SetRel.gpcSatisfied_nil_iff`, `SetRel.gpcSatisfied_fwd_fwd_iff`,
  `SetRel.gpcSatisfied_bwd_iff`, `SetRel.gpcSatisfied_bwd_fwd_iff`,
  `SetRel.not_isSerial_iff_isGpcFrame`: classical frame correspondences and non-expressibility of
  seriality.
-/

@[expose] public section

namespace SetRel

universe w w₁ w₂

section AlphabetAndWords

/-- Two-symbol path alphabet indexing forward transitions (`fwd`) and backward transitions
(`bwd`). -/
inductive PathLetter : Type
  /-- Forward transition step along the base relation $R$. -/
  | fwd : PathLetter
  /-- Backward transition step along the converse relation $R^{-1}$. -/
  | bwd : PathLetter
  deriving DecidableEq, Repr

/-- `Fintype` instance enumerating the two symbols `PathLetter.fwd` and `PathLetter.bwd`. -/
instance instFintypePathLetter : Fintype PathLetter where
  elems := {.fwd, .bwd}
  complete z := by cases z <;> simp

/-- Letter involution swapping `PathLetter.fwd` and `PathLetter.bwd`. -/
def PathLetter.inv : PathLetter → PathLetter
  | .fwd => .bwd
  | .bwd => .fwd

/-- Definitional expansion of `PathLetter.inv`. -/
lemma PathLetter.inv_def (z : PathLetter) :
    z.inv = match z with | .fwd => .bwd | .bwd => .fwd := by
  cases z <;> rfl

/-- Forward letter inverts to backward letter. -/
@[simp, grind =] theorem PathLetter.inv_fwd : PathLetter.fwd.inv = .bwd := rfl

/-- Backward letter inverts to forward letter. -/
@[simp, grind =] theorem PathLetter.inv_bwd : PathLetter.bwd.inv = .fwd := rfl

/-- `PathLetter.inv` is an involution. -/
@[simp, grind =] theorem PathLetter.inv_inv (z : PathLetter) : z.inv.inv = z := by
  cases z <;> rfl

/-- `PathLetter.inv` is injective. -/
theorem PathLetter.inv_injective : Function.Injective PathLetter.inv :=
  Function.LeftInverse.injective PathLetter.inv_inv

/-- Injectivity equivalence for `PathLetter.inv`. -/
@[simp, grind =] theorem PathLetter.inv_inj {z₁ z₂ : PathLetter} : z₁.inv = z₂.inv ↔ z₁ = z₂ :=
  PathLetter.inv_injective.eq_iff

/-- Finite word over `PathLetter`, representing a relational path pattern. -/
abbrev PathWord := List PathLetter

/-- Formal converse $\overline{\beta}$ of a path word $\beta$, reversing $\beta$ and inverting
each letter. -/
def PathWord.converse (β : PathWord) : PathWord := (β.map PathLetter.inv).reverse

/-- Definitional expansion of `PathWord.converse`. -/
lemma PathWord.converse_def (β : PathWord) :
    PathWord.converse β = (β.map PathLetter.inv).reverse := rfl

/-- Converse of the empty path word is empty. -/
@[simp, grind =] theorem PathWord.converse_nil : PathWord.converse [] = [] := rfl

/-- Converse of a cons word `z :: β` is `PathWord.converse β ++ [z.inv]`. -/
@[simp, grind =] theorem PathWord.converse_cons (z : PathLetter) (β : PathWord) :
    PathWord.converse (z :: β) = PathWord.converse β ++ [z.inv] := by
  simp [PathWord.converse_def]

/-- Converse anti-distributes over word concatenation:
$\overline{\beta \gamma} = \overline{\gamma} \overline{\beta}$. -/
@[simp, grind =] theorem PathWord.converse_append (β γ : PathWord) :
    PathWord.converse (β ++ γ) = PathWord.converse γ ++ PathWord.converse β := by
  simp [PathWord.converse_def]

/-- Word converse is an involution: $\overline{\overline{\beta}} = \beta$. -/
@[simp, grind =] theorem PathWord.converse_converse (β : PathWord) :
    PathWord.converse (PathWord.converse β) = β := by
  induction β with | nil => rfl | cons z β ih => simp [ih]

/-- Converse of a singleton word `[z]` is `[z.inv]`. -/
@[simp, grind =] theorem PathWord.converse_singleton (z : PathLetter) :
    PathWord.converse [z] = [z.inv] := rfl

/-- Word converse preserves length. -/
@[simp, grind =] theorem PathWord.length_converse (β : PathWord) :
    (PathWord.converse β).length = β.length := by
  simp [PathWord.converse_def]

/-- `PathWord.converse` is injective. -/
theorem PathWord.converse_injective : Function.Injective PathWord.converse :=
  Function.LeftInverse.injective PathWord.converse_converse

/-- Injectivity equivalence for `PathWord.converse`. -/
@[simp, grind =] theorem PathWord.converse_inj {β γ : PathWord} :
    PathWord.converse β = PathWord.converse γ ↔ β = γ :=
  PathWord.converse_injective.eq_iff

end AlphabetAndWords

section PathGrammars

/-- Context-free rewrite rule $z \to \delta$ rewriting a single `PathLetter` `lhs` to a
`PathWord` `rhs`. -/
@[ext] structure PathRule where
  /-- Left-hand side letter being rewritten. -/
  lhs : PathLetter
  /-- Right-hand side replacement word. -/
  rhs : PathWord
  deriving DecidableEq, Repr

/-- Converse rule $\overline{r} = (\overline{z} \to \overline{\delta})$ associated with a rule
$r = (z \to \delta)$. -/
def PathRule.converse (r : PathRule) : PathRule := ⟨r.lhs.inv, PathWord.converse r.rhs⟩

/-- Definitional expansion of `PathRule.converse`. -/
lemma PathRule.converse_def (r : PathRule) :
    r.converse = ⟨r.lhs.inv, PathWord.converse r.rhs⟩ := rfl

/-- Left-hand side of `r.converse` is `r.lhs.inv`. -/
@[simp, grind =] theorem PathRule.converse_lhs (r : PathRule) :
    r.converse.lhs = r.lhs.inv := rfl

/-- Right-hand side of `r.converse` is `PathWord.converse r.rhs`. -/
@[simp, grind =] theorem PathRule.converse_rhs (r : PathRule) :
    r.converse.rhs = PathWord.converse r.rhs := rfl

/-- Rule converse is an involution. -/
@[simp, grind =] theorem PathRule.converse_converse (r : PathRule) :
    r.converse.converse = r := by ext <;> simp

/-- Path grammar: a set of context-free `PathRule`s over `PathLetter`. -/
abbrev PathGrammar := Set PathRule

/-- Two-rule path grammar $\mathcal{G}(\alpha) = \{\mathrm{fwd} \to \alpha,\;
\mathrm{bwd} \to \overline{\alpha}\}$ associated with a generalized path condition $\alpha$. -/
def PathGrammar.gpc (α : PathWord) : PathGrammar := {⟨.fwd, α⟩, ⟨.bwd, PathWord.converse α⟩}

/-- Definitional expansion of `PathGrammar.gpc`. -/
lemma PathGrammar.gpc_def (α : PathWord) :
    PathGrammar.gpc α = {⟨.fwd, α⟩, ⟨.bwd, PathWord.converse α⟩} := rfl

/-- Membership characterization for `PathGrammar.gpc`. -/
@[simp, grind =] theorem PathGrammar.mem_gpc_iff {α : PathWord} {r : PathRule} :
    r ∈ PathGrammar.gpc α ↔ r = ⟨.fwd, α⟩ ∨ r = ⟨.bwd, PathWord.converse α⟩ := Iff.rfl

/-- Path grammar $\mathcal{G}(G) = \bigcup_{\alpha \in G} \mathcal{G}(\alpha)$ associated with
a set $G$ of generalized path conditions. -/
def PathGrammar.ofGpcSet (G : Set PathWord) : PathGrammar := ⋃ α ∈ G, PathGrammar.gpc α

/-- Definitional expansion of `PathGrammar.ofGpcSet`. -/
lemma PathGrammar.ofGpcSet_def (G : Set PathWord) :
    PathGrammar.ofGpcSet G = ⋃ α ∈ G, PathGrammar.gpc α := rfl

/-- Membership characterization for `PathGrammar.ofGpcSet`. -/
@[simp, grind =] theorem PathGrammar.mem_ofGpcSet_iff {G : Set PathWord} {r : PathRule} :
    r ∈ PathGrammar.ofGpcSet G ↔ ∃ α ∈ G, r ∈ PathGrammar.gpc α := by
  simp [PathGrammar.ofGpcSet_def]

/-- Monotonicity of `PathGrammar.ofGpcSet` with respect to subset inclusion. -/
@[gcongr] theorem PathGrammar.ofGpcSet_mono {G₁ G₂ : Set PathWord} (h : G₁ ⊆ G₂) :
    PathGrammar.ofGpcSet G₁ ⊆ PathGrammar.ofGpcSet G₂ :=
  Set.biUnion_subset_biUnion_left h

/-- One-step context-free derivation $\beta \Rightarrow_S \gamma$ in path grammar $S$:
$\beta = \rho \, z \, \tau$ and $\gamma = \rho \, \delta \, \tau$ for some rule
$(z \to \delta) \in S$. -/
def PathGrammar.Step (S : PathGrammar) (β γ : PathWord) : Prop :=
  ∃ ρ τ r, r ∈ S ∧ β = ρ ++ [r.lhs] ++ τ ∧ γ = ρ ++ r.rhs ++ τ

/-- Definitional expansion of `PathGrammar.Step`. -/
lemma PathGrammar.step_def (S : PathGrammar) (β γ : PathWord) :
    S.Step β γ = ∃ ρ τ r, r ∈ S ∧ β = ρ ++ [r.lhs] ++ τ ∧ γ = ρ ++ r.rhs ++ τ := rfl

/-- Unfolding characterization of `PathGrammar.Step`. -/
@[simp, grind =] theorem PathGrammar.step_iff {S : PathGrammar} {β γ : PathWord} :
    S.Step β γ ↔ ∃ ρ τ r, r ∈ S ∧ β = ρ ++ [r.lhs] ++ τ ∧ γ = ρ ++ r.rhs ++ τ := Iff.rfl

/-- Applying a rule `r ∈ S` directly rewrites `[r.lhs]` to `r.rhs`. -/
theorem PathGrammar.step_of_mem {S : PathGrammar} {r : PathRule} (hr : r ∈ S) :
    S.Step [r.lhs] r.rhs :=
  ⟨[], [], r, hr, rfl, (List.append_nil _).symm⟩

/-- Multi-step reflexive-transitive derivation $\beta \Rightarrow_S^* \gamma$ in path grammar
$S$. -/
abbrev PathGrammar.Derives (S : PathGrammar) := Relation.ReflTransGen S.Step

/-- Language $L(S, \beta) = \{\gamma \mid \beta \Rightarrow_S^* \gamma\}$ generated from start
word $\beta$ by path grammar $S$. -/
def PathGrammar.lang (S : PathGrammar) (β : PathWord) : Set PathWord := {γ | S.Derives β γ}

/-- Definitional expansion of `PathGrammar.lang`. -/
lemma PathGrammar.lang_def (S : PathGrammar) (β : PathWord) :
    S.lang β = {γ | S.Derives β γ} := rfl

/-- Membership characterization for `PathGrammar.lang`. -/
@[simp, grind =] theorem PathGrammar.mem_lang_iff {S : PathGrammar} {β γ : PathWord} :
    γ ∈ S.lang β ↔ S.Derives β γ := Iff.rfl

/-- Every start word $\beta$ belongs to $L(S, \beta)$. -/
theorem PathGrammar.self_mem_lang (S : PathGrammar) (β : PathWord) :
    β ∈ S.lang β :=
  Relation.ReflTransGen.refl

/-- Left concatenation congruence for one-step derivations:
$\beta \Rightarrow_S \gamma \implies \mu\beta \Rightarrow_S \mu\gamma$. -/
theorem PathGrammar.Step.append_left {S : PathGrammar} {β γ : PathWord} (h : S.Step β γ)
    (μ : PathWord) : S.Step (μ ++ β) (μ ++ γ) := by
  obtain ⟨ρ, τ, r, hr, rfl, rfl⟩ := h
  exact ⟨μ ++ ρ, τ, r, hr, by simp [List.append_assoc], by simp [List.append_assoc]⟩

/-- Right concatenation congruence for one-step derivations:
$\beta \Rightarrow_S \gamma \implies \beta\nu \Rightarrow_S \gamma\nu$. -/
theorem PathGrammar.Step.append_right {S : PathGrammar} {β γ : PathWord} (h : S.Step β γ)
    (ν : PathWord) : S.Step (β ++ ν) (γ ++ ν) := by
  obtain ⟨ρ, τ, r, hr, rfl, rfl⟩ := h
  exact ⟨ρ, τ ++ ν, r, hr, by simp [List.append_assoc], by simp [List.append_assoc]⟩

/-- Left concatenation congruence for multi-step derivations:
$\beta \Rightarrow_S^* \gamma \implies \mu\beta \Rightarrow_S^* \mu\gamma$. -/
theorem PathGrammar.Derives.append_left {S : PathGrammar} {β γ : PathWord} (h : S.Derives β γ)
    (μ : PathWord) : S.Derives (μ ++ β) (μ ++ γ) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (hstep.append_left μ)

/-- Right concatenation congruence for multi-step derivations:
$\beta \Rightarrow_S^* \gamma \implies \beta\nu \Rightarrow_S^* \gamma\nu$. -/
theorem PathGrammar.Derives.append_right {S : PathGrammar} {β γ : PathWord} (h : S.Derives β γ)
    (ν : PathWord) : S.Derives (β ++ ν) (γ ++ ν) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (hstep.append_right ν)

/-- Simultaneous concatenation congruence for multi-step derivations:
$\beta_1 \Rightarrow_S^* \gamma_1$ and $\beta_2 \Rightarrow_S^* \gamma_2$ imply
$\beta_1\beta_2 \Rightarrow_S^* \gamma_1\gamma_2$. -/
theorem PathGrammar.Derives.append {S : PathGrammar} {β₁ γ₁ β₂ γ₂ : PathWord}
    (h₁ : S.Derives β₁ γ₁) (h₂ : S.Derives β₂ γ₂) :
    S.Derives (β₁ ++ β₂) (γ₁ ++ γ₂) :=
  (h₁.append_right β₂).trans (h₂.append_left γ₁)

/-- Monotonicity of one-step derivations under grammar inclusion $S_1 \subseteq S_2$. -/
theorem PathGrammar.Step.mono {S₁ S₂ : PathGrammar} (hS : S₁ ⊆ S₂) {β γ : PathWord}
    (h : S₁.Step β γ) : S₂.Step β γ := by
  obtain ⟨ρ, τ, r, hr, hβ, hγ⟩ := h
  exact ⟨ρ, τ, r, hS hr, hβ, hγ⟩

/-- Monotonicity of multi-step derivations under grammar inclusion $S_1 \subseteq S_2$. -/
theorem PathGrammar.Derives.mono {S₁ S₂ : PathGrammar} (hS : S₁ ⊆ S₂) {β γ : PathWord}
    (h : S₁.Derives β γ) : S₂.Derives β γ := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (hstep.mono hS)

/-- Monotonicity of generated languages under grammar inclusion $S_1 \subseteq S_2$. -/
@[gcongr] theorem PathGrammar.lang_mono {S₁ S₂ : PathGrammar} (hS : S₁ ⊆ S₂) (β : PathWord) :
    S₁.lang β ⊆ S₂.lang β :=
  fun _ hγ ↦ hγ.mono hS

/-- A path grammar $S$ is *symmetric* (`S.IsSymm`) if whenever $(z \to \delta) \in S$, the
converse rule $(\overline{z} \to \overline{\delta})$ also belongs to $S$. -/
def PathGrammar.IsSymm (S : PathGrammar) : Prop :=
  ∀ r ∈ S, r.converse ∈ S

/-- Definitional expansion of `PathGrammar.IsSymm`. -/
lemma PathGrammar.isSymm_def (S : PathGrammar) :
    S.IsSymm = ∀ r ∈ S, r.converse ∈ S := rfl

/-- Unfolding characterization of `PathGrammar.IsSymm`. -/
@[simp, grind =] theorem PathGrammar.isSymm_iff {S : PathGrammar} :
    S.IsSymm ↔ ∀ r ∈ S, r.converse ∈ S := Iff.rfl

/-- Every single-condition grammar `PathGrammar.gpc α` is symmetric. -/
theorem PathGrammar.isSymm_gpc (α : PathWord) : (PathGrammar.gpc α).IsSymm := by
  rintro r (rfl | rfl)
  · exact Or.inr rfl
  · exact Or.inl (by ext <;> simp)

/-- Every GPC-set grammar `PathGrammar.ofGpcSet G` is symmetric. -/
theorem PathGrammar.isSymm_ofGpcSet (G : Set PathWord) : (PathGrammar.ofGpcSet G).IsSymm := by
  rintro r hr
  rw [PathGrammar.mem_ofGpcSet_iff] at hr ⊢
  obtain ⟨α, hα, hrα⟩ := hr
  exact ⟨α, hα, PathGrammar.isSymm_gpc α r hrα⟩

/-- In a symmetric path grammar $S$, one-step derivation commutes with word converse:
$\beta \Rightarrow_S \gamma \implies \overline{\beta} \Rightarrow_S \overline{\gamma}$. -/
theorem PathGrammar.Step.converse {S : PathGrammar} (hS : S.IsSymm) {β γ : PathWord}
    (h : S.Step β γ) : S.Step (PathWord.converse β) (PathWord.converse γ) := by
  obtain ⟨ρ, τ, r, hr, rfl, rfl⟩ := h
  refine ⟨PathWord.converse τ, PathWord.converse ρ, r.converse, hS r hr, ?_, ?_⟩
  · simp [List.append_assoc]
  · simp [List.append_assoc]

/-- In a symmetric path grammar $S$, multi-step derivation commutes with word converse:
$\beta \Rightarrow_S^* \gamma \implies \overline{\beta} \Rightarrow_S^* \overline{\gamma}$. -/
theorem PathGrammar.Derives.converse {S : PathGrammar} (hS : S.IsSymm) {β γ : PathWord}
    (h : S.Derives β γ) : S.Derives (PathWord.converse β) (PathWord.converse γ) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (hstep.converse hS)

end PathGrammars

section WordRelations

/-- Single-letter relational interpretation: `Q.letterRel .fwd = Q` and
`Q.letterRel .bwd = Q.inv`. -/
def letterRel {X : Type w} (Q : SetRel X X) : PathLetter → SetRel X X
  | .fwd => Q
  | .bwd => Q.inv

/-- Structural match expansion of `SetRel.letterRel`. -/
lemma letterRel_def {X : Type w} (Q : SetRel X X) (z : PathLetter) :
    Q.letterRel z = match z with | .fwd => Q | .bwd => Q.inv := by cases z <;> rfl

/-- Interpretation of `PathLetter.fwd` under `Q` is `Q`. -/
@[simp, grind =] theorem letterRel_fwd {X : Type w} (Q : SetRel X X) :
    Q.letterRel .fwd = Q := rfl

/-- Interpretation of `PathLetter.bwd` under `Q` is `Q.inv`. -/
@[simp, grind =] theorem letterRel_bwd {X : Type w} (Q : SetRel X X) :
    Q.letterRel .bwd = Q.inv := rfl

/-- Letter inversion corresponds to relational inverse:
$Q^{\overline{z}} = (Q^z)^{-1}$. -/
@[simp, grind =] theorem letterRel_inv {X : Type w} (Q : SetRel X X) (z : PathLetter) :
    Q.letterRel z.inv = (Q.letterRel z).inv := by cases z <;> simp

/-- Monotonicity of `SetRel.letterRel` under relation inclusion. -/
@[gcongr] theorem letterRel_mono {X : Type w} {Q₁ Q₂ : SetRel X X} (h : Q₁ ⊆ Q₂)
    (z : PathLetter) : Q₁.letterRel z ⊆ Q₂.letterRel z := by
  cases z with | fwd => exact h | bwd => exact inv_mono h

/-- Relational interpretation $Q^\beta$ of a path word $\beta$, defined recursively by
$Q^\varepsilon = \mathrm{id}_X$ and $Q^{z\beta} = Q^z \circ Q^\beta$. -/
def wordRel {X : Type w} (Q : SetRel X X) : PathWord → SetRel X X
  | [] => SetRel.id
  | z :: β => Q.letterRel z ○ Q.wordRel β

/-- Structural match expansion of `SetRel.wordRel`. -/
lemma wordRel_def {X : Type w} (Q : SetRel X X) (β : PathWord) :
    Q.wordRel β = match β with
      | [] => SetRel.id
      | z :: γ => Q.letterRel z ○ Q.wordRel γ := by cases β <;> rfl

/-- Word relation of the empty word is the identity relation `SetRel.id`. -/
@[simp, grind =] theorem wordRel_nil {X : Type w} (Q : SetRel X X) :
    Q.wordRel [] = SetRel.id := rfl

/-- Word relation of a cons word `z :: β` is `Q.letterRel z ○ Q.wordRel β`. -/
@[simp, grind =] theorem wordRel_cons {X : Type w} (Q : SetRel X X) (z : PathLetter)
    (β : PathWord) : Q.wordRel (z :: β) = Q.letterRel z ○ Q.wordRel β := rfl

/-- Word relation of a singleton word `[z]` is `Q.letterRel z`. -/
@[grind =] theorem wordRel_singleton {X : Type w} (Q : SetRel X X) (z : PathLetter) :
    Q.wordRel [z] = Q.letterRel z := by simp

/-- **Word Relations (Part 1 — Composition)**: word concatenation maps to relational
composition: $Q^{\beta \gamma} = Q^\beta \circ Q^\gamma$. -/
@[simp, grind =] theorem wordRel_append {X : Type w} (Q : SetRel X X) (β γ : PathWord) :
    Q.wordRel (β ++ γ) = Q.wordRel β ○ Q.wordRel γ := by
  induction β with | nil => simp | cons z β ih => simp [ih, comp_assoc]

/-- **Word Relations (Part 2 — Converse)**: word converse maps to relational inverse:
$Q^{\overline{\beta}} = (Q^\beta)^{-1}$. -/
@[simp, grind =] theorem wordRel_converse {X : Type w} (Q : SetRel X X) (β : PathWord) :
    Q.wordRel (PathWord.converse β) = (Q.wordRel β).inv := by
  induction β with | nil => simp | cons z β ih => simp [ih]

/-- **Word Relations (Part 3 — Monotonicity)**: if $Q_1 \subseteq Q_2$, then
$Q_1^\beta \subseteq Q_2^\beta$. -/
@[gcongr] theorem wordRel_mono {X : Type w} {Q₁ Q₂ : SetRel X X} (h : Q₁ ⊆ Q₂) (β : PathWord) :
    Q₁.wordRel β ⊆ Q₂.wordRel β := by
  induction β with
  | nil => exact Set.Subset.rfl
  | cons z β ih => exact comp_subset_comp (letterRel_mono h z) ih

/-- **Word Relations (Part 4 — Subword Substitution)**: if $Q^{\delta_1} \subseteq Q^{\delta_2}$,
then substituting $\delta_1$ for $\delta_2$ inside any context $\rho \, \cdot \, \tau$ preserves
inclusion: $Q^{\rho \delta_1 \tau} \subseteq Q^{\rho \delta_2 \tau}$. -/
theorem wordRel_subst {X : Type w} {Q : SetRel X X} {ρ δ₁ δ₂ τ : PathWord}
    (h : Q.wordRel δ₁ ⊆ Q.wordRel δ₂) :
    Q.wordRel (ρ ++ δ₁ ++ τ) ⊆ Q.wordRel (ρ ++ δ₂ ++ τ) := by
  rw [wordRel_append, wordRel_append, wordRel_append, wordRel_append]
  exact comp_subset_comp (comp_subset_comp Set.Subset.rfl h) Set.Subset.rfl

/-- Homomorphic word substitution (monotonicity): if $Q_1^z \subseteq Q_2^{\sigma(z)}$ for every
letter $z \in \{\mathrm{fwd}, \mathrm{bwd}\}$, then $Q_1^\beta \subseteq Q_2^{\sigma(\beta)}$
for every word $\beta$. -/
theorem wordRel_flatMap_mono {X : Type w} {Q₁ Q₂ : SetRel X X}
    (σ : PathLetter → PathWord)
    (h : ∀ z : PathLetter, Q₁.letterRel z ⊆ Q₂.wordRel (σ z)) (β : PathWord) :
    Q₁.wordRel β ⊆ Q₂.wordRel (β.flatMap σ) := by
  induction β with
  | nil => simp
  | cons z β ih =>
    rw [wordRel_cons, List.flatMap_cons, wordRel_append]
    exact comp_subset_comp (h z) ih

/-- Homomorphic word substitution (equality): if $Q_1^z = Q_2^{\sigma(z)}$ for every letter
$z \in \{\mathrm{fwd}, \mathrm{bwd}\}$, then $Q_1^\beta = Q_2^{\sigma(\beta)}$ for every word
$\beta$. -/
theorem wordRel_flatMap {X : Type w} {Q₁ Q₂ : SetRel X X}
    (σ : PathLetter → PathWord)
    (h : ∀ z : PathLetter, Q₁.letterRel z = Q₂.wordRel (σ z)) (β : PathWord) :
    Q₁.wordRel β = Q₂.wordRel (β.flatMap σ) := by
  induction β with
  | nil => simp
  | cons z β ih =>
    rw [wordRel_cons, List.flatMap_cons, wordRel_append, h z, ih]

/-- Iterated word relation: evaluating $Q^\alpha$ along a word $\beta$ equals evaluating $Q$
along the word obtained by substituting $\alpha$ for $\mathrm{fwd}$ and $\overline{\alpha}$
for $\mathrm{bwd}$. -/
theorem wordRel_wordRel {X : Type w} (Q : SetRel X X) (α β : PathWord) :
    (Q.wordRel α).wordRel β =
      Q.wordRel (β.flatMap fun z ↦ match z with
        | .fwd => α
        | .bwd => PathWord.converse α) := by
  refine wordRel_flatMap _ (fun z ↦ ?_) β
  cases z <;> simp

/-- Right-concatenation identity for word relations:
$Q^{\beta z} = Q^\beta \circ Q^z$. -/
theorem wordRel_concat {X : Type w} (Q : SetRel X X) (β : PathWord) (z : PathLetter) :
    Q.wordRel (β ++ [z]) = Q.wordRel β ○ Q.letterRel z := by
  rw [wordRel_append, wordRel_singleton]

private theorem inv_disjUnion {X₁ : Type w₁} {X₂ : Type w₂} (Q₁ : SetRel X₁ X₁)
    (Q₂ : SetRel X₂ X₂) : (Q₁.disjUnion Q₂).inv = Q₁.inv.disjUnion Q₂.inv := by
  ext ⟨a | a, b | b⟩ <;> rfl

private theorem letterRel_disjUnion {X₁ : Type w₁} {X₂ : Type w₂} (Q₁ : SetRel X₁ X₁)
    (Q₂ : SetRel X₂ X₂) (z : PathLetter) :
    (Q₁.disjUnion Q₂).letterRel z = (Q₁.letterRel z).disjUnion (Q₂.letterRel z) := by
  cases z <;> [rfl; exact inv_disjUnion Q₁ Q₂]

private theorem comp_disjUnion {X₁ : Type w₁} {X₂ : Type w₂} (R₁ S₁ : SetRel X₁ X₁)
    (R₂ S₂ : SetRel X₂ X₂) :
    (R₁.disjUnion R₂) ○ (S₁.disjUnion S₂) = (R₁ ○ S₁).disjUnion (R₂ ○ S₂) := by
  ext ⟨a | a, c | c⟩ <;> simp only [mem_comp, inl_inl_mem_disjUnion, inr_inr_mem_disjUnion,
    not_inl_inr_mem_disjUnion, not_inr_inl_mem_disjUnion, iff_false, not_exists, not_and]
  · exact ⟨fun ⟨y, h₁, h₂⟩ ↦ match y with | .inl b => ⟨b, h₁, h₂⟩ | .inr _ => False.elim h₁,
      fun ⟨b, h₁, h₂⟩ ↦ ⟨.inl b, h₁, h₂⟩⟩
  · rintro (b | b) h₁ h₂ <;> [exact h₂; exact h₁]
  · rintro (b | b) h₁ h₂ <;> [exact h₁; exact h₂]
  · exact ⟨fun ⟨y, h₁, h₂⟩ ↦ match y with | .inl _ => False.elim h₁ | .inr b => ⟨b, h₁, h₂⟩,
      fun ⟨b, h₁, h₂⟩ ↦ ⟨.inr b, h₁, h₂⟩⟩

private theorem id_disjUnion_id (X₁ : Type w₁) (X₂ : Type w₂) :
    (SetRel.id : SetRel X₁ X₁).disjUnion (SetRel.id : SetRel X₂ X₂) = SetRel.id := by
  ext ⟨a | a, b | b⟩ <;> simp

/-- Word relations commute with disjoint unions of binary relations:
$(Q_1 \sqcup Q_2)^\beta = Q_1^\beta \sqcup Q_2^\beta$. -/
@[simp, grind =] theorem wordRel_disjUnion {X₁ : Type w₁} {X₂ : Type w₂} (Q₁ : SetRel X₁ X₁)
    (Q₂ : SetRel X₂ X₂) (β : PathWord) :
    (Q₁.disjUnion Q₂).wordRel β = (Q₁.wordRel β).disjUnion (Q₂.wordRel β) := by
  induction β with
  | nil => exact (id_disjUnion_id X₁ X₂).symm
  | cons z β ih =>
    rw [wordRel_cons, letterRel_disjUnion, ih, comp_disjUnion, ← wordRel_cons, ← wordRel_cons]

/-- Every word relation of the universal relation `Set.univ` is contained in `Set.univ`. -/
theorem wordRel_univ_subset {X : Type w} (β : PathWord) :
    wordRel (Set.univ : SetRel X X) β ⊆ Set.univ :=
  Set.subset_univ _

/-- For every nonempty word $\beta \ne \varepsilon$, the word relation of the empty relation is
empty: $\emptyset^\beta = \emptyset$. -/
@[simp] theorem wordRel_empty_of_ne_nil {X : Type w} {β : PathWord} (hβ : β ≠ []) :
    wordRel (∅ : SetRel X X) β = ∅ := by
  cases β with
  | nil => exact False.elim (hβ rfl)
  | cons z γ =>
    cases z <;> simp

end WordRelations

section GpcSatisfactionAndFiniteBasis

/-- Generalized path condition satisfaction: `R.GpcSatisfied α` holds if $R^\beta \subseteq R$
for every word $\beta \in L(\mathcal{G}(\alpha), \mathrm{fwd})$. -/
def GpcSatisfied {W : Type w} (R : SetRel W W) (α : PathWord) : Prop :=
  ∀ β ∈ (PathGrammar.gpc α).lang [.fwd], R.wordRel β ⊆ R

/-- Definitional expansion of `SetRel.GpcSatisfied`. -/
lemma gpcSatisfied_def {W : Type w} (R : SetRel W W) (α : PathWord) :
    R.GpcSatisfied α = ∀ β ∈ (PathGrammar.gpc α).lang [.fwd], R.wordRel β ⊆ R := rfl

/-- Unfolding characterization of `SetRel.GpcSatisfied`. -/
@[simp, grind =] theorem gpcSatisfied_iff {W : Type w} {R : SetRel W W} {α : PathWord} :
    R.GpcSatisfied α ↔ ∀ β ∈ (PathGrammar.gpc α).lang [.fwd], R.wordRel β ⊆ R := Iff.rfl

/-- Typeclass asserting that `(W, R)` is a *$G$-frame* (`R.IsGpcFrame G`), i.e., $R$ satisfies
every generalized path condition $\alpha \in G$. -/
class IsGpcFrame {W : Type w} (R : SetRel W W) (G : Set PathWord) : Prop where
  /-- Every generalized path condition in $G$ holds on $R$. -/
  gpc_satisfied : ∀ α ∈ G, R.GpcSatisfied α

/-- Unfolding characterization of `SetRel.IsGpcFrame`. -/
@[simp, grind =] theorem isGpcFrame_iff {W : Type w} {R : SetRel W W} {G : Set PathWord} :
    R.IsGpcFrame G ↔ ∀ α ∈ G, R.GpcSatisfied α :=
  ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

/-- Propositional equality expansion of `SetRel.IsGpcFrame`. -/
lemma isGpcFrame_def {W : Type w} (R : SetRel W W) (G : Set PathWord) :
    R.IsGpcFrame G = ∀ α ∈ G, R.GpcSatisfied α :=
  propext isGpcFrame_iff

/-- **Finite Basis Theorem (single condition)**: `R.GpcSatisfied α` holds if and only if
$R^\alpha \subseteq R$. -/
theorem gpcSatisfied_iff_wordRel_subset {W : Type w} {R : SetRel W W} {α : PathWord} :
    R.GpcSatisfied α ↔ R.wordRel α ⊆ R := by
  refine ⟨fun h ↦ h α (Relation.ReflTransGen.single
    (PathGrammar.step_of_mem (r := ⟨.fwd, α⟩) (Or.inl rfl))), fun hα β hβ ↦ ?_⟩
  rw [PathGrammar.mem_lang_iff] at hβ
  induction hβ with
  | refl => simp
  | tail _ hstep ih =>
    refine Set.Subset.trans ?_ ih
    obtain ⟨ρ, τ, r, (rfl | rfl), rfl, rfl⟩ := hstep
    · exact wordRel_subst (by simpa using hα)
    · exact wordRel_subst (by simpa using inv_mono hα)

/-- **Finite Basis Theorem (frame class)**: `(W, R)` is a $G$-frame (`R.IsGpcFrame G`) if and
only if $R^\alpha \subseteq R$ for every $\alpha \in G$. -/
theorem isGpcFrame_iff_forall_wordRel_subset {W : Type w} {R : SetRel W W}
    {G : Set PathWord} :
    R.IsGpcFrame G ↔ ∀ α ∈ G, R.wordRel α ⊆ R := by
  simp only [isGpcFrame_iff, gpcSatisfied_iff_wordRel_subset]

/-- Soundness of path-grammar derivations on $G$-frames: if `(W, R)` is a $G$-frame and
$\beta \Rightarrow_{\mathcal{G}(G)}^* \gamma$, then $R^\gamma \subseteq R^\beta$. -/
theorem IsGpcFrame.wordRel_subset_of_derives {W : Type w} {R : SetRel W W}
    {G : Set PathWord} (hR : R.IsGpcFrame G) {β γ : PathWord}
    (h : (PathGrammar.ofGpcSet G).Derives β γ) :
    R.wordRel γ ⊆ R.wordRel β := by
  have hG : ∀ α ∈ G, R.wordRel α ⊆ R := isGpcFrame_iff_forall_wordRel_subset.mp hR
  induction h with
  | refl => exact Set.Subset.rfl
  | tail _ hstep ih =>
    refine Set.Subset.trans ?_ ih
    obtain ⟨ρ, τ, r, hr, rfl, rfl⟩ := hstep
    rw [PathGrammar.mem_ofGpcSet_iff] at hr
    obtain ⟨α, hα, rfl | rfl⟩ := hr
    · exact wordRel_subst (by simpa using hG α hα)
    · exact wordRel_subst (by simpa using inv_mono (hG α hα))

end GpcSatisfactionAndFiniteBasis

section GrammarClosure

/-- Grammar-theoretic frame closure $\mathrm{cl}_S(R) = \bigcup_{\beta \in L(S, \mathrm{fwd})}
R^\beta$ of `R : SetRel W W` under a path grammar `S : PathGrammar`. -/
def gpcClosure {W : Type w} (S : PathGrammar) (R : SetRel W W) : SetRel W W :=
  ⋃ β ∈ S.lang [.fwd], R.wordRel β

/-- Definitional expansion of `SetRel.gpcClosure`. -/
lemma gpcClosure_def {W : Type w} (S : PathGrammar) (R : SetRel W W) :
    gpcClosure S R = ⋃ β ∈ S.lang [.fwd], R.wordRel β := rfl

/-- Membership characterization for `SetRel.gpcClosure`. -/
@[simp, grind =] theorem mem_gpcClosure_iff {W : Type w} {S : PathGrammar} {R : SetRel W W}
    {w v : W} :
    (w, v) ∈ gpcClosure S R ↔ ∃ β ∈ S.lang [.fwd], (w, v) ∈ R.wordRel β := by
  simp [gpcClosure_def]

/-- Extensivity of grammar-theoretic closure: $R \subseteq \mathrm{cl}_S(R)$ for every path
grammar $S$. -/
theorem subset_gpcClosure {W : Type w} (S : PathGrammar) (R : SetRel W W) :
    R ⊆ gpcClosure S R := by
  intro ⟨w, v⟩ hwv
  rw [mem_gpcClosure_iff]
  exact ⟨[.fwd], S.self_mem_lang [.fwd], by simpa using hwv⟩

private theorem wordRel_gpcClosure_subset {W : Type w} {S : PathGrammar} (hS : S.IsSymm)
    (R : SetRel W W) (β : PathWord) :
    (gpcClosure S R).wordRel β ⊆ ⋃ δ ∈ S.lang β, R.wordRel δ := by
  induction β with
  | nil =>
    intro ⟨w, v⟩ hwv
    simp only [Set.mem_iUnion, exists_prop]
    exact ⟨[], S.self_mem_lang [], hwv⟩
  | cons z γ ih =>
    rintro ⟨w, v⟩ ⟨u, hwu, huv⟩
    have huv' := ih huv
    simp only [Set.mem_iUnion, exists_prop] at huv' ⊢
    obtain ⟨δ₂, hδ₂, huv''⟩ := huv'
    have hz : ∃ δ₁ ∈ S.lang [z], (w, u) ∈ R.wordRel δ₁ := by
      cases z with
      | fwd => rw [letterRel_fwd, mem_gpcClosure_iff] at hwu; exact hwu
      | bwd =>
        rw [letterRel_bwd, mem_inv, mem_gpcClosure_iff] at hwu
        obtain ⟨α, hα, huw⟩ := hwu
        exact ⟨PathWord.converse α, hα.converse hS, by rwa [wordRel_converse, mem_inv]⟩
    obtain ⟨δ₁, hδ₁, hwu'⟩ := hz
    refine ⟨δ₁ ++ δ₂, PathGrammar.Derives.append hδ₁ hδ₂, ?_⟩
    rw [wordRel_append]
    exact ⟨u, hwu', huv''⟩

/-- Soundness of grammar-theoretic closure for symmetric supergrammars: if $S$ is symmetric and
$\mathcal{G}(G) \subseteq S$, then $\mathrm{cl}_S(R)$ is a $G$-frame. -/
theorem isGpcFrame_gpcClosure_of_isSymm {W : Type w} {S : PathGrammar} (hS : S.IsSymm)
    {G : Set PathWord} (hGS : PathGrammar.ofGpcSet G ⊆ S) (R : SetRel W W) :
    (gpcClosure S R).IsGpcFrame G := by
  rw [isGpcFrame_iff_forall_wordRel_subset]
  intro α hα ⟨w, v⟩ hwv
  have hwv' := wordRel_gpcClosure_subset hS R α hwv
  simp only [Set.mem_iUnion, exists_prop] at hwv'
  obtain ⟨δ, hδ, hwv''⟩ := hwv'
  have hfwdα : S.Derives [.fwd] α :=
    PathGrammar.Derives.mono hGS (Relation.ReflTransGen.single
      (PathGrammar.step_of_mem (r := ⟨.fwd, α⟩)
        (PathGrammar.mem_ofGpcSet_iff.mpr ⟨α, hα, Or.inl rfl⟩)))
  exact mem_gpcClosure_iff.mpr ⟨δ, hfwdα.trans hδ, hwv''⟩

/-- Grammar-theoretic closure under $\mathcal{G}(G)$ produces a $G$-frame:
`(gpcClosure (PathGrammar.ofGpcSet G) R).IsGpcFrame G`. -/
theorem isGpcFrame_gpcClosure {W : Type w} (G : Set PathWord) (R : SetRel W W) :
    (gpcClosure (PathGrammar.ofGpcSet G) R).IsGpcFrame G :=
  isGpcFrame_gpcClosure_of_isSymm (PathGrammar.isSymm_ofGpcSet G) Set.Subset.rfl R

/-- Idempotence of grammar-theoretic closure for any symmetric path grammar $S$:
$\mathrm{cl}_S(\mathrm{cl}_S(R)) = \mathrm{cl}_S(R)$. -/
theorem gpcClosure_gpcClosure {W : Type w} {S : PathGrammar} (hS : S.IsSymm) (R : SetRel W W) :
    gpcClosure S (gpcClosure S R) = gpcClosure S R := by
  refine Set.Subset.antisymm ?_ (subset_gpcClosure S (gpcClosure S R))
  intro ⟨w, v⟩ hwv
  rw [mem_gpcClosure_iff] at hwv ⊢
  obtain ⟨β, hβ, hwv'⟩ := hwv
  have hwv'' := wordRel_gpcClosure_subset hS R β hwv'
  simp only [Set.mem_iUnion, exists_prop] at hwv''
  obtain ⟨δ, hδ, hwv'''⟩ := hwv''
  exact ⟨δ, hβ.trans hδ, hwv'''⟩

/-- Idempotence of grammar-theoretic closure for any GPC-set grammar $\mathcal{G}(G)$. -/
theorem gpcClosure_ofGpcSet_gpcClosure {W : Type w} (G : Set PathWord) (R : SetRel W W) :
    gpcClosure (PathGrammar.ofGpcSet G) (gpcClosure (PathGrammar.ofGpcSet G) R) =
      gpcClosure (PathGrammar.ofGpcSet G) R :=
  gpcClosure_gpcClosure (PathGrammar.isSymm_ofGpcSet G) R

/-- Minimality of grammar-theoretic closure among $G$-frame supersets: if $R \subseteq T$ and
`(W, T)` is a $G$-frame, then $\mathrm{cl}_{\mathcal{G}(G)}(R) \subseteq T$. -/
theorem gpcClosure_minimal {W : Type w} {G : Set PathWord} {R T : SetRel W W} (hRT : R ⊆ T)
    (hT : T.IsGpcFrame G) :
    gpcClosure (PathGrammar.ofGpcSet G) R ⊆ T := by
  intro ⟨w, v⟩ hwv
  obtain ⟨β, hβ, hwv'⟩ := mem_gpcClosure_iff.mp hwv
  have hsub : T.wordRel β ⊆ T := by simpa using hT.wordRel_subset_of_derives hβ
  exact hsub (wordRel_mono hRT β hwv')

/-- Fixed-point characterization of $G$-frames: $\mathrm{cl}_{\mathcal{G}(G)}(R) = R$ if and
only if `(W, R)` is a $G$-frame. -/
theorem gpcClosure_eq_self_iff {W : Type w} (G : Set PathWord) (R : SetRel W W) :
    gpcClosure (PathGrammar.ofGpcSet G) R = R ↔ R.IsGpcFrame G :=
  ⟨fun h ↦ h ▸ isGpcFrame_gpcClosure G R, fun hR ↦
    Set.Subset.antisymm (gpcClosure_minimal Set.Subset.rfl hR)
      (subset_gpcClosure (PathGrammar.ofGpcSet G) R)⟩

/-- Monotonicity of grammar-theoretic closure in both the grammar and the base relation:
if $S_1 \subseteq S_2$ and $R_1 \subseteq R_2$, then
$\mathrm{cl}_{S_1}(R_1) \subseteq \mathrm{cl}_{S_2}(R_2)$. -/
@[gcongr] theorem gpcClosure_mono {W : Type w} {S₁ S₂ : PathGrammar} (hS : S₁ ⊆ S₂)
    {R₁ R₂ : SetRel W W} (hR : R₁ ⊆ R₂) :
    gpcClosure S₁ R₁ ⊆ gpcClosure S₂ R₂ := by
  intro ⟨w, v⟩ hwv
  obtain ⟨β, hβ, hwv'⟩ := mem_gpcClosure_iff.mp hwv
  exact mem_gpcClosure_iff.mpr ⟨β, PathGrammar.lang_mono hS [.fwd] hβ, wordRel_mono hR β hwv'⟩

end GrammarClosure

section CorrespondencesAndWitnesses

/-- Frame correspondence for the empty word $\varepsilon$: `R.GpcSatisfied []` holds if and
only if $R$ is reflexive (`R.IsRefl`). -/
theorem gpcSatisfied_nil_iff {W : Type w} (R : SetRel W W) :
    R.GpcSatisfied [] ↔ R.IsRefl := by
  rw [gpcSatisfied_iff_wordRel_subset, wordRel_nil, id_subset_iff]

/-- Frame correspondence for $\mathrm{fwd}\,\mathrm{fwd}$: `R.GpcSatisfied [.fwd, .fwd]` holds
if and only if $R$ is transitive (`R.IsTrans`). -/
theorem gpcSatisfied_fwd_fwd_iff {W : Type w} (R : SetRel W W) :
    R.GpcSatisfied [.fwd, .fwd] ↔ R.IsTrans := by
  rw [gpcSatisfied_iff_wordRel_subset]; simp [isTrans_iff_comp_subset_self]

/-- Frame correspondence for $\mathrm{bwd}$: `R.GpcSatisfied [.bwd]` holds if and only if $R$
is symmetric (`R.IsSymm`). -/
theorem gpcSatisfied_bwd_iff {W : Type w} (R : SetRel W W) :
    R.GpcSatisfied [.bwd] ↔ R.IsSymm := by
  rw [gpcSatisfied_iff_wordRel_subset]
  simp only [wordRel_cons, letterRel_bwd, wordRel_nil, comp_id]
  exact ⟨fun h ↦ ⟨fun _ _ hab ↦ h hab⟩, fun h ⟨_, _⟩ hab ↦ h.symm _ _ hab⟩

/-- Frame correspondence for $\mathrm{bwd}\,\mathrm{fwd}$: `R.GpcSatisfied [.bwd, .fwd]` holds
if and only if $R$ is Euclidean (`R.IsEuclidean`). -/
theorem gpcSatisfied_bwd_fwd_iff {W : Type w} (R : SetRel W W) :
    R.GpcSatisfied [.bwd, .fwd] ↔ R.IsEuclidean := by
  rw [gpcSatisfied_iff_wordRel_subset, isEuclidean_iff]
  simp only [wordRel_cons, letterRel_bwd, letterRel_fwd, wordRel_nil, comp_id,
    Set.subset_def, Prod.forall, mem_comp, mem_inv]
  exact ⟨fun h w v u hwv hwu ↦ h v u ⟨w, hwv, hwu⟩, fun h v u ⟨w, hwv, hwu⟩ ↦ h hwv hwu⟩

/-- Non-expressibility of seriality by generalized path conditions across any universe `Type w`:
no set $G$ of generalized path conditions characterizes seriality across all frames in
`Type w`. -/
theorem not_isSerial_iff_isGpcFrame_univ :
    ¬ ∃ G : Set PathWord, ∀ (W : Type w) (R : SetRel W W), R.IsSerial ↔ R.IsGpcFrame G := by
  rintro ⟨G, hG⟩
  by_cases hnil : ([] : PathWord) ∈ G
  · let R : SetRel (ULift.{w} ℤ) (ULift.{w} ℤ) := {p | p.2.down = p.1.down + 1}
    have hser : R.IsSerial := fun z ↦ ⟨⟨z.down + 1⟩, rfl⟩
    have hrefl : R.IsRefl :=
      (gpcSatisfied_nil_iff R).mp (((hG (ULift.{w} ℤ) R).mp hser).gpc_satisfied [] hnil)
    have h00 := hrefl.refl ⟨0⟩
    simp only [R, Set.mem_ofPred_eq] at h00; omega
  · have hgpc : (∅ : SetRel (ULift.{w} ℤ) (ULift.{w} ℤ)).IsGpcFrame G := by
      rw [isGpcFrame_iff_forall_wordRel_subset]
      intro α hα; rw [wordRel_empty_of_ne_nil (fun h ↦ hnil (h ▸ hα))]
    obtain ⟨_, hv⟩ := ((hG (ULift.{w} ℤ) ∅).mpr hgpc) ⟨0⟩
    exact hv

/-- Non-expressibility of seriality by generalized path conditions: no set $G$ of generalized
path conditions characterizes seriality across all frames `(W, R)`. -/
theorem not_isSerial_iff_isGpcFrame :
    ¬ ∃ G : Set PathWord, ∀ (W : Type) (R : SetRel W W), R.IsSerial ↔ R.IsGpcFrame G :=
  not_isSerial_iff_isGpcFrame_univ.{0}

/-- Non-vacuity witness for `SetRel.IsGpcFrame`: on $\mathbb{Z}$, the successor shift relation
is a non-identity relation whose grammar closure under transitivity and symmetry is a nontrivial
GPC-frame. -/
theorem exists_nontrivial_isGpcFrame :
    ∃ (W : Type) (_ : Nontrivial W) (R : SetRel W W) (_ : R.Nonempty) (G : Set PathWord)
      (_ : G.Nonempty), R.IsGpcFrame G := by
  let G : Set PathWord := {[.fwd, .fwd], [.bwd]}
  let R : SetRel ℤ ℤ := gpcClosure (PathGrammar.ofGpcSet G) {p : ℤ × ℤ | p.2 = p.1 + 1}
  exact ⟨ℤ, inferInstance, R, ⟨(0, 1), subset_gpcClosure (PathGrammar.ofGpcSet G) _ rfl⟩,
    G, ⟨[.fwd, .fwd], Or.inl rfl⟩, isGpcFrame_gpcClosure G _⟩

/-- Non-tautology witness for `SetRel.IsGpcFrame` on $\mathbb{Z}$. -/
theorem exists_nontrivial_not_isGpcFrame :
    ∃ (W : Type) (_ : Nontrivial W) (R : SetRel W W) (_ : R.Nonempty) (G : Set PathWord),
      ¬ R.IsGpcFrame G := by
  let R : SetRel ℤ ℤ := {p : ℤ × ℤ | p.2 = p.1 + 1}
  refine ⟨ℤ, inferInstance, R, ⟨(0, 1), rfl⟩, {[.fwd, .fwd]}, fun h ↦ ?_⟩
  have htrans : R.IsTrans := (gpcSatisfied_fwd_fwd_iff R).mp (h.gpc_satisfied [.fwd, .fwd] rfl)
  have h02 := htrans.trans 0 1 2 rfl rfl
  simp only [R, Set.mem_ofPred_eq] at h02; omega

/-- Sharpness witness for symmetry in `SetRel.gpcClosure_gpcClosure`: without `S.IsSymm`,
grammar-theoretic closure can fail to be idempotent. -/
theorem exists_not_gpcClosure_gpcClosure_of_not_isSymm :
    ∃ (W : Type) (_ : Nontrivial W) (S : PathGrammar) (R : SetRel W W),
      ¬ S.IsSymm ∧ gpcClosure S (gpcClosure S R) ≠ gpcClosure S R := by
  let S : PathGrammar := {⟨.fwd, [.bwd, .bwd]⟩}
  let R : SetRel ℕ ℕ := {(0, 1), (1, 2), (2, 3), (3, 4)}
  refine ⟨ℕ, inferInstance, S, R, fun hsymm ↦ ?_, fun heq ↦ ?_⟩
  · have hmem : (⟨.bwd, [.fwd, .fwd]⟩ : PathRule) ∈ S := by
      simpa [S, PathRule.converse] using hsymm ⟨.fwd, [.bwd, .bwd]⟩ rfl
    simp [S] at hmem
  · have hstep0 : S.Derives [.fwd] [.bwd, .bwd] :=
      Relation.ReflTransGen.single (PathGrammar.step_of_mem (r := ⟨.fwd, [.bwd, .bwd]⟩) rfl)
    have h20 : (2, 0) ∈ gpcClosure S R := mem_gpcClosure_iff.mpr ⟨[.bwd, .bwd], hstep0, by simp [R]⟩
    have h42 : (4, 2) ∈ gpcClosure S R := mem_gpcClosure_iff.mpr ⟨[.bwd, .bwd], hstep0, by simp [R]⟩
    have h04 : (0, 4) ∈ gpcClosure S (gpcClosure S R) :=
      mem_gpcClosure_iff.mpr ⟨[.bwd, .bwd], hstep0, ⟨2, h20, ⟨4, h42, rfl⟩⟩⟩
    rw [heq, mem_gpcClosure_iff] at h04
    obtain ⟨β, hβ, hmem⟩ := h04
    rcases Relation.ReflTransGen.cases_head hβ with rfl | ⟨γ, hstep, hrest⟩
    · simp only [wordRel_cons, letterRel_fwd, wordRel_nil, comp_id, R, Set.mem_insert_iff,
        Set.mem_singleton_iff, Prod.mk.injEq] at hmem; omega
    · obtain ⟨ρ, τ, r, hr, h1, rfl⟩ := hstep
      simp only [S, Set.mem_singleton_iff] at hr; subst hr
      have hlen := congrArg List.length h1
      simp only [List.length_append, List.length_singleton] at hlen
      have hρ : ρ = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hτ : τ = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hρ hτ; simp only [List.nil_append, List.append_nil] at hrest
      rcases Relation.ReflTransGen.cases_head hrest with rfl | ⟨δ, hstep2, _⟩
      · obtain ⟨b, hb1, hb2⟩ := hmem
        simp only [wordRel_cons, letterRel_bwd, wordRel_nil, comp_id, mem_inv, R,
          Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hb1 hb2; omega
      · obtain ⟨ρ₂, τ₂, r₂, hr₂, h2, _⟩ := hstep2
        simp only [S, Set.mem_singleton_iff] at hr₂; subst hr₂
        have hmem2 : PathLetter.fwd ∈ ([.bwd, .bwd] : PathWord) := by rw [h2]; simp
        simp at hmem2

end CorrespondencesAndWitnesses

end SetRel
