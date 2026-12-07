module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Benzmueller, Daniel Kirchner,
   "Monadic Second-Order Logic in HOL: Deep and Shallow with Automated Faithfulness (Extended
   Preprint)", arXiv:2609.07345 (v3), https://arxiv.org/abs/2609.07345. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Basic
public import Mathlib.Logic.Function.Basic

/-!
# Preliminaries for Monadic Second-Order Logic in HOL

This module formalizes the shared semantic and syntactic preliminaries for the deep,
maximal-shallow, and minimal-shallow embeddings of monadic second-order logic (MSO) in
classical higher-order logic, following `arXiv:2609.07345v3` (`MSOinHOL_preliminaries.thy`).

## Main declarations

- `Papers.arxiv_2609_07345.RelSym`: binary relation symbol indices (`ℕ`).
- `Papers.arxiv_2609_07345.FoVar`: first-order (individual) variable indices (`ℕ`).
- `Papers.arxiv_2609_07345.SoVar`: second-order (monadic predicate) variable indices (`ℕ`).
- `Papers.arxiv_2609_07345.Rel`: binary relations over an individual domain `D`.
- `Papers.arxiv_2609_07345.Interp`: interpretations mapping relation symbols to binary relations.
- `Papers.arxiv_2609_07345.FoAssign`: first-order variable assignments `FoVar → D`.
- `Papers.arxiv_2609_07345.SoAssign`: second-order variable assignments `SoVar → (D → Prop)`.
- `Papers.arxiv_2609_07345.FoDom`: first-order domain restriction predicates `D → Prop`.
- `Papers.arxiv_2609_07345.SoDom`: second-order admissible-predicate families
  `(D → Prop) → Prop`.
- `Papers.arxiv_2609_07345.foUpdate`, `Papers.arxiv_2609_07345.soUpdate`: first- and
  second-order variable-assignment update operations `g[x ← d]` and `G⟨X ← S⟩` with companion
  lemmas `foUpdate_of_ne` (`L1`), `foUpdate_comm` (`L2`), `foUpdate_same` (`L3`),
  `foUpdate_idem` (`L4`), and `soUpdate_of_ne` (`M1`), `soUpdate_comm` (`M2`),
  `soUpdate_same` (`M3`), `soUpdate_idem` (`M4`).
- `Papers.arxiv_2609_07345.BAll`, `Papers.arxiv_2609_07345.BEx`,
  `Papers.arxiv_2609_07345.Bimp`: bounded quantifiers and backward implication.
- `Papers.arxiv_2609_07345.Subpred`, `Papers.arxiv_2609_07345.UnionPred`,
  `Papers.arxiv_2609_07345.RangePred`, `Papers.arxiv_2609_07345.UnivPred`,
  `Papers.arxiv_2609_07345.IntoPred`, `Papers.arxiv_2609_07345.OntoPred`,
  `Papers.arxiv_2609_07345.onto_univPred`: polymorphic set-as-predicate operations shared across
  both sorts.

## Source correspondence

- `sec:mso` (`MSOinHOL_paper.tex:247-293`): MSO models, first- and second-order assignments,
  and assignment updates.
- `sec:prelim` (`MSOinHOL_paper.tex:301-320`), `fig:MSOinHOL_preliminaries.thy`
  (`MSOinHOL_paper.tex:1025-1029`): shared types, assignment update operators with companion
  lemmata `L1`--`L4` and `M1`--`M4`, bounded quantifiers, polymorphic set-as-predicate operations,
  and `onto_Univ`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_07345

universe u v

/-- Binary relation symbol namespace $R := \mathbb{N}$. -/
abbrev RelSym : Type := ℕ

/-- First-order (individual) variable namespace $V := \mathbb{N}$. -/
abbrev FoVar : Type := ℕ

/-- Monadic second-order variable namespace $V_2 := \mathbb{N}$. -/
abbrev SoVar : Type := ℕ

/-- Binary relations $\mathcal{R} := D \Rightarrow D \Rightarrow \mathit{bool}$ over an individual
domain $D$. -/
abbrev Rel (D : Type u) : Type u := D → D → Prop

/-- Interpretations $\mathcal{I} := R \Rightarrow \mathcal{R}$ assigning a binary relation over $D$
to each relation symbol. -/
abbrev Interp (D : Type u) : Type u := RelSym → D → D → Prop

/-- First-order variable assignments $\mathcal{E} := V \Rightarrow D$. -/
abbrev FoAssign (D : Type u) : Type u := FoVar → D

/-- Monadic second-order variable assignments
$\mathcal{G} := V_2 \Rightarrow (D \Rightarrow \mathit{bool})$. -/
abbrev SoAssign (D : Type u) : Type u := SoVar → (D → Prop)

/-- First-order domain restriction predicates $\mathcal{D} := D \Rightarrow \mathit{bool}$. -/
abbrev FoDom (D : Type u) : Type u := D → Prop

/-- Second-order domain restriction predicates
$\mathcal{P} := (D \Rightarrow \mathit{bool}) \Rightarrow \mathit{bool}$ representing admissible
families of monadic predicates. -/
abbrev SoDom (D : Type u) : Type u := (D → Prop) → Prop

section AssignmentUpdates

variable {D : Type u}

/-- First-order assignment update `EnvMod` $g[x \leftarrow d]$, mapping variable $x$ to $d$ and
leaving all other variables unchanged. -/
def foUpdate (g : FoAssign D) (x : FoVar) (d : D) : FoAssign D :=
  fun y ↦ if y = x then d else g y

theorem foUpdate_def (g : FoAssign D) (x : FoVar) (d : D) :
    foUpdate g x d = fun y ↦ if y = x then d else g y := rfl

theorem foUpdate_apply (g : FoAssign D) (x : FoVar) (d : D) (y : FoVar) :
    foUpdate g x d y = if y = x then d else g y := rfl

/-- Companion lemma `L1` (`MSOinHOL_preliminaries.thy`): evaluating $g[y \leftarrow d]$ at
$x \neq y$ returns $g(x)$. -/
@[simp, grind =]
theorem foUpdate_of_ne (g : FoAssign D) {x y : FoVar} (d : D) (h : y ≠ x) :
    foUpdate g x d y = g y := by
  simp [foUpdate, h]

/-- Companion lemma `L2` (`MSOinHOL_preliminaries.thy`): updating two distinct first-order
variables commutes. -/
theorem foUpdate_comm (g : FoAssign D) {x y : FoVar} (d₁ d₂ : D) (h : x ≠ y) :
    foUpdate (foUpdate g x d₁) y d₂ = foUpdate (foUpdate g y d₂) x d₁ := by
  funext z
  by_cases hzx : z = x <;> by_cases hzy : z = y <;> subst_vars <;> simp_all [foUpdate]

/-- Companion lemma `L3` (`MSOinHOL_preliminaries.thy`): evaluating $g[a \leftarrow d]$ at $a$
returns $d$. -/
@[simp, grind =]
theorem foUpdate_same (g : FoAssign D) (x : FoVar) (d : D) :
    foUpdate g x d x = d := by
  simp [foUpdate]

/-- Companion lemma `L4` (`MSOinHOL_preliminaries.thy`): updating the same first-order variable
twice overwrites the earlier value. -/
@[simp, grind =]
theorem foUpdate_idem (g : FoAssign D) (x : FoVar) (d₁ d₂ : D) :
    foUpdate (foUpdate g x d₁) x d₂ = foUpdate g x d₂ := by
  funext y
  by_cases h : y = x <;> simp [foUpdate, h]

/-- Updating a first-order assignment at $x$ with its current value $g(x)$ is the identity. -/
@[simp, grind =]
theorem foUpdate_self (g : FoAssign D) (x : FoVar) :
    foUpdate g x (g x) = g := by
  funext y
  by_cases h : y = x <;> simp [foUpdate, h]

/-- Second-order assignment update `SetMod` $G\langle X \leftarrow S \rangle$, mapping monadic
predicate variable $X$ to $S$ and leaving all other second-order variables unchanged. -/
def soUpdate (G : SoAssign D) (X : SoVar) (S : D → Prop) : SoAssign D :=
  fun Y ↦ if Y = X then S else G Y

theorem soUpdate_def (G : SoAssign D) (X : SoVar) (S : D → Prop) :
    soUpdate G X S = fun Y ↦ if Y = X then S else G Y := rfl

theorem soUpdate_apply (G : SoAssign D) (X : SoVar) (S : D → Prop) (Y : SoVar) :
    soUpdate G X S Y = if Y = X then S else G Y := rfl

/-- Companion lemma `M1` (`MSOinHOL_preliminaries.thy`): evaluating $G\langle Y \leftarrow S
\rangle$ at $X \neq Y$ returns $G(X)$. -/
@[simp, grind =]
theorem soUpdate_of_ne (G : SoAssign D) {X Y : SoVar} (S : D → Prop) (h : Y ≠ X) :
    soUpdate G X S Y = G Y := by
  simp [soUpdate, h]

/-- Companion lemma `M2` (`MSOinHOL_preliminaries.thy`): updating two distinct second-order
variables commutes. -/
theorem soUpdate_comm (G : SoAssign D) {X Y : SoVar} (S₁ S₂ : D → Prop) (h : X ≠ Y) :
    soUpdate (soUpdate G X S₁) Y S₂ = soUpdate (soUpdate G Y S₂) X S₁ := by
  funext Z
  by_cases hZX : Z = X <;> by_cases hZY : Z = Y <;> subst_vars <;> simp_all [soUpdate]

/-- Companion lemma `M3` (`MSOinHOL_preliminaries.thy`): evaluating $G\langle A \leftarrow S
\rangle$ at $A$ returns $S$. -/
@[simp, grind =]
theorem soUpdate_same (G : SoAssign D) (X : SoVar) (S : D → Prop) :
    soUpdate G X S X = S := by
  simp [soUpdate]

/-- Companion lemma `M4` (`MSOinHOL_preliminaries.thy`): updating the same second-order variable
twice overwrites the earlier predicate. -/
@[simp, grind =]
theorem soUpdate_idem (G : SoAssign D) (X : SoVar) (S₁ S₂ : D → Prop) :
    soUpdate (soUpdate G X S₁) X S₂ = soUpdate G X S₂ := by
  funext Y
  by_cases h : Y = X <;> simp [soUpdate, h]

/-- Updating a second-order assignment at $X$ with its current value $G(X)$ is the identity. -/
@[simp, grind =]
theorem soUpdate_self (G : SoAssign D) (X : SoVar) :
    soUpdate G X (G X) = G := by
  funext Y
  by_cases h : Y = X <;> simp [soUpdate, h]

end AssignmentUpdates

section BoundedQuantifiers

variable {α : Type u}

/-- Bounded universal quantifier `BAll` ($\forall x : D.\,\varphi(x)$). -/
def BAll (P : α → Prop) (φ : α → Prop) : Prop :=
  ∀ x, P x → φ x

@[simp, grind =]
theorem bAll_iff {P φ : α → Prop} :
    BAll P φ ↔ ∀ x, P x → φ x := Iff.rfl

/-- Bounded existential quantifier `BEx` ($\exists x : D.\,\varphi(x)$). -/
def BEx (P : α → Prop) (φ : α → Prop) : Prop :=
  ∃ x, P x ∧ φ x

@[simp, grind =]
theorem bEx_iff {P φ : α → Prop} :
    BEx P φ ↔ ∃ x, P x ∧ φ x := Iff.rfl

/-- Backward implication `Bimp`
($\varphi \longleftarrow \psi \equiv \psi \longrightarrow \varphi$). -/
def Bimp (φ ψ : Prop) : Prop :=
  ψ → φ

@[simp, grind =]
theorem bimp_iff {φ ψ : Prop} :
    Bimp φ ψ ↔ (ψ → φ) := Iff.rfl

end BoundedQuantifiers

section PredicateOperations

variable {α : Type u} {ι : Type v}

/-- Predicate inclusion $P \sqsubseteq Q$: every element satisfying $P$ also satisfies $Q$. -/
def Subpred (P Q : α → Prop) : Prop :=
  ∀ x, P x → Q x

theorem subpred_def (P Q : α → Prop) :
    Subpred P Q = (∀ x, P x → Q x) := rfl

@[simp, grind =]
theorem subpred_iff {P Q : α → Prop} :
    Subpred P Q ↔ ∀ x, P x → Q x := Iff.rfl

theorem subpred_refl (P : α → Prop) : Subpred P P :=
  fun _ h ↦ h

theorem subpred_trans {P Q R : α → Prop} (hPQ : Subpred P Q) (hQR : Subpred Q R) :
    Subpred P R :=
  fun x hx ↦ hQR x (hPQ x hx)

theorem subpred_antisymm {P Q : α → Prop} (hPQ : Subpred P Q) (hQP : Subpred Q P) :
    P = Q := by
  funext x
  exact propext ⟨hPQ x, hQP x⟩

/-- Predicate union $P \sqcup Q$: holds of $x$ iff $P(x)$ or $Q(x)$ holds. -/
def UnionPred (P Q : α → Prop) : α → Prop :=
  fun x ↦ P x ∨ Q x

theorem unionPred_def (P Q : α → Prop) :
    UnionPred P Q = fun x ↦ P x ∨ Q x := rfl

@[simp, grind =]
theorem unionPred_apply (P Q : α → Prop) (x : α) :
    UnionPred P Q x ↔ P x ∨ Q x := Iff.rfl

theorem subpred_unionPred_left (P Q : α → Prop) :
    Subpred P (UnionPred P Q) :=
  fun _ h ↦ Or.inl h

theorem subpred_unionPred_right (P Q : α → Prop) :
    Subpred Q (UnionPred P Q) :=
  fun _ h ↦ Or.inr h

/-- Range predicate $\mathrm{Range}(f)$ of a map $f : \iota \to \alpha$. -/
def RangePred (f : ι → α) : α → Prop :=
  fun x ↦ ∃ i, f i = x

theorem rangePred_def (f : ι → α) :
    RangePred f = fun x ↦ ∃ i, f i = x := rfl

@[simp, grind =]
theorem rangePred_apply (f : ι → α) (x : α) :
    RangePred f x ↔ ∃ i, f i = x := Iff.rfl

theorem rangePred_self (f : ι → α) (i : ι) :
    RangePred f (f i) :=
  ⟨i, rfl⟩

/-- The universal domain predicate $\mathrm{Univ}$ holding of every element of $\alpha$. -/
def UnivPred : α → Prop :=
  fun _ ↦ True

theorem univPred_def :
    (UnivPred : α → Prop) = fun _ ↦ True := rfl

@[simp, grind =]
theorem univPred_apply (x : α) :
    UnivPred x ↔ True := Iff.rfl

theorem subpred_univPred (P : α → Prop) :
    Subpred P UnivPred :=
  fun _ _ ↦ trivial

/-- Domain-respecting assignment predicate `f into P`: every value in the range of $f$ satisfies
$P$. -/
def IntoPred (f : ι → α) (P : α → Prop) : Prop :=
  ∀ i, P (f i)

theorem intoPred_def (f : ι → α) (P : α → Prop) :
    IntoPred f P = (∀ i, P (f i)) := rfl

@[simp, grind =]
theorem intoPred_iff {f : ι → α} {P : α → Prop} :
    IntoPred f P ↔ ∀ i, P (f i) := Iff.rfl

/-- `IntoPred f P` is equivalent to $\mathrm{Range}(f) \sqsubseteq P$. -/
theorem intoPred_iff_subpred_rangePred {f : ι → α} {P : α → Prop} :
    IntoPred f P ↔ Subpred (RangePred f) P := by
  constructor
  · rintro hf _ ⟨i, rfl⟩
    exact hf i
  · intro h i
    exact h (f i) ⟨i, rfl⟩

theorem intoPred_rangePred (f : ι → α) :
    IntoPred f (RangePred f) :=
  fun i ↦ ⟨i, rfl⟩

theorem intoPred_univPred (f : ι → α) :
    IntoPred f UnivPred :=
  fun _ ↦ trivial

theorem intoPred_mono {f : ι → α} {P Q : α → Prop} (hf : IntoPred f P) (hPQ : Subpred P Q) :
    IntoPred f Q :=
  fun i ↦ hPQ (f i) (hf i)

/-- Surjectivity onto a domain predicate `f onto P`: $P$ coincides with $\mathrm{Range}(f)$. -/
def OntoPred (f : ι → α) (P : α → Prop) : Prop :=
  P = RangePred f

theorem ontoPred_def (f : ι → α) (P : α → Prop) :
    OntoPred f P = (P = RangePred f) := rfl

theorem ontoPred_iff {f : ι → α} {P : α → Prop} :
    OntoPred f P ↔ ∀ x, P x ↔ ∃ i, f i = x := by
  constructor
  · rintro rfl x
    rfl
  · intro h
    funext x
    exact propext (h x)

theorem ontoPred_iff_rangePred_eq {f : ι → α} {P : α → Prop} :
    OntoPred f P ↔ RangePred f = P :=
  eq_comm

theorem ontoPred_rangePred (f : ι → α) :
    OntoPred f (RangePred f) :=
  rfl

theorem OntoPred.intoPred {f : ι → α} {P : α → Prop} (h : OntoPred f P) :
    IntoPred f P := by
  rw [h]
  exact intoPred_rangePred f

/-- Lemma `onto_Univ` (`MSOinHOL_preliminaries.thy`): surjectivity onto the universal predicate
`UnivPred` coincides with `Function.Surjective`. -/
theorem onto_univPred (f : ι → α) :
    Function.Surjective f ↔ OntoPred f UnivPred := by
  rw [ontoPred_iff]
  simp [Function.Surjective]

end PredicateOperations

section UpdateIntoPred

variable {D : Type u}

/-- Updating a domain-respecting first-order assignment with a domain element preserves
`IntoPred`. -/
theorem IntoPred.foUpdate {g : FoAssign D} {domD : FoDom D} (hg : IntoPred g domD)
    (x : FoVar) {d : D} (hd : domD d) :
    IntoPred (foUpdate g x d) domD := by
  intro y
  by_cases h : y = x
  · subst h
    simpa using hd
  · simpa [h] using hg y

/-- Updating a domain-respecting second-order assignment with an admissible predicate preserves
`IntoPred`. -/
theorem IntoPred.soUpdate {G : SoAssign D} {domE : SoDom D} (hG : IntoPred G domE)
    (X : SoVar) {S : D → Prop} (hS : domE S) :
    IntoPred (soUpdate G X S) domE := by
  intro Y
  by_cases h : Y = X
  · subst h
    simpa using hS
  · simpa [h] using hG Y

end UpdateIntoPred

end Papers.arxiv_2609_07345
end
