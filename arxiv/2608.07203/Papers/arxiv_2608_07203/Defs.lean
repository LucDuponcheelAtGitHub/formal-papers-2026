module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Sansoni, Ranald Clouston,
   "Embedding Modal Logics into Logics of Bunched Implications", arXiv:2608.07203 (v1),
   https://arxiv.org/abs/2608.07203. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.Modal.Defs
public import PaperLib.Logic.Modal.Correspondence
public import Papers.arxiv_2608_07203.ClassicalCPC

/-!
# Syntax, Hilbert Systems, Relational Semantics, and Translations for BBI and S4

This module formalizes Section 2 and Definitions 3.1 and 3.6 of Daniele Sansoni and Ranald Clouston,
"Embedding Modal Logics into Logics of Bunched Implications" (`arXiv:2608.07203v1`), reusing
`ModalFormula` and relational Kripke semantics from `PaperLib.Logic.Modal.Defs` and
`PaperLib.Logic.Modal.Correspondence`, together with the finite classical propositional Hilbert
calculus from `Papers.arxiv_2608_07203.ClassicalCPC`.

## Main declarations

- `BBIFormula`, `BBIFormula.imp`, `BBIFormula.iff`, `BBIFormula.septraction`: formulas of Boolean
  bunched implications with multiplicative connectives `unitI`, `sepConj`, and `magicWand`.
- `ResourceFrame`, `BBIFormula.Forces`, `BBIFormula.ValidInModel`, `BBIFormula.ValidOnFrame`,
  `ResourceFrame.inducedS4Rel`: relational resource frames `(M, ▷, e)`, forcing semantics, and the
  induced S4 preorder frame $\mathcal{U}(\mathcal{F})$.
- `ModalDerives`, `S4Derives`, `BBIExtDerives`, `BBIDerives`: Hilbert calculi for S4, BBI, and
  arbitrary axiomatic extensions thereof.
- `toBBI`, `toModal`: the embedding translation $t(-)$ from modal formulas to BBI formulas and the
  reverse translation $[-]'$ from BBI formulas to modal formulas.

## Source correspondence

- `main_archive_version.tex` (Section 2, Defs. 2.1–2.6, L154–294)
- `main_archive_version.tex` (Section 3, Defs. 3.1 and 3.6, L305–313, L351–362)

## Formalization Notes

None in the core definitions; typographical and deductive issues in later theorems and
assumption calculi are recorded in `ErrataCounterexamples.lean` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2608_07203

universe u w

section BBISyntaxAndSemantics

/-- Formulas of Boolean bunched implications (BBI) over propositional variable type `K`. -/
inductive BBIFormula (K : Type u) : Type u
  /-- Propositional variable $p_k$. -/
  | var (k : K) : BBIFormula K
  /-- Additive truth $\top$. -/
  | top : BBIFormula K
  /-- Additive falsum $\bot$. -/
  | bot : BBIFormula K
  /-- Additive conjunction $\varphi \land \psi$. -/
  | and (φ ψ : BBIFormula K) : BBIFormula K
  /-- Additive disjunction $\varphi \lor \psi$. -/
  | or (φ ψ : BBIFormula K) : BBIFormula K
  /-- Classical negation $\neg \varphi$. -/
  | neg (φ : BBIFormula K) : BBIFormula K
  /-- Multiplicative unit $I$. -/
  | unitI : BBIFormula K
  /-- Separating conjunction $\varphi * \psi$. -/
  | sepConj (φ ψ : BBIFormula K) : BBIFormula K
  /-- Magic wand $\varphi \mathrel{-\mkern-6mu*} \psi$. -/
  | magicWand (φ ψ : BBIFormula K) : BBIFormula K

namespace BBIFormula

/-- Default BBI formula $\top$. -/
@[nolint defsWithUnderscore]
instance instInhabited (K : Type u) : Inhabited (BBIFormula K) := ⟨.top⟩

/-- `BBIFormula K` is nontrivial (`⊤ ≠ ⊥`). -/
instance instNontrivial (K : Type u) : Nontrivial (BBIFormula K) :=
  ⟨⟨.top, .bot, by rintro ⟨⟩⟩⟩

variable {K : Type u}

/-- Derived material implication $\varphi \to \psi := \neg\varphi \lor \psi$. -/
@[expose, nolint defsWithUnderscore]
def imp (φ ψ : BBIFormula K) : BBIFormula K := φ.neg.or ψ

/-- Definitional expansion of `BBIFormula.imp`. -/
lemma imp_def (φ ψ : BBIFormula K) : φ.imp ψ = φ.neg.or ψ := rfl

/-- Derived biconditional
$\varphi \leftrightarrow \psi := (\varphi \to \psi) \land (\psi \to \varphi)$. -/
@[expose, nolint defsWithUnderscore]
def iff (φ ψ : BBIFormula K) : BBIFormula K := (φ.imp ψ).and (ψ.imp φ)

/-- Definitional expansion of `BBIFormula.iff`. -/
lemma iff_def (φ ψ : BBIFormula K) : φ.iff ψ = (φ.imp ψ).and (ψ.imp φ) := rfl

/-- Septraction
$\varphi \mathrel{-\!\!\circledast} \psi := \neg(\varphi \mathrel{-\mkern-6mu*} \neg\psi)$. -/
@[expose, nolint defsWithUnderscore]
def septraction (φ ψ : BBIFormula K) : BBIFormula K := (φ.magicWand ψ.neg).neg

/-- Definitional expansion of `BBIFormula.septraction`. -/
lemma septraction_def (φ ψ : BBIFormula K) :
    φ.septraction ψ = (φ.magicWand ψ.neg).neg := rfl

/-- Finite additive conjunction of a list of BBI formulas, defaulting to $\top$ on `[]`. -/
@[expose, nolint defsWithUnderscore]
def conjList : List (BBIFormula K) → BBIFormula K
  | [] => .top
  | φ :: tl => .and φ (conjList tl)

/-- Definitional expansion of `BBIFormula.conjList`. -/
lemma conjList_def (l : List (BBIFormula K)) :
    conjList l = match l with | [] => .top | φ :: tl => .and φ (conjList tl) := by
  cases l <;> rfl

/-- Empty list conjunction equals $\top$. -/
@[simp] lemma conjList_nil : conjList ([] : List (BBIFormula K)) = .top := rfl

/-- Cons clause for `BBIFormula.conjList`. -/
@[simp] lemma conjList_cons (φ : BBIFormula K) (l : List (BBIFormula K)) :
    conjList (φ :: l) = .and φ (conjList l) := rfl

end BBIFormula

/-- Biconditional for `ModalFormula K` defined as $(\varphi \to \psi) \land (\psi \to \varphi)$. -/
@[expose, nolint defsWithUnderscore]
def modalIff {K : Type u} (φ ψ : ModalFormula K) : ModalFormula K :=
  (φ.imp ψ).and (ψ.imp φ)

/-- Definitional expansion of `modalIff`. -/
lemma modalIff_def {K : Type u} (φ ψ : ModalFormula K) :
    modalIff φ ψ = (φ.imp ψ).and (ψ.imp φ) := rfl

/-- Satisfaction characterization of `modalIff`. -/
@[simp] theorem satisfies_modalIff {K : Type u} {W : Type w} {R : SetRel W W} {V : K → Set W}
    {w : W} {φ ψ : ModalFormula K} :
    (modalIff φ ψ).Satisfies R V w ↔ (φ.Satisfies R V w ↔ ψ.Satisfies R V w) := by
  simp only [modalIff_def, ModalFormula.satisfies_and, ModalFormula.satisfies_imp]
  exact iff_iff_implies_and_implies.symm

/-- A relational resource frame $(M, \triangleright, e)$ based on a partial non-deterministic
monoid. -/
@[ext] structure ResourceFrame (M : Type w) where
  /-- Distinguished unit resource $e \in M$. -/
  e : M
  /-- Set-valued ternary composition relation $r_3 \in \mathrm{relSet}(r_1, r_2)$. -/
  relSet : M → M → Set M
  /-- Identity: $e, r_1 \triangleright r_2 \iff r_1 = r_2$. -/
  identity_mem : ∀ r₁ r₂ : M, r₂ ∈ relSet e r₁ ↔ r₁ = r₂
  /-- Commutativity: $r_1, r_2 \triangleright r_3 \iff r_2, r_1 \triangleright r_3$. -/
  commutativity_mem : ∀ r₁ r₂ r₃ : M, r₃ ∈ relSet r₁ r₂ ↔ r₃ ∈ relSet r₂ r₁
  /-- Associativity: if $\exists r', r_2, r_3 \triangleright r' \land r_1, r' \triangleright r_4$,
  then $\exists r'', r_1, r_2 \triangleright r'' \land r'', r_3 \triangleright r_4$. -/
  associativity_mem :
    ∀ r₁ r₂ r₃ r₄ : M,
      (∃ r' : M, r' ∈ relSet r₂ r₃ ∧ r₄ ∈ relSet r₁ r') →
      (∃ r'' : M, r'' ∈ relSet r₁ r₂ ∧ r₄ ∈ relSet r'' r₃)

namespace ResourceFrame

attribute [nolint defsWithUnderscore] ResourceFrame.e ResourceFrame.relSet

/-- Ternary composition relation $r_1, r_2 \triangleright r_3$. -/
@[expose, nolint defsWithUnderscore]
def rel {M : Type w} (F : ResourceFrame M) (r₁ r₂ r₃ : M) : Prop :=
  r₃ ∈ F.relSet r₁ r₂

/-- Definitional expansion of `ResourceFrame.rel`. -/
lemma rel_def {M : Type w} (F : ResourceFrame M) (r₁ r₂ r₃ : M) :
    F.rel r₁ r₂ r₃ = (r₃ ∈ F.relSet r₁ r₂) := rfl

/-- Identity: $e, r_1 \triangleright r_2 \iff r_1 = r_2$. -/
theorem identity {M : Type w} (F : ResourceFrame M) (r₁ r₂ : M) :
    F.rel F.e r₁ r₂ ↔ r₁ = r₂ :=
  F.identity_mem r₁ r₂

/-- Commutativity: $r_1, r_2 \triangleright r_3 \iff r_2, r_1 \triangleright r_3$. -/
theorem commutativity {M : Type w} (F : ResourceFrame M) (r₁ r₂ r₃ : M) :
    F.rel r₁ r₂ r₃ ↔ F.rel r₂ r₁ r₃ :=
  F.commutativity_mem r₁ r₂ r₃

/-- Associativity: if $\exists r', r_2, r_3 \triangleright r' \land r_1, r' \triangleright r_4$,
then $\exists r'', r_1, r_2 \triangleright r'' \land r'', r_3 \triangleright r_4$. -/
theorem associativity {M : Type w} (F : ResourceFrame M) (r₁ r₂ r₃ r₄ : M) :
    (∃ r' : M, F.rel r₂ r₃ r' ∧ F.rel r₁ r' r₄) →
    (∃ r'' : M, F.rel r₁ r₂ r'' ∧ F.rel r'' r₃ r₄) :=
  F.associativity_mem r₁ r₂ r₃ r₄

/-- Right-identity law $r_1, e \triangleright r_2 \iff r_1 = r_2$ derived from commutativity and
left-identity. -/
theorem identity_right {M : Type w} (F : ResourceFrame M) (r₁ r₂ : M) :
    F.rel r₁ F.e r₂ ↔ r₁ = r₂ := by
  rw [F.commutativity, F.identity]

/-- The induced S4 accessibility relation
$r_1 \preceq r_2 \iff \exists r', r', r_1 \triangleright r_2$
on a relational resource frame $\mathcal{F}$. -/
@[expose, nolint defsWithUnderscore]
def inducedS4Rel {M : Type w} (F : ResourceFrame M) : SetRel M M :=
  {p : M × M | ∃ r' : M, F.rel r' p.1 p.2}

/-- Definitional expansion of `ResourceFrame.inducedS4Rel`. -/
lemma inducedS4Rel_def {M : Type w} (F : ResourceFrame M) :
    F.inducedS4Rel = {p : M × M | ∃ r' : M, F.rel r' p.1 p.2} := rfl

/-- Membership characterization for `ResourceFrame.inducedS4Rel`. -/
@[simp] theorem mem_inducedS4Rel_iff {M : Type w} (F : ResourceFrame M) (r₁ r₂ : M) :
    (r₁, r₂) ∈ F.inducedS4Rel ↔ ∃ r' : M, F.rel r' r₁ r₂ :=
  @Iff.rfl ((r₁, r₂) ∈ F.inducedS4Rel)

/-- The induced S4 relation $\mathcal{U}(\mathcal{F})$ is reflexive via `F.e`. -/
instance instIsReflInducedS4Rel {M : Type w} (F : ResourceFrame M) :
    F.inducedS4Rel.IsRefl where
  refl r := ⟨F.e, (F.identity r r).mpr rfl⟩

/-- The induced S4 relation $\mathcal{U}(\mathcal{F})$ is transitive by associativity of
`F.rel`. -/
instance instIsTransInducedS4Rel {M : Type w} (F : ResourceFrame M) :
    F.inducedS4Rel.IsTrans where
  trans r₁ r₂ r₃ h₁₂ h₂₃ := by
    obtain ⟨a, ha⟩ := h₁₂
    obtain ⟨b, hb⟩ := h₂₃
    obtain ⟨r'', _, hc⟩ := F.associativity b a r₁ r₃ ⟨r₂, ha, hb⟩
    exact ⟨r'', hc⟩

end ResourceFrame

namespace BBIFormula

variable {K : Type u} {M : Type w}

/-- Forcing relation $r \Vdash \varphi$ in a relational resource model $(F, v)$. -/
@[expose, nolint defsWithUnderscore]
def Forces (F : ResourceFrame M) (v : K → Set M) : M → BBIFormula K → Prop
  | r, .var k => r ∈ v k
  | _, .top => True
  | _, .bot => False
  | r, .and φ ψ => φ.Forces F v r ∧ ψ.Forces F v r
  | r, .or φ ψ => φ.Forces F v r ∨ ψ.Forces F v r
  | r, .neg φ => ¬ φ.Forces F v r
  | r, .unitI => r = F.e
  | r, .sepConj φ ψ => ∃ r₁ r₂ : M, F.rel r₁ r₂ r ∧ φ.Forces F v r₁ ∧ ψ.Forces F v r₂
  | r, .magicWand φ ψ => ∀ r₁ r₂ : M, F.rel r r₁ r₂ → φ.Forces F v r₁ → ψ.Forces F v r₂

/-- Definitional expansion of `BBIFormula.Forces`. -/
lemma forces_def (F : ResourceFrame M) (v : K → Set M) (r : M) (φ : BBIFormula K) :
    φ.Forces F v r = match φ with
      | .var k => r ∈ v k
      | .top => True
      | .bot => False
      | .and ψ χ => ψ.Forces F v r ∧ χ.Forces F v r
      | .or ψ χ => ψ.Forces F v r ∨ χ.Forces F v r
      | .neg ψ => ¬ ψ.Forces F v r
      | .unitI => r = F.e
      | .sepConj ψ χ => ∃ r₁ r₂ : M, F.rel r₁ r₂ r ∧ ψ.Forces F v r₁ ∧ χ.Forces F v r₂
      | .magicWand ψ χ =>
          ∀ r₁ r₂ : M, F.rel r r₁ r₂ → ψ.Forces F v r₁ → χ.Forces F v r₂ := by
  cases φ <;> rfl

/-- Forcing clause for propositional atoms. -/
@[simp] lemma forces_var (F : ResourceFrame M) (v : K → Set M) (r : M) (k : K) :
    (var k).Forces F v r ↔ r ∈ v k :=
  @Iff.rfl ((var k).Forces F v r)

/-- Forcing clause for $\top$. -/
@[simp] lemma forces_top (F : ResourceFrame M) (v : K → Set M) (r : M) :
    (top : BBIFormula K).Forces F v r :=
  (trivial : (top : BBIFormula K).Forces F v r)

/-- Forcing clause for $\bot$. -/
@[simp] lemma forces_bot (F : ResourceFrame M) (v : K → Set M) (r : M) :
    ¬ (bot : BBIFormula K).Forces F v r :=
  (id : ¬ (bot : BBIFormula K).Forces F v r)

/-- Forcing clause for conjunction. -/
@[simp] lemma forces_and (F : ResourceFrame M) (v : K → Set M) (r : M) (φ ψ : BBIFormula K) :
    (φ.and ψ).Forces F v r ↔ φ.Forces F v r ∧ ψ.Forces F v r :=
  @Iff.rfl ((φ.and ψ).Forces F v r)

/-- Forcing clause for disjunction. -/
@[simp] lemma forces_or (F : ResourceFrame M) (v : K → Set M) (r : M) (φ ψ : BBIFormula K) :
    (φ.or ψ).Forces F v r ↔ φ.Forces F v r ∨ ψ.Forces F v r :=
  @Iff.rfl ((φ.or ψ).Forces F v r)

/-- Forcing clause for negation. -/
@[simp] lemma forces_neg (F : ResourceFrame M) (v : K → Set M) (r : M) (φ : BBIFormula K) :
    φ.neg.Forces F v r ↔ ¬ φ.Forces F v r :=
  @Iff.rfl (φ.neg.Forces F v r)

/-- Forcing clause for unit $I$. -/
@[simp] lemma forces_unitI (F : ResourceFrame M) (v : K → Set M) (r : M) :
    (unitI : BBIFormula K).Forces F v r ↔ r = F.e :=
  @Iff.rfl ((unitI : BBIFormula K).Forces F v r)

/-- Forcing clause for separating conjunction. -/
@[simp] lemma forces_sepConj (F : ResourceFrame M) (v : K → Set M) (r : M) (φ ψ : BBIFormula K) :
    (φ.sepConj ψ).Forces F v r ↔
      ∃ r₁ r₂ : M, F.rel r₁ r₂ r ∧ φ.Forces F v r₁ ∧ ψ.Forces F v r₂ :=
  @Iff.rfl ((φ.sepConj ψ).Forces F v r)

/-- Forcing clause for magic wand. -/
@[simp] lemma forces_magicWand (F : ResourceFrame M) (v : K → Set M) (r : M)
    (φ ψ : BBIFormula K) :
    (φ.magicWand ψ).Forces F v r ↔
      ∀ r₁ r₂ : M, F.rel r r₁ r₂ → φ.Forces F v r₁ → ψ.Forces F v r₂ :=
  @Iff.rfl ((φ.magicWand ψ).Forces F v r)

/-- Forcing clause for material implication. -/
@[simp] theorem forces_imp (F : ResourceFrame M) (v : K → Set M) (r : M) (φ ψ : BBIFormula K) :
    (φ.imp ψ).Forces F v r ↔ (φ.Forces F v r → ψ.Forces F v r) := by
  simp only [imp_def, forces_or, forces_neg, imp_iff_not_or]

/-- Forcing clause for biconditional. -/
@[simp] theorem forces_iff (F : ResourceFrame M) (v : K → Set M) (r : M) (φ ψ : BBIFormula K) :
    (φ.iff ψ).Forces F v r ↔ (φ.Forces F v r ↔ ψ.Forces F v r) := by
  simp only [iff_def, forces_and, forces_imp]
  exact iff_iff_implies_and_implies.symm

/-- Forcing clause for septraction. -/
@[simp] theorem forces_septraction (F : ResourceFrame M) (v : K → Set M) (r : M)
    (φ ψ : BBIFormula K) :
    (φ.septraction ψ).Forces F v r ↔
      ∃ r₁ r₂ : M, F.rel r r₁ r₂ ∧ φ.Forces F v r₁ ∧ ψ.Forces F v r₂ := by
  simp only [septraction_def, forces_neg, forces_magicWand]
  push Not
  rfl

/-- Forcing clause for finite list conjunction. -/
@[simp] theorem forces_conjList (F : ResourceFrame M) (v : K → Set M) (r : M)
    (l : List (BBIFormula K)) :
    (conjList l).Forces F v r ↔ ∀ φ ∈ l, φ.Forces F v r := by
  induction l with
  | nil => simp [forces_top F]
  | cons φ tl ih => simp [forces_and F, ih]

/-- Model validity $(F, v) \models \varphi$: $r \Vdash \varphi$ for every $r \in M$. -/
@[expose, nolint defsWithUnderscore]
def ValidInModel (F : ResourceFrame M) (v : K → Set M) (φ : BBIFormula K) : Prop :=
  ∀ r : M, φ.Forces F v r

/-- Definitional expansion of `BBIFormula.ValidInModel`. -/
lemma validInModel_def (F : ResourceFrame M) (v : K → Set M) (φ : BBIFormula K) :
    φ.ValidInModel F v = ∀ r : M, φ.Forces F v r := rfl

/-- Unfolding characterization of `BBIFormula.ValidInModel`. -/
@[simp] theorem validInModel_iff {F : ResourceFrame M} {v : K → Set M} {φ : BBIFormula K} :
    φ.ValidInModel F v ↔ ∀ r : M, φ.Forces F v r := Iff.rfl

/-- Frame validity $F \models \varphi$: $(F, v) \models \varphi$ for every valuation `v`. -/
@[expose, nolint defsWithUnderscore]
def ValidOnFrame (F : ResourceFrame M) (φ : BBIFormula K) : Prop :=
  ∀ v : K → Set M, φ.ValidInModel F v

/-- Definitional expansion of `BBIFormula.ValidOnFrame`. -/
lemma validOnFrame_def (F : ResourceFrame M) (φ : BBIFormula K) :
    φ.ValidOnFrame F = ∀ v : K → Set M, φ.ValidInModel F v := rfl

/-- Unfolding characterization of `BBIFormula.ValidOnFrame`. -/
@[simp] theorem validOnFrame_iff {F : ResourceFrame M} {φ : BBIFormula K} :
    φ.ValidOnFrame F ↔ ∀ (v : K → Set M) (r : M), φ.Forces F v r := Iff.rfl

end BBIFormula

end BBISyntaxAndSemantics

section HilbertSystems

/-- Hilbert derivability in S4 extended with an axiom set `Ax` (base `S4` when `Ax = ∅`). -/
inductive ModalDerives {K : Type u} (Ax : Set (ModalFormula K)) : ModalFormula K → Prop
  | cpc {φ : ModalFormula K} :
      ClassicalAxiom .top .bot .neg .and .or φ → ModalDerives Ax φ
  | ax_mem {φ : ModalFormula K} : φ ∈ Ax → ModalDerives Ax φ
  | axK (φ ψ : ModalFormula K) : ModalDerives Ax ((φ.imp ψ).box.imp (φ.box.imp ψ.box))
  | axT (φ : ModalFormula K) : ModalDerives Ax (φ.box.imp φ)
  | ax4 (φ : ModalFormula K) : ModalDerives Ax (φ.box.imp φ.box.box)
  | axDia_mp (φ : ModalFormula K) : ModalDerives Ax (φ.dia.imp φ.neg.box.neg)
  | axDia_mpr (φ : ModalFormula K) : ModalDerives Ax (φ.neg.box.neg.imp φ.dia)
  | mp {φ ψ : ModalFormula K} :
      ModalDerives Ax (φ.imp ψ) → ModalDerives Ax φ → ModalDerives Ax ψ
  | nec {φ : ModalFormula K} : ModalDerives Ax φ → ModalDerives Ax φ.box

/-- Derivability in base modal logic S4 ($\vdash_{\mathbf{S4}} \varphi$). -/
@[nolint defsWithUnderscore]
abbrev S4Derives {K : Type u} (φ : ModalFormula K) : Prop :=
  ModalDerives (∅ : Set (ModalFormula K)) φ

/-- Hilbert derivability in BBI extended with an axiom set `Ax` (base `BBI` when `Ax = ∅`). -/
inductive BBIExtDerives {K : Type u} (Ax : Set (BBIFormula K)) : BBIFormula K → Prop
  | cpc {φ : BBIFormula K} :
      ClassicalAxiom .top .bot .neg .and .or φ → BBIExtDerives Ax φ
  | ax_mem {φ : BBIFormula K} : φ ∈ Ax → BBIExtDerives Ax φ
  | b1 (φ : BBIFormula K) : BBIExtDerives Ax (φ.imp (.sepConj .unitI φ))
  | b2 (φ : BBIFormula K) : BBIExtDerives Ax ((BBIFormula.sepConj .unitI φ).imp φ)
  | b3 (φ ψ : BBIFormula K) : BBIExtDerives Ax ((φ.sepConj ψ).imp (ψ.sepConj φ))
  | b4 (φ ψ χ : BBIFormula K) :
      BBIExtDerives Ax ((φ.sepConj (ψ.sepConj χ)).imp ((φ.sepConj ψ).sepConj χ))
  | mp {φ ψ : BBIFormula K} :
      BBIExtDerives Ax (φ.imp ψ) → BBIExtDerives Ax φ → BBIExtDerives Ax ψ
  | wand1 {α β γ : BBIFormula K} :
      BBIExtDerives Ax (α.imp (β.magicWand γ)) → BBIExtDerives Ax ((α.sepConj β).imp γ)
  | wand2 {α β γ : BBIFormula K} :
      BBIExtDerives Ax ((α.sepConj β).imp γ) → BBIExtDerives Ax (α.imp (β.magicWand γ))
  | sep_mono {α β γ δ : BBIFormula K} :
      BBIExtDerives Ax (α.imp γ) → BBIExtDerives Ax (β.imp δ) →
        BBIExtDerives Ax ((α.sepConj β).imp (γ.sepConj δ))

/-- Derivability in base BBI ($\vdash_{\mathbf{BBI}} \varphi$). -/
@[nolint defsWithUnderscore]
abbrev BBIDerives {K : Type u} (φ : BBIFormula K) : Prop :=
  BBIExtDerives (∅ : Set (BBIFormula K)) φ

namespace ModalDerives

variable {K : Type u} {Ax Ax₁ Ax₂ : Set (ModalFormula K)}

/-- Monotonicity of `ModalDerives` under extension of the axiom set. -/
theorem mono (hsub : Ax₁ ⊆ Ax₂) {φ : ModalFormula K} (h : ModalDerives Ax₁ φ) :
    ModalDerives Ax₂ φ := by
  induction h with
  | cpc hc => exact .cpc hc
  | ax_mem hm => exact .ax_mem (hsub hm)
  | axK φ ψ => exact .axK φ ψ
  | axT φ => exact .axT φ
  | ax4 φ => exact .ax4 φ
  | axDia_mp φ => exact .axDia_mp φ
  | axDia_mpr φ => exact .axDia_mpr φ
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | nec _ ih => exact .nec ih

/-- Embedding of `CPCProof` derivations into `ModalDerives Ax`. -/
theorem of_cpc {φ : ModalFormula K}
    (h : CPCProof .top .bot .neg .and .or φ) : ModalDerives Ax φ := by
  induction h with
  | ax ha => exact .cpc ha
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2

/-- Structural embedding of a `ModalFormula` as a `PropForm (ModalFormula K)` keeping atoms,
boxes, and diamonds opaque. -/
@[expose, nolint defsWithUnderscore]
def toPropForm : ModalFormula K → PropForm (ModalFormula K)
  | .top => .top
  | .bot => .bot
  | .neg φ => (toPropForm φ).neg
  | .and φ ψ => (toPropForm φ).and (toPropForm ψ)
  | .or φ ψ => (toPropForm φ).or (toPropForm ψ)
  | φ => .var φ

/-- Definitional expansion of `ModalDerives.toPropForm`. -/
lemma toPropForm_def (φ : ModalFormula K) :
    toPropForm φ = match φ with
      | .top => .top
      | .bot => .bot
      | .neg ψ => (toPropForm ψ).neg
      | .and ψ χ => (toPropForm ψ).and (toPropForm χ)
      | .or ψ χ => (toPropForm ψ).or (toPropForm χ)
      | ψ => .var ψ := by
  cases φ <;> rfl

/-- Boolean evaluation of `toPropForm` on `.top`. -/
@[simp] lemma eval_toPropForm_top (v : ModalFormula K → Bool) :
    (toPropForm (.top : ModalFormula K)).eval v = true := rfl

/-- Boolean evaluation of `toPropForm` on `.bot`. -/
@[simp] lemma eval_toPropForm_bot (v : ModalFormula K → Bool) :
    (toPropForm (.bot : ModalFormula K)).eval v = false := rfl

/-- Boolean evaluation of `toPropForm` on `.neg`. -/
@[simp] lemma eval_toPropForm_neg (v : ModalFormula K → Bool) (φ : ModalFormula K) :
    (toPropForm φ.neg).eval v = !(toPropForm φ).eval v := by
  simp [toPropForm]

/-- Boolean evaluation of `toPropForm` on `.and`. -/
@[simp] lemma eval_toPropForm_and (v : ModalFormula K → Bool) (φ ψ : ModalFormula K) :
    (toPropForm (φ.and ψ)).eval v = ((toPropForm φ).eval v && (toPropForm ψ).eval v) := by
  simp [toPropForm]

/-- Boolean evaluation of `toPropForm` on `.or`. -/
@[simp] lemma eval_toPropForm_or (v : ModalFormula K → Bool) (φ ψ : ModalFormula K) :
    (toPropForm (φ.or ψ)).eval v = ((toPropForm φ).eval v || (toPropForm ψ).eval v) := by
  simp [toPropForm]

/-- Boolean evaluation of `toPropForm` on `ModalFormula.imp`. -/
@[simp] lemma eval_toPropForm_imp (v : ModalFormula K → Bool) (φ ψ : ModalFormula K) :
    (toPropForm (φ.imp ψ)).eval v = (!(toPropForm φ).eval v || (toPropForm ψ).eval v) := by
  simp [toPropForm, ModalFormula.imp_def]

/-- Boolean evaluation of `toPropForm` on `modalIff`. -/
@[simp] lemma eval_toPropForm_modalIff (v : ModalFormula K → Bool) (φ ψ : ModalFormula K) :
    (toPropForm (modalIff φ ψ)).eval v =
      ((!(toPropForm φ).eval v || (toPropForm ψ).eval v) &&
        (!(toPropForm ψ).eval v || (toPropForm φ).eval v)) := by
  simp [toPropForm, modalIff_def, ModalFormula.imp_def]

/-- Boolean evaluation of `toPropForm` on `.var`. -/
@[simp] lemma eval_toPropForm_var (v : ModalFormula K → Bool) (k : K) :
    (toPropForm (ModalFormula.var k)).eval v = v (.var k) := rfl

/-- Boolean evaluation of `toPropForm` on `.box`. -/
@[simp] lemma eval_toPropForm_box (v : ModalFormula K → Bool) (φ : ModalFormula K) :
    (toPropForm φ.box).eval v = v φ.box := rfl

/-- Boolean evaluation of `toPropForm` on `.dia`. -/
@[simp] lemma eval_toPropForm_dia (v : ModalFormula K → Bool) (φ : ModalFormula K) :
    (toPropForm φ.dia).eval v = v φ.dia := rfl

private lemma equiv_embed_toPropForm (φ : ModalFormula K) :
    CPCProof (.top : ModalFormula K) .bot .neg .and .or
      (ModalFormula.and (ModalFormula.or (ModalFormula.neg φ)
          (CPCProof.embedPropForm .bot .neg .or (toPropForm φ)))
        (ModalFormula.or (ModalFormula.neg (CPCProof.embedPropForm .bot .neg .or (toPropForm φ)))
          φ)) := by
  induction φ with
  | var k => exact CPCProof.iff_refl (ModalFormula.var k)
  | top => exact CPCProof.top_equiv_propForm
  | bot => exact CPCProof.iff_refl ModalFormula.bot
  | neg φ ih =>
    have h1 := CPCProof.neg_cong ih
    have h2 : CPCProof (.top : ModalFormula K) .bot .neg .and .or _ :=
      CPCProof.neg_equiv_propForm (CPCProof.embedPropForm .bot .neg .or (toPropForm φ))
    have heq : CPCProof.embedPropForm .bot .neg .or (toPropForm φ.neg) =
        CPCProof.embedPropForm .bot .neg .or
          (.neg (.var (CPCProof.embedPropForm .bot .neg .or (toPropForm φ)))) := by
      simp [toPropForm, PropForm.neg_def]
    rw [heq]
    exact CPCProof.iff_trans h1 h2
  | and φ ψ ihφ ihψ =>
    have h1 := CPCProof.and_cong ihφ ihψ
    have h2 : CPCProof (.top : ModalFormula K) .bot .neg .and .or _ :=
      CPCProof.and_equiv_propForm
        (CPCProof.embedPropForm .bot .neg .or (toPropForm φ))
        (CPCProof.embedPropForm .bot .neg .or (toPropForm ψ))
    have heq : CPCProof.embedPropForm .bot .neg .or (toPropForm (φ.and ψ)) =
        CPCProof.embedPropForm .bot .neg .or
          ((PropForm.var (CPCProof.embedPropForm .bot .neg .or (toPropForm φ))).and
            (.var (CPCProof.embedPropForm .bot .neg .or (toPropForm ψ)))) := by
      simp [toPropForm, PropForm.and_def]
    rw [heq]
    exact CPCProof.iff_trans h1 h2
  | or φ ψ ihφ ihψ =>
    have h1 := CPCProof.or_cong ihφ ihψ
    have h2 : CPCProof (.top : ModalFormula K) .bot .neg .and .or _ :=
      CPCProof.or_equiv_propForm
        (CPCProof.embedPropForm .bot .neg .or (toPropForm φ))
        (CPCProof.embedPropForm .bot .neg .or (toPropForm ψ))
    have heq : CPCProof.embedPropForm .bot .neg .or (toPropForm (φ.or ψ)) =
        CPCProof.embedPropForm .bot .neg .or
          ((PropForm.var (CPCProof.embedPropForm .bot .neg .or (toPropForm φ))).or
            (.var (CPCProof.embedPropForm .bot .neg .or (toPropForm ψ)))) := by
      simp [toPropForm, PropForm.or_def]
    rw [heq]
    exact CPCProof.iff_trans h1 h2
  | box φ => exact CPCProof.iff_refl φ.box
  | dia φ => exact CPCProof.iff_refl φ.dia

/-- Any modal formula whose propositional skeleton `toPropForm φ` is a Boolean tautology is
derivable in `ModalDerives Ax`. -/
theorem of_propTaut {φ : ModalFormula K}
    (hp : ∀ v : ModalFormula K → Bool, (toPropForm φ).eval v = true) :
    ModalDerives Ax φ :=
  of_cpc (CPCProof.of_propForm_equiv (equiv_embed_toPropForm φ) (fun v _ ↦ hp v))

/-- Reflexivity of biconditional provability in `ModalDerives Ax`. -/
theorem iff_refl (φ : ModalFormula K) : ModalDerives Ax (modalIff φ φ) :=
  of_propTaut (fun v ↦ by simp)

/-- Modus ponens from `modalIff φ ψ` in `ModalDerives Ax`. -/
theorem iff_mp {φ ψ : ModalFormula K}
    (h : ModalDerives Ax (modalIff φ ψ)) (hφ : ModalDerives Ax φ) :
    ModalDerives Ax ψ :=
  .mp (.mp (.cpc (.and_left _ _)) h) hφ

/-- Reverse modus ponens from `modalIff φ ψ` in `ModalDerives Ax`. -/
theorem iff_mpr {φ ψ : ModalFormula K}
    (h : ModalDerives Ax (modalIff φ ψ)) (hψ : ModalDerives Ax ψ) :
    ModalDerives Ax φ :=
  .mp (.mp (.cpc (.and_right _ _)) h) hψ

/-- Biconditional symmetry in `ModalDerives Ax`. -/
theorem iff_symm {φ ψ : ModalFormula K}
    (h : ModalDerives Ax (modalIff φ ψ)) : ModalDerives Ax (modalIff ψ φ) := by
  have step : ModalDerives Ax ((modalIff φ ψ).imp (modalIff ψ φ)) :=
    of_propTaut (fun v ↦ by
      simp only [eval_toPropForm_imp, eval_toPropForm_modalIff]
      cases (toPropForm φ).eval v <;> cases (toPropForm ψ).eval v <;> rfl)
  exact .mp step h

/-- Biconditional transitivity in `ModalDerives Ax`. -/
theorem iff_trans {φ ψ χ : ModalFormula K}
    (h1 : ModalDerives Ax (modalIff φ ψ)) (h2 : ModalDerives Ax (modalIff ψ χ)) :
    ModalDerives Ax (modalIff φ χ) := by
  have step : ModalDerives Ax ((modalIff φ ψ).imp ((modalIff ψ χ).imp (modalIff φ χ))) :=
    of_propTaut (fun v ↦ by
      simp only [eval_toPropForm_imp, eval_toPropForm_modalIff]
      cases (toPropForm φ).eval v <;> cases (toPropForm ψ).eval v <;>
        cases (toPropForm χ).eval v <;> rfl)
  exact .mp (.mp step h1) h2

/-- Transitivity of material implication in `ModalDerives Ax`. -/
theorem imp_trans {φ ψ χ : ModalFormula K}
    (h1 : ModalDerives Ax (φ.imp ψ)) (h2 : ModalDerives Ax (ψ.imp χ)) :
    ModalDerives Ax (φ.imp χ) := by
  have step : ModalDerives Ax ((φ.imp ψ).imp ((ψ.imp χ).imp (φ.imp χ))) :=
    of_propTaut (fun v ↦ by
      simp only [eval_toPropForm_imp]
      cases (toPropForm φ).eval v <;> cases (toPropForm ψ).eval v <;>
        cases (toPropForm χ).eval v <;> rfl)
  exact .mp (.mp step h1) h2

/-- Adjoining an axiom `ψ` already derivable in `ModalDerives Ax` leaves derivability unchanged. -/
theorem insert_iff_of_derives {ψ : ModalFormula K} (hψ : ModalDerives Ax ψ)
    (φ : ModalFormula K) : ModalDerives (insert ψ Ax) φ ↔ ModalDerives Ax φ := by
  refine ⟨fun h ↦ ?_, mono (Set.subset_insert ψ Ax)⟩
  induction h with
  | cpc hc => exact .cpc hc
  | ax_mem hm =>
    rcases Set.mem_insert_iff.mp hm with rfl | hAx
    · exact hψ
    · exact .ax_mem hAx
  | axK a b => exact .axK a b
  | axT a => exact .axT a
  | ax4 a => exact .ax4 a
  | axDia_mp a => exact .axDia_mp a
  | axDia_mpr a => exact .axDia_mpr a
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | nec _ ih => exact .nec ih

end ModalDerives

namespace BBIExtDerives

variable {K : Type u} {Ax Ax₁ Ax₂ : Set (BBIFormula K)}

/-- Monotonicity of `BBIExtDerives` under extension of the axiom set. -/
theorem mono (hsub : Ax₁ ⊆ Ax₂) {φ : BBIFormula K} (h : BBIExtDerives Ax₁ φ) :
    BBIExtDerives Ax₂ φ := by
  induction h with
  | cpc hc => exact .cpc hc
  | ax_mem hm => exact .ax_mem (hsub hm)
  | b1 φ => exact .b1 φ
  | b2 φ => exact .b2 φ
  | b3 φ ψ => exact .b3 φ ψ
  | b4 φ ψ χ => exact .b4 φ ψ χ
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | wand1 _ ih => exact .wand1 ih
  | wand2 _ ih => exact .wand2 ih
  | sep_mono _ _ ih1 ih2 => exact .sep_mono ih1 ih2

/-- Embedding of `CPCProof` derivations into `BBIExtDerives Ax`. -/
theorem of_cpc {φ : BBIFormula K}
    (h : CPCProof .top .bot .neg .and .or φ) : BBIExtDerives Ax φ := by
  induction h with
  | ax ha => exact .cpc ha
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2

/-- Structural embedding of a `BBIFormula` as a `PropForm (BBIFormula K)` keeping atoms and
multiplicative operators opaque. -/
@[expose, nolint defsWithUnderscore]
def toPropForm : BBIFormula K → PropForm (BBIFormula K)
  | .top => .top
  | .bot => .bot
  | .neg φ => (toPropForm φ).neg
  | .and φ ψ => (toPropForm φ).and (toPropForm ψ)
  | .or φ ψ => (toPropForm φ).or (toPropForm ψ)
  | φ => .var φ

/-- Definitional expansion of `BBIExtDerives.toPropForm`. -/
lemma toPropForm_def (φ : BBIFormula K) :
    toPropForm φ = match φ with
      | .top => .top
      | .bot => .bot
      | .neg ψ => (toPropForm ψ).neg
      | .and ψ χ => (toPropForm ψ).and (toPropForm χ)
      | .or ψ χ => (toPropForm ψ).or (toPropForm χ)
      | ψ => .var ψ := by
  cases φ <;> rfl

/-- Boolean evaluation of `toPropForm` on `.top`. -/
@[simp] lemma eval_toPropForm_top (v : BBIFormula K → Bool) :
    (toPropForm (.top : BBIFormula K)).eval v = true := rfl

/-- Boolean evaluation of `toPropForm` on `.bot`. -/
@[simp] lemma eval_toPropForm_bot (v : BBIFormula K → Bool) :
    (toPropForm (.bot : BBIFormula K)).eval v = false := rfl

/-- Boolean evaluation of `toPropForm` on `.neg`. -/
@[simp] lemma eval_toPropForm_neg (v : BBIFormula K → Bool) (φ : BBIFormula K) :
    (toPropForm φ.neg).eval v = !(toPropForm φ).eval v := by
  simp [toPropForm]

/-- Boolean evaluation of `toPropForm` on `.and`. -/
@[simp] lemma eval_toPropForm_and (v : BBIFormula K → Bool) (φ ψ : BBIFormula K) :
    (toPropForm (φ.and ψ)).eval v = ((toPropForm φ).eval v && (toPropForm ψ).eval v) := by
  simp [toPropForm]

/-- Boolean evaluation of `toPropForm` on `.or`. -/
@[simp] lemma eval_toPropForm_or (v : BBIFormula K → Bool) (φ ψ : BBIFormula K) :
    (toPropForm (φ.or ψ)).eval v = ((toPropForm φ).eval v || (toPropForm ψ).eval v) := by
  simp [toPropForm]

/-- Boolean evaluation of `toPropForm` on `BBIFormula.imp`. -/
@[simp] lemma eval_toPropForm_imp (v : BBIFormula K → Bool) (φ ψ : BBIFormula K) :
    (toPropForm (φ.imp ψ)).eval v = (!(toPropForm φ).eval v || (toPropForm ψ).eval v) := by
  simp [toPropForm, BBIFormula.imp_def]

/-- Boolean evaluation of `toPropForm` on `BBIFormula.iff`. -/
@[simp] lemma eval_toPropForm_iff (v : BBIFormula K → Bool) (φ ψ : BBIFormula K) :
    (toPropForm (φ.iff ψ)).eval v =
      ((!(toPropForm φ).eval v || (toPropForm ψ).eval v) &&
        (!(toPropForm ψ).eval v || (toPropForm φ).eval v)) := by
  simp [toPropForm, BBIFormula.iff_def, BBIFormula.imp_def]

/-- Boolean evaluation of `toPropForm` on `.var`. -/
@[simp] lemma eval_toPropForm_var (v : BBIFormula K → Bool) (k : K) :
    (toPropForm (BBIFormula.var k)).eval v = v (.var k) := rfl

/-- Boolean evaluation of `toPropForm` on `.unitI`. -/
@[simp] lemma eval_toPropForm_unitI (v : BBIFormula K → Bool) :
    (toPropForm (.unitI : BBIFormula K)).eval v = v .unitI := rfl

/-- Boolean evaluation of `toPropForm` on `.sepConj`. -/
@[simp] lemma eval_toPropForm_sepConj (v : BBIFormula K → Bool) (φ ψ : BBIFormula K) :
    (toPropForm (φ.sepConj ψ)).eval v = v (φ.sepConj ψ) := rfl

/-- Boolean evaluation of `toPropForm` on `.magicWand`. -/
@[simp] lemma eval_toPropForm_magicWand (v : BBIFormula K → Bool) (φ ψ : BBIFormula K) :
    (toPropForm (φ.magicWand ψ)).eval v = v (φ.magicWand ψ) := rfl

/-- Boolean evaluation of `toPropForm` on `BBIFormula.septraction`. -/
@[simp] lemma eval_toPropForm_septraction (v : BBIFormula K → Bool) (φ ψ : BBIFormula K) :
    (toPropForm (φ.septraction ψ)).eval v = !(v (φ.magicWand ψ.neg)) := by
  simp [toPropForm, BBIFormula.septraction_def]

private lemma equiv_embed_toPropForm (φ : BBIFormula K) :
    CPCProof (.top : BBIFormula K) .bot .neg .and .or
      (BBIFormula.and (BBIFormula.or (BBIFormula.neg φ)
          (CPCProof.embedPropForm .bot .neg .or (toPropForm φ)))
        (BBIFormula.or (BBIFormula.neg (CPCProof.embedPropForm .bot .neg .or (toPropForm φ)))
          φ)) := by
  induction φ with
  | var k => exact CPCProof.iff_refl (BBIFormula.var k)
  | top => exact CPCProof.top_equiv_propForm
  | bot => exact CPCProof.iff_refl BBIFormula.bot
  | neg φ ih =>
    have h1 := CPCProof.neg_cong ih
    have h2 : CPCProof (.top : BBIFormula K) .bot .neg .and .or _ :=
      CPCProof.neg_equiv_propForm (CPCProof.embedPropForm .bot .neg .or (toPropForm φ))
    have heq : CPCProof.embedPropForm .bot .neg .or (toPropForm φ.neg) =
        CPCProof.embedPropForm .bot .neg .or
          (.neg (.var (CPCProof.embedPropForm .bot .neg .or (toPropForm φ)))) := by
      simp [toPropForm, PropForm.neg_def]
    rw [heq]
    exact CPCProof.iff_trans h1 h2
  | and φ ψ ihφ ihψ =>
    have h1 := CPCProof.and_cong ihφ ihψ
    have h2 : CPCProof (.top : BBIFormula K) .bot .neg .and .or _ :=
      CPCProof.and_equiv_propForm
        (CPCProof.embedPropForm .bot .neg .or (toPropForm φ))
        (CPCProof.embedPropForm .bot .neg .or (toPropForm ψ))
    have heq : CPCProof.embedPropForm .bot .neg .or (toPropForm (φ.and ψ)) =
        CPCProof.embedPropForm .bot .neg .or
          ((PropForm.var (CPCProof.embedPropForm .bot .neg .or (toPropForm φ))).and
            (.var (CPCProof.embedPropForm .bot .neg .or (toPropForm ψ)))) := by
      simp [toPropForm, PropForm.and_def]
    rw [heq]
    exact CPCProof.iff_trans h1 h2
  | or φ ψ ihφ ihψ =>
    have h1 := CPCProof.or_cong ihφ ihψ
    have h2 : CPCProof (.top : BBIFormula K) .bot .neg .and .or _ :=
      CPCProof.or_equiv_propForm
        (CPCProof.embedPropForm .bot .neg .or (toPropForm φ))
        (CPCProof.embedPropForm .bot .neg .or (toPropForm ψ))
    have heq : CPCProof.embedPropForm .bot .neg .or (toPropForm (φ.or ψ)) =
        CPCProof.embedPropForm .bot .neg .or
          ((PropForm.var (CPCProof.embedPropForm .bot .neg .or (toPropForm φ))).or
            (.var (CPCProof.embedPropForm .bot .neg .or (toPropForm ψ)))) := by
      simp [toPropForm, PropForm.or_def]
    rw [heq]
    exact CPCProof.iff_trans h1 h2
  | unitI => exact CPCProof.iff_refl BBIFormula.unitI
  | sepConj φ ψ => exact CPCProof.iff_refl (φ.sepConj ψ)
  | magicWand φ ψ => exact CPCProof.iff_refl (φ.magicWand ψ)

/-- Any BBI formula whose propositional skeleton `toPropForm φ` is a Boolean tautology is
derivable in `BBIExtDerives Ax`. -/
theorem of_propTaut {φ : BBIFormula K}
    (hp : ∀ v : BBIFormula K → Bool, (toPropForm φ).eval v = true) :
    BBIExtDerives Ax φ :=
  of_cpc (CPCProof.of_propForm_equiv (equiv_embed_toPropForm φ) (fun v _ ↦ hp v))

/-- Reflexivity of biconditional provability in `BBIExtDerives Ax`. -/
theorem iff_refl (φ : BBIFormula K) : BBIExtDerives Ax (φ.iff φ) :=
  of_propTaut (fun v ↦ by simp)

/-- Modus ponens from `φ.iff ψ` in `BBIExtDerives Ax`. -/
theorem iff_mp {φ ψ : BBIFormula K}
    (h : BBIExtDerives Ax (φ.iff ψ)) (hφ : BBIExtDerives Ax φ) :
    BBIExtDerives Ax ψ :=
  .mp (.mp (.cpc (.and_left _ _)) h) hφ

/-- Reverse modus ponens from `φ.iff ψ` in `BBIExtDerives Ax`. -/
theorem iff_mpr {φ ψ : BBIFormula K}
    (h : BBIExtDerives Ax (φ.iff ψ)) (hψ : BBIExtDerives Ax ψ) :
    BBIExtDerives Ax φ :=
  .mp (.mp (.cpc (.and_right _ _)) h) hψ

/-- Biconditional symmetry in `BBIExtDerives Ax`. -/
theorem iff_symm {φ ψ : BBIFormula K}
    (h : BBIExtDerives Ax (φ.iff ψ)) : BBIExtDerives Ax (ψ.iff φ) := by
  have step : BBIExtDerives Ax ((φ.iff ψ).imp (ψ.iff φ)) :=
    of_propTaut (fun v ↦ by
      simp only [eval_toPropForm_imp, eval_toPropForm_iff]
      cases (toPropForm φ).eval v <;> cases (toPropForm ψ).eval v <;> rfl)
  exact .mp step h

/-- Biconditional transitivity in `BBIExtDerives Ax`. -/
theorem iff_trans {φ ψ χ : BBIFormula K}
    (h1 : BBIExtDerives Ax (φ.iff ψ)) (h2 : BBIExtDerives Ax (ψ.iff χ)) :
    BBIExtDerives Ax (φ.iff χ) := by
  have step : BBIExtDerives Ax ((φ.iff ψ).imp ((ψ.iff χ).imp (φ.iff χ))) :=
    of_propTaut (fun v ↦ by
      simp only [eval_toPropForm_imp, eval_toPropForm_iff]
      cases (toPropForm φ).eval v <;> cases (toPropForm ψ).eval v <;>
        cases (toPropForm χ).eval v <;> rfl)
  exact .mp (.mp step h1) h2

end BBIExtDerives

end HilbertSystems

section Translations

variable {K : Type u}

/-- Embedding translation $t(-)$ from `ModalFormula K` into `BBIFormula K`.
Necessity $\Box\alpha$ maps to $\top \mathrel{-\mkern-6mu*} t(\alpha)$, and possibility
$\Diamond\alpha \equiv \neg\Box\neg\alpha$ maps to $\top \mathrel{-\!\!\circledast} t(\alpha)$. -/
@[expose, nolint defsWithUnderscore]
def toBBI : ModalFormula K → BBIFormula K
  | .var k => .var k
  | .top => .top
  | .bot => .bot
  | .and φ ψ => (toBBI φ).and (toBBI ψ)
  | .or φ ψ => (toBBI φ).or (toBBI ψ)
  | .neg φ => (toBBI φ).neg
  | .box φ => BBIFormula.magicWand .top (toBBI φ)
  | .dia φ => BBIFormula.septraction .top (toBBI φ)

/-- Definitional expansion of `toBBI`. -/
lemma toBBI_def (φ : ModalFormula K) :
    toBBI φ = match φ with
      | .var k => .var k
      | .top => .top
      | .bot => .bot
      | .and ψ χ => (toBBI ψ).and (toBBI χ)
      | .or ψ χ => (toBBI ψ).or (toBBI χ)
      | .neg ψ => (toBBI ψ).neg
      | .box ψ => BBIFormula.magicWand .top (toBBI ψ)
      | .dia ψ => BBIFormula.septraction .top (toBBI ψ) := by
  cases φ <;> rfl

/-- `toBBI` on propositional atoms. -/
@[simp] lemma toBBI_var (k : K) : toBBI (ModalFormula.var k) = .var k := rfl

/-- `toBBI` on $\top$. -/
@[simp] lemma toBBI_top : toBBI (.top : ModalFormula K) = .top := rfl

/-- `toBBI` on $\bot$. -/
@[simp] lemma toBBI_bot : toBBI (.bot : ModalFormula K) = .bot := rfl

/-- `toBBI` on conjunction. -/
@[simp] lemma toBBI_and (φ ψ : ModalFormula K) :
    toBBI (φ.and ψ) = (toBBI φ).and (toBBI ψ) := rfl

/-- `toBBI` on disjunction. -/
@[simp] lemma toBBI_or (φ ψ : ModalFormula K) :
    toBBI (φ.or ψ) = (toBBI φ).or (toBBI ψ) := rfl

/-- `toBBI` on negation. -/
@[simp] lemma toBBI_neg (φ : ModalFormula K) : toBBI φ.neg = (toBBI φ).neg := rfl

/-- `toBBI` on necessity $\Box\varphi$. -/
@[simp] lemma toBBI_box (φ : ModalFormula K) :
    toBBI φ.box = BBIFormula.magicWand .top (toBBI φ) := rfl

/-- `toBBI` on possibility $\Diamond\varphi$. -/
@[simp] lemma toBBI_dia (φ : ModalFormula K) :
    toBBI φ.dia = BBIFormula.septraction .top (toBBI φ) := rfl

/-- `toBBI` preserves material implication. -/
@[simp] lemma toBBI_imp (φ ψ : ModalFormula K) :
    toBBI (φ.imp ψ) = (toBBI φ).imp (toBBI ψ) := by
  simp [ModalFormula.imp_def, BBIFormula.imp_def]

/-- `toBBI` preserves biconditionals. -/
@[simp] lemma toBBI_modalIff (φ ψ : ModalFormula K) :
    toBBI (modalIff φ ψ) = (toBBI φ).iff (toBBI ψ) := by
  simp [modalIff_def, BBIFormula.iff_def]

/-- `toBBI` preserves finite list conjunctions. -/
@[simp] lemma toBBI_conjList (l : List (ModalFormula K)) :
    toBBI (ModalFormula.conjList l) = BBIFormula.conjList (l.map toBBI) := by
  induction l with
  | nil => simp
  | cons φ tl ih => simp [ih]

/-- Reverse translation $[-]'$ from `BBIFormula K` into `ModalFormula K`. -/
@[expose, nolint defsWithUnderscore]
def toModal : BBIFormula K → ModalFormula K
  | .var k => .var k
  | .top => .top
  | .bot => .bot
  | .and φ ψ => (toModal φ).and (toModal ψ)
  | .or φ ψ => (toModal φ).or (toModal ψ)
  | .neg φ => (toModal φ).neg
  | .unitI => .top
  | .sepConj φ ψ => (toModal φ).and (toModal ψ)
  | .magicWand φ ψ => (toModal φ).imp ((toModal ψ).box.or (toModal ψ))

/-- Definitional expansion of `toModal`. -/
lemma toModal_def (φ : BBIFormula K) :
    toModal φ = match φ with
      | .var k => .var k
      | .top => .top
      | .bot => .bot
      | .and ψ χ => (toModal ψ).and (toModal χ)
      | .or ψ χ => (toModal ψ).or (toModal χ)
      | .neg ψ => (toModal ψ).neg
      | .unitI => .top
      | .sepConj ψ χ => (toModal ψ).and (toModal χ)
      | .magicWand ψ χ => (toModal ψ).imp ((toModal χ).box.or (toModal χ)) := by
  cases φ <;> rfl

/-- `toModal` on propositional atoms. -/
@[simp] lemma toModal_var (k : K) : toModal (BBIFormula.var k) = .var k := rfl

/-- `toModal` on $\top$. -/
@[simp] lemma toModal_top : toModal (.top : BBIFormula K) = .top := rfl

/-- `toModal` on $\bot$. -/
@[simp] lemma toModal_bot : toModal (.bot : BBIFormula K) = .bot := rfl

/-- `toModal` on additive conjunction. -/
@[simp] lemma toModal_and (φ ψ : BBIFormula K) :
    toModal (φ.and ψ) = (toModal φ).and (toModal ψ) := rfl

/-- `toModal` on additive disjunction. -/
@[simp] lemma toModal_or (φ ψ : BBIFormula K) :
    toModal (φ.or ψ) = (toModal φ).or (toModal ψ) := rfl

/-- `toModal` on negation. -/
@[simp] lemma toModal_neg (φ : BBIFormula K) : toModal φ.neg = (toModal φ).neg := rfl

/-- `toModal` on multiplicative unit $I$. -/
@[simp] lemma toModal_unitI : toModal (.unitI : BBIFormula K) = .top := rfl

/-- `toModal` on separating conjunction. -/
@[simp] lemma toModal_sepConj (φ ψ : BBIFormula K) :
    toModal (φ.sepConj ψ) = (toModal φ).and (toModal ψ) := rfl

/-- `toModal` on magic wand. -/
@[simp] lemma toModal_magicWand (φ ψ : BBIFormula K) :
    toModal (φ.magicWand ψ) = (toModal φ).imp ((toModal ψ).box.or (toModal ψ)) := rfl

/-- `toModal` preserves material implication. -/
@[simp] lemma toModal_imp (φ ψ : BBIFormula K) :
    toModal (φ.imp ψ) = (toModal φ).imp (toModal ψ) := by
  simp [BBIFormula.imp_def, ModalFormula.imp_def]

/-- `toModal` preserves biconditionals. -/
@[simp] lemma toModal_iff (φ ψ : BBIFormula K) :
    toModal (φ.iff ψ) = modalIff (toModal φ) (toModal ψ) := by
  simp [BBIFormula.iff_def, modalIff_def]

/-- `toModal` preserves finite list conjunctions. -/
@[simp] lemma toModal_conjList (l : List (BBIFormula K)) :
    toModal (BBIFormula.conjList l) = ModalFormula.conjList (l.map toModal) := by
  induction l with
  | nil => simp
  | cons φ tl ih => simp [ih]

end Translations

end Papers.arxiv_2608_07203
