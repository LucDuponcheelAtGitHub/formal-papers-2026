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

public import Papers.arxiv_2608_07203.Defs
public import Papers.arxiv_2608_07203.Embedding

/-!
# Hybrid Extension: Syntax, Semantics, and Hybrid S4

This module formalizes the hybrid syntax, Kripke and resource-frame semantics, and axiomatic
Hybrid S4 calculus (`HyS4ExtDerives`, `HyS4Derives`) from Section 6.1 and Appendix A.2 of
Daniele Sansoni and Ranald Clouston, "Embedding Modal Logics into Logics of Bunched Implications"
(`arXiv:2608.07203v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Syntax, nominal occurrence, and substitution API: `HyModalFormula`, `HyBBIFormula`,
  `HyBindModalFormula`, `HyBindBBIFormula`, `OccursNom`, `subst`.
- Hybrid semantics: `HyModalFormula.Satisfies`, `HyModalFormula.ValidInModel`,
  `HyModalFormula.ValidOnFrame`, `HyBBIFormula.Forces`, `HyBBIFormula.ValidInModel`,
  `HyBBIFormula.ValidOnFrame`, `HyBindModalFormula.Satisfies`, `HyBindBBIFormula.Forces`.
- Axiomatic Hybrid S4 and soundness: `HyS4ExtDerives`, `HyS4Derives`, `HyS4ExtDerives.of_cpc`,
  `HyS4ExtDerives.of_propTaut`, `HyS4ExtDerives.validInModel`, `HyS4ExtDerives.validOnFrame`.

## Source correspondence

- `main_archive_version.tex` (Section 6.1, and Appendix A.2, Defs. A.3–A.4, L1287–1345):
  hybrid modal/BBI syntax with `@` and $\downarrow$, semantics, and `HyS4ExtDerives`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_07203

universe u v w

section HybridSyntaxAndSemantics

/-- Formulas of the basic hybrid modal language $\mathcal{H}(@)$ over propositional variables `K`
and nominals `N`. -/
inductive HyModalFormula (K : Type u) (N : Type v) : Type (max u v)
  /-- Propositional variable $p_k$. -/
  | var (k : K) : HyModalFormula K N
  /-- Nominal $i$. -/
  | nom (i : N) : HyModalFormula K N
  /-- Truth constant $\top$. -/
  | top : HyModalFormula K N
  /-- Falsum constant $\bot$. -/
  | bot : HyModalFormula K N
  /-- Conjunction $\varphi \land \psi$. -/
  | and (φ ψ : HyModalFormula K N) : HyModalFormula K N
  /-- Disjunction $\varphi \lor \psi$. -/
  | or (φ ψ : HyModalFormula K N) : HyModalFormula K N
  /-- Classical negation $\neg \varphi$. -/
  | neg (φ : HyModalFormula K N) : HyModalFormula K N
  /-- Necessity $\Box \varphi$. -/
  | box (φ : HyModalFormula K N) : HyModalFormula K N
  /-- Possibility $\Diamond \varphi$. -/
  | dia (φ : HyModalFormula K N) : HyModalFormula K N
  /-- Satisfaction operator $@_i \varphi$. -/
  | at (i : N) (φ : HyModalFormula K N) : HyModalFormula K N

namespace HyModalFormula

/-- Default hybrid modal formula $\top$. -/
@[nolint defsWithUnderscore]
instance instInhabited (K : Type u) (N : Type v) : Inhabited (HyModalFormula K N) := ⟨.top⟩

/-- `HyModalFormula K N` is nontrivial (`⊤ ≠ ⊥`). -/
instance instNontrivial (K : Type u) (N : Type v) : Nontrivial (HyModalFormula K N) :=
  ⟨⟨.top, .bot, by rintro ⟨⟩⟩⟩

variable {K : Type u} {N : Type v} {W : Type w}

/-- Derived material implication $\varphi \to \psi := \neg \varphi \lor \psi$. -/
@[expose, nolint defsWithUnderscore]
def imp (φ ψ : HyModalFormula K N) : HyModalFormula K N := φ.neg.or ψ

/-- Definitional expansion of `HyModalFormula.imp`. -/
lemma imp_def (φ ψ : HyModalFormula K N) : φ.imp ψ = φ.neg.or ψ := rfl

/-- Derived biconditional
$\varphi \leftrightarrow \psi := (\varphi \to \psi) \land (\psi \to \varphi)$. -/
@[expose, nolint defsWithUnderscore]
def iff (φ ψ : HyModalFormula K N) : HyModalFormula K N := (φ.imp ψ).and (ψ.imp φ)

/-- Definitional expansion of `HyModalFormula.iff`. -/
lemma iff_def (φ ψ : HyModalFormula K N) : φ.iff ψ = (φ.imp ψ).and (ψ.imp φ) := rfl

/-- Occurrence predicate stating that nominal `j` appears anywhere in a `HyModalFormula`. -/
@[expose, nolint defsWithUnderscore]
def OccursNom (j : N) : HyModalFormula K N → Prop
  | .var _ | .top | .bot => False
  | .nom i => j = i
  | .and φ ψ | .or φ ψ => φ.OccursNom j ∨ ψ.OccursNom j
  | .neg φ | .box φ | .dia φ => φ.OccursNom j
  | .at i φ => j = i ∨ φ.OccursNom j

@[simp] lemma occursNom_var (j : N) (k : K) : ¬ (var k : HyModalFormula K N).OccursNom j := id
@[simp] lemma occursNom_nom (j i : N) : (nom i : HyModalFormula K N).OccursNom j ↔ j = i := Iff.rfl
@[simp] lemma occursNom_top (j : N) : ¬ (top : HyModalFormula K N).OccursNom j := id
@[simp] lemma occursNom_bot (j : N) : ¬ (bot : HyModalFormula K N).OccursNom j := id
@[simp] lemma occursNom_and (j : N) (φ ψ : HyModalFormula K N) :
    (φ.and ψ).OccursNom j ↔ φ.OccursNom j ∨ ψ.OccursNom j := Iff.rfl
@[simp] lemma occursNom_or (j : N) (φ ψ : HyModalFormula K N) :
    (φ.or ψ).OccursNom j ↔ φ.OccursNom j ∨ ψ.OccursNom j := Iff.rfl
@[simp] lemma occursNom_neg (j : N) (φ : HyModalFormula K N) :
    φ.neg.OccursNom j ↔ φ.OccursNom j := Iff.rfl
@[simp] lemma occursNom_box (j : N) (φ : HyModalFormula K N) :
    φ.box.OccursNom j ↔ φ.OccursNom j := Iff.rfl
@[simp] lemma occursNom_dia (j : N) (φ : HyModalFormula K N) :
    φ.dia.OccursNom j ↔ φ.OccursNom j := Iff.rfl
@[simp] lemma occursNom_at (j i : N) (φ : HyModalFormula K N) :
    (HyModalFormula.at i φ).OccursNom j ↔ j = i ∨ φ.OccursNom j := Iff.rfl
@[simp] lemma occursNom_imp (j : N) (φ ψ : HyModalFormula K N) :
    (φ.imp ψ).OccursNom j ↔ φ.OccursNom j ∨ ψ.OccursNom j := Iff.rfl

/-- The set of nominals occurring in any `HyModalFormula` is finite. -/
theorem finite_occursNom (φ : HyModalFormula K N) : {j : N | φ.OccursNom j}.Finite := by
  induction φ with
  | var _ | top | bot => exact Set.finite_empty
  | nom i => exact Set.finite_singleton i
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => exact ih1.union ih2
  | neg _ ih | box _ ih | dia _ ih => exact ih
  | «at» i _ ih => exact (Set.finite_singleton i).union ih

/-- Uniform nominal renaming $\varphi^\sigma$ on `HyModalFormula K N`. -/
@[expose, nolint defsWithUnderscore]
def subst (σ : N → N) : HyModalFormula K N → HyModalFormula K N
  | .var k => .var k
  | .nom i => .nom (σ i)
  | .top => .top
  | .bot => .bot
  | .and φ ψ => (φ.subst σ).and (ψ.subst σ)
  | .or φ ψ => (φ.subst σ).or (ψ.subst σ)
  | .neg φ => (φ.subst σ).neg
  | .box φ => (φ.subst σ).box
  | .dia φ => (φ.subst σ).dia
  | .at i φ => .at (σ i) (φ.subst σ)

@[simp] lemma subst_var (σ : N → N) (k : K) : (var k : HyModalFormula K N).subst σ = .var k := rfl
@[simp] lemma subst_nom (σ : N → N) (i : N) :
    (nom i : HyModalFormula K N).subst σ = .nom (σ i) := rfl
@[simp] lemma subst_top (σ : N → N) : (top : HyModalFormula K N).subst σ = .top := rfl
@[simp] lemma subst_bot (σ : N → N) : (bot : HyModalFormula K N).subst σ = .bot := rfl
@[simp] lemma subst_and (σ : N → N) (φ ψ : HyModalFormula K N) :
    (φ.and ψ).subst σ = (φ.subst σ).and (ψ.subst σ) := rfl
@[simp] lemma subst_or (σ : N → N) (φ ψ : HyModalFormula K N) :
    (φ.or ψ).subst σ = (φ.subst σ).or (ψ.subst σ) := rfl
@[simp] lemma subst_neg (σ : N → N) (φ : HyModalFormula K N) :
    φ.neg.subst σ = (φ.subst σ).neg := rfl
@[simp] lemma subst_box (σ : N → N) (φ : HyModalFormula K N) :
    φ.box.subst σ = (φ.subst σ).box := rfl
@[simp] lemma subst_dia (σ : N → N) (φ : HyModalFormula K N) :
    φ.dia.subst σ = (φ.subst σ).dia := rfl
@[simp] lemma subst_at (σ : N → N) (i : N) (φ : HyModalFormula K N) :
    (HyModalFormula.at i φ).subst σ = .at (σ i) (φ.subst σ) := rfl
@[simp] lemma subst_imp (σ : N → N) (φ ψ : HyModalFormula K N) :
    (φ.imp ψ).subst σ = (φ.subst σ).imp (ψ.subst σ) := rfl

/-- If `σ` fixes every nominal occurring in `φ`, then `φ.subst σ = φ`. -/
theorem subst_eq_self_of_occursNom {σ : N → N} {φ : HyModalFormula K N}
    (h : ∀ j : N, φ.OccursNom j → σ j = j) : φ.subst σ = φ := by
  induction φ with
  | var _ | top | bot => rfl
  | nom i => simp only [subst_nom, h i rfl]
  | and _ _ ih1 ih2 =>
    simp only [subst_and, ih1 (fun j hj ↦ h j (Or.inl hj)), ih2 (fun j hj ↦ h j (Or.inr hj))]
  | or _ _ ih1 ih2 =>
    simp only [subst_or, ih1 (fun j hj ↦ h j (Or.inl hj)), ih2 (fun j hj ↦ h j (Or.inr hj))]
  | neg _ ih => simp only [subst_neg, ih h]
  | box _ ih => simp only [subst_box, ih h]
  | dia _ ih => simp only [subst_dia, ih h]
  | «at» i _ ih =>
    simp only [subst_at, h i (Or.inl rfl), ih (fun j hj ↦ h j (Or.inr hj))]

/-- Hybrid Kripke satisfaction $w \Vdash_\rho \varphi$ in a hybrid Kripke model $(R, V, \rho)$. -/
@[expose, nolint defsWithUnderscore]
def Satisfies (R : SetRel W W) (V : K → Set W) (ρ : N → W) :
    W → HyModalFormula K N → Prop
  | w, .var k => w ∈ V k
  | w, .nom i => ρ i = w
  | _, .top => True
  | _, .bot => False
  | w, .and φ ψ => φ.Satisfies R V ρ w ∧ ψ.Satisfies R V ρ w
  | w, .or φ ψ => φ.Satisfies R V ρ w ∨ ψ.Satisfies R V ρ w
  | w, .neg φ => ¬ φ.Satisfies R V ρ w
  | w, .box φ => ∀ v : W, (w, v) ∈ R → φ.Satisfies R V ρ v
  | w, .dia φ => ∃ v : W, (w, v) ∈ R ∧ φ.Satisfies R V ρ v
  | _, .at i φ => φ.Satisfies R V ρ (ρ i)

@[simp] lemma satisfies_var (R : SetRel W W) (V : K → Set W) (ρ : N → W) (w : W) (k : K) :
    (var k : HyModalFormula K N).Satisfies R V ρ w ↔ w ∈ V k := Iff.rfl
@[simp] lemma satisfies_nom (R : SetRel W W) (V : K → Set W) (ρ : N → W) (w : W) (i : N) :
    (nom i : HyModalFormula K N).Satisfies R V ρ w ↔ ρ i = w := Iff.rfl
@[simp] lemma satisfies_top (R : SetRel W W) (V : K → Set W) (ρ : N → W) (w : W) :
    (top : HyModalFormula K N).Satisfies R V ρ w := trivial
@[simp] lemma satisfies_bot (R : SetRel W W) (V : K → Set W) (ρ : N → W) (w : W) :
    ¬ (bot : HyModalFormula K N).Satisfies R V ρ w := id
@[simp] lemma satisfies_and (R : SetRel W W) (V : K → Set W) (ρ : N → W) (w : W)
    (φ ψ : HyModalFormula K N) :
    (φ.and ψ).Satisfies R V ρ w ↔ φ.Satisfies R V ρ w ∧ ψ.Satisfies R V ρ w := Iff.rfl
@[simp] lemma satisfies_or (R : SetRel W W) (V : K → Set W) (ρ : N → W) (w : W)
    (φ ψ : HyModalFormula K N) :
    (φ.or ψ).Satisfies R V ρ w ↔ φ.Satisfies R V ρ w ∨ ψ.Satisfies R V ρ w := Iff.rfl
@[simp] lemma satisfies_neg (R : SetRel W W) (V : K → Set W) (ρ : N → W) (w : W)
    (φ : HyModalFormula K N) :
    φ.neg.Satisfies R V ρ w ↔ ¬ φ.Satisfies R V ρ w := Iff.rfl
@[simp] lemma satisfies_box (R : SetRel W W) (V : K → Set W) (ρ : N → W) (w : W)
    (φ : HyModalFormula K N) :
    φ.box.Satisfies R V ρ w ↔ ∀ v : W, (w, v) ∈ R → φ.Satisfies R V ρ v := Iff.rfl
@[simp] lemma satisfies_dia (R : SetRel W W) (V : K → Set W) (ρ : N → W) (w : W)
    (φ : HyModalFormula K N) :
    φ.dia.Satisfies R V ρ w ↔ ∃ v : W, (w, v) ∈ R ∧ φ.Satisfies R V ρ v := Iff.rfl
@[simp] lemma satisfies_at (R : SetRel W W) (V : K → Set W) (ρ : N → W) (w : W) (i : N)
    (φ : HyModalFormula K N) :
    (HyModalFormula.at i φ).Satisfies R V ρ w ↔ φ.Satisfies R V ρ (ρ i) := Iff.rfl
@[simp] theorem satisfies_imp (R : SetRel W W) (V : K → Set W) (ρ : N → W) (w : W)
    (φ ψ : HyModalFormula K N) :
    (φ.imp ψ).Satisfies R V ρ w ↔ (φ.Satisfies R V ρ w → ψ.Satisfies R V ρ w) := by
  simp only [imp_def, satisfies_or, satisfies_neg, imp_iff_not_or]
@[simp] theorem satisfies_iff (R : SetRel W W) (V : K → Set W) (ρ : N → W) (w : W)
    (φ ψ : HyModalFormula K N) :
    (φ.iff ψ).Satisfies R V ρ w ↔ (φ.Satisfies R V ρ w ↔ ψ.Satisfies R V ρ w) := by
  simp only [iff_def, satisfies_and, satisfies_imp]
  exact iff_iff_implies_and_implies.symm

/-- Satisfaction of a substituted `HyModalFormula` equals satisfaction under `ρ ∘ σ`. -/
theorem satisfies_subst (R : SetRel W W) (V : K → Set W) (ρ : N → W) (σ : N → N) (w : W)
    (φ : HyModalFormula K N) :
    (φ.subst σ).Satisfies R V ρ w ↔ φ.Satisfies R V (ρ ∘ σ) w := by
  induction φ generalizing w with
  | var _ | nom _ | top | bot => rfl
  | and _ _ ih1 ih2 => simp [ih1 w, ih2 w]
  | or _ _ ih1 ih2 => simp [ih1 w, ih2 w]
  | neg _ ih => simp [ih w]
  | box _ ih =>
    simp only [subst_box, satisfies_box]
    exact forall₂_congr fun v _ ↦ ih v
  | dia _ ih =>
    simp only [subst_dia, satisfies_dia]
    exact exists_congr fun v ↦ and_congr_right fun _ ↦ ih v
  | «at» i _ ih =>
    simp only [subst_at, satisfies_at, Function.comp_apply]
    exact ih (ρ (σ i))

/-- Satisfaction depends on the nominal assignment `ρ` only on nominals occurring in `φ`. -/
theorem satisfies_congr_nom (R : SetRel W W) (V : K → Set W) {ρ₁ ρ₂ : N → W} {w : W}
    {φ : HyModalFormula K N} (h : ∀ j : N, φ.OccursNom j → ρ₁ j = ρ₂ j) :
    φ.Satisfies R V ρ₁ w ↔ φ.Satisfies R V ρ₂ w := by
  induction φ generalizing w with
  | var _ | top | bot => rfl
  | nom i => simp [h i rfl]
  | and _ _ ih1 ih2 =>
    simp [ih1 (fun j hj ↦ h j (Or.inl hj)), ih2 (fun j hj ↦ h j (Or.inr hj))]
  | or _ _ ih1 ih2 =>
    simp [ih1 (fun j hj ↦ h j (Or.inl hj)), ih2 (fun j hj ↦ h j (Or.inr hj))]
  | neg _ ih => simp [ih h]
  | box _ ih =>
    simp only [satisfies_box]
    exact forall₂_congr fun _ _ ↦ ih h
  | dia _ ih =>
    simp only [satisfies_dia]
    exact exists_congr fun _ ↦ and_congr_right fun _ ↦ ih h
  | «at» i _ ih =>
    simp only [satisfies_at, h i (Or.inl rfl)]
    exact ih (fun j hj ↦ h j (Or.inr hj))

/-- Hybrid model validity $(R, V, \rho) \models \varphi$. -/
@[expose, nolint defsWithUnderscore]
def ValidInModel (R : SetRel W W) (V : K → Set W) (ρ : N → W)
    (φ : HyModalFormula K N) : Prop :=
  ∀ w : W, φ.Satisfies R V ρ w

@[simp] theorem validInModel_iff {R : SetRel W W} {V : K → Set W} {ρ : N → W}
    {φ : HyModalFormula K N} :
    φ.ValidInModel R V ρ ↔ ∀ w : W, φ.Satisfies R V ρ w := Iff.rfl

/-- Hybrid frame validity $R \models \varphi$. -/
@[expose, nolint defsWithUnderscore]
def ValidOnFrame (R : SetRel W W) (φ : HyModalFormula K N) : Prop :=
  ∀ (V : K → Set W) (ρ : N → W), φ.ValidInModel R V ρ

@[simp] theorem validOnFrame_iff {R : SetRel W W} {φ : HyModalFormula K N} :
    φ.ValidOnFrame R ↔ ∀ (V : K → Set W) (ρ : N → W) (w : W), φ.Satisfies R V ρ w := Iff.rfl

end HyModalFormula

/-- Formulas of Hybrid BBI (**HyBBI**) over propositional variables `K` and nominals `N`. -/
inductive HyBBIFormula (K : Type u) (N : Type v) : Type (max u v)
  /-- Propositional variable $p_k$. -/
  | var (k : K) : HyBBIFormula K N
  /-- Nominal $i$. -/
  | nom (i : N) : HyBBIFormula K N
  /-- Additive truth $\top$. -/
  | top : HyBBIFormula K N
  /-- Additive falsum $\bot$. -/
  | bot : HyBBIFormula K N
  /-- Additive conjunction $\varphi \land \psi$. -/
  | and (φ ψ : HyBBIFormula K N) : HyBBIFormula K N
  /-- Additive disjunction $\varphi \lor \psi$. -/
  | or (φ ψ : HyBBIFormula K N) : HyBBIFormula K N
  /-- Classical negation $\neg \varphi$. -/
  | neg (φ : HyBBIFormula K N) : HyBBIFormula K N
  /-- Multiplicative unit $I$. -/
  | unitI : HyBBIFormula K N
  /-- Separating conjunction $\varphi * \psi$. -/
  | sepConj (φ ψ : HyBBIFormula K N) : HyBBIFormula K N
  /-- Magic wand $\varphi \mathrel{-\mkern-6mu*} \psi$. -/
  | magicWand (φ ψ : HyBBIFormula K N) : HyBBIFormula K N
  /-- Satisfaction operator $@_i \varphi$. -/
  | at (i : N) (φ : HyBBIFormula K N) : HyBBIFormula K N

namespace HyBBIFormula

/-- Default hybrid BBI formula $\top$. -/
@[nolint defsWithUnderscore]
instance instInhabited (K : Type u) (N : Type v) : Inhabited (HyBBIFormula K N) := ⟨.top⟩

/-- `HyBBIFormula K N` is nontrivial (`⊤ ≠ ⊥`). -/
instance instNontrivial (K : Type u) (N : Type v) : Nontrivial (HyBBIFormula K N) :=
  ⟨⟨.top, .bot, by rintro ⟨⟩⟩⟩

variable {K : Type u} {N : Type v} {M : Type w}

/-- Derived material implication $\varphi \to \psi := \neg \varphi \lor \psi$. -/
@[expose, nolint defsWithUnderscore]
def imp (φ ψ : HyBBIFormula K N) : HyBBIFormula K N := φ.neg.or ψ

/-- Definitional expansion of `HyBBIFormula.imp`. -/
lemma imp_def (φ ψ : HyBBIFormula K N) : φ.imp ψ = φ.neg.or ψ := rfl

/-- Derived biconditional
$\varphi \leftrightarrow \psi := (\varphi \to \psi) \land (\psi \to \varphi)$. -/
@[expose, nolint defsWithUnderscore]
def iff (φ ψ : HyBBIFormula K N) : HyBBIFormula K N := (φ.imp ψ).and (ψ.imp φ)

/-- Definitional expansion of `HyBBIFormula.iff`. -/
lemma iff_def (φ ψ : HyBBIFormula K N) : φ.iff ψ = (φ.imp ψ).and (ψ.imp φ) := rfl

/-- Septraction
$\varphi \mathrel{-\!\!\circledast} \psi := \neg(\varphi \mathrel{-\mkern-6mu*} \neg\psi)$. -/
@[expose, nolint defsWithUnderscore]
def septraction (φ ψ : HyBBIFormula K N) : HyBBIFormula K N :=
  (φ.magicWand ψ.neg).neg

/-- Definitional expansion of `HyBBIFormula.septraction`. -/
lemma septraction_def (φ ψ : HyBBIFormula K N) :
    φ.septraction ψ = (φ.magicWand ψ.neg).neg := rfl

/-- Occurrence predicate stating that nominal `j` appears anywhere in a `HyBBIFormula`. -/
@[expose, nolint defsWithUnderscore]
def OccursNom (j : N) : HyBBIFormula K N → Prop
  | .var _ | .top | .bot | .unitI => False
  | .nom i => j = i
  | .and φ ψ | .or φ ψ | .sepConj φ ψ | .magicWand φ ψ => φ.OccursNom j ∨ ψ.OccursNom j
  | .neg φ => φ.OccursNom j
  | .at i φ => j = i ∨ φ.OccursNom j

@[simp] lemma occursNom_var (j : N) (k : K) : ¬ (var k : HyBBIFormula K N).OccursNom j := id
@[simp] lemma occursNom_nom (j i : N) : (nom i : HyBBIFormula K N).OccursNom j ↔ j = i := Iff.rfl
@[simp] lemma occursNom_top (j : N) : ¬ (top : HyBBIFormula K N).OccursNom j := id
@[simp] lemma occursNom_bot (j : N) : ¬ (bot : HyBBIFormula K N).OccursNom j := id
@[simp] lemma occursNom_unitI (j : N) : ¬ (unitI : HyBBIFormula K N).OccursNom j := id
@[simp] lemma occursNom_and (j : N) (φ ψ : HyBBIFormula K N) :
    (φ.and ψ).OccursNom j ↔ φ.OccursNom j ∨ ψ.OccursNom j := Iff.rfl
@[simp] lemma occursNom_or (j : N) (φ ψ : HyBBIFormula K N) :
    (φ.or ψ).OccursNom j ↔ φ.OccursNom j ∨ ψ.OccursNom j := Iff.rfl
@[simp] lemma occursNom_neg (j : N) (φ : HyBBIFormula K N) :
    φ.neg.OccursNom j ↔ φ.OccursNom j := Iff.rfl
@[simp] lemma occursNom_sepConj (j : N) (φ ψ : HyBBIFormula K N) :
    (φ.sepConj ψ).OccursNom j ↔ φ.OccursNom j ∨ ψ.OccursNom j := Iff.rfl
@[simp] lemma occursNom_magicWand (j : N) (φ ψ : HyBBIFormula K N) :
    (φ.magicWand ψ).OccursNom j ↔ φ.OccursNom j ∨ ψ.OccursNom j := Iff.rfl
@[simp] lemma occursNom_at (j i : N) (φ : HyBBIFormula K N) :
    (HyBBIFormula.at i φ).OccursNom j ↔ j = i ∨ φ.OccursNom j := Iff.rfl
@[simp] lemma occursNom_imp (j : N) (φ ψ : HyBBIFormula K N) :
    (φ.imp ψ).OccursNom j ↔ φ.OccursNom j ∨ ψ.OccursNom j := Iff.rfl
@[simp] lemma occursNom_septraction (j : N) (φ ψ : HyBBIFormula K N) :
    (φ.septraction ψ).OccursNom j ↔ φ.OccursNom j ∨ ψ.OccursNom j := Iff.rfl

/-- The set of nominals occurring in any `HyBBIFormula` is finite. -/
theorem finite_occursNom (φ : HyBBIFormula K N) : {j : N | φ.OccursNom j}.Finite := by
  induction φ with
  | var _ | top | bot | unitI => exact Set.finite_empty
  | nom i => exact Set.finite_singleton i
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | sepConj _ _ ih1 ih2 | magicWand _ _ ih1 ih2 =>
    exact ih1.union ih2
  | neg _ ih => exact ih
  | «at» i _ ih => exact (Set.finite_singleton i).union ih

/-- Uniform nominal renaming $\varphi^\sigma$ on `HyBBIFormula K N`. -/
@[expose, nolint defsWithUnderscore]
def subst (σ : N → N) : HyBBIFormula K N → HyBBIFormula K N
  | .var k => .var k
  | .nom i => .nom (σ i)
  | .top => .top
  | .bot => .bot
  | .and φ ψ => (φ.subst σ).and (ψ.subst σ)
  | .or φ ψ => (φ.subst σ).or (ψ.subst σ)
  | .neg φ => (φ.subst σ).neg
  | .unitI => .unitI
  | .sepConj φ ψ => (φ.subst σ).sepConj (ψ.subst σ)
  | .magicWand φ ψ => (φ.subst σ).magicWand (ψ.subst σ)
  | .at i φ => .at (σ i) (φ.subst σ)

@[simp] lemma subst_var (σ : N → N) (k : K) : (var k : HyBBIFormula K N).subst σ = .var k := rfl
@[simp] lemma subst_nom (σ : N → N) (i : N) :
    (nom i : HyBBIFormula K N).subst σ = .nom (σ i) := rfl
@[simp] lemma subst_top (σ : N → N) : (top : HyBBIFormula K N).subst σ = .top := rfl
@[simp] lemma subst_bot (σ : N → N) : (bot : HyBBIFormula K N).subst σ = .bot := rfl
@[simp] lemma subst_unitI (σ : N → N) : (unitI : HyBBIFormula K N).subst σ = .unitI := rfl
@[simp] lemma subst_and (σ : N → N) (φ ψ : HyBBIFormula K N) :
    (φ.and ψ).subst σ = (φ.subst σ).and (ψ.subst σ) := rfl
@[simp] lemma subst_or (σ : N → N) (φ ψ : HyBBIFormula K N) :
    (φ.or ψ).subst σ = (φ.subst σ).or (ψ.subst σ) := rfl
@[simp] lemma subst_neg (σ : N → N) (φ : HyBBIFormula K N) :
    φ.neg.subst σ = (φ.subst σ).neg := rfl
@[simp] lemma subst_sepConj (σ : N → N) (φ ψ : HyBBIFormula K N) :
    (φ.sepConj ψ).subst σ = (φ.subst σ).sepConj (ψ.subst σ) := rfl
@[simp] lemma subst_magicWand (σ : N → N) (φ ψ : HyBBIFormula K N) :
    (φ.magicWand ψ).subst σ = (φ.subst σ).magicWand (ψ.subst σ) := rfl
@[simp] lemma subst_at (σ : N → N) (i : N) (φ : HyBBIFormula K N) :
    (HyBBIFormula.at i φ).subst σ = .at (σ i) (φ.subst σ) := rfl
@[simp] lemma subst_imp (σ : N → N) (φ ψ : HyBBIFormula K N) :
    (φ.imp ψ).subst σ = (φ.subst σ).imp (ψ.subst σ) := rfl
@[simp] lemma subst_septraction (σ : N → N) (φ ψ : HyBBIFormula K N) :
    (φ.septraction ψ).subst σ = (φ.subst σ).septraction (ψ.subst σ) := rfl

/-- Hybrid BBI forcing relation $r \Vdash_\rho \varphi$ in a hybrid resource model
$(F, v, \rho)$. -/
@[expose, nolint defsWithUnderscore]
def Forces (F : ResourceFrame M) (v : K → Set M) (ρ : N → M) :
    M → HyBBIFormula K N → Prop
  | r, .var k => r ∈ v k
  | r, .nom i => ρ i = r
  | _, .top => True
  | _, .bot => False
  | r, .and φ ψ => φ.Forces F v ρ r ∧ ψ.Forces F v ρ r
  | r, .or φ ψ => φ.Forces F v ρ r ∨ ψ.Forces F v ρ r
  | r, .neg φ => ¬ φ.Forces F v ρ r
  | r, .unitI => r = F.e
  | r, .sepConj φ ψ => ∃ r₁ r₂ : M, F.rel r₁ r₂ r ∧ φ.Forces F v ρ r₁ ∧ ψ.Forces F v ρ r₂
  | r, .magicWand φ ψ => ∀ r₁ r₂ : M, F.rel r r₁ r₂ → φ.Forces F v ρ r₁ → ψ.Forces F v ρ r₂
  | _, .at i φ => φ.Forces F v ρ (ρ i)

@[simp] lemma forces_var (F : ResourceFrame M) (v : K → Set M) (ρ : N → M) (r : M) (k : K) :
    (var k : HyBBIFormula K N).Forces F v ρ r ↔ r ∈ v k :=
  @Iff.rfl ((var k : HyBBIFormula K N).Forces F v ρ r)
@[simp] lemma forces_nom (F : ResourceFrame M) (v : K → Set M) (ρ : N → M) (r : M) (i : N) :
    (nom i : HyBBIFormula K N).Forces F v ρ r ↔ ρ i = r :=
  @Iff.rfl ((nom i : HyBBIFormula K N).Forces F v ρ r)
@[simp] lemma forces_top (F : ResourceFrame M) (v : K → Set M) (ρ : N → M) (r : M) :
    (top : HyBBIFormula K N).Forces F v ρ r :=
  (trivial : (top : HyBBIFormula K N).Forces F v ρ r)
@[simp] lemma forces_bot (F : ResourceFrame M) (v : K → Set M) (ρ : N → M) (r : M) :
    ¬ (bot : HyBBIFormula K N).Forces F v ρ r :=
  (id : ¬ (bot : HyBBIFormula K N).Forces F v ρ r)
@[simp] lemma forces_and (F : ResourceFrame M) (v : K → Set M) (ρ : N → M) (r : M)
    (φ ψ : HyBBIFormula K N) :
    (φ.and ψ).Forces F v ρ r ↔ φ.Forces F v ρ r ∧ ψ.Forces F v ρ r :=
  @Iff.rfl ((φ.and ψ).Forces F v ρ r)
@[simp] lemma forces_or (F : ResourceFrame M) (v : K → Set M) (ρ : N → M) (r : M)
    (φ ψ : HyBBIFormula K N) :
    (φ.or ψ).Forces F v ρ r ↔ φ.Forces F v ρ r ∨ ψ.Forces F v ρ r :=
  @Iff.rfl ((φ.or ψ).Forces F v ρ r)
@[simp] lemma forces_neg (F : ResourceFrame M) (v : K → Set M) (ρ : N → M) (r : M)
    (φ : HyBBIFormula K N) :
    φ.neg.Forces F v ρ r ↔ ¬ φ.Forces F v ρ r :=
  @Iff.rfl (φ.neg.Forces F v ρ r)
@[simp] lemma forces_unitI (F : ResourceFrame M) (v : K → Set M) (ρ : N → M) (r : M) :
    (unitI : HyBBIFormula K N).Forces F v ρ r ↔ r = F.e :=
  @Iff.rfl ((unitI : HyBBIFormula K N).Forces F v ρ r)
@[simp] lemma forces_sepConj (F : ResourceFrame M) (v : K → Set M) (ρ : N → M) (r : M)
    (φ ψ : HyBBIFormula K N) :
    (φ.sepConj ψ).Forces F v ρ r ↔
      ∃ r₁ r₂ : M, F.rel r₁ r₂ r ∧ φ.Forces F v ρ r₁ ∧ ψ.Forces F v ρ r₂ :=
  @Iff.rfl ((φ.sepConj ψ).Forces F v ρ r)
@[simp] lemma forces_magicWand (F : ResourceFrame M) (v : K → Set M) (ρ : N → M) (r : M)
    (φ ψ : HyBBIFormula K N) :
    (φ.magicWand ψ).Forces F v ρ r ↔
      ∀ r₁ r₂ : M, F.rel r r₁ r₂ → φ.Forces F v ρ r₁ → ψ.Forces F v ρ r₂ :=
  @Iff.rfl ((φ.magicWand ψ).Forces F v ρ r)
@[simp] lemma forces_at (F : ResourceFrame M) (v : K → Set M) (ρ : N → M) (r : M) (i : N)
    (φ : HyBBIFormula K N) :
    (HyBBIFormula.at i φ).Forces F v ρ r ↔ φ.Forces F v ρ (ρ i) :=
  @Iff.rfl ((HyBBIFormula.at i φ).Forces F v ρ r)
@[simp] theorem forces_imp (F : ResourceFrame M) (v : K → Set M) (ρ : N → M) (r : M)
    (φ ψ : HyBBIFormula K N) :
    (φ.imp ψ).Forces F v ρ r ↔ (φ.Forces F v ρ r → ψ.Forces F v ρ r) := by
  simp only [imp_def, forces_or, forces_neg, imp_iff_not_or]
@[simp] theorem forces_iff (F : ResourceFrame M) (v : K → Set M) (ρ : N → M) (r : M)
    (φ ψ : HyBBIFormula K N) :
    (φ.iff ψ).Forces F v ρ r ↔ (φ.Forces F v ρ r ↔ ψ.Forces F v ρ r) := by
  simp only [iff_def, forces_and, forces_imp]
  exact iff_iff_implies_and_implies.symm
@[simp] theorem forces_septraction (F : ResourceFrame M) (v : K → Set M) (ρ : N → M) (r : M)
    (φ ψ : HyBBIFormula K N) :
    (φ.septraction ψ).Forces F v ρ r ↔
      ∃ r₁ r₂ : M, F.rel r r₁ r₂ ∧ φ.Forces F v ρ r₁ ∧ ψ.Forces F v ρ r₂ := by
  simp only [septraction_def, forces_neg, forces_magicWand]
  push Not
  rfl

/-- Forcing of a substituted `HyBBIFormula` equals forcing under `ρ ∘ σ`. -/
theorem forces_subst (F : ResourceFrame M) (v : K → Set M) (ρ : N → M) (σ : N → N) (r : M)
    (φ : HyBBIFormula K N) :
    (φ.subst σ).Forces F v ρ r ↔ φ.Forces F v (ρ ∘ σ) r := by
  induction φ generalizing r with
  | var _ | nom _ | top | bot | unitI => rfl
  | and _ _ ih1 ih2 => simp [ih1 r, ih2 r]
  | or _ _ ih1 ih2 => simp [ih1 r, ih2 r]
  | neg _ ih => simp [ih r]
  | sepConj _ _ ih1 ih2 =>
    simp only [subst_sepConj, forces_sepConj]
    exact exists_congr fun r₁ ↦ exists_congr fun r₂ ↦
      and_congr_right fun _ ↦ and_congr (ih1 r₁) (ih2 r₂)
  | magicWand _ _ ih1 ih2 =>
    simp only [subst_magicWand, forces_magicWand]
    exact forall₃_congr fun r₁ r₂ _ ↦ imp_congr (ih1 r₁) (ih2 r₂)
  | «at» i _ ih =>
    simp only [subst_at, forces_at, Function.comp_apply]
    exact ih (ρ (σ i))

/-- Forcing depends on the nominal assignment `ρ` only on nominals occurring in `φ`. -/
theorem forces_congr_nom (F : ResourceFrame M) (v : K → Set M) {ρ₁ ρ₂ : N → M} {r : M}
    {φ : HyBBIFormula K N} (h : ∀ j : N, φ.OccursNom j → ρ₁ j = ρ₂ j) :
    φ.Forces F v ρ₁ r ↔ φ.Forces F v ρ₂ r := by
  induction φ generalizing r with
  | var _ | top | bot | unitI => rfl
  | nom i => simp [h i rfl]
  | and _ _ ih1 ih2 =>
    simp [ih1 (fun j hj ↦ h j (Or.inl hj)), ih2 (fun j hj ↦ h j (Or.inr hj))]
  | or _ _ ih1 ih2 =>
    simp [ih1 (fun j hj ↦ h j (Or.inl hj)), ih2 (fun j hj ↦ h j (Or.inr hj))]
  | neg _ ih => simp [ih h]
  | sepConj _ _ ih1 ih2 =>
    simp only [forces_sepConj]
    exact exists_congr fun _ ↦ exists_congr fun _ ↦
      and_congr_right fun _ ↦
        and_congr (ih1 (fun j hj ↦ h j (Or.inl hj))) (ih2 (fun j hj ↦ h j (Or.inr hj)))
  | magicWand _ _ ih1 ih2 =>
    simp only [forces_magicWand]
    exact forall₃_congr fun _ _ _ ↦
      imp_congr (ih1 (fun j hj ↦ h j (Or.inl hj))) (ih2 (fun j hj ↦ h j (Or.inr hj)))
  | «at» i _ ih =>
    simp only [forces_at, h i (Or.inl rfl)]
    exact ih (fun j hj ↦ h j (Or.inr hj))

/-- Hybrid resource model validity $(F, v, \rho) \models \varphi$. -/
@[expose, nolint defsWithUnderscore]
def ValidInModel (F : ResourceFrame M) (v : K → Set M) (ρ : N → M)
    (φ : HyBBIFormula K N) : Prop :=
  ∀ r : M, φ.Forces F v ρ r

@[simp] theorem validInModel_iff {F : ResourceFrame M} {v : K → Set M} {ρ : N → M}
    {φ : HyBBIFormula K N} :
    φ.ValidInModel F v ρ ↔ ∀ r : M, φ.Forces F v ρ r := Iff.rfl

/-- Hybrid resource frame validity $F \models \varphi$. -/
@[expose, nolint defsWithUnderscore]
def ValidOnFrame (F : ResourceFrame M) (φ : HyBBIFormula K N) : Prop :=
  ∀ (v : K → Set M) (ρ : N → M), φ.ValidInModel F v ρ

@[simp] theorem validOnFrame_iff {F : ResourceFrame M} {φ : HyBBIFormula K N} :
    φ.ValidOnFrame F ↔ ∀ (v : K → Set M) (ρ : N → M) (r : M), φ.Forces F v ρ r := Iff.rfl

end HyBBIFormula

/-- Formulas of the binder hybrid modal language $\mathcal{H}(@, \downarrow)$. -/
inductive HyBindModalFormula (K : Type u) (N : Type v) : Type (max u v)
  /-- Propositional variable $p_k$. -/
  | var (k : K) : HyBindModalFormula K N
  /-- Nominal $i$. -/
  | nom (i : N) : HyBindModalFormula K N
  /-- Truth constant $\top$. -/
  | top : HyBindModalFormula K N
  /-- Falsum constant $\bot$. -/
  | bot : HyBindModalFormula K N
  /-- Conjunction $\varphi \land \psi$. -/
  | and (φ ψ : HyBindModalFormula K N) : HyBindModalFormula K N
  /-- Disjunction $\varphi \lor \psi$. -/
  | or (φ ψ : HyBindModalFormula K N) : HyBindModalFormula K N
  /-- Classical negation $\neg \varphi$. -/
  | neg (φ : HyBindModalFormula K N) : HyBindModalFormula K N
  /-- Necessity $\Box \varphi$. -/
  | box (φ : HyBindModalFormula K N) : HyBindModalFormula K N
  /-- Possibility $\Diamond \varphi$. -/
  | dia (φ : HyBindModalFormula K N) : HyBindModalFormula K N
  /-- Satisfaction operator $@_i \varphi$. -/
  | at (i : N) (φ : HyBindModalFormula K N) : HyBindModalFormula K N
  /-- Downarrow binder $\downarrow i. \varphi$. -/
  | bind (i : N) (φ : HyBindModalFormula K N) : HyBindModalFormula K N

namespace HyBindModalFormula

/-- Default binder hybrid modal formula $\top$. -/
@[nolint defsWithUnderscore]
instance instInhabited (K : Type u) (N : Type v) : Inhabited (HyBindModalFormula K N) := ⟨.top⟩

/-- `HyBindModalFormula K N` is nontrivial (`⊤ ≠ ⊥`). -/
instance instNontrivial (K : Type u) (N : Type v) : Nontrivial (HyBindModalFormula K N) :=
  ⟨⟨.top, .bot, by rintro ⟨⟩⟩⟩

variable {K : Type u} {N : Type v} {W : Type w}

/-- Derived material implication $\varphi \to \psi := \neg \varphi \lor \psi$. -/
@[expose, nolint defsWithUnderscore]
def imp (φ ψ : HyBindModalFormula K N) : HyBindModalFormula K N := φ.neg.or ψ

/-- Definitional expansion of `HyBindModalFormula.imp`. -/
lemma imp_def (φ ψ : HyBindModalFormula K N) : φ.imp ψ = φ.neg.or ψ := rfl

/-- Hybrid Kripke satisfaction with the downarrow binder $\downarrow i. \varphi$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def Satisfies (R : SetRel W W) (V : K → Set W) :
    (N → W) → W → HyBindModalFormula K N → Prop
  | _, w, .var k => w ∈ V k
  | ρ, w, .nom i => ρ i = w
  | _, _, .top => True
  | _, _, .bot => False
  | ρ, w, .and φ ψ => φ.Satisfies R V ρ w ∧ ψ.Satisfies R V ρ w
  | ρ, w, .or φ ψ => φ.Satisfies R V ρ w ∨ ψ.Satisfies R V ρ w
  | ρ, w, .neg φ => ¬ φ.Satisfies R V ρ w
  | ρ, w, .box φ => ∀ v : W, (w, v) ∈ R → φ.Satisfies R V ρ v
  | ρ, w, .dia φ => ∃ v : W, (w, v) ∈ R ∧ φ.Satisfies R V ρ v
  | ρ, _, .at i φ => φ.Satisfies R V ρ (ρ i)
  | ρ, w, .bind i φ =>
      have := Classical.decEq N
      φ.Satisfies R V (Function.update ρ i w) w

@[simp] lemma satisfies_var (R : SetRel W W) (V : K → Set W) (ρ : N → W) (w : W) (k : K) :
    (var k : HyBindModalFormula K N).Satisfies R V ρ w ↔ w ∈ V k := Iff.rfl
@[simp] lemma satisfies_nom (R : SetRel W W) (V : K → Set W) (ρ : N → W) (w : W) (i : N) :
    (nom i : HyBindModalFormula K N).Satisfies R V ρ w ↔ ρ i = w := Iff.rfl
@[simp] lemma satisfies_top (R : SetRel W W) (V : K → Set W) (ρ : N → W) (w : W) :
    (top : HyBindModalFormula K N).Satisfies R V ρ w := trivial
@[simp] lemma satisfies_bot (R : SetRel W W) (V : K → Set W) (ρ : N → W) (w : W) :
    ¬ (bot : HyBindModalFormula K N).Satisfies R V ρ w := id
@[simp] lemma satisfies_and (R : SetRel W W) (V : K → Set W) (ρ : N → W) (w : W)
    (φ ψ : HyBindModalFormula K N) :
    (φ.and ψ).Satisfies R V ρ w ↔ φ.Satisfies R V ρ w ∧ ψ.Satisfies R V ρ w := Iff.rfl
@[simp] lemma satisfies_or (R : SetRel W W) (V : K → Set W) (ρ : N → W) (w : W)
    (φ ψ : HyBindModalFormula K N) :
    (φ.or ψ).Satisfies R V ρ w ↔ φ.Satisfies R V ρ w ∨ ψ.Satisfies R V ρ w := Iff.rfl
@[simp] lemma satisfies_neg (R : SetRel W W) (V : K → Set W) (ρ : N → W) (w : W)
    (φ : HyBindModalFormula K N) :
    φ.neg.Satisfies R V ρ w ↔ ¬ φ.Satisfies R V ρ w := Iff.rfl
@[simp] lemma satisfies_box (R : SetRel W W) (V : K → Set W) (ρ : N → W) (w : W)
    (φ : HyBindModalFormula K N) :
    φ.box.Satisfies R V ρ w ↔ ∀ v : W, (w, v) ∈ R → φ.Satisfies R V ρ v := Iff.rfl
@[simp] lemma satisfies_dia (R : SetRel W W) (V : K → Set W) (ρ : N → W) (w : W)
    (φ : HyBindModalFormula K N) :
    φ.dia.Satisfies R V ρ w ↔ ∃ v : W, (w, v) ∈ R ∧ φ.Satisfies R V ρ v := Iff.rfl
@[simp] lemma satisfies_at (R : SetRel W W) (V : K → Set W) (ρ : N → W) (w : W) (i : N)
    (φ : HyBindModalFormula K N) :
    (HyBindModalFormula.at i φ).Satisfies R V ρ w ↔ φ.Satisfies R V ρ (ρ i) := Iff.rfl
@[simp] lemma satisfies_bind [DecidableEq N] (R : SetRel W W) (V : K → Set W) (ρ : N → W)
    (w : W) (i : N) (φ : HyBindModalFormula K N) :
    (bind i φ).Satisfies R V ρ w ↔ φ.Satisfies R V (Function.update ρ i w) w := by
  change φ.Satisfies R V (@Function.update _ _ (Classical.decEq N) ρ i w) w ↔ _
  rw [Subsingleton.elim (Classical.decEq N) ‹DecidableEq N›]

@[simp] theorem satisfies_imp (R : SetRel W W) (V : K → Set W) (ρ : N → W) (w : W)
    (φ ψ : HyBindModalFormula K N) :
    (φ.imp ψ).Satisfies R V ρ w ↔ (φ.Satisfies R V ρ w → ψ.Satisfies R V ρ w) := by
  simp only [imp_def, satisfies_or, satisfies_neg, imp_iff_not_or]

end HyBindModalFormula

/-- Formulas of Hybrid BBI with downarrow binder $\mathbf{HyBBI}(\downarrow)$. -/
inductive HyBindBBIFormula (K : Type u) (N : Type v) : Type (max u v)
  /-- Propositional variable $p_k$. -/
  | var (k : K) : HyBindBBIFormula K N
  /-- Nominal $i$. -/
  | nom (i : N) : HyBindBBIFormula K N
  /-- Additive truth $\top$. -/
  | top : HyBindBBIFormula K N
  /-- Additive falsum $\bot$. -/
  | bot : HyBindBBIFormula K N
  /-- Additive conjunction $\varphi \land \psi$. -/
  | and (φ ψ : HyBindBBIFormula K N) : HyBindBBIFormula K N
  /-- Additive disjunction $\varphi \lor \psi$. -/
  | or (φ ψ : HyBindBBIFormula K N) : HyBindBBIFormula K N
  /-- Classical negation $\neg \varphi$. -/
  | neg (φ : HyBindBBIFormula K N) : HyBindBBIFormula K N
  /-- Multiplicative unit $I$. -/
  | unitI : HyBindBBIFormula K N
  /-- Separating conjunction $\varphi * \psi$. -/
  | sepConj (φ ψ : HyBindBBIFormula K N) : HyBindBBIFormula K N
  /-- Magic wand $\varphi \mathrel{-\mkern-6mu*} \psi$. -/
  | magicWand (φ ψ : HyBindBBIFormula K N) : HyBindBBIFormula K N
  /-- Satisfaction operator $@_i \varphi$. -/
  | at (i : N) (φ : HyBindBBIFormula K N) : HyBindBBIFormula K N
  /-- Downarrow binder $\downarrow i. \varphi$. -/
  | bind (i : N) (φ : HyBindBBIFormula K N) : HyBindBBIFormula K N

namespace HyBindBBIFormula

/-- Default binder hybrid BBI formula $\top$. -/
@[nolint defsWithUnderscore]
instance instInhabited (K : Type u) (N : Type v) : Inhabited (HyBindBBIFormula K N) := ⟨.top⟩

/-- `HyBindBBIFormula K N` is nontrivial (`⊤ ≠ ⊥`). -/
instance instNontrivial (K : Type u) (N : Type v) : Nontrivial (HyBindBBIFormula K N) :=
  ⟨⟨.top, .bot, by rintro ⟨⟩⟩⟩

variable {K : Type u} {N : Type v} {M : Type w}

/-- Derived material implication $\varphi \to \psi := \neg \varphi \lor \psi$. -/
@[expose, nolint defsWithUnderscore]
def imp (φ ψ : HyBindBBIFormula K N) : HyBindBBIFormula K N := φ.neg.or ψ

/-- Definitional expansion of `HyBindBBIFormula.imp`. -/
lemma imp_def (φ ψ : HyBindBBIFormula K N) : φ.imp ψ = φ.neg.or ψ := rfl

/-- Septraction
$\varphi \mathrel{-\!\!\circledast} \psi := \neg(\varphi \mathrel{-\mkern-6mu*} \neg\psi)$. -/
@[expose, nolint defsWithUnderscore]
def septraction (φ ψ : HyBindBBIFormula K N) : HyBindBBIFormula K N :=
  (φ.magicWand ψ.neg).neg

/-- Definitional expansion of `HyBindBBIFormula.septraction`. -/
lemma septraction_def (φ ψ : HyBindBBIFormula K N) :
    φ.septraction ψ = (φ.magicWand ψ.neg).neg := rfl

/-- Hybrid BBI forcing with the downarrow binder $\downarrow i. \varphi$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def Forces (F : ResourceFrame M) (v : K → Set M) :
    (N → M) → M → HyBindBBIFormula K N → Prop
  | _, r, .var k => r ∈ v k
  | ρ, r, .nom i => ρ i = r
  | _, _, .top => True
  | _, _, .bot => False
  | ρ, r, .and φ ψ => φ.Forces F v ρ r ∧ ψ.Forces F v ρ r
  | ρ, r, .or φ ψ => φ.Forces F v ρ r ∨ ψ.Forces F v ρ r
  | ρ, r, .neg φ => ¬ φ.Forces F v ρ r
  | _, r, .unitI => r = F.e
  | ρ, r, .sepConj φ ψ => ∃ r₁ r₂ : M, F.rel r₁ r₂ r ∧ φ.Forces F v ρ r₁ ∧ ψ.Forces F v ρ r₂
  | ρ, r, .magicWand φ ψ =>
      ∀ r₁ r₂ : M, F.rel r r₁ r₂ → φ.Forces F v ρ r₁ → ψ.Forces F v ρ r₂
  | ρ, _, .at i φ => φ.Forces F v ρ (ρ i)
  | ρ, r, .bind i φ =>
      have := Classical.decEq N
      φ.Forces F v (Function.update ρ i r) r

@[simp] lemma forces_var (F : ResourceFrame M) (v : K → Set M) (ρ : N → M) (r : M) (k : K) :
    (var k : HyBindBBIFormula K N).Forces F v ρ r ↔ r ∈ v k :=
  @Iff.rfl ((var k : HyBindBBIFormula K N).Forces F v ρ r)
@[simp] lemma forces_nom (F : ResourceFrame M) (v : K → Set M) (ρ : N → M) (r : M) (i : N) :
    (nom i : HyBindBBIFormula K N).Forces F v ρ r ↔ ρ i = r :=
  @Iff.rfl ((nom i : HyBindBBIFormula K N).Forces F v ρ r)
@[simp] lemma forces_top (F : ResourceFrame M) (v : K → Set M) (ρ : N → M) (r : M) :
    (top : HyBindBBIFormula K N).Forces F v ρ r :=
  (trivial : (top : HyBindBBIFormula K N).Forces F v ρ r)
@[simp] lemma forces_bot (F : ResourceFrame M) (v : K → Set M) (ρ : N → M) (r : M) :
    ¬ (bot : HyBindBBIFormula K N).Forces F v ρ r :=
  (id : ¬ (bot : HyBindBBIFormula K N).Forces F v ρ r)
@[simp] lemma forces_and (F : ResourceFrame M) (v : K → Set M) (ρ : N → M) (r : M)
    (φ ψ : HyBindBBIFormula K N) :
    (φ.and ψ).Forces F v ρ r ↔ φ.Forces F v ρ r ∧ ψ.Forces F v ρ r :=
  @Iff.rfl ((φ.and ψ).Forces F v ρ r)
@[simp] lemma forces_or (F : ResourceFrame M) (v : K → Set M) (ρ : N → M) (r : M)
    (φ ψ : HyBindBBIFormula K N) :
    (φ.or ψ).Forces F v ρ r ↔ φ.Forces F v ρ r ∨ ψ.Forces F v ρ r :=
  @Iff.rfl ((φ.or ψ).Forces F v ρ r)
@[simp] lemma forces_neg (F : ResourceFrame M) (v : K → Set M) (ρ : N → M) (r : M)
    (φ : HyBindBBIFormula K N) :
    φ.neg.Forces F v ρ r ↔ ¬ φ.Forces F v ρ r :=
  @Iff.rfl (φ.neg.Forces F v ρ r)
@[simp] lemma forces_unitI (F : ResourceFrame M) (v : K → Set M) (ρ : N → M) (r : M) :
    (unitI : HyBindBBIFormula K N).Forces F v ρ r ↔ r = F.e :=
  @Iff.rfl ((unitI : HyBindBBIFormula K N).Forces F v ρ r)
@[simp] lemma forces_sepConj (F : ResourceFrame M) (v : K → Set M) (ρ : N → M) (r : M)
    (φ ψ : HyBindBBIFormula K N) :
    (φ.sepConj ψ).Forces F v ρ r ↔
      ∃ r₁ r₂ : M, F.rel r₁ r₂ r ∧ φ.Forces F v ρ r₁ ∧ ψ.Forces F v ρ r₂ :=
  @Iff.rfl ((φ.sepConj ψ).Forces F v ρ r)
@[simp] lemma forces_magicWand (F : ResourceFrame M) (v : K → Set M) (ρ : N → M) (r : M)
    (φ ψ : HyBindBBIFormula K N) :
    (φ.magicWand ψ).Forces F v ρ r ↔
      ∀ r₁ r₂ : M, F.rel r r₁ r₂ → φ.Forces F v ρ r₁ → ψ.Forces F v ρ r₂ :=
  @Iff.rfl ((φ.magicWand ψ).Forces F v ρ r)
@[simp] lemma forces_at (F : ResourceFrame M) (v : K → Set M) (ρ : N → M) (r : M) (i : N)
    (φ : HyBindBBIFormula K N) :
    (HyBindBBIFormula.at i φ).Forces F v ρ r ↔ φ.Forces F v ρ (ρ i) :=
  @Iff.rfl ((HyBindBBIFormula.at i φ).Forces F v ρ r)
@[simp] lemma forces_bind [DecidableEq N] (F : ResourceFrame M) (v : K → Set M) (ρ : N → M)
    (r : M) (i : N) (φ : HyBindBBIFormula K N) :
    (bind i φ).Forces F v ρ r ↔ φ.Forces F v (Function.update ρ i r) r := by
  change φ.Forces F v (@Function.update _ _ (Classical.decEq N) ρ i r) r ↔ _
  rw [Subsingleton.elim (Classical.decEq N) ‹DecidableEq N›]

@[simp] theorem forces_imp (F : ResourceFrame M) (v : K → Set M) (ρ : N → M) (r : M)
    (φ ψ : HyBindBBIFormula K N) :
    (φ.imp ψ).Forces F v ρ r ↔ (φ.Forces F v ρ r → ψ.Forces F v ρ r) := by
  simp only [imp_def, forces_or, forces_neg, imp_iff_not_or]

@[simp] theorem forces_septraction (F : ResourceFrame M) (v : K → Set M) (ρ : N → M) (r : M)
    (φ ψ : HyBindBBIFormula K N) :
    (φ.septraction ψ).Forces F v ρ r ↔
      ∃ r₁ r₂ : M, F.rel r r₁ r₂ ∧ φ.Forces F v ρ r₁ ∧ ψ.Forces F v ρ r₂ := by
  simp only [septraction_def, forces_neg, forces_magicWand]
  push Not
  rfl

end HyBindBBIFormula

end HybridSyntaxAndSemantics

section HybridCalculi

/-- If `σ` fixes every nominal occurring in `φ : HyBBIFormula K N`, then `φ.subst σ = φ`. -/
theorem HyBBIFormula.subst_eq_self_of_occursNom {K : Type u} {N : Type v} {σ : N → N}
    {φ : HyBBIFormula K N} (h : ∀ j : N, φ.OccursNom j → σ j = j) : φ.subst σ = φ := by
  induction φ with
  | var _ | top | bot | unitI => rfl
  | nom i => simp only [HyBBIFormula.subst_nom, h i rfl]
  | and _ _ ih1 ih2 =>
    simp only [HyBBIFormula.subst_and,
      ih1 (fun j hj ↦ h j (Or.inl hj)), ih2 (fun j hj ↦ h j (Or.inr hj))]
  | or _ _ ih1 ih2 =>
    simp only [HyBBIFormula.subst_or,
      ih1 (fun j hj ↦ h j (Or.inl hj)), ih2 (fun j hj ↦ h j (Or.inr hj))]
  | neg _ ih => simp only [HyBBIFormula.subst_neg, ih h]
  | sepConj _ _ ih1 ih2 =>
    simp only [HyBBIFormula.subst_sepConj,
      ih1 (fun j hj ↦ h j (Or.inl hj)), ih2 (fun j hj ↦ h j (Or.inr hj))]
  | magicWand _ _ ih1 ih2 =>
    simp only [HyBBIFormula.subst_magicWand,
      ih1 (fun j hj ↦ h j (Or.inl hj)), ih2 (fun j hj ↦ h j (Or.inr hj))]
  | «at» i _ ih =>
    simp only [HyBBIFormula.subst_at, h i (Or.inl rfl), ih (fun j hj ↦ h j (Or.inr hj))]

/-- Axiomatic Hybrid S4 Hilbert system (`HyS4 + Ax`) over propositional variables `K` and nominals
`N`. -/
inductive HyS4ExtDerives {K : Type u} {N : Type v} (Ax : Set (HyModalFormula K N)) :
    HyModalFormula K N → Prop
  /-- Classical propositional axiom schema. -/
  | cpc {φ : HyModalFormula K N} :
      ClassicalAxiom .top .bot .neg .and .or φ → HyS4ExtDerives Ax φ
  /-- Extra axiom membership $\varphi \in Ax$. -/
  | ax_mem {φ : HyModalFormula K N} : φ ∈ Ax → HyS4ExtDerives Ax φ
  /-- Axiom 1: $\Box(\alpha \to \beta) \to (\Box\alpha \to \Box\beta)$. -/
  | axK (α β : HyModalFormula K N) :
      HyS4ExtDerives Ax ((α.imp β).box.imp (α.box.imp β.box))
  /-- Forward diamond-box duality $\Diamond\alpha \to \neg\Box\neg\alpha$. -/
  | axDia_mp (α : HyModalFormula K N) : HyS4ExtDerives Ax (α.dia.imp α.neg.box.neg)
  /-- Converse diamond-box duality $\neg\Box\neg\alpha \to \Diamond\alpha$. -/
  | axDia_mpr (α : HyModalFormula K N) : HyS4ExtDerives Ax (α.neg.box.neg.imp α.dia)
  /-- Axiom 2: $@_i(\alpha \to \beta) \to (@_i\alpha \to @_i\beta)$. -/
  | axAtK (i : N) (α β : HyModalFormula K N) :
      HyS4ExtDerives Ax ((HyModalFormula.at i (α.imp β)).imp
        ((HyModalFormula.at i α).imp (.at i β)))
  /-- Axiom 3: $@_i\alpha \leftrightarrow \neg @_i\neg\alpha$. -/
  | axAtNeg (i : N) (α : HyModalFormula K N) :
      HyS4ExtDerives Ax (HyModalFormula.iff (.at i α) (HyModalFormula.at i α.neg).neg)
  /-- Axiom 4: $@_i i$. -/
  | axAtSelf (i : N) : HyS4ExtDerives Ax (.at i (.nom i))
  /-- Axiom 5: $@_i @_j \alpha \leftrightarrow @_j \alpha$. -/
  | axAtIdemp (i j : N) (α : HyModalFormula K N) :
      HyS4ExtDerives Ax (HyModalFormula.iff (.at i (.at j α)) (.at j α))
  /-- Axiom 6: $i \to (\alpha \leftrightarrow @_i \alpha)$. -/
  | axNomAgree (i : N) (α : HyModalFormula K N) :
      HyS4ExtDerives Ax ((HyModalFormula.nom i).imp (HyModalFormula.iff α (.at i α)))
  /-- Axiom 7: $\Diamond @_i \alpha \to @_i \alpha$. -/
  | axDiaAt (i : N) (α : HyModalFormula K N) :
      HyS4ExtDerives Ax ((HyModalFormula.at i α).dia.imp (.at i α))
  /-- Axiom 8 (pure reflexivity): $@_i \Diamond i$. -/
  | axReflNom (i : N) : HyS4ExtDerives Ax (.at i (.dia (.nom i)))
  /-- Axiom 9 (pure transitivity): $(@_i \Diamond j \land @_j \Diamond k) \to @_i \Diamond k$. -/
  | axTransNom (i j k : N) :
      HyS4ExtDerives Ax
        (((HyModalFormula.at i (.dia (.nom j))).and (.at j (.dia (.nom k)))).imp
          (.at i (.dia (.nom k))))
  /-- R1: Modus ponens. -/
  | mp {α β : HyModalFormula K N} :
      HyS4ExtDerives Ax (α.imp β) → HyS4ExtDerives Ax α → HyS4ExtDerives Ax β
  /-- R2: Uniform nominal substitution $\alpha^\sigma$. -/
  | subst (σ : N → N) {α : HyModalFormula K N} :
      HyS4ExtDerives Ax α → HyS4ExtDerives Ax (α.subst σ)
  /-- R3: Modal necessitation $\Box\alpha$. -/
  | nec {α : HyModalFormula K N} : HyS4ExtDerives Ax α → HyS4ExtDerives Ax α.box
  /-- R4: Satisfaction generalization $@_i\alpha$. -/
  | genAt (i : N) {α : HyModalFormula K N} :
      HyS4ExtDerives Ax α → HyS4ExtDerives Ax (.at i α)
  /-- R5: Name rule from $\vdash @_i \alpha$ with $i$ not occurring in $\alpha$. -/
  | name {i : N} {α : HyModalFormula K N} :
      ¬ α.OccursNom i → HyS4ExtDerives Ax (.at i α) → HyS4ExtDerives Ax α
  /-- R6: Bounded generalization from $\vdash @_i \Diamond j \to @_j \alpha$ with $j \neq i$
  not occurring in $\alpha$. -/
  | boundedGen {i j : N} {α : HyModalFormula K N} :
      j ≠ i → ¬ α.OccursNom j →
      HyS4ExtDerives Ax ((HyModalFormula.at i (.dia (.nom j))).imp (.at j α)) →
      HyS4ExtDerives Ax (.at i α.box)

/-- Base axiomatic Hybrid S4 ($\mathbf{S4}_{\mathcal{H}(@)}$). -/
@[nolint defsWithUnderscore]
abbrev HyS4Derives {K : Type u} {N : Type v} (φ : HyModalFormula K N) : Prop :=
  HyS4ExtDerives (∅ : Set (HyModalFormula K N)) φ

namespace HyS4ExtDerives

variable {K : Type u} {N : Type v} {Ax Ax₁ Ax₂ : Set (HyModalFormula K N)}

/-- Monotonicity of `HyS4ExtDerives` under axiom-set inclusion. -/
theorem mono (hsub : Ax₁ ⊆ Ax₂) {φ : HyModalFormula K N} (h : HyS4ExtDerives Ax₁ φ) :
    HyS4ExtDerives Ax₂ φ := by
  induction h with
  | cpc hc => exact .cpc hc
  | ax_mem hm => exact .ax_mem (hsub hm)
  | axK a b => exact .axK a b
  | axDia_mp a => exact .axDia_mp a
  | axDia_mpr a => exact .axDia_mpr a
  | axAtK i a b => exact .axAtK i a b
  | axAtNeg i a => exact .axAtNeg i a
  | axAtSelf i => exact .axAtSelf i
  | axAtIdemp i j a => exact .axAtIdemp i j a
  | axNomAgree i a => exact .axNomAgree i a
  | axDiaAt i a => exact .axDiaAt i a
  | axReflNom i => exact .axReflNom i
  | axTransNom i j k => exact .axTransNom i j k
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | subst σ _ ih => exact .subst σ ih
  | nec _ ih => exact .nec ih
  | genAt i _ ih => exact .genAt i ih
  | name hn _ ih => exact .name hn ih
  | boundedGen hne hn _ ih => exact .boundedGen hne hn ih

/-- Embedding of `CPCProof` derivations into `HyS4ExtDerives Ax`. -/
theorem of_cpc {φ : HyModalFormula K N}
    (h : CPCProof .top .bot .neg .and .or φ) : HyS4ExtDerives Ax φ := by
  induction h with
  | ax ha => exact .cpc ha
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2

/-- Structural embedding of a `HyModalFormula` as a `PropForm (HyModalFormula K N)`. -/
@[expose, nolint defsWithUnderscore]
def toPropForm : HyModalFormula K N → PropForm (HyModalFormula K N)
  | .top => .top
  | .bot => .bot
  | .neg φ => (toPropForm φ).neg
  | .and φ ψ => (toPropForm φ).and (toPropForm ψ)
  | .or φ ψ => (toPropForm φ).or (toPropForm ψ)
  | φ => .var φ

@[simp] lemma eval_toPropForm_top (v : HyModalFormula K N → Bool) :
    (toPropForm (.top : HyModalFormula K N)).eval v = true := rfl
@[simp] lemma eval_toPropForm_bot (v : HyModalFormula K N → Bool) :
    (toPropForm (.bot : HyModalFormula K N)).eval v = false := rfl
@[simp] lemma eval_toPropForm_neg (v : HyModalFormula K N → Bool) (φ : HyModalFormula K N) :
    (toPropForm φ.neg).eval v = !(toPropForm φ).eval v := by simp [toPropForm]
@[simp] lemma eval_toPropForm_and (v : HyModalFormula K N → Bool) (φ ψ : HyModalFormula K N) :
    (toPropForm (φ.and ψ)).eval v = ((toPropForm φ).eval v && (toPropForm ψ).eval v) := by
  simp [toPropForm]
@[simp] lemma eval_toPropForm_or (v : HyModalFormula K N → Bool) (φ ψ : HyModalFormula K N) :
    (toPropForm (φ.or ψ)).eval v = ((toPropForm φ).eval v || (toPropForm ψ).eval v) := by
  simp [toPropForm]
@[simp] lemma eval_toPropForm_imp (v : HyModalFormula K N → Bool) (φ ψ : HyModalFormula K N) :
    (toPropForm (φ.imp ψ)).eval v = (!(toPropForm φ).eval v || (toPropForm ψ).eval v) := by
  simp [toPropForm, HyModalFormula.imp_def]
@[simp] lemma eval_toPropForm_iff (v : HyModalFormula K N → Bool) (φ ψ : HyModalFormula K N) :
    (toPropForm (φ.iff ψ)).eval v =
      ((!(toPropForm φ).eval v || (toPropForm ψ).eval v) &&
        (!(toPropForm ψ).eval v || (toPropForm φ).eval v)) := by
  simp [toPropForm, HyModalFormula.iff_def, HyModalFormula.imp_def]

private lemma equiv_embed_toPropForm (φ : HyModalFormula K N) :
    CPCProof (.top : HyModalFormula K N) .bot .neg .and .or
      (HyModalFormula.and (HyModalFormula.or (HyModalFormula.neg φ)
          (CPCProof.embedPropForm .bot .neg .or (toPropForm φ)))
        (HyModalFormula.or
          (HyModalFormula.neg (CPCProof.embedPropForm .bot .neg .or (toPropForm φ))) φ)) := by
  induction φ with
  | var _ | nom _ | bot | box _ | dia _ | «at» _ _ => exact CPCProof.iff_refl _
  | top => exact CPCProof.top_equiv_propForm
  | neg φ ih =>
    have h1 := CPCProof.neg_cong ih
    have h2 : CPCProof (.top : HyModalFormula K N) .bot .neg .and .or _ :=
      CPCProof.neg_equiv_propForm (CPCProof.embedPropForm .bot .neg .or (toPropForm φ))
    have heq : CPCProof.embedPropForm .bot .neg .or (toPropForm φ.neg) =
        CPCProof.embedPropForm .bot .neg .or
          (.neg (.var (CPCProof.embedPropForm .bot .neg .or (toPropForm φ)))) := by
      simp [toPropForm, PropForm.neg_def]
    rw [heq]
    exact CPCProof.iff_trans h1 h2
  | and φ ψ ihφ ihψ =>
    have h1 := CPCProof.and_cong ihφ ihψ
    have h2 : CPCProof (.top : HyModalFormula K N) .bot .neg .and .or _ :=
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
    have h2 : CPCProof (.top : HyModalFormula K N) .bot .neg .and .or _ :=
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

/-- Any hybrid modal formula whose propositional skeleton `toPropForm φ` is a Boolean tautology is
derivable in `HyS4ExtDerives Ax`. -/
theorem of_propTaut {φ : HyModalFormula K N}
    (hp : ∀ v : HyModalFormula K N → Bool, (toPropForm φ).eval v = true) :
    HyS4ExtDerives Ax φ :=
  of_cpc (CPCProof.of_propForm_equiv (equiv_embed_toPropForm φ) (fun v _ ↦ hp v))

/-- Soundness of `HyS4ExtDerives Ax` on any reflexive-transitive frame `(W, R, V)` whose model
`(R, V, ρ)` satisfies every axiom of `Ax` for every nominal assignment `ρ`. -/
theorem validInModel {W : Type w} (R : SetRel W W) [R.IsRefl] [R.IsTrans] (V : K → Set W)
    (hAx : ∀ α ∈ Ax, ∀ ρ : N → W, α.ValidInModel R V ρ) {φ : HyModalFormula K N}
    (h : HyS4ExtDerives Ax φ) : ∀ ρ : N → W, φ.ValidInModel R V ρ := by
  classical
  induction h with
  | cpc hc =>
    intro ρ w
    cases hc <;> simp <;> tauto
  | ax_mem hm => exact hAx _ hm
  | axK α β =>
    intro ρ w
    simp only [HyModalFormula.satisfies_imp, HyModalFormula.satisfies_box]
    exact fun h1 h2 v hwv ↦ h1 v hwv (h2 v hwv)
  | axDia_mp α =>
    intro ρ w
    simp only [HyModalFormula.satisfies_imp, HyModalFormula.satisfies_dia,
      HyModalFormula.satisfies_neg, HyModalFormula.satisfies_box]
    rintro ⟨v, hwv, hv⟩ hbox
    exact hbox v hwv hv
  | axDia_mpr α =>
    intro ρ w
    simp only [HyModalFormula.satisfies_imp, HyModalFormula.satisfies_neg,
      HyModalFormula.satisfies_box, HyModalFormula.satisfies_dia]
    intro hnot
    by_contra hnone
    push Not at hnone
    exact hnot hnone
  | axAtK i α β =>
    intro ρ w
    simp only [HyModalFormula.satisfies_imp, HyModalFormula.satisfies_at]
    exact fun h1 h2 ↦ h1 h2
  | axAtNeg i α =>
    intro ρ w
    simp only [HyModalFormula.satisfies_iff, HyModalFormula.satisfies_at,
      HyModalFormula.satisfies_neg, Classical.not_not]
  | axAtSelf i =>
    intro ρ w
    simp only [HyModalFormula.satisfies_at, HyModalFormula.satisfies_nom]
  | axAtIdemp i j α =>
    intro ρ w
    simp only [HyModalFormula.satisfies_iff, HyModalFormula.satisfies_at]
  | axNomAgree i α =>
    intro ρ w
    simp only [HyModalFormula.satisfies_imp, HyModalFormula.satisfies_nom,
      HyModalFormula.satisfies_iff, HyModalFormula.satisfies_at]
    rintro rfl
    exact Iff.rfl
  | axDiaAt i α =>
    intro ρ w
    simp only [HyModalFormula.satisfies_imp, HyModalFormula.satisfies_dia,
      HyModalFormula.satisfies_at]
    rintro ⟨_, _, hα⟩
    exact hα
  | axReflNom i =>
    intro ρ w
    exact ⟨ρ i, R.refl (ρ i), rfl⟩
  | axTransNom i j k =>
    intro ρ w
    simp only [HyModalFormula.satisfies_imp, HyModalFormula.satisfies_and,
      HyModalFormula.satisfies_at, HyModalFormula.satisfies_dia, HyModalFormula.satisfies_nom]
    rintro ⟨⟨_, hij, rfl⟩, ⟨_, hjk, rfl⟩⟩
    exact ⟨ρ k, R.trans hij hjk, rfl⟩
  | mp _ _ ih1 ih2 =>
    intro ρ w
    exact (HyModalFormula.satisfies_imp ..).mp (ih1 ρ w) (ih2 ρ w)
  | subst σ _ ih =>
    intro ρ w
    rw [HyModalFormula.satisfies_subst]
    exact ih (ρ ∘ σ) w
  | nec _ ih =>
    intro ρ w v _
    exact ih ρ v
  | genAt i _ ih =>
    intro ρ w
    exact ih ρ (ρ i)
  | @name i α hn _ ih =>
    intro ρ w
    have hsat := ih (Function.update ρ i w) w
    simp only [HyModalFormula.satisfies_at, Function.update_self] at hsat
    exact (HyModalFormula.satisfies_congr_nom R V fun j hj ↦ by
      simp [Function.update, show j ≠ i from fun hEq ↦ hn (hEq ▸ hj)]).mp hsat
  | @boundedGen i j α hne hn _ ih =>
    intro ρ w v hiv
    have hsat := ih (Function.update ρ j v) w
    simp only [HyModalFormula.satisfies_imp, HyModalFormula.satisfies_at,
      HyModalFormula.satisfies_dia, HyModalFormula.satisfies_nom,
      Function.update_of_ne hne.symm, Function.update_self] at hsat
    have hv' := hsat ⟨v, hiv, rfl⟩
    exact (HyModalFormula.satisfies_congr_nom R V fun m hm ↦ by
      simp [Function.update, show m ≠ j from fun hEq ↦ hn (hEq ▸ hm)]).mp hv'

/-- Soundness of base `HyS4Derives` with respect to reflexive-transitive hybrid frames. -/
theorem validOnFrame {K : Type u} {N : Type v} {W : Type w} (R : SetRel W W) [R.IsRefl] [R.IsTrans]
    {φ : HyModalFormula K N} (h : HyS4Derives φ) : φ.ValidOnFrame R :=
  fun V ρ w ↦ HyS4ExtDerives.validInModel R V (fun _ hm ↦ False.elim hm) h ρ w

end HyS4ExtDerives

end HybridCalculi

end Papers.arxiv_2608_07203
