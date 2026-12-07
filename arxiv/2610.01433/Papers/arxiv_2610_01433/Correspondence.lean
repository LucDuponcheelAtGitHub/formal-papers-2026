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

public import Papers.arxiv_2610_01433.Defs

/-!
# Frame Definability and Model-Based Conditions

This module formalizes Subsection 2.1 (frame properties $\mathsf{(E)}$, $\mathsf{(G)}$,
$\mathsf{(M)}$, $\mathsf{(C)}$, $\mathsf{(N)}$, $\mathsf{(K)}$ and the frame definability
correspondence Proposition 2.6) together with the model-based conditions
$(\mathsf{E}_{\mathcal{M}})$ and $(\mathsf{G}_{\mathcal{M}})$ of Section 4 of Yuki Nishimura,
*Closure Semantics for Weak Modal Logics: Completeness and Representations*
(`arXiv:2610.01433v2`), under standard Lean axioms.

## Main declarations

- `ModalPrinciple`, `axiomPrinciples`, `ClosedUnderRE`, `ClosedUnderGen`, `axiomSchema`: modal
  principles, inference rules, and axiom schemata.
- `ClosureFrame.SatisfiesE`, `ClosureFrame.SatisfiesG`, `ClosureFrame.SatisfiesM`,
  `ClosureFrame.SatisfiesC`, `ClosureFrame.SatisfiesN`, `ClosureFrame.SatisfiesK`,
  `ClosureFrame.SatisfiesProp`, `ClosureFrame.SatisfiesAll`, `EntailsModUniv`, `EntailsMod`:
  structural frame properties and $\mathbf{CF}_\Lambda$.
- `ClosureFrame.satisfiesE_iff_closedUnderRE`, `ClosureFrame.satisfiesG_iff_closedUnderGen`,
  `ClosureFrame.satisfiesProp_iff_schema_subset`, `ClosureFrame.correspondence`: Proposition 2.6
  frame definability.
- `ModelCondition`, `ClosureModel.SatisfiesModelE`, `ClosureModel.SatisfiesModelG`,
  `ClosureModel.SatisfiesCond`, `ClosureModel.SatisfiesAllCond`, `logicOfClosureModels`:
  model-based conditions and $\mathsf{Log}(\mathbf{CM}_\Lambda)$.

## Source correspondence

- Subsection 2.1, Definition at `main.tex:173-192`, Figure 2, and
  Proposition 2.6 (`\label{prop:correspondence}`, `main.tex:198-232`): `ModalPrinciple`,
  `ClosureFrame.SatisfiesProp`, `ClosureFrame.satisfiesE_iff_closedUnderRE`,
  `ClosureFrame.satisfiesG_iff_closedUnderGen`, `ClosureFrame.satisfiesProp_iff_schema_subset`,
  `ClosureFrame.correspondence`, `EntailsMod`.
- Section 4 (`\label{sec:representation}`, `main.tex:588-595`): `ModelCondition`,
  `ClosureModel.SatisfiesModelE`, `ClosureModel.SatisfiesModelG`, `ClosureModel.SatisfiesAllCond`,
  `logicOfClosureModels`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_01433

universe u w

/-! ### Subsection 2.1: Frame Properties and Definability (`prop:correspondence`) -/

/-- Index type $\{\mathsf{E, G, M, C, N, K}\}$ of modal principles and frame conditions. -/
inductive ModalPrinciple : Type
  /-- Replacement of equivalents $\mathsf{E}$ / rule $\mathsf{RE}$. -/
  | E : ModalPrinciple
  /-- Generalization (necessitation) $\mathsf{G}$ / rule $\mathsf{Gen}$. -/
  | G : ModalPrinciple
  /-- Monotonicity axiom schema $\mathsf{M}$. -/
  | M : ModalPrinciple
  /-- Finite-conjunction regularity axiom schema $\mathsf{C}$. -/
  | C : ModalPrinciple
  /-- Necessitation of $\top$ axiom $\mathsf{N} : \Box \top$. -/
  | N : ModalPrinciple
  /-- Kripke distribution axiom schema $\mathsf{K}$. -/
  | K : ModalPrinciple
  deriving DecidableEq

/-- The subset $\{\mathsf{M, C, N, K}\}$ of purely axiomatic modal principles (without modal
inference rules). -/
def axiomPrinciples : Set ModalPrinciple := {.M, .C, .N, .K}

lemma axiomPrinciples_def : axiomPrinciples = ({.M, .C, .N, .K} : Set ModalPrinciple) := by rfl

@[simp] theorem not_E_mem_axiomPrinciples : ModalPrinciple.E ∉ axiomPrinciples := by
  simp [axiomPrinciples_def]
@[simp] theorem not_G_mem_axiomPrinciples : ModalPrinciple.G ∉ axiomPrinciples := by
  simp [axiomPrinciples_def]

/-- Closure of a set of formulas under replacement of equivalents $\mathsf{RE}$. -/
def ClosedUnderRE {K : Type u} (L : Set (Formula K)) : Prop :=
  ∀ ⦃φ ψ : Formula K⦄, φ.iff ψ ∈ L → φ.box.iff ψ.box ∈ L

lemma closedUnderRE_def {K : Type u} (L : Set (Formula K)) :
    ClosedUnderRE L = ∀ ⦃φ ψ : Formula K⦄, φ.iff ψ ∈ L → φ.box.iff ψ.box ∈ L := by rfl

@[simp, grind =]
theorem closedUnderRE_iff {K : Type u} {L : Set (Formula K)} :
    ClosedUnderRE L ↔ ∀ ⦃φ ψ : Formula K⦄, φ.iff ψ ∈ L → φ.box.iff ψ.box ∈ L := by rfl

/-- Closure of a set of formulas under generalization $\mathsf{Gen}$. -/
def ClosedUnderGen {K : Type u} (L : Set (Formula K)) : Prop :=
  ∀ ⦃φ : Formula K⦄, φ ∈ L → φ.box ∈ L

lemma closedUnderGen_def {K : Type u} (L : Set (Formula K)) :
    ClosedUnderGen L = ∀ ⦃φ : Formula K⦄, φ ∈ L → φ.box ∈ L := by rfl

@[simp, grind =]
theorem closedUnderGen_iff {K : Type u} {L : Set (Formula K)} :
    ClosedUnderGen L ↔ ∀ ⦃φ : Formula K⦄, φ ∈ L → φ.box ∈ L := by rfl

/-- Set of all instances of the axiom schema associated with `X : ModalPrinciple`. -/
def axiomSchema (K : Type u) : ModalPrinciple → Set (Formula K)
  | .E => ∅
  | .G => ∅
  | .M => {θ | ∃ φ ψ : Formula K, θ = φ.axM ψ}
  | .C => {θ | ∃ φ ψ : Formula K, θ = φ.axC ψ}
  | .N => {Formula.axN}
  | .K => {θ | ∃ φ ψ : Formula K, θ = φ.axK ψ}

lemma axiomSchema_def (K : Type u) (X : ModalPrinciple) :
    axiomSchema K X = match X with
      | .E => ∅ | .G => ∅ | .M => {θ | ∃ φ ψ : Formula K, θ = φ.axM ψ}
      | .C => {θ | ∃ φ ψ : Formula K, θ = φ.axC ψ} | .N => {Formula.axN}
      | .K => {θ | ∃ φ ψ : Formula K, θ = φ.axK ψ} := by
  cases X <;> rfl

@[simp] theorem axiomSchema_E (K : Type u) : axiomSchema K .E = ∅ := by rfl
@[simp] theorem axiomSchema_G (K : Type u) : axiomSchema K .G = ∅ := by rfl
@[simp] theorem mem_axiomSchema_M {K : Type u} {θ : Formula K} :
    θ ∈ axiomSchema K .M ↔ ∃ φ ψ : Formula K, θ = φ.axM ψ := by rfl
@[simp] theorem mem_axiomSchema_C {K : Type u} {θ : Formula K} :
    θ ∈ axiomSchema K .C ↔ ∃ φ ψ : Formula K, θ = φ.axC ψ := by rfl
@[simp] theorem mem_axiomSchema_N {K : Type u} {θ : Formula K} :
    θ ∈ axiomSchema K .N ↔ θ = Formula.axN := by rfl
@[simp] theorem mem_axiomSchema_K {K : Type u} {θ : Formula K} :
    θ ∈ axiomSchema K .K ↔ ∃ φ ψ : Formula K, θ = φ.axK ψ := by rfl

/-- Every axiom schema is closed under uniform substitution. -/
theorem subst_mem_axiomSchema {K : Type u} {X : ModalPrinciple} {θ : Formula K}
    (hθ : θ ∈ axiomSchema K X) (σ : K → Formula K) : θ.subst σ ∈ axiomSchema K X := by
  cases X with
  | E | G => simp at hθ
  | M => rcases hθ with ⟨φ, ψ, rfl⟩; exact ⟨φ.subst σ, ψ.subst σ, Formula.subst_axM σ φ ψ⟩
  | C => rcases hθ with ⟨φ, ψ, rfl⟩; exact ⟨φ.subst σ, ψ.subst σ, Formula.subst_axC σ φ ψ⟩
  | N => rcases hθ with rfl; exact Formula.subst_axN σ
  | K => rcases hθ with ⟨φ, ψ, rfl⟩; exact ⟨φ.subst σ, ψ.subst σ, Formula.subst_axK σ φ ψ⟩

namespace ClosureFrame

variable {K : Type u} {W : Type w}

/-- Frame property $\mathsf{(E)}$: $\mathcal{F} \models \varphi \leftrightarrow \psi \implies
(\varphi \in \mathrm{cl}(G(w)) \iff \psi \in \mathrm{cl}(G(w)))$ for all $w, \varphi, \psi$. -/
def SatisfiesE (F : ClosureFrame K W) : Prop :=
  ∀ (w : W) (φ ψ : Formula K), F.Valid (φ.iff ψ) → (φ ∈ F.cl (F.gen w) ↔ ψ ∈ F.cl (F.gen w))

lemma satisfiesE_def (F : ClosureFrame K W) :
    F.SatisfiesE =
      ∀ (w : W) (φ ψ : Formula K),
        F.Valid (φ.iff ψ) → (φ ∈ F.cl (F.gen w) ↔ ψ ∈ F.cl (F.gen w)) := by rfl

@[simp, grind =]
theorem satisfiesE_iff {F : ClosureFrame K W} :
    F.SatisfiesE ↔
      ∀ (w : W) (φ ψ : Formula K),
        F.Valid (φ.iff ψ) → (φ ∈ F.cl (F.gen w) ↔ ψ ∈ F.cl (F.gen w)) := by rfl

/-- Frame property $\mathsf{(G)}$: $\mathcal{F} \models \varphi \implies \varphi \in
\mathrm{cl}(G(w))$ for all $w, \varphi$. -/
def SatisfiesG (F : ClosureFrame K W) : Prop :=
  ∀ (w : W) (φ : Formula K), F.Valid φ → φ ∈ F.cl (F.gen w)

lemma satisfiesG_def (F : ClosureFrame K W) :
    F.SatisfiesG = ∀ (w : W) (φ : Formula K), F.Valid φ → φ ∈ F.cl (F.gen w) := by rfl

@[simp, grind =]
theorem satisfiesG_iff {F : ClosureFrame K W} :
    F.SatisfiesG ↔ ∀ (w : W) (φ : Formula K), F.Valid φ → φ ∈ F.cl (F.gen w) := by rfl

/-- Frame property $\mathsf{(M)}$: $\varphi \land \psi \in \mathrm{cl}(G(w)) \implies
\varphi, \psi \in \mathrm{cl}(G(w))$ for all $w, \varphi, \psi$. -/
def SatisfiesM (F : ClosureFrame K W) : Prop :=
  ∀ (w : W) (φ ψ : Formula K),
    φ.and ψ ∈ F.cl (F.gen w) → φ ∈ F.cl (F.gen w) ∧ ψ ∈ F.cl (F.gen w)

lemma satisfiesM_def (F : ClosureFrame K W) :
    F.SatisfiesM =
      ∀ (w : W) (φ ψ : Formula K),
        φ.and ψ ∈ F.cl (F.gen w) → φ ∈ F.cl (F.gen w) ∧ ψ ∈ F.cl (F.gen w) := by rfl

@[simp, grind =]
theorem satisfiesM_iff {F : ClosureFrame K W} :
    F.SatisfiesM ↔
      ∀ (w : W) (φ ψ : Formula K),
        φ.and ψ ∈ F.cl (F.gen w) → φ ∈ F.cl (F.gen w) ∧ ψ ∈ F.cl (F.gen w) := by rfl

/-- Frame property $\mathsf{(C)}$: $\varphi, \psi \in \mathrm{cl}(G(w)) \implies
\varphi \land \psi \in \mathrm{cl}(G(w))$ for all $w, \varphi, \psi$. -/
def SatisfiesC (F : ClosureFrame K W) : Prop :=
  ∀ (w : W) (φ ψ : Formula K),
    φ ∈ F.cl (F.gen w) → ψ ∈ F.cl (F.gen w) → φ.and ψ ∈ F.cl (F.gen w)

lemma satisfiesC_def (F : ClosureFrame K W) :
    F.SatisfiesC =
      ∀ (w : W) (φ ψ : Formula K),
        φ ∈ F.cl (F.gen w) → ψ ∈ F.cl (F.gen w) → φ.and ψ ∈ F.cl (F.gen w) := by rfl

@[simp, grind =]
theorem satisfiesC_iff {F : ClosureFrame K W} :
    F.SatisfiesC ↔
      ∀ (w : W) (φ ψ : Formula K),
        φ ∈ F.cl (F.gen w) → ψ ∈ F.cl (F.gen w) → φ.and ψ ∈ F.cl (F.gen w) := by rfl

/-- Frame property $\mathsf{(N)}$: $\top \in \mathrm{cl}(G(w))$ for all $w \in W$. -/
def SatisfiesN (F : ClosureFrame K W) : Prop :=
  ∀ w : W, .top ∈ F.cl (F.gen w)

lemma satisfiesN_def (F : ClosureFrame K W) :
    F.SatisfiesN = ∀ w : W, .top ∈ F.cl (F.gen w) := by rfl

@[simp, grind =]
theorem satisfiesN_iff {F : ClosureFrame K W} :
    F.SatisfiesN ↔ ∀ w : W, .top ∈ F.cl (F.gen w) := by rfl

/-- Frame property $\mathsf{(K)}$: $\varphi, \varphi \to \psi \in \mathrm{cl}(G(w)) \implies
\psi \in \mathrm{cl}(G(w))$ for all $w, \varphi, \psi$. -/
def SatisfiesK (F : ClosureFrame K W) : Prop :=
  ∀ (w : W) (φ ψ : Formula K),
    φ ∈ F.cl (F.gen w) → φ.imp ψ ∈ F.cl (F.gen w) → ψ ∈ F.cl (F.gen w)

lemma satisfiesK_def (F : ClosureFrame K W) :
    F.SatisfiesK =
      ∀ (w : W) (φ ψ : Formula K),
        φ ∈ F.cl (F.gen w) → φ.imp ψ ∈ F.cl (F.gen w) → ψ ∈ F.cl (F.gen w) := by rfl

@[simp, grind =]
theorem satisfiesK_iff {F : ClosureFrame K W} :
    F.SatisfiesK ↔
      ∀ (w : W) (φ ψ : Formula K),
        φ ∈ F.cl (F.gen w) → φ.imp ψ ∈ F.cl (F.gen w) → ψ ∈ F.cl (F.gen w) := by rfl

/-- Dispatch predicate asserting that `F` satisfies the frame property $\mathsf{(X)}$ indexed by
`X : ModalPrinciple`. -/
def SatisfiesProp (F : ClosureFrame K W) : ModalPrinciple → Prop
  | .E => F.SatisfiesE
  | .G => F.SatisfiesG
  | .M => F.SatisfiesM
  | .C => F.SatisfiesC
  | .N => F.SatisfiesN
  | .K => F.SatisfiesK

lemma satisfiesProp_def (F : ClosureFrame K W) (X : ModalPrinciple) :
    F.SatisfiesProp X = match X with
      | .E => F.SatisfiesE | .G => F.SatisfiesG | .M => F.SatisfiesM
      | .C => F.SatisfiesC | .N => F.SatisfiesN | .K => F.SatisfiesK := by
  cases X <;> rfl

@[simp] theorem satisfiesProp_E (F : ClosureFrame K W) : F.SatisfiesProp .E ↔ F.SatisfiesE := by
  rfl
@[simp] theorem satisfiesProp_G (F : ClosureFrame K W) : F.SatisfiesProp .G ↔ F.SatisfiesG := by
  rfl
@[simp] theorem satisfiesProp_M (F : ClosureFrame K W) : F.SatisfiesProp .M ↔ F.SatisfiesM := by
  rfl
@[simp] theorem satisfiesProp_C (F : ClosureFrame K W) : F.SatisfiesProp .C ↔ F.SatisfiesC := by
  rfl
@[simp] theorem satisfiesProp_N (F : ClosureFrame K W) : F.SatisfiesProp .N ↔ F.SatisfiesN := by
  rfl
@[simp] theorem satisfiesProp_K (F : ClosureFrame K W) : F.SatisfiesProp .K ↔ F.SatisfiesK := by
  rfl

/-- Membership in $\mathbf{CF}_\Lambda$: `F` satisfies $\mathsf{(X)}$ for every $\mathsf{X} \in
\Lambda$. -/
def SatisfiesAll (F : ClosureFrame K W) (Λ : Set ModalPrinciple) : Prop :=
  ∀ X ∈ Λ, F.SatisfiesProp X

lemma satisfiesAll_def (F : ClosureFrame K W) (Λ : Set ModalPrinciple) :
    F.SatisfiesAll Λ = ∀ X ∈ Λ, F.SatisfiesProp X := by rfl

@[simp, grind =]
theorem satisfiesAll_iff {F : ClosureFrame K W} {Λ : Set ModalPrinciple} :
    F.SatisfiesAll Λ ↔ ∀ X ∈ Λ, F.SatisfiesProp X := by rfl

theorem satisfiesAll_empty (F : ClosureFrame K W) : F.SatisfiesAll ∅ :=
  fun _ h ↦ False.elim h

/-- A closure frame satisfies $\mathsf{(E)}$ if and only if $\mathsf{Log}(\mathcal{F})$ is closed
under $\mathsf{RE}$. -/
theorem satisfiesE_iff_closedUnderRE (F : ClosureFrame K W) :
    F.SatisfiesE ↔ ClosedUnderRE F.logic := by
  constructor
  · intro hE φ ψ hvalid
    rw [mem_logic_iff, valid_iff] at hvalid ⊢
    intro V w
    rw [ClosureModel.satisfies_iff, ClosureModel.satisfies_box, ClosureModel.satisfies_box,
      withVal_cl, withVal_gen]
    exact hE w φ ψ (valid_iff.mpr hvalid)
  · intro hRE w φ ψ hvalid
    have hbox := (valid_iff.mp ((mem_logic_iff.mp (hRE (mem_logic_iff.mpr hvalid)))))
      (fun _ ↦ ∅) w
    simpa using hbox

/-- A closure frame satisfies $\mathsf{(G)}$ if and only if $\mathsf{Log}(\mathcal{F})$ is closed
under $\mathsf{Gen}$. -/
theorem satisfiesG_iff_closedUnderGen (F : ClosureFrame K W) :
    F.SatisfiesG ↔ ClosedUnderGen F.logic := by
  constructor
  · intro hG φ hvalid
    rw [mem_logic_iff, valid_iff]
    intro V w
    rw [ClosureModel.satisfies_box, withVal_cl, withVal_gen]
    exact hG w φ (mem_logic_iff.mp hvalid)
  · intro hGen w φ hvalid
    have hbox := (valid_iff.mp (mem_logic_iff.mp (hGen (mem_logic_iff.mpr hvalid))))
      (fun _ ↦ ∅) w
    simpa using hbox

/-- A closure frame satisfies $\mathsf{(M)}$ if and only if every instance of schema $\mathsf{M}$
belongs to $\mathsf{Log}(\mathcal{F})$. -/
theorem satisfiesM_iff_schema_subset (F : ClosureFrame K W) :
    F.SatisfiesM ↔ axiomSchema K .M ⊆ F.logic := by
  constructor
  · rintro hM _ ⟨φ, ψ, rfl⟩
    rw [mem_logic_iff, valid_iff]
    intro V w
    rw [Formula.axM_def, ClosureModel.satisfies_imp, ClosureModel.satisfies_box,
      ClosureModel.satisfies_and, ClosureModel.satisfies_box, ClosureModel.satisfies_box,
      withVal_cl, withVal_gen]
    exact hM w φ ψ
  · intro hsub w φ ψ hmem
    have hval := (valid_iff.mp (mem_logic_iff.mp (hsub ⟨φ, ψ, rfl⟩))) (fun _ ↦ ∅) w
    rw [Formula.axM_def, ClosureModel.satisfies_imp, ClosureModel.satisfies_box,
      ClosureModel.satisfies_and, ClosureModel.satisfies_box, ClosureModel.satisfies_box,
      withVal_cl, withVal_gen] at hval
    exact hval hmem

/-- A closure frame satisfies $\mathsf{(C)}$ if and only if every instance of schema $\mathsf{C}$
belongs to $\mathsf{Log}(\mathcal{F})$. -/
theorem satisfiesC_iff_schema_subset (F : ClosureFrame K W) :
    F.SatisfiesC ↔ axiomSchema K .C ⊆ F.logic := by
  constructor
  · rintro hC _ ⟨φ, ψ, rfl⟩
    rw [mem_logic_iff, valid_iff]
    intro V w
    rw [Formula.axC_def, ClosureModel.satisfies_imp, ClosureModel.satisfies_and,
      ClosureModel.satisfies_box, ClosureModel.satisfies_box, ClosureModel.satisfies_box,
      withVal_cl, withVal_gen]
    exact fun ⟨h₁, h₂⟩ ↦ hC w φ ψ h₁ h₂
  · intro hsub w φ ψ h₁ h₂
    have hval := (valid_iff.mp (mem_logic_iff.mp (hsub ⟨φ, ψ, rfl⟩))) (fun _ ↦ ∅) w
    rw [Formula.axC_def, ClosureModel.satisfies_imp, ClosureModel.satisfies_and,
      ClosureModel.satisfies_box, ClosureModel.satisfies_box, ClosureModel.satisfies_box,
      withVal_cl, withVal_gen] at hval
    exact hval ⟨h₁, h₂⟩

/-- A closure frame satisfies $\mathsf{(N)}$ if and only if $\mathsf{N} = \Box \top$ belongs to
$\mathsf{Log}(\mathcal{F})$. -/
theorem satisfiesN_iff_schema_subset (F : ClosureFrame K W) :
    F.SatisfiesN ↔ axiomSchema K .N ⊆ F.logic := by
  constructor
  · rintro hN _ rfl
    rw [mem_logic_iff, valid_iff]
    intro V w
    rw [Formula.axN_def, ClosureModel.satisfies_box, withVal_cl, withVal_gen]
    exact hN w
  · intro hsub w
    have hval := (valid_iff.mp (mem_logic_iff.mp (hsub rfl))) (fun _ ↦ ∅) w
    rw [Formula.axN_def, ClosureModel.satisfies_box, withVal_cl, withVal_gen] at hval
    exact hval

/-- A closure frame satisfies $\mathsf{(K)}$ if and only if every instance of schema $\mathsf{K}$
belongs to $\mathsf{Log}(\mathcal{F})$. -/
theorem satisfiesK_iff_schema_subset (F : ClosureFrame K W) :
    F.SatisfiesK ↔ axiomSchema K .K ⊆ F.logic := by
  constructor
  · rintro hK _ ⟨φ, ψ, rfl⟩
    rw [mem_logic_iff, valid_iff]
    intro V w
    rw [Formula.axK_def, ClosureModel.satisfies_imp, ClosureModel.satisfies_imp,
      ClosureModel.satisfies_box, ClosureModel.satisfies_box, ClosureModel.satisfies_box,
      withVal_cl, withVal_gen]
    exact fun h₁ h₂ ↦ hK w φ ψ h₂ h₁
  · intro hsub w φ ψ h₁ h₂
    have hval := (valid_iff.mp (mem_logic_iff.mp (hsub ⟨φ, ψ, rfl⟩))) (fun _ ↦ ∅) w
    rw [Formula.axK_def, ClosureModel.satisfies_imp, ClosureModel.satisfies_imp,
      ClosureModel.satisfies_box, ClosureModel.satisfies_box, ClosureModel.satisfies_box,
      withVal_cl, withVal_gen] at hval
    exact hval h₂ h₁

/-- Unified axiom-schema correspondence for every $\mathsf{X} \in \{\mathsf{M, C, N, K}\}$. -/
theorem satisfiesProp_iff_schema_subset (F : ClosureFrame K W) {X : ModalPrinciple}
    (hX : X ∈ axiomPrinciples) :
    F.SatisfiesProp X ↔ axiomSchema K X ⊆ F.logic := by
  rw [axiomPrinciples_def] at hX
  rcases hX with rfl | rfl | rfl | rfl
  · exact F.satisfiesM_iff_schema_subset
  · exact F.satisfiesC_iff_schema_subset
  · exact F.satisfiesN_iff_schema_subset
  · exact F.satisfiesK_iff_schema_subset

/-- Frame definability correspondence for closure frames: `(E)` corresponds to closure of
$\mathsf{Log}(\mathcal{F})$ under $\mathsf{RE}$, `(G)` to closure under $\mathsf{Gen}$, and each
$\mathsf{X} \in \{\mathsf{M, C, N, K}\}$ to inclusion of schema $\mathsf{X}$ in
$\mathsf{Log}(\mathcal{F})$. -/
theorem correspondence (F : ClosureFrame K W) :
    (F.SatisfiesE ↔ ClosedUnderRE F.logic) ∧
    (F.SatisfiesG ↔ ClosedUnderGen F.logic) ∧
    (∀ X ∈ axiomPrinciples, F.SatisfiesProp X ↔ axiomSchema K X ⊆ F.logic) :=
  ⟨F.satisfiesE_iff_closedUnderRE, F.satisfiesG_iff_closedUnderGen,
    fun _ hX ↦ F.satisfiesProp_iff_schema_subset hX⟩

end ClosureFrame

/-- Semantic consequence $\Gamma \models_\Lambda \varphi$ over $\mathbf{CF}_\Lambda$ (across worlds
in `Type w`). -/
def EntailsModUniv {K : Type u} (Λ : Set ModalPrinciple) (Γ : Set (Formula K))
    (φ : Formula K) : Prop :=
  EntailsOnClass.{u, w} (fun _ F ↦ F.SatisfiesAll Λ) Γ φ

lemma entailsModUniv_def {K : Type u} (Λ : Set ModalPrinciple) (Γ : Set (Formula K))
    (φ : Formula K) :
    EntailsModUniv.{u, w} Λ Γ φ =
      EntailsOnClass.{u, w} (fun _ F ↦ F.SatisfiesAll Λ) Γ φ := by rfl

@[simp, grind =]
theorem entailsModUniv_iff {K : Type u} {Λ : Set ModalPrinciple} {Γ : Set (Formula K)}
    {φ : Formula K} :
    EntailsModUniv.{u, w} Λ Γ φ ↔
      ∀ (W : Type w) (F : ClosureFrame K W), F.SatisfiesAll Λ →
        ∀ (V : K → Set W) (w : W), (F.withVal V).SatisfiesSet w Γ →
          (F.withVal V).Satisfies w φ := by
  rw [entailsModUniv_def, entailsOnClass_iff]

/-- Semantic consequence $\Gamma \models_\Lambda \varphi$ over $\mathbf{CF}_\Lambda$ in the formula
universe `Type u`. -/
abbrev EntailsMod {K : Type u} (Λ : Set ModalPrinciple) (Γ : Set (Formula K))
    (φ : Formula K) : Prop :=
  EntailsModUniv.{u, u} Λ Γ φ

/-! ### Model-Based Conditions $(\mathsf{E}_{\mathcal{M}})$, $(\mathsf{G}_{\mathcal{M}})$, and
$\mathbf{CM}_\Lambda$ -/

/-- Index type $\{\mathsf{E, E_{\mathcal{M}}, G, G_{\mathcal{M}}, M, C, N, K}\}$ of frame-level and
model-level conditions on closure models. -/
inductive ModelCondition : Type
  /-- Frame-level replacement of equivalents $\mathsf{(E)}$. -/
  | E : ModelCondition
  /-- Model-level replacement of equivalents $(\mathsf{E}_{\mathcal{M}})$. -/
  | EM : ModelCondition
  /-- Frame-level generalization $\mathsf{(G)}$. -/
  | G : ModelCondition
  /-- Model-level generalization $(\mathsf{G}_{\mathcal{M}})$. -/
  | GM : ModelCondition
  /-- Monotonicity $\mathsf{(M)}$. -/
  | M : ModelCondition
  /-- Regularity $\mathsf{(C)}$. -/
  | C : ModelCondition
  /-- Top necessitation $\mathsf{(N)}$. -/
  | N : ModelCondition
  /-- Kripke distribution $\mathsf{(K)}$. -/
  | K : ModelCondition
  deriving DecidableEq

/-- Embedding of frame-level principles `ModalPrinciple` into `ModelCondition`. -/
def ModalPrinciple.toModelCondition : ModalPrinciple → ModelCondition
  | .E => .E
  | .G => .G
  | .M => .M
  | .C => .C
  | .N => .N
  | .K => .K

@[simp] theorem ModalPrinciple.toModelCondition_E : ModalPrinciple.E.toModelCondition = .E := by rfl
@[simp] theorem ModalPrinciple.toModelCondition_G : ModalPrinciple.G.toModelCondition = .G := by rfl
@[simp] theorem ModalPrinciple.toModelCondition_M : ModalPrinciple.M.toModelCondition = .M := by rfl
@[simp] theorem ModalPrinciple.toModelCondition_C : ModalPrinciple.C.toModelCondition = .C := by rfl
@[simp] theorem ModalPrinciple.toModelCondition_N : ModalPrinciple.N.toModelCondition = .N := by rfl
@[simp] theorem ModalPrinciple.toModelCondition_K : ModalPrinciple.K.toModelCondition = .K := by rfl

namespace ClosureModel

variable {K : Type u} {W : Type w}

/-- Model-based condition $(\mathsf{E}_{\mathcal{M}})$: $\mathcal{M} \models \varphi
\leftrightarrow \psi \implies (\varphi \in \mathrm{cl}(G(w)) \iff \psi \in \mathrm{cl}(G(w)))$. -/
def SatisfiesModelE (M : ClosureModel K W) : Prop :=
  ∀ (w : W) (φ ψ : Formula K), M.Valid (φ.iff ψ) → (φ ∈ M.cl (M.gen w) ↔ ψ ∈ M.cl (M.gen w))

lemma satisfiesModelE_def (M : ClosureModel K W) :
    M.SatisfiesModelE =
      ∀ (w : W) (φ ψ : Formula K),
        M.Valid (φ.iff ψ) → (φ ∈ M.cl (M.gen w) ↔ ψ ∈ M.cl (M.gen w)) := by rfl

@[simp, grind =]
theorem satisfiesModelE_iff {M : ClosureModel K W} :
    M.SatisfiesModelE ↔
      ∀ (w : W) (φ ψ : Formula K),
        M.Valid (φ.iff ψ) → (φ ∈ M.cl (M.gen w) ↔ ψ ∈ M.cl (M.gen w)) := by rfl

/-- Model-based condition $(\mathsf{G}_{\mathcal{M}})$: $\mathcal{M} \models \varphi \implies
\varphi \in \mathrm{cl}(G(w))$ for all $w, \varphi$. -/
def SatisfiesModelG (M : ClosureModel K W) : Prop :=
  ∀ (w : W) (φ : Formula K), M.Valid φ → φ ∈ M.cl (M.gen w)

lemma satisfiesModelG_def (M : ClosureModel K W) :
    M.SatisfiesModelG = ∀ (w : W) (φ : Formula K), M.Valid φ → φ ∈ M.cl (M.gen w) := by rfl

@[simp, grind =]
theorem satisfiesModelG_iff {M : ClosureModel K W} :
    M.SatisfiesModelG ↔ ∀ (w : W) (φ : Formula K), M.Valid φ → φ ∈ M.cl (M.gen w) := by rfl

theorem SatisfiesModelE.satisfiesE {M : ClosureModel K W} (h : M.SatisfiesModelE) :
    M.toClosureFrame.SatisfiesE := by
  rw [ClosureFrame.satisfiesE_iff]
  intro w φ ψ hF
  apply h w φ ψ
  rw [valid_iff]
  intro u
  have hu := (ClosureFrame.valid_iff.mp hF) M.val u
  simpa [ClosureFrame.withVal_self] using hu

theorem SatisfiesModelG.satisfiesG {M : ClosureModel K W} (h : M.SatisfiesModelG) :
    M.toClosureFrame.SatisfiesG := by
  rw [ClosureFrame.satisfiesG_iff]
  intro w φ hF
  apply h w φ
  rw [valid_iff]
  intro u
  have hu := (ClosureFrame.valid_iff.mp hF) M.val u
  simpa [ClosureFrame.withVal_self] using hu

/-- Satisfaction of a `ModelCondition` by a closure model `M`. -/
def SatisfiesCond (M : ClosureModel K W) : ModelCondition → Prop
  | .E => M.toClosureFrame.SatisfiesE
  | .EM => M.SatisfiesModelE
  | .G => M.toClosureFrame.SatisfiesG
  | .GM => M.SatisfiesModelG
  | .M => M.toClosureFrame.SatisfiesM
  | .C => M.toClosureFrame.SatisfiesC
  | .N => M.toClosureFrame.SatisfiesN
  | .K => M.toClosureFrame.SatisfiesK

@[simp] theorem satisfiesCond_E (M : ClosureModel K W) :
    M.SatisfiesCond .E ↔ M.toClosureFrame.SatisfiesE := by rfl
@[simp] theorem satisfiesCond_EM (M : ClosureModel K W) :
    M.SatisfiesCond .EM ↔ M.SatisfiesModelE := by rfl
@[simp] theorem satisfiesCond_G (M : ClosureModel K W) :
    M.SatisfiesCond .G ↔ M.toClosureFrame.SatisfiesG := by rfl
@[simp] theorem satisfiesCond_GM (M : ClosureModel K W) :
    M.SatisfiesCond .GM ↔ M.SatisfiesModelG := by rfl
@[simp] theorem satisfiesCond_M (M : ClosureModel K W) :
    M.SatisfiesCond .M ↔ M.toClosureFrame.SatisfiesM := by rfl
@[simp] theorem satisfiesCond_C (M : ClosureModel K W) :
    M.SatisfiesCond .C ↔ M.toClosureFrame.SatisfiesC := by rfl
@[simp] theorem satisfiesCond_N (M : ClosureModel K W) :
    M.SatisfiesCond .N ↔ M.toClosureFrame.SatisfiesN := by rfl
@[simp] theorem satisfiesCond_K (M : ClosureModel K W) :
    M.SatisfiesCond .K ↔ M.toClosureFrame.SatisfiesK := by rfl

@[simp]
theorem satisfiesCond_toModelCondition (M : ClosureModel K W) (X : ModalPrinciple) :
    M.SatisfiesCond X.toModelCondition ↔ M.toClosureFrame.SatisfiesProp X := by
  cases X <;> rfl

/-- Membership in $\mathbf{CM}_\Lambda$ for $\Lambda \subseteq \{\mathsf{E, E_{\mathcal{M}}, G,
G_{\mathcal{M}}, M, C, N, K}\}$. -/
def SatisfiesAllCond (M : ClosureModel K W) (Λ : Set ModelCondition) : Prop :=
  ∀ X ∈ Λ, M.SatisfiesCond X

@[simp, grind =]
theorem satisfiesAllCond_iff {M : ClosureModel K W} {Λ : Set ModelCondition} :
    M.SatisfiesAllCond Λ ↔ ∀ X ∈ Λ, M.SatisfiesCond X := by rfl

end ClosureModel

/-- The logic $\mathsf{Log}(\mathbf{CM}_\Lambda) = \bigcap_{\mathcal{M} \in \mathbf{CM}_\Lambda}
\mathsf{Log}(\mathcal{M})$ of all closure models (over worlds in `Type w`) satisfying a condition
set `Λ : Set ModelCondition`. -/
def logicOfClosureModelsUniv {K : Type u} (Λ : Set ModelCondition) : Set (Formula K) :=
  {φ : Formula K | ∀ (W : Type w) (M : ClosureModel K W), M.SatisfiesAllCond Λ → M.Valid φ}

@[simp, grind =]
theorem mem_logicOfClosureModelsUniv_iff {K : Type u} {Λ : Set ModelCondition} {φ : Formula K} :
    φ ∈ logicOfClosureModelsUniv.{u, w} Λ ↔
      ∀ (W : Type w) (M : ClosureModel K W), M.SatisfiesAllCond Λ → M.Valid φ := by rfl

/-- The logic $\mathsf{Log}(\mathbf{CM}_\Lambda)$ in the formula universe `Type u`. -/
abbrev logicOfClosureModels {K : Type u} (Λ : Set ModelCondition) : Set (Formula K) :=
  logicOfClosureModelsUniv.{u, u} Λ

end Papers.arxiv_2610_01433
