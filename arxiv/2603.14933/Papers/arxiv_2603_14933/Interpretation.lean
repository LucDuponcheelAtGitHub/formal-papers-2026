module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Enqvist-Pyk, "From Herbrand
   schemes to functional interpretation", arXiv:2603.14933, https://arxiv.org/abs/2603.14933.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_14933.Qfs
public import Papers.arxiv_2603_14933.Sequent

/-!
# Formulas as Types and the Winning Formula `winForm`

This module formalizes Section 4.1 of Sebastian Enqvist-Pyk,
*From Herbrand schemes to functional interpretation* (`arXiv:2603.14933`, `main.tex:865-959`):

- `evidenceTy` (`[A]`) and `counterEvidenceTy` (`⟨A⟩`) (`main.tex:869-881`).
- `winFormAux` and `winForm` (`main.tex:887-892`), defined by structural recursion on `Formula`
  together with renaming, simultaneous substitution, individual-variable substitution, and
  free-variable preservation lemmas.
- `Qfs.equiv_of_propConv` and **Proposition 3** (`winForm_equiv_of_conv`, `main.tex:950-953`):
  convertibility of evidence/counter-evidence terms yields `Qfs`-equivalence of winning formulas.
- **Proposition 4** (`winForm_of_quantifierFree`, `p:qf`, `main.tex:956-959`): for quantifier-free
  `A`, `winForm A u v = A`.
-/

public section

namespace Papers.arxiv_2603_14933

universe u v

variable {L : FirstOrder.Language.{u, v}}

/-! ### Type-Transport Helpers for Intrinsically Typed Terms -/

/-- Transport a typed term across a propositional type equality `h : U = V`. -/
@[expose]
def Term.castTy {Γ : List Ty} {U V : Ty} (h : U = V) (t : Term L Γ U) : Term L Γ V :=
  h ▸ t

@[simp]
theorem Term.castTy_rfl {Γ : List Ty} {U : Ty} (t : Term L Γ U) :
    t.castTy rfl = t := rfl

@[simp]
theorem Term.castTy_castTy {Γ : List Ty} {U V W : Ty} (h₁ : U = V) (h₂ : V = W)
    (t : Term L Γ U) : (t.castTy h₁).castTy h₂ = t.castTy (h₁.trans h₂) := by
  cases h₁; cases h₂; rfl

@[simp]
theorem Term.castTy_freeIndVars {Γ : List Ty} {U V : Ty} (h : U = V) (t : Term L Γ U) :
    (t.castTy h).freeIndVars = t.freeIndVars := by
  cases h; rfl

@[simp]
theorem Term.castTy_ren {Γ Δ : List Ty} {U V : Ty} (h : U = V)
    (ρ : ∀ {W}, Var Γ W → Var Δ W) (t : Term L Γ U) :
    (t.castTy h).ren ρ = (t.ren ρ).castTy h := by
  cases h; rfl

@[simp]
theorem Term.castTy_weaken {Γ : List Ty} {U V W : Ty} (h : U = V) (t : Term L Γ U) :
    (t.castTy h).weaken (W := W) = (t.weaken (W := W)).castTy h := by
  cases h; rfl

@[simp]
theorem Term.castTy_subst {Γ Δ : List Ty} {U V : Ty} (h : U = V)
    (σ : ∀ {W}, Var Γ W → Term L Δ W) (t : Term L Γ U) :
    (t.castTy h).subst σ = (t.subst σ).castTy h := by
  cases h; rfl

@[simp]
theorem Term.castTy_subst0 {Γ : List Ty} {U V W : Ty} (h : U = V)
    (t : Term L (W :: Γ) U) (s : Term L Γ W) :
    (t.castTy h).subst0 s = (t.subst0 s).castTy h := by
  cases h; rfl

@[simp]
theorem Term.castTy_substInd {Γ : List Ty} {U V : Ty} (h : U = V)
    (t : Term L Γ U) (s : Term L Γ .iota) (α : ℕ) :
    (t.castTy h).substInd s α = (t.substInd s α).castTy h := by
  cases h; rfl

/-- `Conv` is preserved by `Term.castTy`. -/
theorem Conv.castTy {Γ : List Ty} {U V : Ty} (h : U = V) {t₁ t₂ : Term L Γ U}
    (hc : Conv t₁ t₂) : Conv (t₁.castTy h) (t₂.castTy h) := by
  cases h; exact hc

@[simp]
theorem Term.castTy_inhabitant {Γ : List Ty} (c : L.Constants) {U V : Ty} (h : U = V) :
    (Term.inhabitant (Γ := Γ) c U).castTy h = Term.inhabitant (Γ := Γ) c V := by
  cases h; rfl

theorem Term.castTy_fst {Γ : List Ty} {U₁ U₂ V₁ V₂ : Ty} (hU : U₁ = U₂) (hV : V₁ = V₂)
    (hP : Ty.prod U₁ V₁ = Ty.prod U₂ V₂) (t : Term L Γ (.prod U₁ V₁)) :
    (t.castTy hP).fst = t.fst.castTy hU := by
  cases hU; cases hV; rfl

theorem Term.castTy_snd {Γ : List Ty} {U₁ U₂ V₁ V₂ : Ty} (hU : U₁ = U₂) (hV : V₁ = V₂)
    (hP : Ty.prod U₁ V₁ = Ty.prod U₂ V₂) (t : Term L Γ (.prod U₁ V₁)) :
    (t.castTy hP).snd = t.snd.castTy hV := by
  cases hU; cases hV; rfl

theorem Term.castTy_app {Γ : List Ty} {U₁ U₂ V₁ V₂ : Ty} (hU : U₁ = U₂) (hV : V₁ = V₂)
    (hA : Ty.arrow U₁ V₁ = Ty.arrow U₂ V₂)
    (f : Term L Γ (.arrow U₁ V₁)) (x : Term L Γ U₁) :
    (f.castTy hA).app (x.castTy hU) = (f.app x).castTy hV := by
  cases hU; cases hV; rfl

/-! ### Evidence Types `[A]` and Counter-Evidence Types `⟨A⟩` (`main.tex:869-881`) -/

mutual
  /-- Evidence type `[A]` of an extended formula (`main.tex:869-881`). -/
  @[expose]
  def evidenceTy {Γ : List Ty} : Formula L Γ → Ty
    | .rel _ _ => .box
    | .ex A => .prod .iota (.arrow (counterEvidenceTy A) (evidenceTy A))
    | .not A => .arrow (.arrow (counterEvidenceTy A) (evidenceTy A)) (counterEvidenceTy A)
    | .or A B =>
        .prod (.arrow (counterEvidenceTy A) (evidenceTy A))
          (.arrow (counterEvidenceTy B) (evidenceTy B))

  /-- Counter-evidence type `⟨A⟩` of an extended formula (`main.tex:869-881`). -/
  @[expose]
  def counterEvidenceTy {Γ : List Ty} : Formula L Γ → Ty
    | .rel _ _ => .box
    | .ex A =>
        .arrow (.prod .iota (.arrow (counterEvidenceTy A) (evidenceTy A)))
          (.arrow (.arrow (counterEvidenceTy A) (evidenceTy A)) (counterEvidenceTy A))
    | .not A => .arrow (counterEvidenceTy A) (evidenceTy A)
    | .or A B =>
        .prod
          (.arrow (.arrow (counterEvidenceTy A) (evidenceTy A))
            (.arrow (.arrow (counterEvidenceTy A) (evidenceTy A)) (counterEvidenceTy A)))
          (.arrow (.arrow (counterEvidenceTy B) (evidenceTy B))
            (.arrow (.arrow (counterEvidenceTy B) (evidenceTy B)) (counterEvidenceTy B)))
end

/-- Definitional check matching `main.tex:871`: `[∃ x A] = ι × ⟨¬ A⟩`. -/
theorem evidenceTy_ex {Γ : List Ty} (A : Formula L (.iota :: Γ)) :
    evidenceTy A.ex = .prod .iota (counterEvidenceTy A.not) := rfl

/-- Definitional check matching `main.tex:873`: `⟨∃ x A⟩ = [∃ x A] → [¬ A]`. -/
theorem counterEvidenceTy_ex {Γ : List Ty} (A : Formula L (.iota :: Γ)) :
    counterEvidenceTy A.ex = .arrow (evidenceTy A.ex) (evidenceTy A.not) := rfl

/-- Definitional check matching `main.tex:879`: `[A ∨ B] = ⟨¬ A⟩ × ⟨¬ B⟩`. -/
theorem evidenceTy_or {Γ : List Ty} (A B : Formula L Γ) :
    evidenceTy (A.or B) = .prod (counterEvidenceTy A.not) (counterEvidenceTy B.not) := rfl

/-- Definitional check matching `main.tex:881`:
`⟨A ∨ B⟩ = (⟨¬ A⟩ → [¬ A]) × (⟨¬ B⟩ → [¬ B])`. -/
theorem counterEvidenceTy_or {Γ : List Ty} (A B : Formula L Γ) :
    counterEvidenceTy (A.or B) =
      .prod (.arrow (counterEvidenceTy A.not) (evidenceTy A.not))
        (.arrow (counterEvidenceTy B.not) (evidenceTy B.not)) := rfl

/-- Simultaneous de Bruijn substitution preserves both `evidenceTy` and `counterEvidenceTy`. -/
theorem evidenceTy_and_counter_subst {Γ Δ : List Ty}
    (σ : ∀ {W}, Var Γ W → Term L Δ W) (A : Formula L Γ) :
    evidenceTy (A.subst σ) = evidenceTy A ∧
      counterEvidenceTy (A.subst σ) = counterEvidenceTy A := by
  induction A generalizing Δ with
  | rel _ _ => exact ⟨rfl, rfl⟩
  | or A B ihA ihB =>
    obtain ⟨hA1, hA2⟩ := ihA σ
    obtain ⟨hB1, hB2⟩ := ihB σ
    simp [evidenceTy, counterEvidenceTy, hA1, hA2, hB1, hB2]
  | not A ih =>
    obtain ⟨hA1, hA2⟩ := ih σ
    simp [evidenceTy, counterEvidenceTy, hA1, hA2]
  | ex A ih =>
    obtain ⟨hA1, hA2⟩ := ih (liftSubst σ)
    simp [evidenceTy, counterEvidenceTy, hA1, hA2]

/-- Simultaneous de Bruijn substitution preserves `evidenceTy`. -/
theorem evidenceTy_subst {Γ Δ : List Ty} (σ : ∀ {W}, Var Γ W → Term L Δ W) (A : Formula L Γ) :
    evidenceTy (A.subst σ) = evidenceTy A :=
  (evidenceTy_and_counter_subst σ A).1

/-- Simultaneous de Bruijn substitution preserves `counterEvidenceTy`. -/
theorem counterEvidenceTy_subst {Γ Δ : List Ty}
    (σ : ∀ {W}, Var Γ W → Term L Δ W) (A : Formula L Γ) :
    counterEvidenceTy (A.subst σ) = counterEvidenceTy A :=
  (evidenceTy_and_counter_subst σ A).2

/-- `Formula.subst0` preserves `evidenceTy`. -/
theorem evidenceTy_subst0 {Γ : List Ty} (A : Formula L (.iota :: Γ)) (t : Term L Γ .iota) :
    evidenceTy (A.subst0 t) = evidenceTy A :=
  evidenceTy_subst (subst0Env t) A

/-- `Formula.subst0` preserves `counterEvidenceTy`. -/
theorem counterEvidenceTy_subst0 {Γ : List Ty} (A : Formula L (.iota :: Γ)) (t : Term L Γ .iota) :
    counterEvidenceTy (A.subst0 t) = counterEvidenceTy A :=
  counterEvidenceTy_subst (subst0Env t) A

/-- Individual-variable substitution preserves both `evidenceTy` and `counterEvidenceTy`. -/
theorem evidenceTy_and_counter_substInd {Γ : List Ty} (A : Formula L Γ) (t : Term L Γ .iota)
    (α : ℕ) :
    evidenceTy (A.substInd t α) = evidenceTy A ∧
      counterEvidenceTy (A.substInd t α) = counterEvidenceTy A := by
  induction A with
  | rel _ _ => exact ⟨rfl, rfl⟩
  | or A B ihA ihB =>
    obtain ⟨hA1, hA2⟩ := ihA t
    obtain ⟨hB1, hB2⟩ := ihB t
    simp [evidenceTy, counterEvidenceTy, hA1, hA2, hB1, hB2]
  | not A ih =>
    obtain ⟨hA1, hA2⟩ := ih t
    simp [evidenceTy, counterEvidenceTy, hA1, hA2]
  | ex A ih =>
    obtain ⟨hA1, hA2⟩ := ih t.weaken
    simp [evidenceTy, counterEvidenceTy, hA1, hA2]

/-- `Formula.substInd` preserves `evidenceTy`. -/
theorem evidenceTy_substInd {Γ : List Ty} (A : Formula L Γ) (t : Term L Γ .iota) (α : ℕ) :
    evidenceTy (A.substInd t α) = evidenceTy A :=
  (evidenceTy_and_counter_substInd A t α).1

/-- `Formula.substInd` preserves `counterEvidenceTy`. -/
theorem counterEvidenceTy_substInd {Γ : List Ty} (A : Formula L Γ) (t : Term L Γ .iota) (α : ℕ) :
    counterEvidenceTy (A.substInd t α) = counterEvidenceTy A :=
  (evidenceTy_and_counter_substInd A t α).2

/-! ### Winning Formula `winFormAux` and `winForm` (`main.tex:887-892`) -/

/-- Extend a substitution `σ : Var Δ → Term L Γ` by mapping the head variable `.vz` to `t`. -/
@[expose]
def extendSubst {Δ Γ : List Ty} {U : Ty} (σ : ∀ {W}, Var Δ W → Term L Γ W) (t : Term L Γ U) :
    ∀ {W}, Var (U :: Δ) W → Term L Γ W
  | _, .vz => t
  | _, .vs x => σ x

/-- Structural winning formula `winFormAux σ A u v` evaluating `A : Formula L Δ` under the
quantifier-variable substitution `σ : Var Δ → Term L Γ`. -/
@[expose]
def winFormAux {Δ Γ : List Ty} (σ : ∀ {W}, Var Δ W → Term L Γ W) :
    (A : Formula L Δ) → Term L Γ (evidenceTy A) → Term L Γ (counterEvidenceTy A) → QfProp L Γ
  | .rel r ts, _, _ => .rel r (fun i ↦ (ts i).subst σ)
  | .ex A, u, v =>
      let v' := (v.app u).app u.snd
      winFormAux (extendSubst σ u.fst) A (u.snd.app v') v'
  | .or A B, u, v =>
      let v₁ := (v.fst.app u.fst).app u.fst
      let v₂ := (v.snd.app u.snd).app u.snd
      .or (winFormAux σ A (u.fst.app v₁) v₁) (winFormAux σ B (u.snd.app v₂) v₂)
  | .not A, u, v =>
      let v' := u.app v
      .not (winFormAux σ A (v.app v') v')

/-- The winning formula `|A|^u_v` (`main.tex:887-892`) for an extended formula `A : Formula L []`
and typed terms `u : [A]`, `v : ⟨A⟩` in any `λ`-context `Γ`. -/
@[expose]
def winForm {Γ : List Ty} (A : Formula L []) (u : Term L Γ (evidenceTy A))
    (v : Term L Γ (counterEvidenceTy A)) : QfProp L Γ :=
  winFormAux (fun x ↦ x.elim0) A u v

/-- Pointwise equal substitutions yield identical `winFormAux` formulas. -/
theorem winFormAux_congr {Δ Γ : List Ty} {σ₁ σ₂ : ∀ {W}, Var Δ W → Term L Γ W}
    (hσ : ∀ {W} (x : Var Δ W), σ₁ x = σ₂ x) (A : Formula L Δ)
    (u : Term L Γ (evidenceTy A)) (v : Term L Γ (counterEvidenceTy A)) :
    winFormAux σ₁ A u v = winFormAux σ₂ A u v := by
  induction A generalizing Γ with
  | rel r ts =>
    simp only [winFormAux]; congr 1; funext i; exact Term.subst_congr hσ (ts i)
  | or A B ihA ihB =>
    simp only [winFormAux]
    rw [ihA hσ, ihB hσ]
  | not A ih =>
    simp only [winFormAux]
    rw [ih hσ]
  | ex A ih =>
    simp only [winFormAux]
    refine ih (fun x ↦ ?_) _ _
    cases x with
    | vz => rfl
    | vs y => exact hσ y

private theorem castTy_or_steps {Γ : List Ty} {eA eA' cA cA' eB eB' cB cB' : Ty}
    (hA1 : eA' = eA) (hA2 : cA' = cA) (hB1 : eB' = eB) (hB2 : cB' = cB)
    (hE : Ty.prod (.arrow cA' eA') (.arrow cB' eB') = Ty.prod (.arrow cA eA) (.arrow cB eB))
    (hC : Ty.prod (.arrow (.arrow cA' eA') (.arrow (.arrow cA' eA') cA'))
            (.arrow (.arrow cB' eB') (.arrow (.arrow cB' eB') cB')) =
          Ty.prod (.arrow (.arrow cA eA) (.arrow (.arrow cA eA) cA))
            (.arrow (.arrow cB eB) (.arrow (.arrow cB eB) cB)))
    (u : Term L Γ (.prod (.arrow cA' eA') (.arrow cB' eB')))
    (v : Term L Γ (.prod (.arrow (.arrow cA' eA') (.arrow (.arrow cA' eA') cA'))
            (.arrow (.arrow cB' eB') (.arrow (.arrow cB' eB') cB')))) :
    (u.fst.app ((v.fst.app u.fst).app u.fst)).castTy hA1 =
      (u.castTy hE).fst.app (((v.castTy hC).fst.app (u.castTy hE).fst).app (u.castTy hE).fst) ∧
    ((v.fst.app u.fst).app u.fst).castTy hA2 =
      (((v.castTy hC).fst.app (u.castTy hE).fst).app (u.castTy hE).fst) ∧
    (u.snd.app ((v.snd.app u.snd).app u.snd)).castTy hB1 =
      (u.castTy hE).snd.app (((v.castTy hC).snd.app (u.castTy hE).snd).app (u.castTy hE).snd) ∧
    ((v.snd.app u.snd).app u.snd).castTy hB2 =
      (((v.castTy hC).snd.app (u.castTy hE).snd).app (u.castTy hE).snd) := by
  subst hA1; subst hA2; subst hB1; subst hB2; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem castTy_not_steps {Γ : List Ty} {eA eA' cA cA' : Ty}
    (hA1 : eA' = eA) (hA2 : cA' = cA)
    (hE : Ty.arrow (.arrow cA' eA') cA' = Ty.arrow (.arrow cA eA) cA)
    (hC : Ty.arrow cA' eA' = Ty.arrow cA eA)
    (u : Term L Γ (.arrow (.arrow cA' eA') cA')) (v : Term L Γ (.arrow cA' eA')) :
    (v.app (u.app v)).castTy hA1 = (v.castTy hC).app ((u.castTy hE).app (v.castTy hC)) ∧
    (u.app v).castTy hA2 = (u.castTy hE).app (v.castTy hC) := by
  subst hA1; subst hA2; exact ⟨rfl, rfl⟩

private theorem castTy_ex_steps {Γ : List Ty} {eA eA' cA cA' : Ty}
    (hA1 : eA' = eA) (hA2 : cA' = cA)
    (hE : Ty.prod .iota (.arrow cA' eA') = Ty.prod .iota (.arrow cA eA))
    (hC : Ty.arrow (.prod .iota (.arrow cA' eA')) (.arrow (.arrow cA' eA') cA') =
          Ty.arrow (.prod .iota (.arrow cA eA)) (.arrow (.arrow cA eA) cA))
    (u : Term L Γ (.prod .iota (.arrow cA' eA')))
    (v : Term L Γ (.arrow (.prod .iota (.arrow cA' eA')) (.arrow (.arrow cA' eA') cA'))) :
    u.fst = (u.castTy hE).fst ∧
    (u.snd.app ((v.app u).app u.snd)).castTy hA1 =
      (u.castTy hE).snd.app (((v.castTy hC).app (u.castTy hE)).app (u.castTy hE).snd) ∧
    ((v.app u).app u.snd).castTy hA2 =
      ((v.castTy hC).app (u.castTy hE)).app (u.castTy hE).snd := by
  subst hA1; subst hA2; exact ⟨rfl, rfl, rfl⟩

/-- `winFormAux` commutes with formula substitution `A.subst τ`. -/
theorem winFormAux_formula_subst {Δ₁ Δ₂ Γ : List Ty}
    (σ : ∀ {W}, Var Δ₂ W → Term L Γ W) (τ : ∀ {W}, Var Δ₁ W → Term L Δ₂ W)
    (A : Formula L Δ₁)
    (u : Term L Γ (evidenceTy (A.subst τ))) (v : Term L Γ (counterEvidenceTy (A.subst τ))) :
    winFormAux σ (A.subst τ) u v =
      winFormAux (fun x ↦ (τ x).subst σ) A
        (u.castTy (evidenceTy_subst τ A)) (v.castTy (counterEvidenceTy_subst τ A)) := by
  induction A generalizing Δ₂ Γ with
  | rel r ts =>
    simp only [Formula.subst_rel, winFormAux]
    congr 1; funext i; exact Term.subst_subst τ σ (ts i)
  | or A B ihA ihB =>
    obtain ⟨h1, h2, h3, h4⟩ := castTy_or_steps
      (evidenceTy_subst τ A) (counterEvidenceTy_subst τ A)
      (evidenceTy_subst τ B) (counterEvidenceTy_subst τ B)
      (evidenceTy_subst τ (A.or B)) (counterEvidenceTy_subst τ (A.or B)) u v
    simp only [Formula.subst_or, winFormAux]
    rw [ihA σ τ, ihB σ τ]
    exact congrArg₂ QfProp.or (congrArg₂ (winFormAux _ A) h1 h2) (congrArg₂ (winFormAux _ B) h3 h4)
  | not A ih =>
    obtain ⟨h1, h2⟩ := castTy_not_steps
      (evidenceTy_subst τ A) (counterEvidenceTy_subst τ A)
      (evidenceTy_subst τ A.not) (counterEvidenceTy_subst τ A.not) u v
    simp only [Formula.subst_not, winFormAux]
    rw [ih σ τ]
    exact congrArg QfProp.not (congrArg₂ (winFormAux _ A) h1 h2)
  | ex A ih =>
    obtain ⟨h0, h1, h2⟩ := castTy_ex_steps
      (evidenceTy_subst (liftSubst τ) A) (counterEvidenceTy_subst (liftSubst τ) A)
      (evidenceTy_subst τ A.ex) (counterEvidenceTy_subst τ A.ex) u v
    simp only [Formula.subst_ex, winFormAux]
    rw [ih (extendSubst σ u.fst) (liftSubst τ)]
    refine (winFormAux_congr (fun x ↦ ?_) A _ _).trans (congrArg₂ (winFormAux _ A) h1 h2)
    cases x with
    | vz => exact h0
    | vs y =>
      rw [liftSubst_vs, Term.subst_weaken]
      rfl

/-- Atomic case of `winForm` (`main.tex:888`). -/
@[simp]
theorem winForm_rel {Γ : List Ty} {n : ℕ} (r : L.Relations n)
    (ts : Fin n → Term L [] .iota)
    (u : Term L Γ (evidenceTy (.rel r ts))) (v : Term L Γ (counterEvidenceTy (.rel r ts))) :
    winForm (.rel r ts) u v = .rel r (fun i ↦ (ts i).liftClosed) := by
  simp only [winForm, winFormAux]
  congr 1; funext i
  exact Term.subst_nil (ts i) (fun x ↦ x.elim0)

/-- Disjunction case of `winForm` (`main.tex:890`). -/
theorem winForm_or {Γ : List Ty} (A B : Formula L [])
    (u : Term L Γ (evidenceTy (A.or B))) (v : Term L Γ (counterEvidenceTy (A.or B))) :
    winForm (A.or B) u v =
      .or (winForm A (u.fst.app ((v.fst.app u.fst).app u.fst)) ((v.fst.app u.fst).app u.fst))
        (winForm B (u.snd.app ((v.snd.app u.snd).app u.snd)) ((v.snd.app u.snd).app u.snd)) :=
  rfl

/-- Negation case of `winForm` (`main.tex:891`). -/
theorem winForm_not {Γ : List Ty} (A : Formula L [])
    (u : Term L Γ (evidenceTy A.not)) (v : Term L Γ (counterEvidenceTy A.not)) :
    winForm A.not u v = .not (winForm A (v.app (u.app v)) (u.app v)) :=
  rfl

/-- Existential case of `winForm` (`main.tex:889`):
`|∃ x A|^u_v = |A[π₁(u)/x]|^{(π₂(u))((v(u))(π₂(u)))}_{(v(u))(π₂(u))}` (for `Γ = []`). -/
theorem winForm_ex (A : Formula L [.iota])
    (u : Term L [] (evidenceTy A.ex)) (v : Term L [] (counterEvidenceTy A.ex)) :
    winForm A.ex u v =
      winForm (A.subst0 u.fst)
        ((u.snd.app ((v.app u).app u.snd)).castTy (evidenceTy_subst0 A u.fst).symm)
        (((v.app u).app u.snd).castTy (counterEvidenceTy_subst0 A u.fst).symm) := by
  have hsub := winFormAux_formula_subst (fun x ↦ x.elim0) (subst0Env u.fst) A
    ((u.snd.app ((v.app u).app u.snd)).castTy (evidenceTy_subst0 A u.fst).symm)
    (((v.app u).app u.snd).castTy (counterEvidenceTy_subst0 A u.fst).symm)
  have h1 : (((u.snd.app ((v.app u).app u.snd)).castTy (evidenceTy_subst0 A u.fst).symm).castTy
      (evidenceTy_subst (subst0Env u.fst) A)) = u.snd.app ((v.app u).app u.snd) :=
    Term.castTy_castTy _ _ _
  have h2 : ((((v.app u).app u.snd).castTy (counterEvidenceTy_subst0 A u.fst).symm).castTy
      (counterEvidenceTy_subst (subst0Env u.fst) A)) = (v.app u).app u.snd :=
    Term.castTy_castTy _ _ _
  have hsub' : winFormAux (fun x ↦ x.elim0) (A.subst (subst0Env u.fst))
      ((u.snd.app ((v.app u).app u.snd)).castTy (evidenceTy_subst0 A u.fst).symm)
      (((v.app u).app u.snd).castTy (counterEvidenceTy_subst0 A u.fst).symm) =
      winFormAux (fun x ↦ (subst0Env u.fst x).subst (fun y ↦ y.elim0)) A
        (u.snd.app ((v.app u).app u.snd)) ((v.app u).app u.snd) :=
    hsub.trans (congrArg₂ (winFormAux _ A) h1 h2)
  refine (winFormAux_congr (fun x ↦ ?_) A _ _).trans hsub'.symm
  cases x with
  | vz =>
    simp only [extendSubst, subst0Env_vz]
    exact (Term.subst_bvar u.fst).symm.trans (Term.subst_congr (fun y ↦ y.elim0) u.fst)
  | vs y => exact y.elim0

/-- `winFormAux` commutes with de Bruijn renaming `ρ`. -/
theorem winFormAux_ren {Δ Γ₁ Γ₂ : List Ty}
    (σ : ∀ {W}, Var Δ W → Term L Γ₁ W) (ρ : ∀ {W}, Var Γ₁ W → Var Γ₂ W)
    (A : Formula L Δ) (u : Term L Γ₁ (evidenceTy A)) (v : Term L Γ₁ (counterEvidenceTy A)) :
    (winFormAux σ A u v).ren ρ =
      winFormAux (fun x ↦ (σ x).ren ρ) A (u.ren ρ) (v.ren ρ) := by
  induction A generalizing Γ₁ Γ₂ with
  | rel r ts =>
    simp only [winFormAux, QfProp.ren]
    congr 1; funext i; exact Term.ren_subst σ ρ (ts i)
  | or A B ihA ihB =>
    simp only [winFormAux, QfProp.ren]
    rw [ihA σ ρ, ihB σ ρ]
    rfl
  | not A ih =>
    simp only [winFormAux, QfProp.ren]
    rw [ih σ ρ]
    rfl
  | ex A ih =>
    simp only [winFormAux]
    rw [ih (extendSubst σ u.fst) ρ]
    simp only [Term.ren]
    refine winFormAux_congr (fun x ↦ ?_) A _ _
    cases x <;> rfl

/-- `winForm` commutes with de Bruijn renaming `ρ`. -/
theorem winForm_ren {Γ₁ Γ₂ : List Ty} (ρ : ∀ {W}, Var Γ₁ W → Var Γ₂ W)
    (A : Formula L []) (u : Term L Γ₁ (evidenceTy A)) (v : Term L Γ₁ (counterEvidenceTy A)) :
    (winForm A u v).ren ρ = winForm A (u.ren ρ) (v.ren ρ) := by
  unfold winForm
  rw [winFormAux_ren]
  exact winFormAux_congr (fun x ↦ x.elim0) A _ _

/-- `winFormAux` commutes with simultaneous de Bruijn substitution `τ` on the target context. -/
theorem winFormAux_subst_env {Δ Γ₁ Γ₂ : List Ty}
    (σ : ∀ {W}, Var Δ W → Term L Γ₁ W) (τ : ∀ {W}, Var Γ₁ W → Term L Γ₂ W)
    (A : Formula L Δ) (u : Term L Γ₁ (evidenceTy A)) (v : Term L Γ₁ (counterEvidenceTy A)) :
    (winFormAux σ A u v).subst τ =
      winFormAux (fun x ↦ (σ x).subst τ) A (u.subst τ) (v.subst τ) := by
  induction A generalizing Γ₁ Γ₂ with
  | rel r ts =>
    simp only [winFormAux, QfProp.subst]
    congr 1; funext i; exact Term.subst_subst σ τ (ts i)
  | or A B ihA ihB =>
    simp only [winFormAux, QfProp.subst]
    rw [ihA σ τ, ihB σ τ]
    rfl
  | not A ih =>
    simp only [winFormAux, QfProp.subst]
    rw [ih σ τ]
    rfl
  | ex A ih =>
    simp only [winFormAux]
    rw [ih (extendSubst σ u.fst) τ]
    simp only [Term.subst]
    refine winFormAux_congr (fun x ↦ ?_) A _ _
    cases x <;> rfl

/-- `winForm` commutes with simultaneous de Bruijn substitution `τ`. -/
theorem winForm_subst_env {Γ₁ Γ₂ : List Ty} (τ : ∀ {W}, Var Γ₁ W → Term L Γ₂ W)
    (A : Formula L []) (u : Term L Γ₁ (evidenceTy A)) (v : Term L Γ₁ (counterEvidenceTy A)) :
    (winForm A u v).subst τ = winForm A (u.subst τ) (v.subst τ) := by
  unfold winForm
  rw [winFormAux_subst_env]
  exact winFormAux_congr (fun x ↦ x.elim0) A _ _

/-- `winForm` commutes with single-variable substitution `subst0`. -/
theorem winForm_subst0_env {Γ : List Ty} {W : Ty}
    (A : Formula L []) (u : Term L (W :: Γ) (evidenceTy A))
    (v : Term L (W :: Γ) (counterEvidenceTy A)) (w : Term L Γ W) :
    (winForm A u v).subst0 w = winForm A (u.subst0 w) (v.subst0 w) :=
  winForm_subst_env (subst0Env w) A u v

/-- `winFormAux` commutes with individual-variable substitution `substInd`. -/
theorem winFormAux_substInd {Δ Γ : List Ty}
    (σ : ∀ {W}, Var Δ W → Term L Γ W) (A : Formula L Δ)
    (u : Term L Γ (evidenceTy A)) (v : Term L Γ (counterEvidenceTy A))
    (t₀ : Term L Δ .iota) (t₁ : Term L Γ .iota) (α : ℕ)
    (ht : t₀.subst (fun x ↦ (σ x).substInd t₁ α) = t₁) :
    (winFormAux σ A u v).substInd t₁ α =
      winFormAux (fun x ↦ (σ x).substInd t₁ α) (A.substInd t₀ α)
        ((u.substInd t₁ α).castTy (evidenceTy_substInd A t₀ α).symm)
        ((v.substInd t₁ α).castTy (counterEvidenceTy_substInd A t₀ α).symm) := by
  induction A generalizing Γ with
  | rel r ts =>
    simp only [winFormAux, QfProp.substInd, Formula.substInd_rel]
    congr 1; funext i; exact Term.substInd_subst σ (ts i) t₀ t₁ α ht
  | or A B ihA ihB =>
    obtain ⟨h1, h2, h3, h4⟩ := castTy_or_steps
      (evidenceTy_substInd A t₀ α).symm (counterEvidenceTy_substInd A t₀ α).symm
      (evidenceTy_substInd B t₀ α).symm (counterEvidenceTy_substInd B t₀ α).symm
      (evidenceTy_substInd (A.or B) t₀ α).symm (counterEvidenceTy_substInd (A.or B) t₀ α).symm
      (u.substInd t₁ α) (v.substInd t₁ α)
    simp only [Formula.substInd_or, winFormAux, QfProp.substInd]
    rw [ihA σ _ _ t₀ t₁ ht, ihB σ _ _ t₀ t₁ ht]
    simp only [Term.substInd]
    exact congrArg₂ QfProp.or (congrArg₂ (winFormAux _ _) h1 h2) (congrArg₂ (winFormAux _ _) h3 h4)
  | not A ih =>
    obtain ⟨h1, h2⟩ := castTy_not_steps
      (evidenceTy_substInd A t₀ α).symm (counterEvidenceTy_substInd A t₀ α).symm
      (evidenceTy_substInd A.not t₀ α).symm (counterEvidenceTy_substInd A.not t₀ α).symm
      (u.substInd t₁ α) (v.substInd t₁ α)
    simp only [Formula.substInd_not, winFormAux, QfProp.substInd]
    rw [ih σ _ _ t₀ t₁ ht]
    simp only [Term.substInd]
    exact congrArg QfProp.not (congrArg₂ (winFormAux _ _) h1 h2)
  | ex A ih =>
    obtain ⟨h0, h1, h2⟩ := castTy_ex_steps
      (evidenceTy_substInd A t₀.weaken α).symm (counterEvidenceTy_substInd A t₀.weaken α).symm
      (evidenceTy_substInd A.ex t₀ α).symm (counterEvidenceTy_substInd A.ex t₀ α).symm
      (u.substInd t₁ α) (v.substInd t₁ α)
    have ht' : t₀.weaken.subst (fun x ↦ (extendSubst σ u.fst x).substInd t₁ α) = t₁ := by
      rw [Term.subst_weaken]; exact ht
    have hstep := ih (extendSubst σ u.fst) (u.snd.app ((v.app u).app u.snd)) ((v.app u).app u.snd)
      t₀.weaken t₁ ht'
    have hcomp : ∀ {W} (x : Var (.iota :: _) W),
        (extendSubst σ u.fst x).substInd t₁ α =
          extendSubst (fun y ↦ (σ y).substInd t₁ α) (u.substInd t₁ α).fst x := by
      intro W x; cases x <;> rfl
    rw [winFormAux_congr hcomp (A.substInd t₀.weaken α)] at hstep
    simp only [Formula.substInd_ex, winFormAux] at hstep ⊢
    rw [hstep]
    simp only [Term.substInd]
    refine (winFormAux_congr (fun x ↦ ?_) _ _ _).trans (congrArg₂ (winFormAux _ _) h1 h2)
    cases x with
    | vz => exact h0
    | vs y => rfl

/-- `winForm` commutes with `substInd` for a closed-context replacement term `t : Term L [] .iota`.
-/
theorem winForm_substInd {Γ : List Ty} (A : Formula L [])
    (u : Term L Γ (evidenceTy A)) (v : Term L Γ (counterEvidenceTy A))
    (t : Term L [] .iota) (α : ℕ) :
    (winForm A u v).substInd t.liftClosed α =
      winForm (A.substInd t α)
        ((u.substInd t.liftClosed α).castTy (evidenceTy_substInd A t α).symm)
        ((v.substInd t.liftClosed α).castTy (counterEvidenceTy_substInd A t α).symm) := by
  unfold winForm
  have ht : t.subst (fun x ↦ (x.elim0 : Term L Γ _).substInd t.liftClosed α) = t.liftClosed :=
    Term.subst_nil t _
  rw [winFormAux_substInd (fun x ↦ x.elim0) A u v t t.liftClosed α ht]
  exact winFormAux_congr (fun x ↦ x.elim0) (A.substInd t α) _ _

/-- Free individual variables of `winFormAux` are bounded by those of `σ`, `A`, `u`, and `v`. -/
theorem winFormAux_freeIndVars_subset {Δ Γ : List Ty}
    (σ : ∀ {W}, Var Δ W → Term L Γ W) {S : Finset ℕ}
    (hσ : ∀ {W} (x : Var Δ W), (σ x).freeIndVars ⊆ S) (A : Formula L Δ)
    (u : Term L Γ (evidenceTy A)) (v : Term L Γ (counterEvidenceTy A)) :
    (winFormAux σ A u v).freeIndVars ⊆ A.freeIndVars ∪ S ∪ u.freeIndVars ∪ v.freeIndVars := by
  induction A generalizing Γ S with
  | rel r ts =>
    intro x hx
    simp only [winFormAux, QfProp.freeIndVars, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
    obtain ⟨i, hi⟩ := hx
    rcases Finset.mem_union.mp (Term.freeIndVars_subst_subset σ hσ (ts i) hi) with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h1⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h2))
  | or A B ihA ihB =>
    intro x hx
    simp only [winFormAux, QfProp.freeIndVars, Finset.mem_union] at hx
    rcases hx with hA | hB
    · have h := ihA σ hσ _ _ hA
      simp only [Term.freeIndVars, Formula.freeIndVars_or, Finset.mem_union] at h ⊢
      tauto
    · have h := ihB σ hσ _ _ hB
      simp only [Term.freeIndVars, Formula.freeIndVars_or, Finset.mem_union] at h ⊢
      tauto
  | not A ih =>
    intro x hx
    have h := ih σ hσ _ _ hx
    simp only [Term.freeIndVars, Formula.freeIndVars_not, Finset.mem_union] at h ⊢
    tauto
  | ex A ih =>
    intro x hx
    have hσ' : ∀ {W} (y : Var (.iota :: _) W),
        (extendSubst σ u.fst y).freeIndVars ⊆ S ∪ u.freeIndVars := by
      intro W y
      cases y with
      | vz => exact Finset.subset_union_right
      | vs z => exact (hσ z).trans Finset.subset_union_left
    have h := ih (extendSubst σ u.fst) hσ' _ _ hx
    simp only [Term.freeIndVars, Formula.freeIndVars_ex, Finset.mem_union] at h ⊢
    tauto

/-- Free individual variables of `winForm A u v` are bounded by
`A.freeIndVars ∪ u.freeIndVars ∪ v.freeIndVars`. -/
theorem winForm_freeIndVars_subset {Γ : List Ty} (A : Formula L [])
    (u : Term L Γ (evidenceTy A)) (v : Term L Γ (counterEvidenceTy A)) :
    (winForm A u v).freeIndVars ⊆ A.freeIndVars ∪ u.freeIndVars ∪ v.freeIndVars := by
  have h := winFormAux_freeIndVars_subset (fun x ↦ x.elim0) (S := ∅) (fun x ↦ x.elim0) A u v
  simpa [winForm] using h

/-! ### Convertibility Congruence and Propositions 3 & 4 (`main.tex:950-959`) -/

mutual
  /-- Pointwise convertible substitutions produce convertible terms. -/
  theorem Conv.subst_args {Δ Γ : List Ty} {U : Ty} (s : Term L Δ U)
      {σ₀ σ₁ : ∀ {W}, Var Δ W → Term L Γ W}
      (hσ : ∀ {W} (x : Var Δ W), Conv (σ₀ x) (σ₁ x)) :
      Conv (s.subst σ₀) (s.subst σ₁) := by
    match s with
    | .bvar x => exact hσ x
    | .fvar _ => exact .refl _
    | .func f ts => exact Conv.func f (fun i ↦ Conv.subst_args (ts i) hσ)
    | .eps => exact .refl _
    | .pair s₁ s₂ => exact Conv.pair (Conv.subst_args s₁ hσ) (Conv.subst_args s₂ hσ)
    | .fst s => exact Conv.fst (Conv.subst_args s hσ)
    | .snd s => exact Conv.snd (Conv.subst_args s hσ)
    | .lam s =>
      refine Conv.lam (Conv.subst_args s (fun x ↦ ?_))
      cases x with
      | vz => exact .refl _
      | vs y => exact Conv.ren (fun z ↦ .vs z) (hσ y)
    | .app s₁ s₂ => exact Conv.app (Conv.subst_args s₁ hσ) (Conv.subst_args s₂ hσ)
    | .ite A u v =>
      exact Conv.ite (PropConv.subst_args A hσ) (Conv.subst_args u hσ) (Conv.subst_args v hσ)

  /-- Pointwise convertible substitutions produce convertible propositions. -/
  theorem PropConv.subst_args {Δ Γ : List Ty} (A : QfProp L Δ)
      {σ₀ σ₁ : ∀ {W}, Var Δ W → Term L Γ W}
      (hσ : ∀ {W} (x : Var Δ W), Conv (σ₀ x) (σ₁ x)) :
      PropConv (A.subst σ₀) (A.subst σ₁) := by
    match A with
    | .rel r ts => exact PropConv.rel r (fun i ↦ Conv.subst_args (ts i) hσ)
    | .eq u v => exact PropConv.eq (Conv.subst_args u hσ) (Conv.subst_args v hσ)
    | .or A B => exact PropConv.or (PropConv.subst_args A hσ) (PropConv.subst_args B hσ)
    | .not A => exact PropConv.not (PropConv.subst_args A hσ)
end

/-- Every single proposition rewrite step `PropStep A B` yields `Qfs.Equiv A B`. -/
theorem Qfs.equiv_of_propStep {Γ : List Ty} {A B : QfProp L Γ} (h : PropStep A B) :
    Qfs.Equiv A B := by
  match h with
  | @PropStep.relArg _ _ n r ts i s' hs =>
    let C : QfProp L (.iota :: Γ) :=
      .rel r (Function.update (fun j ↦ (ts j).weaken (W := .iota)) i (.bvar .vz))
    have hC1 : C.subst0 (ts i) = .rel r ts := by
      simp only [C, QfProp.subst0_rel]
      congr 1; funext j
      by_cases hj : j = i
      · subst hj; simp [Function.update_self]
      · simp [Function.update_of_ne hj, Term.subst0_weaken]
    have hC2 : C.subst0 s' = .rel r (Function.update ts i s') := by
      simp only [C, QfProp.subst0_rel]
      congr 1; funext j
      by_cases hj : j = i
      · subst hj; simp [Function.update_self]
      · simp [Function.update_of_ne hj, Term.subst0_weaken]
    rw [← hC1, ← hC2]
    exact Qfs.equiv_subst0 C (.conv (.rel _ _ hs))
  | @PropStep.eqL _ _ U u u' v hs =>
    let C : QfProp L (U :: Γ) := .eq (.bvar .vz) (v.weaken (W := U))
    have h1 : C.subst0 u = .eq u v := by simp [C, Term.subst0_weaken]
    have h2 : C.subst0 u' = .eq u' v := by simp [C, Term.subst0_weaken]
    rw [← h1, ← h2]
    exact Qfs.equiv_subst0 C (.conv (.rel _ _ hs))
  | @PropStep.eqR _ _ U u v v' hs =>
    let C : QfProp L (U :: Γ) := .eq (u.weaken (W := U)) (.bvar .vz)
    have h1 : C.subst0 v = .eq u v := by simp [C, Term.subst0_weaken]
    have h2 : C.subst0 v' = .eq u v' := by simp [C, Term.subst0_weaken]
    rw [← h1, ← h2]
    exact Qfs.equiv_subst0 C (.conv (.rel _ _ hs))
  | PropStep.orL B h' => exact Qfs.equiv_or (Qfs.equiv_of_propStep h') (Qfs.equiv_refl B)
  | PropStep.orR A h' => exact Qfs.equiv_or (Qfs.equiv_refl A) (Qfs.equiv_of_propStep h')
  | PropStep.notCong h' => exact Qfs.equiv_not (Qfs.equiv_of_propStep h')

/-- Any `PropConv A B` yields `Qfs.Equiv A B`. -/
theorem Qfs.equiv_of_propConv {Γ : List Ty} {A B : QfProp L Γ} (h : PropConv A B) :
    Qfs.Equiv A B := by
  induction h with
  | rel _ _ hs => exact Qfs.equiv_of_propStep hs
  | refl A => exact Qfs.equiv_refl A
  | symm _ _ _ ih => exact Qfs.equiv_symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Qfs.equiv_trans ih₁ ih₂

/-- Congruence of `winFormAux` under `Conv` on the substitution, evidence, and counter-evidence.
-/
theorem propConv_winFormAux {Δ Γ : List Ty} {σ₀ σ₁ : ∀ {W}, Var Δ W → Term L Γ W}
    (hσ : ∀ {W} (x : Var Δ W), Conv (σ₀ x) (σ₁ x)) (A : Formula L Δ)
    {u₀ u₁ : Term L Γ (evidenceTy A)} {v₀ v₁ : Term L Γ (counterEvidenceTy A)}
    (hu : Conv u₀ u₁) (hv : Conv v₀ v₁) :
    PropConv (winFormAux σ₀ A u₀ v₀) (winFormAux σ₁ A u₁ v₁) := by
  induction A generalizing Γ with
  | rel r ts => exact PropConv.rel r (fun i ↦ Conv.subst_args (ts i) hσ)
  | or A B ihA ihB =>
    have hv₁ := Conv.app (Conv.app (Conv.fst hv) (Conv.fst hu)) (Conv.fst hu)
    have hu₁ := Conv.app (Conv.fst hu) hv₁
    have hv₂ := Conv.app (Conv.app (Conv.snd hv) (Conv.snd hu)) (Conv.snd hu)
    have hu₂ := Conv.app (Conv.snd hu) hv₂
    exact PropConv.or (ihA hσ hu₁ hv₁) (ihB hσ hu₂ hv₂)
  | not A ih =>
    have hv' := Conv.app hu hv
    have hu' := Conv.app hv hv'
    exact PropConv.not (ih hσ hu' hv')
  | ex A ih =>
    have hv' := Conv.app (Conv.app hv hu) (Conv.snd hu)
    have hu' := Conv.app (Conv.snd hu) hv'
    refine ih (fun x ↦ ?_) hu' hv'
    cases x with
    | vz => exact Conv.fst hu
    | vs y => exact hσ y

/-- `winForm` preserves `PropConv` across convertible evidence and counter-evidence terms. -/
theorem propConv_winForm {Γ : List Ty} (A : Formula L [])
    {u₀ u₁ : Term L Γ (evidenceTy A)} {v₀ v₁ : Term L Γ (counterEvidenceTy A)}
    (hu : Conv u₀ u₁) (hv : Conv v₀ v₁) :
    PropConv (winForm A u₀ v₀) (winForm A u₁ v₁) :=
  propConv_winFormAux (fun x ↦ x.elim0) A hu hv

/-- **Proposition 3** (`main.tex:950-953`): if `u₀ ≡ u₁` and `v₀ ≡ v₁`, then
`QF ⊢ |A|^{u₀}_{v₀} ↔ |A|^{u₁}_{v₁}`. -/
theorem winForm_equiv_of_conv {Γ : List Ty} (A : Formula L [])
    {u₀ u₁ : Term L Γ (evidenceTy A)} {v₀ v₁ : Term L Γ (counterEvidenceTy A)}
    (hu : Conv u₀ u₁) (hv : Conv v₀ v₁) :
    Qfs.Equiv (winForm A u₀ v₀) (winForm A u₁ v₁) :=
  Qfs.equiv_of_propConv (propConv_winForm A hu hv)

/-- `Qfs.Equiv` congruence of `winForm (A.subst0 t)` in `t`, `u`, and `v`. -/
theorem winForm_subst0_equiv_of_conv (A : Formula L [.iota])
    {t₀ t₁ : Term L [] .iota} (ht : Conv t₀ t₁)
    {u₀ : Term L [] (evidenceTy (A.subst0 t₀))} {u₁ : Term L [] (evidenceTy (A.subst0 t₁))}
    {v₀ : Term L [] (counterEvidenceTy (A.subst0 t₀))}
    {v₁ : Term L [] (counterEvidenceTy (A.subst0 t₁))}
    (hu : Conv (u₀.castTy (evidenceTy_subst0 A t₀)) (u₁.castTy (evidenceTy_subst0 A t₁)))
    (hv : Conv (v₀.castTy (counterEvidenceTy_subst0 A t₀))
      (v₁.castTy (counterEvidenceTy_subst0 A t₁))) :
    Qfs.Equiv (winForm (A.subst0 t₀) u₀ v₀) (winForm (A.subst0 t₁) u₁ v₁) := by
  have h0 := winFormAux_formula_subst (fun x ↦ x.elim0) (subst0Env t₀) A u₀ v₀
  have h1 := winFormAux_formula_subst (fun x ↦ x.elim0) (subst0Env t₁) A u₁ v₁
  change Qfs.Equiv (winFormAux (fun x ↦ x.elim0) (A.subst (subst0Env t₀)) u₀ v₀)
    (winFormAux (fun x ↦ x.elim0) (A.subst (subst0Env t₁)) u₁ v₁)
  rw [h0, h1]
  refine Qfs.equiv_of_propConv (propConv_winFormAux (fun x ↦ ?_) A hu hv)
  cases x with
  | vz =>
    simp only [subst0Env_vz]
    have ht0 : t₀.subst (fun y ↦ y.elim0) = t₀ :=
      (Term.subst_congr (fun y ↦ y.elim0) t₀).trans (Term.subst_bvar t₀)
    have ht1 : t₁.subst (fun y ↦ y.elim0) = t₁ :=
      (Term.subst_congr (fun y ↦ y.elim0) t₁).trans (Term.subst_bvar t₁)
    rw [ht0, ht1]
    exact ht
  | vs y => exact y.elim0

/-- **Proposition 4** (`p:qf`, `main.tex:956-959`): if `A` is quantifier-free, then
`|A|^u_v = A` (lifted into the ambient `λ`-context `Γ`). -/
theorem winForm_of_quantifierFree {Γ : List Ty} (A : Formula L []) (h : A.IsQuantifierFree)
    (u : Term L Γ (evidenceTy A)) (v : Term L Γ (counterEvidenceTy A)) :
    winForm A u v = (A.toQfProp h).liftClosed := by
  have aux : ∀ {Δ : List Ty} (σ : ∀ {W}, Var Δ W → Term L Γ W) (B : Formula L Δ)
      (hB : B.IsQuantifierFree) (u' : Term L Γ (evidenceTy B))
      (v' : Term L Γ (counterEvidenceTy B)),
      winFormAux σ B u' v' = (B.toQfProp hB).subst σ := by
    intro Δ σ B
    induction B with
    | rel _ _ => intro _ _ _; rfl
    | or B₁ B₂ ih₁ ih₂ =>
      intro hB u' v'
      simp only [winFormAux, Formula.toQfProp_or, QfProp.subst]
      rw [ih₁ σ hB.1, ih₂ σ hB.2]
    | not B ih =>
      intro hB u' v'
      simp only [winFormAux, Formula.toQfProp_not, QfProp.subst]
      rw [ih σ hB]
    | ex _ => intro hB; exact False.elim hB
  rw [winForm, aux (fun x ↦ x.elim0) A h u v]
  exact QfProp.subst_nil (A.toQfProp h) (fun x ↦ x.elim0)

/-- **Proposition 4** (`p:qf`, `main.tex:956-959`) specialized to the empty `λ`-context `Γ = []`:
if `A : Formula L []` is quantifier-free, then `|A|^u_v = A` literally. -/
theorem winForm_of_quantifierFree_closed (A : Formula L []) (h : A.IsQuantifierFree)
    (u : Term L [] (evidenceTy A)) (v : Term L [] (counterEvidenceTy A)) :
    winForm A u v = A.toQfProp h := by
  rw [winForm_of_quantifierFree A h u v]
  exact QfProp.liftClosed_nil (A.toQfProp h)

end Papers.arxiv_2603_14933
