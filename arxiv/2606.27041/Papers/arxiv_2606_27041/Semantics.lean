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

public import Papers.arxiv_2606_27041.Syntax
import Mathlib.Tactic.Tauto

/-!
# Many-Sorted Kripke Semantics, Frame-Soundness, and Barcan Countermodel

This module formalizes the many-sorted Kripke frames, models, satisfaction relation (Section 2,
Section 4, and Appendix Table 1), the Soundness and Frame-Soundness theorems (Theorem 1 and
Section 3.3), and the countermodel demonstrating that the polyadic Barcan axiom is unsound without
its syntactic side condition (Section 3.3) from *Formalizing a Many-Sorted Hybrid Polyadic Modal
Logic in Lean* (`arXiv:2606.27041`).

## Main definitions

- `WProd`: $S$-sorted Cartesian product of worlds along a list of sorts.
- `Frame`, `Model`, `Assignment`, `Assignment.IsVariant`, `Assignment.update`, `Model.updateNom`:
  many-sorted Kripke frames, models, Tarski-style variable assignments, and valuation variants.
- `Sat`: the $S$-sorted satisfaction relation of Appendix Table 1, extended simultaneously to
  formula lists via `WProd`.
- `ValidInModel`, `ValidInFrame`, `ModClass`, `FrClass`, `ValidInFr`, `LocalEntails`:
  validity in models and frames, axiomatically defined model/frame classes, and local semantic
  entailment.

## Main results

- `frClass_subset_modClass`: $Fr(\Lambda) \subseteq Mod(\Lambda)$.
- `soundness`: every theorem of $\mathcal{H}_{\mathbf{\Sigma}}(@, \forall) + \Lambda$ is valid
  in $Fr(\Lambda)$.
- `frame_soundness` (Theorem 1): local syntactic consequence
  $\Gamma \vdash^s_\Lambda \varphi$ implies local semantic entailment
  $\Gamma \vDash^s_{Fr(\Lambda)} \varphi$.
- `barcan_without_sidecondition_unsound`: explicit 2-world countermodel refuting the polyadic
  Barcan axiom without the non-freeness side condition (Section 3.3).
-/

public section

namespace Papers.arxiv_2606_27041

universe u v

/-- The $S$-sorted Cartesian product of worlds $W_{s_1} \times \dots \times W_{s_n}$ indexed by a
list of sorts (Section 4). -/
@[expose, reducible] def WProd {sig : Signature.{u}} (W : sig.S → Type v) : List sig.S → Type v
  | [] => PEmpty
  | [s] => W s
  | s :: s₂ :: tl => W s × WProd W (s₂ :: tl)

/-- For any non-empty sort list `dom`, `WProd W (range :: dom)` is definitionally equal to
`W range × WProd W dom`. -/
theorem wprod_cons_eq {sig : Signature.{u}} (W : sig.S → Type v) (range : sig.S)
    {dom : List sig.S} (hdom : dom ≠ []) :
    WProd W (range :: dom) = (W range × WProd W dom) := by
  cases dom with
  | nil => exact absurd rfl hdom
  | cons _ _ => rfl

/-- A many-sorted $\mathbf{\Sigma}$-frame $\mathcal{F} = (W, (R_\sigma)_{\sigma \in \Sigma},
N^{\mathcal{F}})$ (Sections 2 and 4). -/
structure Frame (sig : Signature.{u}) : Type (max u (v + 1)) where
  /-- The $S$-sorted family of world sets $W_s$. -/
  W : sig.S → Type v
  /-- Each sort has at least one world. -/
  wNonempty : ∀ s : sig.S, Nonempty (W s)
  /-- Accessibility relation $R_\sigma \subseteq W_s \times W_{s_1} \times \dots \times W_{s_n}$
  for every modal operator $\sigma \in \Sigma_{s_1 \dots s_n, s}$. -/
  R : ∀ {dom : List sig.S} {range : sig.S}, sig.Op dom range → Set (W range × WProd W dom)
  /-- Valuation $N^{\mathcal{F}}_s : N_s \to W_s$ of constant nominals. -/
  ctVal : ∀ {s : sig.S}, sig.ctNom s → W s

/-- A many-sorted $\mathbf{\Sigma}$-model $\mathcal{M} = (\mathcal{F}, V)$ based on a frame
$\mathcal{F}$ (Sections 2 and 4). -/
structure Model (symbs : Symbols.{u}) : Type (max u (v + 1)) where
  /-- The underlying $\mathbf{\Sigma}$-frame. -/
  fr : Frame.{u, v} symbs.sig
  /-- Propositional valuation $V_s : PROP_s \to \mathcal{P}(W_s)$. -/
  valProp : ∀ {s : symbs.sig.S}, symbs.prop s → Set (fr.W s)
  /-- Nominal valuation $V_s : NOM_s \to W_s$ (singleton valuation). -/
  valNom : ∀ {s : symbs.sig.S}, symbs.nom s → fr.W s

namespace Model

variable {symbs : Symbols.{u}}

/-- Evaluation $V^N_s(j) \in W_s$ of a constant or non-constant nominal in a model `M`. -/
@[expose] def evalNom (M : Model.{u, v} symbs) {s : symbs.sig.S} :
    Nominal symbs s → M.fr.W s
  | .nom j => M.valNom j
  | .ctNom c => M.fr.ctVal c

/-- Evaluating a non-constant nominal returns its model valuation. -/
theorem evalNom_nom (M : Model.{u, v} symbs) {s : symbs.sig.S} (j : symbs.nom s) :
    M.evalNom (.nom j) = M.valNom j :=
  rfl

/-- Evaluating a constant nominal returns its frame interpretation. -/
theorem evalNom_ctNom (M : Model.{u, v} symbs) {s : symbs.sig.S} (c : symbs.sig.ctNom s) :
    M.evalNom (.ctNom c) = M.fr.ctVal c :=
  rfl

/-- Updated nominal valuation sending non-constant nominal `k` to `u` and keeping all other
non-constant nominals unchanged. -/
@[expose] noncomputable def updateValNom (M : Model.{u, v} symbs) {t : symbs.sig.S}
    (k : symbs.nom t) (u : M.fr.W t) {s : symbs.sig.S} (j : symbs.nom s) : M.fr.W s := by
  classical
  exact if h : s = t then
    if h ▸ j = k then h.symm ▸ u else M.valNom j
  else M.valNom j

/-- Valuation variant of a model `M` obtained by reassigning a single non-constant nominal `k` to
world `u`, keeping the underlying frame `M.fr` unchanged. -/
noncomputable abbrev updateNom (M : Model.{u, v} symbs) {t : symbs.sig.S}
    (k : symbs.nom t) (u : M.fr.W t) : Model.{u, v} symbs :=
  ⟨M.fr, M.valProp, M.updateValNom k u⟩

/-- Evaluating the updated non-constant nominal `k` returns `u`. -/
@[simp] theorem updateNom_evalNom_self (M : Model.{u, v} symbs) {t : symbs.sig.S}
    (k : symbs.nom t) (u : M.fr.W t) :
    (M.updateNom k u).evalNom (.nom k) = u := by
  classical
  simp [updateNom, updateValNom, evalNom]

/-- Updating `k` preserves the evaluation of every nominal distinct from `k` (including all
constant nominals). -/
theorem updateNom_evalNom_ne (M : Model.{u, v} symbs) {t s : symbs.sig.S}
    (k : symbs.nom t) (u : M.fr.W t) (j : Nominal symbs s)
    (hne : (⟨s, j⟩ : Sigma (Nominal symbs)) ≠ ⟨t, .nom k⟩) :
    (M.updateNom k u).evalNom j = M.evalNom j := by
  cases j with
  | ctNom _ => rfl
  | nom j =>
    classical
    simp only [updateNom, updateValNom, evalNom]
    split_ifs with h₁ h₂
    · subst h₁
      exact absurd (congrArg (fun a ↦ (⟨s, .nom a⟩ : Sigma (Nominal symbs))) h₂) hne
    · rfl
    · rfl

end Model

/-- A Tarski-style $S$-sorted assignment $g = (g_s)_{s \in S}$ with $g_s : SVAR_s \to W_s$
(Section 2). -/
abbrev Assignment (symbs : Symbols.{u}) (fr : Frame.{u, v} symbs.sig) : Type (max u v) :=
  ∀ s : symbs.sig.S, symbs.svar s → fr.W s

namespace Assignment

variable {symbs : Symbols.{u}} {fr : Frame.{u, v} symbs.sig}

/-- `g'` is an `x`-variant of `g` ($g' \rightsquigarrow^x g$) if `g'` agrees with `g` on all
state variables other than `x`. -/
@[expose] def IsVariant {t : symbs.sig.S} (x : symbs.svar t)
    (g' g : Assignment symbs fr) : Prop :=
  ∀ (s : symbs.sig.S) (y : symbs.svar s),
    (⟨s, y⟩ : Sigma symbs.svar) ≠ ⟨t, x⟩ → g' s y = g s y

/-- Pointwise update of an assignment `g` at a single state variable `x` to world `w`. -/
@[expose] noncomputable def update (g : Assignment symbs fr) {t : symbs.sig.S}
    (x : symbs.svar t) (w : fr.W t) : Assignment symbs fr :=
  fun s y ↦ by
    classical
    exact if h : s = t then
      if h ▸ y = x then h.symm ▸ w else g s y
    else g s y

/-- Reading `g.update x w` at `x` returns `w`. -/
@[simp] theorem update_self (g : Assignment symbs fr) {t : symbs.sig.S}
    (x : symbs.svar t) (w : fr.W t) :
    g.update x w t x = w := by
  classical
  simp [update]

/-- Reading `g.update x w` at any variable distinct from `x` returns `g s y`. -/
theorem update_ne (g : Assignment symbs fr) {t s : symbs.sig.S}
    (x : symbs.svar t) (w : fr.W t) (y : symbs.svar s)
    (hne : (⟨s, y⟩ : Sigma symbs.svar) ≠ ⟨t, x⟩) :
    g.update x w s y = g s y := by
  classical
  simp only [update]
  split_ifs with h₁ h₂
  · subst h₁
    exact absurd (congrArg (Sigma.mk s) h₂) hne
  · rfl
  · rfl

/-- `g.update x w` is an `x`-variant of `g`. -/
theorem isVariant_update (g : Assignment symbs fr) {t : symbs.sig.S}
    (x : symbs.svar t) (w : fr.W t) :
    IsVariant x (g.update x w) g :=
  fun _ y hne ↦ update_ne g x w y hne

/-- Every `x`-variant `g'` of `g` equals `g.update x (g' t x)`. -/
theorem eq_update_of_isVariant {t : symbs.sig.S} {x : symbs.svar t}
    {g' g : Assignment symbs fr} (h : IsVariant x g' g) :
    g' = g.update x (g' t x) := by
  funext s y
  by_cases hxy : (⟨s, y⟩ : Sigma symbs.svar) = ⟨t, x⟩
  · cases hxy
    simp only [update_self]
  · rw [h s y hxy, update_ne g x (g' t x) y hxy]

/-- Updating the same variable twice overwrites the first update. -/
theorem update_update_self (g : Assignment symbs fr) {t : symbs.sig.S}
    (x : symbs.svar t) (w₁ w₂ : fr.W t) :
    (g.update x w₁).update x w₂ = g.update x w₂ := by
  funext s y
  by_cases hxy : (⟨s, y⟩ : Sigma symbs.svar) = ⟨t, x⟩
  · cases hxy
    simp only [update_self]
  · rw [update_ne _ x w₂ y hxy, update_ne _ x w₁ y hxy, update_ne g x w₂ y hxy]

/-- Updating two distinct state variables commutes. -/
theorem update_comm (g : Assignment symbs fr) {t u : symbs.sig.S}
    (z : symbs.svar u) (x : symbs.svar t) (w₁ : fr.W u) (w₂ : fr.W t)
    (hne : (⟨u, z⟩ : Sigma symbs.svar) ≠ ⟨t, x⟩) :
    (g.update z w₁).update x w₂ = (g.update x w₂).update z w₁ := by
  funext s y
  by_cases hyx : (⟨s, y⟩ : Sigma symbs.svar) = ⟨t, x⟩
  · cases hyx
    rw [update_self, update_ne _ z w₁ x (Ne.symm hne), update_self]
  · rw [update_ne _ x w₂ y hyx]
    by_cases hyz : (⟨s, y⟩ : Sigma symbs.svar) = ⟨u, z⟩
    · cases hyz
      rw [update_self, update_self]
    · rw [update_ne g z w₁ y hyz, update_ne _ z w₁ y hyz, update_ne g x w₂ y hyx]

end Assignment

/-- The $S$-sorted Kripke satisfaction relation $\mathcal{M}, g, w \vDash^s \varphi$ of Appendix
Table 1, extended simultaneously to heterogeneous formula lists via `WProd` (Section 4). -/
@[expose] def Sat {symbs : Symbols.{u}} (M : Model.{u, v} symbs) (g : Assignment symbs M.fr) :
    ∀ {ss : List symbs.sig.S}, FormL symbs ss → WProd M.fr.W ss → Prop
  | _, .prop p, w => w ∈ M.valProp p
  | _, .nom j, w => w = M.evalNom j
  | _, .svar x, w => w = g _ x
  | _, .neg φ, w => ¬ Sat M g φ w
  | _, .or φ ψ, w => Sat M g φ w ∨ Sat M g ψ w
  | _, .appl σ arg, w => ∃ w' : WProd M.fr.W _, Sat M g arg w' ∧ (w, w') ∈ M.fr.R σ
  | _, .atNom k φ, _ => Sat M g φ (M.evalNom k)
  | _, .bind x φ, w =>
      ∀ g' : Assignment symbs M.fr, Assignment.IsVariant x g' g → Sat M g' φ w
  | _, .cons φ ψs, w => Sat M g φ w.1 ∧ Sat M g ψs w.2

namespace Sat

variable {symbs : Symbols.{u}} {M : Model.{u, v} symbs} {g : Assignment symbs M.fr}

/-- Satisfaction of a propositional variable. -/
@[simp] theorem prop_iff {s : symbs.sig.S} {p : symbs.prop s} {w : M.fr.W s} :
    Sat M g (.prop p) w ↔ w ∈ M.valProp p :=
  Iff.rfl

/-- Satisfaction of a nominal. -/
@[simp] theorem nom_iff {s : symbs.sig.S} {j : Nominal symbs s} {w : M.fr.W s} :
    Sat M g (.nom j) w ↔ w = M.evalNom j :=
  Iff.rfl

/-- Satisfaction of a state variable. -/
@[simp] theorem svar_iff {s : symbs.sig.S} {x : symbs.svar s} {w : M.fr.W s} :
    Sat M g (.svar x) w ↔ w = g s x :=
  Iff.rfl

/-- Satisfaction of negation. -/
@[simp] theorem neg_iff {s : symbs.sig.S} {φ : Form symbs s} {w : M.fr.W s} :
    Sat M g (.neg φ) w ↔ ¬ Sat M g φ w :=
  Iff.rfl

/-- Satisfaction of disjunction. -/
theorem or_iff {s : symbs.sig.S} {φ ψ : Form symbs s} {w : M.fr.W s} :
    Sat M g (.or φ ψ) w ↔ Sat M g φ w ∨ Sat M g ψ w :=
  Iff.rfl

/-- Satisfaction of a polyadic modal operator application. -/
theorem appl_iff {dom : List symbs.sig.S} {range : symbs.sig.S}
    {σ : symbs.sig.Op dom range} {arg : FormL symbs dom} {w : M.fr.W range} :
    Sat M g (.appl σ arg) w ↔
      ∃ w' : WProd M.fr.W dom, Sat M g arg w' ∧ (w, w') ∈ M.fr.R σ :=
  Iff.rfl

/-- Satisfaction of the `@` operator. -/
@[simp] theorem atNom_iff {s t : symbs.sig.S} {k : Nominal symbs t} {φ : Form symbs t}
    {w : M.fr.W s} :
    Sat M g (.atNom (s := s) k φ) w ↔ Sat M g φ (M.evalNom k) :=
  Iff.rfl

/-- Satisfaction of the universal binder in terms of assignment variants. -/
theorem bind_iff {s t : symbs.sig.S} {x : symbs.svar t} {φ : Form symbs s} {w : M.fr.W s} :
    Sat M g (.bind x φ) w ↔
      ∀ g' : Assignment symbs M.fr, Assignment.IsVariant x g' g → Sat M g' φ w :=
  Iff.rfl

/-- Satisfaction of the universal binder in terms of pointwise assignment updates. -/
theorem bind_iff_update {s t : symbs.sig.S} {x : symbs.svar t} {φ : Form symbs s}
    {w : M.fr.W s} :
    Sat M g (.bind x φ) w ↔ ∀ u : M.fr.W t, Sat M (g.update x u) φ w := by
  constructor
  · intro h u
    exact h (g.update x u) (Assignment.isVariant_update g x u)
  · intro h g' hg'
    rw [Assignment.eq_update_of_isVariant hg']
    exact h (g' t x)

/-- Satisfaction of a cons formula list. -/
theorem cons_iff {s₁ s₂ : symbs.sig.S} {tl : List symbs.sig.S}
    {φ : Form symbs s₁} {ψs : FormL symbs (s₂ :: tl)}
    {w : WProd M.fr.W (s₁ :: s₂ :: tl)} :
    Sat M g (.cons φ ψs) w ↔ Sat M g φ w.1 ∧ Sat M g ψs w.2 :=
  Iff.rfl

/-- Satisfaction of material implication. -/
theorem imp_iff {s : symbs.sig.S} {φ ψ : Form symbs s} {w : M.fr.W s} :
    Sat M g (φ.imp ψ) w ↔ (Sat M g φ w → Sat M g ψ w) := by
  change Sat M g (.or (.neg φ) ψ) w ↔ _
  simp only [or_iff, neg_iff]
  tauto

/-- Satisfaction of conjunction. -/
theorem and_iff {s : symbs.sig.S} {φ ψ : Form symbs s} {w : M.fr.W s} :
    Sat M g (φ.and ψ) w ↔ Sat M g φ w ∧ Sat M g ψ w := by
  change Sat M g (.neg (.or (.neg φ) (.neg ψ))) w ↔ _
  simp only [neg_iff, or_iff]
  tauto

/-- Satisfaction of biconditional. -/
theorem iff_iff {s : symbs.sig.S} {φ ψ : Form symbs s} {w : M.fr.W s} :
    Sat M g (φ.iff ψ) w ↔ (Sat M g φ w ↔ Sat M g ψ w) := by
  change Sat M g ((φ.imp ψ).and (ψ.imp φ)) w ↔ _
  simp only [and_iff, imp_iff]
  tauto

/-- Satisfaction of the existential binder $\exists x \varphi$. -/
theorem ex_iff {s t : symbs.sig.S} {x : symbs.svar t} {φ : Form symbs s} {w : M.fr.W s} :
    Sat M g (FormL.ex x φ) w ↔ ∃ u : M.fr.W t, Sat M (g.update x u) φ w := by
  change Sat M g (.neg (.bind x (.neg φ))) w ↔ _
  simp only [neg_iff, bind_iff_update, not_forall, not_not]

/-- Satisfaction of the dual polyadic box operator $\sigma^\Box$. -/
theorem box_iff {dom : List symbs.sig.S} {range : symbs.sig.S}
    {σ : symbs.sig.Op dom range} {arg : FormL symbs dom} {w : M.fr.W range} :
    Sat M g (FormL.box σ arg) w ↔
      ∀ w' : WProd M.fr.W dom, (w, w') ∈ M.fr.R σ → ¬ Sat M g (FormL.negAll arg) w' := by
  change Sat M g (.neg (.appl σ (FormL.negAll arg))) w ↔ _
  simp only [neg_iff, appl_iff, not_exists, not_and]
  constructor
  · intro h w' hr hsat
    exact h w' hsat hr
  · intro h w' hsat hr
    exact h w' hr hsat

/-- Satisfaction of iterated implication. -/
theorem iterImp_iff {s : symbs.sig.S} (l : List (Form symbs s)) (φ : Form symbs s)
    {w : M.fr.W s} :
    Sat M g (FormL.iterImp l φ) w ↔ ((∀ ψ ∈ l, Sat M g ψ w) → Sat M g φ w) := by
  induction l with
  | nil => simp [FormL.iterImp_nil]
  | cons hd tl ih =>
    simp only [FormL.iterImp_cons, imp_iff, ih, List.mem_cons, forall_eq_or_imp]
    tauto

/-- Propositional skeleton evaluation agrees with Kripke satisfaction. -/
theorem propEval_iff {s : symbs.sig.S} (φ : Form symbs s) {w : M.fr.W s} :
    FormL.propEval (fun ψ ↦ Sat M g ψ w) φ ↔ Sat M g φ w := by
  match φ with
  | .prop _ => rw [FormL.propEval_prop]
  | .nom _ => rw [FormL.propEval_nom]
  | .svar _ => rw [FormL.propEval_svar]
  | .neg ψ =>
    rw [FormL.propEval_neg, neg_iff, propEval_iff ψ]
  | .or ψ₁ ψ₂ =>
    rw [FormL.propEval_or, or_iff, propEval_iff ψ₁, propEval_iff ψ₂]
  | .appl _ _ => rw [FormL.propEval_appl]
  | .atNom _ _ => rw [FormL.propEval_atNom]
  | .bind _ _ => rw [FormL.propEval_bind]

/-- Double pointwise negation is semantically equivalent to the original formula list. -/
theorem negAll_negAll_iff {ss : List symbs.sig.S} (χ : FormL symbs ss)
    {w : WProd M.fr.W ss} :
    Sat M g (FormL.negAll (FormL.negAll χ)) w ↔ Sat M g χ w := by
  induction χ with
  | cons φ ψs _ ih =>
    rw [FormL.negAll_cons, FormL.negAll_cons, cons_iff, cons_iff]
    exact and_congr (by rw [neg_iff, neg_iff, not_not]) ih
  | _ =>
    dsimp only [WProd] at w
    rw [FormL.negAll_singleton, FormL.negAll_singleton, neg_iff, neg_iff, not_not]

end Sat

namespace Context

variable {symbs : Symbols.{u}}

/-- Extracts the component world at the position pointed to by a context `C`. -/
@[expose] def project {W : symbs.sig.S → Type v} {s : symbs.sig.S} {ss : List symbs.sig.S}
    {φ : Form symbs s} {χ : FormL symbs ss} :
    Context φ χ → WProd W ss → W s
  | .refl, w => w
  | .head, w => w.1
  | .tail C, w => C.project w.2

/-- Simultaneous satisfaction of all positions in `χ` other than the position pointed to by `C`. -/
@[expose] def SatOther (M : Model.{u, v} symbs) (g : Assignment symbs M.fr)
    {s : symbs.sig.S} {ss : List symbs.sig.S} {φ : Form symbs s} {χ : FormL symbs ss} :
    Context φ χ → WProd M.fr.W ss → Prop
  | .refl, _ => True
  | .head (ψs := ψs), w => Sat M g ψs w.2
  | .tail (χ := χ₁) C, w => Sat M g χ₁ w.1 ∧ C.SatOther M g w.2

/-- Simultaneous satisfaction of negated formulas at all positions other than `C`. -/
@[expose] def SatOtherNeg (M : Model.{u, v} symbs) (g : Assignment symbs M.fr)
    {s : symbs.sig.S} {ss : List symbs.sig.S} {φ : Form symbs s} {χ : FormL symbs ss} :
    Context φ χ → WProd M.fr.W ss → Prop
  | .refl, _ => True
  | .head (ψs := ψs), w => Sat M g (FormL.negAll ψs) w.2
  | .tail (χ := χ₁) C, w => ¬ Sat M g χ₁ w.1 ∧ C.SatOtherNeg M g w.2

/-- Satisfaction of a context substitution decomposes cleanly into the substituted position and
all remaining positions. -/
theorem sat_subst_iff (M : Model.{u, v} symbs) (g : Assignment symbs M.fr)
    {s : symbs.sig.S} {ss : List symbs.sig.S} {φ : Form symbs s} {χ : FormL symbs ss}
    (C : Context φ χ) (w : WProd M.fr.W ss) (δ : Form symbs s) :
    Sat M g (C.subst δ) w ↔ Sat M g δ (C.project w) ∧ C.SatOther M g w := by
  induction C with
  | refl =>
    dsimp only [WProd] at w
    simp [subst_refl, project, SatOther]
  | head => rfl
  | tail C' ih =>
    rw [subst_tail, Sat.cons_iff (M := M), ih w.2]
    dsimp only [project, SatOther]
    tauto

/-- Satisfaction of `FormL.negAll (C.subst δ)` decomposes into the negated substituted position
and `SatOtherNeg`. -/
theorem sat_negAll_subst_iff (M : Model.{u, v} symbs) (g : Assignment symbs M.fr)
    {s : symbs.sig.S} {ss : List symbs.sig.S} {φ : Form symbs s} {χ : FormL symbs ss}
    (C : Context φ χ) (w : WProd M.fr.W ss) (δ : Form symbs s) :
    Sat M g (FormL.negAll (C.subst δ)) w ↔
      ¬ Sat M g δ (C.project w) ∧ C.SatOtherNeg M g w := by
  induction C with
  | refl =>
    dsimp only [WProd] at w
    simp only [subst_refl, FormL.negAll_singleton, Sat.neg_iff, project, SatOtherNeg, and_true]
  | head =>
    rw [subst_head, FormL.negAll_cons, Sat.cons_iff (M := M), Sat.neg_iff]
    rfl
  | tail C' ih =>
    rw [subst_tail, FormL.negAll_cons, Sat.cons_iff, Sat.neg_iff, ih w.2]
    dsimp only [project, SatOtherNeg]
    tauto

end Context

/-- Free-variable coincidence lemma: updating a state variable `x` that does not occur free in
`φ` preserves satisfaction. -/
theorem sat_updateAssign_of_not_occursFree {symbs : Symbols.{u}}
    (M : Model.{u, v} symbs) (g : Assignment symbs M.fr) {t : symbs.sig.S}
    (x : symbs.svar t) (u : M.fr.W t) {ss : List symbs.sig.S}
    (φ : FormL symbs ss) (w : WProd M.fr.W ss) (hfree : ¬ FormL.OccursFree x φ) :
    Sat M (g.update x u) φ w ↔ Sat M g φ w := by
  induction φ generalizing g with
  | prop _ => rfl
  | nom _ => rfl
  | svar z =>
    simp only [Sat.svar_iff, Assignment.update_ne g x u z hfree]
  | neg _ ih =>
    simp only [Sat.neg_iff, ih g w hfree]
  | or _ _ ih₁ ih₂ =>
    rw [FormL.occursFree_or_iff, not_or] at hfree
    simp only [Sat.or_iff, ih₁ g w hfree.1, ih₂ g w hfree.2]
  | appl _ _ ih =>
    simp only [Sat.appl_iff]
    exact exists_congr fun w' ↦ and_congr_left fun _ ↦ ih g w' hfree
  | atNom _ _ ih =>
    simp only [Sat.atNom_iff, ih g _ hfree]
  | bind z ψ ih =>
    simp only [Sat.bind_iff_update]
    by_cases hzx : (⟨_, z⟩ : Sigma symbs.svar) = ⟨t, x⟩
    · cases hzx
      exact forall_congr' fun v ↦ by rw [Assignment.update_update_self]
    · rw [FormL.occursFree_bind_iff, not_and] at hfree
      have hψ := hfree hzx
      exact forall_congr' fun v ↦ by
        rw [Assignment.update_comm g x z u v (Ne.symm hzx)]
        exact ih (g.update z v) w hψ
  | cons _ _ ih₁ ih₂ =>
    rw [FormL.occursFree_cons_iff, not_or] at hfree
    simp only [Sat.cons_iff, ih₁ g w.1 hfree.1, ih₂ g w.2 hfree.2]

/-- Satisfaction of `SatOtherNeg` is preserved under updating a state variable `x` satisfying
`C.AllElseNotFree x`. -/
theorem Context.satOtherNeg_updateAssign_iff {symbs : Symbols.{u}}
    (M : Model.{u, v} symbs) (g : Assignment symbs M.fr) {s t : symbs.sig.S}
    {ss : List symbs.sig.S} {φ : Form symbs s} {χ : FormL symbs ss}
    (C : Context φ χ) (w : WProd M.fr.W ss) (x : symbs.svar t) (u : M.fr.W t)
    (h : C.AllElseNotFree x) :
    C.SatOtherNeg M (g.update x u) w ↔ C.SatOtherNeg M g w := by
  induction C with
  | refl => rfl
  | @head _ _ ψs =>
    have hneg : ¬ FormL.OccursFree x (FormL.negAll ψs) := by
      rw [FormL.occursFree_negAll_iff]
      exact h
    exact sat_updateAssign_of_not_occursFree M g x u (FormL.negAll ψs) w.2 hneg
  | @tail _ _ _ χ₁ _ C' ih =>
    simp only [SatOtherNeg]
    exact and_congr
      (not_congr (sat_updateAssign_of_not_occursFree M g x u χ₁ w.1 h.1))
      (ih w.2 h.2)

/-- Semantic substitution lemma: when `y` is substitutable for `x` in `φ`, satisfaction of
$\varphi[y/x]$ under `g` coincides with satisfaction of `φ` under `g[x ↦ g y]`. -/
theorem sat_substVar_iff {symbs : Symbols.{u}}
    (M : Model.{u, v} symbs) (g : Assignment symbs M.fr) {t : symbs.sig.S}
    (y x : symbs.svar t) {ss : List symbs.sig.S} (φ : FormL symbs ss)
    (w : WProd M.fr.W ss) (hff : FormL.FreeFor y x φ) :
    Sat M g (FormL.substVar y x φ) w ↔ Sat M (g.update x (g t y)) φ w := by
  induction φ generalizing g with
  | prop _ => rfl
  | nom _ => rfl
  | svar z =>
    by_cases hzx : (⟨_, z⟩ : Sigma symbs.svar) = ⟨t, x⟩
    · cases hzx
      simp only [FormL.substVar_svar_self, Sat.svar_iff, Assignment.update_self]
    · rw [FormL.substVar_svar_ne y x z hzx]
      simp only [Sat.svar_iff, Assignment.update_ne g x (g t y) z hzx]
  | neg _ ih =>
    simp only [FormL.substVar_neg, Sat.neg_iff, ih g w hff]
  | or _ _ ih₁ ih₂ =>
    rw [FormL.freeFor_or_iff] at hff
    simp only [FormL.substVar_or, Sat.or_iff, ih₁ g w hff.1, ih₂ g w hff.2]
  | appl _ _ ih =>
    simp only [FormL.substVar_appl, Sat.appl_iff]
    exact exists_congr fun w' ↦ and_congr_left fun _ ↦ ih g w' hff
  | atNom _ _ ih =>
    simp only [FormL.substVar_atNom, Sat.atNom_iff, ih g _ hff]
  | bind z ψ ih =>
    by_cases hzx : (⟨_, z⟩ : Sigma symbs.svar) = ⟨t, x⟩
    · cases hzx
      simp only [FormL.substVar_bind_self, Sat.bind_iff_update]
      exact forall_congr' fun u ↦ by rw [Assignment.update_update_self]
    · rw [FormL.substVar_bind_ne y x z ψ hzx]
      by_cases hocc : FormL.OccursFree x ψ
      · rw [FormL.freeFor_bind_iff] at hff
        have hzy : (⟨_, z⟩ : Sigma symbs.svar) ≠ ⟨t, y⟩ := hff.1 hzx hocc
        have hffψ : FormL.FreeFor y x ψ := hff.2 hzx
        simp only [Sat.bind_iff_update]
        exact forall_congr' fun u ↦ by
          rw [ih (g.update z u) w hffψ, Assignment.update_ne g z u y (Ne.symm hzy),
            Assignment.update_comm g z x u (g t y) hzx]
      · rw [FormL.substVar_eq_self_of_not_occursFree y x ψ hocc]
        have hnotfree : ¬ FormL.OccursFree x (.bind z ψ) := by
          rw [FormL.occursFree_bind_iff]
          exact fun h ↦ hocc h.2
        exact (sat_updateAssign_of_not_occursFree M g x (g t y) (.bind z ψ) w hnotfree).symm
  | cons _ _ ih₁ ih₂ =>
    rw [FormL.freeFor_cons_iff] at hff
    simp only [FormL.substVar_cons, Sat.cons_iff, ih₁ g w.1 hff.1, ih₂ g w.2 hff.2]

/-- Nominal-variant agreement lemma: modifying the valuation of a non-constant nominal `k` that
does not occur in `φ` preserves satisfaction (Section 3.3). -/
theorem sat_updateNom_of_not_nomOccurs {symbs : Symbols.{u}}
    (M : Model.{u, v} symbs) (g : Assignment symbs M.fr) {t : symbs.sig.S}
    (k : symbs.nom t) (u : M.fr.W t) {ss : List symbs.sig.S}
    (φ : FormL symbs ss) (w : WProd M.fr.W ss) (hocc : ¬ FormL.NomOccurs k φ) :
    Sat (M.updateNom k u) g φ w ↔ Sat M g φ w := by
  induction φ generalizing g with
  | prop _ => rfl
  | nom j =>
    simp only [Sat.nom_iff, Model.updateNom_evalNom_ne M k u j hocc]
  | svar _ => rfl
  | neg _ ih =>
    simp only [Sat.neg_iff, ih g w hocc]
  | or _ _ ih₁ ih₂ =>
    rw [FormL.nomOccurs_or_iff, not_or] at hocc
    simp only [Sat.or_iff, ih₁ g w hocc.1, ih₂ g w hocc.2]
  | appl _ _ ih =>
    simp only [Sat.appl_iff]
    exact exists_congr fun w' ↦ and_congr_left fun _ ↦ ih g w' hocc
  | atNom j ψ ih =>
    rw [FormL.nomOccurs_atNom_iff, not_or] at hocc
    simp only [Sat.atNom_iff, Model.updateNom_evalNom_ne M k u j hocc.1, ih g _ hocc.2]
  | bind _ _ ih =>
    simp only [Sat.bind_iff_update]
    exact forall_congr' fun v ↦ ih (g.update _ v) w hocc
  | cons _ _ ih₁ ih₂ =>
    rw [FormL.nomOccurs_cons_iff, not_or] at hocc
    simp only [Sat.cons_iff, ih₁ g w.1 hocc.1, ih₂ g w.2 hocc.2]

/-- If `k` does not occur in `C.subst φ`, then `k` does not occur in `φ` and `SatOther` is
invariant under `M.updateNom k u`. -/
theorem Context.satOther_updateNom_of_not_nomOccurs {symbs : Symbols.{u}}
    (M : Model.{u, v} symbs) (g : Assignment symbs M.fr) {s t : symbs.sig.S}
    {ss : List symbs.sig.S} {δ φ : Form symbs s} {χ : FormL symbs ss}
    (C : Context δ χ) (w : WProd M.fr.W ss) (k : symbs.nom t) (u : M.fr.W t)
    (hocc : ¬ FormL.NomOccurs k (C.subst φ)) :
    ¬ FormL.NomOccurs k φ ∧ (C.SatOther (M.updateNom k u) g w ↔ C.SatOther M g w) := by
  induction C with
  | refl =>
    exact ⟨hocc, Iff.rfl⟩
  | @head _ _ ψs =>
    rw [subst_head, FormL.nomOccurs_cons_iff, not_or] at hocc
    exact ⟨hocc.1, sat_updateNom_of_not_nomOccurs M g k u ψs w.2 hocc.2⟩
  | @tail _ _ _ χ₁ _ C' ih =>
    rw [subst_tail, FormL.nomOccurs_cons_iff, not_or] at hocc
    obtain ⟨hφ, hOther⟩ := ih w.2 hocc.2
    exact ⟨hφ, and_congr (sat_updateNom_of_not_nomOccurs M g k u χ₁ w.1 hocc.1) hOther⟩

/-- Validity of a formula `φ` in a model `M`: satisfied under all assignments and worlds. -/
@[expose] def ValidInModel {symbs : Symbols.{u}} (M : Model.{u, v} symbs)
    {s : symbs.sig.S} (φ : Form symbs s) : Prop :=
  ∀ (g : Assignment symbs M.fr) (w : M.fr.W s), Sat M g φ w

/-- Validity of a formula `φ` on a frame `fr`: valid in every model based on `fr`. -/
@[expose] def ValidInFrame {symbs : Symbols.{u}} (fr : Frame.{u, v} symbs.sig)
    {s : symbs.sig.S} (φ : Form symbs s) : Prop :=
  ∀ (M : Model.{u, v} symbs), M.fr = fr → ValidInModel M φ

/-- The class $Mod(\Lambda)$ of models validating every axiom in $\Lambda$ (Section 2). -/
@[expose] def ModClass {symbs : Symbols.{u}} (Λ : AxiomSet symbs) : Set (Model.{u, v} symbs) :=
  { M | ∀ (s : symbs.sig.S) (φ : Form symbs s), φ ∈ Λ s → ValidInModel M φ }

/-- The class $Fr(\Lambda)$ of models based on frames validating every axiom in $\Lambda$
(Section 2). -/
@[expose] def FrClass {symbs : Symbols.{u}} (Λ : AxiomSet symbs) : Set (Model.{u, v} symbs) :=
  { M | ∀ (s : symbs.sig.S) (φ : Form symbs s), φ ∈ Λ s → ValidInFrame M.fr φ }

/-- Every model in $Fr(\Lambda)$ belongs to $Mod(\Lambda)$ (Section 2). -/
theorem frClass_subset_modClass {symbs : Symbols.{u}} (Λ : AxiomSet symbs) :
    FrClass.{u, v} Λ ⊆ ModClass.{u, v} Λ :=
  fun M hM s φ hφ ↦ hM s φ hφ M rfl

/-- Updating a non-constant nominal preserves membership in $Fr(\Lambda)$, since the underlying
frame is unchanged. -/
theorem updateNom_mem_frClass {symbs : Symbols.{u}} {Λ : AxiomSet symbs}
    {M : Model.{u, v} symbs} (hM : M ∈ FrClass.{u, v} Λ)
    {t : symbs.sig.S} (k : symbs.nom t) (u : M.fr.W t) :
    M.updateNom k u ∈ FrClass.{u, v} Λ :=
  hM

/-- Validity of `φ` in the frame class $Fr(\Lambda)$, written $\vDash^s_{Fr(\Lambda)} \varphi$. -/
@[expose] def ValidInFr {symbs : Symbols.{u}} (Λ : AxiomSet symbs)
    {s : symbs.sig.S} (φ : Form symbs s) : Prop :=
  ∀ M ∈ FrClass.{u, v} Λ, ValidInModel M φ

/-- Local semantic entailment $\Gamma \vDash^s_{\mathcal{C}} \varphi$ over a class of models
$\mathcal{C}$ (Section 2). -/
@[expose] def LocalEntails {symbs : Symbols.{u}} (C : Set (Model.{u, v} symbs))
    {s : symbs.sig.S} (Γ : Set (Form symbs s)) (φ : Form symbs s) : Prop :=
  ∀ M ∈ C, ∀ (g : Assignment symbs M.fr) (w : M.fr.W s),
    (∀ ψ ∈ Γ, Sat M g ψ w) → Sat M g φ w

/-- Soundness of $\mathcal{H}_{\mathbf{\Sigma}}(@, \forall) + \Lambda$ with respect to
$Fr(\Lambda)$ (`Soundness`, Section 3.3). -/
theorem soundness {symbs : Symbols.{u}} {Λ : AxiomSet symbs}
    {s : symbs.sig.S} {φ : Form symbs s} (p : Proof Λ s φ) :
    ValidInFr.{u, v} Λ φ := by
  induction p with
  | ax hφ =>
    intro M hM
    exact frClass_subset_modClass Λ hM _ _ hφ
  | prop hTaut =>
    intro M _ g w
    exact (Sat.propEval_iff _).mp (hTaut (fun ψ ↦ Sat M g ψ w))
  | k σ φ ψ χ C =>
    intro M _ g w
    rw [Sat.imp_iff, Sat.imp_iff]
    intro hBoxImp hBoxφ
    rw [Sat.box_iff]
    intro w' hr hNegψ
    rw [Context.sat_negAll_subst_iff] at hNegψ
    by_cases hφ : Sat M g φ (C.project w')
    · have hNotImp : ¬ Sat M g (φ.imp ψ) (C.project w') := by
        rw [Sat.imp_iff]
        exact fun h ↦ hNegψ.1 (h hφ)
      have hNegχ : Sat M g (FormL.negAll χ) w' := by
        rw [← C.subst_self, Context.sat_negAll_subst_iff]
        exact ⟨hNotImp, hNegψ.2⟩
      exact (Sat.box_iff.mp hBoxImp w' hr) hNegχ
    · have hNegφ : Sat M g (FormL.negAll (C.subst φ)) w' := by
        rw [Context.sat_negAll_subst_iff]
        exact ⟨hφ, hNegψ.2⟩
      exact (Sat.box_iff.mp hBoxφ w' hr) hNegφ
  | dual σ χ =>
    intro M _ g w
    rw [Sat.iff_iff, Sat.neg_iff, Sat.box_iff, Sat.appl_iff]
    push Not
    exact exists_congr fun w' ↦ by
      rw [Sat.negAll_negAll_iff]
      exact and_comm
  | kAt j φ ψ =>
    intro M _ g w
    simp only [Sat.imp_iff, Sat.atNom_iff]
    exact id
  | selfDual j φ =>
    intro M _ g w
    simp only [Sat.iff_iff, Sat.neg_iff, Sat.atNom_iff, not_not]
  | agree k j φ =>
    intro M _ g w
    simp only [Sat.iff_iff, Sat.atNom_iff]
  | back σ j ψ χ C =>
    intro M _ g w
    rw [Sat.imp_iff, Sat.appl_iff, Sat.atNom_iff]
    rintro ⟨w', hsat, _⟩
    rw [← C.subst_self, Context.sat_subst_iff] at hsat
    exact Sat.atNom_iff.mp hsat.1
  | intro j φ =>
    intro M _ g w
    simp only [Sat.imp_iff, Sat.nom_iff, Sat.iff_iff, Sat.atNom_iff]
    intro hw
    rw [hw]
  | ref j =>
    intro M _ g w
    simp only [Sat.atNom_iff, Sat.nom_iff]
  | q1 x φ ψ hfree =>
    intro M _ g w
    simp only [Sat.imp_iff, Sat.bind_iff_update]
    intro hAll hφ u
    have hφ' := (sat_updateAssign_of_not_occursFree M g x u φ w hfree).mpr hφ
    exact hAll u hφ'
  | q2 x y φ hff =>
    intro M _ g w
    rw [Sat.imp_iff, Sat.bind_iff_update, sat_substVar_iff M g y x φ w hff]
    intro hAll
    exact hAll (g _ y)
  | barcan x σ φ χ C hall =>
    intro M _ g w
    rw [Sat.imp_iff, Sat.bind_iff_update, Sat.box_iff]
    intro hAll w' hr hNegBind
    rw [Context.sat_negAll_subst_iff, Sat.bind_iff_update, not_forall] at hNegBind
    obtain ⟨⟨u, hu⟩, hOther⟩ := hNegBind
    have hOther' : C.SatOtherNeg M (g.update x u) w' :=
      (C.satOtherNeg_updateAssign_iff M g w' x u hall).mpr hOther
    have hNegχ : Sat M (g.update x u) (FormL.negAll χ) w' := by
      rw [← C.subst_self, Context.sat_negAll_subst_iff]
      exact ⟨hu, hOther'⟩
    exact (Sat.box_iff.mp (hAll u) w' hr) hNegχ
  | barcanAt x j φ =>
    intro M _ g w
    simp only [Sat.imp_iff, Sat.bind_iff_update, Sat.atNom_iff]
    exact id
  | nom k j x =>
    intro M _ g w
    simp only [Sat.imp_iff, Sat.and_iff, Sat.atNom_iff, Sat.svar_iff, Sat.nom_iff]
    rintro ⟨hk, hj⟩
    exact hk.trans hj.symm
  | name x =>
    intro M _ g w
    rw [Sat.ex_iff]
    exact ⟨w, by simp only [Sat.svar_iff, Assignment.update_self]⟩
  | mp _ _ ih₁ ih₂ =>
    intro M hM g w
    exact (Sat.imp_iff.mp (ih₁ M hM g w)) (ih₂ M hM g w)
  | ug σ χ C _ ih =>
    intro M hM g w
    rw [Sat.box_iff]
    intro w' _ hNeg
    rw [← C.subst_self, Context.sat_negAll_subst_iff] at hNeg
    exact hNeg.1 (ih M hM g (C.project w'))
  | broadcastS _ ih =>
    intro M hM g _
    obtain ⟨w₀⟩ := M.fr.wNonempty _
    exact Sat.atNom_iff.mp (ih M hM g w₀)
  | genAt j _ ih =>
    intro M hM g _
    exact Sat.atNom_iff.mpr (ih M hM g (M.evalNom j))
  | @nameAt _ _ j φ hocc _ ih =>
    intro M hM g w
    let M' := M.updateNom j w
    have hM' : M' ∈ FrClass.{u, v} Λ := updateNom_mem_frClass hM j w
    obtain ⟨w₀⟩ := M.fr.wNonempty _
    have hSat := ih M' hM' g w₀
    rw [Sat.atNom_iff] at hSat
    simp only [M', Model.updateNom_evalNom_self] at hSat
    exact (sat_updateNom_of_not_nomOccurs M g j w φ w hocc).mp hSat
  | @paste _ _ _ _ σ j k φ ψ χ C hne hψ hCφ _ ih =>
    intro M hM g w
    rw [Sat.imp_iff, Sat.atNom_iff, Sat.appl_iff]
    rintro ⟨w', hsat, hr⟩
    rw [Context.sat_subst_iff] at hsat
    let u := C.project w'
    let M' := M.updateNom k u
    have hM' : M' ∈ FrClass.{u, v} Λ := updateNom_mem_frClass hM k u
    obtain ⟨hφOcc, hOtherIff⟩ := C.satOther_updateNom_of_not_nomOccurs M g w' k u hCφ
    have hPrem := Sat.imp_iff.mp (ih M' hM' g w)
    have hSatχ : Sat M' g χ w' := by
      rw [← C.subst_self, Context.sat_subst_iff]
      refine ⟨?_, hOtherIff.mpr hsat.2⟩
      simp only [Sat.nom_iff, M', Model.updateNom_evalNom_self]
      rfl
    have hLeft : Sat M' g (.atNom j (.appl σ χ)) w := by
      rw [Sat.atNom_iff, Sat.appl_iff, Model.updateNom_evalNom_ne M k u j (Ne.symm hne)]
      exact ⟨w', hSatχ, hr⟩
    have hRight : Sat M' g (.atNom (.nom k) φ) w := by
      rw [Sat.atNom_iff]
      simp only [M', Model.updateNom_evalNom_self]
      exact (sat_updateNom_of_not_nomOccurs M g k u φ u hφOcc).mpr hsat.1
    have hψM' : Sat M' g ψ w := hPrem (Sat.and_iff.mpr ⟨hLeft, hRight⟩)
    exact (sat_updateNom_of_not_nomOccurs M g k u ψ w hψ).mp hψM'
  | gen x _ ih =>
    intro M hM g w
    rw [Sat.bind_iff_update]
    intro u
    exact ih M hM (g.update x u) w

/-- **Theorem 1 (Frame-soundness)**: for any $S$-sorted axiom set $\Lambda$,
set of formulas $\Gamma$ of sort $s$, and formula $\varphi$ of sort $s$, local syntactic
consequence $\Gamma \vdash^s_\Lambda \varphi$ implies local semantic entailment
$\Gamma \vDash^s_{Fr(\Lambda)} \varphi$ (`StrongSoundness`, Section 3.3). -/
theorem frame_soundness {symbs : Symbols.{u}} {Λ : AxiomSet symbs}
    {s : symbs.sig.S} {Γ : Set (Form symbs s)} {φ : Form symbs s}
    (h : LocalDerives Λ Γ φ) :
    LocalEntails (FrClass.{u, v} Λ) Γ φ := by
  rintro M hM g w hΓ
  obtain ⟨l, hlΓ, ⟨p⟩⟩ := h
  have hValid := soundness p M hM g w
  exact (Sat.iterImp_iff l φ).mp hValid (fun ψ hψ ↦ hΓ ψ (hlΓ ψ hψ))

/-! ### Countermodel to the Unconstrained Polyadic Barcan Axiom (Section 3.3) -/

/-- Operators for the 2-world Barcan countermodel: a single binary modal operator on one sort. -/
inductive BarcanOp : List Unit → Unit → Type
  /-- Binary modal operator $\sigma$ of arity $((), ()) \to ()$. -/
  | bin : BarcanOp [(), ()] ()

/-- Signature with one sort and one binary modal operator for the Barcan countermodel. -/
abbrev barcanCounterSig : Signature.{0} where
  S := Unit
  Op := BarcanOp
  ctNom := fun _ ↦ Unit

/-- Symbol table for the Barcan countermodel (with state variables indexed by `Unit`). -/
abbrev barcanCounterSymbols : Symbols.{0} where
  sig := barcanCounterSig
  prop := fun _ ↦ Unit
  nom := fun _ ↦ Unit
  svar := fun _ ↦ Unit

/-- Two-world frame with $W = \{\mathrm{false}, \mathrm{true}\}$ and
$R_\sigma = \{(\mathrm{false}, (\mathrm{false}, \mathrm{true}))\}$. -/
abbrev barcanCounterFrame : Frame.{0, 0} barcanCounterSig where
  W := fun _ ↦ Bool
  wNonempty := fun _ ↦ ⟨false⟩
  R := fun {_ _} op ↦
    match op with
    | .bin => { p | p = (false, (false, true)) }
  ctVal := fun _ ↦ false

/-- Model based on `barcanCounterFrame`. -/
abbrev barcanCounterModel : Model.{0, 0} barcanCounterSymbols where
  fr := barcanCounterFrame
  valProp := fun _ ↦ Set.univ
  valNom := fun _ ↦ false

/-- Countermodel (Section 3.3): without the side condition that `x` does not occur free in the
other arguments, the polyadic Barcan formula
$\forall x\, \sigma^\Box(x, x) \to \sigma^\Box(\forall x\, x, x)$ is NOT valid. -/
theorem barcan_without_sidecondition_unsound :
    ¬ ValidInModel barcanCounterModel
      ((FormL.bind (t := ()) ()
          (FormL.box BarcanOp.bin (.cons (.svar ()) (.svar ())))).imp
        (FormL.box BarcanOp.bin (.cons (.bind (t := ()) () (.svar ())) (.svar ())))) := by
  intro hValid
  let g : Assignment barcanCounterSymbols barcanCounterFrame := fun _ _ ↦ false
  have hAt := Sat.imp_iff.mp (hValid g false)
  have hAnt :
      Sat barcanCounterModel g
        (FormL.bind (t := ()) ()
          (FormL.box BarcanOp.bin (.cons (.svar ()) (.svar ())))) false := by
    rw [Sat.bind_iff_update]
    intro u
    rw [Sat.box_iff]
    rintro ⟨w₁, w₂⟩ hr hNeg
    change (false, (w₁, w₂)) = (false, (false, true)) at hr
    have hw₁ : w₁ = false := by cases hr; rfl
    have hw₂ : w₂ = true := by cases hr; rfl
    rw [FormL.negAll_cons, FormL.negAll_singleton, Sat.cons_iff, Sat.neg_iff, Sat.neg_iff,
      Sat.svar_iff, Sat.svar_iff, Assignment.update_self] at hNeg
    subst hw₁ hw₂
    cases u <;> simp at hNeg
  have hCons := hAt hAnt
  rw [Sat.box_iff] at hCons
  have hMem : ((false : Bool), ((false : Bool), (true : Bool))) ∈
      barcanCounterFrame.R BarcanOp.bin := rfl
  refine hCons (false, true) hMem ?_
  rw [FormL.negAll_cons, FormL.negAll_singleton, Sat.cons_iff, Sat.neg_iff, Sat.neg_iff,
    Sat.bind_iff_update, Sat.svar_iff]
  constructor
  · intro hAll
    have hTrue := hAll true
    simp [Sat.svar_iff, Assignment.update_self] at hTrue
  · simp [g]

/-! ### Non-Vacuity Witness for Theorem 1 (Frame-Soundness) -/

/-- Two-sort signature for the non-degenerate soundness witness. -/
inductive WitnessSort : Type
  /-- First sort. -/
  | left : WitnessSort
  /-- Second sort. -/
  | right : WitnessSort
deriving DecidableEq

/-- A genuinely binary cross-sorted modal operator `pair : [left, right] → left`. -/
inductive WitnessOp : List WitnessSort → WitnessSort → Type
  /-- Cross-sorted binary operator. -/
  | pair : WitnessOp [.left, .right] .left

/-- Non-degenerate 2-sort symbols for the Theorem 1 joint non-vacuity witness. -/
abbrev witnessSymbols : Symbols.{0} where
  sig := { S := WitnessSort, Op := WitnessOp, ctNom := fun _ ↦ Bool }
  prop := fun _ ↦ Bool
  nom := fun _ ↦ Bool
  svar := fun _ ↦ Bool

/-- A 2-world-per-sort frame with accessibility relation `R pair = { (w, (w₁, w₂)) | w = w₁ }`. -/
abbrev witnessFrame : Frame.{0, 0} witnessSymbols.sig where
  W := fun _ ↦ Bool
  wNonempty := fun _ ↦ ⟨false⟩
  R := fun {_ _} op ↦
    match op with
    | .pair => { p | p.1 = p.2.1 }
  ctVal := fun c ↦ c

/-- A concrete model on `witnessFrame`. -/
abbrev witnessModel : Model.{0, 0} witnessSymbols where
  fr := witnessFrame
  valProp := fun p ↦ { w | w = p }
  valNom := fun j ↦ j

/-- Joint non-vacuity witness for Theorem 1 (`frame_soundness`) on a genuinely 2-sorted,
2-world-per-sort polyadic signature with a non-tautological frame axiom in `Λ`, non-empty `Γ`,
and a genuinely polyadic derivation. -/
theorem frame_soundness_nonvacuous :
    let prem : Form witnessSymbols .left :=
      FormL.appl WitnessOp.pair (.cons (.nom (.ctNom false)) (.nom (.ctNom true)))
    let concl : Form witnessSymbols .left := FormL.nom (.ctNom false)
    let Λ : AxiomSet witnessSymbols := fun s ↦
      match s with
      | .left => {prem.imp concl}
      | .right => {(FormL.prop true).imp (.prop true)}
    let Γ : Set (Form witnessSymbols .left) := {prem}
    (witnessModel ∈ FrClass.{0, 0} Λ) ∧
      LocalDerives Λ Γ concl ∧
      LocalEntails (FrClass.{0, 0} Λ) Γ concl := by
  intro prem concl Λ Γ
  have hMem : witnessModel ∈ FrClass.{0, 0} Λ := by
    intro s ψ hψ M hfr g w
    rcases M with ⟨fr, vp, vn⟩
    dsimp only at hfr
    subst hfr
    cases s with
    | left =>
      have hEq : ψ = prem.imp concl := hψ
      rw [hEq, Sat.imp_iff]
      intro hPrem
      rw [Sat.appl_iff] at hPrem
      obtain ⟨⟨w₁, w₂⟩, hSat, hr⟩ := hPrem
      rw [Sat.cons_iff, Sat.nom_iff, Sat.nom_iff] at hSat
      rw [Sat.nom_iff]
      change w = w₁ at hr
      exact hr.trans hSat.1
    | right =>
      have hEq : ψ = (FormL.prop true).imp (.prop true) := hψ
      rw [hEq, Sat.imp_iff]
      exact id
  have hDer : LocalDerives Λ Γ concl := by
    refine ⟨[prem], by intro ψ hψ; simp only [List.mem_singleton] at hψ; exact hψ, ⟨?_⟩⟩
    exact .ax (show prem.imp concl ∈ Λ .left from rfl)
  exact ⟨hMem, hDer, frame_soundness hDer⟩

end Papers.arxiv_2606_27041

end
