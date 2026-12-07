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

public import «Papers».arxiv_2609_26337.Defs
import Mathlib.Data.Fintype.Pi

/-!
# Computable Decider for `(=L)` Two-Variable Trace Steps

Structural inversion of capture-avoiding two-variable substitution and finite variable-normalization
bounds used to decide `RuleApp.stepTrace` on `(=L)` steps.

## Main declarations

- `Papers.arxiv_2609_26337.decideEqLStepAny`,
  `Papers.arxiv_2609_26337.decideEqLStepAny_eq_true_iff`: Computable Boolean decider and
  soundness-completeness equivalence for existentially quantified two-variable `(=L)` trace pairs.
-/

public section

namespace Papers.arxiv_2609_26337

private def finPiFinset {k : ℕ} (sets : Fin k → Finset FOTerm) : Finset (Fin k → FOTerm) :=
  Fintype.piFinset sets

private theorem mem_finPiFinset {k : ℕ} {sets : Fin k → Finset FOTerm} {f : Fin k → FOTerm} :
    f ∈ finPiFinset sets ↔ ∀ i : Fin k, f i ∈ sets i :=
  Fintype.mem_piFinset

private def invTerm (dom : Finset ObjSym) (σ : ObjSym → FOTerm) : FOTerm → Finset FOTerm
  | .app f args =>
    let base : Finset FOTerm :=
      (dom.filter fun z ↦ σ z = .app f args).image FOTerm.var
    if f.arity = 0 then
      if f.name ∈ dom then base else insert (.app f args) base
    else
      base ∪ (finPiFinset fun i ↦ invTerm dom σ (args i)).image (FOTerm.app f)

private theorem mem_invTerm {dom : Finset ObjSym} {σ : ObjSym → FOTerm}
    (hdom : ∀ z, z ∉ dom → σ z = FOTerm.var z) (u : FOTerm) :
    u ∈ invTerm dom σ (u.simulSubst σ) := by
  induction u with
  | app f args ih =>
    by_cases hf : f.arity = 0
    · rw [FOTerm.eq_var_of_arity_eq_zero hf args, FOTerm.var_simulSubst]
      cases hval : σ f.name with
      | app g gargs =>
        dsimp only [invTerm]
        by_cases hmem : f.name ∈ dom
        · have hbase : FOTerm.var f.name ∈
              (dom.filter fun z ↦ σ z = .app g gargs).image FOTerm.var :=
            Finset.mem_image.mpr ⟨f.name, Finset.mem_filter.mpr ⟨hmem, hval⟩, rfl⟩
          by_cases hg : g.arity = 0
          · simp only [hg, ↓reduceIte]
            by_cases hgm : g.name ∈ dom
            · simp only [hgm, ↓reduceIte]; exact hbase
            · simp only [hgm, ↓reduceIte]; exact Finset.mem_insert_of_mem hbase
          · simp only [hg, ↓reduceIte]; exact Finset.mem_union_left _ hbase
        · have hveq : FOTerm.app g gargs = FOTerm.var f.name := hval.symm.trans (hdom f.name hmem)
          have hgn : g = FuncSym.ofObj f.name := by injection hveq
          subst hgn
          have hga : (FuncSym.ofObj f.name).arity = 0 := rfl
          have hgname : (FuncSym.ofObj f.name).name = f.name := rfl
          simp only [hga, ↓reduceIte, hgname, hmem]
          exact hveq ▸ Finset.mem_insert_self _ _
    · rw [FOTerm.simulSubst_app_of_arity_ne_zero hf]
      dsimp only [invTerm]
      simp only [hf, ↓reduceIte]
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨args, mem_finPiFinset.mpr ih, rfl⟩)

private theorem captured_mem_of_hdom {ψ : FOFormula} {y : ObjSym} {dom : Finset ObjSym}
    {σ : ObjSym → FOTerm} (hdom : ∀ z, z ∉ dom → σ z = FOTerm.var z)
    (hy : y ∈ (ψ.freeObjs.erase y).biUnion fun z ↦ (σ z).freeObjs) :
    y ∈ dom.biUnion fun z ↦ (σ z).freeObjs := by
  rcases Finset.mem_biUnion.mp hy with ⟨z, hz, hyz⟩
  rcases Finset.mem_erase.mp hz with ⟨hzy, _⟩
  by_cases hzd : z ∈ dom
  · exact Finset.mem_biUnion.mpr ⟨z, hzd, hyz⟩
  · rw [hdom z hzd, FOTerm.freeObjs_var, Finset.mem_singleton] at hyz
    exact absurd hyz hzy.symm

private def invFormula (dom : Finset ObjSym) (σ : ObjSym → FOTerm) :
    FOFormula → Finset FOFormula
  | .top => {.top}
  | .bot => {.bot}
  | .eq u v => (invTerm dom σ u ×ˢ invTerm dom σ v).image fun p ↦ .eq p.1 p.2
  | .atom P args => (finPiFinset fun i ↦ invTerm dom σ (args i)).image (FOFormula.atom P)
  | .neg α => (invFormula dom σ α).image FOFormula.neg
  | .conj α β => (invFormula dom σ α ×ˢ invFormula dom σ β).image fun p ↦ .conj p.1 p.2
  | .disj α β => (invFormula dom σ α ×ˢ invFormula dom σ β).image fun p ↦ .disj p.1 p.2
  | .imp α β => (invFormula dom σ α ×ˢ invFormula dom σ β).image fun p ↦ .imp p.1 p.2
  | .all w β =>
    let imgDom := dom.biUnion fun z ↦ (σ z).freeObjs
    let candY := insert w imgDom
    candY.biUnion fun y ↦
      let dom' := insert y dom
      let σ' := Function.update σ y (FOTerm.var w)
      (invFormula dom' σ' β).image (FOFormula.all y)
  | .ex w β =>
    let imgDom := dom.biUnion fun z ↦ (σ z).freeObjs
    let candY := insert w imgDom
    candY.biUnion fun y ↦
      let dom' := insert y dom
      let σ' := Function.update σ y (FOTerm.var w)
      (invFormula dom' σ' β).image (FOFormula.ex y)

private theorem mem_invFormula {φ : FOFormula} {dom : Finset ObjSym} {σ : ObjSym → FOTerm}
    (hdom : ∀ z, z ∉ dom → σ z = FOTerm.var z) :
    φ ∈ invFormula dom σ (φ.simulSubst σ) := by
  induction φ generalizing dom σ with
  | top | bot => exact Finset.mem_singleton_self _
  | eq u v =>
    exact Finset.mem_image.mpr ⟨(u, v),
      Finset.mem_product.mpr ⟨mem_invTerm hdom u, mem_invTerm hdom v⟩, rfl⟩
  | atom P args =>
    exact Finset.mem_image.mpr ⟨args, mem_finPiFinset.mpr fun i ↦ mem_invTerm hdom (args i), rfl⟩
  | neg ψ ih =>
    exact Finset.mem_image.mpr ⟨ψ, ih hdom, rfl⟩
  | conj ψ χ ih₁ ih₂ | disj ψ χ ih₁ ih₂ | imp ψ χ ih₁ ih₂ =>
    exact Finset.mem_image.mpr ⟨(ψ, χ), Finset.mem_product.mpr ⟨ih₁ hdom, ih₂ hdom⟩, rfl⟩
  | all y ψ ih | ex y ψ ih =>
    have hdom' : ∀ w : ObjSym, ∀ z, z ∉ insert y dom →
        Function.update σ y (FOTerm.var w) z = FOTerm.var z := by
      intro w z hz
      have hzy : z ≠ y := fun h ↦ hz (h ▸ Finset.mem_insert_self _ _)
      have hzd : z ∉ dom := fun h ↦ hz (Finset.mem_insert_of_mem h)
      rw [Function.update_of_ne hzy, hdom z hzd]
    by_cases hcap : y ∈ (ψ.freeObjs.erase y).biUnion fun z ↦ (σ z).freeObjs
    · simp only [FOFormula.simulSubst, hcap, not_true_eq_false, ↓reduceIte]
      dsimp only [invFormula]
      have hy_img : y ∈ dom.biUnion fun z ↦ (σ z).freeObjs :=
        captured_mem_of_hdom hdom hcap
      exact Finset.mem_biUnion.mpr ⟨y, Finset.mem_insert_of_mem hy_img,
        Finset.mem_image.mpr ⟨ψ, ih (hdom' _), rfl⟩⟩
    · simp only [FOFormula.simulSubst, hcap, not_false_eq_true, ↓reduceIte]
      dsimp only [invFormula]
      exact Finset.mem_biUnion.mpr ⟨y, Finset.mem_insert_self _ _,
        Finset.mem_image.mpr ⟨ψ, ih (hdom' y), rfl⟩⟩

private theorem term_simulSubst_simulSubst (t : FOTerm) (σ₁ σ₂ : ObjSym → FOTerm) :
    (t.simulSubst σ₁).simulSubst σ₂ = t.simulSubst fun z ↦ (σ₁ z).simulSubst σ₂ := by
  induction t with
  | app f args ih =>
    by_cases hf : f.arity = 0
    · rw [FOTerm.eq_var_of_arity_eq_zero hf args, FOTerm.var_simulSubst, FOTerm.var_simulSubst]
    · simp only [FOTerm.simulSubst_app_of_arity_ne_zero hf, ih]

private def FOFormula.allObjs : FOFormula → Finset ObjSym
  | .top | .bot => ∅
  | .eq t s => t.freeObjs ∪ s.freeObjs
  | .atom _ args => Finset.univ.biUnion fun i ↦ (args i).freeObjs
  | .neg φ => φ.allObjs
  | .conj φ ψ | .disj φ ψ | .imp φ ψ => φ.allObjs ∪ ψ.allObjs
  | .all x φ | .ex x φ => insert x φ.allObjs

private def FOFormula.boundObjs : FOFormula → Finset ObjSym
  | .top | .bot | .eq _ _ | .atom _ _ => ∅
  | .neg φ => φ.boundObjs
  | .conj φ ψ | .disj φ ψ | .imp φ ψ => φ.boundObjs ∪ ψ.boundObjs
  | .all x φ | .ex x φ => insert x φ.boundObjs

private theorem boundObjs_lt_of_simulSubst_allObjs_lt {φ : FOFormula} {σ : ObjSym → FOTerm}
    {M : ℕ} (h : ∀ z ∈ (φ.simulSubst σ).allObjs, z < M) :
    ∀ w ∈ φ.boundObjs, w < M := by
  induction φ generalizing σ with
  | top | bot | eq _ _ | atom _ _ => simp [FOFormula.boundObjs]
  | neg ψ ih => exact ih h
  | conj ψ χ ih₁ ih₂ | disj ψ χ ih₁ ih₂ | imp ψ χ ih₁ ih₂ =>
    intro w hw; rcases Finset.mem_union.mp hw with hw | hw
    · exact ih₁ (fun z hz ↦ h z (Finset.mem_union_left _ hz)) w hw
    · exact ih₂ (fun z hz ↦ h z (Finset.mem_union_right _ hz)) w hw
  | all y ψ ih | ex y ψ ih =>
    intro w hw
    dsimp only [FOFormula.simulSubst] at h
    by_cases hcap : y ∈ (ψ.freeObjs.erase y).biUnion fun z ↦ (σ z).freeObjs
    · rw [ite_eq_right (not_not.mpr hcap)] at h
      have hycap : y ∈ ψ.freeObjs ∪
          ((ψ.freeObjs.erase y).biUnion fun z ↦ (σ z).freeObjs) :=
        Finset.mem_union_right _ hcap
      have hsup : (ψ.freeObjs ∪
            ((ψ.freeObjs.erase y).biUnion fun z ↦ (σ z).freeObjs)).sup id + 1 < M :=
        h _ (Finset.mem_insert_self _ _)
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact Nat.lt_trans (Nat.lt_succ_of_le (Finset.le_sup (f := id) hycap)) hsup
      · exact ih (fun z hz ↦ h z (Finset.mem_insert_of_mem hz)) w hw
    · rw [ite_eq_left hcap] at h
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact h _ (Finset.mem_insert_self _ _)
      · exact ih (fun z hz ↦ h z (Finset.mem_insert_of_mem hz)) w hw

private def FOFormula.swapFreeObj (ρ : ObjSym → ObjSym) : FOFormula → FOFormula
  | .top => .top
  | .bot => .bot
  | .eq a b => .eq (a.simulSubst (FOTerm.var ∘ ρ)) (b.simulSubst (FOTerm.var ∘ ρ))
  | .atom P args => .atom P fun i ↦ (args i).simulSubst (FOTerm.var ∘ ρ)
  | .neg φ => .neg (φ.swapFreeObj ρ)
  | .conj φ ψ => .conj (φ.swapFreeObj ρ) (ψ.swapFreeObj ρ)
  | .disj φ ψ => .disj (φ.swapFreeObj ρ) (ψ.swapFreeObj ρ)
  | .imp φ ψ => .imp (φ.swapFreeObj ρ) (ψ.swapFreeObj ρ)
  | .all w φ => .all w (φ.swapFreeObj (Function.update ρ w w))
  | .ex w φ => .ex w (φ.swapFreeObj (Function.update ρ w w))

private theorem swapFreeObj_eq_self {φ : FOFormula} {ρ : ObjSym → ObjSym}
    (h : ∀ z ∈ φ.freeObjs, ρ z = z) : φ.swapFreeObj ρ = φ := by
  induction φ generalizing ρ with
  | top | bot => rfl
  | eq a b =>
    refine congrArg₂ FOFormula.eq ?_ ?_
    · exact (FOTerm.simulSubst_congr_freeObjs fun z hz ↦
        congrArg FOTerm.var (h z (Finset.mem_union_left _ hz))).trans a.simulSubst_var
    · exact (FOTerm.simulSubst_congr_freeObjs fun z hz ↦
        congrArg FOTerm.var (h z (Finset.mem_union_right _ hz))).trans b.simulSubst_var
  | atom P args =>
    refine congrArg (FOFormula.atom P) (funext fun i ↦ ?_)
    exact (FOTerm.simulSubst_congr_freeObjs fun z hz ↦
      congrArg FOTerm.var (h z (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hz⟩))).trans
      (args i).simulSubst_var
  | neg _ ih => exact congrArg FOFormula.neg (ih h)
  | conj _ _ ih₁ ih₂ =>
    exact congrArg₂ FOFormula.conj (ih₁ fun z hz ↦ h z (Finset.mem_union_left _ hz))
      (ih₂ fun z hz ↦ h z (Finset.mem_union_right _ hz))
  | disj _ _ ih₁ ih₂ =>
    exact congrArg₂ FOFormula.disj (ih₁ fun z hz ↦ h z (Finset.mem_union_left _ hz))
      (ih₂ fun z hz ↦ h z (Finset.mem_union_right _ hz))
  | imp _ _ ih₁ ih₂ =>
    exact congrArg₂ FOFormula.imp (ih₁ fun z hz ↦ h z (Finset.mem_union_left _ hz))
      (ih₂ fun z hz ↦ h z (Finset.mem_union_right _ hz))
  | all w ψ ih =>
    refine congrArg (FOFormula.all w) (ih fun z hz ↦ ?_)
    by_cases hzw : z = w
    · subst hzw; simp
    · rw [Function.update_of_ne hzw]; exact h z (Finset.mem_erase.mpr ⟨hzw, hz⟩)
  | ex w ψ ih =>
    refine congrArg (FOFormula.ex w) (ih fun z hz ↦ ?_)
    by_cases hzw : z = w
    · subst hzw; simp
    · rw [Function.update_of_ne hzw]; exact h z (Finset.mem_erase.mpr ⟨hzw, hz⟩)

private theorem freeObjs_swapFreeObj_eq_image {φ : FOFormula} {ρ : ObjSym → ObjSym} {M : ℕ}
    (hρ_lt : ∀ z < M, ρ z = z) (hρ_ge : ∀ z ≥ M, M ≤ ρ z)
    (hbound : ∀ w ∈ φ.boundObjs, w < M) :
    (φ.swapFreeObj ρ).freeObjs = φ.freeObjs.image ρ := by
  induction φ generalizing ρ with
  | top | bot => simp [FOFormula.swapFreeObj]
  | eq a b =>
    simp only [FOFormula.swapFreeObj, FOFormula.freeObjs_eq, FOTerm.freeObjs_simulSubst,
      Function.comp_apply, FOTerm.freeObjs_var, Finset.image_union]
    congr 1 <;> · ext z; simp [eq_comm]
  | atom P args =>
    ext z
    simp only [FOFormula.swapFreeObj, FOFormula.freeObjs_atom, Finset.mem_biUnion,
      Finset.mem_univ, true_and, FOTerm.freeObjs_simulSubst, Function.comp_apply,
      FOTerm.freeObjs_var, Finset.mem_singleton, Finset.mem_image]
    constructor
    · rintro ⟨i, a, ha, rfl⟩; exact ⟨a, ⟨i, ha⟩, rfl⟩
    · rintro ⟨a, ⟨i, ha⟩, rfl⟩; exact ⟨i, a, ha, rfl⟩
  | neg ψ ih => exact ih hρ_lt hρ_ge hbound
  | conj ψ χ ih₁ ih₂ | disj ψ χ ih₁ ih₂ | imp ψ χ ih₁ ih₂ =>
    have hb₁ : ∀ w ∈ ψ.boundObjs, w < M := fun w hw ↦ hbound w (Finset.mem_union_left _ hw)
    have hb₂ : ∀ w ∈ χ.boundObjs, w < M := fun w hw ↦ hbound w (Finset.mem_union_right _ hw)
    simp [FOFormula.swapFreeObj, ih₁ hρ_lt hρ_ge hb₁, ih₂ hρ_lt hρ_ge hb₂, Finset.image_union]
  | all w ψ ih | ex w ψ ih =>
    have hwM : w < M := hbound w (Finset.mem_insert_self _ _)
    have hupd : Function.update ρ w w = ρ := Function.update_eq_self_iff.mpr (hρ_lt w hwM).symm
    have hb : ∀ u ∈ ψ.boundObjs, u < M := fun u hu ↦ hbound u (Finset.mem_insert_of_mem hu)
    simp only [FOFormula.swapFreeObj, FOFormula.freeObjs_all, FOFormula.freeObjs_ex, hupd,
      ih hρ_lt hρ_ge hb]
    ext z; simp only [Finset.mem_erase, Finset.mem_image]
    constructor
    · rintro ⟨hzw, a, ha, rfl⟩
      exact ⟨a, ⟨fun haw ↦ hzw (haw ▸ hρ_lt w hwM), ha⟩, rfl⟩
    · rintro ⟨a, ⟨haw, ha⟩, rfl⟩
      refine ⟨?_, a, ha, rfl⟩
      by_cases haM : a < M
      · rw [hρ_lt a haM]; exact haw
      · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hwM (hρ_ge a (Nat.le_of_not_lt haM)))

private theorem simulSubst_swapFreeObj_eq {φ : FOFormula} {ρ : ObjSym → ObjSym}
    {σ σ' : ObjSym → FOTerm} {M : ℕ}
    (hρ_lt : ∀ z < M, ρ z = z) (hρ_ge : ∀ z ≥ M, M ≤ ρ z)
    (hagree : ∀ z < M, σ' z = σ z) (hmap : ∀ z ∈ φ.freeObjs, σ' (ρ z) = σ z)
    (hall : ∀ z ∈ (φ.simulSubst σ).allObjs, z < M) :
    (φ.swapFreeObj ρ).simulSubst σ' = φ.simulSubst σ := by
  induction φ generalizing ρ σ σ' with
  | top | bot => rfl
  | eq a b =>
    refine congrArg₂ FOFormula.eq ?_ ?_
    · rw [term_simulSubst_simulSubst]
      exact FOTerm.simulSubst_congr_freeObjs fun z hz ↦ by
        simp only [Function.comp_apply, FOTerm.var_simulSubst]
        exact hmap z (Finset.mem_union_left _ hz)
    · rw [term_simulSubst_simulSubst]
      exact FOTerm.simulSubst_congr_freeObjs fun z hz ↦ by
        simp only [Function.comp_apply, FOTerm.var_simulSubst]
        exact hmap z (Finset.mem_union_right _ hz)
  | atom P args =>
    refine congrArg (FOFormula.atom P) (funext fun i ↦ ?_)
    rw [term_simulSubst_simulSubst]
    exact FOTerm.simulSubst_congr_freeObjs fun z hz ↦ by
      simp only [Function.comp_apply, FOTerm.var_simulSubst]
      exact hmap z (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hz⟩)
  | neg ψ ih => exact congrArg FOFormula.neg (ih hρ_lt hρ_ge hagree hmap hall)
  | conj ψ χ ih₁ ih₂ =>
    exact congrArg₂ FOFormula.conj
      (ih₁ hρ_lt hρ_ge hagree (fun z hz ↦ hmap z (Finset.mem_union_left _ hz))
        (fun z hz ↦ hall z (Finset.mem_union_left _ hz)))
      (ih₂ hρ_lt hρ_ge hagree (fun z hz ↦ hmap z (Finset.mem_union_right _ hz))
        (fun z hz ↦ hall z (Finset.mem_union_right _ hz)))
  | disj ψ χ ih₁ ih₂ =>
    exact congrArg₂ FOFormula.disj
      (ih₁ hρ_lt hρ_ge hagree (fun z hz ↦ hmap z (Finset.mem_union_left _ hz))
        (fun z hz ↦ hall z (Finset.mem_union_left _ hz)))
      (ih₂ hρ_lt hρ_ge hagree (fun z hz ↦ hmap z (Finset.mem_union_right _ hz))
        (fun z hz ↦ hall z (Finset.mem_union_right _ hz)))
  | imp ψ χ ih₁ ih₂ =>
    exact congrArg₂ FOFormula.imp
      (ih₁ hρ_lt hρ_ge hagree (fun z hz ↦ hmap z (Finset.mem_union_left _ hz))
        (fun z hz ↦ hall z (Finset.mem_union_left _ hz)))
      (ih₂ hρ_lt hρ_ge hagree (fun z hz ↦ hmap z (Finset.mem_union_right _ hz))
        (fun z hz ↦ hall z (Finset.mem_union_right _ hz)))
  | all w ψ ih =>
    have hbound_all := boundObjs_lt_of_simulSubst_allObjs_lt hall
    have hwM : w < M := hbound_all w (Finset.mem_insert_self _ _)
    have hbound_ψ : ∀ u ∈ ψ.boundObjs, u < M := fun u hu ↦
      hbound_all u (Finset.mem_insert_of_mem hu)
    have hupd_ρ : Function.update ρ w w = ρ :=
      Function.update_eq_self_iff.mpr (hρ_lt w hwM).symm
    have hfree_img : (ψ.swapFreeObj ρ).freeObjs = ψ.freeObjs.image ρ :=
      freeObjs_swapFreeObj_eq_image hρ_lt hρ_ge hbound_ψ
    have hcap_eq : ((ψ.swapFreeObj ρ).freeObjs.erase w).biUnion (fun z ↦ (σ' z).freeObjs) =
        (ψ.freeObjs.erase w).biUnion (fun z ↦ (σ z).freeObjs) := by
      rw [hfree_img]
      ext u; simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro ⟨y, ⟨hyw, a, ha, rfl⟩, huy⟩
        have haw : a ≠ w := fun h ↦ hyw (h ▸ hρ_lt w hwM)
        rw [hmap a (Finset.mem_erase.mpr ⟨haw, ha⟩)] at huy
        exact ⟨a, ⟨haw, ha⟩, huy⟩
      · rintro ⟨a, ⟨haw, ha⟩, hua⟩
        have hraw : ρ a ≠ w := by
          by_cases haM : a < M
          · rw [hρ_lt a haM]; exact haw
          · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hwM (hρ_ge a (Nat.le_of_not_lt haM)))
        exact ⟨ρ a, ⟨hraw, a, ha, rfl⟩, by rwa [hmap a (Finset.mem_erase.mpr ⟨haw, ha⟩)]⟩
    dsimp only [FOFormula.swapFreeObj]
    rw [hupd_ρ]
    by_cases hcap : w ∈ (ψ.freeObjs.erase w).biUnion fun z ↦ (σ z).freeObjs
    · dsimp only [FOFormula.simulSubst] at hall
      rw [ite_eq_right (not_not.mpr hcap)] at hall
      have hsup_lt : (ψ.freeObjs ∪
            ((ψ.freeObjs.erase w).biUnion fun z ↦ (σ z).freeObjs)).sup id + 1 < M :=
        hall _ (Finset.mem_insert_self _ _)
      have hψ_lt : ∀ z ∈ ψ.freeObjs, z < M := fun z hz ↦
        Nat.lt_trans (Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_union_left _ hz)))
          hsup_lt
      have hψ_id : ψ.swapFreeObj ρ = ψ := swapFreeObj_eq_self fun z hz ↦ hρ_lt z (hψ_lt z hz)
      rw [hψ_id]
      exact FOFormula.simulSubst_congr_freeObjs fun z hz ↦
        hagree z (hψ_lt z (Finset.mem_erase.mp hz).2)
    · have hcap' : w ∉ ((ψ.swapFreeObj ρ).freeObjs.erase w).biUnion fun z ↦ (σ' z).freeObjs :=
        hcap_eq.symm ▸ hcap
      change (FOFormula.all w (ψ.swapFreeObj ρ)).simulSubst σ' = (FOFormula.all w ψ).simulSubst σ
      dsimp only [FOFormula.simulSubst]
      rw [ite_eq_left hcap', ite_eq_left hcap]
      have hall_ψ : ∀ z ∈ (ψ.simulSubst (Function.update σ w (FOTerm.var w))).allObjs, z < M := by
        dsimp only [FOFormula.simulSubst] at hall
        rw [ite_eq_left hcap] at hall
        exact fun z hz ↦ hall z (Finset.mem_insert_of_mem hz)
      refine congrArg (FOFormula.all w) (ih hρ_lt hρ_ge (fun z hz ↦ ?_) (fun z hz ↦ ?_) hall_ψ)
      · by_cases hzw : z = w
        · rw [hzw]; simp
        · simp [Function.update_of_ne hzw, hagree z hz]
      · by_cases hzw : z = w
        · rw [hzw, hρ_lt w hwM]; simp
        · have hrz : ρ z ≠ w := by
            by_cases hzM : z < M
            · rw [hρ_lt z hzM]; exact hzw
            · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hwM (hρ_ge z (Nat.le_of_not_lt hzM)))
          rw [Function.update_of_ne hrz, Function.update_of_ne hzw]
          exact hmap z (Finset.mem_erase.mpr ⟨hzw, hz⟩)
  | ex w ψ ih =>
    have hbound_all := boundObjs_lt_of_simulSubst_allObjs_lt hall
    have hwM : w < M := hbound_all w (Finset.mem_insert_self _ _)
    have hbound_ψ : ∀ u ∈ ψ.boundObjs, u < M := fun u hu ↦
      hbound_all u (Finset.mem_insert_of_mem hu)
    have hupd_ρ : Function.update ρ w w = ρ :=
      Function.update_eq_self_iff.mpr (hρ_lt w hwM).symm
    have hfree_img : (ψ.swapFreeObj ρ).freeObjs = ψ.freeObjs.image ρ :=
      freeObjs_swapFreeObj_eq_image hρ_lt hρ_ge hbound_ψ
    have hcap_eq : ((ψ.swapFreeObj ρ).freeObjs.erase w).biUnion (fun z ↦ (σ' z).freeObjs) =
        (ψ.freeObjs.erase w).biUnion (fun z ↦ (σ z).freeObjs) := by
      rw [hfree_img]
      ext u; simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro ⟨y, ⟨hyw, a, ha, rfl⟩, huy⟩
        have haw : a ≠ w := fun h ↦ hyw (h ▸ hρ_lt w hwM)
        rw [hmap a (Finset.mem_erase.mpr ⟨haw, ha⟩)] at huy
        exact ⟨a, ⟨haw, ha⟩, huy⟩
      · rintro ⟨a, ⟨haw, ha⟩, hua⟩
        have hraw : ρ a ≠ w := by
          by_cases haM : a < M
          · rw [hρ_lt a haM]; exact haw
          · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hwM (hρ_ge a (Nat.le_of_not_lt haM)))
        exact ⟨ρ a, ⟨hraw, a, ha, rfl⟩, by rwa [hmap a (Finset.mem_erase.mpr ⟨haw, ha⟩)]⟩
    dsimp only [FOFormula.swapFreeObj]
    rw [hupd_ρ]
    by_cases hcap : w ∈ (ψ.freeObjs.erase w).biUnion fun z ↦ (σ z).freeObjs
    · dsimp only [FOFormula.simulSubst] at hall
      rw [ite_eq_right (not_not.mpr hcap)] at hall
      have hsup_lt : (ψ.freeObjs ∪
            ((ψ.freeObjs.erase w).biUnion fun z ↦ (σ z).freeObjs)).sup id + 1 < M :=
        hall _ (Finset.mem_insert_self _ _)
      have hψ_lt : ∀ z ∈ ψ.freeObjs, z < M := fun z hz ↦
        Nat.lt_trans (Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_union_left _ hz)))
          hsup_lt
      have hψ_id : ψ.swapFreeObj ρ = ψ := swapFreeObj_eq_self fun z hz ↦ hρ_lt z (hψ_lt z hz)
      rw [hψ_id]
      exact FOFormula.simulSubst_congr_freeObjs fun z hz ↦
        hagree z (hψ_lt z (Finset.mem_erase.mp hz).2)
    · have hcap' : w ∉ ((ψ.swapFreeObj ρ).freeObjs.erase w).biUnion fun z ↦ (σ' z).freeObjs :=
        hcap_eq.symm ▸ hcap
      change (FOFormula.ex w (ψ.swapFreeObj ρ)).simulSubst σ' = (FOFormula.ex w ψ).simulSubst σ
      dsimp only [FOFormula.simulSubst]
      rw [ite_eq_left hcap', ite_eq_left hcap]
      have hall_ψ : ∀ z ∈ (ψ.simulSubst (Function.update σ w (FOTerm.var w))).allObjs, z < M := by
        dsimp only [FOFormula.simulSubst] at hall
        rw [ite_eq_left hcap] at hall
        exact fun z hz ↦ hall z (Finset.mem_insert_of_mem hz)
      refine congrArg (FOFormula.ex w) (ih hρ_lt hρ_ge (fun z hz ↦ ?_) (fun z hz ↦ ?_) hall_ψ)
      · by_cases hzw : z = w
        · rw [hzw]; simp
        · simp [Function.update_of_ne hzw, hagree z hz]
      · by_cases hzw : z = w
        · rw [hzw, hρ_lt w hwM]; simp
        · have hrz : ρ z ≠ w := by
            by_cases hzM : z < M
            · rw [hρ_lt z hzM]; exact hzw
            · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hwM (hρ_ge z (Nat.le_of_not_lt hzM)))
          rw [Function.update_of_ne hrz, Function.update_of_ne hzw]
          exact hmap z (Finset.mem_erase.mpr ⟨hzw, hz⟩)

private theorem freeObjs_subset_allObjs (φ : FOFormula) : φ.freeObjs ⊆ φ.allObjs := by
  induction φ with
  | top | bot | eq _ _ | atom _ _ => exact Finset.Subset.rfl
  | neg ψ ih => exact ih
  | conj ψ χ ih₁ ih₂ | disj ψ χ ih₁ ih₂ | imp ψ χ ih₁ ih₂ =>
    exact Finset.union_subset_union ih₁ ih₂
  | all x ψ ih | ex x ψ ih =>
    exact (Finset.erase_subset x ψ.freeObjs).trans (ih.trans (Finset.subset_insert x _))

private def decideEqLStep (x y : ObjSym) (t s : FOTerm) (τ τ' : FOFormula) : Bool :=
  decide (∃ φ ∈ invFormula {x, y} (substPairMap x t y s) τ,
    τ = φ.substPair x t y s ∧ τ' = φ.substPair x s y t)

private theorem decideEqLStep_eq_true_iff (x y : ObjSym) (t s : FOTerm) (τ τ' : FOFormula) :
    decideEqLStep x y t s τ τ' = true ↔
      ∃ φ : FOFormula, τ = φ.substPair x t y s ∧ τ' = φ.substPair x s y t := by
  simp only [decideEqLStep, decide_eq_true_eq]
  constructor
  · rintro ⟨φ, -, h⟩; exact ⟨φ, h⟩
  · rintro ⟨φ, hτ, hτ'⟩
    have hdom : ∀ z, z ∉ ({x, y} : Finset ObjSym) → substPairMap x t y s z = FOTerm.var z := by
      intro z hz
      have hzx : z ≠ x := fun h ↦ hz (h ▸ Finset.mem_insert_self _ _)
      have hzy : z ≠ y := fun h ↦ hz (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      simp [substPairMap, hzx, hzy]
    have hmem : φ ∈ invFormula {x, y} (substPairMap x t y s) τ := by
      rw [hτ, FOFormula.substPair_def]
      exact mem_invFormula hdom
    exact ⟨φ, hmem, hτ, hτ'⟩

/-- Computable Boolean decider for `∃ φ u v, τ = φ[t/u, s/v] ∧ τ' = φ[s/u, t/v]`. -/
def decideEqLStepAny (t s : FOTerm) (τ τ' : FOFormula) : Bool :=
  let M := (τ.allObjs ∪ τ'.allObjs ∪ t.freeObjs ∪ s.freeObjs).sup id + 1
  (List.range (M + 2)).any fun u ↦
    (List.range (M + 2)).any fun v ↦
      decideEqLStep u v t s τ τ'

/-- Correctness of `decideEqLStepAny`. -/
theorem decideEqLStepAny_eq_true_iff (t s : FOTerm) (τ τ' : FOFormula) :
    decideEqLStepAny t s τ τ' = true ↔
      ∃ (φ : FOFormula) (u v : ObjSym),
        τ = φ.substPair u t v s ∧ τ' = φ.substPair u s v t := by
  dsimp only [decideEqLStepAny]
  set B := τ.allObjs ∪ τ'.allObjs ∪ t.freeObjs ∪ s.freeObjs
  set M := B.sup id + 1
  simp only [List.any_eq_true, List.mem_range, decideEqLStep_eq_true_iff]
  constructor
  · rintro ⟨u, _, v, _, φ, h1, h2⟩
    exact ⟨φ, u, v, h1, h2⟩
  · rintro ⟨φ, u, v, hτ, hτ'⟩
    let u' : ObjSym := if u < M then u else M
    let v' : ObjSym := if v < M then v else if v = u then M else M + 1
    let ρ : ObjSym → ObjSym := fun z ↦
      if z < M then z else if z = u then u' else if z = v then v' else z
    have hB : ∀ z ∈ B, z < M := fun z hz ↦
      Nat.lt_succ_of_le (Finset.le_sup (f := id) hz)
    have hτ_all : ∀ z ∈ (φ.substPair u t v s).allObjs, z < M := fun z hz ↦
      hB z (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (hτ ▸ hz))))
    have hτ'_all : ∀ z ∈ (φ.substPair u s v t).allObjs, z < M := fun z hz ↦
      hB z (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (hτ' ▸ hz))))
    have hρ_lt : ∀ z < M, ρ z = z := fun z hz ↦ by simp [ρ, hz]
    have hρ_ge : ∀ z ≥ M, M ≤ ρ z := fun z hz ↦ by
      dsimp only [ρ]
      rw [ite_eq_right (Nat.not_lt_of_le hz)]
      by_cases hzu : z = u
      · rw [ite_eq_left hzu]; dsimp only [u']
        by_cases hu : u < M
        · rw [ite_eq_left hu]; exact hzu ▸ hz
        · rw [ite_eq_right hu]
      · rw [ite_eq_right hzu]
        by_cases hzv : z = v
        · rw [ite_eq_left hzv]; dsimp only [v']
          by_cases hv : v < M
          · rw [ite_eq_left hv]; exact hzv ▸ hz
          · rw [ite_eq_right hv]; by_cases hvu : v = u
            · rw [ite_eq_left hvu]
            · rw [ite_eq_right hvu]; exact Nat.le_succ M
        · rw [ite_eq_right hzv]; exact hz
    have hfree_mem : ∀ z ∈ φ.freeObjs, z < M ∨ z = u ∨ z = v := by
      intro z hz
      by_cases hzu : z = u
      · exact Or.inr (Or.inl hzu)
      · by_cases hzv : z = v
        · exact Or.inr (Or.inr hzv)
        · left
          have hmem : z ∈ (φ.substPair u t v s).freeObjs := by
            rw [FOFormula.substPair_def, FOFormula.freeObjs_simulSubst]
            refine Finset.mem_biUnion.mpr ⟨z, hz, ?_⟩
            simp [substPairMap, hzu, hzv]
          exact hτ_all z (freeObjs_subset_allObjs _ hmem)
    have hagree : ∀ (a b : FOTerm) (z : ObjSym), z < M →
        substPairMap u' a v' b z = substPairMap u a v b z := by
      intro a b z hz
      dsimp only [substPairMap, u', v']
      have h1 : (z = if u < M then u else M) ↔ z = u := by
        by_cases hu : u < M
        · rw [ite_eq_left hu]
        · rw [ite_eq_right hu]
          exact ⟨fun h ↦ absurd (h ▸ hz) (Nat.lt_irrefl M), fun h ↦ absurd (h ▸ hz) hu⟩
      have h2 : (z = if v < M then v else if v = u then M else M + 1) ↔ z = v := by
        by_cases hv : v < M
        · rw [ite_eq_left hv]
        · rw [ite_eq_right hv]
          by_cases hvu : v = u
          · rw [ite_eq_left hvu]
            exact ⟨fun h ↦ absurd (h ▸ hz) (Nat.lt_irrefl M), fun h ↦ absurd (h ▸ hz) hv⟩
          · rw [ite_eq_right hvu]
            exact ⟨fun h ↦ absurd (h ▸ hz) (by simp), fun h ↦ absurd (h ▸ hz) hv⟩
      simp only [h1, h2]
    have hmap : ∀ (a b : FOTerm) (z : ObjSym), z ∈ φ.freeObjs →
        substPairMap u' a v' b (ρ z) = substPairMap u a v b z := by
      intro a b z hz
      rcases hfree_mem z hz with hzM | rfl | rfl
      · rw [hρ_lt z hzM]; exact hagree a b z hzM
      · by_cases huM : z < M
        · rw [hρ_lt z huM]; exact hagree a b z huM
        · have hρz : ρ z = M := by simp [ρ, u', huM]
          have hu' : u' = M := by simp [u', huM]
          rw [hρz, hu']; simp [substPairMap]
      · by_cases hvM : z < M
        · rw [hρ_lt z hvM]; exact hagree a b z hvM
        · by_cases hvu : z = u
          · subst hvu
            have hρz : ρ z = M := by simp [ρ, u', hvM]
            have hu' : u' = M := by simp [u', hvM]
            rw [hρz, hu']; simp [substPairMap]
          · have hρz : ρ z = v' := by simp [ρ, hvM, hvu]
            have hne : v' ≠ u' := by
              dsimp only [u', v']
              rw [ite_eq_right hvM, ite_eq_right hvu]
              by_cases huM : u < M
              · rw [ite_eq_left huM]; exact Nat.ne_of_gt (Nat.lt_trans huM (Nat.lt_succ_self M))
              · rw [ite_eq_right huM]; exact Nat.succ_ne_self M
            rw [hρz, substPairMap_snd hne, substPairMap_snd hvu]
    have hu'_lt : u' < M + 2 := by
      dsimp only [u']; by_cases hu : u < M
      · rw [ite_eq_left hu]; exact Nat.lt_trans hu (Nat.lt_add_of_pos_right (by decide))
      · rw [ite_eq_right hu]; exact Nat.lt_add_of_pos_right (by decide)
    have hv'_lt : v' < M + 2 := by
      dsimp only [v']; by_cases hv : v < M
      · rw [ite_eq_left hv]; exact Nat.lt_trans hv (Nat.lt_add_of_pos_right (by decide))
      · rw [ite_eq_right hv]; by_cases hvu : v = u
        · rw [ite_eq_left hvu]; exact Nat.lt_add_of_pos_right (by decide)
        · rw [ite_eq_right hvu]; exact Nat.lt_succ_self _
    refine ⟨u', hu'_lt, v', hv'_lt, φ.swapFreeObj ρ, ?_, ?_⟩
    · exact hτ.trans (simulSubst_swapFreeObj_eq hρ_lt hρ_ge (hagree t s) (hmap t s) hτ_all).symm
    · exact hτ'.trans (simulSubst_swapFreeObj_eq hρ_lt hρ_ge (hagree s t) (hmap s t) hτ'_all).symm

end Papers.arxiv_2609_26337
