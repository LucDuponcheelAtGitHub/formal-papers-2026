module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Chen, Tenyo Takahashi, "Most
   Properties are Undecidable for Transitive Tense Logics", arXiv:2606.31863,
   https://arxiv.org/abs/2606.31863, DOI: https://doi.org/10.4204/EPTCS.447.11. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31863.Prerequisites.Logic.Modal.TabularTense
public import Papers.arxiv_2606_31863.MinskySimulation

import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Basic

/-!
# Incompleteness and Undecidability Reduction in $\mathrm{NExt}(\mathbf{K4}_t)$

This module formalizes the Kripke-frame-unvalidatable formula $\phi_0$ (`phi0`), the reduction
axioms and logics $L(t, k, l)$ (`reductionAxiom`, `reductionLogic`), their primitive recursiveness
(`primrec_reductionAxiom`), Lemma `lem:no-frame-for-phi0`, Lemma `lem:at0-validates-phi0`, Lemma
`lem:tkl-notin-T-implies-FMsnm-validates-Ltkl` (parts (1)–(3)), and Lemma `Lem:reduction-K4t`.

## Main declarations

- `phi0`, `reachClaimFormula`, `incompGuardFormula`, `reductionAxiom`, `reductionLogic`:
  reduction formula schema and logic $L(t, k, l)$ (`main.tex`, Section 3).
- `primrec_reductionAxiom`: computability of the reduction map $c \mapsto \mathrm{ax}_{L}(c)$.
- `lem_no_frame_for_phi0`: Lemma `lem:no-frame-for-phi0`.
- `lem_at0_validates_phi0`: Lemma `lem:at0-validates-phi0`.
- `lem_tkl_notin_T_implies_FMsnm_validates_Ltkl_1`,
  `lem_tkl_notin_T_implies_FMsnm_validates_Ltkl_2`,
  `lem_tkl_notin_T_implies_FMsnm_validates_Ltkl_3`: Lemma
  `lem:tkl-notin-T-implies-FMsnm-validates-Ltkl` (1)–(3).
- `lem_reduction_K4t`: Lemma `Lem:reduction-K4t`.
-/

public section

namespace Papers.arxiv_2606_31863

open MultiModal Minsky

universe w

section ReductionDefinitions

/-- Formula $\phi_0(p, q, t_0)$ forcing Kripke incompleteness while remaining valid at $c_{t_0}$
on Chagrov's general frame (`main.tex`, Section 3). -/
def phi0 (p q t₀ : ℕ) : Formula (Fin 2) ℕ :=
  ((Formula.pastBox ((Formula.pastBox ((Formula.var p).imp (.pastBox (.var p)))).imp
      (.var p))).imp
    (Formula.pastBox (.var p))).and
  ((Formula.pastBox (((Formula.futBox (.var q)).and (Formula.var q).neg).imp
      (Formula.pastDia ((Formula.boxIter 2 (.var q)).and (Formula.var q).neg.futDia)))).and
    (Formula.pastDia (Formula.boxIter (t₀ + 2) .bot)))

lemma phi0_def (p q t₀ : ℕ) :
    phi0 p q t₀ =
      ((Formula.pastBox ((Formula.pastBox ((Formula.var p).imp (.pastBox (.var p)))).imp
          (.var p))).imp
        (Formula.pastBox (.var p))).and
      ((Formula.pastBox (((Formula.futBox (.var q)).and (Formula.var q).neg).imp
          (Formula.pastDia ((Formula.boxIter 2 (.var q)).and (Formula.var q).neg.futDia)))).and
        (Formula.pastDia (Formula.boxIter (t₀ + 2) .bot))) := by
  unfold phi0; rfl

private lemma varsOf_boxIter_eq {P : Type*} [DecidableEq P] :
    ∀ (n : ℕ) (φ : Formula (Fin 2) P), (Formula.boxIter n φ).varsOf = φ.varsOf
  | 0, _ => by simp
  | n + 1, φ => by simp [Formula.boxIter_succ, varsOf_boxIter_eq n φ]

lemma mem_varsOf_phi0 {p q t₀ v : ℕ} (hv : v ∈ (phi0 p q t₀).varsOf) :
    v = p ∨ v = q := by
  rw [phi0_def] at hv
  simp [varsOf_boxIter_eq] at hv
  tauto

/-- Reachability-claim implication
$(\neg\alpha \land \Delta^{\le 5}\sigma(c_0)) \to (\neg\alpha \land \Delta^{\le 5}\sigma(c))$. -/
def reachClaimFormula {t₀ : ℕ} (α : Formula (Fin 2) ℕ) (c₀ c : Config (Fin t₀)) :
    Formula (Fin 2) ℕ :=
  (cfgFormula α c₀.state.1 (phiA c₀.reg₁) (phiB c₀.reg₂)).imp
    (cfgFormula α c.state.1 (phiA c.reg₁) (phiB c.reg₂))

lemma reachClaimFormula_def {t₀ : ℕ} (α : Formula (Fin 2) ℕ) (c₀ c : Config (Fin t₀)) :
    reachClaimFormula α c₀ c =
      (cfgFormula α c₀.state.1 (phiA c₀.reg₁) (phiB c₀.reg₂)).imp
        (cfgFormula α c.state.1 (phiA c.reg₁) (phiB c.reg₂)) := by
  unfold reachClaimFormula; rfl

/-- Guarded incompleteness conjunct
$\neg\alpha \to \nabla^{\le 5}(\phi_{c_{t_0}} \to \phi_0) \land \Delta^{\le 5}\phi_{c_{t_0}}$. -/
def incompGuardFormula (α : Formula (Fin 2) ℕ) (t₀ : ℕ) : Formula (Fin 2) ℕ :=
  α.neg.imp
    ((Formula.nablaIter 5 ((phiC t₀).imp (phi0 (p0 α) (q0 α) t₀))).and
      (Formula.deltaIter 5 (phiC t₀)))

lemma incompGuardFormula_def (α : Formula (Fin 2) ℕ) (t₀ : ℕ) :
    incompGuardFormula α t₀ =
      α.neg.imp
        ((Formula.nablaIter 5 ((phiC t₀).imp (phi0 (p0 α) (q0 α) t₀))).and
          (Formula.deltaIter 5 (phiC t₀))) := by
  unfold incompGuardFormula; rfl

/-- Single axiom defining $L(t, k, l)$ over $\mathbf{K4}_t$ (`main.tex`, Section 3). -/
def reductionAxiom {t₀ : ℕ} (α : Formula (Fin 2) ℕ) (M : Machine (Fin t₀))
    (c₀ c : Config (Fin t₀)) : Formula (Fin 2) ℕ :=
  (axM α M).and (((reachClaimFormula α c₀ c).imp α).and (incompGuardFormula α t₀))

lemma reductionAxiom_def {t₀ : ℕ} (α : Formula (Fin 2) ℕ) (M : Machine (Fin t₀))
    (c₀ c : Config (Fin t₀)) :
    reductionAxiom α M c₀ c =
      (axM α M).and (((reachClaimFormula α c₀ c).imp α).and (incompGuardFormula α t₀)) := by
  unfold reductionAxiom; rfl

/-- The reduction logic $L(t, k, l) := \mathbf{K4}_t \oplus \mathrm{reductionAxiom}(\alpha, M,
c_0, c)$ (`main.tex`, Section 3). -/
def reductionLogic {t₀ : ℕ} (α : Formula (Fin 2) ℕ) (M : Machine (Fin t₀))
    (c₀ c : Config (Fin t₀)) : Set (Formula (Fin 2) ℕ) :=
  logicAdd (logicK4t : Set (Formula (Fin 2) ℕ)) (reductionAxiom α M c₀ c)

lemma reductionLogic_def {t₀ : ℕ} (α : Formula (Fin 2) ℕ) (M : Machine (Fin t₀))
    (c₀ c : Config (Fin t₀)) :
    reductionLogic α M c₀ c =
      logicAdd (logicK4t : Set (Formula (Fin 2) ℕ)) (reductionAxiom α M c₀ c) := by
  unfold reductionLogic; rfl

end ReductionDefinitions

section PrimrecReduction

private lemma primrec_diaIter (φ : Formula (Fin 2) ℕ) :
    Primrec (fun n : ℕ ↦ Formula.diaIter n φ) := by
  have hrec := Primrec.nat_rec (Primrec.id (α := Formula (Fin 2) ℕ))
    (Primrec.to₂ (Formula.primrec₂_dia.comp (.const (0 : Fin 2)) (Primrec.snd.comp .snd)))
  refine (hrec.comp (.const φ) .id).of_eq fun n ↦ ?_
  induction n with
  | zero => simp
  | succ k ih =>
    dsimp only [id_eq] at ih ⊢
    simp only [Formula.diaIter_succ, Formula.futDia_def, ih]

private lemma primrec_phiA : Primrec phiA := by
  have hd : Primrec (fun n : ℕ ↦ Formula.diaIter n phiA0) := primrec_diaIter phiA0
  have hd1 : Primrec (fun n : ℕ ↦ Formula.diaIter (n + 1) phiA0) := hd.comp Primrec.succ
  have hbranch : Primrec (fun n : ℕ ↦
      phiAReg.and ((Formula.diaIter n phiA0).and (Formula.diaIter (n + 1) phiA0).neg)) :=
    Formula.primrec₂_and.comp (.const phiAReg)
      (Formula.primrec₂_and.comp hd (Formula.primrec_neg.comp hd1))
  refine (Primrec.ite (Primrec.eq.comp .id (.const 0)) (.const phiA0) hbranch).of_eq fun n ↦ ?_
  cases n with
  | zero => simp [phiA_zero]
  | succ k => simp [phiA_succ]

private lemma primrec_phiB : Primrec phiB := by
  have hd : Primrec (fun n : ℕ ↦ Formula.diaIter n phiB0) := primrec_diaIter phiB0
  have hd1 : Primrec (fun n : ℕ ↦ Formula.diaIter (n + 1) phiB0) := hd.comp Primrec.succ
  have hbranch : Primrec (fun n : ℕ ↦
      phiBReg.and ((Formula.diaIter n phiB0).and (Formula.diaIter (n + 1) phiB0).neg)) :=
    Formula.primrec₂_and.comp (.const phiBReg)
      (Formula.primrec₂_and.comp hd (Formula.primrec_neg.comp hd1))
  refine (Primrec.ite (Primrec.eq.comp .id (.const 0)) (.const phiB0) hbranch).of_eq fun n ↦ ?_
  cases n with
  | zero => simp [phiB_zero]
  | succ k => simp [phiB_succ]

private lemma primrec_phiC : Primrec phiC := by
  have hd : Primrec (fun n : ℕ ↦ Formula.diaIter n phiC0) := primrec_diaIter phiC0
  have hd1 : Primrec (fun n : ℕ ↦ Formula.diaIter (n + 1) phiC0) := hd.comp Primrec.succ
  have hbranch : Primrec (fun n : ℕ ↦
      (Formula.diaIter n phiC0).and (Formula.diaIter (n + 1) phiC0).neg) :=
    Formula.primrec₂_and.comp hd (Formula.primrec_neg.comp hd1)
  refine (Primrec.ite (Primrec.eq.comp .id (.const 0)) (.const phiC0) hbranch).of_eq fun n ↦ ?_
  cases n with
  | zero => simp [phiC_zero]
  | succ k => simp [phiC_succ]

private lemma primrec_futDia :
    Primrec (Formula.futDia : Formula (Fin 2) ℕ → Formula (Fin 2) ℕ) :=
  (Formula.primrec₂_dia.comp (.const 0) .id).of_eq fun φ ↦ by
    simp [Formula.futDia_def]

private lemma primrec_futBox :
    Primrec (Formula.futBox : Formula (Fin 2) ℕ → Formula (Fin 2) ℕ) :=
  (Formula.primrec₂_box.comp (.const 0) .id).of_eq fun φ ↦ by
    simp [Formula.futBox_def]

private lemma primrec_pastDia :
    Primrec (Formula.pastDia : Formula (Fin 2) ℕ → Formula (Fin 2) ℕ) :=
  (Formula.primrec₂_dia.comp (.const 1) .id).of_eq fun φ ↦ by
    simp [Formula.pastDia_def]

private lemma primrec_deltaStep :
    Primrec (fun ψ : Formula (Fin 2) ℕ ↦ ψ.or (ψ.futDia.or ψ.pastDia)) :=
  Formula.primrec₂_or.comp .id (Formula.primrec₂_or.comp primrec_futDia primrec_pastDia)

private lemma primrec_deltaIter5 :
    Primrec (Formula.deltaIter 5 : Formula (Fin 2) ℕ → Formula (Fin 2) ℕ) :=
  (primrec_deltaStep.comp (primrec_deltaStep.comp (primrec_deltaStep.comp
    (primrec_deltaStep.comp primrec_deltaStep)))).of_eq fun φ ↦ by
      simp [Formula.deltaIter_succ]

private lemma primrec_reachClaimFormula {t₀ : ℕ} (α : Formula (Fin 2) ℕ)
    (c₀ : Config (Fin t₀)) :
    Primrec (fun c : Config (Fin t₀) ↦ reachClaimFormula α c₀ c) := by
  have heq : Primrec (Config.equivProd (Fin t₀)) := Primrec.of_equiv
  have hst : Primrec (fun c : Config (Fin t₀) ↦ c.state.1) :=
    ((Primrec.dom_finite (Fin.val : Fin t₀ → ℕ)).comp (Primrec.fst.comp heq)).of_eq fun _ ↦ by
      simp
  have hr1 : Primrec (fun c : Config (Fin t₀) ↦ c.reg₁) :=
    ((Primrec.fst.comp Primrec.snd).comp heq).of_eq fun _ ↦ by simp
  have hr2 : Primrec (fun c : Config (Fin t₀) ↦ c.reg₂) :=
    ((Primrec.snd.comp Primrec.snd).comp heq).of_eq fun _ ↦ by simp
  have hpi : Primrec (fun c : Config (Fin t₀) ↦ phiA c.reg₁) := primrec_phiA.comp hr1
  have hkap : Primrec (fun c : Config (Fin t₀) ↦ phiB c.reg₂) := primrec_phiB.comp hr2
  have hc1 : Primrec (fun c : Config (Fin t₀) ↦ (phiC c.state.1).futDia) :=
    primrec_futDia.comp (primrec_phiC.comp hst)
  have hc2 : Primrec (fun c : Config (Fin t₀) ↦ Formula.futBox (phiC (c.state.1 + 1)).neg) :=
    primrec_futBox.comp (Formula.primrec_neg.comp (primrec_phiC.comp (Primrec.succ.comp hst)))
  let guardF (χ : Formula (Fin 2) ℕ) : Formula (Fin 2) ℕ :=
    Formula.futBox (χ.futDia.and (Formula.futBox phiC0.neg)).neg
  have hguard : Primrec guardF :=
    primrec_futBox.comp (Formula.primrec_neg.comp
      (Formula.primrec₂_and.comp primrec_futDia (.const (Formula.futBox phiC0.neg))))
  have hsig : Primrec (fun c : Config (Fin t₀) ↦
      sigma c.state.1 (phiA c.reg₁) (phiB c.reg₂)) := by
    have h4 := Formula.primrec₂_and.comp (primrec_futDia.comp hkap) (hguard.comp hkap)
    have h3 := Formula.primrec₂_and.comp (hguard.comp hpi) h4
    have h2 := Formula.primrec₂_and.comp (primrec_futDia.comp hpi) h3
    have h1 := Formula.primrec₂_and.comp hc2 h2
    exact (Formula.primrec₂_and.comp hc1 h1).of_eq fun c ↦ by rw [sigma_def]
  have hcfg : Primrec (fun c : Config (Fin t₀) ↦
      cfgFormula α c.state.1 (phiA c.reg₁) (phiB c.reg₂)) :=
    (Formula.primrec₂_and.comp (.const α.neg) (primrec_deltaIter5.comp hsig)).of_eq fun c ↦ by
      rw [cfgFormula_def]
  exact (Formula.primrec₂_imp.comp
    (.const (cfgFormula α c₀.state.1 (phiA c₀.reg₁) (phiB c₀.reg₂))) hcfg).of_eq fun c ↦ by
      rw [reachClaimFormula_def]

/-- The reduction axiom map `c ↦ reductionAxiom α M c₀ c` is primitive recursive (`main.tex`,
Section 3). -/
theorem primrec_reductionAxiom {t₀ : ℕ} (α : Formula (Fin 2) ℕ) (M : Machine (Fin t₀))
    (c₀ : Config (Fin t₀)) :
    Primrec (fun c : Config (Fin t₀) ↦ reductionAxiom α M c₀ c) := by
  have hrhs := Formula.primrec₂_and.comp
    (Formula.primrec₂_imp.comp (primrec_reachClaimFormula α c₀) (.const α))
    (.const (incompGuardFormula α t₀))
  exact (Formula.primrec₂_and.comp (.const (axM α M)) hrhs).of_eq fun c ↦ by
    rw [reductionAxiom_def]

end PrimrecReduction

section Phi0Lemmas

private lemma irrefl_of_boxIter_succ_bot {W : Type*} {R : SetRel W W}
    {V : ℕ → Set W} {b : W} (k : ℕ)
    (hb : (Formula.boxIter (k + 1) (.bot : Formula (Fin 2) ℕ)).KripkeSatisfies (tenseRel R) V b) :
    (b, b) ∉ R := by
  intro hbb
  have hpow : ∀ m : ℕ, (b, b) ∈ ((R.comp ·)^[m] SetRel.id) := by
    intro m
    induction m with
    | zero => exact SetRel.mem_id.mpr rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', SetRel.mem_comp]
      exact ⟨b, hbb, ih⟩
  rw [Formula.kripkeSatisfies_boxIter, tenseRel_zero] at hb
  exact Formula.kripkeSatisfies_bot.mp (hb b (hpow (k + 1)))

private lemma boxIter_two_satisfies_iff {W : Type*} {R : SetRel W W} {V : ℕ → Set W}
    {w : W} {φ : Formula (Fin 2) ℕ} :
    (Formula.boxIter 2 φ).KripkeSatisfies (tenseRel R) V w ↔
      ∀ u₁ u₂ : W, (w, u₁) ∈ R → (u₁, u₂) ∈ R → φ.KripkeSatisfies (tenseRel R) V u₂ := by
  rw [Formula.boxIter_succ, Formula.boxIter_succ, Formula.boxIter_zero]
  simp only [Formula.kripkeSatisfies_futBox, tenseRel_zero]
  exact ⟨fun h u₁ u₂ h1 h2 ↦ h u₁ h1 u₂ h2, fun h u₁ h1 u₂ h2 ↦ h u₁ u₂ h1 h2⟩

/-- Lemma `lem:no-frame-for-phi0` (`main.tex`, Section 3): for every Kripke frame
$\mathfrak{F} = (Y, S) \models \mathbf{K4}_t$ and every $y \in Y$, $\mathfrak{F}, y \not\models
\phi_0$. -/
theorem lem_no_frame_for_phi0 {p q t₀ : ℕ} (F : TenseKripkeFrame.{w})
    (hK4t : (logicK4t : Set (Formula (Fin 2) ℕ)) ⊆ F.logic) (y : F.World) :
    ¬ ∀ V : ℕ → Set F.World, F.Satisfies V y (phi0 p q t₀) := by
  classical
  intro hvalid
  have htrans : F.rel.IsTrans := TenseKripkeFrame.isTrans_of_logicK4t_subset hK4t
  have h1 : ∀ V : ℕ → Set F.World,
      F.Satisfies V y (Formula.pastDia (Formula.boxIter (t₀ + 2) .bot)) := fun V ↦ by
    have hv := hvalid V
    rw [TenseKripkeFrame.satisfies_iff, phi0_def] at hv
    exact TenseKripkeFrame.satisfies_iff.mpr hv.2.2
  have h2 : ∀ V : ℕ → Set F.World,
      F.Satisfies V y (Formula.pastBox (((Formula.futBox (.var q)).and (Formula.var q).neg).imp
        (Formula.pastDia ((Formula.boxIter 2 (.var q)).and (Formula.var q).neg.futDia)))) :=
    fun V ↦ by
      have hv := hvalid V
      rw [TenseKripkeFrame.satisfies_iff, phi0_def] at hv
      exact TenseKripkeFrame.satisfies_iff.mpr hv.2.1
  have h3 : ∀ V : ℕ → Set F.World,
      F.Satisfies V y ((Formula.pastBox
        ((Formula.pastBox ((Formula.var p).imp (.pastBox (.var p)))).imp (.var p))).imp
        (Formula.pastBox (.var p))) := fun V ↦ by
    have hv := hvalid V
    rw [TenseKripkeFrame.satisfies_iff, phi0_def] at hv
    exact TenseKripkeFrame.satisfies_iff.mpr hv.1
  have hb_ex : ∃ b : F.World, (b, y) ∈ F.rel ∧ (b, b) ∉ F.rel := by
    have hb := h1 (fun _ ↦ ∅)
    simp only [TenseKripkeFrame.satisfies_iff, Formula.kripkeSatisfies_pastDia, tenseRel_one,
      SetRel.mem_inv] at hb
    obtain ⟨b, hby, hbox⟩ := hb
    exact ⟨b, hby, irrefl_of_boxIter_succ_bot (t₀ + 1) hbox⟩
  have hstep : ∀ z : F.World, (z, y) ∈ F.rel → (z, z) ∉ F.rel →
      ∃ z' : F.World, (z', z) ∈ F.rel ∧ (z', y) ∈ F.rel ∧ (z', z') ∉ F.rel := by
    intro z hzy hzz
    let Vz : ℕ → Set F.World := fun r ↦ if r = q then {w | (z, w) ∈ F.rel} else ∅
    have hVz := h2 Vz
    simp only [TenseKripkeFrame.satisfies_iff, Formula.kripkeSatisfies_pastBox, tenseRel_one,
      SetRel.mem_inv] at hVz
    have himp := hVz z hzy
    simp only [Formula.kripkeSatisfies_imp, Formula.kripkeSatisfies_and,
      Formula.kripkeSatisfies_futBox, Formula.kripkeSatisfies_neg, Formula.kripkeSatisfies_var,
      Formula.kripkeSatisfies_pastDia, tenseRel_zero, tenseRel_one, SetRel.mem_inv] at himp
    have hprem : (∀ v, (z, v) ∈ F.rel → v ∈ Vz q) ∧ z ∉ Vz q := by
      refine ⟨fun v hzv ↦ ?_, fun hz ↦ hzz ?_⟩
      · simp only [Vz, ↓reduceIte, Set.mem_ofPred_eq]; exact hzv
      · simpa [Vz] using hz
    obtain ⟨z', hz'z, hbox2, _⟩ := himp hprem
    have hz'y : (z', y) ∈ F.rel := F.rel.trans hz'z hzy
    have hz'irr : (z', z') ∉ F.rel := by
      intro hz'z'
      rw [boxIter_two_satisfies_iff] at hbox2
      have hzq : z ∈ Vz q := by
        simpa [Formula.kripkeSatisfies_var] using hbox2 z' z hz'z' hz'z
      simp only [Vz, ↓reduceIte, Set.mem_ofPred_eq] at hzq
      exact hzz hzq
    exact ⟨z', hz'z, hz'y, hz'irr⟩
  let next (w : {x : F.World // (x, y) ∈ F.rel ∧ (x, x) ∉ F.rel}) :
      {x : F.World // (x, y) ∈ F.rel ∧ (x, x) ∉ F.rel} :=
    let hex := hstep w.1 w.2.1 w.2.2
    ⟨hex.choose, hex.choose_spec.2.1, hex.choose_spec.2.2⟩
  let zPair : ℕ → {x : F.World // (x, y) ∈ F.rel ∧ (x, x) ∉ F.rel} :=
    Nat.rec ⟨hb_ex.choose, hb_ex.choose_spec.1, hb_ex.choose_spec.2⟩ fun _ p ↦ next p
  let z : ℕ → F.World := fun i ↦ (zPair i).1
  have hz_y : ∀ i : ℕ, (z i, y) ∈ F.rel := fun i ↦ (zPair i).2.1
  have hz_irr : ∀ i : ℕ, (z i, z i) ∉ F.rel := fun i ↦ (zPair i).2.2
  have hz_succ : ∀ i : ℕ, (z (i + 1), z i) ∈ F.rel := fun i ↦
    (hstep (zPair i).1 (zPair i).2.1 (zPair i).2.2).choose_spec.1
  have hz_lt : ∀ {j i : ℕ}, j < i → (z i, z j) ∈ F.rel := by
    intro j i hji
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hji
    induction k with
    | zero => exact hz_succ j
    | succ k ih =>
      have hk : j < j + k + 1 := by omega
      exact F.rel.trans (hz_succ (j + k + 1)) (ih hk)
  have hz_inj : Function.Injective z := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hlt
    · have hrel := hz_lt hlt
      rw [hij] at hrel
      exact False.elim (hz_irr j hrel)
    · rfl
    · have hrel := hz_lt hlt
      rw [hij] at hrel
      exact False.elim (hz_irr j hrel)
  let V : ℕ → Set F.World := fun r ↦ if r = p then {w | ∀ j : ℕ, w ≠ z (2 * j + 1)} else ∅
  have hV := h3 V
  rw [TenseKripkeFrame.satisfies_iff, Formula.kripkeSatisfies_imp] at hV
  have hboxp : Formula.KripkeSatisfies (tenseRel F.rel) V y (Formula.pastBox (.var p)) := by
    apply hV
    rw [Formula.kripkeSatisfies_pastBox, tenseRel_one]
    intro w _
    rw [Formula.kripkeSatisfies_imp, Formula.kripkeSatisfies_var]
    intro hprem
    simp only [V, ↓reduceIte, Set.mem_ofPred_eq]
    intro j heqw
    rw [Formula.kripkeSatisfies_pastBox, tenseRel_one] at hprem
    have h2 : Formula.KripkeSatisfies (tenseRel F.rel) V (z (2 * j + 2))
        ((Formula.var p).imp (.pastBox (.var p))) := by
      apply hprem (z (2 * j + 2))
      rw [heqw]
      exact SetRel.mem_inv.mpr (hz_succ (2 * j + 1))
    rw [Formula.kripkeSatisfies_imp, Formula.kripkeSatisfies_var] at h2
    have hzin : z (2 * j + 2) ∈ V p := by
      simp only [V, ↓reduceIte, Set.mem_ofPred_eq]
      intro m hm
      have heq := hz_inj (a₁ := 2 * j + 2) (a₂ := 2 * m + 1) hm
      omega
    have hbox_next := h2 hzin
    rw [Formula.kripkeSatisfies_pastBox, tenseRel_one] at hbox_next
    have hz3 : z (2 * j + 3) ∈ V p :=
      hbox_next (z (2 * j + 3)) (SetRel.mem_inv.mpr (hz_succ (2 * j + 2)))
    simp only [V, ↓reduceIte, Set.mem_ofPred_eq] at hz3
    exact hz3 (j + 1) (congrArg z (show 2 * j + 3 = 2 * (j + 1) + 1 by omega))
  simp only [Formula.kripkeSatisfies_pastBox, tenseRel_one, SetRel.mem_inv] at hboxp
  have hz1 : z 1 ∈ V p := hboxp (z 1) (hz_y 1)
  simp only [V, ↓reduceIte, Set.mem_ofPred_eq] at hz1
  exact hz1 0 rfl

private lemma chagrov_satisfies_iff {t₀ : ℕ} {M : Machine (Fin t₀)} {c₀ : Config (Fin t₀)}
    {V : ℕ → Set (ChagrovWorld M c₀)} {w : ChagrovWorld M c₀} {φ : Formula (Fin 2) ℕ} :
    (chagrovFrame M c₀).Satisfies V w φ ↔
      φ.KripkeSatisfies (tenseRel (chagrovRel M c₀)) V w :=
  TenseGeneralFrame.satisfies_iff

private lemma mem_chagrovRel_iff' {t₀ : ℕ} {M : Machine (Fin t₀)} {c₀ : Config (Fin t₀)}
    {x y : ChagrovWorld M c₀} :
    (x, y) ∈ chagrovRel M c₀ ↔
      (∃ c hc c' hc', x = .cfg c hc ∧ y = .cfg c' hc' ∧ c = c') ∨
      (∃ c hc j, x = .cfg c hc ∧ y = .cNode j ∧ j ≤ c.state.1) ∨
      (∃ c hc j, x = .cfg c hc ∧ y = .aNode j ∧ j ≤ c.reg₁) ∨
      (∃ c hc j, x = .cfg c hc ∧ y = .bNode j ∧ j ≤ c.reg₂) ∨
      (∃ i j, x = .cNode i ∧ y = .cNode j ∧ j < i) ∨
      (∃ i j, x = .aNode i ∧ y = .aNode j ∧ j < i) ∨
      (∃ i j, x = .bNode i ∧ y = .bNode j ∧ j < i) ∨
      (x = .aPrime ∧ y = .aNode 0) ∨
      (x = .bPrime ∧ y = .bNode 0) ∨
      (x = .bPrime ∧ y = .bDoublePrime) :=
  mem_chagrovFrame_rel_iff

private lemma chagrov_rel_cNode_pred_gt {t₀ : ℕ} {M : Machine (Fin t₀)} {c₀ : Config (Fin t₀)}
    {i : ℕ} (hi : t₀ ≤ i) {u : ChagrovWorld M c₀} :
    (u, .cNode i) ∈ chagrovRel M c₀ ↔ ∃ k : ℕ, i < k ∧ u = .cNode k := by
  refine ⟨fun hu ↦ ?_, by rintro ⟨k, hk, rfl⟩; exact chagrovRel_cNode_cNode_iff.mpr hk⟩
  cases u with
  | cNode k => exact ⟨k, chagrovRel_cNode_cNode_iff.mp hu, rfl⟩
  | cfg c hc =>
    have hle : i ≤ c.state.1 := chagrovRel_cfg_cNode_iff.mp hu
    have hlt : c.state.1 < t₀ := c.state.isLt
    omega
  | aNode _ | bNode _ | aPrime | bPrime | bDoublePrime =>
    rw [mem_chagrovRel_iff'] at hu
    rcases hu with ⟨_, _, _, _, hx, hy, _⟩ | ⟨_, _, _, hx, hy, _⟩ | ⟨_, _, _, hx, hy, _⟩ |
      ⟨_, _, _, hx, hy, _⟩ | ⟨_, _, hx, hy, _⟩ | ⟨_, _, hx, hy, _⟩ | ⟨_, _, hx, hy, _⟩ |
      ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
      cases hx <;> cases hy

private lemma chagrov_cNode_rel_iff {t₀ : ℕ} {M : Machine (Fin t₀)} {c₀ : Config (Fin t₀)}
    {i : ℕ} {v : ChagrovWorld M c₀} :
    (.cNode i, v) ∈ chagrovRel M c₀ ↔ ∃ j : ℕ, j < i ∧ v = .cNode j := by
  refine ⟨fun hv ↦ ?_, by rintro ⟨j, hj, rfl⟩; exact chagrovRel_cNode_cNode_iff.mpr hj⟩
  cases v with
  | cNode j => exact ⟨j, chagrovRel_cNode_cNode_iff.mp hv, rfl⟩
  | cfg _ _ | aNode _ | bNode _ | aPrime | bPrime | bDoublePrime =>
    rw [mem_chagrovRel_iff'] at hv
    rcases hv with ⟨_, _, _, _, hx, hy, _⟩ | ⟨_, _, _, hx, hy, _⟩ | ⟨_, _, _, hx, hy, _⟩ |
      ⟨_, _, _, hx, hy, _⟩ | ⟨_, _, hx, hy, _⟩ | ⟨_, _, hx, hy, _⟩ | ⟨_, _, hx, hy, _⟩ |
      ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
      cases hx; cases hy

private lemma cNode_relPow_le {t₀ : ℕ} {M : Machine (Fin t₀)} {c₀ : Config (Fin t₀)} :
    ∀ (k m : ℕ) (y : ChagrovWorld M c₀),
      ((.cNode m : ChagrovWorld M c₀), y) ∈ ((chagrovRel M c₀).comp ·)^[k] SetRel.id →
      ∃ j : ℕ, j + k ≤ m ∧ y = .cNode j
  | 0, m, y, hy => by
    simp only [Function.iterate_zero, id_eq, SetRel.mem_id] at hy
    exact ⟨m, by omega, hy.symm⟩
  | k + 1, m, y, hy => by
    rw [Function.iterate_succ_apply', SetRel.mem_comp] at hy
    obtain ⟨v, hmv, hvy⟩ := hy
    obtain ⟨i, hi, rfl⟩ := chagrov_cNode_rel_iff.mp hmv
    obtain ⟨j, hj, rfl⟩ := cNode_relPow_le k i y hvy
    exact ⟨j, by omega, rfl⟩

/-- Lemma `lem:at0-validates-phi0` (`main.tex`, Section 3):
$\mathfrak{F}(\mathcal{M}, c_0), c_{t_0} \models \phi_0(p, q, t_0)$. -/
theorem lem_at0_validates_phi0 {t₀ : ℕ} (M : Machine (Fin t₀)) (c₀ : Config (Fin t₀))
    (p q : ℕ) (V : ℕ → Set (ChagrovWorld M c₀))
    (hV : (chagrovFrame M c₀).IsAdmissibleVal V) :
    (chagrovFrame M c₀).Satisfies V (.cNode t₀) (phi0 p q t₀) := by
  classical
  rw [chagrov_satisfies_iff, phi0_def, Formula.kripkeSatisfies_and, Formula.kripkeSatisfies_and]
  refine ⟨?_, ?_, ?_⟩
  · rw [Formula.kripkeSatisfies_imp]
    intro hprem
    by_contra hcon
    simp only [Formula.kripkeSatisfies_pastBox, tenseRel_one, SetRel.mem_inv] at hprem hcon
    push Not at hcon
    obtain ⟨u₀, hu₀_rel, hu₀_not⟩ := hcon
    obtain ⟨i₀, hi₀_gt, rfl⟩ := (chagrov_rel_cNode_pred_gt le_rfl).mp hu₀_rel
    have hstep_c : ∀ k : ℕ, t₀ < k → ChagrovWorld.cNode k ∉ V p →
        ∃ m : ℕ, k < m ∧ ChagrovWorld.cNode m ∈ V p ∧
          ∃ k' : ℕ, m < k' ∧ ChagrovWorld.cNode k' ∉ V p := by
      intro k hk_gt hk_not
      have hloc := hprem (.cNode k) (chagrovRel_cNode_cNode_iff.mpr hk_gt)
      rw [Formula.kripkeSatisfies_imp, Formula.kripkeSatisfies_var] at hloc
      have hn : ¬ Formula.KripkeSatisfies (tenseRel (chagrovRel M c₀)) V (.cNode k)
          (Formula.pastBox ((Formula.var p).imp (.pastBox (.var p)))) := fun h ↦ hk_not (hloc h)
      simp only [Formula.kripkeSatisfies_pastBox, tenseRel_one, SetRel.mem_inv] at hn
      push Not at hn
      obtain ⟨v, hvk, hv_not⟩ := hn
      obtain ⟨m, hm_gt, rfl⟩ := (chagrov_rel_cNode_pred_gt (by omega : t₀ ≤ k)).mp hvk
      rw [Formula.kripkeSatisfies_imp, Formula.kripkeSatisfies_var] at hv_not
      push Not at hv_not
      rcases hv_not with ⟨hm_in, hm_nb⟩
      simp only [Formula.kripkeSatisfies_pastBox, tenseRel_one, SetRel.mem_inv] at hm_nb
      push Not at hm_nb
      obtain ⟨w, hwm, hw_not⟩ := hm_nb
      obtain ⟨k', hk'_gt, rfl⟩ := (chagrov_rel_cNode_pred_gt (by omega : t₀ ≤ m)).mp hwm
      exact ⟨m, hm_gt, hm_in, k', hk'_gt, hw_not⟩
    have hunbounded : ∀ n : ℕ, ∃ k₁ k₂ : ℕ,
        n < k₁ ∧ ChagrovWorld.cNode k₁ ∈ V p ∧ n < k₂ ∧ ChagrovWorld.cNode k₂ ∉ V p := by
      intro n
      have hex_above : ∀ N : ℕ, ∃ k : ℕ,
          N < k ∧ t₀ < k ∧ ChagrovWorld.cNode k ∉ V p := by
        intro N
        induction N with
        | zero => exact ⟨i₀, by omega, hi₀_gt, hu₀_not⟩
        | succ N ih =>
          obtain ⟨k, hkN, hkt, hk_not⟩ := ih
          by_cases hk1 : N + 1 < k
          · exact ⟨k, hk1, hkt, hk_not⟩
          · obtain ⟨m, hm, _, k', hk', hk'_not⟩ := hstep_c k hkt hk_not
            exact ⟨k', by omega, by omega, hk'_not⟩
      obtain ⟨k, hkn, hkt, hk_not⟩ := hex_above n
      obtain ⟨m, hm_gt, hm_in, k', hk'_gt, hk'_not⟩ := hstep_c k hkt hk_not
      exact ⟨m, k', by omega, hm_in, by omega, hk'_not⟩
    have hVp : V p ∈ chagrovAdmissible M c₀ :=
      (TenseGeneralFrame.isAdmissibleVal_def (G := chagrovFrame M c₀) V ▸ hV) p
    rw [chagrovAdmissible_def, Set.mem_ofPred_eq] at hVp
    rcases hVp with hfin | hcofin
    · let N := hfin.toFinset.sup id + 1
      obtain ⟨k₁, _, hk1_gt, hk1_in, _⟩ := hunbounded N
      have hk1_lt : k₁ < N :=
        Nat.lt_succ_of_le (Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hk1_in))
      omega
    · let N := hcofin.toFinset.sup id + 1
      obtain ⟨_, k₂, _, _, hk2_gt, hk2_not⟩ := hunbounded N
      have hk2_lt : k₂ < N :=
        Nat.lt_succ_of_le (Finset.le_sup (f := id) (hcofin.mem_toFinset.mpr hk2_not))
      omega
  · simp only [Formula.kripkeSatisfies_pastBox, tenseRel_one, SetRel.mem_inv]
    intro u hu
    obtain ⟨i, hi, rfl⟩ := (chagrov_rel_cNode_pred_gt le_rfl).mp hu
    simp only [Formula.kripkeSatisfies_imp, Formula.kripkeSatisfies_and,
      Formula.kripkeSatisfies_futBox, Formula.kripkeSatisfies_neg, Formula.kripkeSatisfies_var,
      Formula.kripkeSatisfies_pastDia, Formula.kripkeSatisfies_futDia, tenseRel_zero,
      tenseRel_one, SetRel.mem_inv, boxIter_two_satisfies_iff]
    rintro ⟨hbig, hnot⟩
    refine ⟨.cNode (i + 1), chagrovRel_cNode_cNode_iff.mpr (Nat.lt_succ_self i), ?_,
      .cNode i, chagrovRel_cNode_cNode_iff.mpr (Nat.lt_succ_self i), hnot⟩
    intro u₁ u₂ hu₁ hu₂
    obtain ⟨j, hj, rfl⟩ := chagrov_cNode_rel_iff.mp hu₁
    obtain ⟨k, hk, rfl⟩ := chagrov_cNode_rel_iff.mp hu₂
    exact hbig (.cNode k) (chagrovRel_cNode_cNode_iff.mpr (by omega))
  · simp only [Formula.kripkeSatisfies_pastDia, tenseRel_one, SetRel.mem_inv]
    refine ⟨.cNode (t₀ + 1), chagrovRel_cNode_cNode_iff.mpr (Nat.lt_succ_self t₀), ?_⟩
    rw [Formula.kripkeSatisfies_boxIter, tenseRel_zero]
    intro y hy
    obtain ⟨j, hj, rfl⟩ := cNode_relPow_le (t₀ + 2) (t₀ + 1) y hy
    omega

end Phi0Lemmas

section ReductionLemmas

private lemma chagrov_satisfies_iff' {t₀ : ℕ} {M : Machine (Fin t₀)} {c₀ : Config (Fin t₀)}
    {V : ℕ → Set (ChagrovWorld M c₀)} {w : ChagrovWorld M c₀} {φ : Formula (Fin 2) ℕ} :
    (chagrovFrame M c₀).Satisfies V w φ ↔
      φ.KripkeSatisfies (tenseRel (chagrovRel M c₀)) V w :=
  TenseGeneralFrame.satisfies_iff

private lemma chagrov_satisfies_deltaIter' {t₀ : ℕ} {M : Machine (Fin t₀)} {c₀ : Config (Fin t₀)}
    {V : ℕ → Set (ChagrovWorld M c₀)} {x : ChagrovWorld M c₀} {k : ℕ} {φ : Formula (Fin 2) ℕ} :
    (chagrovFrame M c₀).Satisfies V x (Formula.deltaIter k φ) ↔
      ∃ y : ChagrovWorld M c₀,
        (x, y) ∈ relPow (tenseSharp (chagrovRel M c₀)) k ∧ (chagrovFrame M c₀).Satisfies V y φ := by
  simp only [chagrov_satisfies_iff']
  exact Formula.kripkeSatisfies_deltaIter k φ

private lemma chagrov_satisfies_nablaIter' {t₀ : ℕ} {M : Machine (Fin t₀)} {c₀ : Config (Fin t₀)}
    {V : ℕ → Set (ChagrovWorld M c₀)} {x : ChagrovWorld M c₀} {k : ℕ} {φ : Formula (Fin 2) ℕ} :
    (chagrovFrame M c₀).Satisfies V x (Formula.nablaIter k φ) ↔
      ∀ y : ChagrovWorld M c₀,
        (x, y) ∈ relPow (tenseSharp (chagrovRel M c₀)) k → (chagrovFrame M c₀).Satisfies V y φ := by
  simp only [chagrov_satisfies_iff']
  exact Formula.kripkeSatisfies_nablaIter k φ

private lemma phiA_truthSet {t₀ : ℕ} {M : Machine (Fin t₀)} {c₀ : Config (Fin t₀)}
    (V : ℕ → Set (ChagrovWorld M c₀)) (k : ℕ) :
    (phiA k).kripkeTruthSet (tenseRel (chagrovFrame M c₀).rel) V = {.aNode k} := by
  ext (x : ChagrovWorld M c₀)
  change x ∈ (phiA k).kripkeTruthSet (tenseRel (chagrovRel M c₀)) V ↔ x ∈ ({.aNode k} : Set _)
  rw [Formula.mem_kripkeTruthSet_iff, Set.mem_singleton_iff, ← chagrov_satisfies_iff']
  exact lem_FMsnm_ch_2 V x k

private lemma phiB_truthSet {t₀ : ℕ} {M : Machine (Fin t₀)} {c₀ : Config (Fin t₀)}
    (V : ℕ → Set (ChagrovWorld M c₀)) (l : ℕ) :
    (phiB l).kripkeTruthSet (tenseRel (chagrovFrame M c₀).rel) V = {.bNode l} := by
  ext (x : ChagrovWorld M c₀)
  change x ∈ (phiB l).kripkeTruthSet (tenseRel (chagrovRel M c₀)) V ↔ x ∈ ({.bNode l} : Set _)
  rw [Formula.mem_kripkeTruthSet_iff, Set.mem_singleton_iff, ← chagrov_satisfies_iff']
  exact lem_FMsnm_ch_3 V x l

private lemma not_sat_cfgFormula_of_not_reachable {t₀ : ℕ} {M : Machine (Fin t₀)}
    {c₀ c : Config (Fin t₀)} (hnot : ¬ M.Reachable c₀ c) (α : Formula (Fin 2) ℕ)
    (V : ℕ → Set (ChagrovWorld M c₀)) (w : ChagrovWorld M c₀) :
    ¬ (chagrovFrame M c₀).Satisfies V w
        (cfgFormula α c.state.1 (phiA c.reg₁) (phiB c.reg₂)) := by
  intro hsat
  rw [chagrov_satisfies_iff', cfgFormula_def, Formula.kripkeSatisfies_and] at hsat
  have hdelta : (chagrovFrame M c₀).Satisfies V w
      (Formula.deltaIter 5 (sigma c.state.1 (phiA c.reg₁) (phiB c.reg₂))) :=
    chagrov_satisfies_iff'.mpr hsat.2
  obtain ⟨u, _, hu⟩ := chagrov_satisfies_deltaIter'.mp hdelta
  obtain ⟨hc, _⟩ :=
    (lem_FMsnm_ch_10 V u c.state c.reg₁ c.reg₂ (phiA_truthSet V c.reg₁)
      (phiB_truthSet V c.reg₂)).mp hu
  exact hnot hc

private lemma sat_deltaIter5_sigma_initial {t₀ : ℕ} (M : Machine (Fin t₀)) (c₀ : Config (Fin t₀))
    (V : ℕ → Set (ChagrovWorld M c₀)) (w : ChagrovWorld M c₀) :
    (chagrovFrame M c₀).Satisfies V w
      (Formula.deltaIter 5 (sigma c₀.state.1 (phiA c₀.reg₁) (phiB c₀.reg₂))) := by
  rw [chagrov_satisfies_deltaIter']
  have hc₀ : M.Reachable c₀ c₀ := Machine.Reachable.refl c₀
  refine ⟨.cfg c₀ hc₀, chagrovFrame_relPow_tenseSharp_five M c₀ w (.cfg c₀ hc₀), ?_⟩
  exact (lem_FMsnm_ch_10 V (.cfg c₀ hc₀) c₀.state c₀.reg₁ c₀.reg₂
    (phiA_truthSet V c₀.reg₁) (phiB_truthSet V c₀.reg₂)).mpr ⟨hc₀, rfl⟩

/-- Lemma `lem:tkl-notin-T-implies-FMsnm-validates-Ltkl` (1) (`main.tex`, Section 3):
if $c_0 \not\rightsquigarrow c$, then $\mathfrak{F}(\mathcal{M}, c_0) \models L(c)$. -/
theorem lem_tkl_notin_T_implies_FMsnm_validates_Ltkl_1 {t₀ : ℕ} (α : Formula (Fin 2) ℕ)
    (M : Machine (Fin t₀)) {c₀ c : Config (Fin t₀)} (hnot : ¬ M.Reachable c₀ c) :
    reductionLogic α M c₀ c ⊆ (chagrovFrame M c₀).logic := by
  refine normalLogicClosure_minimal (Set.insert_subset ?_ (chagrovFrame_logicK4t_subset M c₀))
    (chagrovFrame M c₀).isNormalLogic_logic
  rw [TenseGeneralFrame.mem_logic_iff, TenseGeneralFrame.validOnFrame_iff]
  intro (V : ℕ → Set (ChagrovWorld M c₀)) hV (w : ChagrovWorld M c₀)
  rw [chagrov_satisfies_iff', reductionAxiom_def, Formula.kripkeSatisfies_and,
    Formula.kripkeSatisfies_and]
  refine ⟨?_, ?_, ?_⟩
  · exact chagrov_satisfies_iff'.mp
      ((TenseGeneralFrame.validOnFrame_iff.mp (lem_FMsnm_validates_AxM α M c₀)) V hV w)
  · rw [Formula.kripkeSatisfies_imp]
    intro himp
    by_contra hnα
    rw [reachClaimFormula_def, Formula.kripkeSatisfies_imp] at himp
    have hprem : (chagrovFrame M c₀).Satisfies V w
        (cfgFormula α c₀.state.1 (phiA c₀.reg₁) (phiB c₀.reg₂)) := by
      rw [chagrov_satisfies_iff', cfgFormula_def, Formula.kripkeSatisfies_and,
        Formula.kripkeSatisfies_neg]
      exact ⟨hnα, chagrov_satisfies_iff'.mp (sat_deltaIter5_sigma_initial M c₀ V w)⟩
    have hcon := himp (chagrov_satisfies_iff'.mp hprem)
    exact not_sat_cfgFormula_of_not_reachable hnot α V w (chagrov_satisfies_iff'.mpr hcon)
  · rw [incompGuardFormula_def, Formula.kripkeSatisfies_imp, Formula.kripkeSatisfies_and]
    intro _
    refine ⟨chagrov_satisfies_iff'.mp (chagrov_satisfies_nablaIter'.mpr fun u _ ↦ ?_),
      chagrov_satisfies_iff'.mp (chagrov_satisfies_deltaIter'.mpr ?_)⟩
    · rw [chagrov_satisfies_iff', Formula.kripkeSatisfies_imp]
      intro hu
      obtain rfl : u = .cNode t₀ := (lem_FMsnm_ch_1 V u t₀).mp (chagrov_satisfies_iff'.mpr hu)
      exact chagrov_satisfies_iff'.mp (lem_at0_validates_phi0 M c₀ (p0 α) (q0 α) V hV)
    · refine ⟨.cNode t₀, chagrovFrame_relPow_tenseSharp_five M c₀ w (.cNode t₀), ?_⟩
      exact (lem_FMsnm_ch_1 V (.cNode t₀) t₀).mpr rfl

/-- Lemma `lem:tkl-notin-T-implies-FMsnm-validates-Ltkl` (2) (`main.tex`, Section 3):
if $c_0 \not\rightsquigarrow c$ and $\mathfrak{F}(\mathcal{M}, c_0) \not\models \alpha$, then
$L(c)$ is Kripke incomplete (in universe `w`). -/
theorem lem_tkl_notin_T_implies_FMsnm_validates_Ltkl_2 {t₀ : ℕ} {α : Formula (Fin 2) ℕ}
    {M : Machine (Fin t₀)} {c₀ c : Config (Fin t₀)} (hnot : ¬ M.Reachable c₀ c)
    (hnval : ¬ (chagrovFrame M c₀).ValidOnFrame α) :
    ¬ IsKripkeComplete.{0, w} (reductionLogic α M c₀ c) := by
  let L := reductionLogic α M c₀ c
  have hα_not : α ∉ L := fun h ↦
    hnval ((TenseGeneralFrame.mem_logic_iff (G := chagrovFrame M c₀)).mp
      (lem_tkl_notin_T_implies_FMsnm_validates_Ltkl_1 α M hnot h))
  intro hcomp
  rw [isKripkeComplete_def] at hcomp
  dsimp only [L] at hα_not
  apply hα_not
  rw [← hcomp, mem_tenseClassLogic_iff]
  intro F hF
  rw [mem_tenseFr_iff] at hF
  have hL : IsNormalLogic L := isNormalLogic_logicAdd _ _
  have hK4t : (logicK4t : Set (Formula (Fin 2) ℕ)) ⊆ F.logic :=
    Set.Subset.trans (fun _ h ↦ subset_normalLogicClosure _ (Set.mem_insert_of_mem _ h)) hF
  have hguard_F : incompGuardFormula α t₀ ∈ F.logic := by
    have hax : reductionAxiom α M c₀ c ∈ L := subset_normalLogicClosure _ (Set.mem_insert _ _)
    exact hF (hL.mem_and_right (hL.mem_and_right hax))
  rw [TenseKripkeFrame.validOnFrame_iff]
  by_contra hnvalid
  push Not at hnvalid
  obtain ⟨V₀, w₀, hw₀⟩ := hnvalid
  have hg₀ : F.Satisfies V₀ w₀ (incompGuardFormula α t₀) :=
    (TenseKripkeFrame.validOnFrame_iff.mp (TenseKripkeFrame.mem_logic_iff.mp hguard_F)) V₀ w₀
  rw [TenseKripkeFrame.satisfies_iff, incompGuardFormula_def, Formula.kripkeSatisfies_imp,
    Formula.kripkeSatisfies_neg, Formula.kripkeSatisfies_and] at hg₀
  have hprem₀ : ¬ α.KripkeSatisfies (tenseRel F.rel) V₀ w₀ :=
    fun h ↦ hw₀ (TenseKripkeFrame.satisfies_iff.mpr h)
  have hd₀ := (hg₀ hprem₀).2
  rw [Formula.kripkeSatisfies_deltaIter] at hd₀
  obtain ⟨u, hwu, hu_phiC⟩ := hd₀
  apply lem_no_frame_for_phi0 (p := p0 α) (q := q0 α) (t₀ := t₀) F hK4t u
  intro V
  let V' : ℕ → Set F.World := fun v ↦ if v ∈ α.varsOf then V₀ v else V v
  have hV'_α : α.KripkeSatisfies (tenseRel F.rel) V' w₀ ↔
      α.KripkeSatisfies (tenseRel F.rel) V₀ w₀ :=
    Formula.kripkeSatisfies_congr_varsOf fun v hv ↦ by simp [V', hv]
  have hg' : F.Satisfies V' w₀ (incompGuardFormula α t₀) :=
    (TenseKripkeFrame.validOnFrame_iff.mp (TenseKripkeFrame.mem_logic_iff.mp hguard_F)) V' w₀
  rw [TenseKripkeFrame.satisfies_iff, incompGuardFormula_def, Formula.kripkeSatisfies_imp,
    Formula.kripkeSatisfies_neg, Formula.kripkeSatisfies_and, hV'_α] at hg'
  have hnab := (hg' hprem₀).1
  rw [Formula.kripkeSatisfies_nablaIter] at hnab
  have himp_u := hnab u hwu
  rw [Formula.kripkeSatisfies_imp] at himp_u
  have hu_phiC' : (phiC t₀).KripkeSatisfies (tenseRel F.rel) V' u :=
    (Formula.kripkeSatisfies_congr_varsOf fun v hv ↦ by
      rw [varsOf_phiC] at hv; simp at hv).mpr hu_phiC
  have hphi0' := himp_u hu_phiC'
  have hV'_phi0 : (phi0 (p0 α) (q0 α) t₀).KripkeSatisfies (tenseRel F.rel) V' u ↔
      (phi0 (p0 α) (q0 α) t₀).KripkeSatisfies (tenseRel F.rel) V u := by
    refine Formula.kripkeSatisfies_congr_varsOf fun v hv ↦ ?_
    rcases mem_varsOf_phi0 hv with rfl | rfl
    · simp [V', p0_notMem_varsOf]
    · simp [V', q0_notMem_varsOf]
  exact TenseKripkeFrame.satisfies_iff.mpr (hV'_phi0.mp hphi0')

private lemma reachClaim_mem_reductionLogic_iff {t₀ : ℕ} {α : Formula (Fin 2) ℕ}
    {M : Machine (Fin t₀)} {c₀ c : Config (Fin t₀)} (hnot : ¬ M.Reachable c₀ c)
    (hnval : ¬ (chagrovFrame M c₀).ValidOnFrame α) (c' : Config (Fin t₀)) :
    M.Reachable c₀ c' ↔ reachClaimFormula α c₀ c' ∈ reductionLogic α M c₀ c := by
  constructor
  · intro hreach
    have hred : reductionAxiom α M c₀ c ∈ reductionLogic α M c₀ c :=
      subset_normalLogicClosure _ (Set.mem_insert _ _)
    rw [reductionAxiom_def] at hred
    have hax : axM α M ∈ reductionLogic α M c₀ c :=
      (isNormalLogic_logicAdd _ _).mem_and_left hred
    have hsub : logicAdd (logicK4t : Set (Formula (Fin 2) ℕ)) (axM α M) ⊆
        reductionLogic α M c₀ c :=
      normalLogicClosure_minimal
        (Set.insert_subset hax
          fun _ h ↦ subset_normalLogicClosure _ (Set.mem_insert_of_mem _ h))
        (isNormalLogic_logicAdd _ _)
    exact hsub (lem_AxM_works α M hreach)
  · intro hmem
    by_contra hnot'
    have hval : (chagrovFrame M c₀).ValidOnFrame (reachClaimFormula α c₀ c') :=
      (TenseGeneralFrame.mem_logic_iff (G := chagrovFrame M c₀)).mp
        (lem_tkl_notin_T_implies_FMsnm_validates_Ltkl_1 α M hnot hmem)
    rw [TenseGeneralFrame.validOnFrame_iff] at hnval
    push Not at hnval
    obtain ⟨V, hV, w, hw⟩ := hnval
    have hsat := (TenseGeneralFrame.validOnFrame_iff.mp hval) V hV w
    rw [TenseGeneralFrame.satisfies_iff, reachClaimFormula_def, Formula.kripkeSatisfies_imp]
      at hsat
    have hprem : (chagrovFrame M c₀).Satisfies V w
        (cfgFormula α c₀.state.1 (phiA c₀.reg₁) (phiB c₀.reg₂)) := by
      rw [TenseGeneralFrame.satisfies_iff, cfgFormula_def, Formula.kripkeSatisfies_and,
        Formula.kripkeSatisfies_neg]
      exact ⟨fun h ↦ hw (TenseGeneralFrame.satisfies_iff.mpr h),
        TenseGeneralFrame.satisfies_iff.mp (sat_deltaIter5_sigma_initial M c₀ V w)⟩
    exact not_sat_cfgFormula_of_not_reachable hnot' α V w
      (TenseGeneralFrame.satisfies_iff.mpr (hsat (TenseGeneralFrame.satisfies_iff.mp hprem)))

/-- Lemma `lem:tkl-notin-T-implies-FMsnm-validates-Ltkl` (3) (`main.tex`, Section 3):
if the single-source reachability problem of `(M, c₀)` is undecidable, $c_0 \not\rightsquigarrow c$,
and $\mathfrak{F}(\mathcal{M}, c_0) \not\models \alpha$, then $L(c)$ is undecidable. -/
theorem lem_tkl_notin_T_implies_FMsnm_validates_Ltkl_3 {t₀ : ℕ} {α : Formula (Fin 2) ℕ}
    {M : Machine (Fin t₀)} {c₀ c : Config (Fin t₀)}
    (hundec : ¬ ComputablePred (fun c' : Config (Fin t₀) ↦ M.Reachable c₀ c'))
    (hnot : ¬ M.Reachable c₀ c) (hnval : ¬ (chagrovFrame M c₀).ValidOnFrame α) :
    ¬ IsDecidableLogic (reductionLogic α M c₀ c) := by
  rw [isDecidableLogic_def]
  intro hdec
  apply hundec
  exact ComputablePred.computable_of_manyOneReducible
    ⟨fun c' ↦ reachClaimFormula α c₀ c', (primrec_reachClaimFormula α c₀).to_comp,
      reachClaim_mem_reductionLogic_iff hnot hnval⟩
    hdec

private lemma axInstr_mem_logicAdd_alpha {t₀ : ℕ} (α : Formula (Fin 2) ℕ) (t : ℕ)
    (I : Instruction (Fin t₀)) :
    axInstr α t I ∈ logicAdd (logicK4t : Set (Formula (Fin 2) ℕ)) α := by
  let L := logicAdd (logicK4t : Set (Formula (Fin 2) ℕ)) α
  have hL : IsNormalLogic L := isNormalLogic_logicAdd _ _
  have hα : α ∈ L := subset_normalLogicClosure _ (Set.mem_insert _ _)
  cases I with
  | incLeft t' =>
    exact hL.mp hα (hL.taut _ fun _ ↦ by
      simp only [axInstr_incLeft, cfgFormula_def, Formula.propEval_imp, Formula.propEval_and,
        Formula.propEval_neg]; tauto)
  | incRight t' =>
    exact hL.mp hα (hL.taut _ fun _ ↦ by
      simp only [axInstr_incRight, cfgFormula_def, Formula.propEval_imp, Formula.propEval_and,
        Formula.propEval_neg]; tauto)
  | decLeft p z =>
    exact hL.mp hα (hL.taut _ fun _ ↦ by
      simp only [axInstr_decLeft, cfgFormula_def, Formula.propEval_imp, Formula.propEval_and,
        Formula.propEval_neg]; tauto)
  | decRight p z =>
    exact hL.mp hα (hL.taut _ fun _ ↦ by
      simp only [axInstr_decRight, cfgFormula_def, Formula.propEval_imp, Formula.propEval_and,
        Formula.propEval_neg]; tauto)

private lemma conjList_mem_logic {I P : Type*} {L : Set (Formula I P)} (hL : IsNormalLogic L) :
    ∀ {l : List (Formula I P)}, (∀ φ ∈ l, φ ∈ L) → Formula.conjList l ∈ L
  | [], _ => hL.taut _ fun _ ↦ by simp
  | φ :: tl, hl =>
    hL.mem_and_intro (hl φ List.mem_cons_self)
      (conjList_mem_logic hL fun ψ hψ ↦ hl ψ (List.mem_cons_of_mem _ hψ))

/-- Lemma `Lem:reduction-K4t` (`main.tex`, Section 3): if $c_0 \rightsquigarrow c$ in $\mathcal{M}$,
then $L(c) = \mathbf{K4}_t \oplus \alpha$. -/
theorem lem_reduction_K4t {t₀ : ℕ} (α : Formula (Fin 2) ℕ) (M : Machine (Fin t₀))
    {c₀ c : Config (Fin t₀)} (hreach : M.Reachable c₀ c) :
    reductionLogic α M c₀ c = logicAdd (logicK4t : Set (Formula (Fin 2) ℕ)) α := by
  let L := logicAdd (logicK4t : Set (Formula (Fin 2) ℕ)) α
  have hL : IsNormalLogic L := isNormalLogic_logicAdd _ _
  have hα : α ∈ L := subset_normalLogicClosure _ (Set.mem_insert _ _)
  have hL_axM : axM α M ∈ L := by
    rw [axM_def]
    refine conjList_mem_logic hL fun φ hφ ↦ ?_
    rw [List.mem_filterMap] at hφ
    rcases hφ with ⟨t, _, hmap⟩
    cases ht : M.trans t with
    | none => simp [ht] at hmap
    | some I =>
      simp only [ht, Option.map_some, Option.some.injEq] at hmap
      subst hmap
      exact axInstr_mem_logicAdd_alpha α t.1 I
  have hred_in_L : reductionAxiom α M c₀ c ∈ L := by
    rw [reductionAxiom_def]
    refine hL.mem_and_intro hL_axM (hL.mem_and_intro ?_ ?_)
    · exact hL.mp hα (hL.taut _ fun _ ↦ by
        simp only [Formula.propEval_imp]; tauto)
    · rw [incompGuardFormula_def]
      exact hL.mp hα (hL.taut _ fun _ ↦ by
        simp only [Formula.propEval_imp, Formula.propEval_neg]; tauto)
  refine Set.Subset.antisymm ?_ ?_
  · refine normalLogicClosure_minimal (Set.insert_subset hred_in_L
      fun _ h ↦ subset_normalLogicClosure _ (Set.mem_insert_of_mem _ h)) hL
  · let Lc := reductionLogic α M c₀ c
    have hLc : IsNormalLogic Lc := isNormalLogic_logicAdd _ _
    have hred_Lc : reductionAxiom α M c₀ c ∈ Lc := subset_normalLogicClosure _ (Set.mem_insert _ _)
    rw [reductionAxiom_def] at hred_Lc
    have haxM_Lc : axM α M ∈ Lc := hLc.mem_and_left hred_Lc
    have himp_Lc : (reachClaimFormula α c₀ c).imp α ∈ Lc :=
      hLc.mem_and_left (hLc.mem_and_right hred_Lc)
    have hsub_axM : logicAdd (logicK4t : Set (Formula (Fin 2) ℕ)) (axM α M) ⊆ Lc :=
      normalLogicClosure_minimal (Set.insert_subset haxM_Lc
        fun _ h ↦ subset_normalLogicClosure _ (Set.mem_insert_of_mem _ h)) hLc
    have hclaim_Lc : reachClaimFormula α c₀ c ∈ Lc := hsub_axM (lem_AxM_works α M hreach)
    have hα_Lc : α ∈ Lc := hLc.mp hclaim_Lc himp_Lc
    exact normalLogicClosure_minimal
      (Set.insert_subset hα_Lc fun _ h ↦ subset_normalLogicClosure _ (Set.mem_insert_of_mem _ h))
      hLc

end ReductionLemmas

end Papers.arxiv_2606_31863
