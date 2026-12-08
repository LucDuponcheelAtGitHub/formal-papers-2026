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

public import Papers.arxiv_2606_31863.Prerequisites.Logic.NeighborhoodModal.Tense
public import Mathlib.Computability.Primrec.List
public import Mathlib.Computability.Reduce

import Mathlib.Basic.Finite.Sigma
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Finite.List
import Mathlib.Logic.Embedding.Set

/-!
# Tabular, Locally Tabular, and Finite-Extension Normal Tense Logics

Class logics and frame classes for tense Kripke frames (`tenseClassLogic`, `tenseFr`, `tenseFin`),
metatheoretic properties (`IsConsistentLogic`, `IsKripkeComplete`, `HasFMP`, `IsTabular`,
`IsCanonical`, `IsFirstOrderDefinable`, `IsLocallyTabular`, `IsDecidableLogic`,
`IsDecidableProperty`) and their implication hierarchy, decidability of tabular tense logics,
finite-extension undecidability reduction, classification of `pointTenseFrame`, the finite model
property and Kripke completeness of locally tabular normal extensions of $\mathbf{K}_t$, finite
axiomatizability of tabular tense logics, and preservation of tabularity under consistent normal
extensions.

## Main declarations

- `MultiModal.tenseClassLogic`, `MultiModal.tenseFr`, `MultiModal.tenseFin`,
  `MultiModal.isNormalLogic_tenseClassLogic`: tense frame classes and class logics.
- `MultiModal.IsConsistentLogic`, `MultiModal.IsKripkeComplete`, `MultiModal.HasFMP`,
  `MultiModal.IsTabular`, `MultiModal.IsCanonical`, `MultiModal.IsFirstOrderDefinable`,
  `MultiModal.IsLocallyTabular`, `MultiModal.IsDecidableLogic`, `MultiModal.IsDecidableProperty`:
  metatheoretic properties of tense and modal logics.
- `MultiModal.IsCanonical.isKripkeComplete`, `MultiModal.IsFirstOrderDefinable.isKripkeComplete`,
  `MultiModal.HasFMP.isKripkeComplete`, `MultiModal.IsTabular.hasFMP`,
  `MultiModal.IsTabular.isKripkeComplete`, `MultiModal.IsTabular.isLocallyTabular`,
  `MultiModal.IsTabular.isDecidableLogic`,
  `MultiModal.not_isDecidableProperty_of_finite_extension`:
  structural implications, decidability of tabular logics, and finite-extension reductions.
- `MultiModal.pointTenseFrame`, `MultiModal.pointTenseFrame_logic_eq_logicAdd`,
  `MultiModal.pointTenseFrame_logic_eq_logicKt`, `MultiModal.pointTenseFrame_logic_eq`,
  `MultiModal.isConsistentLogic_pointTenseFrame`, `MultiModal.isTabular_pointTenseFrame`,
  `MultiModal.hasFMP_pointTenseFrame`, `MultiModal.isKripkeComplete_pointTenseFrame`,
  `MultiModal.isLocallyTabular_pointTenseFrame`, `MultiModal.isDecidableLogic_pointTenseFrame`,
  `MultiModal.isCanonical_pointTenseFrame`, `MultiModal.isFirstOrderDefinable_pointTenseFrame`:
  complete characterization of the 1-point irreflexive tense frame.
- `MultiModal.IsLocallyTabular.hasFMP`, `MultiModal.IsLocallyTabular.isKripkeComplete`:
  every locally tabular normal extension of $\mathbf{K}_t$ has the finite model property and is
  Kripke complete.
- `MultiModal.exists_eq_logicAdd_of_isTabular_base`, `MultiModal.exists_eq_logicAdd_of_isTabular`,
  `MultiModal.IsConsistentLogic.isTabular_of_isTabular_subset`:
  finite axiomatizability of tabular normal extensions of $\mathbf{K}_t$ (and $\mathbf{K4}_t$)
  and tabularity of all consistent normal extensions of a tabular tense logic.
-/

public section
universe u v w
namespace MultiModal

private lemma fin2_cases {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) (i : Fin 2) : P i := by
  rcases i with ⟨_ | _ | n, hn⟩; exacts [h0, h1, by omega]

section TensePropertiesAndImplications
/-! ### Tense Logic Properties, Semantic/Computational Implications, and Finite Extensions -/
section PropertyDefs
open TenseKripkeFrame in section
variable {P : Type v}
/-- Tense logic $\mathrm{Log}(\mathcal{C})$ of a class $\mathcal{C}$ of tense Kripke frames. -/
def tenseClassLogic (C : Set (TenseKripkeFrame.{w})) : Set (Formula (Fin 2) P) :=
  {φ : Formula (Fin 2) P | ∀ F ∈ C, F.ValidOnFrame φ}
lemma tenseClassLogic_def (C : Set (TenseKripkeFrame.{w})) :
    (tenseClassLogic C : Set (Formula (Fin 2) P)) =
      {φ : Formula (Fin 2) P | ∀ F ∈ C, F.ValidOnFrame φ} := by unfold tenseClassLogic; rfl
@[simp, grind =] theorem mem_tenseClassLogic_iff {C : Set (TenseKripkeFrame.{w})}
    {φ : Formula (Fin 2) P} :
    φ ∈ (tenseClassLogic C : Set (Formula (Fin 2) P)) ↔ ∀ F ∈ C, F.ValidOnFrame φ := by
  rw [tenseClassLogic_def, Set.mem_ofPred_eq]
/-- The tense logic of any class of tense Kripke frames is a normal tense logic. -/
theorem isNormalLogic_tenseClassLogic (C : Set (TenseKripkeFrame.{w})) :
    IsNormalLogic (tenseClassLogic C : Set (Formula (Fin 2) P)) where
  taut _ h := mem_tenseClassLogic_iff.mpr fun F _ ↦
    mem_logic_iff.mp (F.isNormalLogic_logic.taut _ h)
  k_axiom i φ ψ := mem_tenseClassLogic_iff.mpr fun F _ ↦
    mem_logic_iff.mp <| F.isNormalLogic_logic.k_axiom i φ ψ
  mp hφ hi := mem_tenseClassLogic_iff.mpr fun F hF ↦ mem_logic_iff.mp <| F.isNormalLogic_logic.mp
    (mem_logic_iff.mpr (mem_tenseClassLogic_iff.mp hφ F hF))
    (mem_logic_iff.mpr (mem_tenseClassLogic_iff.mp hi F hF))
  nec i _ hφ := mem_tenseClassLogic_iff.mpr fun F hF ↦ mem_logic_iff.mp <|
    F.isNormalLogic_logic.nec i (mem_logic_iff.mpr (mem_tenseClassLogic_iff.mp hφ F hF))
  subst_closed hφ σ := mem_tenseClassLogic_iff.mpr fun F hF ↦ mem_logic_iff.mp <|
    F.isNormalLogic_logic.subst_closed (mem_logic_iff.mpr (mem_tenseClassLogic_iff.mp hφ F hF)) σ
/-- Class of tense Kripke frames validating `L`. -/
def tenseFr (L : Set (Formula (Fin 2) P)) : Set (TenseKripkeFrame.{w}) :=
  {F : TenseKripkeFrame.{w} | L ⊆ F.logic}
lemma tenseFr_def (L : Set (Formula (Fin 2) P)) : (tenseFr L : Set (TenseKripkeFrame.{w})) =
    {F : TenseKripkeFrame.{w} | L ⊆ F.logic} := by unfold tenseFr; rfl
@[simp, grind =] theorem mem_tenseFr_iff {L : Set (Formula (Fin 2) P)}
    {F : TenseKripkeFrame.{w}} : F ∈ (tenseFr L : Set (TenseKripkeFrame.{w})) ↔ L ⊆ F.logic := by
  rw [tenseFr_def, Set.mem_ofPred_eq]
/-- Class of finite `Type 0` tense Kripke frames validating `L`. -/
def tenseFin (L : Set (Formula (Fin 2) P)) : Set (TenseKripkeFrame.{0}) :=
  {F : TenseKripkeFrame.{0} | Finite F.World ∧ L ⊆ F.logic}
lemma tenseFin_def (L : Set (Formula (Fin 2) P)) : (tenseFin L : Set (TenseKripkeFrame.{0})) =
    {F : TenseKripkeFrame.{0} | Finite F.World ∧ L ⊆ F.logic} := by unfold tenseFin; rfl
@[simp, grind =] theorem mem_tenseFin_iff {L : Set (Formula (Fin 2) P)}
    {F : TenseKripkeFrame.{0}} : F ∈ (tenseFin L : Set (TenseKripkeFrame.{0})) ↔
      Finite F.World ∧ L ⊆ F.logic := by rw [tenseFin_def, Set.mem_ofPred_eq]
/-- Consistency of a logic `L`: `Formula.bot ∉ L`. -/
def IsConsistentLogic {I P : Type*} (L : Set (Formula I P)) : Prop := Formula.bot ∉ L
lemma isConsistentLogic_def {I P : Type*} (L : Set (Formula I P)) :
    IsConsistentLogic L = (Formula.bot ∉ L) := by unfold IsConsistentLogic; rfl
/-- Kripke completeness of a tense logic `L`: `L = tenseClassLogic (tenseFr.{v, w} L)`. -/
def IsKripkeComplete (L : Set (Formula (Fin 2) P)) : Prop :=
  (tenseClassLogic (tenseFr.{v, w} L) : Set (Formula (Fin 2) P)) = L
lemma isKripkeComplete_def (L : Set (Formula (Fin 2) P)) : IsKripkeComplete.{v, w} L =
    ((tenseClassLogic (tenseFr.{v, w} L) : Set (Formula (Fin 2) P)) = L) := by
  unfold IsKripkeComplete; rfl
/-- Finite model property (FMP) of a tense logic `L`: `L = tenseClassLogic (tenseFin L)`. -/
def HasFMP (L : Set (Formula (Fin 2) P)) : Prop :=
  (tenseClassLogic (tenseFin L) : Set (Formula (Fin 2) P)) = L
lemma hasFMP_def (L : Set (Formula (Fin 2) P)) : HasFMP L =
    ((tenseClassLogic (tenseFin L) : Set (Formula (Fin 2) P)) = L) := by unfold HasFMP; rfl
/-- Tabularity of a tense logic `L`: `L = F.logic` for some finite tense Kripke frame `F`. -/
def IsTabular (L : Set (Formula (Fin 2) P)) : Prop :=
  ∃ F : TenseKripkeFrame.{0}, Finite F.World ∧ (F.logic : Set (Formula (Fin 2) P)) = L
lemma isTabular_def (L : Set (Formula (Fin 2) P)) : IsTabular L =
    (∃ F : TenseKripkeFrame.{0}, Finite F.World ∧ (F.logic : Set (Formula (Fin 2) P)) = L) := by
  unfold IsTabular; rfl
/-- Canonicity of a tense logic `L`: when consistent, `canonicalTenseFrame L hcon ∈ tenseFr L`. -/
def IsCanonical (L : Set (Formula (Fin 2) P)) : Prop :=
  ∀ hcon : Consistent L ∅, canonicalTenseFrame L hcon ∈ (tenseFr L : Set (TenseKripkeFrame.{v}))
lemma isCanonical_def (L : Set (Formula (Fin 2) P)) : IsCanonical L = (∀ hcon : Consistent L ∅,
    canonicalTenseFrame L hcon ∈ (tenseFr L : Set (TenseKripkeFrame.{v}))) := by
  unfold IsCanonical; rfl
/-- Elementary completeness (first-order definability) of `L`: there is a
`FirstOrder.Language.graph` theory `T` whose model class equals `tenseFr L` and whose tense class
logic equals `L` (in particular, `L` is Kripke complete with respect to this elementary class). -/
def IsFirstOrderDefinable (L : Set (Formula (Fin 2) P)) : Prop :=
  ∃ T : FirstOrder.Language.graph.Theory,
    (tenseFr.{v, w} L = {F : TenseKripkeFrame.{w} | F.SatisfiesTheory T}) ∧
      (tenseClassLogic {F : TenseKripkeFrame.{w} | F.SatisfiesTheory T} :
        Set (Formula (Fin 2) P)) = L
lemma isFirstOrderDefinable_def (L : Set (Formula (Fin 2) P)) : IsFirstOrderDefinable.{v, w} L =
    (∃ T : FirstOrder.Language.graph.Theory,
      (tenseFr.{v, w} L = {F : TenseKripkeFrame.{w} | F.SatisfiesTheory T}) ∧
        (tenseClassLogic {F : TenseKripkeFrame.{w} | F.SatisfiesTheory T} :
          Set (Formula (Fin 2) P)) = L) := by unfold IsFirstOrderDefinable; rfl
/-- Local tabularity of `L`: every `n`-variable fragment has finitely many `L`-equivalence
classes. -/
def IsLocallyTabular (L : Set (Formula (Fin 2) P)) : Prop :=
  ∀ (n : ℕ) (ι : Fin n → P), ∃ S : Finset (Formula (Fin 2) (Fin n)),
    ∀ φ : Formula (Fin 2) (Fin n), ∃ ψ ∈ S, (φ.mapVar ι).iff (ψ.mapVar ι) ∈ L
lemma isLocallyTabular_def (L : Set (Formula (Fin 2) P)) : IsLocallyTabular L =
    (∀ (n : ℕ) (ι : Fin n → P), ∃ S : Finset (Formula (Fin 2) (Fin n)),
      ∀ φ : Formula (Fin 2) (Fin n), ∃ ψ ∈ S, (φ.mapVar ι).iff (ψ.mapVar ι) ∈ L) := by
  unfold IsLocallyTabular; rfl
/-- Decidability of a modal/tense logic `L`: membership `· ∈ L` is a computable predicate. -/
def IsDecidableLogic {I P : Type*} [Primcodable I] [Primcodable P] (L : Set (Formula I P)) :
    Prop := ComputablePred (· ∈ L)
lemma isDecidableLogic_def {I P : Type*} [Primcodable I] [Primcodable P]
    (L : Set (Formula I P)) : IsDecidableLogic L = ComputablePred (· ∈ L) := by
  unfold IsDecidableLogic; rfl
/-- Decidability of a property `P_prop` of normal extensions over `L₀`. -/
def IsDecidableProperty {I P : Type*} [Primcodable I] [Primcodable P] (L₀ : Set (Formula I P))
    (P_prop : Set (Set (Formula I P))) : Prop :=
  ComputablePred (fun φ : Formula I P ↦ logicAdd L₀ φ ∈ P_prop)
lemma isDecidableProperty_def {I P : Type*} [Primcodable I] [Primcodable P]
    (L₀ : Set (Formula I P)) (P_prop : Set (Set (Formula I P))) : IsDecidableProperty L₀ P_prop =
    ComputablePred (fun φ : Formula I P ↦ logicAdd L₀ φ ∈ P_prop) := by
  unfold IsDecidableProperty; rfl
private theorem subset_tenseClassLogic_tenseFr (L : Set (Formula (Fin 2) P)) :
    L ⊆ tenseClassLogic (tenseFr.{v, w} L) := fun _ hφ _ hF ↦
  mem_logic_iff.mp ((mem_tenseFr_iff.mp hF) hφ)
private theorem subset_tenseClassLogic_tenseFin (L : Set (Formula (Fin 2) P)) :
    L ⊆ tenseClassLogic (tenseFin L) := fun _ hφ _ hF ↦
  mem_logic_iff.mp ((mem_tenseFin_iff.mp hF).2 hφ)
private theorem isKripkeComplete_of_inconsistent {L : Set (Formula (Fin 2) P)}
    (hL : IsNormalLogic L) (hincon : ¬ IsConsistentLogic L) : IsKripkeComplete.{v, w} L := by
  have hb : Formula.bot ∈ L := Classical.byContradiction fun hn ↦
    hincon (isConsistentLogic_def L ▸ hn)
  have hu : L = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun _ ↦ hL.mp hb (hL.taut _ fun _ ↦ by simp)
  rw [isKripkeComplete_def]
  exact Set.Subset.antisymm (fun _ _ ↦ by rw [hu]; trivial) (subset_tenseClassLogic_tenseFr L)
/-- Every canonical normal extension of $\mathbf{K}_t$ is Kripke complete. -/
theorem IsCanonical.isKripkeComplete {L : Set (Formula (Fin 2) P)}
    (hL : IsNormalLogic L) (hKt : logicKt ⊆ L) (hcan : IsCanonical L) :
    IsKripkeComplete.{v, v} L := by
  rw [isCanonical_def] at hcan; by_cases hcon : Consistent L ∅
  · rw [isKripkeComplete_def]; exact Set.Subset.antisymm (fun _ hφ ↦
      canonicalTenseFrame_logic_subset hL hKt hcon (mem_logic_iff.mpr
        (mem_tenseClassLogic_iff.mp hφ _ (hcan hcon)))) (subset_tenseClassLogic_tenseFr L)
  · exact isKripkeComplete_of_inconsistent hL fun hb ↦
      hcon (hL.consistent_empty_iff_bot_notMem.mpr (isConsistentLogic_def L ▸ hb))
/-- Every elementarily complete (`IsFirstOrderDefinable`) tense logic is Kripke complete. -/
theorem IsFirstOrderDefinable.isKripkeComplete {L : Set (Formula (Fin 2) P)}
    (hfo : IsFirstOrderDefinable.{v, w} L) : IsKripkeComplete.{v, w} L := by
  rw [isFirstOrderDefinable_def] at hfo; rcases hfo with ⟨_, hFr, hLog⟩
  rw [isKripkeComplete_def, hFr, hLog]
/-- Every tense logic with the finite model property is Kripke complete (in universe `w`). -/
theorem HasFMP.isKripkeComplete {L : Set (Formula (Fin 2) P)} (hfmp : HasFMP L) :
    IsKripkeComplete.{v, w} L := by
  rw [hasFMP_def] at hfmp; rw [isKripkeComplete_def]
  refine Set.Subset.antisymm (fun φ hφ ↦ ?_) (subset_tenseClassLogic_tenseFr L)
  rw [← hfmp, mem_tenseClassLogic_iff]; intro F hF; obtain ⟨_, hFL⟩ := mem_tenseFin_iff.mp hF
  have hv := mem_tenseClassLogic_iff.mp hφ (F.ulift : TenseKripkeFrame.{w})
    (by simp only [mem_tenseFr_iff, logic_ulift]; exact hFL)
  rwa [← mem_logic_iff, logic_ulift, mem_logic_iff] at hv
/-- Every tabular tense logic has the finite model property. -/
theorem IsTabular.hasFMP {L : Set (Formula (Fin 2) P)} (htab : IsTabular L) : HasFMP L := by
  rw [isTabular_def] at htab; rw [hasFMP_def]; rcases htab with ⟨F, hfin, hlog⟩
  exact Set.Subset.antisymm (fun _ hφ ↦ hlog ▸ mem_logic_iff.mpr
      (mem_tenseClassLogic_iff.mp hφ F (mem_tenseFin_iff.mpr ⟨hfin, hlog.symm.le⟩)))
    (subset_tenseClassLogic_tenseFin L)
/-- Every tabular tense logic is Kripke complete. -/
theorem IsTabular.isKripkeComplete {L : Set (Formula (Fin 2) P)} (htab : IsTabular L) :
    IsKripkeComplete.{v, w} L := htab.hasFMP.isKripkeComplete
/-- Every tabular tense logic is locally tabular. -/
theorem IsTabular.isLocallyTabular {L : Set (Formula (Fin 2) P)} (htab : IsTabular L) :
    IsLocallyTabular L := by
  classical
  rw [isTabular_def] at htab; rw [isLocallyTabular_def]; rcases htab with ⟨F, _, hlog⟩
  have : Fintype F.World := Fintype.ofFinite F.World; intro n ι
  let sig (φ : Formula (Fin 2) (Fin n)) (V : Fin n → Set F.World) : Set F.World :=
    φ.kripkeTruthSet (tenseRel F.rel) V
  let eqv : Setoid (Formula (Fin 2) (Fin n)) :=
    { r := fun φ ψ ↦ sig φ = sig ψ, iseqv := ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩ }
  have : Finite (Quotient eqv) := Finite.of_injective (Quotient.lift sig fun _ _ h ↦ h)
    fun a b h ↦ Quotient.inductionOn₂ a b (fun _ _ hab ↦ Quotient.sound hab) h
  have : Fintype (Quotient eqv) := Fintype.ofFinite _
  refine ⟨Finset.univ.image Quotient.out, fun φ ↦
    ⟨(Quotient.mk eqv φ).out, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩⟩
  rw [← hlog, mem_logic_iff, validOnFrame_def]; intro V w
  simp only [Formula.kripkeSatisfies_iff, Formula.kripkeSatisfies_mapVar]
  exact (Set.ext_iff.mp (congrArg (· (fun i ↦ V (ι i))) (Quotient.mk_out (s := eqv) φ)) w).symm
end
end PropertyDefs

section DecidableFiniteFrame
private noncomputable def valLookup {N : ℕ} {P : Type*} [DecidableEq P]
    (val : List (P × (Fin N → Bool))) (p : P) : Fin N → Bool :=
  Option.casesOn (val.lookup p) (fun _ ↦ false) id
private noncomputable def evalFin {N : ℕ} {P : Type*} [DecidableEq P]
    (relF : Fin N → Fin N → Bool) (val : List (P × (Fin N → Bool))) :
    Formula (Fin 2) P → Fin N → Bool
  | .bot => fun _ ↦ false | .var p => valLookup val p
  | .neg φ => fun w ↦ !(evalFin relF val φ w)
  | .and φ ψ => fun w ↦ evalFin relF val φ w && evalFin relF val ψ w
  | .box i φ => fun w ↦ (List.finRange N).all fun v ↦
      !(if i = 0 then relF w v else relF v w) || evalFin relF val φ v
private lemma evalFin_iff {N : ℕ} {P : Type*} [DecidableEq P] {F : TenseKripkeFrame.{0}}
    (e : F.World ≃ Fin N) (relF : Fin N → Fin N → Bool)
    (hR : ∀ w v : Fin N, (e.symm w, e.symm v) ∈ F.rel ↔ relF w v = true)
    (val : List (P × (Fin N → Bool))) (φ : Formula (Fin 2) P) (w : Fin N) :
    evalFin relF val φ w = true ↔ φ.KripkeSatisfies (tenseRel F.rel)
      (fun p ↦ {x | valLookup val p (e x) = true}) (e.symm w) := by
  induction φ generalizing w with
  | bot => simp [evalFin] | var _ => simp [evalFin]
  | neg _ ih => simp only [evalFin, Bool.not_eq_true', Formula.kripkeSatisfies_neg, ← ih w]
                cases evalFin relF val _ w <;> simp
  | and _ _ ih₁ ih₂ => simp [evalFin, ih₁, ih₂]
  | box i ψ ih =>
    have hstep (r : Fin N → Bool)
        (hri : ∀ v, (e.symm w, e.symm v) ∈ tenseRel F.rel i ↔ r v = true) :
        ((List.finRange N).all fun v ↦ !(r v) || evalFin relF val ψ v) = true ↔ ∀ v : F.World,
          (e.symm w, v) ∈ tenseRel F.rel i → ψ.KripkeSatisfies (tenseRel F.rel)
            (fun p ↦ {x | valLookup val p (e x) = true}) v := by
      simp only [List.all_eq_true, List.mem_finRange, Bool.or_eq_true, Bool.not_eq_true',
        true_implies]
      refine ⟨fun h v hv ↦ e.symm_apply_apply v ▸ (ih (e v)).mp ((h (e v)).resolve_left (by
          have h0 := (hri (e v)).mp (by simpa using hv); simp [h0])),
        fun h v ↦ if hv : r v = true then Or.inr ((ih v).mpr (h _ ((hri v).mpr hv)))
          else Or.inl (Bool.eq_false_iff.mpr hv)⟩
    induction i using fin2_cases
    · simp only [evalFin, ↓reduceIte]; exact hstep (relF w) fun v ↦ by simpa using hR w v
    · simp only [evalFin, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
      exact hstep (relF · w) fun v ↦ by simpa [SetRel.mem_inv] using hR v w
private def varsList {P : Type*} : Formula (Fin 2) P → List P
  | .bot => [] | .var p => [p] | .neg φ => varsList φ
  | .and φ ψ => varsList φ ++ varsList ψ | .box _ φ => varsList φ
private lemma mem_varsList {P : Type*} [DecidableEq P] {φ : Formula (Fin 2) P} {p : P}
    (hp : p ∈ φ.varsOf) : p ∈ varsList φ := by
  induction φ with
  | bot => simp at hp | var _ => simpa [varsList] using hp
  | neg _ ih | box _ _ ih => exact ih (by simpa using hp)
  | and _ _ ih₁ ih₂ =>
    rcases Finset.mem_union.mp (by simpa using hp) with h | h
    exacts [List.mem_append_left _ (ih₁ h), List.mem_append_right _ (ih₂ h)]
private noncomputable def allAssign {P : Type*} (N : ℕ) :
    List P → List (List (P × (Fin N → Bool)))
  | [] => [[]] | p :: ps => (allAssign N ps).flatMap fun rest ↦
      (Finset.univ : Finset (Fin N → Bool)).toList.map fun g ↦ (p, g) :: rest
private lemma mem_allAssign {P : Type*} [DecidableEq P] {N : ℕ} (ps : List P)
    (f : P → Fin N → Bool) : ∃ val ∈ allAssign N ps, ∀ p ∈ ps, valLookup val p = f p := by
  induction ps with
  | nil => exact ⟨[], List.mem_singleton.mpr rfl, fun _ h ↦ by cases h⟩
  | cons a tl ih =>
    obtain ⟨rest, hrest, hlk⟩ := ih
    refine ⟨(a, f a) :: rest, List.mem_flatMap.mpr ⟨rest, hrest, List.mem_map.mpr
      ⟨f a, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩⟩, fun p hp ↦ ?_⟩
    simp only [valLookup, List.lookup_cons]; by_cases hpa : p = a; · subst hpa; simp
    · simp only [beq_false_of_ne hpa]; exact hlk p ((List.mem_cons.mp hp).resolve_left hpa)
private def formulaRecAux {α σ : Type*} (step : α × List (Option σ) → Option σ)
    (x : α) (m : ℕ) : Option σ :=
  step (x, (List.range m).attach.map fun k ↦ formulaRecAux step x k.1)
termination_by m
decreasing_by exact List.mem_range.mp k.2

private lemma primrec₂_formulaRec {I P α σ : Type*} [Primcodable I] [Primcodable P]
    [Primcodable α] [Primcodable σ]
    (F : α → Formula I P → σ) (z : α → σ) (v : α → P → σ) (n : α → σ → σ)
    (a : α → σ → σ → σ) (b : α → I → σ → σ) (hz : ∀ x, F x .bot = z x)
    (hv : ∀ x p, F x (.var p) = v x p) (hn : ∀ x φ, F x φ.neg = n x (F x φ))
    (ha : ∀ x φ ψ, F x (φ.and ψ) = a x (F x φ) (F x ψ))
    (hb : ∀ x i φ, F x (.box i φ) = b x i (F x φ)) (pz : Primrec z) (pv : Primrec₂ v)
    (pn : Primrec₂ n) (pa : Primrec fun p : α × σ × σ ↦ a p.1 p.2.1 p.2.2)
    (pb : Primrec fun p : α × I × σ ↦ b p.1 p.2.1 p.2.2) : Primrec₂ F := by
  let stepFn : α × List (Option σ) → Option σ := fun p ↦
    let len := p.2.length; let q := len / 5; let r := len % 5
    if len = 0 then some (z p.1) else if r = 1 then (Encodable.decode (α := P) q).map (v p.1)
    else if r = 2 then (p.2.getD q none).map (n p.1) else if r = 3 then
      (p.2.getD q.unpair.1 none).bind fun y ↦ (p.2.getD q.unpair.2 none).map (a p.1 y)
    else if r = 4 then (Encodable.decode (α := I) q.unpair.1).bind fun i ↦
      (p.2.getD q.unpair.2 none).map (b p.1 i) else none
  have hstepFn : Primrec stepFn := by
    have hl : Primrec fun p : α × List (Option σ) ↦ p.2.length := Primrec.list_length.comp .snd
    have hq := Primrec.nat_div.comp hl (.const 5); have hr := Primrec.nat_mod.comp hl (.const 5)
    have hq1 := Primrec.fst.comp (Primrec.unpair.comp hq)
    have hg := (Primrec.list_getD (none : Option σ)).comp .snd hq
    have hg1 := (Primrec.list_getD (none : Option σ)).comp .snd hq1
    have hg2 := (Primrec.list_getD (none : Option σ)).comp .snd
      (Primrec.snd.comp (Primrec.unpair.comp hq))
    have hpa : Primrec₂ fun (p : (α × List (Option σ)) × σ) (u : σ) ↦ a p.1.1 p.2 u :=
      Primrec.to₂ <| pa.comp <| Primrec.pair (Primrec.fst.comp (Primrec.fst.comp .fst))
        (Primrec.pair (Primrec.snd.comp .fst) .snd)
    have hpb : Primrec₂ fun (p : (α × List (Option σ)) × I) (u : σ) ↦ b p.1.1 p.2 u :=
      Primrec.to₂ <| pb.comp <| Primrec.pair (Primrec.fst.comp (Primrec.fst.comp .fst))
        (Primrec.pair (Primrec.snd.comp .fst) .snd)
    exact (Primrec.ite (Primrec.eq.comp hl (.const 0)) (Primrec.option_some.comp (pz.comp .fst))
      <| Primrec.ite (Primrec.eq.comp hr (.const 1)) (Primrec.option_map (Primrec.decode.comp hq)
        (pv.comp (Primrec.fst.comp .fst) .snd).to₂)
      <| Primrec.ite (Primrec.eq.comp hr (.const 2)) (Primrec.option_map hg
        (pn.comp (Primrec.fst.comp .fst) .snd).to₂)
      <| Primrec.ite (Primrec.eq.comp hr (.const 3)) (Primrec.option_bind hg1 <| Primrec.to₂ <|
        Primrec.option_map (hg2.comp .fst) hpa)
      <| Primrec.ite (Primrec.eq.comp hr (.const 4))
        (Primrec.option_bind (Primrec.decode.comp hq1) <| Primrec.to₂ <|
          Primrec.option_map (hg2.comp .fst) hpb)
        (.const (none : Option σ))).of_eq fun _ ↦ rfl
  let h := formulaRecAux stepFn
  have hh_eq : ∀ x m, h x m = stepFn (x, (List.range m).map (h x)) := fun x m ↦ by
    dsimp only [h]; conv_lhs => unfold formulaRecAux
    congr 2; exact List.ext_getElem (by simp) fun i _ _ ↦ by simp
  have hh_prim : Primrec₂ h :=
    Primrec.nat_strong_rec h (Primrec.to₂ (Primrec.option_some_iff.mpr hstepFn))
      fun x m ↦ congrArg some (hh_eq x m).symm
  have hmain : Primrec fun p : α × Formula I P ↦ some (F p.1 p.2) := by
    refine (hh_prim.comp .fst (Primrec.encode.comp .snd)).of_eq fun ⟨x, φ⟩ ↦ ?_
    induction φ with
    | bot => rw [Formula.encode_bot, hh_eq]; simp [stepFn, hz]
    | var p =>
      rw [Formula.encode_var, hh_eq]
      have hdiv : (5 * Encodable.encode p + 1) / 5 = Encodable.encode p := by omega
      have hmod : (5 * Encodable.encode p + 1) % 5 = 1 := by omega
      simp [stepFn, hdiv, hmod, hv]
    | neg ψ ih =>
      rw [Formula.encode_neg, hh_eq]
      have hlt : Encodable.encode ψ < 5 * Encodable.encode ψ + 2 := by omega
      have hnz : 5 * Encodable.encode ψ + 2 ≠ 0 := by omega
      have hdiv : (5 * Encodable.encode ψ + 2) / 5 = Encodable.encode ψ := by omega
      have hmod : (5 * Encodable.encode ψ + 2) % 5 = 2 := by omega
      have hne1 : (2 : ℕ) ≠ 1 := by decide
      simp only [stepFn, List.length_map, List.length_range, hnz, hdiv, hmod, hne1, ↓reduceIte,
        List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt,
        Option.map_some, ih, Option.getD_some, hn]
    | and ψ₁ ψ₂ ih₁ ih₂ =>
      rw [Formula.encode_and, hh_eq]
      set p12 := Nat.pair (Encodable.encode ψ₁) (Encodable.encode ψ₂)
      have hp1 : p12.unpair.1 = Encodable.encode ψ₁ := by simp [p12]
      have hp2 : p12.unpair.2 = Encodable.encode ψ₂ := by simp [p12]
      have h1 : Encodable.encode ψ₁ ≤ p12 := by rw [← hp1]; exact Nat.unpair_left_le _
      have h2 : Encodable.encode ψ₂ ≤ p12 := by rw [← hp2]; exact Nat.unpair_right_le _
      have hlt1 : Encodable.encode ψ₁ < 5 * p12 + 3 := by omega
      have hlt2 : Encodable.encode ψ₂ < 5 * p12 + 3 := by omega
      have hnz : 5 * p12 + 3 ≠ 0 := by omega
      have hdiv : (5 * p12 + 3) / 5 = p12 := by omega
      have hmod : (5 * p12 + 3) % 5 = 3 := by omega
      have hne1 : (3 : ℕ) ≠ 1 := by decide
      have hne2 : (3 : ℕ) ≠ 2 := by decide
      simp only [stepFn, List.length_map, List.length_range, hnz, hdiv, hmod, hne1, hne2, hp1,
        hp2, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hlt1, List.getElem?_range hlt2, Option.map_some, ih₁, ih₂,
        Option.getD_some, Option.bind_some, ha]
    | box i ψ ih =>
      rw [Formula.encode_box, hh_eq]
      set piψ := Nat.pair (Encodable.encode i) (Encodable.encode ψ)
      have hp1 : piψ.unpair.1 = Encodable.encode i := by simp [piψ]
      have hp2 : piψ.unpair.2 = Encodable.encode ψ := by simp [piψ]
      have h2 : Encodable.encode ψ ≤ piψ := by rw [← hp2]; exact Nat.unpair_right_le _
      have hlt2 : Encodable.encode ψ < 5 * piψ + 4 := by omega
      have hnz : 5 * piψ + 4 ≠ 0 := by omega
      have hdiv : (5 * piψ + 4) / 5 = piψ := by omega
      have hmod : (5 * piψ + 4) % 5 = 4 := by omega
      have hne1 : (4 : ℕ) ≠ 1 := by decide
      have hne2 : (4 : ℕ) ≠ 2 := by decide
      have hne3 : (4 : ℕ) ≠ 3 := by decide
      simp only [stepFn, List.length_map, List.length_range, hnz, hdiv, hmod, hne1, hne2, hne3,
        hp1, hp2, ↓reduceIte, Encodable.encodek, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hlt2, Option.map_some, ih, Option.getD_some, Option.bind_some, hb]
  exact Primrec.to₂ (Primrec.option_some_iff.mp hmain)
/-- Every tabular tense logic over `[Primcodable P]` is decidable. -/
theorem IsTabular.isDecidableLogic {P : Type*} [Primcodable P] {L : Set (Formula (Fin 2) P)}
    (htab : IsTabular L) : IsDecidableLogic L := by
  classical
  rw [isTabular_def] at htab; rw [isDecidableLogic_def]; rcases htab with ⟨F, _, hlog⟩
  have : Fintype F.World := Fintype.ofFinite F.World
  let N := Fintype.card F.World; let e : F.World ≃ Fin N := Fintype.equivFin F.World
  let relF : Fin N → Fin N → Bool := fun w v ↦ decide ((e.symm w, e.symm v) ∈ F.rel)
  have hv : Primrec (varsList : Formula (Fin 2) P → List P) :=
    (primrec₂_formulaRec (I := Fin 2) (P := P) (α := Unit) (σ := List P)
      (fun _ φ ↦ varsList φ) (fun _ ↦ []) (fun _ p ↦ [p]) (fun _ x ↦ x) (fun _ x y ↦ x ++ y)
      (fun _ _ x ↦ x) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
      (fun _ _ _ ↦ rfl) (.const []) (Primrec.to₂ <| Primrec.list_cons.comp .snd (.const []))
      Primrec₂.right (Primrec.list_append.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd))
      (Primrec.snd.comp .snd)).comp (.const ()) .id
  have ha : Primrec (allAssign (P := P) N) := by
    let allF := (Finset.univ : Finset (Fin N → Bool)).toList
    have hm : Primrec fun y : P × List (P × (Fin N → Bool)) ↦ allF.map fun g ↦ (y.1, g) :: y.2 :=
      Primrec.list_map (.const allF) (Primrec.to₂ <| Primrec.list_cons.comp
        (Primrec.pair (Primrec.fst.comp .fst) .snd) (Primrec.snd.comp .fst))
    refine (Primrec.list_rec .id (.const [[]]) (Primrec.to₂ ((Primrec.list_flatMap
      (Primrec.snd.comp .snd) (Primrec.to₂ <| hm.comp (Primrec.pair (Primrec.fst.comp .fst)
      .snd))).comp .snd))).of_eq fun ps ↦ ?_
    induction ps with | nil => rfl | cons _ _ ih => dsimp only [allAssign]; rw [← ih]; rfl
  let fN : (Fin N → Bool) → (Fin N → Bool) := fun f w ↦ !(f w)
  let fA : (Fin N → Bool) → (Fin N → Bool) → (Fin N → Bool) := fun f g w ↦ f w && g w
  let fB : Fin 2 → (Fin N → Bool) → (Fin N → Bool) := fun i f w ↦
    (List.finRange N).all fun v ↦ !(if i = 0 then relF w v else relF v w) || f v
  have he : Primrec₂ (evalFin (P := P) relF) := primrec₂_formulaRec (evalFin relF)
    (fun _ _ ↦ false) valLookup (fun _ ↦ fN) (fun _ ↦ fA) (fun _ ↦ fB) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (.const (fun _ : Fin N ↦ false)) (Primrec.to₂ <| Primrec.option_casesOn
      (Primrec.listLookup.comp .snd .fst) (.const (fun _ : Fin N ↦ false)) Primrec₂.right)
    ((Primrec.dom_finite fN).comp .snd).to₂ ((Primrec.dom_finite (Function.uncurry fA)).comp .snd)
    ((Primrec.dom_finite (Function.uncurry fB)).comp .snd)
  let allT : (Fin N → Bool) → Bool := fun f ↦ (List.finRange N).all fun w ↦ f w
  have hp : PrimrecPred fun φ : Formula (Fin 2) P ↦
      ∀ val ∈ allAssign N (varsList φ), allT (evalFin relF val φ) = true :=
    (PrimrecRel.forall_mem_list (Primrec.eq.comp ((Primrec.dom_finite allT).comp
      (he.comp .snd .fst)) (.const true)).primrecRel.swap).comp (ha.comp hv) .id
  refine hp.computablePred.of_eq fun φ ↦ ?_
  rw [← hlog, TenseKripkeFrame.mem_logic_iff, TenseKripkeFrame.validOnFrame_iff]
  simp only [TenseKripkeFrame.satisfies_iff]
  have hR : ∀ w v : Fin N, (e.symm w, e.symm v) ∈ F.rel ↔ relF w v = true := fun w v ↦ by
    simp [relF]
  refine ⟨fun h V w ↦ ?_, fun h val _ ↦ ?_⟩
  · obtain ⟨val, hval, hm⟩ := mem_allAssign (varsList φ) fun p u ↦ decide (e.symm u ∈ V p)
    have h1 : evalFin relF val φ (e w) = true :=
      List.all_eq_true.mp (by simpa [allT] using h val hval) (e w) (List.mem_finRange _)
    have hs := (evalFin_iff e relF hR val φ (e w)).mp h1; rw [e.symm_apply_apply] at hs
    refine (Formula.kripkeSatisfies_congr_varsOf fun p hp' ↦ ?_).mp hs
    ext x; simp [hm p (mem_varsList hp')]
  · simp only [allT, List.all_eq_true, List.mem_finRange, true_implies]
    intro w; exact (evalFin_iff e relF hR val φ w).mpr (h _ (e.symm w))
end DecidableFiniteFrame

private lemma logicAdd_logicAddSet_eq_logicAdd_and {I P : Type*} {L : Set (Formula I P)}
    (Γ : List (Formula I P)) (φ : Formula I P) :
    logicAdd (logicAddSet L {ψ | ψ ∈ Γ}) φ = logicAdd L (φ.and (Formula.conjList Γ)) := by
  let L₁ := logicAdd (logicAddSet L {ψ | ψ ∈ Γ}) φ
  let L₂ := logicAdd L (φ.and (Formula.conjList Γ))
  have hL₁ := isNormalLogic_logicAdd (logicAddSet L {ψ | ψ ∈ Γ}) φ
  have hL₂ := isNormalLogic_logicAdd L (φ.and (Formula.conjList Γ))
  have hc₁ : ∀ ps : List (Formula I P), (∀ ψ ∈ ps, ψ ∈ L₁) → Formula.conjList ps ∈ L₁ := by
    intro ps; induction ps with
    | nil => exact fun _ ↦ hL₁.taut _ fun _ ↦ by simp
    | cons _ _ ih =>
      exact fun hp ↦ hL₁.mem_and_intro (hp _ List.mem_cons_self)
        (ih fun _ hψ ↦ hp _ (List.mem_cons_of_mem _ hψ))
  have h₂ : φ.and (Formula.conjList Γ) ∈ L₂ := subset_normalLogicClosure _ (Set.mem_insert _ _)
  have hΓ : ∀ ps : List (Formula I P), Formula.conjList ps ∈ L₂ → ∀ ψ ∈ ps, ψ ∈ L₂ := fun ps ↦ by
    induction ps with | nil => exact fun _ _ h ↦ by cases h | cons _ _ ih =>
      intro hp _ h; rcases List.mem_cons.mp h with rfl | ht
      exacts [hL₂.mem_and_left hp, ih (hL₂.mem_and_right hp) _ ht]
  exact Set.Subset.antisymm (normalLogicClosure_minimal (Set.insert_subset (hL₂.mem_and_left h₂)
    (normalLogicClosure_minimal (Set.union_subset (fun _ h ↦ subset_normalLogicClosure _
      (Set.mem_insert_of_mem _ h)) (hΓ Γ (hL₂.mem_and_right h₂))) hL₂)) hL₂)
    (normalLogicClosure_minimal (Set.insert_subset (hL₁.mem_and_intro (subset_normalLogicClosure _
      (Set.mem_insert _ _)) (hc₁ Γ fun _ h ↦ subset_normalLogicClosure _ (Set.mem_insert_of_mem _
      (subset_normalLogicClosure _ (Or.inr h))))) fun _ h ↦ subset_normalLogicClosure _
      (Set.mem_insert_of_mem _ (subset_normalLogicClosure _ (Or.inl h)))) hL₁)
/-- Finite-extension undecidability reduction: if `L' = logicAddSet L {ψ | ψ ∈ Γ}` for a finite
list `Γ : List (Formula I P)` and `P_prop` is undecidable over `L'`, then `P_prop` is
undecidable over `L`. -/
theorem not_isDecidableProperty_of_finite_extension {I P : Type*} [Primcodable I] [Primcodable P]
    {L : Set (Formula I P)} (Γ : List (Formula I P)) {P_prop : Set (Set (Formula I P))}
    (h : ¬ IsDecidableProperty (logicAddSet L {ψ | ψ ∈ Γ}) P_prop) :
    ¬ IsDecidableProperty L P_prop := by
  rw [isDecidableProperty_def] at h ⊢; intro hdec; apply h
  have hred : (fun φ : Formula I P ↦ logicAdd (logicAddSet L {ψ | ψ ∈ Γ}) φ ∈ P_prop) ≤₀
      (fun ψ : Formula I P ↦ logicAdd L ψ ∈ P_prop) :=
    ⟨fun φ ↦ φ.and (Formula.conjList Γ),
      (Formula.primrec₂_and.comp .id (.const (Formula.conjList Γ))).to_comp,
      fun φ ↦ by simp only [logicAdd_logicAddSet_eq_logicAdd_and]⟩
  exact ComputablePred.computable_of_manyOneReducible hred hdec
end TensePropertiesAndImplications

section PointTenseFrame
/-! ### Complete Classification of the 1-Point Irreflexive Tense Frame -/
open Formula TenseKripkeFrame in section
/-- The 1-point irreflexive tense Kripke frame `({()}, ∅)`. -/
@[expose] def pointTenseFrame : TenseKripkeFrame.{0} where
  World := Unit; nonempty := ⟨()⟩; rel := ∅
lemma pointTenseFrame_world : pointTenseFrame.World = Unit := rfl
@[simp] theorem pointTenseFrame_rel : pointTenseFrame.rel = (∅ : SetRel Unit Unit) := rfl
/-- The accessibility relation of `pointTenseFrame` is vacuously transitive. -/
instance instIsTransPointTenseFrame : pointTenseFrame.rel.IsTrans := ⟨fun _ _ _ h _ ↦ h⟩
private def pointEvalBool {P : Type*} (b : P → Bool) : Formula (Fin 2) P → Bool
  | .bot => false | .var p => b p | .neg φ => !(pointEvalBool b φ)
  | .and φ ψ => pointEvalBool b φ && pointEvalBool b ψ | .box _ _ => true
private lemma pointEvalBool_eq_true_iff {P : Type*} (b : P → Bool) (φ : Formula (Fin 2) P) :
    pointEvalBool b φ = true ↔ KripkeSatisfies (tenseRel (∅ : SetRel Unit Unit))
      (fun p ↦ { _u : Unit | b p = true }) () φ := by
  induction φ with
  | bot => simp [pointEvalBool] | var p => simp [pointEvalBool]
  | neg ψ ih => simp only [pointEvalBool, Bool.not_eq_true', kripkeSatisfies_neg, ← ih]
                cases pointEvalBool b ψ <;> simp
  | and _ _ ih₁ ih₂ => simp [pointEvalBool, ih₁, ih₂]
  | box i _ _ => induction i using fin2_cases <;> simp [pointEvalBool]
private def pointLit {P : Type*} (b : P → Bool) (p : P) : Formula (Fin 2) P :=
  if b p then var p else (var p).neg
private lemma mem_imp_iff_of_dead {P : Type*} {L : Set (Formula (Fin 2) P)}
    (hL : IsNormalLogic L) (hdead : (futBox .bot).and (pastBox .bot) ∈ L) [DecidableEq P]
    (b : P → Bool) : ∀ (φ : Formula (Fin 2) P) (ctx : List P), (∀ p ∈ φ.varsOf, p ∈ ctx) →
      (conjList (ctx.map (pointLit b))).imp
        (φ.iff (if pointEvalBool b φ then .top else .bot)) ∈ L := by
  intro φ; induction φ with
  | bot => intro _ _; simpa [pointEvalBool] using hL.taut _ fun _ ↦ by simp
  | var p =>
    intro ctx hp; have hm : p ∈ ctx := hp p (by simp)
    have hc : (conjList (ctx.map (pointLit b))).imp (pointLit b p) ∈ L := by
      clear hp; induction ctx with | nil => cases hm | cons _ _ ih =>
        rcases List.mem_cons.mp hm with rfl | ht
        · exact hL.taut _ fun _ ↦ by
            simp only [List.map_cons, conjList_cons, propEval_imp, propEval_and]; exact And.left
        · exact hL.mem_imp_trans (hL.taut _ fun _ ↦ by
            simp only [List.map_cons, conjList_cons, propEval_imp, propEval_and]
            exact And.right) (ih ht)
    exact hL.mem_imp_trans hc (hL.taut _ fun _ ↦ by
      cases hb : b p <;> simp [pointLit, pointEvalBool, hb])
  | neg ψ ih =>
    intro ctx hs
    exact hL.mem_imp_trans (ih ctx (by simpa using hs)) (hL.taut _ fun _ ↦ by
      cases hb : pointEvalBool b ψ <;> simp [pointEvalBool, hb])
  | and _ _ ih₁ ih₂ =>
    intro ctx hs; exact hL.mem_imp_trans (hL.mem_imp_and (ih₁ ctx fun p hp ↦
      hs p (by simp [hp])) (ih₂ ctx fun p hp ↦ hs p (by simp [hp])))
      (hL.taut _ fun _ ↦ by cases hb1 : pointEvalBool b _ <;> cases hb2 : pointEvalBool b _ <;>
        simp [pointEvalBool, hb1, hb2] <;> tauto)
  | box i ψ _ =>
    intro _ _; have hbot : (bot.imp ψ : Formula (Fin 2) P) ∈ L := hL.taut _ fun _ ↦ by simp
    have hbox : box i ψ ∈ L := by
      induction i using fin2_cases
      · exact hL.mp (by simpa [futBox_def] using hL.mem_and_left hdead) (hL.mem_box_mono 0 hbot)
      · exact hL.mp (by simpa [pastBox_def] using hL.mem_and_right hdead) (hL.mem_box_mono 1 hbot)
    exact hL.mp hbox (hL.taut _ fun _ ↦ by
      simp only [propEval_imp, propEval_iff, propEval_top, pointEvalBool, ↓reduceIte]
      exact fun h _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ h⟩)
private lemma mem_of_forall_pointLit_imp {P : Type*} {L : Set (Formula (Fin 2) P)}
    (hL : IsNormalLogic L) (φ : Formula (Fin 2) P) : ∀ (ps : List P) (_ : P → Bool),
      (∀ b : P → Bool, (conjList (ps.map (pointLit b))).imp φ ∈ L) → φ ∈ L := by
  classical
  intro ps; induction ps with
  | nil => intro b₀ h; exact hL.mp (hL.taut _ fun _ ↦ by simp) (h b₀)
  | cons a tl ih =>
    intro b₀ h; refine ih b₀ fun b ↦ ?_
    let upd (x : Bool) (q : P) : Bool := if q = a then x else b q
    have hc : ∀ (x : Bool) (l : List P) (v : Formula (Fin 2) P → Prop),
        propEval v (conjList (l.map (pointLit b))) → (propEval v (var a) ↔ x = true) →
        propEval v (conjList (l.map (pointLit (upd x)))) := fun x l v hcv hva ↦ by
      induction l with | nil => exact hcv | cons c _ ihc =>
        simp only [List.map_cons, conjList_cons, propEval_and] at hcv ⊢; refine ⟨?_, ihc hcv.2⟩
        by_cases hca : c = a; · subst hca; cases x <;> simpa [pointLit, upd] using hva
        · simpa [pointLit, upd, hca] using hcv.1
    exact hL.mp (h (upd false)) (hL.mp (h (upd true)) (hL.taut _ fun v ↦ by
      simp only [propEval_imp, List.map_cons, conjList_cons, propEval_and]
      intro h1 h2 htl; by_cases hva : propEval v (var a)
      · exact h1 ⟨by simp [upd, pointLit, hva], hc true tl v htl (by simp [hva])⟩
      · exact h2 ⟨by simp [upd, pointLit, hva], hc false tl v htl (by simp [hva])⟩))
/-- For any base set of formulas `L₀ ⊆ pointTenseFrame.logic`, the tense logic of
`pointTenseFrame` equals `logicAdd L₀ ((futBox .bot).and (pastBox .bot))`. -/
theorem pointTenseFrame_logic_eq_logicAdd {P : Type v} {L₀ : Set (Formula (Fin 2) P)}
    (hL₀ : L₀ ⊆ pointTenseFrame.logic) :
    (pointTenseFrame.logic : Set (Formula (Fin 2) P)) =
      logicAdd L₀ ((futBox .bot).and (pastBox .bot)) := by
  classical
  let L : Set (Formula (Fin 2) P) := logicAdd L₀ ((futBox .bot).and (pastBox .bot))
  have hL := isNormalLogic_logicAdd L₀ ((futBox .bot).and (pastBox .bot))
  have hdead : (futBox .bot).and (pastBox .bot) ∈ L :=
    subset_normalLogicClosure _ (Set.mem_insert _ _)
  refine Set.Subset.antisymm (fun φ hφ ↦ mem_of_forall_pointLit_imp hL φ φ.varsOf.toList
      (fun _ ↦ false) fun b ↦ ?_)
    (normalLogicClosure_minimal (Set.insert_subset (mem_logic_iff.mpr
      ((validOnFrame_def _ _).mpr fun V x ↦ by
        let V' : P → Set Unit := V
        let x' : Unit := x
        change KripkeSatisfies (tenseRel (∅ : SetRel Unit Unit)) V' x'
          ((futBox .bot).and (pastBox .bot))
        rw [kripkeSatisfies_and, kripkeSatisfies_futBox, kripkeSatisfies_pastBox,
          tenseRel_zero, tenseRel_one]
        exact ⟨fun _ h ↦ False.elim h, fun _ h ↦ False.elim (SetRel.mem_inv.mp h)⟩))
      hL₀) pointTenseFrame.isNormalLogic_logic)
  have hφ' := (validOnFrame_def _ _).mp (mem_logic_iff.mp hφ)
  have hev : pointEvalBool b φ = true := (pointEvalBool_eq_true_iff b φ).mpr (hφ' _ ())
  have himp := mem_imp_iff_of_dead hL hdead b φ φ.varsOf.toList fun _ h ↦ Finset.mem_toList.mpr h
  simp only [hev, ↓reduceIte] at himp; exact hL.mem_imp_trans himp (hL.taut _ fun _ ↦ by simp)
/-- The tense logic of `pointTenseFrame` equals $\mathbf{K}_t \oplus (\Box \bot \land
\blacksquare \bot)$. -/
theorem pointTenseFrame_logic_eq_logicKt {P : Type v} :
    (pointTenseFrame.logic : Set (Formula (Fin 2) P)) =
      logicAdd logicKt ((futBox .bot).and (pastBox .bot)) :=
  pointTenseFrame_logic_eq_logicAdd
    (logicKt_subset_logicK4t.trans (pointTenseFrame.logicK4t_subset_logic_of_trans (P := P)))
/-- The tense logic of `pointTenseFrame` equals $\mathbf{K4}_t \oplus (\Box \bot \land
\blacksquare \bot)$. -/
theorem pointTenseFrame_logic_eq {P : Type v} :
    (pointTenseFrame.logic : Set (Formula (Fin 2) P)) =
      logicAdd logicK4t ((futBox .bot).and (pastBox .bot)) :=
  pointTenseFrame_logic_eq_logicAdd (pointTenseFrame.logicK4t_subset_logic_of_trans (P := P))
private lemma kripkeSatisfies_of_dead {P W : Type*} {R : Fin 2 → SetRel W W} {V : P → Set W}
    {w : W} (h0 : ∀ v, (w, v) ∉ R 0) (h1 : ∀ v, (w, v) ∉ R 1) (φ : Formula (Fin 2) P) :
    φ.KripkeSatisfies R V w ↔ KripkeSatisfies (tenseRel (∅ : SetRel Unit Unit))
      (fun p ↦ { _u : Unit | w ∈ V p }) () φ := by
  induction φ with
  | bot | var _ => simp
  | neg _ ih => simp [ih]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | box i _ _ =>
    induction i using fin2_cases <;>
      simp only [kripkeSatisfies_box, tenseRel_zero, tenseRel_one, SetRel.mem_inv]
    · exact ⟨fun _ v hv ↦ False.elim hv, fun _ v hv ↦ False.elim (h0 v hv)⟩
    · exact ⟨fun _ v hv ↦ False.elim hv, fun _ v hv ↦ False.elim (h1 v hv)⟩
section PointProperties
variable {P : Type v}
/-- `pointTenseFrame.logic` is consistent. -/
theorem isConsistentLogic_pointTenseFrame :
    IsConsistentLogic (pointTenseFrame.logic : Set (Formula (Fin 2) P)) := by
  rw [isConsistentLogic_def, mem_logic_iff, validOnFrame_def]; exact fun h ↦ h (fun _ ↦ ∅) ()
/-- `pointTenseFrame.logic` is tabular. -/
theorem isTabular_pointTenseFrame :
    IsTabular (pointTenseFrame.logic : Set (Formula (Fin 2) P)) := by
  rw [isTabular_def]; exact ⟨pointTenseFrame, Finite.of_fintype Unit, rfl⟩
/-- `pointTenseFrame.logic` has the finite model property. -/
theorem hasFMP_pointTenseFrame : HasFMP (pointTenseFrame.logic : Set (Formula (Fin 2) P)) :=
  isTabular_pointTenseFrame.hasFMP
/-- `pointTenseFrame.logic` is Kripke complete. -/
theorem isKripkeComplete_pointTenseFrame :
    IsKripkeComplete.{v, w} (pointTenseFrame.logic : Set (Formula (Fin 2) P)) :=
  isTabular_pointTenseFrame.isKripkeComplete
/-- `pointTenseFrame.logic` is locally tabular. -/
theorem isLocallyTabular_pointTenseFrame :
    IsLocallyTabular (pointTenseFrame.logic : Set (Formula (Fin 2) P)) :=
  isTabular_pointTenseFrame.isLocallyTabular
/-- `pointTenseFrame.logic` is decidable when `P` is primitive codable. -/
theorem isDecidableLogic_pointTenseFrame {P : Type*} [Primcodable P] :
    IsDecidableLogic (pointTenseFrame.logic : Set (Formula (Fin 2) P)) :=
  isTabular_pointTenseFrame.isDecidableLogic
/-- `pointTenseFrame.logic` is canonical. -/
theorem isCanonical_pointTenseFrame :
    IsCanonical (pointTenseFrame.logic : Set (Formula (Fin 2) P)) := by
  rw [isCanonical_def]; intro hcon; rw [mem_tenseFr_iff]; intro φ hφ
  rw [mem_logic_iff, validOnFrame_def]; intro V w
  have hL := pointTenseFrame.isNormalLogic_logic (P := P)
  have hd : (futBox (.bot : Formula (Fin 2) P)).and (pastBox .bot) ∈ pointTenseFrame.logic :=
    pointTenseFrame_logic_eq ▸ subset_normalLogicClosure _ (Set.mem_insert _ _)
  let w' : MaxConsistent pointTenseFrame.logic := w
  have hr0 : ∀ Δ, (w, Δ) ∉ (tenseRel (canonicalTenseFrame pointTenseFrame.logic hcon).rel) 0 :=
    fun Δ hr ↦ by
      let Δ' : MaxConsistent pointTenseFrame.logic := Δ
      have hr' : (w', Δ') ∈ canonicalRel pointTenseFrame.logic 0 := by
        rw [tenseRel_zero, canonicalTenseFrame_rel] at hr; exact hr
      rw [mem_canonicalRel_iff] at hr'
      exact Δ'.bot_notMem hL (hr' .bot (w'.subset_of_isNormalLogic hL
        (by simpa [futBox_def] using hL.mem_and_left hd)))
  have hr1 : ∀ Δ, (w, Δ) ∉ (tenseRel (canonicalTenseFrame pointTenseFrame.logic hcon).rel) 1 :=
    fun Δ hr ↦ by
      let Δ' : MaxConsistent pointTenseFrame.logic := Δ
      have hkt :=
        logicKt_subset_logicK4t.trans (pointTenseFrame.logicK4t_subset_logic_of_trans (P := P))
      have hr' : (w', Δ') ∈ (canonicalRel pointTenseFrame.logic 0).inv := by
        rw [tenseRel_one, canonicalTenseFrame_rel] at hr; exact hr
      rw [← canonicalRel_one_eq_inv_zero hL hkt, mem_canonicalRel_iff] at hr'
      exact Δ'.bot_notMem hL (hr' .bot (w'.subset_of_isNormalLogic hL
        (by simpa [pastBox_def] using hL.mem_and_right hd)))
  exact (kripkeSatisfies_of_dead hr0 hr1 φ).mpr
    ((validOnFrame_def _ _).mp (mem_logic_iff.mp hφ) _ ())
/-- `pointTenseFrame.logic` is first-order definable by `∀ x y, ¬ adj(x, y)` (i.e. $R =
\emptyset$). -/
theorem isFirstOrderDefinable_pointTenseFrame :
    IsFirstOrderDefinable.{v, w} (pointTenseFrame.logic : Set (Formula (Fin 2) P)) := by
  rw [isFirstOrderDefinable_def]
  let emptyRel : FirstOrder.Language.graph.Sentence :=
    .all (.all (.not (FirstOrder.Language.adj.boundedFormula₂ (.var (.inr 0)) (.var (.inr 1)))))
  have hofEmpty : ∀ {F : TenseKripkeFrame.{w}}, (∀ x y : F.World, ¬ (x, y) ∈ F.rel) →
      ∀ (φ : Formula (Fin 2) P) (V : P → Set F.World) (x : F.World),
        KripkeSatisfies (tenseRel (∅ : SetRel Unit Unit))
          (fun p ↦ { _u : Unit | x ∈ V p }) () φ → F.Satisfies V x φ := fun hem φ V x hpt ↦
    satisfies_iff.mpr ((kripkeSatisfies_of_dead (fun v ↦ by simpa [tenseRel_zero] using hem x v)
      (fun v ↦ by simpa [tenseRel_one, SetRel.mem_inv] using hem v x) φ).mpr hpt)
  have hs_iff : ∀ F : TenseKripkeFrame.{w},
      F.SatisfiesTheory {emptyRel} ↔ ∀ x y : F.World, ¬ (x, y) ∈ F.rel := fun F ↦ by
    rw [satisfiesTheory_iff]; let := F.foStructure
    simp only [Set.mem_singleton_iff, forall_eq, emptyRel, FirstOrder.Language.Sentence.Realize,
      FirstOrder.Language.Formula.Realize, FirstOrder.Language.BoundedFormula.realize_all,
      FirstOrder.Language.BoundedFormula.realize_not,
      FirstOrder.Language.BoundedFormula.realize_rel₂, foStructure_relMap,
      FirstOrder.Language.Term.realize_var, Sum.elim_inr]; rfl
  refine ⟨{emptyRel}, ?_, ?_⟩
  · ext F; rw [mem_tenseFr_iff, Set.mem_ofPred_eq, hs_iff F]
    refine ⟨fun hFL x y hxy ↦ ?_, fun hem φ hφ ↦ mem_logic_iff.mpr
      (validOnFrame_iff.mpr fun V x ↦ hofEmpty hem φ V x
        ((validOnFrame_def _ _).mp (mem_logic_iff.mp hφ) _ ()))⟩
    have hdead : (futBox (.bot : Formula (Fin 2) P)).and (pastBox .bot) ∈ F.logic :=
      hFL (pointTenseFrame_logic_eq ▸ subset_normalLogicClosure _ (Set.mem_insert _ _))
    have hd := (validOnFrame_def F _).mp (mem_logic_iff.mp hdead) (fun _ ↦ ∅) x
    exact (kripkeSatisfies_futBox _).mp (kripkeSatisfies_and.mp hd).1 y (by simpa using hxy)
  · refine Set.Subset.antisymm (fun φ hφ ↦ ?_) fun φ hφ ↦ mem_tenseClassLogic_iff.mpr
      fun F hF ↦ validOnFrame_iff.mpr fun V x ↦
        hofEmpty ((hs_iff F).mp hF) φ V x ((validOnFrame_def _ _).mp (mem_logic_iff.mp hφ) _ ())
    have hm := mem_tenseClassLogic_iff.mp hφ (pointTenseFrame.ulift.{0, w})
      ((hs_iff _).mpr fun _ _ h ↦ h); rwa [← mem_logic_iff, logic_ulift] at hm
end PointProperties
end
end PointTenseFrame

section SeparationHelpers
/-! ### Pairwise Separation and Definable Subsets in Finite Sets of MCSs -/
private lemma maxConsistent_sep_pair {I P : Type*} {Λ : Set (Formula I P)}
    {Γ Δ : MaxConsistent Λ} (hne : Γ ≠ Δ) :
    ∃ θ : Formula I P, θ ∈ Γ.1 ∧ θ ∉ Δ.1 := by
  by_contra h
  push Not at h
  exact hne (MaxConsistent.ext (Γ.maximal Δ.consistent h).symm)

private lemma exists_sep_list {I P : Type*} {Λ : Set (Formula I P)} (hΛ : IsNormalLogic Λ)
    (Γ : MaxConsistent Λ) (l : List (MaxConsistent Λ)) (hΓ : Γ ∉ l) :
    ∃ θ : Formula I P, θ ∈ Γ.1 ∧ ∀ Δ ∈ l, θ ∉ Δ.1 := by
  induction l with
  | nil => exact ⟨.top, Γ.subset_of_isNormalLogic hΛ (hΛ.taut _ fun _ ↦ by simp), fun _ h ↦ by
      cases h⟩
  | cons Δ tl ih =>
    have hΓΔ : Γ ≠ Δ := fun h ↦ hΓ (h ▸ List.mem_cons_self)
    obtain ⟨θ₁, h1Γ, h1tl⟩ := ih (fun h ↦ hΓ (List.mem_cons_of_mem _ h))
    obtain ⟨θ₂, h2Γ, h2Δ⟩ := maxConsistent_sep_pair hΓΔ
    refine ⟨θ₁.and θ₂, (Γ.and_mem_iff hΛ _ _).mpr ⟨h1Γ, h2Γ⟩, fun Ξ hΞ ↦ ?_⟩
    rcases List.mem_cons.mp hΞ with rfl | htl
    · exact fun h ↦ h2Δ ((Ξ.and_mem_iff hΛ _ _).mp h).2
    · exact fun h ↦ h1tl Ξ htl ((Ξ.and_mem_iff hΛ _ _).mp h).1

private lemma mem_disjList_mcs_iff {I P : Type*} {Λ : Set (Formula I P)}
    (hΛ : IsNormalLogic Λ) (Γ : MaxConsistent Λ) (l : List (Formula I P)) :
    Formula.disjList l ∈ Γ.1 ↔ ∃ φ ∈ l, φ ∈ Γ.1 := by
  simp only [← truth_lemma hΛ, Formula.kripkeSatisfies_disjList]

private lemma exists_formula_definable_on_finite {I P : Type*} {Λ : Set (Formula I P)}
    (hΛ : IsNormalLogic Λ) {C : Set (MaxConsistent Λ)} (hC : C.Finite)
    (U : Set (MaxConsistent Λ)) :
    ∃ δ : Formula I P, ∀ Γ ∈ C, (δ ∈ Γ.1 ↔ Γ ∈ U) := by
  classical
  let lU : List (MaxConsistent Λ) := (hC.inter_of_left U).toFinset.toList
  let lV : List (MaxConsistent Λ) := (hC.sdiff : (C \ U).Finite).toFinset.toList
  have sepFn : ∀ Γ : MaxConsistent Λ, ∃ θ : Formula I P,
      (Γ ∈ lU → θ ∈ Γ.1) ∧ ∀ Δ ∈ lV, θ ∉ Δ.1 := fun Γ ↦ by
    by_cases hΓ : Γ ∈ lU
    · have hnotV : Γ ∉ lV := by
        simp only [lU, Set.Finite.mem_toFinset, Finset.mem_toList, Set.mem_inter_iff] at hΓ
        simp only [lV, Set.Finite.mem_toFinset, Finset.mem_toList, Set.mem_sdiff]
        exact fun h ↦ h.2 hΓ.2
      obtain ⟨θ, hθ1, hθ2⟩ := exists_sep_list hΛ Γ lV hnotV
      exact ⟨θ, fun _ ↦ hθ1, hθ2⟩
    · exact ⟨.bot, fun h ↦ False.elim (hΓ h), fun Δ _ hbot ↦ Δ.bot_notMem hΛ hbot⟩
  let θ : MaxConsistent Λ → Formula I P := fun Γ ↦ (sepFn Γ).choose
  refine ⟨Formula.disjList (lU.map θ), fun Γ hΓ ↦ ?_⟩
  rw [mem_disjList_mcs_iff hΛ]
  refine ⟨fun ⟨ψ, hψ, hψΓ⟩ ↦ ?_, fun hΓU ↦ ?_⟩
  · rcases List.mem_map.mp hψ with ⟨Ξ, _, rfl⟩
    by_contra hnotU
    have hΓV : Γ ∈ lV := by
      simp only [lV, Set.Finite.mem_toFinset, Finset.mem_toList, Set.mem_sdiff]
      exact ⟨hΓ, hnotU⟩
    exact (sepFn Ξ).choose_spec.2 Γ hΓV hψΓ
  · have hΓU' : Γ ∈ lU := by
      simp only [lU, Set.Finite.mem_toFinset, Finset.mem_toList, Set.mem_inter_iff]
      exact ⟨hΓ, hΓU⟩
    exact ⟨θ Γ, List.mem_map_of_mem hΓU', (sepFn Γ).choose_spec.1 hΓU'⟩
end SeparationHelpers

section LocallyTabularFMP
/-! ### Local Tabularity Implies the Finite Model Property and Kripke Completeness -/
private lemma exists_mapVar_eq {I P P₀ : Type*} [DecidableEq P] (ι : P₀ → P)
    (φ : Formula I P) (h : ∀ p ∈ φ.varsOf, ∃ i : P₀, ι i = p) :
    ∃ φ₀ : Formula I P₀, φ₀.mapVar ι = φ := by
  induction φ with
  | bot => exact ⟨.bot, by simp⟩
  | var p =>
    obtain ⟨i, hi⟩ := h p (by simp)
    exact ⟨.var i, by simp [hi]⟩
  | neg ψ ih =>
    obtain ⟨ψ₀, hψ⟩ := ih (by simpa using h)
    exact ⟨ψ₀.neg, by simp [hψ]⟩
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    obtain ⟨ψ₁₀, h₁⟩ := ih₁ fun p hp ↦ h p (by simp [hp])
    obtain ⟨ψ₂₀, h₂⟩ := ih₂ fun p hp ↦ h p (by simp [hp])
    exact ⟨ψ₁₀.and ψ₂₀, by simp [h₁, h₂]⟩
  | box i ψ ih =>
    obtain ⟨ψ₀, hψ⟩ := ih (by simpa using h)
    exact ⟨.box i ψ₀, by simp [hψ]⟩

/-- Every locally tabular normal extension of $\mathbf{K}_t$ has the finite model property. -/
theorem IsLocallyTabular.hasFMP {P : Type v} {L : Set (Formula (Fin 2) P)}
    (hL : IsNormalLogic L) (hKt : logicKt ⊆ L) (hloc : IsLocallyTabular L) : HasFMP L := by
  classical
  rw [hasFMP_def]
  refine Set.Subset.antisymm (fun χ hχ ↦ ?_) (subset_tenseClassLogic_tenseFin L)
  by_contra hχ_not
  let ps : List P := χ.varsOf.toList
  let n : ℕ := ps.length
  let ι : Fin n → P := fun i ↦ ps[i]
  have hι_inj : Function.Injective ι :=
    List.nodup_iff_injective_getElem.mp (Finset.nodup_toList _)
  have hχ_vars : ∀ p ∈ χ.varsOf, ∃ i : Fin n, ι i = p := fun p hp ↦ by
    obtain ⟨k, hk, hpk⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hp)
    exact ⟨⟨k, hk⟩, hpk⟩
  obtain ⟨χ₀, hχ₀⟩ := exists_mapVar_eq ι χ hχ_vars
  let L_n : Set (Formula (Fin 2) (Fin n)) := {φ | φ.mapVar ι ∈ L}
  have hLn : IsNormalLogic L_n := by
    refine ⟨fun φ hφ ↦ ?_, fun i φ ψ ↦ ?_, fun hφ himp ↦ ?_, fun i φ hφ ↦ ?_, fun {φ} hφ σ ↦ ?_⟩
    · exact hL.taut _ (Formula.mapVar_def ι φ ▸ hφ.subst _)
    · change (Formula.axiomK i φ ψ).mapVar ι ∈ L
      rw [Formula.mapVar_def, Formula.subst_axiomK]
      exact hL.k_axiom i _ _
    · change (_ : Formula (Fin 2) (Fin n)).mapVar ι ∈ L at himp
      rw [Formula.mapVar_imp] at himp
      exact hL.mp hφ himp
    · simpa [L_n] using hL.nec i hφ
    · let τ : P → Formula (Fin 2) P := fun p ↦
        if h : ∃ i : Fin n, ι i = p then (σ h.choose).mapVar ι else .var p
      have hc : ∀ ψ : Formula (Fin 2) (Fin n),
          (ψ.mapVar ι).subst τ = (ψ.subst σ).mapVar ι := fun ψ ↦ by
        induction ψ with
        | bot => simp
        | var i =>
          have hex : ∃ j : Fin n, ι j = ι i := ⟨i, rfl⟩
          simp [τ, hex, hι_inj hex.choose_spec]
        | neg _ ih | box _ _ ih => simp [ih]
        | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
      change (φ.subst σ).mapVar ι ∈ L
      rw [← hc φ]
      exact hL.subst_closed hφ τ
  have hKtn : logicKt ⊆ L_n := by
    rw [logicKt_def]
    refine normalLogicClosure_minimal ?_ hLn
    rintro _ (⟨ψ, rfl⟩ | ⟨ψ, rfl⟩)
    · simpa [L_n] using hKt (mem_logicKt_futBox_pastDia (ψ.mapVar ι))
    · simpa [L_n] using hKt (mem_logicKt_pastBox_futDia (ψ.mapVar ι))
  have hχ₀_not : χ₀ ∉ L_n := fun h ↦ hχ_not (hχ₀ ▸ h)
  have hcon_n : Consistent L_n ∅ := hLn.consistent_empty_of_notMem hχ₀_not
  let F₀ : TenseKripkeFrame.{0} := canonicalTenseFrame L_n hcon_n
  obtain ⟨S, hS⟩ := (isLocallyTabular_def L).mp hloc n ι
  let enc : MaxConsistent L_n → (S → Bool) := fun Γ ψ ↦ decide (ψ.1 ∈ Γ.1)
  have henc_inj : Function.Injective enc := fun Γ₁ Γ₂ heq ↦ by
    apply MaxConsistent.ext
    ext φ
    obtain ⟨ψ, hψS, hiff⟩ := hS φ
    have hiff' : φ.iff ψ ∈ L_n := by simpa [L_n] using hiff
    have h1 := Γ₁.subset_of_isNormalLogic hLn hiff'
    have h2 := Γ₂.subset_of_isNormalLogic hLn hiff'
    have hiff1 : φ ∈ Γ₁.1 ↔ ψ ∈ Γ₁.1 :=
      ⟨fun h ↦ Γ₁.mp hLn h ((Γ₁.and_mem_iff hLn _ _).mp h1).1,
        fun h ↦ Γ₁.mp hLn h ((Γ₁.and_mem_iff hLn _ _).mp h1).2⟩
    have hiff2 : φ ∈ Γ₂.1 ↔ ψ ∈ Γ₂.1 :=
      ⟨fun h ↦ Γ₂.mp hLn h ((Γ₂.and_mem_iff hLn _ _).mp h2).1,
        fun h ↦ Γ₂.mp hLn h ((Γ₂.and_mem_iff hLn _ _).mp h2).2⟩
    have hψ_eq : decide (ψ ∈ Γ₁.1) = decide (ψ ∈ Γ₂.1) := congrFun heq ⟨ψ, hψS⟩
    rw [hiff1, hiff2]
    exact decide_eq_decide.mp hψ_eq
  have hF₀_fin : Finite F₀.World := Finite.of_injective enc henc_inj
  have : Finite (MaxConsistent L_n) := hF₀_fin
  have hL_sub : L ⊆ F₀.logic := fun φ hφ ↦ by
    rw [TenseKripkeFrame.mem_logic_iff, TenseKripkeFrame.validOnFrame_iff]
    intro V Γ
    let V' : P → Set (MaxConsistent L_n) := V
    let Γ' : MaxConsistent L_n := Γ
    have hdef : ∀ U : Set (MaxConsistent L_n),
        ∃ δ : Formula (Fin 2) (Fin n), ∀ Δ : MaxConsistent L_n, δ ∈ Δ.1 ↔ Δ ∈ U := fun U ↦ by
      obtain ⟨δ, hδ⟩ := exists_formula_definable_on_finite hLn Set.finite_univ U
      exact ⟨δ, fun Δ ↦ hδ Δ (Set.mem_univ Δ)⟩
    let σ : P → Formula (Fin 2) (Fin n) := fun p ↦ (hdef (V' p)).choose
    have hsubst_L : (φ.subst σ).mapVar ι ∈ L := by
      have heq : (φ.subst σ).mapVar ι = φ.subst (fun p ↦ (σ p).mapVar ι) := by
        simp [Formula.mapVar_def]
      rw [heq]
      exact hL.subst_closed hφ _
    have hφ'_mem : φ.subst σ ∈ Γ'.1 := Γ'.subset_of_isNormalLogic hLn hsubst_L
    have hsat := (truth_lemma hLn (φ.subst σ) Γ').mpr hφ'_mem
    rw [canonicalRel_eq_tenseRel hLn hKtn] at hsat
    have hval_eq : (fun p ↦ (σ p).kripkeTruthSet (tenseRel (canonicalRel L_n 0))
        (canonicalVal L_n)) = V' := by
      ext p Δ
      rw [Formula.mem_kripkeTruthSet_iff, ← canonicalRel_eq_tenseRel hLn hKtn, truth_lemma hLn]
      exact (hdef (V' p)).choose_spec Δ
    have hsat' : φ.KripkeSatisfies (tenseRel (canonicalRel L_n 0)) V' Γ' :=
      hval_eq ▸ Formula.kripkeSatisfies_subst.mp hsat
    exact TenseKripkeFrame.satisfies_iff.mpr hsat'
  have hF₀_mem : F₀ ∈ tenseFin L := mem_tenseFin_iff.mpr ⟨hF₀_fin, hL_sub⟩
  have hvalid : F₀.ValidOnFrame χ := mem_tenseClassLogic_iff.mp hχ F₀ hF₀_mem
  have hnot_all : ¬ ∀ Γ : MaxConsistent L_n,
      χ₀.KripkeSatisfies (canonicalRel L_n) (canonicalVal L_n) Γ := fun hall ↦
    hχ₀_not ((canonical_completeness hLn χ₀).mpr hall)
  push Not at hnot_all
  obtain ⟨Γ, hΓ⟩ := hnot_all
  let V : P → Set (MaxConsistent L_n) := fun p ↦
    if h : ∃ i : Fin n, ι i = p then canonicalVal L_n h.choose else ∅
  have hV_pull : (fun i : Fin n ↦ V (ι i)) = canonicalVal L_n := by
    ext i Δ
    have hex : ∃ j : Fin n, ι j = ι i := ⟨i, rfl⟩
    simp [V, hex, hι_inj hex.choose_spec]
  have hsatχ : χ.KripkeSatisfies (tenseRel (canonicalRel L_n 0)) V Γ :=
    TenseKripkeFrame.satisfies_iff.mp ((TenseKripkeFrame.validOnFrame_iff.mp hvalid) V Γ)
  rw [← hχ₀, Formula.kripkeSatisfies_mapVar, hV_pull, ← canonicalRel_eq_tenseRel hLn hKtn]
    at hsatχ
  exact hΓ hsatχ

/-- Every locally tabular normal extension of $\mathbf{K}_t$ is Kripke complete. -/
theorem IsLocallyTabular.isKripkeComplete {P : Type v} {L : Set (Formula (Fin 2) P)}
    (hL : IsNormalLogic L) (hKt : logicKt ⊆ L) (hloc : IsLocallyTabular L) :
    IsKripkeComplete.{v, w} L :=
  (hloc.hasFMP hL hKt).isKripkeComplete
end LocallyTabularFMP

section TabularFiniteAxiomatizationAndExtensions
/-! ### Finite Axiomatizability and Tabularity of Consistent Extensions -/

private lemma mem_of_conjList_mem_logic {I P : Type*} {L : Set (Formula I P)}
    (hL : IsNormalLogic L) {l : List (Formula I P)} (hl : Formula.conjList l ∈ L)
    {φ : Formula I P} (hφ : φ ∈ l) : φ ∈ L := by
  induction l with
  | nil => cases hφ
  | cons a tl ih =>
    rcases List.mem_cons.mp hφ with rfl | htl
    · exact hL.mem_and_left hl
    · exact ih (hL.mem_and_right hl) htl

private lemma conjList_mem_logic {I P : Type*} {L : Set (Formula I P)} (hL : IsNormalLogic L)
    {l : List (Formula I P)} (hl : ∀ φ ∈ l, φ ∈ L) : Formula.conjList l ∈ L := by
  induction l with
  | nil => exact hL.taut _ fun _ ↦ by simp
  | cons a tl ih =>
    exact hL.mem_and_intro (hl a List.mem_cons_self)
      (ih fun φ hφ ↦ hl φ (List.mem_cons_of_mem _ hφ))

private lemma exists_shorter_path_of_lt {W : Type*} {S : SetRel W W} {k₀ : ℕ} {x y : W}
    (C : Fin (k₀ + 1) → W) (hC0 : C 0 = x) (hCk : C ⟨k₀, Nat.lt_succ_self k₀⟩ = y)
    (hCstep : ∀ i : Fin k₀, (C i.castSucc, C i.succ) ∈ S)
    {a b : Fin (k₀ + 1)} (hlt : a < b) (hab : C a = C b) :
    ∃ k₁ : ℕ, k₁ < k₀ ∧ (x, y) ∈ relPow S k₁ := by
  have hlt' : a.1 < b.1 := hlt
  have hb_le : b.1 ≤ k₀ := Nat.lt_succ_iff.mp b.2
  let d := b.1 - a.1
  let k₁ := k₀ - d
  have hk₁_lt : k₁ < k₀ := by omega
  let D : Fin (k₁ + 1) → W := fun i ↦
    if hi : i.1 ≤ a.1 then C ⟨i.1, by omega⟩ else C ⟨i.1 + d, by omega⟩
  have hD0 : D 0 = x := by simp [D, hC0]
  have hDk : D ⟨k₁, Nat.lt_succ_self k₁⟩ = y := by
    by_cases hka : k₁ ≤ a.1
    · have hbk : b.1 = k₀ := by omega
      have hka_eq : k₁ = a.1 := by omega
      simp only [D, hka, ↓reduceDIte]
      have hCa : C ⟨k₁, by omega⟩ = C a := congrArg C (Fin.ext hka_eq)
      have hCb : C b = C ⟨k₀, Nat.lt_succ_self k₀⟩ := congrArg C (Fin.ext hbk)
      rw [hCa, hab, hCb, hCk]
    · simp only [D, hka, ↓reduceDIte]
      have hCk' : C ⟨k₁ + d, by omega⟩ = C ⟨k₀, Nat.lt_succ_self k₀⟩ :=
        congrArg C (Fin.ext (by dsimp only; omega))
      rw [hCk', hCk]
  have hDstep : ∀ i : Fin k₁, (D i.castSucc, D i.succ) ∈ S := fun i ↦ by
    by_cases hi1 : i.1 + 1 ≤ a.1
    · have hi0 : i.1 ≤ a.1 := by omega
      simp only [D, Fin.val_castSucc, Fin.val_succ, hi0, hi1, ↓reduceDIte]
      exact hCstep ⟨i.1, by omega⟩
    · by_cases hi0 : i.1 ≤ a.1
      · have hia : i.1 = a.1 := by omega
        simp only [D, Fin.val_castSucc, Fin.val_succ, hi0, hi1, ↓reduceDIte]
        have h1 : C ⟨i.1, by omega⟩ = C (⟨b.1, by omega⟩ : Fin k₀).castSucc :=
          (congrArg C (Fin.ext hia)).trans (hab.trans (congrArg C (Fin.ext rfl)))
        have h2 : C ⟨i.1 + 1 + d, by omega⟩ = C (⟨b.1, by omega⟩ : Fin k₀).succ :=
          congrArg C (Fin.ext (by simp [d]; omega))
        rw [h1, h2]
        exact hCstep ⟨b.1, by omega⟩
      · simp only [D, Fin.val_castSucc, Fin.val_succ, hi0, hi1, ↓reduceDIte]
        have h1 : C ⟨i.1 + d, by omega⟩ = C (⟨i.1 + d, by omega⟩ : Fin k₀).castSucc :=
          congrArg C (Fin.ext rfl)
        have h2 : C ⟨i.1 + 1 + d, by omega⟩ = C (⟨i.1 + d, by omega⟩ : Fin k₀).succ :=
          congrArg C (Fin.ext (by simp; omega))
        rw [h1, h2]
        exact hCstep ⟨i.1 + d, by omega⟩
  exact ⟨k₁, hk₁_lt, mem_relPow_iff_exists_path.mpr ⟨D, hD0, hDk, hDstep⟩⟩

private lemma mem_relPow_card_sub_one_of_finite {W : Type*} [Finite W] {S : SetRel W W}
    (hS : ∀ w : W, (w, w) ∈ S) {n : ℕ} {x y : W} (h : (x, y) ∈ relPow S n) :
    (x, y) ∈ relPow S (Nat.card W - 1) := by
  classical
  have hex : ∃ k : ℕ, (x, y) ∈ relPow S k := ⟨n, h⟩
  let k₀ := Nat.find hex
  have hk₀ : (x, y) ∈ relPow S k₀ := Nat.find_spec hex
  obtain ⟨C, hC0, hCk, hCstep⟩ := mem_relPow_iff_exists_path.mp hk₀
  have hCinj : Function.Injective C := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨k₁, hk₁_lt, hk₁_mem⟩ := exists_shorter_path_of_lt C hC0 hCk hCstep hlt hab
      exact Nat.find_min hex hk₁_lt hk₁_mem
    · obtain ⟨k₁, hk₁_lt, hk₁_mem⟩ := exists_shorter_path_of_lt C hC0 hCk hCstep hlt hab.symm
      exact Nat.find_min hex hk₁_lt hk₁_mem
  have : Fintype W := Fintype.ofFinite W
  have hcard : k₀ + 1 ≤ Nat.card W := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_fin (k₀ + 1)]
    exact Fintype.card_le_of_injective C hCinj
  exact relPow_mono_of_refl hS (by omega) hk₀

private def axDiam {P : Type*} (M : ℕ) (p0 : P) : Formula (Fin 2) P :=
  (Formula.deltaIter (M + 1) (.var p0)).imp (Formula.deltaIter M (.var p0))

private def widthPairs (N : ℕ) : List (Fin (N + 1) × Fin (N + 1)) :=
  (List.finRange (N + 1)).flatMap fun i ↦
    ((List.finRange (N + 1)).filter (· ≠ i)).map fun j ↦ (i, j)

private def axWidth {P : Type*} (N M : ℕ) (p : ℕ → P) : Formula (Fin 2) P :=
  (Formula.conjList (List.ofFn fun i : Fin (N + 1) ↦ Formula.deltaIter M (.var (p i)))).imp
    (Formula.disjList ((widthPairs N).map fun ij ↦
      Formula.deltaIter M ((Formula.var (p ij.1)).and (Formula.var (p ij.2)))))

private lemma axDiam_mem_frame_logic {P : Type*} {F : TenseKripkeFrame.{0}}
    (hfin : Finite F.World) {M : ℕ} (hM : Nat.card F.World - 1 ≤ M) (p0 : P) :
    axDiam M p0 ∈ F.logic := by
  rw [TenseKripkeFrame.mem_logic_iff, TenseKripkeFrame.validOnFrame_iff]
  intro V w
  simp only [TenseKripkeFrame.satisfies_iff, axDiam, Formula.kripkeSatisfies_imp,
    Formula.kripkeSatisfies_deltaIter, Formula.kripkeSatisfies_var]
  rintro ⟨v, hwv, hv⟩
  exact ⟨v, relPow_mono_of_refl (tenseSharp_refl F.rel) hM
    (mem_relPow_card_sub_one_of_finite (tenseSharp_refl F.rel) hwv), hv⟩

private lemma axWidth_mem_frame_logic {P : Type*} {F : TenseKripkeFrame.{0}}
    (hfin : Finite F.World) {N : ℕ} (hN : Nat.card F.World ≤ N) (M : ℕ) (p : ℕ → P) :
    axWidth N M p ∈ F.logic := by
  have : Fintype F.World := Fintype.ofFinite F.World
  rw [TenseKripkeFrame.mem_logic_iff, TenseKripkeFrame.validOnFrame_iff]
  intro V w
  simp only [TenseKripkeFrame.satisfies_iff, axWidth, Formula.kripkeSatisfies_imp,
    Formula.kripkeSatisfies_conjList, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
    Formula.kripkeSatisfies_disjList, List.mem_map, Formula.kripkeSatisfies_deltaIter,
    Formula.kripkeSatisfies_var]
  intro hall
  choose v hv_rel hv_sat using fun i : Fin (N + 1) ↦ hall i
  have hlt : Fintype.card F.World < Fintype.card (Fin (N + 1)) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]; omega
  obtain ⟨i, j, hij, hvij⟩ := Fintype.exists_ne_map_eq_of_card_lt v hlt
  refine ⟨Formula.deltaIter M ((Formula.var (p i)).and (Formula.var (p j))), ⟨(i, j), ?_, rfl⟩,
    (Formula.kripkeSatisfies_deltaIter M _).mpr
      ⟨v i, hv_rel i, by simp [hv_sat i, hvij ▸ hv_sat j]⟩⟩
  simp only [widthPairs, List.mem_flatMap, List.mem_finRange, List.mem_map, List.mem_filter,
    decide_eq_true_eq, true_and]
  exact ⟨i, j, hij.symm, rfl⟩

private def Cand (N : ℕ) : Type := Σ k : Fin N, (Fin (k.1 + 1) → Fin (k.1 + 1) → Bool)

private instance (N : ℕ) : Fintype (Cand N) :=
  inferInstanceAs (Fintype (Σ k : Fin N, (Fin (k.1 + 1) → Fin (k.1 + 1) → Bool)))

private def Cand.toFrame {N : ℕ} (c : Cand N) : TenseKripkeFrame.{0} where
  World := Fin (c.1.1 + 1)
  nonempty := ⟨0⟩
  rel := {q : Fin (c.1.1 + 1) × Fin (c.1.1 + 1) | c.2 q.1 q.2 = true}

private lemma exists_inj_of_not_finite_or_card_le {α : Type*} {S : Set α} {N : ℕ}
    (h : ¬ (S.Finite ∧ Nat.card ↥S ≤ N)) :
    ∃ f : Fin (N + 1) → α, Function.Injective f ∧ ∀ i : Fin (N + 1), f i ∈ S := by
  classical
  have ht : ∃ t : Finset α, ↑t ⊆ S ∧ t.card = N + 1 := by
    by_cases hfin : S.Finite
    · have : Fintype ↥S := hfin.fintype
      have hgt : N + 1 ≤ hfin.toFinset.card := by
        have hnot : ¬ Nat.card ↥S ≤ N := fun hc ↦ h ⟨hfin, hc⟩
        have hc_eq : Nat.card ↥S = hfin.toFinset.card :=
          Nat.card_eq_fintype_card.trans (Set.Finite.card_toFinset hfin).symm
        omega
      obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hgt
      refine ⟨t, fun x hx ↦ (hfin.mem_toFinset).mp (ht_sub hx), ht_card⟩
    · exact Set.Infinite.exists_subset_card_eq hfin (N + 1)
  obtain ⟨t, ht_sub, ht_card⟩ := ht
  let e : t ≃ Fin (N + 1) := (Fintype.equivFin t).trans (finCongr (by simpa using ht_card))
  refine ⟨fun i ↦ (e.symm i).1, fun i j hij ↦ e.symm.injective (Subtype.ext hij), fun i ↦
    ht_sub (e.symm i).2⟩

private lemma exists_cand_of_canonical_ball {P : Type v} {L' : Set (Formula (Fin 2) P)}
    (hL' : IsNormalLogic L') (hKt' : logicKt ⊆ L') {N : ℕ} {p : ℕ → P}
    (hp_inj : Function.Injective p) (haxD : axDiam (N - 1) (p 0) ∈ L')
    (haxW : axWidth N (N - 1) p ∈ L') {χ : Formula (Fin 2) P} (hχ : χ ∉ L') :
    ∃ c : Cand N, L' ⊆ (c.toFrame).logic ∧ χ ∉ (c.toFrame).logic := by
  classical
  let M := N - 1
  obtain ⟨Γ, hΓ_sub⟩ := lindenbaum (hL'.consistent_singleton_neg_of_notMem hχ)
  have hχ_neg : χ.neg ∈ Γ.1 := hΓ_sub (Set.mem_singleton χ.neg)
  let R₀ := canonicalRel L' 0
  let ball : Set (MaxConsistent L') := {Δ | (Γ, Δ) ∈ relPow (tenseSharp R₀) M}
  have hball_fin_card : ball.Finite ∧ Nat.card ↥ball ≤ N := by
    by_contra hnot
    obtain ⟨Δ, hΔ_inj, hΔ_mem⟩ := exists_inj_of_not_finite_or_card_le hnot
    have hsep : ∀ i : Fin (N + 1), ∃ φ : Formula (Fin 2) P,
        φ ∈ (Δ i).1 ∧ ∀ j : Fin (N + 1), j ≠ i → φ ∉ (Δ j).1 := fun i ↦ by
      let others := ((List.finRange (N + 1)).filter (· ≠ i)).map Δ
      have hnot_in : Δ i ∉ others := by
        simp only [others, List.mem_map, List.mem_filter, List.mem_finRange, decide_eq_true_eq,
          true_and]
        rintro ⟨j, hji, heq⟩
        exact hji (hΔ_inj heq)
      obtain ⟨φ, hφ_in, hφ_out⟩ := exists_sep_list hL' (Δ i) others hnot_in
      refine ⟨φ, hφ_in, fun j hji ↦ hφ_out (Δ j) ?_⟩
      simp only [others, List.mem_map, List.mem_filter, List.mem_finRange, decide_eq_true_eq,
        true_and]
      exact ⟨j, hji, rfl⟩
    let φ : Fin (N + 1) → Formula (Fin 2) P := fun i ↦ (hsep i).choose
    let θ : Fin (N + 1) → Formula (Fin 2) P := fun i ↦ (φ i).and
      (Formula.conjList (((List.finRange (N + 1)).filter (· ≠ i)).map fun j ↦ (φ j).neg))
    have hθ_mem : ∀ i : Fin (N + 1), θ i ∈ (Δ i).1 := fun i ↦ by
      rw [(Δ i).and_mem_iff hL', (Δ i).conjList_mem_iff hL']
      refine ⟨(hsep i).choose_spec.1, fun ψ hψ ↦ ?_⟩
      simp only [List.mem_map, List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and]
        at hψ
      rcases hψ with ⟨j, hji, rfl⟩
      exact ((Δ i).neg_mem_iff hL' (φ j)).mpr ((hsep j).choose_spec.2 i hji.symm)
    have hθ_disj : ∀ (i j : Fin (N + 1)), i ≠ j → ∀ Ξ : MaxConsistent L',
        ¬ ((θ i).and (θ j) ∈ Ξ.1) := fun i j hij Ξ hmem ↦ by
      rw [Ξ.and_mem_iff hL'] at hmem
      have hi_mem := ((Ξ.and_mem_iff hL' _ _).mp hmem.1).2
      rw [Ξ.conjList_mem_iff hL'] at hi_mem
      have hj_neg : (φ j).neg ∈ Ξ.1 := hi_mem (φ j).neg (by
        simp only [List.mem_map, List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and]
        exact ⟨j, hij.symm, rfl⟩)
      have hj_pos : φ j ∈ Ξ.1 := ((Ξ.and_mem_iff hL' _ _).mp hmem.2).1
      exact (Ξ.neg_mem_iff hL' (φ j)).mp hj_neg hj_pos
    let σ : P → Formula (Fin 2) P := fun q ↦
      if h : ∃ i : Fin (N + 1), p i.1 = q then θ h.choose else .bot
    have hσ_p : ∀ i : Fin (N + 1), σ (p i.1) = θ i := fun i ↦ by
      have hex : ∃ j : Fin (N + 1), p j.1 = p i.1 := ⟨i, rfl⟩
      simp only [σ, hex, ↓reduceDIte]
      rw [Fin.ext (hp_inj hex.choose_spec)]
    have hW_mem : (axWidth N M p).subst σ ∈ Γ.1 :=
      Γ.subset_of_isNormalLogic hL' (hL'.subst_closed haxW σ)
    rw [← truth_lemma hL'] at hW_mem
    simp only [axWidth, Formula.subst_imp, Formula.kripkeSatisfies_imp] at hW_mem
    have hant : (Formula.conjList (List.ofFn fun i : Fin (N + 1) ↦
        Formula.deltaIter M (.var (p i)))).subst σ ∈ Γ.1 := by
      rw [← truth_lemma hL', Formula.kripkeSatisfies_subst, Formula.kripkeSatisfies_conjList]
      intro ψ hψ; rcases List.mem_ofFn.mp hψ with ⟨i, rfl⟩
      rw [← Formula.kripkeSatisfies_subst, Formula.subst_deltaIter, Formula.subst_var_apply,
        hσ_p i, canonicalRel_eq_tenseRel hL' hKt', Formula.kripkeSatisfies_deltaIter]
      refine ⟨Δ i, hΔ_mem i, ?_⟩
      rw [← canonicalRel_eq_tenseRel hL' hKt', truth_lemma hL']; exact hθ_mem i
    have hconsq := hW_mem ((truth_lemma hL' _ Γ).mpr hant)
    rw [Formula.kripkeSatisfies_subst, Formula.kripkeSatisfies_disjList] at hconsq
    rcases hconsq with ⟨ψ, hψ, hψ_sat⟩
    rcases List.mem_map.mp hψ with ⟨⟨i, j⟩, hij_mem, rfl⟩
    have hij : i ≠ j := by
      simp only [widthPairs, List.mem_flatMap, List.mem_finRange, List.mem_map, List.mem_filter,
        decide_eq_true_eq, true_and, Prod.mk.injEq] at hij_mem
      rcases hij_mem with ⟨_, _, hne, rfl, rfl⟩; exact hne.symm
    rw [← Formula.kripkeSatisfies_subst, Formula.subst_deltaIter, Formula.subst_and,
      Formula.subst_var_apply, Formula.subst_var_apply, hσ_p i, hσ_p j,
      canonicalRel_eq_tenseRel hL' hKt', Formula.kripkeSatisfies_deltaIter] at hψ_sat
    rcases hψ_sat with ⟨Ξ, _, hΞ⟩
    rw [← canonicalRel_eq_tenseRel hL' hKt', truth_lemma hL'] at hΞ
    exact hθ_disj i j hij Ξ hΞ
  obtain ⟨hball_fin, hball_card⟩ := hball_fin_card
  have hball_closed : ∀ Δ ∈ ball, ∀ Θ : MaxConsistent L',
      (Δ, Θ) ∈ tenseSharp R₀ → Θ ∈ ball := by
    intro Δ hΔ Θ hΔΘ; by_contra hΘ_not
    let l := hball_fin.toFinset.toList
    have hΘ_not_l : Θ ∉ l := by simpa [l] using hΘ_not
    obtain ⟨θ, hθ_in, hθ_out⟩ := exists_sep_list hL' Θ l hΘ_not_l
    have hΓΘ : (Γ, Θ) ∈ relPow (tenseSharp R₀) (M + 1) :=
      (relPow_succ_right (tenseSharp R₀) M).symm ▸ SetRel.mem_comp.mpr ⟨Δ, hΔ, hΔΘ⟩
    have hsat_succ : (Formula.deltaIter (M + 1) θ).KripkeSatisfies
        (canonicalRel L') (canonicalVal L') Γ := by
      rw [canonicalRel_eq_tenseRel hL' hKt', Formula.kripkeSatisfies_deltaIter]
      refine ⟨Θ, hΓΘ, ?_⟩
      rw [← canonicalRel_eq_tenseRel hL' hKt', truth_lemma hL']; exact hθ_in
    have hmem_succ : Formula.deltaIter (M + 1) θ ∈ Γ.1 := (truth_lemma hL' _ Γ).mp hsat_succ
    have haxD_θ : (Formula.deltaIter (M + 1) θ).imp (Formula.deltaIter M θ) ∈ L' := by
      simpa [axDiam] using hL'.subst_closed haxD (fun _ ↦ θ)
    have hsat_M := (truth_lemma hL' _ Γ).mpr
      (Γ.mp hL' hmem_succ (Γ.subset_of_isNormalLogic hL' haxD_θ))
    rw [canonicalRel_eq_tenseRel hL' hKt', Formula.kripkeSatisfies_deltaIter] at hsat_M
    rcases hsat_M with ⟨Ξ, hΞ_ball, hΞ_sat⟩
    rw [← canonicalRel_eq_tenseRel hL' hKt', truth_lemma hL'] at hΞ_sat
    exact hθ_out Ξ (by simpa [l] using show Ξ ∈ ball from hΞ_ball) hΞ_sat
  have hΓ_ball : Γ ∈ ball :=
    relPow_mono_of_refl (tenseSharp_refl R₀) (Nat.zero_le M) (by simp [SetRel.mem_id])
  let F_Γ : TenseKripkeFrame.{v} :=
    { World := ↥ball, nonempty := ⟨⟨Γ, hΓ_ball⟩⟩
      rel := {q : ↥ball × ↥ball | (q.1.1, q.2.1) ∈ R₀} }
  have hbm : IsKripkeBoundedMorphism (tenseRel F_Γ.rel) (canonicalRel L') Subtype.val := by
    refine ⟨fun i u v huv ↦ ?_, fun i u Ξ huΞ ↦ ?_⟩
    · induction i using fin2_cases
      · rw [tenseRel_zero] at huv; exact huv
      · rw [tenseRel_one, SetRel.mem_inv] at huv
        rw [canonicalRel_one_eq_inv_zero hL' hKt', SetRel.mem_inv]; exact huv
    · have hsharp : (u.1, Ξ) ∈ tenseSharp R₀ := by
        induction i using fin2_cases
        · exact mem_tenseSharp_iff.mpr (Or.inr (Or.inl huΞ))
        · rw [canonicalRel_one_eq_inv_zero hL' hKt', SetRel.mem_inv] at huΞ
          exact mem_tenseSharp_iff.mpr (Or.inr (Or.inr huΞ))
      refine ⟨⟨Ξ, hball_closed u.1 u.2 Ξ hsharp⟩, ?_, rfl⟩
      induction i using fin2_cases
      · rw [tenseRel_zero]; exact huΞ
      · rw [tenseRel_one, SetRel.mem_inv]
        rw [canonicalRel_one_eq_inv_zero hL' hKt', SetRel.mem_inv] at huΞ; exact huΞ
  have hL'_sub : L' ⊆ F_Γ.logic := fun φ hφ ↦ by
    rw [TenseKripkeFrame.mem_logic_iff, TenseKripkeFrame.validOnFrame_iff]
    intro V u
    have hdef : ∀ U : Set F_Γ.World,
        ∃ δ : Formula (Fin 2) P, ∀ v : F_Γ.World, δ ∈ v.1.1 ↔ v ∈ U := fun U ↦ by
      obtain ⟨δ, hδ⟩ := exists_formula_definable_on_finite hL' hball_fin (Subtype.val '' U)
      refine ⟨δ, fun v ↦ ?_⟩
      rw [hδ v.1 v.2]
      exact ⟨fun ⟨w, hw, heq⟩ ↦ Subtype.ext heq ▸ hw, fun hv ↦ ⟨v, hv, rfl⟩⟩
    let σ : P → Formula (Fin 2) P := fun q ↦ (hdef (V q)).choose
    have hsat_can : (φ.subst σ).KripkeSatisfies (canonicalRel L') (canonicalVal L') u.1 :=
      (truth_lemma hL' (φ.subst σ) u.1).mpr
        (u.1.subset_of_isNormalLogic hL' (hL'.subst_closed hφ σ))
    have hsat_sub := (hbm.satisfies_iff (canonicalVal L') u (φ.subst σ)).mpr hsat_can
    rw [TenseKripkeFrame.satisfies_iff]
    have hval_eq : (fun q ↦ (σ q).kripkeTruthSet (tenseRel F_Γ.rel)
        (fun r ↦ Subtype.val ⁻¹' canonicalVal L' r)) = V := by
      ext q v
      rw [Formula.mem_kripkeTruthSet_iff, hbm.satisfies_iff (canonicalVal L') v (σ q),
        truth_lemma hL']
      exact (hdef (V q)).choose_spec v
    exact hval_eq ▸ Formula.kripkeSatisfies_subst.mp hsat_sub
  have hχ_not_F : χ ∉ F_Γ.logic := fun h ↦ by
    have hsat := (TenseKripkeFrame.validOnFrame_iff.mp (TenseKripkeFrame.mem_logic_iff.mp h))
      (fun q ↦ Subtype.val ⁻¹' canonicalVal L' q) ⟨Γ, hΓ_ball⟩
    rw [TenseKripkeFrame.satisfies_iff, hbm.satisfies_iff (canonicalVal L') ⟨Γ, hΓ_ball⟩ χ,
      truth_lemma hL'] at hsat
    exact (Γ.neg_mem_iff hL' χ).mp hχ_neg hsat
  have : Finite F_Γ.World := hball_fin.to_subtype
  have : Fintype F_Γ.World := Fintype.ofFinite F_Γ.World
  let m := Fintype.card F_Γ.World
  have hm_pos : 0 < m := Fintype.card_pos_iff.mpr F_Γ.nonempty
  have hm_le : m ≤ N := by simpa [m, F_Γ, Nat.card_eq_fintype_card] using hball_card
  let k : Fin N := ⟨m - 1, by omega⟩
  have hk_eq : k.1 + 1 = m := by simp [k]; omega
  let e : F_Γ.World ≃ Fin (k.1 + 1) := (Fintype.equivFin F_Γ.World).trans (finCongr hk_eq.symm)
  let c : Cand N := ⟨k, fun a b ↦ decide ((e.symm a, e.symm b) ∈ F_Γ.rel)⟩
  have he_bm : IsKripkeBoundedMorphism (tenseRel F_Γ.rel) (tenseRel c.toFrame.rel) e := by
    refine ⟨fun i u v huv ↦ ?_, fun i u y huy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩⟩
    · induction i using fin2_cases <;>
        simp only [tenseRel_zero, tenseRel_one, SetRel.mem_inv] at huv ⊢
      · change decide ((e.symm (e u), e.symm (e v)) ∈ F_Γ.rel) = true
        rw [decide_eq_true_eq, e.symm_apply_apply, e.symm_apply_apply]; exact huv
      · change decide ((e.symm (e v), e.symm (e u)) ∈ F_Γ.rel) = true
        rw [decide_eq_true_eq, e.symm_apply_apply, e.symm_apply_apply]; exact huv
    · induction i using fin2_cases <;>
        simp only [tenseRel_zero, tenseRel_one, SetRel.mem_inv] at huy ⊢
      · change decide ((e.symm (e u), e.symm y) ∈ F_Γ.rel) = true at huy
        rw [decide_eq_true_eq, e.symm_apply_apply] at huy; exact huy
      · change decide ((e.symm y, e.symm (e u)) ∈ F_Γ.rel) = true at huy
        rw [decide_eq_true_eq, e.symm_apply_apply] at huy; exact huy
  have hes_bm : IsKripkeBoundedMorphism (tenseRel c.toFrame.rel) (tenseRel F_Γ.rel) e.symm := by
    refine ⟨fun i a b hab ↦ ?_, fun i a v hav ↦ ⟨e v, ?_, e.symm_apply_apply v⟩⟩
    · induction i using fin2_cases <;>
        simp only [tenseRel_zero, tenseRel_one, SetRel.mem_inv] at hab ⊢
      · change decide ((e.symm a, e.symm b) ∈ F_Γ.rel) = true at hab
        exact decide_eq_true_eq.mp hab
      · change decide ((e.symm b, e.symm a) ∈ F_Γ.rel) = true at hab
        exact decide_eq_true_eq.mp hab
    · induction i using fin2_cases <;>
        simp only [tenseRel_zero, tenseRel_one, SetRel.mem_inv] at hav ⊢
      · change decide ((e.symm a, e.symm (e v)) ∈ F_Γ.rel) = true
        rw [decide_eq_true_eq, e.symm_apply_apply]; exact hav
      · change decide ((e.symm (e v), e.symm a) ∈ F_Γ.rel) = true
        rw [decide_eq_true_eq, e.symm_apply_apply]; exact hav
  have hlog_eq : (c.toFrame.logic : Set (Formula (Fin 2) P)) = F_Γ.logic := by
    ext φ
    simp only [TenseKripkeFrame.mem_logic_iff, TenseKripkeFrame.validOnFrame_def]
    exact ⟨hes_bm.validOnFrame_of_surjective e.symm.surjective,
      he_bm.validOnFrame_of_surjective e.surjective⟩
  exact ⟨c, hlog_eq.symm ▸ hL'_sub, hlog_eq.symm ▸ hχ_not_F⟩

/-- Every tabular normal extension of a base logic `Base ⊇ K_t` (over an infinite supply of
variables) is finitely axiomatizable over `Base` by a single additional axiom. -/
theorem exists_eq_logicAdd_of_isTabular_base {P : Type v} [Infinite P]
    {Base L : Set (Formula (Fin 2) P)} (hKt : logicKt ⊆ Base) (hBL : Base ⊆ L)
    (hL : IsNormalLogic L) (htab : IsTabular L) :
    ∃ α : Formula (Fin 2) P, L = logicAdd Base α := by
  classical
  rw [isTabular_def] at htab
  rcases htab with ⟨F₀, hF₀_fin, hF₀_log⟩
  have : Fintype F₀.World := Fintype.ofFinite F₀.World
  let N := Nat.card F₀.World
  let M := N - 1
  let pEmb : ℕ ↪ P := Infinite.natEmbedding P
  have haxD_mem : axDiam M (pEmb 0) ∈ L :=
    hF₀_log ▸ axDiam_mem_frame_logic hF₀_fin le_rfl (pEmb 0)
  have haxW_mem : axWidth N M pEmb ∈ L :=
    hF₀_log ▸ axWidth_mem_frame_logic hF₀_fin le_rfl M pEmb
  let refute : Cand N → Formula (Fin 2) P := fun c ↦
    if h : ∃ ψ ∈ L, ψ ∉ c.toFrame.logic then h.choose else .top
  have hrefute_mem : ∀ c : Cand N, refute c ∈ L := fun c ↦ by
    by_cases h : ∃ ψ ∈ L, ψ ∉ c.toFrame.logic
    · simp only [refute, h, ↓reduceDIte]; exact h.choose_spec.1
    · simp only [refute, h, ↓reduceDIte]; exact hL.taut _ fun _ ↦ by simp
  let badCands : List (Cand N) :=
    (Finset.univ : Finset (Cand N)).toList.filter fun c ↦ decide (¬ L ⊆ c.toFrame.logic)
  let α : Formula (Fin 2) P :=
    (axDiam M (pEmb 0)).and ((axWidth N M pEmb).and (Formula.conjList (badCands.map refute)))
  have hα_L : α ∈ L := hL.mem_and_intro haxD_mem (hL.mem_and_intro haxW_mem
    (conjList_mem_logic hL fun ψ hψ ↦ by
      rcases List.mem_map.mp hψ with ⟨c, _, rfl⟩; exact hrefute_mem c))
  refine ⟨α, Set.Subset.antisymm (fun χ hχ ↦ ?_)
    (normalLogicClosure_minimal (Set.insert_subset hα_L hBL) hL)⟩
  by_contra hχ_not
  let L' := logicAdd Base α
  have hL' : IsNormalLogic L' := isNormalLogic_logicAdd Base α
  have hKt' : logicKt ⊆ L' :=
    hKt.trans fun _ h ↦ subset_normalLogicClosure _ (Set.mem_insert_of_mem _ h)
  have hα_L' : α ∈ L' := subset_normalLogicClosure _ (Set.mem_insert _ _)
  have haxD' : axDiam M (pEmb 0) ∈ L' := hL'.mem_and_left hα_L'
  have haxW' : axWidth N M pEmb ∈ L' := hL'.mem_and_left (hL'.mem_and_right hα_L')
  have hconj' : Formula.conjList (badCands.map refute) ∈ L' :=
    hL'.mem_and_right (hL'.mem_and_right hα_L')
  obtain ⟨c, hL'_c, hχ_not_c⟩ :=
    exists_cand_of_canonical_ball hL' hKt' pEmb.injective haxD' haxW' hχ_not
  have hc_bad : c ∈ badCands := by
    simp only [badCands, List.mem_filter, Finset.mem_toList, Finset.mem_univ,
      decide_eq_true_eq, true_and]
    exact fun hsub ↦ hχ_not_c (hsub hχ)
  have href_L' : refute c ∈ L' :=
    mem_of_conjList_mem_logic hL' hconj' (List.mem_map_of_mem hc_bad)
  have href_not_c : refute c ∉ c.toFrame.logic := by
    have hex : ∃ ψ ∈ L, ψ ∉ c.toFrame.logic := ⟨χ, hχ, hχ_not_c⟩
    simp only [refute, hex, ↓reduceDIte]; exact hex.choose_spec.2
  exact href_not_c (hL'_c href_L')

/-- Every tabular normal extension of $\mathbf{K4}_t$ (over an infinite supply of variables)
is finitely axiomatizable over $\mathbf{K4}_t$ by a single additional axiom. -/
theorem exists_eq_logicAdd_of_isTabular {P : Type v} [Infinite P]
    {L : Set (Formula (Fin 2) P)} (hL : IsNormalLogic L) (hK4t : logicK4t ⊆ L)
    (htab : IsTabular L) :
    ∃ α : Formula (Fin 2) P, L = logicAdd logicK4t α :=
  exists_eq_logicAdd_of_isTabular_base logicKt_subset_logicK4t hK4t hL htab

/-- Every consistent normal extension of a tabular logic extending $\mathbf{K}_t$ (over an
infinite supply of variables) is itself tabular. -/
theorem IsConsistentLogic.isTabular_of_isTabular_subset {P : Type v} [Infinite P]
    {L L' : Set (Formula (Fin 2) P)} (hKt : logicKt ⊆ L)
    (htab : IsTabular L) (hL' : IsNormalLogic L') (hsub : L ⊆ L')
    (hcon : IsConsistentLogic L') : IsTabular L' := by
  classical
  rw [isTabular_def] at htab ⊢; rcases htab with ⟨F₀, hF₀_fin, hF₀_log⟩
  have : Fintype F₀.World := Fintype.ofFinite F₀.World
  let N := Nat.card F₀.World
  let M := N - 1
  let pEmb : ℕ ↪ P := Infinite.natEmbedding P
  have haxD' : axDiam M (pEmb 0) ∈ L' :=
    hsub (hF₀_log ▸ axDiam_mem_frame_logic hF₀_fin le_rfl (pEmb 0))
  have haxW' : axWidth N M pEmb ∈ L' :=
    hsub (hF₀_log ▸ axWidth_mem_frame_logic hF₀_fin le_rfl M pEmb)
  have hKt' : logicKt ⊆ L' := hKt.trans hsub
  let goodCands : List (Cand N) :=
    (Finset.univ : Finset (Cand N)).toList.filter fun c ↦ decide (L' ⊆ c.toFrame.logic)
  have hgood_mem (c : Cand N) : c ∈ goodCands ↔ L' ⊆ c.toFrame.logic := by
    simp only [goodCands, List.mem_filter, Finset.mem_toList, Finset.mem_univ,
      decide_eq_true_eq, true_and]
  have hbot_not : Formula.bot ∉ L' := isConsistentLogic_def L' ▸ hcon
  obtain ⟨c₀, hc₀_sub, _⟩ :=
    exists_cand_of_canonical_ball hL' hKt' pEmb.injective haxD' haxW' hbot_not
  have hgood_ne : 0 < goodCands.length := by
    apply List.length_pos_of_ne_nil; intro hnil
    have hc₀_mem : c₀ ∈ goodCands := (hgood_mem c₀).mpr hc₀_sub
    rw [hnil] at hc₀_mem; cases hc₀_mem
  let k := goodCands.length
  let comp : Fin k → TenseKripkeFrame.{0} := fun i ↦ (goodCands[i]).toFrame
  let F_u : TenseKripkeFrame.{0} :=
    { World := Σ i : Fin k, (comp i).World
      nonempty := ⟨⟨⟨0, hgood_ne⟩, Classical.arbitrary (comp ⟨0, hgood_ne⟩).World⟩⟩
      rel := {q : (Σ i : Fin k, (comp i).World) × (Σ i : Fin k, (comp i).World) |
        ∃ h : q.1.1 = q.2.1, (h ▸ q.1.2, q.2.2) ∈ (comp q.2.1).rel} }
  have hF_u_fin : Finite F_u.World := by
    have : ∀ i : Fin k, Finite (comp i).World := fun i ↦ by
      dsimp only [comp, Cand.toFrame]; infer_instance
    dsimp only [F_u]; infer_instance
  have hsat_comp : ∀ (V : P → Set F_u.World) (i : Fin k) (u : (comp i).World)
      (φ : Formula (Fin 2) P),
      F_u.Satisfies V ⟨i, u⟩ φ ↔ (comp i).Satisfies (fun q ↦ {x | ⟨i, x⟩ ∈ V q}) u φ := by
    intro V i u φ; simp only [TenseKripkeFrame.satisfies_iff]
    induction φ generalizing u with
    | bot | var _ => rfl | neg _ ih => simp [ih] | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
    | box j ψ ih =>
      induction j using fin2_cases
      · simp only [Formula.kripkeSatisfies_box, tenseRel_zero]
        refine ⟨fun h v huv ↦ (ih v).mp (h ⟨i, v⟩ ⟨rfl, huv⟩), fun h w hw ↦ ?_⟩
        rcases w with ⟨i', v⟩; rcases hw with ⟨hi, huv⟩; cases hi; exact (ih v).mpr (h v huv)
      · simp only [Formula.kripkeSatisfies_box, tenseRel_one, SetRel.mem_inv]
        refine ⟨fun h v huv ↦ (ih v).mp (h ⟨i, v⟩ ⟨rfl, huv⟩), fun h w hw ↦ ?_⟩
        rcases w with ⟨i', v⟩; rcases hw with ⟨hi, huv⟩; cases hi; exact (ih v).mpr (h v huv)
  refine ⟨F_u, hF_u_fin, Set.Subset.antisymm (fun χ hχ ↦ ?_) (fun φ hφ ↦ ?_)⟩
  · by_contra hχ_not
    obtain ⟨c, hc_sub, hχ_not_c⟩ :=
      exists_cand_of_canonical_ball hL' hKt' pEmb.injective haxD' haxW' hχ_not
    obtain ⟨idx, hidx, hc_eq⟩ := List.mem_iff_getElem.mp ((hgood_mem c).mpr hc_sub)
    let i : Fin k := ⟨idx, hidx⟩
    have hci : comp i = c.toFrame := congrArg Cand.toFrame hc_eq
    have hχ_not_i : χ ∉ (comp i).logic := hci ▸ hχ_not_c
    rw [TenseKripkeFrame.mem_logic_iff, TenseKripkeFrame.validOnFrame_iff] at hχ_not_i
    push Not at hχ_not_i; obtain ⟨V₀, u, hu_not⟩ := hχ_not_i
    let V : P → Set F_u.World := fun q ↦ {w | ∃ x : (comp i).World, w = ⟨i, x⟩ ∧ x ∈ V₀ q}
    have hV_pull : (fun q ↦ {x | ⟨i, x⟩ ∈ V q}) = V₀ := by
      ext q x; constructor
      · rintro ⟨x', hx', hx_mem⟩; cases eq_of_heq (Sigma.mk.inj_iff.mp hx').2; exact hx_mem
      · exact fun hx ↦ ⟨x, rfl, hx⟩
    have hsat_u : F_u.Satisfies V ⟨i, u⟩ χ :=
      (TenseKripkeFrame.validOnFrame_iff.mp (TenseKripkeFrame.mem_logic_iff.mp hχ)) V ⟨i, u⟩
    rw [hsat_comp, hV_pull] at hsat_u; exact hu_not hsat_u
  · rw [TenseKripkeFrame.mem_logic_iff, TenseKripkeFrame.validOnFrame_iff]
    rintro V ⟨i, u⟩; rw [hsat_comp]
    have hi_sub : L' ⊆ (comp i).logic := (hgood_mem _).mp (List.getElem_mem _)
    exact (TenseKripkeFrame.validOnFrame_iff.mp (TenseKripkeFrame.mem_logic_iff.mp (hi_sub hφ)))
      _ u

end TabularFiniteAxiomatizationAndExtensions

end MultiModal
