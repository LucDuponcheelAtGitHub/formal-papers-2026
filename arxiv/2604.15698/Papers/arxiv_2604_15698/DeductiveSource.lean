module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianfeng Xu, "Rate-Distortion Theory for
   Deductive Sources under Closure Fidelity", arXiv:2604.15698 (v1),
   https://arxiv.org/abs/2604.15698. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15698.DeductiveSourceDefs

import PaperLib.InformationTheory.ChannelCapacity.Converse
import PaperLib.InformationTheory.Entropy.Conditional
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Deductive Source Model, Irredundant Core, and Closure Distortion

Formalization of Section II and Appendix C (Definition 11.1, Proposition 11.1, Example 11.1) of
Jianfeng Xu, *Rate-Distortion Theory for Deductive Sources under Closure Fidelity*
(`arXiv:2604.15698v1`):

- **Irredundant core properties** (Section II.A, Appendix C):
  Proposition 2.1 (`atomCore_closure_eq`, `notMem_closure_erase_of_mem_atomCore`,
  `atomCore_correct`), Proposition 11.1 (`essentialSet_subset_atomCore`,
  `atomCore_eq_essentialSet_of_closure_eq`).
- **Closure fidelity, closure distortion, and rate–distortion properties** (Section II.B):
  `closureFidelity_eq_one_iff`, `closureDistortion_eq_zero_iff`, Proposition 2.2
  (`closureDistortion_eq_zero_of_mem_redundantPart`), `support_channelOutputPMF_subset_iff`,
  `rateDistortionEReal_eq_coe_of_nonempty`, `DeductiveSource` projection API.
- **Concrete order-dependence example** (Appendix C, Example 11.1): `ExThreeStmt`,
  `exOrderDependenceClosure`, `exOrderDependenceSource`, `exOrderDependence_atomCore_pqr`,
  `exOrderDependence_atomCore_qpr`.

## Main declarations

- `Papers.arxiv_2604_15698.atomCore_closure_eq`,
  `Papers.arxiv_2604_15698.notMem_closure_erase_of_mem_atomCore`,
  `Papers.arxiv_2604_15698.atomCore_correct`,
  `Papers.arxiv_2604_15698.essentialSet_subset_atomCore`,
  `Papers.arxiv_2604_15698.atomCore_eq_essentialSet_of_closure_eq`,
  `Papers.arxiv_2604_15698.closureFidelity_eq_one_iff`,
  `Papers.arxiv_2604_15698.closureDistortion_eq_zero_iff`,
  `Papers.arxiv_2604_15698.closureDistortion_eq_zero_of_mem_redundantPart`,
  `Papers.arxiv_2604_15698.rateDistortion_le_of_mem`,
  `Papers.arxiv_2604_15698.rateDistortionEReal_eq_coe_of_nonempty`,
  `Papers.arxiv_2604_15698.DeductiveSource.atomCore`,
  `Papers.arxiv_2604_15698.DeductiveSource.atomCore_correct`,
  `Papers.arxiv_2604_15698.exOrderDependenceSource`.

## Source correspondence

- Section II (`main.tex:301-650`), Proposition 2.1 (`main.tex:403-448`), Proposition 11.1
  (Appendix C, `main.tex:3396-3449`), and Example 11.1 (Appendix C, `main.tex:3354-3381`).
-/

public section

open scoped BigOperators ENNReal NNReal
open Finset InformationTheory MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2604_15698

/-! ### Section II.A: Irredundant core and essential set theorems -/

section DeductiveSourceModel

variable {S : Type*} [DecidableEq S]

theorem deletionStep_subset (Cn : ClosureOperator (Finset S)) (A : Finset S) (s : S) :
    deletionStep Cn A s ⊆ A := by
  rw [deletionStep_def]; split_ifs <;> [exact erase_subset s A; exact Finset.Subset.rfl]

/-- A single `deletionStep` preserves deductive closure: `Cn (deletionStep Cn A s) = Cn A`. -/
@[simp, grind =]
theorem closure_deletionStep (Cn : ClosureOperator (Finset S)) (A : Finset S) (s : S) :
    Cn (deletionStep Cn A s) = Cn A := by
  rw [deletionStep_def]
  split_ifs with hs
  · refine Subset.antisymm (Cn.monotone (erase_subset s A)) ?_
    have hsub : A ⊆ Cn (A.erase s) := fun x hx ↦ by
      by_cases hxs : x = s
      · exact hxs ▸ hs
      · exact Cn.le_closure (A.erase s) (mem_erase.mpr ⟨hxs, hx⟩)
    exact (Cn.monotone hsub).trans_eq (Cn.idempotent (A.erase s))
  · rfl

theorem atomScan_subset (Cn : ClosureOperator (Finset S)) (A : Finset S) (l : List S) :
    atomScan Cn A l ⊆ A := by
  induction l generalizing A with
  | nil => exact Finset.Subset.rfl
  | cons s l ih => exact (ih (deletionStep Cn A s)).trans (deletionStep_subset Cn A s)

@[simp, grind =]
theorem atomScan_closure_eq (Cn : ClosureOperator (Finset S)) (A : Finset S) (l : List S) :
    Cn (atomScan Cn A l) = Cn A := by
  induction l generalizing A with
  | nil => rfl
  | cons s l ih => rw [atomScan_cons, ih, closure_deletionStep]

/-- If `a ∈ atomScan Cn A l` and `a ∈ l`, then `a ∉ Cn ((atomScan Cn A l).erase a)`. -/
theorem notMem_closure_erase_of_mem_atomScan {Cn : ClosureOperator (Finset S)} {A : Finset S}
    {l : List S} {a : S} (ha : a ∈ atomScan Cn A l) (hal : a ∈ l) :
    a ∉ Cn ((atomScan Cn A l).erase a) := by
  induction l generalizing A with
  | nil => cases hal
  | cons s l ih =>
    rw [atomScan_cons] at ha ⊢
    rcases List.mem_cons.mp hal with rfl | hal'
    · have ha_step : a ∈ deletionStep Cn A a := atomScan_subset Cn (deletionStep Cn A a) l ha
      have hnot : a ∉ Cn (A.erase a) := by
        intro hmem
        simp only [deletionStep_def, hmem, ↓reduceIte] at ha_step
        exact notMem_erase a A ha_step
      have hsub : (atomScan Cn (deletionStep Cn A a) l).erase a ⊆ A.erase a :=
        erase_subset_erase a ((atomScan_subset Cn _ l).trans (deletionStep_subset Cn A a))
      exact fun h ↦ hnot (Cn.monotone hsub h)
    · exact ih ha hal'

theorem atomCore_subset (Cn : ClosureOperator (Finset S)) (S_O : Finset S) (order : List S) :
    atomCore Cn S_O order ⊆ S_O := atomScan_subset Cn S_O order

theorem redundantPart_subset (Cn : ClosureOperator (Finset S)) (S_O : Finset S) (order : List S) :
    redundantPart Cn S_O order ⊆ S_O := sdiff_subset

@[simp, grind =]
theorem atomCore_union_redundantPart (Cn : ClosureOperator (Finset S)) (S_O : Finset S)
    (order : List S) :
    atomCore Cn S_O order ∪ redundantPart Cn S_O order = S_O :=
  union_sdiff_of_subset (atomCore_subset Cn S_O order)

theorem disjoint_atomCore_redundantPart (Cn : ClosureOperator (Finset S)) (S_O : Finset S)
    (order : List S) :
    Disjoint (atomCore Cn S_O order) (redundantPart Cn S_O order) := disjoint_sdiff

/-- **Proposition 2.1(i)**: `\Cn(\Atom(S_O)) = \Cn(S_O)`. -/
@[simp, grind =]
theorem atomCore_closure_eq (Cn : ClosureOperator (Finset S)) (S_O : Finset S) (order : List S) :
    Cn (atomCore Cn S_O order) = Cn S_O := atomScan_closure_eq Cn S_O order

/-- **Proposition 2.1(ii)**: every `a ∈ \Atom(S_O)` is
deductively irredundant, `a ∉ \Cn(\Atom(S_O) \ {a})`, whenever `order` scans all of `S_O`. -/
theorem notMem_closure_erase_of_mem_atomCore {Cn : ClosureOperator (Finset S)} {S_O : Finset S}
    {order : List S} (horder : S_O ⊆ order.toFinset) {a : S}
    (ha : a ∈ atomCore Cn S_O order) :
    a ∉ Cn ((atomCore Cn S_O order).erase a) :=
  notMem_closure_erase_of_mem_atomScan ha
    (List.mem_toFinset.mp (horder (atomCore_subset Cn S_O order ha)))

/-- **Proposition 2.1(i)–(iii)**: combined core correctness
theorem under a canonical scan order `IsCanonicalOrder S_O order`. -/
theorem atomCore_correct {Cn : ClosureOperator (Finset S)} {S_O : Finset S} {order : List S}
    (horder : IsCanonicalOrder S_O order) :
    Cn (atomCore Cn S_O order) = Cn S_O ∧
      (∀ a ∈ atomCore Cn S_O order, a ∉ Cn ((atomCore Cn S_O order).erase a)) ∧
      atomCore Cn S_O order ⊆ S_O :=
  ⟨atomCore_closure_eq Cn S_O order,
    fun _ ha ↦ notMem_closure_erase_of_mem_atomCore
      (subset_toFinset_of_isCanonicalOrder horder) ha,
    atomCore_subset Cn S_O order⟩

theorem essentialSet_subset (Cn : ClosureOperator (Finset S)) (S_O : Finset S) :
    essentialSet Cn S_O ⊆ S_O := filter_subset _ _

/-- **Proposition 11.1(ii)** (Appendix C):
`\Ess(S_O) ⊆ \Atom(S_O)` for every scan order `order`. -/
theorem essentialSet_subset_atomCore (Cn : ClosureOperator (Finset S)) (S_O : Finset S)
    (order : List S) :
    essentialSet Cn S_O ⊆ atomCore Cn S_O order := by
  have hstep : ∀ (A : Finset S) (l : List S),
      A ⊆ S_O → essentialSet Cn S_O ⊆ A → essentialSet Cn S_O ⊆ atomScan Cn A l := by
    intro A l
    induction l generalizing A with
    | nil => intro _ hEA; exact hEA
    | cons s l ih =>
      intro hAS hEA
      refine ih (deletionStep Cn A s) ((deletionStep_subset Cn A s).trans hAS) fun x hx ↦ ?_
      have hxA : x ∈ A := hEA hx
      rw [deletionStep_def]
      split_ifs with hs
      · refine mem_erase.mpr ⟨?_, hxA⟩
        rintro rfl
        exact (mem_essentialSet_iff.mp hx).2 (Cn.monotone (erase_subset_erase x hAS) hs)
      · exact hxA
  exact hstep S_O order Finset.Subset.rfl (essentialSet_subset Cn S_O)

/-- **Proposition 11.1(iii)** (Appendix C): if
`\Cn(\Ess(S_O)) = \Cn(S_O)`, then `\Atom(S_O) = \Ess(S_O)` for every canonical scan order. -/
theorem atomCore_eq_essentialSet_of_closure_eq {Cn : ClosureOperator (Finset S)} {S_O : Finset S}
    {order : List S} (horder : S_O ⊆ order.toFinset)
    (hgen : Cn (essentialSet Cn S_O) = Cn S_O) :
    atomCore Cn S_O order = essentialSet Cn S_O := by
  refine Subset.antisymm (fun s hs ↦ ?_) (essentialSet_subset_atomCore Cn S_O order)
  by_contra hnot
  have hsub : essentialSet Cn S_O ⊆ (atomCore Cn S_O order).erase s := fun x hx ↦
    mem_erase.mpr ⟨fun hxs ↦ hnot (hxs ▸ hx), essentialSet_subset_atomCore Cn S_O order hx⟩
  have hs_mem : s ∈ Cn ((atomCore Cn S_O order).erase s) :=
    Cn.monotone hsub (hgen.symm ▸ Cn.le_closure S_O (atomCore_subset Cn S_O order hs))
  exact notMem_closure_erase_of_mem_atomCore horder hs hs_mem

end DeductiveSourceModel

/-! ### Section II.B: Closure fidelity and single-letter closure distortion -/

noncomputable section

section ClosureFidelityAndDistortion

variable {S : Type*} [DecidableEq S]

theorem closureFidelity_comm (Cn : ClosureOperator (Finset S)) (A B : Finset S) :
    closureFidelity Cn A B = closureFidelity Cn B A := by
  rw [closureFidelity_def, closureFidelity_def, union_comm (Cn A) (Cn B), inter_comm (Cn A) (Cn B)]

theorem closureFidelity_nonneg (Cn : ClosureOperator (Finset S)) (A B : Finset S) :
    0 ≤ closureFidelity Cn A B := by rw [closureFidelity_def]; split_ifs <;> positivity

theorem closureFidelity_le_one (Cn : ClosureOperator (Finset S)) (A B : Finset S) :
    closureFidelity Cn A B ≤ 1 := by
  rw [closureFidelity_def]
  split_ifs with h0
  · exact le_rfl
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))]
    exact Nat.cast_le.mpr (card_le_card inter_subset_union)

@[simp, grind =]
theorem closureFidelity_self (Cn : ClosureOperator (Finset S)) (A : Finset S) :
    closureFidelity Cn A A = 1 := by
  rw [closureFidelity_def, union_self, inter_self]
  split_ifs with h0 <;> [rfl; exact div_self (Nat.cast_ne_zero.mpr h0)]

/-- **Definition 2.4 characterization**:
`\mathsf{F}_{\Cn}(A, B) = 1 ↔ \Cn(A) = \Cn(B)`. -/
@[simp, grind =]
theorem closureFidelity_eq_one_iff (Cn : ClosureOperator (Finset S)) (A B : Finset S) :
    closureFidelity Cn A B = 1 ↔ Cn A = Cn B := by
  rw [closureFidelity_def]
  split_ifs with h0
  · simp only [true_iff]
    have hempty : Cn A ∪ Cn B = ∅ := card_eq_zero.mp h0
    exact (subset_empty.mp (subset_union_left.trans hempty.subset)).trans
      (subset_empty.mp (subset_union_right.trans hempty.subset)).symm
  · rw [div_eq_one_iff_eq (Nat.cast_ne_zero.mpr h0), Nat.cast_inj]
    refine ⟨fun hcard ↦ ?_, fun heq ↦ by rw [heq, inter_self, union_self]⟩
    have heq_set : Cn A ∩ Cn B = Cn A ∪ Cn B :=
      eq_of_subset_of_card_le inter_subset_union hcard.ge
    exact Subset.antisymm
      (subset_union_left.trans (heq_set.symm.subset.trans inter_subset_right))
      (subset_union_right.trans (heq_set.symm.subset.trans inter_subset_left))

theorem closureDistortion_nonneg (Cn : ClosureOperator (Finset S)) (Γ : Finset S)
    (s_o s_hat : S) : 0 ≤ closureDistortion Cn Γ s_o s_hat := by
  rw [closureDistortion_def]
  exact sub_nonneg.mpr (closureFidelity_le_one Cn _ _)

theorem closureDistortion_le_one (Cn : ClosureOperator (Finset S)) (Γ : Finset S)
    (s_o s_hat : S) : closureDistortion Cn Γ s_o s_hat ≤ 1 := by
  rw [closureDistortion_def]
  exact sub_le_self 1 (closureFidelity_nonneg Cn _ _)

@[simp, grind =]
theorem closureDistortion_self (Cn : ClosureOperator (Finset S)) (Γ : Finset S) (s : S) :
    closureDistortion Cn Γ s s = 0 := by rw [closureDistortion_def, closureFidelity_self, sub_self]

/-- Characterization of zero closure distortion. -/
@[simp, grind =]
theorem closureDistortion_eq_zero_iff (Cn : ClosureOperator (Finset S)) (Γ : Finset S)
    (s_o s_hat : S) :
    closureDistortion Cn Γ s_o s_hat = 0 ↔
      Cn (insert s_o (Γ.erase s_o)) = Cn (insert s_hat (Γ.erase s_o)) := by
  rw [closureDistortion_def, sub_eq_zero, eq_comm, closureFidelity_eq_one_iff]

/-- For `s_o ∈ \Gamma`, `d_{\Cn}(s_o, \hat s \mid \Gamma) = 0` iff
`\Cn((\Gamma \setminus \{s_o\}) ∪ \{\hat s\}) = \Cn(\Gamma)`. -/
theorem closureDistortion_eq_zero_iff_of_mem (Cn : ClosureOperator (Finset S)) {Γ : Finset S}
    {s_o : S} (hs_o : s_o ∈ Γ) (s_hat : S) :
    closureDistortion Cn Γ s_o s_hat = 0 ↔ Cn (insert s_hat (Γ.erase s_o)) = Cn Γ := by
  rw [closureDistortion_eq_zero_iff, insert_erase hs_o, eq_comm]

theorem closure_erase_eq_of_mem_redundantPart {Cn : ClosureOperator (Finset S)} {S_O : Finset S}
    {order : List S} {j : S} (hj : j ∈ redundantPart Cn S_O order) :
    Cn (S_O.erase j) = Cn S_O := by
  rw [redundantPart_def, mem_sdiff] at hj
  have hsub : atomCore Cn S_O order ⊆ S_O.erase j := fun a ha ↦
    mem_erase.mpr ⟨fun haj ↦ hj.2 (haj ▸ ha), atomCore_subset Cn S_O order ha⟩
  refine Subset.antisymm (Cn.monotone (erase_subset j S_O)) ?_
  rw [← atomCore_closure_eq Cn S_O order]
  exact Cn.monotone hsub

/-- **Proposition 2.2**: redundant states are zero-distortion free
against every reconstruction symbol `\hat s ∈ \Cn(S_O)`. -/
theorem closureDistortion_eq_zero_of_mem_redundantPart {Cn : ClosureOperator (Finset S)}
    {S_O : Finset S} {order : List S} {j s_hat : S}
    (hj : j ∈ redundantPart Cn S_O order) (hs_hat : s_hat ∈ Cn S_O) :
    closureDistortion Cn S_O j s_hat = 0 := by
  rw [closureDistortion_eq_zero_iff_of_mem Cn (redundantPart_subset Cn S_O order hj)]
  have herase : Cn (S_O.erase j) = Cn S_O := closure_erase_eq_of_mem_redundantPart hj
  have hsub1 : insert s_hat (S_O.erase j) ⊆ Cn (S_O.erase j) := fun x hx ↦ by
    rcases mem_insert.mp hx with rfl | hx'
    · rwa [herase]
    · exact Cn.le_closure (S_O.erase j) hx'
  refine Subset.antisymm
    ((Cn.monotone hsub1).trans_eq ((Cn.idempotent (S_O.erase j)).trans herase)) ?_
  rw [← herase]
  exact Cn.monotone (subset_insert s_hat (S_O.erase j))

end ClosureFidelityAndDistortion

/-! ### Expected distortion and rate–distortion properties -/

section RateDistortionFunction

/-- The row-wise almost-sure support condition `∀ s, P_O s ≠ 0 → (W s).support ⊆ S_hat` is
equivalent to `(channelOutputPMF P_O W).support ⊆ S_hat`. -/
theorem support_channelOutputPMF_subset_iff {S : Type*} (S_hat : Finset S) (P_O : PMF S)
    (W : DiscreteChannel S S) :
    (channelOutputPMF P_O W).support ⊆ (S_hat : Set S) ↔
      ∀ s, P_O s ≠ 0 → (W s).support ⊆ (S_hat : Set S) := by
  simp only [channelOutputPMF_def, PMF.support_bind, Set.iUnion_subset_iff, PMF.mem_support_iff]

variable {S : Type*} [Fintype S]

theorem bddBelow_image_channelMutualInfo (P_O : PMF S) (ℱ : Set (DiscreteChannel S S)) :
    BddBelow ((channelMutualInfo P_O) '' ℱ) :=
  ⟨0, by rintro _ ⟨W, _, rfl⟩; exact channelMutualInfo_nonneg P_O W⟩

theorem rateDistortion_le_of_mem {S_hat : Finset S} {d : S → S → ℝ} {P_O : PMF S} {D : ℝ}
    {W : DiscreteChannel S S} (hW : W ∈ feasibleTestChannels S_hat d P_O D) :
    rateDistortion S_hat d P_O D ≤ channelMutualInfo P_O W := by
  rw [rateDistortion_def]
  exact csInf_le (bddBelow_image_channelMutualInfo P_O _) ⟨W, hW, rfl⟩

theorem rateDistortionEReal_le_of_mem {S_hat : Finset S} {d : S → S → ℝ} {P_O : PMF S} {D : ℝ}
    {W : DiscreteChannel S S} (hW : W ∈ feasibleTestChannels S_hat d P_O D) :
    rateDistortionEReal S_hat d P_O D ≤ (channelMutualInfo P_O W : EReal) := by
  rw [rateDistortionEReal_def]
  exact csInf_le (OrderBot.bddBelow _) ⟨W, hW, rfl⟩

theorem rateDistortion_nonneg (S_hat : Finset S) (d : S → S → ℝ) (P_O : PMF S) (D : ℝ) :
    0 ≤ rateDistortion S_hat d P_O D := by
  rw [rateDistortion_def]
  rcases Set.eq_empty_or_nonempty ((channelMutualInfo P_O) '' feasibleTestChannels S_hat d P_O D)
    with he | hne
  · rw [he, Real.sInf_empty]
  · exact le_csInf hne fun _ ⟨W, _, hW⟩ ↦ hW ▸ channelMutualInfo_nonneg P_O W

theorem rateDistortionEReal_nonneg (S_hat : Finset S) (d : S → S → ℝ) (P_O : PMF S) (D : ℝ) :
    0 ≤ rateDistortionEReal S_hat d P_O D := by
  rw [rateDistortionEReal_def]
  exact le_sInf fun y hy ↦ by
    rcases hy with ⟨W, _, rfl⟩
    exact EReal.coe_nonneg.mpr (channelMutualInfo_nonneg P_O W)

/-- Whenever `feasibleTestChannels S_hat d P_O D` is nonempty, `rateDistortionEReal` agrees with
the coercion of `rateDistortion` to `EReal`. -/
theorem rateDistortionEReal_eq_coe_of_nonempty {S_hat : Finset S} {d : S → S → ℝ} {P_O : PMF S}
    {D : ℝ} (hne : (feasibleTestChannels S_hat d P_O D).Nonempty) :
    rateDistortionEReal S_hat d P_O D = (rateDistortion S_hat d P_O D : EReal) := by
  rw [rateDistortionEReal_def, rateDistortion_def]
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_) (le_csInf (hne.image _) ?_)
  · induction y with
    | bot => exact False.elim (not_lt_bot hy)
    | top => exact le_top
    | coe r =>
      rw [EReal.coe_lt_coe_iff] at hy
      obtain ⟨_, ⟨W, hW, rfl⟩, hWr⟩ := exists_lt_of_csInf_lt (hne.image _) hy
      exact (csInf_le (OrderBot.bddBelow _) (Set.mem_image_of_mem _ hW)).trans
        (EReal.coe_le_coe_iff.mpr hWr.le)
  · rintro _ ⟨W, hW, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (by rw [← rateDistortion_def]; exact rateDistortion_le_of_mem hW)

@[simp]
theorem rateDistortionEReal_eq_top_of_empty {S_hat : Finset S} {d : S → S → ℝ} {P_O : PMF S}
    {D : ℝ} (he : feasibleTestChannels S_hat d P_O D = ∅) :
    rateDistortionEReal S_hat d P_O D = ⊤ := by
  rw [rateDistortionEReal_def, he, Set.image_empty, sInf_empty]

theorem feasibleTestChannels_nonempty_of_rateDistortionEReal_lt {S_hat : Finset S}
    {d : S → S → ℝ} {P_O : PMF S} {D r : ℝ}
    (hlt : rateDistortionEReal S_hat d P_O D < (r : EReal)) :
    (feasibleTestChannels S_hat d P_O D).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  rw [rateDistortionEReal_eq_top_of_empty h] at hlt
  exact not_top_lt hlt

end RateDistortionFunction

/-! ### Projection API on `DeductiveSource` -/

namespace DeductiveSource

variable {S : Type*} [DecidableEq S]

/-- The irredundant core `\Atom(S_O)` of a `DeductiveSource`. -/
def atomCore (src : DeductiveSource S) : Finset S :=
  Papers.arxiv_2604_15698.atomCore src.Cn src.sO src.order

theorem atomCore_def (src : DeductiveSource S) :
    src.atomCore = Papers.arxiv_2604_15698.atomCore src.Cn src.sO src.order := by
  cases src; unfold atomCore; rfl

/-- The redundant part `J = S_O \ \Atom(S_O)` of a `DeductiveSource`. -/
def redundantPart (src : DeductiveSource S) : Finset S :=
  Papers.arxiv_2604_15698.redundantPart src.Cn src.sO src.order

theorem redundantPart_def (src : DeductiveSource S) :
    src.redundantPart = Papers.arxiv_2604_15698.redundantPart src.Cn src.sO src.order := by
  cases src; unfold redundantPart; rfl

/-- The essential set `\Ess(S_O)` of a `DeductiveSource`. -/
def essentialSet (src : DeductiveSource S) : Finset S :=
  Papers.arxiv_2604_15698.essentialSet src.Cn src.sO

theorem essentialSet_def (src : DeductiveSource S) :
    src.essentialSet = Papers.arxiv_2604_15698.essentialSet src.Cn src.sO := by
  cases src; unfold essentialSet; rfl

/-- Single-letter closure distortion `d_{\Cn}(\cdot, \cdot \mid S_O)` of a `DeductiveSource`. -/
def closureDistortion (src : DeductiveSource S) : S → S → ℝ :=
  Papers.arxiv_2604_15698.closureDistortion src.Cn src.sO

theorem closureDistortion_def (src : DeductiveSource S) :
    src.closureDistortion = Papers.arxiv_2604_15698.closureDistortion src.Cn src.sO := by
  cases src; unfold closureDistortion; rfl

/-- Core correctness (**Proposition 2.1**) lifted to a `DeductiveSource`. -/
theorem atomCore_correct (src : DeductiveSource S) :
    src.Cn src.atomCore = src.Cn src.sO ∧
      (∀ a ∈ src.atomCore, a ∉ src.Cn (src.atomCore.erase a)) ∧
      src.atomCore ⊆ src.sO :=
  Papers.arxiv_2604_15698.atomCore_correct src.isCanonicalOrder

/-- Every redundant state of `src : DeductiveSource S` is zero-distortion free against every
statement in `src.Cn src.sO` (**Proposition 2.2**). -/
theorem closureDistortion_eq_zero_of_mem_redundantPart (src : DeductiveSource S) {j s_hat : S}
    (hj : j ∈ src.redundantPart) (hs_hat : s_hat ∈ src.Cn src.sO) :
    src.closureDistortion j s_hat = 0 :=
  Papers.arxiv_2604_15698.closureDistortion_eq_zero_of_mem_redundantPart (Cn := src.Cn) hj hs_hat

/-- Semantic rate–distortion function `R_{\mathrm{sem}}(D; d_{\Cn}, P_O)` of a
`DeductiveSource`. -/
def semanticRateDistortion [Fintype S] (src : DeductiveSource S) (S_hat : Finset S) (D : ℝ) : ℝ :=
  Papers.arxiv_2604_15698.semanticRateDistortion src.Cn src.sO S_hat src.pO D

theorem semanticRateDistortion_def [Fintype S] (src : DeductiveSource S) (S_hat : Finset S)
    (D : ℝ) :
    src.semanticRateDistortion S_hat D =
      Papers.arxiv_2604_15698.semanticRateDistortion src.Cn src.sO S_hat src.pO D := by
  cases src; unfold semanticRateDistortion; rfl

/-- Extended-real semantic rate–distortion function of a `DeductiveSource`. -/
def semanticRateDistortionEReal [Fintype S] (src : DeductiveSource S) (S_hat : Finset S)
    (D : ℝ) : EReal :=
  Papers.arxiv_2604_15698.semanticRateDistortionEReal src.Cn src.sO S_hat src.pO D

theorem semanticRateDistortionEReal_def [Fintype S] (src : DeductiveSource S) (S_hat : Finset S)
    (D : ℝ) :
    src.semanticRateDistortionEReal S_hat D =
      Papers.arxiv_2604_15698.semanticRateDistortionEReal src.Cn src.sO S_hat src.pO D := by
  cases src; unfold semanticRateDistortionEReal; rfl

end DeductiveSource

end

/-! ### Appendix C: Concrete order-dependence example (Example 11.1) -/

section ConcreteOrderDependenceExample

/-- Statement alphabet `{p, q, r} = Fin 3` for Examples 11.1 and 11.2 (Appendix C). -/
abbrev ExThreeStmt : Type := Fin 3

/-- Deductive closure operator for **Example 11.1** (Appendix C), generated by
the mutually derivable rules `p ← q` and `q ← p` on `S_O = {0, 1, 2}` (`p = 0, q = 1, r = 2`). -/
@[expose] def exOrderDependenceClosure : ClosureOperator (Finset ExThreeStmt) where
  toFun Γ := if (0 : ExThreeStmt) ∈ Γ ∨ (1 : ExThreeStmt) ∈ Γ then Γ ∪ {0, 1} else Γ
  monotone' _ _ hsub := by
    dsimp only; split_ifs with h1 h2 h2
    · exact union_subset_union_left hsub
    · exact False.elim (h2 (h1.imp (fun h ↦ hsub h) (fun h ↦ hsub h)))
    · exact hsub.trans subset_union_left
    · exact hsub
  le_closure' Γ := by split_ifs <;> [exact subset_union_left; exact Finset.Subset.rfl]
  idempotent' Γ := by split_ifs with h1 h2 <;> [rw [union_assoc, union_self]; rfl; rfl]

/-- **Example 11.1** (Appendix C): under scan order `[0, 1, 2]` (`p ≺ q ≺ r`),
`p = 0` is deleted and `\Atom(S_O) = {1, 2}` (`{q, r}`). -/
theorem exOrderDependence_atomCore_pqr :
    atomCore exOrderDependenceClosure ({0, 1, 2} : Finset ExThreeStmt) [0, 1, 2] = {1, 2} := by
  decide

/-- **Example 11.1** (Appendix C): under scan order `[1, 0, 2]` (`q ≺ p ≺ r`),
`q = 1` is deleted and `\Atom(S_O) = {0, 2}` (`{p, r}`). -/
theorem exOrderDependence_atomCore_qpr :
    atomCore exOrderDependenceClosure ({0, 1, 2} : Finset ExThreeStmt) [1, 0, 2] = {0, 2} := by
  decide

/-- Instantiation of `DeductiveSource` on **Example 11.1** (Appendix C) with
uniform distribution `PMF.uniformFintype ExThreeStmt` and canonical scan order `[0, 1, 2]`. -/
noncomputable def exOrderDependenceSource : DeductiveSource ExThreeStmt where
  Cn := exOrderDependenceClosure
  sO := {0, 1, 2}
  order := [0, 1, 2]
  isCanonicalOrder := isCanonicalOrder_iff.mpr ⟨by decide, by decide⟩
  pO := PMF.uniformFintype ExThreeStmt
  support_subset := fun s _ ↦ by fin_cases s <;> decide

theorem exOrderDependenceSource_atomCore :
    exOrderDependenceSource.atomCore = ({1, 2} : Finset ExThreeStmt) :=
  exOrderDependence_atomCore_pqr

end ConcreteOrderDependenceExample

end Papers.arxiv_2604_15698

end
