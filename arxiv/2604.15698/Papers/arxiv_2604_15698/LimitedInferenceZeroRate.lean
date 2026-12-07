module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianfeng Xu, "Rate-Distortion Theory for
   Deductive Sources under Closure Fidelity", arXiv:2604.15698 (v4),
   https://arxiv.org/abs/2604.15698. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15698.ExactZeroRate
public import Papers.arxiv_2604_15698.FiniteStepDefs

import PaperLib.InformationTheory.ChannelCapacity.Converse
import PaperLib.InformationTheory.Entropy.Conditional
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Depth-Limited Core and Zero-Distortion Rate–Depth Laws

Formalization of Sections VI.B (depth-limited core), VI.C (zero-distortion rate–depth laws),
and Appendix A.4 of Jianfeng Xu, *Rate-Distortion Theory for Deductive Sources under Closure
Fidelity* (`arXiv:2604.15698v4`): depth-limited core filtration (`deltaAtomCore`,
`deltaRedundantPart`, `deltaSourceMass`, `deltaCondPMF`), zero-distortion reconstruction sets
(`deltaZeroDistortionSet`, `IsDeltaCoreDisjoint`), and zero-distortion rate–depth laws
(`rateDepthDistortion`, `rateDepthDistortionEReal`, `rateDepthDistortion_zero_eq`, endpoints,
and depth monotonicity).

## Main declarations

- `deltaAtomCore`, `deltaRedundantPart`, `deltaSourceMass`, `deltaCondPMF`,
  `deltaZeroDistortionSet`, `IsDeltaCoreDisjoint`, `rateDepthDistortion`,
  `rateDepthDistortionEReal`, `rateDepthDistortion_zero_eq`, `rateDepthDistortion_zero_zero`,
  `rateDepthDistortion_zero_of_ge_maxDerivationDepth`, `rateDepthDistortion_zero_succ_le`
  (all in `Papers.arxiv_2604_15698`).

## Source correspondence

- Sections VI.B–VI.C (`main.tex:1358-1590`), Definition 6.4 (`main.tex:1358-1382`),
  Theorem 6.1 (Eq. (6.3), `main.tex:1491-1539`), and Appendix A.4 (`main.tex:2699-2842`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset InformationTheory MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2604_15698

/-! ### Section VI.B: Depth-limited irredundant core and filtration -/

section DepthLimitedCore

variable {S : Type*} [DecidableEq S]

/-- The `Δ`-irredundant core `A_Δ := {s ∈ S_O : s ∉ stepClosure F Δ (S_O \ {s})}`. -/
@[expose] def deltaAtomCore (F : FiniteStepClosure S) (Δ : ℕ) (S_O : Finset S) : Finset S :=
  S_O.filter fun s ↦ s ∉ stepClosure F Δ (S_O.erase s)

theorem deltaAtomCore_def (F : FiniteStepClosure S) (Δ : ℕ) (S_O : Finset S) :
    deltaAtomCore F Δ S_O = S_O.filter fun s ↦ s ∉ stepClosure F Δ (S_O.erase s) := rfl

@[grind =]
theorem mem_deltaAtomCore_iff {F : FiniteStepClosure S} {Δ : ℕ} {S_O : Finset S} {s : S} :
    s ∈ deltaAtomCore F Δ S_O ↔ s ∈ S_O ∧ s ∉ stepClosure F Δ (S_O.erase s) := by
  rw [deltaAtomCore_def, mem_filter]

theorem deltaAtomCore_subset (F : FiniteStepClosure S) (Δ : ℕ) (S_O : Finset S) :
    deltaAtomCore F Δ S_O ⊆ S_O := by
  rw [deltaAtomCore_def (F := F)]; exact filter_subset _ _

/-- The `Δ`-redundant part `J_Δ := S_O \ A_Δ` of a knowledge base `S_O`. -/
def deltaRedundantPart (F : FiniteStepClosure S) (Δ : ℕ) (S_O : Finset S) : Finset S :=
  S_O \ deltaAtomCore F Δ S_O

theorem deltaRedundantPart_def (F : FiniteStepClosure S) (Δ : ℕ) (S_O : Finset S) :
    deltaRedundantPart F Δ S_O = S_O \ deltaAtomCore F Δ S_O := by
  cases F; unfold deltaRedundantPart; rfl

@[grind =]
theorem mem_deltaRedundantPart_iff {F : FiniteStepClosure S} {Δ : ℕ} {S_O : Finset S} {s : S} :
    s ∈ deltaRedundantPart F Δ S_O ↔ s ∈ S_O ∧ s ∈ stepClosure F Δ (S_O.erase s) := by
  rw [deltaRedundantPart_def, mem_sdiff, mem_deltaAtomCore_iff, not_and, not_not]
  exact ⟨fun ⟨hs, h⟩ ↦ ⟨hs, h hs⟩, fun ⟨hs, h⟩ ↦ ⟨hs, fun _ ↦ h⟩⟩

theorem deltaRedundantPart_subset (F : FiniteStepClosure S) (Δ : ℕ) (S_O : Finset S) :
    deltaRedundantPart F Δ S_O ⊆ S_O := by
  rw [deltaRedundantPart_def (F := F)]; exact sdiff_subset

@[simp, grind =]
theorem deltaAtomCore_union_deltaRedundantPart (F : FiniteStepClosure S) (Δ : ℕ)
    (S_O : Finset S) :
    deltaAtomCore F Δ S_O ∪ deltaRedundantPart F Δ S_O = S_O := by
  rw [deltaRedundantPart_def]
  exact union_sdiff_of_subset (deltaAtomCore_subset F Δ S_O)

theorem disjoint_deltaAtomCore_deltaRedundantPart (F : FiniteStepClosure S) (Δ : ℕ)
    (S_O : Finset S) :
    Disjoint (deltaAtomCore F Δ S_O) (deltaRedundantPart F Δ S_O) := by
  rw [deltaRedundantPart_def (F := F)]; exact disjoint_sdiff

/-- Source probability mass `P_Δ := P_O(A_Δ)` assigned to `deltaAtomCore F Δ S_O`. -/
def deltaSourceMass (P_O : PMF S) (F : FiniteStepClosure S) (Δ : ℕ) (S_O : Finset S) : ℝ :=
  sourceMass P_O (deltaAtomCore F Δ S_O)

theorem deltaSourceMass_def (P_O : PMF S) (F : FiniteStepClosure S) (Δ : ℕ) (S_O : Finset S) :
    deltaSourceMass P_O F Δ S_O = sourceMass P_O (deltaAtomCore F Δ S_O) := by
  cases F; unfold deltaSourceMass; rfl

/-- Conditional source distribution `π_Δ := condPMF P_O A_Δ` on `deltaAtomCore F Δ S_O`. -/
def deltaCondPMF (P_O : PMF S) (F : FiniteStepClosure S) (Δ : ℕ) (S_O : Finset S) : PMF S :=
  condPMF P_O (deltaAtomCore F Δ S_O)

theorem deltaCondPMF_def (P_O : PMF S) (F : FiniteStepClosure S) (Δ : ℕ) (S_O : Finset S) :
    deltaCondPMF P_O F Δ S_O = condPMF P_O (deltaAtomCore F Δ S_O) := by
  cases F; unfold deltaCondPMF; rfl

/-- Every `Δ`-redundant state `j ∈ deltaRedundantPart F Δ S_O` has zero `Δ`-step closure
distortion against every reconstruction symbol `s_hat : S`. -/
theorem deltaClosureDistortion_eq_zero_of_mem_deltaRedundantPart {F : FiniteStepClosure S}
    {Δ : ℕ} {S_O : Finset S} {j : S} (hj : j ∈ deltaRedundantPart F Δ S_O) (s_hat : S) :
    deltaClosureDistortion F Δ S_O j s_hat = 0 := by
  rw [mem_deltaRedundantPart_iff] at hj
  rw [deltaClosureDistortion_eq_zero_iff]
  intro x hx
  by_cases hxj : x = j
  · subst hxj
    exact stepClosure_monotone_right F Δ (subset_insert s_hat (S_O.erase x)) hj.2
  · exact le_stepClosure F Δ _ (mem_insert_of_mem (mem_erase.mpr ⟨hxj, hx⟩))

/-- At depth `Δ = 0`, the `0`-irredundant core is the full knowledge base `S_O`. -/
@[simp, grind =]
theorem deltaAtomCore_zero (F : FiniteStepClosure S) (S_O : Finset S) :
    deltaAtomCore F 0 S_O = S_O := by
  ext s; simp [mem_deltaAtomCore_iff (F := F)]

@[simp, grind =]
theorem deltaRedundantPart_zero (F : FiniteStepClosure S) (S_O : Finset S) :
    deltaRedundantPart F 0 S_O = ∅ := by
  rw [deltaRedundantPart_def (F := F), deltaAtomCore_zero, sdiff_self, bot_eq_empty]

/-- The `Δ`-irredundant core shrinks monotonically as the inference depth budget increases:
`A_{Δ+1} ⊆ A_Δ`. -/
theorem deltaAtomCore_succ_subset (F : FiniteStepClosure S) (Δ : ℕ) (S_O : Finset S) :
    deltaAtomCore F (Δ + 1) S_O ⊆ deltaAtomCore F Δ S_O := by
  intro s hs
  rw [mem_deltaAtomCore_iff] at hs ⊢
  exact ⟨hs.1, fun h ↦ hs.2 (le_stepClosure_succ F Δ (S_O.erase s) h)⟩

theorem deltaAtomCore_antitone (F : FiniteStepClosure S) (S_O : Finset S) :
    Antitone (fun Δ ↦ deltaAtomCore F Δ S_O) := by
  intro Δ₁ Δ₂ hΔ s hs
  rw [mem_deltaAtomCore_iff] at hs ⊢
  exact ⟨hs.1, fun h ↦ hs.2 (stepClosure_monotone_left F hΔ (S_O.erase s) h)⟩

/-- The essential set `essentialSet F.Cn S_O` is contained in `deltaAtomCore F Δ S_O` at every
finite inference depth `Δ`. -/
theorem essentialSet_subset_deltaAtomCore (F : FiniteStepClosure S) (Δ : ℕ) (S_O : Finset S) :
    essentialSet F.Cn S_O ⊆ deltaAtomCore F Δ S_O := by
  intro s hs
  rw [mem_essentialSet_iff] at hs; rw [mem_deltaAtomCore_iff]
  exact ⟨hs.1, fun h ↦ hs.2 (stepClosure_le_closure F Δ (S_O.erase s) h)⟩

/-- Under the order-robust core identification `atomCore F.Cn S_O order = essentialSet F.Cn S_O`,
the `Δ`-irredundant core stabilizes to `atomCore F.Cn S_O order` for all
`Δ ≥ maxDerivationDepth F S_O order`. -/
theorem deltaAtomCore_eq_atomCore_of_atomCore_eq_essentialSet (F : FiniteStepClosure S)
    {S_O : Finset S} {order : List S}
    (hatom : atomCore F.Cn S_O order = essentialSet F.Cn S_O)
    {Δ : ℕ} (hΔ : maxDerivationDepth F S_O order ≤ Δ) :
    deltaAtomCore F Δ S_O = atomCore F.Cn S_O order := by
  refine Subset.antisymm (fun s hs ↦ ?_)
    (hatom.symm ▸ essentialSet_subset_deltaAtomCore F Δ S_O)
  rw [mem_deltaAtomCore_iff] at hs
  by_contra hnot
  have hsub : atomCore F.Cn S_O order ⊆ S_O.erase s := fun a ha ↦
    mem_erase.mpr ⟨fun has ↦ hnot (has ▸ ha), atomCore_subset F.Cn S_O order ha⟩
  exact hs.2 (stepClosure_monotone_right F Δ hsub (subset_stepClosure_atomCore_of_ge F hΔ hs.1))

/-- When `F.Cn (essentialSet F.Cn S_O) = F.Cn S_O` and `S_O ⊆ order.toFinset`,
`deltaAtomCore F Δ S_O = essentialSet F.Cn S_O` for all `Δ ≥ maxDerivationDepth F S_O order`. -/
theorem deltaAtomCore_eq_essentialSet_of_ge (F : FiniteStepClosure S)
    {S_O : Finset S} {order : List S} (horder : S_O ⊆ order.toFinset)
    (hgen : F.Cn (essentialSet F.Cn S_O) = F.Cn S_O)
    {Δ : ℕ} (hΔ : maxDerivationDepth F S_O order ≤ Δ) :
    deltaAtomCore F Δ S_O = essentialSet F.Cn S_O := by
  have hatom := atomCore_eq_essentialSet_of_closure_eq horder hgen
  rw [deltaAtomCore_eq_atomCore_of_atomCore_eq_essentialSet F hatom hΔ, hatom]

/-- When `F.Cn (essentialSet F.Cn S_O) = F.Cn S_O` and `S_O ⊆ order.toFinset`,
`deltaAtomCore F Δ S_O = atomCore F.Cn S_O order` for all `Δ ≥ maxDerivationDepth F S_O order`. -/
theorem deltaAtomCore_eq_atomCore_of_ge (F : FiniteStepClosure S)
    {S_O : Finset S} {order : List S} (horder : S_O ⊆ order.toFinset)
    (hgen : F.Cn (essentialSet F.Cn S_O) = F.Cn S_O)
    {Δ : ℕ} (hΔ : maxDerivationDepth F S_O order ≤ Δ) :
    deltaAtomCore F Δ S_O = atomCore F.Cn S_O order :=
  deltaAtomCore_eq_atomCore_of_atomCore_eq_essentialSet F
    (atomCore_eq_essentialSet_of_closure_eq horder hgen) hΔ

end DepthLimitedCore

/-! ### Section VI.C (Part 1): Zero-distortion rate–depth–distortion laws -/

section ZeroRateDepthLaws

variable {S : Type*} [DecidableEq S]

/-- Zero-distortion reconstruction set `R_Δ(s)` at inference depth budget `Δ`. -/
def deltaZeroDistortionSet (F : FiniteStepClosure S) (Δ : ℕ) (S_O S_hat : Finset S)
    (s : S) : Finset S :=
  S_hat.filter fun s_hat ↦ deltaClosureDistortion F Δ S_O s s_hat = 0

theorem deltaZeroDistortionSet_def (F : FiniteStepClosure S) (Δ : ℕ) (S_O S_hat : Finset S)
    (s : S) :
    deltaZeroDistortionSet F Δ S_O S_hat s =
      S_hat.filter fun s_hat ↦ deltaClosureDistortion F Δ S_O s s_hat = 0 := by
  cases F; unfold deltaZeroDistortionSet; rfl

@[grind =]
theorem mem_deltaZeroDistortionSet_iff {F : FiniteStepClosure S} {Δ : ℕ}
    {S_O S_hat : Finset S} {s s_hat : S} :
    s_hat ∈ deltaZeroDistortionSet F Δ S_O S_hat s ↔
      s_hat ∈ S_hat ∧ deltaClosureDistortion F Δ S_O s s_hat = 0 := by
  rw [deltaZeroDistortionSet_def, mem_filter]

theorem deltaZeroDistortionSet_subset (F : FiniteStepClosure S) (Δ : ℕ) (S_O S_hat : Finset S)
    (s : S) : deltaZeroDistortionSet F Δ S_O S_hat s ⊆ S_hat := by
  rw [deltaZeroDistortionSet_def (F := F)]; exact filter_subset _ _

theorem self_mem_deltaZeroDistortionSet {F : FiniteStepClosure S} {Δ : ℕ}
    {S_O S_hat : Finset S} {s : S} (hs : s ∈ S_hat) :
    s ∈ deltaZeroDistortionSet F Δ S_O S_hat s :=
  mem_deltaZeroDistortionSet_iff.mpr ⟨hs, deltaClosureDistortion_self F Δ S_O s⟩

/-- Pairwise disjointness of the zero-distortion sets `deltaZeroDistortionSet F Δ S_O S_hat a`
across distinct `Δ`-irredundant core symbols `a ∈ deltaAtomCore F Δ S_O`. -/
def IsDeltaCoreDisjoint (F : FiniteStepClosure S) (Δ : ℕ) (S_O S_hat : Finset S) : Prop :=
  (deltaAtomCore F Δ S_O : Set S).PairwiseDisjoint (deltaZeroDistortionSet F Δ S_O S_hat)

theorem isDeltaCoreDisjoint_def (F : FiniteStepClosure S) (Δ : ℕ) (S_O S_hat : Finset S) :
    IsDeltaCoreDisjoint F Δ S_O S_hat =
      (deltaAtomCore F Δ S_O : Set S).PairwiseDisjoint (deltaZeroDistortionSet F Δ S_O S_hat) := by
  cases F; unfold IsDeltaCoreDisjoint; rfl

@[grind =]
theorem isDeltaCoreDisjoint_iff {F : FiniteStepClosure S} {Δ : ℕ} {S_O S_hat : Finset S} :
    IsDeltaCoreDisjoint F Δ S_O S_hat ↔
      ∀ a₁ ∈ deltaAtomCore F Δ S_O, ∀ a₂ ∈ deltaAtomCore F Δ S_O, a₁ ≠ a₂ →
        Disjoint (deltaZeroDistortionSet F Δ S_O S_hat a₁)
          (deltaZeroDistortionSet F Δ S_O S_hat a₂) := by
  rw [isDeltaCoreDisjoint_def]; rfl

/-- At inference depth `Δ = 0`, `IsDeltaCoreDisjoint F 0 S_O S_hat` holds unconditionally because
each `s ∈ S_O` has at most `{s}` as its zero-distortion reconstruction set. -/
theorem isDeltaCoreDisjoint_zero (F : FiniteStepClosure S) (S_O S_hat : Finset S) :
    IsDeltaCoreDisjoint F 0 S_O S_hat := by
  rw [isDeltaCoreDisjoint_iff, deltaAtomCore_zero]
  intro a₁ ha₁ a₂ ha₂ hne
  rw [Finset.disjoint_left]
  intro s_hat h₁ h₂
  rw [mem_deltaZeroDistortionSet_iff, deltaClosureDistortion_zero_eq_zero_iff F ha₁] at h₁
  rw [mem_deltaZeroDistortionSet_iff, deltaClosureDistortion_zero_eq_zero_iff F ha₂] at h₂
  exact hne (h₁.2.trans h₂.2.symm)

variable [Fintype S]

/-- Single-letter rate–depth–distortion function `R_{\mathrm{sem}}(D, Δ; d_{\Cn}^Δ, P_O)`. -/
def rateDepthDistortion (F : FiniteStepClosure S) (S_O S_hat : Finset S) (P_O : PMF S)
    (Δ : ℕ) (D : ℝ) : ℝ :=
  rateDistortion S_hat (deltaClosureDistortion F Δ S_O) P_O D

theorem rateDepthDistortion_def (F : FiniteStepClosure S) (S_O S_hat : Finset S) (P_O : PMF S)
    (Δ : ℕ) (D : ℝ) :
    rateDepthDistortion F S_O S_hat P_O Δ D =
      rateDistortion S_hat (deltaClosureDistortion F Δ S_O) P_O D := by
  cases F; unfold rateDepthDistortion; rfl

/-- Extended-real rate–depth–distortion function
`R_{\mathrm{sem}}(D, Δ; d_{\Cn}^Δ, P_O) ∈ EReal`. -/
def rateDepthDistortionEReal (F : FiniteStepClosure S) (S_O S_hat : Finset S) (P_O : PMF S)
    (Δ : ℕ) (D : ℝ) : EReal :=
  rateDistortionEReal S_hat (deltaClosureDistortion F Δ S_O) P_O D

theorem rateDepthDistortionEReal_def (F : FiniteStepClosure S) (S_O S_hat : Finset S)
    (P_O : PMF S) (Δ : ℕ) (D : ℝ) :
    rateDepthDistortionEReal F S_O S_hat P_O Δ D =
      rateDistortionEReal S_hat (deltaClosureDistortion F Δ S_O) P_O D := by
  cases F; unfold rateDepthDistortionEReal; rfl

/-- When `deltaSourceMass P_O F Δ S_O = 0`, every test channel has zero expected `Δ`-step closure
distortion under `P_O`. -/
theorem expectedDistortion_deltaClosureDistortion_eq_zero_of_deltaSourceMass_eq_zero
    {F : FiniteStepClosure S} {S_O : Finset S} {P_O : PMF S} {Δ : ℕ}
    (hsupp : P_O.support ⊆ (S_O : Set S))
    (hPΔ : deltaSourceMass P_O F Δ S_O = 0) (W : DiscreteChannel S S) :
    expectedDistortion (deltaClosureDistortion F Δ S_O) P_O W = 0 := by
  rw [expectedDistortion_eq_zero_iff (deltaClosureDistortion_nonneg F Δ S_O)]
  intro s hs s_hat _
  have hs_SO : s ∈ S_O := hsupp ((P_O.mem_support_iff s).mpr hs)
  have hs_notA : s ∉ deltaAtomCore F Δ S_O := fun ha ↦ by
    rw [deltaSourceMass_def, sourceMass_eq_zero_iff] at hPΔ
    exact hs (hPΔ s ha)
  exact deltaClosureDistortion_eq_zero_of_mem_deltaRedundantPart
    (mem_sdiff.mpr ⟨hs_SO, hs_notA⟩) s_hat

/-- When `deltaSourceMass P_O F Δ S_O = 0`, `rateDepthDistortion F S_O S_hat P_O Δ D = 0` for all
distortion thresholds `D : ℝ`. -/
theorem rateDepthDistortion_of_deltaSourceMass_eq_zero {F : FiniteStepClosure S}
    {S_O S_hat : Finset S} {P_O : PMF S} {Δ : ℕ}
    (hsupp : P_O.support ⊆ (S_O : Set S))
    (hPΔ : deltaSourceMass P_O F Δ S_O = 0) (D : ℝ) :
    rateDepthDistortion F S_O S_hat P_O Δ D = 0 := by
  rcases Set.eq_empty_or_nonempty
    (feasibleTestChannels S_hat (deltaClosureDistortion F Δ S_O) P_O D) with he | ⟨W, hW⟩
  · rw [rateDepthDistortion_def, rateDistortion_def, he, Set.image_empty, Real.sInf_empty]
  · rw [mem_feasibleTestChannels_iff] at hW
    have hD : 0 ≤ D :=
      (expectedDistortion_deltaClosureDistortion_eq_zero_of_deltaSourceMass_eq_zero
        hsupp hPΔ W).symm.trans_le hW.2
    obtain ⟨s₀, hs₀⟩ := P_O.support_nonempty
    obtain ⟨s_star, hs_star⟩ := (W s₀).support_nonempty
    have hs_star_hat : s_star ∈ S_hat := hW.1 s₀ ((P_O.mem_support_iff s₀).mp hs₀) hs_star
    let W₀ : DiscreteChannel S S := fun _ ↦ PMF.pure s_star
    have hfeas₀ : W₀ ∈ feasibleTestChannels S_hat (deltaClosureDistortion F Δ S_O) P_O D :=
      mem_feasibleTestChannels_iff.mpr
        ⟨fun _ _ ↦ by simp [W₀, hs_star_hat],
          (expectedDistortion_deltaClosureDistortion_eq_zero_of_deltaSourceMass_eq_zero
            hsupp hPΔ W₀).trans_le hD⟩
    have hI0 : channelMutualInfo P_O W₀ = 0 := by
      have hout : channelOutputPMF P_O W₀ = PMF.pure s_star := by
        ext y; simp [channelOutputPMF_def, W₀]
      simp [channelMutualInfo_def, hout, W₀]
    rw [rateDepthDistortion_def]
    exact le_antisymm ((rateDistortion_le_of_mem hfeas₀).trans_eq hI0)
      (rateDistortion_nonneg S_hat _ P_O D)

/-- Feasibility of the homogenized `Δ`-core identity test channel at distortion `D = 0`. -/
theorem homogenizeChannel_pure_mem_feasibleTestChannels_delta_zero {F : FiniteStepClosure S}
    {S_O S_hat : Finset S} {P_O : PMF S} {Δ : ℕ}
    (hsupp : P_O.support ⊆ (S_O : Set S))
    (hPΔ : 0 < deltaSourceMass P_O F Δ S_O)
    (hA_sub : deltaAtomCore F Δ S_O ⊆ S_hat) :
    homogenizeChannel (deltaAtomCore F Δ S_O) P_O (PMF.pure : DiscreteChannel S S) ∈
      feasibleTestChannels S_hat (deltaClosureDistortion F Δ S_O) P_O 0 := by
  set A_Δ := deltaAtomCore F Δ S_O
  have hPΔ' : 0 < sourceMass P_O A_Δ := by rwa [← deltaSourceMass_def]
  have hout_id : channelOutputPMF (condPMF P_O A_Δ) (PMF.pure : DiscreteChannel S S) =
      condPMF P_O A_Δ := PMF.bind_pure (condPMF P_O A_Δ)
  refine mem_feasibleTestChannels_iff.mpr ⟨fun s _ ↦ ?_, ?_⟩
  · by_cases hsA : s ∈ A_Δ
    · rw [homogenizeChannel_apply_of_mem P_O _ hsA]; simpa using hA_sub hsA
    · rw [homogenizeChannel_apply_of_notMem P_O _ hsA, hout_id]
      exact (support_condPMF_subset hPΔ').trans hA_sub
  · suffices expectedDistortion (deltaClosureDistortion F Δ S_O) P_O
        (homogenizeChannel A_Δ P_O PMF.pure) = 0 by linarith
    rw [expectedDistortion_eq_zero_iff (deltaClosureDistortion_nonneg F Δ S_O)]
    intro s hs s_hat hsh
    by_cases hsA : s ∈ A_Δ
    · rw [homogenizeChannel_apply_of_mem P_O _ hsA] at hsh
      have heq : s_hat = s := by simpa using hsh
      subst heq; exact deltaClosureDistortion_self F Δ S_O s_hat
    · have hs_SO : s ∈ S_O := hsupp ((P_O.mem_support_iff s).mpr hs)
      exact deltaClosureDistortion_eq_zero_of_mem_deltaRedundantPart
        (mem_sdiff.mpr ⟨hs_SO, hsA⟩) s_hat

/-- Zero-distortion rate–depth achievability bound: whenever `deltaAtomCore F Δ S_O ⊆ S_hat`,
`rateDepthDistortion F S_O S_hat P_O Δ 0 ≤ P_Δ H(π_Δ)`. -/
theorem rateDepthDistortion_zero_le {F : FiniteStepClosure S}
    {S_O S_hat : Finset S} {P_O : PMF S} {Δ : ℕ}
    (hsupp : P_O.support ⊆ (S_O : Set S))
    (hA_sub : deltaAtomCore F Δ S_O ⊆ S_hat) :
    rateDepthDistortion F S_O S_hat P_O Δ 0 ≤
      deltaSourceMass P_O F Δ S_O * pmfEntropyBase 2 (deltaCondPMF P_O F Δ S_O) := by
  rcases eq_or_lt_of_le (sourceMass_nonneg P_O (deltaAtomCore F Δ S_O)) with h0 | hPΔ
  · rw [← deltaSourceMass_def] at h0
    rw [← h0, zero_mul, rateDepthDistortion_of_deltaSourceMass_eq_zero hsupp h0.symm 0]
  · rw [← deltaSourceMass_def] at hPΔ
    have hfeas := homogenizeChannel_pure_mem_feasibleTestChannels_delta_zero hsupp hPΔ hA_sub
    have hI_id : channelMutualInfo (deltaCondPMF P_O F Δ S_O) (PMF.pure : DiscreteChannel S S) =
        pmfEntropyBase 2 (deltaCondPMF P_O F Δ S_O) := by
      rw [channelMutualInfo_def,
        show channelOutputPMF (deltaCondPMF P_O F Δ S_O) PMF.pure = deltaCondPMF P_O F Δ S_O from
          PMF.bind_pure _,
        Finset.sum_eq_zero fun s _ ↦ by simp, sub_zero, pmfEntropyBase_def, Nat.cast_ofNat,
        ← pmfShannonEntropyReal_def]
    rw [rateDepthDistortion_def]
    exact (rateDistortion_le_of_mem hfeas).trans_eq
      ((channelMutualInfo_homogenizeChannel (deltaAtomCore F Δ S_O) P_O PMF.pure).trans
        (by rw [← deltaSourceMass_def, ← deltaCondPMF_def, hI_id]))

/-- Exact zero-distortion rate–depth tradeoff: if `deltaAtomCore F Δ S_O ⊆ S_hat` and
`IsDeltaCoreDisjoint F Δ S_O S_hat`, then
`rateDepthDistortion F S_O S_hat P_O Δ 0 = P_Δ H(π_Δ)`. -/
theorem rateDepthDistortion_zero_eq {F : FiniteStepClosure S}
    {S_O S_hat : Finset S} {P_O : PMF S} {Δ : ℕ}
    (hsupp : P_O.support ⊆ (S_O : Set S))
    (hA_sub : deltaAtomCore F Δ S_O ⊆ S_hat)
    (hdisj : IsDeltaCoreDisjoint F Δ S_O S_hat) :
    rateDepthDistortion F S_O S_hat P_O Δ 0 =
      deltaSourceMass P_O F Δ S_O * pmfEntropyBase 2 (deltaCondPMF P_O F Δ S_O) := by
  set A_Δ := deltaAtomCore F Δ S_O
  refine le_antisymm (rateDepthDistortion_zero_le hsupp hA_sub) ?_
  rcases eq_or_lt_of_le (sourceMass_nonneg P_O A_Δ) with h0 | hPΔ
  · rw [deltaSourceMass_def, ← h0, zero_mul, rateDepthDistortion_def]
    exact rateDistortion_nonneg S_hat _ P_O 0
  · have hPΔ' : 0 < deltaSourceMass P_O F Δ S_O := by rwa [deltaSourceMass_def]
    rw [rateDepthDistortion_def, rateDistortion_def]
    refine le_csInf
      ⟨_, _, homogenizeChannel_pure_mem_feasibleTestChannels_delta_zero hsupp hPΔ' hA_sub, rfl⟩ ?_
    rintro _ ⟨W, hW_mem, rfl⟩
    rw [mem_feasibleTestChannels_iff] at hW_mem
    obtain ⟨hW_supp, hW_dist⟩ := hW_mem
    have hW_zero : expectedDistortion (deltaClosureDistortion F Δ S_O) P_O W = 0 :=
      le_antisymm hW_dist
        (expectedDistortion_nonneg (deltaClosureDistortion_nonneg F Δ S_O) P_O W)
    rw [expectedDistortion_eq_zero_iff (deltaClosureDistortion_nonneg F Δ S_O)] at hW_zero
    have hW_R : ∀ a ∈ A_Δ, P_O a ≠ 0 →
        (W a).support ⊆ (deltaZeroDistortionSet F Δ S_O S_hat a : Set S) :=
      fun a _ ha0 s_hat hsh ↦
        mem_deltaZeroDistortionSet_iff.mpr ⟨hW_supp a ha0 hsh, hW_zero a ha0 s_hat hsh⟩
    have hcore := pmfEntropyBase_condPMF_le_channelMutualInfo_of_pairwiseDisjoint
      hPΔ (isDeltaCoreDisjoint_def F Δ S_O S_hat ▸ hdisj) hW_R
    rw [deltaSourceMass_def, deltaCondPMF_def]
    exact (mul_le_mul_of_nonneg_left hcore hPΔ.le).trans
      (mul_channelMutualInfo_condPMF_le P_O A_Δ W)

/-- Under the uniform distribution on `S_O`, when `(deltaAtomCore F Δ S_O).Nonempty`,
`deltaAtomCore F Δ S_O ⊆ S_hat`, and `IsDeltaCoreDisjoint F Δ S_O S_hat`, the exact zero-distortion
rate at depth `Δ` is `(|A_Δ| / |S_O|) * log₂ |A_Δ|`. -/
theorem rateDepthDistortion_zero_uniform {F : FiniteStepClosure S}
    {S_O S_hat : Finset S} {Δ : ℕ}
    (hA_ne : (deltaAtomCore F Δ S_O).Nonempty)
    (hA_sub : deltaAtomCore F Δ S_O ⊆ S_hat)
    (hdisj : IsDeltaCoreDisjoint F Δ S_O S_hat) :
    let hS_O : S_O.Nonempty := hA_ne.mono (deltaAtomCore_subset F Δ S_O)
    rateDepthDistortion F S_O S_hat (uniformOnFinset S_O hS_O) Δ 0 =
      ((deltaAtomCore F Δ S_O).card : ℝ) / (S_O.card : ℝ) *
        Real.logb 2 (deltaAtomCore F Δ S_O).card := by
  intro hS_O
  set A_Δ := deltaAtomCore F Δ S_O
  have hAS : A_Δ ⊆ S_O := deltaAtomCore_subset F Δ S_O
  have hsupp : (uniformOnFinset S_O hS_O).support ⊆ (S_O : Set S) :=
    (support_uniformOnFinset S_O hS_O).subset
  rw [rateDepthDistortion_zero_eq hsupp hA_sub hdisj, deltaSourceMass_def, deltaCondPMF_def,
    condPMF_uniformOnFinset hS_O hA_ne hAS, pmfEntropyBase_two_uniformOnFinset]
  congr 1
  rw [sourceMass_def]
  have hcongr : ∀ s ∈ A_Δ,
      (uniformOnFinset S_O hS_O s).toReal = (S_O.card : ℝ)⁻¹ := fun s hs ↦ by
    rw [toReal_uniformOnFinset_apply]; simp [hAS hs]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- At inference depth `Δ = 0`, for any distortion level `D : ℝ`, `rateDepthDistortion` coincides
with the classical Hamming rate–distortion function `rateDistortion S_hat hammingDistortion P_O D`.
-/
theorem rateDepthDistortion_zero_depth_eq_hamming {F : FiniteStepClosure S}
    {S_O S_hat : Finset S} {P_O : PMF S}
    (hsupp : P_O.support ⊆ (S_O : Set S)) (D : ℝ) :
    rateDepthDistortion F S_O S_hat P_O 0 D =
      rateDistortion S_hat hammingDistortion P_O D := by
  have hexp : ∀ W : DiscreteChannel S S,
      expectedDistortion (deltaClosureDistortion F 0 S_O) P_O W =
        expectedDistortion hammingDistortion P_O W := fun W ↦ by
    rw [expectedDistortion_def, expectedDistortion_def]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hs : P_O s = 0
    · simp [hs]
    · have hs_SO : s ∈ S_O := hsupp ((P_O.mem_support_iff s).mpr hs)
      congr 1
      refine Finset.sum_congr rfl fun s_hat _ ↦ ?_
      rw [deltaClosureDistortion_zero_eq_hammingDistortion F hs_SO s_hat]
  have hfeas : feasibleTestChannels S_hat (deltaClosureDistortion F 0 S_O) P_O D =
      feasibleTestChannels S_hat hammingDistortion P_O D := by
    ext W; simp [feasibleTestChannels_def, hexp W]
  rw [rateDepthDistortion_def, rateDistortion_def, rateDistortion_def, hfeas]

/-- Zero-inference endpoint of the zero-distortion rate–depth function: at `Δ = 0` and `D = 0`,
`rateDepthDistortion F S_O S_hat P_O 0 0 = H(P_O) = rateDistortion S_hat hammingDistortion P_O 0`.
-/
theorem rateDepthDistortion_zero_zero {F : FiniteStepClosure S}
    {S_O S_hat : Finset S} {P_O : PMF S}
    (hsupp : P_O.support ⊆ (S_O : Set S)) (hSO_sub : S_O ⊆ S_hat) :
    rateDepthDistortion F S_O S_hat P_O 0 0 = pmfEntropyBase 2 P_O ∧
      rateDepthDistortion F S_O S_hat P_O 0 0 =
        rateDistortion S_hat hammingDistortion P_O 0 :=
  ⟨(rateDepthDistortion_zero_depth_eq_hamming hsupp 0).trans
    (rateDistortion_zero_hamming_eq hsupp hSO_sub),
   rateDepthDistortion_zero_depth_eq_hamming hsupp 0⟩

/-- Large-depth endpoint of the zero-distortion rate–depth function: for all
`Δ ≥ maxDerivationDepth F S_O order`, under Assumption 6.2 (`atomCore = essentialSet`),
`rateDepthDistortion F S_O S_hat P_O Δ 0` stabilizes to `P_A H(π_A)`. -/
theorem rateDepthDistortion_zero_of_ge_maxDerivationDepth {F : FiniteStepClosure S}
    {S_O S_hat : Finset S} {order : List S} {P_O : PMF S} {Δ : ℕ}
    (hsupp : P_O.support ⊆ (S_O : Set S))
    (hatom : atomCore F.Cn S_O order = essentialSet F.Cn S_O)
    (hΔ : maxDerivationDepth F S_O order ≤ Δ)
    (hA_sub : atomCore F.Cn S_O order ⊆ S_hat)
    (hdisj : IsDeltaCoreDisjoint F Δ S_O S_hat) :
    rateDepthDistortion F S_O S_hat P_O Δ 0 =
      sourceMass P_O (atomCore F.Cn S_O order) *
        pmfEntropyBase 2 (condPMF P_O (atomCore F.Cn S_O order)) := by
  have hcore := deltaAtomCore_eq_atomCore_of_atomCore_eq_essentialSet F hatom hΔ
  rw [rateDepthDistortion_zero_eq hsupp (hcore ▸ hA_sub) hdisj, deltaSourceMass_def,
    deltaCondPMF_def, hcore]

/-- When `IsCoreDisjoint F.Cn S_O S_hat order` also holds and `(atomCore F.Cn S_O order).Nonempty`,
for all `Δ ≥ maxDerivationDepth F S_O order` under Assumption 6.2,
`rateDepthDistortion F S_O S_hat P_O Δ 0 = semanticRateDistortion F.Cn S_O S_hat P_O 0`. -/
theorem rateDepthDistortion_zero_eq_semanticRateDistortion_zero_of_ge {F : FiniteStepClosure S}
    {S_O S_hat : Finset S} {order : List S} {P_O : PMF S} {Δ : ℕ}
    (hsupp : P_O.support ⊆ (S_O : Set S))
    (hatom : atomCore F.Cn S_O order = essentialSet F.Cn S_O)
    (hΔ : maxDerivationDepth F S_O order ≤ Δ)
    (hA_ne : (atomCore F.Cn S_O order).Nonempty)
    (hA_sub : atomCore F.Cn S_O order ⊆ S_hat)
    (hdisj_Δ : IsDeltaCoreDisjoint F Δ S_O S_hat)
    (hdisj : IsCoreDisjoint F.Cn S_O S_hat order) :
    rateDepthDistortion F S_O S_hat P_O Δ 0 =
      semanticRateDistortion F.Cn S_O S_hat P_O 0 := by
  rw [rateDepthDistortion_zero_of_ge_maxDerivationDepth hsupp hatom hΔ hA_sub hdisj_Δ,
    semanticRateDistortion_zero_eq hsupp hA_ne hA_sub hdisj]

/-- Increasing the inference depth budget enlarges the set of feasible test channels at every
distortion threshold `D : ℝ`. -/
theorem feasibleTestChannels_deltaClosureDistortion_mono (F : FiniteStepClosure S)
    (S_O S_hat : Finset S) (P_O : PMF S) (D : ℝ) {Δ₁ Δ₂ : ℕ} (hΔ : Δ₁ ≤ Δ₂) :
    feasibleTestChannels S_hat (deltaClosureDistortion F Δ₁ S_O) P_O D ⊆
      feasibleTestChannels S_hat (deltaClosureDistortion F Δ₂ S_O) P_O D := by
  intro W hW
  rw [mem_feasibleTestChannels_iff] at hW ⊢
  refine ⟨hW.1, le_trans ?_ hW.2⟩
  rw [expectedDistortion_def, expectedDistortion_def]
  refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  refine Finset.sum_le_sum fun s_hat _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  exact deltaClosureDistortion_antitone F S_O s s_hat hΔ

/-- Monotonicity of `rateDepthDistortion` in the inference depth budget `Δ`: whenever the feasible
test-channel set at `Δ₁` is nonempty and `Δ₁ ≤ Δ₂`,
`rateDepthDistortion F S_O S_hat P_O Δ₂ D ≤ rateDepthDistortion F S_O S_hat P_O Δ₁ D`. -/
theorem rateDepthDistortion_le_of_le {F : FiniteStepClosure S}
    {S_O S_hat : Finset S} {P_O : PMF S} {D : ℝ} {Δ₁ Δ₂ : ℕ} (hΔ : Δ₁ ≤ Δ₂)
    (hne : (feasibleTestChannels S_hat (deltaClosureDistortion F Δ₁ S_O) P_O D).Nonempty) :
    rateDepthDistortion F S_O S_hat P_O Δ₂ D ≤
      rateDepthDistortion F S_O S_hat P_O Δ₁ D := by
  rw [rateDepthDistortion_def, rateDepthDistortion_def, rateDistortion_def, rateDistortion_def]
  exact csInf_le_csInf (bddBelow_image_channelMutualInfo P_O _) (hne.image _)
    (Set.image_mono (feasibleTestChannels_deltaClosureDistortion_mono F S_O S_hat P_O D hΔ))

/-- For any distortion threshold `D ≥ 0`, when `P_O.support ⊆ S_O` and `S_O ⊆ S_hat`,
`Δ ↦ rateDepthDistortion F S_O S_hat P_O Δ D` is monotonically non-increasing (`Antitone`). -/
theorem rateDepthDistortion_antitone {F : FiniteStepClosure S}
    {S_O S_hat : Finset S} {P_O : PMF S} {D : ℝ}
    (hsupp : P_O.support ⊆ (S_O : Set S)) (hSO_sub : S_O ⊆ S_hat) (hD : 0 ≤ D) :
    Antitone (fun Δ ↦ rateDepthDistortion F S_O S_hat P_O Δ D) := by
  intro Δ₁ Δ₂ hΔ
  have hne : (feasibleTestChannels S_hat (deltaClosureDistortion F Δ₁ S_O) P_O D).Nonempty := by
    refine ⟨PMF.pure, mem_feasibleTestChannels_iff.mpr ⟨fun s hs ↦ ?_, ?_⟩⟩
    · have hs_SO : s ∈ S_O := hsupp ((P_O.mem_support_iff s).mpr hs)
      simpa using hSO_sub hs_SO
    · have h0 : expectedDistortion (deltaClosureDistortion F Δ₁ S_O) P_O PMF.pure = 0 := by
        rw [expectedDistortion_eq_zero_iff (deltaClosureDistortion_nonneg F Δ₁ S_O)]
        intro s _ s_hat hsh
        rw [show s_hat = s by simpa using hsh]; exact deltaClosureDistortion_self F Δ₁ S_O s
      linarith
  exact rateDepthDistortion_le_of_le hΔ hne

/-- The zero-distortion rate–depth function is monotonically non-increasing in `Δ`:
`rateDepthDistortion F S_O S_hat P_O (Δ + 1) 0 ≤ rateDepthDistortion F S_O S_hat P_O Δ 0`. -/
theorem rateDepthDistortion_zero_succ_le {F : FiniteStepClosure S}
    {S_O S_hat : Finset S} {P_O : PMF S}
    (hsupp : P_O.support ⊆ (S_O : Set S)) (hSO_sub : S_O ⊆ S_hat) (Δ : ℕ) :
    rateDepthDistortion F S_O S_hat P_O (Δ + 1) 0 ≤
      rateDepthDistortion F S_O S_hat P_O Δ 0 :=
  rateDepthDistortion_antitone hsupp hSO_sub le_rfl (Nat.le_succ Δ)

end ZeroRateDepthLaws

end Papers.arxiv_2604_15698

end
