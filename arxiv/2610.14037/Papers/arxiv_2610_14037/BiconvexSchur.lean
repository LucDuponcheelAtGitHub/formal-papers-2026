module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Korsky, "Sharp Antipode-Neighbor
   Bounds in Every Dimension", arXiv:2610.14037v1, https://arxiv.org/abs/2610.14037v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Order.Interval.Finset.Defs

/-!
# Biconvex Schur Estimate

Formalization of the biconvex Schur bound from Section 2 (`\label{sec:biconvex}`, Lemma
`\label{lem:biconvex}`) of Samuel Korsky, "Sharp Antipode-Neighbor Bounds in Every Dimension"
(`arXiv:2610.14037`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2610.14037».IsBiconvexKernel`: Binary kernel on `I × J` whose row and column
  1-sections are order-connected.
* `Papers.«arxiv-2610.14037».kernelSectionCol` and `Papers.«arxiv-2610.14037».kernelSectionRow`:
  Column and row 1-sections of a kernel.
* `Papers.«arxiv-2610.14037».biconvexOp`: Integral-sum operator `T_K c(s) = ∑ a, c a * K s a`.
* `Papers.«arxiv-2610.14037».biconvexOp_sq_integrableOn`: `L²`-integrability of `T_K c` on `I`.
* `Papers.«arxiv-2610.14037».biconvex_schur_sq_le` and
  `Papers.«arxiv-2610.14037».biconvex_schur_norm_le`: Squared and `L²`-norm Schur estimates
  `‖T_K c‖_{L²(I)} ≤ 4 √R ‖c‖_{ℓ²(J)}`.
* `Papers.«arxiv-2610.14037».biconvex_witness_two_by_two`: Concrete `2 × 2` overlapping binary
  kernel on `[0, 1] × Fin 2` illustrating the hypotheses and bound.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_14037

open MeasureTheory Set

section Definitions

/-- A kernel `K : ℝ → J → ℝ` is biconvex on `I : Set ℝ` if on `I × J` it takes values in
`{0, 1}` and all column sections `{s ∈ I | K s a = 1}` and row sections `{a | K s a = 1}`
(for `s ∈ I`) are order-connected intervals. -/
def IsBiconvexKernel {J : Type*} [Preorder J] (I : Set ℝ) (K : ℝ → J → ℝ) : Prop :=
  (∀ s ∈ I, ∀ a : J, K s a = 0 ∨ K s a = 1) ∧
    (∀ a : J, ({s ∈ I | K s a = 1}).OrdConnected) ∧
    (∀ s ∈ I, ({a : J | K s a = 1}).OrdConnected)

/-- Definitional equality for `IsBiconvexKernel`. -/
theorem isBiconvexKernel_def {J : Type*} [Preorder J] (I : Set ℝ) (K : ℝ → J → ℝ) :
    IsBiconvexKernel I K =
      ((∀ s ∈ I, ∀ a : J, K s a = 0 ∨ K s a = 1) ∧
        (∀ a : J, ({s ∈ I | K s a = 1}).OrdConnected) ∧
        (∀ s ∈ I, ({a : J | K s a = 1}).OrdConnected)) :=
  rfl

/-- Characterization of `IsBiconvexKernel`. -/
@[simp, grind =]
theorem isBiconvexKernel_iff {J : Type*} [Preorder J] (I : Set ℝ) (K : ℝ → J → ℝ) :
    IsBiconvexKernel I K ↔
      (∀ s ∈ I, ∀ a : J, K s a = 0 ∨ K s a = 1) ∧
        (∀ a : J, ({s ∈ I | K s a = 1}).OrdConnected) ∧
        (∀ s ∈ I, ({a : J | K s a = 1}).OrdConnected) :=
  Iff.rfl

/-- The column 1-section `{s ∈ I | K s a = 1}` associated to `a : J`. -/
def kernelSectionCol {J : Type*} (I : Set ℝ) (K : ℝ → J → ℝ) (a : J) : Set ℝ :=
  {s ∈ I | K s a = 1}

/-- Definitional equality for `kernelSectionCol`. -/
theorem kernelSectionCol_def {J : Type*} (I : Set ℝ) (K : ℝ → J → ℝ) (a : J) :
    kernelSectionCol I K a = {s ∈ I | K s a = 1} :=
  rfl

/-- Membership characterization for `kernelSectionCol`. -/
@[simp, grind =]
theorem mem_kernelSectionCol {J : Type*} (I : Set ℝ) (K : ℝ → J → ℝ) (a : J) (s : ℝ) :
    s ∈ kernelSectionCol I K a ↔ s ∈ I ∧ K s a = 1 :=
  Iff.rfl

/-- The row 1-section `{a : J | K s a = 1}` associated to `s : ℝ`. -/
def kernelSectionRow {J : Type*} (K : ℝ → J → ℝ) (s : ℝ) : Set J :=
  {a : J | K s a = 1}

/-- Definitional equality for `kernelSectionRow`. -/
theorem kernelSectionRow_def {J : Type*} (K : ℝ → J → ℝ) (s : ℝ) :
    kernelSectionRow K s = {a : J | K s a = 1} :=
  rfl

/-- Membership characterization for `kernelSectionRow`. -/
@[simp, grind =]
theorem mem_kernelSectionRow {J : Type*} (K : ℝ → J → ℝ) (s : ℝ) (a : J) :
    a ∈ kernelSectionRow K s ↔ K s a = 1 :=
  Iff.rfl

/-- The linear operator `T_K c(s) = ∑ a : J, c a * K s a` induced by a kernel `K`. -/
def biconvexOp {J : Type*} [Fintype J] (K : ℝ → J → ℝ) (c : J → ℝ) (s : ℝ) : ℝ :=
  ∑ a : J, c a * K s a

/-- Definitional equality for `biconvexOp`. -/
theorem biconvexOp_def {J : Type*} [Fintype J] (K : ℝ → J → ℝ) (c : J → ℝ) (s : ℝ) :
    biconvexOp K c s = ∑ a : J, c a * K s a :=
  rfl

/-- Evaluation formula for `biconvexOp`. -/
@[simp, grind =]
theorem biconvexOp_apply {J : Type*} [Fintype J] (K : ℝ → J → ℝ) (c : J → ℝ) (s : ℝ) :
    biconvexOp K c s = ∑ a : J, c a * K s a :=
  rfl

end Definitions

section Helpers

private noncomputable def rowFinset {J : Type*} [Fintype J] (K : ℝ → J → ℝ) (s : ℝ) :
    Finset J :=
  let := Classical.propDecidable
  Finset.univ.filter (fun a : J ↦ K s a = 1)

private noncomputable def colDeg {J : Type*} (I : Set ℝ) (K : ℝ → J → ℝ) (a : J) : ℝ :=
  volume.real (kernelSectionCol I K a)

private noncomputable def rowFinsetCol {J : Type*} [Fintype J]
    (I : Set ℝ) (K : ℝ → J → ℝ) (s : ℝ) : Finset J :=
  let := Classical.propDecidable
  Finset.univ.filter (fun a : J ↦ s ∈ kernelSectionCol I K a)

private lemma rowFinset_eq_rowFinsetCol {J : Type*} [Fintype J]
    {I : Set ℝ} {K : ℝ → J → ℝ} {s : ℝ} (hs : s ∈ I) :
    rowFinset K s = rowFinsetCol I K s := by
  classical
  ext a
  simp [rowFinset, rowFinsetCol, hs]

private lemma card_rowFinsetCol_eq_sum {J : Type*} [Fintype J]
    (I : Set ℝ) (K : ℝ → J → ℝ) (s : ℝ) :
    ((rowFinsetCol I K s).card : ℝ) =
      ∑ a : J, (kernelSectionCol I K a).indicator (fun _ ↦ (1 : ℝ)) s := by
  classical
  have h1 : ∀ a : J,
      (kernelSectionCol I K a).indicator (fun _ ↦ (1 : ℝ)) s =
        if s ∈ kernelSectionCol I K a then 1 else 0 := fun a ↦ by
    by_cases h : s ∈ kernelSectionCol I K a <;> simp [h]
  simp_rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, rowFinsetCol]

private lemma measurable_card_rowFinsetCol {J : Type*} [Fintype J] [Preorder J]
    {I : Set ℝ} {K : ℝ → J → ℝ} (hK : IsBiconvexKernel I K) :
    Measurable (fun s ↦ ((rowFinsetCol I K s).card : ℝ)) := by
  simp_rw [card_rowFinsetCol_eq_sum]
  refine Finset.measurable_sum Finset.univ (fun a _ ↦ ?_)
  exact measurable_const.indicator (hK.2.1 a).measurableSet

private lemma kernelSectionCol_subset {J : Type*} (I : Set ℝ) (K : ℝ → J → ℝ) (a : J) :
    kernelSectionCol I K a ⊆ I :=
  fun _ hs ↦ hs.1

private lemma kernelSectionCol_measurableSet {J : Type*} [Preorder J]
    {I : Set ℝ} {K : ℝ → J → ℝ} (hK : IsBiconvexKernel I K) (a : J) :
    MeasurableSet (kernelSectionCol I K a) :=
  (hK.2.1 a).measurableSet

private lemma kernelSectionCol_measure_lt_top {J : Type*}
    {I : Set ℝ} (hIc : IsCompact I) (K : ℝ → J → ℝ) (a : J) :
    volume (kernelSectionCol I K a) < ⊤ :=
  (measure_mono (kernelSectionCol_subset I K a)).trans_lt hIc.measure_lt_top

private lemma colBlockLeft_card_ge {J : Type*} [Fintype J] [LinearOrder J]
    (a : J) (l : ℕ) (hl : l ≤ (Finset.univ.filter (fun b : J ↦ b ≤ a)).card) :
    l ≤ (Finset.univ.filter (fun b : J ↦ b ≤ a ∧
      (Finset.univ.filter (fun c : J ↦ b ≤ c ∧ c ≤ a)).card ≤ l)).card := by
  let L := Finset.univ.filter (fun b : J ↦ b ≤ a)
  let B := Finset.univ.filter (fun b : J ↦ b ≤ a ∧
    (Finset.univ.filter (fun c : J ↦ b ≤ c ∧ c ≤ a)).card ≤ l)
  by_cases hS : (L \ B).Nonempty
  · let b₀ := (L \ B).max' hS
    have hb₀_mem : b₀ ∈ L \ B := Finset.max'_mem (L \ B) hS
    have hb₀_L : b₀ ∈ L := (Finset.mem_sdiff.1 hb₀_mem).1
    have hb₀_le : b₀ ≤ a := (Finset.mem_filter.1 hb₀_L).2
    have hb₀_notB : b₀ ∉ B := (Finset.mem_sdiff.1 hb₀_mem).2
    let I0 := Finset.univ.filter (fun c : J ↦ b₀ ≤ c ∧ c ≤ a)
    have hl_lt : l < I0.card := by
      by_contra hle
      exact hb₀_notB (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb₀_le, not_lt.1 hle⟩)
    have hsub : I0.erase b₀ ⊆ B := by
      intro c hc
      rcases Finset.mem_erase.1 hc with ⟨hne, hc_I0⟩
      rcases (Finset.mem_filter.1 hc_I0).2 with ⟨hb₀c, hca⟩
      have hlt : b₀ < c := lt_of_le_of_ne hb₀c hne.symm
      have hc_notS : c ∉ L \ B := fun hmem ↦
        (Finset.le_max' (L \ B) c hmem).not_gt hlt
      have hc_L : c ∈ L := Finset.mem_filter.2 ⟨Finset.mem_univ _, hca⟩
      by_contra hc_notB
      exact hc_notS (Finset.mem_sdiff.2 ⟨hc_L, hc_notB⟩)
    have hb₀_I0 : b₀ ∈ I0 := Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl, hb₀_le⟩
    have hcard_erase : (I0.erase b₀).card = I0.card - 1 := Finset.card_erase_of_mem hb₀_I0
    have hle_card : (I0.erase b₀).card ≤ B.card := Finset.card_le_card hsub
    exact le_trans (by omega : l ≤ I0.card - 1) (hcard_erase ▸ hle_card)
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hS
    exact hl.trans (Finset.card_le_card hS)

private lemma colBlockRight_card_ge {J : Type*} [Fintype J] [LinearOrder J]
    (a : J) (l : ℕ) (hl : l ≤ (Finset.univ.filter (fun b : J ↦ a ≤ b)).card) :
    l ≤ (Finset.univ.filter (fun b : J ↦ a ≤ b ∧
      (Finset.univ.filter (fun c : J ↦ a ≤ c ∧ c ≤ b)).card ≤ l)).card := by
  let Rset := Finset.univ.filter (fun b : J ↦ a ≤ b)
  let B := Finset.univ.filter (fun b : J ↦ a ≤ b ∧
    (Finset.univ.filter (fun c : J ↦ a ≤ c ∧ c ≤ b)).card ≤ l)
  by_cases hS : (Rset \ B).Nonempty
  · let b₀ := (Rset \ B).min' hS
    have hb₀_mem : b₀ ∈ Rset \ B := Finset.min'_mem (Rset \ B) hS
    have hb₀_R : b₀ ∈ Rset := (Finset.mem_sdiff.1 hb₀_mem).1
    have ha_le : a ≤ b₀ := (Finset.mem_filter.1 hb₀_R).2
    have hb₀_notB : b₀ ∉ B := (Finset.mem_sdiff.1 hb₀_mem).2
    let I0 := Finset.univ.filter (fun c : J ↦ a ≤ c ∧ c ≤ b₀)
    have hl_lt : l < I0.card := by
      by_contra hle
      exact hb₀_notB (Finset.mem_filter.2 ⟨Finset.mem_univ _, ha_le, not_lt.1 hle⟩)
    have hsub : I0.erase b₀ ⊆ B := by
      intro c hc
      rcases Finset.mem_erase.1 hc with ⟨hne, hc_I0⟩
      rcases (Finset.mem_filter.1 hc_I0).2 with ⟨hac, hcb₀⟩
      have hlt : c < b₀ := lt_of_le_of_ne hcb₀ hne
      have hc_notS : c ∉ Rset \ B := fun hmem ↦
        (Finset.min'_le (Rset \ B) c hmem).not_gt hlt
      have hc_R : c ∈ Rset := Finset.mem_filter.2 ⟨Finset.mem_univ _, hac⟩
      by_contra hc_notB
      exact hc_notS (Finset.mem_sdiff.2 ⟨hc_R, hc_notB⟩)
    have hb₀_I0 : b₀ ∈ I0 := Finset.mem_filter.2 ⟨Finset.mem_univ _, ha_le, le_rfl⟩
    have hcard_erase : (I0.erase b₀).card = I0.card - 1 := Finset.card_erase_of_mem hb₀_I0
    have hle_card : (I0.erase b₀).card ≤ B.card := Finset.card_le_card hsub
    exact le_trans (by omega : l ≤ I0.card - 1) (hcard_erase ▸ hle_card)
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hS
    exact hl.trans (Finset.card_le_card hS)

private lemma colBlockLeft_subset_ordConnected {J : Type*} [Fintype J] [LinearOrder J]
    {X : Finset J} (hXo : (X : Set J).OrdConnected) {a : J} (ha : a ∈ X) (l : ℕ)
    (hl : l ≤ (X.filter (fun b : J ↦ b ≤ a)).card) :
    Finset.univ.filter (fun b : J ↦ b ≤ a ∧
      (Finset.univ.filter (fun c : J ↦ b ≤ c ∧ c ≤ a)).card ≤ l) ⊆ X := by
  intro b hb
  rcases Finset.mem_filter.1 hb with ⟨_, hba, hcard⟩
  by_contra hbX
  let I0 := Finset.univ.filter (fun c : J ↦ b ≤ c ∧ c ≤ a)
  have hsub : X.filter (fun c : J ↦ c ≤ a) ⊆ I0.erase b := by
    intro c hc
    rcases Finset.mem_filter.1 hc with ⟨hcX, hca⟩
    have hbc : b < c := by
      by_contra hcb
      have hcb_le : c ≤ b := not_lt.1 hcb
      have hb_Icc : b ∈ Set.Icc c a := ⟨hcb_le, hba⟩
      exact hbX (hXo.out hcX ha hb_Icc)
    exact Finset.mem_erase.2 ⟨hbc.ne', Finset.mem_filter.2 ⟨Finset.mem_univ _, hbc.le, hca⟩⟩
  have hb_I0 : b ∈ I0 := Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl, hba⟩
  have hcard_erase : (I0.erase b).card = I0.card - 1 := Finset.card_erase_of_mem hb_I0
  have hle_card : (X.filter (fun c : J ↦ c ≤ a)).card ≤ (I0.erase b).card :=
    Finset.card_le_card hsub
  have hI0_le : I0.card ≤ l := hcard
  have hI0_pos : 1 ≤ I0.card := Finset.card_pos.2 ⟨b, hb_I0⟩
  omega

private lemma colBlockRight_subset_ordConnected {J : Type*} [Fintype J] [LinearOrder J]
    {X : Finset J} (hXo : (X : Set J).OrdConnected) {a : J} (ha : a ∈ X) (l : ℕ)
    (hl : l ≤ (X.filter (fun b : J ↦ a ≤ b)).card) :
    Finset.univ.filter (fun b : J ↦ a ≤ b ∧
      (Finset.univ.filter (fun c : J ↦ a ≤ c ∧ c ≤ b)).card ≤ l) ⊆ X := by
  intro b hb
  rcases Finset.mem_filter.1 hb with ⟨_, hab, hcard⟩
  by_contra hbX
  let I0 := Finset.univ.filter (fun c : J ↦ a ≤ c ∧ c ≤ b)
  have hsub : X.filter (fun c : J ↦ a ≤ c) ⊆ I0.erase b := by
    intro c hc
    rcases Finset.mem_filter.1 hc with ⟨hcX, hac⟩
    have hcb : c < b := by
      by_contra hbc
      have hbc_le : b ≤ c := not_lt.1 hbc
      have hb_Icc : b ∈ Set.Icc a c := ⟨hab, hbc_le⟩
      exact hbX (hXo.out ha hcX hb_Icc)
    exact Finset.mem_erase.2 ⟨hcb.ne, Finset.mem_filter.2 ⟨Finset.mem_univ _, hac, hcb.le⟩⟩
  have hb_I0 : b ∈ I0 := Finset.mem_filter.2 ⟨Finset.mem_univ _, hab, le_rfl⟩
  have hcard_erase : (I0.erase b).card = I0.card - 1 := Finset.card_erase_of_mem hb_I0
  have hle_card : (X.filter (fun c : J ↦ a ≤ c)).card ≤ (I0.erase b).card :=
    Finset.card_le_card hsub
  have hI0_le : I0.card ≤ l := hcard
  have hI0_pos : 1 ≤ I0.card := Finset.card_pos.2 ⟨b, hb_I0⟩
  omega

private lemma column_tail_le {J : Type*} [Fintype J] [LinearOrder J]
    {I : Set ℝ} (hIc : IsCompact I) (hIo : I.OrdConnected)
    {K : ℝ → J → ℝ} (hK : IsBiconvexKernel I K)
    {R : ℝ} (hR : 0 < R)
    (hrect : ∀ (E : Set ℝ), MeasurableSet E → E ⊆ I → ∀ X : Finset J,
      (∀ s ∈ E, ∀ a ∈ X, K s a = 1) → volume.real E * (X.card : ℝ) ≤ R)
    (a : J) {k : ℕ} (hk : 1 ≤ k) :
    volume.real {s ∈ kernelSectionCol I K a | k ≤ (rowFinset K s).card} ≤
      min (colDeg I K a) (4 * R / k) := by
  let l : ℕ := (k + 1) / 2
  have hl_pos : 1 ≤ l := by omega
  let B_L := Finset.univ.filter (fun b : J ↦ b ≤ a ∧
    (Finset.univ.filter (fun c : J ↦ b ≤ c ∧ c ≤ a)).card ≤ l)
  let B_R := Finset.univ.filter (fun b : J ↦ a ≤ b ∧
    (Finset.univ.filter (fun c : J ↦ a ≤ c ∧ c ≤ b)).card ≤ l)
  let E_L : Set ℝ :=
    if l ≤ (Finset.univ.filter (fun b : J ↦ b ≤ a)).card then
      I ∩ ⋂ b ∈ B_L, kernelSectionCol I K b
    else ∅
  let E_R : Set ℝ :=
    if l ≤ (Finset.univ.filter (fun b : J ↦ a ≤ b)).card then
      I ∩ ⋂ b ∈ B_R, kernelSectionCol I K b
    else ∅
  have hE_L_sub : E_L ⊆ I := by
    dsimp [E_L]
    split_ifs
    · exact Set.inter_subset_left
    · exact Set.empty_subset _
  have hE_R_sub : E_R ⊆ I := by
    dsimp [E_R]
    split_ifs
    · exact Set.inter_subset_left
    · exact Set.empty_subset _
  have hE_L_vol : volume.real E_L ≤ 2 * R / k := by
    dsimp [E_L]
    split_ifs with hL
    · have hrect_L := hrect (I ∩ ⋂ b ∈ B_L, kernelSectionCol I K b)
        (hIo.inter (Set.ordConnected_biInter fun b _ ↦ hK.2.1 b)).measurableSet
        Set.inter_subset_left B_L (fun s hs b hb ↦ (Set.mem_iInter₂.1 hs.2 b hb).2)
      have hcard_L : (l : ℝ) ≤ (B_L.card : ℝ) := Nat.cast_le.2 (colBlockLeft_card_ge a l hL)
      have hk_le : (k : ℝ) ≤ 2 * (l : ℝ) := by
        exact_mod_cast (by omega : k ≤ 2 * l)
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
      have h1 : volume.real (I ∩ ⋂ b ∈ B_L, kernelSectionCol I K b) * l ≤ R :=
        le_trans (mul_le_mul_of_nonneg_left hcard_L measureReal_nonneg) hrect_L
      have h2 : volume.real (I ∩ ⋂ b ∈ B_L, kernelSectionCol I K b) * k ≤ 2 * R := by
        calc volume.real (I ∩ ⋂ b ∈ B_L, kernelSectionCol I K b) * k
            ≤ volume.real (I ∩ ⋂ b ∈ B_L, kernelSectionCol I K b) * (2 * l) :=
              mul_le_mul_of_nonneg_left hk_le measureReal_nonneg
          _ = 2 * (volume.real (I ∩ ⋂ b ∈ B_L, kernelSectionCol I K b) * l) := by ring
          _ ≤ 2 * R := by linarith
      rw [le_div_iff₀ hk_pos]
      exact h2
    · rw [measureReal_empty]
      positivity
  have hE_R_vol : volume.real E_R ≤ 2 * R / k := by
    dsimp [E_R]
    split_ifs with hRset
    · have hrect_R := hrect (I ∩ ⋂ b ∈ B_R, kernelSectionCol I K b)
        (hIo.inter (Set.ordConnected_biInter fun b _ ↦ hK.2.1 b)).measurableSet
        Set.inter_subset_left B_R (fun s hs b hb ↦ (Set.mem_iInter₂.1 hs.2 b hb).2)
      have hcard_R : (l : ℝ) ≤ (B_R.card : ℝ) := Nat.cast_le.2 (colBlockRight_card_ge a l hRset)
      have hk_le : (k : ℝ) ≤ 2 * (l : ℝ) := by
        exact_mod_cast (by omega : k ≤ 2 * l)
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
      have h1 : volume.real (I ∩ ⋂ b ∈ B_R, kernelSectionCol I K b) * l ≤ R :=
        le_trans (mul_le_mul_of_nonneg_left hcard_R measureReal_nonneg) hrect_R
      have h2 : volume.real (I ∩ ⋂ b ∈ B_R, kernelSectionCol I K b) * k ≤ 2 * R := by
        calc volume.real (I ∩ ⋂ b ∈ B_R, kernelSectionCol I K b) * k
            ≤ volume.real (I ∩ ⋂ b ∈ B_R, kernelSectionCol I K b) * (2 * l) :=
              mul_le_mul_of_nonneg_left hk_le measureReal_nonneg
          _ = 2 * (volume.real (I ∩ ⋂ b ∈ B_R, kernelSectionCol I K b) * l) := by ring
          _ ≤ 2 * R := by linarith
      rw [le_div_iff₀ hk_pos]
      exact h2
    · rw [measureReal_empty]
      positivity
  have hsub : {s ∈ kernelSectionCol I K a | k ≤ (rowFinset K s).card} ⊆ E_L ∪ E_R := by
    intro s hs
    rcases hs with ⟨⟨hsI, hKsa⟩, hcard⟩
    let X := rowFinset K s
    have haX : a ∈ X := by
      classical
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hKsa⟩
    have hXo : (X : Set J).OrdConnected := by
      have hrow_eq : (X : Set J) = {b : J | K s b = 1} := by
        classical
        ext b
        simp [X, rowFinset]
      rw [hrow_eq]
      exact hK.2.2 s hsI
    have hX_split : X.card ≤ (X.filter (fun b ↦ b ≤ a)).card +
        (X.filter (fun b ↦ a ≤ b)).card := by
      calc X.card = (X.filter (fun b ↦ b ≤ a) ∪ X.filter (fun b ↦ a ≤ b)).card := by
            congr 1
            ext b
            simp only [Finset.mem_union, Finset.mem_filter]
            exact ⟨fun hb ↦ by rcases le_total b a with h | h <;> tauto,
              fun h ↦ by rcases h with h | h <;> exact h.1⟩
        _ ≤ _ := Finset.card_union_le _ _
    have hcases : l ≤ (X.filter (fun b ↦ b ≤ a)).card ∨
        l ≤ (X.filter (fun b ↦ a ≤ b)).card := by
      change k ≤ X.card at hcard
      omega
    rcases hcases with hL | hRcase
    · left
      have hL_univ : l ≤ (Finset.univ.filter (fun b : J ↦ b ≤ a)).card :=
        hL.trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _)))
      have hB_sub : B_L ⊆ X := colBlockLeft_subset_ordConnected hXo haX l hL
      dsimp [E_L]
      rw [ite_eq_left hL_univ]
      refine ⟨hsI, Set.mem_iInter₂.2 fun b hb ↦ ⟨hsI, ?_⟩⟩
      have hbX := hB_sub hb
      classical
      exact (Finset.mem_filter.1 hbX).2
    · right
      have hR_univ : l ≤ (Finset.univ.filter (fun b : J ↦ a ≤ b)).card :=
        hRcase.trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _)))
      have hB_sub : B_R ⊆ X := colBlockRight_subset_ordConnected hXo haX l hRcase
      dsimp [E_R]
      rw [ite_eq_left hR_univ]
      refine ⟨hsI, Set.mem_iInter₂.2 fun b hb ↦ ⟨hsI, ?_⟩⟩
      have hbX := hB_sub hb
      classical
      exact (Finset.mem_filter.1 hbX).2
  refine le_min ?_ ?_
  · exact measureReal_mono (fun s hs ↦ hs.1) (kernelSectionCol_measure_lt_top hIc K a).ne
  · have hE_L_lt : volume E_L < ⊤ := (measure_mono hE_L_sub).trans_lt hIc.measure_lt_top
    have hE_R_lt : volume E_R < ⊤ := (measure_mono hE_R_sub).trans_lt hIc.measure_lt_top
    have h_union_lt : volume (E_L ∪ E_R) < ⊤ :=
      (measure_union_le E_L E_R).trans_lt (ENNReal.add_lt_top.2 ⟨hE_L_lt, hE_R_lt⟩)
    have h1 : volume.real {s ∈ kernelSectionCol I K a | k ≤ (rowFinset K s).card} ≤
        volume.real (E_L ∪ E_R) :=
      measureReal_mono hsub h_union_lt.ne
    have h2 : volume.real (E_L ∪ E_R) ≤ volume.real E_L + volume.real E_R := by
      simpa [measureReal_def, ← ENNReal.toReal_add hE_L_lt.ne hE_R_lt.ne] using
        ENNReal.toReal_mono (ENNReal.add_lt_top.2 ⟨hE_L_lt, hE_R_lt⟩).ne
          (measure_union_le E_L E_R)
    have h3 : volume.real E_L + volume.real E_R ≤ 2 * R / k + 2 * R / k :=
      add_le_add hE_L_vol hE_R_vol
    have h4 : (2 * R / (k : ℝ) + 2 * R / k) = 4 * R / k := by ring
    exact h1.trans (h2.trans (h3.trans_eq h4))

private lemma colDeg_split {J : Type*} [Preorder J]
    {I : Set ℝ} (hIc : IsCompact I) {K : ℝ → J → ℝ} (hK : IsBiconvexKernel I K)
    (a : J) (s : ℝ) :
    colDeg I K a =
      volume.real (kernelSectionCol I K a ∩ Set.Iio s) +
        volume.real (kernelSectionCol I K a ∩ Set.Ioi s) := by
  let Ia := kernelSectionCol I K a
  have hIa_lt : volume Ia < ⊤ := kernelSectionCol_measure_lt_top hIc K a
  have hIa_L_lt : volume (Ia ∩ Set.Iio s) < ⊤ :=
    (measure_mono Set.inter_subset_left).trans_lt hIa_lt
  have hIa_R_lt : volume (Ia ∩ Set.Ioi s) < ⊤ :=
    (measure_mono Set.inter_subset_left).trans_lt hIa_lt
  have hdiff : Ia \ {s} = (Ia ∩ Set.Iio s) ∪ (Ia ∩ Set.Ioi s) := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
      Set.mem_Iio, Set.mem_Ioi]
    constructor
    · rintro ⟨hx, hne⟩
      rcases lt_trichotomy x s with hlt | heq | hgt
      · exact Or.inl ⟨hx, hlt⟩
      · exact (hne heq).elim
      · exact Or.inr ⟨hx, hgt⟩
    · rintro (⟨hx, hlt⟩ | ⟨hx, hgt⟩)
      · exact ⟨hx, hlt.ne⟩
      · exact ⟨hx, hgt.ne'⟩
  have hdisj : Disjoint (Ia ∩ Set.Iio s) (Ia ∩ Set.Ioi s) :=
    Set.disjoint_left.2 fun x hx1 hx2 ↦ lt_asymm hx1.2 hx2.2
  have hmeas_R : MeasurableSet (Ia ∩ Set.Ioi s) :=
    (kernelSectionCol_measurableSet hK a).inter measurableSet_Ioi
  have hvol_diff : volume (Ia \ {s}) = volume Ia :=
    measure_sdiff_null (measure_singleton s)
  have hvol_eq : volume Ia = volume (Ia ∩ Set.Iio s) + volume (Ia ∩ Set.Ioi s) := by
    rw [← hvol_diff, hdiff, measure_union hdisj hmeas_R]
  simpa [colDeg, Ia, measureReal_def] using
    (congrArg ENNReal.toReal hvol_eq).trans (ENNReal.toReal_add hIa_L_lt.ne hIa_R_lt.ne)

private lemma row_tail_le_aux {J : Type*} [Fintype J] [LinearOrder J]
    {I : Set ℝ} (hIc : IsCompact I) {K : ℝ → J → ℝ} (hK : IsBiconvexKernel I K)
    {R : ℝ} (hR : 0 < R)
    (hrect : ∀ (E : Set ℝ), MeasurableSet E → E ⊆ I → ∀ X : Finset J,
      (∀ s ∈ E, ∀ a ∈ X, K s a = 1) → volume.real E * (X.card : ℝ) ≤ R)
    {s : ℝ} (hs : s ∈ I) {r r' : ℝ} (hr' : 0 < r') (hr'r : r' < r) :
    (((rowFinset K s).filter (fun a : J ↦ r ≤ colDeg I K a)).card : ℝ) * r' ≤ 4 * R := by
  classical
  let X := (rowFinset K s).filter (fun a : J ↦ r ≤ colDeg I K a)
  let EL := Set.Ioo (s - r' / 2) s
  let ER := Set.Ioo s (s + r' / 2)
  let XL := X.filter (fun a : J ↦ EL ⊆ kernelSectionCol I K a)
  let XR := X \ XL
  have hL_sub : ∀ a ∈ XL, ∀ t ∈ EL, K t a = 1 ∧ t ∈ I := fun a ha t ht ↦ by
    have hmem := (Finset.mem_filter.1 ha).2 ht
    exact ⟨hmem.2, hmem.1⟩
  have hR_sub : ∀ a ∈ XR, ∀ t ∈ ER, K t a = 1 ∧ t ∈ I := fun a ha t ht ↦ by
    have haX : a ∈ X := (Finset.mem_sdiff.1 ha).1
    have ha_not_XL : a ∉ XL := (Finset.mem_sdiff.1 ha).2
    have ha_not_EL : ¬ (EL ⊆ kernelSectionCol I K a) := fun hsub ↦
      ha_not_XL (Finset.mem_filter.2 ⟨haX, hsub⟩)
    have ha_row : a ∈ rowFinset K s := (Finset.mem_filter.1 haX).1
    have ha_deg : r ≤ colDeg I K a := (Finset.mem_filter.1 haX).2
    have hs_col : s ∈ kernelSectionCol I K a := ⟨hs, (Finset.mem_filter.1 ha_row).2⟩
    have hL_lt : volume.real (kernelSectionCol I K a ∩ Set.Iio s) < r / 2 := by
      by_contra hL_ge
      apply ha_not_EL
      intro x hx
      by_contra hx_not
      have hsub_x : kernelSectionCol I K a ∩ Set.Iio s ⊆ Set.Ioo x s := by
        intro y hy
        refine ⟨?_, hy.2⟩
        by_contra hyx
        have hxy : y ≤ x := not_lt.1 hyx
        exact hx_not ((hK.2.1 a).out hy.1 hs_col ⟨hxy, hx.2.le⟩)
      have hL_bound : volume.real (kernelSectionCol I K a ∩ Set.Iio s) ≤ s - x := by
        have hvol_Ioo : volume (Set.Ioo x s) < ⊤ := by simp [Real.volume_Ioo]
        simpa [Real.volume_real_Ioo_of_le hx.2.le] using measureReal_mono hsub_x hvol_Ioo.ne
      have hx_gt : s - r' / 2 < x := hx.1
      have hL_ge' : r / 2 ≤ volume.real (kernelSectionCol I K a ∩ Set.Iio s) := not_lt.1 hL_ge
      linarith
    have hR_ge : r / 2 ≤ volume.real (kernelSectionCol I K a ∩ Set.Ioi s) := by
      have hsplit := colDeg_split hIc hK a s
      linarith
    have hER_sub : ER ⊆ kernelSectionCol I K a := by
      intro x hx
      by_contra hx_not
      have hsub_x : kernelSectionCol I K a ∩ Set.Ioi s ⊆ Set.Ioo s x := by
        intro y hy
        refine ⟨hy.2, ?_⟩
        by_contra hxy
        have hyx : x ≤ y := not_lt.1 hxy
        exact hx_not ((hK.2.1 a).out hs_col hy.1 ⟨hx.1.le, hyx⟩)
      have hR_bound : volume.real (kernelSectionCol I K a ∩ Set.Ioi s) ≤ x - s := by
        have hvol_Ioo : volume (Set.Ioo s x) < ⊤ := by simp [Real.volume_Ioo]
        simpa [Real.volume_real_Ioo_of_le hx.1.le] using measureReal_mono hsub_x hvol_Ioo.ne
      have hx_lt : x < s + r' / 2 := hx.2
      linarith
    have hmem := hER_sub ht
    exact ⟨hmem.2, hmem.1⟩
  have hXL_bound : (XL.card : ℝ) * (r' / 2) ≤ R := by
    by_cases hne : XL.Nonempty
    · obtain ⟨a₀, ha₀⟩ := hne
      have hEL_sub_I : EL ⊆ I := fun t ht ↦ (hL_sub a₀ ha₀ t ht).2
      have hrect_L := hrect EL measurableSet_Ioo hEL_sub_I XL (fun t ht a ha ↦ (hL_sub a ha t ht).1)
      have hvol_EL : volume.real EL = r' / 2 := by
        dsimp [EL]
        rw [Real.volume_real_Ioo_of_le (by linarith)]
        ring
      rwa [hvol_EL, mul_comm] at hrect_L
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [hne, hR.le]
  have hXR_bound : (XR.card : ℝ) * (r' / 2) ≤ R := by
    by_cases hne : XR.Nonempty
    · obtain ⟨a₀, ha₀⟩ := hne
      have hER_sub_I : ER ⊆ I := fun t ht ↦ (hR_sub a₀ ha₀ t ht).2
      have hrect_R := hrect ER measurableSet_Ioo hER_sub_I XR (fun t ht a ha ↦ (hR_sub a ha t ht).1)
      have hvol_ER : volume.real ER = r' / 2 := by
        dsimp [ER]
        rw [Real.volume_real_Ioo_of_le (by linarith)]
        ring
      rwa [hvol_ER, mul_comm] at hrect_R
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [hne, hR.le]
  have hcard_eq : X.card = XL.card + XR.card := by
    have hsub : XL ⊆ X := Finset.filter_subset _ _
    have hsum : (X \ XL).card + XL.card = X.card := Finset.card_sdiff_add_card_eq_card hsub
    change XR.card + XL.card = X.card at hsum
    omega
  have hcast : (X.card : ℝ) = (XL.card : ℝ) + (XR.card : ℝ) := by exact_mod_cast hcard_eq
  nlinarith

private lemma row_tail_le {J : Type*} [Fintype J] [LinearOrder J]
    {I : Set ℝ} (hIc : IsCompact I) {K : ℝ → J → ℝ} (hK : IsBiconvexKernel I K)
    {R : ℝ} (hR : 0 < R)
    (hrect : ∀ (E : Set ℝ), MeasurableSet E → E ⊆ I → ∀ X : Finset J,
      (∀ s ∈ E, ∀ a ∈ X, K s a = 1) → volume.real E * (X.card : ℝ) ≤ R)
    {s : ℝ} (hs : s ∈ I) {r : ℝ} (hr : 0 < r) :
    (((rowFinset K s).filter (fun a : J ↦ r ≤ colDeg I K a)).card : ℝ) ≤
      min ((rowFinset K s).card : ℝ) (4 * R / r) := by
  refine le_min ?_ ?_
  · exact Nat.cast_le.2 (Finset.card_filter_le _ _)
  · let X := (rowFinset K s).filter (fun a : J ↦ r ≤ colDeg I K a)
    rw [le_div_iff₀ hr]
    by_cases hzero : X.card = 0
    · rw [hzero, Nat.cast_zero, zero_mul]
      linarith
    · have hcard_pos : (0 : ℝ) < X.card := Nat.cast_pos.2 (Nat.pos_of_ne_zero hzero)
      by_contra hlt
      have hgt : 4 * R < r * (X.card : ℝ) := by linarith [not_le.1 hlt]
      have hdiv_lt : 4 * R / (X.card : ℝ) < r := (div_lt_iff₀ hcard_pos).2 hgt
      let r' := (4 * R / (X.card : ℝ) + r) / 2
      have hr'_pos : 0 < r' := by positivity
      have hr'_lt : r' < r := by dsimp [r']; linarith
      have hr'_gt : 4 * R / (X.card : ℝ) < r' := by dsimp [r']; linarith
      have hmul := row_tail_le_aux hIc hK hR hrect hs hr'_pos hr'_lt
      have hle_div : r' ≤ 4 * R / (X.card : ℝ) := (le_div_iff₀ hcard_pos).2 (by
        rw [mul_comm]; exact hmul)
      linarith

private lemma layercake_min_bound {g : ℝ → ℝ} {M R : ℝ} (hM : 0 ≤ M) (hR : 0 < R)
    (hg_nn : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ g t)
    (hg_M : ∀ t ∈ Set.Ioi (0 : ℝ), g t ≤ M)
    (hg_tail : ∀ t ∈ Set.Ioi (0 : ℝ), g t ≤ 4 * R / t ^ 2)
    (hg_int : IntegrableOn g (Set.Ioi 0)) :
    ∫ t in Set.Ioi (0 : ℝ), g t ≤ 4 * Real.sqrt (R * M) := by
  rcases eq_or_lt_of_le hM with rfl | hM_pos
  · have hzero : ∫ t in Set.Ioi (0 : ℝ), g t = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
      exact le_antisymm (hg_M t ht) (hg_nn t ht)
    rw [hzero]
    positivity
  · let c : ℝ := Real.sqrt (4 * R / M)
    have hc_pos : 0 < c := Real.sqrt_pos.2 (div_pos (mul_pos (by norm_num) hR) hM_pos)
    have hsplit_set : Set.Ioi (0 : ℝ) = Set.Ioc 0 c ∪ Set.Ioi c :=
      (Set.Ioc_union_Ioi_eq_Ioi hc_pos.le).symm
    have h_int_L : IntegrableOn g (Set.Ioc 0 c) :=
      hg_int.mono_set Set.Ioc_subset_Ioi_self
    have h_int_R : IntegrableOn g (Set.Ioi c) :=
      hg_int.mono_set (Set.Ioi_subset_Ioi hc_pos.le)
    have h_split_int :
        ∫ t in Set.Ioi (0 : ℝ), g t =
          (∫ t in Set.Ioc 0 c, g t) + ∫ t in Set.Ioi c, g t := by
      rw [hsplit_set, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi h_int_L
        h_int_R]
    have hL_le : ∫ t in Set.Ioc 0 c, g t ≤ c * M := by
      have hconst_int : IntegrableOn (fun _ : ℝ ↦ M) (Set.Ioc 0 c) :=
        integrableOn_const (by simp [Real.volume_Ioc])
      have hmono := setIntegral_mono_on h_int_L hconst_int measurableSet_Ioc
        (fun t ht ↦ hg_M t (Set.Ioc_subset_Ioi_self ht))
      simpa [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hc_pos.le] using hmono
    have hR_le : ∫ t in Set.Ioi c, g t ≤ 4 * R * c⁻¹ := by
      have hrpow_int : IntegrableOn (fun t : ℝ ↦ 4 * R * t ^ (-2 : ℝ)) (Set.Ioi c) :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hc_pos).const_mul (4 * R)
      have hmono : ∫ t in Set.Ioi c, g t ≤ ∫ t in Set.Ioi c, 4 * R * t ^ (-2 : ℝ) := by
        refine setIntegral_mono_on h_int_R hrpow_int measurableSet_Ioi (fun t ht ↦ ?_)
        have ht_pos : 0 < t := hc_pos.trans ht
        have htail := hg_tail t ht_pos
        have hrpow_eq : 4 * R / t ^ 2 = 4 * R * t ^ (-2 : ℝ) := by
          rw [Real.rpow_neg ht_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast, div_eq_mul_inv]
        rwa [← hrpow_eq]
      have hint_eval : ∫ t in Set.Ioi c, 4 * R * t ^ (-2 : ℝ) = 4 * R * c⁻¹ := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hc_pos]
        have hpow : c ^ ((-2 : ℝ) + 1) = c⁻¹ := by
          norm_num [Real.rpow_neg_one]
        rw [hpow]
        ring
      exact hmono.trans_eq hint_eval
    have halg : c * M + 4 * R * c⁻¹ = 4 * Real.sqrt (R * M) := by
      have hc_eq : c = 2 * Real.sqrt R / Real.sqrt M := by
        dsimp [c]
        rw [Real.sqrt_div (by positivity), show (4 * R : ℝ) = 2 ^ 2 * R by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
      have hM_sq : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt hM_pos.le
      have hR_sq : Real.sqrt R * Real.sqrt R = R := Real.mul_self_sqrt hR.le
      have hRM : Real.sqrt (R * M) = Real.sqrt R * Real.sqrt M := Real.sqrt_mul hR.le M
      have hsqrtM_ne : Real.sqrt M ≠ 0 := (Real.sqrt_pos.2 hM_pos).ne'
      have hsqrtR_ne : Real.sqrt R ≠ 0 := (Real.sqrt_pos.2 hR).ne'
      rw [hc_eq, hRM]
      field_simp
      nlinarith [hM_sq, hR_sq]
    linarith

private lemma first_schur_bound {J : Type*} [Fintype J] [LinearOrder J]
    {I : Set ℝ} (hIc : IsCompact I) (hIo : I.OrdConnected)
    {K : ℝ → J → ℝ} (hK : IsBiconvexKernel I K)
    {R : ℝ} (hR : 0 < R)
    (hrect : ∀ (E : Set ℝ), MeasurableSet E → E ⊆ I → ∀ X : Finset J,
      (∀ s ∈ E, ∀ a ∈ X, K s a = 1) → volume.real E * (X.card : ℝ) ≤ R)
    (a : J) :
    ∫ s in kernelSectionCol I K a, Real.sqrt ((rowFinset K s).card : ℝ) ≤
      4 * Real.sqrt (R * colDeg I K a) := by
  let Ia := kernelSectionCol I K a
  let f : ℝ → ℝ := fun s ↦ Real.sqrt ((rowFinsetCol I K s).card : ℝ)
  have hf_meas : Measurable f := (measurable_card_rowFinsetCol hK).sqrt
  have hμ_lt : volume Ia < ⊤ := kernelSectionCol_measure_lt_top hIc K a
  have hf_int : IntegrableOn f Ia := by
    refine IntegrableOn.of_bound hμ_lt hf_meas.aestronglyMeasurable
      (Real.sqrt (Fintype.card J : ℝ)) (Filter.Eventually.of_forall fun s ↦ ?_)
    have hnn : 0 ≤ f s := Real.sqrt_nonneg _
    rw [Real.norm_of_nonneg hnn]
    exact Real.sqrt_le_sqrt (Nat.cast_le.2 (Finset.card_le_univ _))
  have h_eq_f :
      ∫ s in Ia, Real.sqrt ((rowFinset K s).card : ℝ) = ∫ s in Ia, f s := by
    refine setIntegral_congr_fun (kernelSectionCol_measurableSet hK a) (fun s hs ↦ ?_)
    rw [rowFinset_eq_rowFinsetCol hs.1]
  have hlayer :
      ∫ s in Ia, f s =
        ∫ t in Set.Ioi (0 : ℝ), (volume.restrict Ia).real {s | t < f s} :=
    hf_int.integral_eq_integral_meas_lt (Filter.Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
  let g : ℝ → ℝ := fun t ↦ (volume.restrict Ia).real {s | t < f s}
  have hg_meas_lt : ∀ t : ℝ, MeasurableSet {s | t < f s} := fun t ↦ hf_meas measurableSet_Ioi
  have hg_eq : ∀ t : ℝ, g t = volume.real ({s | t < f s} ∩ Ia) := fun t ↦ by
    dsimp [g]
    simp only [measureReal_def, Measure.restrict_apply (hg_meas_lt t)]
  have hg_nn : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ g t := fun _ _ ↦ measureReal_nonneg
  have hg_M : ∀ t ∈ Set.Ioi (0 : ℝ), g t ≤ colDeg I K a := fun t _ ↦ by
    rw [hg_eq t]
    exact measureReal_mono Set.inter_subset_right hμ_lt.ne
  have hg_tail : ∀ t ∈ Set.Ioi (0 : ℝ), g t ≤ 4 * R / t ^ 2 := fun t ht ↦ by
    have ht_pos : 0 < t := ht
    let k : ℕ := Nat.floor (t ^ 2) + 1
    have hk_pos : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
    have hk_gt : t ^ 2 < (k : ℝ) := by
      simpa [k] using Nat.lt_floor_add_one (t ^ 2)
    have hsub : {s | t < f s} ∩ Ia ⊆
        {s ∈ Ia | k ≤ (rowFinset K s).card} := by
      intro s hs
      rcases hs with ⟨htf, hsIa⟩
      refine ⟨hsIa, ?_⟩
      have htsq : t ^ 2 < ((rowFinsetCol I K s).card : ℝ) := by
        have := (Real.lt_sqrt ht_pos.le).1 htf
        linarith
      have hlt_nat : Nat.floor (t ^ 2) < (rowFinsetCol I K s).card :=
        (Nat.floor_lt (sq_nonneg t)).2 htsq
      rw [rowFinset_eq_rowFinsetCol hsIa.1]
      exact hlt_nat
    have hle1 : g t ≤ volume.real {s ∈ Ia | k ≤ (rowFinset K s).card} := by
      rw [hg_eq t]
      have h_rhs_lt : volume {s ∈ Ia | k ≤ (rowFinset K s).card} < ⊤ :=
        (measure_mono (Set.sep_subset Ia _)).trans_lt hμ_lt
      exact measureReal_mono hsub h_rhs_lt.ne
    have hcol := column_tail_le hIc hIo hK hR hrect a hk_pos
    have hle2 : volume.real {s ∈ Ia | k ≤ (rowFinset K s).card} ≤ 4 * R / k :=
      hcol.trans (min_le_right _ _)
    have hle3 : 4 * R / (k : ℝ) ≤ 4 * R / t ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos ht_pos) hk_gt.le
    exact hle1.trans (hle2.trans hle3)
  have hg_int : IntegrableOn g (Set.Ioi 0) := by
    let C : ℝ := Real.sqrt (Fintype.card J : ℝ) + 1
    have hC_pos : 0 < C := by positivity
    have hg_meas : Measurable g := by
      refine Measurable.ennreal_toReal ?_
      exact Antitone.measurable fun t₁ t₂ hle ↦
        measure_mono fun s hs ↦ lt_of_le_of_lt hle hs
    have hg_int_L : IntegrableOn g (Set.Ioc 0 C) := by
      refine IntegrableOn.of_bound measure_Ioc_lt_top hg_meas.aestronglyMeasurable
        (colDeg I K a) (Filter.Eventually.of_forall fun t ↦ ?_)
      have hnn : 0 ≤ g t := measureReal_nonneg
      rw [Real.norm_of_nonneg hnn, hg_eq t]
      exact measureReal_mono Set.inter_subset_right hμ_lt.ne
    have hg_int_R : IntegrableOn g (Set.Ioi C) := by
      refine integrableOn_zero.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
      have h_empty : {s | t < f s} = ∅ := by
        ext s
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        have hle : f s ≤ Real.sqrt (Fintype.card J : ℝ) :=
          Real.sqrt_le_sqrt (Nat.cast_le.2 (Finset.card_le_univ _))
        have hC_lt : C < t := ht
        linarith
      simp [g, h_empty]
    rw [← Set.Ioc_union_Ioi_eq_Ioi hC_pos.le]
    exact hg_int_L.union hg_int_R
  rw [h_eq_f, hlayer]
  exact layercake_min_bound measureReal_nonneg hR hg_nn hg_M hg_tail hg_int

private lemma indicator_Iio_integral_Ioi {x : ℝ} (hx : 0 ≤ x) :
    ∫ t in Set.Ioi (0 : ℝ), (Set.Iio x).indicator (fun _ ↦ (1 : ℝ)) t = x := by
  rw [setIntegral_indicator measurableSet_Iio, Set.Ioi_inter_Iio, setIntegral_const, smul_eq_mul,
    mul_one, Real.volume_real_Ioo_of_le hx, sub_zero]

private lemma second_schur_bound {J : Type*} [Fintype J] [LinearOrder J]
    {I : Set ℝ} (hIc : IsCompact I) {K : ℝ → J → ℝ} (hK : IsBiconvexKernel I K)
    {R : ℝ} (hR : 0 < R)
    (hrect : ∀ (E : Set ℝ), MeasurableSet E → E ⊆ I → ∀ X : Finset J,
      (∀ s ∈ E, ∀ a ∈ X, K s a = 1) → volume.real E * (X.card : ℝ) ≤ R)
    {s : ℝ} (hs : s ∈ I) :
    ∑ a ∈ rowFinset K s, Real.sqrt (colDeg I K a) ≤
      4 * Real.sqrt (R * (rowFinset K s).card) := by
  let Js := rowFinset K s
  let ind : J → ℝ → ℝ := fun a t ↦ (Set.Iio (Real.sqrt (colDeg I K a))).indicator (fun _ ↦ 1) t
  have hind_int : ∀ a ∈ Js, IntegrableOn (ind a) (Set.Ioi 0) := fun a _ ↦ by
    refine (integrableOn_indicator_iff measurableSet_Iio.nullMeasurableSet).2 ?_
    rw [Set.Iio_inter_Ioi]
    exact integrableOn_const (by simp [Real.volume_Ioo])
  let g : ℝ → ℝ := fun t ↦ ((Js.filter (fun a : J ↦ t < Real.sqrt (colDeg I K a))).card : ℝ)
  have hg_eq_sum : g = fun t ↦ ∑ a ∈ Js, ind a t := by
    ext t
    dsimp [g, ind]
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases h : t < Real.sqrt (colDeg I K a)
    · simp [h]
    · simp [h]
  have hsum_eq : ∑ a ∈ Js, Real.sqrt (colDeg I K a) = ∫ t in Set.Ioi (0 : ℝ), g t := by
    rw [hg_eq_sum, integral_finsetSum Js hind_int]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    exact (indicator_Iio_integral_Ioi (Real.sqrt_nonneg _)).symm
  have hg_int : IntegrableOn g (Set.Ioi 0) := by
    rw [hg_eq_sum]
    exact integrable_finsetSum Js hind_int
  have hg_nn : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ g t := fun _ _ ↦ Nat.cast_nonneg _
  have hg_M : ∀ t ∈ Set.Ioi (0 : ℝ), g t ≤ (Js.card : ℝ) := fun _ _ ↦
    Nat.cast_le.2 (Finset.card_filter_le _ _)
  have hg_tail : ∀ t ∈ Set.Ioi (0 : ℝ), g t ≤ 4 * R / t ^ 2 := fun t ht ↦ by
    have ht_pos : 0 < t := ht
    have hsub : Js.filter (fun a : J ↦ t < Real.sqrt (colDeg I K a)) ⊆
        Js.filter (fun a : J ↦ t ^ 2 ≤ colDeg I K a) := by
      intro a ha
      rcases Finset.mem_filter.1 ha with ⟨haJs, hlt⟩
      exact Finset.mem_filter.2 ⟨haJs, ((Real.lt_sqrt ht_pos.le).1 hlt).le⟩
    have hcard_le : g t ≤ ((Js.filter (fun a : J ↦ t ^ 2 ≤ colDeg I K a)).card : ℝ) :=
      Nat.cast_le.2 (Finset.card_le_card hsub)
    have hrow := row_tail_le hIc hK hR hrect hs (sq_pos_of_pos ht_pos)
    exact hcard_le.trans (hrow.trans (min_le_right _ _))
  rw [hsum_eq]
  exact layercake_min_bound (Nat.cast_nonneg _) hR hg_nn hg_M hg_tail hg_int

private lemma weighted_pointwise_bound {J : Type*} [Fintype J] [LinearOrder J]
    {I : Set ℝ} (hIc : IsCompact I) {K : ℝ → J → ℝ} (hK : IsBiconvexKernel I K)
    {R : ℝ} (hR : 0 < R)
    (hrect : ∀ (E : Set ℝ), MeasurableSet E → E ⊆ I → ∀ X : Finset J,
      (∀ s ∈ E, ∀ a ∈ X, K s a = 1) → volume.real E * (X.card : ℝ) ≤ R)
    (c : J → ℝ)
    (J_pos : Finset J) (hJ_pos : J_pos = Finset.univ.filter (fun a : J ↦ 0 < colDeg I K a))
    {s : ℝ} (hs : s ∈ I) (hs_pos : ∀ a ∈ rowFinset K s, a ∈ J_pos) :
    (biconvexOp K c s) ^ 2 ≤
      4 * Real.sqrt R *
        ∑ a ∈ J_pos,
          (kernelSectionCol I K a).indicator
            (fun t ↦ (c a) ^ 2 / Real.sqrt (colDeg I K a) *
              Real.sqrt ((rowFinsetCol I K t).card : ℝ)) s := by
  let Js := rowFinset K s
  have hOp_eq : biconvexOp K c s = ∑ a ∈ Js, c a := by
    rw [biconvexOp_apply]
    have h_ite : ∀ a : J, c a * K s a = if a ∈ Js then c a else 0 := fun a ↦ by
      by_cases ha : a ∈ Js
      · have h1 : K s a = 1 := (Finset.mem_filter.1 ha).2
        rw [h1, mul_one, ite_eq_left ha]
      · have h01 := hK.1 s hs a
        have h0 : K s a = 0 := h01.resolve_right fun h1 ↦
          ha (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩)
        rw [h0, mul_zero, ite_eq_right ha]
    simp_rw [h_ite, ← Finset.sum_filter]
    congr 1
    ext a
    simp
  have hsum_eq_col :
      ∑ a ∈ J_pos,
        (kernelSectionCol I K a).indicator
          (fun t ↦ (c a) ^ 2 / Real.sqrt (colDeg I K a) *
            Real.sqrt ((rowFinsetCol I K t).card : ℝ)) s =
        ∑ a ∈ Js, (c a) ^ 2 * (Real.sqrt (Js.card : ℝ) / Real.sqrt (colDeg I K a)) := by
    have h_ind : ∀ a ∈ J_pos,
        (kernelSectionCol I K a).indicator
          (fun t ↦ (c a) ^ 2 / Real.sqrt (colDeg I K a) *
            Real.sqrt ((rowFinsetCol I K t).card : ℝ)) s =
          if a ∈ Js then
            (c a) ^ 2 * (Real.sqrt (Js.card : ℝ) / Real.sqrt (colDeg I K a))
          else 0 := fun a _ ↦ by
      by_cases ha : a ∈ Js
      · have hs_mem : s ∈ kernelSectionCol I K a := ⟨hs, (Finset.mem_filter.1 ha).2⟩
        rw [Set.indicator_of_mem hs_mem, ite_eq_left ha, ← rowFinset_eq_rowFinsetCol hs]
        change c a ^ 2 / Real.sqrt (colDeg I K a) * Real.sqrt (Js.card : ℝ) =
          c a ^ 2 * (Real.sqrt (Js.card : ℝ) / Real.sqrt (colDeg I K a))
        ring
      · have hs_not : s ∉ kernelSectionCol I K a := fun hmem ↦
          ha (Finset.mem_filter.2 ⟨Finset.mem_univ _, hmem.2⟩)
        rw [Set.indicator_of_notMem hs_not, ite_eq_right ha]
    rw [Finset.sum_congr rfl h_ind, ← Finset.sum_filter]
    have hfilt : J_pos.filter (fun a ↦ a ∈ Js) = Js := by
      ext a
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact hs_pos a
    rw [hfilt]
  rw [hsum_eq_col]
  by_cases hJs_empty : Js = ∅
  · rw [hOp_eq, hJs_empty]
    simp
  · have hJs_pos : 0 < Js.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hJs_empty)
    have hn_pos : (0 : ℝ) < Js.card := Nat.cast_pos.2 hJs_pos
    have hsqn_pos : 0 < Real.sqrt (Js.card : ℝ) := Real.sqrt_pos.2 hn_pos
    let u : J → ℝ := fun a ↦ c a * Real.sqrt (Real.sqrt (Js.card : ℝ) / Real.sqrt (colDeg I K a))
    let v : J → ℝ := fun a ↦ Real.sqrt (Real.sqrt (colDeg I K a) / Real.sqrt (Js.card : ℝ))
    have huv : ∀ a ∈ Js, u a * v a = c a := fun a ha ↦ by
      have ha_pos_mem := hs_pos a ha
      rw [hJ_pos] at ha_pos_mem
      have hd_pos : 0 < colDeg I K a := (Finset.mem_filter.1 ha_pos_mem).2
      have hsqd_pos : 0 < Real.sqrt (colDeg I K a) := Real.sqrt_pos.2 hd_pos
      dsimp [u, v]
      rw [mul_assoc, ← Real.sqrt_mul (div_nonneg hsqn_pos.le hsqd_pos.le),
        div_mul_div_cancel₀ hsqd_pos.ne', div_self hsqn_pos.ne', Real.sqrt_one, mul_one]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Js u v
    have h_lhs : (∑ a ∈ Js, u a * v a) ^ 2 = (biconvexOp K c s) ^ 2 := by
      rw [hOp_eq, Finset.sum_congr rfl huv]
    have h_u2 : ∑ a ∈ Js, u a ^ 2 =
        ∑ a ∈ Js, (c a) ^ 2 * (Real.sqrt (Js.card : ℝ) / Real.sqrt (colDeg I K a)) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      dsimp [u]
      rw [mul_pow, Real.sq_sqrt (div_nonneg hsqn_pos.le (Real.sqrt_nonneg _))]
    have h_v2 : ∑ a ∈ Js, v a ^ 2 ≤ 4 * Real.sqrt R := by
      have hv_eq : ∑ a ∈ Js, v a ^ 2 = (∑ a ∈ Js, Real.sqrt (colDeg I K a)) /
          Real.sqrt (Js.card : ℝ) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        dsimp [v]
        rw [Real.sq_sqrt (div_nonneg (Real.sqrt_nonneg _) hsqn_pos.le)]
      rw [hv_eq]
      have hsec := second_schur_bound hIc hK hR hrect hs
      rw [Real.sqrt_mul hR.le] at hsec
      rw [div_le_iff₀ hsqn_pos]
      linarith
    have hu_nn : 0 ≤ ∑ a ∈ Js, u a ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [← h_lhs]
    calc (∑ a ∈ Js, u a * v a) ^ 2
        ≤ (∑ a ∈ Js, u a ^ 2) * ∑ a ∈ Js, v a ^ 2 := hcs
      _ ≤ (∑ a ∈ Js, u a ^ 2) * (4 * Real.sqrt R) := mul_le_mul_of_nonneg_left h_v2 hu_nn
      _ = 4 * Real.sqrt R * ∑ a ∈ Js, (c a) ^ 2 *
            (Real.sqrt (Js.card : ℝ) / Real.sqrt (colDeg I K a)) := by
          rw [h_u2, mul_comm]

end Helpers

section MainTheorems

/-- Integrability of `(biconvexOp K c) ^ 2` on a compact order-connected set `I` for a biconvex
binary kernel `K`. -/
theorem biconvexOp_sq_integrableOn {J : Type*} [Fintype J] [Preorder J]
    {I : Set ℝ} (hIc : IsCompact I) (hIo : I.OrdConnected)
    {K : ℝ → J → ℝ} (hK : IsBiconvexKernel I K) (c : J → ℝ) :
    IntegrableOn (fun s ↦ (biconvexOp K c s) ^ 2) I := by
  let fI : ℝ → ℝ := fun s ↦
    (∑ a : J, (kernelSectionCol I K a).indicator (fun _ ↦ c a) s) ^ 2
  have hfI_meas : Measurable fI := by
    refine (Finset.measurable_sum Finset.univ fun a _ ↦ ?_).pow_const 2
    exact measurable_const.indicator (kernelSectionCol_measurableSet hK a)
  have hfI_int : IntegrableOn fI I := by
    refine IntegrableOn.of_bound hIc.measure_lt_top hfI_meas.aestronglyMeasurable
      ((∑ a : J, |c a|) ^ 2) (Filter.Eventually.of_forall fun s ↦ ?_)
    have h_abs : |∑ a : J, (kernelSectionCol I K a).indicator (fun _ ↦ c a) s| ≤
        ∑ a : J, |c a| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
      by_cases hs : s ∈ kernelSectionCol I K a
      · simp [hs]
      · simp [hs]
    have hsq : fI s ≤ (∑ a : J, |c a|) ^ 2 := by
      dsimp [fI]
      nlinarith [sq_abs (∑ a : J, (kernelSectionCol I K a).indicator (fun _ ↦ c a) s),
        abs_nonneg (∑ a : J, (kernelSectionCol I K a).indicator (fun _ ↦ c a) s),
        Finset.sum_nonneg (fun a (_ : a ∈ Finset.univ) ↦ abs_nonneg (c a))]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hsq
  refine hfI_int.congr_fun (fun s hs ↦ ?_) hIo.measurableSet
  dsimp [fI]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rcases hK.1 s hs a with h0 | h1
  · have hnot : s ∉ kernelSectionCol I K a := fun hmem ↦ by linarith [hmem.2]
    rw [h0, mul_zero, Set.indicator_of_notMem hnot]
  · have hmem : s ∈ kernelSectionCol I K a := ⟨hs, h1⟩
    rw [h1, mul_one, Set.indicator_of_mem hmem]

/-- Squared biconvex Schur bound: for a biconvex binary kernel `K` on `I × J` satisfying the
all-one rectangle condition `volume.real E * X.card ≤ R`,
`∫ s in I, (biconvexOp K c s) ^ 2 ≤ 16 * R * ∑ a : J, (c a) ^ 2`. -/
theorem biconvex_schur_sq_le {J : Type*} [Fintype J] [LinearOrder J]
    {I : Set ℝ} (hIc : IsCompact I) (hIo : I.OrdConnected)
    {K : ℝ → J → ℝ} (hK : IsBiconvexKernel I K)
    {R : ℝ} (hR : 0 < R)
    (hrect : ∀ (E : Set ℝ), MeasurableSet E → E ⊆ I → ∀ X : Finset J,
      (∀ s ∈ E, ∀ a ∈ X, K s a = 1) → volume.real E * (X.card : ℝ) ≤ R)
    (c : J → ℝ) :
    ∫ s in I, (biconvexOp K c s) ^ 2 ≤ 16 * R * ∑ a : J, (c a) ^ 2 := by
  classical
  let J_pos : Finset J := Finset.univ.filter (fun a : J ↦ 0 < colDeg I K a)
  let g : J → ℝ → ℝ := fun a t ↦
    (kernelSectionCol I K a).indicator
      (fun s ↦ (c a) ^ 2 / Real.sqrt (colDeg I K a) *
        Real.sqrt ((rowFinsetCol I K s).card : ℝ)) t
  have hg_int : ∀ a ∈ J_pos, IntegrableOn (g a) I := fun a _ ↦ by
    have hm : Measurable (g a) := by
      refine Measurable.indicator ?_ (kernelSectionCol_measurableSet hK a)
      exact measurable_const.mul (measurable_card_rowFinsetCol hK).sqrt
    refine IntegrableOn.of_bound hIc.measure_lt_top hm.aestronglyMeasurable
      (|(c a) ^ 2 / Real.sqrt (colDeg I K a)| * Real.sqrt (Fintype.card J : ℝ))
      (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp [g]
    by_cases ht : t ∈ kernelSectionCol I K a
    · rw [Set.indicator_of_mem ht, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (Nat.cast_le.2 (Finset.card_le_univ _))) (abs_nonneg _)
    · rw [Set.indicator_of_notMem ht, abs_zero]
      positivity
  have hf_int : IntegrableOn (fun s ↦ (biconvexOp K c s) ^ 2) I :=
    biconvexOp_sq_integrableOn hIc hIo hK c
  let S_zero : Set ℝ := ⋃ a ∈ Finset.univ \ J_pos, kernelSectionCol I K a
  have hS_zero : volume S_zero = 0 := by
    refine (measure_biUnion_null_iff (Finset.countable_toSet _)).2 fun a ha ↦ ?_
    have ha_not : a ∉ J_pos := (Finset.mem_sdiff.1 ha).2
    have hd_le : colDeg I K a ≤ 0 := by
      by_contra hd_pos
      exact ha_not (Finset.mem_filter.2 ⟨Finset.mem_univ _, not_le.1 hd_pos⟩)
    have hd_eq : colDeg I K a = 0 := le_antisymm hd_le measureReal_nonneg
    dsimp [colDeg] at hd_eq
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hd_eq
    exact hd_eq.resolve_right (kernelSectionCol_measure_lt_top hIc K a).ne
  have hae :
      (fun s ↦ (biconvexOp K c s) ^ 2) ≤ᵐ[volume.restrict I]
        fun s ↦ 4 * Real.sqrt R * ∑ a ∈ J_pos, g a s := by
    have hnot_mem : ∀ᵐ s ∂volume, s ∉ S_zero := ae_iff.2 (by simpa using hS_zero)
    rw [Filter.EventuallyLE, ae_restrict_iff' hIo.measurableSet]
    filter_upwards [hnot_mem] with s hs_not hsI
    have hs_pos : ∀ a ∈ rowFinset K s, a ∈ J_pos := fun a ha ↦ by
      by_contra ha_not
      have ha_sdiff : a ∈ Finset.univ \ J_pos := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, ha_not⟩
      exact hs_not (Set.mem_biUnion ha_sdiff ⟨hsI, (Finset.mem_filter.1 ha).2⟩)
    exact weighted_pointwise_bound hIc hK hR hrect c J_pos rfl hsI hs_pos
  have hrhs_int : IntegrableOn (fun s ↦ 4 * Real.sqrt R * ∑ a ∈ J_pos, g a s) I :=
    (integrable_finsetSum J_pos hg_int).const_mul (4 * Real.sqrt R)
  have h_int_le :
      ∫ s in I, (biconvexOp K c s) ^ 2 ≤
        ∫ s in I, 4 * Real.sqrt R * ∑ a ∈ J_pos, g a s :=
    integral_mono_ae hf_int hrhs_int hae
  have h_col_int : ∀ a ∈ J_pos,
      ∫ s in I, g a s ≤ 4 * Real.sqrt R * (c a) ^ 2 := fun a ha ↦ by
    have hd_pos : 0 < colDeg I K a := (Finset.mem_filter.1 ha).2
    have hsqd_pos : 0 < Real.sqrt (colDeg I K a) := Real.sqrt_pos.2 hd_pos
    have h_ind_eq :
        ∫ s in I, g a s =
          ∫ s in kernelSectionCol I K a,
            (c a) ^ 2 / Real.sqrt (colDeg I K a) *
              Real.sqrt ((rowFinsetCol I K s).card : ℝ) := by
      dsimp [g]
      rw [setIntegral_indicator (kernelSectionCol_measurableSet hK a),
        Set.inter_eq_self_of_subset_right (kernelSectionCol_subset I K a)]
    have h_congr :
        ∫ s in kernelSectionCol I K a,
          (c a) ^ 2 / Real.sqrt (colDeg I K a) *
            Real.sqrt ((rowFinsetCol I K s).card : ℝ) =
          (c a) ^ 2 / Real.sqrt (colDeg I K a) *
            ∫ s in kernelSectionCol I K a, Real.sqrt ((rowFinset K s).card : ℝ) := by
      rw [integral_const_mul]
      congr 1
      refine setIntegral_congr_fun (kernelSectionCol_measurableSet hK a) (fun s hs ↦ ?_)
      rw [rowFinset_eq_rowFinsetCol hs.1]
    rw [h_ind_eq, h_congr]
    have hfirst := first_schur_bound hIc hIo hK hR hrect a
    have hcoeff_nn : 0 ≤ (c a) ^ 2 / Real.sqrt (colDeg I K a) := by positivity
    calc (c a) ^ 2 / Real.sqrt (colDeg I K a) *
          ∫ s in kernelSectionCol I K a, Real.sqrt ((rowFinset K s).card : ℝ)
        ≤ (c a) ^ 2 / Real.sqrt (colDeg I K a) * (4 * Real.sqrt (R * colDeg I K a)) :=
          mul_le_mul_of_nonneg_left hfirst hcoeff_nn
      _ = 4 * Real.sqrt R * (c a) ^ 2 := by
          rw [Real.sqrt_mul hR.le]
          field_simp
  have h16_eq : 4 * Real.sqrt R * ∑ a ∈ J_pos, 4 * Real.sqrt R * (c a) ^ 2 =
      16 * R * ∑ a ∈ J_pos, (c a) ^ 2 := by
    rw [← Finset.mul_sum]
    have hsqR : Real.sqrt R * Real.sqrt R = R := Real.mul_self_sqrt hR.le
    calc 4 * Real.sqrt R * (4 * Real.sqrt R * ∑ a ∈ J_pos, (c a) ^ 2)
        = 16 * (Real.sqrt R * Real.sqrt R) * ∑ a ∈ J_pos, (c a) ^ 2 := by ring
      _ = 16 * R * ∑ a ∈ J_pos, (c a) ^ 2 := by rw [hsqR]
  calc ∫ s in I, (biconvexOp K c s) ^ 2
      ≤ ∫ s in I, 4 * Real.sqrt R * ∑ a ∈ J_pos, g a s := h_int_le
    _ = 4 * Real.sqrt R * ∑ a ∈ J_pos, ∫ s in I, g a s := by
        rw [integral_const_mul, integral_finsetSum J_pos hg_int]
    _ ≤ 4 * Real.sqrt R * ∑ a ∈ J_pos, 4 * Real.sqrt R * (c a) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum h_col_int) (by positivity)
    _ = 16 * R * ∑ a ∈ J_pos, (c a) ^ 2 := h16_eq
    _ ≤ 16 * R * ∑ a : J, (c a) ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ ↦ sq_nonneg _)

/-- `L²`-norm biconvex Schur bound: for a biconvex binary kernel `K` on `I × J` satisfying the
all-one rectangle condition `volume.real E * X.card ≤ R`,
`√(∫ s in I, (biconvexOp K c s) ^ 2) ≤ 4 √R √(∑ a : J, (c a) ^ 2)`. -/
theorem biconvex_schur_norm_le {J : Type*} [Fintype J] [LinearOrder J]
    {I : Set ℝ} (hIc : IsCompact I) (hIo : I.OrdConnected)
    {K : ℝ → J → ℝ} (hK : IsBiconvexKernel I K)
    {R : ℝ} (hR : 0 < R)
    (hrect : ∀ (E : Set ℝ), MeasurableSet E → E ⊆ I → ∀ X : Finset J,
      (∀ s ∈ E, ∀ a ∈ X, K s a = 1) → volume.real E * (X.card : ℝ) ≤ R)
    (c : J → ℝ) :
    Real.sqrt (∫ s in I, (biconvexOp K c s) ^ 2) ≤
      4 * Real.sqrt R * Real.sqrt (∑ a : J, (c a) ^ 2) := by
  have hsq := biconvex_schur_sq_le hIc hIo hK hR hrect c
  have h1 := Real.sqrt_le_sqrt hsq
  have h16 : (16 * R * ∑ a : J, (c a) ^ 2) =
      (4 ^ 2 * R) * ∑ a : J, (c a) ^ 2 := by ring
  rw [h16, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by norm_num)] at h1
  exact h1

end MainTheorems

section Witness

/-- Concrete `2 × 2` overlapping biconvex binary kernel on `[0, 1] × Fin 2` with column `0`
supported on `[0, 3 / 4]` and column `1` supported on `[1 / 4, 1]`. -/
def witnessKernel (s : ℝ) (a : Fin 2) : ℝ :=
  if s ∈ Set.Icc (0 : ℝ) 1 ∧ ((a = 0 ∧ s ≤ 3 / 4) ∨ (a = 1 ∧ 1 / 4 ≤ s)) then 1 else 0

/-- The `2 × 2` kernel `witnessKernel` satisfies `IsBiconvexKernel`, the rectangle bound with
`R = 1`, and the resulting biconvex Schur bound for any vector `c : Fin 2 → ℝ`. -/
theorem biconvex_witness_two_by_two (c : Fin 2 → ℝ) :
    IsBiconvexKernel (Set.Icc (0 : ℝ) 1) witnessKernel ∧
      (∀ (E : Set ℝ), MeasurableSet E → E ⊆ Set.Icc (0 : ℝ) 1 → ∀ X : Finset (Fin 2),
        (∀ s ∈ E, ∀ a ∈ X, witnessKernel s a = 1) → volume.real E * (X.card : ℝ) ≤ 1) ∧
      ∫ s in Set.Icc (0 : ℝ) 1, (biconvexOp witnessKernel c s) ^ 2 ≤
        16 * 1 * ∑ a : Fin 2, (c a) ^ 2 := by
  have hK : IsBiconvexKernel (Set.Icc (0 : ℝ) 1) witnessKernel := by
    refine ⟨?_, ?_, ?_⟩
    · intro s _ a
      dsimp [witnessKernel]
      split_ifs <;> simp
    · intro a
      fin_cases a
      · have hcol0 :
            {s ∈ Set.Icc (0 : ℝ) 1 | witnessKernel s 0 = 1} = Set.Icc (0 : ℝ) (3 / 4) := by
          ext s
          simp only [Set.mem_ofPred_eq, Set.mem_Icc]
          dsimp [witnessKernel]
          split_ifs with h
          · constructor
            · rintro ⟨⟨hs0, _⟩, _⟩
              rcases h.2 with ⟨_, h34⟩ | ⟨h01, _⟩
              · exact ⟨hs0, h34⟩
              · norm_num at h01
            · intro hs
              exact ⟨⟨hs.1, by linarith [hs.2]⟩, rfl⟩
          · constructor
            · rintro ⟨_, h01⟩; norm_num at h01
            · intro hs
              exact (h ⟨⟨hs.1, by linarith [hs.2]⟩, Or.inl ⟨rfl, hs.2⟩⟩).elim
        change ({s ∈ Set.Icc (0 : ℝ) 1 | witnessKernel s 0 = 1}).OrdConnected
        rw [hcol0]
        exact Set.ordConnected_Icc
      · have hcol1 :
            {s ∈ Set.Icc (0 : ℝ) 1 | witnessKernel s 1 = 1} = Set.Icc (1 / 4 : ℝ) 1 := by
          ext s
          simp only [Set.mem_ofPred_eq, Set.mem_Icc]
          dsimp [witnessKernel]
          split_ifs with h
          · constructor
            · rintro ⟨⟨_, hs1⟩, _⟩
              rcases h.2 with ⟨h10, _⟩ | ⟨_, h14⟩
              · norm_num at h10
              · exact ⟨h14, hs1⟩
            · intro hs
              exact ⟨⟨by linarith [hs.1], hs.2⟩, rfl⟩
          · constructor
            · rintro ⟨_, h01⟩; norm_num at h01
            · intro hs
              exact (h ⟨⟨by linarith [hs.1], hs.2⟩, Or.inr ⟨rfl, hs.1⟩⟩).elim
        change ({s ∈ Set.Icc (0 : ℝ) 1 | witnessKernel s 1 = 1}).OrdConnected
        rw [hcol1]
        exact Set.ordConnected_Icc
    · intro s _
      rw [Set.ordConnected_iff]
      intro x hx y hy hxy z hz
      rcases Fin.exists_fin_two.1 ⟨x, rfl⟩ with rfl | rfl <;>
        rcases Fin.exists_fin_two.1 ⟨y, rfl⟩ with rfl | rfl <;>
        rcases Fin.exists_fin_two.1 ⟨z, rfl⟩ with rfl | rfl
      all_goals
        rcases hz with ⟨hxz, hzy⟩
        first | exact hx | exact hy | exact (by exfalso; omega)
  have hrect : ∀ (E : Set ℝ), MeasurableSet E → E ⊆ Set.Icc (0 : ℝ) 1 → ∀ X : Finset (Fin 2),
      (∀ s ∈ E, ∀ a ∈ X, witnessKernel s a = 1) → volume.real E * (X.card : ℝ) ≤ 1 := by
    intro E _ hEI X hX
    have hI_lt : volume (Set.Icc (0 : ℝ) 1) < ⊤ := by simp [Real.volume_Icc]
    by_cases h0 : (0 : Fin 2) ∈ X <;> by_cases h1 : (1 : Fin 2) ∈ X
    · have hX_eq : X = {0, 1} := by
        ext a; fin_cases a <;> simp [h0, h1]
      have hE_sub : E ⊆ Set.Icc (1 / 4 : ℝ) (3 / 4) := fun s hsE ↦ by
        have hw0 := hX s hsE 0 h0
        have hw1 := hX s hsE 1 h1
        dsimp [witnessKernel] at hw0 hw1
        split_ifs at hw0 with h0c <;> split_ifs at hw1 with h1c
        · rcases h0c.2 with ⟨_, h34⟩ | ⟨h01, _⟩
          · rcases h1c.2 with ⟨h10, _⟩ | ⟨_, h14⟩
            · norm_num at h10
            · exact ⟨h14, h34⟩
          · norm_num at h01
        all_goals norm_num at *
      have hI2_lt : volume (Set.Icc (1 / 4 : ℝ) (3 / 4)) < ⊤ := by simp [Real.volume_Icc]
      have hvol : volume.real E ≤ 1 / 2 := by
        have hm := measureReal_mono hE_sub hI2_lt.ne
        rw [Real.volume_real_Icc_of_le (by norm_num)] at hm
        linarith
      rw [hX_eq]
      have hcard : ({(0 : Fin 2), 1} : Finset (Fin 2)).card = 2 := by decide
      rw [hcard]
      norm_num
      linarith
    · have hX_eq : X = {0} := by
        ext a; fin_cases a <;> simp [h0, h1]
      have hvol : volume.real E ≤ 1 := by
        have hm := measureReal_mono hEI hI_lt.ne
        rw [Real.volume_real_Icc_of_le (by norm_num)] at hm
        linarith
      rw [hX_eq, Finset.card_singleton]
      norm_num
      exact hvol
    · have hX_eq : X = {1} := by
        ext a; fin_cases a <;> simp [h0, h1]
      have hvol : volume.real E ≤ 1 := by
        have hm := measureReal_mono hEI hI_lt.ne
        rw [Real.volume_real_Icc_of_le (by norm_num)] at hm
        linarith
      rw [hX_eq, Finset.card_singleton]
      norm_num
      exact hvol
    · have hX_eq : X = ∅ := by
        ext a; fin_cases a <;> simp [h0, h1]
      simp [hX_eq]
  exact ⟨hK, hrect, biconvex_schur_sq_le isCompact_Icc Set.ordConnected_Icc hK zero_lt_one hrect c⟩

end Witness

end Papers.arxiv_2610_14037
