module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanghoon Kwon, "Exact renewal laws for
   minimal common-denominator profiles in simultaneous Laurent-series approximation",
   arXiv:2608.06299 (v1), https://arxiv.org/abs/2608.06299. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_2608_06299.Renewal

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Renewal Epochs, Inter-Renewal Plateau Lengths, and Joint Mark Cylinder Factorization

This module establishes the almost-sure finiteness of the renewal epochs $(S_j)_{j \ge 0}$, the
exact finite-epoch telescoping and plateau-constancy formulas for $H_j = S_j - S_{j-1}$, the
definition and measurability of the projective renewal marks
$\Xi_j = [\rho_{S_j - 1}^{(r)}] \in \mathbb{P}^{r-1}(\mathbb{F}_q)$, the joint cylinder
factorization of $(H_1, \dots, H_m)$ and $(\Xi_1, \dots, \Xi_m)$, and the i.i.d. geometric law and
expectation $\mathbb{E}[H_j] = 1 / (1 - q^{-r})$ of the inter-renewal plateau lengths, adapted from
Sanghoon Kwon, *Exact Renewal Laws for Minimal Common-Denominator Profiles in Simultaneous
Laurent-Series Approximation* (`arXiv:2608.06299v1`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- **Finite-epoch plateau identities and projective renewal marks**:
  `renewalEpoch_prev_add_plateauLen`, `toNat_renewalEpoch_eq_sum_plateauLen`,
  `minDenomLen_eq_of_le_pred_renewalEpoch`, `renewalMark`, `renewalMark_def`, and
  `renewalMark_of_ne_top`.
- **Measurability of renewal epochs, plateau lengths, and projective marks**:
  `measurable_renewalEpoch`, `measurable_plateauLen`, and `measurable_renewalMark`.
- **Almost-sure finiteness, joint cylinder factorization, and geometric plateau law**:
  `ae_forall_renewalEpoch_ne_top`, `haarProd_plateauLen_renewalMark_cylinder`,
  `haarProd_plateauLen_cylinder_of_pos`, `haarProd_plateauLen_eq_zero`,
  `haarProd_plateauLen_eq`, `haarProd_real_plateauLen_eq`, `iIndepFun_plateauLen`,
  `identDistrib_plateauLen`, and `integral_plateauLen`.

## Source correspondence (`arXiv:2608.06299v1`)

- Section 4 (`\label{cor:plateaux}`): almost-sure finiteness of renewal epochs
  (`ae_forall_renewalEpoch_ne_top`), plateau constancy and inter-renewal telescoping
  (`minDenomLen_eq_of_le_pred_renewalEpoch`, `renewalEpoch_prev_add_plateauLen`,
  `toNat_renewalEpoch_eq_sum_plateauLen`), projective renewal marks (`renewalMark`), joint cylinder
  factorization (`haarProd_plateauLen_renewalMark_cylinder`), i.i.d. geometric plateau-length law
  (`haarProd_plateauLen_eq`, `haarProd_real_plateauLen_eq`, `iIndepFun_plateauLen`,
  `identDistrib_plateauLen`), and expected plateau length (`integral_plateauLen`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_06299

section DeterministicPlateaux

/-- Finite-epoch additive identity $\mathrm{toNat}(S_{j-1}) + H_j = \mathrm{toNat}(S_j)$ for
$j \ge 1$ and $S_j < \infty$. -/
theorem renewalEpoch_prev_add_plateauLen {F : Type*} [Field F] {r : ℕ}
    {α : Fin r → LaurentSeries F} {j : ℕ} (hj : 1 ≤ j) (hfin : renewalEpoch α j ≠ ⊤) :
    (renewalEpoch α (j - 1)).toNat + plateauLen α j = (renewalEpoch α j).toNat := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k + 1 := ⟨j - 1, by omega⟩
  have hle : renewalEpoch α k ≤ renewalEpoch α (k + 1) := renewalEpoch_mono α (Nat.le_succ k)
  have hfin_prev : renewalEpoch α k ≠ ⊤ := ne_top_of_le_ne_top hfin hle
  have hsN : (renewalEpoch α k).toNat ≤ (renewalEpoch α (k + 1)).toNat := by
    rw [← Nat.cast_le (α := ℕ∞), ENat.natCast_toNat hfin_prev, ENat.natCast_toNat hfin]
    exact hle
  rw [Nat.add_sub_cancel, plateauLen_def, Nat.add_sub_cancel, ENat.toNat_sub hfin_prev]
  omega

/-- Finite-epoch telescoping sum $\mathrm{toNat}(S_j) = \sum_{k < j} H_{k+1}$ whenever
$S_j < \infty$. -/
theorem toNat_renewalEpoch_eq_sum_plateauLen {F : Type*} [Field F] {r : ℕ}
    {α : Fin r → LaurentSeries F} {j : ℕ} (hfin : renewalEpoch α j ≠ ⊤) :
    (renewalEpoch α j).toNat = ∑ k ∈ Finset.range j, plateauLen α (k + 1) := by
  induction j with
  | zero => simp
  | succ k ih =>
    have hfin_prev : renewalEpoch α k ≠ ⊤ :=
      ne_top_of_le_ne_top hfin (renewalEpoch_mono α (Nat.le_succ k))
    rw [Finset.sum_range_succ, ← ih hfin_prev,
      ← renewalEpoch_prev_add_plateauLen (Nat.le_add_left 1 k) hfin, Nat.add_sub_cancel]

/-- Plateau constancy on the closed integer interval
$\mathrm{toNat}(S_{j-1}) \le n \le \mathrm{toNat}(S_j) - 1$ when $j \ge 1$ and $S_j < \infty$. -/
theorem minDenomLen_eq_of_le_pred_renewalEpoch {F : Type*} [Field F] {r : ℕ}
    (α : Fin r → LaurentSeries F) {j n : ℕ} (hj : 1 ≤ j) (hfin : renewalEpoch α j ≠ ⊤)
    (hlo : (renewalEpoch α (j - 1)).toNat ≤ n) (hhi : n ≤ (renewalEpoch α j).toNat - 1) :
    minDenomLen α n = minDenomLen α (renewalEpoch α (j - 1)).toNat := by
  have hfin_prev : renewalEpoch α (j - 1) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (renewalEpoch_mono α (Nat.sub_le j 1))
  have h1 : 1 ≤ (renewalEpoch α j).toNat := (jumpInd_pred_renewalEpoch hj hfin).1
  refine minDenomLen_eq_on_plateau α hj ?_ ?_
  · rw [← ENat.natCast_toNat hfin_prev, Nat.cast_le]
    exact hlo
  · rw [← ENat.natCast_toNat hfin, Nat.cast_lt]
    omega

/-- Projective renewal mark $\Xi_j = [\rho_{S_j - 1}^{(r)}] \in \mathbb{P}^{r-1}(F)$ at the
$j$-th renewal epoch for $r \ge 1$ and $j \ge 1$ (defaulting to the all-ones line off
$\{1 \le j, S_j < \infty\}$). -/
noncomputable def renewalMark {F : Type*} [Field F] {r : ℕ} (hr : 1 ≤ r)
    (α : Fin r → LaurentSeries F) (j : ℕ) : Projectivization F (Fin r → F) := by
  classical
  exact if hj : 1 ≤ j then
    if hfin : renewalEpoch α j ≠ ⊤ then
      Projectivization.mk F (residualVec α ((renewalEpoch α j).toNat - 1))
        (residualVec_pred_renewalEpoch_ne_zero hj hfin)
    else
      Projectivization.mk F (fun _ ↦ (1 : F))
        (fun h0 ↦ one_ne_zero (congrFun h0 ⟨0, hr⟩))
  else
    Projectivization.mk F (fun _ ↦ (1 : F))
      (fun h0 ↦ one_ne_zero (congrFun h0 ⟨0, hr⟩))

/-- Definitional formula for `renewalMark`. -/
theorem renewalMark_def {F : Type*} [Field F] {r : ℕ} (hr : 1 ≤ r)
    (α : Fin r → LaurentSeries F) (j : ℕ) :
    renewalMark hr α j = (by
      classical
      exact if hj : 1 ≤ j then
        if hfin : renewalEpoch α j ≠ ⊤ then
          Projectivization.mk F (residualVec α ((renewalEpoch α j).toNat - 1))
            (residualVec_pred_renewalEpoch_ne_zero hj hfin)
        else
          Projectivization.mk F (fun _ ↦ (1 : F))
            (fun h0 ↦ one_ne_zero (congrFun h0 ⟨0, hr⟩))
      else
        Projectivization.mk F (fun _ ↦ (1 : F))
          (fun h0 ↦ one_ne_zero (congrFun h0 ⟨0, hr⟩))) := by rfl

/-- Evaluation of `renewalMark` at any finite renewal epoch $S_j < \infty$ ($j \ge 1$). -/
@[simp, grind =] theorem renewalMark_of_ne_top {F : Type*} [Field F] {r : ℕ} (hr : 1 ≤ r)
    {α : Fin r → LaurentSeries F} {j : ℕ} (hj : 1 ≤ j) (hfin : renewalEpoch α j ≠ ⊤) :
    renewalMark hr α j =
      Projectivization.mk F (residualVec α ((renewalEpoch α j).toNat - 1))
        (residualVec_pred_renewalEpoch_ne_zero hj hfin) := by
  rw [renewalMark_def]; split_ifs; rfl

end DeterministicPlateaux

section Measurability

private theorem measurableSet_renewalEpoch_eq_coe {F : Type*} [Field F] [Finite F] {r : ℕ}
    (j s : ℕ) :
    MeasurableSet
      {α : Fin r → LaurentSeries.FracIdeal F | renewalEpoch (toLaurentVec α) j = (s : ℕ∞)} := by
  induction j generalizing s with
  | zero =>
    cases s with
    | zero =>
      have heq : {α : Fin r → LaurentSeries.FracIdeal F |
          renewalEpoch (toLaurentVec α) 0 = ((0 : ℕ) : ℕ∞)} = Set.univ := by
        ext α; simp
      rw [heq]; exact MeasurableSet.univ
    | succ s =>
      have heq : {α : Fin r → LaurentSeries.FracIdeal F |
          renewalEpoch (toLaurentVec α) 0 = ((s + 1 : ℕ) : ℕ∞)} = ∅ := by
        ext α
        simp only [Set.mem_ofPred_eq, renewalEpoch_zero, Set.mem_empty_iff_false, iff_false]
        intro h
        exact Nat.succ_ne_zero s (Nat.cast_injective h.symm)
      rw [heq]; exact MeasurableSet.empty
  | succ j ih =>
    have hunion : {α : Fin r → LaurentSeries.FracIdeal F |
        renewalEpoch (toLaurentVec α) (j + 1) = (s : ℕ∞)} =
        ⋃ u ∈ Finset.range s,
          ({α | renewalEpoch (toLaurentVec α) j = (u : ℕ∞)} ∩
            {α | jumpInd (toLaurentVec α) (s - 1) = 1} ∩
            ⋂ m ∈ Finset.Ico u (s - 1), {α | jumpInd (toLaurentVec α) m = 0}) := by
      ext α
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Set.mem_inter_iff,
        Set.mem_iInter, Finset.mem_Ico]
      constructor
      · intro hN
        have hfin_prev : renewalEpoch (toLaurentVec α) j ≠ ⊤ :=
          ne_top_of_le_ne_top (hN ▸ ENat.natCast_ne_top s)
            (renewalEpoch_mono (toLaurentVec α) (Nat.le_succ j))
        set u := (renewalEpoch (toLaurentVec α) j).toNat
        have hu_eq : renewalEpoch (toLaurentVec α) j = (u : ℕ∞) :=
          (ENat.natCast_toNat hfin_prev).symm
        obtain ⟨hus, hjump, hzero⟩ := (renewalEpoch_succ_eq_coe_iff hu_eq).mp hN
        exact ⟨u, hus, ⟨⟨hu_eq, hjump⟩, fun m ⟨hum, hms⟩ ↦ hzero m hum hms⟩⟩
      · rintro ⟨u, hus, ⟨⟨hu_eq, hjump⟩, hzero⟩⟩
        exact (renewalEpoch_succ_eq_coe_iff hu_eq).mpr
          ⟨hus, hjump, fun m hum hms ↦ hzero m ⟨hum, hms⟩⟩
    rw [hunion]
    refine Finset.measurableSet_biUnion _ fun u _ ↦ ?_
    refine ((ih u).inter (measurable_jumpInd (s - 1) (measurableSet_singleton 1))).inter ?_
    exact Finset.measurableSet_biInter _ fun m _ ↦
      measurable_jumpInd m (measurableSet_singleton 0)

private theorem measurableSet_renewalEpoch_eq_top {F : Type*} [Field F] [Finite F] {r : ℕ}
    (j : ℕ) :
    MeasurableSet
      {α : Fin r → LaurentSeries.FracIdeal F | renewalEpoch (toLaurentVec α) j = ⊤} := by
  have hcompl : {α : Fin r → LaurentSeries.FracIdeal F |
      renewalEpoch (toLaurentVec α) j = ⊤} =
      (⋃ s : ℕ, {α | renewalEpoch (toLaurentVec α) j = (s : ℕ∞)})ᶜ := by
    ext α
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion]
    cases renewalEpoch (toLaurentVec α) j with
    | top => simp
    | coe s => simp
  rw [hcompl]
  exact (MeasurableSet.iUnion (measurableSet_renewalEpoch_eq_coe j)).compl

/-- Measurability of the $j$-th renewal epoch $S_j$ on $\mathfrak{p}^r$ over a finite field. -/
theorem measurable_renewalEpoch {F : Type*} [Field F] [Finite F] {r : ℕ} (j : ℕ) :
    Measurable
      (fun α : Fin r → LaurentSeries.FracIdeal F ↦ renewalEpoch (toLaurentVec α) j) := by
  intro S _
  have hS : ((fun α : Fin r → LaurentSeries.FracIdeal F ↦
      renewalEpoch (toLaurentVec α) j) ⁻¹' S) =
      ⋃ x : ↥S, {α | renewalEpoch (toLaurentVec α) j = x.1} := by
    ext α
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq, Subtype.exists, exists_prop]
    exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨_, ha, heq⟩ ↦ heq ▸ ha⟩
  rw [hS]
  refine MeasurableSet.iUnion fun x ↦ ?_
  cases x.1 with
  | top => exact measurableSet_renewalEpoch_eq_top j
  | coe s => exact measurableSet_renewalEpoch_eq_coe j s

/-- Measurability of the $j$-th inter-renewal plateau length $H_j$ on $\mathfrak{p}^r$ over a
finite field. -/
theorem measurable_plateauLen {F : Type*} [Field F] [Finite F] {r : ℕ} (j : ℕ) :
    Measurable (fun α : Fin r → LaurentSeries.FracIdeal F ↦ plateauLen (toLaurentVec α) j) := by
  have hfun : (fun α : Fin r → LaurentSeries.FracIdeal F ↦ plateauLen (toLaurentVec α) j) =
      (fun p : ℕ∞ × ℕ∞ ↦ (p.1 - p.2).toNat) ∘
        (fun α ↦ (renewalEpoch (toLaurentVec α) j, renewalEpoch (toLaurentVec α) (j - 1))) := by
    ext α
    simp only [Function.comp_apply, plateauLen_def]
  rw [hfun]
  exact Measurable.of_discrete.comp
    ((measurable_renewalEpoch j).prodMk (measurable_renewalEpoch (j - 1)))

private theorem measurable_renewalMark_top {F : Type*} [Field F] [Finite F] {r : ℕ}
    (hr : 1 ≤ r) (j : ℕ) :
    @Measurable _ (Projectivization F (Fin r → F)) inferInstance ⊤
      (fun α : Fin r → LaurentSeries.FracIdeal F ↦ renewalMark hr (toLaurentVec α) j) := by
  let _ : Fintype F := Fintype.ofFinite F
  intro T _
  by_cases hj : 1 ≤ j
  · have hunion : ((fun α : Fin r → LaurentSeries.FracIdeal F ↦
        renewalMark hr (toLaurentVec α) j) ⁻¹' T) =
        ({α | renewalEpoch (toLaurentVec α) j = ⊤} ∩
          ((fun α : Fin r → LaurentSeries.FracIdeal F ↦
            renewalMark hr (toLaurentVec α) j) ⁻¹' T)) ∪
        ⋃ s : ℕ, ({α | renewalEpoch (toLaurentVec α) j = (s : ℕ∞)} ∩
          ((fun α : Fin r → LaurentSeries.FracIdeal F ↦
            renewalMark hr (toLaurentVec α) j) ⁻¹' T)) := by
      ext α
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_iUnion]
      cases renewalEpoch (toLaurentVec α) j with
      | top => simp
      | coe s =>
        simp only [ENat.natCast_ne_top, false_and, false_or]
        exact ⟨fun hT ↦ ⟨s, rfl, hT⟩, fun ⟨_, _, hT⟩ ↦ hT⟩
    rw [hunion]
    refine MeasurableSet.union ?_ (MeasurableSet.iUnion fun s ↦ ?_)
    · let ξ₀ : Projectivization F (Fin r → F) :=
        Projectivization.mk F (fun _ ↦ (1 : F))
          (fun h0 ↦ one_ne_zero (congrFun h0 ⟨0, hr⟩))
      by_cases hξ₀ : ξ₀ ∈ T
      · have heq : {α : Fin r → LaurentSeries.FracIdeal F |
            renewalEpoch (toLaurentVec α) j = ⊤} ∩
            ((fun α ↦ renewalMark hr (toLaurentVec α) j) ⁻¹' T) =
            {α | renewalEpoch (toLaurentVec α) j = ⊤} := by
          ext α
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, and_iff_left_iff_imp]
          intro htop
          rw [renewalMark_def]; simp [hj, htop, hξ₀, ξ₀]
        rw [heq]; exact measurableSet_renewalEpoch_eq_top j
      · have heq : {α : Fin r → LaurentSeries.FracIdeal F |
            renewalEpoch (toLaurentVec α) j = ⊤} ∩
            ((fun α ↦ renewalMark hr (toLaurentVec α) j) ⁻¹' T) = ∅ := by
          ext α
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
            Set.mem_empty_iff_false, iff_false, not_and]
          intro htop
          rw [renewalMark_def]; simp [hj, htop, hξ₀, ξ₀]
        rw [heq]; exact MeasurableSet.empty
    · classical
      let S_vec : Set (Fin r → F) := {v | ∃ hv : v ≠ 0, Projectivization.mk F v hv ∈ T}
      have hmk_congr : ∀ {α : Fin r → LaurentSeries F} {a b : ℕ} (hab : a = b)
          (ha : residualVec α a ≠ 0),
          Projectivization.mk F (residualVec α a) ha =
            Projectivization.mk F (residualVec α b) (hab ▸ ha) := by
        rintro _ _ _ rfl _; rfl
      have heq : {α : Fin r → LaurentSeries.FracIdeal F |
          renewalEpoch (toLaurentVec α) j = (s : ℕ∞)} ∩
          ((fun α ↦ renewalMark hr (toLaurentVec α) j) ⁻¹' T) =
          {α | renewalEpoch (toLaurentVec α) j = (s : ℕ∞)} ∩
            ((fun α ↦ residualVec (toLaurentVec α) (s - 1)) ⁻¹' S_vec) := by
        ext α
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, S_vec]
        refine and_congr_right fun hs ↦ ?_
        have hfin : renewalEpoch (toLaurentVec α) j ≠ ⊤ := by
          rw [hs]; exact ENat.natCast_ne_top s
        have hne0 := residualVec_pred_renewalEpoch_ne_zero (α := toLaurentVec α) hj hfin
        rw [renewalMark_of_ne_top hr hj hfin]
        have htoNat : (renewalEpoch (toLaurentVec α) j).toNat - 1 = s - 1 := by
          rw [hs, ENat.toNat_natCast]
        rw [hmk_congr htoNat hne0]
        exact ⟨fun hT ↦ ⟨htoNat ▸ hne0, hT⟩, fun ⟨_, hT⟩ ↦ hT⟩
      rw [heq]
      exact (measurableSet_renewalEpoch_eq_coe j s).inter
        ((isStoppingTime_stopHorizon_add (F := F) (r := r) (s - 1) 1).measurableSpace_le _
          (@measurable_residualVec F _ _ r (s - 1) S_vec trivial))
  · let ξ₀ : Projectivization F (Fin r → F) :=
      Projectivization.mk F (fun _ ↦ (1 : F))
        (fun h0 ↦ one_ne_zero (congrFun h0 ⟨0, hr⟩))
    have hconst : (fun α : Fin r → LaurentSeries.FracIdeal F ↦
        renewalMark hr (toLaurentVec α) j) = fun _ ↦ ξ₀ := by
      ext α; rw [renewalMark_def]; simp [hj, ξ₀]
    rw [hconst]
    by_cases hξ₀ : ξ₀ ∈ T
    · simp [Set.preimage_const_of_mem hξ₀]
    · simp [Set.preimage_const_of_notMem hξ₀]

/-- Measurability of the $j$-th projective renewal mark $\Xi_j$ on $\mathfrak{p}^r$ over a finite
field. -/
theorem measurable_renewalMark {F : Type*} [Field F] [Finite F] [MeasurableSpace F] {r : ℕ}
    (hr : 1 ≤ r) (j : ℕ) :
    Measurable
      (fun α : Fin r → LaurentSeries.FracIdeal F ↦ renewalMark hr (toLaurentVec α) j) :=
  fun _ _ ↦ measurable_renewalMark_top hr j trivial

end Measurability

section PlateauLaws

private theorem measure_eq_inter_of_compl_null {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s t : Set Ω) (ht : μ tᶜ = 0) : μ s = μ (s ∩ t) := by
  refine le_antisymm ?_ (measure_mono Set.inter_subset_left)
  have hsub : s ⊆ (s ∩ t) ∪ tᶜ := by
    intro x hx
    by_cases hxt : x ∈ t
    · exact Or.inl ⟨hx, hxt⟩
    · exact Or.inr hxt
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by simp [ht]))

variable {F : Type*} [Field F] [Fintype F] {r : ℕ}

private theorem haarProd_inter_residualVec_zero_Ico (s d : ℕ)
    {A : Set (Fin r → LaurentSeries.FracIdeal F)}
    (hA : MeasurableSet[(isStoppingTime_stopHorizon (F := F) (r := r) s).measurableSpace] A) :
    MeasurableSet[(isStoppingTime_stopHorizon (F := F) (r := r) (s + d)).measurableSpace]
      (A ∩ {α | ∀ u, s ≤ u → u < s + d → residualVec (toLaurentVec α) u = 0}) ∧
    haarProd F r (A ∩ {α | ∀ u, s ≤ u → u < s + d → residualVec (toLaurentVec α) u = 0}) =
      (((Fintype.card F : ℝ≥0∞) ^ r)⁻¹) ^ d * haarProd F r A := by
  induction d with
  | zero =>
    have huniv : {α : Fin r → LaurentSeries.FracIdeal F |
        ∀ u, s ≤ u → u < s + 0 → residualVec (toLaurentVec α) u = 0} = Set.univ := by
      ext α; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; omega
    rw [huniv, Set.inter_univ, pow_zero, one_mul]
    exact ⟨by simpa using hA, rfl⟩
  | succ d ih =>
    obtain ⟨hB_stop, hB_meas⟩ := ih
    have hsplit : A ∩ {α : Fin r → LaurentSeries.FracIdeal F |
        ∀ u, s ≤ u → u < s + (d + 1) → residualVec (toLaurentVec α) u = 0} =
        (A ∩ {α | ∀ u, s ≤ u → u < s + d → residualVec (toLaurentVec α) u = 0}) ∩
          {α | residualVec (toLaurentVec α) (s + d) = 0} := by
      ext α
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
      refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨fun u hsu _ ↦ h u hsu (by omega),
        h (s + d) (by omega) (by omega)⟩, fun ⟨h₁, h₂⟩ u hsu _ ↦ ?_⟩
      by_cases hlt : u < s + d
      · exact h₁ u hsu hlt
      · obtain rfl : u = s + d := by omega
        exact h₂
    rw [hsplit]
    have hmono₁ : (isStoppingTime_stopHorizon (F := F) (r := r) (s + d)).measurableSpace ≤
        (isStoppingTime_stopHorizon_add (F := F) (r := r) (s + d) 1).measurableSpace :=
      IsStoppingTime.measurableSpace_mono
        (isStoppingTime_stopHorizon (s + d)) (isStoppingTime_stopHorizon_add (s + d) 1)
        fun _ ↦ Nat.cast_le.mpr (Nat.le_add_right _ 1)
    have hmono₂ : (isStoppingTime_stopHorizon_add (F := F) (r := r) (s + d) 1).measurableSpace ≤
        (isStoppingTime_stopHorizon (F := F) (r := r) (s + (d + 1))).measurableSpace :=
      IsStoppingTime.measurableSpace_mono
        (isStoppingTime_stopHorizon_add (s + d) 1) (isStoppingTime_stopHorizon (s + (d + 1)))
        fun α ↦ Nat.cast_le.mpr (stopHorizon_add_one_le_of_lt (toLaurentVec α) (by omega))
    refine ⟨hmono₂ _ ((hmono₁ _ hB_stop).inter
      (@measurable_residualVec F _ _ r (s + d) {0} trivial)), ?_⟩
    rw [haarProd_inter_residualVec_eq (s + d) hB_stop 0, hB_meas, ← mul_assoc, pow_succ']

/-- For $r \ge 1$, every renewal epoch $S_j$ ($j \ge 0$) is finite almost surely under
`haarProd F r`. -/
theorem ae_forall_renewalEpoch_ne_top (hr : 1 ≤ r) :
    ∀ᵐ α ∂(haarProd F r), ∀ j : ℕ, renewalEpoch (toLaurentVec α) j ≠ ⊤ := by
  rw [ae_all_iff]
  intro j
  rw [ae_iff]; push Not
  induction j with
  | zero => simp
  | succ j ih =>
    have hq_gt_one : 1 < Fintype.card F := Fintype.one_lt_card
    have hinv_lt_one : ((Fintype.card F : ℝ≥0∞) ^ r)⁻¹ < 1 :=
      ENNReal.inv_lt_one.mpr (by exact_mod_cast one_lt_pow₀ hq_gt_one (by omega))
    have hcover : {α : Fin r → LaurentSeries.FracIdeal F |
        renewalEpoch (toLaurentVec α) (j + 1) = ⊤} ⊆
        {α | renewalEpoch (toLaurentVec α) j = ⊤} ∪
          ⋃ s : ℕ, {α | renewalEpoch (toLaurentVec α) j = (s : ℕ∞) ∧
            renewalEpoch (toLaurentVec α) (j + 1) = ⊤} := by
      intro α htop
      cases hs : renewalEpoch (toLaurentVec α) j with
      | top => exact Or.inl hs
      | coe s => exact Or.inr (Set.mem_iUnion.mpr ⟨s, hs, htop⟩)
    have hs_null : ∀ s : ℕ, haarProd F r
        {α : Fin r → LaurentSeries.FracIdeal F |
          renewalEpoch (toLaurentVec α) j = (s : ℕ∞) ∧
            renewalEpoch (toLaurentVec α) (j + 1) = ⊤} = 0 := by
      intro s
      refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hinv_lt_one) fun K ↦ ?_) zero_le
      have hsub : {α : Fin r → LaurentSeries.FracIdeal F |
          renewalEpoch (toLaurentVec α) j = (s : ℕ∞) ∧
            renewalEpoch (toLaurentVec α) (j + 1) = ⊤} ⊆
          Set.univ ∩ {α | ∀ u, s ≤ u → u < s + K → residualVec (toLaurentVec α) u = 0} := by
        rintro α ⟨hs, htop⟩
        refine ⟨trivial, fun u hsu _ ↦ ?_⟩
        rw [← jumpInd_eq_zero_iff]
        by_contra hne
        have h1 : jumpInd (toLaurentVec α) u = 1 := by
          have := jumpInd_le_one (toLaurentVec α) u; omega
        have hle : renewalEpoch (toLaurentVec α) (j + 1) ≤ ((u + 1 : ℕ) : ℕ∞) := by
          rw [renewalEpoch_succ, hs]
          exact sInf_le ⟨Nat.cast_lt.mpr (by omega), u, rfl, h1⟩
        rw [htop] at hle
        exact ENat.natCast_ne_top (u + 1) (top_le_iff.mp hle)
      refine (measure_mono hsub).trans_eq ?_
      rw [(haarProd_inter_residualVec_zero_Ico s K
        (@MeasurableSet.univ _
          (isStoppingTime_stopHorizon (F := F) (r := r) s).measurableSpace)).2,
        measure_univ, mul_one]
    exact measure_mono_null hcover
      (measure_union_null ih (measure_iUnion_null hs_null))

omit [Fintype F] in
private theorem plateauLen_and_mark_succ_iff {hr : 1 ≤ r} {α : Fin r → LaurentSeries F}
    {j s h : ℕ} (hh : 1 ≤ h) (hs : renewalEpoch α j = (s : ℕ∞))
    (ξ : Projectivization F (Fin r → F)) :
    (plateauLen α (j + 1) = h ∧ renewalMark hr α (j + 1) = ξ) ↔
      (∀ u, s ≤ u → u < s + (h - 1) → residualVec α u = 0) ∧
        ∃ hv : residualVec α (s + (h - 1)) ≠ 0,
          Projectivization.mk F (residualVec α (s + (h - 1))) hv = ξ := by
  have hmk_congr : ∀ {a b : ℕ} (hab : a = b) (ha : residualVec α a ≠ 0),
      Projectivization.mk F (residualVec α a) ha =
        Projectivization.mk F (residualVec α b) (hab ▸ ha) := by
    rintro _ _ rfl _; rfl
  constructor
  · rintro ⟨hplat, hmark⟩
    rw [plateauLen_def, Nat.add_sub_cancel, hs] at hplat
    have hfin_succ : renewalEpoch α (j + 1) ≠ ⊤ := by
      intro htop; rw [htop] at hplat; simp at hplat; omega
    set N := (renewalEpoch α (j + 1)).toNat
    have hN_eq : renewalEpoch α (j + 1) = (N : ℕ∞) := (ENat.natCast_toNat hfin_succ).symm
    obtain ⟨hsN, hjump, hzero⟩ := (renewalEpoch_succ_eq_coe_iff hs).mp hN_eq
    have hNs : N - s = h := by
      rw [hN_eq, ENat.toNat_sub (ENat.natCast_ne_top s), ENat.toNat_natCast,
        ENat.toNat_natCast] at hplat
      exact hplat
    have hN_pred : N - 1 = s + (h - 1) := by omega
    refine ⟨fun u hsu _ ↦ jumpInd_eq_zero_iff.mp (hzero u hsu (by omega)), ?_⟩
    rw [renewalMark_of_ne_top hr (Nat.le_add_left 1 j) hfin_succ,
      hmk_congr hN_pred _] at hmark
    exact ⟨jumpInd_eq_one_iff.mp (hN_pred ▸ hjump), hmark⟩
  · rintro ⟨hzero, hv, hmk⟩
    have hsucc : renewalEpoch α (j + 1) = ((s + h : ℕ) : ℕ∞) := by
      refine (renewalEpoch_succ_eq_coe_iff hs).mpr ⟨by omega, ?_, ?_⟩
      · rw [show s + h - 1 = s + (h - 1) by omega]
        exact jumpInd_eq_one_iff.mpr hv
      · intro u hsu _
        exact jumpInd_eq_zero_iff.mpr (hzero u hsu (by omega))
    have hfin_succ : renewalEpoch α (j + 1) ≠ ⊤ := by
      rw [hsucc]; exact ENat.natCast_ne_top _
    refine ⟨?_, ?_⟩
    · rw [plateauLen_def, Nat.add_sub_cancel, hsucc, hs,
        ENat.toNat_sub (ENat.natCast_ne_top s), ENat.toNat_natCast, ENat.toNat_natCast,
        Nat.add_sub_cancel_left]
    · rw [renewalMark_of_ne_top hr (Nat.le_add_left 1 j) hfin_succ]
      have htoNat : (renewalEpoch α (j + 1)).toNat - 1 = s + (h - 1) := by
        rw [hsucc, ENat.toNat_natCast]; omega
      rw [hmk_congr htoNat _]
      exact hmk

private theorem plateauLen_renewalMark_cylinder_aux (hr : 1 ≤ r) (m : ℕ)
    (h : Fin m → ℕ) (hh : ∀ k : Fin m, 1 ≤ h k)
    (ξ : Fin m → Projectivization F (Fin r → F)) :
    (∀ α : Fin r → LaurentSeries.FracIdeal F,
      (∀ k : Fin m, plateauLen (toLaurentVec α) (k.1 + 1) = h k ∧
        renewalMark hr (toLaurentVec α) (k.1 + 1) = ξ k) →
      renewalEpoch (toLaurentVec α) m = ((∑ k : Fin m, h k : ℕ) : ℕ∞)) ∧
    MeasurableSet[(isStoppingTime_stopHorizon (F := F) (r := r)
        (∑ k : Fin m, h k)).measurableSpace]
      {α : Fin r → LaurentSeries.FracIdeal F |
        ∀ k : Fin m, plateauLen (toLaurentVec α) (k.1 + 1) = h k ∧
          renewalMark hr (toLaurentVec α) (k.1 + 1) = ξ k} ∧
    haarProd F r
      {α : Fin r → LaurentSeries.FracIdeal F |
        ∀ k : Fin m, plateauLen (toLaurentVec α) (k.1 + 1) = h k ∧
          renewalMark hr (toLaurentVec α) (k.1 + 1) = ξ k} =
      ∏ k : Fin m, ((1 - ((Fintype.card F : ℝ≥0∞) ^ r)⁻¹) *
        (((Fintype.card F : ℝ≥0∞) ^ r)⁻¹) ^ (h k - 1) *
        (Nat.card (Projectivization F (Fin r → F)) : ℝ≥0∞)⁻¹) := by
  induction m with
  | zero =>
    have huniv : {α : Fin r → LaurentSeries.FracIdeal F |
        ∀ k : Fin 0, plateauLen (toLaurentVec α) (k.1 + 1) = h k ∧
          renewalMark hr (toLaurentVec α) (k.1 + 1) = ξ k} = Set.univ := by
      ext α; simp
    refine ⟨fun α _ ↦ by simp, ?_, ?_⟩
    · rw [huniv]
      exact @MeasurableSet.univ _
        (isStoppingTime_stopHorizon (F := F) (r := r) (∑ k : Fin 0, h k)).measurableSpace
    · rw [huniv, measure_univ, Finset.univ_eq_empty, Finset.prod_empty]
  | succ m ih =>
    let h' : Fin m → ℕ := fun j ↦ h (Fin.castSucc j)
    let ξ' : Fin m → Projectivization F (Fin r → F) := fun j ↦ ξ (Fin.castSucc j)
    obtain ⟨hepoch_prev, hA_stop, hA_meas⟩ := ih h' (fun j ↦ hh (Fin.castSucc j)) ξ'
    set s := ∑ j : Fin m, h' j
    set hm_last := h (Fin.last m)
    set ξ_last := ξ (Fin.last m)
    have hhm_pos : 1 ≤ hm_last := hh (Fin.last m)
    have hsum_succ : (∑ k : Fin (m + 1), h k) = s + hm_last := Fin.sum_univ_castSucc h
    let A := {α : Fin r → LaurentSeries.FracIdeal F |
      ∀ j : Fin m, plateauLen (toLaurentVec α) (j.1 + 1) = h' j ∧
        renewalMark hr (toLaurentVec α) (j.1 + 1) = ξ' j}
    have hsplit : {α : Fin r → LaurentSeries.FracIdeal F |
        ∀ k : Fin (m + 1), plateauLen (toLaurentVec α) (k.1 + 1) = h k ∧
          renewalMark hr (toLaurentVec α) (k.1 + 1) = ξ k} =
        (A ∩ {α | ∀ u, s ≤ u → u < s + (hm_last - 1) →
            residualVec (toLaurentVec α) u = 0}) ∩
          {α | ∃ hv : residualVec (toLaurentVec α) (s + (hm_last - 1)) ≠ 0,
            Projectivization.mk F (residualVec (toLaurentVec α) (s + (hm_last - 1))) hv =
              ξ_last} := by
      ext α
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, A, and_assoc]
      constructor
      · intro hall
        have hprev : ∀ j : Fin m, plateauLen (toLaurentVec α) (j.1 + 1) = h' j ∧
            renewalMark hr (toLaurentVec α) (j.1 + 1) = ξ' j :=
          fun j ↦ hall (Fin.castSucc j)
        have hlast := (plateauLen_and_mark_succ_iff hhm_pos
          (hepoch_prev α hprev) ξ_last).mp (hall (Fin.last m))
        exact ⟨hprev, hlast⟩
      · rintro ⟨hprev, hzero, hmark⟩ k
        refine Fin.lastCases ?_ hprev k
        exact (plateauLen_and_mark_succ_iff hhm_pos
          (hepoch_prev α hprev) ξ_last).mpr ⟨hzero, hmark⟩
    obtain ⟨hB_stop, hB_meas⟩ := haarProd_inter_residualVec_zero_Ico s (hm_last - 1) hA_stop
    refine ⟨?_, ?_, ?_⟩
    · intro α hall
      have hmem : α ∈ (A ∩ {α | ∀ u, s ≤ u → u < s + (hm_last - 1) →
            residualVec (toLaurentVec α) u = 0}) ∩
          {α | ∃ hv : residualVec (toLaurentVec α) (s + (hm_last - 1)) ≠ 0,
            Projectivization.mk F (residualVec (toLaurentVec α) (s + (hm_last - 1))) hv =
              ξ_last} := by
        rw [← hsplit]; exact hall
      rcases hmem with ⟨⟨hprev, hzero⟩, hv, -⟩
      rw [hsum_succ]
      refine (renewalEpoch_succ_eq_coe_iff (hepoch_prev α hprev)).mpr ⟨by omega, ?_, ?_⟩
      · rw [show s + hm_last - 1 = s + (hm_last - 1) by omega]
        exact jumpInd_eq_one_iff.mpr hv
      · intro u hsu _
        exact jumpInd_eq_zero_iff.mpr (hzero u hsu (by omega))
    · rw [hsplit, hsum_succ]
      have hmono₁ : (isStoppingTime_stopHorizon (F := F) (r := r)
          (s + (hm_last - 1))).measurableSpace ≤
          (isStoppingTime_stopHorizon_add (F := F) (r := r)
            (s + (hm_last - 1)) 1).measurableSpace :=
        IsStoppingTime.measurableSpace_mono
          (isStoppingTime_stopHorizon (s + (hm_last - 1)))
          (isStoppingTime_stopHorizon_add (s + (hm_last - 1)) 1)
          fun _ ↦ Nat.cast_le.mpr (Nat.le_add_right _ 1)
      have hmono₂ : (isStoppingTime_stopHorizon_add (F := F) (r := r)
          (s + (hm_last - 1)) 1).measurableSpace ≤
          (isStoppingTime_stopHorizon (F := F) (r := r) (s + hm_last)).measurableSpace :=
        IsStoppingTime.measurableSpace_mono
          (isStoppingTime_stopHorizon_add (s + (hm_last - 1)) 1)
          (isStoppingTime_stopHorizon (s + hm_last))
          fun α ↦ Nat.cast_le.mpr
            (stopHorizon_add_one_le_of_lt (toLaurentVec α) (by omega))
      have hmark_set : {α : Fin r → LaurentSeries.FracIdeal F |
          ∃ hv : residualVec (toLaurentVec α) (s + (hm_last - 1)) ≠ 0,
            Projectivization.mk F (residualVec (toLaurentVec α) (s + (hm_last - 1))) hv =
              ξ_last} =
          (fun α ↦ residualVec (toLaurentVec α) (s + (hm_last - 1))) ⁻¹'
            (lineFinset ξ_last : Set (Fin r → F)) := by
        ext α; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Finset.mem_coe, mem_lineFinset_iff]
      rw [hmark_set]
      exact hmono₂ _ ((hmono₁ _ hB_stop).inter
        (@measurable_residualVec F _ _ r (s + (hm_last - 1)) _ trivial))
    · rw [hsplit,
        haarProd_inter_residualVec_projectivization_eq hr (s + (hm_last - 1)) hB_stop ξ_last,
        hB_meas, hA_meas, Fin.prod_univ_castSucc]
      dsimp only [h', ξ', hm_last, ξ_last]
      ring

/-- Exact joint cylinder factorization of the inter-renewal plateau lengths $(H_1, \dots, H_m)$
and projective marks $(\Xi_1, \dots, \Xi_m)$ for $r \ge 1$ and $h_1, \dots, h_m \ge 1$. -/
theorem haarProd_plateauLen_renewalMark_cylinder (hr : 1 ≤ r) (m : ℕ)
    (h : Fin m → ℕ) (hh : ∀ k : Fin m, 1 ≤ h k)
    (ξ : Fin m → Projectivization F (Fin r → F)) :
    haarProd F r
        {α | ∀ k : Fin m, plateauLen (toLaurentVec α) (k.1 + 1) = h k ∧
          renewalMark hr (toLaurentVec α) (k.1 + 1) = ξ k} =
      ∏ k : Fin m, ((1 - ((Fintype.card F : ℝ≥0∞) ^ r)⁻¹) *
        (((Fintype.card F : ℝ≥0∞) ^ r)⁻¹) ^ (h k - 1) *
        (Nat.card (Projectivization F (Fin r → F)) : ℝ≥0∞)⁻¹) :=
  (plateauLen_renewalMark_cylinder_aux hr m h hh ξ).2.2

/-- For $r \ge 1$, the plateau lengths $(H_1, \dots, H_m)$ at positive integer values factor into a
product of geometric point masses. -/
theorem haarProd_plateauLen_cylinder_of_pos (hr : 1 ≤ r) (m : ℕ)
    (h : Fin m → ℕ) (hh : ∀ k : Fin m, 1 ≤ h k) :
    haarProd F r
        {α | ∀ k : Fin m, plateauLen (toLaurentVec α) (k.1 + 1) = h k} =
      ∏ k : Fin m, ((1 - ((Fintype.card F : ℝ≥0∞) ^ r)⁻¹) *
        (((Fintype.card F : ℝ≥0∞) ^ r)⁻¹) ^ (h k - 1)) := by
  classical
  let _ : Fintype (Projectivization F (Fin r → F)) :=
    Fintype.ofFinite (Projectivization F (Fin r → F))
  have hunion : {α : Fin r → LaurentSeries.FracIdeal F |
      ∀ k : Fin m, plateauLen (toLaurentVec α) (k.1 + 1) = h k} =
      ⋃ ξ ∈ (Finset.univ : Finset (Fin m → Projectivization F (Fin r → F))),
        {α | ∀ k : Fin m, plateauLen (toLaurentVec α) (k.1 + 1) = h k ∧
          renewalMark hr (toLaurentVec α) (k.1 + 1) = ξ k} := by
    ext α
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_true_left]
    exact ⟨fun hp ↦ ⟨fun k ↦ renewalMark hr (toLaurentVec α) (k.1 + 1), fun k ↦ ⟨hp k, rfl⟩⟩,
      fun ⟨_, hξ⟩ k ↦ (hξ k).1⟩
  have hdisj : ((Finset.univ : Finset (Fin m → Projectivization F (Fin r → F))) :
      Set (Fin m → Projectivization F (Fin r → F))).PairwiseDisjoint
      (fun ξ ↦ {α : Fin r → LaurentSeries.FracIdeal F |
        ∀ k : Fin m, plateauLen (toLaurentVec α) (k.1 + 1) = h k ∧
          renewalMark hr (toLaurentVec α) (k.1 + 1) = ξ k}) := by
    intro ξ₁ _ ξ₂ _ hne
    refine Set.disjoint_left.mpr fun α h₁ h₂ ↦ hne (funext fun k ↦ ?_)
    exact (h₁ k).2.symm.trans (h₂ k).2
  have hmeas : ∀ ξ : Fin m → Projectivization F (Fin r → F),
      MeasurableSet {α : Fin r → LaurentSeries.FracIdeal F |
        ∀ k : Fin m, plateauLen (toLaurentVec α) (k.1 + 1) = h k ∧
          renewalMark hr (toLaurentVec α) (k.1 + 1) = ξ k} :=
    fun ξ ↦ (isStoppingTime_stopHorizon (F := F) (r := r) (∑ k : Fin m, h k)).measurableSpace_le _
      (plateauLen_renewalMark_cylinder_aux hr m h hh ξ).2.1
  have hpcard_pos : 0 < Nat.card (Projectivization F (Fin r → F)) :=
    natCard_projectivization_pos (F := F) hr
  have hcard_univ : (Finset.univ : Finset (Fin m → Projectivization F (Fin r → F))).card =
      Nat.card (Projectivization F (Fin r → F)) ^ m := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_eq_nat_card]
  rw [hunion, measure_biUnion_finset hdisj (fun ξ _ ↦ hmeas ξ)]
  simp_rw [haarProd_plateauLen_renewalMark_cylinder hr m h hh, Finset.sum_const, nsmul_eq_mul,
    hcard_univ, Nat.cast_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.inv_pow]
  set P := (Nat.card (Projectivization F (Fin r → F)) : ℝ≥0∞) ^ m
  have hP_ne_zero : P ≠ 0 := pow_ne_zero m (by positivity)
  have hP_ne_top : P ≠ ∞ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  calc
    P * ((∏ x : Fin m, ((1 - ((Fintype.card F : ℝ≥0∞) ^ r)⁻¹) *
        (((Fintype.card F : ℝ≥0∞) ^ r)⁻¹) ^ (h x - 1))) * P⁻¹)
      = (∏ x : Fin m, ((1 - ((Fintype.card F : ℝ≥0∞) ^ r)⁻¹) *
          (((Fintype.card F : ℝ≥0∞) ^ r)⁻¹) ^ (h x - 1))) * (P * P⁻¹) := by ring
    _ = ∏ x : Fin m, ((1 - ((Fintype.card F : ℝ≥0∞) ^ r)⁻¹) *
          (((Fintype.card F : ℝ≥0∞) ^ r)⁻¹) ^ (h x - 1)) := by
        rw [ENNReal.mul_inv_cancel hP_ne_zero hP_ne_top, mul_one]

/-- For $r \ge 1$ and $j \ge 1$, the degenerate plateau event $\{H_j = 0\}$ has measure zero. -/
theorem haarProd_plateauLen_eq_zero {j : ℕ} (hr : 1 ≤ r) (hj : 1 ≤ j) :
    haarProd F r {α | plateauLen (toLaurentVec α) j = 0} = 0 := by
  have hae := ae_forall_renewalEpoch_ne_top (F := F) hr
  rw [ae_iff] at hae
  refine measure_mono_null ?_ hae
  intro α h0 hfin
  simp only [Set.mem_ofPred_eq] at h0
  have hle := renewalEpoch_add_one_le_succ (toLaurentVec α) (j - 1)
  rw [Nat.sub_add_cancel hj] at hle
  have h1 := hfin (j - 1)
  have h2 := hfin j
  cases hs1 : renewalEpoch (toLaurentVec α) (j - 1) with
  | top => exact h1 hs1
  | coe s1 =>
    cases hs2 : renewalEpoch (toLaurentVec α) j with
    | top => exact h2 hs2
    | coe s2 =>
      rw [hs1, hs2] at hle
      have hs12 : s1 + 1 ≤ s2 := by exact_mod_cast hle
      rw [plateauLen_def, hs1, hs2, ENat.toNat_sub (ENat.natCast_ne_top s1),
        ENat.toNat_natCast, ENat.toNat_natCast] at h0
      omega

private theorem tsum_geom_jumpProb (hr : 1 ≤ r) :
    (∑' d : ℕ, (1 - ((Fintype.card F : ℝ≥0∞) ^ r)⁻¹) *
      (((Fintype.card F : ℝ≥0∞) ^ r)⁻¹) ^ d) = 1 := by
  have hq_gt_one : 1 < Fintype.card F := Fintype.one_lt_card
  have hinv_lt_one : ((Fintype.card F : ℝ≥0∞) ^ r)⁻¹ < 1 :=
    ENNReal.inv_lt_one.mpr (by exact_mod_cast one_lt_pow₀ hq_gt_one (by omega))
  have h1_sub_ne_zero : 1 - ((Fintype.card F : ℝ≥0∞) ^ r)⁻¹ ≠ 0 :=
    (tsub_pos_iff_lt.mpr hinv_lt_one).ne'
  have h1_sub_ne_top : 1 - ((Fintype.card F : ℝ≥0∞) ^ r)⁻¹ ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
    ENNReal.mul_inv_cancel h1_sub_ne_zero h1_sub_ne_top]

/-- Exact geometric point-mass formula $\mathbb{P}(H_j = h) = (1 - q^{-r}) (q^{-r})^{h - 1}$ in
`ℝ≥0∞` for $r \ge 1$, $j \ge 1$, and $h \ge 1$. -/
theorem haarProd_plateauLen_eq {j h : ℕ} (hr : 1 ≤ r) (hj : 1 ≤ j) (hh : 1 ≤ h) :
    haarProd F r {α | plateauLen (toLaurentVec α) j = h} =
      (1 - ((Fintype.card F : ℝ≥0∞) ^ r)⁻¹) *
        (((Fintype.card F : ℝ≥0∞) ^ r)⁻¹) ^ (h - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k + 1 := ⟨j - 1, by omega⟩
  have hae : haarProd F r
      ({α : Fin r → LaurentSeries.FracIdeal F |
        ∀ i : Fin k, 1 ≤ plateauLen (toLaurentVec α) (i.1 + 1)}ᶜ) = 0 := by
    have hcompl : ({α : Fin r → LaurentSeries.FracIdeal F |
        ∀ i : Fin k, 1 ≤ plateauLen (toLaurentVec α) (i.1 + 1)}ᶜ) =
        ⋃ i : Fin k, {α | plateauLen (toLaurentVec α) (i.1 + 1) = 0} := by
      ext α; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le, Nat.lt_one_iff,
        Set.mem_iUnion]
    rw [hcompl]
    exact measure_iUnion_null fun i ↦ haarProd_plateauLen_eq_zero hr (Nat.le_add_left 1 i.1)
  rw [measure_eq_inter_of_compl_null _ _ hae]
  have hstep : ∀ (m : ℕ),
      (∑' u : Fin m → ℕ, ∏ i : Fin m,
        ((1 - ((Fintype.card F : ℝ≥0∞) ^ r)⁻¹) *
          (((Fintype.card F : ℝ≥0∞) ^ r)⁻¹) ^ u i)) = 1 := by
    intro m
    induction m with
    | zero =>
      rw [tsum_eq_single (fun _ ↦ 0)]
      · simp
      · intro u hu
        exact absurd (Subsingleton.elim u (fun _ ↦ 0)) hu
    | succ m ih =>
      let e : (Fin m → ℕ) × ℕ ≃ (Fin (m + 1) → ℕ) :=
        { toFun := fun p ↦ Fin.snoc (α := fun _ ↦ ℕ) p.1 p.2
          invFun := fun f ↦ (fun i ↦ f (Fin.castSucc i), f (Fin.last m))
          left_inv := fun ⟨f, x⟩ ↦ Prod.ext
            (funext fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ ℕ) x f i)
            (Fin.snoc_last (α := fun _ ↦ ℕ) x f)
          right_inv := fun f ↦ funext fun i ↦ Fin.lastCases
            (Fin.snoc_last (α := fun _ ↦ ℕ) _ _)
            (fun j ↦ Fin.snoc_castSucc (α := fun _ ↦ ℕ) _ _ j) i }
      rw [← e.tsum_eq]
      simp_rw [show ∀ p : (Fin m → ℕ) × ℕ, e p = Fin.snoc (α := fun _ ↦ ℕ) p.1 p.2 from fun _ ↦ rfl,
        Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
      rw [tsum_prod (f := fun (u : Fin m → ℕ) (d : ℕ) ↦
        (∏ x : Fin m, ((1 - ((Fintype.card F : ℝ≥0∞) ^ r)⁻¹) *
          (((Fintype.card F : ℝ≥0∞) ^ r)⁻¹) ^ u x)) *
        ((1 - ((Fintype.card F : ℝ≥0∞) ^ r)⁻¹) * (((Fintype.card F : ℝ≥0∞) ^ r)⁻¹) ^ d)),
        tsum_congr fun _ ↦ by rw [ENNReal.tsum_mul_left, tsum_geom_jumpProb (F := F) hr, mul_one]]
      exact ih
  have hunion : {α : Fin r → LaurentSeries.FracIdeal F |
      plateauLen (toLaurentVec α) (k + 1) = h} ∩
      {α | ∀ i : Fin k, 1 ≤ plateauLen (toLaurentVec α) (i.1 + 1)} =
      ⋃ u : Fin k → ℕ,
        {α | ∀ i : Fin (k + 1),
          plateauLen (toLaurentVec α) (i.1 + 1) =
            Fin.snoc (α := fun _ ↦ ℕ) (fun i ↦ u i + 1) h i} := by
    ext α
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨hhk, hpos⟩
      refine ⟨fun i ↦ plateauLen (toLaurentVec α) (i.1 + 1) - 1, fun i ↦ ?_⟩
      refine Fin.lastCases ?_ ?_ i
      · simpa [Fin.snoc_last] using hhk
      · intro j
        have hj := hpos j
        simp only [Fin.val_castSucc, Fin.snoc_castSucc]; omega
    · rintro ⟨u, hu⟩
      refine ⟨?_, fun j ↦ ?_⟩
      · simpa [Fin.snoc_last] using hu (Fin.last k)
      · have hj := hu (Fin.castSucc j)
        simp only [Fin.val_castSucc, Fin.snoc_castSucc] at hj
        omega
  have hdisj : Pairwise fun u₁ u₂ : Fin k → ℕ ↦ Disjoint
      {α : Fin r → LaurentSeries.FracIdeal F |
        ∀ i : Fin (k + 1),
          plateauLen (toLaurentVec α) (i.1 + 1) =
            Fin.snoc (α := fun _ ↦ ℕ) (fun i ↦ u₁ i + 1) h i}
      {α | ∀ i : Fin (k + 1),
          plateauLen (toLaurentVec α) (i.1 + 1) =
            Fin.snoc (α := fun _ ↦ ℕ) (fun i ↦ u₂ i + 1) h i} := by
    intro u₁ u₂ hne
    refine Set.disjoint_left.mpr fun α h₁ h₂ ↦ hne (funext fun j ↦ ?_)
    have e₁ := h₁ (Fin.castSucc j); simp only [Fin.val_castSucc, Fin.snoc_castSucc] at e₁
    have e₂ := h₂ (Fin.castSucc j); simp only [Fin.val_castSucc, Fin.snoc_castSucc] at e₂
    omega
  have hmeas : ∀ u : Fin k → ℕ, MeasurableSet
      {α : Fin r → LaurentSeries.FracIdeal F |
        ∀ i : Fin (k + 1),
          plateauLen (toLaurentVec α) (i.1 + 1) =
            Fin.snoc (α := fun _ ↦ ℕ) (fun i ↦ u i + 1) h i} := by
    intro u
    have hi : {α : Fin r → LaurentSeries.FracIdeal F |
        ∀ i : Fin (k + 1),
          plateauLen (toLaurentVec α) (i.1 + 1) =
            Fin.snoc (α := fun _ ↦ ℕ) (fun i ↦ u i + 1) h i} =
        ⋂ i : Fin (k + 1),
          {α | plateauLen (toLaurentVec α) (i.1 + 1) =
            Fin.snoc (α := fun _ ↦ ℕ) (fun i ↦ u i + 1) h i} := by
      ext α; simp
    rw [hi]
    exact MeasurableSet.iInter fun i ↦
      measurable_plateauLen (i.1 + 1) (measurableSet_singleton _)
  rw [hunion, measure_iUnion hdisj hmeas]
  have hterm : ∀ u : Fin k → ℕ,
      haarProd F r {α | ∀ i : Fin (k + 1),
        plateauLen (toLaurentVec α) (i.1 + 1) =
          Fin.snoc (α := fun _ ↦ ℕ) (fun i ↦ u i + 1) h i} =
      (∏ i : Fin k, ((1 - ((Fintype.card F : ℝ≥0∞) ^ r)⁻¹) *
        (((Fintype.card F : ℝ≥0∞) ^ r)⁻¹) ^ u i)) *
      ((1 - ((Fintype.card F : ℝ≥0∞) ^ r)⁻¹) *
        (((Fintype.card F : ℝ≥0∞) ^ r)⁻¹) ^ (h - 1)) := by
    intro u
    rw [haarProd_plateauLen_cylinder_of_pos hr (k + 1) _ (fun i ↦ by
      refine Fin.lastCases ?_ (fun _ ↦ ?_) i
      · simpa [Fin.snoc_last] using hh
      · simp [Fin.snoc_castSucc]), Fin.prod_univ_castSucc]
    simp [Fin.snoc_castSucc, Fin.snoc_last]
  simp_rw [hterm, ENNReal.tsum_mul_right, hstep k, one_mul]

/-- Real-valued geometric plateau distribution
$\mathbb{P}(H_j = h) = (1 - q^{-r}) q^{-r (h - 1)}$ for $r \ge 1$, $j \ge 1$, and $h \ge 1$. -/
theorem haarProd_real_plateauLen_eq {j h : ℕ} (hr : 1 ≤ r) (hj : 1 ≤ j) (hh : 1 ≤ h) :
    (haarProd F r).real {α | plateauLen (toLaurentVec α) j = h} =
      (1 - ((Fintype.card F : ℝ) ^ r)⁻¹) * ((Fintype.card F : ℝ) ^ r) ^ (-((h : ℤ) - 1)) := by
  have hq_ge : (1 : ℝ≥0∞) ≤ (Fintype.card F : ℝ≥0∞) ^ r :=
    one_le_pow₀ (by exact_mod_cast Fintype.card_pos (α := F))
  have hinv_le : ((Fintype.card F : ℝ≥0∞) ^ r)⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hq_ge
  rw [Measure.real_def, haarProd_plateauLen_eq hr hj hh, ENNReal.toReal_mul,
    ENNReal.toReal_sub_of_le hinv_le ENNReal.one_ne_top, ENNReal.toReal_one,
    ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast]
  congr 1
  have hz : -((h : ℤ) - 1) = -(((h - 1 : ℕ) : ℤ)) := by omega
  rw [hz, zpow_neg, zpow_natCast, inv_pow]

/-- Mutual independence of the inter-renewal plateau lengths $(H_{k+1})_{k \ge 0}$ for
$r \ge 1$. -/
theorem iIndepFun_plateauLen (hr : 1 ≤ r) :
    iIndepFun (fun (k : ℕ) α ↦ plateauLen (toLaurentVec α) (k + 1)) (haarProd F r) := by
  refine iIndepFun_of_cylinder_countable _ (fun k ↦ measurable_plateauLen (k + 1)) fun M h ↦ ?_
  by_cases hh : ∀ k : Fin M, 1 ≤ h k
  · rw [haarProd_plateauLen_cylinder_of_pos hr M h hh]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    exact (haarProd_plateauLen_eq hr (Nat.le_add_left 1 k.1) (hh k)).symm
  · push Not at hh
    rcases hh with ⟨k₀, hk₀⟩
    have hk₀_zero : h k₀ = 0 := by omega
    have hlhs : haarProd F r
        {α | ∀ k : Fin M, plateauLen (toLaurentVec α) (k.1 + 1) = h k} = 0 :=
      measure_mono_null (fun α hall ↦ hk₀_zero ▸ hall k₀)
        (haarProd_plateauLen_eq_zero hr (Nat.le_add_left 1 k₀.1))
    rw [hlhs]; symm
    refine Finset.prod_eq_zero (Finset.mem_univ k₀) ?_
    rw [hk₀_zero]
    exact haarProd_plateauLen_eq_zero hr (Nat.le_add_left 1 k₀.1)

/-- Identical distribution of any two plateau lengths $H_i$ and $H_j$ ($i, j \ge 1$,
$r \ge 1$). -/
theorem identDistrib_plateauLen {i j : ℕ} (hr : 1 ≤ r) (hi : 1 ≤ i) (hj : 1 ≤ j) :
    IdentDistrib (fun α ↦ plateauLen (toLaurentVec α) i)
      (fun α ↦ plateauLen (toLaurentVec α) j) (haarProd F r) (haarProd F r) := by
  have hmi := measurable_plateauLen (F := F) (r := r) i
  have hmj := measurable_plateauLen (F := F) (r := r) j
  refine ⟨hmi.aemeasurable, hmj.aemeasurable, measure_eq_of_singleton_countable fun h ↦ ?_⟩
  rw [Measure.map_apply hmi MeasurableSet.of_discrete,
    Measure.map_apply hmj MeasurableSet.of_discrete]
  cases h with
  | zero =>
    change haarProd F r {α | plateauLen (toLaurentVec α) i = 0} =
      haarProd F r {α | plateauLen (toLaurentVec α) j = 0}
    rw [haarProd_plateauLen_eq_zero hr hi, haarProd_plateauLen_eq_zero hr hj]
  | succ k =>
    change haarProd F r {α | plateauLen (toLaurentVec α) i = k + 1} =
      haarProd F r {α | plateauLen (toLaurentVec α) j = k + 1}
    rw [haarProd_plateauLen_eq hr hi (Nat.le_add_left 1 k),
      haarProd_plateauLen_eq hr hj (Nat.le_add_left 1 k)]

/-- Expected plateau length $\mathbb{E}[H_j] = 1 / (1 - q^{-r})$ for $r \ge 1$ and $j \ge 1$. -/
theorem integral_plateauLen {j : ℕ} (hr : 1 ≤ r) (hj : 1 ≤ j) :
    ∫ α, (plateauLen (toLaurentVec α) j : ℝ) ∂(haarProd F r) =
      1 / (1 - ((Fintype.card F : ℝ) ^ r)⁻¹) := by
  set c : ℝ := ((Fintype.card F : ℝ) ^ r)⁻¹
  have hq_gt_one : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hqr_gt_one : 1 < (Fintype.card F : ℝ) ^ r := one_lt_pow₀ hq_gt_one (by omega)
  have hc_pos : 0 < c := by positivity
  have hc_lt_one : c < 1 := inv_lt_one_of_one_lt₀ hqr_gt_one
  have h1c_pos : 0 < 1 - c := sub_pos.mpr hc_lt_one
  have hm := measurable_plateauLen (F := F) (r := r) j
  have hm_real : Measurable (fun α ↦ (plateauLen (toLaurentVec α) j : ℝ)) :=
    Measurable.of_discrete.comp hm
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _) hm_real.aestronglyMeasurable]
  have hpoint : ∀ α : Fin r → LaurentSeries.FracIdeal F,
      ENNReal.ofReal (plateauLen (toLaurentVec α) j : ℝ) =
        ∑' n : ℕ, Set.indicator {β | plateauLen (toLaurentVec β) j = n + 1}
          (fun _ ↦ ((n + 1 : ℕ) : ℝ≥0∞)) α := by
    intro α
    rw [ENNReal.ofReal_natCast]
    cases hp : plateauLen (toLaurentVec α) j with
    | zero =>
      simp [Set.indicator_of_notMem, hp]
    | succ k =>
      symm; rw [tsum_eq_single k]
      · simp [Set.indicator_of_mem, hp]
      · intro n hnk
        rw [Set.indicator_of_notMem]
        simp only [Set.mem_ofPred_eq, hp]; omega
  simp_rw [hpoint]
  have hmeas_set : ∀ n : ℕ,
      MeasurableSet {β : Fin r → LaurentSeries.FracIdeal F |
        plateauLen (toLaurentVec β) j = n + 1} :=
    fun n ↦ hm (measurableSet_singleton (n + 1))
  rw [lintegral_tsum fun n ↦ (measurable_const.indicator (hmeas_set n)).aemeasurable]
  have hc_enn : ENNReal.ofReal c = ((Fintype.card F : ℝ≥0∞) ^ r)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_natCast]
  have hterm : ∀ n : ℕ,
      ∫⁻ α, Set.indicator {β : Fin r → LaurentSeries.FracIdeal F |
          plateauLen (toLaurentVec β) j = n + 1}
        (fun _ ↦ ((n + 1 : ℕ) : ℝ≥0∞)) α ∂(haarProd F r) =
      ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * ((1 - c) * c ^ n)) := by
    intro n
    rw [lintegral_indicator_const (hmeas_set n),
      haarProd_plateauLen_eq hr hj (Nat.le_add_left 1 n), Nat.add_sub_cancel,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_mul h1c_pos.le, ENNReal.ofReal_sub _ hc_pos.le, ENNReal.ofReal_one,
      ENNReal.ofReal_pow hc_pos.le, hc_enn]
  simp_rw [hterm]
  have hsum_real : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ((1 - c) * c ^ n))
      (1 / (1 - c)) := by
    have h1 := hasSum_geometric_of_lt_one hc_pos.le hc_lt_one
    have h2 := hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := c)
      (by rwa [Real.norm_of_nonneg hc_pos.le])
    have hadd : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * c ^ n)
        ((1 - c)⁻¹ + c / (1 - c) ^ 2) := by
      simpa [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm] using h2.add h1
    have hmul : HasSum (fun n : ℕ ↦ (1 - c) * (((n + 1 : ℕ) : ℝ) * c ^ n))
        ((1 - c) * ((1 - c)⁻¹ + c / (1 - c) ^ 2)) := hadd.mul_left (1 - c)
    have hval : (1 - c) * ((1 - c)⁻¹ + c / (1 - c) ^ 2) = 1 / (1 - c) := by
      have h1c_ne : 1 - c ≠ 0 := h1c_pos.ne'
      field_simp [h1c_ne]; ring
    rw [← hval]
    refine hmul.congr_fun fun n ↦ ?_
    ring
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_real.summable,
    hsum_real.tsum_eq, ENNReal.toReal_ofReal (by positivity)]

end PlateauLaws

end Papers.arxiv_2608_06299
