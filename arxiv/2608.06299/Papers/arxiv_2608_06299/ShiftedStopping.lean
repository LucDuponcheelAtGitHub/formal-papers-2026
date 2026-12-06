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

public import Papers.arxiv_2608_06299.Renewal

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Shifted Stopping Filtrations, Freshness at Shifted Stopping Times, and Kernel-Growth Epochs

This module constructs the depth-$n$ shifted filtration
$(\mathcal{G}_{n, k})_{k \ge 0} = (\mathcal{F}_{T_n + k})_{k \ge 0}$ on $\mathfrak{p}^r$, proves
that $T_n + \sigma$ is a stopping time for $(\mathcal{F}_N)_{N \ge 0}$ with stopped
$\sigma$-algebra $\mathcal{F}_{T_n + \sigma} = \mathcal{G}_{n, \sigma}$ whenever $\sigma$ is a
stopping time for $(\mathcal{G}_{n, k})_{k \ge 0}$, establishes the conditional uniformity of the
fresh coefficient vector $\boldsymbol{u}_{T_n + \sigma + 1}$ given $\mathcal{G}_{n, \sigma}$ for
almost-surely finite shifted stopping times, and verifies that the kernel-growth epochs
$\tau_{n, j}$ ($j \ge 1$) are everywhere finite stopping times for $(\mathcal{G}_{n, k})_{k \ge 0}$,
adapted from Sanghoon Kwon, *Exact Renewal Laws for Minimal Common-Denominator Profiles in
Simultaneous Laurent-Series Approximation* (`arXiv:2608.06299v1`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Shifted filtration**: `shiftedFiltration`, `shiftedFiltration_apply`,
  `shiftedFiltration_zero`, and `iSup_shiftedFiltration_eq`.
- **Composite stopping times and stopped $\sigma$-algebras**:
  `measurableSet_coeffFiltration_inter_stopHorizon_eq`,
  `isStoppingTime_stopHorizon_add_stoppingTime`,
  `measurableSpace_stopHorizon_add_stoppingTime`,
  `isStoppingTime_stopHorizon_add_natStoppingTime`, and
  `measurableSpace_stopHorizon_add_natStoppingTime`.
- **Freshness at shifted stopping times**:
  `haarProd_inter_fresh_coeffVec_shiftedStopping`,
  `condExp_fresh_coeffVec_shiftedStopping_eq`,
  `haarProd_inter_fresh_coeffVec_shiftedStopping_nat`, and
  `condExp_fresh_coeffVec_shiftedStopping_nat_eq`.
- **Kernel-growth stopping times**: `shiftedNullity_eq_of_stopHorizon_add_le`,
  `measurable_shiftedNullity`, `isStoppingTime_kernelGrowthEpoch`,
  `kernelGrowthEpoch_coe_ne_top`, `ae_kernelGrowthEpoch_ne_top`,
  `shiftedFiltration_one_le_kernelGrowthEpoch`,
  `kernelGrowthEpoch_eq_of_stopHorizon_add_le`,
  `measurableSet_kernelGrowthEpoch_stopped_of_eq_on_coeffPrefix`, and
  `measurable_kernelGrowthEpoch_stopped`.

## Source correspondence (`arXiv:2608.06299v1`)

- Section 4 (`\label{sec:renewal}`, lines 1218–1284): shifted filtration
  $\mathcal{G}_{n, k} = \mathcal{F}_{T_n + k}$ (`shiftedFiltration`), auxiliary lemma on freshness
  at shifted stopping times (`isStoppingTime_stopHorizon_add_stoppingTime`,
  `measurableSpace_stopHorizon_add_stoppingTime`, `haarProd_inter_fresh_coeffVec_shiftedStopping`,
  `condExp_fresh_coeffVec_shiftedStopping_eq`), and stopping-time property of the kernel-growth
  epochs $\tau_{n, j}$ (`isStoppingTime_kernelGrowthEpoch`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_06299

section ShiftedFiltration

/-- Shifted filtration $(\mathcal{G}_{n, k})_{k \ge 0}$ on $\mathfrak{p}^r$ at fixed cancellation
depth $n$, defined by $\mathcal{G}_{n, k} = \mathcal{F}_{T_n + k}$. -/
noncomputable def shiftedFiltration (F : Type*) [Field F] [Fintype F] (r n : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (Fin r → LaurentSeries.FracIdeal F)) where
  seq k := (isStoppingTime_stopHorizon_add (F := F) (r := r) n k).measurableSpace
  mono' := fun k₁ k₂ hle ↦
    IsStoppingTime.measurableSpace_mono
      (isStoppingTime_stopHorizon_add n k₁)
      (isStoppingTime_stopHorizon_add n k₂)
      fun _ ↦ Nat.cast_le.mpr (Nat.add_le_add_left hle _)
  le' k := (isStoppingTime_stopHorizon_add (F := F) (r := r) n k).measurableSpace_le

/-- Evaluation of `shiftedFiltration` at shift index $k$. -/
@[simp, grind =] theorem shiftedFiltration_apply (F : Type*) [Field F] [Fintype F] (r n k : ℕ) :
    shiftedFiltration F r n k =
      (isStoppingTime_stopHorizon_add (F := F) (r := r) n k).measurableSpace := by rfl

/-- At shift $k = 0$, $\mathcal{G}_{n, 0}$ coincides with the stopped $\sigma$-algebra
$\mathcal{F}_{T_n}$. -/
theorem shiftedFiltration_zero (F : Type*) [Field F] [Fintype F] (r n : ℕ) :
    shiftedFiltration F r n 0 =
      (isStoppingTime_stopHorizon (F := F) (r := r) n).measurableSpace := by rfl

/-- The supremum $\sigma$-algebra of $(\mathcal{G}_{n, k})_{k \ge 0}$ equals the supremum
$\sigma$-algebra of $(\mathcal{F}_N)_{N \ge 0}$. -/
theorem iSup_shiftedFiltration_eq (F : Type*) [Field F] [Fintype F] (r n : ℕ) :
    (⨆ k, shiftedFiltration F r n k) = ⨆ N, coeffFiltration F r N := by
  refine le_antisymm (iSup_le fun k ↦ ?_) (iSup_le fun N ↦ ?_)
  · rw [shiftedFiltration_apply]
    exact (isStoppingTime_stopHorizon_add (F := F) (r := r) n k).measurableSpace_le'
  · have hconst : coeffFiltration F r N =
        (isStoppingTime_const (coeffFiltration F r) N).measurableSpace :=
      (IsStoppingTime.measurableSpace_const (coeffFiltration F r) N).symm
    have hle_shift : coeffFiltration F r N ≤ shiftedFiltration F r n N := by
      rw [hconst, shiftedFiltration_apply]
      exact IsStoppingTime.measurableSpace_mono
        (isStoppingTime_const (coeffFiltration F r) N)
        (isStoppingTime_stopHorizon_add n N)
        fun _ ↦ Nat.cast_le.mpr (Nat.le_add_left N _)
    exact hle_shift.trans (le_iSup (shiftedFiltration F r n).seq N)

end ShiftedFiltration

section ShiftedStoppingFreshness

variable {F : Type*} [Field F] [Fintype F] {r : ℕ}

/-- Decomposition rule: if $A \in \mathcal{G}_{n, k}$, then $A \cap \{T_n = m\} \in
\mathcal{F}_{m + k}$. -/
theorem measurableSet_coeffFiltration_inter_stopHorizon_eq (n k m : ℕ)
    {A : Set (Fin r → LaurentSeries.FracIdeal F)}
    (hA : MeasurableSet[shiftedFiltration F r n k] A) :
    MeasurableSet[coeffFiltration F r (m + k)]
      (A ∩ {α | stopHorizon (toLaurentVec α) n = m}) := by
  let hτ := isStoppingTime_stopHorizon_add (F := F) (r := r) n k
  rw [shiftedFiltration_apply] at hA
  have hmem : MeasurableSet[hτ.measurableSpace]
      (A ∩ {α | ((stopHorizon (toLaurentVec α) n + k : ℕ) : WithTop ℕ) =
        ((m + k : ℕ) : WithTop ℕ)}) :=
    hA.inter (hτ.measurableSet_eq_of_countable' (m + k))
  have hfilt := (hτ.measurableSet_inter_eq_iff A (m + k)).mp hmem
  convert hfilt using 2
  ext α
  have hcast : ((stopHorizon (toLaurentVec α) n + k : ℕ) : WithTop ℕ) =
      ((m + k : ℕ) : WithTop ℕ) ↔ stopHorizon (toLaurentVec α) n + k = m + k := by
    exact_mod_cast Iff.rfl
  change stopHorizon (toLaurentVec α) n = m ↔
    ((stopHorizon (toLaurentVec α) n + k : ℕ) : WithTop ℕ) = ((m + k : ℕ) : WithTop ℕ)
  rw [hcast]
  omega

private theorem add_withTop_le_nat_iff (m : ℕ) (x : WithTop ℕ) (N : ℕ) :
    (m : WithTop ℕ) + x ≤ (N : WithTop ℕ) ↔
      m ≤ N ∧ x ≤ ((N - m : ℕ) : WithTop ℕ) := by
  cases x with
  | top =>
    simp
  | coe s =>
    have h1 : (m : WithTop ℕ) + (s : ℕ) ≤ (N : WithTop ℕ) ↔ m + s ≤ N := by exact_mod_cast Iff.rfl
    have h2 : ((s : ℕ) : WithTop ℕ) ≤ ((N - m : ℕ) : WithTop ℕ) ↔ s ≤ N - m := by
      exact_mod_cast Iff.rfl
    change (m : WithTop ℕ) + ((s : ℕ) : WithTop ℕ) ≤ (N : WithTop ℕ) ↔
      m ≤ N ∧ ((s : ℕ) : WithTop ℕ) ≤ ((N - m : ℕ) : WithTop ℕ)
    rw [h1, h2]
    omega

/-- For any stopping time $\sigma$ with respect to $(\mathcal{G}_{n, k})_{k \ge 0}$, the composite
random time $R = T_n + \sigma$ is a stopping time with respect to $(\mathcal{F}_N)_{N \ge 0}$. -/
theorem isStoppingTime_stopHorizon_add_stoppingTime (n : ℕ)
    {σ : (Fin r → LaurentSeries.FracIdeal F) → WithTop ℕ}
    (hσ : IsStoppingTime (shiftedFiltration F r n) σ) :
    IsStoppingTime (coeffFiltration F r)
      (fun α ↦ (stopHorizon (toLaurentVec α) n : WithTop ℕ) + σ α) := by
  intro N
  change MeasurableSet[coeffFiltration F r N]
    {α | (stopHorizon (toLaurentVec α) n : WithTop ℕ) + σ α ≤ (N : WithTop ℕ)}
  have hdecomp : {α : Fin r → LaurentSeries.FracIdeal F |
      (stopHorizon (toLaurentVec α) n : WithTop ℕ) + σ α ≤ (N : WithTop ℕ)} =
      ⋃ m ∈ Finset.range (N + 1),
        ({α | σ α ≤ ((N - m : ℕ) : WithTop ℕ)} ∩
          {α | stopHorizon (toLaurentVec α) n = m}) := by
    ext α
    simp only [Set.mem_ofPred_eq, add_withTop_le_nat_iff, Set.mem_iUnion, Finset.mem_range,
      Set.mem_inter_iff]
    constructor
    · rintro ⟨hle, hσle⟩
      exact ⟨stopHorizon (toLaurentVec α) n, by omega, hσle, rfl⟩
    · rintro ⟨m, hm, hσle, rfl⟩
      exact ⟨by omega, hσle⟩
  rw [hdecomp]
  refine Finset.measurableSet_biUnion (m := coeffFiltration F r N) _ fun m hm ↦ ?_
  rw [Finset.mem_range] at hm
  have hadd : m + (N - m) = N := by omega
  have hstep := measurableSet_coeffFiltration_inter_stopHorizon_eq n (N - m) m (hσ (N - m))
  rwa [hadd] at hstep

/-- Exact equality of stopped $\sigma$-algebras $\mathcal{F}_{T_n + \sigma} =
\mathcal{G}_{n, \sigma}$ for every stopping time $\sigma$ relative to
$(\mathcal{G}_{n, k})_{k \ge 0}$. -/
theorem measurableSpace_stopHorizon_add_stoppingTime (n : ℕ)
    {σ : (Fin r → LaurentSeries.FracIdeal F) → WithTop ℕ}
    (hσ : IsStoppingTime (shiftedFiltration F r n) σ) :
    (isStoppingTime_stopHorizon_add_stoppingTime n hσ).measurableSpace =
      hσ.measurableSpace := by
  let hR := isStoppingTime_stopHorizon_add_stoppingTime n hσ
  ext A
  rw [IsStoppingTime.measurableSet hR A, IsStoppingTime.measurableSet hσ A,
    iSup_shiftedFiltration_eq F r n]
  refine and_congr_right fun _ ↦ ⟨fun hRA k ↦ ?_, fun hσA N ↦ ?_⟩
  · rw [shiftedFiltration_apply]
    refine measurableSet_stopped_of_nat (isStoppingTime_stopHorizon_add n k) fun N ↦ ?_
    have hσk :
        MeasurableSet[(isStoppingTime_stopHorizon_add (F := F) (r := r) n k).measurableSpace]
          {α | σ α ≤ (k : WithTop ℕ)} := hσ k
    have hpiece₂ : MeasurableSet[coeffFiltration F r N]
        ({α | σ α ≤ (k : WithTop ℕ)} ∩
          {α | ((stopHorizon (toLaurentVec α) n + k : ℕ) : WithTop ℕ) ≤ (N : WithTop ℕ)}) :=
      ((IsStoppingTime.measurableSet (isStoppingTime_stopHorizon_add n k) _).mp hσk).2 N
    convert (hRA N).inter hpiece₂ using 1
    ext α
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    have hcast_le : ((stopHorizon (toLaurentVec α) n + k : ℕ) : WithTop ℕ) ≤ (N : WithTop ℕ) ↔
        stopHorizon (toLaurentVec α) n + k ≤ N := by exact_mod_cast Iff.rfl
    refine ⟨fun ⟨⟨hA, hlek⟩, hkN⟩ ↦ ⟨⟨hA, ?_⟩, hlek, hcast_le.mpr hkN⟩,
      fun ⟨⟨hA, _⟩, hlek, hkN⟩ ↦ ⟨⟨hA, hlek⟩, hcast_le.mp hkN⟩⟩
    have hlek' : σ α ≤ (k : WithTop ℕ) := hlek
    calc
      (stopHorizon (toLaurentVec α) n : WithTop ℕ) + σ α
        ≤ (stopHorizon (toLaurentVec α) n : WithTop ℕ) + (k : WithTop ℕ) := by gcongr
      _ = ((stopHorizon (toLaurentVec α) n + k : ℕ) : WithTop ℕ) := (Nat.cast_add _ _).symm
      _ ≤ (N : WithTop ℕ) := hcast_le.mpr hkN
  · change MeasurableSet[coeffFiltration F r N]
      (A ∩ {α | (stopHorizon (toLaurentVec α) n : WithTop ℕ) + σ α ≤ (N : WithTop ℕ)})
    have hdecomp : A ∩ {α : Fin r → LaurentSeries.FracIdeal F |
        (stopHorizon (toLaurentVec α) n : WithTop ℕ) + σ α ≤ (N : WithTop ℕ)} =
        ⋃ m ∈ Finset.range (N + 1),
          ((A ∩ {α | σ α ≤ ((N - m : ℕ) : WithTop ℕ)}) ∩
            {α | stopHorizon (toLaurentVec α) n = m}) := by
      ext α
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, add_withTop_le_nat_iff, Set.mem_iUnion,
        Finset.mem_range]
      constructor
      · rintro ⟨hA, hle, hσle⟩
        exact ⟨stopHorizon (toLaurentVec α) n, by omega, ⟨hA, hσle⟩, rfl⟩
      · rintro ⟨m, hm, ⟨hA, hσle⟩, rfl⟩
        exact ⟨hA, by omega, hσle⟩
    rw [hdecomp]
    refine Finset.measurableSet_biUnion (m := coeffFiltration F r N) _ fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    have hadd : m + (N - m) = N := by omega
    have hstep := measurableSet_coeffFiltration_inter_stopHorizon_eq n (N - m) m (hσA (N - m))
    rwa [hadd] at hstep

private theorem add_withTop_eq_nat_iff (m : ℕ) (x : WithTop ℕ) (N : ℕ) :
    (m : WithTop ℕ) + x = (N : WithTop ℕ) ↔
      x ≠ ⊤ ∧ m + x.untopD 0 = N := by
  cases x with
  | top =>
    simp
  | coe s =>
    have h1 : (m : WithTop ℕ) + ((s : ℕ) : WithTop ℕ) = (N : WithTop ℕ) ↔ m + s = N := by
      exact_mod_cast Iff.rfl
    have hne : ((s : ℕ) : WithTop ℕ) ≠ ⊤ := WithTop.coe_ne_top
    have huntop : (((s : ℕ) : WithTop ℕ).untopD 0) = s := rfl
    change (m : WithTop ℕ) + ((s : ℕ) : WithTop ℕ) = (N : WithTop ℕ) ↔
      ((s : ℕ) : WithTop ℕ) ≠ ⊤ ∧ m + (((s : ℕ) : WithTop ℕ).untopD 0) = N
    rw [h1, huntop]
    exact ⟨fun h ↦ ⟨hne, h⟩, fun h ↦ h.2⟩

private theorem withTop_eq_top_iff_forall_ne (x : WithTop ℕ) :
    x = ⊤ ↔ ∀ k : ℕ, x ≠ (k : WithTop ℕ) := by
  cases x with
  | top =>
    simp
  | coe s =>
    refine ⟨fun h ↦ (WithTop.coe_ne_top h).elim, fun hall ↦ ?_⟩
    exact (hall s rfl).elim

private theorem withTop_untopD_zero_eq_zero_iff (x : WithTop ℕ) :
    x.untopD 0 = 0 ↔ x = (0 : WithTop ℕ) ∨ x = ⊤ := by
  cases x with
  | top =>
    simp
  | coe s =>
    have hs : (((s : ℕ) : WithTop ℕ).untopD 0) = s := rfl
    have h0 : ((s : ℕ) : WithTop ℕ) = (0 : WithTop ℕ) ↔ s = 0 := by exact_mod_cast Iff.rfl
    have htop : ((s : ℕ) : WithTop ℕ) ≠ ⊤ := WithTop.coe_ne_top
    change (((s : ℕ) : WithTop ℕ).untopD 0) = 0 ↔
      ((s : ℕ) : WithTop ℕ) = (0 : WithTop ℕ) ∨ ((s : ℕ) : WithTop ℕ) = ⊤
    rw [hs, h0]
    exact ⟨Or.inl, fun h ↦ h.elim id (fun ht ↦ (htop ht).elim)⟩

private theorem withTop_untopD_zero_eq_succ_iff (x : WithTop ℕ) (m : ℕ) :
    x.untopD 0 = m + 1 ↔ x = ((m + 1 : ℕ) : WithTop ℕ) := by
  cases x with
  | top =>
    have hne : ((m + 1 : ℕ) : WithTop ℕ) ≠ ⊤ := WithTop.coe_ne_top
    exact iff_of_false (Nat.succ_ne_zero m).symm hne.symm
  | coe s =>
    have hs : (((s : ℕ) : WithTop ℕ).untopD 0) = s := rfl
    have hm : ((s : ℕ) : WithTop ℕ) = ((m + 1 : ℕ) : WithTop ℕ) ↔ s = m + 1 := by
      exact_mod_cast Iff.rfl
    change (((s : ℕ) : WithTop ℕ).untopD 0) = m + 1 ↔
      ((s : ℕ) : WithTop ℕ) = ((m + 1 : ℕ) : WithTop ℕ)
    rw [hs, hm]

private theorem measurableSet_fresh_coeffVec_shiftedStopping (n : ℕ)
    {σ : (Fin r → LaurentSeries.FracIdeal F) → WithTop ℕ}
    (hσ : IsStoppingTime (shiftedFiltration F r n) σ) (a : Fin r → F) :
    MeasurableSet {α : Fin r → LaurentSeries.FracIdeal F |
      (fun i ↦ (α i).coeffNat (stopHorizon (toLaurentVec α) n + (σ α).untopD 0)) = a} := by
  have hstop_meas : ∀ m : ℕ,
      MeasurableSet {α : Fin r → LaurentSeries.FracIdeal F |
        stopHorizon (toLaurentVec α) n = m} := by
    intro m
    have hpre := @measurable_minDenomLen F _ _ r n {d | n + d - 1 = m} trivial
    have hle := (isStoppingTime_stopHorizon (F := F) (r := r) n).measurableSpace_le _ hpre
    convert hle using 1
    ext α
    simp [stopHorizon_eq]
  have hσ_eq_meas : ∀ k : ℕ,
      MeasurableSet {α : Fin r → LaurentSeries.FracIdeal F | σ α = (k : WithTop ℕ)} :=
    fun k ↦ hσ.measurableSpace_le _ (hσ.measurableSet_eq_of_countable' k)
  have hσ_top_meas :
      MeasurableSet {α : Fin r → LaurentSeries.FracIdeal F | σ α = ⊤} := by
    have heq : {α : Fin r → LaurentSeries.FracIdeal F | σ α = ⊤} =
        (⋃ k : ℕ, {α | σ α = (k : WithTop ℕ)})ᶜ := by
      ext α
      simp [withTop_eq_top_iff_forall_ne]
    rw [heq]
    exact (MeasurableSet.iUnion hσ_eq_meas).compl
  have huntop_meas : ∀ k : ℕ,
      MeasurableSet {α : Fin r → LaurentSeries.FracIdeal F | (σ α).untopD 0 = k} := by
    intro k
    cases k with
    | zero =>
      have heq : {α : Fin r → LaurentSeries.FracIdeal F | (σ α).untopD 0 = 0} =
          {α | σ α = (0 : WithTop ℕ)} ∪ {α | σ α = ⊤} := by
        ext α
        exact withTop_untopD_zero_eq_zero_iff (σ α)
      rw [heq]
      exact (hσ_eq_meas 0).union hσ_top_meas
    | succ m =>
      have heq : {α : Fin r → LaurentSeries.FracIdeal F | (σ α).untopD 0 = m + 1} =
          {α | σ α = ((m + 1 : ℕ) : WithTop ℕ)} := by
        ext α
        simp [withTop_untopD_zero_eq_succ_iff]
      rw [heq]
      exact hσ_eq_meas (m + 1)
  have hsum_meas : ∀ N : ℕ,
      MeasurableSet {α : Fin r → LaurentSeries.FracIdeal F |
        stopHorizon (toLaurentVec α) n + (σ α).untopD 0 = N} := by
    intro N
    have heq : {α : Fin r → LaurentSeries.FracIdeal F |
        stopHorizon (toLaurentVec α) n + (σ α).untopD 0 = N} =
        ⋃ m ∈ Finset.range (N + 1),
          ({α | stopHorizon (toLaurentVec α) n = m} ∩ {α | (σ α).untopD 0 = N - m}) := by
      ext α
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Set.mem_inter_iff]
      exact ⟨fun h ↦ ⟨stopHorizon (toLaurentVec α) n, by omega, rfl, by omega⟩,
        fun ⟨m, hm, h₁, h₂⟩ ↦ by omega⟩
    rw [heq]
    exact Finset.measurableSet_biUnion _ fun m _ ↦ (hstop_meas m).inter (huntop_meas (N - m))
  have hAnext_meas : ∀ N : ℕ,
      MeasurableSet {α : Fin r → LaurentSeries.FracIdeal F |
        (fun i ↦ (α i).coeffNat N) = a} := by
    intro N
    have heq : {α : Fin r → LaurentSeries.FracIdeal F | (fun i ↦ (α i).coeffNat N) = a} =
        ⋂ i : Fin r, (fun α : Fin r → LaurentSeries.FracIdeal F ↦ α i) ⁻¹'
          {x : LaurentSeries.FracIdeal F | x.coeffNat N = a i} := by
      ext α; simp [funext_iff]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      (measurable_pi_apply i) (LaurentSeries.FracIdeal.measurableSet_coeffNat_eq N (a i))
  have hunion : {α : Fin r → LaurentSeries.FracIdeal F |
      (fun i ↦ (α i).coeffNat (stopHorizon (toLaurentVec α) n + (σ α).untopD 0)) = a} =
      ⋃ N : ℕ, ({α | stopHorizon (toLaurentVec α) n + (σ α).untopD 0 = N} ∩
        {α | (fun i ↦ (α i).coeffNat N) = a}) := by
    ext α
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun ha ↦ ⟨_, rfl, ha⟩, fun ⟨N, hN, ha⟩ ↦ by rwa [hN]⟩
  rw [hunion]
  exact MeasurableSet.iUnion fun N ↦ (hsum_meas N).inter (hAnext_meas N)

/-- Freshness at shifted stopping times (set-measure form): if $\sigma$ is an almost-surely finite
stopping time for $(\mathcal{G}_{n, k})_{k \ge 0}$, then for every $A \in \mathcal{G}_{n, \sigma}$
and every $a \in F^r$,
$\mathbb{P}(A \cap \{\boldsymbol{u}_{T_n + \sigma + 1} = a\}) = q^{-r} \mathbb{P}(A)$. -/
theorem haarProd_inter_fresh_coeffVec_shiftedStopping (n : ℕ)
    {σ : (Fin r → LaurentSeries.FracIdeal F) → WithTop ℕ}
    (hσ : IsStoppingTime (shiftedFiltration F r n) σ)
    (hfin : ∀ᵐ α ∂(haarProd F r), σ α ≠ ⊤)
    {A : Set (Fin r → LaurentSeries.FracIdeal F)}
    (hA : MeasurableSet[hσ.measurableSpace] A) (a : Fin r → F) :
    haarProd F r
        (A ∩ {α | (fun i ↦ (α i).coeffNat
          (stopHorizon (toLaurentVec α) n + (σ α).untopD 0)) = a}) =
      ((Fintype.card F : ℝ≥0∞) ^ r)⁻¹ * haarProd F r A := by
  let hR := isStoppingTime_stopHorizon_add_stoppingTime n hσ
  have hAR : MeasurableSet[hR.measurableSpace] A := by
    rwa [measurableSpace_stopHorizon_add_stoppingTime n hσ]
  have hAN_filt : ∀ N : ℕ,
      MeasurableSet[(coeffFiltration F r) N]
        (A ∩ {α | (stopHorizon (toLaurentVec α) n : WithTop ℕ) + σ α = (N : WithTop ℕ)}) := by
    intro N
    have hmem : MeasurableSet[hR.measurableSpace]
        (A ∩ {α | (stopHorizon (toLaurentVec α) n : WithTop ℕ) + σ α = (N : WithTop ℕ)}) :=
      hAR.inter (hR.measurableSet_eq_of_countable' N)
    exact (hR.measurableSet_inter_eq_iff A N).mp hmem
  have hAN_meas : ∀ N : ℕ,
      MeasurableSet
        (A ∩ {α | (stopHorizon (toLaurentVec α) n : WithTop ℕ) + σ α = (N : WithTop ℕ)}) :=
    fun N ↦ (coeffFiltration F r).le N _ (hAN_filt N)
  have hAnext_meas : ∀ N : ℕ,
      MeasurableSet {α : Fin r → LaurentSeries.FracIdeal F |
        (fun i ↦ (α i).coeffNat N) = a} := by
    intro N
    have heq : {α : Fin r → LaurentSeries.FracIdeal F | (fun i ↦ (α i).coeffNat N) = a} =
        ⋂ i : Fin r, (fun α : Fin r → LaurentSeries.FracIdeal F ↦ α i) ⁻¹'
          {x : LaurentSeries.FracIdeal F | x.coeffNat N = a i} := by
      ext α; simp [funext_iff]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      (measurable_pi_apply i) (LaurentSeries.FracIdeal.measurableSet_coeffNat_eq N (a i))
  have hA_ae : (A : Set (Fin r → LaurentSeries.FracIdeal F)) =ᵐ[haarProd F r]
      ⋃ N : ℕ, (A ∩ {α | (stopHorizon (toLaurentVec α) n : WithTop ℕ) + σ α =
        (N : WithTop ℕ)}) := by
    filter_upwards [hfin] with α hα
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
      add_withTop_eq_nat_iff]
    exact ⟨fun h ↦ ⟨stopHorizon (toLaurentVec α) n + (σ α).untopD 0, h, hα, rfl⟩,
      fun ⟨_, h, _⟩ ↦ h⟩
  have hinter_ae :
      (A ∩ {α : Fin r → LaurentSeries.FracIdeal F |
        (fun i ↦ (α i).coeffNat (stopHorizon (toLaurentVec α) n + (σ α).untopD 0)) = a})
        =ᵐ[haarProd F r]
      ⋃ N : ℕ, ((A ∩ {α | (stopHorizon (toLaurentVec α) n : WithTop ℕ) + σ α =
        (N : WithTop ℕ)}) ∩ {α | (fun i ↦ (α i).coeffNat N) = a}) := by
    filter_upwards [hfin] with α hα
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion,
      add_withTop_eq_nat_iff]
    exact ⟨fun ⟨h, ha⟩ ↦ ⟨stopHorizon (toLaurentVec α) n + (σ α).untopD 0, ⟨h, hα, rfl⟩, ha⟩,
      fun ⟨N, ⟨h, _, hN⟩, ha⟩ ↦ ⟨h, by rwa [hN]⟩⟩
  have hdisj : Pairwise fun N₁ N₂ : ℕ ↦ Disjoint
      (A ∩ {α : Fin r → LaurentSeries.FracIdeal F |
        (stopHorizon (toLaurentVec α) n : WithTop ℕ) + σ α = (N₁ : WithTop ℕ)})
      (A ∩ {α | (stopHorizon (toLaurentVec α) n : WithTop ℕ) + σ α = (N₂ : WithTop ℕ)}) := by
    intro N₁ N₂ hne
    exact Set.disjoint_left.mpr fun α h₁ h₂ ↦ hne (Nat.cast_injective (h₁.2.symm.trans h₂.2))
  have hdisj_inter : Pairwise fun N₁ N₂ : ℕ ↦ Disjoint
      ((A ∩ {α : Fin r → LaurentSeries.FracIdeal F |
        (stopHorizon (toLaurentVec α) n : WithTop ℕ) + σ α = (N₁ : WithTop ℕ)}) ∩
        {α | (fun i ↦ (α i).coeffNat N₁) = a})
      ((A ∩ {α | (stopHorizon (toLaurentVec α) n : WithTop ℕ) + σ α = (N₂ : WithTop ℕ)}) ∩
        {α | (fun i ↦ (α i).coeffNat N₂) = a}) :=
    fun N₁ N₂ hne ↦ (hdisj hne).mono Set.inter_subset_left Set.inter_subset_left
  rw [measure_congr hinter_ae,
    measure_iUnion hdisj_inter (fun N ↦ (hAN_meas N).inter (hAnext_meas N))]
  simp_rw [haarProd_inter_coeffNat_eq (hAN_filt _) a, ENNReal.tsum_mul_left]
  rw [← measure_iUnion hdisj hAN_meas, ← measure_congr hA_ae]

/-- Freshness at shifted stopping times (conditional expectation form): if $\sigma$ is an
almost-surely finite stopping time for $(\mathcal{G}_{n, k})_{k \ge 0}$, then for every
$a \in F^r$,
$\mathbb{P}(\boldsymbol{u}_{T_n + \sigma + 1} = a \mid \mathcal{G}_{n, \sigma}) = q^{-r}$
almost surely. -/
theorem condExp_fresh_coeffVec_shiftedStopping_eq (n : ℕ)
    {σ : (Fin r → LaurentSeries.FracIdeal F) → WithTop ℕ}
    (hσ : IsStoppingTime (shiftedFiltration F r n) σ)
    (hfin : ∀ᵐ α ∂(haarProd F r), σ α ≠ ⊤) (a : Fin r → F) :
    (haarProd F r)[Set.indicator
        {α | (fun i ↦ (α i).coeffNat (stopHorizon (toLaurentVec α) n + (σ α).untopD 0)) = a}
        (fun _ : Fin r → LaurentSeries.FracIdeal F ↦ (1 : ℝ)) |
        hσ.measurableSpace] =ᵐ[haarProd F r]
      fun _ ↦ ((Fintype.card F : ℝ) ^ r)⁻¹ := by
  have hm := hσ.measurableSpace_le
  have _ : @SigmaFinite _ hσ.measurableSpace ((haarProd F r).trim hm) :=
    @IsFiniteMeasure.toSigmaFinite _ hσ.measurableSpace ((haarProd F r).trim hm)
      ⟨by rw [trim_measurableSet_eq hm (@MeasurableSet.univ _ hσ.measurableSpace)]
          exact measure_lt_top _ _⟩
  have hE_meas := measurableSet_fresh_coeffVec_shiftedStopping n hσ a
  have hf_int : Integrable
      (Set.indicator
        {α : Fin r → LaurentSeries.FracIdeal F |
          (fun i ↦ (α i).coeffNat (stopHorizon (toLaurentVec α) n + (σ α).untopD 0)) = a}
        (fun _ : Fin r → LaurentSeries.FracIdeal F ↦ (1 : ℝ))) (haarProd F r) :=
    (integrable_const (1 : ℝ)).indicator hE_meas
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hf_int
    (fun s _ hs_lt ↦ integrableOn_const (hs := hs_lt.ne)) ?_
    stronglyMeasurable_const.aestronglyMeasurable
  intro s hs _
  rw [setIntegral_const, smul_eq_mul, setIntegral_indicator hE_meas,
    setIntegral_one_eq_measureReal]
  simp only [Measure.real_def]
  rw [haarProd_inter_fresh_coeffVec_shiftedStopping n hσ hfin hs a, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast, mul_comm]

/-- Composite stopping-time property for a deterministically finite $\mathbb{N}$-valued stopping
time $\sigma : \mathfrak{p}^r \to \mathbb{N}$ relative to $(\mathcal{G}_{n, k})_{k \ge 0}$. -/
theorem isStoppingTime_stopHorizon_add_natStoppingTime (n : ℕ)
    {σ : (Fin r → LaurentSeries.FracIdeal F) → ℕ}
    (hσ : IsStoppingTime (shiftedFiltration F r n) (fun α ↦ (σ α : WithTop ℕ))) :
    IsStoppingTime (coeffFiltration F r)
      (fun α ↦ ((stopHorizon (toLaurentVec α) n + σ α : ℕ) : WithTop ℕ)) := by
  have heq : (fun α : Fin r → LaurentSeries.FracIdeal F ↦
      ((stopHorizon (toLaurentVec α) n + σ α : ℕ) : WithTop ℕ)) =
      fun α ↦ (stopHorizon (toLaurentVec α) n : WithTop ℕ) + (σ α : WithTop ℕ) := by
    ext α; exact Nat.cast_add _ _
  rw [heq]
  exact isStoppingTime_stopHorizon_add_stoppingTime n hσ

/-- Stopped $\sigma$-algebra identity $\mathcal{F}_{T_n + \sigma} = \mathcal{G}_{n, \sigma}$ for an
$\mathbb{N}$-valued stopping time $\sigma : \mathfrak{p}^r \to \mathbb{N}$ relative to
$(\mathcal{G}_{n, k})_{k \ge 0}$. -/
theorem measurableSpace_stopHorizon_add_natStoppingTime (n : ℕ)
    {σ : (Fin r → LaurentSeries.FracIdeal F) → ℕ}
    (hσ : IsStoppingTime (shiftedFiltration F r n) (fun α ↦ (σ α : WithTop ℕ))) :
    (isStoppingTime_stopHorizon_add_natStoppingTime n hσ).measurableSpace =
      hσ.measurableSpace := by
  let hR₁ := isStoppingTime_stopHorizon_add_natStoppingTime n hσ
  let hR₂ := isStoppingTime_stopHorizon_add_stoppingTime n hσ
  have heq : hR₁.measurableSpace = hR₂.measurableSpace :=
    le_antisymm
      (IsStoppingTime.measurableSpace_mono hR₁ hR₂
        fun α ↦ le_of_eq (Nat.cast_add _ _))
      (IsStoppingTime.measurableSpace_mono hR₂ hR₁
        fun α ↦ le_of_eq (Nat.cast_add _ _).symm)
  exact heq.trans (measurableSpace_stopHorizon_add_stoppingTime n hσ)

/-- Set-measure freshness specialization for a deterministically finite $\mathbb{N}$-valued
stopping time $\sigma : \mathfrak{p}^r \to \mathbb{N}$ relative to
$(\mathcal{G}_{n, k})_{k \ge 0}$. -/
theorem haarProd_inter_fresh_coeffVec_shiftedStopping_nat (n : ℕ)
    {σ : (Fin r → LaurentSeries.FracIdeal F) → ℕ}
    (hσ : IsStoppingTime (shiftedFiltration F r n) (fun α ↦ (σ α : WithTop ℕ)))
    {A : Set (Fin r → LaurentSeries.FracIdeal F)}
    (hA : MeasurableSet[hσ.measurableSpace] A) (a : Fin r → F) :
    haarProd F r
        (A ∩ {α | (fun i ↦ (α i).coeffNat (stopHorizon (toLaurentVec α) n + σ α)) = a}) =
      ((Fintype.card F : ℝ≥0∞) ^ r)⁻¹ * haarProd F r A :=
  haarProd_inter_fresh_coeffVec_shiftedStopping n hσ
    (Filter.Eventually.of_forall fun _ ↦ WithTop.coe_ne_top) hA a

/-- Almost-sure conditional freshness specialization for a deterministically finite
$\mathbb{N}$-valued stopping time $\sigma : \mathfrak{p}^r \to \mathbb{N}$ relative to
$(\mathcal{G}_{n, k})_{k \ge 0}$. -/
theorem condExp_fresh_coeffVec_shiftedStopping_nat_eq (n : ℕ)
    {σ : (Fin r → LaurentSeries.FracIdeal F) → ℕ}
    (hσ : IsStoppingTime (shiftedFiltration F r n) (fun α ↦ (σ α : WithTop ℕ)))
    (a : Fin r → F) :
    (haarProd F r)[Set.indicator
        {α | (fun i ↦ (α i).coeffNat (stopHorizon (toLaurentVec α) n + σ α)) = a}
        (fun _ : Fin r → LaurentSeries.FracIdeal F ↦ (1 : ℝ)) |
        hσ.measurableSpace] =ᵐ[haarProd F r]
      fun _ ↦ ((Fintype.card F : ℝ) ^ r)⁻¹ :=
  condExp_fresh_coeffVec_shiftedStopping_eq n hσ
    (Filter.Eventually.of_forall fun _ ↦ WithTop.coe_ne_top) a

end ShiftedStoppingFreshness

section KernelGrowthStopping

variable {F : Type*} [Field F] [Fintype F] {r : ℕ}

omit [Fintype F] in
/-- Whenever $T_n(\alpha_1) + k \le N$ and `coeffPrefix N α₁ = coeffPrefix N α₂`, the shifted
kernel nullity $\nu_{n, k}$ takes the same value at $\alpha_1$ and $\alpha_2$. -/
theorem shiftedNullity_eq_of_stopHorizon_add_le {n k N : ℕ}
    {α₁ α₂ : Fin r → LaurentSeries.FracIdeal F}
    (hle : stopHorizon (toLaurentVec α₁) n + k ≤ N) (hpre : coeffPrefix N α₁ = coeffPrefix N α₂) :
    shiftedNullity (toLaurentVec α₁) n k = shiftedNullity (toLaurentVec α₂) n k := by
  obtain ⟨hD, _, _⟩ := minDenomLen_and_poly_eq_of_stopHorizon_le (n := n) (by omega) hpre
  have hadd := stopHorizon_add_one_eq (toLaurentVec α₁) n
  have hker := hankelKernel_eq_of_coeffPrefix_eq (n := n)
    (d := minDenomLen (toLaurentVec α₁) n + k) (Or.inr (Or.inr (by omega))) hpre
  rw [shiftedNullity_def, shiftedNullity_def, ← hD, hker]

/-- At shift $k$, the shifted nullity $\nu_{n, k}$ is $\mathcal{G}_{n, k}$-measurable. -/
theorem measurable_shiftedNullity (n k : ℕ) :
    @Measurable _ ℕ (shiftedFiltration F r n k) inferInstance
      (fun α ↦ shiftedNullity (toLaurentVec α) n k) := by
  intro S _
  rw [shiftedFiltration_apply]
  refine measurableSet_stopped_of_nat (isStoppingTime_stopHorizon_add n k) fun N ↦ ?_
  refine measurableSet_coeffFiltration_of_eq_on_coeffPrefix fun α₁ α₂ hpre ↦ ?_
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hS, hkN⟩ ↦ ?_, fun ⟨hS, hkN⟩ ↦ ?_⟩
  · obtain ⟨_, hstop, _⟩ := minDenomLen_and_poly_eq_of_stopHorizon_le (n := n) (by omega) hpre
    exact ⟨shiftedNullity_eq_of_stopHorizon_add_le hkN hpre ▸ hS, by omega⟩
  · obtain ⟨_, hstop, _⟩ := minDenomLen_and_poly_eq_of_stopHorizon_le (n := n) (by omega) hpre.symm
    exact ⟨shiftedNullity_eq_of_stopHorizon_add_le hkN hpre.symm ▸ hS, by omega⟩

/-- For every $j \ge 1$, the kernel-growth epoch $\tau_{n, j}$ is a stopping time for the shifted
filtration $(\mathcal{G}_{n, k})_{k \ge 0}$. -/
theorem isStoppingTime_kernelGrowthEpoch (n : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    IsStoppingTime (shiftedFiltration F r n)
      (fun α ↦ (kernelGrowthEpoch (toLaurentVec α) n j : WithTop ℕ)) := by
  intro k
  change MeasurableSet[shiftedFiltration F r n k]
    {α | (kernelGrowthEpoch (toLaurentVec α) n j : WithTop ℕ) ≤ (k : WithTop ℕ)}
  have heq : {α : Fin r → LaurentSeries.FracIdeal F |
      (kernelGrowthEpoch (toLaurentVec α) n j : WithTop ℕ) ≤ (k : WithTop ℕ)} =
      (fun α ↦ shiftedNullity (toLaurentVec α) n k) ⁻¹' Set.Ici (j + 1) := by
    ext α
    simp [kernelGrowthEpoch_le_iff (toLaurentVec α) n hj]
  rw [heq]
  exact measurable_shiftedNullity n k MeasurableSet.of_discrete

omit [Fintype F] in
/-- Everywhere finiteness of the coerced kernel-growth epoch $\tau_{n, j}$ in `WithTop ℕ` (with the
explicit deterministic bound $\tau_{n, j} \le rn + j + 1 - L_r(n)$ for $j \ge 1$). -/
theorem kernelGrowthEpoch_coe_ne_top (α : Fin r → LaurentSeries.FracIdeal F) (n : ℕ) {j : ℕ}
    (hj : 1 ≤ j) :
    (kernelGrowthEpoch (toLaurentVec α) n j : WithTop ℕ) ≤
        ((r * n + j + 1 - minDenomLen (toLaurentVec α) n : ℕ) : WithTop ℕ) ∧
      (kernelGrowthEpoch (toLaurentVec α) n j : WithTop ℕ) ≠ ⊤ :=
  ⟨Nat.cast_le.mpr (kernelGrowthEpoch_le (toLaurentVec α) n hj), WithTop.coe_ne_top⟩

/-- Almost-sure finiteness of the kernel-growth stopping time $\tau_{n, j}$ under `haarProd F r`.
-/
theorem ae_kernelGrowthEpoch_ne_top (n j : ℕ) :
    ∀ᵐ α ∂(haarProd F r), (kernelGrowthEpoch (toLaurentVec α) n j : WithTop ℕ) ≠ ⊤ :=
  Filter.Eventually.of_forall fun _ ↦ WithTop.coe_ne_top

/-- Because $\tau_{n, j} \ge 1$ for $j \ge 1$, the first shifted $\sigma$-algebra
$\mathcal{F}_{T_n + 1} = \mathcal{G}_{n, 1}$ is contained in $\mathcal{G}_{n, \tau_{n, j}}$. -/
theorem shiftedFiltration_one_le_kernelGrowthEpoch (n : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    (isStoppingTime_stopHorizon_add (F := F) (r := r) n 1).measurableSpace ≤
      (isStoppingTime_kernelGrowthEpoch (F := F) (r := r) n hj).measurableSpace := by
  have h1 : (isStoppingTime_stopHorizon_add (F := F) (r := r) n 1).measurableSpace =
      (isStoppingTime_const (shiftedFiltration F r n) 1).measurableSpace := by
    rw [IsStoppingTime.measurableSpace_const, shiftedFiltration_apply]
  rw [h1]
  exact IsStoppingTime.measurableSpace_mono
    (isStoppingTime_const (shiftedFiltration F r n) 1)
    (isStoppingTime_kernelGrowthEpoch n hj)
    fun α ↦ Nat.cast_le.mpr (one_le_kernelGrowthEpoch (toLaurentVec α) n hj)

omit [Fintype F] in
/-- Prefix invariance up to $T_n + \tau_{n, j}$: whenever $T_n(\alpha_1) + \tau_{n, j}(\alpha_1)
\le N$ and `coeffPrefix N α₁ = coeffPrefix N α₂`, both inputs have the same $L_r(n)$, $T_n$, and
$\tau_{n, j}$ (for $j \ge 1$). -/
theorem kernelGrowthEpoch_eq_of_stopHorizon_add_le {n j N : ℕ} (hj : 1 ≤ j)
    {α₁ α₂ : Fin r → LaurentSeries.FracIdeal F}
    (hle : stopHorizon (toLaurentVec α₁) n + kernelGrowthEpoch (toLaurentVec α₁) n j ≤ N)
    (hpre : coeffPrefix N α₁ = coeffPrefix N α₂) :
    minDenomLen (toLaurentVec α₁) n = minDenomLen (toLaurentVec α₂) n ∧
      stopHorizon (toLaurentVec α₁) n = stopHorizon (toLaurentVec α₂) n ∧
      kernelGrowthEpoch (toLaurentVec α₁) n j = kernelGrowthEpoch (toLaurentVec α₂) n j := by
  obtain ⟨hD, hstop, _⟩ := minDenomLen_and_poly_eq_of_stopHorizon_le (n := n) (by omega) hpre
  set m := kernelGrowthEpoch (toLaurentVec α₁) n j
  have hm_eq : m = kernelGrowthEpoch (toLaurentVec α₂) n j := by
    refine le_antisymm ?_ ?_
    · by_contra hlt
      have hlt' : kernelGrowthEpoch (toLaurentVec α₂) n j < m := not_le.mp hlt
      have hle₂ : j + 1 ≤ shiftedNullity (toLaurentVec α₂) n (m - 1) :=
        (kernelGrowthEpoch_le_iff (toLaurentVec α₂) n hj).mp (by omega)
      rw [← shiftedNullity_eq_of_stopHorizon_add_le (by omega) hpre] at hle₂
      have hle₁ := (kernelGrowthEpoch_le_iff (toLaurentVec α₁) n hj).mpr hle₂
      omega
    · rw [kernelGrowthEpoch_le_iff (toLaurentVec α₂) n hj,
        ← shiftedNullity_eq_of_stopHorizon_add_le hle hpre,
        shiftedNullity_kernelGrowthEpoch (toLaurentVec α₁) n hj]
  exact ⟨hD, hstop, hm_eq⟩

/-- Prefix-invariance criterion for $\mathcal{G}_{n, \tau_{n, j}}$-measurability ($j \ge 1$): any
event $A \subseteq \mathfrak{p}^r$ invariant under equality of `coeffPrefix N` whenever
$T_n + \tau_{n, j} \le N$ belongs to $\mathcal{G}_{n, \tau_{n, j}}$. -/
theorem measurableSet_kernelGrowthEpoch_stopped_of_eq_on_coeffPrefix {n j : ℕ} (hj : 1 ≤ j)
    {A : Set (Fin r → LaurentSeries.FracIdeal F)}
    (h : ∀ (N : ℕ) (α₁ α₂ : Fin r → LaurentSeries.FracIdeal F),
      stopHorizon (toLaurentVec α₁) n + kernelGrowthEpoch (toLaurentVec α₁) n j ≤ N →
      coeffPrefix N α₁ = coeffPrefix N α₂ → (α₁ ∈ A ↔ α₂ ∈ A)) :
    MeasurableSet[(isStoppingTime_kernelGrowthEpoch (F := F) (r := r) n hj).measurableSpace] A := by
  let hτ := isStoppingTime_kernelGrowthEpoch (F := F) (r := r) n hj
  rw [← measurableSpace_stopHorizon_add_natStoppingTime n hτ]
  refine measurableSet_stopped_of_nat (isStoppingTime_stopHorizon_add_natStoppingTime n hτ)
    fun N ↦ ?_
  refine measurableSet_coeffFiltration_of_eq_on_coeffPrefix fun α₁ α₂ hpre ↦ ?_
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hA₁, hle₁⟩ ↦ ?_, fun ⟨hA₂, hle₂⟩ ↦ ?_⟩
  · obtain ⟨_, hstop, hm⟩ := kernelGrowthEpoch_eq_of_stopHorizon_add_le hj hle₁ hpre
    exact ⟨(h N α₁ α₂ hle₁ hpre).mp hA₁, by omega⟩
  · obtain ⟨_, hstop, hm⟩ := kernelGrowthEpoch_eq_of_stopHorizon_add_le hj hle₂ hpre.symm
    exact ⟨(h N α₂ α₁ hle₂ hpre.symm).mp hA₂, by omega⟩

/-- The kernel-growth epoch $\tau_{n, j}$ ($j \ge 1$) is measurable with respect to its own stopped
$\sigma$-algebra $\mathcal{G}_{n, \tau_{n, j}}$. -/
theorem measurable_kernelGrowthEpoch_stopped (n : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    @Measurable _ ℕ
      (isStoppingTime_kernelGrowthEpoch (F := F) (r := r) n hj).measurableSpace inferInstance
      (fun α ↦ kernelGrowthEpoch (toLaurentVec α) n j) := by
  intro S _
  refine measurableSet_kernelGrowthEpoch_stopped_of_eq_on_coeffPrefix hj
    fun N α₁ α₂ hle hpre ↦ ?_
  obtain ⟨_, _, hm⟩ := kernelGrowthEpoch_eq_of_stopHorizon_add_le hj hle hpre
  simp [hm]

end KernelGrowthStopping

end Papers.arxiv_2608_06299
