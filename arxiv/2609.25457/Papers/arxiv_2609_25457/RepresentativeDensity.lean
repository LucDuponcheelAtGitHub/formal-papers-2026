module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cellarosi, "Density of large
   holes among power-free lattice points", arXiv:2609.25457 (v2),
   https://arxiv.org/abs/2609.25457v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25457.PatternDensity

import Mathlib.Data.Set.Finite.Lattice

/-!
# Existence and Covering-Model Formulas for Hole and Representative Densities

Formalizes Proposition `\label{prop:representative-density}` from Section 2 of Francesco
Cellarosi, *Density of large holes among power-free lattice points* (`arXiv:2609.25457v2`,
`power_free_lattice_holes_v56.tex`, lines 966–1075), under
standard Lean axioms: existence of the symmetric-box lattice densities $\lambda_{d,r,q}(R)$,
$\kappa_{d,r,q}(R)$, and $\eta_{d,r,q}(R)$ for $dr > 1$, their agreement with the Haar
covering-model probabilities, and the resulting unconditional density bounds and hierarchy.

## Main declarations

- **Deep-point density**:
  `zero_mem_randomDeepSet_eq`, `measurableSet_window_subset_randomNonRFree`,
  `measurableSet_zero_mem_randomDeepSet`, `hasLatDensity_deepSet`,
  `hasLatDensity_deepSet_zero_mem`, `deepDensity_eq_modelProb`,
  `deepDensity_eq_modelProb_zero_mem`, `deepDensity_pos`.
- **Representative density**:
  `measurableSet_zero_mem_randomRepSet`, `hasLatDensity_repSet`, `repDensity_eq_modelProb`.
- **Deep-representative density**:
  `measurableSet_zero_mem_randomDeepRepSet`, `hasLatDensity_deepRepSet`,
  `deepRepDensity_eq_modelProb`.
- **Unconditional density bounds & hierarchy**:
  `repDensity_nonneg`, `deepRepDensity_nonneg`, `deepDensity_nonneg`,
  `repDensity_le_deepRepDensity_of_lt`, `deepRepDensity_le_deepDensity_of_lt`,
  `repDensity_le_one`, `deepRepDensity_le_one`, `deepDensity_le_one`.

## Source correspondence

`power_free_lattice_holes_v56.tex`:
- `\label{prop:representative-density}` (`\label{eq:representative-model}`,
  `\label{eq:local-representative-density}`–`\label{eq:representative-truncation-limit}`,
  L966–1075): `hasLatDensity_deepSet`, `deepDensity_eq_modelProb`, `hasLatDensity_repSet`,
  `repDensity_eq_modelProb`, `hasLatDensity_deepRepSet`, `deepRepDensity_eq_modelProb`.
- `\label{eq:density-hierarchy}` (unconditional specialization once densities exist):
  `repDensity_le_deepRepDensity_of_lt`, `deepRepDensity_le_deepDensity_of_lt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_25457

open Filter Finset MeasureTheory
open scoped BigOperators ENNReal Function Topology

/-! ### Deep-point lattice density and model probability (`eq:eta-model`) -/

section DeepDensity

private lemma deepSet_eq_patternSet (d r : ℕ) (q : ℝ≥0∞) (R : ℝ) :
    deepSet d r q R = patternSet d r ∅ (windowFinset d q R) := by
  ext x; simp [mem_deepSet_iff_forall, window_def, mem_patternSet_iff]

private lemma window_subset_randomNonRFree_eq_patternEvent (d r : ℕ) (q : ℝ≥0∞) (R : ℝ) :
    {ω : ModelSpace d r | window d q R ⊆ randomNonRFree d r ω} =
      patternEvent d r ∅ (windowFinset d q R) := by
  ext ω; simp [Set.subset_def, window_def, mem_patternEvent_iff]

/-- The event $0 \in \mathcal{C}_{d,r,q}(R; \omega)$ coincides with
$P_{d,q}(R) \subseteq \mathcal{W}_\omega$. -/
theorem zero_mem_randomDeepSet_eq (d r : ℕ) (q : ℝ≥0∞) (R : ℝ) :
    {ω : ModelSpace d r | (0 : Fin d → ℤ) ∈ randomDeepSet d r q R ω} =
      {ω | window d q R ⊆ randomNonRFree d r ω} := by
  ext ω; simp [randomDeepSet_def, mem_deepSetFor_iff_forall, Set.subset_def]

/-- Measurability of $\{ \omega \in \Omega_{d,r} : P_{d,q}(R) \subseteq \mathcal{W}_\omega \}$. -/
theorem measurableSet_window_subset_randomNonRFree (d r : ℕ) (q : ℝ≥0∞) (R : ℝ) :
    MeasurableSet {ω : ModelSpace d r | window d q R ⊆ randomNonRFree d r ω} := by
  rw [window_subset_randomNonRFree_eq_patternEvent]
  exact measurableSet_patternEvent d r ∅ (windowFinset d q R)

/-- Measurability of $\{ \omega \in \Omega_{d,r} : 0 \in \mathcal{C}_{d,r,q}(R; \omega) \}$. -/
theorem measurableSet_zero_mem_randomDeepSet (d r : ℕ) (q : ℝ≥0∞) (R : ℝ) :
    MeasurableSet {ω : ModelSpace d r | (0 : Fin d → ℤ) ∈ randomDeepSet d r q R ω} := by
  rw [zero_mem_randomDeepSet_eq]
  exact measurableSet_window_subset_randomNonRFree d r q R

/-- Existence and covering-model formula for the $R$-deep set density (`eq:eta-model`):
$\mathrm{dens}(\mathcal{C}_{d,r,q}(R)) = \mathbb{P}(P_{d,q}(R) \subseteq \mathcal{W}_\omega)$
whenever $dr > 1$. -/
theorem hasLatDensity_deepSet {d r : ℕ} (hdr : 1 < d * r) {q : ℝ≥0∞} {R : ℝ} :
    HasLatDensity d (deepSet d r q R)
      ((modelProb d r).real {ω | window d q R ⊆ randomNonRFree d r ω}) := by
  rw [deepSet_eq_patternSet, window_subset_randomNonRFree_eq_patternEvent]
  exact (hasLatDensity_patternSet_and_eq_modelProb hdr ∅ (windowFinset d q R)).1

/-- Covering-model formula for `deepSet` in terms of $0 \in \mathcal{C}_{d,r,q}(R; \omega)$. -/
theorem hasLatDensity_deepSet_zero_mem {d r : ℕ} (hdr : 1 < d * r) {q : ℝ≥0∞} {R : ℝ} :
    HasLatDensity d (deepSet d r q R)
      ((modelProb d r).real {ω | (0 : Fin d → ℤ) ∈ randomDeepSet d r q R ω}) := by
  rw [zero_mem_randomDeepSet_eq]; exact hasLatDensity_deepSet hdr

/-- Deep-point density identity $\eta_{d,r,q}(R) =
\mathbb{P}(P_{d,q}(R) \subseteq \mathcal{W}_\omega)$ (`eq:eta-model`). -/
theorem deepDensity_eq_modelProb {d r : ℕ} (hdr : 1 < d * r) {q : ℝ≥0∞} {R : ℝ} :
    deepDensity d r q R =
      (modelProb d r).real {ω | window d q R ⊆ randomNonRFree d r ω} := by
  rw [deepDensity_def]; exact (hasLatDensity_deepSet hdr).latDensity_eq

/-- Deep-point density identity
$\eta_{d,r,q}(R) = \mathbb{P}(0 \in \mathcal{C}_{d,r,q}(R; \omega))$. -/
theorem deepDensity_eq_modelProb_zero_mem {d r : ℕ} (hdr : 1 < d * r) {q : ℝ≥0∞} {R : ℝ} :
    deepDensity d r q R =
      (modelProb d r).real {ω | (0 : Fin d → ℤ) ∈ randomDeepSet d r q R ω} := by
  rw [zero_mem_randomDeepSet_eq]; exact deepDensity_eq_modelProb hdr

end DeepDensity

/-! ### Finite-locality criterion for pattern events and lattice densities -/

section LocalEvents

private lemma hasLatDensity_biUnion_disjoint {ι : Type*} {d : ℕ} (s : Finset ι)
    (f : ι → Set (Fin d → ℤ)) (L : ι → ℝ)
    (hd : Set.PairwiseDisjoint (s : Set ι) f)
    (hL : ∀ a ∈ s, HasLatDensity d (f a) (L a)) :
    HasLatDensity d (⋃ a ∈ s, f a) (∑ a ∈ s, L a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasLatDensity_empty d
  | @insert a s ha ih =>
    have hd_s : Set.PairwiseDisjoint (s : Set ι) f :=
      hd.subset (Finset.coe_subset.mpr (Finset.subset_insert a s))
    have hdisj : Disjoint (f a) (⋃ b ∈ s, f b) :=
      Set.disjoint_iUnion₂_right.mpr fun b hb ↦
        hd (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb)) (fun hab ↦ ha (hab ▸ hb))
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (hL a (Finset.mem_insert_self a s)).union_disjoint hdisj
      (ih hd_s fun b hb ↦ hL b (Finset.mem_insert_of_mem hb))

private noncomputable def localPowerset {d : ℕ} (B : Finset (Fin d → ℤ))
    (P : Set (Fin d → ℤ) → Prop) : Finset (Finset (Fin d → ℤ)) := by
  classical exact B.powerset.filter (fun A ↦ P (A : Set (Fin d → ℤ)))

private lemma iff_exists_mem_localPowerset {d : ℕ} {B : Finset (Fin d → ℤ)}
    {P : Set (Fin d → ℤ) → Prop}
    (hloc : ∀ W₁ W₂ : Set (Fin d → ℤ), (∀ z ∈ B, z ∈ W₁ ↔ z ∈ W₂) → (P W₁ ↔ P W₂))
    (W : Set (Fin d → ℤ)) :
    P W ↔ ∃ A ∈ localPowerset B P, (∀ x ∈ B \ A, x ∉ W) ∧ (∀ y ∈ A, y ∈ W) := by
  classical
  constructor
  · intro hPW
    let A : Finset (Fin d → ℤ) := B.filter (· ∈ W)
    have hagree : ∀ z ∈ B, z ∈ W ↔ z ∈ (A : Set (Fin d → ℤ)) := fun z hz ↦ by simp [A, hz]
    refine ⟨A, ?_, fun x hx hxW ↦ ?_, fun y hy ↦ (Finset.mem_filter.mp hy).2⟩
    · simp only [localPowerset, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.filter_subset _ _, (hloc W (A : Set (Fin d → ℤ)) hagree).mp hPW⟩
    · exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx).1, hxW⟩)
  · rintro ⟨A, hA, hnot, hin⟩
    simp only [localPowerset, Finset.mem_filter, Finset.mem_powerset] at hA
    refine (hloc W (A : Set (Fin d → ℤ)) fun z hz ↦ ?_).mpr hA.2
    by_cases hzA : z ∈ A
    · exact ⟨fun _ ↦ hzA, fun _ ↦ hin z hzA⟩
    · exact ⟨fun hzW ↦ absurd hzW (hnot z (Finset.mem_sdiff.mpr ⟨hz, hzA⟩)),
        fun hzA' ↦ absurd hzA' hzA⟩

private lemma disjoint_patternSet_sdiff {d r : ℕ} {B A₁ A₂ : Finset (Fin d → ℤ)}
    (hA₁ : A₁ ⊆ B) (hA₂ : A₂ ⊆ B) (hne : A₁ ≠ A₂) :
    Disjoint (patternSet d r (B \ A₁) A₁) (patternSet d r (B \ A₂) A₂) := by
  rw [Set.disjoint_left]; intro t ht₁ ht₂; rw [mem_patternSet_iff] at ht₁ ht₂
  refine hne (Finset.ext fun z ↦ ⟨fun hz₁ ↦ by_contra fun hz₂ ↦
      ht₂.1 z (Finset.mem_sdiff.mpr ⟨hA₁ hz₁, hz₂⟩) (ht₁.2 z hz₁),
    fun hz₂ ↦ by_contra fun hz₁ ↦
      ht₁.1 z (Finset.mem_sdiff.mpr ⟨hA₂ hz₂, hz₁⟩) (ht₂.2 z hz₂)⟩)

private lemma disjoint_patternEvent_sdiff {d r : ℕ} {B A₁ A₂ : Finset (Fin d → ℤ)}
    (hA₁ : A₁ ⊆ B) (hA₂ : A₂ ⊆ B) (hne : A₁ ≠ A₂) :
    Disjoint (patternEvent d r (B \ A₁) A₁) (patternEvent d r (B \ A₂) A₂) := by
  rw [Set.disjoint_left]; intro ω hω₁ hω₂; rw [mem_patternEvent_iff] at hω₁ hω₂
  refine hne (Finset.ext fun z ↦ ⟨fun hz₁ ↦ by_contra fun hz₂ ↦
      hω₂.1 z (Finset.mem_sdiff.mpr ⟨hA₁ hz₁, hz₂⟩) (hω₁.2 z hz₁),
    fun hz₂ ↦ by_contra fun hz₁ ↦
      hω₁.1 z (Finset.mem_sdiff.mpr ⟨hA₂ hz₂, hz₁⟩) (hω₂.2 z hz₂)⟩)

private lemma measurableSet_of_local_on_finset {d r : ℕ} {B : Finset (Fin d → ℤ)}
    {P : Set (Fin d → ℤ) → Prop}
    (hloc : ∀ W₁ W₂ : Set (Fin d → ℤ), (∀ z ∈ B, z ∈ W₁ ↔ z ∈ W₂) → (P W₁ ↔ P W₂)) :
    MeasurableSet {ω : ModelSpace d r | P (randomNonRFree d r ω)} := by
  have heq : {ω : ModelSpace d r | P (randomNonRFree d r ω)} =
      ⋃ A ∈ localPowerset B P, patternEvent d r (B \ A) A := by
    ext ω
    simp only [Set.mem_ofPred_eq, iff_exists_mem_localPowerset hloc, Set.mem_iUnion,
      exists_prop, mem_patternEvent_iff, randomRFree_def, Set.mem_compl_iff]
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun A _ ↦ measurableSet_patternEvent d r (B \ A) A

private lemma hasLatDensity_of_local_on_finset {d r : ℕ} (hdr : 1 < d * r)
    {B : Finset (Fin d → ℤ)} {P : Set (Fin d → ℤ) → Prop}
    (hloc : ∀ W₁ W₂ : Set (Fin d → ℤ), (∀ z ∈ B, z ∈ W₁ ↔ z ∈ W₂) → (P W₁ ↔ P W₂)) :
    HasLatDensity d {t : Fin d → ℤ | P ((fun z ↦ t + z) ⁻¹' nonRFreeSet d r)}
      ((modelProb d r).real {ω : ModelSpace d r | P (randomNonRFree d r ω)}) := by
  classical
  have hAB : ∀ A ∈ localPowerset B P, A ⊆ B := fun A hA ↦
    Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
  have hset_eq : {t : Fin d → ℤ | P ((fun z ↦ t + z) ⁻¹' nonRFreeSet d r)} =
      ⋃ A ∈ localPowerset B P, patternSet d r (B \ A) A := by
    ext t
    simp only [Set.mem_ofPred_eq, iff_exists_mem_localPowerset hloc, Set.mem_iUnion,
      exists_prop, mem_patternSet_iff, Set.mem_preimage, mem_rFreeSet_iff_notMem]
  have hev_eq : {ω : ModelSpace d r | P (randomNonRFree d r ω)} =
      ⋃ A ∈ localPowerset B P, patternEvent d r (B \ A) A := by
    ext ω
    simp only [Set.mem_ofPred_eq, iff_exists_mem_localPowerset hloc, Set.mem_iUnion,
      exists_prop, mem_patternEvent_iff, randomRFree_def, Set.mem_compl_iff]
  have hdisj_set : Set.PairwiseDisjoint (localPowerset B P : Set (Finset (Fin d → ℤ)))
      (fun A ↦ patternSet d r (B \ A) A) :=
    fun A₁ h₁ A₂ h₂ hne ↦ disjoint_patternSet_sdiff (hAB A₁ h₁) (hAB A₂ h₂) hne
  have hdisj_ev : Set.PairwiseDisjoint (localPowerset B P : Set (Finset (Fin d → ℤ)))
      (fun A ↦ patternEvent d r (B \ A) A) :=
    fun A₁ h₁ A₂ h₂ hne ↦ disjoint_patternEvent_sdiff (hAB A₁ h₁) (hAB A₂ h₂) hne
  rw [hset_eq, hev_eq,
    measureReal_biUnion_finset hdisj_ev (fun A _ ↦ measurableSet_patternEvent d r (B \ A) A)]
  exact hasLatDensity_biUnion_disjoint (localPowerset B P) _ _ hdisj_set
    fun A _ ↦ (hasLatDensity_patternSet_and_eq_modelProb hdr (B \ A) A).1

end LocalEvents

/-! ### Lattice-graph component bounds, locality, and connected-$(L+1)$-subset packets -/

section GraphPackets

private def l1NatNorm {d : ℕ} (x : Fin d → ℤ) : ℕ := ∑ i : Fin d, (x i).natAbs

private lemma l1NatNorm_zero (d : ℕ) : l1NatNorm (0 : Fin d → ℤ) = 0 := by simp [l1NatNorm]

private lemma l1NatNorm_sub_le_step {d : ℕ} {x y z : Fin d → ℤ}
    (hadj : (latticeGraph d).Adj x y) :
    l1NatNorm (y - z) ≤ l1NatNorm (x - z) + 1 := by
  rw [latticeGraph_adj_def] at hadj
  calc ∑ i : Fin d, (y i - z i).natAbs
      ≤ ∑ i : Fin d, ((x i - z i).natAbs + (y i - x i).natAbs) :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [show y i - z i = (x i - z i) + (y i - x i) by ring]; exact Int.natAbs_add_le _ _
    _ = (∑ i : Fin d, (x i - z i).natAbs) + ∑ i : Fin d, (x i - y i).natAbs := by
        rw [Finset.sum_add_distrib]; congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by rw [← Int.natAbs_neg, neg_sub]
    _ = l1NatNorm (x - z) + 1 := by rw [l1NatNorm, hadj]; rfl

private lemma l1NatNorm_le_step {d : ℕ} {x y : Fin d → ℤ} (hadj : (latticeGraph d).Adj x y) :
    l1NatNorm y ≤ l1NatNorm x + 1 := by
  simpa [sub_zero] using l1NatNorm_sub_le_step (z := 0) hadj

private lemma mem_windowFinset_one_of_l1NatNorm_le {d M : ℕ} {x : Fin d → ℤ}
    (hx : l1NatNorm x ≤ M) : x ∈ windowFinset d 1 (M : ℝ) := by
  rw [mem_windowFinset_iff le_rfl, lqNorm_one]
  have hcast : (∑ i : Fin d, |(x i : ℝ)|) = (l1NatNorm x : ℝ) := by
    rw [l1NatNorm, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [hcast]; exact_mod_cast hx

private lemma l1NatNorm_window_le {d : ℕ} {q : ℝ≥0∞} {R : ℝ} {n : Fin d → ℤ}
    (hn : n ∈ window d q R) : l1NatNorm n ≤ d * ⌊R⌋₊ := by
  rw [window_def, Finset.mem_coe, windowFinset_def] at hn
  have hbox := mem_boxFinset_iff_natAbs.mp (Finset.mem_filter.mp hn).1
  exact (Finset.sum_le_sum fun i _ ↦ hbox i).trans_eq (by simp)

private lemma exists_reachable_l1NatNorm_eq {d : ℕ} {A : Set (Fin d → ℤ)}
    {u v : A} (p : (inducedLatticeGraph A).Walk u v) {m : ℕ}
    (hum : l1NatNorm u.1 ≤ m) (hmv : m ≤ l1NatNorm v.1) :
    ∃ w : A, (inducedLatticeGraph A).Reachable u w ∧ l1NatNorm w.1 = m := by
  induction p with
  | @nil u => exact ⟨u, SimpleGraph.Reachable.rfl, le_antisymm hum hmv⟩
  | @cons u y v hadj p ih =>
    have hstep := l1NatNorm_le_step (inducedLatticeGraph_adj.mp hadj)
    rcases eq_or_lt_of_le hum with rfl | hlt
    · exact ⟨u, SimpleGraph.Reachable.rfl, rfl⟩
    · obtain ⟨w, hrw, hwm⟩ := ih (hstep.trans hlt) hmv
      exact ⟨w, hadj.reachable.trans hrw, hwm⟩

private lemma l1NatNorm_lt_of_ncard_le {d L : ℕ} {A : Set (Fin d → ℤ)}
    {K : (inducedLatticeGraph A).ConnectedComponent} (hfin : K.supp.Finite)
    (hcard : K.supp.ncard ≤ L) {u₀ v : A} (hu₀ : u₀ ∈ K.supp) (hu₀_eq : u₀.1 = 0)
    (hv : v ∈ K.supp) : l1NatNorm v.1 < L := by
  classical
  by_contra hge; push Not at hge
  have hreach : (inducedLatticeGraph A).Reachable u₀ v := by
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu₀ hv
    exact SimpleGraph.ConnectedComponent.exact (hu₀.trans hv.symm)
  obtain ⟨p⟩ := hreach
  have hu₀_norm : l1NatNorm u₀.1 = 0 := by rw [hu₀_eq, l1NatNorm_zero]
  have hsub : Finset.range (L + 1) ⊆ hfin.toFinset.image (fun w : A ↦ l1NatNorm w.1) := by
    intro m hm
    obtain ⟨w, hrw, hwm⟩ := exists_reachable_l1NatNorm_eq p
      (hu₀_norm.trans_le (Nat.zero_le m)) ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)).trans hge)
    refine Finset.mem_image.mpr ⟨w, hfin.mem_toFinset.mpr ?_, hwm⟩
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu₀ ⊢
    exact (SimpleGraph.ConnectedComponent.sound hrw.symm).trans hu₀
  have hle : L + 1 ≤ K.supp.ncard := by
    calc L + 1 = (Finset.range (L + 1)).card := (Finset.card_range (L + 1)).symm
      _ ≤ (hfin.toFinset.image (fun w : A ↦ l1NatNorm w.1)).card := Finset.card_le_card hsub
      _ ≤ hfin.toFinset.card := Finset.card_image_le
      _ = K.supp.ncard := (Set.ncard_eq_toFinset_card K.supp hfin).symm
  omega

private lemma exists_adj_mem_notMem_of_walk {V : Type*} {G : SimpleGraph V} {S : Set V}
    {u w : V} (p : G.Walk u w) (hu : u ∈ S) (hw : w ∉ S) :
    ∃ x y : V, x ∈ S ∧ y ∉ S ∧ G.Adj x y := by
  induction p with
  | nil => exact absurd hu hw
  | @cons u v w hadj p ih =>
    by_cases hv : v ∈ S
    · exact ih hv hw
    · exact ⟨u, v, hu, hv, hadj⟩

private lemma reachable_transfer_of_subset {d : ℕ} {A₁ A₂ : Set (Fin d → ℤ)}
    {u v : A₁} (p : (inducedLatticeGraph A₁).Walk u v)
    (hsub : ∀ w : A₁, (inducedLatticeGraph A₁).Reachable u w → w.1 ∈ A₂) :
    (inducedLatticeGraph A₂).Reachable
      ⟨u.1, hsub u SimpleGraph.Reachable.rfl⟩ ⟨v.1, hsub v p.reachable⟩ := by
  induction p with
  | nil => exact SimpleGraph.Reachable.rfl
  | @cons u y v hadj p ih =>
    have hadj₂ : (inducedLatticeGraph A₂).Adj
        ⟨u.1, hsub u SimpleGraph.Reachable.rfl⟩ ⟨y.1, hsub y hadj.reachable⟩ := hadj
    exact hadj₂.reachable.trans (ih fun w hrw ↦ hsub w (hadj.reachable.trans hrw))

private lemma eq_component_supp_of_eq_on_window {d L : ℕ} {A₁ A₂ : Set (Fin d → ℤ)}
    (heq : ∀ z ∈ windowFinset d 1 ((L + 1 : ℕ) : ℝ), z ∈ A₁ ↔ z ∈ A₂)
    {K₁ : (inducedLatticeGraph A₁).ConnectedComponent} (hfin₁ : K₁.supp.Finite)
    (hcard₁ : K₁.supp.ncard ≤ L) (h0₁ : (0 : Fin d → ℤ) ∈ Subtype.val '' K₁.supp) :
    ∃ (h0A₂ : (0 : Fin d → ℤ) ∈ A₂),
      let K₂ := (inducedLatticeGraph A₂).connectedComponentMk ⟨0, h0A₂⟩
      Subtype.val '' K₂.supp = Subtype.val '' K₁.supp ∧
        K₂.supp.Finite ∧ K₂.supp.ncard = K₁.supp.ncard := by
  obtain ⟨u₀, hu₀_supp, hu₀_val⟩ := h0₁
  have hnorm_lt : ∀ w ∈ K₁.supp, l1NatNorm w.1 < L :=
    fun w hw ↦ l1NatNorm_lt_of_ncard_le hfin₁ hcard₁ hu₀_supp hu₀_val hw
  have hmem_A₂ : ∀ w ∈ K₁.supp, w.1 ∈ A₂ := fun w hw ↦
    (heq w.1 (mem_windowFinset_one_of_l1NatNorm_le
      ((hnorm_lt w hw).le.trans (Nat.le_succ L)))).mp w.2
  have h0A₂ : (0 : Fin d → ℤ) ∈ A₂ := hu₀_val ▸ hmem_A₂ u₀ hu₀_supp
  refine ⟨h0A₂, ?_⟩; intro K₂
  have hK₁_eq : K₁ = (inducedLatticeGraph A₁).connectedComponentMk u₀ :=
    ((SimpleGraph.ConnectedComponent.mem_supp_iff K₁ u₀).mp hu₀_supp).symm
  have hsub₁₂ : Subtype.val '' K₁.supp ⊆ Subtype.val '' K₂.supp := by
    rintro z ⟨v, hv_supp, rfl⟩
    rw [hK₁_eq, SimpleGraph.ConnectedComponent.mem_supp_iff] at hv_supp
    obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact hv_supp.symm
    have hwalk_A₂ : ∀ w : A₁, (inducedLatticeGraph A₁).Reachable u₀ w → w.1 ∈ A₂ := fun w hrw ↦
      hmem_A₂ w (by
        rw [hK₁_eq, SimpleGraph.ConnectedComponent.mem_supp_iff]
        exact SimpleGraph.ConnectedComponent.sound hrw.symm)
    have hr₂ := reachable_transfer_of_subset p hwalk_A₂
    rw [show (⟨u₀.1, hwalk_A₂ u₀ SimpleGraph.Reachable.rfl⟩ : A₂) = ⟨0, h0A₂⟩ from
      Subtype.ext hu₀_val] at hr₂
    exact ⟨⟨v.1, hwalk_A₂ v p.reachable⟩,
      (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr
        (SimpleGraph.ConnectedComponent.sound hr₂.symm), rfl⟩
  have hsub₂₁ : Subtype.val '' K₂.supp ⊆ Subtype.val '' K₁.supp := by
    rintro z ⟨v, hv_supp, rfl⟩; by_contra hnot
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hv_supp
    obtain ⟨q⟩ := SimpleGraph.ConnectedComponent.exact hv_supp.symm
    obtain ⟨x, y, ⟨x₁, hx₁_supp, hx₁_eq⟩, hyS, hadj⟩ := exists_adj_mem_notMem_of_walk
      (S := {w : A₂ | w.1 ∈ Subtype.val '' K₁.supp}) q ⟨u₀, hu₀_supp, hu₀_val⟩ hnot
    have hy_norm : l1NatNorm y.1 ≤ L + 1 := by
      have hstep := l1NatNorm_le_step (inducedLatticeGraph_adj.mp hadj)
      have hx_lt := hnorm_lt x₁ hx₁_supp; rw [hx₁_eq] at hx_lt; omega
    have hy_A₁ : y.1 ∈ A₁ := (heq y.1 (mem_windowFinset_one_of_l1NatNorm_le hy_norm)).mpr y.2
    have hadj₁ : (inducedLatticeGraph A₁).Adj x₁ ⟨y.1, hy_A₁⟩ := by
      rw [inducedLatticeGraph_adj]; rw [inducedLatticeGraph_adj, ← hx₁_eq] at hadj; exact hadj
    have hy_supp₁ : (⟨y.1, hy_A₁⟩ : A₁) ∈ K₁.supp := by
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx₁_supp ⊢
      exact (SimpleGraph.ConnectedComponent.sound hadj₁.symm.reachable).trans hx₁_supp
    exact hyS ⟨⟨y.1, hy_A₁⟩, hy_supp₁, rfl⟩
  have hsupp_eq : Subtype.val '' K₂.supp = Subtype.val '' K₁.supp :=
    Set.Subset.antisymm hsub₂₁ hsub₁₂
  exact ⟨hsupp_eq,
    (hsupp_eq ▸ hfin₁.image Subtype.val).of_finite_image Subtype.coe_injective.injOn,
    by rw [← Set.ncard_image_of_injective K₂.supp Subtype.coe_injective, hsupp_eq,
        Set.ncard_image_of_injective K₁.supp Subtype.coe_injective]⟩

private def shiftSubEquiv {d : ℕ} (A : Set (Fin d → ℤ)) (t : Fin d → ℤ) :
    ((fun x ↦ t + x) ⁻¹' A) ≃ A where
  toFun v := ⟨t + v.1, v.2⟩
  invFun w := ⟨-t + w.1, by simp⟩
  left_inv v := Subtype.ext (by simp)
  right_inv w := Subtype.ext (by simp)

private lemma shiftSubEquiv_comp_supp {d : ℕ} (A : Set (Fin d → ℤ)) (t : Fin d → ℤ)
    (K' : (inducedLatticeGraph ((fun x ↦ t + x) ⁻¹' A)).ConnectedComponent)
    {v₀ : (fun x ↦ t + x) ⁻¹' A} (hv₀ : v₀ ∈ K'.supp) :
    let K := (inducedLatticeGraph A).connectedComponentMk (shiftSubEquiv A t v₀)
    K.supp = shiftSubEquiv A t '' K'.supp ∧
      Subtype.val '' K.supp = (fun y ↦ t + y) '' (Subtype.val '' K'.supp) := by
  intro K
  let φ : inducedLatticeGraph ((fun y ↦ t + y) ⁻¹' A) →g inducedLatticeGraph A :=
    { toFun := shiftSubEquiv A t
      map_rel' := fun huv ↦ by
        rw [inducedLatticeGraph_adj, latticeGraph_adj_def] at huv ⊢
        simpa [shiftSubEquiv, add_sub_add_left_eq_sub] using huv }
  let ψ : inducedLatticeGraph A →g inducedLatticeGraph ((fun y ↦ t + y) ⁻¹' A) :=
    { toFun := (shiftSubEquiv A t).symm
      map_rel' := fun huv ↦ by
        rw [inducedLatticeGraph_adj, latticeGraph_adj_def] at huv ⊢
        simpa [shiftSubEquiv, add_sub_add_left_eq_sub] using huv }
  have hK' : K' = (inducedLatticeGraph _).connectedComponentMk v₀ :=
    ((SimpleGraph.ConnectedComponent.mem_supp_iff K' v₀).mp hv₀).symm
  have hsupp : K.supp = shiftSubEquiv A t '' K'.supp := by
    ext w; rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
    refine ⟨fun hw ↦ ⟨(shiftSubEquiv A t).symm w, ?_, (shiftSubEquiv A t).apply_symm_apply w⟩,
      fun ⟨u, hu, hwu⟩ ↦ hwu ▸ ?_⟩
    · rw [hK', SimpleGraph.ConnectedComponent.mem_supp_iff]
      simpa [ψ] using SimpleGraph.ConnectedComponent.sound
        ((SimpleGraph.ConnectedComponent.exact hw).map ψ)
    · rw [hK', SimpleGraph.ConnectedComponent.mem_supp_iff] at hu
      exact SimpleGraph.ConnectedComponent.sound ((SimpleGraph.ConnectedComponent.exact hu).map φ)
  refine ⟨hsupp, ?_⟩
  ext z; constructor
  · rintro ⟨w, hw, rfl⟩; rw [hsupp] at hw; obtain ⟨u, hu, rfl⟩ := hw
    exact ⟨u.1, ⟨u, hu, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨shiftSubEquiv A t u, hsupp ▸ ⟨u, hu, rfl⟩, rfl⟩

/-- Growth of a connected subset of cardinality `k + 1` inside a finite lattice component of
size `> k`, staying within $\ell_1$-radius `k` of `v₀`. -/
private lemma exists_connected_finset_card_succ {d : ℕ} {A : Set (Fin d → ℤ)}
    {K : (inducedLatticeGraph A).ConnectedComponent} (hfin : K.supp.Finite)
    {v₀ : A} (hv₀ : v₀ ∈ K.supp) :
    ∀ k : ℕ, k < K.supp.ncard →
      ∃ Q : Finset (Fin d → ℤ),
        (Q : Set (Fin d → ℤ)) ⊆ Subtype.val '' K.supp ∧ v₀.1 ∈ Q ∧ Q.card = k + 1 ∧
        (inducedLatticeGraph (Q : Set (Fin d → ℤ))).Preconnected ∧
        ∀ z ∈ Q, z - v₀.1 ∈ windowFinset d 1 (k : ℝ) := by
  classical
  let H_fin : Finset A := hfin.toFinset
  have hH_card : H_fin.card = K.supp.ncard := (Set.ncard_eq_toFinset_card K.supp hfin).symm
  have hsub_ind : ∀ k : ℕ, k < H_fin.card →
      ∃ S : Finset A, S ⊆ H_fin ∧ v₀ ∈ S ∧ S.card = k + 1 ∧
        (inducedLatticeGraph ((S.image Subtype.val : Finset (Fin d → ℤ)) :
          Set (Fin d → ℤ))).Preconnected ∧
        ∀ u ∈ S, l1NatNorm (u.1 - v₀.1) ≤ k := by
    intro k; induction k with
    | zero =>
      intro _
      refine ⟨{v₀}, Finset.singleton_subset_iff.mpr (hfin.mem_toFinset.mpr hv₀),
        Finset.mem_singleton_self v₀, Finset.card_singleton v₀, ?_, fun u hu ↦ ?_⟩
      · intro u₁ u₂
        have hu₁ : u₁.1 = v₀.1 := by simpa using u₁.2
        have hu₂ : u₂.1 = v₀.1 := by simpa using u₂.2
        have heq : u₁ = u₂ := Subtype.ext (hu₁.trans hu₂.symm)
        exact heq ▸ SimpleGraph.Reachable.rfl
      · rw [Finset.mem_singleton.mp hu, sub_self, l1NatNorm_zero]
    | succ k ih =>
      intro hk
      obtain ⟨S, hSH, hv₀S, hScard, hScon, hSdist⟩ := ih (Nat.lt_of_succ_lt hk)
      obtain ⟨w, hwH, hwS⟩ : ∃ w ∈ H_fin, w ∉ S := by
        by_contra hall; push Not at hall; have := Finset.card_le_card hall; omega
      have hwK : w ∈ K.supp := hfin.mem_toFinset.mp hwH
      have hrw : (inducedLatticeGraph A).Reachable v₀ w :=
        SimpleGraph.ConnectedComponent.exact
          (((SimpleGraph.ConnectedComponent.mem_supp_iff K v₀).mp hv₀).trans
            ((SimpleGraph.ConnectedComponent.mem_supp_iff K w).mp hwK).symm)
      obtain ⟨p⟩ := hrw
      obtain ⟨x, y, hxS, hyS, hadj⟩ :=
        exists_adj_mem_notMem_of_walk (S := (S : Set A)) p hv₀S hwS
      have hyH : y ∈ H_fin := by
        rw [hfin.mem_toFinset, SimpleGraph.ConnectedComponent.mem_supp_iff]
        have hxK : x ∈ K.supp := hfin.mem_toFinset.mp (hSH hxS)
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hxK
        exact (SimpleGraph.ConnectedComponent.sound hadj.symm.reachable).trans hxK
      let S' : Finset A := insert y S
      refine ⟨S', Finset.insert_subset_iff.mpr ⟨hyH, hSH⟩, Finset.mem_insert_of_mem hv₀S,
        by rw [Finset.card_insert_of_notMem hyS, hScard], ?_, fun u hu ↦ ?_⟩
      · let Q : Set (Fin d → ℤ) := ((S.image Subtype.val : Finset _) : Set (Fin d → ℤ))
        let Q' : Set (Fin d → ℤ) := ((S'.image Subtype.val : Finset _) : Set (Fin d → ℤ))
        have hQQ' : Q ⊆ Q' := fun z hz ↦
          Finset.mem_coe.mpr (Finset.image_subset_image (Finset.subset_insert y S) hz)
        let ι : inducedLatticeGraph Q →g inducedLatticeGraph Q' :=
          { toFun := fun z ↦ ⟨z.1, hQQ' z.2⟩, map_rel' := fun h ↦ h }
        have hxQ : x.1 ∈ Q := Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hxS)
        have hv₀Q : v₀.1 ∈ Q := Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hv₀S)
        have hreachQ' : ∀ z : Q',
            (inducedLatticeGraph Q').Reachable z ⟨v₀.1, hQQ' hv₀Q⟩ := by
          rintro ⟨z, hz⟩
          have hz_mem : z ∈ S'.image Subtype.val := Finset.mem_coe.mp hz
          rw [Finset.image_insert, Finset.mem_insert] at hz_mem
          rcases hz_mem with rfl | hzS
          · have hadj' : (inducedLatticeGraph Q').Adj ⟨y.1, hz⟩ ⟨x.1, hQQ' hxQ⟩ := hadj.symm
            exact hadj'.reachable.trans ((hScon ⟨x.1, hxQ⟩ ⟨v₀.1, hv₀Q⟩).map ι)
          · exact (hScon ⟨z, Finset.mem_coe.mpr hzS⟩ ⟨v₀.1, hv₀Q⟩).map ι
        exact fun z₁ z₂ ↦ (hreachQ' z₁).trans (hreachQ' z₂).symm
      · rcases Finset.mem_insert.mp hu with rfl | huS
        · exact (l1NatNorm_sub_le_step (inducedLatticeGraph_adj.mp hadj)).trans
            (Nat.succ_le_succ (hSdist x hxS))
        · exact (hSdist u huS).trans (Nat.le_succ k)
  intro k hk
  obtain ⟨S, hSH, hv₀S, hScard, hScon, hSdist⟩ := hsub_ind k (hH_card ▸ hk)
  refine ⟨S.image Subtype.val, ?_, Finset.mem_image_of_mem _ hv₀S,
    (Finset.card_image_of_injective S Subtype.coe_injective).trans hScard, hScon, ?_⟩
  · rintro z hz; obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨u, hfin.mem_toFinset.mp (hSH huS), rfl⟩
  · intro z hz; obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp hz
    exact mem_windowFinset_one_of_l1NatNorm_le (hSdist u huS)

/-- The $\ell_1$-window enlargement $F + P_{d,1}(L)$ of a finite set $F \subseteq \mathbb{Z}^d$. -/
private noncomputable def enlargeFinset (d : ℕ) (F : Finset (Fin d → ℤ)) (L : ℕ) :
    Finset (Fin d → ℤ) :=
  F.biUnion (fun x ↦ (windowFinset d 1 (L : ℝ)).image (fun n ↦ x + n))

/-- Packet cardinality bound (`eq:packet`, L1015–1018): if each point of $S_{> L} \subseteq A$
belongs to a distinct finite component of $A$ with strictly more than $L$ vertices, then
$\#(S_{> L} \cap F) \le \#(F + P_{d,1}(L)) / (L + 1)$ for every finite $F \subseteq \mathbb{Z}^d$.
-/
private lemma packet_card_bound {d : ℕ} {A S_gt : Set (Fin d → ℤ)} (L : ℕ) (hSA : S_gt ⊆ A)
    (hgt : ∀ t (ht : t ∈ S_gt),
      let K := (inducedLatticeGraph A).connectedComponentMk ⟨t, hSA ht⟩
      K.supp.Finite ∧ L < K.supp.ncard)
    (hinj : ∀ t₁ (ht₁ : t₁ ∈ S_gt) t₂ (ht₂ : t₂ ∈ S_gt),
      (inducedLatticeGraph A).connectedComponentMk ⟨t₁, hSA ht₁⟩ =
        (inducedLatticeGraph A).connectedComponentMk ⟨t₂, hSA ht₂⟩ → t₁ = t₂)
    (F : Finset (Fin d → ℤ)) :
    ((S_gt ∩ (F : Set (Fin d → ℤ))).ncard : ℝ) ≤
      ((enlargeFinset d F L).card : ℝ) / ((L : ℝ) + 1) := by
  classical
  let T : Finset (Fin d → ℤ) := F.filter (· ∈ S_gt)
  have hT_eq : S_gt ∩ (F : Set (Fin d → ℤ)) = (T : Set (Fin d → ℤ)) := by ext x; simp [T, and_comm]
  have hex : ∀ t : T, ∃ Q : Finset (Fin d → ℤ),
      (Q : Set (Fin d → ℤ)) ⊆ Subtype.val ''
        ((inducedLatticeGraph A).connectedComponentMk
          ⟨t.1, hSA (Finset.mem_filter.mp t.2).2⟩).supp ∧
      Q.card = L + 1 ∧ Q ⊆ enlargeFinset d F L := by
    intro ⟨t, htT⟩
    obtain ⟨htF, htS⟩ := Finset.mem_filter.mp htT
    obtain ⟨hfin, hL⟩ := hgt t htS
    obtain ⟨Q, hQsupp, _, hQcard, _, hQwin⟩ := exists_connected_finset_card_succ hfin
      (v₀ := ⟨t, hSA htS⟩) ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl) L hL
    refine ⟨Q, hQsupp, hQcard, fun z hz ↦ Finset.mem_biUnion.mpr
      ⟨t, htF, Finset.mem_image.mpr ⟨z - t, hQwin z hz, by simp⟩⟩⟩
  let Qfn (t : Fin d → ℤ) : Finset (Fin d → ℤ) :=
    if ht : t ∈ T then (hex ⟨t, ht⟩).choose else ∅
  have hQ_sub : T.biUnion Qfn ⊆ enlargeFinset d F L := by
    intro z hz; obtain ⟨t, htT, hzQ⟩ := Finset.mem_biUnion.mp hz
    simp only [Qfn, htT, ↓reduceDIte] at hzQ
    exact (hex ⟨t, htT⟩).choose_spec.2.2 hzQ
  have hQ_disj : Set.PairwiseDisjoint (T : Set (Fin d → ℤ)) Qfn := by
    intro t₁ ht₁ t₂ ht₂ hne
    change Disjoint (Qfn t₁) (Qfn t₂); rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    have ht₁T : t₁ ∈ T := ht₁; have ht₂T : t₂ ∈ T := ht₂
    simp only [Qfn, ht₁T, ht₂T, ↓reduceDIte] at hz₁ hz₂
    obtain ⟨u₁, hu₁, rfl⟩ := (hex ⟨t₁, ht₁T⟩).choose_spec.1 hz₁
    obtain ⟨u₂, hu₂, hu_eq⟩ := (hex ⟨t₂, ht₂T⟩).choose_spec.1 hz₂
    have hu₁₂ : u₁ = u₂ := Subtype.ext hu_eq.symm; subst hu₁₂
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu₁ hu₂
    exact hne (hinj t₁ (Finset.mem_filter.mp ht₁T).2 t₂ (Finset.mem_filter.mp ht₂T).2
      (hu₁.symm.trans hu₂))
  have hmul : T.card * (L + 1) ≤ (enlargeFinset d F L).card := by
    calc T.card * (L + 1) = ∑ t ∈ T, (Qfn t).card := by
          rw [← smul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          simp only [Qfn, ht, ↓reduceDIte]; exact (hex ⟨t, ht⟩).choose_spec.2.1.symm
      _ = (T.biUnion Qfn).card := (Finset.card_biUnion hQ_disj).symm
      _ ≤ (enlargeFinset d F L).card := Finset.card_le_card hQ_sub
  rw [hT_eq, Set.ncard_coe_finset, le_div_iff₀ (by positivity)]
  exact_mod_cast hmul

/-- Window enlargement bounds (`eq:representative-density-window-enlargement`, L1038–1043):
$(2X+1)^d \le \#(F_X + P_{d,1}(L)) \le (2X + 2L + 1)^d$. -/
private lemma card_enlargeFinset_box_bounds (d X L : ℕ) :
    (boxFinset d X).card ≤ (enlargeFinset d (boxFinset d X) L).card ∧
      (enlargeFinset d (boxFinset d X) L).card ≤ (2 * X + 2 * L + 1) ^ d := by
  refine ⟨Finset.card_le_card fun x hx ↦ Finset.mem_biUnion.mpr
    ⟨x, hx, Finset.mem_image.mpr ⟨0, zero_mem_windowFinset (Nat.cast_nonneg L), add_zero x⟩⟩, ?_⟩
  have hsub : enlargeFinset d (boxFinset d X) L ⊆ boxFinset d (X + L) := by
    intro z hz
    obtain ⟨x, hx, hz_im⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz_im
    rw [mem_boxFinset_iff_natAbs] at hx ⊢
    rw [windowFinset_def] at hn
    have hn_box := mem_boxFinset_iff_natAbs.mp (Finset.mem_filter.mp hn).1
    have hfloor : ⌊(L : ℝ)⌋₊ = L := Nat.floor_natCast L
    exact fun i ↦ (Int.natAbs_add_le _ _).trans (Nat.add_le_add (hx i) (hfloor ▸ hn_box i))
  calc (enlargeFinset d (boxFinset d X) L).card
      ≤ (boxFinset d (X + L)).card := Finset.card_le_card hsub
    _ = (2 * (X + L) + 1) ^ d := card_boxFinset d (X + L)
    _ = (2 * X + 2 * L + 1) ^ d := by ring_nf

private lemma tendsto_enlargeFinset_box_ratio (d L : ℕ) :
    Tendsto (fun X : ℕ ↦
      ((enlargeFinset d (boxFinset d X) L).card : ℝ) / (2 * (X : ℝ) + 1) ^ d)
      atTop (𝓝 1) := by
  have hup : Tendsto (fun X : ℕ ↦ (2 * (X : ℝ) + 2 * (L : ℝ) + 1) ^ d / (2 * (X : ℝ) + 1) ^ d)
      atTop (𝓝 1) := by
    have hbase : Tendsto (fun X : ℕ ↦ (2 * (X : ℝ) + 2 * (L : ℝ) + 1) / (2 * (X : ℝ) + 1))
        atTop (𝓝 1) := by
      have hsplit : ∀ X : ℕ, (2 * (X : ℝ) + 2 * (L : ℝ) + 1) / (2 * (X : ℝ) + 1) =
          1 + (2 * (L : ℝ)) / (2 * (X : ℝ) + 1) := fun X ↦ by
        have : (2 * (X : ℝ) + 1) ≠ 0 := by positivity
        field_simp; ring
      simp_rw [hsplit]
      have hlim : Tendsto (fun X : ℕ ↦ (2 * (L : ℝ)) / (2 * (X : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.add hlim
    simpa [div_pow, one_pow] using hbase.pow d
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun X ↦ ?_) (fun X ↦ ?_)
  · have hb := (card_enlargeFinset_box_bounds d X L).1; rw [card_boxFinset] at hb
    exact (one_le_div (by positivity)).mpr (by exact_mod_cast hb)
  · exact div_le_div_of_nonneg_right
      (by exact_mod_cast (card_enlargeFinset_box_bounds d X L).2) (by positivity)

end GraphPackets

/-! ### Unified component-marking truncation and representative densities -/

section TruncationAndRepresentatives

/-- Master truncation-and-packet convergence lemma (`eq:representative-density-liminf`–
`eq:representative-truncation-limit`, L1002–1065). -/
private lemma hasLatDensity_of_truncation {d r : ℕ}
    {S : Set (Fin d → ℤ)} {S_le : ℕ → Set (Fin d → ℤ)}
    {E : Set (ModelSpace d r)} {E_le : ℕ → Set (ModelSpace d r)}
    (hsub_S : ∀ L, S_le L ⊆ S) (hmeas_le : ∀ L, MeasurableSet (E_le L))
    (hmono_E : Monotone E_le) (hiUnion_E : (⋃ L : ℕ, E_le L) = E)
    (hdens_le : ∀ L, HasLatDensity d (S_le L) ((modelProb d r).real (E_le L)))
    (hpacket : ∀ L X, (((S \ S_le L) ∩ boxSet d X).ncard : ℝ) ≤
      ((enlargeFinset d (boxFinset d X) L).card : ℝ) / ((L : ℝ) + 1)) :
    MeasurableSet E ∧ HasLatDensity d S ((modelProb d r).real E) := by
  have hmeas_E : MeasurableSet E := hiUnion_E ▸ MeasurableSet.iUnion hmeas_le
  refine ⟨hmeas_E, ?_⟩
  let lam (L : ℕ) : ℝ := (modelProb d r).real (E_le L)
  let lam_lim : ℝ := (modelProb d r).real E
  have hlam_le : ∀ L, lam L ≤ lam_lim := fun L ↦
    measureReal_mono (hiUnion_E ▸ Set.subset_iUnion E_le L)
  have hlam_tend : Tendsto lam atTop (𝓝 lam_lim) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (hiUnion_E ▸ tendsto_measure_iUnion_atTop hmono_E)
  have hinv_tend : Tendsto (fun L : ℕ ↦ 1 / ((L : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  rw [hasLatDensity_def, Metric.tendsto_atTop]; intro ε hε
  obtain ⟨L₁, hL₁⟩ := Metric.tendsto_atTop.mp hlam_tend (ε / 2) (by linarith)
  obtain ⟨L₂, hL₂⟩ := Metric.tendsto_atTop.mp hinv_tend (ε / 4) (by linarith)
  let L := max L₁ L₂
  have hlam_close : lam_lim - ε / 2 < lam L := by
    linarith [(abs_lt.mp (hL₁ L (le_max_left _ _))).1]
  have hinv_small : 1 / ((L : ℝ) + 1) < ε / 4 := by
    linarith [(abs_lt.mp (hL₂ L (le_max_right _ _))).2]
  obtain ⟨X₁, hX₁⟩ := Metric.tendsto_atTop.mp (hdens_le L) (ε / 2) (by linarith)
  obtain ⟨X₂, hX₂⟩ := Metric.tendsto_atTop.mp (tendsto_enlargeFinset_box_ratio d L) 1 zero_lt_one
  refine ⟨max X₁ X₂, fun X hX ↦ ?_⟩
  have hX_dens := abs_lt.mp (hX₁ X ((le_max_left _ _).trans hX))
  have hX_enl : ((enlargeFinset d (boxFinset d X) L).card : ℝ) / (2 * (X : ℝ) + 1) ^ d < 2 := by
    linarith [(abs_lt.mp (hX₂ X ((le_max_right _ _).trans hX))).2]
  have hden_pos : (0 : ℝ) < (2 * (X : ℝ) + 1) ^ d := by positivity
  have hbox_fin : (boxSet d X).Finite := (boxFinset d X).finite_toSet
  have hlo_ncard : ((S_le L ∩ boxSet d X).ncard : ℝ) ≤ ((S ∩ boxSet d X).ncard : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_inter_left _ (hsub_S L))
      (hbox_fin.subset Set.inter_subset_right)
  have hsplit_ncard : ((S ∩ boxSet d X).ncard : ℝ) =
      ((S_le L ∩ boxSet d X).ncard : ℝ) + (((S \ S_le L) ∩ boxSet d X).ncard : ℝ) := by
    have hdj : Disjoint (S_le L ∩ boxSet d X) ((S \ S_le L) ∩ boxSet d X) :=
      disjoint_sdiff_self_right.mono Set.inter_subset_left Set.inter_subset_left
    have hunion : (S_le L ∩ boxSet d X) ∪ ((S \ S_le L) ∩ boxSet d X) = S ∩ boxSet d X := by
      ext x; by_cases hx : x ∈ S_le L <;> simp [hx, fun h ↦ hsub_S L h]
    have hnat := Set.ncard_union_eq hdj
      (hbox_fin.subset Set.inter_subset_right) (hbox_fin.subset Set.inter_subset_right)
    rw [hunion] at hnat; exact_mod_cast hnat
  have hpack_div : (((S \ S_le L) ∩ boxSet d X).ncard : ℝ) / (2 * (X : ℝ) + 1) ^ d < ε / 2 := by
    calc (((S \ S_le L) ∩ boxSet d X).ncard : ℝ) / (2 * (X : ℝ) + 1) ^ d
        ≤ (((enlargeFinset d (boxFinset d X) L).card : ℝ) / ((L : ℝ) + 1)) /
            (2 * (X : ℝ) + 1) ^ d := div_le_div_of_nonneg_right (hpacket L X) hden_pos.le
      _ = (1 / ((L : ℝ) + 1)) *
            (((enlargeFinset d (boxFinset d X) L).card : ℝ) / (2 * (X : ℝ) + 1) ^ d) := by ring
      _ ≤ (1 / ((L : ℝ) + 1)) * 2 := mul_le_mul_of_nonneg_left hX_enl.le (by positivity)
      _ < (ε / 4) * 2 := mul_lt_mul_of_pos_right hinv_small two_pos
      _ = ε / 2 := by ring
  rw [Real.dist_eq, abs_lt]
  refine ⟨?_, ?_⟩
  · have hlo_div := div_le_div_of_nonneg_right hlo_ncard hden_pos.le
    linarith [hX_dens.1, hlam_close]
  · rw [hsplit_ncard, add_div]; linarith [hX_dens.2, hlam_le L, hpack_div]

/-- General lexicographic representative operator on finite components of `A` marked via `mark`. -/
private def compMarkedRep {d : ℕ} (A : Set (Fin d → ℤ))
    (mark : Set (Fin d → ℤ) → Set (Fin d → ℤ)) : Set (Fin d → ℤ) :=
  {x | ∃ K : (inducedLatticeGraph A).ConnectedComponent,
    K.supp.Finite ∧ x ∈ mark (Subtype.val '' K.supp) ∧
      ∀ y ∈ mark (Subtype.val '' K.supp), toLex x ≤ toLex y}

private def compMarkedRepLe {d : ℕ} (L : ℕ) (A : Set (Fin d → ℤ))
    (mark : Set (Fin d → ℤ) → Set (Fin d → ℤ)) : Set (Fin d → ℤ) :=
  {x | ∃ K : (inducedLatticeGraph A).ConnectedComponent,
    K.supp.Finite ∧ K.supp.ncard ≤ L ∧ x ∈ mark (Subtype.val '' K.supp) ∧
      ∀ y ∈ mark (Subtype.val '' K.supp), toLex x ≤ toLex y}

private lemma compMarkedRepLe_subset {d L : ℕ} (A : Set (Fin d → ℤ))
    (mark : Set (Fin d → ℤ) → Set (Fin d → ℤ)) :
    compMarkedRepLe L A mark ⊆ compMarkedRep A mark :=
  fun _ ⟨K, hfin, _, hx, hmin⟩ ↦ ⟨K, hfin, hx, hmin⟩

private lemma iUnion_compMarkedRepLe {d : ℕ} (A : Set (Fin d → ℤ))
    (mark : Set (Fin d → ℤ) → Set (Fin d → ℤ)) :
    (⋃ L : ℕ, compMarkedRepLe L A mark) = compMarkedRep A mark :=
  Set.Subset.antisymm (Set.iUnion_subset fun _ ↦ compMarkedRepLe_subset A mark)
    fun _ ⟨K, hfin, hx, hmin⟩ ↦ Set.mem_iUnion.mpr ⟨K.supp.ncard, K, hfin, le_rfl, hx, hmin⟩

private lemma compMarkedRepLe_mono {d : ℕ} (A : Set (Fin d → ℤ))
    (mark : Set (Fin d → ℤ) → Set (Fin d → ℤ)) :
    Monotone (fun L : ℕ ↦ compMarkedRepLe L A mark) :=
  fun _ _ hL _ ⟨K, hfin, hcard, hx, hmin⟩ ↦ ⟨K, hfin, hcard.trans hL, hx, hmin⟩

private lemma toLex_add_le_iff {d : ℕ} (t x y : Fin d → ℤ) :
    toLex (t + x) ≤ toLex (t + y) ↔ toLex x ≤ toLex y := by
  constructor <;> intro h <;> rcases lt_or_eq_of_le h with ⟨i, hpre, hi⟩ | heq
  · exact le_of_lt ⟨i, fun j hj ↦ add_left_cancel (hpre j hj), by simpa using hi⟩
  · have hxy : x = y := add_left_cancel (toLex.injective heq); subst hxy; exact le_rfl
  · exact le_of_lt ⟨i, fun j hj ↦ show toLex (t + x) j = toLex (t + y) j from
      congrArg (t j + ·) (hpre j hj),
      by change t i + x i < t i + y i; linarith [show x i < y i from hi]⟩
  · rw [toLex.injective heq]

private lemma compMarkedRepLe_preimage_add_subset {d L : ℕ} (A : Set (Fin d → ℤ))
    {mark : Set (Fin d → ℤ) → Set (Fin d → ℤ)} (hsub : ∀ S, mark S ⊆ S)
    (hcov : ∀ (t : Fin d → ℤ) S, mark ((fun y ↦ t + y) '' S) = (fun y ↦ t + y) '' mark S)
    (t : Fin d → ℤ) :
    compMarkedRepLe L ((fun x ↦ t + x) ⁻¹' A) mark ⊆
      (fun x ↦ t + x) ⁻¹' compMarkedRepLe L A mark := by
  rintro x ⟨K', hfin', hcard', hxM', hmin'⟩
  obtain ⟨v₀, hv₀, rfl⟩ := hsub _ hxM'
  obtain ⟨hsupp_eq, himg_eq⟩ := shiftSubEquiv_comp_supp A t K' hv₀
  let K := (inducedLatticeGraph A).connectedComponentMk (shiftSubEquiv A t v₀)
  refine ⟨K, hsupp_eq ▸ hfin'.image (shiftSubEquiv A t),
    by rw [hsupp_eq, Set.ncard_image_of_injective _ (shiftSubEquiv A t).injective]; exact hcard',
    by rw [himg_eq, hcov]; exact ⟨v₀.1, hxM', rfl⟩, fun y hy ↦ ?_⟩
  rw [himg_eq, hcov] at hy; obtain ⟨u, hu, rfl⟩ := hy
  exact (toLex_add_le_iff t v₀.1 u).mpr (hmin' u hu)

private lemma compMarkedRepLe_preimage_add {d L : ℕ} (A : Set (Fin d → ℤ))
    {mark : Set (Fin d → ℤ) → Set (Fin d → ℤ)} (hsub : ∀ S, mark S ⊆ S)
    (hcov : ∀ (t : Fin d → ℤ) S, mark ((fun y ↦ t + y) '' S) = (fun y ↦ t + y) '' mark S)
    (t : Fin d → ℤ) :
    compMarkedRepLe L ((fun x ↦ t + x) ⁻¹' A) mark =
      (fun x ↦ t + x) ⁻¹' compMarkedRepLe L A mark := by
  refine Set.Subset.antisymm (compMarkedRepLe_preimage_add_subset A hsub hcov t) fun x hx ↦ ?_
  have hback := compMarkedRepLe_preimage_add_subset (L := L) ((fun z ↦ t + z) ⁻¹' A) hsub hcov (-t)
  rw [show (fun y ↦ -t + y) ⁻¹' ((fun z ↦ t + z) ⁻¹' A) = A from by ext y; simp] at hback
  simpa using hback hx

private lemma zero_mem_compMarkedRepLe_iff_of_eq_on {d L : ℕ} {A₁ A₂ : Set (Fin d → ℤ)}
    {mark : Set (Fin d → ℤ) → Set (Fin d → ℤ)} (hsub : ∀ S, mark S ⊆ S)
    (heq : ∀ z ∈ windowFinset d 1 ((L + 1 : ℕ) : ℝ), z ∈ A₁ ↔ z ∈ A₂) :
    (0 : Fin d → ℤ) ∈ compMarkedRepLe L A₁ mark ↔
      (0 : Fin d → ℤ) ∈ compMarkedRepLe L A₂ mark := by
  have himp : ∀ {B₁ B₂ : Set (Fin d → ℤ)},
      (∀ z ∈ windowFinset d 1 ((L + 1 : ℕ) : ℝ), z ∈ B₁ ↔ z ∈ B₂) →
      (0 : Fin d → ℤ) ∈ compMarkedRepLe L B₁ mark →
      (0 : Fin d → ℤ) ∈ compMarkedRepLe L B₂ mark := by
    intro B₁ B₂ hB ⟨K₁, hfin₁, hcard₁, h0M₁, hmin₁⟩
    obtain ⟨h0B₂, hsupp_eq, hfin₂, hncard_eq⟩ :=
      eq_component_supp_of_eq_on_window hB hfin₁ hcard₁ (hsub _ h0M₁)
    exact ⟨(inducedLatticeGraph B₂).connectedComponentMk ⟨0, h0B₂⟩, hfin₂,
      hncard_eq ▸ hcard₁, hsupp_eq ▸ h0M₁, fun y hy ↦ hmin₁ y (hsupp_eq ▸ hy)⟩
  exact ⟨himp heq, himp fun z hz ↦ (heq z hz).symm⟩

private lemma packet_compMarkedRep_sdiff {d : ℕ} (A : Set (Fin d → ℤ))
    {mark : Set (Fin d → ℤ) → Set (Fin d → ℤ)} (hsub : ∀ S, mark S ⊆ S) (L X : ℕ) :
    (((compMarkedRep A mark \ compMarkedRepLe L A mark) ∩ boxSet d X).ncard : ℝ) ≤
      ((enlargeFinset d (boxFinset d X) L).card : ℝ) / ((L : ℝ) + 1) := by
  have hSA : compMarkedRep A mark \ compMarkedRepLe L A mark ⊆ A := by
    rintro t ⟨⟨K, _, htM, _⟩, _⟩; obtain ⟨v, _, rfl⟩ := hsub _ htM; exact v.2
  refine packet_card_bound L hSA ?_ ?_ (boxFinset d X)
  · intro t ht
    rcases ht.1 with ⟨K, hfin, htM, hmin⟩
    rcases hsub _ htM with ⟨v, hv, hveq⟩
    have hK_eq : K = (inducedLatticeGraph A).connectedComponentMk ⟨t, hSA ht⟩ := by
      have hv_cast : v = ⟨t, hSA ht⟩ := Subtype.ext hveq; subst hv_cast
      exact ((SimpleGraph.ConnectedComponent.mem_supp_iff K _).mp hv).symm
    subst hK_eq; refine ⟨hfin, ?_⟩
    by_contra hle; push Not at hle; exact ht.2 ⟨_, hfin, hle, htM, hmin⟩
  · intro t₁ ht₁ t₂ ht₂ hcomp_eq
    rcases ht₁.1 with ⟨K₁, _, ht₁M, hmin₁⟩
    rcases ht₂.1 with ⟨K₂, _, ht₂M, hmin₂⟩
    rcases hsub _ ht₁M with ⟨v₁, hv₁, hv₁_eq⟩
    rcases hsub _ ht₂M with ⟨v₂, hv₂, hv₂_eq⟩
    have hK₁ : K₁ = (inducedLatticeGraph A).connectedComponentMk ⟨t₁, hSA ht₁⟩ := by
      have hv : v₁ = ⟨t₁, hSA ht₁⟩ := Subtype.ext hv₁_eq; subst hv
      exact ((SimpleGraph.ConnectedComponent.mem_supp_iff K₁ _).mp hv₁).symm
    have hK₂ : K₂ = (inducedLatticeGraph A).connectedComponentMk ⟨t₂, hSA ht₂⟩ := by
      have hv : v₂ = ⟨t₂, hSA ht₂⟩ := Subtype.ext hv₂_eq; subst hv
      exact ((SimpleGraph.ConnectedComponent.mem_supp_iff K₂ _).mp hv₂).symm
    have hK₁₂ : K₁ = K₂ := hK₁.trans (hcomp_eq.trans hK₂.symm); subst hK₁₂
    exact toLex.injective (le_antisymm (hmin₁ t₂ ht₂M) (hmin₂ t₁ ht₁M))

/-! #### Specialization to $R$-core representatives (`eq:representative-model`) -/

private noncomputable def coreMark (d : ℕ) (q : ℝ≥0∞) (R : ℝ) (S : Set (Fin d → ℤ)) :
    Set (Fin d → ℤ) :=
  {h | h ∈ S ∧ (fun n ↦ h + n) '' window d q R ⊆ S}

private lemma coreMark_subset (d : ℕ) (q : ℝ≥0∞) (R : ℝ) (S : Set (Fin d → ℤ)) :
    coreMark d q R S ⊆ S := fun _ hx ↦ hx.1

private lemma coreMark_image_add (d : ℕ) (q : ℝ≥0∞) (R : ℝ) (t : Fin d → ℤ)
    (S : Set (Fin d → ℤ)) :
    coreMark d q R ((fun y ↦ t + y) '' S) = (fun y ↦ t + y) '' coreMark d q R S := by
  ext z; constructor
  · rintro ⟨⟨x, hxS, rfl⟩, hsub⟩
    refine ⟨x, ⟨hxS, ?_⟩, rfl⟩
    rintro _ ⟨n, hn, rfl⟩
    obtain ⟨u, huS, hu_eq⟩ := hsub ⟨n, hn, rfl⟩
    have hux : u = x + n := add_left_cancel (hu_eq.trans (add_assoc t x n))
    dsimp only; rwa [← hux]
  · rintro ⟨x, ⟨hxS, hsub⟩, rfl⟩
    refine ⟨⟨x, hxS, rfl⟩, ?_⟩
    rintro _ ⟨n, hn, rfl⟩
    exact ⟨x + n, hsub ⟨n, hn, rfl⟩, (add_assoc t x n).symm⟩

private lemma repSetFor_eq_compMarkedRep (d : ℕ) (q : ℝ≥0∞) (R : ℝ) (W : Set (Fin d → ℤ)) :
    repSetFor d q R W = compMarkedRep W (coreMark d q R) := by
  ext x; exact mem_repSetFor_iff

private noncomputable def repSetLe (d r : ℕ) (q : ℝ≥0∞) (R : ℝ) (L : ℕ) : Set (Fin d → ℤ) :=
  compMarkedRepLe L (nonRFreeSet d r) (coreMark d q R)

private noncomputable def randomRepSetLe (d r : ℕ) (q : ℝ≥0∞) (R : ℝ) (L : ℕ)
    (ω : ModelSpace d r) : Set (Fin d → ℤ) :=
  compMarkedRepLe L (randomNonRFree d r ω) (coreMark d q R)

private lemma measurableSet_zero_mem_randomRepSetLe (d r : ℕ) (q : ℝ≥0∞) (R : ℝ) (L : ℕ) :
    MeasurableSet {ω : ModelSpace d r | (0 : Fin d → ℤ) ∈ randomRepSetLe d r q R L ω} :=
  measurableSet_of_local_on_finset (B := windowFinset d 1 ((L + 1 : ℕ) : ℝ))
    (P := fun W ↦ (0 : Fin d → ℤ) ∈ compMarkedRepLe L W (coreMark d q R))
    fun _ _ h ↦ zero_mem_compMarkedRepLe_iff_of_eq_on (coreMark_subset d q R) h

/-- Local representative density formula (`eq:local-representative-density`, L999–1001):
$\mathrm{dens}(\mathcal{S}^{(\le L)}) = \mathbb{P}(0 \in \mathcal{S}^{(\le L)}_\omega)$. -/
private lemma hasLatDensity_repSetLe {d r : ℕ} (hdr : 1 < d * r) (q : ℝ≥0∞) (R : ℝ) (L : ℕ) :
    HasLatDensity d (repSetLe d r q R L)
      ((modelProb d r).real {ω | (0 : Fin d → ℤ) ∈ randomRepSetLe d r q R L ω}) := by
  have hset : repSetLe d r q R L =
      {t : Fin d → ℤ | (0 : Fin d → ℤ) ∈
        compMarkedRepLe L ((fun z ↦ t + z) ⁻¹' nonRFreeSet d r) (coreMark d q R)} := by
    ext t
    change t ∈ compMarkedRepLe L (nonRFreeSet d r) (coreMark d q R) ↔
      (0 : Fin d → ℤ) ∈ compMarkedRepLe L ((fun z ↦ t + z) ⁻¹' nonRFreeSet d r) (coreMark d q R)
    rw [compMarkedRepLe_preimage_add _ (coreMark_subset d q R) (coreMark_image_add d q R),
      Set.mem_preimage, add_zero]
  rw [hset]
  exact hasLatDensity_of_local_on_finset hdr (B := windowFinset d 1 ((L + 1 : ℕ) : ℝ))
    (P := fun W ↦ (0 : Fin d → ℤ) ∈ compMarkedRepLe L W (coreMark d q R))
    fun _ _ h ↦ zero_mem_compMarkedRepLe_iff_of_eq_on (coreMark_subset d q R) h

/-- Measurability of $\{ \omega \in \Omega_{d,r} : 0 \in \mathcal{S}_{d,r,q}(R; \omega) \}$. -/
theorem measurableSet_zero_mem_randomRepSet (d r : ℕ) (q : ℝ≥0∞) (R : ℝ) :
    MeasurableSet {ω : ModelSpace d r | (0 : Fin d → ℤ) ∈ randomRepSet d r q R ω} := by
  have heq : {ω : ModelSpace d r | (0 : Fin d → ℤ) ∈ randomRepSet d r q R ω} =
      ⋃ L : ℕ, {ω | (0 : Fin d → ℤ) ∈ randomRepSetLe d r q R L ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, randomRepSetLe, randomRepSet_def,
      repSetFor_eq_compMarkedRep, ← iUnion_compMarkedRepLe _ (coreMark d q R)]
  rw [heq]
  exact MeasurableSet.iUnion (measurableSet_zero_mem_randomRepSetLe d r q R)

/-- Existence and covering-model formula for the representative density (`eq:representative-model`):
$\mathrm{dens}(\mathcal{S}_{d,r,q}(R)) = \mathbb{P}(0 \in \mathcal{S}_{d,r,q}(R; \omega))$
whenever $dr > 1$. -/
theorem hasLatDensity_repSet {d r : ℕ} (hdr : 1 < d * r) {q : ℝ≥0∞} {R : ℝ} :
    HasLatDensity d (repSet d r q R)
      ((modelProb d r).real {ω | (0 : Fin d → ℤ) ∈ randomRepSet d r q R ω}) := by
  have hrep_eq : repSet d r q R = compMarkedRep (nonRFreeSet d r) (coreMark d q R) := by
    rw [← repSetFor_nonRFreeSet, repSetFor_eq_compMarkedRep]
  refine (hasLatDensity_of_truncation
    (S_le := repSetLe d r q R)
    (E_le := fun L ↦ {ω | (0 : Fin d → ℤ) ∈ randomRepSetLe d r q R L ω})
    (fun L ↦ hrep_eq ▸ compMarkedRepLe_subset (nonRFreeSet d r) (coreMark d q R))
    (measurableSet_zero_mem_randomRepSetLe d r q R)
    (fun _ _ hL ω hω ↦ compMarkedRepLe_mono _ (coreMark d q R) hL hω)
    (by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, randomRepSetLe, randomRepSet_def,
        repSetFor_eq_compMarkedRep, ← iUnion_compMarkedRepLe _ (coreMark d q R)])
    (hasLatDensity_repSetLe hdr q R)
    (fun L X ↦ hrep_eq ▸ packet_compMarkedRep_sdiff (nonRFreeSet d r)
      (coreMark_subset d q R) L X)).2

/-- Representative density identity
$\lambda_{d,r,q}(R) = \mathbb{P}(0 \in \mathcal{S}_{d,r,q}(R; \omega))$
(`eq:representative-model`). -/
theorem repDensity_eq_modelProb {d r : ℕ} (hdr : 1 < d * r) {q : ℝ≥0∞} {R : ℝ} :
    repDensity d r q R =
      (modelProb d r).real {ω | (0 : Fin d → ℤ) ∈ randomRepSet d r q R ω} := by
  rw [repDensity_def]; exact (hasLatDensity_repSet hdr).latDensity_eq

/-! #### Specialization to $R$-deep representatives (`eq:deep-model`) and density hierarchy -/

private lemma deepRepSetFor_eq_compMarkedRep (d : ℕ) (q : ℝ≥0∞) (R : ℝ) (W : Set (Fin d → ℤ)) :
    deepRepSetFor d q R W = compMarkedRep (deepSetFor d q R W) id := by
  ext x; exact mem_deepRepSetFor_iff

private noncomputable def deepRepSetLe (d r : ℕ) (q : ℝ≥0∞) (R : ℝ) (L : ℕ) :
    Set (Fin d → ℤ) :=
  compMarkedRepLe L (deepSet d r q R) id

private noncomputable def randomDeepRepSetLe (d r : ℕ) (q : ℝ≥0∞) (R : ℝ) (L : ℕ)
    (ω : ModelSpace d r) : Set (Fin d → ℤ) :=
  compMarkedRepLe L (deepSetFor d q R (randomNonRFree d r ω)) id

private lemma zero_mem_deepRepLe_iff_of_eq_on {d : ℕ} {q : ℝ≥0∞} {R : ℝ} {L : ℕ}
    {W₁ W₂ : Set (Fin d → ℤ)}
    (heq : ∀ z ∈ windowFinset d 1 ((L + 1 + d * ⌊R⌋₊ : ℕ) : ℝ), z ∈ W₁ ↔ z ∈ W₂) :
    (0 : Fin d → ℤ) ∈ compMarkedRepLe L (deepSetFor d q R W₁) id ↔
      (0 : Fin d → ℤ) ∈ compMarkedRepLe L (deepSetFor d q R W₂) id := by
  refine zero_mem_compMarkedRepLe_iff_of_eq_on (fun _ ↦ Set.Subset.rfl) fun z hz ↦ ?_
  rw [mem_deepSetFor_iff_forall, mem_deepSetFor_iff_forall]
  refine forall_congr' fun n ↦ imp_congr_right fun hn ↦ heq (z + n) ?_
  have hz_norm : l1NatNorm z ≤ L + 1 := by
    rw [mem_windowFinset_iff le_rfl, lqNorm_one] at hz
    have hcast : (l1NatNorm z : ℝ) = ∑ i : Fin d, |(z i : ℝ)| := by
      rw [l1NatNorm, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast hcast.trans_le hz
  have hsum : l1NatNorm (z + n) ≤ L + 1 + d * ⌊R⌋₊ :=
    (Finset.sum_le_sum fun i _ ↦ Int.natAbs_add_le _ _).trans
      (Finset.sum_add_distrib.trans_le (Nat.add_le_add hz_norm (l1NatNorm_window_le hn)))
  exact mem_windowFinset_one_of_l1NatNorm_le hsum

private lemma measurableSet_zero_mem_randomDeepRepSetLe (d r : ℕ) (q : ℝ≥0∞) (R : ℝ) (L : ℕ) :
    MeasurableSet {ω : ModelSpace d r | (0 : Fin d → ℤ) ∈ randomDeepRepSetLe d r q R L ω} :=
  measurableSet_of_local_on_finset (B := windowFinset d 1 ((L + 1 + d * ⌊R⌋₊ : ℕ) : ℝ))
    (P := fun W ↦ (0 : Fin d → ℤ) ∈ compMarkedRepLe L (deepSetFor d q R W) id)
    fun _ _ h ↦ zero_mem_deepRepLe_iff_of_eq_on h

private lemma hasLatDensity_deepRepSetLe {d r : ℕ} (hdr : 1 < d * r) (q : ℝ≥0∞) (R : ℝ) (L : ℕ) :
    HasLatDensity d (deepRepSetLe d r q R L)
      ((modelProb d r).real {ω | (0 : Fin d → ℤ) ∈ randomDeepRepSetLe d r q R L ω}) := by
  have hset : deepRepSetLe d r q R L =
      {t : Fin d → ℤ | (0 : Fin d → ℤ) ∈
        compMarkedRepLe L (deepSetFor d q R ((fun z ↦ t + z) ⁻¹' nonRFreeSet d r)) id} := by
    ext t
    change t ∈ compMarkedRepLe L (deepSet d r q R) id ↔
      (0 : Fin d → ℤ) ∈ compMarkedRepLe L
        (deepSetFor d q R ((fun z ↦ t + z) ⁻¹' nonRFreeSet d r)) id
    rw [deepSetFor_preimage_add, deepSetFor_nonRFreeSet,
      compMarkedRepLe_preimage_add (mark := id) _ (fun _ ↦ Set.Subset.rfl) (fun _ _ ↦ rfl),
      Set.mem_preimage, add_zero]
  rw [hset]
  exact hasLatDensity_of_local_on_finset hdr (B := windowFinset d 1 ((L + 1 + d * ⌊R⌋₊ : ℕ) : ℝ))
    (P := fun W ↦ (0 : Fin d → ℤ) ∈ compMarkedRepLe L (deepSetFor d q R W) id)
    fun _ _ h ↦ zero_mem_deepRepLe_iff_of_eq_on h

/-- Measurability of
$\{ \omega \in \Omega_{d,r} : 0 \in \mathcal{S}^{\mathrm{deep}}_{d,r,q}(R; \omega) \}$. -/
theorem measurableSet_zero_mem_randomDeepRepSet (d r : ℕ) (q : ℝ≥0∞) (R : ℝ) :
    MeasurableSet {ω : ModelSpace d r | (0 : Fin d → ℤ) ∈ randomDeepRepSet d r q R ω} := by
  have heq : {ω : ModelSpace d r | (0 : Fin d → ℤ) ∈ randomDeepRepSet d r q R ω} =
      ⋃ L : ℕ, {ω | (0 : Fin d → ℤ) ∈ randomDeepRepSetLe d r q R L ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, randomDeepRepSetLe, randomDeepRepSet_def,
      deepRepSetFor_eq_compMarkedRep, ← iUnion_compMarkedRepLe _ id]
  rw [heq]
  exact MeasurableSet.iUnion (measurableSet_zero_mem_randomDeepRepSetLe d r q R)

/-- Existence and covering-model formula for the deep-representative density (`eq:deep-model`):
$\mathrm{dens}(\mathcal{S}^{\mathrm{deep}}_{d,r,q}(R)) =
\mathbb{P}(0 \in \mathcal{S}^{\mathrm{deep}}_{d,r,q}(R; \omega))$ whenever $dr > 1$. -/
theorem hasLatDensity_deepRepSet {d r : ℕ} (hdr : 1 < d * r) {q : ℝ≥0∞} {R : ℝ} :
    HasLatDensity d (deepRepSet d r q R)
      ((modelProb d r).real {ω | (0 : Fin d → ℤ) ∈ randomDeepRepSet d r q R ω}) := by
  have hdeep_eq : deepRepSet d r q R = compMarkedRep (deepSet d r q R) id := by
    rw [← deepRepSetFor_nonRFreeSet, deepRepSetFor_eq_compMarkedRep, deepSetFor_nonRFreeSet]
  refine (hasLatDensity_of_truncation
    (S_le := deepRepSetLe d r q R)
    (E_le := fun L ↦ {ω | (0 : Fin d → ℤ) ∈ randomDeepRepSetLe d r q R L ω})
    (fun L ↦ hdeep_eq ▸ compMarkedRepLe_subset (deepSet d r q R) id)
    (measurableSet_zero_mem_randomDeepRepSetLe d r q R)
    (fun _ _ hL ω hω ↦ compMarkedRepLe_mono _ id hL hω)
    (by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, randomDeepRepSetLe, randomDeepRepSet_def,
        deepRepSetFor_eq_compMarkedRep, ← iUnion_compMarkedRepLe _ id])
    (hasLatDensity_deepRepSetLe hdr q R)
    (fun L X ↦ hdeep_eq ▸ packet_compMarkedRep_sdiff (deepSet d r q R)
      (fun _ ↦ Set.Subset.rfl) L X)).2

/-- Deep-representative density identity
$\kappa_{d,r,q}(R) = \mathbb{P}(0 \in \mathcal{S}^{\mathrm{deep}}_{d,r,q}(R; \omega))$
(`eq:deep-model`). -/
theorem deepRepDensity_eq_modelProb {d r : ℕ} (hdr : 1 < d * r) {q : ℝ≥0∞} {R : ℝ} :
    deepRepDensity d r q R =
      (modelProb d r).real {ω | (0 : Fin d → ℤ) ∈ randomDeepRepSet d r q R ω} := by
  rw [deepRepDensity_def]; exact (hasLatDensity_deepRepSet hdr).latDensity_eq

/-- Nonnegativity of the representative density $\lambda_{d,r,q}(R)$ for $dr > 1$. -/
theorem repDensity_nonneg {d r : ℕ} (hdr : 1 < d * r) {q : ℝ≥0∞} {R : ℝ} :
    0 ≤ repDensity d r q R := by rw [repDensity_eq_modelProb hdr]; exact measureReal_nonneg

/-- Nonnegativity of the deep-representative density $\kappa_{d,r,q}(R)$ for $dr > 1$. -/
theorem deepRepDensity_nonneg {d r : ℕ} (hdr : 1 < d * r) {q : ℝ≥0∞} {R : ℝ} :
    0 ≤ deepRepDensity d r q R := by rw [deepRepDensity_eq_modelProb hdr]; exact measureReal_nonneg

/-- Nonnegativity of the deep-point density $\eta_{d,r,q}(R)$ for $dr > 1$. -/
theorem deepDensity_nonneg {d r : ℕ} (hdr : 1 < d * r) {q : ℝ≥0∞} {R : ℝ} :
    0 ≤ deepDensity d r q R := by rw [deepDensity_eq_modelProb hdr]; exact measureReal_nonneg

/-- Unconditional inequality $\lambda_{d,r,q}(R) \le \kappa_{d,r,q}(R)$ (`eq:density-hierarchy`)
for $dr > 1$, $1 \le q \le \infty$, and $R \ge 0$. -/
theorem repDensity_le_deepRepDensity_of_lt {d r : ℕ} (hdr : 1 < d * r) {q : ℝ≥0∞} (hq : 1 ≤ q)
    {R : ℝ} (hR : 0 ≤ R) :
    repDensity d r q R ≤ deepRepDensity d r q R :=
  repDensity_le_deepRepDensity hq hR ⟨_, hasLatDensity_repSet hdr⟩
    ⟨_, hasLatDensity_deepRepSet hdr⟩

/-- Unconditional inequality $\kappa_{d,r,q}(R) \le \eta_{d,r,q}(R)$ (`eq:density-hierarchy`)
for $dr > 1$. -/
theorem deepRepDensity_le_deepDensity_of_lt {d r : ℕ} (hdr : 1 < d * r) {q : ℝ≥0∞} {R : ℝ} :
    deepRepDensity d r q R ≤ deepDensity d r q R :=
  deepRepDensity_le_deepDensity ⟨_, hasLatDensity_deepRepSet hdr⟩ ⟨_, hasLatDensity_deepSet hdr⟩

/-- Upper bound $\eta_{d,r,q}(R) \le 1$ for $dr > 1$. -/
theorem deepDensity_le_one {d r : ℕ} (hdr : 1 < d * r) {q : ℝ≥0∞} {R : ℝ} :
    deepDensity d r q R ≤ 1 := by
  rw [deepDensity_def]
  exact (hasLatDensity_deepSet hdr).latDensity_eq ▸ (hasLatDensity_deepSet hdr).le_one

/-- Upper bound $\kappa_{d,r,q}(R) \le 1$ for $dr > 1$. -/
theorem deepRepDensity_le_one {d r : ℕ} (hdr : 1 < d * r) {q : ℝ≥0∞} {R : ℝ} :
    deepRepDensity d r q R ≤ 1 :=
  (deepRepDensity_le_deepDensity_of_lt hdr).trans (deepDensity_le_one hdr)

/-- Upper bound $\lambda_{d,r,q}(R) \le 1$ for $dr > 1$. -/
theorem repDensity_le_one {d r : ℕ} (hdr : 1 < d * r) {q : ℝ≥0∞} {R : ℝ} :
    repDensity d r q R ≤ 1 := by
  rw [repDensity_def]
  exact (hasLatDensity_repSet hdr).latDensity_eq ▸ (hasLatDensity_repSet hdr).le_one

/-- Strict positivity $0 < \eta_{d,r,q}(R)$ of the $R$-deep point density for $dr > 1$ (obtained
by assigning distinct primes to all points of $P_{d,q}(R)$). -/
theorem deepDensity_pos {d r : ℕ} (hdr : 1 < d * r) {q : ℝ≥0∞} {R : ℝ} :
    0 < deepDensity d r q R := by
  classical
  rw [deepDensity_eq_modelProb hdr]
  let B := windowFinset d q R
  obtain ⟨P, hPcard⟩ := Infinite.exists_subset_card_eq Nat.Primes B.card
  let e : P ≃ B := Finset.equivOfCardEq hPcard
  let cylSet (p : Nat.Primes) : Set (PrimeCoord d r p) :=
    if hp : p ∈ P then {fun i : Fin d ↦ ((e ⟨p, hp⟩).1 i : ZMod ((p : ℕ) ^ r))} else Set.univ
  have hmeas_cyl : ∀ p ∈ P, MeasurableSet (cylSet p) := fun p hp ↦ by
    simp only [cylSet, hp, ↓reduceDIte]
    rw [show ({fun i : Fin d ↦ ((e ⟨p, hp⟩).1 i : ZMod ((p : ℕ) ^ r))} :
        Set (PrimeCoord d r p)) =
        ⋂ i : Fin d, (fun u : PrimeCoord d r p ↦ u i) ⁻¹'
          {((e ⟨p, hp⟩).1 i : ZMod ((p : ℕ) ^ r))} from by ext u; simp [funext_iff]]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.of_discrete.preimage (measurable_pi_apply i)
  have hcyl_sub : Set.pi (P : Set Nat.Primes) cylSet ⊆
      {ω : ModelSpace d r | window d q R ⊆ randomNonRFree d r ω} := by
    intro ω hω b hb
    rw [window_def, Finset.mem_coe] at hb
    let p_sub := e.symm ⟨b, hb⟩
    have heb : e ⟨p_sub.1, p_sub.2⟩ = ⟨b, hb⟩ := e.apply_symm_apply ⟨b, hb⟩
    refine ⟨p_sub.1, fun i ↦ ?_⟩
    have hωp := hω p_sub.1 p_sub.2
    simp only [cylSet, p_sub.2, ↓reduceDIte, Set.mem_singleton_iff] at hωp
    have hi := congrFun hωp i
    rw [heb] at hi
    exact hi.symm
  have hprob_cyl : modelProb d r (Set.pi (P : Set Nat.Primes) cylSet) =
      ∏ p ∈ P, (((p : ℕ) : ℝ≥0∞) ^ (d * r))⁻¹ := by
    rw [modelProb_def, Measure.infinitePi_pi (primeUnif d r) hmeas_cyl]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    simp only [cylSet, hp, ↓reduceDIte, primeUnif_singleton]
  have hpos_enn : 0 < modelProb d r (Set.pi (P : Set Nat.Primes) cylSet) := by
    rw [hprob_cyl, pos_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦
      ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
  have hle_enn : modelProb d r (Set.pi (P : Set Nat.Primes) cylSet) ≤
      modelProb d r {ω | window d q R ⊆ randomNonRFree d r ω} := measure_mono hcyl_sub
  rw [measureReal_def]
  exact ENNReal.toReal_pos (hpos_enn.trans_le hle_enn).ne' (measure_ne_top _ _)

end TruncationAndRepresentatives

end Papers.arxiv_2609_25457
