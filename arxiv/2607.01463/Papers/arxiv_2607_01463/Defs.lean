module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aristides V. Doumas, S. Spektor, "Two
   Multi--Draw Coupon Collector models with different retention rules", arXiv:2607.01463,
   https://arxiv.org/abs/2607.01463. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProductMeasure
public import PaperLib.Combinatorics.Analytic.NorlundRice
public import PaperLib.NumberTheory.Harmonic.BernoulliAsymptotics

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Shared Definitions for Multi-Draw Coupon Collector Models

Foundational probability spaces, hitting times, retention rules, Nørlund–Rice generating functions,
asymptotic coefficient sequences, and the constant $C_d$ for the two $d$-draw coupon collector
models studied by Doumas and Spektor (*Two Multi--Draw Coupon Collector models with different
retention rules*, `arXiv:2607.01463`).

## Main declarations

- **Sampling space**: `Papers.«arxiv-2607.01463».drawFinset`,
  `Papers.«arxiv-2607.01463».uniformDrawMeasure`,
  `Papers.«arxiv-2607.01463».drawProcessMeasure`.
- **Problem I (keep all newly observed coupons)**: `Papers.«arxiv-2607.01463».collectedSet`,
  `Papers.«arxiv-2607.01463».keepAllTimeENat`,
  `Papers.«arxiv-2607.01463».keepAllTime`.
- **Problem II (keep the least-collected coupon)**:
  `Papers.«arxiv-2607.01463».IsLeastCollectedPicker`,
  `Papers.«arxiv-2607.01463».minLeastCollectedPicker`,
  `Papers.«arxiv-2607.01463».maxLeastCollectedPicker`,
  `Papers.«arxiv-2607.01463».leastCollectedStep`,
  `Papers.«arxiv-2607.01463».leastCollectedCounts`,
  `Papers.«arxiv-2607.01463».leastCollectedSet`,
  `Papers.«arxiv-2607.01463».leastCollectedTimeENat`,
  `Papers.«arxiv-2607.01463».leastCollectedTime`.
- **Analytic & asymptotic quantities**: `Papers.«arxiv-2607.01463».keepAllQ`,
  `Papers.«arxiv-2607.01463».keepAllPhi`,
  `Papers.«arxiv-2607.01463».keepAllIntegrand`,
  `Papers.«arxiv-2607.01463».keepAllHarmSumA`,
  `Papers.«arxiv-2607.01463».keepAllHarmSumB`,
  `Papers.«arxiv-2607.01463».phaseSuccessProb`,
  `Papers.«arxiv-2607.01463».cdIntegrand`,
  `Papers.«arxiv-2607.01463».cdConst`,
  `Papers.«arxiv-2607.01463».ddConst`,
  `Papers.«arxiv-2607.01463».powerSum`,
  `Papers.«arxiv-2607.01463».sigmaRatio`,
  `Papers.«arxiv-2607.01463».invHarmCoeff`,
  `Papers.«arxiv-2607.01463».sqInvHarmCoeff`,
  `Papers.«arxiv-2607.01463».pairHarmCoeff`,
  `Papers.«arxiv-2607.01463».fullILambda`,
  `Papers.«arxiv-2607.01463».fullINu`.

## Source correspondence

- `d_CCP_03.tex`:
  - Section 2 (`\label{00}`, `\label{3}`, `\label{KN}`, `\label{GN}`, `\label{5}`, `\label{6}`,
    `\label{33}`–`\label{38}`): Problem I hitting time $T_{N,d}$, $Q_N(s)$, $\phi_N(s)$,
    $G_N(s)$, $A_N$, $B_N$, and expansion coefficients $S_m(d)$, $\sigma_m(d)$, $c_n(d)$, $e_n(d)$,
    $U_m(d)$, $\lambda_m(d)$, $\nu_m(d)$.
  - Section 3 (`\label{pj}`, `\label{0100}`, `\label{101}`): Problem II hitting time $T_{N,1}$,
    phase success probabilities $p_{j,N}$, $C_d$, and $D_d$.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Nat

namespace Papers.arxiv_2607_01463

/-! ### 1. Sampling Space and Uniform Multi-Draw Process -/

/-- The finite set of all $d$-element subsets of coupon types `Fin N`. -/
def drawFinset (N d : ℕ) : Finset (Finset (Fin N)) :=
  (Finset.univ : Finset (Fin N)).powersetCard d

/-- Definitional unfolding of `drawFinset`. -/
theorem drawFinset_def (N d : ℕ) :
    drawFinset N d = (Finset.univ : Finset (Fin N)).powersetCard d :=
  rfl

/-- Membership characterization for `drawFinset N d`. -/
@[simp, grind =]
theorem mem_drawFinset_iff (N d : ℕ) (S : Finset (Fin N)) :
    S ∈ drawFinset N d ↔ S.card = d := by
  simp [drawFinset_def]

/-- Cardinality of `drawFinset N d` is $\binom{N}{d}$. -/
@[simp]
theorem card_drawFinset (N d : ℕ) : (drawFinset N d).card = N.choose d := by
  simp [drawFinset_def]

/-- `drawFinset N d` is nonempty if and only if $d \le N$. -/
@[simp]
theorem drawFinset_nonempty_iff (N d : ℕ) : (drawFinset N d).Nonempty ↔ d ≤ N := by
  simp [drawFinset_def, Finset.powersetCard_nonempty]

/-- Uniform probability measure on `d`-element draws from `Fin N` coupons. -/
def uniformDrawMeasure (N d : ℕ) : Measure (Finset (Fin N)) :=
  Measure.uniformOfFinset (drawFinset N d)

/-- Definitional unfolding of `uniformDrawMeasure`. -/
theorem uniformDrawMeasure_def (N d : ℕ) :
    uniformDrawMeasure N d = Measure.uniformOfFinset (drawFinset N d) :=
  rfl

/-- When $d \le N$, `uniformDrawMeasure N d` is a probability measure. -/
theorem isProbabilityMeasure_uniformDrawMeasure {N d : ℕ} (hdN : d ≤ N) :
    IsProbabilityMeasure (uniformDrawMeasure N d) := by
  have hpos : 0 < N.choose d := Nat.choose_pos hdN
  refine ⟨?_⟩
  rw [uniformDrawMeasure_def, Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true, card_drawFinset]
  exact ENNReal.div_self (Nat.cast_ne_zero.mpr hpos.ne') (ENNReal.natCast_ne_top _)

/-- Probability measure of a singleton draw `S` under `uniformDrawMeasure N d`. -/
@[simp]
theorem uniformDrawMeasure_apply_singleton (N d : ℕ) (S : Finset (Fin N)) :
    uniformDrawMeasure N d {S} = if S.card = d then ((N.choose d : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  rw [uniformDrawMeasure_def, Measure.uniformOfFinset_apply_singleton]
  simp

/-- The infinite IID process measure of uniform `d`-element draws from `Fin N`. -/
def drawProcessMeasure (N d : ℕ) : Measure (ℕ → Finset (Fin N)) :=
  Measure.infinitePi (fun _ : ℕ ↦ uniformDrawMeasure N d)

/-- Definitional unfolding of `drawProcessMeasure`. -/
theorem drawProcessMeasure_def (N d : ℕ) :
    drawProcessMeasure N d = Measure.infinitePi (fun _ : ℕ ↦ uniformDrawMeasure N d) :=
  rfl

/-- When $d \le N$, `drawProcessMeasure N d` is a probability measure. -/
theorem isProbabilityMeasure_drawProcessMeasure {N d : ℕ} (hdN : d ≤ N) :
    IsProbabilityMeasure (drawProcessMeasure N d) := by
  let _ : ∀ _ : ℕ, IsProbabilityMeasure (uniformDrawMeasure N d) :=
    fun _ ↦ isProbabilityMeasure_uniformDrawMeasure hdN
  rw [drawProcessMeasure_def]
  infer_instance

/-! ### 2. Problem I: Keep-All-Observed-Coupons Hitting Time -/

/-- Set of distinct coupon types observed during the first `k` draws along trajectory `ω`. -/
def collectedSet {N : ℕ} (ω : ℕ → Finset (Fin N)) (k : ℕ) : Finset (Fin N) :=
  (Finset.range k).biUnion ω

/-- Definitional unfolding of `collectedSet`. -/
theorem collectedSet_def {N : ℕ} (ω : ℕ → Finset (Fin N)) (k : ℕ) :
    collectedSet ω k = (Finset.range k).biUnion ω :=
  rfl

/-- At `k = 0`, no coupons have been collected. -/
@[simp, grind =]
theorem collectedSet_zero {N : ℕ} (ω : ℕ → Finset (Fin N)) :
    collectedSet ω 0 = ∅ := by
  simp [collectedSet_def]

/-- Inductive step of `collectedSet`. -/
@[simp]
theorem collectedSet_succ {N : ℕ} (ω : ℕ → Finset (Fin N)) (k : ℕ) :
    collectedSet ω (k + 1) = collectedSet ω k ∪ ω k := by
  rw [collectedSet_def, collectedSet_def, Finset.range_add_one, Finset.biUnion_insert,
    Finset.union_comm]

/-- Monotonicity of `collectedSet ω k` in `k`. -/
theorem collectedSet_mono {N : ℕ} (ω : ℕ → Finset (Fin N)) : Monotone (collectedSet ω) := by
  intro a b hab
  exact Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono hab)

/-- Membership in `collectedSet ω k`. -/
@[simp]
theorem mem_collectedSet_iff {N : ℕ} (ω : ℕ → Finset (Fin N)) (k : ℕ) (x : Fin N) :
    x ∈ collectedSet ω k ↔ ∃ t < k, x ∈ ω t := by
  simp [collectedSet_def]

/-- `ℕ∞`-valued waiting time until all `N` coupon types are collected under the keep-all rule.
Returns `⊤` on trajectories that never collect all types. -/
def keepAllTimeENat (N : ℕ) (ω : ℕ → Finset (Fin N)) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ m : ℕ, k = (m : ℕ∞) ∧ collectedSet ω m = Finset.univ}

/-- Definitional unfolding of `keepAllTimeENat`. -/
theorem keepAllTimeENat_def (N : ℕ) (ω : ℕ → Finset (Fin N)) :
    keepAllTimeENat N ω =
      sInf {k : ℕ∞ | ∃ m : ℕ, k = (m : ℕ∞) ∧ collectedSet ω m = Finset.univ} :=
  rfl

/-- `ℕ`-valued waiting time `T_{N,d}` until all `N` coupon types are collected under the keep-all
rule (totalized via `.toNat` at `⊤`, guarded by a.s. finiteness for $1 \le d \le N$). -/
def keepAllTime (N : ℕ) (ω : ℕ → Finset (Fin N)) : ℕ :=
  (keepAllTimeENat N ω).toNat

/-- Definitional unfolding of `keepAllTime`. -/
theorem keepAllTime_def (N : ℕ) (ω : ℕ → Finset (Fin N)) :
    keepAllTime N ω = (keepAllTimeENat N ω).toNat :=
  rfl

/-- Pointwise equivalence `(k : ℕ∞) ≤ keepAllTimeENat N ω ↔ ∀ m < k, collectedSet ω m ≠ univ`. -/
theorem natCast_le_keepAllTimeENat_iff (N : ℕ) (ω : ℕ → Finset (Fin N)) (k : ℕ) :
    (k : ℕ∞) ≤ keepAllTimeENat N ω ↔ ∀ m < k, collectedSet ω m ≠ Finset.univ := by
  rw [keepAllTimeENat_def, le_sInf_iff]
  constructor
  · intro h m hm hcol
    have hle := h (m : ℕ∞) ⟨m, rfl, hcol⟩
    have hkm : k ≤ m := Nat.cast_le.mp hle
    omega
  · rintro h _ ⟨m, rfl, hcol⟩
    exact Nat.cast_le.mpr (not_lt.mp fun hlt ↦ h m hlt hcol)

/-- Pointwise equivalence for `k ≥ 1`:
`(k : ℕ∞) ≤ keepAllTimeENat N ω ↔ collectedSet ω (k - 1) ≠ Finset.univ`. -/
theorem succ_le_keepAllTimeENat_iff (N : ℕ) (ω : ℕ → Finset (Fin N)) {k : ℕ} (hk : 1 ≤ k) :
    (k : ℕ∞) ≤ keepAllTimeENat N ω ↔ collectedSet ω (k - 1) ≠ Finset.univ := by
  rw [natCast_le_keepAllTimeENat_iff]
  constructor
  · intro h
    exact h (k - 1) (by omega)
  · intro h m hm hcol
    apply h
    rw [Finset.eq_univ_iff_forall]
    intro x
    exact collectedSet_mono ω (by omega : m ≤ k - 1) (hcol ▸ Finset.mem_univ x)

/-- Upper characterization `keepAllTimeENat N ω ≤ k ↔ collectedSet ω k = Finset.univ`. -/
theorem keepAllTimeENat_le_natCast_iff (N : ℕ) (ω : ℕ → Finset (Fin N)) (k : ℕ) :
    keepAllTimeENat N ω ≤ (k : ℕ∞) ↔ collectedSet ω k = Finset.univ := by
  constructor
  · intro h
    by_contra hne
    have hlt : ∀ m < k + 1, collectedSet ω m ≠ Finset.univ := fun m hm hm_eq ↦ by
      apply hne
      rw [Finset.eq_univ_iff_forall]
      intro x
      exact collectedSet_mono ω (by omega : m ≤ k) (hm_eq ▸ Finset.mem_univ x)
    have hk1 := (natCast_le_keepAllTimeENat_iff N ω (k + 1)).mpr hlt
    have : (k + 1 : ℕ) ≤ k := Nat.cast_le.mp (hk1.trans h)
    omega
  · intro h
    exact sInf_le ⟨k, rfl, h⟩

/-- When `keepAllTimeENat N ω ≠ ⊤`, `k ≤ keepAllTime N ω` agrees with `(k : ℕ∞) ≤ keepAllTimeENat`.
-/
theorem le_keepAllTime_iff_of_ne_top {N : ℕ} {ω : ℕ → Finset (Fin N)}
    (hfin : keepAllTimeENat N ω ≠ ⊤) (k : ℕ) :
    k ≤ keepAllTime N ω ↔ (k : ℕ∞) ≤ keepAllTimeENat N ω := by
  rw [keepAllTime_def, ← ENat.natCast_le_natCast, ENat.natCast_toNat hfin]

/-- For `1 ≤ N`, `keepAllTimeENat N ω ≥ 1` everywhere. -/
theorem one_le_keepAllTimeENat_of_pos {N : ℕ} (hN : 1 ≤ N) (ω : ℕ → Finset (Fin N)) :
    (1 : ℕ∞) ≤ keepAllTimeENat N ω := by
  change ((1 : ℕ) : ℕ∞) ≤ keepAllTimeENat N ω
  rw [succ_le_keepAllTimeENat_iff N ω le_rfl, Nat.sub_self, collectedSet_zero]
  intro h
  have := Finset.card_univ (α := Fin N)
  rw [← h, Finset.card_empty, Fintype.card_fin] at this
  omega

/-- Measurability of `ω ↦ collectedSet ω k`. -/
@[fun_prop]
theorem measurable_collectedSet (N k : ℕ) :
    Measurable (fun ω : ℕ → Finset (Fin N) ↦ collectedSet ω k) := by
  refine measurable_to_countable' fun S ↦ ?_
  have heq : (fun ω : ℕ → Finset (Fin N) ↦ collectedSet ω k) ⁻¹' {S} =
      (⋂ t ∈ (Finset.range k : Set ℕ), {ω : ℕ → Finset (Fin N) | ω t ⊆ S}) ∩
        (⋂ x ∈ (S : Set (Fin N)), ⋃ t ∈ (Finset.range k : Set ℕ),
          {ω : ℕ → Finset (Fin N) | x ∈ ω t}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range]
    constructor
    · intro h
      refine ⟨fun t ht x hx ↦ ?_, fun x hx ↦ ?_⟩
      · have hxcol : x ∈ collectedSet ω k := (mem_collectedSet_iff ω k x).mpr ⟨t, ht, hx⟩
        rwa [h] at hxcol
      · rw [← h] at hx
        obtain ⟨t, ht, hxt⟩ := (mem_collectedSet_iff ω k x).mp hx
        exact ⟨t, ht, hxt⟩
    · rintro ⟨hsub, hcov⟩
      ext x
      rw [mem_collectedSet_iff]
      refine ⟨fun ⟨t, ht, hx⟩ ↦ hsub t ht hx, fun hx ↦ ?_⟩
      obtain ⟨t, ht, hxt⟩ := hcov x hx
      exact ⟨t, ht, hxt⟩
  rw [heq]
  refine MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.biInter (Finset.countable_toSet (Finset.range k)) fun t _ ↦ ?_
    exact (MeasurableSet.of_discrete (s := {T : Finset (Fin N) | T ⊆ S})).preimage
      (measurable_pi_apply t)
  · refine MeasurableSet.biInter (Finset.countable_toSet S) fun x _ ↦ ?_
    refine MeasurableSet.biUnion (Finset.countable_toSet (Finset.range k)) fun t _ ↦ ?_
    exact (MeasurableSet.of_discrete (s := {T : Finset (Fin N) | x ∈ T})).preimage
      (measurable_pi_apply t)

/-- Measurability of `keepAllTimeENat N`. -/
@[fun_prop]
theorem measurable_keepAllTimeENat (N : ℕ) : Measurable (keepAllTimeENat N) := by
  refine measurable_to_countable' fun t ↦ ?_
  cases t with
  | top =>
    have heq : keepAllTimeENat N ⁻¹' {⊤} =
        ⋂ m : ℕ, {ω : ℕ → Finset (Fin N) | collectedSet ω m ≠ Finset.univ} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · intro h m hm
        have hle : keepAllTimeENat N ω ≤ (m : ℕ∞) := (keepAllTimeENat_le_natCast_iff N ω m).mpr hm
        rw [h] at hle
        exact ENat.natCast_ne_top m (top_le_iff.mp hle)
      · intro h
        rw [eq_top_iff]
        refine le_sInf ?_
        rintro _ ⟨m, rfl, hm⟩
        exact absurd hm (h m)
    rw [heq]
    exact MeasurableSet.iInter fun m ↦
      ((measurable_collectedSet N m) (MeasurableSet.singleton Finset.univ)).compl
  | coe k =>
    have heq : keepAllTimeENat N ⁻¹' {(k : ℕ∞)} =
        {ω : ℕ → Finset (Fin N) | collectedSet ω k = Finset.univ} ∩
          ⋂ m ∈ Finset.range k, {ω : ℕ → Finset (Fin N) | collectedSet ω m ≠ Finset.univ} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_ofPred_eq, Finset.mem_range]
      constructor
      · intro h
        refine ⟨(keepAllTimeENat_le_natCast_iff N ω k).mp h.le, fun m hm ↦ ?_⟩
        exact (natCast_le_keepAllTimeENat_iff N ω k).mp h.ge m hm
      · rintro ⟨h1, h2⟩
        exact le_antisymm ((keepAllTimeENat_le_natCast_iff N ω k).mpr h1)
          ((natCast_le_keepAllTimeENat_iff N ω k).mpr h2)
    rw [heq]
    refine MeasurableSet.inter ((measurable_collectedSet N k) (MeasurableSet.singleton Finset.univ))
      (MeasurableSet.biInter (Finset.range k).countable_toSet fun m _ ↦
        ((measurable_collectedSet N m) (MeasurableSet.singleton Finset.univ)).compl)

/-- Measurability of `keepAllTime N`. -/
@[fun_prop]
theorem measurable_keepAllTime (N : ℕ) : Measurable (keepAllTime N) :=
  (Measurable.of_discrete (f := ENat.toNat)).comp (measurable_keepAllTimeENat N)

/-! ### 3. Problem II: Least-Collected Retention Rule and Hitting Time -/

/-- Property characterizing a valid least-collected retention rule for `Fin N` coupons:
given the current collection counts `c : Fin N → ℕ` and any nonempty drawn subset `S`,
the rule chooses an element of `S` achieving the minimum count among elements of `S`. -/
class IsLeastCollectedPicker (N : ℕ)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N) : Prop where
  mem : ∀ (c : Fin N → ℕ) (S : Finset (Fin N)) (hS : S.Nonempty), pick c S hS ∈ S
  le_of_mem : ∀ (c : Fin N → ℕ) (S : Finset (Fin N)) (hS : S.Nonempty) {y : Fin N},
    y ∈ S → c (pick c S hS) ≤ c y

/-- Nonemptiness of the set of minimum-count candidates in a nonempty draw `S`. -/
lemma leastCollectedCandidates_nonempty {N : ℕ} (c : Fin N → ℕ) {S : Finset (Fin N)}
    (hS : S.Nonempty) : (S.filter fun x ↦ ∀ y ∈ S, c x ≤ c y).Nonempty := by
  obtain ⟨x, hxS, hx_min⟩ := Finset.exists_min_image S c hS
  exact ⟨x, Finset.mem_filter.mpr ⟨hxS, fun y hy ↦ hx_min y hy⟩⟩

/-- Canonical minimum-index least-collected picker: among all elements of `S` minimizing `c`,
select the one with smallest index in `Fin N`. -/
def minLeastCollectedPicker (N : ℕ) (c : Fin N → ℕ) (S : Finset (Fin N))
    (hS : S.Nonempty) : Fin N :=
  (S.filter fun x ↦ ∀ y ∈ S, c x ≤ c y).min' (leastCollectedCandidates_nonempty c hS)

/-- Canonical maximum-index least-collected picker: among all elements of `S` minimizing `c`,
select the one with largest index in `Fin N`. -/
def maxLeastCollectedPicker (N : ℕ) (c : Fin N → ℕ) (S : Finset (Fin N))
    (hS : S.Nonempty) : Fin N :=
  (S.filter fun x ↦ ∀ y ∈ S, c x ≤ c y).max' (leastCollectedCandidates_nonempty c hS)

/-- Definitional unfolding of `minLeastCollectedPicker`. -/
theorem minLeastCollectedPicker_def (N : ℕ) (c : Fin N → ℕ) (S : Finset (Fin N))
    (hS : S.Nonempty) :
    minLeastCollectedPicker N c S hS =
      (S.filter fun x ↦ ∀ y ∈ S, c x ≤ c y).min' (leastCollectedCandidates_nonempty c hS) :=
  rfl

/-- Definitional unfolding of `maxLeastCollectedPicker`. -/
theorem maxLeastCollectedPicker_def (N : ℕ) (c : Fin N → ℕ) (S : Finset (Fin N))
    (hS : S.Nonempty) :
    maxLeastCollectedPicker N c S hS =
      (S.filter fun x ↦ ∀ y ∈ S, c x ≤ c y).max' (leastCollectedCandidates_nonempty c hS) :=
  rfl

/-- `minLeastCollectedPicker N` satisfies `IsLeastCollectedPicker N`. -/
instance instIsLeastCollectedPickerMin (N : ℕ) :
    IsLeastCollectedPicker N (minLeastCollectedPicker N) where
  mem c S hS := by
    have hmem := Finset.min'_mem _ (leastCollectedCandidates_nonempty c hS)
    exact (Finset.mem_filter.mp hmem).1
  le_of_mem c S hS {y} hy := by
    have hmem := Finset.min'_mem _ (leastCollectedCandidates_nonempty c hS)
    exact (Finset.mem_filter.mp hmem).2 y hy

/-- `maxLeastCollectedPicker N` satisfies `IsLeastCollectedPicker N`. -/
instance instIsLeastCollectedPickerMax (N : ℕ) :
    IsLeastCollectedPicker N (maxLeastCollectedPicker N) where
  mem c S hS := by
    have hmem := Finset.max'_mem _ (leastCollectedCandidates_nonempty c hS)
    exact (Finset.mem_filter.mp hmem).1
  le_of_mem c S hS {y} hy := by
    have hmem := Finset.max'_mem _ (leastCollectedCandidates_nonempty c hS)
    exact (Finset.mem_filter.mp hmem).2 y hy

/-- One-step update of the collected count vector under retention rule `pick`. -/
def leastCollectedStep (N : ℕ)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    (c : Fin N → ℕ) (S : Finset (Fin N)) : Fin N → ℕ :=
  if hS : S.Nonempty then Function.update c (pick c S hS) (c (pick c S hS) + 1) else c

/-- Definitional unfolding of `leastCollectedStep`. -/
theorem leastCollectedStep_def (N : ℕ)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    (c : Fin N → ℕ) (S : Finset (Fin N)) :
    leastCollectedStep N pick c S =
      if hS : S.Nonempty then Function.update c (pick c S hS) (c (pick c S hS) + 1) else c :=
  rfl

/-- Collected coupon counts after `k` steps along trajectory `ω` under retention rule `pick`. -/
def leastCollectedCounts (N : ℕ)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    (ω : ℕ → Finset (Fin N)) : ℕ → Fin N → ℕ
  | 0 => fun _ ↦ 0
  | k + 1 => leastCollectedStep N pick (leastCollectedCounts N pick ω k) (ω k)

/-- Initial count vector is identically `0`. -/
@[simp, grind =]
theorem leastCollectedCounts_zero (N : ℕ)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    (ω : ℕ → Finset (Fin N)) :
    leastCollectedCounts N pick ω 0 = 0 :=
  rfl

/-- Inductive step of `leastCollectedCounts`. -/
@[simp]
theorem leastCollectedCounts_succ (N : ℕ)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    (ω : ℕ → Finset (Fin N)) (k : ℕ) :
    leastCollectedCounts N pick ω (k + 1) =
      leastCollectedStep N pick (leastCollectedCounts N pick ω k) (ω k) :=
  rfl

/-- One-step monotonicity of `leastCollectedStep`. -/
theorem leastCollectedStep_ge (N : ℕ)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    (c : Fin N → ℕ) (S : Finset (Fin N)) (x : Fin N) :
    c x ≤ leastCollectedStep N pick c S x := by
  rw [leastCollectedStep_def]
  split_ifs with hS
  · by_cases hx : x = pick c S hS
    · subst hx; simp
    · simp [hx]
  · exact le_rfl

/-- Monotonicity of `leastCollectedCounts` in step index `k`. -/
theorem leastCollectedCounts_mono (N : ℕ)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    (ω : ℕ → Finset (Fin N)) :
    Monotone (leastCollectedCounts N pick ω) := by
  refine monotone_nat_of_le_succ fun k x ↦ ?_
  exact leastCollectedStep_ge N pick _ (ω k) x

/-- Set of coupon types collected at least once after `k` steps under Problem II rule `pick`. -/
def leastCollectedSet (N : ℕ)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    (ω : ℕ → Finset (Fin N)) (k : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun x ↦ 0 < leastCollectedCounts N pick ω k x

/-- Definitional unfolding of `leastCollectedSet`. -/
theorem leastCollectedSet_def (N : ℕ)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    (ω : ℕ → Finset (Fin N)) (k : ℕ) :
    leastCollectedSet N pick ω k =
      Finset.univ.filter fun x ↦ 0 < leastCollectedCounts N pick ω k x :=
  rfl

/-- At `k = 0`, no coupons are in `leastCollectedSet`. -/
@[simp, grind =]
theorem leastCollectedSet_zero (N : ℕ)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    (ω : ℕ → Finset (Fin N)) :
    leastCollectedSet N pick ω 0 = ∅ := by
  simp [leastCollectedSet_def]

/-- Monotonicity of `leastCollectedSet` in `k`. -/
theorem leastCollectedSet_mono (N : ℕ)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    (ω : ℕ → Finset (Fin N)) :
    Monotone (leastCollectedSet N pick ω) := by
  intro a b hab x hx
  rw [leastCollectedSet_def, Finset.mem_filter] at hx ⊢
  exact ⟨Finset.mem_univ x, lt_of_lt_of_le hx.2 (leastCollectedCounts_mono N pick ω hab x)⟩

/-- If the draw `ω k` is contained in the already-collected set `leastCollectedSet N pick ω k`,
the collected set does not change at step `k + 1`. -/
theorem leastCollectedSet_succ_of_subset {N : ℕ}
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    [hpick : IsLeastCollectedPicker N pick] (ω : ℕ → Finset (Fin N)) (k : ℕ)
    (hsub : ω k ⊆ leastCollectedSet N pick ω k) :
    leastCollectedSet N pick ω (k + 1) = leastCollectedSet N pick ω k := by
  ext x
  simp only [leastCollectedSet_def, Finset.mem_filter, Finset.mem_univ, true_and,
    leastCollectedCounts_succ, leastCollectedStep_def]
  split_ifs with hS
  · set p := pick (leastCollectedCounts N pick ω k) (ω k) hS
    have hp_mem : p ∈ leastCollectedSet N pick ω k := hsub (hpick.mem _ _ hS)
    rw [leastCollectedSet_def, Finset.mem_filter] at hp_mem
    have hp_pos : 0 < leastCollectedCounts N pick ω k p := hp_mem.2
    by_cases hxp : x = p
    · subst hxp
      simp [hp_pos]
    · simp [hxp]
  · simp

/-- If `ω k` is not contained in `leastCollectedSet N pick ω k`, then `pick` selects a new
uncollected coupon type, increasing `leastCollectedSet` by one element. -/
theorem leastCollectedSet_succ_of_not_subset {N : ℕ}
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    [hpick : IsLeastCollectedPicker N pick] (ω : ℕ → Finset (Fin N)) (k : ℕ)
    (hnsub : ¬(ω k ⊆ leastCollectedSet N pick ω k)) :
    ∃ p ∈ ω k, p ∉ leastCollectedSet N pick ω k ∧
      leastCollectedSet N pick ω (k + 1) = insert p (leastCollectedSet N pick ω k) := by
  obtain ⟨y, hy_mem, hy_nmem⟩ := Finset.not_subset.mp hnsub
  have hS : (ω k).Nonempty := ⟨y, hy_mem⟩
  set p := pick (leastCollectedCounts N pick ω k) (ω k) hS
  have hy_zero : leastCollectedCounts N pick ω k y = 0 := by
    by_contra hy_pos
    exact hy_nmem (by
      rw [leastCollectedSet_def, Finset.mem_filter]
      exact ⟨Finset.mem_univ y, Nat.pos_of_ne_zero hy_pos⟩)
  have hp_le : leastCollectedCounts N pick ω k p ≤ leastCollectedCounts N pick ω k y :=
    hpick.le_of_mem _ _ hS hy_mem
  have hp_zero : leastCollectedCounts N pick ω k p = 0 := by omega
  have hp_nmem : p ∉ leastCollectedSet N pick ω k := by
    rw [leastCollectedSet_def, Finset.mem_filter]
    omega
  refine ⟨p, hpick.mem _ _ hS, hp_nmem, ?_⟩
  ext x
  simp only [leastCollectedSet_def, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
    true_and, leastCollectedCounts_succ, leastCollectedStep_def, dite_true, hS]
  by_cases hxp : x = p
  · subst hxp
    simp [p]
  · simp [p, hxp]

/-- `ℕ∞`-valued waiting time until all `N` coupon types are collected under Problem II rule `pick`.
-/
def leastCollectedTimeENat (N : ℕ)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    (ω : ℕ → Finset (Fin N)) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ m : ℕ, k = (m : ℕ∞) ∧ leastCollectedSet N pick ω m = Finset.univ}

/-- Definitional unfolding of `leastCollectedTimeENat`. -/
theorem leastCollectedTimeENat_def (N : ℕ)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    (ω : ℕ → Finset (Fin N)) :
    leastCollectedTimeENat N pick ω =
      sInf {k : ℕ∞ | ∃ m : ℕ, k = (m : ℕ∞) ∧ leastCollectedSet N pick ω m = Finset.univ} :=
  rfl

/-- `ℕ`-valued waiting time `T_{N,1}` until all `N` coupon types are collected under Problem II rule
`pick` (totalized via `.toNat` at `⊤`, guarded by a.s. finiteness for $1 \le d \le N$). -/
def leastCollectedTime (N : ℕ)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    (ω : ℕ → Finset (Fin N)) : ℕ :=
  (leastCollectedTimeENat N pick ω).toNat

/-- Definitional unfolding of `leastCollectedTime`. -/
theorem leastCollectedTime_def (N : ℕ)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    (ω : ℕ → Finset (Fin N)) :
    leastCollectedTime N pick ω = (leastCollectedTimeENat N pick ω).toNat :=
  rfl

/-- `leastCollectedCounts N pick ω k` depends only on the finite prefix `fun i : Fin k ↦ ω i`. -/
theorem leastCollectedCounts_congr_prefix (N : ℕ)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    {ω ω' : ℕ → Finset (Fin N)} (k : ℕ) (h : ∀ t < k, ω t = ω' t) :
    leastCollectedCounts N pick ω k = leastCollectedCounts N pick ω' k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [leastCollectedCounts_succ, leastCollectedCounts_succ,
      ih fun t ht ↦ h t (Nat.lt_succ_of_lt ht), h k (Nat.lt_succ_self k)]

/-- Prefix-induced function on `Fin k → Finset (Fin N)` computing `leastCollectedCounts`. -/
private def leastCollectedCountsPrefix (N : ℕ)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N) :
    ∀ k : ℕ, (Fin k → Finset (Fin N)) → Fin N → ℕ
  | 0, _ => fun _ ↦ 0
  | k + 1, w =>
    leastCollectedStep N pick
      (leastCollectedCountsPrefix N pick k (fun i ↦ w i.castSucc)) (w (Fin.last k))

private lemma leastCollectedCounts_eq_prefix (N : ℕ)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    (ω : ℕ → Finset (Fin N)) (k : ℕ) :
    leastCollectedCounts N pick ω k =
      leastCollectedCountsPrefix N pick k (fun i : Fin k ↦ ω i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [leastCollectedCounts_succ, leastCollectedCountsPrefix, ih]
    rfl

/-- Measurability of `ω ↦ leastCollectedCounts N pick ω k`. -/
@[fun_prop]
theorem measurable_leastCollectedCounts (N : ℕ)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N) (k : ℕ) :
    Measurable (fun ω : ℕ → Finset (Fin N) ↦ leastCollectedCounts N pick ω k) := by
  have heq : (fun ω : ℕ → Finset (Fin N) ↦ leastCollectedCounts N pick ω k) =
      (leastCollectedCountsPrefix N pick k) ∘ (fun ω (i : Fin k) ↦ ω i) := by
    ext ω x
    exact congrFun (leastCollectedCounts_eq_prefix N pick ω k) x
  rw [heq]
  have hpi : Measurable (fun (ω : ℕ → Finset (Fin N)) (i : Fin k) ↦ ω i) :=
    measurable_pi_iff.mpr fun (i : Fin k) ↦ measurable_pi_apply (i : ℕ)
  have hpref : Measurable (leastCollectedCountsPrefix N pick k) := by
    intro s _
    exact (Set.toFinite _).measurableSet
  exact hpref.comp hpi

/-- Measurability of `ω ↦ leastCollectedSet N pick ω k`. -/
@[fun_prop]
theorem measurable_leastCollectedSet (N : ℕ)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N) (k : ℕ) :
    Measurable (fun ω : ℕ → Finset (Fin N) ↦ leastCollectedSet N pick ω k) := by
  have heq : (fun ω : ℕ → Finset (Fin N) ↦ leastCollectedSet N pick ω k) =
      (fun c : Fin N → ℕ ↦ Finset.univ.filter fun x ↦ 0 < c x) ∘
        (fun ω ↦ leastCollectedCounts N pick ω k) := rfl
  rw [heq]
  exact Measurable.of_discrete.comp (measurable_leastCollectedCounts N pick k)

/-- Pointwise equivalence
`(k : ℕ∞) ≤ leastCollectedTimeENat N pick ω ↔ ∀ m < k, leastCollectedSet N pick ω m ≠ univ`. -/
theorem natCast_le_leastCollectedTimeENat_iff (N : ℕ)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    (ω : ℕ → Finset (Fin N)) (k : ℕ) :
    (k : ℕ∞) ≤ leastCollectedTimeENat N pick ω ↔
      ∀ m < k, leastCollectedSet N pick ω m ≠ Finset.univ := by
  rw [leastCollectedTimeENat_def, le_sInf_iff]
  constructor
  · intro h m hm hcol
    have hle := h (m : ℕ∞) ⟨m, rfl, hcol⟩
    have hkm : k ≤ m := Nat.cast_le.mp hle
    omega
  · rintro h _ ⟨m, rfl, hcol⟩
    exact Nat.cast_le.mpr (not_lt.mp fun hlt ↦ h m hlt hcol)

/-- Upper characterization
`leastCollectedTimeENat N pick ω ≤ k ↔ leastCollectedSet N pick ω k = Finset.univ`. -/
theorem leastCollectedTimeENat_le_natCast_iff (N : ℕ)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N)
    (ω : ℕ → Finset (Fin N)) (k : ℕ) :
    leastCollectedTimeENat N pick ω ≤ (k : ℕ∞) ↔
      leastCollectedSet N pick ω k = Finset.univ := by
  constructor
  · intro h
    by_contra hne
    have hlt : ∀ m < k + 1, leastCollectedSet N pick ω m ≠ Finset.univ := fun m hm hm_eq ↦ by
      apply hne
      rw [Finset.eq_univ_iff_forall]
      intro x
      exact leastCollectedSet_mono N pick ω (by omega : m ≤ k) (hm_eq ▸ Finset.mem_univ x)
    have hk1 := (natCast_le_leastCollectedTimeENat_iff N pick ω (k + 1)).mpr hlt
    have : (k + 1 : ℕ) ≤ k := Nat.cast_le.mp (hk1.trans h)
    omega
  · intro h
    exact sInf_le ⟨k, rfl, h⟩

/-- When `leastCollectedTimeENat N pick ω ≠ ⊤`, `k ≤ leastCollectedTime N pick ω` agrees with
`(k : ℕ∞) ≤ leastCollectedTimeENat N pick ω`. -/
theorem le_leastCollectedTime_iff_of_ne_top {N : ℕ}
    {pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N}
    {ω : ℕ → Finset (Fin N)} (hfin : leastCollectedTimeENat N pick ω ≠ ⊤) (k : ℕ) :
    k ≤ leastCollectedTime N pick ω ↔ (k : ℕ∞) ≤ leastCollectedTimeENat N pick ω := by
  rw [leastCollectedTime_def, ← ENat.natCast_le_natCast, ENat.natCast_toNat hfin]

/-- Measurability of `leastCollectedTimeENat N pick`. -/
@[fun_prop]
theorem measurable_leastCollectedTimeENat (N : ℕ)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N) :
    Measurable (leastCollectedTimeENat N pick) := by
  refine measurable_to_countable' fun t ↦ ?_
  cases t with
  | top =>
    have heq : leastCollectedTimeENat N pick ⁻¹' {⊤} =
        ⋂ m : ℕ, {ω : ℕ → Finset (Fin N) | leastCollectedSet N pick ω m ≠ Finset.univ} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · intro h m hm
        have hle := (leastCollectedTimeENat_le_natCast_iff N pick ω m).mpr hm
        rw [h] at hle
        exact ENat.natCast_ne_top m (top_le_iff.mp hle)
      · intro h
        rw [eq_top_iff]
        refine le_sInf ?_
        rintro _ ⟨m, rfl, hm⟩
        exact absurd hm (h m)
    rw [heq]
    exact MeasurableSet.iInter fun m ↦
      ((measurable_leastCollectedSet N pick m) (MeasurableSet.singleton Finset.univ)).compl
  | coe k =>
    have heq : leastCollectedTimeENat N pick ⁻¹' {(k : ℕ∞)} =
        {ω : ℕ → Finset (Fin N) | leastCollectedSet N pick ω k = Finset.univ} ∩
          ⋂ m ∈ Finset.range k,
            {ω : ℕ → Finset (Fin N) | leastCollectedSet N pick ω m ≠ Finset.univ} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_ofPred_eq, Finset.mem_range]
      constructor
      · intro h
        refine ⟨(leastCollectedTimeENat_le_natCast_iff N pick ω k).mp h.le, fun m hm ↦ ?_⟩
        exact (natCast_le_leastCollectedTimeENat_iff N pick ω k).mp h.ge m hm
      · rintro ⟨h1, h2⟩
        exact le_antisymm ((leastCollectedTimeENat_le_natCast_iff N pick ω k).mpr h1)
          ((natCast_le_leastCollectedTimeENat_iff N pick ω k).mpr h2)
    rw [heq]
    refine MeasurableSet.inter
      ((measurable_leastCollectedSet N pick k) (MeasurableSet.singleton Finset.univ))
      (MeasurableSet.biInter (Finset.range k).countable_toSet fun m _ ↦
        ((measurable_leastCollectedSet N pick m) (MeasurableSet.singleton Finset.univ)).compl)

/-- Measurability of `leastCollectedTime N pick`. -/
@[fun_prop]
theorem measurable_leastCollectedTime (N : ℕ)
    (pick : (Fin N → ℕ) → (S : Finset (Fin N)) → S.Nonempty → Fin N) :
    Measurable (leastCollectedTime N pick) :=
  (Measurable.of_discrete (f := ENat.toNat)).comp (measurable_leastCollectedTimeENat N pick)

/-! ### 4. Nørlund–Rice Integrands and Analytic Quantities -/

/-- The polynomial $Q_N(s) = 1 - \prod_{j=0}^{d-1} \bigl(1 - \frac{s}{N - j}\bigr)$ of `(3)`. -/
def keepAllQ (N d : ℕ) (s : ℂ) : ℂ :=
  1 - ∏ j ∈ Finset.range d, (1 - s / ((N : ℂ) - (j : ℂ)))

/-- Definitional unfolding of `keepAllQ`. -/
theorem keepAllQ_def (N d : ℕ) (s : ℂ) :
    keepAllQ N d s = 1 - ∏ j ∈ Finset.range d, (1 - s / ((N : ℂ) - (j : ℂ))) :=
  rfl

/-- At `s = 0`, `keepAllQ N d 0 = 0`. -/
@[simp, grind =]
theorem keepAllQ_zero (N d : ℕ) : keepAllQ N d 0 = 0 := by
  simp [keepAllQ_def]

/-- Reciprocal function $\phi_N(s) = Q_N(s)^{-1}$ of `(00)`. -/
def keepAllPhi (N d : ℕ) (s : ℂ) : ℂ :=
  (keepAllQ N d s)⁻¹

/-- Definitional unfolding of `keepAllPhi`. -/
theorem keepAllPhi_def (N d : ℕ) (s : ℂ) : keepAllPhi N d s = (keepAllQ N d s)⁻¹ :=
  rfl

/-- Nørlund–Rice integrand $G_N(s) = (-1)^{N+1} K_N(s) \phi_N(s)$ of `(GN)`. -/
def keepAllIntegrand (N d : ℕ) (s : ℂ) : ℂ :=
  (-1 : ℂ) ^ (N + 1) * Complex.riceKernel N s * keepAllPhi N d s

/-- Definitional unfolding of `keepAllIntegrand`. -/
theorem keepAllIntegrand_def (N d : ℕ) (s : ℂ) :
    keepAllIntegrand N d s = (-1 : ℂ) ^ (N + 1) * Complex.riceKernel N s * keepAllPhi N d s :=
  rfl

/-- The sum $A_N = \sum_{j=0}^{d-1} \frac{1}{N - j}$ of `(5)` and `(33a)`. -/
def keepAllHarmSumA (N d : ℕ) : ℝ :=
  ∑ j ∈ Finset.range d, ((N : ℝ) - (j : ℝ))⁻¹

/-- Definitional unfolding of `keepAllHarmSumA`. -/
theorem keepAllHarmSumA_def (N d : ℕ) :
    keepAllHarmSumA N d = ∑ j ∈ Finset.range d, ((N : ℝ) - (j : ℝ))⁻¹ :=
  rfl

/-- The quadratic sum $B_N = \sum_{0 \le i < j \le d-1} \frac{1}{(N - i)(N - j)}$ of `(6)` and
`(33a)`. -/
def keepAllHarmSumB (N d : ℕ) : ℝ :=
  ∑ i ∈ Finset.range d, ∑ j ∈ Finset.Ico (i + 1) d,
    (((N : ℝ) - (i : ℝ)) * ((N : ℝ) - (j : ℝ)))⁻¹

/-- Definitional unfolding of `keepAllHarmSumB`. -/
theorem keepAllHarmSumB_def (N d : ℕ) :
    keepAllHarmSumB N d =
      ∑ i ∈ Finset.range d, ∑ j ∈ Finset.Ico (i + 1) d,
        (((N : ℝ) - (i : ℝ)) * ((N : ℝ) - (j : ℝ)))⁻¹ :=
  rfl

/-- Problem I power sums $S_m(d) = \sum_{j=0}^{d-1} j^m$ of `(33)`. -/
def powerSum (d m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range d, (j : ℝ) ^ m

/-- Definitional unfolding of `powerSum`. -/
theorem powerSum_def (d m : ℕ) : powerSum d m = ∑ j ∈ Finset.range d, (j : ℝ) ^ m :=
  rfl

/-- Normalized power sums $\sigma_m(d) = S_m(d) / d$ of `(33)`. -/
def sigmaRatio (d m : ℕ) : ℝ :=
  powerSum d m / (d : ℝ)

/-- Definitional unfolding of `sigmaRatio`. -/
theorem sigmaRatio_def (d m : ℕ) : sigmaRatio d m = powerSum d m / (d : ℝ) :=
  rfl

/-- Series inversion coefficients $c_n(d)$ of `(34)`: $c_0(d) = 1$,
$c_n(d) = -\sum_{m=1}^n \sigma_m(d) c_{n-m}(d)$. -/
def invHarmCoeff (d : ℕ) : ℕ → ℝ
  | 0 => 1
  | n + 1 =>
    -∑ m ∈ (Finset.Icc 1 (n + 1)).attach,
      sigmaRatio d m.1 * invHarmCoeff d (n + 1 - m.1)
termination_by n => n
decreasing_by
  have hm := (Finset.mem_Icc.mp m.2).1
  omega

/-- At `n = 0`, `invHarmCoeff d 0 = 1`. -/
@[simp, grind =]
theorem invHarmCoeff_zero (d : ℕ) : invHarmCoeff d 0 = 1 := by
  rw [invHarmCoeff]

/-- Recurrence for `invHarmCoeff d (n + 1)`. -/
theorem invHarmCoeff_succ (d n : ℕ) :
    invHarmCoeff d (n + 1) =
      -∑ m ∈ Finset.Icc 1 (n + 1), sigmaRatio d m * invHarmCoeff d (n + 1 - m) := by
  rw [invHarmCoeff, Finset.sum_attach (Finset.Icc 1 (n + 1))
    (fun m ↦ sigmaRatio d m * invHarmCoeff d (n + 1 - m))]

/-- Self-convolution coefficients $e_n(d) = \sum_{\ell=0}^n c_\ell(d) c_{n-\ell}(d)$ of `(35)`. -/
def sqInvHarmCoeff (d n : ℕ) : ℝ :=
  ∑ l ∈ Finset.range (n + 1), invHarmCoeff d l * invHarmCoeff d (n - l)

/-- Definitional unfolding of `sqInvHarmCoeff`. -/
theorem sqInvHarmCoeff_def (d n : ℕ) :
    sqInvHarmCoeff d n = ∑ l ∈ Finset.range (n + 1), invHarmCoeff d l * invHarmCoeff d (n - l) :=
  rfl

/-- Bivariate homogeneous sum
$U_m(d) = \sum_{0 \le i < j \le d-1} \sum_{\ell=0}^m i^\ell j^{m-\ell}$ of `(36)`. -/
def pairHarmCoeff (d m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range d, ∑ j ∈ Finset.Ico (i + 1) d,
    ∑ l ∈ Finset.range (m + 1), (i : ℝ) ^ l * (j : ℝ) ^ (m - l)

/-- Definitional unfolding of `pairHarmCoeff`. -/
theorem pairHarmCoeff_def (d m : ℕ) :
    pairHarmCoeff d m =
      ∑ i ∈ Finset.range d, ∑ j ∈ Finset.Ico (i + 1) d,
        ∑ l ∈ Finset.range (m + 1), (i : ℝ) ^ l * (j : ℝ) ^ (m - l) :=
  rfl

/-- Full Problem I logarithmic expansion coefficients $\lambda_m(d) = c_{m+1}(d) / d$ of `(37)`. -/
def fullILambda (d m : ℕ) : ℝ :=
  invHarmCoeff d (m + 1) / (d : ℝ)

/-- Definitional unfolding of `fullILambda`. -/
theorem fullILambda_def (d m : ℕ) : fullILambda d m = invHarmCoeff d (m + 1) / (d : ℝ) :=
  rfl

/-- Full Problem I constant-order expansion coefficients $\nu_m(d)$ of `(38)`. -/
def fullINu (d m : ℕ) : ℝ :=
  (1 / (d : ℝ)) * ∑ r ∈ Finset.range (m + 2),
      invHarmCoeff d (m + 1 - r) * Real.harmonicBernoulliCoeff r +
    (1 / ((d : ℝ) ^ 2)) * ∑ r ∈ Finset.range (m + 1),
      pairHarmCoeff d r * sqInvHarmCoeff d (m - r)

/-- Definitional unfolding of `fullINu`. -/
theorem fullINu_def (d m : ℕ) :
    fullINu d m =
      (1 / (d : ℝ)) * ∑ r ∈ Finset.range (m + 2),
          invHarmCoeff d (m + 1 - r) * Real.harmonicBernoulliCoeff r +
        (1 / ((d : ℝ) ^ 2)) * ∑ r ∈ Finset.range (m + 1),
          pairHarmCoeff d r * sqInvHarmCoeff d (m - r) :=
  rfl

/-! ### 5. Problem II Phase Probabilities and Constant $C_d$ -/

/-- Phase-$j$ success probability $p_{j,N} = 1 - \binom{N - j}{d} / \binom{N}{d}$ of `(pj)`. -/
def phaseSuccessProb (N d j : ℕ) : ℝ :=
  1 - ((N - j).choose d : ℝ) / (N.choose d : ℝ)

/-- Definitional unfolding of `phaseSuccessProb`. -/
theorem phaseSuccessProb_def (N d j : ℕ) :
    phaseSuccessProb N d j = 1 - ((N - j).choose d : ℝ) / (N.choose d : ℝ) :=
  rfl

/-- Product representation of the binomial survival ratio for any `k ≤ N` and `d ≤ N - k`:
`\binom{N - k}{d} / \binom{N}{d} = \prod_{r=0}^{d-1} \bigl(1 - \frac{k}{N - r}\bigr)`. -/
theorem choose_sub_div_choose_eq_prod {N d k : ℕ} (hkN : k ≤ N) (hdN : d ≤ N) (hdk : d ≤ N - k) :
    ((N - k).choose d : ℝ) / (N.choose d : ℝ) =
      ∏ r ∈ Finset.range d, (1 - (k : ℝ) / ((N : ℝ) - (r : ℝ))) := by
  have hcho_pos : (0 : ℝ) < N.choose d := by exact_mod_cast Nat.choose_pos hdN
  have hfac_ne : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr d.factorial_ne_zero
  have hN_desc : ((N.choose d : ℝ) * (d.factorial : ℝ)) =
      ∏ r ∈ Finset.range d, ((N : ℝ) - (r : ℝ)) := by
    have hnat : N.choose d * d.factorial = ∏ r ∈ Finset.range d, (N - r) := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
    have hcast := congrArg (Nat.cast (R := ℝ)) hnat
    push_cast at hcast
    rw [hcast]
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    have hrN : r ≤ N := (Finset.mem_range.mp hr).le.trans hdN
    rw [Nat.cast_sub hrN]
  have hNk_desc : (((N - k).choose d : ℝ) * (d.factorial : ℝ)) =
      ∏ r ∈ Finset.range d, ((N : ℝ) - (r : ℝ) - (k : ℝ)) := by
    have hnat : (N - k).choose d * d.factorial = ∏ r ∈ Finset.range d, ((N - k) - r) := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
    have hcast := congrArg (Nat.cast (R := ℝ)) hnat
    push_cast at hcast
    rw [hcast]
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    have hrNk : r ≤ N - k := (Finset.mem_range.mp hr).le.trans hdk
    rw [Nat.cast_sub hrNk, Nat.cast_sub hkN]
    ring
  have hrat : ((N - k).choose d : ℝ) / (N.choose d : ℝ) =
      (∏ r ∈ Finset.range d, ((N : ℝ) - (r : ℝ) - (k : ℝ))) /
        (∏ r ∈ Finset.range d, ((N : ℝ) - (r : ℝ))) := by
    rw [← hNk_desc, ← hN_desc]
    field_simp [hfac_ne, hcho_pos.ne']
  rw [hrat, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun r hr ↦ ?_
  have hrN : r < N := (Finset.mem_range.mp hr).trans_le hdN
  have hden : (N : ℝ) - (r : ℝ) ≠ 0 := by
    have : (r : ℝ) < (N : ℝ) := by exact_mod_cast hrN
    linarith
  field_simp [hden]

/-- For `1 ≤ j ≤ N` and `1 ≤ d ≤ N`, `j / N ≤ phaseSuccessProb N d j` and
`phaseSuccessProb N d j ≤ 1`. -/
theorem div_le_phaseSuccessProb {N d j : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) (_hj : 1 ≤ j)
    (hjN : j ≤ N) :
    (j : ℝ) / (N : ℝ) ≤ phaseSuccessProb N d j ∧ phaseSuccessProb N d j ≤ 1 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [phaseSuccessProb_def]
  refine ⟨?_, sub_le_self _ (by positivity)⟩
  have hprod : ((N - j).choose d : ℝ) / (N.choose d : ℝ) ≤ 1 - (j : ℝ) / (N : ℝ) := by
    by_cases hNj : N - j < d
    · rw [Nat.choose_eq_zero_of_lt hNj, Nat.cast_zero, zero_div, sub_nonneg, div_le_one hNpos]
      exact_mod_cast hjN
    · push Not at hNj
      rw [choose_sub_div_choose_eq_prod hjN hdN hNj]
      have hterm_nonneg : ∀ r ∈ Finset.range d, 0 ≤ 1 - (j : ℝ) / ((N : ℝ) - (r : ℝ)) := by
        intro r hr
        have hr_lt : r < d := Finset.mem_range.mp hr
        have hden : (0 : ℝ) < (N : ℝ) - (r : ℝ) := by
          have : (r : ℝ) < (N : ℝ) := by exact_mod_cast hr_lt.trans_le hdN
          linarith
        have hrN : r ≤ N := (Finset.mem_range.mp hr).le.trans hdN
        have hjNr : (j : ℝ) ≤ (N : ℝ) - (r : ℝ) := by
          rw [← Nat.cast_sub hrN]
          exact_mod_cast (by omega : j ≤ N - r)
        rw [sub_nonneg, div_le_one hden]
        exact hjNr
      have hterm_le_one : ∀ r ∈ Finset.range d, 1 - (j : ℝ) / ((N : ℝ) - (r : ℝ)) ≤ 1 := by
        intro r hr
        have hr_lt : r < d := Finset.mem_range.mp hr
        have hden : (0 : ℝ) < (N : ℝ) - (r : ℝ) := by
          have : (r : ℝ) < (N : ℝ) := by exact_mod_cast hr_lt.trans_le hdN
          linarith
        exact sub_le_self _ (div_nonneg (Nat.cast_nonneg _) hden.le)
      have h0mem : 0 ∈ Finset.range d := Finset.mem_range.mpr hd
      calc ∏ r ∈ Finset.range d, (1 - (j : ℝ) / ((N : ℝ) - (r : ℝ)))
          ≤ 1 - (j : ℝ) / ((N : ℝ) - ((0 : ℕ) : ℝ)) := by
            rw [← Finset.mul_prod_erase _ _ h0mem]
            refine mul_le_of_le_one_right (hterm_nonneg 0 h0mem) ?_
            exact Finset.prod_le_one₀
              (fun r hr ↦ hterm_nonneg r (Finset.erase_subset _ _ hr))
              (fun r hr ↦ hterm_le_one r (Finset.erase_subset _ _ hr))
        _ = 1 - (j : ℝ) / (N : ℝ) := by simp
  linarith

/-- Positivity of `phaseSuccessProb N d j` for `1 ≤ j ≤ N` and `1 ≤ d ≤ N`. -/
theorem phaseSuccessProb_pos {N d j : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) (hj : 1 ≤ j) (hjN : j ≤ N) :
    0 < phaseSuccessProb N d j := by
  have h := (div_le_phaseSuccessProb hd hdN hj hjN).1
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  exact lt_of_lt_of_le (div_pos hjpos hNpos) h

/-- At `j = N` (`1 ≤ d`), `phaseSuccessProb N d N = 1`. -/
@[simp]
theorem phaseSuccessProb_self {N d : ℕ} (hd : 1 ≤ d) : phaseSuccessProb N d N = 1 := by
  rw [phaseSuccessProb_def, Nat.sub_self, Nat.choose_eq_zero_of_lt hd, Nat.cast_zero, zero_div,
    sub_zero]

/-- Smooth integrand for $C_d$, equal to $(1 - (1 - x)^d)^{-1} - (dx)^{-1}$ on $(0, 1]$ and
smoothly extended to $\frac{d - 1}{2d}$ at $x = 0$:
$$f_d(x) = \frac{\sum_{m=0}^{d-2}(d - 1 - m)(1 - x)^m}{d \sum_{k=0}^{d-1}(1 - x)^k}.$$ -/
def cdIntegrand (d : ℕ) (x : ℝ) : ℝ :=
  (∑ m ∈ Finset.range (d - 1), ((d - 1 - m : ℕ) : ℝ) * (1 - x) ^ m) /
    ((d : ℝ) * ∑ k ∈ Finset.range d, (1 - x) ^ k)

/-- Definitional unfolding of `cdIntegrand`. -/
theorem cdIntegrand_def (d : ℕ) (x : ℝ) :
    cdIntegrand d x =
      (∑ m ∈ Finset.range (d - 1), ((d - 1 - m : ℕ) : ℝ) * (1 - x) ^ m) /
        ((d : ℝ) * ∑ k ∈ Finset.range d, (1 - x) ^ k) :=
  rfl

/-- For `d = 1`, `cdIntegrand 1 x = 0` everywhere. -/
@[simp, grind =]
theorem cdIntegrand_one (x : ℝ) : cdIntegrand 1 x = 0 := by
  simp [cdIntegrand_def]

/-- Lower bound `1 ≤ ∑ k ∈ Finset.range d, (1 - x) ^ k` for `1 ≤ d` and `x ≤ 1`. -/
theorem one_le_sum_one_sub_pow {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : x ≤ 1) :
    1 ≤ ∑ k ∈ Finset.range d, (1 - x) ^ k := by
  have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx
  have hsub : Finset.range d = insert 0 (Finset.Ico 1 d) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsub, Finset.sum_insert (by simp), pow_zero]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦ pow_nonneg h1x k)

/-- Continuity on `[0, 1]` for `cdIntegrand d` (`1 ≤ d`). -/
theorem continuousOn_cdIntegrand {d : ℕ} (hd : 1 ≤ d) :
    ContinuousOn (cdIntegrand d) (Set.Icc 0 1) := by
  unfold cdIntegrand
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦ ?_
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hge := one_le_sum_one_sub_pow hd hx.2
  positivity

/-- Value of `cdIntegrand d` at `x = 0` (`1 ≤ d`) is `(d - 1) / (2 * d)`. -/
theorem cdIntegrand_zero {d : ℕ} (hd : 1 ≤ d) :
    cdIntegrand d 0 = ((d : ℝ) - 1) / (2 * (d : ℝ)) := by
  rw [cdIntegrand_def]
  simp only [sub_zero, one_pow, mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsum : ∑ m ∈ Finset.range (d - 1), ((d - 1 - m : ℕ) : ℝ) =
      ((d : ℝ) - 1) * (d : ℝ) / 2 := by
    have hnat : 2 * ∑ m ∈ Finset.range (d - 1), (d - 1 - m) = (d - 1) * d := by
      clear hd
      induction d with
      | zero => simp
      | succ k ih =>
        cases k with
        | zero => simp
        | succ m =>
          have hstep : ∑ j ∈ Finset.range (m + 1), (m + 1 - j) =
              (m + 1) + ∑ j ∈ Finset.range m, (m - j) := by
            rw [Finset.sum_range_succ']
            simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
            ring
          simp only [Nat.add_sub_cancel] at hstep ih ⊢
          nlinarith [ih]
    have hcast := congrArg (Nat.cast (R := ℝ)) hnat
    push_cast [Nat.cast_sub hd] at hcast
    linarith
  rw [hsum]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hd0]

private lemma sum_range_geom_sum_eq (d : ℕ) (y : ℝ) :
    ∑ k ∈ Finset.range d, ∑ m ∈ Finset.range k, y ^ m =
      ∑ m ∈ Finset.range (d - 1), ((d - 1 - m : ℕ) : ℝ) * y ^ m := by
  induction d with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ n =>
      rw [Finset.sum_range_succ, ih]
      simp only [Nat.add_sub_cancel]
      conv_lhs =>
        rw [Finset.sum_range_succ, ← add_assoc, ← Finset.sum_add_distrib]
      conv_rhs =>
        rw [Finset.sum_range_succ, Nat.add_sub_cancel_left, Nat.cast_one, one_mul]
      congr 1
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_lt : m < n := Finset.mem_range.mp hm
      rw [Nat.cast_sub hm_lt.le, Nat.cast_sub (by omega : m ≤ n + 1)]
      push_cast
      ring

/-- For `1 ≤ d` and `x ∈ (0, 1]` (or whenever `1 - (1 - x)^d ≠ 0` and `x ≠ 0`),
`cdIntegrand d x = (1 - (1 - x) ^ d)⁻¹ - (d * x)⁻¹`. -/
theorem cdIntegrand_eq_inv_sub_inv {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx0 : x ≠ 0)
    (hx1 : 1 - (1 - x) ^ d ≠ 0) :
    cdIntegrand d x = (1 - (1 - x) ^ d)⁻¹ - ((d : ℝ) * x)⁻¹ := by
  set y : ℝ := 1 - x
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hgeom : x * ∑ k ∈ Finset.range d, y ^ k = 1 - y ^ d := by
    have h := geom_sum_mul y d
    have hxy : y - 1 = -x := by simp only [y]; ring
    rw [hxy] at h
    linarith
  have hden : ∑ k ∈ Finset.range d, y ^ k ≠ 0 := fun h ↦ by
    rw [h, mul_zero] at hgeom
    exact hx1 hgeom.symm
  have hnum : x * ∑ m ∈ Finset.range (d - 1), ((d - 1 - m : ℕ) : ℝ) * y ^ m =
      (d : ℝ) - ∑ k ∈ Finset.range d, y ^ k := by
    have hsum_k : (d : ℝ) - ∑ k ∈ Finset.range d, y ^ k =
        ∑ k ∈ Finset.range d, (1 - y ^ k) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hsum_step : ∀ k ∈ Finset.range d, 1 - y ^ k = x * ∑ m ∈ Finset.range k, y ^ m := by
      intro k _
      have h := geom_sum_mul y k
      have hxy : y - 1 = -x := by simp only [y]; ring
      rw [hxy] at h
      linarith
    rw [hsum_k, Finset.sum_congr rfl hsum_step, ← Finset.mul_sum, sum_range_geom_sum_eq]
  rw [cdIntegrand_def]
  change (∑ m ∈ Finset.range (d - 1), ((d - 1 - m : ℕ) : ℝ) * y ^ m) /
      ((d : ℝ) * ∑ k ∈ Finset.range d, y ^ k) = (1 - y ^ d)⁻¹ - ((d : ℝ) * x)⁻¹
  rw [← hgeom]
  field_simp [hd0, hx0, hden]
  linarith [hnum]

/-- The constant $C_d := \int_0^1 \bigl((1 - (1 - x)^d)^{-1} - (dx)^{-1}\bigr)\,dx$ of `(0100)`. -/
def cdConst (d : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, cdIntegrand d x

/-- Definitional unfolding of `cdConst`. -/
theorem cdConst_def (d : ℕ) : cdConst d = ∫ x in (0 : ℝ)..1, cdIntegrand d x :=
  rfl

/-- At `d = 1`, `cdConst 1 = 0`. -/
@[simp, grind =]
theorem cdConst_one : cdConst 1 = 0 := by
  simp [cdConst_def]

/-- The constant $D_d$ of `(101)`:
$D_d = \frac{2d^2 - 3d + 3 - 2\gamma(d - 1)}{4d} - \frac{d - 1}{2} C_d$. -/
def ddConst (d : ℕ) : ℝ :=
  (2 * (d : ℝ) ^ 2 - 3 * (d : ℝ) + 3 - 2 * Real.eulerMascheroniConstant * ((d : ℝ) - 1)) /
      (4 * (d : ℝ)) -
    (((d : ℝ) - 1) / 2) * cdConst d

/-- Definitional unfolding of `ddConst`. -/
theorem ddConst_def (d : ℕ) :
    ddConst d =
      (2 * (d : ℝ) ^ 2 - 3 * (d : ℝ) + 3 - 2 * Real.eulerMascheroniConstant * ((d : ℝ) - 1)) /
          (4 * (d : ℝ)) -
        (((d : ℝ) - 1) / 2) * cdConst d :=
  rfl

/-- At `d = 1`, `ddConst 1 = 1 / 2`. -/
@[simp, grind =]
theorem ddConst_one : ddConst 1 = 1 / 2 := by
  rw [ddConst_def, cdConst_one]
  norm_num

end Papers.arxiv_2607_01463
