module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feida Jiang and Haokun Sui,
   "Near Field Refraction Problem With Loss of Energy in Negative Refractive Index Material",
   arXiv:2603.10483 (v1), https://arxiv.org/abs/2603.10483 (2026). Original paper copyright (c)
   2026 Feida Jiang and Haokun Sui, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Discrete Measure Approximation and Compactness Lemmas

This module formalizes the measure-partition, Arzelà–Ascoli equicontinuous subsequence extraction,
and weak-convergence upper-bound / off-point equality lemmas used in Section 6 (`Theorem 1.1`,
`Theorem 1.2`) of Feida Jiang and Haokun Sui, *Near Field Refraction Problem With Loss of Energy
in Negative Refractive Index Material*, `arXiv:2603.10483v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_10483.exists_compact_partition_of_measure_pos`: finite measurable partition
  of a compact set into positive-measure pieces of diameter at most $\delta$ up to a null
  remainder, anchored at $P_0 \in \mathrm{supp}(\mu|_K)$.
* `Papers.arxiv_2603_10483.exists_subseq_tendstoUniformlyOn_closure`: Arzelà–Ascoli uniform
  subsequence extraction on $\overline{\Omega} \subseteq S^{n-1}$ for uniformly bounded, uniformly
  Lipschitz radial profiles.
* `Papers.arxiv_2603_10483.measure_le_of_discrete_approx`: passage to the weak limit from discrete
  approximations $\mu_l = \sum_j \mu(F_{l,j}) \delta_{P_{l,j}}$ to $\mu(\omega) \le \nu_0(\omega)$
  on all Borel $\omega \subseteq K$ and $\nu_0(\omega) = \mu(\omega)$ when $P_0 \notin \omega$.
-/

public section

namespace Papers.arxiv_2603_10483

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Function NNReal Topology

theorem exists_compact_partition_of_measure_pos {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (_hμ_fin : μ K ≠ ⊤)
    {P₀ : EuclideanSpace ℝ (Fin n)} (hP₀_K : P₀ ∈ K)
    (hP₀_supp : P₀ ∈ (μ.restrict K).support)
    (hμ_diff : 0 < μ (K \ {P₀}))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (hm : 2 ≤ m) (F : Fin m → Set (EuclideanSpace ℝ (Fin n)))
      (P : Fin m → EuclideanSpace ℝ (Fin n)),
      P ⟨0, Nat.lt_of_lt_of_le Nat.two_pos hm⟩ = P₀ ∧
      (∀ j, MeasurableSet (F j)) ∧
      (∀ j, F j ⊆ K) ∧
      Pairwise (Disjoint on F) ∧
      μ (K \ ⋃ j, F j) = 0 ∧
      (∀ j, P j ∈ F j) ∧
      Function.Injective P ∧
      (∀ j, 0 < μ (F j)) ∧
      (∀ j, ∀ x ∈ F j, ∀ y ∈ F j, dist x y ≤ δ) := by
  have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
  have hk₀_ex : ∃ k : ℕ, 0 < μ (K \ closedBall P₀ (1 / ((k : ℝ) + 1))) := by
    by_contra! hzero
    have hnull : ∀ k : ℕ, μ (K \ closedBall P₀ (1 / ((k : ℝ) + 1))) = 0 :=
      fun k ↦ nonpos_iff_eq_zero.mp (hzero k)
    have hsub : K \ {P₀} ⊆ ⋃ k : ℕ, K \ closedBall P₀ (1 / ((k : ℝ) + 1)) := by
      intro x hx
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (dist_pos.mpr hx.2)
      refine mem_iUnion.mpr ⟨k, hx.1, ?_⟩
      simpa [mem_closedBall] using hk
    exact hμ_diff.ne' (measure_mono_null hsub (measure_iUnion_null hnull))
  obtain ⟨k₀, hk₀⟩ := hk₀_ex
  set r : ℝ := min (δ / 2) (1 / ((k₀ : ℝ) + 1))
  have hr_pos : 0 < r := lt_min (half_pos hδ) (by positivity)
  let F₀ : Set (EuclideanSpace ℝ (Fin n)) := K ∩ ball P₀ r
  have hF₀_meas : MeasurableSet F₀ := hK_meas.inter measurableSet_ball
  have hF₀_sub : F₀ ⊆ K := inter_subset_left
  have hF₀_pos : 0 < μ F₀ := by
    have hball : 0 < (μ.restrict K) (ball P₀ r) :=
      (Measure.mem_support_iff_forall P₀).mp hP₀_supp _ (ball_mem_nhds P₀ hr_pos)
    rwa [Measure.restrict_apply measurableSet_ball, Set.inter_comm] at hball
  have hF₀_diam : ∀ x ∈ F₀, ∀ y ∈ F₀, dist x y ≤ δ := by
    intro x hx y hy
    have h1 : dist x P₀ < δ / 2 := (mem_ball.mp hx.2).trans_le (min_le_left _ _)
    have h2 : dist y P₀ < δ / 2 := (mem_ball.mp hy.2).trans_le (min_le_left _ _)
    linarith [dist_triangle_right x y P₀]
  let K' : Set (EuclideanSpace ℝ (Fin n)) := K \ ball P₀ r
  have hK'_comp : IsCompact K' := hK.diff isOpen_ball
  have hK'_meas : MeasurableSet K' := hK_meas.diff measurableSet_ball
  have hK'_sub : K' ⊆ K := sdiff_subset
  have hK'_pos : 0 < μ K' := by
    refine hk₀.trans_le (measure_mono fun x hx ↦ ⟨hx.1, fun hxb ↦ hx.2 ?_⟩)
    exact mem_closedBall.mpr ((mem_ball.mp hxb).le.trans (min_le_right _ _))
  obtain ⟨t, ht⟩ := hK'_comp.elim_finite_subcover (fun c ↦ ball c (δ / 2))
    (fun _ ↦ isOpen_ball) (fun x _ ↦ mem_iUnion.mpr ⟨x, mem_ball_self (half_pos hδ)⟩)
  set N : ℕ := t.card
  let c : Fin N → EuclideanSpace ℝ (Fin n) := fun i ↦ ((t.equivFin.symm i) : _)
  let V : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun i ↦
    if hi : i < N then K' ∩ ball (c ⟨i, hi⟩) (δ / 2) else ∅
  have hV_meas : ∀ i, MeasurableSet (V i) := fun i ↦ by
    dsimp only [V]
    split_ifs with hi
    · exact hK'_meas.inter measurableSet_ball
    · exact MeasurableSet.empty
  have h_mem : ∀ (i : Fin N) (z : EuclideanSpace ℝ (Fin n)),
      z ∈ V i.1 ↔ z ∈ K' ∩ ball (c i) (δ / 2) := fun i z ↦ by
    dsimp only [V]
    split_ifs with hi
    · rfl
    · exact absurd i.2 hi
  let B : Fin N → Set (EuclideanSpace ℝ (Fin n)) := fun i ↦ disjointed V i.1
  have hB_meas : ∀ i, MeasurableSet (B i) := fun i ↦ MeasurableSet.disjointed hV_meas i.1
  have hB_sub_K' : ∀ i, B i ⊆ K' :=
    fun i z hz ↦ ((h_mem i z).mp (disjointed_subset V i.1 hz)).1
  have hB_disj : Pairwise (Disjoint on B) :=
    (disjoint_disjointed V).comp_of_injective Fin.val_injective
  have hB_diam : ∀ i, ∀ x ∈ B i, ∀ y ∈ B i, dist x y ≤ δ := by
    intro i x hx y hy
    have hx' := (h_mem i x).mp (disjointed_subset V i.1 hx)
    have hy' := (h_mem i y).mp (disjointed_subset V i.1 hy)
    have hx1 : dist x (c i) < δ / 2 := mem_ball.mp hx'.2
    have hy1 : dist y (c i) < δ / 2 := mem_ball.mp hy'.2
    linarith [dist_triangle_right x y (c i)]
  have hK'_eq_union : K' = ⋃ i : Fin N, B i := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨y, hy_mem, hxy⟩ := mem_iUnion₂.mp (ht hx)
      let i : Fin N := t.equivFin ⟨y, hy_mem⟩
      have hc_eq : c i = y := by
        dsimp only [c]
        exact congrArg Subtype.val (t.equivFin.symm_apply_apply ⟨y, hy_mem⟩)
      have hxV : x ∈ V i.1 := (h_mem i x).mpr (by rw [hc_eq]; exact ⟨hx, hxy⟩)
      have hxU : x ∈ ⋃ k : ℕ, disjointed V k := by
        rw [iUnion_disjointed]
        exact mem_iUnion.mpr ⟨i.1, hxV⟩
      obtain ⟨k, hk⟩ := mem_iUnion.mp hxU
      have hk_lt : k < N := by
        by_cases hk_lt : k < N
        · exact hk_lt
        · have hk_mem : x ∈ V k := disjointed_subset V k hk
          dsimp only [V] at hk_mem
          rw [dite_eq_right (fun h ↦ absurd h hk_lt)] at hk_mem
          exact False.elim hk_mem
      exact mem_iUnion.mpr ⟨⟨k, hk_lt⟩, hk⟩
    · exact iUnion_subset hB_sub_K'
  let I : Finset (Fin N) := Finset.univ.filter (fun i : Fin N ↦ 0 < μ (B i))
  have hI_ne : I.Nonempty := by
    by_contra hI_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hI_empty
    have hB_zero : ∀ i : Fin N, μ (B i) = 0 := by
      intro i
      by_contra hne
      have hi : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, pos_iff_ne_zero.mpr hne⟩
      simp [hI_empty] at hi
    have hK'_zero : μ K' = 0 := by
      rw [hK'_eq_union]
      exact measure_iUnion_null hB_zero
    exact hK'_pos.ne' hK'_zero
  set r' : ℕ := I.card
  have hr'_pos : 1 ≤ r' := Finset.card_pos.mpr hI_ne
  let idx : Fin r' → Fin N := fun k ↦ (I.equivFin.symm k).1
  have hidx_mem : ∀ k, idx k ∈ I := fun k ↦ (I.equivFin.symm k).2
  have hidx_inj : Function.Injective idx :=
    Subtype.val_injective.comp I.equivFin.symm.injective
  let m : ℕ := 1 + r'
  have hm : 2 ≤ m := by omega
  let F : Fin m → Set (EuclideanSpace ℝ (Fin n)) := fun j ↦
    if hj : j.1 = 0 then F₀ else B (idx ⟨j.1 - 1, by omega⟩)
  have hF_meas : ∀ j, MeasurableSet (F j) := fun j ↦ by
    dsimp only [F]
    split_ifs
    · exact hF₀_meas
    · exact hB_meas _
  have hF_sub : ∀ j, F j ⊆ K := fun j ↦ by
    dsimp only [F]
    split_ifs
    · exact hF₀_sub
    · exact (hB_sub_K' _).trans hK'_sub
  have hF_disj : Pairwise (Disjoint on F) := by
    intro i j hij
    dsimp only [Function.onFun, F]
    split_ifs with hi hj
    · exact absurd (Fin.ext (hi.trans hj.symm)) hij
    · exact Set.disjoint_left.mpr fun x hx₀ hxB ↦ (hB_sub_K' _ hxB).2 hx₀.2
    · exact Set.disjoint_left.mpr fun x hxB hx₀ ↦ (hB_sub_K' _ hxB).2 hx₀.2
    · apply hB_disj
      apply hidx_inj.ne
      intro h_eq
      apply hij
      ext
      have := congrArg Fin.val h_eq
      dsimp at this
      omega
  have hF_pos : ∀ j, 0 < μ (F j) := fun j ↦ by
    dsimp only [F]
    split_ifs
    · exact hF₀_pos
    · exact (Finset.mem_filter.mp (hidx_mem _)).2
  have hF_null : μ (K \ ⋃ j, F j) = 0 := by
    have hsub_null : K \ ⋃ j, F j ⊆ ⋃ i ∈ Finset.univ \ I, B i := by
      intro x ⟨hxK, hxU⟩
      have hx_not_F₀ : x ∉ F₀ := by
        intro h
        apply hxU (mem_iUnion.mpr ⟨⟨0, by omega⟩, ?_⟩)
        dsimp only [F]
        split_ifs with h0
        · exact h
        · exact absurd rfl h0
      have hxK' : x ∈ K' := ⟨hxK, fun hball ↦ hx_not_F₀ ⟨hxK, hball⟩⟩
      rw [hK'_eq_union] at hxK'
      obtain ⟨i, hi⟩ := mem_iUnion.mp hxK'
      refine mem_iUnion₂.mpr ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hiI ↦ ?_⟩, hi⟩
      let k : Fin r' := I.equivFin ⟨i, hiI⟩
      have hk_eq : idx k = i := by simp [idx, k]
      have hk_ne : k.1 + 1 ≠ 0 := Nat.succ_ne_zero _
      have hFk : F ⟨k.1 + 1, by omega⟩ = B (idx k) := by
        simp only [F, hk_ne, ↓reduceDIte]
        congr 2
      exact hxU (mem_iUnion.mpr ⟨⟨k.1 + 1, by omega⟩, hFk ▸ hk_eq ▸ hi⟩)
    refine measure_mono_null hsub_null ?_
    refine (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun i hi ↦ ?_
    have hi_not : ¬ (0 < μ (B i)) := by
      simpa [I] using (Finset.mem_sdiff.mp hi).2
    exact nonpos_iff_eq_zero.mp (not_lt.mp hi_not)
  have hF_ne : ∀ j, (F j).Nonempty :=
    fun j ↦ nonempty_of_measure_ne_zero (hF_pos j).ne'
  let P : Fin m → EuclideanSpace ℝ (Fin n) := fun j ↦
    if hj : j.1 = 0 then P₀ else (hF_ne j).some
  have hP_zero : P ⟨0, Nat.lt_of_lt_of_le Nat.two_pos hm⟩ = P₀ := by
    dsimp only [P]
    split_ifs
    · rfl
    · omega
  have hP_mem : ∀ j, P j ∈ F j := fun j ↦ by
    by_cases hj : j.1 = 0
    · have hPj : P j = P₀ := by dsimp only [P]; split_ifs; rfl
      have hFj : F j = F₀ := by dsimp only [F]; split_ifs; rfl
      rw [hPj, hFj]
      exact ⟨hP₀_K, mem_ball_self hr_pos⟩
    · have hPj : P j = (hF_ne j).some := by dsimp only [P]; split_ifs; rfl
      rw [hPj]
      exact (hF_ne j).some_mem
  have hP_inj : Function.Injective P := by
    intro i j hij
    by_contra hne
    exact Set.disjoint_left.mp (hF_disj hne) (hP_mem i) (hij ▸ hP_mem j)
  have hF_diam : ∀ j, ∀ x ∈ F j, ∀ y ∈ F j, dist x y ≤ δ := fun j x hx y hy ↦ by
    dsimp only [F] at hx hy
    split_ifs at hx hy
    · exact hF₀_diam x hx y hy
    · exact hB_diam _ x hx y hy
  exact ⟨m, hm, F, P, hP_zero, hF_meas, hF_sub, hF_disj, hF_null, hP_mem, hP_inj, hF_pos, hF_diam⟩

theorem exists_subseq_tendstoUniformlyOn_closure {n : ℕ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {r₀ : ℝ} (_hr₀ : 0 < r₀) {L : ℝ≥0}
    {ρ : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hρ_bd : ∀ k, ∀ x ∈ closure Ω, 0 ≤ ρ k x ∧ ρ k x ≤ r₀)
    (hρ_lip : ∀ k, LipschitzOnWith L (ρ k) (closure Ω)) :
    ∃ (ρ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      TendstoUniformlyOn (fun k ↦ ρ (φ k)) ρ₀ atTop (closure Ω) := by
  classical
  have : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hK : IsCompact (closure Ω) := isClosed_closure.isCompact
  have : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hK
  let f : ℕ → BoundedContinuousFunction (closure Ω) ℝ := fun k ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x : closure Ω ↦ ρ k x.1, (hρ_lip k).continuousOn.domRestrict⟩
  let A : Set (BoundedContinuousFunction (closure Ω) ℝ) := Set.range f
  have hA_range : ∀ (g : BoundedContinuousFunction (closure Ω) ℝ) (x : closure Ω),
      g ∈ A → g x ∈ Icc 0 r₀ := by
    rintro _ x ⟨k, rfl⟩
    exact hρ_bd k x.1 x.2
  have hA_equi : Equicontinuous ((↑) : A → closure Ω → ℝ) := by
    refine Metric.equicontinuous_of_continuity_modulus (fun t ↦ (L : ℝ) * t) ?_ _ ?_
    · have htend : Tendsto (fun t : ℝ ↦ (L : ℝ) * t) (𝓝 0) (𝓝 ((L : ℝ) * 0)) :=
        continuous_const.mul continuous_id |>.tendsto 0
      simpa using htend
    · rintro x y ⟨_, k, rfl⟩
      change dist (ρ k x.1) (ρ k y.1) ≤ (L : ℝ) * dist x.1 y.1
      exact (hρ_lip k).dist_le_mul x.1 x.2 y.1 y.2
  have hcomp : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli (Icc 0 r₀) isCompact_Icc A hA_range hA_equi
  obtain ⟨g, -, φ, hφ_mono, hφ_lim⟩ :=
    hcomp.isSeqCompact (fun k ↦ subset_closure ⟨k, rfl⟩)
  have h_unif : TendstoUniformly (fun k (x : closure Ω) ↦ f (φ k) x) g atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hφ_lim
  let ρ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun x ↦
    if hx : x ∈ closure Ω then g ⟨x, hx⟩ else 0
  refine ⟨ρ₀, φ, hφ_mono, Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
  filter_upwards [Metric.tendstoUniformly_iff.mp h_unif ε hε] with k hk x hx
  have hρ₀_eq : ρ₀ x = g ⟨x, hx⟩ := by
    dsimp only [ρ₀]
    split_ifs
    rfl
  have hf_eq : f (φ k) ⟨x, hx⟩ = ρ (φ k) x := rfl
  rw [hρ₀_eq, ← hf_eq]
  exact hk ⟨x, hx⟩

theorem measure_le_of_discrete_approx {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    {P₀ : EuclideanSpace ℝ (Fin n)} (_hP₀ : P₀ ∈ K)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ_fin : μ K ≠ ⊤)
    {ν : ℕ → Measure (EuclideanSpace ℝ (Fin n))}
    (hν_fin : ∀ l, IsFiniteMeasure (ν l))
    (hν_conc : ∀ l, ν l Kᶜ = 0)
    {M : ℝ} (hν_bdd : ∀ l, (ν l univ).toReal ≤ M)
    {ν₀ : Measure (EuclideanSpace ℝ (Fin n))}
    (hν₀_fin : IsFiniteMeasure ν₀) (_hν₀_conc : ν₀ Kᶜ = 0)
    {m : ℕ → ℕ} [∀ l, NeZero (m l)]
    {F : ∀ l, Fin (m l) → Set (EuclideanSpace ℝ (Fin n))}
    {P : ∀ l, Fin (m l) → EuclideanSpace ℝ (Fin n)}
    {δ : ℕ → ℝ} (_hδ_pos : ∀ l, 0 < δ l) (hδ_lim : Tendsto δ atTop (𝓝 0))
    (hF_meas : ∀ l j, MeasurableSet (F l j))
    (hF_sub : ∀ l j, F l j ⊆ K)
    (hF_disj : ∀ l, Pairwise (Disjoint on F l))
    (hF_null : ∀ l, μ (K \ ⋃ j, F l j) = 0)
    (hP_mem : ∀ l j, P l j ∈ F l j)
    (_hP₀_eq : ∀ l, P l 0 = P₀)
    (hF_diam : ∀ l j, ∀ x ∈ F l j, ∀ y ∈ F l j, dist x y ≤ δ l)
    (h_ge : ∀ l (S : Set (EuclideanSpace ℝ (Fin n))), S ⊆ K → MeasurableSet S →
      (∑ j : Fin (m l), @ite ℝ (P l j ∈ S) (Classical.propDecidable _)
        (μ (F l j)).toReal 0) ≤ (ν l S).toReal)
    (h_eq_off : ∀ l (S : Set (EuclideanSpace ℝ (Fin n))), S ⊆ K → MeasurableSet S → P₀ ∉ S →
      (ν l S).toReal = ∑ j : Fin (m l), @ite ℝ (P l j ∈ S) (Classical.propDecidable _)
        (μ (F l j)).toReal 0)
    (h_limsup : ∀ C : Set (EuclideanSpace ℝ (Fin n)), IsCompact C → C ⊆ K →
      limsup (fun l ↦ (ν l C).toReal) atTop ≤ (ν₀ C).toReal)
    (h_liminf : ∀ G : Set (EuclideanSpace ℝ (Fin n)), IsOpen G →
      (ν₀ G).toReal ≤ liminf (fun l ↦ (ν l G).toReal) atTop) :
    (∀ ω : Set (EuclideanSpace ℝ (Fin n)), ω ⊆ K → MeasurableSet ω →
      (μ ω).toReal ≤ (ν₀ ω).toReal) ∧
    (∀ ω : Set (EuclideanSpace ℝ (Fin n)), ω ⊆ K → MeasurableSet ω → P₀ ∉ ω →
      (ν₀ ω).toReal = (μ ω).toReal) := by
  classical
  have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
  let μK : Measure (EuclideanSpace ℝ (Fin n)) := μ.restrict K
  have hμK_fin : IsFiniteMeasure μK := ⟨by simp [μK, hμ_fin.lt_top]⟩
  have hμK_eq : ∀ s, s ⊆ K → μK s = μ s := fun s hs ↦ by
    rw [Measure.restrict_apply' hK_meas, inter_eq_self_of_subset_left hs]
  have hν_inter : ∀ l S, ν l (S ∩ K) = ν l S := fun l S ↦ by
    have h0 : ν l (S \ K) = 0 := measure_mono_null (fun _ hx ↦ hx.2) (hν_conc l)
    rw [← measure_inter_add_sdiff S hK_meas (μ := ν l), h0, add_zero]
  have hstepA : ∀ (C G : Set (EuclideanSpace ℝ (Fin n))),
      IsCompact C → C ⊆ K → IsOpen G → C ⊆ G → (μ C).toReal ≤ (ν₀ G).toReal := by
    intro C G hCc hCK hGo hCG
    obtain ⟨r, hr_pos, hr_sub⟩ := hCc.exists_thickening_subset_open hGo hCG
    set ε : ℝ := r / 2
    have hε_pos : 0 < ε := half_pos hr_pos
    have hcth_sub : cthickening ε C ⊆ G :=
      (cthickening_subset_thickening' hr_pos (half_lt_self hr_pos) C).trans hr_sub
    let C' : Set (EuclideanSpace ℝ (Fin n)) := cthickening ε C ∩ K
    have hC'_comp : IsCompact C' :=
      hK.of_isClosed_subset (isClosed_cthickening.inter hK.isClosed) inter_subset_right
    have hC'_meas : MeasurableSet C' := hC'_comp.isClosed.measurableSet
    have hC'_G : C' ⊆ G := inter_subset_left.trans hcth_sub
    have hev : ∀ᶠ l in (atTop : Filter ℕ), (μ C).toReal ≤ (ν l C').toReal := by
      filter_upwards [hδ_lim.eventually (eventually_lt_nhds hε_pos)] with l hl
      let J : Finset (Fin (m l)) := Finset.univ.filter (fun j ↦ P l j ∈ C')
      have hC_cov : C ⊆ (K \ ⋃ j, F l j) ∪ ⋃ j ∈ J, F l j := by
        intro x hxC
        by_cases hxU : x ∈ ⋃ j, F l j
        · refine Or.inr ?_
          obtain ⟨j, hxj⟩ := mem_iUnion.mp hxU
          have hdist : dist (P l j) x ≤ ε :=
            (hF_diam l j (P l j) (hP_mem l j) x hxj).trans hl.le
          have hP_C' : P l j ∈ C' :=
            ⟨mem_cthickening_of_dist_le (P l j) x ε C hxC hdist, hF_sub l j (hP_mem l j)⟩
          exact mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP_C'⟩, hxj⟩
        · exact Or.inl ⟨hCK hxC, hxU⟩
      have hμC_le : μ C ≤ ∑ j ∈ J, μ (F l j) := by
        calc μ C ≤ μ ((K \ ⋃ j, F l j) ∪ ⋃ j ∈ J, F l j) := measure_mono hC_cov
          _ ≤ μ (K \ ⋃ j, F l j) + μ (⋃ j ∈ J, F l j) := measure_union_le _ _
          _ = ∑ j ∈ J, μ (F l j) := by
            rw [hF_null l, zero_add, measure_biUnion_finset]
            · exact (hF_disj l).set_pairwise _
            · exact fun j _ ↦ hF_meas l j
      have hμ_fin_J : ∀ j ∈ J, μ (F l j) ≠ ⊤ := fun j _ ↦
        ne_top_of_le_ne_top hμ_fin (measure_mono (hF_sub l j))
      have htoReal : (μ C).toReal ≤
          ∑ j : Fin (m l), @ite ℝ (P l j ∈ C') (Classical.propDecidable _)
            (μ (F l j)).toReal 0 := by
        have h1 := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hμ_fin_J) hμC_le
        rw [ENNReal.toReal_sum hμ_fin_J, Finset.sum_filter] at h1
        refine h1.trans_eq ?_
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : P l j ∈ C' <;> simp [hj]
      exact htoReal.trans (h_ge l C' inter_subset_right hC'_meas)
    have hbdd : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) (fun l : ℕ ↦ (ν l C').toReal) :=
      Filter.isBoundedUnder_of_eventually_le (a := M) (Eventually.of_forall fun l ↦
        (ENNReal.toReal_mono (measure_ne_top (ν l) univ) (measure_mono (subset_univ _))).trans
          (hν_bdd l))
    have hlim : (μ C).toReal ≤ limsup (fun l ↦ (ν l C').toReal) atTop :=
      Filter.le_limsup_of_frequently_le hev.frequently hbdd
    exact (hlim.trans (h_limsup C' hC'_comp inter_subset_right)).trans
      (ENNReal.toReal_mono (measure_ne_top ν₀ G) (measure_mono hC'_G))
  have hstepB : ∀ ω : Set (EuclideanSpace ℝ (Fin n)),
      ω ⊆ K → MeasurableSet ω → (μ ω).toReal ≤ (ν₀ ω).toReal := by
    intro ω hωK hω_meas
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hε2 : 0 < ε / 2 := half_pos hε
    have hε'_ne : ENNReal.ofReal (ε / 2) ≠ 0 := ENNReal.ofReal_pos.mpr hε2 |>.ne'
    obtain ⟨C, hCω, hCc, hμC⟩ :=
      hω_meas.exists_isCompact_lt_add (μ := μK) (measure_ne_top μK ω) hε'_ne
    obtain ⟨G, hωG, hGo, hνG⟩ :=
      ω.exists_isOpen_lt_add (μ := ν₀) (measure_ne_top ν₀ ω) hε'_ne
    have hμC' : (μ ω).toReal ≤ (μ C).toReal + ε / 2 := by
      have h1 : μ ω ≤ μ C + ENNReal.ofReal (ε / 2) := by
        simpa [hμK_eq ω hωK, hμK_eq C (hCω.trans hωK)] using hμC.le
      have h2 := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top hμ_fin (measure_mono (hCω.trans hωK)),
          ENNReal.ofReal_ne_top⟩) h1
      rwa [ENNReal.toReal_add (ne_top_of_le_ne_top hμ_fin (measure_mono (hCω.trans hωK)))
        ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε2.le] at h2
    have hνG' : (ν₀ G).toReal ≤ (ν₀ ω).toReal + ε / 2 := by
      have h2 := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν₀ ω, ENNReal.ofReal_ne_top⟩) hνG.le
      rwa [ENNReal.toReal_add (measure_ne_top ν₀ ω) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hε2.le] at h2
    have hCG := hstepA C G hCc (hCω.trans hωK) hGo (hCω.trans hωG)
    linarith
  refine ⟨hstepB, fun ω hωK hω_meas hP₀_not ↦ le_antisymm ?_ (hstepB ω hωK hω_meas)⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hε2 : 0 < ε / 2 := half_pos hε
  have hε'_ne : ENNReal.ofReal (ε / 2) ≠ 0 := ENNReal.ofReal_pos.mpr hε2 |>.ne'
  obtain ⟨C, hCω, hCc, hνC⟩ :=
    hω_meas.exists_isCompact_lt_add (μ := ν₀) (measure_ne_top ν₀ ω) hε'_ne
  obtain ⟨U, hωU, hUo, hμU⟩ :=
    ω.exists_isOpen_lt_add (μ := μK) (measure_ne_top μK ω) hε'_ne
  have hC_sub : C ⊆ U \ {P₀} := fun x hxC ↦
    ⟨hωU (hCω hxC), fun hxP ↦ hP₀_not (hxP ▸ hCω hxC)⟩
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    hCc.exists_thickening_subset_open (hUo.sdiff isClosed_singleton) hC_sub
  let W : Set (EuclideanSpace ℝ (Fin n)) := thickening (r / 2) C
  have hWo : IsOpen W := isOpen_thickening
  have hCW : C ⊆ W := self_subset_thickening (half_pos hr_pos) C
  have hW_sub : W ⊆ U \ {P₀} :=
    (thickening_mono (half_le_self hr_pos.le) C).trans hr_sub
  have hP₀_W : P₀ ∉ W := fun h ↦ (hW_sub h).2 rfl
  have hev_off : ∀ᶠ l in (atTop : Filter ℕ), (ν l W).toReal ≤ (μ (U ∩ K)).toReal := by
    filter_upwards [hδ_lim.eventually (eventually_lt_nhds (half_pos hr_pos))] with l hl
    have hW_eq : (ν l W).toReal = (ν l (W ∩ K)).toReal := by
      rw [hν_inter l W]
    have hP₀_WK : P₀ ∉ W ∩ K := fun h ↦ hP₀_W h.1
    have heq_l :=
      h_eq_off l (W ∩ K) inter_subset_right (hWo.measurableSet.inter hK_meas) hP₀_WK
    let J : Finset (Fin (m l)) := Finset.univ.filter (fun j ↦ P l j ∈ W ∩ K)
    have hsum_eq :
        (∑ j ∈ J, (μ (F l j)).toReal) =
          ∑ j : Fin (m l), @ite ℝ (P l j ∈ W ∩ K) (Classical.propDecidable _)
            (μ (F l j)).toReal 0 := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : P l j ∈ W ∩ K <;> simp [hj]
    rw [hW_eq, heq_l, ← hsum_eq]
    have hJ_sub : ⋃ j ∈ J, F l j ⊆ U ∩ K := by
      refine iUnion₂_subset fun j hj x hx ↦ ?_
      have hjP : P l j ∈ W := ((Finset.mem_filter.mp hj).2).1
      obtain ⟨c, hcC, hPc⟩ := mem_thickening_iff.mp hjP
      have hdist : dist x c < r := by
        have h1 : dist x (P l j) ≤ δ l := hF_diam l j x hx (P l j) (hP_mem l j)
        linarith [dist_triangle x (P l j) c]
      have hxU : x ∈ U := (hr_sub (mem_thickening_iff.mpr ⟨c, hcC, hdist⟩)).1
      exact ⟨hxU, hF_sub l j hx⟩
    have hμ_sum_le : ∑ j ∈ J, μ (F l j) ≤ μ (U ∩ K) := by
      rw [← measure_biUnion_finset ((hF_disj l).set_pairwise _) (fun j _ ↦ hF_meas l j)]
      exact measure_mono hJ_sub
    have hμ_fin_J : ∀ j ∈ J, μ (F l j) ≠ ⊤ := fun j _ ↦
      ne_top_of_le_ne_top hμ_fin (measure_mono (hF_sub l j))
    have h1 := ENNReal.toReal_mono
      (ne_top_of_le_ne_top hμ_fin (measure_mono inter_subset_right)) hμ_sum_le
    rwa [ENNReal.toReal_sum hμ_fin_J] at h1
  have hlim_inf : (ν₀ C).toReal ≤ (μ (U ∩ K)).toReal := by
    have hC_W : (ν₀ C).toReal ≤ (ν₀ W).toReal :=
      ENNReal.toReal_mono (measure_ne_top ν₀ W) (measure_mono hCW)
    have h_bdd : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) (fun l : ℕ ↦ (ν l W).toReal) :=
      Filter.isBoundedUnder_of_eventually_ge (a := (0 : ℝ))
        (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    have h_inf := Filter.liminf_le_of_frequently_le hev_off.frequently h_bdd
    exact hC_W.trans ((h_liminf W hWo).trans h_inf)
  have hνC' : (ν₀ ω).toReal ≤ (ν₀ C).toReal + ε / 2 := by
    have h2 := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν₀ C, ENNReal.ofReal_ne_top⟩) hνC.le
    rwa [ENNReal.toReal_add (measure_ne_top ν₀ C) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hε2.le] at h2
  have hμU' : (μ (U ∩ K)).toReal ≤ (μ ω).toReal + ε / 2 := by
    have h1 : μ (U ∩ K) ≤ μ ω + ENNReal.ofReal (ε / 2) := by
      have hu : μK U = μ (U ∩ K) := Measure.restrict_apply' hK_meas
      simpa [hu, hμK_eq ω hωK] using hμU.le
    have h2 := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top hμ_fin (measure_mono hωK),
        ENNReal.ofReal_ne_top⟩) h1
    rwa [ENNReal.toReal_add (ne_top_of_le_ne_top hμ_fin (measure_mono hωK))
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε2.le] at h2
  linarith

end

end Papers.arxiv_2603_10483
