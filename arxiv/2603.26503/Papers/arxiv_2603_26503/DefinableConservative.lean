module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Bolte, Edouard Pauwels, Cheik
   Traoré, "The adjoint state method for parametric definable optimization without smoothness
   or uniqueness", arXiv:2603.26503, https://arxiv.org/abs/2603.26503. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_26503.Defs

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Conservative Set-Valued Fields Calculus

Establishes the equivalence between `IsPaperConservativeField` and `ODE.IsConservativeField` under
local Lipschitz and Marchaud regularity hypotheses, the chain rule along locally Lipschitz curves,
and convex-hull stability of conservative set-valued fields for `arXiv:2603.26503` (2026-04-22
snapshot) under standard Lean axioms.

## Main declarations

- `isCompact_of_isLocallyBounded_hasClosedGraph`, `IsLocallyBoundedMap.convexHull`,
  `HasClosedGraphMap.convexHull`, `hasClosedGraphMap_isClosed_apply`, `mem_convexHull_fin_iff`:
  compactness and convex-hull stability of locally bounded graph-closed set-valued maps.
- `isPaperConservativeField_iff_ode`: equivalence between `IsPaperConservativeField` and
  `ODE.IsConservativeField` combined with local Lipschitz continuity and Marchaud hypotheses.
- `IsPaperConservativeField.ae_hasDerivAt_comp_locallyLipschitz`: chain rule along locally
  Lipschitz curves in finite-dimensional Euclidean spaces.
- `IsPaperConservativeField.convexHull`: pointwise convex-hull stability of conservativity.

## Source correspondence

- `paper.tex` (`arXiv:2603.26503`, 2026-04-22 snapshot):
  - Definition 3.2 (`paper.tex:603–608`), Theorem 2.4 (`paper.tex:471–480`, locally Lipschitz
    chain rule).
-/

public section

open Filter MeasureTheory Metric Set
open scoped Topology InnerProductSpace ContDiff BigOperators Pointwise NNReal ENNReal

namespace Papers.arxiv_2603_26503

section ConservativeCalculus

private lemma tendsto_sum_finset {α β M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {l : Filter α} {s : Finset β} {f : β → α → M} {g : β → M}
    (hf : ∀ b ∈ s, Tendsto (f b) l (𝓝 (g b))) :
    Tendsto (fun a ↦ ∑ b ∈ s, f b a) l (𝓝 (∑ b ∈ s, g b)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert b₀ s hb₀ ih =>
    simp_rw [Finset.sum_insert hb₀]
    exact (hf b₀ (Finset.mem_insert_self b₀ s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Pointwise values of a closed-graph set-valued map are closed. -/
theorem hasClosedGraphMap_isClosed_apply {E F : Type*} [TopologicalSpace E]
    [TopologicalSpace F] {D : E → Set F} (hD : HasClosedGraphMap D) (x : E) :
    IsClosed (D x) := by
  rw [hasClosedGraphMap_iff] at hD
  exact hD.preimage (continuous_const.prodMk continuous_id)

private lemma isLocallyBoundedMap_isBounded_apply {E F : Type*} [TopologicalSpace E]
    [NormedAddCommGroup F] {D : E → Set F} (hD : IsLocallyBoundedMap D) (x : E) :
    Bornology.IsBounded (D x) := by
  rw [isLocallyBoundedMap_iff] at hD
  obtain ⟨U, hU, M, _, hM⟩ := hD x
  exact isBounded_iff_forall_norm_le.mpr ⟨M, fun v hv ↦ hM x (mem_of_mem_nhds hU) v hv⟩

/-- Pointwise compactness of a locally bounded graph-closed set-valued map into a proper space. -/
theorem isCompact_of_isLocallyBounded_hasClosedGraph {E F : Type*} [TopologicalSpace E]
    [NormedAddCommGroup F] [ProperSpace F] {D : E → Set F}
    (hbdd : IsLocallyBoundedMap D) (hclosed : HasClosedGraphMap D) (x : E) :
    IsCompact (D x) :=
  Metric.isCompact_of_isClosed_isBounded (hasClosedGraphMap_isClosed_apply hclosed x)
    (isLocallyBoundedMap_isBounded_apply hbdd x)

/-- Pointwise convex hull preserves `IsLocallyBoundedMap`. -/
theorem IsLocallyBoundedMap.convexHull {E F : Type*} [TopologicalSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {D : E → Set F}
    (hD : IsLocallyBoundedMap D) :
    IsLocallyBoundedMap (fun x ↦ _root_.convexHull ℝ (D x)) := by
  rw [isLocallyBoundedMap_iff] at hD ⊢
  intro x
  obtain ⟨U, hU, M, hM0, hM⟩ := hD x
  refine ⟨U, hU, M, hM0, fun y hy v hv ↦ ?_⟩
  have hsub : _root_.convexHull ℝ (D y) ⊆ closedBall (0 : F) M :=
    convexHull_min (fun w hw ↦ by simpa using hM y hy w hw) (convex_closedBall (0 : F) M)
  simpa using hsub hv

/-- Carathéodory finite convex-combination characterization of `convexHull ℝ S`. -/
theorem mem_convexHull_fin_iff {F : Type*} [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ F] (S : Set F) (y : F) :
    y ∈ _root_.convexHull ℝ S ↔
      ∃ (w : Fin (Module.finrank ℝ F + 1) → ℝ) (v : Fin (Module.finrank ℝ F + 1) → F),
        (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧ (∀ k, w k = 0 ∨ v k ∈ S) ∧
          y = ∑ k, w k • v k := by
  classical
  constructor
  · intro hy
    obtain ⟨ι, _, z, w₀, hzS, haff, hw_pos, hw_sum, hw_eq⟩ :=
      eq_pos_convex_span_of_mem_convexHull hy
    have hne_ι : Nonempty ι := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      have : (∑ i : ι, w₀ i) = 0 := Finset.sum_eq_zero fun i _ ↦ hempty.elim i
      linarith
    have hcard : Fintype.card ι ≤ Module.finrank ℝ F + 1 := by
      rw [← haff.finrank_vectorSpan_add_one]
      exact Nat.add_le_add_right (Submodule.finrank_le _) 1
    let emb : ι ↪ Fin (Module.finrank ℝ F + 1) :=
      (Fintype.equivFin ι).toEmbedding.trans (Fin.castLEEmb hcard)
    let w : Fin (Module.finrank ℝ F + 1) → ℝ := fun k ↦
      if h : ∃ i : ι, emb i = k then w₀ h.choose else 0
    let v : Fin (Module.finrank ℝ F + 1) → F := fun k ↦
      if h : ∃ i : ι, emb i = k then z h.choose else 0
    have hw_emb : ∀ i : ι, w (emb i) = w₀ i := fun i ↦ by
      have hex : ∃ j : ι, emb j = emb i := ⟨i, rfl⟩
      simp only [w, hex, ↓reduceDIte, emb.injective hex.choose_spec]
    have hv_emb : ∀ i : ι, v (emb i) = z i := fun i ↦ by
      have hex : ∃ j : ι, emb j = emb i := ⟨i, rfl⟩
      simp only [v, hex, ↓reduceDIte, emb.injective hex.choose_spec]
    refine ⟨w, v, fun k ↦ ?_, ?_, fun k ↦ ?_, ?_⟩
    · dsimp only [w]
      split_ifs with h
      · exact (hw_pos h.choose).le
      · exact le_rfl
    · have hsum_map : ∑ k ∈ Finset.univ.map emb, w k = ∑ i : ι, w₀ i := by
        rw [Finset.sum_map]
        exact Finset.sum_congr rfl fun i _ ↦ hw_emb i
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb)), hsum_map, hw_sum]
      intro k _ hk
      rw [Finset.mem_map] at hk
      have hnot : ¬ ∃ i : ι, emb i = k := fun ⟨i, hi⟩ ↦ hk ⟨i, Finset.mem_univ i, hi⟩
      simp [w, hnot]
    · dsimp only [w, v]
      split_ifs with h
      · exact Or.inr (hzS ⟨h.choose, rfl⟩)
      · exact Or.inl rfl
    · have hsum_map : ∑ k ∈ Finset.univ.map emb, w k • v k = ∑ i : ι, w₀ i • z i := by
        rw [Finset.sum_map]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hw_emb i, hv_emb i]
      rw [← hw_eq, ← hsum_map,
        Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
      intro k _ hk
      rw [Finset.mem_map] at hk
      have hnot : ¬ ∃ i : ι, emb i = k := fun ⟨i, hi⟩ ↦ hk ⟨i, Finset.mem_univ i, hi⟩
      simp [w, hnot]
  · rintro ⟨w, v, hw_nn, hw_sum, hvS, rfl⟩
    let t : Finset (Fin (Module.finrank ℝ F + 1)) := Finset.univ.filter (fun k ↦ w k ≠ 0)
    have hsum_t : ∑ k ∈ t, w k = 1 := by
      rw [← hw_sum, Finset.sum_subset (Finset.subset_univ t)]
      intro k _ hk
      simpa [t] using hk
    have hmem_t : ∀ k ∈ t, v k ∈ _root_.convexHull ℝ S := fun k hk ↦ by
      have hne : w k ≠ 0 := (Finset.mem_filter.mp hk).2
      rcases hvS k with h0 | hmem
      · exact absurd h0 hne
      · exact subset_convexHull ℝ S hmem
    have heq_t : ∑ k, w k • v k = ∑ k ∈ t, w k • v k := by
      symm
      refine Finset.sum_subset (Finset.subset_univ t) fun k _ hk ↦ ?_
      have h0 : w k = 0 := by simpa [t] using hk
      simp [h0]
    rw [heq_t]
    exact (convex_convexHull ℝ S).sum_mem (fun k _ ↦ hw_nn k) hsum_t hmem_t

/-- In finite dimensions, pointwise convex hull preserves `HasClosedGraphMap` for locally bounded
nonempty-valued maps. -/
theorem HasClosedGraphMap.convexHull {E F : Type*} [TopologicalSpace E] [FirstCountableTopology E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {D : E → Set F}
    (hbdd : IsLocallyBoundedMap D) (hclosed : HasClosedGraphMap D)
    (hne : ∀ x : E, (D x).Nonempty) :
    HasClosedGraphMap (fun x ↦ _root_.convexHull ℝ (D x)) := by
  rw [hasClosedGraphMap_iff] at hclosed ⊢
  rw [← isSeqClosed_iff_isClosed]
  intro p q hp hlim
  rw [Prod.tendsto_iff] at hlim
  obtain ⟨hx, hy⟩ := hlim
  rw [isLocallyBoundedMap_iff] at hbdd
  obtain ⟨U, hU, M, _, hM⟩ := hbdd q.1
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hx.eventually hU)
  let d := Module.finrank ℝ F
  have hcar : ∀ n : ℕ, ∃ (w : Fin (d + 1) → ℝ) (v : Fin (d + 1) → F),
      (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧ (∀ k, v k ∈ D (p (n + N)).1) ∧
        (p (n + N)).2 = ∑ k, w k • v k := by
    intro n
    obtain ⟨w, v, hw_nn, hw_sum, hv_or, heq⟩ :=
      (mem_convexHull_fin_iff (D (p (n + N)).1) (p (n + N)).2).mp (hp (n + N))
    obtain ⟨v₀, hv₀⟩ := hne (p (n + N)).1
    let v' : Fin (d + 1) → F := fun k ↦ if w k = 0 then v₀ else v k
    refine ⟨w, v', hw_nn, hw_sum, fun k ↦ ?_, ?_⟩
    · dsimp only [v']
      split_ifs with h0
      · exact hv₀
      · exact (hv_or k).resolve_left h0
    · rw [heq]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [v']
      split_ifs with h0
      · simp [h0]
      · rfl
  choose wSeq vSeq hw_nn hw_sum hv_mem hv_eq using hcar
  let K_w : Set (Fin (d + 1) → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
  let K_v : Set (Fin (d + 1) → F) := Set.pi Set.univ fun _ ↦ closedBall (0 : F) M
  have hKw : IsCompact K_w := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hKv : IsCompact K_v := isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : F) M
  have hmem_K : ∀ n : ℕ, (wSeq n, vSeq n) ∈ K_w ×ˢ K_v := by
    intro n
    refine ⟨fun k _ ↦ ⟨hw_nn n k, ?_⟩, fun k _ ↦ ?_⟩
    · have hle : wSeq n k ≤ ∑ i, wSeq n i :=
        Finset.single_le_sum (fun i _ ↦ hw_nn n i) (Finset.mem_univ k)
      linarith [hw_sum n]
    · have hxU : (p (n + N)).1 ∈ U := hN (n + N) (Nat.le_add_left N n)
      simpa using hM (p (n + N)).1 hxU (vSeq n k) (hv_mem n k)
  obtain ⟨⟨wLim, vLim⟩, _, φ, hφ_mono, hφ_lim⟩ :=
    (hKw.prod hKv).tendsto_subseq hmem_K
  rw [Prod.tendsto_iff, tendsto_pi_nhds, tendsto_pi_nhds] at hφ_lim
  obtain ⟨hw_lim, hv_lim⟩ := hφ_lim
  have hwLim_nn : ∀ k, 0 ≤ wLim k := fun k ↦
    ge_of_tendsto (hw_lim k) (Eventually.of_forall fun n ↦ hw_nn (φ n) k)
  have hwLim_sum : ∑ k, wLim k = 1 := by
    have hsum_lim : Tendsto (fun n ↦ ∑ k, wSeq (φ n) k) atTop (𝓝 (∑ k, wLim k)) :=
      tendsto_sum_finset fun k _ ↦ hw_lim k
    exact tendsto_nhds_unique hsum_lim (by simp_rw [hw_sum]; exact tendsto_const_nhds)
  have hvLim_mem : ∀ k, vLim k ∈ D q.1 := fun k ↦ by
    have hx_sub : Tendsto (fun n ↦ (p (φ n + N)).1) atTop (𝓝 q.1) :=
      hx.comp (tendsto_add_atTop_nat N |>.comp hφ_mono.tendsto_atTop)
    exact hclosed.mem_of_tendsto (hx_sub.prodMk_nhds (hv_lim k))
      (Eventually.of_forall fun n ↦ hv_mem (φ n) k)
  have hy_eq : q.2 = ∑ k, wLim k • vLim k := by
    have hy_sub : Tendsto (fun n ↦ (p (φ n + N)).2) atTop (𝓝 q.2) :=
      hy.comp (tendsto_add_atTop_nat N |>.comp hφ_mono.tendsto_atTop)
    have hcomb_lim : Tendsto (fun n ↦ ∑ k, wSeq (φ n) k • vSeq (φ n) k) atTop
        (𝓝 (∑ k, wLim k • vLim k)) :=
      tendsto_sum_finset fun k _ ↦ (hw_lim k).smul (hv_lim k)
    simp_rw [← hv_eq] at hcomb_lim
    exact tendsto_nhds_unique hy_sub hcomb_lim
  change q.2 ∈ _root_.convexHull ℝ (D q.1)
  rw [mem_convexHull_fin_iff]
  exact ⟨wLim, vLim, hwLim_nn, hwLim_sum, fun k ↦ Or.inr (hvLim_mem k), hy_eq⟩

private lemma exists_lipschitzOnWith_of_locallyLipschitz {E F : Type*} [MetricSpace E]
    [MetricSpace F] {f : E → F} (hf : LocallyLipschitz f) {K : Set E} (hK : IsCompact K) :
    ∃ L : ℝ≥0, LipschitzOnWith L f K := by
  by_contra hnot
  push Not at hnot
  have hex : ∀ n : ℕ, ∃ p : E × E, p ∈ K ×ˢ K ∧ (n : ℝ) * dist p.1 p.2 < dist (f p.1) (f p.2) := by
    intro n
    have hn := hnot n
    rw [lipschitzOnWith_iff_dist_le_mul] at hn
    push Not at hn
    obtain ⟨x, hx, y, hy, hlt⟩ := hn
    exact ⟨(x, y), ⟨hx, hy⟩, by simpa using hlt⟩
  choose p hp_mem hp_gt using hex
  obtain ⟨⟨x₀, y₀⟩, ⟨_, _⟩, φ, hφ, hlim⟩ := (hK.prod hK).tendsto_subseq hp_mem
  rw [Prod.tendsto_iff] at hlim
  obtain ⟨hx_lim, hy_lim⟩ := hlim
  by_cases hxy : x₀ = y₀
  · subst hxy
    obtain ⟨L₀, U, hU, hL₀⟩ := hf x₀
    rw [lipschitzOnWith_iff_dist_le_mul] at hL₀
    have hev : ∀ᶠ k in atTop, (p (φ k)).1 ∈ U ∧ (p (φ k)).2 ∈ U ∧ (L₀ : ℝ) ≤ φ k := by
      filter_upwards [hx_lim.eventually hU, hy_lim.eventually hU,
        hφ.tendsto_atTop.eventually_ge_atTop ⌈(L₀ : ℝ)⌉₊] with k hk1 hk2 hk3
      exact ⟨hk1, hk2, (Nat.le_ceil _).trans (by exact_mod_cast hk3)⟩
    obtain ⟨k, hk1, hk2, hk3⟩ := hev.exists
    have hle := hL₀ (p (φ k)).1 hk1 (p (φ k)).2 hk2
    have hmul : (L₀ : ℝ) * dist (p (φ k)).1 (p (φ k)).2 ≤
        (φ k : ℝ) * dist (p (φ k)).1 (p (φ k)).2 :=
      mul_le_mul_of_nonneg_right hk3 dist_nonneg
    linarith [hp_gt (φ k)]
  · have hd_pos : 0 < dist x₀ y₀ := dist_pos.mpr hxy
    have hd_lim : Tendsto (fun k ↦ dist (p (φ k)).1 (p (φ k)).2) atTop (𝓝 (dist x₀ y₀)) :=
      hx_lim.dist hy_lim
    have hfd_lim : Tendsto (fun k ↦ dist (f (p (φ k)).1) (f (p (φ k)).2)) atTop
        (𝓝 (dist (f x₀) (f y₀))) :=
      (hf.continuous.tendsto x₀ |>.comp hx_lim).dist (hf.continuous.tendsto y₀ |>.comp hy_lim)
    have hev1 : ∀ᶠ k in atTop, dist x₀ y₀ / 2 ≤ dist (p (φ k)).1 (p (φ k)).2 :=
      hd_lim.eventually (Ici_mem_nhds (half_lt_self hd_pos))
    have hev2 : ∀ᶠ k in atTop, dist (f (p (φ k)).1) (f (p (φ k)).2) ≤ dist (f x₀) (f y₀) + 1 :=
      hfd_lim.eventually (Iic_mem_nhds (lt_add_one _))
    let N₀ : ℕ := ⌈(dist (f x₀) (f y₀) + 2) / (dist x₀ y₀ / 2)⌉₊
    have hev3 : ∀ᶠ k in atTop, N₀ ≤ φ k := hφ.tendsto_atTop.eventually_ge_atTop N₀
    obtain ⟨k, hk1, hk2, hk3⟩ := (hev1.and (hev2.and hev3)).exists
    have hN₀ : (dist (f x₀) (f y₀) + 2) / (dist x₀ y₀ / 2) ≤ (φ k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hk3)
    have hge : dist (f x₀) (f y₀) + 2 ≤ (φ k : ℝ) * (dist x₀ y₀ / 2) :=
      (div_le_iff₀ (half_pos hd_pos)).mp hN₀
    have hge2 : (φ k : ℝ) * (dist x₀ y₀ / 2) ≤ (φ k : ℝ) * dist (p (φ k)).1 (p (φ k)).2 :=
      mul_le_mul_of_nonneg_left hk1 (Nat.cast_nonneg _)
    linarith [hp_gt (φ k)]

/-- Equivalence between `IsPaperConservativeField` and `ODE.IsConservativeField` combined with
local Lipschitz continuity and set-valued regularity on finite-dimensional real inner product
spaces (Definition 3.2, `paper.tex:603–608`). -/
theorem isPaperConservativeField_iff_ode {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ} {D : E → Set E} :
    IsPaperConservativeField f D ↔
      LocallyLipschitz f ∧ IsLocallyBoundedMap D ∧ HasClosedGraphMap D ∧
        (∀ x : E, (D x).Nonempty) ∧ ODE.IsConservativeField f D := by
  rw [isPaperConservativeField_iff, ODE.isConservativeField_iff]
  refine ⟨fun ⟨hf, hbdd, hcl, hne, hchain⟩ ↦ ⟨hf, hbdd, hcl, hne, ?_⟩,
    fun ⟨hf, hbdd, hcl, hne, hode⟩ ↦ ⟨hf, hbdd, hcl, hne, ?_⟩⟩
  · intro T hT γ v ⟨M, hM⟩ hv hrep
    let Mnn : ℝ≥0 := ⟨max 0 M, le_max_left _ _⟩
    have hγ_lip : LipschitzOnWith Mnn γ (Set.Icc 0 T) :=
      ODE.IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le hv hrep
        (hM.mono fun _ ht ↦ ht.trans (le_max_right _ _))
    obtain ⟨L, hL⟩ := exists_lipschitzOnWith_of_locallyLipschitz hf
      (isCompact_Icc.image_of_continuousOn hγ_lip.continuousOn)
    have hcomp_ac : AbsolutelyContinuousOnInterval (f ∘ γ) 0 T := by
      have hcomp_lip : LipschitzOnWith (L * Mnn) (f ∘ γ) (uIcc 0 T) := by
        rw [uIcc_of_le hT.le]
        exact hL.comp hγ_lip (Set.mapsTo_image γ _)
      exact hcomp_lip.absolutelyContinuousOnInterval
    let u : ℝ → E := fun s ↦ γ (T * s)
    let w : ℝ → E := fun s ↦ T • v (T * s)
    have hw_int : IntervalIntegrable w volume 0 1 := by
      have hcomp := hv.comp_mul_left (c := T)
      rw [zero_div, div_self hT.ne'] at hcomp
      exact ⟨hcomp.1.smul T, hcomp.2.smul T⟩
    have hu_rep : ∀ s ∈ Set.Icc (0 : ℝ) 1, u s = u 0 + ∫ σ in (0 : ℝ)..s, w σ := by
      intro s hs
      have hTs : T * s ∈ Set.Icc 0 T :=
        ⟨mul_nonneg hT.le hs.1, by nlinarith [hs.2]⟩
      have hmul := intervalIntegral.integral_comp_mul_left (fun σ ↦ v σ) hT.ne' (a := 0) (b := s)
      rw [mul_zero] at hmul
      have hsmul : ∫ σ in (0 : ℝ)..s, w σ = T • ∫ σ in (0 : ℝ)..s, v (T * σ) :=
        intervalIntegral.integral_smul T _
      dsimp only [u]
      rw [mul_zero, hrep (T * s) hTs, hsmul, hmul, smul_smul, mul_inv_cancel₀ hT.ne', one_smul]
    have hae_s := hchain u w hw_int hu_rep
    rw [ae_restrict_iff' measurableSet_Icc] at hae_s
    let S_bad : Set ℝ := {s : ℝ | s ∈ Set.Icc (0 : ℝ) 1 ∧
      ¬ ∀ d ∈ D (u s), HasDerivAt (f ∘ u) ⟪w s, d⟫_ℝ s}
    have hS_null : volume S_bad = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hae_s] with s hs hbad
      exact hbad.2 (hs hbad.1)
    have hT_bad : volume ((fun t : ℝ ↦ T⁻¹ * t) ⁻¹' S_bad) = 0 := by
      rw [Real.volume_preimage_mul_left (inv_ne_zero hT.ne'), hS_null, mul_zero]
    refine ⟨deriv (f ∘ γ), hcomp_ac.intervalIntegrable_deriv, fun t ht ↦ ?_, ?_⟩
    · have hsub : AbsolutelyContinuousOnInterval (f ∘ γ) 0 t :=
        hcomp_ac.mono (by
          rw [uIcc_of_le ht.1, uIcc_of_le hT.le]
          exact Set.Icc_subset_Icc_right ht.2)
      have hftc := hsub.integral_deriv_eq_sub
      simp only [Function.comp_apply] at hftc
      linarith
    · rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hT_bad] with t ht hmem d hd
      have hs_mem : T⁻¹ * t ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨mul_nonneg (inv_nonneg.mpr hT.le) hmem.1, ?_⟩
        rw [inv_mul_le_iff₀ hT]
        linarith [hmem.2]
      have hgood : ∀ d' ∈ D (u (T⁻¹ * t)),
          HasDerivAt (f ∘ u) ⟪w (T⁻¹ * t), d'⟫_ℝ (T⁻¹ * t) := by
        by_contra hcon
        exact ht ⟨hs_mem, hcon⟩
      have hTu : T * (T⁻¹ * t) = t := mul_inv_cancel_left₀ hT.ne' t
      have hd_u : d ∈ D (u (T⁻¹ * t)) := by simpa [u, hTu] using hd
      have hdu := hgood d hd_u
      have hlin : HasDerivAt (fun t' : ℝ ↦ T⁻¹ * t') T⁻¹ t := by
        simpa using (hasDerivAt_id t).const_mul T⁻¹
      have hcomp_d := hdu.comp t hlin
      have hfg_eq : (f ∘ u) ∘ (fun t' : ℝ ↦ T⁻¹ * t') = f ∘ γ := by
        ext t'
        simp [u, mul_inv_cancel_left₀ hT.ne']
      rw [hfg_eq] at hcomp_d
      have hval : ⟪w (T⁻¹ * t), d⟫_ℝ * T⁻¹ = ⟪d, v t⟫_ℝ := by
        dsimp only [w]
        rw [hTu, real_inner_smul_left, mul_right_comm, mul_inv_cancel₀ hT.ne', one_mul,
          real_inner_comm]
      rw [hval] at hcomp_d
      exact hcomp_d.deriv
  · classical
    intro u v hv hrep
    have hv_norm : IntervalIntegrable (fun s ↦ ‖v s‖) volume 0 1 := ⟨hv.1.norm, hv.2.norm⟩
    let φ : ℝ → ℝ := fun t ↦ t + ∫ s in (0 : ℝ)..t, ‖v s‖
    let T : ℝ := φ 1
    have hint_nn : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 → 0 ≤ ∫ s in a..b, ‖v s‖ := by
      intro a b _ hab _
      exact intervalIntegral.integral_nonneg hab fun s _ ↦ norm_nonneg _
    have hT_ge : 1 ≤ T := by
      dsimp only [T, φ]
      linarith [hint_nn le_rfl zero_le_one le_rfl]
    have hT_pos : 0 < T := zero_lt_one.trans_le hT_ge
    have hφ0 : φ 0 = 0 := by simp [φ]
    have hφ_diff : ∀ {t₁ t₂ : ℝ}, t₁ ∈ Set.Icc (0 : ℝ) 1 → t₂ ∈ Set.Icc (0 : ℝ) 1 →
        t₁ ≤ t₂ → t₂ - t₁ ≤ φ t₂ - φ t₁ := by
      intro t₁ t₂ ht₁ ht₂ hle
      have hsub1 : Set.uIcc 0 t₁ ⊆ Set.uIcc 0 1 :=
        Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le zero_le_one])
      have hsub2 : Set.uIcc t₁ t₂ ⊆ Set.uIcc 0 1 := by
        rw [uIcc_of_le zero_le_one, uIcc_of_le hle]
        exact fun s hs ↦ ⟨ht₁.1.trans hs.1, hs.2.trans ht₂.2⟩
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hv_norm.mono_set hsub1) (hv_norm.mono_set hsub2)
      dsimp only [φ]
      linarith [hadj, hint_nn ht₁.1 hle ht₂.2]
    have hφ_strict : StrictMonoOn φ (Set.Icc (0 : ℝ) 1) := by
      intro t₁ ht₁ t₂ ht₂ hlt
      linarith [hφ_diff ht₁ ht₂ hlt.le]
    have hφ_ac : ODE.IsAbsolutelyContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, ‖v s‖) 0 1 :=
      ⟨fun s ↦ ‖v s‖, hv_norm, fun t _ ↦ by simp⟩
    have hφ_cont : ContinuousOn φ (Set.Icc (0 : ℝ) 1) :=
      continuousOn_id.add (hφ_ac.continuousOn zero_le_one)
    have hφ_img : φ '' Set.Icc (0 : ℝ) 1 = Set.Icc 0 T := by
      apply Subset.antisymm
      · rintro _ ⟨t, ht, rfl⟩
        refine ⟨?_, ?_⟩
        · rw [← hφ0]; exact hφ_strict.monotoneOn (left_mem_Icc.mpr zero_le_one) ht ht.1
        · exact hφ_strict.monotoneOn ht (right_mem_Icc.mpr zero_le_one) ht.2
      · have hivt := intermediate_value_Icc zero_le_one hφ_cont
        rwa [hφ0] at hivt
    have hex_ψ : ∀ τ : ℝ, τ ∈ Set.Icc 0 T → ∃ t ∈ Set.Icc (0 : ℝ) 1, φ t = τ := by
      intro τ hτ
      have hmem : τ ∈ φ '' Set.Icc (0 : ℝ) 1 := hφ_img.symm ▸ hτ
      exact hmem
    let ψ : ℝ → ℝ := fun τ ↦ if hτ : τ ∈ Set.Icc 0 T then (hex_ψ τ hτ).choose else 0
    have hψ_mem : ∀ τ ∈ Set.Icc 0 T, ψ τ ∈ Set.Icc (0 : ℝ) 1 := by
      intro τ hτ
      simp only [ψ, hτ, ↓reduceDIte]
      exact (hex_ψ τ hτ).choose_spec.1
    have hφψ : ∀ τ ∈ Set.Icc 0 T, φ (ψ τ) = τ := by
      intro τ hτ
      simp only [ψ, hτ, ↓reduceDIte]
      exact (hex_ψ τ hτ).choose_spec.2
    have hψφ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ψ (φ t) = t := by
      intro t ht
      have hmem : φ t ∈ Set.Icc 0 T := hφ_img ▸ ⟨t, ht, rfl⟩
      exact hφ_strict.injOn (hψ_mem (φ t) hmem) ht (hφψ (φ t) hmem)
    have hψ_lip : LipschitzOnWith 1 ψ (Set.Icc 0 T) := by
      refine LipschitzOnWith.mk_one fun τ₁ hτ₁ τ₂ hτ₂ ↦ ?_
      wlog hle : τ₁ ≤ τ₂ generalizing τ₁ τ₂
      · rw [dist_comm, dist_comm τ₁ τ₂]
        exact this τ₂ hτ₂ τ₁ hτ₁ (le_of_not_ge hle)
      have ht_le : ψ τ₁ ≤ ψ τ₂ := by
        by_contra hgt
        push Not at hgt
        have hlt := hφ_strict (hψ_mem τ₂ hτ₂) (hψ_mem τ₁ hτ₁) hgt
        rw [hφψ τ₁ hτ₁, hφψ τ₂ hτ₂] at hlt
        linarith
      have hdiff := hφ_diff (hψ_mem τ₁ hτ₁) (hψ_mem τ₂ hτ₂) ht_le
      rw [hφψ τ₁ hτ₁, hφψ τ₂ hτ₂] at hdiff
      rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (ψ τ₁), abs_sub_comm τ₁,
        abs_of_nonneg (sub_nonneg.mpr ht_le), abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hdiff
    let γ : ℝ → E := fun τ ↦ u (ψ τ)
    have hγ_lip : LipschitzOnWith 1 γ (Set.Icc 0 T) := by
      refine LipschitzOnWith.mk_one fun τ₁ hτ₁ τ₂ hτ₂ ↦ ?_
      wlog hle : τ₁ ≤ τ₂ generalizing τ₁ τ₂
      · rw [dist_comm, dist_comm τ₁ τ₂]
        exact this τ₂ hτ₂ τ₁ hτ₁ (le_of_not_ge hle)
      let t₁ := ψ τ₁
      let t₂ := ψ τ₂
      have ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1 := hψ_mem τ₁ hτ₁
      have ht₂ : t₂ ∈ Set.Icc (0 : ℝ) 1 := hψ_mem τ₂ hτ₂
      have ht_le : t₁ ≤ t₂ := by
        by_contra hgt
        push Not at hgt
        have hlt := hφ_strict ht₂ ht₁ hgt
        dsimp only [t₁, t₂] at hlt
        rw [hφψ τ₁ hτ₁, hφψ τ₂ hτ₂] at hlt
        linarith
      have hsub1 : Set.uIcc 0 t₁ ⊆ Set.uIcc 0 1 :=
        Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le zero_le_one])
      have hsub2 : Set.uIcc t₁ t₂ ⊆ Set.uIcc 0 1 := by
        rw [uIcc_of_le zero_le_one, uIcc_of_le ht_le]
        exact fun s hs ↦ ⟨ht₁.1.trans hs.1, hs.2.trans ht₂.2⟩
      have hadj_v := intervalIntegral.integral_add_adjacent_intervals
        (hv.mono_set hsub1) (hv.mono_set hsub2)
      have hu_sub : u t₂ - u t₁ = ∫ s in t₁..t₂, v s := by
        rw [hrep t₂ ht₂, hrep t₁ ht₁, ← hadj_v]
        abel
      have hnorm_le : ‖∫ s in t₁..t₂, v s‖ ≤ ∫ s in t₁..t₂, ‖v s‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht_le
      have hadj_n := intervalIntegral.integral_add_adjacent_intervals
        (hv_norm.mono_set hsub1) (hv_norm.mono_set hsub2)
      have hφ_eq : φ t₂ - φ t₁ = (t₂ - t₁) + ∫ s in t₁..t₂, ‖v s‖ := by
        dsimp only [φ]
        linarith [hadj_n]
      dsimp only [γ, t₁, t₂]
      rw [dist_eq_norm, ← norm_neg, neg_sub, hu_sub, Real.dist_eq, abs_sub_comm τ₁,
        abs_of_nonneg (sub_nonneg.mpr hle)]
      have h1 : 0 ≤ t₂ - t₁ := sub_nonneg.mpr ht_le
      have h2 : φ t₂ - φ t₁ = τ₂ - τ₁ := by
        dsimp only [t₁, t₂]; rw [hφψ τ₂ hτ₂, hφψ τ₁ hτ₁]
      linarith
    obtain ⟨w, hw_int, hw_rep, hw_ae⟩ :=
      ODE.lipschitzOnWith_isAbsolutelyContinuousOn hT_pos.le hγ_lip
    have hw_bdd : ∃ M : ℝ, ∀ᵐ τ ∂(volume.restrict (Set.Icc 0 T)), ‖w τ‖ ≤ M :=
      ⟨1, hw_ae.mono fun _ h ↦ by simpa using h.2⟩
    obtain ⟨g, hg_int, hg_rep, hg_ae⟩ := hode T hT_pos γ w hw_bdd hw_int hw_rep
    have hfg_ae := ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hT_pos.le hg_int hg_rep
    have hτ_all : ∀ᵐ τ ∂(volume.restrict (Set.Icc 0 T)),
        HasDerivAt γ (w τ) τ ∧ HasDerivAt (f ∘ γ) (g τ) τ ∧
          ∀ d ∈ D (γ τ), g τ = ⟪d, w τ⟫_ℝ := by
      filter_upwards [hw_ae, hfg_ae, hg_ae] with τ h1 h2 h3
      exact ⟨h1.1, h2, h3⟩
    rw [ae_restrict_iff' measurableSet_Icc] at hτ_all
    let N_bad : Set ℝ := {τ : ℝ | τ ∈ Set.Icc 0 T ∧
      ¬ (HasDerivAt γ (w τ) τ ∧ HasDerivAt (f ∘ γ) (g τ) τ ∧
          ∀ d ∈ D (γ τ), g τ = ⟪d, w τ⟫_ℝ)}
    have hN_null : volume N_bad = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hτ_all] with τ hτ hbad
      exact hbad.2 (hτ hbad.1)
    have hN_sub : N_bad ⊆ Set.Icc 0 T := fun _ h ↦ h.1
    have hψN_null : volume (ψ '' N_bad) = 0 := by
      have hle := (hψ_lip.mono hN_sub).hausdorffMeasure_image_le (d := 1) zero_le_one
      rw [hausdorffMeasure_real, hN_null, mul_zero] at hle
      exact nonpos_iff_eq_zero.mp hle
    have hu_ae := ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt zero_le_one hv hrep
    have hn_ae := ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt zero_le_one
      (γ := fun t ↦ ∫ s in (0 : ℝ)..t, ‖v s‖) hv_norm (fun t _ ↦ by simp)
    have hends : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), t ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [ae_restrict_iff' measurableSet_Icc]
      have h0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
      have h1 : ∀ᵐ t : ℝ, t ≠ 1 := by simp [ae_iff]
      filter_upwards [h0, h1] with t ht0 ht1 htIcc
      exact ⟨htIcc.1.lt_of_ne' ht0, htIcc.2.lt_of_ne ht1⟩
    have hnot_ψN : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), t ∉ ψ '' N_bad :=
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hψN_null)
    filter_upwards [hu_ae, hn_ae, hends, hnot_ψN] with t hdu hdn htIoo htnot d hd
    have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self htIoo
    have hφt_mem : φ t ∈ Set.Icc 0 T := hφ_img ▸ ⟨t, htIcc, rfl⟩
    have hτ_good : HasDerivAt γ (w (φ t)) (φ t) ∧ HasDerivAt (f ∘ γ) (g (φ t)) (φ t) ∧
        ∀ d' ∈ D (γ (φ t)), g (φ t) = ⟪d', w (φ t)⟫_ℝ := by
      by_contra hcon
      exact htnot ⟨φ t, ⟨hφt_mem, hcon⟩, hψφ t htIcc⟩
    have hdφ : HasDerivAt φ (1 + ‖v t‖) t := (hasDerivAt_id t).add hdn
    have heq_u : γ ∘ φ =ᶠ[𝓝 t] u := by
      filter_upwards [Ioo_mem_nhds htIoo.1 htIoo.2] with s hs
      simp [γ, hψφ s (Set.Ioo_subset_Icc_self hs)]
    have heq_fu : (f ∘ γ) ∘ φ =ᶠ[𝓝 t] f ∘ u := by
      filter_upwards [Ioo_mem_nhds htIoo.1 htIoo.2] with s hs
      simp [γ, hψφ s (Set.Ioo_subset_Icc_self hs)]
    have hdu' : HasDerivAt u ((1 + ‖v t‖) • w (φ t)) t :=
      (hτ_good.1.scomp t hdφ).congr_of_eventuallyEq heq_u.symm
    have hv_eq : v t = (1 + ‖v t‖) • w (φ t) := hdu.unique hdu'
    have hγφ : γ (φ t) = u t := by simp [γ, hψφ t htIcc]
    have hg_eq : g (φ t) = ⟪d, w (φ t)⟫_ℝ := hτ_good.2.2 d (by rwa [hγφ])
    have hdfu : HasDerivAt (f ∘ u) (g (φ t) * (1 + ‖v t‖)) t :=
      (hτ_good.2.1.comp t hdφ).congr_of_eventuallyEq heq_fu.symm
    have hval : g (φ t) * (1 + ‖v t‖) = ⟪v t, d⟫_ℝ := by
      calc g (φ t) * (1 + ‖v t‖) = ⟪d, w (φ t)⟫_ℝ * (1 + ‖v t‖) := by rw [hg_eq]
        _ = ⟪(1 + ‖v t‖) • w (φ t), d⟫_ℝ := by rw [real_inner_smul_left, real_inner_comm, mul_comm]
        _ = ⟪v t, d⟫_ℝ := by rw [← hv_eq]
    rwa [hval] at hdfu

/-- Chain rule for `IsPaperConservativeField` along any locally Lipschitz curve `γ : ℝ → E` in a
finite-dimensional real inner product space (Theorem 2.4, `paper.tex:471–480`). -/
theorem IsPaperConservativeField.ae_hasDerivAt_comp_locallyLipschitz {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} {D : E → Set E} (hfD : IsPaperConservativeField f D)
    {γ : ℝ → E} (hγ : LocallyLipschitz γ) :
    ∀ᵐ t : ℝ ∂volume, ∀ d ∈ D (γ t), HasDerivAt (f ∘ γ) ⟪deriv γ t, d⟫_ℝ t := by
  rw [isPaperConservativeField_iff] at hfD
  obtain ⟨_, _, _, _, hchain⟩ := hfD
  have hZ : ∀ k : ℤ, ∀ᵐ t ∂(volume.restrict (Set.Ioo (k : ℝ) (k + 1))),
      ∀ d ∈ D (γ t), HasDerivAt (f ∘ γ) ⟪deriv γ t, d⟫_ℝ t := by
    intro k
    obtain ⟨K, hK⟩ := exists_lipschitzOnWith_of_locallyLipschitz hγ
      (isCompact_Icc (a := (k : ℝ)) (b := (k : ℝ) + 1))
    let u : ℝ → E := fun s ↦ γ ((k : ℝ) + s)
    have hu_lip : LipschitzOnWith K u (Set.Icc (0 : ℝ) 1) := by
      refine LipschitzOnWith.of_dist_le_mul fun s₁ hs₁ s₂ hs₂ ↦ ?_
      have h1 : (k : ℝ) + s₁ ∈ Set.Icc (k : ℝ) (k + 1) :=
        ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩
      have h2 : (k : ℝ) + s₂ ∈ Set.Icc (k : ℝ) (k + 1) :=
        ⟨by linarith [hs₂.1], by linarith [hs₂.2]⟩
      simpa [u, dist_add_left] using (lipschitzOnWith_iff_dist_le_mul.mp hK) _ h1 _ h2
    obtain ⟨v, hv_int, hu_rep, hv_ae⟩ :=
      ODE.lipschitzOnWith_isAbsolutelyContinuousOn zero_le_one hu_lip
    have hae_s : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        HasDerivAt u (v s) s ∧ ∀ d ∈ D (u s), HasDerivAt (f ∘ u) ⟪v s, d⟫_ℝ s := by
      filter_upwards [hv_ae, hchain u v hv_int hu_rep] with s hs1 hs2
      exact ⟨hs1.1, hs2⟩
    rw [ae_restrict_iff' measurableSet_Icc] at hae_s
    let S_bad : Set ℝ := {s : ℝ | s ∈ Set.Icc (0 : ℝ) 1 ∧
      ¬ (HasDerivAt u (v s) s ∧ ∀ d ∈ D (u s), HasDerivAt (f ∘ u) ⟪v s, d⟫_ℝ s)}
    have hS_null : volume S_bad = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hae_s] with s hs hbad
      exact hbad.2 (hs hbad.1)
    have hshift_null : volume ((fun t : ℝ ↦ t + -(k : ℝ)) ⁻¹' S_bad) = 0 := by
      rw [measure_preimage_add_right, hS_null]
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hshift_null] with t ht hmem d hd
    have hs_mem : t - (k : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    have hgood : HasDerivAt u (v (t - k)) (t - k) ∧
        ∀ d' ∈ D (u (t - k)), HasDerivAt (f ∘ u) ⟪v (t - k), d'⟫_ℝ (t - k) := by
      by_contra hcon
      have hbad_mem : t + -(k : ℝ) ∈ S_bad := by
        rw [← sub_eq_add_neg]
        exact ⟨hs_mem, hcon⟩
      exact ht hbad_mem
    have hshift_d : HasDerivAt (fun t' : ℝ ↦ t' - (k : ℝ)) 1 t := by
      simpa using (hasDerivAt_id t).sub_const (k : ℝ)
    have hγ_eq : u ∘ (fun t' : ℝ ↦ t' - (k : ℝ)) = γ := by
      ext t'; simp [u]
    have hdγ : HasDerivAt γ (v (t - k)) t := by
      have hc := hgood.1.scomp t hshift_d
      rwa [one_smul, hγ_eq] at hc
    have hderiv_eq : deriv γ t = v (t - k) := hdγ.deriv
    have hfu_eq : (f ∘ u) ∘ (fun t' : ℝ ↦ t' - (k : ℝ)) = f ∘ γ := by
      ext t'; simp [u]
    have hdf := (hgood.2 d (by simpa [u] using hd)).comp t hshift_d
    rwa [mul_one, hfu_eq, ← hderiv_eq] at hdf
  have hall : ∀ᵐ t : ℝ ∂volume, t ∉ Set.range (Int.cast : ℤ → ℝ) ∧
      ∀ k : ℤ, t ∈ Set.Ioo (k : ℝ) (k + 1) →
        ∀ d ∈ D (γ t), HasDerivAt (f ∘ γ) ⟪deriv γ t, d⟫_ℝ t := by
    have hZ_unres : ∀ k : ℤ, ∀ᵐ t : ℝ ∂volume, t ∈ Set.Ioo (k : ℝ) (k + 1) →
        ∀ d ∈ D (γ t), HasDerivAt (f ∘ γ) ⟪deriv γ t, d⟫_ℝ t :=
      fun k ↦ (ae_restrict_iff' measurableSet_Ioo).mp (hZ k)
    have hcast_null : volume (Set.range (Int.cast : ℤ → ℝ)) = 0 :=
      (Set.countable_range _).measure_zero volume
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hcast_null, ae_all_iff.mpr hZ_unres]
      with t ht1 ht2
    exact ⟨ht1, ht2⟩
  filter_upwards [hall] with t ⟨ht_not_int, ht_k⟩
  let k : ℤ := ⌊t⌋
  have hk_le : (k : ℝ) ≤ t := Int.floor_le t
  have hk_lt : (k : ℝ) < t := hk_le.lt_of_ne fun heq ↦ ht_not_int ⟨k, heq⟩
  exact ht_k k ⟨hk_lt, Int.lt_floor_add_one t⟩

/-- Pointwise convex hull preserves `IsPaperConservativeField` on finite-dimensional spaces. -/
theorem IsPaperConservativeField.convexHull {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ} {D : E → Set E}
    (hfD : IsPaperConservativeField f D) :
    IsPaperConservativeField f (fun x ↦ _root_.convexHull ℝ (D x)) := by
  rw [isPaperConservativeField_iff] at hfD ⊢
  obtain ⟨hf, hbdd, hcl, hne, hchain⟩ := hfD
  refine ⟨hf, hbdd.convexHull, hcl.convexHull hbdd hne,
    fun x ↦ (hne x).mono (subset_convexHull ℝ (D x)), fun u v hv hrep ↦ ?_⟩
  filter_upwards [hchain u v hv hrep] with t ht
  have hconv : Convex ℝ {d : E | HasDerivAt (f ∘ u) ⟪v t, d⟫_ℝ t} := by
    intro d₁ hd₁ d₂ hd₂ a b _ _ hab
    have hcomb : HasDerivAt (fun s ↦ a • (f ∘ u) s + b • (f ∘ u) s)
        (a • ⟪v t, d₁⟫_ℝ + b • ⟪v t, d₂⟫_ℝ) t :=
      (hd₁.const_smul a).add (hd₂.const_smul b)
    have hfun : (fun s ↦ a • (f ∘ u) s + b • (f ∘ u) s) = f ∘ u := by
      ext s
      simp only [smul_eq_mul, ← add_mul, hab, one_mul]
    have hval : a • ⟪v t, d₁⟫_ℝ + b • ⟪v t, d₂⟫_ℝ = ⟪v t, a • d₁ + b • d₂⟫_ℝ := by
      simp only [smul_eq_mul, inner_add_right, real_inner_smul_right]
    rw [hfun, hval] at hcomb
    exact hcomb
  exact fun d hd ↦ convexHull_min (fun z hz ↦ ht z hz) hconv hd


end ConservativeCalculus

end Papers.arxiv_2603_26503
