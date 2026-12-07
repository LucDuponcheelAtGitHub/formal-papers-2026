module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Meddaugh, Elyssa Stephens,
   "Shadowing and inverse shadowing in spaces retractable onto graphs", arXiv:2608.28845 (v2),
   https://arxiv.org/abs/2608.28845. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_28845.Defs

import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Order.IntermediateValue

/-!
# Itinerary Realization and Generic Bi-Shadowing from Cover-Pattern Perturbations

This module develops the one-dimensional intermediate-value subinterval extraction lemma,
itinerary realization for sequences of continuous arcs under small perturbations of a cover
pattern, open-ball inclusions for reciprocal-integer shadowing and $\mathcal{T}_S$-inverse
shadowing, and the Baire category reduction showing that shadowing, $\mathcal{T}_S$-inverse
shadowing, and $\mathcal{T}_S$-bi-shadowing are generic in $C(X, X)$ whenever such
perturbations exist densely.

## Main declarations

- `Papers.arxiv_2608_28845.exists_subinterval_map_eq_Icc`: intermediate-value extraction of a
  minimal subinterval mapping onto a target closed interval.
- `Papers.arxiv_2608_28845.exists_mem_itinerary_of_perturbation`: existence of a parameter
  realizing any cover-pattern itinerary along a perturbed sequence of continuous arcs.
- `Papers.arxiv_2608_28845.shadowingWithSet_ball_subset`: open-ball inclusion in the
  scale-$1/n$ shadowing locus around a perturbed map.
- `Papers.arxiv_2608_28845.inverseShadowingWithSet_ball_subset`: open-ball inclusion in the
  scale-$1/n$ $\mathcal{T}_S$-inverse shadowing locus around a perturbed map.
- `Papers.arxiv_2608_28845.isGenericSubset_biShadowingSet_of_perturbation`: Baire category
  reduction for shadowing, $\mathcal{T}_S$-inverse shadowing, and $\mathcal{T}_S$-bi-shadowing.

## Source correspondence

- Compiled source: `Genericity_of_Shadowing_2-UpdatedforArxive.tex`
  (`arXiv:2608.28845v2`, Section 3):
  - Itinerary realization and open-ball inclusions for shadowing and $\mathcal{T}_S$-inverse
    shadowing: `Papers.arxiv_2608_28845.exists_mem_itinerary_of_perturbation`,
    `Papers.arxiv_2608_28845.shadowingWithSet_ball_subset`,
    `Papers.arxiv_2608_28845.inverseShadowingWithSet_ball_subset`
  - Baire category genericity reduction:
    `Papers.arxiv_2608_28845.isGenericSubset_biShadowingSet_of_perturbation`

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2608_28845

open PaperLib

section SubintervalExtraction

/-- Given a continuous real-valued map `f` on `[a, b]` with `f a ≤ u < v ≤ f b`, there exists a
subinterval `[c, d] ⊆ [a, b]` with `c < d`, `f c = u`, `f d = v`, and `f ([c, d]) ⊆ [u, v]`. -/
theorem exists_subinterval_map_eq_Icc {a b u v : ℝ} (hab : a ≤ b) (huv : u < v)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) (ha : f a ≤ u) (hb : v ≤ f b) :
    ∃ c d : ℝ, a ≤ c ∧ c < d ∧ d ≤ b ∧ f c = u ∧ f d = v ∧
      ∀ t ∈ Set.Icc c d, f t ∈ Set.Icc u v := by
  let S₁ : Set ℝ := {t ∈ Set.Icc a b | f t = v}
  have hS₁_ne : S₁.Nonempty := by
    obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc hab hf ⟨ha.trans huv.le, hb⟩
    exact ⟨t₀, ht₀_mem, ht₀_eq⟩
  have hS₁_bdd : BddBelow S₁ := ⟨a, fun _ ht ↦ ht.1.1⟩
  have hS₁_closed : IsClosed S₁ :=
    hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  let d : ℝ := sInf S₁
  have hd_mem : d ∈ S₁ := hS₁_closed.csInf_mem hS₁_ne hS₁_bdd
  have had : a ≤ d := hd_mem.1.1
  have hdb : d ≤ b := hd_mem.1.2
  have hd_eq : f d = v := hd_mem.2
  have hd_le : ∀ t ∈ Set.Icc a d, f t ≤ v := by
    intro t ht
    by_contra! hvt
    have htd : t < d := lt_of_le_of_ne ht.2 fun h ↦ by subst h; linarith
    have hsub : Set.Icc a t ⊆ Set.Icc a b := Set.Icc_subset_Icc_right (ht.2.trans hdb)
    obtain ⟨t', ht'_mem, ht'_eq⟩ :=
      intermediate_value_Icc ht.1 (hf.mono hsub) ⟨ha.trans huv.le, hvt.le⟩
    have hd_le_t' : d ≤ t' := csInf_le hS₁_bdd ⟨hsub ht'_mem, ht'_eq⟩
    linarith [ht'_mem.2]
  let S₂ : Set ℝ := {t ∈ Set.Icc a d | f t = u}
  have hf_ad : ContinuousOn f (Set.Icc a d) := hf.mono (Set.Icc_subset_Icc_right hdb)
  have hS₂_ne : S₂.Nonempty := by
    obtain ⟨t₁, ht₁_mem, ht₁_eq⟩ :=
      intermediate_value_Icc had hf_ad ⟨ha, hd_eq ▸ huv.le⟩
    exact ⟨t₁, ht₁_mem, ht₁_eq⟩
  have hS₂_bdd : BddAbove S₂ := ⟨d, fun _ ht ↦ ht.1.2⟩
  have hS₂_closed : IsClosed S₂ :=
    hf_ad.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  let c : ℝ := sSup S₂
  have hc_mem : c ∈ S₂ := hS₂_closed.csSup_mem hS₂_ne hS₂_bdd
  have hac : a ≤ c := hc_mem.1.1
  have hcd : c ≤ d := hc_mem.1.2
  have hc_eq : f c = u := hc_mem.2
  have hcd_lt : c < d := lt_of_le_of_ne hcd fun h ↦ by rw [h] at hc_eq; linarith
  have hc_le : ∀ t ∈ Set.Icc c d, u ≤ f t := by
    intro t ht
    by_contra! htu
    have hct : c < t := lt_of_le_of_ne ht.1 fun h ↦ by subst h; linarith
    have hsub : Set.Icc t d ⊆ Set.Icc a d := Set.Icc_subset_Icc_left (hac.trans ht.1)
    obtain ⟨t', ht'_mem, ht'_eq⟩ :=
      intermediate_value_Icc ht.2 (hf_ad.mono hsub) ⟨htu.le, hd_eq ▸ huv.le⟩
    have ht'_le_c : t' ≤ c := le_csSup hS₂_bdd ⟨hsub ht'_mem, ht'_eq⟩
    linarith [ht'_mem.1]
  exact ⟨c, d, hac, hcd_lt, hdb, hc_eq, hd_eq,
    fun t ht ↦ ⟨hc_le t ht, hd_le t ⟨hac.trans ht.1, ht.2⟩⟩⟩

end SubintervalExtraction

section ItineraryRealization

/-- Realization of any cover-pattern itinerary `seq : ℕ → Fin k` along a sequence of continuous
arcs `Φ : ℕ → ℝ → X` whose initial arc matches `ι₀ (seq 0)` and whose consecutive steps stay
within distance `β` of `g`. -/
theorem exists_mem_itinerary_of_perturbation {X : Type*} [MetricSpace X]
    (k : ℕ) (_ : 0 < k) (U : Fin k → Set X) (g : X → X) (β : ℝ)
    (W : Fin k × Fin (k + 1) → Set X) (coord : Fin k × Fin (k + 1) → X → ℝ)
    (c d : Fin k × Fin (k + 1) → ℝ) (ι₀ : Fin k → ℝ → X)
    (_ : ∀ α, c α < d α)
    (hWU : ∀ i m, W (i, m) ⊆ U i)
    (hcoord : ∀ i m, Continuous (coord (i, m)))
    (_ : ∀ i, ContinuousOn (ι₀ i) (Set.Icc (0 : ℝ) 1))
    (hι₀_0 : ∀ i, coord (i, 0) (ι₀ i 0) = c (i, 0))
    (hι₀_1 : ∀ i, coord (i, 0) (ι₀ i 1) = d (i, 0))
    (hι₀_mem : ∀ i, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ι₀ i τ ∈ W (i, 0) ∧ coord (i, 0) (ι₀ i τ) ∈ Set.Icc (c (i, 0)) (d (i, 0)))
    (hstep_arc : ∀ (i : Fin k) (m : Fin (k + 1)) (j : Fin k), j ∈ coverPattern U g i →
      ∃ u v : ℝ, c (i, m) < u ∧ u < v ∧ v < d (i, m) ∧
        ∀ (p q : ℝ) (_ : p ≤ q) (ψ ψ' : ℝ → X),
          ContinuousOn ψ (Set.Icc p q) →
          ContinuousOn ψ' (Set.Icc p q) →
          ψ p ∈ W (i, m) → coord (i, m) (ψ p) = u →
          ψ q ∈ W (i, m) → coord (i, m) (ψ q) = v →
          (∀ τ ∈ Set.Icc p q,
            ψ τ ∈ W (i, m) ∧ coord (i, m) (ψ τ) ∈ Set.Icc u v) →
          (∀ τ ∈ Set.Icc p q, dist (ψ' τ) (g (ψ τ)) < β) →
          (∀ τ ∈ Set.Icc p q, ψ' τ ∈ W (j, i.succ)) ∧
          coord (j, i.succ) (ψ' p) ≤ c (j, i.succ) ∧
          d (j, i.succ) ≤ coord (j, i.succ) (ψ' q))
    (Φ : ℕ → ℝ → X) (seq : ℕ → Fin k)
    (hΦ_cont : ∀ m, ContinuousOn (Φ m) (Set.Icc (0 : ℝ) 1))
    (hΦ_0 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, Φ 0 τ = ι₀ (seq 0) τ)
    (hΦ_step : ∀ m τ, τ ∈ Set.Icc (0 : ℝ) 1 → dist (Φ (m + 1) τ) (g (Φ m τ)) < β)
    (hseq : ∀ m, seq (m + 1) ∈ coverPattern U g (seq m)) :
    ∃ τ ∈ Set.Icc (0 : ℝ) 1, ∀ m, Φ m τ ∈ U (seq m) := by
  classical
  let idx : ℕ → Fin (k + 1) := Nat.rec 0 fun m _ ↦ (seq m).succ
  let ValidInterval : ℕ → ℝ × ℝ → Prop := fun m p ↦
    0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1 ∧
    coord (seq m, idx m) (Φ m p.1) ≤ c (seq m, idx m) ∧
    d (seq m, idx m) ≤ coord (seq m, idx m) (Φ m p.2) ∧
    ∀ τ ∈ Set.Icc p.1 p.2, Φ m τ ∈ W (seq m, idx m)
  have hbase : ValidInterval 0 (0, 1) := by
    refine ⟨le_rfl, zero_le_one, le_rfl, ?_, ?_, fun τ hτ ↦ ?_⟩
    · rw [hΦ_0 0 (Set.left_mem_Icc.mpr zero_le_one)]
      change coord (seq 0, 0) (ι₀ (seq 0) 0) ≤ c (seq 0, 0)
      rw [hι₀_0 (seq 0)]
    · rw [hΦ_0 1 (Set.right_mem_Icc.mpr zero_le_one)]
      change d (seq 0, 0) ≤ coord (seq 0, 0) (ι₀ (seq 0) 1)
      rw [hι₀_1 (seq 0)]
    · rw [hΦ_0 τ hτ]
      exact (hι₀_mem (seq 0) τ hτ).1
  have hstep : ∀ (m : ℕ) (p : ℝ × ℝ), ValidInterval m p →
      ∃ q : ℝ × ℝ, ValidInterval (m + 1) q ∧ p.1 ≤ q.1 ∧ q.2 ≤ p.2 := by
    intro m p hp
    obtain ⟨u, v, hcu, huv, hvd, harc⟩ := hstep_arc (seq m) (idx m) (seq (m + 1)) (hseq m)
    have hsub01 : Set.Icc p.1 p.2 ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc hp.1 hp.2.2.1
    have hf_cont : ContinuousOn (fun τ ↦ coord (seq m, idx m) (Φ m τ)) (Set.Icc p.1 p.2) :=
      (hcoord (seq m) (idx m)).comp_continuousOn ((hΦ_cont m).mono hsub01)
    have hfa : coord (seq m, idx m) (Φ m p.1) ≤ u := hp.2.2.2.1.trans hcu.le
    have hfb : v ≤ coord (seq m, idx m) (Φ m p.2) := hvd.le.trans hp.2.2.2.2.1
    obtain ⟨a', b', ha', hab', hb', hfa', hfb', hfab'⟩ :=
      exists_subinterval_map_eq_Icc hp.2.1 huv hf_cont hfa hfb
    have hsub_p : Set.Icc a' b' ⊆ Set.Icc p.1 p.2 := Set.Icc_subset_Icc ha' hb'
    have hsub_01' : Set.Icc a' b' ⊆ Set.Icc 0 1 := hsub_p.trans hsub01
    obtain ⟨hW_next, hc_next, hd_next⟩ := harc a' b' hab'.le (Φ m) (Φ (m + 1))
      ((hΦ_cont m).mono hsub_01') ((hΦ_cont (m + 1)).mono hsub_01')
      (hp.2.2.2.2.2 a' (hsub_p (Set.left_mem_Icc.mpr hab'.le))) hfa'
      (hp.2.2.2.2.2 b' (hsub_p (Set.right_mem_Icc.mpr hab'.le))) hfb'
      (fun τ hτ ↦ ⟨hp.2.2.2.2.2 τ (hsub_p hτ), hfab' τ hτ⟩)
      (fun τ hτ ↦ hΦ_step m τ (hsub_01' hτ))
    exact ⟨(a', b'), ⟨hp.1.trans ha', hab'.le, hb'.trans hp.2.2.1,
      hc_next, hd_next, hW_next⟩, ha', hb'⟩
  let seqInt : ∀ m : ℕ, { p : ℝ × ℝ // ValidInterval m p } :=
    Nat.rec ⟨(0, 1), hbase⟩ fun m cur ↦
      ⟨(hstep m cur.1 cur.2).choose, (hstep m cur.1 cur.2).choose_spec.1⟩
  let a : ℕ → ℝ := fun m ↦ (seqInt m).1.1
  let b : ℕ → ℝ := fun m ↦ (seqInt m).1.2
  have ha_mono : Monotone a :=
    monotone_nat_of_le_succ fun m ↦ (hstep m (seqInt m).1 (seqInt m).2).choose_spec.2.1
  have hb_anti : Antitone b :=
    antitone_nat_of_succ_le fun m ↦ (hstep m (seqInt m).1 (seqInt m).2).choose_spec.2.2
  have hab_cross : ∀ m n : ℕ, a m ≤ b n := fun m n ↦
    (ha_mono (le_max_left m n)).trans
      ((seqInt (max m n)).2.2.1.trans (hb_anti (le_max_right m n)))
  let τ : ℝ := sSup (Set.range a)
  have ha_le_τ : ∀ m : ℕ, a m ≤ τ := fun m ↦
    le_csSup ⟨b 0, Set.forall_mem_range.mpr fun n ↦ hab_cross n 0⟩ ⟨m, rfl⟩
  have hτ_le_b : ∀ m : ℕ, τ ≤ b m := fun m ↦
    csSup_le (Set.range_nonempty a) (Set.forall_mem_range.mpr fun n ↦ hab_cross n m)
  have hτ_mem : ∀ m : ℕ, τ ∈ Set.Icc (a m) (b m) := fun m ↦ ⟨ha_le_τ m, hτ_le_b m⟩
  refine ⟨τ, hτ_mem 0, fun m ↦ hWU (seq m) (idx m) ?_⟩
  exact (seqInt m).2.2.2.2.2.2 τ (hτ_mem m)

end ItineraryRealization

section BallInclusionsAndGenericity

/-- Lebesgue number lemma for a cover of a compact pseudo-metric space by open sets. -/
private lemma exists_lebesgueNumber_of_isOpen_cover {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] {ι : Type*} (V : ι → Set X) (hV_open : ∀ i, IsOpen (V i))
    (hV_cover : (⋃ i, V i) = Set.univ) :
    ∃ δ > 0, ∀ x : X, ∃ i : ι, Metric.ball x δ ⊆ V i := by
  classical
  have hpt : ∀ x : X, ∃ (i : ι) (r : ℝ), 0 < r ∧ Metric.ball x (2 * r) ⊆ V i := by
    intro x
    have hx : x ∈ ⋃ i, V i := hV_cover ▸ Set.mem_univ x
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp (hV_open i) x hxi
    refine ⟨i, R / 2, half_pos hR, ?_⟩
    rw [show 2 * (R / 2) = R by ring]
    exact hball
  let idx : X → ι := fun x ↦ (hpt x).choose
  let rad : X → ℝ := fun x ↦ (hpt x).choose_spec.choose
  have hrad_pos : ∀ x : X, 0 < rad x := fun x ↦ (hpt x).choose_spec.choose_spec.1
  have hrad_sub : ∀ x : X, Metric.ball x (2 * rad x) ⊆ V (idx x) :=
    fun x ↦ (hpt x).choose_spec.choose_spec.2
  have hcov : Set.univ ⊆ ⋃ x : X, Metric.ball x (rad x) := fun y _ ↦
    Set.mem_iUnion.mpr ⟨y, Metric.mem_ball_self (hrad_pos y)⟩
  obtain ⟨s, hs_cov⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X ↦ Metric.ball x (rad x)) (fun _ ↦ Metric.isOpen_ball) hcov
  by_cases hs : s.Nonempty
  · let δ : ℝ := s.inf' hs rad
    have hδ : 0 < δ := (Finset.lt_inf'_iff hs).mpr fun x _ ↦ hrad_pos x
    refine ⟨δ, hδ, fun y ↦ ?_⟩
    obtain ⟨x, hxs, hyx⟩ := Set.mem_iUnion₂.mp (hs_cov (Set.mem_univ y))
    refine ⟨idx x, fun z hz ↦ hrad_sub x ?_⟩
    rw [Metric.mem_ball] at hz hyx ⊢
    calc dist z x ≤ dist z y + dist y x := dist_triangle z y x
      _ < δ + rad x := add_lt_add hz hyx
      _ ≤ rad x + rad x := by gcongr; exact Finset.inf'_le rad hxs
      _ = 2 * rad x := by ring
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    refine ⟨1, zero_lt_one, fun y ↦ ?_⟩
    have hy := hs_cov (Set.mem_univ y)
    simp [hs] at hy

/-- Positive metric separation between the closures of `g '' U i` and `U j` when `j` is outside
`coverPattern U g i`. -/
private lemma exists_dist_le_of_not_mem_coverPattern {X : Type*} [MetricSpace X]
    [CompactSpace X] {k : ℕ} (U : Fin k → Set X) (g : X → X) {i j : Fin k}
    (hij : j ∉ coverPattern U g i)
    (hpat_disj : ∀ i, ∀ j ∉ coverPattern U g i,
      Disjoint (closure (g '' U i)) (closure (U j))) :
    ∃ δ > 0, ∀ x ∈ closure (g '' U i), ∀ y ∈ closure (U j), δ ≤ dist x y := by
  let V : Bool → Set X := fun b ↦ if b then (closure (g '' U i))ᶜ else (closure (U j))ᶜ
  have hV_open : ∀ b : Bool, IsOpen (V b) := by
    intro b
    cases b <;> exact isClosed_closure.isOpen_compl
  have hV_cover : (⋃ b : Bool, V b) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Bool.exists_bool, Set.mem_univ, iff_true]
    by_contra! h
    exact Set.disjoint_left.mp (hpat_disj i j hij) (not_not.mp h.2) (not_not.mp h.1)
  obtain ⟨δ, hδ, hleb⟩ := exists_lebesgueNumber_of_isOpen_cover V hV_open hV_cover
  refine ⟨δ, hδ, fun x hx y hy ↦ ?_⟩
  by_contra! hlt
  obtain ⟨b, hb⟩ := hleb x
  have hxb : x ∈ V b := hb (Metric.mem_ball_self hδ)
  have hyb : y ∈ V b := hb (Metric.mem_ball.mpr (dist_comm x y ▸ hlt))
  cases b
  · change y ∉ closure (U j) at hyb
    exact hyb hy
  · change x ∉ closure (g '' U i) at hxb
    exact hxb hx

/-- An open ball in `C(X, X)` around a cover-pattern perturbation `g` is contained in the
scale-`1 / n` shadowing locus `Dynamics.shadowingWithSet X n`. -/
theorem shadowingWithSet_ball_subset {X : Type*} [MetricSpace X] [CompactSpace X]
    (n : ℕ+) (k : ℕ) (hk : 0 < k) (U : Fin k → Set X) (g : C(X, X)) (β : ℝ)
    (W : Fin k × Fin (k + 1) → Set X) (coord : Fin k × Fin (k + 1) → X → ℝ)
    (c d : Fin k × Fin (k + 1) → ℝ) (ι₀ : Fin k → ℝ → X)
    (hβ : 0 < β)
    (hcd : ∀ α, c α < d α)
    (hU_cover : (⋃ i, U i) = Set.univ)
    (hU_diam : ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, dist x y < 1 / (n : ℝ))
    (hWU : ∀ i m, W (i, m) ⊆ U i)
    (hcoord : ∀ i m, Continuous (coord (i, m)))
    (hι₀_cont : ∀ i, ContinuousOn (ι₀ i) (Set.Icc (0 : ℝ) 1))
    (hι₀_0 : ∀ i, coord (i, 0) (ι₀ i 0) = c (i, 0))
    (hι₀_1 : ∀ i, coord (i, 0) (ι₀ i 1) = d (i, 0))
    (hι₀_mem : ∀ i, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ι₀ i τ ∈ W (i, 0) ∧ coord (i, 0) (ι₀ i τ) ∈ Set.Icc (c (i, 0)) (d (i, 0)))
    (hpat_disj : ∀ i, ∀ j ∉ coverPattern U g i,
      Disjoint (closure (g '' U i)) (closure (U j)))
    (hstep_arc : ∀ (i : Fin k) (m : Fin (k + 1)) (j : Fin k), j ∈ coverPattern U g i →
      ∃ u v : ℝ, c (i, m) < u ∧ u < v ∧ v < d (i, m) ∧
        ∀ (p q : ℝ) (_ : p ≤ q) (ψ ψ' : ℝ → X),
          ContinuousOn ψ (Set.Icc p q) →
          ContinuousOn ψ' (Set.Icc p q) →
          ψ p ∈ W (i, m) → coord (i, m) (ψ p) = u →
          ψ q ∈ W (i, m) → coord (i, m) (ψ q) = v →
          (∀ τ ∈ Set.Icc p q,
            ψ τ ∈ W (i, m) ∧ coord (i, m) (ψ τ) ∈ Set.Icc u v) →
          (∀ τ ∈ Set.Icc p q, dist (ψ' τ) (g (ψ τ)) < β) →
          (∀ τ ∈ Set.Icc p q, ψ' τ ∈ W (j, i.succ)) ∧
          coord (j, i.succ) (ψ' p) ≤ c (j, i.succ) ∧
          d (j, i.succ) ≤ coord (j, i.succ) (ψ' q)) :
    ∃ β₁ > 0, Metric.ball g β₁ ⊆ Dynamics.shadowingWithSet X n := by
  classical
  have hpair : ∀ p : Fin k × Fin k,
      ∃ δ > 0, ∀ x ∈ closure (g '' U p.1), ∀ y ∈ closure (U p.2),
        dist x y < δ → p.2 ∈ coverPattern U g p.1 := by
    intro p
    by_cases hp : p.2 ∈ coverPattern U g p.1
    · exact ⟨1, zero_lt_one, fun _ _ _ _ _ ↦ hp⟩
    · obtain ⟨δ, hδ, hle⟩ := exists_dist_le_of_not_mem_coverPattern U g hp hpat_disj
      exact ⟨δ, hδ, fun x hx y hy hlt ↦
        False.elim (lt_irrefl _ (lt_of_lt_of_le hlt (hle x hx y hy)))⟩
  let sep : Fin k × Fin k → ℝ := fun p ↦ (hpair p).choose
  have hsep_pos : ∀ p : Fin k × Fin k, 0 < sep p := fun p ↦ (hpair p).choose_spec.1
  have huniv_ne : (Finset.univ : Finset (Fin k × Fin k)).Nonempty :=
    ⟨(⟨0, hk⟩, ⟨0, hk⟩), Finset.mem_univ _⟩
  let η : ℝ := (Finset.univ : Finset (Fin k × Fin k)).inf' huniv_ne sep
  have hη : 0 < η := (Finset.lt_inf'_iff huniv_ne).mpr fun p _ ↦ hsep_pos p
  refine ⟨min β (η / 2), lt_min hβ (half_pos hη), fun h hh ↦ ?_⟩
  rw [Metric.mem_ball] at hh
  rw [Dynamics.mem_shadowingWithSet_iff, Dynamics.hasShadowingWith_iff]
  refine ⟨η / 2, half_pos hη, fun x hx ↦ ?_⟩
  have hx_po := Dynamics.isDeltaPseudoOrbit_iff.mp hx
  have hx_cov : ∀ m : ℕ, ∃ i : Fin k, x m ∈ U i := fun m ↦
    Set.mem_iUnion.mp (hU_cover ▸ Set.mem_univ (x m))
  let seq : ℕ → Fin k := fun m ↦ (hx_cov m).choose
  have hx_mem : ∀ m : ℕ, x m ∈ U (seq m) := fun m ↦ (hx_cov m).choose_spec
  have hseq : ∀ m : ℕ, seq (m + 1) ∈ coverPattern U g (seq m) := by
    intro m
    have hdist : dist (g (x m)) (x (m + 1)) < sep (seq m, seq (m + 1)) := by
      calc dist (g (x m)) (x (m + 1))
          ≤ dist (g (x m)) (h (x m)) + dist (h (x m)) (x (m + 1)) := dist_triangle _ _ _
        _ = dist (h (x m)) (g (x m)) + dist (h (x m)) (x (m + 1)) := by
            rw [dist_comm (g (x m))]
        _ < η / 2 + η / 2 := add_lt_add
            ((ContinuousMap.dist_apply_le_dist (x m)).trans_lt (hh.trans_le (min_le_right _ _)))
            (hx_po m)
        _ = η := add_halves η
        _ ≤ sep (seq m, seq (m + 1)) := Finset.inf'_le sep (Finset.mem_univ _)
    exact (hpair (seq m, seq (m + 1))).choose_spec.2
      (g (x m)) (subset_closure (Set.mem_image_of_mem g (hx_mem m)))
      (x (m + 1)) (subset_closure (hx_mem (m + 1))) hdist
  let Φ : ℕ → ℝ → X := fun m τ ↦ h^[m] (ι₀ (seq 0) τ)
  have hΦ_cont : ∀ m : ℕ, ContinuousOn (Φ m) (Set.Icc (0 : ℝ) 1) :=
    fun m ↦ (h.continuous.iterate m).comp_continuousOn (hι₀_cont (seq 0))
  have hΦ_0 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, Φ 0 τ = ι₀ (seq 0) τ := fun _ _ ↦ rfl
  have hΦ_step : ∀ m τ, τ ∈ Set.Icc (0 : ℝ) 1 → dist (Φ (m + 1) τ) (g (Φ m τ)) < β := by
    intro m τ _
    rw [show Φ (m + 1) τ = h (Φ m τ) from Function.iterate_succ_apply' h m (ι₀ (seq 0) τ)]
    exact (ContinuousMap.dist_apply_le_dist (Φ m τ)).trans_lt (hh.trans_le (min_le_left _ _))
  obtain ⟨τ, -, hτ⟩ := exists_mem_itinerary_of_perturbation k hk U g β W coord c d ι₀
    hcd hWU hcoord hι₀_cont hι₀_0 hι₀_1 hι₀_mem hstep_arc Φ seq hΦ_cont hΦ_0 hΦ_step hseq
  exact ⟨ι₀ (seq 0) τ, fun m ↦ hU_diam (seq m) (h^[m] (ι₀ (seq 0) τ)) (hτ m) (x m) (hx_mem m)⟩

/-- An open ball in `C(X, X)` around a cover-pattern perturbation `g` is contained in the
scale-`1 / n` `tSClass`-inverse shadowing locus `Dynamics.inverseShadowingWithSet`. -/
theorem inverseShadowingWithSet_ball_subset {X : Type*} [MetricSpace X] [CompactSpace X]
    (n : ℕ+) (k : ℕ) (hk : 0 < k) (U : Fin k → Set X) (g : C(X, X)) (β : ℝ)
    (W : Fin k × Fin (k + 1) → Set X) (coord : Fin k × Fin (k + 1) → X → ℝ)
    (c d : Fin k × Fin (k + 1) → ℝ) (ι₀ : Fin k → ℝ → X)
    (hβ : 0 < β)
    (hcd : ∀ α, c α < d α)
    (hU_cover : (⋃ i, U i) = Set.univ)
    (hU_diam : ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, dist x y < 1 / (n : ℝ))
    (hWU : ∀ i m, W (i, m) ⊆ U i)
    (hcoord : ∀ i m, Continuous (coord (i, m)))
    (hι₀_cont : ∀ i, ContinuousOn (ι₀ i) (Set.Icc (0 : ℝ) 1))
    (hι₀_0 : ∀ i, coord (i, 0) (ι₀ i 0) = c (i, 0))
    (hι₀_1 : ∀ i, coord (i, 0) (ι₀ i 1) = d (i, 0))
    (hι₀_mem : ∀ i, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ι₀ i τ ∈ W (i, 0) ∧ coord (i, 0) (ι₀ i τ) ∈ Set.Icc (c (i, 0)) (d (i, 0)))
    (hpat_stable : ∀ h : C(X, X), dist h g < β → coverPattern U h = coverPattern U g)
    (hstep_arc : ∀ (i : Fin k) (m : Fin (k + 1)) (j : Fin k), j ∈ coverPattern U g i →
      ∃ u v : ℝ, c (i, m) < u ∧ u < v ∧ v < d (i, m) ∧
        ∀ (p q : ℝ) (_ : p ≤ q) (ψ ψ' : ℝ → X),
          ContinuousOn ψ (Set.Icc p q) →
          ContinuousOn ψ' (Set.Icc p q) →
          ψ p ∈ W (i, m) → coord (i, m) (ψ p) = u →
          ψ q ∈ W (i, m) → coord (i, m) (ψ q) = v →
          (∀ τ ∈ Set.Icc p q,
            ψ τ ∈ W (i, m) ∧ coord (i, m) (ψ τ) ∈ Set.Icc u v) →
          (∀ τ ∈ Set.Icc p q, dist (ψ' τ) (g (ψ τ)) < β) →
          (∀ τ ∈ Set.Icc p q, ψ' τ ∈ W (j, i.succ)) ∧
          coord (j, i.succ) (ψ' p) ≤ c (j, i.succ) ∧
          d (j, i.succ) ≤ coord (j, i.succ) (ψ' q)) :
    ∃ β₂ > 0, Metric.ball g β₂ ⊆ Dynamics.inverseShadowingWithSet X Dynamics.tSClass n := by
  classical
  refine ⟨β / 2, half_pos hβ, fun h hh ↦ ?_⟩
  rw [Metric.mem_ball] at hh
  have hh_lt : dist h g < β := hh.trans (half_lt_self hβ)
  rw [Dynamics.mem_inverseShadowingWithSet_iff, Dynamics.hasInverseShadowingWith_iff]
  refine ⟨β / 2, half_pos hβ, fun χ hχ x ↦ ?_⟩
  obtain ⟨hmethod, ψ, hψ⟩ := Dynamics.mem_tSClass_iff.mp hχ
  have hmethod' := Dynamics.isDeltaMethod_iff.mp hmethod
  have hχ_cont : ∀ m : ℕ, Continuous (fun y : X ↦ χ y m) := by
    intro m
    induction m with
    | zero =>
      have h0 : (fun y : X ↦ χ y 0) = id := funext fun y ↦ (hmethod' y).2
      rw [h0]
      exact continuous_id
    | succ m ih =>
      have hs : (fun y : X ↦ χ y (m + 1)) = fun y ↦ ψ m (χ y m) := funext fun y ↦ hψ y m
      rw [hs]
      exact (ψ m).continuous.comp ih
  have hx_cov : ∀ m : ℕ, ∃ i : Fin k, h^[m] x ∈ U i := fun m ↦
    Set.mem_iUnion.mp (hU_cover ▸ Set.mem_univ (h^[m] x))
  let seq : ℕ → Fin k := fun m ↦ (hx_cov m).choose
  have hx_mem : ∀ m : ℕ, h^[m] x ∈ U (seq m) := fun m ↦ (hx_cov m).choose_spec
  have hseq : ∀ m : ℕ, seq (m + 1) ∈ coverPattern U g (seq m) := by
    intro m
    rw [← hpat_stable h hh_lt]
    refine mem_coverPattern_of_mem (hx_mem m) ?_
    rw [← Function.iterate_succ_apply' h m x]
    exact hx_mem (m + 1)
  let Φ : ℕ → ℝ → X := fun m τ ↦ χ (ι₀ (seq 0) τ) m
  have hΦ_cont : ∀ m : ℕ, ContinuousOn (Φ m) (Set.Icc (0 : ℝ) 1) :=
    fun m ↦ (hχ_cont m).comp_continuousOn (hι₀_cont (seq 0))
  have hΦ_0 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, Φ 0 τ = ι₀ (seq 0) τ :=
    fun τ _ ↦ (hmethod' (ι₀ (seq 0) τ)).2
  have hΦ_step : ∀ m τ, τ ∈ Set.Icc (0 : ℝ) 1 → dist (Φ (m + 1) τ) (g (Φ m τ)) < β := by
    intro m τ _
    let y : X := ι₀ (seq 0) τ
    have hpo := (Dynamics.isDeltaPseudoOrbit_iff.mp (hmethod' y).1) m
    calc dist (Φ (m + 1) τ) (g (Φ m τ))
        ≤ dist (χ y (m + 1)) (h (χ y m)) + dist (h (χ y m)) (g (χ y m)) := dist_triangle _ _ _
      _ = dist (h (χ y m)) (χ y (m + 1)) + dist (h (χ y m)) (g (χ y m)) := by
          rw [dist_comm (χ y (m + 1))]
      _ < β / 2 + β / 2 := add_lt_add hpo ((ContinuousMap.dist_apply_le_dist (χ y m)).trans_lt hh)
      _ = β := add_halves β
  obtain ⟨τ, -, hτ⟩ := exists_mem_itinerary_of_perturbation k hk U g β W coord c d ι₀
    hcd hWU hcoord hι₀_cont hι₀_0 hι₀_1 hι₀_mem hstep_arc Φ seq hΦ_cont hΦ_0 hΦ_step hseq
  exact ⟨ι₀ (seq 0) τ, fun m ↦
    hU_diam (seq m) (χ (ι₀ (seq 0) τ) m) (hτ m) (h^[m] x) (hx_mem m)⟩

/-- Baire category reduction: if every continuous self-map `f : C(X, X)` on a connected graphoid
`X` can be arbitrarily closely approximated by maps admitting cover-pattern perturbations with the
arc-crossing property, then shadowing, `tSClass`-inverse shadowing, and `tSClass`-bi-shadowing
are all generic in `C(X, X)`. -/
theorem isGenericSubset_biShadowingSet_of_perturbation {X : Type*} [MetricSpace X]
    (hX : Metric.IsConnectedGraphoid X)
    (hpert : ∀ (f : C(X, X)) {ε : ℝ}, 0 < ε →
      let _ : CompactSpace X := hX.compactSpace
      ∃ (k : ℕ) (_ : 0 < k) (U : Fin k → Set X) (g : C(X, X)) (β : ℝ)
        (W : Fin k × Fin (k + 1) → Set X) (coord : Fin k × Fin (k + 1) → X → ℝ)
        (c d : Fin k × Fin (k + 1) → ℝ) (ι₀ : Fin k → ℝ → X),
        0 < β ∧
        (∀ α, c α < d α) ∧
        dist g f < ε ∧
        (∀ i, IsOpen (U i)) ∧
        (⋃ i, U i) = Set.univ ∧
        (∀ i, ∀ x ∈ U i, ∀ y ∈ U i, dist x y < ε) ∧
        (∀ i m, W (i, m) ⊆ U i) ∧
        (∀ i m, Continuous (coord (i, m))) ∧
        (∀ i, ContinuousOn (ι₀ i) (Set.Icc (0 : ℝ) 1)) ∧
        (∀ i, coord (i, 0) (ι₀ i 0) = c (i, 0)) ∧
        (∀ i, coord (i, 0) (ι₀ i 1) = d (i, 0)) ∧
        (∀ i, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
          ι₀ i τ ∈ W (i, 0) ∧ coord (i, 0) (ι₀ i τ) ∈ Set.Icc (c (i, 0)) (d (i, 0))) ∧
        (∀ h : C(X, X), dist h g < β → coverPattern U h = coverPattern U g) ∧
        (∀ i, ∀ j ∉ coverPattern U g i,
          Disjoint (closure (g '' U i)) (closure (U j))) ∧
        (∀ (i : Fin k) (m : Fin (k + 1)) (j : Fin k), j ∈ coverPattern U g i →
          ∃ u v : ℝ, c (i, m) < u ∧ u < v ∧ v < d (i, m) ∧
            ∀ (p q : ℝ) (_ : p ≤ q) (ψ ψ' : ℝ → X),
              ContinuousOn ψ (Set.Icc p q) →
              ContinuousOn ψ' (Set.Icc p q) →
              ψ p ∈ W (i, m) → coord (i, m) (ψ p) = u →
              ψ q ∈ W (i, m) → coord (i, m) (ψ q) = v →
              (∀ τ ∈ Set.Icc p q,
                ψ τ ∈ W (i, m) ∧ coord (i, m) (ψ τ) ∈ Set.Icc u v) →
              (∀ τ ∈ Set.Icc p q, dist (ψ' τ) (g (ψ τ)) < β) →
              (∀ τ ∈ Set.Icc p q, ψ' τ ∈ W (j, i.succ)) ∧
              coord (j, i.succ) (ψ' p) ≤ c (j, i.succ) ∧
              d (j, i.succ) ≤ coord (j, i.succ) (ψ' q))) :
    Dynamics.IsGenericSubset (Dynamics.shadowingSet X) ∧
    Dynamics.IsGenericSubset (Dynamics.inverseShadowingSet X Dynamics.tSClass) ∧
    Dynamics.IsGenericSubset (Dynamics.biShadowingSet X Dynamics.tSClass) := by
  let _ : CompactSpace X := hX.compactSpace
  have hshad : Dynamics.IsGenericSubset (Dynamics.shadowingSet X) := by
    rw [Dynamics.shadowingSet_eq_iInter]
    refine Dynamics.isGenericSubset_iInter_of_dense_open_ball
      (Dynamics.shadowingWithSet X) fun n f ε hε ↦ ?_
    have hε' : 0 < min ε (1 / (n : ℝ)) :=
      lt_min hε (one_div_pos.mpr (Nat.cast_pos.mpr n.pos))
    obtain ⟨k, hk, U, g, β, W, coord, c, d, ι₀,
      hβ, hcd, hgf, _, hU_cover, hU_diam, hWU, hcoord,
      hι₀_cont, hι₀_0, hι₀_1, hι₀_mem, _, hpat_disj, hstep_arc⟩ := hpert f hε'
    obtain ⟨β₁, hβ₁, hball⟩ := shadowingWithSet_ball_subset n k hk U g β W coord c d ι₀
      hβ hcd hU_cover (fun i x hx y hy ↦ (hU_diam i x hx y hy).trans_le (min_le_right _ _))
      hWU hcoord hι₀_cont hι₀_0 hι₀_1 hι₀_mem hpat_disj hstep_arc
    exact ⟨g, β₁, hβ₁, hgf.trans_le (min_le_left _ _), hball⟩
  have hinv : Dynamics.IsGenericSubset (Dynamics.inverseShadowingSet X Dynamics.tSClass) := by
    rw [Dynamics.inverseShadowingSet_eq_iInter]
    refine Dynamics.isGenericSubset_iInter_of_dense_open_ball
      (Dynamics.inverseShadowingWithSet X Dynamics.tSClass) fun n f ε hε ↦ ?_
    have hε' : 0 < min ε (1 / (n : ℝ)) :=
      lt_min hε (one_div_pos.mpr (Nat.cast_pos.mpr n.pos))
    obtain ⟨k, hk, U, g, β, W, coord, c, d, ι₀,
      hβ, hcd, hgf, _, hU_cover, hU_diam, hWU, hcoord,
      hι₀_cont, hι₀_0, hι₀_1, hι₀_mem, hpat_stable, _, hstep_arc⟩ := hpert f hε'
    obtain ⟨β₂, hβ₂, hball⟩ := inverseShadowingWithSet_ball_subset n k hk U g β W coord c d ι₀
      hβ hcd hU_cover (fun i x hx y hy ↦ (hU_diam i x hx y hy).trans_le (min_le_right _ _))
      hWU hcoord hι₀_cont hι₀_0 hι₀_1 hι₀_mem hpat_stable hstep_arc
    exact ⟨g, β₂, hβ₂, hgf.trans_le (min_le_left _ _), hball⟩
  refine ⟨hshad, hinv, ?_⟩
  rw [Dynamics.biShadowingSet_eq_inter]
  exact hshad.inter hinv

end BallInclusionsAndGenericity

end Papers.arxiv_2608_28845

end
