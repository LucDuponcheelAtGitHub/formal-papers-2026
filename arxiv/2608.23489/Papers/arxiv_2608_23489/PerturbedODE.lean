module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zak Sattar, "Geometric desingularisation of
the sharp-to-smooth travelling wave transition", arXiv:2608.23489 (v2),
https://arxiv.org/abs/2608.23489. Original paper copyright (c) 2026 Zak Sattar, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2608_23489.Defs

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof

/-!
# Autonomous ODE Flow Infrastructure on Compact Trapping Sets

Reusable local-to-global autonomous ODE existence, Grönwall uniqueness/stability, forward/backward
flow invariance on trapping regions, bidirectional trajectory gluing, and radial Lipschitz-cutoff
flows for `pertPhaseField2D n ε` used in the proof of Proposition 12 of
Zak Sattar, *Geometric desingularisation of the sharp-to-smooth travelling wave transition*
(`arXiv:2608.23489v2`, Section 2.5).

## Main declarations

- `Papers.arxiv_2608_23489.hasDerivWithinAt_Ici_of_Icc`
- `Papers.arxiv_2608_23489.eqOn_Icc_of_isIntegralCurve`
- `Papers.arxiv_2608_23489.exists_forward_sol_of_invariant`
- `Papers.arxiv_2608_23489.exists_backward_sol_of_invariant`
- `Papers.arxiv_2608_23489.glue_backward_forward`
- `Papers.arxiv_2608_23489.dist_le_forward_of_isIntegralCurve`
- `Papers.arxiv_2608_23489.exists_bound_lipschitz_pertPhaseField2D`
- `Papers.arxiv_2608_23489.cutoffPertField`
- `Papers.arxiv_2608_23489.exists_global_cutoff_sol`

## Source correspondence

- Section 2.5 (`\eqref{ode epsilon}`, Proposition 12): autonomous ODE infrastructure supporting the
  invariant-region and shooting constructions.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_23489

open Filter MeasureTheory Metric Set
open scoped ContDiff NNReal Topology

/-- Restriction of a `HasDerivWithinAt` property on `[a, b]` to `[t, ∞)` at any `t ∈ [a, b)`. -/
theorem hasDerivWithinAt_Ici_of_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} {v : E} {a b t : ℝ} (ht : t ∈ Ico a b)
    (h : HasDerivWithinAt γ v (Icc a b) t) : HasDerivWithinAt γ v (Ici t) t := by
  refine h.mono_of_mem_nhdsWithin ?_
  refine Filter.mem_of_superset (Filter.inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds ht.2))
    self_mem_nhdsWithin) ?_
  rintro s ⟨hlt, hge⟩
  exact ⟨ht.1.trans hge, hlt.le⟩

private lemma exists_local_sol_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : E → E} {R : ℝ} (hR : 0 < R) {L K : ℝ≥0}
    (hF_cont : ContinuousOn F (closedBall (0 : E) R))
    (hb : ∀ x ∈ closedBall (0 : E) R, ‖F x‖ ≤ L)
    (hl : LipschitzOnWith K F (closedBall (0 : E) R))
    (t₀ : ℝ) {p : E} (hp : p ∈ closedBall (0 : E) (R / 2)) :
    let τ : ℝ := R / (4 * ((L : ℝ) + 1))
    ∃ α : ℝ → E, α t₀ = p ∧
      (∀ t ∈ Icc (t₀ - τ) (t₀ + τ), α t ∈ closedBall (0 : E) R) ∧
      (∀ t ∈ Icc (t₀ - τ) (t₀ + τ),
        HasDerivWithinAt α (F (α t)) (Icc (t₀ - τ) (t₀ + τ)) t) ∧
      IsIntegralCurveOn α (fun _ ↦ F) (Ioo (t₀ - τ) (t₀ + τ)) := by
  intro τ
  have hτ : 0 < τ := div_pos hR (by positivity)
  set a : ℝ≥0 := ⟨R / 2, by positivity⟩
  set r : ℝ≥0 := ⟨R / 4, by positivity⟩
  have hsub : closedBall p (a : ℝ) ⊆ closedBall (0 : E) R := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm] at hx
    rw [mem_closedBall, dist_zero_right] at hp ⊢
    calc
      ‖x‖ ≤ ‖x - p‖ + ‖p‖ := norm_le_norm_sub_add x p
      _ ≤ (a : ℝ) + R / 2 := add_le_add hx hp
      _ = R := by change R / 2 + R / 2 = R; ring
  have hpl : IsPicardLindelof (fun _ ↦ F) (tmin := t₀ - τ) (tmax := t₀ + τ)
      ⟨t₀, ⟨by linarith, by linarith⟩⟩ p a r L K := by
    refine IsPicardLindelof.of_time_independent
      (fun x hx ↦ hb x (hsub hx)) (hl.mono hsub) ?_
    have hmax : max ((t₀ + τ) - t₀) (t₀ - (t₀ - τ)) = τ := by
      rw [add_sub_cancel_left, sub_sub_cancel, max_self]
    rw [hmax]
    calc
      (L : ℝ) * τ = ((L : ℝ) / ((L : ℝ) + 1)) * (R / 4) := by dsimp only [τ]; field_simp
      _ ≤ 1 * (R / 4) := mul_le_mul_of_nonneg_right
            ((div_le_one (by positivity : (0 : ℝ) < (L : ℝ) + 1)).mpr (by linarith)) (by positivity)
      _ = (a : ℝ) - (r : ℝ) := by change 1 * (R / 4) = R / 2 - R / 4; ring
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hpl (mem_closedBall_self r.2)
  have hmem_ball : ∀ t : ℝ, α.compProj t ∈ closedBall (0 : E) R := fun t ↦
    hsub (α.compProj_mem_closedBall hpl.mul_max_le)
  have hcomp_cont : Continuous (fun s : ℝ ↦ F (α.compProj s)) :=
    hF_cont.comp_continuous α.continuous_compProj hmem_ball
  have hderiv_all : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ p + ∫ s in t₀..u, F (α.compProj s))
      (F (α.compProj t)) t := fun t ↦ by
    simpa using (intervalIntegral.integral_hasDerivAt_right
      (hcomp_cont.intervalIntegrable t₀ t)
      (hcomp_cont.stronglyMeasurableAtFilter _ _) hcomp_cont.continuousAt).const_add p
  have heq_Icc : ∀ t ∈ Icc (t₀ - τ) (t₀ + τ),
      α.compProj t = p + ∫ s in t₀..t, F (α.compProj s) := fun t ht ↦ by
    have hstep := congrArg (fun f : ODE.FunSpace _ _ _ _ ↦ f ⟨t, ht⟩) hα
    have hproj : α.compProj t = α ⟨t, ht⟩ := by
      dsimp only [ODE.FunSpace.compProj_apply]; rw [projIcc_of_mem _ ht]
    rw [hproj, ← hstep, ODE.FunSpace.next_apply, ODE.picard_apply]
  have hα0 : α.compProj t₀ = p := by
    rw [heq_Icc t₀ ⟨by linarith, by linarith⟩, intervalIntegral.integral_same, add_zero]
  refine ⟨α.compProj, hα0, fun t _ ↦ hmem_ball t, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact (hderiv_all t).hasDerivWithinAt.congr_of_eventuallyEq
      (eventuallyEq_nhdsWithin_of_eqOn heq_Icc) (heq_Icc t ht)
  · exact ((hderiv_all t).congr_of_eventuallyEq
      (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo (t₀ - τ) (t₀ + τ),
        Ioo_mem_nhds ht.1 ht.2, fun s hs ↦ heq_Icc s (Ioo_subset_Icc_self hs)⟩)).hasDerivWithinAt

/-- Grönwall uniqueness for two integral curves of an autonomous locally Lipschitz vector field
staying inside a set `S` on `[a, b]` with equal initial value at `a`. -/
theorem eqOn_Icc_of_isIntegralCurve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {S : Set E} {K : ℝ≥0} (hl : LipschitzOnWith K F S)
    {a b : ℝ} {γ₁ γ₂ : ℝ → E}
    (h1_cont : ContinuousOn γ₁ (Icc a b))
    (h1_deriv : ∀ t ∈ Ico a b, HasDerivWithinAt γ₁ (F (γ₁ t)) (Ici t) t)
    (h1_mem : ∀ t ∈ Ico a b, γ₁ t ∈ S)
    (h2_cont : ContinuousOn γ₂ (Icc a b))
    (h2_deriv : ∀ t ∈ Ico a b, HasDerivWithinAt γ₂ (F (γ₂ t)) (Ici t) t)
    (h2_mem : ∀ t ∈ Ico a b, γ₂ t ∈ S)
    (ha : γ₁ a = γ₂ a) :
    EqOn γ₁ γ₂ (Icc a b) := fun _ ht ↦ by
  have h := dist_le_of_trajectories_ODE_of_mem (δ := 0) (fun _ _ ↦ hl)
    h1_cont h1_deriv h1_mem h2_cont h2_deriv h2_mem (by simp [ha]) _ ht
  simpa using h

/-- Global forward existence on `[0, ∞)` for an autonomous ODE on a positively invariant subset
`S` inside a closed ball of radius `R / 2`. -/
theorem exists_forward_sol_of_invariant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : E → E} {R : ℝ} (hR : 0 < R) {L K : ℝ≥0}
    (hF_cont : ContinuousOn F (closedBall (0 : E) R))
    (hb : ∀ x ∈ closedBall (0 : E) R, ‖F x‖ ≤ L)
    (hl : LipschitzOnWith K F (closedBall (0 : E) R))
    {S : Set E} (hS_sub : S ⊆ closedBall (0 : E) (R / 2))
    (hS_inv : ∀ (t₁ : ℝ) (α : ℝ → E), 0 ≤ t₁ → α 0 ∈ S →
      ContinuousOn α (Icc 0 t₁) →
      (∀ t ∈ Icc 0 t₁, α t ∈ closedBall (0 : E) R) →
      (∀ t ∈ Icc 0 t₁, HasDerivWithinAt α (F (α t)) (Icc 0 t₁) t) →
      ∀ t ∈ Icc 0 t₁, α t ∈ S)
    {p : E} (hp : p ∈ S) :
    ∃ γ : ℝ → E, γ 0 = p ∧ (∀ t : ℝ, 0 ≤ t → γ t ∈ S) ∧
      (∀ t : ℝ, 0 ≤ t → HasDerivWithinAt γ (F (γ t)) (Ici 0) t) ∧
      IsIntegralCurveOn γ (fun _ ↦ F) (Ioi 0) := by
  let τ : ℝ := R / (4 * ((L : ℝ) + 1))
  have hτ : 0 < τ := div_pos hR (by positivity)
  have hstep : ∀ k : ℕ, ∃ α : ℝ → E, α 0 = p ∧
      (∀ t ∈ Icc 0 (((k + 1 : ℕ) : ℝ) * τ), α t ∈ S) ∧
      (∀ t ∈ Icc 0 (((k + 1 : ℕ) : ℝ) * τ),
        HasDerivWithinAt α (F (α t)) (Icc 0 (((k + 1 : ℕ) : ℝ) * τ)) t) := by
    intro k
    induction k with
    | zero =>
      obtain ⟨β, hβ0, hβ_ball, hβd, _⟩ := exists_local_sol_ball hR hF_cont hb hl 0 (hS_sub hp)
      have hsub : Icc 0 (((0 + 1 : ℕ) : ℝ) * τ) ⊆ Icc (0 - τ) (0 + τ) := by
        simp only [Nat.cast_one, one_mul, zero_sub, zero_add]
        exact Icc_subset_Icc_left (by linarith)
      have hβd' : ∀ t ∈ Icc 0 (((0 + 1 : ℕ) : ℝ) * τ),
          HasDerivWithinAt β (F (β t)) (Icc 0 (((0 + 1 : ℕ) : ℝ) * τ)) t :=
        fun t ht ↦ (hβd t (hsub ht)).mono hsub
      exact ⟨β, hβ0, hS_inv _ β (by positivity) (by rw [hβ0]; exact hp)
        (fun t ht ↦ (hβd' t ht).continuousWithinAt) (fun t ht ↦ hβ_ball t (hsub ht)) hβd', hβd'⟩
    | succ k ih =>
      obtain ⟨α, hα0, hαS, hαd⟩ := ih
      let T : ℝ := ((k + 1 : ℕ) : ℝ) * τ
      have hT_pos : 0 < T := by dsimp only [T]; positivity
      have hk2_eq : ((k + 2 : ℕ) : ℝ) * τ = T + τ := by dsimp only [T]; push_cast; ring
      have hα_end_S : α T ∈ S := hαS T ⟨hT_pos.le, le_rfl⟩
      obtain ⟨β, hβ0, hβ_ball, hβd, _⟩ :=
        exists_local_sol_ball hR hF_cont hb hl T (hS_sub hα_end_S)
      let γ : ℝ → E := fun t ↦ if t ≤ T then α t else β t
      have hγ_le : ∀ t ≤ T, γ t = α t := fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h
      have hγ_ge : ∀ t ≥ T, γ t = β t := fun t ht ↦ by
        rcases eq_or_lt_of_le ht with rfl | hlt
        · rw [hγ_le T le_rfl, hβ0]
        · exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt)
      have hγ0 : γ 0 = p := by rw [hγ_le 0 hT_pos.le, hα0]
      have hγ_ball : ∀ t ∈ Icc 0 (((k + 2 : ℕ) : ℝ) * τ), γ t ∈ closedBall (0 : E) R := by
        intro t ht
        rw [hk2_eq] at ht
        rcases le_total t T with hle | hge
        · rw [hγ_le t hle]
          exact closedBall_subset_closedBall (by linarith) (hS_sub (hαS t ⟨ht.1, hle⟩))
        · rw [hγ_ge t hge]
          exact hβ_ball t ⟨by linarith, ht.2⟩
      have hγd : ∀ t ∈ Icc 0 (((k + 2 : ℕ) : ℝ) * τ),
          HasDerivWithinAt γ (F (γ t)) (Icc 0 (((k + 2 : ℕ) : ℝ) * τ)) t := by
        intro t ht
        rw [hk2_eq] at ht ⊢
        rcases lt_trichotomy t T with hlt | rfl | hgt
        · have h2 : HasDerivWithinAt γ (F (α t)) (Icc 0 T) t :=
            (hαd t ⟨ht.1, hlt.le⟩).congr_of_eventuallyEq
              (eventuallyEq_nhdsWithin_of_eqOn fun s hs ↦ hγ_le s hs.2) (hγ_le t hlt.le)
          have hnhds : Icc 0 T ∈ 𝓝[Icc 0 (T + τ)] t := by
            refine Filter.mem_of_superset (Filter.inter_mem
              (nhdsWithin_le_nhds (Iic_mem_nhds hlt)) self_mem_nhdsWithin) ?_
            rintro s ⟨hle, hs⟩; exact ⟨hs.1, hle⟩
          rw [hγ_le t hlt.le]
          exact h2.mono_of_mem_nhdsWithin hnhds
        · have hleft : HasDerivWithinAt γ (F (γ T)) (Icc 0 T) T := by
            rw [hγ_le T le_rfl]
            exact (hαd T ⟨hT_pos.le, le_rfl⟩).congr_of_eventuallyEq
              (eventuallyEq_nhdsWithin_of_eqOn fun s hs ↦ hγ_le s hs.2) (hγ_le T le_rfl)
          have hb_sub : Icc T (T + τ) ⊆ Icc (T - τ) (T + τ) := Icc_subset_Icc_left (by linarith)
          have h1 : HasDerivWithinAt β (F (β T)) (Icc T (T + τ)) T :=
            (hβd T ⟨by linarith, by linarith⟩).mono hb_sub
          have hright : HasDerivWithinAt γ (F (γ T)) (Icc T (T + τ)) T := by
            rw [hγ_ge T le_rfl]
            exact h1.congr_of_eventuallyEq
              (eventuallyEq_nhdsWithin_of_eqOn fun s hs ↦ hγ_ge s hs.1) (hγ_ge T le_rfl)
          rw [← Icc_union_Icc_eq_Icc hT_pos.le (by linarith : T ≤ T + τ)]
          exact hleft.union hright
        · have hb_sub : Icc T (T + τ) ⊆ Icc (T - τ) (T + τ) := Icc_subset_Icc_left (by linarith)
          have h2 : HasDerivWithinAt γ (F (β t)) (Icc T (T + τ)) t :=
            ((hβd t ⟨by linarith, ht.2⟩).mono hb_sub).congr_of_eventuallyEq
              (eventuallyEq_nhdsWithin_of_eqOn fun s hs ↦ hγ_ge s hs.1) (hγ_ge t hgt.le)
          have hnhds : Icc T (T + τ) ∈ 𝓝[Icc 0 (T + τ)] t := by
            refine Filter.mem_of_superset (Filter.inter_mem
              (nhdsWithin_le_nhds (Ioi_mem_nhds hgt)) self_mem_nhdsWithin) ?_
            rintro s ⟨hge, hs⟩; exact ⟨le_of_lt hge, hs.2⟩
          rw [hγ_ge t hgt.le]
          exact h2.mono_of_mem_nhdsWithin hnhds
      have hγ_cont : ContinuousOn γ (Icc 0 (((k + 2 : ℕ) : ℝ) * τ)) := fun t ht ↦
        (hγd t ht).continuousWithinAt
      exact ⟨γ, hγ0, hS_inv _ γ (by positivity) (by rw [hγ0]; exact hp) hγ_cont hγ_ball hγd, hγd⟩
  choose α hα0 hαS hαd using hstep
  let idx : ℝ → ℕ := fun t ↦ Nat.floor (t / τ)
  have hlt_idx : ∀ t : ℝ, 0 ≤ t → t < (((idx t + 1 : ℕ) : ℝ) * τ) := fun t _ ↦ by
    have hfl : t / τ < ((idx t + 1 : ℕ) : ℝ) := by
      dsimp only [idx]; push_cast; exact Nat.lt_floor_add_one (t / τ)
    exact (div_lt_iff₀ hτ).mp hfl
  have hagree : ∀ (k m : ℕ) {t : ℝ}, 0 ≤ t → t ≤ (((k + 1 : ℕ) : ℝ) * τ) →
      t ≤ (((m + 1 : ℕ) : ℝ) * τ) → α k t = α m t := by
    suffices hle : ∀ (k m : ℕ), k ≤ m → ∀ {t : ℝ}, 0 ≤ t → t ≤ (((k + 1 : ℕ) : ℝ) * τ) →
        α k t = α m t by
      intro k m t ht hk hm
      rcases le_total k m with hkm | hmk
      · exact hle k m hkm ht hk
      · exact (hle m k hmk ht hm).symm
    intro k m hkm t ht htk
    have hkm_le : (((k + 1 : ℕ) : ℝ) * τ) ≤ (((m + 1 : ℕ) : ℝ) * τ) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.add_le_add_right hkm 1)) hτ.le
    have hsub : Icc 0 (((k + 1 : ℕ) : ℝ) * τ) ⊆ Icc 0 (((m + 1 : ℕ) : ℝ) * τ) :=
      Icc_subset_Icc_right hkm_le
    refine eqOn_Icc_of_isIntegralCurve hl
      (fun s hs ↦ (hαd k s hs).continuousWithinAt)
      (fun s hs ↦ hasDerivWithinAt_Ici_of_Icc hs (hαd k s (Ico_subset_Icc_self hs)))
      (fun s hs ↦ closedBall_subset_closedBall (by linarith)
        (hS_sub (hαS k s (Ico_subset_Icc_self hs))))
      (fun s hs ↦ (hαd m s (hsub hs)).continuousWithinAt.mono hsub)
      (fun s hs ↦ hasDerivWithinAt_Ici_of_Icc hs
        ((hαd m s (hsub (Ico_subset_Icc_self hs))).mono hsub))
      (fun s hs ↦ closedBall_subset_closedBall (by linarith)
        (hS_sub (hαS m s (hsub (Ico_subset_Icc_self hs)))))
      (by rw [hα0 k, hα0 m]) ⟨ht, htk⟩
  let γ : ℝ → E := fun t ↦ α (idx t) t
  have hγ_eq_α : ∀ (k : ℕ) {t : ℝ}, 0 ≤ t → t ≤ (((k + 1 : ℕ) : ℝ) * τ) → γ t = α k t :=
    fun k t ht htk ↦ hagree (idx t) k ht (hlt_idx t ht).le htk
  refine ⟨γ, by rw [hγ_eq_α 0 le_rfl (by positivity), hα0 0],
    fun t ht ↦ by rw [hγ_eq_α (idx t) ht (hlt_idx t ht).le]; exact hαS _ _ ⟨ht, (hlt_idx t ht).le⟩,
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · let k : ℕ := idx t
    have h2 : HasDerivWithinAt γ (F (γ t)) (Icc 0 (((k + 1 : ℕ) : ℝ) * τ)) t := by
      rw [hγ_eq_α k ht (hlt_idx t ht).le]
      exact (hαd k t ⟨ht, (hlt_idx t ht).le⟩).congr_of_eventuallyEq
        (eventuallyEq_nhdsWithin_of_eqOn fun s hs ↦ hγ_eq_α k hs.1 hs.2)
        (hγ_eq_α k ht (hlt_idx t ht).le)
    have hnhds : Icc 0 (((k + 1 : ℕ) : ℝ) * τ) ∈ 𝓝[Ici 0] t := by
      refine Filter.mem_of_superset (Filter.inter_mem
        (nhdsWithin_le_nhds (Iio_mem_nhds (hlt_idx t ht))) self_mem_nhdsWithin) ?_
      rintro s ⟨hlt, hs⟩; exact ⟨hs, hlt.le⟩
    exact h2.mono_of_mem_nhdsWithin hnhds
  · let k : ℕ := idx t
    have h2 : HasDerivWithinAt γ (F (γ t)) (Icc 0 (((k + 1 : ℕ) : ℝ) * τ)) t := by
      rw [hγ_eq_α k ht.le (hlt_idx t ht.le).le]
      exact (hαd k t ⟨ht.le, (hlt_idx t ht.le).le⟩).congr_of_eventuallyEq
        (eventuallyEq_nhdsWithin_of_eqOn fun s hs ↦ hγ_eq_α k hs.1 hs.2)
        (hγ_eq_α k ht.le (hlt_idx t ht.le).le)
    exact (h2.hasDerivAt (Icc_mem_nhds ht (hlt_idx t ht.le))).hasDerivWithinAt

/-- Global backward existence on `(-∞, 0]` for an autonomous ODE on a negatively invariant subset
`W` inside a closed ball of radius `R / 2`. -/
theorem exists_backward_sol_of_invariant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : E → E} {R : ℝ} (hR : 0 < R) {L K : ℝ≥0}
    (hF_cont : ContinuousOn F (closedBall (0 : E) R))
    (hb : ∀ x ∈ closedBall (0 : E) R, ‖F x‖ ≤ L)
    (hl : LipschitzOnWith K F (closedBall (0 : E) R))
    {W : Set E} (hW_sub : W ⊆ closedBall (0 : E) (R / 2))
    (hW_inv : ∀ (t₁ : ℝ) (α : ℝ → E), 0 ≤ t₁ → α 0 ∈ W →
      ContinuousOn α (Icc (-t₁) 0) →
      (∀ t ∈ Icc (-t₁) 0, α t ∈ closedBall (0 : E) R) →
      (∀ t ∈ Icc (-t₁) 0, HasDerivWithinAt α (F (α t)) (Icc (-t₁) 0) t) →
      ∀ t ∈ Icc (-t₁) 0, α t ∈ W)
    {p : E} (hp : p ∈ W) :
    ∃ γ : ℝ → E, γ 0 = p ∧ (∀ t : ℝ, t ≤ 0 → γ t ∈ W) ∧
      (∀ t : ℝ, t ≤ 0 → HasDerivWithinAt γ (F (γ t)) (Iic 0) t) ∧
      IsIntegralCurveOn γ (fun _ ↦ F) (Iio 0) := by
  have hneg_cont : ContinuousOn (-F) (closedBall (0 : E) R) := hF_cont.neg
  have hneg_b : ∀ x ∈ closedBall (0 : E) R, ‖(-F) x‖ ≤ L := fun x hx ↦ by
    simpa using hb x hx
  have hneg_l : LipschitzOnWith K (-F) (closedBall (0 : E) R) := hl.neg
  obtain ⟨β, hβ0, hβW, hβd, hβ_ic⟩ :=
    exists_forward_sol_of_invariant hR hneg_cont hneg_b hneg_l hW_sub
      (fun t₁ α ht₁ h0 hcont hball hd t ht ↦ by
        let α' : ℝ → E := fun s ↦ α (-s)
        have hmap : MapsTo (fun s : ℝ ↦ -s) (Icc (-t₁) 0) (Icc 0 t₁) := fun s hs ↦
          ⟨neg_nonneg.mpr hs.2, neg_le.mp hs.1⟩
        have hα'0 : α' 0 ∈ W := by simpa [α'] using h0
        have hα'cont : ContinuousOn α' (Icc (-t₁) 0) :=
          hcont.comp continuous_neg.continuousOn hmap
        have hα'ball : ∀ s ∈ Icc (-t₁) 0, α' s ∈ closedBall (0 : E) R := fun s hs ↦
          hball (-s) (hmap hs)
        have hα'd : ∀ s ∈ Icc (-t₁) 0, HasDerivWithinAt α' (F (α' s)) (Icc (-t₁) 0) s := by
          intro s hs
          have h1 := ((hd (-s) (hmap hs)).scomp s (hasDerivAt_neg s).hasDerivWithinAt hmap)
          simpa [α', Function.comp_def] using h1
        have hres := hW_inv t₁ α' ht₁ hα'0 hα'cont hα'ball hα'd (-t)
          ⟨neg_le_neg ht.2, neg_nonpos.mpr ht.1⟩
        simpa [α'] using hres) hp
  refine ⟨fun t ↦ β (-t), by simpa using hβ0, fun t ht ↦ hβW (-t) (neg_nonneg.mpr ht),
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hmap : MapsTo (fun s : ℝ ↦ -s) (Iic 0) (Ici 0) := fun _ hs ↦ neg_nonneg.mpr hs
    simpa [Function.comp_def] using
      ((hβd (-t) (neg_nonneg.mpr ht)).scomp t (hasDerivAt_neg t).hasDerivWithinAt hmap)
  · simpa [Function.comp_def] using
      ((hβ_ic (-t) (neg_pos.mpr ht)).hasDerivAt (Ioi_mem_nhds (neg_pos.mpr ht))).scomp t
        (hasDerivAt_neg t) |>.hasDerivWithinAt

/-- Gluing a backward integral curve on `(-∞, 0]` and a forward integral curve on `[0, ∞)`
that agree at `0` into a global `IsIntegralCurve`. -/
theorem glue_backward_forward {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {γ₁ γ₂ : ℝ → E} (h0 : γ₁ 0 = γ₂ 0)
    (h1_ic : IsIntegralCurveOn γ₁ (fun _ ↦ F) (Iio 0))
    (h1_zero : HasDerivWithinAt γ₁ (F (γ₁ 0)) (Iic 0) 0)
    (h2_ic : IsIntegralCurveOn γ₂ (fun _ ↦ F) (Ioi 0))
    (h2_zero : HasDerivWithinAt γ₂ (F (γ₂ 0)) (Ici 0) 0) :
    let γ : ℝ → E := fun t ↦ if t ≤ 0 then γ₁ t else γ₂ t
    IsIntegralCurve γ (fun _ ↦ F) ∧ (∀ t ≤ 0, γ t = γ₁ t) ∧ (∀ t ≥ 0, γ t = γ₂ t) := by
  intro γ
  have hγ_le : ∀ t ≤ 0, γ t = γ₁ t := fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h
  have hγ_ge : ∀ t ≥ 0, γ t = γ₂ t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · rw [hγ_le 0 le_rfl, h0]
    · exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt)
  refine ⟨fun t ↦ ?_, hγ_le, hγ_ge⟩
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · have hev : γ =ᶠ[𝓝 t] γ₁ := by
      filter_upwards [Iio_mem_nhds hlt] with s (hs : s < 0) using hγ_le s hs.le
    rw [hγ_le t hlt.le]
    exact ((h1_ic t hlt).hasDerivAt (Iio_mem_nhds hlt)).congr_of_eventuallyEq hev
  · have hleft : HasDerivWithinAt γ (F (γ 0)) (Iic 0) 0 := by
      rw [hγ_le 0 le_rfl]
      exact h1_zero.congr_of_eventuallyEq
        (eventuallyEq_nhdsWithin_of_eqOn fun s hs ↦ hγ_le s hs) (hγ_le 0 le_rfl)
    have hright : HasDerivWithinAt γ (F (γ 0)) (Ici 0) 0 := by
      rw [hγ_ge 0 le_rfl]
      exact h2_zero.congr_of_eventuallyEq
        (eventuallyEq_nhdsWithin_of_eqOn fun s hs ↦ hγ_ge s hs) (hγ_ge 0 le_rfl)
    have hunion : HasDerivWithinAt γ (F (γ 0)) (Iic 0 ∪ Ici 0) 0 := hleft.union hright
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    exact hunion
  · have hev : γ =ᶠ[𝓝 t] γ₂ := by
      filter_upwards [Ioi_mem_nhds hgt] with s (hs : 0 < s) using hγ_ge s hs.le
    rw [hγ_ge t hgt.le]
    exact ((h2_ic t hgt).hasDerivAt (Ioi_mem_nhds hgt)).congr_of_eventuallyEq hev

/-- Grönwall continuous-dependence estimate for two integral curves staying inside `S` on
`[0, T]`. -/
theorem dist_le_forward_of_isIntegralCurve {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → E} {S : Set E} {K : ℝ≥0} (hl : LipschitzOnWith K F S)
    {γ₁ γ₂ : ℝ → E} {T : ℝ} (hT : 0 ≤ T)
    (h1_cont : ContinuousOn γ₁ (Icc 0 T))
    (h1_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt γ₁ (F (γ₁ t)) (Ici t) t)
    (h1_mem : ∀ t ∈ Ico 0 T, γ₁ t ∈ S)
    (h2_cont : ContinuousOn γ₂ (Icc 0 T))
    (h2_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt γ₂ (F (γ₂ t)) (Ici t) t)
    (h2_mem : ∀ t ∈ Ico 0 T, γ₂ t ∈ S) :
    dist (γ₁ T) (γ₂ T) ≤ dist (γ₁ 0) (γ₂ 0) * Real.exp ((K : ℝ) * T) := by
  have h := dist_le_of_trajectories_ODE_of_mem (fun _ _ ↦ hl)
    h1_cont h1_deriv h1_mem h2_cont h2_deriv h2_mem le_rfl T ⟨hT, le_rfl⟩
  simpa using h

/-- Uniform norm bound and Lipschitz constant for `pertPhaseField2D n ε` on any closed ball
`closedBall 0 R`. -/
theorem exists_bound_lipschitz_pertPhaseField2D (n : ℕ) (ε R : ℝ) :
    ∃ L K : ℝ≥0,
      (∀ x ∈ closedBall (0 : ℝ × ℝ) R, ‖pertPhaseField2D n ε x‖ ≤ L) ∧
      LipschitzOnWith K (pertPhaseField2D n ε) (closedBall (0 : ℝ × ℝ) R) := by
  have hsmooth : ContDiff ℝ 1 (pertPhaseField2D n ε) :=
    (contDiff_pertPhaseField2D n ε).of_le (by simp)
  have hcont : Continuous (pertPhaseField2D n ε) := hsmooth.continuous
  obtain ⟨B₁, hB₁⟩ := (isCompact_closedBall (0 : ℝ × ℝ) R).exists_bound_of_continuousOn
    hcont.continuousOn
  have hfderiv_cont : Continuous (fun x : ℝ × ℝ ↦ fderiv ℝ (pertPhaseField2D n ε) x) :=
    hsmooth.continuous_fderiv one_ne_zero
  obtain ⟨B₂, hB₂⟩ := (isCompact_closedBall (0 : ℝ × ℝ) R).exists_bound_of_continuousOn
    hfderiv_cont.continuousOn
  refine ⟨⟨max B₁ 0, le_max_right _ _⟩, ⟨max B₂ 0, le_max_right _ _⟩, fun x hx ↦ ?_, ?_⟩
  · exact (hB₁ x hx).trans (le_max_left _ _)
  · refine (convex_closedBall (0 : ℝ × ℝ) R).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x _ ↦ hsmooth.differentiable one_ne_zero x) (fun x hx ↦ ?_)
    change ‖fderiv ℝ (pertPhaseField2D n ε) x‖ ≤ max B₂ 0
    exact (hB₂ x hx).trans (le_max_left _ _)

/-- Radial Lipschitz cutoff of `pertPhaseField2D n ε` equal to `pertPhaseField2D n ε` on
`closedBall 0 R` and vanishing outside `closedBall 0 (R + 1)`. -/
noncomputable def cutoffPertField (n : ℕ) (ε R : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  max 0 (min 1 (R + 1 - ‖p‖)) • pertPhaseField2D n ε p

/-- Definitional expansion of `cutoffPertField`. -/
theorem cutoffPertField_def (n : ℕ) (ε R : ℝ) (p : ℝ × ℝ) :
    cutoffPertField n ε R p = max 0 (min 1 (R + 1 - ‖p‖)) • pertPhaseField2D n ε p := by
  rw [cutoffPertField]

/-- On `closedBall 0 R`, `cutoffPertField n ε R` agrees with `pertPhaseField2D n ε`. -/
theorem cutoffPertField_eq_of_mem_closedBall {n : ℕ} {ε R : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ closedBall (0 : ℝ × ℝ) R) :
    cutoffPertField n ε R p = pertPhaseField2D n ε p := by
  rw [mem_closedBall, dist_zero_right] at hp
  dsimp only [cutoffPertField]
  rw [min_eq_left (by linarith), max_eq_right zero_le_one, one_smul]

/-- Global existence (for all `t : ℝ`) and Lipschitz constant on `closedBall 0 (R + 1)` for
integral curves of `cutoffPertField n ε R` starting in `closedBall 0 (R + 1)`. -/
theorem exists_global_cutoff_sol (n : ℕ) (ε R : ℝ) (hR : 0 < R) :
    ∃ K : ℝ≥0,
      LipschitzOnWith K (cutoffPertField n ε R) (closedBall (0 : ℝ × ℝ) (R + 1)) ∧
      ∀ p ∈ closedBall (0 : ℝ × ℝ) (R + 1),
        ∃ γ : ℝ → ℝ × ℝ, γ 0 = p ∧
          (∀ t : ℝ, γ t ∈ closedBall (0 : ℝ × ℝ) (R + 1)) ∧
          IsIntegralCurve γ (fun _ ↦ cutoffPertField n ε R) := by
  let R_big : ℝ := 2 * (R + 2)
  have hR_big : 0 < R_big := by dsimp only [R_big]; linarith
  obtain ⟨L, K₀, hb, hl⟩ := exists_bound_lipschitz_pertPhaseField2D n ε R_big
  have hχ_nonneg : ∀ x : ℝ × ℝ, 0 ≤ max 0 (min 1 (R + 1 - ‖x‖)) := fun _ ↦ le_max_left _ _
  have hχ_le_one : ∀ x : ℝ × ℝ, max 0 (min 1 (R + 1 - ‖x‖)) ≤ 1 := fun x ↦
    max_le zero_le_one (min_le_left _ _)
  have hχ_lip : LipschitzWith 1 (fun x : ℝ × ℝ ↦ max 0 (min 1 (R + 1 - ‖x‖))) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    have hmax_le : ∀ u v : ℝ, |max 0 u - max 0 v| ≤ |u - v| := fun u v ↦ by
      rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
      · rw [max_eq_right hu, max_eq_right hv]
      · rw [max_eq_right hu, max_eq_left hv, sub_zero, abs_of_nonneg hu,
          abs_of_nonneg (by linarith)]; linarith
      · rw [max_eq_left hu, max_eq_right hv, zero_sub, abs_neg, abs_of_nonneg hv,
          abs_of_nonpos (by linarith)]; linarith
      · rw [max_eq_left hu, max_eq_left hv, sub_self, abs_zero]; exact abs_nonneg _
    have hmin_le : ∀ u v : ℝ, |min 1 u - min 1 v| ≤ |u - v| := fun u v ↦ by
      rcases le_total 1 u with hu | hu <;> rcases le_total 1 v with hv | hv
      · rw [min_eq_left hu, min_eq_left hv, sub_self, abs_zero]; exact abs_nonneg _
      · rw [min_eq_left hu, min_eq_right hv, abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith)]; linarith
      · rw [min_eq_right hu, min_eq_left hv, abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith)]; linarith
      · rw [min_eq_right hu, min_eq_right hv]
    calc
      |max 0 (min 1 (R + 1 - ‖x‖)) - max 0 (min 1 (R + 1 - ‖y‖))|
          ≤ |min 1 (R + 1 - ‖x‖) - min 1 (R + 1 - ‖y‖)| := hmax_le _ _
      _ ≤ |(R + 1 - ‖x‖) - (R + 1 - ‖y‖)| := hmin_le _ _
      _ = |‖y‖ - ‖x‖| := by ring_nf
      _ ≤ ‖y - x‖ := abs_norm_sub_norm_le y x
      _ = ‖x - y‖ := norm_sub_rev y x
  let K : ℝ≥0 := K₀ + L
  have hcut_lip_big :
      LipschitzOnWith K (cutoffPertField n ε R) (closedBall (0 : ℝ × ℝ) R_big) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    dsimp only [cutoffPertField]
    set a := max 0 (min 1 (R + 1 - ‖x‖))
    set b := max 0 (min 1 (R + 1 - ‖y‖))
    have hsplit : a • pertPhaseField2D n ε x - b • pertPhaseField2D n ε y =
        a • (pertPhaseField2D n ε x - pertPhaseField2D n ε y) +
          (a - b) • pertPhaseField2D n ε y := by
      rw [smul_sub, sub_smul]; abel
    rw [hsplit]
    have h1 : ‖a • (pertPhaseField2D n ε x - pertPhaseField2D n ε y)‖ ≤ (K₀ : ℝ) * ‖x - y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (hχ_nonneg x)]
      calc
        a * ‖pertPhaseField2D n ε x - pertPhaseField2D n ε y‖
            ≤ 1 * ((K₀ : ℝ) * dist x y) :=
              mul_le_mul (hχ_le_one x) (hl.dist_le_mul x hx y hy) (norm_nonneg _) zero_le_one
        _ = (K₀ : ℝ) * ‖x - y‖ := by rw [one_mul, dist_eq_norm]
    have h2 : ‖(a - b) • pertPhaseField2D n ε y‖ ≤ (L : ℝ) * ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have hab : |a - b| ≤ ‖x - y‖ := by
        simpa [Real.dist_eq, dist_eq_norm] using hχ_lip.dist_le_mul x y
      calc
        |a - b| * ‖pertPhaseField2D n ε y‖
            ≤ ‖x - y‖ * (L : ℝ) := mul_le_mul hab (hb y hy) (norm_nonneg _) (norm_nonneg _)
        _ = (L : ℝ) * ‖x - y‖ := mul_comm _ _
    calc
      ‖a • (pertPhaseField2D n ε x - pertPhaseField2D n ε y) +
          (a - b) • pertPhaseField2D n ε y‖
          ≤ ‖a • (pertPhaseField2D n ε x - pertPhaseField2D n ε y)‖ +
              ‖(a - b) • pertPhaseField2D n ε y‖ := norm_add_le _ _
      _ ≤ (K₀ : ℝ) * ‖x - y‖ + (L : ℝ) * ‖x - y‖ := add_le_add h1 h2
      _ = ((K : ℝ)) * ‖x - y‖ := by dsimp only [K]; push_cast; ring
  have hcut_b_big : ∀ x ∈ closedBall (0 : ℝ × ℝ) R_big, ‖cutoffPertField n ε R x‖ ≤ L := by
    intro x hx
    dsimp only [cutoffPertField]
    rw [norm_smul, Real.norm_of_nonneg (hχ_nonneg x)]
    exact (mul_le_mul_of_nonneg_right (hχ_le_one x) (norm_nonneg _)).trans
      (by rw [one_mul]; exact hb x hx)
  have hball_sub : closedBall (0 : ℝ × ℝ) (R + 1) ⊆ closedBall (0 : ℝ × ℝ) (R_big / 2) :=
    closedBall_subset_closedBall (by dsimp only [R_big]; linarith)
  have hball_sub_big : closedBall (0 : ℝ × ℝ) (R + 1) ⊆ closedBall (0 : ℝ × ℝ) R_big :=
    closedBall_subset_closedBall (by dsimp only [R_big]; linarith)
  have hcut_cont : ContinuousOn (cutoffPertField n ε R) (closedBall (0 : ℝ × ℝ) R_big) :=
    hcut_lip_big.continuousOn
  have hinv_sign : ∀ (σ : ℝ), (σ = 1 ∨ σ = -1) →
      ∀ (t₁ : ℝ) (α : ℝ → ℝ × ℝ), 0 ≤ t₁ →
      α 0 ∈ closedBall (0 : ℝ × ℝ) (R + 1) →
      ContinuousOn α (Icc 0 t₁) →
      (∀ t ∈ Icc 0 t₁, α t ∈ closedBall (0 : ℝ × ℝ) R_big) →
      (∀ t ∈ Icc 0 t₁, HasDerivWithinAt α (σ • cutoffPertField n ε R (α t)) (Icc 0 t₁) t) →
      ∀ t ∈ Icc 0 t₁, α t ∈ closedBall (0 : ℝ × ℝ) (R + 1) := by
    intro σ hσ t₁ α _ h0 hcont hball hd t ht
    by_contra hnot
    rw [mem_closedBall, dist_zero_right, not_le] at hnot
    let S_out : Set ℝ := Icc 0 t ∩ (fun s ↦ ‖α s‖) ⁻¹' Ici (R + 1)
    have hS_closed : IsClosed S_out :=
      (hcont.norm.mono (Icc_subset_Icc_right ht.2)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Ici
    have hS_bdd : BddBelow S_out := ⟨0, fun s (hs : s ∈ S_out) ↦ hs.1.1⟩
    let tStar : ℝ := sInf S_out
    have htStar_mem : tStar ∈ S_out :=
      hS_closed.csInf_mem ⟨t, ⟨ht.1, le_rfl⟩, hnot.le⟩ hS_bdd
    have htStar_nonneg : 0 ≤ tStar := htStar_mem.1.1
    have hcut_zero : σ • cutoffPertField n ε R (α tStar) = 0 := by
      dsimp only [cutoffPertField]
      have hst : R + 1 ≤ ‖α tStar‖ := htStar_mem.2
      change R + 1 ≤ ‖α tStar‖ at hst
      have hle0 : R + 1 - ‖α tStar‖ ≤ 0 := by linarith
      rw [min_eq_right (by linarith : R + 1 - ‖α tStar‖ ≤ 1), max_eq_left hle0,
        zero_smul, smul_zero]
    have hlip_σ : LipschitzOnWith K (fun x ↦ σ • cutoffPertField n ε R x)
        (closedBall (0 : ℝ × ℝ) R_big) := by
      rcases hσ with rfl | rfl
      · simpa using hcut_lip_big
      · rw [show (fun x ↦ (-1 : ℝ) • cutoffPertField n ε R x) = -cutoffPertField n ε R from
          funext fun x ↦ neg_one_smul ℝ _]
        exact hcut_lip_big.neg
    have hsub_t : Icc tStar t ⊆ Icc 0 t₁ := Icc_subset_Icc htStar_nonneg ht.2
    have hsub_0 : Icc 0 tStar ⊆ Icc 0 t₁ := Icc_subset_Icc_right (htStar_mem.1.2.trans ht.2)
    have heq_const : EqOn α (fun _ ↦ α tStar) (Icc tStar t) :=
      eqOn_Icc_of_isIntegralCurve hlip_σ
        (hcont.mono hsub_t)
        (fun s hs ↦ hasDerivWithinAt_Ici_of_Icc hs
          ((hd s (hsub_t (Ico_subset_Icc_self hs))).mono hsub_t))
        (fun s hs ↦ hball s (hsub_t (Ico_subset_Icc_self hs)))
        continuousOn_const
        (fun _ _ ↦ by rw [hcut_zero]; exact (hasDerivAt_const _ (α tStar)).hasDerivWithinAt)
        (fun _ _ ↦ hball tStar (hsub_0 ⟨htStar_nonneg, le_rfl⟩))
        rfl
    have hαt_eq : α t = α tStar := heq_const ⟨htStar_mem.1.2, le_rfl⟩
    have hnorm_eq : ‖α tStar‖ = R + 1 := by
      refine le_antisymm ?_ htStar_mem.2
      rcases eq_or_lt_of_le htStar_nonneg with ht0 | htStar_pos
      · rw [← ht0]
        simpa [mem_closedBall, dist_zero_right] using h0
      · have hseq_lim : Tendsto (fun k : ℕ ↦ tStar - tStar / ((k : ℝ) + 2)) atTop (𝓝 tStar) := by
          have h1 : Tendsto (fun k : ℕ ↦ tStar / ((k : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using tendsto_const_nhds.sub h1
        have hseq_mem : ∀ k : ℕ, tStar - tStar / ((k : ℝ) + 2) ∈ Ico 0 tStar := fun k ↦ by
          have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
          have hlt_1 : (1 : ℝ) / ((k : ℝ) + 2) < 1 := by
            rw [div_lt_one hk_pos]; linarith [Nat.cast_nonneg (α := ℝ) k]
          refine ⟨?_, ?_⟩
          · have : tStar / ((k : ℝ) + 2) ≤ tStar := by
              simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hlt_1.le htStar_pos.le
            linarith
          · linarith [div_pos htStar_pos hk_pos]
        have hlt_ball : ∀ k : ℕ, ‖α (tStar - tStar / ((k : ℝ) + 2))‖ ≤ R + 1 := fun k ↦ by
          by_contra hge
          push Not at hge
          have hmem_s : tStar - tStar / ((k : ℝ) + 2) ∈ S_out :=
            ⟨⟨(hseq_mem k).1, (hseq_mem k).2.le.trans htStar_mem.1.2⟩, hge.le⟩
          linarith [csInf_le hS_bdd hmem_s, (hseq_mem k).2]
        have hcont_tStar : ContinuousWithinAt (fun s ↦ ‖α s‖) (Icc 0 t₁) tStar :=
          (hcont.norm tStar (hsub_0 ⟨htStar_nonneg, le_rfl⟩))
        have hlim_norm := hcont_tStar.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hseq_lim,
          Filter.Eventually.of_forall fun k ↦ hsub_0 ⟨(hseq_mem k).1, (hseq_mem k).2.le⟩⟩)
        exact le_of_tendsto' hlim_norm hlt_ball
    rw [hαt_eq, hnorm_eq] at hnot
    linarith
  have hinv_fwd : ∀ (t₁ : ℝ) (α : ℝ → ℝ × ℝ), 0 ≤ t₁ →
      α 0 ∈ closedBall (0 : ℝ × ℝ) (R + 1) →
      ContinuousOn α (Icc 0 t₁) →
      (∀ t ∈ Icc 0 t₁, α t ∈ closedBall (0 : ℝ × ℝ) R_big) →
      (∀ t ∈ Icc 0 t₁, HasDerivWithinAt α (cutoffPertField n ε R (α t)) (Icc 0 t₁) t) →
      ∀ t ∈ Icc 0 t₁, α t ∈ closedBall (0 : ℝ × ℝ) (R + 1) :=
    fun t₁ α ht₁ h0 hcont hball hd t ht ↦ hinv_sign 1 (Or.inl rfl) t₁ α ht₁ h0 hcont hball
      (fun s hs ↦ by simpa using hd s hs) t ht
  have hinv_bwd : ∀ (t₁ : ℝ) (α : ℝ → ℝ × ℝ), 0 ≤ t₁ →
      α 0 ∈ closedBall (0 : ℝ × ℝ) (R + 1) →
      ContinuousOn α (Icc (-t₁) 0) →
      (∀ t ∈ Icc (-t₁) 0, α t ∈ closedBall (0 : ℝ × ℝ) R_big) →
      (∀ t ∈ Icc (-t₁) 0, HasDerivWithinAt α (cutoffPertField n ε R (α t)) (Icc (-t₁) 0) t) →
      ∀ t ∈ Icc (-t₁) 0, α t ∈ closedBall (0 : ℝ × ℝ) (R + 1) := by
    intro t₁ α ht₁ h0 hcont hball hd t ht
    let β : ℝ → ℝ × ℝ := fun s ↦ α (-s)
    have hmap : MapsTo (fun s : ℝ ↦ -s) (Icc 0 t₁) (Icc (-t₁) 0) := fun s hs ↦
      ⟨neg_le_neg hs.2, neg_nonpos.mpr hs.1⟩
    have hβ_in := hinv_sign (-1) (Or.inr rfl) t₁ β ht₁ (by simpa [β] using h0)
      (hcont.comp continuous_neg.continuousOn hmap)
      (fun s hs ↦ hball (-s) (hmap hs))
      (fun s hs ↦ by
        have h1 := ((hd (-s) (hmap hs)).scomp s (hasDerivAt_neg s).hasDerivWithinAt hmap)
        simpa [β, Function.comp_def, neg_one_smul] using h1)
      (-t) ⟨neg_nonneg.mpr ht.2, neg_le.mp ht.1⟩
    simpa [β] using hβ_in
  refine ⟨K, hcut_lip_big.mono hball_sub_big, fun p hp ↦ ?_⟩
  obtain ⟨γ_fwd, hfwd0, hfwdS, hfwd_d, hfwd_ic⟩ := exists_forward_sol_of_invariant
    (S := closedBall (0 : ℝ × ℝ) (R + 1)) hR_big hcut_cont hcut_b_big hcut_lip_big
    hball_sub hinv_fwd hp
  obtain ⟨γ_bwd, hbwd0, hbwdS, hbwd_d, hbwd_ic⟩ := exists_backward_sol_of_invariant
    (W := closedBall (0 : ℝ × ℝ) (R + 1)) hR_big hcut_cont hcut_b_big hcut_lip_big
    hball_sub hinv_bwd hp
  let γ_all : ℝ → ℝ × ℝ := fun t ↦ if t ≤ 0 then γ_bwd t else γ_fwd t
  obtain ⟨hγ_all_ic, hle, hge⟩ :=
    glue_backward_forward (hbwd0.trans hfwd0.symm) hbwd_ic (hbwd_d 0 le_rfl)
      hfwd_ic (hfwd_d 0 le_rfl)
  refine ⟨γ_all, by simp [γ_all, hbwd0], fun t ↦ ?_, hγ_all_ic⟩
  dsimp only [γ_all]
  split_ifs with ht
  · exact hbwdS t ht
  · exact hfwdS t (le_of_not_ge ht)

end Papers.arxiv_2608_23489
