module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pravesh K. Kothari, Andrew D. Lin, "An
   Approximate Cauchy-Schwarz Inequality and Improved Bounds for Sherali-Adams Refutation of
   Semirandom CSPs", arXiv:2608.18048v1, https://arxiv.org/abs/2608.18048. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2608_18048.RandomCertHelpers

import Mathlib.Probability.Independence.Integration

/-!
# Random Kikuchi Spectral Norm Bound (Fact A.1 / `[AOW15, Lemma A.5]`)

This module proves Fact A.1 of `arXiv:2608.18048v1` under standard
Lean axioms via the 3-class Kikuchi trace method (`expected_trace_bound_pair`) conditioned on the
clause hypergraph $\mathcal{H}$.

## Main declarations

- `random_kikuchi_spectral_norm_whp`.
-/

public section
noncomputable section

namespace Papers.arxiv_2608_18048

open Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal Matrix.Norms.L2Operator

/-! ### 3. Fact A.1: Spectral Norm of Random Kikuchi Matrix (`[AOW15, Lemma A.5]`) -/

/-- Almost-sure $\pm 1$ property of any random variable with law `rademacherMeasure`. -/
lemma hasLaw_rademacher_ae_eq_one_or_neg_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X rademacherMeasure P) :
    ∀ᵐ ω ∂P, X ω = 1 ∨ X ω = -1 := by
  have hcompl : P (X ⁻¹' ({(-1 : ℝ), 1} : Set ℝ)ᶜ) = 0 := by
    rw [← Measure.map_apply_of_aemeasurable hX.aemeasurable
      ((Set.Finite.isClosed (by simp)).isOpen_compl.measurableSet),
      hX.map_eq, TauCeti.Probability.rademacherMeasure_eq]
    simp
  filter_upwards [ae_iff.mpr hcompl] with ω hω
  rcases (by simpa using hω : X ω = -1 ∨ X ω = 1) with h1 | h1 <;> simp [h1]

/-- Conditional trace-method spectral-norm tail for a fixed degree-regular clause set `H₀` in
Fact A.1. -/
private lemma random_kikuchi_cond_spec_bound {n k : ℕ} (hk : Odd k) (hk3 : 3 ≤ k)
    (hn2 : 2 ≤ n) {δ : ℝ} (hδ0 : 0 < δ)
    (hlog : 64 * (k : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) ^ (δ / 2))
    (H₀ : Finset (Fin k → Fin n))
    (hdeg : ∀ (S : Fin ((k - 1) / 2) → Fin n) (i : Fin n),
      ((Finset.univ.filter fun T ↦ joinOddTuple S T i ∈ H₀).card : ℝ) ≤
        16 * (k : ℝ) * Real.log (n : ℝ) ∧
      ((Finset.univ.filter fun T ↦ joinOddTuple T S i ∈ H₀).card : ℝ) ≤
        16 * (k : ℝ) * Real.log (n : ℝ))
    (hrow : ∀ u : PairIdx n k,
      rowL1Norm (kikuchiMatrix H₀ (allOnesSigns H₀)) u ≤ 8 * (n : ℝ) ^ (2 * δ)) :
    (Measure.pi fun _ : Fin k → Fin n ↦ rademacherMeasure).real
      {s | 384 * (k : ℝ) * (n : ℝ) ^ δ * Real.log (n : ℝ) ≤
        ‖kikuchiMatrix H₀ (fun U ↦ if U ∈ H₀ then s U else 0)‖} ≤ 1 / (n : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) :=
    half_le_log_two_rc.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn2))
  have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (by norm_num) hlog_ge
  let D₁ : ℝ := 16 * (k : ℝ) * Real.log (n : ℝ)
  let D_row : ℝ := 8 * (n : ℝ) ^ (2 * δ)
  let μ_sgn : Measure ((Fin k → Fin n) → ℝ) := Measure.pi fun _ ↦ rademacherMeasure
  let r : ℕ := ⌈(k : ℝ) * Real.log (n : ℝ)⌉₊
  let ℓ : ℕ := 2 * r
  have hr1 : 1 ≤ r := Nat.ceil_pos.mpr (by positivity)
  have hℓ_le : (ℓ : ℝ) ≤ 4 * (k : ℝ) * Real.log (n : ℝ) := by
    have h1 : (r : ℝ) < (k : ℝ) * Real.log (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 : ℝ) ≤ (k : ℝ) * Real.log (n : ℝ) := by
      have hk3r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
      nlinarith
    have hℓr : (ℓ : ℝ) = 2 * (r : ℝ) := by dsimp only [ℓ]; push_cast; ring
    linarith
  let StepA := PairIdx n k × Fin n × Bool
  let next : PairIdx n k → StepA → PairIdx n k := fun _ a ↦ a.1
  let active : PairIdx n k → StepA → Prop := fun u a ↦
    ¬ (u.1 = u.2 ∧ a.1.1 = a.1.2) ∧
      (if a.2.2 then joinOddTuple a.1.1 u.1 a.2.1 ∈ H₀ ∧ joinOddTuple a.1.2 u.2 a.2.1 ∈ H₀
       else joinOddTuple u.1 a.1.1 a.2.1 ∈ H₀ ∧ joinOddTuple u.2 a.1.2 a.2.1 ∈ H₀)
  let w : PairIdx n k → StepA → ℝ := fun u a ↦ if active u a then 1 else 0
  let c₁ : PairIdx n k → StepA → (Fin k → Fin n) := fun u a ↦
    if a.2.2 then joinOddTuple a.1.1 u.1 a.2.1 else joinOddTuple u.1 a.1.1 a.2.1
  let c₂ : PairIdx n k → StepA → (Fin k → Fin n) := fun u a ↦
    if a.2.2 then joinOddTuple a.1.2 u.2 a.2.1 else joinOddTuple u.2 a.1.2 a.2.1
  have hmat_eq : ∀ s : (Fin k → Fin n) → ℝ,
      kikuchiMatrix H₀ (fun U ↦ if U ∈ H₀ then s U else 0) =
        pairStepMatrix next w c₁ c₂ (fun U s' ↦ s' U) s := fun s ↦ by
    ext u v
    simp only [kikuchiMatrix_apply, pairStepMatrix_apply]
    by_cases hdiag : u.1 = u.2 ∧ v.1 = v.2
    · simp only [hdiag, and_self, ↓reduceIte]; symm; refine Finset.sum_eq_zero fun a ha ↦ ?_
      have hav : a.1 = v := (Finset.mem_filter.mp ha).2
      have hna : ¬ active u a := fun h ↦ h.1 (hav ▸ hdiag)
      simp [w, hna]
    · simp only [hdiag, ↓reduceIte]
      have hsum_v :
          (∑ a : StepA with a.1 = v, w u a * (s (c₁ u a) * s (c₂ u a))) =
          ∑ i : Fin n,
            (w u (v, i, false) * (s (c₁ u (v, i, false)) * s (c₂ u (v, i, false))) +
             w u (v, i, true) * (s (c₁ u (v, i, true)) * s (c₂ u (v, i, true)))) := by
        rw [show (Finset.univ.filter fun a : StepA ↦ a.1 = v) =
            (Finset.univ : Finset (Fin n × Bool)).image (fun p ↦ (v, p)) from by
          ext ⟨v', i, dir⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · rintro rfl; exact ⟨(i, dir), rfl⟩
          · rintro ⟨⟨i', dir'⟩, h⟩; exact (Prod.mk.inj h).1.symm,
          Finset.sum_image (fun p₁ _ p₂ _ h ↦ (Prod.mk.inj h).2), Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Fintype.sum_bool, add_comm]
      rw [hsum_v]; refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
      · by_cases h1 : joinOddTuple u.1 v.1 i ∈ H₀ ∧ joinOddTuple u.2 v.2 i ∈ H₀
        · simp [w, active, c₁, c₂, hdiag, h1]
        · by_cases ha : joinOddTuple u.1 v.1 i ∈ H₀
          · simp [w, active, ha, show joinOddTuple u.2 v.2 i ∉ H₀ from fun hb ↦ h1 ⟨ha, hb⟩]
          · simp [w, active, ha]
      · by_cases h1 : joinOddTuple v.1 u.1 i ∈ H₀ ∧ joinOddTuple v.2 u.2 i ∈ H₀
        · simp [w, active, c₁, c₂, hdiag, h1]
        · by_cases ha : joinOddTuple v.1 u.1 i ∈ H₀
          · simp [w, active, ha, show joinOddTuple v.2 u.2 i ∉ H₀ from fun hb ↦ h1 ⟨ha, hb⟩]
          · simp [w, active, ha]
  have hne_c : ∀ u a, w u a ≠ 0 → c₁ u a ≠ c₂ u a := by
    intro u a hwa heq
    have hact : active u a := by by_contra h; exact hwa (by simp [w, h])
    dsimp only [c₁, c₂] at heq
    split_ifs at heq with hdir
    · have h := congrArg (joinOddTupleEquiv hk).symm heq
      simp only [← joinOddTupleEquiv_apply hk, Equiv.symm_apply_apply, Prod.mk.injEq] at h
      exact hact.1 ⟨h.2.1, h.1⟩
    · have h := congrArg (joinOddTupleEquiv hk).symm heq
      simp only [← joinOddTupleEquiv_apply hk, Equiv.symm_apply_apply, Prod.mk.injEq] at h
      exact hact.1 ⟨h.1, h.2.1⟩
  have hB₂ : ∀ u : PairIdx n k, (∑ a : StepA, w u a) ≤ D_row := fun u ↦ by
    have hsum : (∑ a : StepA, w u a) = rowL1Norm (kikuchiMatrix H₀ (allOnesSigns H₀)) u := by
      rw [rowL1Norm_def, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [abs_of_nonneg (by
        rw [kikuchiMatrix_apply]; split_ifs
        · exact le_rfl
        · exact Finset.sum_nonneg fun i _ ↦ add_nonneg
            (mul_nonneg (by simp [zeroExtendSigns_def, allOnesSigns_apply]; split_ifs <;> norm_num)
              (by simp [zeroExtendSigns_def, allOnesSigns_apply]; split_ifs <;> norm_num))
            (mul_nonneg (by simp [zeroExtendSigns_def, allOnesSigns_apply]; split_ifs <;> norm_num)
              (by simp [zeroExtendSigns_def, allOnesSigns_apply]; split_ifs <;> norm_num)))]
      rw [kikuchiMatrix_apply, Fintype.sum_prod_type]
      by_cases hdiag : u.1 = u.2 ∧ v.1 = v.2
      · simp only [hdiag, and_self, ↓reduceIte]
        exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun dir _ ↦ by simp [w, active, hdiag]
      · simp only [hdiag, ↓reduceIte]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Fintype.sum_bool, add_comm]; congr 1
        · by_cases h1 : joinOddTuple u.1 v.1 i ∈ H₀ ∧ joinOddTuple u.2 v.2 i ∈ H₀
          · simp [w, active, hdiag, h1, allOnesSigns_apply]
          · by_cases ha : joinOddTuple u.1 v.1 i ∈ H₀
            · simp [w, active, ha, show joinOddTuple u.2 v.2 i ∉ H₀ from fun hb ↦ h1 ⟨ha, hb⟩,
                allOnesSigns_apply]
            · simp [w, active, ha]
        · by_cases h1 : joinOddTuple v.1 u.1 i ∈ H₀ ∧ joinOddTuple v.2 u.2 i ∈ H₀
          · simp [w, active, hdiag, h1, allOnesSigns_apply]
          · by_cases ha : joinOddTuple v.1 u.1 i ∈ H₀
            · simp [w, active, ha, show joinOddTuple v.2 u.2 i ∉ H₀ from fun hb ↦ h1 ⟨ha, hb⟩,
                allOnesSigns_apply]
            · simp [w, active, ha]
    rw [hsum]; exact hrow u
  have hB₁ : ∀ (u : PairIdx n k) (e₀ : Fin k → Fin n),
      (∑ a : StepA with c₁ u a = e₀ ∨ c₂ u a = e₀, w u a) ≤ 4 * D₁ := fun u e₀ ↦ by
    rcases hpat : (joinOddTupleEquiv hk).symm e₀ with ⟨A, B, i₀⟩
    have he0 : e₀ = joinOddTuple A B i₀ := by
      rw [← joinOddTupleEquiv_apply hk, ← hpat, Equiv.apply_symm_apply]
    have hinj : ∀ S₁ T₁ i, e₀ = joinOddTuple S₁ T₁ i → A = S₁ ∧ B = T₁ ∧ i₀ = i :=
      fun S₁ T₁ i h ↦ by
      rw [he0] at h; have q := congrArg (joinOddTupleEquiv hk).symm h
      simp only [← joinOddTupleEquiv_apply hk, Equiv.symm_apply_apply, Prod.mk.injEq] at q
      exact ⟨q.1, q.2.1, q.2.2⟩
    let s₁ := (Finset.univ.filter fun T₂ ↦ joinOddTuple u.2 T₂ i₀ ∈ H₀).image fun T₂ ↦ ((B, T₂),
      i₀, false)
    let s₂ := (Finset.univ.filter fun T₁ ↦ joinOddTuple u.1 T₁ i₀ ∈ H₀).image fun T₁ ↦ ((T₁, B),
      i₀, false)
    let s₃ := (Finset.univ.filter fun T₂ ↦ joinOddTuple T₂ u.2 i₀ ∈ H₀).image fun T₂ ↦ ((A, T₂),
      i₀, true)
    let s₄ := (Finset.univ.filter fun T₁ ↦ joinOddTuple T₁ u.1 i₀ ∈ H₀).image fun T₁ ↦ ((T₁, A),
      i₀, true)
    have hsub : (Finset.univ.filter fun a : StepA ↦ (c₁ u a = e₀ ∨ c₂ u a = e₀) ∧ active u a) ⊆
        s₁ ∪ s₂ ∪ s₃ ∪ s₄ := by
      intro ⟨⟨T₁, T₂⟩, i, dir⟩ ha; obtain ⟨hor, hact⟩ := (Finset.mem_filter.mp ha).2
      cases dir
      · simp only [c₁, c₂, Bool.false_eq_true, ↓reduceIte] at hor
        rcases hor with h1 | h2
        · obtain ⟨_, rfl, rfl⟩ := hinj u.1 T₁ i h1.symm
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨T₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hact.2.2⟩,
              rfl⟩)))
        · obtain ⟨_, rfl, rfl⟩ := hinj u.2 T₂ i h2.symm
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨T₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hact.2.1⟩,
              rfl⟩)))
      · simp only [c₁, c₂, ↓reduceIte] at hor
        rcases hor with h1 | h2
        · obtain ⟨rfl, _, rfl⟩ := hinj T₁ u.1 i h1.symm
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨T₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hact.2.2⟩, rfl⟩))
        · obtain ⟨rfl, _, rfl⟩ := hinj T₂ u.2 i h2.symm
          exact Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨T₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hact.2.1⟩, rfl⟩)
    have hcard4 : ((s₁ ∪ s₂ ∪ s₃ ∪ s₄).card : ℝ) ≤ 4 * D₁ := by
      have hnat : (s₁ ∪ s₂ ∪ s₃ ∪ s₄).card ≤ s₁.card + s₂.card + s₃.card + s₄.card := by
        have h1 := Finset.card_union_le (s₁ ∪ s₂ ∪ s₃) s₄
        have h2 := Finset.card_union_le (s₁ ∪ s₂) s₃
        have h3 := Finset.card_union_le s₁ s₂
        omega
      have hcast : ((s₁ ∪ s₂ ∪ s₃ ∪ s₄).card : ℝ) ≤
          (s₁.card : ℝ) + (s₂.card : ℝ) + (s₃.card : ℝ) + (s₄.card : ℝ) := by exact_mod_cast hnat
      have hs1 : (s₁.card : ℝ) ≤ D₁ := (Nat.cast_le.mpr Finset.card_image_le).trans (hdeg u.2 i₀).1
      have hs2 : (s₂.card : ℝ) ≤ D₁ := (Nat.cast_le.mpr Finset.card_image_le).trans (hdeg u.1 i₀).1
      have hs3 : (s₃.card : ℝ) ≤ D₁ := (Nat.cast_le.mpr Finset.card_image_le).trans (hdeg u.2 i₀).2
      have hs4 : (s₄.card : ℝ) ≤ D₁ := (Nat.cast_le.mpr Finset.card_image_le).trans (hdeg u.1 i₀).2
      linarith
    calc (∑ a : StepA with c₁ u a = e₀ ∨ c₂ u a = e₀, w u a)
        = ∑ a : StepA with (c₁ u a = e₀ ∨ c₂ u a = e₀) ∧ active u a, (1 : ℝ) := by
          rw [show (∑ a : StepA with c₁ u a = e₀ ∨ c₂ u a = e₀, w u a) =
              ∑ a : StepA with (c₁ u a = e₀ ∨ c₂ u a = e₀) ∧ active u a, w u a by
            symm; refine Finset.sum_subset (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp ha).2.1⟩) fun a ha hnot ↦ ?_
            have hna : ¬ active u a := fun hact ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp ha).2, hact⟩)
            simp [w, hna]]
          exact Finset.sum_congr rfl fun a ha ↦ by simp [w, (Finset.mem_filter.mp ha).2.2]
      _ ≤ ∑ _a ∈ s₁ ∪ s₂ ∪ s₃ ∪ s₄, (1 : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by norm_num
      _ ≤ 4 * D₁ := by simpa using hcard4
  have hB₀ : ∀ (u : PairIdx n k) (e₁ e₂ : Fin k → Fin n),
      (∑ a : StepA with c₁ u a = e₁ ∧ c₂ u a = e₂, w u a) ≤ 2 := fun u e₁ e₂ ↦ by
    rcases hpat1 : (joinOddTupleEquiv hk).symm e₁ with ⟨A₁, B₁, i₁⟩
    rcases hpat2 : (joinOddTupleEquiv hk).symm e₂ with ⟨A₂, B₂, i₂⟩
    have he1 : e₁ = joinOddTuple A₁ B₁ i₁ := by
      rw [← joinOddTupleEquiv_apply hk, ← hpat1, Equiv.apply_symm_apply]
    have he2 : e₂ = joinOddTuple A₂ B₂ i₂ := by
      rw [← joinOddTupleEquiv_apply hk, ← hpat2, Equiv.apply_symm_apply]
    have hsub : (Finset.univ.filter fun a : StepA ↦ (c₁ u a = e₁ ∧ c₂ u a = e₂) ∧ active u a) ⊆
        {((B₁, B₂), i₁, false), ((A₁, A₂), i₁, true)} := by
      intro ⟨⟨T₁, T₂⟩, i, dir⟩ ha; obtain ⟨⟨h1, h2⟩, _⟩ := (Finset.mem_filter.mp ha).2
      cases dir
      · simp only [c₁, c₂, Bool.false_eq_true, ↓reduceIte] at h1 h2
        rw [he1] at h1; rw [he2] at h2
        have q1 := congrArg (joinOddTupleEquiv hk).symm h1
        have q2 := congrArg (joinOddTupleEquiv hk).symm h2
        simp only [← joinOddTupleEquiv_apply hk, Equiv.symm_apply_apply, Prod.mk.injEq] at q1 q2
        rw [q1.2.1, q2.2.1, q1.2.2]; exact Finset.mem_insert_self _ _
      · simp only [c₁, c₂, ↓reduceIte] at h1 h2
        rw [he1] at h1; rw [he2] at h2
        have q1 := congrArg (joinOddTupleEquiv hk).symm h1
        have q2 := congrArg (joinOddTupleEquiv hk).symm h2
        simp only [← joinOddTupleEquiv_apply hk, Equiv.symm_apply_apply, Prod.mk.injEq] at q1 q2
        rw [q1.1, q2.1, q1.2.2]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    calc (∑ a : StepA with c₁ u a = e₁ ∧ c₂ u a = e₂, w u a)
        = ∑ a : StepA with (c₁ u a = e₁ ∧ c₂ u a = e₂) ∧ active u a, (1 : ℝ) := by
          rw [show (∑ a : StepA with c₁ u a = e₁ ∧ c₂ u a = e₂, w u a) =
              ∑ a : StepA with (c₁ u a = e₁ ∧ c₂ u a = e₂) ∧ active u a, w u a by
            symm; refine Finset.sum_subset (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp ha).2.1⟩) fun a ha hnot ↦ ?_
            have hna : ¬ active u a := fun hact ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp ha).2, hact⟩)
            simp [w, hna]]
          exact Finset.sum_congr rfl fun a ha ↦ by simp [w, (Finset.mem_filter.mp ha).2.2]
      _ ≤ ∑ _a ∈ ({((B₁, B₂), i₁, false), ((A₁, A₂), i₁, true)} : Finset StepA), (1 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by norm_num
      _ ≤ 2 := by
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast Finset.card_le_two
  let C0 : ℝ := 16 * (ℓ : ℝ) * (n : ℝ) ^ δ
  have hnd_ge : 16 * (k : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) ^ δ := by
    have h1 : (n : ℝ) ^ (δ / 2) ≤ (n : ℝ) ^ δ :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have hsq : (1 / 4 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num) hlog_ge 2; linarith
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hk2_le : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have hlog_cube : Real.log (n : ℝ) ≤ 4 * (Real.log (n : ℝ)) ^ 3 := by nlinarith
    have hstep : 16 * (k : ℝ) * Real.log (n : ℝ) ≤
        64 * (k : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 3 := by
      have := mul_le_mul hk2_le hlog_cube hlog_pos.le (by positivity)
      linarith
    linarith
  have hpair_c : D_row * (4 * (ℓ : ℝ) ^ 2 * 2) ≤ C0 ^ 2 := by
    have hC2 : C0 ^ 2 = 256 * (ℓ : ℝ) ^ 2 * (n : ℝ) ^ (2 * δ) := by
      dsimp only [C0]
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ δ) 2, ← Real.rpow_mul hn_pos.le]
      have hrew : δ * (2 : ℕ) = 2 * δ := by push_cast; ring
      rw [hrew]; ring
    rw [hC2]; dsimp only [D_row]
    nlinarith [sq_nonneg (ℓ : ℝ), Real.rpow_nonneg hn_pos.le (2 * δ)]
  have hmid_c : 2 * (ℓ : ℝ) * (4 * D₁) ≤ C0 := by
    dsimp only [C0, D₁]; nlinarith [show (0 : ℝ) ≤ (ℓ : ℝ) by positivity]
  have hzero_c : 4 * (ℓ : ℝ) ^ 2 * 2 ≤ C0 := by
    dsimp only [C0]; nlinarith [show (0 : ℝ) ≤ (ℓ : ℝ) by positivity, hℓ_le, hnd_ge]
  have hind_pi : iIndepFun (fun (U : Fin k → Fin n) (s : (Fin k → Fin n) → ℝ) ↦ s U) μ_sgn :=
    iIndepFun_pi (μ := fun _ ↦ rademacherMeasure) (X := fun _ x ↦ x)
      (fun _ ↦ measurable_id.aemeasurable)
  have hlaw_pi : ∀ U : Fin k → Fin n, HasLaw (fun s : (Fin k → Fin n) → ℝ ↦ s U)
      rademacherMeasure μ_sgn :=
    fun U ↦ (measurePreserving_eval (fun _ ↦ rademacherMeasure) U).hasLaw
  have htr_le : ∫ s,
    Matrix.trace (kikuchiMatrix H₀ (fun U ↦ if U ∈ H₀ then s U else 0) ^ ℓ) ∂μ_sgn ≤
      (n : ℝ) ^ (k - 1) * (3 * C0) ^ ℓ := by
    simp_rw [hmat_eq]
    have hcard_p : (Fintype.card (PairIdx n k) : ℝ) = (n : ℝ) ^ (k - 1) := by
      rw [Fintype.card_congr (pairIdxEquivTuple hk), Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin]
      exact_mod_cast rfl
    rw [← hcard_p]
    exact expected_trace_bound_pair hind_pi hlaw_pi next w c₁ c₂
      (fun u a ↦ by dsimp only [w]; split_ifs <;> norm_num) hne_c
      (by positivity) (by positivity) (by norm_num) (by positivity)
      hB₂ hB₁ hB₀ hpair_c hmid_c hzero_c
  have hint_tr : Integrable
      (fun s ↦ Matrix.trace (kikuchiMatrix H₀ (fun U ↦ if U ∈ H₀ then s U else 0) ^ ℓ))
      μ_sgn := by
    refine integrable_trace_pow_of_ae_bound (fun u v ↦ ?_) (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))
      (fun u v ↦ ?_) ℓ
    · rw [show (fun s ↦ kikuchiMatrix H₀ (fun U ↦ if U ∈ H₀ then s U else 0) u v) =
          (fun s ↦ pairStepMatrix next w c₁ c₂ (fun U s' ↦ s' U) s u v) from
          funext fun s ↦ congrFun (congrFun (hmat_eq s) u) v]
      simp_rw [pairStepMatrix_apply]
      exact Finset.aemeasurable_fun_sum _ fun a _ ↦
        aemeasurable_const.mul ((hlaw_pi _).aemeasurable.mul (hlaw_pi _).aemeasurable)
    · filter_upwards [(Filter.eventually_all_finset (Finset.univ : Finset (Fin k → Fin n))).mpr
        fun U _ ↦ hasLaw_rademacher_ae_eq_one_or_neg_one (hlaw_pi U)] with s hs
      have hb1 : ∀ U ∈ H₀, |s U| ≤ 1 := fun U _ ↦ by
        rcases hs U (Finset.mem_univ U) with h | h <;> simp [h]
      rw [kikuchiMatrix_apply]; split_ifs
      · rw [abs_zero]; positivity
      · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc (∑ i : Fin n, |zeroExtendSigns H₀ _ _ * zeroExtendSigns H₀ _ _ +
                zeroExtendSigns H₀ _ _ * zeroExtendSigns H₀ _ _|)
            ≤ ∑ _i : Fin n, (2 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
              refine (abs_add_le _ _).trans ?_
              have hze : ∀ U, |zeroExtendSigns H₀ (fun V ↦ if V ∈ H₀ then s V else 0) U| ≤ 1 :=
                fun U ↦ by
                by_cases hU : U ∈ H₀
                · simp only [zeroExtendSigns_def, hU, ↓reduceIte]; exact hb1 U hU
                · simp [hU]
              have h1 : |zeroExtendSigns H₀ (fun V ↦ if V ∈ H₀ then s V else 0)
                    (joinOddTuple u.1 v.1 i) *
                  zeroExtendSigns H₀ (fun V ↦ if V ∈ H₀ then s V else 0)
                    (joinOddTuple u.2 v.2 i)| ≤ 1 := by
                rw [abs_mul]
                exact (mul_le_mul (hze _) (hze _) (abs_nonneg _) (by norm_num)).trans (by norm_num)
              have h2 : |zeroExtendSigns H₀ (fun V ↦ if V ∈ H₀ then s V else 0)
                    (joinOddTuple v.1 u.1 i) *
                  zeroExtendSigns H₀ (fun V ↦ if V ∈ H₀ then s V else 0)
                    (joinOddTuple v.2 u.2 i)| ≤ 1 := by
                rw [abs_mul]
                exact (mul_le_mul (hze _) (hze _) (abs_nonneg _) (by norm_num)).trans (by norm_num)
              linarith
          _ = 2 * (n : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  let t_thr : ℝ := 96 * (ℓ : ℝ) * (n : ℝ) ^ δ
  have ht_le : t_thr ≤ 384 * (k : ℝ) * (n : ℝ) ^ δ * Real.log (n : ℝ) := by
    dsimp only [t_thr]
    have := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hℓ_le (by norm_num : (0 : ℝ) ≤ 96))
      (Real.rpow_nonneg hn_pos.le δ)
    linarith
  have hm := measureReal_norm_ge_le_of_expected_trace (fun s ↦ kikuchiMatrix_isSymm H₀ _)
    hr1 (by positivity : 0 < t_thr) hint_tr htr_le
  refine (measureReal_mono fun s hs ↦ ht_le.trans hs).trans (hm.trans ?_)
  have hdiv_eq : (n : ℝ) ^ (k - 1) * (3 * C0) ^ ℓ / t_thr ^ ℓ =
    (n : ℝ) ^ (k - 1) * (3 * C0 / t_thr) ^ ℓ := by
    rw [div_pow]; ring
  have hratio : 3 * C0 / t_thr = 1 / 2 := by
    dsimp only [C0, t_thr]
    have hℓ0 : (ℓ : ℝ) ≠ 0 := by positivity
    have hn0 : (n : ℝ) ^ δ ≠ 0 := by positivity
    field_simp; ring
  rw [hdiv_eq, hratio]
  calc (n : ℝ) ^ (k - 1) * (1 / 2 : ℝ) ^ ℓ
      ≤ (n : ℝ) ^ (k - 1) * (n : ℝ) ^ (-((4 / 3 : ℝ) * (k : ℝ))) :=
        mul_le_mul_of_nonneg_left (two_pow_neg_two_mul_ceil_le_rc hn2 (by omega)) (by positivity)
    _ = (n : ℝ) ^ (((k - 1 : ℕ) : ℝ) - (4 / 3 : ℝ) * (k : ℝ)) := by
        rw [← Real.rpow_natCast (n : ℝ) (k - 1), ← Real.rpow_add hn_pos, sub_eq_add_neg]
    _ ≤ (n : ℝ) ^ (-1 : ℝ) := by
        refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
        have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
        linarith
    _ = 1 / (n : ℝ) := by rw [Real.rpow_neg_one, one_div]

/-- **Fact A.1 (`[AOW15, Lemma A.5]`)**: for an odd-$k$ ($k \ge 3$)
random $k$-XOR instance with inclusion probability $p = n^{-k/2 + \delta}$ ($0 < \delta < 1/2$)
and $64 k^2 \log^3 n \le n^{\delta / 2}$, $\|A(\psi)\| \le 384 k n^\delta \log n$ with high
probability. -/
theorem random_kikuchi_spectral_norm_whp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n k : ℕ} [NeZero k] (hk : Odd k) (hk3 : 3 ≤ k) (hn2 : 2 ≤ n)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {H : Ω → Finset (Fin k → Fin n)} {b : Ω → (Fin k → Fin n) → ℝ}
    (hR : IsRandomKXOR P ((n : ℝ) ^ (-(k : ℝ) / 2 + δ)) H b)
    (hlog : 64 * (k : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) ^ (δ / 2)) :
    P.real {ω | 384 * (k : ℝ) * (n : ℝ) ^ δ * Real.log (n : ℝ) ≤ ‖kikuchiMatrix (H ω) (b ω)‖} ≤
      2 * (n : ℝ) ^ (-(10 : ℝ) * (k : ℝ)) +
      2 * (n : ℝ) ^ (k -
        1) * Real.exp (-(n : ℝ) ^ (2 * δ) / (128 * (k : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2)) +
      1 / (n : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) :=
    half_le_log_two_rc.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn2))
  have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (by norm_num) hlog_ge
  let p : ℝ := (n : ℝ) ^ (-(k : ℝ) / 2 + δ)
  let D₁ : ℝ := 16 * (k : ℝ) * Real.log (n : ℝ)
  let D_row : ℝ := 8 * (n : ℝ) ^ (2 * δ)
  let GoodH : Finset (Fin k → Fin n) → Prop := fun H₀ ↦
    (∀ (S : Fin ((k - 1) / 2) → Fin n) (i : Fin n),
      ((Finset.univ.filter fun T ↦ joinOddTuple S T i ∈ H₀).card : ℝ) ≤ D₁ ∧
      ((Finset.univ.filter fun T ↦ joinOddTuple T S i ∈ H₀).card : ℝ) ≤ D₁) ∧
    (∀ u : PairIdx n k, rowL1Norm (kikuchiMatrix H₀ (allOnesSigns H₀)) u ≤ D_row)
  have hcond_spec : ∀ H₀, GoodH H₀ →
      (Measure.pi fun _ : Fin k → Fin n ↦ rademacherMeasure).real
        {s | 384 * (k : ℝ) * (n : ℝ) ^ δ * Real.log (n : ℝ) ≤
          ‖kikuchiMatrix H₀ (fun U ↦ if U ∈ H₀ then s U else 0)‖} ≤ 1 / (n : ℝ) :=
    fun H₀ ⟨hdeg, hrow⟩ ↦ random_kikuchi_cond_spec_bound hk hk3 hn2 hδ0 hlog H₀ hdeg hrow
  -- Step 2: Bound `P.real {ω | ¬ GoodH (H ω)}`!
  obtain ⟨inc, _, _, _, hprobP, hind_inc, hH_eq, _, _, hinc_p, hinc_m, _, _⟩ :=
    isRandomKXOR_law_decomposition hR
  have hGood1_tail :
      P.real {ω | ¬ ∀ (S : Fin ((k - 1) / 2) → Fin n) (i : Fin n),
        ((Finset.univ.filter fun T ↦ joinOddTuple S T i ∈ H ω).card : ℝ) ≤ D₁ ∧
        ((Finset.univ.filter fun T ↦ joinOddTuple T S i ∈ H ω).card : ℝ) ≤ D₁} ≤
      2 * (n : ℝ) ^ (-(10 : ℝ) * (k : ℝ)) := by
    have hmean_1 : (n : ℝ) ^ ((k - 1) / 2) * p ≤ 1 := by
      have hk_sub : (((k - 1) / 2 : ℕ) : ℝ) = ((k : ℝ) - 1) / 2 := by
        obtain ⟨m, rfl⟩ := hk; have : (2 * m + 1 - 1) / 2 = m := by omega
        rw [this]; push_cast; ring
      dsimp only [p]
      rw [← Real.rpow_natCast (n : ℝ) ((k - 1) / 2), hk_sub, ← Real.rpow_add hn_pos]
      exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
    have hper_deg : ∀ (S : Fin ((k - 1) / 2) → Fin n) (i : Fin n) (dir : Bool),
        P.real {ω | D₁ ≤ ((Finset.univ.filter fun T ↦
            (if dir then joinOddTuple T S i else joinOddTuple S T i) ∈ H ω).card : ℝ)} ≤
          (n : ℝ) ^ (-(12 : ℝ) * (k : ℝ)) := by
      intro S i dir
      let emb : (Fin ((k - 1) / 2) → Fin n) → (Fin k → Fin n) :=
        fun T ↦ if dir then joinOddTuple T S i else joinOddTuple S T i
      have hemb_inj : Function.Injective emb := fun T₁ T₂ h ↦ by
        dsimp only [emb] at h; cases dir <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
        · have q := congrArg (joinOddTupleEquiv hk).symm h
          simp only [← joinOddTupleEquiv_apply hk, Equiv.symm_apply_apply, Prod.mk.injEq] at q
          exact q.2.1
        · have q := congrArg (joinOddTupleEquiv hk).symm h
          simp only [← joinOddTupleEquiv_apply hk, Equiv.symm_apply_apply, Prod.mk.injEq] at q
          exact q.1
      let X : (Fin ((k - 1) / 2) → Fin n) → Ω → ℝ := fun T ω ↦ if inc (emb T) ω then 1 else 0
      have hX_ind : iIndepFun X P :=
        (hind_inc.precomp hemb_inj).comp (fun _ b ↦ if b then (1 : ℝ) else 0)
          (fun _ ↦ measurable_of_finite _)
      have hX_m : ∀ T, Measurable (X T) := fun T ↦
        (measurable_of_finite (fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp (hinc_m (emb T))
      have hX_int : ∀ T, ∫ ω, X T ω ∂P = p := fun T ↦ by
        rw [show X T = Set.indicator ((inc (emb T)) ⁻¹' {true}) (1 : Ω → ℝ) from by
            ext ω; simp [X, Set.indicator],
          integral_indicator_one (hinc_m (emb T) (measurableSet_singleton true)),
          show ((inc (emb T)) ⁻¹' {true}) = {ω | inc (emb T) ω = true} from rfl, hinc_p (emb T)]
      have hX_sum : ∀ ω, (∑ T : Fin ((k - 1) / 2) → Fin n, X T ω) =
          ((Finset.univ.filter fun T ↦ emb T ∈ H ω).card : ℝ) := fun ω ↦ by
        simp [X, hH_eq ω]
      have hX_mean : (∑ T : Fin ((k - 1) / 2) → Fin n, ∫ ω, X T ω ∂P) ≤ 1 := by
        simp only [hX_int, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow]; exact hmean_1
      have hch := chernoff_upper_bounded_indep hX_ind hX_m (M := 1) (μ := 1) (t := D₁)
        (by norm_num) (fun T ω ↦ by dsimp only [X]; split_ifs <;> norm_num) hX_mean
      have hset : {ω | D₁ ≤ ((Finset.univ.filter fun T ↦ emb T ∈ H ω).card : ℝ)} =
          {ω | D₁ ≤ ∑ T, X T ω} := by ext ω; simp [hX_sum ω]
      rw [hset]
      refine hch.trans ?_
      rw [Real.rpow_def_of_pos hn_pos]
      refine Real.exp_le_exp.mpr ?_
      dsimp only [D₁]
      have hk3r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
      nlinarith
    have hsub1 :
        {ω | ¬ ∀ (S : Fin ((k - 1) / 2) → Fin n) (i : Fin n),
          ((Finset.univ.filter fun T ↦ joinOddTuple S T i ∈ H ω).card : ℝ) ≤ D₁ ∧
          ((Finset.univ.filter fun T ↦ joinOddTuple T S i ∈ H ω).card : ℝ) ≤ D₁} ⊆
        ⋃ p' : (Fin ((k - 1) / 2) → Fin n) × Fin n × Bool,
          {ω | D₁ ≤ ((Finset.univ.filter fun T ↦
            (if p'.2.2 then joinOddTuple T p'.1 p'.2.1
              else joinOddTuple p'.1 T p'.2.1) ∈ H ω).card : ℝ)} := by
      intro ω hω; push Not at hω; obtain ⟨S, i, h⟩ := hω
      by_cases h1 : D₁ < ((Finset.univ.filter fun T ↦ joinOddTuple S T i ∈ H ω).card : ℝ)
      · exact Set.mem_iUnion.mpr ⟨(S, i, false), by simpa using h1.le⟩
      · push Not at h1; exact Set.mem_iUnion.mpr ⟨(S, i, true), by simpa using (h h1).le⟩
    calc P.real _ ≤ ∑ p' : (Fin ((k - 1) / 2) →
      Fin n) × Fin n × Bool, (n : ℝ) ^ (-(12 : ℝ) * (k : ℝ)) :=
          ((measureReal_mono hsub1).trans (measureReal_iUnion_fintype_le _)).trans
            (Finset.sum_le_sum fun p' _ ↦ hper_deg p'.1 p'.2.1 p'.2.2)
      _ = 2 * (n : ℝ) ^ ((k - 1) / 2 + 1) * (n : ℝ) ^ (-(12 : ℝ) * (k : ℝ)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
            Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow,
            Nat.cast_ofNat]
          rw [pow_succ]; ring
      _ ≤ 2 * (n : ℝ) ^ (-(10 : ℝ) * (k : ℝ)) := by
          rw [mul_assoc, ← Real.rpow_natCast (n : ℝ) ((k - 1) / 2 + 1), ← Real.rpow_add hn_pos]
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 ?_) (by norm_num)
          have hle : (((k - 1) / 2 + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
            exact_mod_cast (by omega : (k - 1) / 2 + 1 ≤ k)
          have hk3r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
          linarith
  have hGood2_tail :
      P.real {ω | (∀ (S : Fin ((k - 1) / 2) → Fin n) (i : Fin n),
          ((Finset.univ.filter fun T ↦ joinOddTuple S T i ∈ H ω).card : ℝ) ≤ D₁ ∧
          ((Finset.univ.filter fun T ↦ joinOddTuple T S i ∈ H ω).card : ℝ) ≤ D₁) ∧
        ¬ ∀ u : PairIdx n k, rowL1Norm (kikuchiMatrix (H ω) (allOnesSigns (H ω))) u ≤ D_row} ≤
      2 * (n : ℝ) ^ (k -
        1) * Real.exp (-(n : ℝ) ^ (2 * δ) / (128 * (k : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2)) := by
    have hper_row : ∀ (u : PairIdx n k) (dir : Bool),
        P.real {ω | (∀ (S : Fin ((k - 1) / 2) → Fin n) (i : Fin n),
            ((Finset.univ.filter fun T ↦ joinOddTuple S T i ∈ H ω).card : ℝ) ≤ D₁ ∧
            ((Finset.univ.filter fun T ↦ joinOddTuple T S i ∈ H ω).card : ℝ) ≤ D₁) ∧
          4 * (n : ℝ) ^ (2 * δ) ≤ ∑ i : Fin n, ∑ v : PairIdx n k,
            if ¬ (u.1 = u.2 ∧ v.1 = v.2) ∧
              (if dir then joinOddTuple v.1 u.1 i ∈ H ω ∧ joinOddTuple v.2 u.2 i ∈ H ω
               else joinOddTuple u.1 v.1 i ∈ H ω ∧ joinOddTuple u.2 v.2 i ∈ H ω)
            then (1 : ℝ) else 0} ≤
          Real.exp (-(n : ℝ) ^ (2 * δ) / (128 * (k : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2)) := by
      intro u dir
      let sliceBlock : Fin n → Finset (Fin k → Fin n) :=
        fun i ↦ Finset.univ.filter fun U ↦ lastCoord U = i
      have hdisj_blk : ∀ i₁ i₂ : Fin n, i₁ ≠ i₂ → Disjoint (sliceBlock i₁) (sliceBlock i₂) :=
        fun i₁ i₂ h ↦ Finset.disjoint_left.mpr fun U h1 h2 ↦
          h (((Finset.mem_filter.mp h1).2).symm.trans (Finset.mem_filter.mp h2).2)
      let Xraw : Fin n → Ω → ℝ := fun i ω ↦
        ∑ v : PairIdx n k,
          if ¬ (u.1 = u.2 ∧ v.1 = v.2) ∧
            (if dir then joinOddTuple v.1 u.1 i ∈ H ω ∧ joinOddTuple v.2 u.2 i ∈ H ω
             else joinOddTuple u.1 v.1 i ∈ H ω ∧ joinOddTuple u.2 v.2 i ∈ H ω)
          then (1 : ℝ) else 0
      let X : Fin n → Ω → ℝ := fun i ω ↦ min (Xraw i ω) (D₁ ^ 2)
      have hX_eq_g : ∃ g : ∀ i : Fin n, (↥(sliceBlock i) → Bool) → ℝ,
          (∀ i, Measurable (g i)) ∧
          ∀ i ω, X i ω = g i (fun U : ↥(sliceBlock i) ↦ inc U.1 ω) := by
        have hlc : ∀ (S T : Fin ((k - 1) / 2) → Fin n) (i : Fin n),
            joinOddTuple S T i ∈ sliceBlock i := fun S T i ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, lastCoord_joinOddTuple hk S T i⟩
        refine ⟨fun i f ↦ min (∑ v : PairIdx n k,
            if ¬ (u.1 = u.2 ∧ v.1 = v.2) ∧
              (if dir then f ⟨joinOddTuple v.1 u.1 i, hlc _ _ i⟩ = true ∧
                f ⟨joinOddTuple v.2 u.2 i, hlc _ _ i⟩ = true
               else f ⟨joinOddTuple u.1 v.1 i, hlc _ _ i⟩ = true ∧
                 f ⟨joinOddTuple u.2 v.2 i, hlc _ _ i⟩ = true)
            then (1 : ℝ) else 0) (D₁ ^ 2), fun i ↦ measurable_of_finite _, fun i ω ↦ ?_⟩
        simp [X, Xraw, hH_eq ω]
      obtain ⟨g, hg_m, hX_g⟩ := hX_eq_g
      have hX_ind : iIndepFun X P := by
        have h1 := iIndepFun_slice_comp hind_inc hinc_m sliceBlock hdisj_blk g hg_m
        exact h1.congr fun i ↦ Filter.Eventually.of_forall fun ω ↦ (hX_g i ω).symm
      have hX_m : ∀ i, Measurable (X i) := fun i ↦ by
        rw [show X i = fun ω ↦ g i (fun U : ↥(sliceBlock i) ↦ inc U.1 ω) from funext (hX_g i)]
        exact (hg_m i).comp (Measurable.of_eval fun U ↦ hinc_m U.1)
      have hX_mean_i : ∀ i : Fin n, ∫ ω, X i ω ∂P ≤ (n : ℝ) ^ (2 * δ - 1) := fun i ↦ by
        have hle_raw : ∫ ω, X i ω ∂P ≤ ∫ ω, Xraw i ω ∂P :=
          integral_mono (Integrable.of_bound (hX_m i).aestronglyMeasurable (D₁ ^ 2)
            (Filter.Eventually.of_forall fun ω ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg
                (le_min (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
                  (by positivity))]
              exact min_le_right _ _))
            (Integrable.of_bound
              (by
                refine (Finset.aemeasurable_fun_sum _ fun v _ ↦ ?_).aestronglyMeasurable
                have hm : ∀ S T, MeasurableSet {ω | joinOddTuple S T i ∈ H ω} := fun S T ↦ by
                  rw [show {ω | joinOddTuple S T i ∈ H ω} = inc (joinOddTuple S T i) ⁻¹' {true}
                    from by ext ω; simp [hH_eq ω]]
                  exact hinc_m (joinOddTuple S T i) (measurableSet_singleton true)
                refine (Measurable.ite ?_ measurable_const measurable_const).aemeasurable
                by_cases hd : u.1 = u.2 ∧ v.1 = v.2
                · simp only [hd, and_self, not_true_eq_false, false_and, Set.ofPred_false,
                    MeasurableSet.empty]
                · simp only [hd, not_false_eq_true, true_and]
                  cases dir
                  · simp only [Bool.false_eq_true, ↓reduceIte]; exact (hm _ _).inter (hm _ _)
                  · simp only [↓reduceIte]; exact (hm _ _).inter (hm _ _))
              (n ^ (k - 1) : ℝ)
              (Filter.Eventually.of_forall fun ω ↦ by
                rw [Real.norm_eq_abs,
                  abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)]
                calc (Xraw i ω) ≤ ∑ _v : PairIdx n k, (1 : ℝ) :=
                      Finset.sum_le_sum fun v _ ↦ by split_ifs <;> norm_num
                  _ = (n ^ (k - 1) : ℝ) := by
                      simp [Fintype.card_congr (pairIdxEquivTuple hk)]))
            (fun ω ↦ min_le_left _ _)
        refine hle_raw.trans ?_
        have hsum_int : ∫ ω, Xraw i ω ∂P = ∑ v : PairIdx n k,
            ∫ ω, (if ¬ (u.1 = u.2 ∧ v.1 = v.2) ∧
              (if dir then joinOddTuple v.1 u.1 i ∈ H ω ∧ joinOddTuple v.2 u.2 i ∈ H ω
               else joinOddTuple u.1 v.1 i ∈ H ω ∧ joinOddTuple u.2 v.2 i ∈ H ω)
            then (1 : ℝ) else 0) ∂P :=
          integral_finsetSum _ fun v _ ↦
            Integrable.of_bound
              (Measurable.ite (by
                have hm : ∀ S T, MeasurableSet {ω | joinOddTuple S T i ∈ H ω} := fun S T ↦ by
                  rw [show {ω | joinOddTuple S T i ∈ H ω} = inc (joinOddTuple S T i) ⁻¹' {true}
                    from by ext ω; simp [hH_eq ω]]
                  exact hinc_m (joinOddTuple S T i) (measurableSet_singleton true)
                by_cases hd : u.1 = u.2 ∧ v.1 = v.2
                · simp only [hd, and_self, not_true_eq_false, false_and, Set.ofPred_false,
                    MeasurableSet.empty]
                · simp only [hd, not_false_eq_true, true_and]
                  cases dir
                  · simp only [Bool.false_eq_true, ↓reduceIte]; exact (hm _ _).inter (hm _ _)
                  · simp only [↓reduceIte]; exact (hm _ _).inter (hm _ _))
                measurable_const measurable_const).aestronglyMeasurable
              1 (Filter.Eventually.of_forall fun ω ↦ by split_ifs <;> norm_num)
        rw [hsum_int]
        have hterm : ∀ v : PairIdx n k,
            ∫ ω, (if ¬ (u.1 = u.2 ∧ v.1 = v.2) ∧
              (if dir then joinOddTuple v.1 u.1 i ∈ H ω ∧ joinOddTuple v.2 u.2 i ∈ H ω
               else joinOddTuple u.1 v.1 i ∈ H ω ∧ joinOddTuple u.2 v.2 i ∈ H ω)
            then (1 : ℝ) else 0) ∂P ≤ p ^ 2 := fun v ↦ by
          by_cases hd : u.1 = u.2 ∧ v.1 = v.2
          · simp only [hd, and_self, not_true_eq_false, false_and, ↓reduceIte, integral_zero]
            positivity
          · let U₁ := if dir then joinOddTuple v.1 u.1 i else joinOddTuple u.1 v.1 i
            let U₂ := if dir then joinOddTuple v.2 u.2 i else joinOddTuple u.2 v.2 i
            have hne12 : U₁ ≠ U₂ := fun heq ↦ by
              dsimp only [U₁, U₂] at heq; cases dir <;> simp only [Bool.false_eq_true,
                ↓reduceIte] at heq
              · have q := congrArg (joinOddTupleEquiv hk).symm heq
                simp only [← joinOddTupleEquiv_apply hk, Equiv.symm_apply_apply, Prod.mk.injEq] at q
                exact hd ⟨q.1, q.2.1⟩
              · have q := congrArg (joinOddTupleEquiv hk).symm heq
                simp only [← joinOddTupleEquiv_apply hk, Equiv.symm_apply_apply, Prod.mk.injEq] at q
                exact hd ⟨q.2.1, q.1⟩
            have hprod : (fun ω ↦ if ¬ (u.1 = u.2 ∧ v.1 = v.2) ∧
                (if dir then joinOddTuple v.1 u.1 i ∈ H ω ∧ joinOddTuple v.2 u.2 i ∈ H ω
                 else joinOddTuple u.1 v.1 i ∈ H ω ∧
                   joinOddTuple u.2 v.2 i ∈ H ω) then (1 : ℝ) else 0) =
                fun ω ↦ (if inc U₁ ω then (1 : ℝ) else 0) * (if inc U₂ ω then (1 : ℝ) else 0) :=
              funext fun ω ↦ by
                have hmem : ∀ U, U ∈ H ω ↔ inc U ω = true := fun U ↦ by
                  rw [hH_eq ω]; simp
                dsimp only [U₁, U₂]
                cases dir
                · simp only [Bool.false_eq_true, ↓reduceIte, hd, not_false_eq_true, true_and, hmem]
                  cases inc (joinOddTuple u.1 v.1 i) ω <;>
                    cases inc (joinOddTuple u.2 v.2 i) ω <;> simp
                · simp only [↓reduceIte, hd, not_false_eq_true, true_and, hmem]
                  cases inc (joinOddTuple v.1 u.1 i) ω <;>
                    cases inc (joinOddTuple v.2 u.2 i) ω <;> simp
            let ind : Bool → ℝ := fun b ↦ if b then 1 else 0
            have hind_m : Measurable ind := measurable_of_finite ind
            rw [hprod]
            change ∫ ω, (ind ∘ inc U₁) ω * (ind ∘ inc U₂) ω ∂P ≤ p ^ 2
            rw [((hind_inc.indepFun hne12).comp hind_m hind_m).integral_fun_mul_eq_mul_integral
              (hind_m.comp (hinc_m U₁)).aestronglyMeasurable
              (hind_m.comp (hinc_m U₂)).aestronglyMeasurable]
            have hint1 : ∀ U, ∫ ω, (if inc U ω then (1 : ℝ) else 0) ∂P = p := fun U ↦ by
              rw [show (fun ω ↦ if inc U ω then (1 : ℝ) else 0) =
                  Set.indicator (inc U ⁻¹' {true}) (1 : Ω → ℝ) from by ext ω; simp [Set.indicator],
                integral_indicator_one (hinc_m U (measurableSet_singleton true)),
                show (inc U ⁻¹' {true}) = {ω | inc U ω = true} from rfl, hinc_p U]
            dsimp only [Function.comp_def, ind]
            rw [hint1 U₁, hint1 U₂, sq]
        calc (∑ v : PairIdx n k, _) ≤ ∑ _v : PairIdx n k, p ^ 2 :=
          Finset.sum_le_sum fun v _ ↦ hterm v
          _ = (n : ℝ) ^ (k - 1) * p ^ 2 := by
              simp [Fintype.card_congr (pairIdxEquivTuple hk)]
          _ = (n : ℝ) ^ (2 * δ - 1) := by
              dsimp only [p]
              rw [← Real.rpow_natCast (n : ℝ) (k - 1), ← Real.rpow_natCast ((n : ℝ) ^ _) 2,
                ← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos,
                Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
              congr 1; push_cast; ring
      have hX_sum_mean : (∑ i : Fin n, ∫ ω, X i ω ∂P) ≤ (n : ℝ) ^ (2 * δ) := by
        calc (∑ i : Fin n, ∫ ω, X i ω ∂P) ≤ ∑ _i : Fin n, (n : ℝ) ^ (2 * δ - 1) :=
              Finset.sum_le_sum fun i _ ↦ hX_mean_i i
          _ = (n : ℝ) * (n : ℝ) ^ (2 * δ - 1) := by simp [Finset.sum_const, nsmul_eq_mul]
          _ = (n : ℝ) ^ (2 * δ) := by
              conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
              rw [← Real.rpow_add hn_pos]; congr 1; ring
      have hch := chernoff_upper_bounded_indep hX_ind hX_m (M := D₁ ^ 2) (μ := (n : ℝ) ^ (2 * δ))
        (t := 4 * (n : ℝ) ^ (2 * δ)) (by positivity)
        (fun i ω ↦ ⟨le_min (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num) (by positivity),
          min_le_right _ _⟩)
        hX_sum_mean
      have hsub_tr :
          {ω | (∀ (S : Fin ((k - 1) / 2) → Fin n) (i : Fin n),
              ((Finset.univ.filter fun T ↦ joinOddTuple S T i ∈ H ω).card : ℝ) ≤ D₁ ∧
              ((Finset.univ.filter fun T ↦ joinOddTuple T S i ∈ H ω).card : ℝ) ≤ D₁) ∧
            4 * (n : ℝ) ^ (2 * δ) ≤ ∑ i : Fin n, Xraw i ω} ⊆
          {ω | 4 * (n : ℝ) ^ (2 * δ) ≤ ∑ i : Fin n, X i ω} := by
        intro ω ⟨hdeg_ω, hsum_ω⟩; dsimp only [Set.mem_ofPred_eq]
        have heq_i : ∀ i : Fin n, X i ω = Xraw i ω := fun i ↦ min_eq_left (by
          have h1 : Xraw i ω ≤
              ((Finset.univ.filter fun T ↦
                (if dir then joinOddTuple T u.1 i else joinOddTuple u.1 T i) ∈ H ω).card : ℝ) *
              ((Finset.univ.filter fun T ↦
                (if dir then joinOddTuple T u.2 i else joinOddTuple u.2 T i) ∈ H ω).card : ℝ) := by
            rw [← Nat.cast_mul, ← Finset.card_product]
            dsimp only [Xraw]
            have hle_sum : (∑ v : PairIdx n k,
                if ¬ (u.1 = u.2 ∧ v.1 = v.2) ∧
                  (if dir then joinOddTuple v.1 u.1 i ∈ H ω ∧ joinOddTuple v.2 u.2 i ∈ H ω
                   else joinOddTuple u.1 v.1 i ∈ H ω ∧ joinOddTuple u.2 v.2 i ∈ H ω)
                then (1 : ℝ) else 0) ≤
              ∑ v : PairIdx n k,
                if (if dir then joinOddTuple v.1 u.1 i ∈ H ω ∧ joinOddTuple v.2 u.2 i ∈ H ω
                    else joinOddTuple u.1 v.1 i ∈ H ω ∧ joinOddTuple u.2 v.2 i ∈ H ω)
                then (1 : ℝ) else 0 := Finset.sum_le_sum fun v _ ↦ by
                  cases dir <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
                    split_ifs with h1 h2 <;>
                    first | exact le_rfl | exact zero_le_one | exact absurd h1.2 h2
            refine hle_sum.trans (le_of_eq ?_)
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            congr 1; congr 1; ext ⟨T₁, T₂⟩; cases dir <;> simp
          have h2 : Xraw i ω ≤ D₁ ^ 2 := by
            rw [sq]; refine h1.trans (mul_le_mul ?_ ?_ (Nat.cast_nonneg _) (by positivity))
            · cases dir <;> [exact (hdeg_ω u.1 i).1; exact (hdeg_ω u.1 i).2]
            · cases dir <;> [exact (hdeg_ω u.2 i).1; exact (hdeg_ω u.2 i).2]
          exact h2)
        simp_rw [heq_i]; exact hsum_ω
      refine (measureReal_mono hsub_tr).trans (hch.trans (Real.exp_le_exp.mpr ?_))
      dsimp only [D₁]
      have hrew : (2 * (n : ℝ) ^ (2 * δ) -
        4 * (n : ℝ) ^ (2 * δ)) / (16 * (k : ℝ) * Real.log (n : ℝ)) ^ 2 =
          -(n : ℝ) ^ (2 * δ) / (128 * (k : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2) := by ring
      rw [hrew]
    have hsub2 :
        {ω | (∀ (S : Fin ((k - 1) / 2) → Fin n) (i : Fin n),
            ((Finset.univ.filter fun T ↦ joinOddTuple S T i ∈ H ω).card : ℝ) ≤ D₁ ∧
            ((Finset.univ.filter fun T ↦ joinOddTuple T S i ∈ H ω).card : ℝ) ≤ D₁) ∧
          ¬ ∀ u : PairIdx n k, rowL1Norm (kikuchiMatrix (H ω) (allOnesSigns (H ω))) u ≤ D_row} ⊆
        ⋃ q : PairIdx n k × Bool,
          {ω | (∀ (S : Fin ((k - 1) / 2) → Fin n) (i : Fin n),
              ((Finset.univ.filter fun T ↦ joinOddTuple S T i ∈ H ω).card : ℝ) ≤ D₁ ∧
              ((Finset.univ.filter fun T ↦ joinOddTuple T S i ∈ H ω).card : ℝ) ≤ D₁) ∧
            4 * (n : ℝ) ^ (2 * δ) ≤ ∑ i : Fin n, ∑ v : PairIdx n k,
              if ¬ (q.1.1 = q.1.2 ∧ v.1 = v.2) ∧
                (if q.2 then joinOddTuple v.1 q.1.1 i ∈ H ω ∧ joinOddTuple v.2 q.1.2 i ∈ H ω
                 else joinOddTuple q.1.1 v.1 i ∈ H ω ∧ joinOddTuple q.1.2 v.2 i ∈ H ω)
              then (1 : ℝ) else 0} := by
      intro ω ⟨hdeg_ω, hnrow⟩; push Not at hnrow; obtain ⟨u, hu⟩ := hnrow
      have hrow_eq : rowL1Norm (kikuchiMatrix (H ω) (allOnesSigns (H ω))) u =
          (∑ i : Fin n, ∑ v : PairIdx n k,
            if ¬ (u.1 = u.2 ∧ v.1 = v.2) ∧ (joinOddTuple u.1 v.1 i ∈ H ω ∧
              joinOddTuple u.2 v.2 i ∈ H ω)
            then (1 : ℝ) else 0) +
          (∑ i : Fin n, ∑ v : PairIdx n k,
            if ¬ (u.1 = u.2 ∧ v.1 = v.2) ∧ (joinOddTuple v.1 u.1 i ∈ H ω ∧
              joinOddTuple v.2 u.2 i ∈ H ω)
            then (1 : ℝ) else 0) := by
        rw [rowL1Norm_def]
        conv_rhs => arg 1; rw [Finset.sum_comm]
        conv_rhs => arg 2; rw [Finset.sum_comm]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [abs_of_nonneg (by
          rw [kikuchiMatrix_apply]; split_ifs
          · exact le_rfl
          · exact Finset.sum_nonneg fun i _ ↦ add_nonneg
              (mul_nonneg (by simp [zeroExtendSigns_def,
                allOnesSigns_apply]; split_ifs <;> norm_num)
                (by simp [zeroExtendSigns_def, allOnesSigns_apply]; split_ifs <;> norm_num))
              (mul_nonneg (by simp [zeroExtendSigns_def,
                allOnesSigns_apply]; split_ifs <;> norm_num)
                (by simp [zeroExtendSigns_def, allOnesSigns_apply]; split_ifs <;> norm_num)))]
        rw [kikuchiMatrix_apply, ← Finset.sum_add_distrib]
        by_cases hd : u.1 = u.2 ∧ v.1 = v.2
        · simp [hd]
        · simp only [hd, ↓reduceIte]; refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
          · by_cases h1 : joinOddTuple u.1 v.1 i ∈ H ω ∧ joinOddTuple u.2 v.2 i ∈ H ω
            · simp [h1, allOnesSigns_apply]
            · by_cases ha : joinOddTuple u.1 v.1 i ∈ H ω
              · simp [ha, show joinOddTuple u.2 v.2 i ∉ H ω from fun hb ↦ h1 ⟨ha, hb⟩,
                  allOnesSigns_apply]
              · simp [ha]
          · by_cases h1 : joinOddTuple v.1 u.1 i ∈ H ω ∧ joinOddTuple v.2 u.2 i ∈ H ω
            · simp [h1, allOnesSigns_apply]
            · by_cases ha : joinOddTuple v.1 u.1 i ∈ H ω
              · simp [ha, show joinOddTuple v.2 u.2 i ∉ H ω from fun hb ↦ h1 ⟨ha, hb⟩,
                  allOnesSigns_apply]
              · simp [ha]
      rw [hrow_eq] at hu; dsimp only [D_row] at hu
      by_cases hf : 4 * (n : ℝ) ^ (2 * δ) ≤ ∑ i : Fin n, ∑ v : PairIdx n k,
          if ¬ (u.1 = u.2 ∧ v.1 = v.2) ∧ (joinOddTuple u.1 v.1 i ∈ H ω ∧
            joinOddTuple u.2 v.2 i ∈ H ω)
          then (1 : ℝ) else 0
      · exact Set.mem_iUnion.mpr ⟨(u, false), hdeg_ω, by simpa using hf⟩
      · exact Set.mem_iUnion.mpr ⟨(u, true), hdeg_ω, by
          dsimp only [Set.mem_ofPred_eq]; simp only [↓reduceIte]; linarith⟩
    calc P.real _ ≤ ∑ q : PairIdx n k × Bool,
            Real.exp (-(n : ℝ) ^ (2 * δ) / (128 * (k : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2)) :=
          ((measureReal_mono hsub2).trans (measureReal_iUnion_fintype_le _)).trans
            (Finset.sum_le_sum fun q _ ↦ hper_row q.1 q.2)
      _ = 2 * (n : ℝ) ^ (k -
        1) * Real.exp (-(n : ℝ) ^ (2 * δ) / (128 * (k : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2)) := by
          simp [Finset.sum_const, Fintype.card_prod, Fintype.card_congr (pairIdxEquivTuple hk),
            nsmul_eq_mul]
          ring
  have hGood_tail : P.real {ω | ¬ GoodH (H ω)} ≤
      2 * (n : ℝ) ^ (-(10 : ℝ) * (k : ℝ)) +
      2 * (n : ℝ) ^ (k -
        1) * Real.exp (-(n : ℝ) ^ (2 * δ) / (128 * (k : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2)) := by
    have hsub : {ω | ¬ GoodH (H ω)} ⊆
        {ω | ¬ ∀ (S : Fin ((k - 1) / 2) → Fin n) (i : Fin n),
          ((Finset.univ.filter fun T ↦ joinOddTuple S T i ∈ H ω).card : ℝ) ≤ D₁ ∧
          ((Finset.univ.filter fun T ↦ joinOddTuple T S i ∈ H ω).card : ℝ) ≤ D₁} ∪
        {ω | (∀ (S : Fin ((k - 1) / 2) → Fin n) (i : Fin n),
          ((Finset.univ.filter fun T ↦ joinOddTuple S T i ∈ H ω).card : ℝ) ≤ D₁ ∧
          ((Finset.univ.filter fun T ↦ joinOddTuple T S i ∈ H ω).card : ℝ) ≤ D₁) ∧
        ¬ ∀ u : PairIdx n k, rowL1Norm (kikuchiMatrix (H ω) (allOnesSigns (H ω))) u ≤ D_row} := by
      intro ω hω
      by_cases h1 : ∀ (S : Fin ((k - 1) / 2) → Fin n) (i : Fin n),
          ((Finset.univ.filter fun T ↦ joinOddTuple S T i ∈ H ω).card : ℝ) ≤ D₁ ∧
          ((Finset.univ.filter fun T ↦ joinOddTuple T S i ∈ H ω).card : ℝ) ≤ D₁
      · exact Or.inr ⟨h1, fun h2 ↦ hω ⟨h1, h2⟩⟩
      · exact Or.inl h1
    exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
      (add_le_add hGood1_tail hGood2_tail)
  -- Measurability of `{s | t ≤ ‖kikuchiMatrix H₀ s‖}`:
  have hBad_meas : ∀ H₀, MeasurableSet
      {s : (Fin k → Fin n) →
        ℝ | 384 * (k : ℝ) * (n : ℝ) ^ δ * Real.log (n : ℝ) ≤ ‖kikuchiMatrix H₀ s‖} := by
    intro H₀
    have hcont : Continuous (fun s : (Fin k → Fin n) → ℝ ↦ ‖kikuchiMatrix H₀ s‖) := by
      have hsum_cont : ∀ (s : Finset (Fin n)) (f : Fin n → ((Fin k → Fin n) → ℝ) → ℝ),
          (∀ i ∈ s, Continuous (f i)) → Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
        intro s
        induction s using Finset.induction with
        | empty => intro _ _; simpa using continuous_const
        | insert a s ha ih =>
          intro f hf
          simp_rw [Finset.sum_insert ha]
          exact (hf a (Finset.mem_insert_self a s)).add
            (ih f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      refine continuous_norm.comp (continuous_pi fun u ↦ continuous_pi fun v ↦ ?_)
      simp_rw [kikuchiMatrix_apply]
      split_ifs
      · exact continuous_const
      · refine hsum_cont _ _ fun i _ ↦ Continuous.add ?_ ?_ <;>
          exact (by
            have hc : ∀ U, Continuous (fun s : (Fin k → Fin n) → ℝ ↦ zeroExtendSigns H₀ s U) :=
              fun U ↦ by
              by_cases hU : U ∈ H₀
              · simpa [zeroExtendSigns_def, hU] using continuous_apply U
              · simpa [zeroExtendSigns_def, hU] using continuous_const
            exact (hc _).mul (hc _))
    exact measurableSet_le measurable_const hcont.measurable
  exact (isRandomKXOR_cond_bound hR GoodH _ hBad_meas (by positivity) hcond_spec).trans
    (add_le_add hGood_tail le_rfl)


end Papers.arxiv_2608_18048
