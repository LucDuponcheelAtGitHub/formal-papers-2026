module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor Khamzin, Mikhail Lifshits,
   "Estimates of $mm$-entropy of a stable Lévy process", arXiv:2605.28204v1,
   https://arxiv.org/abs/2605.28204. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_28204.Defs

import Mathlib.Probability.Moments.Variance
import PaperLib.Probability.LevyProcess.FiniteVariationJumps
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Large-Jump Covering Net and $J_1$ Perturbation Lemmas (`arXiv:2605.28204`)

This module formalizes the additive $J_1$-perturbation bound (Lemma 3.1), the simplex step
trajectory representation and open-simplex $J_1$-cube inclusion (Lemma 4.1) together with its
three boundary/coincident-time counterexamples, and the large-jump covering net bound (Lemma 3.2)
for finite-variation two-sided $\alpha$-stable Lévy processes ($0 < \alpha < 1$), all under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_28204.lemma_skorokhod_add_le`:
  additive $J_1$ perturbation bound.
- `Papers.arxiv_2605_28204.stepTraj`, `Papers.arxiv_2605_28204.stepTraj_def`,
  `Papers.arxiv_2605_28204.stepTraj_apply`,
  `Papers.arxiv_2605_28204.dist_stepTraj_zero_eq_zero`:
  step trajectories with linear drift on `SkorokhodD01`.
- `Papers.arxiv_2605_28204.lemma_stepTraj_dist_le`:
  open-simplex $J_1$-ball covering lemma, plus counterexamples
  `counterexample_lemma41_at_zero`, `counterexample_lemma41_at_one`, and
  `counterexample_lemma41_coincident`.
- `Papers.arxiv_2605_28204.lemma_largeJump_net`:
  covering-net cardinality and tail-probability bound for `largeJumpD01`.

## Source correspondence

In `mm_stable_J0C_260626.tex`:
- Section 3: `lemma_skorokhod_add_le`.
- Section 3: `lemma_largeJump_net`.
- Section 4.2: `stepTraj`, `lemma_stepTraj_dist_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_28204

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology unitInterval

section Lemma31

/-- Lemma 3.1: additive perturbation inequality for Billingsley's $J_1$
metric on `SkorokhodD01`. -/
theorem lemma_skorokhod_add_le (x₁ x₂ y₁ y₂ : SkorokhodD01) :
    dist (x₁ + x₂) (y₁ + y₂) ≤
      dist x₁ y₁ + unifDistD01 x₂ y₂ + y₂.oscillation (2 * dist x₁ y₁) := by
  rw [unifDistD01_def]
  exact SkorokhodD01.dist_add_le x₁ x₂ y₁ y₂

end Lemma31

section StepTraj

private lemma isCadlagOnIcc_indicator_Ici (t₀ : I) (c : ℝ) :
    IsCadlagOnIcc (fun s : I ↦ if t₀ ≤ s then c else 0) := by
  refine ⟨fun s _ ↦ ?_, fun s _ ↦ ?_⟩
  · by_cases hs : t₀ ≤ s
    · simp only [hs, ↓reduceIte]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      simp only [le_trans hs (show s < u from hu).le, ↓reduceIte]
    · simp only [hs, ↓reduceIte]
      have hopen : IsOpen {u : I | (u : ℝ) < (t₀ : ℝ)} :=
        isOpen_lt continuous_subtype_val continuous_const
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds (not_le.mp hs))] with u hu
      simp only [not_le_of_gt (show u < t₀ from hu), ↓reduceIte]
  · by_cases hs : t₀ < s
    · refine ⟨c, tendsto_const_nhds.congr' ?_⟩
      have hopen : IsOpen {u : I | (t₀ : ℝ) < (u : ℝ)} :=
        isOpen_lt continuous_const continuous_subtype_val
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hs)] with u hu
      simp only [le_of_lt (show t₀ < u from hu), ↓reduceIte]
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with u hu
      simp only [not_le_of_gt (lt_of_lt_of_le (show u < s from hu) (not_lt.mp hs)), ↓reduceIte]

private lemma isCadlagOnIcc_stepTraj (a : ℝ) {n : ℕ} (v : Fin n → ℝ) (t : Fin n → I) :
    IsCadlagOnIcc (fun s : I ↦ a * (s : ℝ) + ∑ i : Fin n, if t i ≤ s then v i else 0) := by
  have hdrift : IsCadlagOnIcc (fun s : I ↦ a * (s : ℝ)) :=
    (continuous_const.mul continuous_subtype_val).isCadlagOnIcc
  have hsum : IsCadlagOnIcc (fun s : I ↦ ∑ i : Fin n, if t i ≤ s then v i else 0) := by
    classical
    have hgen : ∀ S : Finset (Fin n),
        IsCadlagOnIcc (fun s : I ↦ ∑ i ∈ S, if t i ≤ s then v i else 0) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        simpa using isCadlagOnIcc_const 0
      | insert i S hi ih =>
        have hstep : IsCadlagOnIcc
            (fun s : I ↦ (if t i ≤ s then v i else 0) + ∑ j ∈ S, if t j ≤ s then v j else 0) :=
          (isCadlagOnIcc_indicator_Ici (t i) (v i)).add ih
        simpa only [Finset.sum_insert hi] using hstep
    exact hgen Finset.univ
  exact hdrift.add hsum

/-- Càdlàg step trajectory on `[0, 1]` with linear drift `a`, jump sizes `v : Fin n → ℝ`,
and jump times `t : Fin n → I`. -/
def stepTraj (a : ℝ) {n : ℕ} (v : Fin n → ℝ) (t : Fin n → I) : SkorokhodD01 :=
  ⟨fun s : I ↦ a * (s : ℝ) + ∑ i : Fin n, if t i ≤ s then v i else 0,
    isCadlagOnIcc_stepTraj a v t⟩

/-- Function-valued definitional unfolding of `stepTraj`. -/
theorem stepTraj_def (a : ℝ) {n : ℕ} (v : Fin n → ℝ) (t : Fin n → I) :
    (stepTraj a v t : I → ℝ) =
      fun s : I ↦ a * (s : ℝ) + ∑ i : Fin n, if t i ≤ s then v i else 0 := by
  ext s
  simp [stepTraj]

/-- Pointwise evaluation of `stepTraj`. -/
@[simp]
theorem stepTraj_apply (a : ℝ) {n : ℕ} (v : Fin n → ℝ) (t : Fin n → I) (s : I) :
    stepTraj a v t s = a * (s : ℝ) + ∑ i : Fin n, if t i ≤ s then v i else 0 := by
  simp [stepTraj]

/-- Zero-jump boundary case of Lemma 4.1: when `n = 0`, `stepTraj a v t` depends only on `a`,
so the $J_1$ distance vanishes regardless of `h`. -/
theorem dist_stepTraj_zero_eq_zero (a : ℝ) (v u : Fin 0 → ℝ) (t s : Fin 0 → I) :
    dist (stepTraj a v t) (stepTraj a u s) = 0 := by
  have heq : stepTraj a v t = stepTraj a u s := by
    ext x
    simp
  simp [heq]

end StepTraj

section Lemma41

private def extendPts {n : ℕ} (t : Fin n → I) (k : Fin (n + 2)) : ℝ :=
  if hk0 : k.1 = 0 then 0
  else if hk1 : k.1 = n + 1 then 1
  else (t ⟨k.1 - 1, by omega⟩ : ℝ)

private lemma extendPts_zero {n : ℕ} (t : Fin n → I) : extendPts t 0 = 0 := by
  simp [extendPts]

private lemma extendPts_last {n : ℕ} (t : Fin n → I) :
    extendPts t (Fin.last (n + 1)) = 1 := by
  simp [extendPts]

private lemma extendPts_succ_castSucc {n : ℕ} (t : Fin n → I) (i : Fin n) :
    extendPts t i.succ.castSucc = (t i : ℝ) := by
  have hne0 : (i.succ.castSucc : Fin (n + 2)).1 ≠ 0 := by simp
  have hne1 : (i.succ.castSucc : Fin (n + 2)).1 ≠ n + 1 := by
    simp only [Fin.val_castSucc, Fin.val_succ]
    omega
  simp only [extendPts, hne0, hne1, ↓reduceDIte]
  rfl

private lemma strictMono_extendPts {n : ℕ} {t : Fin n → I} (ht_strict : StrictMono t)
    (ht_int : ∀ i, 0 < (t i : ℝ) ∧ (t i : ℝ) < 1) :
    StrictMono (extendPts t) := by
  intro k₁ k₂ hk
  have hk_lt : k₁.1 < k₂.1 := hk
  by_cases h10 : k₁.1 = 0
  · by_cases h21 : k₂.1 = n + 1
    · simp [extendPts, h10, h21]
    · have h20 : k₂.1 ≠ 0 := by omega
      simp only [extendPts, h10, h20, h21, ↓reduceDIte]
      exact (ht_int ⟨k₂.1 - 1, by omega⟩).1
  · have h11 : k₁.1 ≠ n + 1 := by omega
    have h20 : k₂.1 ≠ 0 := by omega
    by_cases h21 : k₂.1 = n + 1
    · simp only [extendPts, h10, h11, h21, ↓reduceDIte]
      exact (ht_int ⟨k₁.1 - 1, by omega⟩).2
    · simp only [extendPts, h10, h11, h20, h21, ↓reduceDIte]
      exact ht_strict (Fin.mk_lt_mk.mpr (by omega))

private lemma abs_extendPts_sub_le {n : ℕ} {t s : Fin n → I} {h : ℝ} (hh0 : 0 ≤ h)
    (ht : ∀ i, |(t i : ℝ) - (s i : ℝ)| ≤ h) (k : Fin (n + 2)) :
    |extendPts t k - extendPts s k| ≤ h := by
  by_cases hk0 : k.1 = 0
  · simp [extendPts, hk0, hh0]
  · by_cases hk1 : k.1 = n + 1
    · simp [extendPts, hk1, hh0]
    · simp only [extendPts, hk0, hk1, ↓reduceDIte]
      exact ht ⟨k.1 - 1, by omega⟩

private def pwlSegment {n : ℕ} (t' s' : Fin (n + 2) → ℝ) (k : Fin (n + 1)) (x : ℝ) : ℝ :=
  s' k.castSucc +
    (s' k.succ - s' k.castSucc) / (t' k.succ - t' k.castSucc) * (x - t' k.castSucc)

private lemma pwlSegment_left {n : ℕ} (t' s' : Fin (n + 2) → ℝ) (k : Fin (n + 1)) :
    pwlSegment t' s' k (t' k.castSucc) = s' k.castSucc := by
  simp [pwlSegment]

private lemma pwlSegment_right {n : ℕ} {t' : Fin (n + 2) → ℝ} (ht' : StrictMono t')
    (s' : Fin (n + 2) → ℝ) (k : Fin (n + 1)) :
    pwlSegment t' s' k (t' k.succ) = s' k.succ := by
  have hne : t' k.succ - t' k.castSucc ≠ 0 :=
    sub_ne_zero.mpr (ht' k.castSucc_lt_succ).ne'
  simp [pwlSegment, div_mul_cancel₀ _ hne]

private lemma pwlSegment_strictMono {n : ℕ} {t' s' : Fin (n + 2) → ℝ}
    (ht' : StrictMono t') (hs' : StrictMono s') (k : Fin (n + 1)) :
    StrictMono (pwlSegment t' s' k) := by
  have hm : 0 < (s' k.succ - s' k.castSucc) / (t' k.succ - t' k.castSucc) :=
    div_pos (sub_pos.mpr (hs' k.castSucc_lt_succ)) (sub_pos.mpr (ht' k.castSucc_lt_succ))
  intro x y hxy
  dsimp only [pwlSegment]
  have := mul_lt_mul_of_pos_left (sub_lt_sub_right hxy (t' k.castSucc)) hm
  linarith

private lemma abs_pwlSegment_sub_le {n : ℕ} {t' s' : Fin (n + 2) → ℝ} (ht' : StrictMono t')
    {h : ℝ} (hbd : ∀ j : Fin (n + 2), |t' j - s' j| ≤ h) (k : Fin (n + 1)) {x : ℝ}
    (hx1 : t' k.castSucc ≤ x) (hx2 : x ≤ t' k.succ) :
    |pwlSegment t' s' k x - x| ≤ h := by
  have hdx : 0 < t' k.succ - t' k.castSucc := sub_pos.mpr (ht' k.castSucc_lt_succ)
  set w := (x - t' k.castSucc) / (t' k.succ - t' k.castSucc)
  have hw0 : 0 ≤ w := div_nonneg (sub_nonneg.mpr hx1) hdx.le
  have hw1 : w ≤ 1 := (div_le_one hdx).mpr (sub_le_sub_right hx2 _)
  have hid1 : pwlSegment t' s' k x - x =
      (1 - w) * (s' k.castSucc - t' k.castSucc) + w * (s' k.succ - t' k.succ) := by
    dsimp only [pwlSegment, w]
    field_simp [hdx.ne']
    ring
  rw [hid1]
  have h1 : |s' k.castSucc - t' k.castSucc| ≤ h := by
    rw [abs_sub_comm]; exact hbd k.castSucc
  have h2 : |s' k.succ - t' k.succ| ≤ h := by
    rw [abs_sub_comm]; exact hbd k.succ
  calc |(1 - w) * (s' k.castSucc - t' k.castSucc) + w * (s' k.succ - t' k.succ)|
      ≤ |(1 - w) * (s' k.castSucc - t' k.castSucc)| + |w * (s' k.succ - t' k.succ)| :=
        abs_add_le _ _
    _ = (1 - w) * |s' k.castSucc - t' k.castSucc| + w * |s' k.succ - t' k.succ| := by
        simp only [abs_mul, abs_of_nonneg (sub_nonneg.mpr hw1), abs_of_nonneg hw0]
    _ ≤ (1 - w) * h + w * h :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hw1))
          (mul_le_mul_of_nonneg_left h2 hw0)
    _ = h := by ring

private def pwlIndexSet {n : ℕ} (t' : Fin (n + 2) → ℝ) (x : I) : Finset (Fin (n + 1)) := by
  classical
  exact (Finset.univ : Finset (Fin (n + 1))).filter fun k ↦ t' k.castSucc ≤ (x : ℝ)

private lemma pwlIndexSet_nonempty {n : ℕ} {t' : Fin (n + 2) → ℝ} (ht0 : t' 0 = 0) (x : I) :
    (pwlIndexSet t' x).Nonempty := by
  classical
  exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [ht0] using x.2.1⟩⟩

private def pwlIndex {n : ℕ} (t' : Fin (n + 2) → ℝ) (ht0 : t' 0 = 0) (x : I) : Fin (n + 1) :=
  (pwlIndexSet t' x).max' (pwlIndexSet_nonempty ht0 x)

private def pwlFun {n : ℕ} (t' s' : Fin (n + 2) → ℝ) (ht0 : t' 0 = 0) (x : I) : ℝ :=
  pwlSegment t' s' (pwlIndex t' ht0 x) (x : ℝ)

private lemma pwlIndex_mem_Icc {n : ℕ} {t' : Fin (n + 2) → ℝ}
    (ht0 : t' 0 = 0) (ht1 : t' (Fin.last (n + 1)) = 1) (x : I) :
    t' (pwlIndex t' ht0 x).castSucc ≤ (x : ℝ) ∧
      (x : ℝ) ≤ t' (pwlIndex t' ht0 x).succ := by
  classical
  set k := pwlIndex t' ht0 x
  have hmem : k ∈ pwlIndexSet t' x := Finset.max'_mem _ _
  have hlo : t' k.castSucc ≤ (x : ℝ) := by
    rw [pwlIndexSet, Finset.mem_filter] at hmem
    exact hmem.2
  refine ⟨hlo, ?_⟩
  by_cases hlast : k = Fin.last n
  · rw [hlast, Fin.succ_last, ht1]
    exact x.2.2
  · have hkne : k.1 ≠ n := fun h ↦ hlast (Fin.ext h)
    have hkn : k.1 < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp k.2) hkne
    let j : Fin (n + 1) := ⟨k.1 + 1, by omega⟩
    have hkj : k < j := Fin.mk_lt_mk.mpr (Nat.lt_succ_self k.1)
    have hj_not : j ∉ pwlIndexSet t' x := fun hm ↦
      not_lt_of_ge (Finset.le_max' _ j hm) hkj
    rw [pwlIndexSet, Finset.mem_filter] at hj_not
    have hle : (x : ℝ) < t' j.castSucc := not_le.mp fun h ↦ hj_not ⟨Finset.mem_univ _, h⟩
    have hj_eq : j.castSucc = k.succ := Fin.ext rfl
    rw [hj_eq] at hle
    exact hle.le

private lemma pwlFun_eq_pwlSegment_of_mem {n : ℕ} {t' s' : Fin (n + 2) → ℝ} (ht' : StrictMono t')
    (ht0 : t' 0 = 0) {k : Fin (n + 1)} {x : I}
    (hx1 : t' k.castSucc ≤ (x : ℝ)) (hx2 : (x : ℝ) ≤ t' k.succ) :
    pwlFun t' s' ht0 x = pwlSegment t' s' k (x : ℝ) := by
  classical
  set k₀ := pwlIndex t' ht0 x
  have hk_mem : k ∈ pwlIndexSet t' x := by
    rw [pwlIndexSet, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hx1⟩
  have hk_le : k ≤ k₀ := Finset.le_max' _ k hk_mem
  rcases eq_or_lt_of_le hk_le with rfl | hlt
  · rfl
  · have hk₀_mem : k₀ ∈ pwlIndexSet t' x := Finset.max'_mem _ _
    have hk₀_lo : t' k₀.castSucc ≤ (x : ℝ) := by
      rw [pwlIndexSet, Finset.mem_filter] at hk₀_mem
      exact hk₀_mem.2
    have hfin_le : k.succ ≤ k₀.castSucc := Fin.mk_le_mk.mpr (by exact hlt)
    have ht_le : t' k.succ ≤ t' k₀.castSucc := ht'.monotone hfin_le
    have hx_eq : (x : ℝ) = t' k.succ := le_antisymm hx2 (ht_le.trans hk₀_lo)
    have ht_eq : t' k.succ = t' k₀.castSucc := le_antisymm ht_le (hk₀_lo.trans hx2)
    have hk_fin : k.succ = k₀.castSucc := ht'.injective ht_eq
    dsimp only [pwlFun]
    rw [hx_eq, ht_eq, pwlSegment_left, ← hk_fin, pwlSegment_right ht']

private lemma continuous_pwlFun {n : ℕ} {t' s' : Fin (n + 2) → ℝ} (ht' : StrictMono t')
    (ht0 : t' 0 = 0) (ht1 : t' (Fin.last (n + 1)) = 1) :
    Continuous (pwlFun t' s' ht0) := by
  let K : Fin (n + 1) → Set I :=
    fun k ↦ {x : I | t' k.castSucc ≤ (x : ℝ) ∧ (x : ℝ) ≤ t' k.succ}
  have hK_closed (k : Fin (n + 1)) : IsClosed (K k) :=
    isClosed_Icc.preimage continuous_subtype_val
  have hK_union : (⋃ k : Fin (n + 1), K k) = Set.univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true, K]
    exact ⟨pwlIndex t' ht0 x, pwlIndex_mem_Icc ht0 ht1 x⟩
  have hK_cont (k : Fin (n + 1)) : ContinuousOn (pwlFun t' s' ht0) (K k) := by
    have hseg : Continuous (fun x : I ↦ pwlSegment t' s' k (x : ℝ)) := by
      dsimp only [pwlSegment]
      fun_prop
    exact hseg.continuousOn.congr fun x hx ↦
      pwlFun_eq_pwlSegment_of_mem ht' ht0 hx.1 hx.2
  have hcont_on := (locallyFinite_of_finite K).continuousOn_iUnion hK_closed hK_cont
  rwa [hK_union, continuousOn_univ] at hcont_on

private lemma strictMono_pwlFun {n : ℕ} {t' s' : Fin (n + 2) → ℝ} (ht' : StrictMono t')
    (hs' : StrictMono s') (ht0 : t' 0 = 0) (ht1 : t' (Fin.last (n + 1)) = 1) :
    StrictMono (pwlFun t' s' ht0) := by
  classical
  intro x y hxy
  set k₁ := pwlIndex t' ht0 x
  set k₂ := pwlIndex t' ht0 y
  obtain ⟨hx1, hx2⟩ := pwlIndex_mem_Icc ht0 ht1 x
  obtain ⟨hy1, hy2⟩ := pwlIndex_mem_Icc ht0 ht1 y
  have hk1_mem : k₁ ∈ pwlIndexSet t' y := by
    rw [pwlIndexSet, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hx1.trans (le_of_lt hxy)⟩
  have hk_le : k₁ ≤ k₂ := Finset.le_max' _ k₁ hk1_mem
  rcases eq_or_lt_of_le hk_le with h_eq | h_lt
  · change pwlSegment t' s' k₁ (x : ℝ) < pwlSegment t' s' k₂ (y : ℝ)
    rw [← h_eq]
    exact pwlSegment_strictMono ht' hs' k₁ hxy
  · have hfin_le : k₁.succ ≤ k₂.castSucc := Fin.mk_le_mk.mpr (by exact h_lt)
    have hseg1 : pwlFun t' s' ht0 x ≤ s' k₁.succ := by
      dsimp only [pwlFun]
      rw [← pwlSegment_right ht' s' k₁]
      exact (pwlSegment_strictMono ht' hs' k₁).monotone hx2
    have hseg_mid : s' k₁.succ ≤ s' k₂.castSucc := hs'.monotone hfin_le
    have hseg2 : s' k₂.castSucc ≤ pwlFun t' s' ht0 y := by
      dsimp only [pwlFun]
      rw [← pwlSegment_left t' s' k₂]
      exact (pwlSegment_strictMono ht' hs' k₂).monotone hy1
    refine lt_of_le_of_ne (hseg1.trans (hseg_mid.trans hseg2)) fun heq ↦ ?_
    have h1 : pwlFun t' s' ht0 x = s' k₁.succ := le_antisymm hseg1 (heq ▸ hseg_mid.trans hseg2)
    have h2 : s' k₁.succ = s' k₂.castSucc := le_antisymm hseg_mid (h1 ▸ heq ▸ hseg2)
    have h3 : s' k₂.castSucc = pwlFun t' s' ht0 y := le_antisymm hseg2 (heq ▸ h1.trans h2 ▸ le_rfl)
    have hx_eq : (x : ℝ) = t' k₁.succ := by
      dsimp only [pwlFun] at h1
      rw [← pwlSegment_right ht' s' k₁] at h1
      exact (pwlSegment_strictMono ht' hs' k₁).injective h1
    have hy_eq : t' k₂.castSucc = (y : ℝ) := by
      dsimp only [pwlFun] at h3
      rw [← pwlSegment_left t' s' k₂] at h3
      exact (pwlSegment_strictMono ht' hs' k₂).injective h3
    have hk_eq : k₁.succ = k₂.castSucc := hs'.injective h2
    have hxy_eq : (x : ℝ) = (y : ℝ) := by rw [hx_eq, hk_eq, hy_eq]
    exact (show (x : ℝ) < (y : ℝ) from hxy).ne hxy_eq

private def pwlTimeChange {n : ℕ} {t s : Fin n → I} (ht_strict : StrictMono t)
    (ht_int : ∀ i, 0 < (t i : ℝ) ∧ (t i : ℝ) < 1) (hs_strict : StrictMono s)
    (hs_int : ∀ i, 0 < (s i : ℝ) ∧ (s i : ℝ) < 1) : TimeChange01 := by
  let t' := extendPts t
  let s' := extendPts s
  have ht' : StrictMono t' := strictMono_extendPts ht_strict ht_int
  have hs' : StrictMono s' := strictMono_extendPts hs_strict hs_int
  have ht0 : t' 0 = 0 := extendPts_zero t
  have ht1 : t' (Fin.last (n + 1)) = 1 := extendPts_last t
  have hs0 : s' 0 = 0 := extendPts_zero s
  have hs1 : s' (Fin.last (n + 1)) = 1 := extendPts_last s
  have hmem : ∀ x : I, pwlFun t' s' ht0 x ∈ I := fun x ↦ by
    obtain ⟨hx1, hx2⟩ := pwlIndex_mem_Icc ht0 ht1 x
    set k := pwlIndex t' ht0 x
    have hmono := (pwlSegment_strictMono ht' hs' k).monotone
    have hlo : 0 ≤ pwlFun t' s' ht0 x := by
      calc (0 : ℝ) = s' 0 := hs0.symm
        _ ≤ s' k.castSucc := hs'.monotone (Fin.zero_le _)
        _ = pwlSegment t' s' k (t' k.castSucc) := (pwlSegment_left t' s' k).symm
        _ ≤ pwlFun t' s' ht0 x := hmono hx1
    have hhi : pwlFun t' s' ht0 x ≤ 1 := by
      calc pwlFun t' s' ht0 x
          ≤ pwlSegment t' s' k (t' k.succ) := hmono hx2
        _ = s' k.succ := pwlSegment_right ht' s' k
        _ ≤ s' (Fin.last (n + 1)) := hs'.monotone (Fin.le_last _)
        _ = 1 := hs1
    exact ⟨hlo, hhi⟩
  let f : I → I := fun x ↦ ⟨pwlFun t' s' ht0 x, hmem x⟩
  have hf_cont : Continuous f := (continuous_pwlFun ht' ht0 ht1).subtype_mk hmem
  have hf_strict : StrictMono f := fun x y hxy ↦
    Subtype.coe_lt_coe.mp (strictMono_pwlFun ht' hs' ht0 ht1 hxy)
  have hf0 : f 0 = 0 := Subtype.ext (by
    have hx : t' (0 : Fin (n + 1)).castSucc ≤ ((0 : I) : ℝ) ∧
        ((0 : I) : ℝ) ≤ t' (0 : Fin (n + 1)).succ := by
      rw [Fin.castSucc_zero, ht0]
      exact ⟨le_rfl, (ht'.monotone (Fin.zero_le _)).trans_eq' ht0⟩
    change pwlFun t' s' ht0 0 = 0
    rw [pwlFun_eq_pwlSegment_of_mem ht' ht0 hx.1 hx.2,
      show ((0 : I) : ℝ) = t' (0 : Fin (n + 1)).castSucc from ht0.symm,
      pwlSegment_left, Fin.castSucc_zero, hs0])
  have hf1 : f 1 = 1 := Subtype.ext (by
    have hx : t' (Fin.last n).castSucc ≤ ((1 : I) : ℝ) ∧
        ((1 : I) : ℝ) ≤ t' (Fin.last n).succ := by
      rw [Fin.succ_last, ht1]
      exact ⟨(ht'.monotone (Fin.le_last _)).trans_eq ht1, le_rfl⟩
    change pwlFun t' s' ht0 1 = 1
    rw [pwlFun_eq_pwlSegment_of_mem ht' ht0 hx.1 hx.2,
      show ((1 : I) : ℝ) = t' (Fin.last n).succ by rw [Fin.succ_last, ht1]; rfl,
      pwlSegment_right ht', Fin.succ_last, hs1])
  have hf_surj : Function.Surjective f := fun y ↦ by
    let g : ℝ → ℝ := fun x ↦ pwlFun t' s' ht0 (Set.projIcc 0 1 zero_le_one x)
    have hg_cont : Continuous g :=
      (continuous_pwlFun ht' ht0 ht1).comp continuous_projIcc
    have hg0 : g 0 = 0 := by
      have h0 : Set.projIcc 0 1 zero_le_one 0 = (0 : I) :=
        Set.projIcc_of_mem zero_le_one ⟨le_rfl, zero_le_one⟩
      change pwlFun t' s' ht0 (Set.projIcc 0 1 zero_le_one 0) = 0
      rw [h0]
      exact congrArg Subtype.val hf0
    have hg1 : g 1 = 1 := by
      have h1 : Set.projIcc 0 1 zero_le_one 1 = (1 : I) :=
        Set.projIcc_of_mem zero_le_one ⟨zero_le_one, le_rfl⟩
      change pwlFun t' s' ht0 (Set.projIcc 0 1 zero_le_one 1) = 1
      rw [h1]
      exact congrArg Subtype.val hf1
    have hy_mem : (y : ℝ) ∈ Set.Icc (g 0) (g 1) := by rw [hg0, hg1]; exact y.2
    obtain ⟨x, hxI, hxg⟩ := intermediate_value_Icc zero_le_one hg_cont.continuousOn hy_mem
    refine ⟨⟨x, hxI⟩, Subtype.ext ?_⟩
    simpa [g, f, Set.projIcc_of_mem zero_le_one hxI] using hxg
  exact ⟨hf_cont.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective f ⟨hf_strict.injective, hf_surj⟩), hf_strict⟩

private lemma pwlTimeChange_apply {n : ℕ} {t s : Fin n → I} (ht_strict : StrictMono t)
    (ht_int : ∀ i, 0 < (t i : ℝ) ∧ (t i : ℝ) < 1) (hs_strict : StrictMono s)
    (hs_int : ∀ i, 0 < (s i : ℝ) ∧ (s i : ℝ) < 1) (x : I) :
    ((pwlTimeChange ht_strict ht_int hs_strict hs_int x : I) : ℝ) =
      pwlFun (extendPts t) (extendPts s) (extendPts_zero t) x :=
  rfl

private lemma pwlTimeChange_apply_pt {n : ℕ} {t s : Fin n → I} (ht_strict : StrictMono t)
    (ht_int : ∀ i, 0 < (t i : ℝ) ∧ (t i : ℝ) < 1) (hs_strict : StrictMono s)
    (hs_int : ∀ i, 0 < (s i : ℝ) ∧ (s i : ℝ) < 1) (i : Fin n) :
    pwlTimeChange ht_strict ht_int hs_strict hs_int (t i) = s i := by
  refine Subtype.ext ?_
  rw [pwlTimeChange_apply]
  have ht' : StrictMono (extendPts t) := strictMono_extendPts ht_strict ht_int
  have h1 : extendPts t i.castSucc.castSucc ≤ (t i : ℝ) := by
    rw [← extendPts_succ_castSucc t i]
    exact ht'.monotone (Fin.castSucc_le_succ i.castSucc)
  have h2 : (t i : ℝ) ≤ extendPts t i.castSucc.succ := by
    change (t i : ℝ) ≤ extendPts t i.succ.castSucc
    rw [extendPts_succ_castSucc]
  rw [pwlFun_eq_pwlSegment_of_mem ht' (extendPts_zero t) h1 h2]
  have hcast : (t i : ℝ) = extendPts t i.castSucc.succ := by
    change (t i : ℝ) = extendPts t i.succ.castSucc
    rw [extendPts_succ_castSucc]
  rw [hcast, pwlSegment_right ht']
  change extendPts s i.succ.castSucc = (s i : ℝ)
  exact extendPts_succ_castSucc s i

private lemma abs_pwlTimeChange_sub_le {n : ℕ} {t s : Fin n → I} (ht_strict : StrictMono t)
    (ht_int : ∀ i, 0 < (t i : ℝ) ∧ (t i : ℝ) < 1) (hs_strict : StrictMono s)
    (hs_int : ∀ i, 0 < (s i : ℝ) ∧ (s i : ℝ) < 1) {h : ℝ} (hh0 : 0 ≤ h)
    (ht : ∀ i, |(t i : ℝ) - (s i : ℝ)| ≤ h) (x : I) :
    |((pwlTimeChange ht_strict ht_int hs_strict hs_int x : I) : ℝ) - (x : ℝ)| ≤ h := by
  rw [pwlTimeChange_apply]
  obtain ⟨hx1, hx2⟩ := pwlIndex_mem_Icc (extendPts_zero t) (extendPts_last t) x
  exact abs_pwlSegment_sub_le (strictMono_extendPts ht_strict ht_int)
    (abs_extendPts_sub_le hh0 ht) _ hx1 hx2

/-- Lemma 4.1: on the open simplex `StrictMono t ∧ ∀ i, 0 < t i < 1`,
any `(u, s)` in the `ℓ∞`-cube of half-width `h ≤ r / (4 * (n + |a|))` lies inside the $J_1$-ball
of radius `r` around `stepTraj a v t`. -/
theorem lemma_stepTraj_dist_le {n : ℕ} {a r h : ℝ} (hr : 0 < r) (hh0 : 0 ≤ h)
    (hna : 0 < (n : ℝ) + |a|) (hh : h ≤ r / (4 * ((n : ℝ) + |a|)))
    {v u : Fin n → ℝ} {t s : Fin n → I}
    (ht_strict : StrictMono t) (ht_int : ∀ i, 0 < (t i : ℝ) ∧ (t i : ℝ) < 1)
    (hs_strict : StrictMono s) (hs_int : ∀ i, 0 < (s i : ℝ) ∧ (s i : ℝ) < 1)
    (hv : ∀ i, |v i - u i| ≤ h) (ht : ∀ i, |(t i : ℝ) - (s i : ℝ)| ≤ h) :
    dist (stepTraj a v t) (stepTraj a u s) < r := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa [dist_stepTraj_zero_eq_zero a v u t s] using hr
  · let θ : TimeChange01 := pwlTimeChange ht_strict ht_int hs_strict hs_int
    have hθ_pt : ∀ i, θ (t i) = s i :=
      pwlTimeChange_apply_pt ht_strict ht_int hs_strict hs_int
    have hθ_dist : ∀ x : I, |(θ x : ℝ) - (x : ℝ)| ≤ h :=
      abs_pwlTimeChange_sub_le ht_strict ht_int hs_strict hs_int hh0 ht
    have hna_ge1 : (1 : ℝ) ≤ (n : ℝ) + |a| := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith [abs_nonneg a]
    have hmul : ((n : ℝ) + |a|) * h ≤ r / 4 := by
      calc ((n : ℝ) + |a|) * h
          ≤ ((n : ℝ) + |a|) * (r / (4 * ((n : ℝ) + |a|))) :=
            mul_le_mul_of_nonneg_left hh hna.le
        _ = r / 4 := by field_simp [hna.ne']
    have h_le_r4 : h ≤ r / 4 := by
      calc h = 1 * h := (one_mul h).symm
        _ ≤ ((n : ℝ) + |a|) * h := mul_le_mul_of_nonneg_right hna_ge1 hh0
        _ ≤ r / 4 := hmul
    have hcost : skorokhodJ1Cost (stepTraj a u s) (stepTraj a v t) θ ≤ r / 4 := by
      refine skorokhodJ1Cost_le (fun x ↦ (hθ_dist x).trans h_le_r4) fun x ↦ ?_
      rw [stepTraj_apply, stepTraj_apply]
      have hsum_eq :
          (∑ i : Fin n, if s i ≤ θ x then u i else 0) -
            (∑ i : Fin n, if t i ≤ x then v i else 0) =
          ∑ i : Fin n, if t i ≤ x then u i - v i else 0 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [← hθ_pt i, θ.strictMono.le_iff_le]
        split_ifs <;> ring
      have hdiff_eq :
          a * (θ x : ℝ) + (∑ i : Fin n, if s i ≤ θ x then u i else 0) -
            (a * (x : ℝ) + ∑ i : Fin n, if t i ≤ x then v i else 0) =
          a * ((θ x : ℝ) - (x : ℝ)) + ∑ i : Fin n, if t i ≤ x then u i - v i else 0 := by
        rw [← hsum_eq]
        ring
      rw [hdiff_eq]
      have hsum_bd : |∑ i : Fin n, if t i ≤ x then u i - v i else 0| ≤ (n : ℝ) * h := by
        calc |∑ i : Fin n, if t i ≤ x then u i - v i else 0|
            ≤ ∑ i : Fin n, |if t i ≤ x then u i - v i else 0| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ : Fin n, h := Finset.sum_le_sum fun i _ ↦ by
              split_ifs
              · simpa [abs_sub_comm] using hv i
              · simpa using hh0
          _ = (n : ℝ) * h := by simp
      calc |a * ((θ x : ℝ) - (x : ℝ)) + ∑ i : Fin n, if t i ≤ x then u i - v i else 0|
          ≤ |a * ((θ x : ℝ) - (x : ℝ))| +
              |∑ i : Fin n, if t i ≤ x then u i - v i else 0| := abs_add_le _ _
        _ ≤ |a| * h + (n : ℝ) * h := by
            rw [abs_mul]
            exact add_le_add (mul_le_mul_of_nonneg_left (hθ_dist x) (abs_nonneg a)) hsum_bd
        _ = ((n : ℝ) + |a|) * h := by ring
        _ ≤ r / 4 := hmul
    have hdist : dist (stepTraj a v t) (stepTraj a u s) ≤ r / 4 := by
      rw [SkorokhodD01.dist_eq, skorokhodJ1Dist_comm]
      exact (skorokhodJ1Dist_le_cost _ _ θ).trans hcost
    linarith

end Lemma41

section Lemma41Counterexamples

/-- Counterexample showing Lemma 4.1 fails when a jump lies at the left boundary `t₀ = 0`:
all other hypotheses of `lemma_stepTraj_dist_le` hold (even at half-width
`h ≤ r / (8 * (1 + |a|))` of a cube of edge length `r / (4 * (1 + |a|))`), yet `dist ≥ 1 > r`. -/
theorem counterexample_lemma41_at_zero :
    ∃ (a r h : ℝ) (v u : Fin 1 → ℝ) (t s : Fin 1 → I),
      0 < r ∧ 0 ≤ h ∧ 0 < (1 : ℝ) + |a| ∧ h ≤ r / (8 * ((1 : ℝ) + |a|)) ∧
      StrictMono t ∧ (t 0 : ℝ) = 0 ∧ (∀ i, (t i : ℝ) < 1) ∧
      StrictMono s ∧ (∀ i, 0 < (s i : ℝ) ∧ (s i : ℝ) < 1) ∧
      (∀ i, |v i - u i| ≤ h) ∧ (∀ i, |(t i : ℝ) - (s i : ℝ)| ≤ h) ∧
      1 ≤ dist (stepTraj a v t) (stepTraj a u s) ∧
      r < dist (stepTraj a v t) (stepTraj a u s) := by
  let s0 : I := ⟨1 / 16, by norm_num, by norm_num⟩
  refine ⟨0, 1 / 2, 1 / 16, ![1], ![1], ![0], ![s0],
    by norm_num, by norm_num, by norm_num, by norm_num,
    fun i j hij ↦ absurd (Subsingleton.elim i j ▸ hij) (lt_irrefl _),
    by norm_num,
    fun i ↦ by fin_cases i; norm_num,
    fun i j hij ↦ absurd (Subsingleton.elim i j ▸ hij) (lt_irrefl _),
    fun i ↦ by fin_cases i; norm_num [s0],
    fun i ↦ by fin_cases i; norm_num,
    fun i ↦ by fin_cases i; norm_num [s0], ?_⟩
  have h0 : |(stepTraj 0 ![1] ![0]) 0 - (stepTraj 0 ![1] ![s0]) 0| = 1 := by
    have hnot : ¬ s0 ≤ 0 := by
      change ¬ ((1 / 16 : ℝ) ≤ 0)
      norm_num
    simp [stepTraj_apply, hnot]
  have hle : (1 : ℝ) ≤ dist (stepTraj 0 ![1] ![0]) (stepTraj 0 ![1] ![s0]) := by
    rw [SkorokhodD01.dist_eq]
    exact h0.symm.trans_le
      (abs_apply_zero_sub_le_skorokhodJ1Dist (stepTraj 0 ![1] ![0]) (stepTraj 0 ![1] ![s0]))
  exact ⟨hle, by linarith⟩

/-- Counterexample showing Lemma 4.1 fails when a jump lies at the right boundary `t₀ = 1`:
all other hypotheses of `lemma_stepTraj_dist_le` hold (even at half-width
`h ≤ r / (8 * (1 + |a|))` of a cube of edge length `r / (4 * (1 + |a|))`), yet `dist ≥ 1 > r`. -/
theorem counterexample_lemma41_at_one :
    ∃ (a r h : ℝ) (v u : Fin 1 → ℝ) (t s : Fin 1 → I),
      0 < r ∧ 0 ≤ h ∧ 0 < (1 : ℝ) + |a| ∧ h ≤ r / (8 * ((1 : ℝ) + |a|)) ∧
      StrictMono t ∧ (t 0 : ℝ) = 1 ∧ (∀ i, 0 < (t i : ℝ)) ∧
      StrictMono s ∧ (∀ i, 0 < (s i : ℝ) ∧ (s i : ℝ) < 1) ∧
      (∀ i, |v i - u i| ≤ h) ∧ (∀ i, |(t i : ℝ) - (s i : ℝ)| ≤ h) ∧
      1 ≤ dist (stepTraj a v t) (stepTraj a u s) ∧
      r < dist (stepTraj a v t) (stepTraj a u s) := by
  let s0 : I := ⟨15 / 16, by norm_num, by norm_num⟩
  refine ⟨0, 1 / 2, 1 / 16, ![1], ![1], ![1], ![s0],
    by norm_num, by norm_num, by norm_num, by norm_num,
    fun i j hij ↦ absurd (Subsingleton.elim i j ▸ hij) (lt_irrefl _),
    by norm_num,
    fun i ↦ by fin_cases i; norm_num,
    fun i j hij ↦ absurd (Subsingleton.elim i j ▸ hij) (lt_irrefl _),
    fun i ↦ by fin_cases i; norm_num [s0],
    fun i ↦ by fin_cases i; norm_num,
    fun i ↦ by fin_cases i; norm_num [s0], ?_⟩
  have h1 : (1 : ℝ) ≤ dist (stepTraj 0 ![1] ![1]) (stepTraj 0 ![1] ![s0]) := by
    rw [SkorokhodD01.dist_eq]
    refine le_ciInf fun θ ↦ ?_
    have hs0_lt : s0 < 1 := Subtype.coe_lt_coe.mp (by norm_num [s0])
    have hθ_lt : θ s0 < 1 := by simpa [θ.map_one] using θ.strictMono hs0_lt
    have hnot : ¬ (1 : I) ≤ θ s0 := not_le.mpr hθ_lt
    have heq : |(stepTraj 0 ![1] ![1]) (θ s0) - (stepTraj 0 ![1] ![s0]) s0| = 1 := by
      simp [stepTraj_apply, hnot]
    exact heq.symm.trans_le
      (abs_apply_sub_le_skorokhodJ1Cost (stepTraj 0 ![1] ![1]) (stepTraj 0 ![1] ![s0]) θ s0)
  exact ⟨h1, by linarith⟩

/-- Counterexample showing Lemma 4.1 fails for interior coincident jump times `t₀ = t₁ = 1 / 2`:
`t` lies in `(0, 1)^2` and is monotone (`t₀ = t₁`), `s` is strictly increasing, and `h` satisfies
even `h ≤ r / (8 * (2 + |a|))`, yet `dist ≥ 1 > r`. -/
theorem counterexample_lemma41_coincident :
    ∃ (a r h : ℝ) (v u : Fin 2 → ℝ) (t s : Fin 2 → I),
      0 < r ∧ 0 ≤ h ∧ 0 < (2 : ℝ) + |a| ∧ h ≤ r / (8 * ((2 : ℝ) + |a|)) ∧
      Monotone t ∧ t 0 = t 1 ∧ (∀ i, 0 < (t i : ℝ) ∧ (t i : ℝ) < 1) ∧
      StrictMono s ∧ (∀ i, 0 < (s i : ℝ) ∧ (s i : ℝ) < 1) ∧
      (∀ i, |v i - u i| ≤ h) ∧ (∀ i, |(t i : ℝ) - (s i : ℝ)| ≤ h) ∧
      1 ≤ dist (stepTraj a v t) (stepTraj a u s) ∧
      r < dist (stepTraj a v t) (stepTraj a u s) := by
  let half : I := ⟨1 / 2, by norm_num, by norm_num⟩
  let s0 : I := ⟨15 / 32, by norm_num, by norm_num⟩
  let s1 : I := ⟨17 / 32, by norm_num, by norm_num⟩
  let t : Fin 2 → I := ![half, half]
  let s : Fin 2 → I := ![s0, s1]
  refine ⟨0, 1 / 2, 1 / 32, ![1, 1], ![1, 1], t, s,
    by norm_num, by norm_num, by norm_num, by norm_num,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [t],
    rfl,
    fun i ↦ by fin_cases i <;> norm_num [t, half],
    fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp at hij
      exact Subtype.coe_lt_coe.mp (by norm_num [s, s0, s1]),
    fun i ↦ by fin_cases i <;> norm_num [s, s0, s1],
    fun i ↦ by fin_cases i <;> norm_num,
    fun i ↦ by fin_cases i <;> norm_num [t, s, half, s0, s1], ?_⟩
  have h1 : (1 : ℝ) ≤ dist (stepTraj 0 ![1, 1] t) (stepTraj 0 ![1, 1] s) := by
    rw [SkorokhodD01.dist_eq]
    refine le_ciInf fun θ ↦ ?_
    have hg : stepTraj 0 ![1, 1] s half = 1 := by
      have h0 : s0 ≤ half := Subtype.coe_le_coe.mp (by norm_num [s0, half])
      have h1' : ¬ s1 ≤ half := Subtype.coe_le_coe.not.mpr (by norm_num [s1, half])
      simp [stepTraj_apply, Fin.sum_univ_two, s, h0, h1']
    have hf : stepTraj 0 ![1, 1] t (θ half) = 0 ∨ stepTraj 0 ![1, 1] t (θ half) = 2 := by
      by_cases hle : half ≤ θ half
      · right; simp [stepTraj_apply, Fin.sum_univ_two, t, hle]; norm_num
      · left; simp [stepTraj_apply, Fin.sum_univ_two, t, hle]
    have habs : |stepTraj 0 ![1, 1] t (θ half) - stepTraj 0 ![1, 1] s half| = 1 := by
      rcases hf with hval | hval <;> rw [hval, hg] <;> norm_num
    exact habs.symm.trans_le
      (abs_apply_sub_le_skorokhodJ1Cost (stepTraj 0 ![1, 1] t) (stepTraj 0 ![1, 1] s) θ half)
  exact ⟨h1, by linarith⟩

end Lemma41Counterexamples

section Lemma32

private lemma ae_measure_time_one_eq_zero (α d₁ d₂ : ℝ) :
    ∀ᵐ ω ∂fvStableLaw α d₁ d₂, ω (({1} : Set ℝ) ×ˢ Set.univ) = 0 := by
  let A : Set (ℝ × ℝ) := ({1} : Set ℝ) ×ˢ Set.univ
  have hA : MeasurableSet A := (measurableSet_singleton 1).prod MeasurableSet.univ
  have hΛ : fvStableIntensity α d₁ d₂ A = 0 := by
    rw [fvStableIntensity_def, fvPrmIntensity_def, Measure.prod_prod,
      Measure.restrict_apply (measurableSet_singleton 1)]
    have hvol : (volume : Measure ℝ) ({1} ∩ Ioi 0) = 0 :=
      le_antisymm ((measure_mono inter_subset_left).trans_eq Real.volume_singleton) zero_le
    rw [hvol, zero_mul]
  have hlaw := (isPoissonRandomMeasure_fvStableLaw α d₁ d₂).hasLaw hA (hΛ ▸ ENNReal.zero_lt_top)
  rw [hΛ, ENNReal.toNNReal_zero, TauCeti.Probability.poissonMeasure_zero,
    Measure.map_dirac' Measurable.of_discrete, Nat.cast_zero] at hlaw
  exact (ae_map_iff hlaw.aemeasurable (measurableSet_singleton 0)).mp
    (by rw [hlaw.map_eq]; simp)

private lemma one_notMem_jumpFinsetGt_largeJumpD01 {a ε : ℝ} (hε : 0 < ε)
    {ω : Measure (ℝ × ℝ)} (hω : fvPrmGood ω) (hs : fvPrmTimeSimple ω)
    (h1 : ω (({1} : Set ℝ) ×ˢ Set.univ) = 0) :
    (1 : I) ∉ (largeJumpD01 a ε ω).jumpFinsetGt ε := by
  intro hmem
  have hS : MeasurableSet {u : ℝ | ε < |u|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hgt : ε < |(largeJumpD01 a ε ω).jump 1| :=
    (SkorokhodD01.mem_jumpFinsetGt _ hε 1).mp hmem
  rw [largeJumpD01_def] at hgt
  have hj_ne : pathJump (fvPrmProcess a {u : ℝ | ε < |u|} · ω) (1 : ℝ) ≠ 0 := by
    have hjump_eq : (fvPrmD01 a {u : ℝ | ε < |u|} ω).jump 1 =
        pathJump (fvPrmProcess a {u : ℝ | ε < |u|} · ω) 1 :=
      jump_fvPrmD01_eq_pathJump a {u : ℝ | ε < |u|} ω (1 : I)
    rw [← hjump_eq]
    intro hz
    rw [hz, abs_zero] at hgt
    linarith
  obtain ⟨u, _, _, hω1u, _, _⟩ :=
    exists_atom_of_pathJump_ne_zero hS zero_lt_one hω hs hj_ne
  have hle : ω ({(1, u)} : Set (ℝ × ℝ)) ≤ ω (({1} : Set ℝ) ×ˢ Set.univ) :=
    measure_mono (singleton_subset_iff.mpr ⟨rfl, mem_univ u⟩)
  rw [hω1u, h1] at hle
  exact one_ne_zero (le_antisymm hle zero_le)

private lemma largeJumpD01_eq_stepTraj {a ε : ℝ} (hε : 0 < ε) {ω : Measure (ℝ × ℝ)}
    (hω : fvPrmGood ω) (hs : fvPrmTimeSimple ω) (h1 : ω (({1} : Set ℝ) ×ˢ Set.univ) = 0) :
    let F := (largeJumpD01 a ε ω).jumpFinsetGt ε
    let e := F.orderIsoOfFin rfl
    let t : Fin F.card → I := fun i ↦ (e i).1
    let v : Fin F.card → ℝ := fun i ↦ (largeJumpD01 a ε ω).jump (t i)
    largeJumpD01 a ε ω = stepTraj a v t ∧
      StrictMono t ∧ (∀ i, 0 < (t i : ℝ) ∧ (t i : ℝ) < 1) ∧
      (∀ M : ℝ, 0 < M → (largeJumpD01 a ε ω).jumpCountGt M = 0 → ∀ i, |v i| ≤ M) := by
  classical
  set F := (largeJumpD01 a ε ω).jumpFinsetGt ε
  set e := F.orderIsoOfFin rfl
  let t : Fin F.card → I := fun i ↦ (e i).1
  let v : Fin F.card → ℝ := fun i ↦ (largeJumpD01 a ε ω).jump (t i)
  have hS : MeasurableSet {u : ℝ | ε < |u|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hpath : largeJumpD01 a ε ω = stepTraj a v t := by
    ext x
    rw [largeJumpD01_def, fvPrmD01_eq_sum_jump a hS hε Subset.rfl hω hs x, stepTraj_apply]
    congr 1
    rw [← largeJumpD01_def, ← Finset.sum_coe_sort F]
    exact (Fintype.sum_equiv e.toEquiv _ _ fun _ ↦ rfl).symm
  have ht_strict : StrictMono t := fun i j hij ↦ e.strictMono hij
  have ht_int : ∀ i, 0 < (t i : ℝ) ∧ (t i : ℝ) < 1 := fun i ↦ by
    have hmem : t i ∈ F := (e i).2
    have hne0 : t i ≠ 0 := fun h0 ↦
      SkorokhodD01.zero_notMem_jumpFinsetGt _ hε.le (h0 ▸ hmem)
    have hne1 : t i ≠ 1 := fun h1' ↦
      one_notMem_jumpFinsetGt_largeJumpD01 hε hω hs h1 (h1' ▸ hmem)
    exact ⟨lt_of_le_of_ne (t i).2.1 (Subtype.coe_ne_coe.mpr hne0).symm,
      lt_of_le_of_ne (t i).2.2 (Subtype.coe_ne_coe.mpr hne1)⟩
  have hv_bd : ∀ M : ℝ, 0 < M → (largeJumpD01 a ε ω).jumpCountGt M = 0 → ∀ i, |v i| ≤ M := by
    intro M hM hcnt i
    by_contra! hgt
    have hmemM : t i ∈ (largeJumpD01 a ε ω).jumpFinsetGt M :=
      (SkorokhodD01.mem_jumpFinsetGt _ hM (t i)).mpr hgt
    have hcard_pos : 0 < (largeJumpD01 a ε ω).jumpCountGt M :=
      Finset.card_pos.mpr ⟨t i, hmemM⟩
    omega
  exact ⟨hpath, ht_strict, ht_int, hv_bd⟩

private lemma prob_jumpCountGt_pos_le {α d₁ d₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (a : ℝ) {ε M : ℝ} (hε : 0 < ε) (hεM : ε ≤ M) :
    (fvStableLaw α d₁ d₂).real {ω : Measure (ℝ × ℝ) | 0 < (largeJumpD01 a ε ω).jumpCountGt M} ≤
      tailIntensity α d₁ d₂ M := by
  have hM : 0 < M := hε.trans_le hεM
  have hlaw := hasLaw_jumpCountGt_largeJumpD01 hα0 hα1 hd₁ hd₂ a hM hεM
  set r := Real.toNNReal (tailIntensity α d₁ d₂ M)
  have hev : {ω : Measure (ℝ × ℝ) | 0 < (largeJumpD01 a ε ω).jumpCountGt M} =
      (fun ω ↦ (largeJumpD01 a ε ω).jumpCountGt M) ⁻¹' ({0}ᶜ) := by
    ext ω
    simp [Nat.pos_iff_ne_zero]
  have hm : Measurable (fun ω : Measure (ℝ × ℝ) ↦ (largeJumpD01 a ε ω).jumpCountGt M) :=
    (SkorokhodD01.measurable_jumpCountGt hM).comp (measurable_largeJumpD01 a ε)
  have hmap_real :
      (fvStableLaw α d₁ d₂).real
          ((fun ω : Measure (ℝ × ℝ) ↦ (largeJumpD01 a ε ω).jumpCountGt M) ⁻¹' ({0}ᶜ)) =
        ((fvStableLaw α d₁ d₂).map
          (fun ω : Measure (ℝ × ℝ) ↦ (largeJumpD01 a ε ω).jumpCountGt M)).real {0}ᶜ := by
    rw [measureReal_def, measureReal_def, Measure.map_apply hm (measurableSet_singleton 0).compl]
  rw [hev, hmap_real, hlaw.map_eq, measureReal_compl (measurableSet_singleton 0),
    probReal_univ, TauCeti.Probability.poissonMeasure_real_singleton_zero r]
  have hr_eq : (r : ℝ) = tailIntensity α d₁ d₂ M :=
    Real.coe_toNNReal _ (tailIntensity_nonneg hα0 hd₁ hd₂ hM.le)
  rw [hr_eq]
  linarith [Real.add_one_le_exp (-tailIntensity α d₁ d₂ M)]

private lemma prob_jumpCountGt_gt_two_mul_le {α d₁ d₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hsum : 0 < d₁ + d₂) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (fvStableLaw α d₁ d₂).real
        {ω : Measure (ℝ × ℝ) |
          2 * tailIntensity α d₁ d₂ ε < ((largeJumpD01 a ε ω).jumpCountGt ε : ℝ)} ≤
      1 / tailIntensity α d₁ d₂ ε := by
  let X : Measure (ℝ × ℝ) → ℝ := fun ω ↦ ((largeJumpD01 a ε ω).jumpCountGt ε : ℝ)
  set G := tailIntensity α d₁ d₂ ε
  have hG : 0 < G := tailIntensity_pos hα0 hsum hε
  set r := Real.toNNReal G
  have hr : (r : ℝ) = G := Real.coe_toNNReal _ hG.le
  have hlaw : HasLaw X ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) (fvStableLaw α d₁ d₂) :=
    hasLaw_natCast_jumpCountGt_largeJumpD01 hα0 hα1 hd₁ hd₂ a hε le_rfl
  have hLp : MemLp X 2 (fvStableLaw α d₁ d₂) :=
    hlaw.memLp (TauCeti.Probability.memLp_id_map_cast_poissonMeasure r 2)
  have hmean : (fvStableLaw α d₁ d₂)[X] = G := by
    rw [TauCeti.Probability.integral_of_hasLaw_map_cast_poissonMeasure hlaw, hr]
  have hvar : variance X (fvStableLaw α d₁ d₂) = G := by
    rw [TauCeti.Probability.variance_of_hasLaw_map_cast_poissonMeasure hlaw, hr]
  have hsub : {ω : Measure (ℝ × ℝ) | 2 * G < X ω} ⊆
      {ω : Measure (ℝ × ℝ) | G ≤ |X ω - (fvStableLaw α d₁ d₂)[X]|} := by
    intro ω hω
    rw [mem_ofPred_eq, hmean]
    exact le_trans (by linarith [show 2 * G < X ω from hω]) (le_abs_self _)
  have hcheb := meas_ge_le_variance_div_sq hLp hG
  rw [hvar, show G / G ^ 2 = 1 / G by field_simp [hG.ne']] at hcheb
  have hreal : (fvStableLaw α d₁ d₂).real {ω | G ≤ |X ω - (fvStableLaw α d₁ d₂)[X]|} ≤ 1 / G := by
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  exact (measureReal_mono hsub).trans hreal

private def isOpenSimplex {n : ℕ} (t : Fin n → I) : Prop :=
  StrictMono t ∧ ∀ i, 0 < (t i : ℝ) ∧ (t i : ℝ) < 1

private def inCell (h M : ℝ) {n K_v K_t : ℕ}
    (c : (Fin n → Fin K_v) × (Fin n → Fin K_t)) (v : Fin n → ℝ) (t : Fin n → I) : Prop :=
  (∀ i, (c.1 i : ℝ) * h ≤ v i + M ∧ v i + M ≤ ((c.1 i : ℝ) + 1) * h) ∧
  (∀ i, (c.2 i : ℝ) * h ≤ (t i : ℝ) ∧ (t i : ℝ) ≤ ((c.2 i : ℝ) + 1) * h)

private noncomputable def cellRep (a h M : ℝ) {n K_v K_t : ℕ}
    (c : (Fin n → Fin K_v) × (Fin n → Fin K_t)) : SkorokhodD01 := by
  classical
  exact if hc : ∃ (v : Fin n → ℝ) (t : Fin n → I), isOpenSimplex t ∧ inCell h M c v t then
    stepTraj a hc.choose hc.choose_spec.choose
  else
    stepTraj a Fin.elim0 Fin.elim0

private noncomputable def largeJumpNet (a h M : ℝ) (N_max K_v K_t : ℕ) : Finset SkorokhodD01 := by
  classical
  exact (Finset.range (N_max + 1)).biUnion fun n ↦
    (Finset.univ : Finset ((Fin n → Fin K_v) × (Fin n → Fin K_t))).image (cellRep a h M)

private def largeJumpNetConst (α d₁ d₂ a B M : ℝ) : ℝ :=
  let G₁ := tailIntensity α d₁ d₂ 1
  let C₁ := 16 * M * (|a| + 3) * G₁ + 1
  let C₂ := C₁ ^ 2
  |Real.log (3 * G₁)| / Real.log 2 + α + 2 * G₁ * Real.log C₂ / Real.log 2 +
    4 * G₁ * (α + B) + 1

private lemma largeJumpNet_cover {a ε B M : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (N_max : ℕ) {ω : Measure (ℝ × ℝ)}
    (hω : fvPrmGood ω) (hs : fvPrmTimeSimple ω) (h1 : ω (({1} : Set ℝ) ×ˢ Set.univ) = 0)
    (hcntM : (largeJumpD01 a ε ω).jumpCountGt M = 0)
    (hcntN : (largeJumpD01 a ε ω).jumpCountGt ε ≤ N_max) :
    let h := ε ^ B / (4 * ((N_max : ℝ) + |a| + 1))
    let K_v := ⌊2 * M / h⌋₊ + 1
    let K_t := ⌊1 / h⌋₊ + 1
    ∃ y ∈ largeJumpNet a h M N_max K_v K_t, dist (largeJumpD01 a ε ω) y < ε ^ B := by
  classical
  intro h K_v K_t
  obtain ⟨hpath, ht_strict, ht_int, hv_bd⟩ := largeJumpD01_eq_stepTraj hε hω hs h1
  set F := (largeJumpD01 a ε ω).jumpFinsetGt ε
  set n := F.card
  set e := F.orderIsoOfFin rfl
  let t : Fin n → I := fun i ↦ (e i).1
  let v : Fin n → ℝ := fun i ↦ (largeJumpD01 a ε ω).jump (t i)
  have hna_pos : 0 < (N_max : ℝ) + |a| + 1 := by positivity
  have hεB : 0 < ε ^ B := Real.rpow_pos_of_pos hε B
  have hh0 : 0 < h := by dsimp only [h]; positivity
  have hvM : ∀ i, |v i| ≤ M := hv_bd M hM hcntM
  have hcv : ∀ i, ⌊(v i + M) / h⌋₊ < K_v := fun i ↦ by
    have hle : (v i + M) / h ≤ 2 * M / h := by
      gcongr
      linarith [(abs_le.mp (hvM i)).2]
    have hfl : (⌊(v i + M) / h⌋₊ : ℝ) ≤ 2 * M / h :=
      (Nat.floor_le (div_nonneg (by linarith [(abs_le.mp (hvM i)).1]) hh0.le)).trans hle
    exact Nat.lt_succ_of_le (Nat.le_of_lt_succ (by
      exact_mod_cast hfl.trans_lt (Nat.lt_floor_add_one (2 * M / h))))
  have hct : ∀ i, ⌊(t i : ℝ) / h⌋₊ < K_t := fun i ↦ by
    have hle : (t i : ℝ) / h ≤ 1 / h := by gcongr; exact (t i).2.2
    have hfl : (⌊(t i : ℝ) / h⌋₊ : ℝ) ≤ 1 / h :=
      (Nat.floor_le (div_nonneg (t i).2.1 hh0.le)).trans hle
    exact Nat.lt_succ_of_le (Nat.le_of_lt_succ (by
      exact_mod_cast hfl.trans_lt (Nat.lt_floor_add_one (1 / h))))
  let c : (Fin n → Fin K_v) × (Fin n → Fin K_t) :=
    (fun i ↦ ⟨⌊(v i + M) / h⌋₊, hcv i⟩, fun i ↦ ⟨⌊(t i : ℝ) / h⌋₊, hct i⟩)
  have hc_mem : isOpenSimplex t ∧ inCell h M c v t := by
    refine ⟨⟨ht_strict, ht_int⟩, fun i ↦ ?_, fun i ↦ ?_⟩
    · have hnn : 0 ≤ (v i + M) / h :=
        div_nonneg (by linarith [(abs_le.mp (hvM i)).1]) hh0.le
      refine ⟨(le_div_iff₀ hh0).mp (Nat.floor_le hnn),
        (div_lt_iff₀ hh0).mp (Nat.lt_floor_add_one _) |>.le⟩
    · have hnn : 0 ≤ (t i : ℝ) / h := div_nonneg (t i).2.1 hh0.le
      refine ⟨(le_div_iff₀ hh0).mp (Nat.floor_le hnn),
        (div_lt_iff₀ hh0).mp (Nat.lt_floor_add_one _) |>.le⟩
  have hex : ∃ (u : Fin n → ℝ) (s : Fin n → I), isOpenSimplex s ∧ inCell h M c u s :=
    ⟨v, t, hc_mem⟩
  let u := hex.choose
  let s := hex.choose_spec.choose
  have hu_spec : isOpenSimplex s ∧ inCell h M c u s := hex.choose_spec.choose_spec
  have hrep_eq : cellRep a h M c = stepTraj a u s := by
    simp only [cellRep, hex, ↓reduceDIte]
    rfl
  have hy_mem : stepTraj a u s ∈ largeJumpNet a h M N_max K_v K_t := by
    rw [largeJumpNet]
    refine Finset.mem_biUnion.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le hcntN), ?_⟩
    exact Finset.mem_image.mpr ⟨c, Finset.mem_univ c, hrep_eq⟩
  refine ⟨stepTraj a u s, hy_mem, ?_⟩
  rw [hpath]
  rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
  · have heq : stepTraj a v t = stepTraj a u s := by
      ext x
      simp only [stepTraj_apply]
      congr 1
      have : IsEmpty (Fin n) := ⟨fun i ↦ by have hi := i.isLt; omega⟩
      simp
    rw [heq, dist_self]
    exact hεB
  · have hna_pos' : 0 < (n : ℝ) + |a| :=
      add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr hn_pos) (abs_nonneg a)
    have hh_le : h ≤ ε ^ B / (4 * ((n : ℝ) + |a|)) := by
      have hn_le : (n : ℝ) ≤ (N_max : ℝ) := Nat.cast_le.mpr hcntN
      have hden : 4 * ((n : ℝ) + |a|) ≤ 4 * ((N_max : ℝ) + |a| + 1) := by linarith
      exact div_le_div_of_nonneg_left hεB.le (mul_pos (by norm_num) hna_pos') hden
    have hv_diff : ∀ i, |v i - u i| ≤ h := fun i ↦ by
      have hv1 := (hc_mem.2.1 i).1
      have hv2 := (hc_mem.2.1 i).2
      have hu1 := (hu_spec.2.1 i).1
      have hu2 := (hu_spec.2.1 i).2
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have ht_diff : ∀ i, |(t i : ℝ) - (s i : ℝ)| ≤ h := fun i ↦ by
      have ht1 := (hc_mem.2.2 i).1
      have ht2 := (hc_mem.2.2 i).2
      have hs1 := (hu_spec.2.2 i).1
      have hs2 := (hu_spec.2.2 i).2
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    exact lemma_stepTraj_dist_le hεB hh0.le hna_pos' hh_le ht_strict ht_int
      hu_spec.1.1 hu_spec.1.2 hv_diff ht_diff

private lemma largeJumpNet_card_le {α d₁ d₂ a B M ε h : ℝ} (hα0 : 0 < α) (hsum : 0 < d₁ + d₂)
    (hB : 0 < B) (hM : 2 ≤ M) (hε0 : 0 < ε) (hε12 : ε ≤ 1 / 2)
    (hG1 : 1 ≤ tailIntensity α d₁ d₂ ε)
    {N_max K_v K_t : ℕ} (hN_le : (N_max : ℝ) ≤ 2 * tailIntensity α d₁ d₂ ε)
    (hh_def : h = ε ^ B / (4 * ((N_max : ℝ) + |a| + 1)))
    (hKv_def : K_v = ⌊2 * M / h⌋₊ + 1) (hKt_def : K_t = ⌊1 / h⌋₊ + 1) :
    ((largeJumpNet a h M N_max K_v K_t).card : ℝ) ≤
      Real.exp (largeJumpNetConst α d₁ d₂ a B M * ε ^ (-α) * |Real.log ε|) := by
  classical
  set G₁ := tailIntensity α d₁ d₂ 1
  set C₁ := 16 * M * (|a| + 3) * G₁ + 1
  set C₂ := C₁ ^ 2
  have hG₁ : 0 < G₁ := tailIntensity_pos hα0 hsum zero_lt_one
  have hC₁ : 1 ≤ C₁ := by
    dsimp only [C₁]; linarith [show 0 ≤ 16 * M * (|a| + 3) * G₁ by positivity]
  have hC₂ : 1 ≤ C₂ := by dsimp only [C₂]; nlinarith
  have hε1 : ε ≤ 1 := hε12.trans (by norm_num)
  have hεB_le : ε ^ B ≤ 1 := Real.rpow_le_one hε0.le hε1 hB.le
  have hεB_pos : 0 < ε ^ B := Real.rpow_pos_of_pos hε0 B
  have hdenom_ge4 : 4 ≤ 4 * ((N_max : ℝ) + |a| + 1) := by
    have : 0 ≤ (N_max : ℝ) + |a| := by positivity
    linarith
  have hh_pos : 0 < h := by rw [hh_def]; positivity
  have hh_le : h ≤ 1 / 4 := by
    rw [hh_def, div_le_iff₀ (by positivity)]
    nlinarith
  have h1h_ge4 : 4 ≤ 1 / h := (le_div_iff₀ hh_pos).mpr (by linarith)
  have hG_eq : tailIntensity α d₁ d₂ ε = G₁ * ε ^ (-α) :=
    tailIntensity_eq_one_mul α d₁ d₂ ε
  have hrpow_ge_one : ∀ {p : ℝ}, 0 ≤ p → 1 ≤ ε ^ (-p) := fun {p} hp ↦ by
    rw [Real.rpow_neg hε0.le, one_le_inv₀ (Real.rpow_pos_of_pos hε0 p)]
    exact Real.rpow_le_one hε0.le hε1 hp
  have hcard_nat : (largeJumpNet a h M N_max K_v K_t).card ≤
      (N_max + 1) * (K_v * K_t) ^ N_max := by
    rw [largeJumpNet]
    calc ((Finset.range (N_max + 1)).biUnion fun n ↦
            (Finset.univ : Finset ((Fin n → Fin K_v) × (Fin n → Fin K_t))).image
              (cellRep a h M)).card
        ≤ ∑ n ∈ Finset.range (N_max + 1),
            ((Finset.univ : Finset ((Fin n → Fin K_v) × (Fin n → Fin K_t))).image
              (cellRep a h M)).card := Finset.card_biUnion_le
      _ ≤ ∑ n ∈ Finset.range (N_max + 1),
            (Finset.univ : Finset ((Fin n → Fin K_v) × (Fin n → Fin K_t))).card :=
          Finset.sum_le_sum fun n _ ↦ Finset.card_image_le
      _ = ∑ n ∈ Finset.range (N_max + 1), (K_v * K_t) ^ n := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          simp [mul_pow]
      _ ≤ ∑ _ ∈ Finset.range (N_max + 1), (K_v * K_t) ^ N_max :=
          Finset.sum_le_sum fun n hn ↦ Nat.pow_le_pow_right
            (Nat.mul_pos (by omega) (by omega))
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
      _ = (N_max + 1) * (K_v * K_t) ^ N_max := by simp
  have hcard_real : ((largeJumpNet a h M N_max K_v K_t).card : ℝ) ≤
      ((N_max + 1 : ℕ) : ℝ) * ((K_v : ℝ) * (K_t : ℝ)) ^ N_max := by
    exact_mod_cast hcard_nat
  have hN_le' : (N_max : ℝ) ≤ 2 * (G₁ * ε ^ (-α)) := hG_eq ▸ hN_le
  have hN1_le : ((N_max + 1 : ℕ) : ℝ) ≤ 3 * G₁ * ε ^ (-α) := by
    push_cast
    linarith [show 1 ≤ G₁ * ε ^ (-α) from hG_eq ▸ hG1]
  have hNa_le : (N_max : ℝ) + |a| + 1 ≤ (|a| + 3) * (G₁ * ε ^ (-α)) := by
    have h1_le : 1 ≤ G₁ * ε ^ (-α) := hG_eq ▸ hG1
    nlinarith [abs_nonneg a]
  have hinv_h : 1 / h ≤ 4 * (|a| + 3) * G₁ * ε ^ (-(α + B)) := by
    have hεB_inv : 1 / ε ^ B = ε ^ (-B) := by rw [Real.rpow_neg hε0.le, one_div]
    have hrpow_add : ε ^ (-α) * ε ^ (-B) = ε ^ (-(α + B)) := by
      rw [← Real.rpow_add hε0]
      congr 1
      ring
    calc 1 / h = 4 * ((N_max : ℝ) + |a| + 1) * (1 / ε ^ B) := by
          rw [hh_def]
          field_simp [hεB_pos.ne']
      _ = 4 * ((N_max : ℝ) + |a| + 1) * ε ^ (-B) := by rw [hεB_inv]
      _ ≤ 4 * ((|a| + 3) * (G₁ * ε ^ (-α))) * ε ^ (-B) := by gcongr
      _ = 4 * (|a| + 3) * G₁ * (ε ^ (-α) * ε ^ (-B)) := by ring
      _ = 4 * (|a| + 3) * G₁ * ε ^ (-(α + B)) := by rw [hrpow_add]
  have hKv_le : (K_v : ℝ) ≤ C₁ * ε ^ (-(α + B)) := by
    have hfl : (⌊2 * M / h⌋₊ : ℝ) ≤ 2 * M / h :=
      Nat.floor_le (div_nonneg (by positivity) hh_pos.le)
    have h1_le : 1 ≤ 2 * M / h := by
      have : 2 * M / h = 2 * M * (1 / h) := by ring
      nlinarith
    have h16 : (K_v : ℝ) ≤ 16 * M * (|a| + 3) * G₁ * ε ^ (-(α + B)) := by
      calc (K_v : ℝ) = (⌊2 * M / h⌋₊ : ℝ) + 1 := by rw [hKv_def]; push_cast; rfl
        _ ≤ 2 * M / h + 1 := by linarith
        _ ≤ 2 * M / h + 2 * M / h := by linarith
        _ = 4 * M * (1 / h) := by ring
        _ ≤ 4 * M * (4 * (|a| + 3) * G₁ * ε ^ (-(α + B))) := by gcongr
        _ = 16 * M * (|a| + 3) * G₁ * ε ^ (-(α + B)) := by ring
    have hC1_diff : (16 * M * (|a| + 3) * G₁ : ℝ) ≤ C₁ := by dsimp only [C₁]; linarith
    exact h16.trans (mul_le_mul_of_nonneg_right hC1_diff (Real.rpow_pos_of_pos hε0 _).le)
  have hKt_le : (K_t : ℝ) ≤ C₁ * ε ^ (-(α + B)) := by
    have hfl : (⌊1 / h⌋₊ : ℝ) ≤ 1 / h := Nat.floor_le (div_nonneg zero_le_one hh_pos.le)
    have h8 : (K_t : ℝ) ≤ 8 * (|a| + 3) * G₁ * ε ^ (-(α + B)) := by
      calc (K_t : ℝ) = (⌊1 / h⌋₊ : ℝ) + 1 := by rw [hKt_def]; push_cast; rfl
        _ ≤ 1 / h + 1 := by linarith
        _ ≤ 1 / h + 1 / h := by linarith
        _ = 2 * (1 / h) := by ring
        _ ≤ 2 * (4 * (|a| + 3) * G₁ * ε ^ (-(α + B))) := by gcongr
        _ = 8 * (|a| + 3) * G₁ * ε ^ (-(α + B)) := by ring
    have h8_le : 8 * (|a| + 3) * G₁ ≤ C₁ := by
      dsimp only [C₁]
      nlinarith [show 0 ≤ (|a| + 3) * G₁ by positivity]
    exact h8.trans (mul_le_mul_of_nonneg_right h8_le (Real.rpow_pos_of_pos hε0 _).le)
  have hKvKt_le : (K_v : ℝ) * (K_t : ℝ) ≤ C₂ * ε ^ (-2 * (α + B)) := by
    have hrpow2 : ε ^ (-(α + B)) * ε ^ (-(α + B)) = ε ^ (-2 * (α + B)) := by
      rw [← Real.rpow_add hε0]
      congr 1
      ring
    calc (K_v : ℝ) * (K_t : ℝ)
        ≤ (C₁ * ε ^ (-(α + B))) * (C₁ * ε ^ (-(α + B))) := by gcongr
      _ = C₂ * (ε ^ (-(α + B)) * ε ^ (-(α + B))) := by dsimp only [C₂]; ring
      _ = C₂ * ε ^ (-2 * (α + B)) := by rw [hrpow2]
  have hbase_ge1 : 1 ≤ C₂ * ε ^ (-2 * (α + B)) := by
    have hr1 := hrpow_ge_one (p := 2 * (α + B)) (by positivity)
    rw [show -(2 * (α + B)) = -2 * (α + B) by ring] at hr1
    nlinarith
  have hpow_le : ((K_v : ℝ) * (K_t : ℝ)) ^ N_max ≤
      (C₂ * ε ^ (-2 * (α + B))) ^ (2 * G₁ * ε ^ (-α)) := by
    have h1 : (1 : ℝ) ≤ (K_v : ℝ) * (K_t : ℝ) := by
      have hk1 : (1 : ℝ) ≤ K_v := by rw [hKv_def]; exact_mod_cast Nat.succ_pos _
      have hk2 : (1 : ℝ) ≤ K_t := by rw [hKt_def]; exact_mod_cast Nat.succ_pos _
      nlinarith
    calc ((K_v : ℝ) * (K_t : ℝ)) ^ N_max
        = ((K_v : ℝ) * (K_t : ℝ)) ^ (N_max : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (C₂ * ε ^ (-2 * (α + B))) ^ (N_max : ℝ) :=
          Real.rpow_le_rpow (by positivity) hKvKt_le (Nat.cast_nonneg _)
      _ ≤ (C₂ * ε ^ (-2 * (α + B))) ^ (2 * G₁ * ε ^ (-α)) :=
          Real.rpow_le_rpow_of_exponent_le hbase_ge1 (by linarith)
  set R : ℝ := (3 * G₁ * ε ^ (-α)) * (C₂ * ε ^ (-2 * (α + B))) ^ (2 * G₁ * ε ^ (-α))
  have hR_pos : 0 < R := by positivity
  have hcard_R : ((largeJumpNet a h M N_max K_v K_t).card : ℝ) ≤ R := by
    calc ((largeJumpNet a h M N_max K_v K_t).card : ℝ)
        ≤ ((N_max + 1 : ℕ) : ℝ) * ((K_v : ℝ) * (K_t : ℝ)) ^ N_max := hcard_real
      _ ≤ (3 * G₁ * ε ^ (-α)) * (C₂ * ε ^ (-2 * (α + B))) ^ (2 * G₁ * ε ^ (-α)) := by
          gcongr
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_neg : Real.log ε ≤ -Real.log 2 := by
    have h := Real.log_le_log hε0 hε12
    simpa [Real.log_inv] using h
  have hlog_abs : |Real.log ε| = -Real.log ε := abs_of_neg (by linarith)
  have hlog2_le : Real.log 2 ≤ |Real.log ε| := by linarith
  have hε_neg_α : 1 ≤ ε ^ (-α) := hrpow_ge_one hα0.le
  have hlogR_eq : Real.log R =
      Real.log (3 * G₁) + α * |Real.log ε| + 2 * G₁ * Real.log C₂ * ε ^ (-α) +
        4 * G₁ * (α + B) * ε ^ (-α) * |Real.log ε| := by
    have h1 : 3 * G₁ ≠ 0 := by positivity
    have h2 : ε ^ (-α) ≠ 0 := (Real.rpow_pos_of_pos hε0 _).ne'
    have h3 : (C₂ * ε ^ (-2 * (α + B))) ^ (2 * G₁ * ε ^ (-α)) ≠ 0 := by positivity
    have h4 : C₂ ≠ 0 := by positivity
    have h5 : ε ^ (-2 * (α + B)) ≠ 0 := (Real.rpow_pos_of_pos hε0 _).ne'
    dsimp only [R]
    rw [Real.log_mul (mul_ne_zero h1 h2) h3, Real.log_mul h1 h2, Real.log_rpow hε0,
      Real.log_rpow (by positivity), Real.log_mul h4 h5, Real.log_rpow hε0,
      show Real.log ε = -|Real.log ε| by linarith, abs_neg (|Real.log ε|),
      abs_of_nonneg (abs_nonneg (Real.log ε))]
    ring
  have hlogR_le : Real.log R ≤ largeJumpNetConst α d₁ d₂ a B M * ε ^ (-α) * |Real.log ε| := by
    have hmul_scale : Real.log 2 ≤ ε ^ (-α) * |Real.log ε| := by
      calc Real.log 2 = 1 * Real.log 2 := (one_mul _).symm
        _ ≤ ε ^ (-α) * |Real.log ε| :=
            mul_le_mul hε_neg_α hlog2_le hlog2_pos.le (by positivity)
    have h_scale : 1 ≤ ε ^ (-α) * |Real.log ε| / Real.log 2 :=
      (one_le_div hlog2_pos).mpr hmul_scale
    have h_scale_α : ε ^ (-α) ≤ ε ^ (-α) * |Real.log ε| / Real.log 2 :=
      (le_div_iff₀ hlog2_pos).mpr
        (mul_le_mul_of_nonneg_left hlog2_le (Real.rpow_pos_of_pos hε0 _).le)
    have ht1 : Real.log (3 * G₁) ≤
        |Real.log (3 * G₁)| / Real.log 2 * (ε ^ (-α) * |Real.log ε|) := by
      calc Real.log (3 * G₁) ≤ |Real.log (3 * G₁)| := le_abs_self _
        _ ≤ |Real.log (3 * G₁)| * (ε ^ (-α) * |Real.log ε| / Real.log 2) :=
            le_mul_of_one_le_right (abs_nonneg _) h_scale
        _ = |Real.log (3 * G₁)| / Real.log 2 * (ε ^ (-α) * |Real.log ε|) := by ring
    have ht2 : α * |Real.log ε| ≤ α * (ε ^ (-α) * |Real.log ε|) :=
      mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (abs_nonneg _) hε_neg_α) hα0.le
    have ht3 : 2 * G₁ * Real.log C₂ * ε ^ (-α) ≤
        2 * G₁ * Real.log C₂ / Real.log 2 * (ε ^ (-α) * |Real.log ε|) := by
      have hlogC2 : 0 ≤ Real.log C₂ := Real.log_nonneg hC₂
      calc 2 * G₁ * Real.log C₂ * ε ^ (-α)
          ≤ 2 * G₁ * Real.log C₂ * (ε ^ (-α) * |Real.log ε| / Real.log 2) :=
            mul_le_mul_of_nonneg_left h_scale_α (by positivity)
        _ = 2 * G₁ * Real.log C₂ / Real.log 2 * (ε ^ (-α) * |Real.log ε|) := by ring
    have hnonneg : 0 ≤ ε ^ (-α) * |Real.log ε| :=
      mul_nonneg (Real.rpow_pos_of_pos hε0 _).le (abs_nonneg _)
    calc Real.log R
        = Real.log (3 * G₁) + α * |Real.log ε| + 2 * G₁ * Real.log C₂ * ε ^ (-α) +
            4 * G₁ * (α + B) * ε ^ (-α) * |Real.log ε| := hlogR_eq
      _ ≤ |Real.log (3 * G₁)| / Real.log 2 * (ε ^ (-α) * |Real.log ε|) +
            α * (ε ^ (-α) * |Real.log ε|) +
            2 * G₁ * Real.log C₂ / Real.log 2 * (ε ^ (-α) * |Real.log ε|) +
            4 * G₁ * (α + B) * ε ^ (-α) * |Real.log ε| +
            1 * (ε ^ (-α) * |Real.log ε|) := by
          linarith [ht1, ht2, ht3, hnonneg]
      _ = largeJumpNetConst α d₁ d₂ a B M * ε ^ (-α) * |Real.log ε| := by
          dsimp only [largeJumpNetConst, G₁, C₁, C₂]
          ring
  exact hcard_R.trans ((Real.log_le_iff_le_exp hR_pos).mp hlogR_le)

/-- Lemma 3.2: for any `B > 0` and `δ > 0`, there exist
`K₁ > 0` and `ε₀ > 0` such that for all `0 < ε ≤ ε₀`, a finite net `Y_large : Finset SkorokhodD01`
of cardinality at most `exp (K₁ * ε ^ (-α) * |log ε|)` covers `largeJumpD01 a ε` within $J_1$-radius
`ε ^ B` with failure probability strictly less than `δ`. -/
theorem lemma_largeJump_net {α d₁ d₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (a : ℝ) {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ) :
    ∃ K₁ > 0, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∃ Y_large : Finset SkorokhodD01,
        Y_large.Nonempty ∧
        (Y_large.card : ℝ) ≤ Real.exp (K₁ * ε ^ (-α) * |Real.log ε|) ∧
        (fvStableLaw α d₁ d₂).real
          {ω : Measure (ℝ × ℝ) | ∀ y ∈ Y_large, ε ^ B < dist (largeJumpD01 a ε ω) y} < δ := by
  rcases eq_or_lt_of_le (add_nonneg hd₁ hd₂) with hsum0 | hsum
  · refine ⟨1, zero_lt_one, 1 / 2, by norm_num, fun ε hε _ ↦ ?_⟩
    refine ⟨{stepTraj a Fin.elim0 Fin.elim0}, Finset.singleton_nonempty _, ?_, ?_⟩
    · simp only [Finset.card_singleton, Nat.cast_one]
      exact Real.one_le_exp (by positivity)
    · have hlaw := hasLaw_jumpCountGt_largeJumpD01 hα0 hα1 hd₁ hd₂ a hε le_rfl
      have hG0 : tailIntensity α d₁ d₂ ε = 0 := by
        rw [tailIntensity_def, ← hsum0, zero_div, zero_mul]
      rw [hG0, Real.toNNReal_zero, TauCeti.Probability.poissonMeasure_zero] at hlaw
      have hae_cnt : ∀ᵐ ω ∂fvStableLaw α d₁ d₂, (largeJumpD01 a ε ω).jumpCountGt ε = 0 := by
        have hm : Measurable (fun ω : Measure (ℝ × ℝ) ↦ (largeJumpD01 a ε ω).jumpCountGt ε) :=
          (SkorokhodD01.measurable_jumpCountGt hε).comp (measurable_largeJumpD01 a ε)
        exact (ae_map_iff hm.aemeasurable (measurableSet_singleton 0)).mp
          (by rw [hlaw.map_eq]; simp)
      have hfv := isFiniteVariationLevyMeasure_twoSidedStableLevyMeasure hα0 hα1 hd₁ hd₂
      have hae_path : ∀ᵐ ω ∂fvStableLaw α d₁ d₂,
          largeJumpD01 a ε ω = stepTraj a Fin.elim0 Fin.elim0 := by
        filter_upwards [ae_fvPrmGood hfv, ae_fvPrmTimeSimple hfv.1, hae_cnt] with ω hω hs hcnt
        have hfin_empty : (largeJumpD01 a ε ω).jumpFinsetGt ε = ∅ :=
          Finset.card_eq_zero.mp hcnt
        have hS : MeasurableSet {u : ℝ | ε < |u|} :=
          measurableSet_lt measurable_const continuous_abs.measurable
        ext t
        rw [largeJumpD01_def, fvPrmD01_eq_sum_jump a hS hε Subset.rfl hω hs t,
          ← largeJumpD01_def, hfin_empty, Finset.sum_empty, stepTraj_apply]
        simp
      have hnull : (fvStableLaw α d₁ d₂)
          {ω : Measure (ℝ × ℝ) |
            ∀ y ∈ ({stepTraj a Fin.elim0 Fin.elim0} : Finset SkorokhodD01),
              ε ^ B < dist (largeJumpD01 a ε ω) y} = 0 := by
        refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae_path)
        dsimp only [mem_ofPred_eq] at hω
        simp only [Finset.mem_singleton, forall_eq] at hω
        intro heq
        rw [heq, dist_self] at hω
        exact not_lt_of_ge (Real.rpow_pos_of_pos hε B).le hω
      rw [measureReal_def, hnull, ENNReal.toReal_zero]
      exact hδ
  · obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
      ((tendsto_tailIntensity_atTop (d₁ := d₁) (d₂ := d₂) hα0).eventually
        (gt_mem_nhds (by linarith : (0 : ℝ) < δ / 3)))
    let M : ℝ := max 2 M₀
    have hM2 : 2 ≤ M := le_max_left 2 M₀
    have hM_pos : 0 < M := by linarith
    have hGM : tailIntensity α d₁ d₂ M < δ / 3 := hM₀ M (le_max_right 2 M₀)
    obtain ⟨η, hη, hη_bd⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
      ((tendsto_tailIntensity_nhdsGT_zero hα0 hsum).eventually
        (eventually_ge_atTop (max 1 (4 / δ))))
    let G₁ := tailIntensity α d₁ d₂ 1
    let C₁ := 16 * M * (|a| + 3) * G₁ + 1
    let C₂ := C₁ ^ 2
    have hK₁ : 0 < largeJumpNetConst α d₁ d₂ a B M := by
      have hG₁ : 0 < G₁ := tailIntensity_pos hα0 hsum zero_lt_one
      have hC₁ : 1 ≤ C₁ := by
        dsimp only [C₁]; linarith [show 0 ≤ 16 * M * (|a| + 3) * G₁ by positivity]
      have hC₂ : 1 ≤ C₂ := by dsimp only [C₂]; nlinarith
      have hlogC2 : 0 ≤ Real.log C₂ := Real.log_nonneg hC₂
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      dsimp only [largeJumpNetConst]
      positivity
    refine ⟨largeJumpNetConst α d₁ d₂ a B M, hK₁, min (1 / 2) η, lt_min (by norm_num) hη,
      fun ε hε hε₀ ↦ ?_⟩
    have hε12 : ε ≤ 1 / 2 := hε₀.trans (min_le_left _ _)
    have hεη : ε ≤ η := hε₀.trans (min_le_right _ _)
    have hεM : ε ≤ M := hε12.trans (by linarith)
    have hG_bd : max 1 (4 / δ) ≤ tailIntensity α d₁ d₂ ε := hη_bd ⟨hε, hεη⟩
    have hG1 : 1 ≤ tailIntensity α d₁ d₂ ε := (le_max_left 1 (4 / δ)).trans hG_bd
    have hG_delta : 4 / δ ≤ tailIntensity α d₁ d₂ ε := (le_max_right 1 (4 / δ)).trans hG_bd
    let N_max := ⌊2 * tailIntensity α d₁ d₂ ε⌋₊
    let h := ε ^ B / (4 * ((N_max : ℝ) + |a| + 1))
    let K_v := ⌊2 * M / h⌋₊ + 1
    let K_t := ⌊1 / h⌋₊ + 1
    have hN_le : (N_max : ℝ) ≤ 2 * tailIntensity α d₁ d₂ ε :=
      Nat.floor_le (by linarith)
    refine ⟨largeJumpNet a h M N_max K_v K_t, ?_,
      largeJumpNet_card_le hα0 hsum hB hM2 hε hε12 hG1 hN_le rfl rfl rfl, ?_⟩
    · classical
      refine ⟨cellRep a h M ((Fin.elim0 : Fin 0 → Fin K_v), (Fin.elim0 : Fin 0 → Fin K_t)), ?_⟩
      rw [largeJumpNet]
      exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _),
        Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    let E_good : Set (Measure (ℝ × ℝ)) := {ω | fvPrmGood ω}
    let E_simp : Set (Measure (ℝ × ℝ)) := {ω | fvPrmTimeSimple ω}
    let E_one : Set (Measure (ℝ × ℝ)) := {ω | ω (({1} : Set ℝ) ×ˢ Set.univ) = 0}
    let E_M : Set (Measure (ℝ × ℝ)) := {ω | 0 < (largeJumpD01 a ε ω).jumpCountGt M}
    let E_N : Set (Measure (ℝ × ℝ)) :=
      {ω | 2 * tailIntensity α d₁ d₂ ε < ((largeJumpD01 a ε ω).jumpCountGt ε : ℝ)}
    let E_uncov : Set (Measure (ℝ × ℝ)) :=
      {ω | ∀ y ∈ largeJumpNet a h M N_max K_v K_t, ε ^ B < dist (largeJumpD01 a ε ω) y}
    have hsub : E_uncov ⊆ E_goodᶜ ∪ E_simpᶜ ∪ E_oneᶜ ∪ E_M ∪ E_N := by
      intro ω hω
      by_contra hnot
      simp only [E_good, E_simp, E_one, E_M, E_N, mem_union, mem_compl_iff, mem_ofPred_eq,
        not_or, not_not, not_lt] at hnot
      rcases hnot with ⟨⟨⟨⟨hg, hs⟩, h1⟩, hcntM0⟩, hcntN_le⟩
      have hcntM : (largeJumpD01 a ε ω).jumpCountGt M = 0 := Nat.eq_zero_of_le_zero hcntM0
      have hcntN : (largeJumpD01 a ε ω).jumpCountGt ε ≤ N_max := Nat.le_floor hcntN_le
      obtain ⟨y, hy_mem, hy_dist⟩ :=
        largeJumpNet_cover hε hM_pos N_max hg hs h1 hcntM hcntN
      exact not_lt_of_ge hy_dist.le (hω y hy_mem)
    have hfv := isFiniteVariationLevyMeasure_twoSidedStableLevyMeasure hα0 hα1 hd₁ hd₂
    have hP_good : (fvStableLaw α d₁ d₂).real E_goodᶜ = 0 := by
      have h0 : fvStableLaw α d₁ d₂ E_goodᶜ = 0 := ae_iff.mp (ae_fvPrmGood hfv)
      simp [measureReal_def, h0]
    have hP_simp : (fvStableLaw α d₁ d₂).real E_simpᶜ = 0 := by
      have h0 : fvStableLaw α d₁ d₂ E_simpᶜ = 0 := ae_iff.mp (ae_fvPrmTimeSimple hfv.1)
      simp [measureReal_def, h0]
    have hP_one : (fvStableLaw α d₁ d₂).real E_oneᶜ = 0 := by
      have h0 : fvStableLaw α d₁ d₂ E_oneᶜ = 0 := ae_iff.mp (ae_measure_time_one_eq_zero α d₁ d₂)
      simp [measureReal_def, h0]
    have hP_M : (fvStableLaw α d₁ d₂).real E_M < δ / 3 :=
      (prob_jumpCountGt_pos_le hα0 hα1 hd₁ hd₂ a hε hεM).trans_lt hGM
    have hP_N : (fvStableLaw α d₁ d₂).real E_N < δ / 3 := by
      have h1 : 1 / tailIntensity α d₁ d₂ ε ≤ δ / 4 := by
        rw [div_le_iff₀ (by linarith)]
        have := (div_le_iff₀ hδ).mp hG_delta
        linarith
      exact (prob_jumpCountGt_gt_two_mul_le hα0 hα1 hd₁ hd₂ hsum a hε).trans_lt (by linarith)
    calc (fvStableLaw α d₁ d₂).real E_uncov
        ≤ (fvStableLaw α d₁ d₂).real (E_goodᶜ ∪ E_simpᶜ ∪ E_oneᶜ ∪ E_M ∪ E_N) :=
          measureReal_mono hsub
      _ ≤ (fvStableLaw α d₁ d₂).real (E_goodᶜ ∪ E_simpᶜ ∪ E_oneᶜ ∪ E_M) +
            (fvStableLaw α d₁ d₂).real E_N := measureReal_union_le _ _
      _ ≤ ((fvStableLaw α d₁ d₂).real (E_goodᶜ ∪ E_simpᶜ ∪ E_oneᶜ) +
            (fvStableLaw α d₁ d₂).real E_M) + (fvStableLaw α d₁ d₂).real E_N :=
          add_le_add (measureReal_union_le _ _) le_rfl
      _ ≤ (((fvStableLaw α d₁ d₂).real (E_goodᶜ ∪ E_simpᶜ) +
            (fvStableLaw α d₁ d₂).real E_oneᶜ) + (fvStableLaw α d₁ d₂).real E_M) +
            (fvStableLaw α d₁ d₂).real E_N :=
          add_le_add (add_le_add (measureReal_union_le _ _) le_rfl) le_rfl
      _ ≤ ((((fvStableLaw α d₁ d₂).real E_goodᶜ + (fvStableLaw α d₁ d₂).real E_simpᶜ) +
            (fvStableLaw α d₁ d₂).real E_oneᶜ) + (fvStableLaw α d₁ d₂).real E_M) +
            (fvStableLaw α d₁ d₂).real E_N :=
          add_le_add (add_le_add (add_le_add (measureReal_union_le _ _) le_rfl) le_rfl) le_rfl
      _ < δ := by linarith

end Lemma32

end Papers.arxiv_2605_28204
