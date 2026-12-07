module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandros Kouridakis, Anay Mehrotra, Alkis
   Kalavasis, Constantine Caramanis, "Linear Regression with Unknown Truncation Beyond Gaussian
   Features", arXiv:2602.12534 (v1), https://arxiv.org/abs/2602.12534. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12534.MainSchedule

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# End-to-End Main Theorems (`thm:main` and `infthm:main`)

Formalization of the main parameter estimation theorem (`thm:main`, `main.tex` L366--385) and its
informal polynomial-regime specialization (`infthm:main`, `main.tex` L125--132) for *Linear
Regression with Unknown Truncation Beyond Gaussian Features* (`arXiv:2602.12534v2`), proved under
standard Lean axioms by composing Phase I positive-only clipped set learning
(`TruncationSetLearning` and `EndpointExtraction`), the shared Phase II boosted-PSGD driver
(`PhaseTwoPSGD`), and the explicit complexity schedules (`MainAlgorithm` and `MainSchedule`):

1. `main_parameter_estimation` (`thm:main`): for `N = mainSampleSize d k α β R σ ρ ζ δ`, with
   probability at least `1 - δ`, `algMain` estimates `wStar` within `ζ` in Euclidean norm while
   incurring total arithmetic and DGT19 rejection-sampling work `algMainWork ≤ 10^15 * N^7`, where
   `N ≤ poly(d, R, k, 1/ζ, log(1/δ))^poly(σ, β, 1/ρ, 1/α)`.
2. `informal_main_theorem` (`infthm:main`): specialization at `δ = 1 / 100` (`0.99` success
   probability) and `R = c * (d + 1)^p` (`0 ≤ c`) with fixed `(α, β, σ, ρ)`, showing explicit
   dimension/interval/accuracy-independent constants `C_samp ≥ 0` and `e_samp : ℕ` such that
   `N ≤ C_samp * ((d + 1) * (k + 1) * (1 / ζ + 1))^e_samp`.

## Main declarations

- `Papers.«arxiv-2602.12534».main_parameter_estimation`
- `Papers.«arxiv-2602.12534».informal_main_theorem`

## Source correspondence

- `thm:main` (`main.tex` L366--385): `main_parameter_estimation`.
- `infthm:main` (`main.tex` L125--132): `informal_main_theorem`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real Filter TauCeti.Probability
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2602_12534

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

section MainTheorems

private lemma main_idx_ols_lt (n_ols n_set K T : ℕ) (i : Fin n_ols) :
    i.1 < n_ols + 2 * n_set + 2 * K * T := by omega

private lemma main_idx_ypos_lt (n_ols n_set K T : ℕ) (i : Fin n_set) :
    n_ols + i.1 < n_ols + 2 * n_set + 2 * K * T := by omega

private lemma main_idx_xunl_lt (n_ols n_set K T : ℕ) (i : Fin n_set) :
    n_ols + n_set + i.1 < n_ols + 2 * n_set + 2 * K * T := by omega

private lemma main_pair_lt (K T : ℕ) (k_run : Fin K) (t : Fin T) :
    k_run.1 * T + t.1 < K * T := by
  calc k_run.1 * T + t.1 < k_run.1 * T + T := Nat.add_lt_add_left t.2 _
    _ = (k_run.1 + 1) * T := by ring
    _ ≤ K * T := Nat.mul_le_mul_right T k_run.2

private lemma main_idx_p2a_lt (n_ols n_set K T : ℕ) (k_run : Fin K) (t : Fin T) :
    n_ols + 2 * n_set + 2 * (k_run.1 * T + t.1) < n_ols + 2 * n_set + 2 * K * T := by
  have := main_pair_lt K T k_run t
  rw [Nat.mul_assoc]; omega

private lemma main_idx_p2b_lt (n_ols n_set K T : ℕ) (k_run : Fin K) (t : Fin T) :
    n_ols + 2 * n_set + 2 * (k_run.1 * T + t.1) + 1 < n_ols + 2 * n_set + 2 * K * T := by
  have := main_pair_lt K T k_run t
  rw [Nat.mul_assoc]; omega

private def mainFOls {N : ℕ} (n_ols n_set K T : ℕ)
    (hN : N = n_ols + 2 * n_set + 2 * K * T) : Fin n_ols → Fin N :=
  fun i ↦ ⟨i.1, hN ▸ main_idx_ols_lt n_ols n_set K T i⟩

private def mainFYpos {N : ℕ} (n_ols n_set K T : ℕ)
    (hN : N = n_ols + 2 * n_set + 2 * K * T) : Fin n_set → Fin N :=
  fun i ↦ ⟨n_ols + i.1, hN ▸ main_idx_ypos_lt n_ols n_set K T i⟩

private def mainFXunl {N : ℕ} (n_ols n_set K T : ℕ)
    (hN : N = n_ols + 2 * n_set + 2 * K * T) : Fin n_set → Fin N :=
  fun i ↦ ⟨n_ols + n_set + i.1, hN ▸ main_idx_xunl_lt n_ols n_set K T i⟩

private def mainFP2a {N : ℕ} (n_ols n_set K T : ℕ)
    (hN : N = n_ols + 2 * n_set + 2 * K * T) : Fin K × Fin T → Fin N :=
  fun p ↦ ⟨n_ols + 2 * n_set + 2 * (p.1.1 * T + p.2.1),
    hN ▸ main_idx_p2a_lt n_ols n_set K T p.1 p.2⟩

private def mainFP2b {N : ℕ} (n_ols n_set K T : ℕ)
    (hN : N = n_ols + 2 * n_set + 2 * K * T) : Fin K × Fin T → Fin N :=
  fun p ↦ ⟨n_ols + 2 * n_set + 2 * (p.1.1 * T + p.2.1) + 1,
    hN ▸ main_idx_p2b_lt n_ols n_set K T p.1 p.2⟩

private lemma mainFOls_inj {N : ℕ} (n_ols n_set K T : ℕ)
    (hN : N = n_ols + 2 * n_set + 2 * K * T) :
    Function.Injective (mainFOls n_ols n_set K T hN) := fun _ _ h ↦
  Fin.ext (by simpa [mainFOls] using congrArg Fin.val h)

private lemma mainFYpos_inj {N : ℕ} (n_ols n_set K T : ℕ)
    (hN : N = n_ols + 2 * n_set + 2 * K * T) :
    Function.Injective (mainFYpos n_ols n_set K T hN) := fun _ _ h ↦
  Fin.ext (by have := congrArg Fin.val h; dsimp [mainFYpos] at this; omega)

private lemma mainFXunl_inj {N : ℕ} (n_ols n_set K T : ℕ)
    (hN : N = n_ols + 2 * n_set + 2 * K * T) :
    Function.Injective (mainFXunl n_ols n_set K T hN) := fun _ _ h ↦
  Fin.ext (by have := congrArg Fin.val h; dsimp [mainFXunl] at this; omega)

private lemma mainFP2_pair_inj {K T : ℕ} {p q : Fin K × Fin T}
    (h : p.1.1 * T + p.2.1 = q.1.1 * T + q.2.1) : p = q := by
  have h' : T * p.1.1 + p.2.1 = T * q.1.1 + q.2.1 := by
    rw [Nat.mul_comm T p.1.1, Nat.mul_comm T q.1.1]; exact h
  have h1 : (T * p.1.1 + p.2.1) / T = (T * q.1.1 + q.2.1) / T := congrArg (· / T) h'
  have h2 : (T * p.1.1 + p.2.1) % T = (T * q.1.1 + q.2.1) % T := congrArg (· % T) h'
  have hT : 0 < T := (Nat.zero_le _).trans_lt p.2.2
  rw [Nat.mul_add_div hT, Nat.div_eq_of_lt p.2.2, Nat.add_zero,
    Nat.mul_add_div hT, Nat.div_eq_of_lt q.2.2, Nat.add_zero] at h1
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2, Nat.mul_add_mod, Nat.mod_eq_of_lt q.2.2] at h2
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

private lemma mainFP2a_inj {N : ℕ} (n_ols n_set K T : ℕ)
    (hN : N = n_ols + 2 * n_set + 2 * K * T) :
    Function.Injective (mainFP2a n_ols n_set K T hN) := fun _ _ h ↦
  mainFP2_pair_inj (by have := congrArg Fin.val h; dsimp [mainFP2a] at this; omega)

private lemma mainFP2b_inj {N : ℕ} (n_ols n_set K T : ℕ)
    (hN : N = n_ols + 2 * n_set + 2 * K * T) :
    Function.Injective (mainFP2b n_ols n_set K T hN) := fun _ _ h ↦
  mainFP2_pair_inj (by have := congrArg Fin.val h; dsimp [mainFP2b] at this; omega)

private lemma mainFP2a_ne_mainFP2b {N : ℕ} (n_ols n_set K T : ℕ)
    (hN : N = n_ols + 2 * n_set + 2 * K * T) (p q : Fin K × Fin T) :
    mainFP2a n_ols n_set K T hN p ≠ mainFP2b n_ols n_set K T hN q := fun h ↦ by
  have := congrArg Fin.val h; dsimp [mainFP2a, mainFP2b] at this; omega

private lemma main_ols_pi_measurable (d n_ols : ℕ) :
    Measurable (fun v : Fin n_ols → Euc d × ℝ ↦
      olsEstimator (fun i ↦ (v i).1) (fun i ↦ (v i).2)) := by
  have hm : Measurable (fun v : Fin n_ols → Euc d × ℝ ↦
      (fun i ↦ (v i).1, fun i ↦ (v i).2)) :=
    (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
      (measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i))
  have h := (measurable_olsEstimator d n_ols).comp hm
  dsimp only [Function.comp_def] at h
  exact h

private lemma main_phase1_bundle {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d k N n_ols n_set K T : ℕ}
    (hN : N = n_ols + 2 * n_set + 2 * K * T)
    {D : Measure (Euc d)} [IsProbabilityMeasure D] {wStar : Euc d} {SStar : Set ℝ}
    {α β R σ ρ ζ δ : ℝ} (hk : 1 ≤ k) (hS_int : IsUnionOfIntervals k SStar)
    (hmass : HasSurvivalMass D wStar SStar α) (hsg : IsSubGaussianFeature D σ)
    (hcons : HasIdentifiableObsSecondMoment D wStar SStar ρ)
    (hβ : ‖∫ x, x ∂D‖ ≤ β) (hR : ‖wStar‖ ≤ R)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hε0 : 0 < mainSetError d α β R σ ρ ζ) (hε_half : mainSetError d α β R σ ρ ζ < 1 / 2)
    (hn_ols_eq : n_ols = mainWarmStartSampleSize d α β R σ ρ δ)
    (hn_set_eq : n_set = mainSetSampleSize d k α β R σ ρ ζ δ)
    {xy : Fin N → Ω → Euc d × ℝ} (hxy_m : ∀ i, Measurable (xy i))
    (hxy_indep : iIndepFun xy P)
    (hxy_law : ∀ i, HasLaw (xy i) (truncatedModelMeasure D wStar SStar) P)
    {ξ : Fin n_set → Ω → ℝ} (hξ_m : ∀ i, Measurable (ξ i)) (hξ_indep : iIndepFun ξ P)
    (hξ_law : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P)
    (h_indep_xy_ξ : IndepFun (fun ω i ↦ xy i ω) (fun ω i ↦ ξ i ω) P) :
    let f_ols := mainFOls n_ols n_set K T hN
    let f_ypos := mainFYpos n_ols n_set K T hN
    let f_xunl := mainFXunl n_ols n_set K T hN
    let wHat : Ω → Euc d := fun ω ↦
      olsEstimator (fun i ↦ (xy (f_ols i) ω).1) (fun i ↦ (xy (f_ols i) ω).2)
    let ε := mainSetError d α β R σ ρ ζ
    let R_S := mainClipRadius α β R σ ε
    let r := mainSetNumRemoved d k α β R σ ρ ζ
    let S : Ω → Set ℝ := fun ω ↦
      clippedTruncationSetEstimator r (wHat ω) (fun i ↦ (xy (f_ypos i) ω).2)
        (fun i ↦ (xy (f_xunl i) ω).1) (fun i ↦ ξ i ω) R_S
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - (2 * δ / 3) ≤ P.real E ∧
      ∀ ω ∈ E,
        wStar ∈ projectionBall (wHat ω) (2 * (σ + β)) (min ρ 1) α ∧
        responseMarginalMass D wStar wStar SStar (symmDiff SStar (S ω)) ≤ ε ∧
        IsUnionOfClosedIntervals (r + 1) (S ω) ∧
        S ω ⊆ Set.Icc (-R_S) R_S := by
  intro f_ols f_ypos f_xunl wHat ε R_S r S
  have hα0 := hmass.1; have hα1 := hmass.2.1; have hρ0 := hcons.1; have hσ1 := hsg.1
  have hβ0 : 0 ≤ β := (norm_nonneg _).trans hβ
  have hmom := hsg.hasFeatureMomentBounds hβ
  have hρ'0 : 0 < min ρ 1 := lt_min hρ0 zero_lt_one
  have hcons' := hcons.mono hρ'0 (min_le_left ρ 1)
  have hn_ols_pos : 1 ≤ n_ols := by
    rw [hn_ols_eq, mainWarmStartSampleSize_def]; exact olsWarmStartSampleSize_pos _ _ _ _ _ _ _ _
  let x_ols : Fin n_ols → Ω → Euc d := fun i ω ↦ (xy (f_ols i) ω).1
  let y_ols : Fin n_ols → Ω → ℝ := fun i ω ↦ (xy (f_ols i) ω).2
  let y_pos : Fin n_set → Ω → ℝ := fun i ω ↦ (xy (f_ypos i) ω).2
  let x_unl : Fin n_set → Ω → Euc d := fun i ω ↦ (xy (f_xunl i) ω).1
  have hols_indep : iIndepFun (fun i ω ↦ (x_ols i ω, y_ols i ω)) P :=
    hxy_indep.precomp (mainFOls_inj n_ols n_set K T hN)
  have hols_law : ∀ i, HasLaw (fun ω ↦ (x_ols i ω, y_ols i ω))
      (truncatedModelMeasure D wStar SStar) P := fun i ↦ hxy_law (f_ols i)
  have hy_indep : iIndepFun y_pos P := by
    have h1 := hxy_indep.precomp (mainFYpos_inj n_ols n_set K T hN)
    exact h1.comp (fun _ ↦ Prod.snd) fun _ ↦ measurable_snd
  have hy_law : ∀ i, HasLaw (y_pos i) ((truncatedModelMeasure D wStar SStar).snd) P := fun i ↦
    ⟨(measurable_snd.comp (hxy_m (f_ypos i))).aemeasurable, by
      change Measure.map (Prod.snd ∘ xy (f_ypos i)) P = _
      rw [← Measure.map_map measurable_snd (hxy_m (f_ypos i)), (hxy_law (f_ypos i)).map_eq]; rfl⟩
  have hx_indep : iIndepFun x_unl P := by
    have h1 := hxy_indep.precomp (mainFXunl_inj n_ols n_set K T hN)
    exact h1.comp (fun _ ↦ Prod.fst) fun _ ↦ measurable_fst
  have hx_law : ∀ i, HasLaw (x_unl i) (obsFeatureMeasure D wStar SStar) P := fun i ↦
    (hasLaw_fst_truncatedModelMeasure D wStar SStar).comp (hxy_law (f_xunl i))
  let W_xyξ : Fin N ⊕ Fin n_set → Ω → (Euc d × ℝ) ⊕ ℝ :=
    Sum.elim (fun i ω ↦ Sum.inl (xy i ω)) (fun i ω ↦ Sum.inr (ξ i ω))
  have hW_indep : iIndepFun W_xyξ P := iIndepFun_sumElim hxy_indep hξ_indep h_indep_xy_ξ
  have hW_m : ∀ q, Measurable (W_xyξ q) := fun q ↦ by
    cases q with
    | inl i => exact measurable_inl.comp (hxy_m i)
    | inr i => exact measurable_inr.comp (hξ_m i)
  let extXY : (Euc d × ℝ) ⊕ ℝ → Euc d × ℝ := Sum.elim id (fun _ ↦ (0, 0))
  let extXi : (Euc d × ℝ) ⊕ ℝ → ℝ := Sum.elim (fun _ ↦ 0) id
  have hextXY_m : Measurable extXY := measurable_id.sumElim measurable_const
  have hextXi_m : Measurable extXi := measurable_const.sumElim measurable_id
  let S_ols : Set (Fin N ⊕ Fin n_set) := {q | ∃ i : Fin n_ols, q = .inl (f_ols i)}
  let S_ypos : Set (Fin N ⊕ Fin n_set) := {q | ∃ i : Fin n_set, q = .inl (f_ypos i)}
  let S_xunl : Set (Fin N ⊕ Fin n_set) := {q | ∃ i : Fin n_set, q = .inl (f_xunl i)}
  let S_xi : Set (Fin N ⊕ Fin n_set) := {q | ∃ i : Fin n_set, q = .inr i}
  have h_disj_ols_y : Disjoint S_ols S_ypos := Set.disjoint_left.mpr fun _ h1 h2 ↦ by
    rcases h1 with ⟨i, rfl⟩; rcases h2 with ⟨j, h⟩
    have := congrArg Fin.val (Sum.inl.inj h); dsimp [f_ols, mainFOls, f_ypos, mainFYpos] at this
    omega
  have h_disj_1_2 : Disjoint (S_ols ∪ S_ypos) (S_xunl ∪ S_xi) := Set.disjoint_left.mpr fun _ h1 h2 ↦
    by
      rcases h1 with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases h2 with ⟨j, h⟩ | ⟨j, h⟩
      · have := congrArg Fin.val (Sum.inl.inj h)
        dsimp [f_ols, mainFOls, f_xunl, mainFXunl] at this; omega
      · cases h
      · have := congrArg Fin.val (Sum.inl.inj h)
        dsimp [f_ypos, mainFYpos, f_xunl, mainFXunl] at this; omega
      · cases h
  have h_disj_x_xi : Disjoint S_xunl S_xi := Set.disjoint_left.mpr fun _ h1 h2 ↦ by
    rcases h1 with ⟨_, rfl⟩; rcases h2 with ⟨_, h⟩; cases h
  have h_indep_ols_y : IndepFun (fun ω ↦ (fun i ↦ x_ols i ω, fun i ↦ y_ols i ω))
      (fun ω i ↦ y_pos i ω) P := by
    have h := hW_indep.indepFun_set S_ols S_ypos h_disj_ols_y hW_m
    let g1 : (Π q : S_ols, (Euc d × ℝ) ⊕ ℝ) → (Fin n_ols → Euc d) × (Fin n_ols → ℝ) := fun v ↦
      (fun i ↦ (extXY (v ⟨.inl (f_ols i), i, rfl⟩)).1,
        fun i ↦ (extXY (v ⟨.inl (f_ols i), i, rfl⟩)).2)
    let g2 : (Π q : S_ypos, (Euc d × ℝ) ⊕ ℝ) → Fin n_set → ℝ := fun v i ↦
      (extXY (v ⟨.inl (f_ypos i), i, rfl⟩)).2
    have hg1 : Measurable g1 :=
      (measurable_pi_iff.mpr fun i ↦
        measurable_fst.comp (hextXY_m.comp (measurable_pi_apply _))).prodMk
        (measurable_pi_iff.mpr fun i ↦
          measurable_snd.comp (hextXY_m.comp (measurable_pi_apply _)))
    have hg2 : Measurable g2 := measurable_pi_iff.mpr fun i ↦
      measurable_snd.comp (hextXY_m.comp (measurable_pi_apply _))
    exact h.comp hg1 hg2
  have h_indep_ols_u : IndepFun (fun ω ↦ ((fun i ↦ x_ols i ω, fun i ↦ y_ols i ω),
      fun i ↦ y_pos i ω)) (fun ω ↦ (fun i ↦ x_unl i ω, fun i ↦ ξ i ω)) P := by
    have h := hW_indep.indepFun_set (S_ols ∪ S_ypos) (S_xunl ∪ S_xi) h_disj_1_2 hW_m
    let g1 : (Π q : (S_ols ∪ S_ypos : Set _), (Euc d × ℝ) ⊕ ℝ) →
        ((Fin n_ols → Euc d) × (Fin n_ols → ℝ)) × (Fin n_set → ℝ) := fun v ↦
      ((fun i ↦ (extXY (v ⟨.inl (f_ols i), Or.inl ⟨i, rfl⟩⟩)).1,
        fun i ↦ (extXY (v ⟨.inl (f_ols i), Or.inl ⟨i, rfl⟩⟩)).2),
        fun i ↦ (extXY (v ⟨.inl (f_ypos i), Or.inr ⟨i, rfl⟩⟩)).2)
    let g2 : (Π q : (S_xunl ∪ S_xi : Set _), (Euc d × ℝ) ⊕ ℝ) →
        (Fin n_set → Euc d) × (Fin n_set → ℝ) := fun v ↦
      (fun i ↦ (extXY (v ⟨.inl (f_xunl i), Or.inl ⟨i, rfl⟩⟩)).1,
        fun i ↦ extXi (v ⟨.inr i, Or.inr ⟨i, rfl⟩⟩))
    have hg1 : Measurable g1 :=
      ((measurable_pi_iff.mpr fun i ↦
        measurable_fst.comp (hextXY_m.comp (measurable_pi_apply _))).prodMk
        (measurable_pi_iff.mpr fun i ↦
          measurable_snd.comp (hextXY_m.comp (measurable_pi_apply _)))).prodMk
        (measurable_pi_iff.mpr fun i ↦
          measurable_snd.comp (hextXY_m.comp (measurable_pi_apply _)))
    have hg2 : Measurable g2 :=
      (measurable_pi_iff.mpr fun i ↦
        measurable_fst.comp (hextXY_m.comp (measurable_pi_apply _))).prodMk
        (measurable_pi_iff.mpr fun i ↦ hextXi_m.comp (measurable_pi_apply _))
    exact h.comp hg1 hg2
  have h_indep_x_ξ : IndepFun (fun ω i ↦ x_unl i ω) (fun ω i ↦ ξ i ω) P := by
    have h := hW_indep.indepFun_set S_xunl S_xi h_disj_x_xi hW_m
    let g1 : (Π _ : S_xunl, (Euc d × ℝ) ⊕ ℝ) → Fin n_set → Euc d := fun v i ↦
      (extXY (v ⟨.inl (f_xunl i), i, rfl⟩)).1
    let g2 : (Π _ : S_xi, (Euc d × ℝ) ⊕ ℝ) → Fin n_set → ℝ := fun v i ↦
      extXi (v ⟨.inr i, i, rfl⟩)
    have hg1 : Measurable g1 :=
      measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (hextXY_m.comp (measurable_pi_apply _))
    have hg2 : Measurable g2 := measurable_pi_iff.mpr fun i ↦ hextXi_m.comp (measurable_pi_apply _)
    exact h.comp hg1 hg2
  have hR_clip : setLearningClipRadius wStar (∫ x, x ∂D) σ α (2 * (σ + β)) ε ≤ R_S := by
    have hR0 : 0 ≤ R := (norm_nonneg _).trans hR
    have h1 := setLearningClipRadius_le_mul_sqrt_log_inv wStar (∫ x, x ∂D) (Λ := 2 * (σ + β))
      hsg.1 hmass.1 hmass.2.1 (by positivity) hε0 hε_half
    refine h1.trans ?_
    rw [show R_S = mainClipRadius α β R σ ε from rfl, mainClipRadius_def]
    gcongr
  have ⟨hvec, hmat⟩ := olsWarmStartSampleSize_ge_vec_mat (n := n_ols) (Λ := 2 * (σ + β))
    hα0 hα1 hρ0 hσ1 hβ hR (by positivity : 0 < (2 * δ / 3) / 2) (by linarith only [hδ1])
    (by rw [hn_ols_eq, mainWarmStartSampleSize_def, show (2 * δ / 3) / 2 = δ / 3 by ring])
  have hset_le : setLearningSampleSize k responseSmoothnessScale
      (responseSmoothnessExponent (6 * (2 * (σ + β)) / ((min ρ 1) ^ 2 * α)) σ α β)
      (ε / 2) ((2 * δ / 3) / 2) ≤ n_set := by
    rw [hn_set_eq, mainSetSampleSize_def, show (2 * δ / 3) / 2 = δ / 3 by ring]
  have hE := measureReal_clippedTruncationSetEstimator_guarantees_of_rho_le_one
    (d := d) (k := k) (n_ols := n_ols) (n := n_set) (Λ := 2 * (σ + β)) (M := 3 * (σ + β))
    (ρ := min ρ 1) hk hS_int hmass hmom hcons' (min_le_right ρ 1) hsg hβ hn_ols_pos
    hols_indep hols_law hy_indep hy_law hx_indep hx_law hξ_indep hξ_law
    h_indep_ols_y h_indep_ols_u h_indep_x_ξ hε0 hε_half (by positivity : 0 < 2 * δ / 3)
    (by linarith only [hδ1]) hR_clip hvec hmat hset_le
  dsimp only [S, wHat, x_ols, y_ols, y_pos, x_unl, ε] at hE ⊢
  rw [show r = setLearningNumRemoved k responseSmoothnessScale
    (responseSmoothnessExponent (6 * (2 * (σ + β)) / ((min ρ 1) ^ 2 * α)) σ α β)
    (mainSetError d α β R σ ρ ζ / 2) from mainSetNumRemoved_def _ _ _ _ _ _ _ _]
  exact hE

private lemma main_phase2_seeds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d N n_ols n_set K T : ℕ}
    (hN : N = n_ols + 2 * n_set + 2 * K * T)
    {D : Measure (Euc d)} [SFinite D] {wStar : Euc d} {SStar : Set ℝ}
    {xy : Fin N → Ω → Euc d × ℝ} (hxy_m : ∀ i, Measurable (xy i)) (hxy_indep : iIndepFun xy P)
    (hxy_law : ∀ i, HasLaw (xy i) (truncatedModelMeasure D wStar SStar) P)
    {ξ : Fin n_set → Ω → ℝ} (hξ_m : ∀ i, Measurable (ξ i)) (hξ_indep : iIndepFun ξ P)
    (h_indep_xy_ξ : IndepFun (fun ω i ↦ xy i ω) (fun ω i ↦ ξ i ω) P)
    {u : Fin K → Fin T → Ω → Set.Ioo (0 : ℝ) 1} (hu_m : ∀ k_run t, Measurable (u k_run t))
    (hu_indep : iIndepFun (fun (p : Fin K × Fin T) ω ↦ u p.1 p.2 ω) P)
    (hu_law : ∀ k_run t, HasLaw (u k_run t) unifIooMeasure P)
    (h_indep_xyξ_u : IndepFun (fun ω ↦ (fun i ↦ xy i ω, fun i ↦ ξ i ω))
      (fun ω (p : Fin K × Fin T) ↦ u p.1 p.2 ω) P)
    (r : ℕ) (R_S : ℝ) :
    let f_ols := mainFOls n_ols n_set K T hN
    let f_ypos := mainFYpos n_ols n_set K T hN
    let f_xunl := mainFXunl n_ols n_set K T hN
    let f_p2a := mainFP2a n_ols n_set K T hN
    let f_p2b := mainFP2b n_ols n_set K T hN
    let wHat : Ω → Euc d := fun ω ↦
      olsEstimator (fun i ↦ (xy (f_ols i) ω).1) (fun i ↦ (xy (f_ols i) ω).2)
    let l : Ω → Fin (r + 1) → ℝ := fun ω ↦
      clippedTruncationSetLeft r (wHat ω) (fun i ↦ (xy (f_ypos i) ω).2)
        (fun i ↦ (xy (f_xunl i) ω).1) (fun i ↦ ξ i ω) R_S
    let r_end : Ω → Fin (r + 1) → ℝ := fun ω ↦
      clippedTruncationSetRight r (wHat ω) (fun i ↦ (xy (f_ypos i) ω).2)
        (fun i ↦ (xy (f_xunl i) ω).1) (fun i ↦ ξ i ω) R_S
    let seeds : Fin K → Fin T → Ω → GradientSamplerSeed d := fun k_run t ω ↦
      (xy (f_p2a (k_run, t)) ω, ((xy (f_p2b (k_run, t)) ω).1, u k_run t ω))
    Measurable wHat ∧ Measurable l ∧ Measurable r_end ∧
      (∀ k_run t, Measurable (seeds k_run t)) ∧
      iIndepFun (fun (p : Fin K × Fin T) ω ↦ seeds p.1 p.2 ω) P ∧
      (∀ k_run t, HasLaw (seeds k_run t) (gradientSamplerSeedMeasure D wStar SStar) P) ∧
      IndepFun (fun ω ↦ (wHat ω, l ω, r_end ω)) (fun ω k_run t ↦ seeds k_run t ω) P := by
  intro f_ols f_ypos f_xunl f_p2a f_p2b wHat l r_end seeds
  let W_xyξ : Fin N ⊕ Fin n_set → Ω → (Euc d × ℝ) ⊕ ℝ :=
    Sum.elim (fun i ω ↦ Sum.inl (xy i ω)) (fun i ω ↦ Sum.inr (ξ i ω))
  have hW_xyξ : iIndepFun W_xyξ P := iIndepFun_sumElim hxy_indep hξ_indep h_indep_xy_ξ
  let pack : (Fin N → Euc d × ℝ) × (Fin n_set → ℝ) → (Fin N ⊕ Fin n_set → (Euc d × ℝ) ⊕ ℝ) :=
    fun v q ↦ match q with | .inl i => Sum.inl (v.1 i) | .inr i => Sum.inr (v.2 i)
  have hpack : Measurable pack := measurable_pi_iff.mpr fun q ↦ match q with
    | .inl i => measurable_inl.comp ((measurable_pi_apply i).comp measurable_fst)
    | .inr i => measurable_inr.comp ((measurable_pi_apply i).comp measurable_snd)
  let ι_all := (Fin N ⊕ Fin n_set) ⊕ (Fin K × Fin T)
  let α_all := ((Euc d × ℝ) ⊕ ℝ) ⊕ Set.Ioo (0 : ℝ) 1
  let W : ι_all → Ω → α_all :=
    Sum.elim (fun q ω ↦ Sum.inl (W_xyξ q ω)) (fun p ω ↦ Sum.inr (u p.1 p.2 ω))
  have hW_eq : (fun ω q ↦ W_xyξ q ω) = pack ∘ fun ω ↦ (fun i ↦ xy i ω, fun i ↦ ξ i ω) :=
    funext fun ω ↦ funext fun q ↦ by cases q <;> rfl
  have hW_indep_u : IndepFun (fun ω q ↦ W_xyξ q ω)
      (fun ω (p : Fin K × Fin T) ↦ u p.1 p.2 ω) P := by
    rw [hW_eq]
    exact h_indep_xyξ_u.comp hpack measurable_id
  have hW : iIndepFun W P := iIndepFun_sumElim hW_xyξ hu_indep hW_indep_u
  have hW_m : ∀ q, Measurable (W q) := fun q ↦ by
    rcases q with (i | i) | p
    · exact measurable_inl.comp (measurable_inl.comp (hxy_m i))
    · exact measurable_inl.comp (measurable_inr.comp (hξ_m i))
    · exact measurable_inr.comp (hu_m p.1 p.2)
  let extXY : α_all → Euc d × ℝ :=
    Sum.elim (Sum.elim id (fun _ ↦ (0, 0))) (fun _ ↦ (0, 0))
  let extXi : α_all → ℝ := Sum.elim (Sum.elim (fun _ ↦ 0) id) (fun _ ↦ 0)
  let extU : α_all → Set.Ioo (0 : ℝ) 1 := Sum.elim (fun _ ↦ ⟨1 / 2, by norm_num⟩) id
  have hextXY : Measurable extXY :=
    (measurable_id.sumElim measurable_const).sumElim measurable_const
  have hextXi : Measurable extXi :=
    (measurable_const.sumElim measurable_id).sumElim measurable_const
  have hextU : Measurable extU := measurable_const.sumElim measurable_id
  have hwHat_m : Measurable wHat := (main_ols_pi_measurable d n_ols).comp
    (measurable_pi_iff.mpr fun i ↦ hxy_m (f_ols i))
  have hm_ypos : Measurable (fun ω i ↦ (xy (f_ypos i) ω).2) :=
    measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (hxy_m (f_ypos i))
  have hm_xunl : Measurable (fun ω i ↦ (xy (f_xunl i) ω).1) :=
    measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (hxy_m (f_xunl i))
  have hm_ξ : Measurable (fun ω i ↦ ξ i ω) := measurable_pi_iff.mpr hξ_m
  have hm_q : Measurable (fun ω ↦ (wHat ω, fun i ↦ (xy (f_ypos i) ω).2,
      fun i ↦ (xy (f_xunl i) ω).1, fun i ↦ ξ i ω, R_S)) :=
    hwHat_m.prodMk (hm_ypos.prodMk (hm_xunl.prodMk (hm_ξ.prodMk measurable_const)))
  have hl_m : Measurable l := (measurable_clippedTruncationSetLeft r d n_set).comp hm_q
  have hr_m : Measurable r_end := (measurable_clippedTruncationSetRight r d n_set).comp hm_q
  have hseeds_m : ∀ k_run t, Measurable (seeds k_run t) := fun k_run t ↦
    (hxy_m (f_p2a (k_run, t))).prodMk
      ((measurable_fst.comp (hxy_m (f_p2b (k_run, t)))).prodMk (hu_m k_run t))
  have hseeds_indep : iIndepFun (fun (p : Fin K × Fin T) ω ↦ seeds p.1 p.2 ω) P := by
    let sl : Fin K × Fin T → Set ι_all := fun p ↦
      {.inl (.inl (f_p2a p)), .inl (.inl (f_p2b p)), .inr p}
    have hsl_disj : Pairwise fun p q ↦ Disjoint (sl p) (sl q) := fun p q hpq ↦ by
      refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
      rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with h | h | h
      · exact hpq (mainFP2a_inj n_ols n_set K T hN (Sum.inl.inj (Sum.inl.inj h)))
      · exact mainFP2a_ne_mainFP2b n_ols n_set K T hN p q (Sum.inl.inj (Sum.inl.inj h))
      · cases h
      · exact mainFP2a_ne_mainFP2b n_ols n_set K T hN q p (Sum.inl.inj (Sum.inl.inj h)).symm
      · exact hpq (mainFP2b_inj n_ols n_set K T hN (Sum.inl.inj (Sum.inl.inj h)))
      · cases h
      · cases h
      · cases h
      · exact hpq (Sum.inr.inj h)
    let φ : ∀ p : Fin K × Fin T, (Π _ : sl p, α_all) → GradientSamplerSeed d := fun p v ↦
      (extXY (v ⟨.inl (.inl (f_p2a p)), by simp [sl]⟩),
        ((extXY (v ⟨.inl (.inl (f_p2b p)), by simp [sl]⟩)).1,
          extU (v ⟨.inr p, by simp [sl]⟩)))
    have hφ : ∀ p, Measurable (φ p) := fun p ↦
      (hextXY.comp (measurable_pi_apply _)).prodMk
        ((measurable_fst.comp (hextXY.comp (measurable_pi_apply _))).prodMk
          (hextU.comp (measurable_pi_apply _)))
    exact iIndepFun_of_disjoint_slices hW hW_m hsl_disj hφ
  have hseeds_law : ∀ k_run t,
      HasLaw (seeds k_run t) (gradientSamplerSeedMeasure D wStar SStar) P := fun k_run t ↦ by
    let p := (k_run, t)
    let s0 : Set ι_all := {.inl (.inl (f_p2a p))}
    let s1 : Set ι_all := {.inl (.inl (f_p2b p))}
    let s2 : Set ι_all := {.inr p}
    have h01 : Disjoint s0 s1 := Set.disjoint_singleton.mpr fun h ↦
      mainFP2a_ne_mainFP2b n_ols n_set K T hN p p (Sum.inl.inj (Sum.inl.inj h))
    have h02 : Disjoint s0 s2 := Set.disjoint_singleton.mpr fun h ↦ by cases h
    have h12 : Disjoint s1 s2 := Set.disjoint_singleton.mpr fun h ↦ by cases h
    have h1_2u : IndepFun (xy (f_p2a p)) (fun ω ↦ (xy (f_p2b p) ω, u k_run t ω)) P := by
      have h := hW.indepFun_set s0 (s1 ∪ s2) (Set.disjoint_union_right.mpr ⟨h01, h02⟩) hW_m
      let g1 : (Π _ : s0, α_all) → Euc d × ℝ := fun v ↦
        extXY (v ⟨.inl (.inl (f_p2a p)), by simp [s0]⟩)
      let g2 : (Π _ : (s1 ∪ s2 : Set _), α_all) → (Euc d × ℝ) × Set.Ioo (0 : ℝ) 1 := fun v ↦
        (extXY (v ⟨.inl (.inl (f_p2b p)), Or.inl (by simp [s1])⟩),
          extU (v ⟨.inr p, Or.inr (by simp [s2])⟩))
      have hg1 : Measurable g1 := hextXY.comp (measurable_pi_apply _)
      have hg2 : Measurable g2 :=
        (hextXY.comp (measurable_pi_apply _)).prodMk (hextU.comp (measurable_pi_apply _))
      exact h.comp hg1 hg2
    have h2_u : IndepFun (xy (f_p2b p)) (u k_run t) P := by
      have h := hW.indepFun_set s1 s2 h12 hW_m
      let g1 : (Π _ : s1, α_all) → Euc d × ℝ := fun v ↦
        extXY (v ⟨.inl (.inl (f_p2b p)), by simp [s1]⟩)
      let g2 : (Π _ : s2, α_all) → Set.Ioo (0 : ℝ) 1 := fun v ↦
        extU (v ⟨.inr p, by simp [s2]⟩)
      have hg1 : Measurable g1 := hextXY.comp (measurable_pi_apply _)
      have hg2 : Measurable g2 := hextU.comp (measurable_pi_apply _)
      exact h.comp hg1 hg2
    exact hasLaw_gradientSamplerSeed_of_indep (hxy_law _) (hxy_law _) (hu_law k_run t)
      (hxy_m _) (hxy_m _) (hu_m k_run t) h1_2u h2_u
  have h_indep_init_seeds :
      IndepFun (fun ω ↦ (wHat ω, l ω, r_end ω)) (fun ω k_run t ↦ seeds k_run t ω) P := by
    let S1 : Set ι_all :=
      {q | (∃ i : Fin n_ols, q = .inl (.inl (f_ols i))) ∨
        (∃ i : Fin n_set, q = .inl (.inl (f_ypos i))) ∨
        (∃ i : Fin n_set, q = .inl (.inl (f_xunl i))) ∨
        (∃ i : Fin n_set, q = .inl (.inr i))}
    let S2 : Set ι_all :=
      {q | (∃ p : Fin K × Fin T, q = .inl (.inl (f_p2a p))) ∨
        (∃ p : Fin K × Fin T, q = .inl (.inl (f_p2b p))) ∨
        (∃ p : Fin K × Fin T, q = .inr p)}
    have hdisj : Disjoint S1 S2 := Set.disjoint_left.mpr fun _ h1 h2 ↦ by
      rcases h1 with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
        rcases h2 with ⟨p, h⟩ | ⟨p, h⟩ | ⟨p, h⟩
      · have := congrArg Fin.val (Sum.inl.inj (Sum.inl.inj h))
        dsimp [f_ols, mainFOls, f_p2a, mainFP2a] at this; omega
      · have := congrArg Fin.val (Sum.inl.inj (Sum.inl.inj h))
        dsimp [f_ols, mainFOls, f_p2b, mainFP2b] at this; omega
      · cases h
      · have := congrArg Fin.val (Sum.inl.inj (Sum.inl.inj h))
        dsimp [f_ypos, mainFYpos, f_p2a, mainFP2a] at this; omega
      · have := congrArg Fin.val (Sum.inl.inj (Sum.inl.inj h))
        dsimp [f_ypos, mainFYpos, f_p2b, mainFP2b] at this; omega
      · cases h
      · have := congrArg Fin.val (Sum.inl.inj (Sum.inl.inj h))
        dsimp [f_xunl, mainFXunl, f_p2a, mainFP2a] at this; omega
      · have := congrArg Fin.val (Sum.inl.inj (Sum.inl.inj h))
        dsimp [f_xunl, mainFXunl, f_p2b, mainFP2b] at this; omega
      · cases h
      · cases h
      · cases h
      · cases h
    have h := hW.indepFun_set S1 S2 hdisj hW_m
    let extQ : (Π _ : S1, α_all) → Euc d × (Fin n_set → ℝ) × (Fin n_set → Euc d) ×
        (Fin n_set → ℝ) × ℝ := fun v ↦
      let w0 := olsEstimator
        (fun i ↦ (extXY (v ⟨.inl (.inl (f_ols i)), Or.inl ⟨i, rfl⟩⟩)).1)
        (fun i ↦ (extXY (v ⟨.inl (.inl (f_ols i)), Or.inl ⟨i, rfl⟩⟩)).2)
      let yp : Fin n_set → ℝ :=
        fun i ↦ (extXY (v ⟨.inl (.inl (f_ypos i)), Or.inr (Or.inl ⟨i, rfl⟩)⟩)).2
      let xu : Fin n_set → Euc d :=
        fun i ↦ (extXY (v ⟨.inl (.inl (f_xunl i)), Or.inr (Or.inr (Or.inl ⟨i, rfl⟩))⟩)).1
      let xi : Fin n_set → ℝ :=
        fun i ↦ extXi (v ⟨.inl (.inr i), Or.inr (Or.inr (Or.inr ⟨i, rfl⟩))⟩)
      (w0, yp, xu, xi, R_S)
    have hextQ : Measurable extQ := by
      have hm_w0 : Measurable (fun v : Π _ : S1, α_all ↦ olsEstimator
          (fun i ↦ (extXY (v ⟨.inl (.inl (f_ols i)), Or.inl ⟨i, rfl⟩⟩)).1)
          (fun i ↦ (extXY (v ⟨.inl (.inl (f_ols i)), Or.inl ⟨i, rfl⟩⟩)).2)) :=
        (main_ols_pi_measurable d n_ols).comp
          (measurable_pi_iff.mpr fun i ↦ hextXY.comp (measurable_pi_apply _))
      have hm_yp : Measurable (fun v : Π _ : S1, α_all ↦ fun i : Fin n_set ↦
          (extXY (v ⟨.inl (.inl (f_ypos i)), Or.inr (Or.inl ⟨i, rfl⟩)⟩)).2) :=
        measurable_pi_iff.mpr fun i ↦
          measurable_snd.comp (hextXY.comp (measurable_pi_apply _))
      have hm_xu : Measurable (fun v : Π _ : S1, α_all ↦ fun i : Fin n_set ↦
          (extXY (v ⟨.inl (.inl (f_xunl i)), Or.inr (Or.inr (Or.inl ⟨i, rfl⟩))⟩)).1) :=
        measurable_pi_iff.mpr fun i ↦
          measurable_fst.comp (hextXY.comp (measurable_pi_apply _))
      have hm_xi : Measurable (fun v : Π _ : S1, α_all ↦ fun i : Fin n_set ↦
          extXi (v ⟨.inl (.inr i), Or.inr (Or.inr (Or.inr ⟨i, rfl⟩))⟩)) :=
        measurable_pi_iff.mpr fun i ↦ hextXi.comp (measurable_pi_apply _)
      exact hm_w0.prodMk (hm_yp.prodMk (hm_xu.prodMk (hm_xi.prodMk measurable_const)))
    let g1 : (Π _ : S1, α_all) → Euc d × (Fin (r + 1) → ℝ) × (Fin (r + 1) → ℝ) := fun v ↦
      let q := extQ v
      (q.1, clippedTruncationSetLeft r q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2,
        clippedTruncationSetRight r q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
    have hg1 : Measurable g1 :=
      (measurable_fst.comp hextQ).prodMk
        (((measurable_clippedTruncationSetLeft r d n_set).comp hextQ).prodMk
          ((measurable_clippedTruncationSetRight r d n_set).comp hextQ))
    let g2 : (Π _ : S2, α_all) → Fin K → Fin T → GradientSamplerSeed d := fun v k_run t ↦
      (extXY (v ⟨.inl (.inl (f_p2a (k_run, t))), Or.inl ⟨(k_run, t), rfl⟩⟩),
        ((extXY (v ⟨.inl (.inl (f_p2b (k_run, t))), Or.inr (Or.inl ⟨(k_run, t), rfl⟩)⟩)).1,
          extU (v ⟨.inr (k_run, t), Or.inr (Or.inr ⟨(k_run, t), rfl⟩)⟩)))
    have hg2 : Measurable g2 := measurable_pi_iff.mpr fun k_run ↦ measurable_pi_iff.mpr fun t ↦
      (hextXY.comp (measurable_pi_apply _)).prodMk
        ((measurable_fst.comp (hextXY.comp (measurable_pi_apply _))).prodMk
          (hextU.comp (measurable_pi_apply _)))
    exact h.comp hg1 hg2
  exact ⟨hwHat_m, hl_m, hr_m, hseeds_m, hseeds_indep, hseeds_law, h_indep_init_seeds⟩

/-- **Theorem 3.1 (`thm:main`, `main.tex` L366--385)**: End-to-end truncated linear regression
guarantee for Algorithm 1 (`alg:wStar`). Under `HasSurvivalMass` (`asmp:massMain`),
`IsSubGaussianFeature` (`asmp:subGaussianMain`), `HasIdentifiableObsSecondMoment`
(`asmp:conservationMain`), `IsUnionOfIntervals k SStar`, `‖∫ x, x ∂D‖ ≤ β`, and `‖wStar‖ ≤ R`,
for any `ζ > 0` and `δ ∈ (0, 1/2)`, Algorithm 1 (`algMain`) draws
`N = mainSampleSize d k α β R σ ρ ζ δ ≤ poly(d, R, k, 1/ζ, log(1/δ))^poly(σ, β, 1/ρ, 1/α)` i.i.d.
samples and, with probability at least `1 - δ`, outputs `wBar` with `‖wBar - wStar‖ ≤ ζ` while
incurring total realized work `algMainWork ≤ 10^15 * N^7`. -/
theorem main_parameter_estimation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d k : ℕ} {D : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure D] {wStar : EuclideanSpace ℝ (Fin d)} {SStar : Set ℝ}
    {α β R σ ρ ζ δ : ℝ}
    (hk : 1 ≤ k) (hS_int : IsUnionOfIntervals k SStar)
    (hmass : HasSurvivalMass D wStar SStar α) (hsg : IsSubGaussianFeature D σ)
    (hcons : HasIdentifiableObsSecondMoment D wStar SStar ρ)
    (hβ : ‖∫ x, x ∂D‖ ≤ β) (hR : ‖wStar‖ ≤ R)
    (hζ : 0 < ζ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {xy : Fin (mainSampleSize d k α β R σ ρ ζ δ) → Ω → EuclideanSpace ℝ (Fin d) × ℝ}
    (hxy_m : ∀ i, Measurable (xy i))
    (hxy_indep : iIndepFun xy P)
    (hxy_law : ∀ i, HasLaw (xy i) (truncatedModelMeasure D wStar SStar) P)
    {ξ : Fin (mainSetSampleSize d k α β R σ ρ ζ δ) → Ω → ℝ}
    (hξ_m : ∀ i, Measurable (ξ i))
    (hξ_indep : iIndepFun ξ P)
    (hξ_law : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P)
    {u : Fin (mainBoosterReps δ) → Fin (mainHorizon d α β R σ ρ ζ) → Ω → Set.Ioo (0 : ℝ) 1}
    (hu_m : ∀ k_run t, Measurable (u k_run t))
    (hu_indep : iIndepFun (fun (p : Fin (mainBoosterReps δ) × Fin (mainHorizon d α β R σ ρ ζ)) ω ↦
      u p.1 p.2 ω) P)
    (hu_law : ∀ k_run t, HasLaw (u k_run t) unifIooMeasure P)
    (h_indep_xy_ξ : IndepFun (fun ω i ↦ xy i ω) (fun ω i ↦ ξ i ω) P)
    (h_indep_xyξ_u : IndepFun (fun ω ↦ (fun i ↦ xy i ω, fun i ↦ ξ i ω))
      (fun ω (p : Fin (mainBoosterReps δ) × Fin (mainHorizon d α β R σ ρ ζ)) ↦ u p.1 p.2 ω) P) :
    let N := mainSampleSize d k α β R σ ρ ζ δ
    let B := ((d : ℝ) + 1) * (1 + R) * ((k : ℝ) + 1) * (1 / ζ + 1) * (2 + Real.log (1 / δ))
    let P_exp := 6 * 10 ^ 11 * ((σ + β) * (1 / ρ + 1) * (1 / α)) ^ 12
    (N : ℝ) ≤ B ^ P_exp ∧
      1 - δ ≤ P.real {ω |
        ‖algMain α β R σ ρ ζ δ (fun i ↦ xy i ω) (fun i ↦ ξ i ω) (fun k_run t ↦ u k_run t ω) -
          wStar‖ ≤ ζ ∧
        algMainWork α β R σ ρ ζ δ (fun i ↦ xy i ω) (fun i ↦ ξ i ω) (fun k_run t ↦ u k_run t ω) ≤
          10 ^ 15 * (N : ℝ) ^ 7} := by
  intro N B P_exp
  have hα0 := hmass.1; have hα1 := hmass.2.1; have hρ0 := hcons.1; have hσ1 := hsg.1
  have hβ0 : 0 ≤ β := (norm_nonneg _).trans hβ
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hR
  refine ⟨mainSampleSize_le_poly_pow d k hk hα0 hα1 hρ0 hσ1 hβ0 hR0 hζ hδ0 hδ1, ?_⟩
  let n_ols := mainWarmStartSampleSize d α β R σ ρ δ
  let n_set := mainSetSampleSize d k α β R σ ρ ζ δ
  let K := mainBoosterReps δ
  let T := mainHorizon d α β R σ ρ ζ
  let hN := mainSampleSize_def d k α β R σ ρ ζ δ
  let f_ols := mainFOls n_ols n_set K T hN
  let f_ypos := mainFYpos n_ols n_set K T hN
  let f_xunl := mainFXunl n_ols n_set K T hN
  let f_p2a := mainFP2a n_ols n_set K T hN
  let f_p2b := mainFP2b n_ols n_set K T hN
  let wHat : Ω → Euc d := fun ω ↦
    olsEstimator (fun i ↦ (xy (f_ols i) ω).1) (fun i ↦ (xy (f_ols i) ω).2)
  let ε := mainSetError d α β R σ ρ ζ
  let R_S := mainClipRadius α β R σ ε
  let r := mainSetNumRemoved d k α β R σ ρ ζ
  let l : Ω → Fin (r + 1) → ℝ := fun ω ↦
    clippedTruncationSetLeft r (wHat ω) (fun i ↦ (xy (f_ypos i) ω).2)
      (fun i ↦ (xy (f_xunl i) ω).1) (fun i ↦ ξ i ω) R_S
  let r_end : Ω → Fin (r + 1) → ℝ := fun ω ↦
    clippedTruncationSetRight r (wHat ω) (fun i ↦ (xy (f_ypos i) ω).2)
      (fun i ↦ (xy (f_xunl i) ω).1) (fun i ↦ ξ i ω) R_S
  let seeds : Fin K → Fin T → Ω → GradientSamplerSeed d := fun k_run t ω ↦
    (xy (f_p2a (k_run, t)) ω, ((xy (f_p2b (k_run, t)) ω).1, u k_run t ω))
  obtain ⟨hε0, hεq, hε_half, hε_red⟩ := mainSetError_bounds d hα0 hα1 hρ0 hσ1 hβ0 hR0 hζ
  obtain ⟨E_init, _, hE_prob, hE_good⟩ := main_phase1_bundle hN hk hS_int hmass hsg hcons
    hβ hR hδ0 hδ1 hε0 hε_half rfl rfl hxy_m hxy_indep hxy_law hξ_m hξ_indep hξ_law h_indep_xy_ξ
  obtain ⟨hwHat_m, hl_m, hr_m, hseeds_m, hseeds_indep, hseeds_law, h_indep_init_seeds⟩ :=
    main_phase2_seeds hN hxy_m hxy_indep hxy_law hξ_m hξ_indep h_indep_xy_ξ hu_m hu_indep hu_law
      h_indep_xyξ_u r R_S
  have hmom := hsg.hasFeatureMomentBounds hβ
  have hε_base : ε ≤ psgdBaseEpsReq d α (2 * (σ + β)) (3 * (σ + β)) ρ σ β R ζ :=
    hε_red.trans (by rw [reductionEpsReq_def]; exact min_le_left _ _)
  have hR_S0 : 0 ≤ R_S := by
    have h1α : 0 ≤ Real.log (1 / α) := Real.log_nonneg ((one_le_div hα0).mpr hα1)
    have hlogε : 0 ≤ Real.log (1 / ε) :=
      Real.log_nonneg ((one_le_div hε0).mpr (by linarith only [hε_half]))
    rw [show R_S = mainClipRadius α β R σ ε from rfl, mainClipRadius_def]; positivity
  have hΛ_eq : max (2 * (σ + β)) 1 = 2 * (σ + β) := max_eq_left (by linarith only [hσ1, hβ0])
  have hM_eq : max (3 * (σ + β)) 1 = 3 * (σ + β) := max_eq_left (by linarith only [hσ1, hβ0])
  have hR_S_bd : R_S ≤ 8 * 1 * Real.sqrt (1 + Real.log (1 / α)) * (1 + R) *
      (β + σ + max (2 * (σ + β)) 1 / α) * Real.sqrt (Real.log (1 / ε)) := by
    rw [hΛ_eq, mul_one, show R_S = mainClipRadius α β R σ ε from rfl, mainClipRadius_def]
  have hR_S_eps : R_S ^ 2 * ε ^ (1 / 4 : ℝ) ≤ 1 :=
    sq_mul_rpow_quarter_le_one_of_le_reductionEpsReq hα0 hα1 hR_S0 hR_S_bd hε0 hε_red
  have hE_good' : ∀ ω ∈ E_init,
      wStar ∈ projectionBall (wHat ω) (max (2 * (σ + β)) 1) (min ρ 1) α ∧
        responseMarginalMass D wStar wStar SStar
          (symmDiff SStar (⋃ i : Fin (r + 1), Set.Icc (l ω i) (r_end ω i))) ≤ ε ∧
        (⋃ i : Fin (r + 1), Set.Icc (l ω i) (r_end ω i)) ⊆ Set.Icc (-R_S) R_S := by
    intro ω hω
    obtain ⟨hw, hc, _, hsub⟩ := hE_good ω hω
    rw [hΛ_eq, iUnion_Icc_clippedTruncationSetLeft_right]
    exact ⟨hw, hc, hsub⟩
  have hpsgd := (psgd_given_warmStart_and_set hS_int.measurableSet hmass hmom hcons hsg hβ hR
    hε0 hε_base hR_S0 hR_S_eps hζ (by positivity : 0 ≤ 2 * δ / 3) (by positivity : 0 < δ / 3)
    (by linarith only [hδ1]) hwHat_m hl_m hr_m hE_prob hE_good'
    (mainBoosterReps_def δ) (mainHorizon_def d α β R σ ρ ζ)
    hseeds_m hseeds_indep hseeds_law h_indep_init_seeds).2
  rw [show 2 * δ / 3 + δ / 3 = δ by ring, show δ / 3 / 2 = δ / 6 by ring,
    hΛ_eq, hM_eq] at hpsgd
  refine hpsgd.trans (measureReal_mono (fun ω ⟨hacc, hsteps⟩ ↦ ?_) (measure_ne_top _ _))
  dsimp only [f_ols, f_ypos, f_xunl, f_p2a, f_p2b, mainFOls, mainFYpos, mainFXunl,
    mainFP2a, mainFP2b, wHat, l, r_end, seeds, n_ols, n_set, K, T, ε, R_S, r] at hacc hsteps
  have hacc' : ‖algMain α β R σ ρ ζ δ (fun i ↦ xy i ω) (fun i ↦ ξ i ω)
      (fun k_run t ↦ u k_run t ω) - wStar‖ ≤ ζ := by
    rw [algMain_def]; exact hacc
  refine ⟨hacc', ?_⟩
  exact algMainWork_le_poly d k hk hα0 hα1 hρ0 hσ1 hβ0 hR0 hζ hδ0 hδ1
    (fun i ↦ xy i ω) (fun i ↦ ξ i ω) (fun k_run t ↦ u k_run t ω)
    (fun k_run t ↦ (hsteps k_run t).2)

/-- **Informal Main Theorem (`infthm:main`, `main.tex` L125--132)**: Specialization of
`main_parameter_estimation` at confidence `0.99` (`δ = 1 / 100`) and polynomial norm bound
`R = c * (d + 1)^p` (`0 ≤ c`) with fixed `(α, β, σ, ρ)`, showing that for constants `C_samp ≥ 0`
and `e_samp : ℕ` independent of `d`, `k`, and `ζ`, Algorithm 1 (`algMain`) succeeds with
probability at least `99 / 100` using `N ≤ C_samp * ((d + 1) * (k + 1) * (1 / ζ + 1))^e_samp`
samples and realized work at most `10^15 * N^7`. -/
theorem informal_main_theorem (α β σ ρ c : ℝ) (p : ℕ) (hc : 0 ≤ c) :
    ∃ (C_samp : ℝ) (e_samp : ℕ), 0 ≤ C_samp ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (d k : ℕ) {ζ : ℝ} (D : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure D]
        (wStar : EuclideanSpace ℝ (Fin d)) (SStar : Set ℝ),
        1 ≤ k → 0 < ζ → IsUnionOfIntervals k SStar →
        HasSurvivalMass D wStar SStar α → IsSubGaussianFeature D σ →
        HasIdentifiableObsSecondMoment D wStar SStar ρ →
        ‖∫ x, x ∂D‖ ≤ β → ‖wStar‖ ≤ c * ((d : ℝ) + 1) ^ p →
        ∀ (xy : Fin (mainSampleSize d k α β (c * ((d : ℝ) + 1) ^ p) σ ρ ζ (1 / 100)) →
            Ω → EuclideanSpace ℝ (Fin d) × ℝ)
          (ξ : Fin (mainSetSampleSize d k α β (c * ((d : ℝ) + 1) ^ p) σ ρ ζ (1 / 100)) →
            Ω → ℝ)
          (u : Fin (mainBoosterReps (1 / 100)) →
            Fin (mainHorizon d α β (c * ((d : ℝ) + 1) ^ p) σ ρ ζ) → Ω → Set.Ioo (0 : ℝ) 1),
          (∀ i, Measurable (xy i)) → iIndepFun xy P →
          (∀ i, HasLaw (xy i) (truncatedModelMeasure D wStar SStar) P) →
          (∀ i, Measurable (ξ i)) → iIndepFun ξ P → (∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) →
          (∀ k_run t, Measurable (u k_run t)) →
          iIndepFun (fun (idx : Fin (mainBoosterReps (1 / 100)) ×
            Fin (mainHorizon d α β (c * ((d : ℝ) + 1) ^ p) σ ρ ζ)) ω ↦ u idx.1 idx.2 ω) P →
          (∀ k_run t, HasLaw (u k_run t) unifIooMeasure P) →
          IndepFun (fun ω i ↦ xy i ω) (fun ω i ↦ ξ i ω) P →
          IndepFun (fun ω ↦ (fun i ↦ xy i ω, fun i ↦ ξ i ω))
            (fun ω (idx : Fin (mainBoosterReps (1 / 100)) ×
              Fin (mainHorizon d α β (c * ((d : ℝ) + 1) ^ p) σ ρ ζ)) ↦ u idx.1 idx.2 ω) P →
          let R := c * ((d : ℝ) + 1) ^ p
          let N := mainSampleSize d k α β R σ ρ ζ (1 / 100)
          (N : ℝ) ≤ C_samp * (((d : ℝ) + 1) * ((k : ℝ) + 1) * (1 / ζ + 1)) ^ e_samp ∧
            (99 / 100 : ℝ) ≤ P.real {ω |
              ‖algMain α β R σ ρ ζ (1 / 100) (fun i ↦ xy i ω) (fun i ↦ ξ i ω)
                  (fun k_run t ↦ u k_run t ω) - wStar‖ ≤ ζ ∧
                algMainWork α β R σ ρ ζ (1 / 100) (fun i ↦ xy i ω) (fun i ↦ ξ i ω)
                  (fun k_run t ↦ u k_run t ω) ≤ 10 ^ 15 * (N : ℝ) ^ 7} := by
  let P_exp := 6 * 10 ^ 11 * ((σ + β) * (1 / ρ + 1) * (1 / α)) ^ 12
  let e_poly := Nat.ceil P_exp
  refine ⟨(7 * (1 + c)) ^ e_poly, (p + 1) * e_poly, by positivity, ?_⟩
  intro Ω _ P _ d k ζ D _ wStar SStar hk hζ hS_int hmass hsg hcons hβ hR
    xy ξ u hxy_m hxy_indep hxy_law hξ_m hξ_indep hξ_law hu_m hu_indep hu_law h_xyξ h_xyξu
  have hmain := main_parameter_estimation hk hS_int hmass hsg hcons hβ hR hζ
    (by norm_num : (0 : ℝ) < 1 / 100) (by norm_num : (1 / 100 : ℝ) < 1 / 2)
    hxy_m hxy_indep hxy_law hξ_m hξ_indep hξ_law hu_m hu_indep hu_law h_xyξ h_xyξu
  dsimp only at hmain ⊢
  refine ⟨?_, by simpa only [show (1 - 1 / 100 : ℝ) = 99 / 100 by norm_num] using hmain.2⟩
  set R := c * ((d : ℝ) + 1) ^ p
  set D1 : ℝ := (d : ℝ) + 1
  set K1 : ℝ := (k : ℝ) + 1
  set Z1 : ℝ := 1 / ζ + 1
  set M := D1 * K1 * Z1
  have hD1 : 1 ≤ D1 := by dsimp [D1]; linarith only [Nat.cast_nonneg (α := ℝ) d]
  have hK1 : 1 ≤ K1 := by dsimp [K1]; linarith only [Nat.cast_nonneg (α := ℝ) k]
  have hZ1 : 1 ≤ Z1 := by dsimp [Z1]; linarith only [one_div_pos.mpr hζ]
  have hM1 : 1 ≤ M := by
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ D1 * K1 * Z1 := by gcongr
  have hlog100 : 2 + Real.log (1 / (1 / 100 : ℝ)) ≤ 7 := by
    have h1 : (1 / (1 / 100 : ℝ)) = 100 := by norm_num
    have h2 : Real.log 100 ≤ Real.log (2 ^ 7) := Real.log_le_log (by norm_num) (by norm_num)
    rw [h1]
    rw [Real.log_pow] at h2
    push_cast at h2
    linarith only [h2, Real.log_two_lt_d9]
  have h1R : 1 + R ≤ (1 + c) * D1 ^ p := by
    have hDp : 1 ≤ D1 ^ p := one_le_pow₀ hD1
    calc 1 + c * D1 ^ p ≤ 1 * D1 ^ p + c * D1 ^ p := by
          gcongr; exact hDp.trans_eq (one_mul _).symm
      _ = (1 + c) * D1 ^ p := by ring
  have hB_le : D1 * (1 + R) * K1 * Z1 * (2 + Real.log (1 / (1 / 100 : ℝ))) ≤
      (7 * (1 + c)) * M ^ (p + 1) := by
    have hB_nn : 0 ≤ D1 * (1 + R) * K1 * Z1 := by
      have : 0 ≤ R := by positivity
      positivity
    have h1 : D1 * (1 + R) * K1 * Z1 * (2 + Real.log (1 / (1 / 100 : ℝ))) ≤
        D1 * ((1 + c) * D1 ^ p) * K1 * Z1 * 7 := by gcongr
    have h2 : D1 * ((1 + c) * D1 ^ p) * K1 * Z1 * 7 = (7 * (1 + c)) * (D1 ^ (p + 1) * K1 * Z1) :=
      by rw [pow_succ]; ring
    have h3 : D1 ^ (p + 1) * K1 * Z1 ≤ (D1 * K1 * Z1) ^ (p + 1) := by
      rw [mul_pow, mul_pow]
      have hKp : K1 ≤ K1 ^ (p + 1) := le_self_pow₀ hK1 (Nat.succ_ne_zero p)
      have hZp : Z1 ≤ Z1 ^ (p + 1) := le_self_pow₀ hZ1 (Nat.succ_ne_zero p)
      gcongr
    calc _ ≤ D1 * ((1 + c) * D1 ^ p) * K1 * Z1 * 7 := h1
      _ = (7 * (1 + c)) * (D1 ^ (p + 1) * K1 * Z1) := h2
      _ ≤ (7 * (1 + c)) * (D1 * K1 * Z1) ^ (p + 1) := by gcongr
  have hB1 : 1 ≤ D1 * (1 + R) * K1 * Z1 * (2 + Real.log (1 / (1 / 100 : ℝ))) := by
    have h0 : 0 ≤ Real.log (1 / (1 / 100 : ℝ)) := Real.log_nonneg (by norm_num)
    have hR0 : 0 ≤ R := by positivity
    have hpre : 1 ≤ D1 * (1 + R) * K1 * Z1 := by
      calc (1 : ℝ) = 1 * (1 + 0) * 1 * 1 := by ring
        _ ≤ D1 * (1 + R) * K1 * Z1 := by gcongr
    have hlog : 1 ≤ 2 + Real.log (1 / (1 / 100 : ℝ)) := by linarith only [h0]
    exact one_le_mul_of_one_le_of_one_le hpre hlog
  have hB_pow :
      (D1 * (1 + R) * K1 * Z1 * (2 + Real.log (1 / (1 / 100 : ℝ)))) ^ P_exp ≤
        ((7 * (1 + c)) * M ^ (p + 1)) ^ e_poly := by
    calc _ ≤ (D1 * (1 + R) * K1 * Z1 * (2 + Real.log (1 / (1 / 100 : ℝ)))) ^ (e_poly : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hB1 (Nat.le_ceil P_exp)
      _ = (D1 * (1 + R) * K1 * Z1 * (2 + Real.log (1 / (1 / 100 : ℝ)))) ^ e_poly :=
          Real.rpow_natCast _ _
      _ ≤ ((7 * (1 + c)) * M ^ (p + 1)) ^ e_poly :=
          pow_le_pow_left₀ (by positivity) hB_le e_poly
  refine hmain.1.trans (hB_pow.trans_eq ?_)
  rw [mul_pow, ← pow_mul]

end MainTheorems

end Papers.arxiv_2602_12534

end
