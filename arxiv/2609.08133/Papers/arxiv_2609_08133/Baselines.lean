module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Behrooz Tahmasebi, Melanie Weber, "Sparse
   Data Augmentation for Optimization with Provable Guarantees", arXiv:2609.08133 (v2),
   https://arxiv.org/abs/2609.08133v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.GroupAverageConcentration
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2609_08133.AugmentedRisk

import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Full-Group Gradient Descent and Streaming Group-SGD Baselines

Classical nonconvex optimization baselines — full-group gradient descent and streaming group-SGD —
for Behrooz Tahmasebi and Melanie Weber, *"Sparse Data Augmentation for Optimization with Provable
Guarantees"*, `arXiv:2609.08133v2` (2026), proved under standard Lean axioms.

## Main declarations

* **Full-group gradient descent baseline**: `fullGroupGD`, `fullGroupGD_def`, `fullGroupGD_zero`,
  `fullGroupGD_succ`, `fullGroupGD_convergence`, `fullGroupGD_convergence_sInf`,
  `fullGroupGD_complexity`, `fullGroupGD_complexity_sInf`.
* **Streaming group-SGD baseline**: `singleTransformRisk`, `singleTransformRisk_def`,
  `singleTransformRisk_apply`, `singleTransformRisk_unbiased`, `singleTransformGrad`,
  `singleTransformGrad_def`, `singleTransformGrad_apply`, `singleTransformGrad_eq`,
  `singleTransformGrad_unbiased`, `streamingBatchGrad`, `streamingBatchGrad_def`,
  `streamingBatchGrad_apply`, `streamingBatchGrad_eq_sparseAugmentedGrad`,
  `streamingBatchGrad_unbiased`, `streamingBatchGrad_variance_le`, `streamingGroupSGD`,
  `streamingGroupSGD_def`, `streamingGroupSGD_zero`, `streamingGroupSGD_succ`,
  `streamingGroupSGD_succ_eq_sparseAugmentedGrad`, `streamingGroupSGDMeasurableSpace`,
  `streamingGroupSGDMeasure`, `streamingGroupSGDMeasure_def`,
  `isProbabilityMeasure_streamingGroupSGDMeasure`, `streamingGroupSGD_convergence`,
  `streamingGroupSGD_convergence_sInf`, `streamingGroupSGD_complexity`,
  `streamingGroupSGD_complexity_sInf`.

## Source correspondence

From `main.tex` (`arXiv:2609.08133v2`):
* Full-group gradient descent update, stationarity rate, and iteration complexity: `fullGroupGD`,
  `fullGroupGD_convergence`, `fullGroupGD_convergence_sInf`, `fullGroupGD_complexity`,
  `fullGroupGD_complexity_sInf`.
* Single-transformation risk and gradient unbiasedness, mini-batch variance reduction, and
  streaming group-SGD update: `singleTransformRisk`, `singleTransformRisk_unbiased`,
  `singleTransformGrad`, `singleTransformGrad_unbiased`, `streamingBatchGrad`,
  `streamingBatchGrad_eq_sparseAugmentedGrad`, `streamingBatchGrad_unbiased`,
  `streamingBatchGrad_variance_le`, `streamingGroupSGD`,
  `streamingGroupSGD_succ_eq_sparseAugmentedGrad`.
* Streaming group-SGD stationarity rate and iteration/sample complexity:
  `streamingGroupSGD_convergence`, `streamingGroupSGD_convergence_sInf`,
  `streamingGroupSGD_complexity`, `streamingGroupSGD_complexity_sInf`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2609_08133

/-! ### 1. Full-Group Gradient Descent Baseline -/

section FullGroupGD

private lemma gd_sum_norm_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L Δ η : ℝ} (hη0 : 0 ≤ η) (hLη : L * η ≤ 1)
    (F : E → ℝ) (g : E → E) (hF : TauCeti.HasLipschitzGrad L F g)
    (θ : ℕ → E) (θ₀ : E) (hθ0 : θ 0 = θ₀) (hθ_succ : ∀ t : ℕ, θ (t + 1) = θ t - η • g (θ t))
    (hgap : ∀ y : E, F θ₀ - Δ ≤ F y) (T : ℕ) :
    (η / 2) * ∑ t : Fin T, ‖g (θ t)‖ ^ 2 ≤ Δ := by
  have hstep : ∀ t : ℕ, (η / 2) * ‖g (θ t)‖ ^ 2 ≤ F (θ t) - F (θ (t + 1)) := by
    intro t
    have hdesc :=
      PaperLib.Optimization.HasLipschitzGrad.apply_sub_smul_le_of_mul_le_one hF (θ t) (g (θ t))
        hη0 hLη
    rw [← hθ_succ t, sub_self, norm_zero] at hdesc
    have hzero : η / 2 * (0 : ℝ) ^ 2 = 0 := by norm_num
    rw [hzero, add_zero] at hdesc
    linarith
  have hsum : ∑ t : Fin T, (η / 2) * ‖g (θ t)‖ ^ 2 ≤ F θ₀ - F (θ T) := by
    calc ∑ t : Fin T, (η / 2) * ‖g (θ t)‖ ^ 2
        ≤ ∑ t : Fin T, (F (θ t) - F (θ (t + 1))) :=
          Finset.sum_le_sum fun t _ ↦ hstep t
      _ = ∑ t ∈ Finset.range T, (F (θ t) - F (θ (t + 1))) :=
          Fin.sum_univ_eq_sum_range (fun t : ℕ ↦ F (θ t) - F (θ (t + 1))) T
      _ = F (θ 0) - F (θ T) := Finset.sum_range_sub' (fun t : ℕ ↦ F (θ t)) T
      _ = F θ₀ - F (θ T) := by rw [hθ0]
  rw [Finset.mul_sum]
  exact hsum.trans (by linarith [hgap (θ T)])

private lemma exists_fin_sq_le_of_sum_le {E : Type*} [NormedAddCommGroup E]
    {T : ℕ} (hT : 0 < T) {η Δ : ℝ} (hη : 0 < η)
    (u : ℕ → E) (hsum : (η / 2) * ∑ t : Fin T, ‖u t‖ ^ 2 ≤ Δ) :
    ∃ t : Fin T, ‖u t‖ ^ 2 ≤ 2 * Δ / (η * T) := by
  by_contra hnot
  push Not at hnot
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have hstrict : (T : ℝ) * (2 * Δ / (η * T)) < ∑ t : Fin T, ‖u t‖ ^ 2 := by
    calc (T : ℝ) * (2 * Δ / (η * T))
        = ∑ _t : Fin T, (2 * Δ / (η * T)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ < ∑ t : Fin T, ‖u t‖ ^ 2 :=
          Finset.sum_lt_sum_of_nonempty ⟨⟨0, hT⟩, Finset.mem_univ _⟩ fun t _ ↦ hnot t
  have hmul : (η / 2) * ((T : ℝ) * (2 * Δ / (η * T))) < (η / 2) * ∑ t : Fin T, ‖u t‖ ^ 2 :=
    mul_lt_mul_of_pos_left hstrict (by positivity)
  have halg : (η / 2) * ((T : ℝ) * (2 * Δ / (η * T))) = Δ := by
    field_simp [hη.ne', hT_pos.ne']
  linarith

/-- Iterate sequence of full-group gradient descent with step sizes `η : ℕ → ℝ` and
initialization `θ₀ : E`: `θ_{t+1} = θ_t - η t • fullAugmentedGrad (G := G) n loss x θ_t`. -/
def fullGroupGD {X G E : Type*} [Group G] [Fintype G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (n : ℕ) (loss : Fin n → X → E → ℝ) (x : Fin n → X) (η : ℕ → ℝ) (θ₀ : E) : ℕ → E :=
  Nat.rec θ₀ fun t θt ↦ θt - η t • fullAugmentedGrad (G := G) n loss x θt

/-- Defining formula for `fullGroupGD`. -/
theorem fullGroupGD_def {X G E : Type*} [Group G] [Fintype G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (n : ℕ) (loss : Fin n → X → E → ℝ) (x : Fin n → X) (η : ℕ → ℝ) (θ₀ : E) (t : ℕ) :
    fullGroupGD (G := G) n loss x η θ₀ t =
      Nat.rec θ₀ (fun k θk ↦ θk - η k • fullAugmentedGrad (G := G) n loss x θk) t := by rfl

/-- Initial iterate `fullGroupGD ... 0 = θ₀`. -/
@[simp, grind =]
theorem fullGroupGD_zero {X G E : Type*} [Group G] [Fintype G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (n : ℕ) (loss : Fin n → X → E → ℝ) (x : Fin n → X) (η : ℕ → ℝ) (θ₀ : E) :
    fullGroupGD (G := G) n loss x η θ₀ 0 = θ₀ := by rfl

/-- Recursive step `fullGroupGD ... (t + 1) = θ_t - η t • fullAugmentedGrad ... θ_t`. -/
@[simp, grind =]
theorem fullGroupGD_succ {X G E : Type*} [Group G] [Fintype G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (n : ℕ) (loss : Fin n → X → E → ℝ) (x : Fin n → X) (η : ℕ → ℝ) (θ₀ : E) (t : ℕ) :
    fullGroupGD (G := G) n loss x η θ₀ (t + 1) =
      fullGroupGD (G := G) n loss x η θ₀ t -
        η t • fullAugmentedGrad (G := G) n loss x (fullGroupGD (G := G) n loss x η θ₀ t) := by
  rfl

/-- Nonconvex stationarity convergence rate for full-group gradient descent with constant step
size `η = L⁻¹`: after `T > 0` iterations, some iterate `t : Fin T` satisfies
`‖fullAugmentedGrad (G := G) n loss x (θ t)‖ ^ 2 ≤ 2 * L * Δ_G / T`. -/
theorem fullGroupGD_convergence
    {X G E : Type*} [Group G] [Fintype G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {L Δ_G : ℝ} (hL : 0 < L) {T : ℕ} (hT : 0 < T)
    {n : ℕ} {loss : Fin n → X → E → ℝ} {x : Fin n → X} (θ₀ : E)
    (hsmooth : ∀ (i : Fin n) (g : G),
      TauCeti.HasLipschitzGrad L (loss i (g • x i)) (gradient (loss i (g • x i))))
    (hgap : ∀ θ : E,
      fullAugmentedRisk (G := G) n loss x θ₀ - Δ_G ≤ fullAugmentedRisk (G := G) n loss x θ) :
    ∃ t : Fin T,
      ‖fullAugmentedGrad (G := G) n loss x
        (fullGroupGD (G := G) n loss x (fun _ ↦ L⁻¹) θ₀ t)‖ ^ 2 ≤
      2 * L * Δ_G / T := by
  have hF := hasLipschitzGrad_fullAugmentedRisk (G := G) hL.le hsmooth
  have hsum := gd_sum_norm_sq_le (inv_nonneg.2 hL.le) (mul_inv_cancel₀ hL.ne').le
    (fullAugmentedRisk (G := G) n loss x) (fullAugmentedGrad (G := G) n loss x) hF
    (fullGroupGD (G := G) n loss x (fun _ ↦ L⁻¹) θ₀) θ₀
    (fullGroupGD_zero n loss x (fun _ ↦ L⁻¹) θ₀)
    (fullGroupGD_succ n loss x (fun _ ↦ L⁻¹) θ₀) hgap T
  obtain ⟨t, ht⟩ := exists_fin_sq_le_of_sum_le hT (inv_pos.2 hL)
    (fun k ↦ fullAugmentedGrad (G := G) n loss x
      (fullGroupGD (G := G) n loss x (fun _ ↦ L⁻¹) θ₀ k)) hsum
  refine ⟨t, ht.trans_eq ?_⟩
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  field_simp [hL.ne', hT_pos.ne']

/-- Infimum variant of `fullGroupGD_convergence` using the global optimality gap
`Δ_G = fullAugmentedRisk (G := G) n loss x θ₀ - sInf (Set.range (fullAugmentedRisk ...))`. -/
theorem fullGroupGD_convergence_sInf
    {X G E : Type*} [Group G] [Fintype G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {L : ℝ} (hL : 0 < L) {T : ℕ} (hT : 0 < T)
    {n : ℕ} {loss : Fin n → X → E → ℝ} {x : Fin n → X} (θ₀ : E)
    (hsmooth : ∀ (i : Fin n) (g : G),
      TauCeti.HasLipschitzGrad L (loss i (g • x i)) (gradient (loss i (g • x i))))
    (hbdd : BddBelow (Set.range (fullAugmentedRisk (G := G) n loss x))) :
    let Δ_G := fullAugmentedRisk (G := G) n loss x θ₀ -
      sInf (Set.range (fullAugmentedRisk (G := G) n loss x))
    ∃ t : Fin T,
      ‖fullAugmentedGrad (G := G) n loss x
        (fullGroupGD (G := G) n loss x (fun _ ↦ L⁻¹) θ₀ t)‖ ^ 2 ≤
      2 * L * Δ_G / T := by
  refine fullGroupGD_convergence hL hT θ₀ hsmooth fun θ ↦ ?_
  linarith [csInf_le hbdd ⟨θ, rfl⟩]

/-- Iteration complexity of full-group gradient descent: when `0 < ε`, `0 < T`, and
`2 * L * Δ_G / ε ^ 2 ≤ T`, full-group gradient descent reaches an `ε`-stationary point
within `T` iterations. -/
theorem fullGroupGD_complexity
    {X G E : Type*} [Group G] [Fintype G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {L Δ_G ε : ℝ} (hL : 0 < L) (hε : 0 < ε) {T : ℕ} (hT : 0 < T)
    {n : ℕ} {loss : Fin n → X → E → ℝ} {x : Fin n → X} (θ₀ : E)
    (hsmooth : ∀ (i : Fin n) (g : G),
      TauCeti.HasLipschitzGrad L (loss i (g • x i)) (gradient (loss i (g • x i))))
    (hgap : ∀ θ : E,
      fullAugmentedRisk (G := G) n loss x θ₀ - Δ_G ≤ fullAugmentedRisk (G := G) n loss x θ)
    (hT_ge : 2 * L * Δ_G / ε ^ 2 ≤ T) :
    ∃ t : Fin T,
      ‖fullAugmentedGrad (G := G) n loss x
        (fullGroupGD (G := G) n loss x (fun _ ↦ L⁻¹) θ₀ t)‖ ≤ ε := by
  obtain ⟨t, ht⟩ := fullGroupGD_convergence hL hT θ₀ hsmooth hgap
  refine ⟨t, ?_⟩
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have hε2 : (0 : ℝ) < ε ^ 2 := sq_pos_of_pos hε
  have hdiv_le : 2 * L * Δ_G / T ≤ ε ^ 2 := by
    rw [div_le_iff₀ hT_pos]
    rw [div_le_iff₀ hε2] at hT_ge
    linarith
  have hsq : ‖fullAugmentedGrad (G := G) n loss x
      (fullGroupGD (G := G) n loss x (fun _ ↦ L⁻¹) θ₀ t)‖ ^ 2 ≤ ε ^ 2 :=
    ht.trans hdiv_le
  nlinarith [norm_nonneg (fullAugmentedGrad (G := G) n loss x
    (fullGroupGD (G := G) n loss x (fun _ ↦ L⁻¹) θ₀ t))]

/-- Infimum variant of `fullGroupGD_complexity` using the global optimality gap
`Δ_G = fullAugmentedRisk (G := G) n loss x θ₀ - sInf (Set.range (fullAugmentedRisk ...))`. -/
theorem fullGroupGD_complexity_sInf
    {X G E : Type*} [Group G] [Fintype G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε) {T : ℕ} (hT : 0 < T)
    {n : ℕ} {loss : Fin n → X → E → ℝ} {x : Fin n → X} (θ₀ : E)
    (hsmooth : ∀ (i : Fin n) (g : G),
      TauCeti.HasLipschitzGrad L (loss i (g • x i)) (gradient (loss i (g • x i))))
    (hbdd : BddBelow (Set.range (fullAugmentedRisk (G := G) n loss x)))
    (hT_ge : 2 * L *
      (fullAugmentedRisk (G := G) n loss x θ₀ -
        sInf (Set.range (fullAugmentedRisk (G := G) n loss x))) / ε ^ 2 ≤ T) :
    ∃ t : Fin T,
      ‖fullAugmentedGrad (G := G) n loss x
        (fullGroupGD (G := G) n loss x (fun _ ↦ L⁻¹) θ₀ t)‖ ≤ ε := by
  refine fullGroupGD_complexity hL hε hT θ₀ hsmooth (fun θ ↦ ?_) hT_ge
  linarith [csInf_le hbdd ⟨θ, rfl⟩]

end FullGroupGD

/-! ### 2. Streaming Group-SGD Baseline -/

section StreamingGroupSGD

private def splitFinFun {α : Type*} (m : ℕ) (i : Fin (m + 1)) :
    (Fin (m + 1) → α) ≃ α × (Fin m → α) where
  toFun B := (B i, fun j ↦ B (i.succAbove j))
  invFun p := Fin.insertNth (α := fun _ ↦ α) i p.1 p.2
  left_inv B := by
    ext k
    rcases eq_or_ne k i with hki | hki
    · subst hki
      exact Fin.insertNth_apply_same (α := fun _ ↦ α) k (B k) _
    · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hki
      rw [← hj]
      exact Fin.insertNth_apply_succAbove (α := fun _ ↦ α) i (B i) _ j
  right_inv p := by
    ext x
    · exact Fin.insertNth_apply_same (α := fun _ ↦ α) i p.1 p.2
    · exact Fin.insertNth_apply_succAbove (α := fun _ ↦ α) i p.1 p.2 x

private lemma sum_pi_eval {G F : Type*} [Fintype G] [AddCommMonoid F] [Module ℝ F]
    (m : ℕ) (i : Fin (m + 1)) (φ : G → F) :
    ∑ B : Fin (m + 1) → G, φ (B i) =
      ((Fintype.card G ^ m : ℕ) : ℝ) • ∑ g : G, φ g := by
  calc ∑ B : Fin (m + 1) → G, φ (B i)
      = ∑ p : G × (Fin m → G), φ ((splitFinFun m i).symm p i) :=
        (Equiv.sum_comp (splitFinFun m i).symm (fun B ↦ φ (B i))).symm
    _ = ∑ p : G × (Fin m → G), φ p.1 := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [splitFinFun, Equiv.coe_fn_symm_mk, Fin.insertNth_apply_same]
    _ = ∑ g : G, ∑ _f : Fin m → G, φ g := Fintype.sum_prod_type _
    _ = ∑ g : G, ((Fintype.card G ^ m : ℕ) : ℝ) • φ g := by
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Nat.cast_smul_eq_nsmul ℝ]
    _ = ((Fintype.card G ^ m : ℕ) : ℝ) • ∑ g : G, φ g := (Finset.smul_sum).symm

private lemma sum_pi_inner_ne {G E : Type*} [Fintype G]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : ℕ) {j k : Fin (m + 1)} (hjk : j ≠ k) (v : G → E) (hv : ∑ g : G, v g = 0) :
    ∑ B : Fin (m + 1) → G, ⟪v (B j), v (B k)⟫_ℝ = 0 := by
  obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hjk.symm
  rw [← hj']
  calc ∑ B : Fin (m + 1) → G, ⟪v (B j), v (B (j.succAbove j'))⟫_ℝ
      = ∑ p : G × (Fin m → G),
          ⟪v ((splitFinFun m j).symm p j), v ((splitFinFun m j).symm p (j.succAbove j'))⟫_ℝ :=
        (Equiv.sum_comp (splitFinFun m j).symm _).symm
    _ = ∑ p : G × (Fin m → G), ⟪v p.1, v (p.2 j')⟫_ℝ := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [splitFinFun, Equiv.coe_fn_symm_mk, Fin.insertNth_apply_same,
          Fin.insertNth_apply_succAbove]
    _ = ∑ f : Fin m → G, ∑ g : G, ⟪v g, v (f j')⟫_ℝ := Fintype.sum_prod_type_right _
    _ = ∑ f : Fin m → G, ⟪∑ g : G, v g, v (f j')⟫_ℝ := by
        refine Finset.sum_congr rfl fun f _ ↦ (sum_inner Finset.univ v (v (f j'))).symm
    _ = 0 := by simp [hv]

private lemma integral_groupSampleMeasure {G F : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (b : ℕ) (φ : (Fin b → G) → F) :
    ∫ B, φ B ∂(Representation.groupSampleMeasure G b) =
      ((Fintype.card G : ℝ)⁻¹) ^ b • ∑ B : Fin b → G, φ B := by
  let _ := Representation.groupSampleMeasurableSpace G b
  let _ : MeasurableSpace G := ⊤
  have _ : MeasurableSingletonClass G := ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  have _ : MeasurableSingletonClass (Fin b → G) :=
    ⟨fun x ↦ Representation.measurableSet_of_groupSampleMeasurableSpace G b {x}⟩
  have _ : IsProbabilityMeasure (uniformOn (Set.univ : Set G)) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  rw [integral_fintype Integrable.of_finite, Finset.smul_sum]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  have hmeas : Representation.groupSampleMeasure G b {B} =
      ((Fintype.card G : ℝ≥0∞)⁻¹) ^ b := by
    rw [Representation.groupSampleMeasure_def, Measure.pi_singleton]
    simp [uniformOn_univ]
  have hreal : (Representation.groupSampleMeasure G b).real {B} =
      ((Fintype.card G : ℝ)⁻¹) ^ b := by
    rw [Measure.real, hmeas, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [hreal]

/-- Single-transformation empirical risk `g ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, loss i (g • x i) θ`. -/
def singleTransformRisk {X G E : Type*} [Monoid G] [MulAction G X]
    (n : ℕ) (loss : Fin n → X → E → ℝ) (x : Fin n → X) (g : G) (θ : E) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, loss i (g • x i) θ

/-- Defining formula for `singleTransformRisk`. -/
theorem singleTransformRisk_def {X G E : Type*} [Monoid G] [MulAction G X]
    (n : ℕ) (loss : Fin n → X → E → ℝ) (x : Fin n → X) (g : G) (θ : E) :
    singleTransformRisk n loss x g θ = (n : ℝ)⁻¹ * ∑ i : Fin n, loss i (g • x i) θ := by rfl

/-- Evaluation formula for `singleTransformRisk`. -/
@[simp, grind =]
theorem singleTransformRisk_apply {X G E : Type*} [Monoid G] [MulAction G X]
    (n : ℕ) (loss : Fin n → X → E → ℝ) (x : Fin n → X) (g : G) (θ : E) :
    singleTransformRisk n loss x g θ = (n : ℝ)⁻¹ * ∑ i : Fin n, loss i (g • x i) θ := by rfl

/-- Averaging `singleTransformRisk n loss x g θ` uniformly over all `g : G` recovers
`fullAugmentedRisk (G := G) n loss x θ`. -/
theorem singleTransformRisk_unbiased {X G E : Type*} [Group G] [Fintype G] [MulAction G X]
    (n : ℕ) (loss : Fin n → X → E → ℝ) (x : Fin n → X) (θ : E) :
    (Fintype.card G : ℝ)⁻¹ * ∑ g : G, singleTransformRisk n loss x g θ =
      fullAugmentedRisk (G := G) n loss x θ := by
  simp only [singleTransformRisk_apply, fullAugmentedRisk_apply]
  rw [← Finset.mul_sum, Finset.sum_comm]
  ring

/-- Gradient of the single-transformation empirical risk `singleTransformRisk n loss x g`. -/
def singleTransformGrad {X G E : Type*} [Monoid G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (n : ℕ) (loss : Fin n → X → E → ℝ) (x : Fin n → X) (g : G) : E → E :=
  gradient (singleTransformRisk n loss x g)

/-- Defining formula for `singleTransformGrad`. -/
theorem singleTransformGrad_def {X G E : Type*} [Monoid G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (n : ℕ) (loss : Fin n → X → E → ℝ) (x : Fin n → X) (g : G) :
    singleTransformGrad n loss x g = gradient (singleTransformRisk n loss x g) := by rfl

/-- Pointwise evaluation of `singleTransformGrad`. -/
@[simp, grind =]
theorem singleTransformGrad_apply {X G E : Type*} [Monoid G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (n : ℕ) (loss : Fin n → X → E → ℝ) (x : Fin n → X) (g : G) (θ : E) :
    singleTransformGrad n loss x g θ = gradient (singleTransformRisk n loss x g) θ := by rfl

/-- Sample-average formula for `singleTransformGrad n loss x g θ`. -/
theorem singleTransformGrad_eq {X G E : Type*} [Monoid G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {n : ℕ} {loss : Fin n → X → E → ℝ} {x : Fin n → X} {g : G} {θ : E}
    (hdiff : ∀ i : Fin n, DifferentiableAt ℝ (loss i (g • x i)) θ) :
    singleTransformGrad n loss x g θ =
      (n : ℝ)⁻¹ • ∑ i : Fin n, gradient (loss i (g • x i)) θ := by
  have hfun : singleTransformRisk n loss x g =
      fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, loss i (g • x i) y :=
    funext fun y ↦ singleTransformRisk_apply n loss x g y
  rw [singleTransformGrad_apply, hfun]
  exact PaperLib.Optimization.gradient_avg (fun i ↦ loss i (g • x i)) hdiff

/-- Averaging `singleTransformGrad n loss x g θ` uniformly over all `g : G` recovers
`fullAugmentedGrad (G := G) n loss x θ`. -/
theorem singleTransformGrad_unbiased {X G E : Type*} [Group G] [Fintype G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {n : ℕ} {loss : Fin n → X → E → ℝ} {x : Fin n → X} {θ : E}
    (hdiff : ∀ (i : Fin n) (g : G), DifferentiableAt ℝ (loss i (g • x i)) θ) :
    (Fintype.card G : ℝ)⁻¹ • ∑ g : G, singleTransformGrad n loss x g θ =
      fullAugmentedGrad (G := G) n loss x θ := by
  rw [fullAugmentedGrad_eq hdiff]
  simp_rw [singleTransformGrad_eq (fun i ↦ hdiff i _)]
  rw [← Finset.smul_sum, Finset.sum_comm, smul_comm, Finset.smul_sum]

/-- Mini-batch stochastic group gradient estimator over a batch `B : Fin b → G`:
`(b : ℝ)⁻¹ • ∑ j : Fin b, singleTransformGrad n loss x (B j) θ`. -/
def streamingBatchGrad {X G E : Type*} [Monoid G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (n : ℕ) (loss : Fin n → X → E → ℝ) (x : Fin n → X) {b : ℕ} (B : Fin b → G) (θ : E) : E :=
  (b : ℝ)⁻¹ • ∑ j : Fin b, singleTransformGrad n loss x (B j) θ

/-- Defining formula for `streamingBatchGrad`. -/
theorem streamingBatchGrad_def {X G E : Type*} [Monoid G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (n : ℕ) (loss : Fin n → X → E → ℝ) (x : Fin n → X) {b : ℕ} (B : Fin b → G) (θ : E) :
    streamingBatchGrad n loss x B θ =
      (b : ℝ)⁻¹ • ∑ j : Fin b, singleTransformGrad n loss x (B j) θ := by rfl

/-- Evaluation formula for `streamingBatchGrad`. -/
@[simp, grind =]
theorem streamingBatchGrad_apply {X G E : Type*} [Monoid G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (n : ℕ) (loss : Fin n → X → E → ℝ) (x : Fin n → X) {b : ℕ} (B : Fin b → G) (θ : E) :
    streamingBatchGrad n loss x B θ =
      (b : ℝ)⁻¹ • ∑ j : Fin b, singleTransformGrad n loss x (B j) θ := by rfl

/-- For a nonempty batch `0 < b`, `streamingBatchGrad n loss x B θ` coincides with the sparsely
augmented gradient `sparseAugmentedGrad n loss x B θ`. -/
theorem streamingBatchGrad_eq_sparseAugmentedGrad {X G E : Type*} [Monoid G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {n : ℕ} {loss : Fin n → X → E → ℝ} {x : Fin n → X} {b : ℕ} (hb : 0 < b)
    {B : Fin b → G} {θ : E}
    (hdiff : ∀ (i : Fin n) (j : Fin b), DifferentiableAt ℝ (loss i (B j • x i)) θ) :
    streamingBatchGrad n loss x B θ = sparseAugmentedGrad n loss x B θ := by
  have _ : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hb.ne'
  rw [streamingBatchGrad_apply, sparseAugmentedGrad_eq hdiff]
  simp_rw [singleTransformGrad_eq (fun i ↦ hdiff i _)]
  rw [← Finset.smul_sum, Finset.sum_comm, smul_comm, Finset.smul_sum]

/-- Unbiasedness of `streamingBatchGrad` under `Representation.groupSampleMeasure G b` for
`0 < b`. -/
theorem streamingBatchGrad_unbiased {X G E : Type*} [Group G] [Fintype G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {n : ℕ} {loss : Fin n → X → E → ℝ} {x : Fin n → X} {b : ℕ} (hb : 0 < b) (θ : E)
    (hdiff : ∀ (i : Fin n) (g : G), DifferentiableAt ℝ (loss i (g • x i)) θ) :
    ∫ B, streamingBatchGrad n loss x B θ ∂(Representation.groupSampleMeasure G b) =
      fullAugmentedGrad (G := G) n loss x θ := by
  obtain ⟨b', hb_eq⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  subst hb_eq
  change ∫ B : Fin (b' + 1) → G, streamingBatchGrad n loss x B θ
      ∂(Representation.groupSampleMeasure G (b' + 1)) =
    fullAugmentedGrad (G := G) n loss x θ
  rw [integral_groupSampleMeasure]
  simp_rw [streamingBatchGrad_apply]
  rw [← Finset.smul_sum, Finset.sum_comm]
  simp_rw [sum_pi_eval b' _ (fun g : G ↦ singleTransformGrad n loss x g θ)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
  have hG : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hb' : ((b' + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero b')
  have hcoef : ((Fintype.card G : ℝ)⁻¹) ^ (b' + 1) * ((b' + 1 : ℕ) : ℝ)⁻¹ *
      ((b' + 1 : ℕ) : ℝ) * ((Fintype.card G ^ b' : ℕ) : ℝ) =
      (Fintype.card G : ℝ)⁻¹ := by
    rw [Nat.cast_pow, pow_succ']
    calc ((Fintype.card G : ℝ)⁻¹ * ((Fintype.card G : ℝ)⁻¹) ^ b') *
           ((b' + 1 : ℕ) : ℝ)⁻¹ * ((b' + 1 : ℕ) : ℝ) * (Fintype.card G : ℝ) ^ b'
        = (Fintype.card G : ℝ)⁻¹ *
            ((((Fintype.card G : ℝ)⁻¹) ^ b' * (Fintype.card G : ℝ) ^ b') *
              (((b' + 1 : ℕ) : ℝ)⁻¹ * ((b' + 1 : ℕ) : ℝ))) := by ring
      _ = (Fintype.card G : ℝ)⁻¹ * (1 * 1) := by
            rw [← mul_pow, inv_mul_cancel₀ hG, one_pow, inv_mul_cancel₀ hb']
      _ = (Fintype.card G : ℝ)⁻¹ := by ring
  rw [smul_smul, smul_smul, smul_smul, hcoef, singleTransformGrad_unbiased hdiff]

/-- Batch-size variance reduction bound for `streamingBatchGrad` under
`Representation.groupSampleMeasure G b`: when `0 < b`, differentiability holds, and the single-draw
gradient variance is at most `σ_G ^ 2`, the batch estimator variance is at most `σ_G ^ 2 / b`. -/
theorem streamingBatchGrad_variance_le {X G E : Type*} [Group G] [Fintype G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {n : ℕ} {loss : Fin n → X → E → ℝ} {x : Fin n → X} {b : ℕ} (hb : 0 < b)
    (θ : E) {σ_G : ℝ}
    (hdiff : ∀ (i : Fin n) (g : G), DifferentiableAt ℝ (loss i (g • x i)) θ)
    (hvar : (Fintype.card G : ℝ)⁻¹ * ∑ g : G,
      ‖singleTransformGrad n loss x g θ - fullAugmentedGrad (G := G) n loss x θ‖ ^ 2 ≤ σ_G ^ 2) :
    ∫ B, ‖streamingBatchGrad n loss x B θ - fullAugmentedGrad (G := G) n loss x θ‖ ^ 2
        ∂(Representation.groupSampleMeasure G b) ≤
      σ_G ^ 2 / b := by
  obtain ⟨b', hb_eq⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  subst hb_eq
  change ∫ B : Fin (b' + 1) → G,
      ‖streamingBatchGrad n loss x B θ - fullAugmentedGrad (G := G) n loss x θ‖ ^ 2
      ∂(Representation.groupSampleMeasure G (b' + 1)) ≤
    σ_G ^ 2 / ((b' + 1 : ℕ) : ℝ)
  set gfull : E := fullAugmentedGrad (G := G) n loss x θ
  set v : G → E := fun g ↦ singleTransformGrad n loss x g θ - gfull
  have hv_sum : ∑ g : G, v g = 0 := by
    have hG : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ]
    have hunb : (Fintype.card G : ℝ)⁻¹ • ∑ g : G, singleTransformGrad n loss x g θ = gfull :=
      singleTransformGrad_unbiased hdiff
    have heq : ∑ g : G, singleTransformGrad n loss x g θ = (Fintype.card G : ℝ) • gfull := by
      rw [← hunb, smul_smul, mul_inv_cancel₀ hG, one_smul]
    rw [heq, sub_self]
  have hb' : ((b' + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero b')
  have hdiff_B : ∀ B : Fin (b' + 1) → G,
      streamingBatchGrad n loss x B θ - gfull =
        ((b' + 1 : ℕ) : ℝ)⁻¹ • ∑ j : Fin (b' + 1), v (B j) := by
    intro B
    rw [streamingBatchGrad_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, inv_mul_cancel₀ hb',
      one_smul]
  have hnorm_B : ∀ B : Fin (b' + 1) → G,
      ‖streamingBatchGrad n loss x B θ - gfull‖ ^ 2 =
        (((b' + 1 : ℕ) : ℝ)⁻¹) ^ 2 *
          ∑ j : Fin (b' + 1), ∑ k : Fin (b' + 1), ⟪v (B j), v (B k)⟫_ℝ := by
    intro B
    rw [hdiff_B B, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)), mul_pow,
      ← real_inner_self_eq_norm_sq, sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ inner_sum Finset.univ (fun k ↦ v (B k)) (v (B j))
  have hinner_sum : (∑ j : Fin (b' + 1), ∑ B : Fin (b' + 1) → G,
        ∑ k : Fin (b' + 1), ⟪v (B j), v (B k)⟫_ℝ) =
      ((b' + 1 : ℕ) : ℝ) * ((Fintype.card G ^ b' : ℕ) : ℝ) * ∑ g : G, ‖v g‖ ^ 2 := by
    have hswap : ∀ j : Fin (b' + 1),
        (∑ B : Fin (b' + 1) → G, ∑ k : Fin (b' + 1), ⟪v (B j), v (B k)⟫_ℝ) =
          ∑ k : Fin (b' + 1), ∑ B : Fin (b' + 1) → G, ⟪v (B j), v (B k)⟫_ℝ :=
      fun _ ↦ Finset.sum_comm
    simp_rw [hswap]
    have hdiag : ∀ j k : Fin (b' + 1),
        (∑ B : Fin (b' + 1) → G, ⟪v (B j), v (B k)⟫_ℝ) =
          if j = k then ((Fintype.card G ^ b' : ℕ) : ℝ) * ∑ g : G, ‖v g‖ ^ 2 else 0 := by
      intro j k
      split_ifs with hjk
      · subst hjk
        simp_rw [real_inner_self_eq_norm_sq]
        have heval := sum_pi_eval b' j (fun g : G ↦ ‖v g‖ ^ 2)
        rwa [smul_eq_mul] at heval
      · exact sum_pi_inner_ne b' hjk v hv_sum
    simp_rw [hdiag, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  rw [integral_groupSampleMeasure]
  simp only [smul_eq_mul, hnorm_B]
  rw [← Finset.mul_sum, Finset.sum_comm, hinner_sum]
  have hG : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have halg : ((Fintype.card G : ℝ)⁻¹) ^ (b' + 1) *
      ((((b' + 1 : ℕ) : ℝ)⁻¹) ^ 2 *
        (((b' + 1 : ℕ) : ℝ) * ((Fintype.card G ^ b' : ℕ) : ℝ) * ∑ g : G, ‖v g‖ ^ 2)) =
      ((Fintype.card G : ℝ)⁻¹ * ∑ g : G, ‖v g‖ ^ 2) / ((b' + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_pow, pow_succ']
    calc ((Fintype.card G : ℝ)⁻¹ * ((Fintype.card G : ℝ)⁻¹) ^ b') *
           ((((b' + 1 : ℕ) : ℝ)⁻¹) ^ 2 *
             (((b' + 1 : ℕ) : ℝ) * (Fintype.card G : ℝ) ^ b' * ∑ g : G, ‖v g‖ ^ 2))
        = (((Fintype.card G : ℝ)⁻¹) ^ b' * (Fintype.card G : ℝ) ^ b') *
            ((((b' + 1 : ℕ) : ℝ)⁻¹ * ((b' + 1 : ℕ) : ℝ)) *
              (((Fintype.card G : ℝ)⁻¹ * ∑ g : G, ‖v g‖ ^ 2) / ((b' + 1 : ℕ) : ℝ))) := by
            rw [div_eq_mul_inv]
            ring
      _ = 1 * (1 * (((Fintype.card G : ℝ)⁻¹ * ∑ g : G, ‖v g‖ ^ 2) / ((b' + 1 : ℕ) : ℝ))) := by
            rw [← mul_pow, inv_mul_cancel₀ hG, one_pow, inv_mul_cancel₀ hb']
      _ = ((Fintype.card G : ℝ)⁻¹ * ∑ g : G, ‖v g‖ ^ 2) / ((b' + 1 : ℕ) : ℝ) := by ring
  rw [halg]
  exact div_le_div_of_nonneg_right hvar (Nat.cast_nonneg _)

/-- Iterate sequence of streaming group-SGD with step sizes `η : ℕ → ℝ`, initialization `θ₀ : E`,
and per-iteration transformation batches `ξ : ℕ → Fin b → G`:
`θ_{t+1} = θ_t - η t • streamingBatchGrad n loss x (ξ t) θ_t`. -/
def streamingGroupSGD {X G E : Type*} [Monoid G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (n : ℕ) (loss : Fin n → X → E → ℝ) (x : Fin n → X) (η : ℕ → ℝ) (θ₀ : E)
    {b : ℕ} (ξ : ℕ → Fin b → G) : ℕ → E :=
  Nat.rec θ₀ fun t θt ↦ θt - η t • streamingBatchGrad n loss x (ξ t) θt

/-- Defining formula for `streamingGroupSGD`. -/
theorem streamingGroupSGD_def {X G E : Type*} [Monoid G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (n : ℕ) (loss : Fin n → X → E → ℝ) (x : Fin n → X) (η : ℕ → ℝ) (θ₀ : E)
    {b : ℕ} (ξ : ℕ → Fin b → G) (t : ℕ) :
    streamingGroupSGD n loss x η θ₀ ξ t =
      Nat.rec θ₀ (fun k θk ↦ θk - η k • streamingBatchGrad n loss x (ξ k) θk) t := by rfl

/-- Initial iterate `streamingGroupSGD ... 0 = θ₀`. -/
@[simp, grind =]
theorem streamingGroupSGD_zero {X G E : Type*} [Monoid G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (n : ℕ) (loss : Fin n → X → E → ℝ) (x : Fin n → X) (η : ℕ → ℝ) (θ₀ : E)
    {b : ℕ} (ξ : ℕ → Fin b → G) :
    streamingGroupSGD n loss x η θ₀ ξ 0 = θ₀ := by rfl

/-- Recursive step `streamingGroupSGD ... (t + 1) = θ_t - η t • streamingBatchGrad ...`. -/
@[simp, grind =]
theorem streamingGroupSGD_succ {X G E : Type*} [Monoid G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (n : ℕ) (loss : Fin n → X → E → ℝ) (x : Fin n → X) (η : ℕ → ℝ) (θ₀ : E)
    {b : ℕ} (ξ : ℕ → Fin b → G) (t : ℕ) :
    streamingGroupSGD n loss x η θ₀ ξ (t + 1) =
      streamingGroupSGD n loss x η θ₀ ξ t -
        η t • streamingBatchGrad n loss x (ξ t) (streamingGroupSGD n loss x η θ₀ ξ t) := by rfl

/-- For a nonempty batch `0 < b` and differentiable batch losses at iterate `t`, the streaming
group-SGD update equals a gradient step along `sparseAugmentedGrad n loss x (ξ t)`. -/
theorem streamingGroupSGD_succ_eq_sparseAugmentedGrad
    {X G E : Type*} [Monoid G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (n : ℕ) (loss : Fin n → X → E → ℝ) (x : Fin n → X) (η : ℕ → ℝ) (θ₀ : E)
    {b : ℕ} (hb : 0 < b) (ξ : ℕ → Fin b → G) (t : ℕ)
    (hdiff : ∀ (i : Fin n) (j : Fin b),
      DifferentiableAt ℝ (loss i (ξ t j • x i)) (streamingGroupSGD n loss x η θ₀ ξ t)) :
    streamingGroupSGD n loss x η θ₀ ξ (t + 1) =
      streamingGroupSGD n loss x η θ₀ ξ t -
        η t • sparseAugmentedGrad n loss x (ξ t) (streamingGroupSGD n loss x η θ₀ ξ t) := by
  rw [streamingGroupSGD_succ, streamingBatchGrad_eq_sparseAugmentedGrad hb hdiff]

private lemma streamingGroupSGD_eq_of_lt {X G E : Type*} [Monoid G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (n : ℕ) (loss : Fin n → X → E → ℝ) (x : Fin n → X) (η : ℕ → ℝ) (θ₀ : E)
    {b : ℕ} {ξ₁ ξ₂ : ℕ → Fin b → G} {t : ℕ} (h : ∀ s < t, ξ₁ s = ξ₂ s) :
    streamingGroupSGD n loss x η θ₀ ξ₁ t = streamingGroupSGD n loss x η θ₀ ξ₂ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [streamingGroupSGD_succ, streamingGroupSGD_succ,
      ih (fun s hs ↦ h s (Nat.lt_succ_of_lt hs)), h t (Nat.lt_succ_self t)]

/-- Product σ-algebra on `(Fin T → Fin b → G) × Fin T` for `T` streaming batches of size `b`
together with a uniformly chosen output iteration index in `Fin T`. -/
@[instance_reducible, expose]
def streamingGroupSGDMeasurableSpace (G : Type*) (T b : ℕ) :
    MeasurableSpace ((Fin T → Fin b → G) × Fin T) :=
  @Prod.instMeasurableSpace (Fin T → Fin b → G) (Fin T)
    (@MeasurableSpace.pi (Fin T) (fun _ ↦ Fin b → G)
      (fun _ ↦ Representation.groupSampleMeasurableSpace G b))
    ⊤

/-- Product probability measure on `(Fin T → Fin b → G) × Fin T` pairing `T` i.i.d. uniform
batches from `Representation.groupSampleMeasure G b` with the uniform distribution on `Fin T`. -/
def streamingGroupSGDMeasure (G : Type*) (T b : ℕ) :
    @Measure ((Fin T → Fin b → G) × Fin T) (streamingGroupSGDMeasurableSpace G T b) :=
  @Measure.prod (Fin T → Fin b → G) (Fin T)
    (@MeasurableSpace.pi (Fin T) (fun _ ↦ Fin b → G)
      (fun _ ↦ Representation.groupSampleMeasurableSpace G b))
    ⊤
    (@Measure.pi (Fin T) (fun _ ↦ Fin b → G) _
      (fun _ ↦ Representation.groupSampleMeasurableSpace G b)
      (fun _ ↦ Representation.groupSampleMeasure G b))
    (@uniformOn (Fin T) ⊤ Set.univ)

/-- Definitional unfolding of `streamingGroupSGDMeasure`. -/
theorem streamingGroupSGDMeasure_def (G : Type*) (T b : ℕ) :
    streamingGroupSGDMeasure G T b =
      @Measure.prod (Fin T → Fin b → G) (Fin T)
        (@MeasurableSpace.pi (Fin T) (fun _ ↦ Fin b → G)
          (fun _ ↦ Representation.groupSampleMeasurableSpace G b))
        ⊤
        (@Measure.pi (Fin T) (fun _ ↦ Fin b → G) _
          (fun _ ↦ Representation.groupSampleMeasurableSpace G b)
          (fun _ ↦ Representation.groupSampleMeasure G b))
        (@uniformOn (Fin T) ⊤ Set.univ) := by rfl

/-- For any nonempty finite type `G` and positive horizon `T` (`[NeZero T]`),
`streamingGroupSGDMeasure G T b` is a probability measure. -/
theorem isProbabilityMeasure_streamingGroupSGDMeasure (G : Type*) [Nonempty G] [Finite G]
    (T b : ℕ) [NeZero T] :
    IsProbabilityMeasure (streamingGroupSGDMeasure G T b) := by
  let instPiMS : ∀ _ : Fin T, MeasurableSpace (Fin b → G) :=
    fun _ ↦ Representation.groupSampleMeasurableSpace G b
  let instFinT : MeasurableSpace (Fin T) := ⊤
  have instProbB : ∀ _ : Fin T, IsProbabilityMeasure (Representation.groupSampleMeasure G b) :=
    fun _ ↦ Representation.isProbabilityMeasure_groupSampleMeasure G b
  have instProbPi : IsProbabilityMeasure (@Measure.pi (Fin T) (fun _ ↦ Fin b → G) _ instPiMS
      fun _ ↦ Representation.groupSampleMeasure G b) :=
    @Measure.pi.instIsProbabilityMeasure (Fin T) (fun _ ↦ Fin b → G) _ instPiMS
      (fun _ ↦ Representation.groupSampleMeasure G b) instProbB
  have instProbT : IsProbabilityMeasure (@uniformOn (Fin T) instFinT Set.univ) :=
    @isProbabilityMeasure_uniformOn (Fin T) instFinT _ Set.univ Set.finite_univ Set.univ_nonempty
  rw [streamingGroupSGDMeasure_def]
  exact @Measure.prod.instIsProbabilityMeasure (Fin T → Fin b → G) (Fin T)
    (@MeasurableSpace.pi (Fin T) (fun _ ↦ Fin b → G) instPiMS) instFinT _ _ instProbPi instProbT

private lemma integral_streamingGroupSGDMeasure {G : Type*} [Group G] [Fintype G]
    {T : ℕ} (hT : 0 < T) (b : ℕ) (f : (Fin T → Fin b → G) × Fin T → ℝ) :
    ∫ ω, f ω ∂(streamingGroupSGDMeasure G T b) =
      (T : ℝ)⁻¹ * ∑ t : Fin T, ((Fintype.card G : ℝ)⁻¹) ^ (T * b) *
        ∑ ξ : Fin T → Fin b → G, f (ξ, t) := by
  let instProd := streamingGroupSGDMeasurableSpace G T b
  let instPiMS : ∀ _ : Fin T, MeasurableSpace (Fin b → G) :=
    fun _ ↦ Representation.groupSampleMeasurableSpace G b
  let instFinT : MeasurableSpace (Fin T) := ⊤
  let instG : MeasurableSpace G := ⊤
  have _ : NeZero T := ⟨hT.ne'⟩
  have _ : MeasurableSingletonClass G := ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  have _ : ∀ _ : Fin T, MeasurableSingletonClass (Fin b → G) :=
    fun _ ↦ ⟨fun x ↦ Representation.measurableSet_of_groupSampleMeasurableSpace G b {x}⟩
  have _ : @MeasurableSingletonClass (Fin T → Fin b → G)
      (@MeasurableSpace.pi (Fin T) (fun _ ↦ Fin b → G) instPiMS) := by
    refine ⟨fun ξ ↦ ?_⟩
    have hpi : ({ξ} : Set (Fin T → Fin b → G)) =
        Set.pi Set.univ fun s : Fin T ↦ ({ξ s} : Set (Fin b → G)) := by
      ext y
      simp [funext_iff]
    rw [hpi]
    exact @MeasurableSet.univ_pi (Fin T) (fun _ ↦ Fin b → G) instPiMS _ _
      fun s ↦ Representation.measurableSet_of_groupSampleMeasurableSpace G b {ξ s}
  have _ : @MeasurableSingletonClass (Fin T) instFinT :=
    ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  have instProbB : ∀ _ : Fin T, IsProbabilityMeasure (Representation.groupSampleMeasure G b) :=
    fun _ ↦ Representation.isProbabilityMeasure_groupSampleMeasure G b
  have instProbPi : IsProbabilityMeasure (@Measure.pi (Fin T) (fun _ ↦ Fin b → G) _ instPiMS
      fun _ ↦ Representation.groupSampleMeasure G b) :=
    @Measure.pi.instIsProbabilityMeasure (Fin T) (fun _ ↦ Fin b → G) _ instPiMS
      (fun _ ↦ Representation.groupSampleMeasure G b) instProbB
  have instProbT : IsProbabilityMeasure (@uniformOn (Fin T) instFinT Set.univ) :=
    @isProbabilityMeasure_uniformOn (Fin T) instFinT _ Set.univ Set.finite_univ Set.univ_nonempty
  let μT : @Measure (Fin T → Fin b → G)
      (@MeasurableSpace.pi (Fin T) (fun _ ↦ Fin b → G) instPiMS) :=
    @Measure.pi (Fin T) (fun _ ↦ Fin b → G) _ instPiMS
      fun _ ↦ Representation.groupSampleMeasure G b
  let νT : @Measure (Fin T) instFinT := @uniformOn (Fin T) instFinT Set.univ
  have hint_prod : @MeasureTheory.integral ((Fin T → Fin b → G) × Fin T) ℝ _ _ instProd
      (streamingGroupSGDMeasure G T b) f =
      @MeasureTheory.integral (Fin T → Fin b → G) ℝ _ _
        (@MeasurableSpace.pi (Fin T) (fun _ ↦ Fin b → G) instPiMS) μT
        (fun ξ ↦ @MeasureTheory.integral (Fin T) ℝ _ _ instFinT νT (fun t ↦ f (ξ, t))) := by
    rw [streamingGroupSGDMeasure_def]
    have _ : IsFiniteMeasure (μT.prod νT) :=
      @Measure.prod.instIsFiniteMeasure _ _
        (@MeasurableSpace.pi (Fin T) (fun _ ↦ Fin b → G) instPiMS) instFinT μT νT _ _
    exact MeasureTheory.integral_prod (μ := μT) (ν := νT) f
      (Integrable.of_finite (μ := μT.prod νT) (f := f))
  have hint_t : ∀ ξ : Fin T → Fin b → G,
      @MeasureTheory.integral (Fin T) ℝ _ _ instFinT νT (fun t ↦ f (ξ, t)) =
        (T : ℝ)⁻¹ * ∑ t : Fin T, f (ξ, t) := by
    intro ξ
    rw [integral_fintype (μ := νT) (f := fun t ↦ f (ξ, t))
      (Integrable.of_finite (μ := νT) (f := fun t ↦ f (ξ, t)))]
    simp only [νT, smul_eq_mul, Measure.real, uniformOn_univ, Fintype.card_fin,
      @Measure.count_singleton (Fin T) instFinT _ _, one_div, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
    rw [Finset.mul_sum]
  simp_rw [hint_t] at hint_prod
  rw [hint_prod]
  rw [integral_fintype (μ := μT) (f := fun ξ ↦ (T : ℝ)⁻¹ * ∑ t : Fin T, f (ξ, t))
    (Integrable.of_finite (μ := μT) (f := fun ξ ↦ (T : ℝ)⁻¹ * ∑ t : Fin T, f (ξ, t)))]
  have hreal : ∀ ξ : Fin T → Fin b → G,
      (@Measure.real (Fin T → Fin b → G)
        (@MeasurableSpace.pi (Fin T) (fun _ ↦ Fin b → G) instPiMS) μT {ξ}) =
        ((Fintype.card G : ℝ)⁻¹) ^ (T * b) := by
    intro ξ
    have hmeas : μT {ξ} = ((Fintype.card G : ℝ≥0∞)⁻¹) ^ (T * b) := by
      dsimp only [μT]
      rw [@Measure.pi_singleton (Fin T) (fun _ ↦ Fin b → G) _ instPiMS
        (fun _ ↦ Representation.groupSampleMeasure G b) _ ξ]
      have hsub : ∀ s : Fin T, Representation.groupSampleMeasure G b {ξ s} =
          ((Fintype.card G : ℝ≥0∞)⁻¹) ^ b := by
        intro s
        rw [Representation.groupSampleMeasure_def, Measure.pi_singleton]
        simp [uniformOn_univ]
      simp_rw [hsub, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm b T]
    rw [Measure.real, hmeas, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp_rw [smul_eq_mul, hreal]
  calc ∑ ξ : Fin T → Fin b → G,
        ((Fintype.card G : ℝ)⁻¹) ^ (T * b) * ((T : ℝ)⁻¹ * ∑ t : Fin T, f (ξ, t))
      = ∑ ξ : Fin T → Fin b → G, ∑ t : Fin T,
          (T : ℝ)⁻¹ * (((Fintype.card G : ℝ)⁻¹) ^ (T * b) * f (ξ, t)) := by
        refine Finset.sum_congr rfl fun ξ _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        ring
    _ = ∑ t : Fin T, ∑ ξ : Fin T → Fin b → G,
          (T : ℝ)⁻¹ * (((Fintype.card G : ℝ)⁻¹) ^ (T * b) * f (ξ, t)) := Finset.sum_comm
    _ = (T : ℝ)⁻¹ * ∑ t : Fin T, ((Fintype.card G : ℝ)⁻¹) ^ (T * b) *
          ∑ ξ : Fin T → Fin b → G, f (ξ, t) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_assoc]

private lemma streamingGroupSGD_step_descent {X G E : Type*} [Group G] [Fintype G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {L η σ_G : ℝ} (hL : 0 < L) (hη : 0 < η) (hηL : η ≤ 1 / L) {b : ℕ} (hb : 0 < b)
    (n : ℕ) (loss : Fin n → X → E → ℝ) (x : Fin n → X)
    (hsmooth : ∀ (i : Fin n) (g : G),
      TauCeti.HasLipschitzGrad L (loss i (g • x i)) (gradient (loss i (g • x i))))
    (hvar : ∀ θ : E, (Fintype.card G : ℝ)⁻¹ * ∑ g : G,
      ‖singleTransformGrad n loss x g θ - fullAugmentedGrad (G := G) n loss x θ‖ ^ 2 ≤ σ_G ^ 2)
    (θ : E) :
    ((Fintype.card G : ℝ)⁻¹) ^ b * ∑ B : Fin b → G,
        fullAugmentedRisk (G := G) n loss x (θ - η • streamingBatchGrad n loss x B θ) ≤
      fullAugmentedRisk (G := G) n loss x θ -
        (η / 2) * ‖fullAugmentedGrad (G := G) n loss x θ‖ ^ 2 +
        L * η ^ 2 * σ_G ^ 2 / (2 * b) := by
  have hR := hasLipschitzGrad_fullAugmentedRisk (G := G) hL.le hsmooth
  have hdiff : ∀ (i : Fin n) (g : G), ∀ y : E, DifferentiableAt ℝ (loss i (g • x i)) y :=
    fun i g y ↦ (hsmooth i g).hasFDerivAt y |>.differentiableAt
  let gfull : E := fullAugmentedGrad (G := G) n loss x θ
  let d : (Fin b → G) → E := fun B ↦ streamingBatchGrad n loss x B θ
  let c : ℝ := ((Fintype.card G : ℝ)⁻¹) ^ b
  have hc_nn : 0 ≤ c := by positivity
  have hpt : ∀ B : Fin b → G,
      fullAugmentedRisk (G := G) n loss x (θ - η • d B) ≤
        fullAugmentedRisk (G := G) n loss x θ - η * ‖gfull‖ ^ 2 -
          η * ⟪gfull, d B - gfull⟫_ℝ +
          (L / 2) * η ^ 2 * (‖gfull‖ ^ 2 + 2 * ⟪gfull, d B - gfull⟫_ℝ + ‖d B - gfull‖ ^ 2) := by
    intro B
    have hdesc := PaperLib.Optimization.HasLipschitzGrad.apply_sub_smul_le hR θ (d B) η
    have hid1 : ⟪gfull, d B⟫_ℝ = ‖gfull‖ ^ 2 + ⟪gfull, d B - gfull⟫_ℝ := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
      ring
    have hid2 : ‖d B‖ ^ 2 =
        ‖gfull‖ ^ 2 + 2 * ⟪gfull, d B - gfull⟫_ℝ + ‖d B - gfull‖ ^ 2 := by
      have hsub : d B = gfull + (d B - gfull) := by abel
      conv_lhs => rw [hsub, norm_add_sq_real]
    rw [hid1, hid2] at hdesc
    linarith
  have hzero_cross : c * ∑ B : Fin b → G, ⟪gfull, d B - gfull⟫_ℝ = 0 := by
    have hunb := streamingBatchGrad_unbiased hb θ (fun i g ↦ hdiff i g θ)
    rw [integral_groupSampleMeasure] at hunb
    have hG : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    have hsum_d : ∑ B : Fin b → G, d B = (Fintype.card G : ℝ) ^ b • gfull := by
      have h1 : c • ∑ B : Fin b → G, d B = gfull := hunb
      calc ∑ B : Fin b → G, d B
          = ((Fintype.card G : ℝ) ^ b * c) • ∑ B : Fin b → G, d B := by
            dsimp only [c]
            rw [← mul_pow, mul_inv_cancel₀ hG, one_pow, one_smul]
        _ = (Fintype.card G : ℝ) ^ b • gfull := by rw [← smul_smul, h1]
    have hsum_sub : ∑ B : Fin b → G, (d B - gfull) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_d, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow, sub_self]
    rw [← inner_sum, hsum_sub, inner_zero_right, mul_zero]
  have hvar_B : c * ∑ B : Fin b → G, ‖d B - gfull‖ ^ 2 ≤ σ_G ^ 2 / b := by
    have hv := streamingBatchGrad_variance_le hb θ (fun i g ↦ hdiff i g θ) (hvar θ)
    rwa [integral_groupSampleMeasure, smul_eq_mul] at hv
  have hconst_avg : c * ∑ _B : Fin b → G,
      (fullAugmentedRisk (G := G) n loss x θ - η * ‖gfull‖ ^ 2 +
        (L / 2) * η ^ 2 * ‖gfull‖ ^ 2) =
      fullAugmentedRisk (G := G) n loss x θ - η * (1 - L * η / 2) * ‖gfull‖ ^ 2 := by
    have hG : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    dsimp only [c]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hG, one_pow, one_mul]
    ring
  have hsum_pt : ∑ B : Fin b → G, fullAugmentedRisk (G := G) n loss x (θ - η • d B) ≤
      ∑ B : Fin b → G, (fullAugmentedRisk (G := G) n loss x θ - η * ‖gfull‖ ^ 2 -
        η * ⟪gfull, d B - gfull⟫_ℝ +
        (L / 2) * η ^ 2 * (‖gfull‖ ^ 2 + 2 * ⟪gfull, d B - gfull⟫_ℝ + ‖d B - gfull‖ ^ 2)) :=
    Finset.sum_le_sum fun B _ ↦ hpt B
  have hsplit : ∑ B : Fin b → G, (fullAugmentedRisk (G := G) n loss x θ - η * ‖gfull‖ ^ 2 -
        η * ⟪gfull, d B - gfull⟫_ℝ +
        (L / 2) * η ^ 2 * (‖gfull‖ ^ 2 + 2 * ⟪gfull, d B - gfull⟫_ℝ + ‖d B - gfull‖ ^ 2)) =
      (∑ _B : Fin b → G, (fullAugmentedRisk (G := G) n loss x θ - η * ‖gfull‖ ^ 2 +
        (L / 2) * η ^ 2 * ‖gfull‖ ^ 2)) +
      (L * η ^ 2 - η) * (∑ B : Fin b → G, ⟪gfull, d B - gfull⟫_ℝ) +
      (L / 2) * η ^ 2 * (∑ B : Fin b → G, ‖d B - gfull‖ ^ 2) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    ring
  have hsum_le : c * ∑ B : Fin b → G, fullAugmentedRisk (G := G) n loss x (θ - η • d B) ≤
      fullAugmentedRisk (G := G) n loss x θ - η * (1 - L * η / 2) * ‖gfull‖ ^ 2 +
        (L / 2) * η ^ 2 * (σ_G ^ 2 / b) := by
    calc c * ∑ B : Fin b → G, fullAugmentedRisk (G := G) n loss x (θ - η • d B)
        ≤ c * ((∑ _B : Fin b → G, (fullAugmentedRisk (G := G) n loss x θ - η * ‖gfull‖ ^ 2 +
              (L / 2) * η ^ 2 * ‖gfull‖ ^ 2)) +
            (L * η ^ 2 - η) * (∑ B : Fin b → G, ⟪gfull, d B - gfull⟫_ℝ) +
            (L / 2) * η ^ 2 * (∑ B : Fin b → G, ‖d B - gfull‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (hsum_pt.trans_eq hsplit) hc_nn
      _ = (c * ∑ _B : Fin b → G, (fullAugmentedRisk (G := G) n loss x θ - η * ‖gfull‖ ^ 2 +
              (L / 2) * η ^ 2 * ‖gfull‖ ^ 2)) +
            (L * η ^ 2 - η) * (c * ∑ B : Fin b → G, ⟪gfull, d B - gfull⟫_ℝ) +
            (L / 2) * η ^ 2 * (c * ∑ B : Fin b → G, ‖d B - gfull‖ ^ 2) := by ring
      _ ≤ (fullAugmentedRisk (G := G) n loss x θ - η * (1 - L * η / 2) * ‖gfull‖ ^ 2) +
            (L * η ^ 2 - η) * 0 + (L / 2) * η ^ 2 * (σ_G ^ 2 / b) := by
          rw [hconst_avg, hzero_cross]
          gcongr
      _ = fullAugmentedRisk (G := G) n loss x θ - η * (1 - L * η / 2) * ‖gfull‖ ^ 2 +
            (L / 2) * η ^ 2 * (σ_G ^ 2 / b) := by ring
  have hLη : L * η ≤ 1 := (le_div_iff₀' hL).1 hηL
  have hquad_le : -(η * (1 - L * η / 2) * ‖gfull‖ ^ 2) ≤ -((η / 2) * ‖gfull‖ ^ 2) := by
    have hhalf : 1 / 2 ≤ 1 - L * η / 2 := by linarith
    have hmul : η * (1 / 2) * ‖gfull‖ ^ 2 ≤ η * (1 - L * η / 2) * ‖gfull‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhalf hη.le) (sq_nonneg _)
    linarith
  have halg_var : (L / 2) * η ^ 2 * (σ_G ^ 2 / b) = L * η ^ 2 * σ_G ^ 2 / (2 * b) := by
    ring
  linarith

/-- Nonconvex stationarity convergence rate for streaming group-SGD with constant step size
`0 < η ≤ 1 / L`, batch size `0 < b`, and horizon `0 < T`:
`𝔼[‖∇ R_n^G(θ_τ)‖ ^ 2] ≤ 2 * Δ_G / (η * T) + L * η * σ_G ^ 2 / b`. -/
theorem streamingGroupSGD_convergence
    {X G E : Type*} [Group G] [Fintype G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {L Δ_G η σ_G : ℝ} (hL : 0 < L) {T b : ℕ} (hT : 0 < T) (hb : 0 < b)
    (hη : 0 < η) (hηL : η ≤ 1 / L)
    {n : ℕ} {loss : Fin n → X → E → ℝ} {x : Fin n → X} (θ₀ : E)
    (hsmooth : ∀ (i : Fin n) (g : G),
      TauCeti.HasLipschitzGrad L (loss i (g • x i)) (gradient (loss i (g • x i))))
    (hgap : ∀ θ : E,
      fullAugmentedRisk (G := G) n loss x θ₀ - Δ_G ≤ fullAugmentedRisk (G := G) n loss x θ)
    (hvar : ∀ θ : E, (Fintype.card G : ℝ)⁻¹ * ∑ g : G,
      ‖singleTransformGrad n loss x g θ - fullAugmentedGrad (G := G) n loss x θ‖ ^ 2 ≤ σ_G ^ 2) :
    ∫ ω : (Fin T → Fin b → G) × Fin T,
      ‖fullAugmentedGrad (G := G) n loss x
        (streamingGroupSGD n loss x (fun _ ↦ η) θ₀
          (fun t ↦ if ht : t < T then ω.1 ⟨t, ht⟩ else fun _ ↦ 1) ω.2)‖ ^ 2
      ∂(streamingGroupSGDMeasure G T b) ≤
      2 * Δ_G / (η * T) + L * η * σ_G ^ 2 / b := by
  obtain ⟨T', hT_eq⟩ := Nat.exists_eq_succ_of_ne_zero hT.ne'
  subst hT_eq
  let extSeq : (Fin (T' + 1) → Fin b → G) → ℕ → Fin b → G :=
    fun ξ t ↦ if ht : t < T' + 1 then ξ ⟨t, ht⟩ else fun _ ↦ 1
  let θ : (Fin (T' + 1) → Fin b → G) → ℕ → E :=
    fun ξ s ↦ streamingGroupSGD n loss x (fun _ ↦ η) θ₀ (extSeq ξ) s
  let w : ℝ := ((Fintype.card G : ℝ)⁻¹) ^ ((T' + 1) * b)
  let ER : ℕ → ℝ :=
    fun s ↦ w * ∑ ξ : Fin (T' + 1) → Fin b → G, fullAugmentedRisk (G := G) n loss x (θ ξ s)
  let EG : ℕ → ℝ :=
    fun s ↦ w * ∑ ξ : Fin (T' + 1) → Fin b → G,
      ‖fullAugmentedGrad (G := G) n loss x (θ ξ s)‖ ^ 2
  have hstep : ∀ t : Fin (T' + 1),
      ER (t.1 + 1) ≤ ER t.1 - (η / 2) * EG t.1 + L * η ^ 2 * σ_G ^ 2 / (2 * b) := by
    intro t
    let rebuild : (Fin b → G) × (Fin T' → Fin b → G) → (Fin (T' + 1) → Fin b → G) :=
      fun p ↦ (splitFinFun T' t).symm p
    let θ_base : (Fin T' → Fin b → G) → E :=
      fun ξ' ↦ θ (rebuild (fun _ ↦ 1, ξ')) t.1
    have hθ_indep : ∀ (B : Fin b → G) (ξ' : Fin T' → Fin b → G),
        θ (rebuild (B, ξ')) t.1 = θ_base ξ' := by
      intro B ξ'
      refine streamingGroupSGD_eq_of_lt n loss x (fun _ ↦ η) θ₀ fun s hs ↦ ?_
      have hsT : s < T' + 1 := lt_trans hs t.isLt
      have hne : (⟨s, hsT⟩ : Fin (T' + 1)) ≠ t := fun h ↦ by
        have hv : s = t.1 := congrArg Fin.val h
        omega
      obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne
      simp only [extSeq, dite_eq_left hsT, rebuild, splitFinFun, Equiv.coe_fn_symm_mk, ← hj,
        Fin.insertNth_apply_succAbove]
    have hθ_succ : ∀ (B : Fin b → G) (ξ' : Fin T' → Fin b → G),
        θ (rebuild (B, ξ')) (t.1 + 1) =
          θ_base ξ' - η • streamingBatchGrad n loss x B (θ_base ξ') := by
      intro B ξ'
      have h1 : θ (rebuild (B, ξ')) (t.1 + 1) =
          θ (rebuild (B, ξ')) t.1 -
            η • streamingBatchGrad n loss x (extSeq (rebuild (B, ξ')) t.1)
              (θ (rebuild (B, ξ')) t.1) :=
        streamingGroupSGD_succ n loss x (fun _ ↦ η) θ₀ (extSeq (rebuild (B, ξ'))) t.1
      have hbatch : extSeq (rebuild (B, ξ')) t.1 = B := by
        simp only [extSeq, dite_eq_left t.isLt, Fin.eta, rebuild, splitFinFun, Equiv.coe_fn_symm_mk,
          Fin.insertNth_apply_same]
      rw [h1, hθ_indep B ξ', hbatch]
    have hER_succ : ER (t.1 + 1) = ((Fintype.card G : ℝ)⁻¹) ^ (T' * b) *
        ∑ ξ' : Fin T' → Fin b → G,
          ((Fintype.card G : ℝ)⁻¹) ^ b * ∑ B : Fin b → G,
            fullAugmentedRisk (G := G) n loss x
              (θ_base ξ' - η • streamingBatchGrad n loss x B (θ_base ξ')) := by
      rw [show ER (t.1 + 1) = w * ∑ ξ : Fin (T' + 1) → Fin b → G,
          fullAugmentedRisk (G := G) n loss x (θ ξ (t.1 + 1)) from rfl,
        ← Equiv.sum_comp (splitFinFun T' t).symm, Fintype.sum_prod_type_right]
      simp_rw [show ∀ (B : Fin b → G) (ξ' : Fin T' → Fin b → G),
          (splitFinFun T' t).symm (B, ξ') = rebuild (B, ξ') from fun _ _ ↦ rfl, hθ_succ,
        ← Finset.mul_sum, ← mul_assoc]
      have hw : w = ((Fintype.card G : ℝ)⁻¹) ^ (T' * b) * ((Fintype.card G : ℝ)⁻¹) ^ b := by
        dsimp only [w]
        rw [Nat.succ_mul, pow_add]
      rw [hw]
    have hinner : ∀ ξ' : Fin T' → Fin b → G,
        ((Fintype.card G : ℝ)⁻¹) ^ b * ∑ B : Fin b → G,
            fullAugmentedRisk (G := G) n loss x
              (θ_base ξ' - η • streamingBatchGrad n loss x B (θ_base ξ')) ≤
          fullAugmentedRisk (G := G) n loss x (θ_base ξ') -
            (η / 2) * ‖fullAugmentedGrad (G := G) n loss x (θ_base ξ')‖ ^ 2 +
            L * η ^ 2 * σ_G ^ 2 / (2 * b) :=
      fun ξ' ↦ streamingGroupSGD_step_descent hL hη hηL hb n loss x hsmooth hvar (θ_base ξ')
    have hG : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    have hwt : ((Fintype.card G : ℝ)⁻¹) ^ (T' * b) *
        (Fintype.card G : ℝ) ^ (T' * b) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hG, one_pow]
    have hER_t : ((Fintype.card G : ℝ)⁻¹) ^ (T' * b) *
        ∑ ξ' : Fin T' → Fin b → G, fullAugmentedRisk (G := G) n loss x (θ_base ξ') = ER t.1 := by
      calc ((Fintype.card G : ℝ)⁻¹) ^ (T' * b) *
            ∑ ξ' : Fin T' → Fin b → G, fullAugmentedRisk (G := G) n loss x (θ_base ξ')
          = w * ∑ ξ' : Fin T' → Fin b → G, ∑ _B : Fin b → G,
              fullAugmentedRisk (G := G) n loss x (θ_base ξ') := by
            have hinner_const : ∀ ξ' : Fin T' → Fin b → G,
                (∑ _B : Fin b → G, fullAugmentedRisk (G := G) n loss x (θ_base ξ')) =
                  (Fintype.card G : ℝ) ^ b * fullAugmentedRisk (G := G) n loss x (θ_base ξ') := by
              intro ξ'
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                nsmul_eq_mul, Nat.cast_pow]
            simp_rw [hinner_const, ← Finset.mul_sum, ← mul_assoc]
            congr 1
            dsimp only [w]
            rw [Nat.succ_mul, pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ hG,
              one_pow, mul_one]
        _ = w * ∑ p : (Fin b → G) × (Fin T' → Fin b → G),
              fullAugmentedRisk (G := G) n loss x (θ (rebuild p) t.1) := by
            rw [Fintype.sum_prod_type_right]
            refine congrArg (w * ·) (Finset.sum_congr rfl fun ξ' _ ↦
              Finset.sum_congr rfl fun B _ ↦ ?_)
            rw [hθ_indep B ξ']
        _ = ER t.1 := by
            rw [Equiv.sum_comp (splitFinFun T' t).symm
              (fun ξ ↦ fullAugmentedRisk (G := G) n loss x (θ ξ t.1))]
    have hEG_t : ((Fintype.card G : ℝ)⁻¹) ^ (T' * b) *
        ∑ ξ' : Fin T' → Fin b → G, ‖fullAugmentedGrad (G := G) n loss x (θ_base ξ')‖ ^ 2 =
        EG t.1 := by
      calc ((Fintype.card G : ℝ)⁻¹) ^ (T' * b) *
            ∑ ξ' : Fin T' → Fin b → G, ‖fullAugmentedGrad (G := G) n loss x (θ_base ξ')‖ ^ 2
          = w * ∑ ξ' : Fin T' → Fin b → G, ∑ _B : Fin b → G,
              ‖fullAugmentedGrad (G := G) n loss x (θ_base ξ')‖ ^ 2 := by
            have hinner_const : ∀ ξ' : Fin T' → Fin b → G,
                (∑ _B : Fin b → G, ‖fullAugmentedGrad (G := G) n loss x (θ_base ξ')‖ ^ 2) =
                  (Fintype.card G : ℝ) ^ b *
                    ‖fullAugmentedGrad (G := G) n loss x (θ_base ξ')‖ ^ 2 := by
              intro ξ'
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                nsmul_eq_mul, Nat.cast_pow]
            simp_rw [hinner_const, ← Finset.mul_sum, ← mul_assoc]
            congr 1
            dsimp only [w]
            rw [Nat.succ_mul, pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ hG,
              one_pow, mul_one]
        _ = w * ∑ p : (Fin b → G) × (Fin T' → Fin b → G),
              ‖fullAugmentedGrad (G := G) n loss x (θ (rebuild p) t.1)‖ ^ 2 := by
            rw [Fintype.sum_prod_type_right]
            refine congrArg (w * ·) (Finset.sum_congr rfl fun ξ' _ ↦
              Finset.sum_congr rfl fun B _ ↦ ?_)
            rw [hθ_indep B ξ']
        _ = EG t.1 := by
            rw [Equiv.sum_comp (splitFinFun T' t).symm
              (fun ξ ↦ ‖fullAugmentedGrad (G := G) n loss x (θ ξ t.1)‖ ^ 2)]
    have hsum_step := Finset.sum_le_sum fun ξ' (_ : ξ' ∈ Finset.univ) ↦ hinner ξ'
    have hmul_step := mul_le_mul_of_nonneg_left hsum_step
      (by positivity : 0 ≤ ((Fintype.card G : ℝ)⁻¹) ^ (T' * b))
    rw [← hER_succ] at hmul_step
    have hsplit_rhs : ((Fintype.card G : ℝ)⁻¹) ^ (T' * b) *
        ∑ ξ' : Fin T' → Fin b → G, (fullAugmentedRisk (G := G) n loss x (θ_base ξ') -
          (η / 2) * ‖fullAugmentedGrad (G := G) n loss x (θ_base ξ')‖ ^ 2 +
          L * η ^ 2 * σ_G ^ 2 / (2 * b)) =
        ER t.1 - (η / 2) * EG t.1 + L * η ^ 2 * σ_G ^ 2 / (2 * b) := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_pow, ← pow_mul, mul_comm b T']
      rw [mul_add, mul_sub, hER_t, ← mul_assoc, mul_comm (((Fintype.card G : ℝ)⁻¹) ^ (T' * b)) _,
        mul_assoc, hEG_t, ← mul_assoc, ← mul_assoc, hwt, one_mul]
    exact hmul_step.trans_eq hsplit_rhs
  have htelesc : (η / 2) * ∑ t : Fin (T' + 1), EG t.1 ≤
      ER 0 - ER (T' + 1) + ((T' + 1 : ℕ) : ℝ) * (L * η ^ 2 * σ_G ^ 2 / (2 * b)) := by
    have hsum : ∑ t : Fin (T' + 1), (η / 2) * EG t.1 ≤
        ∑ t : Fin (T' + 1), (ER t.1 - ER (t.1 + 1) + L * η ^ 2 * σ_G ^ 2 / (2 * b)) := by
      refine Finset.sum_le_sum fun t _ ↦ ?_
      linarith [hstep t]
    have hrhs : ∑ t : Fin (T' + 1), (ER t.1 - ER (t.1 + 1) + L * η ^ 2 * σ_G ^ 2 / (2 * b)) =
        ER 0 - ER (T' + 1) + ((T' + 1 : ℕ) : ℝ) * (L * η ^ 2 * σ_G ^ 2 / (2 * b)) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Fin.sum_univ_eq_sum_range (fun t : ℕ ↦ ER t - ER (t + 1)) (T' + 1),
        Finset.sum_range_sub' ER (T' + 1)]
    rw [Finset.mul_sum]
    exact hsum.trans_eq hrhs
  have hG : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hwt_full : w * (Fintype.card G : ℝ) ^ ((T' + 1) * b) = 1 := by
    dsimp only [w]
    rw [← mul_pow, inv_mul_cancel₀ hG, one_pow]
  have hER0 : ER 0 = fullAugmentedRisk (G := G) n loss x θ₀ := by
    have h0 : ∀ ξ : Fin (T' + 1) → Fin b → G, θ ξ 0 = θ₀ :=
      fun ξ ↦ streamingGroupSGD_zero n loss x (fun _ ↦ η) θ₀ (extSeq ξ)
    dsimp only [ER]
    simp_rw [h0, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, ← pow_mul, mul_comm b (T' + 1), ← mul_assoc, hwt_full, one_mul]
  have hERT : fullAugmentedRisk (G := G) n loss x θ₀ - Δ_G ≤ ER (T' + 1) := by
    dsimp only [ER]
    have h1 : ∑ _ξ : Fin (T' + 1) → Fin b → G,
          (fullAugmentedRisk (G := G) n loss x θ₀ - Δ_G) ≤
        ∑ ξ : Fin (T' + 1) → Fin b → G,
          fullAugmentedRisk (G := G) n loss x (θ ξ (T' + 1)) :=
      Finset.sum_le_sum fun ξ _ ↦ hgap (θ ξ (T' + 1))
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ w)
    rw [Finset.sum_const, Finset.card_univ] at h2
    simp only [Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow] at h2
    rw [← pow_mul, mul_comm b (T' + 1), ← mul_assoc, hwt_full, one_mul] at h2
    exact h2
  have hint_eq : ∫ ω : (Fin (T' + 1) → Fin b → G) × Fin (T' + 1),
      ‖fullAugmentedGrad (G := G) n loss x
        (streamingGroupSGD n loss x (fun _ ↦ η) θ₀
          (fun t ↦ if ht : t < T' + 1 then ω.1 ⟨t, ht⟩ else fun _ ↦ 1) ω.2)‖ ^ 2
      ∂(streamingGroupSGDMeasure G (T' + 1) b) =
      ((T' + 1 : ℕ) : ℝ)⁻¹ * ∑ t : Fin (T' + 1), EG t.1 := by
    rw [integral_streamingGroupSGDMeasure hT b]
  rw [hint_eq]
  have hT_pos : (0 : ℝ) < ((T' + 1 : ℕ) : ℝ) := Nat.cast_pos.2 hT
  have hbound : (η / 2) * ∑ t : Fin (T' + 1), EG t.1 ≤
      Δ_G + ((T' + 1 : ℕ) : ℝ) * (L * η ^ 2 * σ_G ^ 2 / (2 * b)) := by
    linarith
  have hmul_inv : ((T' + 1 : ℕ) : ℝ)⁻¹ * ∑ t : Fin (T' + 1), EG t.1 =
      (2 / (η * ((T' + 1 : ℕ) : ℝ))) * ((η / 2) * ∑ t : Fin (T' + 1), EG t.1) := by
    field_simp [hη.ne', hT_pos.ne']
  rw [hmul_inv]
  have hle := mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ 2 / (η * ((T' + 1 : ℕ) : ℝ)))
  refine hle.trans_eq ?_
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.2 hb
  field_simp [hη.ne', hT_pos.ne', hb_pos.ne']

/-- Infimum variant of `streamingGroupSGD_convergence` using the global optimality gap
`Δ_G = fullAugmentedRisk (G := G) n loss x θ₀ - sInf (Set.range (fullAugmentedRisk ...))`. -/
theorem streamingGroupSGD_convergence_sInf
    {X G E : Type*} [Group G] [Fintype G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {L η σ_G : ℝ} (hL : 0 < L) {T b : ℕ} (hT : 0 < T) (hb : 0 < b)
    (hη : 0 < η) (hηL : η ≤ 1 / L)
    {n : ℕ} {loss : Fin n → X → E → ℝ} {x : Fin n → X} (θ₀ : E)
    (hsmooth : ∀ (i : Fin n) (g : G),
      TauCeti.HasLipschitzGrad L (loss i (g • x i)) (gradient (loss i (g • x i))))
    (hbdd : BddBelow (Set.range (fullAugmentedRisk (G := G) n loss x)))
    (hvar : ∀ θ : E, (Fintype.card G : ℝ)⁻¹ * ∑ g : G,
      ‖singleTransformGrad n loss x g θ - fullAugmentedGrad (G := G) n loss x θ‖ ^ 2 ≤ σ_G ^ 2) :
    let Δ_G := fullAugmentedRisk (G := G) n loss x θ₀ -
      sInf (Set.range (fullAugmentedRisk (G := G) n loss x))
    ∫ ω : (Fin T → Fin b → G) × Fin T,
      ‖fullAugmentedGrad (G := G) n loss x
        (streamingGroupSGD n loss x (fun _ ↦ η) θ₀
          (fun t ↦ if ht : t < T then ω.1 ⟨t, ht⟩ else fun _ ↦ 1) ω.2)‖ ^ 2
      ∂(streamingGroupSGDMeasure G T b) ≤
      2 * Δ_G / (η * T) + L * η * σ_G ^ 2 / b := by
  refine streamingGroupSGD_convergence hL hT hb hη hηL θ₀ hsmooth (fun θ ↦ ?_) hvar
  linarith [csInf_le hbdd ⟨θ, rfl⟩]

/-- Iteration and sample-query complexity corollary for streaming group-SGD: choosing
`η = min (L⁻¹) (b * ε ^ 2 / (2 * L * σ_G ^ 2))` (or `L⁻¹` when `σ_G = 0`) and
`4 * Δ_G / (η * ε ^ 2) ≤ T` guarantees `𝔼[‖∇ R_n^G(θ_τ)‖ ^ 2] ≤ ε ^ 2` with iteration count
bounded by `4 * L * Δ_G / ε ^ 2 + 8 * L * Δ_G * σ_G ^ 2 / (b * ε ^ 4)`. -/
theorem streamingGroupSGD_complexity
    {X G E : Type*} [Group G] [Fintype G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {L Δ_G ε σ_G : ℝ} (hL : 0 < L) (hε : 0 < ε) {T b : ℕ} (hT : 0 < T) (hb : 0 < b)
    {n : ℕ} {loss : Fin n → X → E → ℝ} {x : Fin n → X} (θ₀ : E)
    (hsmooth : ∀ (i : Fin n) (g : G),
      TauCeti.HasLipschitzGrad L (loss i (g • x i)) (gradient (loss i (g • x i))))
    (hgap : ∀ θ : E,
      fullAugmentedRisk (G := G) n loss x θ₀ - Δ_G ≤ fullAugmentedRisk (G := G) n loss x θ)
    (hvar : ∀ θ : E, (Fintype.card G : ℝ)⁻¹ * ∑ g : G,
      ‖singleTransformGrad n loss x g θ - fullAugmentedGrad (G := G) n loss x θ‖ ^ 2 ≤ σ_G ^ 2)
    (hT_ge : 4 * Δ_G /
      ((if σ_G = 0 then L⁻¹ else min L⁻¹ (b * ε ^ 2 / (2 * L * σ_G ^ 2))) * ε ^ 2) ≤ T) :
    let η := if σ_G = 0 then L⁻¹ else min L⁻¹ (b * ε ^ 2 / (2 * L * σ_G ^ 2))
    ∫ ω : (Fin T → Fin b → G) × Fin T,
      ‖fullAugmentedGrad (G := G) n loss x
        (streamingGroupSGD n loss x (fun _ ↦ η) θ₀
          (fun t ↦ if ht : t < T then ω.1 ⟨t, ht⟩ else fun _ ↦ 1) ω.2)‖ ^ 2
      ∂(streamingGroupSGDMeasure G T b) ≤ ε ^ 2 ∧
      4 * Δ_G / (η * ε ^ 2) ≤
        4 * L * Δ_G / ε ^ 2 + 8 * L * Δ_G * σ_G ^ 2 / (b * ε ^ 4) := by
  intro η
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.2 hb
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have hε2 : (0 : ℝ) < ε ^ 2 := sq_pos_of_pos hε
  have hη_pos : 0 < η := by
    dsimp only [η]
    split_ifs with hσ
    · exact inv_pos.2 hL
    · exact lt_min (inv_pos.2 hL)
        (div_pos (mul_pos hb_pos hε2) (mul_pos (by positivity) (sq_pos_of_ne_zero hσ)))
  have hη_le : η ≤ 1 / L := by
    dsimp only [η]
    split_ifs
    · exact (one_div L).symm.le
    · exact (min_le_left _ _).trans (one_div L).symm.le
  have hconv := streamingGroupSGD_convergence hL hT hb hη_pos hη_le θ₀ hsmooth hgap hvar
  have hterm1 : 2 * Δ_G / (η * T) ≤ ε ^ 2 / 2 := by
    have hmul : 4 * Δ_G ≤ (T : ℝ) * (η * ε ^ 2) := (div_le_iff₀ (mul_pos hη_pos hε2)).1 hT_ge
    rw [div_le_div_iff₀ (mul_pos hη_pos hT_pos) (by norm_num)]
    linarith
  have hterm2 : L * η * σ_G ^ 2 / b ≤ ε ^ 2 / 2 := by
    dsimp only [η]
    split_ifs with hσ
    · simp only [hσ, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div]
      positivity
    · have hσ2 : 0 < σ_G ^ 2 := sq_pos_of_ne_zero hσ
      have hη2 : min L⁻¹ (b * ε ^ 2 / (2 * L * σ_G ^ 2)) ≤ b * ε ^ 2 / (2 * L * σ_G ^ 2) :=
        min_le_right _ _
      have hmul : L * min L⁻¹ (b * ε ^ 2 / (2 * L * σ_G ^ 2)) * σ_G ^ 2 / b ≤
          L * (b * ε ^ 2 / (2 * L * σ_G ^ 2)) * σ_G ^ 2 / b := by
        gcongr
      refine hmul.trans_eq ?_
      field_simp [hL.ne', hσ2.ne', hb_pos.ne']
  refine ⟨by linarith, ?_⟩
  have hΔ_nn : 0 ≤ Δ_G := by linarith [hgap θ₀]
  dsimp only [η]
  split_ifs with hσ
  · rw [hσ, zero_pow two_ne_zero, mul_zero, zero_div, add_zero, div_eq_mul_inv, mul_inv, inv_inv]
    ring_nf
    rfl
  · have hσ2 : 0 < σ_G ^ 2 := sq_pos_of_ne_zero hσ
    set u : ℝ := L⁻¹
    set v : ℝ := b * ε ^ 2 / (2 * L * σ_G ^ 2)
    have hu_pos : 0 < u := inv_pos.2 hL
    have hv_pos : 0 < v := div_pos (mul_pos hb_pos hε2) (mul_pos (by positivity) hσ2)
    have hinv_le : (min u v)⁻¹ ≤ u⁻¹ + v⁻¹ := by
      rcases le_total u v with huv | hvu
      · rw [min_eq_left huv]
        linarith [inv_pos.2 hv_pos]
      · rw [min_eq_right hvu]
        linarith [inv_pos.2 hu_pos]
    have h4 : 4 * Δ_G / (min u v * ε ^ 2) = (4 * Δ_G / ε ^ 2) * (min u v)⁻¹ := by
      ring
    rw [h4]
    have hmul := mul_le_mul_of_nonneg_left hinv_le (by positivity : 0 ≤ 4 * Δ_G / ε ^ 2)
    refine hmul.trans_eq ?_
    dsimp only [u, v]
    field_simp [hL.ne', hε.ne', hb_pos.ne', hσ2.ne']
    ring

/-- Infimum variant of `streamingGroupSGD_complexity` using the global optimality gap
`Δ_G = fullAugmentedRisk (G := G) n loss x θ₀ - sInf (Set.range (fullAugmentedRisk ...))`. -/
theorem streamingGroupSGD_complexity_sInf
    {X G E : Type*} [Group G] [Fintype G] [MulAction G X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {L ε σ_G : ℝ} (hL : 0 < L) (hε : 0 < ε) {T b : ℕ} (hT : 0 < T) (hb : 0 < b)
    {n : ℕ} {loss : Fin n → X → E → ℝ} {x : Fin n → X} (θ₀ : E)
    (hsmooth : ∀ (i : Fin n) (g : G),
      TauCeti.HasLipschitzGrad L (loss i (g • x i)) (gradient (loss i (g • x i))))
    (hbdd : BddBelow (Set.range (fullAugmentedRisk (G := G) n loss x)))
    (hvar : ∀ θ : E, (Fintype.card G : ℝ)⁻¹ * ∑ g : G,
      ‖singleTransformGrad n loss x g θ - fullAugmentedGrad (G := G) n loss x θ‖ ^ 2 ≤ σ_G ^ 2)
    (hT_ge : 4 * (fullAugmentedRisk (G := G) n loss x θ₀ -
        sInf (Set.range (fullAugmentedRisk (G := G) n loss x))) /
      ((if σ_G = 0 then L⁻¹ else min L⁻¹ (b * ε ^ 2 / (2 * L * σ_G ^ 2))) * ε ^ 2) ≤ T) :
    let Δ_G := fullAugmentedRisk (G := G) n loss x θ₀ -
      sInf (Set.range (fullAugmentedRisk (G := G) n loss x))
    let η := if σ_G = 0 then L⁻¹ else min L⁻¹ (b * ε ^ 2 / (2 * L * σ_G ^ 2))
    ∫ ω : (Fin T → Fin b → G) × Fin T,
      ‖fullAugmentedGrad (G := G) n loss x
        (streamingGroupSGD n loss x (fun _ ↦ η) θ₀
          (fun t ↦ if ht : t < T then ω.1 ⟨t, ht⟩ else fun _ ↦ 1) ω.2)‖ ^ 2
      ∂(streamingGroupSGDMeasure G T b) ≤ ε ^ 2 ∧
      4 * Δ_G / (η * ε ^ 2) ≤
        4 * L * Δ_G / ε ^ 2 + 8 * L * Δ_G * σ_G ^ 2 / (b * ε ^ 4) := by
  refine streamingGroupSGD_complexity hL hε hT hb θ₀ hsmooth (fun θ ↦ ?_) hvar hT_ge
  linarith [csInf_le hbdd ⟨θ, rfl⟩]

end StreamingGroupSGD

end Papers.arxiv_2609_08133

end
