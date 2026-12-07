module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpita Mal, "Linear maps in
   $\mathcal{L}(\ell_{\MakeLowercase{p}},\mathcal{Y}) $ preserving parallel and TEA pairs",
   arXiv:2606.03281, https://arxiv.org/abs/2606.03281. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_03281.L1ToLInfty2

import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Trigonometric Characterization of `(eq-gen)` in $\mathcal{L}(\ell_1^2, \ell_\infty^m)$

Formalizes the trigonometric elimination of the angle parameter $\theta \in [0, 2\pi)$ for
complex parallel-pair preservers in $\mathcal{L}(\ell_1^2, \ell_\infty^m)$ from Section 3 of
Arpita Mal, *Linear maps in $\mathcal{L}(\ell_p, \mathcal{Y})$ preserving
parallel and TEA pairs* (`arXiv:2606.03281v1`): `\label{lem-gen}`, `\label{prop-gen}`
(including both its sufficient condition, the repaired sharp equivalence, and the $4 \times 2$
counterexample to necessity of the paper's `(2)(a)--(c)`), and the $3 \times 2$ example
(L1225--1234).

## Source correspondence

- Slope ratios & guarded bounds: `slopeRatio`, `gammaMinMinus`, `gammaMaxMinus`,
  `gammaMinPlus`, `gammaMaxPlus`.
- Trigonometric helpers: `cos_sub_alpha_cos_eq`, `exists_cos_eq_mul_sin_pos`,
  `exists_cos_eq_mul_sin_neg`.
- `\label{lem-gen}`: `l1Two_to_lInftyFin_coordAs_dichotomy_of_satisfiesEqGen`.
- `\label{prop-gen}`: `l1Two_to_lInftyFin_satisfiesEqGen_iff` (sharp equivalence),
  `l1Two_to_lInftyFin_satisfiesEqGen_of_paper_propGen` (paper sufficient condition),
  `exists_counterexample_propGen_necessity` ($4 \times 2$ counterexample to necessity).
- Example (L1225--1234): `propGenExampleOp`, `propGenExampleOp_preservesParallelPairs`.

## Formalization Notes

In `arXiv:2606.03281v1`, Proposition `\label{prop-gen}` is sufficient but not necessary for
`(eq-gen)`: on $(0, \pi)$ where $\sin \theta > 0$, domination fails unless
$\min_{A_s^+} \gamma_i \le \max_{A_s^-} \gamma_i$ (or $\exists i \in A_s^0$ with
$\sin \phi_i < \alpha_s \sin \phi_s$), not $\gamma_{\min} \ge \gamma_{\max}$; see
`l1Two_to_lInftyFin_satisfiesEqGen_iff` and `exists_counterexample_propGen_necessity`.
-/

public section

namespace Papers.arxiv_2606_03281

open Filter NormedSpace Set Topology
open scoped ENNReal

/-! ### Guarded slope bounds and trigonometric helpers -/

section SlopeBounds

variable {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}

/-- Slope ratio `(sin φ_i - α_s sin φ_s) / (cos φ_i - α_s cos φ_s)`. -/
noncomputable def slopeRatio
    (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (φ : Fin m → ℝ) (s i : Fin m) : ℝ :=
  (Real.sin (φ i) - alphaCoeff T s * Real.sin (φ s)) /
    (Real.cos (φ i) - alphaCoeff T s * Real.cos (φ s))

theorem slopeRatio_def (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (φ : Fin m → ℝ) (s i : Fin m) : slopeRatio T φ s i =
      (Real.sin (φ i) - alphaCoeff T s * Real.sin (φ s)) /
        (Real.cos (φ i) - alphaCoeff T s * Real.cos (φ s)) := by rfl

/-- Guarded minimum `γ_min = min_{i ∈ A_s^-} slopeRatio` over nonempty `A_s^-`. -/
noncomputable def gammaMinMinus
    (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (φ : Fin m → ℝ) (s : Fin m) (hm : (coordAsMinus T φ s).Nonempty) : ℝ :=
  (coordAsMinus T φ s).inf' hm (slopeRatio T φ s)

/-- Guarded maximum `δ_2 = max_{i ∈ A_s^-} slopeRatio` over nonempty `A_s^-`. -/
noncomputable def gammaMaxMinus
    (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (φ : Fin m → ℝ) (s : Fin m) (hm : (coordAsMinus T φ s).Nonempty) : ℝ :=
  (coordAsMinus T φ s).sup' hm (slopeRatio T φ s)

/-- Guarded minimum `min_{i ∈ A_s^+} slopeRatio` over nonempty `A_s^+`. -/
noncomputable def gammaMinPlus
    (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (φ : Fin m → ℝ) (s : Fin m) (hp : (coordAsPlus T φ s).Nonempty) : ℝ :=
  (coordAsPlus T φ s).inf' hp (slopeRatio T φ s)

/-- Guarded maximum `γ_max = max_{i ∈ A_s^+} slopeRatio` over nonempty `A_s^+`. -/
noncomputable def gammaMaxPlus
    (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (φ : Fin m → ℝ) (s : Fin m) (hp : (coordAsPlus T φ s).Nonempty) : ℝ :=
  (coordAsPlus T φ s).sup' hp (slopeRatio T φ s)

theorem gammaMinMinus_def (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (φ : Fin m → ℝ) (s : Fin m) (hm : (coordAsMinus T φ s).Nonempty) :
    gammaMinMinus T φ s hm = (coordAsMinus T φ s).inf' hm (slopeRatio T φ s) := by rfl

theorem gammaMaxMinus_def (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (φ : Fin m → ℝ) (s : Fin m) (hm : (coordAsMinus T φ s).Nonempty) :
    gammaMaxMinus T φ s hm = (coordAsMinus T φ s).sup' hm (slopeRatio T φ s) := by rfl

theorem gammaMinPlus_def (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (φ : Fin m → ℝ) (s : Fin m) (hp : (coordAsPlus T φ s).Nonempty) :
    gammaMinPlus T φ s hp = (coordAsPlus T φ s).inf' hp (slopeRatio T φ s) := by rfl

theorem gammaMaxPlus_def (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (φ : Fin m → ℝ) (s : Fin m) (hp : (coordAsPlus T φ s).Nonempty) :
    gammaMaxPlus T φ s hp = (coordAsPlus T φ s).sup' hp (slopeRatio T φ s) := by rfl

theorem gammaMinMinus_le (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (φ : Fin m → ℝ) {s i : Fin m} (hm : (coordAsMinus T φ s).Nonempty)
    (hi : i ∈ coordAsMinus T φ s) : gammaMinMinus T φ s hm ≤ slopeRatio T φ s i :=
  Finset.inf'_le (slopeRatio T φ s) hi

theorem le_gammaMaxMinus (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (φ : Fin m → ℝ) {s i : Fin m} (hm : (coordAsMinus T φ s).Nonempty)
    (hi : i ∈ coordAsMinus T φ s) : slopeRatio T φ s i ≤ gammaMaxMinus T φ s hm :=
  Finset.le_sup' (slopeRatio T φ s) hi

theorem gammaMinPlus_le (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (φ : Fin m → ℝ) {s i : Fin m} (hp : (coordAsPlus T φ s).Nonempty)
    (hi : i ∈ coordAsPlus T φ s) : gammaMinPlus T φ s hp ≤ slopeRatio T φ s i :=
  Finset.inf'_le (slopeRatio T φ s) hi

theorem le_gammaMaxPlus (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (φ : Fin m → ℝ) {s i : Fin m} (hp : (coordAsPlus T φ s).Nonempty)
    (hi : i ∈ coordAsPlus T φ s) : slopeRatio T φ s i ≤ gammaMaxPlus T φ s hp :=
  Finset.le_sup' (slopeRatio T φ s) hi

theorem gammaMinMinus_le_gammaMaxMinus
    (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (φ : Fin m → ℝ) (s : Fin m) (hm : (coordAsMinus T φ s).Nonempty) :
    gammaMinMinus T φ s hm ≤ gammaMaxMinus T φ s hm :=
  let ⟨_i, hi⟩ := hm; (gammaMinMinus_le T φ hm hi).trans (le_gammaMaxMinus T φ hm hi)

theorem gammaMinPlus_le_gammaMaxPlus
    (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (φ : Fin m → ℝ) (s : Fin m) (hp : (coordAsPlus T φ s).Nonempty) :
    gammaMinPlus T φ s hp ≤ gammaMaxPlus T φ s hp :=
  let ⟨_i, hi⟩ := hp; (gammaMinPlus_le T φ hp hi).trans (le_gammaMaxPlus T φ hp hi)

/-- Difference expansion `cos(θ + φ₁) - α cos(θ + φ₂)`. -/
theorem cos_sub_alpha_cos_eq (α θ φ₁ φ₂ : ℝ) :
    Real.cos (θ + φ₁) - α * Real.cos (θ + φ₂) =
      Real.cos θ * (Real.cos φ₁ - α * Real.cos φ₂) -
        Real.sin θ * (Real.sin φ₁ - α * Real.sin φ₂) := by
  rw [Real.cos_add, Real.cos_add]; ring

/-- Angle `θ ∈ (0, π)` with `0 < sin θ` and `cos θ = u * sin θ`. -/
theorem exists_cos_eq_mul_sin_pos (u : ℝ) :
    ∃ θ ∈ Set.Ioo 0 Real.pi, 0 < Real.sin θ ∧ Real.cos θ = u * Real.sin θ := by
  refine ⟨Real.pi / 2 - Real.arctan u,
    ⟨by linarith [Real.arctan_lt_pi_div_two u], by linarith [Real.neg_pi_div_two_lt_arctan u]⟩,
    ?_, ?_⟩
  · rw [Real.sin_pi_div_two_sub]; exact Real.cos_arctan_pos u
  · rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, Real.sin_arctan, Real.cos_arctan]; ring

/-- Angle `θ ∈ (π, 2π)` with `sin θ < 0` and `cos θ = u * sin θ`. -/
theorem exists_cos_eq_mul_sin_neg (u : ℝ) :
    ∃ θ ∈ Set.Ioo Real.pi (2 * Real.pi), Real.sin θ < 0 ∧ Real.cos θ = u * Real.sin θ := by
  obtain ⟨θ, ⟨h0, hpi⟩, hspos, hcos⟩ := exists_cos_eq_mul_sin_pos u
  refine ⟨θ + Real.pi, ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · rw [Real.sin_add_pi]; linarith
  · rw [Real.cos_add_pi, Real.sin_add_pi, hcos]; ring

end SlopeBounds

/-! ### Private slope-comparison helpers for `lem-gen` and `prop-gen` -/

section PrivateTrigHelpers

private lemma cos_lt_alpha_cos_of_coordAsPlus {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (φ : Fin m → ℝ) {s i : Fin m} (hi : i ∈ coordAsPlus T φ s) {θ : ℝ}
    (h : Real.cos θ < slopeRatio T φ s i * Real.sin θ) :
    Real.cos (θ + φ i) < alphaCoeff T s * Real.cos (θ + φ s) := by
  have hc : 0 < Real.cos (φ i) - alphaCoeff T s * Real.cos (φ s) :=
    ((mem_coordAsPlus T φ).mp hi).2
  have hmul := mul_lt_mul_of_pos_right h hc
  rw [slopeRatio_def, mul_right_comm, div_mul_cancel₀ _ hc.ne'] at hmul
  rw [← sub_neg, cos_sub_alpha_cos_eq]; linarith

private lemma alpha_cos_le_cos_of_coordAsPlus {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (φ : Fin m → ℝ) {s i : Fin m} (hi : i ∈ coordAsPlus T φ s) {θ : ℝ}
    (h : slopeRatio T φ s i * Real.sin θ ≤ Real.cos θ) :
    alphaCoeff T s * Real.cos (θ + φ s) ≤ Real.cos (θ + φ i) := by
  have hc : 0 < Real.cos (φ i) - alphaCoeff T s * Real.cos (φ s) :=
    ((mem_coordAsPlus T φ).mp hi).2
  have hmul := mul_le_mul_of_nonneg_right h hc.le
  rw [slopeRatio_def, mul_right_comm, div_mul_cancel₀ _ hc.ne'] at hmul
  rw [← sub_nonneg, cos_sub_alpha_cos_eq]; linarith

private lemma cos_lt_alpha_cos_of_coordAsMinus {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (φ : Fin m → ℝ) {s i : Fin m} (hi : i ∈ coordAsMinus T φ s) {θ : ℝ}
    (h : slopeRatio T φ s i * Real.sin θ < Real.cos θ) :
    Real.cos (θ + φ i) < alphaCoeff T s * Real.cos (θ + φ s) := by
  have hc : Real.cos (φ i) - alphaCoeff T s * Real.cos (φ s) < 0 :=
    ((mem_coordAsMinus T φ).mp hi).2
  have hmul := mul_lt_mul_of_neg_right h hc
  rw [slopeRatio_def, mul_right_comm, div_mul_cancel₀ _ hc.ne] at hmul
  rw [← sub_neg, cos_sub_alpha_cos_eq]; linarith

private lemma alpha_cos_le_cos_of_coordAsMinus {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (φ : Fin m → ℝ) {s i : Fin m} (hi : i ∈ coordAsMinus T φ s) {θ : ℝ}
    (h : Real.cos θ ≤ slopeRatio T φ s i * Real.sin θ) :
    alphaCoeff T s * Real.cos (θ + φ s) ≤ Real.cos (θ + φ i) := by
  have hc : Real.cos (φ i) - alphaCoeff T s * Real.cos (φ s) < 0 :=
    ((mem_coordAsMinus T φ).mp hi).2
  have hmul := mul_le_mul_of_nonpos_right h hc.le
  rw [slopeRatio_def, mul_right_comm, div_mul_cancel₀ _ hc.ne] at hmul
  rw [← sub_nonneg, cos_sub_alpha_cos_eq]; linarith

private lemma cos_lt_alpha_cos_of_coordAsZero {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (φ : Fin m → ℝ) {s i : Fin m} (hi : i ∈ coordAsZero T φ s) {θ : ℝ}
    (h : 0 < Real.sin θ * (Real.sin (φ i) - alphaCoeff T s * Real.sin (φ s))) :
    Real.cos (θ + φ i) < alphaCoeff T s * Real.cos (θ + φ s) := by
  rw [← sub_neg, cos_sub_alpha_cos_eq, sub_eq_zero.mpr ((mem_coordAsZero T φ).mp hi).2,
    mul_zero, zero_sub, neg_lt_zero]
  exact h

private lemma alpha_cos_le_cos_of_coordAsZero {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (T : PiLp 1 (fun _ : Fin 2 ↦ 𝕜) →L[𝕜] PiLp ∞ (fun _ : Fin m ↦ 𝕜))
    (φ : Fin m → ℝ) {s i : Fin m} (hi : i ∈ coordAsZero T φ s) {θ : ℝ}
    (h : Real.sin θ * (Real.sin (φ i) - alphaCoeff T s * Real.sin (φ s)) ≤ 0) :
    alphaCoeff T s * Real.cos (θ + φ s) ≤ Real.cos (θ + φ i) := by
  rw [← sub_nonneg, cos_sub_alpha_cos_eq, sub_eq_zero.mpr ((mem_coordAsZero T φ).mp hi).2,
    mul_zero, zero_sub, neg_nonneg]
  exact h

private lemma contra_of_forall_inter_cos_lt {m : ℕ}
    (T : PiLp 1 (fun _ : Fin 2 ↦ ℂ) →L[ℂ] PiLp ∞ (fun _ : Fin m ↦ ℂ))
    (φ : Fin m → ℝ) (h_inter : (coordC11 T ∩ coordC21 T).Nonempty)
    (heq : SatisfiesEqGen T φ h_inter) {s : Fin m} (hs : s ∈ coordC T) {θ : ℝ}
    (hθ : θ ∈ Set.Ico 0 (2 * Real.pi))
    (hlt : ∀ j ∈ coordC11 T ∩ coordC21 T,
      Real.cos (θ + φ j) < alphaCoeff T s * Real.cos (θ + φ s)) : False := by
  obtain ⟨j, hj, hjmax⟩ := Finset.exists_mem_eq_sup' h_inter (fun k ↦ Real.cos (θ + φ k))
  have h1 := (satisfiesEqGen_def T φ h_inter).mp heq θ hθ s hs
  rw [maxCosInter_def, hjmax] at h1
  exact not_lt_of_ge h1 (hlt j hj)

end PrivateTrigHelpers

/-! ### Trigonometric dichotomy and characterization (`lem-gen`, `prop-gen`, `Example`) -/

section PropGenSection

/-- **Empty-cone dichotomy in `ℒ(ℓ₁², ℓ_∞^m)`**: if `k₀, k₁ > 0`, `(eq-gen)`
holds, and `s ∈ C`, then either both `A_s^+` and `A_s^-` are nonempty, or `|A_s^0| ≥ 2` and
there exist distinct `i, j ∈ A_s^0` with `(sin φ_i - α_s sin φ_s)(sin φ_j - α_s sin φ_s) < 0`. -/
theorem l1Two_to_lInftyFin_coordAs_dichotomy_of_satisfiesEqGen {m : ℕ}
    (T : PiLp 1 (fun _ : Fin 2 ↦ ℂ) →L[ℂ] PiLp ∞ (fun _ : Fin m ↦ ℂ))
    (hk0 : 0 < ‖T (PiLp.single 1 0 (1 : ℂ))‖) (hk1 : 0 < ‖T (PiLp.single 1 1 (1 : ℂ))‖)
    (φ : Fin m → ℝ) (h_inter : (coordC11 T ∩ coordC21 T).Nonempty)
    (heq : SatisfiesEqGen T φ h_inter) {s : Fin m} (hs : s ∈ coordC T) :
    ((coordAsPlus T φ s).Nonempty ∧ (coordAsMinus T φ s).Nonempty) ∨
      (2 ≤ (coordAsZero T φ s).card ∧
        ∃ i ∈ coordAsZero T φ s, ∃ j ∈ coordAsZero T φ s, i ≠ j ∧
          (Real.sin (φ i) - alphaCoeff T s * Real.sin (φ s)) *
            (Real.sin (φ j) - alphaCoeff T s * Real.sin (φ s)) < 0) := by
  by_cases hp : (coordAsPlus T φ s).Nonempty
  · by_cases hm : (coordAsMinus T φ s).Nonempty
    · exact Or.inl ⟨hp, hm⟩
    · right
      have hno_m : ∀ k, k ∉ coordAsMinus T φ s := fun k hk ↦ hm ⟨k, hk⟩
      have hex_neg : ∃ i ∈ coordAsZero T φ s,
          Real.sin (φ i) < alphaCoeff T s * Real.sin (φ s) := by
        by_contra hno; push Not at hno
        obtain ⟨θ, ⟨h0, hpi⟩, hsin, hcos⟩ := exists_cos_eq_mul_sin_pos (gammaMinPlus T φ s hp - 1)
        refine contra_of_forall_inter_cos_lt T φ h_inter heq hs
          ⟨h0.le, hpi.trans (by linarith [Real.pi_pos])⟩ fun k hk ↦ ?_
        rcases mem_coordAs_trichotomy T φ hk with hk' | hk' | hk'
        · exact cos_lt_alpha_cos_of_coordAsPlus T φ hk'
            (by nlinarith [gammaMinPlus_le T φ hp hk'])
        · exact absurd hk' (hno_m k)
        · have hne := sin_sub_alpha_mul_sin_ne_zero_of_mem_coordAsZero T φ hs hk0 hk1 hk'
          have hpos : 0 < Real.sin (φ k) - alphaCoeff T s * Real.sin (φ s) :=
            lt_of_le_of_ne (sub_nonneg.mpr (hno k hk')) hne.symm
          exact cos_lt_alpha_cos_of_coordAsZero T φ hk' (mul_pos hsin hpos)
      have hex_pos : ∃ j ∈ coordAsZero T φ s,
          alphaCoeff T s * Real.sin (φ s) < Real.sin (φ j) := by
        by_contra hno; push Not at hno
        obtain ⟨θ, ⟨hpi, h2pi⟩, hsin, hcos⟩ :=
          exists_cos_eq_mul_sin_neg (gammaMaxPlus T φ s hp + 1)
        refine contra_of_forall_inter_cos_lt T φ h_inter heq hs
          ⟨hpi.le.trans' Real.pi_pos.le, h2pi⟩ fun k hk ↦ ?_
        rcases mem_coordAs_trichotomy T φ hk with hk' | hk' | hk'
        · exact cos_lt_alpha_cos_of_coordAsPlus T φ hk'
            (by nlinarith [le_gammaMaxPlus T φ hp hk'])
        · exact absurd hk' (hno_m k)
        · have hne := sin_sub_alpha_mul_sin_ne_zero_of_mem_coordAsZero T φ hs hk0 hk1 hk'
          have hneg : Real.sin (φ k) - alphaCoeff T s * Real.sin (φ s) < 0 :=
            lt_of_le_of_ne (sub_nonpos.mpr (hno k hk')) hne
          exact cos_lt_alpha_cos_of_coordAsZero T φ hk' (mul_pos_of_neg_of_neg hsin hneg)
      obtain ⟨i, hi, hid⟩ := hex_neg; obtain ⟨j, hj, hjd⟩ := hex_pos
      have hij : i ≠ j := fun h ↦ by subst h; linarith
      refine ⟨?_, i, hi, j, hj, hij, mul_neg_of_neg_of_pos (sub_neg.mpr hid) (sub_pos.mpr hjd)⟩
      simpa [hij] using Finset.card_le_card (show ({i, j} : Finset (Fin m)) ⊆ coordAsZero T φ s
        from fun k hk ↦ by rcases Finset.mem_insert.mp hk with rfl | hk' <;>
          [exact hi; exact (Finset.mem_singleton.mp hk') ▸ hj])
  · right
    have hno_p : ∀ k, k ∉ coordAsPlus T φ s := fun k hk ↦ hp ⟨k, hk⟩
    by_cases hm : (coordAsMinus T φ s).Nonempty
    · have hex_neg : ∃ i ∈ coordAsZero T φ s,
          Real.sin (φ i) < alphaCoeff T s * Real.sin (φ s) := by
        by_contra hno; push Not at hno
        obtain ⟨θ, ⟨h0, hpi⟩, hsin, hcos⟩ :=
          exists_cos_eq_mul_sin_pos (gammaMaxMinus T φ s hm + 1)
        refine contra_of_forall_inter_cos_lt T φ h_inter heq hs
          ⟨h0.le, hpi.trans (by linarith [Real.pi_pos])⟩ fun k hk ↦ ?_
        rcases mem_coordAs_trichotomy T φ hk with hk' | hk' | hk'
        · exact absurd hk' (hno_p k)
        · exact cos_lt_alpha_cos_of_coordAsMinus T φ hk'
            (by nlinarith [le_gammaMaxMinus T φ hm hk'])
        · have hne := sin_sub_alpha_mul_sin_ne_zero_of_mem_coordAsZero T φ hs hk0 hk1 hk'
          have hpos : 0 < Real.sin (φ k) - alphaCoeff T s * Real.sin (φ s) :=
            lt_of_le_of_ne (sub_nonneg.mpr (hno k hk')) hne.symm
          exact cos_lt_alpha_cos_of_coordAsZero T φ hk' (mul_pos hsin hpos)
      have hex_pos : ∃ j ∈ coordAsZero T φ s,
          alphaCoeff T s * Real.sin (φ s) < Real.sin (φ j) := by
        by_contra hno; push Not at hno
        obtain ⟨θ, ⟨hpi, h2pi⟩, hsin, hcos⟩ :=
          exists_cos_eq_mul_sin_neg (gammaMinMinus T φ s hm - 1)
        refine contra_of_forall_inter_cos_lt T φ h_inter heq hs
          ⟨hpi.le.trans' Real.pi_pos.le, h2pi⟩ fun k hk ↦ ?_
        rcases mem_coordAs_trichotomy T φ hk with hk' | hk' | hk'
        · exact absurd hk' (hno_p k)
        · exact cos_lt_alpha_cos_of_coordAsMinus T φ hk'
            (by nlinarith [gammaMinMinus_le T φ hm hk'])
        · have hne := sin_sub_alpha_mul_sin_ne_zero_of_mem_coordAsZero T φ hs hk0 hk1 hk'
          have hneg : Real.sin (φ k) - alphaCoeff T s * Real.sin (φ s) < 0 :=
            lt_of_le_of_ne (sub_nonpos.mpr (hno k hk')) hne
          exact cos_lt_alpha_cos_of_coordAsZero T φ hk' (mul_pos_of_neg_of_neg hsin hneg)
      obtain ⟨i, hi, hid⟩ := hex_neg; obtain ⟨j, hj, hjd⟩ := hex_pos
      have hij : i ≠ j := fun h ↦ by subst h; linarith
      refine ⟨?_, i, hi, j, hj, hij, mul_neg_of_neg_of_pos (sub_neg.mpr hid) (sub_pos.mpr hjd)⟩
      simpa [hij] using Finset.card_le_card (show ({i, j} : Finset (Fin m)) ⊆ coordAsZero T φ s
        from fun k hk ↦ by rcases Finset.mem_insert.mp hk with rfl | hk' <;>
          [exact hi; exact (Finset.mem_singleton.mp hk') ▸ hj])
    · have hno_m : ∀ k, k ∉ coordAsMinus T φ s := fun k hk ↦ hm ⟨k, hk⟩
      have hex_neg : ∃ i ∈ coordAsZero T φ s,
          Real.sin (φ i) < alphaCoeff T s * Real.sin (φ s) := by
        by_contra hno; push Not at hno
        refine contra_of_forall_inter_cos_lt T φ h_inter heq hs
          ⟨by positivity, by linarith [Real.pi_pos]⟩ (θ := Real.pi / 2) fun k hk ↦ ?_
        rcases mem_coordAs_trichotomy T φ hk with hk' | hk' | hk'
        · exact absurd hk' (hno_p k)
        · exact absurd hk' (hno_m k)
        · have hne := sin_sub_alpha_mul_sin_ne_zero_of_mem_coordAsZero T φ hs hk0 hk1 hk'
          have hpos : 0 < Real.sin (φ k) - alphaCoeff T s * Real.sin (φ s) :=
            lt_of_le_of_ne (sub_nonneg.mpr (hno k hk')) hne.symm
          exact cos_lt_alpha_cos_of_coordAsZero T φ hk'
            (by rw [Real.sin_pi_div_two, one_mul]; exact hpos)
      have hex_pos : ∃ j ∈ coordAsZero T φ s,
          alphaCoeff T s * Real.sin (φ s) < Real.sin (φ j) := by
        by_contra hno; push Not at hno
        refine contra_of_forall_inter_cos_lt T φ h_inter heq hs
          ⟨by positivity, by linarith [Real.pi_pos]⟩ (θ := 3 * Real.pi / 2) fun k hk ↦ ?_
        rcases mem_coordAs_trichotomy T φ hk with hk' | hk' | hk'
        · exact absurd hk' (hno_p k)
        · exact absurd hk' (hno_m k)
        · have hne := sin_sub_alpha_mul_sin_ne_zero_of_mem_coordAsZero T φ hs hk0 hk1 hk'
          have hneg : Real.sin (φ k) - alphaCoeff T s * Real.sin (φ s) < 0 :=
            lt_of_le_of_ne (sub_nonpos.mpr (hno k hk')) hne
          have hsin3 : Real.sin (3 * Real.pi / 2) = -1 := by
            rw [show (3 * Real.pi / 2 : ℝ) = Real.pi + Real.pi / 2 by ring, Real.sin_add,
              Real.sin_pi, Real.cos_pi, Real.sin_pi_div_two]; norm_num
          exact cos_lt_alpha_cos_of_coordAsZero T φ hk' (by rw [hsin3]; linarith)
      obtain ⟨i, hi, hid⟩ := hex_neg; obtain ⟨j, hj, hjd⟩ := hex_pos
      have hij : i ≠ j := fun h ↦ by subst h; linarith
      refine ⟨?_, i, hi, j, hj, hij, mul_neg_of_neg_of_pos (sub_neg.mpr hid) (sub_pos.mpr hjd)⟩
      simpa [hij] using Finset.card_le_card (show ({i, j} : Finset (Fin m)) ⊆ coordAsZero T φ s
        from fun k hk ↦ by rcases Finset.mem_insert.mp hk with rfl | hk' <;>
          [exact hi; exact (Finset.mem_singleton.mp hk') ▸ hj])

/-- **Repaired sharp entrywise equivalence for `(eq-gen)` (`\label{prop-gen}`, repaired)**:
over `ℂ` with `k₀, k₁ > 0`, `SatisfiesEqGen T φ h_inter` holds iff for each `s ∈ C`,
either `(1)` at least one of `A_s^+, A_s^-` is empty, `|A_s^0| ≥ 2`, and `A_s^0` contains
distinct `i, j` with `(sin φ_i - α_s sin φ_s)(sin φ_j - α_s sin φ_s) < 0`, or `(2)` both
`A_s^+, A_s^-` are nonempty,
`(gammaMinPlus ≤ gammaMaxMinus ∨ ∃ i ∈ A_s^0, sin φ_i < α_s sin φ_s)`, and
`(gammaMinMinus ≤ gammaMaxPlus ∨ ∃ i ∈ A_s^0, α_s sin φ_s < sin φ_i)`. -/
theorem l1Two_to_lInftyFin_satisfiesEqGen_iff {m : ℕ}
    (T : PiLp 1 (fun _ : Fin 2 ↦ ℂ) →L[ℂ] PiLp ∞ (fun _ : Fin m ↦ ℂ))
    (hk0 : 0 < ‖T (PiLp.single 1 0 (1 : ℂ))‖) (hk1 : 0 < ‖T (PiLp.single 1 1 (1 : ℂ))‖)
    (φ : Fin m → ℝ) (h_inter : (coordC11 T ∩ coordC21 T).Nonempty) :
    SatisfiesEqGen T φ h_inter ↔
      ∀ s ∈ coordC T,
        ((¬ (coordAsPlus T φ s).Nonempty ∨ ¬ (coordAsMinus T φ s).Nonempty) ∧
          2 ≤ (coordAsZero T φ s).card ∧
          ∃ i ∈ coordAsZero T φ s, ∃ j ∈ coordAsZero T φ s, i ≠ j ∧
            (Real.sin (φ i) - alphaCoeff T s * Real.sin (φ s)) *
              (Real.sin (φ j) - alphaCoeff T s * Real.sin (φ s)) < 0) ∨
        (∃ (hp : (coordAsPlus T φ s).Nonempty) (hm : (coordAsMinus T φ s).Nonempty),
          (gammaMinPlus T φ s hp ≤ gammaMaxMinus T φ s hm ∨
            ∃ i ∈ coordAsZero T φ s, Real.sin (φ i) < alphaCoeff T s * Real.sin (φ s)) ∧
          (gammaMinMinus T φ s hm ≤ gammaMaxPlus T φ s hp ∨
            ∃ i ∈ coordAsZero T φ s, alphaCoeff T s * Real.sin (φ s) < Real.sin (φ i))) := by
  constructor
  · intro heq s hs
    by_cases hpm : (coordAsPlus T φ s).Nonempty ∧ (coordAsMinus T φ s).Nonempty
    · obtain ⟨hp, hm⟩ := hpm; right; refine ⟨hp, hm, ?_, ?_⟩
      · by_contra hno; push Not at hno; obtain ⟨hlt, h0_ge⟩ := hno
        let u := (gammaMaxMinus T φ s hm + gammaMinPlus T φ s hp) / 2
        obtain ⟨θ, ⟨h0, hpi⟩, hsin, hcos⟩ := exists_cos_eq_mul_sin_pos u
        dsimp [u] at hcos
        refine contra_of_forall_inter_cos_lt T φ h_inter heq hs
          ⟨h0.le, hpi.trans (by linarith [Real.pi_pos])⟩ fun k hk ↦ ?_
        rcases mem_coordAs_trichotomy T φ hk with hk' | hk' | hk'
        · exact cos_lt_alpha_cos_of_coordAsPlus T φ hk'
            (by nlinarith [gammaMinPlus_le T φ hp hk'])
        · exact cos_lt_alpha_cos_of_coordAsMinus T φ hk'
            (by nlinarith [le_gammaMaxMinus T φ hm hk'])
        · have hne := sin_sub_alpha_mul_sin_ne_zero_of_mem_coordAsZero T φ hs hk0 hk1 hk'
          have hpos : 0 < Real.sin (φ k) - alphaCoeff T s * Real.sin (φ s) :=
            lt_of_le_of_ne (sub_nonneg.mpr (h0_ge k hk')) hne.symm
          exact cos_lt_alpha_cos_of_coordAsZero T φ hk' (mul_pos hsin hpos)
      · by_contra hno; push Not at hno; obtain ⟨hlt, h0_le⟩ := hno
        let u := (gammaMaxPlus T φ s hp + gammaMinMinus T φ s hm) / 2
        obtain ⟨θ, ⟨hpi, h2pi⟩, hsin, hcos⟩ := exists_cos_eq_mul_sin_neg u
        dsimp [u] at hcos
        refine contra_of_forall_inter_cos_lt T φ h_inter heq hs
          ⟨hpi.le.trans' Real.pi_pos.le, h2pi⟩ fun k hk ↦ ?_
        rcases mem_coordAs_trichotomy T φ hk with hk' | hk' | hk'
        · exact cos_lt_alpha_cos_of_coordAsPlus T φ hk'
            (by nlinarith [le_gammaMaxPlus T φ hp hk'])
        · exact cos_lt_alpha_cos_of_coordAsMinus T φ hk'
            (by nlinarith [gammaMinMinus_le T φ hm hk'])
        · have hne := sin_sub_alpha_mul_sin_ne_zero_of_mem_coordAsZero T φ hs hk0 hk1 hk'
          have hneg : Real.sin (φ k) - alphaCoeff T s * Real.sin (φ s) < 0 :=
            lt_of_le_of_ne (sub_nonpos.mpr (h0_le k hk')) hne
          exact cos_lt_alpha_cos_of_coordAsZero T φ hk' (mul_pos_of_neg_of_neg hsin hneg)
    · left; rw [not_and_or] at hpm
      exact ⟨hpm, (l1Two_to_lInftyFin_coordAs_dichotomy_of_satisfiesEqGen T hk0 hk1 φ h_inter heq
        hs).resolve_left fun ⟨hp, hm⟩ ↦ hpm.elim (fun h ↦ h hp) (fun h ↦ h hm)⟩
  · intro hcond; rw [satisfiesEqGen_def]; intro θ _ s hs
    rcases hcond s hs with ⟨_, _, i, hi, j, hj, _, hij_neg⟩ | ⟨hp, hm, hpos_c, hneg_c⟩
    · have hid : (Real.sin (φ i) - alphaCoeff T s * Real.sin (φ s)) < 0 ∧
          0 < (Real.sin (φ j) - alphaCoeff T s * Real.sin (φ s)) ∨
          0 < (Real.sin (φ i) - alphaCoeff T s * Real.sin (φ s)) ∧
          (Real.sin (φ j) - alphaCoeff T s * Real.sin (φ s)) < 0 :=
        mul_neg_iff.mp hij_neg |>.elim (fun ⟨a, b⟩ ↦ Or.inr ⟨a, b⟩) (fun ⟨a, b⟩ ↦ Or.inl ⟨a, b⟩)
      rcases le_total 0 (Real.sin θ) with hsin | hsin
      · rcases hid with ⟨hi', _⟩ | ⟨_, hj'⟩
        · exact (alpha_cos_le_cos_of_coordAsZero T φ hi (mul_nonpos_of_nonneg_of_nonpos hsin
            hi'.le)).trans (cos_le_maxCosInter T φ θ h_inter ((mem_coordAsZero T φ).mp hi).1)
        · exact (alpha_cos_le_cos_of_coordAsZero T φ hj (mul_nonpos_of_nonneg_of_nonpos hsin
            hj'.le)).trans (cos_le_maxCosInter T φ θ h_inter ((mem_coordAsZero T φ).mp hj).1)
      · rcases hid with ⟨_, hj'⟩ | ⟨hi', _⟩
        · exact (alpha_cos_le_cos_of_coordAsZero T φ hj (mul_nonpos_of_nonpos_of_nonneg hsin
            hj'.le)).trans (cos_le_maxCosInter T φ θ h_inter ((mem_coordAsZero T φ).mp hj).1)
        · exact (alpha_cos_le_cos_of_coordAsZero T φ hi (mul_nonpos_of_nonpos_of_nonneg hsin
            hi'.le)).trans (cos_le_maxCosInter T φ θ h_inter ((mem_coordAsZero T φ).mp hi).1)
    · rcases lt_trichotomy (Real.sin θ) 0 with hsin | hsin0 | hsin
      · rcases hneg_c with hle | ⟨i, hi, hi_sin⟩
        · obtain ⟨ip, hip, hip_eq⟩ := Finset.exists_mem_eq_sup' hp (slopeRatio T φ s)
          obtain ⟨im, him, him_eq⟩ := Finset.exists_mem_eq_inf' hm (slopeRatio T φ s)
          rcases le_or_gt (gammaMaxPlus T φ s hp * Real.sin θ) (Real.cos θ) with hge | hlt
          · refine (alpha_cos_le_cos_of_coordAsPlus T φ hip ?_).trans
              (cos_le_maxCosInter T φ θ h_inter ((mem_coordAsPlus T φ).mp hip).1)
            rwa [gammaMaxPlus_def, hip_eq] at hge
          · refine (alpha_cos_le_cos_of_coordAsMinus T φ him ?_).trans
              (cos_le_maxCosInter T φ θ h_inter ((mem_coordAsMinus T φ).mp him).1)
            have hcmp : gammaMaxPlus T φ s hp * Real.sin θ ≤
                gammaMinMinus T φ s hm * Real.sin θ := mul_le_mul_of_nonpos_right hle hsin.le
            rw [gammaMinMinus_def, him_eq] at hcmp; linarith
        · exact (alpha_cos_le_cos_of_coordAsZero T φ hi (mul_nonpos_of_nonpos_of_nonneg hsin.le
            (sub_nonneg.mpr hi_sin.le))).trans
            (cos_le_maxCosInter T φ θ h_inter ((mem_coordAsZero T φ).mp hi).1)
      · have hcos2 : Real.cos θ = 1 ∨ Real.cos θ = -1 :=
          sq_eq_one_iff.mp (by nlinarith [Real.sin_sq_add_cos_sq θ])
        rcases hcos2 with hc1 | hcm1
        · obtain ⟨i, hi⟩ := hp
          refine (alpha_cos_le_cos_of_coordAsPlus T φ hi ?_).trans
            (cos_le_maxCosInter T φ θ h_inter ((mem_coordAsPlus T φ).mp hi).1)
          rw [hsin0, mul_zero, hc1]; exact zero_le_one
        · obtain ⟨j, hj⟩ := hm
          refine (alpha_cos_le_cos_of_coordAsMinus T φ hj ?_).trans
            (cos_le_maxCosInter T φ θ h_inter ((mem_coordAsMinus T φ).mp hj).1)
          rw [hsin0, mul_zero, hcm1]; linarith
      · rcases hpos_c with hle | ⟨i, hi, hi_sin⟩
        · obtain ⟨ip, hip, hip_eq⟩ := Finset.exists_mem_eq_inf' hp (slopeRatio T φ s)
          obtain ⟨im, him, him_eq⟩ := Finset.exists_mem_eq_sup' hm (slopeRatio T φ s)
          rcases le_or_gt (gammaMinPlus T φ s hp * Real.sin θ) (Real.cos θ) with hge | hlt
          · refine (alpha_cos_le_cos_of_coordAsPlus T φ hip ?_).trans
              (cos_le_maxCosInter T φ θ h_inter ((mem_coordAsPlus T φ).mp hip).1)
            rwa [gammaMinPlus_def, hip_eq] at hge
          · refine (alpha_cos_le_cos_of_coordAsMinus T φ him ?_).trans
              (cos_le_maxCosInter T φ θ h_inter ((mem_coordAsMinus T φ).mp him).1)
            have hcmp : gammaMinPlus T φ s hp * Real.sin θ ≤
                gammaMaxMinus T φ s hm * Real.sin θ := mul_le_mul_of_nonneg_right hle hsin.le
            rw [gammaMaxMinus_def, him_eq] at hcmp; linarith
        · exact (alpha_cos_le_cos_of_coordAsZero T φ hi (mul_nonpos_of_nonneg_of_nonpos hsin.le
            (sub_nonpos.mpr hi_sin.le))).trans
            (cos_le_maxCosInter T φ θ h_inter ((mem_coordAsZero T φ).mp hi).1)

/-- **Paper's sufficient condition (`\label{prop-gen}`, sufficient part)**: if `k₀, k₁ > 0` and
every `s ∈ C` satisfies either `(1)` or `(2)((a) ∨ (b) ∨ (c))`, then `SatisfiesEqGen T φ h_inter`
holds. -/
theorem l1Two_to_lInftyFin_satisfiesEqGen_of_paper_propGen {m : ℕ}
    (T : PiLp 1 (fun _ : Fin 2 ↦ ℂ) →L[ℂ] PiLp ∞ (fun _ : Fin m ↦ ℂ))
    (hk0 : 0 < ‖T (PiLp.single 1 0 (1 : ℂ))‖) (hk1 : 0 < ‖T (PiLp.single 1 1 (1 : ℂ))‖)
    (φ : Fin m → ℝ) (h_inter : (coordC11 T ∩ coordC21 T).Nonempty)
    (hsuff : ∀ s ∈ coordC T,
      ((¬ (coordAsPlus T φ s).Nonempty ∨ ¬ (coordAsMinus T φ s).Nonempty) ∧
        2 ≤ (coordAsZero T φ s).card ∧
        ∃ i ∈ coordAsZero T φ s, ∃ j ∈ coordAsZero T φ s, i ≠ j ∧
          (Real.sin (φ i) - alphaCoeff T s * Real.sin (φ s)) *
            (Real.sin (φ j) - alphaCoeff T s * Real.sin (φ s)) < 0) ∨
      (∃ (hp : (coordAsPlus T φ s).Nonempty) (hm : (coordAsMinus T φ s).Nonempty),
        (gammaMinMinus T φ s hm = gammaMaxPlus T φ s hp) ∨
        (gammaMaxPlus T φ s hp < gammaMinMinus T φ s hm ∧
          ∃ i ∈ coordAsZero T φ s, alphaCoeff T s * Real.sin (φ s) < Real.sin (φ i)) ∨
        (gammaMinMinus T φ s hm < gammaMaxPlus T φ s hp ∧
          ∃ i ∈ coordAsZero T φ s, Real.sin (φ i) < alphaCoeff T s * Real.sin (φ s)))) :
    SatisfiesEqGen T φ h_inter := by
  refine (l1Two_to_lInftyFin_satisfiesEqGen_iff T hk0 hk1 φ h_inter).mpr fun s hs ↦ ?_
  rcases hsuff s hs with h1 | ⟨hp, hm, ha | ⟨hb1, hb2⟩ | ⟨hc1, hc2⟩⟩
  · exact Or.inl h1
  · refine Or.inr ⟨hp, hm, Or.inl ?_, Or.inl ha.le⟩
    exact (gammaMinPlus_le_gammaMaxPlus T φ s hp).trans
      (ha.symm.trans_le (gammaMinMinus_le_gammaMaxMinus T φ s hm))
  · refine Or.inr ⟨hp, hm, Or.inl ?_, Or.inr hb2⟩
    exact (gammaMinPlus_le_gammaMaxPlus T φ s hp).trans
      (hb1.le.trans (gammaMinMinus_le_gammaMaxMinus T φ s hm))
  · exact Or.inr ⟨hp, hm, Or.inr hc2, Or.inl hc1.le⟩

end PropGenSection

/-! ### Explicit matrix constructor, `4 × 2` counterexample, and `3 × 2` example -/

section CounterexampleAndExample

private noncomputable def twoColOp {m : ℕ} [NeZero m] (M : Fin m → Fin 2 → ℂ) :
    PiLp 1 (fun _ : Fin 2 ↦ ℂ) →L[ℂ] PiLp ∞ (fun _ : Fin m ↦ ℂ) :=
  LinearMap.mkContinuous
    ({ toFun := fun x ↦ WithLp.toLp ∞ (fun i ↦ M i 0 * x 0 + M i 1 * x 1)
       map_add' := fun x y ↦ by
         ext i
         change M i 0 * (x 0 + y 0) + M i 1 * (x 1 + y 1) =
           (M i 0 * x 0 + M i 1 * x 1) + (M i 0 * y 0 + M i 1 * y 1)
         ring
       map_smul' := fun c x ↦ by
         ext i
         change M i 0 * (c * x 0) + M i 1 * (c * x 1) =
           c * (M i 0 * x 0 + M i 1 * x 1)
         ring } : PiLp 1 (fun _ : Fin 2 ↦ ℂ) →ₗ[ℂ] PiLp ∞ (fun _ : Fin m ↦ ℂ))
    (∑ i : Fin m, (‖M i 0‖ + ‖M i 1‖)) fun x ↦ by
      rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]
      change ‖WithLp.toLp ∞ (fun i ↦ M i 0 * x 0 + M i 1 * x 1)‖ ≤ _
      rw [PiLp.norm_eq_ciSup]; refine ciSup_le fun i ↦ ?_
      have h1 : ‖M i 0 * x 0 + M i 1 * x 1‖ ≤ (‖M i 0‖ + ‖M i 1‖) * (‖x 0‖ + ‖x 1‖) := by
        calc ‖M i 0 * x 0 + M i 1 * x 1‖
            ≤ ‖M i 0 * x 0‖ + ‖M i 1 * x 1‖ := norm_add_le _ _
          _ = ‖M i 0‖ * ‖x 0‖ + ‖M i 1‖ * ‖x 1‖ := by rw [norm_mul, norm_mul]
          _ ≤ (‖M i 0‖ + ‖M i 1‖) * (‖x 0‖ + ‖x 1‖) := by
            nlinarith [norm_nonneg (M i 0), norm_nonneg (M i 1),
              norm_nonneg (x 0), norm_nonneg (x 1)]
      have h2 : ‖M i 0‖ + ‖M i 1‖ ≤ ∑ k : Fin m, (‖M k 0‖ + ‖M k 1‖) :=
        Finset.single_le_sum (f := fun k : Fin m ↦ ‖M k 0‖ + ‖M k 1‖)
          (fun k _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ i)
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (add_nonneg (norm_nonneg _) (norm_nonneg _)))

private lemma twoColOp_single_zero {m : ℕ} [NeZero m] (M : Fin m → Fin 2 → ℂ) (i : Fin m) :
    twoColOp M (PiLp.single 1 0 (1 : ℂ)) i = M i 0 := by
  change M i 0 * (PiLp.single 1 0 (1 : ℂ) : PiLp 1 (fun _ : Fin 2 ↦ ℂ)) 0 +
    M i 1 * (PiLp.single 1 0 (1 : ℂ) : PiLp 1 (fun _ : Fin 2 ↦ ℂ)) 1 = M i 0
  simp

private lemma twoColOp_single_one {m : ℕ} [NeZero m] (M : Fin m → Fin 2 → ℂ) (i : Fin m) :
    twoColOp M (PiLp.single 1 1 (1 : ℂ)) i = M i 1 := by
  change M i 0 * (PiLp.single 1 1 (1 : ℂ) : PiLp 1 (fun _ : Fin 2 ↦ ℂ)) 0 +
    M i 1 * (PiLp.single 1 1 (1 : ℂ) : PiLp 1 (fun _ : Fin 2 ↦ ℂ)) 1 = M i 1
  simp

private lemma norm_twoColOp_single_eq_one {m : ℕ} [NeZero m] (M : Fin m → Fin 2 → ℂ) (j : Fin 2)
    (h0 : ‖M 0 j‖ = 1) (hle : ∀ i, ‖M i j‖ ≤ 1) :
    ‖twoColOp M (PiLp.single 1 j (1 : ℂ))‖ = 1 := by
  refine le_antisymm ?_ ?_
  · rw [PiLp.norm_eq_ciSup]; refine ciSup_le fun i ↦ ?_
    fin_cases j <;> dsimp
    · rw [twoColOp_single_zero]; exact hle i
    · rw [twoColOp_single_one]; exact hle i
  · have h := PiLp.norm_apply_le (twoColOp M (PiLp.single 1 j (1 : ℂ))) 0
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · rw [twoColOp_single_zero] at h; rwa [h0] at h
    · rw [twoColOp_single_one] at h; rwa [h0] at h

/-- **Counterexample to necessity in `\label{prop-gen}`**: the `4 × 2` complex matrix with rows
`(1, 1)`, `(1, e^{i 2π/3})`, `(1, e^{i 4π/3})`, `(1, -1/4)` satisfies `(eq-gen)` and preserves
parallel pairs, yet has `A₃^+ = {0}`, `A₃^- = {1, 2}`, `A₃^0 = ∅`, and `γ_min < γ_max`. -/
theorem exists_counterexample_propGen_necessity :
    ∃ (T : PiLp 1 (fun _ : Fin 2 ↦ ℂ) →L[ℂ] PiLp ∞ (fun _ : Fin 4 ↦ ℂ)) (φ : Fin 4 → ℝ)
      (h_inter : (coordC11 T ∩ coordC21 T).Nonempty),
      0 < ‖T (PiLp.single 1 0 (1 : ℂ))‖ ∧ 0 < ‖T (PiLp.single 1 1 (1 : ℂ))‖ ∧
      (∀ i, T (PiLp.single 1 0 (1 : ℂ)) i = (‖T (PiLp.single 1 0 (1 : ℂ)) i‖ : ℂ)) ∧
      (∀ i, T (PiLp.single 1 1 (1 : ℂ)) i =
        (‖T (PiLp.single 1 1 (1 : ℂ)) i‖ : ℂ) * rclikePhase ℂ (φ i)) ∧
      SatisfiesEqGen T φ h_inter ∧ PreservesParallelPairs ℂ T ∧
      ∃ s ∈ coordC T, ∃ (hp : (coordAsPlus T φ s).Nonempty) (hm : (coordAsMinus T φ s).Nonempty),
        coordAsZero T φ s = ∅ ∧ gammaMinMinus T φ s hm < gammaMaxPlus T φ s hp := by
  let M : Fin 4 → Fin 2 → ℂ := ![
    ![1, 1],
    ![1, Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I)],
    ![1, Complex.exp (((4 * Real.pi / 3 : ℝ) : ℂ) * Complex.I)],
    ![1, (-1 / 4 : ℂ)]]
  let T := twoColOp M
  let φ : Fin 4 → ℝ := ![0, 2 * Real.pi / 3, 4 * Real.pi / 3, Real.pi]
  have hn0 : ∀ i : Fin 4, ‖M i 0‖ = 1 := fun i ↦ by fin_cases i <;> simp [M]
  have hn1 : ∀ i : Fin 4, ‖M i 1‖ = if i = 3 then 1 / 4 else 1 := fun i ↦ by
    fin_cases i
    · simp [M]
    · simpa [M] using Complex.norm_exp_ofReal_mul_I (2 * Real.pi / 3)
    · simpa [M] using Complex.norm_exp_ofReal_mul_I (4 * Real.pi / 3)
    · simp [M]
  have hk0 : ‖T (PiLp.single 1 0 (1 : ℂ))‖ = 1 :=
    norm_twoColOp_single_eq_one M 0 (hn0 0) fun i ↦ (hn0 i).le
  have hk1 : ‖T (PiLp.single 1 1 (1 : ℂ))‖ = 1 :=
    norm_twoColOp_single_eq_one M 1 (by simpa using hn1 0) fun i ↦ by
      rw [hn1 i]; split_ifs <;> norm_num
  have h0 : ∀ i, T (PiLp.single 1 0 (1 : ℂ)) i =
      (‖T (PiLp.single 1 0 (1 : ℂ)) i‖ : ℂ) := fun i ↦ by
    rw [twoColOp_single_zero, hn0 i]; fin_cases i <;> simp [M]
  have hφ : ∀ i, T (PiLp.single 1 1 (1 : ℂ)) i =
      (‖T (PiLp.single 1 1 (1 : ℂ)) i‖ : ℂ) * rclikePhase ℂ (φ i) := fun i ↦ by
    rw [twoColOp_single_one, hn1 i]; fin_cases i
    · simp [M, φ]
    · simp [M, φ, rclikePhase_complex]
    · simp [M, φ, rclikePhase_complex]
    · simp [M, φ, rclikePhase_pi]; norm_num
  have hnt1 : ∀ i : Fin 4,
      ‖T (PiLp.single 1 1 (1 : ℂ)) i‖ = if i = 3 then 1 / 4 else 1 := fun i ↦ by
    rw [twoColOp_single_one, hn1 i]
  have h_inter_eq : coordC11 T ∩ coordC21 T = {0, 1, 2} := by
    ext i; rw [Finset.mem_inter, mem_coordC11, mem_coordC21, hk0, hk1, twoColOp_single_zero,
      hn0 i, hnt1 i]
    fin_cases i <;> simp
  have hC_eq : coordC T = {3} := by
    ext i; rw [mem_coordC, h_inter_eq]; fin_cases i <;> simp
  have h_inter : (coordC11 T ∩ coordC21 T).Nonempty := ⟨0, by rw [h_inter_eq]; simp⟩
  have hα3 : alphaCoeff T 3 = 1 / 4 := by
    rw [alphaCoeff_def, hk0, hk1, twoColOp_single_zero, hn0 3, hnt1 3]; simp
  have hcos1 : Real.cos (φ 1) = -1 / 2 := by
    change Real.cos (2 * Real.pi / 3) = -1 / 2
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; ring
  have hcos2 : Real.cos (φ 2) = -1 / 2 := by
    change Real.cos (4 * Real.pi / 3) = -1 / 2
    rw [show (4 * Real.pi / 3 : ℝ) = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_three]; ring
  have hsin1 : Real.sin (φ 1) = Real.sqrt 3 / 2 := by
    change Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have hsin2 : Real.sin (φ 2) = -Real.sqrt 3 / 2 := by
    change Real.sin (4 * Real.pi / 3) = -Real.sqrt 3 / 2
    rw [show (4 * Real.pi / 3 : ℝ) = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_three]; ring
  have hcos0 : Real.cos (φ 0) = 1 := Real.cos_zero
  have hcos3 : Real.cos (φ 3) = -1 := Real.cos_pi
  have h0_plus : (0 : Fin 4) ∈ coordAsPlus T φ 3 := (mem_coordAsPlus T φ).mpr
    ⟨by rw [h_inter_eq]; simp, by rw [hcos0, hcos3, hα3]; norm_num⟩
  have h1_minus : (1 : Fin 4) ∈ coordAsMinus T φ 3 := (mem_coordAsMinus T φ).mpr
    ⟨by rw [h_inter_eq]; simp, by rw [hcos1, hcos3, hα3]; norm_num⟩
  have h2_minus : (2 : Fin 4) ∈ coordAsMinus T φ 3 := (mem_coordAsMinus T φ).mpr
    ⟨by rw [h_inter_eq]; simp, by rw [hcos2, hcos3, hα3]; norm_num⟩
  have hp : (coordAsPlus T φ 3).Nonempty := ⟨0, h0_plus⟩
  have hm : (coordAsMinus T φ 3).Nonempty := ⟨1, h1_minus⟩
  have hzero_empty : coordAsZero T φ 3 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro i hi
    rw [mem_coordAsZero, h_inter_eq] at hi
    rcases hi with ⟨hi_mem, hi_cos⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi_mem
    rcases hi_mem with rfl | rfl | rfl
    · rw [hcos0, hcos3, hα3] at hi_cos; norm_num at hi_cos
    · rw [hcos1, hcos3, hα3] at hi_cos; norm_num at hi_cos
    · rw [hcos2, hcos3, hα3] at hi_cos; norm_num at hi_cos
  have hs0 : slopeRatio T φ 3 0 = 0 := by simp [slopeRatio_def, φ]
  have hs1 : slopeRatio T φ 3 1 = -2 * Real.sqrt 3 := by
    rw [slopeRatio_def, hsin1, hcos1, hα3]; simp [φ]; ring
  have hs2 : slopeRatio T φ 3 2 = 2 * Real.sqrt 3 := by
    rw [slopeRatio_def, hsin2, hcos2, hα3]; simp [φ]; ring
  have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hk0_pos : 0 < ‖T (PiLp.single 1 0 (1 : ℂ))‖ := by rw [hk0]; exact one_pos
  have hk1_pos : 0 < ‖T (PiLp.single 1 1 (1 : ℂ))‖ := by rw [hk1]; exact one_pos
  have heq : SatisfiesEqGen T φ h_inter := by
    refine (l1Two_to_lInftyFin_satisfiesEqGen_iff T hk0_pos hk1_pos φ h_inter).mpr fun s hs ↦ ?_
    rw [hC_eq, Finset.mem_singleton] at hs; subst hs
    refine Or.inr ⟨hp, hm, Or.inl ?_, Or.inl ?_⟩
    · exact (gammaMinPlus_le T φ hp h0_plus).trans (by
        have hle := le_gammaMaxMinus T φ hm h2_minus; linarith [hs0, hs2])
    · exact (gammaMinMinus_le T φ hm h1_minus).trans (by
        have hle := le_gammaMaxPlus T φ hp h0_plus; linarith [hs0, hs1])
  have hpar : PreservesParallelPairs ℂ T := by
    have hcard : (coordC11 T ∩ coordC21 T).card = 3 := by rw [h_inter_eq]; decide
    refine l1Two_to_lInftyFin_preservesParallelPairs_of_card_or_cos T hk0_pos hk1_pos h0 φ hφ
      (Or.inr ⟨by omega, by omega, fun _ ↦ ⟨h_inter, ⟨3, by rw [hC_eq]; simp⟩,
        (satisfiesEqGen_iff_sup' T φ h_inter ⟨3, by rw [hC_eq]; simp⟩).mp heq⟩,
        fun h0' ↦ absurd h0' Complex.I_ne_zero⟩)
  refine ⟨T, φ, h_inter, hk0_pos, hk1_pos, h0, hφ, heq, hpar, 3, by rw [hC_eq]; simp,
    hp, hm, hzero_empty, ?_⟩
  have h1 := gammaMinMinus_le T φ hm h1_minus; have h2 := le_gammaMaxPlus T φ hp h0_plus
  linarith [hs0, hs1]

private noncomputable def propGenExampleMat : Fin 3 → Fin 2 → ℂ := ![
  ![1, Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I)],
  ![1, Complex.exp (((5 * Real.pi / 3 : ℝ) : ℂ) * Complex.I)],
  ![1, (1 / 2 : ℂ)]]

/-- The explicit `3 × 2` complex matrix from the Example (`L1225--1234`) of `arXiv:2606.03281v1`
with rows `(1, e^{i π/3})`, `(1, e^{i 5π/3})`, `(1, 1/2)`. -/
noncomputable def propGenExampleOp :
    PiLp 1 (fun _ : Fin 2 ↦ ℂ) →L[ℂ] PiLp ∞ (fun _ : Fin 3 ↦ ℂ) :=
  twoColOp propGenExampleMat

/-- Verification of the Example (`L1225--1234`): `propGenExampleOp` preserves parallel pairs via
`\label{prop-gen}` and `\label{cor-03}`. -/
theorem propGenExampleOp_preservesParallelPairs :
    PreservesParallelPairs ℂ propGenExampleOp := by
  let φ : Fin 3 → ℝ := ![Real.pi / 3, 5 * Real.pi / 3, 0]
  have hn0 : ∀ i : Fin 3, ‖propGenExampleMat i 0‖ = 1 := fun i ↦ by
    fin_cases i <;> simp [propGenExampleMat]
  have hn1 : ∀ i : Fin 3, ‖propGenExampleMat i 1‖ = if i = 2 then 1 / 2 else 1 := fun i ↦ by
    fin_cases i
    · simpa [propGenExampleMat] using Complex.norm_exp_ofReal_mul_I (Real.pi / 3)
    · simpa [propGenExampleMat] using Complex.norm_exp_ofReal_mul_I (5 * Real.pi / 3)
    · simp [propGenExampleMat]
  have hk0 : ‖propGenExampleOp (PiLp.single 1 0 (1 : ℂ))‖ = 1 := by
    dsimp [propGenExampleOp]
    exact norm_twoColOp_single_eq_one propGenExampleMat 0 (hn0 0) fun i ↦ (hn0 i).le
  have hk1 : ‖propGenExampleOp (PiLp.single 1 1 (1 : ℂ))‖ = 1 := by
    dsimp [propGenExampleOp]
    exact norm_twoColOp_single_eq_one propGenExampleMat 1 (by simpa using hn1 0) fun i ↦ by
      rw [hn1 i]; split_ifs <;> norm_num
  have h0 : ∀ i, propGenExampleOp (PiLp.single 1 0 (1 : ℂ)) i =
      (‖propGenExampleOp (PiLp.single 1 0 (1 : ℂ)) i‖ : ℂ) := fun i ↦ by
    dsimp [propGenExampleOp]
    rw [twoColOp_single_zero, hn0 i]; fin_cases i <;> simp [propGenExampleMat]
  have hφ : ∀ i, propGenExampleOp (PiLp.single 1 1 (1 : ℂ)) i =
      (‖propGenExampleOp (PiLp.single 1 1 (1 : ℂ)) i‖ : ℂ) * rclikePhase ℂ (φ i) := fun i ↦ by
    dsimp [propGenExampleOp]
    rw [twoColOp_single_one, hn1 i]; fin_cases i
    · simp [propGenExampleMat, φ, rclikePhase_complex]
    · simp [propGenExampleMat, φ, rclikePhase_complex]
    · simp [propGenExampleMat, φ]
  have hnt1 : ∀ i : Fin 3,
      ‖propGenExampleOp (PiLp.single 1 1 (1 : ℂ)) i‖ = if i = 2 then 1 / 2 else 1 := fun i ↦ by
    dsimp [propGenExampleOp]; rw [twoColOp_single_one, hn1 i]
  have h_inter_eq : coordC11 propGenExampleOp ∩ coordC21 propGenExampleOp = {0, 1} := by
    ext i; rw [Finset.mem_inter, mem_coordC11, mem_coordC21, hk0, hk1]
    have ht0 : propGenExampleOp (PiLp.single 1 0 (1 : ℂ)) i = propGenExampleMat i 0 := by
      dsimp [propGenExampleOp]; exact twoColOp_single_zero propGenExampleMat i
    rw [ht0, hn0 i, hnt1 i]; fin_cases i <;> simp
  have hC_eq : coordC propGenExampleOp = {2} := by
    ext i; rw [mem_coordC, h_inter_eq]; fin_cases i <;> simp
  have h_inter : (coordC11 propGenExampleOp ∩ coordC21 propGenExampleOp).Nonempty :=
    ⟨0, by rw [h_inter_eq]; simp⟩
  have hC : (coordC propGenExampleOp).Nonempty := ⟨2, by rw [hC_eq]; simp⟩
  have hα2 : alphaCoeff propGenExampleOp 2 = 1 / 2 := by
    rw [alphaCoeff_def, hk0, hk1]
    have ht0 : propGenExampleOp (PiLp.single 1 0 (1 : ℂ)) 2 = propGenExampleMat 2 0 := by
      dsimp [propGenExampleOp]; exact twoColOp_single_zero propGenExampleMat 2
    rw [ht0, hn0 2, hnt1 2]; simp
  have hcos0 : Real.cos (φ 0) = 1 / 2 := Real.cos_pi_div_three
  have hcos1 : Real.cos (φ 1) = 1 / 2 := by
    change Real.cos (5 * Real.pi / 3) = 1 / 2
    rw [show (5 * Real.pi / 3 : ℝ) = 2 * Real.pi - Real.pi / 3 by ring, Real.cos_two_pi_sub,
      Real.cos_pi_div_three]
  have hcos2 : Real.cos (φ 2) = 1 := Real.cos_zero
  have hsin1 : Real.sin (φ 1) = -Real.sqrt 3 / 2 := by
    change Real.sin (5 * Real.pi / 3) = -Real.sqrt 3 / 2
    rw [show (5 * Real.pi / 3 : ℝ) = 2 * Real.pi - Real.pi / 3 by ring, Real.sin_two_pi_sub,
      Real.sin_pi_div_three]; ring
  have hk0_pos : 0 < ‖propGenExampleOp (PiLp.single 1 0 (1 : ℂ))‖ := by rw [hk0]; exact one_pos
  have hk1_pos : 0 < ‖propGenExampleOp (PiLp.single 1 1 (1 : ℂ))‖ := by rw [hk1]; exact one_pos
  have heq : SatisfiesEqGen propGenExampleOp φ h_inter := by
    refine l1Two_to_lInftyFin_satisfiesEqGen_of_paper_propGen propGenExampleOp hk0_pos hk1_pos φ
      h_inter fun s hs ↦ ?_
    rw [hC_eq, Finset.mem_singleton] at hs; subst hs
    have hA0 : coordAsZero propGenExampleOp φ 2 = {0, 1} := by
      ext i; rw [mem_coordAsZero, h_inter_eq]; fin_cases i <;> simp [hα2, hcos0, hcos1, hcos2]
    have hAp : ¬ (coordAsPlus propGenExampleOp φ 2).Nonempty := fun ⟨i, hi⟩ ↦ by
      rw [mem_coordAsPlus, h_inter_eq] at hi
      rcases hi with ⟨hi_mem, hlt⟩; fin_cases i <;> simp [hα2, hcos0, hcos1, hcos2] at hi_mem hlt
    have h0_mem : (0 : Fin 3) ∈ coordAsZero propGenExampleOp φ 2 := by rw [hA0]; simp
    have h1_mem : (1 : Fin 3) ∈ coordAsZero propGenExampleOp φ 2 := by rw [hA0]; simp
    refine Or.inl ⟨Or.inl hAp, by rw [hA0]; decide, 0, h0_mem, 1, h1_mem, by decide, ?_⟩
    have hsin0 : Real.sin (φ 0) = Real.sqrt 3 / 2 := Real.sin_pi_div_three
    have hsin2 : Real.sin (φ 2) = 0 := Real.sin_zero
    rw [hsin0, hsin1, hsin2, mul_zero, sub_zero, sub_zero]
    nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  have hcard : (coordC11 propGenExampleOp ∩ coordC21 propGenExampleOp).card = 2 := by
    rw [h_inter_eq]; decide
  exact l1Two_to_lInftyFin_preservesParallelPairs_of_card_or_cos propGenExampleOp hk0_pos hk1_pos
    h0 φ hφ (Or.inr ⟨by omega, by omega, fun _ ↦ ⟨h_inter, hC,
      (satisfiesEqGen_iff_sup' propGenExampleOp φ h_inter hC).mp heq⟩,
      fun h0' ↦ absurd h0' Complex.I_ne_zero⟩)

end CounterexampleAndExample

end Papers.arxiv_2606_03281
