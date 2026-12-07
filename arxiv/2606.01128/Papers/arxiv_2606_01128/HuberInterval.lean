module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tehila Dahan, Bassel Hamoud, Roie Reshef,
   Martin Jaggi, Kfir Y. Levy, "Local MixVR: Breaking the Communication-Sample Dependence in
   Distributed Learning", arXiv:2606.01128v1, https://arxiv.org/abs/2606.01128. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_01128.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 1-smooth convex Huber loss and kernel-verified interval enclosure (`arXiv:2606.01128v1`)

This module provides:
1. Elementary properties of the 1-smooth convex Huber loss `huberLoss δ` and its clamped
   derivative `huberGrad δ` (`HasDerivAt`, `HasGradientAt`, `ConvexOn`, `LipschitzWith 1`,
   global minimizer at `0`).
2. The deterministic 1D Huber trajectory `detHuberRun` of Algorithm 3 (`M = 1`, `K = 1`, `η = 1/2`)
   and its exact identification with `localMixVRRun`.
3. A checkpointed, kernel-verified fixed-point integer interval arithmetic engine (`scale = 10^13`)
   proving `2 < (detHuberRun (31 / 1250) 49).1 ^ 2` (for the `lem:dist` counterexample at `t = 50`)
   and `∀ m ≤ 774, |(detHuberRun (11 / 1000) m).2| ≤ 1` together with
   `79200 < detHuberWeightedSum (11 / 1000) 774` (for `lem:error-bound` at `t = 775`) via `decide`.
-/

public section

open Finset Filter Topology
open scoped RealInnerProductSpace NNReal Gradient

namespace Papers.arxiv_2606_01128

/-! ### 1. The 1-smooth convex Huber loss -/

section HuberLoss

/-- Scalar Huber loss with transition threshold `δ`: quadratic `x² / 2` on `|x| ≤ δ` and linear
`δ (|x| - δ / 2)` outside. -/
@[expose] noncomputable def huberLoss (δ x : ℝ) : ℝ :=
  if |x| ≤ δ then x ^ 2 / 2 else δ * (|x| - δ / 2)

/-- Derivative (clamped identity) of the Huber loss: `max (-δ) (min δ x)`. -/
@[expose] noncomputable def huberGrad (δ x : ℝ) : ℝ :=
  max (-δ) (min δ x)

theorem abs_huberGrad_le {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ) : |huberGrad δ x| ≤ δ := by
  unfold huberGrad
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem huberGrad_eq_self {δ x : ℝ} (hx : |x| ≤ δ) : huberGrad δ x = x := by
  have ⟨h1, h2⟩ := abs_le.1 hx
  unfold huberGrad
  rw [min_eq_right h2, max_eq_right h1]

theorem huberGrad_zero {δ : ℝ} (hδ : 0 ≤ δ) : huberGrad δ 0 = 0 :=
  huberGrad_eq_self (by simpa using hδ)

theorem huberLoss_zero {δ : ℝ} (hδ : 0 ≤ δ) : huberLoss δ 0 = 0 := by
  unfold huberLoss
  simp [hδ]

theorem lipschitzWith_huberGrad (δ : ℝ) : LipschitzWith 1 (huberGrad δ) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  unfold huberGrad
  have h1 : ∀ a b : ℝ, max (-δ) (min δ a) - max (-δ) (min δ b) ≤ |a - b| := by
    intro a b
    have hab : a - b ≤ |a - b| := le_abs_self (a - b)
    have hnn : 0 ≤ |a - b| := abs_nonneg (a - b)
    have hmin : min δ a - min δ b ≤ |a - b| := by
      rcases le_total δ a with ha | ha <;> rcases le_total δ b with hb | hb
      · rw [min_eq_left ha, min_eq_left hb]; linarith
      · rw [min_eq_left ha, min_eq_right hb]; linarith
      · rw [min_eq_right ha, min_eq_left hb]; linarith
      · rw [min_eq_right ha, min_eq_right hb]; linarith
    rcases le_total (-δ) (min δ a) with ha | ha <;> rcases le_total (-δ) (min δ b) with hb | hb
    · rw [max_eq_right ha, max_eq_right hb]; exact hmin
    · rw [max_eq_right ha, max_eq_left hb]; linarith
    · rw [max_eq_left ha, max_eq_right hb]; linarith
    · rw [max_eq_left ha, max_eq_left hb]; linarith
  rw [abs_le]
  refine ⟨?_, h1 x y⟩
  have := h1 y x
  rw [abs_sub_comm] at this
  linarith

theorem continuous_huberGrad (δ : ℝ) : Continuous (huberGrad δ) :=
  (lipschitzWith_huberGrad δ).continuous

/-- Global quadratic sandwich for `huberLoss δ`: for all `x, y : ℝ` and `δ ≥ 0`,
`0 ≤ huberLoss δ y - huberLoss δ x - huberGrad δ x * (y - x) ≤ (y - x)² / 2`. -/
theorem huberLoss_sub_linear_bounds {δ : ℝ} (hδ : 0 ≤ δ) (x y : ℝ) :
    0 ≤ huberLoss δ y - huberLoss δ x - huberGrad δ x * (y - x) ∧
      huberLoss δ y - huberLoss δ x - huberGrad δ x * (y - x) ≤ (y - x) ^ 2 / 2 := by
  have hval : ∀ u : ℝ,
      (u ≤ -δ → huberLoss δ u = δ * (-u - δ / 2) ∧ huberGrad δ u = -δ) ∧
      (-δ ≤ u ∧ u ≤ δ → huberLoss δ u = u ^ 2 / 2 ∧ huberGrad δ u = u) ∧
      (δ ≤ u → huberLoss δ u = δ * (u - δ / 2) ∧ huberGrad δ u = δ) := by
    intro u
    refine ⟨fun hu => ?_, fun hu => ?_, fun hu => ?_⟩
    · constructor
      · unfold huberLoss
        rw [abs_of_nonpos (by linarith)]
        split_ifs with h
        · have : u = -δ := by linarith
          subst this; ring
        · rfl
      · unfold huberGrad
        rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    · constructor
      · unfold huberLoss
        simp [abs_le.2 hu]
      · exact huberGrad_eq_self (abs_le.2 hu)
    · constructor
      · unfold huberLoss
        rw [abs_of_nonneg (by linarith)]
        split_ifs with h
        · have : u = δ := by linarith
          subst this; ring
        · rfl
      · unfold huberGrad
        rw [min_eq_left hu, max_eq_right (by linarith)]
  rcases le_total x (-δ) with hx1 | hx1
  · obtain ⟨hfx, hgx⟩ := (hval x).1 hx1
    rcases le_total y (-δ) with hy1 | hy1
    · obtain ⟨hfy, _⟩ := (hval y).1 hy1
      rw [hfx, hfy, hgx]; constructor <;> nlinarith [sq_nonneg (y - x)]
    · rcases le_total y δ with hy2 | hy2
      · obtain ⟨hfy, _⟩ := (hval y).2.1 ⟨hy1, hy2⟩
        rw [hfx, hfy, hgx]; constructor <;> nlinarith [sq_nonneg (y + δ), sq_nonneg (y - x)]
      · obtain ⟨hfy, _⟩ := (hval y).2.2 hy2
        rw [hfx, hfy, hgx]; constructor <;> nlinarith [sq_nonneg (y - x), sq_nonneg (y - δ)]
  · rcases le_total x δ with hx2 | hx2
    · obtain ⟨hfx, hgx⟩ := (hval x).2.1 ⟨hx1, hx2⟩
      rcases le_total y (-δ) with hy1 | hy1
      · obtain ⟨hfy, _⟩ := (hval y).1 hy1
        rw [hfx, hfy, hgx]; constructor <;> nlinarith [sq_nonneg (x + δ), sq_nonneg (y + δ)]
      · rcases le_total y δ with hy2 | hy2
        · obtain ⟨hfy, _⟩ := (hval y).2.1 ⟨hy1, hy2⟩
          rw [hfx, hfy, hgx]; constructor <;> nlinarith [sq_nonneg (y - x)]
        · obtain ⟨hfy, _⟩ := (hval y).2.2 hy2
          rw [hfx, hfy, hgx]; constructor <;> nlinarith [sq_nonneg (x - δ), sq_nonneg (y - δ)]
    · obtain ⟨hfx, hgx⟩ := (hval x).2.2 hx2
      rcases le_total y (-δ) with hy1 | hy1
      · obtain ⟨hfy, _⟩ := (hval y).1 hy1
        rw [hfx, hfy, hgx]; constructor <;> nlinarith [sq_nonneg (y - x), sq_nonneg (y + δ)]
      · rcases le_total y δ with hy2 | hy2
        · obtain ⟨hfy, _⟩ := (hval y).2.1 ⟨hy1, hy2⟩
          rw [hfx, hfy, hgx]; constructor <;> nlinarith [sq_nonneg (y - δ), sq_nonneg (y - x)]
        · obtain ⟨hfy, _⟩ := (hval y).2.2 hy2
          rw [hfx, hfy, hgx]; constructor <;> nlinarith [sq_nonneg (y - x)]

theorem hasDerivAt_huberLoss {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ) :
    HasDerivAt (huberLoss δ) (huberGrad δ x) x := by
  rw [hasDerivAt_iff_tendsto]
  refine squeeze_zero (g := fun y : ℝ => ‖y - x‖ / 2)
    (fun y => by positivity) (fun y => ?_) ?_
  · have hb := huberLoss_sub_linear_bounds hδ x y
    have habs : ‖huberLoss δ y - huberLoss δ x - (y - x) • huberGrad δ x‖ ≤ (y - x) ^ 2 / 2 := by
      rw [smul_eq_mul, mul_comm (y - x), Real.norm_eq_abs, abs_of_nonneg hb.1]
      exact hb.2
    calc ‖y - x‖⁻¹ * ‖huberLoss δ y - huberLoss δ x - (y - x) • huberGrad δ x‖
        ≤ ‖y - x‖⁻¹ * ((y - x) ^ 2 / 2) := mul_le_mul_of_nonneg_left habs (by positivity)
      _ ≤ ‖y - x‖ / 2 := by
          by_cases h : y - x = 0
          · simp [h]
          · have hpos : 0 < ‖y - x‖ := norm_pos_iff.2 h
            rw [show (y - x) ^ 2 = ‖y - x‖ ^ 2 by rw [Real.norm_eq_abs, sq_abs]]
            field_simp
            exact le_rfl
  · have ht : Tendsto (fun y : ℝ => ‖y - x‖ / 2) (𝓝 x) (𝓝 (‖x - x‖ / 2)) :=
      ((continuous_id.sub continuous_const).norm.div_const 2).continuousAt.tendsto
    simpa using ht

theorem differentiable_huberLoss {δ : ℝ} (hδ : 0 ≤ δ) : Differentiable ℝ (huberLoss δ) :=
  fun x => (hasDerivAt_huberLoss hδ x).differentiableAt

theorem continuous_huberLoss {δ : ℝ} (hδ : 0 ≤ δ) : Continuous (huberLoss δ) :=
  (differentiable_huberLoss hδ).continuous

theorem hasGradientAt_huberLoss {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ) :
    HasGradientAt (huberLoss δ) (huberGrad δ x) x :=
  (hasDerivAt_huberLoss hδ x).hasGradientAt'

theorem gradient_huberLoss {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ) :
    ∇ (huberLoss δ) x = huberGrad δ x :=
  (hasGradientAt_huberLoss hδ x).gradient

theorem convexOn_huberLoss {δ : ℝ} (hδ : 0 ≤ δ) : ConvexOn ℝ Set.univ (huberLoss δ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  set z : ℝ := a * x + b * y
  have h1 := (huberLoss_sub_linear_bounds hδ z x).1
  have h2 := (huberLoss_sub_linear_bounds hδ z y).1
  have hlin : a * (x - z) + b * (y - z) = 0 := by
    simp only [z]; linear_combination -(a * x + b * y) * hab
  have hm1 := mul_nonneg ha h1
  have hm2 := mul_nonneg hb h2
  simp only [smul_eq_mul]
  change huberLoss δ z ≤ a * huberLoss δ x + b * huberLoss δ y
  have hid : a * (huberLoss δ x - huberLoss δ z - huberGrad δ z * (x - z)) +
      b * (huberLoss δ y - huberLoss δ z - huberGrad δ z * (y - z)) =
      (a * huberLoss δ x + b * huberLoss δ y) - (a + b) * huberLoss δ z -
        huberGrad δ z * (a * (x - z) + b * (y - z)) := by ring
  rw [hab, one_mul, hlin, mul_zero, sub_zero] at hid
  linarith

theorem huberLoss_min {δ : ℝ} (hδ : 0 ≤ δ) (y : ℝ) : huberLoss δ 0 ≤ huberLoss δ y := by
  have h := (huberLoss_sub_linear_bounds hδ 0 y).1
  rw [huberGrad_zero hδ, zero_mul, sub_zero] at h
  linarith

end HuberLoss

/-! ### 2. Deterministic 1D Huber trajectory & checkpointed integer interval enclosure -/

section DeterministicTrajectory

/-- One step of the deterministic 1D Huber trajectory of Algorithm 3 (`M = 1`, `K = 1`, `η = 1/2`,
`β_k = 1/k`, `γ_k = 2/(k+2)`), mapping `(x_k, bx_k)` at 1-indexed step `k` to `(x_{k+1}, bx_{k+1})`.
-/
@[expose] noncomputable def detHuberStep (δ : ℝ) (k : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let g := huberGrad δ p.2
  let nx := p.1 - ((k : ℝ) / 2) * g
  let nbx := (2 / ((k : ℝ) + 2)) * nx + ((k : ℝ) / ((k : ℝ) + 2)) * p.2
  (nx, nbx)

/-- `n` steps of the deterministic 1D Huber trajectory starting from `(x_1, bx_1) = (1, 1)`. -/
@[expose] noncomputable def detHuberRun (δ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 1)
  | n + 1 => detHuberStep δ (n + 1) (detHuberRun δ n)

theorem detHuberRun_zero (δ : ℝ) : detHuberRun δ 0 = (1, 1) := rfl

theorem detHuberRun_succ (δ : ℝ) (n : ℕ) :
    detHuberRun δ (n + 1) = detHuberStep δ (n + 1) (detHuberRun δ n) := rfl

theorem detHuberStep_fst (δ : ℝ) (k : ℕ) (p : ℝ × ℝ) :
    (detHuberStep δ k p).1 = p.1 - ((k : ℝ) / 2) * huberGrad δ p.2 := rfl

theorem detHuberStep_snd (δ : ℝ) (k : ℕ) (p : ℝ × ℝ) :
    (detHuberStep δ k p).2 =
      (2 / ((k : ℝ) + 2)) * (detHuberStep δ k p).1 + ((k : ℝ) / ((k : ℝ) + 2)) * p.2 := rfl

/-- Partial sum `∑_{τ=1}^{n+1} (τ bx_τ - (τ - 1) bx_{τ-1})²` for the deterministic Huber run. -/
@[expose] noncomputable def detHuberWeightedSum (δ : ℝ) (n : ℕ) : ℝ :=
  ∑ τ ∈ Finset.Icc 1 (n + 1),
    ((τ : ℝ) * (detHuberRun δ (τ - 1)).2 -
      ((τ - 1 : ℕ) : ℝ) * (if τ = 1 then (0 : ℝ) else (detHuberRun δ (τ - 2)).2)) ^ 2

/-- Exact identification of Algorithm 3 (`localMixVRRun`) on any deterministic 1D Huber gradient
with `M = 1`, `K_loc = 0`, `K_avg = 1`, `η = 1/2`, `x₀ = 1`. -/
theorem localMixVRRun_det_huber {T : ℕ} {Z : Type*} (δ : ℝ) (S : SampleSpace T 1 1 Z) :
    ∀ n ≤ T,
      (localMixVRRun (fun x (_ : Z) => huberGrad δ x) 0 Nat.one_pos
        (etaSched (1 / 2)) betaSched gammaSched (1 : ℝ) S n).x 0 = (detHuberRun δ n).1 ∧
      (localMixVRRun (fun x (_ : Z) => huberGrad δ x) 0 Nat.one_pos
        (etaSched (1 / 2)) betaSched gammaSched (1 : ℝ) S n).bx 0 = (detHuberRun δ n).2 ∧
      (localMixVRRun (fun x (_ : Z) => huberGrad δ x) 0 Nat.one_pos
        (etaSched (1 / 2)) betaSched gammaSched (1 : ℝ) S n).dPrev 0 =
        (if n = 0 then 0 else huberGrad δ (detHuberRun δ (n - 1)).2) ∧
      (localMixVRRun (fun x (_ : Z) => huberGrad δ x) 0 Nat.one_pos
        (etaSched (1 / 2)) betaSched gammaSched (1 : ℝ) S n).prevBx 0 =
        (if n = 0 then 1 else (detHuberRun δ (n - 1)).2) := by
  intro n
  induction n with
  | zero =>
    intro _
    simp [localMixVRRun_zero, LocalMixVRState.init_x, LocalMixVRState.init_bx,
      LocalMixVRState.init_dPrev, LocalMixVRState.init_prevBx, detHuberRun]
  | succ m ih =>
    intro hmT
    obtain ⟨hx, hbx, hd, hpbx⟩ := ih (Nat.le_of_succ_le hmT)
    have hmlt : m < T := hmT
    have hsync : isSync 0 (m + 1) := isSync_zero (m + 1)
    have hst : localMixVRRun (fun x (_ : Z) => huberGrad δ x) 0 Nat.one_pos
        (etaSched (1 / 2)) betaSched gammaSched (1 : ℝ) S (m + 1) =
        localMixVRStep (fun x (_ : Z) => huberGrad δ x) 0 Nat.one_pos
          (etaSched (1 / 2) (m + 1)) (betaSched (m + 1)) (gammaSched (m + 1)) (m + 1)
          (S ⟨m, hmlt⟩)
          (localMixVRRun (fun x (_ : Z) => huberGrad δ x) 0 Nat.one_pos
            (etaSched (1 / 2)) betaSched gammaSched (1 : ℝ) S m) :=
      localMixVRRun_succ_of_lt _ _ _ _ _ _ _ _ hmlt
    have hacc :
        accumulationStep (fun x (_ : Z) => huberGrad δ x)
          (detHuberRun δ m).2
          (if m = 0 then 1 else (detHuberRun δ (m - 1)).2)
          (if m = 0 then 0 else huberGrad δ (detHuberRun δ (m - 1)).2)
          (S ⟨m, hmlt⟩ 0) (betaSched (m + 1)) =
          huberGrad δ (detHuberRun δ m).2 := by
      rw [accumulationStep_eq_add]
      simp only [Fin.sum_univ_one, Nat.cast_one, inv_one, one_smul]
      cases m with
      | zero => simp [betaSched_one]
      | succ k => simp
    have hd_eq :
        (localMixVRRun (fun x (_ : Z) => huberGrad δ x) 0 Nat.one_pos
          (etaSched (1 / 2)) betaSched gammaSched (1 : ℝ) S (m + 1)).dPrev 0 =
          huberGrad δ (detHuberRun δ m).2 := by
      rw [hst, localMixVRStep_dPrev_of_isSync _ _ _ _ _ _ hsync]
      simp only [Fin.sum_univ_one, Nat.cast_one, inv_one, one_smul, hbx, hd, hpbx, hacc]
    have hpbx_eq :
        (localMixVRRun (fun x (_ : Z) => huberGrad δ x) 0 Nat.one_pos
          (etaSched (1 / 2)) betaSched gammaSched (1 : ℝ) S (m + 1)).prevBx 0 =
          (detHuberRun δ m).2 := by
      rw [hst, localMixVRStep_prevBx_of_isSync _ _ _ _ _ _ hsync]
      simp only [Fin.sum_univ_one, Nat.cast_one, inv_one, one_smul, hbx]
    have hx_eq :
        (localMixVRRun (fun x (_ : Z) => huberGrad δ x) 0 Nat.one_pos
          (etaSched (1 / 2)) betaSched gammaSched (1 : ℝ) S (m + 1)).x 0 =
          (detHuberRun δ (m + 1)).1 := by
      rw [hst, localMixVRStep_x_of_isSync _ _ _ _ _ _ hsync, ← hst, hd_eq]
      simp only [Fin.sum_univ_one, Nat.cast_one, inv_one, hx, detHuberRun, detHuberStep,
        etaSched_eq_mul, smul_eq_mul]
      ring
    have hbx_eq :
        (localMixVRRun (fun x (_ : Z) => huberGrad δ x) 0 Nat.one_pos
          (etaSched (1 / 2)) betaSched gammaSched (1 : ℝ) S (m + 1)).bx 0 =
          (detHuberRun δ (m + 1)).2 := by
      rw [hst, localMixVRStep_bx_of_isSync _ _ _ _ _ _ hsync, ← hst, hx_eq,
        one_sub_gammaSched_eq_div, gammaSched_eq_div]
      simp only [Fin.sum_univ_one, Nat.cast_one, inv_one, hbx, detHuberRun, detHuberStep,
        smul_eq_mul]
      ring
    exact ⟨hx_eq, hbx_eq, by simpa using hd_eq, by simpa using hpbx_eq⟩

/-! #### Checkpointed fixed-point integer interval arithmetic (`scale = 10^13`) -/

private def ivScale : ℤ := 10000000000000

private def ivFDiv (a b : ℤ) : ℤ := a.ediv b

private def ivCDiv (a b : ℤ) : ℤ := -((-a).ediv b)

private def intBle (a b : ℤ) : Bool :=
  match b - a with
  | Int.ofNat _ => true
  | Int.negSucc _ => false

private theorem intBle_eq_true_iff (a b : ℤ) : intBle a b = true ↔ a ≤ b := by
  unfold intBle
  cases h : b - a with
  | ofNat n =>
    simp only [true_iff]
    have : (0 : ℤ) ≤ Int.ofNat n := Int.natCast_nonneg n
    omega
  | negSucc n =>
    simp only [Bool.false_eq_true, false_iff]
    have : Int.negSucc n < 0 := Int.negSucc_lt_zero n
    omega

private def iMax (a b : ℤ) : ℤ := if intBle a b then b else a

private def iMin (a b : ℤ) : ℤ := if intBle a b then a else b

private theorem iMax_eq_max (a b : ℤ) : iMax a b = max a b := by
  unfold iMax
  by_cases h : a ≤ b
  · have hb : intBle a b = true := (intBle_eq_true_iff a b).2 h
    simp [hb, max_eq_right h]
  · have hb : intBle a b = false := by
      cases hc : intBle a b
      · rfl
      · exact absurd ((intBle_eq_true_iff a b).1 hc) h
    simp [hb, max_eq_left (le_of_not_ge h)]

private theorem iMin_eq_min (a b : ℤ) : iMin a b = min a b := by
  unfold iMin
  by_cases h : a ≤ b
  · have hb : intBle a b = true := (intBle_eq_true_iff a b).2 h
    simp [hb, min_eq_left h]
  · have hb : intBle a b = false := by
      cases hc : intBle a b
      · rfl
      · exact absurd ((intBle_eq_true_iff a b).1 hc) h
    simp [hb, min_eq_right (le_of_not_ge h)]

private theorem ivFDiv_le_real {a b : ℤ} (hb : 0 < b) :
    (ivFDiv a b : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hbR]
  have h : ivFDiv a b * b ≤ a := by
    unfold ivFDiv
    rw [mul_comm]
    exact Int.mul_ediv_self_le hb.ne'
  exact_mod_cast h

private theorem real_le_ivCDiv {a b : ℤ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (ivCDiv a b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hbR]
  have h : (-a).ediv b * b ≤ -a := by
    rw [mul_comm]
    exact Int.mul_ediv_self_le hb.ne'
  have h2 : a ≤ ivCDiv a b * b := by unfold ivCDiv; linarith
  exact_mod_cast h2

private theorem max_div_nonneg {a b c : ℝ} (hc : 0 ≤ c) :
    max a b / c = max (a / c) (b / c) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h hc)]
  · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h hc)]

private theorem min_div_nonneg {a b c : ℝ} (hc : 0 ≤ c) :
    min a b / c = min (a / c) (b / c) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h hc)]
  · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h hc)]

/-- Interval enclosure state at `scale = 10^13`. -/
private structure IVState where
  xLo : ℤ
  xHi : ℤ
  bxLo : ℤ
  bxHi : ℤ
  okBx : Bool
  sumLo : ℤ

private def ivStateBEq (a b : IVState) : Bool :=
  (a.xLo == b.xLo) && (a.xHi == b.xHi) && (a.bxLo == b.bxLo) && (a.bxHi == b.bxHi) &&
    (a.okBx == b.okBx) && (a.sumLo == b.sumLo)

private theorem ivStateBEq_eq_true {a b : IVState} (h : ivStateBEq a b = true) : a = b := by
  cases a; cases b
  simp only [ivStateBEq, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; rfl

private def ivInit : IVState :=
  ⟨ivScale, ivScale, ivScale, ivScale, true, ivScale * ivScale⟩

private def ivStep (dInt : ℤ) (k : ℕ) (st : IVState) : IVState :=
  let gLo := iMax (-dInt) (iMin dInt st.bxLo)
  let gHi := iMax (-dInt) (iMin dInt st.bxHi)
  let kZ : ℤ := (k : ℤ)
  let nxLo := st.xLo - ivCDiv (kZ * gHi) 2
  let nxHi := st.xHi - ivFDiv (kZ * gLo) 2
  let nbxLo := ivFDiv (2 * nxLo + kZ * st.bxLo) (kZ + 2)
  let nbxHi := ivCDiv (2 * nxHi + kZ * st.bxHi) (kZ + 2)
  let ok := st.okBx && intBle (-ivScale) nbxLo && intBle nbxHi ivScale
  let tauZ : ℤ := kZ + 1
  let diffLo := tauZ * nbxLo - kZ * st.bxHi
  let diffHi := tauZ * nbxHi - kZ * st.bxLo
  let sqLo :=
    if intBle 0 diffLo then diffLo * diffLo
    else if intBle diffHi 0 then diffHi * diffHi
    else 0
  ⟨nxLo, nxHi, nbxLo, nbxHi, ok, st.sumLo + sqLo⟩

private def ivRun (dInt : ℤ) : ℕ → IVState
  | 0 => ivInit
  | n + 1 => ivStep dInt (n + 1) (ivRun dInt n)

private def ivRunSteps (dInt : ℤ) : ℕ → ℕ → IVState → IVState
  | 0, _, st => st
  | m + 1, k, st => ivRunSteps dInt m (k + 1) (ivStep dInt (k + 1) st)

private theorem ivRunSteps_eq (dInt : ℤ) :
    ∀ m k, ivRunSteps dInt m k (ivRun dInt k) = ivRun dInt (k + m)
  | 0, k => by simp [ivRunSteps]
  | m + 1, k => by
    simp only [ivRunSteps]
    have h := ivRunSteps_eq dInt m (k + 1)
    have hstep : ivStep dInt (k + 1) (ivRun dInt k) = ivRun dInt (k + 1) := rfl
    rw [hstep, h, Nat.add_assoc, Nat.add_comm 1 m]

private def checkTrace (dInt : ℤ) (k : ℕ) : List (ℕ × IVState) → IVState → Bool
  | [], _ => true
  | (m, target) :: rest, cur =>
      ivStateBEq (ivRunSteps dInt m k cur) target && checkTrace dInt (k + m) rest target

private def traceSteps : List (ℕ × IVState) → ℕ
  | [] => 0
  | (m, _) :: rest => m + traceSteps rest

private def traceLast : List (ℕ × IVState) → IVState → IVState
  | [], cur => cur
  | (_, target) :: rest, _ => traceLast rest target

private theorem checkTrace_sound (dInt : ℤ) :
    ∀ (tr : List (ℕ × IVState)) (k : ℕ) (cur : IVState),
      checkTrace dInt k tr cur = true →
      cur = ivRun dInt k →
      traceLast tr cur = ivRun dInt (k + traceSteps tr)
  | [], k, cur, _, hcur => by simpa [traceLast, traceSteps] using hcur
  | (m, target) :: rest, k, cur, hchk, hcur => by
    simp only [checkTrace, Bool.and_eq_true] at hchk
    have h1 : ivRunSteps dInt m k cur = target := ivStateBEq_eq_true hchk.1
    have htarget : target = ivRun dInt (k + m) := by
      rw [← h1, hcur, ivRunSteps_eq]
    have hrec := checkTrace_sound dInt rest (k + m) target hchk.2 htarget
    simpa [traceLast, traceSteps, Nat.add_assoc] using hrec

/-- Soundness of the integer interval enclosure `ivRun` for exact `δ = dInt / ivScale`. -/
private theorem ivRun_sound {dInt : ℤ} :
    ∀ n : ℕ,
      let δ : ℝ := (dInt : ℝ) / (ivScale : ℝ)
      let st := ivRun dInt n
      (st.xLo : ℝ) / (ivScale : ℝ) ≤ (detHuberRun δ n).1 ∧
      (detHuberRun δ n).1 ≤ (st.xHi : ℝ) / (ivScale : ℝ) ∧
      (st.bxLo : ℝ) / (ivScale : ℝ) ≤ (detHuberRun δ n).2 ∧
      (detHuberRun δ n).2 ≤ (st.bxHi : ℝ) / (ivScale : ℝ) ∧
      (st.okBx = true → ∀ m ≤ n, |(detHuberRun δ m).2| ≤ 1) ∧
      (st.sumLo : ℝ) / ((ivScale : ℝ) ^ 2) ≤ detHuberWeightedSum δ n := by
  have hSpos : (0 : ℝ) < (ivScale : ℝ) := by unfold ivScale; norm_num
  intro n
  induction n with
  | zero =>
    dsimp only [ivRun, ivInit, detHuberRun, detHuberWeightedSum]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [div_self hSpos.ne']
    · rw [div_self hSpos.ne']
    · rw [div_self hSpos.ne']
    · rw [div_self hSpos.ne']
    · intro _ m hm
      have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
      subst hm0; simp [detHuberRun]
    · simp only [Nat.reduceAdd, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Nat.sub_self,
        detHuberRun, mul_one, Nat.cast_zero, ite_true, mul_zero, sub_zero, one_pow, Int.cast_mul]
      rw [show ((ivScale : ℝ) * (ivScale : ℝ)) / (ivScale : ℝ) ^ 2 = 1 by field_simp]
  | succ m ih =>
    obtain ⟨hxLo, hxHi, hbxLo, hbxHi, hok, hsum⟩ := ih
    set δ : ℝ := (dInt : ℝ) / (ivScale : ℝ)
    set st := ivRun dInt m
    set k : ℕ := m + 1
    set gLo := iMax (-dInt) (iMin dInt st.bxLo)
    set gHi := iMax (-dInt) (iMin dInt st.bxHi)
    have hgLo_eq : gLo = max (-dInt) (min dInt st.bxLo) := by
      simp only [gLo, iMax_eq_max, iMin_eq_min]
    have hgHi_eq : gHi = max (-dInt) (min dInt st.bxHi) := by
      simp only [gHi, iMax_eq_max, iMin_eq_min]
    have hgLo : (gLo : ℝ) / (ivScale : ℝ) ≤ huberGrad δ (detHuberRun δ m).2 := by
      rw [hgLo_eq]; unfold huberGrad
      push_cast
      rw [max_div_nonneg hSpos.le, min_div_nonneg hSpos.le, neg_div]
      exact max_le_max_left (-δ) (min_le_min_left δ hbxLo)
    have hgHi : huberGrad δ (detHuberRun δ m).2 ≤ (gHi : ℝ) / (ivScale : ℝ) := by
      rw [hgHi_eq]; unfold huberGrad
      push_cast
      rw [max_div_nonneg hSpos.le, min_div_nonneg hSpos.le, neg_div]
      exact max_le_max_left (-δ) (min_le_min_left δ hbxHi)
    set nxLo := st.xLo - ivCDiv ((k : ℤ) * gHi) 2
    set nxHi := st.xHi - ivFDiv ((k : ℤ) * gLo) 2
    set nbxLo := ivFDiv (2 * nxLo + (k : ℤ) * st.bxLo) ((k : ℤ) + 2)
    set nbxHi := ivCDiv (2 * nxHi + (k : ℤ) * st.bxHi) ((k : ℤ) + 2)
    have hnxLo : (nxLo : ℝ) / (ivScale : ℝ) ≤ (detHuberRun δ (m + 1)).1 := by
      have hc := real_le_ivCDiv (a := (k : ℤ) * gHi) (b := 2) (by norm_num)
      have h1 : ((k : ℝ) / 2) * huberGrad δ (detHuberRun δ m).2 ≤
          ((ivCDiv ((k : ℤ) * gHi) 2 : ℝ)) / (ivScale : ℝ) := by
        have hm1 : ((k : ℝ) / 2) * huberGrad δ (detHuberRun δ m).2 ≤
            ((k : ℝ) / 2) * ((gHi : ℝ) / (ivScale : ℝ)) :=
          mul_le_mul_of_nonneg_left hgHi (by positivity)
        have hre : ((k : ℝ) / 2) * ((gHi : ℝ) / (ivScale : ℝ)) =
            (((k : ℤ) * gHi : ℤ) : ℝ) / 2 / (ivScale : ℝ) := by push_cast; ring
        rw [hre] at hm1
        exact hm1.trans (div_le_div_of_nonneg_right (by simpa using hc) hSpos.le)
      simp only [detHuberRun, detHuberStep, nxLo, Int.cast_sub, sub_div]
      linarith
    have hnxHi : (detHuberRun δ (m + 1)).1 ≤ (nxHi : ℝ) / (ivScale : ℝ) := by
      have hf := ivFDiv_le_real (a := (k : ℤ) * gLo) (b := 2) (by norm_num)
      have h1 : ((ivFDiv ((k : ℤ) * gLo) 2 : ℝ)) / (ivScale : ℝ) ≤
          ((k : ℝ) / 2) * huberGrad δ (detHuberRun δ m).2 := by
        have hm1 : ((k : ℝ) / 2) * ((gLo : ℝ) / (ivScale : ℝ)) ≤
            ((k : ℝ) / 2) * huberGrad δ (detHuberRun δ m).2 :=
          mul_le_mul_of_nonneg_left hgLo (by positivity)
        have hre : ((k : ℝ) / 2) * ((gLo : ℝ) / (ivScale : ℝ)) =
            (((k : ℤ) * gLo : ℤ) : ℝ) / 2 / (ivScale : ℝ) := by push_cast; ring
        rw [hre] at hm1
        exact (div_le_div_of_nonneg_right (by simpa using hf) hSpos.le).trans hm1
      simp only [detHuberRun, detHuberStep, nxHi, Int.cast_sub, sub_div]
      linarith
    have hk2posZ : (0 : ℤ) < (k : ℤ) + 2 := by positivity
    have hk2pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hnbx_eq : (detHuberRun δ (m + 1)).2 =
        (2 * (detHuberRun δ (m + 1)).1 + (k : ℝ) * (detHuberRun δ m).2) / ((k : ℝ) + 2) := by
      simp only [detHuberRun, detHuberStep, k]; ring
    have hnbxLo : (nbxLo : ℝ) / (ivScale : ℝ) ≤ (detHuberRun δ (m + 1)).2 := by
      have hf := ivFDiv_le_real (a := 2 * nxLo + (k : ℤ) * st.bxLo) (b := (k : ℤ) + 2) hk2posZ
      rw [hnbx_eq]
      have hnum : (2 * (nxLo : ℝ) + (k : ℝ) * (st.bxLo : ℝ)) / (ivScale : ℝ) ≤
          2 * (detHuberRun δ (m + 1)).1 + (k : ℝ) * (detHuberRun δ m).2 := by
        rw [add_div, mul_div_assoc, mul_div_assoc]
        have h2 := mul_le_mul_of_nonneg_left hnxLo (by norm_num : (0 : ℝ) ≤ 2)
        have hk := mul_le_mul_of_nonneg_left hbxLo (Nat.cast_nonneg k)
        linarith
      have h1 : (nbxLo : ℝ) / (ivScale : ℝ) ≤
          ((2 * (nxLo : ℝ) + (k : ℝ) * (st.bxLo : ℝ)) / ((k : ℝ) + 2)) / (ivScale : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hSpos.le
        simpa [nbxLo] using hf
      have h2 : ((2 * (nxLo : ℝ) + (k : ℝ) * (st.bxLo : ℝ)) / ((k : ℝ) + 2)) / (ivScale : ℝ) =
          ((2 * (nxLo : ℝ) + (k : ℝ) * (st.bxLo : ℝ)) / (ivScale : ℝ)) / ((k : ℝ) + 2) := by ring
      rw [h2] at h1
      exact h1.trans (div_le_div_of_nonneg_right hnum hk2pos.le)
    have hnbxHi : (detHuberRun δ (m + 1)).2 ≤ (nbxHi : ℝ) / (ivScale : ℝ) := by
      have hc := real_le_ivCDiv (a := 2 * nxHi + (k : ℤ) * st.bxHi) (b := (k : ℤ) + 2) hk2posZ
      rw [hnbx_eq]
      have hnum : 2 * (detHuberRun δ (m + 1)).1 + (k : ℝ) * (detHuberRun δ m).2 ≤
          (2 * (nxHi : ℝ) + (k : ℝ) * (st.bxHi : ℝ)) / (ivScale : ℝ) := by
        rw [add_div, mul_div_assoc, mul_div_assoc]
        have h2 := mul_le_mul_of_nonneg_left hnxHi (by norm_num : (0 : ℝ) ≤ 2)
        have hk := mul_le_mul_of_nonneg_left hbxHi (Nat.cast_nonneg k)
        linarith
      have h1 : ((2 * (nxHi : ℝ) + (k : ℝ) * (st.bxHi : ℝ)) / ((k : ℝ) + 2)) / (ivScale : ℝ) ≤
          (nbxHi : ℝ) / (ivScale : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hSpos.le
        simpa [nbxHi] using hc
      have h2 : ((2 * (nxHi : ℝ) + (k : ℝ) * (st.bxHi : ℝ)) / ((k : ℝ) + 2)) / (ivScale : ℝ) =
          ((2 * (nxHi : ℝ) + (k : ℝ) * (st.bxHi : ℝ)) / (ivScale : ℝ)) / ((k : ℝ) + 2) := by ring
      rw [h2] at h1
      exact (div_le_div_of_nonneg_right hnum hk2pos.le).trans h1
    have hok' : (ivRun dInt (m + 1)).okBx = true → ∀ j ≤ m + 1, |(detHuberRun δ j).2| ≤ 1 := by
      intro htrue j hj
      simp only [ivRun, ivStep, Bool.and_eq_true, intBle_eq_true_iff] at htrue
      rcases Nat.eq_or_lt_of_le hj with rfl | hjlt
      · rw [abs_le]
        have hlo1 : (-1 : ℝ) ≤ (nbxLo : ℝ) / (ivScale : ℝ) := by
          rw [le_div_iff₀ hSpos]
          have hR : (-(ivScale : ℝ)) ≤ (nbxLo : ℝ) := by exact_mod_cast htrue.1.2
          linarith
        have hhi1 : (nbxHi : ℝ) / (ivScale : ℝ) ≤ 1 := by
          rw [div_le_iff₀ hSpos]
          have hR : (nbxHi : ℝ) ≤ (ivScale : ℝ) := by exact_mod_cast htrue.2
          linarith
        exact ⟨hlo1.trans hnbxLo, hnbxHi.trans hhi1⟩
      · exact hok htrue.1.1 j (Nat.lt_succ_iff.1 hjlt)
    have hsum' : ((ivRun dInt (m + 1)).sumLo : ℝ) / ((ivScale : ℝ) ^ 2) ≤
        detHuberWeightedSum δ (m + 1) := by
      have hsplit : detHuberWeightedSum δ (m + 1) = detHuberWeightedSum δ m +
          (((m + 2 : ℕ) : ℝ) * (detHuberRun δ (m + 1)).2 -
            ((m + 1 : ℕ) : ℝ) * (detHuberRun δ m).2) ^ 2 := by
        unfold detHuberWeightedSum
        have hIcc : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
          ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have hne : m + 2 ≠ 1 := by omega
        simp only [hne, ite_false, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        ring
      rw [hsplit]
      simp only [ivRun, ivStep, Int.cast_add, add_div]
      refine add_le_add hsum ?_
      set diff : ℝ := ((m + 2 : ℕ) : ℝ) * (detHuberRun δ (m + 1)).2 -
        ((m + 1 : ℕ) : ℝ) * (detHuberRun δ m).2
      set diffLo : ℤ := ((k : ℤ) + 1) * nbxLo - (k : ℤ) * st.bxHi
      set diffHi : ℤ := ((k : ℤ) + 1) * nbxHi - (k : ℤ) * st.bxLo
      have hdiffLo : (diffLo : ℝ) / (ivScale : ℝ) ≤ diff := by
        have h1 : (((k : ℤ) + 1 : ℤ) : ℝ) * ((nbxLo : ℝ) / (ivScale : ℝ)) ≤
            ((m + 2 : ℕ) : ℝ) * (detHuberRun δ (m + 1)).2 := by
          have hcast : (((k : ℤ) + 1 : ℤ) : ℝ) = ((m + 2 : ℕ) : ℝ) := by
            simp only [k]; push_cast; ring
          rw [hcast]
          exact mul_le_mul_of_nonneg_left hnbxLo (by positivity)
        have h2 : ((m + 1 : ℕ) : ℝ) * (detHuberRun δ m).2 ≤
            (k : ℝ) * ((st.bxHi : ℝ) / (ivScale : ℝ)) :=
          mul_le_mul_of_nonneg_left hbxHi (by positivity)
        have hre : (diffLo : ℝ) / (ivScale : ℝ) =
            (((k : ℤ) + 1 : ℤ) : ℝ) * ((nbxLo : ℝ) / (ivScale : ℝ)) -
              (k : ℝ) * ((st.bxHi : ℝ) / (ivScale : ℝ)) := by
          simp only [diffLo]; push_cast; ring
        linarith
      have hdiffHi : diff ≤ (diffHi : ℝ) / (ivScale : ℝ) := by
        have h1 : ((m + 2 : ℕ) : ℝ) * (detHuberRun δ (m + 1)).2 ≤
            (((k : ℤ) + 1 : ℤ) : ℝ) * ((nbxHi : ℝ) / (ivScale : ℝ)) := by
          have hcast : (((k : ℤ) + 1 : ℤ) : ℝ) = ((m + 2 : ℕ) : ℝ) := by
            simp only [k]; push_cast; ring
          rw [hcast]
          exact mul_le_mul_of_nonneg_left hnbxHi (by positivity)
        have h2 : (k : ℝ) * ((st.bxLo : ℝ) / (ivScale : ℝ)) ≤
            ((m + 1 : ℕ) : ℝ) * (detHuberRun δ m).2 :=
          mul_le_mul_of_nonneg_left hbxLo (by positivity)
        have hre : (diffHi : ℝ) / (ivScale : ℝ) =
            (((k : ℤ) + 1 : ℤ) : ℝ) * ((nbxHi : ℝ) / (ivScale : ℝ)) -
              (k : ℝ) * ((st.bxLo : ℝ) / (ivScale : ℝ)) := by
          simp only [diffHi]; push_cast; ring
        linarith
      split_ifs with hpos hneg
      · have hposZ : 0 ≤ diffLo := (intBle_eq_true_iff 0 diffLo).1 hpos
        have hposR : (0 : ℝ) ≤ (diffLo : ℝ) / (ivScale : ℝ) :=
          div_nonneg (Int.cast_nonneg hposZ) hSpos.le
        have hsq := pow_le_pow_left₀ hposR hdiffLo 2
        simpa [sq, mul_div_mul_comm] using hsq
      · have hnegZ : diffHi ≤ 0 := (intBle_eq_true_iff diffHi 0).1 hneg
        have hnegR : (0 : ℝ) ≤ -((diffHi : ℝ) / (ivScale : ℝ)) := by
          have : (diffHi : ℝ) ≤ 0 := by exact_mod_cast hnegZ
          have : (diffHi : ℝ) / (ivScale : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg this hSpos.le
          linarith
        have hsq := pow_le_pow_left₀ hnegR (show -((diffHi : ℝ) / (ivScale : ℝ)) ≤ -diff by
          linarith) 2
        have heq1 : (-((diffHi : ℝ) / (ivScale : ℝ))) ^ 2 =
            ((diffHi * diffHi : ℤ) : ℝ) / (ivScale : ℝ) ^ 2 := by push_cast; ring
        have heq2 : (-diff) ^ 2 = diff ^ 2 := by ring
        linarith
      · simp only [Int.cast_zero, zero_div]
        exact sq_nonneg diff
    exact ⟨hnxLo, hnxHi, hnbxLo, hnbxHi, hok', hsum'⟩

/-! #### Kernel-verified checkpoint traces (max chunk depth = 25) -/

private def distTrace : List (ℕ × IVState) :=
  [ (25, ⟨8659999999970, 8660000000051, -272273504295, -272273504243, true,
      2629844714477630595294232657⟩),
    (24, ⟨14689667596021, 14689667963727, 367400858121, 367400884730, true,
      8787990340567481436636702690⟩) ]

private def errorTrace : List (ℕ × IVState) :=
  [ (25, ⟨-7875000000000, -7875000000000, 833333333325, 833333333338, true,
      1783158180508476387778332666⟩),
    (25, ⟨-6130725002244, -6130724998662, -629792213642, -629792213238, true,
      6326163592612361821700198209⟩),
    (25, ⟨-6545800731041, -6545800479872, 394942924855, 394943007816, true,
      10943262736619791271975033358⟩),
    (25, ⟨7982063321270, 7982066932527, 621119851654, 621121408471, true,
      21804078107447495358406691710⟩),
    (25, ⟨17387063321270, 17387066932527, -184579574876, -184577286236, true,
      37146739729044317533108891263⟩),
    (25, ⟨-3842936678730, -3842933067473, -715675857206, -715673168049, true,
      62292766139335993156745911663⟩),
    (25, ⟨-33817936678730, -33817933067473, -249789838226, -249786906330, true,
      98177717963314932137826236444⟩),
    (25, ⟨-5877936678730, -5877933067473, 588561286270, 588564376307, true,
      140048819700559457765166795160⟩),
    (25, ⟨30807063321270, 30807066932527, 449645294182, 449648492952, true,
      204162077618927524140920519208⟩),
    (25, ⟨20907063321270, 20907066932527, -485035578788, -485032302065, true,
      268816653697318874589424742277⟩),
    (25, ⟨-22487936678730, -22487933067473, -671589161693, -671585827188, true,
      365892214581284998737992242446⟩),
    (25, ⟨-41517936678730, -41517933067473, 143485956322, 143489334844, true,
      464804579131993108540076996982⟩),
    (25, ⟨8587063321270, 8587066932527, 652874191332, 652877604154, true,
      594802364321977523692355252288⟩),
    (25, ⟨67437063321270, 67437066932527, 171770573025, 171774013094, true,
      748075319757546013493688447808⟩),
    (25, ⟨10622063321270, 10622066932527, -659991179782, -659987717709, true,
      904439283347237286601267224701⟩),
    (25, ⟨-54937936678730, -54937933067473, -509632623167, -509629143071, true,
      1116676496926461969814292963623⟩),
    (25, ⟨-35412936678730, -35412933067473, 424637951358, 424641446404, true,
      1311207662675639942293141888018⟩),
    (25, ⟨36857063321270, 36857066932527, 602322432586, 602325940166, true,
      1580634999831675633940021400767⟩),
    (25, ⟨65512063321270, 65512066932527, -216449000324, -216445482128, true,
      1835995588865278803894630625493⟩),
    (25, ⟨-13467936678730, -13467933067473, -720659757059, -720656229790, true,
      2152599787382964006256534527092⟩),
    (25, ⟨-101192936678730, -101192933067473, -234994779500, -234991244419, true,
      2504924992470918114855008573630⟩),
    (25, ⟨-15502936678730, -15502933067473, 594369110306, 594372652158, true,
      2848509688451311728846212147446⟩),
    (25, ⟨78932063321270, 78932066932527, 439410923639, 439414471404, true,
      3295036937152249406259961752968⟩),
    (25, ⟨49782063321270, 49782066932527, -495037937600, -495034384645, true,
      3689400826411355544367989304093⟩),
    (25, ⟨-51362936678730, -51362933067473, -669125181378, -669121623840, true,
      4217358704020180606745068702893⟩),
    (25, ⟨-89642936678730, -89642933067473, 151248860104, 151252421708, true,
      4701877579252305326922577092990⟩),
    (25, ⟨18212063321270, 18212066932527, 652948142758, 652951707986, true,
      5286724087160587297906387976504⟩),
    (25, ⟨134812063321270, 134812066932527, 164909479827, 164913048300, true,
      5919874180485712788737807413551⟩),
    (25, ⟨20247063321270, 20247066932527, -663365759499, -663362188109, true,
      6523617655290703952578463168597⟩),
    (25, ⟨-103062936678730, -103062933067473, -506059553364, -506055979342, true,
      7290568098204828457681240321036⟩),
    (24, ⟨-21662936678730, -21662933067473, 595463305136, 595466881454, true,
      7937820978350103773121178393339⟩) ]

private theorem check_distTrace : checkTrace 248000000000 0 distTrace ivInit = true := by decide

private theorem check_errorTrace : checkTrace 110000000000 0 errorTrace ivInit = true := by decide

/-- Certified lower bound for the `lem:dist` counterexample (`δ = 31 / 1250`, `T = 50`):
`2 < (detHuberRun (31 / 1250) 49).1 ^ 2`. -/
theorem detHuber_dist_cert : 2 < (detHuberRun (31 / 1250 : ℝ) 49).1 ^ 2 := by
  have heq_st : traceLast distTrace ivInit = ivRun 248000000000 49 :=
    checkTrace_sound 248000000000 distTrace 0 ivInit check_distTrace rfl
  have hsound := ivRun_sound (dInt := 248000000000) 49
  have hδ_eq : ((248000000000 : ℤ) : ℝ) / (ivScale : ℝ) = (31 / 1250 : ℝ) := by
    unfold ivScale; norm_num
  rw [hδ_eq] at hsound
  have hxlo_eq : (ivRun 248000000000 49).xLo = 14689667596021 := by
    rw [← heq_st]; decide
  have h1 : (14689667596021 : ℝ) / (ivScale : ℝ) ≤ (detHuberRun (31 / 1250 : ℝ) 49).1 := by
    simpa [hxlo_eq] using hsound.1
  have hpos : (0 : ℝ) < (14689667596021 : ℝ) / (ivScale : ℝ) := by unfold ivScale; norm_num
  have hsq := pow_le_pow_left₀ hpos.le h1 2
  have hlt : (2 : ℝ) < ((14689667596021 : ℝ) / (ivScale : ℝ)) ^ 2 := by unfold ivScale; norm_num
  exact lt_of_lt_of_le hlt hsq

/-- Certified bounds for the `lem:error-bound` counterexample (`δ = 11 / 1000`, `T = 775`):
`|bx_m| ≤ 1` for every `m ≤ 774` and `79200 < detHuberWeightedSum (11 / 1000) 774`. -/
theorem detHuber_error_bound_cert :
    (∀ m ≤ 774, |(detHuberRun (11 / 1000 : ℝ) m).2| ≤ 1) ∧
      79200 < detHuberWeightedSum (11 / 1000 : ℝ) 774 := by
  have heq_st : traceLast errorTrace ivInit = ivRun 110000000000 774 :=
    checkTrace_sound 110000000000 errorTrace 0 ivInit check_errorTrace rfl
  have hsound := ivRun_sound (dInt := 110000000000) 774
  have hδ_eq : ((110000000000 : ℤ) : ℝ) / (ivScale : ℝ) = (11 / 1000 : ℝ) := by
    unfold ivScale; norm_num
  rw [hδ_eq] at hsound
  have hok_eq : (ivRun 110000000000 774).okBx = true := by
    rw [← heq_st]; decide
  have hsum_eq : (ivRun 110000000000 774).sumLo = 7937820978350103773121178393339 := by
    rw [← heq_st]; decide
  refine ⟨hsound.2.2.2.2.1 hok_eq, ?_⟩
  have hlt : (79200 : ℝ) < (7937820978350103773121178393339 : ℝ) / ((ivScale : ℝ) ^ 2) := by
    unfold ivScale; norm_num
  have hle : (7937820978350103773121178393339 : ℝ) / ((ivScale : ℝ) ^ 2) ≤
      detHuberWeightedSum (11 / 1000 : ℝ) 774 := by
    simpa [hsum_eq] using hsound.2.2.2.2.2
  exact lt_of_lt_of_le hlt hle

end DeterministicTrajectory

end Papers.arxiv_2606_01128
