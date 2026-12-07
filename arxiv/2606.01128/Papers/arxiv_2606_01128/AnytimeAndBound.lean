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
import Papers.arxiv_2606_01128.Smoothness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Anytime averaging and descent bounds (`arXiv:2606.01128v1`, Lemmas C.3 & D.1)

This module proves the pathwise anytime-averaging bound (**Lemma C.3**, `lem:anytime`,
`main.tex:779-852`), its co-coercive refinement for convex `L`-smooth objectives, and the
telescoping norm-descent inequality (**Lemma D.1**, `lem:Bound`, `main.tex:856-945`).
-/

public section

open Finset InnerProductSpace
open scoped RealInnerProductSpace NNReal Gradient

namespace Papers.arxiv_2606_01128

variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-! ### Helper: unified anytime recursion for `bxIter` -/

omit [CompleteSpace E] in
/-- Unified anytime momentum update for `bxIter` (combining `main.tex:798` and `802`):
for `1 ≤ t ≤ T`, `x̄_{t+1}^(i) = γ_t x_{t+1}^(i) + (1 - γ_t) evalPoint_t^(i)`. -/
theorem bxIter_succ_eq_evalPoint {T M K_avg : ℕ} (g : E → Z → E) (K_loc : ℕ) (hKavg : 0 < K_avg)
    (η_fn β_fn γ_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z) {t : ℕ} (ht1 : 1 ≤ t)
    (htT : t ≤ T) (i : Fin M) :
    bxIter g K_loc hKavg η_fn β_fn γ_fn x₀ S (t + 1) i =
      γ_fn t • xIter g K_loc hKavg η_fn β_fn γ_fn x₀ S (t + 1) i +
        (1 - γ_fn t) • evalPoint g K_loc hKavg η_fn β_fn γ_fn x₀ S t i := by
  by_cases hsync : isSync K_loc t
  · rw [evalPoint_of_isSync _ _ _ _ _ _ _ _ hsync]
    exact bxIter_succ_of_isSync g K_loc hKavg η_fn β_fn γ_fn x₀ S ht1 htT hsync i
  · rw [evalPoint_of_not_isSync _ _ _ _ _ _ _ _ hsync]
    exact bxIter_succ_of_not_isSync g K_loc hKavg η_fn β_fn γ_fn x₀ S ht1 htT hsync i

omit [CompleteSpace E] in
/-- Weighted linear combination form of `bxIter_succ_eq_evalPoint` with `γ_t = 2 / (t + 2)`:
`α_{1:t+1} x̄_{t+1}^(i) = (t + 1) x_{t+1}^(i) + α_{1:t} evalPoint_t^(i)`. -/
theorem alphaCum_smul_bxIter_succ {T M K_avg : ℕ} (g : E → Z → E) (K_loc : ℕ) (hKavg : 0 < K_avg)
    (η_fn β_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z) {t : ℕ} (ht1 : 1 ≤ t)
    (htT : t ≤ T) (i : Fin M) :
    alphaCum (t + 1) • bxIter g K_loc hKavg η_fn β_fn gammaSched x₀ S (t + 1) i =
      ((t + 1 : ℕ) : ℝ) • xIter g K_loc hKavg η_fn β_fn gammaSched x₀ S (t + 1) i +
        alphaCum t • evalPoint g K_loc hKavg η_fn β_fn gammaSched x₀ S t i := by
  rw [bxIter_succ_eq_evalPoint g K_loc hKavg η_fn β_fn gammaSched x₀ S ht1 htT i,
    one_sub_gammaSched_eq_div_alphaCum, gammaSched_eq_div_alphaCum, smul_add, smul_smul, smul_smul]
  have hpos : alphaCum (t + 1) ≠ 0 := (alphaCum_pos (by omega)).ne'
  rw [mul_div_cancel₀ _ hpos, mul_div_cancel₀ _ hpos]

omit [CompleteSpace E] in
/-- Weighted linear combination form of `bxAvg_succ` with `γ_t = 2 / (t + 2)`:
`α_{1:t+1} x̄_{t+1} = (t + 1) x_{t+1} + α_{1:t} x̄_t`. -/
theorem alphaCum_smul_bxAvg_succ {T M K_avg : ℕ} (hM : 0 < M) (g : E → Z → E) (K_loc : ℕ)
    (hKavg : 0 < K_avg) (η_fn β_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z) {t : ℕ}
    (ht1 : 1 ≤ t) (htT : t ≤ T) :
    alphaCum (t + 1) • bxAvg g K_loc hKavg η_fn β_fn gammaSched x₀ S (t + 1) =
      ((t + 1 : ℕ) : ℝ) • xAvg g K_loc hKavg η_fn β_fn gammaSched x₀ S (t + 1) +
        alphaCum t • bxAvg g K_loc hKavg η_fn β_fn gammaSched x₀ S t := by
  rw [bxAvg_succ hM g K_loc hKavg η_fn β_fn gammaSched x₀ S ht1 htT,
    one_sub_gammaSched_eq_div_alphaCum, gammaSched_eq_div_alphaCum, smul_add, smul_smul, smul_smul]
  have hpos : alphaCum (t + 1) ≠ 0 := (alphaCum_pos (by omega)).ne'
  rw [mul_div_cancel₀ _ hpos, mul_div_cancel₀ _ hpos]

/-! ### Lemma C.3 (`lem:anytime`, `main.tex:779-852`) and co-coercive refinement -/

/-- One-step inequality for anytime averaging with an arbitrary non-negative slack `c ≥ 0`
satisfying `f u - f xStar + c ‖∇ f u‖² ≤ ⟪∇ f u, u - xStar⟫`. Setting `c = 0` yields pure convexity
(Lemma C.3); setting `c = (2 L)⁻¹` yields the co-coercive refinement. -/
private theorem anytime_step_aux {T M K_avg : ℕ} (hM : 0 < M) (g : E → Z → E) {f : E → ℝ}
    {xStar : E} (hconv : ConvexOn ℝ Set.univ f) (hf : Differentiable ℝ f) {c : ℝ}
    (hcoco : ∀ u, f u - f xStar + c * ‖∇ f u‖ ^ 2 ≤ ⟪∇ f u, u - xStar⟫)
    (K_loc : ℕ) (hKavg : 0 < K_avg) (η_fn β_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z)
    {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
    (M : ℝ)⁻¹ * ∑ i : Fin M,
        alphaCum (t + 1) * deltaIter g f xStar K_loc hKavg η_fn β_fn gammaSched x₀ S (t + 1) i +
      c * ((M : ℝ)⁻¹ * ∑ i : Fin M,
        ((t + 1 : ℕ) : ℝ) *
          ‖∇ f (evalPoint g K_loc hKavg η_fn β_fn gammaSched x₀ S (t + 1) i)‖ ^ 2) ≤
      (M : ℝ)⁻¹ * ∑ i : Fin M,
        alphaCum t * deltaIter g f xStar K_loc hKavg η_fn β_fn gammaSched x₀ S t i +
      (M : ℝ)⁻¹ * ∑ i : Fin M,
        ((t + 1 : ℕ) : ℝ) *
          ⟪∇ f (evalPoint g K_loc hKavg η_fn β_fn gammaSched x₀ S (t + 1) i),
            xIter g K_loc hKavg η_fn β_fn gammaSched x₀ S (t + 1) i - xStar⟫ := by
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have halph_nonneg : 0 ≤ alphaCum t := (alphaCum_pos ht1).le
  have ht1_nonneg : (0 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  -- Helper identity: given `α_{1:t+1} a = (t+1) x + α_{1:t} b`,
  -- `α_{1:t+1} (f a - f xStar) + c (t+1) ‖∇ f a‖² ≤ α_{1:t} (f b - f xStar) + (t+1) ⟪∇f a, x-x*⟫`.
  have hpoint : ∀ (a b x : E),
      alphaCum (t + 1) • a = ((t + 1 : ℕ) : ℝ) • x + alphaCum t • b →
      alphaCum (t + 1) * (f a - f xStar) + c * (((t + 1 : ℕ) : ℝ) * ‖∇ f a‖ ^ 2) ≤
        alphaCum t * (f b - f xStar) + ((t + 1 : ℕ) : ℝ) * ⟪∇ f a, x - xStar⟫ := by
    intro a b x hlin
    have hcx1 : f a - f b ≤ ⟪∇ f a, a - b⟫ := by
      have h := hconv.add_inner_le_of_hasGradientAt (Set.mem_univ a) (Set.mem_univ b)
        (hf a).hasGradientAt
      rw [← neg_sub a b, inner_neg_right] at h
      linarith
    have hcx2 := hcoco a
    have hvec : alphaCum t • (a - b) + ((t + 1 : ℕ) : ℝ) • (a - xStar) =
        ((t + 1 : ℕ) : ℝ) • (x - xStar) := by
      have h1 : alphaCum (t + 1) • a = alphaCum t • a + ((t + 1 : ℕ) : ℝ) • a := by
        rw [alphaCum_succ, add_smul]; push_cast; rfl
      rw [smul_sub, smul_sub, smul_sub]
      -- Rearrange `alphaCum t • a + (t+1) • a = (t+1) • x + alphaCum t • b`
      have h2 : alphaCum t • a + ((t + 1 : ℕ) : ℝ) • a =
          ((t + 1 : ℕ) : ℝ) • x + alphaCum t • b := h1.symm.trans hlin
      calc alphaCum t • a - alphaCum t • b + (((t + 1 : ℕ) : ℝ) • a - ((t + 1 : ℕ) : ℝ) • xStar)
          = (alphaCum t • a + ((t + 1 : ℕ) : ℝ) • a) - alphaCum t • b -
              ((t + 1 : ℕ) : ℝ) • xStar := by abel
        _ = (((t + 1 : ℕ) : ℝ) • x + alphaCum t • b) - alphaCum t • b -
              ((t + 1 : ℕ) : ℝ) • xStar := by rw [h2]
        _ = ((t + 1 : ℕ) : ℝ) • x - ((t + 1 : ℕ) : ℝ) • xStar := by abel
    have hinner :
        alphaCum t * ⟪∇ f a, a - b⟫ + ((t + 1 : ℕ) : ℝ) * ⟪∇ f a, a - xStar⟫ =
          ((t + 1 : ℕ) : ℝ) * ⟪∇ f a, x - xStar⟫ := by
      rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hvec,
        real_inner_smul_right]
    have hmul1 := mul_le_mul_of_nonneg_left hcx1 halph_nonneg
    have hmul2 := mul_le_mul_of_nonneg_left hcx2 ht1_nonneg
    have hsum_alpha : alphaCum (t + 1) = alphaCum t + ((t + 1 : ℕ) : ℝ) := by
      rw [alphaCum_succ]; push_cast; rfl
    rw [hsum_alpha]
    linarith
  by_cases hsync : isSync K_loc (t + 1)
  · -- Synchronization step `t + 1 ∈ S`
    have hpt := hpoint
      (bxAvg g K_loc hKavg η_fn β_fn gammaSched x₀ S (t + 1))
      (bxAvg g K_loc hKavg η_fn β_fn gammaSched x₀ S t)
      (xAvg g K_loc hKavg η_fn β_fn gammaSched x₀ S (t + 1))
      (alphaCum_smul_bxAvg_succ hM g K_loc hKavg η_fn β_fn x₀ S ht1 htT)
    -- `f (bxAvg t) - f xStar ≤ (1 / M) ∑_i deltaIter t i`
    have havg_prev : f (bxAvg g K_loc hKavg η_fn β_fn gammaSched x₀ S t) - f xStar ≤
        (M : ℝ)⁻¹ * ∑ i : Fin M,
          deltaIter g f xStar K_loc hKavg η_fn β_fn gammaSched x₀ S t i := by
      by_cases hsync_t : isSync K_loc t
      · simp only [deltaIter_of_isSync _ _ _ _ _ _ _ _ _ _ hsync_t, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← mul_assoc, inv_mul_cancel₀ hMr, one_mul]
      · simp only [deltaIter_of_not_isSync _ _ _ _ _ _ _ _ _ _ hsync_t]
        exact lemma_average hM hconv _ xStar
    -- Rewrite the constant sums over `i`
    have hconst_avg : ∀ (v : ℝ), (M : ℝ)⁻¹ * ∑ _i : Fin M, v = v := fun v => by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hMr]
    have hinner_avg :
        ⟪∇ f (bxAvg g K_loc hKavg η_fn β_fn gammaSched x₀ S (t + 1)),
            xAvg g K_loc hKavg η_fn β_fn gammaSched x₀ S (t + 1) - xStar⟫ =
          (M : ℝ)⁻¹ * ∑ i : Fin M,
            ⟪∇ f (bxAvg g K_loc hKavg η_fn β_fn gammaSched x₀ S (t + 1)),
              xIter g K_loc hKavg η_fn β_fn gammaSched x₀ S (t + 1) i - xStar⟫ := by
      set v := ∇ f (bxAvg g K_loc hKavg η_fn β_fn gammaSched x₀ S (t + 1))
      have hxavg_sub :
          xAvg g K_loc hKavg η_fn β_fn gammaSched x₀ S (t + 1) - xStar =
            (M : ℝ)⁻¹ • ∑ i : Fin M,
              (xIter g K_loc hKavg η_fn β_fn gammaSched x₀ S (t + 1) i - xStar) := by
        rw [xAvg_eq_avg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ M xStar, smul_sub, smul_smul,
          inv_mul_cancel₀ hMr, one_smul]
      rw [hxavg_sub, real_inner_smul_right, inner_sum]
    have h1 : (M : ℝ)⁻¹ * ∑ i : Fin M,
        alphaCum (t + 1) * deltaIter g f xStar K_loc hKavg η_fn β_fn gammaSched x₀ S (t + 1) i =
        alphaCum (t + 1) *
          (f (bxAvg g K_loc hKavg η_fn β_fn gammaSched x₀ S (t + 1)) - f xStar) := by
      simp only [deltaIter_of_isSync _ _ _ _ _ _ _ _ _ _ hsync]
      exact hconst_avg _
    have h2 : (M : ℝ)⁻¹ * ∑ i : Fin M,
        ((t + 1 : ℕ) : ℝ) *
          ‖∇ f (evalPoint g K_loc hKavg η_fn β_fn gammaSched x₀ S (t + 1) i)‖ ^ 2 =
        ((t + 1 : ℕ) : ℝ) *
          ‖∇ f (bxAvg g K_loc hKavg η_fn β_fn gammaSched x₀ S (t + 1))‖ ^ 2 := by
      simp only [evalPoint_of_isSync _ _ _ _ _ _ _ _ hsync]
      exact hconst_avg _
    have h3 : (M : ℝ)⁻¹ * ∑ i : Fin M,
        alphaCum t * deltaIter g f xStar K_loc hKavg η_fn β_fn gammaSched x₀ S t i =
        alphaCum t * ((M : ℝ)⁻¹ * ∑ i : Fin M,
          deltaIter g f xStar K_loc hKavg η_fn β_fn gammaSched x₀ S t i) := by
      rw [← Finset.mul_sum]; ring
    have h4 : (M : ℝ)⁻¹ * ∑ i : Fin M,
        ((t + 1 : ℕ) : ℝ) *
          ⟪∇ f (evalPoint g K_loc hKavg η_fn β_fn gammaSched x₀ S (t + 1) i),
            xIter g K_loc hKavg η_fn β_fn gammaSched x₀ S (t + 1) i - xStar⟫ =
        ((t + 1 : ℕ) : ℝ) *
          ⟪∇ f (bxAvg g K_loc hKavg η_fn β_fn gammaSched x₀ S (t + 1)),
            xAvg g K_loc hKavg η_fn β_fn gammaSched x₀ S (t + 1) - xStar⟫ := by
      simp only [evalPoint_of_isSync _ _ _ _ _ _ _ _ hsync]
      rw [← Finset.mul_sum, hinner_avg]; ring
    rw [h1, h2, h3, h4]
    have hmul_prev := mul_le_mul_of_nonneg_left havg_prev halph_nonneg
    linarith
  · -- Non-synchronization step `t + 1 ∉ S`
    have hworker : ∀ i : Fin M,
        alphaCum (t + 1) *
            deltaIter g f xStar K_loc hKavg η_fn β_fn gammaSched x₀ S (t + 1) i +
          c * (((t + 1 : ℕ) : ℝ) *
            ‖∇ f (evalPoint g K_loc hKavg η_fn β_fn gammaSched x₀ S (t + 1) i)‖ ^ 2) ≤
          alphaCum t * deltaIter g f xStar K_loc hKavg η_fn β_fn gammaSched x₀ S t i +
          ((t + 1 : ℕ) : ℝ) *
            ⟪∇ f (evalPoint g K_loc hKavg η_fn β_fn gammaSched x₀ S (t + 1) i),
              xIter g K_loc hKavg η_fn β_fn gammaSched x₀ S (t + 1) i - xStar⟫ := by
      intro i
      rw [deltaIter_of_not_isSync _ _ _ _ _ _ _ _ _ _ hsync,
        evalPoint_of_not_isSync _ _ _ _ _ _ _ _ hsync, deltaIter_eq_sub]
      exact hpoint
        (bxIter g K_loc hKavg η_fn β_fn gammaSched x₀ S (t + 1) i)
        (evalPoint g K_loc hKavg η_fn β_fn gammaSched x₀ S t i)
        (xIter g K_loc hKavg η_fn β_fn gammaSched x₀ S (t + 1) i)
        (alphaCum_smul_bxIter_succ g K_loc hKavg η_fn β_fn x₀ S ht1 htT i)
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hworker i
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hscaled := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hMpos.le)
    rw [mul_add, mul_add, mul_left_comm (M : ℝ)⁻¹ c] at hscaled
    simp only [← Finset.mul_sum]
    linarith

/-- Telescoped form of `anytime_step_aux` for any `1 ≤ t ≤ T`. -/
private theorem anytime_telescoped_aux {T M K_avg : ℕ} (hM : 0 < M) (g : E → Z → E) {f : E → ℝ}
    {xStar : E} (hconv : ConvexOn ℝ Set.univ f) (hf : Differentiable ℝ f) {c : ℝ}
    (hcoco : ∀ u, f u - f xStar + c * ‖∇ f u‖ ^ 2 ≤ ⟪∇ f u, u - xStar⟫)
    (K_loc : ℕ) (hKavg : 0 < K_avg) (η_fn β_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z)
    {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
    (M : ℝ)⁻¹ * ∑ i : Fin M,
        alphaCum t * deltaIter g f xStar K_loc hKavg η_fn β_fn gammaSched x₀ S t i +
      c * ((M : ℝ)⁻¹ * ∑ i : Fin M, ∑ τ ∈ Finset.Icc 1 t,
        (τ : ℝ) * ‖∇ f (evalPoint g K_loc hKavg η_fn β_fn gammaSched x₀ S τ i)‖ ^ 2) ≤
      (M : ℝ)⁻¹ * ∑ i : Fin M, ∑ τ ∈ Finset.Icc 1 t,
        (τ : ℝ) *
          ⟪∇ f (evalPoint g K_loc hKavg η_fn β_fn gammaSched x₀ S τ i),
            xIter g K_loc hKavg η_fn β_fn gammaSched x₀ S τ i - xStar⟫ := by
  induction t with
  | zero => omega
  | succ n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
      have hbase : ∀ i : Fin M,
          evalPoint g K_loc hKavg η_fn β_fn gammaSched x₀ S 1 i = x₀ := fun i => by
        by_cases hsync : isSync K_loc 1
        · rw [evalPoint_of_isSync _ _ _ _ _ _ _ _ hsync]
          exact bxAvg_one hM _ _ _ _ _ _ _ _
        · rw [evalPoint_of_not_isSync _ _ _ _ _ _ _ _ hsync]
          exact bxIter_one _ _ _ _ _ _ _ _ _
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, one_mul, deltaIter_eq_sub,
        hbase, xIter_one]
      have halpha1 : alphaCum 1 = 1 := alphaCum_one
      simp only [halpha1, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hMr, one_mul]
      exact hcoco x₀
    · have hn1 : 1 ≤ n := by omega
      have hnT : n ≤ T := by omega
      have hih := ih hn1 hnT
      have hstep := anytime_step_aux hM g hconv hf hcoco K_loc hKavg η_fn β_fn x₀ S hn1
        (by omega : n ≤ T)
      -- Split `Icc 1 (n + 1)` into `Icc 1 n` and `{n + 1}`
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp
      simp_rw [hIcc, Finset.sum_insert hnotmem, Finset.sum_add_distrib, mul_add]
      linarith

/-- **Co-coercive refinement of Lemma C.3 (`lem:anytime`)** for convex `L`-smooth `f` (`L > 0`):
includes the extra non-negative gradient-squared sum on the LHS that cancels `η τ² ‖∇ f‖²`
whenever `η ≤ 1 / (2 L T)`. -/
theorem lemma_anytime_cocoercive {T M K_avg : ℕ} (hM : 0 < M) (g : E → Z → E) {f : E → ℝ}
    {L : ℝ≥0} {xStar : E} (hL : 0 < (L : ℝ)) (hconv : ConvexOn ℝ Set.univ f)
    (hf : Differentiable ℝ f) (hLip : LipschitzWith L (∇ f)) (hmin : ∀ y, f xStar ≤ f y)
    (K_loc : ℕ) (hKavg : 0 < K_avg) (η_fn β_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z)
    {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
    (M : ℝ)⁻¹ * ∑ i : Fin M,
        alphaCum t * deltaIter g f xStar K_loc hKavg η_fn β_fn gammaSched x₀ S t i +
      (2 * (L : ℝ))⁻¹ * ((M : ℝ)⁻¹ * ∑ i : Fin M, ∑ τ ∈ Finset.Icc 1 t,
        (τ : ℝ) * ‖∇ f (evalPoint g K_loc hKavg η_fn β_fn gammaSched x₀ S τ i)‖ ^ 2) ≤
      (M : ℝ)⁻¹ * ∑ i : Fin M, ∑ τ ∈ Finset.Icc 1 t,
        (τ : ℝ) *
          ⟪∇ f (evalPoint g K_loc hKavg η_fn β_fn gammaSched x₀ S τ i),
            xIter g K_loc hKavg η_fn β_fn gammaSched x₀ S τ i - xStar⟫ :=
  anytime_telescoped_aux hM g hconv hf (cocoercive_at_min hL hconv hf hLip hmin)
    K_loc hKavg η_fn β_fn x₀ S ht1 htT

/-- **Lemma C.3 (`lem:anytime`, `main.tex:779-852`)**:
For convex differentiable `f : E → ℝ` with global minimizer `xStar` and Algorithm 3 with
`γ_t = 2 / (t + 2)`, for any `1 ≤ t ≤ T`,
`(1 / (2 M)) ∑_i t² Δ_t^(i) ≤ (1 / M) ∑_i ∑_{τ ∈ [t] \ S_t} τ ⟪∇f(x̄_τ^(i)), x_τ^(i) - xStar⟫
  + (1 / M) ∑_i ∑_{τ ∈ S_t} τ ⟪∇f(x̄_τ), x_τ^(i) - xStar⟫`. -/
theorem lemma_anytime {T M K_avg : ℕ} (hM : 0 < M) (g : E → Z → E) {f : E → ℝ} {xStar : E}
    (hconv : ConvexOn ℝ Set.univ f) (hf : Differentiable ℝ f) (hmin : ∀ y, f xStar ≤ f y)
    (K_loc : ℕ) (hKavg : 0 < K_avg) (η_fn β_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z)
    {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
    (2 * (M : ℝ))⁻¹ * ∑ i : Fin M,
        (t : ℝ) ^ 2 * deltaIter g f xStar K_loc hKavg η_fn β_fn gammaSched x₀ S t i ≤
      (M : ℝ)⁻¹ * ∑ i : Fin M,
          ∑ τ ∈ (Finset.Icc 1 t).filter (fun τ => ¬ isSync K_loc τ),
            (τ : ℝ) *
              ⟪∇ f (bxIter g K_loc hKavg η_fn β_fn gammaSched x₀ S τ i),
                xIter g K_loc hKavg η_fn β_fn gammaSched x₀ S τ i - xStar⟫ +
        (M : ℝ)⁻¹ * ∑ i : Fin M,
          ∑ τ ∈ (Finset.Icc 1 t).filter (fun τ => isSync K_loc τ),
            (τ : ℝ) *
              ⟪∇ f (bxAvg g K_loc hKavg η_fn β_fn gammaSched x₀ S τ),
                xIter g K_loc hKavg η_fn β_fn gammaSched x₀ S τ i - xStar⟫ := by
  have hcx : ∀ u, f u - f xStar + (0 : ℝ) * ‖∇ f u‖ ^ 2 ≤ ⟪∇ f u, u - xStar⟫ := fun u => by
    have h := hconv.add_inner_le_of_hasGradientAt (Set.mem_univ u) (Set.mem_univ xStar)
      (hf u).hasGradientAt
    rw [← neg_sub u xStar, inner_neg_right] at h
    linarith
  have htel := anytime_telescoped_aux hM g hconv hf hcx K_loc hKavg η_fn β_fn x₀ S ht1 htT
  simp only [zero_mul, add_zero] at htel
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hlhs :
      (2 * (M : ℝ))⁻¹ * ∑ i : Fin M,
          (t : ℝ) ^ 2 * deltaIter g f xStar K_loc hKavg η_fn β_fn gammaSched x₀ S t i ≤
        (M : ℝ)⁻¹ * ∑ i : Fin M,
          alphaCum t * deltaIter g f xStar K_loc hKavg η_fn β_fn gammaSched x₀ S t i := by
    have hrewrite :
        (2 * (M : ℝ))⁻¹ * ∑ i : Fin M,
            (t : ℝ) ^ 2 * deltaIter g f xStar K_loc hKavg η_fn β_fn gammaSched x₀ S t i =
          (M : ℝ)⁻¹ * ∑ i : Fin M,
            ((t : ℝ) ^ 2 / 2) * deltaIter g f xStar K_loc hKavg η_fn β_fn gammaSched x₀ S t i := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hrewrite]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (inv_nonneg.2 hMpos.le)
    exact mul_le_mul_of_nonneg_right (sq_div_two_le_alphaCum t) (sub_nonneg.2 (hmin _))
  have hrhs :
      (M : ℝ)⁻¹ * ∑ i : Fin M, ∑ τ ∈ Finset.Icc 1 t,
          (τ : ℝ) *
            ⟪∇ f (evalPoint g K_loc hKavg η_fn β_fn gammaSched x₀ S τ i),
              xIter g K_loc hKavg η_fn β_fn gammaSched x₀ S τ i - xStar⟫ =
        (M : ℝ)⁻¹ * ∑ i : Fin M,
            ∑ τ ∈ (Finset.Icc 1 t).filter (fun τ => ¬ isSync K_loc τ),
              (τ : ℝ) *
                ⟪∇ f (bxIter g K_loc hKavg η_fn β_fn gammaSched x₀ S τ i),
                  xIter g K_loc hKavg η_fn β_fn gammaSched x₀ S τ i - xStar⟫ +
          (M : ℝ)⁻¹ * ∑ i : Fin M,
            ∑ τ ∈ (Finset.Icc 1 t).filter (fun τ => isSync K_loc τ),
              (τ : ℝ) *
                ⟪∇ f (bxAvg g K_loc hKavg η_fn β_fn gammaSched x₀ S τ),
                  xIter g K_loc hKavg η_fn β_fn gammaSched x₀ S τ i - xStar⟫ := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_comm, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 t) (isSync K_loc)]
    congr 1
    · refine Finset.sum_congr rfl fun τ hτ => ?_
      have hsync := (Finset.mem_filter.1 hτ).2
      rw [evalPoint_of_isSync _ _ _ _ _ _ _ _ hsync]
    · refine Finset.sum_congr rfl fun τ hτ => ?_
      have hsync := (Finset.mem_filter.1 hτ).2
      rw [evalPoint_of_not_isSync _ _ _ _ _ _ _ _ hsync]
  linarith

/-! ### Lemma D.1 (`lem:Bound`, `main.tex:856-945`) -/

omit [CompleteSpace E] in
/-- Single-step telescoping inequality for `‖x_t^(i) - xStar‖²` valid at BOTH local and
synchronization steps `1 ≤ t ≤ T`. -/
private theorem descent_step_avg {T M K_avg : ℕ} (hM : 0 < M) (g : E → Z → E) (K_loc : ℕ)
    (hKavg : 0 < K_avg) (η : ℝ) (β_fn γ_fn : ℕ → ℝ) (x₀ xStar : E) (S : SampleSpace T M K_avg Z)
    {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
    2 * η * ((M : ℝ)⁻¹ * ∑ i : Fin M,
        (t : ℝ) * ⟪dIter g K_loc hKavg (etaSched η) β_fn γ_fn x₀ S t i,
          xIter g K_loc hKavg (etaSched η) β_fn γ_fn x₀ S t i - xStar⟫) ≤
      (M : ℝ)⁻¹ * ∑ i : Fin M,
          ‖xIter g K_loc hKavg (etaSched η) β_fn γ_fn x₀ S t i - xStar‖ ^ 2 -
        (M : ℝ)⁻¹ * ∑ i : Fin M,
          ‖xIter g K_loc hKavg (etaSched η) β_fn γ_fn x₀ S (t + 1) i - xStar‖ ^ 2 +
        η ^ 2 * ((M : ℝ)⁻¹ * ∑ i : Fin M,
          (t : ℝ) ^ 2 * ‖dIter g K_loc hKavg (etaSched η) β_fn γ_fn x₀ S t i‖ ^ 2) := by
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  by_cases hsync : isSync K_loc t
  · -- Synchronization step `t ∈ S`
    have hstep : ∀ i : Fin M,
        2 * η * ((t : ℝ) * ⟪dIter g K_loc hKavg (etaSched η) β_fn γ_fn x₀ S t i,
            xAvg g K_loc hKavg (etaSched η) β_fn γ_fn x₀ S t - xStar⟫) =
          ‖xAvg g K_loc hKavg (etaSched η) β_fn γ_fn x₀ S t - xStar‖ ^ 2 -
            ‖xIter g K_loc hKavg (etaSched η) β_fn γ_fn x₀ S (t + 1) i - xStar‖ ^ 2 +
            η ^ 2 * ((t : ℝ) ^ 2 *
              ‖dIter g K_loc hKavg (etaSched η) β_fn γ_fn x₀ S t i‖ ^ 2) := by
      intro i
      rw [xIter_succ_of_isSync g K_loc hKavg (etaSched η) β_fn γ_fn x₀ S ht1 htT hsync i]
      have hre : xAvg g K_loc hKavg (etaSched η) β_fn γ_fn x₀ S t -
          etaSched η t • dIter g K_loc hKavg (etaSched η) β_fn γ_fn x₀ S t i - xStar =
          (xAvg g K_loc hKavg (etaSched η) β_fn γ_fn x₀ S t - xStar) -
            ((t : ℝ) * η) • dIter g K_loc hKavg (etaSched η) β_fn γ_fn x₀ S t i := by
        rw [etaSched_eq_mul]; abel
      have hsq := norm_sub_sq_real
        (xAvg g K_loc hKavg (etaSched η) β_fn γ_fn x₀ S t - xStar)
        (((t : ℝ) * η) • dIter g K_loc hKavg (etaSched η) β_fn γ_fn x₀ S t i)
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_right, real_inner_comm] at hsq
      rw [hre, hsq]
      ring
    -- By `dIter_eq_of_isSync`, `d_t^(i) = d_t^(i₀)` is constant across workers, so
    -- `(1/M) ∑_i ⟪d_t^(i), x_t - xStar⟫ = (1/M) ∑_i ⟪d_t^(i), x_t^(i) - xStar⟫`.
    have hi0 : Fin M := ⟨0, hM⟩
    have hdconst : ∀ i : Fin M,
        dIter g K_loc hKavg (etaSched η) β_fn γ_fn x₀ S t i =
          dIter g K_loc hKavg (etaSched η) β_fn γ_fn x₀ S t hi0 := fun i =>
      dIter_eq_of_isSync g K_loc hKavg (etaSched η) β_fn γ_fn x₀ S ht1 htT hsync i hi0
    have hlhs_eq :
        (M : ℝ)⁻¹ * ∑ i : Fin M,
            (t : ℝ) * ⟪dIter g K_loc hKavg (etaSched η) β_fn γ_fn x₀ S t i,
              xIter g K_loc hKavg (etaSched η) β_fn γ_fn x₀ S t i - xStar⟫ =
          (M : ℝ)⁻¹ * ∑ i : Fin M,
            (t : ℝ) * ⟪dIter g K_loc hKavg (etaSched η) β_fn γ_fn x₀ S t i,
              xAvg g K_loc hKavg (etaSched η) β_fn γ_fn x₀ S t - xStar⟫ := by
      simp_rw [hdconst]
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← inner_sum, ← inner_sum]
      have hsum_eq :
          ∑ i : Fin M, (xIter g K_loc hKavg (etaSched η) β_fn γ_fn x₀ S t i - xStar) =
            ∑ _i : Fin M, (xAvg g K_loc hKavg (etaSched η) β_fn γ_fn x₀ S t - xStar) := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
        congr 1
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℝ M, xAvg_eq_avg, smul_smul, mul_inv_cancel₀ hMr, one_smul]
      rw [hsum_eq]
    have hjensen :
        ‖xAvg g K_loc hKavg (etaSched η) β_fn γ_fn x₀ S t - xStar‖ ^ 2 ≤
          (M : ℝ)⁻¹ * ∑ i : Fin M,
            ‖xIter g K_loc hKavg (etaSched η) β_fn γ_fn x₀ S t i - xStar‖ ^ 2 := by
      have hre : xAvg g K_loc hKavg (etaSched η) β_fn γ_fn x₀ S t - xStar =
          (M : ℝ)⁻¹ • ∑ i : Fin M,
            (xIter g K_loc hKavg (etaSched η) β_fn γ_fn x₀ S t i - xStar) := by
        rw [xAvg_eq_avg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ M xStar, smul_sub, smul_smul,
          inv_mul_cancel₀ hMr, one_smul]
      rw [hre]
      exact norm_sq_avg_le hM _
    rw [hlhs_eq, ← mul_assoc, mul_comm (2 * η) (M : ℝ)⁻¹, mul_assoc, Finset.mul_sum]
    simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    rw [mul_add, mul_sub, ← mul_assoc, inv_mul_cancel₀ hMr, one_mul,
      ← mul_assoc (M : ℝ)⁻¹ (η ^ 2), mul_comm (M : ℝ)⁻¹ (η ^ 2), mul_assoc]
    linarith
  · -- Local step `t ∉ S`
    have hstep : ∀ i : Fin M,
        2 * η * ((t : ℝ) * ⟪dIter g K_loc hKavg (etaSched η) β_fn γ_fn x₀ S t i,
            xIter g K_loc hKavg (etaSched η) β_fn γ_fn x₀ S t i - xStar⟫) =
          ‖xIter g K_loc hKavg (etaSched η) β_fn γ_fn x₀ S t i - xStar‖ ^ 2 -
            ‖xIter g K_loc hKavg (etaSched η) β_fn γ_fn x₀ S (t + 1) i - xStar‖ ^ 2 +
            η ^ 2 * ((t : ℝ) ^ 2 *
              ‖dIter g K_loc hKavg (etaSched η) β_fn γ_fn x₀ S t i‖ ^ 2) := by
      intro i
      rw [xIter_succ_of_not_isSync g K_loc hKavg (etaSched η) β_fn γ_fn x₀ S ht1 htT hsync i]
      have hre : xIter g K_loc hKavg (etaSched η) β_fn γ_fn x₀ S t i -
          etaSched η t • dIter g K_loc hKavg (etaSched η) β_fn γ_fn x₀ S t i - xStar =
          (xIter g K_loc hKavg (etaSched η) β_fn γ_fn x₀ S t i - xStar) -
            ((t : ℝ) * η) • dIter g K_loc hKavg (etaSched η) β_fn γ_fn x₀ S t i := by
        rw [etaSched_eq_mul]; abel
      have hsq := norm_sub_sq_real
        (xIter g K_loc hKavg (etaSched η) β_fn γ_fn x₀ S t i - xStar)
        (((t : ℝ) * η) • dIter g K_loc hKavg (etaSched η) β_fn γ_fn x₀ S t i)
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_right, real_inner_comm] at hsq
      rw [hre, hsq]
      ring
    rw [← mul_assoc, mul_comm (2 * η) (M : ℝ)⁻¹, mul_assoc, Finset.mul_sum]
    simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [mul_add, mul_sub, ← mul_assoc (M : ℝ)⁻¹ (η ^ 2), mul_comm (M : ℝ)⁻¹ (η ^ 2), mul_assoc]

omit [CompleteSpace E] in
/-- Pre-`lem:smooth-functions` version of **Lemma D.1 (`lem:Bound`, `main.tex:937-938`)**:
keeps `η t² ‖∇ f (evalPoint_t^(i))‖²` explicitly before applying `lem:smooth-functions`. -/
theorem lemma_bound_grad {T M K_avg : ℕ} (hM : 0 < M) (g : E → Z → E) (gradF : E → E)
    (K_loc : ℕ) (hKavg : 0 < K_avg) {η : ℝ} (hη : 0 < η) (β_fn γ_fn : ℕ → ℝ) (x₀ xStar : E)
    (S : SampleSpace T M K_avg Z) {s : ℕ} (hsT : s ≤ T) :
    (2 * η * (M : ℝ))⁻¹ * ∑ i : Fin M,
        ‖xIter g K_loc hKavg (etaSched η) β_fn γ_fn x₀ S (s + 1) i - xStar‖ ^ 2 +
      (M : ℝ)⁻¹ * ∑ i : Fin M, ∑ t ∈ Finset.Icc 1 s,
        (t : ℝ) * ⟪dIter g K_loc hKavg (etaSched η) β_fn γ_fn x₀ S t i,
          xIter g K_loc hKavg (etaSched η) β_fn γ_fn x₀ S t i - xStar⟫ ≤
      ‖x₀ - xStar‖ ^ 2 / (2 * η) +
        η * ((M : ℝ)⁻¹ * ∑ i : Fin M, ∑ t ∈ Finset.Icc 1 s,
          (t : ℝ) ^ 2 *
            ‖gradF (evalPoint g K_loc hKavg (etaSched η) β_fn γ_fn x₀ S t i)‖ ^ 2) +
        η * ((M : ℝ)⁻¹ * ∑ i : Fin M, ∑ t ∈ Finset.Icc 1 s,
          (t : ℝ) ^ 2 *
            ‖epsIter g gradF K_loc hKavg (etaSched η) β_fn γ_fn x₀ S t i‖ ^ 2) := by
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  -- First telescope `descent_step_avg` over `t = 1, ..., s`.
  have htel : ∀ n : ℕ, n ≤ T →
      2 * η * ((M : ℝ)⁻¹ * ∑ i : Fin M, ∑ t ∈ Finset.Icc 1 n,
          (t : ℝ) * ⟪dIter g K_loc hKavg (etaSched η) β_fn γ_fn x₀ S t i,
            xIter g K_loc hKavg (etaSched η) β_fn γ_fn x₀ S t i - xStar⟫) ≤
        ‖x₀ - xStar‖ ^ 2 -
          (M : ℝ)⁻¹ * ∑ i : Fin M,
            ‖xIter g K_loc hKavg (etaSched η) β_fn γ_fn x₀ S (n + 1) i - xStar‖ ^ 2 +
          η ^ 2 * ((M : ℝ)⁻¹ * ∑ i : Fin M, ∑ t ∈ Finset.Icc 1 n,
            (t : ℝ) ^ 2 * ‖dIter g K_loc hKavg (etaSched η) β_fn γ_fn x₀ S t i‖ ^ 2) := by
    intro n hnT
    induction n with
    | zero =>
      simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty, mul_zero,
        zero_add, xIter_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ hMr, one_mul, sub_self, le_refl]
    | succ k ih =>
      have hkT : k ≤ T := by omega
      have hih := ih hkT
      have hstep := descent_step_avg hM g K_loc hKavg η β_fn γ_fn x₀ xStar S
        (by omega : 1 ≤ k + 1) hnT
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
      simp_rw [hIcc, Finset.sum_insert hnotmem, Finset.sum_add_distrib, mul_add]
      linarith
  have ht := htel s hsT
  -- Split `‖d_t^(i)‖² ≤ 2 ‖gradF (evalPoint t i)‖² + 2 ‖eps_t^(i)‖²`
  have hsplit : ∀ (i : Fin M) (t : ℕ),
      ‖dIter g K_loc hKavg (etaSched η) β_fn γ_fn x₀ S t i‖ ^ 2 ≤
        2 * ‖gradF (evalPoint g K_loc hKavg (etaSched η) β_fn γ_fn x₀ S t i)‖ ^ 2 +
          2 * ‖epsIter g gradF K_loc hKavg (etaSched η) β_fn γ_fn x₀ S t i‖ ^ 2 := by
    intro i t
    have heq : dIter g K_loc hKavg (etaSched η) β_fn γ_fn x₀ S t i =
        gradF (evalPoint g K_loc hKavg (etaSched η) β_fn γ_fn x₀ S t i) +
          epsIter g gradF K_loc hKavg (etaSched η) β_fn γ_fn x₀ S t i := by
      rw [epsIter_eq_sub]; abel
    rw [heq]
    exact norm_add_sq_le_two _ _
  have hdsq :
      (M : ℝ)⁻¹ * ∑ i : Fin M, ∑ t ∈ Finset.Icc 1 s,
          (t : ℝ) ^ 2 * ‖dIter g K_loc hKavg (etaSched η) β_fn γ_fn x₀ S t i‖ ^ 2 ≤
        2 * ((M : ℝ)⁻¹ * ∑ i : Fin M, ∑ t ∈ Finset.Icc 1 s,
            (t : ℝ) ^ 2 *
              ‖gradF (evalPoint g K_loc hKavg (etaSched η) β_fn γ_fn x₀ S t i)‖ ^ 2) +
          2 * ((M : ℝ)⁻¹ * ∑ i : Fin M, ∑ t ∈ Finset.Icc 1 s,
            (t : ℝ) ^ 2 *
              ‖epsIter g gradF K_loc hKavg (etaSched η) β_fn γ_fn x₀ S t i‖ ^ 2) := by
    have hsum :
        ∑ i : Fin M, ∑ t ∈ Finset.Icc 1 s,
            (t : ℝ) ^ 2 * ‖dIter g K_loc hKavg (etaSched η) β_fn γ_fn x₀ S t i‖ ^ 2 ≤
          2 * ∑ i : Fin M, ∑ t ∈ Finset.Icc 1 s,
              (t : ℝ) ^ 2 *
                ‖gradF (evalPoint g K_loc hKavg (etaSched η) β_fn γ_fn x₀ S t i)‖ ^ 2 +
            2 * ∑ i : Fin M, ∑ t ∈ Finset.Icc 1 s,
              (t : ℝ) ^ 2 *
                ‖epsIter g gradF K_loc hKavg (etaSched η) β_fn γ_fn x₀ S t i‖ ^ 2 := by
      rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun t _ => ?_
      have h := mul_le_mul_of_nonneg_left (hsplit i t) (sq_nonneg (t : ℝ))
      linarith
    have hscaled := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hMpos.le)
    linarith
  have h2η : 0 < 2 * η := by positivity
  rw [← mul_le_mul_iff_right₀ h2η]
  have hmul_lhs :
      2 * η * ((2 * η * (M : ℝ))⁻¹ * ∑ i : Fin M,
          ‖xIter g K_loc hKavg (etaSched η) β_fn γ_fn x₀ S (s + 1) i - xStar‖ ^ 2) =
        (M : ℝ)⁻¹ * ∑ i : Fin M,
          ‖xIter g K_loc hKavg (etaSched η) β_fn γ_fn x₀ S (s + 1) i - xStar‖ ^ 2 := by
    field_simp
  have hmul_D : 2 * η * (‖x₀ - xStar‖ ^ 2 / (2 * η)) = ‖x₀ - xStar‖ ^ 2 := by field_simp
  have hηsq := mul_le_mul_of_nonneg_left hdsq (sq_nonneg η)
  rw [mul_add, mul_add, mul_add, hmul_lhs, hmul_D]
  linarith

/-- **Lemma D.1 (`lem:Bound`, `main.tex:856-945`)**:
For convex `L`-smooth `f` with global minimizer `xStar` and Algorithm 3 with `γ_t = 2 / (t + 2)`
and `η_t = t · η` (`η > 0`), for any `s ≤ T`:
`(1 / (2 η M)) ∑_i ‖x_{s+1}^(i) - xStar‖² + (1 / M) ∑_i ∑_{t=1}^s t ⟪d_t^(i), x_t^(i) - xStar⟫
  ≤ D_1² / (2 η) + (2 L η / M) ∑_i ∑_{t=1}^s t² Δ_t^(i) + (η / M) ∑_i ∑_{t=1}^s t² ‖ε_t^(i)‖²`. -/
theorem lemma_bound {T M K_avg : ℕ} (hM : 0 < M) (g : E → Z → E) {f : E → ℝ} {L : ℝ≥0} {xStar : E}
    (hf : Differentiable ℝ f) (hLip : LipschitzWith L (∇ f)) (hmin : ∀ y, f xStar ≤ f y)
    (K_loc : ℕ) (hKavg : 0 < K_avg) {η : ℝ} (hη : 0 < η) (β_fn : ℕ → ℝ) (x₀ : E)
    (S : SampleSpace T M K_avg Z) {s : ℕ} (hsT : s ≤ T) :
    (2 * η * (M : ℝ))⁻¹ * ∑ i : Fin M,
        ‖xIter g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S (s + 1) i - xStar‖ ^ 2 +
      (M : ℝ)⁻¹ * ∑ i : Fin M, ∑ t ∈ Finset.Icc 1 s,
        (t : ℝ) * ⟪dIter g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S t i,
          xIter g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S t i - xStar⟫ ≤
      ‖x₀ - xStar‖ ^ 2 / (2 * η) +
        2 * (L : ℝ) * η * ((M : ℝ)⁻¹ * ∑ i : Fin M, ∑ t ∈ Finset.Icc 1 s,
          (t : ℝ) ^ 2 *
            deltaIter g f xStar K_loc hKavg (etaSched η) β_fn gammaSched x₀ S t i) +
        η * ((M : ℝ)⁻¹ * ∑ i : Fin M, ∑ t ∈ Finset.Icc 1 s,
          (t : ℝ) ^ 2 *
            ‖epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S t i‖ ^ 2) := by
  have hpre := lemma_bound_grad hM g (∇ f) K_loc hKavg hη β_fn gammaSched x₀ xStar S hsT
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hsm :
      (M : ℝ)⁻¹ * ∑ i : Fin M, ∑ t ∈ Finset.Icc 1 s,
          (t : ℝ) ^ 2 *
            ‖∇ f (evalPoint g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S t i)‖ ^ 2 ≤
        2 * (L : ℝ) * ((M : ℝ)⁻¹ * ∑ i : Fin M, ∑ t ∈ Finset.Icc 1 s,
          (t : ℝ) ^ 2 *
            deltaIter g f xStar K_loc hKavg (etaSched η) β_fn gammaSched x₀ S t i) := by
    rw [← mul_assoc (2 * (L : ℝ)), mul_comm (2 * (L : ℝ)) (M : ℝ)⁻¹, mul_assoc (M : ℝ)⁻¹]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hMpos.le)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    have h := mul_le_mul_of_nonneg_left (lemma_smooth_functions hf hLip hmin
      (evalPoint g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S t i)) (sq_nonneg (t : ℝ))
    rw [deltaIter_eq_sub]
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsm hη.le
  linarith


end Papers.arxiv_2606_01128
