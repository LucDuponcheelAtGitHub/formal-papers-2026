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

public import Papers.arxiv_2606_01128.AnytimeAndBound
public import Papers.arxiv_2606_01128.Defs
import Papers.arxiv_2606_01128.Smoothness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pathwise distance, worker-drift, and regret bounds (`arXiv:2606.01128v1`, Lemmas D.2, D.3, F.1)

This module proves the pathwise distance bounds (repaired **Lemma D.2**, `lem:dist`,
`main.tex:947-955`), worker-drift bound (repaired **Lemma D.3**, `lem:diff`,
`main.tex:1001-1034`), and regret bound (**Lemma F.1**, `lem:reg-mu`, `main.tex:1231-1261`).
-/

public section

open Finset InnerProductSpace
open scoped RealInnerProductSpace NNReal Gradient

namespace Papers.arxiv_2606_01128

variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-! ### Repaired Lemma D.2 (`lem:dist`, `main.tex:947-955`) — pathwise -/

/-- Parameterized pathwise **Lemma D.2 (`lem:dist`)** under the sharp step-size condition
`η ≤ 1 / (2 L T)`: for any `α ≥ 2` and `1 ≤ t ≤ T`,
`(1 / M) ∑_i ‖x_t^(i) - xStar‖² ≤ (α / (α - 1)) D_1² +
  (α² / (α - 1)) (η² t / M) ∑_i ∑_{k=1}^t k² ‖ε_k^(i)‖²`.
Setting `α = 2` yields the exact constants of `tildeDSqPathwise`. -/
theorem lemma_dist_x_pathwise_alpha {T M K_avg : ℕ} (hM : 0 < M) (g : E → Z → E) {f : E → ℝ}
    {L : ℝ≥0} {xStar : E} (hL : 0 < (L : ℝ)) (hconv : ConvexOn ℝ Set.univ f)
    (hf : Differentiable ℝ f) (hLip : LipschitzWith L (∇ f)) (hmin : ∀ y, f xStar ≤ f y)
    (K_loc : ℕ) (hKavg : 0 < K_avg) {η α : ℝ} (hη : 0 < η) (hα : 2 ≤ α)
    (hηL : ∀ k : ℕ, 1 ≤ k → k < T → η ≤ 1 / (2 * (L : ℝ) * (k : ℝ)))
    (β_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z) {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
    (M : ℝ)⁻¹ * ∑ i : Fin M,
        ‖xIter g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S t i - xStar‖ ^ 2 ≤
      (α / (α - 1)) * ‖x₀ - xStar‖ ^ 2 +
        (α ^ 2 / (α - 1)) * η ^ 2 * (t : ℝ) *
          ((M : ℝ)⁻¹ * ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 t,
            (k : ℝ) ^ 2 *
              ‖epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S k i‖ ^ 2) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hα1 : 0 < α - 1 := by linarith
  have hα0 : 0 < α := by linarith
  set A : ℕ → ℝ := fun τ =>
    (M : ℝ)⁻¹ * ∑ i : Fin M,
      ‖xIter g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S τ i - xStar‖ ^ 2
  set Esum : ℝ :=
    (M : ℝ)⁻¹ * ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 t,
      (k : ℝ) ^ 2 *
        ‖epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S k i‖ ^ 2
  have hEsum_nonneg : 0 ≤ Esum :=
    mul_nonneg (inv_nonneg.2 hMpos.le)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _)
        (sq_nonneg _))
  have hA1 : A 1 = ‖x₀ - xStar‖ ^ 2 := by
    simp only [A, xIter_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hMr, one_mul]
  by_cases ht_eq1 : t = 1
  · subst ht_eq1
    change A 1 ≤ _
    rw [hA1]
    have hge1 : 1 ≤ α / (α - 1) := by rw [le_div_iff₀ hα1]; linarith
    have hD_le : ‖x₀ - xStar‖ ^ 2 ≤ (α / (α - 1)) * ‖x₀ - xStar‖ ^ 2 := by
      simpa using mul_le_mul_of_nonneg_right hge1 (sq_nonneg ‖x₀ - xStar‖)
    have hE_nonneg : 0 ≤ (α ^ 2 / (α - 1)) * η ^ 2 * (1 : ℝ) * Esum := by positivity
    linarith
  · -- `t ≥ 2`: apply Young's inequality with `λ = α · η · (t - 1)` for every `τ ∈ {1, ..., t}`
    have ht2 : 2 ≤ t := by omega
    set tm1 : ℕ := t - 1
    have htm1_pos : 1 ≤ tm1 := by omega
    have htm1R_pos : (0 : ℝ) < tm1 := by exact_mod_cast htm1_pos
    have htm1R_eq : (tm1 : ℝ) = (t : ℝ) - 1 := by
      have : tm1 + 1 = t := by omega
      have hcast : (tm1 : ℝ) + 1 = (t : ℝ) := by exact_mod_cast this
      linarith
    set B : ℝ := ‖x₀ - xStar‖ ^ 2 + α * η ^ 2 * (t : ℝ) * Esum
    have hB_nonneg : 0 ≤ B := by positivity
    have hrec_all : ∀ τ : ℕ, 1 ≤ τ → τ ≤ t →
        A τ ≤ B + ((1 / α) / (tm1 : ℝ)) * ∑ k ∈ Finset.Icc 1 tm1, A k := by
      intro τ hτ1 hτt
      by_cases hτ_eq1 : τ = 1
      · subst hτ_eq1
        rw [hA1]
        have hsumA_nonneg : 0 ≤ ∑ k ∈ Finset.Icc 1 tm1, A k :=
          Finset.sum_nonneg fun _ _ =>
            mul_nonneg (inv_nonneg.2 hMpos.le) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        have h1 : 0 ≤ α * η ^ 2 * (t : ℝ) * Esum := by positivity
        have h2 : 0 ≤ ((1 / α) / (tm1 : ℝ)) * ∑ k ∈ Finset.Icc 1 tm1, A k := by positivity
        linarith [show B = ‖x₀ - xStar‖ ^ 2 + α * η ^ 2 * (t : ℝ) * Esum from rfl]
      · -- `τ = s + 1` with `1 ≤ s ≤ tm1`
        obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ τ)
        have hs1 : 1 ≤ s := by omega
        have hstm1 : s ≤ tm1 := by omega
        have hsT : s ≤ T := by omega
        have hbd := lemma_bound_grad hM g (∇ f) K_loc hKavg hη β_fn gammaSched x₀ xStar S hsT
        have hany := lemma_anytime_cocoercive hM g hL hconv hf hLip hmin K_loc hKavg
          (etaSched η) β_fn x₀ S hs1 hsT
        -- Split `d_k^(i) = ∇f(evalPoint_k^(i)) + eps_k^(i)` in the inner product
        have hsplit_inner :
            (M : ℝ)⁻¹ * ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 s,
                (k : ℝ) * ⟪dIter g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S k i,
                  xIter g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S k i - xStar⟫ =
              (M : ℝ)⁻¹ * ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 s,
                  (k : ℝ) *
                    ⟪∇ f (evalPoint g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S k i),
                      xIter g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S k i - xStar⟫ +
                (M : ℝ)⁻¹ * ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 s,
                  (k : ℝ) *
                    ⟪epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S k i,
                      xIter g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S k i - xStar⟫ := by
          rw [← mul_add, ← Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hd : dIter g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S k i =
              ∇ f (evalPoint g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S k i) +
                epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S k i := by
            rw [epsIter_eq_sub]; abel
          rw [hd, inner_add_left, mul_add]
        -- Young's inequality with `λ = α * η * tm1`
        set lam : ℝ := α * η * (tm1 : ℝ)
        have hlam : 0 < lam := by positivity
        have hyoung :
            -((M : ℝ)⁻¹ * ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 s,
                (k : ℝ) *
                  ⟪epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S k i,
                    xIter g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S k i - xStar⟫) ≤
              (lam / 2) * ((M : ℝ)⁻¹ * ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 s,
                  (k : ℝ) ^ 2 *
                    ‖epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S k i‖ ^ 2) +
                (1 / (2 * lam)) * ∑ k ∈ Finset.Icc 1 s, A k := by
          have hpt : ∀ (i : Fin M) (k : ℕ),
              -((k : ℝ) *
                ⟪epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S k i,
                  xIter g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S k i - xStar⟫) ≤
                (lam / 2) * ((k : ℝ) ^ 2 *
                  ‖epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S k i‖ ^ 2) +
                (1 / (2 * lam)) *
                  ‖xIter g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S k i - xStar‖ ^ 2 := by
            intro i k
            have h := neg_inner_le_young hlam
              ((k : ℝ) • epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S k i)
              (xIter g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S k i - xStar)
            rw [real_inner_smul_left, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg k),
              mul_pow] at h
            exact h
          have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
            Finset.sum_le_sum (s := Finset.Icc 1 s) fun k _ => hpt i k
          simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
          have hscaled := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hMpos.le)
          have hswap :
              (M : ℝ)⁻¹ * ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 s,
                  ‖xIter g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S k i - xStar‖ ^ 2 =
                ∑ k ∈ Finset.Icc 1 s, A k := by
            rw [Finset.sum_comm, Finset.mul_sum]
          rw [mul_neg, mul_add] at hscaled
          have h1 : (M : ℝ)⁻¹ * (lam / 2 * ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 s,
              (k : ℝ) ^ 2 *
                ‖epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S k i‖ ^ 2) =
              (lam / 2) * ((M : ℝ)⁻¹ * ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 s,
                (k : ℝ) ^ 2 *
                  ‖epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S k i‖ ^ 2) := by
            ring
          have h2 : (M : ℝ)⁻¹ * (1 / (2 * lam) * ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 s,
              ‖xIter g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S k i - xStar‖ ^ 2) =
              (1 / (2 * lam)) * ∑ k ∈ Finset.Icc 1 s, A k := by
            rw [← hswap]; ring
          linarith
        -- Cancel `η k² ‖∇f‖² ≤ (2 L)⁻¹ k ‖∇f‖²` for every `k ∈ Icc 1 s`
        have hgrad_cancel :
            η * ((M : ℝ)⁻¹ * ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 s,
                (k : ℝ) ^ 2 *
                  ‖∇ f (evalPoint g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S k i)‖ ^ 2) ≤
              (2 * (L : ℝ))⁻¹ * ((M : ℝ)⁻¹ * ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 s,
                (k : ℝ) *
                  ‖∇ f (evalPoint g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S k i)‖ ^ 2) := by
          rw [← mul_assoc, mul_comm η (M : ℝ)⁻¹, mul_assoc,
            ← mul_assoc (2 * (L : ℝ))⁻¹, mul_comm (2 * (L : ℝ))⁻¹ (M : ℝ)⁻¹, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hMpos.le)
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_le_sum fun k hk => ?_
          have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
          have hkT : k < T := by have := (Finset.mem_Icc.1 hk).2; omega
          have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
          have hηk := hηL k hk1 hkT
          have hcoef : η * (k : ℝ) ^ 2 ≤ (2 * (L : ℝ))⁻¹ * (k : ℝ) := by
            have h1 : η * (2 * (L : ℝ) * (k : ℝ)) ≤ 1 := by
              rwa [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (L : ℝ) * (k : ℝ))] at hηk
            have h2L : 0 < 2 * (L : ℝ) := by positivity
            rw [← mul_le_mul_iff_right₀ h2L]
            have hl : 2 * (L : ℝ) * ((2 * (L : ℝ))⁻¹ * (k : ℝ)) = (k : ℝ) := by field_simp
            rw [hl]
            nlinarith
          have hmul := mul_le_mul_of_nonneg_right hcoef (sq_nonneg
            ‖∇ f (evalPoint g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S k i)‖)
          linarith
        -- Drop non-negative `alphaCum s * deltaIter s i`
        have hdelta_nonneg :
            0 ≤ (M : ℝ)⁻¹ * ∑ i : Fin M,
              alphaCum s * deltaIter g f xStar K_loc hKavg (etaSched η) β_fn gammaSched x₀ S s i :=
          mul_nonneg (inv_nonneg.2 hMpos.le)
            (Finset.sum_nonneg fun _ _ => mul_nonneg (alphaCum_pos hs1).le (sub_nonneg.2 (hmin _)))
        -- Extend sums from `Icc 1 s` to `Icc 1 t` and `Icc 1 tm1`
        have hE_le :
            (M : ℝ)⁻¹ * ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 s,
                (k : ℝ) ^ 2 *
                  ‖epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S k i‖ ^ 2 ≤
              Esum := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
              fun _ _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (inv_nonneg.2 hMpos.le)
        have hA_le : ∑ k ∈ Finset.Icc 1 s, A k ≤ ∑ k ∈ Finset.Icc 1 tm1, A k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hstm1)
            fun _ _ _ => mul_nonneg (inv_nonneg.2 hMpos.le)
              (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        -- Combine into `A (s + 1) / (2 η) ≤ D₁² / (2 η) + (lam / 2 + η) Esum + (1 / (2 lam)) ∑ A`
        have hcomb :
            (2 * η)⁻¹ * A (s + 1) ≤
              ‖x₀ - xStar‖ ^ 2 / (2 * η) + (lam / 2 + η) * Esum +
                (1 / (2 * lam)) * ∑ k ∈ Finset.Icc 1 tm1, A k := by
          have hlhs_eq :
              (2 * η * (M : ℝ))⁻¹ * ∑ i : Fin M,
                  ‖xIter g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S (s + 1) i - xStar‖ ^ 2 =
                (2 * η)⁻¹ * A (s + 1) := by
            simp only [A]; field_simp
          rw [← hlhs_eq]
          have h1 := mul_le_mul_of_nonneg_left hE_le (by positivity : 0 ≤ lam / 2 + η)
          have h2 := mul_le_mul_of_nonneg_left hA_le (by positivity : 0 ≤ 1 / (2 * lam))
          linarith
        -- Multiply by `2 η > 0` and use `α * (t - 1) + 2 ≤ α * t` (since `α ≥ 2`)
        have h2η : 0 < 2 * η := by positivity
        have hmul := mul_le_mul_of_nonneg_left hcomb h2η.le
        have hleft : 2 * η * ((2 * η)⁻¹ * A (s + 1)) = A (s + 1) := by field_simp
        have hD : 2 * η * (‖x₀ - xStar‖ ^ 2 / (2 * η)) = ‖x₀ - xStar‖ ^ 2 := by field_simp
        have hEcoef : 2 * η * (lam / 2 + η) ≤ α * η ^ 2 * (t : ℝ) := by
          have hsimp : 2 * η * (lam / 2 + η) = η ^ 2 * (α * (tm1 : ℝ) + 2) := by
            simp only [lam]; ring
          rw [hsimp, htm1R_eq]
          nlinarith [sq_nonneg η]
        have hAcoef : 2 * η * (1 / (2 * lam)) = (1 / α) / (tm1 : ℝ) := by
          simp only [lam]; field_simp
        have hEbound := mul_le_mul_of_nonneg_right hEcoef hEsum_nonneg
        have hmul' : A (s + 1) ≤ ‖x₀ - xStar‖ ^ 2 + 2 * η * (lam / 2 + η) * Esum +
            ((1 / α) / (tm1 : ℝ)) * ∑ k ∈ Finset.Icc 1 tm1, A k := by
          calc A (s + 1) = 2 * η * ((2 * η)⁻¹ * A (s + 1)) := hleft.symm
            _ ≤ 2 * η * (‖x₀ - xStar‖ ^ 2 / (2 * η) + (lam / 2 + η) * Esum +
                  1 / (2 * lam) * ∑ k ∈ Finset.Icc 1 tm1, A k) := hmul
            _ = ‖x₀ - xStar‖ ^ 2 + 2 * η * (lam / 2 + η) * Esum +
                  ((1 / α) / (tm1 : ℝ)) * ∑ k ∈ Finset.Icc 1 tm1, A k := by
                rw [mul_add, mul_add, hD, ← mul_assoc (2 * η) (lam / 2 + η),
                  ← mul_assoc (2 * η) (1 / (2 * lam)), hAcoef]
        linarith [show B = ‖x₀ - xStar‖ ^ 2 + α * η ^ 2 * (t : ℝ) * Esum from rfl]
    -- Apply `lemma_generic_factor` on `Icc 1 tm1` with `ρ = 1 / α < 1`
    have hρ0 : 0 ≤ 1 / α := by positivity
    have hρ1 : 1 / α < 1 := by rw [div_lt_one hα0]; linarith
    have hgen : ∀ k ∈ Finset.Icc 1 tm1, A k ≤ B / (1 - 1 / α) := fun k hk =>
      lemma_generic_factor htm1_pos hρ0 hρ1
        (fun τ hτ => hrec_all τ (Finset.mem_Icc.1 hτ).1 (by have := (Finset.mem_Icc.1 hτ).2; omega))
        hk
    have hsum_le : ∑ k ∈ Finset.Icc 1 tm1, A k ≤ (tm1 : ℝ) * (B / (1 - 1 / α)) := by
      have h := Finset.sum_le_sum hgen
      simpa only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] using h
    have hAt := hrec_all t ht1 le_rfl
    have hstep := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ (1 / α) / (tm1 : ℝ))
    have hclose : B + ((1 / α) / (tm1 : ℝ)) * ((tm1 : ℝ) * (B / (1 - 1 / α))) =
        (α / (α - 1)) * ‖x₀ - xStar‖ ^ 2 + (α ^ 2 / (α - 1)) * η ^ 2 * (t : ℝ) * Esum := by
      have h1α : 1 - 1 / α ≠ 0 := by linarith
      simp only [B]
      field_simp
      ring
    linarith

/-- Pathwise **Lemma D.2 (`lem:dist`, `main.tex:947-955`)** for `x_t^(i)` and `x_t` under
the sharp step-size condition `η ≤ 1 / (2 L T)`. -/
theorem lemma_dist_x_pathwise {T M K_avg : ℕ} (hM : 0 < M) (g : E → Z → E) {f : E → ℝ}
    {L : ℝ≥0} {xStar : E} (hL : 0 < (L : ℝ)) (hconv : ConvexOn ℝ Set.univ f)
    (hf : Differentiable ℝ f) (hLip : LipschitzWith L (∇ f)) (hmin : ∀ y, f xStar ≤ f y)
    (K_loc : ℕ) (hKavg : 0 < K_avg) {η : ℝ} (hη : 0 < η)
    (hηL : ∀ k : ℕ, 1 ≤ k → k < T → η ≤ 1 / (2 * (L : ℝ) * (k : ℝ)))
    (β_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z) {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
    ‖xAvg g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S t - xStar‖ ^ 2 ≤
      (M : ℝ)⁻¹ * ∑ i : Fin M,
        ‖xIter g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S t i - xStar‖ ^ 2 ∧
    (M : ℝ)⁻¹ * ∑ i : Fin M,
        ‖xIter g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S t i - xStar‖ ^ 2 ≤
      tildeDSqPathwise g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ xStar η S t := by
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  constructor
  · have hre : xAvg g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S t - xStar =
        (M : ℝ)⁻¹ • ∑ i : Fin M,
          (xIter g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S t i - xStar) := by
      rw [xAvg_eq_avg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ M xStar, smul_sub, smul_smul,
        inv_mul_cancel₀ hMr, one_smul]
    rw [hre]
    exact norm_sq_avg_le hM _
  · have h := lemma_dist_x_pathwise_alpha hM g hL hconv hf hLip hmin K_loc hKavg hη
      (α := 2) le_rfl hηL β_fn x₀ S ht1 htT
    rw [tildeDSqPathwise_eq_add]
    norm_num at h
    convert h using 1
    ring

omit [CompleteSpace E] in
/-- Any non-decreasing upper bound `B t` on `(1 / M) ∑_i ‖x_t^(i) - xStar‖²` transfers directly
to `(1 / M) ∑_i ‖x̄_t^(i) - xStar‖²` (and hence `‖x̄_t - xStar‖²`), since `x̄_t^(i)` is a convex
combination of past iterates (`main.tex:998`). -/
theorem avg_norm_sq_bxIter_le_of_xIter {T M K_avg : ℕ} (hM : 0 < M) (g : E → Z → E)
    (K_loc : ℕ) (hKavg : 0 < K_avg) (η_fn β_fn : ℕ → ℝ) (x₀ xStar : E)
    (S : SampleSpace T M K_avg Z) {B : ℕ → ℝ} (hB_mono : ∀ ⦃s t⦄, s ≤ t → B s ≤ B t)
    (hxB : ∀ τ, 1 ≤ τ → τ ≤ T →
      (M : ℝ)⁻¹ * ∑ i : Fin M,
        ‖xIter g K_loc hKavg η_fn β_fn gammaSched x₀ S τ i - xStar‖ ^ 2 ≤ B τ)
    {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
    (M : ℝ)⁻¹ * ∑ i : Fin M,
        ‖bxIter g K_loc hKavg η_fn β_fn gammaSched x₀ S t i - xStar‖ ^ 2 ≤ B t := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  induction t with
  | zero => omega
  | succ n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      simpa [bxIter_one, xIter_one] using hxB 1 le_rfl htT
    · have hn1 : 1 ≤ n := by omega
      have hnT : n ≤ T := by omega
      have hih := ih hn1 hnT
      have hγ0 : 0 ≤ gammaSched n := gammaSched_nonneg n
      have hγ1 : gammaSched n ≤ 1 := by
        rw [gammaSched_eq_div, div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have hpt : ∀ i : Fin M,
          ‖bxIter g K_loc hKavg η_fn β_fn gammaSched x₀ S (n + 1) i - xStar‖ ^ 2 ≤
            gammaSched n *
                ‖xIter g K_loc hKavg η_fn β_fn gammaSched x₀ S (n + 1) i - xStar‖ ^ 2 +
              (1 - gammaSched n) *
                ‖evalPoint g K_loc hKavg η_fn β_fn gammaSched x₀ S n i - xStar‖ ^ 2 := by
        intro i
        rw [bxIter_succ_eq_evalPoint g K_loc hKavg η_fn β_fn gammaSched x₀ S hn1 hnT i]
        have hre :
            gammaSched n • xIter g K_loc hKavg η_fn β_fn gammaSched x₀ S (n + 1) i +
                (1 - gammaSched n) • evalPoint g K_loc hKavg η_fn β_fn gammaSched x₀ S n i - xStar =
              gammaSched n •
                  (xIter g K_loc hKavg η_fn β_fn gammaSched x₀ S (n + 1) i - xStar) +
                (1 - gammaSched n) •
                  (evalPoint g K_loc hKavg η_fn β_fn gammaSched x₀ S n i - xStar) := by
          rw [smul_sub, smul_sub]
          have h1 : gammaSched n • xStar + (1 - gammaSched n) • xStar = xStar := by
            rw [← add_smul, add_sub_cancel, one_smul]
          calc gammaSched n • xIter g K_loc hKavg η_fn β_fn gammaSched x₀ S (n + 1) i +
                (1 - gammaSched n) • evalPoint g K_loc hKavg η_fn β_fn gammaSched x₀ S n i - xStar
              = gammaSched n • xIter g K_loc hKavg η_fn β_fn gammaSched x₀ S (n + 1) i +
                  (1 - gammaSched n) • evalPoint g K_loc hKavg η_fn β_fn gammaSched x₀ S n i -
                  (gammaSched n • xStar + (1 - gammaSched n) • xStar) := by rw [h1]
            _ = _ := by abel
        rw [hre]
        have hcomb := norm_sq_convex_comb_add (gammaSched n)
          (xIter g K_loc hKavg η_fn β_fn gammaSched x₀ S (n + 1) i - xStar)
          (evalPoint g K_loc hKavg η_fn β_fn gammaSched x₀ S n i - xStar)
        have hnonneg : 0 ≤ gammaSched n * (1 - gammaSched n) *
            ‖(xIter g K_loc hKavg η_fn β_fn gammaSched x₀ S (n + 1) i - xStar) -
              (evalPoint g K_loc hKavg η_fn β_fn gammaSched x₀ S n i - xStar)‖ ^ 2 :=
          mul_nonneg (mul_nonneg hγ0 (sub_nonneg.2 hγ1)) (sq_nonneg _)
        linarith
      have heval_le :
          (M : ℝ)⁻¹ * ∑ i : Fin M,
              ‖evalPoint g K_loc hKavg η_fn β_fn gammaSched x₀ S n i - xStar‖ ^ 2 ≤
            (M : ℝ)⁻¹ * ∑ i : Fin M,
              ‖bxIter g K_loc hKavg η_fn β_fn gammaSched x₀ S n i - xStar‖ ^ 2 := by
        by_cases hsync : isSync K_loc n
        · simp only [evalPoint_of_isSync _ _ _ _ _ _ _ _ hsync, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hMr, one_mul]
          have hre : bxAvg g K_loc hKavg η_fn β_fn gammaSched x₀ S n - xStar =
              (M : ℝ)⁻¹ • ∑ i : Fin M,
                (bxIter g K_loc hKavg η_fn β_fn gammaSched x₀ S n i - xStar) := by
            rw [bxAvg_eq_avg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ M xStar, smul_sub, smul_smul,
              inv_mul_cancel₀ hMr, one_smul]
          rw [hre]
          exact norm_sq_avg_le hM _
        · simp only [evalPoint_of_not_isSync _ _ _ _ _ _ _ _ hsync, le_refl]
      have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hpt i
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
      have hscaled := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hMpos.le)
      rw [mul_add] at hscaled
      have hx_cur := hxB (n + 1) (by omega) htT
      have hprev_B : (M : ℝ)⁻¹ * ∑ i : Fin M,
          ‖evalPoint g K_loc hKavg η_fn β_fn gammaSched x₀ S n i - xStar‖ ^ 2 ≤ B (n + 1) :=
        heval_le.trans (hih.trans (hB_mono (Nat.le_succ n)))
      have h1 := mul_le_mul_of_nonneg_left hx_cur hγ0
      have h2 := mul_le_mul_of_nonneg_left hprev_B (sub_nonneg.2 hγ1)
      have hre1 : (M : ℝ)⁻¹ * (gammaSched n * ∑ i : Fin M,
          ‖xIter g K_loc hKavg η_fn β_fn gammaSched x₀ S (n + 1) i - xStar‖ ^ 2) =
          gammaSched n * ((M : ℝ)⁻¹ * ∑ i : Fin M,
            ‖xIter g K_loc hKavg η_fn β_fn gammaSched x₀ S (n + 1) i - xStar‖ ^ 2) := by ring
      have hre2 : (M : ℝ)⁻¹ * ((1 - gammaSched n) * ∑ i : Fin M,
          ‖evalPoint g K_loc hKavg η_fn β_fn gammaSched x₀ S n i - xStar‖ ^ 2) =
          (1 - gammaSched n) * ((M : ℝ)⁻¹ * ∑ i : Fin M,
            ‖evalPoint g K_loc hKavg η_fn β_fn gammaSched x₀ S n i - xStar‖ ^ 2) := by ring
      linarith

/-- Pathwise **Lemma D.2 (`lem:dist`, `main.tex:947-955`)** for `x̄_t^(i)` and `x̄_t` under
the sharp step-size condition `η ≤ 1 / (2 L T)`. -/
theorem lemma_dist_bx_pathwise {T M K_avg : ℕ} (hM : 0 < M) (g : E → Z → E) {f : E → ℝ}
    {L : ℝ≥0} {xStar : E} (hL : 0 < (L : ℝ)) (hconv : ConvexOn ℝ Set.univ f)
    (hf : Differentiable ℝ f) (hLip : LipschitzWith L (∇ f)) (hmin : ∀ y, f xStar ≤ f y)
    (K_loc : ℕ) (hKavg : 0 < K_avg) {η : ℝ} (hη : 0 < η)
    (hηL : ∀ k : ℕ, 1 ≤ k → k < T → η ≤ 1 / (2 * (L : ℝ) * (k : ℝ)))
    (β_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z) {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
    ‖bxAvg g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S t - xStar‖ ^ 2 ≤
      (M : ℝ)⁻¹ * ∑ i : Fin M,
        ‖bxIter g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S t i - xStar‖ ^ 2 ∧
    (M : ℝ)⁻¹ * ∑ i : Fin M,
        ‖bxIter g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S t i - xStar‖ ^ 2 ≤
      tildeDSqPathwise g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ xStar η S t := by
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  constructor
  · have hre : bxAvg g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S t - xStar =
        (M : ℝ)⁻¹ • ∑ i : Fin M,
          (bxIter g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S t i - xStar) := by
      rw [bxAvg_eq_avg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ M xStar, smul_sub, smul_smul,
        inv_mul_cancel₀ hMr, one_smul]
    rw [hre]
    exact norm_sq_avg_le hM _
  · refine avg_norm_sq_bxIter_le_of_xIter hM g K_loc hKavg (etaSched η) β_fn x₀ xStar S
      (B := tildeDSqPathwise g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ xStar η S)
      (fun s₁ s₂ hs => by
        rw [tildeDSqPathwise_eq_add, tildeDSqPathwise_eq_add]
        have hsR : (s₁ : ℝ) ≤ (s₂ : ℝ) := Nat.cast_le.2 hs
        have hsum_le :
            (∑ i : Fin M, ∑ k ∈ Finset.Icc 1 s₁,
                (k : ℝ) ^ 2 *
                  ‖epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S k i‖ ^ 2) ≤
              ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 s₂,
                (k : ℝ) ^ 2 *
                  ‖epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S k i‖ ^ 2 :=
          Finset.sum_le_sum fun i _ =>
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hs)
              fun _ _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
        have hsum_nn :
            0 ≤ ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 s₁,
              (k : ℝ) ^ 2 *
                ‖epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S k i‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
        gcongr)
      (fun τ hτ1 hτT =>
        (lemma_dist_x_pathwise hM g hL hconv hf hLip hmin K_loc hKavg hη hηL β_fn x₀ S hτ1 hτT).2)
      ht1 htT

/-! ### Repaired Lemma D.3 (`lem:diff`, `main.tex:1001-1034`) — pathwise -/

omit [CompleteSpace E] in
/-- Exact unrolled worker-disagreement formula (`main.tex:1017`):
for `1 ≤ t ≤ T`, letting `t₀ := lastSync K_loc (t - 1)`,
`α_{1:t} (x̄_t^(i) - x̄_t) = ∑_{τ = t₀ + 2}^t τ (x_τ^(i) - x_τ)`. -/
theorem alphaCum_smul_bxIter_sub_bxAvg {T M K_avg : ℕ} (hM : 0 < M) (g : E → Z → E) (K_loc : ℕ)
    (hKavg : 0 < K_avg) (η_fn β_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z) {t : ℕ}
    (ht1 : 1 ≤ t) (htT : t ≤ T) (i : Fin M) :
    alphaCum t • (bxIter g K_loc hKavg η_fn β_fn gammaSched x₀ S t i -
        bxAvg g K_loc hKavg η_fn β_fn gammaSched x₀ S t) =
      ∑ τ ∈ Finset.Icc (lastSync K_loc (t - 1) + 2) t,
        (τ : ℝ) • (xIter g K_loc hKavg η_fn β_fn gammaSched x₀ S τ i -
          xAvg g K_loc hKavg η_fn β_fn gammaSched x₀ S τ) := by
  set t0 := lastSync K_loc (t - 1)
  have ht0_le : t0 ≤ t - 1 := lastSync_le K_loc (t - 1)
  -- Prove for every `s` with `t0 + 1 ≤ s ≤ t` by induction on `s`.
  have hgen : ∀ s : ℕ, t0 + 1 ≤ s → s ≤ t →
      alphaCum s • (bxIter g K_loc hKavg η_fn β_fn gammaSched x₀ S s i -
          bxAvg g K_loc hKavg η_fn β_fn gammaSched x₀ S s) =
        ∑ τ ∈ Finset.Icc (t0 + 2) s,
          (τ : ℝ) • (xIter g K_loc hKavg η_fn β_fn gammaSched x₀ S τ i -
            xAvg g K_loc hKavg η_fn β_fn gammaSched x₀ S τ) := by
    intro s hs1 hst
    induction s with
    | zero => omega
    | succ k ih =>
      by_cases hbase : k = t0
      · subst hbase
        rw [Finset.Icc_eq_empty_of_lt (by omega : t0 + 1 < t0 + 2), Finset.sum_empty]
        have heq : bxIter g K_loc hKavg η_fn β_fn gammaSched x₀ S (t0 + 1) i =
            bxAvg g K_loc hKavg η_fn β_fn gammaSched x₀ S (t0 + 1) := by
          by_cases ht00 : t0 = 0
          · rw [ht00, zero_add, bxIter_one, bxAvg_one hM]
          · exact bxIter_succ_eq_bxAvg_of_isSync hM g K_loc hKavg η_fn β_fn gammaSched x₀ S
              (by omega : 1 ≤ t0) (by omega : t0 ≤ T) (isSync_lastSync K_loc (t - 1)) i
        simp [heq]
      · have hk_gt : t0 < k := by omega
        have hk_le : k ≤ t - 1 := by omega
        have hnot_sync : ¬ isSync K_loc k := not_isSync_of_gt_lastSync hk_gt hk_le
        have hih := ih (by omega) (by omega)
        have h1 := alphaCum_smul_bxIter_succ g K_loc hKavg η_fn β_fn x₀ S
          (by omega : 1 ≤ k) (by omega : k ≤ T) i
        have h2 := alphaCum_smul_bxAvg_succ hM g K_loc hKavg η_fn β_fn x₀ S
          (by omega : 1 ≤ k) (by omega : k ≤ T)
        rw [evalPoint_of_not_isSync _ _ _ _ _ _ _ _ hnot_sync] at h1
        have hIcc : Finset.Icc (t0 + 2) (k + 1) = insert (k + 1) (Finset.Icc (t0 + 2) k) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnotmem : k + 1 ∉ Finset.Icc (t0 + 2) k := by simp
        rw [hIcc, Finset.sum_insert hnotmem, ← hih, smul_sub, h1, h2]
        rw [smul_sub, smul_sub]
        abel
  exact hgen t (by omega) le_rfl

omit [CompleteSpace E] in
/-- General pathwise worker-drift bound (`lem:diff`, `main.tex:1001-1034`):
given any upper bound `B` on `(1 / M) ∑_i ‖x_τ^(i) - xStar‖²` for `τ ≤ t`,
`(1 / M) ∑_i ‖x̄_t^(i) - x̄_t‖² ≤ 4 K_loc² B / t²`. -/
theorem avg_norm_sq_bxIter_sub_bxAvg_le {T M K_avg : ℕ} (hM : 0 < M) (g : E → Z → E) (K_loc : ℕ)
    (hKavg : 0 < K_avg) (η_fn β_fn : ℕ → ℝ) (x₀ xStar : E) (S : SampleSpace T M K_avg Z) {t : ℕ}
    (ht1 : 1 ≤ t) (htT : t ≤ T) {B : ℝ} (hB0 : 0 ≤ B)
    (hxB : ∀ τ, 1 ≤ τ → τ ≤ t →
      (M : ℝ)⁻¹ * ∑ i : Fin M,
        ‖xIter g K_loc hKavg η_fn β_fn gammaSched x₀ S τ i - xStar‖ ^ 2 ≤ B) :
    (M : ℝ)⁻¹ * ∑ i : Fin M,
        ‖bxIter g K_loc hKavg η_fn β_fn gammaSched x₀ S t i -
          bxAvg g K_loc hKavg η_fn β_fn gammaSched x₀ S t‖ ^ 2 ≤
      4 * (K_loc : ℝ) ^ 2 * B / (t : ℝ) ^ 2 := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht1
  have halph_pos : 0 < alphaCum t := alphaCum_pos ht1
  set s := Finset.Icc (lastSync K_loc (t - 1) + 2) t
  set W : ℝ := ∑ τ ∈ s, (τ : ℝ)
  have hW_le : W ≤ (K_loc : ℝ) * (t : ℝ) := by
    calc W ≤ ∑ _τ ∈ s, (t : ℝ) :=
          Finset.sum_le_sum fun τ hτ => Nat.cast_le.2 (Finset.mem_Icc.1 hτ).2
      _ = (s.card : ℝ) * (t : ℝ) := by simp
      _ ≤ (K_loc : ℝ) * (t : ℝ) := by
          have hcard : s.card ≤ K_loc := by
            have hsub := sub_lastSync_le K_loc (t - 1)
            simp only [s, Nat.card_Icc]
            omega
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hcard) htpos.le
  have hW_nonneg : 0 ≤ W := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hworker : ∀ i : Fin M,
      alphaCum t ^ 2 *
          ‖bxIter g K_loc hKavg η_fn β_fn gammaSched x₀ S t i -
            bxAvg g K_loc hKavg η_fn β_fn gammaSched x₀ S t‖ ^ 2 ≤
        W * ∑ τ ∈ s, (τ : ℝ) *
          ‖xIter g K_loc hKavg η_fn β_fn gammaSched x₀ S τ i -
            xAvg g K_loc hKavg η_fn β_fn gammaSched x₀ S τ‖ ^ 2 := by
    intro i
    have hnorm :
        alphaCum t ^ 2 *
            ‖bxIter g K_loc hKavg η_fn β_fn gammaSched x₀ S t i -
              bxAvg g K_loc hKavg η_fn β_fn gammaSched x₀ S t‖ ^ 2 =
          ‖alphaCum t • (bxIter g K_loc hKavg η_fn β_fn gammaSched x₀ S t i -
              bxAvg g K_loc hKavg η_fn β_fn gammaSched x₀ S t)‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg halph_pos.le, mul_pow]
    rw [hnorm, alphaCum_smul_bxIter_sub_bxAvg hM g K_loc hKavg η_fn β_fn x₀ S ht1 htT i]
    exact norm_sq_sum_smul_le s (fun τ => (τ : ℝ)) _ fun τ _ => Nat.cast_nonneg τ
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hworker i
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hscaled := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hMpos.le)
  have hswap :
      (M : ℝ)⁻¹ * ∑ i : Fin M, ∑ τ ∈ s, (τ : ℝ) *
          ‖xIter g K_loc hKavg η_fn β_fn gammaSched x₀ S τ i -
            xAvg g K_loc hKavg η_fn β_fn gammaSched x₀ S τ‖ ^ 2 ≤ W * B := by
    rw [Finset.sum_comm, Finset.mul_sum]
    calc ∑ τ ∈ s, (M : ℝ)⁻¹ * ∑ i : Fin M, (τ : ℝ) *
            ‖xIter g K_loc hKavg η_fn β_fn gammaSched x₀ S τ i -
              xAvg g K_loc hKavg η_fn β_fn gammaSched x₀ S τ‖ ^ 2
        ≤ ∑ τ ∈ s, (τ : ℝ) * B := by
          refine Finset.sum_le_sum fun τ hτ => ?_
          rw [← Finset.mul_sum, ← mul_assoc, mul_comm (M : ℝ)⁻¹ (τ : ℝ), mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg τ)
          have hvar := avg_norm_sq_sub_avg_le hM
            (fun i => xIter g K_loc hKavg η_fn β_fn gammaSched x₀ S τ i) xStar
          have hτ1 : 1 ≤ τ := by have := (Finset.mem_Icc.1 hτ).1; omega
          have hτt : τ ≤ t := (Finset.mem_Icc.1 hτ).2
          exact hvar.trans (hxB τ hτ1 hτt)
      _ = W * B := by rw [← Finset.sum_mul]
  have halpha_sq : (t : ℝ) ^ 4 / 4 ≤ alphaCum t ^ 2 := by
    have h1 := sq_div_two_le_alphaCum t
    have h2 : ((t : ℝ) ^ 2 / 2) ^ 2 ≤ alphaCum t ^ 2 := by gcongr
    linarith
  have hWsq : W ^ 2 ≤ (K_loc : ℝ) ^ 2 * (t : ℝ) ^ 2 := by
    have h := mul_self_le_mul_self hW_nonneg hW_le
    linarith
  have hLHS_nn : 0 ≤ (M : ℝ)⁻¹ * ∑ i : Fin M,
      ‖bxIter g K_loc hKavg η_fn β_fn gammaSched x₀ S t i -
        bxAvg g K_loc hKavg η_fn β_fn gammaSched x₀ S t‖ ^ 2 :=
    mul_nonneg (inv_nonneg.2 hMpos.le) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hcomb :
      ((t : ℝ) ^ 4 / 4) * ((M : ℝ)⁻¹ * ∑ i : Fin M,
          ‖bxIter g K_loc hKavg η_fn β_fn gammaSched x₀ S t i -
            bxAvg g K_loc hKavg η_fn β_fn gammaSched x₀ S t‖ ^ 2) ≤
        (K_loc : ℝ) ^ 2 * (t : ℝ) ^ 2 * B := by
    have h1 := mul_le_mul_of_nonneg_right halpha_sq hLHS_nn
    have h2 := mul_le_mul_of_nonneg_left hswap hW_nonneg
    have h3 := mul_le_mul_of_nonneg_right hWsq hB0
    have hre1 : (M : ℝ)⁻¹ * (alphaCum t ^ 2 * ∑ i : Fin M,
        ‖bxIter g K_loc hKavg η_fn β_fn gammaSched x₀ S t i -
          bxAvg g K_loc hKavg η_fn β_fn gammaSched x₀ S t‖ ^ 2) =
        alphaCum t ^ 2 * ((M : ℝ)⁻¹ * ∑ i : Fin M,
          ‖bxIter g K_loc hKavg η_fn β_fn gammaSched x₀ S t i -
            bxAvg g K_loc hKavg η_fn β_fn gammaSched x₀ S t‖ ^ 2) := by ring
    have hre2 : (M : ℝ)⁻¹ * (W * ∑ i : Fin M, ∑ τ ∈ s, (τ : ℝ) *
        ‖xIter g K_loc hKavg η_fn β_fn gammaSched x₀ S τ i -
          xAvg g K_loc hKavg η_fn β_fn gammaSched x₀ S τ‖ ^ 2) =
        W * ((M : ℝ)⁻¹ * ∑ i : Fin M, ∑ τ ∈ s, (τ : ℝ) *
          ‖xIter g K_loc hKavg η_fn β_fn gammaSched x₀ S τ i -
            xAvg g K_loc hKavg η_fn β_fn gammaSched x₀ S τ‖ ^ 2) := by ring
    linarith
  have ht4_pos : (0 : ℝ) < (t : ℝ) ^ 4 / 4 := by positivity
  rw [le_div_iff₀ (sq_pos_of_pos htpos)]
  have ht2_pos : (0 : ℝ) < (t : ℝ) ^ 2 := sq_pos_of_pos htpos
  have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ 4 / (t : ℝ) ^ 2)
  have hleft : 4 / (t : ℝ) ^ 2 * ((t : ℝ) ^ 4 / 4 * ((M : ℝ)⁻¹ * ∑ i : Fin M,
      ‖bxIter g K_loc hKavg η_fn β_fn gammaSched x₀ S t i -
        bxAvg g K_loc hKavg η_fn β_fn gammaSched x₀ S t‖ ^ 2)) =
      ((M : ℝ)⁻¹ * ∑ i : Fin M,
        ‖bxIter g K_loc hKavg η_fn β_fn gammaSched x₀ S t i -
          bxAvg g K_loc hKavg η_fn β_fn gammaSched x₀ S t‖ ^ 2) * (t : ℝ) ^ 2 := by
    field_simp
  have hright : 4 / (t : ℝ) ^ 2 * ((K_loc : ℝ) ^ 2 * (t : ℝ) ^ 2 * B) =
      4 * (K_loc : ℝ) ^ 2 * B := by
    field_simp
  linarith

/-- Pathwise **Lemma D.3 (`lem:diff`, `main.tex:1001-1034`)** under the sharp step-size
condition `η ≤ 1 / (2 L T)`. -/
theorem lemma_diff_pathwise {T M K_avg : ℕ} (hM : 0 < M) (g : E → Z → E) {f : E → ℝ}
    {L : ℝ≥0} {xStar : E} (hL : 0 < (L : ℝ)) (hconv : ConvexOn ℝ Set.univ f)
    (hf : Differentiable ℝ f) (hLip : LipschitzWith L (∇ f)) (hmin : ∀ y, f xStar ≤ f y)
    (K_loc : ℕ) (hKavg : 0 < K_avg) {η : ℝ} (hη : 0 < η)
    (hηL : ∀ k : ℕ, 1 ≤ k → k < T → η ≤ 1 / (2 * (L : ℝ) * (k : ℝ)))
    (β_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z) {t : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
    (M : ℝ)⁻¹ * ∑ i : Fin M,
        ‖bxIter g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S t i -
          bxAvg g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S t‖ ^ 2 ≤
      4 * (K_loc : ℝ) ^ 2 *
        tildeDSqPathwise g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ xStar η S t /
        (t : ℝ) ^ 2 := by
  have hB0 : 0 ≤
      tildeDSqPathwise g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ xStar η S t := by
    rw [tildeDSqPathwise_eq_add]
    exact add_nonneg (by positivity)
      (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  refine avg_norm_sq_bxIter_sub_bxAvg_le hM g K_loc hKavg (etaSched η) β_fn x₀ xStar S
    ht1 htT hB0 ?_
  intro τ hτ1 hτt
  have hdist := (lemma_dist_x_pathwise hM g hL hconv hf hLip hmin K_loc hKavg hη hηL β_fn x₀ S
    hτ1 (hτt.trans htT)).2
  refine hdist.trans ?_
  rw [tildeDSqPathwise_eq_add, tildeDSqPathwise_eq_add]
  have hτtR : (τ : ℝ) ≤ (t : ℝ) := Nat.cast_le.2 hτt
  have hsum_le :
      (∑ i : Fin M, ∑ k ∈ Finset.Icc 1 τ,
          (k : ℝ) ^ 2 *
            ‖epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S k i‖ ^ 2) ≤
        ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 t,
          (k : ℝ) ^ 2 *
            ‖epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S k i‖ ^ 2 :=
    Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hτt)
        fun _ _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hsum_nn :
      0 ≤ ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 τ,
        (k : ℝ) ^ 2 *
          ‖epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S k i‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (sq_nonneg _) (sq_nonneg _)
  gcongr

/-! ### Lemma F.1 (`lem:reg-mu`, `main.tex:1231-1261`) — pathwise -/

/-- Tight co-coercive pathwise **Lemma F.1 (`lem:reg-mu`)**:
under `0 < η ≤ 1 / (2 L T)` (hence in particular `η ≤ 1 / (8 L T)`),
`Δ_T ≤ (1 / M) ∑_i Δ_T^(i) ≤ 2 D_1² / (η T²) + (6 η / (T M)) ∑_i ∑_{τ=1}^T τ² ‖ε_τ^(i)‖²`. -/
theorem lemma_regret_bound_pathwise_tight {T M K_avg : ℕ} (hT : 1 ≤ T) (hM : 0 < M)
    (g : E → Z → E) {f : E → ℝ} {L : ℝ≥0} {xStar : E} (hL : 0 < (L : ℝ))
    (hconv : ConvexOn ℝ Set.univ f) (hf : Differentiable ℝ f) (hLip : LipschitzWith L (∇ f))
    (hmin : ∀ y, f xStar ≤ f y) (K_loc : ℕ) (hKavg : 0 < K_avg) {η : ℝ} (hη : 0 < η)
    (hηL : η ≤ 1 / (2 * (L : ℝ) * (T : ℝ))) (β_fn : ℕ → ℝ) (x₀ : E)
    (S : SampleSpace T M K_avg Z) :
    deltaGlobal g f xStar K_loc hKavg (etaSched η) β_fn gammaSched x₀ S T ≤
      (M : ℝ)⁻¹ * ∑ i : Fin M,
        deltaIter g f xStar K_loc hKavg (etaSched η) β_fn gammaSched x₀ S T i ∧
    (M : ℝ)⁻¹ * ∑ i : Fin M,
        deltaIter g f xStar K_loc hKavg (etaSched η) β_fn gammaSched x₀ S T i ≤
      2 * ‖x₀ - xStar‖ ^ 2 / (η * (T : ℝ) ^ 2) +
        6 * η / ((T : ℝ) * (M : ℝ)) * ∑ i : Fin M, ∑ τ ∈ Finset.Icc 1 T,
          (τ : ℝ) ^ 2 *
            ‖epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S τ i‖ ^ 2 := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hηk : ∀ k : ℕ, 1 ≤ k → k < T → η ≤ 1 / (2 * (L : ℝ) * (k : ℝ)) := by
    intro k hk1 hkT
    refine hηL.trans ?_
    have hkT_R : (k : ℝ) ≤ (T : ℝ) := Nat.cast_le.2 hkT.le
    gcongr
  constructor
  · by_cases hsync : isSync K_loc T
    · simp only [deltaGlobal_eq_sub, deltaIter_of_isSync _ _ _ _ _ _ _ _ _ _ hsync,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hMr, one_mul, le_refl]
    · simp only [deltaGlobal_eq_sub, deltaIter_of_not_isSync _ _ _ _ _ _ _ _ _ _ hsync]
      exact lemma_average hM hconv _ xStar
  · have hbd := lemma_bound_grad hM g (∇ f) K_loc hKavg hη β_fn gammaSched x₀ xStar S le_rfl
    have hany := lemma_anytime_cocoercive hM g hL hconv hf hLip hmin K_loc hKavg
      (etaSched η) β_fn x₀ S hT le_rfl
    -- Split `d_τ^(i) = ∇f(evalPoint_τ^(i)) + eps_τ^(i)`
    have hsplit_inner :
        (M : ℝ)⁻¹ * ∑ i : Fin M, ∑ τ ∈ Finset.Icc 1 T,
            (τ : ℝ) * ⟪dIter g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S τ i,
              xIter g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S τ i - xStar⟫ =
          (M : ℝ)⁻¹ * ∑ i : Fin M, ∑ τ ∈ Finset.Icc 1 T,
              (τ : ℝ) *
                ⟪∇ f (evalPoint g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S τ i),
                  xIter g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S τ i - xStar⟫ +
            (M : ℝ)⁻¹ * ∑ i : Fin M, ∑ τ ∈ Finset.Icc 1 T,
              (τ : ℝ) *
                ⟪epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S τ i,
                  xIter g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S τ i - xStar⟫ := by
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun τ _ => ?_
      have hd : dIter g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S τ i =
          ∇ f (evalPoint g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S τ i) +
            epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S τ i := by
        rw [epsIter_eq_sub]; abel
      rw [hd, inner_add_left, mul_add]
    -- Young's inequality with `λ = 2 η T`
    set lam : ℝ := 2 * η * (T : ℝ)
    have hlam : 0 < lam := by positivity
    set Esum : ℝ :=
      (M : ℝ)⁻¹ * ∑ i : Fin M, ∑ τ ∈ Finset.Icc 1 T,
        (τ : ℝ) ^ 2 *
          ‖epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S τ i‖ ^ 2
    have hEsum_nn : 0 ≤ Esum :=
      mul_nonneg (inv_nonneg.2 hMpos.le)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have hyoung :
        -((M : ℝ)⁻¹ * ∑ i : Fin M, ∑ τ ∈ Finset.Icc 1 T,
            (τ : ℝ) *
              ⟪epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S τ i,
                xIter g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S τ i - xStar⟫) ≤
          (η * (T : ℝ)) * Esum +
            (4 * η * (T : ℝ))⁻¹ * ∑ τ ∈ Finset.Icc 1 T,
              (M : ℝ)⁻¹ * ∑ i : Fin M,
                ‖xIter g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S τ i - xStar‖ ^ 2 := by
      have hpt : ∀ (i : Fin M) (τ : ℕ),
          -((τ : ℝ) *
            ⟪epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S τ i,
              xIter g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S τ i - xStar⟫) ≤
            (lam / 2) * ((τ : ℝ) ^ 2 *
              ‖epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S τ i‖ ^ 2) +
            (1 / (2 * lam)) *
              ‖xIter g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S τ i - xStar‖ ^ 2 := by
        intro i τ
        have h := neg_inner_le_young hlam
          ((τ : ℝ) • epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S τ i)
          (xIter g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S τ i - xStar)
        rw [real_inner_smul_left, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg τ),
          mul_pow] at h
        exact h
      have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
        Finset.sum_le_sum (s := Finset.Icc 1 T) fun τ _ => hpt i τ
      simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
      have hscaled := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hMpos.le)
      have hswap :
          (M : ℝ)⁻¹ * ∑ i : Fin M, ∑ τ ∈ Finset.Icc 1 T,
              ‖xIter g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S τ i - xStar‖ ^ 2 =
            ∑ τ ∈ Finset.Icc 1 T, (M : ℝ)⁻¹ * ∑ i : Fin M,
              ‖xIter g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S τ i - xStar‖ ^ 2 := by
        rw [Finset.sum_comm, Finset.mul_sum]
      rw [mul_neg, mul_add] at hscaled
      have h1 : (M : ℝ)⁻¹ * (lam / 2 * ∑ i : Fin M, ∑ τ ∈ Finset.Icc 1 T,
          (τ : ℝ) ^ 2 *
            ‖epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S τ i‖ ^ 2) =
          (η * (T : ℝ)) * Esum := by
        simp only [lam, Esum]; ring
      have h2 : (M : ℝ)⁻¹ * (1 / (2 * lam) * ∑ i : Fin M, ∑ τ ∈ Finset.Icc 1 T,
          ‖xIter g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S τ i - xStar‖ ^ 2) =
          (4 * η * (T : ℝ))⁻¹ * ∑ τ ∈ Finset.Icc 1 T, (M : ℝ)⁻¹ * ∑ i : Fin M,
            ‖xIter g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S τ i - xStar‖ ^ 2 := by
        rw [← hswap]; simp only [lam]; field_simp; ring
      linarith
    -- Bound each distance term via `lemma_dist_x_pathwise`
    have hdist_sum :
        (4 * η * (T : ℝ))⁻¹ * ∑ τ ∈ Finset.Icc 1 T,
            (M : ℝ)⁻¹ * ∑ i : Fin M,
              ‖xIter g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S τ i - xStar‖ ^ 2 ≤
          ‖x₀ - xStar‖ ^ 2 / (2 * η) + η * (T : ℝ) * Esum := by
      have hterm : ∀ τ ∈ Finset.Icc 1 T,
          (M : ℝ)⁻¹ * ∑ i : Fin M,
              ‖xIter g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S τ i - xStar‖ ^ 2 ≤
            2 * ‖x₀ - xStar‖ ^ 2 + 4 * η ^ 2 * (T : ℝ) * Esum := by
        intro τ hτ
        have hτ1 := (Finset.mem_Icc.1 hτ).1
        have hτT := (Finset.mem_Icc.1 hτ).2
        have hd := (lemma_dist_x_pathwise hM g hL hconv hf hLip hmin K_loc hKavg hη hηk
          β_fn x₀ S hτ1 hτT).2
        refine hd.trans ?_
        rw [tildeDSqPathwise_eq_add]
        have hτTR : (τ : ℝ) ≤ (T : ℝ) := Nat.cast_le.2 hτT
        have hsub :
            (M : ℝ)⁻¹ * ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 τ,
                (k : ℝ) ^ 2 *
                  ‖epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S k i‖ ^ 2 ≤
              Esum :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hτT)
              fun _ _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (inv_nonneg.2 hMpos.le)
        have hre : 4 * η ^ 2 * (τ : ℝ) / (M : ℝ) *
            ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 τ,
              (k : ℝ) ^ 2 *
                ‖epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S k i‖ ^ 2 =
            4 * η ^ 2 * (τ : ℝ) * ((M : ℝ)⁻¹ *
              ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 τ,
                (k : ℝ) ^ 2 *
                  ‖epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S k i‖ ^ 2) := by
          ring
        rw [hre]
        have h1 : 4 * η ^ 2 * (τ : ℝ) * ((M : ℝ)⁻¹ *
            ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 τ,
              (k : ℝ) ^ 2 *
                ‖epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S k i‖ ^ 2) ≤
            4 * η ^ 2 * (T : ℝ) * Esum := by
          calc _ ≤ 4 * η ^ 2 * (τ : ℝ) * Esum :=
                mul_le_mul_of_nonneg_left hsub (by positivity)
            _ ≤ 4 * η ^ 2 * (T : ℝ) * Esum :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτTR (by positivity))
                  hEsum_nn
        linarith
      have hsum := Finset.sum_le_sum hterm
      simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hsum
      have hscaled := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ (4 * η * (T : ℝ))⁻¹)
      have hsimp : (4 * η * (T : ℝ))⁻¹ *
            ((T : ℝ) * (2 * ‖x₀ - xStar‖ ^ 2 + 4 * η ^ 2 * (T : ℝ) * Esum)) =
          ‖x₀ - xStar‖ ^ 2 / (2 * η) + η * (T : ℝ) * Esum := by
        field_simp; ring
      linarith
    -- Cancel gradient terms `η τ² ‖∇f‖² ≤ (2 L)⁻¹ τ ‖∇f‖²`
    have hgrad_cancel :
        η * ((M : ℝ)⁻¹ * ∑ i : Fin M, ∑ τ ∈ Finset.Icc 1 T,
            (τ : ℝ) ^ 2 *
              ‖∇ f (evalPoint g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S τ i)‖ ^ 2) ≤
          (2 * (L : ℝ))⁻¹ * ((M : ℝ)⁻¹ * ∑ i : Fin M, ∑ τ ∈ Finset.Icc 1 T,
            (τ : ℝ) *
              ‖∇ f (evalPoint g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S τ i)‖ ^ 2) := by
      rw [← mul_assoc, mul_comm η (M : ℝ)⁻¹, mul_assoc,
        ← mul_assoc (2 * (L : ℝ))⁻¹, mul_comm (2 * (L : ℝ))⁻¹ (M : ℝ)⁻¹, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hMpos.le)
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun τ hτ => ?_
      have hτT : (τ : ℝ) ≤ (T : ℝ) := Nat.cast_le.2 (Finset.mem_Icc.1 hτ).2
      have hτ0 : (0 : ℝ) ≤ τ := Nat.cast_nonneg τ
      have hcoef : η * (τ : ℝ) ^ 2 ≤ (2 * (L : ℝ))⁻¹ * (τ : ℝ) := by
        have h1 : η * (2 * (L : ℝ) * (T : ℝ)) ≤ 1 := by
          rwa [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (L : ℝ) * (T : ℝ))] at hηL
        have h2L : 0 < 2 * (L : ℝ) := by positivity
        rw [← mul_le_mul_iff_right₀ h2L]
        have hl : 2 * (L : ℝ) * ((2 * (L : ℝ))⁻¹ * (τ : ℝ)) = (τ : ℝ) := by field_simp
        rw [hl]
        nlinarith
      have hmul := mul_le_mul_of_nonneg_right hcoef (sq_nonneg
        ‖∇ f (evalPoint g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S τ i)‖)
      linarith
    -- Drop non-negative final distance term in `lemma_bound_grad`
    have hfinal_nn :
        0 ≤ (2 * η * (M : ℝ))⁻¹ * ∑ i : Fin M,
          ‖xIter g K_loc hKavg (etaSched η) β_fn gammaSched x₀ S (T + 1) i - xStar‖ ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    -- Combine: `(T² / 2) * avg Δ_T ≤ D₁² / η + η (2 T + 1) Esum ≤ D₁² / η + 3 η T Esum`
    have hlhs_le :
        ((T : ℝ) ^ 2 / 2) * ((M : ℝ)⁻¹ * ∑ i : Fin M,
            deltaIter g f xStar K_loc hKavg (etaSched η) β_fn gammaSched x₀ S T i) ≤
          (M : ℝ)⁻¹ * ∑ i : Fin M,
            alphaCum T * deltaIter g f xStar K_loc hKavg (etaSched η) β_fn gammaSched x₀ S T i := by
      rw [← mul_assoc, mul_comm ((T : ℝ) ^ 2 / 2) (M : ℝ)⁻¹, mul_assoc, Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (sq_div_two_le_alphaCum T) (sub_nonneg.2 (hmin _)))
        (inv_nonneg.2 hMpos.le)
    have h2T1 : η * (2 * (T : ℝ) + 1) * Esum ≤ 3 * η * (T : ℝ) * Esum := by
      have h1T : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
      have : η * (2 * (T : ℝ) + 1) ≤ 3 * η * (T : ℝ) := by nlinarith
      exact mul_le_mul_of_nonneg_right this hEsum_nn
    have hcomb :
        ((T : ℝ) ^ 2 / 2) * ((M : ℝ)⁻¹ * ∑ i : Fin M,
            deltaIter g f xStar K_loc hKavg (etaSched η) β_fn gammaSched x₀ S T i) ≤
          ‖x₀ - xStar‖ ^ 2 / η + 3 * η * (T : ℝ) * Esum := by
      have hD : ‖x₀ - xStar‖ ^ 2 / (2 * η) + ‖x₀ - xStar‖ ^ 2 / (2 * η) = ‖x₀ - xStar‖ ^ 2 / η := by
        ring
      have hE : η * (T : ℝ) * Esum + η * (T : ℝ) * Esum + η * Esum =
          η * (2 * (T : ℝ) + 1) * Esum := by ring
      linarith
    have hT2_pos : (0 : ℝ) < (T : ℝ) ^ 2 / 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ 2 / (T : ℝ) ^ 2)
    have hleft : 2 / (T : ℝ) ^ 2 * (((T : ℝ) ^ 2 / 2) * ((M : ℝ)⁻¹ * ∑ i : Fin M,
        deltaIter g f xStar K_loc hKavg (etaSched η) β_fn gammaSched x₀ S T i)) =
        (M : ℝ)⁻¹ * ∑ i : Fin M,
          deltaIter g f xStar K_loc hKavg (etaSched η) β_fn gammaSched x₀ S T i := by
      field_simp
    have hright : 2 / (T : ℝ) ^ 2 * (‖x₀ - xStar‖ ^ 2 / η + 3 * η * (T : ℝ) * Esum) =
        2 * ‖x₀ - xStar‖ ^ 2 / (η * (T : ℝ) ^ 2) +
          6 * η / ((T : ℝ) * (M : ℝ)) * ∑ i : Fin M, ∑ τ ∈ Finset.Icc 1 T,
            (τ : ℝ) ^ 2 *
              ‖epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S τ i‖ ^ 2 := by
      simp only [Esum]; field_simp; ring
    linarith

/-- **Pathwise Lemma F.1 (`lem:reg-mu`, `main.tex:1231-1261`)**:
under `0 < η ≤ 1 / (8 L T)`,
`Δ_T ≤ (1 / M) ∑_i Δ_T^(i) ≤ 4 D_1² / (η T²) + (12 η / (T M)) ∑_i ∑_{τ=1}^T τ² ‖ε_τ^(i)‖²`. -/
theorem lemma_regret_bound_pathwise {T M K_avg : ℕ} (hT : 1 ≤ T) (hM : 0 < M)
    (g : E → Z → E) {f : E → ℝ} {L : ℝ≥0} {xStar : E} (hL : 0 < (L : ℝ))
    (hconv : ConvexOn ℝ Set.univ f) (hf : Differentiable ℝ f) (hLip : LipschitzWith L (∇ f))
    (hmin : ∀ y, f xStar ≤ f y) (K_loc : ℕ) (hKavg : 0 < K_avg) {η : ℝ} (hη : 0 < η)
    (hηL : η ≤ 1 / (8 * (L : ℝ) * (T : ℝ))) (β_fn : ℕ → ℝ) (x₀ : E)
    (S : SampleSpace T M K_avg Z) :
    deltaGlobal g f xStar K_loc hKavg (etaSched η) β_fn gammaSched x₀ S T ≤
      (M : ℝ)⁻¹ * ∑ i : Fin M,
        deltaIter g f xStar K_loc hKavg (etaSched η) β_fn gammaSched x₀ S T i ∧
    (M : ℝ)⁻¹ * ∑ i : Fin M,
        deltaIter g f xStar K_loc hKavg (etaSched η) β_fn gammaSched x₀ S T i ≤
      4 * ‖x₀ - xStar‖ ^ 2 / (η * (T : ℝ) ^ 2) +
        12 * η / ((T : ℝ) * (M : ℝ)) * ∑ i : Fin M, ∑ τ ∈ Finset.Icc 1 T,
          (τ : ℝ) ^ 2 *
            ‖epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S τ i‖ ^ 2 := by
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hη2 : η ≤ 1 / (2 * (L : ℝ) * (T : ℝ)) := by
    refine hηL.trans ?_
    have h2 : 2 * (L : ℝ) * (T : ℝ) ≤ 8 * (L : ℝ) * (T : ℝ) := by nlinarith
    exact one_div_le_one_div_of_le (by positivity) h2
  have ⟨h1, h2⟩ := lemma_regret_bound_pathwise_tight hT hM g hL hconv hf hLip hmin K_loc hKavg
    hη hη2 β_fn x₀ S
  refine ⟨h1, h2.trans ?_⟩
  have hD_nn : 0 ≤ ‖x₀ - xStar‖ ^ 2 / (η * (T : ℝ) ^ 2) := by positivity
  have hE_nn : 0 ≤ η / ((T : ℝ) * (M : ℝ)) * ∑ i : Fin M, ∑ τ ∈ Finset.Icc 1 T,
      (τ : ℝ) ^ 2 *
        ‖epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S τ i‖ ^ 2 :=
    mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hre1 : 2 * ‖x₀ - xStar‖ ^ 2 / (η * (T : ℝ) ^ 2) =
      2 * (‖x₀ - xStar‖ ^ 2 / (η * (T : ℝ) ^ 2)) := by ring
  have hre2 : 4 * ‖x₀ - xStar‖ ^ 2 / (η * (T : ℝ) ^ 2) =
      4 * (‖x₀ - xStar‖ ^ 2 / (η * (T : ℝ) ^ 2)) := by ring
  have hre3 : 6 * η / ((T : ℝ) * (M : ℝ)) * ∑ i : Fin M, ∑ τ ∈ Finset.Icc 1 T,
      (τ : ℝ) ^ 2 *
        ‖epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S τ i‖ ^ 2 =
      6 * (η / ((T : ℝ) * (M : ℝ)) * ∑ i : Fin M, ∑ τ ∈ Finset.Icc 1 T,
        (τ : ℝ) ^ 2 *
          ‖epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S τ i‖ ^ 2) := by ring
  have hre4 : 12 * η / ((T : ℝ) * (M : ℝ)) * ∑ i : Fin M, ∑ τ ∈ Finset.Icc 1 T,
      (τ : ℝ) ^ 2 *
        ‖epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S τ i‖ ^ 2 =
      12 * (η / ((T : ℝ) * (M : ℝ)) * ∑ i : Fin M, ∑ τ ∈ Finset.Icc 1 T,
        (τ : ℝ) ^ 2 *
          ‖epsIter g (∇ f) K_loc hKavg (etaSched η) β_fn gammaSched x₀ S τ i‖ ^ 2) := by ring
  linarith

end Papers.arxiv_2606_01128
